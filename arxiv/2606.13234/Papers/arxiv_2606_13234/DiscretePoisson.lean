module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.FokkerPlanckAdjoints
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Invariance
import TauCeti.Probability.Density

/-!
# Discrete Poisson Equation, `L^∞_V` Bounds, State Pairing, and First-Moment Bounds

Discrete Poisson equation and solution bounds for a uniformly geometrically ergodic Markov kernel
`κ` on `RegimeState d m` with invariant probability measure `μ_h`, together with target-measure
integrability, `statePairing` identities against `boltzmannDensity`, and finite first-moment
estimates in `TauCeti.HasFiniteMoment 1` for A. Sharma, *Switching Hamiltonian Monte Carlo for
sampling from mixture distributions* (`arXiv:2606.13234v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13234.discretePoissonSol`: discrete Poisson series solution
  `Ψ(z) = -h * ∑' k, (markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h)`.
* `Papers.arxiv_2606_13234.abs_discretePoissonSol_le`, `inLInfV_discretePoissonSol`,
  `normLInfV_discretePoissonSol_le`, `div_one_sub_exp_neg_le`,
  `normLInfV_discretePoissonSol_le_uniform`: pointwise and uniform-in-`h` `L^∞_V` bounds.
* `Papers.arxiv_2606_13234.discretePoissonSol_equation`: exact discrete Poisson identity
  `(markovStepOp κ Ψ z - Ψ z) / h = φ z - ∫ z', φ z' ∂μ_h`.
* `Papers.arxiv_2606_13234.integrable_lyapunovW_targetMeasure`,
  `statePairing_discretePoisson_eq_sub`, `statePairing_discretePoisson_split_eq_sub`: target
  integrability and duality-pairing error representation.
* `Papers.arxiv_2606_13234.hasFiniteMoment_one_of_integrable_lyapunovW`: finite first Wasserstein
  moment from `lyapunovW`-integrability for any `PseudoMetricSpace (Fin m)`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 4 (lines 559–572): discrete Poisson equation (`dis_Poisson_equation_SEBES`, eq. 561–563)
  and uniform weighted bound (`swi_hmc_poiss_bound`, eq. 570).
* Section 5 (lines 1183–1202): target-measure pairing identity (eq. 1185) and absolute
  integrability of `P_h Ψ` against `ρ` (eq. 1194–1201).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2606_13234

/-! ### 1. Discrete Poisson Solution Definition -/

section DiscretePoissonDef

variable {d m : ℕ}

/-- Discrete Poisson solution
`Ψ(z) = -h * ∑' k, (markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h)`
associated with one-step transition kernel `κ`, invariant measure `μ_h`, and stepsize `h`. -/
def discretePoissonSol (κ : Kernel (RegimeState d m) (RegimeState d m))
    (μ_h : Measure (RegimeState d m)) (h : ℝ) (φ : RegimeState d m → ℝ)
    (z : RegimeState d m) : ℝ :=
  -h * ∑' k : ℕ, (markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h)

/-- Definitional unfolding of `discretePoissonSol`. -/
theorem discretePoissonSol_def (κ : Kernel (RegimeState d m) (RegimeState d m))
    (μ_h : Measure (RegimeState d m)) (h : ℝ) (φ : RegimeState d m → ℝ) :
    discretePoissonSol κ μ_h h φ =
      fun z ↦ -h * ∑' k : ℕ, (markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h) := by rfl

/-- Pointwise evaluation of `discretePoissonSol`. -/
@[simp, grind =] theorem discretePoissonSol_apply (κ : Kernel (RegimeState d m) (RegimeState d m))
    (μ_h : Measure (RegimeState d m)) (h : ℝ) (φ : RegimeState d m → ℝ)
    (z : RegimeState d m) :
    discretePoissonSol κ μ_h h φ z =
      -h * ∑' k : ℕ, (markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h) := by rfl

end DiscretePoissonDef

/-! ### 2. Geometric Ergodicity Bounds and the Discrete Poisson Equation -/

section DiscretePoissonBounds

variable {d m : ℕ}

/-- Rescaled geometric ergodicity bound for any observable `φ ∈ L^∞_V`. -/
theorem abs_markovStepOp_pow_sub_integral_le {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ)
    (z : RegimeState d m) (n : ℕ) :
    |markovStepOp (κ ^ n) φ z - ∫ z', φ z' ∂μ_h| ≤
      K * normLInfV (lyapunovQuad a b c) φ * lyapunovW a b c z.1 *
        Real.exp (-(n : ℝ) * γ * h) := by
  have hV0 : ∀ p : PhaseSpace d, 0 ≤ lyapunovQuad a b c p := lyapunovQuad_nonneg ha hb hdisc
  have hM0 : 0 ≤ normLInfV (lyapunovQuad a b c) φ := normLInfV_nonneg hV0 φ
  rcases hM0.eq_or_lt with hM_eq | hM_pos
  · have hφ_zero : φ = 0 := by
      funext z'
      have hle := abs_apply_le_normLInfV_mul hV0 hφ z'
      rw [← hM_eq, zero_mul] at hle
      exact abs_nonpos_iff.mp hle
    rw [← hM_eq, hφ_zero, markovStepOp_zero]
    simp
  · let M : ℝ := normLInfV (lyapunovQuad a b c) φ
    have hM_inv : 0 < M⁻¹ := inv_pos.mpr hM_pos
    let ψ : RegimeState d m → ℝ := fun z' ↦ M⁻¹ * φ z'
    have hψm : Measurable ψ := hφ.1.const_mul M⁻¹
    have hψle : ∀ z', |ψ z'| ≤ lyapunovW a b c z'.1 := fun z' ↦ by
      dsimp only [ψ]
      rw [abs_mul, abs_of_pos hM_inv, inv_mul_le_iff₀ hM_pos]
      simpa only [lyapunovW_apply] using abs_apply_le_normLInfV_mul hV0 hφ z'
    have hbound := herg z n hψm hψle
    have hlhs : |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| =
        M⁻¹ * |markovStepOp (κ ^ n) φ z - ∫ z', φ z' ∂μ_h| := by
      simp only [ψ, integral_const_mul, ← mul_sub, abs_mul, markovStepOp_apply]
      rw [abs_of_pos hM_inv]
    rw [hlhs, inv_mul_le_iff₀ hM_pos] at hbound
    calc |markovStepOp (κ ^ n) φ z - ∫ z', φ z' ∂μ_h|
        ≤ M * (K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h)) := hbound
      _ = K * M * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h) := by ring

private lemma exp_neg_nat_mul_eq_pow (γ h : ℝ) (k : ℕ) :
    Real.exp (-(k : ℝ) * γ * h) = (Real.exp (-γ * h)) ^ k := by
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- Summability of the discrete Poisson series `k ↦ markovStepOp (κ ^ k) φ z - ∫ φ dμ_h` for
`φ ∈ L^∞_V`. -/
theorem summable_markovStepOp_pow_sub_integral {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hγ : 0 < γ)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ)
    (z : RegimeState d m) :
    Summable (fun k : ℕ ↦ markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h) := by
  have hr0 : 0 ≤ Real.exp (-γ * h) := (Real.exp_pos _).le
  have hr1 : Real.exp (-γ * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom : Summable (fun k : ℕ ↦
      (K * normLInfV (lyapunovQuad a b c) φ * lyapunovW a b c z.1) *
        (Real.exp (-γ * h)) ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, ← exp_neg_nat_mul_eq_pow]
  exact abs_markovStepOp_pow_sub_integral_le ha hb hdisc herg hφ z k

/-- Measurability of the discrete Poisson solution `discretePoissonSol κ μ_h h φ`. -/
theorem measurable_discretePoissonSol {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hγ : 0 < γ)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ) :
    Measurable (discretePoissonSol κ μ_h h φ) := by
  have hterm : ∀ k : ℕ, Measurable (fun z : RegimeState d m ↦
      markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h) := fun k ↦
    (hφ.1.stronglyMeasurable.integral_kernel.measurable).sub measurable_const
  have hpart : ∀ N : ℕ, Measurable (fun z : RegimeState d m ↦
      ∑ k ∈ Finset.range N, (markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h)) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun k _ ↦ hterm k
  have hlim : Measurable (fun z : RegimeState d m ↦
      ∑' k : ℕ, (markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h)) :=
    measurable_of_tendsto_metrizable hpart (tendsto_pi_nhds.mpr fun z ↦
      (summable_markovStepOp_pow_sub_integral
        ha hb hdisc hh hγ herg hφ z).hasSum.tendsto_sum_nat)
  simpa only [discretePoissonSol_def] using hlim.const_mul (-h)

/-- Pointwise weighted bound on the discrete Poisson solution (`main.tex` eq. 570):
`|Ψ(z)| ≤ (h * K / (1 - exp(-γ * h))) * ‖φ‖_{L^∞_V} * W(z.1)`. -/
theorem abs_discretePoissonSol_le {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hγ : 0 < γ)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ)
    (z : RegimeState d m) :
    |discretePoissonSol κ μ_h h φ z| ≤
      (h * K / (1 - Real.exp (-γ * h))) * normLInfV (lyapunovQuad a b c) φ *
        lyapunovW a b c z.1 := by
  have hr0 : 0 ≤ Real.exp (-γ * h) := (Real.exp_pos _).le
  have hr1 : Real.exp (-γ * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom : Summable (fun k : ℕ ↦
      (K * normLInfV (lyapunovQuad a b c) φ * lyapunovW a b c z.1) *
        (Real.exp (-γ * h)) ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hsum_norm : Summable (fun k : ℕ ↦
      ‖markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h‖) :=
    (summable_markovStepOp_pow_sub_integral ha hb hdisc hh hγ herg hφ z).norm
  rw [discretePoissonSol_apply, abs_mul, abs_neg, abs_of_pos hh]
  calc h * |∑' k : ℕ, (markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h)|
      ≤ h * ∑' k : ℕ, |markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h| := by
        gcongr
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    _ ≤ h * ∑' k : ℕ,
          (K * normLInfV (lyapunovQuad a b c) φ * lyapunovW a b c z.1) *
            (Real.exp (-γ * h)) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ hh.le
        refine hsum_norm.tsum_le_tsum (fun k ↦ ?_) hgeom
        rw [← exp_neg_nat_mul_eq_pow]
        exact abs_markovStepOp_pow_sub_integral_le ha hb hdisc herg hφ z k
    _ = h * ((K * normLInfV (lyapunovQuad a b c) φ * lyapunovW a b c z.1) *
          (1 - Real.exp (-γ * h))⁻¹) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ = (h * K / (1 - Real.exp (-γ * h))) * normLInfV (lyapunovQuad a b c) φ *
          lyapunovW a b c z.1 := by ring

/-- The discrete Poisson solution belongs to `L^∞_V`. -/
theorem inLInfV_discretePoissonSol {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hK : 0 < K) (hγ : 0 < γ)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ) :
    InLInfV (lyapunovQuad a b c) (discretePoissonSol κ μ_h h φ) := by
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hden : 0 < 1 - Real.exp (-γ * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hC0 : 0 ≤ (h * K / (1 - Real.exp (-γ * h))) * normLInfV (lyapunovQuad a b c) φ :=
    mul_nonneg (div_nonneg (mul_nonneg hh.le hK.le) hden.le) (normLInfV_nonneg hV0 φ)
  exact (inLInfV_and_normLInfV_le_of_forall hV0
    (measurable_discretePoissonSol ha hb hdisc hh hγ herg hφ) hC0
    (fun z ↦ by
      simpa only [lyapunovW_apply] using
        abs_discretePoissonSol_le ha hb hdisc hh hγ herg hφ z)).1

/-- `L^∞_V` operator norm bound for `discretePoissonSol`. -/
theorem normLInfV_discretePoissonSol_le {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hK : 0 < K) (hγ : 0 < γ)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ) :
    normLInfV (lyapunovQuad a b c) (discretePoissonSol κ μ_h h φ) ≤
      (h * K / (1 - Real.exp (-γ * h))) * normLInfV (lyapunovQuad a b c) φ := by
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hden : 0 < 1 - Real.exp (-γ * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hC0 : 0 ≤ (h * K / (1 - Real.exp (-γ * h))) * normLInfV (lyapunovQuad a b c) φ :=
    mul_nonneg (div_nonneg (mul_nonneg hh.le hK.le) hden.le) (normLInfV_nonneg hV0 φ)
  exact (inLInfV_and_normLInfV_le_of_forall hV0
    (measurable_discretePoissonSol ha hb hdisc hh hγ herg hφ) hC0
    (fun z ↦ by
      simpa only [lyapunovW_apply] using
        abs_discretePoissonSol_le ha hb hdisc hh hγ herg hφ z)).2

/-- Elementary uniform-in-stepsize bound `h / (1 - exp(-γ * h)) ≤ (1 + γ) / γ` for `0 < h ≤ 1`
and `0 < γ`. -/
theorem div_one_sub_exp_neg_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hh1 : h ≤ 1) :
    h / (1 - Real.exp (-γ * h)) ≤ (1 + γ) / γ := by
  have hden : 0 < 1 - Real.exp (-γ * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hexp_pos : 0 < Real.exp (-γ * h) := Real.exp_pos _
  have h1 : 1 + γ * h ≤ Real.exp (γ * h) := by linarith [Real.add_one_le_exp (γ * h)]
  have hprod : (1 + γ * h) * Real.exp (-γ * h) ≤ 1 := by
    calc (1 + γ * h) * Real.exp (-γ * h)
        ≤ Real.exp (γ * h) * Real.exp (-γ * h) := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_div_iff₀ hden hγ]
  have hstep : γ * h ≤ (1 + γ * h) * (1 - Real.exp (-γ * h)) := by nlinarith
  have hmono : (1 + γ * h) * (1 - Real.exp (-γ * h)) ≤ (1 + γ) * (1 - Real.exp (-γ * h)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hden.le
  linarith

/-- Uniform-in-`h` `L^∞_V` bound on `discretePoissonSol` for `0 < h ≤ 1`. -/
theorem normLInfV_discretePoissonSol_le_uniform {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hh1 : h ≤ 1) (hK : 0 < K) (hγ : 0 < γ)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ) :
    normLInfV (lyapunovQuad a b c) (discretePoissonSol κ μ_h h φ) ≤
      ((1 + γ) * K / γ) * normLInfV (lyapunovQuad a b c) φ := by
  have hM0 : 0 ≤ normLInfV (lyapunovQuad a b c) φ :=
    normLInfV_nonneg (lyapunovQuad_nonneg ha hb hdisc) φ
  have hfac : h * K / (1 - Real.exp (-γ * h)) ≤ (1 + γ) * K / γ := by
    rw [show h * K / (1 - Real.exp (-γ * h)) = (h / (1 - Real.exp (-γ * h))) * K by ring,
      show (1 + γ) * K / γ = ((1 + γ) / γ) * K by ring]
    exact mul_le_mul_of_nonneg_right (div_one_sub_exp_neg_le hγ hh hh1) hK.le
  exact (normLInfV_discretePoissonSol_le ha hb hdisc hh hK hγ herg hφ).trans
    (mul_le_mul_of_nonneg_right hfac hM0)

/-- Under uniform geometric ergodicity and `W`-integrability of `μ_h`, the Lyapunov weight
`lyapunovW a b c` is integrable against every `n`-step transition law `(κ ^ n) z`. -/
theorem integrable_lyapunovW_pow_of_geom_erg {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} [IsMarkovKernel κ]
    {μ_h : Measure (RegimeState d m)}
    (hWμ : Integrable (fun z ↦ lyapunovW a b c z.1) μ_h)
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    (z : RegimeState d m) (n : ℕ) :
    Integrable (fun z' ↦ lyapunovW a b c z'.1) ((κ ^ n) z) := by
  let W : RegimeState d m → ℝ := fun z' ↦ lyapunovW a b c z'.1
  have hWm : Measurable W := (measurable_lyapunovW a b c).comp measurable_fst
  have hW0 : ∀ z', 0 ≤ W z' := fun z' ↦ (lyapunovW_pos ha hb hdisc z'.1).le
  let B : ℝ := ∫ z', W z' ∂μ_h + K * W z * Real.exp (-(n : ℝ) * γ * h)
  let g : ℕ → RegimeState d m → ℝ := fun M z' ↦ min (W z') (M : ℝ)
  have hg_meas : ∀ M, Measurable (g M) := fun M ↦ hWm.min measurable_const
  have hg0 : ∀ M z', 0 ≤ g M z' := fun M z' ↦ le_min (hW0 z') (Nat.cast_nonneg M)
  have hgle : ∀ M z', g M z' ≤ W z' := fun M z' ↦ min_le_left _ _
  have hg_int_kn : ∀ M, Integrable (g M) ((κ ^ n) z) := fun M ↦
    (integrable_const (M : ℝ)).mono' (hg_meas M).aestronglyMeasurable (ae_of_all _ fun z' ↦ by
      rw [Real.norm_of_nonneg (hg0 M z')]; exact min_le_right _ _)
  have hg_int_μ : ∀ M, Integrable (g M) μ_h := fun M ↦
    hWμ.mono' (hg_meas M).aestronglyMeasurable (ae_of_all _ fun z' ↦ by
      rw [Real.norm_of_nonneg (hg0 M z')]; exact hgle M z')
  have hlint_le : ∀ M : ℕ, ∫⁻ z', ENNReal.ofReal (g M z') ∂((κ ^ n) z) ≤ ENNReal.ofReal B := by
    intro M
    have hstep := herg z n (hg_meas M) (fun z' ↦ by
      rw [abs_of_nonneg (hg0 M z')]; exact hgle M z')
    have hint_le : ∫ z', g M z' ∂((κ ^ n) z) ≤ B := by
      have hμ_le : ∫ z', g M z' ∂μ_h ≤ ∫ z', W z' ∂μ_h :=
        integral_mono (hg_int_μ M) hWμ (hgle M)
      have habs := (abs_le.mp hstep).2
      dsimp only [B]
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int_kn M) (ae_of_all _ (hg0 M))]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hmono : Monotone (fun M : ℕ ↦ fun z' : RegimeState d m ↦ ENNReal.ofReal (g M z')) :=
    fun M₁ M₂ hle z' ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hle))
  have hsup : (fun z' : RegimeState d m ↦ ⨆ M : ℕ, ENNReal.ofReal (g M z')) =
      fun z' ↦ ENNReal.ofReal (W z') := by
    funext z'
    refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (hgle M z')) ?_
    let M : ℕ := Nat.ceil (W z')
    refine le_trans ?_ (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (g k z')) M)
    have hleM : W z' ≤ (M : ℝ) := Nat.le_ceil (W z')
    simp only [g, min_eq_left hleM, le_rfl]
  have hfin : ∫⁻ z', ‖W z'‖ₑ ∂((κ ^ n) z) < ⊤ := by
    have hnorm : (fun z' : RegimeState d m ↦ ‖W z'‖ₑ) = fun z' ↦ ENNReal.ofReal (W z') :=
      funext fun z' ↦ by rw [Real.eNorm_eq_ofReal (hW0 z')]
    rw [hnorm, ← hsup, lintegral_iSup (fun M ↦ (hg_meas M).ennreal_ofReal) hmono]
    exact lt_of_le_of_lt (iSup_le hlint_le) ENNReal.ofReal_lt_top
  exact ⟨hWm.aestronglyMeasurable, hfin⟩

/-- Explicit upper bound on the `n`-step Lyapunov expectation from uniform geometric ergodicity. -/
theorem integral_lyapunovW_pow_le_of_geom_erg {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    (z : RegimeState d m) (n : ℕ) :
    ∫ z', lyapunovW a b c z'.1 ∂((κ ^ n) z) ≤
      ∫ z', lyapunovW a b c z'.1 ∂μ_h +
        K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h) := by
  have hW0 : ∀ z' : RegimeState d m, 0 ≤ lyapunovW a b c z'.1 :=
    fun z' ↦ (lyapunovW_pos ha hb hdisc z'.1).le
  have hbound := herg z n (ψ := fun z' ↦ lyapunovW a b c z'.1)
    ((measurable_lyapunovW a b c).comp measurable_fst)
    (fun z' ↦ by rw [abs_of_nonneg (hW0 z')])
  linarith [(abs_le.mp hbound).2]

/-- Integrability of `discretePoissonSol κ μ_h h φ` against any measure `ν` integrating
`lyapunovW a b c`. -/
theorem integrable_discretePoissonSol {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hγ : 0 < γ)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h ν : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ)
    (hWν : Integrable (fun z ↦ lyapunovW a b c z.1) ν) :
    Integrable (discretePoissonSol κ μ_h h φ) ν := by
  let C : ℝ := (h * K / (1 - Real.exp (-γ * h))) * normLInfV (lyapunovQuad a b c) φ
  refine (hWν.const_mul C).mono'
    (measurable_discretePoissonSol ha hb hdisc hh hγ herg hφ).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_discretePoissonSol_le ha hb hdisc hh hγ herg hφ z

/-- **Discrete Poisson equation** (`main.tex` eq. 561–563):
`(markovStepOp κ Ψ z - Ψ z) / h = φ z - ∫ z', φ z' ∂μ_h`. -/
theorem discretePoissonSol_equation {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hK : 0 < K) (hγ : 0 < γ)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} [IsMarkovKernel κ]
    {μ_h : Measure (RegimeState d m)}
    (hWμ : Integrable (fun z ↦ lyapunovW a b c z.1) μ_h)
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ)
    (z : RegimeState d m) :
    (markovStepOp κ (discretePoissonSol κ μ_h h φ) z - discretePoissonSol κ μ_h h φ z) / h =
      φ z - ∫ z', φ z' ∂μ_h := by
  let W : RegimeState d m → ℝ := fun z' ↦ lyapunovW a b c z'.1
  let M : ℝ := normLInfV (lyapunovQuad a b c) φ
  let cφ : ℝ := ∫ z', φ z' ∂μ_h
  let f : ℕ → RegimeState d m → ℝ := fun k z' ↦ markovStepOp (κ ^ k) φ z' - cφ
  have hV0 : ∀ p : PhaseSpace d, 0 ≤ lyapunovQuad a b c p := lyapunovQuad_nonneg ha hb hdisc
  have hM0 : 0 ≤ M := normLInfV_nonneg hV0 φ
  have hW0 : ∀ z', 0 ≤ W z' := fun z' ↦ (lyapunovW_pos ha hb hdisc z'.1).le
  have hr0 : 0 ≤ Real.exp (-γ * h) := (Real.exp_pos _).le
  have hr1 : Real.exp (-γ * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hW_int : ∀ n : ℕ, Integrable W ((κ ^ n) z) := fun n ↦
    integrable_lyapunovW_pow_of_geom_erg ha hb hdisc hWμ herg z n
  have hW_int1 : Integrable W (κ z) := by simpa only [pow_one] using hW_int 1
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
    (hφ.1.stronglyMeasurable.integral_kernel.measurable).sub measurable_const
  have hf_le : ∀ k z', |f k z'| ≤ (K * M * (Real.exp (-γ * h)) ^ k) * W z' := fun k z' ↦ by
    have hbd := abs_markovStepOp_pow_sub_integral_le ha hb hdisc herg hφ z' k
    rw [exp_neg_nat_mul_eq_pow] at hbd
    exact hbd.trans_eq (by ring)
  have hlint_W_ne : ∫⁻ z', ENNReal.ofReal (W z') ∂(κ z) ≠ ⊤ := by
    have h := hW_int1.2
    have heq : (fun z' : RegimeState d m ↦ ‖W z'‖ₑ) = fun z' ↦ ENNReal.ofReal (W z') :=
      funext fun z' ↦ Real.eNorm_eq_ofReal (hW0 z')
    rw [HasFiniteIntegral, heq] at h
    exact h.ne
  have hsum_lint : ∑' k : ℕ, ∫⁻ z', ‖f k z'‖ₑ ∂(κ z) ≠ ⊤ := by
    have hle_k : ∀ k : ℕ, ∫⁻ z', ‖f k z'‖ₑ ∂(κ z) ≤
        ENNReal.ofReal (K * M * (Real.exp (-γ * h)) ^ k) *
          ∫⁻ z', ENNReal.ofReal (W z') ∂(κ z) := fun k ↦ by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z' ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hf_le k z')
    have hgeom_sum : Summable (fun k : ℕ ↦ K * M * (Real.exp (-γ * h)) ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have htsum_ne : (∑' k : ℕ, ENNReal.ofReal (K * M * (Real.exp (-γ * h)) ^ k)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom_sum]
      exact ENNReal.ofReal_ne_top
    have htot : ∑' k : ℕ, ∫⁻ z', ‖f k z'‖ₑ ∂(κ z) ≤
        (∑' k : ℕ, ENNReal.ofReal (K * M * (Real.exp (-γ * h)) ^ k)) *
          ∫⁻ z', ENNReal.ofReal (W z') ∂(κ z) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle_k
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top htsum_ne hlint_W_ne) htot
  have hinterchange : ∫ z', (∑' k : ℕ, f k z') ∂(κ z) = ∑' k : ℕ, ∫ z', f k z' ∂(κ z) :=
    integral_tsum (fun k ↦ (hf_meas k).aestronglyMeasurable) hsum_lint
  have hshift : ∀ k : ℕ, ∫ z', f k z' ∂(κ z) = f (k + 1) z := by
    intro k
    have hφ_int_succ : Integrable φ ((κ ^ (k + 1)) z) :=
      ((hW_int (k + 1)).const_mul M).mono' hφ.1.aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]
        simpa only [W, lyapunovW_apply] using abs_apply_le_normLInfV_mul hV0 hφ w)
    have hcomp : ∫ z', markovStepOp (κ ^ k) φ z' ∂(κ z) = markovStepOp (κ ^ (k + 1)) φ z := by
      have hpow : (κ ^ (k + 1) : Kernel (RegimeState d m) (RegimeState d m)) = (κ ^ k) ∘ₖ κ :=
        pow_succ κ k
      rw [markovStepOp_apply, hpow]
      rw [hpow] at hφ_int_succ
      exact (Kernel.integral_comp hφ_int_succ).symm
    have hmk_int : Integrable (markovStepOp (κ ^ k) φ) (κ z) := by
      refine ((hW_int1.const_mul (K * M * (Real.exp (-γ * h)) ^ k)).add
        (integrable_const |cφ|)).mono'
        (hφ.1.stronglyMeasurable.integral_kernel.measurable).aestronglyMeasurable
        (ae_of_all _ fun z' ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |markovStepOp (κ ^ k) φ z'|
          = |(markovStepOp (κ ^ k) φ z' - cφ) + cφ| := by ring_nf
        _ ≤ |f k z'| + |cφ| := abs_add_le _ _
        _ ≤ (K * M * (Real.exp (-γ * h)) ^ k) * W z' + |cφ| := add_le_add (hf_le k z') le_rfl
    rw [show f k = fun z' ↦ markovStepOp (κ ^ k) φ z' - cφ from rfl,
      integral_sub hmk_int (integrable_const cφ), integral_const, probReal_univ, one_smul, hcomp]
  have hstep_eval : markovStepOp κ (discretePoissonSol κ μ_h h φ) z =
      -h * ∑' k : ℕ, f (k + 1) z := by
    rw [markovStepOp_apply]
    simp_rw [discretePoissonSol_apply, integral_const_mul]
    rw [hinterchange]
    congr 1
    exact tsum_congr hshift
  have hsum_z : Summable (fun k : ℕ ↦ f k z) :=
    summable_markovStepOp_pow_sub_integral ha hb hdisc hh hγ herg hφ z
  have hsplit : ∑' k : ℕ, f k z = f 0 z + ∑' k : ℕ, f (k + 1) z :=
    hsum_z.tsum_eq_zero_add
  have hf0 : f 0 z = φ z - cφ := by
    dsimp only [f]
    rw [pow_zero, markovStepOp_one φ z hφ.1]
  rw [hstep_eval, discretePoissonSol_apply, show (∑' k : ℕ,
      (markovStepOp (κ ^ k) φ z - ∫ z', φ z' ∂μ_h)) = ∑' k : ℕ, f k z from rfl,
    hsplit, hf0]
  field_simp [hh.ne']
  ring

end DiscretePoissonBounds

/-! ### 3. Target-Measure Integration, State Pairing, and First-Moment Bounds -/

section TargetPairingAndMoments

variable {d m : ℕ}

/-- Under `IsAssumption3 U Q a b c`, `0 < partitionZ U α`, and positive mixture weights `α`,
the Lyapunov weight `lyapunovW a b c` is integrable against `targetMeasure U α`. -/
theorem integrable_lyapunovW_targetMeasure
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {a b c : ℝ}
    (h3 : IsAssumption3 U Q a b c) (hZ : 0 < partitionZ U α) (hα : ∀ i, 0 < α i) :
    Integrable (fun z : RegimeState d m ↦ lyapunovW a b c z.1) (targetMeasure U α) := by
  have hρm : Measurable (boltzmannDensity U α) :=
    measurable_boltzmannDensity (fun i ↦ (h3.contDiff_U i).continuous.measurable) α
  have hρ0 : 0 ≤ᵐ[refMeasure d m] boltzmannDensity U α := ae_of_all _ fun z ↦
    div_nonneg (boltzmannUnnorm_nonneg U (fun i ↦ (hα i).le) z) hZ.le
  rw [targetMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hρm.aemeasurable hρ0]
  simp only [smul_eq_mul]
  rw [integrable_refMeasure_iff]
  intro i
  refine ((h3.integrable_lyapunovW_mul_exp i).const_mul (α i / partitionZ U α)).congr
    (ae_of_all _ fun p ↦ ?_)
  simp only [boltzmannDensity_apply, boltzmannUnnorm_apply]
  ring

/-- Under positive-definite `lyapunovQuad`, `IsAssumption3`, `0 < partitionZ U α`, and positive
weights `α`, `targetMeasure U α` is a probability measure. -/
theorem isProbabilityMeasure_targetMeasure_of_isAssumption3
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (h3 : IsAssumption3 U Q a b c) (hZ : 0 < partitionZ U α) (hα : ∀ i, 0 < α i) :
    IsProbabilityMeasure (targetMeasure U α) := by
  have hunnorm : Integrable (boltzmannUnnorm U α) (refMeasure d m) := by
    rw [integrable_refMeasure_iff]
    intro i
    have hcont := continuous_boltzmannUnnorm_slice (fun j ↦ (h3.contDiff_U j).continuous) α i
    refine ((h3.integrable_lyapunovW_mul_exp i).const_mul (α i)).mono'
      hcont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (boltzmannUnnorm_nonneg U (fun j ↦ (hα j).le) (p, i))]
    simp only [boltzmannUnnorm_apply]
    have hW1 : 1 ≤ lyapunovW a b c p := one_le_lyapunovW ha hb hdisc p
    have hexp0 : 0 ≤ Real.exp (-U i p.1 - ‖p.2‖ ^ 2 / 2) := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hexp0 hW1) (hα i).le
  have hdens : Integrable (boltzmannDensity U α) (refMeasure d m) := hunnorm.div_const _
  have hint_one : ∫ z, boltzmannDensity U α z ∂refMeasure d m = 1 := by
    simp_rw [boltzmannDensity_def, div_eq_mul_inv]
    rw [integral_mul_const, ← partitionZ_eq_integral_refMeasure hunnorm, mul_inv_cancel₀ hZ.ne']
  refine ⟨?_⟩
  rw [targetMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hdens
      (ae_of_all _ fun z ↦ div_nonneg (boltzmannUnnorm_nonneg U (fun i ↦ (hα i).le) z) hZ.le),
    hint_one, ENNReal.ofReal_one]

/-- Integrability of the one-step Lyapunov expectation `z ↦ markovStepOp κ W z` against
`targetMeasure U α` under uniform geometric ergodicity and `IsAssumption3`. -/
theorem integrable_markovStepOp_lyapunovW_targetMeasure
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (h3 : IsAssumption3 U Q a b c) (hZ : 0 < partitionZ U α) (hα : ∀ i, 0 < α i)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h)) :
    Integrable (fun z ↦ markovStepOp κ (fun z' ↦ lyapunovW a b c z'.1) z)
      (targetMeasure U α) := by
  have : IsProbabilityMeasure (targetMeasure U α) :=
    isProbabilityMeasure_targetMeasure_of_isAssumption3 ha hb hdisc h3 hZ hα
  have hW_targ := integrable_lyapunovW_targetMeasure h3 hZ hα
  have hW0 : ∀ z' : RegimeState d m, 0 ≤ lyapunovW a b c z'.1 :=
    fun z' ↦ (lyapunovW_pos ha hb hdisc z'.1).le
  have hmeas : Measurable (fun z ↦ markovStepOp κ (fun z' ↦ lyapunovW a b c z'.1) z) :=
    ((measurable_lyapunovW a b c).comp measurable_fst).stronglyMeasurable.integral_kernel.measurable
  refine ((integrable_const (∫ z', lyapunovW a b c z'.1 ∂μ_h)).add
    (hW_targ.const_mul (K * Real.exp (-(1 : ℝ) * γ * h)))).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (markovStepOp_nonneg κ hW0 z)]
  have h1 := integral_lyapunovW_pow_le_of_geom_erg ha hb hdisc herg z 1
  rw [pow_one, ← markovStepOp_apply] at h1
  simpa only [Pi.add_apply, Nat.cast_one, mul_assoc, mul_comm (lyapunovW a b c z.1)] using h1

/-- Slicewise Lebesgue integrability of `Ψ (p, i) * boltzmannDensity U α (p, i)`. -/
theorem integrable_discretePoissonSol_mul_boltzmannDensity
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hγ : 0 < γ)
    (h3 : IsAssumption3 U Q a b c) (hZ : 0 < partitionZ U α) (hα : ∀ i, 0 < α i)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} {μ_h : Measure (RegimeState d m)}
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦
      discretePoissonSol κ μ_h h φ (p, i) * boltzmannDensity U α (p, i)) volume := by
  have hρm : Measurable (boltzmannDensity U α) :=
    measurable_boltzmannDensity (fun j ↦ (h3.contDiff_U j).continuous.measurable) α
  have hρ0 : 0 ≤ᵐ[refMeasure d m] boltzmannDensity U α := ae_of_all _ fun z ↦
    div_nonneg (boltzmannUnnorm_nonneg U (fun j ↦ (hα j).le) z) hZ.le
  have hΨ_targ : Integrable (discretePoissonSol κ μ_h h φ) (targetMeasure U α) :=
    integrable_discretePoissonSol ha hb hdisc hh hγ herg hφ
      (integrable_lyapunovW_targetMeasure h3 hZ hα)
  rw [targetMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hρm.aemeasurable hρ0] at hΨ_targ
  have hcomm : Integrable (fun z ↦ discretePoissonSol κ μ_h h φ z * boltzmannDensity U α z)
      (refMeasure d m) :=
    hΨ_targ.congr (ae_of_all _ fun z ↦ by simp only [smul_eq_mul, mul_comm])
  exact integrable_refMeasure_iff.mp hcomm i

/-- Slicewise Lebesgue integrability of `markovStepOp κ Ψ (p, i) * boltzmannDensity U α (p, i)`
(`main.tex` eq. 1194–1201). -/
theorem integrable_markovStepOp_discretePoissonSol_mul_boltzmannDensity
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hγ : 0 < γ)
    (h3 : IsAssumption3 U Q a b c) (hZ : 0 < partitionZ U α) (hα : ∀ i, 0 < α i)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} [IsMarkovKernel κ]
    {μ_h : Measure (RegimeState d m)}
    (hWμ : Integrable (fun z ↦ lyapunovW a b c z.1) μ_h)
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦
      markovStepOp κ (discretePoissonSol κ μ_h h φ) (p, i) * boltzmannDensity U α (p, i))
      volume := by
  let Ψ := discretePoissonSol κ μ_h h φ
  let C : ℝ := (h * K / (1 - Real.exp (-γ * h))) * normLInfV (lyapunovQuad a b c) φ
  have hΨm : Measurable Ψ := measurable_discretePoissonSol ha hb hdisc hh hγ herg hφ
  have hPΨ_meas : Measurable (markovStepOp κ Ψ) := hΨm.stronglyMeasurable.integral_kernel.measurable
  have hPW_targ := integrable_markovStepOp_lyapunovW_targetMeasure ha hb hdisc h3 hZ hα herg
  have hPΨ_targ : Integrable (markovStepOp κ Ψ) (targetMeasure U α) := by
    refine (hPW_targ.const_mul C).mono' hPΨ_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hW_int1 : Integrable (fun z' ↦ lyapunovW a b c z'.1) (κ z) := by
      simpa only [pow_one] using integrable_lyapunovW_pow_of_geom_erg ha hb hdisc hWμ herg z 1
    have hΨ_int1 : Integrable Ψ (κ z) :=
      integrable_discretePoissonSol ha hb hdisc hh hγ herg hφ hW_int1
    rw [Real.norm_eq_abs, markovStepOp_apply, markovStepOp_apply, ← integral_const_mul]
    calc |∫ z', Ψ z' ∂(κ z)|
        ≤ ∫ z', |Ψ z'| ∂(κ z) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm Ψ
      _ ≤ ∫ z', C * lyapunovW a b c z'.1 ∂(κ z) :=
          integral_mono hΨ_int1.abs (hW_int1.const_mul C)
            (fun z' ↦ abs_discretePoissonSol_le ha hb hdisc hh hγ herg hφ z')
  have hρm : Measurable (boltzmannDensity U α) :=
    measurable_boltzmannDensity (fun j ↦ (h3.contDiff_U j).continuous.measurable) α
  have hρ0 : 0 ≤ᵐ[refMeasure d m] boltzmannDensity U α := ae_of_all _ fun z ↦
    div_nonneg (boltzmannUnnorm_nonneg U (fun j ↦ (hα j).le) z) hZ.le
  rw [targetMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hρm.aemeasurable hρ0] at hPΨ_targ
  have hcomm : Integrable (fun z ↦ markovStepOp κ Ψ z * boltzmannDensity U α z)
      (refMeasure d m) :=
    hPΨ_targ.congr (ae_of_all _ fun z ↦ by simp only [smul_eq_mul, mul_comm])
  exact integrable_refMeasure_iff.mp hcomm i

/-- Target-measure pairing of the discrete Poisson operator (`main.tex` eq. 1185):
`statePairing (fun z ↦ (markovStepOp κ Ψ z - Ψ z) / h) (boltzmannDensity U α) =
  ∫ z, φ z ∂(targetMeasure U α) - ∫ z', φ z' ∂μ_h`. -/
theorem statePairing_discretePoisson_eq_sub
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hK : 0 < K) (hγ : 0 < γ)
    (h3 : IsAssumption3 U Q a b c) (hZ : 0 < partitionZ U α) (hα : ∀ i, 0 < α i)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} [IsMarkovKernel κ]
    {μ_h : Measure (RegimeState d m)}
    (hWμ : Integrable (fun z ↦ lyapunovW a b c z.1) μ_h)
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ) :
    statePairing (fun z ↦ (markovStepOp κ (discretePoissonSol κ μ_h h φ) z -
        discretePoissonSol κ μ_h h φ z) / h) (boltzmannDensity U α) =
      ∫ z, φ z ∂(targetMeasure U α) - ∫ z', φ z' ∂μ_h := by
  have : IsProbabilityMeasure (targetMeasure U α) :=
    isProbabilityMeasure_targetMeasure_of_isAssumption3 ha hb hdisc h3 hZ hα
  have heq : (fun z ↦ (markovStepOp κ (discretePoissonSol κ μ_h h φ) z -
        discretePoissonSol κ μ_h h φ z) / h) =
      fun z ↦ φ z - ∫ z', φ z' ∂μ_h :=
    funext fun z ↦ discretePoissonSol_equation ha hb hdisc hh hK hγ hWμ herg hφ z
  rw [heq]
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hW_targ := integrable_lyapunovW_targetMeasure h3 hZ hα
  have hφ_targ : Integrable φ (targetMeasure U α) :=
    (hW_targ.const_mul (normLInfV (lyapunovQuad a b c) φ)).mono' hφ.1.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        simpa only [lyapunovW_apply] using abs_apply_le_normLInfV_mul hV0 hφ z)
  have hsub_targ : Integrable (fun z ↦ φ z - ∫ z', φ z' ∂μ_h) (targetMeasure U α) :=
    hφ_targ.sub (integrable_const _)
  have hρm : Measurable (boltzmannDensity U α) :=
    measurable_boltzmannDensity (fun j ↦ (h3.contDiff_U j).continuous.measurable) α
  have hρ0 : 0 ≤ᵐ[refMeasure d m] boltzmannDensity U α := ae_of_all _ fun z ↦
    div_nonneg (boltzmannUnnorm_nonneg U (fun j ↦ (hα j).le) z) hZ.le
  have hsub_ref : Integrable (fun z ↦ (φ z - ∫ z', φ z' ∂μ_h) * boltzmannDensity U α z)
      (refMeasure d m) := by
    have h1 := (TauCeti.Probability.integrable_withDensity_ofReal_iff
      hρm.aemeasurable hρ0).mp (targetMeasure_def U α ▸ hsub_targ)
    exact h1.congr (ae_of_all _ fun z ↦ by simp only [smul_eq_mul, mul_comm])
  rw [statePairing_eq_integral_refMeasure (integrable_refMeasure_iff.mp hsub_ref)]
  have hdens_int : ∫ z, (φ z - ∫ z', φ z' ∂μ_h) ∂(targetMeasure U α) =
      ∫ z, (φ z - ∫ z', φ z' ∂μ_h) * boltzmannDensity U α z ∂refMeasure d m := by
    rw [targetMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hρm.aemeasurable hρ0]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [smul_eq_mul, mul_comm])
  rw [← hdens_int, integral_sub hφ_targ (integrable_const _), integral_const, probReal_univ,
    one_smul]

/-- Split target-measure pairing identity for the discrete Poisson solution (`main.tex` eq. 1185):
`(statePairing (markovStepOp κ Ψ) (boltzmannDensity U α) -
    statePairing Ψ (boltzmannDensity U α)) / h =
  ∫ z, φ z ∂(targetMeasure U α) - ∫ z', φ z' ∂μ_h`. -/
theorem statePairing_discretePoisson_split_eq_sub
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {a b c h K γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hh : 0 < h) (hK : 0 < K) (hγ : 0 < γ)
    (h3 : IsAssumption3 U Q a b c) (hZ : 0 < partitionZ U α) (hα : ∀ i, 0 < α i)
    {κ : Kernel (RegimeState d m) (RegimeState d m)} [IsMarkovKernel κ]
    {μ_h : Measure (RegimeState d m)}
    (hWμ : Integrable (fun z ↦ lyapunovW a b c z.1) μ_h)
    (herg : ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
      Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
        |∫ z', ψ z' ∂((κ ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
          K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h))
    {φ : RegimeState d m → ℝ} (hφ : InLInfV (lyapunovQuad a b c) φ) :
    (statePairing (markovStepOp κ (discretePoissonSol κ μ_h h φ)) (boltzmannDensity U α) -
        statePairing (discretePoissonSol κ μ_h h φ) (boltzmannDensity U α)) / h =
      ∫ z, φ z ∂(targetMeasure U α) - ∫ z', φ z' ∂μ_h := by
  let Ψ := discretePoissonSol κ μ_h h φ
  have h1 := integrable_markovStepOp_discretePoissonSol_mul_boltzmannDensity
    ha hb hdisc hh hγ h3 hZ hα hWμ herg hφ
  have h2 := integrable_discretePoissonSol_mul_boltzmannDensity
    ha hb hdisc hh hγ h3 hZ hα herg hφ
  have hsplit : statePairing (fun z ↦ (markovStepOp κ Ψ z - Ψ z) / h) (boltzmannDensity U α) =
      (statePairing (markovStepOp κ Ψ) (boltzmannDensity U α) -
        statePairing Ψ (boltzmannDensity U α)) / h := by
    rw [show (fun z ↦ (markovStepOp κ Ψ z - Ψ z) / h) = h⁻¹ • (markovStepOp κ Ψ - Ψ) from by
        funext z; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul],
      statePairing_smul_left, statePairing_sub_left h1 h2, div_eq_inv_mul]
  rw [← hsplit]
  exact statePairing_discretePoisson_eq_sub ha hb hdisc hh hK hγ h3 hZ hα hWμ herg hφ

/-- Any probability measure `ν` on `RegimeState d m` integrating `lyapunovW a b c` has finite
first Wasserstein moment `TauCeti.HasFiniteMoment 1 ν` with respect to any
`PseudoMetricSpace (Fin m)`. -/
theorem hasFiniteMoment_one_of_integrable_lyapunovW [PseudoMetricSpace (Fin m)]
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    {ν : Measure (RegimeState d m)} [IsProbabilityMeasure ν]
    (hW : Integrable (fun z : RegimeState d m ↦ lyapunovW a b c z.1) ν) :
    TauCeti.HasFiniteMoment 1 ν := by
  have hne : Nonempty (RegimeState d m) := by
    by_contra hemp
    have : IsEmpty (RegimeState d m) := not_nonempty_iff.mp hemp
    have h0 : ν Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    exact one_ne_zero (measure_univ.symm.trans h0)
  let i₀ : Fin m := (Classical.arbitrary (RegimeState d m)).2
  let z₀ : RegimeState d m := ((0 : PhaseSpace d), i₀)
  have hmeas : Measurable (fun z : RegimeState d m ↦ edist z₀ z) := by
    refine (measurable_regimeState_iff _).mpr fun i ↦ ?_
    have hslice : (fun p : PhaseSpace d ↦ edist z₀ (p, i)) =
        fun p : PhaseSpace d ↦ max (edist (0 : PhaseSpace d) p) (edist i₀ i) :=
      funext fun p ↦ Prod.edist_eq z₀ (p, i)
    rw [hslice]
    exact (continuous_const.edist continuous_id).measurable.max measurable_const
  refine TauCeti.hasFiniteMoment_def.mpr ⟨z₀, ?_⟩
  obtain ⟨C, hC_pos, hC_le⟩ := norm_phase_le_mul_lyapunovW (d := d) ha hb hdisc
  let D : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i : Fin m ↦ dist i₀ i)
  have hD_le : ∀ i : Fin m, dist i₀ i ≤ D := fun i ↦
    Finset.le_sup' (fun j : Fin m ↦ dist i₀ j) (Finset.mem_univ i)
  let M : ℝ := max C D
  have hM0 : 0 ≤ M := hC_pos.le.trans (le_max_left C D)
  have hpt : ∀ z : RegimeState d m,
      edist z₀ z ≤ ENNReal.ofReal M * ENNReal.ofReal (lyapunovW a b c z.1) := fun z ↦ by
    rw [Prod.edist_eq, ← ENNReal.ofReal_mul hM0]
    refine max_le ?_ ?_
    · rw [edist_dist, dist_zero_left]
      refine ENNReal.ofReal_le_ofReal ?_
      exact (hC_le z.1).trans (mul_le_mul_of_nonneg_right (le_max_left C D)
        (lyapunovW_pos ha hb hdisc z.1).le)
    · rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hW1 : 1 ≤ lyapunovW a b c z.1 := one_le_lyapunovW ha hb hdisc z.1
      calc dist i₀ z.2 ≤ D := hD_le z.2
        _ ≤ M := le_max_right C D
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * lyapunovW a b c z.1 := mul_le_mul_of_nonneg_left hW1 hM0
  rw [memLp_iff, eLpNorm_one_eq_lintegral_eNorm hmeas.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  have hfinW : ∫⁻ z, ENNReal.ofReal (lyapunovW a b c z.1) ∂ν < ⊤ := by
    have h := hW.2
    have heq : (fun z : RegimeState d m ↦ ‖lyapunovW a b c z.1‖ₑ) =
        fun z ↦ ENNReal.ofReal (lyapunovW a b c z.1) :=
      funext fun z ↦ Real.eNorm_eq_ofReal (lyapunovW_pos ha hb hdisc z.1).le
    rwa [HasFiniteIntegral, heq] at h
  calc ∫⁻ z, edist z₀ z ∂ν
      ≤ ∫⁻ z, ENNReal.ofReal M * ENNReal.ofReal (lyapunovW a b c z.1) ∂ν :=
        lintegral_mono hpt
    _ = ENNReal.ofReal M * ∫⁻ z, ENNReal.ofReal (lyapunovW a b c z.1) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinW

end TargetPairingAndMoments

end Papers.arxiv_2606_13234
