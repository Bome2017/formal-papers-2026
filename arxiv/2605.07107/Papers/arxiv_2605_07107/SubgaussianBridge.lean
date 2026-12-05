module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes and Alex Dytso,
   "Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator",
   arXiv:2605.07107v4, https://arxiv.org/abs/2605.07107v4.
   Original paper copyright (c) 2026 the author(s), licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Moments.SubGaussian

/-!
# Self-Contained Sub-Gaussian Moment, MGF, Slutsky, and Uniform-Integrability Bridges

Provides `HasSubGaussianMoments`, its two-way equivalence with Mathlib's canonical
`ProbabilityTheory.HasSubgaussianMGF`, two-sided sub-Gaussian tail bounds, a Gaussian Slutsky
division theorem, and uniform-integrability moment convergence from convergence in distribution
(built directly on `Mathlib` and `TauCeti`), using only standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_07107

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Sub-Gaussian $L^p$-Moment Characterization -/

/-- A real random variable `X` has sub-Gaussian $L^p$ moments with parameter `B ≥ 0` under `P` if
`X ∈ L^p(P)` and $(\mathbb{E}[|X|^p])^{1/p} \le B \sqrt{p}$ for every real $p \ge 1$. -/
def HasSubGaussianMoments {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ p : ℝ, 1 ≤ p →
    MemLp X (ENNReal.ofReal p) P ∧ (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) ≤ B * Real.sqrt p

/-- Definitional unfolding of `HasSubGaussianMoments`. -/
theorem hasSubGaussianMoments_def {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) (B : ℝ) :
    HasSubGaussianMoments X P B =
      (0 ≤ B ∧ ∀ p : ℝ, 1 ≤ p →
        MemLp X (ENNReal.ofReal p) P ∧ (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) ≤ B * Real.sqrt p) := rfl

/-- Characterization of `HasSubGaussianMoments`. -/
@[simp, grind =]
theorem hasSubGaussianMoments_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {B : ℝ} :
    HasSubGaussianMoments X P B ↔
      0 ≤ B ∧ ∀ p : ℝ, 1 ≤ p →
        MemLp X (ENNReal.ofReal p) P ∧ (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) ≤ B * Real.sqrt p := Iff.rfl

section SubGaussianMomentsAPI

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {B B₁ B₂ : ℝ}

/-- The sub-Gaussian moment parameter is nonnegative. -/
theorem HasSubGaussianMoments.nonneg (hX : HasSubGaussianMoments X P B) : 0 ≤ B := hX.1

/-- A sub-Gaussian random variable belongs to $L^p(P)$ for every $p \ge 1$. -/
theorem HasSubGaussianMoments.memLp_ofReal (hX : HasSubGaussianMoments X P B)
    {p : ℝ} (hp : 1 ≤ p) : MemLp X (ENNReal.ofReal p) P := (hX.2 p hp).1

/-- The $L^p$ norm of a sub-Gaussian random variable is bounded by $B \sqrt{p}$ for $p \ge 1$. -/
theorem HasSubGaussianMoments.rpow_integral_abs_rpow_le (hX : HasSubGaussianMoments X P B)
    {p : ℝ} (hp : 1 ≤ p) : (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) ≤ B * Real.sqrt p := (hX.2 p hp).2

/-- The $p$-th absolute moment is bounded by $(B \sqrt{p})^p$ for $p \ge 1$. -/
theorem HasSubGaussianMoments.integral_abs_rpow_le (hX : HasSubGaussianMoments X P B)
    {p : ℝ} (hp : 1 ≤ p) : ∫ ω, |X ω| ^ p ∂P ≤ (B * Real.sqrt p) ^ p := by
  have hp0 : 0 < p := by linarith
  have h1 := Real.rpow_le_rpow (by positivity) (hX.rpow_integral_abs_rpow_le hp) hp0.le
  rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one] at h1

/-- Every sub-Gaussian random variable is integrable. -/
theorem HasSubGaussianMoments.integrable (hX : HasSubGaussianMoments X P B) : Integrable X P := by
  have h1 := hX.memLp_ofReal le_rfl; rw [ENNReal.ofReal_one] at h1
  exact memLp_one_iff_integrable.mp h1

/-- Every sub-Gaussian random variable belongs to $L^2(P)$. -/
theorem HasSubGaussianMoments.memLp_two (hX : HasSubGaussianMoments X P B) : MemLp X 2 P := by
  simpa using hX.memLp_ofReal (by norm_num : (1 : ℝ) ≤ 2)

/-- Almost-everywhere congruence for `HasSubGaussianMoments`. -/
theorem HasSubGaussianMoments.congr (hX : HasSubGaussianMoments X P B) (hXY : X =ᵐ[P] Y) :
    HasSubGaussianMoments Y P B := by
  refine ⟨hX.nonneg, fun p hp ↦ ⟨(hX.memLp_ofReal hp).ae_eq hXY, ?_⟩⟩
  rw [← integral_congr_ae (hXY.mono fun ω (hω : X ω = Y ω) ↦ congrArg (fun x ↦ |x| ^ p) hω)]
  exact hX.rpow_integral_abs_rpow_le hp

/-- Scaling a sub-Gaussian random variable by `c` scales the moment parameter by `|c|`. -/
theorem HasSubGaussianMoments.const_mul (hX : HasSubGaussianMoments X P B) (c : ℝ) :
    HasSubGaussianMoments (fun ω ↦ c * X ω) P (|c| * B) := by
  refine ⟨mul_nonneg (abs_nonneg c) hX.nonneg, fun p hp ↦ ⟨(hX.memLp_ofReal hp).const_mul c, ?_⟩⟩
  have hp0 : 0 < p := by linarith
  rw [show (fun ω ↦ |c * X ω| ^ p) = fun ω ↦ |c| ^ p * |X ω| ^ p by
      ext ω; rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)], integral_const_mul,
    Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX.rpow_integral_abs_rpow_le hp) (abs_nonneg c)

private theorem eLpNorm_toReal_eq_rpow_integral {p : ℝ} (hp : 1 ≤ p)
    (hX : MemLp X (ENNReal.ofReal p) P) :
    (eLpNorm X (ENNReal.ofReal p) P).toReal = (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
    hX.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow]
  congr 1
  rw [show (fun ω ↦ ‖X ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (|X ω| ^ p) by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le],
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (by simpa only [Real.norm_eq_abs] using
        (hX.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable)]

/-- The sum of two sub-Gaussian random variables is sub-Gaussian with the sum of parameters. -/
theorem HasSubGaussianMoments.add (hX : HasSubGaussianMoments X P B₁)
    (hY : HasSubGaussianMoments Y P B₂) :
    HasSubGaussianMoments (fun ω ↦ X ω + Y ω) P (B₁ + B₂) := by
  refine ⟨add_nonneg hX.nonneg hY.nonneg, fun p hp ↦ ?_⟩
  have hXp := hX.memLp_ofReal hp; have hYp := hY.memLp_ofReal hp
  have hXYp : MemLp (fun ω ↦ X ω + Y ω) (ENNReal.ofReal p) P := hXp.add hYp
  refine ⟨hXYp, ?_⟩
  have hXne := ne_of_lt hXp.eLpNorm_lt_top; have hYne := ne_of_lt hYp.eLpNorm_lt_top
  have htoReal : (eLpNorm (fun ω ↦ X ω + Y ω) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm X (ENNReal.ofReal p) P).toReal + (eLpNorm Y (ENNReal.ofReal p) P).toReal := by
    rw [← ENNReal.toReal_add hXne hYne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXne, hYne⟩)
      (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp))
  rw [eLpNorm_toReal_eq_rpow_integral hp hXYp, eLpNorm_toReal_eq_rpow_integral hp hXp,
    eLpNorm_toReal_eq_rpow_integral hp hYp] at htoReal
  linarith [hX.rpow_integral_abs_rpow_le hp, hY.rpow_integral_abs_rpow_le hp]

end SubGaussianMomentsAPI

/-! ### 2. MGF and Moment Bridges -/

private theorem factorial_mul_pow_le_two_mul_factorial (m : ℕ) :
    m.factorial * m ^ m ≤ (2 * m).factorial := by
  have hprod : ∀ k : ℕ, m.factorial * m ^ k ≤ (m + k).factorial := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, Nat.add_succ, Nat.factorial_succ]
      calc _ ≤ (m + k).factorial * m := Nat.mul_le_mul_right m ih
        _ ≤ (m + k).factorial * (m + k + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (m + k + 1) * (m + k).factorial := mul_comm _ _
  simpa [two_mul] using hprod m

/-- A centered random variable with sub-Gaussian $L^p$ moments of parameter `B` satisfies
Mathlib's `ProbabilityTheory.HasSubgaussianMGF` with variance proxy `32 * B ^ 2`. -/
theorem HasSubGaussianMoments.hasSubgaussianMGF_of_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {B : ℝ} (hX : HasSubGaussianMoments X P B) (hmean : ∫ ω, X ω ∂P = 0) :
    ProbabilityTheory.HasSubgaussianMGF X ⟨32 * B ^ 2, by positivity⟩ P := by
  have hcosh_bound : ∀ t : ℝ, Integrable (fun ω ↦ Real.cosh (t * X ω)) P ∧
      ∫ ω, Real.cosh (t * X ω) ∂P ≤ Real.exp (2 * B ^ 2 * t ^ 2) := fun t ↦ by
    have hnn : ∀ m ω, 0 ≤ (t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ) := fun m ω ↦ by
      rw [pow_mul]; positivity
    have hterm_le : ∀ m : ℕ,
        ∫⁻ ω, ENNReal.ofReal ((t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) ∂P ≤
          ENNReal.ofReal ((2 * B ^ 2 * t ^ 2) ^ m / (m.factorial : ℝ)) := by
      rintro (_ | m)
      · simp
      · set k := m + 1; set n := 2 * k
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hint_abs : Integrable (fun ω ↦ |X ω| ^ (n : ℝ)) P := by
          simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (n : ℝ))]
            using (hX.memLp_ofReal hn1).integrable_norm_rpow (by simp [n]) ENNReal.ofReal_ne_top
        have hpow : ∀ ω, (t * X ω) ^ n / (n.factorial : ℝ) =
            t ^ n * |X ω| ^ (n : ℝ) / (n.factorial : ℝ) := fun ω ↦ by
          rw [mul_pow, Real.rpow_natCast,
            show X ω ^ n = |X ω| ^ n by simp only [n, pow_mul, sq_abs]]
        change ∫⁻ ω, ENNReal.ofReal ((t * X ω) ^ n / (n.factorial : ℝ)) ∂P ≤
          ENNReal.ofReal ((2 * B ^ 2 * t ^ 2) ^ k / (k.factorial : ℝ))
        rw [show (fun ω ↦ ENNReal.ofReal ((t * X ω) ^ n / (n.factorial : ℝ))) =
              fun ω ↦ ENNReal.ofReal (t ^ n * |X ω| ^ (n : ℝ) / (n.factorial : ℝ)) from
            funext fun ω ↦ congrArg ENNReal.ofReal (hpow ω)]
        rw [← ofReal_integral_eq_lintegral_ofReal
            ((hint_abs.const_mul _).div_const _)
            (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [← hpow ω]; exact hnn k ω)]
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div, integral_const_mul,
          div_le_div_iff₀ (by positivity : (0 : ℝ) < n.factorial) (by positivity)]
        have hRHS : (B * Real.sqrt (n : ℝ)) ^ (n : ℝ) = (2 * B ^ 2) ^ k * (k : ℝ) ^ k := by
          rw [Real.rpow_natCast, mul_pow, show Real.sqrt (n : ℝ) ^ n = (n : ℝ) ^ k by
            simp only [n, pow_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]]
          simp only [n, Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_mul]; ring
        have hmul : t ^ n * ∫ ω, |X ω| ^ (n : ℝ) ∂P ≤ (2 * B ^ 2 * t ^ 2) ^ k * (k : ℝ) ^ k := by
          calc _ ≤ t ^ n * (B * Real.sqrt (n : ℝ)) ^ (n : ℝ) := mul_le_mul_of_nonneg_left
                (hX.integral_abs_rpow_le hn1) (by simp only [n, pow_mul]; positivity)
            _ = _ := by rw [hRHS]; simp only [n, pow_mul]; ring
        calc _ ≤ (2 * B ^ 2 * t ^ 2) ^ k * ((k.factorial : ℝ) * (k : ℝ) ^ k) := by
              nlinarith [mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ k.factorial)]
          _ ≤ (2 * B ^ 2 * t ^ 2) ^ k * (n.factorial : ℝ) := mul_le_mul_of_nonneg_left
              (by exact_mod_cast factorial_mul_pow_le_two_mul_factorial k) (by positivity)
    have hsum_le : ∫⁻ ω, ENNReal.ofReal (Real.cosh (t * X ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (2 * B ^ 2 * t ^ 2)) := by
      simp_rw [show ∀ ω, ENNReal.ofReal (Real.cosh (t * X ω)) =
          ∑' m : ℕ, ENNReal.ofReal ((t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) from fun ω ↦ by
        rw [Real.cosh_eq_tsum]
        exact ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hnn m ω)
          ((Real.summable_pow_div_factorial (t * X ω)).comp_injective
            (fun a b (h : 2 * a = 2 * b) ↦ by omega))]
      calc _ = ∑' m : ℕ, ∫⁻ ω,
            ENNReal.ofReal ((t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) ∂P :=
            lintegral_tsum fun m ↦ (((hX.integrable.1.aemeasurable.const_mul t).pow_const
              (2 * m)).div_const _).ennreal_ofReal
        _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 * B ^ 2 * t ^ 2) ^ m / (m.factorial : ℝ)) :=
            tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (Real.exp (2 * B ^ 2 * t ^ 2)) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (Real.summable_pow_div_factorial _), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hmc : AEStronglyMeasurable (fun ω ↦ Real.cosh (t * X ω)) P :=
      (Real.continuous_cosh.measurable.comp_aemeasurable
        (hX.integrable.1.aemeasurable.const_mul t)).aestronglyMeasurable
    refine ⟨⟨hmc, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦
        (Real.cosh_pos _).le)).mpr (hsum_le.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ (Real.cosh_pos _).le) hmc]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) hsum_le
  refine ⟨fun t ↦ ((hcosh_bound t).1.const_mul 2).mono'
      (Real.continuous_exp.measurable.comp_aemeasurable
        (hX.integrable.1.aemeasurable.const_mul t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.cosh_eq]
        linarith [Real.exp_nonneg (-(t * X ω))]), fun t ↦ ?_⟩
  have h1 : Integrable (fun ω ↦ 1 + t * X ω) P :=
    (integrable_const (1 : ℝ)).add (hX.integrable.const_mul t)
  have h2 : Integrable (fun ω ↦ 2 * (Real.cosh (t * X ω) - 1)) P :=
    ((hcosh_bound t).1.sub (integrable_const 1)).const_mul 2
  have hmgf : mgf X P t ≤ 1 + 2 * (Real.exp (2 * B ^ 2 * t ^ 2) - 1) := by
    rw [mgf]
    calc ∫ ω, Real.exp (t * X ω) ∂P
        ≤ ∫ ω, (1 + t * X ω + 2 * (Real.cosh (t * X ω) - 1)) ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
            (h1.add h2) (Filter.Eventually.of_forall fun ω ↦ by
              dsimp only; rw [Real.cosh_eq]; linarith [Real.add_one_le_exp (-(t * X ω))])
      _ = (∫ ω, (1 : ℝ) ∂P) + t * (∫ ω, X ω ∂P) +
            2 * ((∫ ω, Real.cosh (t * X ω) ∂P) - ∫ ω, (1 : ℝ) ∂P) := by
          rw [integral_add h1 h2, integral_add (integrable_const 1) (hX.integrable.const_mul t),
            integral_const_mul, integral_const_mul,
            integral_sub (hcosh_bound t).1 (integrable_const 1)]
      _ ≤ 1 + 2 * (Real.exp (2 * B ^ 2 * t ^ 2) - 1) := by
          simp only [integral_const, probReal_univ, one_smul, hmean, mul_zero, add_zero]
          linarith [(hcosh_bound t).2]
  have hquad : 1 + 2 * (Real.exp (2 * B ^ 2 * t ^ 2) - 1) ≤ Real.exp (4 * B ^ 2 * t ^ 2) := by
    rw [show Real.exp (4 * B ^ 2 * t ^ 2) = (Real.exp (2 * B ^ 2 * t ^ 2)) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    nlinarith [sq_nonneg (Real.exp (2 * B ^ 2 * t ^ 2) - 1)]
  refine hmgf.trans (hquad.trans (Real.exp_le_exp.mpr ?_))
  change 4 * B ^ 2 * t ^ 2 ≤ (32 * B ^ 2) * t ^ 2 / 2; nlinarith [sq_nonneg B, sq_nonneg t]

/-- Any random variable satisfying Mathlib's `ProbabilityTheory.HasSubgaussianMGF` with variance
proxy `c` has sub-Gaussian $L^p$ moments with parameter `2 * √c`. -/
theorem hasSubGaussianMoments_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : ProbabilityTheory.HasSubgaussianMGF X c P) :
    HasSubGaussianMoments X P (2 * Real.sqrt (c : ℝ)) := by
  refine ⟨by positivity, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  refine ⟨by rw [ENNReal.ofReal_eq_coe_nnreal hp0.le]; exact hX.memLp ⟨p, hp0.le⟩, ?_⟩
  rcases eq_or_lt_of_le (NNReal.coe_nonneg c) with hc0 | hcpos
  · obtain rfl : c = 0 := NNReal.coe_eq_zero.mp hc0.symm
    have hint0 : ∫ ω, |X ω| ^ p ∂P = 0 := by
      rw [integral_congr_ae (hX.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun ω hω ↦ by
        simp [hω, Real.zero_rpow hp0.ne'] : (fun ω ↦ |X ω| ^ p) =ᵐ[P] fun _ ↦ (0 : ℝ)),
        integral_zero]
    simp [hint0, Real.zero_rpow (inv_ne_zero hp0.ne')]
  · set t : ℝ := Real.sqrt (p / (c : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hp0 hcpos)
    have ht_sq : (c : ℝ) * t ^ 2 = p := by
      rw [Real.sq_sqrt (div_nonneg hp0.le hcpos.le)]; field_simp [hcpos.ne']
    have hpt : ∀ ω, (t * |X ω|) ^ p ≤
        p ^ p * Real.exp (-p) * (Real.exp (t * X ω) + Real.exp (-t * X ω)) := fun ω ↦ by
      have hpow := Real.rpow_le_rpow (by positivity)
        (by linarith [Real.add_one_le_exp (t * |X ω| / p - 1)] :
          t * |X ω| / p ≤ Real.exp (t * |X ω| / p - 1)) hp0.le
      rw [Real.div_rpow (by positivity) hp0.le, ← Real.exp_mul,
        div_le_iff₀ (Real.rpow_pos_of_pos hp0 p),
        show Real.exp ((t * |X ω| / p - 1) * p) = Real.exp (-p) * Real.exp (t * |X ω|) by
          rw [← Real.exp_add]; congr 1; field_simp [hp0.ne']; ring] at hpow
      have habs : Real.exp (t * |X ω|) ≤ Real.exp (t * X ω) + Real.exp (-t * X ω) := by
        rcases le_or_gt 0 (X ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_nonneg (-t * X ω)]
        · rw [abs_of_neg h, mul_neg, ← neg_mul]; linarith [Real.exp_nonneg (t * X ω)]
      nlinarith [mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ p ^ p * Real.exp (-p))]
    have hsum_int : Integrable (fun ω ↦ Real.exp (t * X ω) + Real.exp (-t * X ω)) P :=
      (hX.integrable_exp_mul t).add (hX.integrable_exp_mul (-t))
    have h1 := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (hsum_int.const_mul (p ^ p * Real.exp (-p)))
      (Filter.Eventually.of_forall hpt)
    rw [show ∫ ω, (t * |X ω|) ^ p ∂P = t ^ p * ∫ ω, |X ω| ^ p ∂P by
      simp_rw [Real.mul_rpow ht_pos.le (abs_nonneg _), integral_const_mul], integral_const_mul,
      integral_add (hX.integrable_exp_mul t) (hX.integrable_exp_mul (-t))] at h1
    have hmom_le : ∫ ω, |X ω| ^ p ∂P ≤ (2 * Real.sqrt (c : ℝ) * Real.sqrt p) ^ p := by
      have hbase : 2 * p / t = 2 * Real.sqrt (c : ℝ) * Real.sqrt p := by
        rw [show t = Real.sqrt p / Real.sqrt (c : ℝ) from Real.sqrt_div hp0.le (c : ℝ)]
        have hsp := Real.sqrt_pos.mpr hp0; have hsc := Real.sqrt_pos.mpr hcpos
        field_simp [hsp.ne', hsc.ne']; nlinarith [Real.sq_sqrt hp0.le]
      rw [← hbase, Real.div_rpow (by positivity) ht_pos.le,
        le_div_iff₀ (Real.rpow_pos_of_pos ht_pos p), mul_comm]
      have h2exp : 2 * Real.exp (-p / 2) ≤ (2 : ℝ) ^ p := by
        have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
        nlinarith [Real.exp_le_one_iff.mpr (by linarith : -p / 2 ≤ 0)]
      have hfac : Real.exp (-p) * (Real.exp (p / 2) + Real.exp (p / 2)) =
          2 * Real.exp (-p / 2) := by
        rw [← two_mul, mul_left_comm, ← Real.exp_add]; ring_nf
      calc _ ≤ p ^ p * Real.exp (-p) * (Real.exp (p / 2) + Real.exp (p / 2)) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (add_le_add (by simpa [mgf, ht_sq] using hX.mgf_le t)
                (by simpa [mgf, neg_sq, ht_sq] using hX.mgf_le (-t))) (by positivity))
        _ = (2 * Real.exp (-p / 2)) * p ^ p := by rw [mul_assoc, hfac]; ring
        _ ≤ (2 : ℝ) ^ p * p ^ p := mul_le_mul_of_nonneg_right h2exp (by positivity)
        _ = (2 * p) ^ p := (Real.mul_rpow (by norm_num) hp0.le).symm
    have hfin := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hmom_le
      (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at hfin

/-- Two-sided sub-Gaussian tail probability bound from `ProbabilityTheory.HasSubgaussianMGF`. -/
theorem measureReal_abs_ge_le_two_mul_exp_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {c : ℝ≥0} (hX : ProbabilityTheory.HasSubgaussianMGF X c P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} :=
    fun ω hω ↦ le_abs.mp (show t ≤ |X ω| from hω)
  calc _ ≤ P.real ({ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ X ω} + P.real {ω | t ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) + Real.exp (-t ^ 2 / (2 * (c : ℝ))) :=
        add_le_add (hX.measure_ge_le ht) (hX.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by ring

/-! ### 3. Slutsky Division for Gaussian Limits -/

private theorem norm_cexp_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * I) - Complex.exp ((y : ℂ) * I)‖ ≤ |x - y| := by
  have hfac : Complex.exp ((x : ℂ) * I) - Complex.exp ((y : ℂ) * I) =
      Complex.exp (I * (y : ℂ)) * (Complex.exp (I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring_nf
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private theorem tendstoInDistribution_add_zero_prob
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ∀ n, Ω n → ℝ} {W : Ω' → ℝ} (hX : TendstoInDistribution X atTop W P P')
    (hY_meas : ∀ n, AEMeasurable (Y n) (P n))
    (hdiff : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ |Y n ω - X n ω|}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop W P P' := by
  refine TendstoInDistribution.of_tendsto_charFun hY_meas hX.aemeasurable_limit fun t ↦ ?_
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (((t * x : ℝ) : ℂ) * I)) := by fun_prop
  have hcf_int : ∀ n (f : Ω n → ℝ), AEMeasurable f (P n) →
      charFun ((P n).map f) t = ∫ ω, Complex.exp (((t * f ω : ℝ) : ℂ) * I) ∂(P n) ∧
        Integrable (fun ω ↦ Complex.exp (((t * f ω : ℝ) : ℂ) * I)) (P n) := fun n f hf ↦
    ⟨by rw [charFun_apply_real, integral_map hf (by fun_prop)]; congr 1; ext ω; push_cast; ring_nf,
      Integrable.of_bound (hcont.measurable.comp_aemeasurable hf).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [mul_comm]; exact (Complex.norm_exp_I_mul_ofReal _).le)⟩
  have hdiff_zero : Tendsto (fun n ↦
      charFun ((P n).map (Y n)) t - charFun ((P n).map (X n)) t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := ε / (2 * (|t| + 1))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hdiff δ (by positivity))) (ε / 4) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    obtain ⟨hcfY, hintY⟩ := hcf_int n _ (hY_meas n)
    obtain ⟨hcfX, hintX⟩ := hcf_int n _ (hX.forall_aemeasurable n)
    let y := (hY_meas n).mk (Y n); let x := (hX.forall_aemeasurable n).mk (X n)
    let A : Set (Ω n) := {ω | δ ≤ |y ω - x ω|}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hY_meas n).measurable_mk.sub
        (hX.forall_aemeasurable n).measurable_mk))
    have hA_prob : (P n).real A = (P n).real {ω | δ ≤ |Y n ω - X n ω|} := by
      rw [Measure.real, Measure.real]; congr 1; exact measure_congr (by
        filter_upwards [(hY_meas n).ae_eq_mk, (hX.forall_aemeasurable n).ae_eq_mk] with ω h1 h2
        simp [A, y, x, h1, h2])
    have hbound_ae : ∀ᵐ ω ∂(P n), ‖Complex.exp (((t * Y n ω : ℝ) : ℂ) * I) -
        Complex.exp (((t * X n ω : ℝ) : ℂ) * I)‖ ≤ |t| * δ + A.indicator (fun _ ↦ (2 : ℝ)) ω := by
      filter_upwards [(hY_meas n).ae_eq_mk, (hX.forall_aemeasurable n).ae_eq_mk] with ω h1 h2
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω]
        have h2b : ‖Complex.exp (((t * Y n ω : ℝ) : ℂ) * I) -
            Complex.exp (((t * X n ω : ℝ) : ℂ) * I)‖ ≤ 2 :=
          (norm_sub_le _ _).trans_eq (by
            rw [mul_comm (_ : ℂ) I, mul_comm (_ : ℂ) I, Complex.norm_exp_I_mul_ofReal,
              Complex.norm_exp_I_mul_ofReal]; norm_num)
        linarith [show 0 ≤ |t| * δ by positivity]
      · simp only [Set.indicator_of_notMem hω, add_zero]
        have hlt : |Y n ω - X n ω| < δ := by simpa [A, y, x, h1, h2, not_le] using hω
        calc _ ≤ |t * Y n ω - t * X n ω| := norm_cexp_I_sub_le _ _
          _ = |t| * |Y n ω - X n ω| := by rw [← mul_sub, abs_mul]
          _ ≤ |t| * δ := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg t)
    have hnorm_le : ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X n)) t‖ ≤
        |t| * δ + 2 * (P n).real A := by
      rw [hcfY, hcfX, ← integral_sub hintY hintX]
      calc _ ≤ ∫ ω, ‖Complex.exp (((t * Y n ω : ℝ) : ℂ) * I) -
                Complex.exp (((t * X n ω : ℝ) : ℂ) * I)‖ ∂(P n) :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (|t| * δ + A.indicator (fun _ ↦ (2 : ℝ)) ω) ∂(P n) :=
              integral_mono_ae (hintY.sub hintX).norm
                ((integrable_const _).add ((integrable_const (2 : ℝ)).indicator hA_meas)) hbound_ae
        _ = |t| * δ + 2 * (P n).real A := by
              rw [integral_add (integrable_const _) ((integrable_const (2 : ℝ)).indicator hA_meas),
                integral_const, integral_indicator_const _ hA_meas]; simp [smul_eq_mul, mul_comm]
    have htd_lt : |t| * δ < ε / 2 := by
      have h2 := mul_lt_mul_of_pos_right (lt_add_one |t|) (by positivity : 0 < δ)
      have h3 : (|t| + 1) * δ = ε / 2 := by
        simp only [δ]; field_simp [(by positivity : (0 : ℝ) < |t| + 1).ne']
      linarith
    have hAn : (P n).real A < ε / 4 := by
      rw [hA_prob]; simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN n hn
    linarith
  simpa [add_zero] using (hX.tendsto_charFun t).add hdiff_zero

/-- Slutsky's theorem for dividing a sequence converging in distribution to
$\mathcal{N}(0, \sigma^2)$ by a sequence converging in probability to $\sigma > 0$, yielding
$\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_div_gaussianReal_std
    {Ω' Ω'' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {U S : ∀ n, Ω n → ℝ} {Z₀ : Ω' → ℝ} {W : Ω'' → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hU : TendstoInDistribution U atTop Z₀ P P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hW : HasLaw W (gaussianReal 0 1) P'') (hS_meas : ∀ n, AEMeasurable (S n) (P n))
    (hS_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |S n ω - σ|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ U n ω / S n ω) atTop W P P'' := by
  have hX_dist : TendstoInDistribution (fun n ω ↦ U n ω / σ) atTop W P P'' := by
    have hcomp := hU.continuous_comp (by fun_prop : Continuous fun x : ℝ ↦ x / σ)
    have hmap : P'.map (fun x ↦ Z₀ x / σ) = P''.map W := by
      have hdiv : (fun x ↦ Z₀ x / σ) = (σ⁻¹ * ·) ∘ Z₀ := by ext ω'; simp [div_eq_inv_mul]
      rw [hdiv, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ₀.aemeasurable, hZ₀.map_eq,
        gaussianReal_map_const_mul (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩) σ⁻¹, hW.map_eq]
      congr 1; · simp
      · apply NNReal.coe_injective; change (σ⁻¹) ^ 2 * σ ^ 2 = 1; field_simp [hσ.ne']
    have ht := hcomp.tendsto; simp only [Function.comp_def] at ht
    exact ⟨fun n ↦ (hU.forall_aemeasurable n).div_const σ, hW.aemeasurable,
      by simpa only [hmap] using ht⟩
  refine tendstoInDistribution_add_zero_prob hX_dist
    (fun n ↦ (hU.forall_aemeasurable n).div (hS_meas n)) fun δ hδ ↦ ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  set C : ℝ := ∫ ω', |Z₀ ω'| ∂P'; set M : ℝ := max 1 (3 * (C + 1) / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min 1 (|x| / M), by fun_prop⟩ 1 fun x y ↦ by
      rw [Real.dist_eq]
      exact abs_sub_le_of_nonneg_of_le (le_min zero_le_one (by positivity)) (min_le_left _ _)
        (le_min zero_le_one (by positivity)) (min_le_left _ _)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ le_min zero_le_one (by positivity)
  have hφ_lim_lt : ∫ ω', φ (Z₀ ω') ∂P' < ε / 2 := by
    have hle : ∫ ω', φ (Z₀ ω') ∂P' ≤ (1 / M) * C := by
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ hφ_nn _)
        (hZ₀.hasSubgaussianMGF.integrable.abs.const_mul _)
        (Filter.Eventually.of_forall fun _ ↦ (min_le_right _ _).trans_eq (by ring))
    have h1M : (1 / M) * C ≤ ε / 3 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [(div_le_iff₀ hε).mp (le_max_right 1 (3 * (C + 1) / ε) : _ ≤ M)]
    linarith
  set η : ℝ := min (σ / 2) (δ * σ ^ 2 / (2 * M))
  have hU_ev := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hU.forall_aemeasurable hU.aemeasurable_limit).mp hU φ).eventually (gt_mem_nhds hφ_lim_lt)
  have hS_ev := (hS_prob η (lt_min (by positivity) (by positivity))).eventually
    (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU_ev.and hS_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | δ ≤ |U n ω / S n ω - U n ω / σ|} ⊆
      {ω | η ≤ |S n ω - σ|} ∪ {ω | M ≤ |U n ω|} := by
    intro ω hω; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot hω
    obtain ⟨hS_lt, hU_lt⟩ := hnot
    have hS_ge : σ / 2 ≤ S n ω := by
      linarith [(abs_lt.mp hS_lt).1, min_le_left (σ / 2) (δ * σ ^ 2 / (2 * M))]
    have hS_pos : 0 < S n ω := by linarith
    have hlt_δ : |U n ω / S n ω - U n ω / σ| < δ := by
      rw [show U n ω / S n ω - U n ω / σ = U n ω * (σ - S n ω) / (S n ω * σ) by
          field_simp [hS_pos.ne', hσ.ne'], abs_div, abs_mul, abs_sub_comm,
        abs_of_pos (mul_pos hS_pos hσ), div_lt_iff₀ (mul_pos hS_pos hσ)]
      have hnum := (mul_le_mul_of_nonneg_right hU_lt.le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hS_lt hM_pos)
      have hMη : M * η ≤ δ * (σ / 2 * σ) := by
        have := mul_le_mul_of_nonneg_left (min_le_right (σ / 2) (δ * σ ^ 2 / (2 * M))) hM_pos.le
        have heq : M * (δ * σ ^ 2 / (2 * M)) = δ * (σ / 2 * σ) := by field_simp [hM_pos.ne']
        linarith
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_ge hσ.le) hδ.le]
    linarith
  have hU_tail : (P n).real {ω | M ≤ |U n ω|} ≤ ∫ ω, φ (U n ω) ∂(P n) := by
    have hle := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ hφ_nn (U n ω))
      (Integrable.of_bound (φ.continuous.measurable.comp_aemeasurable
        (hU.forall_aemeasurable n)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hφ_nn _)]; exact min_le_left _ _)) 1
    rw [one_mul] at hle
    exact (measureReal_mono (fun ω hω ↦ by
      change 1 ≤ min 1 (|U n ω| / M)
      exact le_min le_rfl ((one_le_div hM_pos).mpr hω))).trans hle
  calc _ ≤ (P n).real ({ω | η ≤ |S n ω - σ|} ∪ {ω | M ≤ |U n ω|}) := measureReal_mono hsub
    _ ≤ (P n).real {ω | η ≤ |S n ω - σ|} + (P n).real {ω | M ≤ |U n ω|} :=
        measureReal_union_le _ _
    _ < ε / 2 + ε / 2 := by linarith [(hN n hn).1, (hN n hn).2]
    _ = ε := add_halves ε

/-! ### 4. Uniform-Integrability Moment Convergence -/

private theorem abs_rpow_le_one_add_rpow {x p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    |x| ^ p ≤ 1 + |x| ^ q := by
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [Real.rpow_le_one (abs_nonneg x) hx hp.le, Real.rpow_nonneg (abs_nonneg x) q]
  · linarith [Real.rpow_le_rpow_of_exponent_le hx.le hpq.le]

section UniformIntegrableMoments

variable {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Z_n : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}

private theorem tendsto_integral_nnreal_of_tendstoInDistribution
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (g : ℝ → ℝ≥0) (hg : Continuous g)
    (hg_le : ∀ x, (g x : ℝ) ≤ |x| ^ p) (h_dist : TendstoInDistribution Z_n atTop Z P P')
    (h_Lq : ∃ M : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ |Z_n n ω| ^ q) (P n) ∧ ∫ ω, |Z_n n ω| ^ q ∂(P n) ≤ M) :
    Integrable (fun ω' ↦ (g (Z ω') : ℝ)) P' ∧
      Tendsto (fun n ↦ ∫ ω, (g (Z_n n ω) : ℝ) ∂(P n)) atTop (𝓝 (∫ ω', (g (Z ω') : ℝ) ∂P')) := by
  obtain ⟨M, hM⟩ := h_Lq; set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let μs : ℕ → FiniteMeasure ℝ := ProbabilityMeasure.toFiniteMeasure ∘ fun n ↦
    ⟨(P n).map (Z_n n),
      (Measure.isProbabilityMeasure_map_iff (h_dist.forall_aemeasurable n)).mpr inferInstance⟩
  let μ : FiniteMeasure ℝ := ProbabilityMeasure.toFiniteMeasure
    ⟨P'.map Z, (Measure.isProbabilityMeasure_map_iff h_dist.aemeasurable_limit).mpr inferInstance⟩
  have hα_pos : 0 < q / p - 1 := sub_pos.mpr ((one_lt_div hp).mpr hpq)
  have htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop,
      ∫⁻ x in {x | R ≤ g x}, (g x : ℝ≥0∞) ∂(μs n : Measure ℝ) ≤ ε := by
    intro ε hε
    obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
      cases ε with
      | top => exact ⟨1, one_pos, le_top⟩
      | coe r => exact ⟨r, ENNReal.coe_pos.mp hε, by simp⟩
    let R : ℝ≥0 := ⟨max 1 ((M' / ε₀) ^ (1 / (q / p - 1))), by positivity⟩
    have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_pow : M' / ε₀ ≤ (R : ℝ) ^ (q / p - 1) := by
      have h2 := Real.rpow_le_rpow (by positivity) (le_max_right 1 _ : _ ≤ (R : ℝ)) hα_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h2
    refine ⟨R, hM.mono fun n ⟨hLq_int, hLq_le⟩ ↦ ?_⟩
    have hpt : ∀ x ∈ {x | R ≤ g x},
        (g x : ℝ≥0∞) ≤ ENNReal.ofReal (|x| ^ q / (R : ℝ) ^ (q / p - 1)) := fun x hx ↦ by
      rw [← ENNReal.ofReal_coe_nnreal]; apply ENNReal.ofReal_le_ofReal
      have hRx : (R : ℝ) ≤ (g x : ℝ) := by exact_mod_cast hx
      have hgx : (g x : ℝ) ≤ |x| ^ p := hg_le x
      have hx_pos : 0 < |x| := by
        by_contra h0
        rw [le_antisymm (not_lt.mp h0) (abs_nonneg x), Real.zero_rpow hp.ne'] at hgx; linarith
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
      calc _ ≤ |x| ^ p * (|x| ^ p) ^ (q / p - 1) := mul_le_mul hgx
            (Real.rpow_le_rpow hR_pos.le (hRx.trans hgx) hα_pos.le) (by positivity) (by positivity)
        _ = |x| ^ q := by
            rw [← Real.rpow_mul (abs_nonneg x), ← Real.rpow_add hx_pos]; congr 1
            field_simp [hp.ne']; ring
    change ∫⁻ x in {x | R ≤ g x}, (g x : ℝ≥0∞) ∂((P n).map (Z_n n)) ≤ ε
    calc _ ≤ ∫⁻ x in {x | R ≤ g x}, ENNReal.ofReal (|x| ^ q / (R : ℝ) ^ (q / p - 1))
            ∂((P n).map (Z_n n)) := setLIntegral_mono_ae'
            (measurableSet_le measurable_const hg.measurable) (Filter.Eventually.of_forall hpt)
      _ ≤ ∫⁻ x, ENNReal.ofReal (|x| ^ q / (R : ℝ) ^ (q / p - 1)) ∂((P n).map (Z_n n)) :=
            setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ ω, |Z_n n ω| ^ q / (R : ℝ) ^ (q / p - 1) ∂(P n)) := by
            rw [lintegral_map' (by fun_prop) (h_dist.forall_aemeasurable n),
              ofReal_integral_eq_lintegral_ofReal (hLq_int.div_const _)
                (Filter.Eventually.of_forall fun _ ↦ by positivity)]
      _ ≤ ENNReal.ofReal ε₀ := ENNReal.ofReal_le_ofReal (by
            rw [integral_div, div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
            linarith [hLq_le.trans (le_max_left M 1), (div_le_iff₀ hε₀_pos).mp hR_pow])
      _ ≤ ε := hε₀_le
  have hlim_lint := TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le hg
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp h_dist.tendsto)
    htail
  have hlim_map : ∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure ℝ) =
      ∫⁻ ω', ENNReal.ofReal (g (Z ω') : ℝ) ∂P' := by
    rw [show (μ : Measure ℝ) = P'.map Z from rfl,
      lintegral_map' hg.measurable.coe_nnreal_ennreal.aemeasurable h_dist.aemeasurable_limit]
    simp only [ENNReal.ofReal_coe_nnreal]
  have hn_map : ∀ n, ∫⁻ x, (g x : ℝ≥0∞) ∂(μs n : Measure ℝ) =
      ∫⁻ ω, ENNReal.ofReal (g (Z_n n ω) : ℝ) ∂(P n) := fun n ↦ by
    rw [show (μs n : Measure ℝ) = (P n).map (Z_n n) from rfl,
      lintegral_map' hg.measurable.coe_nnreal_ennreal.aemeasurable (h_dist.forall_aemeasurable n)]
    simp only [ENNReal.ofReal_coe_nnreal]
  have hbound_ev : ∀ᶠ n in atTop,
      ∫⁻ x, (g x : ℝ≥0∞) ∂(μs n : Measure ℝ) ≤ ENNReal.ofReal (1 + M') := by
    refine hM.mono fun n ⟨hLq_int, hLq_le⟩ ↦ ?_
    rw [hn_map n]
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (1 + |Z_n n ω| ^ q) ∂(P n) := lintegral_mono fun ω ↦
            ENNReal.ofReal_le_ofReal ((hg_le _).trans (abs_rpow_le_one_add_rpow hp hpq))
      _ = ENNReal.ofReal (∫ ω, (1 + |Z_n n ω| ^ q) ∂(P n)) :=
            (ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).add hLq_int)
              (Filter.Eventually.of_forall fun ω ↦ by
                change (0 : ℝ) ≤ 1 + |Z_n n ω| ^ q
                linarith [Real.rpow_nonneg (abs_nonneg (Z_n n ω)) q])).symm
      _ ≤ ENNReal.ofReal (1 + M') := ENNReal.ofReal_le_ofReal (by
            rw [integral_add (integrable_const 1) hLq_int]
            simp only [integral_const, probReal_univ, one_smul]; linarith [le_max_left M 1])
  have hlim_ne_top : ∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure ℝ) ≠ ⊤ :=
    ((le_of_tendsto hlim_lint hbound_ev).trans_lt ENNReal.ofReal_lt_top).ne
  have hZ_meas : AEStronglyMeasurable (fun ω' ↦ (g (Z ω') : ℝ)) P' :=
    ((NNReal.continuous_coe.comp hg).measurable.comp_aemeasurable
      h_dist.aemeasurable_limit).aestronglyMeasurable
  refine ⟨⟨hZ_meas, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
      NNReal.coe_nonneg _)).mpr (hlim_map ▸ hlim_ne_top.lt_top)⟩, ?_⟩
  have hto := (ENNReal.tendsto_toReal hlim_ne_top).comp hlim_lint
  rw [hlim_map, ← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) hZ_meas] at hto
  exact hto.congr fun n ↦ by
    rw [Function.comp_apply, hn_map n, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)
      (((NNReal.continuous_coe.comp hg).measurable.comp_aemeasurable
        (h_dist.forall_aemeasurable n)).aestronglyMeasurable)]

/-- Convergence of absolute $p$-th moments under convergence in distribution and a uniform
eventually-valid $L^q$ bound for $0 < p < q$. -/
theorem tendsto_integral_abs_rpow_of_tendstoInDistribution
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (h_dist : TendstoInDistribution Z_n atTop Z P P')
    (h_Lq : ∃ M : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ |Z_n n ω| ^ q) (P n) ∧ ∫ ω, |Z_n n ω| ^ q ∂(P n) ≤ M) :
    Integrable (fun ω' ↦ |Z ω'| ^ p) P' ∧
      Tendsto (fun n ↦ ∫ ω, |Z_n n ω| ^ p ∂(P n)) atTop (𝓝 (∫ ω', |Z ω'| ^ p ∂P')) := by
  let g : ℝ → ℝ≥0 := fun x ↦ ⟨|x| ^ p, by positivity⟩
  have hcoe : ∀ x, (g x : ℝ) = |x| ^ p := fun _ ↦ rfl
  simpa only [hcoe] using tendsto_integral_nnreal_of_tendstoInDistribution hp hpq g
    (Continuous.subtype_mk (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le) _)
    (fun _ ↦ le_rfl) h_dist h_Lq

/-- Convergence of raw $k$-th integer moments under convergence in distribution and a uniform
eventually-valid $L^q$ bound for $k < q$. -/
theorem tendsto_integral_pow_of_tendstoInDistribution
    {k : ℕ} {q : ℝ} (hkq : (k : ℝ) < q) (h_dist : TendstoInDistribution Z_n atTop Z P P')
    (h_Lq : ∃ M : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ |Z_n n ω| ^ q) (P n) ∧ ∫ ω, |Z_n n ω| ^ q ∂(P n) ≤ M) :
    Integrable (fun ω' ↦ (Z ω') ^ k) P' ∧
      Tendsto (fun n ↦ ∫ ω, (Z_n n ω) ^ k ∂(P n)) atTop (𝓝 (∫ ω', (Z ω') ^ k ∂P')) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨by simp, by simp⟩
  · have hp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    let gp : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (x ^ k)
    let gm : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (-(x ^ k))
    have hgp_c : Continuous gp := continuous_real_toNNReal.comp (continuous_pow k)
    have hgm_c : Continuous gm := continuous_real_toNNReal.comp (continuous_pow k).neg
    have hgp_le : ∀ x, (gp x : ℝ) ≤ |x| ^ (k : ℝ) := fun x ↦ by
      simp only [gp, Real.coe_toNNReal', Real.rpow_natCast, ← abs_pow]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hgm_le : ∀ x, (gm x : ℝ) ≤ |x| ^ (k : ℝ) := fun x ↦ by
      simp only [gm, Real.coe_toNNReal', Real.rpow_natCast, ← abs_pow]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    have hdec : ∀ x : ℝ, x ^ k = (gp x : ℝ) - (gm x : ℝ) := fun x ↦ by
      simp only [gp, gm, Real.coe_toNNReal']
      rcases le_or_gt 0 (x ^ k) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
    obtain ⟨hZp_int, hZp_lim⟩ :=
      tendsto_integral_nnreal_of_tendstoInDistribution hp hkq gp hgp_c hgp_le h_dist h_Lq
    obtain ⟨hZm_int, hZm_lim⟩ :=
      tendsto_integral_nnreal_of_tendstoInDistribution hp hkq gm hgm_c hgm_le h_dist h_Lq
    refine ⟨(hZp_int.sub hZm_int).congr (Filter.Eventually.of_forall fun ω' ↦ (hdec (Z ω')).symm),
      ?_⟩
    obtain ⟨M, hM⟩ := h_Lq
    have h_ev : ∀ᶠ n in atTop, ∫ ω, (Z_n n ω) ^ k ∂(P n) =
        (∫ ω, (gp (Z_n n ω) : ℝ) ∂(P n)) - ∫ ω, (gm (Z_n n ω) : ℝ) ∂(P n) := by
      refine hM.mono fun n ⟨hLq_int, _⟩ ↦ ?_
      have hint : ∀ (g : ℝ → ℝ≥0), Continuous g → (∀ x, (g x : ℝ) ≤ |x| ^ (k : ℝ)) →
          Integrable (fun ω ↦ (g (Z_n n ω) : ℝ)) (P n) := fun g hg hgle ↦
        ((integrable_const 1).add hLq_int).mono'
          ((NNReal.continuous_coe.comp hg).measurable.comp_aemeasurable
            (h_dist.forall_aemeasurable n)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
            exact (hgle _).trans (abs_rpow_le_one_add_rpow hp hkq))
      simp_rw [hdec]; exact integral_sub (hint gp hgp_c hgp_le) (hint gm hgm_c hgm_le)
    rw [show ∫ ω', (Z ω') ^ k ∂P' = (∫ ω', (gp (Z ω') : ℝ) ∂P') - ∫ ω', (gm (Z ω') : ℝ) ∂P' by
      simp_rw [hdec]; exact integral_sub hZp_int hZm_int]
    exact (hZp_lim.sub hZm_lim).congr' (h_ev.mono fun _ h ↦ h.symm)

end UniformIntegrableMoments

end Papers.arxiv_2605_07107
