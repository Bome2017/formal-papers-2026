module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   TaeHo Yoon, Sayantan Choudhury, Ezra Greenberg, Nicolas Loizou, "Polyak-Type Extragradient
   Methods for Monotone Root-Finding Problems", arXiv:2609.26581,
   https://arxiv.org/abs/2609.26581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_26581.DecPolyakSEG
public import Papers.arxiv_2609_26581.LineSearch
public import Papers.arxiv_2609_26581.PolyakSEG
public import Papers.arxiv_2609_26581.Stability

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Concrete Mathematical Examples and Intended-Domain Witnesses

Formalization of the concrete operator families of Section 5 of `arXiv:2609.26581` together with
end-to-end intended-domain instantiations of the deterministic and stochastic convergence theorems:

1. **Quadratic min-max game**: $F(y, z) = (y + 5z, -5y + 50z)$ on `WithLp 2 (ℝ × ℝ)` (`quadGameOp`),
   proved $1$-strongly monotone and $55$-Lipschitz with unique root $(0, 0)$, instantiating the
   $\gamma_k = 1 / (3L)$ linear rate of `PolyakEG` from $(1, 1)$.
2. **Hölder-continuous non-gradient operator**:
   $F(p) = \|p\|^{\nu - 1} (p_1 + \rho p_2, p_2 - \rho p_1)$ on `WithLp 2 (E × E)` for any real
   inner product space `E` (including $\mathbb{R}^{2000}$ modeled by
   `WithLp 2 (EuclideanSpace ℝ (Fin 1000) × EuclideanSpace ℝ (Fin 1000))`), proved globally
   $(2^{1 - \nu} \sqrt{1 + \rho^2}, \nu)$-Hölder continuous for $\nu \in (0, 1]$, monotone for
   $\nu \in (0, 1)$ and $|\rho| \le 2 \sqrt{\nu} / (1 - \nu)$ (in particular at $\nu = 0.8$,
   $\rho = 0.1$), and not a gradient of any scalar potential whenever $\nu > 0$ and $\rho \ne 0$,
   instantiating both adaptive `PolyakEG` and parameter-free `PolyakEG-LS`.
3. **2D $(L_0, L_1)$-Lipschitz saddle operator**:
   $F(y, z) = (\sinh y + \rho z, \sinh z - \rho y)$ (`MonotoneEquation.sinhSaddleOp`),
   instantiating the $(L_0, L_1)$-Lipschitz linear rate of `PolyakEG` and the operator-call and
   monotone convergence guarantees of `PolyakEG-LS`.
4. **Stochastic intended-domain witnesses**:
   - Interpolated heterogeneous two-component problem (`interpHeteroF`: $F_0(x) = 2x$, $F_1(x) = 0$)
     with average strong-monotonicity modulus $\mu = 1 > 0$ despite a non-strongly-monotone
     component, instantiating `PolyakSEG` almost-sure residual and expected linear rates.
   - Non-interpolated two-component problem (`nonInterpStochF`: $F_0(x) = x + 1$, $F_1(x) = x - 1$),
     combining `Stability` compact closed-ball localization with `DecPolyakSEG-LS` to obtain an
     unconditional $\mathcal{O}(1 / \sqrt{K + 1})$ expected squared residual convergence rate.

## Main declarations

- **Quadratic min-max game**: `quadGameOp`, `quadGameOp_def`, `quadGameOp_fst`, `quadGameOp_snd`,
  `quadGameOp_zero`, `quadGameOp_eq_zero_iff`, `isStronglyMonotoneOperator_one_quadGameOp`,
  `lipschitzWith_quadGameOp`, `quadGameOp_polyakEG_linear_rate`.
- **Hölder-continuous non-gradient operator**: `holderNonGradOp`, `holderNonGradOp_def`,
  `holderNonGradOp_zero`, `holderNonGradOp_of_ne_zero`, `holderNonGradOp_eq_zero_iff`,
  `norm_rpow_sub_one_smul_sub_le`, `holderWith_holderNonGradOp`,
  `isMonotoneOperator_holderNonGradOp`, `isMonotoneOperator_holderNonGradOp_paperParams`,
  `not_exists_hasGradientAt_holderNonGradOp`, `holderNonGradOp_polyakEG_rate_R2000`,
  `holderNonGradOp_polyakEGLS_rate_R2000`.
- **2D $(L_0, L_1)$-Lipschitz saddle operator**: `sinhSaddleOp_polyakEG_linear_rate`,
  `sinhSaddleOp_polyakEGLS_totalCalls_le`, `sinhSaddleOp_polyakEGLS_monotone_rate`.
- **Stochastic witnesses**: `interpHeteroF`, `interpHeteroF_zero`, `interpHeteroF_one`,
  `isStronglyMonotoneOperator_interpHeteroF`, `lipschitzWith_interpHeteroF`,
  `interpHeteroF_polyakSEG_sampled_residual_rate_ae`,
  `interpHeteroF_polyakSEG_expected_linear_rate`, `nonInterpStochF`,
  `nonInterpStochF_zero`, `nonInterpStochF_one`, `finiteSumOp_nonInterpStochF`,
  `nonInterpStochF_decPolyakSEGLS_residual_rate`.

## Source correspondence

Anchored to `arxiv_final.tex` (`arXiv:2609.26581`):
- Section 5.1 (`\label{eqn:min-max-game-for-trajectory-plot}`, lines 2436–2441): `quadGameOp` and
  `quadGameOp_polyakEG_linear_rate`.
- Section 5.1 (`\label{fig:holder-continuous-root}`, lines 2486–2516): `holderNonGradOp`,
  `holderWith_holderNonGradOp`, `isMonotoneOperator_holderNonGradOp`,
  `not_exists_hasGradientAt_holderNonGradOp`, and $\mathbb{R}^{2000}$ rate instantiations.
- Section 5.1 (`\label{fig:nonlinear-sinh}`, lines 2537–2550): `sinhSaddleOp` instantiations.
- Section 4 & Section 5.2 (lines 1242–1461, 2150–2412, 2593–2621): `interpHeteroF` and
  `nonInterpStochF` stochastic non-vacuity instantiations.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2609_26581

/-! ### 1. Quadratic Min-Max Game (`arxiv_final.tex:2436-2441`) -/

section QuadraticMinMaxGame

/-- Saddle gradient operator $F(y, z) = (y + 5z, -5y + 50z)$ of the 2D quadratic min-max game
$g(y, z) = \frac{1}{2} y^2 + 5 y z - 25 z^2$ on `WithLp 2 (ℝ × ℝ)`. -/
def quadGameOp (p : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (p.fst + 5 * p.snd, -5 * p.fst + 50 * p.snd)

theorem quadGameOp_def (p : WithLp 2 (ℝ × ℝ)) :
    quadGameOp p = WithLp.toLp 2 (p.fst + 5 * p.snd, -5 * p.fst + 50 * p.snd) := rfl

@[simp, grind =]
theorem quadGameOp_fst (p : WithLp 2 (ℝ × ℝ)) :
    (quadGameOp p).fst = p.fst + 5 * p.snd := rfl

@[simp, grind =]
theorem quadGameOp_snd (p : WithLp 2 (ℝ × ℝ)) :
    (quadGameOp p).snd = -5 * p.fst + 50 * p.snd := rfl

@[simp, grind =]
theorem quadGameOp_zero : quadGameOp 0 = 0 := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

/-- `quadGameOp` is `1`-strongly monotone on `WithLp 2 (ℝ × ℝ)`. -/
theorem isStronglyMonotoneOperator_one_quadGameOp :
    IsStronglyMonotoneOperator 1 quadGameOp := by
  rw [isStronglyMonotoneOperator_iff]
  intro p q
  rw [one_mul, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
  change ‖p.fst - q.fst‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2 ≤
    ⟪(quadGameOp p).fst - (quadGameOp q).fst, p.fst - q.fst⟫_ℝ +
      ⟪(quadGameOp p).snd - (quadGameOp q).snd, p.snd - q.snd⟫_ℝ
  simp only [quadGameOp_fst, quadGameOp_snd, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (p.snd - q.snd)]

/-- `(0, 0)` is the unique root of `quadGameOp`. -/
theorem quadGameOp_eq_zero_iff (p : WithLp 2 (ℝ × ℝ)) :
    quadGameOp p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, quadGameOp_zero]⟩
  have hsm := isStronglyMonotoneOperator_one_quadGameOp p 0
  rw [h, quadGameOp_zero, sub_zero, sub_zero, inner_zero_left, one_mul] at hsm
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg p])

/-- `quadGameOp` is globally `55`-Lipschitz on `WithLp 2 (ℝ × ℝ)`. -/
theorem lipschitzWith_quadGameOp : LipschitzWith 55 quadGameOp := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have hsq : ‖quadGameOp p - quadGameOp q‖ ^ 2 ≤ (55 * ‖p - q‖) ^ 2 := by
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(quadGameOp p).fst - (quadGameOp q).fst‖ ^ 2 +
        ‖(quadGameOp p).snd - (quadGameOp q).snd‖ ^ 2 ≤
      55 ^ 2 * (‖p.fst - q.fst‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2)
    simp only [quadGameOp_fst, quadGameOp_snd, Real.norm_eq_abs, sq_abs]
    set dx := p.fst - q.fst
    set dy := p.snd - q.snd
    nlinarith [sq_nonneg (20 * dx - 12 * dy), sq_nonneg dx, sq_nonneg dy]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Linear convergence of `PolyakEG` with $\gamma_k = 1 / (3 \cdot 55)$ on `quadGameOp` starting
from $(1, 1)$: `‖x_{k+1} - 0‖ ^ 2 ≤ (1 - 1 / 220) ^ (k + 1) * 2`. -/
theorem quadGameOp_polyakEG_linear_rate (k : ℕ) :
    let x₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
    ‖polyakEGIter quadGameOp (fun _ ↦ 1 / (3 * (55 : ℝ))) x₀ (k + 1) - 0‖ ^ 2 ≤
      (1 - 1 / (4 * (55 : ℝ))) ^ (k + 1) * 2 := by
  intro x₀
  have hrate := polyakEG_lipschitz_strongMonotone_one_third
    (L := 55) (μ := 1) (x₀ := x₀) (xStar := 0)
    isStronglyMonotoneOperator_one_quadGameOp one_pos lipschitzWith_quadGameOp
    (by norm_num) quadGameOp_zero k
  have hx₀ : ‖x₀ - 0‖ ^ 2 = 2 := by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, x₀]
    norm_num
  simpa only [NNReal.coe_ofNat, one_div_div, hx₀] using hrate

end QuadraticMinMaxGame

/-! ### 2. Hölder-Continuous Non-Gradient Operator (`arxiv_final.tex:2486-2505`) -/

section HolderNonGradientOperator

/-- Coordinate-free Hölder-continuous non-gradient monotone operator on `WithLp 2 (E × E)`:
$F(p) = \|p\|^{\nu - 1} (p_1 + \rho p_2, p_2 - \rho p_1)$ for $p \ne 0$ and $F(0) = 0$.
Specializing `E = EuclideanSpace ℝ (Fin 1000)` yields the $\mathbb{R}^{2000}$ benchmark. -/
noncomputable def holderNonGradOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν ρ : ℝ) (p : WithLp 2 (E × E)) : WithLp 2 (E × E) :=
  have := Classical.propDecidable (p = 0)
  if p = 0 then 0
  else ‖p‖ ^ (ν - 1) • WithLp.toLp 2 (p.fst + ρ • p.snd, p.snd - ρ • p.fst)

/-- Helper skew-rotation map `J (u, v) = (v, -u)` on `WithLp 2 (E × E)`. -/
private def skewRot {E : Type*} [Neg E] (p : WithLp 2 (E × E)) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (p.snd, -p.fst)

private lemma skewRot_norm_sq {E : Type*} [NormedAddCommGroup E] (p : WithLp 2 (E × E)) :
    ‖skewRot p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp [skewRot, add_comm]

private lemma skewRot_norm {E : Type*} [NormedAddCommGroup E] (p : WithLp 2 (E × E)) :
    ‖skewRot p‖ = ‖p‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (skewRot_norm_sq p)

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem holderNonGradOp_def (ν ρ : ℝ) (p : WithLp 2 (E × E)) :
    holderNonGradOp ν ρ p =
      have := Classical.propDecidable (p = 0)
      if p = 0 then 0
      else ‖p‖ ^ (ν - 1) • WithLp.toLp 2 (p.fst + ρ • p.snd, p.snd - ρ • p.fst) := rfl

@[simp, grind =]
theorem holderNonGradOp_zero (ν ρ : ℝ) : holderNonGradOp ν ρ (0 : WithLp 2 (E × E)) = 0 := by
  simp [holderNonGradOp_def]

/-- Evaluation formula for `holderNonGradOp` away from the origin. -/
theorem holderNonGradOp_of_ne_zero {ν ρ : ℝ} {p : WithLp 2 (E × E)} (hp : p ≠ 0) :
    holderNonGradOp ν ρ p =
      ‖p‖ ^ (ν - 1) • WithLp.toLp 2 (p.fst + ρ • p.snd, p.snd - ρ • p.fst) := by
  simp [holderNonGradOp_def, hp]

private lemma inner_self_skewRot (p : WithLp 2 (E × E)) : ⟪p, skewRot p⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  simp [skewRot, real_inner_comm]

private lemma inner_skewRot_symm (p q : WithLp 2 (E × E)) :
    ⟪skewRot p, q⟫_ℝ = -⟪p, skewRot q⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪p.snd, q.fst⟫_ℝ + ⟪-p.fst, q.snd⟫_ℝ = -(⟪p.fst, q.snd⟫_ℝ + ⟪p.snd, -q.fst⟫_ℝ)
  simp only [inner_neg_left, inner_neg_right]
  ring

private lemma holderNonGradOp_eq_add_smul {ν ρ : ℝ} {p : WithLp 2 (E × E)} (hp : p ≠ 0) :
    holderNonGradOp ν ρ p = ‖p‖ ^ (ν - 1) • p + (ρ * ‖p‖ ^ (ν - 1)) • skewRot p := by
  rw [holderNonGradOp_of_ne_zero hp]
  apply WithLp.ofLp_injective 2
  ext <;> simp [skewRot, smul_add, smul_sub, mul_smul] <;> module

private lemma norm_add_smul_skewRot (ρ : ℝ) (u : WithLp 2 (E × E)) :
    ‖u + ρ • skewRot u‖ = Real.sqrt (1 + ρ ^ 2) * ‖u‖ := by
  have hsq : ‖u + ρ • skewRot u‖ ^ 2 = (Real.sqrt (1 + ρ ^ 2) * ‖u‖) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, inner_self_skewRot, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, skewRot_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- `0` is the unique root of `holderNonGradOp ν ρ` for every `ν, ρ : ℝ`. -/
theorem holderNonGradOp_eq_zero_iff (ν ρ : ℝ) (p : WithLp 2 (E × E)) :
    holderNonGradOp ν ρ p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, holderNonGradOp_zero]⟩
  by_contra hp
  rw [holderNonGradOp_of_ne_zero hp] at h
  have hnorm : ‖‖p‖ ^ (ν - 1) • WithLp.toLp 2 (p.fst + ρ • p.snd, p.snd - ρ • p.fst)‖ = 0 := by
    rw [h, norm_zero]
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_eq_zero] at hnorm
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rcases hnorm with h1 | h2
  · exact (Real.rpow_pos_of_pos hp_pos _).ne' h1
  · have hrot : ‖p + ρ • skewRot p‖ = 0 := by
      convert h2 using 2
      apply WithLp.ofLp_injective 2
      ext <;> simp [skewRot, sub_eq_add_neg]
    rw [norm_add_smul_skewRot, mul_eq_zero] at hrot
    rcases hrot with hsqrt | hp0
    · exact (Real.sqrt_pos.mpr (by positivity)).ne' hsqrt
    · exact hp_pos.ne' hp0

/-! #### Global Hölder Continuity of `holderNonGradOp` -/

private lemma rpow_add_le_two_pow_mul_rpow {a b ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    a ^ ν + b ^ ν ≤ 2 ^ (1 - ν) * (a + b) ^ ν := by
  have hconc := (Real.concaveOn_rpow hν0.le hν1).2
    (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hhalf : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hhalf, Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconc
  have h2 : (2 : ℝ) ^ (1 - ν) * (2 : ℝ) ^ ν = 2 := by
    rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ν := Real.rpow_pos_of_pos two_pos _
  rw [le_div_iff₀ h2pos] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc (Real.rpow_nonneg two_pos.le (1 - ν))
  have hlhs : 2 ^ (1 - ν) * ((1 / 2 * a ^ ν + 1 / 2 * b ^ ν) * 2 ^ ν) = a ^ ν + b ^ ν := by
    calc 2 ^ (1 - ν) * ((1 / 2 * a ^ ν + 1 / 2 * b ^ ν) * 2 ^ ν)
        = (1 / 2 * a ^ ν + 1 / 2 * b ^ ν) * (2 ^ (1 - ν) * 2 ^ ν) := by ring
      _ = (1 / 2 * a ^ ν + 1 / 2 * b ^ ν) * 2 := by rw [h2]
      _ = a ^ ν + b ^ ν := by ring
  linarith

private lemma rpow_sub_le_rpow_sub {a b ν : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    a ^ ν - b ^ ν ≤ (a - b) ^ ν := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hν0.ne']
  rcases eq_or_lt_of_le hba with rfl | hba_lt
  · simp [Real.zero_rpow hν0.ne']
  have ha_pos : 0 < a := hb_pos.trans hba_lt
  have hsub_pos : 0 < a - b := sub_pos.mpr hba_lt
  set t := b / a
  have ht0 : 0 < t := div_pos hb_pos ha_pos
  have ht1 : t < 1 := (div_lt_one ha_pos).mpr hba_lt
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hle1 : t ≤ t ^ ν := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hν1
  have hle2 : 1 - t ≤ (1 - t) ^ ν := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h1t (by linarith) hν1
  have hdiv : 1 - t ^ ν ≤ (1 - t) ^ ν := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg ha_pos.le ν)
  have hb_eq : a ^ ν * t ^ ν = b ^ ν := by
    rw [← Real.mul_rpow ha_pos.le ht0.le, mul_div_cancel₀ b ha_pos.ne']
  have hab_eq : a ^ ν * (1 - t) ^ ν = (a - b) ^ ν := by
    rw [← Real.mul_rpow ha_pos.le h1t.le, mul_sub, mul_one, mul_div_cancel₀ b ha_pos.ne']
  linarith

private lemma radial_rpow_norm_sq_ordered {x y : E} {ν : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hba : ‖y‖ ≤ ‖x‖) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ‖‖x‖ ^ (ν - 1) • x - ‖y‖ ^ (ν - 1) • y‖ ^ 2 ≤
      (2 ^ (1 - ν) * ‖x - y‖ ^ ν) ^ 2 := by
  set a := ‖x‖
  set b := ‖y‖
  set d := ‖x - y‖
  have ha : 0 < a := norm_pos_iff.mpr hx
  have hb : 0 < b := norm_pos_iff.mpr hy
  have hd : 0 ≤ d := norm_nonneg _
  have hinner_id : 2 * ⟪x, y⟫_ℝ = a ^ 2 + b ^ 2 - d ^ 2 := by
    have h1 : d ^ 2 = a ^ 2 - 2 * ⟪x, y⟫_ℝ + b ^ 2 := norm_sub_sq_real x y
    linarith
  have hid : ‖a ^ (ν - 1) • x - b ^ (ν - 1) • y‖ ^ 2 =
      (a ^ ν - b ^ ν) ^ 2 + (a * b) ^ (ν - 1) * (d ^ 2 - (a - b) ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hb.le _),
      real_inner_smul_left, real_inner_smul_right]
    have ha2 : (a ^ (ν - 1) * a) ^ 2 = a ^ (2 * ν) := by
      rw [← Real.rpow_add_one ha.ne', sub_add_cancel, ← Real.rpow_natCast,
        ← Real.rpow_mul ha.le]
      congr 1; push_cast; ring
    have hb2 : (b ^ (ν - 1) * b) ^ 2 = b ^ (2 * ν) := by
      rw [← Real.rpow_add_one hb.ne', sub_add_cancel, ← Real.rpow_natCast,
        ← Real.rpow_mul hb.le]
      congr 1; push_cast; ring
    have hab : a ^ (ν - 1) * b ^ (ν - 1) = (a * b) ^ (ν - 1) :=
      (Real.mul_rpow ha.le hb.le).symm
    have haν : a ^ (2 * ν) = (a ^ ν) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    have hbν : b ^ (2 * ν) = (b ^ ν) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; push_cast; ring
    have hab_pow : (a * b) ^ (ν - 1) * (a * b) = a ^ ν * b ^ ν := by
      rw [← Real.rpow_add_one (mul_pos ha hb).ne', sub_add_cancel, Real.mul_rpow ha.le hb.le]
    calc (a ^ (ν - 1) * a) ^ 2 - 2 * (a ^ (ν - 1) * (b ^ (ν - 1) * ⟪x, y⟫_ℝ)) +
          (b ^ (ν - 1) * b) ^ 2
        = (a ^ ν) ^ 2 + (b ^ ν) ^ 2 -
            (a ^ (ν - 1) * b ^ (ν - 1)) * (2 * ⟪x, y⟫_ℝ) := by rw [ha2, hb2, haν, hbν]; ring
      _ = (a ^ ν) ^ 2 + (b ^ ν) ^ 2 -
            (a * b) ^ (ν - 1) * (a ^ 2 + b ^ 2 - d ^ 2) := by rw [hab, hinner_id]
      _ = (a ^ ν - b ^ ν) ^ 2 + (a * b) ^ (ν - 1) * (d ^ 2 - (a - b) ^ 2) := by
          linear_combination -2 * hab_pow
  set w₁ := (a - b) ^ 2
  set w₂ := (a + b) ^ 2
  set w := d ^ 2
  have hw₁_nonneg : 0 ≤ w₁ := sq_nonneg _
  have hw₁_le : w₁ ≤ w := by
    have hab_sub : a - b ≤ d := by
      simpa only [a, b, d] using norm_sub_norm_le x y
    exact sq_le_sq₀ (sub_nonneg.mpr hba) hd |>.mpr hab_sub
  have hw_le₂ : w ≤ w₂ := by
    have hab_add : d ≤ a + b := by
      simpa only [a, b, d] using norm_sub_le x y
    exact sq_le_sq₀ hd (by positivity) |>.mpr hab_add
  have hw₁_lt_w₂ : w₁ < w₂ := by
    dsimp only [w₁, w₂]; nlinarith
  set θ := (w - w₁) / (w₂ - w₁)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hw₁_le) (sub_pos.mpr hw₁_lt_w₂).le
  have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hw₁_lt_w₂)).mpr (sub_le_sub_right hw_le₂ w₁)
  have hw_comb : (1 - θ) * w₁ + θ * w₂ = w := by
    dsimp only [θ]; field_simp [(sub_pos.mpr hw₁_lt_w₂).ne']; ring
  have hconc := (Real.concaveOn_rpow hν0.le hν1).2
    (Set.mem_Ici.mpr hw₁_nonneg) (Set.mem_Ici.mpr (sq_nonneg (a + b)))
    (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at hconc
  rw [hw_comb] at hconc
  have h4pos : (0 : ℝ) < 4 ^ (1 - ν) := Real.rpow_pos_of_pos (by norm_num) _
  have h4_eq : (4 : ℝ) ^ (1 - ν) = (2 ^ (1 - ν)) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1; push_cast; ring
  have hw_rpow : w ^ ν = d ^ (2 * ν) := by
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
    norm_num
  have hrhs_eq : (2 ^ (1 - ν) * d ^ ν) ^ 2 = 4 ^ (1 - ν) * w ^ ν := by
    rw [mul_pow, ← h4_eq, hw_rpow, ← Real.rpow_natCast (d ^ ν), ← Real.rpow_mul hd]
    congr 2; push_cast; ring
  have hend1 : (a ^ ν - b ^ ν) ^ 2 ≤ 4 ^ (1 - ν) * w₁ ^ ν := by
    have hsub1 : 0 ≤ a ^ ν - b ^ ν := sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hν0.le)
    have hsub2 := rpow_sub_le_rpow_sub hb.le hba hν0 hν1
    have hsq1 : (a ^ ν - b ^ ν) ^ 2 ≤ ((a - b) ^ ν) ^ 2 :=
      (sq_le_sq₀ hsub1 (Real.rpow_nonneg (sub_nonneg.mpr hba) _)).mpr hsub2
    have hw₁_rpow : w₁ ^ ν = ((a - b) ^ ν) ^ 2 := by
      dsimp only [w₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hba), ← Real.rpow_natCast,
        ← Real.rpow_mul (sub_nonneg.mpr hba)]
      congr 1; push_cast; ring
    have h4_ge : 1 ≤ (4 : ℝ) ^ (1 - ν) := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hν1)
    rw [hw₁_rpow]
    nlinarith [sq_nonneg ((a - b) ^ ν)]
  have hend2 : (a ^ ν - b ^ ν) ^ 2 + (a * b) ^ (ν - 1) * (w₂ - w₁) ≤ 4 ^ (1 - ν) * w₂ ^ ν := by
    have hw21 : w₂ - w₁ = 4 * (a * b) := by dsimp only [w₁, w₂]; ring
    have hprod : (a * b) ^ (ν - 1) * (4 * (a * b)) = 4 * (a * b) ^ ν := by
      have hab_pos : 0 < a * b := mul_pos ha hb
      calc (a * b) ^ (ν - 1) * (4 * (a * b))
          = 4 * ((a * b) ^ (ν - 1) * (a * b)) := by ring
        _ = 4 * (a * b) ^ ν := by rw [← Real.rpow_add_one hab_pos.ne', sub_add_cancel]
    have hab_rpow : (a * b) ^ ν = a ^ ν * b ^ ν := Real.mul_rpow ha.le hb.le
    have hlhs2 : (a ^ ν - b ^ ν) ^ 2 + (a * b) ^ (ν - 1) * (w₂ - w₁) = (a ^ ν + b ^ ν) ^ 2 := by
      rw [hw21, hprod, hab_rpow]; ring
    have hw₂_rpow : w₂ ^ ν = ((a + b) ^ ν) ^ 2 := by
      dsimp only [w₂]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have hsum_le := rpow_add_le_two_pow_mul_rpow ha.le hb.le hν0 hν1
    rw [hlhs2, hw₂_rpow]
    calc (a ^ ν + b ^ ν) ^ 2
        ≤ (2 ^ (1 - ν) * (a + b) ^ ν) ^ 2 :=
          (sq_le_sq₀ (by positivity) (by positivity)).mpr hsum_le
      _ = 4 ^ (1 - ν) * ((a + b) ^ ν) ^ 2 := by rw [mul_pow, ← h4_eq]
  have hlin : (a ^ ν - b ^ ν) ^ 2 + (a * b) ^ (ν - 1) * (w - w₁) =
      (1 - θ) * (a ^ ν - b ^ ν) ^ 2 +
        θ * ((a ^ ν - b ^ ν) ^ 2 + (a * b) ^ (ν - 1) * (w₂ - w₁)) := by
    have h1θ : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
    have hθw : θ * (w₂ - w₁) = w - w₁ := by
      dsimp only [θ]; field_simp [(sub_pos.mpr hw₁_lt_w₂).ne']
    calc (a ^ ν - b ^ ν) ^ 2 + (a * b) ^ (ν - 1) * (w - w₁)
        = ((1 - θ) + θ) * (a ^ ν - b ^ ν) ^ 2 +
            (a * b) ^ (ν - 1) * (θ * (w₂ - w₁)) := by rw [h1θ, hθw, one_mul]
      _ = _ := by ring
  rw [hid, hrhs_eq, hlin]
  calc (1 - θ) * (a ^ ν - b ^ ν) ^ 2 +
        θ * ((a ^ ν - b ^ ν) ^ 2 + (a * b) ^ (ν - 1) * (w₂ - w₁))
      ≤ (1 - θ) * (4 ^ (1 - ν) * w₁ ^ ν) + θ * (4 ^ (1 - ν) * w₂ ^ ν) :=
        add_le_add (mul_le_mul_of_nonneg_left hend1 (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left hend2 hθ0)
    _ = 4 ^ (1 - ν) * ((1 - θ) * w₁ ^ ν + θ * w₂ ^ ν) := by ring
    _ ≤ 4 ^ (1 - ν) * w ^ ν := mul_le_mul_of_nonneg_left hconc h4pos.le

/-- Elementary radial Hölder inequality on any real inner product space:
`‖‖x‖ ^ (ν - 1) • x - ‖y‖ ^ (ν - 1) • y‖ ≤ 2 ^ (1 - ν) * ‖x - y‖ ^ ν` for `0 < ν ≤ 1` and
`x, y ≠ 0`. -/
theorem norm_rpow_sub_one_smul_sub_le {x y : E} {ν : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ‖‖x‖ ^ (ν - 1) • x - ‖y‖ ^ (ν - 1) • y‖ ≤ 2 ^ (1 - ν) * ‖x - y‖ ^ ν := by
  rcases le_total ‖y‖ ‖x‖ with hba | hab
  · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (radial_rpow_norm_sq_ordered hx hy hba hν0 hν1)
  · rw [norm_sub_rev x y, norm_sub_rev (‖x‖ ^ (ν - 1) • x) (‖y‖ ^ (ν - 1) • y)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (radial_rpow_norm_sq_ordered hy hx hab hν0 hν1)

/-- `holderNonGradOp ν ρ` is globally `(2 ^ (1 - ν) * √(1 + ρ²), ν)`-Hölder continuous for every
`0 < ν ≤ 1` and `ρ : ℝ`. -/
theorem holderWith_holderNonGradOp {ν ρ : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    HolderWith
      (Real.toNNReal (2 ^ (1 - ν) * Real.sqrt (1 + ρ ^ 2)))
      (⟨ν, hν0.le⟩ : ℝ≥0)
      (holderNonGradOp (E := E) ν ρ) := by
  refine MonotoneEquation.holderWith_iff_norm_sub_le.mpr ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have h2_ge : 1 ≤ (2 : ℝ) ^ (1 - ν) := Real.one_le_rpow one_le_two (sub_nonneg.mpr hν1)
  intro p q
  by_cases hp : p = 0
  · subst hp
    rw [holderNonGradOp_zero, zero_sub, zero_sub, norm_neg, norm_neg]
    by_cases hq : q = 0
    · subst hq; simp only [holderNonGradOp_zero, norm_zero]; positivity
    · rw [holderNonGradOp_of_ne_zero hq]
      have hrot : WithLp.toLp 2 (q.fst + ρ • q.snd, q.snd - ρ • q.fst) = q + ρ • skewRot q := by
        apply WithLp.ofLp_injective 2; ext <;> simp [skewRot, sub_eq_add_neg]
      rw [hrot, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        norm_add_smul_skewRot]
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hq_pow : ‖q‖ ^ (ν - 1) * ‖q‖ = ‖q‖ ^ ν := by
        rw [← Real.rpow_add_one hq_pos.ne', sub_add_cancel]
      calc ‖q‖ ^ (ν - 1) * (Real.sqrt (1 + ρ ^ 2) * ‖q‖)
          = Real.sqrt (1 + ρ ^ 2) * (‖q‖ ^ (ν - 1) * ‖q‖) := by ring
        _ = 1 * Real.sqrt (1 + ρ ^ 2) * ‖q‖ ^ ν := by rw [hq_pow]; ring
        _ ≤ 2 ^ (1 - ν) * Real.sqrt (1 + ρ ^ 2) * ‖q‖ ^ ν := by gcongr
  by_cases hq : q = 0
  · subst hq
    rw [holderNonGradOp_zero, sub_zero, sub_zero, holderNonGradOp_of_ne_zero hp]
    have hrot : WithLp.toLp 2 (p.fst + ρ • p.snd, p.snd - ρ • p.fst) = p + ρ • skewRot p := by
      apply WithLp.ofLp_injective 2; ext <;> simp [skewRot, sub_eq_add_neg]
    rw [hrot, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      norm_add_smul_skewRot]
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hp_pow : ‖p‖ ^ (ν - 1) * ‖p‖ = ‖p‖ ^ ν := by
      rw [← Real.rpow_add_one hp_pos.ne', sub_add_cancel]
    calc ‖p‖ ^ (ν - 1) * (Real.sqrt (1 + ρ ^ 2) * ‖p‖)
        = Real.sqrt (1 + ρ ^ 2) * (‖p‖ ^ (ν - 1) * ‖p‖) := by ring
      _ = 1 * Real.sqrt (1 + ρ ^ 2) * ‖p‖ ^ ν := by rw [hp_pow]; ring
      _ ≤ 2 ^ (1 - ν) * Real.sqrt (1 + ρ ^ 2) * ‖p‖ ^ ν := by gcongr
  · set u := ‖p‖ ^ (ν - 1) • p
    set v := ‖q‖ ^ (ν - 1) • q
    have hu_eq : holderNonGradOp ν ρ p = u + ρ • skewRot u := by
      rw [holderNonGradOp_eq_add_smul hp]
      apply WithLp.ofLp_injective 2
      ext <;> simp [u, skewRot, mul_smul]
    have hv_eq : holderNonGradOp ν ρ q = v + ρ • skewRot v := by
      rw [holderNonGradOp_eq_add_smul hq]
      apply WithLp.ofLp_injective 2
      ext <;> simp [v, skewRot, mul_smul]
    have hlin : (u + ρ • skewRot u) - (v + ρ • skewRot v) = (u - v) + ρ • skewRot (u - v) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [skewRot, sub_eq_add_neg, smul_add] <;> abel
    rw [hu_eq, hv_eq, hlin, norm_add_smul_skewRot]
    have hrad := norm_rpow_sub_one_smul_sub_le hp hq hν0 hν1
    calc Real.sqrt (1 + ρ ^ 2) * ‖u - v‖
        ≤ Real.sqrt (1 + ρ ^ 2) * (2 ^ (1 - ν) * ‖p - q‖ ^ ν) :=
          mul_le_mul_of_nonneg_left hrad (Real.sqrt_nonneg _)
      _ = 2 ^ (1 - ν) * Real.sqrt (1 + ρ ^ 2) * ‖p - q‖ ^ ν := by ring

/-! #### Monotonicity of `holderNonGradOp` -/

private lemma sinh_div_monotoneOn :
    MonotoneOn (fun t : ℝ ↦ Real.sinh t / t) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact Real.continuous_sinh.continuousOn.div continuousOn_id fun t ht ↦ ne_of_gt ht
  · intro t ht
    rw [interior_Ioi] at ht
    exact ((Real.hasDerivAt_sinh t).div (hasDerivAt_id t)
      ht.ne').differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s / s)
        ((Real.cosh t * t - Real.sinh t * 1) / t ^ 2) t :=
      (Real.hasDerivAt_sinh t).div (hasDerivAt_id t) ht.ne'
    rw [hd.deriv]
    refine div_nonneg ?_ (sq_nonneg t)
    have hstrict : StrictMonoOn (fun s : ℝ ↦ s * Real.cosh s - Real.sinh s) (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun s hs ↦ ?_
      rw [interior_Ici] at hs
      have hd2 : HasDerivAt (fun r : ℝ ↦ r * Real.cosh r - Real.sinh r)
          ((1 * Real.cosh s + s * Real.sinh s) - Real.cosh s) s :=
        ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
      rw [hd2.deriv]
      have hsinh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
      linarith [mul_pos hs hsinh_pos]
    have h0 := (hstrict.monotoneOn) (Set.mem_Ici.mpr le_rfl) (le_of_lt ht) (le_of_lt ht)
    simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith

private lemma sinh_sq_ratio_ge {u ν : ℝ} (hu : 0 < u) (hν0 : 0 < ν) (hν1 : ν < 1) :
    ((1 - ν) / (1 + ν)) ^ 2 * Real.sinh ((1 + ν) * u / 2) ^ 2 ≥
      Real.sinh ((1 - ν) * u / 2) ^ 2 := by
  set x := (1 + ν) * u / 2
  set y := (1 - ν) * u / 2
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hy_le_x : y ≤ x := by dsimp only [x, y]; nlinarith
  have hmono := sinh_div_monotoneOn hy_pos (hy_pos.trans_le hy_le_x) hy_le_x
  have hx_pos : 0 < x := hy_pos.trans_le hy_le_x
  have hratio : Real.sinh y / y ≤ Real.sinh x / x := hmono
  have hlin : Real.sinh y ≤ ((1 - ν) / (1 + ν)) * Real.sinh x := by
    have hmul := (div_le_div_iff₀ hy_pos hx_pos).mp hratio
    have hxy_eq : y / x = (1 - ν) / (1 + ν) := by
      dsimp only [x, y]; field_simp [hu.ne', (show 1 + ν ≠ 0 by linarith)]
    rw [← hxy_eq, div_mul_eq_mul_div, le_div_iff₀ hx_pos]
    linarith
  have hsq := (sq_le_sq₀ (Real.sinh_nonneg_iff.mpr hy_pos.le)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hν1.le) (by linarith))
      (Real.sinh_nonneg_iff.mpr hx_pos.le))).mpr hlin
  rw [mul_pow] at hsq
  exact hsq

private lemma rpow_mono_ratio_ineq {r ν ρ : ℝ} (hr : 1 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hρ : |ρ| ≤ 2 * Real.sqrt ν / (1 - ν)) :
    ρ ^ 2 * (r ^ ν - r) ^ 2 ≤ (r ^ (2 * ν) - 1) * (r ^ 2 - 1) := by
  set u := Real.log r
  have hu : 0 < u := Real.log_pos hr
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr_eq : r = Real.exp u := (Real.exp_log hr_pos).symm
  have h1 : r ^ (2 * ν) - 1 = 2 * Real.exp (ν * u) * Real.sinh (ν * u) := by
    rw [hr_eq, ← Real.exp_mul, Real.sinh_eq]
    have hprod : Real.exp (ν * u) * Real.exp (ν * u) = Real.exp (u * (2 * ν)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg : Real.exp (ν * u) * Real.exp (-(ν * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have h2 : r ^ 2 - 1 = 2 * Real.exp u * Real.sinh u := by
    rw [hr_eq, Real.sinh_eq]
    have hprod : Real.exp u * Real.exp u = Real.exp u ^ 2 := (sq _).symm
    have hneg : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have h3 : r - r ^ ν = 2 * Real.exp ((1 + ν) * u / 2) * Real.sinh ((1 - ν) * u / 2) := by
    rw [hr_eq, ← Real.exp_mul, Real.sinh_eq]
    have hprod : Real.exp ((1 + ν) * u / 2) * Real.exp ((1 - ν) * u / 2) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg : Real.exp ((1 + ν) * u / 2) * Real.exp (-((1 - ν) * u / 2)) =
        Real.exp (u * ν) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hsinh_prod : 2 * Real.sinh (ν * u) * Real.sinh u =
      Real.cosh ((1 + ν) * u) - Real.cosh ((1 - ν) * u) := by
    rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
    have he1 : Real.exp (ν * u) * Real.exp u = Real.exp ((1 + ν) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(ν * u)) * Real.exp (-u) = Real.exp (-((1 + ν) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (ν * u) * Real.exp (-u) = Real.exp (-((1 - ν) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he4 : Real.exp (-(ν * u)) * Real.exp u = Real.exp ((1 - ν) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * ((Real.exp (ν * u) - Real.exp (-(ν * u))) / 2) *
          ((Real.exp u - Real.exp (-u)) / 2)
        = (Real.exp (ν * u) * Real.exp u + Real.exp (-(ν * u)) * Real.exp (-u) -
            Real.exp (ν * u) * Real.exp (-u) - Real.exp (-(ν * u)) * Real.exp u) / 2 := by ring
      _ = _ := by rw [he1, he2, he3, he4]; ring
  have hcosh_diff : Real.cosh ((1 + ν) * u) - Real.cosh ((1 - ν) * u) =
      2 * (Real.sinh ((1 + ν) * u / 2) ^ 2 - Real.sinh ((1 - ν) * u / 2) ^ 2) := by
    have hc1 := Real.cosh_two_mul ((1 + ν) * u / 2)
    have hc2 := Real.cosh_two_mul ((1 - ν) * u / 2)
    have hs1 := Real.cosh_sq_sub_sinh_sq ((1 + ν) * u / 2)
    have hs2 := Real.cosh_sq_sub_sinh_sq ((1 - ν) * u / 2)
    have harg1 : 2 * ((1 + ν) * u / 2) = (1 + ν) * u := by ring
    have harg2 : 2 * ((1 - ν) * u / 2) = (1 - ν) * u := by ring
    rw [harg1] at hc1; rw [harg2] at hc2
    linarith
  have hρ_sq : ρ ^ 2 ≤ 4 * ν / (1 - ν) ^ 2 := by
    have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
    have hsq := (sq_le_sq₀ (abs_nonneg ρ) (by positivity)).mpr hρ
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hν0.le] at hsq
    linarith
  have hcoeff : ρ ^ 2 + 1 ≤ ((1 + ν) / (1 - ν)) ^ 2 := by
    have h1mν_pos : 0 < (1 - ν) ^ 2 := sq_pos_of_pos (sub_pos.mpr hν1)
    have h4 : ((1 + ν) / (1 - ν)) ^ 2 = 4 * ν / (1 - ν) ^ 2 + 1 := by
      field_simp [h1mν_pos.ne']; ring
    linarith
  have hexp_id : (Real.exp ((1 + ν) * u / 2)) ^ 2 = Real.exp (ν * u) * Real.exp u := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hrhs_fact : (r ^ (2 * ν) - 1) * (r ^ 2 - 1) =
      4 * Real.exp ((1 + ν) * u / 2) ^ 2 *
        (Real.sinh ((1 + ν) * u / 2) ^ 2 - Real.sinh ((1 - ν) * u / 2) ^ 2) := by
    rw [h1, h2, hexp_id]
    calc (2 * Real.exp (ν * u) * Real.sinh (ν * u)) * (2 * Real.exp u * Real.sinh u)
        = (Real.exp (ν * u) * Real.exp u) * (2 * (2 * Real.sinh (ν * u) * Real.sinh u)) := by ring
      _ = (Real.exp (ν * u) * Real.exp u) *
            (4 * (Real.sinh ((1 + ν) * u / 2) ^ 2 - Real.sinh ((1 - ν) * u / 2) ^ 2)) := by
          rw [hsinh_prod, hcosh_diff]; ring
      _ = _ := by ring
  have hlhs_fact : ρ ^ 2 * (r ^ ν - r) ^ 2 =
      4 * Real.exp ((1 + ν) * u / 2) ^ 2 * (ρ ^ 2 * Real.sinh ((1 - ν) * u / 2) ^ 2) := by
    have hsq3 : (r ^ ν - r) ^ 2 = (r - r ^ ν) ^ 2 := by ring
    rw [hsq3, h3]; ring
  have hsinh_ineq := sinh_sq_ratio_ge hu hν0 hν1
  have h1pν : (1 + ν) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have h1mν : (1 - ν) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hν1).ne'
  have hmain : ρ ^ 2 * Real.sinh ((1 - ν) * u / 2) ^ 2 ≤
      Real.sinh ((1 + ν) * u / 2) ^ 2 - Real.sinh ((1 - ν) * u / 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (Real.sinh ((1 - ν) * u / 2)))
    have h2 : ((1 + ν) / (1 - ν)) ^ 2 *
        (((1 - ν) / (1 + ν)) ^ 2 * Real.sinh ((1 + ν) * u / 2) ^ 2) =
        Real.sinh ((1 + ν) * u / 2) ^ 2 := by
      field_simp [h1pν, h1mν]
    have h3 := mul_le_mul_of_nonneg_left hsinh_ineq (show 0 ≤ ((1 + ν) / (1 - ν)) ^ 2 by
      positivity)
    linarith
  rw [hlhs_fact, hrhs_fact]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

private lemma inner_skewRot_sq_le {p q : WithLp 2 (E × E)} (hp : p ≠ 0) :
    ⟪skewRot p, q⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 := by
  have ha : 0 < ‖p‖ := norm_pos_iff.mpr hp
  set e₁ := ‖p‖⁻¹ • p
  set e₂ := ‖p‖⁻¹ • skewRot p
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, norm_smul, ha.ne']
  have he₂ : ‖e₂‖ = 1 := by simp [e₂, norm_smul, skewRot_norm, ha.ne']
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := by
    dsimp only [e₁, e₂]
    rw [real_inner_smul_left, real_inner_smul_right, inner_self_skewRot, mul_zero, mul_zero]
  let w := q - ⟪e₁, q⟫_ℝ • e₁ - ⟪e₂, q⟫_ℝ • e₂
  have hw_nonneg : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have hw_expand : ‖w‖ ^ 2 = ‖q‖ ^ 2 - ⟪e₁, q⟫_ℝ ^ 2 - ⟪e₂, q⟫_ℝ ^ 2 := by
    have h1 : ‖(q - ⟪e₁, q⟫_ℝ • e₁) - ⟪e₂, q⟫_ℝ • e₂‖ ^ 2 =
        ‖q - ⟪e₁, q⟫_ℝ • e₁‖ ^ 2 - 2 * ⟪q - ⟪e₁, q⟫_ℝ • e₁, ⟪e₂, q⟫_ℝ • e₂⟫_ℝ +
          ‖⟪e₂, q⟫_ℝ • e₂‖ ^ 2 := norm_sub_sq_real _ _
    have h2 : ‖q - ⟪e₁, q⟫_ℝ • e₁‖ ^ 2 =
        ‖q‖ ^ 2 - 2 * ⟪q, ⟪e₁, q⟫_ℝ • e₁⟫_ℝ + ‖⟪e₁, q⟫_ℝ • e₁‖ ^ 2 := norm_sub_sq_real _ _
    have hi1 : ⟪q, ⟪e₁, q⟫_ℝ • e₁⟫_ℝ = ⟪e₁, q⟫_ℝ ^ 2 := by
      rw [real_inner_smul_right, real_inner_comm q e₁]; ring
    have hi2 : ⟪q - ⟪e₁, q⟫_ℝ • e₁, ⟪e₂, q⟫_ℝ • e₂⟫_ℝ = ⟪e₂, q⟫_ℝ ^ 2 := by
      simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, horth,
        mul_zero, sub_zero, real_inner_comm q e₂]
      ring
    have hn1 : ‖⟪e₁, q⟫_ℝ • e₁‖ ^ 2 = ⟪e₁, q⟫_ℝ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁]; ring
    have hn2 : ‖⟪e₂, q⟫_ℝ • e₂‖ ^ 2 = ⟪e₂, q⟫_ℝ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₂]; ring
    dsimp only [w]; linarith
  have hproj : ⟪e₁, q⟫_ℝ ^ 2 + ⟪e₂, q⟫_ℝ ^ 2 ≤ ‖q‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hproj (sq_nonneg ‖p‖)
  have he1q : ‖p‖ ^ 2 * ⟪e₁, q⟫_ℝ ^ 2 = ⟪p, q⟫_ℝ ^ 2 := by
    simp only [e₁, real_inner_smul_left, mul_pow, inv_pow]
    field_simp [ha.ne']
  have he2q : ‖p‖ ^ 2 * ⟪e₂, q⟫_ℝ ^ 2 = ⟪skewRot p, q⟫_ℝ ^ 2 := by
    simp only [e₂, real_inner_smul_left, mul_pow, inv_pow]
    field_simp [ha.ne']
  linarith

private lemma inner_holderNonGradOp_ordered {p q : WithLp 2 (E × E)} (hp : p ≠ 0) (hq : q ≠ 0)
    (hba : ‖q‖ ≤ ‖p‖) {ν ρ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hρ : |ρ| ≤ 2 * Real.sqrt ν / (1 - ν)) :
    0 ≤ ⟪holderNonGradOp ν ρ p - holderNonGradOp ν ρ q, p - q⟫_ℝ := by
  set a := ‖p‖
  set b := ‖q‖
  set c := ⟪p, q⟫_ℝ
  set s := ⟪skewRot p, q⟫_ℝ
  have ha : 0 < a := norm_pos_iff.mpr hp
  have hb : 0 < b := norm_pos_iff.mpr hq
  rw [holderNonGradOp_eq_add_smul hp, holderNonGradOp_eq_add_smul hq]
  have hcalc : ⟪(a ^ (ν - 1) • p + (ρ * a ^ (ν - 1)) • skewRot p) -
        (b ^ (ν - 1) • q + (ρ * b ^ (ν - 1)) • skewRot q), p - q⟫_ℝ =
      (a ^ (ν + 1) + b ^ (ν + 1) - (a ^ (ν - 1) + b ^ (ν - 1)) * c) +
        ρ * (b ^ (ν - 1) - a ^ (ν - 1)) * s := by
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_sub_right, inner_sub_right,
      inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hqp : ⟪q, p⟫_ℝ = c := (real_inner_comm q p).symm
    have hsp1 : ⟪skewRot p, p⟫_ℝ = 0 := by rw [real_inner_comm, inner_self_skewRot]
    have hsq1 : ⟪skewRot q, q⟫_ℝ = 0 := by rw [real_inner_comm, inner_self_skewRot]
    have hsp2 : ⟪skewRot q, p⟫_ℝ = -s := by
      rw [inner_skewRot_symm, ← real_inner_comm q (skewRot p)]
    rw [hqp, hsp1, hsq1, hsp2]
    have ha1 : a ^ (ν - 1) * a ^ 2 = a ^ (ν + 1) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]; congr 1; push_cast; ring
    have hb1 : b ^ (ν - 1) * b ^ 2 = b ^ (ν + 1) := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_add hb]; congr 1; push_cast; ring
    dsimp only [c, s]
    linear_combination (1 : ℝ) * ha1 + (1 : ℝ) * hb1
  rw [hcalc]
  have hs_bound := inner_skewRot_sq_le (q := q) hp
  have hcs : |c| ≤ a * b := by
    simpa only [c, a, b] using abs_real_inner_le_norm p q
  have hsum_pos : 0 < a ^ (ν - 1) + b ^ (ν - 1) := by positivity
  have hcross_sq : (ρ * (b ^ (ν - 1) - a ^ (ν - 1)) * s) ^ 2 ≤
      (a ^ (ν + 1) + b ^ (ν + 1) - (a ^ (ν - 1) + b ^ (ν - 1)) * c) ^ 2 := by
    have hs_le : ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2 * s ^ 2 ≤
        ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2 * (a ^ 2 * b ^ 2 - c ^ 2) :=
      mul_le_mul_of_nonneg_left hs_bound (by positivity)
    have hquad : (a ^ (ν + 1) + b ^ (ν + 1) - (a ^ (ν - 1) + b ^ (ν - 1)) * c) ^ 2 -
        ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2 * (a ^ 2 * b ^ 2 - c ^ 2) =
        ((a ^ (ν - 1) + b ^ (ν - 1)) ^ 2 + ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2) *
          (c - (a ^ (ν - 1) + b ^ (ν - 1)) * (a ^ (ν + 1) + b ^ (ν + 1)) /
            ((a ^ (ν - 1) + b ^ (ν - 1)) ^ 2 + ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2)) ^ 2 +
          ((a ^ (ν + 1) + b ^ (ν + 1)) ^ 2 -
            ((a ^ (ν - 1) + b ^ (ν - 1)) ^ 2 + ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2) *
              (a ^ 2 * b ^ 2)) *
            (ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2 /
              ((a ^ (ν - 1) + b ^ (ν - 1)) ^ 2 + ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2)) := by
      have hden : (a ^ (ν - 1) + b ^ (ν - 1)) ^ 2 +
          ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2 ≠ 0 := by
        positivity
      field_simp [hden]; ring
    have hdisc_nonneg : 0 ≤ (a ^ (ν + 1) + b ^ (ν + 1)) ^ 2 -
        ((a ^ (ν - 1) + b ^ (ν - 1)) ^ 2 + ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2) *
          (a ^ 2 * b ^ 2) := by
      have hid_diff : (a ^ (ν + 1) + b ^ (ν + 1)) ^ 2 -
          ((a ^ (ν - 1) + b ^ (ν - 1)) ^ 2 + ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2) *
            (a ^ 2 * b ^ 2) =
          (a ^ (2 * ν) - b ^ (2 * ν)) * (a ^ 2 - b ^ 2) -
            ρ ^ 2 * (a ^ ν * b - b ^ ν * a) ^ 2 := by
        have ha1 : a ^ (ν + 1) = a ^ ν * a := Real.rpow_add_one ha.ne' ν
        have hb1 : b ^ (ν + 1) = b ^ ν * b := Real.rpow_add_one hb.ne' ν
        have ha2 : a ^ (2 * ν) = (a ^ ν) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
        have hb2 : b ^ (2 * ν) = (b ^ ν) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; push_cast; ring
        have hab1 : a ^ (ν - 1) * (a * b) = a ^ ν * b := by
          rw [← mul_assoc, ← Real.rpow_add_one ha.ne', sub_add_cancel]
        have hab2 : b ^ (ν - 1) * (a * b) = b ^ ν * a := by
          rw [mul_left_comm, ← Real.rpow_add_one hb.ne', sub_add_cancel, mul_comm]
        have hsq_plus : ((a ^ (ν - 1) + b ^ (ν - 1)) ^ 2) * (a ^ 2 * b ^ 2) =
            (a ^ ν * b + b ^ ν * a) ^ 2 := by
          calc ((a ^ (ν - 1) + b ^ (ν - 1)) ^ 2) * (a ^ 2 * b ^ 2)
              = (a ^ (ν - 1) * (a * b) + b ^ (ν - 1) * (a * b)) ^ 2 := by ring
            _ = (a ^ ν * b + b ^ ν * a) ^ 2 := by rw [hab1, hab2]
        have hsq_minus : ((b ^ (ν - 1) - a ^ (ν - 1)) ^ 2) * (a ^ 2 * b ^ 2) =
            (a ^ ν * b - b ^ ν * a) ^ 2 := by
          calc ((b ^ (ν - 1) - a ^ (ν - 1)) ^ 2) * (a ^ 2 * b ^ 2)
              = (b ^ (ν - 1) * (a * b) - a ^ (ν - 1) * (a * b)) ^ 2 := by ring
            _ = (a ^ ν * b - b ^ ν * a) ^ 2 := by rw [hab1, hab2]; ring
        rw [add_mul, mul_assoc (ρ ^ 2), hsq_plus, hsq_minus, ha1, hb1, ha2, hb2]
        ring
      rw [hid_diff]
      rcases eq_or_lt_of_le hba with hba_eq | hba_lt
      · simp [hba_eq]
      · set r := a / b
        have hr : 1 < r := (one_lt_div hb).mpr hba_lt
        have hr_ineq := rpow_mono_ratio_ineq hr hν0 hν1 hρ
        have hscale := mul_le_mul_of_nonneg_left hr_ineq (Real.rpow_nonneg hb.le (2 * ν + 2))
        have h_lhs_eq : b ^ (2 * ν + 2) * (ρ ^ 2 * (r ^ ν - r) ^ 2) =
            ρ ^ 2 * (a ^ ν * b - b ^ ν * a) ^ 2 := by
          have hb_r : b ^ (ν + 1) * r ^ ν = a ^ ν * b := by
            dsimp only [r]
            rw [Real.div_rpow ha.le hb.le, Real.rpow_add_one hb.ne', mul_comm (b ^ ν) b,
              mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb _).ne', mul_comm]
          have hb_r2 : b ^ (ν + 1) * r = b ^ ν * a := by
            dsimp only [r]
            rw [Real.rpow_add_one hb.ne', mul_assoc, mul_div_cancel₀ a hb.ne']
          have hb_sq : b ^ (2 * ν + 2) = (b ^ (ν + 1)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; push_cast; ring
          rw [hb_sq]
          calc (b ^ (ν + 1)) ^ 2 * (ρ ^ 2 * (r ^ ν - r) ^ 2)
              = ρ ^ 2 * (b ^ (ν + 1) * r ^ ν - b ^ (ν + 1) * r) ^ 2 := by ring
            _ = ρ ^ 2 * (a ^ ν * b - b ^ ν * a) ^ 2 := by rw [hb_r, hb_r2]
        have h_rhs_eq : b ^ (2 * ν + 2) * ((r ^ (2 * ν) - 1) * (r ^ 2 - 1)) =
            (a ^ (2 * ν) - b ^ (2 * ν)) * (a ^ 2 - b ^ 2) := by
          have hr1 : b ^ (2 * ν) * r ^ (2 * ν) = a ^ (2 * ν) := by
            rw [← Real.mul_rpow hb.le (div_nonneg ha.le hb.le), mul_div_cancel₀ a hb.ne']
          have hr2 : b ^ 2 * r ^ 2 = a ^ 2 := by
            dsimp only [r]; field_simp [hb.ne']
          have hb_split : b ^ (2 * ν + 2) = b ^ (2 * ν) * b ^ 2 := by
            rw [← Real.rpow_natCast b 2, ← Real.rpow_add hb]; push_cast; rfl
          rw [hb_split]
          calc b ^ (2 * ν) * b ^ 2 * ((r ^ (2 * ν) - 1) * (r ^ 2 - 1))
              = (b ^ (2 * ν) * r ^ (2 * ν) - b ^ (2 * ν)) * (b ^ 2 * r ^ 2 - b ^ 2) := by ring
            _ = (a ^ (2 * ν) - b ^ (2 * ν)) * (a ^ 2 - b ^ 2) := by rw [hr1, hr2]
        linarith
    have hnonneg_quad : 0 ≤ (a ^ (ν + 1) + b ^ (ν + 1) - (a ^ (ν - 1) + b ^ (ν - 1)) * c) ^ 2 -
        ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2 * (a ^ 2 * b ^ 2 - c ^ 2) := by
      rw [hquad]; positivity
    have hsq_eq : (ρ * (b ^ (ν - 1) - a ^ (ν - 1)) * s) ^ 2 =
        ρ ^ 2 * (b ^ (ν - 1) - a ^ (ν - 1)) ^ 2 * s ^ 2 := by ring
    linarith
  have hdiag_nonneg : 0 ≤ a ^ (ν + 1) + b ^ (ν + 1) - (a ^ (ν - 1) + b ^ (ν - 1)) * c := by
    have hc_le : c ≤ a * b := (le_abs_self c).trans hcs
    have h1 : (a ^ (ν - 1) + b ^ (ν - 1)) * c ≤ (a ^ (ν - 1) + b ^ (ν - 1)) * (a * b) :=
      mul_le_mul_of_nonneg_left hc_le hsum_pos.le
    have h2 : (a ^ (ν - 1) + b ^ (ν - 1)) * (a * b) ≤ a ^ (ν + 1) + b ^ (ν + 1) := by
      have ha_x : a ^ (ν - 1) * a = a ^ ν := by
        rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
      have hb_x : b ^ (ν - 1) * b = b ^ ν := by
        rw [← Real.rpow_add_one hb.ne', sub_add_cancel]
      have ha_y : a ^ ν * a = a ^ (ν + 1) := (Real.rpow_add_one ha.ne' ν).symm
      have hb_y : b ^ ν * b = b ^ (ν + 1) := (Real.rpow_add_one hb.ne' ν).symm
      have hsub_prod : 0 ≤ (a ^ ν - b ^ ν) * (a - b) :=
        mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hν0.le)) (sub_nonneg.mpr hba)
      calc (a ^ (ν - 1) + b ^ (ν - 1)) * (a * b)
          = (a ^ (ν - 1) * a) * b + (b ^ (ν - 1) * b) * a := by ring
        _ = a ^ ν * b + b ^ ν * a := by rw [ha_x, hb_x]
        _ ≤ a ^ ν * a + b ^ ν * b := by linarith
        _ = a ^ (ν + 1) + b ^ (ν + 1) := by rw [ha_y, hb_y]
    linarith
  have hcross_abs : |ρ * (b ^ (ν - 1) - a ^ (ν - 1)) * s| ^ 2 ≤
      (a ^ (ν + 1) + b ^ (ν + 1) - (a ^ (ν - 1) + b ^ (ν - 1)) * c) ^ 2 := by
    rwa [sq_abs]
  have habs_le := (sq_le_sq₀ (abs_nonneg _) hdiag_nonneg).mp hcross_abs
  linarith [neg_abs_le (ρ * (b ^ (ν - 1) - a ^ (ν - 1)) * s)]

/-- `holderNonGradOp ν ρ` is globally monotone for every `0 < ν < 1` and
`|ρ| ≤ 2 * √ν / (1 - ν)`. -/
theorem isMonotoneOperator_holderNonGradOp {ν ρ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hρ : |ρ| ≤ 2 * Real.sqrt ν / (1 - ν)) :
    IsMonotoneOperator (holderNonGradOp (E := E) ν ρ) := by
  intro p q
  by_cases hp : p = 0
  · subst hp
    rw [holderNonGradOp_zero (E := E), zero_sub, zero_sub, inner_neg_left, inner_neg_right,
      neg_neg]
    by_cases hq : q = 0
    · subst hq; simp
    · rw [holderNonGradOp_eq_add_smul hq, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, ← real_inner_comm (skewRot q) q, inner_self_skewRot,
        real_inner_self_eq_norm_sq, mul_zero, add_zero]
      positivity
  by_cases hq : q = 0
  · subst hq
    rw [holderNonGradOp_zero (E := E), sub_zero, sub_zero, holderNonGradOp_eq_add_smul hp,
      inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← real_inner_comm (skewRot p) p, inner_self_skewRot, real_inner_self_eq_norm_sq,
      mul_zero, add_zero]
    positivity
  rcases le_total ‖q‖ ‖p‖ with hba | hab
  · exact inner_holderNonGradOp_ordered hp hq hba hν0 hν1 hρ
  · rw [← neg_sub (holderNonGradOp ν ρ q), ← neg_sub q p, inner_neg_left, inner_neg_right, neg_neg]
    exact inner_holderNonGradOp_ordered hq hp hab hν0 hν1 hρ

/-- Monotonicity of `holderNonGradOp` at the benchmark parameter values $\nu = 0.8$ and
$\rho = 0.1$. -/
theorem isMonotoneOperator_holderNonGradOp_paperParams :
    IsMonotoneOperator (holderNonGradOp (E := E) (4 / 5) (1 / 10)) := by
  refine isMonotoneOperator_holderNonGradOp (by norm_num) (by norm_num) ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  have hsqrt : (4 / 5 : ℝ) ≤ Real.sqrt (4 / 5) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h1 : (1 / 10 : ℝ) ≤ 2 * (4 / 5) / (1 - 4 / 5) := by norm_num
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) (by norm_num))

/-! #### Non-Potentiality of `holderNonGradOp` -/

/-- Whenever `0 < ν`, `ρ ≠ 0`, and `E` is a nontrivial real Hilbert space, `holderNonGradOp ν ρ`
is not the gradient of any scalar function `f : WithLp 2 (E × E) → ℝ`. -/
theorem not_exists_hasGradientAt_holderNonGradOp [CompleteSpace E] [Nontrivial E]
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : ρ ≠ 0) :
    ¬ ∃ f : WithLp 2 (E × E) → ℝ, ∀ p, HasGradientAt f (holderNonGradOp ν ρ p) p := by
  rintro ⟨f, hf⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  set e : E := ‖u‖⁻¹ • u
  have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, hu]
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; norm_num)
  let p₀ : WithLp 2 (E × E) := WithLp.toLp 2 (e, 0)
  have hp₀_norm : ‖p₀‖ = 1 := by
    have hsq : ‖p₀‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p₀, he_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hp₀_ne : p₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hp₀_norm]; norm_num)
  let π₁ : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E
  let π₂ : WithLp 2 (E × E) →L[ℝ] E := WithLp.sndL 2 ℝ E E
  let emb : (E × E) →L[ℝ] WithLp 2 (E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap
  let rotCLM : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E) :=
    emb.comp ((π₁ + ρ • π₂).prod (π₂ - ρ • π₁))
  have hrot_apply : ∀ p : WithLp 2 (E × E),
      rotCLM p = WithLp.toLp 2 (p.fst + ρ • p.snd, p.snd - ρ • p.fst) := fun p ↦ by
    apply WithLp.ofLp_injective 2
    ext <;> simp [rotCLM, emb, π₁, π₂]
  have hF_deriv : HasFDerivAt (holderNonGradOp ν ρ)
      ((1 : ℝ) • rotCLM + ((ν - 1) • innerSL ℝ p₀).smulRight (rotCLM p₀)) p₀ := by
    have hpow := TauCeti.hasFDerivAt_norm_rpow_of_ne (ν - 1) hp₀_ne
    have hsmul := hpow.smul rotCLM.hasFDerivAt
    rw [hp₀_norm, Real.one_rpow, Real.one_rpow, mul_one] at hsmul
    have hcongr : holderNonGradOp ν ρ =ᶠ[𝓝 p₀]
        ((fun y : WithLp 2 (E × E) ↦ ‖y‖ ^ (ν - 1)) • ⇑rotCLM) := by
      filter_upwards [isOpen_ne.mem_nhds hp₀_ne] with p hp
      change holderNonGradOp ν ρ p = ‖p‖ ^ (ν - 1) • rotCLM p
      rw [holderNonGradOp_of_ne_zero hp, hrot_apply]
    exact hsmul.congr_of_eventuallyEq hcongr
  let toDualMap : WithLp 2 (E × E) →L[ℝ] StrongDual ℝ (WithLp 2 (E × E)) :=
    (InnerProductSpace.toDual ℝ (WithLp 2 (E × E))).toContinuousLinearEquiv.toContinuousLinearMap
  have hf_deriv : ∀ p, HasFDerivAt f (toDualMap (holderNonGradOp ν ρ p)) p := fun p ↦ by
    simpa [toDualMap, hasGradientAt_iff_hasFDerivAt] using hf p
  have hsymm := second_derivative_symmetric hf_deriv (toDualMap.hasFDerivAt.comp p₀ hF_deriv)
    (WithLp.toLp 2 (e, 0)) (WithLp.toLp 2 (0, e))
  simp only [ContinuousLinearMap.comp_apply, toDualMap] at hsymm
  let DF := (1 : ℝ) • rotCLM + ((ν - 1) • innerSL ℝ p₀).smulRight (rotCLM p₀)
  have hv1 : DF (WithLp.toLp 2 (e, 0)) = WithLp.toLp 2 (ν • e, (-(ν * ρ)) • e) := by
    apply WithLp.ofLp_injective 2
    ext
    · simp only [DF, p₀, rotCLM, emb, π₁, π₂, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, sub_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
        WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        inner_zero_right, add_zero, smul_zero, one_smul, ContinuousLinearEquiv.coe_coe,
        WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.fst_add, Prod.smul_fst, real_inner_self_eq_norm_sq, he_norm, one_pow]
      module
    · simp only [DF, p₀, rotCLM, emb, π₁, π₂, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, sub_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
        WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        inner_zero_right, add_zero, smul_zero, zero_sub, one_smul, ContinuousLinearEquiv.coe_coe,
        WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.snd_add, Prod.smul_snd, real_inner_self_eq_norm_sq, he_norm, one_pow,
        smul_neg, smul_smul]
      module
  have hv2 : DF (WithLp.toLp 2 (0, e)) = WithLp.toLp 2 (ρ • e, e) := by
    apply WithLp.ofLp_injective 2
    ext
    · simp only [DF, p₀, rotCLM, emb, π₁, π₂, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, sub_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
        WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        inner_zero_left, inner_zero_right, add_zero, zero_smul, smul_zero, zero_add,
        one_smul, ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply]
    · simp only [DF, p₀, rotCLM, emb, π₁, π₂, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, sub_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
        WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        inner_zero_left, inner_zero_right, add_zero, zero_smul, smul_zero, sub_zero,
        one_smul, ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply]
  change ⟪DF (WithLp.toLp 2 (e, 0)), WithLp.toLp 2 (0, e)⟫_ℝ =
      ⟪DF (WithLp.toLp 2 (0, e)), WithLp.toLp 2 (e, 0)⟫_ℝ at hsymm
  rw [hv1, hv2, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hsymm
  simp only [inner_zero_right, zero_add, add_zero, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one] at hsymm
  have hzero_prod : (ν + 1) * ρ = 0 := by linarith
  rcases mul_eq_zero.mp hzero_prod with hν_eq | hρ_eq
  · linarith
  · exact hρ hρ_eq

/-! #### Instantiations on $\mathbb{R}^{2000}$ (`EuclideanSpace ℝ (Fin 1000)`) -/

/-- Adaptive Hölder `PolyakEG` convergence rate on the $\mathbb{R}^{2000}$ non-gradient benchmark
`holderNonGradOp (4 / 5) (1 / 10)` with $A = 19 / 20$. -/
theorem holderNonGradOp_polyakEG_rate_R2000
    (x₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1000) × EuclideanSpace ℝ (Fin 1000))) (K : ℕ) :
    let F := holderNonGradOp (E := EuclideanSpace ℝ (Fin 1000)) (4 / 5) (1 / 10)
    let L : ℝ := 2 ^ ((1 : ℝ) - 4 / 5) * Real.sqrt (1 + (1 / 10 : ℝ) ^ 2)
    let γ := polyakEGHolderGamma F (19 / 20) L (4 / 5) x₀
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ ((19 / 20 : ℝ) * ‖F (polyakEGIter F γ x₀ k)‖ / L) ^ (2 / (4 / 5 : ℝ))) ≤
      (1 + (19 / 20 : ℝ)) * ‖x₀ - 0‖ ^ 2 / ((1 - (19 / 20 : ℝ)) * ((K : ℝ) + 1)) := by
  intro F L γ
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let Lnn : ℝ≥0 := Real.toNNReal L
  have hLnn_coe : (Lnn : ℝ) = L := Real.coe_toNNReal L hL_pos.le
  let νnn : ℝ≥0 := ⟨4 / 5, by norm_num⟩
  have hνnn_coe : (νnn : ℝ) = 4 / 5 := rfl
  have hν0 : (0 : ℝ≥0) < νnn := by exact_mod_cast (by norm_num : (0 : ℝ) < 4 / 5)
  have hholder : HolderWith Lnn νnn F :=
    holderWith_holderNonGradOp (by norm_num) (by norm_num)
  have hrate := polyakEG_holder_iter_rate (x₀ := x₀) (xStar := 0)
    isMonotoneOperator_holderNonGradOp_paperParams hholder (hLnn_coe.symm ▸ hL_pos)
    hν0 (holderNonGradOp_zero _ _) (by norm_num : (0 : ℝ) < 19 / 20)
    (by norm_num : (19 / 20 : ℝ) < 1) K
    (fun k _ ↦ polyakEGHolderGamma_pos (A := 19 / 20) (ν := 4 / 5) (by norm_num) hL_pos x₀ k)
    (fun k _ hne ↦ by
      have hne' : F (polyakEGIter F (polyakEGHolderGamma F (19 / 20) (Lnn : ℝ) (νnn : ℝ) x₀)
          x₀ k) ≠ 0 := by simpa only [hLnn_coe, hνnn_coe] using hne
      simpa only [hLnn_coe, hνnn_coe] using
        polyakEGHolderGamma_of_ne_zero (A := 19 / 20) (L := (Lnn : ℝ)) (ν := (νnn : ℝ)) hne')
  simpa only [hLnn_coe, hνnn_coe] using hrate

/-- Parameter-free single-parameter `PolyakEG-LS` convergence rate on the $\mathbb{R}^{2000}$
non-gradient benchmark `holderNonGradOp (4 / 5) (1 / 10)` with $\beta = 3$, $A = 1 / 2$,
$\nu_A = 1 / 3$, and $\lambda_{-1}^0 = 1 / 3$. -/
theorem holderNonGradOp_polyakEGLS_rate_R2000
    (x₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1000) × EuclideanSpace ℝ (Fin 1000)))
    {ε : ℝ} (hε : 0 < ε) (K : ℕ)
    (heps : ∀ k ≤ K,
      ε < ‖holderNonGradOp (E := EuclideanSpace ℝ (Fin 1000)) (4 / 5) (1 / 10)
        (polyakEGLSHolderIter (holderNonGradOp (E := EuclideanSpace ℝ (Fin 1000)) (4 / 5) (1 / 10))
          3 (1 / 2) (1 / 3) (1 / 3) x₀ k)‖) :
    let L : ℝ := 2 ^ ((1 : ℝ) - 4 / 5) * Real.sqrt (1 + (1 / 10 : ℝ) ^ 2)
    min (((1 / 3 : ℝ) * ((1 / 2 : ℝ) * ε / L) ^ (1 / (4 / 5 : ℝ)) / (3 - 1)) ^ 2)
        (((1 / 3 : ℝ) * ε / (1 / 3 : ℝ)) ^ 2) ≤
      (1 + (1 / 2 : ℝ)) * ‖x₀ - 0‖ ^ 2 / ((1 - (1 / 2 : ℝ)) * ((K : ℝ) + 1)) := by
  intro L
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let Lnn : ℝ≥0 := Real.toNNReal L
  have hLnn_coe : (Lnn : ℝ) = L := Real.coe_toNNReal L hL_pos.le
  let νnn : ℝ≥0 := ⟨4 / 5, by norm_num⟩
  have hνnn_coe : (νnn : ℝ) = 4 / 5 := rfl
  have hν0 : (0 : ℝ≥0) < νnn := by exact_mod_cast (by norm_num : (0 : ℝ) < 4 / 5)
  have hν1 : νnn < 1 := by exact_mod_cast (by norm_num : (4 / 5 : ℝ) < 1)
  have hholder : HolderWith Lnn νnn
      (holderNonGradOp (E := EuclideanSpace ℝ (Fin 1000)) (4 / 5) (1 / 10)) :=
    holderWith_holderNonGradOp (by norm_num) (by norm_num)
  have hνA_le : (1 / 3 : ℝ) * Real.exp (1 / 3) ≤ 1 / 2 := by
    have h1 : (1 / 3 : ℝ) * Real.exp (1 / 3) =
        ((1 / 2 : ℝ) / (1 + 1 / 2)) * Real.exp ((1 / 2 : ℝ) / (1 + 1 / 2)) := by norm_num
    rw [h1]
    exact div_one_add_mul_exp_le (by norm_num)
  have hrate := polyakEGLSHolder_monotone_rate (x₀ := x₀) (xStar := 0)
    isMonotoneOperator_holderNonGradOp_paperParams hholder (hLnn_coe.symm ▸ hL_pos)
    hν0 hν1 (holderNonGradOp_zero _ _) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hνA_le (by norm_num) hε K heps
  simpa only [hLnn_coe, hνnn_coe] using hrate

end BasicProperties

end HolderNonGradientOperator

/-! ### 3. 2D $(L_0, L_1)$-Lipschitz Saddle Operator (`arxiv_final.tex:2537-2548`) -/

section SinhSaddleExamples

/-- Linear convergence rate of adaptive $(L_0, L_1)$-Lipschitz `PolyakEG` on
`MonotoneEquation.sinhSaddleOp ρ` with $A \in (0, 1)$ and $\nu_A = A / (1 + A)$. -/
theorem sinhSaddleOp_polyakEG_linear_rate (ρ : ℝ) {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    (x₀ : WithLp 2 (ℝ × ℝ)) (k : ℕ) :
    let L₀ := Real.sqrt (1 + ρ ^ 2)
    let L₁ := 1 + |ρ|
    let νA := A / (1 + A)
    let γ := polyakEGL0L1Gamma (MonotoneEquation.sinhSaddleOp ρ) νA L₀ L₁ x₀
    ‖polyakEGIter (MonotoneEquation.sinhSaddleOp ρ) γ x₀ (k + 1) - 0‖ ^ 2 ≤
      (1 - 2 * (1 - A) * νA * 1 /
        ((1 + A) ^ 2 *
          (L₀ + L₁ * L₀ * Real.exp (L₁ * ‖x₀ - 0‖) * ‖x₀ - 0‖))) ^ (k + 1) *
        ‖x₀ - 0‖ ^ 2 := by
  intro L₀ L₁ νA γ
  have hL₀ : 0 < L₀ := Real.sqrt_pos.mpr (by positivity)
  have hL₁ : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  have hνA : 0 < νA := div_pos hA0 (by linarith)
  exact polyakEG_l0l1_strongMonotone_rate
    (MonotoneEquation.isStronglyMonotoneOperator_one_sinhSaddleOp ρ) one_pos
    (MonotoneEquation.isL0L1Lipschitz_sinhSaddleOp ρ) hL₀ hL₁
    (MonotoneEquation.sinhSaddleOp_zero ρ) hA0 hA1 hνA
    (div_one_add_mul_exp_le hA0) k (fun j _ ↦ polyakEGL0L1Gamma_eq _ _ _ _ _ j)

/-- Uniform operator-call bound for `PolyakEG-LS` on `MonotoneEquation.sinhSaddleOp ρ`. -/
theorem sinhSaddleOp_polyakEGLS_totalCalls_le (ρ : ℝ) {β A lam0 lam1 : ℝ}
    (hβ : 2 < β) (hA0 : 0 < A) (hlam0 : 0 < lam0) (hlam1 : 0 < lam1)
    (x₀ : WithLp 2 (ℝ × ℝ)) (K : ℕ) :
    let L₀ := Real.sqrt (1 + ρ ^ 2)
    let L₁ := 1 + |ρ|
    let νA := A / (1 + A)
    polyakEGLSTotalCalls (MonotoneEquation.sinhSaddleOp ρ) β A νA lam0 lam1 x₀ K ≤
      polyakEGLSCallBound β L₀ L₁ lam0 lam1 := by
  intro L₀ L₁ νA
  exact polyakEGLS_totalCalls_le_of_isL0L1Lipschitz x₀
    (MonotoneEquation.isL0L1Lipschitz_sinhSaddleOp ρ) hβ (div_pos hA0 (by linarith))
    (div_one_add_mul_exp_le hA0) hlam0 hlam1.le (fun _ ↦ hlam1) K

/-- Monotone $(L_0, L_1)$-Lipschitz convergence rate of `PolyakEG-LS` on
`MonotoneEquation.sinhSaddleOp ρ`. -/
theorem sinhSaddleOp_polyakEGLS_monotone_rate (ρ : ℝ) {β A lam0 lam1 : ℝ}
    (hβ : 2 < β) (hA0 : 0 < A) (hA1 : A < 1) (hlam0 : 0 < lam0) (hlam1 : 0 < lam1)
    (x₀ : WithLp 2 (ℝ × ℝ)) (K : ℕ) :
    let L₀ := Real.sqrt (1 + ρ ^ 2)
    let L₁ := 1 + |ρ|
    let νA := A / (1 + A)
    let lamBar0 := β ^ (polyakEGLSCallBound β L₀ L₁ lam0 lam1 / 2) * lam0
    let lamBar1 := β ^ (polyakEGLSCallBound β L₀ L₁ lam0 lam1 / 2) * lam1
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ νA ^ 2 *
          ‖MonotoneEquation.sinhSaddleOp ρ
            (polyakEGLSIter (MonotoneEquation.sinhSaddleOp ρ) β A νA lam0 lam1 x₀ k)‖ ^ 2 /
          (lamBar0 + lamBar1 *
            ‖MonotoneEquation.sinhSaddleOp ρ
              (polyakEGLSIter (MonotoneEquation.sinhSaddleOp ρ) β A νA lam0 lam1 x₀ k)‖) ^ 2) ≤
      (1 + A) * ‖x₀ - 0‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
  intro L₀ L₁ νA
  exact polyakEGLS_l0l1_monotone_rate
    ((MonotoneEquation.isStronglyMonotoneOperator_one_sinhSaddleOp ρ).isMonotoneOperator
      zero_le_one)
    (MonotoneEquation.isL0L1Lipschitz_sinhSaddleOp ρ)
    (MonotoneEquation.sinhSaddleOp_zero ρ) hβ hA0 hA1 (div_pos hA0 (by linarith))
    (div_one_add_mul_exp_le hA0) hlam0 hlam1.le (fun _ ↦ hlam1) K

end SinhSaddleExamples

/-! ### 4. Stochastic Intended-Domain Non-Vacuity Witnesses (Sections 4 & 5.2) -/

section StochasticWitnesses

/-! #### 4.1 Interpolated Heterogeneous `PolyakSEG` Witness -/

/-- Two-component interpolated heterogeneous finite-sum family on `ℝ`:
`interpHeteroF 0 x = 2 * x` ($2$-strongly monotone) and `interpHeteroF 1 x = 0` ($0$-strongly
monotone), sharing the common root $x_* = 0$ with average strong-monotonicity modulus $\mu = 1$. -/
def interpHeteroF : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, x => 2 * x
  | ⟨1, _⟩, _ => 0

@[simp]
theorem interpHeteroF_zero (x : ℝ) : interpHeteroF 0 x = 2 * x := rfl

@[simp]
theorem interpHeteroF_one (x : ℝ) : interpHeteroF 1 x = 0 := rfl

/-- Component strong-monotonicity moduli `![2, 0]` for `interpHeteroF`: component `0` is
`2`-strongly monotone while component `1` is only monotone (`0`-strongly monotone). -/
theorem isStronglyMonotoneOperator_interpHeteroF (i : Fin 2) :
    IsStronglyMonotoneOperator (if i = 0 then (2 : ℝ) else 0) (interpHeteroF i) := by
  intro x y
  fin_cases i <;> simp [Real.norm_eq_abs, sq_abs]; linarith

/-- Each component `interpHeteroF i` is `2`-Lipschitz. -/
theorem lipschitzWith_interpHeteroF (i : Fin 2) : LipschitzWith 2 (interpHeteroF i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  fin_cases i <;> simp [Real.dist_eq, ← mul_sub, abs_mul]

private lemma interpHeteroF_satisfiesCriticalCond (s : Fin 1 → Fin 2) (x : ℝ) :
    SatisfiesCriticalCond (miniBatchOp interpHeteroF s) (1 / 2) (1 / 4) x := by
  rw [satisfiesCriticalCond_iff]
  have hlip := lipschitzWith_miniBatchOp s lipschitzWith_interpHeteroF
  have h1 : ‖miniBatchOp interpHeteroF s (x - (1 / 4 : ℝ) • miniBatchOp interpHeteroF s x) -
      miniBatchOp interpHeteroF s x‖ ≤
      2 * ‖(x - (1 / 4 : ℝ) • miniBatchOp interpHeteroF s x) - x‖ := by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using hlip.dist_le_mul
      (x - (1 / 4 : ℝ) • miniBatchOp interpHeteroF s x) x
  have h2 : ‖(x - (1 / 4 : ℝ) • miniBatchOp interpHeteroF s x) - x‖ =
      (1 / 4) * ‖miniBatchOp interpHeteroF s x‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [h2] at h1
  linarith

/-- Almost-sure $\mathcal{O}(1 / K)$ sampled squared-residual rate for `PolyakSEG` on
`interpHeteroF` with $n = 2$, $B = 1$, $A = 1 / 2$, $\gamma_k = 1 / 4$, and $x_* = 0$. -/
theorem interpHeteroF_polyakSEG_sampled_residual_rate_ae (x₀ : ℝ) (K : ℕ) :
    ∀ᵐ ω ∂(miniBatchMeasure 2 1),
      ((K : ℝ) + 1)⁻¹ *
          ∑ k ∈ Finset.range (K + 1), (1 / 4 : ℝ) ^ 2 *
            ‖miniBatchOp interpHeteroF (ω k)
              (polyakSEGIter (fun j ↦ miniBatchOp interpHeteroF (ω j))
                (fun _ ↦ 1 / 4) x₀ k)‖ ^ 2 ≤
        (1 + (1 / 2 : ℝ)) * ‖x₀ - 0‖ ^ 2 / ((1 - (1 / 2 : ℝ)) * ((K : ℝ) + 1)) :=
  polyakSEG_miniBatch_sampled_residual_rate_ae
    (fun i ↦
      (isStronglyMonotoneOperator_interpHeteroF i).isMonotoneOperator (by split_ifs <;> norm_num))
    (fun i ↦ by fin_cases i <;> simp)
    (by norm_num) (by norm_num) K
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
    (fun k _ ↦ Eventually.of_forall fun ω ↦ interpHeteroF_satisfiesCriticalCond (ω k) _)

/-- Expected geometric linear convergence rate for `PolyakSEG` on the heterogeneous
non-uniformly strongly monotone system `interpHeteroF` ($\mu_0 = 2$, $\mu_1 = 0$, average
$\mu = 1 > 0$) with $A = 1 / 2$, $\gamma_k = 1 / 4$, and $x_0 = 1$:
$\mathbb{E}[\|x_k - 0\|^2] \le (8 / 9)^k$. -/
theorem interpHeteroF_polyakSEG_expected_linear_rate (k : ℕ) :
    ∫ ω, ‖polyakSEGIter (fun i ↦ miniBatchOp interpHeteroF (ω i)) (fun _ ↦ 1 / 4) 1 k - 0‖ ^ 2
        ∂(miniBatchMeasure 2 1) ≤
      (1 - 2 * (1 - (1 / 2 : ℝ)) * (1 / 4) * 1 / (1 + (1 / 2 : ℝ)) ^ 2) ^ k *
        ‖(1 : ℝ) - 0‖ ^ 2 := by
  let μi : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  have hμ_avg : (1 : ℝ) ≤ (2 : ℝ)⁻¹ * ∑ i : Fin 2, μi i := by
    rw [Fin.sum_univ_two]; norm_num [μi]
  refine polyakSEG_miniBatch_expected_linear_rate
    (fun i ↦ (lipschitzWith_interpHeteroF i).continuous)
    (fun i ↦ by split_ifs <;> norm_num)
    isStronglyMonotoneOperator_interpHeteroF
    (fun i ↦ by fin_cases i <;> simp)
    (fun _ ↦ stronglyMeasurable_const)
    (by norm_num) one_pos hμ_avg (by norm_num) (by norm_num) k
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun j _ ↦ Eventually.of_forall fun ω ↦ interpHeteroF_satisfiesCriticalCond (ω j) _)
    (fun j _ ↦ ?_)
  have : Measurable (fun ω : MiniBatchPath 2 1 ↦ (1 / 4 : ℝ) * miniBatchModulus μi (ω j)) :=
    measurable_const.mul ((Measurable.of_discrete : Measurable (miniBatchModulus μi)).comp
      (measurable_pi_apply j))
  exact Integrable.of_bound this.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
    have h01 : ω j 0 = 0 ∨ ω j 0 = 1 := by omega
    rw [Real.norm_eq_abs, miniBatchModulus_apply, Fin.sum_univ_one]
    rcases h01 with h | h <;> simp [h, abs_of_nonneg]; norm_num)

/-! #### 4.2 End-to-End Non-Interpolated `Stability` + `DecPolyakSEG-LS` Witness -/

/-- Non-interpolated two-component strongly monotone Lipschitz finite-sum operator on `ℝ`:
`nonInterpStochF 0 x = x + 1` and `nonInterpStochF 1 x = x - 1`, with mean operator
`finiteSumOp nonInterpStochF x = x` and unique root $x_* = 0$. -/
def nonInterpStochF : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, x => x + 1
  | ⟨1, _⟩, x => x - 1

@[simp]
theorem nonInterpStochF_zero (x : ℝ) : nonInterpStochF 0 x = x + 1 := rfl

@[simp]
theorem nonInterpStochF_one (x : ℝ) : nonInterpStochF 1 x = x - 1 := rfl

/-- The mean operator of `nonInterpStochF` is the identity `x ↦ x`. -/
theorem finiteSumOp_nonInterpStochF (x : ℝ) : finiteSumOp nonInterpStochF x = x := by
  rw [finiteSumOp_apply, Fin.sum_univ_two]
  simp only [nonInterpStochF_zero, nonInterpStochF_one, smul_eq_mul]; ring

/-- End-to-end unconditional $\mathcal{O}(1 / \sqrt{K + 1})$ expected squared residual rate for
parameter-free `DecPolyakSEG-LS` ($c_k = \sqrt{k + 1}$, $A = 1 / 2$, $\beta = 2$,
$\gamma_{-1} = 1 / 4$) on the non-interpolated stochastic problem `nonInterpStochF` from $x_0 = 0$,
discharging boundedness automatically via `decPolyakSEG_miniBatch_strongMonotone_localization_ae`.
-/
theorem nonInterpStochF_decPolyakSEGLS_residual_rate (K : ℕ) :
    let M_sq := (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
      (fun i ↦ ‖nonInterpStochF i 0‖ ^ 2)
    let M_norm := (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
      (fun i ↦ ‖nonInterpStochF i 0‖)
    let R := decPolyakSEGStabilityRadius 1 1 (1 / 2) (‖(0 : ℝ) - 0‖ ^ 2) M_sq M_norm
    let C := Metric.closedBall (0 : ℝ) R
    let D := Metric.diam C
    let σ := Real.sqrt (2 * (1 : ℝ) ^ 2 * D ^ 2 +
      2 * ∫ s, ‖miniBatchOp nonInterpStochF s 0‖ ^ 2 ∂(miniBatchLaw 2 1))
    let γLower := min (1 / 4 : ℝ) ((1 / 2 : ℝ) / (2 * (1 : ℝ)))
    ∫ ω, ‖finiteSumOp nonInterpStochF
        (decPolyakSEGExtrapAvg (fun j ↦ miniBatchOp nonInterpStochF (ω j))
          (decPolyakSEGLSGamma (fun j ↦ miniBatchOp nonInterpStochF (ω j))
            decPolyakSEGSqrtSeq (1 / 2) 2 (1 / 4) 0) 0 K)‖ ^ 2
      ∂(miniBatchMeasure 2 1) ≤
      (4 * (1 : ℝ) / Real.sqrt (K + 1 : ℝ)) *
        (9 * (1 + (1 / 2 : ℝ)) * D ^ 2 / (8 * γLower) + 3 * σ * D / 2 +
          (2 * (1 / 4 : ℝ) / (1 - (1 / 2 : ℝ))) * (σ ^ 2 + 9 * (1 : ℝ) ^ 2 * D ^ 2)) := by
  intro M_sq M_norm R C D σ γLower
  have hLip : ∀ i : Fin 2, LipschitzWith 1 (nonInterpStochF i) := fun i ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by fin_cases i <;> simp [Real.dist_eq]
  have hSM : ∀ i : Fin 2, IsStronglyMonotoneOperator 1 (nonInterpStochF i) := fun i x y ↦ by
    fin_cases i <;> simp [Real.norm_eq_abs, sq]
  have hMono : IsMonotoneOperator (finiteSumOp nonInterpStochF) :=
    isMonotoneOperator_finiteSumOp fun i ↦ (hSM i).isMonotoneOperator zero_le_one
  have hxStar : finiteSumOp nonInterpStochF 0 = 0 := by rw [finiteSumOp_nonInterpStochF]
  have hadm : ∀ ω : MiniBatchPath 2 1,
      (∀ k, 0 ≤ decPolyakSEGLSGamma (fun j ↦ miniBatchOp nonInterpStochF (ω j))
        decPolyakSEGSqrtSeq (1 / 2) 2 (1 / 4) 0 k) ∧
      (∀ k, SatisfiesCriticalCond (miniBatchOp nonInterpStochF (ω k)) (1 / 2)
        (decPolyakSEGLSGamma (fun j ↦ miniBatchOp nonInterpStochF (ω j))
          decPolyakSEGSqrtSeq (1 / 2) 2 (1 / 4) 0 k)
        (decPolyakSEGIter (fun j ↦ miniBatchOp nonInterpStochF (ω j))
          (decPolyakSEGLSGamma (fun j ↦ miniBatchOp nonInterpStochF (ω j))
            decPolyakSEGSqrtSeq (1 / 2) 2 (1 / 4) 0) 0 k)) := fun ω ↦ by
    have h := decPolyakSEGLSGamma_admissible (A := 1 / 2) (β := 2) (γInit := 1 / 4) (0 : ℝ)
      (fun j ↦ lipschitzWith_miniBatchOp (ω j) hLip)
      (by norm_num) (by norm_num) (by norm_num) decPolyakSEGSqrtSeq_pos
    exact ⟨fun k ↦ (h.1 k).le, h.2.2.2⟩
  obtain ⟨hC_comp, hC_conv, hxStar_mem, hloc⟩ :=
    decPolyakSEG_miniBatch_strongMonotone_localization_ae (E := ℝ)
      (P := miniBatchMeasure 2 1) (n := 2) (B := 1)
      (F := nonInterpStochF) (S := fun k ω ↦ ω k)
      (γ := fun k ω ↦ decPolyakSEGLSGamma (fun j ↦ miniBatchOp nonInterpStochF (ω j))
        decPolyakSEGSqrtSeq (1 / 2) 2 (1 / 4) 0 k)
      (L := 1) (x₀ := 0) (xStar := 0) (μ := 1) (A := 1 / 2)
      one_pos (by norm_num) (by norm_num) hSM hLip
      (Eventually.of_forall fun ω ↦ (hadm ω).1)
      (Eventually.of_forall fun ω ↦ (hadm ω).2)
  have hbounded : ∀ᵐ ω ∂(miniBatchMeasure 2 1), ∀ k,
      let G := fun j ↦ miniBatchOp nonInterpStochF (ω j)
      let x := decPolyakSEGLSIter G decPolyakSEGSqrtSeq (1 / 2) 2 (1 / 4) 0 k
      let g := decPolyakSEGLSGamma G decPolyakSEGSqrtSeq (1 / 2) 2 (1 / 4) 0 k
      x ∈ C ∧ x - g • G k x ∈ C := by
    filter_upwards [hloc] with ω hω k
    have hstep := hω.1 k
    simpa only [decPolyakSEGLSIter_eq_decPolyakSEGIter] using hstep
  have hrate := decPolyakSEG_explicit_residual_rate_linesearch (L := 1)
    hLip one_pos hMono hC_comp hC_conv hxStar_mem hxStar
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbounded K
  simpa only [NNReal.coe_one] using hrate

end StochasticWitnesses

end Papers.arxiv_2609_26581
