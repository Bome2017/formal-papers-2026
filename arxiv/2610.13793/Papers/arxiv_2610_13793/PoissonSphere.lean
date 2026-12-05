module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nibedita Ghosh, "Analysis of an inexact
   Schwarz domain decomposition method in 3D", arXiv:2610.13793, https://arxiv.org/abs/2610.13793.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13793.SphericalHarmonics3D
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The 3D Unit-Ball Poisson Kernel, Legendre Series, and Maximum Principles

Formalizes the 3D unit-ball Poisson kernel formula, Legendre generating-function expansion,
spherical harmonic series representation, and maximum/comparison principles from Sections 2 and 3
of Nibedita Ghosh, *Analysis of an inexact Schwarz domain decomposition method in 3D*
(`arXiv:2610.13793`, `main.tex`, lines 178–270), building on the
spherical harmonic and $L^2(\mathbb{S}^2)$ infrastructure in
`Papers.arxiv_2610_13793.SphericalHarmonics3D`.

## Main declarations

* `Papers.arxiv_2610_13793.poissonKernel3DFormula`,
  `Papers.arxiv_2610_13793.one_sub_two_mul_add_sq_pos`,
  `Papers.arxiv_2610_13793.poissonKernel3DFormula_pos`,
  `Papers.arxiv_2610_13793.poissonKernel3DFormula_nonneg`.
* `Papers.arxiv_2610_13793.hasSum_two_mul_add_one_mul_pow_mul_legendre`,
  `Papers.arxiv_2610_13793.summable_two_mul_add_one_mul_pow_mul_legendre`,
  `Papers.arxiv_2610_13793.tsum_two_mul_add_one_mul_pow_mul_legendre`.
* `Papers.arxiv_2610_13793.four_pi_mul_ballPoissonKernel_eq`,
  `Papers.arxiv_2610_13793.four_pi_mul_ballPoissonKernel_sphericalDir`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_eq_tsum_legendre`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_eq_tsum_fourierLaplace`,
  `Papers.arxiv_2610_13793.harmonicOnNhd_ballPoissonIntegral_unitBall3`.
* `Papers.arxiv_2610_13793.ballPoissonKernel_nonneg_of_norm_lt_one`,
  `Papers.arxiv_2610_13793.integral_ballPoissonKernel_fin_three_eq_one`,
  `Papers.arxiv_2610_13793.integral_poissonKernel3DFormula_eq_four_pi`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_le_of_ae_le`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_le_of_piecewise_le`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_le_of_piecewise_le_compl`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_mem_Icc_of_bdd`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_mem_Icc_of_isPiecewiseContOnSphere`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_mem_Icc_of_continuous`.
* Witnesses: `Papers.arxiv_2610_13793.ballPoissonKernel_fin_three_zero_left`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_const_one`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_coord_two`,
  `Papers.arxiv_2610_13793.isPiecewiseContOnSphere_spike_witness`,
  `Papers.arxiv_2610_13793.ballPoissonIntegral_spike_witness`.

## Source correspondence

* `main.tex`:
  - Section 2 (`\label{sec:2}`,
    lines 178–255): `poissonKernel3DFormula`,
    `hasSum_two_mul_add_one_mul_pow_mul_legendre`,
    `tsum_two_mul_add_one_mul_pow_mul_legendre`, `four_pi_mul_ballPoissonKernel_eq`,
    `four_pi_mul_ballPoissonKernel_sphericalDir`, `ballPoissonIntegral_eq_tsum_legendre`,
    `ballPoissonIntegral_eq_tsum_fourierLaplace`,
    `harmonicOnNhd_ballPoissonIntegral_unitBall3`.
  - Section 3 (`\label{sec:3}`, `\label{eqn:mp}`–`\label{eqn:ave}`, lines 257–270):
    `ballPoissonKernel_nonneg_of_norm_lt_one`, `integral_ballPoissonKernel_fin_three_eq_one`,
    `integral_poissonKernel3DFormula_eq_four_pi`, `ballPoissonIntegral_mem_Icc_of_bdd`,
    `ballPoissonIntegral_mem_Icc_of_isPiecewiseContOnSphere`,
    `ballPoissonIntegral_mem_Icc_of_continuous`, `ballPoissonIntegral_le_of_ae_le`,
    `ballPoissonIntegral_le_of_piecewise_le`, `ballPoissonIntegral_le_of_piecewise_le_compl`.

## Formalization Notes

None (for the formalized Section 2–3 identities and maximum/comparison principles).
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter
open scoped Topology

namespace Papers.arxiv_2610_13793

/-! ### Section 1: Exact 3D Poisson Kernel and Legendre Generating-Function Expansion -/

/-- The normalized 3D Poisson kernel formula
$(1 - r^2) / (1 - 2 r t + r^2)^{3/2}$ for $r \in (-1, 1)$ and $t \in [-1, 1]$. -/
def poissonKernel3DFormula (r t : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `Papers.arxiv_2610_13793.poissonKernel3DFormula`. -/
lemma poissonKernel3DFormula_def (r t : ℝ) :
    poissonKernel3DFormula r t = (1 - r ^ 2) / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2) := rfl

/-- Evaluation of `poissonKernel3DFormula` at $r = 0$. -/
@[simp, grind =]
theorem poissonKernel3DFormula_zero_left (t : ℝ) : poissonKernel3DFormula 0 t = 1 := by
  simp [poissonKernel3DFormula_def]

/-- Strict positivity of the denominator quadratic $1 - 2 r t + r^2$ for $|r| < 1$ and
$t \in [-1, 1]$. -/
theorem one_sub_two_mul_add_sq_pos {r t : ℝ} (hr : |r| < 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 - 2 * r * t + r ^ 2 := by
  have hrt : r * t ≤ |r| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg r)).trans_eq (mul_one _)
  nlinarith [sq_abs r, sq_pos_of_pos (show 0 < 1 - |r| by linarith)]

/-- Strict positivity of `poissonKernel3DFormula r t` for $|r| < 1$ and $t \in [-1, 1]$. -/
theorem poissonKernel3DFormula_pos {r t : ℝ} (hr : |r| < 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < poissonKernel3DFormula r t := by
  have hnum : 0 < 1 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have hden : 0 < 1 - 2 * r * t + r ^ 2 := one_sub_two_mul_add_sq_pos hr ht
  rw [poissonKernel3DFormula_def]
  positivity

/-- Nonnegativity of `poissonKernel3DFormula r t` for $|r| \le 1$ and $t \in [-1, 1]$. -/
theorem poissonKernel3DFormula_nonneg {r t : ℝ} (hr : |r| ≤ 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ poissonKernel3DFormula r t := by
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have hrt : r * t ≤ |r| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg r)).trans_eq (mul_one _)
  have hden : 0 ≤ 1 - 2 * r * t + r ^ 2 := by
    nlinarith [sq_abs r, sq_nonneg (1 - |r|)]
  rw [poissonKernel3DFormula_def]
  exact div_nonneg hnum (Real.rpow_nonneg hden _)

private lemma summable_nat_mul_pow_abs_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ρ ^ n :=
  ((summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])).add
    (summable_geometric_of_lt_one hρ0 hρ1)).congr fun n ↦ by simpa [pow_one] using by ring

/-- **Legendre Poisson-kernel expansion (`eqn:pk`)**: for $|r| < 1$ and $t \in [-1, 1]$,
$\sum_{n=0}^\infty (2n + 1) r^n P_n(t) = \frac{1 - r^2}{(1 - 2 r t + r^2)^{3/2}}$. -/
theorem hasSum_two_mul_add_one_mul_pow_mul_legendre {r t : ℝ} (hr : |r| < 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval t)
      (poissonKernel3DFormula r t) := by
  obtain ⟨ρ, hrρ, hρ1⟩ := exists_between hr
  have hρ0 : 0 < ρ := (abs_nonneg r).trans_lt hrρ
  have hsumm_u : Summable fun n : ℕ ↦ (n : ℝ) * ρ ^ (n - 1) :=
    (summable_nat_add_iff 1).mp <|
      (summable_nat_mul_pow_abs_lt_one hρ0.le hρ1).congr fun n ↦ by
        simp [Nat.cast_add, Nat.cast_one]
  have hderiv_series :
      HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, s ^ n * (Polynomial.legendre n).eval t)
        (∑' n : ℕ, (n : ℝ) * r ^ (n - 1) * (Polynomial.legendre n).eval t) r := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-ρ) ρ)
      (g := fun n (s : ℝ) ↦ s ^ n * (Polynomial.legendre n).eval t)
      (g' := fun n (s : ℝ) ↦ (n : ℝ) * s ^ (n - 1) * (Polynomial.legendre n).eval t)
      (u := fun n : ℕ ↦ (n : ℝ) * ρ ^ (n - 1)) (y₀ := (0 : ℝ)) hsumm_u
      isOpen_Ioo isPreconnected_Ioo (fun n s _ ↦ (hasDerivAt_pow n s).mul_const _)
      (fun n s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
        have h1 := pow_le_pow_left₀ (abs_nonneg s) (abs_lt.mpr hs).le (n - 1)
        have := mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n))
          (Polynomial.abs_legendre_eval_le_one n ht) (abs_nonneg _) (by positivity)
        linarith)
      ⟨neg_lt_zero.mpr hρ0, hρ0⟩
      (by simpa using Polynomial.summable_pow_mul_legendre (r := 0) (by simp) ht)
      (abs_lt.mp hrρ)
  have hcongr_nhds :
      (fun s : ℝ ↦ ∑' n : ℕ, s ^ n * (Polynomial.legendre n).eval t) =ᶠ[𝓝 r]
        fun s ↦ (1 - 2 * s * t + s ^ 2) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hr).1 (abs_lt.mp hr).2] with s hs
    have hs_abs : |s| < 1 := abs_lt.mpr hs
    have hpos : 0 < 1 - 2 * s * t + s ^ 2 := one_sub_two_mul_add_sq_pos hs_abs ht
    rw [Polynomial.tsum_pow_mul_legendre hs_abs ht, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  have hq : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * t + s ^ 2) (2 * r - 2 * t) r :=
    (((hasDerivAt_const r (1 : ℝ)).sub (((hasDerivAt_id r).const_mul 2).mul_const t)).add
      (hasDerivAt_pow 2 r)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring)
  have hden : 0 < 1 - 2 * r * t + r ^ 2 := one_sub_two_mul_add_sq_pos hr ht
  have hderiv_closed :
      HasDerivAt (fun s : ℝ ↦ (1 - 2 * s * t + s ^ 2) ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * (1 - 2 * r * t + r ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * r - 2 * t)) r := by
    refine (hq.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hden.ne')).congr_deriv ?_
    rw [show (-(1 / 2 : ℝ) - 1 : ℝ) = -(3 / 2 : ℝ) by ring]; ring
  have hderiv_eq :
      ∑' n : ℕ, (n : ℝ) * r ^ (n - 1) * (Polynomial.legendre n).eval t =
        (-(1 / 2 : ℝ)) * (1 - 2 * r * t + r ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * r - 2 * t) :=
    ((hderiv_series.congr_of_eventuallyEq hcongr_nhds.symm).unique hderiv_closed)
  have hsumm_deriv :
      Summable fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1) * (Polynomial.legendre n).eval t := by
    refine Summable.of_norm_bounded hsumm_u fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
    have h1 := pow_le_pow_left₀ (abs_nonneg r) hrρ.le (n - 1)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n))
      (Polynomial.abs_legendre_eval_le_one n ht) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have hs0 : HasSum (fun n : ℕ ↦ r ^ n * (Polynomial.legendre n).eval t)
      ((1 - 2 * r * t + r ^ 2) ^ (-(1 / 2 : ℝ))) := by
    have heq : ∑' n : ℕ, r ^ n * (Polynomial.legendre n).eval t =
        (1 - 2 * r * t + r ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Polynomial.tsum_pow_mul_legendre hr ht, Real.sqrt_eq_rpow, ← Real.rpow_neg hden.le]
    exact heq ▸ (Polynomial.summable_pow_mul_legendre hr ht).hasSum
  have hs1 : HasSum (fun n : ℕ ↦ 2 * (n : ℝ) * r ^ n * (Polynomial.legendre n).eval t)
      (2 * r * ((-(1 / 2 : ℝ)) * (1 - 2 * r * t + r ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * r - 2 * t))) := by
    have hmul := (hsumm_deriv.hasSum.mul_left (2 * r))
    rw [hderiv_eq] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hsum := hs0.add hs1
  have hval :
      (1 - 2 * r * t + r ^ 2) ^ (-(1 / 2 : ℝ)) +
        2 * r * ((-(1 / 2 : ℝ)) * (1 - 2 * r * t + r ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * r - 2 * t)) =
      poissonKernel3DFormula r t := by
    rw [poissonKernel3DFormula_def, eq_div_iff (Real.rpow_pos_of_pos hden _).ne']
    have hpow1 : (1 - 2 * r * t + r ^ 2) ^ (-(1 / 2 : ℝ)) *
        (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2) = 1 - 2 * r * t + r ^ 2 := by
      rw [← Real.rpow_add hden, show -(1 / 2 : ℝ) + (3 : ℝ) / 2 = 1 by ring, Real.rpow_one]
    have hpow2 : (1 - 2 * r * t + r ^ 2) ^ (-(3 / 2 : ℝ)) *
        (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hden, neg_add_cancel, Real.rpow_zero]
    linear_combination hpow1 - r * (2 * r - 2 * t) * hpow2
  rw [hval] at hsum
  exact hsum.congr_fun fun n ↦ by ring

/-- Summability of `n ↦ (2 * n + 1) * r ^ n * P_n(t)` for $|r| < 1$ and $t \in [-1, 1]$. -/
theorem summable_two_mul_add_one_mul_pow_mul_legendre {r t : ℝ} (hr : |r| < 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Summable fun n : ℕ ↦ (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval t :=
  (hasSum_two_mul_add_one_mul_pow_mul_legendre hr ht).summable

/-- Infinite-sum form of the Legendre expansion of the 3D Poisson kernel (`eqn:pk`). -/
theorem tsum_two_mul_add_one_mul_pow_mul_legendre {r t : ℝ} (hr : |r| < 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∑' n : ℕ, (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval t =
      poissonKernel3DFormula r t :=
  (hasSum_two_mul_add_one_mul_pow_mul_legendre hr ht).tsum_eq

private lemma three_mul_volume_real_unitBall3 :
    (3 : ℝ) * volume.real (Metric.ball (0 : E3) 1) = 4 * Real.pi := by
  have h := (Measure.toSphere_real_apply_univ (μ := (volume : Measure E3))).symm
  rw [finrank_euclideanSpace_fin, ← sphereMeasure3_def, sphereMeasure3_real_univ] at h
  simpa using h

/-- **Exact 3D Poisson kernel formula (`eqn:pk`)**: for $0 \le r < 1$ and
$\eta, \xi \in \mathbb{S}^2$,
$4\pi K(r\eta, \xi) = \frac{1 - r^2}{(1 - 2 r \langle \eta, \xi \rangle + r^2)^{3/2}}$. -/
theorem four_pi_mul_ballPoissonKernel_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (η ξ : UnitSphere3) :
    4 * Real.pi * TauCeti.ballPoissonKernel 3 (r • (η : E3)) (ξ : E3) =
      poissonKernel3DFormula r ⟪(η : E3), (ξ : E3)⟫_ℝ := by
  have hη : ‖(η : E3)‖ = 1 := norm_eq_of_mem_sphere η
  have hξ : ‖(ξ : E3)‖ = 1 := norm_eq_of_mem_sphere ξ
  have hnorm_rx : ‖r • (η : E3)‖ = r := by
    rw [norm_smul, hη, mul_one, Real.norm_of_nonneg hr0]
  have hinner_mem : ⟪(η : E3), (ξ : E3)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := abs_real_inner_le_norm (η : E3) (ξ : E3)
    rw [hη, hξ, mul_one] at h
    exact abs_le.mp h
  have hpos : 0 < 1 - 2 * r * ⟪(η : E3), (ξ : E3)⟫_ℝ + r ^ 2 :=
    one_sub_two_mul_add_sq_pos (by rwa [abs_of_nonneg hr0]) hinner_mem
  have hdist_sq : ‖r • (η : E3) - (ξ : E3)‖ ^ 2 =
      1 - 2 * r * ⟪(η : E3), (ξ : E3)⟫_ℝ + r ^ 2 := by
    rw [norm_sub_sq_real, hnorm_rx, hξ, real_inner_smul_left]
    ring
  have hdist_pow : ‖r • (η : E3) - (ξ : E3)‖ ^ 3 =
      (1 - 2 * r * ⟪(η : E3), (ξ : E3)⟫_ℝ + r ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (r • (η : E3) - (ξ : E3))), hdist_sq, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]
    norm_num
  rw [TauCeti.ballPoissonKernel_def, hnorm_rx, hdist_pow, poissonKernel3DFormula_def]
  simp only [Nat.cast_ofNat]
  rw [three_mul_volume_real_unitBall3]
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  have hden : (1 - 2 * r * ⟪(η : E3), (ξ : E3)⟫_ℝ + r ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hpos _).ne'
  field_simp [hpi, hden]

/-- Angular-coordinate form of the 3D Poisson kernel formula (`main.tex` lines 253–255). -/
theorem four_pi_mul_ballPoissonKernel_sphericalDir {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ φ θ' φ' : ℝ) :
    4 * Real.pi *
        TauCeti.ballPoissonKernel 3 (r • (sphericalDir θ φ : E3)) (sphericalDir θ' φ' : E3) =
      poissonKernel3DFormula r
        (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) := by
  rw [four_pi_mul_ballPoissonKernel_eq hr0 hr1, inner_sphericalDir_eq_sphericalCos,
    SphericalHarmonic.sphericalCos_def]

/-- **Legendre series representation of the 3D Poisson integral (`eqn:cs`)**: for integrable
$f : \mathbb{S}^2 \to \mathbb{R}$, $0 \le r < 1$, and $\eta \in \mathbb{S}^2$,
$P[f](r\eta) = \frac{1}{4\pi}\sum_{n=0}^\infty (2n+1)r^n
\int_{\mathbb{S}^2} P_n(\langle\eta,\xi\rangle) f(\xi)\,d\sigma(\xi)$. -/
theorem ballPoissonIntegral_eq_tsum_legendre {f : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (η : UnitSphere3) :
    TauCeti.ballPoissonIntegral f (r • (η : E3)) =
      (4 * Real.pi)⁻¹ * ∑' n : ℕ, (2 * (n : ℝ) + 1) * r ^ n *
        ∫ ξ : UnitSphere3, (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ
          ∂sphereMeasure3 := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hinner_mem (ξ : UnitSphere3) : ⟪(η : E3), (ξ : E3)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := abs_real_inner_le_norm (η : E3) (ξ : E3)
    rw [norm_eq_of_mem_sphere η, norm_eq_of_mem_sphere ξ, mul_one] at h
    exact abs_le.mp h
  let F (n : ℕ) (ξ : UnitSphere3) : ℝ :=
    (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ
  have hF_int (n : ℕ) : Integrable (F n) sphereMeasure3 := by
    have hc : Continuous (fun ξ : UnitSphere3 ↦
        (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) := by
      fun_prop
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hf.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun ξ ↦ hC ξ (mem_univ ξ))
  have hF_norm : Summable fun n : ℕ ↦ ∫ ξ : UnitSphere3, ‖F n ξ‖ ∂sphereMeasure3 := by
    have hmaj : Summable fun n : ℕ ↦
        ((2 * (n : ℝ) + 1) * r ^ n) * ∫ ξ : UnitSphere3, ‖f ξ‖ ∂sphereMeasure3 := by
      have hs : Summable fun n : ℕ ↦ (2 * (n : ℝ) + 1) * r ^ n := by
        have h1 := summable_nat_mul_pow_abs_lt_one hr0 hr1
        have h2 := summable_geometric_of_lt_one hr0 hr1
        exact ((h1.mul_left 2).sub h2).congr fun n ↦ by ring
      exact hs.mul_right _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hmaj
    rw [← integral_const_mul]
    refine integral_mono ((hF_int n).norm) (hf.norm.const_mul _) fun ξ ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity)
      (pow_nonneg hr0 n)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Polynomial.abs_legendre_eval_le_one n (hinner_mem ξ))
        (norm_nonneg (f ξ))).trans_eq (one_mul _)) (by positivity)
  have htsum := (integral_tsum_of_summable_integral_norm hF_int hF_norm).symm
  rw [TauCeti.ballPoissonIntegral_def, ← sphereMeasure3_def]
  have hkern : (fun ξ : UnitSphere3 ↦ TauCeti.ballPoissonKernel 3 (r • (η : E3)) (ξ : E3) * f ξ) =
      fun ξ ↦ (4 * Real.pi)⁻¹ * ∑' n : ℕ, F n ξ := by
    ext ξ
    have hK :=
      congr_arg (fun z ↦ (4 * Real.pi)⁻¹ * z) (four_pi_mul_ballPoissonKernel_eq hr0 hr1 η ξ)
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hK
    rw [hK, ← tsum_two_mul_add_one_mul_pow_mul_legendre hr_abs (hinner_mem ξ),
      mul_assoc (4 * Real.pi)⁻¹ _ (f ξ), ← tsum_mul_right]
  have hterm (n : ℕ) :
      ∫ ξ : UnitSphere3, F n ξ ∂sphereMeasure3 =
        (2 * (n : ℝ) + 1) * r ^ n *
          ∫ ξ : UnitSphere3, (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ
            ∂sphereMeasure3 := by
    simp only [F, mul_assoc]
    rw [integral_const_mul, integral_const_mul]
  rw [hkern, integral_const_mul, htsum]
  simp_rw [hterm]

/-- **Spherical harmonic series representation of the 3D Poisson integral** (`eqn:sts`):
$P[f](r\eta) = \sum_{n=0}^\infty r^n \sum_{m=-n}^n a_{nm}(f) Y_n^m(\eta)$. -/
theorem ballPoissonIntegral_eq_tsum_fourierLaplace {f : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (η : UnitSphere3) :
    ((TauCeti.ballPoissonIntegral f (r • (η : E3)) : ℝ) : ℂ) =
      ∑' n : ℕ, (r : ℂ) ^ n * ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        fourierLaplaceCoeff (fun ξ ↦ (f ξ : ℂ)) n m * sphericalHarmonicSphere n m η := by
  rw [ballPoissonIntegral_eq_tsum_legendre hf hr0 hr1 η, Complex.ofReal_mul, Complex.ofReal_tsum,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hterm :
      (((4 * Real.pi)⁻¹ : ℝ) : ℂ) * (((2 * (n : ℝ) + 1) * r ^ n *
          ∫ ξ : UnitSphere3, (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ
            ∂sphereMeasure3 : ℝ) : ℂ) =
        (r : ℂ) ^ n * (((4 * Real.pi)⁻¹ * (2 * (n : ℝ) + 1) : ℝ) : ℂ) *
          ((∫ ξ : UnitSphere3, (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ
            ∂sphereMeasure3 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hterm, mul_assoc]
  congr 1
  have hcongr :
      (fun ξ : UnitSphere3 ↦
          ((((4 * Real.pi)⁻¹ * (2 * (n : ℝ) + 1)) *
            ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) : ℝ) : ℂ)) =
        fun ξ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          sphericalHarmonicSphere n m η * ((f ξ : ℂ) * star (sphericalHarmonicSphere n m ξ)) := by
    ext ξ
    have hadd := legendre_inner_eq_sum_sphericalHarmonicSphere n η ξ
    have h4pi : (4 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
    have h2n1 : (2 * (n : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * (n : ℝ) + 1) ≠ 0)
    have hadd' :
        (((4 * Real.pi)⁻¹ * (2 * (n : ℝ) + 1) *
            (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ : ℝ) : ℂ) =
          ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
            sphericalHarmonicSphere n m η * star (sphericalHarmonicSphere n m ξ) := by
      rw [Complex.ofReal_mul, hadd]
      push_cast
      field_simp [h4pi, h2n1]
    have hreal_assoc :
        ((4 * Real.pi)⁻¹ * (2 * (n : ℝ) + 1)) *
            ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) =
          ((4 * Real.pi)⁻¹ * (2 * (n : ℝ) + 1) *
            (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) * f ξ := by ring
    rw [hreal_assoc, Complex.ofReal_mul, hadd', Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hof :
      ((∫ ξ : UnitSphere3,
          ((4 * Real.pi)⁻¹ * (2 * (n : ℝ) + 1)) *
            ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) ∂sphereMeasure3 : ℝ) :
        ℂ) =
        ∫ ξ : UnitSphere3,
          ((((4 * Real.pi)⁻¹ * (2 * (n : ℝ) + 1)) *
            ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) : ℝ) : ℂ)
            ∂sphereMeasure3 := integral_ofReal.symm
  rw [← Complex.ofReal_mul, ← integral_const_mul, hof, hcongr,
    integral_finsetSum (Finset.Icc (-(n : ℤ)) n)
      (f := fun m (ξ : UnitSphere3) ↦
        sphericalHarmonicSphere n m η * ((f ξ : ℂ) * star (sphericalHarmonicSphere n m ξ)))
      fun m _ ↦ (integrable_sphere_real_mul (continuous_sphericalHarmonicSphere n m).star
        hf).const_mul _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, fourierLaplaceCoeff_def, mul_comm]

/-- The 3D Poisson integral of any boundary data is harmonic on the open unit ball `unitBall3`. -/
theorem harmonicOnNhd_ballPoissonIntegral_unitBall3 (f : UnitSphere3 → ℝ) :
    InnerProductSpace.HarmonicOnNhd (TauCeti.ballPoissonIntegral f) unitBall3 :=
  TauCeti.harmonicOnNhd_ballPoissonIntegral.mono fun x hx hs ↦
    (mem_unitBall3_iff x |>.mp hx).ne (mem_sphere_zero_iff_norm.mp hs)

/-! ### Section 2: Maximum Principle, Comparison Principle, and Witnesses -/

/-- **Kernel nonnegativity (`eqn:pe`)**: for $x \in B$ and $\xi \in \mathbb{S}^2$,
$K(x, \xi) \ge 0$. -/
theorem ballPoissonKernel_nonneg_of_norm_lt_one {x : E3} (hx : ‖x‖ < 1) (ξ : UnitSphere3) :
    0 ≤ TauCeti.ballPoissonKernel 3 x (ξ : E3) :=
  (TauCeti.ballPoissonKernel_pos_on_sphere x hx ξ).le

/-- **Unit mean (`eqn:ave`)**: for $x \in B$, $\int_{\mathbb{S}^2} K(x, \xi)\,d\sigma(\xi) = 1$. -/
theorem integral_ballPoissonKernel_fin_three_eq_one {x : E3} (hx : ‖x‖ < 1) :
    ∫ ξ : UnitSphere3, TauCeti.ballPoissonKernel 3 x (ξ : E3) ∂sphereMeasure3 = 1 := by
  rw [sphereMeasure3_def]
  exact TauCeti.integral_ballPoissonKernel (n := 3) (by decide) hx

/-- **Unit mean in normalized 3D formula (`eqn:ave`)**: for $0 \le r < 1$ and
$\eta \in \mathbb{S}^2$, $\frac{1}{4\pi} \int_{\mathbb{S}^2} K(r\eta, \xi)\,d\sigma(\xi) = 1$. -/
theorem integral_poissonKernel3DFormula_eq_four_pi {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (η : UnitSphere3) :
    (4 * Real.pi)⁻¹ * ∫ ξ : UnitSphere3, poissonKernel3DFormula r ⟪(η : E3), (ξ : E3)⟫_ℝ
        ∂sphereMeasure3 = 1 := by
  have hcongr :
      (fun ξ : UnitSphere3 ↦ poissonKernel3DFormula r ⟪(η : E3), (ξ : E3)⟫_ℝ) =
        fun ξ : UnitSphere3 ↦
          4 * Real.pi * TauCeti.ballPoissonKernel 3 (r • (η : E3)) (ξ : E3) :=
    funext fun ξ ↦ (four_pi_mul_ballPoissonKernel_eq hr0 hr1 η ξ).symm
  have hnorm : ‖r • (η : E3)‖ < 1 := by
    rwa [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_of_nonneg hr0]
  rw [hcongr, integral_const_mul, integral_ballPoissonKernel_fin_three_eq_one hnorm, mul_one,
    inv_mul_cancel₀ (by positivity)]

/-- **Comparison principle**: if $f, f' \in L^1(\mathbb{S}^2)$ satisfy $f \le f'$ almost
everywhere on $\mathbb{S}^2$, then $P[f](x) \le P[f'](x)$ for every $x \in B$. -/
theorem ballPoissonIntegral_le_of_ae_le {f f' : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) (hf' : Integrable f' sphereMeasure3)
    (hle : f ≤ᵐ[sphereMeasure3] f') {x : E3} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral f x ≤ TauCeti.ballPoissonIntegral f' x := by
  rw [TauCeti.ballPoissonIntegral_def, TauCeti.ballPoissonIntegral_def]
  rw [sphereMeasure3_def] at hf hf' hle
  refine integral_mono_ae (TauCeti.integrable_ballPoissonKernel_mul hf)
    (TauCeti.integrable_ballPoissonKernel_mul hf') ?_
  filter_upwards [hle] with ξ hξ
  exact mul_le_mul_of_nonneg_left hξ (ballPoissonKernel_nonneg_of_norm_lt_one hx ξ)

/-- **Comparison principle for piecewise-continuous data** (Section 3): if $f, f'$ are piecewise
continuous on $\mathbb{S}^2$ and $f \le f'$ outside a finite exceptional set $S$, then
$P[f](x) \le P[f'](x)$ for all $x \in B$. -/
theorem ballPoissonIntegral_le_of_piecewise_le {f f' : UnitSphere3 → ℝ}
    {D D' : Finset UnitSphere3} (S : Finset UnitSphere3)
    (hf : IsPiecewiseContOnSphere f D) (hf' : IsPiecewiseContOnSphere f' D')
    (hle : ∀ ξ : UnitSphere3, ξ ∉ S → f ξ ≤ f' ξ)
    {x : E3} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral f x ≤ TauCeti.ballPoissonIntegral f' x := by
  refine ballPoissonIntegral_le_of_ae_le hf.integrable hf'.integrable ?_ hx
  have hnull : sphereMeasure3 (S : Set UnitSphere3) = 0 :=
    S.finite_toSet.measure_zero sphereMeasure3
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ξ hξ
  exact hle ξ (by simpa using hξ)

/-- **Comparison principle off `D`** matching `main.tex` line 269: if $f, f'$ are piecewise
continuous with discontinuity set $D$ and $f \le f'$ on $\mathbb{S}^2 \setminus D$, then
$P[f](x) \le P[f'](x)$ for all $x \in B$. -/
theorem ballPoissonIntegral_le_of_piecewise_le_compl {f f' : UnitSphere3 → ℝ}
    {D : Finset UnitSphere3} (hf : IsPiecewiseContOnSphere f D)
    (hf' : IsPiecewiseContOnSphere f' D)
    (hle : ∀ ξ ∈ (D : Set UnitSphere3)ᶜ, f ξ ≤ f' ξ) {x : E3} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral f x ≤ TauCeti.ballPoissonIntegral f' x :=
  ballPoissonIntegral_le_of_piecewise_le D hf hf' (fun ξ hξ ↦ hle ξ hξ) hx

/-- **Maximum principle (`eqn:mp`) for bounded integrable data**: for integrable bounded
$f : \mathbb{S}^2 \to \mathbb{R}$ and $x \in B$,
$\inf_{\mathbb{S}^2} f \le P[f](x) \le \sup_{\mathbb{S}^2} f$. -/
theorem ballPoissonIntegral_mem_Icc_of_bdd {f : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) (hb_below : BddBelow (Set.range f))
    (hb_above : BddAbove (Set.range f)) {x : E3} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral f x ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) := by
  rw [sphereMeasure3_def] at hf
  have hlo : (fun _ : UnitSphere3 ↦ sInf (Set.range f)) ≤ f :=
    fun ξ ↦ csInf_le hb_below ⟨ξ, rfl⟩
  have hhi : f ≤ fun _ : UnitSphere3 ↦ sSup (Set.range f) :=
    fun ξ ↦ le_csSup hb_above ⟨ξ, rfl⟩
  refine ⟨?_, ?_⟩
  · calc sInf (Set.range f)
        = TauCeti.ballPoissonIntegral (fun _ : UnitSphere3 ↦ sInf (Set.range f)) x :=
          (TauCeti.ballPoissonIntegral_const (n := 3) (by decide) hx _).symm
      _ ≤ TauCeti.ballPoissonIntegral f x :=
          TauCeti.ballPoissonIntegral_mono (integrable_const _) hf hlo hx
  · calc TauCeti.ballPoissonIntegral f x
        ≤ TauCeti.ballPoissonIntegral (fun _ : UnitSphere3 ↦ sSup (Set.range f)) x :=
          TauCeti.ballPoissonIntegral_mono hf (integrable_const _) hhi hx
      _ = sSup (Set.range f) :=
          TauCeti.ballPoissonIntegral_const (n := 3) (by decide) hx _

/-- **Maximum principle (`eqn:mp`) for piecewise-continuous data**. -/
theorem ballPoissonIntegral_mem_Icc_of_isPiecewiseContOnSphere {f : UnitSphere3 → ℝ}
    {D : Finset UnitSphere3} (hf : IsPiecewiseContOnSphere f D) {x : E3} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral f x ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) := by
  have hbdd := (isPiecewiseContOnSphere_iff f D).mp hf
  exact ballPoissonIntegral_mem_Icc_of_bdd hf.integrable hbdd.2.2 hbdd.2.1 hx

/-- **Maximum principle (`eqn:mp`) for continuous boundary data**. -/
theorem ballPoissonIntegral_mem_Icc_of_continuous {f : UnitSphere3 → ℝ} (hf : Continuous f)
    {x : E3} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral f x ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) :=
  ballPoissonIntegral_mem_Icc_of_isPiecewiseContOnSphere
    (isPiecewiseContOnSphere_of_continuous hf ∅) hx

/-! ### Concrete Witnesses -/

/-- Witness: at the origin $r = 0$, the 3D Poisson kernel is identically $(4\pi)^{-1}$. -/
theorem ballPoissonKernel_fin_three_zero_left (ξ : UnitSphere3) :
    TauCeti.ballPoissonKernel 3 0 (ξ : E3) = (4 * Real.pi)⁻¹ := by
  have h := four_pi_mul_ballPoissonKernel_eq (r := 0) le_rfl zero_lt_one ξ ξ
  rw [zero_smul, poissonKernel3DFormula_zero_left] at h
  have h4pi : (4 * Real.pi) ≠ 0 := by positivity
  exact eq_inv_of_mul_eq_one_right (by linarith)

/-- Witness: the 3D Poisson integral of the constant function `1` is identically `1` on $B$. -/
theorem ballPoissonIntegral_const_one {x : E3} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral (fun _ : UnitSphere3 ↦ (1 : ℝ)) x = 1 :=
  TauCeti.ballPoissonIntegral_const (n := 3) (by decide) hx 1

/-- Non-constant harmonic witness: the 3D Poisson integral of the coordinate function
$\xi \mapsto \xi_2$ reproduces $x \mapsto x_2$ on the open unit ball $B$. -/
theorem ballPoissonIntegral_coord_two {x : E3} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) x = x 2 := by
  obtain ⟨r, hr0, hr1, η, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ η : UnitSphere3, r • (η : E3) = x := by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, le_rfl, zero_lt_one, sphericalDir 0 0, zero_smul _ _⟩
    · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      refine ⟨‖x‖, norm_nonneg x, hx, ⟨‖x‖⁻¹ • x, by simp [norm_smul, hnorm]⟩, by
        simp [smul_smul, hnorm]⟩
  have hf_int : Integrable (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) sphereMeasure3 :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
      continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hY : MvPolynomial.sphereEval (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 1 :=
    MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule
      (MvPolynomial.mem_harmonicSubmodule_iff.mpr
        ⟨MvPolynomial.isHomogeneous_X ℝ 2,
          (MvPolynomial.isHomogeneous_X ℝ 2).laplacian_eq_zero_of_le_one le_rfl⟩)
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 1 := ⟨_, hY⟩
  have hterm (n : ℕ) :
      ∫ ξ : UnitSphere3, (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * (ξ : E3) 2
          ∂sphereMeasure3 =
        if n = 1 then (4 * Real.pi / 3) * (η : E3) 2 else 0 := by
    have hfh := MvPolynomial.integral_toSphere_funkHecke_fin_three η
      ((Polynomial.legendre n).continuous.intervalIntegrable (-1) 1) Y
    have hY_apply (u : UnitSphere3) : (Y : C(UnitSphere3, ℝ)) u = (u : E3) 2 := by
      simp [Y, MvPolynomial.sphereEval_apply]
    simp_rw [hY_apply, ← sphereMeasure3_def] at hfh
    rw [hfh, MvPolynomial.funkHeckeEigenvalue_def, Polynomial.integral_legendre_mul_legendre]
    by_cases hne : n = 1
    · subst hne; simp only [↓reduceIte]; ring
    · simp [hne, Ne.symm hne]
  rw [ballPoissonIntegral_eq_tsum_legendre hf_int hr0 hr1 η]
  simp_rw [hterm, mul_ite, mul_zero]
  rw [tsum_ite_eq 1]
  have h4pi : (4 * Real.pi) ≠ 0 := by positivity
  simp only [Nat.cast_one, pow_one, PiLp.smul_apply, smul_eq_mul]
  field_simp [h4pi]; ring

/-- Non-continuous piecewise-continuous witness: modifying $\xi \mapsto \xi_2$ at the north pole
`sphericalDir 0 0` yields a strictly non-continuous function in `IsPiecewiseContOnSphere`. -/
theorem isPiecewiseContOnSphere_spike_witness :
    IsPiecewiseContOnSphere
        (fun ξ : UnitSphere3 ↦ if ξ = sphericalDir 0 0 then (2 : ℝ) else (ξ : E3) 2)
        {sphericalDir 0 0} ∧
      ¬ Continuous
        (fun ξ : UnitSphere3 ↦ if ξ = sphericalDir 0 0 then (2 : ℝ) else (ξ : E3) 2) := by
  classical
  let g : UnitSphere3 → ℝ := fun ξ ↦ if ξ = sphericalDir 0 0 then (2 : ℝ) else (ξ : E3) 2
  have hcont_on : ContinuousOn g (({sphericalDir 0 0} : Finset UnitSphere3)ᶜ) := by
    refine ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
      continuous_subtype_val).continuousOn.congr fun ξ hξ ↦ ?_
    simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at hξ
    simp [g, hξ]
  have hbdd_above : BddAbove (Set.range g) := ⟨2, by
    rintro _ ⟨ξ, rfl⟩
    dsimp only [g]
    split_ifs
    · exact le_rfl
    · exact ((le_abs_self _).trans
        ((PiLp.norm_apply_le (ξ : E3) 2).trans_eq (norm_eq_of_mem_sphere ξ))).trans (by norm_num)⟩
  have hbdd_below : BddBelow (Set.range g) := ⟨-1, by
    rintro _ ⟨ξ, rfl⟩
    dsimp only [g]
    split_ifs
    · norm_num
    · exact neg_le_of_abs_le <|
        (PiLp.norm_apply_le (ξ : E3) 2).trans_eq (norm_eq_of_mem_sphere ξ)⟩
  refine ⟨⟨hcont_on, hbdd_above, hbdd_below⟩, fun hcg ↦ ?_⟩
  have hc_curve : Continuous (fun t : ℝ ↦ sphericalDir t 0) :=
    continuous_sphericalDir.comp (continuous_id.prodMk continuous_const)
  have hlim :
      Tendsto (fun t : ℝ ↦ g (sphericalDir t 0)) (𝓝[>] (0 : ℝ)) (𝓝 (g (sphericalDir 0 0))) :=
    (hcg.continuousAt.tendsto.comp hc_curve.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ g (sphericalDir t 0)) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ Real.cos t := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with t ht0 htπ
    have hne : sphericalDir t 0 ≠ sphericalDir 0 0 := by
      intro heq
      have h2 := congrArg (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) heq
      simp only [sphericalDir_two, Real.cos_zero] at h2
      have hlt : Real.cos t < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0.le, htπ.le⟩ ht0
      linarith
    simp [g, hne]
  have hlim_cos : Tendsto (fun t : ℝ ↦ g (sphericalDir t 0)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' hev.symm
  have heq : g (sphericalDir 0 0) = 1 := tendsto_nhds_unique hlim hlim_cos
  simp [g] at heq

/-- Off-finite-set comparison witness: the Poisson integral of the spiked coordinate function
agrees with $x \mapsto x_2$ on the open unit ball $B$. -/
theorem ballPoissonIntegral_spike_witness {x : E3} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral
        (fun ξ : UnitSphere3 ↦ if ξ = sphericalDir 0 0 then (2 : ℝ) else (ξ : E3) 2) x = x 2 := by
  classical
  let g : UnitSphere3 → ℝ := fun ξ ↦ if ξ = sphericalDir 0 0 then (2 : ℝ) else (ξ : E3) 2
  have hg_pc := isPiecewiseContOnSphere_spike_witness.1
  have hz_pc : IsPiecewiseContOnSphere (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) {sphericalDir 0 0} :=
    isPiecewiseContOnSphere_of_continuous
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val) _
  have hle1 : TauCeti.ballPoissonIntegral g x ≤
      TauCeti.ballPoissonIntegral (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) x :=
    ballPoissonIntegral_le_of_piecewise_le {sphericalDir 0 0} hg_pc hz_pc
      (fun ξ hξ ↦ by
        have hne : ξ ≠ sphericalDir 0 0 := by simpa using hξ
        dsimp only [g]
        simp [hne]) hx
  have hle2 : TauCeti.ballPoissonIntegral (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) x ≤
      TauCeti.ballPoissonIntegral g x :=
    ballPoissonIntegral_le_of_piecewise_le {sphericalDir 0 0} hz_pc hg_pc
      (fun ξ hξ ↦ by
        have hne : ξ ≠ sphericalDir 0 0 := by simpa using hξ
        dsimp only [g]
        simp [hne]) hx
  rw [ballPoissonIntegral_coord_two hx] at hle1 hle2
  exact le_antisymm hle1 hle2

end Papers.arxiv_2610_13793

end
