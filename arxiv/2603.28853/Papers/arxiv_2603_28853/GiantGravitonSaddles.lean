module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.GiantGravitons

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Maximal Giant Gravitons: Planar EFT Saddles on the Self-Dual Torus

This module formalizes the complexified cross-ratio identity for the normalized planar EFT saddles,
their $N \to \infty$ Riemann-sum convergence along the self-dual torus fiber
$T^2_{\boldsymbol{\rho}_*}$ to $\phi^{(\mathrm{GG})}(\boldsymbol{t})$ independently of
$y \ne 0$, and the exponential suppression of the middle saddle from Section 4.3 of Poland and
Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `zOfRhoComplex`, `uOfRhoComplex`, `vOfRhoComplex`, `normalizedCrossRatioSaddle`,
  `normalizedCrossRatioSaddle_eq_sum`: complexified cross ratios and exact geometric-sum formula
  for the desingularized leading saddle combination.
- `torusPt`, `chi_torus_sum_tendsto`, `normalizedCrossRatioSaddle_tendsto`: uniform quadratic
  approximation of $\chi(\rho_* e^{i\theta})$ by $e^{i\sqrt{2}\theta}$ and $N \to \infty$
  convergence on the self-dual torus to $\phi^{(\mathrm{GG})}(\boldsymbol{t})$.
- `planarSaddleFC_ratio_tendsto`, `middleSaddle_tendsto_zero`: $y$-independent convergence of the
  normalized planar EFT saddles on the Euclidean R-symmetry self-dual line ($y \ne 0$) and
  exponential suppression of the middle saddle.

## Source correspondence

- `\label{eq:GGsaddles}`, `\label{GGclassicalmeasure}` (Sec. 4.3):
  `zOfRhoComplex`, `uOfRhoComplex`, `vOfRhoComplex`, `normalizedCrossRatioSaddle`,
  `normalizedCrossRatioSaddle_eq_sum`, `chi_torus_sum_tendsto`,
  `normalizedCrossRatioSaddle_tendsto`, `planarSaddleFC_ratio_tendsto`,
  `middleSaddle_tendsto_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Complexified cross-ratio saddle identities -/

/-- Complex cross-ratio $z(r) = 4 r / (1 + r)^2$ on $\mathbb{C}$. -/
noncomputable def zOfRhoComplex (r : ℂ) : ℂ := 4 * r / (1 + r) ^ 2

theorem zOfRhoComplex_def (r : ℂ) : zOfRhoComplex r = 4 * r / (1 + r) ^ 2 := by rfl

/-- Complex cross-ratio $\mathfrak{u}_{\mathrm{CFT}}(r_1, r_2) = z(r_1) z(r_2)$. -/
noncomputable def uOfRhoComplex (r₁ r₂ : ℂ) : ℂ := zOfRhoComplex r₁ * zOfRhoComplex r₂

theorem uOfRhoComplex_def (r₁ r₂ : ℂ) :
    uOfRhoComplex r₁ r₂ = zOfRhoComplex r₁ * zOfRhoComplex r₂ := by rfl

/-- Complex cross-ratio $\mathfrak{v}_{\mathrm{CFT}}(r_1, r_2) = (1 - z(r_1))(1 - z(r_2))$. -/
noncomputable def vOfRhoComplex (r₁ r₂ : ℂ) : ℂ :=
  (1 - zOfRhoComplex r₁) * (1 - zOfRhoComplex r₂)

theorem vOfRhoComplex_def (r₁ r₂ : ℂ) :
    vOfRhoComplex r₁ r₂ = (1 - zOfRhoComplex r₁) * (1 - zOfRhoComplex r₂) := by rfl

/-- Normalized finite-$N$ saddle cross-ratio factor $((u/v)^N - 1) / (4 N (u - v))$. -/
noncomputable def normalizedCrossRatioSaddle (N : ℕ) (r₁ r₂ : ℂ) : ℂ :=
  ((uOfRhoComplex r₁ r₂ / vOfRhoComplex r₁ r₂) ^ N - 1) /
    (4 * (N : ℂ) * (uOfRhoComplex r₁ r₂ - vOfRhoComplex r₁ r₂))

theorem normalizedCrossRatioSaddle_def (N : ℕ) (r₁ r₂ : ℂ) :
    normalizedCrossRatioSaddle N r₁ r₂ =
      ((uOfRhoComplex r₁ r₂ / vOfRhoComplex r₁ r₂) ^ N - 1) /
        (4 * (N : ℂ) * (uOfRhoComplex r₁ r₂ - vOfRhoComplex r₁ r₂)) := by rfl

/-- Torus fiber point $\rho_* e^{i 2\pi a / N}$ parameterized by $a \in \mathbb{R}$ and $N$. -/
noncomputable def torusPt (a : ℝ) (N : ℕ) : ℂ :=
  (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * a / (N : ℝ) : ℝ) : ℂ))

theorem torusPt_def (a : ℝ) (N : ℕ) :
    torusPt a N =
      (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * a / (N : ℝ) : ℝ) : ℂ)) := by rfl

private lemma one_sub_zOfRhoComplex {r : ℂ} (h1pr : 1 + r ≠ 0) :
    1 - zOfRhoComplex r = (1 - r) ^ 2 / (1 + r) ^ 2 := by
  rw [zOfRhoComplex]; field_simp [pow_ne_zero 2 h1pr]; ring

private lemma one_add_chiOfRhoComplex {r : ℂ} (h1mr : 1 - r ≠ 0) :
    1 + chiOfRhoComplex r = (1 + r) ^ 2 / (1 - r) ^ 2 := by
  rw [chiOfRhoComplex_apply]; field_simp [pow_ne_zero 2 h1mr]; ring

private lemma uOfRhoComplex_div_vOfRhoComplex {r₁ r₂ : ℂ} (h1pr₁ : 1 + r₁ ≠ 0)
    (h1mr₁ : 1 - r₁ ≠ 0) (h1pr₂ : 1 + r₂ ≠ 0) (h1mr₂ : 1 - r₂ ≠ 0) :
    uOfRhoComplex r₁ r₂ / vOfRhoComplex r₁ r₂ = chiOfRhoComplex r₁ * chiOfRhoComplex r₂ := by
  rw [uOfRhoComplex, vOfRhoComplex, one_sub_zOfRhoComplex h1pr₁, one_sub_zOfRhoComplex h1pr₂,
    zOfRhoComplex, zOfRhoComplex, chiOfRhoComplex_apply, chiOfRhoComplex_apply]
  field_simp [pow_ne_zero 2 h1pr₁, pow_ne_zero 2 h1pr₂, pow_ne_zero 2 h1mr₁,
    pow_ne_zero 2 h1mr₂]

private lemma uOfRhoComplex_sub_vOfRhoComplex {r₁ r₂ : ℂ} (h1pr₁ : 1 + r₁ ≠ 0)
    (h1mr₁ : 1 - r₁ ≠ 0) (h1pr₂ : 1 + r₂ ≠ 0) (h1mr₂ : 1 - r₂ ≠ 0) :
    uOfRhoComplex r₁ r₂ - vOfRhoComplex r₁ r₂ =
      (chiOfRhoComplex r₁ * chiOfRhoComplex r₂ - 1) /
        ((1 + chiOfRhoComplex r₁) * (1 + chiOfRhoComplex r₂)) := by
  rw [uOfRhoComplex, vOfRhoComplex, one_sub_zOfRhoComplex h1pr₁, one_sub_zOfRhoComplex h1pr₂,
    zOfRhoComplex, zOfRhoComplex, one_add_chiOfRhoComplex h1mr₁,
    one_add_chiOfRhoComplex h1mr₂, chiOfRhoComplex_apply, chiOfRhoComplex_apply]
  field_simp [pow_ne_zero 2 h1pr₁, pow_ne_zero 2 h1pr₂, pow_ne_zero 2 h1mr₁,
    pow_ne_zero 2 h1mr₂]

/-- Geometric-sum rewriting of `normalizedCrossRatioSaddle` in terms of
$\chi(r_1) \chi(r_2)$. -/
theorem normalizedCrossRatioSaddle_eq_sum {N : ℕ} {r₁ r₂ : ℂ} (h1pr₁ : 1 + r₁ ≠ 0)
    (h1mr₁ : 1 - r₁ ≠ 0) (h1pr₂ : 1 + r₂ ≠ 0) (h1mr₂ : 1 - r₂ ≠ 0)
    (hchi : chiOfRhoComplex r₁ * chiOfRhoComplex r₂ ≠ 1) :
    normalizedCrossRatioSaddle N r₁ r₂ =
      ((1 + chiOfRhoComplex r₁) * (1 + chiOfRhoComplex r₂) / (4 * (N : ℂ))) *
        ∑ k ∈ Finset.range N, (chiOfRhoComplex r₁ * chiOfRhoComplex r₂) ^ k := by
  rw [normalizedCrossRatioSaddle, uOfRhoComplex_div_vOfRhoComplex h1pr₁ h1mr₁ h1pr₂ h1mr₂,
    uOfRhoComplex_sub_vOfRhoComplex h1pr₁ h1mr₁ h1pr₂ h1mr₂]
  set w := chiOfRhoComplex r₁ * chiOfRhoComplex r₂
  have hgeom : w ^ N - 1 = (w - 1) * ∑ k ∈ Finset.range N, w ^ k := by
    rw [mul_comm]; exact (geom_sum_mul w N).symm
  have h1 : 1 + chiOfRhoComplex r₁ ≠ 0 := by
    rw [one_add_chiOfRhoComplex h1mr₁]
    exact div_ne_zero (pow_ne_zero 2 h1pr₁) (pow_ne_zero 2 h1mr₁)
  have h2 : 1 + chiOfRhoComplex r₂ ≠ 0 := by
    rw [one_add_chiOfRhoComplex h1mr₂]
    exact div_ne_zero (pow_ne_zero 2 h1pr₂) (pow_ne_zero 2 h1mr₂)
  by_cases hN : N = 0
  · simp [hN]
  · rw [hgeom]; field_simp [h1, h2, sub_ne_zero.mpr hchi, Nat.cast_ne_zero.mpr hN]

/-! ### 2. Torus quadratic approximation and Riemann-sum limit -/

private lemma norm_one_sub_rhoStar_exp (θ : ℝ) :
    ‖(1 : ℂ) - (rhoStar : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
      2 * rhoStar * (3 - Real.cos θ) := by
  have hnsq : Complex.normSq ((1 : ℂ) - (rhoStar : ℂ) * Complex.exp (Complex.I * θ)) =
      2 * rhoStar * (3 - Real.cos θ) := by
    rw [Complex.normSq_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : rhoStar ^ 2 + 1 = 6 * rhoStar := by
      rw [rhoStar_def]; linear_combination 4 * hr2
    linear_combination rhoStar ^ 2 * hcs + hsq
  rw [← Complex.normSq_eq_norm_sq, hnsq]

private lemma norm_chiOfRhoComplex_torus (θ : ℝ) :
    ‖chiOfRhoComplex ((rhoStar : ℂ) * Complex.exp (Complex.I * θ))‖ = 2 / (3 - Real.cos θ) := by
  have hden_pos : 0 < 2 * rhoStar * (3 - Real.cos θ) :=
    mul_pos (mul_pos two_pos rhoStar_pos) (by linarith [Real.cos_le_one θ])
  rw [chiOfRhoComplex_apply, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg rhoStar_pos.le, mul_comm Complex.I (θ : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, mul_comm (θ : ℂ) Complex.I,
    norm_one_sub_rhoStar_exp θ]
  have h3 : 3 - Real.cos θ ≠ 0 := by linarith [Real.cos_le_one θ]
  field_simp [rhoStar_ne_zero, h3]; ring

private lemma norm_chiOfRhoComplex_torus_le_one (θ : ℝ) :
    ‖chiOfRhoComplex ((rhoStar : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ 1 := by
  rw [norm_chiOfRhoComplex_torus, div_le_one (by linarith [Real.cos_le_one θ])]
  linarith [Real.cos_le_one θ]

private lemma norm_chiOfRhoComplex_torus_lt_one {θ : ℝ} (hθ0 : θ ≠ 0) (hθ1 : |θ| ≤ 1) :
    ‖chiOfRhoComplex ((rhoStar : ℂ) * Complex.exp (Complex.I * θ))‖ < 1 := by
  rw [norm_chiOfRhoComplex_torus, div_lt_one (by linarith [Real.cos_le_one θ])]
  have hlt := Real.cos_lt_one_div_sqrt_sq_add_one
    (by linarith [(abs_le.mp hθ1).1, Real.pi_gt_three])
    (by linarith [(abs_le.mp hθ1).2, Real.pi_gt_three]) hθ0
  have h1 : 1 / Real.sqrt (θ ^ 2 + 1) ≤ 1 :=
    div_le_one_of_le₀ ((Real.le_sqrt' zero_lt_one).mpr (by linarith [sq_nonneg θ]))
      (Real.sqrt_nonneg _)
  linarith

private lemma norm_chiOfRhoComplex_torus_sub_exp_le {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    ‖chiOfRhoComplex ((rhoStar : ℂ) * Complex.exp (Complex.I * θ)) -
        Complex.exp (Complex.I * ((Real.sqrt 2 * θ : ℝ) : ℂ))‖ ≤ 20 * θ ^ 2 := by
  have hz1 : ‖Complex.I * (θ : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hz2 : ‖Complex.I * ((Real.sqrt 2 * θ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.sqrt_pos.mpr two_pos)]
    have hlt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith [abs_nonneg θ]
  have hb1 := Complex.exp_bound hz1 (n := 2) (by norm_num)
  have hb2 := Complex.exp_bound hz2 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb1 hb2
  norm_num at hb1 hb2
  rw [abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at hb2
  set e₁ := Complex.exp (Complex.I * θ)
  set e₂ := Complex.exp (Complex.I * ((Real.sqrt 2 * θ : ℝ) : ℂ))
  set δ₁ := e₁ - (1 + Complex.I * θ)
  set δ₂ := e₂ - (1 + Complex.I * ((Real.sqrt 2 * θ : ℝ) : ℂ))
  have hδ₁ : ‖δ₁‖ ≤ θ ^ 2 := by dsimp [δ₁, e₁]; linarith [sq_nonneg θ]
  have hδ₂ : ‖δ₂‖ ≤ 2 * θ ^ 2 := by
    dsimp [δ₂, e₂]; rw [Complex.ofReal_mul]; linarith [sq_nonneg θ]
  have he₁_sub : ‖e₁ - 1‖ ≤ 2 * |θ| := by
    calc ‖e₁ - 1‖ = ‖Complex.I * θ + δ₁‖ := by congr 1; dsimp [δ₁]; ring
      _ ≤ ‖Complex.I * (θ : ℂ)‖ + ‖δ₁‖ := norm_add_le _ _
      _ ≤ |θ| + θ ^ 2 := by
          gcongr; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * |θ| := by nlinarith [sq_abs θ, abs_nonneg θ]
  have hr_ne : (1 : ℂ) - (rhoStar : ℂ) * e₁ ≠ 0 := fun h0 ↦ by
    have hns := norm_one_sub_rhoStar_exp θ; rw [h0, norm_zero, zero_pow two_ne_zero] at hns
    linarith [mul_pos rhoStar_pos (by linarith [Real.cos_le_one θ] : 0 < 3 - Real.cos θ)]
  have hden_lb : 4 * rhoStar ≤ ‖((1 : ℂ) - (rhoStar : ℂ) * e₁) ^ 2‖ := by
    rw [norm_pow, norm_one_sub_rhoStar_exp θ]; nlinarith [rhoStar_pos, Real.cos_le_one θ]
  have hzero1 : (4 : ℂ) * rhoStar - (1 - (rhoStar : ℂ)) ^ 2 = 0 := by
    norm_cast; rw [one_sub_rhoStar, rhoStar_eq_sq]; ring
  have hzero2_real : 4 * rhoStar + 2 * rhoStar * (1 - rhoStar) -
      Real.sqrt 2 * (1 - rhoStar) ^ 2 = 0 := by
    rw [one_sub_rhoStar, rhoStar_eq_sq]; ring
  have hzero2 : (4 : ℂ) * rhoStar + 2 * (rhoStar : ℂ) * (1 - (rhoStar : ℂ)) -
      ((Real.sqrt 2 : ℝ) : ℂ) * (1 - (rhoStar : ℂ)) ^ 2 = 0 := by
    exact_mod_cast hzero2_real
  set d := (1 : ℂ) - (rhoStar : ℂ) * e₁
  have hnum_eq : 4 * (rhoStar : ℂ) * e₁ - e₂ * d ^ 2 =
      4 * (rhoStar : ℂ) * δ₁ - δ₂ * d ^ 2 -
        (1 + Complex.I * ((Real.sqrt 2 * θ : ℝ) : ℂ)) *
          ((rhoStar : ℂ) ^ 2 * (e₁ - 1) ^ 2 - 2 * (rhoStar : ℂ) * (1 - (rhoStar : ℂ)) * δ₁) +
        Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) * (θ : ℂ) *
          (2 * (rhoStar : ℂ) * (1 - (rhoStar : ℂ)) * (Complex.I * θ)) := by
    have he₁_eq : e₁ = 1 + Complex.I * θ + δ₁ := by dsimp [δ₁]; ring
    have he₂_eq : e₂ = 1 + Complex.I * ((Real.sqrt 2 * θ : ℝ) : ℂ) + δ₂ := by dsimp [δ₂]; ring
    have hd_eq : d = (1 - (rhoStar : ℂ)) - (rhoStar : ℂ) * (e₁ - 1) := by dsimp [d]; ring
    have halg : 4 * (rhoStar : ℂ) * e₁ - e₂ * d ^ 2 -
        (4 * (rhoStar : ℂ) * δ₁ - δ₂ * d ^ 2 -
          (1 + Complex.I * ((Real.sqrt 2 * θ : ℝ) : ℂ)) *
            ((rhoStar : ℂ) ^ 2 * (e₁ - 1) ^ 2 - 2 * (rhoStar : ℂ) * (1 - (rhoStar : ℂ)) * δ₁) +
          Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) * (θ : ℂ) *
            (2 * (rhoStar : ℂ) * (1 - (rhoStar : ℂ)) * (Complex.I * θ))) =
        (4 * (rhoStar : ℂ) - (1 - (rhoStar : ℂ)) ^ 2) +
          Complex.I * θ * (4 * (rhoStar : ℂ) + 2 * (rhoStar : ℂ) * (1 - (rhoStar : ℂ)) -
            ((Real.sqrt 2 : ℝ) : ℂ) * (1 - (rhoStar : ℂ)) ^ 2) := by
      rw [he₂_eq, hd_eq]; conv_lhs => arg 1; arg 1; rw [he₁_eq]
      push_cast; ring
    rw [hzero1, hzero2, mul_zero, add_zero] at halg
    exact sub_eq_zero.mp halg
  have hd_norm : ‖d‖ ≤ 2 := by
    calc ‖d‖ ≤ ‖(1 : ℂ)‖ + ‖(rhoStar : ℂ) * e₁‖ := norm_sub_le _ _
      _ = 1 + rhoStar := by
          dsimp only [e₁]
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg rhoStar_pos.le,
            mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ 2 := by linarith [rhoStar_lt_one]
  have h1m_lin : ‖1 + Complex.I * ((Real.sqrt 2 * θ : ℝ) : ℂ)‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith [hz2])
  have hr2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h4r : (1 / 6 : ℝ) ≤ rhoStar := by
    rw [rhoStar_def]; have : Real.sqrt 2 < 1.415 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have h1mr_norm : ‖(1 : ℂ) - (rhoStar : ℂ)‖ = 1 - rhoStar := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr rhoStar_lt_one.le)]
  have hnum_le : ‖4 * (rhoStar : ℂ) * e₁ - e₂ * d ^ 2‖ ≤ 20 * (4 * rhoStar) * θ ^ 2 := by
    rw [hnum_eq]
    set t1 := 4 * (rhoStar : ℂ) * δ₁
    set t2 := δ₂ * d ^ 2
    set t3 := (1 + Complex.I * ((Real.sqrt 2 * θ : ℝ) : ℂ)) *
        ((rhoStar : ℂ) ^ 2 * (e₁ - 1) ^ 2 - 2 * (rhoStar : ℂ) * (1 - (rhoStar : ℂ)) * δ₁)
    set t4 := Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) * (θ : ℂ) *
        (2 * (rhoStar : ℂ) * (1 - (rhoStar : ℂ)) * (Complex.I * θ))
    have hnorm1 : ‖t1‖ ≤ 4 * rhoStar * θ ^ 2 := by
      dsimp only [t1]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg rhoStar_pos.le]
      exact mul_le_mul_of_nonneg_left hδ₁ (by positivity)
    have hnorm2 : ‖t2‖ ≤ 8 * θ ^ 2 := by
      dsimp only [t2]; rw [norm_mul, norm_pow]
      exact (mul_le_mul hδ₂ (pow_le_pow_left₀ (norm_nonneg _) hd_norm 2) (by positivity)
        (by positivity)).trans (by nlinarith)
    have hnorm3 : ‖t3‖ ≤ 12 * rhoStar * θ ^ 2 := by
      dsimp only [t3]; rw [norm_mul]
      have hsub_le : ‖(rhoStar : ℂ) ^ 2 * (e₁ - 1) ^ 2 -
          2 * (rhoStar : ℂ) * (1 - (rhoStar : ℂ)) * δ₁‖ ≤ 6 * rhoStar * θ ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg rhoStar_pos.le, h1mr_norm]
        have hp : ‖e₁ - 1‖ ^ 2 ≤ 4 * θ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) he₁_sub 2).trans_eq (by rw [mul_pow, sq_abs]; ring)
        have hsq1 : rhoStar ^ 2 * ‖e₁ - 1‖ ^ 2 ≤ rhoStar * (4 * θ ^ 2) := calc
          rhoStar ^ 2 * ‖e₁ - 1‖ ^ 2 ≤ rhoStar ^ 2 * (4 * θ ^ 2) :=
              mul_le_mul_of_nonneg_left hp (sq_nonneg _)
          _ ≤ rhoStar * (4 * θ ^ 2) := mul_le_mul_of_nonneg_right
              (by nlinarith [rhoStar_pos, rhoStar_lt_one]) (by positivity)
        have h2term : 2 * rhoStar * (1 - rhoStar) * ‖δ₁‖ ≤ 2 * rhoStar * θ ^ 2 := by
          have h1mr : 1 - rhoStar ≤ 1 := by linarith [rhoStar_pos]
          calc 2 * rhoStar * (1 - rhoStar) * ‖δ₁‖
              ≤ 2 * rhoStar * 1 * θ ^ 2 := by
                gcongr
            _ = 2 * rhoStar * θ ^ 2 := by ring
        linarith
      exact (mul_le_mul h1m_lin hsub_le (norm_nonneg _) (by positivity)).trans (by linarith)
    have hnorm4 : ‖t4‖ ≤ 4 * rhoStar * θ ^ 2 := by
      dsimp only [t4]
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, h1mr_norm, Real.norm_of_nonneg rhoStar_pos.le,
        abs_of_pos (Real.sqrt_pos.mpr two_pos)]
      calc Real.sqrt 2 * |θ| * (2 * rhoStar * (1 - rhoStar) * |θ|)
          = (Real.sqrt 2 * (1 - rhoStar)) * (2 * rhoStar * |θ| ^ 2) := by ring
        _ ≤ (2 * 1) * (2 * rhoStar * θ ^ 2) := by
            rw [sq_abs]
            have h1mr : 1 - rhoStar ≤ 1 := by linarith [rhoStar_pos]
            gcongr; linarith [rhoStar_lt_one]
        _ = 4 * rhoStar * θ ^ 2 := by ring
    have htr1 : ‖t1 - t2‖ ≤ ‖t1‖ + ‖t2‖ := norm_sub_le _ _
    have htr2 : ‖t1 - t2 - t3‖ ≤ ‖t1 - t2‖ + ‖t3‖ := norm_sub_le _ _
    have htr3 : ‖t1 - t2 - t3 + t4‖ ≤ ‖t1 - t2 - t3‖ + ‖t4‖ := norm_add_le _ _
    calc ‖t1 - t2 - t3 + t4‖
        ≤ (4 * rhoStar * θ ^ 2 + 8 * θ ^ 2) + 12 * rhoStar * θ ^ 2 + 4 * rhoStar * θ ^ 2 := by
          linarith
      _ = (8 + 20 * rhoStar) * θ ^ 2 := by ring
      _ ≤ 68 * rhoStar * θ ^ 2 := by nlinarith [h4r, sq_nonneg θ]
      _ ≤ 20 * (4 * rhoStar) * θ ^ 2 := by nlinarith [rhoStar_pos, sq_nonneg θ]
  rw [chiOfRhoComplex_apply, div_sub' (pow_ne_zero 2 hr_ne), norm_div,
    show 4 * ((rhoStar : ℂ) * e₁) - d ^ 2 * e₂ = 4 * (rhoStar : ℂ) * e₁ - e₂ * d ^ 2 by ring]
  exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb).trans_eq
    (by field_simp [rhoStar_ne_zero])

private lemma norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, show a ^ k * a - b ^ k * b = (a ^ k - b ^ k) * a + b ^ k * (a - b)
      by ring]
    calc ‖(a ^ k - b ^ k) * a + b ^ k * (a - b)‖
        ≤ ‖a ^ k - b ^ k‖ * ‖a‖ + ‖b‖ ^ k * ‖a - b‖ := by
          simpa [norm_mul, norm_pow] using norm_add_le ((a ^ k - b ^ k) * a) (b ^ k * (a - b))
      _ ≤ (k * ‖a - b‖) * 1 + 1 ^ k * ‖a - b‖ := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

private lemma tendsto_const_div_nat_complex (c : ℂ) :
    Tendsto (fun N : ℕ ↦ c / (N : ℂ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun N : ℕ ↦ c * (((N : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (c * (0 : ℂ))) :=
    (tendsto_const_nhds (x := c)).mul ((Complex.continuous_ofReal.tendsto 0).comp hinv)
  rw [mul_zero] at h
  exact h.congr fun N ↦ by rw [Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]

private lemma tendsto_succ_div_nat_complex :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) / (N : ℂ)) atTop (𝓝 1) := by
  have hr := (tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_const_div_nat_complex 1)
  rw [add_zero] at hr
  exact hr.congr' ((Filter.eventually_gt_atTop 0).mono fun N hN ↦ by
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    push_cast; field_simp [hNc])

private lemma riemann_exp_sum_tendsto (α : ℝ) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        Complex.exp (Complex.I * (α : ℂ) * ((k : ℂ) / (N : ℂ))))
      atTop (𝓝 (if α = 0 then 1 else (Complex.exp (Complex.I * (α : ℂ)) - 1) /
        (Complex.I * (α : ℂ)))) := by
  by_cases hα : α = 0
  · simp only [hα, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
    exact tendsto_const_nhds.congr fun N ↦ by
      push_cast; exact (inv_mul_cancel₀ (Nat.cast_add_one_ne_zero N)).symm
  · simp only [hα, ↓reduceIte]
    have hIα : Complex.I * (α : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
    have hsum_eq : ∀ᶠ N : ℕ in atTop,
        ((N + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          Complex.exp (Complex.I * (α : ℂ) * ((k : ℂ) / (N : ℂ))) =
        (Complex.exp (Complex.I * (α : ℂ) * (((N + 1 : ℕ) : ℂ) / (N : ℂ))) - 1) /
          ((N + 1 : ℂ) * (Complex.exp (Complex.I * (α : ℂ) / (N : ℂ)) - 1)) := by
      filter_upwards [Filter.eventually_gt_atTop (Nat.ceil |α| + 1)] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN_gt : |α| < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil |α|)
        (by exact_mod_cast (by omega : Nat.ceil |α| < N))
      set q : ℂ := Complex.exp (Complex.I * (α : ℂ) / (N : ℂ))
      have hq_ne1 : q ≠ 1 := fun hq1 ↦ by
        rw [Complex.exp_eq_one_iff] at hq1; obtain ⟨m, hm⟩ := hq1
        have hm_eq : Complex.I * ((α / (N : ℝ) : ℝ) : ℂ) =
            Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          calc Complex.I * ((α / (N : ℝ) : ℝ) : ℂ)
              = Complex.I * (α : ℂ) / (N : ℂ) := by push_cast; ring
            _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
            _ = Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
        have him2 : α / (N : ℝ) = (m : ℝ) * (2 * Real.pi) :=
          Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hm_eq)
        have hlt : |α / (N : ℝ)| < 2 * Real.pi := by
          rw [abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]; nlinarith [Real.pi_gt_three]
        have hm0 : m = 0 := by
          rcases eq_or_ne m 0 with rfl | hm0
          · rfl
          · exfalso
            have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
            have h1 : |α / (N : ℝ)| = |(m : ℝ)| * (2 * Real.pi) := by
              rw [him2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos Real.pi_pos]
            nlinarith [Real.pi_gt_three]
        rw [hm0, Int.cast_zero, zero_mul, div_eq_zero_iff] at him2
        exact absurd (him2.resolve_right hN_pos.ne') hα
      have hpow (k : ℕ) : q ^ k = Complex.exp (Complex.I * (α : ℂ) * ((k : ℂ) / (N : ℂ))) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      simp_rw [← hpow]
      have hpow_succ : q ^ (N + 1) =
          Complex.exp (Complex.I * (α : ℂ) * (((N + 1 : ℕ) : ℂ) / (N : ℂ))) := hpow (N + 1)
      have hsum : ∑ k ∈ Finset.range (N + 1), q ^ k = (q ^ (N + 1) - 1) / (q - 1) :=
        eq_div_of_mul_eq (sub_ne_zero.mpr hq_ne1) (geom_sum_mul q (N + 1))
      have hN1c : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
      have hq1c : q - 1 ≠ 0 := sub_ne_zero.mpr hq_ne1
      rw [hsum]; dsimp only [q] at hq1c ⊢
      field_simp [hN1c, hq1c]
    have hnum : Tendsto (fun N : ℕ ↦
        Complex.exp (Complex.I * (α : ℂ) * (((N + 1 : ℕ) : ℂ) / (N : ℂ))) - 1)
        atTop (𝓝 (Complex.exp (Complex.I * (α : ℂ)) - 1)) := by
      have harg := (tendsto_const_nhds (x := Complex.I * (α : ℂ))).mul tendsto_succ_div_nat_complex
      rw [mul_one] at harg
      exact ((Complex.continuous_exp.tendsto _).comp harg).sub tendsto_const_nhds
    have hden : Tendsto (fun N : ℕ ↦
        (N + 1 : ℂ) * (Complex.exp (Complex.I * (α : ℂ) / (N : ℂ)) - 1))
        atTop (𝓝 (Complex.I * (α : ℂ))) := by
      have hsmall : Tendsto (fun N : ℕ ↦
          (N : ℂ) * (Complex.exp (Complex.I * (α : ℂ) / (N : ℂ)) - 1))
          atTop (𝓝 (Complex.I * (α : ℂ))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          ((tendsto_const_nhds (x := α ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
        filter_upwards [Filter.eventually_gt_atTop (Nat.ceil |α| + 1)] with N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hz : ‖Complex.I * (α : ℂ) / (N : ℂ)‖ ≤ 1 := by
          rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_natCast, div_le_one hN_pos]
          exact (Nat.le_ceil |α|).trans (by exact_mod_cast (by omega : Nat.ceil |α| ≤ N))
        have hb := Complex.exp_bound hz (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
        norm_num at hb
        have heq : (N : ℂ) * (Complex.exp (Complex.I * (α : ℂ) / (N : ℂ)) - 1) -
            Complex.I * (α : ℂ) = (N : ℂ) * (Complex.exp (Complex.I * (α : ℂ) / (N : ℂ)) -
              (1 + Complex.I * (α : ℂ) / (N : ℂ))) := by
          field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]; ring
        rw [heq, norm_mul, Complex.norm_natCast]
        calc (N : ℝ) * ‖Complex.exp (Complex.I * (α : ℂ) / (N : ℂ)) -
              (1 + Complex.I * (α : ℂ) / (N : ℂ))‖
            ≤ (N : ℝ) * ((|α| / (N : ℝ)) ^ 2 * (3 / 4)) := by gcongr
          _ ≤ α ^ 2 / (N : ℝ) := by
              rw [div_pow, sq_abs]; field_simp [hN_pos.ne']; nlinarith [sq_nonneg α]
      have hprod := tendsto_succ_div_nat_complex.mul hsmall
      rw [one_mul] at hprod
      refine hprod.congr' ((Filter.eventually_gt_atTop 0).mono fun N hN ↦ ?_)
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast; field_simp [hNc]
    exact (hnum.div hden hIα).congr' (hsum_eq.mono fun _ h ↦ h.symm)

/-- Riemann-sum limit along the self-dual torus fiber of the geometric sum in
$\chi(\rho_* e^{i 2\pi t_0 / N}) \chi(\rho_* e^{i 2\pi t_1 / N})$ to $\phi^{(\mathrm{GG})}$. -/
theorem chi_torus_sum_tendsto (t : R2) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        (chiOfRhoComplex (torusPt (t 0) N) * chiOfRhoComplex (torusPt (t 1) N)) ^ k)
      atTop (𝓝 (phiGG t)) := by
  set f := fun N : ℕ ↦ ((N + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
    Complex.exp (Complex.I * ((2 * Real.sqrt 2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ) *
      ((k : ℂ) / (N : ℂ)))
  have hdiff : Tendsto (fun N : ℕ ↦ (((N + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
      (chiOfRhoComplex (torusPt (t 0) N) * chiOfRhoComplex (torusPt (t 1) N)) ^ k) - f N)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C : ℝ := 20 * (2 * Real.pi * t 0) ^ 2 + 20 * (2 * Real.pi * t 1) ^ 2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 * (2 * Real.pi * max |t 0| |t 1|)) + 1)]
      with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hθ (i : Fin 2) : |2 * Real.pi * t i / (N : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
      have hm : |2 * Real.pi * t i| ≤ 2 * Real.pi * max |t 0| |t 1| := by
        rw [abs_mul, abs_of_pos (by positivity)]
        gcongr; fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
      have hc : 2 * (2 * Real.pi * max |t 0| |t 1|) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
          Nat.ceil (2 * (2 * Real.pi * max |t 0| |t 1|)) ≤ N))
      linarith
    set w₀ := chiOfRhoComplex (torusPt (t 0) N)
    set w₁ := chiOfRhoComplex (torusPt (t 1) N)
    set e₀ := Complex.exp (Complex.I * ((Real.sqrt 2 * (2 * Real.pi * t 0 / N) : ℝ) : ℂ))
    set e₁ := Complex.exp (Complex.I * ((Real.sqrt 2 * (2 * Real.pi * t 1 / N) : ℝ) : ℂ))
    have hprod_le : ‖w₀ * w₁ - e₀ * e₁‖ ≤ C / (N : ℝ) ^ 2 := by
      have hw₀ : ‖w₀ - e₀‖ ≤ 20 * (2 * Real.pi * t 0 / (N : ℝ)) ^ 2 := by
        simpa [w₀, torusPt_def, e₀] using norm_chiOfRhoComplex_torus_sub_exp_le (hθ 0)
      have hw₁ : ‖w₁ - e₁‖ ≤ 20 * (2 * Real.pi * t 1 / (N : ℝ)) ^ 2 := by
        simpa [w₁, torusPt_def, e₁] using norm_chiOfRhoComplex_torus_sub_exp_le (hθ 1)
      have h0_le : ‖w₀‖ ≤ 1 := by
        simpa [w₀, torusPt_def] using norm_chiOfRhoComplex_torus_le_one (2 * Real.pi * t 0 / N)
      have he₁_le : ‖e₁‖ ≤ 1 := by dsimp [e₁]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      calc ‖w₀ * w₁ - e₀ * e₁‖ = ‖w₀ * (w₁ - e₁) + (w₀ - e₀) * e₁‖ := by ring_nf
        _ ≤ ‖w₀‖ * ‖w₁ - e₁‖ + ‖w₀ - e₀‖ * ‖e₁‖ := by
            simpa [norm_mul] using norm_add_le (w₀ * (w₁ - e₁)) ((w₀ - e₀) * e₁)
        _ ≤ 1 * (20 * (2 * Real.pi * t 1 / N) ^ 2) + (20 * (2 * Real.pi * t 0 / N) ^ 2) * 1 := by
            gcongr
        _ = C / (N : ℝ) ^ 2 := by dsimp [C]; ring
    have hterm_e (k : ℕ) : (e₀ * e₁) ^ k =
        Complex.exp (Complex.I * ((2 * Real.sqrt 2 * Real.pi * (t 0 + t 1) : ℝ) : ℂ) *
          ((k : ℂ) / (N : ℂ))) := by
      dsimp [e₀, e₁]; rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he_norm : ‖e₀ * e₁‖ ≤ 1 := by
      rw [norm_mul]; dsimp [e₀, e₁]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw_norm : ‖w₀ * w₁‖ ≤ 1 := calc
      ‖w₀ * w₁‖ ≤ ‖w₀‖ * ‖w₁‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul
          (by simpa [w₀, torusPt_def] using
            norm_chiOfRhoComplex_torus_le_one (2 * Real.pi * t 0 / N))
          (by simpa [w₁, torusPt_def] using
            norm_chiOfRhoComplex_torus_le_one (2 * Real.pi * t 1 / N))
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
    have hsub_eq : (((N + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1), (w₀ * w₁) ^ k) - f N - 0 =
        ((N + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1), ((w₀ * w₁) ^ k - (e₀ * e₁) ^ k) := by
      dsimp [f]; simp_rw [← hterm_e, Finset.sum_sub_distrib]; ring
    rw [hsub_eq, norm_mul, norm_inv, show (N : ℂ) + 1 = ((N + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]
    have hsum_norm : ‖∑ k ∈ Finset.range (N + 1), ((w₀ * w₁) ^ k - (e₀ * e₁) ^ k)‖ ≤
        (N + 1 : ℝ) * (N : ℝ) * (C / (N : ℝ) ^ 2) := by
      calc ‖∑ k ∈ Finset.range (N + 1), ((w₀ * w₁) ^ k - (e₀ * e₁) ^ k)‖
          ≤ ∑ k ∈ Finset.range (N + 1), ‖(w₀ * w₁) ^ k - (e₀ * e₁) ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (C / (N : ℝ) ^ 2) := Finset.sum_le_sum fun k _ ↦
            (norm_pow_sub_pow_le hw_norm he_norm k).trans
              (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg k))
        _ = (∑ k ∈ Finset.range (N + 1), (k : ℝ)) * (C / (N : ℝ) ^ 2) := by rw [Finset.sum_mul]
        _ ≤ ((N + 1 : ℝ) * (N : ℝ)) * (C / (N : ℝ) ^ 2) := by
            gcongr
            calc ∑ k ∈ Finset.range (N + 1), (k : ℝ)
                ≤ ∑ _ ∈ Finset.range (N + 1), (N : ℝ) := Finset.sum_le_sum fun k hk ↦ by
                    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              _ = (N + 1 : ℝ) * N := by simp
    calc (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ Finset.range (N + 1), ((w₀ * w₁) ^ k - (e₀ * e₁) ^ k)‖
        ≤ (((N + 1 : ℕ) : ℝ))⁻¹ * ((N + 1 : ℝ) * (N : ℝ) * (C / (N : ℝ) ^ 2)) := by gcongr
      _ = C / (N : ℝ) := by
          push_cast; field_simp [hN_pos.ne', (by positivity : (N : ℝ) + 1 ≠ 0)]
  have hf : Tendsto f atTop (𝓝 (phiGG t)) := by
    have h := riemann_exp_sum_tendsto (2 * Real.sqrt 2 * Real.pi * (t 0 + t 1))
    refine h.trans_eq ?_
    by_cases ht : t 0 + t 1 = 0
    · simp [phiGG_def, ht]
    · have h2 : 2 * Real.sqrt 2 * Real.pi * (t 0 + t 1) ≠ 0 := by positivity
      simp [phiGG_def, ht, h2]
  simpa using hdiff.add hf

private lemma tendsto_torusPt (a : ℝ) : Tendsto (torusPt a) atTop (𝓝 (rhoStar : ℂ)) := by
  have hθ : Tendsto (fun N : ℕ ↦ 2 * Real.pi * a / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun N : ℕ ↦ Complex.exp (Complex.I * ((2 * Real.pi * a / (N : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun N : ℕ ↦ Complex.I * ((2 * Real.pi * a / (N : ℝ) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Complex.I)).mul
        ((Complex.continuous_ofReal.tendsto 0).comp hθ)
    have hexp0 := (Complex.continuous_exp.tendsto 0).comp harg
    rw [Complex.exp_zero] at hexp0
    exact hexp0.congr fun _ ↦ rfl
  have hmul : Tendsto (fun N : ℕ ↦ (rhoStar : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * a / (N : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 (rhoStar : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (rhoStar : ℂ))).mul hexp
  exact hmul.congr fun N ↦ (torusPt_def a N).symm

private lemma tendsto_chi_torus_coord (a : ℝ) :
    Tendsto (fun N : ℕ ↦ chiOfRhoComplex (torusPt a N)) atTop (𝓝 1) := by
  have h1m : (1 : ℂ) - (rhoStar : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr rhoStar_lt_one.ne'
  have hc : ContinuousAt chiOfRhoComplex (rhoStar : ℂ) := by
    rw [chiOfRhoComplex_def]
    exact (continuousAt_const.mul continuousAt_id).div
      ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 h1m)
  have h := hc.tendsto.comp (tendsto_torusPt a)
  rw [chiOfRhoComplex_rhoStar] at h
  exact h

private lemma tendsto_z_torus_coord (a : ℝ) :
    Tendsto (fun N : ℕ ↦ zOfRhoComplex (torusPt a N)) atTop (𝓝 (1 / 2 : ℂ)) := by
  have h1p : (1 : ℂ) + (rhoStar : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [rhoStar_pos] : 1 + rhoStar ≠ 0)
  have hc : ContinuousAt zOfRhoComplex (rhoStar : ℂ) := by
    rw [show zOfRhoComplex = fun r : ℂ ↦ 4 * r / (1 + r) ^ 2 from funext zOfRhoComplex_def]
    exact (continuousAt_const.mul continuousAt_id).div
      ((continuousAt_const.add continuousAt_id).pow 2) (pow_ne_zero 2 h1p)
  have hval : zOfRhoComplex (rhoStar : ℂ) = (1 / 2 : ℂ) := by
    have hz : 4 * rhoStar / (1 + rhoStar) ^ 2 = 1 / 2 := by
      have h1a : 1 + rhoStar ≠ 0 := by linarith [rhoStar_pos]
      have h1s : 1 - rhoStar ≠ 0 := sub_ne_zero.mpr rhoStar_lt_one.ne'
      have h2 : (1 - rhoStar) ^ 2 * 2 = (1 + rhoStar) ^ 2 := by
        have hsq := congrArg (fun x : ℝ ↦ x ^ 2) one_sub_div_one_add_rhoStar
        rw [div_pow, inv_pow, Real.sq_sqrt (by norm_num)] at hsq
        field_simp [h1a] at hsq; linarith
      have hchi1 := chiOfRho_rhoStar; rw [chiOfRho_apply] at hchi1
      field_simp [h1a, h1s] at hchi1 ⊢; linarith
    rw [zOfRhoComplex_def]; simpa using congrArg Complex.ofReal hz
  have h := hc.tendsto.comp (tendsto_torusPt a)
  rw [hval] at h
  exact h

/-- Convergence of the desingularized normalized finite-$N$ cross-ratio saddle sum on the self-dual
torus fiber to $\phi^{(\mathrm{GG})}(\boldsymbol{t})$ for every
$\boldsymbol{t} \in \mathbb{R}^2$. -/
theorem normalizedCrossRatioSaddle_tendsto (t : R2) :
    Tendsto (fun N : ℕ ↦
      let r₀ := (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 0 / N : ℝ) : ℂ))
      let r₁ := (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 1 / N : ℝ) : ℂ))
      ((1 + chiOfRhoComplex r₀) * (1 + chiOfRhoComplex r₁) / (4 * (N : ℂ))) *
        ∑ k ∈ Finset.range N, (chiOfRhoComplex r₀ * chiOfRhoComplex r₁) ^ k)
      atTop (𝓝 (phiGG t)) := by
  have hpre : Tendsto (fun N : ℕ ↦
      (1 + chiOfRhoComplex (torusPt (t 0) N)) * (1 + chiOfRhoComplex (torusPt (t 1) N)) / 4 *
        (((N + 1 : ℕ) : ℂ) / (N : ℂ))) atTop (𝓝 1) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_chi_torus_coord (t 0))).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_chi_torus_coord (t 1)))).div_const 4
    have hm := h1.mul tendsto_succ_div_nat_complex
    rw [show ((1 + (1 : ℂ)) * (1 + 1) / 4) * 1 = (1 : ℂ) by norm_num] at hm
    exact hm
  have htail : Tendsto (fun N : ℕ ↦
      ((1 + chiOfRhoComplex (torusPt (t 0) N)) * (1 + chiOfRhoComplex (torusPt (t 1) N)) /
        (4 * (N : ℂ))) *
        ((chiOfRhoComplex (torusPt (t 0) N) * chiOfRhoComplex (torusPt (t 1) N)) ^ N))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_pow]
    have h0 : ‖chiOfRhoComplex (torusPt (t 0) N)‖ ≤ 1 := by
      simpa [torusPt_def] using norm_chiOfRhoComplex_torus_le_one (2 * Real.pi * t 0 / N)
    have h1 : ‖chiOfRhoComplex (torusPt (t 1) N)‖ ≤ 1 := by
      simpa [torusPt_def] using norm_chiOfRhoComplex_torus_le_one (2 * Real.pi * t 1 / N)
    have hb0 : ‖1 + chiOfRhoComplex (torusPt (t 0) N)‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hb1 : ‖1 + chiOfRhoComplex (torusPt (t 1) N)‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hw : ‖chiOfRhoComplex (torusPt (t 0) N) * chiOfRhoComplex (torusPt (t 1) N)‖ ≤ 1 := calc
      _ ≤ ‖chiOfRhoComplex (torusPt (t 0) N)‖ * ‖chiOfRhoComplex (torusPt (t 1) N)‖ :=
          norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul h0 h1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
    calc _ ≤ (2 * 2 / (4 * (N : ℝ))) * 1 ^ N := by gcongr
      _ = 1 / (N : ℝ) := by
          rcases eq_or_ne N 0 with rfl | hN
          · simp
          · rw [one_pow, mul_one]; field_simp [Nat.cast_ne_zero.mpr hN]; norm_num
  have hcomb := (hpre.mul (chi_torus_sum_tendsto t)).sub htail
  rw [one_mul, sub_zero] at hcomb
  refine hcomb.congr' ((Filter.eventually_gt_atTop 0).mono fun N hN ↦ ?_)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp only; rw [torusPt_def, torusPt_def, Finset.sum_range_succ]; push_cast
  field_simp [hNc]; ring

/-! ### 3. Planar EFT saddle convergence on the R-symmetry self-dual line -/

/-- Planar EFT leading saddle cancellation and $N \to \infty$ convergence on the Euclidean
R-symmetry self-dual line ($y \ne 0$, $\boldsymbol{t} \ne \boldsymbol{0}$) to
$\phi^{(\mathrm{GG})}(\boldsymbol{t})$, independent of $y$. -/
theorem planarSaddleFC_ratio_tendsto {y : ℝ} (hy : y ≠ 0) {t : R2} (ht : t ≠ 0) :
    Tendsto (fun N : ℕ ↦
      let r₀ := (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 0 / N : ℝ) : ℂ))
      let r₁ := (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 1 / N : ℝ) : ℂ))
      let u := uOfRhoComplex r₀ r₁
      let v := vOfRhoComplex r₀ r₁
      let σ : ℂ := ((sigmaOfY y : ℝ) : ℂ)
      ((1 - σ / 4) / (N : ℂ)) * (planarSaddleFC (σ * u) (σ * v) +
        planarSaddleFC (σ * v) (σ * u) * (u / v) ^ N)) atTop (𝓝 (phiGG t)) := by
  have hσ_lt4 : sigmaOfY y < 4 := sigmaOfY_lt_four hy
  have hσ_pos : 0 < sigmaOfY y := sigmaOfY_pos y
  have hσ0 : ((sigmaOfY y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have h1mσ : (1 : ℂ) - ((sigmaOfY y : ℝ) : ℂ) / 4 ≠ 0 := by
    exact_mod_cast (by linarith : 1 - sigmaOfY y / 4 ≠ 0)
  have hu_tend : Tendsto (fun N : ℕ ↦ uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N))
      atTop (𝓝 (1 / 4 : ℂ)) := by
    have hm := (tendsto_z_torus_coord (t 0)).mul (tendsto_z_torus_coord (t 1))
    rw [show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num] at hm; exact hm
  have hv_tend : Tendsto (fun N : ℕ ↦ vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N))
      atTop (𝓝 (1 / 4 : ℂ)) := by
    have hm := ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_z_torus_coord (t 0))).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_z_torus_coord (t 1)))
    rw [show (1 - (1 / 2 : ℂ)) * (1 - 1 / 2) = 1 / 4 by norm_num] at hm; exact hm
  have h1mσu_tend : Tendsto (fun N : ℕ ↦
      1 - ((sigmaOfY y : ℝ) : ℂ) * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N))
      atTop (𝓝 (1 - ((sigmaOfY y : ℝ) : ℂ) / 4)) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := ((sigmaOfY y : ℝ) : ℂ))).mul hu_tend)
    rwa [show (1 : ℂ) - ((sigmaOfY y : ℝ) : ℂ) * (1 / 4) =
      1 - ((sigmaOfY y : ℝ) : ℂ) / 4 by ring] at h
  have h1mσv_tend : Tendsto (fun N : ℕ ↦
      1 - ((sigmaOfY y : ℝ) : ℂ) * vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N))
      atTop (𝓝 (1 - ((sigmaOfY y : ℝ) : ℂ) / 4)) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := ((sigmaOfY y : ℝ) : ℂ))).mul hv_tend)
    rwa [show (1 : ℂ) - ((sigmaOfY y : ℝ) : ℂ) * (1 / 4) =
      1 - ((sigmaOfY y : ℝ) : ℂ) / 4 by ring] at h
  have h4u_tend : Tendsto (fun N : ℕ ↦
      (1 - ((sigmaOfY y : ℝ) : ℂ) / 4) /
        (1 - ((sigmaOfY y : ℝ) : ℂ) * vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)) *
        (4 * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)))
      atTop (𝓝 1) := by
    have hq := ((tendsto_const_nhds (x := 1 - ((sigmaOfY y : ℝ) : ℂ) / 4)).div h1mσv_tend h1mσ).mul
      ((tendsto_const_nhds (x := (4 : ℂ))).mul hu_tend)
    rw [div_self h1mσ, one_mul, show (4 : ℂ) * (1 / 4) = 1 by norm_num] at hq
    exact hq
  have hrem_tend : Tendsto (fun N : ℕ ↦
      ((1 - ((sigmaOfY y : ℝ) : ℂ) / 4) / (N : ℂ)) *
        ((1 - ((sigmaOfY y : ℝ) : ℂ) *
          (uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N) +
           vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N))) /
          ((1 - ((sigmaOfY y : ℝ) : ℂ) * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)) *
           (1 - ((sigmaOfY y : ℝ) : ℂ) * vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)))))
      atTop (𝓝 0) := by
    have hinvN := tendsto_const_div_nat_complex ((1 : ℂ) - ((sigmaOfY y : ℝ) : ℂ) / 4)
    have hfac := ((tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := ((sigmaOfY y : ℝ) : ℂ))).mul (hu_tend.add hv_tend))).div
      (h1mσu_tend.mul h1mσv_tend) (mul_ne_zero h1mσ h1mσ)
    have hm := hinvN.mul hfac
    rwa [zero_mul] at hm
  have hev_ne : ∀ᶠ N : ℕ in atTop,
      1 + torusPt (t 0) N ≠ 0 ∧ 1 - torusPt (t 0) N ≠ 0 ∧
      1 + torusPt (t 1) N ≠ 0 ∧ 1 - torusPt (t 1) N ≠ 0 ∧
      chiOfRhoComplex (torusPt (t 0) N) * chiOfRhoComplex (torusPt (t 1) N) ≠ 1 ∧
      ((sigmaOfY y : ℝ) : ℂ) * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N) ≠ 1 ∧
      ((sigmaOfY y : ℝ) : ℂ) * vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N) ≠ 1 := by
    have hi : ∃ i : Fin 2, t i ≠ 0 := by
      by_contra h; push Not at h; apply ht; ext i; fin_cases i <;> exact h _
    rcases hi with ⟨i₀, hi₀⟩
    have hchi_lt : ∀ᶠ N : ℕ in atTop,
        ‖chiOfRhoComplex (torusPt (t 0) N) * chiOfRhoComplex (torusPt (t 1) N)‖ < 1 := by
      filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 * Real.pi * |t i₀|) + 1)] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hθ0 : 2 * Real.pi * t i₀ / (N : ℝ) ≠ 0 :=
        div_ne_zero (mul_ne_zero (by positivity) hi₀) hN_pos.ne'
      have hθ1 : |2 * Real.pi * t i₀ / (N : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hN_pos, div_le_one hN_pos, abs_mul, abs_of_pos (by positivity)]
        exact (Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : Nat.ceil (2 * Real.pi * |t i₀|) ≤ N))
      have hlt := norm_chiOfRhoComplex_torus_lt_one hθ0 hθ1
      rw [norm_mul]; fin_cases i₀
      · exact (mul_le_mul_of_nonneg_left
          (by simpa [torusPt_def] using norm_chiOfRhoComplex_torus_le_one (2 * Real.pi * t 1 / N))
          (norm_nonneg _)).trans_lt (by simpa [torusPt_def] using hlt)
      · exact (mul_le_mul_of_nonneg_right
          (by simpa [torusPt_def] using norm_chiOfRhoComplex_torus_le_one (2 * Real.pi * t 0 / N))
          (norm_nonneg _)).trans_lt (by simpa [torusPt_def] using hlt)
    filter_upwards [hchi_lt, h1mσu_tend.eventually_ne h1mσ, h1mσv_tend.eventually_ne h1mσ]
      with N hchi_n hu_n hv_n
    have hr_norm (k : Fin 2) : ‖torusPt (t k) N‖ < 1 := by
      rw [torusPt_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg rhoStar_pos.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact rhoStar_lt_one
    have h1p (k : Fin 2) : 1 + torusPt (t k) N ≠ 0 := fun h0 ↦ by
      have := hr_norm k
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at this; linarith
    have h1m (k : Fin 2) : 1 - torusPt (t k) N ≠ 0 := fun h0 ↦ by
      have := hr_norm k; rw [← sub_eq_zero.mp h0, norm_one] at this; linarith
    refine ⟨h1p 0, h1m 0, h1p 1, h1m 1, ?_, fun h ↦ hu_n (by rw [h, sub_self]),
      fun h ↦ hv_n (by rw [h, sub_self])⟩
    intro h1; rw [h1, norm_one] at hchi_n; linarith
  have hmain := (h4u_tend.mul (normalizedCrossRatioSaddle_tendsto t)).add hrem_tend
  rw [one_mul, add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [hev_ne, Filter.eventually_gt_atTop 0]
    with N ⟨h1p0, h1m0, h1p1, h1m1, hchi1, hσu, hσv⟩ hN
  dsimp only
  simp only [torusPt_def] at h1p0 h1m0 h1p1 h1m1 hchi1 hσu hσv ⊢
  set r₀ := (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 0 / N : ℝ) : ℂ))
  set r₁ := (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 1 / N : ℝ) : ℂ))
  set u := uOfRhoComplex r₀ r₁
  set v := vOfRhoComplex r₀ r₁
  set σ : ℂ := ((sigmaOfY y : ℝ) : ℂ)
  have huv : u ≠ v := fun huv ↦ hchi1 <| by
    have hdiv := uOfRhoComplex_div_vOfRhoComplex h1p0 h1m0 h1p1 h1m1
    change u / v = _ at hdiv
    rw [huv, div_self] at hdiv
    · exact hdiv.symm
    · dsimp only [v]; rw [vOfRhoComplex, zOfRhoComplex, zOfRhoComplex]
      have h_ne (r : ℂ) (hp : 1 + r ≠ 0) (hm : 1 - r ≠ 0) : 1 - 4 * r / (1 + r) ^ 2 ≠ 0 := by
        rw [show 1 - 4 * r / (1 + r) ^ 2 = (1 - r) ^ 2 / (1 + r) ^ 2 by
          field_simp [pow_ne_zero 2 hp]; ring]
        exact div_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hp)
      exact mul_ne_zero (h_ne r₀ h1p0 h1m0) (h_ne r₁ h1p1 h1m1)
  rw [planarSaddleFC_sum_eq N huv hσu hσv hσ0,
    ← normalizedCrossRatioSaddle_eq_sum h1p0 h1m0 h1p1 h1m1 hchi1, normalizedCrossRatioSaddle]
  have h1 : 1 - σ * u ≠ 0 := sub_ne_zero.mpr hσu.symm
  have h2 : 1 - σ * v ≠ 0 := sub_ne_zero.mpr hσv.symm
  have h3 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h4 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp only [u, v, σ] at h1 h2 h3 ⊢
  field_simp [h1, h2, h3, h4]; ring

/-- Exponential suppression of the middle planar EFT saddle
$f(1/(\sigma u), v/u) (\sigma u)^N \to 0$ along the self-dual torus fiber for $y \ne 0$. -/
theorem middleSaddle_tendsto_zero {y : ℝ} (hy : y ≠ 0) (t : R2) :
    Tendsto (fun N : ℕ ↦
      let r₀ := (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 0 / N : ℝ) : ℂ))
      let r₁ := (rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 1 / N : ℝ) : ℂ))
      let u := uOfRhoComplex r₀ r₁
      let v := vOfRhoComplex r₀ r₁
      let σ : ℂ := ((sigmaOfY y : ℝ) : ℂ)
      planarSaddleFC (1 / (σ * u)) (v / u) * (σ * u) ^ N) atTop (𝓝 0) := by
  have hσ_pos : 0 < sigmaOfY y := sigmaOfY_pos y
  have hσ_lt4 : sigmaOfY y < 4 := sigmaOfY_lt_four hy
  have hu_tend : Tendsto (fun N : ℕ ↦ uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N))
      atTop (𝓝 (1 / 4 : ℂ)) := by
    have hm := (tendsto_z_torus_coord (t 0)).mul (tendsto_z_torus_coord (t 1))
    rw [show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num] at hm; exact hm
  have hv_tend : Tendsto (fun N : ℕ ↦ vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N))
      atTop (𝓝 (1 / 4 : ℂ)) := by
    have hm := ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_z_torus_coord (t 0))).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_z_torus_coord (t 1)))
    rw [show (1 - (1 / 2 : ℂ)) * (1 - 1 / 2) = 1 / 4 by norm_num] at hm; exact hm
  set σ : ℂ := ((sigmaOfY y : ℝ) : ℂ)
  have hσu_tend : Tendsto (fun N : ℕ ↦ σ * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N))
      atTop (𝓝 (σ / 4)) := by
    have h := (tendsto_const_nhds (x := σ)).mul hu_tend
    rwa [show σ * (1 / 4 : ℂ) = σ / 4 by ring] at h
  have hpow : Tendsto (fun N : ℕ ↦ (σ * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)) ^ N)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set q : ℝ := (sigmaOfY y / 4 + 1) / 2
    have hq_lt : q < 1 := by dsimp [q]; linarith
    have hq_nn : 0 ≤ q := by dsimp [q]; positivity
    have hlt_q : ‖σ / 4‖ < q := by
      have hnorm : ‖σ / 4‖ = sigmaOfY y / 4 := by
        rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
      rw [hnorm]; dsimp [q]; linarith
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt)
    filter_upwards [(continuous_norm.tendsto _ |>.comp hσu_tend).eventually
      (gt_mem_nhds hlt_q)] with N hN
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hN.le N
  have hpre : Tendsto (fun N : ℕ ↦
      planarSaddleFC (1 / (σ * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)))
        (vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N) /
         uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)))
      atTop (𝓝 (1 / ((1 - 4 / σ) * (1 - 4 / σ)))) := by
    have h1m : (1 : ℂ) - 4 / σ ≠ 0 := by
      have hne : σ ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
      intro h
      have h0 : σ - 4 = 0 := calc
        σ - 4 = σ * (1 - 4 / σ) := by field_simp [hne]
        _ = 0 := by rw [h, mul_zero]
      dsimp [σ] at h0
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.ofReal_eq_zero] at h0
      linarith
    have hv_u : Tendsto (fun N ↦ vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N) /
        uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)) atTop (𝓝 1) := by
      have hlim : (1 / 4 : ℂ) / (1 / 4) = 1 := by norm_num
      have hd := hv_tend.div hu_tend (by norm_num)
      rw [hlim] at hd
      exact hd.congr fun N ↦ Pi.div_apply _ _ N
    have hinv_σu : Tendsto (fun N ↦ 1 / (σ * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)))
        atTop (𝓝 (4 / σ)) := by
      have hσ_ne : σ / 4 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hσ_pos.ne') (by norm_num)
      have hlim : (1 : ℂ) / (σ / 4) = 4 / σ := by field_simp
      have hd := (tendsto_const_nhds (x := (1 : ℂ))).div hσu_tend hσ_ne
      rw [hlim] at hd
      exact hd.congr fun N ↦ Pi.div_apply _ _ N
    have hsub1 := (tendsto_const_nhds (x := (1 : ℂ))).sub hinv_σu
    have hsub2 := hv_u.sub hinv_σu
    have hdiv_raw := hv_u.div (hsub1.mul hsub2) (mul_ne_zero h1m h1m)
    have hdiv : Tendsto (fun N : ℕ ↦
        (vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N) /
          uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)) /
          ((1 - 1 / (σ * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N))) *
           ((vOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N) /
              uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)) -
            1 / (σ * uOfRhoComplex (torusPt (t 0) N) (torusPt (t 1) N)))))
        atTop (𝓝 (1 / ((1 - 4 / σ) * (1 - 4 / σ)))) :=
      hdiv_raw.congr fun N ↦ by simp only [Pi.div_apply]
    exact hdiv.congr fun N ↦ by rw [planarSaddleFC_def]
  have hres := hpre.mul hpow
  rw [mul_zero] at hres
  exact hres.congr fun N ↦ by dsimp only; simp only [torusPt_def]

end Papers.arxiv_2603_28853
