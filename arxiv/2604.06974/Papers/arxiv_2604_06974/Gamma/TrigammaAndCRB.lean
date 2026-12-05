module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_06974.Gamma.ModelAndFIM
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Trigamma Laplace Bounds, Non-Vanishing Cross-FIM Coupling, and Result 2 (Gamma CRB)

Formalization of the Section IV-C trigamma Laplace bounds, Abramowitz–Stegun 6.4.12 asymptotic
expansion, non-vanishing cross-Fisher information entry, Result 2, and Eq. (9) (`\label{eq:rel
CRB Gamma Gaussian}`,
`paper4.tex`, lines 393–420) of Delmas and Abeida, *"The Gaussian data assumption does not always
lead to the largest CRB"* (`arXiv:2604.06974v2`).

## Main declarations

- `polygamma_one_eq_integral`, `trigamma_kernel_lt_quadratic`, `trigamma_kernel_gt_cubic`,
  `trigamma_kernel_gt_linear`, `polygamma_one_gt_inv_add`, `one_lt_mul_polygamma_one`,
  `polygamma_one_lt_asymptotic`, `polygamma_one_gt_asymptotic_sub`,
  `abs_polygamma_one_sub_asymptotic_le`, `isLittleO_polygamma_one_sub_asymptotic`: Gauss–Laplace
  integral bounds and Abramowitz–Stegun 6.4.12 asymptotic expansion of $\psi'(u)$.
- `gammaFIMMeanVar_zero_one_neg`, `gammaFIMMeanVar_zero_one_ne_zero`: strict negativity (and
  non-vanishing) of the off-diagonal cross-information block $\mathbf{I}_{m,\sigma^2}$ for the
  asymmetric Gamma distribution.
- `gammaFIMMeanVar_det`, `gammaFIMMeanVar_det_pos`, `gammaFIMMeanVar_zero_zero_pos`,
  `gammaFIMMeanVar_posDef`: determinant and positive definiteness of $\mathbf{I}(m, \sigma^2)$.
- `gammaCRBMean`, `gammaCRBVar`, `gaussianUnivariateCRBMean`, `gaussianUnivariateCRBVar`,
  `gammaVarianceCRBRatio`: Cramér–Rao bounds and dimensionless variance CRB ratio $R(u)$.
- `gammaCRBMean_eq`, `gammaCRBMean_eq_gaussianUnivariateCRBMean`, `gammaCRBVar_eq`,
  `gammaCRBVar_div_gaussianUnivariateCRBVar`, `gammaVarianceCRBRatio_bounds`,
  `one_lt_gammaVarianceCRBRatio`, `gaussianUnivariateCRBVar_lt_gammaCRBVar`,
  `abs_gammaVarianceCRBRatio_sub_le`, `isLittleO_gammaVarianceCRBRatio_sub`,
  `isLittleO_gammaCRBVar_sub_asymptotic`, `isLittleO_gammaCRBVar_sub_asymptotic_mul`,
  `tendsto_gammaVarianceCRBRatio_atTop`, `result2_gamma_counterexample`,
  `gammaCRB_unit_exponential_witness`: Result 2, Eq. (9) asymptotics, and unit exponential witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_06974

open Filter MeasureTheory Matrix Set
open scoped Matrix Topology

/-! ### 1. Trigamma Laplace Bounds and Abramowitz–Stegun Asymptotic Expansion -/

/-- **Gauss–Laplace integral representation of the trigamma function** $\psi'(u) =
\mathrm{polygamma}\ 1\ u$: for $u > 0$,
$\psi'(u) = \int_0^\infty t \, e^{-u t} / (1 - e^{-t})\,dt$. -/
theorem polygamma_one_eq_integral {u : ℝ} (hu : 0 < u) :
    Real.polygamma 1 u = ∫ t in Ioi (0 : ℝ), t * Real.exp (-u * t) / (1 - Real.exp (-t)) := by
  simpa using Real.neg_one_pow_mul_polygamma_eq_integral (le_refl 1) hu

private theorem pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hpos : ∀ t > 0, 0 < f' t) {t : ℝ} (ht : 0 < t) :
    0 < f t := by
  have hmono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd x).deriv]; exact hpos x hx
  simpa [hf0] using hmono (by simp : (0 : ℝ) ∈ Ici 0) (mem_Ici.mpr ht.le) ht

private theorem hasDerivAt_poly3 (a b c d s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a + b * x + c * x ^ 2 + d * x ^ 3)
      (b + 2 * c * s + 3 * d * s ^ 2) s :=
  (((((hasDerivAt_id s).const_mul b).const_add a).add ((hasDerivAt_pow 2 s).const_mul c)).add
    ((hasDerivAt_pow 3 s).const_mul d)).congr_deriv (by ring)

private theorem hasDerivAt_poly3_mul_exp (b₀ b₁ b₂ b₃ s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (b₀ + b₁ * x + b₂ * x ^ 2 + b₃ * x ^ 3) * Real.exp x)
      ((b₀ + b₁ + (b₁ + 2 * b₂) * s + (b₂ + 3 * b₃) * s ^ 2 + b₃ * s ^ 3) * Real.exp s) s :=
  ((hasDerivAt_poly3 b₀ b₁ b₂ b₃ s).mul (Real.hasDerivAt_exp s)).congr_deriv (by ring)

private theorem div_one_sub_exp_lt_of_pos {t p : ℝ} (ht : 0 < t)
    (h : 0 < (p - t) * Real.exp t - p) : t / (1 - Real.exp (-t)) < p := by
  rw [div_lt_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)))]
  have hmul : 0 < ((p - t) * Real.exp t - p) * Real.exp (-t) := mul_pos h (Real.exp_pos (-t))
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hid : p * (1 - Real.exp (-t)) - t = ((p - t) * Real.exp t - p) * Real.exp (-t) := by
    linear_combination -(p - t) * hexp
  linarith

private theorem lt_div_one_sub_exp_of_pos {t p : ℝ} (ht : 0 < t)
    (h : 0 < p - (p - t) * Real.exp t) : p < t / (1 - Real.exp (-t)) := by
  rw [lt_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)))]
  have hmul : 0 < (p - (p - t) * Real.exp t) * Real.exp (-t) := mul_pos h (Real.exp_pos (-t))
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hid : t - p * (1 - Real.exp (-t)) = (p - (p - t) * Real.exp t) * Real.exp (-t) := by
    linear_combination (p - t) * hexp
  linarith

/-- **Pointwise upper bound on the trigamma Laplace kernel**: for all $t > 0$,
$t / (1 - e^{-t}) < 1 + t / 2 + t^2 / 12$. -/
theorem trigamma_kernel_lt_quadratic {t : ℝ} (ht : 0 < t) :
    t / (1 - Real.exp (-t)) < 1 + t / 2 + t ^ 2 / 12 := by
  let f₀ : ℝ → ℝ := fun s ↦ (1 + (-1 / 2) * s + (1 / 12) * s ^ 2 + 0 * s ^ 3) * Real.exp s -
    (1 + (1 / 2) * s + (1 / 12) * s ^ 2 + 0 * s ^ 3)
  let f₁ : ℝ → ℝ := fun s ↦ (1 / 2 + (-1 / 3) * s + (1 / 12) * s ^ 2 + 0 * s ^ 3) * Real.exp s -
    (1 / 2 + (1 / 6) * s + 0 * s ^ 2 + 0 * s ^ 3)
  let f₂ : ℝ → ℝ := fun s ↦ (1 / 6 + (-1 / 6) * s + (1 / 12) * s ^ 2 + 0 * s ^ 3) * Real.exp s -
    (1 / 6 + 0 * s + 0 * s ^ 2 + 0 * s ^ 3)
  have hf₂_pos (s : ℝ) (hs : 0 < s) : 0 < f₂ s :=
    pos_of_hasDerivAt_pos (by simp)
      (fun u ↦ ((hasDerivAt_poly3_mul_exp _ _ _ _ u).sub (hasDerivAt_poly3 _ _ _ _ u)).congr_deriv
        (g' := u ^ 2 / 12 * Real.exp u) (by ring))
      (fun u hu ↦ by positivity) hs
  have hf₁_pos (s : ℝ) (hs : 0 < s) : 0 < f₁ s :=
    pos_of_hasDerivAt_pos (by simp)
      (fun u ↦ ((hasDerivAt_poly3_mul_exp _ _ _ _ u).sub (hasDerivAt_poly3 _ _ _ _ u)).congr_deriv
        (g' := f₂ u) (by dsimp [f₂]; ring))
      hf₂_pos hs
  have hf₀_pos : 0 < f₀ t :=
    pos_of_hasDerivAt_pos (by simp)
      (fun u ↦ ((hasDerivAt_poly3_mul_exp _ _ _ _ u).sub (hasDerivAt_poly3 _ _ _ _ u)).congr_deriv
        (g' := f₁ u) (by dsimp [f₁]; ring))
      hf₁_pos ht
  exact div_one_sub_exp_lt_of_pos ht (by convert hf₀_pos using 1; dsimp [f₀]; ring)

/-- **Pointwise cubic lower bound on the trigamma Laplace kernel**: for all $t > 0$,
$1 + t / 2 + t^2 / 12 - t^3 / 24 < t / (1 - e^{-t})$. -/
theorem trigamma_kernel_gt_cubic {t : ℝ} (ht : 0 < t) :
    1 + t / 2 + t ^ 2 / 12 - t ^ 3 / 24 < t / (1 - Real.exp (-t)) := by
  let g₀ : ℝ → ℝ := fun s ↦ (1 + (1 / 2) * s + (1 / 12) * s ^ 2 + (-1 / 24) * s ^ 3) -
    (1 + (-1 / 2) * s + (1 / 12) * s ^ 2 + (-1 / 24) * s ^ 3) * Real.exp s
  let g₁ : ℝ → ℝ := fun s ↦ (1 / 2 + (1 / 6) * s + (-1 / 8) * s ^ 2 + 0 * s ^ 3) -
    (1 / 2 + (-1 / 3) * s + (-1 / 24) * s ^ 2 + (-1 / 24) * s ^ 3) * Real.exp s
  let g₂ : ℝ → ℝ := fun s ↦ (1 / 6 + (-1 / 4) * s + 0 * s ^ 2 + 0 * s ^ 3) -
    (1 / 6 + (-5 / 12) * s + (-1 / 6) * s ^ 2 + (-1 / 24) * s ^ 3) * Real.exp s
  let g₃ : ℝ → ℝ := fun s ↦
    -1 / 4 + (1 / 4 + 3 * s / 4 + 7 * s ^ 2 / 24 + s ^ 3 / 24) * Real.exp s
  have hg₃_pos (s : ℝ) (hs : 0 < s) : 0 < g₃ s := by
    dsimp [g₃]
    have hexp : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
    have hpoly : 0 < 3 * s / 4 + 7 * s ^ 2 / 24 + s ^ 3 / 24 := by positivity
    nlinarith
  have hg₂_pos (s : ℝ) (hs : 0 < s) : 0 < g₂ s :=
    pos_of_hasDerivAt_pos (by simp)
      (fun u ↦ ((hasDerivAt_poly3 _ _ _ _ u).sub (hasDerivAt_poly3_mul_exp _ _ _ _ u)).congr_deriv
        (g' := g₃ u) (by dsimp [g₃]; ring))
      hg₃_pos hs
  have hg₁_pos (s : ℝ) (hs : 0 < s) : 0 < g₁ s :=
    pos_of_hasDerivAt_pos (by simp)
      (fun u ↦ ((hasDerivAt_poly3 _ _ _ _ u).sub (hasDerivAt_poly3_mul_exp _ _ _ _ u)).congr_deriv
        (g' := g₂ u) (by dsimp [g₂]; ring))
      hg₂_pos hs
  have hg₀_pos : 0 < g₀ t :=
    pos_of_hasDerivAt_pos (by simp)
      (fun u ↦ ((hasDerivAt_poly3 _ _ _ _ u).sub (hasDerivAt_poly3_mul_exp _ _ _ _ u)).congr_deriv
        (g' := g₁ u) (by dsimp [g₁]; ring))
      hg₁_pos ht
  exact lt_div_one_sub_exp_of_pos ht (by convert hg₀_pos using 1; dsimp [g₀]; ring)

/-- **Pointwise linear lower bound on the trigamma Laplace kernel**: for all $t > 0$,
$1 + t / 2 < t / (1 - e^{-t})$. -/
theorem trigamma_kernel_gt_linear {t : ℝ} (ht : 0 < t) :
    1 + t / 2 < t / (1 - Real.exp (-t)) := by
  let h₀ : ℝ → ℝ := fun s ↦ (1 + (1 / 2) * s + 0 * s ^ 2 + 0 * s ^ 3) -
    (1 + (-1 / 2) * s + 0 * s ^ 2 + 0 * s ^ 3) * Real.exp s
  let h₁ : ℝ → ℝ := fun s ↦ (1 / 2 + 0 * s + 0 * s ^ 2 + 0 * s ^ 3) -
    (1 / 2 + (-1 / 2) * s + 0 * s ^ 2 + 0 * s ^ 3) * Real.exp s
  have hh₁_pos (s : ℝ) (hs : 0 < s) : 0 < h₁ s :=
    pos_of_hasDerivAt_pos (by simp)
      (fun u ↦ ((hasDerivAt_poly3 _ _ _ _ u).sub (hasDerivAt_poly3_mul_exp _ _ _ _ u)).congr_deriv
        (g' := u / 2 * Real.exp u) (by ring))
      (fun u hu ↦ by positivity) hs
  have hh₀_pos : 0 < h₀ t :=
    pos_of_hasDerivAt_pos (by simp)
      (fun u ↦ ((hasDerivAt_poly3 _ _ _ _ u).sub (hasDerivAt_poly3_mul_exp _ _ _ _ u)).congr_deriv
        (g' := h₁ u) (by dsimp [h₁]; ring))
      hh₁_pos ht
  exact lt_div_one_sub_exp_of_pos ht (by convert hh₀_pos using 1; dsimp [h₀]; ring)

private theorem integrableOn_cmul_pow_exp (k : ℕ) {u : ℝ} (hu : 0 < u) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ c * (t ^ k * Real.exp (-u * t))) (Ioi 0) :=
  ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hu).congr_fun
    (fun t _ ↦ by rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul])
    measurableSet_Ioi).const_mul c

private theorem integral_pow_mul_exp_neg_mul_Ioi (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-u * t) = (k.factorial : ℝ) / u ^ (k + 1) := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hu
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, one_div, Real.inv_rpow hu.le,
    show u ^ ((k : ℝ) + 1) = u ^ (k + 1) by exact_mod_cast Real.rpow_natCast u (k + 1)] at he
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-u * t) =
      ∫ t in Ioi (0 : ℝ), t ^ (k : ℝ) * Real.exp (-(u * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_natCast, neg_mul]
  rw [hcongr, he, div_eq_inv_mul]

private theorem integrableOn_poly3_exp {u : ℝ} (hu : 0 < u) (c₀ c₁ c₂ c₃ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) * Real.exp (-u * t))
      (Ioi 0) := by
  have hsum : IntegrableOn (fun t : ℝ ↦
      ((c₀ * (t ^ 0 * Real.exp (-u * t)) + c₁ * (t ^ 1 * Real.exp (-u * t))) +
        c₂ * (t ^ 2 * Real.exp (-u * t))) + c₃ * (t ^ 3 * Real.exp (-u * t))) (Ioi 0) :=
    (((integrableOn_cmul_pow_exp 0 hu c₀).add (integrableOn_cmul_pow_exp 1 hu c₁)).add
      (integrableOn_cmul_pow_exp 2 hu c₂)).add (integrableOn_cmul_pow_exp 3 hu c₃)
  exact hsum.congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi

private theorem integral_poly3_exp {u : ℝ} (hu : 0 < u) (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ t in Ioi (0 : ℝ), (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) * Real.exp (-u * t) =
      c₀ / u + c₁ / u ^ 2 + 2 * c₂ / u ^ 3 + 6 * c₃ / u ^ 4 := by
  have h0 := integrableOn_cmul_pow_exp 0 hu c₀
  have h1 := integrableOn_cmul_pow_exp 1 hu c₁
  have h2 := integrableOn_cmul_pow_exp 2 hu c₂
  have h3 := integrableOn_cmul_pow_exp 3 hu c₃
  have h01 : IntegrableOn (fun t : ℝ ↦
      c₀ * (t ^ 0 * Real.exp (-u * t)) + c₁ * (t ^ 1 * Real.exp (-u * t))) (Ioi 0) := h0.add h1
  have h012 : IntegrableOn (fun t : ℝ ↦
      (c₀ * (t ^ 0 * Real.exp (-u * t)) + c₁ * (t ^ 1 * Real.exp (-u * t))) +
        c₂ * (t ^ 2 * Real.exp (-u * t))) (Ioi 0) := h01.add h2
  have hcongr : ∫ t in Ioi (0 : ℝ),
      (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) * Real.exp (-u * t) =
      ∫ t in Ioi (0 : ℝ), (((c₀ * (t ^ 0 * Real.exp (-u * t)) +
        c₁ * (t ^ 1 * Real.exp (-u * t))) +
        c₂ * (t ^ 2 * Real.exp (-u * t))) + c₃ * (t ^ 3 * Real.exp (-u * t))) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hcongr, integral_add h012 h3, integral_add h01 h2, integral_add h0 h1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow_mul_exp_neg_mul_Ioi 0 hu, integral_pow_mul_exp_neg_mul_Ioi 1 hu,
    integral_pow_mul_exp_neg_mul_Ioi 2 hu, integral_pow_mul_exp_neg_mul_Ioi 3 hu]
  norm_num [Nat.factorial]; ring

private theorem setIntegral_Ioi_lt_of_lt {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi 0)) (hg_int : IntegrableOn g (Ioi 0))
    (hfg : ∀ t > 0, f t < g t) :
    ∫ t in Ioi (0 : ℝ), f t < ∫ t in Ioi (0 : ℝ), g t := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t ↦ g t - f t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (sub_pos.mpr (hfg t ht)).le
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), (g t - f t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (hg_int.sub hf_int)]
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t ↦ g t - f t) :=
      fun t ht ↦ (sub_pos.mpr (hfg t ht)).ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]; simp
  rw [integral_sub hg_int hf_int] at hpos; linarith

private theorem integrableOn_trigamma_kernel {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-u * t) / (1 - Real.exp (-t))) (Ioi 0) :=
  (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (le_refl 1) hu).congr_fun
    (fun t _ ↦ by dsimp; rw [pow_one]) measurableSet_Ioi

private theorem isLittleO_inv_pow_succ (k : ℕ) :
    (fun u : ℝ ↦ 1 / u ^ (k + 1)) =o[atTop] (fun u : ℝ ↦ 1 / u ^ k) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine (tendsto_inv_atTop_zero.comp tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [Function.comp_apply, id_eq]; field_simp [hu.ne']; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu h0
    exact absurd h0 (by positivity)

/-- **Strict lower bound on the trigamma function** for all $u > 0$:
$1 / u + 1 / (2u^2) < \psi'(u)$. -/
theorem polygamma_one_gt_inv_add {u : ℝ} (hu : 0 < u) :
    1 / u + 1 / (2 * u ^ 2) < Real.polygamma 1 u := by
  have hlt := setIntegral_Ioi_lt_of_lt (integrableOn_poly3_exp hu 1 (1 / 2) 0 0)
    (integrableOn_trigamma_kernel hu) fun t ht ↦ by
      have hk := mul_lt_mul_of_pos_right (trigamma_kernel_gt_linear ht) (Real.exp_pos (-u * t))
      convert hk using 1 <;> ring
  rw [integral_poly3_exp hu, ← polygamma_one_eq_integral hu] at hlt
  convert hlt using 1; ring

/-- For every $u > 0$, $1 < u \, \psi'(u)$, equivalently $0 < u \, \psi'(u) - 1$. -/
theorem one_lt_mul_polygamma_one {u : ℝ} (hu : 0 < u) : 1 < u * Real.polygamma 1 u := by
  have h := mul_lt_mul_of_pos_left (polygamma_one_gt_inv_add hu) hu
  have hlhs : u * (1 / u + 1 / (2 * u ^ 2)) = 1 + 1 / (2 * u) := by field_simp [hu.ne']
  rw [hlhs] at h
  have hpos : 0 < 1 / (2 * u) := by positivity
  linarith

/-- **Strict upper bound on the trigamma function** (Abramowitz–Stegun 6.4.12 upper inequality)
for all $u > 0$: $\psi'(u) < 1 / u + 1 / (2u^2) + 1 / (6u^3)$. -/
theorem polygamma_one_lt_asymptotic {u : ℝ} (hu : 0 < u) :
    Real.polygamma 1 u < 1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3) := by
  have hlt := setIntegral_Ioi_lt_of_lt (integrableOn_trigamma_kernel hu)
    (integrableOn_poly3_exp hu 1 (1 / 2) (1 / 12) 0) fun t ht ↦ by
      have hk := mul_lt_mul_of_pos_right (trigamma_kernel_lt_quadratic ht) (Real.exp_pos (-u * t))
      convert hk using 1 <;> ring
  rw [integral_poly3_exp hu, ← polygamma_one_eq_integral hu] at hlt
  convert hlt using 1; ring

/-- **Strict fourth-order lower bound on the trigamma function** (Abramowitz–Stegun 6.4.12 lower
inequality) for all $u > 0$:
$1 / u + 1 / (2u^2) + 1 / (6u^3) - 1 / (4u^4) < \psi'(u)$. -/
theorem polygamma_one_gt_asymptotic_sub {u : ℝ} (hu : 0 < u) :
    1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3) - 1 / (4 * u ^ 4) < Real.polygamma 1 u := by
  have hlt := setIntegral_Ioi_lt_of_lt (integrableOn_poly3_exp hu 1 (1 / 2) (1 / 12) (-1 / 24))
    (integrableOn_trigamma_kernel hu) fun t ht ↦ by
      have hk := mul_lt_mul_of_pos_right (trigamma_kernel_gt_cubic ht) (Real.exp_pos (-u * t))
      convert hk using 1 <;> ring
  rw [integral_poly3_exp hu, ← polygamma_one_eq_integral hu] at hlt
  convert hlt using 1; ring

/-- **Quantitative error bound for the Abramowitz–Stegun trigamma expansion**: for all $u > 0$,
$|\psi'(u) - (1 / u + 1 / (2u^2) + 1 / (6u^3))| \le 1 / (4u^4)$. -/
theorem abs_polygamma_one_sub_asymptotic_le {u : ℝ} (hu : 0 < u) :
    |Real.polygamma 1 u - (1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3))| ≤ 1 / (4 * u ^ 4) := by
  have hlow := polygamma_one_gt_asymptotic_sub hu
  have hhigh := polygamma_one_lt_asymptotic hu
  have hpos : 0 < 1 / (4 * u ^ 4) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- **Abramowitz–Stegun trigamma asymptotic expansion**:
$\psi'(u) = 1 / u + 1 / (2u^2) + 1 / (6u^3) + o(1 / u^3)$ as $u \to \infty$. -/
theorem isLittleO_polygamma_one_sub_asymptotic :
    (fun u : ℝ ↦ Real.polygamma 1 u - (1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3)))
      =o[atTop] (fun u : ℝ ↦ 1 / u ^ 3) := by
  have hO : (fun u : ℝ ↦ Real.polygamma 1 u - (1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3)))
      =O[atTop] (fun u : ℝ ↦ 1 / u ^ 4) := by
    refine Asymptotics.IsBigO.of_bound (1 / 4) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / u ^ 4),
      show (1 / 4 : ℝ) * (1 / u ^ 4) = 1 / (4 * u ^ 4) by ring]
    exact abs_polygamma_one_sub_asymptotic_le hu
  exact hO.trans_isLittleO (isLittleO_inv_pow_succ 3)

/-! ### 2. Non-Vanishing Cross-FIM Coupling and Positive Definiteness -/

/-- **Strict negativity of the off-diagonal cross-information entry** of `gammaFIMMeanVar`:
for every $n \ge 1$, $m > 0$, and $\sigma^2 > 0$,
$\mathbf{I}_{m, \sigma^2}(m, \sigma^2) = -(2 n m / \sigma^4)((m^2/\sigma^2)\psi'(m^2/\sigma^2) - 1)
< 0$, demonstrating that the mean–variance cross-FIM block does not vanish for the asymmetric
Gamma distribution. -/
theorem gammaFIMMeanVar_zero_one_neg {n : ℕ} (hn : 0 < n) {m σSq : ℝ}
    (hm : 0 < m) (hσ : 0 < σSq) : gammaFIMMeanVar n m σSq 0 1 < 0 := by
  rw [gammaFIMMeanVar_zero_one n hm hσ]
  have hψ : 0 < (m ^ 2 / σSq) * Real.polygamma 1 (m ^ 2 / σSq) - 1 :=
    sub_pos.mpr (one_lt_mul_polygamma_one (by positivity))
  have hfac : -2 * m ^ 3 / σSq ^ 3 * Real.polygamma 1 (m ^ 2 / σSq) + 2 * m / σSq ^ 2 =
      -(2 * m / σSq ^ 2 * ((m ^ 2 / σSq) * Real.polygamma 1 (m ^ 2 / σSq) - 1)) := by
    field_simp [hσ.ne']; ring
  rw [hfac]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : 0 < (n : ℝ) *
      (2 * m / σSq ^ 2 * ((m ^ 2 / σSq) * Real.polygamma 1 (m ^ 2 / σSq) - 1)) := by positivity
  linarith

/-- Non-vanishing of the off-diagonal cross-information entry $\mathbf{I}_{m, \sigma^2}$ for all
$n \ge 1$, $m > 0$, and $\sigma^2 > 0$. -/
theorem gammaFIMMeanVar_zero_one_ne_zero {n : ℕ} (hn : 0 < n) {m σSq : ℝ}
    (hm : 0 < m) (hσ : 0 < σSq) : gammaFIMMeanVar n m σSq 0 1 ≠ 0 :=
  (gammaFIMMeanVar_zero_one_neg hn hm hσ).ne

/-- Exact determinant of the $(m, \sigma^2)$ Fisher information matrix `gammaFIMMeanVar`:
for $m > 0$ and $\sigma^2 > 0$,
$\det \mathbf{I}(m, \sigma^2) = (n^2 m^2 / \sigma^8)
((m^2 / \sigma^2)\psi'(m^2 / \sigma^2) - 1)$. -/
theorem gammaFIMMeanVar_det (n : ℕ) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    (gammaFIMMeanVar n m σSq).det =
      (n : ℝ) ^ 2 * (m ^ 2 / σSq ^ 4) *
        ((m ^ 2 / σSq) * Real.polygamma 1 (m ^ 2 / σSq) - 1) := by
  rw [Matrix.det_fin_two, gammaFIMMeanVar_zero_zero n hm hσ, gammaFIMMeanVar_zero_one n hm hσ,
    gammaFIMMeanVar_one_zero n hm hσ, gammaFIMMeanVar_one_one n hm hσ]
  field_simp [hm.ne', hσ.ne']; ring

/-- Strict positivity of $\det \mathbf{I}(m, \sigma^2)$ for $n \ge 1$, $m > 0$, $\sigma^2 > 0$. -/
theorem gammaFIMMeanVar_det_pos {n : ℕ} (hn : 0 < n) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    0 < (gammaFIMMeanVar n m σSq).det := by
  rw [gammaFIMMeanVar_det n hm hσ]
  have hψ : 0 < (m ^ 2 / σSq) * Real.polygamma 1 (m ^ 2 / σSq) - 1 :=
    sub_pos.mpr (one_lt_mul_polygamma_one (by positivity))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- Strict positivity of the $(0, 0)$ entry of `gammaFIMMeanVar` for $n \ge 1$, $m > 0$,
$\sigma^2 > 0$. -/
theorem gammaFIMMeanVar_zero_zero_pos {n : ℕ} (hn : 0 < n) {m σSq : ℝ}
    (hm : 0 < m) (hσ : 0 < σSq) : 0 < gammaFIMMeanVar n m σSq 0 0 := by
  rw [gammaFIMMeanVar_zero_zero n hm hσ]
  have h1 : 4 / σSq < 4 * m ^ 2 / σSq ^ 2 * Real.polygamma 1 (m ^ 2 / σSq) := by
    have hmul := mul_lt_mul_of_pos_left (one_lt_mul_polygamma_one (by positivity : 0 < m ^ 2 / σSq))
      (by positivity : 0 < 4 / σSq)
    convert hmul using 1 <;> field_simp [hm.ne', hσ.ne']
  have h2 : 0 < 4 * m ^ 2 / σSq ^ 2 * Real.polygamma 1 (m ^ 2 / σSq) - 3 / σSq := by
    have : 3 / σSq < 4 / σSq := by rw [div_lt_div_iff_of_pos_right hσ]; norm_num
    linarith
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- The $(m, \sigma^2)$ Fisher information matrix `gammaFIMMeanVar n m σSq` is positive definite
for $n \ge 1$, $m > 0$, and $\sigma^2 > 0$. -/
theorem gammaFIMMeanVar_posDef {n : ℕ} (hn : 0 < n) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    (gammaFIMMeanVar n m σSq).PosDef := by
  let A := gammaFIMMeanVar n m σSq
  have hsymm : A.IsHermitian := gammaFIMMeanVar_isSymm n m σSq
  have hA00 : 0 < A 0 0 := gammaFIMMeanVar_zero_zero_pos hn hm hσ
  have hdet : 0 < A.det := gammaFIMMeanVar_det_pos hn hm hσ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (A *ᵥ x) =
      ((A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + A.det * (x 1) ^ 2) / A 0 0 := by
    have h10 : A 1 0 = A 0 1 := by
      simpa only [Matrix.transpose_apply] using
        congrFun (congrFun (gammaFIMMeanVar_isSymm n m σSq) 0) 1
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, Matrix.det_fin_two, h10]
    field_simp [hA00.ne']; ring
  rw [hquad]; refine div_pos ?_ hA00
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero hA00.ne' hx0)
  · have hpos1 : 0 < A.det * (x 1) ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx1)
    have hnn0 : 0 ≤ (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 := sq_nonneg _
    linarith

/-! ### 3. Result 2: Gamma CRB Inversion, Eq. (9) Asymptotics, and Witness -/

/-- Gamma Cramér–Rao bound for the mean $m$, defined as the $(0, 0)$ entry of
$\mathbf{I}(m, \sigma^2)^{-1}$. -/
def gammaCRBMean (n : ℕ) (m σSq : ℝ) : ℝ := (gammaFIMMeanVar n m σSq)⁻¹ 0 0

/-- Gamma Cramér–Rao bound for the variance $\sigma^2$, defined as the $(1, 1)$ entry of
$\mathbf{I}(m, \sigma^2)^{-1}$. -/
def gammaCRBVar (n : ℕ) (m σSq : ℝ) : ℝ := (gammaFIMMeanVar n m σSq)⁻¹ 1 1

/-- Univariate Gaussian Cramér–Rao bound for the mean:
$\mathrm{CRB}_{\mathrm{Gaus}}(m) = \sigma^2 / n$. -/
def gaussianUnivariateCRBMean (n : ℕ) (σSq : ℝ) : ℝ := σSq / (n : ℝ)

/-- Univariate Gaussian Cramér–Rao bound for the variance:
$\mathrm{CRB}_{\mathrm{Gaus}}(\sigma^2) = 2\sigma^4 / n$. -/
def gaussianUnivariateCRBVar (n : ℕ) (σSq : ℝ) : ℝ := 2 * σSq ^ 2 / (n : ℝ)

/-- Dimensionless ratio $\mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2) / \mathrm{CRB}_{\mathrm{Gaus}}
(\sigma^2)$ as a function of $u = \alpha = m^2 / \sigma^2 > 0$:
$R(u) = (4 u \psi'(u) - 3) / (2 u (u \psi'(u) - 1))$. -/
def gammaVarianceCRBRatio (u : ℝ) : ℝ :=
  (4 * u * Real.polygamma 1 u - 3) / (2 * u * (u * Real.polygamma 1 u - 1))

private theorem inv_fin_two_zero_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹ 0 0 = A 1 1 / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Ring.inverse_eq_inv', div_eq_inv_mul]

private theorem inv_fin_two_one_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹ 1 1 = A 0 0 / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Ring.inverse_eq_inv', div_eq_inv_mul]

/-- **Exact Gamma CRB for the mean**: for $n \ge 1$, $m > 0$, $\sigma^2 > 0$,
$\mathrm{CRB}_{\mathrm{Gamma}}(m) = \sigma^2 / n$. -/
theorem gammaCRBMean_eq {n : ℕ} (hn : 0 < n) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    gammaCRBMean n m σSq = σSq / (n : ℝ) := by
  rw [gammaCRBMean, inv_fin_two_zero_zero]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h11 : gammaFIMMeanVar n m σSq 1 1 =
      (σSq / (n : ℝ)) * (gammaFIMMeanVar n m σSq).det := by
    rw [gammaFIMMeanVar_one_one n hm hσ, gammaFIMMeanVar_det n hm hσ]; field_simp [hnR, hσ.ne']
  rw [h11, mul_div_cancel_right₀ _ (gammaFIMMeanVar_det_pos hn hm hσ).ne']

/-- **Equality of Gamma and Gaussian CRBs for the mean**: for $n \ge 1$, $m > 0$, $\sigma^2 > 0$,
$\mathrm{CRB}_{\mathrm{Gamma}}(m) = \mathrm{CRB}_{\mathrm{Gaus}}(m)$. -/
theorem gammaCRBMean_eq_gaussianUnivariateCRBMean {n : ℕ} (hn : 0 < n) {m σSq : ℝ}
    (hm : 0 < m) (hσ : 0 < σSq) :
    gammaCRBMean n m σSq = gaussianUnivariateCRBMean n σSq := gammaCRBMean_eq hn hm hσ

/-- **Closed-form expression for the Gamma variance CRB**: for $n \ge 1$, $m > 0$, $\sigma^2 > 0$,
$\mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2) = (2\sigma^4 / n) \, R(m^2 / \sigma^2)$. -/
theorem gammaCRBVar_eq {n : ℕ} (hn : 0 < n) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    gammaCRBVar n m σSq =
      gaussianUnivariateCRBVar n σSq * gammaVarianceCRBRatio (m ^ 2 / σSq) := by
  rw [gammaCRBVar, inv_fin_two_one_one, gammaVarianceCRBRatio]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hψ : 0 < (m ^ 2 / σSq) * Real.polygamma 1 (m ^ 2 / σSq) - 1 :=
    sub_pos.mpr (one_lt_mul_polygamma_one (by positivity))
  have hden_ne : 2 * (m ^ 2 / σSq) *
      ((m ^ 2 / σSq) * Real.polygamma 1 (m ^ 2 / σSq) - 1) ≠ 0 := by positivity
  rw [div_eq_iff (gammaFIMMeanVar_det_pos hn hm hσ).ne', mul_div_assoc', div_mul_eq_mul_div,
    eq_div_iff hden_ne, gammaFIMMeanVar_zero_zero n hm hσ, gammaFIMMeanVar_det n hm hσ,
    gaussianUnivariateCRBVar]
  field_simp [hnR, hσ.ne']

/-- Exact ratio identity $\mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2) / \mathrm{CRB}_{\mathrm{Gaus}}
(\sigma^2) = R(m^2 / \sigma^2)$ for $n \ge 1$, $m > 0$, $\sigma^2 > 0$. -/
theorem gammaCRBVar_div_gaussianUnivariateCRBVar {n : ℕ} (hn : 0 < n) {m σSq : ℝ}
    (hm : 0 < m) (hσ : 0 < σSq) :
    gammaCRBVar n m σSq / gaussianUnivariateCRBVar n σSq =
      gammaVarianceCRBRatio (m ^ 2 / σSq) := by
  have hG : gaussianUnivariateCRBVar n σSq ≠ 0 := by
    rw [gaussianUnivariateCRBVar]; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  rw [gammaCRBVar_eq hn hm hσ, mul_div_cancel_left₀ _ hG]

/-- **Two-sided second-order asymptotic bounds on `gammaVarianceCRBRatio`**: for every $u > 0$,
$1 + 5 / (3u) < R(u) < 1 + 5 / (3u) + 11 / (18 u^2)$. -/
theorem gammaVarianceCRBRatio_bounds {u : ℝ} (hu : 0 < u) :
    1 + 5 / (3 * u) < gammaVarianceCRBRatio u ∧
      gammaVarianceCRBRatio u < 1 + 5 / (3 * u) + 11 / (18 * u ^ 2) := by
  let D : ℝ := 2 * u * (u * Real.polygamma 1 u - 1)
  have hscale {a b : ℝ} (hab : a < b) : 2 * u * (u * a - 1) < 2 * u * (u * b - 1) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right (mul_lt_mul_of_pos_left hab hu) 1) (by positivity)
  have hD_gt_one : 1 < D := by
    have h := hscale (polygamma_one_gt_inv_add hu)
    rwa [show 2 * u * (u * (1 / u + 1 / (2 * u ^ 2)) - 1) = 1 by field_simp [hu.ne']; ring] at h
  have hD_pos : 0 < D := zero_lt_one.trans hD_gt_one
  have hD_lt : D < 1 + 1 / (3 * u) := by
    have h := hscale (polygamma_one_lt_asymptotic hu)
    rwa [show 2 * u * (u * (1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3)) - 1) =
      1 + 1 / (3 * u) by field_simp [hu.ne']; ring] at h
  have hD_gt : 1 + 1 / (3 * u) - 1 / (2 * u ^ 2) < D := by
    have h := hscale (polygamma_one_gt_asymptotic_sub hu)
    rwa [show 2 * u * (u * (1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3) - 1 / (4 * u ^ 4)) - 1) =
      1 + 1 / (3 * u) - 1 / (2 * u ^ 2) by field_simp [hu.ne']; ring] at h
  have h13_gt_one : 1 < 1 + 1 / (3 * u) := lt_add_of_pos_right 1 (by positivity)
  have h13_pos : 0 < 1 + 1 / (3 * u) := zero_lt_one.trans h13_gt_one
  have hR_eq : gammaVarianceCRBRatio u = 2 / u + 1 / D := by
    dsimp [gammaVarianceCRBRatio, D]
    have hψ_ne : u * Real.polygamma 1 u - 1 ≠ 0 :=
      (sub_pos.mpr (one_lt_mul_polygamma_one hu)).ne'
    field_simp [hu.ne', hψ_ne]; ring
  have hdecomp : gammaVarianceCRBRatio u - (1 + 5 / (3 * u)) =
      ((1 + 1 / (3 * u)) - D) / (D * (1 + 1 / (3 * u))) +
        1 / (9 * u ^ 2 * (1 + 1 / (3 * u))) := by
    rw [hR_eq]
    have h3u1_ne : 3 * u + 1 ≠ 0 := by positivity
    field_simp [hu.ne', hD_pos.ne', h13_pos.ne', h3u1_ne]; ring
  have hterm1_pos : 0 < ((1 + 1 / (3 * u)) - D) / (D * (1 + 1 / (3 * u))) :=
    div_pos (sub_pos.mpr hD_lt) (mul_pos hD_pos h13_pos)
  have hterm2_pos : 0 < 1 / (9 * u ^ 2 * (1 + 1 / (3 * u))) := by positivity
  have hterm1_lt : ((1 + 1 / (3 * u)) - D) / (D * (1 + 1 / (3 * u))) < 1 / (2 * u ^ 2) := by
    have hden_gt : 1 < D * (1 + 1 / (3 * u)) := by nlinarith
    calc ((1 + 1 / (3 * u)) - D) / (D * (1 + 1 / (3 * u)))
        < ((1 + 1 / (3 * u)) - D) / 1 :=
          div_lt_div_of_pos_left (sub_pos.mpr hD_lt) zero_lt_one hden_gt
      _ = (1 + 1 / (3 * u)) - D := div_one _
      _ < 1 / (2 * u ^ 2) := by linarith
  have hterm2_lt : 1 / (9 * u ^ 2 * (1 + 1 / (3 * u))) < 1 / (9 * u ^ 2) :=
    div_lt_div_of_pos_left zero_lt_one (by positivity)
      (lt_mul_of_one_lt_right (by positivity) h13_gt_one)
  refine ⟨by linarith, ?_⟩
  have hsum : 1 / (2 * u ^ 2) + 1 / (9 * u ^ 2) = 11 / (18 * u ^ 2) := by ring
  linarith

/-- For every $u > 0$, $1 < R(u)$, i.e., the Gamma variance CRB ratio strictly exceeds $1$. -/
theorem one_lt_gammaVarianceCRBRatio {u : ℝ} (hu : 0 < u) : 1 < gammaVarianceCRBRatio u := by
  have h := (gammaVarianceCRBRatio_bounds hu).1
  have hpos : 0 < 5 / (3 * u) := by positivity
  linarith

/-- **Strict excess of the Gamma variance CRB over the Gaussian variance CRB**: for all $n \ge 1$,
$m > 0$, $\sigma^2 > 0$,
$\mathrm{CRB}_{\mathrm{Gaus}}(\sigma^2) = 2\sigma^4 / n < \mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2)$.
-/
theorem gaussianUnivariateCRBVar_lt_gammaCRBVar {n : ℕ} (hn : 0 < n) {m σSq : ℝ}
    (hm : 0 < m) (hσ : 0 < σSq) :
    gaussianUnivariateCRBVar n σSq < gammaCRBVar n m σSq := by
  rw [gammaCRBVar_eq hn hm hσ]
  have hG : 0 < gaussianUnivariateCRBVar n σSq := by
    rw [gaussianUnivariateCRBVar]; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  exact lt_mul_of_one_lt_right hG (one_lt_gammaVarianceCRBRatio (by positivity))

/-- Quantitative remainder bound for the Gamma-to-Gaussian variance CRB ratio: for all
$u = m^2 / \sigma^2 > 0$, $|R(u) - (1 + 5 / (3u))| \le 11 / (18 u^2)$. -/
theorem abs_gammaVarianceCRBRatio_sub_le {u : ℝ} (hu : 0 < u) :
    |gammaVarianceCRBRatio u - (1 + 5 / (3 * u))| ≤ 11 / (18 * u ^ 2) := by
  obtain ⟨hlow, hhigh⟩ := gammaVarianceCRBRatio_bounds hu
  have hpos : 0 < 11 / (18 * u ^ 2) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- **Asymptotic expansion of the Gamma-to-Gaussian variance CRB ratio**: as
$u = m^2 / \sigma^2 \to \infty$, $R(u) - (1 + 5 / (3u)) = o(1 / u)$. -/
theorem isLittleO_gammaVarianceCRBRatio_sub :
    (fun u : ℝ ↦ gammaVarianceCRBRatio u - (1 + 5 / (3 * u)))
      =o[atTop] (fun u : ℝ ↦ 1 / u) := by
  have hO : (fun u : ℝ ↦ gammaVarianceCRBRatio u - (1 + 5 / (3 * u)))
      =O[atTop] (fun u : ℝ ↦ 1 / u ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (11 / 18) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / u ^ 2),
      show (11 / 18 : ℝ) * (1 / u ^ 2) = 11 / (18 * u ^ 2) by ring]
    exact abs_gammaVarianceCRBRatio_sub_le hu
  simpa only [pow_one] using hO.trans_isLittleO (isLittleO_inv_pow_succ 1)

/-- **Direct asymptotic expansion of the Gamma variance CRB**: for fixed $n \ge 1$ and
$\sigma^2 > 0$, as $m \to \infty$,
$\mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2) - (2\sigma^4 / n)(1 + \frac{5}{3}\frac{\sigma^2}{m^2})
= o(\sigma^2 / m^2)$. -/
theorem isLittleO_gammaCRBVar_sub_asymptotic {n : ℕ} (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq) :
    (fun m : ℝ ↦ gammaCRBVar n m σSq -
        gaussianUnivariateCRBVar n σSq * (1 + 5 / 3 * (σSq / m ^ 2)))
      =o[atTop] (fun m : ℝ ↦ σSq / m ^ 2) := by
  have hsq : Tendsto (fun m : ℝ ↦ m ^ 2 / σSq) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const hσ
  refine ((isLittleO_gammaVarianceCRBRatio_sub.comp_tendsto hsq).const_mul_left
    (gaussianUnivariateCRBVar n σSq)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    dsimp only [Function.comp_apply]; rw [gammaCRBVar_eq hn hm hσ]
    rw [show 5 / (3 * (m ^ 2 / σSq)) = 5 / 3 * (σSq / m ^ 2) by field_simp [hm.ne', hσ.ne']]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    dsimp only [Function.comp_apply]; field_simp [hm.ne', hσ.ne']

/-- **Direct multiplicative-scale asymptotic expansion of the Gamma variance CRB**: for fixed
$n \ge 1$ and $\sigma^2 > 0$, as $m \to \infty$,
$\mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2) - \mathrm{CRB}_{\mathrm{Gaus}}(\sigma^2)(1 +
\frac{5}{3}\frac{\sigma^2}{m^2}) = o(\mathrm{CRB}_{\mathrm{Gaus}}(\sigma^2) \cdot
\frac{\sigma^2}{m^2})$. -/
theorem isLittleO_gammaCRBVar_sub_asymptotic_mul {n : ℕ} (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq) :
    (fun m : ℝ ↦ gammaCRBVar n m σSq -
        gaussianUnivariateCRBVar n σSq * (1 + 5 / 3 * (σSq / m ^ 2)))
      =o[atTop] (fun m : ℝ ↦ gaussianUnivariateCRBVar n σSq * (σSq / m ^ 2)) := by
  have hG : gaussianUnivariateCRBVar n σSq ≠ 0 := by
    rw [gaussianUnivariateCRBVar]; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  exact (isLittleO_gammaCRBVar_sub_asymptotic hn hσ).const_mul_right hG

/-- High-SNR limit $\lim_{u \to \infty} R(u) = 1$: for $\sigma \ll m$ (equivalently
$\alpha = m^2 / \sigma^2 \gg 1$), $\mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2) \approx
\mathrm{CRB}_{\mathrm{Gaus}}(\sigma^2)$. -/
theorem tendsto_gammaVarianceCRBRatio_atTop :
    Tendsto gammaVarianceCRBRatio atTop (𝓝 1) := by
  have hrem : Tendsto (fun u : ℝ ↦ gammaVarianceCRBRatio u - (1 + 5 / (3 * u))) atTop (𝓝 0) :=
    isLittleO_gammaVarianceCRBRatio_sub.trans_tendsto
      (by simpa [one_div] using tendsto_inv_atTop_zero)
  have hmain : Tendsto (fun u : ℝ ↦ 1 + 5 / (3 * u)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun u : ℝ ↦ 1 + (5 / 3 : ℝ) * u⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (5 / 3 : ℝ)).const_add 1
    exact h2.congr fun u ↦ by ring
  have hsum := hrem.add hmain
  rw [zero_add] at hsum; exact hsum.congr fun u ↦ by ring

/-- **Gamma counterexample to Gaussian CRB maximality**: for every $n \ge 1$, $m > 0$, and
$\sigma^2 > 0$, the $\mathrm{Gamma}(m^2/\sigma^2, \sigma^2/m)$ distribution has mean $m$,
variance $\sigma^2$, a probability density function that is non-symmetric about $m$, and satisfies:
1. $\mathrm{CRB}_{\mathrm{Gamma}}(m) = \sigma^2 / n = \mathrm{CRB}_{\mathrm{Gaus}}(m)$,
2. $\mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2) > 2\sigma^4 / n =
   \mathrm{CRB}_{\mathrm{Gaus}}(\sigma^2)$, and
3. $(2\sigma^4 / n)(1 + \frac{5}{3}\frac{\sigma^2}{m^2}) <
   \mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2) <
   (2\sigma^4 / n)(1 + \frac{5}{3}\frac{\sigma^2}{m^2} +
   \frac{11}{18}(\frac{\sigma^2}{m^2})^2)$. -/
theorem result2_gamma_counterexample {n : ℕ} (hn : 0 < n) {m σSq : ℝ}
    (hm : 0 < m) (hσ : 0 < σSq) :
    (∃ u > 0,
      gammaObsPDF (m ^ 2 / σSq) (σSq / m) (m + u) ≠
        gammaObsPDF (m ^ 2 / σSq) (σSq / m) (m - u)) ∧
    gammaCRBMean n m σSq = gaussianUnivariateCRBMean n σSq ∧
    gaussianUnivariateCRBVar n σSq < gammaCRBVar n m σSq ∧
    gaussianUnivariateCRBVar n σSq * (1 + 5 / 3 * (σSq / m ^ 2)) <
      gammaCRBVar n m σSq ∧
    gammaCRBVar n m σSq <
      gaussianUnivariateCRBVar n σSq *
        (1 + 5 / 3 * (σSq / m ^ 2) + 11 / 18 * (σSq / m ^ 2) ^ 2) := by
  have hα : 0 < m ^ 2 / σSq := by positivity
  have hm_eq : (m ^ 2 / σSq) * (σSq / m) = m := by field_simp [hm.ne', hσ.ne']
  obtain ⟨u, hu_pos, hu_ne⟩ := gammaObsPDF_not_symmetric_about_mean hα (by positivity : 0 < σSq / m)
  rw [hm_eq] at hu_ne
  obtain ⟨hlow, hhigh⟩ := gammaVarianceCRBRatio_bounds hα
  have hG : 0 < gaussianUnivariateCRBVar n σSq := by
    rw [gaussianUnivariateCRBVar]; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  rw [show 1 + 5 / (3 * (m ^ 2 / σSq)) = 1 + 5 / 3 * (σSq / m ^ 2) by
    field_simp [hm.ne', hσ.ne']] at hlow
  rw [show 1 + 5 / (3 * (m ^ 2 / σSq)) + 11 / (18 * (m ^ 2 / σSq) ^ 2) =
    1 + 5 / 3 * (σSq / m ^ 2) + 11 / 18 * (σSq / m ^ 2) ^ 2 by
    field_simp [hm.ne', hσ.ne']] at hhigh
  refine ⟨⟨u, hu_pos, hu_ne⟩, gammaCRBMean_eq_gaussianUnivariateCRBMean hn hm hσ,
    gaussianUnivariateCRBVar_lt_gammaCRBVar hn hm hσ, ?_, ?_⟩
  · rw [gammaCRBVar_eq hn hm hσ]; exact mul_lt_mul_of_pos_left hlow hG
  · rw [gammaCRBVar_eq hn hm hσ]; exact mul_lt_mul_of_pos_left hhigh hG

/-- Concrete non-degenerate witness at $n = 2$, $\alpha = 1$, $\beta = 1$ ($m = 1$,
$\sigma^2 = 1$, the standard exponential distribution, using $\psi'(1) = \pi^2 / 6$):
$\mathrm{CRB}_{\mathrm{Gamma}}(m) = 1 / 2 = \mathrm{CRB}_{\mathrm{Gaus}}(m)$, while
$\mathrm{CRB}_{\mathrm{Gamma}}(\sigma^2) = (2\pi^2 / 3 - 3) / (\pi^2 / 3 - 2) > 1 =
\mathrm{CRB}_{\mathrm{Gaus}}(\sigma^2)$. -/
theorem gammaCRB_unit_exponential_witness :
    gammaCRBMean 2 1 1 = 1 / 2 ∧
      gaussianUnivariateCRBMean 2 1 = 1 / 2 ∧
      gammaCRBVar 2 1 1 = (2 * Real.pi ^ 2 / 3 - 3) / (Real.pi ^ 2 / 3 - 2) ∧
      gaussianUnivariateCRBVar 2 1 = 1 ∧
      1 < gammaCRBVar 2 1 1 := by
  have hn : 0 < (2 : ℕ) := by decide
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hmean := gammaCRBMean_eq hn h1 h1
  have hvar := gammaCRBVar_eq hn h1 h1
  have hlt := gaussianUnivariateCRBVar_lt_gammaCRBVar hn h1 h1
  have hGmean : gaussianUnivariateCRBMean 2 1 = 1 / 2 := by norm_num [gaussianUnivariateCRBMean]
  have hGvar : gaussianUnivariateCRBVar 2 1 = 1 := by norm_num [gaussianUnivariateCRBVar]
  refine ⟨by norm_num [hmean], hGmean, ?_, hGvar, by linarith⟩
  rw [hvar, hGvar, one_mul, show (1 : ℝ) ^ 2 / 1 = 1 by norm_num,
    gammaVarianceCRBRatio, Real.polygamma_one_one]
  ring

end Papers.arxiv_2604_06974
