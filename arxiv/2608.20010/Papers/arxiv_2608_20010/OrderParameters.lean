module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Lepsveridze, Sam Zhang, "Graphs with
   connectivity $3/4 - \varepsilon$ are globally synchronizing", arXiv:2608.20010,
   https://arxiv.org/abs/2608.20010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.arxiv_2608_20010.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Order Parameter Estimates for Kuramoto Local Minima

Formalization of the Kuramoto order parameter identities, complement-sum upper and lower bounds,
the half-circle lemma, and the quantitative smallness estimate for $\lvert\rho_1\rvert$ and
$\lvert\rho_2\rvert$ near connectivity $3/4$.

## Main declarations

- `Papers.arxiv_2608_20010.sum_cFunc_eq`: global identity expressing
  $\sum_{u,v} C(\theta_u - \theta_v)$ in terms of $\lvert\rho_1\rvert^2$ and
  $\lvert\rho_2\rvert^2$.
- `Papers.arxiv_2608_20010.sum_one_sub_loopAdjWeight_cFunc_eq`: invariance of the complement
  sum of $C(\theta_u - \theta_v)$ under adding self-loops.
- `Papers.arxiv_2608_20010.global_complement_c_sum_ub_of_stable`,
  `Papers.arxiv_2608_20010.global_complement_c_sum_ub`: upper bound on the complement sum of
  $C(\theta_u - \theta_v)$ at second-order stable configurations and local minima.
- `Papers.arxiv_2608_20010.main_rho1_rho2_bound`: inequality relating $\lvert\rho_1\rvert$,
  $\lvert\rho_2\rvert$, and the connectivity lower bound $\mu$.
- `Papers.arxiv_2608_20010.half_circle_lemma`: synchronization of equilibria on connected
  graphs whose phases lie in an open semicircle.
- `Papers.arxiv_2608_20010.rho1_connectivity_bound`: bound
  $\lvert\rho_1(\theta)\rvert \le 1 - \mu(G)$ for nontrivial local minima on connected graphs.
- `Papers.arxiv_2608_20010.rho1_rho2_ub_main`: uniform upper bound
  $\lvert\rho_1\rvert, \lvert\rho_2\rvert \le \varepsilon$ for nontrivial local minima with
  connectivity $\mu(G) \ge 3/4 - \eta$.

## Source correspondence

Corresponds to Section 2 (`\label{sec:order-parameters}`, lines 155–395) of
`main.tex` (`arXiv:2608.20010`):
- `\label{eq:global-cos-cos2-sum}`: `sum_cFunc_eq`.
- `\label{lem:global-complement-c-sum-ub}`: `global_complement_c_sum_ub`.
- `\label{prop:main-rho1-rho2-bound}`: `main_rho1_rho2_bound`.
- `\label{lem:half-circle-lemma}`: `half_circle_lemma`.
- `\label{eq:rho1-connectivity-bound}`: `rho1_connectivity_bound`.
- `\label{lem:rho1-rho2-ub-main}`: `rho1_rho2_ub_main`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_20010

/-! ### Global cosine sums and complement upper bound -/

private lemma cos_two_nsmul_eq (x : Real.Angle) :
    Real.Angle.cos ((2 : ℕ) • x) = 2 * Real.Angle.cos x ^ 2 - 1 := by
  have hre : (phaseVec ((2 : ℕ) • x)).re = Real.Angle.cos ((2 : ℕ) • x) := by
    rw [phaseVec_def]
    simp
  have hsq : (phaseVec x ^ 2).re = Real.Angle.cos x ^ 2 - Real.Angle.sin x ^ 2 := by
    rw [sq, phaseVec_def]
    simp [Complex.mul_re]
    ring
  rw [← hre, phaseVec_two_nsmul, hsq]
  linarith [Real.Angle.cos_sq_add_sin_sq x]

private lemma cos_sq_eq_one_add_cos_two_nsmul (x : Real.Angle) :
    Real.Angle.cos x ^ 2 = (1 + Real.Angle.cos ((2 : ℕ) • x)) / 2 := by
  linarith [cos_two_nsmul_eq x]

private lemma sin_sq_eq_one_sub_cos_two_nsmul (x : Real.Angle) :
    Real.Angle.sin x ^ 2 = (1 - Real.Angle.cos ((2 : ℕ) • x)) / 2 := by
  linarith [cos_two_nsmul_eq x, Real.Angle.cos_sq_add_sin_sq x]

private lemma sum_cos_sub_eq {V : Type*} [Fintype V] (θ : V → Real.Angle) :
    ∑ u : V, ∑ v : V, Real.Angle.cos (θ u - θ v) =
      (Fintype.card V : ℝ) ^ 2 * ‖orderParam1 θ‖ ^ 2 := by
  by_cases hcard : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    simp
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hnorm : ‖orderParam1 θ‖ ^ 2 =
        ((Fintype.card V : ℝ)⁻¹) ^ 2 * ‖∑ v : V, phaseVec (θ v)‖ ^ 2 := by
      rw [orderParam1_def, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_natCast]
    have hmul : (Fintype.card V : ℝ) ^ 2 * ‖orderParam1 θ‖ ^ 2 =
        ‖∑ v : V, phaseVec (θ v)‖ ^ 2 := by
      rw [hnorm]
      field_simp [hpos.ne']
    rw [hmul]
    let S : ℂ := ∑ v : V, phaseVec (θ v)
    have hre : ‖S‖ ^ 2 = (S * star S).re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
    rw [hre]
    have hprod : S * star S = ∑ u : V, ∑ v : V, phaseVec (θ u) * star (phaseVec (θ v)) := by
      dsimp [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hprod, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ ↦ (re_phaseVec_mul_star (θ u) (θ v)).symm

private lemma orderParam2_eq_orderParam1_two_nsmul {V : Type*} [Fintype V] (θ : V → Real.Angle) :
    orderParam2 θ = orderParam1 (fun v ↦ (2 : ℕ) • θ v) := by
  rw [orderParam2_def, orderParam1_def]

private lemma sum_cos_sq_sub_eq {V : Type*} [Fintype V] (θ : V → Real.Angle) :
    ∑ u : V, ∑ v : V, Real.Angle.cos (θ u - θ v) ^ 2 =
      ((Fintype.card V : ℝ) ^ 2 / 2) * (1 + ‖orderParam2 θ‖ ^ 2) := by
  have hcos2 : ∀ u v : V, Real.Angle.cos (θ u - θ v) ^ 2 =
      (1 + Real.Angle.cos ((2 : ℕ) • θ u - (2 : ℕ) • θ v)) / 2 := fun u v ↦ by
    rw [← smul_sub, cos_sq_eq_one_add_cos_two_nsmul]
  simp_rw [hcos2, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsum2 := sum_cos_sub_eq (fun v ↦ (2 : ℕ) • θ v)
  rw [← orderParam2_eq_orderParam1_two_nsmul] at hsum2
  rw [hsum2]
  ring

/-- Global identity for `\sum_{u,v} C(\theta_u - \theta_v)` in terms of `‖\rho_1‖` and
`‖\rho_2‖`. -/
theorem sum_cFunc_eq {V : Type*} [Fintype V] (θ : V → Real.Angle) :
    ∑ u : V, ∑ v : V, cFunc (θ u - θ v) =
      ((Fintype.card V : ℝ) ^ 2 / 2) * (-1 + 2 * ‖orderParam1 θ‖ ^ 2 - ‖orderParam2 θ‖ ^ 2) := by
  simp_rw [cFunc_def, Finset.sum_sub_distrib]
  rw [sum_cos_sub_eq, sum_cos_sq_sub_eq]
  ring

/-- Adding self-loops does not change the complement sum of `C(\theta_u - \theta_v)`. -/
theorem sum_one_sub_loopAdjWeight_cFunc_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → Real.Angle) :
    ∑ u : V, ∑ v : V, (1 - loopAdjWeight G u v) * cFunc (θ u - θ v) =
      ∑ u : V, ∑ v : V, (1 - adjWeight G u v) * cFunc (θ u - θ v) := by
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · rw [loopAdjWeight_eq_adjWeight_of_ne G huv]

private lemma sum_adjWeight_cFunc_nonneg_of_stable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ : V → Real.Angle} (h2 : IsSecondOrderStable G θ) :
    0 ≤ ∑ u : V, ∑ v : V, adjWeight G u v * cFunc (θ u - θ v) := by
  have hF := (isSecondOrderStable_def G θ).mp h2 (fun v ↦ phaseVec (θ v))
  have hterm : ∀ u v : V,
      adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖phaseVec (θ u) - phaseVec (θ v)‖ ^ 2 =
        2 * (adjWeight G u v * cFunc (θ u - θ v)) := by
    intro u v
    rw [norm_phaseVec_sub_sq, cFunc_def]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hF
  linarith

/-- Complement sum upper bound on `C(\theta_u - \theta_v)` for second-order stable
configurations. -/
theorem global_complement_c_sum_ub_of_stable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ : V → Real.Angle} (h2 : IsSecondOrderStable G θ) :
    ∑ u : V, ∑ v : V, (1 - adjWeight G u v) * cFunc (θ u - θ v) ≤
      ((Fintype.card V : ℝ) ^ 2 / 2) * (-1 + 2 * ‖orderParam1 θ‖ ^ 2 - ‖orderParam2 θ‖ ^ 2) := by
  have hsub : ∀ u v : V,
      (1 - adjWeight G u v) * cFunc (θ u - θ v) =
        cFunc (θ u - θ v) - adjWeight G u v * cFunc (θ u - θ v) := fun u v ↦ by ring
  simp_rw [hsub, Finset.sum_sub_distrib]
  rw [sum_cFunc_eq]
  linarith [sum_adjWeight_cFunc_nonneg_of_stable h2]

/-- Complement sum upper bound on `C(\theta_u - \theta_v)` at any local minimum of
`kuramotoEnergy G`. -/
theorem global_complement_c_sum_ub {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ : V → Real.Angle} (hmin : IsLocalMin (kuramotoEnergy G) θ) :
    ∑ u : V, ∑ v : V, (1 - adjWeight G u v) * cFunc (θ u - θ v) ≤
      ((Fintype.card V : ℝ) ^ 2 / 2) * (-1 + 2 * ‖orderParam1 θ‖ ^ 2 - ‖orderParam2 θ‖ ^ 2) :=
  global_complement_c_sum_ub_of_stable (isSecondOrderStable_of_isLocalMin G hmin)

/-! ### Main inequality relating `‖ρ₁‖`, `‖ρ₂‖`, and connectivity `μ` -/

private lemma sum_loopAdjWeight_sin_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ : V → Real.Angle}
    (heq : IsEquilibrium G θ) (u : V) :
    ∑ v : V, loopAdjWeight G u v * Real.Angle.sin (θ u - θ v) = 0 := by
  have hpt : ∀ v : V,
      loopAdjWeight G u v * Real.Angle.sin (θ u - θ v) =
        adjWeight G u v * Real.Angle.sin (θ u - θ v) := by
    intro v
    by_cases huv : u = v
    · subst huv; simp
    · rw [loopAdjWeight_eq_adjWeight_of_ne G huv]
  simp_rw [hpt]
  exact (isEquilibrium_def G θ).mp heq u

private lemma sum_sin_sub_eq_of_orderParam1_real {V : Type*} [Fintype V] {θ : V → Real.Angle}
    (hρ₁ : orderParam1 θ = (‖orderParam1 θ‖ : ℂ)) (u : V) :
    ∑ v : V, Real.Angle.sin (θ u - θ v) =
      (Fintype.card V : ℝ) * ‖orderParam1 θ‖ * Real.Angle.sin (θ u) := by
  have him : ∀ v : V,
      Real.Angle.sin (θ u - θ v) = (phaseVec (θ u) * star (phaseVec (θ v))).im := by
    intro v
    rw [← phaseVec_sub, phaseVec_def]
    simp
  simp_rw [him]
  rw [← Complex.im_sum, ← Finset.mul_sum, ← star_sum]
  have hsum : ∑ v : V, phaseVec (θ v) = (((Fintype.card V : ℝ) * ‖orderParam1 θ‖ : ℝ) : ℂ) := by
    by_cases hcard : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      simp
    · have hne : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
      calc ∑ v : V, phaseVec (θ v)
          = ((Fintype.card V : ℝ) : ℂ) *
              (((Fintype.card V : ℝ)⁻¹ : ℂ) * ∑ v : V, phaseVec (θ v)) := by
            push_cast
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = ((Fintype.card V : ℝ) : ℂ) * orderParam1 θ := by rw [← orderParam1_def]
        _ = (((Fintype.card V : ℝ) * ‖orderParam1 θ‖ : ℝ) : ℂ) := by
            conv_lhs => rw [hρ₁]
            push_cast
            rfl
  rw [hsum, Complex.star_def, Complex.conj_ofReal, phaseVec_def]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  ring

private lemma sum_one_sub_loopAdjWeight_abs_cos_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ : V → Real.Angle}
    (heq : IsEquilibrium G θ) (hρ₁ : orderParam1 θ = (‖orderParam1 θ‖ : ℂ))
    {μ : ℝ} (hμ : μ ≤ connectivity G) (u : V) :
    ∑ v : V, (1 - loopAdjWeight G u v) * |Real.Angle.cos (θ u - θ v)| ≤
      (Fintype.card V : ℝ) *
        Real.sqrt ((1 - μ) ^ 2 - ‖orderParam1 θ‖ ^ 2 * Real.Angle.sin (θ u) ^ 2) := by
  by_cases hempty : IsEmpty V
  · simp
  · have : Nonempty V := not_isEmpty_iff.mp hempty
    let a : V → ℝ := fun v ↦ 1 - loopAdjWeight G u v
    let d : ℝ := ∑ v : V, a v
    have ha_nonneg : ∀ v : V, 0 ≤ a v := fun v ↦ one_sub_loopAdjWeight_nonneg G u v
    have ha_sq : ∀ v : V, a v ^ 2 = a v := fun v ↦ one_sub_loopAdjWeight_sq G u v
    have hd_nonneg : 0 ≤ d := Finset.sum_nonneg fun v _ ↦ ha_nonneg v
    have hd_le : d ≤ (1 - μ) * (Fintype.card V : ℝ) := sum_one_sub_loopAdjWeight_le G hμ u
    have hsin_eq : ∑ v : V, a v * Real.Angle.sin (θ u - θ v) =
        (Fintype.card V : ℝ) * ‖orderParam1 θ‖ * Real.Angle.sin (θ u) := by
      have hsub : ∀ v : V,
          a v * Real.Angle.sin (θ u - θ v) =
            Real.Angle.sin (θ u - θ v) - loopAdjWeight G u v * Real.Angle.sin (θ u - θ v) :=
        fun v ↦ by dsimp [a]; ring
      simp_rw [hsub, Finset.sum_sub_distrib, sum_loopAdjWeight_sin_eq_zero heq u, sub_zero]
      exact sum_sin_sub_eq_of_orderParam1_real hρ₁ u
    have hcs1 : ((Fintype.card V : ℝ) * ‖orderParam1 θ‖ * Real.Angle.sin (θ u)) ^ 2 ≤
        d * ∑ v : V, a v * Real.Angle.sin (θ u - θ v) ^ 2 := by
      rw [← hsin_eq]
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) a
        (fun v ↦ a v * Real.Angle.sin (θ u - θ v))
      have h1 : ∀ v : V, a v * (a v * Real.Angle.sin (θ u - θ v)) =
          a v * Real.Angle.sin (θ u - θ v) := fun v ↦ by
        calc a v * (a v * Real.Angle.sin (θ u - θ v))
            = a v ^ 2 * Real.Angle.sin (θ u - θ v) := by ring
          _ = a v * Real.Angle.sin (θ u - θ v) := by rw [ha_sq]
      have h2 : ∀ v : V, (a v * Real.Angle.sin (θ u - θ v)) ^ 2 =
          a v * Real.Angle.sin (θ u - θ v) ^ 2 := fun v ↦ by
        calc (a v * Real.Angle.sin (θ u - θ v)) ^ 2
            = a v ^ 2 * Real.Angle.sin (θ u - θ v) ^ 2 := by ring
          _ = a v * Real.Angle.sin (θ u - θ v) ^ 2 := by rw [ha_sq]
      simp_rw [h1, ha_sq, h2] at h
      exact h
    have hcs2 : (∑ v : V, a v * |Real.Angle.cos (θ u - θ v)|) ^ 2 ≤
        d * ∑ v : V, a v * Real.Angle.cos (θ u - θ v) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) a
        (fun v ↦ a v * |Real.Angle.cos (θ u - θ v)|)
      have h1 : ∀ v : V, a v * (a v * |Real.Angle.cos (θ u - θ v)|) =
          a v * |Real.Angle.cos (θ u - θ v)| := fun v ↦ by
        calc a v * (a v * |Real.Angle.cos (θ u - θ v)|)
            = a v ^ 2 * |Real.Angle.cos (θ u - θ v)| := by ring
          _ = a v * |Real.Angle.cos (θ u - θ v)| := by rw [ha_sq]
      have h2 : ∀ v : V, (a v * |Real.Angle.cos (θ u - θ v)|) ^ 2 =
          a v * Real.Angle.cos (θ u - θ v) ^ 2 := fun v ↦ by
        calc (a v * |Real.Angle.cos (θ u - θ v)|) ^ 2
            = a v ^ 2 * |Real.Angle.cos (θ u - θ v)| ^ 2 := by ring
          _ = a v * Real.Angle.cos (θ u - θ v) ^ 2 := by rw [ha_sq, sq_abs]
      simp_rw [h1, ha_sq, h2] at h
      exact h
    have hcos_sin : ∑ v : V, a v * Real.Angle.cos (θ u - θ v) ^ 2 =
        d - ∑ v : V, a v * Real.Angle.sin (θ u - θ v) ^ 2 := by
      have hpt : ∀ v : V,
          a v * Real.Angle.cos (θ u - θ v) ^ 2 = a v - a v * Real.Angle.sin (θ u - θ v) ^ 2 := by
        intro v
        calc a v * Real.Angle.cos (θ u - θ v) ^ 2
            = a v * (1 - Real.Angle.sin (θ u - θ v) ^ 2) := by
              rw [eq_sub_of_add_eq (Real.Angle.cos_sq_add_sin_sq _)]
          _ = a v - a v * Real.Angle.sin (θ u - θ v) ^ 2 := by ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      rfl
    have hd_sq : d ^ 2 ≤ ((1 - μ) * (Fintype.card V : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hd_nonneg hd_le 2
    have hsq_le : (∑ v : V, a v * |Real.Angle.cos (θ u - θ v)|) ^ 2 ≤
        (Fintype.card V : ℝ) ^ 2 *
          ((1 - μ) ^ 2 - ‖orderParam1 θ‖ ^ 2 * Real.Angle.sin (θ u) ^ 2) := by
      calc (∑ v : V, a v * |Real.Angle.cos (θ u - θ v)|) ^ 2
          ≤ d * ∑ v : V, a v * Real.Angle.cos (θ u - θ v) ^ 2 := hcs2
        _ = d ^ 2 - d * ∑ v : V, a v * Real.Angle.sin (θ u - θ v) ^ 2 := by
          rw [hcos_sin]; ring
        _ ≤ ((1 - μ) * (Fintype.card V : ℝ)) ^ 2 -
            ((Fintype.card V : ℝ) * ‖orderParam1 θ‖ * Real.Angle.sin (θ u)) ^ 2 := by
          linarith
        _ = (Fintype.card V : ℝ) ^ 2 *
            ((1 - μ) ^ 2 - ‖orderParam1 θ‖ ^ 2 * Real.Angle.sin (θ u) ^ 2) := by ring
    have hsqrt_le : ∑ v : V, a v * |Real.Angle.cos (θ u - θ v)| ≤
        Real.sqrt ((Fintype.card V : ℝ) ^ 2 *
          ((1 - μ) ^ 2 - ‖orderParam1 θ‖ ^ 2 * Real.Angle.sin (θ u) ^ 2)) :=
      Real.le_sqrt_of_sq_le hsq_le
    have hcard_nonneg : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcard_nonneg] at hsqrt_le
    exact hsqrt_le

private lemma complement_c_sum_lb_of_orderParam1_real {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {θ : V → Real.Angle}
    (heq : IsEquilibrium G θ) (hρ₁ : orderParam1 θ = (‖orderParam1 θ‖ : ℂ))
    {μ : ℝ} (hμ : μ ≤ connectivity G) :
    -((Fintype.card V : ℝ) ^ 2 / 2) *
        Real.sqrt (16 * (1 - μ) ^ 2 - 8 * ‖orderParam1 θ‖ ^ 2 * (1 - ‖orderParam2 θ‖)) ≤
      ∑ u : V, ∑ v : V, (1 - loopAdjWeight G u v) * cFunc (θ u - θ v) := by
  let g : V → ℝ := fun u ↦
    Real.sqrt ((1 - μ) ^ 2 - ‖orderParam1 θ‖ ^ 2 * Real.Angle.sin (θ u) ^ 2)
  have hrow : ∀ u : V,
      -((2 : ℝ) * (Fintype.card V : ℝ) * g u) ≤
        ∑ v : V, (1 - loopAdjWeight G u v) * cFunc (θ u - θ v) := by
    intro u
    have h1 : ∀ v : V,
        -(2 * ((1 - loopAdjWeight G u v) * |Real.Angle.cos (θ u - θ v)|)) ≤
          (1 - loopAdjWeight G u v) * cFunc (θ u - θ v) := by
      intro v
      have hc := cFunc_ge_neg_two_mul_abs (θ u - θ v)
      have hmul := mul_le_mul_of_nonneg_left hc (one_sub_loopAdjWeight_nonneg G u v)
      linarith
    have hsum1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ h1 v
    simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum1
    have hcs := sum_one_sub_loopAdjWeight_abs_cos_le heq hρ₁ hμ u
    linarith
  have hsum_rows :
      -((2 : ℝ) * (Fintype.card V : ℝ) * ∑ u : V, g u) ≤
        ∑ u : V, ∑ v : V, (1 - loopAdjWeight G u v) * cFunc (θ u - θ v) := by
    have h := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hrow u
    simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h
    exact h
  have hrad_nonneg : ∀ u : V,
      0 ≤ (1 - μ) ^ 2 - ‖orderParam1 θ‖ ^ 2 * Real.Angle.sin (θ u) ^ 2 := by
    intro u
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hsin_eq : ∑ v : V, (1 - loopAdjWeight G u v) * Real.Angle.sin (θ u - θ v) =
        (Fintype.card V : ℝ) * ‖orderParam1 θ‖ * Real.Angle.sin (θ u) := by
      have hsub : ∀ v : V,
          (1 - loopAdjWeight G u v) * Real.Angle.sin (θ u - θ v) =
            Real.Angle.sin (θ u - θ v) - loopAdjWeight G u v * Real.Angle.sin (θ u - θ v) :=
        fun v ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, sum_loopAdjWeight_sin_eq_zero heq u, sub_zero]
      exact sum_sin_sub_eq_of_orderParam1_real hρ₁ u
    have hsin_abs : |∑ v : V, (1 - loopAdjWeight G u v) * Real.Angle.sin (θ u - θ v)| ≤
        ∑ v : V, (1 - loopAdjWeight G u v) := by
      calc |∑ v : V, (1 - loopAdjWeight G u v) * Real.Angle.sin (θ u - θ v)|
          ≤ ∑ v : V, |(1 - loopAdjWeight G u v) * Real.Angle.sin (θ u - θ v)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : V, (1 - loopAdjWeight G u v) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (one_sub_loopAdjWeight_nonneg G u v)]
            have hsin_le : |Real.Angle.sin (θ u - θ v)| ≤ 1 := by
              rw [← Real.Angle.sin_toReal]; exact Real.abs_sin_le_one _
            exact mul_le_of_le_one_right (one_sub_loopAdjWeight_nonneg G u v) hsin_le
    have hd_le : ∑ v : V, (1 - loopAdjWeight G u v) ≤ (1 - μ) * (Fintype.card V : ℝ) :=
      sum_one_sub_loopAdjWeight_le G hμ u
    have hsq_abs : ((Fintype.card V : ℝ) * ‖orderParam1 θ‖ * Real.Angle.sin (θ u)) ^ 2 ≤
        ((1 - μ) * (Fintype.card V : ℝ)) ^ 2 := by
      rw [← hsin_eq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsin_abs.trans hd_le) 2
    have hfactor : (Fintype.card V : ℝ) ^ 2 *
        (‖orderParam1 θ‖ ^ 2 * Real.Angle.sin (θ u) ^ 2) ≤
        (Fintype.card V : ℝ) ^ 2 * (1 - μ) ^ 2 := by
      linarith
    have hle := le_of_mul_le_mul_left hfactor (sq_pos_of_pos hcard_pos)
    linarith
  have hcs_g : (∑ u : V, g u) ^ 2 ≤
      (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) * (1 - μ) ^ 2 -
          ‖orderParam1 θ‖ ^ 2 * ∑ u : V, Real.Angle.sin (θ u) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ ↦ (1 : ℝ)) g
    have hsq_g : ∀ u : V, g u ^ 2 =
        (1 - μ) ^ 2 - ‖orderParam1 θ‖ ^ 2 * Real.Angle.sin (θ u) ^ 2 := fun u ↦
      Real.sq_sqrt (hrad_nonneg u)
    simp_rw [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hsq_g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at h
    exact h
  have hsum_sin_sq : ∑ u : V, Real.Angle.sin (θ u) ^ 2 =
      ((Fintype.card V : ℝ) / 2) * (1 - (orderParam2 θ).re) := by
    have hpt : ∀ u : V, Real.Angle.sin (θ u) ^ 2 =
        (1 - Real.Angle.cos ((2 : ℕ) • θ u)) / 2 := fun u ↦ sin_sq_eq_one_sub_cos_two_nsmul (θ u)
    simp_rw [hpt, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hre2 : (orderParam2 θ).re =
        (Fintype.card V : ℝ)⁻¹ * ∑ u : V, Real.Angle.cos ((2 : ℕ) • θ u) := by
      rw [orderParam2_def]
      have hof : (((Fintype.card V : ℝ)⁻¹ : ℂ) * ∑ u : V, phaseVec ((2 : ℕ) • θ u)).re =
          (Fintype.card V : ℝ)⁻¹ * (∑ u : V, phaseVec ((2 : ℕ) • θ u)).re := by
        simp
      rw [hof, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [phaseVec_def]
      simp
    rw [hre2]
    field_simp [hcard_pos.ne']
  have hre_le_norm : (orderParam2 θ).re ≤ ‖orderParam2 θ‖ := Complex.re_le_norm _
  have hsin_lb : ((Fintype.card V : ℝ) / 2) * (1 - ‖orderParam2 θ‖) ≤
      ∑ u : V, Real.Angle.sin (θ u) ^ 2 := by
    rw [hsum_sin_sq]
    have hcard_nonneg : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    nlinarith
  have hcs_g2 : (4 * ∑ u : V, g u) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 *
        (16 * (1 - μ) ^ 2 - 8 * ‖orderParam1 θ‖ ^ 2 * (1 - ‖orderParam2 θ‖)) := by
    have h1 : (4 * ∑ u : V, g u) ^ 2 = 16 * (∑ u : V, g u) ^ 2 := by ring
    rw [h1]
    have h2 : ‖orderParam1 θ‖ ^ 2 * (((Fintype.card V : ℝ) / 2) * (1 - ‖orderParam2 θ‖)) ≤
        ‖orderParam1 θ‖ ^ 2 * ∑ u : V, Real.Angle.sin (θ u) ^ 2 :=
      mul_le_mul_of_nonneg_left hsin_lb (sq_nonneg _)
    nlinarith
  have hsqrt_g : 4 * ∑ u : V, g u ≤
      (Fintype.card V : ℝ) *
        Real.sqrt (16 * (1 - μ) ^ 2 - 8 * ‖orderParam1 θ‖ ^ 2 * (1 - ‖orderParam2 θ‖)) := by
    have h := Real.le_sqrt_of_sq_le hcs_g2
    have hcard_nonneg : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcard_nonneg] at h
  have hcard_nonneg : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  calc -((Fintype.card V : ℝ) ^ 2 / 2) *
        Real.sqrt (16 * (1 - μ) ^ 2 - 8 * ‖orderParam1 θ‖ ^ 2 * (1 - ‖orderParam2 θ‖))
      = -((Fintype.card V : ℝ) / 2) * ((Fintype.card V : ℝ) *
          Real.sqrt (16 * (1 - μ) ^ 2 - 8 * ‖orderParam1 θ‖ ^ 2 * (1 - ‖orderParam2 θ‖))) := by
        ring
    _ ≤ -((Fintype.card V : ℝ) / 2) * (4 * ∑ u : V, g u) := by
        nlinarith
    _ = -((2 : ℝ) * (Fintype.card V : ℝ) * ∑ u : V, g u) := by ring
    _ ≤ ∑ u : V, ∑ v : V, (1 - loopAdjWeight G u v) * cFunc (θ u - θ v) := hsum_rows

/-- Quantitative inequality coupling `‖\rho_1‖`, `‖\rho_2‖`, and the connectivity bound `\mu`
at any local minimum of `kuramotoEnergy G`. -/
theorem main_rho1_rho2_bound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ : V → Real.Angle} (hmin : IsLocalMin (kuramotoEnergy G) θ)
    {μ : ℝ} (hμ : μ ≤ connectivity G) :
    1 - 2 * ‖orderParam1 θ‖ ^ 2 + ‖orderParam2 θ‖ ^ 2 ≤
      Real.sqrt (16 * (1 - μ) ^ 2 - 8 * ‖orderParam1 θ‖ ^ 2 * (1 - ‖orderParam2 θ‖)) := by
  classical
  obtain ⟨α, hα⟩ := exists_rotateConfig_orderParam1_eq_norm θ
  let θ' : V → Real.Angle := rotateConfig θ α
  have hmin' : IsLocalMin (kuramotoEnergy G) θ' := (isLocalMin_rotateConfig G θ α).mpr hmin
  have heq' : IsEquilibrium G θ' := isEquilibrium_of_isLocalMin G hmin'
  have hρ₁ : orderParam1 θ' = (‖orderParam1 θ'‖ : ℂ) := by
    simpa [θ', norm_orderParam1_rotateConfig] using hα
  have hlb := complement_c_sum_lb_of_orderParam1_real heq' hρ₁ hμ
  have hub := global_complement_c_sum_ub hmin'
  rw [← sum_one_sub_loopAdjWeight_cFunc_eq G θ'] at hub
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hhalf_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 / 2 := by positivity
  have hcomp : -((Fintype.card V : ℝ) ^ 2 / 2) *
      Real.sqrt (16 * (1 - μ) ^ 2 - 8 * ‖orderParam1 θ'‖ ^ 2 * (1 - ‖orderParam2 θ'‖)) ≤
      ((Fintype.card V : ℝ) ^ 2 / 2) *
        (-1 + 2 * ‖orderParam1 θ'‖ ^ 2 - ‖orderParam2 θ'‖ ^ 2) := hlb.trans hub
  have hdiv : -Real.sqrt (16 * (1 - μ) ^ 2 - 8 * ‖orderParam1 θ'‖ ^ 2 * (1 - ‖orderParam2 θ'‖)) ≤
      -1 + 2 * ‖orderParam1 θ'‖ ^ 2 - ‖orderParam2 θ'‖ ^ 2 := by
    nlinarith
  have hres : 1 - 2 * ‖orderParam1 θ'‖ ^ 2 + ‖orderParam2 θ'‖ ^ 2 ≤
      Real.sqrt (16 * (1 - μ) ^ 2 - 8 * ‖orderParam1 θ'‖ ^ 2 * (1 - ‖orderParam2 θ'‖)) := by
    linarith
  simpa [θ'] using hres

/-! ### Half-circle lemma and connectivity bound on `‖ρ₁‖` -/

private lemma abs_toReal_lt_pi_div_two_of_cos_pos {α : Real.Angle}
    (hcos : 0 < Real.Angle.cos α) : |α.toReal| < Real.pi / 2 := by
  rw [← Real.Angle.cos_toReal] at hcos
  have habs : |α.toReal| ≤ Real.pi := Real.Angle.abs_toReal_le_pi α
  by_contra hge
  push Not at hge
  have hcos_le : Real.cos |α.toReal| ≤ Real.cos (Real.pi / 2) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by positivity [Real.pi_pos], habs⟩ hge
  rw [Real.cos_pi_div_two, Real.cos_abs] at hcos_le
  linarith

/-- Half-circle lemma: an equilibrium configuration on a connected graph whose rotated phases
all have positive cosine must be fully synchronized. -/
theorem half_circle_lemma {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {θ : V → Real.Angle} (heq : IsEquilibrium G θ)
    (hpos : ∃ α : Real.Angle, ∀ v : V, 0 < Real.Angle.cos (rotateConfig θ α v)) :
    IsSynchronized θ := by
  obtain ⟨α, hα⟩ := hpos
  let ψ : V → Real.Angle := rotateConfig θ α
  have heq' : IsEquilibrium G ψ := (isEquilibrium_rotateConfig G θ α).mpr heq
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun v ↦ (ψ v).toReal) Finset.univ_nonempty
  have hrange : ∀ v : V, -(Real.pi / 2) < (ψ v).toReal ∧ (ψ v).toReal < Real.pi / 2 :=
    fun v ↦ abs_lt.mp (abs_toReal_lt_pi_div_two_of_cos_pos (hα v))
  have hwalk : ∀ {x y : V}, G.Walk x y → (ψ x).toReal = (ψ u).toReal →
      (ψ y).toReal = (ψ u).toReal := by
    intro x y p
    induction p with
    | nil => intro hx; exact hx
    | @cons x z y hadj _ ih =>
      intro hx
      have hterm_nonneg : ∀ w : V, 0 ≤ adjWeight G x w * Real.Angle.sin (ψ x - ψ w) := by
        intro w
        have hdiff_nonneg : 0 ≤ (ψ x).toReal - (ψ w).toReal := by
          linarith [hu_max w (Finset.mem_univ w)]
        have hdiff_le_pi : (ψ x).toReal - (ψ w).toReal ≤ Real.pi := by
          linarith [(hrange x).2, (hrange w).1]
        have hsin : Real.Angle.sin (ψ x - ψ w) = Real.sin ((ψ x).toReal - (ψ w).toReal) := by
          conv_lhs =>
            rw [← Real.Angle.coe_toReal (ψ x), ← Real.Angle.coe_toReal (ψ w),
              ← Real.Angle.coe_sub, Real.Angle.sin_coe]
        rw [hsin]
        exact mul_nonneg (adjWeight_nonneg G x w)
          (Real.sin_nonneg_of_nonneg_of_le_pi hdiff_nonneg hdiff_le_pi)
      have hsum_zero : ∑ w : V, adjWeight G x w * Real.Angle.sin (ψ x - ψ w) = 0 :=
        (isEquilibrium_def G ψ).mp heq' x
      have hzv_zero : adjWeight G x z * Real.Angle.sin (ψ x - ψ z) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm_nonneg w).mp hsum_zero z
          (Finset.mem_univ z)
      have hadj_one : adjWeight G x z = 1 := by simp [adjWeight_def, hadj]
      rw [hadj_one, one_mul] at hzv_zero
      have hsin_eq : Real.sin ((ψ x).toReal - (ψ z).toReal) = 0 := by
        conv_lhs =>
          rw [← Real.Angle.sin_coe, Real.Angle.coe_sub, Real.Angle.coe_toReal,
            Real.Angle.coe_toReal]
        exact hzv_zero
      have hz_eq_x : (ψ z).toReal = (ψ x).toReal := by
        have hdiff_nonneg : 0 ≤ (ψ x).toReal - (ψ z).toReal := by
          linarith [hu_max z (Finset.mem_univ z)]
        have hdiff_lt_pi : (ψ x).toReal - (ψ z).toReal < Real.pi := by
          linarith [(hrange x).2, (hrange z).1]
        by_contra hne
        have hdiff_pos : 0 < (ψ x).toReal - (ψ z).toReal := lt_of_le_of_ne hdiff_nonneg
          (fun h ↦ hne (by linarith))
        have hpos_sin := Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt_pi
        linarith
      exact ih (hz_eq_x.trans hx)
  have hsync_ψ : IsSynchronized ψ := by
    intro v w
    have hv := hwalk (hconn u v).some rfl
    have hw := hwalk (hconn u w).some rfl
    rw [← Real.Angle.coe_toReal (ψ v), ← Real.Angle.coe_toReal (ψ w), hv, hw]
  exact (isSynchronized_rotateConfig θ α).mp hsync_ψ

private lemma sum_adjWeight_cos_nonneg_of_stable {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ : V → Real.Angle}
    (h2 : IsSecondOrderStable G θ) (u : V) :
    0 ≤ ∑ v : V, adjWeight G u v * Real.Angle.cos (θ u - θ v) := by
  classical
  let F : V → ℂ := Pi.single u 1
  have hF := (isSecondOrderStable_def G θ).mp h2 F
  have hrow_u : ∑ v : V, adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖F u - F v‖ ^ 2 =
      ∑ v : V, adjWeight G u v * Real.Angle.cos (θ u - θ v) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : v = u
    · subst huv; simp
    · have hnorm : ‖F v - F u‖ ^ 2 = 1 := by simp [F, huv]
      have hnorm' : ‖F u - F v‖ ^ 2 = 1 := by
        simpa [norm_sub_rev] using hnorm
      rw [hnorm', mul_one]
  have hrow_ne : ∀ x : V, x ≠ u →
      ∑ v : V, adjWeight G x v * Real.Angle.cos (θ x - θ v) * ‖F x - F v‖ ^ 2 =
        adjWeight G u x * Real.Angle.cos (θ u - θ x) := by
    intro x hxu
    rw [Finset.sum_eq_single u]
    · have hnorm : ‖F x - F u‖ ^ 2 = 1 := by simp [F, hxu]
      rw [hnorm, mul_one, adjWeight_symm G x u, show θ x - θ u = -(θ u - θ x) by abel,
        Real.Angle.cos_neg]
    · intro v _ hvu
      have hFv : F v = 0 := Pi.single_eq_of_ne hvu 1
      have hFx : F x = 0 := Pi.single_eq_of_ne hxu 1
      simp [hFv, hFx]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hsplit : ∑ x : V, ∑ v : V, adjWeight G x v * Real.Angle.cos (θ x - θ v) * ‖F x - F v‖ ^ 2 =
      2 * ∑ v : V, adjWeight G u v * Real.Angle.cos (θ u - θ v) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), hrow_u]
    have hrest : ∑ x ∈ Finset.univ.erase u,
        ∑ v : V, adjWeight G x v * Real.Angle.cos (θ x - θ v) * ‖F x - F v‖ ^ 2 =
        ∑ x ∈ Finset.univ.erase u, adjWeight G u x * Real.Angle.cos (θ u - θ x) :=
      Finset.sum_congr rfl fun x hx ↦ hrow_ne x (Finset.ne_of_mem_erase hx)
    rw [hrest, ← Finset.add_sum_erase Finset.univ
        (fun x ↦ adjWeight G u x * Real.Angle.cos (θ u - θ x)) (Finset.mem_univ u)]
    simp only [adjWeight_self, zero_mul, zero_add]
    ring
  rw [hsplit] at hF
  linarith

private lemma loopAdj_phaseVec_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ : V → Real.Angle}
    (heq : IsEquilibrium G θ) (u : V) :
    ((Fintype.card V : ℝ)⁻¹ : ℂ) * ∑ v : V, ((loopAdjWeight G u v : ℝ) : ℂ) * phaseVec (θ v) =
      (((Fintype.card V : ℝ)⁻¹ * ∑ v : V, loopAdjWeight G u v * Real.Angle.cos (θ u - θ v) : ℝ) :
        ℂ) * phaseVec (θ u) := by
  have hfac : ∀ v : V,
      ((loopAdjWeight G u v : ℝ) : ℂ) * phaseVec (θ v) =
        phaseVec (θ u) * (((loopAdjWeight G u v : ℝ) : ℂ) * phaseVec (θ v - θ u)) := by
    intro v
    rw [mul_left_comm, ← phaseVec_add]
    congr 2
    abel
  simp_rw [hfac, ← Finset.mul_sum]
  have hsum : ∑ v : V, ((loopAdjWeight G u v : ℝ) : ℂ) * phaseVec (θ v - θ u) =
      ((∑ v : V, loopAdjWeight G u v * Real.Angle.cos (θ u - θ v) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.re_sum, Complex.ofReal_re]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [phaseVec_def]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, zero_mul, sub_zero]
      rw [show θ v - θ u = -(θ u - θ v) by abel, Real.Angle.cos_neg]
      ring
    · rw [Complex.im_sum, Complex.ofReal_im]
      have him : ∀ v : V,
          (((loopAdjWeight G u v : ℝ) : ℂ) * phaseVec (θ v - θ u)).im =
            -(loopAdjWeight G u v * Real.Angle.sin (θ u - θ v)) := by
        intro v
        rw [phaseVec_def]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, Complex.I_re, Complex.I_im]
        rw [show θ v - θ u = -(θ u - θ v) by abel, Real.Angle.sin_neg]
        ring
      simp_rw [him, Finset.sum_neg_distrib, sum_loopAdjWeight_sin_eq_zero heq u, neg_zero]
  rw [hsum]
  push_cast
  ring

/-- Every nontrivial local minimum on a connected graph satisfies
`‖\rho_1(\theta)‖ \le 1 - \mu(G)`. -/
theorem rho1_connectivity_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {θ : V → Real.Angle} (hmin : IsLocalMin (kuramotoEnergy G) θ)
    (hnonsync : ¬ IsSynchronized θ) :
    ‖orderParam1 θ‖ ≤ 1 - connectivity G := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨α, hα⟩ := exists_rotateConfig_orderParam1_eq_norm θ
  let θ' : V → Real.Angle := rotateConfig θ α
  have hmin' : IsLocalMin (kuramotoEnergy G) θ' := (isLocalMin_rotateConfig G θ α).mpr hmin
  have heq' : IsEquilibrium G θ' := isEquilibrium_of_isLocalMin G hmin'
  have h2' : IsSecondOrderStable G θ' := isSecondOrderStable_of_isLocalMin G hmin'
  have hρ₁ : orderParam1 θ' = (‖orderParam1 θ‖ : ℂ) := hα
  have : Nonempty V := hconn.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hpos_cos : ∀ u : V, 0 < Real.Angle.cos (θ' u) := by
    intro u
    let r_u : ℝ := (Fintype.card V : ℝ)⁻¹ *
      ∑ v : V, loopAdjWeight G u v * Real.Angle.cos (θ' u - θ' v)
    have hr_pos : 0 < r_u := by
      have hsum_eq : ∑ v : V, loopAdjWeight G u v * Real.Angle.cos (θ' u - θ' v) =
          1 + ∑ v : V, adjWeight G u v * Real.Angle.cos (θ' u - θ' v) := by
        have hpt : ∀ v : V,
            loopAdjWeight G u v * Real.Angle.cos (θ' u - θ' v) =
              (if v = u then 1 else 0) + adjWeight G u v * Real.Angle.cos (θ' u - θ' v) := by
          intro v
          by_cases huv : v = u
          · subst huv; simp
          · simp [loopAdjWeight_eq_adjWeight_of_ne G (Ne.symm huv), huv]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hnonneg := sum_adjWeight_cos_nonneg_of_stable h2' u
      have hpos_sum : 0 < ∑ v : V, loopAdjWeight G u v * Real.Angle.cos (θ' u - θ' v) := by
        linarith
      exact mul_pos (inv_pos.mpr hcard_pos) hpos_sum
    have hdiff : orderParam1 θ' - (r_u : ℂ) * phaseVec (θ' u) =
        ((Fintype.card V : ℝ)⁻¹ : ℂ) *
          ∑ v : V, ((1 - loopAdjWeight G u v : ℝ) : ℂ) * phaseVec (θ' v) := by
      rw [← loopAdj_phaseVec_sum_eq heq' u, orderParam1_def, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      push_cast
      ring
    have hnorm_le : ‖orderParam1 θ' - (r_u : ℂ) * phaseVec (θ' u)‖ ≤ 1 - connectivity G := by
      rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
      calc (Fintype.card V : ℝ)⁻¹ *
            ‖∑ v : V, ((1 - loopAdjWeight G u v : ℝ) : ℂ) * phaseVec (θ' v)‖
          ≤ (Fintype.card V : ℝ)⁻¹ *
            ∑ v : V, ‖((1 - loopAdjWeight G u v : ℝ) : ℂ) * phaseVec (θ' v)‖ := by
            gcongr
            exact norm_sum_le _ _
        _ = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (1 - loopAdjWeight G u v) := by
            congr 1
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [norm_mul, Complex.norm_real, norm_phaseVec, mul_one,
              Real.norm_of_nonneg (one_sub_loopAdjWeight_nonneg G u v)]
        _ ≤ (Fintype.card V : ℝ)⁻¹ * ((1 - connectivity G) * (Fintype.card V : ℝ)) := by
            gcongr
            exact sum_one_sub_loopAdjWeight_le G le_rfl u
        _ = 1 - connectivity G := by field_simp [hcard_pos.ne']
    have hre_eq : (orderParam1 θ' - (r_u : ℂ) * phaseVec (θ' u)).re =
        ‖orderParam1 θ‖ - r_u * Real.Angle.cos (θ' u) := by
      rw [hρ₁, phaseVec_def]
      simp [Complex.ofReal_re, Complex.ofReal_im]
    have hre_le : ‖orderParam1 θ‖ - r_u * Real.Angle.cos (θ' u) ≤ 1 - connectivity G := by
      rw [← hre_eq]
      exact (Complex.re_le_norm _).trans hnorm_le
    have hprod_pos : 0 < r_u * Real.Angle.cos (θ' u) := by linarith
    exact (mul_pos_iff_of_pos_left hr_pos).mp hprod_pos
  exact hnonsync (half_circle_lemma hconn (isEquilibrium_of_isLocalMin G hmin) ⟨α, hpos_cos⟩)

/-! ### Uniform smallness of `‖ρ₁‖` and `‖ρ₂‖` near connectivity `3 / 4` -/

/-- For every `\varepsilon > 0`, there exists `\eta > 0` such that every nontrivial local minimum
with connectivity `\mu(G) \ge 3/4 - \eta` satisfies `‖\rho_1‖ \le \varepsilon` and
`‖\rho_2‖ \le \varepsilon`. -/
theorem rho1_rho2_ub_main.{u} (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (θ : V → Real.Angle), 3 / 4 - η ≤ connectivity G → IsLocalMin (kuramotoEnergy G) θ →
        ¬ IsSynchronized θ → ‖orderParam1 θ‖ ≤ ε ∧ ‖orderParam2 θ‖ ≤ ε := by
  refine ⟨min (1 / 12) (ε ^ 2 / 15), by positivity, ?_⟩
  intro V _ G _ θ hμ hmin hnonsync
  set η : ℝ := min (1 / 12) (ε ^ 2 / 15)
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 / 12 := min_le_left _ _
  have hη_le2 : η ≤ ε ^ 2 / 15 := min_le_right _ _
  have hconn_gt : (1 / 2 : ℝ) < connectivity G := by linarith
  have hconn : G.Connected := connected_of_half_lt_connectivity G hconn_gt
  have : Nonempty V := hconn.nonempty
  let μ : ℝ := 3 / 4 - η
  have hμ' : μ ≤ connectivity G := hμ
  set x : ℝ := ‖orderParam1 θ‖
  set y : ℝ := ‖orderParam2 θ‖
  have hx_nonneg : 0 ≤ x := norm_nonneg _
  have hy_nonneg : 0 ≤ y := norm_nonneg _
  have hy_le_one : y ≤ 1 := norm_orderParam2_le_one θ
  have hx_le_η : x ≤ 1 / 4 + η := by
    have h1 := rho1_connectivity_bound hconn hmin hnonsync
    change x ≤ 1 - connectivity G at h1
    dsimp [μ] at hμ'
    linarith
  have hx_le_third : x ≤ 1 / 3 := by linarith
  have hx_sq_le : x ^ 2 ≤ 1 / 9 := by nlinarith
  have hpos_lhs : 0 < 1 - 2 * x ^ 2 + y ^ 2 := by nlinarith
  have hbound := main_rho1_rho2_bound hmin hμ'
  change 1 - 2 * x ^ 2 + y ^ 2 ≤ Real.sqrt (16 * (1 - μ) ^ 2 - 8 * x ^ 2 * (1 - y)) at hbound
  have hsq_bound : (1 - 2 * x ^ 2 + y ^ 2) ^ 2 ≤
      16 * (1 - μ) ^ 2 - 8 * x ^ 2 * (1 - y) := by
    have hsqrt_pos : 0 < Real.sqrt (16 * (1 - μ) ^ 2 - 8 * x ^ 2 * (1 - y)) :=
      lt_of_lt_of_le hpos_lhs hbound
    have hrad_pos : 0 < 16 * (1 - μ) ^ 2 - 8 * x ^ 2 * (1 - y) := by
      by_contra hle
      push Not at hle
      rw [Real.sqrt_eq_zero_of_nonpos hle] at hsqrt_pos
      exact lt_irrefl 0 hsqrt_pos
    have hsq := pow_le_pow_left₀ hpos_lhs.le hbound 2
    rwa [Real.sq_sqrt hrad_pos.le] at hsq
  have h1μ_sq : 16 * (1 - μ) ^ 2 = 1 + 8 * η + 16 * η ^ 2 := by
    dsimp [μ]
    ring
  rw [h1μ_sq] at hsq_bound
  have hpoly : 0 ≤ 8 * η + 16 * η ^ 2 + x ^ 2 * (8 * y - 4) + y ^ 2 * (4 * x ^ 2 - 2) -
      4 * x ^ 4 - y ^ 4 := by
    nlinarith
  have h8y : 8 * y ≤ 2 + 8 * y ^ 2 := by nlinarith [sq_nonneg (1 - 2 * y)]
  have hstep1 : x ^ 2 * (8 * y - 4) ≤ x ^ 2 * (8 * y ^ 2 - 2) := by
    have : 8 * y - 4 ≤ 8 * y ^ 2 - 2 := by linarith
    exact mul_le_mul_of_nonneg_left this (sq_nonneg x)
  have hstep2 : x ^ 2 * (8 * y ^ 2 - 2) + y ^ 2 * (4 * x ^ 2 - 2) =
      -2 * x ^ 2 + (12 * x ^ 2 - 2) * y ^ 2 := by ring
  have hstep3 : (12 * x ^ 2 - 2) * y ^ 2 ≤ -(2 / 3 : ℝ) * y ^ 2 := by
    have : 12 * x ^ 2 - 2 ≤ -(2 / 3 : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg y)
  have hquad : 2 * x ^ 2 + (2 / 3 : ℝ) * y ^ 2 ≤ 8 * η + 16 * η ^ 2 := by
    have hx4 : 0 ≤ 4 * x ^ 4 := by positivity
    have hy4 : 0 ≤ y ^ 4 := by positivity
    linarith
  have hη_quad : 8 * η + 16 * η ^ 2 ≤ 10 * η := by nlinarith
  have hcomb : 2 * x ^ 2 + (2 / 3 : ℝ) * y ^ 2 ≤ 10 * η := hquad.trans hη_quad
  have hx_sq_ub : x ^ 2 ≤ ε ^ 2 := by
    have h2y : 0 ≤ (2 / 3 : ℝ) * y ^ 2 := by positivity
    linarith
  have hy_sq_ub : y ^ 2 ≤ ε ^ 2 := by
    have h2x : 0 ≤ 2 * x ^ 2 := by positivity
    linarith
  exact ⟨(sq_le_sq₀ hx_nonneg hε.le).mp hx_sq_ub, (sq_le_sq₀ hy_nonneg hε.le).mp hy_sq_ub⟩

end Papers.arxiv_2608_20010
