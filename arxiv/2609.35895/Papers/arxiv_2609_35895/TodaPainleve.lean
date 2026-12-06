module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahouton Norbert Hounkonnou, "Generalized
   Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V
   Connections", arXiv:2609.35895 (v1), https://arxiv.org/abs/2609.35895. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2609_35895.TodaDeformation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Equivalent Painlevé V Parametrization and Bidirectional Bäcklund Equivalence

Formalization of Sections 7.3–7.4 of Hounkonnou
(`arXiv:2609.35895v1`): the second Painlevé V parametrization of `\beta_n` in `z^2 = \mu`,
higher-order smoothness of `(\beta_n, \gamma_n)`, the concrete solution `y_n^{\mathrm{II}}(z)`
constructed from `\gamma_n(z^2)` for `n \ge 1`, and the bidirectional Bäcklund equivalence with
the `t = \mu` Painlevé V representation.

## Main declarations

* `Papers.«arxiv-2609.35895».betaFromPainleveSecond`,
  `Papers.«arxiv-2609.35895».painleveSecondToFirst`,
  `Papers.«arxiv-2609.35895».painleveSecond_toda_laguerreFreud`,
  `Papers.«arxiv-2609.35895».painleveSecond_equiv_painleveFirst`:
  second Painlevé V parametrization in `z^2 = \mu` and forward Bäcklund transformation.
* `Papers.«arxiv-2609.35895».contDiffAt_gammaCoeff`,
  `Papers.«arxiv-2609.35895».contDiffAt_betaCoeff`,
  `Papers.«arxiv-2609.35895».painleveSecondSol`,
  `Papers.«arxiv-2609.35895».painleveSecondSol_isPainleveV`,
  `Papers.«arxiv-2609.35895».betaCoeff_eq_painleveSecond`,
  `Papers.«arxiv-2609.35895».painleveSecondToFirst_painleveSecondSol`:
  concrete solution `y_n^{\mathrm{II}}(z)` from `\gamma_n(z^2)` (`n \ge 1`) and link to
  `\beta_n(z^2)` and `y_n^{\mathrm{I}}(z^2)`.
* `Papers.«arxiv-2609.35895».painleveFirstToSecond`,
  `Papers.«arxiv-2609.35895».painleveFirst_equiv_painleveSecond`:
  converse Bäcklund transformation from `\mathrm{P_V}(0, -(n+1)^2/2, 2, 0)` to
  `\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)`.

## Source correspondence

`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`
(`arXiv:2609.35895v1`):
Section 7, Eq. (87),
Eq. (88), Eq. (89).
-/

public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2609_35895

/-! ### Equivalent Painlevé V parametrization in `z^2 = \mu` and Bäcklund equivalence -/

/-- Recovery of `\beta_n(\mu)` in the second Painlevé V parametrization (`z^2 = \mu`,
Eq. (89)). -/
@[expose] def betaFromPainleveSecond (n : ℕ) (y : ℝ → ℝ) (z : ℝ) : ℝ :=
  ((n : ℝ) + 7 * (n : ℝ) * (y z) ^ 2 - (n : ℝ) * (y z) ^ 3 - 2 * z * deriv y z -
      y z * (7 * (n : ℝ) + 2 * z * deriv y z)) /
    (8 * y z * (y z - 1))

theorem betaFromPainleveSecond_def (n : ℕ) (y : ℝ → ℝ) (z : ℝ) :
    betaFromPainleveSecond n y z =
      ((n : ℝ) + 7 * (n : ℝ) * (y z) ^ 2 - (n : ℝ) * (y z) ^ 3 - 2 * z * deriv y z -
          y z * (7 * (n : ℝ) + 2 * z * deriv y z)) /
        (8 * y z * (y z - 1)) :=
  rfl

/-- Associated subdiagonal coefficient `\gamma_n(t) = -4 t y(\sqrt{t}) / (y(\sqrt{t}) - 1)^2`
in the second Painlevé V parametrization. -/
@[expose] def gammaFromPainleveSecond (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -4 * t * y (Real.sqrt t) / (y (Real.sqrt t) - 1) ^ 2

/-- Associated shifted subdiagonal coefficient `\gamma_{n+1}(t)` in the second Painlevé V
parametrization. -/
@[expose] def gammaSuccFromPainleveSecond (n : ℕ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  t - ((n : ℝ) * ((y (Real.sqrt t)) ^ 2 - 1) + 2 * Real.sqrt t * deriv y (Real.sqrt t)) ^ 2 /
    (64 * (y (Real.sqrt t)) ^ 2)

/-- Associated subdiagonal partner `\beta_{n-1}(t)` determined by
Eq. (82). -/
@[expose] def betaPredFromPainleveSecond (n : ℕ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * (n : ℝ) / gammaFromPainleveSecond y t - betaFromPainleveSecond n y (Real.sqrt t) + (n : ℝ) - 1

/-- Explicit rational Bäcklund / quadratic map sending a solution `y(z)` of
`\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)` to a solution `y_1(t)` (`t = z^2`) of
`\mathrm{P_V}(0, -(n+1)^2/2, 2, 0)`. -/
@[expose] def painleveSecondToFirst (n : ℕ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - 64 * t * (y (Real.sqrt t)) ^ 2 /
    ((n : ℝ) * ((y (Real.sqrt t)) ^ 2 - 1) + 2 * Real.sqrt t * deriv y (Real.sqrt t)) ^ 2

theorem painleveSecondToFirst_def (n : ℕ) (y : ℝ → ℝ) (t : ℝ) :
    painleveSecondToFirst n y t =
      1 - 64 * t * (y (Real.sqrt t)) ^ 2 /
        ((n : ℝ) * ((y (Real.sqrt t)) ^ 2 - 1) + 2 * Real.sqrt t * deriv y (Real.sqrt t)) ^ 2 :=
  rfl

private lemma contDiffAt_two_deriv_diff {f : ℝ → ℝ} {z : ℝ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ (deriv f) z := by
  have h1 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hd1 : ContDiffAt ℝ 1 (deriv f) z := by
    have h := hf.fderiv_right (m := 1) (by norm_num)
    exact h.clm_apply contDiffAt_const
  exact ⟨h1, hd1.differentiableAt (by norm_num)⟩

private lemma hasDerivAt_comp_sqrt {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t ↦ f (Real.sqrt t)) (deriv f z / (2 * z)) (z ^ 2) := by
  have ht0 : z ^ 2 ≠ 0 := (sq_pos_of_pos hz).ne'
  have hsq : Real.sqrt (z ^ 2) = z := Real.sqrt_sq hz.le
  have hf' : DifferentiableAt ℝ f (Real.sqrt (z ^ 2)) := by rwa [hsq]
  have hc : HasDerivAt (fun t ↦ f (Real.sqrt t)) (deriv f z * (2 * z)⁻¹) (z ^ 2) := by
    simpa [Function.comp_def, hsq] using hf'.hasDerivAt.comp (z ^ 2) (Real.hasDerivAt_sqrt ht0)
  rwa [div_eq_mul_inv]

private lemma differentiableAt_gammaSuccFromPainleveSecond {n : ℕ} {y : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hy : ContDiffAt ℝ 2 y (Real.sqrt t))
    (hy' : ContDiffAt ℝ 2 (deriv y) (Real.sqrt t)) (hy0 : y (Real.sqrt t) ≠ 0) :
    DifferentiableAt ℝ (gammaSuccFromPainleveSecond n y) t := by
  have hw : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  obtain ⟨hyd, _⟩ := contDiffAt_two_deriv_diff hy
  obtain ⟨hy'd, _⟩ := contDiffAt_two_deriv_diff hy'
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hysq : DifferentiableAt ℝ (fun s ↦ y (Real.sqrt s)) t := by
    have h := hasDerivAt_comp_sqrt hw hyd
    rw [hsq] at h
    exact h.differentiableAt
  have hy'sq : DifferentiableAt ℝ (fun s ↦ deriv y (Real.sqrt s)) t := by
    have h := hasDerivAt_comp_sqrt hw hy'd
    rw [hsq] at h
    exact h.differentiableAt
  have hsqrt_d : DifferentiableAt ℝ Real.sqrt t := (Real.hasDerivAt_sqrt ht.ne').differentiableAt
  have hW_sq : DifferentiableAt ℝ
      (fun s ↦ ((n : ℝ) * (y (Real.sqrt s) ^ 2 - 1) +
        2 * Real.sqrt s * deriv y (Real.sqrt s)) ^ 2) t :=
    (((differentiableAt_const (n : ℝ)).mul ((hysq.pow 2).sub (differentiableAt_const 1))).add
      (((differentiableAt_const 2).mul hsqrt_d).mul hy'sq)).pow 2
  exact differentiableAt_id.sub
    (hW_sq.div ((differentiableAt_const 64).mul (hysq.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)))

private lemma gammaSuccFromPainleveSecond_lf2 {n : ℕ} {y : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hy0 : y z ≠ 0) (hy1 : y z ≠ 1) :
    (gammaSuccFromPainleveSecond n y (z ^ 2) - z ^ 2) *
        (gammaFromPainleveSecond y (z ^ 2) - z ^ 2) =
      z ^ 2 * (betaFromPainleveSecond n y z - (n : ℝ)) ^ 2 := by
  have hsq : Real.sqrt (z ^ 2) = z := Real.sqrt_sq hz.le
  have hy1_sub : y z - 1 ≠ 0 := sub_ne_zero.mpr hy1
  simp only [gammaSuccFromPainleveSecond, gammaFromPainleveSecond, betaFromPainleveSecond, hsq]
  field_simp [hy0, hy1_sub]
  ring

private lemma hasDerivAt_betaFromPainleveSecond {n : ℕ} {y : ℝ → ℝ} {z : ℝ}
    (hy : ContDiffAt ℝ 2 y z) (hy0 : y z ≠ 0) (hy1 : y z ≠ 1) :
    HasDerivAt (fun w ↦ betaFromPainleveSecond n y w)
      ((((14 * (n : ℝ) * y z - 3 * (n : ℝ) * y z ^ 2) * deriv y z -
          (2 * deriv y z + 2 * z * deriv (deriv y) z) -
          (deriv y z * (7 * (n : ℝ) + 2 * z * deriv y z) +
            y z * (2 * deriv y z + 2 * z * deriv (deriv y) z))) * (8 * y z * (y z - 1)) -
        ((n : ℝ) + 7 * (n : ℝ) * y z ^ 2 - (n : ℝ) * y z ^ 3 - 2 * z * deriv y z -
          y z * (7 * (n : ℝ) + 2 * z * deriv y z)) *
          (8 * deriv y z * (y z - 1) + 8 * y z * deriv y z)) /
        (8 * y z * (y z - 1)) ^ 2) z := by
  obtain ⟨hyd, hy'd⟩ := contDiffAt_two_deriv_diff hy
  have hy1_sub : y z - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hnum_hd : HasDerivAt
      (fun w ↦ (n : ℝ) + 7 * (n : ℝ) * y w ^ 2 - (n : ℝ) * y w ^ 3 - 2 * w * deriv y w -
        y w * (7 * (n : ℝ) + 2 * w * deriv y w))
      ((14 * (n : ℝ) * y z - 3 * (n : ℝ) * y z ^ 2) * deriv y z -
        (2 * deriv y z + 2 * z * deriv (deriv y) z) -
        (deriv y z * (7 * (n : ℝ) + 2 * z * deriv y z) +
          y z * (2 * deriv y z + 2 * z * deriv (deriv y) z))) z := by
    have hp2 := hyd.hasDerivAt.pow 2
    have hp3 := hyd.hasDerivAt.pow 3
    have h2w := ((hasDerivAt_const z (2 : ℝ)).mul (hasDerivAt_id z)).mul hy'd.hasDerivAt
    have hlin := (hasDerivAt_const z (7 * (n : ℝ))).add h2w
    have hprod := hyd.hasDerivAt.mul hlin
    have htot := ((((hasDerivAt_const z (n : ℝ)).add
      ((hasDerivAt_const z (7 * (n : ℝ))).mul hp2)).sub
      ((hasDerivAt_const z (n : ℝ)).mul hp3)).sub h2w).sub hprod
    convert htot using 1
    · ext w
      simp
    · norm_num
      ring
  have hden_hd : HasDerivAt (fun w ↦ 8 * y w * (y w - 1))
      (8 * deriv y z * (y z - 1) + 8 * y z * deriv y z) z := by
    have h : HasDerivAt (fun w ↦ 8 * y w * (y w - 1))
        ((0 * y z + 8 * deriv y z) * (y z - 1) + (8 * y z) * (deriv y z - 0)) z :=
      ((hasDerivAt_const z (8 : ℝ)).mul hyd.hasDerivAt).mul
        (hyd.hasDerivAt.sub (hasDerivAt_const z (1 : ℝ)))
    convert h using 2
    · simp
    · ring
  exact hnum_hd.div hden_hd (mul_ne_zero (mul_ne_zero (by norm_num) hy0) hy1_sub)

/-- Along any solution `y(z)` of `\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)` (`z > 0`), the
associated coefficients `\beta(t) = \beta_n(\sqrt{t})`, `\gamma_n(t)`, and `\gamma_{n+1}(t)`
satisfy the full Toda–Laguerre–Freud differential system at `\mu = z^2`. -/
theorem painleveSecond_toda_laguerreFreud {n : ℕ} {y : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hy : ContDiffAt ℝ 2 y z)
    (hy0 : y z ≠ 0) (hy1 : y z ≠ 1)
    (hpv : IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) y z) :
    let μ := z ^ 2
    let β := fun t ↦ betaFromPainleveSecond n y (Real.sqrt t)
    let β_pred := betaPredFromPainleveSecond n y
    let γ := gammaFromPainleveSecond y
    let γ_succ := gammaSuccFromPainleveSecond n y
    (γ_succ μ - μ) * (γ μ - μ) = μ * (β μ - (n : ℝ)) ^ 2 ∧
    (1 ≤ n → γ μ = μ * (n : ℝ) / (β μ + β_pred μ - (n : ℝ) + 1)) ∧
    μ * deriv β μ = γ_succ μ - γ μ ∧
    μ * deriv γ μ = γ μ * (β μ - β_pred μ) ∧
    μ * deriv γ_succ μ = (-2 * β μ + (n : ℝ)) * γ_succ μ + μ * ((n : ℝ) + 1) := by
  intro μ β β_pred γ γ_succ
  obtain ⟨hyd, hy'd⟩ := contDiffAt_two_deriv_diff hy
  have hsq : Real.sqrt μ = z := Real.sqrt_sq hz.le
  have hμ : 0 < μ := sq_pos_of_pos hz
  have hy1_sub : y z - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hγ_ne : γ μ ≠ 0 := by
    simp only [γ, gammaFromPainleveSecond, hsq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hμ.ne') hy0)
      (pow_ne_zero 2 hy1_sub)
  have hlf2 : (γ_succ μ - μ) * (γ μ - μ) = μ * (β μ - (n : ℝ)) ^ 2 := by
    simpa [β, betaFromPainleveSecond, hsq] using gammaSuccFromPainleveSecond_lf2 hz hy0 hy1
  have hlf1 : 1 ≤ n → γ μ = μ * (n : ℝ) / (β μ + β_pred μ - (n : ℝ) + 1) := by
    intro hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : μ * (n : ℝ) / γ μ ≠ 0 := div_ne_zero (mul_ne_zero hμ.ne' hn_ne) hγ_ne
    have hsum : β μ + β_pred μ - (n : ℝ) + 1 = μ * (n : ℝ) / γ μ := by
      simp only [β, β_pred, betaPredFromPainleveSecond, hsq]
      ring
    rw [hsum]
    field_simp [hγ_ne, hn_ne, hμ.ne']
  let b_w : ℝ → ℝ := fun w ↦ betaFromPainleveSecond n y w
  have hb_w_hd := hasDerivAt_betaFromPainleveSecond (n := n) hy hy0 hy1
  have hβ_deriv : deriv β μ = deriv b_w z / (2 * z) :=
    (hasDerivAt_comp_sqrt hz hb_w_hd.differentiableAt).deriv
  have htoda_b : μ * deriv β μ = γ_succ μ - γ μ := by
    rw [hβ_deriv, hb_w_hd.deriv]
    simp only [μ, γ_succ, gammaSuccFromPainleveSecond, γ, gammaFromPainleveSecond, hsq]
    rw [isPainleveV_def] at hpv
    rw [hpv]
    field_simp [hz.ne', hy0, hy1_sub]
    ring
  have hγ_hd : HasDerivAt γ
      (((-4 * 1 * y z + -4 * μ * (deriv y z / (2 * z))) * (y z - 1) ^ 2 -
        (-4 * μ * y z) * (2 * (y z - 1) * (deriv y z / (2 * z)))) /
        (y z - 1) ^ 4) μ := by
    have hysq := hasDerivAt_comp_sqrt hz hyd
    have h4t : HasDerivAt (fun t ↦ -4 * t) (-4 * 1) μ :=
      (hasDerivAt_id μ).const_mul (-4 : ℝ)
    have hnum : HasDerivAt (fun t ↦ -4 * t * y (Real.sqrt t))
        ((-4 * 1) * y z + (-4 * μ) * (deriv y z / (2 * z))) μ := by
      have h0 := h4t.mul hysq
      convert h0 using 1
      simp [hsq]
    have hden : HasDerivAt (fun t ↦ (y (Real.sqrt t) - 1) ^ 2)
        (2 * (y z - 1) * (deriv y z / (2 * z))) μ := by
      refine ((hysq.sub_const (1 : ℝ)).pow 2).congr_deriv ?_
      rw [Real.sqrt_sq hz.le]
      norm_num
    have hd := hnum.div hden (by rw [hsq]; exact pow_ne_zero 2 hy1_sub)
    exact hd.congr_deriv (by rw [hsq]; ring)
  have htoda_g : μ * deriv γ μ = γ μ * (β μ - β_pred μ) := by
    rw [hγ_hd.deriv]
    simp only [μ, β_pred, betaPredFromPainleveSecond, γ, gammaFromPainleveSecond,
      β, betaFromPainleveSecond, hsq]
    field_simp [hz.ne', hy0, hy1_sub]
    ring
  let W : ℝ → ℝ := fun w ↦ (n : ℝ) * (y w ^ 2 - 1) + 2 * w * deriv y w
  have hW_hd : HasDerivAt W
      (2 * (n : ℝ) * y z * deriv y z + 2 * deriv y z + 2 * z * deriv (deriv y) z) z := by
    have h1 := ((hyd.hasDerivAt.pow 2).sub_const (1 : ℝ)).const_mul (n : ℝ)
    have h2 := ((hasDerivAt_id z).const_mul (2 : ℝ)).mul hy'd.hasDerivAt
    refine (h1.add h2).congr_deriv ?_
    norm_num
    ring
  have hW_sqrt := hasDerivAt_comp_sqrt hz hW_hd.differentiableAt
  rw [hW_hd.deriv] at hW_sqrt
  have hy_sqrt := hasDerivAt_comp_sqrt hz hyd
  have hγ_succ_hd : HasDerivAt γ_succ
      (1 - (2 * W z * ((2 * (n : ℝ) * y z * deriv y z + 2 * deriv y z +
          2 * z * deriv (deriv y) z) / (2 * z)) * (64 * y z ^ 2) -
        W z ^ 2 * (64 * (2 * y z * (deriv y z / (2 * z))))) / (64 * y z ^ 2) ^ 2) μ := by
    have hnum : HasDerivAt (fun t ↦ W (Real.sqrt t) ^ 2)
        (2 * W z * ((2 * (n : ℝ) * y z * deriv y z + 2 * deriv y z +
          2 * z * deriv (deriv y) z) / (2 * z))) μ := by
      have h0 := hW_sqrt.pow 2
      convert h0 using 1
      simp [Real.sqrt_sq hz.le]
    have hden : HasDerivAt (fun t ↦ 64 * y (Real.sqrt t) ^ 2)
        (64 * (2 * y z * (deriv y z / (2 * z)))) μ := by
      have h0 := (hasDerivAt_const μ (64 : ℝ)).mul (hy_sqrt.pow 2)
      convert h0 using 1
      simp [Real.sqrt_sq hz.le]
    have hq := hnum.div hden (by rw [hsq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))
    exact ((hasDerivAt_id μ).sub hq).congr_deriv (by simp [W, hsq])
  have htoda_g_succ : μ * deriv γ_succ μ = (-2 * β μ + (n : ℝ)) * γ_succ μ + μ * ((n : ℝ) + 1) := by
    rw [hγ_succ_hd.deriv]
    simp only [μ, γ_succ, gammaSuccFromPainleveSecond, β, betaFromPainleveSecond, hsq, W]
    rw [isPainleveV_def] at hpv
    rw [hpv]
    field_simp [hz.ne', hy0, hy1_sub]
    ring
  exact ⟨hlf2, hlf1, htoda_b, htoda_g, htoda_g_succ⟩

/-- Equivalence of the two Painlevé V representations (Sections 7.3–7.4):
if `y(z)` solves `\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)` near `z > 0`, then
`y_1(t) = 1 - 64 t y(\sqrt{t})^2 / (n (y(\sqrt{t})^2 - 1) + 2 \sqrt{t} y'(\sqrt{t}))^2`
solves `\mathrm{P_V}(0, -(n+1)^2/2, 2, 0)` at `\mu = z^2` and reproduces the exact same
`\beta_n(\mu)` via Eq. (85). -/
theorem painleveSecond_equiv_painleveFirst {n : ℕ} {y : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hy : ContDiffAt ℝ 3 y z)
    (hy0 : y z ≠ 0) (hy1 : y z ≠ 1)
    (hW_ne : (n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z ≠ 0)
    (hW_nondeg : ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 ≠ 64 * z ^ 2 * y z ^ 2)
    (hpv : ∀ᶠ w in 𝓝 z, IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) y w) :
    let μ := z ^ 2
    let y₁ := painleveSecondToFirst n y
    y₁ μ ≠ 0 ∧ y₁ μ ≠ 1 ∧
    DifferentiableAt ℝ y₁ μ ∧ DifferentiableAt ℝ (deriv y₁) μ ∧
    IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 y₁ μ ∧
    betaFromPainleveSecond n y z =
      ((n + 1 : ℝ) - (3 * (n : ℝ) + 1) * y₁ μ + 2 * (n : ℝ) * (y₁ μ) ^ 2 + μ * deriv y₁ μ) /
        (2 * y₁ μ * (y₁ μ - 1)) := by
  intro μ y₁
  have hsq : Real.sqrt μ = z := Real.sqrt_sq hz.le
  have hμ : 0 < μ := sq_pos_of_pos hz
  have hy1_sub : y z - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hy₁_ne_one : y₁ μ ≠ 1 := by
    simp only [y₁, painleveSecondToFirst, hsq, μ, ne_eq, sub_eq_self]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hμ.ne') (pow_ne_zero 2 hy0))
      (pow_ne_zero 2 hW_ne)
  have hy₁_ne_zero : y₁ μ ≠ 0 := by
    simp only [y₁, painleveSecondToFirst, hsq, μ]
    intro h0
    have heq : 64 * z ^ 2 * y z ^ 2 / ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hW_ne)] at heq
    exact hW_nondeg heq.symm
  have hy_c2_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 y w :=
    (hy.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by norm_num)
  have hd1_c2 : ContDiffAt ℝ 2 (deriv y) z :=
    (hy.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hy'_c2_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 (deriv y) w :=
    hd1_c2.eventually (by norm_num)
  have hy_cont : ContinuousAt y z := (hy.differentiableAt (by norm_num)).continuousAt
  have hy'_cont : ContinuousAt (deriv y) z := (hd1_c2.differentiableAt (by norm_num)).continuousAt
  let W : ℝ → ℝ := fun w ↦ (n : ℝ) * (y w ^ 2 - 1) + 2 * w * deriv y w
  have hW_cont : ContinuousAt W z :=
    ((continuousAt_const.mul ((hy_cont.pow 2).sub continuousAt_const)).add
      ((continuousAt_const.mul continuousAt_id).mul hy'_cont))
  have hW_ev : ∀ᶠ w in 𝓝 z,
      0 < w ∧ y w ≠ 0 ∧ y w ≠ 1 ∧ W w ≠ 0 ∧ W w ^ 2 ≠ 64 * w ^ 2 * y w ^ 2 := by
    refine Filter.Eventually.and (Ioi_mem_nhds hz) ((hy_cont.eventually_ne hy0).and
      ((hy_cont.eventually_ne hy1).and ((hW_cont.eventually_ne hW_ne).and ?_)))
    have hdiff_cont : ContinuousAt (fun w ↦ W w ^ 2 - 64 * w ^ 2 * y w ^ 2) z :=
      (hW_cont.pow 2).sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul (hy_cont.pow 2))
    exact Filter.Eventually.mono (hdiff_cont.eventually_ne (sub_ne_zero.mpr hW_nondeg))
      fun _ hw ↦ sub_ne_zero.mp hw
  have hsqrt_cont : ContinuousAt Real.sqrt μ := Real.continuous_sqrt.continuousAt
  have hsqrt_ev : ∀ᶠ t in 𝓝 μ,
      ContDiffAt ℝ 2 y (Real.sqrt t) ∧ ContDiffAt ℝ 2 (deriv y) (Real.sqrt t) ∧
      IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) y (Real.sqrt t) ∧
      0 < Real.sqrt t ∧ y (Real.sqrt t) ≠ 0 ∧ y (Real.sqrt t) ≠ 1 ∧
      W (Real.sqrt t) ≠ 0 ∧ W (Real.sqrt t) ^ 2 ≠ 64 * (Real.sqrt t) ^ 2 * y (Real.sqrt t) ^ 2 := by
    have h1 := hy_c2_ev.and (hy'_c2_ev.and (hpv.and hW_ev))
    rw [← hsq] at h1
    exact hsqrt_cont.eventually h1
  let b := fun t ↦ betaFromPainleveSecond n y (Real.sqrt t)
  let g := gammaSuccFromPainleveSecond n y
  have hy₁_ev : ∀ᶠ t in 𝓝 μ, y₁ t = g t / (g t - t) := by
    filter_upwards [hsqrt_ev] with t ht
    obtain ⟨_, _, _, hw, hy0_t, _, hW_t, _⟩ := ht
    have ht_pos : 0 < t := Real.sqrt_pos.mp hw
    simp only [y₁, painleveSecondToFirst, g, gammaSuccFromPainleveSecond]
    rw [sub_sub_cancel_left, div_neg]
    have h64 : 64 * (y (Real.sqrt t)) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0_t)
    have hW_t' : (n : ℝ) * (y (Real.sqrt t) ^ 2 - 1) +
        2 * Real.sqrt t * deriv y (Real.sqrt t) ≠ 0 := hW_t
    field_simp [h64, hW_t', ht_pos.ne']
    ring
  have hg_ne : g μ ≠ 0 := by
    simp only [g, gammaSuccFromPainleveSecond, hsq, μ]
    intro h0
    have heq : ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 / (64 * y z ^ 2) = z ^ 2 :=
      (sub_eq_zero.mp h0).symm
    rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))] at heq
    apply hW_nondeg
    linarith
  have hden_g : g μ - μ ≠ 0 := by
    simp only [g, gammaSuccFromPainleveSecond, hsq, μ]
    rw [sub_sub_cancel_left, neg_ne_zero]
    exact div_ne_zero (pow_ne_zero 2 hW_ne) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))
  have hb_diff : DifferentiableAt ℝ b μ := by
    obtain ⟨hyd, hy'd⟩ := contDiffAt_two_deriv_diff (hy.of_le (by norm_num))
    obtain ⟨_, hy''d⟩ := contDiffAt_two_deriv_diff hd1_c2
    have hysq := (hasDerivAt_comp_sqrt hz hyd).differentiableAt
    have hy'sq := (hasDerivAt_comp_sqrt hz hy'd).differentiableAt
    have hsqrt_d : DifferentiableAt ℝ Real.sqrt μ := (Real.hasDerivAt_sqrt hμ.ne').differentiableAt
    have hnum : DifferentiableAt ℝ
        (fun t ↦ (n : ℝ) + 7 * (n : ℝ) * y (Real.sqrt t) ^ 2 - (n : ℝ) * y (Real.sqrt t) ^ 3 -
          2 * Real.sqrt t * deriv y (Real.sqrt t) -
          y (Real.sqrt t) * (7 * (n : ℝ) + 2 * Real.sqrt t * deriv y (Real.sqrt t))) μ :=
      (((((differentiableAt_const (n : ℝ)).add ((differentiableAt_const (7 * (n : ℝ))).mul
        (hysq.pow 2))).sub ((differentiableAt_const (n : ℝ)).mul (hysq.pow 3))).sub
        (((differentiableAt_const 2).mul hsqrt_d).mul hy'sq)).sub
        (hysq.mul ((differentiableAt_const (7 * (n : ℝ))).add
          (((differentiableAt_const 2).mul hsqrt_d).mul hy'sq))))
    have hden : DifferentiableAt ℝ (fun t ↦ 8 * y (Real.sqrt t) * (y (Real.sqrt t) - 1)) μ :=
      ((differentiableAt_const 8).mul hysq).mul (hysq.sub (differentiableAt_const 1))
    exact hnum.div hden (by rw [hsq]; exact mul_ne_zero (mul_ne_zero (by norm_num) hy0) hy1_sub)
  have hg_diff_ev : ∀ᶠ t in 𝓝 μ, DifferentiableAt ℝ g t := by
    filter_upwards [hsqrt_ev] with t ht
    obtain ⟨hy_t, hy'_t, _, hw, hy0_t, _, _, _⟩ := ht
    exact differentiableAt_gammaSuccFromPainleveSecond (Real.sqrt_pos.mp hw) hy_t hy'_t hy0_t
  have hg_diff : DifferentiableAt ℝ g μ := hg_diff_ev.self_of_nhds
  have hy₁_diff : DifferentiableAt ℝ y₁ μ :=
    DifferentiableAt.congr_of_eventuallyEq
      (hg_diff.div (hg_diff.sub differentiableAt_id) hden_g) hy₁_ev
  have hg'_ev : ∀ᶠ t in 𝓝 μ,
      t * deriv g t = (-2 * b t + (n : ℝ)) * g t + t * ((n : ℝ) + 1) := by
    filter_upwards [hsqrt_ev] with t ht
    obtain ⟨hy_t, _, hpv_t, hw, hy0_t, hy1_t, _, _⟩ := ht
    have ht_eq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (Real.sqrt_pos.mp hw).le
    have h := (painleveSecond_toda_laguerreFreud hw hy_t hy0_t hy1_t hpv_t).2.2.2.2
    rw [ht_eq] at h
    exact h
  have hb'_ev : ∀ᶠ t in 𝓝 μ,
      t * deriv b t = g t - t - t * (b t - (n : ℝ)) ^ 2 / (g t - t) := by
    filter_upwards [hsqrt_ev] with t ht
    obtain ⟨hy_t, _, hpv_t, hw, hy0_t, hy1_t, hW_t, _⟩ := ht
    have ht_eq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (Real.sqrt_pos.mp hw).le
    have h := painleveSecond_toda_laguerreFreud hw hy_t hy0_t hy1_t hpv_t
    have htb : t * deriv b t = g t - gammaFromPainleveSecond y t := by
      have h1 := h.2.2.1
      rw [ht_eq] at h1
      exact h1
    have hlf : (g t - t) * (gammaFromPainleveSecond y t - t) = t * (b t - (n : ℝ)) ^ 2 := by
      have h2 := h.1
      rw [ht_eq] at h2
      exact h2
    have hden_t : g t - t ≠ 0 := by
      simp only [g, gammaSuccFromPainleveSecond]
      rw [sub_sub_cancel_left, neg_ne_zero]
      exact div_ne_zero (pow_ne_zero 2 hW_t) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0_t))
    have hγ_t : gammaFromPainleveSecond y t = t + t * (b t - (n : ℝ)) ^ 2 / (g t - t) := by
      have hsub : gammaFromPainleveSecond y t - t = t * (b t - (n : ℝ)) ^ 2 / (g t - t) := by
        rw [eq_div_iff hden_t]
        linarith
      linarith
    rw [htb, hγ_t]
    ring
  have hy₁_pv : IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 y₁ μ :=
    isPainleveV_of_toda_system hμ n hb_diff hg_diff_ev hg_ne hden_g hy₁_ev hg'_ev hb'_ev
  have hy₁'_diff : DifferentiableAt ℝ (deriv y₁) μ := by
    have hev : deriv y₁ =ᶠ[𝓝 μ]
        fun t ↦ ((1 + 2 * b t - (n : ℝ)) * g t - t * ((n : ℝ) + 1)) / (g t - t) ^ 2 := by
      have hden_ev : ∀ᶠ t in 𝓝 μ, g t - t ≠ 0 :=
        (hg_diff.continuousAt.sub continuousAt_id).eventually_ne hden_g
      filter_upwards [hy₁_ev.eventually_nhds, hg'_ev, hden_ev, hg_diff_ev] with
          t hy_t hg'_t hd_t hgd_t
      have hd : HasDerivAt (fun s ↦ g s / (g s - s))
          ((deriv g t * (g t - t) - g t * (deriv g t - 1)) / (g t - t) ^ 2) t :=
        hgd_t.hasDerivAt.div (hgd_t.hasDerivAt.sub (hasDerivAt_id t)) hd_t
      rw [Filter.EventuallyEq.deriv_eq hy_t, hd.deriv]
      congr 1
      linear_combination -hg'_t
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (((((differentiableAt_const 1).add ((differentiableAt_const 2).mul hb_diff)).sub
      (differentiableAt_const (n : ℝ))).mul hg_diff).sub
      (differentiableAt_id.mul (differentiableAt_const ((n : ℝ) + 1)))).div
      ((hg_diff.sub differentiableAt_id).pow 2) (pow_ne_zero 2 hden_g)
  have hbeta_eq :
      betaFromPainleveSecond n y z =
        ((n + 1 : ℝ) - (3 * (n : ℝ) + 1) * y₁ μ + 2 * (n : ℝ) * (y₁ μ) ^ 2 + μ * deriv y₁ μ) /
          (2 * y₁ μ * (y₁ μ - 1)) := by
    have hd : HasDerivAt (fun s ↦ g s / (g s - s))
        ((deriv g μ * (g μ - μ) - g μ * (deriv g μ - 1)) / (g μ - μ) ^ 2) μ :=
      hg_diff.hasDerivAt.div (hg_diff.hasDerivAt.sub (hasDerivAt_id μ)) hden_g
    have hy₁'_μ : deriv y₁ μ =
        ((1 + 2 * b μ - (n : ℝ)) * g μ - μ * ((n : ℝ) + 1)) / (g μ - μ) ^ 2 := by
      rw [Filter.EventuallyEq.deriv_eq hy₁_ev, hd.deriv]
      congr 1
      linear_combination -hg'_ev.self_of_nhds
    have hb_z : b μ = betaFromPainleveSecond n y z := by
      simp only [b, hsq]
    rw [← hb_z, hy₁'_μ, hy₁_ev.self_of_nhds]
    field_simp [hμ.ne', hg_ne, hden_g]
    ring
  exact ⟨hy₁_ne_zero, hy₁_ne_one, hy₁_diff, hy₁'_diff, hy₁_pv, hbeta_eq⟩

/-! ### Higher-order smoothness, concrete second Painlevé V solution, and converse Bäcklund map -/

/-- Higher-order smoothness `C^m` of `\gamma_n` and `\beta_n` on `(0, \infty)`. -/
theorem contDiffOn_gammaCoeff_betaCoeff (m n : ℕ) :
    ContDiffOn ℝ m (fun t ↦ gammaCoeff t n) (Set.Ioi 0) ∧
      ContDiffOn ℝ m (fun t ↦ betaCoeff t n) (Set.Ioi 0) := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact ⟨fun t ht ↦ (differentiableAt_gammaCoeff ht n).continuousAt.continuousWithinAt,
      fun t ht ↦ (differentiableAt_betaCoeff ht n).continuousAt.continuousWithinAt⟩
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    have hdg :
        Set.EqOn (deriv (fun t ↦ gammaCoeff t n))
          (fun t ↦ ((2 * betaCoeff t n - (n : ℝ) + 1) * gammaCoeff t n - t * (n : ℝ)) / t)
          (Set.Ioi 0) := by
      intro t ht
      have h := eulerDeriv_gammaCoeff_eq ht n
      rw [eq_div_iff (ne_of_gt ht)]
      linarith
    have hdb :
        Set.EqOn (deriv (fun t ↦ betaCoeff t n))
          (fun t ↦ (gammaCoeff t (n + 1) - gammaCoeff t n) / t) (Set.Ioi 0) := by
      intro t ht
      have h := toda_beta ht n
      rw [eq_div_iff (ne_of_gt ht)]
      linarith
    have hid : ContDiffOn ℝ m (fun t : ℝ ↦ t) (Set.Ioi 0) := contDiff_id.contDiffOn
    have ht_ne : ∀ t ∈ Set.Ioi (0 : ℝ), t ≠ 0 := fun _ ht ↦ ne_of_gt ht
    obtain ⟨hgn, hbn⟩ := ih n
    obtain ⟨hgn1, _⟩ := ih (n + 1)
    refine ⟨⟨fun t ht ↦ (differentiableAt_gammaCoeff ht n).differentiableWithinAt,
        fun hm ↦ absurd hm (by simp), ?_⟩,
      ⟨fun t ht ↦ (differentiableAt_betaCoeff ht n).differentiableWithinAt,
        fun hm ↦ absurd hm (by simp), ?_⟩⟩
    · refine ContDiffOn.congr ?_ hdg
      exact (((((contDiffOn_const.mul hbn).sub contDiffOn_const).add contDiffOn_const).mul
        hgn).sub (hid.mul contDiffOn_const)).div hid ht_ne
    · refine ContDiffOn.congr ?_ hdb
      exact (hgn1.sub hgn).div hid ht_ne

/-- `C^m` smoothness of `\gamma_n` at `\mu > 0`. -/
theorem contDiffAt_gammaCoeff {μ : ℝ} (hμ : 0 < μ) (n m : ℕ) :
    ContDiffAt ℝ m (fun t ↦ gammaCoeff t n) μ :=
  (contDiffOn_gammaCoeff_betaCoeff m n).1.contDiffAt (Ioi_mem_nhds hμ)

/-- `C^m` smoothness of `\beta_n` at `\mu > 0`. -/
theorem contDiffAt_betaCoeff {μ : ℝ} (hμ : 0 < μ) (n m : ℕ) :
    ContDiffAt ℝ m (fun t ↦ betaCoeff t n) μ :=
  (contDiffOn_gammaCoeff_betaCoeff m n).2.contDiffAt (Ioi_mem_nhds hμ)

private lemma painleveSecond_beta_at {n : ℕ} {w : ℝ} (hw : 0 < w) {b γ : ℝ → ℝ}
    (hγ_diff : DifferentiableAt ℝ γ (w ^ 2))
    (hγ_pos : 0 < γ (w ^ 2)) (hγ_lt : γ (w ^ 2) < w ^ 2)
    (hγ_eq : w ^ 2 * deriv γ (w ^ 2) = (2 * b (w ^ 2) - (n : ℝ) + 1) * γ (w ^ 2) - w ^ 2 * n) :
    let y := fun x ↦ (Real.sqrt (x ^ 2 - γ (x ^ 2)) - x) / (Real.sqrt (x ^ 2 - γ (x ^ 2)) + x);
    -1 < y w ∧ y w < 0 ∧ betaFromPainleveSecond n y w = b (w ^ 2) := by
  intro y
  set u := fun x : ℝ ↦ x ^ 2 - γ (x ^ 2)
  set s := Real.sqrt (u w)
  have hu_pos : 0 < u w := sub_pos.mpr hγ_lt
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
  have hs_sq : s ^ 2 = u w := Real.sq_sqrt hu_pos.le
  have hs_lt : s < w := by nlinarith [hs_pos.le]
  have hsw_pos : 0 < s + w := by linarith
  have hy_gt : -1 < y w := by
    rw [lt_div_iff₀ hsw_pos]
    linarith
  have hy_lt : y w < 0 := div_neg_of_neg_of_pos (by linarith) hsw_pos
  refine ⟨hy_gt, hy_lt, ?_⟩
  have hu_hd : HasDerivAt u (2 * w - deriv γ (w ^ 2) * (2 * w)) w := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * w) w := by
      simpa using hasDerivAt_pow 2 w
    have h2 : HasDerivAt (fun x ↦ γ (x ^ 2)) (deriv γ (w ^ 2) * (2 * w)) w :=
      HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) w hγ_diff.hasDerivAt h1
    exact h1.fun_sub h2
  have hs_hd : HasDerivAt (fun x ↦ Real.sqrt (u x))
      ((2 * w - deriv γ (w ^ 2) * (2 * w)) / (2 * s)) w := by
    refine ((Real.hasDerivAt_sqrt hu_pos.ne').comp w hu_hd).congr_deriv ?_
    ring
  have hy_hd : HasDerivAt y
      (((deriv (fun x ↦ Real.sqrt (u x)) w - 1) * (s + w) -
        (s - w) * (deriv (fun x ↦ Real.sqrt (u x)) w + 1)) / (s + w) ^ 2) w :=
    (hs_hd.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id w)).fun_div
      (hs_hd.differentiableAt.hasDerivAt.fun_add (hasDerivAt_id w)) hsw_pos.ne'
  have hγ'_eq : deriv γ (w ^ 2) =
      ((2 * b (w ^ 2) - (n : ℝ) + 1) * γ (w ^ 2) - w ^ 2 * (n : ℝ)) / w ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hw.ne')]
    linarith
  have hγ_eq_sq : γ (w ^ 2) = w ^ 2 - s ^ 2 := by linarith [hs_sq]
  rw [betaFromPainleveSecond_def, hy_hd.deriv, hs_hd.deriv, hγ'_eq, hγ_eq_sq]
  change ((n : ℝ) + 7 * (n : ℝ) * ((s - w) / (s + w)) ^ 2 -
      (n : ℝ) * ((s - w) / (s + w)) ^ 3 - _ -
      ((s - w) / (s + w)) * _) /
      (8 * ((s - w) / (s + w)) * ((s - w) / (s + w) - 1)) = b (w ^ 2)
  have hsmw : s - w ≠ 0 := by linarith
  field_simp [hw.ne', hs_pos.ne', hsw_pos.ne', hsmw]
  have hwi : w * w⁻¹ = 1 := mul_inv_cancel₀ hw.ne'
  linear_combination (-8 * s * w ^ 2 * b (w ^ 2) + 8 * s ^ 3 * b (w ^ 2)) * hwi

private lemma painleveSecond_of_toda_data {n : ℕ} {z : ℝ} (hz : 0 < z) {b γ g : ℝ → ℝ}
    (hγ_c2 : ContDiffAt ℝ 2 γ (z ^ 2)) (hb_diff : DifferentiableAt ℝ b (z ^ 2))
    (hγ_pos : 0 < γ (z ^ 2)) (hγ_lt : γ (z ^ 2) < z ^ 2)
    (hlf2 : (g (z ^ 2) - z ^ 2) * (γ (z ^ 2) - z ^ 2) = z ^ 2 * (b (z ^ 2) - (n : ℝ)) ^ 2)
    (hγ_ev : ∀ᶠ t in 𝓝 (z ^ 2), t * deriv γ t = (2 * b t - (n : ℝ) + 1) * γ t - t * (n : ℝ))
    (hb_eq : z ^ 2 * deriv b (z ^ 2) = g (z ^ 2) - γ (z ^ 2)) :
    let y := fun w ↦ (Real.sqrt (w ^ 2 - γ (w ^ 2)) - w) / (Real.sqrt (w ^ 2 - γ (w ^ 2)) + w);
    -1 < y z ∧ y z < 0 ∧ ContDiffAt ℝ 2 y z ∧
    gammaFromPainleveSecond y (z ^ 2) = γ (z ^ 2) ∧
    betaFromPainleveSecond n y z = b (z ^ 2) ∧
    gammaSuccFromPainleveSecond n y (z ^ 2) = g (z ^ 2) ∧
    IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) y z := by
  intro y
  have hγ_cont : ContinuousAt γ (z ^ 2) := (hγ_c2.differentiableAt (by norm_num)).continuousAt
  have hγ_c2_ev : ∀ᶠ t in 𝓝 (z ^ 2), ContDiffAt ℝ 2 γ t := hγ_c2.eventually (by norm_num)
  have ht_ev : ∀ᶠ t in 𝓝 (z ^ 2),
      ContDiffAt ℝ 2 γ t ∧ 0 < γ t ∧ γ t < t ∧
        t * deriv γ t = (2 * b t - (n : ℝ) + 1) * γ t - t * (n : ℝ) :=
    hγ_c2_ev.and ((continuousAt_const.eventually_lt hγ_cont hγ_pos).and
      ((hγ_cont.eventually_lt continuousAt_id hγ_lt).and hγ_ev))
  have hw_ev : ∀ᶠ w in 𝓝 z, betaFromPainleveSecond n y w = b (w ^ 2) := by
    have hsq_cont : ContinuousAt (fun w : ℝ ↦ w ^ 2) z := continuousAt_id.pow 2
    filter_upwards [Ioi_mem_nhds hz, hsq_cont.eventually ht_ev] with w hw htw
    exact (painleveSecond_beta_at hw (htw.1.differentiableAt (by norm_num))
      htw.2.1 htw.2.2.1 htw.2.2.2).2.2
  obtain ⟨hy_gt, hy_lt, hβ_z⟩ :=
    painleveSecond_beta_at hz (hγ_c2.differentiableAt (by norm_num)) hγ_pos hγ_lt
      hγ_ev.self_of_nhds
  set s := Real.sqrt (z ^ 2 - γ (z ^ 2))
  have hu_pos : 0 < z ^ 2 - γ (z ^ 2) := sub_pos.mpr hγ_lt
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
  have hs_sq : s ^ 2 = z ^ 2 - γ (z ^ 2) := Real.sq_sqrt hu_pos.le
  have hsw_pos : 0 < s + z := by linarith
  have hy_c2 : ContDiffAt ℝ 2 y z := by
    have hsq_c2 : ContDiffAt ℝ 2 (fun w : ℝ ↦ w ^ 2) z := contDiffAt_id.pow 2
    have hu_c2 : ContDiffAt ℝ 2 (fun w : ℝ ↦ w ^ 2 - γ (w ^ 2)) z :=
      hsq_c2.sub (hγ_c2.comp (f := fun w : ℝ ↦ w ^ 2) z hsq_c2)
    have hs_c2 : ContDiffAt ℝ 2 (fun w ↦ Real.sqrt (w ^ 2 - γ (w ^ 2))) z :=
      hu_c2.sqrt hu_pos.ne'
    exact (hs_c2.sub contDiffAt_id).div (hs_c2.add contDiffAt_id) hsw_pos.ne'
  have hsq : Real.sqrt (z ^ 2) = z := Real.sqrt_sq hz.le
  have hγ_rec : gammaFromPainleveSecond y (z ^ 2) = γ (z ^ 2) := by
    simp only [gammaFromPainleveSecond, hsq]
    change -4 * z ^ 2 * ((s - z) / (s + z)) / ((s - z) / (s + z) - 1) ^ 2 = γ (z ^ 2)
    have hden_rec : (s - z) / (s + z) - 1 ≠ 0 := by
      rw [div_sub_one hsw_pos.ne']
      exact div_ne_zero (by linarith) hsw_pos.ne'
    have hden_rec2 : s - z - (s + z) ≠ 0 := by linarith
    field_simp [hsw_pos.ne', hden_rec, hden_rec2]
    linear_combination -4 * z ^ 2 * hs_sq
  have hy0 : y z ≠ 0 := hy_lt.ne
  have hy1 : y z ≠ 1 := by linarith
  have hy1_sub : y z - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hyp1_ne : y z + 1 ≠ 0 := by linarith
  have hγ_succ_rec : gammaSuccFromPainleveSecond n y (z ^ 2) = g (z ^ 2) := by
    have h1 := gammaSuccFromPainleveSecond_lf2 (n := n) hz hy0 hy1
    rw [hγ_rec, hβ_z] at h1
    have hsub : gammaSuccFromPainleveSecond n y (z ^ 2) - z ^ 2 = g (z ^ 2) - z ^ 2 :=
      mul_right_cancel₀ (sub_ne_zero.mpr hγ_lt.ne) (h1.trans hlf2.symm)
    linarith
  have hb_w_hd := hasDerivAt_betaFromPainleveSecond (n := n) hy_c2 hy0 hy1
  have hb_sq_hd : HasDerivAt (fun w ↦ b (w ^ 2)) (deriv b (z ^ 2) * (2 * z)) z := by
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    exact HasDerivAt.comp (h := fun w : ℝ ↦ w ^ 2) z hb_diff.hasDerivAt h1
  have hderiv_eq : deriv (betaFromPainleveSecond n y) z = 2 * z * deriv b (z ^ 2) := by
    rw [Filter.EventuallyEq.deriv_eq hw_ev, hb_sq_hd.deriv]
    ring
  rw [hb_w_hd.deriv] at hderiv_eq
  have hpv_eq : (z / 2) * ((((14 * (n : ℝ) * y z - 3 * (n : ℝ) * y z ^ 2) * deriv y z -
      (2 * deriv y z + 2 * z * deriv (deriv y) z) -
      (deriv y z * (7 * (n : ℝ) + 2 * z * deriv y z) +
        y z * (2 * deriv y z + 2 * z * deriv (deriv y) z))) * (8 * y z * (y z - 1)) -
      ((n : ℝ) + 7 * (n : ℝ) * y z ^ 2 - (n : ℝ) * y z ^ 3 - 2 * z * deriv y z -
        y z * (7 * (n : ℝ) + 2 * z * deriv y z)) *
        (8 * deriv y z * (y z - 1) + 8 * y z * deriv y z)) /
      (8 * y z * (y z - 1)) ^ 2) =
      gammaSuccFromPainleveSecond n y (z ^ 2) - gammaFromPainleveSecond y (z ^ 2) := by
    rw [hγ_succ_rec, hγ_rec, ← hb_eq]
    linear_combination (z / 2) * hderiv_eq
  have hpv : IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) y z := by
    rw [isPainleveV_def]
    simp only [gammaSuccFromPainleveSecond, gammaFromPainleveSecond, hsq] at hpv_eq
    generalize y z = yv at hpv_eq hy0 hy1_sub hyp1_ne ⊢
    field_simp [hz.ne', hy0, hy1_sub] at hpv_eq ⊢
    apply eq_of_sub_eq_zero
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hyp1_ne)
    rw [mul_zero]
    linear_combination -hpv_eq
  exact ⟨hy_gt, hy_lt, hy_c2, hγ_rec, hβ_z, hγ_succ_rec, hpv⟩

/-- Concrete second Painlevé V solution `y_n^{\mathrm{II}}(z)` constructed directly from
`\gamma_n(z^2)` (Eq. (87), Eq. (89)):
`y_n^{\mathrm{II}}(z) = (\sqrt{z^2 - \gamma_n(z^2)} - z) / (\sqrt{z^2 - \gamma_n(z^2)} + z)`. -/
@[expose] def painleveSecondSol (n : ℕ) (z : ℝ) : ℝ :=
  (Real.sqrt (z ^ 2 - gammaCoeff (z ^ 2) n) - z) /
    (Real.sqrt (z ^ 2 - gammaCoeff (z ^ 2) n) + z)

theorem painleveSecondSol_def (n : ℕ) (z : ℝ) :
    painleveSecondSol n z =
      (Real.sqrt (z ^ 2 - gammaCoeff (z ^ 2) n) - z) /
        (Real.sqrt (z ^ 2 - gammaCoeff (z ^ 2) n) + z) :=
  rfl

private lemma painleveSecondSol_data {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    -1 < painleveSecondSol n z ∧ painleveSecondSol n z < 0 ∧
    ContDiffAt ℝ 2 (painleveSecondSol n) z ∧
    gammaFromPainleveSecond (painleveSecondSol n) (z ^ 2) = gammaCoeff (z ^ 2) n ∧
    betaFromPainleveSecond n (painleveSecondSol n) z = betaCoeff (z ^ 2) n ∧
    gammaSuccFromPainleveSecond n (painleveSecondSol n) (z ^ 2) = gammaCoeff (z ^ 2) (n + 1) ∧
    IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) (painleveSecondSol n) z := by
  have hμ : 0 < z ^ 2 := sq_pos_of_pos hz
  refine painleveSecond_of_toda_data (n := n) hz
    (b := fun t ↦ betaCoeff t n) (γ := fun t ↦ gammaCoeff t n) (g := fun t ↦ gammaCoeff t (n + 1))
    (contDiffAt_gammaCoeff hμ n 2) (differentiableAt_betaCoeff hμ n)
    (gammaCoeff_pos hμ hn) (gammaCoeff_lt_mu hμ hn)
    (laguerre_freud_second hμ n)
    (by filter_upwards [Ioi_mem_nhds hμ] with t ht using eulerDeriv_gammaCoeff_eq ht n)
    (toda_beta hμ n)

theorem painleveSecondSol_lt_zero {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    painleveSecondSol n z < 0 :=
  (painleveSecondSol_data hn hz).2.1

theorem painleveSecondSol_gt_neg_one {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    -1 < painleveSecondSol n z :=
  (painleveSecondSol_data hn hz).1

theorem contDiffAt_painleveSecondSol {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) (m : ℕ) :
    ContDiffAt ℝ m (painleveSecondSol n) z := by
  have hμ : 0 < z ^ 2 := sq_pos_of_pos hz
  have hu_pos : 0 < z ^ 2 - gammaCoeff (z ^ 2) n := sub_pos.mpr (gammaCoeff_lt_mu hμ hn)
  have hs_pos : 0 < Real.sqrt (z ^ 2 - gammaCoeff (z ^ 2) n) := Real.sqrt_pos.mpr hu_pos
  have hsq_cm : ContDiffAt ℝ m (fun w : ℝ ↦ w ^ 2) z := contDiffAt_id.pow 2
  have hu_cm : ContDiffAt ℝ m (fun w : ℝ ↦ w ^ 2 - gammaCoeff (w ^ 2) n) z :=
    hsq_cm.sub ((contDiffAt_gammaCoeff hμ n m).comp (f := fun w : ℝ ↦ w ^ 2) z hsq_cm)
  have hs_cm : ContDiffAt ℝ m (fun w ↦ Real.sqrt (w ^ 2 - gammaCoeff (w ^ 2) n)) z :=
    hu_cm.sqrt hu_pos.ne'
  exact (hs_cm.sub contDiffAt_id).div (hs_cm.add contDiffAt_id) (by linarith)

/-- `y_n^{\mathrm{II}}(z)` solves `\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)` for `n \ge 1`, `z > 0`
(Eq. (87), Eq. (88)). -/
theorem painleveSecondSol_isPainleveV {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) (painleveSecondSol n) z :=
  (painleveSecondSol_data hn hz).2.2.2.2.2.2

/-- Recovery of `\beta_n(z^2)` from the concrete second Painlevé V solution `y_n^{\mathrm{II}}(z)`
(Eq. (89)). -/
theorem betaCoeff_eq_painleveSecond {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    betaCoeff (z ^ 2) n = betaFromPainleveSecond n (painleveSecondSol n) z :=
  (painleveSecondSol_data hn hz).2.2.2.2.1.symm

theorem gammaFromPainleveSecond_painleveSecondSol {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    gammaFromPainleveSecond (painleveSecondSol n) (z ^ 2) = gammaCoeff (z ^ 2) n :=
  (painleveSecondSol_data hn hz).2.2.2.1

theorem gammaSuccFromPainleveSecond_painleveSecondSol {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    gammaSuccFromPainleveSecond n (painleveSecondSol n) (z ^ 2) = gammaCoeff (z ^ 2) (n + 1) :=
  (painleveSecondSol_data hn hz).2.2.2.2.2.1

/-- Nondegeneracy and Bäcklund match: `painleveSecondSol n` maps to `painleveFirstSol n`
under `painleveSecondToFirst` for `n \ge 1`, `z > 0`. -/
theorem painleveSecondToFirst_painleveSecondSol {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    let y := painleveSecondSol n;
    (n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z ≠ 0 ∧
    ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 ≠ 64 * z ^ 2 * y z ^ 2 ∧
    painleveSecondToFirst n y (z ^ 2) = painleveFirstSol n (z ^ 2) := by
  intro y
  have hμ : 0 < z ^ 2 := sq_pos_of_pos hz
  have hsq : Real.sqrt (z ^ 2) = z := Real.sqrt_sq hz.le
  have hy0 : y z ≠ 0 := (painleveSecondSol_lt_zero hn hz).ne
  have hg_succ := gammaSuccFromPainleveSecond_painleveSecondSol hn hz
  have hden : gammaCoeff (z ^ 2) (n + 1) - z ^ 2 ≠ 0 :=
    (sub_neg.mpr (gammaCoeff_lt_mu hμ (Nat.succ_pos n))).ne
  have hW_ne : (n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z ≠ 0 := by
    intro hW0
    have h0 : gammaSuccFromPainleveSecond n y (z ^ 2) = z ^ 2 := by
      simp [gammaSuccFromPainleveSecond, hsq, hW0]
    exact hden (sub_eq_zero.mpr (hg_succ.symm.trans h0))
  have hW_nondeg :
      ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 ≠ 64 * z ^ 2 * y z ^ 2 := by
    intro heq
    have h0 : gammaSuccFromPainleveSecond n y (z ^ 2) = 0 := by
      simp only [gammaSuccFromPainleveSecond, hsq, heq]
      field_simp [hy0]
      ring
    exact (gammaCoeff_pos hμ (Nat.succ_pos n)).ne' (hg_succ.symm.trans h0)
  refine ⟨hW_ne, hW_nondeg, ?_⟩
  have hW_eq : ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 / (64 * y z ^ 2) =
      z ^ 2 - gammaCoeff (z ^ 2) (n + 1) := by
    simp only [gammaSuccFromPainleveSecond, hsq] at hg_succ
    linarith
  have h64 : 64 * y z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
  have hW_sq : ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 =
      64 * y z ^ 2 * (z ^ 2 - gammaCoeff (z ^ 2) (n + 1)) := by
    rw [← hW_eq]
    field_simp [h64]
  set g1 := gammaCoeff (z ^ 2) (n + 1)
  have hden' : z ^ 2 - g1 ≠ 0 := by intro h; apply hden; linarith
  rw [painleveSecondToFirst_def, painleveFirstSol_def, hsq, hW_sq]
  change 1 - 64 * z ^ 2 * y z ^ 2 / (64 * y z ^ 2 * (z ^ 2 - g1)) = g1 / (g1 - z ^ 2)
  field_simp [h64, hden']
  ring

/-- Recovery of `\beta_n(t)` from a first Painlevé V solution `y_1(t)`
(Eq. (85)). -/
@[expose] def betaFromPainleveFirst (n : ℕ) (y₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((n + 1 : ℝ) - (3 * (n : ℝ) + 1) * y₁ t + 2 * (n : ℝ) * (y₁ t) ^ 2 + t * deriv y₁ t) /
    (2 * y₁ t * (y₁ t - 1))

/-- Recovery of `\gamma_{n+1}(t)` from a first Painlevé V solution `y_1(t)`. -/
@[expose] def gammaFromPainleveFirst (y₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * y₁ t / (y₁ t - 1)

/-- Recovery of `\gamma_n(t)` from a first Painlevé V solution `y_1(t)` via the second
Laguerre--Freud equation. -/
@[expose] def gammaPredFromPainleveFirst (n : ℕ) (y₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t + t * (betaFromPainleveFirst n y₁ t - (n : ℝ)) ^ 2 / (gammaFromPainleveFirst y₁ t - t)

/-- Converse Bäcklund transformation sending a solution `y_1(t)` of
`\mathrm{P_V}(0, -(n+1)^2/2, 2, 0)` (`t = w^2`) to a solution `y_2(w)` of
`\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)`. -/
@[expose] def painleveFirstToSecond (n : ℕ) (y₁ : ℝ → ℝ) (w : ℝ) : ℝ :=
  (Real.sqrt (w ^ 2 - gammaPredFromPainleveFirst n y₁ (w ^ 2)) - w) /
    (Real.sqrt (w ^ 2 - gammaPredFromPainleveFirst n y₁ (w ^ 2)) + w)

private lemma painleveFirst_toda_at {n : ℕ} {y₁ : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hy₁ : ContDiffAt ℝ 3 y₁ t) (hy₁_0 : y₁ t ≠ 0) (hy₁_1 : y₁ t ≠ 1)
    (hpv₁ : IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 y₁ t) :
    let b := betaFromPainleveFirst n y₁;
    let g := gammaFromPainleveFirst y₁;
    let γ := gammaPredFromPainleveFirst n y₁;
    DifferentiableAt ℝ b t ∧ DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ γ t ∧
    (g t - t) * (γ t - t) = t * (b t - (n : ℝ)) ^ 2 ∧
    t * deriv g t = (-2 * b t + (n : ℝ)) * g t + t * ((n : ℝ) + 1) ∧
    t * deriv b t = g t - γ t ∧
    t * deriv γ t = (2 * b t - (n : ℝ) + 1) * γ t - t * (n : ℝ) := by
  intro b g γ
  have hy₁_d : DifferentiableAt ℝ y₁ t := hy₁.differentiableAt (by norm_num)
  have hd1_c2 : ContDiffAt ℝ 2 (deriv y₁) t :=
    (hy₁.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨hy₁'_d, _⟩ := contDiffAt_two_deriv_diff hd1_c2
  have hy₁_sub : y₁ t - 1 ≠ 0 := sub_ne_zero.mpr hy₁_1
  have hg_hd : HasDerivAt g
      (((y₁ t + t * deriv y₁ t) * (y₁ t - 1) - t * y₁ t * deriv y₁ t) / (y₁ t - 1) ^ 2) t := by
    have hnum : HasDerivAt (fun s ↦ s * y₁ s) (1 * y₁ t + t * deriv y₁ t) t :=
      (hasDerivAt_id t).fun_mul hy₁_d.hasDerivAt
    have hden : HasDerivAt (fun s ↦ y₁ s - 1) (deriv y₁ t - 0) t :=
      hy₁_d.hasDerivAt.fun_sub (hasDerivAt_const t 1)
    refine (hnum.fun_div hden hy₁_sub).congr_deriv ?_
    ring
  have hb_hd : HasDerivAt b
      (((-(3 * (n : ℝ) + 1) * deriv y₁ t + 4 * (n : ℝ) * y₁ t * deriv y₁ t +
          (deriv y₁ t + t * deriv (deriv y₁) t)) * (2 * y₁ t * (y₁ t - 1)) -
        ((n + 1 : ℝ) - (3 * (n : ℝ) + 1) * y₁ t + 2 * (n : ℝ) * (y₁ t) ^ 2 + t * deriv y₁ t) *
          (2 * deriv y₁ t * (y₁ t - 1) + 2 * y₁ t * deriv y₁ t)) /
        (2 * y₁ t * (y₁ t - 1)) ^ 2) t := by
    have hnum : HasDerivAt
        (fun s ↦ (n + 1 : ℝ) - (3 * (n : ℝ) + 1) * y₁ s + 2 * (n : ℝ) * (y₁ s) ^ 2 +
          s * deriv y₁ s)
        (-(3 * (n : ℝ) + 1) * deriv y₁ t + 4 * (n : ℝ) * y₁ t * deriv y₁ t +
          (deriv y₁ t + t * deriv (deriv y₁) t)) t := by
      have hp2 : HasDerivAt (fun s ↦ (y₁ s) ^ 2) (2 * y₁ t * deriv y₁ t) t := by
        simpa [pow_one] using hy₁_d.hasDerivAt.fun_pow 2
      have h1 : HasDerivAt (fun s ↦ (3 * (n : ℝ) + 1) * y₁ s)
          ((3 * (n : ℝ) + 1) * deriv y₁ t) t :=
        hy₁_d.hasDerivAt.const_mul _
      have h2 : HasDerivAt (fun s ↦ 2 * (n : ℝ) * (y₁ s) ^ 2)
          (2 * (n : ℝ) * (2 * y₁ t * deriv y₁ t)) t :=
        hp2.const_mul _
      have h3 : HasDerivAt (fun s ↦ s * deriv y₁ s)
          (1 * deriv y₁ t + t * deriv (deriv y₁) t) t :=
        (hasDerivAt_id t).fun_mul hy₁'_d.hasDerivAt
      have htot := (((hasDerivAt_const t (n + 1 : ℝ)).fun_sub h1).fun_add h2).fun_add h3
      refine htot.congr_deriv ?_
      ring
    have hden : HasDerivAt (fun s ↦ 2 * y₁ s * (y₁ s - 1))
        (2 * deriv y₁ t * (y₁ t - 1) + 2 * y₁ t * deriv y₁ t) t := by
      have h := (hy₁_d.hasDerivAt.const_mul (2 : ℝ)).fun_mul
        (hy₁_d.hasDerivAt.fun_sub (hasDerivAt_const t (1 : ℝ)))
      refine h.congr_deriv ?_
      ring
    exact hnum.fun_div hden (mul_ne_zero (mul_ne_zero two_ne_zero hy₁_0) hy₁_sub)
  have hgt_ne : g t - t ≠ 0 := by
    simp only [g, gammaFromPainleveFirst]
    rw [div_sub' hy₁_sub]
    exact div_ne_zero (by ring_nf; exact ht.ne') hy₁_sub
  have hγ_hd : HasDerivAt γ
      (1 + (((b t - (n : ℝ)) ^ 2 + 2 * t * (b t - (n : ℝ)) * deriv b t) * (g t - t) -
        t * (b t - (n : ℝ)) ^ 2 * (deriv g t - 1)) / (g t - t) ^ 2) t := by
    have hnum : HasDerivAt (fun s ↦ s * (b s - (n : ℝ)) ^ 2)
        ((b t - (n : ℝ)) ^ 2 + 2 * t * (b t - (n : ℝ)) * deriv b t) t := by
      have hp : HasDerivAt (fun s ↦ (b s - (n : ℝ)) ^ 2)
          (2 * (b t - (n : ℝ)) * deriv b t) t := by
        simpa [pow_one] using
          (hb_hd.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const t (n : ℝ))).fun_pow 2
      have h := (hasDerivAt_id t).fun_mul hp
      refine h.congr_deriv ?_
      simp only [id_eq]
      ring
    exact (hasDerivAt_id t).fun_add
      (hnum.fun_div (hg_hd.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id t)) hgt_ne)
  have hlf2 : (g t - t) * (γ t - t) = t * (b t - (n : ℝ)) ^ 2 := by
    simp only [γ, gammaPredFromPainleveFirst]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hgt_ne]
  have htoda_g : t * deriv g t = (-2 * b t + (n : ℝ)) * g t + t * ((n : ℝ) + 1) := by
    rw [hg_hd.deriv]
    simp only [g, gammaFromPainleveFirst, b, betaFromPainleveFirst]
    field_simp [ht.ne', hy₁_0, hy₁_sub]
    ring
  have htoda_b : t * deriv b t = g t - γ t := by
    rw [hb_hd.deriv]
    rw [isPainleveV_def] at hpv₁
    simp only [g, gammaFromPainleveFirst, γ, gammaPredFromPainleveFirst, betaFromPainleveFirst]
    rw [hpv₁]
    field_simp [ht.ne', hy₁_0, hy₁_sub]
    ring
  have htoda_γ : t * deriv γ t = (2 * b t - (n : ℝ) + 1) * γ t - t * (n : ℝ) := by
    have h1 : t * deriv γ t =
        t + ((t * (b t - (n : ℝ)) ^ 2 + 2 * t * (b t - (n : ℝ)) * (t * deriv b t)) * (g t - t) -
          t * (b t - (n : ℝ)) ^ 2 * (t * deriv g t - t)) / (g t - t) ^ 2 := by
      rw [hγ_hd.deriv]
      field_simp [hgt_ne]
    rw [h1, ← hlf2, htoda_b, htoda_g]
    field_simp [hgt_ne]
    ring
  exact ⟨hb_hd.differentiableAt, hg_hd.differentiableAt, hγ_hd.differentiableAt,
    hlf2, htoda_g, htoda_b, htoda_γ⟩

private lemma contDiffAt_succ_of_deriv {f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hf : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t) (hdf : ContDiffAt ℝ m (deriv f) x) :
    ContDiffAt ℝ (m + 1) f x := by
  have hdf_ev : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ m (deriv f) t := hdf.eventually (by norm_num)
  rcases mem_nhds_iff.mp (hf.and hdf_ev) with ⟨U, hU, hUopen, hxU⟩
  refine ContDiffOn.contDiffAt ?_ (hUopen.mem_nhds hxU)
  rw [contDiffOn_succ_iff_deriv_of_isOpen hUopen]
  exact ⟨fun t ht ↦ (hU ht).1.differentiableWithinAt, fun hm ↦ absurd hm (by simp),
    fun t ht ↦ (hU ht).2.contDiffWithinAt⟩

/-- Converse Bäcklund equivalence (Sections 7.3–7.4): any `C^3` solution `y_1(t)` of
`\mathrm{P_V}(0, -(n+1)^2/2, 2, 0)` near `\mu = z^2 > 0` with `y_1(\mu) \notin \{0, 1\}` and
`0 < \gamma_n(\mu) < \mu` yields a `C^3` solution `y_2 = painleveFirstToSecond n y_1` of
`\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)` at `z` reproducing `y_1(\mu)` and `\beta_n(\mu)`. -/
theorem painleveFirst_equiv_painleveSecond {n : ℕ} {y₁ : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hy₁ : ContDiffAt ℝ 3 y₁ (z ^ 2))
    (hy₁_0 : y₁ (z ^ 2) ≠ 0) (hy₁_1 : y₁ (z ^ 2) ≠ 1)
    (hpv₁ : ∀ᶠ t in 𝓝 (z ^ 2), IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 y₁ t)
    (hγ_pos : 0 < gammaPredFromPainleveFirst n y₁ (z ^ 2))
    (hγ_lt : gammaPredFromPainleveFirst n y₁ (z ^ 2) < z ^ 2) :
    let μ := z ^ 2;
    let y₂ := painleveFirstToSecond n y₁;
    -1 < y₂ z ∧ y₂ z < 0 ∧ ContDiffAt ℝ 3 y₂ z ∧
    IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) y₂ z ∧
    gammaFromPainleveSecond y₂ μ = gammaPredFromPainleveFirst n y₁ μ ∧
    betaFromPainleveSecond n y₂ z = betaFromPainleveFirst n y₁ μ ∧
    gammaSuccFromPainleveSecond n y₂ μ = gammaFromPainleveFirst y₁ μ ∧
    painleveSecondToFirst n y₂ μ = y₁ μ := by
  intro μ y₂
  have hμ : 0 < μ := sq_pos_of_pos hz
  have ht_pos : ∀ᶠ t in 𝓝 μ, 0 < t := Ioi_mem_nhds hμ
  have hy₁_c3_ev : ∀ᶠ t in 𝓝 μ, ContDiffAt ℝ 3 y₁ t := hy₁.eventually (by norm_num)
  have hy₁_cont : ContinuousAt y₁ μ := (hy₁.differentiableAt (by norm_num)).continuousAt
  have h_ev : ∀ᶠ t in 𝓝 μ,
      0 < t ∧ ContDiffAt ℝ 3 y₁ t ∧ y₁ t ≠ 0 ∧ y₁ t ≠ 1 ∧
        IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 y₁ t :=
    ht_pos.and (hy₁_c3_ev.and ((hy₁_cont.eventually_ne hy₁_0).and
      ((hy₁_cont.eventually_ne hy₁_1).and hpv₁)))
  have hy₁_c4 : ContDiffAt ℝ 4 y₁ μ := by
    have hd1_diff_ev : ∀ᶠ t in 𝓝 μ, DifferentiableAt ℝ (deriv y₁) t := by
      filter_upwards [h_ev] with t ht
      exact ((ht.2.1.fderiv_right (m := 2) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have hy₁_diff_ev : ∀ᶠ t in 𝓝 μ, DifferentiableAt ℝ y₁ t := by
      filter_upwards [h_ev] with t ht
      exact ht.2.1.differentiableAt (by norm_num)
    have hd2_c2 : ContDiffAt ℝ 2 (deriv (deriv y₁)) μ := by
      have hd1_c2 : ContDiffAt ℝ 2 (deriv y₁) μ :=
        (hy₁.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
      have hy₁_c2 : ContDiffAt ℝ 2 y₁ μ := hy₁.of_le (by norm_num)
      have ht_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t) μ := contDiffAt_id
      have hrhs : ContDiffAt ℝ 2 (fun t ↦
          (1 / (2 * y₁ t) + 1 / (y₁ t - 1)) * (deriv y₁ t) ^ 2 - deriv y₁ t / t +
            ((y₁ t - 1) ^ 2 / t ^ 2) * (0 * y₁ t + (-((n + 1 : ℝ) ^ 2) / 2) / y₁ t) +
            2 * y₁ t / t + 0 * y₁ t * (y₁ t + 1) / (y₁ t - 1)) μ :=
        (((((contDiffAt_const.div (contDiffAt_const.mul hy₁_c2)
              (mul_ne_zero two_ne_zero hy₁_0)).add
            (contDiffAt_const.div (hy₁_c2.sub contDiffAt_const)
              (sub_ne_zero.mpr hy₁_1))).mul (hd1_c2.pow 2)).sub
            (hd1_c2.div ht_c2 hμ.ne')).add
            (((hy₁_c2.sub contDiffAt_const).pow 2).div (ht_c2.pow 2) (pow_ne_zero 2 hμ.ne') |>.mul
              ((contDiffAt_const.mul hy₁_c2).add
                (contDiffAt_const.div hy₁_c2 hy₁_0)))).add
            ((contDiffAt_const.mul hy₁_c2).div ht_c2 hμ.ne') |>.add
            (((contDiffAt_const.mul hy₁_c2).mul (hy₁_c2.add contDiffAt_const)).div
              (hy₁_c2.sub contDiffAt_const) (sub_ne_zero.mpr hy₁_1))
      refine hrhs.congr_of_eventuallyEq ?_
      filter_upwards [h_ev] with t ht
      have hpv := ht.2.2.2.2
      rw [isPainleveV_def] at hpv
      exact hpv
    have hd1_c3 : ContDiffAt ℝ 3 (deriv y₁) μ := contDiffAt_succ_of_deriv hd1_diff_ev hd2_c2
    exact contDiffAt_succ_of_deriv hy₁_diff_ev hd1_c3
  have hd1_c3 : ContDiffAt ℝ 3 (deriv y₁) μ :=
    (hy₁_c4.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hy₁_c3' : ContDiffAt ℝ 3 y₁ μ := hy₁
  have hy₁_sub : y₁ μ - 1 ≠ 0 := sub_ne_zero.mpr hy₁_1
  have hb_c3 : ContDiffAt ℝ 3 (betaFromPainleveFirst n y₁) μ := by
    have hnum : ContDiffAt ℝ 3 (fun t ↦ (n + 1 : ℝ) - (3 * (n : ℝ) + 1) * y₁ t +
        2 * (n : ℝ) * (y₁ t) ^ 2 + t * deriv y₁ t) μ :=
      (((contDiffAt_const.sub (contDiffAt_const.mul hy₁_c3')).add
        (contDiffAt_const.mul (hy₁_c3'.pow 2))).add (contDiffAt_id.mul hd1_c3))
    have hden : ContDiffAt ℝ 3 (fun t ↦ 2 * y₁ t * (y₁ t - 1)) μ :=
      (contDiffAt_const.mul hy₁_c3').mul (hy₁_c3'.sub contDiffAt_const)
    exact hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero hy₁_0) hy₁_sub)
  have hg_c3 : ContDiffAt ℝ 3 (gammaFromPainleveFirst y₁) μ :=
    (contDiffAt_id.mul hy₁_c3').div (hy₁_c3'.sub contDiffAt_const) hy₁_sub
  have hg_sub_ne : gammaFromPainleveFirst y₁ μ - μ ≠ 0 := by
    simp only [gammaFromPainleveFirst]
    rw [div_sub' hy₁_sub]
    exact div_ne_zero (by ring_nf; exact hμ.ne') hy₁_sub
  have hγ_c3 : ContDiffAt ℝ 3 (gammaPredFromPainleveFirst n y₁) μ :=
    contDiffAt_id.add
      ((contDiffAt_id.mul ((hb_c3.sub contDiffAt_const).pow 2)).div
        (hg_c3.sub contDiffAt_id) hg_sub_ne)
  have hγ_c2 : ContDiffAt ℝ 2 (gammaPredFromPainleveFirst n y₁) μ :=
    hγ_c3.of_le (by norm_num)
  have htoda_ev : ∀ᶠ t in 𝓝 μ,
      t * deriv (gammaPredFromPainleveFirst n y₁) t =
        (2 * betaFromPainleveFirst n y₁ t - (n : ℝ) + 1) *
          gammaPredFromPainleveFirst n y₁ t - t * (n : ℝ) := by
    filter_upwards [h_ev] with t ht
    exact (painleveFirst_toda_at ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2).2.2.2.2.2.2
  have htoda_μ := painleveFirst_toda_at hμ hy₁ hy₁_0 hy₁_1 hpv₁.self_of_nhds
  obtain ⟨hy₂_gt, hy₂_lt, _, hγ_rec, hβ_rec, hg_rec, hpv₂⟩ :=
    painleveSecond_of_toda_data (n := n) hz hγ_c2 htoda_μ.1 hγ_pos hγ_lt
      htoda_μ.2.2.2.1 htoda_ev htoda_μ.2.2.2.2.2.1
  have hy₂_c3 : ContDiffAt ℝ 3 y₂ z := by
    have hu_pos : 0 < μ - gammaPredFromPainleveFirst n y₁ μ := sub_pos.mpr hγ_lt
    have hs_pos : 0 < Real.sqrt (μ - gammaPredFromPainleveFirst n y₁ μ) := Real.sqrt_pos.mpr hu_pos
    have hsq_c3 : ContDiffAt ℝ 3 (fun w : ℝ ↦ w ^ 2) z := contDiffAt_id.pow 2
    have hu_c3 : ContDiffAt ℝ 3 (fun w : ℝ ↦ w ^ 2 - gammaPredFromPainleveFirst n y₁ (w ^ 2)) z :=
      hsq_c3.sub (hγ_c3.comp (f := fun w : ℝ ↦ w ^ 2) z hsq_c3)
    have hs_c3 : ContDiffAt ℝ 3
        (fun w ↦ Real.sqrt (w ^ 2 - gammaPredFromPainleveFirst n y₁ (w ^ 2))) z :=
      hu_c3.sqrt hu_pos.ne'
    exact (hs_c3.sub contDiffAt_id).div (hs_c3.add contDiffAt_id) (by linarith)
  have h2to1 : painleveSecondToFirst n y₂ μ = y₁ μ := by
    have hsq : Real.sqrt μ = z := Real.sqrt_sq hz.le
    have hsq_z : Real.sqrt (z ^ 2) = z := Real.sqrt_sq hz.le
    have hy₂_0 : y₂ z ≠ 0 := hy₂_lt.ne
    have hW_eq : ((n : ℝ) * (y₂ z ^ 2 - 1) + 2 * z * deriv y₂ z) ^ 2 / (64 * y₂ z ^ 2) =
        μ - gammaFromPainleveFirst y₁ μ := by
      change gammaSuccFromPainleveSecond n y₂ (z ^ 2) = gammaFromPainleveFirst y₁ μ at hg_rec
      simp only [gammaSuccFromPainleveSecond, hsq_z] at hg_rec
      linarith
    have h64 : 64 * y₂ z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy₂_0)
    have hW_sq : ((n : ℝ) * (y₂ z ^ 2 - 1) + 2 * z * deriv y₂ z) ^ 2 =
        64 * y₂ z ^ 2 * (μ - gammaFromPainleveFirst y₁ μ) := by
      rw [← hW_eq]
      field_simp [h64]
    simp only [painleveSecondToFirst, hsq, hW_sq, gammaFromPainleveFirst]
    field_simp [h64, hμ.ne', hy₁_sub]
    ring
  exact ⟨hy₂_gt, hy₂_lt, hy₂_c3, hpv₂, hγ_rec, hβ_rec, hg_rec, h2to1⟩

/-- Round-trip Bäcklund recovery: `painleveFirstToSecond n (painleveFirstSol n) z` recovers the
concrete second Painlevé V solution `painleveSecondSol n z` for `z > 0`. -/
theorem painleveFirstToSecond_painleveFirstSol (n : ℕ) {z : ℝ} (hz : 0 < z) :
    gammaPredFromPainleveFirst n (painleveFirstSol n) (z ^ 2) = gammaCoeff (z ^ 2) n ∧
    painleveFirstToSecond n (painleveFirstSol n) z = painleveSecondSol n z := by
  have hμ : 0 < z ^ 2 := sq_pos_of_pos hz
  have hg_lt : gammaCoeff (z ^ 2) (n + 1) < z ^ 2 := gammaCoeff_lt_mu hμ (Nat.succ_pos n)
  have hg_sub : gammaCoeff (z ^ 2) (n + 1) - z ^ 2 ≠ 0 := (sub_neg.mpr hg_lt).ne
  have hg1 : gammaFromPainleveFirst (painleveFirstSol n) (z ^ 2) = gammaCoeff (z ^ 2) (n + 1) := by
    have hp1 : painleveFirstSol n (z ^ 2) - 1 ≠ 0 :=
      sub_ne_zero.mpr (painleveFirstSol_ne_one hμ n)
    simp only [gammaFromPainleveFirst]
    rw [painleveFirstSol_def] at hp1 ⊢
    field_simp [hg_sub, hp1]
    ring
  have hb1 : betaFromPainleveFirst n (painleveFirstSol n) (z ^ 2) = betaCoeff (z ^ 2) n := by
    simpa [betaFromPainleveFirst] using (betaCoeff_eq_painleveFirst hμ n).symm
  have hγ : gammaPredFromPainleveFirst n (painleveFirstSol n) (z ^ 2) = gammaCoeff (z ^ 2) n := by
    simp only [gammaPredFromPainleveFirst, hg1, hb1]
    field_simp [hg_sub]
    linear_combination -(laguerre_freud_second hμ n)
  refine ⟨hγ, ?_⟩
  simp only [painleveFirstToSecond, painleveSecondSol, hγ]

private example :
    IsPainleveV (((1 : ℕ) : ℝ) ^ 2 / 8) (-(((1 : ℕ) : ℝ) ^ 2) / 8) 0 (-8)
      (painleveSecondSol 1) 1 ∧
    IsPainleveV 0 (-(((1 : ℕ) + 1 : ℝ) ^ 2) / 2) 2 0
      (painleveSecondToFirst 1 (painleveSecondSol 1)) 1 ∧
    IsPainleveV (((1 : ℕ) : ℝ) ^ 2 / 8) (-(((1 : ℕ) : ℝ) ^ 2) / 8) 0 (-8)
      (painleveFirstToSecond 1 (painleveFirstSol 1)) 1 := by
  have hz : (0 : ℝ) < 1 := one_pos
  have hμ : (0 : ℝ) < (1 : ℝ) ^ 2 := by norm_num
  have hy2_c3 : ContDiffAt ℝ 3 (painleveSecondSol 1) 1 := contDiffAt_painleveSecondSol le_rfl hz 3
  have hy2_0 : painleveSecondSol 1 1 ≠ 0 := (painleveSecondSol_lt_zero le_rfl hz).ne
  have hy2_1 : painleveSecondSol 1 1 ≠ 1 := by linarith [painleveSecondSol_lt_zero le_rfl hz]
  have hy2_pv : ∀ᶠ w in 𝓝 (1 : ℝ),
      IsPainleveV (((1 : ℕ) : ℝ) ^ 2 / 8) (-(((1 : ℕ) : ℝ) ^ 2) / 8) 0 (-8)
        (painleveSecondSol 1) w := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact painleveSecondSol_isPainleveV le_rfl hw
  obtain ⟨hW_ne, hW_nondeg, _⟩ := painleveSecondToFirst_painleveSecondSol le_rfl hz
  have hfwd := painleveSecond_equiv_painleveFirst hz hy2_c3 hy2_0 hy2_1 hW_ne hW_nondeg hy2_pv
  have hy1_c3 : ContDiffAt ℝ 3 (painleveFirstSol 1) ((1 : ℝ) ^ 2) := by
    have hgc3 : ContDiffAt ℝ 3 (fun t ↦ gammaCoeff t (1 + 1)) ((1 : ℝ) ^ 2) :=
      contDiffAt_gammaCoeff hμ (1 + 1) 3
    have hden : gammaCoeff ((1 : ℝ) ^ 2) (1 + 1) - (1 : ℝ) ^ 2 ≠ 0 :=
      (sub_neg.mpr (gammaCoeff_lt_mu hμ (Nat.succ_pos 1))).ne
    exact hgc3.div (hgc3.sub contDiffAt_id) hden
  have hy1_pv : ∀ᶠ t in 𝓝 ((1 : ℝ) ^ 2),
      IsPainleveV 0 (-(((1 : ℕ) + 1 : ℝ) ^ 2) / 2) 2 0 (painleveFirstSol 1) t := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht
    exact painleveFirstSol_isPainleveV ht 1
  have hγ_eq := (painleveFirstToSecond_painleveFirstSol 1 hz).1
  have hbwd := painleveFirst_equiv_painleveSecond hz hy1_c3
    (painleveFirstSol_ne_zero hμ 1) (painleveFirstSol_ne_one hμ 1) hy1_pv
    (hγ_eq ▸ gammaCoeff_pos hμ le_rfl) (hγ_eq ▸ gammaCoeff_lt_mu hμ le_rfl)
  refine ⟨painleveSecondSol_isPainleveV le_rfl hz, ?_, hbwd.2.2.2.1⟩
  simpa using hfwd.2.2.2.2.1

end Papers.arxiv_2609_35895
