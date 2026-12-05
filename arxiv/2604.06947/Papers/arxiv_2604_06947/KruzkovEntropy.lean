module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Continuum dynamics from quantised interaction rules", arXiv:2604.06947,
   https://arxiv.org/abs/2604.06947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2604_06947.ConservationAndDimension
public import Papers.arxiv_2604_06947.StabilityAndErrata

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Discrete Kružkov Entropy Inequality, Time-Continuity, and BV Bounds

Core discrete-to-continuum a priori estimates for Theorem 2.7 of
Park, Ha, and Kang (`arXiv:2604.06947`):
1. Discrete Kružkov numerical entropy flux `kruzkovCountFlux` and Crandall–Majda cell entropy
   inequality (`discrete_kruzkov_entropy_ineq`, `reconstructed_kruzkov_entropy_ineq`).
2. Discrete $\ell^1$ time-continuity (`l1DistInt_fqnmStep1D_self_le`,
   `l1DistInt_fqnmTraj1D_diff_le`).
3. Piecewise-constant space-time reconstruction `fqnmSpaceTimeField` with uniform $L^\infty$ bound,
   uniform $L^1([-R, R])$ time-continuity (`fqnmSpaceTimeField_l1_Icc_time_le`), and uniform
   spatial bounded variation (`eVariationOn_fqnmSpaceTimeField_Icc_le`).

## Main declarations

- `Papers.arxiv_2604_06947.kruzkovCountFlux`,
  `Papers.arxiv_2604_06947.discrete_kruzkov_entropy_ineq`,
  `Papers.arxiv_2604_06947.discrete_kruzkov_entropy_dissipation`,
  `Papers.arxiv_2604_06947.classicalKruzkovFlux`,
  `Papers.arxiv_2604_06947.classicalKruzkovFlux_self`,
  `Papers.arxiv_2604_06947.abs_classicalKruzkovFlux_sub_self_le`,
  `Papers.arxiv_2604_06947.reconstructed_kruzkov_entropy_ineq`.
- `Papers.arxiv_2604_06947.abs_sub_le_of_monotone_step_le_one`,
  `Papers.arxiv_2604_06947.l1DistInt_fqnmStep1D_self_le`,
  `Papers.arxiv_2604_06947.l1DistInt_fqnmTraj1D_diff_le`.
- `Papers.arxiv_2604_06947.fqnmSpaceTimeField`,
  `Papers.arxiv_2604_06947.fqnmSpaceTimeField_measurable`,
  `Papers.arxiv_2604_06947.fqnmSpaceTimeField_abs_le`,
  `Papers.arxiv_2604_06947.fqnmSpaceTimeField_l1_period_time_le`,
  `Papers.arxiv_2604_06947.fqnmSpaceTimeField_l1_Icc_time_le`,
  `Papers.arxiv_2604_06947.eVariationOn_fqnmSpaceTimeField_Icc_le`.

## Source correspondence

- `main.tex` (`arXiv:2604.06947`, Section 2.2):
  - `\label{thm:convergence}`: discrete Kružkov entropy inequalities, time-continuity, and TVD
    compactness estimates.

## Formalization Notes

None in this module (builds on the repaired CFL stability condition in
`Papers/arxiv_2604_06947/StabilityAndErrata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2604_06947

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology

/-! ### 1. Discrete Kružkov Entropy Inequality (Crandall–Majda) -/

section DiscreteKruzkovEntropy

/-- Discrete Kružkov numerical entropy flux at integer level $c \in \mathbb{Z}$:
$G_c(q_L, q_R) = \Phi(q_L \vee c, q_R \vee c) - \Phi(q_L \wedge c, q_R \wedge c)$. -/
def kruzkovCountFlux (Φ : ℤ → ℤ → ℤ) (c qL qR : ℤ) : ℤ :=
  Φ (max qL c) (max qR c) - Φ (min qL c) (min qR c)

theorem kruzkovCountFlux_def (Φ : ℤ → ℤ → ℤ) (c qL qR : ℤ) :
    kruzkovCountFlux Φ c qL qR = Φ (max qL c) (max qR c) - Φ (min qL c) (min qR c) := rfl

private lemma abs_sub_eq_max_sub_min_int (a c : ℤ) :
    |a - c| = max a c - min a c := by
  rcases le_total a c with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h, min_eq_left h]; omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h, min_eq_right h]

/-- **Discrete Kružkov entropy inequality (Crandall–Majda)**:
For any monotone 1D FQNM update `fqnmStep1D Φ` and every integer cutoff $c \in \mathbb{Z}$,
$|q_i^{n+1} - c| \le |q_i^n - c| - (G_c(q_i^n, q_{i+1}^n) - G_c(q_{i-1}^n, q_i^n))$. -/
theorem discrete_kruzkov_entropy_ineq {N : ℕ} {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ)) (q : ZMod N → ℤ) (c : ℤ) (i : ZMod N) :
    |fqnmStep1D Φ q i - c| ≤
      |q i - c| - (kruzkovCountFlux Φ c (q i) (q (i + 1)) -
        kruzkovCountFlux Φ c (q (i - 1)) (q i)) := by
  let qMax : ZMod N → ℤ := fun j ↦ max (q j) c
  let qMin : ZMod N → ℤ := fun j ↦ min (q j) c
  have hleMax : q ≤ qMax := fun j ↦ le_max_left (q j) c
  have hcMax : (fun _ : ZMod N ↦ c) ≤ qMax := fun j ↦ le_max_right (q j) c
  have hminLe : qMin ≤ q := fun j ↦ min_le_left (q j) c
  have hminC : qMin ≤ fun _ : ZMod N ↦ c := fun j ↦ min_le_right (q j) c
  have hstepMax : max (fqnmStep1D Φ q i) c ≤ fqnmStep1D Φ qMax i :=
    max_le (hmono hleMax i) (by simpa [fqnmStep1D_const] using hmono hcMax i)
  have hstepMin : fqnmStep1D Φ qMin i ≤ min (fqnmStep1D Φ q i) c :=
    le_min (hmono hminLe i) (by simpa [fqnmStep1D_const] using hmono hminC i)
  rw [abs_sub_eq_max_sub_min_int (fqnmStep1D Φ q i) c, abs_sub_eq_max_sub_min_int (q i) c]
  have hsub :
      fqnmStep1D Φ qMax i - fqnmStep1D Φ qMin i =
      (max (q i) c - min (q i) c) -
        (kruzkovCountFlux Φ c (q i) (q (i + 1)) - kruzkovCountFlux Φ c (q (i - 1)) (q i)) := by
    simp only [fqnmStep1D_def, kruzkovCountFlux_def, qMax, qMin]
    ring
  linarith

/-- Total discrete Kružkov entropy dissipation on a periodic grid:
$\sum_i |q_i^{n+1} - c| \le \sum_i |q_i^n - c|$ for every $c \in \mathbb{Z}$. -/
theorem discrete_kruzkov_entropy_dissipation {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ)) (q : ZMod N → ℤ) (c : ℤ) :
    ∑ i : ZMod N, |fqnmStep1D Φ q i - c| ≤ ∑ i : ZMod N, |q i - c| := by
  calc
    ∑ i : ZMod N, |fqnmStep1D Φ q i - c|
      ≤ ∑ i : ZMod N,
          (|q i - c| - (kruzkovCountFlux Φ c (q i) (q (i + 1)) -
            kruzkovCountFlux Φ c (q (i - 1)) (q i))) :=
        Finset.sum_le_sum fun i _ ↦ discrete_kruzkov_entropy_ineq hmono q c i
    _ = ∑ i : ZMod N, |q i - c| := by
        have htel :
            ∑ x : ZMod N,
              (kruzkovCountFlux Φ c (q x) (q (x + 1)) -
                kruzkovCountFlux Φ c (q (x - 1)) (q x)) = 0 := by
          have h := sum_zmod_sub_pred (fun i ↦ kruzkovCountFlux Φ c (q i) (q (i + 1)))
          simpa only [sub_add_cancel] using h
        rw [Finset.sum_sub_distrib, htel, sub_zero]

/-- Classical continuous Kružkov numerical entropy flux at real cutoff $k \in \mathbb{R}$:
$Q_k(u_L, u_R) = \mathcal{F}(u_L \vee k, u_R \vee k) - \mathcal{F}(u_L \wedge k, u_R \wedge k)$. -/
def classicalKruzkovFlux (fPos fNeg : ℝ → ℝ) (k uL uR : ℝ) : ℝ :=
  classicalSplitFlux fPos fNeg (max uL k) (max uR k) -
    classicalSplitFlux fPos fNeg (min uL k) (min uR k)

theorem classicalKruzkovFlux_def (fPos fNeg : ℝ → ℝ) (k uL uR : ℝ) :
    classicalKruzkovFlux fPos fNeg k uL uR =
      classicalSplitFlux fPos fNeg (max uL k) (max uR k) -
        classicalSplitFlux fPos fNeg (min uL k) (min uR k) := rfl

/-- Consistency of `classicalKruzkovFlux` with the continuum Kružkov entropy flux
$\mathrm{sgn}(u - k)(f(u) - f(k))$ along the diagonal $u_L = u_R = u$. -/
theorem classicalKruzkovFlux_self {f fPos fNeg : ℝ → ℝ}
    (hsplit : ∀ u : ℝ, fPos u + fNeg u = f u) (k u : ℝ) :
    classicalKruzkovFlux fPos fNeg k u u = (if k ≤ u then (1 : ℝ) else -1) * (f u - f k) := by
  rw [classicalKruzkovFlux_def, classicalSplitFlux_def, classicalSplitFlux_def]
  by_cases hku : k ≤ u
  · simp only [hku, ↓reduceIte, max_eq_left hku, min_eq_right hku]
    linear_combination hsplit u - hsplit k
  · have huk : u ≤ k := le_of_not_ge hku
    simp only [hku, ↓reduceIte, max_eq_right huk, min_eq_left huk]
    linear_combination hsplit k - hsplit u

private lemma abs_max_sub_max_le (x y z : ℝ) : |max x y - max x z| ≤ |y - z| := by
  rcases le_total x y with hxy | hxy <;> rcases le_total x z with hxz | hxz
  · simp [max_eq_right hxy, max_eq_right hxz]
  · rw [max_eq_right hxy, max_eq_left hxz,
      abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr (hxz.trans hxy))]
    linarith
  · rw [max_eq_left hxy, max_eq_right hxz,
      abs_of_nonpos (sub_nonpos.mpr hxz), abs_of_nonpos (sub_nonpos.mpr (hxy.trans hxz))]
    linarith
  · simp [max_eq_left hxy, max_eq_left hxz]

private lemma abs_min_sub_min_le (x y z : ℝ) : |min x y - min x z| ≤ |y - z| := by
  rcases le_total x y with hxy | hxy <;> rcases le_total x z with hxz | hxz
  · simp [min_eq_left hxy, min_eq_left hxz]
  · rw [min_eq_left hxy, min_eq_right hxz,
      abs_of_nonneg (sub_nonneg.mpr hxz), abs_of_nonneg (sub_nonneg.mpr (hxz.trans hxy))]
    linarith
  · rw [min_eq_right hxy, min_eq_left hxz,
      abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (sub_nonpos.mpr (hxy.trans hxz))]
    linarith
  · simp [min_eq_right hxy, min_eq_right hxz]

/-- Off-diagonal Lipschitz bound for `classicalKruzkovFlux`: when `fNeg` is $\alpha$-Lipschitz
($\alpha \ge 0$), $|Q_k(u_L, u_R) - Q_k(u_L, u_L)| \le 2 \alpha |u_R - u_L|$. -/
theorem abs_classicalKruzkovFlux_sub_self_le {fPos fNeg : ℝ → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hlipNeg : ∀ x y : ℝ, |fNeg y - fNeg x| ≤ α * |y - x|)
    (k uL uR : ℝ) :
    |classicalKruzkovFlux fPos fNeg k uL uR - classicalKruzkovFlux fPos fNeg k uL uL| ≤
      2 * α * |uR - uL| := by
  rw [classicalKruzkovFlux_def, classicalKruzkovFlux_def,
    classicalSplitFlux_def, classicalSplitFlux_def,
    classicalSplitFlux_def, classicalSplitFlux_def]
  have hrew :
      (fPos (max uL k) + fNeg (max uR k) - (fPos (min uL k) + fNeg (min uR k))) -
        (fPos (max uL k) + fNeg (max uL k) - (fPos (min uL k) + fNeg (min uL k))) =
      (fNeg (max uR k) - fNeg (max uL k)) - (fNeg (min uR k) - fNeg (min uL k)) := by ring
  rw [hrew]
  have h1 : |fNeg (max uR k) - fNeg (max uL k)| ≤ α * |uR - uL| := by
    refine (hlipNeg (max uL k) (max uR k)).trans ?_
    rw [max_comm uR k, max_comm uL k]
    exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le k uR uL) hα
  have h2 : |fNeg (min uR k) - fNeg (min uL k)| ≤ α * |uR - uL| := by
    refine (hlipNeg (min uL k) (min uR k)).trans ?_
    rw [min_comm uR k, min_comm uL k]
    exact mul_le_mul_of_nonneg_left (abs_min_sub_min_le k uR uL) hα
  calc
    |(fNeg (max uR k) - fNeg (max uL k)) - (fNeg (min uR k) - fNeg (min uL k))|
      ≤ |fNeg (max uR k) - fNeg (max uL k)| + |fNeg (min uR k) - fNeg (min uL k)| :=
        abs_sub _ _
    _ ≤ α * |uR - uL| + α * |uR - uL| := add_le_add h1 h2
    _ = 2 * α * |uR - uL| := by ring

/-- Reconstructed discrete Kružkov entropy inequality at arbitrary real cutoff $k \in \mathbb{R}$:
approximating $k$ by the nearest quantised level $\delta c$ ($c = \mathrm{round}(k/\delta)$)
yields the cellwise Kružkov entropy inequality up to $\mathcal{O}(\delta)$ residual. -/
theorem reconstructed_kruzkov_entropy_ineq {N : ℕ} {fPos fNeg : ℝ → ℝ}
    {α dt dx δ : ℝ} (hδ : 0 < δ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hlipPos : ∀ x y : ℝ, |fPos y - fPos x| ≤ α * |y - x|)
    (hlipNeg : ∀ x y : ℝ, |fNeg y - fNeg x| ≤ α * |y - x|)
    (hmono : Monotone (fqnmStep1D (N := N)
      (countFlux (transferPos fPos dt dx δ) (transferNeg fNeg dt dx δ))))
    (q : ZMod N → ℤ) (k : ℝ) (i : ZMod N) :
    let ϕPos := transferPos fPos dt dx δ
    let ϕNeg := transferNeg fNeg dt dx δ
    let u := reconstruct δ q
    let uNext := reconstruct δ (fqnmStep1D (countFlux ϕPos ϕNeg) q)
    |uNext i - k| - |u i - k| +
      (dt / dx) * (classicalKruzkovFlux fPos fNeg k (u i) (u (i + 1)) -
        classicalKruzkovFlux fPos fNeg k (u (i - 1)) (u i)) ≤
    (5 + 4 * (α * (dt / dx))) * δ := by
  dsimp only
  set ϕPos := transferPos fPos dt dx δ
  set ϕNeg := transferNeg fNeg dt dx δ
  set Φ := countFlux ϕPos ϕNeg
  set u := reconstruct δ q
  set uNext := reconstruct δ (fqnmStep1D Φ q)
  let c : ℤ := round (k / δ)
  have hc_err : |δ * (c : ℝ) - k| ≤ δ / 2 := by
    have hr : |k / δ - (c : ℝ)| ≤ 1 / 2 := abs_sub_round (k / δ)
    calc
      |δ * (c : ℝ) - k| = |δ * ((c : ℝ) - k / δ)| := by
        congr 1; field_simp [hδ.ne']
      _ = δ * |k / δ - (c : ℝ)| := by
        rw [abs_mul, abs_of_pos hδ, abs_sub_comm]
      _ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hr hδ.le
      _ = δ / 2 := by ring
  have hkruz := discrete_kruzkov_entropy_ineq hmono q c i
  have hkruz_scaled :
      |uNext i - δ * (c : ℝ)| - |u i - δ * (c : ℝ)| +
        δ * ((kruzkovCountFlux Φ c (q i) (q (i + 1)) : ℝ) -
          (kruzkovCountFlux Φ c (q (i - 1)) (q i) : ℝ)) ≤ 0 := by
    have hcast :
        ((|fqnmStep1D Φ q i - c| : ℤ) : ℝ) ≤
          ((|q i - c| - (kruzkovCountFlux Φ c (q i) (q (i + 1)) -
            kruzkovCountFlux Φ c (q (i - 1)) (q i)) : ℤ) : ℝ) :=
      Int.cast_le.mpr hkruz
    push_cast at hcast
    have hmul := mul_le_mul_of_nonneg_left hcast hδ.le
    have hu1 : |uNext i - δ * (c : ℝ)| = δ * |(fqnmStep1D Φ q i : ℝ) - (c : ℝ)| := by
      simp only [uNext, reconstruct_def, ← mul_sub, abs_mul, abs_of_pos hδ]
    have hu0 : |u i - δ * (c : ℝ)| = δ * |(q i : ℝ) - (c : ℝ)| := by
      simp only [u, reconstruct_def, ← mul_sub, abs_mul, abs_of_pos hδ]
    rw [hu1, hu0]
    linarith
  have hflux_approx : ∀ a b : ℤ,
      |(dt / dx) * classicalKruzkovFlux fPos fNeg k (δ * (a : ℝ)) (δ * (b : ℝ)) -
        δ * (kruzkovCountFlux Φ c a b : ℝ)| ≤ (2 + 2 * (α * (dt / dx))) * δ := by
    intro a b
    have hround_term :
        |δ * (kruzkovCountFlux Φ c a b : ℝ) -
          (dt / dx) * classicalKruzkovFlux fPos fNeg (δ * (c : ℝ))
            (δ * (a : ℝ)) (δ * (b : ℝ))| ≤ 2 * δ := by
      have hdecomp :
          δ * (kruzkovCountFlux Φ c a b : ℝ) -
            (dt / dx) * classicalKruzkovFlux fPos fNeg (δ * (c : ℝ))
              (δ * (a : ℝ)) (δ * (b : ℝ)) =
          δ * ((ϕPos (max a c) : ℝ) -
            fPos (δ * ((max a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) +
          δ * ((ϕNeg (max b c) : ℝ) -
            fNeg (δ * ((max b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) -
          δ * ((ϕPos (min a c) : ℝ) -
            fPos (δ * ((min a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) -
          δ * ((ϕNeg (min b c) : ℝ) -
            fNeg (δ * ((min b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) := by
        simp only [kruzkovCountFlux_def, Φ, countFlux_def, classicalKruzkovFlux_def,
          classicalSplitFlux_def, Int.cast_sub, Int.cast_add, Int.cast_max, Int.cast_min,
          mul_max_of_nonneg _ _ hδ.le, mul_min_of_nonneg _ _ hδ.le]
        have hmul : ∀ z : ℝ, (dt / dx) * z = δ * (z * (dt / dx) * δ⁻¹) := fun z ↦ by
          calc (dt / dx) * z = (δ * δ⁻¹) * ((dt / dx) * z) := by
                rw [mul_inv_cancel₀ hδ.ne', one_mul]
            _ = δ * (z * (dt / dx) * δ⁻¹) := by ring
        simp only [mul_sub, mul_add]
        rw [hmul (fPos (max (δ * (a : ℝ)) (δ * (c : ℝ)))),
          hmul (fNeg (max (δ * (b : ℝ)) (δ * (c : ℝ)))),
          hmul (fPos (min (δ * (a : ℝ)) (δ * (c : ℝ)))),
          hmul (fNeg (min (δ * (b : ℝ)) (δ * (c : ℝ))))]
        ring
      rw [hdecomp]
      have e1 := transferPos_residual_bound fPos dt dx δ (max a c)
      have e2 := transferNeg_residual_bound fNeg dt dx δ (max b c)
      have e3 := transferPos_residual_bound fPos dt dx δ (min a c)
      have e4 := transferNeg_residual_bound fNeg dt dx δ (min b c)
      calc
        |δ * ((ϕPos (max a c) : ℝ) - fPos (δ * ((max a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) +
            δ * ((ϕNeg (max b c) : ℝ) - fNeg (δ * ((max b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) -
            δ * ((ϕPos (min a c) : ℝ) - fPos (δ * ((min a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) -
            δ * ((ϕNeg (min b c) : ℝ) - fNeg (δ * ((min b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)|
          ≤ |δ * ((ϕPos (max a c) : ℝ) - fPos (δ * ((max a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) +
              δ * ((ϕNeg (max b c) : ℝ) - fNeg (δ * ((max b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) -
              δ * ((ϕPos (min a c) : ℝ) - fPos (δ * ((min a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)| +
            |δ * ((ϕNeg (min b c) : ℝ) - fNeg (δ * ((min b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)| :=
            abs_sub _ _
        _ ≤ |δ * ((ϕPos (max a c) : ℝ) - fPos (δ * ((max a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) +
              δ * ((ϕNeg (max b c) : ℝ) - fNeg (δ * ((max b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)| +
            |δ * ((ϕPos (min a c) : ℝ) - fPos (δ * ((min a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)| +
            |δ * ((ϕNeg (min b c) : ℝ) - fNeg (δ * ((min b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)| := by
            linarith [abs_sub
              (δ * ((ϕPos (max a c) : ℝ) - fPos (δ * ((max a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹) +
                δ * ((ϕNeg (max b c) : ℝ) - fNeg (δ * ((max b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹))
              (δ * ((ϕPos (min a c) : ℝ) - fPos (δ * ((min a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹))]
        _ ≤ |δ * ((ϕPos (max a c) : ℝ) - fPos (δ * ((max a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)| +
            |δ * ((ϕNeg (max b c) : ℝ) - fNeg (δ * ((max b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)| +
            |δ * ((ϕPos (min a c) : ℝ) - fPos (δ * ((min a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)| +
            |δ * ((ϕNeg (min b c) : ℝ) - fNeg (δ * ((min b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹)| := by
            linarith [abs_add_le
              (δ * ((ϕPos (max a c) : ℝ) - fPos (δ * ((max a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹))
              (δ * ((ϕNeg (max b c) : ℝ) - fNeg (δ * ((max b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹))]
        _ = δ * |(ϕPos (max a c) : ℝ) - fPos (δ * ((max a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹| +
            δ * |(ϕNeg (max b c) : ℝ) - fNeg (δ * ((max b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹| +
            δ * |(ϕPos (min a c) : ℝ) - fPos (δ * ((min a c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹| +
            δ * |(ϕNeg (min b c) : ℝ) - fNeg (δ * ((min b c : ℤ) : ℝ)) * (dt / dx) * δ⁻¹| := by
            simp only [abs_mul, abs_of_pos hδ]
        _ ≤ δ * (1 / 2) + δ * (1 / 2) + δ * (1 / 2) + δ * (1 / 2) := by nlinarith
        _ = 2 * δ := by ring
    have hlip_k :
        |classicalKruzkovFlux fPos fNeg k (δ * (a : ℝ)) (δ * (b : ℝ)) -
          classicalKruzkovFlux fPos fNeg (δ * (c : ℝ)) (δ * (a : ℝ)) (δ * (b : ℝ))| ≤
        2 * α * δ := by
      have hα0 : 0 ≤ α := by
        have h0 := (abs_nonneg (fPos 1 - fPos 0)).trans (hlipPos 0 1)
        simpa using h0
      rw [classicalKruzkovFlux_def, classicalKruzkovFlux_def, classicalSplitFlux_def,
        classicalSplitFlux_def, classicalSplitFlux_def, classicalSplitFlux_def]
      have h1 := (hlipPos (max (δ * (a : ℝ)) (δ * (c : ℝ))) (max (δ * (a : ℝ)) k)).trans
        (mul_le_mul_of_nonneg_left (abs_max_sub_max_le (δ * (a : ℝ)) k (δ * (c : ℝ))) hα0)
      have h2 := (hlipNeg (max (δ * (b : ℝ)) (δ * (c : ℝ))) (max (δ * (b : ℝ)) k)).trans
        (mul_le_mul_of_nonneg_left (abs_max_sub_max_le (δ * (b : ℝ)) k (δ * (c : ℝ))) hα0)
      have h3 := (hlipPos (min (δ * (a : ℝ)) (δ * (c : ℝ))) (min (δ * (a : ℝ)) k)).trans
        (mul_le_mul_of_nonneg_left (abs_min_sub_min_le (δ * (a : ℝ)) k (δ * (c : ℝ))) hα0)
      have h4 := (hlipNeg (min (δ * (b : ℝ)) (δ * (c : ℝ))) (min (δ * (b : ℝ)) k)).trans
        (mul_le_mul_of_nonneg_left (abs_min_sub_min_le (δ * (b : ℝ)) k (δ * (c : ℝ))) hα0)
      have hdiff4 :
          (fPos (max (δ * (a : ℝ)) k) + fNeg (max (δ * (b : ℝ)) k) -
            (fPos (min (δ * (a : ℝ)) k) + fNeg (min (δ * (b : ℝ)) k))) -
          (fPos (max (δ * (a : ℝ)) (δ * (c : ℝ))) + fNeg (max (δ * (b : ℝ)) (δ * (c : ℝ))) -
            (fPos (min (δ * (a : ℝ)) (δ * (c : ℝ))) + fNeg (min (δ * (b : ℝ)) (δ * (c : ℝ))))) =
          (fPos (max (δ * (a : ℝ)) k) - fPos (max (δ * (a : ℝ)) (δ * (c : ℝ)))) +
          (fNeg (max (δ * (b : ℝ)) k) - fNeg (max (δ * (b : ℝ)) (δ * (c : ℝ)))) -
          (fPos (min (δ * (a : ℝ)) k) - fPos (min (δ * (a : ℝ)) (δ * (c : ℝ)))) -
          (fNeg (min (δ * (b : ℝ)) k) - fNeg (min (δ * (b : ℝ)) (δ * (c : ℝ)))) := by ring
      rw [hdiff4, abs_sub_comm k (δ * (c : ℝ))] at *
      have htri :
          |(fPos (max (δ * (a : ℝ)) k) - fPos (max (δ * (a : ℝ)) (δ * (c : ℝ)))) +
              (fNeg (max (δ * (b : ℝ)) k) - fNeg (max (δ * (b : ℝ)) (δ * (c : ℝ)))) -
              (fPos (min (δ * (a : ℝ)) k) - fPos (min (δ * (a : ℝ)) (δ * (c : ℝ)))) -
              (fNeg (min (δ * (b : ℝ)) k) - fNeg (min (δ * (b : ℝ)) (δ * (c : ℝ))))| ≤
            |fPos (max (δ * (a : ℝ)) k) - fPos (max (δ * (a : ℝ)) (δ * (c : ℝ)))| +
            |fNeg (max (δ * (b : ℝ)) k) - fNeg (max (δ * (b : ℝ)) (δ * (c : ℝ)))| +
            |fPos (min (δ * (a : ℝ)) k) - fPos (min (δ * (a : ℝ)) (δ * (c : ℝ)))| +
            |fNeg (min (δ * (b : ℝ)) k) - fNeg (min (δ * (b : ℝ)) (δ * (c : ℝ)))| := by
        linarith [abs_sub
          ((fPos (max (δ * (a : ℝ)) k) - fPos (max (δ * (a : ℝ)) (δ * (c : ℝ)))) +
            (fNeg (max (δ * (b : ℝ)) k) - fNeg (max (δ * (b : ℝ)) (δ * (c : ℝ)))) -
            (fPos (min (δ * (a : ℝ)) k) - fPos (min (δ * (a : ℝ)) (δ * (c : ℝ)))))
          (fNeg (min (δ * (b : ℝ)) k) - fNeg (min (δ * (b : ℝ)) (δ * (c : ℝ)))),
          abs_sub
            ((fPos (max (δ * (a : ℝ)) k) - fPos (max (δ * (a : ℝ)) (δ * (c : ℝ)))) +
              (fNeg (max (δ * (b : ℝ)) k) - fNeg (max (δ * (b : ℝ)) (δ * (c : ℝ)))))
            (fPos (min (δ * (a : ℝ)) k) - fPos (min (δ * (a : ℝ)) (δ * (c : ℝ)))),
          abs_add_le
            (fPos (max (δ * (a : ℝ)) k) - fPos (max (δ * (a : ℝ)) (δ * (c : ℝ))))
            (fNeg (max (δ * (b : ℝ)) k) - fNeg (max (δ * (b : ℝ)) (δ * (c : ℝ))))]
      nlinarith
    have hcfl : 0 ≤ dt / dx := div_nonneg hdt hdx.le
    calc
      |(dt / dx) * classicalKruzkovFlux fPos fNeg k (δ * (a : ℝ)) (δ * (b : ℝ)) -
          δ * (kruzkovCountFlux Φ c a b : ℝ)|
        ≤ |(dt / dx) * classicalKruzkovFlux fPos fNeg k (δ * (a : ℝ)) (δ * (b : ℝ)) -
            (dt / dx) * classicalKruzkovFlux fPos fNeg (δ * (c : ℝ))
              (δ * (a : ℝ)) (δ * (b : ℝ))| +
          |(dt / dx) * classicalKruzkovFlux fPos fNeg (δ * (c : ℝ))
              (δ * (a : ℝ)) (δ * (b : ℝ)) -
            δ * (kruzkovCountFlux Φ c a b : ℝ)| := abs_sub_le _ _ _
      _ = (dt / dx) * |classicalKruzkovFlux fPos fNeg k (δ * (a : ℝ)) (δ * (b : ℝ)) -
            classicalKruzkovFlux fPos fNeg (δ * (c : ℝ)) (δ * (a : ℝ)) (δ * (b : ℝ))| +
          |δ * (kruzkovCountFlux Φ c a b : ℝ) -
            (dt / dx) * classicalKruzkovFlux fPos fNeg (δ * (c : ℝ))
              (δ * (a : ℝ)) (δ * (b : ℝ))| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hcfl,
            abs_sub_comm ((dt / dx) * classicalKruzkovFlux fPos fNeg (δ * (c : ℝ))
              (δ * (a : ℝ)) (δ * (b : ℝ)))]
      _ ≤ (dt / dx) * (2 * α * δ) + 2 * δ :=
          add_le_add (mul_le_mul_of_nonneg_left hlip_k hcfl) hround_term
      _ = (2 + 2 * (α * (dt / dx))) * δ := by ring
  have hk0 : |uNext i - k| ≤ |uNext i - δ * (c : ℝ)| + δ / 2 := by
    linarith [abs_sub_le (uNext i) (δ * (c : ℝ)) k]
  have hk1 : |u i - δ * (c : ℝ)| ≤ |u i - k| + δ / 2 := by
    rw [abs_sub_comm (δ * (c : ℝ)) k] at hc_err
    linarith [abs_sub_le (u i) k (δ * (c : ℝ))]
  have hfR := (abs_le.mp (hflux_approx (q i) (q (i + 1)))).2
  have hfL := (abs_le.mp (hflux_approx (q (i - 1)) (q i))).1
  have hu_eq : ∀ j : ZMod N, u j = δ * (q j : ℝ) := fun _ ↦ rfl
  simp only [hu_eq, mul_sub] at hk1 hkruz_scaled ⊢
  linarith

end DiscreteKruzkovEntropy

/-! ### 2. Discrete $\ell^1$ Time-Continuity and Space-Time Reconstruction Bounds -/

section TimeContinuityAndReconstruction

/-- Any monotone map $\phi : \mathbb{Z} \to \mathbb{Z}$ with unit-step increment bound
$\phi(q + 1) - \phi(q) \le 1$ is $1$-Lipschitz: $|\phi(a) - \phi(b)| \le |a - b|$. -/
theorem abs_sub_le_of_monotone_step_le_one {ϕ : ℤ → ℤ} (hmono : Monotone ϕ)
    (hstep : ∀ q : ℤ, ϕ (q + 1) - ϕ q ≤ 1) (a b : ℤ) :
    |ϕ a - ϕ b| ≤ |a - b| := by
  have hle : ∀ x y : ℤ, x ≤ y → ϕ y - ϕ x ≤ y - x := by
    intro x y hxy
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = x + (k : ℤ) := ⟨(y - x).toNat, by omega⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hstep (x + (k : ℤ))
      have hcast : x + ((k + 1 : ℕ) : ℤ) = (x + (k : ℤ)) + 1 := by push_cast; ring
      rw [hcast]; omega
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono h)), abs_of_nonpos (sub_nonpos.mpr h)]
    have := hle a b h; omega
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle b a h

/-- **One-step $\ell^1$ time-continuity**:
$\|q^{n+1} - q^n\|_{\ell^1} \le 2\,\mathrm{TV}(q^n)$ whenever $\phi^+, -\phi^-$ are monotone with
unit-step increments bounded by $1$. -/
theorem l1DistInt_fqnmStep1D_self_le {N : ℕ} [NeZero N] {ϕPos ϕNeg : ℤ → ℤ}
    (hPos : Monotone ϕPos) (hNeg : Antitone ϕNeg)
    (hStepPos : ∀ q : ℤ, ϕPos (q + 1) - ϕPos q ≤ 1)
    (hStepNeg : ∀ q : ℤ, ϕNeg q - ϕNeg (q + 1) ≤ 1)
    (q : ZMod N → ℤ) :
    l1DistInt (fqnmStep1D (countFlux ϕPos ϕNeg) q) q ≤ 2 * tvInt q := by
  have hlipPos : ∀ a b : ℤ, |ϕPos a - ϕPos b| ≤ |a - b| :=
    abs_sub_le_of_monotone_step_le_one hPos hStepPos
  have hlipNeg : ∀ a b : ℤ, |ϕNeg a - ϕNeg b| ≤ |a - b| := by
    intro a b
    have hNeg_mono : Monotone (fun z ↦ -ϕNeg z) := fun x y hxy ↦ Int.neg_le_neg (hNeg hxy)
    have hNeg_step : ∀ z : ℤ, (-ϕNeg (z + 1)) - (-ϕNeg z) ≤ 1 := fun z ↦ by
      have := hStepNeg z; omega
    have h := abs_sub_le_of_monotone_step_le_one hNeg_mono hNeg_step a b
    have heq : |-ϕNeg a - -ϕNeg b| = |ϕNeg a - ϕNeg b| := by
      rw [← neg_add', abs_neg, sub_eq_add_neg]
    rwa [heq] at h
  calc
    l1DistInt (fqnmStep1D (countFlux ϕPos ϕNeg) q) q
      = ∑ i : ZMod N, |(ϕPos (q i) - ϕPos (q (i - 1))) + (ϕNeg (q (i + 1)) - ϕNeg (q i))| := by
        simp only [l1DistInt_def, fqnmStep1D_def, countFlux_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrew :
            q i - (ϕPos (q i) + ϕNeg (q (i + 1)) - (ϕPos (q (i - 1)) + ϕNeg (q i))) - q i =
            -((ϕPos (q i) - ϕPos (q (i - 1))) + (ϕNeg (q (i + 1)) - ϕNeg (q i))) := by ring
        rw [hrew, abs_neg]
    _ ≤ ∑ i : ZMod N, (|ϕPos (q i) - ϕPos (q (i - 1))| + |ϕNeg (q (i + 1)) - ϕNeg (q i)|) :=
        Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
    _ ≤ ∑ i : ZMod N, (|q i - q (i - 1)| + |q (i + 1) - q i|) :=
        Finset.sum_le_sum fun i _ ↦
          add_le_add (hlipPos (q i) (q (i - 1))) (hlipNeg (q (i + 1)) (q i))
    _ = (∑ i : ZMod N, |q i - q (i - 1)|) + (∑ i : ZMod N, |q (i + 1) - q i|) :=
        Finset.sum_add_distrib
    _ = 2 * tvInt q := by
        have hshift : ∑ i : ZMod N, |q i - q (i - 1)| = ∑ i : ZMod N, |q (i + 1) - q i| := by
          calc
            ∑ i : ZMod N, |q i - q (i - 1)|
              = ∑ i : ZMod N, |q (i - 1 + 1) - q (i - 1)| := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [sub_add_cancel]
            _ = ∑ i : ZMod N, |q (i + 1) - q i| :=
                Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ |q (i + 1) - q i|)
        rw [hshift, ← tvInt_def]
        ring

/-- **Multi-step $\ell^1$ time-Lipschitz bound**:
$\|q^m - q^n\|_{\ell^1} \le 2\,\mathrm{TV}(q^0)\,|m - n|$ for all $m, n \in \mathbb{N}$. -/
theorem l1DistInt_fqnmTraj1D_diff_le {N : ℕ} [NeZero N] {ϕPos ϕNeg : ℤ → ℤ}
    (hPos : Monotone ϕPos) (hNeg : Antitone ϕNeg)
    (hcfl : HasDiscreteCFLSlope ϕPos ϕNeg)
    (q₀ : ZMod N → ℤ) (m n : ℕ) :
    l1DistInt (fqnmTraj1D (countFlux ϕPos ϕNeg) q₀ m)
      (fqnmTraj1D (countFlux ϕPos ϕNeg) q₀ n) ≤
    2 * tvInt q₀ * |(m : ℤ) - (n : ℤ)| := by
  set Φ := countFlux ϕPos ϕNeg
  have hmono := monotone_fqnmStep1D (N := N) hPos hNeg hcfl
  have hStepPos : ∀ q : ℤ, ϕPos (q + 1) - ϕPos q ≤ 1 := hcfl.step_pos_le_one hNeg
  have hStepNeg : ∀ q : ℤ, ϕNeg q - ϕNeg (q + 1) ≤ 1 := hcfl.step_neg_le_one hPos
  have hle : ∀ a b : ℕ, a ≤ b → l1DistInt (fqnmTraj1D Φ q₀ a) (fqnmTraj1D Φ q₀ b) ≤
      2 * tvInt q₀ * ((b - a : ℕ) : ℤ) := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => simp
    | succ k ih =>
      have htri : l1DistInt (fqnmTraj1D Φ q₀ a) (fqnmTraj1D Φ q₀ (a + (k + 1))) ≤
          l1DistInt (fqnmTraj1D Φ q₀ a) (fqnmTraj1D Φ q₀ (a + k)) +
          l1DistInt (fqnmTraj1D Φ q₀ (a + k)) (fqnmTraj1D Φ q₀ (a + k + 1)) := by
        simp only [l1DistInt_def, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ abs_sub_le _ _ _
      have hstep1 : l1DistInt (fqnmTraj1D Φ q₀ (a + k)) (fqnmTraj1D Φ q₀ (a + k + 1)) ≤
          2 * tvInt q₀ := by
        rw [fqnmTraj1D_succ, l1DistInt_comm]
        exact (l1DistInt_fqnmStep1D_self_le hPos hNeg hStepPos hStepNeg _).trans
          (mul_le_mul_of_nonneg_left
            (tvInt_fqnmTraj1D_le hmono q₀ (a + k)) (by norm_num))
      have hih := ih (Nat.le_add_right a k)
      have hcast : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  rcases le_total m n with hmn | hnm
  · rw [abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr hmn)), neg_sub]
    have h1 := hle m n hmn
    have hcast : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Int.ofNat_sub hmn
    rwa [hcast] at h1
  · rw [l1DistInt_comm, abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hnm))]
    have h1 := hle n m hnm
    have hcast : ((m - n : ℕ) : ℤ) = (m : ℤ) - (n : ℤ) := Int.ofNat_sub hnm
    rwa [hcast] at h1

/-- Piecewise-constant space-time reconstruction $u_\Delta(t, x)$ of a periodic FQNM trajectory
with time step `dt`, cell width `dx`, and quantisation scale `δ`:
$u_\Delta(t, x) = \delta \, q^n_{\lfloor x / \Delta x \rfloor \bmod N}$ where
$n = \lfloor \max(t, 0) / \Delta t \rfloor$. -/
noncomputable def fqnmSpaceTimeField {N : ℕ} (dt dx δ : ℝ) (Φ : ℤ → ℤ → ℤ)
    (q₀ : ZMod N → ℤ) (t x : ℝ) : ℝ :=
  reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t 0 / dt⌋₊) (⌊x / dx⌋ : ZMod N)

theorem fqnmSpaceTimeField_def {N : ℕ} (dt dx δ : ℝ) (Φ : ℤ → ℤ → ℤ)
    (q₀ : ZMod N → ℤ) (t x : ℝ) :
    fqnmSpaceTimeField dt dx δ Φ q₀ t x =
      reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t 0 / dt⌋₊) (⌊x / dx⌋ : ZMod N) := rfl

private lemma measurable_intFloor : Measurable (fun x : ℝ ↦ ⌊x⌋) :=
  measurable_to_countable fun (y : ℝ) ↦ by
    have heq : (fun x : ℝ ↦ ⌊x⌋) ⁻¹' ({⌊y⌋} : Set ℤ) =
        Set.Ico ((⌊y⌋ : ℝ)) ((⌊y⌋ : ℝ) + 1) := by
      ext x; simp
    rw [heq]; exact measurableSet_Ico

private lemma natFloor_eq_toNat_floor (y : ℝ) : ⌊y⌋₊ = ⌊y⌋.toNat := by
  rcases le_total 0 y with hy | hy
  · rw [← Int.natCast_floor_eq_floor hy, Int.toNat_natCast]
  · have h1 : ⌊y⌋₊ = 0 := Nat.floor_of_nonpos hy
    have h2 : ⌊y⌋ ≤ 0 := Int.floor_nonpos hy
    omega

/-- Joint space-time Borel measurability of `fqnmSpaceTimeField`. -/
theorem fqnmSpaceTimeField_measurable {N : ℕ} [NeZero N] (dt dx δ : ℝ) (Φ : ℤ → ℤ → ℤ)
    (q₀ : ZMod N → ℤ) :
    Measurable (Function.uncurry (fqnmSpaceTimeField dt dx δ Φ q₀)) := by
  have hn : Measurable (fun p : ℝ × ℝ ↦ ⌊max p.1 0 / dt⌋₊) := by
    simp_rw [natFloor_eq_toNat_floor]
    exact (measurable_of_countable (f := fun z : ℤ ↦ z.toNat)).comp
      (measurable_intFloor.comp ((measurable_fst.max measurable_const).div_const dt))
  have hj : Measurable (fun p : ℝ × ℝ ↦ (⌊p.2 / dx⌋ : ZMod N)) :=
    (measurable_of_countable (f := fun z : ℤ ↦ (z : ZMod N))).comp
      (measurable_intFloor.comp (measurable_snd.div_const dx))
  have hpair : Measurable (fun p : ℝ × ℝ ↦
      (⌊max p.1 0 / dt⌋₊, (⌊p.2 / dx⌋ : ZMod N))) := hn.prodMk hj
  have heval : Measurable (fun idx : ℕ × ZMod N ↦
      reconstruct δ (fqnmTraj1D Φ q₀ idx.1) idx.2) :=
    measurable_of_countable _
  exact heval.comp hpair

/-- **Uniform $L^\infty$ stability of the space-time reconstruction**:
If $|q_i^0| \le M$ for all $i \in \mathbb{Z}/N\mathbb{Z}$ and $\delta \ge 0$, then
$|u_\Delta(t, x)| \le \delta M$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem fqnmSpaceTimeField_abs_le {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (dt dx : ℝ) (q₀ : ZMod N → ℤ) {M : ℤ} (hM : ∀ i : ZMod N, |q₀ i| ≤ M)
    (t x : ℝ) :
    |fqnmSpaceTimeField dt dx δ Φ q₀ t x| ≤ δ * (M : ℝ) := by
  rw [fqnmSpaceTimeField_def, reconstruct_def, abs_mul, abs_of_nonneg hδ]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  have hhi := fqnmTraj1D_le_sup' hmono q₀ ⌊max t 0 / dt⌋₊ (⌊x / dx⌋ : ZMod N)
  have hlo := inf'_le_fqnmTraj1D hmono q₀ ⌊max t 0 / dt⌋₊ (⌊x / dx⌋ : ZMod N)
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty q₀ ≤ M := by
    rw [Finset.sup'_le_iff]; intro j _; exact (abs_le.mp (hM j)).2
  have hinf : -M ≤ Finset.inf' Finset.univ Finset.univ_nonempty q₀ := by
    rw [Finset.le_inf'_iff]; intro j _; exact (abs_le.mp (hM j)).1
  rw [← Int.cast_abs]
  exact Int.cast_le.mpr (abs_le.mpr ⟨by omega, by omega⟩)

/-- **Uniform $L^1$ time-continuity over one spatial period $[0, N \Delta x)$**:
For all $0 \le t_1 \le t_2$ and positive $\Delta t, \Delta x, \delta > 0$,
$\sum_{j \in \mathrm{Fin}\,N} \Delta x \,
|u_\Delta(t_2, j \Delta x) - u_\Delta(t_1, j \Delta x)| \le$
$2 (\delta \, \mathrm{TV}(q^0)) \frac{\Delta x}{\Delta t} (t_2 - t_1 + \Delta t)$. -/
theorem fqnmSpaceTimeField_l1_period_time_le {N : ℕ} [NeZero N]
    {ϕPos ϕNeg : ℤ → ℤ} (hPos : Monotone ϕPos) (hNeg : Antitone ϕNeg)
    (hcfl : HasDiscreteCFLSlope ϕPos ϕNeg)
    {dt dx δ : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hδ : 0 < δ)
    (q₀ : ZMod N → ℤ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    let Φ := countFlux ϕPos ϕNeg
    ∑ j : Fin N, dx *
        |fqnmSpaceTimeField dt dx δ Φ q₀ t₂ ((j : ℝ) * dx) -
          fqnmSpaceTimeField dt dx δ Φ q₀ t₁ ((j : ℝ) * dx)| ≤
      2 * (δ * (tvInt q₀ : ℝ)) * (dx / dt) * (t₂ - t₁ + dt) := by
  dsimp only
  set Φ := countFlux ϕPos ϕNeg
  set n₁ := ⌊max t₁ 0 / dt⌋₊
  set n₂ := ⌊max t₂ 0 / dt⌋₊
  have hn₁₂ : n₁ ≤ n₂ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (max_le_max_right 0 ht) hdt.le)
  have hcell : ∀ j : Fin N, (⌊((j : ℝ) * dx) / dx⌋ : ZMod N) = (j.val : ZMod N) := by
    intro j
    rw [mul_div_cancel_right₀ _ hdx.ne', Int.floor_natCast, Int.cast_natCast]
  have hsum_zmod :
      ∑ j : Fin N, dx *
        |fqnmSpaceTimeField dt dx δ Φ q₀ t₂ ((j : ℝ) * dx) -
          fqnmSpaceTimeField dt dx δ Φ q₀ t₁ ((j : ℝ) * dx)| =
      dx * δ * (l1DistInt (fqnmTraj1D Φ q₀ n₂) (fqnmTraj1D Φ q₀ n₁) : ℝ) := by
    simp only [fqnmSpaceTimeField_def, hcell, reconstruct_def]
    have hfin :
        ∑ j : Fin N, dx * |δ * (fqnmTraj1D Φ q₀ n₂ (j.val : ZMod N) : ℝ) -
          δ * (fqnmTraj1D Φ q₀ n₁ (j.val : ZMod N) : ℝ)| =
        ∑ i : ZMod N, dx * |δ * (fqnmTraj1D Φ q₀ n₂ i : ℝ) -
          δ * (fqnmTraj1D Φ q₀ n₁ i : ℝ)| := by
      refine Finset.sum_bij (fun (j : Fin N) _ ↦ (j.val : ZMod N))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (by
          have := congrArg ZMod.val hab
          rwa [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at this))
        (fun i _ ↦ ⟨⟨i.val, ZMod.val_lt i⟩, Finset.mem_univ _, ZMod.natCast_zmod_val i⟩)
        (fun _ _ ↦ rfl)
    rw [hfin, l1DistInt_def, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcast :
        δ * (fqnmTraj1D Φ q₀ n₂ i : ℝ) - δ * (fqnmTraj1D Φ q₀ n₁ i : ℝ) =
        δ * ((fqnmTraj1D Φ q₀ n₂ i - fqnmTraj1D Φ q₀ n₁ i : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast, abs_mul, abs_of_pos hδ, Int.cast_abs]
    ring
  rw [hsum_zmod]
  have hdiff_steps : (l1DistInt (fqnmTraj1D Φ q₀ n₂) (fqnmTraj1D Φ q₀ n₁) : ℝ) ≤
      2 * (tvInt q₀ : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) := by
    have h1 := l1DistInt_fqnmTraj1D_diff_le hPos hNeg hcfl q₀ n₂ n₁
    have h1r : ((l1DistInt (fqnmTraj1D Φ q₀ n₂) (fqnmTraj1D Φ q₀ n₁) : ℤ) : ℝ) ≤
        ((2 * tvInt q₀ * |(n₂ : ℤ) - (n₁ : ℤ)| : ℤ) : ℝ) := Int.cast_le.mpr h1
    push_cast at h1r
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn₁₂))] at h1r
    exact h1r
  have hn_bound : (n₂ : ℝ) - (n₁ : ℝ) ≤ (t₂ - t₁ + dt) / dt := by
    have ht₂ : 0 ≤ t₂ := ht₁.trans ht
    have h2 : (n₂ : ℝ) ≤ t₂ / dt := by
      simpa [n₂, max_eq_left ht₂] using
        Nat.floor_le (div_nonneg ht₂ hdt.le)
    have h1 : t₁ / dt - 1 < (n₁ : ℝ) := by
      have hfl := Nat.lt_floor_add_one (max t₁ 0 / dt)
      dsimp only [n₁]
      rw [max_eq_left ht₁] at hfl ⊢
      linarith
    have hdiv : t₂ / dt - (t₁ / dt - 1) = (t₂ - t₁ + dt) / dt := by
      field_simp [hdt.ne']; ring
    linarith
  have htv0 : (0 : ℝ) ≤ (tvInt q₀ : ℝ) := by exact_mod_cast tvInt_nonneg q₀
  calc
    dx * δ * (l1DistInt (fqnmTraj1D Φ q₀ n₂) (fqnmTraj1D Φ q₀ n₁) : ℝ)
      ≤ dx * δ * (2 * (tvInt q₀ : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ))) :=
        mul_le_mul_of_nonneg_left hdiff_steps (mul_nonneg hdx.le hδ.le)
    _ ≤ dx * δ * (2 * (tvInt q₀ : ℝ) * ((t₂ - t₁ + dt) / dt)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hn_bound (mul_nonneg (by norm_num) htv0))
          (mul_nonneg hdx.le hδ.le)
    _ = 2 * (δ * (tvInt q₀ : ℝ)) * (dx / dt) * (t₂ - t₁ + dt) := by ring

private lemma floor_div_eq_of_mem_Ico {dx : ℝ} (hdx : 0 < dx) (j : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx)) :
    ⌊x / dx⌋ = j := by
  rw [Int.floor_eq_iff, le_div_iff₀ hdx, div_lt_iff₀ hdx]
  push_cast at hx ⊢
  exact ⟨hx.1, by linarith [hx.2]⟩

private lemma intCast_zmod_inj_of_Icc {N : ℕ} {J : ℕ} (hJN : 2 * J ≤ N)
    {a b : ℤ} (ha : a ∈ Finset.Icc (-(J : ℤ)) ((J : ℤ) - 1))
    (hb : b ∈ Finset.Icc (-(J : ℤ)) ((J : ℤ) - 1))
    (hab : (a : ZMod N) = (b : ZMod N)) : a = b := by
  simp only [Finset.mem_Icc] at ha hb
  have hdvd : (N : ℤ) ∣ (a - b) := (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).mp hab.symm
  obtain ⟨k, hk⟩ := hdvd
  have hbound : |a - b| < (N : ℤ) := by
    rw [abs_lt]
    omega
  have hk0 : k = 0 := by
    by_contra hkne
    have h1 : 1 ≤ |k| := Int.one_le_abs hkne
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
    have hlt := abs_lt.mp hbound
    rcases le_abs.mp h1 with hk1 | hk1 <;> nlinarith
  subst hk0
  simp only [mul_zero] at hk
  omega

/-- **Uniform $L^1([-R, R])$ time-continuity of the space-time reconstruction**:
When the spatial period $N \Delta x \ge 2 R + 2 \Delta x$, the interval $[-R, R]$ lies inside a
single period and $\int_{-R}^R |u_\Delta(t_2, x) - u_\Delta(t_1, x)| \, dx \le
2 (\delta \, \mathrm{TV}(q^0)) \frac{\Delta x}{\Delta t} (t_2 - t_1 + \Delta t)$. -/
theorem fqnmSpaceTimeField_l1_Icc_time_le {N : ℕ} [NeZero N]
    {ϕPos ϕNeg : ℤ → ℤ} (hPos : Monotone ϕPos) (hNeg : Antitone ϕNeg)
    (hcfl : HasDiscreteCFLSlope ϕPos ϕNeg)
    {dt dx δ R : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hδ : 0 < δ) (hR : 0 < R)
    (hper : 2 * R + 2 * dx ≤ (N : ℝ) * dx)
    (q₀ : ZMod N → ℤ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    let Φ := countFlux ϕPos ϕNeg
    ∫ x in Set.Icc (-R) R,
        |fqnmSpaceTimeField dt dx δ Φ q₀ t₂ x - fqnmSpaceTimeField dt dx δ Φ q₀ t₁ x| ≤
      2 * (δ * (tvInt q₀ : ℝ)) * (dx / dt) * (t₂ - t₁ + dt) := by
  dsimp only
  set Φ := countFlux ϕPos ϕNeg
  let J : ℕ := ⌈R / dx⌉₊
  have hRJ : R ≤ (J : ℝ) * dx := (div_le_iff₀ hdx).mp (Nat.le_ceil (R / dx))
  have hJR_lt : (J : ℝ) * dx < R + dx := by
    have hlt : (J : ℝ) < (R + dx) / dx := by
      rw [add_div, div_self hdx.ne']
      exact Nat.ceil_lt_add_one (div_nonneg hR.le hdx.le)
    exact (lt_div_iff₀ hdx).mp hlt
  have hJN : 2 * J ≤ N := by
    have hreal : ((2 * J : ℕ) : ℝ) * dx ≤ (N : ℝ) * dx := by
      push_cast; linarith
    exact Nat.cast_le.mp (le_of_mul_le_mul_right hreal hdx)
  let g : ℝ → ℝ := fun x ↦
    |fqnmSpaceTimeField dt dx δ Φ q₀ t₂ x - fqnmSpaceTimeField dt dx δ Φ q₀ t₁ x|
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun _ ↦ abs_nonneg _
  set M : ℤ := Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ |q₀ i|)
  have hg_int : IntegrableOn g (Set.Icc (-(J : ℝ) * dx) ((J : ℝ) * dx)) volume := by
    have hm : Measurable g :=
      measurable_norm.comp
        (((fqnmSpaceTimeField_measurable dt dx δ Φ q₀).comp
          (measurable_const.prodMk measurable_id)).sub
        ((fqnmSpaceTimeField_measurable dt dx δ Φ q₀).comp
          (measurable_const.prodMk measurable_id)))
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top hm.aestronglyMeasurable
      (2 * (δ * (M : ℝ))) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]
    have hM : ∀ i : ZMod N, |q₀ i| ≤ M := fun i ↦
      Finset.le_sup' (fun j ↦ |q₀ j|) (Finset.mem_univ i)
    have hmono := monotone_fqnmStep1D (N := N) hPos hNeg hcfl
    have b2 := fqnmSpaceTimeField_abs_le hmono hδ.le dt dx q₀ hM t₂ x
    have b1 := fqnmSpaceTimeField_abs_le hmono hδ.le dt dx q₀ hM t₁ x
    linarith [abs_sub (fqnmSpaceTimeField dt dx δ Φ q₀ t₂ x)
      (fqnmSpaceTimeField dt dx δ Φ q₀ t₁ x)]
  have hsub_set : Set.Icc (-R) R ⊆ Set.Icc (-(J : ℝ) * dx) ((J : ℝ) * dx) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmono_int : ∫ x in Set.Icc (-R) R, g x ≤
      ∫ x in Set.Icc (-(J : ℝ) * dx) ((J : ℝ) * dx), g x :=
    setIntegral_mono_set hg_int (Eventually.of_forall hg_nonneg) hsub_set.eventuallySubset
  have hmono_int' : ∫ x in Set.Icc (-R) R, g x ≤
      ∫ x in (-(J : ℝ) * dx)..((J : ℝ) * dx), g x := by
    conv_rhs =>
      rw [intervalIntegral.integral_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) J]),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact hmono_int
  have hcell_val : ∀ j : ℤ,
      ∫ x in ((j : ℝ) * dx)..(((j + 1 : ℤ) : ℝ) * dx), g x =
      dx * |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) (j : ZMod N) -
            reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) (j : ZMod N)| := by
    intro j
    have hle : (j : ℝ) * dx ≤ ((j + 1 : ℤ) : ℝ) * dx := by
      push_cast; nlinarith
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    let c : ℝ :=
      |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) (j : ZMod N) -
       reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) (j : ZMod N)|
    have hcongr : Set.EqOn g (fun _ ↦ c)
        (Set.Ioo ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx)) := by
      intro x hx
      have hfl : ⌊x / dx⌋ = j := floor_div_eq_of_mem_Ico hdx j ⟨hx.1.le, hx.2⟩
      simp only [g, c, fqnmSpaceTimeField_def, hfl]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, setIntegral_const,
      Real.volume_real_Ioc_of_le hle, smul_eq_mul]
    have hlen : ((j + 1 : ℤ) : ℝ) * dx - (j : ℝ) * dx = dx := by push_cast; ring
    rw [hlen]
  have hsum_cells :
      ∫ x in (-(J : ℝ) * dx)..((J : ℝ) * dx), g x =
      ∑ j ∈ Finset.Icc (-(J : ℤ)) ((J : ℤ) - 1),
        dx * |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) (j : ZMod N) -
              reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) (j : ZMod N)| := by
    let pt : ℕ → ℝ := fun k ↦ ((-(J : ℤ) + (k : ℤ) : ℤ) : ℝ) * dx
    have hpt0 : pt 0 = -(J : ℝ) * dx := by simp [pt]
    have hpt2J : pt (2 * J) = (J : ℝ) * dx := by
      simp only [pt, Nat.cast_mul, Nat.cast_ofNat]
      push_cast; ring
    have hpart := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := pt) (m := 0) (n := 2 * J) (f := g) (Nat.zero_le _) fun k hk ↦ by
        have hk_lt : k < 2 * J := hk.2
        have hsub_k : Set.Icc (pt k) (pt (k + 1)) ⊆ Set.Icc (-(J : ℝ) * dx) ((J : ℝ) * dx) := by
          refine Set.Icc_subset_Icc ?_ ?_
          · simp only [pt]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          · simp only [pt]; push_cast
            have hk1 : ((k : ℝ) + 1) ≤ (2 : ℝ) * (J : ℝ) := by exact_mod_cast hk_lt
            nlinarith
        have hle_k : pt k ≤ pt (k + 1) := by
          simp only [pt]; push_cast; nlinarith
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_k).mpr
          (hg_int.mono_set (Set.Ioc_subset_Icc_self.trans hsub_k))
    rw [← hpt0, ← hpt2J, ← hpart]
    refine Finset.sum_bij (fun k _ ↦ -(J : ℤ) + (k : ℤ))
      (fun k hk ↦ by
        have hk2 : k < 2 * J := (Finset.mem_Ico.mp hk).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ hab ↦ by omega)
      (fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp hj
        exact ⟨(j + (J : ℤ)).toNat, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩)
      (fun k _ ↦ by
        have hpt_succ : pt (k + 1) = (((-(J : ℤ) + (k : ℤ)) + 1 : ℤ) : ℝ) * dx := by
          simp only [pt]; push_cast; ring
        rw [hpt_succ]
        exact hcell_val (-(J : ℤ) + (k : ℤ)))
  let S : Finset ℤ := Finset.Icc (-(J : ℤ)) ((J : ℤ) - 1)
  have hinj : Set.InjOn (fun j : ℤ ↦ (j : ZMod N)) (S : Set ℤ) := fun a ha b hb hab ↦
    intCast_zmod_inj_of_Icc hJN (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) hab
  have hsum_emb :
      ∑ j ∈ S, dx *
        |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) (j : ZMod N) -
          reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) (j : ZMod N)| =
      ∑ i ∈ S.image (fun j : ℤ ↦ (j : ZMod N)), dx *
        |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) i -
          reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) i| := by
    rw [Finset.sum_image hinj]
  have hsum_le_univ :
      ∑ i ∈ S.image (fun j : ℤ ↦ (j : ZMod N)), dx *
        |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) i -
          reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) i| ≤
      ∑ i : ZMod N, dx *
        |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) i -
          reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      mul_nonneg hdx.le (abs_nonneg _)
  have huniv_eq_period :
      ∑ i : ZMod N, dx *
        |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) i -
          reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) i| =
      ∑ j : Fin N, dx *
        |fqnmSpaceTimeField dt dx δ Φ q₀ t₂ ((j : ℝ) * dx) -
          fqnmSpaceTimeField dt dx δ Φ q₀ t₁ ((j : ℝ) * dx)| := by
    have hcell : ∀ j : Fin N, (⌊((j : ℝ) * dx) / dx⌋ : ZMod N) = (j.val : ZMod N) := fun j ↦ by
      rw [mul_div_cancel_right₀ _ hdx.ne', Int.floor_natCast, Int.cast_natCast]
    simp only [fqnmSpaceTimeField_def, hcell]
    symm
    refine Finset.sum_bij (fun (j : Fin N) _ ↦ (j.val : ZMod N))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (by
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at this))
      (fun i _ ↦ ⟨⟨i.val, ZMod.val_lt i⟩, Finset.mem_univ _, ZMod.natCast_zmod_val i⟩)
      (fun _ _ ↦ rfl)
  calc
    ∫ x in Set.Icc (-R) R, g x
      ≤ ∑ j ∈ S, dx *
          |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) (j : ZMod N) -
            reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) (j : ZMod N)| :=
        hmono_int'.trans_eq hsum_cells
    _ = ∑ i ∈ S.image (fun j : ℤ ↦ (j : ZMod N)), dx *
          |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) i -
            reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) i| := hsum_emb
    _ ≤ ∑ i : ZMod N, dx *
          |reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₂ 0 / dt⌋₊) i -
            reconstruct δ (fqnmTraj1D Φ q₀ ⌊max t₁ 0 / dt⌋₊) i| := hsum_le_univ
    _ = ∑ j : Fin N, dx *
          |fqnmSpaceTimeField dt dx δ Φ q₀ t₂ ((j : ℝ) * dx) -
            fqnmSpaceTimeField dt dx δ Φ q₀ t₁ ((j : ℝ) * dx)| := huniv_eq_period
    _ ≤ 2 * (δ * (tvInt q₀ : ℝ)) * (dx / dt) * (t₂ - t₁ + dt) :=
        fqnmSpaceTimeField_l1_period_time_le hPos hNeg hcfl hdt hdx hδ q₀ ht₁ ht

/-- **Uniform spatial bounded variation on `[-R, R]`**:
When $N \Delta x \ge 2 R + 2 \Delta x$ ($\Delta x > 0$, $\delta \ge 0$) and the FQNM update is
monotone (hence TVD), the spatial total variation `eVariationOn` of
$x \mapsto u_\Delta(t, x)$ on $[-R, R]$ is bounded uniformly in $t$ by $\delta \, \mathrm{TV}(q^0)$.
-/
theorem eVariationOn_fqnmSpaceTimeField_Icc_le {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ))
    {dt dx δ R : ℝ} (hdx : 0 < dx) (hδ : 0 ≤ δ) (hR : 0 < R)
    (hper : 2 * R + 2 * dx ≤ (N : ℝ) * dx)
    (q₀ : ZMod N → ℤ) (t : ℝ) :
    eVariationOn (fqnmSpaceTimeField dt dx δ Φ q₀ t) (Set.Icc (-R) R) ≤
      ENNReal.ofReal (δ * (tvInt q₀ : ℝ)) := by
  let J : ℕ := ⌈R / dx⌉₊
  have hRJ : R ≤ (J : ℝ) * dx := (div_le_iff₀ hdx).mp (Nat.le_ceil (R / dx))
  have hJR_lt : (J : ℝ) * dx < R + dx := by
    have hlt : (J : ℝ) < (R + dx) / dx := by
      rw [add_div, div_self hdx.ne']
      exact Nat.ceil_lt_add_one (div_nonneg hR.le hdx.le)
    exact (lt_div_iff₀ hdx).mp hlt
  have hJN : 2 * J ≤ N := by
    have hreal : ((2 * J : ℕ) : ℝ) * dx ≤ (N : ℝ) * dx := by push_cast; linarith
    exact Nat.cast_le.mp (le_of_mul_le_mul_right hreal hdx)
  set n : ℕ := ⌊max t 0 / dt⌋₊
  set qn : ZMod N → ℤ := fqnmTraj1D Φ q₀ n
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
  let j : ℕ → ℤ := fun r ↦ ⌊u r / dx⌋
  have hj_mono : Monotone j := fun a b hab ↦
    Int.floor_mono (div_le_div_of_nonneg_right (hu_mono hab) hdx.le)
  have hj_bounds : ∀ r : ℕ, -(J : ℤ) ≤ j r ∧ j r ≤ (J : ℤ) := by
    intro r
    have hxr := hu_mem r
    refine ⟨?_, ?_⟩
    · rw [Int.le_floor, le_div_iff₀ hdx]
      push_cast
      linarith [hxr.1]
    · suffices hlt : j r < (J : ℤ) + 1 by omega
      rw [Int.floor_lt, div_lt_iff₀ hdx]
      push_cast
      have hJpos : (0 : ℝ) < dx := hdx
      have hleJ : u r ≤ (J : ℝ) * dx := hxr.2.trans hRJ
      dsimp only [J] at hleJ ⊢
      linarith
  have htele_cell : ∀ a b : ℤ, a ≤ b →
      |qn (b : ZMod N) - qn (a : ZMod N)| ≤
        ∑ k ∈ Finset.Ico a b, |qn ((k + 1 : ℤ) : ZMod N) - qn (k : ZMod N)| := by
    intro a b hab
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + (d : ℤ) := ⟨(b - a).toNat, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      have hcast : a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 := by push_cast; ring
      have hIco : Finset.Ico a ((a + (d : ℤ)) + 1) =
          insert (a + (d : ℤ)) (Finset.Ico a (a + (d : ℤ))) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hcast, hIco, Finset.sum_insert (by simp)]
      have htri : |qn (((a + (d : ℤ) + 1 : ℤ) : ZMod N)) - qn (a : ZMod N)| ≤
          |qn (((a + (d : ℤ) : ℤ) : ZMod N)) - qn (a : ZMod N)| +
          |qn (((a + (d : ℤ) + 1 : ℤ) : ZMod N)) - qn (((a + (d : ℤ) : ℤ) : ZMod N))| := by
        have := abs_sub_le (qn (((a + (d : ℤ) + 1 : ℤ) : ZMod N)))
          (qn (((a + (d : ℤ) : ℤ) : ZMod N))) (qn (a : ZMod N))
        linarith
      have hih := ih (by omega)
      linarith
  let S : Finset ℤ := Finset.Icc (-(J : ℤ)) ((J : ℤ) - 1)
  have hinj : Set.InjOn (fun k : ℤ ↦ (k : ZMod N)) (S : Set ℤ) := fun a ha b hb hab ↦
    intCast_zmod_inj_of_Icc hJN (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) hab
  have hsum_int :
      ∑ r ∈ Finset.range m, |qn (j (r + 1) : ZMod N) - qn (j r : ZMod N)| ≤ tvInt qn := by
    calc
      ∑ r ∈ Finset.range m, |qn (j (r + 1) : ZMod N) - qn (j r : ZMod N)|
        ≤ ∑ r ∈ Finset.range m,
            ∑ k ∈ Finset.Ico (j r) (j (r + 1)),
              |qn ((k + 1 : ℤ) : ZMod N) - qn (k : ZMod N)| :=
          Finset.sum_le_sum fun r _ ↦ htele_cell (j r) (j (r + 1)) (hj_mono (Nat.le_succ r))
      _ = ∑ k ∈ (Finset.range m).biUnion (fun r ↦ Finset.Ico (j r) (j (r + 1))),
            |qn ((k + 1 : ℤ) : ZMod N) - qn (k : ZMod N)| := by
          symm
          refine Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ ?_
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_Ico] at hk1 hk2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : j (r₁ + 1) ≤ j r₂ := hj_mono (Nat.succ_le_of_lt hlt)
            omega
          · have hle : j (r₂ + 1) ≤ j r₁ := hj_mono (Nat.succ_le_of_lt hgt)
            omega
      _ ≤ ∑ k ∈ S, |qn ((k + 1 : ℤ) : ZMod N) - qn (k : ZMod N)| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
          intro k hk
          rcases Finset.mem_biUnion.mp hk with ⟨r, _, hkr⟩
          simp only [Finset.mem_Ico] at hkr
          have hlo := (hj_bounds r).1
          have hhi := (hj_bounds (r + 1)).2
          simp only [S, Finset.mem_Icc]
          omega
      _ = ∑ i ∈ S.image (fun k : ℤ ↦ (k : ZMod N)), |qn (i + 1) - qn i| := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Int.cast_add, Int.cast_one]
      _ ≤ tvInt qn := by
          rw [tvInt_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ abs_nonneg _
  have htvd : tvInt qn ≤ tvInt q₀ := tvInt_fqnmTraj1D_le hmono q₀ n
  have hed : ∀ r ∈ Finset.range m,
      edist (fqnmSpaceTimeField dt dx δ Φ q₀ t (u (r + 1)))
        (fqnmSpaceTimeField dt dx δ Φ q₀ t (u r)) =
      ENNReal.ofReal (δ * ((|qn (j (r + 1) : ZMod N) - qn (j r : ZMod N)| : ℤ) : ℝ)) := by
    intro r _
    rw [edist_dist, Real.dist_eq, fqnmSpaceTimeField_def, fqnmSpaceTimeField_def,
      reconstruct_def, reconstruct_def]
    congr 1
    change |δ * (qn (j (r + 1) : ZMod N) : ℝ) - δ * (qn (j r : ZMod N) : ℝ)| =
      δ * ((|qn (j (r + 1) : ZMod N) - qn (j r : ZMod N)| : ℤ) : ℝ)
    rw [← mul_sub, abs_mul, abs_of_nonneg hδ, Int.cast_abs, Int.cast_sub]
  rw [Finset.sum_congr rfl hed, ← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦
    mul_nonneg hδ (Int.cast_nonneg (abs_nonneg _)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum, ← Int.cast_sum]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hsum_int.trans htvd)) hδ

end TimeContinuityAndReconstruction

end Papers.arxiv_2604_06947
