module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23750.TrinomialDefs
public import Papers.arxiv_2606_23750.HypergeometricIdentities
public import Papers.arxiv_2606_23750.CubicHelpers
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Large-Discriminant Hypergeometric Solutions for the Cubic (Section 2, Part 2)

Formalizes the large-discriminant part of Section 2 (`CC26_4.tex:267-388`) under standard Lean
axioms:

1. Direct Cardano-binomial root series `cubicRho0`, `cubicRho1`, `cubicRho2` (`|D| > 27 q^2`,
   `D < 0`), exact root equations, and `iff` convergence criterion.
2. Gauss-connection transformed root series `cubicRho0Prime`, `cubicFsPrime`, `cubicRho1Prime`,
   `cubicRho2Prime` (`|D| > |4 p^3|`), agreement with `cubicRho0..2` on `p > 0, q ≠ 0`, exact root
   equations for all `q ≠ 0` and `|D| > |4 p^3|`, complex-conjugate symmetry, and boundary
   convergence witness for `cubicFsPrime` at `(p, q) = (-6, 8)`.
-/

public section

namespace Papers.arxiv_2606_23750

noncomputable section

/-- Large-discriminant root `ρ₀` (`eq:rho0`, `CC26_4.tex:286`) for `|D| > 27 q^2`, `D < 0`. -/
def cubicRho0 (p q : ℝ) : ℝ :=
  -q * (-4 / trinomialDiscriminant 3 p q) ^ ((1 : ℝ) / 3) *
    ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2)
      (-27 * q ^ 2 / trinomialDiscriminant 3 p q)

/-- Defining formula for `cubicRho0`. -/
theorem cubicRho0_def (p q : ℝ) :
    cubicRho0 p q =
      -q * (-4 / trinomialDiscriminant 3 p q) ^ ((1 : ℝ) / 3) *
        ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2)
          (-27 * q ^ 2 / trinomialDiscriminant 3 p q) := by
  unfold cubicRho0
  rfl

/-- Large-discriminant root `ρ₁` (`eq:rho1`, `CC26_4.tex:302-304`) for `|D| > 27 q^2`, `D < 0`. -/
def cubicRho1 (p q : ℝ) : ℂ :=
  let D : ℝ := trinomialDiscriminant 3 p q
  let s : ℝ := -27 * q ^ 2 / D
  let pref : ℝ := (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3)
  (pref : ℂ) *
    (((q / 3 * Real.sqrt (-27 / D) *
        ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) s : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt 3 *
        ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) s : ℝ) : ℂ))

/-- Defining formula for `cubicRho1`. -/
theorem cubicRho1_def (p q : ℝ) :
    cubicRho1 p q =
      let D : ℝ := trinomialDiscriminant 3 p q
      let s : ℝ := -27 * q ^ 2 / D
      let pref : ℝ := (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3)
      (pref : ℂ) *
        (((q / 3 * Real.sqrt (-27 / D) *
            ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) s : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt 3 *
            ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) s : ℝ) : ℂ)) := by
  unfold cubicRho1
  rfl

/-- Large-discriminant root `ρ₂` (`eq:rho2`, `CC26_4.tex:313-315`) for `|D| > 27 q^2`, `D < 0`. -/
def cubicRho2 (p q : ℝ) : ℂ :=
  let D : ℝ := trinomialDiscriminant 3 p q
  let s : ℝ := -27 * q ^ 2 / D
  let pref : ℝ := (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3)
  (pref : ℂ) *
    (((q / 3 * Real.sqrt (-27 / D) *
        ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) s : ℝ) : ℂ) -
      Complex.I * ((Real.sqrt 3 *
        ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) s : ℝ) : ℂ))

/-- Defining formula for `cubicRho2`. -/
theorem cubicRho2_def (p q : ℝ) :
    cubicRho2 p q =
      let D : ℝ := trinomialDiscriminant 3 p q
      let s : ℝ := -27 * q ^ 2 / D
      let pref : ℝ := (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3)
      (pref : ℂ) *
        (((q / 3 * Real.sqrt (-27 / D) *
            ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) s : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt 3 *
            ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) s : ℝ) : ℂ)) := by
  unfold cubicRho2
  rfl

private lemma cubic_uv_large_discriminant {p q : ℝ}
    (hD : trinomialDiscriminant 3 p q < 0)
    (hlt : 27 * q ^ 2 < |trinomialDiscriminant 3 p q|) :
    let D : ℝ := trinomialDiscriminant 3 p q
    let t : ℝ := Real.sqrt 27 * q / Real.sqrt (-D)
    let pref : ℝ := (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3)
    let u : ℝ := pref * (1 - t) ^ ((1 : ℝ) / 3)
    let v : ℝ := -pref * (1 + t) ^ ((1 : ℝ) / 3)
    |t| < 1 ∧ u ^ 3 + v ^ 3 = -q ∧ u * v = -p / 3 ∧
      u + v = cubicRho0 p q ∧
      omega3 * (u : ℂ) + omega3 ^ 2 * (v : ℂ) = cubicRho1 p q ∧
      omega3 ^ 2 * (u : ℂ) + omega3 * (v : ℂ) = cubicRho2 p q := by
  intro D t pref u v
  have hDm : 0 < -D := neg_pos.mpr hD
  have hAbsD : |trinomialDiscriminant 3 p q| = -D := abs_of_neg hD
  have hq_lt : 27 * q ^ 2 < -D := hAbsD ▸ hlt
  have ht_sq : t ^ 2 = -27 * q ^ 2 / D := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hDm.le]
    ring
  have ht_abs : |t| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, ht_sq, show -27 * q ^ 2 / D = (27 * q ^ 2) / (-D) by ring,
      div_lt_one hDm]
    exact hq_lt
  have h1m : 0 ≤ 1 - t := by linarith [(abs_lt.mp ht_abs).2]
  have h1p : 0 ≤ 1 + t := by linarith [(abs_lt.mp ht_abs).1]
  have hpref3 : pref ^ 3 = Real.sqrt (-D) / (2 * Real.sqrt 27) := by
    dsimp only [pref]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsqrt27 : Real.sqrt 27 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrtD : Real.sqrt (-D) ≠ 0 := Real.sqrt_ne_zero'.mpr hDm
  have hu3 : u ^ 3 = Real.sqrt (-D) / (2 * Real.sqrt 27) - q / 2 := by
    dsimp only [u]
    rw [mul_pow, hpref3, ← Real.rpow_natCast _ 3, ← Real.rpow_mul h1m]
    norm_num
    dsimp only [t]
    field_simp [hsqrt27, hsqrtD]
  have hv3 : v ^ 3 = -(Real.sqrt (-D) / (2 * Real.sqrt 27) + q / 2) := by
    dsimp only [v]
    rw [mul_pow, show (-pref) ^ 3 = -(pref ^ 3) by ring, hpref3,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul h1p]
    norm_num
    dsimp only [t]
    field_simp [hsqrt27, hsqrtD]
    ring
  have hsum : u ^ 3 + v ^ 3 = -q := by linarith
  have h1t2 : 1 - t ^ 2 = 4 * p ^ 3 / (-D) := by
    rw [ht_sq]
    have h1 := one_add_q_sq_div_discriminant_three hD.ne (p := p) (q := q)
    change 1 + 27 * q ^ 2 / D = -4 * p ^ 3 / D at h1
    linear_combination h1
  have h1t2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_lt.mp ht_abs]
  have hprod : u * v = -p / 3 := by
    have h1 : u * v = -pref ^ 2 * (1 - t ^ 2) ^ ((1 : ℝ) / 3) := by
      dsimp only [u, v]
      rw [show pref * (1 - t) ^ ((1 : ℝ) / 3) * (-pref * (1 + t) ^ ((1 : ℝ) / 3)) =
          -pref ^ 2 * ((1 - t) ^ ((1 : ℝ) / 3) * (1 + t) ^ ((1 : ℝ) / 3)) by ring,
        ← Real.mul_rpow h1m h1p]
      congr 2
      ring
    have hpref2_arg : (pref ^ 2) ^ 3 = (-D) / (4 * 27) := by
      have : (pref ^ 2) ^ 3 = (pref ^ 3) ^ 2 := by ring
      rw [this, hpref3, div_pow, Real.sq_sqrt hDm.le, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h1p2 : pref ^ 2 * (1 - t ^ 2) ^ ((1 : ℝ) / 3) = p / 3 := by
      rw [← Real.signedCbrt_of_nonneg h1t2_nn, ← Real.signedCbrt_cube (pref ^ 2),
        ← Real.signedCbrt_mul, hpref2_arg, h1t2]
      have harg : (-D / (4 * 27)) * (4 * p ^ 3 / (-D)) = (p / 3) ^ 3 := by
        rw [show (-D / (4 * 27)) * (4 * p ^ 3 / (-D)) = (p / 3) ^ 3 * ((-D) / (-D)) by ring,
          div_self hDm.ne', mul_one]
      rw [harg, Real.signedCbrt_cube]
    rw [h1, neg_mul, h1p2]
    ring
  have hadd : (1 + t) ^ ((1 : ℝ) / 3) + (1 - t) ^ ((1 : ℝ) / 3) =
      2 * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) (-27 * q ^ 2 / D) := by
    have h0 := rpow_add_rpow_eq_ordinaryHypergeometric (-1 / 6 : ℝ) ht_abs
    rw [ht_sq] at h0
    convert h0 using 2 <;> norm_num
  have hsub : (1 + t) ^ ((1 : ℝ) / 3) - (1 - t) ^ ((1 : ℝ) / 3) =
      2 / 3 * t * ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D) := by
    have h0 := rpow_sub_rpow_eq_ordinaryHypergeometric (-1 / 6 : ℝ) ht_abs
    rw [ht_sq] at h0
    convert h0 using 2 <;> norm_num
  have hu_add_v : u + v = cubicRho0 p q := by
    have hv_sub_u : u + v = -pref * ((1 + t) ^ ((1 : ℝ) / 3) - (1 - t) ^ ((1 : ℝ) / 3)) := by
      dsimp only [u, v]
      ring
    rw [hv_sub_u, hsub, cubicRho0_def]
    have hpref_simp : -pref * (2 / 3 * t) = -q * (-4 / D) ^ ((1 : ℝ) / 3) := by
      have hlhs : -pref * (2 / 3 * t) =
          -q * (pref * (2 * Real.sqrt 27 / (3 * Real.sqrt (-D)))) := by
        dsimp only [t]
        field_simp [hsqrtD]
      rw [hlhs]
      congr 1
      have hcube : (pref * (2 * Real.sqrt 27 / (3 * Real.sqrt (-D)))) ^ 3 = -4 / D := by
        rw [mul_pow, hpref3, div_pow, mul_pow, mul_pow,
          show Real.sqrt 27 ^ 3 = 27 * Real.sqrt 27 by
            rw [pow_succ, Real.sq_sqrt (by norm_num)],
          show Real.sqrt (-D) ^ 3 = (-D) * Real.sqrt (-D) by
            rw [pow_succ, Real.sq_sqrt hDm.le]]
        field_simp [hsqrt27, hsqrtD, hDm.ne']
        ring
      have hcb := congrArg (fun z : ℝ ↦ z ^ ((1 : ℝ) / 3)) hcube
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at hcb
      simpa using hcb
    rw [show -pref * (2 / 3 * t *
        ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D)) =
        (-pref * (2 / 3 * t)) *
          ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D) by ring,
      hpref_simp]
  have hv_sub_u : (v : ℂ) - (u : ℂ) =
      -((pref : ℂ) *
        (2 * ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) (-27 * q ^ 2 / D) : ℝ) :
          ℂ))) := by
    have hR : v - u = -pref * (2 * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2)
        (-27 * q ^ 2 / D)) := by
      have hv_u : v - u = -pref * ((1 + t) ^ ((1 : ℝ) / 3) + (1 - t) ^ ((1 : ℝ) / 3)) := by
        dsimp only [u, v]
        ring
      rw [hv_u, hadd]
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hR
    push_cast at hC
    linear_combination hC
  have hu_add_v_rho : (u : ℂ) + (v : ℂ) =
      -((pref : ℂ) * (2 / 3 * (q : ℂ) * (Real.sqrt (-27 / D) : ℂ) *
        ((ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D) : ℝ) : ℂ))) := by
    have hsqrt_rel : Real.sqrt (-27 / D) = Real.sqrt 27 / Real.sqrt (-D) := by
      rw [show -27 / D = 27 / (-D) by ring, Real.sqrt_div (by norm_num)]
    have hR : u + v = -pref * (2 / 3 * q * Real.sqrt (-27 / D) *
        ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D)) := by
      have h1 : u + v = -pref * ((1 + t) ^ ((1 : ℝ) / 3) - (1 - t) ^ ((1 : ℝ) / 3)) := by
        dsimp only [u, v]
        ring
      rw [h1, hsub, hsqrt_rel]
      dsimp only [t]
      ring
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hR
    push_cast at hC
    linear_combination hC
  have hr1 : omega3 * (u : ℂ) + omega3 ^ 2 * (v : ℂ) = cubicRho1 p q := by
    rw [omega_combo_eq, hu_add_v_rho, hv_sub_u, cubicRho1_def]
    dsimp only [D]
    push_cast
    ring
  have hr2 : omega3 ^ 2 * (u : ℂ) + omega3 * (v : ℂ) = cubicRho2 p q := by
    rw [omega_combo_conj_eq, hu_add_v_rho, hv_sub_u, cubicRho2_def]
    dsimp only [D]
    push_cast
    ring
  exact ⟨ht_abs, hsum, hprod, hu_add_v, hr1, hr2⟩

/-- `cubicRho0 p q` solves `x^3 + p x + q = 0` when `D < 0` and `|D| > 27 q^2`. -/
theorem cubicRho0_eval_eq_zero {p q : ℝ} (hD : trinomialDiscriminant 3 p q < 0)
    (hlt : 27 * q ^ 2 < |trinomialDiscriminant 3 p q|) :
    (trinomialPoly 3 p q).eval (cubicRho0 p q) = 0 := by
  obtain ⟨_, hsum, hprod, hr0, _, _⟩ := cubic_uv_large_discriminant hD hlt
  have hsumC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
  have hprodC := congrArg (fun r : ℝ ↦ (r : ℂ)) hprod
  have hr0C := congrArg (fun r : ℝ ↦ (r : ℂ)) hr0
  push_cast at hsumC hprodC hr0C
  have hC := cardano_root_zero hsumC hprodC
  rw [hr0C] at hC
  exact Complex.ofReal_injective (by simpa [trinomialPoly_eval] using hC)

/-- `cubicRho1 p q` solves `x^3 + p x + q = 0` over `ℂ` when `D < 0` and `|D| > 27 q^2`. -/
theorem cubicRho1_eval_eq_zero {p q : ℝ} (hD : trinomialDiscriminant 3 p q < 0)
    (hlt : 27 * q ^ 2 < |trinomialDiscriminant 3 p q|) :
    (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (cubicRho1 p q) = 0 := by
  obtain ⟨_, hsum, hprod, _, hr1, _⟩ := cubic_uv_large_discriminant hD hlt
  have hsumC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
  have hprodC := congrArg (fun r : ℝ ↦ (r : ℂ)) hprod
  push_cast at hsumC hprodC hr1
  rw [trinomialPoly_eval, ← hr1]
  exact cardano_root_one hsumC hprodC

/-- `cubicRho2 p q` solves `x^3 + p x + q = 0` over `ℂ` when `D < 0` and `|D| > 27 q^2`. -/
theorem cubicRho2_eval_eq_zero {p q : ℝ} (hD : trinomialDiscriminant 3 p q < 0)
    (hlt : 27 * q ^ 2 < |trinomialDiscriminant 3 p q|) :
    (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (cubicRho2 p q) = 0 := by
  obtain ⟨_, hsum, hprod, _, _, hr2⟩ := cubic_uv_large_discriminant hD hlt
  have hsumC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
  have hprodC := congrArg (fun r : ℝ ↦ (r : ℂ)) hprod
  push_cast at hsumC hprodC hr2
  rw [trinomialPoly_eval, ← hr2]
  exact cardano_root_two hsumC hprodC

/-- Sharp unconditional convergence criterion for `eq:rho0..rho2` (`CC26_4.tex:377`):
the hypergeometric series `₂F₁(1/3, 5/6; 3/2; -27 q^2 / D)` converges unconditionally iff
`27 q^2 ≤ |D|` (for `D ≠ 0`). -/
theorem summable_cubicRho0_series_iff {p q : ℝ} (hD : trinomialDiscriminant 3 p q ≠ 0) :
    Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (5 / 6) (3 / 2) n *
        (-27 * q ^ 2 / trinomialDiscriminant 3 p q) ^ n) ↔
      27 * q ^ 2 ≤ |trinomialDiscriminant 3 p q| := by
  have hDabs : 0 < |trinomialDiscriminant 3 p q| := abs_pos.mpr hD
  have habs_le : |-27 * q ^ 2 / trinomialDiscriminant 3 p q| ≤ 1 ↔
      27 * q ^ 2 ≤ |trinomialDiscriminant 3 p q| := by
    rw [abs_div, show |-27 * q ^ 2| = 27 * q ^ 2 by
      rw [show -27 * q ^ 2 = -(27 * q ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)],
      div_le_one hDabs]
  rw [← habs_le]
  constructor
  · intro hs
    by_contra hgt
    push Not at hgt
    exact not_summable_real_ordinaryHypergeometric_of_one_lt_abs
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hgt hs
  · intro hle
    exact (summable_abs_ordinaryHypergeometric_of_abs_le_one
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) hle).of_abs

/-- Connection-transformed real root `ρ₀'` (`eq:rhoprime`, `CC26_4.tex:338`). -/
def cubicRho0Prime (p q : ℝ) : ℝ :=
  let D : ℝ := trinomialDiscriminant 3 p q;
  -3 * q * (-1 / D) ^ ((1 : ℝ) / 3) *
    ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (2 / 3) (-4 * p ^ 3 / D) +
  3 * p * q * (-1 / D) ^ ((2 : ℝ) / 3) *
    ordinaryHypergeometric (7 / 6 : ℝ) (2 / 3) (4 / 3) (-4 * p ^ 3 / D)

/-- Defining formula for `cubicRho0Prime`. -/
theorem cubicRho0Prime_def (p q : ℝ) :
    cubicRho0Prime p q =
      let D : ℝ := trinomialDiscriminant 3 p q;
      -3 * q * (-1 / D) ^ ((1 : ℝ) / 3) *
        ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (2 / 3) (-4 * p ^ 3 / D) +
      3 * p * q * (-1 / D) ^ ((2 : ℝ) / 3) *
        ordinaryHypergeometric (7 / 6 : ℝ) (2 / 3) (4 / 3) (-4 * p ^ 3 / D) := by
  unfold cubicRho0Prime
  rfl

/-- Connection-transformed imaginary half-difference `F_s'` (`eq:Fsprime`, `CC26_4.tex:364-365`). -/
def cubicFsPrime (p q : ℝ) : ℝ :=
  let D : ℝ := trinomialDiscriminant 3 p q
  (1 / 2 : ℝ) *
    ((-D) ^ ((1 : ℝ) / 6) *
        ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) (-4 * p ^ 3 / D) +
      p / (-D) ^ ((1 : ℝ) / 6) *
        ordinaryHypergeometric (2 / 3 : ℝ) (1 / 6) (4 / 3) (-4 * p ^ 3 / D))

/-- Defining formula for `cubicFsPrime`. -/
theorem cubicFsPrime_def (p q : ℝ) :
    cubicFsPrime p q =
      let D : ℝ := trinomialDiscriminant 3 p q
      (1 / 2 : ℝ) *
        ((-D) ^ ((1 : ℝ) / 6) *
            ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) (-4 * p ^ 3 / D) +
          p / (-D) ^ ((1 : ℝ) / 6) *
            ordinaryHypergeometric (2 / 3 : ℝ) (1 / 6) (4 / 3) (-4 * p ^ 3 / D)) := by
  unfold cubicFsPrime
  rfl

/-- Complex root `ρ₁'` (`eq:rho12prime`, `CC26_4.tex:371`). -/
def cubicRho1Prime (p q : ℝ) : ℂ :=
  -(cubicRho0Prime p q : ℂ) / 2 + Complex.I * (cubicFsPrime p q : ℂ)

/-- Defining formula for `cubicRho1Prime`. -/
theorem cubicRho1Prime_def (p q : ℝ) :
    cubicRho1Prime p q = -(cubicRho0Prime p q : ℂ) / 2 + Complex.I * (cubicFsPrime p q : ℂ) := by
  unfold cubicRho1Prime
  rfl

/-- Complex root `ρ₂'` (`eq:rho12prime`, `CC26_4.tex:372`). -/
def cubicRho2Prime (p q : ℝ) : ℂ :=
  -(cubicRho0Prime p q : ℂ) / 2 - Complex.I * (cubicFsPrime p q : ℂ)

/-- Defining formula for `cubicRho2Prime`. -/
theorem cubicRho2Prime_def (p q : ℝ) :
    cubicRho2Prime p q = -(cubicRho0Prime p q : ℂ) / 2 - Complex.I * (cubicFsPrime p q : ℂ) := by
  unfold cubicRho2Prime
  rfl

/-- Conjugate pair property `ρ₂' = star ρ₁'` (`CC26_4.tex:387`). -/
theorem cubicRho2Prime_eq_star (p q : ℝ) : cubicRho2Prime p q = star (cubicRho1Prime p q) := by
  rw [cubicRho1Prime_def, cubicRho2Prime_def]
  simp [Complex.conj_ofReal]
  ring

private lemma rhoPrime_eq_birkeland {p q : ℝ} (hq : q ≠ 0)
    (hlt : |4 * p ^ 3| < |trinomialDiscriminant 3 p q|) :
    let D : ℝ := trinomialDiscriminant 3 p q
    let w : ℝ := -4 * p ^ 3 / D
    let sgn : ℝ := q / |q|
    let A : ℝ := ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w
    let B : ℝ := ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w
    let u : ℝ := -(sgn / Real.sqrt 3) * (-D) ^ ((1 : ℝ) / 6) * A
    let v : ℝ := (sgn / Real.sqrt 3) * (p / (-D) ^ ((1 : ℝ) / 6)) * B
    u ^ 3 + v ^ 3 = -q ∧ u * v = -p / 3 ∧
      cubicRho0Prime p q = u + v ∧
      cubicFsPrime p q = -(sgn * Real.sqrt 3 / 2) * (u - v) := by
  intro D w sgn A B u v
  have hD : D < 0 := discriminant_three_neg_of_p_cube_lt_abs hlt
  have hDm : 0 < -D := neg_pos.mpr hD
  have hw_abs : |w| < 1 := by
    rw [show w = -4 * p ^ 3 / D from rfl, abs_div,
      show |-4 * p ^ 3| = |4 * p ^ 3| by rw [show -4 * p ^ 3 = -(4 * p ^ 3) by ring, abs_neg],
      div_lt_one (abs_pos.mpr hD.ne)]
    exact hlt
  have h1mw : 1 - w = 27 * q ^ 2 / (-D) := by
    have h1 := one_add_p_cube_div_discriminant_three hD.ne (p := p) (q := q)
    change 1 + 4 * p ^ 3 / D = -27 * q ^ 2 / D at h1
    dsimp only [w]
    linear_combination h1
  have h1mw_pos : 0 < 1 - w := by
    rw [h1mw]
    exact div_pos (by positivity) hDm
  have h1mw_rpow : (1 - w) ^ (-(1 / 2 : ℝ)) = (-D) ^ ((1 : ℝ) / 2) / (3 * Real.sqrt 3 * |q|) := by
    rw [Real.rpow_neg h1mw_pos.le, h1mw, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (-D), inv_div]
    congr 1
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs,
      show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hc23 : ∀ n : ℕ, (2 / 3 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc43 : ∀ n : ℕ, (4 / 3 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have heul1 := real_kummer_euler (1 / 3 : ℝ) (5 / 6) hc23 hw_abs
  rw [show (2 / 3 : ℝ) - 1 / 3 - 5 / 6 = -(1 / 2 : ℝ) by norm_num,
    show (2 / 3 : ℝ) - 1 / 3 = 1 / 3 by norm_num,
    show (2 / 3 : ℝ) - 5 / 6 = -1 / 6 by norm_num,
    ordinaryHypergeometric_symm (1 / 3 : ℝ) (-1 / 6) (2 / 3)] at heul1
  have heul2 := real_kummer_euler (7 / 6 : ℝ) (2 / 3) hc43 hw_abs
  rw [show (4 / 3 : ℝ) - 7 / 6 - 2 / 3 = -(1 / 2 : ℝ) by norm_num,
    show (4 / 3 : ℝ) - 7 / 6 = 1 / 6 by norm_num,
    show (4 / 3 : ℝ) - 2 / 3 = 2 / 3 by norm_num] at heul2
  have hB_alt : ordinaryHypergeometric (2 / 3 : ℝ) (1 / 6) (4 / 3) w = B :=
    ordinaryHypergeometric_symm (2 / 3 : ℝ) (1 / 6) (4 / 3) w
  have hDm_pow : ∀ α β : ℝ, (-D) ^ α * (-D) ^ β = (-D) ^ (α + β) := fun α β ↦
    (Real.rpow_add hDm α β).symm
  have hinvD : -1 / D = (-D)⁻¹ := by ring
  have hD13 : (-D)⁻¹ ^ ((1 : ℝ) / 3) = (-D) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.inv_rpow hDm.le, ← Real.rpow_neg hDm.le]
  have hD23 : (-D)⁻¹ ^ ((2 : ℝ) / 3) = (-D) ^ (-(2 / 3 : ℝ)) := by
    rw [Real.inv_rpow hDm.le, ← Real.rpow_neg hDm.le]
  have hD16_nz : (-D) ^ ((1 : ℝ) / 6) ≠ 0 := by positivity
  have h3_nz : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hq_abs_nz : |q| ≠ 0 := abs_ne_zero.mpr hq
  have hAB_prod : A * B = 1 := real_ordinaryHypergeometric_birkeland_prod_eq_one hw_abs
  have hprod : u * v = -p / 3 := by
    have hsgn2 : sgn ^ 2 = 1 := by
      dsimp only [sgn]
      rw [div_pow, sq_abs]
      exact div_self (pow_ne_zero 2 hq)
    dsimp only [u, v]
    have hstep : -(sgn / Real.sqrt 3) * (-D) ^ ((1 : ℝ) / 6) * A *
        (sgn / Real.sqrt 3 * (p / (-D) ^ ((1 : ℝ) / 6)) * B) =
        -(sgn ^ 2 / (Real.sqrt 3) ^ 2) * p * (A * B) := by
      field_simp [hD16_nz]
    rw [hstep, hsgn2, Real.sq_sqrt (by norm_num), hAB_prod]
    ring
  have hsgn2 : sgn ^ 2 = 1 := by
    dsimp only [sgn]
    rw [div_pow, sq_abs]
    exact div_self (pow_ne_zero 2 hq)
  have hsgn3 : sgn ^ 3 = sgn := by
    calc
      sgn ^ 3 = sgn ^ 2 * sgn := by ring
      _ = sgn := by rw [hsgn2, one_mul]
  have hAB_cube : A ^ 3 + (w / 4) * B ^ 3 = 1 :=
    real_ordinaryHypergeometric_birkeland_cube_sum_eq_one hw_abs
  have hA3_sub : A ^ 3 - (w / 4) * B ^ 3 = 3 * Real.sqrt 3 * |q| / (-D) ^ ((1 : ℝ) / 2) := by
    have hZ_re : (birkelandZ (w : ℂ)).re = (1 + Real.sqrt (1 - w)) / 2 := by
      rw [birkelandZ_apply, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow h1mw_pos.le,
        ← Real.sqrt_eq_rpow]
      simp
    have hA3_val : A ^ 3 = (1 + Real.sqrt (1 - w)) / 2 := by
      have h1 := ordinaryHypergeometric_neg_sixth_third_two_thirds (w := (w : ℂ))
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hw_abs)
      have h2 : ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (2 / 3) (w : ℂ) = (A : ℂ) := by
        simpa [A, Complex.ofReal_div, Complex.ofReal_neg] using
          Complex.ordinaryHypergeometric_ofReal (-1 / 6) (1 / 3) (2 / 3) w
      rw [h2] at h1
      have hre := re_birkelandZ_gt_half
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hw_abs : ‖(w : ℂ)‖ < 1)
      have hne : birkelandZ (w : ℂ) ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_re] at hre
        linarith
      have hpow : (A : ℂ) ^ 3 = birkelandZ (w : ℂ) := by
        rw [h1, pow_three, ← mul_assoc, ← Complex.cpow_add _ _ hne, ← Complex.cpow_add _ _ hne]
        norm_num
      have hre3 := congrArg Complex.re hpow
      rw [show ((A : ℂ) ^ 3).re = A ^ 3 by norm_cast, hZ_re] at hre3
      exact hre3
    have h1mw_rt : Real.sqrt (1 - w) = 3 * Real.sqrt 3 * |q| / (-D) ^ ((1 : ℝ) / 2) := by
      rw [h1mw, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq_eq_abs, show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [← h1mw_rt]
    linarith
  have hsum : u ^ 3 + v ^ 3 = -q := by
    have hD16_3 : ((-D) ^ ((1 : ℝ) / 6)) ^ 3 = (-D) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hDm.le]
      norm_num
    have hD12_sq : ((-D) ^ ((1 : ℝ) / 2)) ^ 2 = -D := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDm.le]
      norm_num
    have hw4 : p ^ 3 / (-D) ^ ((1 : ℝ) / 2) = (-D) ^ ((1 : ℝ) / 2) * (w / 4) := by
      have hnz : (-D) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
      dsimp only [w]
      field_simp [hnz, hD.ne, hDm.ne']
      rw [hD12_sq]
      ring
    calc
      u ^ 3 + v ^ 3
        = -(sgn ^ 3 / (Real.sqrt 3) ^ 3) * ((-D) ^ ((1 : ℝ) / 6)) ^ 3 * A ^ 3 +
            (sgn ^ 3 / (Real.sqrt 3) ^ 3) * (p ^ 3 / ((-D) ^ ((1 : ℝ) / 6)) ^ 3) * B ^ 3 := by
            dsimp only [u, v]
            ring
      _ = -(sgn / (3 * Real.sqrt 3)) * (-D) ^ ((1 : ℝ) / 2) * (A ^ 3 - (w / 4) * B ^ 3) := by
            rw [hsgn3, show (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 by
              rw [pow_succ, Real.sq_sqrt (by norm_num)], hD16_3, hw4]
            ring
      _ = -(sgn / (3 * Real.sqrt 3)) * (-D) ^ ((1 : ℝ) / 2) *
            (3 * Real.sqrt 3 * |q| / (-D) ^ ((1 : ℝ) / 2)) := by rw [hA3_sub]
      _ = -q := by
            have hD12_nz : (-D) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
            dsimp only [sgn]
            field_simp [h3_nz, hD12_nz, hq_abs_nz]
  have hrho0_eq : cubicRho0Prime p q = u + v := by
    rw [cubicRho0Prime_def]
    change -3 * q * (-1 / D) ^ ((1 : ℝ) / 3) *
        ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (2 / 3) w +
      3 * p * q * (-1 / D) ^ ((2 : ℝ) / 3) *
        ordinaryHypergeometric (7 / 6 : ℝ) (2 / 3) (4 / 3) w = u + v
    rw [heul1, heul2, h1mw_rpow, hinvD, hD13, hD23]
    have hpow1 : (-D) ^ (-(1 / 3 : ℝ)) * (-D) ^ ((1 : ℝ) / 2) = (-D) ^ ((1 : ℝ) / 6) := by
      rw [hDm_pow]
      congr 1
      norm_num
    have hpow2 : (-D) ^ (-(2 / 3 : ℝ)) * (-D) ^ ((1 : ℝ) / 2) = ((-D) ^ ((1 : ℝ) / 6))⁻¹ := by
      rw [hDm_pow, show -(2 / 3 : ℝ) + 1 / 2 = -(1 / 6 : ℝ) by norm_num,
        ← Real.rpow_neg hDm.le]
    dsimp only [u, v, sgn]
    calc
      -3 * q * (-D) ^ (-(1 / 3 : ℝ)) * ((-D) ^ ((1 : ℝ) / 2) / (3 * Real.sqrt 3 * |q|) * A) +
          3 * p * q * (-D) ^ (-(2 / 3 : ℝ)) * ((-D) ^ ((1 : ℝ) / 2) / (3 * Real.sqrt 3 * |q|) * B)
        = -(q / |q| / Real.sqrt 3) * ((-D) ^ (-(1 / 3 : ℝ)) * (-D) ^ ((1 : ℝ) / 2)) * A +
            (q / |q| / Real.sqrt 3) *
              (p * ((-D) ^ (-(2 / 3 : ℝ)) * (-D) ^ ((1 : ℝ) / 2))) * B := by
            field_simp [h3_nz, hq_abs_nz]
      _ = -(q / |q| / Real.sqrt 3) * (-D) ^ ((1 : ℝ) / 6) * A +
            q / |q| / Real.sqrt 3 * (p / (-D) ^ ((1 : ℝ) / 6)) * B := by
            rw [hpow1, hpow2]
            simp only [div_eq_mul_inv]
  have hfs_eq : cubicFsPrime p q = -(sgn * Real.sqrt 3 / 2) * (u - v) := by
    rw [cubicFsPrime_def]
    change (1 / 2 : ℝ) * ((-D) ^ ((1 : ℝ) / 6) * A +
        p / (-D) ^ ((1 : ℝ) / 6) * ordinaryHypergeometric (2 / 3 : ℝ) (1 / 6) (4 / 3) w) =
      -(sgn * Real.sqrt 3 / 2) * (u - v)
    rw [hB_alt]
    dsimp only [u, v]
    calc
      (1 / 2 : ℝ) * ((-D) ^ ((1 : ℝ) / 6) * A + p / (-D) ^ ((1 : ℝ) / 6) * B)
        = sgn ^ 2 * ((1 / 2 : ℝ) * ((-D) ^ ((1 : ℝ) / 6) * A + p / (-D) ^ ((1 : ℝ) / 6) * B)) := by
            rw [hsgn2, one_mul]
      _ = -(sgn * Real.sqrt 3 / 2) * (-(sgn / Real.sqrt 3) * (-D) ^ ((1 : ℝ) / 6) * A -
            sgn / Real.sqrt 3 * (p / (-D) ^ ((1 : ℝ) / 6)) * B) := by
            field_simp [h3_nz]
            ring
  exact ⟨hsum, hprod, hrho0_eq, hfs_eq⟩

/-- `cubicRho0Prime p q` solves `x^3 + p x + q = 0` for all `q ≠ 0` and `|D| > |4 p^3|`. -/
theorem cubicRho0Prime_eval_eq_zero {p q : ℝ} (hq : q ≠ 0)
    (hlt : |4 * p ^ 3| < |trinomialDiscriminant 3 p q|) :
    (trinomialPoly 3 p q).eval (cubicRho0Prime p q) = 0 := by
  obtain ⟨hsum, hprod, hr0, _⟩ := rhoPrime_eq_birkeland hq hlt
  have hsumC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
  have hprodC := congrArg (fun r : ℝ ↦ (r : ℂ)) hprod
  have hr0C := congrArg (fun r : ℝ ↦ (r : ℂ)) hr0
  push_cast at hsumC hprodC hr0C
  have hC := cardano_root_zero hsumC hprodC
  rw [← hr0C] at hC
  exact Complex.ofReal_injective (by simpa [trinomialPoly_eval] using hC)

/-- `cubicRho1Prime p q` solves `x^3 + p x + q = 0` over `ℂ` for all `q ≠ 0` and `|D| > |4 p^3|`. -/
theorem cubicRho1Prime_eval_eq_zero {p q : ℝ} (hq : q ≠ 0)
    (hlt : |4 * p ^ 3| < |trinomialDiscriminant 3 p q|) :
    (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (cubicRho1Prime p q) = 0 := by
  set D : ℝ := trinomialDiscriminant 3 p q
  set w : ℝ := -4 * p ^ 3 / D
  set sgn : ℝ := q / |q|
  set A : ℝ := ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w
  set B : ℝ := ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w
  set u : ℝ := -(sgn / Real.sqrt 3) * (-D) ^ ((1 : ℝ) / 6) * A
  set v : ℝ := (sgn / Real.sqrt 3) * (p / (-D) ^ ((1 : ℝ) / 6)) * B
  have hbr := rhoPrime_eq_birkeland hq hlt
  change u ^ 3 + v ^ 3 = -q ∧ u * v = -p / 3 ∧
      cubicRho0Prime p q = u + v ∧
      cubicFsPrime p q = -(sgn * Real.sqrt 3 / 2) * (u - v) at hbr
  obtain ⟨hsum, hprod, hr0, hfs⟩ := hbr
  have hsumC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
  have hprodC := congrArg (fun r : ℝ ↦ (r : ℂ)) hprod
  push_cast at hsumC hprodC
  rw [trinomialPoly_eval, cubicRho1Prime_def, hr0, hfs]
  rcases lt_or_gt_of_ne hq with hqn | hqp
  · have hsgn : sgn = -1 := by dsimp [sgn]; rw [abs_of_neg hqn, div_neg_self hq]
    have hcombo :
        -(↑(u + v) : ℂ) / 2 + Complex.I * (↑(-(sgn * Real.sqrt 3 / 2) * (u - v)) : ℂ) =
          omega3 * (u : ℂ) + omega3 ^ 2 * (v : ℂ) := by
      rw [omega_combo_eq, hsgn]
      push_cast
      ring
    rw [hcombo]
    exact cardano_root_one hsumC hprodC
  · have hsgn : sgn = 1 := by dsimp [sgn]; rw [abs_of_pos hqp, div_self hq]
    have hcombo :
        -(↑(u + v) : ℂ) / 2 + Complex.I * (↑(-(sgn * Real.sqrt 3 / 2) * (u - v)) : ℂ) =
          omega3 ^ 2 * (u : ℂ) + omega3 * (v : ℂ) := by
      rw [omega_combo_conj_eq, hsgn]
      push_cast
      ring
    rw [hcombo]
    exact cardano_root_two hsumC hprodC

/-- `cubicRho2Prime p q` solves `x^3 + p x + q = 0` over `ℂ` for all `q ≠ 0` and `|D| > |4 p^3|`. -/
theorem cubicRho2Prime_eval_eq_zero {p q : ℝ} (hq : q ≠ 0)
    (hlt : |4 * p ^ 3| < |trinomialDiscriminant 3 p q|) :
    (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (cubicRho2Prime p q) = 0 := by
  have h1 := cubicRho1Prime_eval_eq_zero hq hlt
  rw [cubicRho2Prime_eq_star]
  have hconj := congrArg star h1
  simpa [trinomialPoly_eval, Complex.conj_ofReal] using hconj

/-- Connection equivalence `ρ₀ = ρ₀'`, `ρ₁ = ρ₁'`, `ρ₂ = ρ₂'` (`CC26_4.tex:318-373`) on the overlap
`0 < p, q ≠ 0` (where `0 < -27 q^2 / D < 1`). -/
theorem cubicRho_eq_cubicRhoPrime_of_p_pos {p q : ℝ} (hp : 0 < p) (hq : q ≠ 0) :
    cubicRho0 p q = cubicRho0Prime p q ∧
      cubicRho1 p q = cubicRho1Prime p q ∧
      cubicRho2 p q = cubicRho2Prime p q := by
  set D : ℝ := trinomialDiscriminant 3 p q
  have hreg := cubic_regime_of_p_pos hp hq
  have hD : D < 0 := hreg.2.2.2.2
  have hDm : 0 < -D := neg_pos.mpr hD
  set x : ℝ := -27 * q ^ 2 / D
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
    have hD_lt : 27 * q ^ 2 < -D := by
      have hDeq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
      have hp3 : 0 < 4 * p ^ 3 := by positivity
      linarith
    refine ⟨div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hq]) hD, ?_⟩
    rw [show x = (27 * q ^ 2) / (-D) by ring, div_lt_one hDm]
    exact hD_lt
  have h1mx : 1 - x = -4 * p ^ 3 / D := by
    simpa [x, div_eq_mul_inv, neg_div] using one_add_q_sq_div_discriminant_three hD.ne
  have hconn1 := real_kummer_connection_one_sub (a := 1 / 3) (b := 5 / 6) (c := 3 / 2)
    (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun k hk ↦ by
      have hk1 : (1 / 3 : ℝ) = (k : ℝ) := by linarith
      have hposR : (0 : ℝ) < (k : ℝ) := by linarith
      have hpos : (0 : ℤ) < k := Int.cast_pos.mp hposR
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
      linarith)
    hx_mem
  norm_num at hconn1
  rw [gamma_ratio_rho0_first, show Real.Gamma (-(1 / 3 : ℝ)) = Real.Gamma (-1 / 3) by ring_nf,
    show Real.Gamma (3 / 2) * Real.Gamma (-1 / 3) / (Real.Gamma (1 / 3) * Real.Gamma (5 / 6)) =
        Real.Gamma (3 / 2) * Real.Gamma (-(1 / 3)) / (Real.Gamma (1 / 3) * Real.Gamma (5 / 6)) by
      ring_nf,
    gamma_ratio_rho0_second] at hconn1
  have hconn2 := real_kummer_connection_one_sub (a := -1 / 6) (b := 1 / 3) (c := 1 / 2)
    (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun k hk ↦ by
      have hk1 : (1 / 3 : ℝ) = (k : ℝ) := by linarith
      have hposR : (0 : ℝ) < (k : ℝ) := by linarith
      have hpos : (0 : ℤ) < k := Int.cast_pos.mp hposR
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
      linarith)
    hx_mem
  norm_num at hconn2
  rw [gamma_ratio_fs_first, gamma_ratio_fs_second] at hconn2
  have hpow43 : (4 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hDinv_pos : 0 < -1 / D := by
    rw [show (-1 / D : ℝ) = 1 / (-D) by ring]
    exact div_pos one_pos hDm
  have h1mx13 : (1 - x) ^ ((1 : ℝ) / 3) =
      (2 : ℝ) ^ ((2 : ℝ) / 3) * p * (-1 / D) ^ ((1 : ℝ) / 3) := by
    rw [h1mx, show -4 * p ^ 3 / D = 4 * p ^ 3 * (-1 / D) by ring,
      Real.mul_rpow (by positivity) hDinv_pos.le,
      Real.mul_rpow (by norm_num) (by positivity), hpow43, ← Real.rpow_natCast p 3,
      ← Real.rpow_mul hp.le]
    norm_num
  have hm4D : (-4 / D : ℝ) ^ ((1 : ℝ) / 3) =
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (-1 / D) ^ ((1 : ℝ) / 3) := by
    rw [show (-4 / D : ℝ) = 4 * (-1 / D) by ring, Real.mul_rpow (by norm_num) hDinv_pos.le,
      hpow43]
  have h243 : (2 : ℝ) ^ ((4 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have h223_nz : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
  have hrho0 : cubicRho0 p q = cubicRho0Prime p q := by
    rw [cubicRho0_def, cubicRho0Prime_def]
    dsimp only
    rw [show -27 * q ^ 2 / trinomialDiscriminant 3 p q = x from rfl,
      show -4 * p ^ 3 / trinomialDiscriminant 3 p q = 1 - x from h1mx.symm,
      show trinomialDiscriminant 3 p q = D from rfl, hconn1, hm4D, h1mx13, h243]
    have hD13_sq : (-1 / D) ^ ((1 : ℝ) / 3) * (-1 / D) ^ ((1 : ℝ) / 3) =
        (-1 / D) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hDinv_pos]
      norm_num
    field_simp [h223_nz]
    have hnegD : (-(1 / D) : ℝ) = -1 / D := by ring
    simp only [hnegD]
    linear_combination p * ordinaryHypergeometric (7 / 6 : ℝ) (2 / 3) (4 / 3) (1 - x) * hD13_sq
  have hfs_eq :
      (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) * Real.sqrt 3 *
          ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) x =
        cubicFsPrime p q := by
    rw [cubicFsPrime_def]
    dsimp only
    rw [show (-(1 / 6 : ℝ)) = -1 / 6 by norm_num] at hconn2
    rw [show -4 * p ^ 3 / trinomialDiscriminant 3 p q = 1 - x from h1mx.symm,
      show trinomialDiscriminant 3 p q = D from rfl, hconn2, h1mx13]
    have hpref_simp :
        (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) * Real.sqrt 3 =
          (-D) ^ ((1 : ℝ) / 6) * (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h27 : Real.sqrt 27 = (3 : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, show (27 : ℝ) = 3 ^ 3 by norm_num, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.mul_rpow (by norm_num)
        (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (-D), ← Real.rpow_mul hDm.le,
        h27, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow (3 : ℝ),
        show ((1 : ℝ) / 2) * (1 / 3) = 1 / 6 by norm_num,
        show ((3 : ℝ) / 2) * (1 / 3) = 1 / 2 by norm_num, neg_div, Real.rpow_neg (by norm_num)]
      have h312 : (3 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
      field_simp [h312]
    have hpow_comb1 : (2 : ℝ) ^ (-(1 : ℝ) / 3) * (1 / (2 : ℝ) ^ ((2 : ℝ) / 3)) = 1 / 2 := by
      rw [neg_div, Real.rpow_neg (by norm_num)]
      simp only [one_div]
      rw [← mul_inv, ← Real.rpow_add (by norm_num)]
      norm_num
    have hpow_comb2 :
        (2 : ℝ) ^ (-(1 : ℝ) / 3) * ((2 : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((4 : ℝ) / 3)) =
        1 / 2 := by
      rw [h243, neg_div, Real.rpow_neg (by norm_num)]
      field_simp [h223_nz]
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    have hDm_inv : (-1 / D) ^ ((1 : ℝ) / 3) = (-D) ^ (-(1 : ℝ) / 3) := by
      rw [show (-1 / D : ℝ) = (-D)⁻¹ by ring, Real.inv_rpow hDm.le, neg_div,
        ← Real.rpow_neg hDm.le]
    have hD16_mul : (-D) ^ ((1 : ℝ) / 6) * (-D) ^ (-(1 : ℝ) / 3) = ((-D) ^ ((1 : ℝ) / 6))⁻¹ := by
      rw [← Real.rpow_add hDm, show (1 : ℝ) / 6 + -(1 : ℝ) / 3 = -(1 / 6 : ℝ) by norm_num,
        Real.rpow_neg hDm.le]
    rw [hpref_simp, mul_assoc, mul_add, mul_add]
    have ht1 : (-D) ^ ((1 : ℝ) / 6) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 3) *
          (1 / (2 : ℝ) ^ ((2 : ℝ) / 3) *
            ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) (1 - x))) =
        (1 / 2 : ℝ) * ((-D) ^ ((1 : ℝ) / 6) *
          ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) (1 - x)) := by
      calc
        (-D) ^ ((1 : ℝ) / 6) * ((2 : ℝ) ^ (-(1 : ℝ) / 3) * (1 / (2 : ℝ) ^ ((2 : ℝ) / 3) *
            ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) (1 - x)))
          = ((2 : ℝ) ^ (-(1 : ℝ) / 3) * (1 / (2 : ℝ) ^ ((2 : ℝ) / 3))) *
              ((-D) ^ ((1 : ℝ) / 6) *
                ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) (1 - x)) := by ring
        _ = (1 / 2 : ℝ) * ((-D) ^ ((1 : ℝ) / 6) *
              ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) (1 - x)) := by
            rw [hpow_comb1]
    have ht2 : (-D) ^ ((1 : ℝ) / 6) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 3) *
          ((2 : ℝ) ^ ((2 : ℝ) / 3) * p * (-1 / D) ^ ((1 : ℝ) / 3) *
            (1 / (2 : ℝ) ^ ((4 : ℝ) / 3)) *
            ordinaryHypergeometric (2 / 3 : ℝ) (1 / 6) (4 / 3) (1 - x))) =
        (1 / 2 : ℝ) * (p / (-D) ^ ((1 : ℝ) / 6) *
          ordinaryHypergeometric (2 / 3 : ℝ) (1 / 6) (4 / 3) (1 - x)) := by
      rw [hDm_inv]
      calc
        (-D) ^ ((1 : ℝ) / 6) * ((2 : ℝ) ^ (-(1 : ℝ) / 3) *
            ((2 : ℝ) ^ ((2 : ℝ) / 3) * p * (-D) ^ (-(1 : ℝ) / 3) *
              (1 / (2 : ℝ) ^ ((4 : ℝ) / 3)) *
              ordinaryHypergeometric (2 / 3 : ℝ) (1 / 6) (4 / 3) (1 - x)))
          = ((2 : ℝ) ^ (-(1 : ℝ) / 3) *
              ((2 : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((4 : ℝ) / 3))) *
            (p * ((-D) ^ ((1 : ℝ) / 6) * (-D) ^ (-(1 : ℝ) / 3))) *
            ordinaryHypergeometric (2 / 3 : ℝ) (1 / 6) (4 / 3) (1 - x) := by ring
        _ = (1 / 2 : ℝ) * (p / (-D) ^ ((1 : ℝ) / 6) *
              ordinaryHypergeometric (2 / 3 : ℝ) (1 / 6) (4 / 3) (1 - x)) := by
            rw [hpow_comb2, hD16_mul, div_eq_mul_inv]
            ring
    rw [ht1, ht2]
    ring
  have hreal_eq :
      (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
          (q / 3 * Real.sqrt (-27 / D) *
            ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x) =
        -(cubicRho0 p q / 2) := by
    rw [cubicRho0_def]
    change (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
        (q / 3 * Real.sqrt (-27 / D) *
          ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x) =
      -(-q * (-4 / D) ^ ((1 : ℝ) / 3) *
          ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x / 2)
    have hfac :
        (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) * (q / 3 * Real.sqrt (-27 / D)) =
          q * (-4 / D) ^ ((1 : ℝ) / 3) / 2 := by
      have hpos1 : 0 ≤ Real.sqrt (-D) / (2 * Real.sqrt 27) := by positivity
      have hm4D_pos : 0 < -4 / D := by
        rw [show (-4 / D : ℝ) = 4 / (-D) by ring]
        exact div_pos (by norm_num) hDm
      have hpos2 : 0 ≤ -4 / D := hm4D_pos.le
      have h27_eq : Real.sqrt (-27 / D) = Real.sqrt 27 / Real.sqrt (-D) := by
        rw [show -27 / D = 27 / (-D) by ring, Real.sqrt_div (by norm_num)]
      have hc :
          (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) * (Real.sqrt (-27 / D) / 3) =
            (-4 / D) ^ ((1 : ℝ) / 3) / 2 := by
        have h1 : (((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
            (Real.sqrt (-27 / D) / 3)) ^ 3) = -4 / D / 8 := by
          rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos1]
          norm_num
          rw [h27_eq, div_pow, div_pow, show Real.sqrt 27 ^ 3 = 27 * Real.sqrt 27 by
              rw [pow_succ, Real.sq_sqrt (by norm_num)],
            show Real.sqrt (-D) ^ 3 = (-D) * Real.sqrt (-D) by
              rw [pow_succ, Real.sq_sqrt hDm.le]]
          have hsq27 : Real.sqrt 27 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          have hsqD : Real.sqrt (-D) ≠ 0 := Real.sqrt_ne_zero'.mpr hDm
          field_simp [hsq27, hsqD, hDm.ne']
          ring
        have h2 : ((-4 / D) ^ ((1 : ℝ) / 3) / 2) ^ 3 = -4 / D / 8 := by
          rw [div_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos2]
          norm_num
        have h12 : (((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
            (Real.sqrt (-27 / D) / 3)) ^ 3) = ((-4 / D) ^ ((1 : ℝ) / 3) / 2) ^ 3 := h1.trans h2.symm
        have hr13 := congrArg (fun z : ℝ ↦ z ^ ((1 : ℝ) / 3)) h12
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at hr13
        simpa using hr13
      calc
        (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) * (q / 3 * Real.sqrt (-27 / D))
          = q * ((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
              (Real.sqrt (-27 / D) / 3)) := by ring
        _ = q * ((-4 / D) ^ ((1 : ℝ) / 3) / 2) := by rw [hc]
        _ = q * (-4 / D) ^ ((1 : ℝ) / 3) / 2 := by ring
    calc
      (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
          (q / 3 * Real.sqrt (-27 / D) *
            ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x)
        = ((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
            (q / 3 * Real.sqrt (-27 / D))) *
            ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x := by ring
      _ = q * (-4 / D) ^ ((1 : ℝ) / 3) / 2 *
            ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x := by rw [hfac]
      _ = -(-q * (-4 / D) ^ ((1 : ℝ) / 3) *
            ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x / 2) := by ring
  refine ⟨hrho0, ?_, ?_⟩
  · rw [cubicRho1_def, cubicRho1Prime_def, ← hrho0]
    have hreC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal_eq
    have himC := congrArg (fun r : ℝ ↦ (r : ℂ)) hfs_eq
    push_cast at hreC himC
    calc
      cubicRho1 p q
        = (((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
            (q / 3 * Real.sqrt (-27 / D) *
              ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x) : ℝ) : ℂ) +
          Complex.I * (((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
            Real.sqrt 3 * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) x : ℝ) : ℂ) := by
            rw [cubicRho1_def]
            dsimp only
            push_cast
            ring
      _ = -(cubicRho0 p q : ℂ) / 2 + Complex.I * (cubicFsPrime p q : ℂ) := by
            push_cast
            rw [hreC, himC]
            ring
  · rw [cubicRho2_def, cubicRho2Prime_def, ← hrho0]
    have hreC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal_eq
    have himC := congrArg (fun r : ℝ ↦ (r : ℂ)) hfs_eq
    push_cast at hreC himC
    calc
      cubicRho2 p q
        = (((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
            (q / 3 * Real.sqrt (-27 / D) *
              ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x) : ℝ) : ℂ) -
          Complex.I * (((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
            Real.sqrt 3 * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) x : ℝ) : ℂ) := by
            rw [cubicRho2_def]
            dsimp only
            push_cast
            ring
      _ = -(cubicRho0 p q : ℂ) / 2 - Complex.I * (cubicFsPrime p q : ℂ) := by
            push_cast
            rw [hreC, himC]
            ring

/-- Boundary convergence witness for `cubicFsPrime` at `|D| = |4 p^3|` (`CC26_4.tex:378`):
at `(p, q) = (-6, 8)`, `|D| = 864 = |4 p^3|`, yet both series in `eq:Fsprime` converge
absolutely (`c - a - b = 1/2 > 0`). -/
theorem erratum_sec2_fsprime_boundary_witness :
    let p : ℝ := -6
    let q : ℝ := 8
    p ≠ 0 ∧ q ≠ 0 ∧ |trinomialDiscriminant 3 p q| = |4 * p ^ 3| ∧
      Summable (fun n : ℕ ↦
        |ordinaryHypergeometricCoefficient (-1 / 6 : ℝ) (1 / 3) (2 / 3) n *
          (-4 * p ^ 3 / trinomialDiscriminant 3 p q) ^ n|) ∧
      Summable (fun n : ℕ ↦
        |ordinaryHypergeometricCoefficient (2 / 3 : ℝ) (1 / 6) (4 / 3) n *
          (-4 * p ^ 3 / trinomialDiscriminant 3 p q) ^ n|) := by
  have hD : trinomialDiscriminant 3 (-6 : ℝ) 8 = -864 := by
    rw [trinomialDiscriminant_three_eq]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hD]
    norm_num
  · refine summable_abs_ordinaryHypergeometric_of_abs_le_one
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) ?_
    rw [hD]
    norm_num
  · refine summable_abs_ordinaryHypergeometric_of_abs_le_one
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) ?_
    rw [hD]
    norm_num

end

end Papers.arxiv_2606_23750
