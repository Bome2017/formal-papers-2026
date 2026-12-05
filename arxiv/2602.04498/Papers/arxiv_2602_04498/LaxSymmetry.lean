module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren
   Wang, S. Y. Lou, "Painleve solitons of AKNS system and irrational algebraic solitons of NLS
   equations", arXiv:2602.04498 (v3), https://arxiv.org/abs/2602.04498. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04498.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lax Pair Compatibility, Auxiliary Field, Lie Point Symmetry, and Dynamic Systems

This module formalizes Section 2 of Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, and S. Y. Lou,
*Painlevé solitons of AKNS system and irrational algebraic solitons of NLS equations*
(`arXiv:2602.04498v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.«arxiv-2602.04498».isZeroCurvatureAt_aknsLax_iff`,
  `Papers.«arxiv-2602.04498».isZeroCurvatureAt_aknsLax_of_isAKNSSolutionAt`,
  `Papers.«arxiv-2602.04498».isAKNSSolutionAt_of_isZeroCurvatureAt_aknsLax`,
  `Papers.«arxiv-2602.04498».isZeroCurvatureAt_aknsLax_iff_isAKNSSolutionAt`
- `Papers.«arxiv-2602.04498».auxField_compatibility`,
  `Papers.«arxiv-2602.04498».auxField_mixed_deriv_eq`
- `Papers.«arxiv-2602.04498».symX`, `symT`, `symDelta`, `symP`, `symQ`, `symPhi`, `symPsi`,
  `symF`, `sigmaP`, `sigmaQ`, `sigmaPhi`, `sigmaPsi`, `sigmaF`,
  `Papers.«arxiv-2602.04498».lieSymmetry_extendedAKNS`
- `Papers.«arxiv-2602.04498».dynPhi1`, `dynPhi2`,
  `Papers.«arxiv-2602.04498».dynSystem_of_symmetryInvariance`
- `Papers.«arxiv-2602.04498».eq_q_literal_counterexample`,
  `Papers.«arxiv-2602.04498».eq_tdyn_phi_t_literal_counterexample`

## Source correspondence
- `eq:AKNS`, `eq:Lax`–`eq:Lat` (`NLSE.tex:76-88`): `isZeroCurvatureAt_aknsLax_iff`.
- `eq:fx`–`eq:ft` (`NLSE.tex:90-93`): `auxField_compatibility`, `auxField_mixed_deriv_eq`.
- `eq:sym`–`XT` (`NLSE.tex:95-129`): `symX`..`symF`, `sigmaP`..`sigmaF`, `lieSymmetry_extendedAKNS`.
- `eq:tdyn`, `eq:xdyn`, `eq:q` (`NLSE.tex:133-151`): `dynSystem_of_symmetryInvariance`,
  `eq_q_literal_counterexample`, `eq_tdyn_phi_t_literal_counterexample`.

## Formalization notes
- `eq:q` (`NLSE.tex:150`) omits a factor of `φ` in `2 b^{3/2} (2 λ T + b X) φ / (T ψ)`;
  see `eq_q_literal_counterexample`.
- `eq:tdyn` (`NLSE.tex:137`) prints `i φ / (4 T^2)` instead of `i φ / (2 T^2)` in `φ_t`;
  see `eq_tdyn_phi_t_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2602_04498

open Complex Matrix

private lemma sb_pow_four_eq_one {b sb : ℂ} (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b) :
    sb ^ 4 = 1 := by
  linear_combination (sb ^ 2 + b) * hsb + hb

private lemma sb_ne_zero_of_sq {b sb : ℂ} (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b) : sb ≠ 0 := by
  intro h0
  have h4 := sb_pow_four_eq_one hb hsb
  rw [h0, zero_pow (by norm_num)] at h4
  exact zero_ne_one h4

private lemma b_ne_zero_of_sq {b : ℂ} (hb : b ^ 2 = 1) : b ≠ 0 := by
  intro h0; rw [h0, zero_pow (by norm_num)] at hb; exact zero_ne_one hb

private lemma complex_sb_reduce {sb : ℂ} (hsb4 : sb ^ 4 = 1) :
    I ^ 2 = -1 ∧ I ^ 3 = -I ∧
      sb ^ 4 = 1 ∧ sb ^ 5 = sb ∧ sb ^ 6 = sb ^ 2 ∧ sb ^ 7 = sb ^ 3 ∧ sb ^ 8 = 1 ∧ sb ^ 9 = sb := by
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI3 : I ^ 3 = -I := by rw [pow_succ, hI2]; ring
  have hsb5 : sb ^ 5 = sb := by rw [pow_succ, hsb4, one_mul]
  have hsb6 : sb ^ 6 = sb ^ 2 := by rw [pow_succ, hsb5, sq]
  have hsb7 : sb ^ 7 = sb ^ 3 := by rw [pow_succ, hsb6]; ring
  have hsb8 : sb ^ 8 = 1 := by rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add, hsb4, one_mul]
  have hsb9 : sb ^ 9 = sb := by rw [pow_succ, hsb8, one_mul]
  exact ⟨hI2, hI3, hsb4, hsb5, hsb6, hsb7, hsb8, hsb9⟩

private lemma differentiableAt_of_const_mul {f : ℝ → ℂ} {c : ℂ} {x : ℝ} (hc : c ≠ 0)
    (h : DifferentiableAt ℝ (fun y ↦ c * f y) x) : DifferentiableAt ℝ f x := by
  have h1 := h.const_mul c⁻¹
  have hfun : (fun y ↦ c⁻¹ * (c * f y)) = f := by funext y; field_simp [hc]
  rwa [hfun] at h1

private lemma aknsLaxU_eq_fun (sb lam : ℂ) (p q : ℝ → ℝ → ℂ) :
    aknsLaxU sb lam p q = fun y s ↦
      matrixTwo (-I * lam) (I * sb * q y s) (-I * sb * p y s) (I * lam) := by
  funext y s; exact aknsLaxU_def sb lam p q y s

private lemma aknsLaxV_eq_fun (b sb lam : ℂ) (p q : ℝ → ℝ → ℂ) :
    aknsLaxV b sb lam p q (dx p) (dx q) = fun y s ↦
      matrixTwo (-(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p y s * q y s))
        (-(1 / 2 : ℂ) * (dx q y s - 2 * I * q y s * lam) * (b * sb))
        (-(1 / 2 : ℂ) * I * (2 * p y s * lam - I * dx p y s) * (b * sb))
        ((1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p y s * q y s)) := by
  funext y s; exact aknsLaxV_def b sb lam p q (dx p) (dx q) y s

/-! ### 1. Zero-Curvature Compatibility (`eq:Lax`–`eq:Lat` ↔ `eq:AKNS`) -/

/-- Zero-curvature compatibility of the AKNS Lax pair `(aknsLaxU, aknsLaxV)` at `(x, t)` is
equivalent to the AKNS equations (`eq:AKNS`) under `HasDerivAt` regularity of `p, q, p_x, q_x`. -/
theorem isZeroCurvatureAt_aknsLax_iff {b sb lam : ℂ} (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b)
    {p q : ℝ → ℝ → ℂ} {x t : ℝ} {pt px pxx qt qx qxx : ℂ}
    (hpx : HasDerivAt (fun y ↦ p y t) px x) (hpxx : HasDerivAt (fun y ↦ dx p y t) pxx x)
    (hpt : HasDerivAt (fun r ↦ p x r) pt t) (hqx : HasDerivAt (fun y ↦ q y t) qx x)
    (hqxx : HasDerivAt (fun y ↦ dx q y t) qxx x) (hqt : HasDerivAt (fun r ↦ q x r) qt t) :
    Matrix.IsZeroCurvatureAt (aknsLaxU sb lam p q)
        (aknsLaxV b sb lam p q (dx p) (dx q)) x t ↔
      pt + (1 / 2 : ℂ) * b * I * pxx - I * p x t ^ 2 * q x t = 0 ∧
      qt - (1 / 2 : ℂ) * b * I * qxx + I * q x t ^ 2 * p x t = 0 := by
  rw [aknsLaxU_eq_fun, aknsLaxV_eq_fun, Matrix.isZeroCurvatureAt_matrixTwo_iff]
  have hm00 : HasDerivAt (fun _ : ℝ ↦ -I * lam) 0 t := hasDerivAt_const t (-I * lam)
  have hm01 : HasDerivAt (fun s ↦ I * sb * q x s) (I * sb * qt) t := hqt.const_mul (I * sb)
  have hm10 : HasDerivAt (fun s ↦ -I * sb * p x s) (-I * sb * pt) t := hpt.const_mul (-I * sb)
  have hm11 : HasDerivAt (fun _ : ℝ ↦ I * lam) 0 t := hasDerivAt_const t (I * lam)
  have hA : HasDerivAt (fun y ↦ -(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p y t * q y t))
      (-(1 / 2 : ℂ) * I * (0 + (px * q x t + p x t * qx))) x :=
    ((hasDerivAt_const x (2 * b * lam ^ 2)).add (hpx.mul hqx)).const_mul (-(1 / 2 : ℂ) * I)
  have hB : HasDerivAt (fun y ↦ -(1 / 2 : ℂ) * (dx q y t - 2 * I * q y t * lam) * (b * sb))
      (-(1 / 2 : ℂ) * (qxx - 2 * I * qx * lam) * (b * sb)) x :=
    ((hqxx.sub ((hqx.const_mul (2 * I)).mul_const lam)).const_mul (-(1 / 2 : ℂ))).mul_const _
  have hC : HasDerivAt (fun y ↦ -(1 / 2 : ℂ) * I * (2 * p y t * lam - I * dx p y t) * (b * sb))
      (-(1 / 2 : ℂ) * I * (2 * px * lam - I * pxx) * (b * sb)) x :=
    ((((hpx.const_mul 2).mul_const lam).sub (hpxx.const_mul I)).const_mul
      (-(1 / 2 : ℂ) * I)).mul_const _
  have hD : HasDerivAt (fun y ↦ (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p y t * q y t))
      ((1 / 2 : ℂ) * I * (0 + (px * q x t + p x t * qx))) x :=
    ((hasDerivAt_const x (2 * b * lam ^ 2)).add (hpx.mul hqx)).const_mul ((1 / 2 : ℂ) * I)
  have hdxp : dx p x t = px := by rw [dx_def]; exact hpx.deriv
  have hdxq : dx q x t = qx := by rw [dx_def]; exact hqx.deriv
  have hsb_ne : sb ≠ 0 := sb_ne_zero_of_sq hb hsb
  have hsb4 := sb_pow_four_eq_one hb hsb
  rcases complex_sb_reduce hsb4 with ⟨hI2, hI3, -, -, -, -, -, -⟩
  have h00_eq : deriv (fun _ : ℝ ↦ -I * lam) t +
      (I * sb * q x t * (-(1 / 2 : ℂ) * I * (2 * p x t * lam - I * dx p x t) * (b * sb)) -
        -I * sb * p x t * (-(1 / 2 : ℂ) * (dx q x t - 2 * I * q x t * lam) * (b * sb))) =
      deriv (fun y ↦ -(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p y t * q y t)) x := by
    rw [hm00.deriv, hA.deriv, hdxp, hdxq, ← hsb]; ring_nf; simp only [hI3, hsb4]; ring
  have h11_eq : deriv (fun _ : ℝ ↦ I * lam) t +
      (-I * sb * p x t * (-(1 / 2 : ℂ) * (dx q x t - 2 * I * q x t * lam) * (b * sb)) -
        I * sb * q x t * (-(1 / 2 : ℂ) * I * (2 * p x t * lam - I * dx p x t) * (b * sb))) =
      deriv (fun y ↦ (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p y t * q y t)) x := by
    rw [hm11.deriv, hD.deriv, hdxp, hdxq, ← hsb]; ring_nf; simp only [hI3, hsb4]; ring
  have h01_iff : (deriv (fun s ↦ I * sb * q x s) t +
      ((-I * lam - I * lam) * (-(1 / 2 : ℂ) * (dx q x t - 2 * I * q x t * lam) * (b * sb)) -
        I * sb * q x t * (-(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t) -
          (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t))) =
      deriv (fun y ↦ -(1 / 2 : ℂ) * (dx q y t - 2 * I * q y t * lam) * (b * sb)) x) ↔
      qt - (1 / 2 : ℂ) * b * I * qxx + I * q x t ^ 2 * p x t = 0 := by
    rw [hm01.deriv, hB.deriv, hdxq, ← sub_eq_zero]
    have hfactor : I * sb * qt +
        ((-I * lam - I * lam) * (-(1 / 2 : ℂ) * (qx - 2 * I * q x t * lam) * (b * sb)) -
          I * sb * q x t * (-(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t) -
            (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t))) -
        -(1 / 2 : ℂ) * (qxx - 2 * I * qx * lam) * (b * sb) =
        (I * sb) * (qt - (1 / 2 : ℂ) * b * I * qxx + I * q x t ^ 2 * p x t) := by
      ring_nf; simp only [hI2]; ring
    rw [hfactor, mul_eq_zero]
    exact or_iff_right (mul_ne_zero Complex.I_ne_zero hsb_ne)
  have h10_iff : (deriv (fun s ↦ -I * sb * p x s) t +
      (-I * sb * p x t * (-(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t) -
          (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t)) -
        (-I * lam - I * lam) * (-(1 / 2 : ℂ) * I * (2 * p x t * lam - I * dx p x t) * (b * sb))) =
      deriv (fun y ↦ -(1 / 2 : ℂ) * I * (2 * p y t * lam - I * dx p y t) * (b * sb)) x) ↔
      pt + (1 / 2 : ℂ) * b * I * pxx - I * p x t ^ 2 * q x t = 0 := by
    rw [hm10.deriv, hC.deriv, hdxp, ← sub_eq_zero]
    have hfactor : -I * sb * pt +
        (-I * sb * p x t * (-(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t) -
            (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t)) -
          (-I * lam - I * lam) * (-(1 / 2 : ℂ) * I * (2 * p x t * lam - I * px) * (b * sb))) -
        -(1 / 2 : ℂ) * I * (2 * px * lam - I * pxx) * (b * sb) =
        (-I * sb) * (pt + (1 / 2 : ℂ) * b * I * pxx - I * p x t ^ 2 * q x t) := by
      ring_nf; simp only [hI2, hI3]; ring
    rw [hfactor, mul_eq_zero]
    exact or_iff_right (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hsb_ne)
  constructor
  · rintro ⟨-, -, -, h01, h10, -⟩; exact ⟨h10_iff.mp h10, h01_iff.mp h01⟩
  · rintro ⟨hp_eq, hq_eq⟩
    exact ⟨⟨hm00.differentiableAt, hm01.differentiableAt, hm10.differentiableAt,
      hm11.differentiableAt⟩, ⟨hA.differentiableAt, hB.differentiableAt, hC.differentiableAt,
      hD.differentiableAt⟩, h00_eq, h01_iff.mpr hq_eq, h10_iff.mpr hp_eq, h11_eq⟩

/-- Every solution of the AKNS system (`eq:AKNS`) gives a zero-curvature AKNS Lax pair. -/
theorem isZeroCurvatureAt_aknsLax_of_isAKNSSolutionAt {b sb lam : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b) {p q : ℝ → ℝ → ℂ} {x t : ℝ}
    (h : IsAKNSSolutionAt b p q x t) :
    Matrix.IsZeroCurvatureAt (aknsLaxU sb lam p q)
      (aknsLaxV b sb lam p q (dx p) (dx q)) x t := by
  rw [isAKNSSolutionAt_def] at h
  rcases h with ⟨pt, px, pxx, qt, qx, qxx, hpx, hpxx, hpt, hqx, hqxx, hqt, hp_eq, hq_eq⟩
  exact (isZeroCurvatureAt_aknsLax_iff hb hsb hpx hpxx hpt hqx hqxx hqt).mpr ⟨hp_eq, hq_eq⟩

/-- Conversely, a zero-curvature AKNS Lax pair with spatially differentiable `(p, q)` solves
the AKNS system (`eq:AKNS`). -/
theorem isAKNSSolutionAt_of_isZeroCurvatureAt_aknsLax {b sb lam : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b) {p q : ℝ → ℝ → ℂ} {x t : ℝ}
    (hpx_d : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hqx_d : DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hzc : Matrix.IsZeroCurvatureAt (aknsLaxU sb lam p q)
      (aknsLaxV b sb lam p q (dx p) (dx q)) x t) :
    IsAKNSSolutionAt b p q x t := by
  have hzc' := hzc
  rw [aknsLaxU_eq_fun, aknsLaxV_eq_fun, Matrix.isZeroCurvatureAt_matrixTwo_iff] at hzc'
  rcases hzc' with ⟨⟨-, hm01, hm10, -⟩, ⟨-, hB, hC, -⟩, -⟩
  have hsb_ne : sb ≠ 0 := sb_ne_zero_of_sq hb hsb
  have hb_ne : b ≠ 0 := b_ne_zero_of_sq hb
  have hqt_d : DifferentiableAt ℝ (fun s ↦ q x s) t :=
    differentiableAt_of_const_mul (mul_ne_zero Complex.I_ne_zero hsb_ne) hm01
  have hpt_d : DifferentiableAt ℝ (fun s ↦ p x s) t :=
    differentiableAt_of_const_mul (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hsb_ne) hm10
  have hqxx_d : DifferentiableAt ℝ (fun y ↦ dx q y t) x := by
    have hB' : DifferentiableAt ℝ
        (fun y ↦ (-(1 / 2 : ℂ) * (b * sb)) * (dx q y t - 2 * I * q y t * lam)) x := by
      convert hB using 1; funext y; ring
    have h1 := differentiableAt_of_const_mul
      (mul_ne_zero (by norm_num) (mul_ne_zero hb_ne hsb_ne)) hB'
    simpa only [sub_add_cancel] using h1.fun_add ((hqx_d.const_mul (2 * I)).mul_const lam)
  have hpxx_d : DifferentiableAt ℝ (fun y ↦ dx p y t) x := by
    have hC' : DifferentiableAt ℝ
        (fun y ↦ (-(1 / 2 : ℂ) * I * (b * sb)) * (2 * p y t * lam - I * dx p y t)) x := by
      convert hC using 1; funext y; ring
    have h1 := differentiableAt_of_const_mul
      (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (mul_ne_zero hb_ne hsb_ne)) hC'
    have h3 : DifferentiableAt ℝ (fun y ↦ I * dx p y t) x := by
      simpa only [sub_sub_cancel] using ((hpx_d.const_mul 2).mul_const lam).fun_sub h1
    exact differentiableAt_of_const_mul Complex.I_ne_zero h3
  have heq := (isZeroCurvatureAt_aknsLax_iff hb hsb hpx_d.hasDerivAt hpxx_d.hasDerivAt
    hpt_d.hasDerivAt hqx_d.hasDerivAt hqxx_d.hasDerivAt hqt_d.hasDerivAt).mp hzc
  rw [isAKNSSolutionAt_def]
  exact ⟨_, _, _, _, _, _, hpx_d.hasDerivAt, hpxx_d.hasDerivAt, hpt_d.hasDerivAt,
    hqx_d.hasDerivAt, hqxx_d.hasDerivAt, hqt_d.hasDerivAt, heq.1, heq.2⟩

/-- Full equivalence between zero curvature of `(aknsLaxU, aknsLaxV)` and `IsAKNSSolutionAt`
when `p` and `q` are spatially differentiable at `(x, t)`. -/
theorem isZeroCurvatureAt_aknsLax_iff_isAKNSSolutionAt {b sb lam : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b) {p q : ℝ → ℝ → ℂ} {x t : ℝ}
    (hpx_d : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hqx_d : DifferentiableAt ℝ (fun y ↦ q y t) x) :
    Matrix.IsZeroCurvatureAt (aknsLaxU sb lam p q)
        (aknsLaxV b sb lam p q (dx p) (dx q)) x t ↔
      IsAKNSSolutionAt b p q x t :=
  ⟨isAKNSSolutionAt_of_isZeroCurvatureAt_aknsLax hb hsb hpx_d hqx_d,
   isZeroCurvatureAt_aknsLax_of_isAKNSSolutionAt hb hsb⟩

/-! ### 2. Auxiliary Field Compatibility (`eq:fx`–`eq:ft`) -/

/-- Algebraic mixed-partial compatibility `(f_x)_t = (f_t)_x` of the auxiliary field equations
(`eq:fx`–`eq:ft`) along any solution `(φ, ψ)` of the AKNS Lax pair (`eq:Lax`–`eq:Lat`). -/
theorem auxField_compatibility {b sb lam p px q qx phi phix phit psi psix psit : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b)
    (hphix : phix = I * (-lam * phi + sb * q * psi))
    (hpsix : psix = I * (-sb * p * phi + lam * psi))
    (hphit : phit = -(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * phi -
      (1 / 2 : ℂ) * (qx - 2 * I * q * lam) * (b * sb) * psi)
    (hpsit : psit = -(1 / 2 : ℂ) * I * (2 * p * lam - I * px) * (b * sb) * phi +
      (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * psi) :
    phit * psi + phi * psit =
      -(1 / 2 : ℂ) * (b * sb) *
        (px * phi ^ 2 + 2 * p * phi * phix + qx * psi ^ 2 + 2 * q * psi * psix -
          4 * (b * sb) * lam * (phix * psi + phi * psix)) := by
  subst hphix hpsix hphit hpsit
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hb_sb2 : b * sb ^ 2 = 1 := by linear_combination b * hsb + hb
  linear_combination (1 / 2 : ℂ) * b * sb * px * phi ^ 2 * hI2 -
    2 * I * b * sb * lam * (q * psi ^ 2 - p * phi ^ 2) * hb_sb2

/-- Function-level mixed-partial compatibility of (`eq:fx`–`eq:ft`) at any point where
`IsAKNSLaxPairAt b sb lam p q phi psi x t` holds. -/
theorem auxField_mixed_deriv_eq {b sb lam : ℂ} (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b)
    {p q phi psi : ℝ → ℝ → ℂ} {x t : ℝ}
    (hlax : IsAKNSLaxPairAt b sb lam p q phi psi x t) :
    ∃ d : ℂ,
      HasDerivAt (fun r ↦ phi x r * psi x r) d t ∧
      HasDerivAt (fun y ↦ -(1 / 2 : ℂ) * (b * sb) *
        (p y t * phi y t ^ 2 + q y t * psi y t ^ 2 -
          4 * (b * sb) * lam * phi y t * psi y t)) d x := by
  rw [isAKNSLaxPairAt_def] at hlax
  rcases hlax with ⟨phix, psix, phit, psit, px, qx, hpx, hqx, hphix, hpsix, hphit, hpsit,
    eq_phix, eq_psix, eq_phit, eq_psit⟩
  have hftx : HasDerivAt (fun y ↦ -(1 / 2 : ℂ) * (b * sb) *
      (p y t * phi y t ^ 2 + q y t * psi y t ^ 2 - 4 * (b * sb) * lam * phi y t * psi y t))
      (-(1 / 2 : ℂ) * (b * sb) *
        (px * phi x t ^ 2 + 2 * p x t * phi x t * phix + qx * psi x t ^ 2 +
          2 * q x t * psi x t * psix - 4 * (b * sb) * lam * (phix * psi x t + phi x t * psix)))
      x := by
    have hphi2 : HasDerivAt (fun y ↦ phi y t ^ 2) (2 * phi x t * phix) x := by
      convert hphix.fun_mul hphix using 1
      · funext y; ring
      · ring
    have hpsi2 : HasDerivAt (fun y ↦ psi y t ^ 2) (2 * psi x t * psix) x := by
      convert hpsix.fun_mul hpsix using 1
      · funext y; ring
      · ring
    have h1 : HasDerivAt (fun y ↦ p y t * phi y t ^ 2)
        (px * phi x t ^ 2 + 2 * p x t * phi x t * phix) x := by
      convert hpx.fun_mul hphi2 using 1; ring
    have h2 : HasDerivAt (fun y ↦ q y t * psi y t ^ 2)
        (qx * psi x t ^ 2 + 2 * q x t * psi x t * psix) x := by
      convert hqx.fun_mul hpsi2 using 1; ring
    have h3 : HasDerivAt (fun y ↦ 4 * (b * sb) * lam * phi y t * psi y t)
        (4 * (b * sb) * lam * (phix * psi x t + phi x t * psix)) x := by
      convert (hphix.fun_mul hpsix).const_mul (4 * (b * sb) * lam) using 1; funext y; ring
    convert ((h1.fun_add h2).fun_sub h3).const_mul (-(1 / 2 : ℂ) * (b * sb)) using 1; ring
  rw [← auxField_compatibility hb hsb eq_phix eq_psix eq_phit eq_psit] at hftx
  exact ⟨phit * psi x t + phi x t * psit, hphit.fun_mul hpsit, hftx⟩

/-! ### 3. Infinitesimal Lie Point Symmetry (`eq:sym`–`XT`) -/

/-- Spatial infinitesimal generator `X = a t + c x + x₀` (`XT`). -/
def symX (a c x₀ x t : ℂ) : ℂ := a * t + c * x + x₀

/-- Temporal infinitesimal generator `T = 2 c t + t₀` (`XT`). -/
def symT (c t₀ t : ℂ) : ℂ := 2 * c * t + t₀

/-- Spectral parameter variation `δ = -c λ - (1/2) a b` (`XT`). -/
noncomputable def symDelta (b a c lam : ℂ) : ℂ := -c * lam - (1 / 2 : ℂ) * a * b

/-- Field generator `P = -i b a x p + m ψ² + φ₀ p` (`XT`). -/
def symP (b a m phi₀ x p psi : ℂ) : ℂ := -I * b * a * x * p + m * psi ^ 2 + phi₀ * p

/-- Field generator `Q = i b a x q - m φ² - 2 c q - φ₀ q` (`XT`). -/
def symQ (b a c m phi₀ x q phi : ℂ) : ℂ := I * b * a * x * q - m * phi ^ 2 - 2 * c * q - phi₀ * q

/-- Eigenfunction generator `Φ = (1/2) φ (i b a x - 2 i √b m f - 2 c - φ₀ + n)` (`XT`). -/
noncomputable def symPhi (b sb a c m n phi₀ x phi f : ℂ) : ℂ :=
  (1 / 2 : ℂ) * phi * (I * b * a * x - 2 * I * sb * m * f - 2 * c - phi₀ + n)

/-- Eigenfunction generator `Ψ = -(1/2) ψ (i b a x + 2 i √b m f - φ₀ - n)` (`XT`). -/
noncomputable def symPsi (b sb a m n phi₀ x psi f : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * psi * (I * b * a * x + 2 * I * sb * m * f - phi₀ - n)

/-- Auxiliary-field generator `F = -i √b m f² + n f + f₀` (`XT`). -/
def symF (sb m n f₀ f : ℂ) : ℂ := -I * sb * m * f ^ 2 + n * f + f₀

/-- Evolutionary symmetry component `σ^p = P - X p_x - T p_t` (`eq:sym`). -/
def sigmaP (b a c x₀ t₀ m phi₀ x t p px pt psi : ℂ) : ℂ :=
  symP b a m phi₀ x p psi - symX a c x₀ x t * px - symT c t₀ t * pt

/-- Evolutionary symmetry component `σ^q = Q - X q_x - T q_t` (`eq:sym`). -/
def sigmaQ (b a c x₀ t₀ m phi₀ x t q qx qt phi : ℂ) : ℂ :=
  symQ b a c m phi₀ x q phi - symX a c x₀ x t * qx - symT c t₀ t * qt

/-- Evolutionary symmetry component `σ^φ = Φ - X φ_x - T φ_t` (`eq:sym`). -/
noncomputable def sigmaPhi (b sb a c x₀ t₀ m n phi₀ x t phi phix phit f : ℂ) : ℂ :=
  symPhi b sb a c m n phi₀ x phi f - symX a c x₀ x t * phix - symT c t₀ t * phit

/-- Evolutionary symmetry component `σ^ψ = Ψ - X ψ_x - T ψ_t` (`eq:sym`). -/
noncomputable def sigmaPsi (b sb a c x₀ t₀ m n phi₀ x t psi psix psit f : ℂ) : ℂ :=
  symPsi b sb a m n phi₀ x psi f - symX a c x₀ x t * psix - symT c t₀ t * psit

/-- Evolutionary symmetry component `σ^f = F - X f_x - T f_t` (`eq:sym`). -/
def sigmaF (sb a c x₀ t₀ m n f₀ x t f fx ft : ℂ) : ℂ :=
  symF sb m n f₀ f - symX a c x₀ x t * fx - symT c t₀ t * ft

theorem symX_def (a c x₀ x t : ℂ) : symX a c x₀ x t = a * t + c * x + x₀ := by rfl
theorem symT_def (c t₀ t : ℂ) : symT c t₀ t = 2 * c * t + t₀ := by rfl
theorem symDelta_def (b a c lam : ℂ) : symDelta b a c lam = -c * lam - (1 / 2 : ℂ) * a * b := by rfl
theorem symP_def (b a m phi₀ x p psi : ℂ) :
    symP b a m phi₀ x p psi = -I * b * a * x * p + m * psi ^ 2 + phi₀ * p := by rfl
theorem symQ_def (b a c m phi₀ x q phi : ℂ) :
    symQ b a c m phi₀ x q phi = I * b * a * x * q - m * phi ^ 2 - 2 * c * q - phi₀ * q := by rfl
theorem symPhi_def (b sb a c m n phi₀ x phi f : ℂ) :
    symPhi b sb a c m n phi₀ x phi f =
      (1 / 2 : ℂ) * phi * (I * b * a * x - 2 * I * sb * m * f - 2 * c - phi₀ + n) := by rfl
theorem symPsi_def (b sb a m n phi₀ x psi f : ℂ) :
    symPsi b sb a m n phi₀ x psi f =
      -(1 / 2 : ℂ) * psi * (I * b * a * x + 2 * I * sb * m * f - phi₀ - n) := by rfl
theorem symF_def (sb m n f₀ f : ℂ) :
    symF sb m n f₀ f = -I * sb * m * f ^ 2 + n * f + f₀ := by rfl
theorem sigmaP_def (b a c x₀ t₀ m phi₀ x t p px pt psi : ℂ) :
    sigmaP b a c x₀ t₀ m phi₀ x t p px pt psi =
      symP b a m phi₀ x p psi - symX a c x₀ x t * px - symT c t₀ t * pt := by rfl
theorem sigmaQ_def (b a c x₀ t₀ m phi₀ x t q qx qt phi : ℂ) :
    sigmaQ b a c x₀ t₀ m phi₀ x t q qx qt phi =
      symQ b a c m phi₀ x q phi - symX a c x₀ x t * qx - symT c t₀ t * qt := by rfl
theorem sigmaPhi_def (b sb a c x₀ t₀ m n phi₀ x t phi phix phit f : ℂ) :
    sigmaPhi b sb a c x₀ t₀ m n phi₀ x t phi phix phit f =
      symPhi b sb a c m n phi₀ x phi f - symX a c x₀ x t * phix - symT c t₀ t * phit := by rfl
theorem sigmaPsi_def (b sb a c x₀ t₀ m n phi₀ x t psi psix psit f : ℂ) :
    sigmaPsi b sb a c x₀ t₀ m n phi₀ x t psi psix psit f =
      symPsi b sb a m n phi₀ x psi f - symX a c x₀ x t * psix - symT c t₀ t * psit := by rfl
theorem sigmaF_def (sb a c x₀ t₀ m n f₀ x t f fx ft : ℂ) :
    sigmaF sb a c x₀ t₀ m n f₀ x t f fx ft =
      symF sb m n f₀ f - symX a c x₀ x t * fx - symT c t₀ t * ft := by rfl

/-- Infinitesimal Lie point symmetry (`eq:sym`–`XT`) of the extended AKNS system (`eq:AKNS`,
`eq:Lax`–`eq:Lat`, `eq:fx`–`eq:ft`): for any constants `a, c, x₀, t₀, f₀, lam, m, n, phi₀, b, sb`
with `b² = 1`, `sb² = b` and any prolonged jet solving the extended AKNS system, all 8 linearized
equations (`AKNS_p`, `AKNS_q`, `Lax_φ`, `Lax_ψ`, `Lat_φ`, `Lat_ψ`, `fx`, `ft`) vanish identically.
-/
theorem lieSymmetry_extendedAKNS
    {a c x₀ t₀ lam m n phi₀ b sb x t : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b)
    (p px pxx pxxx pxxxx q qx qxx qxxx qxxxx phi psi f : ℂ) :
    let pt := -(1 / 2 : ℂ) * b * I * pxx + I * p ^ 2 * q
    let qt := (1 / 2 : ℂ) * b * I * qxx - I * q ^ 2 * p
    let pxt := -(1 / 2 : ℂ) * b * I * pxxx + I * (2 * p * px * q + p ^ 2 * qx)
    let qxt := (1 / 2 : ℂ) * b * I * qxxx - I * (2 * q * qx * p + q ^ 2 * px)
    let pxxt := -(1 / 2 : ℂ) * b * I * pxxxx +
      I * (2 * px ^ 2 * q + 2 * p * pxx * q + 4 * p * px * qx + p ^ 2 * qxx)
    let qxxt := (1 / 2 : ℂ) * b * I * qxxxx -
      I * (2 * qx ^ 2 * p + 2 * q * qxx * p + 4 * q * qx * px + q ^ 2 * pxx)
    let ptt := -(1 / 2 : ℂ) * b * I * pxxt + I * (2 * p * pt * q + p ^ 2 * qt)
    let qtt := (1 / 2 : ℂ) * b * I * qxxt - I * (2 * q * qt * p + q ^ 2 * pt)
    let phix := I * (-lam * phi + sb * q * psi)
    let psix := I * (-sb * p * phi + lam * psi)
    let phit := -(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * phi -
      (1 / 2 : ℂ) * (qx - 2 * I * q * lam) * (b * sb) * psi
    let psit := -(1 / 2 : ℂ) * I * (2 * p * lam - I * px) * (b * sb) * phi +
      (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * psi
    let phixx := I * (-lam * phix + sb * (qx * psi + q * psix))
    let psixx := I * (-sb * (px * phi + p * phix) + lam * psix)
    let phixt := I * (-lam * phit + sb * (qt * psi + q * psit))
    let psixt := I * (-sb * (pt * phi + p * phit) + lam * psit)
    let phitt := -(1 / 2 : ℂ) * I * (pt * q + p * qt) * phi -
      (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * phit -
      (1 / 2 : ℂ) * (qxt - 2 * I * qt * lam) * (b * sb) * psi -
      (1 / 2 : ℂ) * (qx - 2 * I * q * lam) * (b * sb) * psit
    let psitt := -(1 / 2 : ℂ) * I * (2 * pt * lam - I * pxt) * (b * sb) * phi -
      (1 / 2 : ℂ) * I * (2 * p * lam - I * px) * (b * sb) * phit +
      (1 / 2 : ℂ) * I * (pt * q + p * qt) * psi +
      (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * psit
    let fx := phi * psi
    let ft := -(1 / 2 : ℂ) * (b * sb) * (p * phi ^ 2 + q * psi ^ 2 - 4 * (b * sb) * lam * phi * psi)
    let fxx := phix * psi + phi * psix
    let fxt := phit * psi + phi * psit
    let ftt := -(1 / 2 : ℂ) * (b * sb) *
      (pt * phi ^ 2 + 2 * p * phi * phit + qt * psi ^ 2 + 2 * q * psi * psit -
        4 * (b * sb) * lam * (phit * psi + phi * psit))
    let X := symX a c x₀ x t
    let T := symT c t₀ t
    let δ := symDelta b a c lam
    let sigP := sigmaP b a c x₀ t₀ m phi₀ x t p px pt psi
    let sigQ := sigmaQ b a c x₀ t₀ m phi₀ x t q qx qt phi
    let sigPhi := sigmaPhi b sb a c x₀ t₀ m n phi₀ x t phi phix phit f
    let sigPsi := sigmaPsi b sb a c x₀ t₀ m n phi₀ x t psi psix psit f
    let sigPx := (-I * b * a * p - I * b * a * x * px + 2 * m * psi * psix + phi₀ * px) -
      c * px - X * pxx - T * pxt
    let sigPxx := (-2 * I * b * a * px - I * b * a * x * pxx +
      2 * m * (psix ^ 2 + psi * psixx) + phi₀ * pxx) - 2 * c * pxx - X * pxxx - T * pxxt
    let sigPt := (-I * b * a * x * pt + 2 * m * psi * psit + phi₀ * pt) -
      a * px - X * pxt - 2 * c * pt - T * ptt
    let sigQx := (I * b * a * q + I * b * a * x * qx - 2 * m * phi * phix -
      2 * c * qx - phi₀ * qx) - c * qx - X * qxx - T * qxt
    let sigQxx := (2 * I * b * a * qx + I * b * a * x * qxx -
      2 * m * (phix ^ 2 + phi * phixx) - 2 * c * qxx - phi₀ * qxx) -
      2 * c * qxx - X * qxxx - T * qxxt
    let sigQt := (I * b * a * x * qt - 2 * m * phi * phit - 2 * c * qt - phi₀ * qt) -
      a * qx - X * qxt - 2 * c * qt - T * qtt
    let sigPhix :=
      ((1 / 2 : ℂ) * phix * (I * b * a * x - 2 * I * sb * m * f - 2 * c - phi₀ + n) +
        (1 / 2 : ℂ) * phi * (I * b * a - 2 * I * sb * m * fx)) - c * phix - X * phixx - T * phixt
    let sigPhit :=
      ((1 / 2 : ℂ) * phit * (I * b * a * x - 2 * I * sb * m * f - 2 * c - phi₀ + n) +
        (1 / 2 : ℂ) * phi * (-2 * I * sb * m * ft)) -
      a * phix - X * phixt - 2 * c * phit - T * phitt
    let sigPsix :=
      (-(1 / 2 : ℂ) * psix * (I * b * a * x + 2 * I * sb * m * f - phi₀ - n) -
        (1 / 2 : ℂ) * psi * (I * b * a + 2 * I * sb * m * fx)) - c * psix - X * psixx - T * psixt
    let sigPsit :=
      (-(1 / 2 : ℂ) * psit * (I * b * a * x + 2 * I * sb * m * f - phi₀ - n) -
        (1 / 2 : ℂ) * psi * (2 * I * sb * m * ft)) - a * psix - X * psixt - 2 * c * psit - T * psitt
    let sigFx := (-2 * I * sb * m * f + n) * fx - c * fx - X * fxx - T * fxt
    let sigFt := (-2 * I * sb * m * f + n) * ft - a * fx - X * fxt - 2 * c * ft - T * ftt
    (sigPt + (1 / 2 : ℂ) * b * I * sigPxx - 2 * I * p * q * sigP - I * p ^ 2 * sigQ = 0) ∧
    (sigQt - (1 / 2 : ℂ) * b * I * sigQxx + 2 * I * q * p * sigQ + I * q ^ 2 * sigP = 0) ∧
    (sigPhix - I * (-δ * phi - lam * sigPhi + sb * sigQ * psi + sb * q * sigPsi) = 0) ∧
    (sigPsix - I * (-sb * sigP * phi - sb * p * sigPhi + δ * psi + lam * sigPsi) = 0) ∧
    (sigPhit + (1 / 2 : ℂ) * I * (4 * b * lam * δ + sigP * q + p * sigQ) * phi +
      (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * sigPhi +
      (1 / 2 : ℂ) * (sigQx - 2 * I * sigQ * lam - 2 * I * q * δ) * (b * sb) * psi +
      (1 / 2 : ℂ) * (qx - 2 * I * q * lam) * (b * sb) * sigPsi = 0) ∧
    (sigPsit + (1 / 2 : ℂ) * I * (2 * sigP * lam + 2 * p * δ - I * sigPx) * (b * sb) * phi +
      (1 / 2 : ℂ) * I * (2 * p * lam - I * px) * (b * sb) * sigPhi -
      (1 / 2 : ℂ) * I * (4 * b * lam * δ + sigP * q + p * sigQ) * psi -
      (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * sigPsi = 0) ∧
    (sigFx - (sigPhi * psi + phi * sigPsi) = 0) ∧
    (sigFt + (1 / 2 : ℂ) * (b * sb) *
      (sigP * phi ^ 2 + 2 * p * phi * sigPhi + sigQ * psi ^ 2 + 2 * q * psi * sigPsi -
        4 * (b * sb) * δ * phi * psi -
        4 * (b * sb) * lam * (sigPhi * psi + phi * sigPsi)) = 0) := by
  have hsb4 := sb_pow_four_eq_one hb hsb
  rcases complex_sb_reduce hsb4 with ⟨hI2, hI3, -, hsb5, -, hsb7, hsb8, -⟩
  dsimp only
  simp only [symX_def, symT_def, symDelta_def, symP_def, symQ_def, symPhi_def, symPsi_def,
    sigmaP_def, sigmaQ_def, sigmaPhi_def, sigmaPsi_def]
  rw [← hsb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring_nf; simp only [hI2, hI3, hsb4]; ring
  · ring_nf; simp only [hI2, hI3, hsb4]; ring
  · ring
  · ring
  · ring_nf; simp only [hI2, hI3, hsb4, hsb5, hsb7]; ring
  · ring_nf; simp only [hI3, hsb4, hsb5, hsb7]; ring
  · ring
  · ring_nf; simp only [hI2, hsb7, hsb8]; ring

/-! ### 4. Dynamic Systems (`eq:tdyn`, `eq:xdyn`, `eq:q`) and Source Discrepancy Witnesses -/

/-- Auxiliary shorthand `φ₁ = 2 i λ (X - c x) - φ₀` (`eq:tdyn`). -/
def dynPhi1 (a c x₀ lam phi₀ x t : ℂ) : ℂ :=
  2 * I * lam * (symX a c x₀ x t - c * x) - phi₀

/-- Auxiliary shorthand `φ₂ = (√b / 2) (i n + i φ₀ - 2 c λ x)` (`eq:tdyn`). -/
noncomputable def dynPhi2 (sb c lam n phi₀ x : ℂ) : ℂ :=
  (sb / 2) * (I * n + I * phi₀ - 2 * c * lam * x)

theorem dynPhi1_def (a c x₀ lam phi₀ x t : ℂ) :
    dynPhi1 a c x₀ lam phi₀ x t = 2 * I * lam * (symX a c x₀ x t - c * x) - phi₀ := by rfl

theorem dynPhi2_def (sb c lam n phi₀ x : ℂ) :
    dynPhi2 sb c lam n phi₀ x = (sb / 2) * (I * n + I * phi₀ - 2 * c * lam * x) := by rfl

/-- Derivation of the repaired `q`-relation (`eq:q`), the exact `x`-dynamic system (`eq:xdyn`),
and the repaired `t`-dynamic system (`eq:tdyn`) from the extended AKNS system (`eq:Lax`–`eq:Lat`,
`eq:fx`–`eq:ft`) and symmetry invariance `σ = 0` (`eq:sym`) with `δ = 0`, `T ≠ 0`, `φ ≠ 0`,
`ψ ≠ 0`. -/
theorem dynSystem_of_symmetryInvariance
    {a c x₀ t₀ f₀ lam m n phi₀ b sb smb x t p px pt q phi phix phit psi psix psit f fx ft : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b) (hsmb : smb = I * sb)
    (hT : symT c t₀ t ≠ 0) (hphi : phi ≠ 0) (hpsi : psi ≠ 0)
    (hdelta : symDelta b a c lam = 0)
    (hphix : phix = I * (-lam * phi + sb * q * psi))
    (hpsix : psix = I * (-sb * p * phi + lam * psi))
    (hpsit : psit = -(1 / 2 : ℂ) * I * (2 * p * lam - I * px) * (b * sb) * phi +
      (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * psi)
    (hfx : fx = phi * psi)
    (hft : ft = -(1 / 2 : ℂ) * (b * sb) *
      (p * phi ^ 2 + q * psi ^ 2 - 4 * (b * sb) * lam * phi * psi))
    (hsigP : sigmaP b a c x₀ t₀ m phi₀ x t p px pt psi = 0)
    (hsigPhi : sigmaPhi b sb a c x₀ t₀ m n phi₀ x t phi phix phit f = 0)
    (hsigPsi : sigmaPsi b sb a c x₀ t₀ m n phi₀ x t psi psix psit f = 0)
    (hsigF : sigmaF sb a c x₀ t₀ m n f₀ x t f fx ft = 0) :
    let X := symX a c x₀ x t
    let T := symT c t₀ t
    let F := symF sb m n f₀ f
    let phi1 := dynPhi1 a c x₀ lam phi₀ x t
    let phi2 := dynPhi2 sb c lam n phi₀ x
    (q = -(phi ^ 2 / psi ^ 2) * p +
      2 * (b * sb) * (2 * lam * T + b * X) * phi / (T * psi) -
      2 * sb * F / (T * psi ^ 2)) ∧
    (fx = phi * psi) ∧
    (px = 2 * I * lam * p - smb * p ^ 2 * phi / psi +
      (2 * I * psi / (T * phi)) * (phi2 + b * f * m + sb * lam * X + (b * sb) * lam ^ 2 * T) -
      2 * b * I * F * p / (T * psi * phi)) ∧
    (phix = -smb * p * phi ^ 2 / psi +
      (I * phi / T) * (2 * b * c * x + 2 * c * lam * t + 2 * b * x₀ + 3 * lam * t₀) -
      (2 * b * I / (T * psi)) * (n * f + f₀ - smb * m * f ^ 2)) ∧
    (psix = I * (-sb * p * phi + lam * psi)) ∧
    (ft = (F - psi * phi * X) / T) ∧
    (pt = smb * X * phi * p ^ 2 / (T * psi) + (m * psi ^ 2 - p * phi1) / T +
      (2 * b * I * X / (phi * psi * T ^ 2)) *
        (F * p - (m * f + b * phi2 + (b * sb) * lam * X + sb * lam ^ 2 * T) * psi ^ 2)) ∧
    (phit = smb * X * p * phi ^ 2 / (T * psi) -
      (I * phi / (2 * T ^ 2)) *
        (4 * b * X ^ 2 +
          T * (2 * sb * f * m + 2 * c * lam * x - 2 * c * I + n * I - phi₀ * I + 6 * lam * X)) +
      2 * I * b * F * X / (T ^ 2 * psi)) ∧
    (psit = (I / (2 * T)) *
      (2 * sb * X * p * phi -
        (2 * sb * f * m - 2 * c * lam * x + n * I + phi₀ * I + 2 * lam * X) * psi)) := by
  have hsb4 := sb_pow_four_eq_one hb hsb
  rcases complex_sb_reduce hsb4 with ⟨hI2, -, -, hsb5, hsb6, hsb7, hsb8, hsb9⟩
  have ha : a = -2 * b * c * lam := by
    rw [symDelta_def] at hdelta; linear_combination -2 * b * hdelta - a * hb
  have hq : q = -(phi ^ 2 / psi ^ 2) * p +
      2 * (b * sb) * (2 * lam * symT c t₀ t + b * symX a c x₀ x t) * phi / (symT c t₀ t * psi) -
      2 * sb * symF sb m n f₀ f / (symT c t₀ t * psi ^ 2) := by
    rw [sigmaF_def, hfx, hft] at hsigF
    have hmul := congrArg (· * (2 * sb)) hsigF
    simp only [zero_mul] at hmul; field_simp [hT, hpsi]; rw [← hsb] at hmul ⊢
    linear_combination (by ring_nf; simp only [hsb4, hsb5, hsb7]; ring :
      q * symT c t₀ t * psi ^ 2 -
        (-(phi ^ 2 * p * symT c t₀ t) +
          2 * (sb ^ 2 * sb) * (2 * lam * symT c t₀ t + sb ^ 2 * symX a c x₀ x t) * phi * psi -
          2 * sb * symF sb m n f₀ f) =
      (symF sb m n f₀ f - symX a c x₀ x t * (phi * psi) -
        symT c t₀ t * (-(1 / 2 : ℂ) * (sb ^ 2 * sb) *
          (p * phi ^ 2 + q * psi ^ 2 - 4 * (sb ^ 2 * sb) * lam * phi * psi))) * (2 * sb)) + hmul
  have hft_eq : ft = (symF sb m n f₀ f - psi * phi * symX a c x₀ x t) / symT c t₀ t := by
    rw [sigmaF_def, hfx] at hsigF; field_simp [hT]; linear_combination -hsigF
  have hphix_eq : phix = -smb * p * phi ^ 2 / psi +
      (I * phi / symT c t₀ t) * (2 * b * c * x + 2 * c * lam * t + 2 * b * x₀ + 3 * lam * t₀) -
      (2 * b * I / (symT c t₀ t * psi)) * (n * f + f₀ - smb * m * f ^ 2) := by
    rw [hphix, hq, hsmb]; field_simp [hT, hpsi]
    simp only [symX_def, symT_def, symF_def, ha]; rw [← hsb]
    ring_nf; simp only [hsb4, hsb6, hsb8]; ring
  have hpsit_eq : psit = (I / (2 * symT c t₀ t)) *
      (2 * sb * symX a c x₀ x t * p * phi -
        (2 * sb * f * m - 2 * c * lam * x + n * I + phi₀ * I + 2 * lam * symX a c x₀ x t) *
          psi) := by
    rw [sigmaPsi_def, hpsix] at hsigPsi
    have hmul := congrArg (· * (2 : ℂ)) hsigPsi
    simp only [zero_mul] at hmul; field_simp [hT]
    simp only [symPsi_def, symX_def, symT_def, ha] at hmul ⊢; rw [← hsb] at hmul ⊢
    rw [← add_zero (psit * 2 * (2 * c * t + t₀)), ← hmul]
    ring_nf; simp only [hI2, hsb4]; ring
  have hpx_eq : px = 2 * I * lam * p - smb * p ^ 2 * phi / psi +
      (2 * I * psi / (symT c t₀ t * phi)) *
        (dynPhi2 sb c lam n phi₀ x + b * f * m + sb * lam * symX a c x₀ x t +
          (b * sb) * lam ^ 2 * symT c t₀ t) -
      2 * b * I * symF sb m n f₀ f * p / (symT c t₀ t * psi * phi) := by
    have hpx_iso : px * phi =
        (-psit - I * p * lam * (b * sb) * phi +
          (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * psi) * (2 * sb) := by
      have hlat : (1 / 2 : ℂ) * (b * sb) * phi * px =
          -psit - I * p * lam * (b * sb) * phi +
            (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p * q) * psi := by
        linear_combination hpsit + (1 / 2 : ℂ) * (b * sb) * phi * px * hI2
      rw [← congrArg (· * (2 * sb)) hlat]; linear_combination -px * phi * (b * hsb + hb)
    rw [hpsit_eq, hq] at hpx_iso; rw [hsmb]; field_simp [hT, hphi, hpsi]
    have hmul := congrArg (· * (symT c t₀ t * psi)) hpx_iso
    have hlhs : px * phi * psi * symT c t₀ t = (px * phi) * (symT c t₀ t * psi) := by ring
    rw [hlhs, hmul]; field_simp [hT, hpsi]
    simp only [dynPhi2_def, symX_def, symT_def, symF_def, ha]; rw [← hsb]
    ring_nf; simp only [hsb4, hsb6, hsb8]; ring
  have hpt_eq : pt = smb * symX a c x₀ x t * phi * p ^ 2 / (symT c t₀ t * psi) +
      (m * psi ^ 2 - p * dynPhi1 a c x₀ lam phi₀ x t) / symT c t₀ t +
      (2 * b * I * symX a c x₀ x t / (phi * psi * symT c t₀ t ^ 2)) *
        (symF sb m n f₀ f * p -
          (m * f + b * dynPhi2 sb c lam n phi₀ x + (b * sb) * lam * symX a c x₀ x t +
            sb * lam ^ 2 * symT c t₀ t) * psi ^ 2) := by
    rw [sigmaP_def, hpx_eq] at hsigP
    have hpt_iso : pt * symT c t₀ t = symP b a m phi₀ x p psi -
        symX a c x₀ x t * (2 * I * lam * p - I * sb * p ^ 2 * phi / psi +
          (2 * I * psi / (symT c t₀ t * phi)) *
            (dynPhi2 sb c lam n phi₀ x + b * f * m + sb * lam * symX a c x₀ x t +
              (b * sb) * lam ^ 2 * symT c t₀ t) -
          2 * b * I * symF sb m n f₀ f * p / (symT c t₀ t * psi * phi)) := by
      rw [← hsmb]; linear_combination -hsigP
    rw [hsmb]; field_simp [hT, hphi, hpsi]
    have hmul := congrArg (· * (phi * psi * symT c t₀ t)) hpt_iso
    have hlhs : pt * phi * symT c t₀ t ^ 2 * psi =
        (pt * symT c t₀ t) * (phi * psi * symT c t₀ t) := by ring
    rw [hlhs, hmul]; field_simp [hT, hphi, hpsi]
    simp only [symP_def, symX_def, symT_def, symF_def, dynPhi1_def, dynPhi2_def, ha]
    rw [← hsb]; ring_nf; simp only [hsb4, hsb5, hsb7, hsb9]; ring
  have hphit_eq : phit = smb * symX a c x₀ x t * p * phi ^ 2 / (symT c t₀ t * psi) -
      (I * phi / (2 * symT c t₀ t ^ 2)) *
        (4 * b * symX a c x₀ x t ^ 2 +
          symT c t₀ t *
            (2 * sb * f * m + 2 * c * lam * x - 2 * c * I + n * I - phi₀ * I +
              6 * lam * symX a c x₀ x t)) +
      2 * I * b * symF sb m n f₀ f * symX a c x₀ x t / (symT c t₀ t ^ 2 * psi) := by
    rw [sigmaPhi_def, hphix_eq] at hsigPhi
    have hphit_iso : phit * symT c t₀ t = symPhi b sb a c m n phi₀ x phi f -
        symX a c x₀ x t * (-(I * sb) * p * phi ^ 2 / psi +
          (I * phi / symT c t₀ t) *
            (2 * b * c * x + 2 * c * lam * t + 2 * b * x₀ + 3 * lam * t₀) -
          (2 * b * I / (symT c t₀ t * psi)) * (n * f + f₀ - (I * sb) * m * f ^ 2)) := by
      rw [← hsmb]; linear_combination -hsigPhi
    rw [hsmb]; field_simp [hT, hpsi]
    have hmul := congrArg (· * (2 * symT c t₀ t * psi)) hphit_iso
    have hlhs : phit * symT c t₀ t ^ 2 * psi * 2 =
        (phit * symT c t₀ t) * (2 * symT c t₀ t * psi) := by ring
    rw [hlhs, hmul]; field_simp [hT, hpsi]
    simp only [symPhi_def, symX_def, symT_def, symF_def, ha]; rw [← hsb]
    ring_nf; simp only [hI2, hsb4, hsb6]; ring
  exact ⟨hq, hfx, hpx_eq, hphix_eq, hpsix, hft_eq, hpt_eq, hphit_eq, hpsit_eq⟩

/-! ### Smooth Global Counterexample Witness for Literal `eq:q` and Literal `eq:tdyn` (`φ_t`) -/

private noncomputable def ceExp (x t : ℝ) : ℂ := Complex.exp (-2 * I * ((x : ℂ) + (t : ℂ)))

private lemma hasDerivAt_ceExp_x (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ceExp y t) (-2 * I * ceExp x t) x := by
  have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const (t : ℂ)).const_mul (-2 * I)
  have h2 := h1.cexp
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h2
  rw [mul_comm (Complex.exp _)] at h2
  exact h2

private lemma hasDerivAt_ceExp_t (x t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ceExp x r) (-2 * I * ceExp x t) t := by
  have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_add (x : ℂ)).const_mul (-2 * I)
  have h2 := h1.cexp
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h2
  rw [mul_comm (Complex.exp _)] at h2
  exact h2

/-- Smooth global solution of the extended AKNS system with `b = sb = 1`, `smb = I`, `x₀ = 1`,
`t₀ = -1`, `c = a = λ = m = n = φ₀ = f₀ = 0`, satisfying `σ = 0` everywhere on `ℝ × ℝ`. -/
private lemma smooth_symInvariant_witness :
    let p : ℝ → ℝ → ℂ := fun _ _ ↦ 0
    let q : ℝ → ℝ → ℂ := fun y r ↦ -4 * ceExp y r
    let phi : ℝ → ℝ → ℂ := fun y r ↦ 2 * ceExp y r
    let psi : ℝ → ℝ → ℂ := fun _ _ ↦ 1
    let f : ℝ → ℝ → ℂ := fun y r ↦ I * ceExp y r
    (∀ y r : ℝ, IsAKNSSolutionAt 1 p q y r) ∧
    (∀ y r : ℝ, IsAKNSLaxPairAt 1 1 0 p q phi psi y r) ∧
    (∀ y r : ℝ, IsAuxFieldAt 1 1 0 p q phi psi f y r) ∧
    (∀ y r : ℝ,
      sigmaP 1 0 0 1 (-1) 0 0 (y : ℂ) (r : ℂ) (p y r) (dx p y r) (dt p y r) (psi y r) = 0 ∧
      sigmaQ 1 0 0 1 (-1) 0 0 (y : ℂ) (r : ℂ) (q y r) (dx q y r) (dt q y r) (phi y r) = 0 ∧
      sigmaPhi 1 1 0 0 1 (-1) 0 0 0 (y : ℂ) (r : ℂ)
        (phi y r) (dx phi y r) (dt phi y r) (f y r) = 0 ∧
      sigmaPsi 1 1 0 0 1 (-1) 0 0 0 (y : ℂ) (r : ℂ)
        (psi y r) (dx psi y r) (dt psi y r) (f y r) = 0 ∧
      sigmaF 1 0 0 1 (-1) 0 0 0 (y : ℂ) (r : ℂ) (f y r) (dx f y r) (dt f y r) = 0) := by
  intro p q phi psi f
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hpx : ∀ y r, HasDerivAt (fun z ↦ p z r) 0 y := fun y r ↦ hasDerivAt_const y 0
  have hpt : ∀ y r, HasDerivAt (fun s ↦ p y s) 0 r := fun y r ↦ hasDerivAt_const r 0
  have hpxx : ∀ y r, HasDerivAt (fun z ↦ dx p z r) 0 y := fun y r ↦ by
    have hfun : (fun z ↦ dx p z r) = fun _ ↦ 0 := by funext z; rw [dx_def]; exact (hpx z r).deriv
    rw [hfun]; exact hasDerivAt_const y 0
  have hqx : ∀ y r, HasDerivAt (fun z ↦ q z r) (8 * I * ceExp y r) y := fun y r ↦ by
    convert (hasDerivAt_ceExp_x y r).const_mul (-4 : ℂ) using 1; ring
  have hqt : ∀ y r, HasDerivAt (fun s ↦ q y s) (8 * I * ceExp y r) r := fun y r ↦ by
    convert (hasDerivAt_ceExp_t y r).const_mul (-4 : ℂ) using 1; ring
  have hqxx : ∀ y r, HasDerivAt (fun z ↦ dx q z r) (16 * ceExp y r) y := fun y r ↦ by
    have hfun : (fun z ↦ dx q z r) = fun z ↦ 8 * I * ceExp z r := by
      funext z; rw [dx_def]; exact (hqx z r).deriv
    rw [hfun]; convert (hasDerivAt_ceExp_x y r).const_mul (8 * I) using 1
    linear_combination 16 * ceExp y r * hI2
  have hphix : ∀ y r, HasDerivAt (fun z ↦ phi z r) (-4 * I * ceExp y r) y := fun y r ↦ by
    convert (hasDerivAt_ceExp_x y r).const_mul (2 : ℂ) using 1; ring
  have hphit : ∀ y r, HasDerivAt (fun s ↦ phi y s) (-4 * I * ceExp y r) r := fun y r ↦ by
    convert (hasDerivAt_ceExp_t y r).const_mul (2 : ℂ) using 1; ring
  have hpsix : ∀ y r, HasDerivAt (fun z ↦ psi z r) 0 y := fun y r ↦ hasDerivAt_const y 1
  have hpsit : ∀ y r, HasDerivAt (fun s ↦ psi y s) 0 r := fun y r ↦ hasDerivAt_const r 1
  have hfx : ∀ y r, HasDerivAt (fun z ↦ f z r) (2 * ceExp y r) y := fun y r ↦ by
    convert (hasDerivAt_ceExp_x y r).const_mul I using 1; linear_combination 2 * ceExp y r * hI2
  have hft : ∀ y r, HasDerivAt (fun s ↦ f y s) (2 * ceExp y r) r := fun y r ↦ by
    convert (hasDerivAt_ceExp_t y r).const_mul I using 1; linear_combination 2 * ceExp y r * hI2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y r; rw [isAKNSSolutionAt_def]
    exact ⟨0, 0, 0, 8 * I * ceExp y r, 8 * I * ceExp y r, 16 * ceExp y r,
      hpx y r, hpxx y r, hpt y r, hqx y r, hqxx y r, hqt y r, by simp [p], by simp [p]; ring⟩
  · intro y r; rw [isAKNSLaxPairAt_def]
    exact ⟨-4 * I * ceExp y r, 0, -4 * I * ceExp y r, 0, 0, 8 * I * ceExp y r,
      hpx y r, hqx y r, hphix y r, hpsix y r, hphit y r, hpsit y r,
      by simp [q, psi]; ring, by simp [p], by simp [p, q, psi]; ring, by simp [p]⟩
  · intro y r; rw [isAuxFieldAt_def]
    exact ⟨2 * ceExp y r, 2 * ceExp y r, hfx y r, hft y r,
      by simp [phi, psi], by simp [p, q, psi]; ring⟩
  · intro y r
    simp only [sigmaP_def, sigmaQ_def, sigmaPhi_def, sigmaPsi_def, sigmaF_def,
      symP_def, symQ_def, symPhi_def, symPsi_def, symF_def, symX_def, symT_def, dx_def, dt_def,
      (hpx y r).deriv, (hpt y r).deriv, (hqx y r).deriv, (hqt y r).deriv, (hphix y r).deriv,
      (hphit y r).deriv, (hpsix y r).deriv, (hpsit y r).deriv, (hfx y r).deriv, (hft y r).deriv]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Counterexample showing that the literal printed formula `eq:q` (`NLSE.tex:150`), which omits
the factor `φ` in its middle term `2 b^{3/2} (2 λ T + b X) / (T ψ)`, fails on an explicit smooth
global symmetry-invariant solution of the extended AKNS system with `b = sb = 1`, `T = -1 ≠ 0`,
`φ(0,0) = 2 ≠ 0`, `ψ(0,0) = 1 ≠ 0`, and `δ = 0`. -/
theorem eq_q_literal_counterexample :
    ∃ (b sb smb a c x₀ t₀ f₀ lam m n phi₀ : ℂ) (p q phi psi f : ℝ → ℝ → ℂ) (x t : ℝ),
      b ^ 2 = 1 ∧ sb ^ 2 = b ∧ smb = I * sb ∧
      symT c t₀ (t : ℂ) ≠ 0 ∧ phi x t ≠ 0 ∧ psi x t ≠ 0 ∧ symDelta b a c lam = 0 ∧
      (∀ y r : ℝ, IsAKNSSolutionAt b p q y r) ∧
      (∀ y r : ℝ, IsAKNSLaxPairAt b sb lam p q phi psi y r) ∧
      (∀ y r : ℝ, IsAuxFieldAt b sb lam p q phi psi f y r) ∧
      (∀ y r : ℝ,
        sigmaP b a c x₀ t₀ m phi₀ (y : ℂ) (r : ℂ) (p y r) (dx p y r) (dt p y r) (psi y r) = 0 ∧
        sigmaQ b a c x₀ t₀ m phi₀ (y : ℂ) (r : ℂ) (q y r) (dx q y r) (dt q y r) (phi y r) = 0 ∧
        sigmaPhi b sb a c x₀ t₀ m n phi₀ (y : ℂ) (r : ℂ)
          (phi y r) (dx phi y r) (dt phi y r) (f y r) = 0 ∧
        sigmaPsi b sb a c x₀ t₀ m n phi₀ (y : ℂ) (r : ℂ)
          (psi y r) (dx psi y r) (dt psi y r) (f y r) = 0 ∧
        sigmaF sb a c x₀ t₀ m n f₀ (y : ℂ) (r : ℂ) (f y r) (dx f y r) (dt f y r) = 0) ∧
      q x t ≠ -(phi x t ^ 2 / psi x t ^ 2) * p x t +
        2 * (b * sb) * (2 * lam * symT c t₀ (t : ℂ) + b * symX a c x₀ (x : ℂ) (t : ℂ)) /
          (symT c t₀ (t : ℂ) * psi x t) -
        2 * sb * symF sb m n f₀ (f x t) / (symT c t₀ (t : ℂ) * psi x t ^ 2) := by
  rcases smooth_symInvariant_witness with ⟨hakns, hlax, haux, hsig⟩
  have hce0 : ceExp 0 0 = 1 := by simp [ceExp]
  refine ⟨1, 1, I, 0, 0, 1, -1, 0, 0, 0, 0, 0,
    fun _ _ ↦ 0, fun y r ↦ -4 * ceExp y r, fun y r ↦ 2 * ceExp y r, fun _ _ ↦ 1,
    fun y r ↦ I * ceExp y r, 0, 0,
    by norm_num, by norm_num, by ring, by simp [symT_def], by simp [hce0], by norm_num,
    by simp [symDelta_def], hakns, hlax, haux, hsig, ?_⟩
  simp [hce0, symT_def, symX_def, symF_def]
  norm_num

/-- Counterexample showing that the literal printed `φ_t` equation of `eq:tdyn` (`NLSE.tex:137`),
which prints `i φ / (4 T^2)` instead of `i φ / (2 T^2)`, fails on an explicit smooth global
symmetry-invariant solution of the extended AKNS system with `b = sb = 1`, `smb = I`,
`T = -1 ≠ 0`, `φ(0,0) = 2 ≠ 0`, `ψ(0,0) = 1 ≠ 0`, and `δ = 0`. -/
theorem eq_tdyn_phi_t_literal_counterexample :
    ∃ (b sb smb a c x₀ t₀ f₀ lam m n phi₀ : ℂ) (p q phi psi f : ℝ → ℝ → ℂ) (x t : ℝ),
      b ^ 2 = 1 ∧ sb ^ 2 = b ∧ smb = I * sb ∧
      symT c t₀ (t : ℂ) ≠ 0 ∧ phi x t ≠ 0 ∧ psi x t ≠ 0 ∧ symDelta b a c lam = 0 ∧
      (∀ y r : ℝ, IsAKNSSolutionAt b p q y r) ∧
      (∀ y r : ℝ, IsAKNSLaxPairAt b sb lam p q phi psi y r) ∧
      (∀ y r : ℝ, IsAuxFieldAt b sb lam p q phi psi f y r) ∧
      (∀ y r : ℝ,
        sigmaP b a c x₀ t₀ m phi₀ (y : ℂ) (r : ℂ) (p y r) (dx p y r) (dt p y r) (psi y r) = 0 ∧
        sigmaQ b a c x₀ t₀ m phi₀ (y : ℂ) (r : ℂ) (q y r) (dx q y r) (dt q y r) (phi y r) = 0 ∧
        sigmaPhi b sb a c x₀ t₀ m n phi₀ (y : ℂ) (r : ℂ)
          (phi y r) (dx phi y r) (dt phi y r) (f y r) = 0 ∧
        sigmaPsi b sb a c x₀ t₀ m n phi₀ (y : ℂ) (r : ℂ)
          (psi y r) (dx psi y r) (dt psi y r) (f y r) = 0 ∧
        sigmaF sb a c x₀ t₀ m n f₀ (y : ℂ) (r : ℂ) (f y r) (dx f y r) (dt f y r) = 0) ∧
      dt phi x t ≠ smb * symX a c x₀ (x : ℂ) (t : ℂ) * p x t * phi x t ^ 2 /
          (symT c t₀ (t : ℂ) * psi x t) -
        (I * phi x t / (4 * symT c t₀ (t : ℂ) ^ 2)) *
          (4 * b * symX a c x₀ (x : ℂ) (t : ℂ) ^ 2 +
            symT c t₀ (t : ℂ) *
              (2 * sb * f x t * m + 2 * c * lam * (x : ℂ) - 2 * c * I + n * I - phi₀ * I +
                6 * lam * symX a c x₀ (x : ℂ) (t : ℂ))) +
        2 * I * b * symF sb m n f₀ (f x t) * symX a c x₀ (x : ℂ) (t : ℂ) /
          (symT c t₀ (t : ℂ) ^ 2 * psi x t) := by
  rcases smooth_symInvariant_witness with ⟨hakns, hlax, haux, hsig⟩
  have hce0 : ceExp 0 0 = 1 := by simp [ceExp]
  have hphit0 : dt (fun y r ↦ 2 * ceExp y r) 0 0 = -4 * I := by
    rw [dt_def]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * ceExp 0 s) (-4 * I * ceExp 0 0) 0 := by
      convert (hasDerivAt_ceExp_t 0 0).const_mul (2 : ℂ) using 1; ring
    rw [hd.deriv, hce0, mul_one]
  refine ⟨1, 1, I, 0, 0, 1, -1, 0, 0, 0, 0, 0,
    fun _ _ ↦ 0, fun y r ↦ -4 * ceExp y r, fun y r ↦ 2 * ceExp y r, fun _ _ ↦ 1,
    fun y r ↦ I * ceExp y r, 0, 0,
    by norm_num, by norm_num, by ring, by simp [symT_def], by simp [hce0], by norm_num,
    by simp [symDelta_def], hakns, hlax, haux, hsig, ?_⟩
  rw [hphit0]
  simp only [hce0, symT_def, symX_def, symF_def, Complex.ofReal_zero]
  intro heq
  have h0 : (-2 : ℂ) * I = 0 := by linear_combination heq
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h0

end Papers.arxiv_2602_04498

end
