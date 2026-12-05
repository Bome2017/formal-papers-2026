module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.InitialEnergy

import Mathlib.Topology.Algebra.Order.Field

/-!
# Threshold Interpolation, Continuity Bootstrap Principle, and Velocity Bound `\eqref{2.20}`

Threshold scaling inequalities relating the diffusivity powers in Proposition 2.2 (`\eqref{2.16}`–
`\eqref{2.17}`) and Proposition 2.4 (`\eqref{2.24}`–`\eqref{2.25}`) to `omegaThreshold` and
`thetaThreshold`, the general continuity bootstrap lemma on `[0, ∞)`, and the zero-mode velocity
bound `\eqref{2.20}` for Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D
Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean
axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 1 (`\eqref{1.4}`–`\eqref{1.13}`) and Section 2
(`\eqref{2.20}`–`\eqref{2.22}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Threshold Scaling Bounds for `0 < ν, μ ≤ 1` -/

theorem kappaMin_pos {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) : 0 < kappaMin ν μ := by
  rw [kappaMin_apply]; exact lt_min hν hμ

theorem kappaMin_le_one {ν μ : ℝ} (hν1 : ν ≤ 1) : kappaMin ν μ ≤ 1 := by
  rw [kappaMin_apply]; exact (min_le_left ν μ).trans hν1

theorem kappaMin_le_four {ν μ : ℝ} (hν1 : ν ≤ 1) : kappaMin ν μ ≤ 4 :=
  (kappaMin_le_one hν1).trans (by norm_num)

theorem omegaThreshold_le_one {ν μ : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    omegaThreshold ν μ ≤ 1 := by
  rw [omegaThreshold_def]
  exact (min_le_left _ _).trans (Real.rpow_le_one hν.le hν1 (by positivity))

theorem thetaThreshold_le_one {ν μ : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    thetaThreshold ν μ ≤ 1 := by
  rw [thetaThreshold_def]
  exact (min_le_left _ _).trans (Real.rpow_le_one hν.le hν1 (by positivity))

private theorem min_le_rpow_interp {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min a b ≤ a ^ (1 - p) * b ^ p := by
  have hm_pos : 0 < min a b := lt_min ha hb
  have h1 : (min a b) ^ (1 - p) ≤ a ^ (1 - p) :=
    Real.rpow_le_rpow hm_pos.le (min_le_left a b) (sub_nonneg.mpr hp1)
  have h2 : (min a b) ^ p ≤ b ^ p :=
    Real.rpow_le_rpow hm_pos.le (min_le_right a b) hp0
  calc min a b = (min a b) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ = (min a b) ^ ((1 - p) + p) := by congr 1; ring
    _ = (min a b) ^ (1 - p) * (min a b) ^ p := Real.rpow_add hm_pos (1 - p) p
    _ ≤ a ^ (1 - p) * b ^ p :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg ha.le _)

private theorem omegaThreshold_le_interp {ν μ p : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    omegaThreshold ν μ ≤ ν ^ ((3 / 4 : ℝ) * (1 - p)) * μ ^ ((3 / 4 : ℝ) * p) := by
  have h1 : omegaThreshold ν μ ≤ min (ν ^ (3 / 4 : ℝ)) (μ ^ (3 / 4 : ℝ)) := by
    rw [omegaThreshold_def]
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have h2 := min_le_rpow_interp (Real.rpow_pos_of_pos hν (3 / 4 : ℝ))
    (Real.rpow_pos_of_pos hμ (3 / 4 : ℝ)) hp0 hp1
  rw [← Real.rpow_mul hν.le, ← Real.rpow_mul hμ.le] at h2
  exact h1.trans h2

private theorem thetaThreshold_pos_of_pos {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    0 < thetaThreshold ν μ := by
  rw [thetaThreshold_def]
  exact lt_min (Real.rpow_pos_of_pos hν _) (Real.rpow_pos_of_pos hμ _)

private theorem omegaThreshold_pos_of_pos {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    0 < omegaThreshold ν μ := by
  rw [omegaThreshold_def]
  exact lt_min (Real.rpow_pos_of_pos hν _)
    (lt_min (Real.rpow_pos_of_pos hμ _) (mul_pos (Real.rpow_pos_of_pos hν _) hμ))

private theorem thetaThreshold_sq_le_interp {ν μ p : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    thetaThreshold ν μ ^ 2 ≤ ν ^ ((9 / 2 : ℝ) * (1 - p)) * μ ^ ((9 / 2 : ℝ) * p) := by
  have ht_pos : 0 < thetaThreshold ν μ := thetaThreshold_pos_of_pos hν hμ
  have h1 : thetaThreshold ν μ ^ 2 ≤ min (ν ^ (9 / 2 : ℝ)) (μ ^ (9 / 2 : ℝ)) := by
    refine le_min ?_ ?_
    · have ha : thetaThreshold ν μ ≤ ν ^ (9 / 4 : ℝ) := by
        rw [thetaThreshold_def]; exact min_le_left _ _
      calc thetaThreshold ν μ ^ 2
          ≤ (ν ^ (9 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ ht_pos.le ha 2
        _ = ν ^ (9 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hν.le]; norm_num
    · have hb : thetaThreshold ν μ ≤ μ ^ (9 / 4 : ℝ) := by
        rw [thetaThreshold_def]; exact min_le_right _ _
      calc thetaThreshold ν μ ^ 2
          ≤ (μ ^ (9 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ ht_pos.le hb 2
        _ = μ ^ (9 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hμ.le]; norm_num
  have h2 := min_le_rpow_interp (Real.rpow_pos_of_pos hν (9 / 2 : ℝ))
    (Real.rpow_pos_of_pos hμ (9 / 2 : ℝ)) hp0 hp1
  rw [← Real.rpow_mul hν.le, ← Real.rpow_mul hμ.le] at h2
  exact h1.trans h2

private theorem rpow_pair_prod_le_one {ν μ a b c d : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hc : 0 ≤ a + c) (hd : 0 ≤ b + d) :
    (ν ^ a * μ ^ b) * (ν ^ c * μ ^ d) ≤ 1 := by
  have hpow : (ν ^ a * μ ^ b) * (ν ^ c * μ ^ d) = ν ^ (a + c) * μ ^ (b + d) := by
    calc (ν ^ a * μ ^ b) * (ν ^ c * μ ^ d)
        = (ν ^ a * ν ^ c) * (μ ^ b * μ ^ d) := by ring
      _ = ν ^ (a + c) * μ ^ (b + d) := by rw [← Real.rpow_add hν, ← Real.rpow_add hμ]
  rw [hpow]
  have h1 : ν ^ (a + c) ≤ 1 := Real.rpow_le_one hν.le hν1 hc
  have h2 : μ ^ (b + d) ≤ 1 := Real.rpow_le_one hμ.le hμ1 hd
  calc ν ^ (a + c) * μ ^ (b + d)
      ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg hμ.le _) zero_le_one
    _ = 1 := one_mul 1

private theorem omegaThreshold_le_branch1 {ν μ : ℝ} :
    omegaThreshold ν μ ≤ ν ^ (3 / 4 : ℝ) := by
  rw [omegaThreshold_def]; exact min_le_left _ _

private theorem omegaThreshold_le_branch2 {ν μ : ℝ} :
    omegaThreshold ν μ ≤ μ ^ (3 / 4 : ℝ) := by
  rw [omegaThreshold_def]; exact (min_le_right _ _).trans (min_le_left _ _)

private theorem omegaThreshold_le_branch3 {ν μ : ℝ} :
    omegaThreshold ν μ ≤ ν ^ (-(1 / 4 : ℝ)) * μ := by
  rw [omegaThreshold_def]; exact (min_le_right _ _).trans (min_le_right _ _)

theorem inv_three_quarters_mul_omegaThreshold_le_one {ν μ : ℝ} (hν : 0 < ν) :
    ν ^ (-(3 / 4 : ℝ)) * omegaThreshold ν μ ≤ 1 := by
  calc ν ^ (-(3 / 4 : ℝ)) * omegaThreshold ν μ
      ≤ ν ^ (-(3 / 4 : ℝ)) * ν ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left omegaThreshold_le_branch1 (by positivity)
    _ = 1 := by rw [← Real.rpow_add hν, neg_add_cancel, Real.rpow_zero]

theorem inv_half_mul_omegaThreshold_le_one {ν μ : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ν ^ (-(1 / 2 : ℝ)) * omegaThreshold ν μ ≤ 1 := by
  calc ν ^ (-(1 / 2 : ℝ)) * omegaThreshold ν μ
      ≤ ν ^ (-(1 / 2 : ℝ)) * ν ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left omegaThreshold_le_branch1 (by positivity)
    _ = ν ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hν]; congr 1; norm_num
    _ ≤ 1 := Real.rpow_le_one hν.le hν1 (by positivity)

theorem mu_inv_half_mul_omegaThreshold_le_one {ν μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    μ ^ (-(1 / 2 : ℝ)) * omegaThreshold ν μ ≤ 1 := by
  calc μ ^ (-(1 / 2 : ℝ)) * omegaThreshold ν μ
      ≤ μ ^ (-(1 / 2 : ℝ)) * μ ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left omegaThreshold_le_branch2 (by positivity)
    _ = μ ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hμ]; congr 1; norm_num
    _ ≤ 1 := Real.rpow_le_one hμ.le hμ1 (by positivity)

theorem mu_inv_two_thirds_mul_omegaThreshold_le_one {ν μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    μ ^ (-(2 / 3 : ℝ)) * omegaThreshold ν μ ≤ 1 := by
  calc μ ^ (-(2 / 3 : ℝ)) * omegaThreshold ν μ
      ≤ μ ^ (-(2 / 3 : ℝ)) * μ ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left omegaThreshold_le_branch2 (by positivity)
    _ = μ ^ (1 / 12 : ℝ) := by rw [← Real.rpow_add hμ]; congr 1; norm_num
    _ ≤ 1 := Real.rpow_le_one hμ.le hμ1 (by positivity)

theorem nu_quarter_mu_inv_three_quarters_mul_omegaThreshold_le_one {ν μ : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) :
    ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * omegaThreshold ν μ ≤ 1 := by
  calc ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * omegaThreshold ν μ
      ≤ ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * μ ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left omegaThreshold_le_branch2 (by positivity)
    _ = ν ^ (1 / 4 : ℝ) * (μ ^ (-(3 / 4 : ℝ)) * μ ^ (3 / 4 : ℝ)) := by ring
    _ = ν ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hμ, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ 1 := Real.rpow_le_one hν.le hν1 (by positivity)

theorem nu_quarter_mu_inv_mul_omegaThreshold_le_one {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    ν ^ (1 / 4 : ℝ) * μ⁻¹ * omegaThreshold ν μ ≤ 1 := by
  calc ν ^ (1 / 4 : ℝ) * μ⁻¹ * omegaThreshold ν μ
      ≤ ν ^ (1 / 4 : ℝ) * μ⁻¹ * (ν ^ (-(1 / 4 : ℝ)) * μ) :=
        mul_le_mul_of_nonneg_left omegaThreshold_le_branch3 (by positivity)
    _ = (ν ^ (1 / 4 : ℝ) * ν ^ (-(1 / 4 : ℝ))) * (μ⁻¹ * μ) := by ring
    _ = 1 := by
        rw [← Real.rpow_add hν, add_neg_cancel, Real.rpow_zero, inv_mul_cancel₀ hμ.ne', mul_one]

theorem nu_inv_quarter_mu_inv_quarter_mul_omegaThreshold_le_one {ν μ : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) * omegaThreshold ν μ ≤ 1 := by
  have hi := omegaThreshold_le_interp hν hμ (p := 1 / 2) (by norm_num) (by norm_num)
  calc ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) * omegaThreshold ν μ
      ≤ ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) *
          (ν ^ ((3 / 4 : ℝ) * (1 - 1 / 2)) * μ ^ ((3 / 4 : ℝ) * (1 / 2))) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ 1 := rpow_pair_prod_le_one hν hν1 hμ hμ1 (by norm_num) (by norm_num)

theorem nu_inv_quarter_mu_inv_half_mul_omegaThreshold_le_one {ν μ : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) * omegaThreshold ν μ ≤ 1 := by
  have hi := omegaThreshold_le_interp hν hμ (p := 2 / 3) (by norm_num) (by norm_num)
  calc ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) * omegaThreshold ν μ
      ≤ ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) *
          (ν ^ ((3 / 4 : ℝ) * (1 - 2 / 3)) * μ ^ ((3 / 4 : ℝ) * (2 / 3))) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ 1 := rpow_pair_prod_le_one hν hν1 hμ hμ1 (by norm_num) (by norm_num)

theorem nu_inv_eighth_mu_inv_third_mul_omegaThreshold_le_one {ν μ : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * omegaThreshold ν μ ≤ 1 := by
  have hi := omegaThreshold_le_interp hν hμ (p := 1 / 2) (by norm_num) (by norm_num)
  calc ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * omegaThreshold ν μ
      ≤ ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) *
          (ν ^ ((3 / 4 : ℝ) * (1 - 1 / 2)) * μ ^ ((3 / 4 : ℝ) * (1 / 2))) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ 1 := rpow_pair_prod_le_one hν hν1 hμ hμ1 (by norm_num) (by norm_num)

theorem mu_inv_half_mul_thetaThreshold_le_one {ν μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ≤ 1 := by
  have hle : thetaThreshold ν μ ≤ μ ^ (9 / 4 : ℝ) := by
    rw [thetaThreshold_def]; exact min_le_right _ _
  calc μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ
      ≤ μ ^ (-(1 / 2 : ℝ)) * μ ^ (9 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = μ ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hμ]; congr 1; norm_num
    _ ≤ 1 := Real.rpow_le_one hμ.le hμ1 (by positivity)

private theorem thetaThreshold_sq_le_mu_rpow {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    thetaThreshold ν μ ^ 2 ≤ μ ^ (9 / 2 : ℝ) := by
  have ht_pos : 0 < thetaThreshold ν μ := thetaThreshold_pos_of_pos hν hμ
  have h1 : thetaThreshold ν μ ≤ μ ^ (9 / 4 : ℝ) := by
    rw [thetaThreshold_def]; exact min_le_right _ _
  calc thetaThreshold ν μ ^ 2
      ≤ (μ ^ (9 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ ht_pos.le h1 2
    _ = μ ^ (9 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hμ.le]; norm_num

private theorem omegaThreshold_sq_eq {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    min (ν ^ (3 / 2 : ℝ)) (min (μ ^ (3 / 2 : ℝ)) (ν ^ (-(1 / 2 : ℝ)) * μ ^ 2)) ≤
      omegaThreshold ν μ ^ 2 := by
  rw [omegaThreshold_def]
  have hr : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → min a b ^ 2 = min (a ^ 2) (b ^ 2) := by
    intro a b ha hb
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, min_eq_left (pow_le_pow_left₀ ha hab 2)]
    · rw [min_eq_right hba, min_eq_right (pow_le_pow_left₀ hb hba 2)]
  have h1 : (ν ^ (3 / 4 : ℝ)) ^ 2 = ν ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hν.le]; norm_num
  have h2 : (μ ^ (3 / 4 : ℝ)) ^ 2 = μ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hμ.le]; norm_num
  have h3 : (ν ^ (-(1 / 4 : ℝ)) * μ) ^ 2 = ν ^ (-(1 / 2 : ℝ)) * μ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hν.le]
    congr 1; norm_num
  have ha : 0 ≤ ν ^ (3 / 4 : ℝ) := by positivity
  have hb : 0 ≤ min (μ ^ (3 / 4 : ℝ)) (ν ^ (-(1 / 4 : ℝ)) * μ) := by positivity
  have hc : 0 ≤ μ ^ (3 / 4 : ℝ) := by positivity
  have hd : 0 ≤ ν ^ (-(1 / 4 : ℝ)) * μ := by positivity
  rw [hr _ _ ha hb, hr _ _ hc hd, h1, h2, h3]

theorem thetaThreshold_cross_le_omegaThreshold_sq {ν μ : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) *
        thetaThreshold ν μ ^ 2 ≤
      2 * omegaThreshold ν μ ^ 2 := by
  have hi13 := thetaThreshold_sq_le_interp hν hμ (p := 1 / 3) (by norm_num) (by norm_num)
  have hi89 := thetaThreshold_sq_le_interp hν hμ (p := 8 / 9) (by norm_num) (by norm_num)
  have hi59 := thetaThreshold_sq_le_interp hν hμ (p := 5 / 9) (by norm_num) (by norm_num)
  have hmu92 := thetaThreshold_sq_le_mu_rpow hν hμ
  have hmu_id : μ ^ (3 / 2 : ℝ) * μ ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hμ, add_neg_cancel, Real.rpow_zero]
  have hnu_id : ν ^ (3 / 2 : ℝ) * ν ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hν, add_neg_cancel, Real.rpow_zero]
  have ht1 : ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2 ≤
      min (ν ^ (3 / 2 : ℝ)) (min (μ ^ (3 / 2 : ℝ)) (ν ^ (-(1 / 2 : ℝ)) * μ ^ 2)) := by
    refine le_min ?_ (le_min ?_ ?_)
    · have hp : ν ^ (-(3 / 2 : ℝ)) *
          (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2) ≤ 1 := by
        calc ν ^ (-(3 / 2 : ℝ)) *
              (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2)
            ≤ ν ^ (-(2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) *
                (ν ^ ((9 / 2 : ℝ) * (1 - 1 / 3)) * μ ^ ((9 / 2 : ℝ) * (1 / 3))) := by
              have hle : ν ^ (-(3 / 2 : ℝ)) * (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ))) =
                  ν ^ (-(2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) := by
                rw [← mul_assoc, ← Real.rpow_add hν]; congr 2; norm_num
              rw [← mul_assoc, hle]
              exact mul_le_mul_of_nonneg_left hi13 (by positivity)
          _ ≤ 1 := rpow_pair_prod_le_one hν hν1 hμ hμ1 (by norm_num) (by norm_num)
      calc ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2
          = (ν ^ (3 / 2 : ℝ) * ν ^ (-(3 / 2 : ℝ))) *
              (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2) := by
            rw [hnu_id, one_mul]
        _ = ν ^ (3 / 2 : ℝ) * (ν ^ (-(3 / 2 : ℝ)) *
              (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2)) := by ring
        _ ≤ ν ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = ν ^ (3 / 2 : ℝ) := mul_one _
    · have hp : μ ^ (-(3 / 2 : ℝ)) *
          (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2) ≤ 1 := by
        calc μ ^ (-(3 / 2 : ℝ)) *
              (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2)
            ≤ ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(7 / 3 : ℝ)) *
                (ν ^ ((9 / 2 : ℝ) * (1 - 8 / 9)) * μ ^ ((9 / 2 : ℝ) * (8 / 9))) := by
              have hle : μ ^ (-(3 / 2 : ℝ)) * (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ))) =
                  ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(7 / 3 : ℝ)) := by
                calc μ ^ (-(3 / 2 : ℝ)) * (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)))
                    = ν ^ (-(1 / 2 : ℝ)) * (μ ^ (-(3 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ))) := by ring
                  _ = ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(7 / 3 : ℝ)) := by
                      rw [← Real.rpow_add hμ]; congr 2; norm_num
              rw [← mul_assoc, hle]
              exact mul_le_mul_of_nonneg_left hi89 (by positivity)
          _ ≤ 1 := rpow_pair_prod_le_one hν hν1 hμ hμ1 (by norm_num) (by norm_num)
      calc ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2
          = (μ ^ (3 / 2 : ℝ) * μ ^ (-(3 / 2 : ℝ))) *
              (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2) := by
            rw [hmu_id, one_mul]
        _ = μ ^ (3 / 2 : ℝ) * (μ ^ (-(3 / 2 : ℝ)) *
              (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2)) := by ring
        _ ≤ μ ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = μ ^ (3 / 2 : ℝ) := mul_one _
    · calc ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2
          ≤ ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * μ ^ (9 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hmu92 (by positivity)
        _ = ν ^ (-(1 / 2 : ℝ)) * μ ^ (11 / 3 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hμ]; congr 2; norm_num
        _ ≤ ν ^ (-(1 / 2 : ℝ)) * μ ^ 2 := by
            gcongr
            rw [← Real.rpow_natCast, Nat.cast_ofNat]
            exact Real.rpow_le_rpow_of_exponent_ge hμ hμ1 (by norm_num)
  have ht2 : ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2 ≤
      min (ν ^ (3 / 2 : ℝ)) (min (μ ^ (3 / 2 : ℝ)) (ν ^ (-(1 / 2 : ℝ)) * μ ^ 2)) := by
    refine le_min ?_ (le_min ?_ ?_)
    · have hp : ν ^ (-(3 / 2 : ℝ)) * (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2) ≤ 1 := by
        calc ν ^ (-(3 / 2 : ℝ)) * (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2)
            ≤ ν ^ (-(5 / 2 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) *
                (ν ^ ((9 / 2 : ℝ) * (1 - 1 / 3)) * μ ^ ((9 / 2 : ℝ) * (1 / 3))) := by
              have hle : ν ^ (-(3 / 2 : ℝ)) * (ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) =
                  ν ^ (-(5 / 2 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) := by
                rw [← mul_assoc, ← Real.rpow_neg_one ν, ← Real.rpow_add hν]; congr 2; norm_num
              rw [← mul_assoc, hle]
              exact mul_le_mul_of_nonneg_left hi13 (by positivity)
          _ ≤ 1 := rpow_pair_prod_le_one hν hν1 hμ hμ1 (by norm_num) (by norm_num)
      calc ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2
          = (ν ^ (3 / 2 : ℝ) * ν ^ (-(3 / 2 : ℝ))) *
              (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2) := by
            rw [hnu_id, one_mul]
        _ = ν ^ (3 / 2 : ℝ) * (ν ^ (-(3 / 2 : ℝ)) *
              (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2)) := by ring
        _ ≤ ν ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = ν ^ (3 / 2 : ℝ) := mul_one _
    · have hp : μ ^ (-(3 / 2 : ℝ)) * (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2) ≤ 1 := by
        calc μ ^ (-(3 / 2 : ℝ)) * (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2)
            ≤ ν ^ (-(1 : ℝ)) * μ ^ (-(2 : ℝ)) *
                (ν ^ ((9 / 2 : ℝ) * (1 - 5 / 9)) * μ ^ ((9 / 2 : ℝ) * (5 / 9))) := by
              have hle : μ ^ (-(3 / 2 : ℝ)) * (ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) =
                  ν ^ (-(1 : ℝ)) * μ ^ (-(2 : ℝ)) := by
                calc μ ^ (-(3 / 2 : ℝ)) * (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)))
                    = ν⁻¹ * (μ ^ (-(3 / 2 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) := by ring
                  _ = ν ^ (-(1 : ℝ)) * μ ^ (-(2 : ℝ)) := by
                      rw [Real.rpow_neg_one, ← Real.rpow_add hμ]; congr 2; norm_num
              rw [← mul_assoc, hle]
              exact mul_le_mul_of_nonneg_left hi59 (by positivity)
          _ ≤ 1 := rpow_pair_prod_le_one hν hν1 hμ hμ1 (by norm_num) (by norm_num)
      calc ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2
          = (μ ^ (3 / 2 : ℝ) * μ ^ (-(3 / 2 : ℝ))) *
              (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2) := by
            rw [hmu_id, one_mul]
        _ = μ ^ (3 / 2 : ℝ) * (μ ^ (-(3 / 2 : ℝ)) *
              (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2)) := by ring
        _ ≤ μ ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = μ ^ (3 / 2 : ℝ) := mul_one _
    · have hp : ν ^ (1 / 2 : ℝ) * μ ^ (-2 : ℝ) *
          (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2) ≤ 1 := by
        calc ν ^ (1 / 2 : ℝ) * μ ^ (-2 : ℝ) *
              (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2)
            ≤ ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 2 : ℝ)) *
                (ν ^ ((9 / 2 : ℝ) * (1 - 5 / 9)) * μ ^ ((9 / 2 : ℝ) * (5 / 9))) := by
              have hle : ν ^ (1 / 2 : ℝ) * μ ^ (-2 : ℝ) * (ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) =
                  ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 2 : ℝ)) := by
                calc ν ^ (1 / 2 : ℝ) * μ ^ (-2 : ℝ) * (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)))
                    = (ν ^ (1 / 2 : ℝ) * ν⁻¹) * (μ ^ (-2 : ℝ) * μ ^ (-(1 / 2 : ℝ))) := by ring
                  _ = ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 2 : ℝ)) := by
                      rw [← Real.rpow_neg_one ν, ← Real.rpow_add hν, ← Real.rpow_add hμ]
                      congr 2 <;> norm_num
              rw [← mul_assoc, hle]
              exact mul_le_mul_of_nonneg_left hi59 (by positivity)
          _ ≤ 1 := rpow_pair_prod_le_one hν hν1 hμ hμ1 (by norm_num) (by norm_num)
      have hnu_half : ν ^ (-(1 / 2 : ℝ)) * ν ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hν, neg_add_cancel, Real.rpow_zero]
      have hmu_sq : μ ^ 2 * μ ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_natCast μ 2, Nat.cast_ofNat, ← Real.rpow_add hμ, add_neg_cancel,
          Real.rpow_zero]
      calc ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2
          = ((ν ^ (-(1 / 2 : ℝ)) * ν ^ (1 / 2 : ℝ)) * (μ ^ 2 * μ ^ (-2 : ℝ))) *
              (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2) := by
            rw [hnu_half, hmu_sq, one_mul, one_mul]
        _ = (ν ^ (-(1 / 2 : ℝ)) * μ ^ 2) * (ν ^ (1 / 2 : ℝ) * μ ^ (-2 : ℝ) *
              (ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2)) := by ring
        _ ≤ (ν ^ (-(1 / 2 : ℝ)) * μ ^ 2) * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = ν ^ (-(1 / 2 : ℝ)) * μ ^ 2 := mul_one _
  have hω := omegaThreshold_sq_eq hν hμ
  calc (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) *
          thetaThreshold ν μ ^ 2
      = ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * thetaThreshold ν μ ^ 2 +
          ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * thetaThreshold ν μ ^ 2 := by ring
    _ ≤ omegaThreshold ν μ ^ 2 + omegaThreshold ν μ ^ 2 := add_le_add (ht1.trans hω) (ht2.trans hω)
    _ = 2 * omegaThreshold ν μ ^ 2 := by ring

/-! ### 2. Continuity Bootstrap Principle on `[0, ∞)` -/

theorem continuity_bootstrap_Ici {f : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : f 0 ≤ K / 2)
    (hstep : ∀ t ≥ 0, (∀ τ ∈ Icc 0 t, f τ ≤ K) → f t ≤ K / 2) :
    ∀ t ≥ 0, f t ≤ K := by
  intro t ht
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := Icc 0 t ∩ f ⁻¹' Ici K
  have hS_ne : S.Nonempty := ⟨t, ⟨⟨ht, le_rfl⟩, hlt.le⟩⟩
  have hS_closed : IsClosed S :=
    (hf_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  let s : ℝ := sInf S
  have hs_mem : s ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs0 : 0 ≤ s := hs_mem.1.1
  have hs_le_t : s ≤ t := hs_mem.1.2
  have hK_le : K ≤ f s := hs_mem.2
  have hs_ne0 : s ≠ 0 := by
    intro h0
    rw [h0] at hK_le
    linarith
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 hs_ne0.symm
  have hbelow : ∀ τ ∈ Ico 0 s, f τ ≤ K := by
    intro τ hτ
    by_contra hgt
    push Not at hgt
    have hmem : τ ∈ S := ⟨⟨hτ.1, hτ.2.le.trans hs_le_t⟩, hgt.le⟩
    exact (csInf_le hS_bdd hmem).not_gt hτ.2
  have hfs_le : f s ≤ K := by
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (f s - K) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hf_cont s hs0) ε hε
    let η : ℝ := min (δ / 2) (s / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    let τ : ℝ := s - η
    have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith [min_le_right (δ / 2) (s / 2)]
    have hτ_lt : τ < s := by dsimp [τ]; linarith
    have hdist : dist τ s < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      dsimp [τ]; linarith [min_le_left (δ / 2) (s / 2)]
    have hfτ := hball hτ0 hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hfτ
    have hK_lt : K < f τ := by dsimp [ε] at hfτ; linarith
    exact hK_lt.not_ge (hbelow τ ⟨hτ0, hτ_lt⟩)
  have hIcc : ∀ τ ∈ Icc 0 s, f τ ≤ K := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt_s
    · exact hfs_le
    · exact hbelow τ ⟨hτ.1, hlt_s⟩
  have hhalf := hstep s hs0 hIcc
  linarith

theorem continuity_bootstrap_two_Ici {E₁ E₂ : ℝ → ℝ} {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hE₁_cont : ContinuousOn E₁ (Ici 0)) (hE₂_cont : ContinuousOn E₂ (Ici 0))
    (h0₁ : E₁ 0 ≤ K₁ / 2) (h0₂ : E₂ 0 ≤ K₂ / 2)
    (hstep : ∀ t ≥ 0, (∀ τ ∈ Icc 0 t, E₁ τ ≤ K₁) → (∀ τ ∈ Icc 0 t, E₂ τ ≤ K₂) →
      E₁ t ≤ K₁ / 2 ∧ E₂ t ≤ K₂ / 2) :
    ∀ t ≥ 0, E₁ t ≤ K₁ ∧ E₂ t ≤ K₂ := by
  let f : ℝ → ℝ := fun t ↦ max (E₁ t / K₁) (E₂ t / K₂)
  have hf_cont : ContinuousOn f (Ici 0) :=
    (hE₁_cont.div_const K₁).sup (hE₂_cont.div_const K₂)
  have hf0 : f 0 ≤ (1 : ℝ) / 2 :=
    max_le ((div_le_iff₀ hK₁).mpr (by linarith)) ((div_le_iff₀ hK₂).mpr (by linarith))
  have hf_step : ∀ t ≥ 0, (∀ τ ∈ Icc 0 t, f τ ≤ 1) → f t ≤ (1 : ℝ) / 2 := by
    intro t ht hτ
    have h1 : ∀ τ ∈ Icc 0 t, E₁ τ ≤ K₁ := fun τ hm ↦
      (div_le_one hK₁).mp ((le_max_left _ _).trans (hτ τ hm))
    have h2 : ∀ τ ∈ Icc 0 t, E₂ τ ≤ K₂ := fun τ hm ↦
      (div_le_one hK₂).mp ((le_max_right _ _).trans (hτ τ hm))
    obtain ⟨hb1, hb2⟩ := hstep t ht h1 h2
    exact max_le ((div_le_iff₀ hK₁).mpr (by linarith)) ((div_le_iff₀ hK₂).mpr (by linarith))
  have hres := continuity_bootstrap_Ici (K := 1) zero_lt_one hf_cont hf0 hf_step
  intro t ht
  exact ⟨(div_le_one hK₁).mp ((le_max_left _ _).trans (hres t ht)),
    (div_le_one hK₂).mp ((le_max_right _ _).trans (hres t ht))⟩

/-! ### 3. Zero-Mode Velocity Estimates (`\eqref{2.20}`) -/

theorem yNorm_u01_sq_add_dissip_le {D : VerticalDomain} {ν μ m δ₀ Mω t : ℝ}
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t)
    (hMω : 0 ≤ Mω)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hEω0 : ∀ τ ∈ Icc 0 t, zeroOmegaEnergy D ν (zeroModeReal (ω τ)) ≤ Mω)
    (hDω1 : ∫ τ in Icc 0 t,
      nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)) ≤ 4 * Mω) :
    yNormSq D (zeroModeReal fun x y ↦ (u t x y).1) +
        ν * ∫ τ in Icc 0 t, yNormSq D (dyFun (zeroModeReal fun x y ↦ (u τ x y).1)) ≤
      yNormSq D (zeroModeReal fun x y ↦ (u 0 x y).1) + 16 * Mω ^ (3 / 2 : ℝ) := by
  let u₀₁ : ℝ → ℝ → ℝ := fun s ↦ zeroModeReal fun x y ↦ (u s x y).1
  let B : ℝ → ℝ := fun τ ↦ 4 * Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω τ))) *
    nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))
  have hE0_cont : ContinuousOn (fun τ ↦ zeroOmegaEnergy D ν (zeroModeReal (ω τ))) (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_1_omega hsol hν hμ hm hδ₀ hτ
      ⟨S, hd⟩
  have hB_cont : ContinuousOn B (Ici 0) :=
    ((hE0_cont.sqrt).const_mul 4).mul (continuousOn_nonzeroOmegaDissipation hsol)
  have hD_ω_cont : ContinuousOn (fun τ ↦ yNormSq D (zeroModeReal (ω τ))) (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      ⟨_, hsol.time_ω0.hasDerivWithinAt_yNormSq hτ⟩
  have hD_cont : ContinuousOn (fun τ ↦ yNormSq D (dyFun (u₀₁ τ))) (Ici 0) := by
    refine hD_ω_cont.congr fun τ hτ ↦ ?_
    dsimp only
    rw [yNormSq_def, yNormSq_def, VerticalDomain.measure_def]
    refine setIntegral_congr_fun D.measurableSet_domainSet fun y hy ↦ ?_
    rw [hsol.dy_u01_eq_neg_ω0 hτ hy, norm_neg]
  have hint := integral_le_of_hasDerivWithinAt_Ici
    (E := fun s ↦ yNormSq D (u₀₁ s)) (D := fun τ ↦ yNormSq D (dyFun (u₀₁ τ))) (B := B)
    (c := ν) ht (fun τ hτ ↦ prop2_1_u01 hsol hν hμ (by linarith) hδ₀ hτ) hD_cont hB_cont
  have hDω1_cont : ContinuousOn (fun τ ↦
      nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))) (Ici 0) :=
    continuousOn_nonzeroOmegaDissipation hsol
  have hB_int : IntegrableOn B (Icc 0 t) volume :=
    (hB_cont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hD_int : IntegrableOn (fun τ ↦
      4 * Real.sqrt Mω * nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)))
      (Icc 0 t) volume :=
    ((hDω1_cont.mono Icc_subset_Ici_self).integrableOn_Icc).const_mul (4 * Real.sqrt Mω)
  have hB_mono : ∫ τ in Icc 0 t, B τ ≤
      4 * Real.sqrt Mω * ∫ τ in Icc 0 t,
        nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)) := by
    have h1 := setIntegral_mono_on hB_int hD_int measurableSet_Icc fun τ hτ ↦ by
      dsimp only [B]
      have hsq : Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω τ))) ≤ Real.sqrt Mω :=
        Real.sqrt_le_sqrt (hEω0 τ hτ)
      have hD_nn : 0 ≤ nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)) :=
        nonzeroOmegaDissipation_nonneg (μ := μ) hν.le _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_four) hD_nn
    rwa [integral_const_mul] at h1
  have hrpow : Real.sqrt Mω * Mω = Mω ^ (3 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hMω with rfl | hM_pos
    · simp
    · rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one Mω]
      rw [← Real.rpow_add hM_pos]; congr 1; norm_num
  have hB_le : ∫ τ in Icc 0 t, B τ ≤ 16 * Mω ^ (3 / 2 : ℝ) := by
    calc ∫ τ in Icc 0 t, B τ
        ≤ 4 * Real.sqrt Mω * ∫ τ in Icc 0 t,
            nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)) := hB_mono
      _ ≤ 4 * Real.sqrt Mω * (4 * Mω) :=
          mul_le_mul_of_nonneg_left hDω1 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      _ = 16 * (Real.sqrt Mω * Mω) := by ring
      _ = 16 * Mω ^ (3 / 2 : ℝ) := by rw [hrpow]
  exact hint.trans (add_le_add le_rfl hB_le)

theorem yNorm_u01_sq_le {D : VerticalDomain} {ν μ m δ₀ Mω t : ℝ}
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t)
    (hMω : 0 ≤ Mω)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hEω0 : ∀ τ ∈ Icc 0 t, zeroOmegaEnergy D ν (zeroModeReal (ω τ)) ≤ Mω)
    (hDω1 : ∫ τ in Icc 0 t,
      nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)) ≤ 4 * Mω) :
    yNormSq D (zeroModeReal fun x y ↦ (u t x y).1) ≤
      yNormSq D (zeroModeReal fun x y ↦ (u 0 x y).1) + 16 * Mω ^ (3 / 2 : ℝ) := by
  have h1 := yNorm_u01_sq_add_dissip_le hν hμ hm hδ₀ ht hMω hsol hEω0 hDω1
  have h2 : 0 ≤ ν * ∫ τ in Icc 0 t,
      yNormSq D (dyFun (zeroModeReal fun x y ↦ (u τ x y).1)) :=
    mul_nonneg hν.le (integral_Icc_nonneg_of_nonneg fun τ _ ↦ yNormSq_nonneg D _)
  linarith

theorem ySupNorm_u01_le {D : VerticalDomain} {ν μ m N₀ Mω t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (hN₀ : 0 ≤ N₀) (hMω : 0 ≤ Mω)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hu_sq : yNormSq D (zeroModeReal fun x y ↦ (u t x y).1) ≤ N₀ ^ 2 + 16 * Mω ^ (3 / 2 : ℝ))
    (hEω0 : zeroOmegaEnergy D ν (zeroModeReal (ω t)) ≤ Mω) :
    ySupNorm D (zeroModeReal fun x y ↦ (u t x y).1) ≤
      2 * Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ) + 4 * Mω ^ (5 / 8 : ℝ) := by
  let u₀₁ : ℝ → ℝ := zeroModeReal fun x y ↦ (u t x y).1
  let φ₀ : ℝ → ℝ := zeroModeReal (φ t)
  have hω0_reg := hsol.reg_ω0 hν.ne' ht
  have hdy_mem : MemLp (dyFun u₀₁) 2 D.measure := hω0_reg.memLp_g.neg.ae_eq
    (VerticalDomain.measure_def D ▸ (ae_restrict_mem D.measurableSet_domainSet).mono fun y hy ↦
      (hsol.dy_u01_eq_neg_ω0 ht hy).symm)
  have hsup_sq := ySupNorm_u01_sq_le (u₀₁ := u₀₁) (φ₀ := φ₀) (hsol.diff_u01 ht)
    (hsol.diff_φ0 ht) (hsol.memLp_u01 t ht) hdy_mem (fun y hy ↦ hsol.u01_eq_neg_dy_φ0 ht hy)
    (fun y hy ↦ hsol.bdry_φ0 ht hy)
  have hdy_norm_eq : yNorm D (dyFun u₀₁) = yNorm D (zeroModeReal (ω t)) := by
    rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def, VerticalDomain.measure_def]
    congr 1
    refine setIntegral_congr_fun D.measurableSet_domainSet fun y hy ↦ ?_
    rw [hsol.dy_u01_eq_neg_ω0 ht hy, norm_neg]
  have hdy_le : yNorm D (dyFun u₀₁) ≤ Real.sqrt 2 * Real.sqrt Mω := by
    rw [hdy_norm_eq]
    exact (yNorm_le_sqrt_two_mul_zeroOmegaEnergy hν.le _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEω0) (Real.sqrt_nonneg 2))
  have h16 : (16 : ℝ) * Mω ^ (3 / 2 : ℝ) = (4 * Mω ^ (3 / 4 : ℝ)) ^ 2 := by
    have hr : (Mω ^ (3 / 4 : ℝ)) ^ 2 = Mω ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (Mω ^ (3 / 4 : ℝ)) 2, Nat.cast_ofNat, ← Real.rpow_mul hMω]
      norm_num
    rw [mul_pow, hr]; ring
  have hu_le : yNorm D u₀₁ ≤ N₀ + 4 * Mω ^ (3 / 4 : ℝ) := by
    have hnn : 0 ≤ N₀ + 4 * Mω ^ (3 / 4 : ℝ) := add_nonneg hN₀ (by positivity)
    rw [yNorm_def, ← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt (hu_sq.trans ?_)
    rw [h16, add_sq]
    have hcross : 0 ≤ 2 * N₀ * (4 * Mω ^ (3 / 4 : ℝ)) := by positivity
    linarith
  have hrt2 : (2 : ℝ) * Real.sqrt 2 ≤ 4 := by
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hpow1 : (Mω ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Mω := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hMω, Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hpow2 : Mω ^ (3 / 4 : ℝ) * Real.sqrt Mω = Mω ^ (5 / 4 : ℝ) := by
    rcases eq_or_lt_of_le hMω with rfl | hM_pos
    · simp
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM_pos]; congr 1; norm_num
  have hpow3 : (Mω ^ (5 / 8 : ℝ)) ^ 2 = Mω ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hMω]; congr 1; norm_num
  have hsq : ySupNorm D u₀₁ ^ 2 ≤
      (2 * Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ) + 4 * Mω ^ (5 / 8 : ℝ)) ^ 2 := by
    calc ySupNorm D u₀₁ ^ 2
        ≤ 2 * yNorm D u₀₁ * yNorm D (dyFun u₀₁) := hsup_sq
      _ ≤ 2 * (N₀ + 4 * Mω ^ (3 / 4 : ℝ)) * (Real.sqrt 2 * Real.sqrt Mω) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_le zero_le_two) hdy_le
            (yNorm_nonneg D _) (by positivity)
      _ = (2 * Real.sqrt 2) * (N₀ * Real.sqrt Mω + 4 * (Mω ^ (3 / 4 : ℝ) * Real.sqrt Mω)) := by
          ring
      _ ≤ 4 * (N₀ * Real.sqrt Mω + 4 * (Mω ^ (3 / 4 : ℝ) * Real.sqrt Mω)) := by
          refine mul_le_mul_of_nonneg_right hrt2 (add_nonneg (mul_nonneg hN₀ (Real.sqrt_nonneg _))
            (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))))
      _ = (2 * Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ)) ^ 2 + (4 * Mω ^ (5 / 8 : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN₀, hpow1, hpow2, hpow3]; ring
      _ ≤ (2 * Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ) + 4 * Mω ^ (5 / 8 : ℝ)) ^ 2 := by
          rw [add_sq]
          have hcross : 0 ≤ 2 * (2 * Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ)) * (4 * Mω ^ (5 / 8 : ℝ)) := by
            positivity
          linarith
  have hrhs_nn : 0 ≤ 2 * Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ) + 4 * Mω ^ (5 / 8 : ℝ) := by positivity
  rw [← Real.sqrt_sq (ySupNorm_nonneg D u₀₁), ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

theorem ySupNorm_u01_le_linear {D : VerticalDomain} {u₀₁ : ℝ → ℝ} {N₀ Mω ε Ω c : ℝ}
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hΩ_nn : 0 ≤ Ω) (hΩ_le : Ω ≤ 1)
    (hcε : c * ε ≤ 1)
    (hN₀ : N₀ ≤ ε * Ω) (hMω : Mω = (c * ε * Ω) ^ 2)
    (hsup : ySupNorm D u₀₁ ≤ 2 * Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ) + 4 * Mω ^ (5 / 8 : ℝ)) :
    ySupNorm D u₀₁ ≤ (2 * Real.sqrt c + 4 * c) * ε * Ω := by
  have hceΩ : 0 ≤ c * ε * Ω := mul_nonneg (mul_nonneg hc hε) hΩ_nn
  have hceΩ1 : c * ε * Ω ≤ 1 :=
    (mul_le_mul hcε hΩ_le hΩ_nn zero_le_one).trans_eq (one_mul 1)
  have hM14 : Mω ^ (1 / 4 : ℝ) = Real.sqrt (c * ε * Ω) := by
    rw [hMω, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hceΩ, Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hM58 : Mω ^ (5 / 8 : ℝ) = (c * ε * Ω) ^ (5 / 4 : ℝ) := by
    rw [hMω, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hceΩ]; congr 1; norm_num
  have ht1 : Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ) ≤ Real.sqrt c * ε * Ω := by
    rw [hM14]
    calc Real.sqrt N₀ * Real.sqrt (c * ε * Ω)
        ≤ Real.sqrt (ε * Ω) * Real.sqrt (c * ε * Ω) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hN₀) (Real.sqrt_nonneg _)
      _ = Real.sqrt (c * (ε * Ω) ^ 2) := by
          rw [← Real.sqrt_mul (mul_nonneg hε hΩ_nn)]; congr 1; ring
      _ = Real.sqrt c * (ε * Ω) := by
          rw [Real.sqrt_mul hc, Real.sqrt_sq (mul_nonneg hε hΩ_nn)]
      _ = Real.sqrt c * ε * Ω := by ring
  have ht2 : Mω ^ (5 / 8 : ℝ) ≤ c * ε * Ω := by
    rw [hM58]
    rcases eq_or_lt_of_le hceΩ with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num)]
    · calc (c * ε * Ω) ^ (5 / 4 : ℝ)
          ≤ (c * ε * Ω) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hceΩ1 (by norm_num)
        _ = c * ε * Ω := Real.rpow_one _
  calc ySupNorm D u₀₁
      ≤ 2 * Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ) + 4 * Mω ^ (5 / 8 : ℝ) := hsup
    _ = 2 * (Real.sqrt N₀ * Mω ^ (1 / 4 : ℝ)) + 4 * Mω ^ (5 / 8 : ℝ) := by ring
    _ ≤ 2 * (Real.sqrt c * ε * Ω) + 4 * (c * ε * Ω) := by gcongr
    _ = (2 * Real.sqrt c + 4 * c) * ε * Ω := by ring

end Papers.arxiv_2610_07598
