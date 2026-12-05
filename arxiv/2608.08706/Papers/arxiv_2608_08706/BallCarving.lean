module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2608_08706.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Ball-Intersection Volume Bound and Ball Carving (`arXiv:2608.08706`, §4.1)

Supporting Euclidean probabilistic-decomposition machinery used to prove **Theorem 4.5**
(`lp_capped_decomp`) unconditionally under standard Lean axioms:

* **Ball-Intersection Volume Ratio** (`euclidean_ball_inter_div_union_ge`):
  For `k ≥ 4`, `R > 0`, and `x, y ∈ ℝ^k` with `a = ‖x - y‖₂ / (2 R) ≤ 1 / 4`,
  `Vol(B(x, R) ∩ B(y, R)) / Vol(B(x, R) ∪ B(y, R)) ≥ exp (-26 √k a - 2 k a²)`,
  proved purely algebraically via a Householder reflection and an inscribed axis-aligned ellipsoid
  using `MeasureTheory.Measure.addHaar_image_linearMap`.
* **Finite Euclidean Ball Carving** (`exists_l2_ball_carving_decomp`):
  Recursive ball carving produces a `PMF` over `Finpartition`s of any finite set `X` mapped into
  `EuclideanSpace ℝ (Fin k)` (`k ≥ 4`) whose clusters have Euclidean diameter `≤ 2 R` and whose
  co-clustering probability for every `x, y` is at least
  `Vol(B(f x, R) ∩ B(f y, R)) / Vol(B(f x, R) ∪ B(f y, R))`.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2608_08706

/-! ### 1. Elementary Exponential & Ellipsoid Volume Bounds -/

section BallIntersectionVolume

/-- Elementary bound `exp (-2 x) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`. -/
private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have hprod : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have h2 : 1 ≤ Real.exp (2 * x) * (1 - x) :=
    hprod.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
  calc
    (Real.exp (2 * x))⁻¹ = 1 / Real.exp (2 * x) := (one_div _).symm
    _ ≤ 1 - x := (div_le_iff₀ hpos).mpr (by linarith)

/-- Parameter selection for the inscribed axis-aligned ellipsoid: for `k ≥ 4` and `0 < a ≤ 1 / 4`,
there exist `0 < s < b < 1` with `s² (1 - b²) ≤ b² (1 - a² - b²)` and
`exp (-13 √k a - k a²) ≤ s b^{k - 1}`. -/
private lemma exists_ellipsoid_params {k : ℕ} (hk : 4 ≤ k) {a : ℝ}
    (ha_pos : 0 < a) (ha : a ≤ 1 / 4) :
    ∃ s b : ℝ, 0 < s ∧ s < b ∧ b < 1 ∧
      s ^ 2 * (1 - b ^ 2) ≤ b ^ 2 * (1 - a ^ 2 - b ^ 2) ∧
      Real.exp (-13 * Real.sqrt (k : ℝ) * a - (k : ℝ) * a ^ 2) ≤ s * b ^ (k - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  by_cases hsmall : Real.sqrt (k : ℝ) * a ≤ 1 / 4
  · let η : ℝ := a / Real.sqrt (k : ℝ)
    have hη_pos : 0 < η := div_pos ha_pos hsqrtk_pos
    have ha2_le : a ^ 2 ≤ 1 / (16 * (k : ℝ)) := by
      have h1 : (Real.sqrt (k : ℝ) * a) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg hsqrtk_pos.le ha_pos.le]) hsmall
      rw [mul_pow, Real.sq_sqrt hk_pos.le] at h1
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hη_le : η ≤ 1 / (4 * (k : ℝ)) := by
      dsimp only [η]
      rw [div_le_div_iff₀ hsqrtk_pos (by positivity)]
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      nlinarith
    have hsum_le_half : a ^ 2 + η ≤ 1 / 2 := by
      have h1 : 1 / (16 * (k : ℝ)) ≤ 1 / 64 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h2 : 1 / (4 * (k : ℝ)) ≤ 1 / 16 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    let b : ℝ := Real.sqrt (1 - a ^ 2 - η)
    have hb2 : b ^ 2 = 1 - a ^ 2 - η := Real.sq_sqrt (by linarith)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have hb_lt1 : b < 1 := by
      have : b ^ 2 < 1 ^ 2 := by rw [hb2]; linarith
      nlinarith
    have hden_pos : 0 < a ^ 2 + η := add_pos ha2_pos hη_pos
    let s : ℝ := Real.sqrt (b ^ 2 * η / (a ^ 2 + η))
    have hs2 : s ^ 2 = b ^ 2 * η / (a ^ 2 + η) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg b) hη_pos.le) hden_pos.le)
    have hs_pos : 0 < s :=
      Real.sqrt_pos.mpr (div_pos (mul_pos (sq_pos_of_pos hb_pos) hη_pos) hden_pos)
    have hs_lt_b : s < b := by
      have h1 : s ^ 2 < b ^ 2 := by
        rw [hs2, div_lt_iff₀ hden_pos]
        nlinarith [sq_pos_of_pos hb_pos]
      nlinarith
    have hcond : s ^ 2 * (1 - b ^ 2) ≤ b ^ 2 * (1 - a ^ 2 - b ^ 2) := by
      rw [hs2, hb2]
      exact le_of_eq (by field_simp [hden_pos.ne']; ring)
    have hs2_ge : Real.exp (-4 * (Real.sqrt (k : ℝ) * a)) ≤ s ^ 2 := by
      have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
        exact Real.sqrt_le_sqrt hk_ge4
      have hsum_le_ka : a ^ 2 + η ≤ Real.sqrt (k : ℝ) * a := by
        have h1 : a ^ 2 ≤ (1 / 2 : ℝ) * (Real.sqrt (k : ℝ) * a) := by
          have : a ^ 2 = (Real.sqrt (k : ℝ) * a) * (a / Real.sqrt (k : ℝ)) := by
            field_simp [hsqrtk_pos.ne']
          have hdiv : a / Real.sqrt (k : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hsqrtk_pos]; linarith
          nlinarith [mul_nonneg hsqrtk_pos.le ha_pos.le]
        have h2 : η ≤ (1 / 2 : ℝ) * (Real.sqrt (k : ℝ) * a) := by
          dsimp only [η]
          rw [div_le_iff₀ hsqrtk_pos]
          have := Real.mul_self_sqrt hk_pos.le
          nlinarith
        linarith
      have hs2_ge1 : 1 - 2 * (Real.sqrt (k : ℝ) * a) ≤ s ^ 2 := by
        rw [hs2, hb2, le_div_iff₀ hden_pos]
        have hη_mul : a ^ 2 + η = η * (1 + Real.sqrt (k : ℝ) * a) := by
          dsimp only [η]; field_simp [hsqrtk_pos.ne']; ring
        rw [hη_mul]
        nlinarith [hη_pos, mul_nonneg hsqrtk_pos.le ha_pos.le]
      have hexp := exp_neg_two_mul_le_one_sub
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hsqrtk_pos.le ha_pos.le)) (by linarith)
      rw [show (-4 * (Real.sqrt (k : ℝ) * a) : ℝ) = -2 * (2 * (Real.sqrt (k : ℝ) * a)) by ring]
      exact hexp.trans hs2_ge1
    have hs_ge : Real.exp (-2 * (Real.sqrt (k : ℝ) * a)) ≤ s := by
      have h1 : (Real.exp (-2 * (Real.sqrt (k : ℝ) * a))) ^ 2 ≤ s ^ 2 := by
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-2 * (Real.sqrt (k : ℝ) * a)) =
          -4 * (Real.sqrt (k : ℝ) * a) by push_cast; ring]
        exact hs2_ge
      nlinarith only [h1, hs_pos, Real.exp_pos (-2 * (Real.sqrt (k : ℝ) * a))]
    have hb2_ge : Real.exp (-2 * (a ^ 2 + η)) ≤ b ^ 2 := by
      rw [hb2, show (1 - a ^ 2 - η : ℝ) = 1 - (a ^ 2 + η) by ring]
      exact exp_neg_two_mul_le_one_sub hden_pos.le hsum_le_half
    have hbk_ge : Real.exp (-(k : ℝ) * a ^ 2 - Real.sqrt (k : ℝ) * a) ≤ b ^ (k - 1) := by
      have h1 : Real.exp (-((k - 1 : ℕ) : ℝ) * (a ^ 2 + η)) ≤ b ^ (k - 1) := by
        have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hb2_ge
          (show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / 2 by positivity)
        rw [← Real.exp_mul, ← Real.rpow_natCast b 2, ← Real.rpow_mul hb_pos.le] at hpow
        have hexp1 : -2 * (a ^ 2 + η) * (((k - 1 : ℕ) : ℝ) / 2) =
            -((k - 1 : ℕ) : ℝ) * (a ^ 2 + η) := by ring
        have hexp2 : (2 : ℕ) * (((k - 1 : ℕ) : ℝ) / 2) = ((k - 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp1, hexp2, Real.rpow_natCast] at hpow
        exact hpow
      have h2 : -(k : ℝ) * a ^ 2 - Real.sqrt (k : ℝ) * a ≤
          -((k - 1 : ℕ) : ℝ) * (a ^ 2 + η) := by
        have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hkη : (k : ℝ) * η = Real.sqrt (k : ℝ) * a := by
          dsimp only [η]
          field_simp [hsqrtk_pos.ne']
          exact (Real.sq_sqrt hk_pos.le).symm
        nlinarith only [hkm1, hkη, ha2_pos, hη_pos]
      exact (Real.exp_le_exp.mpr h2).trans h1
    refine ⟨s, b, hs_pos, hs_lt_b, hb_lt1, hcond, ?_⟩
    calc
      Real.exp (-13 * Real.sqrt (k : ℝ) * a - (k : ℝ) * a ^ 2)
          ≤ Real.exp (-2 * (Real.sqrt (k : ℝ) * a) +
              (-(k : ℝ) * a ^ 2 - Real.sqrt (k : ℝ) * a)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hsqrtk_pos.le ha_pos.le]
      _ = Real.exp (-2 * (Real.sqrt (k : ℝ) * a)) *
            Real.exp (-(k : ℝ) * a ^ 2 - Real.sqrt (k : ℝ) * a) := Real.exp_add _ _
      _ ≤ s * b ^ (k - 1) := mul_le_mul hs_ge hbk_ge (Real.exp_pos _).le hs_pos.le
  · push Not at hsmall
    let η : ℝ := 1 / (k : ℝ)
    have hη_pos : 0 < η := one_div_pos.mpr hk_pos
    have ha2_le : a ^ 2 ≤ 1 / 16 := by
      have : a ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq' (by linarith) ha
      linarith
    have hη_le : η ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk_ge4
    have hsum_le_half : a ^ 2 + η ≤ 1 / 2 := by linarith
    let b : ℝ := Real.sqrt (1 - a ^ 2 - η)
    have hb2 : b ^ 2 = 1 - a ^ 2 - η := Real.sq_sqrt (by linarith)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have hb_lt1 : b < 1 := by
      have : b ^ 2 < 1 ^ 2 := by rw [hb2]; linarith
      nlinarith
    have hden_pos : 0 < a ^ 2 + η := add_pos ha2_pos hη_pos
    let s : ℝ := Real.sqrt (b ^ 2 * η / (a ^ 2 + η))
    have hs2 : s ^ 2 = b ^ 2 * η / (a ^ 2 + η) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg b) hη_pos.le) hden_pos.le)
    have hs_pos : 0 < s :=
      Real.sqrt_pos.mpr (div_pos (mul_pos (sq_pos_of_pos hb_pos) hη_pos) hden_pos)
    have hs_lt_b : s < b := by
      have h1 : s ^ 2 < b ^ 2 := by
        rw [hs2, div_lt_iff₀ hden_pos]
        nlinarith [sq_pos_of_pos hb_pos]
      nlinarith
    have hcond : s ^ 2 * (1 - b ^ 2) ≤ b ^ 2 * (1 - a ^ 2 - b ^ 2) := by
      rw [hs2, hb2]
      exact le_of_eq (by field_simp [hden_pos.ne']; ring)
    have hka2_gt : 1 / 16 < (k : ℝ) * a ^ 2 := by
      have h1 : (1 / 4 : ℝ) ^ 2 < (Real.sqrt (k : ℝ) * a) ^ 2 :=
        sq_lt_sq' (by linarith) hsmall
      rw [mul_pow, Real.sq_sqrt hk_pos.le] at h1
      linarith
    have hs_ge_inv : (9 * Real.sqrt (k : ℝ) * a)⁻¹ ≤ s := by
      have hsq : ((9 * Real.sqrt (k : ℝ) * a)⁻¹) ^ 2 ≤ s ^ 2 := by
        rw [hs2, hb2, inv_pow, mul_pow, mul_pow, Real.sq_sqrt hk_pos.le]
        have hden9 : 0 < 9 ^ 2 * (k : ℝ) * a ^ 2 := by positivity
        rw [inv_eq_one_div, div_le_div_iff₀ hden9 hden_pos, one_mul]
        have hmul2 : (1 - a ^ 2 - η) * η * (9 ^ 2 * (k : ℝ) * a ^ 2) =
            (1 - a ^ 2 - η) * (81 * a ^ 2) := by
          dsimp only [η]; field_simp [hk_pos.ne']; ring
        have hka : a ^ 2 + η ≤ 17 * a ^ 2 := by
          have : η < 16 * a ^ 2 := by
            dsimp only [η]; rw [div_lt_iff₀ hk_pos]; linarith only [hka2_gt]
          linarith only [this]
        rw [hmul2]
        have hhalf : (1 / 2 : ℝ) ≤ 1 - a ^ 2 - η := by linarith only [hsum_le_half]
        have h17 : 17 * a ^ 2 ≤ (1 / 2 : ℝ) * (81 * a ^ 2) := by linarith only [ha2_pos]
        exact hka.trans (h17.trans (mul_le_mul_of_nonneg_right hhalf (by positivity)))
      have hinv_pos : 0 < (9 * Real.sqrt (k : ℝ) * a)⁻¹ := by positivity
      nlinarith only [hsq, hs_pos, hinv_pos]
    have hs_ge : Real.exp (-9 * Real.sqrt (k : ℝ) * a) ≤ s := by
      have h1 : 9 * Real.sqrt (k : ℝ) * a ≤ Real.exp (9 * Real.sqrt (k : ℝ) * a) := by
        linarith [Real.add_one_le_exp (9 * Real.sqrt (k : ℝ) * a)]
      have h2 : Real.exp (-9 * Real.sqrt (k : ℝ) * a) ≤ (9 * Real.sqrt (k : ℝ) * a)⁻¹ := by
        rw [show (-9 * Real.sqrt (k : ℝ) * a : ℝ) = -(9 * Real.sqrt (k : ℝ) * a) by ring,
          Real.exp_neg]
        exact inv_anti₀ (by positivity) h1
      exact h2.trans hs_ge_inv
    have hb2_ge : Real.exp (-2 * (a ^ 2 + η)) ≤ b ^ 2 := by
      rw [hb2, show (1 - a ^ 2 - η : ℝ) = 1 - (a ^ 2 + η) by ring]
      exact exp_neg_two_mul_le_one_sub hden_pos.le hsum_le_half
    have hbk_ge : Real.exp (-(k : ℝ) * a ^ 2 - 1) ≤ b ^ (k - 1) := by
      have h1 : Real.exp (-((k - 1 : ℕ) : ℝ) * (a ^ 2 + η)) ≤ b ^ (k - 1) := by
        have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hb2_ge
          (show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / 2 by positivity)
        rw [← Real.exp_mul, ← Real.rpow_natCast b 2, ← Real.rpow_mul hb_pos.le] at hpow
        have hexp1 : -2 * (a ^ 2 + η) * (((k - 1 : ℕ) : ℝ) / 2) =
            -((k - 1 : ℕ) : ℝ) * (a ^ 2 + η) := by ring
        have hexp2 : (2 : ℕ) * (((k - 1 : ℕ) : ℝ) / 2) = ((k - 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp1, hexp2, Real.rpow_natCast] at hpow
        exact hpow
      have h2 : -(k : ℝ) * a ^ 2 - 1 ≤ -((k - 1 : ℕ) : ℝ) * (a ^ 2 + η) := by
        have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hkη : (k : ℝ) * η = 1 := by dsimp only [η]; field_simp [hk_pos.ne']
        nlinarith [ha2_pos, hη_pos]
      exact (Real.exp_le_exp.mpr h2).trans h1
    refine ⟨s, b, hs_pos, hs_lt_b, hb_lt1, hcond, ?_⟩
    calc
      Real.exp (-13 * Real.sqrt (k : ℝ) * a - (k : ℝ) * a ^ 2)
          ≤ Real.exp (-9 * Real.sqrt (k : ℝ) * a + (-(k : ℝ) * a ^ 2 - 1)) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = Real.exp (-9 * Real.sqrt (k : ℝ) * a) * Real.exp (-(k : ℝ) * a ^ 2 - 1) :=
        Real.exp_add _ _
      _ ≤ s * b ^ (k - 1) := mul_le_mul hs_ge hbk_ge (Real.exp_pos _).le hs_pos.le

/-- Existence of a Householder-like linear isometry `O : E →ₗ[ℝ] E` mapping `e₀ ↦ e` with
`O ∘ O = id` and `|det O| = 1`. -/
private lemma exists_linear_ortho_map {k : ℕ} (hk : 1 ≤ k)
    (e : EuclideanSpace ℝ (Fin k)) (he : ‖e‖ = 1) :
    ∃ O : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      O (EuclideanSpace.single ⟨0, hk⟩ 1) = e ∧
      (∀ u, ‖O u‖ = ‖u‖) ∧
      |LinearMap.det O| = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  by_cases hEq : e = e₀
  · refine ⟨LinearMap.id, by simpa [e₀] using hEq.symm, fun _ ↦ rfl, by simp⟩
  · let v : EuclideanSpace ℝ (Fin k) := e - e₀
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hEq
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let c : ℝ := 2 / ‖v‖ ^ 2
    let O : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      LinearMap.id - c • ((innerSL ℝ v).smulRight v).toLinearMap
    have hO_apply : ∀ u, O u = u - (c * inner ℝ v u) • v := fun u ↦ by
      simp [O, mul_smul]
    have hinner_vv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hO_e₀ : O e₀ = e := by
      have hv_sq : ‖v‖ ^ 2 = 2 - 2 * inner ℝ e e₀ := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [v]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm e₀ e, he, he₀]
        ring
      have hinner_ve₀ : inner ℝ v e₀ = -(‖v‖ ^ 2 / 2) := by
        dsimp only [v]
        rw [inner_sub_left, real_inner_self_eq_norm_sq, he₀]
        linarith
      rw [hO_apply, hinner_ve₀]
      have hcoef : c * -(‖v‖ ^ 2 / 2) = -1 := by
        dsimp only [c]; field_simp [hv_norm_pos.ne']
      rw [hcoef, neg_one_smul, sub_neg_eq_add]
      dsimp only [v]; abel
    have hO_norm : ∀ u, ‖O u‖ = ‖u‖ := fun u ↦ by
      have hsq : ‖O u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [hO_apply, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u,
          inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, real_inner_comm u v, hinner_vv]
        simp only [conj_trivial]
        dsimp only [c]
        field_simp [hv_norm_pos.ne']
        ring
      have h1 : ‖O u‖ = Real.sqrt (‖O u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      have h2 : ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      rw [h1, h2, hsq]
    have hO_invol : O.comp O = LinearMap.id := by
      ext u
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hO_apply, inner_sub_right,
        inner_smul_right, hinner_vv]
      have hcoef : c * ‖v‖ ^ 2 = 2 := by dsimp only [c]; field_simp [hv_norm_pos.ne']
      have h1 : c * (inner ℝ v u - c * inner ℝ v u * ‖v‖ ^ 2) = -(c * inner ℝ v u) := by
        calc
          c * (inner ℝ v u - c * inner ℝ v u * ‖v‖ ^ 2)
              = c * inner ℝ v u - (c * ‖v‖ ^ 2) * (c * inner ℝ v u) := by ring
          _ = c * inner ℝ v u - 2 * (c * inner ℝ v u) := by rw [hcoef]
          _ = -(c * inner ℝ v u) := by ring
      rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hdet_sq : (LinearMap.det O) ^ 2 = 1 := by
      calc
        (LinearMap.det O) ^ 2 = LinearMap.det O * LinearMap.det O := sq _
        _ = LinearMap.det (O.comp O) := (LinearMap.det_comp O O).symm
        _ = LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _) := by rw [hO_invol]
        _ = 1 := LinearMap.det_id
    have habs_det : |LinearMap.det O| = 1 := by
      have : |LinearMap.det O| ^ 2 = 1 ^ 2 := by rw [sq_abs, hdet_sq]; ring
      nlinarith [abs_nonneg (LinearMap.det O)]
    exact ⟨O, hO_e₀, hO_norm, habs_det⟩

/-- Diagonal scaling map on `EuclideanSpace ℝ (Fin k)` with factor `s` on coordinate `0` and `b`
on all other coordinates, together with its determinant `s * b ^ (k - 1)`. -/
private lemma exists_diag_scale_map {k : ℕ} (hk : 1 ≤ k) (s b : ℝ) :
    ∃ D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      (∀ u i, D u i = (if i = ⟨0, hk⟩ then s else b) * u i) ∧
      LinearMap.det D = s * b ^ (k - 1) := by
  let i₀ : Fin k := ⟨0, hk⟩
  let d : Fin k → ℝ := fun i ↦ if i = i₀ then s else b
  let B := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ d i * u i
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c u ↦ by ext i; simp [mul_left_comm] }
  have hD_apply : ∀ u i, D u i = d i * u i := fun _ _ ↦ rfl
  have hmat : LinearMap.toMatrix B B D = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have h1 : B.repr (D (B j)) i = (D (B j)) i := by
      rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [h1, hD_apply]
    have h2 : (B j) i = if i = j then (1 : ℝ) else 0 := by
      change (EuclideanSpace.basisFun (Fin k) ℝ j) i = _
      rw [EuclideanSpace.basisFun_apply]
      simp only [PiLp.single_apply]
    rw [h2]
    split_ifs <;> ring
  have hdet : LinearMap.det D = s * b ^ (k - 1) := by
    rw [← LinearMap.det_toMatrix B D, hmat, Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀)]
    have h0 : d i₀ = s := by simp [d]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, d i = b ^ (k - 1) := by
      have hcongr : ∏ i ∈ Finset.univ.erase i₀, d i = ∏ _i ∈ Finset.univ.erase i₀, b :=
        Finset.prod_congr rfl fun i hi ↦ by simp [d, Finset.ne_of_mem_erase hi]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest]
  exact ⟨D, hD_apply, hdet⟩

/-- **Euclidean Ball-Intersection Volume Ratio** (`k ≥ 4`):
For any `x, y ∈ ℝ^k` and `R > 0` with `a = dist x y / (2 R) ≤ 1 / 4`,
`exp (-26 √k a - 2 k a²) ≤ Vol(B(x, R) ∩ B(y, R)) / Vol(B(x, R) ∪ B(y, R))`. -/
theorem euclidean_ball_inter_div_union_ge {k : ℕ} (hk : 4 ≤ k)
    (x y : EuclideanSpace ℝ (Fin k)) {R : ℝ} (hR : 0 < R)
    (ha : dist x y / (2 * R) ≤ 1 / 4) :
    Real.exp (-26 * Real.sqrt (k : ℝ) * (dist x y / (2 * R)) -
        2 * (k : ℝ) * (dist x y / (2 * R)) ^ 2) ≤
      (volume (Metric.ball x R ∩ Metric.ball y R)).toReal /
        (volume (Metric.ball x R ∪ Metric.ball y R)).toReal := by
  let a : ℝ := dist x y / (2 * R)
  have hk1 : 1 ≤ k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hvol_ball : ∀ z : EuclideanSpace ℝ (Fin k),
      volume (Metric.ball z R) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R) := fun z ↦ by
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  have hvol_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R) :=
    Metric.measure_ball_pos volume 0 hR
  have hvol_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R) < ⊤ :=
    measure_ball_lt_top
  have hvol_real_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R)).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  by_cases hxy : x = y
  · subst hxy
    have ha0 : a = 0 := by simp [a]
    have hEq : (volume (Metric.ball x R ∩ Metric.ball x R)).toReal /
        (volume (Metric.ball x R ∪ Metric.ball x R)).toReal = 1 := by
      rw [Set.inter_self, Set.union_self, hvol_ball x, div_self hvol_real_pos.ne']
    rw [show dist x x / (2 * R) = a from rfl, ha0, hEq]
    norm_num
  · have hδ_pos : 0 < dist x y := dist_pos.mpr hxy
    have ha_pos : 0 < a := div_pos hδ_pos (by positivity)
    have hellip : ∀ s b : ℝ, 0 < s → s < b → b < 1 →
        s ^ 2 * (1 - b ^ 2) ≤ b ^ 2 * (1 - a ^ 2 - b ^ 2) →
        s * b ^ (k - 1) ≤ (volume (Metric.ball x R ∩ Metric.ball y R)).toReal /
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R)).toReal := by
      intro s b hs hsb hb1 hcond
      have hb_pos : 0 < b := hs.trans hsb
      let e : EuclideanSpace ℝ (Fin k) := (dist x y)⁻¹ • (y - x)
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le), norm_sub_rev,
          ← dist_eq_norm, inv_mul_cancel₀ hδ_pos.ne']
      obtain ⟨O, hOe₀, hOnorm, hOdet⟩ := exists_linear_ortho_map hk1 e he_norm
      obtain ⟨D, hDapply, hDdet⟩ := exists_diag_scale_map hk1 s b
      let T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := O.comp D
      let m : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • (x + y)
      let i₀ : Fin k := ⟨0, hk1⟩
      let e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i₀ 1
      have he₀_at0 : e₀ i₀ = 1 := by simp [e₀, EuclideanSpace.single]
      have he₀_atne : ∀ i : Fin k, i ≠ i₀ → e₀ i = 0 := fun i hi ↦ by
        simp [e₀, EuclideanSpace.single, hi]
      have hm_sub_y : m - y = -(a * R) • e := by
        have haR : a * R = (1 / 2 : ℝ) * dist x y := by dsimp only [a]; field_simp [hR.ne']
        rw [haR]
        dsimp only [m, e]
        rw [neg_smul, smul_smul]
        have hcoef : (1 / 2 : ℝ) * dist x y * (dist x y)⁻¹ = 1 / 2 := by
          field_simp [hδ_pos.ne']
        rw [hcoef]
        module
      have hm_sub_x : m - x = (a * R) • e := by
        have haR : a * R = (1 / 2 : ℝ) * dist x y := by dsimp only [a]; field_simp [hR.ne']
        rw [haR]
        dsimp only [m, e]
        rw [smul_smul]
        have hcoef : (1 / 2 : ℝ) * dist x y * (dist x y)⁻¹ = 1 / 2 := by
          field_simp [hδ_pos.ne']
        rw [hcoef]
        module
      have hinc : (fun z ↦ m + z) '' (T '' Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R) ⊆
          Metric.ball x R ∩ Metric.ball y R := by
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [Metric.mem_ball, dist_zero_right] at hu
        have hu_sq : ∑ i : Fin k, (u i) ^ 2 < R ^ 2 := by
          have h1 : ‖u‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg u]) hu
          have hcongr : ∑ i : Fin k, ‖u i‖ ^ 2 = ∑ i : Fin k, (u i) ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
          rwa [EuclideanSpace.norm_sq_eq, hcongr] at h1
        have hrest_lt : ∑ i ∈ Finset.univ.erase i₀, (u i) ^ 2 < R ^ 2 - (u i₀) ^ 2 := by
          have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ (u i) ^ 2)
            (Finset.mem_univ i₀)
          linarith
        have hquad : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
            (s * u i₀ + σ * (a * R)) ^ 2 + b ^ 2 * (R ^ 2 - (u i₀) ^ 2) ≤ R ^ 2 := by
          intro σ hσ
          have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
          have hlam : 0 < b ^ 2 - s ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hsb)
          have hdisc : s ^ 2 * a ^ 2 ≤ (b ^ 2 - s ^ 2) * (1 - a ^ 2 - b ^ 2) := by
            linarith
          have hcs : 0 ≤ ((b ^ 2 - s ^ 2) * (u i₀) - σ * (s * a * R)) ^ 2 := sq_nonneg _
          have hmul : (b ^ 2 - s ^ 2) *
              (R ^ 2 - ((s * u i₀ + σ * (a * R)) ^ 2 + b ^ 2 * (R ^ 2 - (u i₀) ^ 2))) =
              ((b ^ 2 - s ^ 2) * (u i₀) - σ * (s * a * R)) ^ 2 +
              R ^ 2 * ((b ^ 2 - s ^ 2) * (1 - a ^ 2 - b ^ 2) - s ^ 2 * a ^ 2) +
              (1 - σ ^ 2) * (s ^ 2 * a ^ 2 * R ^ 2 + (b ^ 2 - s ^ 2) * a ^ 2 * R ^ 2) := by ring
          rw [hσ2] at hmul
          have hnonneg : 0 ≤ (b ^ 2 - s ^ 2) *
              (R ^ 2 - ((s * u i₀ + σ * (a * R)) ^ 2 + b ^ 2 * (R ^ 2 - (u i₀) ^ 2))) := by
            rw [hmul]
            nlinarith [sq_nonneg R]
          nlinarith
        have hbound : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ‖D u + (σ * (a * R)) • e₀‖ < R := by
          intro σ hσ
          have hsq : ‖D u + (σ * (a * R)) • e₀‖ ^ 2 < R ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hsum_eq : ∑ i : Fin k, ‖(D u + (σ * (a * R)) • e₀) i‖ ^ 2 =
                (s * u i₀ + σ * (a * R)) ^ 2 + b ^ 2 * ∑ i ∈ Finset.univ.erase i₀, (u i) ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              congr 1
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
                  hDapply, he₀_at0, mul_one]
                simp [i₀]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
                have hne' : i ≠ ⟨0, hk1⟩ := hne
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
                  hDapply, hne', ↓reduceIte, he₀_atne i hne, mul_zero, add_zero]
                ring
            rw [hsum_eq]
            have h1 : b ^ 2 * ∑ i ∈ Finset.univ.erase i₀, (u i) ^ 2 <
                b ^ 2 * (R ^ 2 - (u i₀) ^ 2) :=
              mul_lt_mul_of_pos_left hrest_lt (sq_pos_of_pos hb_pos)
            linarith [hquad σ hσ]
          nlinarith [norm_nonneg (D u + (σ * (a * R)) • e₀)]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have hrew : m + T u - x = O (D u + (1 * (a * R)) • e₀) := by
            dsimp only [T, LinearMap.comp_apply]
            rw [one_mul, map_add, map_smul, hOe₀]
            have : m + O (D u) - x = O (D u) + (m - x) := by abel
            rw [this, hm_sub_x]
          rw [hrew, hOnorm]
          exact hbound 1 (Or.inl rfl)
        · rw [Metric.mem_ball, dist_eq_norm]
          have hrew : m + T u - y = O (D u + (-1 * (a * R)) • e₀) := by
            dsimp only [T, LinearMap.comp_apply]
            rw [neg_one_mul, map_add, map_smul, hOe₀]
            have : m + O (D u) - y = O (D u) + (m - y) := by abel
            rw [this, hm_sub_y]
          rw [hrew, hOnorm]
          exact hbound (-1) (Or.inr rfl)
      have hvol_img : volume ((fun z ↦ m + z) ''
          (T '' Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R)) =
          ENNReal.ofReal (s * b ^ (k - 1)) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R) := by
        have htrans : (fun z : EuclideanSpace ℝ (Fin k) ↦ m + z) ''
            (T '' Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R) =
            (fun z : EuclideanSpace ℝ (Fin k) ↦ -m + z) ⁻¹'
              (T '' Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R) := by
          ext w
          simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨z, hz, rfl⟩; simpa [add_assoc] using hz
          · intro hw; exact ⟨-m + w, hw, by abel⟩
        rw [htrans, measure_preimage_add volume (-m),
          Measure.addHaar_image_linearMap volume T,
          LinearMap.det_comp, abs_mul, hOdet, one_mul, hDdet,
          abs_of_pos (mul_pos hs (pow_pos hb_pos _))]
      have hle_enn : ENNReal.ofReal (s * b ^ (k - 1)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R) ≤
          volume (Metric.ball x R ∩ Metric.ball y R) :=
        hvol_img ▸ measure_mono hinc
      have hinter_lt_top : volume (Metric.ball x R ∩ Metric.ball y R) < ⊤ :=
        (measure_mono Set.inter_subset_left).trans_lt (by rw [hvol_ball]; exact hvol_lt_top)
      have hle_real := ENNReal.toReal_mono hinter_lt_top.ne hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hs.le (pow_nonneg hb_pos.le _))]
        at hle_real
      exact (le_div_iff₀ hvol_real_pos).mpr hle_real
    obtain ⟨s, b, hs, hsb, hb1, hcond, hsb_ge⟩ := exists_ellipsoid_params hk ha_pos ha
    have hratio_ge : Real.exp (-13 * Real.sqrt (k : ℝ) * a - (k : ℝ) * a ^ 2) ≤
        (volume (Metric.ball x R ∩ Metric.ball y R)).toReal /
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R)).toReal :=
      hsb_ge.trans (hellip s b hs hsb hb1 hcond)
    -- Step 3: Inclusion-exclusion `Vol(B_x ∩ B_y) / Vol(B_x ∪ B_y) = r / (2 - r) ≥ r^2`.
    let V : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R)).toReal
    let I : ℝ := (volume (Metric.ball x R ∩ Metric.ball y R)).toReal
    let U : ℝ := (volume (Metric.ball x R ∪ Metric.ball y R)).toReal
    have hV_pos : 0 < V := hvol_real_pos
    have hUI_eq : U + I = 2 * V := by
      have hmeas : MeasurableSet (Metric.ball y R) := Metric.isOpen_ball.measurableSet
      have hadd := measure_union_add_inter (μ := volume) (Metric.ball x R) hmeas
      rw [hvol_ball x, hvol_ball y] at hadd
      have hU_lt : volume (Metric.ball x R ∪ Metric.ball y R) < ⊤ :=
        (measure_union_le _ _).trans_lt (by
          rw [hvol_ball x, hvol_ball y]
          exact ENNReal.add_lt_top.mpr ⟨hvol_lt_top, hvol_lt_top⟩)
      have hI_lt : volume (Metric.ball x R ∩ Metric.ball y R) < ⊤ :=
        (measure_mono Set.inter_subset_left).trans_lt (by rw [hvol_ball x]; exact hvol_lt_top)
      have htoReal := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add hU_lt.ne hI_lt.ne, ENNReal.toReal_add hvol_lt_top.ne hvol_lt_top.ne]
        at htoReal
      dsimp only [U, I, V]; linarith
    have hI_le_V : I ≤ V := by
      have h1 := measure_mono (μ := volume) (Set.inter_subset_left (s := Metric.ball x R)
        (t := Metric.ball y R))
      rw [hvol_ball x] at h1
      exact ENNReal.toReal_mono hvol_lt_top.ne h1
    have hI_nonneg : 0 ≤ I := ENNReal.toReal_nonneg
    have hU_pos : 0 < U := by linarith
    let r : ℝ := I / V
    have hr_ge : Real.exp (-13 * Real.sqrt (k : ℝ) * a - (k : ℝ) * a ^ 2) ≤ r := hratio_ge
    have hr_le1 : r ≤ 1 := (div_le_one hV_pos).mpr hI_le_V
    have hr_nonneg : 0 ≤ r := div_nonneg hI_nonneg hV_pos.le
    have hsq_le : r ^ 2 ≤ I / U := by
      rw [le_div_iff₀ hU_pos]
      have hU_eq : U = (2 - r) * V := by
        have hI_eq : I = r * V := (div_mul_cancel₀ I hV_pos.ne').symm
        linarith
      rw [hU_eq]
      have hI_eq : I = r * V := (div_mul_cancel₀ I hV_pos.ne').symm
      rw [hI_eq]
      nlinarith [sq_nonneg (1 - r)]
    have hexp_sq : Real.exp (-26 * Real.sqrt (k : ℝ) * a - 2 * (k : ℝ) * a ^ 2) ≤ r ^ 2 := by
      have h2 := sq_le_sq'
        (by linarith [Real.exp_pos (-13 * Real.sqrt (k : ℝ) * a - (k : ℝ) * a ^ 2)]) hr_ge
      rw [← Real.exp_nat_mul] at h2
      rw [show ((2 : ℕ) : ℝ) * (-13 * Real.sqrt (k : ℝ) * a - (k : ℝ) * a ^ 2) =
        -26 * Real.sqrt (k : ℝ) * a - 2 * (k : ℝ) * a ^ 2 by push_cast; ring] at h2
      exact h2
    exact hexp_sq.trans hsq_le

end BallIntersectionVolume

/-! ### 2. Finite Recursive Euclidean Ball Carving -/

section BallCarvingDecomp

/-- Insert a nonempty disjoint block `C` into a `Finpartition (U \ C)` to get a `Finpartition U`. -/
private def insertPart {α : Type*} [DecidableEq α] {U C : Finset α}
    (hCU : C ⊆ U) (hCne : C.Nonempty) (Q : Finpartition (U \ C)) : Finpartition U where
  parts := insert C Q.parts
  supIndep := by
    have hCnot : C ∉ Q.parts := by
      intro hmem
      have hle : C ≤ U \ C := Q.le hmem
      obtain ⟨x, hx⟩ := hCne
      exact (Finset.mem_sdiff.mp (hle hx)).2 hx
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hA hB
    rcases hA with rfl | hA <;> rcases hB with rfl | hB
    · exact (hAB rfl).elim
    · exact Finset.disjoint_left.mpr fun x hxA hxB ↦ (Finset.mem_sdiff.mp (Q.le hB hxB)).2 hxA
    · exact Finset.disjoint_left.mpr fun x hxA hxB ↦ (Finset.mem_sdiff.mp (Q.le hA hxA)).2 hxB
    · exact Q.disjoint hA hB hAB
  sup_parts := by
    rw [Finset.sup_insert, Q.sup_parts]
    change C ∪ (U \ C) = U
    exact Finset.union_sdiff_of_subset hCU
  bot_notMem := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨(Finset.nonempty_iff_ne_empty.mp hCne).symm, Q.bot_notMem⟩

/-- Pull back a `Finpartition` of `U = Finset.univ.image f` to a `Finpartition` of `Finset.univ`. -/
private def pullbackFinpartition {X α : Type*} [DecidableEq X] [Fintype X] [DecidableEq α]
    (f : X → α) (P : Finpartition (Finset.univ.image f)) :
    Finpartition (Finset.univ : Finset X) where
  parts := P.parts.image fun C ↦ Finset.univ.filter fun x ↦ f x ∈ C
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨C₂, hC₂, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h ↦ hAB (by rw [h])
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    exact Finset.disjoint_left.mp (P.disjoint hC₁ hC₂ hCne)
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, id_eq, iff_true]
    have hfx : f x ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ x)
    rw [← P.sup_parts, Finset.mem_sup] at hfx
    obtain ⟨C, hC, hfxC⟩ := hfx
    exact ⟨Finset.univ.filter (fun y ↦ f y ∈ C), ⟨C, hC, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfxC⟩⟩
  bot_notMem := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro C hC hEq
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hC)
    obtain ⟨y, hyC⟩ := hCne
    have hyU : y ∈ Finset.univ.image f := P.le hC hyC
    rcases Finset.mem_image.mp hyU with ⟨x, -, rfl⟩
    have hxmem : x ∈ Finset.univ.filter (fun z ↦ f z ∈ C) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC⟩
    rw [hEq] at hxmem
    exact Finset.notMem_empty x hxmem

private lemma samePart_pullbackFinpartition {X α : Type*} [DecidableEq X] [Fintype X]
    [DecidableEq α] (f : X → α) (P : Finpartition (Finset.univ.image f)) (x y : X) :
    SamePart (pullbackFinpartition f P) x y ↔ ∃ C ∈ P.parts, f x ∈ C ∧ f y ∈ C := by
  rw [samePart_iff]
  simp only [pullbackFinpartition, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, hx, hy⟩
    exact ⟨C, hC, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨C, hC, hx, hy⟩
    exact ⟨_, ⟨C, hC, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩

/-- Recursive Euclidean ball carving on any finite subset `U ⊆ EuclideanSpace ℝ (Fin k)`. -/
private theorem exists_ball_carving_finset {k : ℕ} (R : ℝ) (hR : 0 < R) :
    ∀ (m : ℕ) (U : Finset (EuclideanSpace ℝ (Fin k))), U.card ≤ m →
      ∃ D : PMF (Finpartition U),
        (∀ P ∈ D.support, ∀ C ∈ P.parts, ∀ u ∈ C, ∀ v ∈ C, dist u v ≤ 2 * R) ∧
        (∀ u ∈ U, ∀ v ∈ U,
          (volume (Metric.ball u R ∩ Metric.ball v R)).toReal /
            (volume (Metric.ball u R ∪ Metric.ball v R)).toReal ≤
          (D.toOuterMeasure {P | ∃ C ∈ P.parts, u ∈ C ∧ v ∈ C}).toReal) := by
  classical
  intro m
  induction m with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hU0
    refine ⟨PMF.pure (Finpartition.empty (Finset (EuclideanSpace ℝ (Fin k)))), ?_, ?_⟩
    · intro P hP C hC
      rw [PMF.mem_support_pure_iff] at hP
      subst hP
      simp at hC
    · intro u hu; exact (Finset.notMem_empty u hu).elim
  | succ m ih =>
    intro U hU
    by_cases hUne : U.Nonempty
    · let Cs : Finset (Finset (EuclideanSpace ℝ (Fin k))) := U.powerset.filter Finset.Nonempty
      let SU : Set (EuclideanSpace ℝ (Fin k)) := ⋃ u ∈ U, Metric.ball u R
      have hSU_open : IsOpen SU := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
      have hSU_pos : 0 < volume SU := by
        obtain ⟨u₀, hu₀⟩ := hUne
        exact (Metric.measure_ball_pos volume u₀ hR).trans_le
          (measure_mono fun z hz ↦ Set.mem_iUnion₂.mpr ⟨u₀, hu₀, hz⟩)
      have hSU_lt_top : volume SU < ⊤ :=
        (measure_biUnion_finset_le U _).trans_lt
          (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_ball_lt_top)
      let reg : Finset (EuclideanSpace ℝ (Fin k)) → Set (EuclideanSpace ℝ (Fin k)) := fun C ↦
        {z | z ∈ SU ∧ (∀ u ∈ C, z ∈ Metric.ball u R) ∧ (∀ u ∈ U \ C, z ∉ Metric.ball u R)}
      have hreg_meas : ∀ C, MeasurableSet (reg C) := fun C ↦ by
        have h1 : MeasurableSet SU := hSU_open.measurableSet
        have h2 : MeasurableSet {z | ∀ u ∈ C, z ∈ Metric.ball u R} := by
          have : {z | ∀ u ∈ C, z ∈ Metric.ball u R} = ⋂ u ∈ C, Metric.ball u R := by
            ext z; simp
          rw [this]
          exact MeasurableSet.biInter C.countable_toSet fun _ _ ↦ Metric.isOpen_ball.measurableSet
        have h3 : MeasurableSet {z | ∀ u ∈ U \ C, z ∉ Metric.ball u R} := by
          have : {z | ∀ u ∈ U \ C, z ∉ Metric.ball u R} = ⋂ u ∈ U \ C, (Metric.ball u R)ᶜ := by
            ext z; simp
          rw [this]
          exact MeasurableSet.biInter (U \ C).countable_toSet fun _ _ ↦
            Metric.isOpen_ball.measurableSet.compl
        exact h1.inter (h2.inter h3)
      have hreg_disj : (Cs : Set _).PairwiseDisjoint reg := by
        intro C₁ hC₁ C₂ hC₂ hne
        change Disjoint (reg C₁) (reg C₂)
        rw [Set.disjoint_left]
        rintro z ⟨_, h1in, h1out⟩ ⟨_, h2in, h2out⟩
        have hsub1 : C₁ ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hC₁).1
        have hsub2 : C₂ ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hC₂).1
        apply hne
        ext u
        constructor
        · intro hu1
          by_contra hu2
          exact h2out u (Finset.mem_sdiff.mpr ⟨hsub1 hu1, hu2⟩) (h1in u hu1)
        · intro hu2
          by_contra hu1
          exact h1out u (Finset.mem_sdiff.mpr ⟨hsub2 hu2, hu1⟩) (h2in u hu2)
      have hreg_union : ⋃ C ∈ Cs, reg C = SU := by
        ext z
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨C, _, hz⟩; exact hz.1
        · intro hz
          let Cz := U.filter fun u ↦ z ∈ Metric.ball u R
          have hCz_ne : Cz.Nonempty := by
            rcases Set.mem_iUnion₂.mp hz with ⟨u, hu, hzu⟩
            exact ⟨u, Finset.mem_filter.mpr ⟨hu, hzu⟩⟩
          have hCz_mem : Cz ∈ Cs :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hCz_ne⟩
          refine ⟨Cz, hCz_mem, hz, fun u hu ↦ (Finset.mem_filter.mp hu).2, fun u hu ↦ ?_⟩
          have huU := (Finset.mem_sdiff.mp hu).1
          have hunot := (Finset.mem_sdiff.mp hu).2
          simpa [Cz, huU] using hunot
      have hsum_reg : ∑ C ∈ Cs, volume (reg C) = volume SU := by
        rw [← hreg_union, measure_biUnion_finset hreg_disj fun C _ ↦ hreg_meas C]
      let w₁ : Cs → ℝ≥0∞ := fun C ↦ volume (reg C.val) / volume SU
      have hw₁_sum : ∑ C : Cs, w₁ C = 1 := by
        dsimp only [w₁]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_coe_sort Cs (fun C ↦ volume (reg C)), hsum_reg,
          ENNReal.mul_inv_cancel hSU_pos.ne' hSU_lt_top.ne]
      let D₁ : PMF Cs := ⟨w₁, hw₁_sum ▸ hasSum_fintype w₁⟩
      have hrem_card : ∀ C : Cs, (U \ C.val).card ≤ m := fun C ↦ by
        have hsub : C.val ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp C.property).1
        have hne : C.val.Nonempty := (Finset.mem_filter.mp C.property).2
        have hpos : 1 ≤ C.val.card := Finset.card_pos.mpr hne
        have hsplit := Finset.card_sdiff_add_card_eq_card hsub
        omega
      let Drem : ∀ C : Cs, PMF (Finpartition (U \ C.val)) :=
        fun C ↦ (ih (U \ C.val) (hrem_card C)).choose
      have hDrem_diam : ∀ C : Cs, ∀ Q ∈ (Drem C).support,
          ∀ A ∈ Q.parts, ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ 2 * R :=
        fun C ↦ (ih (U \ C.val) (hrem_card C)).choose_spec.1
      have hDrem_prob : ∀ C : Cs, ∀ u ∈ U \ C.val, ∀ v ∈ U \ C.val,
          (volume (Metric.ball u R ∩ Metric.ball v R)).toReal /
            (volume (Metric.ball u R ∪ Metric.ball v R)).toReal ≤
          ((Drem C).toOuterMeasure {Q | ∃ A ∈ Q.parts, u ∈ A ∧ v ∈ A}).toReal :=
        fun C ↦ (ih (U \ C.val) (hrem_card C)).choose_spec.2
      let D : PMF (Finpartition U) := D₁.bind fun C ↦
        PMF.map (insertPart (Finset.mem_powerset.mp (Finset.mem_filter.mp C.property).1)
          (Finset.mem_filter.mp C.property).2) (Drem C)
      refine ⟨D, ?_, ?_⟩
      · -- Diameter bound `≤ 2 * R` on `D.support`.
        intro P hP A hA u hu v hv
        rw [PMF.mem_support_bind_iff] at hP
        obtain ⟨C, hC_supp, hP_map⟩ := hP
        rw [PMF.mem_support_map_iff] at hP_map
        obtain ⟨Q, hQ_supp, rfl⟩ := hP_map
        simp only [insertPart, Finset.mem_insert] at hA
        rcases hA with rfl | hAQ
        · have hw_ne0 : volume (reg C.val) / volume SU ≠ 0 := hC_supp
          have hvol_ne0 : volume (reg C.val) ≠ 0 := by
            intro h0; exact hw_ne0 (by simp [h0])
          have hne_reg : (reg C.val).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            exact hvol_ne0 (by simp [hempty])
          obtain ⟨z, _, hzin, _⟩ := hne_reg
          have hdu : dist u z < R := by rw [dist_comm]; exact hzin u hu
          have hdv : dist z v < R := hzin v hv
          linarith [dist_triangle u z v]
        · exact hDrem_diam C Q hQ_supp A hAQ u hu v hv
      · -- Co-clustering lower bound `Vol(B_u ∩ B_v) / Vol(B_u ∪ B_v)`.
        intro u hu v hv
        let E : Set (Finpartition U) := {P | ∃ A ∈ P.parts, u ∈ A ∧ v ∈ A}
        let p_uv : ℝ := (volume (Metric.ball u R ∩ Metric.ball v R)).toReal /
          (volume (Metric.ball u R ∪ Metric.ball v R)).toReal
        have hBu_sub : Metric.ball u R ⊆ SU := fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨u, hu, hz⟩
        have hBv_sub : Metric.ball v R ⊆ SU := fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨v, hv, hz⟩
        have hBuv_sub : Metric.ball u R ∪ Metric.ball v R ⊆ SU := Set.union_subset hBu_sub hBv_sub
        -- Expand `D.toOuterMeasure E` by `PMF.toOuterMeasure_bind_apply` (or finite `tsum`).
        have hbind_eq : D.toOuterMeasure E =
            ∑ C : Cs, w₁ C * ((Drem C).toOuterMeasure
              {Q | ∃ A ∈ (insertPart (Finset.mem_powerset.mp (Finset.mem_filter.mp C.property).1)
                (Finset.mem_filter.mp C.property).2 Q).parts, u ∈ A ∧ v ∈ A}) := by
          rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          congr 1
          rw [PMF.toOuterMeasure_map_apply]
          rfl
        -- Split `Cs` into `Cs_both = {C | u ∈ C ∧ v ∈ C}` and `Cs_neither = {C | u ∉ C ∧ v ∉ C}`.
        let Cs_both : Finset Cs := Finset.univ.filter fun C : Cs ↦ u ∈ C.val ∧ v ∈ C.val
        let Cs_neither : Finset Cs := Finset.univ.filter fun C : Cs ↦ u ∉ C.val ∧ v ∉ C.val
        have hdisj_Cs : Disjoint Cs_both Cs_neither :=
          Finset.disjoint_left.mpr fun C h1 h2 ↦
            (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        have hpmf_univ : ∀ (C : Cs), (Drem C).toOuterMeasure Set.univ = 1 := fun C ↦ by
          rw [PMF.toOuterMeasure_apply]
          simp only [Set.indicator_univ]
          exact (Drem C).tsum_coe
        have hpmf_le_one : ∀ (C : Cs) (s : Set (Finpartition (U \ C.val))),
            (Drem C).toOuterMeasure s ≤ 1 := fun C s ↦
          ((Drem C).toOuterMeasure.mono (Set.subset_univ s)).trans_eq (hpmf_univ C)
        have hterm_both : ∀ C ∈ Cs_both,
            (w₁ C).toReal ≤ (w₁ C * ((Drem C).toOuterMeasure
              {Q | ∃ A ∈ (insertPart (Finset.mem_powerset.mp (Finset.mem_filter.mp C.property).1)
                (Finset.mem_filter.mp C.property).2 Q).parts, u ∈ A ∧ v ∈ A})).toReal := by
          intro C hC
          have ⟨huC, hvC⟩ := (Finset.mem_filter.mp hC).2
          have huniv : {Q : Finpartition (U \ C.val) | ∃ A ∈ (insertPart
              (Finset.mem_powerset.mp (Finset.mem_filter.mp C.property).1)
              (Finset.mem_filter.mp C.property).2 Q).parts, u ∈ A ∧ v ∈ A} = Set.univ := by
            ext Q
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, insertPart]
            exact ⟨C.val, Finset.mem_insert_self _ _, huC, hvC⟩
          rw [huniv, hpmf_univ C, mul_one]
        have hterm_neither : ∀ C ∈ Cs_neither,
            (w₁ C).toReal * p_uv ≤ (w₁ C * ((Drem C).toOuterMeasure
              {Q | ∃ A ∈ (insertPart (Finset.mem_powerset.mp (Finset.mem_filter.mp C.property).1)
                (Finset.mem_filter.mp C.property).2 Q).parts, u ∈ A ∧ v ∈ A})).toReal := by
          intro C hC
          have ⟨huC, hvC⟩ := (Finset.mem_filter.mp hC).2
          have hsub_ev : {Q : Finpartition (U \ C.val) | ∃ A ∈ Q.parts, u ∈ A ∧ v ∈ A} ⊆
              {Q : Finpartition (U \ C.val) | ∃ A ∈ (insertPart
                (Finset.mem_powerset.mp (Finset.mem_filter.mp C.property).1)
                (Finset.mem_filter.mp C.property).2 Q).parts, u ∈ A ∧ v ∈ A} := by
            rintro Q ⟨A, hA, huA, hvA⟩
            exact ⟨A, Finset.mem_insert_of_mem hA, huA, hvA⟩
          have hmono := (Drem C).toOuterMeasure.mono hsub_ev
          rw [ENNReal.toReal_mul]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact (hDrem_prob C u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)
            v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)).trans
              (ENNReal.toReal_mono (ne_of_lt ((hpmf_le_one C _).trans_lt ENNReal.one_lt_top)) hmono)
        -- Evaluate sums of `w₁` over `Cs_both` and `Cs_neither` via volumes.
        have hboth_union : ⋃ C ∈ Cs_both.image Subtype.val, reg C =
            Metric.ball u R ∩ Metric.ball v R := by
          ext z
          simp only [Set.mem_iUnion, Finset.mem_image, Cs_both, Finset.mem_filter, Finset.mem_univ,
            true_and, exists_prop, Set.mem_inter_iff]
          constructor
          · rintro ⟨C, ⟨⟨C', ⟨huC, hvC⟩, rfl⟩, _, hzin, _⟩⟩
            exact ⟨hzin u huC, hzin v hvC⟩
          · rintro ⟨hzu, hzv⟩
            have hzSU : z ∈ SU := hBu_sub hzu
            rw [← hreg_union] at hzSU
            rcases Set.mem_iUnion₂.mp hzSU with ⟨C, hC, hzC⟩
            have huC : u ∈ C := by
              by_contra hnot
              exact hzC.2.2 u (Finset.mem_sdiff.mpr ⟨hu, hnot⟩) hzu
            have hvC : v ∈ C := by
              by_contra hnot
              exact hzC.2.2 v (Finset.mem_sdiff.mpr ⟨hv, hnot⟩) hzv
            exact ⟨C, ⟨⟨C, hC⟩, ⟨huC, hvC⟩, rfl⟩, hzC⟩
        have hneither_union : ⋃ C ∈ Cs_neither.image Subtype.val, reg C =
            SU \ (Metric.ball u R ∪ Metric.ball v R) := by
          ext z
          simp only [Set.mem_iUnion, Finset.mem_image, Cs_neither, Finset.mem_filter,
            Finset.mem_univ, true_and, exists_prop, Set.mem_sdiff, Set.mem_union, not_or]
          constructor
          · rintro ⟨C, ⟨⟨C', ⟨huC, hvC⟩, rfl⟩, hzSU, _, hzout⟩⟩
            exact ⟨hzSU, hzout u (Finset.mem_sdiff.mpr ⟨hu, huC⟩),
              hzout v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)⟩
          · rintro ⟨hzSU, hnu, hnv⟩
            have hzSU' := hzSU
            rw [← hreg_union] at hzSU'
            rcases Set.mem_iUnion₂.mp hzSU' with ⟨C, hC, hzC⟩
            have huC : u ∉ C := fun h ↦ hnu (hzC.2.1 u h)
            have hvC : v ∉ C := fun h ↦ hnv (hzC.2.1 v h)
            exact ⟨C, ⟨⟨C, hC⟩, ⟨huC, hvC⟩, rfl⟩, hzC⟩
        have hreg_le_SU : ∀ C : Cs, volume (reg C.val) ≤ volume SU := fun C ↦
          measure_mono fun _ (hz : _ ∈ reg C.val) ↦ hz.1
        have hsum_both : ∑ C ∈ Cs_both, (w₁ C).toReal =
            (volume (Metric.ball u R ∩ Metric.ball v R)).toReal / (volume SU).toReal := by
          have hdisj' : ((Cs_both.image Subtype.val : Finset _) : Set _).PairwiseDisjoint reg :=
            hreg_disj.subset fun C hC ↦ by
              rcases Finset.mem_image.mp hC with ⟨C', _, rfl⟩; exact C'.property
          have hvol_sum : ∑ C ∈ Cs_both, volume (reg C.val) =
              volume (Metric.ball u R ∩ Metric.ball v R) := by
            rw [← hboth_union, measure_biUnion_finset hdisj' fun C _ ↦ hreg_meas C,
              Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
          have hfin : ∀ C ∈ Cs_both, w₁ C ≠ ⊤ := fun C _ ↦
            ENNReal.div_ne_top ((hreg_le_SU C).trans_lt hSU_lt_top).ne hSU_pos.ne'
          rw [← ENNReal.toReal_sum hfin]
          dsimp only [w₁]
          have hsum_div : ∑ C ∈ Cs_both, volume (reg C.val) / volume SU =
              (∑ C ∈ Cs_both, volume (reg C.val)) / volume SU := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul]
          rw [hsum_div, hvol_sum, ENNReal.toReal_div]
        have hsum_neither : ∑ C ∈ Cs_neither, (w₁ C).toReal =
            1 - (volume (Metric.ball u R ∪ Metric.ball v R)).toReal / (volume SU).toReal := by
          have hdisj' : ((Cs_neither.image Subtype.val : Finset _) : Set _).PairwiseDisjoint reg :=
            hreg_disj.subset fun C hC ↦ by
              rcases Finset.mem_image.mp hC with ⟨C', _, rfl⟩; exact C'.property
          have hvol_sum : ∑ C ∈ Cs_neither, volume (reg C.val) =
              volume (SU \ (Metric.ball u R ∪ Metric.ball v R)) := by
            rw [← hneither_union, measure_biUnion_finset hdisj' fun C _ ↦ hreg_meas C,
              Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
          have hfin : ∀ C ∈ Cs_neither, w₁ C ≠ ⊤ := fun C _ ↦
            ENNReal.div_ne_top ((hreg_le_SU C).trans_lt hSU_lt_top).ne hSU_pos.ne'
          rw [← ENNReal.toReal_sum hfin]
          dsimp only [w₁]
          have hsum_div : ∑ C ∈ Cs_neither, volume (reg C.val) / volume SU =
              (∑ C ∈ Cs_neither, volume (reg C.val)) / volume SU := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul]
          rw [hsum_div, hvol_sum, ENNReal.toReal_div]
          have hBuv_meas : MeasurableSet (Metric.ball u R ∪ Metric.ball v R) :=
            (Metric.isOpen_ball.union Metric.isOpen_ball).measurableSet
          have hBuv_lt : volume (Metric.ball u R ∪ Metric.ball v R) < ⊤ :=
            (measure_mono hBuv_sub).trans_lt hSU_lt_top
          have hdiff := measure_sdiff hBuv_sub hBuv_meas.nullMeasurableSet hBuv_lt.ne
          rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hBuv_sub) hSU_lt_top.ne, sub_div,
            div_self (ENNReal.toReal_pos hSU_pos.ne' hSU_lt_top.ne).ne']
        -- Combine using the telescoping identity `I/S + (1 - B/S) * (I/B) = I/B`!
        have hBuv_pos : 0 < (volume (Metric.ball u R ∪ Metric.ball v R)).toReal :=
          ENNReal.toReal_pos
            ((Metric.measure_ball_pos volume u hR).trans_le
              (measure_mono Set.subset_union_left)).ne'
            ((measure_mono hBuv_sub).trans_lt hSU_lt_top).ne
        have hSU_rpos : 0 < (volume SU).toReal := ENNReal.toReal_pos hSU_pos.ne' hSU_lt_top.ne
        have hD_sum : (D.toOuterMeasure E).toReal =
            ∑ C : Cs, (w₁ C * ((Drem C).toOuterMeasure
              {Q | ∃ A ∈ (insertPart (Finset.mem_powerset.mp (Finset.mem_filter.mp C.property).1)
                (Finset.mem_filter.mp C.property).2 Q).parts, u ∈ A ∧ v ∈ A})).toReal := by
          rw [hbind_eq, ENNReal.toReal_sum]
          intro C _
          exact ENNReal.mul_ne_top
            (ENNReal.div_ne_top ((hreg_le_SU C).trans_lt hSU_lt_top).ne hSU_pos.ne')
            (ne_of_lt ((hpmf_le_one C _).trans_lt ENNReal.one_lt_top))
        rw [hD_sum]
        calc
          p_uv = (volume (Metric.ball u R ∩ Metric.ball v R)).toReal / (volume SU).toReal +
              (1 - (volume (Metric.ball u R ∪ Metric.ball v R)).toReal / (volume SU).toReal) *
                p_uv := by
            dsimp only [p_uv]; field_simp [hBuv_pos.ne', hSU_rpos.ne']; ring
          _ = (∑ C ∈ Cs_both, (w₁ C).toReal) + (∑ C ∈ Cs_neither, (w₁ C).toReal) * p_uv := by
            rw [hsum_both, hsum_neither]
          _ = (∑ C ∈ Cs_both, (w₁ C).toReal) + ∑ C ∈ Cs_neither, (w₁ C).toReal * p_uv := by
            rw [Finset.sum_mul]
          _ ≤ (∑ C ∈ Cs_both, (w₁ C * _).toReal) + ∑ C ∈ Cs_neither, (w₁ C * _).toReal :=
            add_le_add (Finset.sum_le_sum hterm_both) (Finset.sum_le_sum hterm_neither)
          _ = ∑ C ∈ Cs_both ∪ Cs_neither, (w₁ C * _).toReal :=
            (Finset.sum_union hdisj_Cs).symm
          _ ≤ ∑ C : Cs, (w₁ C * _).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
      subst hU0
      refine ⟨PMF.pure (Finpartition.empty (Finset (EuclideanSpace ℝ (Fin k)))), ?_, ?_⟩
      · intro P hP C hC
        rw [PMF.mem_support_pure_iff] at hP
        subst hP
        simp at hC
      · intro u hu; exact (Finset.notMem_empty u hu).elim

/-- **Euclidean Ball-Carving Decomposition** pulled back along any map `f : X → ℝ^k` (`k ≥ 4`):
For any finite type `X`, `R > 0`, and `f : X → EuclideanSpace ℝ (Fin k)`, there exists a
distribution `D` over `Finpartition (Finset.univ : Finset X)` such that:
1. Every cluster in `D.support` has `f`-image of Euclidean diameter `≤ 2 R`;
2. Every pair `x, y : X` with `dist (f x) (f y) / (2 R) ≤ 1 / 4` satisfies
   `exp (-26 √k a - 2 k a²) ≤ samePartProb D x y` where `a = dist (f x) (f y) / (2 R)`. -/
theorem exists_l2_ball_carving_decomp {X : Type*} [DecidableEq X] [Fintype X]
    {k : ℕ} (hk : 4 ≤ k) (f : X → EuclideanSpace ℝ (Fin k)) {R : ℝ} (hR : 0 < R) :
    ∃ D : PMF (Finpartition (Finset.univ : Finset X)),
      (∀ P ∈ D.support, ∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) ≤ 2 * R) ∧
      (∀ x y : X, dist (f x) (f y) / (2 * R) ≤ 1 / 4 →
        Real.exp (-26 * Real.sqrt (k : ℝ) * (dist (f x) (f y) / (2 * R)) -
            2 * (k : ℝ) * (dist (f x) (f y) / (2 * R)) ^ 2) ≤
          samePartProb D x y) := by
  classical
  let U : Finset (EuclideanSpace ℝ (Fin k)) := Finset.univ.image f
  obtain ⟨DU, hDU_diam, hDU_prob⟩ := exists_ball_carving_finset R hR U.card U le_rfl
  let D : PMF (Finpartition (Finset.univ : Finset X)) := PMF.map (pullbackFinpartition f) DU
  refine ⟨D, ?_, ?_⟩
  · intro P hP A hA x hx y hy
    rw [PMF.mem_support_map_iff] at hP
    obtain ⟨Q, hQ, rfl⟩ := hP
    rcases Finset.mem_image.mp hA with ⟨C, hC, rfl⟩
    exact hDU_diam Q hQ C hC (f x) (Finset.mem_filter.mp hx).2 (f y) (Finset.mem_filter.mp hy).2
  · intro x y ha
    have h1 := euclidean_ball_inter_div_union_ge hk (f x) (f y) hR ha
    have h2 := hDU_prob (f x) (Finset.mem_image_of_mem f (Finset.mem_univ x))
      (f y) (Finset.mem_image_of_mem f (Finset.mem_univ y))
    have hEq : samePartProb D x y =
        (DU.toOuterMeasure {Q | ∃ C ∈ Q.parts, f x ∈ C ∧ f y ∈ C}).toReal := by
      rw [samePartProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
      congr 2
      ext Q
      exact samePart_pullbackFinpartition f Q x y
    rw [hEq]
    exact h1.trans h2

end BallCarvingDecomp

end Papers.arxiv_2608_08706
