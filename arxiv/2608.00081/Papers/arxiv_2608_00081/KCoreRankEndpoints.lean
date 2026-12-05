module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# K-Rank Endpoint Certificates (`arXiv:2608.00081v1`)

This module proves the scalar endpoint boundary inequality `kRank_endpoint_lt` for Alexey
Yashunsky and Dmitrii Tabalin, *Value distributions for read-once polynomials on finite fields*
(`arXiv:2608.00081v1`), under standard Lean axioms, and is re-exported by
`Papers.«arxiv-2608.00081».KCoreRank`.

## Main Declarations

* `kRank_endpoint_lt`: uniform boundary inequality `ξ₀ * (1 - 1 / ξ₀) ^ k < lam * (1 - φ₀)` for
  `4 ≤ k` and `1 ≤ lam < k / 2`.

## Source Correspondence

* `app:rank`, `eq:rank-boundary-target` (`all_q_standalone.tex:1221-1228, 1755-1871`):
  `kRank_endpoint_lt`.
-/

public section

namespace Papers.arxiv_2608_00081

/-! ## K-rank endpoint certificates (Appendix B) -/

private lemma nonneg_of_deriv_nonneg_Ici (g g' : ℝ → ℝ) (hg0 : g 0 = 0)
    (hderiv : ∀ x ≥ 0, HasDerivAt g (g' x) x) (hpos : ∀ x ≥ 0, 0 ≤ g' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy ↦ hpos y (interior_subset hy))
  have h0 : g 0 ≤ g x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  linarith

private lemma rpow_sub_poly_step (α : ℝ) (hα : 0 ≤ α) (P P' : ℝ → ℝ)
    (hP0 : P 0 = 1) (hP_deriv : ∀ z : ℝ, HasDerivAt P (α * P' z) z)
    (hprev : ∀ z ≥ 0, P' z ≤ (1 + z) ^ (α - 1)) {x : ℝ} (hx : 0 ≤ x) :
    P x ≤ (1 + x) ^ α := by
  rw [← sub_nonneg]
  refine nonneg_of_deriv_nonneg_Ici (fun z ↦ (1 + z) ^ α - P z)
    (fun z ↦ α * ((1 + z) ^ (α - 1) - P' z)) (by simp [hP0])
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) hx
  · have h1 : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id z).const_add 1
    have hrp : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ α) (α * (1 + z) ^ (α - 1)) z :=
      ((Real.hasDerivAt_rpow_const (p := α) (Or.inl (by linarith))).comp z h1).congr_deriv
        (mul_one _)
    exact (hrp.fun_sub (hP_deriv z)).congr_deriv (by ring)
  · exact mul_nonneg hα (sub_nonneg.mpr (hprev z hz))

private lemma rpow_one_add_ge_taylor4 {α x : ℝ} (hα : 4 ≤ α) (hx : 0 ≤ x) :
    1 + α * x + α * (α - 1) / 2 * x ^ 2 + α * (α - 1) * (α - 2) / 6 * x ^ 3 +
        α * (α - 1) * (α - 2) * (α - 3) / 24 * x ^ 4 ≤ (1 + x) ^ α := by
  have h0 : ∀ β ≥ (0 : ℝ), ∀ y ≥ (0 : ℝ), 1 ≤ (1 + y) ^ β :=
    fun β hβ y hy ↦ Real.one_le_rpow (by linarith) hβ
  have h1 : ∀ β ≥ (1 : ℝ), ∀ y ≥ (0 : ℝ), 1 + β * y ≤ (1 + y) ^ β := fun β hβ y hy ↦
    rpow_sub_poly_step β (by linarith) (fun z ↦ 1 + β * z) (fun _ ↦ 1) (by ring)
      (fun z ↦ by simpa using ((hasDerivAt_id z).const_mul β).const_add 1)
      (fun z hz ↦ h0 (β - 1) (by linarith) z hz) hy
  have h2 : ∀ β ≥ (2 : ℝ), ∀ y ≥ (0 : ℝ),
      1 + β * y + β * (β - 1) / 2 * y ^ 2 ≤ (1 + y) ^ β := fun β hβ y hy ↦
    rpow_sub_poly_step β (by linarith) (fun z ↦ 1 + β * z + β * (β - 1) / 2 * z ^ 2)
      (fun z ↦ 1 + (β - 1) * z) (by ring)
      (fun z ↦ ((((hasDerivAt_id z).const_mul β).const_add 1).fun_add
        ((hasDerivAt_pow 2 z).const_mul (β * (β - 1) / 2))).congr_deriv (by ring))
      (fun z hz ↦ h1 (β - 1) (by linarith) z hz) hy
  have h3 : ∀ β ≥ (3 : ℝ), ∀ y ≥ (0 : ℝ),
      1 + β * y + β * (β - 1) / 2 * y ^ 2 + β * (β - 1) * (β - 2) / 6 * y ^ 3 ≤
        (1 + y) ^ β := fun β hβ y hy ↦
    rpow_sub_poly_step β (by linarith)
      (fun z ↦ 1 + β * z + β * (β - 1) / 2 * z ^ 2 + β * (β - 1) * (β - 2) / 6 * z ^ 3)
      (fun z ↦ 1 + (β - 1) * z + (β - 1) * (β - 2) / 2 * z ^ 2) (by ring)
      (fun z ↦ (((((hasDerivAt_id z).const_mul β).const_add 1).fun_add
        ((hasDerivAt_pow 2 z).const_mul (β * (β - 1) / 2))).fun_add
        ((hasDerivAt_pow 3 z).const_mul (β * (β - 1) * (β - 2) / 6))).congr_deriv (by ring))
      (fun z hz ↦ by convert h2 (β - 1) (by linarith) z hz using 1; ring) hy
  refine rpow_sub_poly_step α (by linarith)
    (fun z ↦ 1 + α * z + α * (α - 1) / 2 * z ^ 2 + α * (α - 1) * (α - 2) / 6 * z ^ 3 +
      α * (α - 1) * (α - 2) * (α - 3) / 24 * z ^ 4)
    (fun z ↦ 1 + (α - 1) * z + (α - 1) * (α - 2) / 2 * z ^ 2 +
      (α - 1) * (α - 2) * (α - 3) / 6 * z ^ 3) (by ring)
    (fun z ↦ ((((((hasDerivAt_id z).const_mul α).const_add 1).fun_add
      ((hasDerivAt_pow 2 z).const_mul (α * (α - 1) / 2))).fun_add
      ((hasDerivAt_pow 3 z).const_mul (α * (α - 1) * (α - 2) / 6))).fun_add
      ((hasDerivAt_pow 4 z).const_mul
        (α * (α - 1) * (α - 2) * (α - 3) / 24))).congr_deriv (by ring))
    (fun z hz ↦ by convert h3 (α - 1) (by linarith) z hz using 1; ring) hx

private lemma rpow_one_add_ge_taylor5 {α x : ℝ} (hα : 5 ≤ α) (hx : 0 ≤ x) :
    1 + α * x + α * (α - 1) / 2 * x ^ 2 + α * (α - 1) * (α - 2) / 6 * x ^ 3 +
        α * (α - 1) * (α - 2) * (α - 3) / 24 * x ^ 4 +
        α * (α - 1) * (α - 2) * (α - 3) * (α - 4) / 120 * x ^ 5 ≤ (1 + x) ^ α := by
  refine rpow_sub_poly_step α (by linarith)
    (fun z ↦ 1 + α * z + α * (α - 1) / 2 * z ^ 2 + α * (α - 1) * (α - 2) / 6 * z ^ 3 +
      α * (α - 1) * (α - 2) * (α - 3) / 24 * z ^ 4 +
      α * (α - 1) * (α - 2) * (α - 3) * (α - 4) / 120 * z ^ 5)
    (fun z ↦ 1 + (α - 1) * z + (α - 1) * (α - 2) / 2 * z ^ 2 +
      (α - 1) * (α - 2) * (α - 3) / 6 * z ^ 3 +
      (α - 1) * (α - 2) * (α - 3) * (α - 4) / 24 * z ^ 4) (by ring)
    (fun z ↦ (((((((hasDerivAt_id z).const_mul α).const_add 1).fun_add
      ((hasDerivAt_pow 2 z).const_mul (α * (α - 1) / 2))).fun_add
      ((hasDerivAt_pow 3 z).const_mul (α * (α - 1) * (α - 2) / 6))).fun_add
      ((hasDerivAt_pow 4 z).const_mul (α * (α - 1) * (α - 2) * (α - 3) / 24))).fun_add
      ((hasDerivAt_pow 5 z).const_mul
        (α * (α - 1) * (α - 2) * (α - 3) * (α - 4) / 120))).congr_deriv (by ring))
    (fun z hz ↦ by convert rpow_one_add_ge_taylor4 (α := α - 1) (by linarith) hz using 1; ring) hx

private lemma neg_log_one_sub_ge {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    z + z ^ 2 / 2 ≤ -Real.log (1 - z) := by
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x - x ^ 2 / 2
  have hderiv : ∀ x ∈ Set.Icc 0 z, HasDerivAt g (x ^ 2 / (1 - x)) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hlog : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y)) ((1 - x)⁻¹) x :=
      (hsub.log hx1.ne').neg.congr_deriv (by ring)
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    exact ((hlog.fun_sub (hasDerivAt_id x)).fun_sub hp).congr_deriv
      (by field_simp [hx1.ne']; ring)
  have hmono : MonotoneOn g (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx1 : 0 < 1 - x := by linarith [(interior_subset hx).2]
        positivity)
  have hg0 : g 0 ≤ g z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  simp only [g, sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hg0
  linarith

private lemma endpoint_cert_ge_sqrt_two {y : ℝ} (hy : Real.sqrt 2 ≤ y) :
    let u := Real.sqrt (2 * (y + 1))
    let R := 1 + 1 + (y - 1) * u
    R * (1 - 1 / R) ^ (2 * y ^ 2) < 1 - 1 / u := by
  intro u R
  have hy1 : 1 < y := by
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = 2 * (y + 1) := Real.sq_sqrt (by linarith)
  have hu_gt2 : 2 < u := by
    have h4 : 2 ^ 2 < u ^ 2 := by linarith
    nlinarith
  have hy_eq : y = (u ^ 2 - 2) / 2 := by linarith
  set kp := 2 * y ^ 2
  have hkp_eq : kp = (u ^ 2 - 2) ^ 2 / 2 := by dsimp [kp]; rw [hy_eq]; ring
  have hkp_ge4 : 4 ≤ kp := by
    have hsq : 2 ≤ y ^ 2 := by
      calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt zero_le_two).symm
        _ ≤ y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hy 2
    dsimp [kp]; linarith
  set D := u ^ 3 - 4 * u + 2
  have hden_pos : 0 < D := by dsimp [D]; nlinarith [sq_nonneg (u - 2)]
  have hR_eq : R = (D + 2) / 2 := by dsimp [R, D]; rw [hy_eq]; ring
  have hR_sub1 : R - 1 = D / 2 := by rw [hR_eq]; ring
  have hR1_pos : 0 < R - 1 := by rw [hR_sub1]; positivity
  have hR_pos : 0 < R := by linarith
  set x := 1 / (R - 1)
  have hx_eq : x = 2 / D := by dsimp [x]; rw [hR_sub1]; field_simp [hden_pos.ne']
  have hx_pos : 0 < x := by positivity
  have hquart_pos : 0 < u ^ 4 - 4 * u ^ 2 + 2 := by nlinarith
  have hu1_pos : 0 < u - 1 := by linarith
  suffices hU : R * u / (u - 1) < (1 + x) ^ kp by
    have hbase : 1 - 1 / R = (1 + x)⁻¹ := by
      dsimp [x]; field_simp [hR_pos.ne', hR1_pos.ne']; ring
    rw [hbase, Real.inv_rpow (by positivity)]
    have hrp_pos : 0 < (1 + x) ^ kp := Real.rpow_pos_of_pos (by positivity) kp
    rw [show R * ((1 + x) ^ kp)⁻¹ = R / (1 + x) ^ kp by ring, div_lt_iff₀ hrp_pos]
    have h1 : 1 - 1 / u = (u - 1) / u := by field_simp [hu_pos.ne']
    rw [h1]; rw [div_lt_iff₀ hu1_pos] at hU
    calc
      R < (u - 1) * (1 + x) ^ kp / u := (lt_div_iff₀ hu_pos).mpr (by linarith)
      _ = (u - 1) / u * (1 + x) ^ kp := by ring
  rcases le_or_gt 5 kp with hkp5 | hkp5
  · have htay := rpow_one_add_ge_taylor5 hkp5 hx_pos.le
    let w := u - 2
    have hw_pos : 0 < w := by dsimp [w]; linarith
    let P16 :=
      w ^ 16 + 38 * w ^ 15 + 611 * w ^ 14 + 5506 * w ^ 13 + 30832 * w ^ 12 +
        111930 * w ^ 11 + 266270 * w ^ 10 + 412516 * w ^ 9 + 423588 * w ^ 8 +
        360156 * w ^ 7 + 409976 * w ^ 6 + 493392 * w ^ 5 + 385232 * w ^ 4 +
        164016 * w ^ 3 + 34368 * w ^ 2 + 3776 * w + 512
    have hP16_pos : 0 < P16 := by dsimp [P16]; positivity
    have hpoly :
        120 * (u - 1) * D ^ 5 + 120 * (u - 1) * kp * 2 * D ^ 4 +
          60 * (u - 1) * kp * (kp - 1) * 4 * D ^ 3 +
          20 * (u - 1) * kp * (kp - 1) * (kp - 2) * 8 * D ^ 2 +
          5 * (u - 1) * kp * (kp - 1) * (kp - 2) * (kp - 3) * 16 * D +
          (u - 1) * kp * (kp - 1) * (kp - 2) * (kp - 3) * (kp - 4) * 32 -
          60 * (D + 2) * u * D ^ 5 =
        w * (u ^ 4 - 4 * u ^ 2 + 2) * P16 := by
      rw [hkp_eq]; dsimp only [D, P16, w]; ring
    have hdiff :
        (1 + kp * x + kp * (kp - 1) / 2 * x ^ 2 + kp * (kp - 1) * (kp - 2) / 6 * x ^ 3 +
            kp * (kp - 1) * (kp - 2) * (kp - 3) / 24 * x ^ 4 +
            kp * (kp - 1) * (kp - 2) * (kp - 3) * (kp - 4) / 120 * x ^ 5) -
          R * u / (u - 1) =
        w * (u ^ 4 - 4 * u ^ 2 + 2) * P16 / (120 * (u - 1) * D ^ 5) := by
      rw [hx_eq, hR_eq, ← hpoly]; field_simp [hu1_pos.ne', hden_pos.ne']; ring
    have hpos_rhs : 0 < w * (u ^ 4 - 4 * u ^ 2 + 2) * P16 / (120 * (u - 1) * D ^ 5) := by
      positivity
    linarith
  · have htay := rpow_one_add_ge_taylor4 hkp_ge4 hx_pos.le
    have hu_lt : u < 23 / 10 := by
      by_contra hge; push Not at hge
      have hsq1 : (23 / 10 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
      have hsq2 : (329 / 100 : ℝ) ^ 2 ≤ (u ^ 2 - 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [hkp_eq] at hkp5; linarith
    let ζ := (10 : ℝ) / 3 * (u - 2)
    have hζ0 : 0 < ζ := by dsimp [ζ]; linarith
    have hζ1 : 0 < 1 - ζ := by dsimp [ζ]; linarith
    have hu_ζ : u = 2 + 3 / 10 * ζ := by dsimp [ζ]; ring
    let P11 :=
      672 * (1 - ζ) ^ 11 + (41328 / 5) * ζ * (1 - ζ) ^ 10 +
        (229434 / 5) * ζ ^ 2 * (1 - ζ) ^ 9 + 151677 * ζ ^ 3 * (1 - ζ) ^ 8 +
        (207146862 / 625) * ζ ^ 4 * (1 - ζ) ^ 7 +
        (3138874749 / 6250) * ζ ^ 5 * (1 - ζ) ^ 6 +
        (10756413261 / 20000) * ζ ^ 6 * (1 - ζ) ^ 5 +
        (2031792649713 / 5000000) * ζ ^ 7 * (1 - ζ) ^ 4 +
        (2647690169319 / 12500000) * ζ ^ 8 * (1 - ζ) ^ 3 +
        (18078264722949 / 250000000) * ζ ^ 9 * (1 - ζ) ^ 2 +
        (144849864078153 / 10000000000) * ζ ^ 10 * (1 - ζ) +
        (128049353071077 / 100000000000) * ζ ^ 11
    have hP11_pos : 0 < P11 := by dsimp [P11]; positivity
    have hpoly :
        24 * (u - 1) * D ^ 4 + 24 * (u - 1) * kp * 2 * D ^ 3 +
          12 * (u - 1) * kp * (kp - 1) * 4 * D ^ 2 +
          4 * (u - 1) * kp * (kp - 1) * (kp - 2) * 8 * D +
          (u - 1) * kp * (kp - 1) * (kp - 2) * (kp - 3) * 16 -
          12 * (D + 2) * u * D ^ 4 =
        (u - 2) ^ 2 * (u ^ 4 - 4 * u ^ 2 + 2) * P11 := by
      rw [hkp_eq]; dsimp only [D, P11]; rw [hu_ζ]; ring
    have hdiff :
        (1 + kp * x + kp * (kp - 1) / 2 * x ^ 2 + kp * (kp - 1) * (kp - 2) / 6 * x ^ 3 +
            kp * (kp - 1) * (kp - 2) * (kp - 3) / 24 * x ^ 4) -
          R * u / (u - 1) =
        (u - 2) ^ 2 * (u ^ 4 - 4 * u ^ 2 + 2) * P11 / (24 * (u - 1) * D ^ 4) := by
      rw [hx_eq, hR_eq, ← hpoly]; field_simp [hu1_pos.ne', hden_pos.ne']; ring
    have hw_pos : 0 < u - 2 := by linarith
    have hpos_rhs :
        0 < (u - 2) ^ 2 * (u ^ 4 - 4 * u ^ 2 + 2) * P11 / (24 * (u - 1) * D ^ 4) := by
      positivity
    linarith

private lemma endpoint_cert_le_sqrt_two {y : ℝ} (hy1 : 1 < y) (hy2 : y ≤ Real.sqrt 2) :
    let ε := y ^ 2 / 2
    let u := Real.sqrt (2 * (y + 1) + (1 - ε) / (y - 1))
    let R := 1 + ε + (y - 1) * u
    R * (1 - ε / R) ^ (2 * y ^ 2 / ε) < 1 - 1 / u := by
  intro ε u R
  let a := y - 1
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha_lt : a < 5 / 12 := by
    have h17 : Real.sqrt 2 < 17 / 12 := by
      rw [show (17 / 12 : ℝ) = Real.sqrt ((17 / 12) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    dsimp [a]; linarith
  have hy_eq : y = a + 1 := by dsimp [a]; ring
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hexp : 2 * y ^ 2 / ε = (4 : ℝ) := by
    dsimp [ε]; field_simp [(by linarith : y ≠ 0)]; ring
  have harg : 2 * (y + 1) + (1 - ε) / (y - 1) = (3 * a ^ 2 + 6 * a + 1) / (2 * a) := by
    dsimp [ε, a]; rw [hy_eq]; field_simp [ha0.ne']; ring
  have hu_pos : 0 < u := by dsimp [u]; rw [harg]; exact Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = (3 * a ^ 2 + 6 * a + 1) / (2 * a) := by
    dsimp [u]; rw [harg]; exact Real.sq_sqrt (by positivity)
  have hu_quad : 2 * a * u ^ 2 = 3 * a ^ 2 + 6 * a + 1 := by rw [hu_sq]; field_simp [ha0.ne']
  let Z := 1 + a * u
  have hZ_pos : 0 < Z := by dsimp [Z]; positivity
  have hR_eq : R = Z + (a + 1) ^ 2 / 2 := by dsimp [R, Z, ε, a]; rw [hy_eq]; ring
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  let ζ := (12 : ℝ) / 5 * a
  have hζ0 : 0 < ζ := by dsimp [ζ]; positivity
  have hζ1 : 0 < 1 - ζ := by dsimp [ζ]; linarith
  have ha_ζ : a = 5 / 12 * ζ := by dsimp [ζ]; ring
  let Ca := 17 * a ^ 4 + 20 * a ^ 3 - 30 * a ^ 2 + 44 * a - 19
  let Da := -8 * a ^ 4 + 40 * a ^ 3 + 72 * a ^ 2 - 56 * a + 16
  let P6 := 867 * a ^ 6 + 178 * a ^ 5 - 2125 * a ^ 4 + 916 * a ^ 3 +
    1393 * a ^ 2 - 1462 * a + 361
  have hnegC_pos : 0 < -Ca := by
    have hbern : -Ca =
        19 * (1 - ζ) ^ 4 + (173 / 3) * ζ * (1 - ζ) ^ 3 +
          (1541 / 24) * ζ ^ 2 * (1 - ζ) ^ 2 + (12947 / 432) * ζ ^ 3 * (1 - ζ) +
          (81199 / 20736) * ζ ^ 4 := by dsimp only [Ca]; rw [ha_ζ]; ring
    rw [hbern]; positivity
  have hDa_pos : 0 < Da := by
    have hbern : Da =
        16 * (1 - ζ) ^ 4 + (122 / 3) * ζ * (1 - ζ) ^ 3 +
          (77 / 2) * ζ ^ 2 * (1 - ζ) ^ 2 + (4729 / 216) * ζ ^ 3 * (1 - ζ) +
          (20267 / 2592) * ζ ^ 4 := by dsimp only [Da]; rw [ha_ζ]; ring
    rw [hbern]; positivity
  have hP6_pos : 0 < P6 := by
    have hbern : P6 =
        361 * (1 - ζ) ^ 6 + (9341 / 6) * ζ * (1 - ζ) ^ 5 +
          (375985 / 144) * ζ ^ 2 * (1 - ζ) ^ 4 + (933965 / 432) * ζ ^ 3 * (1 - ζ) ^ 3 +
          (18851315 / 20736) * ζ ^ 4 * (1 - ζ) ^ 2 +
          (19962481 / 124416) * ζ ^ 5 * (1 - ζ) +
          (293977 / 110592) * ζ ^ 6 := by dsimp only [P6]; rw [ha_ζ]; ring
    rw [hbern]; positivity
  have hsq_diff : u ^ 2 * Ca ^ 2 - Da ^ 2 = (a + 1) ^ 4 * P6 / (2 * a) := by
    rw [hu_sq]; dsimp only [Ca, Da, P6]; field_simp [ha0.ne']; ring
  have hsq_gt : Da ^ 2 < (u * (-Ca)) ^ 2 := by
    have hpos_rhs : 0 < (a + 1) ^ 4 * P6 / (2 * a) := by positivity
    nlinarith [hsq_diff]
  have huC_gt_D : Da < u * (-Ca) := by
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 2; linarith
  let N := (u - 1) * R ^ 3 - u * Z ^ 4
  have hN_ident : 8 * N + (a + 1) ^ 2 * (u * Ca + Da) = 0 := by
    dsimp only [N, Ca, Da]; rw [hR_eq]; dsimp only [Z]
    linear_combination
      (11 + 12 * a - 18 * a ^ 2 - 12 * a ^ 3 + 3 * a ^ 4 +
        (-6 * a + 6 * a ^ 2 - 6 * a ^ 3 - 6 * a ^ 4) * u -
        12 * a ^ 2 * u ^ 2 - 4 * a ^ 3 * u ^ 3) * hu_quad
  have hN_pos : 0 < N := by
    have hsum_neg : u * Ca + Da < 0 := by linarith
    have hap1 : 0 < (a + 1) ^ 2 := by positivity
    nlinarith
  rw [hexp, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hbase : 1 - ε / R = Z / R := by
    have hε_eq : ε = (a + 1) ^ 2 / 2 := by dsimp [ε]; rw [hy_eq]
    rw [hR_eq, hε_eq]; field_simp [hR_pos.ne']; ring
  rw [hbase, div_pow]
  have hlhs : R * (Z ^ 4 / R ^ 4) = Z ^ 4 / R ^ 3 := by field_simp [hR_pos.ne']
  have hrhs : 1 - 1 / u = (u - 1) / u := by field_simp [hu_pos.ne']
  rw [hlhs, hrhs, div_lt_div_iff₀ (by positivity) hu_pos]
  dsimp only [N] at hN_pos; linarith

/-- Boundary inequality for the K-rank contradiction argument when `1 ≤ lam < k / 2`. -/
theorem kRank_endpoint_lt {k : ℕ} (hk : 4 ≤ k) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam_lt : lam < (k : ℝ) / 2) :
    let n := (k : ℝ) - 1
    let φ₀ := Real.sqrt ((Real.sqrt (lam * (k : ℝ) / 2) - lam) / (n - lam))
    let ξ₀ := lam + 1 + (n - lam) * φ₀
    ξ₀ * (1 - 1 / ξ₀) ^ k < lam * (1 - φ₀) := by
  intro n φ₀ ξ₀
  have hlam_pos : 0 < lam := by linarith
  have hk_ge4 : (4 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hn_sub_pos : 0 < n - lam := by dsimp [n]; linarith
  set y := Real.sqrt ((k : ℝ) / (2 * lam))
  have hy_sq : y ^ 2 = (k : ℝ) / (2 * lam) := Real.sq_sqrt (by positivity)
  have hy1 : 1 < y := by
    have hgt : 1 ^ 2 < y ^ 2 := by
      rw [hy_sq, one_pow, lt_div_iff₀ (by positivity)]; linarith
    nlinarith [Real.sqrt_nonneg ((k : ℝ) / (2 * lam))]
  set ε₀ := 1 / lam
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le1 : ε₀ ≤ 1 := div_le_one_of_le₀ hlam1 hlam_pos.le
  have hk_eq_ε₀ : 2 * y ^ 2 / ε₀ = (k : ℝ) := by
    dsimp [ε₀]; rw [hy_sq]; field_simp [hlam_pos.ne']
  have hε₀_le_half : ε₀ ≤ y ^ 2 / 2 := by
    have h4 : 4 ≤ 2 * y ^ 2 / ε₀ := by linarith
    rw [le_div_iff₀ hε₀_pos] at h4; linarith
  set ε_max := min (1 : ℝ) (y ^ 2 / 2)
  have hε₀_le_max : ε₀ ≤ ε_max := le_min hε₀_le1 hε₀_le_half
  have hεmax_le1 : ε_max ≤ 1 := min_le_left _ _
  let uFn : ℝ → ℝ := fun ε ↦ Real.sqrt (2 * (y + 1) + (1 - ε) / (y - 1))
  let RFn : ℝ → ℝ := fun ε ↦ 1 + ε + (y - 1) * uFn ε
  let LFn : ℝ → ℝ := fun ε ↦
    Real.log (RFn ε) + (2 * y ^ 2 / ε) * Real.log (1 - ε / RFn ε)
  have hu_gt2 : ∀ ε ∈ Set.Icc ε₀ ε_max, 2 < uFn ε := by
    intro ε hε
    have hε1 : ε ≤ 1 := hε.2.trans hεmax_le1
    have hnn : 0 ≤ (1 - ε) / (y - 1) := div_nonneg (by linarith) (by linarith)
    have hgt4 : 2 ^ 2 < 2 * (y + 1) + (1 - ε) / (y - 1) := by linarith
    have hu_nn : 0 ≤ uFn ε := Real.sqrt_nonneg _
    have hsq : (uFn ε) ^ 2 = 2 * (y + 1) + (1 - ε) / (y - 1) := Real.sq_sqrt (by linarith)
    nlinarith
  have hL_mono : LFn ε₀ ≤ LFn ε_max := by
    have hderiv : ∀ ε ∈ Set.Icc ε₀ ε_max, ∃ d : ℝ, HasDerivAt LFn d ε ∧ 0 ≤ d := by
      intro ε hε
      have hε_pos : 0 < ε := lt_of_lt_of_le hε₀_pos hε.1
      have hε1 : ε ≤ 1 := hε.2.trans hεmax_le1
      have hu2 : 2 < uFn ε := hu_gt2 ε hε
      have hu_pos : 0 < uFn ε := by linarith
      have hy_pos : 0 < y - 1 := by linarith
      have harg_pos : 0 < 2 * (y + 1) + (1 - ε) / (y - 1) := by
        have := div_nonneg (sub_nonneg.mpr hε1) hy_pos.le; linarith
      have hu_deriv : HasDerivAt uFn (-1 / (2 * (y - 1) * uFn ε)) ε := by
        have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (y + 1) + (1 - x) / (y - 1))
            (-1 / (y - 1)) ε := by
          have hs : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ε := by
            simpa using (hasDerivAt_const ε (1 : ℝ)).fun_sub (hasDerivAt_id ε)
          simpa [neg_div] using (hs.div_const (y - 1)).const_add (2 * (y + 1))
        refine (hlin.sqrt harg_pos.ne').congr_deriv ?_
        change (-1 / (y - 1)) / (2 * uFn ε) = -1 / (2 * (y - 1) * uFn ε)
        field_simp [hy_pos.ne', hu_pos.ne']
      let Rp := 1 - 1 / (2 * uFn ε)
      have hR_deriv : HasDerivAt RFn Rp ε := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 ε := by
          simpa using (hasDerivAt_id ε).const_add 1
        refine (h1.fun_add (hu_deriv.const_mul (y - 1))).congr_deriv ?_
        dsimp only [Rp]; field_simp [hy_pos.ne', hu_pos.ne']; ring
      have hRp_gt : 3 / 4 < Rp := by
        dsimp [Rp]
        have : 1 / (2 * uFn ε) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
        linarith
      have hR_gt_2ε : 2 * ε < RFn ε := by dsimp [RFn]; nlinarith
      have hR_pos : 0 < RFn ε := by linarith
      let z := ε / RFn ε
      have hz_pos : 0 < z := div_pos hε_pos hR_pos
      have hz_lt_half : z < 1 / 2 := by dsimp [z]; rw [div_lt_iff₀ hR_pos]; linarith
      have h1z_pos : 0 < 1 - z := by linarith
      have hz_deriv : HasDerivAt (fun x : ℝ ↦ 1 - x / RFn x)
          (-(1 - z * Rp) / RFn ε) ε := by
        have hq := (hasDerivAt_id ε).fun_div hR_deriv hR_pos.ne'
        refine ((hasDerivAt_const ε (1 : ℝ)).fun_sub hq).congr_deriv ?_
        simp only [id_eq]; dsimp only [z]; field_simp [hR_pos.ne']; ring
      have hlogz_deriv : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x / RFn x))
          (-(1 - z * Rp) / (RFn ε * (1 - z))) ε := by
        have hsub_ne : RFn ε - ε ≠ 0 := by linarith
        refine (hz_deriv.log h1z_pos.ne').congr_deriv ?_
        dsimp only [z]; field_simp [hR_pos.ne', hsub_ne]
      have hexp_deriv : HasDerivAt (fun x : ℝ ↦ 2 * y ^ 2 / x)
          (-2 * y ^ 2 / ε ^ 2) ε := by
        have hinv := ((hasDerivAt_id ε).inv hε_pos.ne').const_mul (2 * y ^ 2)
        simpa [div_eq_mul_inv, mul_comm, sq] using hinv
      have hL_d := (hR_deriv.log hR_pos.ne').fun_add (hexp_deriv.fun_mul hlogz_deriv)
      refine ⟨_, hL_d, ?_⟩
      have hlog_bound := neg_log_one_sub_ge hz_pos.le (by linarith)
      have hterm2_eq :
          (-2 * y ^ 2 / ε ^ 2) * Real.log (1 - ε / RFn ε) +
              (2 * y ^ 2 / ε) * (-(1 - z * Rp) / (RFn ε * (1 - z))) =
            (2 * y ^ 2 / ε ^ 2) * (-Real.log (1 - z) - z * (1 - z * Rp) / (1 - z)) := by
        dsimp only [z]; field_simp [hε_pos.ne', hR_pos.ne', h1z_pos.ne']; ring
      have hbrack : 0 ≤ -Real.log (1 - z) - z * (1 - z * Rp) / (1 - z) := by
        have hsub : 0 ≤ (z + z ^ 2 / 2) - z * (1 - z * Rp) / (1 - z) := by
          have heq : (z + z ^ 2 / 2) - z * (1 - z * Rp) / (1 - z) =
              z ^ 2 * (Rp - 1 / 2 - z / 2) / (1 - z) := by field_simp [h1z_pos.ne']; ring
          rw [heq]; exact div_nonneg (mul_nonneg (sq_nonneg z) (by linarith)) h1z_pos.le
        linarith
      rw [hterm2_eq]
      exact add_nonneg (div_nonneg (by linarith) hR_pos.le)
        (mul_nonneg (by positivity) hbrack)
    have hmono : MonotoneOn LFn (Set.Icc ε₀ ε_max) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := deriv LFn) (convex_Icc ε₀ ε_max)
        (fun x hx ↦ (hderiv x hx).choose_spec.1.continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          obtain ⟨d, hd, _⟩ := hderiv x (interior_subset hx)
          exact (hd.deriv ▸ hd).hasDerivWithinAt)
        (fun x hx ↦ by
          obtain ⟨d, hd, hd0⟩ := hderiv x (interior_subset hx)
          exact hd.deriv ▸ hd0)
    exact hmono ⟨le_rfl, hε₀_le_max⟩ ⟨hε₀_le_max, le_rfl⟩ hε₀_le_max
  have hu_anti : uFn ε_max ≤ uFn ε₀ := by
    refine Real.sqrt_le_sqrt ?_
    have hy_pos : 0 < y - 1 := by linarith
    have hdiv : (1 - ε_max) / (y - 1) ≤ (1 - ε₀) / (y - 1) :=
      div_le_div_of_nonneg_right (by linarith) hy_pos.le
    linarith
  have hcert_max :
      RFn ε_max * (1 - ε_max / RFn ε_max) ^ (2 * y ^ 2 / ε_max) < 1 - 1 / uFn ε_max := by
    rcases le_or_gt (Real.sqrt 2) y with hy_ge | hy_lt
    · have h2_le : 1 ≤ y ^ 2 / 2 := by
        have hsq : 2 ≤ y ^ 2 := by
          calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt zero_le_two).symm
            _ ≤ y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hy_ge 2
        linarith
      dsimp only [ε_max]
      rw [min_eq_left h2_le, div_one]
      simpa [RFn, uFn, sub_self, zero_div, add_zero] using endpoint_cert_ge_sqrt_two hy_ge
    · have h2_le : y ^ 2 / 2 ≤ 1 := by
        have hsq : y ^ 2 ≤ 2 := by
          calc y ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ (by linarith) hy_lt.le 2
            _ = 2 := Real.sq_sqrt zero_le_two
        linarith
      dsimp only [ε_max]
      rw [min_eq_right h2_le]
      exact endpoint_cert_le_sqrt_two hy1 hy_lt.le
  have hexp_L : ∀ ε ∈ Set.Icc ε₀ ε_max,
      Real.exp (LFn ε) = RFn ε * (1 - ε / RFn ε) ^ (2 * y ^ 2 / ε) := by
    intro ε hε
    have hε_pos : 0 < ε := lt_of_lt_of_le hε₀_pos hε.1
    have hε1 : ε ≤ 1 := hε.2.trans hεmax_le1
    have hu2 : 2 < uFn ε := hu_gt2 ε hε
    have hR_gt : 2 * ε < RFn ε := by dsimp [RFn]; nlinarith
    have hR_pos : 0 < RFn ε := by linarith
    have h1z_pos : 0 < 1 - ε / RFn ε := by rw [sub_pos, div_lt_iff₀ hR_pos]; linarith
    dsimp [LFn]
    rw [Real.exp_add, Real.exp_log hR_pos, Real.rpow_def_of_pos h1z_pos, mul_comm (Real.log _)]
  have hE0_lt :
      RFn ε₀ * (1 - ε₀ / RFn ε₀) ^ (2 * y ^ 2 / ε₀) < 1 - 1 / uFn ε₀ := by
    have hle := Real.exp_le_exp.mpr hL_mono
    rw [hexp_L ε₀ ⟨le_rfl, hε₀_le_max⟩, hexp_L ε_max ⟨hε₀_le_max, le_rfl⟩] at hle
    have hu_max_pos : 0 < uFn ε_max := lt_trans zero_lt_two (hu_gt2 ε_max ⟨hε₀_le_max, le_rfl⟩)
    have hrhs_le : 1 - 1 / uFn ε_max ≤ 1 - 1 / uFn ε₀ := by
      have := one_div_le_one_div_of_le hu_max_pos hu_anti; linarith
    linarith
  have hsq_lt : lam < Real.sqrt (lam * (k : ℝ) / 2) :=
    (Real.lt_sqrt hlam_pos.le).mpr (by nlinarith)
  have hφ₀_pos : 0 < φ₀ := Real.sqrt_pos.mpr (div_pos (by linarith) hn_sub_pos)
  have hu0_eq : uFn ε₀ = 1 / φ₀ := by
    have hsq_eq : (uFn ε₀) ^ 2 = (1 / φ₀) ^ 2 := by
      have hy_pos : 0 < y - 1 := by linarith
      have harg_pos : 0 ≤ 2 * (y + 1) + (1 - ε₀) / (y - 1) :=
        add_nonneg (by linarith) (div_nonneg (by linarith) hy_pos.le)
      dsimp only [uFn, φ₀]
      rw [Real.sq_sqrt harg_pos, div_pow, one_pow,
        Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hsq_lt.le) hn_sub_pos.le)]
      have hsqrt_eq : Real.sqrt (lam * (k : ℝ) / 2) = lam * y := by
        calc Real.sqrt (lam * (k : ℝ) / 2)
            = Real.sqrt (lam ^ 2 * ((k : ℝ) / (2 * lam))) := by
              congr 1; field_simp [hlam_pos.ne']
          _ = Real.sqrt (lam ^ 2) * y := Real.sqrt_mul (sq_nonneg lam) _
          _ = lam * y := by rw [Real.sqrt_sq hlam_pos.le]
      rw [hsqrt_eq]
      have hnum_eq : n - lam = lam * ((y - 1) * (2 * (y + 1) + (1 - ε₀) / (y - 1))) := by
        dsimp [n, ε₀]; field_simp [hy_pos.ne', hlam_pos.ne']
        have hk_lam : (k : ℝ) = 2 * lam * y ^ 2 := by rw [hy_sq]; field_simp [hlam_pos.ne']
        rw [hk_lam]; ring
      rw [hnum_eq]; field_simp [hy_pos.ne', hlam_pos.ne']
    have hu0_pos : 0 < uFn ε₀ := lt_trans zero_lt_two (hu_gt2 ε₀ ⟨le_rfl, hε₀_le_max⟩)
    exact (sq_eq_sq₀ hu0_pos.le (by positivity)).mp hsq_eq
  have hR0_eq : RFn ε₀ = ξ₀ / lam := by
    have hy_pos : 0 < y - 1 := by linarith
    have hnum_eq : n - lam = lam * ((y - 1) * (uFn ε₀) ^ 2) := by
      have harg_pos : 0 ≤ 2 * (y + 1) + (1 - ε₀) / (y - 1) :=
        add_nonneg (by linarith) (div_nonneg (by linarith) hy_pos.le)
      have hsq : (uFn ε₀) ^ 2 = 2 * (y + 1) + (1 - ε₀) / (y - 1) := Real.sq_sqrt harg_pos
      rw [hsq]; dsimp [n, ε₀]; field_simp [hy_pos.ne', hlam_pos.ne']
      have hk_lam : (k : ℝ) = 2 * lam * y ^ 2 := by rw [hy_sq]; field_simp [hlam_pos.ne']
      rw [hk_lam]; ring
    dsimp only [RFn, ξ₀]
    have hφ_u : φ₀ = 1 / uFn ε₀ := by rw [hu0_eq, one_div_one_div]
    rw [hφ_u, hnum_eq]
    have hε0_def : ε₀ = 1 / lam := rfl
    conv_lhs => rw [show 1 + ε₀ + (y - 1) * uFn ε₀ = 1 + 1 / lam + (y - 1) * uFn ε₀ by
      rw [← hε0_def]]
    have hu0_pos : 0 < uFn ε₀ := lt_trans zero_lt_two (hu_gt2 ε₀ ⟨le_rfl, hε₀_le_max⟩)
    field_simp [hlam_pos.ne', hu0_pos.ne']
  rw [hk_eq_ε₀, Real.rpow_natCast, hR0_eq, hu0_eq, one_div_one_div] at hE0_lt
  have hξ₀_pos : 0 < ξ₀ := by dsimp [ξ₀]; positivity
  have h1_sub : 1 - ε₀ / (ξ₀ / lam) = 1 - 1 / ξ₀ := by
    dsimp [ε₀]; field_simp [hlam_pos.ne', hξ₀_pos.ne']
  rw [h1_sub] at hE0_lt
  have hmul := mul_lt_mul_of_pos_left hE0_lt hlam_pos
  calc
    ξ₀ * (1 - 1 / ξ₀) ^ k = lam * (ξ₀ / lam * (1 - 1 / ξ₀) ^ k) := by field_simp [hlam_pos.ne']
    _ < lam * (1 - φ₀) := hmul

end Papers.arxiv_2608_00081

end
