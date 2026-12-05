module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28114.StandardFourPoint

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Erratum 4: Propagator Separation and Missing Channel Orderings

Formal refutation (`erratum_stdG4_channel_and_prop_ne`) of two issues in Section 3.1 of
`arXiv:2604.28114v1`:

1. **Internal propagator coincidence (`L687`)**: `(-p₁) +_⋆ (-p₂)` and `(-p₂) +_⋆ (-p₁)` have
   distinct Minkowski squares and Feynman propagators for every `λ ≠ 0`.
2. **Missing channel terms (`\label{DDSDSstandardS}`, `\label{DDSDSstandardT}`,
   `\label{DDSDSstandardU}`, `L490–493`, `L556–558`, `L620–622`)**: on a single explicit compactly
   supported Schwartz quadruple `(ψ₁, ψ₂, ψ₃, ψ₄)`, both `stdG4PaperChannelSmeared` and
   `stdG4PaperSmeared` fail `ψ₁ ↔ ψ₂` symmetry and disagree with the repaired `stdG4ChannelSmeared`
   and `stdG4Smeared`.
-/

public section

open MeasureTheory Complex Real Filter Set
open scoped BigOperators Real SchwartzMap InnerProductSpace

namespace Papers.arxiv_2604_28114

/-! ### 1. Integer witness table, compactly supported bumps, and Lipschitz bounds -/

private def ctrXInt : Fin 4 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0

private def ctrYInt : Fin 4 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1

private def ctrZInt : Fin 4 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => -1

private def cosQInt (k : ℤ) : ℤ :=
  if k = 0 then 1 else if k = 1 ∨ k = -1 then 0 else -1

private def sinQInt (k : ℤ) : ℤ :=
  if k = 1 then 1 else if k = -1 then -1 else 0

private def rotXInt (k x y : ℤ) : ℤ := cosQInt k * x + sinQInt k * y
private def rotYInt (k x y : ℤ) : ℤ := -sinQInt k * x + cosQInt k * y

private def threeXInt (a b d : Fin 4) : ℤ :=
  rotXInt (-(ctrZInt a + ctrZInt b)) (-ctrXInt d) (-ctrYInt d) +
  rotXInt (ctrZInt d - ctrZInt b) (-ctrXInt a) (-ctrYInt a) +
  rotXInt (ctrZInt d + ctrZInt a) (-ctrXInt b) (-ctrYInt b)

private def threeYInt (a b d : Fin 4) : ℤ :=
  rotYInt (-(ctrZInt a + ctrZInt b)) (-ctrXInt d) (-ctrYInt d) +
  rotYInt (ctrZInt d - ctrZInt b) (-ctrXInt a) (-ctrYInt a) +
  rotYInt (ctrZInt d + ctrZInt a) (-ctrXInt b) (-ctrYInt b)

private lemma hdec_nonhit_bool :
    ((List.finRange 4).all fun x ↦ (List.finRange 4).all fun y ↦
      (List.finRange 4).all fun w ↦ (List.finRange 4).all fun z ↦
        (decide (x = y) || decide (x = w) || decide (x = z) ||
         decide (y = w) || decide (y = z) || decide (w = z) ||
         (decide (x = 0) && decide (y = 2) && decide (w = 3) && decide (z = 1)) ||
         (decide (x = 1) && decide (y = 0) && decide (w = 2) && decide (z = 3)) ||
         (decide (x = 2) && decide (y = 3) && decide (w = 1) && decide (z = 0)) ||
         (decide (x = 3) && decide (y = 1) && decide (w = 0) && decide (z = 2)) ||
         decide (threeXInt x y z - ctrXInt w ≤ -2) ||
         decide (2 ≤ threeXInt x y z - ctrXInt w) ||
         decide (threeYInt x y z - ctrYInt w ≤ -2) ||
         decide (2 ≤ threeYInt x y z - ctrYInt w))) = true := by decide

noncomputable section

private def bumpSchwartz (c : Minkowski4) {r : ℝ} (hr : 0 < r) : 𝓢(Minkowski4, ℂ) :=
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private lemma bumpSchwartz_nonneg (c : Minkowski4) {r : ℝ} (hr : 0 < r) (x : Minkowski4) :
    0 ≤ (bumpSchwartz c hr x).re := by
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  change (((b x : ℝ) : ℂ)).re ≥ 0
  rw [Complex.ofReal_re]
  exact b.nonneg

private lemma bumpSchwartz_im (c : Minkowski4) {r : ℝ} (hr : 0 < r) (x : Minkowski4) :
    (bumpSchwartz c hr x).im = 0 := by
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  change (((b x : ℝ) : ℂ)).im = 0
  rw [Complex.ofReal_im]

private lemma bumpSchwartz_pos_of_norm_sub_lt (c : Minkowski4) {r : ℝ} (hr : 0 < r)
    {x : Minkowski4} (hx : ‖x - c‖ < r) : 0 < (bumpSchwartz c hr x).re := by
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  change 0 < (((b x : ℝ) : ℂ)).re
  rw [Complex.ofReal_re]
  exact b.pos_of_mem_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hx)

private lemma bumpSchwartz_eq_zero_of_le_norm_sub (c : Minkowski4) {r : ℝ} (hr : 0 < r)
    {x : Minkowski4} (hx : r ≤ ‖x - c‖) : bumpSchwartz c hr x = 0 := by
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  change ((b x : ℝ) : ℂ) = 0
  rw [b.zero_of_le_dist (by simpa [dist_eq_norm] using hx), Complex.ofReal_zero]

private lemma norm_lambdaRot_sub_lambdaRot_le (lam a b : ℝ) (u v : Minkowski4) :
    ‖lambdaRot lam a u - lambdaRot lam b v‖ ≤ ‖u - v‖ + |lam| * |a - b| * ‖v‖ := by
  rw [show lambdaRot lam a u - lambdaRot lam b v =
      lambdaRot lam a (u - v) + (lambdaRot lam a v - lambdaRot lam b v) by
    rw [map_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_lambdaRot]
  have hsq : ‖lambdaRot lam a v - lambdaRot lam b v‖ ^ 2 ≤ (|lam| * |a - b| * ‖v‖) ^ 2 := by
    let c := Real.cos (lam / 2 * a) - Real.cos (lam / 2 * b)
    let s := Real.sin (lam / 2 * a) - Real.sin (lam / 2 * b)
    have hc : |c| ≤ |lam| * |a - b| / 2 := by
      calc |c| ≤ |lam / 2 * a - lam / 2 * b| := Real.abs_cos_sub_cos_le _ _
        _ = |lam / 2 * (a - b)| := by ring_nf
        _ = |lam| / 2 * |a - b| := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = |lam| * |a - b| / 2 := by ring
    have hs : |s| ≤ |lam| * |a - b| / 2 := by
      calc |s| ≤ |lam / 2 * a - lam / 2 * b| := Real.abs_sin_sub_sin_le _ _
        _ = |lam / 2 * (a - b)| := by ring_nf
        _ = |lam| / 2 * |a - b| := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = |lam| * |a - b| / 2 := by ring
    have hcs : c ^ 2 + s ^ 2 ≤ (|lam| * |a - b|) ^ 2 := by
      have hc2 : c ^ 2 ≤ (|lam| * |a - b| / 2) ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
      have hs2 : s ^ 2 ≤ (|lam| * |a - b| / 2) ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
      calc c ^ 2 + s ^ 2 ≤ (|lam| * |a - b| / 2) ^ 2 + (|lam| * |a - b| / 2) ^ 2 :=
            add_le_add hc2 hs2
        _ = (|lam| * |a - b|) ^ 2 / 2 := by ring
        _ ≤ (|lam| * |a - b|) ^ 2 := half_le_self (sq_nonneg _)
    have hv : v 1 ^ 2 + v 2 ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      have h0 : 0 ≤ v 0 ^ 2 := sq_nonneg _
      have h3 : 0 ≤ v 3 ^ 2 := sq_nonneg _
      linarith
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    change (lambdaRot lam a v 0 - lambdaRot lam b v 0) ^ 2 +
        (lambdaRot lam a v 1 - lambdaRot lam b v 1) ^ 2 +
        (lambdaRot lam a v 2 - lambdaRot lam b v 2) ^ 2 +
        (lambdaRot lam a v 3 - lambdaRot lam b v 3) ^ 2 ≤ _
    simp only [lambdaRot_apply_zero, lambdaRot_apply_one, lambdaRot_apply_two,
      lambdaRot_apply_three, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, add_zero]
    have hrot : (Real.cos (lam / 2 * a) * v 1 + Real.sin (lam / 2 * a) * v 2 -
          (Real.cos (lam / 2 * b) * v 1 + Real.sin (lam / 2 * b) * v 2)) ^ 2 +
        (-Real.sin (lam / 2 * a) * v 1 + Real.cos (lam / 2 * a) * v 2 -
          (-Real.sin (lam / 2 * b) * v 1 + Real.cos (lam / 2 * b) * v 2)) ^ 2 =
        (c ^ 2 + s ^ 2) * (v 1 ^ 2 + v 2 ^ 2) := by
      dsimp only [c, s]; ring
    rw [hrot]
    calc (c ^ 2 + s ^ 2) * (v 1 ^ 2 + v 2 ^ 2) ≤ (|lam| * |a - b|) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul hcs hv (by positivity) (by positivity)
      _ = (|lam| * |a - b| * ‖v‖) ^ 2 := by ring
  exact add_le_add le_rfl ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)

private lemma norm_starAdd_sub_starAdd_le (lam : ℝ) (x x₀ y y₀ : Minkowski4) :
    ‖starAdd lam x y - starAdd lam x₀ y₀‖ ≤
      ‖x - x₀‖ * (1 + |lam| * ‖y₀‖) + ‖y - y₀‖ * (1 + |lam| * ‖x₀‖) := by
  rw [starAdd_def, starAdd_def, show lambdaRot lam (y 3) x + lambdaRot lam (-x 3) y -
      (lambdaRot lam (y₀ 3) x₀ + lambdaRot lam (-x₀ 3) y₀) =
      (lambdaRot lam (y 3) x - lambdaRot lam (y₀ 3) x₀) +
      (lambdaRot lam (-x 3) y - lambdaRot lam (-x₀ 3) y₀) by abel]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_lambdaRot_sub_lambdaRot_le lam (y 3) (y₀ 3) x x₀
  have h2 := norm_lambdaRot_sub_lambdaRot_le lam (-x 3) (-x₀ 3) y y₀
  have hx3 : |(-x 3) - (-x₀ 3)| ≤ ‖x - x₀‖ := by
    rw [show (-x 3) - (-x₀ 3) = -((x - x₀) 3) by rw [PiLp.sub_apply]; ring, abs_neg,
      ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - x₀) 3
  have hy3 : |y 3 - y₀ 3| ≤ ‖y - y₀‖ := by
    rw [show y 3 - y₀ 3 = (y - y₀) 3 by rw [PiLp.sub_apply], ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - y₀) 3
  have hb1 : |lam| * |y 3 - y₀ 3| * ‖x₀‖ ≤ ‖y - y₀‖ * (|lam| * ‖x₀‖) := by
    calc |lam| * |y 3 - y₀ 3| * ‖x₀‖ = |y 3 - y₀ 3| * (|lam| * ‖x₀‖) := by ring
      _ ≤ ‖y - y₀‖ * (|lam| * ‖x₀‖) := mul_le_mul_of_nonneg_right hy3 (by positivity)
  have hb2 : |lam| * |(-x 3) - (-x₀ 3)| * ‖y₀‖ ≤ ‖x - x₀‖ * (|lam| * ‖y₀‖) := by
    calc |lam| * |(-x 3) - (-x₀ 3)| * ‖y₀‖ = |(-x 3) - (-x₀ 3)| * (|lam| * ‖y₀‖) := by ring
      _ ≤ ‖x - x₀‖ * (|lam| * ‖y₀‖) := mul_le_mul_of_nonneg_right hx3 (by positivity)
  linarith

/-! ### 2. Witness centers, non-hit vanishing, and propagator separation -/

private def ctrVec (lam : ℝ) (i : Fin 4) : Minkowski4 :=
  WithLp.toLp 2 ![0, (ctrXInt i : ℝ), (ctrYInt i : ℝ), (ctrZInt i : ℝ) * (Real.pi / lam)]

private lemma ctrVec_apply_zero (lam : ℝ) (i : Fin 4) : ctrVec lam i 0 = 0 := rfl
private lemma ctrVec_apply_one (lam : ℝ) (i : Fin 4) : ctrVec lam i 1 = (ctrXInt i : ℝ) := rfl
private lemma ctrVec_apply_two (lam : ℝ) (i : Fin 4) : ctrVec lam i 2 = (ctrYInt i : ℝ) := rfl
private lemma ctrVec_apply_three (lam : ℝ) (i : Fin 4) :
    ctrVec lam i 3 = (ctrZInt i : ℝ) * (Real.pi / lam) := rfl

private lemma trig_int_pi_div_two {k : ℤ} (hk : -2 ≤ k ∧ k ≤ 2) :
    Real.cos ((k : ℝ) * (Real.pi / 2)) = (cosQInt k : ℝ) ∧
      Real.sin ((k : ℝ) * (Real.pi / 2)) = (sinQInt k : ℝ) := by
  rcases hk with ⟨h1, h2⟩
  have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  interval_cases k
  · simp [cosQInt, sinQInt, neg_mul, h2pi]
  · simp [cosQInt, sinQInt]
  · simp [cosQInt, sinQInt]
  · simp [cosQInt, sinQInt]
  · simp [cosQInt, sinQInt, h2pi]

private lemma ctrZInt_bounds (i : Fin 4) : -1 ≤ ctrZInt i ∧ ctrZInt i ≤ 1 := by
  fin_cases i <;> decide

private lemma starAdd_three_ctrVec_xy {lam : ℝ} (hlam : lam ≠ 0) (a b d : Fin 4) :
    (starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b))) 1 =
        (threeXInt a b d : ℝ) ∧
      (starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b))) 2 =
        (threeYInt a b d : ℝ) := by
  rw [← starAdd_assoc, starAdd_three_eq]
  have h01 : -2 ≤ -(ctrZInt a + ctrZInt b) ∧ -(ctrZInt a + ctrZInt b) ≤ 2 := by
    have ha := ctrZInt_bounds a; have hb := ctrZInt_bounds b; omega
  have h02 : -2 ≤ ctrZInt d - ctrZInt b ∧ ctrZInt d - ctrZInt b ≤ 2 := by
    have hd := ctrZInt_bounds d; have hb := ctrZInt_bounds b; omega
  have h03 : -2 ≤ ctrZInt d + ctrZInt a ∧ ctrZInt d + ctrZInt a ≤ 2 := by
    have hd := ctrZInt_bounds d; have ha := ctrZInt_bounds a; omega
  obtain ⟨hc1, hs1⟩ := trig_int_pi_div_two h01
  obtain ⟨hc2, hs2⟩ := trig_int_pi_div_two h02
  obtain ⟨hc3, hs3⟩ := trig_int_pi_div_two h03
  have ha1 : (-ctrVec lam a) 3 + (-ctrVec lam b) 3 =
      ((-(ctrZInt a + ctrZInt b) : ℤ) : ℝ) * (Real.pi / lam) := by
    simp only [PiLp.neg_apply, ctrVec_apply_three]; push_cast; ring
  have ha2 : -((-ctrVec lam d) 3) + (-ctrVec lam b) 3 =
      ((ctrZInt d - ctrZInt b : ℤ) : ℝ) * (Real.pi / lam) := by
    simp only [PiLp.neg_apply, ctrVec_apply_three]; push_cast; ring
  have ha3 : -((-ctrVec lam d) 3) - (-ctrVec lam a) 3 =
      ((ctrZInt d + ctrZInt a : ℤ) : ℝ) * (Real.pi / lam) := by
    simp only [PiLp.neg_apply, ctrVec_apply_three]; push_cast; ring
  have hmul : ∀ k : ℤ, lam / 2 * ((k : ℝ) * (Real.pi / lam)) = (k : ℝ) * (Real.pi / 2) :=
    fun k ↦ by field_simp [hlam]
  rw [ha1, ha2, ha3]
  constructor
  · simp only [PiLp.add_apply, lambdaRot_apply_one, PiLp.neg_apply, hmul, hc1, hc2, hc3,
      hs1, hs2, hs3, threeXInt, rotXInt, ctrVec_apply_one, ctrVec_apply_two]
    push_cast; ring
  · simp only [PiLp.add_apply, lambdaRot_apply_two, PiLp.neg_apply, hmul, hc1, hc2, hc3,
      hs1, hs2, hs3, threeYInt, rotYInt, ctrVec_apply_one, ctrVec_apply_two]
    push_cast; ring

private lemma ctrThree_nonhit_dist {lam : ℝ} (hlam : lam ≠ 0) (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn1 : (a, b, c, d) ≠ (0, 2, 3, 1)) (hn2 : (a, b, c, d) ≠ (1, 0, 2, 3))
    (hn3 : (a, b, c, d) ≠ (2, 3, 1, 0)) (hn4 : (a, b, c, d) ≠ (3, 1, 0, 2)) :
    2 ≤ ‖starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b)) -
      ctrVec lam c‖ := by
  have hdec : 2 ≤ |threeXInt a b d - ctrXInt c| ∨ 2 ≤ |threeYInt a b d - ctrYInt c| := by
    have hmem : ∀ z : Fin 4, z ∈ List.finRange 4 := fun z ↦ List.mem_finRange z
    have hb := hdec_nonhit_bool
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hdisj := hb a (hmem a) b (hmem b) c (hmem c) d (hmem d)
    rcases hdisj with
      ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact absurd h hab
    · exact absurd h hac
    · exact absurd h had
    · exact absurd h hbc
    · exact absurd h hbd
    · exact absurd h hcd
    · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact absurd rfl hn1
    · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact absurd rfl hn2
    · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact absurd rfl hn3
    · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact absurd rfl hn4
    · left; exact le_trans (by omega) (neg_le_abs _)
    · left; exact le_trans (by omega) (le_abs_self _)
    · right; exact le_trans (by omega) (neg_le_abs _)
    · right; exact le_trans (by omega) (le_abs_self _)
  obtain ⟨hx, hy⟩ := starAdd_three_ctrVec_xy hlam a b d
  rcases hdec with h | h
  · have hle : (2 : ℝ) ≤ |(threeXInt a b d - ctrXInt c : ℝ)| := by
      rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast h
    have hcomp : |(starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b)) -
        ctrVec lam c) 1| = |(threeXInt a b d - ctrXInt c : ℝ)| := by
      rw [PiLp.sub_apply, hx, ctrVec_apply_one]
    have hpt := PiLp.norm_apply_le
      (starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b)) -
        ctrVec lam c) 1
    rw [Real.norm_eq_abs] at hpt
    exact (hle.trans_eq hcomp.symm).trans hpt
  · have hle : (2 : ℝ) ≤ |(threeYInt a b d - ctrYInt c : ℝ)| := by
      rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast h
    have hcomp : |(starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b)) -
        ctrVec lam c) 2| = |(threeYInt a b d - ctrYInt c : ℝ)| := by
      rw [PiLp.sub_apply, hy, ctrVec_apply_two]
    have hpt := PiLp.norm_apply_le
      (starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b)) -
        ctrVec lam c) 2
    rw [Real.norm_eq_abs] at hpt
    exact (hle.trans_eq hcomp.symm).trans hpt

private lemma norm_ctrVec_le {lam : ℝ} (hlam : lam ≠ 0) (i : Fin 4) :
    |lam| * ‖ctrVec lam i‖ ≤ |lam| + Real.pi := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hnorm_le : ‖ctrVec lam i‖ ≤ 1 + Real.pi / |lam| := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    have hdiv : (Real.pi / lam) ^ 2 = (Real.pi / |lam|) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
    have hpos : 0 ≤ Real.pi / |lam| := div_nonneg hpi (abs_nonneg lam)
    fin_cases i
    · have hl : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 +
          ((1 : ℝ) * (Real.pi / lam)) ^ 2 ≤ (1 + Real.pi / |lam|) ^ 2 := by
        rw [one_mul, hdiv]; nlinarith
      simpa [ctrVec, ctrXInt, ctrYInt, ctrZInt] using hl
    · have hl : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 +
          ((0 : ℝ) * (Real.pi / lam)) ^ 2 ≤ (1 + Real.pi / |lam|) ^ 2 := by nlinarith
      simpa [ctrVec, ctrXInt, ctrYInt, ctrZInt] using hl
    · have hl : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 +
          ((0 : ℝ) * (Real.pi / lam)) ^ 2 ≤ (1 + Real.pi / |lam|) ^ 2 := by nlinarith
      simpa [ctrVec, ctrXInt, ctrYInt, ctrZInt] using hl
    · have hl : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 +
          ((-1 : ℝ) * (Real.pi / lam)) ^ 2 ≤ (1 + Real.pi / |lam|) ^ 2 := by
        rw [neg_one_mul, neg_sq, hdiv]; nlinarith
      simpa [ctrVec, ctrXInt, ctrYInt, ctrZInt] using hl
  have h1 := mul_le_mul_of_nonneg_left hnorm_le (abs_nonneg lam)
  rwa [mul_add, mul_one, mul_div_cancel₀ _ (abs_ne_zero.mpr hlam)] at h1

private lemma stdG4_pert_bound {lam : ℝ} (hlam : lam ≠ 0) {r : ℝ}
    (hr_eq : r = min 1 |lam| / (4096 * (1 + |lam|) ^ 2))
    (a b d : Fin 4) {p₁ p₂ p₄ : Minkowski4}
    (hp1 : ‖p₁ - ctrVec lam a‖ < r) (hp2 : ‖p₂ - ctrVec lam b‖ < r)
    (hp4 : ‖p₄ - ctrVec lam d‖ < r) :
    ‖starAdd lam (-p₁) (-p₂) - starAdd lam (-ctrVec lam a) (-ctrVec lam b)‖ < 1 / 64 ∧
    ‖starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂)) -
      starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b))‖ < 1 / 64 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have ha := norm_ctrVec_le hlam a
  have hb := norm_ctrVec_le hlam b
  have hd := norm_ctrVec_le hlam d
  have hr_pos : 0 < r := by
    rw [hr_eq]; exact div_pos (lt_min one_pos (abs_pos.mpr hlam)) (by positivity)
  have h12 : ‖starAdd lam (-p₁) (-p₂) - starAdd lam (-ctrVec lam a) (-ctrVec lam b)‖ <
      (10 + 2 * |lam|) * r := by
    have h := norm_starAdd_sub_starAdd_le lam (-p₁) (-ctrVec lam a) (-p₂) (-ctrVec lam b)
    have hn1 : ‖-p₁ - (-ctrVec lam a)‖ = ‖p₁ - ctrVec lam a‖ := by
      rw [show -p₁ - -ctrVec lam a = -(p₁ - ctrVec lam a) by abel, norm_neg]
    have hn2 : ‖-p₂ - (-ctrVec lam b)‖ = ‖p₂ - ctrVec lam b‖ := by
      rw [show -p₂ - -ctrVec lam b = -(p₂ - ctrVec lam b) by abel, norm_neg]
    rw [hn1, hn2, norm_neg, norm_neg] at h
    have hb1 : 1 + |lam| * ‖ctrVec lam b‖ < 5 + |lam| := by linarith
    have ha1 : 1 + |lam| * ‖ctrVec lam a‖ < 5 + |lam| := by linarith
    have ht1 : ‖p₁ - ctrVec lam a‖ * (1 + |lam| * ‖ctrVec lam b‖) < r * (5 + |lam|) :=
      (mul_le_mul_of_nonneg_right hp1.le (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left hb1 hr_pos)
    have ht2 : ‖p₂ - ctrVec lam b‖ * (1 + |lam| * ‖ctrVec lam a‖) < r * (5 + |lam|) :=
      (mul_le_mul_of_nonneg_right hp2.le (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left ha1 hr_pos)
    linarith
  have hz0 : 1 + |lam| * ‖starAdd lam (-ctrVec lam a) (-ctrVec lam b)‖ < 9 + 2 * |lam| := by
    have hz := norm_starAdd_le lam (-ctrVec lam a) (-ctrVec lam b)
    rw [norm_neg, norm_neg] at hz
    have hmul := mul_le_mul_of_nonneg_left hz (abs_nonneg lam)
    linarith
  have h34 : ‖starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂)) -
      starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b))‖ <
      64 * (1 + |lam|) ^ 2 * r := by
    have h := norm_starAdd_sub_starAdd_le lam (-p₄) (-ctrVec lam d)
      (starAdd lam (-p₁) (-p₂)) (starAdd lam (-ctrVec lam a) (-ctrVec lam b))
    have hnd : ‖-p₄ - (-ctrVec lam d)‖ = ‖p₄ - ctrVec lam d‖ := by
      rw [show -p₄ - -ctrVec lam d = -(p₄ - ctrVec lam d) by abel, norm_neg]
    rw [hnd, norm_neg] at h
    have h1 : ‖p₄ - ctrVec lam d‖ *
        (1 + |lam| * ‖starAdd lam (-ctrVec lam a) (-ctrVec lam b)‖) <
        r * (9 + 2 * |lam|) :=
      (mul_le_mul_of_nonneg_right hp4.le (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left hz0 hr_pos)
    have h2 : ‖starAdd lam (-p₁) (-p₂) - starAdd lam (-ctrVec lam a) (-ctrVec lam b)‖ *
        (1 + |lam| * ‖ctrVec lam d‖) < (10 + 2 * |lam|) * r * (5 + |lam|) :=
      mul_lt_mul' h12.le (by linarith) (by positivity) (by positivity)
    have hp : 9 + 2 * |lam| + (10 + 2 * |lam|) * (5 + |lam|) ≤ 64 * (1 + |lam|) ^ 2 := by
      have ha0 : 0 ≤ |lam| := abs_nonneg lam; nlinarith
    have hpoly : r * (9 + 2 * |lam|) + (10 + 2 * |lam|) * r * (5 + |lam|) ≤
        64 * (1 + |lam|) ^ 2 * r := by
      calc r * (9 + 2 * |lam|) + (10 + 2 * |lam|) * r * (5 + |lam|)
          = r * (9 + 2 * |lam| + (10 + 2 * |lam|) * (5 + |lam|)) := by ring
        _ ≤ r * (64 * (1 + |lam|) ^ 2) := mul_le_mul_of_nonneg_left hp hr_pos.le
        _ = 64 * (1 + |lam|) ^ 2 * r := by ring
    linarith
  have h10 : 10 + 2 * |lam| ≤ 64 * (1 + |lam|) ^ 2 := by
    have : 0 ≤ |lam| := abs_nonneg lam; nlinarith
  have h64_lt : 64 * (1 + |lam|) ^ 2 * r ≤ 1 / 64 := by
    rw [hr_eq]
    have hden : (0 : ℝ) < (1 + |lam|) ^ 2 := by positivity
    calc 64 * (1 + |lam|) ^ 2 * (min 1 |lam| / (4096 * (1 + |lam|) ^ 2))
        = min 1 |lam| / 64 := by field_simp; norm_num
      _ ≤ 1 / 64 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  exact ⟨lt_of_lt_of_le (lt_of_lt_of_le h12 (mul_le_mul_of_nonneg_right h10 hr_pos.le)) h64_lt,
    lt_of_lt_of_le h34 h64_lt⟩

private lemma stdG4OrdSmeared_nonhit_zero {lam g m eps : ℝ} (hlam : lam ≠ 0) (heps : 0 < eps)
    (hbar : ℂ) {r : ℝ} (hr : 0 < r) (hr_eq : r = min 1 |lam| / (4096 * (1 + |lam|) ^ 2))
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hn1 : (a, b, c, d) ≠ (0, 2, 3, 1)) (hn2 : (a, b, c, d) ≠ (1, 0, 2, 3))
    (hn3 : (a, b, c, d) ≠ (2, 3, 1, 0)) (hn4 : (a, b, c, d) ≠ (3, 1, 0, 2)) :
    let ψ : Fin 4 → 𝓢(Minkowski4, ℂ) := fun i ↦
      SchwartzMap.smulLeftCLM ℂ (propDenomC m eps) (bumpSchwartz (ctrVec lam i) hr)
    stdG4OrdSmeared lam g m eps heps hbar (ψ a) (ψ b) (ψ c) (ψ d) = 0 := by
  intro ψ
  rw [stdG4OrdSmeared_def]
  have hzero : ∀ p₁ p₂ p₄ : Minkowski4,
      let p₃ := starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂))
      ψ a p₁ * ψ b p₂ * ψ c p₃ * ψ d p₄ * feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
        feynmanProp m eps heps p₃ * feynmanProp m eps heps p₄ *
        feynmanProp m eps heps (starAdd lam (-p₁) (-p₂)) = 0 := by
    intro p₁ p₂ p₄
    dsimp only
    have htp := hasTemperateGrowth_propDenomC m eps
    have hsm : ∀ (i : Fin 4) (q : Minkowski4), r ≤ ‖q - ctrVec lam i‖ → ψ i q = 0 := by
      intro i q hq
      dsimp only [ψ]
      rw [SchwartzMap.smulLeftCLM_apply_apply htp, smul_eq_mul,
        bumpSchwartz_eq_zero_of_le_norm_sub _ hr hq, mul_zero]
    by_cases h1 : ‖p₁ - ctrVec lam a‖ < r
    · by_cases h2 : ‖p₂ - ctrVec lam b‖ < r
      · by_cases h4 : ‖p₄ - ctrVec lam d‖ < r
        · have hdist := ctrThree_nonhit_dist hlam a b c d hab hac had hbc hbd hcd
            hn1 hn2 hn3 hn4
          have hpert := (stdG4_pert_bound hlam hr_eq a b d h1 h2 h4).2
          have h3_le : r ≤ ‖starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂)) - ctrVec lam c‖ := by
            have htri := norm_le_norm_add_norm_sub'
              (starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b)) -
                ctrVec lam c)
              (starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂)) - ctrVec lam c)
            have hsub : starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b)) -
                ctrVec lam c - (starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂)) - ctrVec lam c) =
                -(starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂)) -
                  starAdd lam (-ctrVec lam d) (starAdd lam (-ctrVec lam a) (-ctrVec lam b))) := by
              abel
            rw [hsub, norm_neg] at htri
            have hr_lt : r ≤ 1 := by
              rw [hr_eq]
              calc min 1 |lam| / (4096 * (1 + |lam|) ^ 2) ≤ 1 / (4096 * 1) := by
                    gcongr
                    · exact min_le_left _ _
                    · exact one_le_pow₀ (by linarith [abs_nonneg lam])
                _ ≤ 1 := by norm_num
            linarith
          rw [hsm c _ h3_le]; ring
        · rw [hsm d p₄ (not_lt.mp h4)]; ring
      · rw [hsm b p₂ (not_lt.mp h2)]; ring
    · rw [hsm a p₁ (not_lt.mp h1)]; ring
  simp_rw [hzero, integral_zero, mul_zero]

private lemma ctrVec_01_minkSq {lam : ℝ} (hlam : lam ≠ 0) :
    minkSq (starAdd lam (-ctrVec lam 0) (-ctrVec lam 1)) = -(4 : ℝ) - (Real.pi / lam) ^ 2 := by
  have hcos : Real.cos (lam / 2 * (Real.pi / lam)) = 0 := by
    rw [show lam / 2 * (Real.pi / lam) = Real.pi / 2 by field_simp [hlam], Real.cos_pi_div_two]
  have hsin : Real.sin (lam / 2 * (Real.pi / lam)) = 1 := by
    rw [show lam / 2 * (Real.pi / lam) = Real.pi / 2 by field_simp [hlam], Real.sin_pi_div_two]
  rw [minkSq_def, starAdd_def]
  simp [ctrVec_apply_zero, ctrVec_apply_one, ctrVec_apply_two, ctrVec_apply_three,
    ctrXInt, ctrYInt, ctrZInt, hcos, hsin]
  ring

private lemma ctrVec_hit_10_eq {lam : ℝ} (hlam : lam ≠ 0) :
    starAdd lam (-ctrVec lam 1) (-ctrVec lam 0) =
      WithLp.toLp 2 ![0, 0, 0, -(Real.pi / lam)] := by
  have hcos : Real.cos (lam / 2 * (Real.pi / lam)) = 0 := by
    rw [show lam / 2 * (Real.pi / lam) = Real.pi / 2 by field_simp [hlam], Real.cos_pi_div_two]
  have hsin : Real.sin (lam / 2 * (Real.pi / lam)) = 1 := by
    rw [show lam / 2 * (Real.pi / lam) = Real.pi / 2 by field_simp [hlam], Real.sin_pi_div_two]
  ext i
  rw [starAdd_def]
  fin_cases i <;>
    simp [ctrVec_apply_zero, ctrVec_apply_one, ctrVec_apply_two, ctrVec_apply_three,
      ctrXInt, ctrYInt, ctrZInt, hcos, hsin]

private lemma ctrVec_hit_02_eq {lam : ℝ} (hlam : lam ≠ 0) :
    starAdd lam (-ctrVec lam 0) (-ctrVec lam 2) =
      WithLp.toLp 2 ![0, -1, 1, -(Real.pi / lam)] := by
  have hcos : Real.cos (lam / 2 * (Real.pi / lam)) = 0 := by
    rw [show lam / 2 * (Real.pi / lam) = Real.pi / 2 by field_simp [hlam], Real.cos_pi_div_two]
  have hsin : Real.sin (lam / 2 * (Real.pi / lam)) = 1 := by
    rw [show lam / 2 * (Real.pi / lam) = Real.pi / 2 by field_simp [hlam], Real.sin_pi_div_two]
  ext i
  rw [starAdd_def]
  fin_cases i <;>
    simp [ctrVec_apply_zero, ctrVec_apply_one, ctrVec_apply_two, ctrVec_apply_three,
      ctrXInt, ctrYInt, ctrZInt, hcos, hsin]

private lemma ctrVec_hit_310_eq {lam : ℝ} (hlam : lam ≠ 0) :
    starAdd lam (-ctrVec lam 3) (starAdd lam (-ctrVec lam 1) (-ctrVec lam 0)) =
      ctrVec lam 2 := by
  have hcos : Real.cos (lam / 2 * (Real.pi / lam)) = 0 := by
    rw [show lam / 2 * (Real.pi / lam) = Real.pi / 2 by field_simp [hlam], Real.cos_pi_div_two]
  have hsin : Real.sin (lam / 2 * (Real.pi / lam)) = 1 := by
    rw [show lam / 2 * (Real.pi / lam) = Real.pi / 2 by field_simp [hlam], Real.sin_pi_div_two]
  rw [ctrVec_hit_10_eq hlam, starAdd_def]
  ext i
  fin_cases i <;>
    simp [ctrVec_apply_zero, ctrVec_apply_one, ctrVec_apply_two, ctrVec_apply_three,
      ctrXInt, ctrYInt, ctrZInt, hcos, hsin]

private lemma feynmanProp_im_eq (m : ℝ) {eps : ℝ} (heps : 0 < eps) (k : Minkowski4) :
    (feynmanProp m eps heps k).im = eps / ((minkSq k - m ^ 2) ^ 2 + eps ^ 2) := by
  rw [feynmanProp_def, Complex.inv_im, Complex.normSq_apply]
  have hre : ((minkSq k : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ)).re = minkSq k - m ^ 2 := by
    simp [← Complex.ofReal_pow]
  have him : ((minkSq k : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ)).im = -eps := by
    simp [← Complex.ofReal_pow]
  rw [hre, him]
  ring

private lemma feynmanProp_im_pos (m : ℝ) {eps : ℝ} (heps : 0 < eps) (k : Minkowski4) :
    0 < (feynmanProp m eps heps k).im := by
  rw [feynmanProp_im_eq]
  exact div_pos heps (by positivity)

private lemma im_diff_pos_of_minkSq_bounds {m eps Xs_sq Xt_sq : ℝ} (heps : 0 < eps)
    (hdiff : Xt_sq - Xs_sq < -1) (hsum : Xt_sq + Xs_sq - 2 * m ^ 2 < -1) :
    0 < eps / ((Xs_sq - m ^ 2) ^ 2 + eps ^ 2) - eps / ((Xt_sq - m ^ 2) ^ 2 + eps ^ 2) := by
  set Xs := Xs_sq - m ^ 2
  set Xt := Xt_sq - m ^ 2
  have hXt_gt : 0 < Xt ^ 2 - Xs ^ 2 := by
    rw [show Xt ^ 2 - Xs ^ 2 = (Xt_sq - Xs_sq) * (Xt_sq + Xs_sq - 2 * m ^ 2) by
      dsimp only [Xs, Xt]; ring]
    exact mul_pos_of_neg_of_neg (hdiff.trans (by norm_num)) (hsum.trans (by norm_num))
  have hds : 0 < Xs ^ 2 + eps ^ 2 := by positivity
  have hdt : 0 < Xt ^ 2 + eps ^ 2 := by positivity
  have heq : eps / (Xs ^ 2 + eps ^ 2) - eps / (Xt ^ 2 + eps ^ 2) =
      eps * (Xt ^ 2 - Xs ^ 2) / ((Xs ^ 2 + eps ^ 2) * (Xt ^ 2 + eps ^ 2)) := by
    field_simp; ring
  rw [heq]
  exact div_pos (mul_pos heps hXt_gt) (mul_pos hds hdt)

private lemma feynmanProp_im_diff_pos {lam : ℝ} (hlam : lam ≠ 0) (m : ℝ) {eps : ℝ}
    (heps : 0 < eps) {r : ℝ} (hr_eq : r = min 1 |lam| / (4096 * (1 + |lam|) ^ 2))
    {x₀ x₁ x₃ : Minkowski4}
    (h0 : ‖x₀ - ctrVec lam 0‖ < r) (h1 : ‖x₁ - ctrVec lam 1‖ < r)
    (h2 : ‖starAdd lam (-x₃) (starAdd lam (-x₁) (-x₀)) - ctrVec lam 2‖ < r)
    (h3 : ‖x₃ - ctrVec lam 3‖ < r) :
    0 < (feynmanProp m eps heps (starAdd lam (-x₁) (-x₀)) -
      feynmanProp m eps heps (starAdd lam (-x₀)
        (-(starAdd lam (-x₃) (starAdd lam (-x₁) (-x₀)))))).im := by
  set x₂ := starAdd lam (-x₃) (starAdd lam (-x₁) (-x₀))
  set u_s := starAdd lam (-x₁) (-x₀)
  set u_t := starAdd lam (-x₀) (-x₂)
  let us0 : Minkowski4 := WithLp.toLp 2 ![0, 0, 0, -(Real.pi / lam)]
  let ut0 : Minkowski4 := WithLp.toLp 2 ![0, -1, 1, -(Real.pi / lam)]
  have hps : ‖u_s - us0‖ < 1 / 64 := by
    simpa [us0, ctrVec_hit_10_eq hlam] using (stdG4_pert_bound hlam hr_eq 1 0 3 h1 h0 h3).1
  have hpt : ‖u_t - ut0‖ < 1 / 64 := by
    simpa [ut0, ctrVec_hit_02_eq hlam] using (stdG4_pert_bound hlam hr_eq 0 2 1 h0 h2 h1).1
  have hs_le : ∀ j : Fin 4, |u_s j - us0 j| < 1 / 64 := fun j ↦ by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (u_s - us0) j).trans_lt hps
  have ht_le : ∀ j : Fin 4, |u_t j - ut0 j| < 1 / 64 := fun j ↦ by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (u_t - ut0) j).trans_lt hpt
  have hs0 : |u_s 0| < 1 / 64 := by simpa [us0] using hs_le 0
  have ht0 : |u_t 0| < 1 / 64 := by simpa [ut0] using ht_le 0
  have hs1 : |u_s 1| < 1 / 64 := by simpa [us0] using hs_le 1
  have hs2 : |u_s 2| < 1 / 64 := by simpa [us0] using hs_le 2
  have ht1 : |u_t 1 + 1| < 1 / 64 := by simpa [ut0] using ht_le 1
  have ht2 : |u_t 2 - 1| < 1 / 64 := by simpa [ut0] using ht_le 2
  have h3s : |u_s 3 + Real.pi / lam| < 1 / 64 := by
    simpa [us0, sub_neg_eq_add] using hs_le 3
  have h3t : |u_t 3 + Real.pi / lam| < 1 / 64 := by
    simpa [ut0, sub_neg_eq_add] using ht_le 3
  have hz_diff : |u_t 3 - u_s 3| < 2 * r := by
    have hzd : u_t 3 - u_s 3 = x₁ 3 - x₂ 3 := by
      simp only [u_t, u_s, starAdd_apply_three, PiLp.neg_apply]; ring
    have h13 : |x₁ 3| < r := by
      simpa only [PiLp.sub_apply, ctrVec_apply_three, ctrZInt, Int.cast_zero, zero_mul, sub_zero,
        Real.norm_eq_abs] using (PiLp.norm_apply_le (x₁ - ctrVec lam 1) 3).trans_lt h1
    have h23 : |x₂ 3| < r := by
      simpa only [PiLp.sub_apply, ctrVec_apply_three, ctrZInt, Int.cast_zero, zero_mul, sub_zero,
        Real.norm_eq_abs] using (PiLp.norm_apply_le (x₂ - ctrVec lam 2) 3).trans_lt h2
    rw [hzd]; linarith [abs_sub (x₁ 3) (x₂ 3)]
  have hz_sum : |u_t 3 + u_s 3| ≤ 2 * Real.pi / |lam| + 2 / 64 := by
    have hre : u_t 3 + u_s 3 =
        (u_t 3 + Real.pi / lam) + (u_s 3 + Real.pi / lam) - 2 * (Real.pi / lam) := by ring
    have hbd : |2 * (Real.pi / lam)| = 2 * Real.pi / |lam| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_of_pos Real.pi_pos]; ring
    calc |u_t 3 + u_s 3|
        ≤ |(u_t 3 + Real.pi / lam) + (u_s 3 + Real.pi / lam)| + |2 * (Real.pi / lam)| := by
          rw [hre]; exact abs_sub _ _
      _ ≤ |u_t 3 + Real.pi / lam| + |u_s 3 + Real.pi / lam| + 2 * Real.pi / |lam| := by
          rw [hbd]; gcongr; exact abs_add_le _ _
      _ ≤ 2 * Real.pi / |lam| + 2 / 64 := by linarith
  have hz_sq_diff : |u_t 3 ^ 2 - u_s 3 ^ 2| < 1 / 8 := by
    rw [show u_t 3 ^ 2 - u_s 3 ^ 2 = (u_t 3 - u_s 3) * (u_t 3 + u_s 3) by ring, abs_mul]
    have hm_pos : 0 < min 1 |lam| := lt_min one_pos (abs_pos.mpr hlam)
    have hbd_sum : 2 * Real.pi / |lam| + 2 / 64 ≤ 9 / min 1 |lam| := by
      have h1 : 2 * Real.pi / |lam| ≤ 8 / min 1 |lam| := by
        calc 2 * Real.pi / |lam| ≤ 2 * 4 / |lam| := by gcongr; exact Real.pi_lt_four.le
          _ = 8 / |lam| := by ring
          _ ≤ 8 / min 1 |lam| := div_le_div_of_nonneg_left (by norm_num) hm_pos (min_le_right _ _)
      have h2 : (2 / 64 : ℝ) ≤ 1 / min 1 |lam| :=
        (by norm_num : (2 / 64 : ℝ) ≤ 1 / 1).trans
          (div_le_div_of_nonneg_left one_pos.le hm_pos (min_le_left _ _))
      rw [show (9 : ℝ) / min 1 |lam| = 8 / min 1 |lam| + 1 / min 1 |lam| by ring]
      exact add_le_add h1 h2
    have h2r : 2 * r ≤ min 1 |lam| / 2048 := by
      rw [hr_eq]
      have hden : (1 : ℝ) ≤ (1 + |lam|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg lam])
      have hden_ne : (1 + |lam|) ^ 2 ≠ 0 := by positivity
      calc 2 * (min 1 |lam| / (4096 * (1 + |lam|) ^ 2)) =
            min 1 |lam| / (2048 * (1 + |lam|) ^ 2) := by field_simp [hden_ne]; ring
        _ ≤ min 1 |lam| / (2048 * 1) := by gcongr
        _ = min 1 |lam| / 2048 := by ring
    calc |u_t 3 - u_s 3| * |u_t 3 + u_s 3|
        ≤ |u_t 3 - u_s 3| * (9 / min 1 |lam|) :=
          mul_le_mul_of_nonneg_left (le_trans hz_sum hbd_sum) (abs_nonneg _)
      _ < (2 * r) * (9 / min 1 |lam|) :=
          mul_lt_mul_of_pos_right hz_diff (div_pos (by norm_num) hm_pos)
      _ ≤ (min 1 |lam| / 2048) * (9 / min 1 |lam|) :=
          mul_le_mul_of_nonneg_right h2r (div_nonneg (by norm_num) hm_pos.le)
      _ = 9 / 2048 := by field_simp [hm_pos.ne']
      _ < 1 / 8 := by norm_num
  have ht1_sq : (63 / 64 : ℝ) ^ 2 < u_t 1 ^ 2 := by nlinarith [(abs_lt.mp ht1).2]
  have ht2_sq : (63 / 64 : ℝ) ^ 2 < u_t 2 ^ 2 := by nlinarith [(abs_lt.mp ht2).1]
  have hs0_sq : u_s 0 ^ 2 < (1 / 64 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hs0]
  have ht0_sq : u_t 0 ^ 2 < (1 / 64 : ℝ) ^ 2 := by nlinarith [abs_lt.mp ht0]
  have hs1_sq : u_s 1 ^ 2 < (1 / 64 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hs1]
  have hs2_sq : u_s 2 ^ 2 < (1 / 64 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hs2]
  have hmsq_diff : minkSq u_t - minkSq u_s < -1 := by
    simp only [minkSq_def]
    have hzd : -(u_t 3 ^ 2 - u_s 3 ^ 2) < 1 / 8 := by linarith [(abs_lt.mp hz_sq_diff).1]
    linarith [sq_nonneg (u_s 0), sq_nonneg (u_t 0)]
  have hmsq_sum : minkSq u_t + minkSq u_s - 2 * m ^ 2 < -1 := by
    simp only [minkSq_def]
    linarith [sq_nonneg (u_t 3), sq_nonneg (u_s 3), sq_nonneg (u_s 1), sq_nonneg (u_s 2),
      sq_nonneg m]
  rw [Complex.sub_im, feynmanProp_im_eq m heps u_s, feynmanProp_im_eq m heps u_t]
  exact im_diff_pos_of_minkSq_bounds heps hmsq_diff hmsq_sum

/-! ### 3. Integral reduction helpers and main Erratum 4 theorem -/

private lemma integrable_W_mul_feynman (m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (b : Fin 4 → 𝓢(Minkowski4, ℂ)) (lam : ℝ)
    (u : Minkowski4 × (Minkowski4 × Minkowski4) → Minkowski4) (hu : Continuous u)
    (W : Minkowski4 × (Minkowski4 × Minkowski4) → ℝ)
    (hW : ∀ x₀ x₁ x₃, W (x₀, x₁, x₃) = (b 0 x₀).re * (b 1 x₁).re *
      (b 2 (starAdd lam (-x₃) (starAdd lam (-x₁) (-x₀)))).re * (b 3 x₃).re)
    (hWc : Continuous W) (hb_im : ∀ i q, (b i q).im = 0) :
    Integrable (fun z : Minkowski4 × (Minkowski4 × Minkowski4) ↦
        ((W z : ℝ) : ℂ) * feynmanProp m eps heps (u z)) (volume.prod (volume.prod volume)) ∧
      (∀ x₀ : Minkowski4, Integrable (fun z : Minkowski4 × Minkowski4 ↦
        ((W (x₀, z.1, z.2) : ℝ) : ℂ) * feynmanProp m eps heps (u (x₀, z.1, z.2)))
        (volume.prod volume)) := by
  have hS2 : ∀ q : Minkowski4, |(b 2 q).re| ≤ SchwartzMap.seminorm ℂ 0 0 (b 2) := fun q ↦
    (Complex.abs_re_le_norm _).trans ((b 2).norm_le_seminorm ℂ q)
  have hbr : ∀ (i : Fin 4) (q : Minkowski4), |(b i q).re| = ‖b i q‖ := fun i q ↦ by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1; exact Complex.ext rfl (hb_im i q).symm
  have hcont : Continuous (fun z : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      ((W z : ℝ) : ℂ) * feynmanProp m eps heps (u z)) :=
    (Complex.continuous_ofReal.comp hWc).mul ((continuous_feynmanProp m eps heps).comp hu)
  refine ⟨?_, fun x₀ ↦ ?_⟩
  · refine (((((b 0).integrable (μ := volume)).norm.mul_prod
      (((b 1).integrable (μ := volume)).norm.mul_prod
        ((b 3).integrable (μ := volume)).norm)).const_mul
      (SchwartzMap.seminorm ℂ 0 0 (b 2) * eps⁻¹))).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨x₀, x₁, x₃⟩ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hW, abs_mul, abs_mul, abs_mul,
      hbr 0 x₀, hbr 1 x₁, hbr 3 x₃]
    have h2 := hS2 (starAdd lam (-x₃) (starAdd lam (-x₁) (-x₀)))
    have hf := norm_feynmanProp_le m heps (u (x₀, x₁, x₃))
    calc ‖b 0 x₀‖ * ‖b 1 x₁‖ * |(b 2 _).re| * ‖b 3 x₃‖ * ‖feynmanProp m eps heps _‖
        ≤ ‖b 0 x₀‖ * ‖b 1 x₁‖ * SchwartzMap.seminorm ℂ 0 0 (b 2) * ‖b 3 x₃‖ * eps⁻¹ := by gcongr
      _ = SchwartzMap.seminorm ℂ 0 0 (b 2) * eps⁻¹ * (‖b 0 x₀‖ * (‖b 1 x₁‖ * ‖b 3 x₃‖)) := by
          ring
  · have hcs : Continuous (fun z : Minkowski4 × Minkowski4 ↦
        ((W (x₀, z.1, z.2) : ℝ) : ℂ) * feynmanProp m eps heps (u (x₀, z.1, z.2))) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    refine ((((b 1).integrable (μ := volume)).norm.mul_prod
      ((b 3).integrable (μ := volume)).norm).const_mul
      (‖b 0 x₀‖ * SchwartzMap.seminorm ℂ 0 0 (b 2) * eps⁻¹)).mono' hcs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨x₁, x₃⟩ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hW, abs_mul, abs_mul, abs_mul,
      hbr 0 x₀, hbr 1 x₁, hbr 3 x₃]
    have h2 := hS2 (starAdd lam (-x₃) (starAdd lam (-x₁) (-x₀)))
    have hf := norm_feynmanProp_le m heps (u (x₀, x₁, x₃))
    calc ‖b 0 x₀‖ * ‖b 1 x₁‖ * |(b 2 _).re| * ‖b 3 x₃‖ * ‖feynmanProp m eps heps _‖
        ≤ ‖b 0 x₀‖ * ‖b 1 x₁‖ * SchwartzMap.seminorm ℂ 0 0 (b 2) * ‖b 3 x₃‖ * eps⁻¹ := by gcongr
      _ = ‖b 0 x₀‖ * SchwartzMap.seminorm ℂ 0 0 (b 2) * eps⁻¹ * (‖b 1 x₁‖ * ‖b 3 x₃‖) := by ring

private lemma im_triple_integral_eq_prod
    (F : Minkowski4 × (Minkowski4 × Minkowski4) → ℂ)
    (hF : Integrable F (volume.prod (volume.prod volume)))
    (hslice : ∀ x₀ : Minkowski4,
      Integrable (fun z : Minkowski4 × Minkowski4 ↦ F (x₀, z.1, z.2)) (volume.prod volume)) :
    (∫ x₀, ∫ x₁, ∫ x₃, F (x₀, x₁, x₃)).im =
      ∫ z : Minkowski4 × (Minkowski4 × Minkowski4), (F z).im
        ∂(volume.prod (volume.prod volume)) := by
  have h1 : (∫ x₀, ∫ x₁, ∫ x₃, F (x₀, x₁, x₃)) =
      ∫ z : Minkowski4 × (Minkowski4 × Minkowski4), F z
        ∂(volume.prod (volume.prod volume)) := by
    rw [integral_prod _ hF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
    exact (integral_prod (fun z : Minkowski4 × Minkowski4 ↦ F (x₀, z.1, z.2)) (hslice x₀)).symm
  rw [h1, ← Complex.imCLM_apply]
  exact (Complex.imCLM.integral_comp_comm hF).symm

private lemma prod3_integral_pos_of_nonneg
    {f : Minkowski4 × (Minkowski4 × Minkowski4) → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f z) (hf_cont : Continuous f)
    (hf_int : Integrable f (volume.prod (volume.prod volume)))
    {z₀ : Minkowski4 × (Minkowski4 × Minkowski4)} (hz₀ : 0 < f z₀) :
    0 < ∫ z, f z ∂(volume.prod (volume.prod volume)) := by
  have : ((volume : Measure Minkowski4).prod (volume : Measure Minkowski4)).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure
  have : ((volume : Measure Minkowski4).prod
      ((volume : Measure Minkowski4).prod (volume : Measure Minkowski4))).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure
  exact (MeasureTheory.integral_pos_iff_support_of_nonneg hf_nonneg hf_int).mpr
    (pos_iff_ne_zero.mpr (IsOpen.measure_pos (volume.prod (volume.prod volume))
      (isOpen_ne.preimage hf_cont) ⟨z₀, hz₀.ne'⟩).ne')

private lemma stdG4OrdSmeared_eq_integral (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    stdG4OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ =
      (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 12 : ℂ)⁻¹ *
        ∫ p₁, ∫ p₂, ∫ p₄, stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄ := by
  rw [stdG4OrdSmeared_def]
  congr 1
  simp only [← stdG4Integrand_def]

private def witR (lam : ℝ) : ℝ := min 1 |lam| / (4096 * (1 + |lam|) ^ 2)

private lemma witR_pos {lam : ℝ} (hlam : lam ≠ 0) : 0 < witR lam :=
  div_pos (lt_min one_pos (abs_pos.mpr hlam)) (by positivity)

private def witB {lam : ℝ} (hlam : lam ≠ 0) (i : Fin 4) : 𝓢(Minkowski4, ℂ) :=
  bumpSchwartz (ctrVec lam i) (witR_pos hlam)

private def witPsi {lam : ℝ} (hlam : lam ≠ 0) (m eps : ℝ) (i : Fin 4) : 𝓢(Minkowski4, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (propDenomC m eps) (witB hlam i)

private def witW {lam : ℝ} (hlam : lam ≠ 0) (z : Minkowski4 × (Minkowski4 × Minkowski4)) : ℝ :=
  (witB hlam 0 z.1).re * (witB hlam 1 z.2.1).re *
    (witB hlam 2 (starAdd lam (-z.2.2) (starAdd lam (-z.2.1) (-z.1)))).re *
    (witB hlam 3 z.2.2).re

private def witU₁ (lam : ℝ) (z : Minkowski4 × (Minkowski4 × Minkowski4)) : Minkowski4 :=
  starAdd lam (-z.2.1) (-z.1)

private def witU₂ (lam : ℝ) (z : Minkowski4 × (Minkowski4 × Minkowski4)) : Minkowski4 :=
  starAdd lam (-z.1) (-(starAdd lam (-z.2.2) (starAdd lam (-z.2.1) (-z.1))))

private lemma continuous_witStar (lam : ℝ) :
    Continuous (fun z : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      starAdd lam (-z.2.2) (starAdd lam (-z.2.1) (-z.1))) :=
  (continuous_starAdd_pair lam).comp (continuous_snd.snd.neg.prodMk
    ((continuous_starAdd_pair lam).comp (continuous_snd.fst.neg.prodMk continuous_fst.neg)))

private lemma continuous_witW {lam : ℝ} (hlam : lam ≠ 0) : Continuous (witW hlam) := by
  unfold witW
  exact (((Complex.continuous_re.comp ((witB hlam 0).continuous.comp continuous_fst)).mul
    (Complex.continuous_re.comp ((witB hlam 1).continuous.comp continuous_snd.fst))).mul
    (Complex.continuous_re.comp ((witB hlam 2).continuous.comp (continuous_witStar lam)))).mul
    (Complex.continuous_re.comp ((witB hlam 3).continuous.comp continuous_snd.snd))

private lemma continuous_witU₁ (lam : ℝ) : Continuous (witU₁ lam) :=
  (continuous_starAdd_pair lam).comp (continuous_snd.fst.neg.prodMk continuous_fst.neg)

private lemma continuous_witU₂ (lam : ℝ) : Continuous (witU₂ lam) :=
  (continuous_starAdd_pair lam).comp (continuous_fst.neg.prodMk (continuous_witStar lam).neg)

private lemma witW_real_eq {lam : ℝ} (hlam : lam ≠ 0) (x₀ x₁ x₃ : Minkowski4) :
    witB hlam 0 x₀ * witB hlam 1 x₁ *
        witB hlam 2 (starAdd lam (-x₃) (starAdd lam (-x₁) (-x₀))) * witB hlam 3 x₃ =
      ((witW hlam (x₀, x₁, x₃) : ℝ) : ℂ) := by
  have hre : ∀ (i : Fin 4) (q : Minkowski4), witB hlam i q = (((witB hlam i q).re : ℝ) : ℂ) :=
    fun i q ↦ Complex.ext rfl (bumpSchwartz_im _ (witR_pos hlam) q).symm
  rw [hre 0 x₀, hre 1 x₁, hre 2 _, hre 3 x₃]
  dsimp only [witW]; push_cast; rfl

private lemma wit_simp_int {lam : ℝ} (hlam : lam ≠ 0) (m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (i₀ i₁ i₂ i₃ : Fin 4) (p₁ p₂ p₄ : Minkowski4) :
    stdG4Integrand lam m eps heps
        (witPsi hlam m eps i₀) (witPsi hlam m eps i₁)
        (witPsi hlam m eps i₂) (witPsi hlam m eps i₃) p₁ p₂ p₄ =
      witB hlam i₀ p₁ * witB hlam i₁ p₂ *
        witB hlam i₂ (starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂))) * witB hlam i₃ p₄ *
        feynmanProp m eps heps (starAdd lam (-p₁) (-p₂)) := by
  have htp := hasTemperateGrowth_propDenomC m eps
  dsimp only [witPsi]
  rw [stdG4Integrand_def]
  simp only [SchwartzMap.smulLeftCLM_apply_apply htp, smul_eq_mul]
  set p₃ := starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂))
  have hc0 := propDenomC_mul_feynmanProp m heps p₁
  have hc1 := propDenomC_mul_feynmanProp m heps p₂
  have hc2 := propDenomC_mul_feynmanProp m heps p₃
  have hc3 := propDenomC_mul_feynmanProp m heps p₄
  calc propDenomC m eps p₁ * witB hlam i₀ p₁ * (propDenomC m eps p₂ * witB hlam i₁ p₂) *
        (propDenomC m eps p₃ * witB hlam i₂ p₃) * (propDenomC m eps p₄ * witB hlam i₃ p₄) *
        feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
        feynmanProp m eps heps p₃ * feynmanProp m eps heps p₄ *
        feynmanProp m eps heps (starAdd lam (-p₁) (-p₂))
      = witB hlam i₀ p₁ * witB hlam i₁ p₂ * witB hlam i₂ p₃ * witB hlam i₃ p₄ *
          (propDenomC m eps p₁ * feynmanProp m eps heps p₁) *
          (propDenomC m eps p₂ * feynmanProp m eps heps p₂) *
          (propDenomC m eps p₃ * feynmanProp m eps heps p₃) *
          (propDenomC m eps p₄ * feynmanProp m eps heps p₄) *
          feynmanProp m eps heps (starAdd lam (-p₁) (-p₂)) := by ring
    _ = _ := by rw [hc0, hc1, hc2, hc3]; ring

private lemma wit_1023_eq {lam : ℝ} (hlam : lam ≠ 0) (g m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (hbar : ℂ) :
    stdG4OrdSmeared lam g m eps heps hbar
        (witPsi hlam m eps 1) (witPsi hlam m eps 0)
        (witPsi hlam m eps 2) (witPsi hlam m eps 3) =
      ((-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 12 : ℂ)⁻¹) *
        ∫ x₀, ∫ x₁, ∫ x₃,
          ((witW hlam (x₀, x₁, x₃) : ℝ) : ℂ) *
            feynmanProp m eps heps (witU₁ lam (x₀, x₁, x₃)) := by
  rw [stdG4OrdSmeared_eq_integral]
  congr 1
  rw [integral_integral_swap (integrable_stdG4Integrand_p12_outer lam m eps heps
    (witPsi hlam m eps 1) (witPsi hlam m eps 0) (witPsi hlam m eps 2) (witPsi hlam m eps 3))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x₃ ↦ ?_)))
  dsimp only [witU₁]
  rw [wit_simp_int hlam m heps 1 0 2 3 x₁ x₀ x₃, ← witW_real_eq hlam x₀ x₁ x₃]
  ring

private lemma wit_0231_eq {lam : ℝ} (hlam : lam ≠ 0) (g m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (hbar : ℂ) :
    stdG4OrdSmeared lam g m eps heps hbar
        (witPsi hlam m eps 0) (witPsi hlam m eps 2)
        (witPsi hlam m eps 3) (witPsi hlam m eps 1) =
      ((-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 12 : ℂ)⁻¹) *
        ∫ x₀, ∫ x₁, ∫ x₃,
          ((witW hlam (x₀, x₁, x₃) : ℝ) : ℂ) *
            feynmanProp m eps heps (witU₂ lam (x₀, x₁, x₃)) := by
  rw [stdG4OrdSmeared_eq_integral]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [integral_integral_swap (integrable_stdG4Integrand_p24 lam m eps heps
    (witPsi hlam m eps 0) (witPsi hlam m eps 2) (witPsi hlam m eps 3) (witPsi hlam m eps 1) x₀)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
  dsimp only
  let negEquiv : Minkowski4 ≃ᵐ Minkowski4 :=
    { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg,
      measurable_toFun := measurable_neg, measurable_invFun := measurable_neg }
  have hmp1 : MeasurePreserving (starAddEquiv (-lam) (starAdd lam (-x₁) (-x₀))) volume volume :=
    measurePreserving_starAddEquiv (-lam) _
  have hmp2 : MeasurePreserving negEquiv volume volume := Measure.measurePreserving_neg volume
  rw [← hmp1.integral_comp' (fun z ↦ stdG4Integrand lam m eps heps
        (witPsi hlam m eps 0) (witPsi hlam m eps 2)
        (witPsi hlam m eps 3) (witPsi hlam m eps 1) x₀ z x₁),
    ← hmp2.integral_comp' (fun z ↦ stdG4Integrand lam m eps heps
        (witPsi hlam m eps 0) (witPsi hlam m eps 2)
        (witPsi hlam m eps 3) (witPsi hlam m eps 1)
        x₀ (starAddEquiv (-lam) (starAdd lam (-x₁) (-x₀)) z) x₁)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₃ ↦ ?_)
  have hneg : ∀ x : Minkowski4, negEquiv x = -x := fun _ ↦ rfl
  simp only [starAddEquiv_apply, hneg, starAdd_neg_param, wit_simp_int hlam m heps 0 2 3 1]
  set z := starAdd lam (-x₃) (starAdd lam (-x₁) (-x₀))
  have hz_neg : -z = starAdd lam (starAdd lam x₀ x₁) x₃ := by
    dsimp only [z]
    rw [neg_starAdd_rev, neg_starAdd_rev, neg_neg, neg_neg, neg_neg]
  have hz_eq : starAdd lam (-x₁) (starAdd lam (-x₀) (-z)) = x₃ := by
    rw [hz_neg, ← starAdd_assoc lam (-x₀) (starAdd lam x₀ x₁) x₃,
      ← starAdd_assoc lam (-x₀) x₀ x₁,
      (starAdd_eq_zero_iff lam (-x₀) x₀).mpr (neg_add_cancel x₀), zero_starAdd,
      ← starAdd_assoc lam (-x₁) x₁ x₃,
      (starAdd_eq_zero_iff lam (-x₁) x₁).mpr (neg_add_cancel x₁), zero_starAdd]
  have hmul : witB hlam 0 x₀ * witB hlam 2 z * witB hlam 3 x₃ * witB hlam 1 x₁ =
      ((witW hlam (x₀, x₁, x₃) : ℝ) : ℂ) := by
    rw [← witW_real_eq hlam x₀ x₁ x₃]; dsimp only [z]; ring
  rw [hz_eq, hmul]
  rfl

private lemma wit_ds_pos {lam : ℝ} (hlam : lam ≠ 0) (m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (hF1 : Integrable (fun z : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      ((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₁ lam z))
      (volume.prod (volume.prod volume))) :
    0 < ∫ z : Minkowski4 × (Minkowski4 × Minkowski4),
      (((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₁ lam z)).im
      ∂(volume.prod (volume.prod volume)) := by
  let Ds : Minkowski4 × (Minkowski4 × Minkowski4) → ℝ := fun z ↦
    (((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₁ lam z)).im
  have hnonneg : ∀ z, 0 ≤ Ds z := fun ⟨x₀, x₁, x₃⟩ ↦ by
    dsimp only [Ds, witW, witB]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (bumpSchwartz_nonneg _ _ x₀)
      (bumpSchwartz_nonneg _ _ x₁)) (bumpSchwartz_nonneg _ _ _))
      (bumpSchwartz_nonneg _ _ x₃)) (feynmanProp_im_pos m heps _).le
  have hcont : Continuous Ds :=
    Complex.continuous_im.comp ((Complex.continuous_ofReal.comp (continuous_witW hlam)).mul
      ((continuous_feynmanProp m eps heps).comp (continuous_witU₁ lam)))
  have hpt : 0 < Ds (ctrVec lam 0, ctrVec lam 1, ctrVec lam 3) := by
    dsimp only [Ds, witW, witB]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ctrVec_hit_310_eq hlam]
    have hz0 : ‖ctrVec lam 0 - ctrVec lam 0‖ < witR lam := by
      rw [sub_self, norm_zero]; exact witR_pos hlam
    have hz1 : ‖ctrVec lam 1 - ctrVec lam 1‖ < witR lam := by
      rw [sub_self, norm_zero]; exact witR_pos hlam
    have hz2 : ‖ctrVec lam 2 - ctrVec lam 2‖ < witR lam := by
      rw [sub_self, norm_zero]; exact witR_pos hlam
    have hz3 : ‖ctrVec lam 3 - ctrVec lam 3‖ < witR lam := by
      rw [sub_self, norm_zero]; exact witR_pos hlam
    exact mul_pos (mul_pos (mul_pos (mul_pos
      (bumpSchwartz_pos_of_norm_sub_lt _ _ hz0)
      (bumpSchwartz_pos_of_norm_sub_lt _ _ hz1))
      (bumpSchwartz_pos_of_norm_sub_lt _ _ hz2))
      (bumpSchwartz_pos_of_norm_sub_lt _ _ hz3))
      (feynmanProp_im_pos m heps _)
  exact prod3_integral_pos_of_nonneg (f := Ds) hnonneg hcont
    (Complex.imCLM.integrable_comp hF1) hpt

private lemma wit_ddiff_pos {lam : ℝ} (hlam : lam ≠ 0) (m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (hF12 : Integrable (fun z : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      (((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₁ lam z)) -
      (((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₂ lam z)))
      (volume.prod (volume.prod volume))) :
    0 < ∫ z : Minkowski4 × (Minkowski4 × Minkowski4),
      ((((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₁ lam z)) -
       (((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₂ lam z))).im
      ∂(volume.prod (volume.prod volume)) := by
  let Ddiff : Minkowski4 × (Minkowski4 × Minkowski4) → ℝ := fun z ↦
    ((((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₁ lam z)) -
     (((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₂ lam z))).im
  have hnonneg : ∀ z, 0 ≤ Ddiff z := fun ⟨x₀, x₁, x₃⟩ ↦ by
    dsimp only [Ddiff, witW, witB, witU₁, witU₂]
    rw [← mul_sub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    by_cases h0 : ‖x₀ - ctrVec lam 0‖ < witR lam
    · by_cases h1 : ‖x₁ - ctrVec lam 1‖ < witR lam
      · by_cases h2 : ‖starAdd lam (-x₃) (starAdd lam (-x₁) (-x₀)) - ctrVec lam 2‖ < witR lam
        · by_cases h3 : ‖x₃ - ctrVec lam 3‖ < witR lam
          · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (bumpSchwartz_nonneg _ _ x₀)
              (bumpSchwartz_nonneg _ _ x₁)) (bumpSchwartz_nonneg _ _ _))
              (bumpSchwartz_nonneg _ _ x₃))
              (feynmanProp_im_diff_pos hlam m heps rfl h0 h1 h2 h3).le
          · simp only [bumpSchwartz_eq_zero_of_le_norm_sub _ _ (not_lt.mp h3), Complex.zero_re,
              mul_zero, zero_mul, le_refl]
        · simp only [bumpSchwartz_eq_zero_of_le_norm_sub _ _ (not_lt.mp h2), Complex.zero_re,
            mul_zero, zero_mul, le_refl]
      · simp only [bumpSchwartz_eq_zero_of_le_norm_sub _ _ (not_lt.mp h1), Complex.zero_re,
          mul_zero, zero_mul, le_refl]
    · simp only [bumpSchwartz_eq_zero_of_le_norm_sub _ _ (not_lt.mp h0), Complex.zero_re,
        zero_mul, le_refl]
  have hcont : Continuous Ddiff :=
    Complex.continuous_im.comp (((Complex.continuous_ofReal.comp (continuous_witW hlam)).mul
      ((continuous_feynmanProp m eps heps).comp (continuous_witU₁ lam))).sub
      ((Complex.continuous_ofReal.comp (continuous_witW hlam)).mul
        ((continuous_feynmanProp m eps heps).comp (continuous_witU₂ lam))))
  have hpt : 0 < Ddiff (ctrVec lam 0, ctrVec lam 1, ctrVec lam 3) := by
    dsimp only [Ddiff, witW, witB, witU₁, witU₂]
    rw [← mul_sub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hc0 : ‖ctrVec lam 0 - ctrVec lam 0‖ < witR lam := by
      rw [sub_self, norm_zero]; exact witR_pos hlam
    have hc1 : ‖ctrVec lam 1 - ctrVec lam 1‖ < witR lam := by
      rw [sub_self, norm_zero]; exact witR_pos hlam
    have hc3 : ‖ctrVec lam 3 - ctrVec lam 3‖ < witR lam := by
      rw [sub_self, norm_zero]; exact witR_pos hlam
    have hc2 : ‖starAdd lam (-ctrVec lam 3) (starAdd lam (-ctrVec lam 1) (-ctrVec lam 0)) -
        ctrVec lam 2‖ < witR lam := by
      rw [ctrVec_hit_310_eq hlam, sub_self, norm_zero]; exact witR_pos hlam
    exact mul_pos (mul_pos (mul_pos (mul_pos
      (bumpSchwartz_pos_of_norm_sub_lt _ _ hc0)
      (bumpSchwartz_pos_of_norm_sub_lt _ _ hc1))
      (bumpSchwartz_pos_of_norm_sub_lt _ _ hc2))
      (bumpSchwartz_pos_of_norm_sub_lt _ _ hc3))
      (feynmanProp_im_diff_pos hlam m heps rfl hc0 hc1 hc2 hc3)
  exact prod3_integral_pos_of_nonneg (f := Ddiff) hnonneg hcont
    (Complex.imCLM.integrable_comp hF12) hpt

/-- **Erratum 4 (`\label{DDSDSstandardS}`/`T`/`U`, `L490–493`, `L556–558`, `L620–622`, `L687`)**:
for every `lam ≠ 0`, `g ≠ 0`, `m`, `0 < eps`, and `hbar ≠ 0`:
1. The two internal propagator momenta `(-p₁) +_⋆ (-p₂)` and `(-p₂) +_⋆ (-p₁)` do **not**
   coincide, refuting `L687`.
2. On a single explicit compactly supported Schwartz quadruple `(ψ₁, ψ₂, ψ₃, ψ₄)`:
   - the paper's channel formula `stdG4PaperChannelSmeared` fails `ψ₁ ↔ ψ₂` symmetry and differs
     from the repaired `stdG4ChannelSmeared`, and
   - the paper's 3-channel correlator `stdG4PaperSmeared` fails `ψ₁ ↔ ψ₂` symmetry and differs
     from the full `S₄`-invariant correlator `stdG4Smeared`. -/
theorem erratum_stdG4_channel_and_prop_ne {lam g m eps : ℝ} (hlam : lam ≠ 0) (hg : g ≠ 0)
    (heps : 0 < eps) {hbar : ℂ} (hhbar : hbar ≠ 0) :
    (∃ p₁ p₂ : Minkowski4,
      minkSq (starAdd lam (-p₁) (-p₂)) ≠ minkSq (starAdd lam (-p₂) (-p₁)) ∧
      feynmanProp m eps heps (starAdd lam (-p₁) (-p₂)) ≠
        feynmanProp m eps heps (starAdd lam (-p₂) (-p₁))) ∧
    (∃ ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ),
      stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ ≠
        stdG4PaperChannelSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃ ψ₄ ∧
      stdG4ChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ ≠
        stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ ∧
      stdG4PaperSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ ≠
        stdG4PaperSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃ ψ₄ ∧
      stdG4Smeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ ≠
        stdG4PaperSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄) := by
  have hp_wit : ∃ p₁ p₂ : Minkowski4,
      minkSq (starAdd lam (-p₁) (-p₂)) ≠ minkSq (starAdd lam (-p₂) (-p₁)) ∧
      feynmanProp m eps heps (starAdd lam (-p₁) (-p₂)) ≠
        feynmanProp m eps heps (starAdd lam (-p₂) (-p₁)) := by
    have hmsq_ne : minkSq (starAdd lam (-ctrVec lam 0) (-ctrVec lam 1)) ≠
        minkSq (starAdd lam (-ctrVec lam 1) (-ctrVec lam 0)) := by
      rw [ctrVec_01_minkSq hlam, ctrVec_hit_10_eq hlam]
      simp only [minkSq_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, neg_sq]
      intro h; linarith
    refine ⟨ctrVec lam 0, ctrVec lam 1, hmsq_ne, fun h ↦ hmsq_ne ?_⟩
    have hinv := congrArg (fun z : ℂ ↦ (z⁻¹).re) h
    simp only [feynmanProp_def, inv_inv, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
      ← Complex.ofReal_pow] at hinv
    linarith
  refine ⟨hp_wit, ?_⟩
  let ψ : Fin 4 → 𝓢(Minkowski4, ℂ) := witPsi hlam m eps
  have hnonhit : ∀ a b' c d : Fin 4, a ≠ b' → a ≠ c → a ≠ d → b' ≠ c → b' ≠ d → c ≠ d →
      (a, b', c, d) ≠ (0, 2, 3, 1) → (a, b', c, d) ≠ (1, 0, 2, 3) →
      (a, b', c, d) ≠ (2, 3, 1, 0) → (a, b', c, d) ≠ (3, 1, 0, 2) →
      stdG4OrdSmeared lam g m eps heps hbar (ψ a) (ψ b') (ψ c) (ψ d) = 0 :=
    fun a b' c d h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 ↦
      stdG4OrdSmeared_nonhit_zero hlam heps hbar (witR_pos hlam) rfl
        a b' c d h1 h2 h3 h4 h5 h6 k1 k2 k3 k4
  have hpref_ne : (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 *
      ((2 * Real.pi : ℝ) ^ 12 : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (pow_ne_zero 3 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hhbar))
      (pow_ne_zero 2 (div_ne_zero (Complex.ofReal_ne_zero.mpr hg) (by norm_num))))
      (inv_ne_zero (pow_ne_zero 12 (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
  obtain ⟨hF1, hF1s⟩ := integrable_W_mul_feynman m heps (witB hlam) lam (witU₁ lam)
    (continuous_witU₁ lam) (witW hlam) (fun _ _ _ ↦ rfl) (continuous_witW hlam)
    (fun i q ↦ bumpSchwartz_im _ (witR_pos hlam) q)
  obtain ⟨hF2, hF2s⟩ := integrable_W_mul_feynman m heps (witB hlam) lam (witU₂ lam)
    (continuous_witU₂ lam) (witW hlam) (fun _ _ _ ↦ rfl) (continuous_witW hlam)
    (fun i q ↦ bumpSchwartz_im _ (witR_pos hlam) q)
  have hDs_pos := wit_ds_pos hlam m heps hF1
  have hDdiff_pos := wit_ddiff_pos hlam m heps (hF1.sub hF2)
  have h1023_ne : stdG4OrdSmeared lam g m eps heps hbar (ψ 1) (ψ 0) (ψ 2) (ψ 3) ≠ 0 := by
    intro heq
    rw [show ψ = witPsi hlam m eps from rfl, wit_1023_eq hlam g m heps hbar] at heq
    have hint0 := (mul_eq_zero.mp heq).resolve_left hpref_ne
    have him := congrArg Complex.im hint0
    rw [im_triple_integral_eq_prod _ hF1 hF1s, Complex.zero_im] at him
    linarith
  have h_diff_ne : stdG4OrdSmeared lam g m eps heps hbar (ψ 1) (ψ 0) (ψ 2) (ψ 3) ≠
      stdG4OrdSmeared lam g m eps heps hbar (ψ 0) (ψ 2) (ψ 3) (ψ 1) := by
    intro heq
    rw [show ψ = witPsi hlam m eps from rfl,
      wit_1023_eq hlam g m heps hbar, wit_0231_eq hlam g m heps hbar] at heq
    have hint_eq := mul_left_cancel₀ hpref_ne heq
    have him1 := im_triple_integral_eq_prod _ hF1 hF1s
    have him2 := im_triple_integral_eq_prod _ hF2 hF2s
    have hsub : ∫ z : Minkowski4 × (Minkowski4 × Minkowski4),
          ((((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₁ lam z)) -
           (((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₂ lam z))).im
          ∂(volume.prod (volume.prod volume)) =
        (∫ z, (((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₁ lam z)).im
          ∂(volume.prod (volume.prod volume))) -
        ∫ z, (((witW hlam z : ℝ) : ℂ) * feynmanProp m eps heps (witU₂ lam z)).im
          ∂(volume.prod (volume.prod volume)) := by
      simp_rw [Complex.sub_im]
      exact integral_sub (Complex.imCLM.integrable_comp hF1) (Complex.imCLM.integrable_comp hF2)
    rw [hint_eq] at him1
    linarith
  have h0123 := hnonhit 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0132 := hnonhit 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1032 := hnonhit 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0213 := hnonhit 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2013 := hnonhit 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2031 := hnonhit 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0312 := hnonhit 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0321 := hnonhit 0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3012 := hnonhit 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3021 := hnonhit 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2103 := hnonhit 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2130 := hnonhit 2 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3120 := hnonhit 3 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3102_eq : stdG4OrdSmeared lam g m eps heps hbar (ψ 3) (ψ 1) (ψ 0) (ψ 2) =
      stdG4OrdSmeared lam g m eps heps hbar (ψ 0) (ψ 2) (ψ 3) (ψ 1) :=
    stdG4OrdSmeared_rev lam g m eps heps hbar (ψ 3) (ψ 1) (ψ 0) (ψ 2)
  refine ⟨ψ 0, ψ 1, ψ 2, ψ 3, ?_, ?_, ?_, ?_⟩
  · simp only [stdG4PaperChannelSmeared_def, h1032, h0123, h0132, add_zero]
    exact h1023_ne
  · simp only [stdG4ChannelSmeared_def, stdG4PaperChannelSmeared_def, h0123, h0132, h1032,
      zero_add, add_zero]
    intro heq
    exact h1023_ne (by linear_combination -2 * heq)
  · simp only [stdG4PaperSmeared_def, stdG4PaperChannelSmeared_def, h1032, h2013, h2031, h3012,
      h3021, h0123, h0132, h2103, h2130, h3120, h3102_eq, zero_add, add_zero]
    exact h_diff_ne
  · simp only [stdG4Smeared_def, stdG4ChannelSmeared_def, stdG4PaperSmeared_def,
      stdG4PaperChannelSmeared_def, h0123, h0132, h1032, h0213, h2013, h2031, h0312, h0321,
      h3012, h3021, zero_add, add_zero]
    intro heq
    exact h_diff_ne (by linear_combination -2 * heq)

end

end Papers.arxiv_2604_28114
