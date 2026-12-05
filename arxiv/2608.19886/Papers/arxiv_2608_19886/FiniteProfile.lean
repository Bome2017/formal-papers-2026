module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19886.FiniteProfileLocal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Finite Piecewise Rational-Algebraic Structure of the Phase Profile

Finite piecewise rational-algebraic representation `P_{ℓ, m}(λ) = A λ + B + C / λ` with algebraic
coefficients over `ℚ`, uniqueness of interior critical points on nonconstant pieces, and finite
attainment of extrema on both the fundamental period `[φ ^ (-3), φ]` and the multiplicative period
`[1, φ ^ 4]` (Proposition `prop:finite-profile`) from Section 4 of Yaping Mao and Qinghong Zhao,
*Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`).

## Main declarations

* `phaseProfile_piecewise_rational_algebraic_fund`: Proposition `prop:finite-profile` on
  `[φ ^ (-3), φ]`.
* `phaseProfile_piecewise_rational_algebraic`: Proposition `prop:finite-profile` on `[1, φ ^ 4]`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 4, Proposition `\label{prop:finite-profile}`:
    `phaseProfile_piecewise_rational_algebraic_fund`, `phaseProfile_piecewise_rational_algebraic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Filter MeasureTheory Set
open scoped Topology goldenRatio

section FiniteProfile

private lemma phi_pow4_mul_zpow_neg3 :
    Real.goldenRatio ^ 4 * Real.goldenRatio ^ (-3 : ℤ) = Real.goldenRatio := by
  rw [show (φ ^ 4 : ℝ) = φ ^ (4 : ℤ) from (zpow_natCast φ 4).symm,
    ← zpow_add₀ Real.goldenRatio_ne_zero]; norm_num

private lemma phi_zpow_neg4_mul_pow4 :
    Real.goldenRatio ^ (-4 : ℤ) * Real.goldenRatio ^ 4 = 1 := by
  rw [show (φ ^ 4 : ℝ) = φ ^ (4 : ℤ) from (zpow_natCast φ 4).symm,
    ← zpow_add₀ Real.goldenRatio_ne_zero]; norm_num

private lemma thetaFn_eq_right_Icc {u : ℝ} (hlo : Real.goldenRatio⁻¹ ≤ u)
    (hhi : u ≤ Real.goldenRatio) : thetaFn u = 1 - u / √5 := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · have hle_inv : φ ^ (-3 : ℤ) ≤ φ⁻¹ := by
      rw [← zpow_neg_one]
      exact (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
    have halpha : φ ^ 2 * φ ^ (-3 : ℤ) / √5 = alphaConst := by
      rw [alphaConst_def, show (φ ^ 2 : ℝ) = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm,
        ← zpow_add₀ Real.goldenRatio_ne_zero]; norm_num
    rw [← phi_pow4_mul_zpow_neg3, thetaFn_mul_phi_pow_four (zpow_pos Real.goldenRatio_pos _),
      thetaFn_eq_left le_rfl hle_inv, halpha, phi_pow4_mul_zpow_neg3, ← betaConst_def]
    linarith [alphaConst_add_betaConst]
  · exact thetaFn_eq_right hlo hlt

private noncomputable def leftPreimage (θ : ℝ) : ℝ := √5 * θ / Real.goldenRatio ^ 2
private noncomputable def rightPreimage (θ : ℝ) : ℝ := √5 * (1 - θ)

private lemma leftPreimage_alphaConst :
    leftPreimage alphaConst = Real.goldenRatio ^ (-3 : ℤ) := by
  have hφ := Real.goldenRatio_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 4 hφ)
  rw [phi_pow4_mul_zpow_neg3, leftPreimage, alphaConst_def, mul_div_cancel₀ _ (by positivity)]
  field_simp

private lemma leftPreimage_betaConst : leftPreimage betaConst = Real.goldenRatio⁻¹ := by
  have hφ := Real.goldenRatio_ne_zero
  rw [leftPreimage, betaConst_def, mul_div_cancel₀ _ (by positivity)]; field_simp

private lemma rightPreimage_betaConst : rightPreimage betaConst = Real.goldenRatio⁻¹ := by
  rw [rightPreimage, show 1 - betaConst = alphaConst by linarith [alphaConst_add_betaConst],
    alphaConst_def, mul_div_cancel₀ _ (by positivity)]

private lemma rightPreimage_alphaConst : rightPreimage alphaConst = Real.goldenRatio := by
  rw [rightPreimage, show 1 - alphaConst = betaConst by linarith [alphaConst_add_betaConst],
    betaConst_def, mul_div_cancel₀ _ (by positivity)]

private lemma leftPreimage_inQSqrt5 {θ : ℝ} (hθ : InQSqrt5 θ) : InQSqrt5 (leftPreimage θ) :=
  inQSqrt5_div (inQSqrt5_mul inQSqrt5_sqrt5 hθ) (inQSqrt5_pow inQSqrt5_goldenRatio 2)

private lemma rightPreimage_inQSqrt5 {θ : ℝ} (hθ : InQSqrt5 θ) : InQSqrt5 (rightPreimage θ) :=
  inQSqrt5_mul inQSqrt5_sqrt5 (inQSqrt5_sub inQSqrt5_one hθ)

private noncomputable def fundBreakpoints (m : ℕ) : Set ℝ :=
  leftPreimage '' breakpointSet m ∪ rightPreimage '' breakpointSet m

private lemma fundBreakpoints_finite (m : ℕ) : (fundBreakpoints m).Finite :=
  ((breakpointSet_finite m).image _).union ((breakpointSet_finite m).image _)

private lemma fundBreakpoints_inQSqrt5 {m : ℕ} {x : ℝ} (hx : x ∈ fundBreakpoints m) :
    InQSqrt5 x := by
  rcases hx with ⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩
  · exact leftPreimage_inQSqrt5 (breakpointSet_inQSqrt5 hθ)
  · exact rightPreimage_inQSqrt5 (breakpointSet_inQSqrt5 hθ)

private lemma fundBreakpoints_subset_Icc {m : ℕ} {x : ℝ} (hx : x ∈ fundBreakpoints m) :
    x ∈ Set.Icc (Real.goldenRatio ^ (-3 : ℤ)) Real.goldenRatio := by
  have hsqrt : (0 : ℝ) < √5 := by positivity
  have hphi2 : (0 : ℝ) < φ ^ 2 := sq_pos_of_pos Real.goldenRatio_pos
  have hinv_le : φ ^ (-3 : ℤ) ≤ φ⁻¹ := by
    rw [← zpow_neg_one]; exact (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
  have hinv_le_phi : φ⁻¹ ≤ φ :=
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le.trans Real.one_lt_goldenRatio.le
  rcases hx with ⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩
  · have hθJ := mem_JInterval_iff.mp (breakpointSet_subset_JInterval m hθ)
    refine ⟨?_, le_trans ?_ hinv_le_phi⟩
    · rw [← leftPreimage_alphaConst]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθJ.1 hsqrt.le) hphi2.le
    · rw [← leftPreimage_betaConst]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθJ.2 hsqrt.le) hphi2.le
  · have hθJ := mem_JInterval_iff.mp (breakpointSet_subset_JInterval m hθ)
    refine ⟨hinv_le.trans ?_, ?_⟩
    · rw [← rightPreimage_betaConst]; exact mul_le_mul_of_nonneg_left (by linarith) hsqrt.le
    · rw [← rightPreimage_alphaConst]; exact mul_le_mul_of_nonneg_left (by linarith) hsqrt.le

private lemma phaseIntegrand_affine_on_fund_gap (ℓ m : ℕ) {a b : ℝ}
    (ha : Real.goldenRatio ^ (-3 : ℤ) ≤ a) (hb : b ≤ Real.goldenRatio) (hab : a < b)
    (hdisj : Set.Ioo a b ∩ fundBreakpoints m = ∅) :
    ∃ p q : ℝ, InQSqrt5 p ∧ InQSqrt5 q ∧
      ∀ v ∈ Set.Icc a b, phaseIntegrand ℓ m v = p * v + q := by
  have hsqrt_pos : (0 : ℝ) < √5 := by positivity
  have hphi2_pos : (0 : ℝ) < φ ^ 2 := sq_pos_of_pos Real.goldenRatio_pos
  have hsplit : b ≤ φ⁻¹ ∨ φ⁻¹ ≤ a := by
    by_contra hnot; push Not at hnot
    have hmem : φ⁻¹ ∈ Set.Ioo a b ∩ fundBreakpoints m :=
      ⟨⟨hnot.2, hnot.1⟩, Or.inl ⟨betaConst, betaConst_mem_breakpointSet m, leftPreimage_betaConst⟩⟩
    rw [hdisj] at hmem; exact hmem
  rcases hsplit with hble | hale
  · let θ₁ : ℝ := φ ^ 2 * a / √5; let θ₂ : ℝ := φ ^ 2 * b / √5
    have hθ₁_lo : alphaConst ≤ θ₁ := by
      have : φ ^ 2 * φ ^ (-3 : ℤ) / √5 = alphaConst := by
        rw [alphaConst_def, show (φ ^ 2 : ℝ) = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm,
          ← zpow_add₀ Real.goldenRatio_ne_zero]; norm_num
      rw [← this]; dsimp [θ₁]; gcongr
    have hθ₂_hi : θ₂ ≤ betaConst := by
      have : φ ^ 2 * φ⁻¹ / √5 = betaConst := by
        rw [betaConst_def, sq, mul_assoc, mul_inv_cancel₀ Real.goldenRatio_ne_zero, mul_one]
      rw [← this]; dsimp [θ₂]; gcongr
    have hθ_disj : Set.Ioo θ₁ θ₂ ∩ breakpointSet m = ∅ := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨h1, h2⟩ hB
      have hpre1 : a < leftPreimage θ := by
        dsimp [θ₁] at h1; rw [leftPreimage, lt_div_iff₀ hphi2_pos]
        rw [div_lt_iff₀ hsqrt_pos] at h1; linarith
      have hpre2 : leftPreimage θ < b := by
        dsimp [θ₂] at h2; rw [leftPreimage, div_lt_iff₀ hphi2_pos]
        rw [lt_div_iff₀ hsqrt_pos] at h2; linarith
      have hmem : leftPreimage θ ∈ Set.Ioo a b ∩ fundBreakpoints m :=
        ⟨⟨hpre1, hpre2⟩, Or.inl ⟨θ, hB, rfl⟩⟩
      rw [hdisj] at hmem; exact hmem
    obtain ⟨A, B, hBq, _, haff⟩ := localDensity_piecewise_affine_on_gap ℓ m hθ₁_lo hθ₂_hi
      (by dsimp [θ₁, θ₂]; gcongr) hθ_disj
    refine ⟨(A : ℝ) * φ ^ 2 / √5, B, inQSqrt5_div (inQSqrt5_mul (inQSqrt5_int A)
      (inQSqrt5_pow inQSqrt5_goldenRatio 2)) inQSqrt5_sqrt5, (inQSqrt5_iff B).mpr hBq,
      fun v hv ↦ ?_⟩
    rw [phaseIntegrand_def, thetaFn_eq_left (ha.trans hv.1) (hv.2.trans hble),
      haff _ ⟨by dsimp [θ₁]; gcongr; exact hv.1, by dsimp [θ₂]; gcongr; exact hv.2⟩]; ring
  · let θ₁ : ℝ := 1 - b / √5; let θ₂ : ℝ := 1 - a / √5
    have hθ₁_lo : alphaConst ≤ θ₁ := by
      rw [show alphaConst = 1 - φ / √5 by rw [← betaConst_def]; linarith [alphaConst_add_betaConst]]
      dsimp [θ₁]; gcongr
    have hθ₂_hi : θ₂ ≤ betaConst := by
      rw [show betaConst = 1 - φ⁻¹ / √5 by
        rw [← alphaConst_def]; linarith [alphaConst_add_betaConst]]
      dsimp [θ₂]; gcongr
    have hθ_disj : Set.Ioo θ₁ θ₂ ∩ breakpointSet m = ∅ := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨h1, h2⟩ hB
      have hpre1 : a < rightPreimage θ := by
        dsimp [θ₂] at h2; rw [rightPreimage]
        have : a / √5 < 1 - θ := by linarith
        rwa [div_lt_iff₀ hsqrt_pos, mul_comm] at this
      have hpre2 : rightPreimage θ < b := by
        dsimp [θ₁] at h1; rw [rightPreimage]
        have : 1 - θ < b / √5 := by linarith
        rwa [lt_div_iff₀ hsqrt_pos, mul_comm] at this
      have hmem : rightPreimage θ ∈ Set.Ioo a b ∩ fundBreakpoints m :=
        ⟨⟨hpre1, hpre2⟩, Or.inr ⟨θ, hB, rfl⟩⟩
      rw [hdisj] at hmem; exact hmem
    obtain ⟨A, B, hBq, _, haff⟩ := localDensity_piecewise_affine_on_gap ℓ m hθ₁_lo hθ₂_hi
      (by dsimp [θ₁, θ₂]; gcongr) hθ_disj
    refine ⟨-(A : ℝ) / √5, (A : ℝ) + B, inQSqrt5_div (inQSqrt5_neg (inQSqrt5_int A))
      inQSqrt5_sqrt5, inQSqrt5_add (inQSqrt5_int A) ((inQSqrt5_iff B).mpr hBq), fun v hv ↦ ?_⟩
    rw [phaseIntegrand_def, thetaFn_eq_right_Icc (hale.trans hv.1) (hv.2.trans hb),
      haff _ ⟨by dsimp [θ₁]; gcongr; exact hv.2, by dsimp [θ₂]; gcongr; exact hv.1⟩]; ring

private abbrev SubdivProfileProp (ℓ m M : ℕ) (w : Fin (M + 1) → ℝ) : Prop :=
  (∀ j : Fin M, ∃ A B C : ℝ, IsAlgebraic ℚ A ∧ IsAlgebraic ℚ B ∧ IsAlgebraic ℚ C ∧
    (∀ lam ∈ Set.Icc (w j.castSucc) (w j.succ),
      phaseProfile ℓ m lam = A * lam + B + C / lam) ∧
    (¬ (∀ x ∈ Set.Icc (w j.castSucc) (w j.succ),
        phaseProfile ℓ m x = phaseProfile ℓ m (w j.castSucc)) →
      {lam ∈ Set.Ioo (w j.castSucc) (w j.succ) |
        deriv (phaseProfile ℓ m) lam = 0}.Subsingleton)) ∧
  (∃ S : Finset ℝ, (S : Set ℝ) ⊆ Set.Icc (w 0) (w (Fin.last M)) ∧
    (∀ j : Fin M, ((S : Set ℝ) ∩ Set.Ioo (w j.castSucc) (w j.succ)).Subsingleton) ∧
    (∀ j : Fin M,
      (∀ x ∈ Set.Icc (w j.castSucc) (w j.succ),
        phaseProfile ℓ m x = phaseProfile ℓ m (w j.castSucc)) →
      (S : Set ℝ) ∩ Set.Ioo (w j.castSucc) (w j.succ) = ∅) ∧
    ((S : Set ℝ) ⊆ Set.range w ∪
      {lam ∈ Set.Ioo (w 0) (w (Fin.last M)) | deriv (phaseProfile ℓ m) lam = 0}) ∧
    (∃ x_min ∈ S, IsMinOn (phaseProfile ℓ m) (Set.Icc (w 0) (w (Fin.last M))) x_min) ∧
    (∃ x_max ∈ S, IsMaxOn (phaseProfile ℓ m) (Set.Icc (w 0) (w (Fin.last M))) x_max))

private lemma phaseProfile_piecewise_of_integrand_subdiv {ℓ m M : ℕ} (hM : 1 ≤ M)
    (w : Fin (M + 1) → ℝ) (hw_pos : 0 < w 0) (hw_mono : StrictMono w)
    (hw_per : w (Fin.last M) = Real.goldenRatio ^ 4 * w 0) (hw_q : ∀ j, InQSqrt5 (w j))
    (p q : Fin M → ℝ) (hp_q : ∀ j, InQSqrt5 (p j)) (hq_q : ∀ j, InQSqrt5 (q j))
    (haff : ∀ j : Fin M, ∀ v ∈ Set.Icc (w j.castSucc) (w j.succ),
      phaseIntegrand ℓ m v = p j * v + q j) : SubdivProfileProp ℓ m M w := by
  classical
  have hw_pos_all : ∀ j : Fin (M + 1), 0 < w j := fun j ↦
    lt_of_lt_of_le hw_pos (hw_mono.monotone (Fin.zero_le j))
  have hw_nonneg : ∀ j : Fin (M + 1), 0 ≤ w j := fun j ↦ (hw_pos_all j).le
  have hint_piece : ∀ j : Fin M, ∀ b ∈ Set.Icc (w j.castSucc) (w j.succ),
      ∫ v in w j.castSucc..b, phaseIntegrand ℓ m v =
        ((p j / 2) * b ^ 2 + q j * b) -
          ((p j / 2) * (w j.castSucc) ^ 2 + q j * w j.castSucc) := fun j b hb ↦ by
    have hcongr : ∀ v ∈ Set.uIcc (w j.castSucc) b, phaseIntegrand ℓ m v = p j * v + q j := by
      intro v hv; rw [Set.uIcc_of_le hb.1] at hv; exact haff j v ⟨hv.1, hv.2.trans hb.2⟩
    rw [intervalIntegral.integral_congr hcongr]
    have hcont_aff : Continuous fun x : ℝ ↦ p j * x + q j :=
      (continuous_const.mul continuous_id).add continuous_const
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (p j / 2) * x ^ 2 + q j * x) (fun x _ ↦ ?_)
      (hcont_aff.intervalIntegrable _ _)
    have hd1 : HasDerivAt (fun x : ℝ ↦ (p j / 2) * x ^ 2) ((p j / 2) * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul (p j / 2)
    have hd2 : HasDerivAt (fun x : ℝ ↦ q j * x) (q j * 1) x :=
      (hasDerivAt_id x).const_mul (q j)
    convert hd1.add hd2 using 1
    ring
  have hint_prefix_q : ∀ k : ℕ, (hk : k ≤ M) →
      InQSqrt5 (∫ v in w 0..w ⟨k, Nat.lt_succ_of_le hk⟩, phaseIntegrand ℓ m v) := by
    intro k; induction k with
    | zero => intro _; rw [show (⟨0, _⟩ : Fin (M + 1)) = 0 from rfl,
        intervalIntegral.integral_same]; exact inQSqrt5_zero
    | succ k ih =>
      intro hk; have hkM : k ≤ M := Nat.le_of_succ_le hk; let j : Fin M := ⟨k, hk⟩
      change InQSqrt5 (∫ v in w 0..w j.succ, phaseIntegrand ℓ m v)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (phaseIntegrand_intervalIntegrable ℓ m (w 0) (w j.castSucc) (hw_nonneg _) (hw_nonneg _))
        (phaseIntegrand_intervalIntegrable ℓ m (w j.castSucc) (w j.succ)
          (hw_nonneg _) (hw_nonneg _)),
        hint_piece j (w j.succ) ⟨(hw_mono j.castSucc_lt_succ).le, le_rfl⟩]
      exact inQSqrt5_add (ih hkM) (inQSqrt5_sub
        (inQSqrt5_add (inQSqrt5_mul (inQSqrt5_div (hp_q j) inQSqrt5_two)
          (inQSqrt5_pow (hw_q j.succ) 2)) (inQSqrt5_mul (hq_q j) (hw_q j.succ)))
        (inQSqrt5_add (inQSqrt5_mul (inQSqrt5_div (hp_q j) inQSqrt5_two)
          (inQSqrt5_pow (hw_q j.castSucc) 2)) (inQSqrt5_mul (hq_q j) (hw_q j.castSucc))))
  have hint_prefix_all : ∀ j : Fin (M + 1), InQSqrt5 (∫ v in w 0..w j, phaseIntegrand ℓ m v) :=
    fun j ↦ hint_prefix_q j.1 (Nat.lt_succ_iff.mp j.2)
  have hint_suffix_all : ∀ j : Fin (M + 1),
      InQSqrt5 (∫ v in w j..w (Fin.last M), phaseIntegrand ℓ m v) := fun j ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (phaseIntegrand_intervalIntegrable ℓ m (w 0) (w j) (hw_nonneg _) (hw_nonneg _))
      (phaseIntegrand_intervalIntegrable ℓ m (w j) (w (Fin.last M)) (hw_nonneg _) (hw_nonneg _))
    rw [show ∫ v in w j..w (Fin.last M), phaseIntegrand ℓ m v =
      (∫ v in w 0..w (Fin.last M), phaseIntegrand ℓ m v) -
        ∫ v in w 0..w j, phaseIntegrand ℓ m v from by linarith]
    exact inQSqrt5_sub (hint_prefix_all (Fin.last M)) (hint_prefix_all j)
  have hprof_q : ∀ j : Fin (M + 1), InQSqrt5 (phaseProfile ℓ m (w j)) := fun j ↦ by
    set q₄ : ℝ := Real.goldenRatio ^ (-4 : ℤ)
    have hq4_pos : 0 < q₄ := zpow_pos Real.goldenRatio_pos _
    have hq4_per : q₄ * w (Fin.last M) = w 0 := by
      rw [hw_per, ← mul_assoc, phi_zpow_neg4_mul_pow4, one_mul]
    have hscale : (∫ v in (q₄ * w j)..(w 0), phaseIntegrand ℓ m v) =
        q₄ * ∫ u in w j..w (Fin.last M), phaseIntegrand ℓ m u := by
      have hcongr : ∀ u ∈ Set.uIcc (w j) (w (Fin.last M)),
          phaseIntegrand ℓ m (q₄ * u) = phaseIntegrand ℓ m u := by
        intro u hu
        rw [Set.uIcc_of_le (hw_mono.monotone (Fin.le_last j))] at hu
        simpa [q₄] using phaseIntegrand_mul_phi_zpow_four ℓ m (-1)
          (lt_of_lt_of_le (hw_pos_all j) hu.1)
      have hcomp := intervalIntegral.smul_integral_comp_mul_left (phaseIntegrand ℓ m) q₄
        (a := w j) (b := w (Fin.last M))
      rw [hq4_per, smul_eq_mul, intervalIntegral.integral_congr hcongr] at hcomp
      exact hcomp.symm
    rw [phaseProfile_eq_cycle_average ℓ m (hw_pos_all j),
      ← intervalIntegral.integral_add_adjacent_intervals
        (phaseIntegrand_intervalIntegrable ℓ m (q₄ * w j) (w 0)
          (mul_pos hq4_pos (hw_pos_all j)).le (hw_nonneg 0))
        (phaseIntegrand_intervalIntegrable ℓ m (w 0) (w j) (hw_nonneg 0) (hw_nonneg j)), hscale]
    exact inQSqrt5_mul (inQSqrt5_div inQSqrt5_one (inQSqrt5_mul (hw_q j)
      (inQSqrt5_sub inQSqrt5_one (inQSqrt5_zpow inQSqrt5_goldenRatio (-4)))))
      (inQSqrt5_add (inQSqrt5_mul (inQSqrt5_zpow inQSqrt5_goldenRatio (-4))
        (hint_suffix_all j)) (hint_prefix_all j))
  let A : Fin M → ℝ := fun j ↦ p j / 2
  let B : Fin M → ℝ := fun j ↦ q j
  let C : Fin M → ℝ := fun j ↦
    w j.castSucc * phaseProfile ℓ m (w j.castSucc) - A j * (w j.castSucc) ^ 2 - B j * w j.castSucc
  have hABC_q : ∀ j : Fin M, InQSqrt5 (A j) ∧ InQSqrt5 (B j) ∧ InQSqrt5 (C j) := fun j ↦
    ⟨inQSqrt5_div (hp_q j) inQSqrt5_two, hq_q j,
      inQSqrt5_sub (inQSqrt5_sub (inQSqrt5_mul (hw_q j.castSucc) (hprof_q j.castSucc))
        (inQSqrt5_mul (inQSqrt5_div (hp_q j) inQSqrt5_two) (inQSqrt5_pow (hw_q j.castSucc) 2)))
        (inQSqrt5_mul (hq_q j) (hw_q j.castSucc))⟩
  have hformula : ∀ j : Fin M, ∀ lam ∈ Set.Icc (w j.castSucc) (w j.succ),
      phaseProfile ℓ m lam = A j * lam + B j + C j / lam := fun j lam hlam ↦ by
    have hlam_pos : 0 < lam := lt_of_lt_of_le (hw_pos_all j.castSucc) hlam.1
    have h0_eq : ∫ v in (0 : ℝ)..(w j.castSucc), phaseIntegrand ℓ m v =
        w j.castSucc * phaseProfile ℓ m (w j.castSucc) := by
      rw [phaseProfile_def, ← mul_assoc, mul_one_div_cancel (hw_pos_all j.castSucc).ne', one_mul]
    rw [phaseProfile_def, ← intervalIntegral.integral_add_adjacent_intervals
        (phaseIntegrand_intervalIntegrable ℓ m 0 (w j.castSucc) le_rfl (hw_nonneg j.castSucc))
        (phaseIntegrand_intervalIntegrable ℓ m (w j.castSucc) lam
          (hw_nonneg j.castSucc) hlam_pos.le),
      h0_eq, hint_piece j lam hlam]
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'; dsimp [A, B, C]; field_simp; ring
  have hderiv_piece : ∀ j : Fin M, ∀ lam ∈ Set.Ioo (w j.castSucc) (w j.succ),
      HasDerivAt (phaseProfile ℓ m) (A j - C j / lam ^ 2) lam := fun j lam hlam ↦ by
    have hlam_ne : lam ≠ 0 := ((hw_pos_all j.castSucc).trans hlam.1).ne'
    have hrat : HasDerivAt (fun x : ℝ ↦ A j * x + B j + C j / x) (A j - C j / lam ^ 2) lam := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ A j * x) (A j * 1) lam :=
        (hasDerivAt_id lam).const_mul (A j)
      have hd2 : HasDerivAt (fun _ : ℝ ↦ B j) 0 lam := hasDerivAt_const lam (B j)
      have hd3 : HasDerivAt (fun x : ℝ ↦ C j / x) (C j * -(lam ^ 2)⁻¹) lam := by
        simpa only [div_eq_mul_inv] using (hasDerivAt_inv hlam_ne).const_mul (C j)
      convert (hd1.add hd2).add hd3 using 1
      rw [div_eq_mul_inv]; ring
    exact hrat.congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hlam) fun x hx ↦
        hformula j x ⟨hx.1.le, hx.2.le⟩
  have hpiece_subsing : ∀ j : Fin M,
      ¬ (∀ x ∈ Set.Icc (w j.castSucc) (w j.succ),
          phaseProfile ℓ m x = phaseProfile ℓ m (w j.castSucc)) →
        {lam ∈ Set.Ioo (w j.castSucc) (w j.succ) |
          deriv (phaseProfile ℓ m) lam = 0}.Subsingleton := fun j hnonconst x hx y hy ↦ by
    have hAC : ¬ (A j = 0 ∧ C j = 0) := fun ⟨hA0, hC0⟩ ↦ hnonconst fun z hz ↦ by
      rw [hformula j z hz, hformula j (w j.castSucc) ⟨le_rfl, (hw_mono j.castSucc_lt_succ).le⟩,
        hA0, hC0]; ring
    have hx0 : A j - C j / x ^ 2 = 0 := (hderiv_piece j x hx.1).deriv ▸ hx.2
    have hy0 : A j - C j / y ^ 2 = 0 := (hderiv_piece j y hy.1).deriv ▸ hy.2
    have hx_pos : 0 < x := (hw_pos_all j.castSucc).trans hx.1.1
    have hy_pos : 0 < y := (hw_pos_all j.castSucc).trans hy.1.1
    have hA_ne : A j ≠ 0 := fun hA0 ↦ by
      rw [hA0, zero_sub, neg_eq_zero, div_eq_zero_iff] at hx0
      rcases hx0 with hC0 | hx2 <;> [exact hAC ⟨hA0, hC0⟩; linarith [pow_pos hx_pos 2]]
    have h1 : A j * x ^ 2 = C j :=
      (eq_div_iff (pow_pos hx_pos 2).ne').mp (sub_eq_zero.mp hx0)
    have h2 : A j * y ^ 2 = C j :=
      (eq_div_iff (pow_pos hy_pos 2).ne').mp (sub_eq_zero.mp hy0)
    have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ hA_ne (h1.trans h2.symm)
    rcases mul_eq_zero.mp (show (x - y) * (x + y) = 0 by linarith) with hxy | hxy <;> linarith
  refine ⟨fun j ↦ ⟨A j, B j, C j,
    mem_qSqrt5_isAlgebraic ((inQSqrt5_iff _).mp (hABC_q j).1),
    mem_qSqrt5_isAlgebraic ((inQSqrt5_iff _).mp (hABC_q j).2.1),
    mem_qSqrt5_isAlgebraic ((inQSqrt5_iff _).mp (hABC_q j).2.2),
    hformula j, hpiece_subsing j⟩, ?_⟩
  let P := phaseProfile ℓ m
  let isNonconst : Fin M → Prop := fun j ↦
    ¬ ∀ x ∈ Set.Icc (w j.castSucc) (w j.succ), P x = P (w j.castSucc)
  let pieceCrit : Fin M → Set ℝ := fun j ↦
    if isNonconst j then {lam ∈ Set.Ioo (w j.castSucc) (w j.succ) | deriv P lam = 0} else ∅
  have hpieceCrit_subsing : ∀ j : Fin M, (pieceCrit j).Subsingleton := fun j ↦ by
    dsimp only [pieceCrit]
    split_ifs with hj
    · exact hpiece_subsing j hj
    · exact Set.subsingleton_empty
  have hpieceCrit_sub : ∀ {j : Fin M} {x : ℝ}, x ∈ pieceCrit j →
      x ∈ Set.Ioo (w j.castSucc) (w j.succ) ∧ deriv P x = 0 := fun hx ↦ by
    dsimp only [pieceCrit] at hx; split_ifs at hx <;> [exact hx; exact False.elim hx]
  let critSetSet : Set ℝ := Set.range w ∪ ⋃ j : Fin M, pieceCrit j
  have hcrit_fin : critSetSet.Finite :=
    (Set.finite_range w).union (Set.finite_iUnion fun j ↦ (hpieceCrit_subsing j).finite)
  let S : Finset ℝ := hcrit_fin.toFinset
  have hS_coe : (S : Set ℝ) = critSetSet := hcrit_fin.coe_toFinset
  have hinter : ∀ j : Fin M, (S : Set ℝ) ∩ Set.Ioo (w j.castSucc) (w j.succ) = pieceCrit j := by
    intro j; rw [hS_coe]; ext x
    simp only [critSetSet, Set.mem_inter_iff, Set.mem_union, Set.mem_range, Set.mem_iUnion,
      Set.mem_Ioo]; constructor
    · rintro ⟨⟨k, rfl⟩ | ⟨j', hj'⟩, hx⟩
      · have hk1 := Fin.lt_def.mp (hw_mono.lt_iff_lt.mp hx.1)
        have hk2 := Fin.lt_def.mp (hw_mono.lt_iff_lt.mp hx.2)
        simp only [Fin.val_castSucc, Fin.val_succ] at hk1 hk2; omega
      · have hj'_Ioo := (hpieceCrit_sub hj').1
        have heq_j : j' = j := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hw_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
            linarith [hj'_Ioo.2, hx.1]
          · have := hw_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
            linarith [hj'_Ioo.1, hx.2]
        subst heq_j; exact hj'
    · intro hx; exact ⟨Or.inr ⟨j, hx⟩, (hpieceCrit_sub hx).1.1, (hpieceCrit_sub hx).1.2⟩
  have hIcc_ne : (Set.Icc (w 0) (w (Fin.last M))).Nonempty :=
    ⟨w 0, le_rfl, hw_mono.monotone (Fin.zero_le _)⟩
  have hcont : ContinuousOn P (Set.Icc (w 0) (w (Fin.last M))) :=
    (phaseProfile_continuousOn ℓ m).mono fun x hx ↦ hw_pos.trans_le hx.1
  have hpiece_cover : ∀ x ∈ Set.Icc (w 0) (w (Fin.last M)),
      ∃ j : Fin M, x ∈ Set.Icc (w j.castSucc) (w j.succ) := fun x hx ↦ by
    let T : Finset (Fin (M + 1)) := Finset.univ.filter fun k ↦ w k ≤ x
    have h0T : (0 : Fin (M + 1)) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩
    let k₀ : Fin (M + 1) := T.max' ⟨0, h0T⟩
    rcases eq_or_ne k₀ (Fin.last M) with hlast | hne_last
    · let j : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      have hj_succ : j.succ = Fin.last M := Fin.ext (by simp [j]; omega)
      have hxeq : x = w (Fin.last M) := le_antisymm hx.2
        (hlast ▸ (Finset.mem_filter.mp (T.max'_mem ⟨0, h0T⟩)).2)
      exact ⟨j, (hw_mono j.castSucc_lt_succ).le.trans_eq (hj_succ ▸ hxeq.symm), (hj_succ ▸ hxeq).le⟩
    · have hk₀_lt : k₀.1 < M := by
        have := k₀.2; have hne : k₀.1 ≠ M := fun h ↦ hne_last (Fin.ext h); omega
      let j : Fin M := ⟨k₀.1, hk₀_lt⟩
      refine ⟨j, (Finset.mem_filter.mp (T.max'_mem ⟨0, h0T⟩)).2, ?_⟩
      by_contra hgt
      have hle := T.le_max' j.succ
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_of_not_ge hgt).le⟩)
      change j.succ.1 ≤ k₀.1 at hle; simp [j] at hle
  have hnhds : ∀ j : Fin M, ∀ x₀ ∈ Set.Ioo (w j.castSucc) (w j.succ),
      Set.Icc (w 0) (w (Fin.last M)) ∈ 𝓝 x₀ := fun j x₀ hx ↦
    mem_nhds_iff.mpr ⟨Set.Ioo (w j.castSucc) (w j.succ),
      fun z hz ↦ ⟨(hw_mono.monotone (Fin.zero_le j.castSucc)).trans hz.1.le,
        hz.2.le.trans (hw_mono.monotone (Fin.le_last j.succ))⟩, isOpen_Ioo, hx⟩
  have hext_mem : ∀ x₀ ∈ Set.Icc (w 0) (w (Fin.last M)),
      (∀ j : Fin M, x₀ ∈ Set.Ioo (w j.castSucc) (w j.succ) → deriv P x₀ = 0) →
      ∃ x_ext ∈ S, P x_ext = P x₀ := fun x₀ hx₀ hcrit ↦ by
    obtain ⟨j, hj⟩ := hpiece_cover x₀ hx₀
    by_cases hnc : isNonconst j
    · rcases eq_or_lt_of_le hj.1 with rfl | hgt1
      · exact ⟨w j.castSucc, Finset.mem_coe.mp (hS_coe ▸ Or.inl ⟨j.castSucc, rfl⟩), rfl⟩
      · rcases eq_or_lt_of_le hj.2 with rfl | hlt2
        · exact ⟨w j.succ, Finset.mem_coe.mp (hS_coe ▸ Or.inl ⟨j.succ, rfl⟩), rfl⟩
        · refine ⟨x₀, Finset.mem_coe.mp (hS_coe ▸ Or.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩)), rfl⟩
          dsimp only [pieceCrit]; simp only [hnc, ↓reduceIte]
          exact ⟨⟨hgt1, hlt2⟩, hcrit j ⟨hgt1, hlt2⟩⟩
    · exact ⟨w j.castSucc, Finset.mem_coe.mp (hS_coe ▸ Or.inl ⟨j.castSucc, rfl⟩),
        ((not_not.mp hnc) x₀ hj).symm⟩
  refine ⟨S, ?_, fun j ↦ hinter j ▸ hpieceCrit_subsing j, fun j hconst ↦ by
      rw [hinter j]; dsimp only [pieceCrit]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_not.mpr hconst),
      ?_, ?_, ?_⟩
  · rw [hS_coe]; rintro x (⟨k, rfl⟩ | hx)
    · exact ⟨hw_mono.monotone (Fin.zero_le k), hw_mono.monotone (Fin.le_last k)⟩
    · rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩; have hsub := (hpieceCrit_sub hj).1
      exact ⟨(hw_mono.monotone (Fin.zero_le j.castSucc)).trans hsub.1.le,
        hsub.2.le.trans (hw_mono.monotone (Fin.le_last j.succ))⟩
  · rw [hS_coe]; rintro x (hx | hx)
    · exact Or.inl hx
    · rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩; have hsub := hpieceCrit_sub hj
      exact Or.inr ⟨⟨(hw_mono.monotone (Fin.zero_le j.castSucc)).trans_lt hsub.1.1,
        hsub.1.2.trans_le (hw_mono.monotone (Fin.le_last j.succ))⟩, hsub.2⟩
  · obtain ⟨x₀, hx₀_Icc, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hcont
    obtain ⟨x_min, hx_min, heq⟩ := hext_mem x₀ hx₀_Icc fun j hx ↦
      (hderiv_piece j x₀ hx).deriv.trans
        ((hx₀_min.isLocalMin (hnhds j x₀ hx)).hasDerivAt_eq_zero (hderiv_piece j x₀ hx))
    exact ⟨x_min, hx_min, fun y hy ↦ by dsimp only [P] at heq; rw [heq]; exact hx₀_min hy⟩
  · obtain ⟨x₀, hx₀_Icc, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hcont
    obtain ⟨x_max, hx_max, heq⟩ := hext_mem x₀ hx₀_Icc fun j hx ↦
      (hderiv_piece j x₀ hx).deriv.trans
        ((hx₀_max.isLocalMax (hnhds j x₀ hx)).hasDerivAt_eq_zero (hderiv_piece j x₀ hx))
    exact ⟨x_max, hx_max, fun y hy ↦ by dsimp only [P] at heq; rw [heq]; exact hx₀_max hy⟩

private lemma phaseProfile_of_set_subdiv (ℓ m : ℕ) (Fset : Set ℝ) (hF_fin : Fset.Finite) {a b : ℝ}
    (ha : a ∈ Fset) (hb : b ∈ Fset) (hab : a < b) (hsub : ∀ x ∈ Fset, a ≤ x ∧ x ≤ b)
    (ha_pos : 0 < a) (hper : b = Real.goldenRatio ^ 4 * a) (hF_q : ∀ x ∈ Fset, InQSqrt5 x)
    (hgap : ∀ ⦃u v : ℝ⦄, a ≤ u → v ≤ b → u < v → Set.Ioo u v ∩ Fset = ∅ →
      ∃ p q : ℝ, InQSqrt5 p ∧ InQSqrt5 q ∧
        ∀ y ∈ Set.Icc u v, phaseIntegrand ℓ m y = p * y + q) :
    ∃ (M : ℕ) (w : Fin (M + 1) → ℝ),
      1 ≤ M ∧ StrictMono w ∧ w 0 = a ∧ w (Fin.last M) = b ∧ SubdivProfileProp ℓ m M w := by
  classical
  obtain ⟨M, w, hM1, hw_mono, hw0, hwLast, hrange, hdisj⟩ := orderEmb_endpoints_eq hF_fin.toFinset
    (hF_fin.mem_toFinset.mpr ha) (hF_fin.mem_toFinset.mpr hb) hab
    fun x hx ↦ hsub x (hF_fin.mem_toFinset.mp hx)
  rw [hF_fin.coe_toFinset] at hrange hdisj
  have hpiece : ∀ j : Fin M, ∃ p q : ℝ, InQSqrt5 p ∧ InQSqrt5 q ∧
      ∀ v ∈ Set.Icc (w j.castSucc) (w j.succ), phaseIntegrand ℓ m v = p * v + q := fun j ↦
    hgap (hw0 ▸ hw_mono.monotone (Fin.zero_le j.castSucc))
      (hwLast ▸ hw_mono.monotone (Fin.le_last j.succ)) (hw_mono j.castSucc_lt_succ) (hdisj j)
  let p : Fin M → ℝ := fun j ↦ Classical.choose (hpiece j)
  let q : Fin M → ℝ := fun j ↦ Classical.choose (Classical.choose_spec (hpiece j))
  exact ⟨M, w, hM1, hw_mono, hw0, hwLast, phaseProfile_piecewise_of_integrand_subdiv hM1 w
    (hw0 ▸ ha_pos) hw_mono (by rw [hw0, hwLast, hper])
    (fun j ↦ hF_q (w j) (hrange ▸ Set.mem_range_self j)) p q
    (fun j ↦ (Classical.choose_spec (Classical.choose_spec (hpiece j))).1)
    (fun j ↦ (Classical.choose_spec (Classical.choose_spec (hpiece j))).2.1)
    (fun j ↦ (Classical.choose_spec (Classical.choose_spec (hpiece j))).2.2)⟩

/-- Piecewise rational-algebraic structure on the fundamental period `[φ ^ (-3), φ]`:
`P_{ℓ, m}(λ) = A λ + B + C / λ` with algebraic coefficients on each piece of a finite
subdivision, and extrema attained at subdivision endpoints together with at most one interior
critical point per nonconstant piece. -/
theorem phaseProfile_piecewise_rational_algebraic_fund (ℓ m : ℕ) :
    ∃ (M : ℕ) (w : Fin (M + 1) → ℝ),
      1 ≤ M ∧ StrictMono w ∧ w 0 = Real.goldenRatio ^ (-3 : ℤ) ∧
      w (Fin.last M) = Real.goldenRatio ∧
      (∀ j : Fin M, ∃ A B C : ℝ, IsAlgebraic ℚ A ∧ IsAlgebraic ℚ B ∧ IsAlgebraic ℚ C ∧
        (∀ lam ∈ Set.Icc (w j.castSucc) (w j.succ),
          phaseProfile ℓ m lam = A * lam + B + C / lam) ∧
        (¬ (∀ x ∈ Set.Icc (w j.castSucc) (w j.succ),
            phaseProfile ℓ m x = phaseProfile ℓ m (w j.castSucc)) →
          {lam ∈ Set.Ioo (w j.castSucc) (w j.succ) |
            deriv (phaseProfile ℓ m) lam = 0}.Subsingleton)) ∧
      (∃ S : Finset ℝ, (S : Set ℝ) ⊆ Set.Icc (w 0) (w (Fin.last M)) ∧
        (∀ j : Fin M, ((S : Set ℝ) ∩ Set.Ioo (w j.castSucc) (w j.succ)).Subsingleton) ∧
        (∀ j : Fin M,
          (∀ x ∈ Set.Icc (w j.castSucc) (w j.succ),
            phaseProfile ℓ m x = phaseProfile ℓ m (w j.castSucc)) →
          (S : Set ℝ) ∩ Set.Ioo (w j.castSucc) (w j.succ) = ∅) ∧
        ((S : Set ℝ) ⊆ Set.range w ∪
          {lam ∈ Set.Ioo (w 0) (w (Fin.last M)) | deriv (phaseProfile ℓ m) lam = 0}) ∧
        (∃ x_min ∈ S, IsMinOn (phaseProfile ℓ m) (Set.Icc (w 0) (w (Fin.last M))) x_min) ∧
        (∃ x_max ∈ S, IsMaxOn (phaseProfile ℓ m) (Set.Icc (w 0) (w (Fin.last M))) x_max)) :=
  phaseProfile_of_set_subdiv ℓ m (fundBreakpoints m) (fundBreakpoints_finite m)
    (Or.inl ⟨alphaConst, alphaConst_mem_breakpointSet m, leftPreimage_alphaConst⟩)
    (Or.inr ⟨alphaConst, alphaConst_mem_breakpointSet m, rightPreimage_alphaConst⟩)
    (by conv_rhs => rw [← zpow_one φ]
        exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num))
    (fun _ hx ↦ fundBreakpoints_subset_Icc hx) (zpow_pos Real.goldenRatio_pos _)
    phi_pow4_mul_zpow_neg3.symm (fun _ hx ↦ fundBreakpoints_inQSqrt5 hx)
    (fun _ _ ha hb hab hd ↦ phaseIntegrand_affine_on_fund_gap ℓ m ha hb hab hd)

private noncomputable def periodBreakpoints (m : ℕ) : Set ℝ :=
  {1, Real.goldenRatio ^ 4} ∪ (fundBreakpoints m ∩ Set.Ici 1) ∪
    ((fun x ↦ Real.goldenRatio ^ 4 * x) '' (fundBreakpoints m ∩ Set.Iic 1))

private lemma periodBreakpoints_finite (m : ℕ) : (periodBreakpoints m).Finite :=
  ((Set.Finite.insert _ (Set.finite_singleton _)).union
    ((fundBreakpoints_finite m).inter_of_left _)).union
    (((fundBreakpoints_finite m).inter_of_left _).image _)

private lemma periodBreakpoints_inQSqrt5 {m : ℕ} {x : ℝ} (hx : x ∈ periodBreakpoints m) :
    InQSqrt5 x := by
  rcases hx with ((rfl | rfl) | ⟨hxF, _⟩) | ⟨y, ⟨hyF, _⟩, rfl⟩
  · exact inQSqrt5_one
  · exact inQSqrt5_pow inQSqrt5_goldenRatio 4
  · exact fundBreakpoints_inQSqrt5 hxF
  · exact inQSqrt5_mul (inQSqrt5_pow inQSqrt5_goldenRatio 4) (fundBreakpoints_inQSqrt5 hyF)

private lemma periodBreakpoints_subset_Icc {m : ℕ} {x : ℝ} (hx : x ∈ periodBreakpoints m) :
    x ∈ Set.Icc (1 : ℝ) (Real.goldenRatio ^ 4) := by
  have hphi1 : (1 : ℝ) < φ := Real.one_lt_goldenRatio
  have hphi4_ge : φ ≤ φ ^ 4 := by
    calc φ = φ ^ 1 := (pow_one φ).symm
      _ ≤ φ ^ 4 := pow_le_pow_right₀ hphi1.le (by decide)
  have hphi4_gt1 : (1 : ℝ) < φ ^ 4 := one_lt_pow₀ hphi1 (by decide)
  rcases hx with ((rfl | rfl) | ⟨hxF, hx1⟩) | ⟨y, ⟨hyF, hy1⟩, rfl⟩
  · exact ⟨le_rfl, hphi4_gt1.le⟩
  · exact ⟨hphi4_gt1.le, le_rfl⟩
  · exact ⟨hx1, (fundBreakpoints_subset_Icc hxF).2.trans hphi4_ge⟩
  · have hy_lo : φ ^ (-3 : ℤ) ≤ y := (fundBreakpoints_subset_Icc hyF).1
    exact ⟨calc (1 : ℝ) ≤ φ := hphi1.le
      _ = φ ^ 4 * φ ^ (-3 : ℤ) := phi_pow4_mul_zpow_neg3.symm
      _ ≤ φ ^ 4 * y := by gcongr,
      mul_le_of_le_one_right (pow_nonneg Real.goldenRatio_pos.le 4) hy1⟩

/-- Piecewise rational-algebraic structure on the multiplicative period `[1, φ ^ 4]`:
`P_{ℓ, m}(λ) = A λ + B + C / λ` with algebraic coefficients on each piece of a finite
subdivision of `[1, φ ^ 4]`, and extrema attained at subdivision endpoints together with at most
one interior critical point per nonconstant piece. -/
theorem phaseProfile_piecewise_rational_algebraic (ℓ m : ℕ) :
    ∃ (M : ℕ) (w : Fin (M + 1) → ℝ),
      1 ≤ M ∧ StrictMono w ∧ w 0 = 1 ∧ w (Fin.last M) = Real.goldenRatio ^ 4 ∧
      (∀ j : Fin M, ∃ A B C : ℝ, IsAlgebraic ℚ A ∧ IsAlgebraic ℚ B ∧ IsAlgebraic ℚ C ∧
        (∀ lam ∈ Set.Icc (w j.castSucc) (w j.succ),
          phaseProfile ℓ m lam = A * lam + B + C / lam) ∧
        (¬ (∀ x ∈ Set.Icc (w j.castSucc) (w j.succ),
            phaseProfile ℓ m x = phaseProfile ℓ m (w j.castSucc)) →
          {lam ∈ Set.Ioo (w j.castSucc) (w j.succ) |
            deriv (phaseProfile ℓ m) lam = 0}.Subsingleton)) ∧
      (∃ S : Finset ℝ, (S : Set ℝ) ⊆ Set.Icc (w 0) (w (Fin.last M)) ∧
        (∀ j : Fin M, ((S : Set ℝ) ∩ Set.Ioo (w j.castSucc) (w j.succ)).Subsingleton) ∧
        (∀ j : Fin M,
          (∀ x ∈ Set.Icc (w j.castSucc) (w j.succ),
            phaseProfile ℓ m x = phaseProfile ℓ m (w j.castSucc)) →
          (S : Set ℝ) ∩ Set.Ioo (w j.castSucc) (w j.succ) = ∅) ∧
        ((S : Set ℝ) ⊆ Set.range w ∪
          {lam ∈ Set.Ioo (w 0) (w (Fin.last M)) | deriv (phaseProfile ℓ m) lam = 0}) ∧
        (∃ x_min ∈ S, IsMinOn (phaseProfile ℓ m) (Set.Icc (w 0) (w (Fin.last M))) x_min) ∧
        (∃ x_max ∈ S, IsMaxOn (phaseProfile ℓ m) (Set.Icc (w 0) (w (Fin.last M))) x_max)) := by
  have hphiP : φ ∈ periodBreakpoints m := Or.inl (Or.inr
    ⟨Or.inr ⟨alphaConst, alphaConst_mem_breakpointSet m, rightPreimage_alphaConst⟩,
      Real.one_lt_goldenRatio.le⟩)
  refine phaseProfile_of_set_subdiv ℓ m (periodBreakpoints m) (periodBreakpoints_finite m)
    (Or.inl (Or.inl (Or.inl rfl))) (Or.inl (Or.inl (Or.inr rfl)))
    (one_lt_pow₀ Real.one_lt_goldenRatio (by decide)) (fun _ hx ↦ periodBreakpoints_subset_Icc hx)
    zero_lt_one (mul_one _).symm (fun _ hx ↦ periodBreakpoints_inQSqrt5 hx) ?_
  intro a b ha1 hb4 hab hdisj
  have hsplit : b ≤ φ ∨ φ ≤ a := by
    by_contra hnot; push Not at hnot
    have hmem : φ ∈ Set.Ioo a b ∩ periodBreakpoints m := ⟨⟨hnot.2, hnot.1⟩, hphiP⟩
    rw [hdisj] at hmem; exact hmem
  rcases hsplit with hble | hale
  · have hle1 : φ ^ (-3 : ℤ) ≤ 1 := by
      rw [← zpow_zero φ]
      exact (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
    have hfund_disj : Set.Ioo a b ∩ fundBreakpoints m = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hx1, hx2⟩ hxF
      have hmem : x ∈ Set.Ioo a b ∩ periodBreakpoints m :=
        ⟨⟨hx1, hx2⟩, Or.inl (Or.inr ⟨hxF, ha1.trans hx1.le⟩)⟩
      rw [hdisj] at hmem; exact hmem
    exact phaseIntegrand_affine_on_fund_gap ℓ m (hle1.trans ha1) hble hab hfund_disj
  · let a' : ℝ := φ ^ (-4 : ℤ) * a; let b' : ℝ := φ ^ (-4 : ℤ) * b
    have hq4_pos : (0 : ℝ) < φ ^ (-4 : ℤ) := zpow_pos Real.goldenRatio_pos _
    have hmul4 : ∀ y : ℝ, φ ^ 4 * (φ ^ (-4 : ℤ) * y) = y := fun y ↦ by
      rw [← mul_assoc, mul_comm (φ ^ 4) (φ ^ (-4 : ℤ)), phi_zpow_neg4_mul_pow4, one_mul]
    have ha'_lo : φ ^ (-3 : ℤ) ≤ a' := by
      rw [show φ ^ (-3 : ℤ) = φ ^ (-4 : ℤ) * φ by
        conv_rhs => rhs; rw [← zpow_one φ]
        rw [← zpow_add₀ Real.goldenRatio_ne_zero]; norm_num]
      exact mul_le_mul_of_nonneg_left hale hq4_pos.le
    have hb'_le1 : b' ≤ 1 :=
      (mul_le_mul_of_nonneg_left hb4 hq4_pos.le).trans_eq phi_zpow_neg4_mul_pow4
    have hfund_disj : Set.Ioo a' b' ∩ fundBreakpoints m = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hx1, hx2⟩ hxF
      have hphi4_pos : (0 : ℝ) < φ ^ 4 := pow_pos Real.goldenRatio_pos 4
      have hmem : φ ^ 4 * x ∈ Set.Ioo a b ∩ periodBreakpoints m :=
        ⟨⟨by rw [← hmul4 a]; exact mul_lt_mul_of_pos_left hx1 hphi4_pos,
          by rw [← hmul4 b]; exact mul_lt_mul_of_pos_left hx2 hphi4_pos⟩,
         Or.inr ⟨x, ⟨hxF, hx2.le.trans hb'_le1⟩, rfl⟩⟩
      rw [hdisj] at hmem; exact hmem
    obtain ⟨p', q', hp'q, hq'q, haff'⟩ := phaseIntegrand_affine_on_fund_gap ℓ m ha'_lo
      (hb'_le1.trans Real.one_lt_goldenRatio.le) (mul_lt_mul_of_pos_left hab hq4_pos) hfund_disj
    refine ⟨p' * φ ^ (-4 : ℤ), q',
      inQSqrt5_mul hp'q (inQSqrt5_zpow inQSqrt5_goldenRatio (-4)), hq'q, fun v hv ↦ ?_⟩
    rw [← phaseIntegrand_mul_phi_zpow_four ℓ m (-1) ((zero_lt_one.trans_le ha1).trans_le hv.1),
      show 4 * (-1 : ℤ) = -4 by norm_num,
      haff' _ ⟨mul_le_mul_of_nonneg_left hv.1 hq4_pos.le,
        mul_le_mul_of_nonneg_left hv.2 hq4_pos.le⟩]; ring

end FiniteProfile

end Papers.arxiv_2608_19886
