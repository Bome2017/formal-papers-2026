module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12271.Assumptions

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Centered Covariance Identity, Non-Dominant Breaks, No-Rate Sharpness, and 2D SLLN Witness

Centered empirical covariance rank-one and Huygens–Steiner identities, three-segment non-existence
of a dominant breakpoint, shifting-jump impossibility of a universal convergence rate under
qualitative regimewise SLLN, and a non-degenerate two-dimensional straddling-window SLLN witness
under standard Lean axioms, following Section 2 of Hubeyb Gurdogan and Georg Menz, *A Sharp
Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation* (`arXiv:2609.12271`).

## Main declarations

- `empMean`, `empCov`, `posSemidef_empCov`, `empCov_eq_empSecondMoment_sub`, `empCov_union`
- `threeLevelOscSeries`, `genuine_breaks_threeLevelOscSeries`,
  `betweenSeparation_threeLevelOscSeries_eq_zero`, `not_isDominantBreakpoint_threeLevelOscSeries`
- `shiftingJumpSeries`, `hasRegimeSLLN_shiftingJumpSeries`,
  `hasPosDefSecondMoment_shiftingJumpSeries`, `isMinOn_qmlObj_shiftingJumpSeries_iff`,
  `abs_minimizer_sub_shift_lt_inv`, `no_universal_rate_qml`
- `straddlingLatentSeq`, `straddlingWindowSeries`, `straddlingSigmaLe`, `straddlingSigmaGt`,
  `hasRegimeSLLN_straddlingWindowSeries`, `straddling_window_joint_witness`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`ass:generating_data`, `def:pathwise_breakpoint`, `rem:second_moment_vs_covariance`, `rem:no_rate`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_12271

private lemma tendsto_inv_natCast : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_div_macroBlock_card_zero {f : ℕ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) (hf : Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ f n / (macroBlock n u v).card) atTop (𝓝 0) := by
  have h := Tendsto.div hf (tendsto_card_macroBlock_div hu huv.le hv) (sub_pos.mpr huv).ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [macroBlock_nonempty_eventually hu huv hv, eventually_ge_atTop 1] with n hne hn1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : ((macroBlock n u v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  change (f n / (n : ℝ)) / (((macroBlock n u v).card : ℝ) / (n : ℝ)) = _
  field_simp [hn0, hc0]

/-! ### 1. Centered Empirical Covariance and Rank-One Decomposition -/

section EmpCovSection
variable {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)

/-- Empirical block sample mean `ȳ_{a:b}` on `macroBlock n a b`. -/
def empMean (n : ℕ) (a b : ℝ) : Fin q → ℝ :=
  ((macroBlock n a b).card : ℝ)⁻¹ • ∑ t ∈ macroBlock n a b, y n t

theorem empMean_def (n : ℕ) (a b : ℝ) :
    empMean y n a b = ((macroBlock n a b).card : ℝ)⁻¹ • ∑ t ∈ macroBlock n a b, y n t := by rfl

@[simp, grind =] theorem empMean_apply (n : ℕ) (a b : ℝ) (i : Fin q) :
    empMean y n a b i = ((macroBlock n a b).card : ℝ)⁻¹ * ∑ t ∈ macroBlock n a b, y n t i := by
  simp [empMean_def]

/-- Centered empirical block covariance matrix `Σ̂_{a:b}^cov` on `macroBlock n a b`. -/
def empCov (n : ℕ) (a b : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  ((macroBlock n a b).card : ℝ)⁻¹ • ∑ t ∈ macroBlock n a b,
    Matrix.vecMulVec (y n t - empMean y n a b) (y n t - empMean y n a b)

theorem empCov_def (n : ℕ) (a b : ℝ) : empCov y n a b = ((macroBlock n a b).card : ℝ)⁻¹ •
    ∑ t ∈ macroBlock n a b, Matrix.vecMulVec (y n t - empMean y n a b)
      (y n t - empMean y n a b) := by rfl

/-- Representation of `empCov` as `TauCeti.sampleSecondMoment` of centered block observations. -/
theorem empCov_eq_sampleSecondMoment (n : ℕ) (a b : ℝ) : empCov y n a b =
    TauCeti.sampleSecondMoment (fun t : macroBlock n a b ↦ y n t.1 - empMean y n a b) :=
  (sampleSecondMoment_finset_eq (fun t ↦ y n t - empMean y n a b) (macroBlock n a b)).symm

/-- Every centered empirical block covariance matrix is symmetric/Hermitian. -/
theorem isHermitian_empCov (n : ℕ) (a b : ℝ) : (empCov y n a b).IsHermitian :=
  empCov_eq_sampleSecondMoment y n a b ▸ TauCeti.isHermitian_sampleSecondMoment _

/-- Every centered empirical block covariance matrix is positive semidefinite. -/
theorem posSemidef_empCov (n : ℕ) (a b : ℝ) : (empCov y n a b).PosSemidef :=
  empCov_eq_sampleSecondMoment y n a b ▸ TauCeti.posSemidef_sampleSecondMoment _

/-- Rank-one identity expressing `empCov` as `empSecondMoment` minus `vecMulVec` of `empMean`. -/
theorem empCov_eq_empSecondMoment_sub (n : ℕ) (a b : ℝ) : empCov y n a b =
    empSecondMoment y n a b - Matrix.vecMulVec (empMean y n a b) (empMean y n a b) := by
  rcases (macroBlock n a b).eq_empty_or_nonempty with hempty | hne
  · rw [empCov_def, empSecondMoment_eq_inv_card_smul_sum, empMean_def, hempty]; simp
  · have hcard : ((macroBlock n a b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hsum_mean : ∀ i : Fin q, ∑ t ∈ macroBlock n a b, y n t i =
        ((macroBlock n a b).card : ℝ) * empMean y n a b i := fun i ↦ by
      rw [empMean_apply, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    rw [empCov_def, empSecondMoment_eq_inv_card_smul_sum]; ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, smul_eq_mul]
    set S := macroBlock n a b; set μ := empMean y n a b
    have h1 : ∑ t ∈ S, y n t i * μ j = (S.card : ℝ) * μ i * μ j := by
      rw [← Finset.sum_mul, hsum_mean i]
    have h2 : ∑ t ∈ S, μ i * y n t j = μ i * ((S.card : ℝ) * μ j) := by
      rw [← Finset.mul_sum, hsum_mean j]
    have hexp : ∑ t ∈ S, (y n t i - μ i) * (y n t j - μ j) =
        (∑ t ∈ S, y n t i * y n t j) - (S.card : ℝ) * (μ i * μ j) := by
      rw [Finset.sum_congr rfl (fun t _ ↦ show (y n t i - μ i) * (y n t j - μ j) =
          (y n t i * y n t j - y n t i * μ j) + (μ i * μ j - μ i * y n t j) by ring),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2,
        Finset.sum_const, nsmul_eq_mul]; ring
    rw [hexp, mul_sub, inv_mul_cancel_left₀ hcard]

/-- Convex decomposition of `empMean y n a c` across adjacent nonempty blocks `(a, b)`, `(b, c)`. -/
theorem empMean_union (n : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hL : (macroBlock n a b).Nonempty) (hR : (macroBlock n b c).Nonempty) : empMean y n a c =
      (((macroBlock n a b).card : ℝ) /
          (((macroBlock n a b).card : ℝ) + (macroBlock n b c).card)) • empMean y n a b +
        (((macroBlock n b c).card : ℝ) /
          (((macroBlock n a b).card : ℝ) + (macroBlock n b c).card)) • empMean y n b c := by
  have hdisj : Disjoint (macroBlock n a b) (macroBlock n b c) := macroBlock_disjoint n le_rfl
  have hcL : ((macroBlock n a b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.card_pos.ne'
  have hcR : ((macroBlock n b c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.card_pos.ne'
  have hsumL : ∑ t ∈ macroBlock n a b, y n t = ((macroBlock n a b).card : ℝ) • empMean y n a b := by
    rw [empMean_def, smul_smul, mul_inv_cancel₀ hcL, one_smul]
  have hsumR : ∑ t ∈ macroBlock n b c, y n t = ((macroBlock n b c).card : ℝ) • empMean y n b c := by
    rw [empMean_def, smul_smul, mul_inv_cancel₀ hcR, one_smul]
  rw [empMean_def, ← macroBlock_union n hab hbc, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
    Finset.sum_union hdisj, hsumL, hsumR, smul_add, smul_smul, smul_smul, inv_mul_eq_div,
    inv_mul_eq_div]

/-- Huygens–Steiner decomposition of `empCov y n a c` across adjacent nonempty blocks `(a, b)` and
`(b, c)`, exhibiting the nonnegative rank-one between-means correction. -/
theorem empCov_union (n : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hL : (macroBlock n a b).Nonempty) (hR : (macroBlock n b c).Nonempty) :
    let w : ℝ := ((macroBlock n a b).card : ℝ) /
      (((macroBlock n a b).card : ℝ) + (macroBlock n b c).card)
    empCov y n a c = w • empCov y n a b + (1 - w) • empCov y n b c +
      (w * (1 - w)) • Matrix.vecMulVec (empMean y n a b - empMean y n b c)
        (empMean y n a b - empMean y n b c) := by
  dsimp only
  have htot : ((macroBlock n a b).card : ℝ) + (macroBlock n b c).card ≠ 0 :=
    (add_pos (Nat.cast_pos.mpr hL.card_pos) (Nat.cast_pos.mpr hR.card_pos)).ne'
  rw [empCov_eq_empSecondMoment_sub y n a c, empCov_eq_empSecondMoment_sub y n a b,
    empCov_eq_empSecondMoment_sub y n b c, empSecondMoment_union y n hab hbc hL hR,
    empMean_union y n hab hbc hL hR]; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [htot]; ring

end EmpCovSection

/-! ### 2. Three-Segment Series Without a Dominant Breakpoint -/

/-- Scalar three-segment time series taking level `√a` on `[0, 1/3)`, `√b` on `[1/3, 2/3)`, and
`√a` on `[2/3, 1)`. -/
def threeLevelOscSeries (a b : ℝ) (n : ℕ) (t : Fin n) : Fin 1 → ℝ :=
  if (t : ℕ) < Nat.floor ((1 / 3 : ℝ) * (n : ℝ)) then fun _ ↦ Real.sqrt a
  else if (t : ℕ) < Nat.floor ((2 / 3 : ℝ) * (n : ℝ)) then fun _ ↦ Real.sqrt b
  else fun _ ↦ Real.sqrt a

theorem threeLevelOscSeries_def (a b : ℝ) (n : ℕ) (t : Fin n) : threeLevelOscSeries a b n t =
    if (t : ℕ) < Nat.floor ((1 / 3 : ℝ) * (n : ℝ)) then fun _ ↦ Real.sqrt a
    else if (t : ℕ) < Nat.floor ((2 / 3 : ℝ) * (n : ℝ)) then fun _ ↦ Real.sqrt b
    else fun _ ↦ Real.sqrt a := by rfl

@[simp, grind =] theorem threeLevelOscSeries_apply (a b : ℝ) (n : ℕ) (t : Fin n) (i : Fin 1) :
    threeLevelOscSeries a b n t i =
      if (t : ℕ) < Nat.floor ((1 / 3 : ℝ) * (n : ℝ)) then Real.sqrt a
      else if (t : ℕ) < Nat.floor ((2 / 3 : ℝ) * (n : ℝ)) then Real.sqrt b
      else Real.sqrt a := by rw [threeLevelOscSeries_def]; split_ifs <;> rfl

private lemma empSecondMoment_const_val {y : ∀ n : ℕ, Fin n → Fin 1 → ℝ} {n : ℕ} {u v c : ℝ}
    (hne : (macroBlock n u v).Nonempty) (hval : ∀ t ∈ macroBlock n u v, y n t = fun _ ↦ c) :
    empSecondMoment y n u v = (c * c) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hcard : ((macroBlock n u v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hterm : ∀ t ∈ macroBlock n u v,
      Matrix.vecMulVec (y n t) (y n t) = (c * c) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun t ht ↦ by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, hval t ht]; simp [Matrix.vecMulVec_apply]
  rw [empSecondMoment_eq_inv_card_smul_sum, Finset.sum_congr rfl hterm, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

private lemma empSecondMoment_threeLevelOsc_left {a b u v : ℝ} {n : ℕ}
    (hne : (macroBlock n u v).Nonempty) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1 / 3) :
    empSecondMoment (threeLevelOscSeries a b) n u v =
      (Real.sqrt a * Real.sqrt a) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine empSecondMoment_const_val hne fun t ht ↦ ?_
  have hlt := lt_floor_of_mem_macroBlock_of_inLeftRegime (inLeftRegime_iff.mpr ⟨hu, huv, hv⟩) ht
  ext i; rw [threeLevelOscSeries_apply]; split_ifs; rfl

private lemma empSecondMoment_threeLevelOsc_right {a b u v : ℝ} {n : ℕ}
    (hne : (macroBlock n u v).Nonempty) (hu : 2 / 3 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    empSecondMoment (threeLevelOscSeries a b) n u v =
      (Real.sqrt a * Real.sqrt a) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine empSecondMoment_const_val hne fun t ht ↦ ?_
  have hge2 := floor_le_of_mem_macroBlock_of_inRightRegime (inRightRegime_iff.mpr ⟨hu, huv, hv⟩) ht
  have hge1 := (Nat.floor_mono (mul_le_mul_of_nonneg_right
    (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) (Nat.cast_nonneg n))).trans hge2
  ext i; rw [threeLevelOscSeries_apply]; split_ifs with h1 h2
  · exact absurd h1 (not_lt_of_ge hge1)
  · exact absurd h2 (not_lt_of_ge hge2)
  · rfl

/-- Empirical second-moment convergence to `a • 1` on any macroscopic interval in `[0, 1/3]`. -/
theorem tendsto_empSecondMoment_threeLevelOscSeries_left (b : ℝ) {a u v : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1 / 3) :
    Tendsto (fun n ↦ empSecondMoment (threeLevelOscSeries a b) n u v) atTop
      (𝓝 (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [macroBlock_nonempty_eventually hu huv (hv.trans (by norm_num))] with n hne
  rw [empSecondMoment_threeLevelOsc_left hne hu huv hv, Real.mul_self_sqrt ha]

/-- Empirical second-moment convergence to `b • 1` on any macroscopic interval in `[1/3, 2/3]`. -/
theorem tendsto_empSecondMoment_threeLevelOscSeries_mid (a : ℝ) {b u v : ℝ}
    (hb : 0 ≤ b) (hu : 1 / 3 ≤ u) (huv : u < v) (hv : v ≤ 2 / 3) :
    Tendsto (fun n ↦ empSecondMoment (threeLevelOscSeries a b) n u v) atTop
      (𝓝 (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [macroBlock_nonempty_eventually (by linarith) huv (hv.trans (by norm_num))]
    with n hne
  rw [empSecondMoment_const_val hne (c := Real.sqrt b), Real.mul_self_sqrt hb]; intro t ht
  have hge := floor_le_of_mem_macroBlock_of_inRightRegime
    (inRightRegime_iff.mpr ⟨hu, huv, hv.trans (by norm_num)⟩) ht
  have hlt := lt_floor_of_mem_macroBlock_of_inLeftRegime
    (inLeftRegime_iff.mpr ⟨by linarith, huv, hv⟩) ht
  ext i; rw [threeLevelOscSeries_apply]; split_ifs with h1; · exact absurd h1 (not_lt_of_ge hge)
  rfl

/-- Empirical second-moment convergence to `a • 1` on any macroscopic interval in `[2/3, 1]`. -/
theorem tendsto_empSecondMoment_threeLevelOscSeries_right (b : ℝ) {a u v : ℝ}
    (ha : 0 ≤ a) (hu : 2 / 3 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Tendsto (fun n ↦ empSecondMoment (threeLevelOscSeries a b) n u v) atTop
      (𝓝 (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [macroBlock_nonempty_eventually (by linarith) huv hv] with n hne
  rw [empSecondMoment_threeLevelOsc_right hne hu huv hv, Real.mul_self_sqrt ha]

/-- When `0 ≤ a`, `0 ≤ b`, and `a ≠ b`, `threeLevelOscSeries a b` exhibits two genuine macroscopic
second-moment regime changes at `1 / 3` and `2 / 3`. -/
theorem genuine_breaks_threeLevelOscSeries {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    Tendsto (fun n ↦ empSecondMoment (threeLevelOscSeries a b) n 0 (1 / 3)) atTop
        (𝓝 (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      Tendsto (fun n ↦ empSecondMoment (threeLevelOscSeries a b) n (1 / 3) (2 / 3)) atTop
        (𝓝 (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      Tendsto (fun n ↦ empSecondMoment (threeLevelOscSeries a b) n (2 / 3) 1) atTop
        (𝓝 (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ b • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  ⟨tendsto_empSecondMoment_threeLevelOscSeries_left b ha le_rfl (by norm_num) le_rfl,
    tendsto_empSecondMoment_threeLevelOscSeries_mid a hb le_rfl (by norm_num) le_rfl,
    tendsto_empSecondMoment_threeLevelOscSeries_right b ha le_rfl (by norm_num) le_rfl,
    fun heq ↦ hab (by simpa using congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq)⟩

/-- Every candidate split `ξ ∈ (0, 1)` has zero between-regime separation on
`threeLevelOscSeries a b` because `(0, min ξ (1/3))` and `(max ξ (2/3), 1)` have identical
second-moment level on opposite sides of `ξ`. -/
theorem betweenSeparation_threeLevelOscSeries_eq_zero (a b : ℝ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    betweenSeparation (threeLevelOscSeries a b) ξ = 0 := by
  set u₁ := min ξ (1 / 3); set u₂ := max ξ (2 / 3)
  have hu₁_pos : 0 < u₁ := lt_min hξ.1 (by norm_num)
  have hu₂_lt : u₂ < 1 := max_lt hξ.2 (by norm_num)
  have hcr : CrossRegimePairs ξ 0 u₁ u₂ 1 := crossRegimePairs_iff.mpr
    ⟨inLeftRegime_iff.mpr ⟨le_rfl, hu₁_pos, min_le_left _ _⟩,
      inRightRegime_iff.mpr ⟨le_max_left _ _, hu₂_lt, le_rfl⟩⟩
  refine le_antisymm ((betweenSeparation_le (threeLevelOscSeries a b) hcr).trans ?_)
    (betweenSeparation_nonneg (threeLevelOscSeries a b) ξ)
  open scoped Matrix.Norms.Frobenius in
  have hev : ∀ᶠ n : ℕ in atTop, (‖empSecondMoment (threeLevelOscSeries a b) n 0 u₁ -
      empSecondMoment (threeLevelOscSeries a b) n u₂ 1‖ : EReal) = 0 := by
    filter_upwards [macroBlock_nonempty_eventually le_rfl hu₁_pos
      ((min_le_left ξ (1 / 3)).trans hξ.2.le),
      macroBlock_nonempty_eventually (hξ.1.le.trans (le_max_left ξ (2 / 3))) hu₂_lt le_rfl]
      with n hnL hnR
    rw [empSecondMoment_threeLevelOsc_left hnL le_rfl hu₁_pos (min_le_right _ _),
      empSecondMoment_threeLevelOsc_right hnR (le_max_right _ _) hu₂_lt le_rfl,
      sub_self, norm_zero, EReal.coe_zero]
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- No point `ξ ∈ (0, 1)` is a dominant breakpoint of `threeLevelOscSeries a b`. -/
theorem not_isDominantBreakpoint_threeLevelOscSeries (a b : ℝ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    ¬ IsDominantBreakpoint (threeLevelOscSeries a b) ξ := by
  rw [isDominantBreakpoint_iff, betweenSeparation_threeLevelOscSeries_eq_zero a b hξ, not_lt]
  exact withinSeparation_nonneg (threeLevelOscSeries a b) hξ

/-! ### 3. Shifting-Jump Counterexample Against Universal Convergence Rates -/

/-- Scalar two-level triangular array jumping from `√a` to `√b` at `⌊(θ + δ n) n⌋`. -/
def shiftingJumpSeries (θ a b : ℝ) (δ : ℕ → ℝ) (n : ℕ) (t : Fin n) : Fin 1 → ℝ :=
  if (t : ℕ) < Nat.floor ((θ + δ n) * (n : ℝ)) then fun _ ↦ Real.sqrt a else fun _ ↦ Real.sqrt b

theorem shiftingJumpSeries_def (θ a b : ℝ) (δ : ℕ → ℝ) (n : ℕ) (t : Fin n) :
    shiftingJumpSeries θ a b δ n t = if (t : ℕ) < Nat.floor ((θ + δ n) * (n : ℝ))
      then fun _ ↦ Real.sqrt a else fun _ ↦ Real.sqrt b := by rfl

@[simp, grind =] theorem shiftingJumpSeries_apply (θ a b : ℝ) (δ : ℕ → ℝ) (n : ℕ) (t : Fin n)
    (i : Fin 1) : shiftingJumpSeries θ a b δ n t i =
      if (t : ℕ) < Nat.floor ((θ + δ n) * (n : ℝ)) then Real.sqrt a else Real.sqrt b := by
  rw [shiftingJumpSeries_def]; split_ifs <;> rfl

private lemma frobenius_norm_fin1_smul_one (c : ℝ) :
    open scoped Matrix.Norms.Frobenius in ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma spectralNorm_fin1_smul_one (c : ℝ) :
    Matrix.spectralNorm (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = |c| := by
  open scoped Matrix.Norms.Frobenius in
  refine le_antisymm ((Matrix.spectralNorm_le_frobenius_norm _).trans_eq
    (frobenius_norm_fin1_smul_one c)) ?_
  have h := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  rwa [Fintype.card_fin, Nat.cast_one, Real.sqrt_one, one_mul, ← Matrix.spectralNorm_eq_l2OpNorm,
    frobenius_norm_fin1_smul_one] at h

private lemma minEigenvalue_fin1_smul_one (c : ℝ)
    (hH : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian) : hH.minEigenvalue = c := by
  have heig : ∀ i : Fin 1, hH.eigenvalues i = c := fun i ↦ by
    have hv := hH.mulVec_eigenvectorBasis i; rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ (zero_ne_one (α := ℝ)) <| by
      simpa [show hH.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0]
        using hH.eigenvectorBasis.norm_eq_one i
    exact (smul_left_injective ℝ hne hv).symm
  obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  exact hi.symm.trans (heig i)

private lemma empSecondMoment_shiftingJumpSeries_decomp {θ a b : ℝ} {δ : ℕ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} {u v : ℝ} (hne : (macroBlock n u v).Nonempty) :
    let S₁ := (macroBlock n u v).filter fun t : Fin n ↦
      (t : ℕ) < Nat.floor ((θ + δ n) * (n : ℝ))
    empSecondMoment (shiftingJumpSeries θ a b δ) n u v =
      b • (1 : Matrix (Fin 1) (Fin 1) ℝ) + ((S₁.card : ℝ) / (macroBlock n u v).card) •
        ((a - b) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  classical
  dsimp only; set S := macroBlock n u v; set k := Nat.floor ((θ + δ n) * (n : ℝ))
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hterm : ∀ t ∈ S,
      Matrix.vecMulVec (shiftingJumpSeries θ a b δ n t) (shiftingJumpSeries θ a b δ n t) =
        b • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          if (t : ℕ) < k then (a - b) • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0 := fun t _ ↦ by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Matrix.vecMulVec_apply, shiftingJumpSeries_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    split_ifs <;> simp [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
  rw [empSecondMoment_eq_inv_card_smul_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hcard, one_smul,
    smul_smul, inv_mul_eq_div]

private lemma tendsto_abs_floor_shift_sub_div {θ : ℝ} {δ : ℕ → ℝ} (hθ : 0 < θ)
    (hδ : Tendsto δ atTop (𝓝 0)) : Tendsto (fun n : ℕ ↦
      |(Nat.floor ((θ + δ n) * (n : ℝ)) : ℝ) - (Nat.floor (θ * (n : ℝ)) : ℝ)| / (n : ℝ))
      atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦ |δ n| + (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hδ.abs.add tendsto_inv_natCast
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < θ + δ n :=
    (tendsto_const_nhds.add hδ).eventually (lt_mem_nhds (show (0 : ℝ) < θ + 0 by linarith))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _)
    (Nat.cast_nonneg _)) ?_ hup
  filter_upwards [hpos, eventually_ge_atTop 1] with n hθδ hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ hn_pos, abs_le]
  have h1 := Nat.floor_le (mul_nonneg hθδ.le hn_pos.le)
  have h2 := Nat.lt_floor_add_one ((θ + δ n) * (n : ℝ))
  have h3 := Nat.floor_le (mul_nonneg hθ.le hn_pos.le)
  have h4 := Nat.lt_floor_add_one (θ * (n : ℝ))
  have h5 : (|δ n| + (n : ℝ)⁻¹) * (n : ℝ) = |δ n| * (n : ℝ) + 1 := by field_simp [hn_pos.ne']
  exact ⟨by nlinarith [neg_le_abs (δ n)], by nlinarith [le_abs_self (δ n)]⟩

private lemma nat_sub_cast_le_abs (p q : ℕ) : ((p - q : ℕ) : ℝ) ≤ |(p : ℝ) - (q : ℝ)| := by
  rcases le_or_gt p q with hle | hlt
  · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; exact abs_nonneg _
  · rw [Nat.cast_sub hlt.le]; exact le_abs_self _

private lemma card_le_abs_sub_of_subset_Ico {n p q : ℕ} {S : Finset (Fin n)}
    (hsub : S.image Fin.val ⊆ Finset.Ico p q) : (S.card : ℝ) ≤ |(p : ℝ) - (q : ℝ)| := by
  have hle : S.card ≤ q - p := by
    simpa [Finset.card_image_of_injective _ Fin.val_injective] using Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hle).trans ((nat_sub_cast_le_abs _ _).trans_eq (abs_sub_comm _ _))

/-- For any shift `δ → 0` and `0 ≤ a, b` with `a ≠ b`, `shiftingJumpSeries θ a b δ` satisfies
regimewise SLLN `(A2)` at breakpoint `θ` with limits `a • 1` and `b • 1`. -/
theorem hasRegimeSLLN_shiftingJumpSeries {θ a b : ℝ} {δ : ℕ → ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) (hδ : Tendsto δ atTop (𝓝 0)) :
    HasRegimeSLLN (shiftingJumpSeries θ a b δ) θ
      (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hne_ab : (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ b • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    fun heq ↦ hab (by simpa using congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq)
  have hfl_diff := tendsto_abs_floor_shift_sub_div hθ.1 hδ
  refine (hasRegimeSLLN_def _ _ _ _).mpr ⟨Matrix.PosDef.one.posSemidef.smul ha,
    Matrix.PosDef.one.posSemidef.smul hb, hne_ab, ?_, ?_⟩
  · intro u v huv; rw [inLeftRegime_iff] at huv
    let S₂ := fun n : ℕ ↦ (macroBlock n u v).filter fun t : Fin n ↦
      ¬ (t : ℕ) < Nat.floor ((θ + δ n) * (n : ℝ))
    have hS₂_div : Tendsto (fun n : ℕ ↦ ((S₂ n).card : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun n ↦ div_le_div_of_nonneg_right (card_le_abs_sub_of_subset_Ico fun m hm ↦ ?_)
          (Nat.cast_nonneg _)) hfl_diff
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨ht_mem, ht_ge⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_Ico.mpr ⟨Nat.not_lt.mp ht_ge,
        lt_floor_of_mem_macroBlock_of_inLeftRegime (inLeftRegime_iff.mpr huv) ht_mem⟩
    have hratio := tendsto_div_macroBlock_card_zero huv.1 huv.2.1 (huv.2.2.trans hθ.2.le) hS₂_div
    have hlim : Tendsto (fun n : ℕ ↦ a • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (((S₂ n).card : ℝ) / (macroBlock n u v).card) •
          ((a - b) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) atTop
        (𝓝 (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
      simpa using
        tendsto_const_nhds.sub (hratio.smul_const ((a - b) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    refine hlim.congr' ?_
    filter_upwards [macroBlock_nonempty_eventually huv.1 huv.2.1 (huv.2.2.trans hθ.2.le)] with n hne
    classical
    rw [empSecondMoment_shiftingJumpSeries_decomp ha hb hne]
    set S₁ := (macroBlock n u v).filter fun t : Fin n ↦ (t : ℕ) < Nat.floor ((θ + δ n) * (n : ℝ))
    have hunion : S₁ ∪ S₂ n = macroBlock n u v := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]; tauto
    have hdisj : Disjoint S₁ (S₂ n) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hcard_sum : (S₁.card : ℝ) + (S₂ n).card = (macroBlock n u v).card := by
      exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
    have hc0 : ((macroBlock n u v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hw : (S₁.card : ℝ) / (macroBlock n u v).card =
        1 - ((S₂ n).card : ℝ) / (macroBlock n u v).card := by
      rw [eq_sub_iff_add_eq, ← add_div, hcard_sum, div_self hc0]
    rw [hw]; ext i j; simp; ring
  · intro u v huv; rw [inRightRegime_iff] at huv
    let S₁ := fun n : ℕ ↦ (macroBlock n u v).filter fun t : Fin n ↦
      (t : ℕ) < Nat.floor ((θ + δ n) * (n : ℝ))
    have hS₁_div : Tendsto (fun n : ℕ ↦ ((S₁ n).card : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun n ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hfl_diff
      refine (card_le_abs_sub_of_subset_Ico fun m hm ↦ ?_).trans_eq (abs_sub_comm _ _)
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨ht_mem, ht_lt⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_Ico.mpr ⟨floor_le_of_mem_macroBlock_of_inRightRegime
        (inRightRegime_iff.mpr huv) ht_mem, ht_lt⟩
    have hratio := tendsto_div_macroBlock_card_zero (hθ.1.le.trans huv.1) huv.2.1 huv.2.2 hS₁_div
    have hlim : Tendsto (fun n : ℕ ↦ b • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        (((S₁ n).card : ℝ) / (macroBlock n u v).card) •
          ((a - b) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) atTop
        (𝓝 (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
      simpa using
        tendsto_const_nhds.add (hratio.smul_const ((a - b) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    refine hlim.congr' ?_
    filter_upwards [macroBlock_nonempty_eventually (hθ.1.le.trans huv.1) huv.2.1 huv.2.2] with n hne
    exact (empSecondMoment_shiftingJumpSeries_decomp ha hb hne).symm

/-- Exact vanishing of `withinSeparation` for `shiftingJumpSeries θ a b δ` when `δ → 0`. -/
theorem withinSeparation_shiftingJumpSeries {θ a b : ℝ} {δ : ℕ → ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) (hδ : Tendsto δ atTop (𝓝 0)) :
    withinSeparation (shiftingJumpSeries θ a b δ) θ = 0 :=
  withinSeparation_eq_zero_of_hasRegimeSLLN _ hθ (hasRegimeSLLN_shiftingJumpSeries hθ ha hb hab hδ)

/-- Exact `betweenSeparation = |a - b|` for `shiftingJumpSeries θ a b δ` when `δ → 0`, independent
of the shift sequence `δ`. -/
theorem betweenSeparation_shiftingJumpSeries {θ a b : ℝ} {δ : ℕ → ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) (hδ : Tendsto δ atTop (𝓝 0)) :
    betweenSeparation (shiftingJumpSeries θ a b δ) θ = ((|a - b| : ℝ) : EReal) := by
  open scoped Matrix.Norms.Frobenius in
  rw [betweenSeparation_eq_of_hasRegimeSLLN _ hθ (hasRegimeSLLN_shiftingJumpSeries hθ ha hb hab hδ),
    ← sub_smul, frobenius_norm_fin1_smul_one, abs_sub_comm]

/-- Exact `spectralCeiling = max a b` for `shiftingJumpSeries θ a b δ` when `δ → 0`, independent of
`δ`. -/
theorem spectralCeiling_shiftingJumpSeries {θ a b : ℝ} {δ : ℕ → ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) (hδ : Tendsto δ atTop (𝓝 0)) :
    spectralCeiling (shiftingJumpSeries θ a b δ) θ = ((max a b : ℝ) : EReal) := by
  rw [spectralCeiling_eq_of_hasRegimeSLLN _ hθ (hasRegimeSLLN_shiftingJumpSeries hθ ha hb hab hδ),
    spectralNorm_fin1_smul_one, spectralNorm_fin1_smul_one, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Exact `spectralFloor = min a b` for `shiftingJumpSeries θ a b δ` when `δ → 0`, independent of
`δ`. -/
theorem spectralFloor_shiftingJumpSeries {θ a b : ℝ} {δ : ℕ → ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) (hδ : Tendsto δ atTop (𝓝 0)) :
    spectralFloor (shiftingJumpSeries θ a b δ) θ = ((min a b : ℝ) : EReal) := by
  have hA2 := hasRegimeSLLN_shiftingJumpSeries hθ ha hb hab hδ
  have hfl := spectralFloor_eq_of_hasRegimeSLLN (shiftingJumpSeries θ a b δ) hθ hA2
  dsimp only at hfl; rw [hfl, minEigenvalue_fin1_smul_one a, minEigenvalue_fin1_smul_one b]

/-- Positive-definiteness assumption `(PD)` holds for `shiftingJumpSeries θ a b δ` whenever `0 < a`,
`0 < b`, `a ≠ b`, and `δ → 0`. -/
theorem hasPosDefSecondMoment_shiftingJumpSeries {θ a b : ℝ} {δ : ℕ → ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hδ : Tendsto δ atTop (𝓝 0)) :
    HasPosDefSecondMoment (shiftingJumpSeries θ a b δ) θ := by
  rw [hasPosDefSecondMoment_iff, spectralFloor_shiftingJumpSeries hθ ha.le hb.le hab hδ,
    EReal.coe_pos]
  exact lt_min ha hb

private lemma det_fin1_smul_one (c : ℝ) : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = c := by simp

private lemma empSecondMoment_grid_const {y : ∀ m : ℕ, Fin m → Fin 1 → ℝ} {n l r : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hlr : l < r) (hrn : r ≤ n)
    (hval : ∀ t : Fin n, l ≤ (t : ℕ) → (t : ℕ) < r → y n t = fun _ ↦ Real.sqrt u) :
    (macroBlock n ((l : ℝ) / n) ((r : ℝ) / n)).Nonempty ∧
      empSecondMoment y n ((l : ℝ) / n) ((r : ℝ) / n) = u • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfl : ∀ m : ℕ, Nat.floor (((m : ℝ) / n) * (n : ℝ)) = m := fun m ↦ by
    rw [div_mul_cancel₀ _ hn0, Nat.floor_natCast]
  have hne : (macroBlock n ((l : ℝ) / n) ((r : ℝ) / n)).Nonempty :=
    ⟨⟨l, by omega⟩, (mem_macroBlock_iff n _ _ _).mpr ⟨by simp [hfl], by simp [hfl, hlr]⟩⟩
  refine ⟨hne, ?_⟩
  rw [empSecondMoment_const_val hne (c := Real.sqrt u), Real.mul_self_sqrt hu]; intro t ht
  obtain ⟨h1, h2⟩ := (mem_macroBlock_iff n _ _ t).mp ht
  exact hval t (by simpa [hfl] using h1) (by simpa [hfl] using h2)

private lemma empSecondMoment_shiftingJump_grid_left {θ a b : ℝ} {δ : ℕ → ℝ} {n l r : ℕ}
    (ha : 0 ≤ a) (hlr : l < r) (hrn : r ≤ n) (hr_le : r ≤ Nat.floor ((θ + δ n) * (n : ℝ))) :
    (macroBlock n ((l : ℝ) / n) ((r : ℝ) / n)).Nonempty ∧
      empSecondMoment (shiftingJumpSeries θ a b δ) n ((l : ℝ) / n) ((r : ℝ) / n) =
        a • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  empSecondMoment_grid_const ha hlr hrn fun t _ htr ↦ by
    ext i; simp [shiftingJumpSeries_apply, lt_of_lt_of_le htr hr_le]

private lemma empSecondMoment_shiftingJump_grid_right {θ a b : ℝ} {δ : ℕ → ℝ} {n l r : ℕ}
    (hb : 0 ≤ b) (hlr : l < r) (hrn : r ≤ n) (hl_ge : Nat.floor ((θ + δ n) * (n : ℝ)) ≤ l) :
    (macroBlock n ((l : ℝ) / n) ((r : ℝ) / n)).Nonempty ∧
      empSecondMoment (shiftingJumpSeries θ a b δ) n ((l : ℝ) / n) ((r : ℝ) / n) =
        b • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  empSecondMoment_grid_const hb hlr hrn fun t hlt _ ↦ by
    ext i; simp [shiftingJumpSeries_apply, not_lt_of_ge (hl_ge.trans hlt)]

private lemma strict_log_convex_fin1 {a b ε α β : ℝ} (haε : 0 < a + ε) (hbε : 0 < b + ε)
    (hab : a ≠ b) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    ((α • (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) + β • (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))) +
        ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = α * (a + ε) + β * (b + ε) ∧
      α * Real.log (a + ε) + β * Real.log (b + ε) < Real.log (α * (a + ε) + β * (b + ε)) := by
  have hmat : (α • (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
      β • (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))) + ε • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (α * (a + ε) + β * (b + ε)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc α * (a * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j) +
          β * (b * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j) +
          ε * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j
        = (α * a + β * b + (α + β) * ε) * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by rw [hαβ]; ring
      _ = (α * (a + ε) + β * (b + ε)) * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by ring
  rw [hmat, det_fin1_smul_one]
  refine ⟨rfl, ?_⟩
  simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr haε) (mem_Ioi.mpr hbε)
    (fun h ↦ hab (by linarith)) hα hβ hαβ

/-- At every finite sample size `n` with interior jump `1 ≤ ⌊(θ + δ n) n⌋ ≤ n - 1`, the shifted
grid point `⌊(θ + δ n) n⌋ / n` belongs to `fullGrid n` and strictly minimizes `qmlObj` over all
other points of `fullGrid n`. -/
theorem qmlObj_shiftingJumpSeries_lt_of_ne (θ : ℝ) {a b ε : ℝ} (δ : ℕ → ℝ) {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hε : 0 ≤ ε)
    (hk1 : 1 ≤ Nat.floor ((θ + δ n) * (n : ℝ)))
    (hkn : Nat.floor ((θ + δ n) * (n : ℝ)) ≤ n - 1) :
    let ν_n : ℝ := (Nat.floor ((θ + δ n) * (n : ℝ)) : ℝ) / (n : ℝ)
    ν_n ∈ fullGrid n ∧ ∀ ν ∈ fullGrid n, ν ≠ ν_n →
      qmlObj (shiftingJumpSeries θ a b δ) ε n ν_n <
        qmlObj (shiftingJumpSeries θ a b δ) ε n ν := by
  dsimp only; set ks := Nat.floor ((θ + δ n) * (n : ℝ)); set ν_n : ℝ := (ks : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hfl_k : ∀ m : ℕ, Nat.floor (((m : ℝ) / (n : ℝ)) * (n : ℝ)) = m := fun m ↦ by
    rw [div_mul_cancel₀ _ hn0, Nat.floor_natCast]
  have h0_eq : ((0 : ℕ) : ℝ) / n = 0 := by simp
  have h1_eq : (n : ℝ) / n = 1 := div_self hn0
  refine ⟨by rw [fullGrid_def]; exact ⟨ks, hk1, hkn, rfl⟩, fun ν hν hne ↦ ?_⟩
  rw [fullGrid_def] at hν; obtain ⟨k, hk_ge1, hk_len, rfl⟩ := hν
  obtain ⟨hnLe_star, hLe_star⟩ := empSecondMoment_shiftingJump_grid_left (θ := θ) (b := b)
    (δ := δ) ha.le (l := 0) (r := ks) (by omega) (by omega) le_rfl
  obtain ⟨hnGt_star, hGt_star⟩ := empSecondMoment_shiftingJump_grid_right (θ := θ) (a := a)
    (δ := δ) hb.le (l := ks) (r := n) (by omega) le_rfl le_rfl
  rw [h0_eq] at hnLe_star hLe_star; rw [h1_eq] at hnGt_star hGt_star
  have hJ_star : qmlObj (shiftingJumpSeries θ a b δ) ε n ν_n =
      ν_n * Real.log (a + ε) + (1 - ν_n) * Real.log (b + ε) := by
    rw [qmlObj_def, hLe_star, hGt_star, ← add_smul, ← add_smul, det_fin1_smul_one,
      det_fin1_smul_one]
  rcases lt_or_gt_of_ne (fun heq : k = ks ↦ hne (by rw [heq])) with hlt | hgt
  · set ν : ℝ := (k : ℝ) / (n : ℝ)
    obtain ⟨_, hLe_k⟩ := empSecondMoment_shiftingJump_grid_left (θ := θ) (b := b) (δ := δ)
      ha.le (l := 0) (r := k) (by omega) (by omega) hlt.le
    obtain ⟨hnMid_k, hMid_k⟩ := empSecondMoment_shiftingJump_grid_left (θ := θ) (b := b) (δ := δ)
      ha.le (l := k) (r := ks) hlt (by omega) le_rfl
    rw [h0_eq] at hLe_k
    have hν_le : ν ≤ ν_n := div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hn_pos.le
    have hνn_le1 : ν_n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : ks ≤ n))
    have hcL : ((macroBlock n ν ν_n).card : ℝ) = (ks : ℝ) - k := by
      rw [card_macroBlock hνn_le1, hfl_k, hfl_k, Nat.cast_sub hlt.le]
    have hcR : ((macroBlock n ν_n 1).card : ℝ) = (n : ℝ) - ks := by
      rw [card_macroBlock le_rfl, one_mul, Nat.floor_natCast, hfl_k,
        Nat.cast_sub (by omega : ks ≤ n)]
    set α : ℝ := ((ks : ℝ) - k) / ((n : ℝ) - k); set β : ℝ := ((n : ℝ) - ks) / ((n : ℝ) - k)
    have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast (by omega : k < n))
    have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hnk_pos.ne']; ring
    obtain ⟨hdet, hconc⟩ := strict_log_convex_fin1 (by linarith : 0 < a + ε)
      (by linarith : 0 < b + ε) hab (div_pos (sub_pos.mpr (by exact_mod_cast hlt)) hnk_pos)
      (div_pos (sub_pos.mpr (by exact_mod_cast (by omega : ks < n))) hnk_pos) hαβ
    have h1ν_pos : 0 < 1 - ν :=
      sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : k < n)))
    have hmul_conc := mul_lt_mul_of_pos_left hconc h1ν_pos
    rw [hJ_star, qmlObj_def, hLe_k, ← add_smul, det_fin1_smul_one,
      empSecondMoment_union _ n hν_le hνn_le1 hnMid_k hnGt_star, hMid_k, hGt_star, hcL, hcR,
      show (ks : ℝ) - k + ((n : ℝ) - ks) = (n : ℝ) - k by ring, hdet]
    have h1α : (1 - ν) * α = ν_n - ν := by simp only [ν, ν_n, α]; field_simp [hn0, hnk_pos.ne']
    have h1β : (1 - ν) * β = 1 - ν_n := by simp only [ν, ν_n, β]; field_simp [hn0, hnk_pos.ne']
    linarith [show (1 - ν) * (α * Real.log (a + ε) + β * Real.log (b + ε)) =
      (ν_n - ν) * Real.log (a + ε) + (1 - ν_n) * Real.log (b + ε) by
      rw [mul_add, ← mul_assoc, h1α, ← mul_assoc, h1β]]
  · set ν : ℝ := (k : ℝ) / (n : ℝ)
    obtain ⟨_, hGt_k⟩ := empSecondMoment_shiftingJump_grid_right (θ := θ) (a := a) (δ := δ)
      hb.le (l := k) (r := n) (by omega) le_rfl hgt.le
    obtain ⟨hnMid_k, hMid_k⟩ := empSecondMoment_shiftingJump_grid_right (θ := θ) (a := a) (δ := δ)
      hb.le (l := ks) (r := k) hgt (by omega) le_rfl
    rw [h1_eq] at hGt_k
    have hνn_pos : 0 ≤ ν_n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hν_le : ν_n ≤ ν := div_le_div_of_nonneg_right (by exact_mod_cast hgt.le) hn_pos.le
    have hν_le1 : ν ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k ≤ n))
    have hcL : ((macroBlock n 0 ν_n).card : ℝ) = ks := by
      rw [card_macroBlock (hν_le.trans hν_le1), zero_mul, Nat.floor_zero, hfl_k, Nat.sub_zero]
    have hcR : ((macroBlock n ν_n ν).card : ℝ) = (k : ℝ) - ks := by
      rw [card_macroBlock hν_le1, hfl_k, hfl_k, Nat.cast_sub hgt.le]
    set α : ℝ := (ks : ℝ) / k; set β : ℝ := ((k : ℝ) - ks) / k
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hk_pos.ne']; ring
    obtain ⟨hdet, hconc⟩ := strict_log_convex_fin1 (by linarith : 0 < a + ε)
      (by linarith : 0 < b + ε) hab (div_pos (by exact_mod_cast (by omega : 0 < ks)) hk_pos)
      (div_pos (sub_pos.mpr (by exact_mod_cast hgt)) hk_pos) hαβ
    have hmul_conc := mul_lt_mul_of_pos_left hconc (div_pos hk_pos hn_pos : 0 < ν)
    rw [hJ_star, qmlObj_def, empSecondMoment_union _ n hνn_pos hν_le hnLe_star hnMid_k, hLe_star,
      hMid_k, hcL, hcR, show (ks : ℝ) + ((k : ℝ) - ks) = k by ring, hdet, hGt_k, ← add_smul,
      det_fin1_smul_one]
    have hνα : ν * α = ν_n := by simp only [ν, ν_n, α]; field_simp [hn0, hk_pos.ne']
    have hνβ : ν * β = ν - ν_n := by simp only [ν, ν_n, β]; field_simp [hn0, hk_pos.ne']
    linarith [show ν * (α * Real.log (a + ε) + β * Real.log (b + ε)) =
      ν_n * Real.log (a + ε) + (ν - ν_n) * Real.log (b + ε) by
      rw [mul_add, ← mul_assoc, hνα, ← mul_assoc, hνβ]]

/-- Exact characterization of the unique QML minimizer on `fullGrid n` for
`shiftingJumpSeries θ a b δ`. -/
theorem isMinOn_qmlObj_shiftingJumpSeries_iff (θ : ℝ) {a b ε : ℝ} (δ : ℕ → ℝ) {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hε : 0 ≤ ε)
    (hk1 : 1 ≤ Nat.floor ((θ + δ n) * (n : ℝ)))
    (hkn : Nat.floor ((θ + δ n) * (n : ℝ)) ≤ n - 1) {ν : ℝ} (hν : ν ∈ fullGrid n) :
    IsMinOn (qmlObj (shiftingJumpSeries θ a b δ) ε n) (fullGrid n) ν ↔
      ν = (Nat.floor ((θ + δ n) * (n : ℝ)) : ℝ) / (n : ℝ) := by
  obtain ⟨hstar_mem, hstrict⟩ := qmlObj_shiftingJumpSeries_lt_of_ne θ δ ha hb hab hε hk1 hkn
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · by_contra hne; exact (hstrict ν hν hne).not_ge (hmin hstar_mem)
  · rintro rfl μ hμ
    rcases eq_or_ne μ ((Nat.floor ((θ + δ n) * (n : ℝ)) : ℝ) / (n : ℝ)) with rfl | hne
    · exact le_rfl
    · exact (hstrict μ hμ hne).le

private lemma eventually_interior_floor_shift {θ : ℝ} {δ : ℕ → ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hδ : Tendsto δ atTop (𝓝 0)) : ∀ᶠ n : ℕ in atTop,
      1 ≤ Nat.floor ((θ + δ n) * (n : ℝ)) ∧ Nat.floor ((θ + δ n) * (n : ℝ)) ≤ n - 1 := by
  have hm : 0 < min θ (1 - θ) := lt_min hθ.1 (sub_pos.mpr hθ.2)
  set η : ℝ := min θ (1 - θ) / 2; have hη : 0 < η := half_pos hm
  have hlo : ∀ᶠ n : ℕ in atTop, η < θ + δ n := (tendsto_const_nhds.add hδ).eventually
    (lt_mem_nhds (show η < θ + 0 by dsimp [η]; linarith [min_le_left θ (1 - θ)]))
  have hhi : ∀ᶠ n : ℕ in atTop, θ + δ n < 1 - η := (tendsto_const_nhds.add hδ).eventually
    (gt_mem_nhds (show θ + 0 < 1 - η by dsimp [η]; linarith [min_le_right θ (1 - θ)]))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  filter_upwards [hlo, hhi, eventually_ge_atTop (N + 2)] with n hn_lo hn_hi hnN
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hηn : 1 < η * (n : ℝ) :=
    (div_lt_iff₀' hη).mp (hN.trans ((Nat.cast_lt (α := ℝ)).mpr (by omega : N < n)))
  have hprod_gt1 : 1 < (θ + δ n) * (n : ℝ) := hηn.trans (mul_lt_mul_of_pos_right hn_lo hn_pos)
  have hprod_lt : (θ + δ n) * (n : ℝ) < (n : ℝ) - 1 := by
    have := mul_lt_mul_of_pos_right hn_hi hn_pos; linarith
  refine ⟨(Nat.floor_one (R := ℝ)) ▸ Nat.floor_mono hprod_gt1.le, ?_⟩
  have hlt_sub : Nat.floor ((θ + δ n) * (n : ℝ)) < n := by rw [Nat.floor_lt (by linarith)]; linarith
  omega

/-- Every untrimmed QML minimizer sequence on `shiftingJumpSeries θ a b δ` eventually equals
`⌊(θ + δ n) n⌋ / n`, tracks `θ + δ n` within `1 / n`, and deviates from `θ` by more than
`|δ n| - 1 / n`. -/
theorem abs_minimizer_sub_shift_lt_inv {θ a b ε : ℝ} {δ θ_hat : ℕ → ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hε : 0 ≤ ε) (hδ : Tendsto δ atTop (𝓝 0))
    (hmin : ∀ᶠ n : ℕ in atTop, θ_hat n ∈ fullGrid n ∧
      IsMinOn (qmlObj (shiftingJumpSeries θ a b δ) ε n) (fullGrid n) (θ_hat n)) :
    ∀ᶠ n : ℕ in atTop, θ_hat n = (Nat.floor ((θ + δ n) * (n : ℝ)) : ℝ) / (n : ℝ) ∧
      |θ_hat n - (θ + δ n)| < 1 / (n : ℝ) ∧ |δ n| - 1 / (n : ℝ) < |θ_hat n - θ| := by
  filter_upwards [eventually_interior_floor_shift hθ hδ, hmin, eventually_ge_atTop 2]
    with n ⟨hk1, hkn⟩ ⟨hmem, hisMin⟩ hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have heq := (isMinOn_qmlObj_shiftingJumpSeries_iff θ δ ha hb hab hε hk1 hkn hmem).mp hisMin
  have hpos_arg : 0 ≤ (θ + δ n) * (n : ℝ) := by
    by_contra! hneg; exact absurd (Nat.floor_eq_zero.mpr (hneg.trans zero_lt_one)) (by omega)
  have h1 := Nat.floor_le hpos_arg; have h2 := Nat.lt_floor_add_one ((θ + δ n) * (n : ℝ))
  have herr : |θ_hat n - (θ + δ n)| < 1 / (n : ℝ) := by
    rw [heq, abs_lt]; constructor
    · have h3 := div_lt_div_of_pos_right
        (by linarith : (θ + δ n) * (n : ℝ) - 1 < Nat.floor ((θ + δ n) * (n : ℝ))) hn_pos
      have h4 : ((θ + δ n) * (n : ℝ) - 1) / (n : ℝ) = (θ + δ n) - 1 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    · have h3 := div_le_div_of_nonneg_right h1 hn_pos.le
      rw [mul_div_cancel_right₀ _ hn_pos.ne'] at h3; linarith [div_pos one_pos hn_pos]
  have htri : |δ n| ≤ |θ_hat n - θ| + |θ_hat n - (θ + δ n)| := by
    calc |δ n| = |(θ_hat n - θ) - (θ_hat n - (θ + δ n))| := by ring_nf
      _ ≤ |θ_hat n - θ| + |θ_hat n - (θ + δ n)| := abs_sub _ _
  exact ⟨heq, herr, by linarith⟩

/-- Impossibility of a universal QML convergence rate under qualitative regimewise SLLN: for any
`θ ∈ (0, 1)`, `0 < a`, `0 < b`, `a ≠ b`, and any positive vanishing rate `r : ℕ → ℝ`, there exists
a nonnegative null shift `δ : ℕ → ℝ` such that `shiftingJumpSeries θ a b δ` satisfies `(A2)`,
`(PD)`, `(A1)`, and `(A4)` (for all `ε ≥ 0`) with `r`-independent constants, while every QML
minimizer sequence satisfies `|θ_hat n - θ| / r n → ∞`. -/
theorem no_universal_rate_qml {θ a b : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_tend : Tendsto r atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      let y := shiftingJumpSeries θ a b δ
      HasRegimeSLLN y θ (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
        HasPosDefSecondMoment y θ ∧ HasBoundedSecondMoment y θ ∧
        (∀ ε : ℝ, 0 ≤ ε → HasAposterioriSignalSep y θ ε) ∧ withinSeparation y θ = 0 ∧
        betweenSeparation y θ = ((|a - b| : ℝ) : EReal) ∧
        spectralCeiling y θ = ((max a b : ℝ) : EReal) ∧
        spectralFloor y θ = ((min a b : ℝ) : EReal) ∧
        ∀ (ε : ℝ), 0 ≤ ε → ∀ θ_hat : ℕ → ℝ,
          (∀ᶠ n : ℕ in atTop, θ_hat n ∈ fullGrid n ∧
            IsMinOn (qmlObj y ε n) (fullGrid n) (θ_hat n)) →
          Tendsto θ_hat atTop (𝓝 θ) ∧ Tendsto (fun n ↦ |θ_hat n - θ| / r n) atTop atTop := by
  let δ : ℕ → ℝ := fun n ↦ min (max (Real.sqrt (r n)) (2 / (n : ℝ))) ((1 - θ) / 2)
  have h1θ : 0 < (1 - θ) / 2 := half_pos (sub_pos.mpr hθ.2)
  have hδ_nonneg : ∀ n, 0 ≤ δ n := fun n ↦
    le_min (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) h1θ.le
  have hsqrt_tend : Tendsto (fun n ↦ Real.sqrt (r n)) atTop (𝓝 0) :=
    Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp hr_tend
  have h2n_tend : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_natCast
  have hmax_tend : Tendsto (fun n ↦ max (Real.sqrt (r n)) (2 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hsqrt_tend.max h2n_tend
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, min_eq_left h1θ.le] using hmax_tend.min (tendsto_const_nhds (x := (1 - θ) / 2))
  have hA2 := hasRegimeSLLN_shiftingJumpSeries hθ ha.le hb.le hab hδ_tend
  have hPD := hasPosDefSecondMoment_shiftingJumpSeries hθ ha hb hab hδ_tend
  refine ⟨δ, hδ_nonneg, hδ_tend, hA2, hPD, hasBoundedSecondMoment_of_hasRegimeSLLN _ hθ hA2,
    fun ε hε ↦ hasAposterioriSignalSep_of_hasRegimeSLLN _ hθ hε (Or.inr hPD) hA2,
    withinSeparation_shiftingJumpSeries hθ ha.le hb.le hab hδ_tend,
    betweenSeparation_shiftingJumpSeries hθ ha.le hb.le hab hδ_tend,
    spectralCeiling_shiftingJumpSeries hθ ha.le hb.le hab hδ_tend,
    spectralFloor_shiftingJumpSeries hθ ha.le hb.le hab hδ_tend, fun ε hε θ_hat hmin ↦ ?_⟩
  have htrack := abs_minimizer_sub_shift_lt_inv hθ ha hb hab hε hδ_tend hmin
  refine ⟨?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [one_div] using hδ_tend.add tendsto_inv_natCast :
        Tendsto (fun n : ℕ ↦ δ n + 1 / (n : ℝ)) atTop (𝓝 0))
    filter_upwards [htrack] with n ⟨_, herr, _⟩; rw [Real.norm_eq_abs]
    have htri : |θ_hat n - θ| ≤ |θ_hat n - (θ + δ n)| + |δ n| :=
      (congrArg abs (by ring : θ_hat n - θ = (θ_hat n - (θ + δ n)) + δ n)).trans_le (abs_add_le _ _)
    rw [abs_of_nonneg (hδ_nonneg n)] at htri; linarith
  · have hinv_atTop : Tendsto (fun n : ℕ ↦ (2 * Real.sqrt (r n))⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt_tend,
          Eventually.of_forall fun n ↦
            mem_Ioi.mpr (mul_pos two_pos (Real.sqrt_pos.mpr (hr_pos n)))⟩)
    refine tendsto_atTop_mono' atTop ?_ hinv_atTop
    filter_upwards [htrack, hmax_tend.eventually (gt_mem_nhds h1θ), eventually_ge_atTop 1]
      with n ⟨_, _, hlo⟩ hlt hn1
    have hδ_eq : δ n = max (Real.sqrt (r n)) (2 / (n : ℝ)) := min_eq_left hlt.le
    have hhalf : Real.sqrt (r n) / 2 ≤ |θ_hat n - θ| := by
      rw [abs_of_nonneg (hδ_nonneg n)] at hlo
      linarith [hδ_eq ▸ le_max_right (Real.sqrt (r n)) (2 / (n : ℝ)),
        hδ_eq ▸ le_max_left (Real.sqrt (r n)) (2 / (n : ℝ)),
        show 1 / (n : ℝ) = (2 / (n : ℝ)) / 2 by ring]
    have hrn := hr_pos n; have hsrn : 0 < Real.sqrt (r n) := Real.sqrt_pos.mpr hrn
    have hsq := Real.mul_self_sqrt hrn.le
    exact (show (2 * Real.sqrt (r n))⁻¹ = (Real.sqrt (r n) / 2) / r n by
      field_simp [hsrn.ne', hrn.ne']; nlinarith).trans_le (div_le_div_of_nonneg_right hhalf hrn.le)

/-! ### 4. Non-Degenerate Two-Dimensional Straddling-Window SLLN Witness -/

/-- Two-sided 2D latent sequence alternating `![1, 2]`/`![1, -2]` on `s ≤ 0` and
`![2, 1]`/`![0, 1]` on `s ≥ 1`. -/
def straddlingLatentSeq (s : ℤ) : Fin 2 → ℝ :=
  if s ≤ 0 then (if Even s then ![1, 2] else ![1, -2]) else (if Even s then ![2, 1] else ![0, 1])

theorem straddlingLatentSeq_def (s : ℤ) : straddlingLatentSeq s =
    if s ≤ 0 then (if Even s then ![1, 2] else ![1, -2])
    else (if Even s then ![2, 1] else ![0, 1]) := by rfl

/-- Observed 2D triangular array extracted from `straddlingLatentSeq` by straddling `0` at `θ`. -/
def straddlingWindowSeries (θ : ℝ) (n : ℕ) (t : Fin n) : Fin 2 → ℝ :=
  straddlingLatentSeq (((t : ℕ) : ℤ) + 1 - (Nat.floor (θ * (n : ℝ)) : ℤ))

theorem straddlingWindowSeries_def (θ : ℝ) (n : ℕ) (t : Fin n) : straddlingWindowSeries θ n t =
    straddlingLatentSeq (((t : ℕ) : ℤ) + 1 - (Nat.floor (θ * (n : ℝ)) : ℤ)) := by rfl

@[simp, grind =] theorem straddlingWindowSeries_apply (θ : ℝ) (n : ℕ) (t : Fin n) (i : Fin 2) :
    straddlingWindowSeries θ n t i =
      straddlingLatentSeq (((t : ℕ) : ℤ) + 1 - (Nat.floor (θ * (n : ℝ)) : ℤ)) i := by rfl

/-- Pre-break second-moment matrix `![![1, 0], ![0, 4]]` for `straddlingWindowSeries`. -/
def straddlingSigmaLe : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 4]]

/-- Post-break second-moment matrix `![![2, 1], ![1, 1]]` for `straddlingWindowSeries`. -/
def straddlingSigmaGt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]

theorem straddlingSigmaLe_def : straddlingSigmaLe = Matrix.of ![![(1 : ℝ), 0], ![0, 4]] := by rfl
theorem straddlingSigmaGt_def : straddlingSigmaGt = Matrix.of ![![(2 : ℝ), 1], ![1, 1]] := by rfl

private def straddlingDeltaLe : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![2, 0]]
private def straddlingDeltaGt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 0]]

/-- `straddlingWindowSeries θ` satisfies `IsStraddlingWindow 2 θ straddlingLatentSeq`. -/
theorem isStraddlingWindow_straddlingWindowSeries (θ : ℝ) :
    IsStraddlingWindow 2 θ straddlingLatentSeq (straddlingWindowSeries θ) :=
  (isStraddlingWindow_def _ _ _ _).mpr fun _ _ ↦ rfl

private lemma fin2_sq_add_sq_pos {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 := by
  rcases (show x 0 ≠ 0 ∨ x 1 ≠ 0 by by_contra! h0; exact hx (by ext i; fin_cases i <;> simp [h0]))
    with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

/-- Strict positive definiteness of `straddlingSigmaLe = ![![1, 0], ![0, 4]]`. -/
theorem posDef_straddlingSigmaLe : straddlingSigmaLe.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [straddlingSigmaLe_def]) fun x hx ↦ ?_
  have hpos := fin2_sq_add_sq_pos hx
  have hquad : star x ⬝ᵥ (straddlingSigmaLe *ᵥ x) = x 0 ^ 2 + 4 * x 1 ^ 2 := by
    simp [straddlingSigmaLe_def, Fin.sum_univ_two, Matrix.mulVec, dotProduct]; ring
  rw [hquad]; nlinarith

/-- Strict positive definiteness of `straddlingSigmaGt = ![![2, 1], ![1, 1]]`. -/
theorem posDef_straddlingSigmaGt : straddlingSigmaGt.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [straddlingSigmaGt_def]) fun x hx ↦ ?_
  have hpos := fin2_sq_add_sq_pos hx
  have hquad : star x ⬝ᵥ (straddlingSigmaGt *ᵥ x) = x 0 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp [straddlingSigmaGt_def, Fin.sum_univ_two, Matrix.mulVec, dotProduct]; ring
  rw [hquad]; by_contra! hle; nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- Non-commutativity of `straddlingSigmaLe` and `straddlingSigmaGt`. -/
theorem straddlingSigmaLe_mul_ne_mul :
    straddlingSigmaLe * straddlingSigmaGt ≠ straddlingSigmaGt * straddlingSigmaLe := fun heq ↦ by
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
  simp [straddlingSigmaLe_def, straddlingSigmaGt_def, Matrix.mul_apply, Fin.sum_univ_two] at h01

private def paritySign (τ : ℤ) (k : ℕ) : ℝ := if Even ((k : ℤ) + 1 - τ) then 1 else -1

private lemma paritySign_succ_add (τ : ℤ) (k : ℕ) :
    paritySign τ k + paritySign τ (k + 1) = 0 := by
  have hiff : Even ((k : ℤ) + 1 + 1 - τ) ↔ ¬ Even ((k : ℤ) + 1 - τ) := by
    rw [show (k : ℤ) + 1 + 1 - τ = ((k : ℤ) + 1 - τ) + 1 by ring, Int.even_add_one]
  dsimp [paritySign]; by_cases he : Even ((k : ℤ) + 1 - τ) <;> simp [hiff, he]

private lemma abs_sum_paritySign_Ico_le_one (τ : ℤ) (a m : ℕ) :
    |∑ k ∈ Finset.Ico a (a + m), paritySign τ k| ≤ 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simp
    · rw [show Finset.Ico a (a + 1) = {a} by ext x; simp, Finset.sum_singleton]; dsimp [paritySign]
      by_cases he : Even ((a : ℤ) + 1 - τ) <;> simp [he]
    · have hunion : Finset.Ico a (a + (m' + 2)) =
          Finset.Ico a (a + m') ∪ {a + m', a + m' + 1} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ico a (a + m')) {a + m', a + m' + 1} := by
        rw [Finset.disjoint_left]; intro x hx hp
        simp only [Finset.mem_Ico] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_pair (by omega), paritySign_succ_add, add_zero]
      exact ih m' (by omega)

private lemma vecMulVec_straddlingLatentSeq_le {s : ℤ} (hs : s ≤ 0) :
    Matrix.vecMulVec (straddlingLatentSeq s) (straddlingLatentSeq s) =
      straddlingSigmaLe + (if Even s then (1 : ℝ) else -1) • straddlingDeltaLe := by
  rw [straddlingLatentSeq_def]; simp only [hs, ↓reduceIte]
  split_ifs <;> (ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [straddlingSigmaLe_def, straddlingDeltaLe, Matrix.vecMulVec_apply])

private lemma vecMulVec_straddlingLatentSeq_gt {s : ℤ} (hs : 1 ≤ s) :
    Matrix.vecMulVec (straddlingLatentSeq s) (straddlingLatentSeq s) =
      straddlingSigmaGt + (if Even s then (1 : ℝ) else -1) • straddlingDeltaGt := by
  rw [straddlingLatentSeq_def]; simp only [show ¬ s ≤ 0 by omega, ↓reduceIte]
  split_ifs <;> (ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [straddlingSigmaGt_def, straddlingDeltaGt, Matrix.vecMulVec_apply])

private lemma sum_macroBlock_eq_sum_Ico {α : Type*} [AddCommMonoid α] {n : ℕ} {a b : ℝ}
    (hb : b ≤ 1) (f : ℕ → α) : ∑ t ∈ macroBlock n a b, f (t : ℕ) =
      ∑ k ∈ Finset.Ico (Nat.floor (a * (n : ℝ))) (Nat.floor (b * (n : ℝ))), f k := by
  have hbn : Nat.floor (b * (n : ℝ)) ≤ n := (Nat.floor_mono (by
    simpa only [one_mul] using mul_le_of_le_one_left (Nat.cast_nonneg n) hb)).trans_eq
    (Nat.floor_natCast n)
  refine Finset.sum_bij (fun t _ ↦ (t : ℕ))
    (fun t ht ↦ Finset.mem_Ico.mpr ((mem_macroBlock_iff n a b t).mp ht))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2.trans_le hbn⟩,
      (mem_macroBlock_iff n a b _).mpr (Finset.mem_Ico.mp hk), rfl⟩) fun _ _ ↦ rfl

private lemma tendsto_inv_card_sum_paritySign (θ : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) : Tendsto (fun n : ℕ ↦ ((macroBlock n u v).card : ℝ)⁻¹ *
      ∑ t ∈ macroBlock n u v, paritySign (Nat.floor (θ * (n : ℝ)) : ℤ) (t : ℕ))
      atTop (𝓝 0) := by
  have hinv_card : Tendsto (fun n : ℕ ↦ ((macroBlock n u v).card : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_div_macroBlock_card_zero (f := fun _ ↦ 1) hu huv hv
      (by simpa only [one_div] using tendsto_inv_natCast)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv_card
  filter_upwards [macroBlock_nonempty_eventually hu huv hv] with n _
  rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    sum_macroBlock_eq_sum_Ico hv]
  have hle := Nat.floor_mono (mul_le_mul_of_nonneg_right huv.le (Nat.cast_nonneg n))
  rw [show Nat.floor (v * (n : ℝ)) = Nat.floor (u * (n : ℝ)) +
    (Nat.floor (v * (n : ℝ)) - Nat.floor (u * (n : ℝ))) by omega]
  exact (mul_le_mul_of_nonneg_left (abs_sum_paritySign_Ico_le_one _ _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_one _)

private lemma tendsto_empSecondMoment_of_parity_decomp {θ u v : ℝ}
    (Sigma Delta : Matrix (Fin 2) (Fin 2) ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hterm : ∀ n : ℕ, ∀ t ∈ macroBlock n u v,
      Matrix.vecMulVec (straddlingWindowSeries θ n t) (straddlingWindowSeries θ n t) =
        Sigma + paritySign (Nat.floor (θ * (n : ℝ)) : ℤ) (t : ℕ) • Delta) :
    Tendsto (fun n ↦ empSecondMoment (straddlingWindowSeries θ) n u v) atTop (𝓝 Sigma) := by
  have hc_tend := tendsto_inv_card_sum_paritySign θ hu huv hv
  have hlim : Tendsto (fun n : ℕ ↦ Sigma + (((macroBlock n u v).card : ℝ)⁻¹ *
      ∑ t ∈ macroBlock n u v, paritySign (Nat.floor (θ * (n : ℝ)) : ℤ) (t : ℕ)) • Delta)
      atTop (𝓝 Sigma) := by simpa using tendsto_const_nhds.add (hc_tend.smul_const Delta)
  refine hlim.congr' ?_
  filter_upwards [macroBlock_nonempty_eventually hu huv hv] with n hne_blk
  have hc0 : ((macroBlock n u v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne_blk.card_pos.ne'
  rw [empSecondMoment_eq_inv_card_smul_sum, Finset.sum_congr rfl (hterm n), Finset.sum_add_distrib,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.sum_smul, smul_add, smul_smul,
    inv_mul_cancel₀ hc0, one_smul, smul_smul]

/-- Regimewise SLLN `(A2)` holds for the two-dimensional straddling window
`straddlingWindowSeries θ` with distinct non-commuting SPD limits `straddlingSigmaLe` and
`straddlingSigmaGt`. -/
theorem hasRegimeSLLN_straddlingWindowSeries {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasRegimeSLLN (straddlingWindowSeries θ) θ straddlingSigmaLe straddlingSigmaGt := by
  have hne : straddlingSigmaLe ≠ straddlingSigmaGt := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp [straddlingSigmaLe_def, straddlingSigmaGt_def] at h00
  refine (hasRegimeSLLN_def _ _ _ _).mpr
    ⟨posDef_straddlingSigmaLe.posSemidef, posDef_straddlingSigmaGt.posSemidef, hne, ?_, ?_⟩
  · intro u v huv; obtain ⟨hu, huv', hv⟩ := inLeftRegime_iff.mp huv
    refine tendsto_empSecondMoment_of_parity_decomp straddlingSigmaLe straddlingDeltaLe
      hu huv' (hv.trans hθ.2.le) fun n t ht ↦ ?_
    have hlt := lt_floor_of_mem_macroBlock_of_inLeftRegime huv ht; rw [straddlingWindowSeries_def]
    exact vecMulVec_straddlingLatentSeq_le (by omega)
  · intro u v huv; obtain ⟨hu, huv', hv⟩ := inRightRegime_iff.mp huv
    refine tendsto_empSecondMoment_of_parity_decomp straddlingSigmaGt straddlingDeltaGt
      (hθ.1.le.trans hu) huv' hv fun n t ht ↦ ?_
    have hge := floor_le_of_mem_macroBlock_of_inRightRegime huv ht; rw [straddlingWindowSeries_def]
    exact vecMulVec_straddlingLatentSeq_gt (by omega)

/-- Positive-definiteness assumption `(PD)` holds for `straddlingWindowSeries θ`. -/
theorem hasPosDefSecondMoment_straddlingWindowSeries {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasPosDefSecondMoment (straddlingWindowSeries θ) θ := by
  have hA2 := hasRegimeSLLN_straddlingWindowSeries hθ
  have hfl := spectralFloor_eq_of_hasRegimeSLLN (straddlingWindowSeries θ) hθ hA2
  dsimp only at hfl; rw [hasPosDefSecondMoment_iff, hfl, EReal.coe_pos]
  exact lt_min posDef_straddlingSigmaLe.minEigenvalue_pos posDef_straddlingSigmaGt.minEigenvalue_pos

/-- Joint non-degenerate 2D intended-domain satisfiability witness for `IsStraddlingWindow`,
`(A1)`–`(A5)`, and `(PD)` with non-commuting SPD population regime second moments. -/
theorem straddling_window_joint_witness {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    IsStraddlingWindow 2 θ straddlingLatentSeq (straddlingWindowSeries θ) ∧
      straddlingSigmaLe.PosDef ∧ straddlingSigmaGt.PosDef ∧
      straddlingSigmaLe * straddlingSigmaGt ≠ straddlingSigmaGt * straddlingSigmaLe ∧
      HasRegimeSLLN (straddlingWindowSeries θ) θ straddlingSigmaLe straddlingSigmaGt ∧
      HasPosDefSecondMoment (straddlingWindowSeries θ) θ ∧
      HasBoundedSecondMoment (straddlingWindowSeries θ) θ ∧
      IsDominantBreakpoint (straddlingWindowSeries θ) θ ∧
      (∀ ε : ℝ, 0 ≤ ε → HasWeakSignalSep (straddlingWindowSeries θ) θ ε) ∧
      (∀ ε : ℝ, 0 ≤ ε → HasAposterioriSignalSep (straddlingWindowSeries θ) θ ε) ∧
      (∀ δ ε : ℝ, 0 < δ → δ < 1 → 0 ≤ ε →
        HasAprioriSignalSep (straddlingWindowSeries θ) θ δ ε) := by
  have hA2 := hasRegimeSLLN_straddlingWindowSeries hθ
  have hPD := hasPosDefSecondMoment_straddlingWindowSeries hθ
  refine ⟨isStraddlingWindow_straddlingWindowSeries θ, posDef_straddlingSigmaLe,
    posDef_straddlingSigmaGt, straddlingSigmaLe_mul_ne_mul, hA2, hPD,
    hasBoundedSecondMoment_of_hasRegimeSLLN _ hθ hA2, ?_,
    fun ε hε ↦ hasWeakSignalSep_of_hasRegimeSLLN _ hθ hε (Or.inr hPD) hA2,
    fun ε hε ↦ hasAposterioriSignalSep_of_hasRegimeSLLN _ hθ hε (Or.inr hPD) hA2,
    fun δ ε hδ0 hδ1 hε ↦ hasAprioriSignalSep_of_hasRegimeSLLN _ hθ hδ0 hδ1 hε (Or.inr hPD) hA2⟩
  rw [isDominantBreakpoint_iff, withinSeparation_eq_zero_of_hasRegimeSLLN _ hθ hA2]
  exact (betweenSeparation_pos_and_lt_top_of_hasRegimeSLLN _ hθ hA2).1

end Papers.arxiv_2609_12271
