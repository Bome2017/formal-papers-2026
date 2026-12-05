module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anier Soria-Lorente and Junior Michel,
   "Mehler--Heine asymptotics for finite differences of mass-modified Charlier and Meixner
   polynomials", arXiv:2608.27495 (MHMP_full.tex), https://arxiv.org/abs/2608.27495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.DSlope
public import Papers.arxiv_2608_27495.MehlerHeineProfiles

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# First-Order Functional Equations for the Common Mehler--Heine Limits

This module formalizes Section 5 of `arXiv:2608.27495`: the family-dependent first-order shift
equations satisfied by the common forward Mehler--Heine limit profiles `(-1)^k φ_C(z)` and
`(-1)^k φ_M(z)`, the complete characterization of their entire solution spaces in terms of
arbitrary entire `1`-periodic functions, and the uniqueness and identification of the constant
periodic factors selected by the Mehler--Heine normalisation.

## Main declarations

* `Papers.arxiv_2608_27495.charlierForwardLimit_shift_eq`,
  `Papers.arxiv_2608_27495.meixnerForwardLimit_shift_eq`: the first-order functional equations
  `z Φ_k(z - 1) + Φ_k(z) = 0` (Charlier) and `z Φ_k(z - 1) + (1 - μ) Φ_k(z) = 0` (Meixner).
* `Papers.arxiv_2608_27495.entire_charlier_shift_eq_iff`,
  `Papers.arxiv_2608_27495.entire_meixner_shift_eq_iff`: complete characterizations of entire
  solutions of the Charlier and Meixner first-order shift equations via `1`-periodic entire
  functions.
* `Papers.arxiv_2608_27495.charlier_shift_periodic_factor_unique`,
  `Papers.arxiv_2608_27495.meixner_shift_periodic_factor_unique`: uniqueness of the `1`-periodic
  entire factor and identification of the Mehler--Heine constants `(-1)^k e^μ` and
  `(-1)^k (1 - μ)^{-γ}`.

## Source correspondence

* `MHMP_full.tex`:
  - `\label{thm:reduced}`, `\label{eq:reducedM}`:
    `charlierForwardLimit_shift_eq`, `meixnerForwardLimit_shift_eq`,
    `entire_charlier_shift_eq_iff`, `entire_meixner_shift_eq_iff`,
    `charlier_shift_periodic_factor_unique`, `meixner_shift_periodic_factor_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27495

open Filter Set Topology

/-! ### Private Helpers for Removable Singularities at `ℕ` -/

private lemma gamma_add_one_sub_eq_mul_descPochhammer (m : ℕ) {z : ℂ}
    (hz : ∀ j ≤ m, z ≠ (j : ℂ)) :
    Complex.Gamma ((m : ℂ) + 1 - z) =
      (z - (m : ℂ)) * ((-1 : ℂ) ^ (m + 1) * (descPochhammer ℂ m).eval z) * Complex.Gamma (-z) := by
  induction m with
  | zero =>
    have hz0 : -z ≠ 0 := neg_ne_zero.mpr (by simpa using hz 0 le_rfl)
    simp only [Nat.cast_zero, zero_add, sub_zero, zero_add, pow_one, descPochhammer_zero,
      Polynomial.eval_one]
    rw [show (1 : ℂ) - z = (-z) + 1 by ring, Complex.Gamma_add_one (-z) hz0]
    ring
  | succ m ih =>
    have hzm1 : ((m : ℂ) + 1 - z) ≠ 0 := by
      intro h0
      apply hz (m + 1) le_rfl
      push_cast
      linear_combination -h0
    have hstep : Complex.Gamma (((m + 1 : ℕ) : ℂ) + 1 - z) =
        (((m + 1 : ℕ) : ℂ) - z) * Complex.Gamma ((m : ℂ) + 1 - z) := by
      rw [show (((m + 1 : ℕ) : ℂ) + 1 - z) = ((m : ℂ) + 1 - z) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hzm1]
      push_cast; ring
    rw [hstep, ih (fun j hj ↦ hz j (Nat.le_succ_of_le hj)), descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      pow_succ (-1 : ℂ) (m + 1)]
    push_cast; ring

private lemma descPochhammer_ne_zero_on_ball (m : ℕ) {w : ℂ}
    (hw : w ∈ Metric.ball (m : ℂ) (1 / 2)) :
    (descPochhammer ℂ m).eval w ≠ 0 := by
  rw [descPochhammer_eval_ne_zero_iff]
  intro j hj hEq
  rw [Metric.mem_ball, dist_eq_norm, hEq] at hw
  have hnorm : ‖(j : ℂ) - (m : ℂ)‖ = |(j : ℝ) - (m : ℝ)| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  have hge : (1 : ℝ) ≤ |(j : ℝ) - (m : ℝ)| := by
    have hjlt : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
    rw [abs_of_neg (by linarith)]
    linarith
  linarith

private lemma differentiableOn_gamma_add_one_sub_ball (m : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ Complex.Gamma ((m : ℂ) + 1 - w))
      (Metric.ball (m : ℂ) (1 / 2)) := by
  intro w hw
  have hball : ‖w - (m : ℂ)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hre_sub : w.re - (m : ℝ) < 1 / 2 :=
    lt_of_le_of_lt (by simpa using Complex.re_le_norm (w - (m : ℂ))) hball
  have hre_pos : 0 < ((m : ℂ) + 1 - w).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.sub_re]
    linarith
  have hdiffG : DifferentiableAt ℂ Complex.Gamma ((m : ℂ) + 1 - w) := by
    refine Complex.differentiableAt_Gamma _ fun k hk ↦ ?_
    have hre := congr_arg Complex.re hk
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (hdiffG.comp w ((differentiableAt_const _).sub differentiableAt_id)).differentiableWithinAt

private noncomputable def charlierRemovableAt (F : ℂ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  dslope F (m : ℂ) z *
    (Complex.Gamma ((m : ℂ) + 1 - z) / ((-1 : ℂ) ^ (m + 1) * (descPochhammer ℂ m).eval z))

private lemma differentiable_eval_descPochhammer (m : ℕ) :
    Differentiable ℂ (fun w : ℂ ↦ (descPochhammer ℂ m).eval w) := by
  induction m with
  | zero => simp [descPochhammer_zero, differentiable_const]
  | succ m ih =>
    simp only [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast]
    exact ih.mul (differentiable_id.sub (differentiable_const _))

private lemma differentiableOn_charlierRemovableAt {F : ℂ → ℂ} (hF : Differentiable ℂ F) (m : ℕ) :
    DifferentiableOn ℂ (charlierRemovableAt F m) (Metric.ball (m : ℂ) (1 / 2)) := by
  have hdslope : DifferentiableOn ℂ (dslope F (m : ℂ)) (Metric.ball (m : ℂ) (1 / 2)) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (m : ℂ) (by positivity))).mpr
      hF.differentiableOn
  have hden : DifferentiableOn ℂ
      (fun w : ℂ ↦ (-1 : ℂ) ^ (m + 1) * (descPochhammer ℂ m).eval w)
      (Metric.ball (m : ℂ) (1 / 2)) :=
    ((differentiable_const _).mul (differentiable_eval_descPochhammer m)).differentiableOn
  refine hdslope.mul ((differentiableOn_gamma_add_one_sub_ball m).div hden fun w hw ↦ ?_)
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (descPochhammer_ne_zero_on_ball m hw)

private lemma not_exists_natCast_of_mem_ball_ne {m : ℕ} {w : ℂ}
    (hw : w ∈ Metric.ball (m : ℂ) (1 / 2)) (hne : w ≠ (m : ℂ)) :
    ∀ k : ℕ, w ≠ (k : ℂ) := by
  intro k hwk
  have hkm : k ≠ m := fun h ↦ hne (hwk.trans (congr_arg Nat.cast h))
  rw [Metric.mem_ball, dist_eq_norm, hwk] at hw
  have hnorm : ‖(k : ℂ) - (m : ℂ)‖ = |(k : ℝ) - (m : ℝ)| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  have hge : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have h1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  linarith

private lemma charlierRemovableAt_eq_mul_Gamma {F : ℂ → ℂ} {m : ℕ} (hFm : F (m : ℂ) = 0)
    {w : ℂ} (hw : w ∈ Metric.ball (m : ℂ) (1 / 2)) (hne : w ≠ (m : ℂ)) :
    charlierRemovableAt F m w = F w * Complex.Gamma (-w) := by
  have hnotN : ∀ k : ℕ, w ≠ (k : ℂ) := not_exists_natCast_of_mem_ball_ne hw hne
  have hp : (descPochhammer ℂ m).eval w ≠ 0 := descPochhammer_ne_zero_on_ball m hw
  have hsign : (-1 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hG : Complex.Gamma ((m : ℂ) + 1 - w) /
      ((-1 : ℂ) ^ (m + 1) * (descPochhammer ℂ m).eval w) =
      (w - (m : ℂ)) * Complex.Gamma (-w) := by
    rw [gamma_add_one_sub_eq_mul_descPochhammer m (fun j _ ↦ hnotN j)]
    field_simp [hp, hsign]
  rw [charlierRemovableAt, hG, ← mul_assoc, mul_comm (dslope F (m : ℂ) w)]
  congr 1
  simpa [smul_eq_mul] using sub_smul_dslope_of_zero hFm w

private noncomputable def charlierPeriodicFactor (F : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ m : ℕ, z = (m : ℂ) then charlierRemovableAt F h.choose z
    else F z * Complex.Gamma (-z)

private lemma charlierPeriodicFactor_natCast (F : ℂ → ℂ) (m : ℕ) :
    charlierPeriodicFactor F (m : ℂ) = charlierRemovableAt F m (m : ℂ) := by
  classical
  have hex : ∃ k : ℕ, (m : ℂ) = (k : ℂ) := ⟨m, rfl⟩
  simp only [charlierPeriodicFactor, hex, ↓reduceDIte]
  have hc : hex.choose = m := Nat.cast_injective hex.choose_spec.symm
  rw [hc]

private lemma charlierPeriodicFactor_of_not_nat {F : ℂ → ℂ} {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ (m : ℂ)) :
    charlierPeriodicFactor F z = F z * Complex.Gamma (-z) := by
  classical
  have hnex : ¬ ∃ m : ℕ, z = (m : ℂ) := by rintro ⟨m, hm⟩; exact hz m hm
  simp only [charlierPeriodicFactor, hnex, ↓reduceDIte]

private lemma eqOn_charlierPeriodicFactor_ball {F : ℂ → ℂ} {m : ℕ} (hFm : F (m : ℂ) = 0) :
    Set.EqOn (charlierPeriodicFactor F) (charlierRemovableAt F m)
      (Metric.ball (m : ℂ) (1 / 2)) := by
  intro w hw
  by_cases hwm : w = (m : ℂ)
  · subst hwm; exact charlierPeriodicFactor_natCast F m
  · rw [charlierPeriodicFactor_of_not_nat (not_exists_natCast_of_mem_ball_ne hw hwm),
      charlierRemovableAt_eq_mul_Gamma hFm hw hwm]

private lemma isClosed_range_natCast : IsClosed (Set.range (Nat.cast : ℕ → ℂ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro w hw
  by_cases him : w.im = 0
  · let n : ℕ := ⌊w.re⌋₊
    have hlt1 : w.re < (n : ℝ) + 1 := Nat.lt_floor_add_one w.re
    by_cases hre_neg : w.re < 0
    · refine ⟨-w.re, by linarith, fun u hu ⟨k, hk⟩ ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, ← hk] at hu
      have hre := Complex.re_le_norm ((k : ℂ) - w)
      simp only [Complex.sub_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · push Not at hre_neg
      have hle : (n : ℝ) ≤ w.re := Nat.floor_le hre_neg
      have hne_n : (n : ℝ) ≠ w.re := fun h ↦ hw ⟨n, Complex.ext h him.symm⟩
      let r : ℝ := min (w.re - (n : ℝ)) ((n : ℝ) + 1 - w.re)
      refine ⟨r, lt_min (by linarith [lt_of_le_of_ne hle hne_n]) (by linarith),
        fun u hu ⟨k, hk⟩ ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, ← hk] at hu
      have habs : |(k : ℝ) - w.re| < r := by
        have hre := Complex.abs_re_le_norm ((k : ℂ) - w)
        simp only [Complex.sub_re, Complex.natCast_re] at hre
        exact lt_of_le_of_lt hre hu
      have hr1 : r ≤ w.re - (n : ℝ) := min_le_left _ _
      have hr2 : r ≤ (n : ℝ) + 1 - w.re := min_le_right _ _
      rcases le_or_gt k n with hkn | hnk
      · have hkn' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
        have := (abs_lt.mp habs).1
        linarith
      · have hnk' : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnk
        have := (abs_lt.mp habs).2
        linarith
  · refine ⟨|w.im|, abs_pos.mpr him, fun u hu ⟨k, hk⟩ ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← hk] at hu
    have him_le := Complex.abs_im_le_norm ((k : ℂ) - w)
    simp only [Complex.sub_im, Complex.natCast_im, zero_sub, abs_neg] at him_le
    linarith

private lemma differentiable_charlierPeriodicFactor {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFnat : ∀ m : ℕ, F (m : ℂ) = 0) :
    Differentiable ℂ (charlierPeriodicFactor F) := by
  intro z
  by_cases hz : ∃ m : ℕ, z = (m : ℂ)
  · rcases hz with ⟨m, rfl⟩
    have hdiffOn := (differentiableOn_charlierRemovableAt hF m).congr
      (eqOn_charlierPeriodicFactor_ball (hFnat m))
    exact hdiffOn.differentiableAt (Metric.ball_mem_nhds (m : ℂ) (by positivity))
  · push Not at hz
    have hnotmem : z ∉ Set.range (Nat.cast : ℕ → ℂ) := by
      rintro ⟨m, hm⟩; exact hz m hm.symm
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp isClosed_range_natCast.isOpen_compl z hnotmem
    have heqOn : Set.EqOn (charlierPeriodicFactor F) (fun w : ℂ ↦ F w * Complex.Gamma (-w))
        (Metric.ball z r) := by
      intro w hw
      refine charlierPeriodicFactor_of_not_nat fun m hwm ↦ ?_
      exact hr_sub hw ⟨m, hwm.symm⟩
    have hdiffG : DifferentiableAt ℂ (fun w : ℂ ↦ F w * Complex.Gamma (-w)) z := by
      refine (hF z).mul ?_
      refine (Complex.differentiableAt_Gamma (-z) fun k hk ↦ ?_).comp z differentiableAt_id.neg
      apply hz k
      linear_combination -hk
    exact (hdiffG.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z hr_pos) heqOn))

private lemma dense_compl_range_natCast :
    Dense ((Set.range (Nat.cast : ℕ → ℂ))ᶜ) := by
  rw [Metric.dense_iff]
  intro z r hr
  by_cases hz : z ∈ Set.range (Nat.cast : ℕ → ℂ)
  · rcases hz with ⟨m, rfl⟩
    refine ⟨(m : ℂ) + (min (r / 2) (1 / 2) : ℝ) * Complex.I, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    · rintro ⟨k, hk⟩
      have him := congr_arg Complex.im hk
      simp only [Complex.natCast_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
        zero_add] at him
      have hpos : (0 : ℝ) < min (r / 2) (1 / 2) := lt_min (half_pos hr) (by norm_num)
      linarith
  · exact ⟨z, Metric.mem_ball_self hr, hz⟩

private lemma periodic_charlierPeriodicFactor {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (heq : ∀ z : ℂ, z * F (z - 1) + F z = 0) :
    ∀ z : ℂ, charlierPeriodicFactor F (z - 1) = charlierPeriodicFactor F z := by
  have hFnat : ∀ m : ℕ, F (m : ℂ) = 0 := by
    intro m; induction m with
    | zero => simpa using heq 0
    | succ m ih =>
      have h := heq ((m + 1 : ℕ) : ℂ)
      rw [Nat.cast_add_one, add_sub_cancel_right, ih, mul_zero, zero_add] at h
      simpa [Nat.cast_add_one] using h
  have hp_diff : Differentiable ℂ (charlierPeriodicFactor F) :=
    differentiable_charlierPeriodicFactor hF hFnat
  have hdense_eq : Set.EqOn
      (fun z : ℂ ↦ charlierPeriodicFactor F (z - 1))
      (charlierPeriodicFactor F)
      ((Set.range (Nat.cast : ℕ → ℂ))ᶜ) := by
    intro z hz
    dsimp only
    have hz_notN : ∀ m : ℕ, z ≠ (m : ℂ) := fun m h ↦ hz ⟨m, h.symm⟩
    have hz1_notN : ∀ m : ℕ, z - 1 ≠ (m : ℂ) := by
      intro m hm
      apply hz_notN (m + 1)
      push_cast; linear_combination hm
    rw [charlierPeriodicFactor_of_not_nat hz1_notN, charlierPeriodicFactor_of_not_nat hz_notN]
    have hG : Complex.Gamma (-(z - 1)) = (-z) * Complex.Gamma (-z) := by
      rw [show -(z - 1) = (-z) + 1 by ring,
        Complex.Gamma_add_one (-z) (neg_ne_zero.mpr (by simpa using hz_notN 0))]
    have hFz : F z = -z * F (z - 1) := by linear_combination heq z
    rw [hG, hFz]; ring
  have hcontL : Continuous (fun z : ℂ ↦ charlierPeriodicFactor F (z - 1)) :=
    hp_diff.continuous.comp (continuous_id.sub continuous_const)
  exact congrFun
    (Continuous.ext_on dense_compl_range_natCast hcontL hp_diff.continuous hdense_eq)

/-! ### First-Order Functional Equations and Entire Solution Spaces (Theorem 5.1) -/

section FunctionalEquations

/-- **First-order shift equation for the Charlier forward Mehler--Heine limit**:
for every `k : ℕ`, `Φ_k(z) = (-1)^k φ_C(z)` satisfies `z Φ_k(z - 1) + Φ_k(z) = 0` on `ℂ`. -/
theorem charlierForwardLimit_shift_eq (μ : ℝ) (k : ℕ) (z : ℂ) :
    z * ((-1 : ℂ) ^ k * charlierPhi μ (z - 1)) + ((-1 : ℂ) ^ k * charlierPhi μ z) = 0 := by
  have h1 := descPochhammer_mul_charlierPhi_sub μ 1 z
  simp only [descPochhammer_one, Polynomial.eval_X, pow_one, Nat.cast_one, neg_one_mul] at h1
  calc
    z * ((-1 : ℂ) ^ k * charlierPhi μ (z - 1)) + ((-1 : ℂ) ^ k * charlierPhi μ z)
      = -((-1 : ℂ) ^ k * (z * (-charlierPhi μ (z - 1)))) + ((-1 : ℂ) ^ k * charlierPhi μ z) := by
          ring
    _ = -((-1 : ℂ) ^ k * charlierPhi μ z) + ((-1 : ℂ) ^ k * charlierPhi μ z) := by rw [h1]
    _ = 0 := by ring

/-- **First-order shift equation for the Meixner forward Mehler--Heine limit**:
for `μ < 1` and every `k : ℕ`, `Φ_k(z) = (-1)^k φ_M(z)` satisfies
`z Φ_k(z - 1) + (1 - μ) Φ_k(z) = 0` on `ℂ`. -/
theorem meixnerForwardLimit_shift_eq {μ : ℝ} (hμ : μ < 1) (γ : ℝ) (k : ℕ) (z : ℂ) :
    z * ((-1 : ℂ) ^ k * meixnerPhi γ μ (z - 1)) +
      ((1 - μ : ℝ) : ℂ) * ((-1 : ℂ) ^ k * meixnerPhi γ μ z) = 0 := by
  have h1 := descPochhammer_mul_meixnerPhi_sub hμ γ 1 z
  simp only [descPochhammer_one, Polynomial.eval_X, pow_one, Nat.cast_one, neg_one_mul] at h1
  calc
    z * ((-1 : ℂ) ^ k * meixnerPhi γ μ (z - 1)) +
        ((1 - μ : ℝ) : ℂ) * ((-1 : ℂ) ^ k * meixnerPhi γ μ z)
      = -((-1 : ℂ) ^ k * (z * (-meixnerPhi γ μ (z - 1)))) +
          ((1 - μ : ℝ) : ℂ) * ((-1 : ℂ) ^ k * meixnerPhi γ μ z) := by ring
    _ = -((-1 : ℂ) ^ k * (((1 - μ : ℝ) : ℂ) * meixnerPhi γ μ z)) +
          ((1 - μ : ℝ) : ℂ) * ((-1 : ℂ) ^ k * meixnerPhi γ μ z) := by rw [h1]
    _ = 0 := by ring

/-- **Complete characterization of entire solutions of the Charlier shift equation**:
an entire function `F : ℂ → ℂ` satisfies `z F(z - 1) + F(z) = 0` for all `z : ℂ` if and only if
`F(z) = p(z) / Γ(-z)` for an entire `1`-periodic function `p : ℂ → ℂ`. -/
theorem entire_charlier_shift_eq_iff (F : ℂ → ℂ) :
    (Differentiable ℂ F ∧ ∀ z : ℂ, z * F (z - 1) + F z = 0) ↔
      ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ (∀ z : ℂ, p (z - 1) = p z) ∧
        ∀ z : ℂ, F z = p z / Complex.Gamma (-z) := by
  constructor
  · rintro ⟨hF, heq⟩
    have hFnat : ∀ m : ℕ, F (m : ℂ) = 0 := by
      intro m; induction m with
      | zero => simpa using heq 0
      | succ m ih =>
        have h := heq ((m + 1 : ℕ) : ℂ)
        rw [Nat.cast_add_one, add_sub_cancel_right, ih, mul_zero, zero_add] at h
        simpa [Nat.cast_add_one] using h
    refine ⟨charlierPeriodicFactor F, differentiable_charlierPeriodicFactor hF hFnat,
      periodic_charlierPeriodicFactor hF heq, fun z ↦ ?_⟩
    by_cases hz : ∃ m : ℕ, z = (m : ℂ)
    · rcases hz with ⟨m, rfl⟩
      rw [hFnat m, Complex.Gamma_neg_nat_eq_zero, div_zero]
    · push Not at hz
      rw [charlierPeriodicFactor_of_not_nat hz,
        mul_div_cancel_right₀ _ (Complex.Gamma_ne_zero fun m hm ↦ hz m (by linear_combination -hm))]
  · rintro ⟨p, hp, hper, hrep⟩
    refine ⟨?_, fun z ↦ ?_⟩
    · have hEq : F = fun z : ℂ ↦ p z * (Complex.Gamma (-z))⁻¹ := by
        ext z; rw [hrep z, div_eq_mul_inv]
      rw [hEq]
      exact hp.mul (Complex.differentiable_one_div_Gamma.comp differentiable_id.neg)
    · rw [hrep (z - 1), hrep z, hper z,
        show -(z - 1) = (-z) + 1 by ring, div_eq_mul_inv, div_eq_mul_inv,
        Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-z)]
      ring

/-- **Complete characterization of entire solutions of the Meixner shift equation**:
for `μ < 1`, an entire function `F : ℂ → ℂ` satisfies `z F(z - 1) + (1 - μ) F(z) = 0` for all
`z : ℂ` if and only if `F(z) = p(z) (1 - μ)^{-z} / Γ(-z)` (with `(1 - μ)^{-z} = exp(-z log(1 - μ))`)
for an entire `1`-periodic function `p : ℂ → ℂ`. -/
theorem entire_meixner_shift_eq_iff {μ : ℝ} (hμ : μ < 1) (F : ℂ → ℂ) :
    (Differentiable ℂ F ∧ ∀ z : ℂ, z * F (z - 1) + ((1 - μ : ℝ) : ℂ) * F z = 0) ↔
      ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ (∀ z : ℂ, p (z - 1) = p z) ∧
        ∀ z : ℂ, F z = p z * ((1 - μ : ℝ) : ℂ) ^ (-z) / Complex.Gamma (-z) := by
  have h1m_pos : 0 < 1 - μ := sub_pos.mpr hμ
  have h1m_ne : ((1 - μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1m_pos.ne'
  let L : ℂ := (Real.log (1 - μ) : ℂ)
  have hexp_L : Complex.exp L = ((1 - μ : ℝ) : ℂ) := by
    simp only [L, ← Complex.ofReal_exp, Real.exp_log h1m_pos]
  let G : ℂ → ℂ := fun z ↦ Complex.exp (z * L) * F z
  have hFG : ∀ z : ℂ, F z = Complex.exp (-z * L) * G z := fun z ↦ by
    simp only [G, ← mul_assoc, ← Complex.exp_add, show -z * L + z * L = 0 by ring,
      Complex.exp_zero, one_mul]
  have hG_char :
      (Differentiable ℂ F ∧ ∀ z : ℂ, z * F (z - 1) + ((1 - μ : ℝ) : ℂ) * F z = 0) ↔
        (Differentiable ℂ G ∧ ∀ z : ℂ, z * G (z - 1) + G z = 0) := by
    constructor
    · rintro ⟨hF, heq⟩
      refine ⟨(Complex.differentiable_exp.comp (differentiable_id.mul_const L)).mul hF, fun z ↦ ?_⟩
      have hexp_split : Complex.exp (z * L) =
          Complex.exp ((z - 1) * L) * ((1 - μ : ℝ) : ℂ) := by
        rw [← hexp_L, ← Complex.exp_add]; congr 1; ring
      simp only [G, hexp_split]
      calc
        z * (Complex.exp ((z - 1) * L) * F (z - 1)) +
            Complex.exp ((z - 1) * L) * ((1 - μ : ℝ) : ℂ) * F z
          = Complex.exp ((z - 1) * L) *
              (z * F (z - 1) + ((1 - μ : ℝ) : ℂ) * F z) := by ring
        _ = 0 := by rw [heq z, mul_zero]
    · rintro ⟨hG, heq⟩
      refine ⟨?_, fun z ↦ ?_⟩
      · have hEq : F = fun z : ℂ ↦ Complex.exp (-z * L) * G z := funext hFG
        rw [hEq]
        exact (Complex.differentiable_exp.comp (differentiable_id.neg.mul_const L)).mul hG
      · have hexp_split : Complex.exp (-(z - 1) * L) =
            Complex.exp (-z * L) * ((1 - μ : ℝ) : ℂ) := by
          rw [← hexp_L, ← Complex.exp_add]; congr 1; ring
        rw [hFG (z - 1), hFG z, hexp_split]
        calc
          z * (Complex.exp (-z * L) * ((1 - μ : ℝ) : ℂ) * G (z - 1)) +
              ((1 - μ : ℝ) : ℂ) * (Complex.exp (-z * L) * G z)
            = Complex.exp (-z * L) * ((1 - μ : ℝ) : ℂ) *
                (z * G (z - 1) + G z) := by ring
          _ = 0 := by rw [heq z, mul_zero]
  rw [hG_char, entire_charlier_shift_eq_iff G]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun z ↦ ?_
  rw [one_sub_ofReal_cpow_eq_exp hμ (-z)]
  constructor
  · intro h
    rw [hFG z, h]
    simp only [L]; ring
  · intro h
    have hmul := congr_arg (fun w ↦ Complex.exp (z * L) * w) h
    simp only [G] at hmul ⊢
    rw [hmul]
    have hexp_cancel : Complex.exp (z * L) * Complex.exp (-z * L) = 1 := by
      rw [← Complex.exp_add, show z * L + -z * L = 0 by ring, Complex.exp_zero]
    calc
      Complex.exp (z * L) * (p z * Complex.exp (-z * L) / Complex.Gamma (-z))
        = (Complex.exp (z * L) * Complex.exp (-z * L)) * (p z / Complex.Gamma (-z)) := by
            simp only [L]; ring
      _ = p z / Complex.Gamma (-z) := by rw [hexp_cancel, one_mul]

/-- Uniqueness of the entire `1`-periodic factor in the Charlier representation
`F(z) = p(z) / Γ(-z)`. -/
theorem charlier_shift_periodic_factor_unique {p₁ p₂ : ℂ → ℂ}
    (hp₁ : Differentiable ℂ p₁) (hp₂ : Differentiable ℂ p₂)
    (heq : ∀ z : ℂ, p₁ z / Complex.Gamma (-z) = p₂ z / Complex.Gamma (-z)) :
    p₁ = p₂ := by
  have hdense : Set.EqOn p₁ p₂ ((Set.range (Nat.cast : ℕ → ℂ))ᶜ) := by
    intro z hz
    have hz_notN : ∀ m : ℕ, z ≠ (m : ℂ) := fun m h ↦ hz ⟨m, h.symm⟩
    have hG : Complex.Gamma (-z) ≠ 0 :=
      Complex.Gamma_ne_zero fun m hm ↦ hz_notN m (by linear_combination -hm)
    have h := heq z
    rwa [div_left_inj₀ hG] at h
  exact Continuous.ext_on dense_compl_range_natCast hp₁.continuous hp₂.continuous hdense

/-- Uniqueness of the entire `1`-periodic factor in the Meixner representation
`F(z) = p(z) (1 - μ)^{-z} / Γ(-z)` (`μ < 1`). -/
theorem meixner_shift_periodic_factor_unique {μ : ℝ} (hμ : μ < 1) {p₁ p₂ : ℂ → ℂ}
    (hp₁ : Differentiable ℂ p₁) (hp₂ : Differentiable ℂ p₂)
    (heq : ∀ z : ℂ,
      p₁ z * ((1 - μ : ℝ) : ℂ) ^ (-z) / Complex.Gamma (-z) =
        p₂ z * ((1 - μ : ℝ) : ℂ) ^ (-z) / Complex.Gamma (-z)) :
    p₁ = p₂ := by
  have h1m_ne : ((1 - μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hμ).ne'
  refine charlier_shift_periodic_factor_unique hp₁ hp₂ fun z ↦ ?_
  have hcpow_ne : ((1 - μ : ℝ) : ℂ) ^ (-z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1m_ne]; exact Complex.exp_ne_zero _
  have h := heq z
  simp only [mul_div_right_comm] at h
  exact mul_right_cancel₀ hcpow_ne h

end FunctionalEquations

end Papers.arxiv_2608_27495
