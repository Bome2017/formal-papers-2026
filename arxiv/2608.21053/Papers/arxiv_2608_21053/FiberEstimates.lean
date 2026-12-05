module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.HeatFourier

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Heat-Kernel Localization and Transition Estimates on the Elliptic Fiber for `arXiv:2608.21053`

Uniform Gaussian localization bound `\eqref{eq:heat-localization}` for the elliptic fiber heat
kernel `k_t(w)` and its logarithmic derivative `t ∂_{\bar w} log k_t(w)`, together with the
three-regime transition inequality `\cref{lem:heat-transition}` (`\eqref{eq:heat-transition}`) on
`(0, 1] × EllipticFiber`.

## Main declarations

- `heatLocConst`, `one_le_heatLocConst`, `heatLocConst_pos`: absolute localization constant
  `C₀ ≥ 1`.
- `mul_heatKernel_le_heatLocConst`: uniform short-time bound `t k_t(w) ≤ C₀` for `t ∈ (0, 1]`.
- `heatKernel_localization`: heat-kernel localization bound `\eqref{eq:heat-localization}`.
- `heatTransition_le`, `heatTransition_le_of_sq`: transition estimate `\cref{lem:heat-transition}`
  (`\eqref{eq:heat-transition}`).

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §3.3:
  `\eqref{eq:heat-localization}`, `\cref{lem:heat-transition}` (`\eqref{eq:heat-transition}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2608_21053

/-! ### 1. Lattice Gaussian Bounds and Fundamental Representatives -/

private lemma summable_lattice_norm_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun l : ellipticLattice ↦ ‖(l : ℂ)‖ ^ k * Real.exp (-c * ‖(l : ℂ)‖ ^ 2) := by
  refine (summable_norm_sub_pow_mul_exp (inv_pos.mpr hc) (0 : ℂ) k).congr fun l ↦ ?_
  simp only [zero_sub, norm_neg, div_inv_eq_mul]
  ring_nf

private lemma summable_linear_lattice_gaussian {a c : ℝ} (hc : 0 < c) :
    Summable fun l : ellipticLattice ↦ (a + ‖(l : ℂ)‖) * Real.exp (-c * ‖(l : ℂ)‖ ^ 2) := by
  have h0 : Summable fun l : ellipticLattice ↦ a * Real.exp (-c * ‖(l : ℂ)‖ ^ 2) := by
    simpa using (summable_lattice_norm_pow_mul_exp hc 0).mul_left a
  have h1 : Summable fun l : ellipticLattice ↦ ‖(l : ℂ)‖ * Real.exp (-c * ‖(l : ℂ)‖ ^ 2) := by
    simpa using summable_lattice_norm_pow_mul_exp hc 1
  exact (h0.add h1).congr fun l ↦ by ring

private def locLatticeBound₀ : ℝ :=
  Real.exp (1 / 2 + 2 * Real.pi ^ 2) *
    ∑' l : ellipticLattice, Real.exp (-(1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2)

private def locLatticeBound₁ : ℝ :=
  Real.exp (1 / 2 + 2 * Real.pi ^ 2) *
    ∑' l : ellipticLattice,
      (1 / 2 + Real.pi + ‖(l : ℂ)‖) * Real.exp (-(1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2)

private def locSmallDistBound : ℝ :=
  ∑' l : ellipticLattice, (1 / 4 + ‖(l : ℂ)‖) * Real.exp (-(1 / 4 : ℝ) * ‖(l : ℂ)‖ ^ 2)

private def locPreConst : ℝ :=
  max (max (2 * locLatticeBound₀) (1 + 4 * locLatticeBound₁)) (max locSmallDistBound 4)

private lemma locPreConst_ge_four : 4 ≤ locPreConst :=
  le_trans (le_max_right _ _) (le_max_right _ _)

private lemma locPreConst_nonneg : 0 ≤ locPreConst :=
  le_trans (by norm_num) locPreConst_ge_four

/-- Absolute localization constant `C₀ ≥ 1` for the elliptic fiber heat kernel
(`\eqref{eq:heat-localization}`). -/
def heatLocConst : ℝ :=
  max (max (4 * locPreConst ^ 2) (2 * locPreConst ^ 3)) (locPreConst * Real.exp 1)

/-- The localization constant satisfies `1 ≤ heatLocConst`. -/
theorem one_le_heatLocConst : 1 ≤ heatLocConst := by
  have h4 : (1 : ℝ) ≤ 4 * locPreConst ^ 2 := by nlinarith [locPreConst_ge_four]
  exact h4.trans (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Strict positivity `0 < heatLocConst`. -/
theorem heatLocConst_pos : 0 < heatLocConst :=
  lt_of_lt_of_le zero_lt_one one_le_heatLocConst

private lemma locPreConst_le_heatLocConst : locPreConst ≤ heatLocConst :=
  (le_mul_of_one_le_right locPreConst_nonneg (Real.one_le_exp zero_le_one)).trans
    (le_max_right _ _)

private lemma exists_fundamental_rep (w : EllipticFiber) :
    ∃ z : ℂ, ellipticProj z = w ∧ |z.re| ≤ 1 / 2 ∧ |z.im| ≤ Real.pi := by
  induction w using Quotient.inductionOn with | h z₀ =>
  let m : ℤ := ⌊z₀.re + 1 / 2⌋
  let n : ℤ := ⌊z₀.im / (2 * Real.pi) + 1 / 2⌋
  let z : ℂ := z₀ - ((m : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I))
  refine ⟨z, Quotient.sound ⟨⟨z - z₀, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [mem_ellipticLattice_iff]
    exact ⟨-m, -n, by simp only [z]; push_cast; ring⟩
  · change (z - z₀) + z₀ = z; ring
  · have hm1 : (m : ℝ) ≤ z₀.re + 1 / 2 := Int.floor_le _
    have hm2 : z₀.re + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    rw [show z.re = z₀.re - (m : ℝ) by simp [z]]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hn1 : (n : ℝ) ≤ z₀.im / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have hn2 : z₀.im / (2 * Real.pi) + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 := mul_le_mul_of_nonneg_right hn1 Real.two_pi_pos.le
    have h2 := mul_lt_mul_of_pos_right hn2 Real.two_pi_pos
    have hcancel : (z₀.im / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = z₀.im + Real.pi := by
      field_simp
    rw [hcancel] at h1 h2
    rw [show z.im = z₀.im - 2 * Real.pi * (n : ℝ) by simp [z]; ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma quadratic_lattice_shift_bounds {a x : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ a / 2) (k : ℤ) :
    0 ≤ (a * k) ^ 2 - 2 * (a * k) * x ∧
      (1 / 2 : ℝ) * (a * k) ^ 2 - a ^ 2 / 2 ≤ (a * k) ^ 2 - 2 * (a * k) * x := by
  have hk_abs : 2 * (a * k) * x ≤ a ^ 2 * |(k : ℝ)| := by
    have h2 : |2 * (a * k) * x| = 2 * a * |(k : ℝ)| * |x| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg ha]; ring
    have h3 : 2 * a * |(k : ℝ)| * |x| ≤ 2 * a * |(k : ℝ)| * (a / 2) := by gcongr
    linarith [le_abs_self (2 * (a * k) * x),
      show 2 * a * |(k : ℝ)| * (a / 2) = a ^ 2 * |(k : ℝ)| by ring]
  refine ⟨?_, ?_⟩
  · by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have hsq : a ^ 2 * |(k : ℝ)| ≤ (a * k) ^ 2 := by
        calc a ^ 2 * |(k : ℝ)| ≤ a ^ 2 * (|(k : ℝ)| * |(k : ℝ)|) := by
              gcongr; exact le_mul_of_one_le_right (abs_nonneg _) hk1
          _ = (a * k) ^ 2 := by rw [← sq, sq_abs]; ring
      linarith
  · have hdiff : (a * k) ^ 2 - a ^ 2 * |(k : ℝ)| - ((1 / 2 : ℝ) * (a * k) ^ 2 - a ^ 2 / 2) =
        (1 / 2 : ℝ) * a ^ 2 * (|(k : ℝ)| - 1) ^ 2 := by
      calc (a * k) ^ 2 - a ^ 2 * |(k : ℝ)| - ((1 / 2 : ℝ) * (a * k) ^ 2 - a ^ 2 / 2)
          = (1 / 2 : ℝ) * a ^ 2 * (k : ℝ) ^ 2 - a ^ 2 * |(k : ℝ)| + a ^ 2 / 2 := by ring
        _ = (1 / 2 : ℝ) * a ^ 2 * |(k : ℝ)| ^ 2 - a ^ 2 * |(k : ℝ)| + a ^ 2 / 2 := by rw [sq_abs]
        _ = (1 / 2 : ℝ) * a ^ 2 * (|(k : ℝ)| - 1) ^ 2 := by ring
    have hpos : 0 ≤ (1 / 2 : ℝ) * a ^ 2 * (|(k : ℝ)| - 1) ^ 2 := by positivity
    linarith

private lemma lattice_sub_sq_split (z : ℂ) (m n : ℤ) (l : ellipticLattice)
    (hl : (l : ℂ) = (m : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I)) :
    ‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2 =
      ((m : ℝ) ^ 2 - 2 * (m : ℝ) * z.re) +
        ((2 * Real.pi * n) ^ 2 - 2 * (2 * Real.pi * n) * z.im) ∧
      ‖(l : ℂ)‖ ^ 2 = (m : ℝ) ^ 2 + (2 * Real.pi * n) ^ 2 := by
  have h1 : ‖z - (l : ℂ)‖ ^ 2 = (z.re - m) ^ 2 + (z.im - 2 * Real.pi * n) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hl]; simp [sq]; ring
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have h3 : ‖(l : ℂ)‖ ^ 2 = (m : ℝ) ^ 2 + (2 * Real.pi * n) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hl]; simp [sq]; ring
  exact ⟨by rw [h1, h2]; ring, h3⟩

private lemma lattice_shift_nonneg_and_lower {z : ℂ} (hre : |z.re| ≤ 1 / 2)
    (him : |z.im| ≤ Real.pi) (l : ellipticLattice) :
    0 ≤ ‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2 - (1 / 2 + 2 * Real.pi ^ 2) ≤
        ‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2 := by
  obtain ⟨m, n, hl⟩ := (mem_ellipticLattice_iff (l : ℂ)).mp l.2
  obtain ⟨hsplit, hnorm⟩ := lattice_sub_sq_split z m n l hl
  have hre_b := quadratic_lattice_shift_bounds zero_le_one (by simpa using hre) m
  have him_b := quadratic_lattice_shift_bounds Real.two_pi_pos.le
    (by simpa [mul_div_cancel_left₀] using him) n
  simp only [one_mul, one_pow] at hre_b
  rw [hsplit, hnorm]
  exact ⟨add_nonneg hre_b.1 him_b.1,
    by linarith [hre_b.2, him_b.2, show (2 * Real.pi) ^ 2 / 2 = 2 * Real.pi ^ 2 by ring]⟩

private lemma one_le_norm_of_ne_zero {l : ellipticLattice} (hl : l ≠ 0) : 1 ≤ ‖(l : ℂ)‖ := by
  obtain ⟨m, n, hmn⟩ := (mem_ellipticLattice_iff (l : ℂ)).mp l.2
  have hnorm : ‖(l : ℂ)‖ ^ 2 = (m : ℝ) ^ 2 + (2 * Real.pi * n) ^ 2 :=
    (lattice_sub_sq_split 0 m n l hmn).2
  have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h; push Not at h
    exact hl (Subtype.ext (by rw [hmn, h.1, h.2]; simp))
  have hsq : 1 ≤ ‖(l : ℂ)‖ ^ 2 := by
    rw [hnorm]
    rcases hmn_ne with hm | hn
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast (by rcases lt_or_gt_of_ne hm with h | h <;> nlinarith : (1 : ℤ) ≤ m ^ 2)
      linarith [sq_nonneg (2 * Real.pi * n)]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (by rcases lt_or_gt_of_ne hn with h | h <;> nlinarith : (1 : ℤ) ≤ n ^ 2)
      have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
      rw [mul_pow]
      linarith [one_le_mul_of_one_le_of_one_le hpi hn1, sq_nonneg (m : ℝ)]
  exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg _)

private lemma norm_sq_div_two_le_sub {z : ℂ} (hz : ‖z‖ < 1 / 4) {l : ellipticLattice}
    (hl : l ≠ 0) :
    (1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2 ≤ ‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2 := by
  have hl1 : 1 ≤ ‖(l : ℂ)‖ := one_le_norm_of_ne_zero hl
  have htri : ‖(l : ℂ)‖ - ‖z‖ ≤ ‖z - (l : ℂ)‖ := by
    have h := norm_add_le ((l : ℂ) - z) z
    simp only [sub_add_cancel, norm_sub_rev] at h; linarith
  have hsq : (‖(l : ℂ)‖ - ‖z‖) ^ 2 ≤ ‖z - (l : ℂ)‖ ^ 2 := by
    have : 0 ≤ ‖(l : ℂ)‖ - ‖z‖ := by linarith
    nlinarith [norm_nonneg (z - (l : ℂ))]
  have h2 : 2 * ‖z‖ * ‖(l : ℂ)‖ ≤ (1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2 := by
    calc 2 * ‖z‖ * ‖(l : ℂ)‖ ≤ (1 / 2 : ℝ) * ‖(l : ℂ)‖ := by nlinarith
      _ ≤ (1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2 := by nlinarith
  nlinarith

/-! ### 2. Heat-Kernel Localization Lemma (`\eqref{eq:heat-localization}`) -/

private lemma summable_norm_mul_exp_neg_sub_sq_div {t : ℝ} (ht0 : 0 < t) (z : ℂ) :
    Summable fun l : ellipticLattice ↦
      ‖z - (l : ℂ)‖ * Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t) := by
  refine ((summable_norm_sub_pow_mul_exp ht0 z 1).mul_left
    (Real.exp (‖z‖ ^ 2 / t))).congr fun l ↦ ?_
  rw [pow_one, mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma summable_ite_norm_mul_exp_neg_sub_sq_div {t : ℝ} (ht0 : 0 < t) (z : ℂ) :
    Summable fun l : ellipticLattice ↦
      if l = 0 then (0 : ℝ)
      else ‖z - (l : ℂ)‖ * Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t) :=
  (summable_norm_mul_exp_neg_sub_sq_div ht0 z).of_nonneg_of_le
    (fun l ↦ by split_ifs <;> positivity)
    fun l ↦ by split_ifs <;> [positivity; exact le_rfl]

private lemma exp_neg_sub_sq_div_le {t : ℝ} (ht : t ∈ Set.Ioc 0 1) {z : ℂ}
    (hre : |z.re| ≤ 1 / 2) (him : |z.im| ≤ Real.pi) (l : ellipticLattice) :
    Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t) ≤
      Real.exp (1 / 2 + 2 * Real.pi ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2) := by
  obtain ⟨hs0, hsl⟩ := lattice_shift_nonneg_and_lower hre him l
  have hdiv := le_div_self hs0 ht.1 ht.2
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [neg_div] at *; linarith

private lemma tsum_exp_neg_sub_sq_div_le {t : ℝ} (ht : t ∈ Set.Ioc 0 1) {z : ℂ}
    (hre : |z.re| ≤ 1 / 2) (him : |z.im| ≤ Real.pi) :
    ∑' l : ellipticLattice, Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t) ≤
      locLatticeBound₀ := by
  have hsum_lhs : Summable fun l : ellipticLattice ↦
      Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t) := by
    refine ((summable_heatKernelLift ht.1 z).mul_left (Real.exp (‖z‖ ^ 2 / t))).congr fun l ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  have hsum_rhs : Summable fun l : ellipticLattice ↦
      Real.exp (1 / 2 + 2 * Real.pi ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2) := by
    simpa using (summable_lattice_norm_pow_mul_exp (by norm_num : (0 : ℝ) < 1 / 2) 0).mul_left _
  exact (hsum_lhs.tsum_le_tsum (exp_neg_sub_sq_div_le ht hre him) hsum_rhs).trans_eq
    tsum_mul_left

private lemma tsum_norm_mul_exp_neg_sub_sq_div_le {t : ℝ} (ht : t ∈ Set.Ioc 0 1) {z : ℂ}
    (hre : |z.re| ≤ 1 / 2) (him : |z.im| ≤ Real.pi) :
    ∑' l : ellipticLattice, ‖z - (l : ℂ)‖ * Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t) ≤
      locLatticeBound₁ := by
  have hz_norm : ‖z‖ ≤ 1 / 2 + Real.pi :=
    (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre him)
  have hsum_rhs := (summable_linear_lattice_gaussian (a := 1 / 2 + Real.pi)
    (by norm_num : (0 : ℝ) < 1 / 2)).mul_left (Real.exp (1 / 2 + 2 * Real.pi ^ 2))
  have hle (l : ellipticLattice) :
      ‖z - (l : ℂ)‖ * Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t) ≤
        Real.exp (1 / 2 + 2 * Real.pi ^ 2) *
          ((1 / 2 + Real.pi + ‖(l : ℂ)‖) * Real.exp (-(1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2)) := by
    have hnorm_le : ‖z - (l : ℂ)‖ ≤ 1 / 2 + Real.pi + ‖(l : ℂ)‖ :=
      (norm_sub_le z (l : ℂ)).trans (add_le_add hz_norm le_rfl)
    exact (mul_le_mul hnorm_le (exp_neg_sub_sq_div_le ht hre him l) (Real.exp_pos _).le
      (by positivity)).trans_eq (by ring)
  exact ((summable_norm_mul_exp_neg_sub_sq_div ht.1 z).tsum_le_tsum hle hsum_rhs).trans_eq
    tsum_mul_left

private lemma tsum_ite_norm_mul_exp_neg_sub_sq_div_le {t : ℝ} (ht : t ∈ Set.Ioc 0 1)
    {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    ∑' l : ellipticLattice,
        (if l = 0 then (0 : ℝ)
        else ‖z - (l : ℂ)‖ * Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t)) ≤
      locSmallDistBound * Real.exp (-1 / (4 * t)) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hsum_rhs := (summable_linear_lattice_gaussian (a := 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4)).mul_left (Real.exp (-1 / (4 * t)))
  have hle (l : ellipticLattice) :
      (if l = 0 then (0 : ℝ)
      else ‖z - (l : ℂ)‖ * Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t)) ≤
        Real.exp (-1 / (4 * t)) *
          ((1 / 4 + ‖(l : ℂ)‖) * Real.exp (-(1 / 4 : ℝ) * ‖(l : ℂ)‖ ^ 2)) := by
    split_ifs with hl
    · positivity
    · have hl1 : 1 ≤ ‖(l : ℂ)‖ := one_le_norm_of_ne_zero hl
      have hs := norm_sq_div_two_le_sub hz hl
      have hs_half : 1 / 2 ≤ ‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2 := by
        have : 1 ≤ ‖(l : ℂ)‖ ^ 2 := by nlinarith
        linarith
      have hA : 1 / (4 * t) ≤ (‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / (2 * t) := by
        rw [show (1 / (4 * t) : ℝ) = (1 / 2) / (2 * t) by ring]
        exact div_le_div_of_nonneg_right hs_half (by positivity)
      have hB : (1 / 4 : ℝ) * ‖(l : ℂ)‖ ^ 2 ≤ (‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / (2 * t) := by
        calc (1 / 4 : ℝ) * ‖(l : ℂ)‖ ^ 2 = ((1 / 2 : ℝ) * ‖(l : ℂ)‖ ^ 2) / 2 := by ring
          _ ≤ (‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / 2 := div_le_div_of_nonneg_right hs zero_le_two
          _ ≤ (‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / (2 * t) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
      have hexp : Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t) ≤
          Real.exp (-1 / (4 * t)) * Real.exp (-(1 / 4 : ℝ) * ‖(l : ℂ)‖ ^ 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hsp : -(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t =
            -((‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / (2 * t)) -
              (‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / (2 * t) := by ring
        simp only [neg_div] at hsp ⊢; linarith
      exact (mul_le_mul ((norm_sub_le z (l : ℂ)).trans (add_le_add hz.le le_rfl)) hexp
        (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  exact ((summable_ite_norm_mul_exp_neg_sub_sq_div ht0 z).tsum_le_tsum hle hsum_rhs).trans_eq
    (by rw [tsum_mul_left, locSmallDistBound, mul_comm])

private lemma mul_heatKernel_le_of_rep {t : ℝ} (ht : t ∈ Set.Ioc 0 1) {z : ℂ}
    (hre : |z.re| ≤ 1 / 2) (him : |z.im| ≤ Real.pi) :
    t * heatKernel t (ellipticProj z) ≤ locPreConst * Real.exp (-‖z‖ ^ 2 / t) := by
  have ht0 : 0 < t := ht.1
  rw [heatKernel_ellipticProj, heatKernelLift_def]
  have hts : ∑' l : ellipticLattice, Real.exp (-‖z - (l : ℂ)‖ ^ 2 / t) =
      Real.exp (-‖z‖ ^ 2 / t) *
        ∑' l : ellipticLattice, Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hts, ← mul_assoc, show t * (2 / t) = 2 by field_simp]
  have h2b : 2 * locLatticeBound₀ ≤ locPreConst := le_trans (le_max_left _ _) (le_max_left _ _)
  calc 2 * (Real.exp (-‖z‖ ^ 2 / t) *
        ∑' l : ellipticLattice, Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t))
      ≤ 2 * (Real.exp (-‖z‖ ^ 2 / t) * locLatticeBound₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (tsum_exp_neg_sub_sq_div_le ht hre him) (Real.exp_pos _).le) zero_le_two
    _ = (2 * locLatticeBound₀) * Real.exp (-‖z‖ ^ 2 / t) := by ring
    _ ≤ locPreConst * Real.exp (-‖z‖ ^ 2 / t) :=
        mul_le_mul_of_nonneg_right h2b (Real.exp_pos _).le

/-- Uniform short-time bound `t * heatKernel t w ≤ heatLocConst` for `t ∈ (0, 1]`. -/
theorem mul_heatKernel_le_heatLocConst :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ w : EllipticFiber, t * heatKernel t w ≤ heatLocConst := by
  intro t ht w
  obtain ⟨z, rfl, hre, him⟩ := exists_fundamental_rep w
  have hexp : Real.exp (-‖z‖ ^ 2 / t) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.1.le)
  calc t * heatKernel t (ellipticProj z) ≤ locPreConst * Real.exp (-‖z‖ ^ 2 / t) :=
        mul_heatKernel_le_of_rep ht hre him
    _ ≤ locPreConst := mul_le_of_le_one_right locPreConst_nonneg hexp
    _ ≤ heatLocConst := locPreConst_le_heatLocConst

private lemma norm_mul_fiberDelBar_log_heatKernel_le_of_rep {t : ℝ} (ht : t ∈ Set.Ioc 0 1)
    {z : ℂ} (hre : |z.re| ≤ 1 / 2) (him : |z.im| ≤ Real.pi) :
    ‖(t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) (ellipticProj z)‖ ≤
      locPreConst * (‖z‖ + Real.exp (-1 / (locPreConst * t))) := by
  have ht0 : 0 < t := ht.1
  rw [mul_fiberDelBar_log_heatKernel ht0 z, norm_neg]
  have hsum_vec : Summable fun l : ellipticLattice ↦
      (z - (l : ℂ)) * (heatProbWeight t z l : ℂ) := by
    refine Summable.of_norm_bounded (summable_norm_sub_pow_mul_heatProbWeight ht0 z 1) fun l ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatProbWeight_nonneg t z l), pow_one]
  let tailC : ellipticLattice → ℂ := fun l ↦
    if l = 0 then 0 else (z - (l : ℂ)) * (heatProbWeight t z l : ℂ)
  have hsum_tail : Summable fun l : ellipticLattice ↦ ‖tailC l‖ := by
    refine (summable_norm_sub_pow_mul_heatProbWeight ht0 z 1).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun l ↦ ?_
    dsimp only [tailC]; split_ifs
    · rw [norm_zero, pow_one]; exact mul_nonneg (norm_nonneg _) (heatProbWeight_nonneg t z l)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatProbWeight_nonneg t z l), pow_one]
  have hterm0 : ‖(z - ((0 : ellipticLattice) : ℂ)) * (heatProbWeight t z 0 : ℂ)‖ ≤ ‖z‖ := by
    have hp0 : heatProbWeight t z 0 ≤ 1 := by
      have h := heatProbWeight_le_div_exp ht0 z 0 0
      rwa [div_self (Real.exp_pos _).ne'] at h
    have hzero : ((0 : ellipticLattice) : ℂ) = 0 := rfl
    rw [hzero, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (heatProbWeight_nonneg t z 0)]
    exact mul_le_of_le_one_right (norm_nonneg z) hp0
  have htail_le : ∑' l : ellipticLattice, ‖tailC l‖ ≤
      ∑' l : ellipticLattice,
        (if l = 0 then (0 : ℝ)
        else ‖z - (l : ℂ)‖ * Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t)) := by
    refine hsum_tail.tsum_le_tsum (fun l ↦ ?_) (summable_ite_norm_mul_exp_neg_sub_sq_div ht0 z)
    dsimp only [tailC]; split_ifs with hl
    · rw [norm_zero]
    · have hp := heatProbWeight_le_div_exp ht0 z l 0
      have hzero : ((0 : ellipticLattice) : ℂ) = 0 := rfl
      rw [hzero, sub_zero, ← Real.exp_sub,
        show -‖z - (l : ℂ)‖ ^ 2 / t - -‖z‖ ^ 2 / t =
          -(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t by ring] at hp
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatProbWeight_nonneg t z l)]
      exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hnorm_total : ‖∑' l : ellipticLattice, (z - (l : ℂ)) * (heatProbWeight t z l : ℂ)‖ ≤
      ‖z‖ + ∑' l : ellipticLattice, ‖tailC l‖ := by
    rw [hsum_vec.tsum_eq_add_tsum_ite (0 : ellipticLattice)]
    exact (norm_add_le _ _).trans (add_le_add hterm0 (norm_tsum_le_tsum_norm hsum_tail))
  rcases le_or_gt (1 / 4 : ℝ) ‖z‖ with hz_ge | hz_lt
  · have hfull : ∑' l : ellipticLattice,
        (if l = 0 then (0 : ℝ)
        else ‖z - (l : ℂ)‖ * Real.exp (-(‖z - (l : ℂ)‖ ^ 2 - ‖z‖ ^ 2) / t)) ≤
        locLatticeBound₁ :=
      ((summable_ite_norm_mul_exp_neg_sub_sq_div ht0 z).tsum_le_tsum
        (fun l ↦ by split_ifs <;> [positivity; exact le_rfl])
        (summable_norm_mul_exp_neg_sub_sq_div ht0 z)).trans
        (tsum_norm_mul_exp_neg_sub_sq_div_le ht hre him)
    have hnn : 0 ≤ locLatticeBound₁ := mul_nonneg (Real.exp_pos _).le
      (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
    have h4 : locLatticeBound₁ ≤ 4 * locLatticeBound₁ * ‖z‖ := by
      calc locLatticeBound₁ = locLatticeBound₁ * 1 := (mul_one _).symm
        _ ≤ locLatticeBound₁ * (4 * ‖z‖) := mul_le_mul_of_nonneg_left (by linarith) hnn
        _ = 4 * locLatticeBound₁ * ‖z‖ := by ring
    have h1 : (1 + 4 * locLatticeBound₁) * ‖z‖ ≤ locPreConst * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (norm_nonneg _)
    have h2 : locPreConst * ‖z‖ ≤ locPreConst * (‖z‖ + Real.exp (-1 / (locPreConst * t))) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) locPreConst_nonneg
    linarith
  · have hsmall := htail_le.trans (tsum_ite_norm_mul_exp_neg_sub_sq_div_le ht hz_lt)
    have hexp_le : Real.exp (-1 / (4 * t)) ≤ Real.exp (-1 / (locPreConst * t)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [locPreConst_ge_four])
    have hterm2 : locSmallDistBound * Real.exp (-1 / (4 * t)) ≤
        locPreConst * Real.exp (-1 / (locPreConst * t)) :=
      mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hexp_le (Real.exp_pos _).le
        locPreConst_nonneg
    have h1 : ‖z‖ ≤ locPreConst * ‖z‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_trans (by norm_num) locPreConst_ge_four)
    calc ‖∑' l : ellipticLattice, (z - (l : ℂ)) * (heatProbWeight t z l : ℂ)‖
        ≤ ‖z‖ + ∑' l : ellipticLattice, ‖tailC l‖ := hnorm_total
      _ ≤ ‖z‖ + locSmallDistBound * Real.exp (-1 / (4 * t)) := add_le_add le_rfl hsmall
      _ ≤ locPreConst * ‖z‖ + locPreConst * Real.exp (-1 / (locPreConst * t)) :=
          add_le_add h1 hterm2
      _ = locPreConst * (‖z‖ + Real.exp (-1 / (locPreConst * t))) := by ring

/-- Heat-kernel localization estimate `\eqref{eq:heat-localization}` on `(0, 1] × EllipticFiber`:
`t * k_t(w) ≤ C₀ * exp(-|t ∂_{\bar w} log k_t(w)|² / (C₀ t))`. -/
theorem heatKernel_localization :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ w : EllipticFiber,
      t * heatKernel t w ≤
        heatLocConst *
          Real.exp (-(‖(t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w‖ ^ 2) /
            (heatLocConst * t)) := by
  intro t ht w
  have ht0 : 0 < t := ht.1
  obtain ⟨z, rfl, hre, him⟩ := exists_fundamental_rep w
  set G : ℝ := ‖(t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) (ellipticProj z)‖
  have hk := mul_heatKernel_le_of_rep ht hre him
  have hG := norm_mul_fiberDelBar_log_heatKernel_le_of_rep ht hre him
  have hpre_pos : 0 < locPreConst := lt_of_lt_of_le (by norm_num) locPreConst_ge_four
  have hC0_pos : 0 < heatLocConst := heatLocConst_pos
  by_cases hbig : 2 * locPreConst * Real.exp (-1 / (locPreConst * t)) < G
  · have hd_ge : G / (2 * locPreConst) ≤ ‖z‖ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hd_sq : G ^ 2 / (4 * locPreConst ^ 2) ≤ ‖z‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by positivity)) hd_ge 2
      linarith [show (G / (2 * locPreConst)) ^ 2 = G ^ 2 / (4 * locPreConst ^ 2) by ring]
    have hexp_arg : -‖z‖ ^ 2 / t ≤ -(G ^ 2) / (heatLocConst * t) := by
      have h4sq : 4 * locPreConst ^ 2 ≤ heatLocConst :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      calc -‖z‖ ^ 2 / t ≤ -(G ^ 2 / (4 * locPreConst ^ 2)) / t := by gcongr
        _ = -(G ^ 2) / (4 * locPreConst ^ 2 * t) := by ring
        _ ≤ -(G ^ 2) / (heatLocConst * t) := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg G) (by positivity)
              (mul_le_mul_of_nonneg_right h4sq ht0.le)
    exact hk.trans (mul_le_mul locPreConst_le_heatLocConst (Real.exp_le_exp.mpr hexp_arg)
      (Real.exp_pos _).le hC0_pos.le)
  · push Not at hbig
    have hu_exp : (2 / (locPreConst * t)) * Real.exp (-2 / (locPreConst * t)) ≤ 1 := by
      have hadd : 2 / (locPreConst * t) ≤ Real.exp (2 / (locPreConst * t)) := by
        linarith [Real.add_one_le_exp (2 / (locPreConst * t))]
      have hmul := mul_le_mul_of_nonneg_right hadd (Real.exp_pos (-2 / (locPreConst * t))).le
      have h1 : Real.exp (2 / (locPreConst * t)) * Real.exp (-2 / (locPreConst * t)) = 1 := by
        rw [← Real.exp_add, show 2 / (locPreConst * t) + -2 / (locPreConst * t) = 0 by ring,
          Real.exp_zero]
      linarith
    have hG_sq : G ^ 2 / t ≤ 2 * locPreConst ^ 3 := by
      have hG2 := pow_le_pow_left₀ (norm_nonneg _) hbig 2
      have hexp2 : (Real.exp (-1 / (locPreConst * t))) ^ 2 =
          Real.exp (-2 / (locPreConst * t)) := by rw [sq, ← Real.exp_add]; congr 1; ring
      calc G ^ 2 / t ≤ (2 * locPreConst * Real.exp (-1 / (locPreConst * t))) ^ 2 / t := by
            gcongr
        _ = 2 * locPreConst ^ 3 *
              ((2 / (locPreConst * t)) * Real.exp (-2 / (locPreConst * t))) := by
            rw [mul_pow, hexp2]; field_simp
        _ ≤ 2 * locPreConst ^ 3 := by
            simpa using mul_le_mul_of_nonneg_left hu_exp (by positivity : 0 ≤ 2 * locPreConst ^ 3)
    have hG_div : G ^ 2 / (heatLocConst * t) ≤ 1 := by
      rw [show G ^ 2 / (heatLocConst * t) = (G ^ 2 / t) / heatLocConst by ring,
        div_le_one hC0_pos]
      exact hG_sq.trans (le_trans (le_max_right _ _) (le_max_left _ _))
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(G ^ 2) / (heatLocConst * t)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_le_neg_iff]; exact hG_div
    have hpre_k : t * heatKernel t (ellipticProj z) ≤ locPreConst :=
      hk.trans (mul_le_of_le_one_right hpre_pos.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht0.le)))
    calc t * heatKernel t (ellipticProj z) ≤ locPreConst := hpre_k
      _ = (locPreConst * Real.exp 1) * Real.exp (-1) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ heatLocConst * Real.exp (-(G ^ 2) / (heatLocConst * t)) :=
          mul_le_mul (le_max_right _ _) hexp_ge (Real.exp_pos _).le hC0_pos.le

/-! ### 3. Heat-Kernel Transition Estimate (`\cref{lem:heat-transition}`) -/

private lemma two_lt_log_ten : (2 : ℝ) < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

private def heatTransConst : ℝ :=
  max 100 (max (8 * heatLocConst) (heatLocConst * Real.exp 1))

private lemma heatTransConst_pos : 0 < heatTransConst := by
  have : (100 : ℝ) ≤ heatTransConst := le_max_left _ _; linarith

/-- Transition estimate `\cref{lem:heat-transition}` (`\eqref{eq:heat-transition}`) taking the
squared relation `σ² = (2 κ / η) log(1 / (η t))`. -/
theorem heatTransition_le_of_sq :
    ∃ C > 0, ∀ κ η t μ σ : ℝ,
      0 < κ → κ < 1 / (200 * heatLocConst) →
      0 < η → η < 1 / 10 →
      0 < t → t ≤ 1 →
      1 / 2 ≤ μ → μ ≤ 1 →
      σ ^ 2 = 2 * κ / η * Real.log (1 / (η * t)) →
      ∀ w : EllipticFiber,
        let h := η * heatKernel t w
        let ζ := (σ / μ : ℂ) * ((t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w)
        κ * t * heatKernel t w -
            (μ ^ 2 * (1 - η) * h / (1 - η + h)) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 ≤
          C * κ * Real.exp (-1 / (C * σ ^ 2 * t)) := by
  refine ⟨heatTransConst, heatTransConst_pos,
      fun κ η t μ σ hκ hκ_ub hη hη_ub h0t ht1 hμ1 _ hσ w ↦ ?_⟩
  dsimp only
  set C := heatTransConst
  set h := η * heatKernel t w
  set G : ℝ := ‖(t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w‖
  set ζ : ℂ := (σ / μ : ℂ) * ((t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w)
  have hC_pos : 0 < C := heatTransConst_pos
  have hC0_pos : 0 < heatLocConst := heatLocConst_pos
  have hk_pos : 0 < heatKernel t w := heatKernel_pos h0t w
  have h1m_pos : 0 < 1 - η := by linarith
  have hden_pos : 0 < 1 - η + h := by positivity
  have hμ_pos : 0 < μ := by linarith
  have hsub_nn : 0 ≤ (μ ^ 2 * (1 - η) * h / (1 - η + h)) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 := by
    positivity
  have hlog_gt : 2 < Real.log (1 / (η * t)) := by
    have hηt : η * t < 1 / 10 := by nlinarith
    exact two_lt_log_ten.trans (Real.log_lt_log (by norm_num)
      ((lt_div_iff₀ (mul_pos hη h0t)).mpr (by nlinarith)))
  have hσ_sq_pos : 0 < σ ^ 2 := by
    have : 0 < Real.log (1 / (η * t)) := by linarith
    rw [hσ]; positivity
  have hk_le : t * heatKernel t w ≤ heatLocConst := mul_heatKernel_le_heatLocConst t ⟨h0t, ht1⟩ w
  by_cases hcase1 : 1 / 100 ≤ σ ^ 2 * t
  · have hlhs : κ * t * heatKernel t w -
        (μ ^ 2 * (1 - η) * h / (1 - η + h)) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 ≤ heatLocConst * κ := by
      have : κ * t * heatKernel t w ≤ heatLocConst * κ := by nlinarith
      linarith
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-1 / (C * σ ^ 2 * t)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
      nlinarith [show (100 : ℝ) ≤ C from le_max_left _ _]
    have hce : heatLocConst * Real.exp 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have hex1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc _ ≤ heatLocConst * κ := hlhs
      _ = (heatLocConst * Real.exp 1) * κ * Real.exp (-1) := by
          calc heatLocConst * κ = heatLocConst * (Real.exp 1 * Real.exp (-1)) * κ := by
                rw [hex1, mul_one]
            _ = (heatLocConst * Real.exp 1) * κ * Real.exp (-1) := by ring
      _ ≤ C * κ * Real.exp (-1 / (C * σ ^ 2 * t)) := by gcongr
  · push Not at hcase1
    by_cases hcase2 : 1 / 4 ≤ ‖ζ - ((1 - η : ℂ)⁻¹)‖
    · have hquad_ge : h / (100 * (1 + h)) ≤
          (μ ^ 2 * (1 - η) * h / (1 - η + h)) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 := by
        have hinv_ge : 1 / (1 + h) ≤ 1 / (1 - η + h) :=
          one_div_le_one_div_of_le hden_pos (by linarith)
        have hnorm_sq : 1 / 16 ≤ ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 := by nlinarith
        have hcoef : (1 / 100 : ℝ) ≤ μ ^ 2 * (1 - η) * (1 / 16) := by
          have : 1 / 4 ≤ μ ^ 2 := by nlinarith
          nlinarith
        calc h / (100 * (1 + h)) = (1 / 100 : ℝ) * (h * (1 / (1 + h))) := by field_simp
          _ ≤ (μ ^ 2 * (1 - η) * (1 / 16)) * (h * (1 / (1 - η + h))) := by gcongr
          _ = (μ ^ 2 * (1 - η) * h / (1 - η + h)) * (1 / 16) := by ring
          _ ≤ _ := by gcongr
      have hkt_eq : κ * t * (2 * Real.log (1 / (η * t))) = η * (σ ^ 2 * t) := by
        rw [hσ]; field_simp
      have hkt_lt : κ * t < η / 400 := by
        have : 4 * (κ * t) < κ * t * (2 * Real.log (1 / (η * t))) := by
          nlinarith [mul_pos hκ h0t]
        nlinarith
      have hkc : heatLocConst * κ < 1 / 200 := by
        rw [← lt_div_iff₀' hC0_pos]; exact hκ_ub.trans_eq (by ring)
      have hkth_lt : κ * t * (1 + h) < η / 100 := by
        have : κ * t * h ≤ η * (heatLocConst * κ) := by
          calc κ * t * h = η * κ * (t * heatKernel t w) := by dsimp [h]; ring
            _ ≤ η * κ * heatLocConst := by gcongr
            _ = η * (heatLocConst * κ) := by ring
        nlinarith
      have hlhs_le : κ * t * heatKernel t w ≤ h / (100 * (1 + h)) := by
        have hmul := mul_le_mul_of_nonneg_right hkth_lt.le
          (div_nonneg hk_pos.le (by positivity : 0 ≤ 1 + h))
        have h1ph : 1 + h ≠ 0 := by positivity
        calc κ * t * heatKernel t w
            = κ * t * (1 + h) * (heatKernel t w / (1 + h)) := by field_simp
          _ ≤ (η / 100) * (heatKernel t w / (1 + h)) := hmul
          _ = h / (100 * (1 + h)) := by dsimp [h]; field_simp
      have hrhs_nn : 0 ≤ C * κ * Real.exp (-1 / (C * σ ^ 2 * t)) := by positivity
      linarith
    · push Not at hcase2
      have hinv_norm : 1 < ‖((1 - η : ℂ)⁻¹)‖ := by
        rw [show ((1 - η : ℂ)⁻¹) = (((1 - η)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1m_pos.le)]
        exact (one_lt_inv₀ h1m_pos).mpr (by linarith)
      have hζ_norm : 3 / 4 ≤ ‖ζ‖ := by
        have htri := norm_sub_norm_le ((1 - η : ℂ)⁻¹) ζ
        rw [norm_sub_rev] at htri; linarith
      have hζ_eq : ‖ζ‖ = (|σ| / μ) * G := by
        dsimp [ζ, G]
        rw [norm_mul, show (σ / μ : ℂ) = (((σ / μ : ℝ)) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hμ_pos]
      have hσ_abs : 0 < |σ| := abs_pos.mpr (fun h0 ↦ by simp [h0] at hσ_sq_pos)
      have hG_ge : 3 / (8 * |σ|) ≤ G := by
        rw [hζ_eq] at hζ_norm
        have hmul : |σ| / μ * G * μ = |σ| * G := by field_simp
        have h2 : (3 / 4 : ℝ) * μ / |σ| ≤ G := by
          rw [div_le_iff₀ hσ_abs]; linarith [mul_le_mul_of_nonneg_right hζ_norm hμ_pos.le]
        have h3 : 3 / (8 * |σ|) ≤ (3 / 4 : ℝ) * μ / |σ| := by
          rw [show (3 / (8 * |σ|) : ℝ) = ((3 / 4 : ℝ) * (1 / 2)) / |σ| by ring]
          exact div_le_div_of_nonneg_right (by linarith) hσ_abs.le
        exact h3.trans h2
      have hG_sq : 9 / (64 * σ ^ 2) ≤ G ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hG_ge 2
        rw [div_pow, mul_pow, sq_abs] at hsq
        linarith [show (3 : ℝ) ^ 2 / (8 ^ 2 * σ ^ 2) = 9 / (64 * σ ^ 2) by ring]
      have hloc := heatKernel_localization t ⟨h0t, ht1⟩ w
      change t * heatKernel t w ≤ heatLocConst * Real.exp (-(G ^ 2) / (heatLocConst * t)) at hloc
      have h8C : 8 * heatLocConst ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
      have hexp_arg : -(G ^ 2) / (heatLocConst * t) ≤ -1 / (C * σ ^ 2 * t) := by
        have h64 : (64 * heatLocConst / 9) * σ ^ 2 * t ≤ C * σ ^ 2 * t := by
          rw [mul_assoc _ (σ ^ 2), mul_assoc C (σ ^ 2)]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc -(G ^ 2) / (heatLocConst * t)
            ≤ -(9 / (64 * σ ^ 2)) / (heatLocConst * t) := by gcongr
          _ = -1 / ((64 * heatLocConst / 9) * σ ^ 2 * t) := by
              have : σ ^ 2 ≠ 0 := hσ_sq_pos.ne'
              have : heatLocConst ≠ 0 := hC0_pos.ne'
              have : t ≠ 0 := h0t.ne'
              field_simp
          _ ≤ -1 / (C * σ ^ 2 * t) := by
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact one_div_le_one_div_of_le (by positivity) h64
      have htk_le : t * heatKernel t w ≤ heatLocConst * Real.exp (-1 / (C * σ ^ 2 * t)) :=
        hloc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hC0_pos.le)
      calc _ ≤ κ * (t * heatKernel t w) := by linarith
        _ ≤ heatLocConst * κ * Real.exp (-1 / (C * σ ^ 2 * t)) := by
            linarith [mul_le_mul_of_nonneg_left htk_le hκ.le]
        _ ≤ C * κ * Real.exp (-1 / (C * σ ^ 2 * t)) := by gcongr; linarith

/-- Transition estimate `\cref{lem:heat-transition}` (`\eqref{eq:heat-transition}`) with
`σ = √((2 κ / η) log(1 / (η t)))`. -/
theorem heatTransition_le :
    ∃ C > 0, ∀ κ η t μ σ : ℝ,
      0 < κ → κ < 1 / (200 * heatLocConst) →
      0 < η → η < 1 / 10 →
      0 < t → t ≤ 1 →
      1 / 2 ≤ μ → μ ≤ 1 →
      σ = Real.sqrt (2 * κ / η * Real.log (1 / (η * t))) →
      ∀ w : EllipticFiber,
        let h := η * heatKernel t w
        let ζ := (σ / μ : ℂ) * ((t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w)
        κ * t * heatKernel t w -
            (μ ^ 2 * (1 - η) * h / (1 - η + h)) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 ≤
          C * κ * Real.exp (-1 / (C * σ ^ 2 * t)) := by
  obtain ⟨C, hC, hmain⟩ := heatTransition_le_of_sq
  refine ⟨C, hC, fun κ η t μ σ hκ hκ_ub hη hη_ub h0t ht1 hμ1 hμ2 hσ w ↦ ?_⟩
  have hηt : η * t < 1 / 10 := by nlinarith
  have h10 : 10 < 1 / (η * t) := (lt_div_iff₀ (mul_pos hη h0t)).mpr (by nlinarith)
  have hlog : 0 < Real.log (1 / (η * t)) := by
    linarith [two_lt_log_ten.trans (Real.log_lt_log (by norm_num) h10)]
  have hsq : σ ^ 2 = 2 * κ / η * Real.log (1 / (η * t)) := by
    rw [hσ, Real.sq_sqrt (by positivity)]
  exact hmain κ η t μ σ hκ hκ_ub hη hη_ub h0t ht1 hμ1 hμ2 hsq w

end Papers.arxiv_2608_21053

end
