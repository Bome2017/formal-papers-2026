/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.EigenvalueSignShift
public import Papers.arxiv_2601_13291.SignRegionSmallTBase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Small-Period Positive Constant-Sign Region for $H_{m,M}$

Formalizes the positive constant-sign region for `0 < T ≤ 1` in Section 5 (`L796–853`) of
Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under standard Lean axioms:

* Exact characterization `greensHmm_pos_iff_of_nonneg_lt` for `0 ≤ m < (π / (2 T))²`.
* Upper boundary expression `posRegionF` (`L824–830`) and critical root
  `posAlpha2 ∈ (-2.10, -2.08)` (`L833–853`).
* Necessary bounds `greensHmm_pos_bounds_of_neg_m` for `-(π / T)² < m < 0`.
* Approximate-bound counterexamples `posRegion_L804_approx_counterexample` and
  `posRegion_L805_approx_counterexample`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Positive `T ∈ (0, 1]` constant-sign region (`L796–853`) -/

private lemma cosh_two_mul_eq (x : ℝ) : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
  rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq x]

/-- Exact positive-sign characterization for `0 < T ≤ 1` and `0 ≤ m < (π / (2 T))²`
(`L800–803`): `0 < H_{m, M}(t, s)` on `[-T, T]²` if and only if
`-m < M < firstDirichletEigenFullSmall T m` (i.e. `2 / T²` at `m = 0` and
`m / (-1 + 1 / cos(√m T))` for `m > 0`). -/
theorem greensHmm_pos_iff_of_nonneg_lt {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm0 : 0 ≤ m) (hm : m < (Real.pi / (2 * T)) ^ 2) (hmM : m + M ≠ 0) :
    (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) ↔
      -m < M ∧ M < firstDirichletEigenFullSmall T m := by
  have hlam_pos := firstDirichletEigenFullSmall_pos hT0 hm0 hm
  constructor
  · intro hpos
    rcases hm0.eq_or_lt with rfl | hm_pos
    · have hM0 : M ≠ 0 := by simpa using hmM
      have h0 : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩
      have h00 := hpos 0 h0 0 h0
      rw [greensHmm_of_zero_small rfl hM0 hT0 hT1, greensHmmZeroSmall_def] at h00
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_div] at h00
      have hM_pos : 0 < M := by nlinarith [one_div_pos.mp h00]
      exact ⟨by linarith, (greensHmm_pos_iff_lt_firstDirichletEigenFullSmall hT0 hT1 le_rfl hm
        hM_pos.le (by linarith)).mp hpos⟩
    · have hnr := isNonResonantSimp_of_pos_lt_pi_div_two_sq hT0 hm_pos hm
      have hmM_pos := add_pos_of_greensHmm_pos hT0 hT1 hnr hmM hpos
      refine ⟨by linarith, ?_⟩
      rcases le_or_gt 0 M with hM_nn | hM_neg
      · exact (greensHmm_pos_iff_lt_firstDirichletEigenFullSmall hT0 hT1 hm0 hm hM_nn
          hmM_pos).mp hpos
      · exact hM_neg.trans hlam_pos
  · rintro ⟨hM_lo, hM_hi⟩; have hmM_pos : 0 < m + M := by linarith
    rcases le_or_gt 0 M with hM_nn | hM_neg
    · exact (greensHmm_pos_iff_lt_firstDirichletEigenFullSmall hT0 hT1 hm0 hm hM_nn
        hmM_pos).mpr hM_hi
    · have hm_pos : 0 < m := by linarith
      have hnr := isNonResonantSimp_of_pos_lt_pi_div_two_sq hT0 hm_pos hm
      intro t ht s hs; rw [greensHmm_eq_of_le_one hT0 hT1 hnr hmM ht s]
      have hGt := greensGm_pos_of_pos_lt_pi_div_two_sq hT0 hm_pos hm t ht s hs
      have hG0 := greensGm_pos_of_pos_lt_pi_div_two_sq hT0 hm_pos hm 0
        (mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩) s hs
      linarith [mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hM_neg hmM_pos) hG0]

/-- Upper boundary expression `F(m, T)` for the positive-sign region at `m < 0` (`L824–830`),
obtained by evaluating `H_{m, M}(3 T / 4, 3 T / 4) = 0`. -/
def posRegionF (m T : ℝ) : ℝ :=
  let u := Real.sqrt (-m) * T / 4
  let v := Real.sqrt (-m) * T / 2
  (-m) - m * (1 / Real.sinh u) * (1 / Real.cosh v) /
    (1 / Real.tanh u - (1 / Real.sinh u) * (1 / Real.cosh v) +
      Real.tan u + Real.tan v + Real.tanh v)

/-- Definitional unfolding of `posRegionF`. -/
lemma posRegionF_def (m T : ℝ) : posRegionF m T =
    -m - m * (1 / Real.sinh (Real.sqrt (-m) * T / 4)) * (1 / Real.cosh (Real.sqrt (-m) * T / 2)) /
      (1 / Real.tanh (Real.sqrt (-m) * T / 4) -
        (1 / Real.sinh (Real.sqrt (-m) * T / 4)) * (1 / Real.cosh (Real.sqrt (-m) * T / 2)) +
        Real.tan (Real.sqrt (-m) * T / 4) + Real.tan (Real.sqrt (-m) * T / 2) +
        Real.tanh (Real.sqrt (-m) * T / 2)) := by rw [posRegionF]

private lemma posRegionF_den_pos {u : ℝ} (hu0 : 0 < u) (hu : u < Real.pi / 4) :
    0 < 1 / Real.tanh u - (1 / Real.sinh u) * (1 / Real.cosh (2 * u)) +
      Real.tan u + Real.tan (2 * u) + Real.tanh (2 * u) := by
  have hsh_u := Real.sinh_pos_iff.mpr hu0
  have hch_u : 1 < Real.cosh u := by nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]
  have hch_2u : 1 < Real.cosh (2 * u) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (2 * u), Real.sinh_pos_iff.mpr (by linarith : 0 < 2 * u),
      Real.cosh_pos (2 * u)]
  have h1 : 0 < 1 / Real.tanh u - (1 / Real.sinh u) * (1 / Real.cosh (2 * u)) := by
    rw [Real.tanh_eq_sinh_div_cosh, one_div_div,
      (show Real.cosh u / Real.sinh u - 1 / Real.sinh u * (1 / Real.cosh (2 * u)) =
        (Real.cosh u * Real.cosh (2 * u) - 1) / (Real.sinh u * Real.cosh (2 * u)) by
          field_simp [hsh_u.ne', (by linarith : 0 < Real.cosh (2 * u)).ne'])]
    exact div_pos (by nlinarith) (mul_pos hsh_u (by linarith))
  have htan_u : 0 < Real.tan u := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have htan_2u : 0 < Real.tan (2 * u) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
  have hth_2u : 0 < Real.tanh (2 * u) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  linarith

private def posAlpha2Fun (a : ℝ) : ℝ :=
  posRegionF a 1 - a * Real.cosh (Real.sqrt (-a)) / (1 - Real.cosh (Real.sqrt (-a)))

private lemma posAlpha2Fun_continuousOn :
    ContinuousOn posAlpha2Fun (Icc (-21 / 10 : ℝ) (-52 / 25)) := by
  intro a ha
  have hsq : 0 < Real.sqrt (-a) := Real.sqrt_pos.mpr (by linarith [ha.2])
  have hu0 : 0 < Real.sqrt (-a) / 4 := by positivity
  have hu1 : Real.sqrt (-a) / 4 < Real.pi / 4 := by
    have : Real.sqrt (-a) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [ha.1])
    linarith [Real.pi_gt_d2]
  have hch_ne : 1 - Real.cosh (Real.sqrt (-a)) ≠ 0 := by
    have hsh := Real.sinh_pos_iff.mpr hsq
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-a)), Real.cosh_pos (Real.sqrt (-a))]
  have hshu_ne := (Real.sinh_pos_iff.mpr hu0).ne'
  have hthu_ne : Real.tanh (Real.sqrt (-a) / 4) ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero hshu_ne (Real.cosh_pos _).ne'
  have hcu_ne := (Real.cos_pos_of_mem_Ioo (x := Real.sqrt (-a) / 4)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hcv_ne := (Real.cos_pos_of_mem_Ioo (x := Real.sqrt (-a) / 2)
    ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hden_ne :
      1 / Real.tanh (Real.sqrt (-a) / 4) -
        (1 / Real.sinh (Real.sqrt (-a) / 4)) * (1 / Real.cosh (Real.sqrt (-a) / 2)) +
        Real.tan (Real.sqrt (-a) / 4) + Real.tan (Real.sqrt (-a) / 2) +
        Real.tanh (Real.sqrt (-a) / 2) ≠ 0 := by
    have h := posRegionF_den_pos hu0 hu1
    rw [show 2 * (Real.sqrt (-a) / 4) = Real.sqrt (-a) / 2 by ring] at h; exact h.ne'
  have huc : ContinuousAt (fun x : ℝ ↦ Real.sqrt (-x) * 1 / 4) a := by fun_prop
  have hvc : ContinuousAt (fun x : ℝ ↦ Real.sqrt (-x) * 1 / 2) a := by fun_prop
  have hth_cont : Continuous Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  have htuc := hth_cont.continuousAt.comp huc
  have htvc := hth_cont.continuousAt.comp hvc
  have htnuc : ContinuousAt (fun x : ℝ ↦ Real.tan (Real.sqrt (-x) * 1 / 4)) a :=
    ContinuousAt.comp (g := Real.tan) (Real.continuousAt_tan.mpr (by simpa using hcu_ne)) huc
  have htnvc : ContinuousAt (fun x : ℝ ↦ Real.tan (Real.sqrt (-x) * 1 / 2)) a :=
    ContinuousAt.comp (g := Real.tan) (Real.continuousAt_tan.mpr (by simpa using hcv_ne)) hvc
  have hsuc := Real.continuous_sinh.continuousAt.comp huc
  have hcvc := Real.continuous_cosh.continuousAt.comp hvc
  have hF : ContinuousAt (fun x : ℝ ↦ posRegionF x 1) a := by
    rw [show (fun x : ℝ ↦ posRegionF x 1) = fun x ↦
        -x - x * (1 / Real.sinh (Real.sqrt (-x) * 1 / 4)) *
          (1 / Real.cosh (Real.sqrt (-x) * 1 / 2)) /
          (1 / Real.tanh (Real.sqrt (-x) * 1 / 4) -
            (1 / Real.sinh (Real.sqrt (-x) * 1 / 4)) * (1 / Real.cosh (Real.sqrt (-x) * 1 / 2)) +
            Real.tan (Real.sqrt (-x) * 1 / 4) + Real.tan (Real.sqrt (-x) * 1 / 2) +
            Real.tanh (Real.sqrt (-x) * 1 / 2)) from funext fun x ↦ posRegionF_def x 1]
    exact continuousAt_id.neg.sub (((continuousAt_id.mul
      (continuousAt_const.div hsuc (by simpa using hshu_ne))).mul
      (continuousAt_const.div hcvc (Real.cosh_pos _).ne')).div
      (((((continuousAt_const.div htuc (by simpa using hthu_ne)).sub
        ((continuousAt_const.div hsuc (by simpa using hshu_ne)).mul
          (continuousAt_const.div hcvc (Real.cosh_pos _).ne'))).add htnuc).add htnvc).add htvc)
      (by simpa using hden_ne))
  have hR : ContinuousAt
      (fun x : ℝ ↦ x * Real.cosh (Real.sqrt (-x)) / (1 - Real.cosh (Real.sqrt (-x)))) a :=
    (continuousAt_id.mul (by fun_prop)).div (by fun_prop) hch_ne
  exact (hF.sub hR).continuousWithinAt

private lemma posAlpha2Fun_eq_factor {a : ℝ} (ha : a < 0) (ha_lo : -Real.pi ^ 2 < a) :
    posAlpha2Fun a =
      (-a) * ((1 / Real.sinh (Real.sqrt (-a) / 4)) * (1 / Real.cosh (Real.sqrt (-a) / 2)) *
        (2 * Real.sinh (Real.sqrt (-a) / 2) ^ 2) -
        (1 / Real.tanh (Real.sqrt (-a) / 4) -
          (1 / Real.sinh (Real.sqrt (-a) / 4)) * (1 / Real.cosh (Real.sqrt (-a) / 2)) +
          Real.tan (Real.sqrt (-a) / 4) + Real.tan (Real.sqrt (-a) / 2) +
          Real.tanh (Real.sqrt (-a) / 2))) /
        ((1 / Real.tanh (Real.sqrt (-a) / 4) -
          (1 / Real.sinh (Real.sqrt (-a) / 4)) * (1 / Real.cosh (Real.sqrt (-a) / 2)) +
          Real.tan (Real.sqrt (-a) / 4) + Real.tan (Real.sqrt (-a) / 2) +
          Real.tanh (Real.sqrt (-a) / 2)) * (2 * Real.sinh (Real.sqrt (-a) / 2) ^ 2)) := by
  set u := Real.sqrt (-a) / 4; set v := Real.sqrt (-a) / 2
  set N := (1 / Real.sinh u) * (1 / Real.cosh v)
  set D := 1 / Real.tanh u - N + Real.tan u + Real.tan v + Real.tanh v
  have hsq : 0 < Real.sqrt (-a) := Real.sqrt_pos.mpr (by linarith)
  have hu1 : u < Real.pi / 4 := by
    have := (Real.sqrt_lt' Real.pi_pos).mpr (by linarith : -a < Real.pi ^ 2)
    dsimp only [u]; linarith
  have hD : 0 < D := by
    have h := posRegionF_den_pos (by positivity : 0 < u) hu1
    rwa [show 2 * u = v by dsimp only [u, v]; ring] at h
  have hsh_v : Real.sinh v ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hsq)).ne'
  have hch_eq : Real.cosh (Real.sqrt (-a)) - 1 = 2 * Real.sinh v ^ 2 := by
    rw [show Real.sqrt (-a) = 2 * v by dsimp only [v]; ring, Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq v]
  dsimp only [posAlpha2Fun]; rw [posRegionF_def, mul_one]
  change -a - a * (1 / Real.sinh u) * (1 / Real.cosh v) / D -
      a * Real.cosh (Real.sqrt (-a)) / (1 - Real.cosh (Real.sqrt (-a))) = _
  rw [show 1 - Real.cosh (Real.sqrt (-a)) = -(2 * Real.sinh v ^ 2) by linarith,
    show Real.cosh (Real.sqrt (-a)) = 1 + 2 * Real.sinh v ^ 2 by linarith,
    show a * (1 / Real.sinh u) * (1 / Real.cosh v) = a * N by dsimp only [N]; ring]
  field_simp [hD.ne', hsh_v]; ring

private lemma posAlpha2Fun_neg_at_left : posAlpha2Fun (-21 / 10) < 0 := by
  rw [posAlpha2Fun_eq_factor (by norm_num) (by nlinarith [Real.pi_gt_d2])]
  set u := Real.sqrt (-(-21 / 10 : ℝ)) / 4; set v := Real.sqrt (-(-21 / 10 : ℝ)) / 2
  have ⟨hu_lo, hu_hi⟩ :=
    sqrt_div_bounds (q := -(-21 / 10 : ℝ)) (k := 4) (a := 9057 / 25000) (b := 36229 / 100000)
  change (9057 / 25000 : ℝ) ≤ u at hu_lo; change u ≤ 36229 / 100000 at hu_hi
  have hv_eq : v = 2 * u := by dsimp only [u, v]; ring
  have hshu_lo : 1481 / 4000 ≤ Real.sinh u := sinh_ge (9057 / 25000) hu_lo
  have hchv_lo : 127417 / 100000 ≤ Real.cosh v := cosh_ge (9057 / 12500) (by linarith)
  have hshv_hi : Real.sinh v ≤ 78967 / 100000 := sinh_le (36229 / 50000) (by linarith)
  have hcothu_lo : 287993 / 100000 ≤ 1 / Real.tanh u := coth_ge (36229 / 100000) hu_hi
  have htanu_lo : 379 / 1000 ≤ Real.tan u := tan_ge (9057 / 25000) hu_lo
  have htanv_lo : 22129 / 25000 ≤ Real.tan v := tan_ge (9057 / 12500) (by linarith)
  have hthv_lo : 15493 / 25000 ≤ Real.tanh v := tanh_ge (9057 / 12500) (by linarith)
  have hN_hi := mul_le_mul (one_div_le_one_div_of_le (by norm_num) hshu_lo)
    (one_div_le_one_div_of_le (by norm_num) hchv_lo) (by positivity) (by positivity)
  have hD_pos : 0 < 1 / Real.tanh u - 1 / Real.sinh u * (1 / Real.cosh v) +
      Real.tan u + Real.tan v + Real.tanh v := by
    rw [hv_eq]; exact posRegionF_den_pos (by linarith) (by linarith [Real.pi_gt_d2])
  have hprod_hi := mul_le_mul hN_hi
    (by nlinarith [Real.sinh_pos_iff.mpr (show 0 < v by linarith)] :
      2 * Real.sinh v ^ 2 ≤ 2 * (78967 / 100000 : ℝ) ^ 2) (by positivity) (by positivity)
  have hc : (1 / (1481 / 4000) : ℝ) * (1 / (127417 / 100000)) * (2 * (78967 / 100000) ^ 2) -
      (287993 / 100000 - (1 / (1481 / 4000)) * (1 / (127417 / 100000)) +
        379 / 1000 + 22129 / 25000 + 15493 / 25000) < 0 := by norm_num
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith))
    (mul_pos hD_pos (by positivity))

private lemma posAlpha2Fun_pos_at_right : 0 < posAlpha2Fun (-52 / 25) := by
  rw [posAlpha2Fun_eq_factor (by norm_num) (by nlinarith [Real.pi_gt_d2])]
  set u := Real.sqrt (-(-52 / 25 : ℝ)) / 4; set v := Real.sqrt (-(-52 / 25 : ℝ)) / 2
  have ⟨hu_lo, hu_hi⟩ :=
    sqrt_div_bounds (q := -(-52 / 25 : ℝ)) (k := 4) (a := 7211 / 20000) (b := 4507 / 12500)
  change (7211 / 20000 : ℝ) ≤ u at hu_lo; change u ≤ 4507 / 12500 at hu_hi
  have hv_eq : v = 2 * u := by dsimp only [u, v]; ring
  have hshu_hi : Real.sinh u ≤ 36843 / 100000 := sinh_le (4507 / 12500) hu_hi
  have hchv_hi : Real.cosh v ≤ 31787 / 25000 := cosh_le (4507 / 6250) (by linarith)
  have hshv_lo : 78523 / 100000 ≤ Real.sinh v := sinh_ge (7211 / 10000) (by linarith)
  have hcothu_hi : 1 / Real.tanh u ≤ 28927 / 10000 := coth_le (7211 / 20000) hu_lo
  have htanu_hi : Real.tan u ≤ 7541 / 20000 := tan_le (4507 / 12500) hu_hi
  have htanv_hi : Real.tan v ≤ 43953 / 50000 := tan_le (4507 / 6250) (by linarith)
  have hthv_hi : Real.tanh v ≤ 61761 / 100000 := tanh_le (4507 / 6250) (by linarith)
  have hN_lo := mul_le_mul (one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr (by linarith)) hshu_hi)
    (one_div_le_one_div_of_le (Real.cosh_pos v) hchv_hi) (by positivity) (by positivity)
  have hD_pos : 0 < 1 / Real.tanh u - 1 / Real.sinh u * (1 / Real.cosh v) +
      Real.tan u + Real.tan v + Real.tanh v := by
    rw [hv_eq]; exact posRegionF_den_pos (by linarith) (by linarith [Real.pi_gt_d2])
  have hprod_lo := mul_le_mul hN_lo
    (by nlinarith : 2 * (78523 / 100000 : ℝ) ^ 2 ≤ 2 * Real.sinh v ^ 2)
    (by positivity) (by positivity)
  have hc : (0 : ℝ) < (1 / (36843 / 100000)) * (1 / (31787 / 25000)) * (2 * (78523 / 100000) ^ 2) -
      (28927 / 10000 - (1 / (36843 / 100000)) * (1 / (31787 / 25000)) +
        7541 / 20000 + 43953 / 50000 + 61761 / 100000) := by norm_num
  exact div_pos (mul_pos (by norm_num) (by linarith)) (mul_pos hD_pos (by positivity))

private lemma exists_posAlpha2 :
    ∃ a ∈ Ioo (-21 / 10 : ℝ) (-52 / 25), posAlpha2Fun a = 0 := by
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc (by norm_num : (-21 / 10 : ℝ) ≤ -52 / 25)
    posAlpha2Fun_continuousOn ⟨posAlpha2Fun_neg_at_left.le, posAlpha2Fun_pos_at_right.le⟩
  exact ⟨a, ⟨lt_of_le_of_ne ha.1 fun h ↦ posAlpha2Fun_neg_at_left.ne (h ▸ heq),
    lt_of_le_of_ne ha.2 fun h ↦ posAlpha2Fun_pos_at_right.ne' (h ▸ heq)⟩, heq⟩

/-- Critical transition parameter `α₂ ∈ (-2.10, -2.08)` (`α₂ ≈ -2.091`) for the positive-sign
region boundary (`L833–853`). -/
def posAlpha2 : ℝ := Classical.choose exists_posAlpha2

/-- Rigorous decimal bounds `-2.10 < posAlpha2 < -2.08` (`L853`). -/
theorem posAlpha2_bounds : (-2.10 : ℝ) < posAlpha2 ∧ posAlpha2 < -2.08 := by
  have h := (Classical.choose_spec exists_posAlpha2).1
  change (-21 / 10 : ℝ) < posAlpha2 ∧ posAlpha2 < -52 / 25 at h; norm_num at h ⊢; exact h

/-- Transcendental root equation satisfied by `posAlpha2` (`L834–837`, at `T = 1`). -/
theorem posAlpha2_eq :
    posRegionF posAlpha2 1 =
      posAlpha2 * Real.cosh (Real.sqrt (-posAlpha2)) /
        (1 - Real.cosh (Real.sqrt (-posAlpha2))) :=
  sub_eq_zero.mp (Classical.choose_spec exists_posAlpha2).2

/-- Scale-invariance of the `posAlpha2` intersection equation for every `T > 0` (`L834–837`). -/
theorem posAlpha2_scaled_eq {T : ℝ} (hT : 0 < T) :
    posRegionF (posAlpha2 / T ^ 2) T =
      (posAlpha2 / T ^ 2) * Real.cosh (Real.sqrt (-posAlpha2)) /
        (1 - Real.cosh (Real.sqrt (-posAlpha2))) := by
  have hsq : Real.sqrt (-(posAlpha2 / T ^ 2)) * T = Real.sqrt (-posAlpha2) := by
    rw [show -(posAlpha2 / T ^ 2) = (-posAlpha2) / T ^ 2 by ring,
      Real.sqrt_div (by linarith [posAlpha2_bounds.2]), Real.sqrt_sq hT.le,
      div_mul_cancel₀ _ hT.ne']
  have hscale : posRegionF (posAlpha2 / T ^ 2) T = posRegionF posAlpha2 1 / T ^ 2 := by
    rw [posRegionF_def, posRegionF_def, hsq, mul_one]; ring
  rw [hscale, posAlpha2_eq]; ring

/-- Necessary bounds for `0 < H_{m, M}` on `[-T, T]²` when `0 < T ≤ 1` and
`-(π / T)² < m < 0` (`L804–805`): `-m < M`, evaluating at `(T, T)` gives
`M < m * cosh(√(-m) T) / (1 - cosh(√(-m) T))`, and evaluating at `(3 T / 4, 3 T / 4)` gives
`M < posRegionF m T`. -/
theorem greensHmm_pos_bounds_of_neg_m {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm_lo : -(Real.pi / T) ^ 2 < m) (hm_hi : m < 0) (hmM : m + M ≠ 0)
    (hpos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) :
    -m < M ∧
      M < m * Real.cosh (Real.sqrt (-m) * T) / (1 - Real.cosh (Real.sqrt (-m) * T)) ∧
      M < posRegionF m T := by
  have hnr := isNonResonantSimp_of_neg_gt_neg_pi_sq m hT0 hm_lo hm_hi
  have hmM_pos := add_pos_of_greensHmm_pos hT0 hT1 hnr hmM hpos
  set α := Real.sqrt (-m); have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hx0 : 0 < α * T := mul_pos hα hT0; have hx_lt := sqrt_neg_mul_lt_pi hT0 hm_lo
  have hsh_x := Real.sinh_pos_iff.mpr hx0
  have hch_gt : 1 < Real.cosh (α * T) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (α * T), Real.cosh_pos (α * T)]
  obtain ⟨_, hG0T, _, hGTT⟩ := greensGm_neg_corners hT0 hm_hi hnr
  have hT_mem : T ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩
  have h34_mem : 3 * T / 4 ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨by linarith, ?_, ?_⟩
  · have hTT_pos := hpos T hT_mem T hT_mem
    rw [greensHmm_eq_of_le_one hT0 hT1 hnr hmM hT_mem T, hGTT, hG0T,
      show -Real.cosh (α * T) / (2 * α * Real.sinh (α * T)) -
        M / (m + M) * (-1 / (2 * α * Real.sinh (α * T))) =
        (M * (1 - Real.cosh (α * T)) - m * Real.cosh (α * T)) /
          ((m + M) * (2 * α * Real.sinh (α * T))) by field_simp [hmM, hα.ne', hsh_x.ne']; ring]
      at hTT_pos
    have hnum_pos := (div_pos_iff_of_pos_right (by positivity)).mp hTT_pos
    exact (lt_div_iff_of_neg (by linarith : 1 - Real.cosh (α * T) < 0)).mpr (by linarith)
  · have h34_pos := hpos (3 * T / 4) h34_mem (3 * T / 4) h34_mem
    rw [greensHmm_eq_of_le_one hT0 hT1 hnr hmM h34_mem (3 * T / 4)] at h34_pos
    set u := α * T / 4; set v := α * T / 2
    have hu0 : 0 < u := by positivity
    have hu_lt : u < Real.pi / 4 := by dsimp only [u]; linarith
    have hv_eq : v = 2 * u := by dsimp only [u, v]; ring
    have hsin_u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
    have hcos_u := Real.cos_pos_of_mem_Ioo (x := u)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_2u := Real.cos_pos_of_mem_Ioo (x := 2 * u) ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsh_u := Real.sinh_pos_iff.mpr hu0
    have hch_u := Real.cosh_pos u; have hch_2u := Real.cosh_pos (2 * u)
    have hsin4 : Real.sin (4 * u) = 4 * Real.sin u * Real.cos u * Real.cos (2 * u) := by
      rw [show 4 * u = 2 * (2 * u) by ring, Real.sin_two_mul, Real.sin_two_mul]; ring
    have hsinh4 : Real.sinh (4 * u) = 4 * Real.sinh u * Real.cosh u * Real.cosh (2 * u) := by
      rw [show 4 * u = 2 * (2 * u) by ring, Real.sinh_two_mul, Real.sinh_two_mul]; ring
    have htrig_id : Real.sin (3 * u) * Real.sin u / Real.sin (4 * u) =
        (Real.tan u + Real.tan (2 * u)) / 4 := by
      rw [show 3 * u = u + 2 * u by ring, Real.sin_add, hsin4, Real.tan_eq_sin_div_cos,
        Real.tan_eq_sin_div_cos]; field_simp [hsin_u.ne', hcos_u.ne', hcos_2u.ne']
    have hhyp_id : Real.cosh (3 * u) * Real.cosh u / Real.sinh (4 * u) =
        (1 / Real.tanh u + Real.tanh (2 * u)) / 4 := by
      rw [show 3 * u = u + 2 * u by ring, Real.cosh_add, hsinh4, Real.tanh_eq_sinh_div_cosh,
        Real.tanh_eq_sinh_div_cosh, one_div_div]; field_simp [hsh_u.ne', hch_u.ne', hch_2u.ne']
    have hG1 : greensGm T m (3 * T / 4) (3 * T / 4) =
        -(1 / Real.tanh u + Real.tanh v + Real.tan u + Real.tan v) / (8 * α) := by
      rw [greensGm_neg_of_tri hm_hi (by
        rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, le_rfl⟩ h]),
        greensGmTriNeg_def]
      change (Real.sin (α * (3 * T / 4)) * Real.sin (α * (3 * T / 4 - T)) / Real.sin (α * T) -
        Real.cosh (α * (3 * T / 4)) * Real.cosh (α * (3 * T / 4 - T)) / Real.sinh (α * T)) /
        (2 * α) = _
      rw [show α * (3 * T / 4) = 3 * u by dsimp only [u]; ring,
        show α * (3 * T / 4 - T) = -u by dsimp only [u]; ring,
        show α * T = 4 * u by dsimp only [u]; ring,
        Real.sin_neg, Real.cosh_neg, mul_neg, neg_div, hv_eq, htrig_id, hhyp_id]; ring
    have hG2 : greensGm T m 0 (3 * T / 4) =
        -((1 / Real.sinh u) * (1 / Real.cosh v)) / (8 * α) := by
      rw [greensGm_neg_of_tri hm_hi (by
        rw [foldTriangle_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr (by linarith)),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h]), greensGmTriNeg_def]
      change (Real.sin (α * 0) * Real.sin (α * (3 * T / 4 - T)) / Real.sin (α * T) -
        Real.cosh (α * 0) * Real.cosh (α * (3 * T / 4 - T)) / Real.sinh (α * T)) / (2 * α) = _
      rw [mul_zero, Real.sin_zero, zero_mul, zero_div, zero_sub, Real.cosh_zero, one_mul,
        show α * (3 * T / 4 - T) = -u by dsimp only [u]; ring,
        show α * T = 4 * u by dsimp only [u]; ring, Real.cosh_neg, hsinh4, hv_eq]
      field_simp [hα.ne', hsh_u.ne', hch_u.ne', hch_2u.ne']; ring
    set N := (1 / Real.sinh u) * (1 / Real.cosh v)
    set D := 1 / Real.tanh u - N + Real.tan u + Real.tan v + Real.tanh v
    have hD_pos : 0 < D := by dsimp only [D, N]; rw [hv_eq]; exact posRegionF_den_pos hu0 hu_lt
    rw [hG1, hG2, show -(1 / Real.tanh u + Real.tanh v + Real.tan u + Real.tan v) / (8 * α) -
        M / (m + M) * (-N / (8 * α)) = (-(m + M) * D - m * N) / (8 * α * (m + M)) by
          dsimp only [D]; field_simp [hmM, hα.ne']; ring] at h34_pos
    have hnum_pos := (div_pos_iff_of_pos_right (by positivity)).mp h34_pos
    rw [posRegionF_def]
    change M < -m - m * (1 / Real.sinh u) * (1 / Real.cosh v) / D
    have hM_add : m + M < -m * N / D := (lt_div_iff₀ hD_pos).mpr (by linarith)
    rw [show m * (1 / Real.sinh u) * (1 / Real.cosh v) = m * N by dsimp only [N]; ring]
    linarith [show -m * N / D = -(m * N / D) by ring]

/-- Counterexample to global sufficiency of the approximate `L804` positive-sign bound: at
`T = 1`, `m = -3 / 2 ∈ (α₂, 0)`, and `M = 653 / 200`, `M` lies strictly inside
`(-m, m * cosh(√(-m)) / (1 - cosh(√(-m))))` yet `H_{-3/2, 653/200}(9 / 10, 9 / 10) < 0`. -/
theorem posRegion_L804_approx_counterexample :
    posAlpha2 < (-3 / 2 : ℝ) ∧ (-3 / 2 : ℝ) < 0 ∧
      -(-3 / 2 : ℝ) < (653 / 200 : ℝ) ∧
      (653 / 200 : ℝ) < (-3 / 2 : ℝ) * Real.cosh (Real.sqrt (-(-3 / 2)) * 1) /
        (1 - Real.cosh (Real.sqrt (-(-3 / 2)) * 1)) ∧
      greensHmm 1 (-3 / 2) (653 / 200) (9 / 10) (9 / 10) < 0 := by
  have ha2 := posAlpha2_bounds
  set m : ℝ := -3 / 2; set M : ℝ := 653 / 200; set α : ℝ := Real.sqrt (-m)
  have hα_lo : (122474 / 100000 : ℝ) ≤ α :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num [m])
  have hα_hi : α ≤ 122475 / 100000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [m]⟩
  have hsn12_hi : Real.sin (α / 2) ≤ 28741 / 50000 := sin_le (4899 / 8000) (by linarith)
  have hcs12_hi : Real.cos (α / 2) ≤ 81829 / 100000 := cos_le (61237 / 100000) (by linarith)
  have hsh12_lo : 4071 / 6250 ≤ Real.sinh (α / 2) := sinh_ge (61237 / 100000) (by linarith)
  have hch12_lo : 119343 / 100000 ≤ Real.cosh (α / 2) := cosh_ge (61237 / 100000) (by linarith)
  have hch12_hi : Real.cosh (α / 2) ≤ 7459 / 6250 := cosh_le (4899 / 8000) (by linarith)
  have hsn9_lo : 10473 / 20000 ≤ Real.sin (9 * α / 20) := sin_ge (551133 / 1000000) (by linarith)
  have hcs9_lo : 10649 / 12500 ≤ Real.cos (9 * α / 20) := cos_ge (44091 / 80000) (by linarith)
  have hch9_lo : 4623 / 4000 ≤ Real.cosh (9 * α / 20) := cosh_ge (551133 / 1000000) (by linarith)
  have hsn1_lo : 1527 / 12500 ≤ Real.sin (α / 10) := sin_ge (61237 / 500000) (by linarith)
  have hch1_hi : Real.cosh (α / 10) ≤ 100751 / 100000 := cosh_le (4899 / 40000) (by linarith)
  refine ⟨by dsimp only [m]; linarith [ha2.2], by norm_num [m], by norm_num [m, M], ?_, ?_⟩
  · rw [mul_one, show α = 2 * (α / 2) by ring, cosh_two_mul_eq, lt_div_iff_of_neg (by nlinarith)]
    dsimp only [m, M]; nlinarith
  · rw [greensHmm_neg_diag_one (by dsimp only [m]; nlinarith [Real.pi_gt_d2]) (by norm_num [m])
      (by norm_num [m, M]) (by norm_num) (by norm_num),
      show M / (m + M) = 653 / 353 by norm_num [m, M],
      show Real.sqrt (-m) = α from rfl, show α * (9 / 10) = 9 * α / 10 by ring,
      show α * (1 - 9 / 10) = α / 10 by ring]
    have hsna_pos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α)
      (by linarith [Real.pi_gt_d2])
    have hsna_hi : Real.sin α ≤ 2 * (28741 / 50000) * (81829 / 100000) := by
      rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul]
      have := (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α / 2)
        (by linarith [Real.pi_gt_d2])).le
      have := (Real.cos_pos_of_mem_Ioo (x := α / 2)
        ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩).le
      nlinarith
    have hsha_lo : 2 * (4071 / 6250) * (119343 / 100000) ≤ Real.sinh α := by
      rw [show α = 2 * (α / 2) by ring, Real.sinh_two_mul]
      nlinarith [Real.sinh_pos_iff.mpr (show 0 < α / 2 by linarith), Real.cosh_pos (α / 2)]
    have hsn910_lo : 2 * (10473 / 20000) * (10649 / 12500) ≤ Real.sin (9 * α / 10) := by
      rw [show 9 * α / 10 = 2 * (9 * α / 20) by ring, Real.sin_two_mul]; nlinarith
    have hch910_lo : 2 * (4623 / 4000 : ℝ) ^ 2 - 1 ≤ Real.cosh (9 * α / 10) := by
      rw [show 9 * α / 10 = 2 * (9 * α / 20) by ring, cosh_two_mul_eq]; nlinarith
    have hp1_lo := div_le_div₀ (by positivity)
      (mul_le_mul hsn910_lo hsn1_lo (by norm_num) (by linarith)) hsna_pos hsna_hi
    have hp2_hi := div_le_div₀ (by norm_num)
      (mul_le_mul (by linarith : (653 / 353 : ℝ) - Real.cosh (9 * α / 10) ≤
        653 / 353 - (2 * (4623 / 4000) ^ 2 - 1)) hch1_hi (Real.cosh_pos _).le (by norm_num))
      (by norm_num) hsha_lo
    have hc : ((653 / 353 : ℝ) - (2 * (4623 / 4000) ^ 2 - 1)) * (100751 / 100000) /
        (2 * (4071 / 6250) * (119343 / 100000)) <
        (2 * (10473 / 20000) * (10649 / 12500)) * (1527 / 12500) /
          (2 * (28741 / 50000) * (81829 / 100000)) := by norm_num
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private lemma posRegion_L805_trig_bounds :
    let u := Real.sqrt (-(-5 : ℝ)) / 4
    Real.sin u ≤ 13259 / 25000 ∧ 84777 / 100000 ≤ Real.cos u ∧ Real.cos u ≤ 42389 / 50000 ∧
      29429 / 50000 ≤ Real.sinh u ∧ Real.sinh u ≤ 2943 / 5000 ∧
      29009 / 25000 ≤ Real.cosh u ∧ Real.cosh u ≤ 116037 / 100000 := by
  dsimp only; set u := Real.sqrt (-(-5 : ℝ)) / 4
  have ⟨hu_lo, hu_hi⟩ :=
    sqrt_div_bounds (q := -(-5 : ℝ)) (k := 4) (a := 111803 / 200000) (b := 223607 / 400000)
  change (111803 / 200000 : ℝ) ≤ u at hu_lo; change u ≤ 223607 / 400000 at hu_hi
  exact ⟨sin_le (223607 / 400000) hu_hi, cos_ge (223607 / 400000) hu_hi,
    cos_le (111803 / 200000) hu_lo, sinh_ge (111803 / 200000) hu_lo,
    sinh_le (223607 / 400000) hu_hi, cosh_ge (111803 / 200000) hu_lo,
    cosh_le (223607 / 400000) hu_hi⟩

private lemma posRegion_L805_bound : (1531 / 250 : ℝ) < posRegionF (-5) 1 := by
  obtain ⟨hsnu_hi, hcsu_lo, hcsu_hi, hshu_lo, hshu_hi, hchu_lo, hchu_hi⟩ :=
    posRegion_L805_trig_bounds
  set u := Real.sqrt (-(-5 : ℝ)) / 4
  have ⟨hu_lo, hu_hi⟩ :=
    sqrt_div_bounds (q := -(-5 : ℝ)) (k := 4) (a := 111803 / 200000) (b := 223607 / 400000)
  change (111803 / 200000 : ℝ) ≤ u at hu_lo; change u ≤ 223607 / 400000 at hu_hi
  have hsnu_nn := (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < u)
    (by linarith [Real.pi_gt_d2])).le
  have hsn2u_hi : Real.sin (2 * u) ≤ 44963 / 50000 := by rw [Real.sin_two_mul]; nlinarith
  have hcs2u_lo : 21871 / 50000 ≤ Real.cos (2 * u) := by rw [Real.cos_two_mul]; nlinarith
  have hsh2u_hi : Real.sinh (2 * u) ≤ 136599 / 100000 := by rw [Real.sinh_two_mul]; nlinarith
  have hch2u_lo : 169287 / 100000 ≤ Real.cosh (2 * u) := by rw [cosh_two_mul_eq]; nlinarith
  have hch2u_hi : Real.cosh (2 * u) ≤ 42323 / 25000 := by rw [cosh_two_mul_eq]; nlinarith
  rw [posRegionF_def, mul_one, show Real.sqrt (-(-5 : ℝ)) / 2 = 2 * u by dsimp only [u]; ring]
  change (1531 / 250 : ℝ) < -(-5) - (-5) * (1 / Real.sinh u) * (1 / Real.cosh (2 * u)) /
    (1 / Real.tanh u - (1 / Real.sinh u) * (1 / Real.cosh (2 * u)) +
      Real.tan u + Real.tan (2 * u) + Real.tanh (2 * u))
  have hD_pos := posRegionF_den_pos (u := u) (by linarith) (by linarith [Real.pi_gt_d2])
  have hN_lo := mul_le_mul (one_div_le_one_div_of_le (by linarith) hshu_hi)
    (one_div_le_one_div_of_le (by linarith) hch2u_hi) (by positivity) (by positivity)
  have hcothu_hi : 1 / Real.tanh u ≤ (116037 / 100000) / (29429 / 50000) := by
    rw [Real.tanh_eq_sinh_div_cosh, one_div_div]
    exact div_le_div₀ (by norm_num) hchu_hi (by norm_num) hshu_lo
  have htanu_hi : Real.tan u ≤ (13259 / 25000) / (84777 / 100000) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_le_div₀ (by norm_num) hsnu_hi (by norm_num) hcsu_lo
  have htan2u_hi : Real.tan (2 * u) ≤ (44963 / 50000) / (21871 / 50000) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_le_div₀ (by norm_num) hsn2u_hi (by norm_num) hcs2u_lo
  have hth2u_hi : Real.tanh (2 * u) ≤ (136599 / 100000) / (169287 / 100000) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_le_div₀ (by norm_num) hsh2u_hi (by norm_num) hch2u_lo
  rw [show -(-5 : ℝ) - (-5) * (1 / Real.sinh u) * (1 / Real.cosh (2 * u)) /
      (1 / Real.tanh u - (1 / Real.sinh u) * (1 / Real.cosh (2 * u)) +
        Real.tan u + Real.tan (2 * u) + Real.tanh (2 * u)) =
      5 + 5 * ((1 / Real.sinh u) * (1 / Real.cosh (2 * u))) /
      (1 / Real.tanh u - (1 / Real.sinh u) * (1 / Real.cosh (2 * u)) +
        Real.tan u + Real.tan (2 * u) + Real.tanh (2 * u)) by ring]
  have hc : (281 / 250 : ℝ) * ((116037 / 100000) / (29429 / 50000) -
      (1 / (2943 / 5000)) * (1 / (42323 / 25000)) + (13259 / 25000) / (84777 / 100000) +
      (44963 / 50000) / (21871 / 50000) + (136599 / 100000) / (169287 / 100000)) <
      5 * ((1 / (2943 / 5000)) * (1 / (42323 / 25000))) := by norm_num
  linarith [(lt_div_iff₀ hD_pos).mpr (by linarith :
    (281 / 250 : ℝ) * (1 / Real.tanh u - (1 / Real.sinh u) * (1 / Real.cosh (2 * u)) +
      Real.tan u + Real.tan (2 * u) + Real.tanh (2 * u)) <
    5 * ((1 / Real.sinh u) * (1 / Real.cosh (2 * u))))]

private lemma posRegion_L805_H_neg : greensHmm 1 (-5) (1531 / 250) (7 / 10) (7 / 10) < 0 := by
  obtain ⟨hsnu_hi, hcsu_lo, hcsu_hi, hshu_lo, _, hchu_lo, _⟩ := posRegion_L805_trig_bounds
  set α : ℝ := Real.sqrt (-(-5 : ℝ)); set u := α / 4
  have hα_lo : (223606 / 100000 : ℝ) ≤ α :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hα_hi : α ≤ 223607 / 100000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hu_lo : (111803 / 200000 : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_hi : u ≤ 223607 / 400000 := by dsimp only [u]; linarith
  have hsnu_nn := (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < u)
    (by linarith [Real.pi_gt_d2])).le
  have hsn2u_hi : Real.sin (2 * u) ≤ 44963 / 50000 := by rw [Real.sin_two_mul]; nlinarith
  have hcs2u_lo : 21871 / 50000 ≤ Real.cos (2 * u) := by rw [Real.cos_two_mul]; nlinarith
  have hcs2u_hi : Real.cos (2 * u) ≤ 43747 / 100000 := by rw [Real.cos_two_mul]; nlinarith
  have hsh2u_lo : 8537 / 6250 ≤ Real.sinh (2 * u) := by rw [Real.sinh_two_mul]; nlinarith
  have hch2u_lo : 169287 / 100000 ≤ Real.cosh (2 * u) := by rw [cosh_two_mul_eq]; nlinarith
  have hsn7_lo : 70513 / 100000 ≤ Real.sin (7 * α / 20) := sin_ge (782621 / 1000000) (by linarith)
  have hcs7_lo : 35453 / 50000 ≤ Real.cos (7 * α / 20) := cos_ge (1565249 / 2000000) (by linarith)
  have hch7_lo : 6611 / 5000 ≤ Real.cosh (7 * α / 20) := cosh_ge (782621 / 1000000) (by linarith)
  have hsn3_lo : 31081 / 50000 ≤ Real.sin (3 * α / 10) := sin_ge (335409 / 500000) (by linarith)
  have hch3_hi : Real.cosh (3 * α / 10) ≤ 123357 / 100000 :=
    cosh_le (670821 / 1000000) (by linarith)
  rw [greensHmm_neg_diag_one (by nlinarith [Real.pi_gt_d2]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),
    show (1531 / 250 : ℝ) / (-5 + 1531 / 250) = 1531 / 281 by norm_num,
    show Real.sqrt (-(-5 : ℝ)) = α from rfl, show α * (7 / 10) = 7 * α / 10 by ring,
    show α * (1 - 7 / 10) = 3 * α / 10 by ring]
  have hsna_pos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α) (by linarith [Real.pi_gt_d2])
  have hsna_hi : Real.sin α ≤ 1967 / 2500 := by
    rw [show α = 2 * (2 * u) by dsimp only [u]; ring, Real.sin_two_mul]
    have : 0 ≤ Real.sin (2 * u) := by rw [Real.sin_two_mul]; nlinarith
    nlinarith
  have hsha_lo : 14452 / 3125 ≤ Real.sinh α := by
    rw [show α = 2 * (2 * u) by dsimp only [u]; ring, Real.sinh_two_mul]; nlinarith
  have hsn710_lo : 19999 / 20000 ≤ Real.sin (7 * α / 10) := by
    rw [show 7 * α / 10 = 2 * (7 * α / 20) by ring, Real.sin_two_mul]; nlinarith
  have hch710_lo : 124821 / 50000 ≤ Real.cosh (7 * α / 10) := by
    rw [show 7 * α / 10 = 2 * (7 * α / 20) by ring, cosh_two_mul_eq]; nlinarith
  have hp1_lo := div_le_div₀ (by positivity)
    (mul_le_mul hsn710_lo hsn3_lo (by norm_num) (by linarith)) hsna_pos hsna_hi
  have hp2_hi := div_le_div₀ (by norm_num)
    (mul_le_mul (by linarith : (1531 / 281 : ℝ) - Real.cosh (7 * α / 10) ≤
      1531 / 281 - 124821 / 50000) hch3_hi (Real.cosh_pos _).le (by norm_num))
    (by norm_num) hsha_lo
  have hc : ((1531 / 281 : ℝ) - 124821 / 50000) * (123357 / 100000) / (14452 / 3125) <
      (19999 / 20000) * (31081 / 50000) / (1967 / 2500) := by norm_num
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Counterexample to global sufficiency of the approximate `L805` positive-sign bound: at
`T = 1`, `m = -5 ∈ (-π², α₂)`, and `M = 1531 / 250`, `M` lies strictly inside
`(5, posRegionF (-5) 1)` yet `H_{-5, 1531/250}(7 / 10, 7 / 10) < 0`. -/
theorem posRegion_L805_approx_counterexample :
    -(Real.pi / 1) ^ 2 < (-5 : ℝ) ∧ (-5 : ℝ) < posAlpha2 ∧
      -(-5 : ℝ) < (1531 / 250 : ℝ) ∧ (1531 / 250 : ℝ) < posRegionF (-5) 1 ∧
      greensHmm 1 (-5) (1531 / 250) (7 / 10) (7 / 10) < 0 :=
  ⟨by nlinarith [Real.pi_gt_d2], by linarith [posAlpha2_bounds.1], by norm_num,
    posRegion_L805_bound, posRegion_L805_H_neg⟩

end Papers.arxiv_2601_13291
