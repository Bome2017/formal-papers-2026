module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19134.KnnSpectralParameters

/-!
# Scalar Estimates and Limits for $K_{n,n}$ Arc Search

Formalizes the scalar bounds and asymptotic limits used in Propositions 5.7, 5.8, 5.9, and 6.2
(Sections 5.1 and 6) of Sho Kubota and Kiyoto Yoshino, *Arc search in graphs via Szegedy walks*
(`arXiv:2604.19134v1`, `main_02.tex`).

## Main declarations

- **Marked-arc scalar amplitude `knnBetaPlusMarkedVal`**: `knnBetaPlusMarkedVal_def`,
  `knnBetaPlusMarkedVal_apply`, `abs_knnBetaPlusMarkedVal_gt`,
  `eventually_abs_knnBetaPlusMarkedVal_gt`, `abs_knnBetaPlusMarkedVal_lt`,
  `tendsto_abs_knnBetaPlusMarkedVal`, `tendsto_sq_knnBetaPlusMarkedVal`.
- **Second error term scalar bounds (Eq. (5.8) at `main_02.tex:956`, Proposition 5.8)**:
  `norm_sq_I_mul_exp_I_add_one`, `norm_sq_I_mul_exp_knnMeasurementTime_le`,
  `sqrt_knn_one_sub_lambda_lt`, `tendsto_sqrt_knn_one_sub_lambda`.
- **Third error term scalar bounds (Proposition 5.9)**: `knn_third_term_inner_gt`,
  `sqrt_two_sub_knn_third_term_lt`, `tendsto_sqrt_two_sub_knn_third_term`.

## Source correspondence

- Section 5.1 & 6 (`main_02.tex`, lines 887–1095, 1299–1338): scalar bounds and limits for
  Propositions 5.7, 5.8, 5.9, and 6.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Filter Topology

/-! ### 1. Marked-Arc Scalar Amplitude and Proposition 5.7 / 6.2 Bounds -/

private lemma sq_sub_sub_two_mul_add_sub_two_mul_sqrt {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) *
      ((n : ℝ) ^ 2 + ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) =
        16 * ((n : ℝ) - 1) ^ 2 := by
  have hsq : Real.sqrt (knnDiscriminant n) ^ 2 = (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 := by
    rw [Real.sq_sqrt (knnDiscriminant_pos hn).le, knnDiscriminant_def]
  calc
    ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) *
        ((n : ℝ) ^ 2 + ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))
        = (n : ℝ) ^ 4 - ((n : ℝ) - 2) ^ 2 * Real.sqrt (knnDiscriminant n) ^ 2 := by ring
    _ = (n : ℝ) ^ 4 - ((n : ℝ) - 2) ^ 2 * ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 4) := by rw [hsq]
    _ = 16 * ((n : ℝ) - 1) ^ 2 := by ring

/-- The closed-form scalar amplitude $(\boldsymbol{\beta}_+)_a$ at the marked arc $a$ on $K_{n,n}$,
equal to
$\frac{(n - \sqrt{\Delta(n)})(3n - 2 + \sqrt{\Delta(n)})}
{2\sqrt{2n}\sqrt{\Delta(n) - n\sqrt{\Delta(n)}}\sqrt{n^2 - (n - 2)\sqrt{\Delta(n)}}}$. -/
@[nolint defsWithUnderscore]
noncomputable def knnBetaPlusMarkedVal (n : ℕ) : ℝ :=
  ((n : ℝ) - Real.sqrt (knnDiscriminant n)) * (3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) /
    (2 * Real.sqrt (2 * (n : ℝ)) *
      Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
      Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)))

/-- Definitional expansion of `knnBetaPlusMarkedVal`. -/
theorem knnBetaPlusMarkedVal_def (n : ℕ) :
    knnBetaPlusMarkedVal n =
      ((n : ℝ) - Real.sqrt (knnDiscriminant n)) *
        (3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) /
        (2 * Real.sqrt (2 * (n : ℝ)) *
          Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
          Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))) := by rfl

@[simp, grind =]
theorem knnBetaPlusMarkedVal_apply (n : ℕ) :
    knnBetaPlusMarkedVal n =
      ((n : ℝ) - Real.sqrt (knnDiscriminant n)) *
        (3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) /
        (2 * Real.sqrt (2 * (n : ℝ)) *
          Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
          Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))) := by rfl

private lemma abs_knnBetaPlusMarkedVal_eq {n : ℕ} (hn : 2 ≤ n) :
    |knnBetaPlusMarkedVal n| =
      (Real.sqrt (knnDiscriminant n) - (n : ℝ)) *
        (3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) /
        (2 * Real.sqrt (2 * (n : ℝ)) *
          Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
          Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlt : (n : ℝ) < Real.sqrt (knnDiscriminant n) := lt_sqrt_knnDiscriminant hn
  have hsub1 : 0 < knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n) :=
    knnDiscriminant_sub_mul_sqrt_pos hn
  have hsub2 : 0 < (n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n) :=
    sq_sub_sub_two_mul_sqrt_knnDiscriminant_pos hn
  have hnum2 : 0 < 3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n) := by linarith
  have hden :
      0 < 2 * Real.sqrt (2 * (n : ℝ)) *
        Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
        Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) := by positivity
  rw [knnBetaPlusMarkedVal_def, abs_div, abs_mul,
    abs_of_neg (sub_neg.mpr hlt), neg_sub, abs_of_pos hnum2, abs_of_pos hden]

private lemma sqrt_knnDiscriminant_sub_mul_add {n : ℕ} (hn : 2 ≤ n) :
    (Real.sqrt (knnDiscriminant n) - (n : ℝ)) *
      (Real.sqrt (knnDiscriminant n) + (n : ℝ)) = 4 * ((n : ℝ) - 1) := by
  calc
    (Real.sqrt (knnDiscriminant n) - (n : ℝ)) *
        (Real.sqrt (knnDiscriminant n) + (n : ℝ))
        = Real.sqrt (knnDiscriminant n) ^ 2 - (n : ℝ) ^ 2 := by ring
    _ = ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 4) - (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (knnDiscriminant_pos hn).le, knnDiscriminant_def]
    _ = 4 * ((n : ℝ) - 1) := by ring

/-- For $n \ge 7$, $\frac{(n - 1)(4n - 1)}{4\sqrt{2}\,n(n + 2)} < |(\boldsymbol{\beta}_+)_a|$. -/
theorem abs_knnBetaPlusMarkedVal_gt {n : ℕ} (hn : 7 ≤ n) :
    ((n : ℝ) - 1) * (4 * (n : ℝ) - 1) / (4 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 2)) <
      |knnBetaPlusMarkedVal n| := by
  have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hgt, hlt2⟩ := add_one_lt_sqrt_knnDiscriminant_and_lt_add_two (by omega : 3 ≤ n)
  have hsub1 : 0 < knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n) :=
    knnDiscriminant_sub_mul_sqrt_pos hn2
  have hsub2 : 0 < (n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n) :=
    sq_sub_sub_two_mul_sqrt_knnDiscriminant_pos hn2
  have hb1 : 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1) < Real.sqrt (knnDiscriminant n) - (n : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [sqrt_knnDiscriminant_sub_mul_add hn2]
  have hb2 : 4 * (n : ℝ) - 1 < 3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n) := by linarith
  have hb3 :
      Real.sqrt 2 / 4 <
        1 / Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) := by
    have hlt8 : (n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n) < 8 := by
      have hprod := sq_sub_sub_two_mul_add_sub_two_mul_sqrt hn2
      have hden_gt :
          2 * ((n : ℝ) - 1) ^ 2 <
            (n : ℝ) ^ 2 + ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n) := by nlinarith
      nlinarith
    have hsqrt8 :
        Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) <
          4 / Real.sqrt 2 := by
      have h4 : (4 / Real.sqrt 2) ^ 2 = (8 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        norm_num
      exact (Real.sqrt_lt' (by positivity)).mpr (by linarith)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hsub2)]
    have hmul := mul_lt_mul_of_pos_left hsqrt8 (by positivity : 0 < Real.sqrt 2 / 4)
    have hrhs : Real.sqrt 2 / 4 * (4 / Real.sqrt 2) = 1 := by
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp
    linarith
  have hb4 := knn_inv_sqrt_mul_sqrt_sub_gt hn
  rw [abs_knnBetaPlusMarkedVal_eq hn2]
  have hnum_lt :=
    mul_lt_mul'' hb1 hb2 (div_nonneg (by linarith) (by linarith)) (by linarith)
  have hden_lt := mul_lt_mul'' hb4 hb3 (by positivity) (by positivity)
  have hcomb := mul_lt_mul'' hnum_lt hden_lt
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
  have hlhs :
      (1 / (2 * Real.sqrt 2)) *
        (((2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)) * (4 * (n : ℝ) - 1)) *
          ((Real.sqrt 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) * ((n : ℝ) + 2))) *
            (Real.sqrt 2 / 4))) =
        ((n : ℝ) - 1) * (4 * (n : ℝ) - 1) / (4 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 2)) := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn2' : (n : ℝ) + 2 ≠ 0 := by linarith
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  have hrhs :
      (1 / (2 * Real.sqrt 2)) *
        (((Real.sqrt (knnDiscriminant n) - (n : ℝ)) *
            (3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n))) *
          ((1 / (Real.sqrt (n : ℝ) *
              Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))) *
            (1 / Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))))) =
        (Real.sqrt (knnDiscriminant n) - (n : ℝ)) *
          (3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) /
          (2 * Real.sqrt (2 * (n : ℝ)) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
            Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    ring
  have hscaled := mul_lt_mul_of_pos_left hcomb (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt 2))
  rwa [hlhs, hrhs] at hscaled

/-- For all sufficiently large $n$,
$\frac{(n - 1)(4n - 1)}{4\sqrt{2}\,n(n + 2)} < |(\boldsymbol{\beta}_+)_a|$. -/
theorem eventually_abs_knnBetaPlusMarkedVal_gt :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) - 1) * (4 * (n : ℝ) - 1) / (4 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 2)) <
        |knnBetaPlusMarkedVal n| :=
  Filter.eventually_atTop.mpr ⟨7, fun _ hn ↦ abs_knnBetaPlusMarkedVal_gt hn⟩

/-- For $n \ge 3$, $|(\boldsymbol{\beta}_+)_a| < \frac{\sqrt{2n^2 + 6n - 4}}{2n + 1}$. -/
theorem abs_knnBetaPlusMarkedVal_lt {n : ℕ} (hn : 3 ≤ n) :
    |knnBetaPlusMarkedVal n| <
      Real.sqrt (2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) / (2 * (n : ℝ) + 1) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨hgt, hlt2⟩ := add_one_lt_sqrt_knnDiscriminant_and_lt_add_two hn
  have hn2 : 2 ≤ n := by omega
  have hsub1 : 0 < knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n) :=
    knnDiscriminant_sub_mul_sqrt_pos hn2
  have hsub2 : 0 < (n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n) :=
    sq_sub_sub_two_mul_sqrt_knnDiscriminant_pos hn2
  have hub1 : Real.sqrt (knnDiscriminant n) - (n : ℝ) < 4 * ((n : ℝ) - 1) / (2 * (n : ℝ) + 1) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [sqrt_knnDiscriminant_sub_mul_add hn2]
  have hub2 : 3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n) < 4 * (n : ℝ) := by linarith
  have hub3 :
      1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) <
        Real.sqrt (2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) / (2 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hprod := knnDiscriminant_sub_mul_add_mul_sqrt hn2
    have hsum_lt :
        knnDiscriminant n + (n : ℝ) * Real.sqrt (knnDiscriminant n) <
          2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4 := by
      have hmul : (n : ℝ) * Real.sqrt (knnDiscriminant n) < (n : ℝ) * ((n : ℝ) + 2) :=
        mul_lt_mul_of_pos_left hlt2 hn_pos
      nth_rw 1 [knnDiscriminant_def]
      nlinarith
    have hkey :
        4 * (n : ℝ) ^ 3 <
          (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
            (2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) := by
      have h1 := mul_lt_mul_of_pos_left hsum_lt hsub1
      nlinarith
    have hsq_lt :
        (1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) ^ 2 <
          (Real.sqrt (2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) /
            (2 * (n : ℝ) * Real.sqrt (n : ℝ))) ^ 2 := by
      simp only [div_pow, one_pow, mul_pow, Real.sq_sqrt hsub1.le,
        Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4),
        Real.sq_sqrt hn_pos.le]
      rw [div_lt_div_iff₀ hsub1 (by positivity)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hub4 :
      1 / Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) <
        Real.sqrt 2 * (n : ℝ) / (4 * ((n : ℝ) - 1)) := by
    have hprod := sq_sub_sub_two_mul_add_sub_two_mul_sqrt hn2
    have hsum_lt :
        (n : ℝ) ^ 2 + ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n) < 2 * (n : ℝ) ^ 2 := by
      nlinarith
    have hkey :
        16 * ((n : ℝ) - 1) ^ 2 <
          ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) * (2 * (n : ℝ) ^ 2) := by
      have h1 := mul_lt_mul_of_pos_left hsum_lt hsub2
      linarith
    have hsq_lt :
        (1 / Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))) ^ 2 <
          (Real.sqrt 2 * (n : ℝ) / (4 * ((n : ℝ) - 1))) ^ 2 := by
      simp only [div_pow, one_pow, mul_pow, Real.sq_sqrt hsub2.le,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      rw [div_lt_div_iff₀ hsub2 (by positivity)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  rw [abs_knnBetaPlusMarkedVal_eq hn2]
  have hnum_lt := mul_lt_mul'' hub1 hub2 (by linarith) (by linarith)
  have hden_lt := mul_lt_mul'' hub3 hub4 (by positivity) (by positivity)
  have hcomb :=
    mul_lt_mul'' hnum_lt hden_lt (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hscaled :=
    mul_lt_mul_of_pos_left hcomb (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt (2 * (n : ℝ))))
  have hlhs :
      (1 / (2 * Real.sqrt (2 * (n : ℝ)))) *
        (((Real.sqrt (knnDiscriminant n) - (n : ℝ)) *
            (3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n))) *
          ((1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) *
            (1 / Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))))) =
        (Real.sqrt (knnDiscriminant n) - (n : ℝ)) *
          (3 * (n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) /
          (2 * Real.sqrt (2 * (n : ℝ)) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
            Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))) := by ring
  have hrhs :
      (1 / (2 * Real.sqrt (2 * (n : ℝ)))) *
        (((4 * ((n : ℝ) - 1) / (2 * (n : ℝ) + 1)) * (4 * (n : ℝ))) *
          ((Real.sqrt (2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) /
              (2 * (n : ℝ) * Real.sqrt (n : ℝ))) *
            (Real.sqrt 2 * (n : ℝ) / (4 * ((n : ℝ) - 1))))) =
        Real.sqrt (2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) / (2 * (n : ℝ) + 1) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hns : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn21 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp
    rw [Real.sq_sqrt hn_pos.le]
    ring
  rwa [hlhs, hrhs] at hscaled

private lemma tendsto_inv_natCast_atTop_nhds_zero :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- As $n \to \infty$, $|(\boldsymbol{\beta}_+)_a| \to \frac{1}{\sqrt{2}}$. -/
theorem tendsto_abs_knnBetaPlusMarkedVal :
    Filter.Tendsto (fun n : ℕ ↦ |knnBetaPlusMarkedVal n|)
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
  have hinv := tendsto_inv_natCast_atTop_nhds_zero
  have hlow_lim :
      Filter.Tendsto
        (fun n : ℕ ↦
          ((n : ℝ) - 1) * (4 * (n : ℝ) - 1) / (4 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 2)))
        Filter.atTop (nhds (1 / Real.sqrt 2)) := by
    have h1 :
        Filter.Tendsto
          (fun n : ℕ ↦
            (1 - ((n : ℝ))⁻¹) * (4 - ((n : ℝ))⁻¹) /
              (4 * Real.sqrt 2 * (1 + 2 * ((n : ℝ))⁻¹)))
          Filter.atTop
          (nhds ((1 - 0) * (4 - 0) / (4 * Real.sqrt 2 * (1 + 2 * 0)))) := by
      refine Filter.Tendsto.div ?_ ?_ (by positivity)
      · exact (tendsto_const_nhds.sub hinv).mul (tendsto_const_nhds.sub hinv)
      · exact tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
    have hval : (1 - 0) * (4 - 0) / (4 * Real.sqrt 2 * (1 + 2 * 0)) = 1 / Real.sqrt 2 := by
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp
      ring
    rw [hval] at h1
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    dsimp only
    field_simp
  have hhigh_lim :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) / (2 * (n : ℝ) + 1))
        Filter.atTop (nhds (1 / Real.sqrt 2)) := by
    have hinner :
        Filter.Tendsto
          (fun n : ℕ ↦ 2 + 6 * ((n : ℝ))⁻¹ - 4 * (((n : ℝ))⁻¹) ^ 2)
          Filter.atTop (nhds (2 + 6 * 0 - 4 * (0 : ℝ) ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).sub
        (tendsto_const_nhds.mul (hinv.pow 2))
    have h1 :
        Filter.Tendsto
          (fun n : ℕ ↦
            Real.sqrt (2 + 6 * ((n : ℝ))⁻¹ - 4 * (((n : ℝ))⁻¹) ^ 2) / (2 + ((n : ℝ))⁻¹))
          Filter.atTop
          (nhds (Real.sqrt (2 + 6 * 0 - 4 * (0 : ℝ) ^ 2) / (2 + 0))) := by
      refine Filter.Tendsto.div ?_ (tendsto_const_nhds.add hinv) (by norm_num)
      exact (Real.continuous_sqrt.tendsto _).comp hinner
    have hval : Real.sqrt (2 + 6 * 0 - 4 * (0 : ℝ) ^ 2) / (2 + 0) = 1 / Real.sqrt 2 := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      have h20 : (2 + 6 * 0 - 4 * (0 : ℝ) ^ 2) = 2 := by ring
      rw [h20]
      field_simp
      linarith
    rw [hval] at h1
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    dsimp only
    have hrad :
        2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4 =
          (n : ℝ) ^ 2 * (2 + 6 * ((n : ℝ))⁻¹ - 4 * (((n : ℝ))⁻¹) ^ 2) := by
      field_simp
    rw [hrad, Real.sqrt_mul (sq_nonneg (n : ℝ)), Real.sqrt_sq hn_pos.le]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
    (Filter.eventually_atTop.mpr ⟨7, fun _ hn ↦ (abs_knnBetaPlusMarkedVal_gt hn).le⟩)
    (Filter.eventually_atTop.mpr ⟨3, fun _ hn ↦ (abs_knnBetaPlusMarkedVal_lt hn).le⟩)

/-- As $n \to \infty$, $|(\boldsymbol{\beta}_+)_a|^2 \to \frac{1}{2}$. -/
theorem tendsto_sq_knnBetaPlusMarkedVal :
    Filter.Tendsto (fun n : ℕ ↦ |knnBetaPlusMarkedVal n| ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
  have h := tendsto_abs_knnBetaPlusMarkedVal.pow 2
  have hval : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rwa [hval] at h

/-! ### 2. Second and Third Error Term Scalar Bounds (Propositions 5.8 and 5.9) -/

/-- For every real angle $\phi$, $|i e^{i\phi} + 1|^2 = 2 - 2\sin\phi$. -/
theorem norm_sq_I_mul_exp_I_add_one (ϕ : ℝ) :
    ‖Complex.I * Complex.exp (Complex.I * (ϕ : ℂ)) + 1‖ ^ 2 = 2 - 2 * Real.sin ϕ := by
  rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I (ϕ : ℂ), Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.add_im, Complex.mul_im, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq ϕ]

/-- For $n \ge 2$, $|i e^{i t^*(n)\theta(n)} + 1|^2 \le \frac{n + 2 - \sqrt{\Delta(n)}}{n}$. -/
theorem norm_sq_I_mul_exp_knnMeasurementTime_le {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.I *
        Complex.exp (Complex.I * (((knnMeasurementTime n : ℝ) * knnAngle n : ℝ) : ℂ)) + 1‖ ^ 2 ≤
      ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) / (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hθ_pos : 0 < knnAngle n := knnAngle_pos hn
  have hθ_lt : knnAngle n < Real.pi / 2 := knnAngle_lt_pi_div_two hn
  rw [norm_sq_I_mul_exp_I_add_one, ← Real.cos_pi_div_two_sub]
  have hfloor_le : (knnMeasurementTime n : ℝ) ≤ Real.pi / (2 * knnAngle n) := by
    rw [knnMeasurementTime_def]
    exact Nat.floor_le (by positivity)
  have hlt_floor : Real.pi / (2 * knnAngle n) - 1 < (knnMeasurementTime n : ℝ) := by
    rw [knnMeasurementTime_def]
    exact Nat.sub_one_lt_floor _
  have hsub_nonneg : 0 ≤ Real.pi / 2 - (knnMeasurementTime n : ℝ) * knnAngle n := by
    have h1 := mul_le_mul_of_nonneg_right hfloor_le hθ_pos.le
    have h2 : (Real.pi / (2 * knnAngle n)) * knnAngle n = Real.pi / 2 := by
      have hne : knnAngle n ≠ 0 := hθ_pos.ne'
      field_simp
    linarith
  have hsub_le : Real.pi / 2 - (knnMeasurementTime n : ℝ) * knnAngle n ≤ knnAngle n := by
    have h1 := mul_lt_mul_of_pos_right hlt_floor hθ_pos
    have h2 : (Real.pi / (2 * knnAngle n) - 1) * knnAngle n = Real.pi / 2 - knnAngle n := by
      have hne : knnAngle n ≠ 0 := hθ_pos.ne'
      field_simp
    linarith
  have hcos_le :
      Real.cos (knnAngle n) ≤
        Real.cos (Real.pi / 2 - (knnMeasurementTime n : ℝ) * knnAngle n) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hsub_nonneg, by linarith [Real.pi_pos]⟩
      ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
      hsub_le
  have h2cos :
      2 - 2 * Real.cos (knnAngle n) =
        ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) / (n : ℝ) := by
    rw [cos_knnAngle hn, knnLargestEigenvalue_def]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

private lemma add_two_sub_sqrt_knnDiscriminant_mul_add {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) *
      ((n : ℝ) + 2 + Real.sqrt (knnDiscriminant n)) = 8 := by
  calc
    ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) *
        ((n : ℝ) + 2 + Real.sqrt (knnDiscriminant n))
        = ((n : ℝ) + 2) ^ 2 - Real.sqrt (knnDiscriminant n) ^ 2 := by ring
    _ = ((n : ℝ) + 2) ^ 2 - ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 4) := by
        rw [Real.sq_sqrt (knnDiscriminant_pos hn).le, knnDiscriminant_def]
    _ = 8 := by ring

/-- For $n \ge 3$,
$\sqrt{\frac{n + 2 - \sqrt{\Delta(n)}}{n}} < \sqrt{\frac{8}{n(2n + 3)}}$. -/
theorem sqrt_knn_one_sub_lambda_lt {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) / (n : ℝ)) <
      Real.sqrt (8 / ((n : ℝ) * (2 * (n : ℝ) + 3))) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  obtain ⟨hgt, hlt2⟩ := add_one_lt_sqrt_knnDiscriminant_and_lt_add_two hn
  have hprod := add_two_sub_sqrt_knnDiscriminant_mul_add (by omega : 2 ≤ n)
  have hlt8 : ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) * (2 * (n : ℝ) + 3) < 8 := by
    have h1 :
        ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) * (2 * (n : ℝ) + 3) <
          ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) *
            ((n : ℝ) + 2 + Real.sqrt (knnDiscriminant n)) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  apply Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  nlinarith

/-- As $n \to \infty$, $\sqrt{\frac{n + 2 - \sqrt{\Delta(n)}}{n}} \to 0$. -/
theorem tendsto_sqrt_knn_one_sub_lambda :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
  have hinv := tendsto_inv_natCast_atTop_nhds_zero
  have hub :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt (8 / ((n : ℝ) * (2 * (n : ℝ) + 3))))
        Filter.atTop (nhds 0) := by
    have hinner :
        Filter.Tendsto
          (fun n : ℕ ↦ 8 * (((n : ℝ))⁻¹) ^ 2 / (2 + 3 * ((n : ℝ))⁻¹))
          Filter.atTop (nhds (8 * (0 : ℝ) ^ 2 / (2 + 3 * 0))) :=
      Filter.Tendsto.div (tendsto_const_nhds.mul (hinv.pow 2))
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)) (by norm_num)
    have h0 : 8 * (0 : ℝ) ^ 2 / (2 + 3 * 0) = 0 := by ring
    rw [h0] at hinner
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hinner
    rw [Function.comp_def, Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    dsimp only
    congr 1
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Filter.Eventually.of_forall fun n ↦ Real.sqrt_nonneg _)
    (Filter.eventually_atTop.mpr ⟨3, fun _ hn ↦ (sqrt_knn_one_sub_lambda_lt hn).le⟩)

/-- For $n \ge 7$,
$\frac{(n + 1)(n - 1)(2n + 1)}{n^2(n + 2)} <
\frac{\sqrt{2}(n - 1)(\sqrt{\Delta(n)} + n)}{n\sqrt{n}\sqrt{\Delta(n) - n\sqrt{\Delta(n)}}}$. -/
theorem knn_third_term_inner_gt {n : ℕ} (hn : 7 ≤ n) :
    ((n : ℝ) + 1) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) <
      Real.sqrt 2 * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
        ((n : ℝ) * Real.sqrt (n : ℝ) *
          Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by
  have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hgt : (n : ℝ) + 1 < Real.sqrt (knnDiscriminant n) :=
    add_one_lt_sqrt_knnDiscriminant (by omega)
  have hlem := knn_inv_sqrt_mul_sqrt_sub_gt hn
  have h1 :
      Real.sqrt 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) / (n : ℝ) <
        Real.sqrt 2 * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) / (n : ℝ) := by
    apply div_lt_div_of_pos_right _ (by linarith)
    apply mul_lt_mul_of_pos_left (by linarith)
    exact mul_pos (by positivity) (by linarith)
  have h1_nonneg :
      0 ≤ Real.sqrt 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) / (n : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by linarith)
  have hmul := mul_lt_mul'' h1 hlem h1_nonneg (by positivity)
  have hlhs :
      (Real.sqrt 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) / (n : ℝ)) *
        (Real.sqrt 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) * ((n : ℝ) + 2))) =
        ((n : ℝ) + 1) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn2 : (n : ℝ) + 2 ≠ 0 := by linarith
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hrhs :
      (Real.sqrt 2 * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) / (n : ℝ)) *
        (1 / (Real.sqrt (n : ℝ) *
          Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))) =
        Real.sqrt 2 * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
          ((n : ℝ) * Real.sqrt (n : ℝ) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by ring
  rwa [hlhs, hrhs] at hmul

private lemma two_sub_knn_third_term_inner_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 2 - Real.sqrt 2 * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
        ((n : ℝ) * Real.sqrt (n : ℝ) *
          Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hDpos : 0 < knnDiscriminant n := knnDiscriminant_pos hn
  have hsub : 0 < knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n) :=
    knnDiscriminant_sub_mul_sqrt_pos hn
  let a : ℝ := 1 / (Real.sqrt 2 * (n : ℝ))
  let b : ℝ :=
    1 / (Real.sqrt (n : ℝ) *
      Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))
  let s : ℝ := Real.sqrt (knnDiscriminant n)
  have ha2 : 2 * (n : ℝ) ^ 2 * a ^ 2 = 1 := by
    dsimp [a]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  have hb2 : (n : ℝ) * (knnDiscriminant n - (n : ℝ) * s) * b ^ 2 = 1 := by
    dsimp [b, s]
    have hns : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
    have hsubs : Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr hsub
    field_simp
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hsub.le]
  have hs2 : (s ^ 2 + (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4) / 2 = knnDiscriminant n := by
    dsimp [s]
    rw [Real.sq_sqrt hDpos.le, knnDiscriminant_def]
    ring
  have hab :
      2 * a * b * ((n : ℝ) - 1) * (s + (n : ℝ)) =
        Real.sqrt 2 * ((n : ℝ) - 1) * (s + (n : ℝ)) /
          ((n : ℝ) * Real.sqrt (n : ℝ) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by
    dsimp [a, b]
    have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp
      exact (Real.sq_sqrt (by positivity)).symm
    calc
      2 * (1 / (Real.sqrt 2 * (n : ℝ))) *
          (1 / (Real.sqrt (n : ℝ) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))) *
          ((n : ℝ) - 1) * (s + (n : ℝ))
          = (2 / Real.sqrt 2) * ((n : ℝ) - 1) * (s + (n : ℝ)) /
              ((n : ℝ) * Real.sqrt (n : ℝ) *
                Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by ring
      _ = Real.sqrt 2 * ((n : ℝ) - 1) * (s + (n : ℝ)) /
            ((n : ℝ) * Real.sqrt (n : ℝ) *
              Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by
          rw [h2]
  have hsum_sq :
      (a + b * ((s - (n : ℝ)) / 2)) ^ 2 +
        (2 * (n : ℝ) - 1) * (a - b * ((s - (n : ℝ)) / 2)) ^ 2 +
        2 * (n : ℝ) * ((n : ℝ) - 1) * (a - b) ^ 2 =
        2 - Real.sqrt 2 * ((n : ℝ) - 1) * (s + (n : ℝ)) /
          ((n : ℝ) * Real.sqrt (n : ℝ) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by
    calc
      (a + b * ((s - (n : ℝ)) / 2)) ^ 2 +
          (2 * (n : ℝ) - 1) * (a - b * ((s - (n : ℝ)) / 2)) ^ 2 +
          2 * (n : ℝ) * ((n : ℝ) - 1) * (a - b) ^ 2
          = 2 * (n : ℝ) ^ 2 * a ^ 2 +
              (n : ℝ) * ((s ^ 2 + (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4) / 2 - (n : ℝ) * s) * b ^ 2 -
              2 * a * b * ((n : ℝ) - 1) * (s + (n : ℝ)) := by ring
      _ = 1 + 1 -
            Real.sqrt 2 * ((n : ℝ) - 1) * (s + (n : ℝ)) /
              ((n : ℝ) * Real.sqrt (n : ℝ) *
                Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by
          rw [hs2, ha2, hb2, hab]
      _ = 2 - Real.sqrt 2 * ((n : ℝ) - 1) * (s + (n : ℝ)) /
            ((n : ℝ) * Real.sqrt (n : ℝ) *
              Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by ring
  rw [← hsum_sq]
  have h1 : 0 ≤ (a + b * ((s - (n : ℝ)) / 2)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (2 * (n : ℝ) - 1) * (a - b * ((s - (n : ℝ)) / 2)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  linarith

/-- For $n \ge 7$,
$\sqrt{2 - \frac{\sqrt{2}(n - 1)(\sqrt{\Delta(n)} + n)}
{n\sqrt{n}\sqrt{\Delta(n) - n\sqrt{\Delta(n)}}}}
< \sqrt{2 - \frac{(n + 1)(n - 1)(2n + 1)}{n^2(n + 2)}}$. -/
theorem sqrt_two_sub_knn_third_term_lt {n : ℕ} (hn : 7 ≤ n) :
    Real.sqrt
        (2 - Real.sqrt 2 * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
          ((n : ℝ) * Real.sqrt (n : ℝ) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))) <
      Real.sqrt
        (2 - ((n : ℝ) + 1) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) /
          ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) := by
  apply Real.sqrt_lt_sqrt (two_sub_knn_third_term_inner_nonneg (by omega))
  linarith [knn_third_term_inner_gt hn]

/-- As $n \to \infty$,
$\sqrt{2 - \frac{\sqrt{2}(n - 1)(\sqrt{\Delta(n)} + n)}
{n\sqrt{n}\sqrt{\Delta(n) - n\sqrt{\Delta(n)}}}}
\to 0$. -/
theorem tendsto_sqrt_two_sub_knn_third_term :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.sqrt
          (2 - Real.sqrt 2 * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
            ((n : ℝ) * Real.sqrt (n : ℝ) *
              Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))))
      Filter.atTop (nhds 0) := by
  have hinv := tendsto_inv_natCast_atTop_nhds_zero
  have hub :
      Filter.Tendsto
        (fun n : ℕ ↦
          Real.sqrt
            (2 - ((n : ℝ) + 1) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) /
              ((n : ℝ) ^ 2 * ((n : ℝ) + 2))))
        Filter.atTop (nhds 0) := by
    have hinner :
        Filter.Tendsto
          (fun n : ℕ ↦
            (3 * ((n : ℝ))⁻¹ + 2 * (((n : ℝ))⁻¹) ^ 2 + (((n : ℝ))⁻¹) ^ 3) /
              (1 + 2 * ((n : ℝ))⁻¹))
          Filter.atTop
          (nhds ((3 * (0 : ℝ) + 2 * (0 : ℝ) ^ 2 + (0 : ℝ) ^ 3) / (1 + 2 * 0))) := by
      refine Filter.Tendsto.div ?_
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)) (by norm_num)
      exact ((tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul (hinv.pow 2))).add
        (hinv.pow 3)
    have h0 : (3 * (0 : ℝ) + 2 * (0 : ℝ) ^ 2 + (0 : ℝ) ^ 3) / (1 + 2 * 0) = 0 := by ring
    rw [h0] at hinner
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hinner
    rw [Function.comp_def, Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn2 : (n : ℝ) + 2 ≠ 0 := by linarith
    dsimp only
    congr 1
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Filter.Eventually.of_forall fun n ↦ Real.sqrt_nonneg _)
    (Filter.eventually_atTop.mpr ⟨7, fun _ hn ↦ (sqrt_two_sub_knn_third_term_lt hn).le⟩)

end Papers.arxiv_2604_19134
