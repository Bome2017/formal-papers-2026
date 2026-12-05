module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo and
   Chanatip Sujsuntinukul, "Asymptotic areas between powers of sine and cosine curves",
   arXiv:2607.24489 (v1), https://arxiv.org/abs/2607.24489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_24489.Defs
import Papers.arxiv_2607_24489.TrigSums

/-!
# Zero-Splitting Decompositions for Asymptotic Trigonometric Areas

This module locates the zeros and determines the signs of the power-difference integrands
`sinPowDiff n k` and `cosPowDiff n k` on consecutive subintervals of `[0, ρπ]` (for
`ρ ∈ (0, 1/2]`) and `[π/2, ρπ]` (for `ρ ∈ (1/2, 1]`, odd `n`, and even frequency `2k`). Removing
the absolute values on each sign-definite subinterval, truncating the `O(1/k)` boundary pieces,
and substituting the harmonic power-reduction expansions from `TrigSums` shows that each area
sequence differs from the corresponding finite linear combination of harmonic-integral sums by a
remainder tending to `0` as `k → ∞`.

## Main declarations

* `tendsto_sinAreaSeq_sub_sum_odd`: asymptotic zero-splitting decomposition of `sinAreaSeq n k ρ`
  for odd `n` and `ρ ∈ (0, 1/2]`.
* `tendsto_cosAreaSeq_sub_sum_odd`: asymptotic zero-splitting decomposition of `cosAreaSeq n k ρ`
  for odd `n` and `ρ ∈ (0, 1/2]`.
* `tendsto_sinAreaSeq_sub_sum_even`: asymptotic zero-splitting decomposition of `sinAreaSeq n k ρ`
  for positive even `n` and `ρ ∈ (0, 1/2]`.
* `tendsto_cosAreaSeq_sub_sum_even`: asymptotic zero-splitting decomposition of `cosAreaSeq n k ρ`
  for positive even `n` and `ρ ∈ (0, 1/2]`.
* `tendsto_sinHalfAreaSeq_even_sub_sum_odd`: asymptotic zero-splitting decomposition of
  `sinHalfAreaSeq n (2 * k) ρ` for odd `n` and `ρ ∈ (1/2, 1]`.
* `tendsto_cosHalfAreaSeq_even_sub_sum_odd`: asymptotic zero-splitting decomposition of
  `cosHalfAreaSeq n (2 * k) ρ` for odd `n` and `ρ ∈ (1/2, 1]`.

## Source correspondence

Formalized from `arXiv:2607.24489v1`:
* Section 3 (zero locations, sign determinations, endpoint remainder bounds, and harmonic-sum
  reductions in the proofs of  for odd and even `n`).
* Section 5 (even-frequency zero locations, sign determinations, boundary remainder bounds, and
  harmonic-sum reductions on `[π/2, ρπ]` in the proof of ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24489

open Filter MeasureTheory Topology
open scoped BigOperators

/-! ### Power monotonicity and trigonometric sign helpers -/

private lemma odd_pow_sub_nonneg {n : ℕ} (hn : Odd n) {a b : ℝ} (h : 0 ≤ a - b) :
    0 ≤ a ^ n - b ^ n :=
  sub_nonneg.mpr (hn.strictMono_pow.monotone (sub_nonneg.mp h))

private lemma odd_pow_sub_nonpos {n : ℕ} (hn : Odd n) {a b : ℝ} (h : a - b ≤ 0) :
    a ^ n - b ^ n ≤ 0 :=
  sub_nonpos.mpr (hn.strictMono_pow.monotone (sub_nonpos.mp h))

private lemma even_pow_sub_nonneg {n : ℕ} (hn : Even n) {a b : ℝ} (h : 0 ≤ a ^ 2 - b ^ 2) :
    0 ≤ a ^ n - b ^ n := by
  obtain ⟨r, rfl⟩ := hn
  have ha : (a ^ 2) ^ r = a ^ (r + r) := by rw [← pow_mul, two_mul]
  have hb : (b ^ 2) ^ r = b ^ (r + r) := by rw [← pow_mul, two_mul]
  rw [← ha, ← hb, sub_nonneg]
  exact pow_le_pow_left₀ (sq_nonneg b) (sub_nonneg.mp h) r

private lemma even_pow_sub_nonpos {n : ℕ} (hn : Even n) {a b : ℝ} (h : a ^ 2 - b ^ 2 ≤ 0) :
    a ^ n - b ^ n ≤ 0 := by
  have h' : 0 ≤ b ^ 2 - a ^ 2 := by linarith
  linarith [even_pow_sub_nonneg hn h']

private lemma sin_sq_sub_sin_sq (u v : ℝ) :
    Real.sin u ^ 2 - Real.sin v ^ 2 = Real.sin (u - v) * Real.sin (u + v) := by
  rw [Real.sin_sub, Real.sin_add]
  linear_combination -Real.sin u ^ 2 * Real.sin_sq_add_cos_sq v +
    Real.sin v ^ 2 * Real.sin_sq_add_cos_sq u

private lemma cos_sq_sub_cos_sq (u v : ℝ) :
    Real.cos u ^ 2 - Real.cos v ^ 2 = -(Real.sin (u - v) * Real.sin (u + v)) := by
  rw [← sin_sq_sub_sin_sq]
  linear_combination Real.sin_sq_add_cos_sq u - Real.sin_sq_add_cos_sq v

private lemma neg_one_zpow_mul_self (m : ℤ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← mul_zpow]; norm_num

private lemma neg_one_zpow_mul_even {p q : ℤ} (h : Even (q - p)) :
    (-1 : ℝ) ^ p * (-1 : ℝ) ^ q = 1 := by
  obtain ⟨r, hr⟩ := h
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  rw [show q = p + (r + r) by omega, zpow_add₀ hne, zpow_add₀ hne, neg_one_zpow_mul_self r,
    mul_one, neg_one_zpow_mul_self p]

private lemma neg_one_zpow_mul_succ (p : ℤ) :
    (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p + 1) = -1 := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  rw [zpow_add_one₀ hne, ← mul_assoc, neg_one_zpow_mul_self p, one_mul]

private lemma sin_mul_cos_shifted (p q : ℤ) {u v : ℝ}
    (hu : u ∈ Set.Icc ((p : ℝ) * Real.pi) (((p : ℝ) + 1) * Real.pi))
    (hv : v ∈ Set.Icc ((q : ℝ) * Real.pi - Real.pi / 2) ((q : ℝ) * Real.pi + Real.pi / 2)) :
    Real.sin u * Real.cos v = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ q) *
        (Real.sin (u - (p : ℝ) * Real.pi) * Real.cos (v - (q : ℝ) * Real.pi)) ∧
      0 ≤ Real.sin (u - (p : ℝ) * Real.pi) * Real.cos (v - (q : ℝ) * Real.pi) := by
  refine ⟨?_, mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2]))
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hv.1]) (by linarith [hv.2]))⟩
  conv_lhs =>
    rw [show u = (u - (p : ℝ) * Real.pi) + (p : ℝ) * Real.pi by ring,
      show v = (v - (q : ℝ) * Real.pi) + (q : ℝ) * Real.pi by ring]
  rw [Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
  ring

private lemma sin_mul_cos_nonneg_of_even_sub {p q : ℤ} {u v : ℝ} (h : Even (q - p))
    (hu : u ∈ Set.Icc ((p : ℝ) * Real.pi) (((p : ℝ) + 1) * Real.pi))
    (hv : v ∈ Set.Icc ((q : ℝ) * Real.pi - Real.pi / 2) ((q : ℝ) * Real.pi + Real.pi / 2)) :
    0 ≤ Real.sin u * Real.cos v := by
  obtain ⟨heq, hnn⟩ := sin_mul_cos_shifted p q hu hv
  rw [heq, neg_one_zpow_mul_even h, one_mul]
  exact hnn

private lemma sin_mul_cos_nonpos_of_succ {p : ℤ} {u v : ℝ}
    (hu : u ∈ Set.Icc ((p : ℝ) * Real.pi) (((p : ℝ) + 1) * Real.pi))
    (hv : v ∈ Set.Icc (((p : ℝ) + 1) * Real.pi - Real.pi / 2)
      (((p : ℝ) + 1) * Real.pi + Real.pi / 2)) :
    Real.sin u * Real.cos v ≤ 0 := by
  have hp1 : ((p + 1 : ℤ) : ℝ) * Real.pi = ((p : ℝ) + 1) * Real.pi := by push_cast; ring
  have hv' : v ∈ Set.Icc (((p + 1 : ℤ) : ℝ) * Real.pi - Real.pi / 2)
      (((p + 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2) := by rwa [hp1]
  obtain ⟨heq, hnn⟩ := sin_mul_cos_shifted p (p + 1) hu hv'
  rw [heq, neg_one_zpow_mul_succ p]
  linarith

private lemma sin_mul_sin_nonneg_of_same {p : ℤ} {u v : ℝ}
    (hu : u ∈ Set.Icc ((p : ℝ) * Real.pi) (((p : ℝ) + 1) * Real.pi))
    (hv : v ∈ Set.Icc ((p : ℝ) * Real.pi) (((p : ℝ) + 1) * Real.pi)) :
    0 ≤ Real.sin u * Real.sin v := by
  rw [← Real.cos_sub_pi_div_two v]
  exact sin_mul_cos_nonneg_of_even_sub (p := p) (q := p) ⟨0, by omega⟩ hu
    ⟨sub_le_sub_right hv.1 _, (sub_le_sub_right hv.2 _).trans_eq (by ring)⟩

private lemma sin_mul_sin_nonpos_of_succ {p : ℤ} {u v : ℝ}
    (hu : u ∈ Set.Icc ((p : ℝ) * Real.pi) (((p : ℝ) + 1) * Real.pi))
    (hv : v ∈ Set.Icc (((p : ℝ) + 1) * Real.pi) (((p : ℝ) + 2) * Real.pi)) :
    Real.sin u * Real.sin v ≤ 0 := by
  rw [← Real.cos_sub_pi_div_two v]
  exact sin_mul_cos_nonpos_of_succ hu
    ⟨sub_le_sub_right hv.1 _, (sub_le_sub_right hv.2 _).trans_eq (by ring)⟩

private lemma mul_mem_Icc_of_div {c a b D₁ D₂ x : ℝ} (A B : ℝ) (hc : 0 ≤ c)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hx : x ∈ Set.Icc (a / D₁) (b / D₂))
    (hA : A * D₁ ≤ c * a) (hB : c * b ≤ B * D₂) : c * x ∈ Set.Icc A B := by
  refine ⟨?_, ?_⟩
  · calc
      A ≤ c * a / D₁ := (le_div_iff₀ hD₁).mpr hA
      _ = c * (a / D₁) := (mul_div_assoc' c a D₁).symm
      _ ≤ c * x := mul_le_mul_of_nonneg_left hx.1 hc
  · calc
      c * x ≤ c * (b / D₂) := mul_le_mul_of_nonneg_left hx.2 hc
      _ = c * b / D₂ := mul_div_assoc' c b D₂
      _ ≤ B := (div_le_iff₀ hD₂).mpr hB

private lemma sinPowDiff_nonneg_of_div {n K : ℕ} (hn : Odd n) (hK1 : (0 : ℝ) < (K : ℝ) - 1)
    {a b D₁ D₂ x : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hx : x ∈ Set.Icc (a / D₁) (b / D₂))
    {p q : ℤ} (hpq : Even (q - p))
    (hu₁ : (p : ℝ) * Real.pi * D₁ ≤ ((K : ℝ) - 1) / 2 * a)
    (hu₂ : ((K : ℝ) - 1) / 2 * b ≤ ((p : ℝ) + 1) * Real.pi * D₂)
    (hv₁ : ((q : ℝ) * Real.pi - Real.pi / 2) * D₁ ≤ ((K : ℝ) + 1) / 2 * a)
    (hv₂ : ((K : ℝ) + 1) / 2 * b ≤ ((q : ℝ) * Real.pi + Real.pi / 2) * D₂) :
    0 ≤ sinPowDiff n K x := by
  rw [sinPowDiff_def]; refine odd_pow_sub_nonneg hn ?_
  rw [Real.sin_sub_sin, show ((K : ℝ) * x - x) / 2 = (((K : ℝ) - 1) / 2) * x by ring,
    show ((K : ℝ) * x + x) / 2 = (((K : ℝ) + 1) / 2) * x by ring, mul_assoc]
  exact mul_nonneg zero_le_two (sin_mul_cos_nonneg_of_even_sub hpq
    (mul_mem_Icc_of_div _ _ (by positivity) hD₁ hD₂ hx hu₁ hu₂)
    (mul_mem_Icc_of_div _ _ (by positivity) hD₁ hD₂ hx hv₁ hv₂))

private lemma sinPowDiff_nonpos_of_div {n K : ℕ} (hn : Odd n) (hK1 : (0 : ℝ) < (K : ℝ) - 1)
    {a b D₁ D₂ x : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hx : x ∈ Set.Icc (a / D₁) (b / D₂))
    (p : ℤ) (hu₁ : (p : ℝ) * Real.pi * D₁ ≤ ((K : ℝ) - 1) / 2 * a)
    (hu₂ : ((K : ℝ) - 1) / 2 * b ≤ ((p : ℝ) + 1) * Real.pi * D₂)
    (hv₁ : (((p : ℝ) + 1) * Real.pi - Real.pi / 2) * D₁ ≤ ((K : ℝ) + 1) / 2 * a)
    (hv₂ : ((K : ℝ) + 1) / 2 * b ≤ (((p : ℝ) + 1) * Real.pi + Real.pi / 2) * D₂) :
    sinPowDiff n K x ≤ 0 := by
  rw [sinPowDiff_def]; refine odd_pow_sub_nonpos hn ?_
  rw [Real.sin_sub_sin, show ((K : ℝ) * x - x) / 2 = (((K : ℝ) - 1) / 2) * x by ring,
    show ((K : ℝ) * x + x) / 2 = (((K : ℝ) + 1) / 2) * x by ring, mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (sin_mul_cos_nonpos_of_succ
    (mul_mem_Icc_of_div _ _ (by positivity) hD₁ hD₂ hx hu₁ hu₂)
    (mul_mem_Icc_of_div _ _ (by positivity) hD₁ hD₂ hx hv₁ hv₂))

private lemma cosPowDiff_nonpos_of_div {n K : ℕ} (hn : Odd n) (hK1 : (0 : ℝ) < (K : ℝ) - 1)
    {a b D₁ D₂ x : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hx : x ∈ Set.Icc (a / D₁) (b / D₂))
    (p : ℤ) (hu₁ : (p : ℝ) * Real.pi * D₁ ≤ ((K : ℝ) - 1) / 2 * a)
    (hu₂ : ((K : ℝ) - 1) / 2 * b ≤ ((p : ℝ) + 1) * Real.pi * D₂)
    (hv₁ : (p : ℝ) * Real.pi * D₁ ≤ ((K : ℝ) + 1) / 2 * a)
    (hv₂ : ((K : ℝ) + 1) / 2 * b ≤ ((p : ℝ) + 1) * Real.pi * D₂) :
    cosPowDiff n K x ≤ 0 := by
  rw [cosPowDiff_def]; refine odd_pow_sub_nonpos hn ?_
  rw [Real.cos_sub_cos, show ((K : ℝ) * x - x) / 2 = (((K : ℝ) - 1) / 2) * x by ring,
    show ((K : ℝ) * x + x) / 2 = (((K : ℝ) + 1) / 2) * x by ring]
  linarith [sin_mul_sin_nonneg_of_same
    (mul_mem_Icc_of_div _ _ (by positivity) hD₁ hD₂ hx hu₁ hu₂)
    (mul_mem_Icc_of_div _ _ (by positivity) hD₁ hD₂ hx hv₁ hv₂)]

private lemma cosPowDiff_nonneg_of_div {n K : ℕ} (hn : Odd n) (hK1 : (0 : ℝ) < (K : ℝ) - 1)
    {a b D₁ D₂ x : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hx : x ∈ Set.Icc (a / D₁) (b / D₂))
    (p : ℤ) (hu₁ : (p : ℝ) * Real.pi * D₁ ≤ ((K : ℝ) - 1) / 2 * a)
    (hu₂ : ((K : ℝ) - 1) / 2 * b ≤ ((p : ℝ) + 1) * Real.pi * D₂)
    (hv₁ : ((p : ℝ) + 1) * Real.pi * D₁ ≤ ((K : ℝ) + 1) / 2 * a)
    (hv₂ : ((K : ℝ) + 1) / 2 * b ≤ ((p : ℝ) + 2) * Real.pi * D₂) :
    0 ≤ cosPowDiff n K x := by
  rw [cosPowDiff_def]; refine odd_pow_sub_nonneg hn ?_
  rw [Real.cos_sub_cos, show ((K : ℝ) * x - x) / 2 = (((K : ℝ) - 1) / 2) * x by ring,
    show ((K : ℝ) * x + x) / 2 = (((K : ℝ) + 1) / 2) * x by ring]
  linarith [sin_mul_sin_nonpos_of_succ
    (mul_mem_Icc_of_div _ _ (by positivity) hD₁ hD₂ hx hu₁ hu₂)
    (mul_mem_Icc_of_div _ _ (by positivity) hD₁ hD₂ hx hv₁ hv₂)]

private lemma abs_sub_div_le_div {A B C D : ℝ} (hD : 0 < D)
    (h1 : -C ≤ A * D - B) (h2 : A * D - B ≤ C) : |A - B / D| ≤ C / D := by
  have heq : A - B / D = (A * D - B) / D := by field_simp [hD.ne']
  rw [heq, abs_div, abs_of_pos hD]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨h1, h2⟩) hD.le

private lemma abs_div_sub_half_le_div {B P C D : ℝ} (hD : 0 < D)
    (h1 : -(2 * C) ≤ 2 * B - P * D) (h2 : 2 * B - P * D ≤ 2 * C) :
    |B / D - P / 2| ≤ C / D := by
  have h2D : 0 < 2 * D := mul_pos two_pos hD
  have heq : B / D - P / 2 = (2 * B - P * D) / (2 * D) := by field_simp [hD.ne']
  have hC : C / D = 2 * C / (2 * D) := by field_simp [hD.ne']
  rw [heq, hC, abs_div, abs_of_pos h2D]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨h1, h2⟩) h2D.le

private lemma zero_interval_tail_bound {k : ℕ} (hk1 : (0 : ℝ) < (k : ℝ) - 1)
    {ρ m p₁ pN : ℝ} {N : ℤ} (hp₁ : p₁ = 0)
    (hpN : pN = m * (N : ℝ) * Real.pi / ((k : ℝ) - 1))
    (h1 : ρ * ((k : ℝ) - 1) - m ≤ m * (N : ℝ)) (h2 : m * (N : ℝ) ≤ ρ * ((k : ℝ) - 1)) :
    2 * |p₁ - 0| + 2 * |ρ * Real.pi - pN| ≤ 2 * m * Real.pi / ((k : ℝ) - 1) := by
  have htail : |ρ * Real.pi - pN| ≤ m * Real.pi / ((k : ℝ) - 1) := by
    rw [hpN]
    exact abs_sub_div_le_div hk1 (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [hp₁, sub_self, abs_zero, mul_zero, zero_add]
  exact (mul_le_mul_of_nonneg_left htail zero_le_two).trans_eq (by ring)

private lemma half_interval_tail_bound {k K : ℕ} (hK : (K : ℝ) = 2 * (k : ℝ))
    (hK2 : (0 : ℝ) < (K : ℝ) + 1) {ρ s p₁ pN : ℝ} {c γ : ℤ}
    (hp₁ : p₁ = (2 * (c : ℝ) - s) * Real.pi / ((K : ℝ) + 1))
    (hpN : pN = (2 * (γ : ℝ) - s) * Real.pi / ((K : ℝ) + 1))
    (hc1 : ((K : ℝ) + 1 + 2 * s) / 4 ≤ (c : ℝ))
    (hc2 : (c : ℝ) ≤ ((K : ℝ) + 1 + 2 * s) / 4 + 1)
    (hγ1 : (ρ * ((K : ℝ) + 1) + s) / 2 - 1 ≤ (γ : ℝ))
    (hγ2 : (γ : ℝ) ≤ (ρ * ((K : ℝ) + 1) + s) / 2) :
    2 * |p₁ - Real.pi / 2| + 2 * |ρ * Real.pi - pN| ≤ 8 * Real.pi / (2 * (k : ℝ) + 1) := by
  have hleft : |p₁ - Real.pi / 2| ≤ 2 * Real.pi / ((K : ℝ) + 1) := by
    rw [hp₁]
    exact abs_div_sub_half_le_div hK2 (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hright : |ρ * Real.pi - pN| ≤ 2 * Real.pi / ((K : ℝ) + 1) := by
    rw [hpN]
    exact abs_sub_div_le_div hK2 (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  calc
    2 * |p₁ - Real.pi / 2| + 2 * |ρ * Real.pi - pN|
      ≤ 2 * (2 * Real.pi / ((K : ℝ) + 1)) + 2 * (2 * Real.pi / ((K : ℝ) + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hleft zero_le_two)
          (mul_le_mul_of_nonneg_left hright zero_le_two)
    _ = 8 * Real.pi / (2 * (k : ℝ) + 1) := by rw [hK]; ring

/-! ### Abstract interval-splitting, sum-interchange, and limit helpers -/

private lemma integral_abs_block_pos_neg {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hpos : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hneg : ∀ x ∈ Set.Icc b c, f x ≤ 0) :
    (∫ x in a..c, |f x|) = (∫ x in a..b, f x) - ∫ x in b..c, f x := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.abs.intervalIntegrable (μ := volume) a b)
    (hf.abs.intervalIntegrable (μ := volume) b c)
  have h1 : (∫ x in a..b, |f x|) = ∫ x in a..b, f x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx; exact abs_of_nonneg (hpos x hx)
  have h2 : (∫ x in b..c, |f x|) = -∫ x in b..c, f x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hbc] at hx; exact abs_of_nonpos (hneg x hx)
  linarith

private lemma sum_Icc_int_integral_adjacent {g : ℝ → ℝ} (hg : Continuous g) (p : ℤ → ℝ)
    {N : ℤ} (hN : 0 ≤ N) :
    (∑ l ∈ Finset.Icc (1 : ℤ) N, ∫ x in p l..p (l + 1), g x) =
      ∫ x in p 1..p (N + 1), g x := by
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hN
  clear hN
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc (1 : ℤ) ((M + 1 : ℕ) : ℤ) =
        insert ((M : ℤ) + 1) (Finset.Icc (1 : ℤ) (M : ℤ)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hnotmem : (M : ℤ) + 1 ∉ Finset.Icc (1 : ℤ) (M : ℤ) := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih, add_comm]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (p 1) (p ((M : ℤ) + 1)))
      (hg.intervalIntegrable (μ := volume) (p ((M : ℤ) + 1)) (p ((M : ℤ) + 1 + 1)))
    simpa only [Nat.cast_add, Nat.cast_one] using hadj

private lemma abs_integral_sub_middle_le {f : ℝ → ℝ} (hf : Continuous f)
    (hbound : ∀ x, |f x| ≤ 2) (L R a b : ℝ) :
    |(∫ x in L..R, |f x|) - (∫ x in a..b, |f x|)| ≤ 2 * |a - L| + 2 * |R - b| := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.abs.intervalIntegrable (μ := volume) L a)
    (hf.abs.intervalIntegrable (μ := volume) a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.abs.intervalIntegrable (μ := volume) L b)
    (hf.abs.intervalIntegrable (μ := volume) b R)
  have hdiff : (∫ x in L..R, |f x|) - (∫ x in a..b, |f x|) =
      (∫ x in L..a, |f x|) + ∫ x in b..R, |f x| := by linarith
  have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := L) (b := a) (C := 2)
    (f := fun x ↦ |f x|) fun x _ ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hbound x
  have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := R) (C := 2)
    (f := fun x ↦ |f x|) fun x _ ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hbound x
  rw [Real.norm_eq_abs] at hb1 hb2
  rw [hdiff]
  exact (abs_add_le _ _).trans (add_le_add hb1 hb2)

private lemma integral_sum_finset {S : Finset ℕ} {g : ℕ → ℝ → ℝ}
    (hg : ∀ m ∈ S, Continuous (g m)) (u v : ℝ) :
    (∫ x in u..v, ∑ m ∈ S, g m x) = ∑ m ∈ S, ∫ x in u..v, g m x := by
  have hboth : IntervalIntegrable (fun x ↦ ∑ m ∈ S, g m x) volume u v ∧
      (∫ x in u..v, ∑ m ∈ S, g m x) = ∑ m ∈ S, ∫ x in u..v, g m x := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_int : IntervalIntegrable (g a) volume u v :=
        (hg a (Finset.mem_insert_self a s)).intervalIntegrable u v
      obtain ⟨hs_int, hs_eq⟩ := ih fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [intervalIntegral.integral_add ha_int hs_int, hs_eq]⟩
  exact hboth.2

private lemma sum_integral_sub_eq_comb {f : ℝ → ℝ} {S : Finset ℕ} {T : Finset ℤ}
    {C : ℝ} {w : ℕ → ℝ} {h : ℕ → ℝ → ℝ} (hh : ∀ m ∈ S, Continuous (h m))
    (hf : ∀ x, f x = C * ∑ m ∈ S, w m * h m x) (a₁ b₁ a₂ b₂ : ℤ → ℝ) :
    (∑ l ∈ T, ((∫ x in a₁ l..b₁ l, f x) - ∫ x in a₂ l..b₂ l, f x)) =
      C * ∑ m ∈ S, w m *
        ∑ l ∈ T, ((∫ x in a₁ l..b₁ l, h m x) - ∫ x in a₂ l..b₂ l, h m x) := by
  have hint_eq : ∀ u v : ℝ, (∫ x in u..v, f x) =
      C * ∑ m ∈ S, w m * ∫ x in u..v, h m x := by
    intro u v
    have hcongr : (∫ x in u..v, f x) = ∫ x in u..v, C * ∑ m ∈ S, w m * h m x :=
      intervalIntegral.integral_congr fun x _ ↦ hf x
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_sum_finset (fun m hm ↦ (hh m hm).const_mul (w m)) u v]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
  calc
    (∑ l ∈ T, ((∫ x in a₁ l..b₁ l, f x) - ∫ x in a₂ l..b₂ l, f x))
      = ∑ l ∈ T, (C * ∑ m ∈ S, w m * (∫ x in a₁ l..b₁ l, h m x) -
          C * ∑ m ∈ S, w m * ∫ x in a₂ l..b₂ l, h m x) :=
        Finset.sum_congr rfl fun l _ ↦ by rw [hint_eq, hint_eq]
    _ = C * ∑ l ∈ T, ∑ m ∈ S, w m *
          ((∫ x in a₁ l..b₁ l, h m x) - ∫ x in a₂ l..b₂ l, h m x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = C * ∑ m ∈ S, w m *
          ∑ l ∈ T, ((∫ x in a₁ l..b₁ l, h m x) - ∫ x in a₂ l..b₂ l, h m x) := by
        rw [Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm

private lemma abs_area_sub_comb_pos_neg_le {f : ℝ → ℝ} (hf : Continuous f)
    (hbound : ∀ x, |f x| ≤ 2) {S : Finset ℕ} {C : ℝ} {w : ℕ → ℝ} {h : ℕ → ℝ → ℝ}
    (hh : ∀ m ∈ S, Continuous (h m)) (hexp : ∀ x, f x = C * ∑ m ∈ S, w m * h m x)
    {L R : ℝ} {N : ℤ} (hN : 0 ≤ N) {p q p' : ℤ → ℝ}
    (hp' : ∀ l ∈ Finset.Icc (1 : ℤ) N, p' l = p (l + 1))
    (hpq : ∀ l ∈ Finset.Icc (1 : ℤ) N, p l ≤ q l)
    (hqp : ∀ l ∈ Finset.Icc (1 : ℤ) N, q l ≤ p (l + 1))
    (hpos : ∀ l ∈ Finset.Icc (1 : ℤ) N, ∀ x ∈ Set.Icc (p l) (q l), 0 ≤ f x)
    (hneg : ∀ l ∈ Finset.Icc (1 : ℤ) N, ∀ x ∈ Set.Icc (q l) (p (l + 1)), f x ≤ 0) :
    |(∫ x in L..R, |f x|) -
        C * ∑ m ∈ S, w m *
          ∑ l ∈ Finset.Icc (1 : ℤ) N,
            ((∫ x in p l..q l, h m x) - ∫ x in q l..p' l, h m x)| ≤
      2 * |p 1 - L| + 2 * |R - p (N + 1)| := by
  rw [← sum_integral_sub_eq_comb hh hexp p q q p']
  have hsum : (∑ l ∈ Finset.Icc (1 : ℤ) N, ((∫ x in p l..q l, f x) - ∫ x in q l..p' l, f x)) =
      ∫ x in p 1..p (N + 1), |f x| := by
    rw [← sum_Icc_int_integral_adjacent hf.abs p hN]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hp' l hl]
    exact (integral_abs_block_pos_neg hf (hpq l hl) (hqp l hl) (hpos l hl) (hneg l hl)).symm
  rw [hsum]
  exact abs_integral_sub_middle_le hf hbound L R (p 1) (p (N + 1))

private lemma abs_area_sub_comb_neg_pos_le {f : ℝ → ℝ} (hf : Continuous f)
    (hbound : ∀ x, |f x| ≤ 2) {S : Finset ℕ} {C : ℝ} {w : ℕ → ℝ} {h : ℕ → ℝ → ℝ}
    (hh : ∀ m ∈ S, Continuous (h m)) (hexp : ∀ x, f x = C * ∑ m ∈ S, w m * h m x)
    {L R : ℝ} {N : ℤ} (hN : 0 ≤ N) {p q p' : ℤ → ℝ}
    (hp' : ∀ l ∈ Finset.Icc (1 : ℤ) N, p' l = p (l + 1))
    (hpq : ∀ l ∈ Finset.Icc (1 : ℤ) N, p l ≤ q l)
    (hqp : ∀ l ∈ Finset.Icc (1 : ℤ) N, q l ≤ p (l + 1))
    (hneg : ∀ l ∈ Finset.Icc (1 : ℤ) N, ∀ x ∈ Set.Icc (p l) (q l), f x ≤ 0)
    (hpos : ∀ l ∈ Finset.Icc (1 : ℤ) N, ∀ x ∈ Set.Icc (q l) (p (l + 1)), 0 ≤ f x) :
    |(∫ x in L..R, |f x|) -
        C * ∑ m ∈ S, w m *
          ∑ l ∈ Finset.Icc (1 : ℤ) N,
            ((∫ x in q l..p' l, h m x) - ∫ x in p l..q l, h m x)| ≤
      2 * |p 1 - L| + 2 * |R - p (N + 1)| := by
  have hmain := abs_area_sub_comb_pos_neg_le (f := fun x ↦ -f x) hf.neg
    (fun x ↦ by rw [abs_neg]; exact hbound x) hh (C := -C) (w := w)
    (fun x ↦ by rw [hexp x]; ring) hN hp' hpq hqp
    (fun l hl x hx ↦ neg_nonneg.mpr (hneg l hl x hx))
    (fun l hl x hx ↦ neg_nonpos.mpr (hpos l hl x hx)) (L := L) (R := R)
  have heq : (-C) * ∑ m ∈ S, w m *
        ∑ l ∈ Finset.Icc (1 : ℤ) N,
          ((∫ x in p l..q l, h m x) - ∫ x in q l..p' l, h m x) =
      C * ∑ m ∈ S, w m *
        ∑ l ∈ Finset.Icc (1 : ℤ) N,
          ((∫ x in q l..p' l, h m x) - ∫ x in p l..q l, h m x) := by
    rw [neg_mul, neg_mul_eq_mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [neg_mul_eq_mul_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simpa only [abs_neg, heq] using hmain

private lemma tendsto_const_div_linear_atTop (A : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ A / (a * (k : ℝ) + b)) Filter.atTop (𝓝 0) := by
  have hlin : Filter.Tendsto (fun k : ℕ ↦ a * (k : ℝ) + b) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hinv : Filter.Tendsto (fun k : ℕ ↦ (a * (k : ℝ) + b)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlin
  simpa only [mul_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := A)).mul hinv

private lemma tendsto_zero_of_eventually_abs_le {d B : ℕ → ℝ}
    (hle : ∀ᶠ k in Filter.atTop, |d k| ≤ B k)
    (hB : Filter.Tendsto B Filter.atTop (𝓝 0)) :
    Filter.Tendsto d Filter.atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hB.neg) hB
    (hle.mono fun _ hk ↦ (abs_le.mp hk).1) (hle.mono fun _ hk ↦ (abs_le.mp hk).2)

/-! ### Zero-splitting decompositions on `[0, ρπ]` for `ρ ∈ (0, 1 / 2]` -/

/-- Asymptotic zero-splitting decomposition of `sinAreaSeq n k ρ` on `[0, ρπ]` for odd `n` and
`ρ ∈ (0, 1 / 2]`. -/
theorem tendsto_sinAreaSeq_sub_sum_odd {n : ℕ} (hn : Odd n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦
      sinAreaSeq n k ρ -
        (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              ∑ l ∈ Finset.Icc (1 : ℤ) ⌊ρ * ((k : ℝ) - 1) / 2⌋,
                ((∫ x in (2 * ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
                      ((2 * (l : ℝ) - 1) * Real.pi / ((k : ℝ) + 1)),
                    sinHarmDiff (n - 2 * m) k x) -
                  ∫ x in ((2 * (l : ℝ) - 1) * Real.pi / ((k : ℝ) + 1))..
                      (2 * (l : ℝ) * Real.pi / ((k : ℝ) - 1)),
                    sinHarmDiff (n - 2 * m) k x))
      Filter.atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_abs_le ?_
    (by simpa only [one_mul, ← sub_eq_add_neg] using
      tendsto_const_div_linear_atTop (4 * Real.pi) one_pos (-1))
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set α : ℤ := ⌊ρ * ((k : ℝ) - 1) / 2⌋
  have hα_nonneg : 0 ≤ α := Int.floor_nonneg.mpr (by have := hρ.1; positivity)
  have hα_le : (α : ℝ) ≤ ρ * ((k : ℝ) - 1) / 2 := Int.floor_le _
  have h4α : 4 * (α : ℝ) ≤ (k : ℝ) - 1 := by nlinarith [hρ.2]
  let p : ℤ → ℝ := fun l ↦ 2 * ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1)
  let q : ℤ → ℝ := fun l ↦ (2 * (l : ℝ) - 1) * Real.pi / ((k : ℝ) + 1)
  let p' : ℤ → ℝ := fun l ↦ 2 * (l : ℝ) * Real.pi / ((k : ℝ) - 1)
  rw [sinAreaSeq_def]
  refine (abs_area_sub_comb_pos_neg_le (continuous_sinPowDiff n k)
    (abs_sinPowDiff_le_two n k) (fun m _ ↦ continuous_sinHarmDiff (n - 2 * m) k)
    (sinPowDiff_eq_sum_odd hn k) (L := 0) (R := ρ * Real.pi) hα_nonneg
    (p := p) (q := q) (p' := p')
    (fun l _ ↦ by dsimp only [p, p']; push_cast; ring)
    (fun l hl ↦ by
      have hl2 : (l : ℝ) ≤ (α : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
      dsimp only [p, q]; rw [div_le_div_iff₀ hk1 hk2]; nlinarith [Real.pi_pos])
    (fun l hl ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      dsimp only [p, q]; push_cast; rw [div_le_div_iff₀ hk2 hk1]; nlinarith [Real.pi_pos])
    (fun l hl x hx ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hl2 : (l : ℝ) ≤ (α : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
      dsimp only [p, q] at hx
      exact sinPowDiff_nonneg_of_div hn hk1 hk1 hk2 hx (p := l - 1) (q := l - 1) ⟨0, by omega⟩
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos]))
    (fun l hl x hx ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hl2 : (l : ℝ) ≤ (α : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
      dsimp only [p, q] at hx
      exact sinPowDiff_nonpos_of_div hn hk1 hk2 hk1 hx (l - 1)
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos]))).trans ?_
  exact (zero_interval_tail_bound hk1 (m := 2) (N := α) (by dsimp only [p]; norm_num)
    (by dsimp only [p]; push_cast; ring)
    (by linarith [Int.sub_one_lt_floor (ρ * ((k : ℝ) - 1) / 2)]) (by linarith)).trans_eq (by ring)

/-- Asymptotic zero-splitting decomposition of `cosAreaSeq n k ρ` on `[0, ρπ]` for odd `n` and
`ρ ∈ (0, 1 / 2]`. -/
theorem tendsto_cosAreaSeq_sub_sum_odd {n : ℕ} (hn : Odd n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦
      cosAreaSeq n k ρ -
        1 / (2 : ℝ) ^ (n - 1) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (n.choose m : ℝ) *
              ∑ l ∈ Finset.Icc (1 : ℤ) ⌊ρ * ((k : ℝ) - 1) / 2⌋,
                ((∫ x in (2 * (l : ℝ) * Real.pi / ((k : ℝ) + 1))..
                      (2 * (l : ℝ) * Real.pi / ((k : ℝ) - 1)),
                    cosHarmDiff (n - 2 * m) k x) -
                  ∫ x in (2 * ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
                      (2 * (l : ℝ) * Real.pi / ((k : ℝ) + 1)),
                    cosHarmDiff (n - 2 * m) k x))
      Filter.atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_abs_le ?_
    (by simpa only [one_mul, ← sub_eq_add_neg] using
      tendsto_const_div_linear_atTop (4 * Real.pi) one_pos (-1))
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set α : ℤ := ⌊ρ * ((k : ℝ) - 1) / 2⌋
  have hα_nonneg : 0 ≤ α := Int.floor_nonneg.mpr (by have := hρ.1; positivity)
  have hα_le : (α : ℝ) ≤ ρ * ((k : ℝ) - 1) / 2 := Int.floor_le _
  have h4α : 4 * (α : ℝ) ≤ (k : ℝ) - 1 := by nlinarith [hρ.2]
  let p : ℤ → ℝ := fun l ↦ 2 * ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1)
  let q : ℤ → ℝ := fun l ↦ 2 * (l : ℝ) * Real.pi / ((k : ℝ) + 1)
  let p' : ℤ → ℝ := fun l ↦ 2 * (l : ℝ) * Real.pi / ((k : ℝ) - 1)
  rw [cosAreaSeq_def]
  refine (abs_area_sub_comb_neg_pos_le (continuous_cosPowDiff n k)
    (abs_cosPowDiff_le_two n k) (fun m _ ↦ continuous_cosHarmDiff (n - 2 * m) k)
    (cosPowDiff_eq_sum_odd hn k) (L := 0) (R := ρ * Real.pi) hα_nonneg
    (p := p) (q := q) (p' := p')
    (fun l _ ↦ by dsimp only [p, p']; push_cast; ring)
    (fun l hl ↦ by
      have hl2 : (l : ℝ) ≤ (α : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
      dsimp only [p, q]; rw [div_le_div_iff₀ hk1 hk2]; nlinarith [Real.pi_pos])
    (fun l hl ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      dsimp only [p, q]; push_cast; rw [div_le_div_iff₀ hk2 hk1]; nlinarith [Real.pi_pos])
    (fun l hl x hx ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hl2 : (l : ℝ) ≤ (α : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
      dsimp only [p, q] at hx
      exact cosPowDiff_nonpos_of_div hn hk1 hk1 hk2 hx (l - 1)
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos]))
    (fun l hl x hx ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hl2 : (l : ℝ) ≤ (α : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
      dsimp only [p, q] at hx
      exact cosPowDiff_nonneg_of_div hn hk1 hk2 hk1 hx (l - 1)
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos]))).trans ?_
  exact (zero_interval_tail_bound hk1 (m := 2) (N := α) (by dsimp only [p]; norm_num)
    (by dsimp only [p]; push_cast; ring)
    (by linarith [Int.sub_one_lt_floor (ρ * ((k : ℝ) - 1) / 2)]) (by linarith)).trans_eq (by ring)

private lemma sin_mul_sin_even_grid {k : ℕ} (hk : 2 ≤ k) {l θ : ℤ}
    (hl : l ∈ Finset.Icc (1 : ℤ) θ) (h2θ : 2 * (θ : ℝ) ≤ (k : ℝ) - 1) :
    (((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1) ≤ (l : ℝ) * Real.pi / ((k : ℝ) + 1)) ∧
      ((l : ℝ) * Real.pi / ((k : ℝ) + 1) ≤
        (((l + 1 : ℤ) : ℝ) - 1) * Real.pi / ((k : ℝ) - 1)) ∧
      (∀ x ∈ Set.Icc (((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))
          ((l : ℝ) * Real.pi / ((k : ℝ) + 1)),
        0 ≤ Real.sin ((k : ℝ) * x - x) * Real.sin ((k : ℝ) * x + x)) ∧
      (∀ x ∈ Set.Icc ((l : ℝ) * Real.pi / ((k : ℝ) + 1))
          ((((l + 1 : ℤ) : ℝ) - 1) * Real.pi / ((k : ℝ) - 1)),
        Real.sin ((k : ℝ) * x - x) * Real.sin ((k : ℝ) * x + x) ≤ 0) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
  have hl2 : (l : ℝ) ≤ (θ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
  refine ⟨by rw [div_le_div_iff₀ hk1 hk2]; nlinarith [Real.pi_pos],
    by push_cast; rw [div_le_div_iff₀ hk2 hk1]; nlinarith [Real.pi_pos], ?_, ?_⟩
  · intro x hx
    rw [show (k : ℝ) * x - x = ((k : ℝ) - 1) * x by ring,
      show (k : ℝ) * x + x = ((k : ℝ) + 1) * x by ring]
    exact sin_mul_sin_nonneg_of_same
      (mul_mem_Icc_of_div (((l - 1 : ℤ) : ℝ) * Real.pi) ((((l - 1 : ℤ) : ℝ) + 1) * Real.pi)
        hk1.le hk1 hk2 hx (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]))
      (mul_mem_Icc_of_div (((l - 1 : ℤ) : ℝ) * Real.pi) ((((l - 1 : ℤ) : ℝ) + 1) * Real.pi)
        hk2.le hk1 hk2 hx (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]))
  · intro x hx
    rw [show (k : ℝ) * x - x = ((k : ℝ) - 1) * x by ring,
      show (k : ℝ) * x + x = ((k : ℝ) + 1) * x by ring]
    exact sin_mul_sin_nonpos_of_succ
      (mul_mem_Icc_of_div (((l - 1 : ℤ) : ℝ) * Real.pi) ((((l - 1 : ℤ) : ℝ) + 1) * Real.pi)
        hk1.le hk2 hk1 hx (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]))
      (mul_mem_Icc_of_div ((((l - 1 : ℤ) : ℝ) + 1) * Real.pi)
        ((((l - 1 : ℤ) : ℝ) + 2) * Real.pi) hk2.le hk2 hk1 hx
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos]))

/-- Asymptotic zero-splitting decomposition of `sinAreaSeq n k ρ` on `[0, ρπ]` for positive
even `n` and `ρ ∈ (0, 1 / 2]`. -/
theorem tendsto_sinAreaSeq_sub_sum_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦
      sinAreaSeq n k ρ -
        (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ (n - 1) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              ∑ l ∈ Finset.Icc (1 : ℤ) ⌊ρ * ((k : ℝ) - 1)⌋,
                ((∫ x in (((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
                      ((l : ℝ) * Real.pi / ((k : ℝ) + 1)),
                    cosHarmDiff (n - 2 * m) k x) -
                  ∫ x in ((l : ℝ) * Real.pi / ((k : ℝ) + 1))..
                      ((l : ℝ) * Real.pi / ((k : ℝ) - 1)),
                    cosHarmDiff (n - 2 * m) k x))
      Filter.atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_abs_le ?_
    (by simpa only [one_mul, ← sub_eq_add_neg] using
      tendsto_const_div_linear_atTop (2 * Real.pi) one_pos (-1))
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set θ : ℤ := ⌊ρ * ((k : ℝ) - 1)⌋
  have hθ_nonneg : 0 ≤ θ := Int.floor_nonneg.mpr (by have := hρ.1; positivity)
  have hθ_le : (θ : ℝ) ≤ ρ * ((k : ℝ) - 1) := Int.floor_le _
  have h2θ : 2 * (θ : ℝ) ≤ (k : ℝ) - 1 := by nlinarith [hρ.2]
  let p : ℤ → ℝ := fun l ↦ ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1)
  let q : ℤ → ℝ := fun l ↦ (l : ℝ) * Real.pi / ((k : ℝ) + 1)
  let p' : ℤ → ℝ := fun l ↦ (l : ℝ) * Real.pi / ((k : ℝ) - 1)
  rw [sinAreaSeq_def]
  refine (abs_area_sub_comb_pos_neg_le (continuous_sinPowDiff n k)
    (abs_sinPowDiff_le_two n k) (fun m _ ↦ continuous_cosHarmDiff (n - 2 * m) k)
    (sinPowDiff_eq_sum_even hn₀ hn k) (L := 0) (R := ρ * Real.pi) hθ_nonneg
    (p := p) (q := q) (p' := p')
    (fun l _ ↦ by dsimp only [p, p']; push_cast; ring)
    (fun l hl ↦ (sin_mul_sin_even_grid hk hl h2θ).1)
    (fun l hl ↦ (sin_mul_sin_even_grid hk hl h2θ).2.1)
    (fun l hl x hx ↦ by
      rw [sinPowDiff_def]; refine even_pow_sub_nonneg hn ?_; rw [sin_sq_sub_sin_sq]
      exact (sin_mul_sin_even_grid hk hl h2θ).2.2.1 x hx)
    (fun l hl x hx ↦ by
      rw [sinPowDiff_def]; refine even_pow_sub_nonpos hn ?_; rw [sin_sq_sub_sin_sq]
      exact (sin_mul_sin_even_grid hk hl h2θ).2.2.2 x hx)).trans ?_
  exact (zero_interval_tail_bound hk1 (m := 1) (N := θ) (by dsimp only [p]; norm_num)
    (by dsimp only [p]; push_cast; ring)
    (by linarith [Int.sub_one_lt_floor (ρ * ((k : ℝ) - 1))]) (by linarith)).trans_eq (by ring)

/-- Asymptotic zero-splitting decomposition of `cosAreaSeq n k ρ` on `[0, ρπ]` for positive
even `n` and `ρ ∈ (0, 1 / 2]`. -/
theorem tendsto_cosAreaSeq_sub_sum_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦
      cosAreaSeq n k ρ -
        1 / (2 : ℝ) ^ (n - 1) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (n.choose m : ℝ) *
              ∑ l ∈ Finset.Icc (1 : ℤ) ⌊ρ * ((k : ℝ) - 1)⌋,
                ((∫ x in ((l : ℝ) * Real.pi / ((k : ℝ) + 1))..
                      ((l : ℝ) * Real.pi / ((k : ℝ) - 1)),
                    cosHarmDiff (n - 2 * m) k x) -
                  ∫ x in (((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
                      ((l : ℝ) * Real.pi / ((k : ℝ) + 1)),
                    cosHarmDiff (n - 2 * m) k x))
      Filter.atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_abs_le ?_
    (by simpa only [one_mul, ← sub_eq_add_neg] using
      tendsto_const_div_linear_atTop (2 * Real.pi) one_pos (-1))
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set θ : ℤ := ⌊ρ * ((k : ℝ) - 1)⌋
  have hθ_nonneg : 0 ≤ θ := Int.floor_nonneg.mpr (by have := hρ.1; positivity)
  have hθ_le : (θ : ℝ) ≤ ρ * ((k : ℝ) - 1) := Int.floor_le _
  have h2θ : 2 * (θ : ℝ) ≤ (k : ℝ) - 1 := by nlinarith [hρ.2]
  let p : ℤ → ℝ := fun l ↦ ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1)
  let q : ℤ → ℝ := fun l ↦ (l : ℝ) * Real.pi / ((k : ℝ) + 1)
  let p' : ℤ → ℝ := fun l ↦ (l : ℝ) * Real.pi / ((k : ℝ) - 1)
  rw [cosAreaSeq_def]
  refine (abs_area_sub_comb_neg_pos_le (continuous_cosPowDiff n k)
    (abs_cosPowDiff_le_two n k) (fun m _ ↦ continuous_cosHarmDiff (n - 2 * m) k)
    (cosPowDiff_eq_sum_even hn₀ hn k) (L := 0) (R := ρ * Real.pi) hθ_nonneg
    (p := p) (q := q) (p' := p')
    (fun l _ ↦ by dsimp only [p, p']; push_cast; ring)
    (fun l hl ↦ (sin_mul_sin_even_grid hk hl h2θ).1)
    (fun l hl ↦ (sin_mul_sin_even_grid hk hl h2θ).2.1)
    (fun l hl x hx ↦ by
      rw [cosPowDiff_def]; refine even_pow_sub_nonpos hn ?_; rw [cos_sq_sub_cos_sq]
      linarith [(sin_mul_sin_even_grid hk hl h2θ).2.2.1 x hx])
    (fun l hl x hx ↦ by
      rw [cosPowDiff_def]; refine even_pow_sub_nonneg hn ?_; rw [cos_sq_sub_cos_sq]
      linarith [(sin_mul_sin_even_grid hk hl h2θ).2.2.2 x hx])).trans ?_
  exact (zero_interval_tail_bound hk1 (m := 1) (N := θ) (by dsimp only [p]; norm_num)
    (by dsimp only [p]; push_cast; ring)
    (by linarith [Int.sub_one_lt_floor (ρ * ((k : ℝ) - 1))]) (by linarith)).trans_eq (by ring)

/-! ### Zero-splitting decompositions on `[π / 2, ρπ]` for `ρ ∈ (1 / 2, 1]` and even frequency -/

/-- Asymptotic zero-splitting decomposition of `sinHalfAreaSeq n (2 * k) ρ` on `[π / 2, ρπ]` for
odd `n`, even frequency `2 * k`, and `ρ ∈ (1 / 2, 1]`. -/
theorem tendsto_sinHalfAreaSeq_even_sub_sum_odd {n : ℕ} (hn : Odd n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    Filter.Tendsto (fun k : ℕ ↦
      let K : ℕ := 2 * k
      let c : ℤ := ⌈((K : ℝ) + 3) / 4⌉
      sinHalfAreaSeq n K ρ -
        (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              ∑ l ∈ Finset.Icc (1 : ℤ) (⌊(ρ * ((K : ℝ) + 1) + 1) / 2⌋ - c),
                ((∫ x in (((2 * l + 2 * c - 3 : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1))..
                      (((2 * l + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1)),
                    sinHarmDiff (n - 2 * m) K x) -
                  ∫ x in (((2 * l + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1))..
                      (((2 * l + 2 * c - 1 : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1)),
                    sinHarmDiff (n - 2 * m) K x))
      Filter.atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_abs_le ?_
    (tendsto_const_div_linear_atTop (8 * Real.pi) two_pos 1)
  have h2ρ : 0 < 2 * ρ - 1 := by linarith [hρ.1]
  have hev_big : ∀ᶠ k : ℕ in Filter.atTop, 5 / (2 * ρ - 1) + 1 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Filter.eventually_ge_atTop 1, hev_big] with k hk hk_big
  dsimp only
  set K : ℕ := 2 * k
  have hK_eq : (K : ℝ) = 2 * (k : ℝ) := by simp [K]
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hK2 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  set c : ℤ := ⌈((K : ℝ) + 3) / 4⌉
  set α : ℤ := ⌊(ρ * ((K : ℝ) + 1) + 1) / 2⌋
  have hc_ge : ((K : ℝ) + 3) / 4 ≤ (c : ℝ) := Int.le_ceil _
  have hc_lt : (c : ℝ) < ((K : ℝ) + 3) / 4 + 1 := Int.ceil_lt_add_one _
  have h4c : (K : ℝ) + 4 ≤ 4 * (c : ℝ) := by
    have h1 : 2 * (k : ℤ) + 3 ≤ 4 * c := by
      exact_mod_cast (show (2 * (k : ℝ) + 3) ≤ 4 * (c : ℝ) by linarith)
    rw [hK_eq]; exact_mod_cast (show 2 * (k : ℤ) + 4 ≤ 4 * c by omega)
  have hα_le : (α : ℝ) ≤ (ρ * ((K : ℝ) + 1) + 1) / 2 := Int.floor_le _
  have hα_gt : (ρ * ((K : ℝ) + 1) + 1) / 2 - 1 < (α : ℝ) := Int.sub_one_lt_floor _
  have hα_upper_int : α ≤ (k : ℤ) + 1 := by
    have hlt : α < (k : ℤ) + 2 := by
      exact_mod_cast (show (α : ℝ) < ((k + 2 : ℤ) : ℝ) by push_cast; nlinarith [hρ.2])
    omega
  have hN_nonneg : 0 ≤ α - c := by
    have h5 : 5 ≤ (2 * ρ - 1) * (k : ℝ) := by
      have := (div_le_iff₀ h2ρ).mp (by linarith : 5 / (2 * ρ - 1) ≤ (k : ℝ)); linarith
    have hlt : c < α := by
      exact_mod_cast sub_pos.mp (show (0 : ℝ) < (α : ℝ) - (c : ℝ) by nlinarith [hρ.1])
    omega
  let p : ℤ → ℝ := fun l ↦ ((2 * l + 2 * c - 3 : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1)
  let q : ℤ → ℝ := fun l ↦ ((2 * l + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1)
  let p' : ℤ → ℝ := fun l ↦ ((2 * l + 2 * c - 1 : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1)
  rw [sinHalfAreaSeq_def]
  refine (abs_area_sub_comb_pos_neg_le (continuous_sinPowDiff n K)
    (abs_sinPowDiff_le_two n K) (fun m _ ↦ continuous_sinHarmDiff (n - 2 * m) K)
    (sinPowDiff_eq_sum_odd hn K) (L := Real.pi / 2) (R := ρ * Real.pi) hN_nonneg
    (p := p) (q := q) (p' := p')
    (fun l _ ↦ by dsimp only [p, p']; push_cast; ring)
    (fun l hl ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      dsimp only [p, q]; push_cast; rw [div_le_div_iff₀ hK2 hK1]; nlinarith [Real.pi_pos])
    (fun l hl ↦ by
      have hm_le : (l : ℝ) + (c : ℝ) - 1 ≤ (k : ℝ) := by
        exact_mod_cast (show l + c - 1 ≤ (k : ℤ) by have := (Finset.mem_Icc.mp hl).2; omega)
      dsimp only [p, q]; push_cast; rw [div_le_div_iff₀ hK1 hK2]; nlinarith [Real.pi_pos])
    (fun l hl x hx ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hm_le : (l : ℝ) + (c : ℝ) - 1 ≤ (k : ℝ) := by
        exact_mod_cast (show l + c - 1 ≤ (k : ℤ) by have := (Finset.mem_Icc.mp hl).2; omega)
      dsimp only [p, q] at hx
      exact sinPowDiff_nonneg_of_div hn hK1 hK2 hK1 hx (p := l + c - 3) (q := l + c - 1)
        ⟨1, by omega⟩ (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]))
    (fun l hl x hx ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hm_le : (l : ℝ) + (c : ℝ) - 1 ≤ (k : ℝ) := by
        exact_mod_cast (show l + c - 1 ≤ (k : ℤ) by have := (Finset.mem_Icc.mp hl).2; omega)
      dsimp only [p, q] at hx
      exact sinPowDiff_nonpos_of_div hn hK1 hK1 hK2 hx (l + c - 2)
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos]))).trans ?_
  exact half_interval_tail_bound hK_eq hK2 (s := 1) (c := c) (γ := α)
    (by dsimp only [p]; push_cast; ring) (by dsimp only [p]; push_cast; ring)
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- Asymptotic zero-splitting decomposition of `cosHalfAreaSeq n (2 * k) ρ` on `[π / 2, ρπ]` for
odd `n`, even frequency `2 * k`, and `ρ ∈ (1 / 2, 1]`. -/
theorem tendsto_cosHalfAreaSeq_even_sub_sum_odd {n : ℕ} (hn : Odd n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    Filter.Tendsto (fun k : ℕ ↦
      let K : ℕ := 2 * k
      let c : ℤ := ⌈((K : ℝ) + 1) / 4⌉
      cosHalfAreaSeq n K ρ -
        1 / (2 : ℝ) ^ (n - 1) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (n.choose m : ℝ) *
              ∑ l ∈ Finset.Icc (1 : ℤ) (⌊ρ * ((K : ℝ) + 1) / 2⌋ - c),
                ((∫ x in (((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1))..
                      (((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1)),
                    cosHarmDiff (n - 2 * m) K x) -
                  ∫ x in (((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1))..
                      (((2 * l + 2 * c : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1)),
                    cosHarmDiff (n - 2 * m) K x))
      Filter.atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_abs_le ?_
    (tendsto_const_div_linear_atTop (8 * Real.pi) two_pos 1)
  have h2ρ : 0 < 2 * ρ - 1 := by linarith [hρ.1]
  have hev_big : ∀ᶠ k : ℕ in Filter.atTop, 5 / (2 * ρ - 1) + 1 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Filter.eventually_ge_atTop 1, hev_big] with k hk hk_big
  dsimp only
  set K : ℕ := 2 * k
  have hK_eq : (K : ℝ) = 2 * (k : ℝ) := by simp [K]
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hK2 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  set c : ℤ := ⌈((K : ℝ) + 1) / 4⌉
  set β : ℤ := ⌊ρ * ((K : ℝ) + 1) / 2⌋
  have hc_ge : ((K : ℝ) + 1) / 4 ≤ (c : ℝ) := Int.le_ceil _
  have hc_lt : (c : ℝ) < ((K : ℝ) + 1) / 4 + 1 := Int.ceil_lt_add_one _
  have h4c : (K : ℝ) + 2 ≤ 4 * (c : ℝ) := by
    have h1 : 2 * (k : ℤ) + 1 ≤ 4 * c := by
      exact_mod_cast (show (2 * (k : ℝ) + 1) ≤ 4 * (c : ℝ) by linarith)
    rw [hK_eq]; exact_mod_cast (show 2 * (k : ℤ) + 2 ≤ 4 * c by omega)
  have hβ_le : (β : ℝ) ≤ ρ * ((K : ℝ) + 1) / 2 := Int.floor_le _
  have hβ_gt : ρ * ((K : ℝ) + 1) / 2 - 1 < (β : ℝ) := Int.sub_one_lt_floor _
  have hβ_upper_int : β ≤ (k : ℤ) := by
    have hlt : β < (k : ℤ) + 1 := by
      exact_mod_cast (show (β : ℝ) < ((k + 1 : ℤ) : ℝ) by push_cast; nlinarith [hρ.2])
    omega
  have hM_nonneg : 0 ≤ β - c := by
    have h5 : 5 ≤ (2 * ρ - 1) * (k : ℝ) := by
      have := (div_le_iff₀ h2ρ).mp (by linarith : 5 / (2 * ρ - 1) ≤ (k : ℝ)); linarith
    have hlt : c < β := by
      exact_mod_cast sub_pos.mp (show (0 : ℝ) < (β : ℝ) - (c : ℝ) by nlinarith [hρ.1])
    omega
  let p : ℤ → ℝ := fun l ↦ ((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1)
  let q : ℤ → ℝ := fun l ↦ ((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1)
  let p' : ℤ → ℝ := fun l ↦ ((2 * l + 2 * c : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1)
  rw [cosHalfAreaSeq_def]
  refine (abs_area_sub_comb_pos_neg_le (continuous_cosPowDiff n K)
    (abs_cosPowDiff_le_two n K) (fun m _ ↦ continuous_cosHarmDiff (n - 2 * m) K)
    (cosPowDiff_eq_sum_odd hn K) (L := Real.pi / 2) (R := ρ * Real.pi) hM_nonneg
    (p := p) (q := q) (p' := p')
    (fun l _ ↦ by dsimp only [p, p']; push_cast; ring)
    (fun l hl ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      dsimp only [p, q]; push_cast; rw [div_le_div_iff₀ hK2 hK1]; nlinarith [Real.pi_pos])
    (fun l hl ↦ by
      have hm_le : (l : ℝ) + (c : ℝ) - 1 ≤ (k : ℝ) - 1 := by
        exact_mod_cast (show l + c - 1 ≤ (k : ℤ) - 1 by have := (Finset.mem_Icc.mp hl).2; omega)
      dsimp only [p, q]; push_cast; rw [div_le_div_iff₀ hK1 hK2]; nlinarith [Real.pi_pos])
    (fun l hl x hx ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hm_le : (l : ℝ) + (c : ℝ) - 1 ≤ (k : ℝ) - 1 := by
        exact_mod_cast (show l + c - 1 ≤ (k : ℤ) - 1 by have := (Finset.mem_Icc.mp hl).2; omega)
      dsimp only [p, q] at hx
      exact cosPowDiff_nonneg_of_div hn hK1 hK2 hK1 hx (l + c - 2)
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos]))
    (fun l hl x hx ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      have hm_le : (l : ℝ) + (c : ℝ) - 1 ≤ (k : ℝ) - 1 := by
        exact_mod_cast (show l + c - 1 ≤ (k : ℤ) - 1 by have := (Finset.mem_Icc.mp hl).2; omega)
      dsimp only [p, q] at hx
      exact cosPowDiff_nonpos_of_div hn hK1 hK1 hK2 hx (l + c - 1)
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos])
        (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos]))).trans ?_
  exact half_interval_tail_bound hK_eq hK2 (s := 0) (c := c) (γ := β)
    (by dsimp only [p]; push_cast; ring) (by dsimp only [p]; push_cast; ring)
    (by linarith) (by linarith) (by linarith) (by linarith)

end Papers.arxiv_2607_24489

end
