module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.ZMod.Basic

/-!
# Nonvanishing of Weighted Quadratic Gauss Sums

This module defines the two trigonometric weighted quadratic Gauss sums `evenResidueTrigSum` and
`oddResidueTrigSum` appearing in the large-party $SU(N)_k$ Chern-Simons link-state analysis, and
proves unconditionally that for every $N \ge 3$ and every integer $a \in \mathbb{Z}$, at least one
of the two sums is nonzero:
$$0 < \| \mathrm{evenResidueTrigSum}(a, N) \|^2 + \| \mathrm{oddResidueTrigSum}(a, N) \|^2.$$

## Main declarations

- `Papers.arxiv_2601_00406.evenResidueTrigSum`: the even-residue weighted quadratic Gauss sum.
- `Papers.arxiv_2601_00406.oddResidueTrigSum`: the odd-residue weighted quadratic Gauss sum.
- `Papers.arxiv_2601_00406.evenResidueTrigSum_add_oddResidueTrigSum_pos`: unconditional strict
  positivity of $\|U(a, N)\|^2 + \|V(a, N)\|^2$ for all $N \ge 3$ and $a \in \mathbb{Z}$.
-/

public section

namespace Papers.arxiv_2601_00406

open Complex Finset
open scoped Real

/-! ### Public definitions and basic evaluation lemmas -/

/-- The even-residue trigonometric quadratic Gauss sum
$\sum_{j=0}^{N-1} \exp(2\pi i a j^2 / N) \sin^2(2\pi j / N)$. -/
noncomputable def evenResidueTrigSum (a : ℤ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N,
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (j : ℂ) ^ 2 / (N : ℂ)) *
      ((Real.sin (2 * Real.pi * (j : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ)

/-- Defining formula for `evenResidueTrigSum`. -/
theorem evenResidueTrigSum_def (a : ℤ) (N : ℕ) :
    evenResidueTrigSum a N =
      ∑ j ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (j : ℂ) ^ 2 / (N : ℂ)) *
          ((Real.sin (2 * Real.pi * (j : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [evenResidueTrigSum]

/-- At `N = 0`, `evenResidueTrigSum a 0 = 0`. -/
@[simp]
theorem evenResidueTrigSum_zero_right (a : ℤ) : evenResidueTrigSum a 0 = 0 := by
  simp [evenResidueTrigSum_def]

/-- At `N = 1`, `evenResidueTrigSum a 1 = 0`. -/
@[simp]
theorem evenResidueTrigSum_one_right (a : ℤ) : evenResidueTrigSum a 1 = 0 := by
  simp [evenResidueTrigSum_def]

/-- The odd-residue trigonometric quadratic Gauss sum
$\sum_{j=0}^{N-1} \exp(\pi i a (2j+1)^2 / (2N)) \sin^2(\pi (2j+1) / N)$. -/
noncomputable def oddResidueTrigSum (a : ℤ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N,
    Complex.exp (Real.pi * Complex.I * (a : ℂ) * (2 * (j : ℂ) + 1) ^ 2 / (2 * (N : ℂ))) *
      ((Real.sin (Real.pi * (2 * (j : ℝ) + 1) / (N : ℝ)) ^ 2 : ℝ) : ℂ)

/-- Defining formula for `oddResidueTrigSum`. -/
theorem oddResidueTrigSum_def (a : ℤ) (N : ℕ) :
    oddResidueTrigSum a N =
      ∑ j ∈ Finset.range N,
        Complex.exp (Real.pi * Complex.I * (a : ℂ) * (2 * (j : ℂ) + 1) ^ 2 / (2 * (N : ℂ))) *
          ((Real.sin (Real.pi * (2 * (j : ℝ) + 1) / (N : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [oddResidueTrigSum]

/-- At `N = 0`, `oddResidueTrigSum a 0 = 0`. -/
@[simp]
theorem oddResidueTrigSum_zero_right (a : ℤ) : oddResidueTrigSum a 0 = 0 := by
  simp [oddResidueTrigSum_def]

/-- At `N = 1`, `oddResidueTrigSum a 1 = 0`. -/
@[simp]
theorem oddResidueTrigSum_one_right (a : ℤ) : oddResidueTrigSum a 1 = 0 := by
  simp [oddResidueTrigSum_def]

/-! ### Private modular exponentials and linear sum primitives -/

private noncomputable def e2 (M : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (M : ℂ))

private noncomputable def eHalf (M : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (x : ℂ) / (2 * (M : ℂ)))

private noncomputable def quadGaussSum (a d : ℤ) (M : ℕ) : ℂ :=
  ∑ j ∈ Finset.range M, e2 M (a * (j : ℤ) ^ 2 + d * (j : ℤ))

private noncomputable def oddQuadGaussSum (a d : ℤ) (M : ℕ) : ℂ :=
  ∑ j ∈ Finset.range M, eHalf M (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * d * (2 * (j : ℤ) + 1))

private lemma e2_zero (M : ℕ) : e2 M 0 = 1 := by simp [e2]

private lemma e2_add (M : ℕ) (x y : ℤ) : e2 M (x + y) = e2 M x * e2 M y := by
  simp only [e2, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma conj_e2 (M : ℕ) (x : ℤ) : starRingEnd ℂ (e2 M x) = e2 M (-x) := by
  simp only [e2, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast]
  push_cast; ring

private lemma conj_eHalf (M : ℕ) (x : ℤ) : starRingEnd ℂ (eHalf M x) = eHalf M (-x) := by
  simp only [eHalf, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast]
  push_cast; ring

private lemma e2_eq_of_modEq {M : ℕ} (hM : 0 < M) {x y : ℤ} (h : x ≡ y [ZMOD M]) :
    e2 M x = e2 M y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hx : (x : ℂ) = (y : ℂ) + (k : ℂ) * (M : ℂ) := by
    exact_mod_cast (by linarith : x = y + k * (M : ℤ))
  simp only [e2, hx]
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((y : ℂ) + (k : ℂ) * (M : ℂ)) / (M : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) / (M : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hM0]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eHalf_eq_of_modEq {M : ℕ} (hM : 0 < M) {x y : ℤ} (h : x ≡ y [ZMOD (4 * M : ℕ)]) :
    eHalf M x = eHalf M y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hx : (x : ℂ) = (y : ℂ) + (k : ℂ) * (4 * (M : ℂ)) := by
    have h1 : x - y = ((4 * M : ℕ) : ℤ) * k := hk
    push_cast at h1; exact_mod_cast (by linarith : x = y + k * (4 * (M : ℤ)))
  simp only [eHalf, hx]
  have hsplit : (Real.pi : ℂ) * Complex.I * ((y : ℂ) + (k : ℂ) * (4 * (M : ℂ))) / (2 * (M : ℂ)) =
      (Real.pi : ℂ) * Complex.I * (y : ℂ) / (2 * (M : ℂ)) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hM0]; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma e2_eq_one_iff {M : ℕ} (hM : 0 < M) (x : ℤ) : e2 M x = 1 ↔ (M : ℤ) ∣ x := by
  constructor
  · intro hexp
    let r : ℝ := 2 * Real.pi * (x : ℝ) / (M : ℝ)
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (M : ℂ) = (r : ℂ) * Complex.I := by
      simp only [r]; push_cast; ring
    simp only [e2, harg, Complex.exp_mul_I] at hexp
    have hre : Real.cos r = 1 := by
      have h1 := congr_arg Complex.re hexp
      rwa [← Complex.ofReal_cos r, ← Complex.ofReal_sin r, Complex.add_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero] at h1
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff r).mp hre
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hmul : (x : ℝ) = (k : ℝ) * (M : ℝ) := by
      have h1 : (k : ℝ) * (2 * Real.pi) = (2 * Real.pi) * ((x : ℝ) / (M : ℝ)) := by
        simpa [r, mul_div_assoc] using hk
      exact (div_eq_iff hM0).mp (mul_left_cancel₀ h2pi (h1.symm.trans (mul_comm _ _)))
    exact ⟨k, by exact_mod_cast (by linarith : (x : ℝ) = (M : ℝ) * (k : ℝ))⟩
  · rintro ⟨k, rfl⟩
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    simp only [e2]
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (((M : ℤ) * k : ℤ) : ℂ) / (M : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; field_simp [hM0]
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]

private lemma sum_range_e2_linear_ite {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ j ∈ Finset.range M, e2 M (d * (j : ℤ)) = if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hterm : ∀ j ∈ Finset.range M, e2 M (d * (j : ℤ)) = (e2 M d) ^ j := fun j _ ↦ by
    simp only [e2, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : (M : ℤ) ∣ d
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hd)), (e2_eq_one_iff hM d).mpr hd]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hd h))]
    have hwne : e2 M d ≠ 1 := fun h ↦ hd ((e2_eq_one_iff hM d).mp h)
    have hwM : (e2 M d) ^ M = 1 := by
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      simp only [e2, ← Complex.exp_nat_mul]
      have heq : (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (M : ℂ)) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hM0]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hwne, hwM, sub_self, zero_div]

private lemma sum_range_shift_nat (M k : ℕ) (f : ℤ → ℂ)
    (hf : ∀ x y : ℤ, x ≡ y [ZMOD M] → f x = f y) :
    ∑ j ∈ Finset.range M, f ((j : ℤ) + (k : ℤ)) = ∑ j ∈ Finset.range M, f (j : ℤ) := by
  have hL : ∑ j ∈ Finset.range (k + M), f (j : ℤ) =
      ∑ j ∈ Finset.range k, f (j : ℤ) + ∑ j ∈ Finset.range M, f ((k : ℤ) + (j : ℤ)) := by
    rw [Finset.sum_range_add]; simp only [Nat.cast_add]
  have hR : ∑ j ∈ Finset.range (M + k), f (j : ℤ) =
      ∑ j ∈ Finset.range M, f (j : ℤ) + ∑ j ∈ Finset.range k, f ((M : ℤ) + (j : ℤ)) := by
    rw [Finset.sum_range_add]; simp only [Nat.cast_add]
  have hper : ∑ j ∈ Finset.range k, f ((M : ℤ) + (j : ℤ)) = ∑ j ∈ Finset.range k, f (j : ℤ) :=
    Finset.sum_congr rfl fun j _ ↦ hf _ _ (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
  have hsum : ∑ j ∈ Finset.range k, f (j : ℤ) + ∑ j ∈ Finset.range M, f ((k : ℤ) + (j : ℤ)) =
      ∑ j ∈ Finset.range M, f (j : ℤ) + ∑ j ∈ Finset.range k, f (j : ℤ) := by
    rw [← hL, add_comm k M, hR, hper]
  have h2 : ∑ j ∈ Finset.range M, f ((k : ℤ) + (j : ℤ)) = ∑ j ∈ Finset.range M, f (j : ℤ) :=
    add_right_cancel (by rw [add_comm (∑ j ∈ Finset.range M, f ((k : ℤ) + (j : ℤ))), hsum])
  exact (Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]).trans h2

private lemma sum_range_shift {M : ℕ} (hM : 0 < M) (s : ℤ) (f : ℤ → ℂ)
    (hf : ∀ x y : ℤ, x ≡ y [ZMOD M] → f x = f y) :
    ∑ j ∈ Finset.range M, f ((j : ℤ) + s) = ∑ j ∈ Finset.range M, f (j : ℤ) := by
  let k : ℕ := (s % (M : ℤ)).toNat
  have hk_eq : (k : ℤ) = s % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg s (Int.natCast_ne_zero.mpr hM.ne'))
  calc
    ∑ j ∈ Finset.range M, f ((j : ℤ) + s) = ∑ j ∈ Finset.range M, f ((j : ℤ) + (k : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ hf _ _ (hk_eq ▸ Int.ModEq.add_left j (Int.mod_modEq s M).symm)
    _ = ∑ j ∈ Finset.range M, f (j : ℤ) := sum_range_shift_nat M k f hf

private lemma sum_range_neg {M : ℕ} (hM : 0 < M) (f : ℤ → ℂ)
    (hf : ∀ x y : ℤ, x ≡ y [ZMOD M] → f x = f y) :
    ∑ j ∈ Finset.range M, f (-(j : ℤ)) = ∑ j ∈ Finset.range M, f (j : ℤ) := by
  have h1 : ∑ j ∈ Finset.range M, f (-(j : ℤ)) =
      ∑ j ∈ Finset.range M, f ((M - 1 - j : ℕ) : ℤ) := by
    nth_rw 1 [← sum_range_shift hM 1 (fun x ↦ f (-x)) (fun x y h ↦ hf (-x) (-y) h.neg)]
    refine Finset.sum_congr rfl fun j hj ↦ hf _ _ ?_
    have hjM : j < M := Finset.mem_range.mp hj
    have hcast : ((M - 1 - j : ℕ) : ℤ) = (M : ℤ) - 1 - (j : ℤ) := by omega
    rw [hcast]; exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  rw [h1]; exact Finset.sum_range_reflect (fun j ↦ f (j : ℤ)) M

private lemma quad_poly_modEq {M : ℕ} (a d : ℤ) {x y : ℤ} (h : x ≡ y [ZMOD M]) :
    a * x ^ 2 + d * x ≡ a * y ^ 2 + d * y [ZMOD M] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  rw [eq_add_of_sub_eq' hk]
  exact Int.modEq_iff_dvd.mpr ⟨-(a * k * (2 * y + (M : ℤ) * k) + d * k), by ring⟩

private lemma odd_poly_modEq {M : ℕ} (a d : ℤ) {x y : ℤ} (h : x ≡ y [ZMOD M]) :
    a * (2 * x + 1) ^ 2 + 2 * d * (2 * x + 1) ≡
      a * (2 * y + 1) ^ 2 + 2 * d * (2 * y + 1) [ZMOD (4 * M : ℕ)] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  rw [eq_add_of_sub_eq' hk]
  refine Int.modEq_iff_dvd.mpr ⟨-(a * k * ((M : ℤ) * k + 2 * y + 1) + d * k), ?_⟩
  push_cast; ring

/-! ### Trigonometric expansion and parity symmetries -/

private lemma mul_sin_sq_eq (x : ℂ) (θ : ℝ) :
    x * ((Real.sin θ ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) * x - (1 / 4 : ℂ) * (x * Complex.exp (2 * Complex.I * (θ : ℂ))) -
        (1 / 4 : ℂ) * (x * Complex.exp (-2 * Complex.I * (θ : ℂ))) := by
  have hsin : ((Real.sin θ : ℝ) : ℂ) =
      (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.I / 2 := by rw [Complex.ofReal_sin, Complex.sin]
  have hsq : ((Real.sin θ ^ 2 : ℝ) : ℂ) = ((Real.sin θ : ℝ) : ℂ) ^ 2 := by push_cast; rfl
  have he1 : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) =
      Complex.exp (-2 * Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  have he12 : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  rw [hsq, hsin, div_pow, mul_pow, Complex.I_sq, sub_sq, sq, sq, he1, he2, mul_assoc 2, he12]
  ring

private lemma quadGaussSum_neg_mid (a d : ℤ) {M : ℕ} (hM : 0 < M) :
    quadGaussSum a (-d) M = quadGaussSum a d M := by
  let f : ℤ → ℂ := fun j ↦ e2 M (a * j ^ 2 + d * j)
  have hf : ∀ x y : ℤ, x ≡ y [ZMOD M] → f x = f y :=
    fun x y h ↦ e2_eq_of_modEq hM (quad_poly_modEq a d h)
  have hterm : quadGaussSum a (-d) M = ∑ j ∈ Finset.range M, f (-(j : ℤ)) :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [f]; congr 1; ring
  rw [hterm, sum_range_neg hM f hf]; rfl

private lemma evenResidueTrigSum_eq_quadGaussSum (a : ℤ) {N : ℕ} (hN : 0 < N) :
    evenResidueTrigSum a N = (1 / 2 : ℂ) * (quadGaussSum a 0 N - quadGaussSum a 2 N) := by
  rw [evenResidueTrigSum_def]
  have hterm : ∀ j ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (j : ℂ) ^ 2 / (N : ℂ)) *
          ((Real.sin (2 * Real.pi * (j : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) * e2 N (a * (j : ℤ) ^ 2 + 0 * (j : ℤ)) -
          (1 / 4 : ℂ) * e2 N (a * (j : ℤ) ^ 2 + 2 * (j : ℤ)) -
          (1 / 4 : ℂ) * e2 N (a * (j : ℤ) ^ 2 + (-2) * (j : ℤ)) := by
    intro j _; rw [mul_sin_sq_eq]
    have h0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (j : ℂ) ^ 2 / (N : ℂ)) =
        e2 N (a * (j : ℤ) ^ 2 + 0 * (j : ℤ)) := by simp only [e2]; congr 1; push_cast; ring
    have hp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (j : ℂ) ^ 2 / (N : ℂ)) *
          Complex.exp (2 * Complex.I * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        e2 N (a * (j : ℤ) ^ 2 + 2 * (j : ℤ)) := by
      simp only [e2, ← Complex.exp_add]; congr 1; push_cast; ring
    have hm : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (j : ℂ) ^ 2 / (N : ℂ)) *
          Complex.exp (-2 * Complex.I * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        e2 N (a * (j : ℤ) ^ 2 + (-2) * (j : ℤ)) := by
      simp only [e2, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hp, hm, h0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  change (1 / 2 : ℂ) * quadGaussSum a 0 N - (1 / 4 : ℂ) * quadGaussSum a 2 N -
      (1 / 4 : ℂ) * quadGaussSum a (-2) N =
    (1 / 2 : ℂ) * (quadGaussSum a 0 N - quadGaussSum a 2 N)
  rw [quadGaussSum_neg_mid a 2 hN]; ring

private lemma oddQuadGaussSum_neg_mid (a d : ℤ) {M : ℕ} (hM : 0 < M) :
    oddQuadGaussSum a (-d) M = oddQuadGaussSum a d M := by
  rw [oddQuadGaussSum, oddQuadGaussSum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ eHalf_eq_of_modEq hM ?_
  have hjM : j < M := Finset.mem_range.mp hj
  have hcast : 2 * ((M - 1 - j : ℕ) : ℤ) + 1 = 2 * (M : ℤ) - (2 * (j : ℤ) + 1) := by omega
  rw [hcast]
  refine Int.modEq_iff_dvd.mpr ⟨-(a * (M : ℤ) - a * (2 * (j : ℤ) + 1) - d), ?_⟩; push_cast; ring

private lemma oddResidueTrigSum_eq_oddQuadGaussSum (a : ℤ) {N : ℕ} (hN : 0 < N) :
    oddResidueTrigSum a N = (1 / 2 : ℂ) * (oddQuadGaussSum a 0 N - oddQuadGaussSum a 2 N) := by
  rw [oddResidueTrigSum_def]
  have hterm : ∀ j ∈ Finset.range N,
      Complex.exp
          (Real.pi * Complex.I * (a : ℂ) * (2 * (j : ℂ) + 1) ^ 2 / (2 * (N : ℂ))) *
          ((Real.sin (Real.pi * (2 * (j : ℝ) + 1) / (N : ℝ)) ^ 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) * eHalf N (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (j : ℤ) + 1)) -
          (1 / 4 : ℂ) * eHalf N (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * 2 * (2 * (j : ℤ) + 1)) -
          (1 / 4 : ℂ) * eHalf N (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * (-2) * (2 * (j : ℤ) + 1)) := by
    intro j _; rw [mul_sin_sq_eq]
    have h0 : Complex.exp
          ((Real.pi : ℂ) * Complex.I * (a : ℂ) * (2 * (j : ℂ) + 1) ^ 2 / (2 * (N : ℂ))) =
        eHalf N (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (j : ℤ) + 1)) := by
      simp only [eHalf]; congr 1; push_cast; ring
    have hp : Complex.exp
          ((Real.pi : ℂ) * Complex.I * (a : ℂ) * (2 * (j : ℂ) + 1) ^ 2 / (2 * (N : ℂ))) *
          Complex.exp (2 * Complex.I * ((Real.pi * (2 * (j : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ)) =
        eHalf N (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * 2 * (2 * (j : ℤ) + 1)) := by
      simp only [eHalf, ← Complex.exp_add]; congr 1; push_cast; ring
    have hm : Complex.exp
          ((Real.pi : ℂ) * Complex.I * (a : ℂ) * (2 * (j : ℂ) + 1) ^ 2 / (2 * (N : ℂ))) *
          Complex.exp (-2 * Complex.I * ((Real.pi * (2 * (j : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ)) =
        eHalf N (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * (-2) * (2 * (j : ℤ) + 1)) := by
      simp only [eHalf, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hp, hm, h0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  change (1 / 2 : ℂ) * oddQuadGaussSum a 0 N - (1 / 4 : ℂ) * oddQuadGaussSum a 2 N -
      (1 / 4 : ℂ) * oddQuadGaussSum a (-2) N =
    (1 / 2 : ℂ) * (oddQuadGaussSum a 0 N - oddQuadGaussSum a 2 N)
  rw [oddQuadGaussSum_neg_mid a 2 hN]; ring

/-! ### GCD factorization for `quadGaussSum` and `oddQuadGaussSum` -/

private lemma sum_range_mul (g N' : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.range (g * N'), f j =
      ∑ q ∈ Finset.range g, ∑ r ∈ Finset.range N', f (q * N' + r) := by
  induction g with
  | zero => simp
  | succ g ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma quadGaussSum_mul_split {g N' : ℕ} (hg : 0 < g) (hN' : 0 < N') (a' d : ℤ) :
    quadGaussSum ((g : ℤ) * a') d (g * N') =
      (∑ q ∈ Finset.range g, e2 g (d * (q : ℤ))) *
        ∑ r ∈ Finset.range N', e2 (g * N') ((g : ℤ) * a' * (r : ℤ) ^ 2 + d * (r : ℤ)) := by
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hN'0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
  rw [quadGaussSum, sum_range_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [e2, ← Complex.exp_add]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I *
          (((g : ℤ) * a' * ((q * N' + r : ℕ) : ℤ) ^ 2 + d * ((q * N' + r : ℕ) : ℤ) : ℤ) : ℂ) /
          ((g * N' : ℕ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((d * (q : ℤ) : ℤ) : ℂ) / (g : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (((g : ℤ) * a' * (r : ℤ) ^ 2 + d * (r : ℤ) : ℤ) : ℂ) / ((g * N' : ℕ) : ℂ) +
          ((a' * (q : ℤ) * ((q : ℤ) * (N' : ℤ) + 2 * (r : ℤ)) : ℤ) : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hg0, hN'0]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma quadGaussSum_mul_of_not_dvd {g N' : ℕ} (hg : 0 < g) (hN' : 0 < N') (a' d : ℤ)
    (hd : ¬ ((g : ℤ) ∣ d)) : quadGaussSum ((g : ℤ) * a') d (g * N') = 0 := by
  rw [quadGaussSum_mul_split hg hN' a' d, sum_range_e2_linear_ite hg d,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hd h)), zero_mul]

private lemma quadGaussSum_mul_all {g N' : ℕ} (hg : 0 < g) (hN' : 0 < N') (a' d' : ℤ) :
    quadGaussSum ((g : ℤ) * a') ((g : ℤ) * d') (g * N') = (g : ℂ) * quadGaussSum a' d' N' := by
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hN'0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
  rw [quadGaussSum_mul_split hg hN' a' ((g : ℤ) * d'), sum_range_e2_linear_ite hg _,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨d', rfl⟩))]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [e2]; congr 1; push_cast; field_simp [hg0, hN'0]

private lemma oddQuadGaussSum_mul_split {g N' : ℕ} (hg : 0 < g) (hN' : 0 < N') (a' d : ℤ) :
    oddQuadGaussSum ((g : ℤ) * a') d (g * N') =
      (∑ q ∈ Finset.range g, e2 g (d * (q : ℤ))) *
        ∑ r ∈ Finset.range N',
          eHalf (g * N') ((g : ℤ) * a' * (2 * (r : ℤ) + 1) ^ 2 + 2 * d * (2 * (r : ℤ) + 1)) := by
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hN'0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
  rw [oddQuadGaussSum, sum_range_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [e2, eHalf, ← Complex.exp_add]
  have hexp :
      (Real.pi : ℂ) * Complex.I *
          (((g : ℤ) * a' * (2 * ((q * N' + r : ℕ) : ℤ) + 1) ^ 2 +
            2 * d * (2 * ((q * N' + r : ℕ) : ℤ) + 1) : ℤ) : ℂ) / (2 * ((g * N' : ℕ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((d * (q : ℤ) : ℤ) : ℂ) / (g : ℂ) +
          (Real.pi : ℂ) * Complex.I *
            (((g : ℤ) * a' * (2 * (r : ℤ) + 1) ^ 2 + 2 * d * (2 * (r : ℤ) + 1) : ℤ) : ℂ) /
            (2 * ((g * N' : ℕ) : ℂ)) +
          ((a' * (q : ℤ) * ((q : ℤ) * (N' : ℤ) + (2 * (r : ℤ) + 1)) : ℤ) : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hg0, hN'0]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma oddQuadGaussSum_mul_of_not_dvd {g N' : ℕ} (hg : 0 < g) (hN' : 0 < N') (a' d : ℤ)
    (hd : ¬ ((g : ℤ) ∣ d)) : oddQuadGaussSum ((g : ℤ) * a') d (g * N') = 0 := by
  rw [oddQuadGaussSum_mul_split hg hN' a' d, sum_range_e2_linear_ite hg d,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hd h)), zero_mul]

private lemma oddQuadGaussSum_mul_zero {g N' : ℕ} (hg : 0 < g) (hN' : 0 < N') (a' : ℤ) :
    oddQuadGaussSum ((g : ℤ) * a') 0 (g * N') = (g : ℂ) * oddQuadGaussSum a' 0 N' := by
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hN'0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
  rw [oddQuadGaussSum_mul_split hg hN' a' 0, sum_range_e2_linear_ite hg 0,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (dvd_zero _)))]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [eHalf]; congr 1; push_cast; field_simp [hg0, hN'0]; ring

/-! ### Conjugation, shifts, and squared-norm formulas -/

private lemma norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma conj_quadGaussSum (a d : ℤ) (M : ℕ) :
    starRingEnd ℂ (quadGaussSum a d M) = quadGaussSum (-a) (-d) M := by
  rw [quadGaussSum, quadGaussSum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [conj_e2]; congr 1; ring

private lemma conj_oddQuadGaussSum (a d : ℤ) (M : ℕ) :
    starRingEnd ℂ (oddQuadGaussSum a d M) = oddQuadGaussSum (-a) (-d) M := by
  rw [oddQuadGaussSum, oddQuadGaussSum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [conj_eHalf]; congr 1; ring

private lemma dvd_mul_left_of_coprime {a : ℤ} {M : ℕ} (hcop : Nat.Coprime a.natAbs M) {t : ℤ}
    (h : (M : ℤ) ∣ a * t) : (M : ℤ) ∣ t := by
  have hbez : (1 : ℤ) = a * Int.gcdA a M + (M : ℤ) * Int.gcdB a M := by
    have hg := Int.gcd_eq_gcd_ab a M
    rw [show Int.gcd a M = 1 by simpa [Int.gcd] using hcop] at hg; simpa using hg
  obtain ⟨k, hk⟩ := h
  refine ⟨Int.gcdA a M * k + Int.gcdB a M * t, ?_⟩
  calc t = (a * Int.gcdA a M + (M : ℤ) * Int.gcdB a M) * t := by rw [← hbez, one_mul]
    _ = (a * t) * Int.gcdA a M + (M : ℤ) * (Int.gcdB a M * t) := by ring
    _ = (M : ℤ) * (Int.gcdA a M * k + Int.gcdB a M * t) := by rw [hk]; ring

private lemma norm_sq_quadGaussSum_general {a d : ℤ} {M : ℕ} (hM : 0 < M) :
    ((‖quadGaussSum a d M‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Finset.range M,
        e2 M (a * (h : ℤ) ^ 2 + d * (h : ℤ)) *
          (if (M : ℤ) ∣ 2 * a * (h : ℤ) then (M : ℂ) else 0) := by
  rw [norm_sq_eq_mul_conj, conj_quadGaussSum, quadGaussSum, quadGaussSum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ y ∈ Finset.range M,
      ∑ x ∈ Finset.range M, e2 M (a * (x : ℤ) ^ 2 + d * (x : ℤ)) *
          e2 M (-a * (y : ℤ) ^ 2 + -d * (y : ℤ)) =
        ∑ h ∈ Finset.range M,
          e2 M (a * (h : ℤ) ^ 2 + d * (h : ℤ)) * e2 M ((2 * a * (h : ℤ)) * (y : ℤ)) := by
    intro y _
    let f : ℤ → ℂ := fun x ↦ e2 M (a * x ^ 2 + d * x + (-a * (y : ℤ) ^ 2 + -d * (y : ℤ)))
    have hf : ∀ x₁ x₂ : ℤ, x₁ ≡ x₂ [ZMOD M] → f x₁ = f x₂ :=
      fun x₁ x₂ hx ↦ e2_eq_of_modEq hM ((quad_poly_modEq a d hx).add_right _)
    have hL : ∑ x ∈ Finset.range M, e2 M (a * (x : ℤ) ^ 2 + d * (x : ℤ)) *
          e2 M (-a * (y : ℤ) ^ 2 + -d * (y : ℤ)) = ∑ x ∈ Finset.range M, f (x : ℤ) :=
      Finset.sum_congr rfl fun x _ ↦ (e2_add M _ _).symm
    have hR : ∑ h ∈ Finset.range M, f ((h : ℤ) + (y : ℤ)) = ∑ h ∈ Finset.range M,
        e2 M (a * (h : ℤ) ^ 2 + d * (h : ℤ)) * e2 M ((2 * a * (h : ℤ)) * (y : ℤ)) :=
      Finset.sum_congr rfl fun h _ ↦ by simp only [f, ← e2_add]; congr 1; ring
    rw [hL, ← sum_range_shift hM (y : ℤ) f hf, hR]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [← Finset.mul_sum, sum_range_e2_linear_ite hM (2 * a * (h : ℤ))]

private lemma sum_range_double_coprime {a : ℤ} {M m : ℕ} (hm : 0 < m) (hM : M = 2 * m)
    (hcop : Nat.Coprime a.natAbs M) (f : ℕ → ℂ) (hf0 : f 0 = 1) (hfm : f m = 1) :
    ∑ h ∈ Finset.range M, f h * (if (M : ℤ) ∣ 2 * a * (h : ℤ) then (M : ℂ) else 0) =
      2 * (M : ℂ) := by
  have hMpos : 0 < M := by omega
  have hMz : (M : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hM
  have htwo : ∀ h ∈ Finset.range M, h ≠ 0 ∧ h ≠ m →
      f h * (if (M : ℤ) ∣ 2 * a * (h : ℤ) then (M : ℂ) else 0) = 0 := by
    intro h hh ⟨h0, hm_ne⟩
    have hndvd : ¬ ((M : ℤ) ∣ 2 * a * (h : ℤ)) := by
      intro hdvd
      have h1 := dvd_mul_left_of_coprime hcop
        ((by ring : 2 * a * (h : ℤ) = a * (2 * (h : ℤ))) ▸ hdvd)
      have h2 : m ∣ h := by
        obtain ⟨q, hq⟩ := h1; rw [hMz] at hq; exact Int.natCast_dvd_natCast.mp ⟨q, by linarith⟩
      obtain ⟨q', rfl⟩ := h2
      have hlt : m * q' < 2 * m := hM ▸ Finset.mem_range.mp hh
      have hq2 : q' < 2 := by nlinarith
      rcases (by omega : q' = 0 ∨ q' = 1) with rfl | rfl
      · exact h0 (by ring)
      · exact hm_ne (by ring)
    rw [ite_eq_right_iff.mpr (fun hd ↦ False.elim (hndvd hd)), mul_zero]
  have hm_dvd : (M : ℤ) ∣ 2 * a * (m : ℤ) := ⟨a, by rw [hMz]; ring⟩
  rw [Finset.sum_eq_add 0 m (by omega) htwo (fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr hMpos)))
    (fun hm ↦ False.elim (hm (Finset.mem_range.mpr (by omega))))]
  simp [hf0, hfm, ite_eq_left_iff.mpr (fun hd ↦ False.elim (hd hm_dvd))]; ring

private lemma odd_of_coprime_even {a : ℤ} {M : ℕ} (hcop : Nat.Coprime a.natAbs M)
    (heven : 2 ∣ M) : Odd a := by
  by_contra hnot
  rw [Int.not_odd_iff_even] at hnot
  obtain ⟨k, hk⟩ := hnot
  have h2a : 2 ∣ a.natAbs := by
    rw [show a = 2 * k by omega, Int.natAbs_mul]; exact dvd_mul_right _ _
  have h2g : 2 ∣ Nat.gcd a.natAbs M := Nat.dvd_gcd h2a heven
  rw [hcop] at h2g; omega

private lemma norm_sq_quadGaussSum_zero_pos {a : ℤ} {M : ℕ} (hM : 0 < M)
    (hcop : Nat.Coprime a.natAbs M) (hmod : M % 4 ≠ 2) : 0 < ‖quadGaussSum a 0 M‖ ^ 2 := by
  have hsum := norm_sq_quadGaussSum_general (a := a) (d := 0) hM
  by_cases hodd : Odd M
  · have hcop2 : Nat.Coprime 2 M := by
      obtain ⟨k, hk⟩ := hodd; rw [hk, Nat.coprime_two_left]; exact ⟨k, by ring⟩
    have hsingle : ∀ h ∈ Finset.range M, h ≠ 0 →
        e2 M (a * (h : ℤ) ^ 2 + 0 * (h : ℤ)) *
          (if (M : ℤ) ∣ 2 * a * (h : ℤ) then (M : ℂ) else 0) = 0 := by
      intro h hh hne
      have hndvd : ¬ ((M : ℤ) ∣ 2 * a * (h : ℤ)) := fun hdvd ↦ by
        have h1 := dvd_mul_left_of_coprime hcop
          ((by ring : 2 * a * (h : ℤ) = a * (2 * (h : ℤ))) ▸ hdvd)
        have h2 : M ∣ h := Int.natCast_dvd_natCast.mp
          (dvd_mul_left_of_coprime (by simpa using hcop2) h1)
        exact hne (Nat.eq_zero_of_dvd_of_lt h2 (Finset.mem_range.mp hh))
      rw [ite_eq_right_iff.mpr (fun hd ↦ False.elim (hndvd hd)), mul_zero]
    have hval : ((‖quadGaussSum a 0 M‖ ^ 2 : ℝ) : ℂ) = ((M : ℝ) : ℂ) := by
      rw [hsum, Finset.sum_eq_single 0 hsingle (fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr hM)))]
      simp [e2_zero]
    have hre : ‖quadGaussSum a 0 M‖ ^ 2 = (M : ℝ) := by exact_mod_cast hval
    rw [hre]; positivity
  · rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hodd
    have hMmod : M % 4 = 0 := by have := Nat.dvd_iff_mod_eq_zero.mp hodd; omega
    obtain ⟨k, hk⟩ := Nat.dvd_iff_mod_eq_zero.mpr hMmod
    let m := 2 * k
    have hm_pos : 0 < m := by omega
    have hM_eq : M = 2 * m := by omega
    have hm_exp : e2 M (a * (m : ℤ) ^ 2 + 0 * (m : ℤ)) = 1 := by
      rw [e2_eq_one_iff hM]
      exact ⟨a * (k : ℤ), by
        rw [show (M : ℤ) = 4 * (k : ℤ) by exact_mod_cast hk,
          show (m : ℤ) = 2 * (k : ℤ) by push_cast [m]; ring]; ring⟩
    have hval : ((‖quadGaussSum a 0 M‖ ^ 2 : ℝ) : ℂ) = ((2 * (M : ℝ) : ℝ) : ℂ) := by
      rw [hsum]; push_cast
      exact sum_range_double_coprime hm_pos hM_eq hcop _ (by simp [e2_zero]) hm_exp
    have hre : ‖quadGaussSum a 0 M‖ ^ 2 = 2 * (M : ℝ) := by exact_mod_cast hval
    rw [hre]; positivity

private lemma norm_sq_quadGaussSum_one_pos {a : ℤ} {M : ℕ} (hM : 0 < M)
    (hcop : Nat.Coprime a.natAbs M) (hmod : M % 4 = 2) : 0 < ‖quadGaussSum a 1 M‖ ^ 2 := by
  have hsum := norm_sq_quadGaussSum_general (a := a) (d := 1) hM
  obtain ⟨m, hm_eq⟩ : 2 ∣ M := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hm_pos : 0 < m := by omega
  have haodd : Odd a := odd_of_coprime_even hcop ⟨m, hm_eq⟩
  have hm_exp : e2 M (a * (m : ℤ) ^ 2 + 1 * (m : ℤ)) = 1 := by
    rw [e2_eq_one_iff hM]
    obtain ⟨t, ht⟩ := haodd.mul (Int.odd_iff.mpr (by omega : (m : ℤ) % 2 = 1))
    refine ⟨t + 1, ?_⟩
    have hfac : a * (m : ℤ) ^ 2 + 1 * (m : ℤ) = (a * (m : ℤ) + 1) * (m : ℤ) := by ring
    rw [hfac, show (M : ℤ) = 2 * (m : ℤ) by exact_mod_cast hm_eq, ht]; ring
  have hval : ((‖quadGaussSum a 1 M‖ ^ 2 : ℝ) : ℂ) = ((2 * (M : ℝ) : ℝ) : ℂ) := by
    rw [hsum]; push_cast
    exact sum_range_double_coprime hm_pos hm_eq hcop _ (by simp [e2_zero]) hm_exp
  have hre : ‖quadGaussSum a 1 M‖ ^ 2 = 2 * (M : ℝ) := by exact_mod_cast hval
  rw [hre]; positivity

private lemma norm_sq_oddQuadGaussSum_zero_pos {a : ℤ} {M : ℕ} (hM : 0 < M)
    (hcop : Nat.Coprime a.natAbs M) (hmod : M % 4 = 2) : 0 < ‖oddQuadGaussSum a 0 M‖ ^ 2 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hdouble : ((‖oddQuadGaussSum a 0 M‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Finset.range M, e2 M (a * (h : ℤ) * ((h : ℤ) + 1)) *
        (if (M : ℤ) ∣ 2 * a * (h : ℤ) then (M : ℂ) else 0) := by
    rw [norm_sq_eq_mul_conj, conj_oddQuadGaussSum, oddQuadGaussSum, oddQuadGaussSum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range M,
        ∑ j ∈ Finset.range M, eHalf M (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (j : ℤ) + 1)) *
            eHalf M (-a * (2 * (k : ℤ) + 1) ^ 2 + 2 * (-0) * (2 * (k : ℤ) + 1)) =
          ∑ h ∈ Finset.range M,
            e2 M (a * (h : ℤ) * ((h : ℤ) + 1)) * e2 M ((2 * a * (h : ℤ)) * (k : ℤ)) := by
      intro k _
      let f : ℤ → ℂ := fun j ↦ e2 M (a * (j - (k : ℤ)) * (j + (k : ℤ) + 1))
      have hf : ∀ x y : ℤ, x ≡ y [ZMOD M] → f x = f y := fun x y hxy ↦ e2_eq_of_modEq hM (by
        obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hxy.symm; rw [eq_add_of_sub_eq' hq]
        exact Int.modEq_iff_dvd.mpr ⟨-(a * q * (2 * y + (M : ℤ) * q + 1)), by ring⟩)
      have hL : ∑ j ∈ Finset.range M,
            eHalf M (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (j : ℤ) + 1)) *
              eHalf M (-a * (2 * (k : ℤ) + 1) ^ 2 + 2 * (-0) * (2 * (k : ℤ) + 1)) =
          ∑ j ∈ Finset.range M, f (j : ℤ) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [f, eHalf, e2, ← Complex.exp_add]; congr 1; push_cast; field_simp [hM0]; ring
      have hR : ∑ h ∈ Finset.range M, f ((h : ℤ) + (k : ℤ)) = ∑ h ∈ Finset.range M,
          e2 M (a * (h : ℤ) * ((h : ℤ) + 1)) * e2 M ((2 * a * (h : ℤ)) * (k : ℤ)) :=
        Finset.sum_congr rfl fun h _ ↦ by simp only [f, ← e2_add]; congr 1; ring
      rw [hL, ← sum_range_shift hM (k : ℤ) f hf, hR]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [← Finset.mul_sum, sum_range_e2_linear_ite hM (2 * a * (h : ℤ))]
  obtain ⟨m, hm_eq⟩ : 2 ∣ M := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hm_pos : 0 < m := by omega
  obtain ⟨t, ht⟩ : Odd m := Nat.odd_iff.mpr (by omega)
  have hm_exp : e2 M (a * (m : ℤ) * ((m : ℤ) + 1)) = 1 := by
    rw [e2_eq_one_iff hM]
    exact ⟨a * ((t : ℤ) + 1), by
      rw [show (M : ℤ) = 2 * (m : ℤ) by exact_mod_cast hm_eq,
        show (m : ℤ) = 2 * (t : ℤ) + 1 by exact_mod_cast ht]; ring⟩
  have hval : ((‖oddQuadGaussSum a 0 M‖ ^ 2 : ℝ) : ℂ) = ((2 * (M : ℝ) : ℝ) : ℂ) := by
    rw [hdouble]; push_cast
    exact sum_range_double_coprime hm_pos hm_eq hcop _ (by simp [e2_zero]) hm_exp
  have hre : ‖oddQuadGaussSum a 0 M‖ ^ 2 = 2 * (M : ℝ) := by exact_mod_cast hval
  rw [hre]; positivity

private lemma quadGaussSum_two_eq_exp_mul_zero {a b : ℤ} {M : ℕ} (hM : 0 < M)
    (hab : a * b ≡ 1 [ZMOD M]) : quadGaussSum a 2 M = e2 M (-b) * quadGaussSum a 0 M := by
  let f : ℤ → ℂ := fun j ↦ e2 M (a * j ^ 2 + 2 * j)
  have hf : ∀ x y : ℤ, x ≡ y [ZMOD M] → f x = f y :=
    fun x y h ↦ e2_eq_of_modEq hM (quad_poly_modEq a 2 h)
  rw [quadGaussSum, ← sum_range_shift hM (-b) f hf, quadGaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hab
  have hmod : a * ((j : ℤ) + -b) ^ 2 + 2 * ((j : ℤ) + -b) ≡
      -b + (a * (j : ℤ) ^ 2 + 0 * (j : ℤ)) [ZMOD M] :=
    Int.modEq_iff_dvd.mpr ⟨-(k * (2 * (j : ℤ) - b)), by linear_combination -(2 * (j : ℤ) - b) * hk⟩
  exact (e2_eq_of_modEq hM hmod).trans (e2_add M _ _)

private lemma quadGaussSum_one_eq_exp_mul_zero {a b : ℤ} {M : ℕ} (hM : 0 < M)
    (hab : 2 * a * b ≡ 1 [ZMOD M]) :
    quadGaussSum a 1 M = e2 M (-(a * b ^ 2)) * quadGaussSum a 0 M := by
  let f : ℤ → ℂ := fun j ↦ e2 M (a * j ^ 2 + 1 * j)
  have hf : ∀ x y : ℤ, x ≡ y [ZMOD M] → f x = f y :=
    fun x y h ↦ e2_eq_of_modEq hM (quad_poly_modEq a 1 h)
  rw [quadGaussSum, ← sum_range_shift hM (-b) f hf, quadGaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hab
  have hmod : a * ((j : ℤ) + -b) ^ 2 + 1 * ((j : ℤ) + -b) ≡
      -(a * b ^ 2) + (a * (j : ℤ) ^ 2 + 0 * (j : ℤ)) [ZMOD M] :=
    Int.modEq_iff_dvd.mpr ⟨-(k * ((j : ℤ) - b)), by linear_combination -((j : ℤ) - b) * hk⟩
  exact (e2_eq_of_modEq hM hmod).trans (e2_add M _ _)

private lemma oddQuadGaussSum_two_eq_exp_mul_zero {a b : ℤ} {M : ℕ} (hM : 0 < M)
    (hab : a * b ≡ 1 [ZMOD (2 * M : ℕ)]) :
    oddQuadGaussSum a 2 M = e2 M (-b) * oddQuadGaussSum a 0 M := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let f : ℤ → ℂ := fun j ↦ eHalf M (a * (2 * j + 1) ^ 2 + 2 * 2 * (2 * j + 1))
  have hf : ∀ x y : ℤ, x ≡ y [ZMOD M] → f x = f y :=
    fun x y h ↦ eHalf_eq_of_modEq hM (odd_poly_modEq a 2 h)
  rw [oddQuadGaussSum, ← sum_range_shift hM (-b) f hf, oddQuadGaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hab
  have hmod : a * (2 * ((j : ℤ) + -b) + 1) ^ 2 + 2 * 2 * (2 * ((j : ℤ) + -b) + 1) ≡
      a * (2 * (j : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (j : ℤ) + 1) - 4 * b [ZMOD (4 * M : ℕ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨-(2 * k * (2 * (j : ℤ) + 1 - b)), ?_⟩
    have h1 : 1 - a * b = 2 * (M : ℤ) * k := by
      have : 1 - a * b = ((2 * M : ℕ) : ℤ) * k := hk; push_cast at this; exact this
    push_cast; linear_combination -(4 * (2 * (j : ℤ) + 1 - b)) * h1
  calc
    f ((j : ℤ) + -b) = eHalf M (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (j : ℤ) + 1) - 4 * b) :=
      eHalf_eq_of_modEq hM hmod
    _ = e2 M (-b) * eHalf M (a * (2 * (j : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (j : ℤ) + 1)) := by
      simp only [e2, eHalf, ← Complex.exp_add]; congr 1; push_cast; field_simp [hM0]; ring

private lemma quadGaussSum_one_eq_zero_of_four_dvd {a : ℤ} {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    quadGaussSum a 1 M = 0 := by
  obtain ⟨k, rfl⟩ := h4
  let f : ℤ → ℂ := fun j ↦ e2 (4 * k) (a * j ^ 2 + 1 * j)
  have hf : ∀ x y : ℤ, x ≡ y [ZMOD (4 * k : ℕ)] → f x = f y :=
    fun x y h ↦ e2_eq_of_modEq hM (quad_poly_modEq a 1 h)
  have hneg : quadGaussSum a 1 (4 * k) = -quadGaussSum a 1 (4 * k) := by
    rw [quadGaussSum]; nth_rw 1 [← sum_range_shift hM (2 * k : ℤ) f hf]
    change ∑ j ∈ Finset.range (4 * k), f ((j : ℤ) + (2 * k : ℤ)) =
      -∑ j ∈ Finset.range (4 * k), f (j : ℤ)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmod : a * ((j : ℤ) + (2 * k : ℤ)) ^ 2 + 1 * ((j : ℤ) + (2 * k : ℤ)) ≡
        a * (j : ℤ) ^ 2 + 1 * (j : ℤ) + (2 * k : ℤ) [ZMOD (4 * k : ℕ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨-(a * (j : ℤ) + a * (k : ℤ)), ?_⟩; push_cast; ring
    calc
      f ((j : ℤ) + (2 * k : ℤ)) = e2 (4 * k) (a * (j : ℤ) ^ 2 + 1 * (j : ℤ) + (2 * k : ℤ)) :=
        e2_eq_of_modEq hM hmod
      _ = Complex.exp (Real.pi * Complex.I) * f (j : ℤ) := by
        simp only [f, e2, ← Complex.exp_add]; congr 1; push_cast
        field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast (by omega : k ≠ 0)]; ring
      _ = -f (j : ℤ) := by rw [Complex.exp_pi_mul_I, neg_one_mul]
  exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero

private lemma quadGaussSum_zero_eq_zero_of_mod_four_eq_two {a : ℤ} {M : ℕ} (hM : 0 < M)
    (hcop : Nat.Coprime a.natAbs M) (hmod : M % 4 = 2) : quadGaussSum a 0 M = 0 := by
  obtain ⟨m, hm_eq⟩ : 2 ∣ M := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have haodd : Odd a := odd_of_coprime_even hcop ⟨m, hm_eq⟩
  have hm_odd : (m : ℤ) % 2 = 1 := by omega
  let f : ℤ → ℂ := fun j ↦ e2 M (a * j ^ 2 + 0 * j)
  have hf : ∀ x y : ℤ, x ≡ y [ZMOD M] → f x = f y :=
    fun x y h ↦ e2_eq_of_modEq hM (quad_poly_modEq a 0 h)
  have hneg : quadGaussSum a 0 M = -quadGaussSum a 0 M := by
    rw [quadGaussSum]; nth_rw 1 [← sum_range_shift hM (m : ℤ) f hf]
    change ∑ j ∈ Finset.range M, f ((j : ℤ) + (m : ℤ)) = -∑ j ∈ Finset.range M, f (j : ℤ)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : a * ((j : ℤ) + (m : ℤ)) ^ 2 + 0 * ((j : ℤ) + (m : ℤ)) ≡
        a * (j : ℤ) ^ 2 + 0 * (j : ℤ) + (m : ℤ) [ZMOD M] := by
      obtain ⟨t, ht⟩ := haodd.mul (Int.odd_iff.mpr hm_odd)
      refine Int.modEq_iff_dvd.mpr ⟨-(a * (j : ℤ) + t), ?_⟩
      rw [show (M : ℤ) = 2 * (m : ℤ) by exact_mod_cast hm_eq]; linear_combination -(m : ℤ) * ht
    calc
      f ((j : ℤ) + (m : ℤ)) = e2 M (a * (j : ℤ) ^ 2 + 0 * (j : ℤ) + (m : ℤ)) :=
        e2_eq_of_modEq hM hcongr
      _ = Complex.exp (Real.pi * Complex.I) * f (j : ℤ) := by
        simp only [f, e2, ← Complex.exp_add]; congr 1
        push_cast; rw [show (M : ℂ) = 2 * (m : ℂ) by exact_mod_cast hm_eq]
        field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0)]; ring
      _ = -f (j : ℤ) := by rw [Complex.exp_pi_mul_I, neg_one_mul]
  exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero

/-! ### Helper lemmas for Bezout inverses and positivity -/

private lemma exists_mul_modEq_one {c : ℤ} {M : ℕ} (hcop : Nat.Coprime c.natAbs M) :
    ∃ b : ℤ, c * b ≡ 1 [ZMOD M] := by
  refine ⟨Int.gcdA c M, Int.modEq_iff_dvd.mpr ⟨Int.gcdB c M, ?_⟩⟩
  have hg : (1 : ℤ) = c * Int.gcdA c M + (M : ℤ) * Int.gcdB c M := by
    have h1 := Int.gcd_eq_gcd_ab c M
    rw [show Int.gcd c M = 1 by simpa [Int.gcd] using hcop] at h1; simpa using h1
  linarith

private lemma coprime_of_mul_modEq_one {c b : ℤ} {M : ℕ} (hab : c * b ≡ 1 [ZMOD M]) :
    Nat.Coprime b.natAbs M := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hab
  have hbez : b * c + (M : ℤ) * q = 1 := by linarith
  refine Nat.coprime_of_dvd fun p hp hpb hpN ↦ ?_
  have hpZ : (p : ℤ) ∣ 1 := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hpb) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN) _)
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp.ne_zero
  have hp_ne1 : p ≠ 1 := hp.ne_one
  have := Int.le_of_dvd one_pos hpZ; omega

private lemma one_sub_e2_ne_zero {M : ℕ} (hM : 0 < M) {x : ℤ} (hx : ¬ ((M : ℤ) ∣ x)) :
    (1 : ℂ) - e2 M (-x) ≠ 0 := fun h ↦
  hx (dvd_neg.mp ((e2_eq_one_iff hM (-x)).mp (sub_eq_zero.mp h).symm))

private lemma add_norm_sq_pos_of_left {u v : ℂ} (hu : u ≠ 0) : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have : 0 < ‖u‖ ^ 2 := by positivity
  linarith [sq_nonneg ‖v‖]

private lemma add_norm_sq_pos_of_right {u v : ℂ} (hv : v ≠ 0) : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have : 0 < ‖v‖ ^ 2 := by positivity
  linarith [sq_nonneg ‖u‖]

/-! ### Main nonvanishing theorem -/

/-- Unconditional nonvanishing of the paired weighted trigonometric quadratic Gauss sums:
for every $N \ge 3$ and every integer $a \in \mathbb{Z}$, at least one of
`evenResidueTrigSum a N` or `oddResidueTrigSum a N` is nonzero. -/
theorem evenResidueTrigSum_add_oddResidueTrigSum_pos {N : ℕ} (hN : 3 ≤ N) (a : ℤ) :
    0 < ‖evenResidueTrigSum a N‖ ^ 2 + ‖oddResidueTrigSum a N‖ ^ 2 := by
  have hNpos : 0 < N := by omega
  by_cases hdvdN : (N : ℤ) ∣ a
  · obtain ⟨k, rfl⟩ := hdvdN
    have hq0 : quadGaussSum ((N : ℤ) * k) 0 N = (N : ℂ) := by
      have hterm : ∀ j ∈ Finset.range N, e2 N (((N : ℤ) * k) * (j : ℤ) ^ 2 + 0 * (j : ℤ)) = 1 :=
        fun j _ ↦ (e2_eq_one_iff hNpos _).mpr ⟨k * (j : ℤ) ^ 2, by ring⟩
      rw [quadGaussSum, Finset.sum_congr rfl hterm]; simp
    have hq2 : quadGaussSum ((N : ℤ) * k) 2 N = 0 := by
      have hnot2 : ¬ ((N : ℤ) ∣ 2) := fun h ↦ by have := Int.le_of_dvd (by norm_num) h; omega
      simpa using quadGaussSum_mul_of_not_dvd (g := N) (N' := 1) hNpos zero_lt_one k 2 hnot2
    have hu : evenResidueTrigSum ((N : ℤ) * k) N = (N : ℂ) / 2 := by
      rw [evenResidueTrigSum_eq_quadGaussSum _ hNpos, hq0, hq2, sub_zero]; ring
    refine add_norm_sq_pos_of_left ?_
    rw [hu]; exact div_ne_zero (Nat.cast_ne_zero.mpr hNpos.ne') two_ne_zero
  · let g : ℕ := Nat.gcd a.natAbs N
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs hNpos
    obtain ⟨N', hN_eq⟩ : ∃ N', N = g * N' := Nat.gcd_dvd_right a.natAbs N
    obtain ⟨a', ha_eq⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a.natAbs N)
    have hN'_ge2 : 2 ≤ N' := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)) with
          rfl | rfl
      · rw [mul_zero] at hN_eq; omega
      · rw [mul_one] at hN_eq; exact hdvdN (hN_eq ▸ ⟨a', ha_eq⟩)
    have hN'_pos : 0 < N' := by omega
    have hcop' : Nat.Coprime a'.natAbs N' := by
      have ha'_eq : a'.natAbs = a.natAbs / g := by
        have hnat := congr_arg Int.natAbs ha_eq
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
        rw [hnat, Nat.mul_div_cancel_left _ hg_pos]
      have hN'_eq' : N' = N / g := by rw [hN_eq, Nat.mul_div_cancel_left _ hg_pos]
      simpa [g, hN'_eq', ha'_eq] using Nat.coprime_div_gcd_div_gcd hg_pos
    rcases (by omega : g = 1 ∨ g = 2 ∨ 3 ≤ g) with hg1 | hg2 | hg3
    · have hN'_eq : N' = N := by rw [hN_eq, hg1, one_mul]
      have ha'_eq : a' = a := by simpa [g, hg1] using ha_eq.symm
      have hcopN : Nat.Coprime a.natAbs N := by rwa [← hN'_eq, ← ha'_eq]
      by_cases hmod2 : N % 4 = 2
      · have haodd : Odd a := odd_of_coprime_even hcopN (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
        have hcop2 : Nat.Coprime a.natAbs 2 := by
          refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ ?_).symm
          obtain ⟨t, ht⟩ := Int.natCast_dvd.mpr h; obtain ⟨s, hs⟩ := haodd; omega
        have hcop2N : Nat.Coprime a.natAbs (2 * N) := by
          rw [mul_comm]; exact hcopN.mul_right hcop2
        obtain ⟨b, hab⟩ := exists_mul_modEq_one hcop2N
        have hv : oddResidueTrigSum a N =
            (1 / 2 : ℂ) * (1 - e2 N (-b)) * oddQuadGaussSum a 0 N := by
          rw [oddResidueTrigSum_eq_oddQuadGaussSum a hNpos,
            oddQuadGaussSum_two_eq_exp_mul_zero hNpos hab]; ring
        have hnotdvd : ¬ ((N : ℤ) ∣ b) := fun ⟨t, ht⟩ ↦ by
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hab
          have hq' : 1 - a * b = 2 * (N : ℤ) * q := by
            have : 1 - a * b = ((2 * N : ℕ) : ℤ) * q := hq; push_cast at this; exact this
          have h1 : (N : ℤ) ∣ 1 := ⟨a * t + 2 * q, by rw [ht] at hq'; linear_combination hq'⟩
          have := Int.le_of_dvd one_pos h1; omega
        have hH0_ne : oddQuadGaussSum a 0 N ≠ 0 := fun h0 ↦ by
          have hpos := norm_sq_oddQuadGaussSum_zero_pos hNpos hcopN hmod2; simp [h0] at hpos
        refine add_norm_sq_pos_of_right ?_; rw [hv]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (one_sub_e2_ne_zero hNpos hnotdvd)) hH0_ne
      · obtain ⟨b, hab⟩ := exists_mul_modEq_one hcopN
        have hu : evenResidueTrigSum a N =
            (1 / 2 : ℂ) * (1 - e2 N (-b)) * quadGaussSum a 0 N := by
          rw [evenResidueTrigSum_eq_quadGaussSum a hNpos,
            quadGaussSum_two_eq_exp_mul_zero hNpos hab]; ring
        have hnotdvd : ¬ ((N : ℤ) ∣ b) := fun ⟨t, ht⟩ ↦ by
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hab
          have h1 : (N : ℤ) ∣ 1 := ⟨a * t + q, by rw [ht] at hq; linear_combination hq⟩
          have := Int.le_of_dvd one_pos h1; omega
        have hG0_ne : quadGaussSum a 0 N ≠ 0 := fun h0 ↦ by
          have hpos := norm_sq_quadGaussSum_zero_pos hNpos hcopN hmod2; simp [h0] at hpos
        refine add_norm_sq_pos_of_left ?_; rw [hu]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (one_sub_e2_ne_zero hNpos hnotdvd)) hG0_ne
    · have hu_simp : evenResidueTrigSum a N = quadGaussSum a' 0 N' - quadGaussSum a' 1 N' := by
        rw [evenResidueTrigSum_eq_quadGaussSum a hNpos, hN_eq, ha_eq, hg2,
          show (g : ℤ) = 2 by exact_mod_cast hg2]
        have hG0 := quadGaussSum_mul_all (g := 2) (N' := N') (by omega) hN'_pos a' 0
        have hG2 := quadGaussSum_mul_all (g := 2) (N' := N') (by omega) hN'_pos a' 1
        simp only [mul_zero] at hG0
        rw [show quadGaussSum (2 * a') 0 (2 * N') = 2 * quadGaussSum a' 0 N' by simpa using hG0,
          show quadGaussSum (2 * a') 2 (2 * N') = 2 * quadGaussSum a' 1 N' by
            simpa [show ((2 : ℕ) : ℤ) * 1 = 2 by norm_num] using hG2]
        ring
      refine add_norm_sq_pos_of_left ?_; rw [hu_simp]
      by_cases hodd : Odd N'
      · have hcop2a : Nat.Coprime (2 * a').natAbs N' := by
          obtain ⟨k, hk⟩ := hodd
          have hcop2 : Nat.Coprime 2 N' := by rw [hk, Nat.coprime_two_left]; exact ⟨k, by ring⟩
          rw [Int.natAbs_mul]; exact hcop2.mul_left hcop'
        obtain ⟨b, hab⟩ := exists_mul_modEq_one hcop2a
        have hG1 := quadGaussSum_one_eq_exp_mul_zero hN'_pos (by simpa [mul_assoc] using hab)
        have hcop_ab2 : Nat.Coprime (a' * b ^ 2).natAbs N' := by
          rw [Int.natAbs_mul, Int.natAbs_pow]
          exact hcop'.mul_left ((coprime_of_mul_modEq_one hab).pow_left 2)
        have hnotdvd : ¬ ((N' : ℤ) ∣ a' * b ^ 2) := fun hNdvd ↦ by
          have hdiv1 := Nat.dvd_gcd (Int.natCast_dvd.mp hNdvd) dvd_rfl
          rw [hcop_ab2] at hdiv1; exact absurd (Nat.eq_one_of_dvd_one hdiv1) (by omega)
        have hG0_ne : quadGaussSum a' 0 N' ≠ 0 := fun h0 ↦ by
          have hpos := norm_sq_quadGaussSum_zero_pos hN'_pos hcop' (by
            have := Nat.odd_iff.mp hodd; omega)
          simp [h0] at hpos
        rw [hG1, show quadGaussSum a' 0 N' - e2 N' (-(a' * b ^ 2)) * quadGaussSum a' 0 N' =
          (1 - e2 N' (-(a' * b ^ 2))) * quadGaussSum a' 0 N' by ring]
        exact mul_ne_zero (one_sub_e2_ne_zero hN'_pos hnotdvd) hG0_ne
      · by_cases h4 : 4 ∣ N'
        · rw [quadGaussSum_one_eq_zero_of_four_dvd hN'_pos h4, sub_zero]; intro h0
          have hpos := norm_sq_quadGaussSum_zero_pos hN'_pos hcop' (by
            have := Nat.dvd_iff_mod_eq_zero.mp h4; omega)
          simp [h0] at hpos
        · have hmod2 : N' % 4 = 2 := by
            have := Nat.dvd_iff_mod_eq_zero.not.mp h4
            have := Nat.odd_iff.not.mp hodd; omega
          rw [quadGaussSum_zero_eq_zero_of_mod_four_eq_two hN'_pos hcop' hmod2, zero_sub,
            neg_ne_zero]
          intro h0
          have hpos := norm_sq_quadGaussSum_one_pos hN'_pos hcop' hmod2; simp [h0] at hpos
    · have hnotg2 : ¬ ((g : ℤ) ∣ 2) := fun h ↦ by have := Int.le_of_dvd (by norm_num) h; omega
      by_cases hmod2 : N' % 4 = 2
      · have hv : oddResidueTrigSum a N = ((g : ℂ) / 2) * oddQuadGaussSum a' 0 N' := by
          rw [oddResidueTrigSum_eq_oddQuadGaussSum a hNpos, hN_eq, ha_eq,
            oddQuadGaussSum_mul_zero hg_pos hN'_pos a',
            oddQuadGaussSum_mul_of_not_dvd hg_pos hN'_pos a' 2 hnotg2, sub_zero]; ring
        have hH0_ne : oddQuadGaussSum a' 0 N' ≠ 0 := fun h0 ↦ by
          have hpos := norm_sq_oddQuadGaussSum_zero_pos hN'_pos hcop' hmod2; simp [h0] at hpos
        refine add_norm_sq_pos_of_right ?_; rw [hv]
        exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hg_pos.ne') two_ne_zero) hH0_ne
      · have hu : evenResidueTrigSum a N = ((g : ℂ) / 2) * quadGaussSum a' 0 N' := by
          rw [evenResidueTrigSum_eq_quadGaussSum a hNpos, hN_eq, ha_eq]
          have hG0 := quadGaussSum_mul_all hg_pos hN'_pos a' 0
          simp only [mul_zero] at hG0
          rw [hG0, quadGaussSum_mul_of_not_dvd hg_pos hN'_pos a' 2 hnotg2, sub_zero]; ring
        have hG0_ne : quadGaussSum a' 0 N' ≠ 0 := fun h0 ↦ by
          have hpos := norm_sq_quadGaussSum_zero_pos hN'_pos hcop' hmod2; simp [h0] at hpos
        refine add_norm_sq_pos_of_left ?_; rw [hu]
        exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hg_pos.ne') two_ne_zero) hG0_ne

end Papers.arxiv_2601_00406

end
