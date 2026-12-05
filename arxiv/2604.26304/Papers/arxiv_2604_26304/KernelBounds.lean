module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola and Oscar Peralta,
   "Optimization-Free Concentrated Matrix-Exponentials", arXiv:2604.26304 (v1),
   https://arxiv.org/abs/2604.26304. Original paper copyright (c) 2026 Maria Laura Battagliola
   and Oscar Peralta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.Fourier.Summability.Kernels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Trigonometric Fejér Kernel Bounds

This module formalizes the real trigonometric Fejér kernel `fejerKernel`, the periodic lattice
distance `distTwoPiZ` to `2πℤ`, and the three-regime quantitative scaled Fejér kernel bounds
(Gaussian peak, transition, and periodic tail) used in the PF-CME concentration analysis.

## Main declarations

* `fejerKernel`, `fejerKernel_eq_re_circleFejerKernel`, `mul_sin_sq_fejerKernel`,
  `fejerKernel_eq_div_sin_sq`, `fejerKernel_zero`, `fejerKernel_nonneg`, `fejerKernel_le`,
  `isMaxOn_fejerKernel_zero`: real cosine-sum Fejér kernel of order `m`, its bridge to
  `AddCircle.circleFejerKernel` on `AddCircle (2 * π)`, trigonometric quotient closed form,
  nonnegativity, and maximum `m` at `θ = 0`.
* `distTwoPiZ`, `isLeast_abs_sub_two_pi_int`, `exists_abs_sub_two_pi_int_eq_distTwoPiZ`,
  `distTwoPiZ_eq_abs_of_abs_le_pi`, `distTwoPiZ_eq_two_pi_sub_of_mem_Icc`: distance to the
  lattice `2πℤ` and attainment of the minimum over `k ∈ ℤ`.
* `fejerKernel_peak_lower`, `fejerKernel_peak_upper`, `fejerKernel_transition_le`,
  `fejerKernel_tail_le`, `exists_scaled_fejerKernel_bounds`: quantitative Gaussian peak,
  transition, and periodic tail bounds for `fejerKernel`.

## Source correspondence

`arXiv:2604.26304v1` (`CME_arxiv_FINAL.tex`):

* `\label{eq:Fejer}` — `fejerKernel`, `fejerKernel_eq_re_circleFejerKernel`,
  `mul_sin_sq_fejerKernel`, `fejerKernel_eq_div_sin_sq`, `fejerKernel_zero`,
  `fejerKernel_nonneg`, `fejerKernel_le`, `isMaxOn_fejerKernel_zero`.
* `\label{lem:scaledfejer}`, `\label{eq:localF}`, `\label{eq:midF}`, `\label{eq:farF}` —
  `distTwoPiZ`, `isLeast_abs_sub_two_pi_int`, `fejerKernel_peak_lower`,
  `fejerKernel_peak_upper`, `fejerKernel_transition_le`, `fejerKernel_tail_le`,
  `exists_scaled_fejerKernel_bounds`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2604_26304

/-! ### 1. Real Trigonometric Fejér Kernel -/

/-- The real trigonometric Fejér kernel of order `m`,
`Φ_m(θ) = 1 + 2 ∑_{l = 1}^{m - 1} (1 - l / m) cos(l θ)`. -/
noncomputable def fejerKernel (m : ℕ) (θ : ℝ) : ℝ :=
  1 + 2 * ∑ l ∈ Finset.Ico 1 m, (1 - (l : ℝ) / (m : ℝ)) * Real.cos ((l : ℝ) * θ)

/-- Definitional cosine-sum expansion of `fejerKernel`. -/
theorem fejerKernel_def (m : ℕ) (θ : ℝ) :
    fejerKernel m θ =
      1 + 2 * ∑ l ∈ Finset.Ico 1 m, (1 - (l : ℝ) / (m : ℝ)) * Real.cos ((l : ℝ) * θ) := by
  rfl

/-- Evenness of `fejerKernel`. -/
@[simp, grind =] theorem fejerKernel_neg (m : ℕ) (θ : ℝ) :
    fejerKernel m (-θ) = fejerKernel m θ := by
  simp [fejerKernel]

/-- Periodicity of `fejerKernel m` with period `2 * π`. -/
theorem fejerKernel_periodic (m : ℕ) : Function.Periodic (fejerKernel m) (2 * Real.pi) := by
  intro θ
  simp only [fejerKernel]
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  have hper := (Real.cos_periodic.nat_mul l) ((l : ℝ) * θ)
  simpa only [mul_add] using hper

/-- Shift invariance of `fejerKernel m` under integer multiples `2 * π * k`. -/
theorem fejerKernel_add_two_pi_int_mul (m : ℕ) (θ : ℝ) (k : ℤ) :
    fejerKernel m (θ + 2 * Real.pi * (k : ℝ)) = fejerKernel m θ := by
  simpa [mul_comm] using (fejerKernel_periodic m).int_mul k θ

/-- Subtraction shift invariance of `fejerKernel m` under integer multiples `2 * π * k`. -/
theorem fejerKernel_sub_two_pi_int_mul (m : ℕ) (θ : ℝ) (k : ℤ) :
    fejerKernel m (θ - 2 * Real.pi * (k : ℝ)) = fejerKernel m θ := by
  simpa [sub_eq_add_neg, mul_neg] using fejerKernel_add_two_pi_int_mul m θ (-k)

/-- Continuity of `fejerKernel m` on `ℝ`. -/
@[fun_prop] theorem continuous_fejerKernel (m : ℕ) : Continuous (fejerKernel m) := by
  unfold fejerKernel
  fun_prop

private lemma re_fourier_coe_two_pi (k : ℤ) (θ : ℝ) :
    (fourier k (θ : AddCircle (2 * Real.pi))).re = Real.cos ((k : ℝ) * θ) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  rw [fourier_coe_apply]
  have hexp :
      2 * ↑Real.pi * Complex.I * ↑k * ↑θ / ↑(2 * Real.pi) =
        (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [h2pi]
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- For `1 ≤ m`, `fejerKernel m θ` equals the real part of the complex Fejér kernel
`AddCircle.circleFejerKernel` on `AddCircle (2 * π)`. -/
theorem fejerKernel_eq_re_circleFejerKernel {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    fejerKernel m θ =
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi))).re := by
  rw [AddCircle.circleFejerKernel_def]
  simp only [Complex.re_sum, Complex.re_ofReal_mul, re_fourier_coe_two_pi]
  let Spos : Finset ℤ := Finset.Ico 1 (m : ℤ)
  let Sneg : Finset ℤ := Finset.Ioc (-(m : ℤ)) (-1)
  have h0_not : (0 : ℤ) ∉ Spos ∪ Sneg := by
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Spos, Sneg, Finset.mem_Ico, Finset.mem_Ioc] at hk₁ hk₂
    omega
  have hpart : Finset.Ioo (-(m : ℤ)) m = insert 0 (Spos ∪ Sneg) := by
    ext k
    simp only [Spos, Sneg, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioc]
    omega
  rw [hpart, Finset.sum_insert h0_not, Finset.sum_union hdisj]
  have hsum_pos :
      ∑ x ∈ Spos, (1 - |(x : ℝ)| / (m : ℝ)) * Real.cos ((x : ℝ) * θ) =
        ∑ l ∈ Finset.Ico 1 m, (1 - (l : ℝ) / (m : ℝ)) * Real.cos ((l : ℝ) * θ) := by
    symm
    refine Finset.sum_nbij (fun l : ℕ ↦ (l : ℤ)) ?_ (fun _ _ _ _ h ↦ Nat.cast_injective h) ?_ ?_
    · intro l hl
      simp only [Spos, Finset.mem_Ico] at hl ⊢
      omega
    · intro k hk
      simp only [Spos, Finset.mem_coe, Finset.mem_Ico] at hk
      exact ⟨k.toNat, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro l _
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      simp only [Int.cast_natCast, abs_of_nonneg hl0]
  have hsum_neg :
      ∑ x ∈ Sneg, (1 - |(x : ℝ)| / (m : ℝ)) * Real.cos ((x : ℝ) * θ) =
        ∑ l ∈ Finset.Ico 1 m, (1 - (l : ℝ) / (m : ℝ)) * Real.cos ((l : ℝ) * θ) := by
    symm
    refine Finset.sum_nbij (fun l : ℕ ↦ -(l : ℤ)) ?_
      (fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.mp h)) ?_ ?_
    · intro l hl
      simp only [Sneg, Finset.mem_Ico, Finset.mem_Ioc] at hl ⊢
      omega
    · intro k hk
      simp only [Sneg, Finset.mem_coe, Finset.mem_Ioc] at hk
      refine ⟨(-k).toNat, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      rw [Int.toNat_of_nonneg (by omega), neg_neg]
    · intro l _
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hl0,
        neg_mul, Real.cos_neg]
  rw [hsum_pos, hsum_neg, fejerKernel_def]
  simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, zero_mul, Real.cos_zero, mul_one]
  ring

/-- Cleared-denominator trigonometric identity `m sin²(θ / 2) Φ_m(θ) = sin²(m θ / 2)` for
`1 ≤ m`. -/
theorem mul_sin_sq_fejerKernel {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    (m : ℝ) * Real.sin (θ / 2) ^ 2 * fejerKernel m θ = Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
  have h :=
    congrArg Complex.re (AddCircle.mul_sin_sq_circleFejerKernel_coe (T := 2 * Real.pi) m θ)
  rw [Complex.re_ofReal_mul, Complex.ofReal_re, ← fejerKernel_eq_re_circleFejerKernel hm θ] at h
  have h1 : Real.pi * θ / (2 * Real.pi) = θ / 2 := by
    field_simp [Real.pi_pos.ne']
  have h2 : (m : ℝ) * Real.pi * θ / (2 * Real.pi) = (m : ℝ) * θ / 2 := by
    field_simp [Real.pi_pos.ne']
  simpa [h1, h2] using h

/-- Closed-form trigonometric quotient `Φ_m(θ) = (1 / m) (sin(m θ / 2) / sin(θ / 2))²` when
`1 ≤ m` and `sin(θ / 2) ≠ 0`. -/
theorem fejerKernel_eq_div_sin_sq {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    fejerKernel m θ = (1 / (m : ℝ)) * (Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (m : ℝ) * Real.sin (θ / 2) ^ 2 ≠ 0 := mul_ne_zero hm_ne (pow_ne_zero 2 hsin)
  apply mul_left_cancel₀ hfac
  rw [mul_sin_sq_fejerKernel hm θ]
  field_simp [hm_ne, hsin]

/-- Value of `fejerKernel m` at `0` for `1 ≤ m`: `Φ_m(0) = m`. -/
theorem fejerKernel_zero {m : ℕ} (hm : 1 ≤ m) : fejerKernel m 0 = (m : ℝ) := by
  rw [fejerKernel_eq_re_circleFejerKernel hm 0]
  simp

/-- Pointwise nonnegativity `0 ≤ Φ_m(θ)` for `1 ≤ m`. -/
theorem fejerKernel_nonneg {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) : 0 ≤ fejerKernel m θ := by
  by_cases hsin : Real.sin (θ / 2) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hθ : θ = 0 + 2 * Real.pi * (k : ℝ) := by linarith
    rw [hθ, fejerKernel_add_two_pi_int_mul, fejerKernel_zero hm]
    exact Nat.cast_nonneg m
  · rw [fejerKernel_eq_div_sin_sq hm hsin]
    positivity

/-- Uniform upper bound `Φ_m(θ) ≤ m` for `1 ≤ m`. -/
theorem fejerKernel_le {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) : fejerKernel m θ ≤ (m : ℝ) := by
  rw [← fejerKernel_zero hm, fejerKernel_def, fejerKernel_def]
  gcongr with l hl
  · rw [Finset.mem_Ico] at hl
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hl.2.le
    exact sub_nonneg.mpr ((div_le_one hm_pos).mpr hle)
  · simpa using Real.cos_le_one ((l : ℝ) * θ)

/-- `fejerKernel m` attains its global maximum over `ℝ` at `0` when `1 ≤ m`. -/
theorem isMaxOn_fejerKernel_zero {m : ℕ} (hm : 1 ≤ m) : IsMaxOn (fejerKernel m) Set.univ 0 := by
  intro θ _
  rw [fejerKernel_zero hm]
  exact fejerKernel_le hm θ

/-! ### 2. Periodic Lattice Distance `dist(x, 2πℤ)` -/

/-- Euclidean distance from `x : ℝ` to the lattice `2πℤ = {2π k : k ∈ ℤ}`. -/
noncomputable def distTwoPiZ (x : ℝ) : ℝ :=
  Metric.infDist x (Set.range fun k : ℤ ↦ 2 * Real.pi * (k : ℝ))

/-- Definitional formula for `distTwoPiZ`. -/
theorem distTwoPiZ_def (x : ℝ) :
    distTwoPiZ x = Metric.infDist x (Set.range fun k : ℤ ↦ 2 * Real.pi * (k : ℝ)) := by
  rfl

private lemma abs_sub_two_pi_floor_le (x : ℝ) :
    let k₀ : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
    |x - 2 * Real.pi * (k₀ : ℝ)| ≤ Real.pi ∧
      ∀ k : ℤ, |x - 2 * Real.pi * (k₀ : ℝ)| ≤ |x - 2 * Real.pi * (k : ℝ)| := by
  intro k₀
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlo_div : (k₀ : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hhi_div : (x + Real.pi) / (2 * Real.pi) < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : 2 * Real.pi * (k₀ : ℝ) ≤ x + Real.pi := (le_div_iff₀' h2pi).mp hlo_div
  have hhi : x + Real.pi < 2 * Real.pi * ((k₀ : ℝ) + 1) := (div_lt_iff₀' h2pi).mp hhi_div
  set r : ℝ := x - 2 * Real.pi * (k₀ : ℝ)
  have hr_lo : -Real.pi ≤ r := by linarith
  have hr_hi : r ≤ Real.pi := by linarith
  have habs_le : |r| ≤ Real.pi := abs_le.mpr ⟨hr_lo, hr_hi⟩
  refine ⟨habs_le, fun k ↦ ?_⟩
  rcases lt_trichotomy k k₀ with hklt | rfl | hkgt
  · have hdiff : (1 : ℝ) ≤ (k₀ : ℝ) - (k : ℝ) := by
      have : k + 1 ≤ k₀ := by omega
      have : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast this
      linarith
    have hmul : 2 * Real.pi ≤ 2 * Real.pi * ((k₀ : ℝ) - (k : ℝ)) := by nlinarith
    have hpos : |r| ≤ x - 2 * Real.pi * (k : ℝ) := by linarith
    exact hpos.trans (le_abs_self _)
  · exact le_rfl
  · have hdiff : (1 : ℝ) ≤ (k : ℝ) - (k₀ : ℝ) := by
      have : k₀ + 1 ≤ k := by omega
      have : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hmul : 2 * Real.pi ≤ 2 * Real.pi * ((k : ℝ) - (k₀ : ℝ)) := by nlinarith
    have hneg : |r| ≤ -(x - 2 * Real.pi * (k : ℝ)) := by linarith
    exact hneg.trans (neg_le_abs _)

/-- `distTwoPiZ x` is the least element of `{|x - 2π k| : k ∈ ℤ}`. -/
theorem isLeast_abs_sub_two_pi_int (x : ℝ) :
    IsLeast (Set.range fun k : ℤ ↦ |x - 2 * Real.pi * (k : ℝ)|) (distTwoPiZ x) := by
  let k₀ : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  obtain ⟨_, hmin⟩ := abs_sub_two_pi_floor_le x
  have hle_k₀ : distTwoPiZ x ≤ |x - 2 * Real.pi * (k₀ : ℝ)| := by
    rw [distTwoPiZ_def, ← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem (Set.mem_range_self k₀)
  have hk₀_le : |x - 2 * Real.pi * (k₀ : ℝ)| ≤ distTwoPiZ x := by
    rw [distTwoPiZ_def, Metric.le_infDist (Set.range_nonempty _)]
    rintro y ⟨k, rfl⟩
    simpa [Real.dist_eq] using hmin k
  have heq : distTwoPiZ x = |x - 2 * Real.pi * (k₀ : ℝ)| := le_antisymm hle_k₀ hk₀_le
  refine ⟨⟨k₀, heq.symm⟩, ?_⟩
  rintro y ⟨k, rfl⟩
  rw [heq]
  exact hmin k

/-- Attainment of `distTwoPiZ x` at an integer multiple of `2 * π`. -/
theorem exists_abs_sub_two_pi_int_eq_distTwoPiZ (x : ℝ) :
    ∃ k : ℤ, |x - 2 * Real.pi * (k : ℝ)| = distTwoPiZ x :=
  (isLeast_abs_sub_two_pi_int x).1

/-- Nonnegativity of `distTwoPiZ`. -/
theorem distTwoPiZ_nonneg (x : ℝ) : 0 ≤ distTwoPiZ x :=
  Metric.infDist_nonneg

/-- Uniform upper bound `distTwoPiZ x ≤ π` for all `x : ℝ`. -/
theorem distTwoPiZ_le_pi (x : ℝ) : distTwoPiZ x ≤ Real.pi := by
  let k₀ : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  have hle : distTwoPiZ x ≤ |x - 2 * Real.pi * (k₀ : ℝ)| :=
    (isLeast_abs_sub_two_pi_int x).2 ⟨k₀, rfl⟩
  exact hle.trans (abs_sub_two_pi_floor_le x).1

/-- Evenness of `distTwoPiZ`. -/
@[simp, grind =] theorem distTwoPiZ_neg (x : ℝ) : distTwoPiZ (-x) = distTwoPiZ x := by
  have haux (y : ℝ) : distTwoPiZ (-y) ≤ distTwoPiZ y := by
    obtain ⟨k, hk⟩ := exists_abs_sub_two_pi_int_eq_distTwoPiZ y
    calc
      distTwoPiZ (-y) ≤ |-y - 2 * Real.pi * ((-k : ℤ) : ℝ)| :=
        (isLeast_abs_sub_two_pi_int (-y)).2 ⟨-k, rfl⟩
      _ = |-(y - 2 * Real.pi * (k : ℝ))| := by push_cast; ring_nf
      _ = distTwoPiZ y := by rw [abs_neg, hk]
  exact le_antisymm (haux x) (by simpa using haux (-x))

/-- Periodicity of `distTwoPiZ` with period `2 * π`. -/
theorem distTwoPiZ_periodic : Function.Periodic distTwoPiZ (2 * Real.pi) := by
  intro x
  apply le_antisymm
  · obtain ⟨k, hk⟩ := exists_abs_sub_two_pi_int_eq_distTwoPiZ x
    calc
      distTwoPiZ (x + 2 * Real.pi) ≤ |(x + 2 * Real.pi) - 2 * Real.pi * ((k + 1 : ℤ) : ℝ)| :=
        (isLeast_abs_sub_two_pi_int (x + 2 * Real.pi)).2 ⟨k + 1, rfl⟩
      _ = |x - 2 * Real.pi * (k : ℝ)| := by push_cast; ring_nf
      _ = distTwoPiZ x := hk
  · obtain ⟨k, hk⟩ := exists_abs_sub_two_pi_int_eq_distTwoPiZ (x + 2 * Real.pi)
    calc
      distTwoPiZ x ≤ |x - 2 * Real.pi * ((k - 1 : ℤ) : ℝ)| :=
        (isLeast_abs_sub_two_pi_int x).2 ⟨k - 1, rfl⟩
      _ = |(x + 2 * Real.pi) - 2 * Real.pi * (k : ℝ)| := by push_cast; ring_nf
      _ = distTwoPiZ (x + 2 * Real.pi) := hk

/-- On `[-π, π]`, `distTwoPiZ x` coincides with `|x|`. -/
theorem distTwoPiZ_eq_abs_of_abs_le_pi {x : ℝ} (hx : |x| ≤ Real.pi) : distTwoPiZ x = |x| := by
  apply le_antisymm
  · simpa using (isLeast_abs_sub_two_pi_int x).2 ⟨0, rfl⟩
  · obtain ⟨k, hk⟩ := exists_abs_sub_two_pi_int_eq_distTwoPiZ x
    rw [← hk]
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
    rcases lt_trichotomy k 0 with hklt | rfl | hkgt
    · have hk_le : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := by omega
        exact_mod_cast this
      have hmul : 2 * Real.pi * (k : ℝ) ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
      have hpos : |x| ≤ x - 2 * Real.pi * (k : ℝ) := by linarith
      exact hpos.trans (le_abs_self _)
    · simp
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have hmul : 2 * Real.pi ≤ 2 * Real.pi * (k : ℝ) := by nlinarith [Real.pi_pos]
      have hneg : |x| ≤ -(x - 2 * Real.pi * (k : ℝ)) := by linarith
      exact hneg.trans (neg_le_abs _)

/-- On `[π, 2π]`, `distTwoPiZ x = 2π - x`. -/
theorem distTwoPiZ_eq_two_pi_sub_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc Real.pi (2 * Real.pi)) :
    distTwoPiZ x = 2 * Real.pi - x := by
  obtain ⟨hx₁, hx₂⟩ := hx
  have hy : |x - 2 * Real.pi| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  have hper := distTwoPiZ_periodic (x - 2 * Real.pi)
  rw [sub_add_cancel] at hper
  rw [hper, distTwoPiZ_eq_abs_of_abs_le_pi hy, abs_of_nonpos (by linarith)]
  ring

/-! ### 3. Quantitative Scaled Bounds for `fejerKernel` -/

private lemma exp_neg_sq_le_sin_div {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 5 / 2) :
    Real.exp (-u ^ 2) ≤ Real.sin u / u := by
  by_cases hu3 : u ^ 2 ≤ 3
  · have hsin : 1 - u ^ 2 / 6 < Real.sin u / u := by
      have h := Real.sin_gt_sub_cube hu₀
      rw [lt_div_iff₀ hu₀]
      linarith
    set t : ℝ := u ^ 2 / 6
    have ht₀ : 0 < t := by positivity
    have ht₁ : t ≤ 1 / 2 := by
      simp only [t]
      linarith
    have hexp2t : 1 ≤ (1 - t) * Real.exp (2 * t) := by
      have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
      have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
    have hexp_le : Real.exp (-2 * t) ≤ 1 - t := by
      have hmul := mul_le_mul_of_nonneg_right hexp2t (Real.exp_pos (-2 * t)).le
      rwa [one_mul, mul_assoc, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero,
        mul_one] at hmul
    have hexp_u : Real.exp (-u ^ 2) ≤ Real.exp (-2 * t) := by
      apply Real.exp_le_exp.mpr
      have hu_sq_pos : 0 < u ^ 2 := sq_pos_of_pos hu₀
      simp only [t]
      linarith
    exact (hexp_u.trans hexp_le).trans hsin.le
  · push Not at hu3
    have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_lo : 3 < Real.pi := Real.pi_gt_three
    have hpi2_lt : Real.pi / 2 < u := by nlinarith
    have hsub_nonneg : 0 ≤ Real.pi - u := by linarith
    have hsub_le : Real.pi - u ≤ Real.pi / 2 := by linarith
    have hjordan : 2 / Real.pi * (Real.pi - u) ≤ Real.sin u := by
      rw [← Real.sin_pi_sub]
      exact Real.mul_le_sin hsub_nonneg hsub_le
    have hsin_ge : (1 / 4 : ℝ) ≤ Real.sin u := by
      have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]
        linarith
      have hpu : (1 / 2 : ℝ) ≤ Real.pi - u := by linarith
      have hprod : (1 / 4 : ℝ) ≤ 2 / Real.pi * (Real.pi - u) := by nlinarith
      exact hprod.trans hjordan
    have hquot : (1 / 10 : ℝ) ≤ Real.sin u / u := by
      rw [le_div_iff₀ hu₀]
      linarith
    have hexp3 : (10 : ℝ) < Real.exp 3 := by
      have he : (2.2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2.2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact lt_trans (by norm_num) hpow
    have hexp_lt : Real.exp (-u ^ 2) ≤ 1 / 10 := by
      have h1 : Real.exp (-u ^ 2) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-3) ≤ 1 / 10 := by
        rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 3) (by norm_num)]
        exact hexp3.le
      exact h1.trans h2
    exact hexp_lt.trans hquot

/-- Gaussian lower bound on the central peak of `fejerKernel`: for `20 ≤ m` and
`|x| ≤ 5 / m`, `m exp(-(1 / 2) m² x²) ≤ Φ_m(x)`. -/
theorem fejerKernel_peak_lower {m : ℕ} (hm : 20 ≤ m) {x : ℝ} (hx : |x| ≤ 5 / (m : ℝ)) :
    (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * (m : ℝ) ^ 2 * x ^ 2) ≤ fejerKernel m x := by
  rcases eq_or_ne x 0 with rfl | hx_ne
  · simp [fejerKernel_zero (by omega : 1 ≤ m)]
  wlog hx_pos : 0 < x generalizing x
  · have hneg_pos : 0 < -x := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · linarith
      · exact absurd hgt hx_pos
    simpa using this (by simpa using hx) (neg_ne_zero.mpr hx_ne) hneg_pos
  rw [abs_of_pos hx_pos] at hx
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set u : ℝ := (m : ℝ) * x / 2
  have hu₀ : 0 < u := by positivity
  have hu₁ : u ≤ 5 / 2 := by
    simp only [u]
    have hmx : (m : ℝ) * x ≤ 5 := (le_div_iff₀' hm_pos).mp hx
    linarith
  have hv_pos : 0 < x / 2 := by positivity
  have hv_lt_pi : x / 2 < Real.pi := by
    have hv_le : x / 2 ≤ 1 / 8 := by
      have hx_le : x ≤ 5 / 20 :=
        hx.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm20)
      linarith
    linarith [Real.pi_gt_three]
  have hsin_v_pos : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi hv_pos hv_lt_pi
  have hsin_v_le : Real.sin (x / 2) ≤ u / (m : ℝ) := by
    have hxv : x / 2 = u / (m : ℝ) := by simp only [u]; field_simp [hm_pos.ne']
    rw [← hxv]
    exact Real.sin_le hv_pos.le
  have hsin_u_nonneg : 0 ≤ Real.sin u :=
    (Real.sin_pos_of_pos_of_lt_pi hu₀ (by linarith [Real.pi_gt_three])).le
  have hquot_le : Real.sin u / (u / (m : ℝ)) ≤ Real.sin u / Real.sin (x / 2) :=
    div_le_div_of_nonneg_left hsin_u_nonneg hsin_v_pos hsin_v_le
  have hcore := exp_neg_sq_le_sin_div hu₀ hu₁
  have hsq : Real.exp (-(1 / 2 : ℝ) * (m : ℝ) ^ 2 * x ^ 2) ≤ (Real.sin u / u) ^ 2 := by
    have hexp_eq :
        Real.exp (-(1 / 2 : ℝ) * (m : ℝ) ^ 2 * x ^ 2) = (Real.exp (-u ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      simp only [u]
      ring
    rw [hexp_eq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hcore 2
  rw [fejerKernel_eq_div_sin_sq (by omega : 1 ≤ m) hsin_v_pos.ne']
  calc
    (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * (m : ℝ) ^ 2 * x ^ 2)
        ≤ (m : ℝ) * (Real.sin u / u) ^ 2 := mul_le_mul_of_nonneg_left hsq hm_pos.le
    _ = (1 / (m : ℝ)) * (Real.sin u / (u / (m : ℝ))) ^ 2 := by
        field_simp [hm_pos.ne']
    _ ≤ (1 / (m : ℝ)) * (Real.sin u / Real.sin (x / 2)) ^ 2 := by
        gcongr

private lemma cos_le_taylor_four {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let g₁ : ℝ → ℝ := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s
  have hmono : MonotoneOn g₁ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hs
    have hd : deriv g₁ s = Real.sin s - (s - s ^ 3 / 6) := by
      simp (disch := fun_prop) [g₁]
      ring
    rw [hd]
    linarith [Real.sin_ge_sub_cube hs.le]
  have h0 : g₁ 0 ≤ g₁ t := hmono (by simp) ht ht
  simp only [g₁, Real.cos_zero] at h0
  linarith

private lemma sin_le_taylor_five {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  let g₂ : ℝ → ℝ := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s
  have hmono : MonotoneOn g₂ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hs
    have hd : deriv g₂ s = 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s := by
      simp (disch := fun_prop) [g₂]
      ring
    rw [hd]
    linarith [cos_le_taylor_four hs.le]
  have h0 : g₂ 0 ≤ g₂ u := hmono (by simp) hu hu
  simp only [g₂, Real.sin_zero] at h0
  linarith

/-- Gaussian upper bound on the central peak of `fejerKernel`: for `20 ≤ m` and
`|x| ≤ 5 / m`, `Φ_m(x) ≤ m exp(-(1 / 20) m² x²)`. -/
theorem fejerKernel_peak_upper {m : ℕ} (hm : 20 ≤ m) {x : ℝ} (hx : |x| ≤ 5 / (m : ℝ)) :
    fejerKernel m x ≤ (m : ℝ) * Real.exp (-(1 / 20 : ℝ) * (m : ℝ) ^ 2 * x ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx_ne
  · simp [fejerKernel_zero (by omega : 1 ≤ m)]
  wlog hx_pos : 0 < x generalizing x
  · have hneg_pos : 0 < -x := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · linarith
      · exact absurd hgt hx_pos
    simpa using this (by simpa using hx) (neg_ne_zero.mpr hx_ne) hneg_pos
  rw [abs_of_pos hx_pos] at hx
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set u : ℝ := (m : ℝ) * x / 2
  set v : ℝ := x / 2
  have hu₀ : 0 < u := by positivity
  have hu₁ : u ≤ 5 / 2 := by
    simp only [u]
    have hmx : (m : ℝ) * x ≤ 5 := (le_div_iff₀' hm_pos).mp hx
    linarith
  have hv₀ : 0 < v := by positivity
  have hv_le_u : v ≤ u / 20 := by
    have hvu : v = u / (m : ℝ) := by simp only [u, v]; field_simp [hm_pos.ne']
    rw [hvu]
    exact div_le_div_of_nonneg_left hu₀.le (by norm_num) hm20
  have hv₁ : v ≤ 1 / 8 := by linarith
  have hsin_u_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu₀ (by linarith [Real.pi_gt_three])
  have hsin_u_div : Real.sin u / u ≤ Real.exp (-(11 / 96 : ℝ) * u ^ 2) := by
    have htay : Real.sin u / u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120 := by
      rw [div_le_iff₀ hu₀]
      linarith [sin_le_taylor_five hu₀.le]
    have hquad : 1 - u ^ 2 / 6 + u ^ 4 / 120 ≤ 1 - (11 / 96 : ℝ) * u ^ 2 := by
      have hu_sq : u ^ 2 ≤ 25 / 4 := by nlinarith
      nlinarith
    have hexp : 1 - (11 / 96 : ℝ) * u ^ 2 ≤ Real.exp (-(11 / 96 : ℝ) * u ^ 2) := by
      linarith [Real.add_one_le_exp (-(11 / 96 : ℝ) * u ^ 2)]
    exact (htay.trans hquad).trans hexp
  have hsub_pos : 0 < 1 - v ^ 2 / 6 := by nlinarith
  have hsin_v_gt : v * (1 - v ^ 2 / 6) < Real.sin v := by
    linarith [Real.sin_gt_sub_cube hv₀]
  have hsin_v_pos : 0 < Real.sin v := lt_trans (mul_pos hv₀ hsub_pos) hsin_v_gt
  have hv_div : v / Real.sin v ≤ Real.exp (u ^ 2 / 1200) := by
    have h1 : v / Real.sin v ≤ 1 / (1 - v ^ 2 / 6) := by
      have h := div_le_div_of_nonneg_left hv₀.le (mul_pos hv₀ hsub_pos) hsin_v_gt.le
      have hrhs : v / (v * (1 - v ^ 2 / 6)) = 1 / (1 - v ^ 2 / 6) := by
        field_simp [hv₀.ne', hsub_pos.ne']
      rwa [hrhs] at h
    have h2 : 1 / (1 - v ^ 2 / 6) ≤ 1 + v ^ 2 / 3 := by
      rw [div_le_iff₀ hsub_pos]
      have hv_sq_pos : 0 < v ^ 2 := sq_pos_of_pos hv₀
      have hv_sq_le : v ^ 2 ≤ 1 / 64 := by nlinarith
      nlinarith
    have h3 : 1 + v ^ 2 / 3 ≤ Real.exp (v ^ 2 / 3) := by
      linarith [Real.add_one_le_exp (v ^ 2 / 3)]
    have h4 : Real.exp (v ^ 2 / 3) ≤ Real.exp (u ^ 2 / 1200) := by
      apply Real.exp_le_exp.mpr
      have hv_sq : v ^ 2 ≤ (u / 20) ^ 2 := pow_le_pow_left₀ hv₀.le hv_le_u 2
      linarith
    exact ((h1.trans h2).trans h3).trans h4
  have hprod :
      (Real.sin u / u) * (v / Real.sin v) ≤ Real.exp (-(91 / 400 : ℝ) * u ^ 2 / 2) := by
    have hmul :=
      mul_le_mul hsin_u_div hv_div (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    refine hmul.trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hsq :
      ((Real.sin u / u) * (v / Real.sin v)) ^ 2 ≤
        Real.exp (-(1 / 20 : ℝ) * (m : ℝ) ^ 2 * x ^ 2) := by
    have hpow := pow_le_pow_left₀ (by positivity) hprod 2
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hu_sq : u ^ 2 = (m : ℝ) ^ 2 * x ^ 2 / 4 := by simp only [u]; ring
    nlinarith [sq_nonneg ((m : ℝ) * x)]
  rw [fejerKernel_eq_div_sin_sq (by omega : 1 ≤ m) hsin_v_pos.ne']
  have hid :
      (1 / (m : ℝ)) * (Real.sin u / Real.sin v) ^ 2 =
        (m : ℝ) * ((Real.sin u / u) * (v / Real.sin v)) ^ 2 := by
    simp only [u, v]
    field_simp [hm_pos.ne', hx_pos.ne', hsin_v_pos.ne']
  rw [hid]
  exact mul_le_mul_of_nonneg_left hsq hm_pos.le

/-- Transition-regime upper bound on `fejerKernel`: for `20 ≤ m` and
`5 / m ≤ |x| ≤ 20 / m`, `Φ_m(x) ≤ (6 / 25) m`. -/
theorem fejerKernel_transition_le {m : ℕ} (hm : 20 ≤ m) {x : ℝ}
    (hx₁ : 5 / (m : ℝ) ≤ |x|) (hx₂ : |x| ≤ 20 / (m : ℝ)) :
    fejerKernel m x ≤ (6 / 25 : ℝ) * (m : ℝ) := by
  wlog hx_nonneg : 0 ≤ x generalizing x
  · push Not at hx_nonneg
    simpa using @this (-x) (by simpa using hx₁) (by simpa using hx₂) (by linarith)
  rw [abs_of_nonneg hx_nonneg] at hx₁ hx₂
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hv_pos : 0 < x / 2 := by
    have : 0 < 5 / (m : ℝ) := by positivity
    linarith
  have hv_le : x / 2 ≤ 1 / 2 := by
    have hx_le : x ≤ 20 / 20 :=
      hx₂.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm20)
    linarith
  have hsin_ge : 25 / (12 * (m : ℝ)) ≤ Real.sin (x / 2) := by
    have hcube := Real.sin_gt_sub_cube hv_pos
    have hv_sq : (x / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hlin : (5 / 12 : ℝ) * x ≤ x / 2 - (x / 2) ^ 3 / 6 := by nlinarith
    have hx_bound : 25 / (12 * (m : ℝ)) ≤ (5 / 12 : ℝ) * x := by
      have : (5 / 12 : ℝ) * (5 / (m : ℝ)) ≤ (5 / 12 : ℝ) * x :=
        mul_le_mul_of_nonneg_left hx₁ (by norm_num)
      linarith [show (5 / 12 : ℝ) * (5 / (m : ℝ)) = 25 / (12 * (m : ℝ)) by ring]
    linarith
  have hsin_sq : (25 / (12 * (m : ℝ))) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin_ge 2
  have hfej_nonneg : 0 ≤ fejerKernel m x := fejerKernel_nonneg (by omega) x
  have hmul :
      (625 / (144 * (m : ℝ))) * fejerKernel m x ≤ 1 := by
    calc
      (625 / (144 * (m : ℝ))) * fejerKernel m x
          = (m : ℝ) * (25 / (12 * (m : ℝ))) ^ 2 * fejerKernel m x := by
              field_simp [hm_pos.ne']; ring
      _ ≤ (m : ℝ) * Real.sin (x / 2) ^ 2 * fejerKernel m x := by
              gcongr
      _ = Real.sin ((m : ℝ) * x / 2) ^ 2 := mul_sin_sq_fejerKernel (by omega) x
      _ ≤ 1 := Real.sin_sq_le_one _
  have hbound : fejerKernel m x ≤ (144 / 625 : ℝ) * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hmul (show 0 ≤ (144 / 625 : ℝ) * (m : ℝ) by positivity)
    have hlhs :
        (144 / 625 : ℝ) * (m : ℝ) * ((625 / (144 * (m : ℝ))) * fejerKernel m x) =
          fejerKernel m x := by
      field_simp [hm_pos.ne']
    linarith
  have hcoef : (144 / 625 : ℝ) * (m : ℝ) ≤ (6 / 25 : ℝ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by norm_num) hm_pos.le
  exact hbound.trans hcoef

/-- Periodic tail upper bound on `fejerKernel`: for `20 ≤ m` and
`20 / m ≤ distTwoPiZ x ≤ π`, `Φ_m(x) ≤ (π² / 400) m`. -/
theorem fejerKernel_tail_le {m : ℕ} (hm : 20 ≤ m) {x : ℝ}
    (hx₁ : 20 / (m : ℝ) ≤ distTwoPiZ x) (hx₂ : distTwoPiZ x ≤ Real.pi) :
    fejerKernel m x ≤ (Real.pi ^ 2 / 400) * (m : ℝ) := by
  obtain ⟨k, hk⟩ := exists_abs_sub_two_pi_int_eq_distTwoPiZ x
  set y : ℝ := x - 2 * Real.pi * (k : ℝ)
  have hx_eq : fejerKernel m x = fejerKernel m y := by
    have hshift : x = y + 2 * Real.pi * (k : ℝ) := by simp [y]
    rw [hshift, fejerKernel_add_two_pi_int_mul]
  rw [hx_eq]
  have hy₁ : 20 / (m : ℝ) ≤ |y| := hk.symm ▸ hx₁
  have hy₂ : |y| ≤ Real.pi := hk.symm ▸ hx₂
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hy_half : |y / 2| ≤ Real.pi / 2 := by
    rw [abs_div, Nat.abs_ofNat]
    linarith
  have hjordan : 20 / (Real.pi * (m : ℝ)) ≤ |Real.sin (y / 2)| := by
    have h1 := Real.mul_abs_le_abs_sin hy_half
    rw [abs_div, Nat.abs_ofNat] at h1
    have h2 : 20 / (Real.pi * (m : ℝ)) ≤ 2 / Real.pi * (|y| / 2) := by
      have : (1 / Real.pi) * (20 / (m : ℝ)) ≤ (1 / Real.pi) * |y| :=
        mul_le_mul_of_nonneg_left hy₁ (by positivity)
      linarith [show (1 / Real.pi) * (20 / (m : ℝ)) = 20 / (Real.pi * (m : ℝ)) by ring,
        show (1 / Real.pi) * |y| = 2 / Real.pi * (|y| / 2) by ring]
    exact h2.trans h1
  have hsin_sq : (20 / (Real.pi * (m : ℝ))) ^ 2 ≤ Real.sin (y / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (y / 2))]
    exact pow_le_pow_left₀ (by positivity) hjordan 2
  have hfej_nonneg : 0 ≤ fejerKernel m y := fejerKernel_nonneg (by omega) y
  have hmul : (400 / (Real.pi ^ 2 * (m : ℝ))) * fejerKernel m y ≤ 1 := by
    calc
      (400 / (Real.pi ^ 2 * (m : ℝ))) * fejerKernel m y
          = (m : ℝ) * (20 / (Real.pi * (m : ℝ))) ^ 2 * fejerKernel m y := by
              field_simp [hm_pos.ne', hpi_pos.ne']; ring
      _ ≤ (m : ℝ) * Real.sin (y / 2) ^ 2 * fejerKernel m y := by
              gcongr
      _ = Real.sin ((m : ℝ) * y / 2) ^ 2 := mul_sin_sq_fejerKernel (by omega) y
      _ ≤ 1 := Real.sin_sq_le_one _
  have h :=
    mul_le_mul_of_nonneg_left hmul (show 0 ≤ (Real.pi ^ 2 / 400) * (m : ℝ) by positivity)
  have hlhs :
      (Real.pi ^ 2 / 400) * (m : ℝ) * ((400 / (Real.pi ^ 2 * (m : ℝ))) * fejerKernel m y) =
        fejerKernel m y := by
    field_simp [hm_pos.ne', hpi_pos.ne']
  linarith

/-- Joint three-regime scaled Fejér kernel bounds (two-sided Gaussian peak on `|x| ≤ 5 / m`,
transition cap `(6 / 25) m` on `5 / m ≤ |x| ≤ 20 / m`, and periodic tail cap `(π² / 400) m` on
`20 / m ≤ distTwoPiZ x ≤ π`). -/
theorem exists_scaled_fejerKernel_bounds :
    ∃ (a₁ a₂ : ℝ) (m₀ : ℕ), 0 < a₁ ∧ a₁ < a₂ ∧ ∀ m ≥ m₀,
      (∀ x : ℝ, |x| ≤ 5 / (m : ℝ) →
        (m : ℝ) * Real.exp (-a₂ * (m : ℝ) ^ 2 * x ^ 2) ≤ fejerKernel m x ∧
          fejerKernel m x ≤ (m : ℝ) * Real.exp (-a₁ * (m : ℝ) ^ 2 * x ^ 2)) ∧
      (∀ x : ℝ, 5 / (m : ℝ) ≤ |x| → |x| ≤ 20 / (m : ℝ) →
        fejerKernel m x ≤ (6 / 25 : ℝ) * (m : ℝ)) ∧
      (∀ x : ℝ, 20 / (m : ℝ) ≤ distTwoPiZ x → distTwoPiZ x ≤ Real.pi →
        fejerKernel m x ≤ (Real.pi ^ 2 / 400) * (m : ℝ)) := by
  refine ⟨1 / 20, 1 / 2, 20, by norm_num, by norm_num, fun m hm ↦ ⟨fun x hx ↦ ⟨?_, ?_⟩,
    fun x hx₁ hx₂ ↦ fejerKernel_transition_le hm hx₁ hx₂,
    fun x hx₁ hx₂ ↦ fejerKernel_tail_le hm hx₁ hx₂⟩⟩
  · simpa using fejerKernel_peak_lower hm hx
  · simpa using fejerKernel_peak_upper hm hx

end Papers.arxiv_2604_26304
