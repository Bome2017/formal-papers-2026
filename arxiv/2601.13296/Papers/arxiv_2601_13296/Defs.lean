module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Rusu, Gabriela Ileana Sebe, and Dan Lascu, "Limit Theorems for $\theta$-expansions and the
Failure of the Strong Law", arXiv:2601.13296 (arXiv:2601.13296v1),
https://arxiv.org/abs/2601.13296. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Invariant Measure for $\theta$-Expansions

This module establishes the foundational objects of the $\theta$-expansion dynamical system on
$[0, \theta]$, where $\theta \in (0, 1]$ satisfies $\theta^2 = 1/m$ for a positive integer
$m \ge 1$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_13296.thetaGaussMap`, `Papers.arxiv_2601_13296.thetaDigit`,
  `Papers.arxiv_2601_13296.thetaCylinder1`, `Papers.arxiv_2601_13296.thetaDigitSum`,
  `Papers.arxiv_2601_13296.thetaDigitMax`: the generalized Gauss map $T_\theta$, 1-indexed
  partial-quotient digits $\ell_n(x)$, rank-1 cylinders $I_\theta(i)$, digit sums
  $S_{n,\theta}(x)$, and maximal digits $L_{n,\theta}(x)$, together with measurability, range
  bounds, shift identities, and partition lemmas.
- `Papers.arxiv_2601_13296.thetaGaussDensity`, `Papers.arxiv_2601_13296.thetaGaussMeasure`,
  `Papers.arxiv_2601_13296.isProbabilityMeasure_thetaGaussMeasure`: the invariant density
  $h_\theta(x) = \theta / (\log(1 + \theta^2)(1 + \theta x))$ and Borel probability measure
  $\gamma_\theta$ supported on $[0, \theta]$.

## Source correspondence

- Source paper: `RSL-2025.tex` (`arXiv:2601.13296v1`):
  - Section 1.1 (`RSL-2025.tex:70-98`): `Papers.arxiv_2601_13296.thetaGaussMap`,
    `Papers.arxiv_2601_13296.thetaDigit`, Equation (1.1)
    (`Papers.arxiv_2601_13296.thetaCylinder1`).
  - Definition 1.2 (`RSL-2025.tex:102-112`):
    `Papers.arxiv_2601_13296.thetaGaussDensity`,
    `Papers.arxiv_2601_13296.thetaGaussMeasure`,
    `Papers.arxiv_2601_13296.isProbabilityMeasure_thetaGaussMeasure`.
  - Section 1.1 (`RSL-2025.tex:122-127`): `Papers.arxiv_2601_13296.thetaDigitSum`,
    `Papers.arxiv_2601_13296.thetaDigitMax`.
-/

public section

namespace Papers.arxiv_2601_13296

open Function MeasureTheory Set
open scoped ENNReal

/-! ### 1. Generalized Gauss Map `thetaGaussMap` -/

section ThetaGaussMap

/-- The generalized Gauss map $T_\theta(x) = 1/x - \theta \lfloor 1/(\theta x)\rfloor$ for
$x \ne 0$, and $T_\theta(0) = 0$. -/
noncomputable def thetaGaussMap (θ x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 / x - θ * (⌊1 / (θ * x)⌋ : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaGaussMap`. -/
theorem thetaGaussMap_def (θ x : ℝ) :
    thetaGaussMap θ x = if x = 0 then 0 else 1 / x - θ * (⌊1 / (θ * x)⌋ : ℝ) := by rfl

@[simp, grind =]
theorem thetaGaussMap_zero (θ : ℝ) : thetaGaussMap θ 0 = 0 := by simp [thetaGaussMap_def]

/-- Evaluation of `thetaGaussMap θ x` for `x ≠ 0`. -/
theorem thetaGaussMap_of_ne_zero {θ x : ℝ} (hx : x ≠ 0) :
    thetaGaussMap θ x = 1 / x - θ * (⌊1 / (θ * x)⌋ : ℝ) := by simp [thetaGaussMap_def, hx]

/-- Fractional-part representation `thetaGaussMap θ x = θ * Int.fract (1 / (θ * x))` for
`θ ≠ 0`. -/
theorem thetaGaussMap_eq_mul_fract {θ : ℝ} (hθ : θ ≠ 0) (x : ℝ) :
    thetaGaussMap θ x = θ * Int.fract (1 / (θ * x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [thetaGaussMap_of_ne_zero hx, Int.fract, mul_sub]
    congr 1; field_simp [hθ, hx]

/-- Global Borel measurability of `thetaGaussMap θ`. -/
theorem measurable_thetaGaussMap (θ : ℝ) : Measurable (thetaGaussMap θ) := by
  have h : thetaGaussMap θ = fun x ↦ if x = 0 then 0 else 1 / x - θ * (⌊1 / (θ * x)⌋ : ℝ) :=
    funext (thetaGaussMap_def θ)
  rw [h]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.div measurable_id).sub (measurable_const.mul
      ((measurable_of_countable Int.cast).comp
        (measurable_const.div (measurable_const.mul measurable_id)).floor)))

/-- For `0 < θ`, every value of `thetaGaussMap θ` is nonnegative. -/
theorem thetaGaussMap_nonneg {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 ≤ thetaGaussMap θ x := by
  rw [thetaGaussMap_eq_mul_fract hθ.ne']
  exact mul_nonneg hθ.le (Int.fract_nonneg _)

/-- For `0 < θ`, every value of `thetaGaussMap θ` is strictly less than `θ`. -/
theorem thetaGaussMap_lt {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : thetaGaussMap θ x < θ := by
  rw [thetaGaussMap_eq_mul_fract hθ.ne']
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hθ

/-- For `0 < θ`, `thetaGaussMap θ` maps every real number into `[0, θ)`. -/
theorem thetaGaussMap_mem_Ico {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : thetaGaussMap θ x ∈ Set.Ico 0 θ :=
  ⟨thetaGaussMap_nonneg hθ x, thetaGaussMap_lt hθ x⟩

/-- For `0 < θ`, `thetaGaussMap θ` maps every real number into `[0, θ]`. -/
theorem thetaGaussMap_mem_Icc {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : thetaGaussMap θ x ∈ Set.Icc 0 θ :=
  ⟨thetaGaussMap_nonneg hθ x, (thetaGaussMap_lt hθ x).le⟩

end ThetaGaussMap

/-! ### 2. Digits `thetaDigit` -/

section ThetaDigit

/-- The 1-indexed partial-quotient digit
$\ell_n(x) = \lfloor 1 / (\theta T_\theta^{n-1}(x)) \rfloor$ for `n ≥ 1`, and `0` for `n = 0`. -/
noncomputable def thetaDigit (θ : ℝ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | k + 1, x => (⌊1 / (θ * (thetaGaussMap θ)^[k] x)⌋).toNat

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaDigit`. -/
theorem thetaDigit_def (θ : ℝ) (n : ℕ) (x : ℝ) :
    thetaDigit θ n x = match n with
      | 0 => 0
      | k + 1 => (⌊1 / (θ * (thetaGaussMap θ)^[k] x)⌋).toNat := by cases n <;> rfl

@[simp, grind =]
theorem thetaDigit_zero_left (θ : ℝ) (x : ℝ) : thetaDigit θ 0 x = 0 := by simp [thetaDigit_def]

@[simp, grind =]
theorem thetaDigit_zero_right (θ : ℝ) (n : ℕ) : thetaDigit θ n 0 = 0 := by
  cases n with
  | zero => exact thetaDigit_zero_left θ 0
  | succ k => rw [thetaDigit_def]; simp [Function.iterate_fixed (thetaGaussMap_zero θ)]

/-- Successor unfolding `thetaDigit θ (k + 1) x`. -/
theorem thetaDigit_succ (θ : ℝ) (k : ℕ) (x : ℝ) :
    thetaDigit θ (k + 1) x = (⌊1 / (θ * (thetaGaussMap θ)^[k] x)⌋).toNat := by rfl

/-- First-digit formula `thetaDigit θ 1 x = (⌊1 / (θ * x)⌋).toNat`. -/
theorem thetaDigit_one (θ : ℝ) (x : ℝ) : thetaDigit θ 1 x = (⌊1 / (θ * x)⌋).toNat := by rfl

/-- One-step shift identity `thetaDigit θ (n + 1) x = thetaDigit θ 1 ((thetaGaussMap θ)^[n] x)`. -/
theorem thetaDigit_add_one_eq_comp (θ : ℝ) (n : ℕ) (x : ℝ) :
    thetaDigit θ (n + 1) x = thetaDigit θ 1 ((thetaGaussMap θ)^[n] x) := by rfl

/-- General shift identity `thetaDigit θ (k + n) x = thetaDigit θ k ((thetaGaussMap θ)^[n] x)` for
`1 ≤ k`. -/
theorem thetaDigit_add (θ : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (x : ℝ) :
    thetaDigit θ (k + n) x = thetaDigit θ k ((thetaGaussMap θ)^[n] x) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_right_comm, thetaDigit_succ, thetaDigit_succ, Function.iterate_add_apply]

/-- Global Borel measurability of `thetaDigit θ n`. -/
theorem measurable_thetaDigit (θ : ℝ) (n : ℕ) : Measurable (thetaDigit θ n) := by
  cases n with
  | zero =>
    have h0 : thetaDigit θ 0 = fun _ ↦ 0 := funext (thetaDigit_zero_left θ)
    rw [h0]; exact measurable_const
  | succ k =>
    have h : thetaDigit θ (k + 1) =
        fun x ↦ (⌊1 / (θ * (thetaGaussMap θ)^[k] x)⌋).toNat :=
      funext (thetaDigit_succ θ k)
    rw [h]
    exact (measurable_of_countable Int.toNat).comp
      (measurable_const.div (measurable_const.mul ((measurable_thetaGaussMap θ).iterate k))).floor

end ThetaDigit

/-! ### 3. Rank-1 Cylinders `thetaCylinder1` -/

section ThetaCylinder1

/-- Rank-1 cylinder $I_\theta(i) = (1 / (\theta (i + 1)), 1 / (\theta i)]$. -/
noncomputable def thetaCylinder1 (θ : ℝ) (i : ℕ) : Set ℝ :=
  Set.Ioc (1 / (θ * ((i : ℝ) + 1))) (1 / (θ * (i : ℝ)))

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaCylinder1`. -/
theorem thetaCylinder1_def (θ : ℝ) (i : ℕ) :
    thetaCylinder1 θ i = Set.Ioc (1 / (θ * ((i : ℝ) + 1))) (1 / (θ * (i : ℝ))) := by rfl

@[simp, grind =]
theorem mem_thetaCylinder1_iff (θ : ℝ) (i : ℕ) (x : ℝ) :
    x ∈ thetaCylinder1 θ i ↔ 1 / (θ * ((i : ℝ) + 1)) < x ∧ x ≤ 1 / (θ * (i : ℝ)) := by
  rw [thetaCylinder1_def, Set.mem_Ioc]

/-- Borel measurability of `thetaCylinder1 θ i`. -/
theorem measurableSet_thetaCylinder1 (θ : ℝ) (i : ℕ) : MeasurableSet (thetaCylinder1 θ i) := by
  rw [thetaCylinder1_def]; exact measurableSet_Ioc

/-- Exact cylinder characterization for the first digit (`0 < θ`, `1 ≤ i`):
`thetaDigit θ 1 x = i ↔ x ∈ thetaCylinder1 θ i`, valid for all `x : ℝ`. -/
theorem thetaDigit_one_eq_iff_mem_thetaCylinder1 {θ : ℝ} (hθ : 0 < θ) {i : ℕ} (hi : 1 ≤ i)
    (x : ℝ) : thetaDigit θ 1 x = i ↔ x ∈ thetaCylinder1 θ i := by
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  rw [thetaDigit_one, mem_thetaCylinder1_iff]
  rcases le_or_gt x 0 with hxle | hxpos
  · have hfl : ⌊1 / (θ * x)⌋ ≤ 0 := Int.floor_nonpos
      (div_nonpos_of_nonneg_of_nonpos zero_le_one (mul_nonpos_of_nonneg_of_nonpos hθ.le hxle))
    have hto : (⌊1 / (θ * x)⌋).toNat = 0 := Int.toNat_of_nonpos hfl
    have hpos_lo : 0 < 1 / (θ * ((i : ℝ) + 1)) := div_pos one_pos (mul_pos hθ hi1)
    exact ⟨fun heq ↦ by omega, fun ⟨hgt, _⟩ ↦ by linarith⟩
  · have hθx : 0 < θ * x := mul_pos hθ hxpos
    have hfl_nn : 0 ≤ ⌊1 / (θ * x)⌋ := Int.floor_nonneg.mpr (div_nonneg zero_le_one hθx.le)
    rw [← Int.ofNat_inj, Int.toNat_of_nonneg hfl_nn, Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ (mul_pos hθ hi1)).mpr (by linarith [(div_lt_iff₀ hθx).mp h2]),
        (le_div_iff₀ (mul_pos hθ hi0)).mpr (by linarith [(le_div_iff₀ hθx).mp h1])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(le_div_iff₀ hθx).mpr (by linarith [(le_div_iff₀ (mul_pos hθ hi0)).mp h2]),
        (div_lt_iff₀ hθx).mpr (by linarith [(div_lt_iff₀ (mul_pos hθ hi1)).mp h1])⟩

/-- Exact sublevel characterization for the first digit (`0 < θ`, `1 ≤ k`):
`k ≤ thetaDigit θ 1 x ↔ x ∈ Set.Ioc 0 (1 / (θ * k))`, valid for all `x : ℝ`. -/
theorem thetaDigit_one_ge_iff_mem_Ioc {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    k ≤ thetaDigit θ 1 x ↔ x ∈ Set.Ioc 0 (1 / (θ * (k : ℝ))) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [thetaDigit_one, Set.mem_Ioc]
  rcases le_or_gt x 0 with hxle | hxpos
  · have hfl : ⌊1 / (θ * x)⌋ ≤ 0 := Int.floor_nonpos
      (div_nonpos_of_nonneg_of_nonpos zero_le_one (mul_nonpos_of_nonneg_of_nonpos hθ.le hxle))
    have hto : (⌊1 / (θ * x)⌋).toNat = 0 := Int.toNat_of_nonpos hfl
    exact ⟨fun hle ↦ by omega, fun ⟨hpos, _⟩ ↦ by linarith⟩
  · have hθx : 0 < θ * x := mul_pos hθ hxpos
    have hfl_nn : 0 ≤ ⌊1 / (θ * x)⌋ := Int.floor_nonneg.mpr (div_nonneg zero_le_one hθx.le)
    rw [← Int.ofNat_le, Int.toNat_of_nonneg hfl_nn, Int.le_floor, Int.cast_natCast,
      le_div_iff₀ hθx, le_div_iff₀ (mul_pos hθ hk0)]
    exact ⟨fun hle ↦ ⟨hxpos, by linarith⟩, fun ⟨_, hle⟩ ↦ by linarith⟩

/-- Explicit formula `thetaGaussMap θ x = 1 / x - θ * i` on `thetaCylinder1 θ i` (`0 < θ`,
`1 ≤ i`). -/
theorem thetaGaussMap_eq_sub_on_thetaCylinder1 {θ : ℝ} (hθ : 0 < θ) {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ thetaCylinder1 θ i) : thetaGaussMap θ x = 1 / x - θ * (i : ℝ) := by
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hxpos : 0 < x := lt_trans (div_pos one_pos (mul_pos hθ hi1)) hx.1
  have hdig : thetaDigit θ 1 x = i := (thetaDigit_one_eq_iff_mem_thetaCylinder1 hθ hi x).mpr hx
  have hfl_nn : 0 ≤ ⌊1 / (θ * x)⌋ :=
    Int.floor_nonneg.mpr (div_nonneg zero_le_one (mul_pos hθ hxpos).le)
  have hfl : (⌊1 / (θ * x)⌋ : ℝ) = (i : ℝ) := by
    rw [thetaDigit_one] at hdig
    exact_mod_cast (show ⌊1 / (θ * x)⌋ = (i : ℤ) by rw [← hdig, Int.toNat_of_nonneg hfl_nn])
  rw [thetaGaussMap_of_ne_zero hxpos.ne', hfl]

private lemma one_div_theta_mul_eq {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    1 / (θ * (m : ℝ)) = θ := by
  have hm0 : (m : ℝ) ≠ 0 := fun hmz ↦
    (sq_pos_of_pos hθ).ne' (by rwa [hmz, div_zero] at hθm)
  have hmθ2 : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm0]
  field_simp [hθ.ne', hm0]; nlinarith

/-- Lower bound on the first digit: for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`, and `x ∈ (0, θ]`,
we have `m ≤ thetaDigit θ 1 x`. -/
theorem le_thetaDigit_one_of_mem_Ioc {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {x : ℝ} (hx : x ∈ Set.Ioc 0 θ) : m ≤ thetaDigit θ 1 x := by
  rw [thetaDigit_one_ge_iff_mem_Ioc hθ hm x, one_div_theta_mul_eq hθ hθm]; exact hx

/-- Lower bound on the `n`-th digit (`1 ≤ n`): for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`, `x ∈ [0, θ]`,
if `(thetaGaussMap θ)^[n - 1] x ≠ 0`, then `m ≤ thetaDigit θ n x`. -/
theorem le_thetaDigit_of_iterate_ne_zero {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {x : ℝ} (hx : x ∈ Set.Icc 0 θ) {n : ℕ} (hn : 1 ≤ n)
    (hne : (thetaGaussMap θ)^[n - 1] x ≠ 0) : m ≤ thetaDigit θ n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel] at hne
  rw [thetaDigit_add_one_eq_comp]
  have hyIoc : (thetaGaussMap θ)^[k] x ∈ Set.Ioc 0 θ := by
    cases k with
    | zero =>
      simp only [Function.iterate_zero_apply] at hne ⊢
      exact ⟨lt_of_le_of_ne hx.1 hne.symm, hx.2⟩
    | succ j =>
      rw [Function.iterate_succ_apply'] at hne ⊢
      have hico := thetaGaussMap_mem_Ico hθ ((thetaGaussMap θ)^[j] x)
      exact ⟨lt_of_le_of_ne hico.1 hne.symm, hico.2.le⟩
  exact le_thetaDigit_one_of_mem_Ioc hθ hm hθm hyIoc

/-- The rank-1 cylinders `thetaCylinder1 θ i` (`i : ℕ`) are pairwise disjoint for `0 < θ`. -/
theorem pairwise_disjoint_thetaCylinder1 {θ : ℝ} (hθ : 0 < θ) :
    Pairwise (Disjoint on thetaCylinder1 θ) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
  rw [mem_thetaCylinder1_iff] at hxi hxj
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, div_zero] at hxi
    linarith [div_pos one_pos hθ]
  · have hi1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hden : 0 < θ * ((i : ℝ) + 1) := by positivity
    have hle : 1 / (θ * (j : ℝ)) ≤ 1 / (θ * ((i : ℝ) + 1)) :=
      div_le_div_of_nonneg_left zero_le_one hden (mul_le_mul_of_nonneg_left hi1 hθ.le)
    linarith

/-- Partition of `(0, θ]`: for `0 < θ`, `1 ≤ m`, and `θ ^ 2 = 1 / m`, the union of
`thetaCylinder1 θ i` over `i ≥ m` equals `Set.Ioc 0 θ`. -/
theorem iUnion_thetaCylinder1_eq_Ioc {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    (⋃ (i : ℕ) (_ : m ≤ i), thetaCylinder1 θ i) = Set.Ioc 0 θ := by
  ext x; simp only [Set.mem_iUnion, exists_prop, Set.mem_Ioc]
  constructor
  · rintro ⟨i, him, hxi⟩
    rw [mem_thetaCylinder1_iff] at hxi
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hm_pos : (0 : ℝ) < θ * (m : ℝ) := mul_pos hθ (Nat.cast_pos.mpr hm)
    have hle : 1 / (θ * (i : ℝ)) ≤ 1 / (θ * (m : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one hm_pos
        (mul_le_mul_of_nonneg_left (by exact_mod_cast him) hθ.le)
    rw [one_div_theta_mul_eq hθ hθm] at hle
    exact ⟨lt_trans (div_pos one_pos (mul_pos hθ hi_pos)) hxi.1, hxi.2.trans hle⟩
  · intro hx
    refine ⟨thetaDigit θ 1 x, le_thetaDigit_one_of_mem_Ioc hθ hm hθm hx, ?_⟩
    exact (thetaDigit_one_eq_iff_mem_thetaCylinder1 hθ
      (hm.trans (le_thetaDigit_one_of_mem_Ioc hθ hm hθm hx)) x).mp rfl

end ThetaCylinder1

/-! ### 4. Digit Sum `thetaDigitSum` and Maximal Digit `thetaDigitMax` -/

section DigitSumAndMax

/-- The partial digit sum $S_{n,\theta}(x) = \sum_{k=1}^n \ell_k(x)$. -/
noncomputable def thetaDigitSum (θ : ℝ) (n : ℕ) (x : ℝ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, thetaDigit θ k x

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaDigitSum`. -/
theorem thetaDigitSum_def (θ : ℝ) (n : ℕ) (x : ℝ) :
    thetaDigitSum θ n x = ∑ k ∈ Finset.Icc 1 n, thetaDigit θ k x := by rfl

@[simp, grind =]
theorem thetaDigitSum_zero (θ : ℝ) (x : ℝ) : thetaDigitSum θ 0 x = 0 := by simp [thetaDigitSum_def]

/-- Successor recurrence for `thetaDigitSum`. -/
theorem thetaDigitSum_succ (θ : ℝ) (n : ℕ) (x : ℝ) :
    thetaDigitSum θ (n + 1) x = thetaDigitSum θ n x + thetaDigit θ (n + 1) x := by
  rw [thetaDigitSum_def, thetaDigitSum_def]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Single-term value `thetaDigitSum θ 1 x = thetaDigit θ 1 x`. -/
theorem thetaDigitSum_one (θ : ℝ) (x : ℝ) : thetaDigitSum θ 1 x = thetaDigit θ 1 x := by
  rw [thetaDigitSum_succ, thetaDigitSum_zero, zero_add]

/-- Every digit `thetaDigit θ k x` (`1 ≤ k ≤ n`) is bounded above by `thetaDigitSum θ n x`. -/
theorem thetaDigit_le_thetaDigitSum (θ : ℝ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (x : ℝ) :
    thetaDigit θ k x ≤ thetaDigitSum θ n x := by
  rw [thetaDigitSum_def]
  exact Finset.single_le_sum (f := fun j ↦ thetaDigit θ j x) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨hk, hkn⟩)

/-- Monotonicity of `n ↦ thetaDigitSum θ n x`. -/
theorem monotone_thetaDigitSum (θ : ℝ) (x : ℝ) : Monotone (fun n ↦ thetaDigitSum θ n x) :=
  monotone_nat_of_le_succ fun n ↦ by rw [thetaDigitSum_succ]; exact Nat.le_add_right _ _

/-- Global Borel measurability of `thetaDigitSum θ n`. -/
theorem measurable_thetaDigitSum (θ : ℝ) (n : ℕ) : Measurable (thetaDigitSum θ n) := by
  have h : thetaDigitSum θ n = fun x ↦ ∑ k ∈ Finset.Icc 1 n, thetaDigit θ k x :=
    funext (thetaDigitSum_def θ n)
  rw [h]; exact Finset.measurable_sum _ fun k _ ↦ measurable_thetaDigit θ k

/-- The maximal partial-quotient digit $L_{n,\theta}(x) = \max_{1 \le k \le n} \ell_k(x)$. -/
noncomputable def thetaDigitMax (θ : ℝ) (n : ℕ) (x : ℝ) : ℕ :=
  (Finset.Icc 1 n).sup (thetaDigit θ · x)

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaDigitMax`. -/
theorem thetaDigitMax_def (θ : ℝ) (n : ℕ) (x : ℝ) :
    thetaDigitMax θ n x = (Finset.Icc 1 n).sup (thetaDigit θ · x) := by rfl

@[simp, grind =]
theorem thetaDigitMax_zero (θ : ℝ) (x : ℝ) : thetaDigitMax θ 0 x = 0 := by simp [thetaDigitMax_def]

/-- Successor recurrence for `thetaDigitMax`. -/
theorem thetaDigitMax_succ (θ : ℝ) (n : ℕ) (x : ℝ) :
    thetaDigitMax θ (n + 1) x = max (thetaDigitMax θ n x) (thetaDigit θ (n + 1) x) := by
  rw [thetaDigitMax_def, thetaDigitMax_def]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sup_insert, sup_comm]

/-- Single-term value `thetaDigitMax θ 1 x = thetaDigit θ 1 x`. -/
theorem thetaDigitMax_one (θ : ℝ) (x : ℝ) : thetaDigitMax θ 1 x = thetaDigit θ 1 x := by
  rw [thetaDigitMax_succ, thetaDigitMax_zero, Nat.zero_max]

/-- Every digit `thetaDigit θ k x` (`1 ≤ k ≤ n`) is bounded above by `thetaDigitMax θ n x`. -/
theorem thetaDigit_le_thetaDigitMax (θ : ℝ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (x : ℝ) :
    thetaDigit θ k x ≤ thetaDigitMax θ n x := by
  rw [thetaDigitMax_def]
  exact Finset.le_sup (f := (thetaDigit θ · x)) (Finset.mem_Icc.mpr ⟨hk, hkn⟩)

/-- The maximal digit is bounded above by the digit sum:
`thetaDigitMax θ n x ≤ thetaDigitSum θ n x`. -/
theorem thetaDigitMax_le_thetaDigitSum (θ : ℝ) (n : ℕ) (x : ℝ) :
    thetaDigitMax θ n x ≤ thetaDigitSum θ n x := by
  rw [thetaDigitMax_def, thetaDigitSum_def]
  exact Finset.sup_le fun k hk ↦
    Finset.single_le_sum (f := fun j ↦ thetaDigit θ j x) (fun _ _ ↦ Nat.zero_le _) hk

/-- Monotonicity of `n ↦ thetaDigitMax θ n x`. -/
theorem monotone_thetaDigitMax (θ : ℝ) (x : ℝ) : Monotone (fun n ↦ thetaDigitMax θ n x) :=
  monotone_nat_of_le_succ fun n ↦ by rw [thetaDigitMax_succ]; exact le_max_left _ _

/-- Global Borel measurability of `thetaDigitMax θ n`. -/
theorem measurable_thetaDigitMax (θ : ℝ) (n : ℕ) : Measurable (thetaDigitMax θ n) := by
  induction n with
  | zero =>
    have h0 : thetaDigitMax θ 0 = fun _ ↦ 0 := funext (thetaDigitMax_zero θ)
    rw [h0]; exact measurable_const
  | succ n ih =>
    have h : thetaDigitMax θ (n + 1) =
        fun x ↦ max (thetaDigitMax θ n x) (thetaDigit θ (n + 1) x) :=
      funext (thetaDigitMax_succ θ n)
    rw [h]; exact ih.max (measurable_thetaDigit θ (n + 1))

/-- Monotonicity of the trimmed digit sum `n ↦ thetaDigitSum θ n x - thetaDigitMax θ n x` in `ℕ`. -/
theorem thetaDigitSum_sub_thetaDigitMax_mono (θ : ℝ) (x : ℝ) :
    Monotone (fun n ↦ thetaDigitSum θ n x - thetaDigitMax θ n x) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [thetaDigitSum_succ, thetaDigitMax_succ]
    have hle := thetaDigitMax_le_thetaDigitSum θ n x
    omega

end DigitSumAndMax

/-! ### 5. Invariant Density `thetaGaussDensity` and Measure `thetaGaussMeasure` -/

section InvariantMeasure

/-- The invariant density $h_\theta(x) = \theta / (\log(1 + \theta^2)(1 + \theta x))$. -/
noncomputable def thetaGaussDensity (θ x : ℝ) : ℝ :=
  θ / (Real.log (1 + θ ^ 2) * (1 + θ * x))

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaGaussDensity`. -/
theorem thetaGaussDensity_def (θ x : ℝ) :
    thetaGaussDensity θ x = θ / (Real.log (1 + θ ^ 2) * (1 + θ * x)) := by rfl

@[simp, grind =]
theorem zero_thetaGaussDensity (x : ℝ) : thetaGaussDensity 0 x = 0 := by
  simp [thetaGaussDensity_def]

/-- Global Borel measurability of `thetaGaussDensity θ`. -/
theorem measurable_thetaGaussDensity (θ : ℝ) : Measurable (thetaGaussDensity θ) := by
  have h : thetaGaussDensity θ = fun x ↦ θ / (Real.log (1 + θ ^ 2) * (1 + θ * x)) :=
    funext (thetaGaussDensity_def θ)
  rw [h]
  exact measurable_const.div
    (measurable_const.mul (measurable_const.add (measurable_const.mul measurable_id)))

/-- For `0 < θ` and `0 ≤ x`, `thetaGaussDensity θ x` is strictly positive. -/
theorem thetaGaussDensity_pos {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : 0 ≤ x) :
    0 < thetaGaussDensity θ x := by
  rw [thetaGaussDensity_def]
  exact div_pos hθ (mul_pos (Real.log_pos (by nlinarith)) (by positivity))

/-- For `0 ≤ θ` and `0 ≤ x`, `thetaGaussDensity θ x` is nonnegative. -/
theorem thetaGaussDensity_nonneg {θ : ℝ} (hθ : 0 ≤ θ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ thetaGaussDensity θ x := by
  rcases hθ.eq_or_lt with rfl | hpos
  · simp
  · exact (thetaGaussDensity_pos hpos hx).le

/-- Continuity of `thetaGaussDensity θ` on `[0, θ]` for `0 < θ`. -/
theorem continuousOn_thetaGaussDensity_Icc {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (thetaGaussDensity θ) (Set.Icc 0 θ) := by
  have h : thetaGaussDensity θ = fun x ↦ θ / (Real.log (1 + θ ^ 2) * (1 + θ * x)) :=
    funext (thetaGaussDensity_def θ)
  rw [h]
  refine continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add
    (continuousOn_const.mul continuousOn_id))) fun x hx ↦ ?_
  exact (mul_pos (Real.log_pos (by nlinarith)) (by nlinarith [hx.1])).ne'

/-- Lebesgue integrability of `thetaGaussDensity θ` on `[0, θ]` for `0 < θ`. -/
theorem integrableOn_thetaGaussDensity_Icc {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (thetaGaussDensity θ) (Set.Icc 0 θ) volume :=
  (continuousOn_thetaGaussDensity_Icc hθ).integrableOn_Icc

/-- The $\theta$-Gauss Borel measure $\gamma_\theta$ on $\mathbb{R}$, supported on $[0, \theta]$
with density `thetaGaussDensity θ`. -/
noncomputable def thetaGaussMeasure (θ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 θ)).withDensity fun x ↦ ENNReal.ofReal (thetaGaussDensity θ x)

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaGaussMeasure`. -/
theorem thetaGaussMeasure_def (θ : ℝ) :
    thetaGaussMeasure θ =
      (volume.restrict (Set.Icc 0 θ)).withDensity
        fun x ↦ ENNReal.ofReal (thetaGaussDensity θ x) := by rfl

@[simp, grind =]
theorem thetaGaussMeasure_zero_left : thetaGaussMeasure 0 = 0 := by simp [thetaGaussMeasure_def]

/-- Evaluation of `thetaGaussMeasure θ` on a Borel set `A` (`0 < θ`). -/
theorem thetaGaussMeasure_apply {θ : ℝ} (hθ : 0 < θ) {A : Set ℝ} (hA : MeasurableSet A) :
    thetaGaussMeasure θ A = ENNReal.ofReal (∫ x in A ∩ Set.Icc 0 θ, thetaGaussDensity θ x) := by
  rw [thetaGaussMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hint : Integrable (thetaGaussDensity θ) (volume.restrict (A ∩ Set.Icc 0 θ)) :=
    (integrableOn_thetaGaussDensity_Icc hθ).mono_set Set.inter_subset_right
  have hnn : 0 ≤ᵐ[volume.restrict (A ∩ Set.Icc 0 θ)] thetaGaussDensity θ :=
    ae_restrict_of_forall_mem (hA.inter measurableSet_Icc) fun _ hx ↦
      thetaGaussDensity_nonneg hθ.le hx.2.1
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm

/-- Real-valued evaluation of `(thetaGaussMeasure θ).real A` on a Borel set `A` (`0 < θ`). -/
theorem thetaGaussMeasure_real_apply {θ : ℝ} (hθ : 0 < θ) {A : Set ℝ} (hA : MeasurableSet A) :
    (thetaGaussMeasure θ).real A = ∫ x in A ∩ Set.Icc 0 θ, thetaGaussDensity θ x := by
  rw [measureReal_def, thetaGaussMeasure_apply hθ hA]
  exact ENNReal.toReal_ofReal <|
    setIntegral_nonneg (hA.inter measurableSet_Icc) fun _ hx ↦
      thetaGaussDensity_nonneg hθ.le hx.2.1

@[simp, grind =]
theorem thetaGaussMeasure_compl_Icc (θ : ℝ) : thetaGaussMeasure θ (Set.Icc 0 θ)ᶜ = 0 := by
  rw [thetaGaussMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

@[simp, grind =]
theorem thetaGaussMeasure_real_compl_Icc (θ : ℝ) :
    (thetaGaussMeasure θ).real (Set.Icc 0 θ)ᶜ = 0 := by simp [measureReal_def]

/-- Restriction of `thetaGaussMeasure θ` to `[0, θ]` preserves every set's measure. -/
theorem thetaGaussMeasure_inter_Icc (θ : ℝ) (S : Set ℝ) :
    thetaGaussMeasure θ (S ∩ Set.Icc 0 θ) = thetaGaussMeasure θ S := by
  have hdiff : thetaGaussMeasure θ (S \ Set.Icc 0 θ) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (thetaGaussMeasure_compl_Icc θ)
  have hadd :=
    measure_inter_add_sdiff S (μ := thetaGaussMeasure θ) (measurableSet_Icc (a := (0 : ℝ)) (b := θ))
  rwa [hdiff, add_zero] at hadd

/-- Real-valued restriction identity on `[0, θ]`. -/
theorem thetaGaussMeasure_real_inter_Icc (θ : ℝ) (S : Set ℝ) :
    (thetaGaussMeasure θ).real (S ∩ Set.Icc 0 θ) = (thetaGaussMeasure θ).real S := by
  simp [measureReal_def, thetaGaussMeasure_inter_Icc]

@[simp, grind =]
theorem thetaGaussMeasure_singleton (θ x : ℝ) : thetaGaussMeasure θ {x} = 0 := by
  rw [thetaGaussMeasure_def, withDensity_apply _ (measurableSet_singleton x)]
  have h0 : (volume.restrict (Set.Icc (0 : ℝ) θ)).restrict {x} = 0 := by
    rw [Measure.restrict_eq_zero]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
  rw [h0, lintegral_zero_measure]

@[simp, grind =]
theorem thetaGaussMeasure_real_singleton (θ x : ℝ) : (thetaGaussMeasure θ).real {x} = 0 := by
  simp [measureReal_def]

/-- For `0 < θ`, `thetaGaussMeasure θ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_thetaGaussMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (thetaGaussMeasure θ) := by
  refine ⟨?_⟩
  rw [thetaGaussMeasure_apply hθ MeasurableSet.univ, Set.univ_inter]
  have hint : ∫ x in Set.Icc 0 θ, thetaGaussDensity θ x = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hθ.le]
    have hlog : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
    let F : ℝ → ℝ := fun x ↦ Real.log (1 + θ * x) / Real.log (1 + θ ^ 2)
    have hderiv : ∀ x ∈ Set.uIcc 0 θ, HasDerivAt F (thetaGaussDensity θ x) x := by
      intro x hx
      rw [Set.uIcc_of_le hθ.le] at hx
      have hpos : 0 < 1 + θ * x := by nlinarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + θ * t) θ x := by
        simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_mul θ).const_add 1
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + θ * t)) (θ / (1 + θ * x)) x :=
        h1.log hpos.ne'
      have h3 : HasDerivAt F ((θ / (1 + θ * x)) / Real.log (1 + θ ^ 2)) x := h2.div_const _
      convert h3 using 1
      have hx0 : 1 + θ * x ≠ 0 := hpos.ne'
      have hl0 : Real.log (1 + θ ^ 2) ≠ 0 := hlog.ne'
      rw [thetaGaussDensity_def]; field_simp [hx0, hl0]
    have hint_f : IntervalIntegrable (thetaGaussDensity θ) volume 0 θ :=
      (continuousOn_thetaGaussDensity_Icc hθ).intervalIntegrable_of_Icc hθ.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f]
    simp only [F, mul_zero, add_zero, Real.log_one, zero_div, sub_zero, ← sq]
    exact div_self hlog.ne'
  rw [hint, ENNReal.ofReal_one]

end InvariantMeasure

end Papers.arxiv_2601_13296
