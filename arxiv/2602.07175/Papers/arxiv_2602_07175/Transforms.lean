module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao You Chen, Ali Reza Moghaddamfar,
   Kambiz Moghaddamfar, "Factorizations of Matrices With Recursive Entries and Related Topics",
   arXiv:2602.07175 (v1), https://arxiv.org/abs/2602.07175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs

import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial Sequence Transforms and Recursive Inverses

This module develops the forward two-parameter binomial sequence transform and the recursive
inverse sequence transforms governing row and column boundary sequences under the generalized
Pascal matrix group actions and Toeplitz factorizations of weighted recurrence matrices in
`arXiv:2602.07175v1` inside `namespace Papers.arxiv_2602_07175`.

## Main declarations

- **Forward binomial sequence transform**:
  - `binomTransform`, `binomTransform_def`, `binomTransform_apply`, `binomTransform_zero_idx`,
    `binomTransform_congr`: two-parameter binomial sequence transform
    $\eta_i = \sum_{k=0}^i \binom{i}{k} v^k w^{i-k} \alpha_k$ over a commutative semiring.
  - `binomTransform_one_zero`, `binomTransform_comp`: identity and composition laws mirroring
    lower-triangular Pascal-type group multiplication.
- **Recursive inverse sequence transform**:
  - `transformedSeq`, `transformedSeq_zero`, `transformedSeq_succ`, `transformedSeq_pos`:
    recursive inverse transform $\rho, \sigma$ over a field.
  - `binomTransform_transformedSeq`, `transformedSeq_binomTransform`, `transformedSeq_eq_sum`:
    two-sided inversion with `binomTransform` when $r \neq 0$ and closed-form alternating
    binomial sum formula.
- **Alternating binomial transform**:
  - `binomialHat`, `binomialHat_def`, `binomialHat_apply`, `binomialHat_zero_idx`: alternating
    binomial transform $\hat{\alpha}_i = \sum_{k=0}^i (-1)^{i+k} \binom{i}{k} \alpha_k$.
  - `transformedSeq_one_one`, `binomialHat_const_one`: identification at $r = s = 1$ and
    evaluation on the constant-one sequence.
- **Simple-Toeplitz transformed sequences**:
  - `tildeAlpha`, `tildeAlpha_zero`, `tildeAlpha_succ`, `tildeAlpha_pos`,
    `binomTransform_one_tildeAlpha`, `tildeAlpha_eq_transformedSeq`, `tildeAlpha_eq_sum`:
    recursive sequence $\widetilde{\alpha}$ over a commutative ring and its closed form.
  - `tildeBeta`, `tildeBeta_zero`, `tildeBeta_succ`, `tildeBeta_pos`,
    `tildeBeta_eq_transformedSeq`, `binomTransform_tildeBeta`: recursive sequence
    $\widetilde{\beta}$ over a field.
- **Vanishing-tail characterizations and concrete evaluations**:
  - `tildeAlpha_eq_zero_iff_geom_lt`, `tildeBeta_eq_zero_iff_geom_lt`,
    `tildeAlpha_eq_zero_iff_geom`, `tildeBeta_eq_zero_iff_geom`: characterizations of geometric
    boundary sequences by vanishing of $\widetilde{\alpha}_i$ and $\widetilde{\beta}_j$ for
    positive indices.
  - `tildeAlpha_mul_pow`, `tildeBeta_mul_pow`, `tildeAlpha_add_one_pow`, `tildeBeta_add_one_pow`,
    `tildeAlpha_one_pow`, `tildeBeta_one_pow`, `tildeAlpha_one_natCast`,
    `tildeBeta_one_neg_natCast`: explicit evaluations on geometric and arithmetic boundary
    sequences.

## Source correspondence

- Section 2 (`\label{pro1}`, lines 129–130, 200–201):
  `binomTransform`, `binomTransform_one_zero`, `binomTransform_comp`.
- Section 3 (`\label{mainth}`, lines 224–256):
  `transformedSeq`, `binomTransform_transformedSeq`, `transformedSeq_binomTransform`,
  `transformedSeq_eq_sum`.
- Section 3 (lines 267–285):
  `binomialHat`, `transformedSeq_one_one`, `binomialHat_const_one`.
- Section 3 (`\label{C1}`, lines 303–308):
  `tildeAlpha`, `tildeBeta`, `binomTransform_one_tildeAlpha`, `binomTransform_tildeBeta`.
- Section 3, Examples 1–2 (lines 315, 348):
  `tildeAlpha_mul_pow`, `tildeBeta_mul_pow`, `tildeAlpha_add_one_pow`, `tildeBeta_add_one_pow`.
- Section 4 (`\label{pro3}`, lines 395–409, 434–459):
  `tildeAlpha_eq_zero_iff_geom_lt`, `tildeBeta_eq_zero_iff_geom_lt`,
  `tildeAlpha_eq_zero_iff_geom`, `tildeBeta_eq_zero_iff_geom`,
  `tildeAlpha_one_pow`, `tildeBeta_one_pow`,
  `tildeAlpha_one_natCast`, `tildeBeta_one_neg_natCast`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_07175

/-! ### 1. Forward binomial sequence transform -/

section BinomTransform

private lemma sum_range_sum_range_add {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (k + 1), f k m =
      ∑ m ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (i - m + 1), f (m + j) m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun m ↦ f (i + 1) m),
      ← add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_range_succ (fun m ↦ ∑ j ∈ Finset.range (i + 1 - m + 1), f (m + j) m)]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hsub : i + 1 - m = i - m + 1 := by
        have hmi : m < i + 1 := Finset.mem_range.mp hm
        omega
      have hadd : m + (i - m + 1) = i + 1 := by
        have hmi : m < i + 1 := Finset.mem_range.mp hm
        omega
      rw [hsub, Finset.sum_range_succ (fun j ↦ f (m + j) m) (i - m + 1), hadd]
    · simp

variable {R : Type*} [CommSemiring R]

/-- Forward two-parameter binomial transform of a sequence `α : ℕ → R`, mapping index `i` to
$\sum_{k=0}^i \binom{i}{k} v^k w^{i-k} \alpha_k$. -/
def binomTransform (v w : R) (α : ℕ → R) : ℕ → R :=
  fun i ↦ ∑ k ∈ Finset.range (i + 1), (i.choose k : R) * v ^ k * w ^ (i - k) * α k

/-- Function-level unfolding equation for `binomTransform`. -/
theorem binomTransform_def (v w : R) (α : ℕ → R) :
    binomTransform v w α =
      fun i ↦ ∑ k ∈ Finset.range (i + 1), (i.choose k : R) * v ^ k * w ^ (i - k) * α k := by
  rfl

@[simp, grind =]
theorem binomTransform_apply (v w : R) (α : ℕ → R) (i : ℕ) :
    binomTransform v w α i =
      ∑ k ∈ Finset.range (i + 1), (i.choose k : R) * v ^ k * w ^ (i - k) * α k := by
  rfl

@[simp high]
theorem binomTransform_zero_idx (v w : R) (α : ℕ → R) :
    binomTransform v w α 0 = α 0 := by
  rw [binomTransform_apply]
  simp

/-- Pointwise congruence for `binomTransform` on indices strictly below `n`. -/
theorem binomTransform_congr {n : ℕ} {v w : R} {α₁ α₂ : ℕ → R}
    (h : ∀ k < n, α₁ k = α₂ k) {i : ℕ} (hi : i < n) :
    binomTransform v w α₁ i = binomTransform v w α₂ i := by
  rw [binomTransform_apply, binomTransform_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := by
    have hki : k < i + 1 := Finset.mem_range.mp hk
    omega
  rw [h k hkn]

/-- With parameters `(1, 0)`, `binomTransform` is the identity on sequences. -/
@[simp]
theorem binomTransform_one_zero (α : ℕ → R) :
    binomTransform (1 : R) 0 α = α := by
  ext i
  rw [binomTransform_apply, Finset.sum_range_succ]
  have hzero :
      ∑ k ∈ Finset.range i, (i.choose k : R) * (1 : R) ^ k * (0 : R) ^ (i - k) * α k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hki : i - k ≠ 0 := by
      have hlt : k < i := Finset.mem_range.mp hk
      omega
    simp [zero_pow hki]
  rw [hzero, zero_add, Nat.choose_self, Nat.sub_self]
  simp

/-- Composition of two forward binomial sequence transforms corresponds to affine-triangular
parameter composition `(v, w) ∘ (y, z) = (v * y, v * z + w)`. -/
theorem binomTransform_comp (v w y z : R) (α : ℕ → R) :
    binomTransform v w (binomTransform y z α) = binomTransform (v * y) (v * z + w) α := by
  ext i
  simp only [binomTransform_apply, Finset.mul_sum]
  rw [sum_range_sum_range_add]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    ∑ j ∈ Finset.range (i - m + 1),
        (i.choose (m + j) : R) * v ^ (m + j) * w ^ (i - (m + j)) *
          (((m + j).choose m : R) * y ^ m * z ^ (m + j - m) * α m)
      = ∑ j ∈ Finset.range (i - m + 1),
          ((v * z) ^ j * w ^ (i - m - j) * ((i - m).choose j : R)) *
            ((i.choose m : R) * (v * y) ^ m * α m) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hchoose : (i.choose (m + j) : R) * ((m + j).choose m : R) =
            (i.choose m : R) * ((i - m).choose j : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul]
          congr 1
          simpa only [Nat.add_sub_cancel_left] using
            Nat.choose_mul (n := i) (Nat.le_add_right m j)
        have hsub1 : i - (m + j) = i - m - j := by omega
        have hsub2 : m + j - m = j := Nat.add_sub_cancel_left m j
        calc
          (i.choose (m + j) : R) * v ^ (m + j) * w ^ (i - (m + j)) *
              (((m + j).choose m : R) * y ^ m * z ^ (m + j - m) * α m)
            = ((i.choose (m + j) : R) * ((m + j).choose m : R)) *
                (v ^ (m + j) * w ^ (i - m - j) * y ^ m * z ^ j * α m) := by
              rw [hsub1, hsub2]; ring
          _ = ((i.choose m : R) * ((i - m).choose j : R)) *
                (v ^ (m + j) * w ^ (i - m - j) * y ^ m * z ^ j * α m) := by
              rw [hchoose]
          _ = ((v * z) ^ j * w ^ (i - m - j) * ((i - m).choose j : R)) *
                ((i.choose m : R) * (v * y) ^ m * α m) := by
              rw [pow_add, mul_pow, mul_pow]; ring
    _ = (∑ j ∈ Finset.range (i - m + 1),
          (v * z) ^ j * w ^ (i - m - j) * ((i - m).choose j : R)) *
          ((i.choose m : R) * (v * y) ^ m * α m) := by
        rw [Finset.sum_mul]
    _ = (v * z + w) ^ (i - m) * ((i.choose m : R) * (v * y) ^ m * α m) := by
        rw [← add_pow]
    _ = (i.choose m : R) * (v * y) ^ m * (v * z + w) ^ (i - m) * α m := by
        ring

end BinomTransform

/-! ### 2. Recursive inverse sequence transform -/

section TransformedSeq

variable {K : Type*} [Field K]

/-- Recursive inverse binomial sequence transform over a field `K` with parameters `r, s : K`,
defined by `transformedSeq r s α 0 = α 0` and, for `i ≥ 0`,
`transformedSeq r s α (i + 1) =`
`(α (i + 1) - ∑ k ≤ i, C(i + 1, k) r^k s^(i + 1 - k) ρ_k) / r^(i + 1)`. -/
noncomputable def transformedSeq (r s : K) (α : ℕ → K) : ℕ → K
  | 0 => α 0
  | i + 1 =>
    (α (i + 1) -
      ∑ k ∈ (Finset.range (i + 1)).attach,
        ((i + 1).choose k.1 : K) * r ^ k.1 * s ^ (i + 1 - k.1) *
          transformedSeq r s α k.1) / r ^ (i + 1)
termination_by i => i
decreasing_by
  exact Finset.mem_range.mp k.2

@[simp, grind =]
theorem transformedSeq_zero (r s : K) (α : ℕ → K) :
    transformedSeq r s α 0 = α 0 := by
  rw [transformedSeq]

@[simp, grind =]
theorem transformedSeq_succ (r s : K) (α : ℕ → K) (i : ℕ) :
    transformedSeq r s α (i + 1) =
      (α (i + 1) -
        ∑ k ∈ Finset.range (i + 1),
          ((i + 1).choose k : K) * r ^ k * s ^ (i + 1 - k) * transformedSeq r s α k) /
        r ^ (i + 1) := by
  rw [transformedSeq,
    Finset.sum_attach (Finset.range (i + 1))
      (fun k ↦ ((i + 1).choose k : K) * r ^ k * s ^ (i + 1 - k) * transformedSeq r s α k)]

/-- Recursive formula for `transformedSeq` at positive indices `1 ≤ i`. -/
theorem transformedSeq_pos (r s : K) (α : ℕ → K) {i : ℕ} (hi : 1 ≤ i) :
    transformedSeq r s α i =
      (α i -
        ∑ k ∈ Finset.range i,
          (i.choose k : K) * r ^ k * s ^ (i - k) * transformedSeq r s α k) /
        r ^ i := by
  cases i with
  | zero => omega
  | succ j => exact transformedSeq_succ r s α j

/-- Applying `binomTransform r s` to `transformedSeq r s α` recovers `α` whenever
`r ≠ 0`. -/
theorem binomTransform_transformedSeq {r : K} (hr : r ≠ 0) (s : K) (α : ℕ → K) :
    binomTransform r s (transformedSeq r s α) = α := by
  ext i
  cases i with
  | zero => simp
  | succ i =>
    rw [binomTransform_apply, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.cast_one, one_mul, mul_one, transformedSeq_succ,
      mul_div_cancel₀ _ (pow_ne_zero (i + 1) hr)]
    ring

private lemma binomTransform_inv_comp {r : K} (hr : r ≠ 0) (s : K) (β : ℕ → K) :
    binomTransform r⁻¹ (-(r⁻¹ * s)) (binomTransform r s β) = β := by
  rw [binomTransform_comp, inv_mul_cancel₀ hr, add_neg_cancel, binomTransform_one_zero]

private lemma transformedSeq_eq_binomTransform_inv {r : K} (hr : r ≠ 0) (s : K) (α : ℕ → K) :
    transformedSeq r s α = binomTransform r⁻¹ (-(r⁻¹ * s)) α := by
  calc
    transformedSeq r s α
      = binomTransform r⁻¹ (-(r⁻¹ * s)) (binomTransform r s (transformedSeq r s α)) :=
        (binomTransform_inv_comp hr s (transformedSeq r s α)).symm
    _ = binomTransform r⁻¹ (-(r⁻¹ * s)) α := by
        rw [binomTransform_transformedSeq hr]

/-- `transformedSeq r s` is the left inverse of `binomTransform r s` whenever
`r ≠ 0`. -/
theorem transformedSeq_binomTransform {r : K} (hr : r ≠ 0) (s : K) (α : ℕ → K) :
    transformedSeq r s (binomTransform r s α) = α := by
  rw [transformedSeq_eq_binomTransform_inv hr, binomTransform_inv_comp hr]

/-- Closed-form alternating binomial sum expression for `transformedSeq` when `r ≠ 0`. -/
theorem transformedSeq_eq_sum {r : K} (hr : r ≠ 0) (s : K) (α : ℕ → K) (i : ℕ) :
    transformedSeq r s α i =
      (∑ k ∈ Finset.range (i + 1),
        (-1) ^ (i - k) * (i.choose k : K) * s ^ (i - k) * α k) / r ^ i := by
  rw [transformedSeq_eq_binomTransform_inv hr, binomTransform_apply, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hneg : (-(r⁻¹ * s)) ^ (i - k) = (-1) ^ (i - k) * (r⁻¹) ^ (i - k) * s ^ (i - k) := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow, mul_assoc]
  have hpow : (r⁻¹) ^ k * (r⁻¹) ^ (i - k) = (r ^ i)⁻¹ := by
    rw [← pow_add, Nat.add_sub_cancel' hki, inv_pow]
  calc
    (i.choose k : K) * (r⁻¹) ^ k * (-(r⁻¹ * s)) ^ (i - k) * α k
      = (-1) ^ (i - k) * (i.choose k : K) * s ^ (i - k) * α k *
          ((r⁻¹) ^ k * (r⁻¹) ^ (i - k)) := by
        rw [hneg]; ring
    _ = (-1) ^ (i - k) * (i.choose k : K) * s ^ (i - k) * α k * (r ^ i)⁻¹ := by
        rw [hpow]

end TransformedSeq

/-! ### 3. Alternating binomial transform -/

section BinomialHat

private lemma neg_one_pow_add_eq_sub {R : Type*} [Ring R] {i k : ℕ} (hk : k ≤ i) :
    (-1 : R) ^ (i + k) = (-1 : R) ^ (i - k) := by
  have hidx : i + k = i - k + 2 * k := by omega
  rw [hidx, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

section CommRing

variable {R : Type*} [CommRing R]

/-- Alternating binomial transform of a sequence `α : ℕ → R`, mapping index `i` to
$\sum_{k=0}^i (-1)^{i+k} \binom{i}{k} \alpha_k$. -/
def binomialHat (α : ℕ → R) : ℕ → R :=
  fun i ↦ ∑ k ∈ Finset.range (i + 1), (-1) ^ (i + k) * (i.choose k : R) * α k

/-- Function-level unfolding equation for `binomialHat`. -/
theorem binomialHat_def (α : ℕ → R) :
    binomialHat α =
      fun i ↦ ∑ k ∈ Finset.range (i + 1), (-1) ^ (i + k) * (i.choose k : R) * α k := by
  rfl

@[simp, grind =]
theorem binomialHat_apply (α : ℕ → R) (i : ℕ) :
    binomialHat α i = ∑ k ∈ Finset.range (i + 1), (-1) ^ (i + k) * (i.choose k : R) * α k := by
  rfl

@[simp high]
theorem binomialHat_zero_idx (α : ℕ → R) :
    binomialHat α 0 = α 0 := by
  rw [binomialHat_apply]
  simp

/-- The alternating binomial transform of the constant-one sequence `(1, 1, 1, …)` is
`(1, 0, 0, …)`. -/
theorem binomialHat_const_one (i : ℕ) :
    binomialHat (fun _ : ℕ ↦ (1 : R)) i = if i = 0 then 1 else 0 := by
  rw [binomialHat_apply]
  have hsum :
      ∑ k ∈ Finset.range (i + 1), (-1 : R) ^ (i + k) * (i.choose k : R) * 1 =
        ∑ k ∈ Finset.range (i + 1), (1 : R) ^ k * (-1 : R) ^ (i - k) * (i.choose k : R) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [neg_one_pow_add_eq_sub hki]
    ring
  rw [hsum, ← add_pow]
  cases i <;> simp

end CommRing

/-- At parameters `r = 1` and `s = 1`, `transformedSeq` coincides with the alternating
binomial transform `binomialHat`. -/
theorem transformedSeq_one_one {K : Type*} [Field K] (α : ℕ → K) :
    transformedSeq (1 : K) 1 α = binomialHat α := by
  ext i
  rw [transformedSeq_eq_sum one_ne_zero, binomialHat_apply, one_pow, div_one]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [neg_one_pow_add_eq_sub hki, one_pow, mul_one]

end BinomialHat

/-! ### 4. Simple-Toeplitz transformed sequences -/

section SimpleToeplitz

section TildeAlpha

variable {R : Type*} [CommRing R]

/-- Recursive row-boundary transform $\widetilde{\alpha}$ associated with parameter `z : R` over a
commutative ring, defined by `tildeAlpha z α 0 = α 0` and
`tildeAlpha z α (i + 1) = α (i + 1) - ∑ k ≤ i, C(i + 1, k) z^(i + 1 - k) tildeAlpha z α k`. -/
def tildeAlpha (z : R) (α : ℕ → R) : ℕ → R
  | 0 => α 0
  | i + 1 =>
    α (i + 1) -
      ∑ k ∈ (Finset.range (i + 1)).attach,
        ((i + 1).choose k.1 : R) * z ^ (i + 1 - k.1) * tildeAlpha z α k.1
termination_by i => i
decreasing_by
  exact Finset.mem_range.mp k.2

@[simp, grind =]
theorem tildeAlpha_zero (z : R) (α : ℕ → R) :
    tildeAlpha z α 0 = α 0 := by
  rw [tildeAlpha]

@[simp, grind =]
theorem tildeAlpha_succ (z : R) (α : ℕ → R) (i : ℕ) :
    tildeAlpha z α (i + 1) =
      α (i + 1) -
        ∑ k ∈ Finset.range (i + 1),
          ((i + 1).choose k : R) * z ^ (i + 1 - k) * tildeAlpha z α k := by
  rw [tildeAlpha,
    Finset.sum_attach (Finset.range (i + 1))
      (fun k ↦ ((i + 1).choose k : R) * z ^ (i + 1 - k) * tildeAlpha z α k)]

/-- Recursive formula for `tildeAlpha` at positive indices `1 ≤ i`. -/
theorem tildeAlpha_pos (z : R) (α : ℕ → R) {i : ℕ} (hi : 1 ≤ i) :
    tildeAlpha z α i =
      α i - ∑ k ∈ Finset.range i, (i.choose k : R) * z ^ (i - k) * tildeAlpha z α k := by
  cases i with
  | zero => omega
  | succ j => exact tildeAlpha_succ z α j

/-- Applying `binomTransform 1 z` to `tildeAlpha z α` recovers `α` over any
commutative ring. -/
theorem binomTransform_one_tildeAlpha (z : R) (α : ℕ → R) :
    binomTransform 1 z (tildeAlpha z α) = α := by
  ext i
  cases i with
  | zero => simp
  | succ i =>
    rw [binomTransform_apply, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      one_pow, Nat.cast_one, mul_one, mul_one, one_mul, tildeAlpha_succ]
    have hsum :
        ∑ k ∈ Finset.range (i + 1),
            ((i + 1).choose k : R) * (1 : R) ^ k * z ^ (i + 1 - k) * tildeAlpha z α k =
          ∑ k ∈ Finset.range (i + 1),
            ((i + 1).choose k : R) * z ^ (i + 1 - k) * tildeAlpha z α k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [hsum]
    ring

private lemma tildeAlpha_eq_binomTransform_neg (z : R) (α : ℕ → R) :
    tildeAlpha z α = binomTransform 1 (-z) α := by
  calc
    tildeAlpha z α
      = binomTransform (1 * 1) (1 * z + -z) (tildeAlpha z α) := by
        simp
    _ = binomTransform 1 (-z) (binomTransform 1 z (tildeAlpha z α)) := by
        rw [binomTransform_comp]
    _ = binomTransform 1 (-z) α := by
        rw [binomTransform_one_tildeAlpha]

/-- Closed-form alternating binomial sum expression for `tildeAlpha`. -/
theorem tildeAlpha_eq_sum (z : R) (α : ℕ → R) (i : ℕ) :
    tildeAlpha z α i =
      ∑ k ∈ Finset.range (i + 1), (-1) ^ (i - k) * (i.choose k : R) * z ^ (i - k) * α k := by
  rw [tildeAlpha_eq_binomTransform_neg, binomTransform_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg : (-z) ^ (i - k) = (-1) ^ (i - k) * z ^ (i - k) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [one_pow, mul_one, hneg]
  ring

end TildeAlpha

/-- Over a field `K`, `tildeAlpha z α` coincides with `transformedSeq 1 z α`. -/
theorem tildeAlpha_eq_transformedSeq {K : Type*} [Field K] (z : K) (α : ℕ → K) :
    tildeAlpha z α = transformedSeq 1 z α := by
  ext i
  rw [tildeAlpha_eq_sum, transformedSeq_eq_sum one_ne_zero, one_pow, div_one]

section TildeBeta

variable {K : Type*} [Field K]

/-- Recursive column-boundary transform $\widetilde{\beta}$ associated with parameters `x, y, z : K`
over a field, defined by `tildeBeta x y z β 0 = β 0` and, for `i ≥ 0`,
`tildeBeta x y z β (i + 1) =`
`(β (i + 1) - ∑ k ≤ i, C(i + 1, k) x^(i + 1 - k) (y + x z)^k β̃_k) / (y + x z)^(i + 1)`. -/
noncomputable def tildeBeta (x y z : K) (β : ℕ → K) : ℕ → K
  | 0 => β 0
  | i + 1 =>
    (β (i + 1) -
      ∑ k ∈ (Finset.range (i + 1)).attach,
        ((i + 1).choose k.1 : K) * x ^ (i + 1 - k.1) * (y + x * z) ^ k.1 *
          tildeBeta x y z β k.1) / (y + x * z) ^ (i + 1)
termination_by i => i
decreasing_by
  exact Finset.mem_range.mp k.2

@[simp, grind =]
theorem tildeBeta_zero (x y z : K) (β : ℕ → K) :
    tildeBeta x y z β 0 = β 0 := by
  rw [tildeBeta]

@[simp, grind =]
theorem tildeBeta_succ (x y z : K) (β : ℕ → K) (i : ℕ) :
    tildeBeta x y z β (i + 1) =
      (β (i + 1) -
        ∑ k ∈ Finset.range (i + 1),
          ((i + 1).choose k : K) * x ^ (i + 1 - k) * (y + x * z) ^ k * tildeBeta x y z β k) /
        (y + x * z) ^ (i + 1) := by
  rw [tildeBeta,
    Finset.sum_attach (Finset.range (i + 1))
      (fun k ↦ ((i + 1).choose k : K) * x ^ (i + 1 - k) * (y + x * z) ^ k * tildeBeta x y z β k)]

/-- Recursive formula for `tildeBeta` at positive indices `1 ≤ i`. -/
theorem tildeBeta_pos (x y z : K) (β : ℕ → K) {i : ℕ} (hi : 1 ≤ i) :
    tildeBeta x y z β i =
      (β i -
        ∑ k ∈ Finset.range i,
          (i.choose k : K) * x ^ (i - k) * (y + x * z) ^ k * tildeBeta x y z β k) /
        (y + x * z) ^ i := by
  cases i with
  | zero => omega
  | succ j => exact tildeBeta_succ x y z β j

/-- `tildeBeta x y z β` equals `transformedSeq (y + x * z) x β`. -/
theorem tildeBeta_eq_transformedSeq (x y z : K) (β : ℕ → K) :
    tildeBeta x y z β = transformedSeq (y + x * z) x β := by
  ext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [tildeBeta_succ, transformedSeq_succ]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ih k (Finset.mem_range.mp hk)]
      ring

/-- Applying `binomTransform (y + x * z) x` to `tildeBeta x y z β` recovers `β`
whenever `y + x * z ≠ 0`. -/
theorem binomTransform_tildeBeta {x y z : K} (hy : y + x * z ≠ 0) (β : ℕ → K) :
    binomTransform (y + x * z) x (tildeBeta x y z β) = β := by
  rw [tildeBeta_eq_transformedSeq]
  exact binomTransform_transformedSeq hy x β

end TildeBeta

end SimpleToeplitz

/-! ### 5. Vanishing-tail characterizations and concrete evaluations -/

section Evaluations

private lemma tildeAlpha_const_mul_pow {R : Type*} [CommRing R] (c z a : R) (i : ℕ) :
    tildeAlpha z (fun k ↦ c * a ^ k) i = c * (a - z) ^ i := by
  rw [tildeAlpha_eq_sum, sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg : (-z) ^ (i - k) = (-1) ^ (i - k) * z ^ (i - k) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hneg]
  ring

private lemma tildeBeta_eq_tildeAlpha_div {K : Type*} [Field K] {x y z : K}
    (hy : y + x * z ≠ 0) (β : ℕ → K) (i : ℕ) :
    tildeBeta x y z β i = tildeAlpha x β i / (y + x * z) ^ i := by
  rw [tildeBeta_eq_transformedSeq, transformedSeq_eq_sum hy, ← tildeAlpha_eq_sum]

/-- On a geometric sequence `k ↦ c * z ^ k`, `tildeAlpha z` evaluates to `c` at `0` and `0`
at all positive indices. -/
theorem tildeAlpha_mul_pow {R : Type*} [CommRing R] (c z : R) (i : ℕ) :
    tildeAlpha z (fun k ↦ c * z ^ k) i = if i = 0 then c else 0 := by
  rw [tildeAlpha_const_mul_pow, sub_self]
  cases i <;> simp

/-- Finite-prefix criterion: `tildeAlpha z α` vanishes on `1 ≤ i < n` if and only if `α`
agrees with the geometric sequence `k ↦ α 0 * z ^ k` for all `k < n`. -/
theorem tildeAlpha_eq_zero_iff_geom_lt {R : Type*} [CommRing R] (n : ℕ) (z : R) (α : ℕ → R) :
    (∀ i, 1 ≤ i → i < n → tildeAlpha z α i = 0) ↔ ∀ i < n, α i = α 0 * z ^ i := by
  constructor
  · intro h i hi
    have hrec := congr_fun (binomTransform_one_tildeAlpha z α) i
    rw [binomTransform_apply] at hrec
    rw [← hrec, Finset.sum_eq_single 0]
    · simp [mul_comm]
    · intro k hk hk0
      have hki : k < i + 1 := Finset.mem_range.mp hk
      have hk1 : 1 ≤ k := by omega
      have hkn : k < n := by omega
      simp [h k hk1 hkn]
    · simp
  · intro h i hi1 hin
    have hcongr : tildeAlpha z α i = tildeAlpha z (fun k ↦ α 0 * z ^ k) i := by
      rw [tildeAlpha_eq_sum, tildeAlpha_eq_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := by
        have hki : k < i + 1 := Finset.mem_range.mp hk
        omega
      rw [h k hkn]
    rw [hcongr, tildeAlpha_mul_pow]
    have hi0 : i ≠ 0 := by omega
    simp [hi0]

/-- Finite-prefix criterion: when `y + x * z ≠ 0`, `tildeBeta x y z β` vanishes on
`1 ≤ j < n` if and only if `β` agrees with the geometric sequence `k ↦ β 0 * x ^ k` for all
`k < n`. -/
theorem tildeBeta_eq_zero_iff_geom_lt {K : Type*} [Field K] (n : ℕ) {x y z : K}
    (hy : y + x * z ≠ 0) (β : ℕ → K) :
    (∀ j, 1 ≤ j → j < n → tildeBeta x y z β j = 0) ↔ ∀ j < n, β j = β 0 * x ^ j := by
  rw [← tildeAlpha_eq_zero_iff_geom_lt n x β]
  refine ⟨fun h j hj1 hjn ↦ ?_, fun h j hj1 hjn ↦ ?_⟩
  · have hdiv : tildeAlpha x β j / (y + x * z) ^ j = 0 := by
      rw [← tildeBeta_eq_tildeAlpha_div hy]
      exact h j hj1 hjn
    exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero j hy)
  · rw [tildeBeta_eq_tildeAlpha_div hy, h j hj1 hjn, zero_div]

/-- Full-sequence criterion: `tildeAlpha z α` vanishes at all positive indices if and only
if `α` is the geometric sequence `i ↦ α 0 * z ^ i`. -/
theorem tildeAlpha_eq_zero_iff_geom {R : Type*} [CommRing R] (z : R) (α : ℕ → R) :
    (∀ i, 1 ≤ i → tildeAlpha z α i = 0) ↔ ∀ i, α i = α 0 * z ^ i := by
  constructor
  · intro h i
    exact (tildeAlpha_eq_zero_iff_geom_lt (i + 1) z α).mp
      (fun k hk _ ↦ h k hk) i (Nat.lt_succ_self i)
  · intro h i hi
    exact (tildeAlpha_eq_zero_iff_geom_lt (i + 1) z α).mpr
      (fun k _ ↦ h k) i hi (Nat.lt_succ_self i)

/-- Full-sequence criterion: when `y + x * z ≠ 0`, `tildeBeta x y z β` vanishes at all
positive indices if and only if `β` is the geometric sequence `j ↦ β 0 * x ^ j`. -/
theorem tildeBeta_eq_zero_iff_geom {K : Type*} [Field K] {x y z : K}
    (hy : y + x * z ≠ 0) (β : ℕ → K) :
    (∀ j, 1 ≤ j → tildeBeta x y z β j = 0) ↔ ∀ j, β j = β 0 * x ^ j := by
  constructor
  · intro h j
    exact (tildeBeta_eq_zero_iff_geom_lt (j + 1) hy β).mp
      (fun k hk _ ↦ h k hk) j (Nat.lt_succ_self j)
  · intro h j hj
    exact (tildeBeta_eq_zero_iff_geom_lt (j + 1) hy β).mpr
      (fun k _ ↦ h k) j hj (Nat.lt_succ_self j)

/-- On a geometric sequence `k ↦ c * x ^ k`, `tildeBeta x y z` evaluates to `c` at `0` and
`0` at all positive indices whenever `y + x * z ≠ 0`. -/
theorem tildeBeta_mul_pow {K : Type*} [Field K] {x y z : K} (hy : y + x * z ≠ 0)
    (c : K) (j : ℕ) :
    tildeBeta x y z (fun k ↦ c * x ^ k) j = if j = 0 then c else 0 := by
  rw [tildeBeta_eq_tildeAlpha_div hy, tildeAlpha_mul_pow]
  cases j <;> simp

/-- Transforming `k ↦ (a + 1) ^ k` by `tildeAlpha a` yields the constant-one sequence. -/
theorem tildeAlpha_add_one_pow {R : Type*} [CommRing R] (a : R) (i : ℕ) :
    tildeAlpha a (fun k ↦ (a + 1) ^ k) i = 1 := by
  simpa using tildeAlpha_const_mul_pow (1 : R) a (a + 1) i

/-- Transforming `k ↦ (a + 1) ^ k` by `tildeBeta a (1 - a ^ 2) a` yields the constant-one
sequence. -/
theorem tildeBeta_add_one_pow {K : Type*} [Field K] (a : K) (i : ℕ) :
    tildeBeta a (1 - a ^ 2) a (fun k ↦ (a + 1) ^ k) i = 1 := by
  have hy1 : (1 - a ^ 2) + a * a = (1 : K) := by ring
  have hy : (1 - a ^ 2) + a * a ≠ 0 := by rw [hy1]; exact one_ne_zero
  rw [tildeBeta_eq_tildeAlpha_div hy, tildeAlpha_add_one_pow, hy1, one_pow, div_one]

/-- Transforming `k ↦ a ^ k` by `tildeAlpha 1` yields `i ↦ (a - 1) ^ i`. -/
theorem tildeAlpha_one_pow {R : Type*} [CommRing R] (a : R) (i : ℕ) :
    tildeAlpha 1 (fun k ↦ a ^ k) i = (a - 1) ^ i := by
  simpa using tildeAlpha_const_mul_pow (1 : R) 1 a i

/-- Transforming `k ↦ b ^ k` by `tildeBeta 1 y 1` yields `i ↦ ((b - 1) / (1 + y)) ^ i`
whenever `y ≠ -1`. -/
theorem tildeBeta_one_pow {K : Type*} [Field K] {y : K} (hy : y ≠ -1) (b : K) (i : ℕ) :
    tildeBeta 1 y 1 (fun k ↦ b ^ k) i = ((b - 1) / (1 + y)) ^ i := by
  have hy1 : y + 1 * 1 = 1 + y := by ring
  have hy0 : y + 1 * 1 ≠ 0 := by
    rw [hy1]
    intro h
    exact hy (eq_neg_of_add_eq_zero_right h)
  rw [tildeBeta_eq_tildeAlpha_div hy0, tildeAlpha_one_pow, hy1, div_pow]

/-- Transforming the arithmetic sequence `k ↦ (k : R)` by `tildeAlpha 1` yields the
Kronecker delta at index `1`. -/
theorem tildeAlpha_one_natCast {R : Type*} [CommRing R] (i : ℕ) :
    tildeAlpha 1 (fun k ↦ (k : R)) i = if i = 1 then 1 else 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => simp
    | 1 => simp
    | j + 2 =>
      rw [tildeAlpha_succ]
      have hsum :
          ∑ k ∈ Finset.range (j + 2),
              ((j + 2).choose k : R) * (1 : R) ^ (j + 2 - k) * tildeAlpha 1 (fun m ↦ (m : R)) k =
            ((j + 2 : ℕ) : R) := by
        rw [Finset.sum_eq_single 1]
        · have h1 : tildeAlpha 1 (fun m ↦ (m : R)) 1 = 1 := by simp
          rw [h1, one_pow, mul_one, mul_one, Nat.choose_one_right]
        · intro k hk hk1
          have hlt : k < j + 2 := Finset.mem_range.mp hk
          rw [ih k hlt]
          simp [hk1]
        · intro hmem
          simp at hmem
      rw [hsum, sub_self]
      simp

/-- Transforming the negated arithmetic sequence `k ↦ -(k : K)` by `tildeBeta 1 y 1` yields
`-(if i = 1 then 1 else 0) / (1 + y) ^ i` whenever `y ≠ -1`. -/
theorem tildeBeta_one_neg_natCast {K : Type*} [Field K] {y : K} (hy : y ≠ -1) (i : ℕ) :
    tildeBeta 1 y 1 (fun k ↦ -(k : K)) i = -(if i = 1 then 1 else 0) / (1 + y) ^ i := by
  have hy1 : y + 1 * 1 = 1 + y := by ring
  have hy0 : y + 1 * 1 ≠ 0 := by
    rw [hy1]
    intro h
    exact hy (eq_neg_of_add_eq_zero_right h)
  have hneg : tildeAlpha 1 (fun k ↦ -(k : K)) i = -tildeAlpha 1 (fun k ↦ (k : K)) i := by
    rw [tildeAlpha_eq_sum, tildeAlpha_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [tildeBeta_eq_tildeAlpha_div hy0, hneg, tildeAlpha_one_natCast, hy1]

end Evaluations

end Papers.arxiv_2602_07175

end
