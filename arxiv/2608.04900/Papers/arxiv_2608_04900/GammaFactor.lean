

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongchan Lee, Ilmun Kim, "A Sharper
   Hoeffding Bound for Weighted Sums of Exchangeable Random Variables", arXiv:2608.04900,
   https://arxiv.org/abs/2608.04900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Euclidean Centering Projection, Inflation Factor `Γ_N`, and Comparison with Barber's Constant

This module formalizes the geometric centering infrastructure, the finite-population Hoeffding
inflation factor `Γ_N`, its closed form and `1 + 3 / (2 N) + O(N⁻²)` asymptotic expansion,
Barber's harmonic inflation term `ε_N`, and the strict finite-sample dominance `Γ_N < 1 + ε_N`
for all `N ≥ 3` (with equality at `N = 2`) from Seongchan Lee and Ilmun Kim,
*A Sharper Hoeffding Bound for Weighted Sums of Exchangeable Random Variables*
(`Revision1/Arxiv/Arxiv.tex`).

## Main declarations

* **Euclidean weight padding, centering & orthogonal projection**:
  `Papers.arxiv_2608_04900.zeroPad`, `Papers.arxiv_2608_04900.zeroPad_def`,
  `Papers.arxiv_2608_04900.zeroPad_ofLp_lt`, `Papers.arxiv_2608_04900.zeroPad_ofLp_ge`,
  `Papers.arxiv_2608_04900.zeroPad_self`, `Papers.arxiv_2608_04900.norm_zeroPad`,
  `Papers.arxiv_2608_04900.onesVec`, `Papers.arxiv_2608_04900.onesVec_def`,
  `Papers.arxiv_2608_04900.onesVec_ofLp`, `Papers.arxiv_2608_04900.norm_onesVec_sq`,
  `Papers.arxiv_2608_04900.onesOrthSubmodule`, `Papers.arxiv_2608_04900.onesOrthSubmodule_def`,
  `Papers.arxiv_2608_04900.mem_onesOrthSubmodule_iff`, `Papers.arxiv_2608_04900.projOnesOrth`,
  `Papers.arxiv_2608_04900.projOnesOrth_def`, `Papers.arxiv_2608_04900.projOnesOrth_ofLp`,
  `Papers.arxiv_2608_04900.sum_projOnesOrth_eq_zero`,
  `Papers.arxiv_2608_04900.projOnesOrth_mem_onesOrthSubmodule`,
  `Papers.arxiv_2608_04900.projOnesOrth_eq_starProjection`,
  `Papers.arxiv_2608_04900.projOnesOrth_eq_self_iff`,
  `Papers.arxiv_2608_04900.norm_projOnesOrth_sq_eq_sum`,
  `Papers.arxiv_2608_04900.norm_projOnesOrth_le`, `Papers.arxiv_2608_04900.sampleMean`,
  `Papers.arxiv_2608_04900.sampleMean_def`, `Papers.arxiv_2608_04900.sum_mul_sub_sampleMean_eq`.
* **Inflation factor `Γ_N`, monotonicity, closed form & asymptotics**:
  `Papers.arxiv_2608_04900.gammaTerm`, `Papers.arxiv_2608_04900.gammaTerm_def`,
  `Papers.arxiv_2608_04900.gammaN`, `Papers.arxiv_2608_04900.gammaN_def`,
  `Papers.arxiv_2608_04900.gammaN_of_ge_two`, `Papers.arxiv_2608_04900.gammaTerm_le_gammaN`,
  `Papers.arxiv_2608_04900.exists_mem_Icc_gammaTerm_eq_gammaN`,
  `Papers.arxiv_2608_04900.gammaTerm_lt_succ`, `Papers.arxiv_2608_04900.strictMonoOn_gammaTerm`,
  `Papers.arxiv_2608_04900.gammaN_eq_gammaTerm_div_two`, `Papers.arxiv_2608_04900.gammaN_of_even`,
  `Papers.arxiv_2608_04900.gammaN_of_odd`, `Papers.arxiv_2608_04900.gammaN_eq_closedForm`,
  `Papers.arxiv_2608_04900.gammaN_two`, `Papers.arxiv_2608_04900.one_lt_gammaN`,
  `Papers.arxiv_2608_04900.gammaN_pos`, `Papers.arxiv_2608_04900.gammaN_asymptotic`.
* **Barber's harmonic constant `ε_N`, asymptotics & finite-sample comparison**:
  `Papers.arxiv_2608_04900.barberEps`, `Papers.arxiv_2608_04900.barberEps_def`,
  `Papers.arxiv_2608_04900.harmonic_lt_natCast`, `Papers.arxiv_2608_04900.one_add_barberEps_eq`,
  `Papers.arxiv_2608_04900.one_add_barberEps_asymptotic`,
  `Papers.arxiv_2608_04900.barberEps_isBigO_log_div`,
  `Papers.arxiv_2608_04900.gammaN_two_eq_one_add_barberEps`,
  `Papers.arxiv_2608_04900.gammaN_lt_one_add_barberEps`.

## Source correspondence

* `\label{sec:main-results}` (Section 2, notation and harmonic comparison): `zeroPad`, `onesVec`,
  `onesOrthSubmodule`, `projOnesOrth`, `sampleMean`, `barberEps`, `one_add_barberEps_asymptotic`,
  `barberEps_isBigO_log_div`, and `sum_mul_sub_sampleMean_eq`.
* `\label{thm:main}` and `\label{app:gamma}` (Theorem 1 and Section 3 closed form & asymptotics of
  `Γ_N`): `gammaTerm`, `gammaN`, `strictMonoOn_gammaTerm`, `gammaN_eq_gammaTerm_div_two`,
  `gammaN_of_even`, `gammaN_of_odd`, `gammaN_eq_closedForm`, and `gammaN_asymptotic`.
* `\label{lem:gamma-comparison}` (Lemma 5): `gammaN_lt_one_add_barberEps` and
  `gammaN_two_eq_one_add_barberEps`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_04900

open scoped RealInnerProductSpace

/-! ### 1. Euclidean Weight Padding, Centering, and Orthogonal Projection -/

/-- Zero-padding of a Euclidean weight vector `w ∈ ℝ^n` to `ℝ^N` for `n ≤ N`, placing `w` in the
first `n` coordinates and `0` in the remaining `N - n` coordinates. -/
def zeroPad {n N : ℕ} (hn : n ≤ N) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Function.extend (Fin.castLE hn) w.ofLp 0)

/-- On coordinates `i < n`, `zeroPad hn w` agrees with `w`. -/
@[simp, grind =]
theorem zeroPad_ofLp_lt {n N : ℕ} (hn : n ≤ N) (w : EuclideanSpace ℝ (Fin n))
    (i : Fin N) (hi : (i : ℕ) < n) :
    (zeroPad hn w).ofLp i = w.ofLp ⟨i, hi⟩ := by
  have hi_eq : Fin.castLE hn ⟨i, hi⟩ = i := rfl
  simpa [zeroPad, hi_eq] using (Fin.castLE_injective hn).extend_apply w.ofLp 0 ⟨i, hi⟩

/-- On coordinates `i ≥ n`, `zeroPad hn w` vanishes. -/
@[simp, grind =]
theorem zeroPad_ofLp_ge {n N : ℕ} (hn : n ≤ N) (w : EuclideanSpace ℝ (Fin n))
    (i : Fin N) (hi : n ≤ (i : ℕ)) :
    (zeroPad hn w).ofLp i = 0 := by
  simp only [zeroPad, WithLp.ofLp_toLp]
  refine Function.extend_apply' w.ofLp (0 : Fin N → ℝ) i ?_
  rintro ⟨a, rfl⟩
  exact absurd a.isLt (not_lt.mpr hi)

/-- Explicit piecewise formula for `zeroPad` in terms of `WithLp.toLp`. -/
theorem zeroPad_def {n N : ℕ} (hn : n ≤ N) (w : EuclideanSpace ℝ (Fin n)) :
    zeroPad hn w =
      WithLp.toLp 2 (fun i : Fin N ↦ if h : (i : ℕ) < n then w.ofLp ⟨i, h⟩ else 0) := by
  ext i
  by_cases hi : (i : ℕ) < n
  · simp [hi]
  · simp [Nat.le_of_not_lt hi, hi]

/-- Zero-padding a vector in `ℝ^N` to the same dimension `ℝ^N` is the identity. -/
@[simp]
theorem zeroPad_self {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    zeroPad (le_refl N) w = w := by
  ext i
  exact zeroPad_ofLp_lt (le_refl N) w i i.isLt

private lemma sum_dite_lt_eq {n N : ℕ} (hn : n ≤ N) (g : Fin n → ℝ) :
    (∑ j : Fin N, if h : (j : ℕ) < n then g ⟨j, h⟩ else 0) = ∑ i : Fin n, g i := by
  have hsub : (∑ j : Fin N, if h : (j : ℕ) < n then g ⟨j, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < n),
        (if h : (j : ℕ) < n then g ⟨j, h⟩ else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ Fin.castLE hn i) ?_ ?_ ?_ ?_
  · intro i _; simp [i.isLt]
  · intro i₁ _ i₂ _ h; exact Fin.castLE_injective hn h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  · intro i _; simp [i.isLt, Fin.castLE]

/-- Zero-padding preserves the Euclidean `L²` norm. -/
@[simp]
theorem norm_zeroPad {n N : ℕ} (hn : n ≤ N) (w : EuclideanSpace ℝ (Fin n)) :
    ‖zeroPad hn w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ j : Fin N,
      ‖(zeroPad hn w).ofLp j‖ ^ 2 = if h : (j : ℕ) < n then ‖w.ofLp ⟨j, h⟩‖ ^ 2 else 0 := by
    intro j
    by_cases hj : (j : ℕ) < n
    · simp [hj]
    · simp [Nat.le_of_not_lt hj, hj]
  simp_rw [hterm]
  exact sum_dite_lt_eq hn (fun i ↦ ‖w.ofLp i‖ ^ 2)

/-- The all-ones vector `(1, …, 1)` in `EuclideanSpace ℝ (Fin N)`. -/
def onesVec (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))

/-- Explicit formula for `onesVec` in terms of `WithLp.toLp`. -/
theorem onesVec_def (N : ℕ) :
    onesVec N = WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  rfl

/-- Every coordinate of `onesVec N` equals `1`. -/
@[simp, grind =]
theorem onesVec_ofLp (N : ℕ) (i : Fin N) :
    (onesVec N).ofLp i = 1 :=
  rfl

/-- The squared Euclidean norm of `onesVec N` equals `N`. -/
@[simp]
theorem norm_onesVec_sq (N : ℕ) :
    ‖onesVec N‖ ^ 2 = (N : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp

/-- The zero-sum hyperplane `1^⊥ ⊆ ℝ^N`, realized as the orthogonal complement of the span of
`onesVec N` in `EuclideanSpace ℝ (Fin N)`. -/
def onesOrthSubmodule (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (ℝ ∙ onesVec N)ᗮ

/-- Explicit definition of `onesOrthSubmodule N` as `(ℝ ∙ onesVec N)ᗮ`. -/
theorem onesOrthSubmodule_def (N : ℕ) :
    onesOrthSubmodule N = (ℝ ∙ onesVec N)ᗮ :=
  rfl

/-- A Euclidean vector lies in `onesOrthSubmodule N` if and only if the sum of its coordinates is
zero. -/
@[simp, grind =]
theorem mem_onesOrthSubmodule_iff {N : ℕ} {z : EuclideanSpace ℝ (Fin N)} :
    z ∈ onesOrthSubmodule N ↔ ∑ i : Fin N, z.ofLp i = 0 := by
  rw [onesOrthSubmodule_def, Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  simp

/-- Orthogonal projection `P_{1^⊥} z = z - N⁻¹ (1^⊤ z) 1` of a vector `z ∈ ℝ^N` onto the zero-sum
subspace `1^⊥`. -/
def projOnesOrth {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ z.ofLp i - (1 / (N : ℝ)) * ∑ j : Fin N, z.ofLp j)

/-- Explicit coordinate formula for `projOnesOrth` in terms of `WithLp.toLp`. -/
theorem projOnesOrth_def {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    projOnesOrth z =
      WithLp.toLp 2 (fun i : Fin N ↦ z.ofLp i - (1 / (N : ℝ)) * ∑ j : Fin N, z.ofLp j) :=
  rfl

/-- Coordinate evaluation of `projOnesOrth z` at `i : Fin N`. -/
@[simp, grind =]
theorem projOnesOrth_ofLp {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (projOnesOrth z).ofLp i = z.ofLp i - (1 / (N : ℝ)) * ∑ j : Fin N, z.ofLp j :=
  rfl

/-- The coordinates of `projOnesOrth z` sum to zero. -/
theorem sum_projOnesOrth_eq_zero {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, (projOnesOrth z).ofLp i = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp only [projOnesOrth_ofLp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hN', one_mul, sub_self]

/-- For every `z ∈ ℝ^N`, `projOnesOrth z` belongs to the zero-sum subspace `onesOrthSubmodule N`. -/
theorem projOnesOrth_mem_onesOrthSubmodule {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    projOnesOrth z ∈ onesOrthSubmodule N :=
  mem_onesOrthSubmodule_iff.mpr (sum_projOnesOrth_eq_zero z)

/-- `projOnesOrth` coincides with the Hilbert-space orthogonal projection
`(onesOrthSubmodule N).starProjection` onto `1^⊥`. -/
theorem projOnesOrth_eq_starProjection {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    projOnesOrth z = (onesOrthSubmodule N).starProjection z := by
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal (projOnesOrth_mem_onesOrthSubmodule z) ?_
  have hspan : z - projOnesOrth z ∈ (ℝ ∙ onesVec N) := by
    rw [Submodule.mem_span_singleton]
    refine ⟨(1 / (N : ℝ)) * ∑ j : Fin N, z.ofLp j, ?_⟩
    ext i
    simp
  exact Submodule.le_orthogonal_orthogonal _ hspan

/-- For `1 ≤ N`, a vector `z ∈ ℝ^N` is fixed by `projOnesOrth` if and only if its coordinates sum
to zero. -/
theorem projOnesOrth_eq_self_iff {N : ℕ} (hN : 1 ≤ N) {z : EuclideanSpace ℝ (Fin N)} :
    projOnesOrth z = z ↔ ∑ i : Fin N, z.ofLp i = 0 := by
  constructor
  · intro hz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp ⟨0, hN⟩) hz
    simp only [projOnesOrth_ofLp, sub_eq_self, mul_eq_zero, one_div, inv_eq_zero,
      Nat.cast_eq_zero] at h0
    exact h0.resolve_left (by omega)
  · intro hsum
    ext i
    simp [hsum]

/-- The squared Euclidean norm of `projOnesOrth z` equals the sum of squares of its coordinates. -/
theorem norm_projOnesOrth_sq_eq_sum {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    ‖projOnesOrth z‖ ^ 2 = ∑ i : Fin N, (projOnesOrth z).ofLp i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Orthogonal projection onto `1^⊥` is norm non-increasing on `EuclideanSpace ℝ (Fin N)`. -/
theorem norm_projOnesOrth_le {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    ‖projOnesOrth z‖ ≤ ‖z‖ := by
  rw [projOnesOrth_eq_starProjection]
  exact (onesOrthSubmodule N).norm_starProjection_apply_le z

/-- Empirical population average `N⁻¹ ∑_{i=1}^N x_i` of a tuple `x : Fin N → ℝ`. -/
def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, x i

/-- Explicit formula for `sampleMean`. -/
theorem sampleMean_def {N : ℕ} (x : Fin N → ℝ) :
    sampleMean x = (1 / (N : ℝ)) * ∑ i : Fin N, x i :=
  rfl

/-- Centering inner-product identity: for `1 ≤ N`, `n ≤ N`, `w ∈ ℝ^n`, and `x ∈ ℝ^N`, the weighted
sum of centered coordinates `∑_{i=1}^n w_i (x_i - x̄_N)` equals the inner product of `x` with the
projected zero-padded weight vector `projOnesOrth (zeroPad hn w)`. -/
theorem sum_mul_sub_sampleMean_eq {n N : ℕ} (hN : 1 ≤ N) (hn : n ≤ N)
    (w : EuclideanSpace ℝ (Fin n)) (x : Fin N → ℝ) :
    ∑ i : Fin n, w.ofLp i * (x (Fin.castLE hn i) - sampleMean x) =
      ∑ j : Fin N, (projOnesOrth (zeroPad hn w)).ofLp j * x j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_sum : ∑ j : Fin N, (zeroPad hn w).ofLp j = ∑ i : Fin n, w.ofLp i := by
    simp_rw [zeroPad_def]
    exact sum_dite_lt_eq hn (fun i ↦ w.ofLp i)
  have hwx_sum : ∑ j : Fin N, (zeroPad hn w).ofLp j * x j =
      ∑ i : Fin n, w.ofLp i * x (Fin.castLE hn i) := by
    have hterm : ∀ j : Fin N, (zeroPad hn w).ofLp j * x j =
        if h : (j : ℕ) < n then w.ofLp ⟨j, h⟩ * x (Fin.castLE hn ⟨j, h⟩) else 0 := by
      intro j
      by_cases hj : (j : ℕ) < n
      · simp [hj, Fin.castLE]
      · simp [Nat.le_of_not_lt hj, hj]
    simp_rw [hterm]
    exact sum_dite_lt_eq hn (fun i ↦ w.ofLp i * x (Fin.castLE hn i))
  have hmean : (N : ℝ) * sampleMean x = ∑ j : Fin N, x j := by
    rw [sampleMean_def, ← mul_assoc, mul_one_div_cancel hN0, one_mul]
  apply mul_left_cancel₀ hN0
  have h1 : (N : ℝ) * ∑ i : Fin n, w.ofLp i * (x (Fin.castLE hn i) - sampleMean x) =
      (N : ℝ) * (∑ i : Fin n, w.ofLp i * x (Fin.castLE hn i)) -
        (∑ i : Fin n, w.ofLp i) * ((N : ℝ) * sampleMean x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [mul_sub, ← mul_assoc, mul_comm (N : ℝ) (∑ i : Fin n, w.ofLp i), mul_assoc]
  have h2 : (N : ℝ) * ∑ j : Fin N, (projOnesOrth (zeroPad hn w)).ofLp j * x j =
      (N : ℝ) * (∑ j : Fin N, (zeroPad hn w).ofLp j * x j) -
        (∑ k : Fin N, (zeroPad hn w).ofLp k) * ∑ j : Fin N, x j := by
    simp_rw [projOnesOrth_ofLp, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hN0, one_mul]
  rw [h1, h2, hwx_sum, hw_sum, hmean]

/-! ### 2. Inflation Factor `Γ_N`, Strict Monotonicity, Closed Form, and Asymptotics -/

/-- The `s`-th candidate quantity `(N (N - s) / s) ∑_{l = N - s}^{N - 1} l⁻²` appearing in the
variational definition of the finite-population inflation factor `Γ_N`. -/
def gammaTerm (N s : ℕ) : ℝ :=
  ((N : ℝ) * ((N : ℝ) - (s : ℝ)) / (s : ℝ)) * ∑ l ∈ Finset.Ico (N - s) N, ((l : ℝ) ^ 2)⁻¹

/-- Explicit formula for `gammaTerm N s`. -/
theorem gammaTerm_def (N s : ℕ) :
    gammaTerm N s =
      ((N : ℝ) * ((N : ℝ) - (s : ℝ)) / (s : ℝ)) * ∑ l ∈ Finset.Ico (N - s) N, ((l : ℝ) ^ 2)⁻¹ :=
  rfl

/-- The finite-population Hoeffding inflation factor
`Γ_N = max_{1 ≤ s ≤ ⌊N / 2⌋} (N (N - s) / s) ∑_{l = N - s}^{N - 1} l⁻²` for `2 ≤ N`
(defaulting to `0` for `N < 2`). -/
def gammaN (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then
    (Finset.Icc 1 (N / 2)).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hN zero_lt_two⟩⟩ (gammaTerm N)
  else 0

/-- Explicit definition of `gammaN N`. -/
theorem gammaN_def (N : ℕ) :
    gammaN N =
      if hN : 2 ≤ N then
        (Finset.Icc 1 (N / 2)).sup'
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hN zero_lt_two⟩⟩ (gammaTerm N)
      else 0 :=
  rfl

/-- For `2 ≤ N`, `gammaN N` equals the maximum of `gammaTerm N s` over `1 ≤ s ≤ N / 2`. -/
theorem gammaN_of_ge_two {N : ℕ} (hN : 2 ≤ N) :
    gammaN N =
      (Finset.Icc 1 (N / 2)).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hN zero_lt_two⟩⟩ (gammaTerm N) := by
  simp [gammaN, hN]

/-- Every candidate `gammaTerm N s` with `2 ≤ N` and `1 ≤ s ≤ N / 2` is bounded above by
`gammaN N`. -/
theorem gammaTerm_le_gammaN {N s : ℕ} (hN : 2 ≤ N) (hs1 : 1 ≤ s) (hs2 : s ≤ N / 2) :
    gammaTerm N s ≤ gammaN N := by
  rw [gammaN_of_ge_two hN]
  exact Finset.le_sup' (gammaTerm N) (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)

/-- For `2 ≤ N`, `gammaN N` is attained by `gammaTerm N s` at some integer `s ∈ [1, N / 2]`. -/
theorem exists_mem_Icc_gammaTerm_eq_gammaN {N : ℕ} (hN : 2 ≤ N) :
    ∃ s ∈ Finset.Icc 1 (N / 2), gammaTerm N s = gammaN N := by
  rw [gammaN_of_ge_two hN]
  obtain ⟨s, hs, hEq⟩ :=
    Finset.exists_mem_eq_sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hN zero_lt_two⟩⟩ (gammaTerm N)
  exact ⟨s, hs, hEq.symm⟩

private lemma sq_mul_four_sq_sub_one_ge {x : ℝ} (hx : 1 ≤ x) :
    3 * x ^ 4 ≤ x ^ 2 * (4 * x ^ 2 - 1) := by
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hsub : 3 * x ^ 2 ≤ 4 * x ^ 2 - 1 := by linarith
  calc
    3 * x ^ 4 = x ^ 2 * (3 * x ^ 2) := by ring
    _ ≤ x ^ 2 * (4 * x ^ 2 - 1) := mul_le_mul_of_nonneg_left hsub (sq_nonneg x)

/-- Exact algebraic decomposition of `x⁻²` into a telescoping midpoint difference minus a fourth-
order remainder for `x ≥ 1`. -/
private lemma inv_sq_eq_sub_rem {x : ℝ} (hx : 1 ≤ x) :
    (x ^ 2)⁻¹ =
      (2 / (2 * x - 1) - 2 / (2 * x + 1)) - 1 / (x ^ 2 * (4 * x ^ 2 - 1)) := by
  have hxm : 0 < 2 * x - 1 := by linarith
  have hxp : 0 < 2 * x + 1 := by linarith
  have hx2 : 0 < x ^ 2 := by positivity
  have hxden : 0 < x ^ 2 * (4 * x ^ 2 - 1) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 * x ^ 4) (sq_mul_four_sq_sub_one_ge hx)
  rw [inv_eq_one_div, div_sub_div _ _ hxm.ne' hxp.ne',
    div_sub_div _ _ (mul_pos hxm hxp).ne' hxden.ne',
    div_eq_div_iff hx2.ne' (mul_pos (mul_pos hxm hxp) hxden).ne']
  ring

private lemma inv_sq_lt_midpoint_diff {x : ℝ} (hx : 1 ≤ x) :
    (x ^ 2)⁻¹ < 2 / (2 * x - 1) - 2 / (2 * x + 1) := by
  rw [inv_sq_eq_sub_rem hx]
  have hden : 0 < x ^ 2 * (4 * x ^ 2 - 1) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 * x ^ 4) (sq_mul_four_sq_sub_one_ge hx)
  have hpos : 0 < 1 / (x ^ 2 * (4 * x ^ 2 - 1)) := div_pos zero_lt_one hden
  linarith

private lemma sum_midpoint_diff_Ico {a b : ℕ} (hab : a ≤ b) :
    (∑ l ∈ Finset.Ico a b, (2 / (2 * (l : ℝ) - 1) - 2 / (2 * (l : ℝ) + 1))) =
      2 / (2 * (a : ℝ) - 1) - 2 / (2 * (b : ℝ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    push_cast
    have hEq : 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 := by ring
    rw [hEq]
    ring

private lemma sum_inv_sq_Ico_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (∑ l ∈ Finset.Ico a b, ((l : ℝ) ^ 2)⁻¹) <
      2 / (2 * (a : ℝ) - 1) - 2 / (2 * (b : ℝ) - 1) := by
  rw [← sum_midpoint_diff_Ico hab.le]
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr hab) ?_
  intro l hl
  have hal : 1 ≤ (l : ℝ) := by exact_mod_cast le_trans ha (Finset.mem_Ico.mp hl).1
  exact inv_sq_lt_midpoint_diff hal

private lemma sum_inv_sq_Ico_sub_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ (2 / (2 * (a : ℝ) - 1) - 2 / (2 * (b : ℝ) - 1)) -
        ∑ l ∈ Finset.Ico a b, ((l : ℝ) ^ 2)⁻¹ ∧
      (2 / (2 * (a : ℝ) - 1) - 2 / (2 * (b : ℝ) - 1)) -
        ∑ l ∈ Finset.Ico a b, ((l : ℝ) ^ 2)⁻¹ ≤
          ((b : ℝ) - (a : ℝ)) / (3 * (a : ℝ) ^ 4) := by
  rw [← sum_midpoint_diff_Ico hab, ← Finset.sum_sub_distrib]
  have hterm_eq : ∀ l ∈ Finset.Ico a b,
      (2 / (2 * (l : ℝ) - 1) - 2 / (2 * (l : ℝ) + 1)) - ((l : ℝ) ^ 2)⁻¹ =
        1 / ((l : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 - 1)) := by
    intro l hl
    have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast le_trans ha (Finset.mem_Ico.mp hl).1
    rw [inv_sq_eq_sub_rem hl1]
    ring
  rw [Finset.sum_congr rfl hterm_eq]
  have ha_pos : (0 : ℝ) < a := by positivity
  constructor
  · refine Finset.sum_nonneg fun l hl ↦ ?_
    have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast le_trans ha (Finset.mem_Ico.mp hl).1
    exact div_nonneg zero_le_one
      (le_trans (by positivity : (0 : ℝ) ≤ 3 * (l : ℝ) ^ 4) (sq_mul_four_sq_sub_one_ge hl1))
  · calc
      (∑ l ∈ Finset.Ico a b, 1 / ((l : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 - 1)))
        ≤ ∑ _l ∈ Finset.Ico a b, 1 / (3 * (a : ℝ) ^ 4) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hal : (a : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hl).1
          have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          have hl1 : (1 : ℝ) ≤ (l : ℝ) := le_trans ha1 hal
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hpow : 3 * (a : ℝ) ^ 4 ≤ 3 * (l : ℝ) ^ 4 := by gcongr
          exact le_trans hpow (sq_mul_four_sq_sub_one_ge hl1)
      _ = ((b - a : ℕ) : ℝ) * (1 / (3 * (a : ℝ) ^ 4)) := by simp [Nat.card_Ico]
      _ = ((b : ℝ) - (a : ℝ)) / (3 * (a : ℝ) ^ 4) := by rw [Nat.cast_sub hab]; ring

/-- Strict step-by-step growth of `s ↦ gammaTerm N s` for `1 ≤ s` and `s + 2 ≤ N`. -/
theorem gammaTerm_lt_succ {N s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 2 ≤ N) :
    gammaTerm N s < gammaTerm N (s + 1) := by
  set r := N - s
  have hr2 : 2 ≤ r := by omega
  have hrN : r < N := by omega
  have hsub : N - (s + 1) = r - 1 := by omega
  have hIco : Finset.Ico (r - 1) N = insert (r - 1) (Finset.Ico r N) := by
    ext k; simp; omega
  have hmem : r - 1 ∉ Finset.Ico r N := by simp; omega
  set Sr := ∑ l ∈ Finset.Ico r N, ((l : ℝ) ^ 2)⁻¹
  have hrs_cast : (r : ℝ) + (s : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : r + s = N)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hSr_lt : Sr < 4 * (s : ℝ) / ((2 * (r : ℝ) - 1) * (2 * (N : ℝ) - 1)) := by
    refine (sum_inv_sq_Ico_lt (by omega : 1 ≤ r) hrN).trans_eq ?_
    have hrm : 2 * (r : ℝ) - 1 ≠ 0 := by linarith
    have hNm : 2 * (N : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    linarith
  have hSr_nonneg : 0 ≤ Sr := Finset.sum_nonneg fun l _ ↦ by positivity
  have hSr_key : (N : ℝ) * ((r : ℝ) - 1) * Sr < (s : ℝ) := by
    have hden_pos : 0 < (2 * (r : ℝ) - 1) * (2 * (N : ℝ) - 1) := by nlinarith
    have hmul_lt : ((2 * (r : ℝ) - 1) * (2 * (N : ℝ) - 1)) * Sr < 4 * (s : ℝ) :=
      (lt_div_iff₀' hden_pos).mp hSr_lt
    have hden_cmp :
        4 * ((N : ℝ) * ((r : ℝ) - 1)) ≤ (2 * (r : ℝ) - 1) * (2 * (N : ℝ) - 1) := by nlinarith
    have h4 : 4 * ((N : ℝ) * ((r : ℝ) - 1)) * Sr < 4 * (s : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hden_cmp hSr_nonneg) hmul_lt
    linarith
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hs1_cast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [gammaTerm_def, gammaTerm_def, hsub, hIco, Finset.sum_insert hmem, hr1_cast, hs1_cast]
  have hNr1 : (N : ℝ) - ((s : ℝ) + 1) = (r : ℝ) - 1 := by linarith
  have hNr : (N : ℝ) - (s : ℝ) = (r : ℝ) := by linarith
  rw [hNr1, hNr]
  have hdiff :
      ((N : ℝ) * ((r : ℝ) - 1) / ((s : ℝ) + 1)) * ((((r : ℝ) - 1) ^ 2)⁻¹ + Sr) -
        ((N : ℝ) * (r : ℝ) / (s : ℝ)) * Sr =
      (N : ℝ) * ((s : ℝ) - (N : ℝ) * ((r : ℝ) - 1) * Sr) /
        ((s : ℝ) * ((s : ℝ) + 1) * ((r : ℝ) - 1)) := by
    have hs0 : (s : ℝ) ≠ 0 := by linarith
    have hs10 : (s : ℝ) + 1 ≠ 0 := by linarith
    have hr10 : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    nlinarith [hrs_cast]
  have hpos : 0 < (N : ℝ) * ((s : ℝ) - (N : ℝ) * ((r : ℝ) - 1) * Sr) /
      ((s : ℝ) * ((s : ℝ) + 1) * ((r : ℝ) - 1)) := by
    refine div_pos (mul_pos hN_pos (by linarith)) ?_
    exact mul_pos (mul_pos hs_pos (by linarith)) (by linarith)
  linarith

/-- The candidate sequence `s ↦ gammaTerm N s` is strictly increasing on `[1, N / 2]`. -/
theorem strictMonoOn_gammaTerm {N : ℕ} :
    StrictMonoOn (gammaTerm N) (Set.Icc 1 (N / 2)) := by
  intro s hs t ht hst
  have hs1 : 1 ≤ s := hs.1
  have ht2 : t ≤ N / 2 := ht.2
  clear hs ht
  induction t, hst using Nat.le_induction with
  | base => exact gammaTerm_lt_succ hs1 (by omega)
  | succ k hsk ih => exact (ih (by omega)).trans (gammaTerm_lt_succ (by omega) (by omega))

/-- For `2 ≤ N`, the maximum defining `gammaN N` is uniquely attained at `s = N / 2`. -/
theorem gammaN_eq_gammaTerm_div_two {N : ℕ} (hN : 2 ≤ N) :
    gammaN N = gammaTerm N (N / 2) := by
  have hdiv : 1 ≤ N / 2 := Nat.div_pos hN zero_lt_two
  refine le_antisymm ?_ (gammaTerm_le_gammaN hN hdiv le_rfl)
  rw [gammaN_of_ge_two hN]
  refine Finset.sup'_le _ _ fun s hs ↦ ?_
  rcases (Finset.mem_Icc.mp hs).2.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (strictMonoOn_gammaTerm
      ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2⟩ ⟨hdiv, le_rfl⟩ hlt).le

/-- Closed form of `gammaN N` for even `N ≥ 2`: `Γ_N = N ∑_{l = N / 2}^{N - 1} l⁻²`. -/
theorem gammaN_of_even {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) :
    gammaN N = (N : ℝ) * ∑ l ∈ Finset.Ico (N / 2) N, ((l : ℝ) ^ 2)⁻¹ := by
  rw [gammaN_eq_gammaTerm_div_two hN, gammaTerm_def]
  obtain ⟨M, rfl⟩ := hEven
  have hdiv : (M + M) / 2 = M := by omega
  have hsub : M + M - M = M := by omega
  rw [hdiv, hsub]
  congr 1
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

/-- Closed form of `gammaN N` for odd `N ≥ 2`:
`Γ_N = (N (N + 1) / (N - 1)) ∑_{l = (N + 1) / 2}^{N - 1} l⁻²`. -/
theorem gammaN_of_odd {N : ℕ} (hN : 2 ≤ N) (hOdd : Odd N) :
    gammaN N =
      ((N : ℝ) * ((N : ℝ) + 1) / ((N : ℝ) - 1)) *
        ∑ l ∈ Finset.Ico ((N + 1) / 2) N, ((l : ℝ) ^ 2)⁻¹ := by
  rw [gammaN_eq_gammaTerm_div_two hN, gammaTerm_def]
  obtain ⟨M, rfl⟩ := hOdd
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hdiv : (2 * M + 1) / 2 = M := by omega
  have hdiv1 : (2 * M + 1 + 1) / 2 = M + 1 := by omega
  have hsub : 2 * M + 1 - M = M + 1 := by omega
  rw [hdiv, hdiv1, hsub]
  congr 1
  have hM0 : (M : ℝ) ≠ 0 := by linarith
  push_cast
  have hden : 2 * (M : ℝ) + 1 - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Unified parity-split closed form for `gammaN N` (`2 ≤ N`). -/
theorem gammaN_eq_closedForm {N : ℕ} (hN : 2 ≤ N) :
    gammaN N =
      if Even N then (N : ℝ) * ∑ l ∈ Finset.Ico (N / 2) N, ((l : ℝ) ^ 2)⁻¹
      else
        ((N : ℝ) * ((N : ℝ) + 1) / ((N : ℝ) - 1)) *
          ∑ l ∈ Finset.Ico ((N + 1) / 2) N, ((l : ℝ) ^ 2)⁻¹ := by
  split_ifs with hE
  · exact gammaN_of_even hN hE
  · exact gammaN_of_odd hN (Nat.not_even_iff_odd.mp hE)

/-- At population size `N = 2`, the inflation factor equals `2`. -/
@[simp]
theorem gammaN_two : gammaN 2 = 2 := by
  rw [gammaN_of_even le_rfl ⟨1, rfl⟩]
  norm_num

/-- For every `N ≥ 2`, the inflation factor strictly exceeds `1`. -/
theorem one_lt_gammaN {N : ℕ} (hN : 2 ≤ N) : 1 < gammaN N := by
  refine lt_of_lt_of_le ?_ (gammaTerm_le_gammaN hN le_rfl (Nat.div_pos hN zero_lt_two))
  rw [gammaTerm_def]
  have hIco : Finset.Ico (N - 1) N = {N - 1} := by
    have hsucc : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact Nat.Ico_succ_singleton (N - 1)
  rw [hIco, Finset.sum_singleton]
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hN1_cast, Nat.cast_one]
  have hval : ((N : ℝ) * ((N : ℝ) - 1) / 1) * (((N : ℝ) - 1) ^ 2)⁻¹ =
      (N : ℝ) / ((N : ℝ) - 1) := by
    have hden : (N : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hval, one_lt_div (by linarith)]
  linarith

/-- For every `N ≥ 2`, the inflation factor `gammaN N` is strictly positive. -/
theorem gammaN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < gammaN N :=
  zero_lt_one.trans (one_lt_gammaN hN)

private lemma even_midpoint_eval {M : ℕ} (hM : 1 ≤ M) :
    ((M + M : ℕ) : ℝ) *
        (2 / (2 * (M : ℝ) - 1) - 2 / (2 * ((M + M : ℕ) : ℝ) - 1)) =
      2 * ((M + M : ℕ) : ℝ) ^ 2 /
        ((((M + M : ℕ) : ℝ) - 1) * (2 * ((M + M : ℕ) : ℝ) - 1)) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  push_cast
  have h1 : 0 < 2 * (M : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * ((M : ℝ) + (M : ℝ)) - 1 := by linarith
  have h3 : 0 < (M : ℝ) + (M : ℝ) - 1 := by linarith
  rw [div_sub_div _ _ h1.ne' h2.ne', ← mul_div_assoc,
    div_eq_div_iff (mul_pos h1 h2).ne' (mul_pos h3 h2).ne']
  ring

private lemma odd_midpoint_eval {M : ℕ} (hM : 1 ≤ M) :
    (((2 * M + 1 : ℕ) : ℝ) * (((2 * M + 1 : ℕ) : ℝ) + 1) /
        (((2 * M + 1 : ℕ) : ℝ) - 1)) *
      (2 / (2 * ((M + 1 : ℕ) : ℝ) - 1) - 2 / (2 * ((2 * M + 1 : ℕ) : ℝ) - 1)) =
    2 * (((2 * M + 1 : ℕ) : ℝ) + 1) / (2 * ((2 * M + 1 : ℕ) : ℝ) - 1) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  push_cast
  have h1 : 2 * ((M : ℝ) + 1) - 1 ≠ 0 := by linarith
  have h2 : 2 * (2 * (M : ℝ) + 1) - 1 ≠ 0 := by linarith
  have h3 : 2 * (M : ℝ) + 1 - 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma gammaN_lt_of_even {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) :
    gammaN N < 2 * (N : ℝ) ^ 2 / (((N : ℝ) - 1) * (2 * (N : ℝ) - 1)) := by
  rw [gammaN_of_even hN hEven]
  obtain ⟨M, rfl⟩ := hEven
  have hM : 1 ≤ M := by omega
  have hdiv : (M + M) / 2 = M := by omega
  rw [hdiv]
  have hlt := sum_inv_sq_Ico_lt hM (by omega : M < M + M)
  have hN_pos : (0 : ℝ) < ((M + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + M)
  exact (mul_lt_mul_of_pos_left hlt hN_pos).trans_eq (even_midpoint_eval hM)

private lemma gammaN_lt_of_odd {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N) :
    gammaN N < 2 * ((N : ℝ) + 1) / (2 * (N : ℝ) - 1) := by
  rw [gammaN_of_odd (by omega) hOdd]
  obtain ⟨M, rfl⟩ := hOdd
  have hM : 1 ≤ M := by omega
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hdiv : (2 * M + 1 + 1) / 2 = M + 1 := by omega
  rw [hdiv]
  have hlt := sum_inv_sq_Ico_lt (by omega : 1 ≤ M + 1) (by omega : M + 1 < 2 * M + 1)
  have hpref_pos :
      0 < (((2 * M + 1 : ℕ) : ℝ) * (((2 * M + 1 : ℕ) : ℝ) + 1) /
        (((2 * M + 1 : ℕ) : ℝ) - 1)) := by
    push_cast
    apply div_pos <;> nlinarith
  exact (mul_lt_mul_of_pos_left hlt hpref_pos).trans_eq (odd_midpoint_eval hM)

/-- Sharp asymptotic expansion of the inflation factor:
`Γ_N = 1 + 3 / (2 N) + O(N⁻²)` as `N → ∞`. -/
theorem gammaN_asymptotic :
    (fun N : ℕ ↦ gammaN N - (1 + 3 / (2 * (N : ℝ)))) =O[Filter.atTop]
      (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  rcases Nat.even_or_odd N with ⟨M, rfl⟩ | ⟨M, rfl⟩
  · have hM : 2 ≤ M := by omega
    have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [gammaN_of_even (by omega) ⟨M, rfl⟩]
    have hdiv : (M + M) / 2 = M := by omega
    rw [hdiv]
    obtain ⟨hrem0, hrem1⟩ := sum_inv_sq_Ico_sub_bounds (by omega : 1 ≤ M) (by omega : M ≤ M + M)
    have hsubM : ((M + M : ℕ) : ℝ) - (M : ℝ) = (M : ℝ) := by push_cast; ring
    rw [hsubM] at hrem1
    have hxT := even_midpoint_eval (by omega : 1 ≤ M)
    set x : ℝ := ((M + M : ℕ) : ℝ)
    have hx_eq : x = 2 * (M : ℝ) := by simp [x]; ring
    have hx_ge : 4 ≤ x := by linarith
    set T : ℝ := 2 / (2 * (M : ℝ) - 1) - 2 / (2 * x - 1)
    set S : ℝ := ∑ l ∈ Finset.Ico M (M + M), ((l : ℝ) ^ 2)⁻¹
    have hdiff1 : |x * S - x * T| ≤ 3 * (1 / x ^ 2) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x), abs_sub_comm,
        abs_of_nonneg hrem0]
      refine (mul_le_mul_of_nonneg_left hrem1 (by positivity)).trans ?_
      rw [hx_eq]
      have hM0 : (M : ℝ) ≠ 0 := by linarith
      have hEq : 2 * (M : ℝ) * ((M : ℝ) / (3 * (M : ℝ) ^ 4)) =
          (8 / 3) * (1 / (2 * (M : ℝ)) ^ 2) := by field_simp; ring
      rw [hEq]
      have hpos : 0 ≤ 1 / (2 * (M : ℝ)) ^ 2 := by positivity
      nlinarith
    have hdiff2 : |x * T - (1 + 3 / (2 * x))| ≤ 7 * (1 / x ^ 2) := by
      rw [hxT]
      have hident : 2 * x ^ 2 / ((x - 1) * (2 * x - 1)) - (1 + 3 / (2 * x)) =
          (7 * x - 3) / (2 * x * (x - 1) * (2 * x - 1)) := by
        have hx0 : x ≠ 0 := by linarith
        have hx1 : x - 1 ≠ 0 := by linarith
        have hx2 : 2 * x - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [hident, abs_of_nonneg (div_nonneg (by linarith) (by nlinarith)),
        div_le_iff₀ (by nlinarith)]
      have h7 : 7 * (1 / x ^ 2) * (2 * x * (x - 1) * (2 * x - 1)) =
          14 * (x - 1) * (2 * x - 1) / x := by
        have hx0 : x ≠ 0 := by linarith
        field_simp
        ring
      rw [h7, le_div_iff₀ (by linarith)]
      nlinarith
    calc
      |x * S - (1 + 3 / (2 * x))|
        = |(x * S - x * T) + (x * T - (1 + 3 / (2 * x)))| := by ring_nf
      _ ≤ |x * S - x * T| + |x * T - (1 + 3 / (2 * x))| := abs_add_le _ _
      _ ≤ 3 * (1 / x ^ 2) + 7 * (1 / x ^ 2) := add_le_add hdiff1 hdiff2
      _ = 10 * (1 / x ^ 2) := by ring
  · have hM : 1 ≤ M := by omega
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [gammaN_of_odd (by omega) ⟨M, rfl⟩]
    have hdiv : (2 * M + 1 + 1) / 2 = M + 1 := by omega
    rw [hdiv]
    obtain ⟨hrem0, hrem1⟩ :=
      sum_inv_sq_Ico_sub_bounds (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ 2 * M + 1)
    have hPT := odd_midpoint_eval hM
    set x : ℝ := ((2 * M + 1 : ℕ) : ℝ)
    have hx_eq : x = 2 * (M : ℝ) + 1 := by simp [x]
    have hx_ge : 3 ≤ x := by linarith
    set P : ℝ := x * (x + 1) / (x - 1)
    have hP_nonneg : 0 ≤ P := div_nonneg (by positivity) (by linarith)
    have hP_le : P ≤ 2 * x := by simp only [P]; rw [div_le_iff₀ (by linarith)]; nlinarith
    set T : ℝ := 2 / (2 * ((M + 1 : ℕ) : ℝ) - 1) - 2 / (2 * x - 1)
    set S : ℝ := ∑ l ∈ Finset.Ico (M + 1) (2 * M + 1), ((l : ℝ) ^ 2)⁻¹
    have hdiff1 : |P * S - P * T| ≤ 6 * (1 / x ^ 2) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hP_nonneg, abs_sub_comm, abs_of_nonneg hrem0]
      have hrem_x : T - S ≤ 8 / (3 * x ^ 3) := by
        refine hrem1.trans ?_
        have hnum : x - ((M + 1 : ℕ) : ℝ) ≤ x / 2 := by rw [hx_eq]; push_cast; linarith
        have hden : 3 * (x / 2) ^ 4 ≤ 3 * ((M + 1 : ℕ) : ℝ) ^ 4 := by
          have hbase : x / 2 ≤ ((M + 1 : ℕ) : ℝ) := by rw [hx_eq]; push_cast; linarith
          gcongr
        calc
          (x - ((M + 1 : ℕ) : ℝ)) / (3 * ((M + 1 : ℕ) : ℝ) ^ 4)
            ≤ (x / 2) / (3 * ((M + 1 : ℕ) : ℝ) ^ 4) := by gcongr
          _ ≤ (x / 2) / (3 * (x / 2) ^ 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 8 / (3 * x ^ 3) := by
            have hx0 : x ≠ 0 := by linarith
            field_simp
            ring
      calc
        P * (T - S) ≤ (2 * x) * (8 / (3 * x ^ 3)) :=
          mul_le_mul hP_le hrem_x hrem0 (by positivity)
        _ = (16 / 3) * (1 / x ^ 2) := by
          have hx0 : x ≠ 0 := by linarith
          field_simp
          ring
        _ ≤ 6 * (1 / x ^ 2) := by
          have hpos : 0 ≤ 1 / x ^ 2 := by positivity
          nlinarith
    have hdiff2 : |P * T - (1 + 3 / (2 * x))| ≤ 3 * (1 / x ^ 2) := by
      rw [hPT]
      have hident : 2 * (x + 1) / (2 * x - 1) - (1 + 3 / (2 * x)) =
          3 / (2 * x * (2 * x - 1)) := by
        have hx0 : x ≠ 0 := by linarith
        have hx2 : 2 * x - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [hident, abs_of_nonneg (div_nonneg (by positivity) (by nlinarith)), mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    calc
      |P * S - (1 + 3 / (2 * x))|
        = |(P * S - P * T) + (P * T - (1 + 3 / (2 * x)))| := by ring_nf
      _ ≤ |P * S - P * T| + |P * T - (1 + 3 / (2 * x))| := abs_add_le _ _
      _ ≤ 6 * (1 / x ^ 2) + 3 * (1 / x ^ 2) := add_le_add hdiff1 hdiff2
      _ ≤ 10 * (1 / x ^ 2) := by
        have hpos : 0 ≤ 1 / x ^ 2 := by positivity
        linarith

/-! ### 3. Barber's Harmonic Constant `ε_N`, Asymptotics, and Finite-Sample Dominance -/

/-- Barber's harmonic excess inflation term `ε_N = (H_N - 1) / (N - H_N)`, where
`H_N = ∑_{j=1}^N j⁻¹` is the `N`-th harmonic number. -/
def barberEps (N : ℕ) : ℝ :=
  ((harmonic N : ℝ) - 1) / ((N : ℝ) - (harmonic N : ℝ))

/-- Explicit formula for `barberEps N`. -/
theorem barberEps_def (N : ℕ) :
    barberEps N = ((harmonic N : ℝ) - 1) / ((N : ℝ) - (harmonic N : ℝ)) :=
  rfl

/-- For every `N ≥ 2`, the `N`-th harmonic number is strictly smaller than `N`, ensuring that the
denominator `N - H_N` of `barberEps N` is strictly positive. -/
theorem harmonic_lt_natCast {N : ℕ} (hN : 2 ≤ N) :
    (harmonic N : ℝ) < (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [harmonic]
  | succ k hk ih =>
    rw [harmonic_succ]
    push_cast
    have hk_inv : ((k : ℝ) + 1)⁻¹ < 1 := by
      refine inv_lt_one_of_one_lt₀ ?_
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    linarith

/-- For `2 ≤ N`, Barber's inflation factor `1 + ε_N` simplifies to `(N - 1) / (N - H_N)`. -/
theorem one_add_barberEps_eq {N : ℕ} (hN : 2 ≤ N) :
    1 + barberEps N = ((N : ℝ) - 1) / ((N : ℝ) - (harmonic N : ℝ)) := by
  have hsub : (N : ℝ) - (harmonic N : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (harmonic_lt_natCast hN).ne'
  rw [barberEps_def, one_add_div hsub]
  ring

private lemma harmonic_sub_log_sub_gamma_bounds {N : ℕ} (hN : 1 ≤ N) :
    0 < (harmonic N : ℝ) - (Real.log (N : ℝ) + Real.eulerMascheroniConstant) ∧
      (harmonic N : ℝ) - (Real.log (N : ℝ) + Real.eulerMascheroniConstant) ≤ 1 / (N : ℝ) := by
  have hupper := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  have hN0 : N ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq', hN0, ite_false] at hupper
  have hlower := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  simp only [Real.eulerMascheroniSeq] at hlower
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  constructor
  · linarith
  · have hlog : Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [← Real.log_div (by positivity) hN_pos.ne']
      have hdiv : ((N : ℝ) + 1) / (N : ℝ) = 1 + 1 / (N : ℝ) := by field_simp
      rw [hdiv]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    linarith

private lemma one_le_log_of_ge_three {N : ℕ} (hN : 3 ≤ N) :
    1 ≤ Real.log (N : ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma barber_denom_bounds {N : ℕ} (hN : 12 ≤ N) :
    (N : ℝ) / 2 ≤ (N : ℝ) - (harmonic N : ℝ) ∧
      1 ≤ (harmonic N : ℝ) ∧
      (harmonic N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hx12_nat : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set x : ℝ := (N : ℝ)
  have hx12 : 12 ≤ x := hx12_nat
  have hL1 : 1 ≤ Real.log x := one_le_log_of_ge_three (by omega)
  obtain ⟨hr0, hr1⟩ := harmonic_sub_log_sub_gamma_bounds (by omega : 1 ≤ N)
  have hγ_lt : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ_gt : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have h1x : 1 / x ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hx12
  have hH_le_L1 : (harmonic N : ℝ) ≤ Real.log x + 1 := by linarith
  have hlog_quarter : Real.log x ≤ x / 4 + 2 := by
    have hsplit : x = 4 * (x / 4) := by ring
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hl4 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hlx : Real.log (x / 4) ≤ x / 4 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Second-order asymptotic expansion of Barber's inflation factor:
`1 + ε_N = 1 + (log N + γ - 1) / N + O((log N)² / N²)` as `N → ∞`. -/
theorem one_add_barberEps_asymptotic :
    (fun N : ℕ ↦
      (1 + barberEps N) -
        (1 + (Real.log (N : ℝ) + Real.eulerMascheroniConstant - 1) / (N : ℝ))) =O[Filter.atTop]
      (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨9, Filter.eventually_atTop.mpr ⟨12, fun N hN ↦ ?_⟩⟩
  obtain ⟨hden_half, hH1, hH2L⟩ := barber_denom_bounds hN
  obtain ⟨hr0, hr1⟩ := harmonic_sub_log_sub_gamma_bounds (by omega : 1 ≤ N)
  have hL1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_ge_three (by omega)
  rw [barberEps_def]
  set x : ℝ := (N : ℝ)
  set H : ℝ := (harmonic N : ℝ)
  set L : ℝ := Real.log x
  set γ : ℝ := Real.eulerMascheroniConstant
  have hx_pos : 0 < x := by positivity
  have hden_pos : 0 < x - H := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hdecomp :
      (1 + (H - 1) / (x - H)) - (1 + (L + γ - 1) / x) =
        (H - 1) * H / (x * (x - H)) + (H - (L + γ)) / x := by
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hd0 : x - H ≠ 0 := hden_pos.ne'
    field_simp
    ring
  rw [hdecomp, abs_of_nonneg (add_nonneg
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
    (div_nonneg hr0.le hx_pos.le))]
  have hterm1 : (H - 1) * H / (x * (x - H)) ≤ 8 * (L ^ 2 / x ^ 2) := by
    have hnum : (H - 1) * H ≤ 4 * L ^ 2 := by nlinarith
    have hden : x ^ 2 / 2 ≤ x * (x - H) := by nlinarith
    calc
      (H - 1) * H / (x * (x - H)) ≤ (4 * L ^ 2) / (x * (x - H)) := by gcongr
      _ ≤ (4 * L ^ 2) / (x ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 8 * (L ^ 2 / x ^ 2) := by ring
  have hterm2 : (H - (L + γ)) / x ≤ L ^ 2 / x ^ 2 := by
    have hrx : (H - (L + γ)) / x ≤ (1 / x) / x := by gcongr
    refine hrx.trans ?_
    rw [div_div, ← sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  linarith

/-- Barber's excess inflation satisfies `ε_N = O((log N) / N)` as `N → ∞`. -/
theorem barberEps_isBigO_log_div :
    (fun N : ℕ ↦ barberEps N) =O[Filter.atTop]
      (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨12, fun N hN ↦ ?_⟩⟩
  obtain ⟨hden_half, hH1, hH2L⟩ := barber_denom_bounds hN
  have hL1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_ge_three (by omega)
  rw [barberEps_def]
  set x : ℝ := (N : ℝ)
  set H : ℝ := (harmonic N : ℝ)
  set L : ℝ := Real.log x
  have hx_pos : 0 < x := by positivity
  have hden_pos : 0 < x - H := by linarith
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) hden_pos.le),
    Real.norm_of_nonneg (div_nonneg (by linarith) hx_pos.le)]
  calc
    (H - 1) / (x - H) ≤ (2 * L) / (x - H) := by gcongr; linarith
    _ ≤ (2 * L) / (x / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_half
    _ = 4 * (L / x) := by ring

private lemma harmonic_mono : Monotone harmonic := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [harmonic_succ]
    exact le_add_of_le_of_nonneg ih (by positivity)

private lemma five_halves_lt_harmonic_of_ge_seven {N : ℕ} (hN : 7 ≤ N) :
    (5 : ℝ) / 2 < (harmonic N : ℝ) := by
  have h7 : (5 / 2 : ℚ) < harmonic 7 := by norm_num [harmonic]
  have hlt : ((5 / 2 : ℚ) : ℝ) < (harmonic N : ℝ) :=
    Rat.cast_lt.mpr (h7.trans_le (harmonic_mono hN))
  simpa using hlt

/-- At population size `N = 2`, the inflation factor `Γ_2` coincides with Barber's factor
`1 + ε_2 = 2`. -/
theorem gammaN_two_eq_one_add_barberEps :
    gammaN 2 = 1 + barberEps 2 := by
  rw [gammaN_two, barberEps_def]
  norm_num [harmonic]

/-- Strict finite-sample improvement over Barber's constant: for every `N ≥ 3`,
`Γ_N < 1 + ε_N`. -/
theorem gammaN_lt_one_add_barberEps {N : ℕ} (hN : 3 ≤ N) :
    gammaN N < 1 + barberEps N := by
  by_cases hN7 : N < 7
  · interval_cases N <;>
    · rw [gammaN_eq_gammaTerm_div_two (by omega), gammaTerm_def, barberEps_def]
      norm_num [harmonic, Finset.sum_Ico_succ_top]
  · push Not at hN7
    rw [one_add_barberEps_eq (by omega)]
    have hH_gt : (5 : ℝ) / 2 < (harmonic N : ℝ) := five_halves_lt_harmonic_of_ge_seven hN7
    have hH_lt : (harmonic N : ℝ) < (N : ℝ) := harmonic_lt_natCast (by omega)
    have hx7_nat : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN7
    set x : ℝ := (N : ℝ)
    set H : ℝ := (harmonic N : ℝ)
    have hx7 : 7 ≤ x := hx7_nat
    have hden_H : 0 < x - H := by linarith
    rcases Nat.even_or_odd N with hEven | hOdd
    · refine (gammaN_lt_of_even (by omega) hEven).trans ?_
      rw [div_lt_div_iff₀ (by nlinarith) hden_H]
      nlinarith
    · refine (gammaN_lt_of_odd (by omega) hOdd).trans ?_
      rw [div_lt_div_iff₀ (by linarith) hden_H]
      nlinarith

end Papers.arxiv_2608_04900

end
