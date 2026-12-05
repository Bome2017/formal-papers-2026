module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum, II", arXiv:2610.19545, https://arxiv.org/abs/2610.19545. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Frame

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite Normalized Orbits and Matrix Scaling (`arXiv:2610.19545v1`, Section 2)

Formalization of the finite-dimensional normalized orbit identities, tight-frame column-sum
necessity, finite frame operator matrix entries, and log-sum-exp matrix scaling from James Tian,
*Normalized Orbit Frames and Essential Spectrum, II* (`arXiv:2610.19545v1`):

1. Finite normalized orbit vectors `x_n = T^n g / ‖T^n g‖` in `ℂ^K`, coordinate inner-product
   modulus squares, double-sum norm identity, tight-frame bound `A = Q` and column-sum necessity,
   and diagonal/off-diagonal matrix entries of the finite frame operator relative to the standard
   orthonormal basis.
2. Existence of positive unit-norm weights `g : Fin K → ℝ` for any nondecreasing positive sequence
   `r : Fin K → ℝ` and `Q > 0` such that every normalized moment column has sum `Q` over
   `n < Q * K`, proved under standard Lean axioms via coerced log-sum-exp minimization on the
   zero-sum hyperplane.
3. Canonical truncation-level weight family `finiteScalingWeights` and zero-extension
   `extendFiniteWeights` to `ℕ → ℝ` for the finite-to-infinite limit passage.

## Main declarations

* `Papers.arxiv_2610_19545.finiteNormalizedOrbit`,
  `Papers.arxiv_2610_19545.finiteNormalizedOrbit_def`,
  `Papers.arxiv_2610_19545.finiteNormalizedOrbit_apply`.
* `Papers.arxiv_2610_19545.norm_inner_finiteNormalizedOrbit_single_sq`,
  `Papers.arxiv_2610_19545.norm_finiteNormalizedOrbit_eq_one`,
  `Papers.arxiv_2610_19545.sum_norm_inner_finiteNormalizedOrbit_single_sq`,
  `Papers.arxiv_2610_19545.tightFrame_bound_and_col_sum_of_isTightFrame`.
* `Papers.arxiv_2610_19545.isBesselFamily_finiteNormalizedOrbit`,
  `Papers.arxiv_2610_19545.inner_single_frameOperator_finiteNormalizedOrbit`,
  `Papers.arxiv_2610_19545.inner_single_frameOperator_finiteNormalizedOrbit_self`,
  `Papers.arxiv_2610_19545.inner_single_frameCLM_finiteNormalizedOrbit`,
  `Papers.arxiv_2610_19545.inner_single_frameCLM_finiteNormalizedOrbit_self`,
  `Papers.arxiv_2610_19545.isTightFrame_iff_frameOperator_eq_smul_id`.
* `Papers.arxiv_2610_19545.lem_2_1`,
  `Papers.arxiv_2610_19545.finiteScalingWeights`,
  `Papers.arxiv_2610_19545.extendFiniteWeights`.

## Source correspondence

From `orbit2.tex`, Section 2:

* `\label{eq:b-1}` and `\label{eq:b-1a}`: `finiteNormalizedOrbit`,
  `norm_inner_finiteNormalizedOrbit_single_sq`, `norm_finiteNormalizedOrbit_eq_one`.
* `\label{eq:b-2}`: `sum_norm_inner_finiteNormalizedOrbit_single_sq`.
* `\label{eq:b-3}` and `\label{eq:b-4}`: `tightFrame_bound_and_col_sum_of_isTightFrame`.
* Unnumbered Remark in `\label{sec:2}` (lines 360–383): `isBesselFamily_finiteNormalizedOrbit`,
  `inner_single_frameOperator_finiteNormalizedOrbit_self`,
  `inner_single_frameOperator_finiteNormalizedOrbit`,
  `inner_single_frameCLM_finiteNormalizedOrbit_self`,
  `inner_single_frameCLM_finiteNormalizedOrbit`,
  `isTightFrame_iff_frameOperator_eq_smul_id`.
* `\label{lem:2-1}`: `lem_2_1`, `finiteScalingWeights`, `finiteScalingWeights_pos`,
  `finiteScalingWeights_sum_sq`, `finiteScalingWeights_col_sum`, `extendFiniteWeights`.

## Formalization Notes

None.
-/

public section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2610_19545

/-! ### Finite normalized orbits and frame operator matrix entries -/

section FiniteNormalizedOrbit

/-- Finite-dimensional normalized orbit vector `x_n = T^n g / ‖T^n g‖` in `ℂ^K` associated to
coordinate weights `g : Fin K → ℝ`, radii `r : Fin K → ℝ`, and angles `θ : Fin K → ℝ`. -/
noncomputable def finiteNormalizedOrbit {K : ℕ} (g r θ : Fin K → ℝ) (n : ℕ) :
    EuclideanSpace ℂ (Fin K) :=
  WithLp.toLp 2 fun j ↦
    (((g j * r j ^ n / Real.sqrt (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) : ℝ) : ℂ) *
      Complex.exp ((n : ℂ) * (θ j : ℂ) * Complex.I))

/-- Definitional equation for `finiteNormalizedOrbit`. -/
theorem finiteNormalizedOrbit_def {K : ℕ} (g r θ : Fin K → ℝ) :
    finiteNormalizedOrbit g r θ = fun (n : ℕ) ↦
      WithLp.toLp 2 fun j ↦
        (((g j * r j ^ n / Real.sqrt (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) : ℝ) : ℂ) *
          Complex.exp ((n : ℂ) * (θ j : ℂ) * Complex.I)) := by
  rfl

/-- Coordinate evaluation formula for `finiteNormalizedOrbit`. -/
@[simp] theorem finiteNormalizedOrbit_apply {K : ℕ} (g r θ : Fin K → ℝ) (n : ℕ) (j : Fin K) :
    finiteNormalizedOrbit g r θ n j =
      (((g j * r j ^ n / Real.sqrt (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) : ℝ) : ℂ) *
        Complex.exp ((n : ℂ) * (θ j : ℂ) * Complex.I)) := by
  rfl

private lemma finiteMoment_pos {K : ℕ} (hK : 0 < K) {g r : Fin K → ℝ}
    (hg : ∀ i, 0 < g i) (hr : ∀ i, 0 < r i) (n : ℕ) :
    0 < ∑ i : Fin K, g i ^ 2 * r i ^ (2 * n) :=
  Finset.sum_pos (fun i _ ↦ mul_pos (sq_pos_of_pos (hg i)) (pow_pos (hr i) _))
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩

private lemma norm_finiteNormalizedOrbit_coord_sq {K : ℕ} {g r θ : Fin K → ℝ} {n : ℕ}
    (hm : 0 < ∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) (j : Fin K) :
    ‖finiteNormalizedOrbit g r θ n j‖ ^ 2 =
      (g j ^ 2 * r j ^ (2 * n)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) := by
  rw [finiteNormalizedOrbit_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp ((n : ℂ) * (θ j : ℂ) * Complex.I)‖ = 1 := by
    have harg : (n : ℂ) * (θ j : ℂ) * Complex.I = (((n : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by
      push_cast; rfl
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, sq_abs, div_pow, Real.sq_sqrt hm.le, mul_pow, ← pow_mul, mul_comm n 2]

/-- Squared modulus of the inner product of `finiteNormalizedOrbit g r θ n` with the `j`-th
standard basis vector when the moment denominator is positive. -/
theorem norm_inner_finiteNormalizedOrbit_single_sq {K : ℕ} {g r θ : Fin K → ℝ} {n : ℕ}
    (hm : 0 < ∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) (j : Fin K) :
    ‖⟪finiteNormalizedOrbit g r θ n, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2 =
      (g j ^ 2 * r j ^ (2 * n)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) := by
  rw [EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj]
  exact norm_finiteNormalizedOrbit_coord_sq hm j

/-- Every finite normalized orbit vector has unit Euclidean norm when its moment denominator is
positive. -/
theorem norm_finiteNormalizedOrbit_eq_one {K : ℕ} {g r θ : Fin K → ℝ} {n : ℕ}
    (hm : 0 < ∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) :
    ‖finiteNormalizedOrbit g r θ n‖ = 1 := by
  have hsq : ‖finiteNormalizedOrbit g r θ n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin K, ‖finiteNormalizedOrbit g r θ n j‖ ^ 2
        = ∑ j : Fin K, (g j ^ 2 * r j ^ (2 * n)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) :=
          Finset.sum_congr rfl fun j _ ↦ norm_finiteNormalizedOrbit_coord_sq hm j
      _ = (∑ j : Fin K, g j ^ 2 * r j ^ (2 * n)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) := by
          rw [← Finset.sum_div]
      _ = 1 := div_self hm.ne'
  nlinarith [norm_nonneg (finiteNormalizedOrbit g r θ n)]

private lemma norm_finiteNormalizedOrbit_le_one {K : ℕ} (g r θ : Fin K → ℝ) (n : ℕ) :
    ‖finiteNormalizedOrbit g r θ n‖ ≤ 1 := by
  by_cases hm : 0 < ∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)
  · exact (norm_finiteNormalizedOrbit_eq_one hm).le
  · have hsqrt : Real.sqrt (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (not_lt.mp hm)
    have hzero : finiteNormalizedOrbit g r θ n = 0 := by
      ext j
      simp [finiteNormalizedOrbit_apply, hsqrt]
    rw [hzero, norm_zero]
    exact zero_le_one

/-- Double sum of squared inner-product moduli of the first `Q * K` finite normalized orbit
vectors against the standard orthonormal basis equals `Q * K`. -/
theorem sum_norm_inner_finiteNormalizedOrbit_single_sq {K Q : ℕ} (hK : 0 < K)
    {g r : Fin K → ℝ} (hg : ∀ j, 0 < g j) (hr : ∀ j, 0 < r j) (θ : Fin K → ℝ) :
    (∑ n : Fin (Q * K), ∑ j : Fin K,
      ‖⟪finiteNormalizedOrbit g r θ n.1, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2) =
      ((Q * K : ℕ) : ℝ) := by
  have hrow : ∀ n : Fin (Q * K),
      (∑ j : Fin K,
        ‖⟪finiteNormalizedOrbit g r θ n.1, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2) = 1 := by
    intro n
    have hm := finiteMoment_pos hK hg hr n.1
    calc ∑ j : Fin K, ‖⟪finiteNormalizedOrbit g r θ n.1, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2
        = ∑ j : Fin K, (g j ^ 2 * r j ^ (2 * n.1)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n.1)) :=
          Finset.sum_congr rfl fun j _ ↦ norm_inner_finiteNormalizedOrbit_single_sq hm j
      _ = (∑ j : Fin K, g j ^ 2 * r j ^ (2 * n.1)) /
            (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n.1)) := by
          rw [← Finset.sum_div]
      _ = 1 := div_self hm.ne'
  simp [hrow]

/-- If the first `Q * K` finite normalized orbit vectors in `ℂ^K` form an `A`-tight frame for
positive weights and positive radii, then the tight frame bound is `A = Q` and every normalized
moment column sums to `Q`. -/
theorem tightFrame_bound_and_col_sum_of_isTightFrame {K Q : ℕ} (hK : 0 < K)
    {g r : Fin K → ℝ} (hg : ∀ j, 0 < g j) (hr : ∀ j, 0 < r j)
    {θ : Fin K → ℝ} {A : ℝ}
    (hf : IsTightFrame ℂ (fun n : Fin (Q * K) ↦ finiteNormalizedOrbit g r θ n.1) A) :
    A = (Q : ℝ) ∧
      ∀ j : Fin K, ∑ n ∈ Finset.range (Q * K),
        (g j ^ 2 * r j ^ (2 * n)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) = (Q : ℝ) := by
  have hframe := isHilbertFrame_iff.mp (isTightFrame_iff.mp hf)
  have htight : ∀ h : EuclideanSpace ℂ (Fin K),
      (∑ n : Fin (Q * K), ‖⟪finiteNormalizedOrbit g r θ n.1, h⟫_ℂ‖ ^ 2) = A * ‖h‖ ^ 2 := by
    intro h
    have hb := (hframe.2.2 h).2
    rw [tsum_fintype] at hb
    exact le_antisymm hb.2 hb.1
  have hbasis : ∀ j : Fin K,
      (∑ n : Fin (Q * K),
        ‖⟪finiteNormalizedOrbit g r θ n.1, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2) = A := by
    intro j
    have hnorm : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 :=
      EuclideanSpace.orthonormal_single.1 j
    simpa [hnorm] using htight (EuclideanSpace.single j (1 : ℂ))
  have hA : A = (Q : ℝ) := by
    have hKA : (K : ℝ) * A = (K : ℝ) * (Q : ℝ) := by
      calc (K : ℝ) * A = ∑ _j : Fin K, A := by simp
        _ = ∑ j : Fin K, ∑ n : Fin (Q * K),
              ‖⟪finiteNormalizedOrbit g r θ n.1, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ (hbasis j).symm
        _ = ∑ n : Fin (Q * K), ∑ j : Fin K,
              ‖⟪finiteNormalizedOrbit g r θ n.1, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2 :=
            Finset.sum_comm
        _ = ((Q * K : ℕ) : ℝ) := sum_norm_inner_finiteNormalizedOrbit_single_sq hK hg hr θ
        _ = (K : ℝ) * (Q : ℝ) := by push_cast; ring
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hK.ne') hKA
  refine ⟨hA, fun j ↦ ?_⟩
  rw [← Fin.sum_univ_eq_sum_range
    (fun n ↦ (g j ^ 2 * r j ^ (2 * n)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)))]
  calc ∑ n : Fin (Q * K),
        (g j ^ 2 * r j ^ (2 * n.1)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n.1))
      = ∑ n : Fin (Q * K),
          ‖⟪finiteNormalizedOrbit g r θ n.1, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun n _ ↦
          (norm_inner_finiteNormalizedOrbit_single_sq (finiteMoment_pos hK hg hr n.1) j).symm
    _ = A := hbasis j
    _ = (Q : ℝ) := hA

/-- Any finite prefix of `finiteNormalizedOrbit g r θ` of length `N` is a Bessel family with
bound `N`. -/
theorem isBesselFamily_finiteNormalizedOrbit {K : ℕ} (g r θ : Fin K → ℝ) (N : ℕ) :
    IsBesselFamily ℂ (fun n : Fin N ↦ finiteNormalizedOrbit g r θ n.1) (N : ℝ) := by
  rw [isBesselFamily_iff]
  refine ⟨Nat.cast_nonneg N, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype]
  calc ∑ n : Fin N, ‖⟪finiteNormalizedOrbit g r θ n.1, x⟫_ℂ‖ ^ 2
      ≤ ∑ _n : Fin N, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hcs : ‖⟪finiteNormalizedOrbit g r θ n.1, x⟫_ℂ‖ ≤ ‖x‖ :=
          (norm_inner_le_norm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg x)
              (norm_finiteNormalizedOrbit_le_one g r θ n.1))
        exact sq_le_sq.mpr (by simpa [abs_norm] using hcs)
    _ = (N : ℝ) * ‖x‖ ^ 2 := by simp

/-- Matrix entry `⟪e_i, S e_j⟫` of the finite normalized-orbit frame operator `S` relative to the
standard orthonormal basis of `ℂ^K`. -/
theorem inner_single_frameOperator_finiteNormalizedOrbit {K Q : ℕ} (hK : 0 < K)
    {g r : Fin K → ℝ} (hg : ∀ k, 0 < g k) (hr : ∀ k, 0 < r k)
    (θ : Fin K → ℝ) (i j : Fin K) :
    ⟪EuclideanSpace.single i (1 : ℂ),
      TauCeti.frameOperator ℂ
        (fun n : Fin (Q * K) ↦ finiteNormalizedOrbit g r θ n.1)
        (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      ∑ n ∈ Finset.range (Q * K),
        (((g i * g j * (r i * r j) ^ n) /
          (∑ k : Fin K, g k ^ 2 * r k ^ (2 * n)) : ℝ) : ℂ) *
          Complex.exp ((n : ℂ) * ((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
  rw [TauCeti.frameOperator_apply, inner_sum, ← Fin.sum_univ_eq_sum_range
    (fun n ↦ (((g i * g j * (r i * r j) ^ n) /
      (∑ k : Fin K, g k ^ 2 * r k ^ (2 * n)) : ℝ) : ℂ) *
      Complex.exp ((n : ℂ) * ((θ i - θ j : ℝ) : ℂ) * Complex.I))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hm := finiteMoment_pos hK hg hr n.1
  rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp only [map_one, one_mul, finiteNormalizedOrbit_apply, map_mul, map_natCast,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj, mul_neg]
  set S : ℝ := ∑ k : Fin K, g k ^ 2 * r k ^ (2 * n.1)
  have hreal :
      (g j * r j ^ n.1 / Real.sqrt S) * (g i * r i ^ n.1 / Real.sqrt S) =
        (g i * g j * (r i * r j) ^ n.1) / S := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hm.le, mul_pow]
    ring
  calc (((g j * r j ^ n.1 / Real.sqrt S : ℝ) : ℂ) *
          Complex.exp (-((n.1 : ℂ) * (θ j : ℂ) * Complex.I))) *
        (((g i * r i ^ n.1 / Real.sqrt S : ℝ) : ℂ) *
          Complex.exp ((n.1 : ℂ) * (θ i : ℂ) * Complex.I))
      = (((g j * r j ^ n.1 / Real.sqrt S) * (g i * r i ^ n.1 / Real.sqrt S) : ℝ) : ℂ) *
          (Complex.exp ((n.1 : ℂ) * (θ i : ℂ) * Complex.I) *
            Complex.exp (-((n.1 : ℂ) * (θ j : ℂ) * Complex.I))) := by
        push_cast; ring
    _ = (((g i * g j * (r i * r j) ^ n.1) / S : ℝ) : ℂ) *
          Complex.exp ((n.1 : ℂ) * ((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
        rw [hreal, ← Complex.exp_add]
        congr 2
        push_cast
        ring

/-- Diagonal matrix entry `⟪e_j, S e_j⟫` of the finite normalized-orbit frame operator equals the
angle-independent `j`-th normalized moment column sum. -/
theorem inner_single_frameOperator_finiteNormalizedOrbit_self {K Q : ℕ} (hK : 0 < K)
    {g r : Fin K → ℝ} (hg : ∀ k, 0 < g k) (hr : ∀ k, 0 < r k)
    (θ : Fin K → ℝ) (j : Fin K) :
    ⟪EuclideanSpace.single j (1 : ℂ),
      TauCeti.frameOperator ℂ
        (fun n : Fin (Q * K) ↦ finiteNormalizedOrbit g r θ n.1)
        (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      ((∑ n ∈ Finset.range (Q * K),
        (g j ^ 2 * r j ^ (2 * n)) / (∑ k : Fin K, g k ^ 2 * r k ^ (2 * n)) : ℝ) : ℂ) := by
  rw [inner_single_frameOperator_finiteNormalizedOrbit hK hg hr θ j j, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hrpow : (r j * r j) ^ n = r j ^ (2 * n) := by
    rw [← sq, ← pow_mul]
  simp [sub_self, hrpow, sq (g j)]

/-- Matrix entry `⟪e_i, S e_j⟫` for the bounded frame operator `hv.frameCLM` of a finite
normalized-orbit Bessel family. -/
theorem inner_single_frameCLM_finiteNormalizedOrbit {K Q : ℕ} (hK : 0 < K)
    {g r : Fin K → ℝ} (hg : ∀ k, 0 < g k) (hr : ∀ k, 0 < r k)
    {θ : Fin K → ℝ} {B : ℝ}
    (hv : IsBesselFamily ℂ (fun n : Fin (Q * K) ↦ finiteNormalizedOrbit g r θ n.1) B)
    (i j : Fin K) :
    ⟪EuclideanSpace.single i (1 : ℂ),
      hv.frameCLM (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      ∑ n ∈ Finset.range (Q * K),
        (((g i * g j * (r i * r j) ^ n) /
          (∑ k : Fin K, g k ^ 2 * r k ^ (2 * n)) : ℝ) : ℂ) *
          Complex.exp ((n : ℂ) * ((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
  rw [hv.frameCLM_apply_eq_tauCeti_frameOperator]
  exact inner_single_frameOperator_finiteNormalizedOrbit hK hg hr θ i j

/-- Diagonal matrix entry `⟪e_j, S e_j⟫` for the bounded frame operator `hv.frameCLM` of a finite
normalized-orbit Bessel family. -/
theorem inner_single_frameCLM_finiteNormalizedOrbit_self {K Q : ℕ} (hK : 0 < K)
    {g r : Fin K → ℝ} (hg : ∀ k, 0 < g k) (hr : ∀ k, 0 < r k)
    {θ : Fin K → ℝ} {B : ℝ}
    (hv : IsBesselFamily ℂ (fun n : Fin (Q * K) ↦ finiteNormalizedOrbit g r θ n.1) B)
    (j : Fin K) :
    ⟪EuclideanSpace.single j (1 : ℂ),
      hv.frameCLM (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      ((∑ n ∈ Finset.range (Q * K),
        (g j ^ 2 * r j ^ (2 * n)) / (∑ k : Fin K, g k ^ 2 * r k ^ (2 * n)) : ℝ) : ℂ) := by
  rw [hv.frameCLM_apply_eq_tauCeti_frameOperator]
  exact inner_single_frameOperator_finiteNormalizedOrbit_self hK hg hr θ j

/-- Over `ℂ`, a finite family `v : ι → H` forms an `A`-tight frame (`A > 0`) if and only if its
frame operator equals `A • id`. -/
theorem isTightFrame_iff_frameOperator_eq_smul_id {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : ι → H} {A : ℝ} (hA : 0 < A) :
    IsTightFrame ℂ v A ↔ TauCeti.frameOperator ℂ v = (A : ℂ) • LinearMap.id := by
  have hquad : ∀ x : H,
      ⟪TauCeti.frameOperator ℂ v x, x⟫_ℂ = ((∑ i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [TauCeti.frameOperator_apply, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_mul]
    norm_cast
  constructor
  · intro hf
    have hframe := isHilbertFrame_iff.mp (isTightFrame_iff.mp hf)
    rw [← sub_eq_zero, ← inner_map_self_eq_zero]
    intro x
    have hsum : (∑ i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2) = A * ‖x‖ ^ 2 := by
      have hb := (hframe.2.2 x).2
      rw [tsum_fintype] at hb
      exact le_antisymm hb.2 hb.1
    rw [LinearMap.sub_apply, inner_sub_left, hquad x, hsum, LinearMap.smul_apply,
      LinearMap.id_apply, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, sub_self]
  · intro hS
    rw [isTightFrame_iff, isHilbertFrame_iff]
    refine ⟨hA, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype]
    have hself : ((∑ i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ((A * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hquad x, hS, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
        inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    have heq : (∑ i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2) = A * ‖x‖ ^ 2 := Complex.ofReal_injective hself
    exact ⟨heq.ge, heq.le⟩

end FiniteNormalizedOrbit

/-! ### Finite matrix scaling via log-sum-exp minimization -/

section FiniteWeights

/-- For any positive nondecreasing finite radius sequence `r : Fin K → ℝ` (`K > 0`) and any
positive integer `Q > 0`, there exist positive weights `g : Fin K → ℝ` with `∑ j, g j ^ 2 = 1`
such that every normalized moment column `j : Fin K` sums to `Q` over `n < Q * K`. -/
theorem lem_2_1 {K Q : ℕ} (hK : 0 < K) (hQ : 0 < Q) (r : Fin K → ℝ)
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) :
    ∃ g : Fin K → ℝ, (∀ j, 0 < g j) ∧ (∑ j, g j ^ 2 = 1) ∧
      ∀ j : Fin K, ∑ n ∈ Finset.range (Q * K),
        (g j ^ 2 * r j ^ (2 * n)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) = (Q : ℝ) := by
  let j₀ : Fin K := ⟨0, hK⟩
  let Φ : (Fin K → ℝ) → ℝ := fun y ↦
    ∑ n ∈ Finset.range (Q * K), Real.log (∑ i : Fin K, Real.exp (y i) * r i ^ (2 * n))
  have hS_pos : ∀ (y : Fin K → ℝ) (n : ℕ), 0 < ∑ i : Fin K, Real.exp (y i) * r i ^ (2 * n) :=
    fun y n ↦ Finset.sum_pos (fun i _ ↦ mul_pos (Real.exp_pos (y i)) (pow_pos (hr_pos i) _))
      ⟨j₀, Finset.mem_univ j₀⟩
  have hΦ_cont : Continuous Φ := by
    have hterm_cont : ∀ n : ℕ, Continuous
        (fun y : Fin K → ℝ ↦ Real.log (∑ i : Fin K, Real.exp (y i) * r i ^ (2 * n))) :=
      fun n ↦ Continuous.log (by fun_prop) fun y ↦ (hS_pos y n).ne'
    dsimp only [Φ]
    fun_prop
  let c₀ : ℝ := ∑ n ∈ Finset.range (Q * K), Real.log (r j₀ ^ (2 * n))
  have hQK_pos : (0 : ℝ) < (Q * K : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hQ hK)
  have hΦ_lower : ∀ (y : Fin K → ℝ) (j : Fin K), ((Q * K : ℕ) : ℝ) * y j + c₀ ≤ Φ y := by
    intro y j
    have hterm : ∀ n ∈ Finset.range (Q * K),
        y j + Real.log (r j₀ ^ (2 * n)) ≤
          Real.log (∑ i : Fin K, Real.exp (y i) * r i ^ (2 * n)) := by
      intro n _
      have hrj : r j₀ ≤ r j := hr_mono (show j₀ ≤ j from Nat.zero_le j.1)
      have hpow : r j₀ ^ (2 * n) ≤ r j ^ (2 * n) :=
        pow_le_pow_left₀ (hr_pos j₀).le hrj (2 * n)
      have hsingle : Real.exp (y j) * r j₀ ^ (2 * n) ≤
          ∑ i : Fin K, Real.exp (y i) * r i ^ (2 * n) := by
        calc Real.exp (y j) * r j₀ ^ (2 * n) ≤ Real.exp (y j) * r j ^ (2 * n) :=
              mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
          _ ≤ ∑ i : Fin K, Real.exp (y i) * r i ^ (2 * n) :=
              Finset.single_le_sum (fun i _ ↦ mul_nonneg (Real.exp_pos _).le
                (pow_nonneg (hr_pos i).le _)) (Finset.mem_univ j)
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos (hr_pos j₀) _)) hsingle
      rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (hr_pos j₀) _).ne', Real.log_exp] at hlog
      exact hlog
    calc ((Q * K : ℕ) : ℝ) * y j + c₀
        = ∑ n ∈ Finset.range (Q * K), (y j + Real.log (r j₀ ^ (2 * n))) := by
          simp [c₀, Finset.sum_add_distrib, nsmul_eq_mul]
      _ ≤ Φ y := Finset.sum_le_sum hterm
  let M₀ : ℝ := max 1 ((Φ 0 - c₀ + 1) / ((Q * K : ℕ) : ℝ))
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let H : Set (Fin K → ℝ) := {y | ∑ j : Fin K, y j = 0}
  let B : Set (Fin K → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-(((K : ℝ) - 1) * M₀)) M₀
  let C : Set (Fin K → ℝ) := H ∩ B
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hH_closed : IsClosed H :=
    isClosed_eq (by fun_prop) continuous_const
  have hC_compact : IsCompact C :=
    hB_compact.of_isClosed_subset (hH_closed.inter hB_compact.isClosed) Set.inter_subset_right
  have hK_ge1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h0_mem_C : (0 : Fin K → ℝ) ∈ C := by
    refine ⟨by simp [H], fun j _ ↦ ⟨?_, hM₀_pos.le⟩⟩
    simp only [Pi.zero_apply]
    nlinarith
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ :=
    hC_compact.exists_isMinOn ⟨0, h0_mem_C⟩ hΦ_cont.continuousOn
  have hyStar_H : ∑ j : Fin K, yStar j = 0 := hyStar_mem.1
  have hyStar_global : ∀ y ∈ H, Φ yStar ≤ Φ y := by
    intro y hyH
    by_cases hyC : y ∈ C
    · exact hyStar_min hyC
    · have hex : ∃ j : Fin K, M₀ < y j := by
        by_contra hall
        push Not at hall
        apply hyC
        refine ⟨hyH, fun j _ ↦ ⟨?_, hall j⟩⟩
        have hsum_erase : ∑ i ∈ Finset.univ.erase j, y i ≤ ((K : ℝ) - 1) * M₀ := by
          have hcard : (Finset.univ.erase j : Finset (Fin K)).card = K - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
          calc ∑ i ∈ Finset.univ.erase j, y i
              ≤ ∑ _i ∈ Finset.univ.erase j, M₀ := Finset.sum_le_sum fun i _ ↦ hall i
            _ = ((K - 1 : ℕ) : ℝ) * M₀ := by simp [hcard]
            _ = ((K : ℝ) - 1) * M₀ := by rw [Nat.cast_sub hK, Nat.cast_one]
        have hyj : y j = -(∑ i ∈ Finset.univ.erase j, y i) := by
          have hadd := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
          rw [hyH] at hadd
          linarith
        linarith
      obtain ⟨j, hj⟩ := hex
      have hM₀_ge : (Φ 0 - c₀ + 1) / ((Q * K : ℕ) : ℝ) ≤ M₀ := le_max_right _ _
      have hΦ0_lt : Φ 0 < Φ y := by
        have h1 : Φ 0 + 1 ≤ ((Q * K : ℕ) : ℝ) * M₀ + c₀ := by
          have hmul := (div_le_iff₀' hQK_pos).mp hM₀_ge
          linarith
        have h2 : ((Q * K : ℕ) : ℝ) * M₀ + c₀ < ((Q * K : ℕ) : ℝ) * y j + c₀ := by
          linarith [mul_lt_mul_of_pos_left hj hQK_pos]
        linarith [hΦ_lower y j]
      exact (hyStar_min h0_mem_C).trans hΦ0_lt.le
  let P : Fin K → ℝ := fun m ↦
    ∑ n ∈ Finset.range (Q * K),
      (Real.exp (yStar m) * r m ^ (2 * n)) / (∑ i : Fin K, Real.exp (yStar i) * r i ^ (2 * n))
  have hP_eq : ∀ j k : Fin K, P j = P k := by
    intro j k
    let v : Fin K → ℝ := Pi.single j 1 - Pi.single k 1
    let φ : ℝ → ℝ := fun t ↦ Φ (yStar + t • v)
    have hv_sum : ∑ i : Fin K, v i = 0 := by
      simp [v, Finset.sum_sub_distrib]
    have hmin_φ : IsLocalMin φ 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp only [φ]
      rw [zero_smul, add_zero]
      refine hyStar_global _ ?_
      change ∑ i : Fin K, (yStar i + t * v i) = 0
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hyStar_H, hv_sum, mul_zero, add_zero]
    have hderiv_zero : deriv φ 0 = 0 := hmin_φ.deriv_eq_zero
    have hhasDeriv_term : ∀ n : ℕ,
        HasDerivAt (fun t ↦ Real.log (∑ i : Fin K, Real.exp (yStar i + t * v i) * r i ^ (2 * n)))
          ((Real.exp (yStar j) * r j ^ (2 * n) - Real.exp (yStar k) * r k ^ (2 * n)) /
            (∑ i : Fin K, Real.exp (yStar i) * r i ^ (2 * n))) 0 := by
      intro n
      have hcoord : ∀ i : Fin K,
          HasDerivAt (fun t ↦ Real.exp (yStar i + t * v i) * r i ^ (2 * n))
            (v i * Real.exp (yStar i) * r i ^ (2 * n)) 0 := fun i ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ yStar i + t * v i) (v i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (yStar i)
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (yStar i + t * v i))
            (Real.exp (yStar i) * v i) 0 := by
          simpa using hlin.exp
        simpa [mul_assoc, mul_comm (Real.exp (yStar i)) (v i)] using hexp.mul_const (r i ^ (2 * n))
      have hsum : HasDerivAt (fun t ↦ ∑ i : Fin K, Real.exp (yStar i + t * v i) * r i ^ (2 * n))
          (∑ i : Fin K, v i * Real.exp (yStar i) * r i ^ (2 * n)) 0 :=
        HasDerivAt.fun_sum fun i _ ↦ hcoord i
      have hsum_val :
          (∑ i : Fin K, v i * Real.exp (yStar i) * r i ^ (2 * n)) =
            Real.exp (yStar j) * r j ^ (2 * n) - Real.exp (yStar k) * r k ^ (2 * n) := by
        simp only [v, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_val] at hsum
      have hpos_val : (∑ i : Fin K, Real.exp (yStar i + 0 * v i) * r i ^ (2 * n)) ≠ 0 := by
        simpa using (hS_pos yStar n).ne'
      simpa using hsum.log hpos_val
    have hhasDeriv_φ : HasDerivAt φ (P j - P k) 0 := by
      have hsum := HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range (Q * K)) ↦ hhasDeriv_term n
      have heq_sub :
          (∑ n ∈ Finset.range (Q * K),
            (Real.exp (yStar j) * r j ^ (2 * n) - Real.exp (yStar k) * r k ^ (2 * n)) /
              (∑ i : Fin K, Real.exp (yStar i) * r i ^ (2 * n))) = P j - P k := by
        simp only [P, sub_div, Finset.sum_sub_distrib]
      rw [heq_sub] at hsum
      simpa [φ, Φ, v] using hsum
    have hval := hhasDeriv_φ.deriv
    rw [hderiv_zero] at hval
    linarith
  have hP_sum : ∑ j : Fin K, P j = ((Q * K : ℕ) : ℝ) := by
    calc ∑ j : Fin K, P j
        = ∑ n ∈ Finset.range (Q * K),
            (∑ j : Fin K, Real.exp (yStar j) * r j ^ (2 * n)) /
              (∑ i : Fin K, Real.exp (yStar i) * r i ^ (2 * n)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finset.sum_div]
      _ = ∑ _n ∈ Finset.range (Q * K), (1 : ℝ) :=
          Finset.sum_congr rfl fun n _ ↦ div_self (hS_pos yStar n).ne'
      _ = ((Q * K : ℕ) : ℝ) := by simp
  have hP_val : ∀ j : Fin K, P j = (Q : ℝ) := by
    intro j
    have hmul : (K : ℝ) * P j = (K : ℝ) * (Q : ℝ) := by
      calc (K : ℝ) * P j = ∑ _k : Fin K, P j := by simp
        _ = ∑ k : Fin K, P k := Finset.sum_congr rfl fun k _ ↦ hP_eq j k
        _ = ((Q * K : ℕ) : ℝ) := hP_sum
        _ = (K : ℝ) * (Q : ℝ) := by push_cast; ring
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    exact mul_left_cancel₀ hK_ne hmul
  let Z : ℝ := ∑ i : Fin K, Real.exp (yStar i)
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨j₀, Finset.mem_univ j₀⟩
  let g : Fin K → ℝ := fun j ↦ Real.sqrt (Real.exp (yStar j) / Z)
  refine ⟨g, fun j ↦ Real.sqrt_pos.mpr (div_pos (Real.exp_pos _) hZ_pos), ?_, fun j ↦ ?_⟩
  · have hsq : ∀ i : Fin K, g i ^ 2 = Real.exp (yStar i) / Z := fun i ↦
      Real.sq_sqrt (div_pos (Real.exp_pos _) hZ_pos).le
    simp_rw [hsq, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  · have hsq : ∀ i : Fin K, g i ^ 2 = Real.exp (yStar i) / Z := fun i ↦
      Real.sq_sqrt (div_pos (Real.exp_pos _) hZ_pos).le
    have hratio : ∀ n : ℕ,
        (g j ^ 2 * r j ^ (2 * n)) / (∑ i : Fin K, g i ^ 2 * r i ^ (2 * n)) =
          (Real.exp (yStar j) * r j ^ (2 * n)) /
            (∑ i : Fin K, Real.exp (yStar i) * r i ^ (2 * n)) := fun n ↦ by
      simp_rw [hsq, div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_div_div_cancel_right₀ hZ_pos.ne' _ _
    simp_rw [hratio]
    exact hP_val j

/-- Chosen finite-dimensional scaling weights on `Fin (k + 1)` associated to `Q > 0` and a
positive nondecreasing radius sequence `r : ℕ → ℝ`. -/
noncomputable def finiteScalingWeights {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k : ℕ) : Fin (k + 1) → ℝ :=
  (lem_2_1 (Nat.succ_pos k) hQ (fun j : Fin (k + 1) ↦ r j.1)
    (fun j ↦ hr_pos j.1) (fun _ _ h ↦ hr_mono h)).choose

/-- Positivity of every coordinate of `finiteScalingWeights`. -/
theorem finiteScalingWeights_pos {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k : ℕ) (j : Fin (k + 1)) :
    0 < finiteScalingWeights hQ hr_pos hr_mono k j :=
  (lem_2_1 (Nat.succ_pos k) hQ (fun j : Fin (k + 1) ↦ r j.1)
    (fun j ↦ hr_pos j.1) (fun _ _ h ↦ hr_mono h)).choose_spec.1 j

/-- Unit squared `ℓ²` norm of `finiteScalingWeights` at every truncation level `k`. -/
theorem finiteScalingWeights_sum_sq {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k : ℕ) :
    ∑ j : Fin (k + 1), finiteScalingWeights hQ hr_pos hr_mono k j ^ 2 = 1 :=
  (lem_2_1 (Nat.succ_pos k) hQ (fun j : Fin (k + 1) ↦ r j.1)
    (fun j ↦ hr_pos j.1) (fun _ _ h ↦ hr_mono h)).choose_spec.2.1

/-- Normalized moment column-sum identity for `finiteScalingWeights` at truncation level `k`. -/
theorem finiteScalingWeights_col_sum {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k : ℕ) (j : Fin (k + 1)) :
    ∑ n ∈ Finset.range (Q * (k + 1)),
      (finiteScalingWeights hQ hr_pos hr_mono k j ^ 2 * r j.1 ^ (2 * n)) /
        (∑ i : Fin (k + 1),
          finiteScalingWeights hQ hr_pos hr_mono k i ^ 2 * r i.1 ^ (2 * n)) = (Q : ℝ) :=
  (lem_2_1 (Nat.succ_pos k) hQ (fun j : Fin (k + 1) ↦ r j.1)
    (fun j ↦ hr_pos j.1) (fun _ _ h ↦ hr_mono h)).choose_spec.2.2 j

/-- Zero-extended coordinate sequence `ℕ → ℝ` associated to a finite weight family
`gFin : ∀ k : ℕ, Fin (k + 1) → ℝ`. -/
def extendFiniteWeights (gFin : ∀ k : ℕ, Fin (k + 1) → ℝ) (k j : ℕ) : ℝ :=
  if h : j < k + 1 then gFin k ⟨j, h⟩ else 0

/-- Definitional equation for `extendFiniteWeights`. -/
theorem extendFiniteWeights_def (gFin : ∀ k : ℕ, Fin (k + 1) → ℝ) (k j : ℕ) :
    extendFiniteWeights gFin k j = if h : j < k + 1 then gFin k ⟨j, h⟩ else 0 := by rfl

/-- Evaluation of `extendFiniteWeights` within the active finite block `j < k + 1`. -/
@[simp] theorem extendFiniteWeights_of_lt {gFin : ∀ k : ℕ, Fin (k + 1) → ℝ} {k j : ℕ}
    (h : j < k + 1) : extendFiniteWeights gFin k j = gFin k ⟨j, h⟩ := by
  simp [extendFiniteWeights_def, h]

/-- Evaluation of `extendFiniteWeights` outside the active finite block `k + 1 ≤ j`. -/
@[simp] theorem extendFiniteWeights_of_le {gFin : ∀ k : ℕ, Fin (k + 1) → ℝ} {k j : ℕ}
    (h : k + 1 ≤ j) : extendFiniteWeights gFin k j = 0 := by
  simp [extendFiniteWeights_def, Nat.not_lt.mpr h]

/-- Every coordinate of `extendFiniteWeights` lies in `[0, 1]` for any positive unit-norm finite
weight family. -/
theorem extendFiniteWeights_mem_Icc {gFin : ∀ k : ℕ, Fin (k + 1) → ℝ}
    (hg_pos : ∀ k (j : Fin (k + 1)), 0 < gFin k j)
    (hg_sum : ∀ k, ∑ j : Fin (k + 1), gFin k j ^ 2 = 1) (k j : ℕ) :
    extendFiniteWeights gFin k j ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hj : j < k + 1
  · rw [extendFiniteWeights_of_lt hj]
    have hpos : 0 ≤ gFin k ⟨j, hj⟩ := (hg_pos k ⟨j, hj⟩).le
    have hsq_le : gFin k ⟨j, hj⟩ ^ 2 ≤ 1 := by
      rw [← hg_sum k]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨j, hj⟩ : Fin (k + 1)))
    have hle : gFin k ⟨j, hj⟩ ≤ 1 := by nlinarith
    exact ⟨hpos, hle⟩
  · rw [extendFiniteWeights_of_le (Nat.not_lt.mp hj)]
    exact ⟨le_rfl, zero_le_one⟩

end FiniteWeights

end Papers.arxiv_2610_19545
