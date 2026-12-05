module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Schur
public import Papers.arxiv_2610_04873.TaylorCoeff

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Carleman State Lift, Infinite Operators, and Pointwise Identities

This module defines the Carleman lifted state $\Psi(x) = [x, x^2, x^3, \dots]^\top$, the infinite
bilinearization matrices $\mathbf{A}, \mathbf{B}, \mathbf{D}, \mathbf{b}_0, \mathbf{Q}$, the
anti-diagonal sum map $\pi_m(\mathbf{P})$, the lower-triangular Toeplitz matrix $\mathbf{\Pi}$,
and proves the pointwise multiplication identities, lifted Carleman ODE, quadratic cost identity,
Toeplitz-series multiplication identity, and chain-rule HJB reduction from Section 3 of
`arXiv:2610.04873v1` (`2026-10-04`).

## Main declarations

* `Papers.«arxiv-2610.04873».summable_norm_taylorCoeff`,
  `Papers.«arxiv-2610.04873».summable_prod_of_summable_norm`,
  `Papers.«arxiv-2610.04873».summable_tail_of_bound`,
  `Papers.«arxiv-2610.04873».hasFPowerSeriesOnBall_liftedU_of_bound`: summability and power-series
  helpers.
* `Papers.«arxiv-2610.04873».carlemanState`, `Papers.«arxiv-2610.04873».carlemanA`,
  `Papers.«arxiv-2610.04873».carlemanB`, `Papers.«arxiv-2610.04873».carlemanD`,
  `Papers.«arxiv-2610.04873».carlemanB0`, `Papers.«arxiv-2610.04873».carlemanQ`,
  `Papers.«arxiv-2610.04873».piCoeff`, `Papers.«arxiv-2610.04873».carlemanPi`,
  `Papers.«arxiv-2610.04873».carlemanF`, `Papers.«arxiv-2610.04873».carlemanG`,
  `Papers.«arxiv-2610.04873».carlemanAbar`.
* `Papers.«arxiv-2610.04873».hasSum_carlemanA_mul_carlemanState`,
  `Papers.«arxiv-2610.04873».hasSum_carlemanB_mul_carlemanState`,
  `Papers.«arxiv-2610.04873».carleman_ODE_eq`, `Papers.«arxiv-2610.04873».hasSum_carlemanQ_quad`,
  `Papers.«arxiv-2610.04873».hasSum_carlemanPi_mul_eval`,
  `Papers.«arxiv-2610.04873».carleman_chain_rule_HJB_eq`.

## Source correspondence

* `root.tex`, Section 3 (`\label{HJBCarleman.section}`):
  - `\eqref{Carlemanstate.def}`–`\eqref{Q.def}`: `carlemanState`, `carlemanA`, `carlemanB`,
    `carlemanD`, `carlemanB0`, `carlemanQ`, `carleman_ODE_eq`, `hasSum_carlemanQ_quad`, and chain
    rule equivalence `carleman_chain_rule_HJB_eq`.
  - `\eqref{pim.def}`–`\eqref{Pi.def}` and `\eqref{Pic.identity}`: `piCoeff`, `carlemanPi`,
    `hasSum_carlemanPi_mul_eval`.

## Formalization notes

None.
-/

public section

open Filter SequenceSpace Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_04873

section Helpers

theorem summable_norm_taylorCoeff {φ : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {R : ℝ≥0∞} (hp : HasFPowerSeriesOnBall φ p 0 R) {x : ℝ} (hx : ‖x‖ₑ < R) :
    Summable fun k : ℕ ↦ ‖taylorCoeff φ k * x ^ k‖ := by
  have hx_lt : ‖x‖ₑ < p.radius := hx.trans_le hp.r_le
  obtain ⟨r₀, hr₀, hx_lt_r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hx_lt
  have hnorm : Summable fun k : ℕ ↦ ‖p k‖ * (r₀ : ℝ) ^ k :=
    p.summable_norm_mul_pow hx_lt_r
  have hx_le : |x| ≤ r₀ := by
    have h1 : ENNReal.ofReal |x| ≤ ENNReal.ofReal r₀ := by
      simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_coe_nnreal] using hr₀.le
    exact (ENNReal.ofReal_le_ofReal_iff r₀.coe_nonneg).1 h1
  refine hnorm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    taylorCoeff_eq_of_hasFPowerSeriesAt hp.hasFPowerSeriesAt k,
    coeff_norm_eq_formalMultilinearSeries_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx_le k) (norm_nonneg _)

theorem summable_prod_of_summable_norm {a : ℕ × ℕ → ℝ}
    (ha : Summable fun p : ℕ × ℕ ↦ ‖a p‖) :
    ∑' p : ℕ × ℕ, a p = ∑' n : ℕ, ∑ i ∈ Finset.range (n + 1), a (i, n - i) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have he : Summable fun s : Σ n : ℕ, Finset.antidiagonal n ↦ a (e s) :=
    (e.summable_iff).2 ha.of_norm
  rw [← e.tsum_eq, he.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a (i, j)),
    Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.antidiagonal n) (fun x ↦ a x)

theorem summable_tail_of_bound {π : ℕ → ℝ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hbd : ∀ k : ℕ, |π k| ≤ C * ρ ^ (-(k + 1 : ℤ))) {x : ℝ} (hx : |x| < ρ) :
    Summable fun k : ℕ ↦ ‖π k * x ^ (k + 1)‖ := by
  have hratio : |x| / ρ < 1 := (div_lt_one hρ).2 hx
  have hgeom : Summable fun k : ℕ ↦ (|C| * (|x| / ρ)) * (|x| / ρ) ^ k :=
    (summable_geometric_of_lt_one (div_nonneg (abs_nonneg _) hρ.le) hratio).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hpow : ρ ^ (-(k + 1 : ℤ)) = ρ⁻¹ * (ρ⁻¹) ^ k := by
    rw [neg_add, zpow_add₀ hρ.ne', zpow_neg_one, zpow_neg, zpow_natCast, inv_pow, mul_comm]
  have hle : |π k| ≤ |C| * ρ ^ (-(k + 1 : ℤ)) :=
    (hbd k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc |π k| * |x| ^ (k + 1)
      ≤ |C| * ρ ^ (-(k + 1 : ℤ)) * |x| ^ (k + 1) := by gcongr
    _ = (|C| * (|x| / ρ)) * (|x| / ρ) ^ k := by
        rw [hpow, div_pow, inv_pow, pow_succ]; ring

theorem hasFPowerSeriesOnBall_liftedU_of_bound {π : ℕ → ℝ} {ρ C : ℝ}
    (hρ : 0 < ρ) (hbd : ∀ k : ℕ, |π k| ≤ C * ρ ^ (-(k + 1 : ℤ))) :
    HasFPowerSeriesOnBall (fun x ↦ 2 * ∑' k : ℕ, π k * x ^ (k + 1))
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        match n with | 0 => 0 | k + 1 => 2 * π k)
      0 (ENNReal.ofReal ρ) := by
  let c : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => 2 * π k
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hle_rad : ENNReal.ofReal ρ ≤ p.radius := by
    refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r', hlt1, hlt2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hr'_lt : (r' : ℝ) < ρ := by
      have : ENNReal.ofReal r' < ENNReal.ofReal ρ := by
        simpa [ENNReal.ofReal_coe_nnreal] using hlt2
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).1 this
    have hs_sum : Summable fun n : ℕ ↦ ‖p n‖ * (r' : ℝ) ^ n := by
      rw [← summable_nat_add_iff 1]
      have hx_lt_r : |(r' : ℝ)| < ρ := by simpa [NNReal.abs_eq] using hr'_lt
      have hsub := (summable_tail_of_bound hρ hbd hx_lt_r).mul_left 2
      refine hsub.congr fun k ↦ ?_
      simp only [p, FormalMultilinearSeries.ofScalars_norm, c, Real.norm_eq_abs, abs_mul,
        abs_pow, NNReal.abs_eq, Nat.abs_ofNat]
      ring
    exact not_lt_of_ge (p.le_radius_of_summable_norm hs_sum) hlt1
  refine ⟨hle_rad, ENNReal.ofReal_pos.2 hρ, fun {y} hy ↦ ?_⟩
  have hy_abs : |y| < ρ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).1 hy
  have hsum_pi : Summable fun k : ℕ ↦ π k * y ^ (k + 1) :=
    (summable_tail_of_bound hρ hbd hy_abs).of_norm
  rw [zero_add, ← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  change HasSum (fun n ↦ p (n + 1) fun _ ↦ y)
    (2 * ∑' k, π k * y ^ (k + 1) - p 0 fun _ ↦ y)
  have h0 : (p 0 fun _ ↦ y) = 0 := by
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp [c]
  rw [h0, sub_zero]
  have hm : HasSum (fun k ↦ 2 * (π k * y ^ (k + 1))) (2 * ∑' k, π k * y ^ (k + 1)) :=
    hsum_pi.hasSum.mul_left 2
  refine hm.congr_fun fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  dsimp [c]
  ring

end Helpers

section Operators

/-- Carleman state lifting vector `Ψ(x) = [x, x^2, x^3, ...]ᵀ` (0-indexed: `x^(i+1)`). -/
def carlemanState (x : ℝ) (i : ℕ) : ℝ := x ^ (i + 1)

theorem carlemanState_def (x : ℝ) (i : ℕ) : carlemanState x i = x ^ (i + 1) := (rfl)

@[simp]
theorem carlemanState_zero (i : ℕ) : carlemanState 0 i = 0 := by
  simp [carlemanState_def]

/-- Lifted upper-triangular Toeplitz state matrix `A`, with 0-indexed entries
`A i j = f_{j - i + 1}` for `i ≤ j` and `0` otherwise. -/
noncomputable def carlemanA (f : ℝ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then taylorCoeff f (j - i + 1) else 0

theorem carlemanA_def (f : ℝ → ℝ) (i j : ℕ) :
    carlemanA f i j = if i ≤ j then taylorCoeff f (j - i + 1) else 0 := (rfl)

@[simp]
theorem carlemanA_apply_le (f : ℝ → ℝ) {i j : ℕ} (h : i ≤ j) :
    carlemanA f i j = taylorCoeff f (j - i + 1) := by
  simp [carlemanA_def, h]

@[simp]
theorem carlemanA_apply_gt (f : ℝ → ℝ) {i j : ℕ} (h : j < i) :
    carlemanA f i j = 0 := by
  simp [carlemanA_def, h.not_ge]

/-- Lifted upper Hessenberg Toeplitz input matrix `B`, with 0-indexed entries
`B i j = g_{j + 1 - i}` for `i ≤ j + 1` and `0` otherwise. -/
noncomputable def carlemanB (g : ℝ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j + 1 then taylorCoeff g (j + 1 - i) else 0

theorem carlemanB_def (g : ℝ → ℝ) (i j : ℕ) :
    carlemanB g i j = if i ≤ j + 1 then taylorCoeff g (j + 1 - i) else 0 := (rfl)

@[simp]
theorem carlemanB_apply_le (g : ℝ → ℝ) {i j : ℕ} (h : i ≤ j + 1) :
    carlemanB g i j = taylorCoeff g (j + 1 - i) := by
  simp [carlemanB_def, h]

@[simp]
theorem carlemanB_apply_gt (g : ℝ → ℝ) {i j : ℕ} (h : j + 1 < i) :
    carlemanB g i j = 0 := by
  simp [carlemanB_def, h.not_ge]

/-- Diagonal weight matrix `D = diag(1, 2, 3, ...)`. -/
def carlemanD (i j : ℕ) : ℝ := if i = j then (i + 1 : ℝ) else 0

theorem carlemanD_def (i j : ℕ) :
    carlemanD i j = if i = j then (i + 1 : ℝ) else 0 := (rfl)

@[simp]
theorem carlemanD_diag (i : ℕ) : carlemanD i i = (i + 1 : ℝ) := by
  simp [carlemanD_def]

@[simp]
theorem carlemanD_ne {i j : ℕ} (h : i ≠ j) : carlemanD i j = 0 := by
  simp [carlemanD_def, h]

/-- Lifted constant input vector `b₀ = g₀ e₁`. -/
noncomputable def carlemanB0 (g : ℝ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then taylorCoeff g 0 else 0

theorem carlemanB0_def (g : ℝ → ℝ) (i : ℕ) :
    carlemanB0 g i = if i = 0 then taylorCoeff g 0 else 0 := (rfl)

@[simp]
theorem carlemanB0_zero (g : ℝ → ℝ) : carlemanB0 g 0 = taylorCoeff g 0 := by
  simp [carlemanB0_def]

@[simp]
theorem carlemanB0_succ (g : ℝ → ℝ) (k : ℕ) : carlemanB0 g (k + 1) = 0 := by
  simp [carlemanB0_def]

/-- Symmetric tridiagonal cost matrix `Q`, whose anti-diagonal sums recover the coefficients
`q_{k+2}` of `q(x)`. -/
noncomputable def carlemanQ (q : ℝ → ℝ) (i j : ℕ) : ℝ :=
  if i = j then taylorCoeff q (2 * i + 2)
  else if j = i + 1 then taylorCoeff q (2 * i + 3) / 2
  else if i = j + 1 then taylorCoeff q (2 * j + 3) / 2
  else 0

theorem carlemanQ_def (q : ℝ → ℝ) (i j : ℕ) :
    carlemanQ q i j =
      if i = j then taylorCoeff q (2 * i + 2)
      else if j = i + 1 then taylorCoeff q (2 * i + 3) / 2
      else if i = j + 1 then taylorCoeff q (2 * j + 3) / 2
      else 0 := (rfl)

@[simp]
theorem carlemanQ_diag (q : ℝ → ℝ) (i : ℕ) :
    carlemanQ q i i = taylorCoeff q (2 * i + 2) := by
  simp [carlemanQ_def]

@[simp]
theorem carlemanQ_succ_right (q : ℝ → ℝ) (i : ℕ) :
    carlemanQ q i (i + 1) = taylorCoeff q (2 * i + 3) / 2 := by
  simp [carlemanQ_def]

@[simp]
theorem carlemanQ_succ_left (q : ℝ → ℝ) (i : ℕ) :
    carlemanQ q (i + 1) i = taylorCoeff q (2 * i + 3) / 2 := by
  have h2 : i ≠ i + 1 + 1 := by omega
  simp [carlemanQ_def, h2]

theorem carlemanQ_off (q : ℝ → ℝ) {i j : ℕ} (h1 : i ≠ j) (h2 : j ≠ i + 1)
    (h3 : i ≠ j + 1) : carlemanQ q i j = 0 := by
  simp [carlemanQ_def, h1, h2, h3]

theorem carlemanQ_symm (q : ℝ → ℝ) (i j : ℕ) : carlemanQ q j i = carlemanQ q i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · by_cases hj : j = i + 1
    · subst hj; simp
    · rw [carlemanQ_off q hij.ne' (by omega) hj, carlemanQ_off q hij.ne hj (by omega)]
  · rfl
  · by_cases hi : i = j + 1
    · subst hi; simp
    · rw [carlemanQ_off q hij.ne hi (by omega), carlemanQ_off q hij.ne' (by omega) hi]

/-- Anti-diagonal sum `π_{n+2}(P) = ∑_{i=0}^{n} P(i, n - i)`. -/
def piCoeff (P : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), P i (n - i)

theorem piCoeff_def (P : ℕ → ℕ → ℝ) (n : ℕ) :
    piCoeff P n = ∑ i ∈ Finset.range (n + 1), P i (n - i) := (rfl)

theorem piCoeff_transpose (P : ℕ → ℕ → ℝ) (n : ℕ) :
    piCoeff (fun i j ↦ P j i) n = piCoeff P n := by
  rw [piCoeff_def, piCoeff_def]
  refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega)
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 := Finset.mem_range.1 hi₁
    have h2 := Finset.mem_range.1 hi₂
    omega
  · intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    exact ⟨n - j, Finset.mem_range.2 (by omega), by omega⟩
  · intro i hi
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    rw [Nat.sub_sub_self hin]

/-- Every anti-diagonal sum of `carlemanQ q` equals `taylorCoeff q (n + 2)`. -/
theorem piCoeff_carlemanQ (q : ℝ → ℝ) (n : ℕ) :
    piCoeff (carlemanQ q) n = taylorCoeff q (n + 2) := by
  rw [piCoeff_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Finset.sum_eq_single k]
    · rw [show 2 * k - k = k by omega, carlemanQ_diag]
    · intro i hi hne
      have hi_le : i ≤ 2 * k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      rw [carlemanQ_off q (by omega) (by omega) (by omega)]
    · intro hk; exact (hk (Finset.mem_range.2 (by omega))).elim
  · have hk1 : k + 1 ∈ Finset.range (2 * k + 1 + 1) := Finset.mem_range.2 (by omega)
    have hk0 : k ∈ (Finset.range (2 * k + 1 + 1)).erase (k + 1) :=
      Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hk1, ← Finset.add_sum_erase _ _ hk0]
    have hrest : ∑ i ∈ ((Finset.range (2 * k + 1 + 1)).erase (k + 1)).erase k,
        carlemanQ q i (2 * k + 1 - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ k := (Finset.mem_erase.1 hi).1
      have hi2 : i ≠ k + 1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      have hi_le : i ≤ 2 * k + 1 :=
        Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2)
      rw [carlemanQ_off q (by omega) (by omega) (by omega)]
    rw [hrest, add_zero, show 2 * k + 1 - (k + 1) = k by omega,
      show 2 * k + 1 - k = k + 1 by omega, carlemanQ_succ_left, carlemanQ_succ_right,
      show 2 * k + 1 + 2 = 2 * k + 3 by omega]
    ring

/-- Lower-triangular Toeplitz matrix `Π`, delegated canonically to
`SequenceSpace.lowerTriangularToeplitz`. -/
def carlemanPi (π : ℕ → ℝ) : ℕ → ℕ → ℝ := lowerTriangularToeplitz π

theorem carlemanPi_def (π : ℕ → ℝ) : carlemanPi π = lowerTriangularToeplitz π := (rfl)

theorem isLowerTriangularMatrix_carlemanPi (π : ℕ → ℝ) :
    IsLowerTriangularMatrix (carlemanPi π) :=
  isLowerTriangularMatrix_lowerTriangularToeplitz π

theorem matrixTransform_carlemanPi_unitSeq_zero (π : ℕ → ℝ) :
    matrixTransform (carlemanPi π) (unitSeq 0) = π := by
  ext i
  rw [(isLowerTriangularMatrix_carlemanPi π).matrixTransform_apply, Finset.sum_eq_single 0]
  · simp [carlemanPi_def, lowerTriangularToeplitz_apply_le]
  · intro j _ hj0; simp [unitSeq_ne hj0]
  · intro h0; exact (h0 (Finset.mem_range.2 (Nat.succ_pos i))).elim

theorem matrixTransform_carlemanPi_eq_sum_range (π c : ℕ → ℝ) (i : ℕ) :
    matrixTransform (carlemanPi π) c i = ∑ k ∈ Finset.range (i + 1), π k * c (i - k) := by
  rw [(isLowerTriangularMatrix_carlemanPi π).matrixTransform_apply]
  refine Finset.sum_bij (fun j _ ↦ i - j) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := Finset.mem_range.1 hj₁
    have h2 := Finset.mem_range.1 hj₂
    omega
  · intro k hk
    have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    exact ⟨i - k, Finset.mem_range.2 (by omega), by omega⟩
  · intro j hj
    have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    simp [carlemanPi_def, lowerTriangularToeplitz_apply_le _ hji, Nat.sub_sub_self hji]

/-- Sequence `f = [f_1, f_2, ...]` (`carlemanA f 0`). -/
noncomputable def carlemanF (f : ℝ → ℝ) (k : ℕ) : ℝ := taylorCoeff f (k + 1)

theorem carlemanF_def (f : ℝ → ℝ) (k : ℕ) : carlemanF f k = taylorCoeff f (k + 1) := (rfl)

/-- Sequence `g = [g_0, g_1, ...]` (`carlemanB g 1`). -/
noncomputable def carlemanG (g : ℝ → ℝ) (k : ℕ) : ℝ := taylorCoeff g k

theorem carlemanG_def (g : ℝ → ℝ) (k : ℕ) : carlemanG g k = taylorCoeff g k := (rfl)

theorem carlemanA_row_zero (f : ℝ → ℝ) (k : ℕ) : carlemanA f 0 k = carlemanF f k := by
  simp [carlemanF_def]

theorem carlemanB_row_one (g : ℝ → ℝ) (k : ℕ) : carlemanB g 1 k = carlemanG g k := by
  simp [carlemanG_def, show 1 ≤ k + 1 by omega]

/-- Rank-1 matrix `Ā = f e₁ᵀ`. -/
noncomputable def carlemanAbar (f : ℝ → ℝ) (i j : ℕ) : ℝ :=
  if j = 0 then carlemanF f i else 0

theorem carlemanAbar_def (f : ℝ → ℝ) (i j : ℕ) :
    carlemanAbar f i j = if j = 0 then carlemanF f i else 0 := (rfl)

/-- Multiplication-operator identity: `∑_j A_{ij} x^{j+1} = x^i f(x)`, hence
`x⁻¹ f(x) Ψ(x)` when `x ≠ 0`. -/
theorem hasSum_carlemanA_mul_carlemanState {f : ℝ → ℝ} {pf : FormalMultilinearSeries ℝ ℝ ℝ}
    {Rf : ℝ≥0∞} (hf0 : f 0 = 0) (hp : HasFPowerSeriesOnBall f pf 0 Rf)
    {x : ℝ} (hx : ‖x‖ₑ < Rf) (i : ℕ) :
    HasSum (fun j : ℕ ↦ carlemanA f i j * carlemanState x j) (x ^ i * f x) := by
  have hs := hasFPowerSeriesOnBall_hasSum_taylorCoeff hp hx
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, taylorCoeff_zero, hf0, zero_mul, sub_zero]
    at hs
  have hs' := hs.mul_left (x ^ i)
  rw [← hasSum_nat_add_iff' i]
  have hpre : ∑ j ∈ Finset.range i, carlemanA f i j * carlemanState x j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : ¬ i ≤ j := not_le.2 (Finset.mem_range.1 hj)
    simp [carlemanA_def, hij]
  rw [hpre, sub_zero]
  refine hs'.congr_fun fun m ↦ ?_
  have him : i ≤ m + i := Nat.le_add_left i m
  simp only [carlemanA_apply_le _ him, carlemanState_def, Nat.add_sub_cancel]
  rw [show m + i + 1 = i + (m + 1) by omega, pow_add]
  ring

theorem matrixTransform_carlemanA_carlemanState {f : ℝ → ℝ}
    {pf : FormalMultilinearSeries ℝ ℝ ℝ} {Rf : ℝ≥0∞} (hf0 : f 0 = 0)
    (hp : HasFPowerSeriesOnBall f pf 0 Rf) {x : ℝ} (hx : ‖x‖ₑ < Rf) (hx0 : x ≠ 0) (i : ℕ) :
    matrixTransform (carlemanA f) (carlemanState x) i = x⁻¹ * f x * carlemanState x i := by
  have hs := hasSum_carlemanA_mul_carlemanState hf0 hp hx i
  rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hs.summable, hs.tsum_eq,
    carlemanState_def, pow_succ]
  field_simp [hx0]

/-- Multiplication-operator identity: `∑_j B_{ij} x^{j+1} + b₀_i = x^i g(x)`, hence
`x⁻¹ g(x) Ψ(x)` when `x ≠ 0`. -/
theorem hasSum_carlemanB_mul_carlemanState {g : ℝ → ℝ} {pg : FormalMultilinearSeries ℝ ℝ ℝ}
    {Rg : ℝ≥0∞} (hp : HasFPowerSeriesOnBall g pg 0 Rg) {x : ℝ} (hx : ‖x‖ₑ < Rg) (i : ℕ) :
    HasSum (fun j : ℕ ↦ carlemanB g i j * carlemanState x j)
      (x ^ i * g x - carlemanB0 g i) := by
  have hs := hasFPowerSeriesOnBall_hasSum_taylorCoeff hp hx
  rcases i with _ | k
  · rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hs
    have hs' : HasSum (fun j ↦ taylorCoeff g (j + 1) * x ^ (j + 1))
        (x ^ 0 * g x - carlemanB0 g 0) := by
      simpa [carlemanB0_zero] using hs
    refine hs'.congr_fun fun j ↦ ?_
    simp [carlemanB_apply_le, carlemanState_def]
  · have hb0 : carlemanB0 g (k + 1) = 0 := carlemanB0_succ g k
    have hpre : ∑ j ∈ Finset.range k, carlemanB g (k + 1) j * carlemanState x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt : j + 1 < k + 1 := by
        have := Finset.mem_range.1 hj; omega
      simp [carlemanB_apply_gt _ hlt]
    rw [hb0, sub_zero, ← hasSum_nat_add_iff' k, hpre, sub_zero]
    refine (hs.mul_left (x ^ (k + 1))).congr_fun fun m ↦ ?_
    simp only [carlemanB_def, carlemanState_def]
    split_ifs with h
    · rw [mul_comm (x ^ (k + 1)), mul_assoc (taylorCoeff g m), ← pow_add]
      congr 1
      congr 1; omega
    · exfalso; omega

theorem matrixTransform_carlemanB_add_carlemanB0 {g : ℝ → ℝ}
    {pg : FormalMultilinearSeries ℝ ℝ ℝ} {Rg : ℝ≥0∞} (hp : HasFPowerSeriesOnBall g pg 0 Rg)
    {x : ℝ} (hx : ‖x‖ₑ < Rg) (hx0 : x ≠ 0) (i : ℕ) :
    matrixTransform (carlemanB g) (carlemanState x) i + carlemanB0 g i =
      x⁻¹ * g x * carlemanState x i := by
  have hs := hasSum_carlemanB_mul_carlemanState hp hx i
  rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hs.summable, hs.tsum_eq,
    sub_add_cancel, carlemanState_def, pow_succ]
  field_simp [hx0]

/-- Carleman bilinearized ODE: along any differentiable trajectory of
`ẋ = f(x) + g(x) u` within the analyticity discs of `f` and `g`, `Ψ(x(t))` satisfies
`d/dt Ψ(x) = D (A Ψ(x) + (B Ψ(x) + b₀) u)`. -/
theorem carleman_ODE_eq {f g x u : ℝ → ℝ} {pf pg : FormalMultilinearSeries ℝ ℝ ℝ}
    {Rf Rg : ℝ≥0∞} (hf0 : f 0 = 0) (hpf : HasFPowerSeriesOnBall f pf 0 Rf)
    (hpg : HasFPowerSeriesOnBall g pg 0 Rg) {s : Set ℝ} {t : ℝ}
    (hxf : ‖x t‖ₑ < Rf) (hxg : ‖x t‖ₑ < Rg)
    (hx_ode : HasDerivWithinAt x (f (x t) + g (x t) * u t) s t) (i : ℕ) :
    HasDerivWithinAt (fun τ ↦ carlemanState (x τ) i)
      (carlemanD i i * (matrixTransform (carlemanA f) (carlemanState (x t)) i +
        (matrixTransform (carlemanB g) (carlemanState (x t)) i + carlemanB0 g i) * u t))
      s t := by
  have hpow : HasDerivWithinAt (fun τ ↦ x τ ^ (i + 1))
      ((↑(i + 1) : ℝ) * x t ^ (i + 1 - 1) * (f (x t) + g (x t) * u t)) s t :=
    hx_ode.pow (i + 1)
  have hsA := hasSum_carlemanA_mul_carlemanState hf0 hpf hxf i
  have hsB := hasSum_carlemanB_mul_carlemanState hpg hxg i
  have hA : matrixTransform (carlemanA f) (carlemanState (x t)) i = x t ^ i * f (x t) := by
    rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hsA.summable, hsA.tsum_eq]
  have hB : matrixTransform (carlemanB g) (carlemanState (x t)) i + carlemanB0 g i =
      x t ^ i * g (x t) := by
    rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hsB.summable, hsB.tsum_eq,
      sub_add_cancel]
  refine hpow.congr_deriv ?_
  simp only [carlemanD_diag, hA, hB, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- Quadratic cost lifting identity: `∑_{i,j} Q_{ij} x^{i+j+2} = q(x)` within `R_q`. -/
theorem hasSum_carlemanQ_quad {q : ℝ → ℝ} {pq : FormalMultilinearSeries ℝ ℝ ℝ} {Rq : ℝ≥0∞}
    (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hpq : HasFPowerSeriesOnBall q pq 0 Rq)
    {x : ℝ} (hx : ‖x‖ₑ < Rq) :
    Summable (fun p : ℕ × ℕ ↦ ‖carlemanQ q p.1 p.2 * carlemanState x p.1 * carlemanState x p.2‖)
      ∧ ∑' p : ℕ × ℕ, carlemanQ q p.1 p.2 * carlemanState x p.1 * carlemanState x p.2 = q x := by
  have hq_norm : Summable fun k : ℕ ↦ ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ :=
    (summable_nat_add_iff 2).2 (summable_norm_taylorCoeff hpq hx)
  have hQ_anti : ∀ k : ℕ,
      ∑ i ∈ Finset.range (k + 1),
        ‖carlemanQ q i (k - i) * carlemanState x i * carlemanState x (k - i)‖ ≤
      (2 : ℝ) * ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ := by
    intro k
    have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
        ‖carlemanQ q i (k - i) * carlemanState x i * carlemanState x (k - i)‖ ≤
          if i = k / 2 ∨ i = k - k / 2 then ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ else 0 := by
      have hi_le : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      have hexp : x ^ (i + 1) * x ^ (k - i + 1) = x ^ (k + 2) := by
        rw [← pow_add]; congr 1; omega
      have hrew : carlemanQ q i (k - i) * carlemanState x i * carlemanState x (k - i) =
          carlemanQ q i (k - i) * x ^ (k + 2) := by
        rw [mul_assoc, carlemanState_def, carlemanState_def, hexp]
      rw [hrew, Real.norm_eq_abs, abs_mul]
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hhalf : 2 * m / 2 = m := by omega
        by_cases him : i = m
        · rcases him with rfl
          split_ifs with h
          · rw [show 2 * i - i = i by omega, carlemanQ_diag, Real.norm_eq_abs, abs_mul, abs_pow]
          · exfalso; exact h (Or.inl hhalf.symm)
        · rw [carlemanQ_off q (by omega) (by omega) (by omega), abs_zero, zero_mul]
          split_ifs <;> positivity
      · have hhalf1 : (2 * m + 1) / 2 = m := by omega
        have hhalf2 : 2 * m + 1 - (2 * m + 1) / 2 = m + 1 := by omega
        by_cases him : i = m ∨ i = m + 1
        · rcases him with rfl | rfl
          · split_ifs with h
            · rw [show 2 * i + 1 - i = i + 1 by omega, carlemanQ_succ_right,
                show 2 * i + 1 + 2 = 2 * i + 3 by omega, Real.norm_eq_abs, abs_mul, abs_pow,
                abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
              have : 0 ≤ |taylorCoeff q (2 * i + 3)| * |x| ^ (2 * i + 3) := by positivity
              linarith
            · exfalso; exact h (Or.inl hhalf1.symm)
          · split_ifs with h
            · rw [show 2 * m + 1 - (m + 1) = m by omega, carlemanQ_succ_left,
                show 2 * m + 1 + 2 = 2 * m + 3 by omega, Real.norm_eq_abs, abs_mul, abs_pow,
                abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
              have : 0 ≤ |taylorCoeff q (2 * m + 3)| * |x| ^ (2 * m + 3) := by positivity
              linarith
            · exfalso; exact h (Or.inr hhalf2.symm)
        · rw [carlemanQ_off q (by omega) (by omega) (by omega), abs_zero, zero_mul]
          split_ifs <;> positivity
    calc ∑ i ∈ Finset.range (k + 1),
            ‖carlemanQ q i (k - i) * carlemanState x i * carlemanState x (k - i)‖
        ≤ ∑ i ∈ Finset.range (k + 1),
            if i = k / 2 ∨ i = k - k / 2 then ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ else 0 :=
          Finset.sum_le_sum hterm
      _ ≤ (‖taylorCoeff q (k + 2) * x ^ (k + 2)‖) +
            (‖taylorCoeff q (k + 2) * x ^ (k + 2)‖) := by
          have hsub : ∀ i ∈ Finset.range (k + 1),
              (if i = k / 2 ∨ i = k - k / 2 then ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ else 0) ≤
              (if i = k / 2 then ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ else 0) +
              (if i = k - k / 2 then ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ else 0) := by
            intro i _
            have hM : 0 ≤ ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ := norm_nonneg _
            split_ifs <;> first | tauto | linarith
          refine (Finset.sum_le_sum hsub).trans ?_
          rw [Finset.sum_add_distrib]
          have hs1 : ∑ i ∈ Finset.range (k + 1),
              (if i = k / 2 then ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ else 0) ≤
              ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact norm_nonneg _
          have hs2 : ∑ i ∈ Finset.range (k + 1),
              (if i = k - k / 2 then ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ else 0) ≤
              ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact norm_nonneg _
          linarith
      _ = 2 * ‖taylorCoeff q (k + 2) * x ^ (k + 2)‖ := by ring
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hsum_sigma : Summable fun s : Σ n : ℕ, Finset.antidiagonal n ↦
      ‖carlemanQ q (e s).1 (e s).2 * carlemanState x (e s).1 * carlemanState x (e s).2‖ := by
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine (hq_norm.mul_left 2).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    have hsum_eq : ∑ b ∈ (Finset.antidiagonal n).attach,
        ‖carlemanQ q (e ⟨n, b⟩).1 (e ⟨n, b⟩).2 *
          carlemanState x (e ⟨n, b⟩).1 * carlemanState x (e ⟨n, b⟩).2‖ =
        ∑ i ∈ Finset.range (n + 1),
          ‖carlemanQ q i (n - i) * carlemanState x i * carlemanState x (n - i)‖ := by
      change ∑ b ∈ (Finset.antidiagonal n).attach,
          ‖carlemanQ q b.1.1 b.1.2 * carlemanState x b.1.1 * carlemanState x b.1.2‖ = _
      rw [Finset.sum_attach (Finset.antidiagonal n)
          (fun kl ↦ ‖carlemanQ q kl.1 kl.2 * carlemanState x kl.1 * carlemanState x kl.2‖),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ ‖carlemanQ q i j * carlemanState x i * carlemanState x j‖)]
    rw [hsum_eq]
    exact hQ_anti n
  have hsum_prod : Summable fun p : ℕ × ℕ ↦
      ‖carlemanQ q p.1 p.2 * carlemanState x p.1 * carlemanState x p.2‖ :=
    e.summable_iff.1 hsum_sigma
  refine ⟨hsum_prod, ?_⟩
  rw [summable_prod_of_summable_norm hsum_prod]
  have hterm_eq : ∀ n : ℕ,
      (∑ i ∈ Finset.range (n + 1),
          carlemanQ q i (n - i) * carlemanState x i * carlemanState x (n - i)) =
        taylorCoeff q (n + 2) * x ^ (n + 2) := fun n ↦ by
    have hmul : ∀ i ∈ Finset.range (n + 1),
        carlemanQ q i (n - i) * carlemanState x i * carlemanState x (n - i) =
          carlemanQ q i (n - i) * x ^ (n + 2) := fun i hi ↦ by
      have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      rw [mul_assoc, carlemanState_def, carlemanState_def, ← pow_add]
      congr 2; omega
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul, ← piCoeff_def, piCoeff_carlemanQ]
  simp_rw [hterm_eq]
  have hqs := hasFPowerSeriesOnBall_hasSum_taylorCoeff hpq hx
  rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one] at hqs
  simp only [taylorCoeff_zero, hq0, taylorCoeff_one, hq1, zero_mul, add_zero, sub_zero] at hqs
  exact hqs.tsum_eq

/-- Convergent Toeplitz multiplication identity:
`Ψ(x)ᵀ Π c = x * (∑_{k=0}^∞ π_k x^k) * c(x)` whenever `∑ ‖π_k x^k‖` and `∑ ‖c_j x^j‖`
converge. -/
theorem hasSum_carlemanPi_mul_eval (π c : ℕ → ℝ) {x : ℝ}
    (hπ : Summable fun k : ℕ ↦ ‖π k * x ^ k‖) (hc : Summable fun j : ℕ ↦ ‖c j * x ^ j‖) :
    HasSum (fun i : ℕ ↦ matrixTransform (carlemanPi π) c i * x ^ (i + 1))
      (x * (∑' k : ℕ, π k * x ^ k) * (∑' j : ℕ, c j * x ^ j)) := by
  have hconv : HasSum (fun i : ℕ ↦ ∑ k ∈ Finset.range (i + 1),
        (π k * x ^ k) * (c (i - k) * x ^ (i - k)))
      ((∑' k : ℕ, π k * x ^ k) * (∑' j : ℕ, c j * x ^ j)) :=
    hasSum_sum_range_mul_of_summable_norm hπ hc
  have hx : HasSum (fun i : ℕ ↦ x * ∑ k ∈ Finset.range (i + 1),
        (π k * x ^ k) * (c (i - k) * x ^ (i - k)))
      (x * (∑' k : ℕ, π k * x ^ k) * (∑' j : ℕ, c j * x ^ j)) := by
    rw [mul_assoc]
    exact hconv.mul_left x
  refine hx.congr_fun fun i ↦ ?_
  rw [matrixTransform_carlemanPi_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  rw [show x ^ (i + 1) = x * (x ^ k * x ^ (i - k)) by
    rw [← pow_add, ← pow_succ']; congr 1; omega]
  ring

/-- Chain-rule equivalence between the lifted HJB equation and the scalar HJB equation along
`Ψ(x)`: if `V_x(x) = ∑_{i=0}^∞ (i + 1) V_{Ψ, i} x^i` (which equals `x⁻¹ V_Ψᵀ D Ψ(x)` for
`x ≠ 0`), then `V_Ψᵀ D A Ψ - (4r)⁻¹ (V_Ψᵀ D (B Ψ + b₀))^2 + Ψᵀ Q Ψ` equals
`V_x(x) f(x) - (4r)⁻¹ (V_x(x) g(x))^2 + q(x)`, and `-(2r)⁻¹ (B Ψ + b₀)ᵀ D V_Ψ` equals
`-(2r)⁻¹ g(x) V_x(x)`. -/
theorem carleman_chain_rule_HJB_eq {f g q : ℝ → ℝ} {r x : ℝ}
    {pf pg pq : FormalMultilinearSeries ℝ ℝ ℝ} {Rf Rg Rq : ℝ≥0∞}
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hpf : HasFPowerSeriesOnBall f pf 0 Rf) (hpg : HasFPowerSeriesOnBall g pg 0 Rg)
    (hpq : HasFPowerSeriesOnBall q pq 0 Rq)
    (hxf : ‖x‖ₑ < Rf) (hxg : ‖x‖ₑ < Rg) (hxq : ‖x‖ₑ < Rq)
    {vPsi : ℕ → ℝ} (hv : Summable fun i : ℕ ↦ ‖vPsi i * ((i + 1 : ℝ) * x ^ i)‖) :
    let vx := ∑' i : ℕ, vPsi i * ((i + 1 : ℝ) * x ^ i)
    (HasSum (fun i : ℕ ↦ vPsi i * (carlemanD i i *
        matrixTransform (carlemanA f) (carlemanState x) i)) (vx * f x) ∧
      HasSum (fun i : ℕ ↦ vPsi i * (carlemanD i i *
        (matrixTransform (carlemanB g) (carlemanState x) i + carlemanB0 g i))) (vx * g x)) ∧
    (x ≠ 0 → vx = x⁻¹ * ∑' i : ℕ, vPsi i * (carlemanD i i * carlemanState x i)) ∧
    ((∑' i : ℕ, vPsi i * (carlemanD i i * matrixTransform (carlemanA f) (carlemanState x) i)) -
        r⁻¹ / 4 * (∑' i : ℕ, vPsi i * (carlemanD i i *
          (matrixTransform (carlemanB g) (carlemanState x) i + carlemanB0 g i))) ^ 2 +
        ∑' ij : ℕ × ℕ, carlemanQ q ij.1 ij.2 * carlemanState x ij.1 * carlemanState x ij.2 =
      vx * f x - (4 * r)⁻¹ * (vx * g x) ^ 2 + q x) ∧
    (-(2 * r)⁻¹ * ∑' i : ℕ, vPsi i * (carlemanD i i *
        (matrixTransform (carlemanB g) (carlemanState x) i + carlemanB0 g i)) =
      -(2 * r)⁻¹ * g x * vx) := by
  intro vx
  have hA : ∀ i : ℕ, vPsi i * (carlemanD i i *
      matrixTransform (carlemanA f) (carlemanState x) i) =
      f x * (vPsi i * ((i + 1 : ℝ) * x ^ i)) := fun i ↦ by
    have hs := hasSum_carlemanA_mul_carlemanState hf0 hpf hxf i
    rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hs.summable, hs.tsum_eq,
      carlemanD_diag]
    ring
  have hB : ∀ i : ℕ, vPsi i * (carlemanD i i *
      (matrixTransform (carlemanB g) (carlemanState x) i + carlemanB0 g i)) =
      g x * (vPsi i * ((i + 1 : ℝ) * x ^ i)) := fun i ↦ by
    have hs := hasSum_carlemanB_mul_carlemanState hpg hxg i
    rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hs.summable, hs.tsum_eq,
      sub_add_cancel, carlemanD_diag]
    ring
  have hQ := (hasSum_carlemanQ_quad hq0 hq1 hpq hxq).2
  have hHasA : HasSum (fun i : ℕ ↦ vPsi i * (carlemanD i i *
      matrixTransform (carlemanA f) (carlemanState x) i)) (vx * f x) := by
    have h1 := (hv.of_norm.hasSum.mul_left (f x)).congr_fun fun i ↦ hA i
    rwa [mul_comm (f x) vx] at h1
  have hHasB : HasSum (fun i : ℕ ↦ vPsi i * (carlemanD i i *
      (matrixTransform (carlemanB g) (carlemanState x) i + carlemanB0 g i))) (vx * g x) := by
    have h1 := (hv.of_norm.hasSum.mul_left (g x)).congr_fun fun i ↦ hB i
    rwa [mul_comm (g x) vx] at h1
  refine ⟨⟨hHasA, hHasB⟩, fun hx0 ↦ ?_, ?_, ?_⟩
  · have hD : ∀ i : ℕ, vPsi i * (carlemanD i i * carlemanState x i) =
        x * (vPsi i * ((i + 1 : ℝ) * x ^ i)) := fun i ↦ by
      rw [carlemanD_diag, carlemanState_def, pow_succ]
      ring
    simp_rw [hD, tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
    simp_rw [mul_assoc]
    rfl
  · rw [hHasA.tsum_eq, hHasB.tsum_eq, hQ]
    ring
  · rw [hHasB.tsum_eq]
    ring

end Operators

end Papers.arxiv_2610_04873
