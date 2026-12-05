module

public import Papers.arxiv_2610_15610.Defs

import PaperLib.Analysis.SpecialFunctions.HermiteAsymptotics.UniformEdgeBulk
import Mathlib.Analysis.Real.Pi.Bounds

import all PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit

/-!
# Block Lower Bounds for Fourier--Hermite Sums

This module establishes the block lower bounds for sums of Hermite functions on dyadic blocks
`[N, 3N]` in `L^\infty(ℝ)` and the weighted Wiener unit balls `W_s^\mu`:

1. **Small-scale bulk lower bound**: at `x_0 = (19 / 50) N^{-1/2}`, every mode `k ∈ [N, 3N]`
   satisfies `|h_k(x_0)| ≥ (4 √π)^{-1} k^{-1/4}` for all sufficiently large `N`, yielding an
   `L^\infty` lower bound of order `N^{3/4}` for the signed sum over any `N`-element subset
   `Ω ⊆ [N, 3N]`.
2. **Turning-point edge pigeonhole lower bound**: partitioning `[N, 3N]` into blocks of length
   `⌊τ N^{1/3}⌋` produces a subblock `W ⊆ Ω` of cardinality `≥ κ N^{1/3}` and a common edge
   point `x_W` where `|h_k(x_W)| ≥ c₁ N^{-1/12}` for all `k ∈ W`.
3. **Weighted Wiener test function**: constructing `blockTestFn s μ N Ω ∈ weightedWienerBall s μ`
   supported on `Ω` with `L^\infty` norm at least `(1 / 10) 3^{-μ} N^{-μ + 3/4 - 1/s}`.

## Main declarations

* `Papers.arxiv_2610_15610.nonZeroSign`, `Papers.arxiv_2610_15610.nonZeroSign_def`,
  `Papers.arxiv_2610_15610.abs_nonZeroSign`, `Papers.arxiv_2610_15610.nonZeroSign_sq`,
  `Papers.arxiv_2610_15610.nonZeroSign_mul_self`: `±1` sign choice function.
* `Papers.arxiv_2610_15610.bulkPoint`, `Papers.arxiv_2610_15610.bulkPoint_def`:
  bulk evaluation point `(19 / 50) N^{-1/2}`.
* `Papers.arxiv_2610_15610.exists_bulk_lower_bound`,
  `Papers.arxiv_2610_15610.bulk_signed_sum_lower`:
  pointwise and signed-sum bulk lower bounds.
* `Papers.arxiv_2610_15610.exists_edge_pigeonhole_lower_bound`:
  turning-point pigeonhole lower bound.
* `Papers.arxiv_2610_15610.three_neg_quarter_div_four_sqrt_pi_gt_one_tenth`:
  explicit constant comparison `3^{-1/4} / (4 √π) > 1 / 10`.
* `Papers.arxiv_2610_15610.blockTestCoeff`, `Papers.arxiv_2610_15610.blockTestCoeff_def`,
  `Papers.arxiv_2610_15610.blockTestFn`, `Papers.arxiv_2610_15610.blockTestFn_def`,
  `Papers.arxiv_2610_15610.hermiteCoeff_blockTestFn`,
  `Papers.arxiv_2610_15610.hermiteCoeff_blockTestFn_eq_zero_of_not_mem`,
  `Papers.arxiv_2610_15610.blockTestFn_mem_weightedWienerBall`,
  `Papers.arxiv_2610_15610.blockTestFn_eLpNorm_lower`: block test function in `W_s^\mu`.
* `Papers.arxiv_2610_15610.exists_block_hermite_lower_bounds`:
  bundled block lower-bound lemma.

## Source correspondence

* `HerMin_20261011_en.tex` (`arXiv:2610.15610v1`):
  - Section 5, Lemma 5.1:
    - Eq. (5.1): `Papers.arxiv_2610_15610.exists_bulk_lower_bound`.
    - Eq. (5.2): `Papers.arxiv_2610_15610.bulk_signed_sum_lower`.
    - Item (ii): `Papers.arxiv_2610_15610.exists_edge_pigeonhole_lower_bound`.
    - Item (iii) and Eq. (5.3): `Papers.arxiv_2610_15610.blockTestFn`,
      `Papers.arxiv_2610_15610.blockTestFn_mem_weightedWienerBall`,
      `Papers.arxiv_2610_15610.hermiteCoeff_blockTestFn_eq_zero_of_not_mem`,
      `Papers.arxiv_2610_15610.blockTestFn_eLpNorm_lower`.
    - Full bundled Lemma 5.1: `Papers.arxiv_2610_15610.exists_block_hermite_lower_bounds`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2610_15610

/-! ### 1. Non-zero signs and bulk point -/

/-- Non-zero `±1` sign function (`1` when `0 ≤ r`, `-1` when `r < 0`). -/
def nonZeroSign (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

/-- Definitional formula for `nonZeroSign`. -/
theorem nonZeroSign_def (r : ℝ) : nonZeroSign r = if 0 ≤ r then 1 else -1 := rfl

@[simp]
theorem abs_nonZeroSign (r : ℝ) : |nonZeroSign r| = 1 := by
  rw [nonZeroSign_def]
  split_ifs <;> norm_num

@[simp]
theorem nonZeroSign_sq (r : ℝ) : nonZeroSign r ^ 2 = 1 := by
  rw [nonZeroSign_def]
  split_ifs <;> norm_num

/-- Multiplying `nonZeroSign r` by `r` recovers `|r|`. -/
theorem nonZeroSign_mul_self (r : ℝ) : nonZeroSign r * r = |r| := by
  rw [nonZeroSign_def]
  split_ifs with hr
  · rw [one_mul, abs_of_nonneg hr]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hr)]

/-- Bulk evaluation point `x_0 = (19 / 50) N^{-1/2}`. -/
def bulkPoint (N : ℕ) : ℝ := (19 / 50 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))

/-- Definitional formula for `bulkPoint`. -/
theorem bulkPoint_def (N : ℕ) :
    bulkPoint N = (19 / 50 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := rfl

/-! ### 2. Bulk lower bound -/

private lemma bulkPoint_eq_div_sqrt (N : ℕ) :
    bulkPoint N = (19 / 50 : ℝ) / Real.sqrt N := by
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [bulkPoint_def, Real.rpow_neg hN_nn, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]

private lemma abs_cos_sub_nat_mul_pi (x : ℝ) (m : ℕ) :
    |Real.cos (x - (m : ℝ) * Real.pi)| = |Real.cos x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sub_add_eq_sub_sub,
      Real.cos_sub_pi, abs_neg, ih]

private lemma abs_cos_sub_nat_mul_pi_div_two_ge_half {φ : ℝ} (hlo : Real.pi / 6 ≤ φ)
    (hhi : φ ≤ Real.pi / 3) (k : ℕ) :
    (1 / 2 : ℝ) ≤ |Real.cos (φ - (k : ℝ) * Real.pi / 2)| := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have heq : φ - ((m + m : ℕ) : ℝ) * Real.pi / 2 = φ - (m : ℝ) * Real.pi := by
      push_cast; ring
    rw [heq, abs_cos_sub_nat_mul_pi]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos φ := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hhi
    exact hcos.trans (le_abs_self _)
  · have heq : φ - ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2 =
        (φ - Real.pi / 2) - (m : ℝ) * Real.pi := by
      push_cast; ring
    rw [heq, abs_cos_sub_nat_mul_pi]
    have hcos_sin : |Real.cos (φ - Real.pi / 2)| = |Real.sin φ| := by
      rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
    rw [hcos_sin, ← Real.cos_pi_div_two_sub]
    have hsin : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 2 - φ) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    exact hsin.trans (le_abs_self _)

private lemma bulkPoint_abs_le_inv_sqrt {N k : ℕ} (hN : 1 ≤ N) (hkN : N ≤ k) (hk3 : k ≤ 3 * N) :
    |bulkPoint N| ≤ 1 / Real.sqrt k := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hk_pos : (0 : ℝ) < k := by
    have : 1 ≤ k := hN.trans hkN
    positivity
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  rw [bulkPoint_eq_div_sqrt N, abs_of_nonneg (by positivity), div_le_div_iff₀ hsN hsk, one_mul]
  have hsq : ((19 / 50 : ℝ) * Real.sqrt k) ^ 2 ≤ (Real.sqrt N) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hN_pos.le]
    have hk_le : (k : ℝ) ≤ 3 * N := by exact_mod_cast hk3
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq hsN.le).2

private lemma phase_bulkPoint_mem_Icc {N k : ℕ} (hN : 1 ≤ N) (hkN : N ≤ k) (hk3 : k ≤ 3 * N) :
    Real.pi / 6 ≤ Real.sqrt (2 * (k : ℝ)) * bulkPoint N ∧
      Real.sqrt (2 * (k : ℝ)) * bulkPoint N ≤ Real.pi / 3 := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hk_pos : (0 : ℝ) < k := by
    have : 1 ≤ k := hN.trans hkN
    positivity
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hkN
  have hk_le : (k : ℝ) ≤ 3 * N := by exact_mod_cast hk3
  set φ : ℝ := Real.sqrt (2 * (k : ℝ)) * bulkPoint N
  have hφ_nn : 0 ≤ φ := by
    dsimp [φ]
    rw [bulkPoint_eq_div_sqrt N]
    positivity
  have hφ_sq : φ ^ 2 = 2 * (k : ℝ) * (19 / 50 : ℝ) ^ 2 / N := by
    dsimp [φ]
    rw [bulkPoint_eq_div_sqrt N, mul_pow, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hN_pos.le]
    ring
  constructor
  · have hpi_sq : (Real.pi / 6) ^ 2 ≤ φ ^ 2 := by
      have h1 : (Real.pi / 6) ^ 2 ≤ (3.15 / 6 : ℝ) ^ 2 := by
        have hlt := Real.pi_lt_d2
        have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
        nlinarith
      have h2 : 2 * (19 / 50 : ℝ) ^ 2 ≤ φ ^ 2 := by
        rw [hφ_sq, le_div_iff₀ hN_pos]
        nlinarith
      linarith
    exact (abs_le_of_sq_le_sq' hpi_sq hφ_nn).2
  · have hpi_sq : φ ^ 2 ≤ (Real.pi / 3) ^ 2 := by
      have h1 : φ ^ 2 ≤ 6 * (19 / 50 : ℝ) ^ 2 := by
        rw [hφ_sq, div_le_iff₀ hN_pos]
        nlinarith
      have h2 : 1 ≤ (Real.pi / 3) ^ 2 := by
        have hgt := Real.pi_gt_three
        nlinarith
      linarith
    exact (abs_le_of_sq_le_sq' hpi_sq (by positivity)).2

/-- **Pointwise bulk lower bound**: there exists `N₀ ≥ 1` such that for every `N ≥ N₀` and
every `k ∈ [N, 3N]`, `|h_k(bulkPoint N)| ≥ (4 √π)^{-1} k^{-1/4}`. -/
theorem exists_bulk_lower_bound :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ k ∈ Finset.Icc N (3 * N),
        1 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          |TauCeti.hermiteFunction k (bulkPoint N)| := by
  obtain ⟨C, hC_pos, Nb, hbulk⟩ :=
    Real.exists_abs_hermiteFunction_smallScale_bulk (B := 1) zero_lt_one
  refine ⟨max Nb (max 1 (Nat.ceil (4 * Real.sqrt Real.pi * C) + 1)),
    le_trans (le_max_left _ _) (le_max_right _ _), fun {N} hN k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  obtain ⟨hkN, hk3⟩ := hk
  have hNb : Nb ≤ k := ((le_max_left _ _).trans hN).trans hkN
  have hN1 : 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hk_ceil : Nat.ceil (4 * Real.sqrt Real.pi * C) + 1 ≤ k :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN |>.trans hkN
  have hk_pos : (0 : ℝ) < k := by
    have : 1 ≤ k := hN1.trans hkN
    positivity
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hCk : C * (k : ℝ)⁻¹ ≤ 1 / (4 * Real.sqrt Real.pi) := by
    have hk_ge : 4 * Real.sqrt Real.pi * C ≤ (k : ℝ) := by
      have h1 : 4 * Real.sqrt Real.pi * C ≤ (Nat.ceil (4 * Real.sqrt Real.pi * C) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (4 * Real.sqrt Real.pi * C) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.le_of_succ_le hk_ceil
      linarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ hk_pos (by positivity), one_mul]
    linarith
  have hrem := hbulk k hNb (bulkPoint N) (bulkPoint_abs_le_inv_sqrt hN1 hkN hk3)
  have hphi := phase_bulkPoint_mem_Icc hN1 hkN hk3
  have hcos := abs_cos_sub_nat_mul_pi_div_two_ge_half hphi.1 hphi.2 k
  set A : ℝ := Real.sqrt (2 / Real.pi) * (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ))
  set c : ℝ := Real.cos (Real.sqrt (2 * (k : ℝ)) * bulkPoint N - (k : ℝ) * Real.pi / 2)
  have hA_nn : 0 ≤ A := by positivity
  have hA_eq : A = (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt Real.pi * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp [A]
    rw [Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow 2,
      Real.mul_rpow zero_le_two hk_pos.le]
    have h2pow : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add zero_lt_two]
      norm_num
    calc
      (2 : ℝ) ^ (1 / 2 : ℝ) / Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (-(1 / 4 : ℝ)))
        = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ))) / Real.sqrt Real.pi *
            (k : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt Real.pi * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [h2pow]
  have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow one_le_two (by norm_num)
  have hmain_lo : 1 / (2 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ |A * c| := by
    rw [abs_mul, abs_of_nonneg hA_nn]
    calc
      1 / (2 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ))
        = (1 / Real.sqrt Real.pi * (k : ℝ) ^ (-(1 / 4 : ℝ))) * (1 / 2 : ℝ) := by ring
      _ ≤ ((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt Real.pi * (k : ℝ) ^ (-(1 / 4 : ℝ))) *
            |c| := by
          refine mul_le_mul ?_ hcos (by norm_num) (by positivity)
          gcongr
      _ = A * |c| := by rw [← hA_eq]
  have hrem_hi : C * (k : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      1 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hk54 : (k : ℝ) ^ (-(5 / 4 : ℝ)) = (k : ℝ)⁻¹ * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos]
      congr 1
      norm_num
    rw [hk54, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCk (Real.rpow_nonneg hk_pos.le _)
  have htri : |A * c| - |TauCeti.hermiteFunction k (bulkPoint N) - A * c| ≤
      |TauCeti.hermiteFunction k (bulkPoint N)| := by
    linarith [abs_sub_abs_le_abs_sub (A * c) (TauCeti.hermiteFunction k (bulkPoint N)),
      abs_sub_comm (A * c) (TauCeti.hermiteFunction k (bulkPoint N))]
  have hhalf : 1 / (2 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) =
      2 * (1 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
  linarith

/-- **Signed-sum bulk lower bound**: for any `N ≥ 1` and `Ω ⊆ [N, 3N]` of size `N` satisfying the
pointwise bulk lower bound at `bulkPoint N`, both the finite sum of moduli and the `L^\infty` norm
of the signed sum over `Ω` are bounded below by `3^{-1/4} / (4 √π) * N^{3/4}`. -/
theorem bulk_signed_sum_lower {N : ℕ} (hN : 1 ≤ N) {Ω : Finset ℕ}
    (hΩ_sub : Ω ⊆ Finset.Icc N (3 * N)) (hΩ_card : Ω.card = N)
    (hpt : ∀ k ∈ Ω, 1 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      |TauCeti.hermiteFunction k (bulkPoint N)|) :
    (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
        ∑ k ∈ Ω, |TauCeti.hermiteFunction k (bulkPoint N)| ∧
      ENNReal.ofReal
          ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (3 / 4 : ℝ)) ≤
        eLpNorm (fun x : ℝ ↦
          ∑ k ∈ Ω, nonZeroSign (TauCeti.hermiteFunction k (bulkPoint N)) *
            TauCeti.hermiteFunction k x) ⊤ volume := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hsum : (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
      ∑ k ∈ Ω, |TauCeti.hermiteFunction k (bulkPoint N)| := by
    have hterm : ∀ k ∈ Ω,
        (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          |TauCeti.hermiteFunction k (bulkPoint N)| := fun k hk ↦ by
      have hk_Icc := Finset.mem_Icc.mp (hΩ_sub hk)
      have hk_pos : (0 : ℝ) < k := by
        have : 1 ≤ k := hN.trans hk_Icc.1
        positivity
      have hk_le : (k : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hk_Icc.2
      have hrpow : (3 : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.mul_rpow zero_le_three hN_pos.le]
        exact Real.rpow_le_rpow_of_nonpos hk_pos hk_le (by norm_num)
      calc
        (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ))
          = 1 / (4 * Real.sqrt Real.pi) *
              ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
        _ ≤ 1 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ |TauCeti.hermiteFunction k (bulkPoint N)| := hpt k hk
    calc
      (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (3 / 4 : ℝ)
        = (N : ℝ) * ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) *
            (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
          have hN34 : (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) = (N : ℝ) ^ (3 / 4 : ℝ) := by
            nth_rw 1 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]
            congr 1
            norm_num
          calc
            (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (3 / 4 : ℝ)
              = (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) *
                  ((N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [hN34]
            _ = _ := by ring
      _ = ∑ _k ∈ Ω,
            (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hΩ_card]
      _ ≤ ∑ k ∈ Ω, |TauCeti.hermiteFunction k (bulkPoint N)| := Finset.sum_le_sum hterm
  refine ⟨hsum, ?_⟩
  let g : ℝ → ℝ := fun x ↦
    ∑ k ∈ Ω, nonZeroSign (TauCeti.hermiteFunction k (bulkPoint N)) * TauCeti.hermiteFunction k x
  have hg_cont : Continuous g :=
    continuous_finsetSum Ω fun k _ ↦ continuous_const.mul (TauCeti.continuous_hermiteFunction k)
  have hg_at : g (bulkPoint N) = ∑ k ∈ Ω, |TauCeti.hermiteFunction k (bulkPoint N)| :=
    Finset.sum_congr rfl fun k _ ↦ nonZeroSign_mul_self _
  have hsum_nn : 0 ≤ ∑ k ∈ Ω, |TauCeti.hermiteFunction k (bulkPoint N)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnorm_ge : (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
      |g (bulkPoint N)| := by
    rw [hg_at, abs_of_nonneg hsum_nn]
    exact hsum
  exact (ENNReal.ofReal_le_ofReal hnorm_ge).trans
    (ofReal_abs_le_eLpNorm_of_continuous hg_cont (bulkPoint N))

/-! ### 3. Edge pigeonhole lower bound -/

private lemma gueEdgeScale_eq (N : ℕ) (u : ℝ) :
    ProbabilityTheory.gueEdgeScale N u =
      Real.sqrt (2 * (N : ℝ)) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) :=
  rfl

private lemma exists_pigeonhole_block {N J : ℕ} (hJ1 : 1 ≤ J) (hJN : J ≤ N)
    {Ω : Finset ℕ} (hΩ_sub : Ω ⊆ Finset.Icc N (3 * N)) (hΩ_card : Ω.card = N) :
    ∃ W ⊆ Ω, W.Nonempty ∧ (J : ℝ) / 3 ≤ (W.card : ℝ) ∧ ∀ k ∈ W, ∀ m ∈ W, k - m < J := by
  classical
  let M : ℕ := (2 * N) / J + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let B : ℕ → Finset ℕ := fun i ↦ Ω ∩ Finset.Ico (N + i * J) (N + (i + 1) * J)
  have hcover : Ω ⊆ (Finset.range M).biUnion B := by
    intro k hk
    have hk_Icc := Finset.mem_Icc.mp (hΩ_sub hk)
    let i : ℕ := (k - N) / J
    have hi_lt : i < M := by
      dsimp [i, M]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_inter.mpr ⟨hk, ?_⟩⟩
    rw [Finset.mem_Ico]
    have hdiv_le : i * J ≤ k - N := Nat.div_mul_le_self (k - N) J
    have hlt_add : k - N < i * J + J := by
      have hrem : k - N = i * J + (k - N) % J := by
        dsimp [i]
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hmod : (k - N) % J < J := Nat.mod_lt (k - N) hJ1
      omega
    have hadd : (i + 1) * J = i * J + J := by ring
    exact ⟨by omega, by omega⟩
  have hcard_sum : N ≤ ∑ i ∈ Finset.range M, (B i).card := by
    calc
      N = Ω.card := hΩ_card.symm
      _ ≤ ((Finset.range M).biUnion B).card := Finset.card_le_card hcover
      _ ≤ ∑ i ∈ Finset.range M, (B i).card := Finset.card_biUnion_le
  have hMJ : (M : ℝ) * ((J : ℝ) / 3) ≤ (N : ℝ) := by
    have hnat : M * J ≤ 3 * N := by
      dsimp [M]
      rw [add_mul, one_mul]
      have hdiv := Nat.div_mul_le_self (2 * N) J
      omega
    have hreal : (M : ℝ) * (J : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hex : ∃ i ∈ Finset.range M, (J : ℝ) / 3 ≤ ((B i).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hsum_lt : (∑ i ∈ Finset.range M, ((B i).card : ℝ)) <
        ∑ _i ∈ Finset.range M, ((J : ℝ) / 3) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hM_pos⟩ hnot
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hcard_real : (N : ℝ) ≤ ∑ i ∈ Finset.range M, ((B i).card : ℝ) := by
      exact_mod_cast hcard_sum
    linarith
  obtain ⟨i, _, hi⟩ := hex
  have hW_pos : 0 < (B i).card := by
    have hJ_pos : (0 : ℝ) < (J : ℝ) / 3 := by
      have : (0 : ℝ) < J := by exact_mod_cast hJ1
      positivity
    have : (0 : ℝ) < ((B i).card : ℝ) := hJ_pos.trans_le hi
    exact_mod_cast this
  refine ⟨B i, Finset.inter_subset_left, Finset.card_pos.mp hW_pos, hi, fun k hk m hm ↦ ?_⟩
  have hk_Ico := Finset.mem_Ico.mp (Finset.mem_inter.mp hk).2
  have hm_Ico := Finset.mem_Ico.mp (Finset.mem_inter.mp hm).2
  have hadd : (i + 1) * J = i * J + J := by ring
  omega

private lemma edge_parameter_mem_Icc {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) {N k k₀ : ℕ}
    (hN : 1 ≤ N) (hkN : N ≤ k) (hk3 : k ≤ 3 * N) (hk₀N : N ≤ k₀) (hk₀_le : k₀ ≤ k)
    (hdiff : (k : ℝ) - (k₀ : ℝ) ≤ (u₀ / 2) * (N : ℝ) ^ (1 / 3 : ℝ)) :
    Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
        (Real.sqrt (2 * (k₀ : ℝ)) - Real.sqrt (2 * (k : ℝ))) ∈ Set.Icc (-u₀) u₀ := by
  have hu₀_pos : 0 < u₀ := hu₀.1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hk_pos : (0 : ℝ) < k := by
    have : 1 ≤ k := hN.trans hkN
    positivity
  have hk₀_pos : (0 : ℝ) < k₀ := by
    have : 1 ≤ k₀ := hN.trans hk₀N
    positivity
  have h2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h2k_pos : 0 < Real.sqrt (2 * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h2k₀_pos : 0 < Real.sqrt (2 * (k₀ : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hk₀k : Real.sqrt (2 * (k₀ : ℝ)) ≤ Real.sqrt (2 * (k : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have : (k₀ : ℝ) ≤ k := by exact_mod_cast hk₀_le
    linarith
  have hupper : Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
      (Real.sqrt (2 * (k₀ : ℝ)) - Real.sqrt (2 * (k : ℝ))) ≤ u₀ := by
    have hnonpos : Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
        (Real.sqrt (2 * (k₀ : ℝ)) - Real.sqrt (2 * (k : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hk₀k)
    exact hnonpos.trans hu₀_pos.le
  have hlower_abs : Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
      (Real.sqrt (2 * (k : ℝ)) - Real.sqrt (2 * (k₀ : ℝ))) ≤ u₀ := by
    have hsum_ge : 2 * Real.sqrt (2 * (N : ℝ)) ≤
        Real.sqrt (2 * (k : ℝ)) + Real.sqrt (2 * (k₀ : ℝ)) := by
      have h1 : Real.sqrt (2 * (N : ℝ)) ≤ Real.sqrt (2 * (k : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have : (N : ℝ) ≤ k := by exact_mod_cast hkN
        linarith
      have h2 : Real.sqrt (2 * (N : ℝ)) ≤ Real.sqrt (2 * (k₀ : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have : (N : ℝ) ≤ k₀ := by exact_mod_cast hk₀N
        linarith
      linarith
    have hsum_pos : 0 < Real.sqrt (2 * (k : ℝ)) + Real.sqrt (2 * (k₀ : ℝ)) := by positivity
    have hsq_diff : (Real.sqrt (2 * (k : ℝ)) - Real.sqrt (2 * (k₀ : ℝ))) *
        (Real.sqrt (2 * (k : ℝ)) + Real.sqrt (2 * (k₀ : ℝ))) = 2 * ((k : ℝ) - k₀) := by
      nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)),
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * (k₀ : ℝ))]
    have hsqrt_diff_le : Real.sqrt (2 * (k : ℝ)) - Real.sqrt (2 * (k₀ : ℝ)) ≤
        ((u₀ / 2) * (N : ℝ) ^ (1 / 3 : ℝ)) / Real.sqrt (2 * (N : ℝ)) := by
      have h1 : Real.sqrt (2 * (k : ℝ)) - Real.sqrt (2 * (k₀ : ℝ)) =
          2 * ((k : ℝ) - k₀) / (Real.sqrt (2 * (k : ℝ)) + Real.sqrt (2 * (k₀ : ℝ))) :=
        (eq_div_iff hsum_pos.ne').mpr hsq_diff
      have h2 : 2 * ((k : ℝ) - k₀) ≤ 2 * ((u₀ / 2) * (N : ℝ) ^ (1 / 3 : ℝ)) := by linarith
      rw [h1]
      calc
        2 * ((k : ℝ) - k₀) / (Real.sqrt (2 * (k : ℝ)) + Real.sqrt (2 * (k₀ : ℝ)))
          ≤ 2 * ((u₀ / 2) * (N : ℝ) ^ (1 / 3 : ℝ)) / (2 * Real.sqrt (2 * (N : ℝ))) :=
            div_le_div₀ (by positivity) h2 (by positivity) hsum_ge
        _ = ((u₀ / 2) * (N : ℝ) ^ (1 / 3 : ℝ)) / Real.sqrt (2 * (N : ℝ)) := by ring
    have hk16_le : (k : ℝ) ^ (1 / 6 : ℝ) ≤ (3 : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.mul_rpow zero_le_three hN_pos.le]
      exact Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hk3) (by norm_num)
    have hpow_N : (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt (N : ℝ) = 1 := by
      rw [← Real.rpow_add hN_pos, Real.sqrt_eq_rpow]
      norm_num [div_self (Real.rpow_pos_of_pos hN_pos (1 / 2 : ℝ)).ne']
    have h3_le : (3 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      have h64 : (3 : ℝ) ^ (1 / 6 : ℝ) ≤ ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      rwa [← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul zero_le_two,
        show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h64
    calc
      Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) * (Real.sqrt (2 * (k : ℝ)) - Real.sqrt (2 * (k₀ : ℝ)))
        ≤ Real.sqrt 2 * ((3 : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)) *
            (((u₀ / 2) * (N : ℝ) ^ (1 / 3 : ℝ)) / Real.sqrt (2 * (N : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hk16_le (Real.sqrt_nonneg 2))
            hsqrt_diff_le (sub_nonneg.mpr hk₀k) (by positivity)
      _ = (3 : ℝ) ^ (1 / 6 : ℝ) * (u₀ / 2) *
            ((Real.sqrt 2 / Real.sqrt 2) *
              ((N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt (N : ℝ))) := by
          rw [Real.sqrt_mul zero_le_two]
          ring
      _ = (3 : ℝ) ^ (1 / 6 : ℝ) * (u₀ / 2) := by
          rw [div_self (Real.sqrt_ne_zero'.mpr zero_lt_two), hpow_N, mul_one, mul_one]
      _ ≤ 2 * (u₀ / 2) := mul_le_mul_of_nonneg_right h3_le (by linarith [hu₀.1])
      _ = u₀ := by ring
  exact ⟨by linarith, hupper⟩

/-- **Turning-point pigeonhole lower bound**: there exist absolute constants `κ ∈ (0, 1)`, `c₁ > 0`,
and `N₁ ≥ 1` such that for every `N ≥ N₁` and every `N`-element subset `Ω ⊆ [N, 3N]`, there exist
`W ⊆ Ω` with `|W| ≥ κ N^{1/3}` and a point `x_W` satisfying `|h_k(x_W)| ≥ c₁ N^{-1/12}` for all
`k ∈ W`. -/
theorem exists_edge_pigeonhole_lower_bound :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₁ > 0, ∃ N₁ : ℕ, 1 ≤ N₁ ∧
      ∀ {N : ℕ}, N₁ ≤ N → ∀ Ω ⊆ Finset.Icc N (3 * N), Ω.card = N →
        ∃ W ⊆ Ω, ∃ xW : ℝ,
          κ * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (W.card : ℝ) ∧
            ∀ k ∈ W, c₁ * (N : ℝ) ^ (-(1 / 12 : ℝ)) ≤ |TauCeti.hermiteFunction k xW| := by
  obtain ⟨u₀, hu₀, ce, hce_pos, Ne, hedge⟩ := Real.exists_abs_hermiteFunction_edge_lower
  set τ : ℝ := u₀ / 2
  have hτ_pos : 0 < τ := half_pos hu₀.1
  have hτ_lt1 : τ < 1 := by dsimp [τ]; linarith [hu₀.2]
  set κ : ℝ := τ / 6
  have hκ_mem : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by dsimp [κ]; linarith⟩
  set c₁ : ℝ := (3 : ℝ) ^ (-(1 / 12 : ℝ)) * ce
  have hc₁_pos : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hce_pos
  set N₁ : ℕ := max Ne (max 1 (Nat.ceil ((1 / τ) ^ 3) + 1))
  refine ⟨κ, hκ_mem, c₁, hc₁_pos, N₁, le_trans (le_max_left _ _) (le_max_right _ _),
    fun {N} hN Ω hΩ_sub hΩ_card ↦ ?_⟩
  have hN_Ne : Ne ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_ceil : Nat.ceil ((1 / τ) ^ 3) + 1 ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN_pos : (0 : ℝ) < N := by positivity
  set u : ℝ := τ * (N : ℝ) ^ (1 / 3 : ℝ)
  have hu_ge1 : 1 ≤ u := by
    have h1 : (1 / τ) ^ 3 ≤ (N : ℝ) := by
      have hceil : (1 / τ) ^ 3 ≤ (Nat.ceil ((1 / τ) ^ 3) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil ((1 / τ) ^ 3) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_of_succ_le hN_ceil
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (1 / τ) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    calc
      (1 : ℝ) = τ * (1 / τ) := by field_simp [hτ_pos.ne']
      _ ≤ τ * (N : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hpow hτ_pos.le
  let J : ℕ := Nat.floor u
  have hJ1 : 1 ≤ J := Nat.le_floor (by exact_mod_cast hu_ge1)
  have hu_half_le_J : u / 2 ≤ (J : ℝ) := by
    rcases lt_or_ge u 2 with hu2 | hu2
    · have h1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      linarith
    · have hlt : u < (J : ℝ) + 1 := Nat.lt_floor_add_one u
      linarith
  have hJ_le_u : (J : ℝ) ≤ u := Nat.floor_le (by positivity)
  have hJN : J ≤ N := by
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hN13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hu_le_N : u ≤ (N : ℝ) := by
      calc
        u = τ * (N : ℝ) ^ (1 / 3 : ℝ) := rfl
        _ ≤ 1 * (N : ℝ) := mul_le_mul hτ_lt1.le hN13 (by positivity) zero_le_one
        _ = (N : ℝ) := one_mul _
    exact_mod_cast hJ_le_u.trans hu_le_N
  obtain ⟨W, hW_sub, hW_ne, hW_card, hW_diam⟩ :=
    exists_pigeonhole_block hJ1 hJN hΩ_sub hΩ_card
  set k₀ : ℕ := W.min' hW_ne
  have hk₀_W : k₀ ∈ W := Finset.min'_mem W hW_ne
  have hk₀_Icc := Finset.mem_Icc.mp (hΩ_sub (hW_sub hk₀_W))
  refine ⟨W, hW_sub, Real.sqrt (2 * (k₀ : ℝ)), ?_, fun k hk ↦ ?_⟩
  · calc
      κ * (N : ℝ) ^ (1 / 3 : ℝ) = u / 2 / 3 := by dsimp [κ, u]; ring
      _ ≤ (J : ℝ) / 3 := div_le_div_of_nonneg_right hu_half_le_J (by norm_num)
      _ ≤ (W.card : ℝ) := hW_card
  · have hk_Icc := Finset.mem_Icc.mp (hΩ_sub (hW_sub hk))
    have hk_pos : (0 : ℝ) < k := by
      have : 1 ≤ k := hN1.trans hk_Icc.1
      positivity
    have hk₀_le_k : k₀ ≤ k := Finset.min'_le W k hk
    have hk_diff : (k : ℝ) - (k₀ : ℝ) ≤ (u₀ / 2) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hnat : k - k₀ ≤ J := (hW_diam k hk k₀ hk₀_W).le
      have hreal : (k : ℝ) - (k₀ : ℝ) ≤ (J : ℝ) := by
        have hcast : ((k - k₀ : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub hk₀_le_k] at hcast
      exact hreal.trans hJ_le_u
    let uk : ℝ := Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
      (Real.sqrt (2 * (k₀ : ℝ)) - Real.sqrt (2 * (k : ℝ)))
    have huk_mem : uk ∈ Set.Icc (-u₀) u₀ :=
      edge_parameter_mem_Icc hu₀ hN1 hk_Icc.1 hk_Icc.2 hk₀_Icc.1 hk₀_le_k hk_diff
    have hgue_eq : ProbabilityTheory.gueEdgeScale k uk = Real.sqrt (2 * (k₀ : ℝ)) := by
      rw [gueEdgeScale_eq]
      have hden : Real.sqrt 2 * (k : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := by positivity
      dsimp [uk]
      field_simp [hden]
      ring
    have hedge_k := hedge k (hN_Ne.trans hk_Icc.1) uk huk_mem
    rw [hgue_eq] at hedge_k
    have hk_rpow : (3 : ℝ) ^ (-(1 / 12 : ℝ)) * (N : ℝ) ^ (-(1 / 12 : ℝ)) ≤
        (k : ℝ) ^ (-(1 / 12 : ℝ)) := by
      rw [← Real.mul_rpow zero_le_three hN_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast hk_Icc.2) (by norm_num)
    calc
      c₁ * (N : ℝ) ^ (-(1 / 12 : ℝ))
        = ce * ((3 : ℝ) ^ (-(1 / 12 : ℝ)) * (N : ℝ) ^ (-(1 / 12 : ℝ))) := by
          dsimp [c₁]; ring
      _ ≤ ce * (k : ℝ) ^ (-(1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hk_rpow hce_pos.le
      _ ≤ |TauCeti.hermiteFunction k (Real.sqrt (2 * (k₀ : ℝ)))| := hedge_k

/-! ### 4. Test function in `W_s^\mu` and bundled block lower bounds -/

/-- Strict numerical comparison `1 / 10 < 3^{-1/4} / (4 √π)`. -/
theorem three_neg_quarter_div_four_sqrt_pi_gt_one_tenth :
    (1 / 10 : ℝ) < (3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have h3_pos : 0 < (3 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow4 : ((4 * Real.sqrt Real.pi) * (3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < (10 : ℝ) ^ 4 := by
    have hsqrt4 : (Real.sqrt Real.pi) ^ 4 = Real.pi ^ 2 := by
      calc
        (Real.sqrt Real.pi) ^ 4 = ((Real.sqrt Real.pi) ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [Real.sq_sqrt hpi_pos.le]
    have h34 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by
      have hlt := Real.pi_lt_d2
      nlinarith
    calc
      ((4 * Real.sqrt Real.pi) * (3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4
        = 256 * (Real.sqrt Real.pi) ^ 4 * ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
      _ = 768 * Real.pi ^ 2 := by rw [hsqrt4, h34]; ring
      _ < 768 * (3.15 : ℝ) ^ 2 := by linarith
      _ < (10 : ℝ) ^ 4 := by norm_num
  have hlt10 : 4 * Real.sqrt Real.pi * (3 : ℝ) ^ (1 / 4 : ℝ) < 10 :=
    lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4
  have h3neg : (3 : ℝ) ^ (-(1 / 4 : ℝ)) = ((3 : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
    Real.rpow_neg (by norm_num) (1 / 4)
  rw [h3neg, one_div, div_eq_mul_inv, ← mul_inv, inv_lt_inv₀ (by positivity) (by positivity)]
  linarith [hlt10]

/-- Coefficient sequence `(3N)^{-μ} N^{-1/s} nonZeroSign(h_k(bulkPoint N))` for the block test
function. -/
def blockTestCoeff (s : ℝ≥0∞) (μ : ℝ) (N : ℕ) (k : ℕ) : ℝ :=
  (3 * (N : ℝ)) ^ (-μ) * (N : ℝ) ^ (-(s⁻¹).toReal) *
    nonZeroSign (TauCeti.hermiteFunction k (bulkPoint N))

/-- Definitional formula for `blockTestCoeff`. -/
theorem blockTestCoeff_def (s : ℝ≥0∞) (μ : ℝ) (N : ℕ) (k : ℕ) :
    blockTestCoeff s μ N k =
      (3 * (N : ℝ)) ^ (-μ) * (N : ℝ) ^ (-(s⁻¹).toReal) *
        nonZeroSign (TauCeti.hermiteFunction k (bulkPoint N)) :=
  rfl

/-- Block test function `f = (3N)^{-μ} N^{-1/s} ∑_{k ∈ Ω} ε_k h_k` in `L²(ℝ)`. -/
def blockTestFn (s : ℝ≥0∞) (μ : ℝ) (N : ℕ) (Ω : Finset ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  lpFromFiniteSupport Ω (blockTestCoeff s μ N)

/-- Definitional formula for `blockTestFn`. -/
theorem blockTestFn_def (s : ℝ≥0∞) (μ : ℝ) (N : ℕ) (Ω : Finset ℕ) :
    blockTestFn s μ N Ω = lpFromFiniteSupport Ω (blockTestCoeff s μ N) :=
  rfl

@[simp]
theorem hermiteCoeff_blockTestFn (s : ℝ≥0∞) (μ : ℝ) (N : ℕ) (Ω : Finset ℕ) (k : ℕ) :
    hermiteCoeff (blockTestFn s μ N Ω) k =
      if k ∈ Ω then blockTestCoeff s μ N k else 0 := by
  rw [blockTestFn_def, hermiteCoeff_lpFromFiniteSupport]

/-- The Fourier--Hermite coefficients of `blockTestFn s μ N Ω` vanish outside `Ω`. -/
theorem hermiteCoeff_blockTestFn_eq_zero_of_not_mem (s : ℝ≥0∞) (μ : ℝ) (N : ℕ)
    {Ω : Finset ℕ} {k : ℕ} (hk : k ∉ Ω) :
    hermiteCoeff (blockTestFn s μ N Ω) k = 0 := by
  rw [hermiteCoeff_blockTestFn, ite_eq_right]
  exact fun h ↦ (hk h).elim

/-- For `0 < s ≤ ∞`, `0 ≤ μ`, `1 ≤ N`, and `Ω ⊆ [N, 3N]` of cardinality `N`, the block test
function `blockTestFn s μ N Ω` belongs to `weightedWienerBall s μ`. -/
theorem blockTestFn_mem_weightedWienerBall {s : ℝ≥0∞} (hs : 0 < s) {μ : ℝ} (hμ : 0 ≤ μ)
    {N : ℕ} (hN : 1 ≤ N) {Ω : Finset ℕ} (hΩ_sub : Ω ⊆ Finset.Icc N (3 * N))
    (hΩ_card : Ω.card = N) :
    blockTestFn s μ N Ω ∈ weightedWienerBall s μ := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have h3N_pos : 0 < 3 * (N : ℝ) := by positivity
  rw [mem_weightedWienerBall_iff, blockTestFn_def]
  refine ⟨memWeightedWienerSpace_lpFromFiniteSupport s μ Ω (blockTestCoeff s μ N), ?_⟩
  have hcoeff : ∀ k ∈ Ω, polyWeight μ k * |blockTestCoeff s μ N k| ≤
      (N : ℝ) ^ (-(s⁻¹).toReal) := fun k hk ↦ by
    have hk_Icc := Finset.mem_Icc.mp (hΩ_sub hk)
    have hk_pos_nat : 0 < k := Nat.lt_of_lt_of_le hN hk_Icc.1
    rw [polyWeight_eq_of_pos μ hk_pos_nat, blockTestCoeff_def, abs_mul, abs_mul,
      abs_nonZeroSign, mul_one,
      abs_of_pos (Real.rpow_pos_of_pos h3N_pos (-μ)),
      abs_of_pos (Real.rpow_pos_of_pos hN_pos (-(s⁻¹).toReal))]
    have hk_rpow : (k : ℝ) ^ μ ≤ (3 * (N : ℝ)) ^ μ :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk_Icc.2) hμ
    have hcancel : (3 * (N : ℝ)) ^ μ * (3 * (N : ℝ)) ^ (-μ) = 1 := by
      rw [← Real.rpow_add h3N_pos, add_neg_cancel, Real.rpow_zero]
    calc
      (k : ℝ) ^ μ * ((3 * (N : ℝ)) ^ (-μ) * (N : ℝ) ^ (-(s⁻¹).toReal))
        ≤ (3 * (N : ℝ)) ^ μ * ((3 * (N : ℝ)) ^ (-μ) * (N : ℝ) ^ (-(s⁻¹).toReal)) := by
          gcongr
      _ = ((3 * (N : ℝ)) ^ μ * (3 * (N : ℝ)) ^ (-μ)) * (N : ℝ) ^ (-(s⁻¹).toReal) := by ring
      _ = (N : ℝ) ^ (-(s⁻¹).toReal) := by rw [hcancel, one_mul]
  calc
    weightedWienerNorm s μ (lpFromFiniteSupport Ω (blockTestCoeff s μ N))
      ≤ (N : ℝ) ^ (-(s⁻¹).toReal) * (Ω.card : ℝ) ^ (s⁻¹).toReal :=
        weightedWienerNorm_lpFromFiniteSupport_le hs Ω (blockTestCoeff s μ N)
          (Real.rpow_nonneg hN_pos.le _) hcoeff
    _ = (N : ℝ) ^ (-(s⁻¹).toReal) * (N : ℝ) ^ (s⁻¹).toReal := by rw [hΩ_card]
    _ = 1 := by rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]

/-- `L^\infty` lower bound for `blockTestFn s μ N Ω` whenever the pointwise bulk lower bound holds
on `Ω` at `bulkPoint N`. -/
theorem blockTestFn_eLpNorm_lower (s : ℝ≥0∞) (μ : ℝ) {N : ℕ} (hN : 1 ≤ N) {Ω : Finset ℕ}
    (hΩ_sub : Ω ⊆ Finset.Icc N (3 * N)) (hΩ_card : Ω.card = N)
    (hpt : ∀ k ∈ Ω, 1 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      |TauCeti.hermiteFunction k (bulkPoint N)|) :
    ENNReal.ofReal ((1 / 10 : ℝ) * (3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ + 3 / 4 - (s⁻¹).toReal)) ≤
      eLpNorm (⇑(blockTestFn s μ N Ω)) ⊤ volume := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hsum := (bulk_signed_sum_lower hN hΩ_sub hΩ_card hpt).1
  let g : ℝ → ℝ := fun x ↦ ∑ k ∈ Ω, blockTestCoeff s μ N k * TauCeti.hermiteFunction k x
  have hg_cont : Continuous g :=
    continuous_finsetSum Ω fun k _ ↦ continuous_const.mul (TauCeti.continuous_hermiteFunction k)
  have hae : (⇑(blockTestFn s μ N Ω) : ℝ → ℝ) =ᵐ[volume] g := by
    rw [blockTestFn_def]
    exact coeFn_lpFromFiniteSupport Ω (blockTestCoeff s μ N)
  let scale : ℝ := (3 * (N : ℝ)) ^ (-μ) * (N : ℝ) ^ (-(s⁻¹).toReal)
  have hscale_pos : 0 < scale := by positivity
  have hg_at : g (bulkPoint N) = scale * ∑ k ∈ Ω, |TauCeti.hermiteFunction k (bulkPoint N)| := by
    dsimp [g, scale]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [blockTestCoeff_def, mul_assoc, nonZeroSign_mul_self]
  have hsum_nn : 0 ≤ ∑ k ∈ Ω, |TauCeti.hermiteFunction k (bulkPoint N)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3N : (3 * (N : ℝ)) ^ (-μ) = (3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ) :=
    Real.mul_rpow zero_le_three hN_pos.le
  have hNexp : (N : ℝ) ^ (-μ) * (N : ℝ) ^ (-(s⁻¹).toReal) * (N : ℝ) ^ (3 / 4 : ℝ) =
      (N : ℝ) ^ (-μ + 3 / 4 - (s⁻¹).toReal) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1
    ring
  have hconst_pos : 0 < (3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ + 3 / 4 - (s⁻¹).toReal) := by
    positivity
  have hgt := mul_lt_mul_of_pos_right three_neg_quarter_div_four_sqrt_pi_gt_one_tenth hconst_pos
  have hbound : (1 / 10 : ℝ) * (3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ + 3 / 4 - (s⁻¹).toReal) ≤
      |g (bulkPoint N)| := by
    rw [hg_at, abs_of_nonneg (mul_nonneg hscale_pos.le hsum_nn)]
    calc
      (1 / 10 : ℝ) * (3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ + 3 / 4 - (s⁻¹).toReal)
        = (1 / 10 : ℝ) * ((3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ + 3 / 4 - (s⁻¹).toReal)) := by ring
      _ ≤ ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi)) *
            ((3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ + 3 / 4 - (s⁻¹).toReal)) := hgt.le
      _ = scale * ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) *
            (N : ℝ) ^ (3 / 4 : ℝ)) := by
          dsimp [scale]
          rw [h3N, ← hNexp]
          ring
      _ ≤ scale * ∑ k ∈ Ω, |TauCeti.hermiteFunction k (bulkPoint N)| :=
          mul_le_mul_of_nonneg_left hsum hscale_pos.le
  exact (ENNReal.ofReal_le_ofReal hbound).trans
    (ofReal_abs_le_eLpNorm_of_ae_eq hg_cont hae (bulkPoint N))

/-- **Bundled block lower bounds**: there exist absolute constants `κ ∈ (0, 1)`, `c₁ > 0`, and
`N₀ ≥ 1` such that for every `N ≥ N₀` and every `N`-element subset `Ω ⊆ [N, 3N]`, the bulk
pointwise and signed-sum bounds at `bulkPoint N`, the turning-point pigeonhole lower bound on a
subblock `W ⊆ Ω`, and the weighted Wiener ball membership, exterior coefficient vanishing, and
`L^\infty` lower bound for `blockTestFn s μ N Ω` (`1 ≤ s`, `0 < μ`) all hold simultaneously. -/
theorem exists_block_hermite_lower_bounds :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₁ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        (∀ k ∈ Finset.Icc N (3 * N),
          1 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            |TauCeti.hermiteFunction k (bulkPoint N)|) ∧
        (∀ Ω ⊆ Finset.Icc N (3 * N), Ω.card = N →
          ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
              ∑ k ∈ Ω, |TauCeti.hermiteFunction k (bulkPoint N)| ∧
            ENNReal.ofReal
                ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * Real.sqrt Real.pi) * (N : ℝ) ^ (3 / 4 : ℝ)) ≤
              eLpNorm (fun x : ℝ ↦
                ∑ k ∈ Ω, nonZeroSign (TauCeti.hermiteFunction k (bulkPoint N)) *
                  TauCeti.hermiteFunction k x) ⊤ volume) ∧
          (∃ W ⊆ Ω, ∃ xW : ℝ,
            κ * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (W.card : ℝ) ∧
              ∀ k ∈ W, c₁ * (N : ℝ) ^ (-(1 / 12 : ℝ)) ≤ |TauCeti.hermiteFunction k xW|) ∧
          (∀ {s : ℝ≥0∞}, 1 ≤ s → ∀ {μ : ℝ}, 0 < μ →
            blockTestFn s μ N Ω ∈ weightedWienerBall s μ ∧
            (∀ k ∉ Ω, hermiteCoeff (blockTestFn s μ N Ω) k = 0) ∧
            ENNReal.ofReal
                ((1 / 10 : ℝ) * (3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ + 3 / 4 - (s⁻¹).toReal)) ≤
              eLpNorm (⇑(blockTestFn s μ N Ω)) ⊤ volume)) := by
  obtain ⟨Nb, hNb1, hbulk⟩ := exists_bulk_lower_bound
  obtain ⟨κ, hκ, c₁, hc₁, Ne, hNe1, hedge⟩ := exists_edge_pigeonhole_lower_bound
  refine ⟨κ, hκ, c₁, hc₁, max Nb Ne, hNb1.trans (le_max_left Nb Ne), fun {N} hN ↦ ?_⟩
  have hN_Nb : Nb ≤ N := (le_max_left Nb Ne).trans hN
  have hN_Ne : Ne ≤ N := (le_max_right Nb Ne).trans hN
  have hN1 : 1 ≤ N := hNb1.trans hN_Nb
  have hbulk_N := hbulk hN_Nb
  refine ⟨hbulk_N, fun Ω hΩ_sub hΩ_card ↦ ?_⟩
  have hpt_Ω : ∀ k ∈ Ω, 1 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      |TauCeti.hermiteFunction k (bulkPoint N)| := fun k hk ↦ hbulk_N k (hΩ_sub hk)
  refine ⟨bulk_signed_sum_lower hN1 hΩ_sub hΩ_card hpt_Ω,
    hedge hN_Ne Ω hΩ_sub hΩ_card, fun {s} hs {μ} hμ ↦ ?_⟩
  exact ⟨blockTestFn_mem_weightedWienerBall (zero_lt_one.trans_le hs) hμ.le hN1 hΩ_sub hΩ_card,
    fun k hk ↦ hermiteCoeff_blockTestFn_eq_zero_of_not_mem s μ N hk,
    blockTestFn_eLpNorm_lower s μ hN1 hΩ_sub hΩ_card hpt_Ω⟩

end Papers.arxiv_2610_15610

end
