module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Aurèle Gilles, "Convergence rates for
   pivoted QR and LU", arXiv:2607.26863, https://arxiv.org/abs/2607.26863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_26863.MatrixLU
public import Papers.arxiv_2607_26863.MatrixQR
import Mathlib.Analysis.Complex.Exponential

/-!
# Singular-Value Convergence Rates for Pivoted LU and Column-Pivoted QR

Formalization of Section 2.4 ("Rates under singular-value decay") of Marc Aurèle Gilles,
*Convergence rates for pivoted QR and LU* (`arXiv:2607.26863`).

## Main declarations

* `Papers.arxiv_2607_26863.prod_singularValues_rpow_le_algebraic`,
  `Papers.arxiv_2607_26863.prod_singularValues_rpow_le_geometric`: algebraic and geometric
  upper bounds on the geometric mean of the first `n` singular values under singular-value decay.
* `Papers.arxiv_2607_26863.lu_algebraic_rate`, `Papers.arxiv_2607_26863.lu_geometric_rate`:
  algebraic and geometric convergence rates for approximate greedy pivoted LU.
* `Papers.arxiv_2607_26863.qr_algebraic_rate`, `Papers.arxiv_2607_26863.qr_geometric_rate`:
  algebraic and geometric convergence rates for approximate greedy column-pivoted QR.

## Source correspondence

* `lu.tex`, Section 2.4 (`subsec:matrix-singular-value-rates`,
  `\eqref{eq:common-geometric-mean-bound}`, `cor:matrix-convergence-rates`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_26863

private theorem rpow_nat_inv_eq_self {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_one_div_cancel hn0, Real.rpow_one]

/-- Under algebraic singular-value decay `\sigma_j(A) \le C j^{-p}` (`C > 0`, `p > 0`), the
geometric mean of the first `n ≥ 1` singular values of `A` is at most `C e^p n^{-p}`. -/
theorem prod_singularValues_rpow_le_algebraic {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (n : ℕ) (hn : 1 ≤ n) {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hsig : ∀ j : ℕ, 1 ≤ j → A.toEuclideanLin.singularValues (j - 1) ≤ C * (j : ℝ) ^ (-p)) :
    (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ^ (1 / (n : ℝ)) ≤
      C * Real.exp p * (n : ℝ) ^ (-p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_le :
      (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ≤
        C ^ n * ((n.factorial : ℕ) : ℝ) ^ (-p) := by
    calc (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j)
        ≤ ∏ j ∈ Finset.range n, (C * ((j + 1 : ℕ) : ℝ) ^ (-p)) := by
          refine Finset.prod_le_prod₀
            (fun j _ ↦ LinearMap.singularValues_nonneg _ j) fun j _ ↦ ?_
          simpa using hsig (j + 1) (Nat.succ_pos j)
      _ = (∏ j ∈ Finset.range n, C) *
            ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (-p) :=
          Finset.prod_mul_distrib
      _ = C ^ n * (∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ)) ^ (-p) := by
          rw [Finset.prod_const, Finset.card_range,
            Real.finsetProd_rpow _ _ (fun j _ ↦ Nat.cast_nonneg _)]
      _ = C ^ n * ((n.factorial : ℕ) : ℝ) ^ (-p) := by
          congr 2
          exact_mod_cast (Nat.factorial_eq_prod_range_add_one n).symm
  have hrpow1 :
      (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ^ (1 / (n : ℝ)) ≤
        C * ((n.factorial : ℕ) : ℝ) ^ (-p / (n : ℝ)) := by
    have h1 := Real.rpow_le_rpow
      (Finset.prod_nonneg fun j _ ↦ LinearMap.singularValues_nonneg _ j)
      hprod_le (one_div_nonneg.mpr hn_pos.le)
    rw [Real.mul_rpow (pow_nonneg hC.le n) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      rpow_nat_inv_eq_self hC.le hn, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← div_eq_mul_one_div (-p) (n : ℝ)] at h1
    exact h1
  have hfac_lb : (n : ℝ) ^ n / Real.exp n ≤ ((n.factorial : ℕ) : ℝ) := by
    have hsum :
        (n : ℝ) ^ n / ((n.factorial : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / ((k.factorial : ℕ) : ℝ) :=
      Finset.single_le_sum
        (fun k _ ↦ div_nonneg (pow_nonneg hn_pos.le k) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hexp : (n : ℝ) ^ n / ((n.factorial : ℕ) : ℝ) ≤ Real.exp n :=
      hsum.trans (Real.sum_le_exp_of_nonneg hn_pos.le (n + 1))
    have hfac_pos : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_le_iff₀ (Real.exp_pos n)]
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hexp
  have hfac_rpow : ((n.factorial : ℕ) : ℝ) ^ (-p / (n : ℝ)) ≤ Real.exp p * (n : ℝ) ^ (-p) := by
    have hbase_pos : (0 : ℝ) < (n : ℝ) ^ n / Real.exp n :=
      div_pos (pow_pos hn_pos n) (Real.exp_pos n)
    have hexp_nonpos : -p / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le)
      hn_pos.le
    have h1 := Real.rpow_le_rpow_of_nonpos hbase_pos hfac_lb hexp_nonpos
    have hrhs : ((n : ℝ) ^ n / Real.exp n) ^ (-p / (n : ℝ)) = Real.exp p * (n : ℝ) ^ (-p) := by
      rw [div_eq_mul_inv, ← Real.exp_neg,
        Real.mul_rpow (pow_nonneg hn_pos.le n) (Real.exp_pos _).le,
        ← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_mul hn_pos.le, ← Real.exp_mul]
      have hmul1 : (n : ℝ) * (-p / (n : ℝ)) = -p := by field_simp
      have hmul2 : -(n : ℝ) * (-p / (n : ℝ)) = p := by field_simp
      rw [hmul1, hmul2, mul_comm]
    rwa [hrhs] at h1
  calc (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ^ (1 / (n : ℝ))
      ≤ C * ((n.factorial : ℕ) : ℝ) ^ (-p / (n : ℝ)) := hrpow1
    _ ≤ C * (Real.exp p * (n : ℝ) ^ (-p)) :=
        mul_le_mul_of_nonneg_left hfac_rpow hC.le
    _ = C * Real.exp p * (n : ℝ) ^ (-p) := (mul_assoc _ _ _).symm

/-- Under geometric singular-value decay `\sigma_j(A) \le C \rho^j` (`C > 0`, `\rho > 0`), the
geometric mean of the first `n ≥ 1` singular values of `A` is at most `C \rho^{(n+1)/2}`. -/
theorem prod_singularValues_rpow_le_geometric {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (n : ℕ) (hn : 1 ≤ n) {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ)
    (hsig : ∀ j : ℕ, 1 ≤ j → A.toEuclideanLin.singularValues (j - 1) ≤ C * ρ ^ j) :
    (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ^ (1 / (n : ℝ)) ≤
      C * ρ ^ (((n : ℝ) + 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_id : ∑ j ∈ Finset.range n, (j + 1) = n * (n + 1) / 2 := by
    have h := Finset.sum_range_id (n + 1)
    rw [Finset.sum_range_succ', add_zero, mul_comm] at h
    exact h
  have hprod_le :
      (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j) ≤
        C ^ n * ρ ^ (n * (n + 1) / 2) := by
    calc (∏ j ∈ Finset.range n, A.toEuclideanLin.singularValues j)
        ≤ ∏ j ∈ Finset.range n, (C * ρ ^ (j + 1)) := by
          refine Finset.prod_le_prod₀
            (fun j _ ↦ LinearMap.singularValues_nonneg _ j) fun j _ ↦ ?_
          simpa using hsig (j + 1) (Nat.succ_pos j)
      _ = (∏ j ∈ Finset.range n, C) * ∏ j ∈ Finset.range n, ρ ^ (j + 1) :=
          Finset.prod_mul_distrib
      _ = C ^ n * ρ ^ (∑ j ∈ Finset.range n, (j + 1)) := by
          rw [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]
      _ = C ^ n * ρ ^ (n * (n + 1) / 2) := by rw [hsum_id]
  have h1 := Real.rpow_le_rpow
    (Finset.prod_nonneg fun j _ ↦ LinearMap.singularValues_nonneg _ j)
    hprod_le (one_div_nonneg.mpr hn_pos.le)
  rw [Real.mul_rpow (pow_nonneg hC.le n) (pow_nonneg hρ0.le _),
    rpow_nat_inv_eq_self hC.le hn, ← Real.rpow_natCast ρ (n * (n + 1) / 2),
    ← Real.rpow_mul hρ0.le] at h1
  have hcast : ((n * (n + 1) / 2 : ℕ) : ℝ) * (1 / (n : ℝ)) = ((n : ℝ) + 1) / 2 := by
    have hdvd : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp
  rwa [hcast] at h1

/-- Algebraic convergence rate for approximate greedy pivoted LU under algebraic singular-value
decay `\sigma_j(A) \le C j^{-p}`. -/
theorem lu_algebraic_rate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, luPivot A I J k ≠ 0)
    (hgreedy : IsApproxGreedyLU A I J γ n) {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hsig : ∀ j : ℕ, 1 ≤ j → A.toEuclideanLin.singularValues (j - 1) ≤ C * (j : ℝ) ^ (-p)) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦ Matrix.maxNorm (luResidual A I J k)) ≤
      γ⁻¹ * C * Real.exp p * (n : ℝ) ^ (-p) := by
  have hγ0 : 0 < γ := hgreedy.1
  obtain ⟨h1, h2⟩ := lu_min_maxNorm_le_singularValues A I J γ n hn hpiv hgreedy
  have h3 := mul_le_mul_of_nonneg_left
    (prod_singularValues_rpow_le_algebraic A n hn hC hp hsig) (inv_nonneg.mpr hγ0.le)
  linarith [h1.trans (h2.trans h3)]

/-- Geometric convergence rate for approximate greedy pivoted LU under geometric singular-value
decay `\sigma_j(A) \le C \rho^j`. -/
theorem lu_geometric_rate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (I : ℕ → Fin M) (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, luPivot A I J k ≠ 0)
    (hgreedy : IsApproxGreedyLU A I J γ n) {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ)
    (hsig : ∀ j : ℕ, 1 ≤ j → A.toEuclideanLin.singularValues (j - 1) ≤ C * ρ ^ j) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦ Matrix.maxNorm (luResidual A I J k)) ≤
      γ⁻¹ * C * ρ ^ (((n : ℝ) + 1) / 2) := by
  have hγ0 : 0 < γ := hgreedy.1
  obtain ⟨h1, h2⟩ := lu_min_maxNorm_le_singularValues A I J γ n hn hpiv hgreedy
  have h3 := mul_le_mul_of_nonneg_left
    (prod_singularValues_rpow_le_geometric A n hn hC hρ0 hsig) (inv_nonneg.mpr hγ0.le)
  linarith [h1.trans (h2.trans h3)]

/-- Algebraic convergence rate for approximate greedy column-pivoted QR under algebraic
singular-value decay `\sigma_j(A) \le C j^{-p}`. -/
theorem qr_algebraic_rate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0)
    (hgreedy : IsApproxGreedyQR A J γ n) {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hsig : ∀ j : ℕ, 1 ≤ j → A.toEuclideanLin.singularValues (j - 1) ≤ C * (j : ℝ) ^ (-p)) :
    colTwoInfNorm (qrResidual A J (n - 1)) ≤ γ⁻¹ * C * Real.exp p * (n : ℝ) ^ (-p) := by
  have hγ0 : 0 < γ := hgreedy.1
  obtain ⟨h1, h2⟩ := qr_colTwoInfNorm_le_gram_det_and_singularValues A J γ n hn hpiv hgreedy
  have h3 := mul_le_mul_of_nonneg_left
    (prod_singularValues_rpow_le_algebraic A n hn hC hp hsig) (inv_nonneg.mpr hγ0.le)
  linarith [h1.trans (h2.trans h3)]

/-- Geometric convergence rate for approximate greedy column-pivoted QR under geometric
singular-value decay `\sigma_j(A) \le C \rho^j`. -/
theorem qr_geometric_rate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (J : ℕ → Fin N) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, qrPivotNorm A J k ≠ 0)
    (hgreedy : IsApproxGreedyQR A J γ n) {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ)
    (hsig : ∀ j : ℕ, 1 ≤ j → A.toEuclideanLin.singularValues (j - 1) ≤ C * ρ ^ j) :
    colTwoInfNorm (qrResidual A J (n - 1)) ≤ γ⁻¹ * C * ρ ^ (((n : ℝ) + 1) / 2) := by
  have hγ0 : 0 < γ := hgreedy.1
  obtain ⟨h1, h2⟩ := qr_colTwoInfNorm_le_gram_det_and_singularValues A J γ n hn hpiv hgreedy
  have h3 := mul_le_mul_of_nonneg_left
    (prod_singularValues_rpow_le_geometric A n hn hC hρ0 hsig) (inv_nonneg.mpr hγ0.le)
  linarith [h1.trans (h2.trans h3)]

end Papers.arxiv_2607_26863
