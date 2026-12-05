module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Arcia-Lopez, Marek Gluza, Yudai
   Suzuki, Cyrus Mostajeran, "Quantum-compatible Riemannian conjugate gradient for ground-state
   preparation", arXiv:2610.21782 (v1), https://arxiv.org/abs/2610.21782. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21782.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Matrix Exponential Taylor Bounds and List Product Expansions (`arXiv:2610.21782v1`)

Establishes Taylor remainder estimates for `NormedSpace.exp` on finite complex matrices under the
operator norm, asymptotic multiplication rules for matrix Taylor polynomials at `0`, and general
third- and fourth-order expansions of exponential list products $\prod_r \exp(t M_r)$ used to
derive the group-commutator, golden-ratio, QCGD, and Strang-splitting error bounds.

## Main declarations

* `norm_exp_sub_sum_le`, `norm_exp_sub_taylor_one`, `norm_exp_sub_taylor_two`,
  `norm_exp_sub_taylor_three`, `norm_exp_sub_taylor_four`.
* `exp_smul_sub_sum_isBigO`, `exp_smul_sub_taylor_one_isBigO`,
  `exp_smul_sub_taylor_two_isBigO`, `exp_smul_sub_taylor_three_isBigO`,
  `exp_smul_sub_taylor_four_isBigO`, `exp_smul_isBigO_one`.
* `isBigO_pow_nhds_zero`, `isBigO_rpow_nhdsWithin_Ioi`, `isLittleO_rpow_nhdsWithin_Ioi`,
  `tendsto_const_mul_sqrt_nhdsWithin`, `eq_zero_of_smul_pow_isLittleO_nhdsWithin`,
  `isBigO_mul_of_sub_nhds`, `smul_pow_isBigO_pow`, `taylor1_mul`, `taylor3_mul`.
* `listQuadCoeff`, `listCubicCoeff`, `exp_listProd_sub_poly3_isBigO`,
  `exp_listProd_sub_poly2_isBigO`.

## Source correspondence

Supports the asymptotic remainder derivations in `main.tex`
(`arXiv:2610.21782v1`): Section 2.1--2.2 (Eqs. (141)--(168)), Section 3.1 (Eqs. (274)--(285)),
and Appendix B (Eqs. (569)--(608)).
-/

public section

namespace Papers.arxiv_2610_21782

open Matrix Complex Filter Asymptotics
open scoped Matrix.Norms.Operator Topology BigOperators

section ExponentialTaylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_matrix_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.linfty_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro _
  simp

private lemma norm_smul_inv_fact_pow_le (X : Matrix ι ι ℂ) (k : ℕ) :
    ‖((Nat.factorial k : ℝ)⁻¹) • X ^ k‖ ≤ (Nat.factorial k : ℝ)⁻¹ * ‖X‖ ^ k := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [norm_matrix_one_le]
  · gcongr
    exact norm_pow_le' X hk

/-- Norm remainder bound for the `n`-term Taylor polynomial of `NormedSpace.exp` on
`Matrix ι ι ℂ` under the operator norm. -/
theorem norm_exp_sub_sum_le (X : Matrix ι ι ℂ) (n : ℕ) :
    ‖NormedSpace.exp X - ∑ m ∈ Finset.range n, ((Nat.factorial m : ℝ)⁻¹) • X ^ m‖ ≤
      (Nat.factorial n : ℝ)⁻¹ * ‖X‖ ^ n * Real.exp ‖X‖ := by
  have hs : Summable (fun m : ℕ ↦ ((Nat.factorial m : ℝ)⁻¹) • X ^ m) := by
    let _ := Matrix.linftyOpCompleteSpace (R := ℂ) (p := ι) (q := ι)
    convert (NormedSpace.expSeries_summable' (𝕂 := ℝ) X)
    exact (Matrix.linftyOpTopologicalSpace_eq ι ι ℂ).symm
  have hexp : NormedSpace.exp X = ∑' m : ℕ, ((Nat.factorial m : ℝ)⁻¹) • X ^ m := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  rw [hexp, ← hs.sum_add_tsum_nat_add n, add_comm (∑ m ∈ Finset.range n, _), add_sub_cancel_right]
  have hsum_bound : Summable (fun m : ℕ ↦
      (Nat.factorial n : ℝ)⁻¹ * ‖X‖ ^ n * ((Nat.factorial m : ℝ)⁻¹ * ‖X‖ ^ m)) :=
    ((Real.summable_pow_div_factorial ‖X‖).mul_left ((Nat.factorial n : ℝ)⁻¹ * ‖X‖ ^ n)).congr
      (fun m ↦ by ring)
  have htsum_bound : ∑' m : ℕ,
      (Nat.factorial n : ℝ)⁻¹ * ‖X‖ ^ n * ((Nat.factorial m : ℝ)⁻¹ * ‖X‖ ^ m) =
      (Nat.factorial n : ℝ)⁻¹ * ‖X‖ ^ n * Real.exp ‖X‖ := by
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    congr 1
  refine tsum_of_norm_bounded (htsum_bound ▸ hsum_bound.hasSum) fun m ↦ ?_
  refine (norm_smul_inv_fact_pow_le X (m + n)).trans ?_
  have hchoose : 1 ≤ (m + n).choose n := Nat.choose_pos (Nat.le_add_left n m)
  have hfact_mul : (Nat.factorial m : ℝ) * Nat.factorial n ≤ (Nat.factorial (m + n) : ℝ) := by
    have := Nat.add_choose_mul_factorial_mul_factorial m n
    have hle : Nat.factorial m * Nat.factorial n ≤
        (m + n).choose n * Nat.factorial m * Nat.factorial n := by
      nlinarith [Nat.factorial_pos m, Nat.factorial_pos n]
    exact mod_cast this ▸ hle
  have hinv_le : (Nat.factorial (m + n) : ℝ)⁻¹ ≤
      (Nat.factorial n : ℝ)⁻¹ * (Nat.factorial m : ℝ)⁻¹ := by
    rw [← mul_inv, mul_comm (Nat.factorial n : ℝ)]
    exact inv_anti₀ (by positivity) hfact_mul
  rw [pow_add, mul_comm (‖X‖ ^ m) (‖X‖ ^ n)]
  calc (Nat.factorial (m + n) : ℝ)⁻¹ * (‖X‖ ^ n * ‖X‖ ^ m)
      ≤ ((Nat.factorial n : ℝ)⁻¹ * (Nat.factorial m : ℝ)⁻¹) * (‖X‖ ^ n * ‖X‖ ^ m) := by
        gcongr
    _ = (Nat.factorial n : ℝ)⁻¹ * ‖X‖ ^ n * ((Nat.factorial m : ℝ)⁻¹ * ‖X‖ ^ m) := by ring

/-- First-order remainder bound `‖exp X - 1‖ ≤ ‖X‖ * exp ‖X‖`. -/
theorem norm_exp_sub_taylor_one (X : Matrix ι ι ℂ) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖ := by
  have h := norm_exp_sub_sum_le X 1
  simpa using h

/-- Second-order remainder bound `‖exp X - (1 + X)‖ ≤ 2⁻¹ * ‖X‖ ^ 2 * exp ‖X‖`. -/
theorem norm_exp_sub_taylor_two (X : Matrix ι ι ℂ) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ (2⁻¹ : ℝ) * ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have h := norm_exp_sub_sum_le X 2
  simpa [Finset.sum_range_succ, Nat.factorial] using h

/-- Third-order remainder bound for `NormedSpace.exp X`. -/
theorem norm_exp_sub_taylor_three (X : Matrix ι ι ℂ) :
    ‖NormedSpace.exp X - (1 + X + (2⁻¹ : ℂ) • X ^ 2)‖ ≤
      (6⁻¹ : ℝ) * ‖X‖ ^ 3 * Real.exp ‖X‖ := by
  have h := norm_exp_sub_sum_le X 3
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hsum : ∑ m ∈ Finset.range 3, ((Nat.factorial m : ℝ)⁻¹) • X ^ m =
      1 + X + (2⁻¹ : ℂ) • X ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      one_smul, hf2]
    congr 1
    rw [← Complex.coe_smul]
    norm_num
  rw [hsum] at h
  simpa [Nat.factorial] using h

/-- Fourth-order remainder bound for `NormedSpace.exp X`. -/
theorem norm_exp_sub_taylor_four (X : Matrix ι ι ℂ) :
    ‖NormedSpace.exp X - (1 + X + (2⁻¹ : ℂ) • X ^ 2 + (6⁻¹ : ℂ) • X ^ 3)‖ ≤
      (24⁻¹ : ℝ) * ‖X‖ ^ 4 * Real.exp ‖X‖ := by
  have h := norm_exp_sub_sum_le X 4
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have hsum : ∑ m ∈ Finset.range 4, ((Nat.factorial m : ℝ)⁻¹) • X ^ m =
      1 + X + (2⁻¹ : ℂ) • X ^ 2 + (6⁻¹ : ℂ) • X ^ 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      one_smul, hf2, hf3]
    congr 1
    · congr 1
      rw [← Complex.coe_smul]
      norm_num
    · rw [← Complex.coe_smul]
      norm_num
  rw [hsum] at h
  simpa [Nat.factorial] using h

/-- General `n`-th order exponential remainder is `O(t^n)` at `t = 0`. -/
theorem exp_smul_sub_sum_isBigO (M : Matrix ι ι ℂ) (n : ℕ) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M) -
      ∑ m ∈ Finset.range n, ((Nat.factorial m : ℝ)⁻¹) • ((t : ℂ) • M) ^ m) =O[𝓝 0]
      (fun t ↦ t ^ n) := by
  refine IsBigO.of_bound ((Nat.factorial n : ℝ)⁻¹ * ‖M‖ ^ n * Real.exp ‖M‖) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have hle : |t| * ‖M‖ ≤ ‖M‖ := mul_le_of_le_one_left (norm_nonneg M) ht.le
  refine (norm_exp_sub_sum_le ((t : ℂ) • M) n).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, norm_pow, Real.norm_eq_abs]
  have hexp : Real.exp (|t| * ‖M‖) ≤ Real.exp ‖M‖ := Real.exp_le_exp.mpr hle
  calc (Nat.factorial n : ℝ)⁻¹ * (|t| ^ n * ‖M‖ ^ n) * Real.exp (|t| * ‖M‖)
      ≤ (Nat.factorial n : ℝ)⁻¹ * (|t| ^ n * ‖M‖ ^ n) * Real.exp ‖M‖ := by gcongr
    _ = (Nat.factorial n : ℝ)⁻¹ * ‖M‖ ^ n * Real.exp ‖M‖ * |t| ^ n := by ring

/-- Exponential remainder is `O(t)` at `t = 0`. -/
theorem exp_smul_sub_taylor_one_isBigO (M : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M) - 1) =O[𝓝 0] (fun t ↦ t) := by
  simpa using exp_smul_sub_sum_isBigO M 1

/-- Second-order exponential remainder is `O(t^2)` at `t = 0`. -/
theorem exp_smul_sub_taylor_two_isBigO (M : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M) - (1 + (t : ℂ) • M)) =O[𝓝 0]
      (fun t ↦ t ^ 2) := by
  have h := exp_smul_sub_sum_isBigO M 2
  simpa [Finset.sum_range_succ, Nat.factorial] using h

/-- Third-order exponential remainder is `O(t^3)` at `t = 0`. -/
theorem exp_smul_sub_taylor_three_isBigO (M : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M) -
      (1 + (t : ℂ) • M + ((t ^ 2 / 2 : ℝ) : ℂ) • M ^ 2)) =O[𝓝 0] (fun t ↦ t ^ 3) := by
  refine (exp_smul_sub_sum_isBigO M 3).congr_left fun t ↦ ?_
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have h2 : (2 : ℂ)⁻¹ * (t : ℂ) ^ 2 = ((t ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    one_smul, hf2]
  simp only [smul_pow, ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, h2]

/-- Fourth-order exponential remainder is `O(t^4)` at `t = 0`. -/
theorem exp_smul_sub_taylor_four_isBigO (M : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M) -
      (1 + (t : ℂ) • M + ((t ^ 2 / 2 : ℝ) : ℂ) • M ^ 2 +
        ((t ^ 3 / 6 : ℝ) : ℂ) • M ^ 3)) =O[𝓝 0] (fun t ↦ t ^ 4) := by
  refine (exp_smul_sub_sum_isBigO M 4).congr_left fun t ↦ ?_
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have h2 : (2 : ℂ)⁻¹ * (t : ℂ) ^ 2 = ((t ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  have h3 : (6 : ℂ)⁻¹ * (t : ℂ) ^ 3 = ((t ^ 3 / 6 : ℝ) : ℂ) := by push_cast; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    one_smul, hf2, hf3]
  simp only [smul_pow, ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    h2, h3]

/-- `NormedSpace.exp ((t : ℂ) • M)` is `O(1)` near `t = 0`. -/
theorem exp_smul_isBigO_one (M : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
  have h1 : (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M) - 1) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    (exp_smul_sub_taylor_one_isBigO M).trans
      (isLittleO_id_one (E'' := ℝ) (F'' := ℝ)).isBigO
  have h2 : (fun _ : ℝ ↦ (1 : Matrix ι ι ℂ)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    isBigO_const_one ℝ 1 (𝓝 0)
  have h3 := h1.add h2
  refine h3.congr_left fun t ↦ by abel

end ExponentialTaylor

section ProductEngine

section MatrixAsymptotics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Monomial dominance `t^m = O(t^n)` at `t = 0` when `n ≤ m`. -/
theorem isBigO_pow_nhds_zero {m n : ℕ} (h : n ≤ m) :
    (fun t : ℝ ↦ t ^ m) =O[𝓝 0] (fun t ↦ t ^ n) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  simp only [norm_pow, Real.norm_eq_abs, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg t) ht.le h

/-- Real-power dominance `μ^b = O(μ^a)` as `μ → 0⁺` when `a ≤ b` and `b ≠ 0`. -/
theorem isBigO_rpow_nhdsWithin_Ioi {a b : ℝ} (h : a ≤ b) (hb : b ≠ 0) :
    (fun μ : ℝ ↦ μ ^ b) =O[𝓝[>] 0] (fun μ ↦ μ ^ a) :=
  (IsBigO.rpow_rpow_nhdsGE_zero_of_le h hb).mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Strict real-power dominance `μ^b = o(μ^a)` as `μ → 0⁺` when `a < b`. -/
theorem isLittleO_rpow_nhdsWithin_Ioi {a b : ℝ} (h : a < b) :
    (fun μ : ℝ ↦ μ ^ b) =o[𝓝[>] 0] (fun μ ↦ μ ^ a) := by
  rw [isLittleO_iff]
  intro ε hε
  have hsub : 0 < b - a := sub_pos.mpr h
  have ht : Tendsto (fun μ : ℝ ↦ μ ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousWithinAt (fun μ : ℝ ↦ μ ^ (b - a)) (Set.Ioi 0) 0 :=
      (Real.continuous_rpow_const hsub.le).continuousWithinAt
    simpa [Real.zero_rpow hsub.ne'] using hcont.tendsto
  have hev := (ht.eventually (Metric.ball_mem_nhds 0 hε)).and self_mem_nhdsWithin
  filter_upwards [hev] with μ ⟨hball, (hμ : 0 < μ)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hμ.le _)] at hball
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hμ.le b),
    Real.norm_of_nonneg (Real.rpow_nonneg hμ.le a)]
  have hba : μ ^ b = μ ^ (b - a) * μ ^ a := by
    rw [← Real.rpow_add hμ, sub_add_cancel]
  rw [hba]
  have hle : μ ^ (b - a) ≤ ε := hball.le
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hμ.le a)

/-- `c * √μ → 0` as `μ → 0⁺`. -/
theorem tendsto_const_mul_sqrt_nhdsWithin (c : ℝ) :
    Tendsto (fun μ : ℝ ↦ c * Real.sqrt μ) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun μ : ℝ ↦ c * Real.sqrt μ) 0 :=
    continuousAt_const.mul Real.continuous_sqrt.continuousAt
  simpa using (hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-- If `α^n • C = o(α^n)` as `α → 0⁺`, then `C = 0`. -/
theorem eq_zero_of_smul_pow_isLittleO_nhdsWithin {n : ℕ} {C : Matrix ι ι ℂ}
    (h : (fun α : ℝ ↦ ((α ^ n : ℝ) : ℂ) • C) =o[𝓝[>] 0] (fun α ↦ α ^ n)) : C = 0 := by
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg C)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := (h.def hε).and self_mem_nhdsWithin
  obtain ⟨α, hbound, hpos⟩ := hev.exists
  have hpow_pos : 0 < α ^ n := pow_pos hpos n
  simp only [norm_smul, Complex.norm_real, norm_pow, Real.norm_eq_abs, abs_of_pos hpos] at hbound
  have hle : ‖C‖ ≤ ε := (mul_le_mul_iff_right₀ hpow_pos).mp (by simpa [mul_comm] using hbound)
  linarith

private lemma isBigO_mul_of_sub {l : Filter ℝ} {f₁ f₂ g₁ g₂ : ℝ → Matrix ι ι ℂ} {h : ℝ → ℝ}
    (h₁ : (fun t ↦ f₁ t - g₁ t) =O[l] h) (h₂ : (fun t ↦ f₂ t - g₂ t) =O[l] h)
    (hg₁ : g₁ =O[l] (fun _ ↦ (1 : ℝ))) (hf₂ : f₂ =O[l] (fun _ ↦ (1 : ℝ))) :
    (fun t ↦ f₁ t * f₂ t - g₁ t * g₂ t) =O[l] h := by
  have hident : (fun t ↦ f₁ t * f₂ t - g₁ t * g₂ t) =
      fun t ↦ (f₁ t - g₁ t) * f₂ t + g₁ t * (f₂ t - g₂ t) := by
    ext t i j
    simp [sub_mul, mul_sub]
  rw [hident]
  have ha : (fun t ↦ (f₁ t - g₁ t) * f₂ t) =O[l] h := by
    simpa using h₁.mul hf₂
  have hb : (fun t ↦ g₁ t * (f₂ t - g₂ t)) =O[l] h := by
    simpa using hg₁.mul h₂
  exact ha.add hb

/-- Product stability of `O(h)` approximations when both factors are `O(1)`. -/
theorem isBigO_mul_of_sub_nhds {l : Filter ℝ}
    {f₁ f₂ g₁ g₂ : ℝ → Matrix ι ι ℂ} {h : ℝ → ℝ}
    (h₁ : (fun t ↦ f₁ t - g₁ t) =O[l] h) (h₂ : (fun t ↦ f₂ t - g₂ t) =O[l] h)
    (hg₁ : g₁ =O[l] (fun _ ↦ (1 : ℝ))) (hg₂ : g₂ =O[l] (fun _ ↦ (1 : ℝ)))
    (hh : h =O[l] (fun _ ↦ (1 : ℝ))) :
    (fun t ↦ f₁ t * f₂ t - g₁ t * g₂ t) =O[l] h := by
  have hf₂ : f₂ =O[l] (fun _ ↦ (1 : ℝ)) := by
    have := (h₂.trans hh).add hg₂
    simpa using this
  exact isBigO_mul_of_sub h₁ h₂ hg₁ hf₂

private lemma smul_pow_isBigO_one {n : ℕ} (M : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) • M) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
  have h : (fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) • M) =O[𝓝 0] (fun t ↦ t ^ n) := by
    refine IsBigO.of_bound ‖M‖ (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, Complex.norm_real, norm_pow, Real.norm_eq_abs, mul_comm]
  exact h.trans (isBigO_pow_nhds_zero (Nat.zero_le n))

/-- Monomial matrix term `t^n • M` is `O(t^m)` at `t = 0` for `m ≤ n`. -/
theorem smul_pow_isBigO_pow {n m : ℕ} (h : m ≤ n) (M : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) • M) =O[𝓝 0] (fun t ↦ t ^ m) := by
  have h1 : (fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) • M) =O[𝓝 0] (fun t ↦ t ^ n) := by
    refine IsBigO.of_bound ‖M‖ (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, Complex.norm_real, norm_pow, Real.norm_eq_abs, mul_comm]
  exact h1.trans (isBigO_pow_nhds_zero h)

private lemma poly1_isBigO_one (a₀ a₁ : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ a₀ + (t : ℂ) • a₁) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
  (isBigO_const_one ℝ a₀ (𝓝 0)).add (by simpa using smul_pow_isBigO_one (n := 1) a₁)

private lemma poly3_isBigO_one (a₀ a₁ a₂ a₃ : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ a₀ + (t : ℂ) • a₁ + ((t ^ 2 : ℝ) : ℂ) • a₂ +
      ((t ^ 3 : ℝ) : ℂ) • a₃) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
  ((poly1_isBigO_one a₀ a₁).add (smul_pow_isBigO_one (n := 2) a₂)).add
    (smul_pow_isBigO_one (n := 3) a₃)

/-- Multiplication of two first-order matrix Taylor expansions modulo `O(t^2)`. -/
theorem taylor1_mul {l : Filter ℝ} (hl : l ≤ 𝓝 0) {f g : ℝ → Matrix ι ι ℂ}
    {a₀ a₁ b₀ b₁ : Matrix ι ι ℂ}
    (hf : (fun t ↦ f t - (a₀ + (t : ℂ) • a₁)) =O[l] (fun t ↦ t ^ 2))
    (hg : (fun t ↦ g t - (b₀ + (t : ℂ) • b₁)) =O[l] (fun t ↦ t ^ 2)) :
    (fun t ↦ f t * g t - (a₀ * b₀ + (t : ℂ) • (a₀ * b₁ + a₁ * b₀))) =O[l] (fun t ↦ t ^ 2) := by
  let pf : ℝ → Matrix ι ι ℂ := fun t ↦ a₀ + (t : ℂ) • a₁
  let pg : ℝ → Matrix ι ι ℂ := fun t ↦ b₀ + (t : ℂ) • b₁
  have hprod : (fun t ↦ f t * g t - pf t * pg t) =O[l] (fun t ↦ t ^ 2) :=
    isBigO_mul_of_sub_nhds hf hg ((poly1_isBigO_one a₀ a₁).mono hl)
      ((poly1_isBigO_one b₀ b₁).mono hl)
      ((isBigO_pow_nhds_zero (n := 0) (m := 2) (by omega)).mono hl)
  have hrem : (fun t ↦ pf t * pg t - (a₀ * b₀ + (t : ℂ) • (a₀ * b₁ + a₁ * b₀))) =O[l]
      (fun t ↦ t ^ 2) := by
    have heq : (fun t ↦ pf t * pg t - (a₀ * b₀ + (t : ℂ) • (a₀ * b₁ + a₁ * b₀))) =
        fun t ↦ ((t ^ 2 : ℝ) : ℂ) • (a₁ * b₁) := by
      funext t
      dsimp only [pf, pg]
      simp only [pow_two, Complex.ofReal_mul]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      abel
    rw [heq]
    exact (smul_pow_isBigO_pow (le_refl 2) (a₁ * b₁)).mono hl
  simpa using hprod.add hrem

/-- Multiplication of two third-order matrix Taylor expansions modulo `O(t^4)`. -/
theorem taylor3_mul {l : Filter ℝ} (hl : l ≤ 𝓝 0) {f g : ℝ → Matrix ι ι ℂ}
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Matrix ι ι ℂ}
    (hf : (fun t ↦ f t - (a₀ + (t : ℂ) • a₁ + ((t ^ 2 : ℝ) : ℂ) • a₂ +
      ((t ^ 3 : ℝ) : ℂ) • a₃)) =O[l] (fun t ↦ t ^ 4))
    (hg : (fun t ↦ g t - (b₀ + (t : ℂ) • b₁ + ((t ^ 2 : ℝ) : ℂ) • b₂ +
      ((t ^ 3 : ℝ) : ℂ) • b₃)) =O[l] (fun t ↦ t ^ 4)) :
    (fun t ↦ f t * g t -
      (a₀ * b₀ + (t : ℂ) • (a₀ * b₁ + a₁ * b₀) +
        ((t ^ 2 : ℝ) : ℂ) • (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) +
        ((t ^ 3 : ℝ) : ℂ) • (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀))) =O[l]
      (fun t ↦ t ^ 4) := by
  let pf : ℝ → Matrix ι ι ℂ := fun t ↦
    a₀ + (t : ℂ) • a₁ + ((t ^ 2 : ℝ) : ℂ) • a₂ + ((t ^ 3 : ℝ) : ℂ) • a₃
  let pg : ℝ → Matrix ι ι ℂ := fun t ↦
    b₀ + (t : ℂ) • b₁ + ((t ^ 2 : ℝ) : ℂ) • b₂ + ((t ^ 3 : ℝ) : ℂ) • b₃
  have hprod : (fun t ↦ f t * g t - pf t * pg t) =O[l] (fun t ↦ t ^ 4) :=
    isBigO_mul_of_sub_nhds hf hg ((poly3_isBigO_one a₀ a₁ a₂ a₃).mono hl)
      ((poly3_isBigO_one b₀ b₁ b₂ b₃).mono hl)
      ((isBigO_pow_nhds_zero (n := 0) (m := 4) (by omega)).mono hl)
  have hrem : (fun t ↦ pf t * pg t -
      (a₀ * b₀ + (t : ℂ) • (a₀ * b₁ + a₁ * b₀) +
        ((t ^ 2 : ℝ) : ℂ) • (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) +
        ((t ^ 3 : ℝ) : ℂ) • (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀))) =O[l]
      (fun t ↦ t ^ 4) := by
    have heq : (fun t ↦ pf t * pg t -
        (a₀ * b₀ + (t : ℂ) • (a₀ * b₁ + a₁ * b₀) +
          ((t ^ 2 : ℝ) : ℂ) • (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) +
          ((t ^ 3 : ℝ) : ℂ) • (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀))) =
        fun t ↦ ((t ^ 4 : ℝ) : ℂ) • (a₁ * b₃ + a₂ * b₂ + a₃ * b₁) +
          ((t ^ 5 : ℝ) : ℂ) • (a₂ * b₃ + a₃ * b₂) +
          ((t ^ 6 : ℝ) : ℂ) • (a₃ * b₃) := by
      funext t
      dsimp only [pf, pg]
      simp only [Complex.ofReal_pow]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
        pow_succ, pow_zero, one_mul, ← mul_assoc]
      abel
    rw [heq]
    exact (((smul_pow_isBigO_pow (le_refl 4) _).add
      (smul_pow_isBigO_pow (by omega : 4 ≤ 5) _)).add
      (smul_pow_isBigO_pow (by omega : 4 ≤ 6) _)).mono hl
  simpa using hprod.add hrem

end MatrixAsymptotics

section ListExpansion
variable {ι : Type*} [Fintype ι]

/-- Recursive quadratic coefficient of a product of exponentials $\prod_r \exp(t M_r)$. -/
noncomputable def listQuadCoeff : List (Matrix ι ι ℂ) → Matrix ι ι ℂ
  | [] => 0
  | M :: L => (2⁻¹ : ℂ) • (M * M) + M * L.sum + listQuadCoeff L

/-- Unfolding of `listQuadCoeff` at `[]`. -/
@[simp]
theorem listQuadCoeff_nil : listQuadCoeff ([] : List (Matrix ι ι ℂ)) = 0 := by rfl

/-- Unfolding of `listQuadCoeff` at `M :: L`. -/
@[simp]
theorem listQuadCoeff_cons (M : Matrix ι ι ℂ) (L : List (Matrix ι ι ℂ)) :
    listQuadCoeff (M :: L) = (2⁻¹ : ℂ) • (M * M) + M * L.sum + listQuadCoeff L := by rfl

/-- Recursive cubic coefficient of a product of exponentials $\prod_r \exp(t M_r)$. -/
noncomputable def listCubicCoeff : List (Matrix ι ι ℂ) → Matrix ι ι ℂ
  | [] => 0
  | M :: L =>
      (6⁻¹ : ℂ) • (M * M * M) + ((2⁻¹ : ℂ) • (M * M)) * L.sum +
        M * listQuadCoeff L + listCubicCoeff L

/-- Unfolding of `listCubicCoeff` at `[]`. -/
@[simp]
theorem listCubicCoeff_nil : listCubicCoeff ([] : List (Matrix ι ι ℂ)) = 0 := by rfl

/-- Unfolding of `listCubicCoeff` at `M :: L`. -/
@[simp]
theorem listCubicCoeff_cons (M : Matrix ι ι ℂ) (L : List (Matrix ι ι ℂ)) :
    listCubicCoeff (M :: L) =
      (6⁻¹ : ℂ) • (M * M * M) + ((2⁻¹ : ℂ) • (M * M)) * L.sum +
        M * listQuadCoeff L + listCubicCoeff L := by rfl

end ListExpansion

section ListProductFormulas
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourth-order product-formula expansion of $\prod_r \exp(t M_r)$ at $t = 0$. -/
theorem exp_listProd_sub_poly3_isBigO (L : List (Matrix ι ι ℂ)) :
    (fun t : ℝ ↦ (L.map (fun M ↦ NormedSpace.exp ((t : ℂ) • M))).prod -
      (1 + (t : ℂ) • L.sum + ((t ^ 2 : ℝ) : ℂ) • listQuadCoeff L +
        ((t ^ 3 : ℝ) : ℂ) • listCubicCoeff L)) =O[𝓝 0] (fun t ↦ t ^ 4) := by
  induction L with
  | nil =>
    simpa using (isBigO_zero (fun t : ℝ ↦ t ^ 4) (𝓝 0) :
      (fun _ : ℝ ↦ (0 : Matrix ι ι ℂ)) =O[𝓝 0] _)
  | cons M L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, listQuadCoeff_cons,
      listCubicCoeff_cons]
    have hM : (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M) -
        (1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • ((2⁻¹ : ℂ) • (M * M)) +
          ((t ^ 3 : ℝ) : ℂ) • ((6⁻¹ : ℂ) • (M * M * M)))) =O[𝓝 0] (fun t ↦ t ^ 4) := by
      refine (exp_smul_sub_taylor_four_isBigO M).congr_left fun t ↦ ?_
      have hp2 : M ^ 2 = M * M := pow_two M
      have hp3 : M ^ 3 = M * M * M := by rw [pow_succ, pow_two]
      simp only [smul_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, hp2, hp3]
      have h2 : (t : ℂ) ^ 2 / 2 = (t : ℂ) ^ 2 * 2⁻¹ := div_eq_mul_inv _ _
      have h3 : (t : ℂ) ^ 3 / 6 = (t : ℂ) ^ 3 * 6⁻¹ := div_eq_mul_inv _ _
      rw [h2, h3]
    have hmul := taylor3_mul le_rfl hM ih
    refine hmul.congr_left fun t ↦ ?_
    simp only [one_mul, mul_one, smul_add]
    abel

/-- Third-order product-formula expansion of $\prod_r \exp(t M_r)$ at $t = 0$. -/
theorem exp_listProd_sub_poly2_isBigO (L : List (Matrix ι ι ℂ)) :
    (fun t : ℝ ↦ (L.map (fun M ↦ NormedSpace.exp ((t : ℂ) • M))).prod -
      (1 + (t : ℂ) • L.sum + ((t ^ 2 : ℝ) : ℂ) • listQuadCoeff L)) =O[𝓝 0] (fun t ↦ t ^ 3) := by
  have h3 := (exp_listProd_sub_poly3_isBigO L).trans
    (isBigO_pow_nhds_zero (n := 3) (m := 4) (by omega))
  have hc : (fun t : ℝ ↦ ((t ^ 3 : ℝ) : ℂ) • listCubicCoeff L) =O[𝓝 0] (fun t ↦ t ^ 3) :=
    smul_pow_isBigO_pow (le_refl 3) _
  refine (h3.add hc).congr_left fun t ↦ ?_
  abel

end ListProductFormulas

end ProductEngine

end Papers.arxiv_2610_21782
