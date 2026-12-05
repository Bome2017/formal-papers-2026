module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Cattafesta, Scott T. M. Dawson, Ankit
   Srivastava, "Correlation-induced suppression of Granger causality and Gaussian transfer
   entropy", arXiv:2610.32867 (v1), https://arxiv.org/abs/2610.32867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ViscousBurgers
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2610_32867.LinearOperatorCausality
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite-Horizon Causal Propagation in a Linearized Burgers Chain

Formalizes the linearized Burgers advection chain from Cattafesta, Dawson, and Srivastava
(`arXiv:2610.32867v1`), main text (lines 201–216, Fig. `fig:burgers`) and Appendix F
(`\label{si:burgers}`, lines 524–583). Covers PDE linearization (`burgersResidual_add_const`),
upwind nilpotent shift & binomial `A^h`, unimodal peak (`h = 14, 15`) and continuum limit,
Schur stability and Lyapunov `burgersStatCov`, horizon invariance, and `N = 4` Table 1 check.
Source discrepancies: None.
-/

public section

noncomputable section

open Filter Matrix ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2610_32867

section BurgersPDELinearization

/-- Linearized advection-diffusion residual `∂_t q + U₀ ∂_x q - ν ∂_{xx} q`. -/
def linearAdvDiffResidual (U₀ ν : ℝ) (q : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (q x) t + U₀ * deriv (fun y ↦ q y t) x -
    ν * deriv (fun y ↦ deriv (fun z ↦ q z t) y) x

/-- Definitional unfolding of `linearAdvDiffResidual`. -/
theorem linearAdvDiffResidual_def (U₀ ν : ℝ) (q : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearAdvDiffResidual U₀ ν q x t = deriv (q x) t + U₀ * deriv (fun y ↦ q y t) x -
      ν * deriv (fun y ↦ deriv (fun z ↦ q z t) y) x := by rw [linearAdvDiffResidual.eq_1]

/-- Exact PDE linearization: `u = U₀ + q` splits `TauCeti.PDE.viscousBurgersResidual` as
`linearAdvDiffResidual + q ∂_x q`. -/
theorem burgersResidual_add_const (U₀ ν : ℝ) (q : ℝ → ℝ → ℝ) (x t : ℝ) :
    TauCeti.PDE.viscousBurgersResidual ν (fun y s ↦ U₀ + q y s) x t =
      linearAdvDiffResidual U₀ ν q x t + q x t * deriv (fun y ↦ q y t) x := by
  rw [TauCeti.PDE.viscousBurgersResidual_apply, linearAdvDiffResidual_def, deriv_const_add U₀,
    show deriv (fun y ↦ U₀ + q y t) = fun y ↦ deriv (fun z ↦ q z t) y from
      funext fun _ ↦ deriv_const_add U₀]; dsimp only; ring

/-- Along a viscous Burgers solution `u = U₀ + q`, `linearAdvDiffResidual = -(q ∂_x q)`. -/
theorem linearAdvDiffResidual_eq_neg_quad_of_burgersResidual_zero (U₀ ν : ℝ)
    (q : ℝ → ℝ → ℝ) (x t : ℝ)
    (hsol : TauCeti.PDE.viscousBurgersResidual ν (fun y s ↦ U₀ + q y s) x t = 0) :
    linearAdvDiffResidual U₀ ν q x t = -(q x t * deriv (fun y ↦ q y t) x) := by
  rw [burgersResidual_add_const] at hsol; linarith

/-- Self-retention coefficient `a = 1 - U₀ Δt / Δx` in the first-order upwind scheme. -/
def advectionA (U₀ Δx Δt : ℝ) : ℝ := 1 - U₀ * Δt / Δx

/-- Definitional unfolding of `advectionA`. -/
theorem advectionA_def (U₀ Δx Δt : ℝ) :
    advectionA U₀ Δx Δt = 1 - U₀ * Δt / Δx := by rw [advectionA.eq_1]

/-- Upstream Courant coupling coefficient `c = U₀ Δt / Δx` in the first-order upwind scheme. -/
def advectionC (U₀ Δx Δt : ℝ) : ℝ := U₀ * Δt / Δx

/-- Definitional unfolding of `advectionC`. -/
theorem advectionC_def (U₀ Δx Δt : ℝ) :
    advectionC U₀ Δx Δt = U₀ * Δt / Δx := by rw [advectionC.eq_1]

/-- Conservation of upwind weights: `a + c = 1`. -/
theorem advectionA_add_advectionC (U₀ Δx Δt : ℝ) :
    advectionA U₀ Δx Δt + advectionC U₀ Δx Δt = 1 := by rw [advectionA_def, advectionC_def]; ring

/-- Under `U₀ > 0`, `Δx > 0`, `Δt > 0`, and CFL `U₀ Δt < Δx`, `0 < c < 1`. -/
theorem advectionC_pos_lt_one {U₀ Δx Δt : ℝ} (hU : 0 < U₀) (hΔx : 0 < Δx) (hΔt : 0 < Δt)
    (hcfl : U₀ * Δt < Δx) : 0 < advectionC U₀ Δx Δt ∧ advectionC U₀ Δx Δt < 1 := by
  rw [advectionC_def]; exact ⟨div_pos (mul_pos hU hΔt) hΔx, (div_lt_one hΔx).mpr hcfl⟩

/-- Whenever `0 < c < 1`, `a = 1 - c` also satisfies `0 < a < 1`. -/
theorem advectionA_pos_lt_one_of_advectionC {U₀ Δx Δt : ℝ}
    (hc0 : 0 < advectionC U₀ Δx Δt) (hc1 : advectionC U₀ Δx Δt < 1) :
    0 < advectionA U₀ Δx Δt ∧ advectionA U₀ Δx Δt < 1 := by
  have := advectionA_add_advectionC U₀ Δx Δt; constructor <;> linarith

/-- Paper benchmark values (`U₀ = 2`, `Δx = 1`, `Δt = 0.1`): `a = 0.8` and `c = 0.2`. -/
theorem advection_paper_params : advectionA 2 1 (1 / 10) = 4 / 5 ∧
    advectionC 2 1 (1 / 10) = 1 / 5 := by rw [advectionA_def, advectionC_def]; norm_num

end BurgersPDELinearization

section UpwindShiftChain

/-- `N × N` lower-shift matrix `S` with `S_{i, j} = 1` iff `i = j + 1`. -/
def subdiagonalShift (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `subdiagonalShift`. -/
theorem subdiagonalShift_def (N : ℕ) :
    subdiagonalShift N =
      Matrix.of fun i j : Fin N ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [subdiagonalShift.eq_1]

/-- Entrywise evaluation of `subdiagonalShift`. -/
@[simp] theorem subdiagonalShift_apply (N : ℕ) (i j : Fin N) :
    subdiagonalShift N i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [subdiagonalShift_def, Matrix.of_apply]

/-- Entrywise formula for powers of `subdiagonalShift`. -/
@[simp] theorem subdiagonalShift_pow_apply (N l : ℕ) (i j : Fin N) :
    (subdiagonalShift N ^ l) i j = if (i : ℕ) = (j : ℕ) + l then 1 else 0 := by
  induction l generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ l ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, subdiagonalShift_apply]
    by_cases hj : (j : ℕ) + 1 < N
    · let k₀ : Fin N := ⟨(j : ℕ) + 1, hj⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀, Nat.add_assoc, Nat.add_comm 1 l]
      · intro k _ hk
        have hne : (k : ℕ) ≠ (j : ℕ) + 1 := fun he ↦ hk (Fin.ext he)
        simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ k₀))
    · have hzero : ∀ k : Fin N, (k : ℕ) ≠ (j : ℕ) + 1 := fun k ↦ by omega
      have hlhs : (∑ k : Fin N,
          (if (i : ℕ) = (k : ℕ) + l then (1 : ℝ) else 0) *
            (if (k : ℕ) = (j : ℕ) + 1 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]
      rw [hlhs, ite_eq_right (by omega)]

/-- `subdiagonalShift N ^ l = 0` whenever `N ≤ l`. -/
theorem subdiagonalShift_pow_eq_zero_of_le {N l : ℕ} (hl : N ≤ l) :
    subdiagonalShift N ^ l = 0 := by
  ext i j
  rw [subdiagonalShift_pow_apply, Matrix.zero_apply]
  exact ite_eq_right (by omega)

/-- Propagator matrix `A = a I + c S` of the `N`-cell linearized Burgers upwind chain. -/
def burgersChainProp (N : ℕ) (a c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  a • 1 + c • subdiagonalShift N

/-- Definitional unfolding of `burgersChainProp`. -/
theorem burgersChainProp_def (N : ℕ) (a c : ℝ) :
    burgersChainProp N a c = a • 1 + c • subdiagonalShift N := by
  rw [burgersChainProp.eq_1]

/-- Entrywise formula for `burgersChainProp`. -/
@[simp] theorem burgersChainProp_apply (N : ℕ) (a c : ℝ) (i j : Fin N) :
    burgersChainProp N a c i j =
      (if i = j then a else 0) + (if (i : ℕ) = (j : ℕ) + 1 then c else 0) := by
  simp [burgersChainProp_def, Matrix.one_apply, subdiagonalShift_apply]

/-- Componentwise recurrence `x_{m,k+1} = a x_{m,k} + c x_{m-1,k} + ε_{m,k}`. -/
theorem burgersChainProp_mulVec_apply (N : ℕ) (a c : ℝ) (x ε : Fin N → ℝ) (m : Fin N) :
    (burgersChainProp N a c *ᵥ x + ε) m =
      a * x m + (if hm : 0 < (m : ℕ) then c * x ⟨(m : ℕ) - 1, by omega⟩ else 0) + ε m := by
  rw [Pi.add_apply, Matrix.mulVec, dotProduct]; simp_rw [burgersChainProp_apply, add_mul]
  rw [Finset.sum_add_distrib, show (∑ j : Fin N, (if m = j then a else 0) * x j) = a * x m by
    rw [Finset.sum_eq_single m] <;> [simp; (intro j _ hj; simp [hj.symm]); simp]]
  congr 2; split_ifs with hm
  · let p : Fin N := ⟨(m : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single p] <;> [simp [show (m : ℕ) = p.1 + 1 by dsimp [p]; omega];
      (intro j _ hj; simp [show (m : ℕ) ≠ (j : ℕ) + 1 from fun he ↦
        hj (Fin.ext (by dsimp [p]; omega))]);
      (intro hm0; exact False.elim (hm0 (Finset.mem_univ p)))]
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show (m : ℕ) ≠ (j : ℕ) + 1 by omega]

/-- Binomial propagator expansion: for `N ≥ 1`,
`A ^ h = ∑ l = 0..min(h, N - 1), binom(h, l) a^{h - l} c^l S^l`. -/
theorem burgersChainProp_pow_eq_sum {N : ℕ} (hN : 1 ≤ N) (a c : ℝ) (h : ℕ) :
    burgersChainProp N a c ^ h = ∑ l ∈ Finset.range (min h (N - 1) + 1),
      ((Nat.choose h l : ℝ) * a ^ (h - l) * c ^ l) • subdiagonalShift N ^ l := by
  have hcomm : Commute (c • subdiagonalShift N) (a • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
    ((Commute.one_right _).smul_left c).smul_right a
  rw [burgersChainProp_def, add_comm, hcomm.add_pow h]
  have hterm : ∀ l : ℕ,
      (c • subdiagonalShift N) ^ l * (a • (1 : Matrix (Fin N) (Fin N) ℝ)) ^ (h - l) *
        (Nat.choose h l : Matrix (Fin N) (Fin N) ℝ) =
      ((Nat.choose h l : ℝ) * a ^ (h - l) * c ^ l) • subdiagonalShift N ^ l := fun l ↦ by
    rw [smul_pow, smul_pow, one_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.natCast_apply, Nat.cast_ite,
      Nat.cast_zero, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single j] <;> [(simp; ring); (intro k _ hk; simp [hk]); simp]
  simp_rw [hterm]; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left h (N - 1))))
    fun l hl hln ↦ by
      simp only [Finset.mem_range, not_lt] at hl hln
      rw [subdiagonalShift_pow_eq_zero_of_le (by omega), smul_zero]

/-- Above the diagonal (`i < j`), all powers `(A ^ h)_{i, j}` vanish identically. -/
theorem burgersChainProp_pow_entry_lt (N : ℕ) (a c : ℝ) (h : ℕ) {i j : Fin N} (hij : i < j) :
    (burgersChainProp N a c ^ h) i j = 0 := by
  rw [burgersChainProp_pow_eq_sum (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, subdiagonalShift_pow_apply]
  exact Finset.sum_eq_zero fun l _ ↦ by
    have : (i : ℕ) < (j : ℕ) := hij; simp [show (i : ℕ) ≠ (j : ℕ) + l by omega]

/-- Exact entry formula on and below the diagonal (`j ≤ i`):
`(A ^ h)_{i, j} = binom(h, i - j) a^{h - (i - j)} c^{i - j}` for `i - j ≤ h`, else `0`. -/
theorem burgersChainProp_pow_entry (N : ℕ) (a c : ℝ) (h : ℕ) {i j : Fin N} (hji : j ≤ i) :
    (burgersChainProp N a c ^ h) i j = if (i : ℕ) - (j : ℕ) ≤ h then
      (Nat.choose h ((i : ℕ) - (j : ℕ)) : ℝ) * a ^ (h - ((i : ℕ) - (j : ℕ))) *
        c ^ ((i : ℕ) - (j : ℕ)) else 0 := by
  rw [burgersChainProp_pow_eq_sum (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, subdiagonalShift_pow_apply]
  let d : ℕ := (i : ℕ) - (j : ℕ); have : (j : ℕ) ≤ (i : ℕ) := hji
  by_cases hdh : d ≤ h
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hdh hn, Finset.sum_eq_single d] <;>
      [simp [show (i : ℕ) = (j : ℕ) + d by omega];
      (intro l _ hl; simp [show (i : ℕ) ≠ (j : ℕ) + l by omega]);
      (intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (le_min hdh (by omega))))))]
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hdh]
    exact Finset.sum_eq_zero fun l hl ↦ by
      have := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans (min_le_left h (N - 1))
      simp [show (i : ℕ) ≠ (j : ℕ) + l by omega]

/-- Impulse response weight `g_h = binom(h, d) a^{h - d} c^d` across `d` cells at horizon `h`. -/
def chainImpulse (a c : ℝ) (d h : ℕ) : ℝ := (Nat.choose h d : ℝ) * a ^ (h - d) * c ^ d

/-- Definitional unfolding of `chainImpulse`. -/
theorem chainImpulse_def (a c : ℝ) (d h : ℕ) :
    chainImpulse a c d h = (Nat.choose h d : ℝ) * a ^ (h - d) * c ^ d := by rw [chainImpulse.eq_1]

/-- For `h < d`, `chainImpulse = 0`. -/
theorem chainImpulse_eq_zero_of_lt (a c : ℝ) {d h : ℕ} (hh : h < d) :
    chainImpulse a c d h = 0 := by rw [chainImpulse_def, Nat.choose_eq_zero_of_lt hh]; simp

/-- Positivity of `chainImpulse a c d h` when `0 < a`, `0 < c`, and `d ≤ h`. -/
theorem chainImpulse_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {d h : ℕ} (hd : d ≤ h) :
    0 < chainImpulse a c d h := by
  rw [chainImpulse_def]
  have : (0 : ℝ) < (Nat.choose h d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd); positivity

/-- Propagator entry `[A ^ h]_{d, 0}` from upstream source `0` to cell `d` (`d < N`). -/
theorem burgersChainProp_pow_entry_zero {N d : ℕ} (hd : d < N) (a c : ℝ) (h : ℕ) :
    (burgersChainProp N a c ^ h) ⟨d, hd⟩ ⟨0, Nat.zero_lt_of_lt hd⟩ =
      if d ≤ h then chainImpulse a c d h else 0 := by
  rw [burgersChainProp_pow_entry N a c h (Nat.zero_le d)]; simp [chainImpulse_def]

/-- Exact cell-1-to-cell-4 entry (`d = 3`, `0`-indexed `(3, 0)`) for `N ≥ 4` and `h ≥ 3`. -/
theorem burgersChainProp_pow_entry_three {N : ℕ} (hN : 4 ≤ N) (a c : ℝ) {h : ℕ} (hh : 3 ≤ h) :
    (burgersChainProp N a c ^ h) ⟨3, by omega⟩ ⟨0, by omega⟩ =
      (Nat.choose h 3 : ℝ) * a ^ (h - 3) * c ^ 3 := by
  rw [burgersChainProp_pow_entry_zero (by omega) a c h,
    ite_eq_left_iff.mpr (fun hn ↦ absurd hh hn), chainImpulse_def]

end UpwindShiftChain

section TravelTimePeakAndContinuumLimit

/-- Ratio recurrence `g_{h+1} = a * ((h + 1) / (h + 1 - d)) * g_h` for `d ≤ h`. -/
theorem chainImpulse_succ (a c : ℝ) {d h : ℕ} (hd : d ≤ h) :
    chainImpulse a c d (h + 1) =
      a * ((h + 1 : ℝ) / ((h + 1 - d : ℕ) : ℝ)) * chainImpulse a c d h := by
  rw [chainImpulse_def, chainImpulse_def]
  have hcomb : (h + 1 - d) * Nat.choose (h + 1) d = (h + 1) * Nat.choose h d := by
    refine Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos d) (Nat.factorial_pos (h - d))) ?_
    have hsub : (h + 1 - d) * (h - d).factorial = (h + 1 - d).factorial := by
      rw [show h + 1 - d = (h - d) + 1 by omega, Nat.factorial_succ]
    rw [show (h + 1 - d) * (h + 1).choose d * (d.factorial * (h - d).factorial) =
        (h + 1).choose d * d.factorial * ((h + 1 - d) * (h - d).factorial) by ring, hsub,
      Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hd), Nat.factorial_succ,
      ← Nat.choose_mul_factorial_mul_factorial hd]; ring
  have hne : ((h + 1 - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : h + 1 - d ≠ 0)
  rw [show (Nat.choose (h + 1) d : ℝ) = ((h + 1 : ℝ) / ((h + 1 - d : ℕ) : ℝ)) *
      (Nat.choose h d : ℝ) by field_simp [hne]; rw [mul_comm]; exact_mod_cast hcomb,
    show h + 1 - d = (h - d) + 1 by omega, pow_succ']; ring

private lemma chainImpulse_step_sign (a c : ℝ) {d h : ℕ} (hd : d ≤ h) :
    chainImpulse a c d (h + 1) - chainImpulse a c d h =
      chainImpulse a c d h * ((d : ℝ) - (1 - a) * (h + 1 : ℝ)) / ((h + 1 - d : ℕ) : ℝ) := by
  rw [chainImpulse_succ a c hd]
  have hne : ((h + 1 - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : h + 1 - d ≠ 0)
  field_simp [hne]; rw [Nat.cast_sub (Nat.le_succ_of_le hd)]; push_cast; ring

private lemma chainImpulse_le_succ_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {d h : ℕ}
    (hd : d ≤ h) :
    chainImpulse a c d h ≤ chainImpulse a c d (h + 1) ↔ (1 - a) * (h + 1 : ℝ) ≤ d := by
  rw [← sub_nonneg, chainImpulse_step_sign a c hd, mul_div_right_comm, mul_nonneg_iff_of_pos_left
    (div_pos (chainImpulse_pos ha hc hd) (Nat.cast_pos.mpr (by omega))), sub_nonneg]

private lemma chainImpulse_succ_le_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {d h : ℕ}
    (hd : d ≤ h) :
    chainImpulse a c d (h + 1) ≤ chainImpulse a c d h ↔ (d : ℝ) ≤ (1 - a) * (h + 1 : ℝ) := by
  rw [← sub_nonpos, chainImpulse_step_sign a c hd, mul_div_right_comm, ← neg_nonneg, ← mul_neg,
    mul_nonneg_iff_of_pos_left (div_pos (chainImpulse_pos ha hc hd)
      (Nat.cast_pos.mpr (by omega))), neg_nonneg, sub_nonpos]

private lemma chainImpulse_mono_on {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {d h₁ h₂ : ℕ}
    (hd : d ≤ h₁) (h12 : h₁ ≤ h₂) (hpk : (1 - a) * (h₂ : ℝ) ≤ d) :
    chainImpulse a c d h₁ ≤ chainImpulse a c d h₂ := by
  induction h₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hpk' : (1 - a) * ((k : ℝ) + 1) ≤ d := by push_cast at hpk; exact hpk
    exact (ih (by rcases le_or_gt 1 a with _ | _ <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) k])).trans
      ((chainImpulse_le_succ_iff ha hc (hd.trans hk)).mpr hpk')

private lemma chainImpulse_anti_on {a c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 < c)
    {d h₁ h₂ : ℕ} (hd : d ≤ h₁) (h12 : h₁ ≤ h₂) (hpk : (d : ℝ) ≤ (1 - a) * (h₁ + 1 : ℝ)) :
    chainImpulse a c d h₂ ≤ chainImpulse a c d h₁ := by
  induction h₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact ((chainImpulse_succ_le_iff ha hc (hd.trans hk)).mpr (hpk.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hk) (by linarith)))).trans ih

/-- Equal discrete maxima at `h = 14` and `h = 15` for `a = 0.8`, `c = 0.2`, `d = 3`. -/
theorem chainImpulse_fourFifths_14_eq_15 :
    chainImpulse (4 / 5) (1 / 5) 3 14 = chainImpulse (4 / 5) (1 / 5) 3 15 := by
  rw [chainImpulse_succ (4 / 5) (1 / 5) (by omega : 3 ≤ 14)]; norm_num

/-- Strict unimodality: every `h ∉ {14, 15}` achieves strictly less response than `h = 15`. -/
theorem chainImpulse_fourFifths_lt_15 {h : ℕ} (h14 : h ≠ 14) (h15 : h ≠ 15) :
    chainImpulse (4 / 5) (1 / 5) 3 h < chainImpulse (4 / 5) (1 / 5) 3 15 := by
  by_cases h3 : h < 3
  · rw [chainImpulse_eq_zero_of_lt (4 / 5) (1 / 5) h3]
    exact chainImpulse_pos (a := 4 / 5) (c := 1 / 5) (by norm_num) (by norm_num) (by omega)
  · push Not at h3; by_cases hlt14 : h < 14
    · rw [← chainImpulse_fourFifths_14_eq_15]
      have h13 : chainImpulse (4 / 5) (1 / 5) 3 13 < chainImpulse (4 / 5) (1 / 5) 3 14 := by
        rw [chainImpulse_succ (4 / 5) (1 / 5) (by omega : 3 ≤ 13)]; norm_num
        linarith [chainImpulse_pos (a := 4 / 5) (c := 1 / 5)
          (by norm_num) (by norm_num) (by omega : 3 ≤ 13)]
      exact (chainImpulse_mono_on (a := 4 / 5) (c := 1 / 5) (by norm_num) (by norm_num) h3
        (by omega) (by norm_num)).trans_lt h13
    · have hstep : chainImpulse (4 / 5) (1 / 5) 3 16 < chainImpulse (4 / 5) (1 / 5) 3 15 := by
        rw [chainImpulse_succ (4 / 5) (1 / 5) (by omega : 3 ≤ 15)]; norm_num
        linarith [chainImpulse_pos (a := 4 / 5) (c := 1 / 5)
          (by norm_num) (by norm_num) (by omega : 3 ≤ 15)]
      exact (chainImpulse_anti_on (a := 4 / 5) (c := 1 / 5) (by norm_num) (by norm_num)
        (by norm_num) (d := 3) (h₁ := 16) (h₂ := h) (by omega) (by omega) (by norm_num)).trans_lt
        hstep

/-- Global discrete maximum of `chainImpulse (4/5) (1/5) 3` at `h = 15` (and `h = 14`). -/
theorem chainImpulse_fourFifths_le_15 (h : ℕ) :
    chainImpulse (4 / 5) (1 / 5) 3 h ≤ chainImpulse (4 / 5) (1 / 5) 3 15 := by
  by_cases h14 : h = 14
  · rw [h14, chainImpulse_fourFifths_14_eq_15]
  · by_cases h15 : h = 15 <;> [rw [h15]; exact (chainImpulse_fourFifths_lt_15 h14 h15).le]

/-- Peak horizon `h = 15` matches travel time `d Δx / U₀ = 1.5` (`U₀=2, Δx=1, Δt=0.1`). -/
theorem travelTime_peak_main : (15 : ℝ) * (1 / 10 : ℝ) = (3 : ℝ) * 1 / 2 := by norm_num

/-- Every discrete maximizer `h_star` of `chainImpulse (1 - c) c d` (`0 < c < 1`, `1 ≤ d`)
satisfies `d / c - 1 ≤ h_star ≤ d / c`. -/
theorem chainImpulse_maximizer_bounds {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {d : ℕ} (hd : 1 ≤ d)
    {h_star : ℕ} (hmax : ∀ h : ℕ, chainImpulse (1 - c) c d h ≤ chainImpulse (1 - c) c d h_star) :
    (d : ℝ) / c - 1 ≤ (h_star : ℝ) ∧ (h_star : ℝ) ≤ (d : ℝ) / c := by
  have ha : 0 < 1 - c := by linarith
  have hd_le_star : d ≤ h_star := by
    by_contra hlt; push Not at hlt
    exact lt_irrefl 0 (by simpa [chainImpulse_eq_zero_of_lt (1 - c) c hlt] using
      (chainImpulse_pos ha hc0 le_rfl).trans_le (hmax d))
  have hlow := (chainImpulse_succ_le_iff ha hc0 hd_le_star).mp (hmax (h_star + 1))
  refine ⟨by rw [sub_le_iff_le_add, div_le_iff₀ hc0]; linarith, ?_⟩
  by_cases heq : h_star = d
  · rw [heq, le_div_iff₀ hc0]; have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; nlinarith
  · have hsucc : h_star - 1 + 1 = h_star := by omega
    have hup := (chainImpulse_le_succ_iff ha hc0 (by omega : d ≤ h_star - 1)).mp
      (hsucc ▸ hmax (h_star - 1))
    rw [show ((h_star - 1 : ℕ) : ℝ) + 1 = (h_star : ℝ) by exact_mod_cast hsucc] at hup
    rw [le_div_iff₀ hc0]; linarith

/-- Explicit discrete maximizer `h_star = ⌊d / c⌋` of `chainImpulse (1 - c) c d` (`0 < c < 1`). -/
theorem exists_chainImpulse_maximizer {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {d : ℕ} (hd : 1 ≤ d) :
    ∃ h_star : ℕ, ∀ h : ℕ, chainImpulse (1 - c) c d h ≤ chainImpulse (1 - c) c d h_star := by
  let h_star : ℕ := Nat.floor ((d : ℝ) / c); have ha : 0 < 1 - c := by linarith
  have hd_le_star : d ≤ h_star := Nat.le_floor ((lt_div_iff₀ hc0).mpr
    (by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; nlinarith)).le
  have h1 : (h_star : ℝ) ≤ (d : ℝ) / c := Nat.floor_le (div_nonneg (Nat.cast_nonneg d) hc0.le)
  have h2 : (d : ℝ) / c < (h_star : ℝ) + 1 := Nat.lt_floor_add_one ((d : ℝ) / c)
  refine ⟨h_star, fun h ↦ ?_⟩; by_cases hh_d : h < d
  · rw [chainImpulse_eq_zero_of_lt (1 - c) c hh_d]; exact (chainImpulse_pos ha hc0 hd_le_star).le
  · push Not at hh_d; rcases le_total h h_star with hle | hge
    · exact chainImpulse_mono_on ha hc0 hh_d hle (by nlinarith [(le_div_iff₀ hc0).mp h1])
    · exact chainImpulse_anti_on ha (by linarith) hc0 hd_le_star hge
        (by nlinarith [(div_lt_iff₀ hc0).mp h2])

/-- Continuum travel-time convergence: for `U₀ > 0`, `Δx > 0`, `d ≥ 1`, any family of discrete
maximizers `h_star(Δt)` satisfies `h_star(Δt) * Δt → d * Δx / U₀` as `Δt → 0⁺`. -/
theorem tendsto_chainImpulse_maximizer_mul_dt {U₀ Δx : ℝ} (hU : 0 < U₀) (hΔx : 0 < Δx)
    {d : ℕ} (hd : 1 ≤ d) (h_star : ℝ → ℕ)
    (hmax : ∀ᶠ Δt in 𝓝[>] 0, ∀ h : ℕ,
      chainImpulse (advectionA U₀ Δx Δt) (advectionC U₀ Δx Δt) d h ≤
        chainImpulse (advectionA U₀ Δx Δt) (advectionC U₀ Δx Δt) d (h_star Δt)) :
    Tendsto (fun Δt : ℝ ↦ (h_star Δt : ℝ) * Δt) (𝓝[>] 0) (𝓝 ((d : ℝ) * Δx / U₀)) := by
  have hbounds : ∀ᶠ Δt in 𝓝[>] (0 : ℝ), (d : ℝ) * Δx / U₀ - Δt ≤ (h_star Δt : ℝ) * Δt ∧
      (h_star Δt : ℝ) * Δt ≤ (d : ℝ) * Δx / U₀ := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hΔx hU)), hmax] with Δt hpos hlt hmax_t
    obtain ⟨hc0, hc1⟩ := advectionC_pos_lt_one hU hΔx hpos ((lt_div_iff₀' hU).mp hlt)
    obtain ⟨hlo, hhi⟩ := chainImpulse_maximizer_bounds hc0 hc1 hd
      (by simpa [advectionA_def, advectionC_def] using hmax_t)
    rw [advectionC_def] at hlo hhi
    have hmul : (d : ℝ) / (U₀ * Δt / Δx) * Δt = (d : ℝ) * Δx / U₀ := by
      field_simp [hU.ne', hpos.ne']
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hlo hpos.le],
      by linarith [mul_le_mul_of_nonneg_right hhi hpos.le]⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_const_nhds.sub
    (continuousWithinAt_id : ContinuousWithinAt (fun x : ℝ ↦ x) _ 0)))
    tendsto_const_nhds (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end TravelTimePeakAndContinuumLimit

section LyapunovAndFiniteHorizonCausality

private lemma tendsto_choose_mul_pow_zero {a : ℝ} (ha : |a| < 1) (l : ℕ) :
    Tendsto (fun h : ℕ ↦ (Nat.choose h l : ℝ) * a ^ (h - l)) atTop (𝓝 0) := by
  by_cases ha0 : a = 0
  · subst ha0; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (l + 1)] with h hh; rw [zero_pow (by omega), mul_zero]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha0
    refine squeeze_zero_norm' ?_ (by simpa using (((isLittleO_pow_const_const_pow_of_one_lt l
      ((one_lt_inv₀ ha_pos).mpr ha)).tendsto_div_nhds_zero).congr fun h ↦ by
        rw [inv_pow, div_inv_eq_mul]).const_mul (|a|⁻¹ ^ l))
    filter_upwards [eventually_ge_atTop l] with h hh
    have hch : (Nat.choose h l : ℝ) ≤ (h : ℝ) ^ l := by
      exact_mod_cast ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos l)).trans
        (Nat.descFactorial_eq_factorial_mul_choose h l).symm.le).trans
        (Nat.descFactorial_le_pow h l)
    have hpow : |a| ^ (h - l) = |a|⁻¹ ^ l * |a| ^ h := by
      rw [← Nat.add_sub_cancel' hh, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha_pos.ne',
        one_pow, one_mul]; simp [Nat.add_sub_cancel' hh]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, hpow]
    simpa only [mul_left_comm, inv_pow] using mul_le_mul_of_nonneg_right hch
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr (abs_nonneg a)) l) (pow_nonneg (abs_nonneg a) h))

/-- Whenever `|a| < 1`, `burgersChainProp N a c` is Schur stable for every `N` and `c`. -/
theorem isSchurStable_burgersChainProp (N : ℕ) {a : ℝ} (ha : |a| < 1) (c : ℝ) :
    (burgersChainProp N a c).IsSchurStable := by
  by_cases hN : N = 0
  · subst hN; exact isSchurStable_of_isEmpty (burgersChainProp 0 a c)
  · rw [isSchurStable_iff]
    have hsum : ∀ s : Finset ℕ, Tendsto (fun h : ℕ ↦ ∑ l ∈ s,
        ((Nat.choose h l : ℝ) * a ^ (h - l) * c ^ l) •
          subdiagonalShift N ^ l) atTop (𝓝 0) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih => simpa [Finset.sum_insert hk] using
          (((tendsto_choose_mul_pow_zero ha k).mul_const (c ^ k)).smul_const
            (subdiagonalShift N ^ k)).add ih
    refine (hsum (Finset.range N)).congr' ?_
    filter_upwards [eventually_ge_atTop (N - 1)] with h hh
    rw [burgersChainProp_pow_eq_sum (Nat.one_le_iff_ne_zero.mpr hN) a c h,
      show min h (N - 1) + 1 = N by omega]

/-- Upstream-dominated diagonal innovation covariance `Q = diag(10, 1, ..., 1)`. -/
def burgersNoiseCov (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ if i.1 = 0 then 10 else 1

/-- Definitional unfolding of `burgersNoiseCov`. -/
theorem burgersNoiseCov_def (N : ℕ) : burgersNoiseCov N =
    Matrix.diagonal fun i : Fin N ↦ if i.1 = 0 then 10 else 1 := by rw [burgersNoiseCov.eq_1]

/-- Entrywise evaluation of `burgersNoiseCov`. -/
@[simp] theorem burgersNoiseCov_apply (N : ℕ) (i j : Fin N) :
    burgersNoiseCov N i j = if i = j then (if i.1 = 0 then 10 else 1) else 0 := by
  simp [burgersNoiseCov_def, Matrix.diagonal_apply]

/-- `burgersNoiseCov N` is strictly positive definite for all `N`. -/
theorem burgersNoiseCov_posDef (N : ℕ) : (burgersNoiseCov N).PosDef := by
  rw [burgersNoiseCov_def]; exact Matrix.PosDef.diagonal fun i ↦ by split_ifs <;> norm_num

/-- Stationary Lyapunov covariance `covX = steinSeries Aᵀ Q` of the Burgers chain. -/
def burgersStatCov (N : ℕ) (a c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.steinSeries (burgersChainProp N a c)ᵀ (burgersNoiseCov N)

/-- Definitional unfolding of `burgersStatCov`. -/
theorem burgersStatCov_def (N : ℕ) (a c : ℝ) : burgersStatCov N a c =
    Matrix.steinSeries (burgersChainProp N a c)ᵀ (burgersNoiseCov N) := by
  rw [burgersStatCov.eq_1]

/-- When `|a| < 1`, `burgersStatCov N a c` is positive definite. -/
theorem burgersStatCov_posDef (N : ℕ) {a : ℝ} (ha : |a| < 1) (c : ℝ) :
    (burgersStatCov N a c).PosDef := by
  rw [burgersStatCov_def]
  exact (isSchurStable_burgersChainProp N ha c).transpose.posDef_steinSeries
    (burgersNoiseCov_posDef N)

/-- `burgersStatCov N a c` solves the discrete Lyapunov equation `covX = A covX Aᵀ + Q`. -/
theorem burgersStatCov_eq_lyapunov (N : ℕ) {a : ℝ} (ha : |a| < 1) (c : ℝ) :
    burgersStatCov N a c = burgersChainProp N a c * burgersStatCov N a c *
      (burgersChainProp N a c)ᵀ + burgersNoiseCov N := by
  have h := (isSchurStable_burgersChainProp N ha c).transpose.steinLinearMap_steinSeries
    (burgersNoiseCov N)
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at h
  rw [burgersStatCov_def]; exact eq_add_of_sub_eq' h

/-- Uniqueness of the stationary Burgers chain covariance solving `covX = A covX Aᵀ + Q`. -/
theorem burgersStatCov_unique {N : ℕ} {a : ℝ} (ha : |a| < 1) (c : ℝ)
    {covX : Matrix (Fin N) (Fin N) ℝ} (hlyap : covX = burgersChainProp N a c * covX *
      (burgersChainProp N a c)ᵀ + burgersNoiseCov N) : covX = burgersStatCov N a c := by
  rw [burgersStatCov_def]
  refine (isSchurStable_burgersChainProp N ha c).transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]; exact sub_eq_of_eq_add' hlyap

/-- Stationary VAR(1) processes driven by `burgersChainProp N a c` (`|a| < 1`) and
`burgersNoiseCov N` attain covariance `burgersStatCov N a c`. -/
theorem var1_burgers_covMatrix_eq_burgersStatCov {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {N : ℕ}
    {a : ℝ} (ha : |a| < 1) (c : ℝ) {X_cur X_next ε : Ω → EuclideanSpace ℝ (Fin N)}
    (hX : MeasureTheory.MemLp X_cur 2 P) (hε : MeasureTheory.MemLp ε 2 P)
    (hrec : ∀ᵐ ω ∂P, X_next ω = (burgersChainProp N a c).toEuclideanLin (X_cur ω) + ε ω)
    (huncorr : ∀ i j : Fin N, cov[fun ω ↦ X_cur ω i, fun ω ↦ ε ω j; P] = 0)
    (hstat : TauCeti.covMatrix (P.map X_next) = TauCeti.covMatrix (P.map X_cur))
    (hnoise : TauCeti.covMatrix (P.map ε) = burgersNoiseCov N) :
    TauCeti.covMatrix (P.map X_cur) = burgersStatCov N a c := by
  rw [var1_stationary_covMatrix_eq_steinSeries (isSchurStable_burgersChainProp N ha c)
    hX hε hrec huncorr hstat, hnoise, burgersStatCov_def]

/-- Partition equivalence isolating source index `j₀ : Fin N` from `z = {k : Fin N // k ≠ j₀}`. -/
def chainPartitionEquiv (N : ℕ) (j₀ : Fin N) : Fin 1 ⊕ {k : Fin N // k ≠ j₀} ≃ Fin N where
  toFun | Sum.inl _ => j₀ | Sum.inr k => k.1
  invFun i := if hi : i = j₀ then Sum.inl 0 else Sum.inr ⟨i, hi⟩
  left_inv := fun
    | Sum.inl i => by obtain rfl : i = 0 := Subsingleton.elim i 0; simp
    | Sum.inr k => by simp [k.2]
  right_inv i := by by_cases hi : i = j₀ <;> simp [hi]

/-- Conditional variance `covX_{j₀ | z}` of scalar source `j₀` given `z = {k // k ≠ j₀}`. -/
def condSourceVar {N : ℕ} (covX : Matrix (Fin N) (Fin N) ℝ) (j₀ : Fin N) : ℝ :=
  ((covX.submatrix (chainPartitionEquiv N j₀) (chainPartitionEquiv N j₀)).gaussianCondCov) 0 0

/-- Definitional unfolding of `condSourceVar`. -/
theorem condSourceVar_def {N : ℕ} (covX : Matrix (Fin N) (Fin N) ℝ) (j₀ : Fin N) :
    condSourceVar covX j₀ = ((covX.submatrix (chainPartitionEquiv N j₀)
      (chainPartitionEquiv N j₀)).gaussianCondCov) 0 0 := by rw [condSourceVar.eq_1]

/-- Explicit Schur-complement formula for `condSourceVar` when `covX` is positive definite. -/
theorem condSourceVar_of_posDef {N : ℕ} {covX : Matrix (Fin N) (Fin N) ℝ} (hcovX : covX.PosDef)
    (j₀ : Fin N) : condSourceVar covX j₀ = covX j₀ j₀ -
      ((covX.submatrix (fun _ : Fin 1 ↦ j₀) (Subtype.val : {k // k ≠ j₀} → Fin N)) *
        (covX.submatrix (Subtype.val : {k // k ≠ j₀} → Fin N)
          (Subtype.val : {k // k ≠ j₀} → Fin N))⁻¹ *
        (covX.submatrix (Subtype.val : {k // k ≠ j₀} → Fin N) (fun _ : Fin 1 ↦ j₀))) 0 0 := by
  let e := chainPartitionEquiv N j₀
  rw [condSourceVar_def, Matrix.gaussianCondCov_of_posDef
      ((hcovX.submatrix e.injective).submatrix Sum.inr_injective), Matrix.sub_apply,
    show (covX.submatrix e e).submatrix Sum.inl Sum.inl 0 0 = covX j₀ j₀ by simp [e,
      chainPartitionEquiv],
    show (covX.submatrix e e).submatrix Sum.inl Sum.inr = covX.submatrix (fun _ : Fin 1 ↦ j₀)
      (Subtype.val : {k // k ≠ j₀} → Fin N) by ext i k; simp [e, chainPartitionEquiv],
    show (covX.submatrix e e).submatrix Sum.inr Sum.inl = covX.submatrix (Subtype.val :
      {k // k ≠ j₀} → Fin N) (fun _ : Fin 1 ↦ j₀) by ext k i; simp [e, chainPartitionEquiv],
    show (covX.submatrix e e).submatrix Sum.inr Sum.inr = covX.submatrix (Subtype.val :
      {k // k ≠ j₀} → Fin N) (Subtype.val : {k // k ≠ j₀} → Fin N) by ext k₁ k₂; simp [e,
      chainPartitionEquiv]]

/-- Positivity of `condSourceVar` whenever `covX.PosDef`. -/
theorem condSourceVar_pos {N : ℕ} {covX : Matrix (Fin N) (Fin N) ℝ} (hcovX : covX.PosDef)
    (j₀ : Fin N) : 0 < condSourceVar covX j₀ := by
  rw [condSourceVar_def]
  exact (hcovX.submatrix (chainPartitionEquiv N j₀).injective).gaussianCondCov.diag_pos

/-- `condSourceVar covX j₀ ≤ covX j₀ j₀` whenever `covX.PosDef`. -/
theorem condSourceVar_le_diag {N : ℕ} {covX : Matrix (Fin N) (Fin N) ℝ} (hcovX : covX.PosDef)
    (j₀ : Fin N) : condSourceVar covX j₀ ≤ covX j₀ j₀ := by
  rw [condSourceVar_of_posDef hcovX j₀]; let idx : {k // k ≠ j₀} → Fin N := Subtype.val
  have hB : covX.submatrix idx (fun _ : Fin 1 ↦ j₀) =
      (covX.submatrix (fun _ : Fin 1 ↦ j₀) idx)ᵀ := by
    ext k i; simpa [idx] using hcovX.isHermitian.apply j₀ k.1
  have hpsd : Matrix.PosSemidef ((covX.submatrix (fun _ : Fin 1 ↦ j₀) idx) *
      (covX.submatrix idx idx)⁻¹ * (covX.submatrix idx (fun _ : Fin 1 ↦ j₀))) := by
    rw [hB]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hcovX.submatrix Subtype.val_injective).posSemidef.inv.mul_mul_conjTranspose_same
        (covX.submatrix (fun _ : Fin 1 ↦ j₀) idx)
  linarith [hpsd.diag_nonneg (i := 0)]

/-- Three-partition equivalence: conditioning on `z = {k // k ≠ j₀}` equals conditioning on
`{i₀} ⊕ {k // k ≠ j₀ ∧ k ≠ i₀}`. -/
theorem condSourceVar_eq_threePartition {N : ℕ} {covX : Matrix (Fin N) (Fin N) ℝ}
    (hcovX : covX.PosDef) {j₀ i₀ : Fin N} (hji : j₀ ≠ i₀) :
    let e₃ : Fin 1 ⊕ (Fin 1 ⊕ {k : Fin N // k ≠ j₀ ∧ k ≠ i₀}) ≃ Fin N :=
      { toFun := fun | Sum.inl _ => j₀ | Sum.inr (Sum.inl _) => i₀ | Sum.inr (Sum.inr k) => k.1
        invFun := fun i ↦ if h1 : i = j₀ then Sum.inl 0
          else if h2 : i = i₀ then Sum.inr (Sum.inl 0) else Sum.inr (Sum.inr ⟨i, h1, h2⟩)
        left_inv := fun
          | Sum.inl i => by rw [Subsingleton.elim i 0]; simp
          | Sum.inr (Sum.inl i) => by rw [Subsingleton.elim i 0]; simp [hji.symm]
          | Sum.inr (Sum.inr k) => by simp [k.2.1, k.2.2]
        right_inv := fun i ↦ by by_cases h1 : i = j₀ <;>
          [simp [h1]; (by_cases h2 : i = i₀ <;> simp [h1, h2, hji.symm])] }
    condSourceVar covX j₀ = ((covX.submatrix e₃ e₃).gaussianCondCov) 0 0 := by
  intro e₃; let e := chainPartitionEquiv N j₀
  let σ : Fin 1 ⊕ {k : Fin N // k ≠ j₀ ∧ k ≠ i₀} ≃ {k : Fin N // k ≠ j₀} :=
    { toFun := fun | Sum.inl _ => ⟨i₀, hji.symm⟩ | Sum.inr k => ⟨k.1, k.2.1⟩
      invFun := fun k ↦ if hk : k.1 = i₀ then Sum.inl 0 else Sum.inr ⟨k.1, k.2, hk⟩
      left_inv := fun
        | Sum.inl i => by rw [Subsingleton.elim i 0]; simp
        | Sum.inr k => by simp [k.2.2]
      right_inv := fun k ↦ by by_cases hk : k.1 = i₀ <;> simp [hk, Subtype.ext_iff] }
  rw [condSourceVar_def, Matrix.gaussianCondCov_of_posDef ((hcovX.submatrix
      e.injective).submatrix Sum.inr_injective), Matrix.gaussianCondCov_of_posDef
      ((hcovX.submatrix e₃.injective).submatrix Sum.inr_injective), Matrix.sub_apply,
    Matrix.sub_apply, show (covX.submatrix e e).submatrix Sum.inl Sum.inl 0 0 =
      (covX.submatrix e₃ e₃).submatrix Sum.inl Sum.inl 0 0 by simp [e, e₃, chainPartitionEquiv],
    show (covX.submatrix e₃ e₃).submatrix Sum.inl Sum.inr = ((covX.submatrix e e).submatrix
      Sum.inl Sum.inr).submatrix id σ by
      ext i k; cases k <;> simp [e, e₃, σ, chainPartitionEquiv],
    show (covX.submatrix e₃ e₃).submatrix Sum.inr Sum.inl = ((covX.submatrix e e).submatrix
      Sum.inr Sum.inl).submatrix σ id by
      ext k i; cases k <;> simp [e, e₃, σ, chainPartitionEquiv],
    show (covX.submatrix e₃ e₃).submatrix Sum.inr Sum.inr = ((covX.submatrix e e).submatrix
      Sum.inr Sum.inr).submatrix σ σ by
      ext k₁ k₂; cases k₁ <;> cases k₂ <;> simp [e, e₃, σ, chainPartitionEquiv],
    Matrix.inv_submatrix_equiv]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]; congr 1
  exact (Fintype.sum_equiv σ _ _ fun _ ↦ by
    congr 1; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm

/-- Finite-horizon LOCA response
`F^{op}_{j₀ → i₀}(h) = [A^h]_{i₀, j₀}² covX_{j₀, j₀} / Q_{i₀, i₀}`. -/
def finiteHorizonLoca {N : ℕ} (A covX Q : Matrix (Fin N) (Fin N) ℝ) (i₀ j₀ : Fin N) (h : ℕ) :
    ℝ := scalarLoca ((A ^ h) i₀ j₀) (covX j₀ j₀) (Q i₀ i₀)

/-- Definitional unfolding of `finiteHorizonLoca`. -/
theorem finiteHorizonLoca_def {N : ℕ} (A covX Q : Matrix (Fin N) (Fin N) ℝ) (i₀ j₀ : Fin N)
    (h : ℕ) : finiteHorizonLoca A covX Q i₀ j₀ h =
      ((A ^ h) i₀ j₀) ^ 2 * covX j₀ j₀ / Q i₀ i₀ := by rw [finiteHorizonLoca.eq_1, scalarLoca_def]

/-- Finite-horizon 3-partition Granger statistic
`F^{GC}_{3p}(h) = [A^h]_{i₀, j₀}² covX_{j₀ | z} / Q_{i₀, i₀}`. -/
def finiteHorizonGranger {N : ℕ} (A covX Q : Matrix (Fin N) (Fin N) ℝ) (i₀ j₀ : Fin N) (h : ℕ) :
    ℝ := scalarLoca ((A ^ h) i₀ j₀) (condSourceVar covX j₀) (Q i₀ i₀)

/-- Definitional unfolding of `finiteHorizonGranger`. -/
theorem finiteHorizonGranger_def {N : ℕ} (A covX Q : Matrix (Fin N) (Fin N) ℝ) (i₀ j₀ : Fin N)
    (h : ℕ) : finiteHorizonGranger A covX Q i₀ j₀ h = ((A ^ h) i₀ j₀) ^ 2 *
      condSourceVar covX j₀ / Q i₀ i₀ := by rw [finiteHorizonGranger.eq_1, scalarLoca_def]

/-- Correlation penalty `𝒫 = 1 - covX_{j₀ | z} / covX_{j₀, j₀}`. -/
def chainPenalty {N : ℕ} (covX : Matrix (Fin N) (Fin N) ℝ) (j₀ : Fin N) : ℝ :=
  1 - condSourceVar covX j₀ / covX j₀ j₀

/-- Definitional unfolding of `chainPenalty`. -/
theorem chainPenalty_def {N : ℕ} (covX : Matrix (Fin N) (Fin N) ℝ) (j₀ : Fin N) :
    chainPenalty covX j₀ = 1 - condSourceVar covX j₀ / covX j₀ j₀ := by rw [chainPenalty.eq_1]

/-- Multiple `R²` of scalar source `j₀` regressed jointly on `z = {k // k ≠ j₀}`. -/
def chainMultipleR2 {N : ℕ} (covX : Matrix (Fin N) (Fin N) ℝ) (j₀ : Fin N) : ℝ :=
  ((covX.submatrix (fun _ : Fin 1 ↦ j₀) (Subtype.val : {k // k ≠ j₀} → Fin N)) *
    (covX.submatrix (Subtype.val : {k // k ≠ j₀} → Fin N)
      (Subtype.val : {k // k ≠ j₀} → Fin N))⁻¹ *
    (covX.submatrix (Subtype.val : {k // k ≠ j₀} → Fin N) (fun _ : Fin 1 ↦ j₀))) 0 0 /
    covX j₀ j₀

/-- Definitional unfolding of `chainMultipleR2`. -/
theorem chainMultipleR2_def {N : ℕ} (covX : Matrix (Fin N) (Fin N) ℝ) (j₀ : Fin N) :
    chainMultipleR2 covX j₀ = ((covX.submatrix (fun _ : Fin 1 ↦ j₀)
      (Subtype.val : {k // k ≠ j₀} → Fin N)) * (covX.submatrix
      (Subtype.val : {k // k ≠ j₀} → Fin N) (Subtype.val : {k // k ≠ j₀} → Fin N))⁻¹ *
      (covX.submatrix (Subtype.val : {k // k ≠ j₀} → Fin N) (fun _ : Fin 1 ↦ j₀))) 0 0 /
      covX j₀ j₀ := by rw [chainMultipleR2.eq_1]

/-- For a scalar source (`s = Fin 1`), `chainPenalty` equals `chainMultipleR2`. -/
theorem chainPenalty_eq_chainMultipleR2 {N : ℕ} {covX : Matrix (Fin N) (Fin N) ℝ}
    (hcovX : covX.PosDef) (j₀ : Fin N) : chainPenalty covX j₀ = chainMultipleR2 covX j₀ := by
  rw [chainPenalty_def, chainMultipleR2_def, condSourceVar_of_posDef hcovX j₀]
  field_simp [hcovX.diag_pos.ne']; ring

/-- `chainPenalty covX j₀` lies in `[0, 1)` whenever `covX.PosDef`. -/
theorem chainPenalty_mem_Ico {N : ℕ} {covX : Matrix (Fin N) (Fin N) ℝ} (hcovX : covX.PosDef)
    (j₀ : Fin N) : chainPenalty covX j₀ ∈ Set.Ico 0 1 := by
  rw [chainPenalty_def]
  exact ⟨sub_nonneg.mpr ((div_le_one hcovX.diag_pos).mpr (condSourceVar_le_diag hcovX j₀)),
    sub_lt_self 1 (div_pos (condSourceVar_pos hcovX j₀) hcovX.diag_pos)⟩

/-- Nonnegativity of `finiteHorizonLoca` and `finiteHorizonGranger`. -/
theorem finiteHorizon_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {covX Q : Matrix (Fin N) (Fin N) ℝ} (hcovX : covX.PosDef) {i₀ j₀ : Fin N} (hQ : 0 ≤ Q i₀ i₀)
    (h : ℕ) : 0 ≤ finiteHorizonLoca A covX Q i₀ j₀ h ∧
      0 ≤ finiteHorizonGranger A covX Q i₀ j₀ h := by
  rw [finiteHorizonLoca_def, finiteHorizonGranger_def]
  exact ⟨div_nonneg (mul_nonneg (sq_nonneg _) hcovX.diag_pos.le) hQ,
    div_nonneg (mul_nonneg (sq_nonneg _) (condSourceVar_pos hcovX j₀).le) hQ⟩

/-- Ordering `F^{GC}_{3p}(h) ≤ F^{op}(h)` for every horizon `h`. -/
theorem finiteHorizonGranger_le_finiteHorizonLoca {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {covX Q : Matrix (Fin N) (Fin N) ℝ} (hcovX : covX.PosDef) {i₀ j₀ : Fin N} (hQ : 0 ≤ Q i₀ i₀)
    (h : ℕ) : finiteHorizonGranger A covX Q i₀ j₀ h ≤ finiteHorizonLoca A covX Q i₀ j₀ h := by
  rw [finiteHorizonGranger_def, finiteHorizonLoca_def]; gcongr
  exact condSourceVar_le_diag hcovX j₀

/-- Multiplicative penalty identity `F^{GC}_{3p}(h) = F^{op}(h) (1 - 𝒫)` at every horizon `h`. -/
theorem finiteHorizonGranger_eq_finiteHorizonLoca_mul_one_sub_penalty {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) {covX Q : Matrix (Fin N) (Fin N) ℝ} (hcovX : covX.PosDef)
    (i₀ j₀ : Fin N) (h : ℕ) : finiteHorizonGranger A covX Q i₀ j₀ h =
      finiteHorizonLoca A covX Q i₀ j₀ h * (1 - chainPenalty covX j₀) := by
  rw [finiteHorizonGranger_def, finiteHorizonLoca_def, chainPenalty_def]
  field_simp [hcovX.diag_pos.ne']; ring

/-- Exact penalty ratio `1 - F^{GC}_{3p}(h) / F^{op}(h) = chainPenalty covX 0` (`h ≥ d`). -/
theorem finiteHorizon_penalty_ratio_eq {N d : ℕ} (hd : d < N) {a c : ℝ} (ha : a ≠ 0)
    (hc : c ≠ 0) {covX Q : Matrix (Fin N) (Fin N) ℝ} (hcovX : covX.PosDef) (hQ : Q.PosDef)
    {h : ℕ} (hh : d ≤ h) :
    1 - finiteHorizonGranger (burgersChainProp N a c) covX Q ⟨d, hd⟩
        ⟨0, Nat.zero_lt_of_lt hd⟩ h /
      finiteHorizonLoca (burgersChainProp N a c) covX Q ⟨d, hd⟩ ⟨0, Nat.zero_lt_of_lt hd⟩ h =
      chainPenalty covX ⟨0, Nat.zero_lt_of_lt hd⟩ := by
  have hEntry : (burgersChainProp N a c ^ h) ⟨d, hd⟩ ⟨0, Nat.zero_lt_of_lt hd⟩ ≠ 0 := by
    rw [burgersChainProp_pow_entry_zero hd a c h, ite_eq_left_iff.mpr fun hn ↦ absurd hh hn,
      chainImpulse_def]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_pos.mpr (Nat.choose_pos hh)).ne' (pow_ne_zero _ ha))
      (pow_ne_zero _ hc)
  have hloca : finiteHorizonLoca (burgersChainProp N a c) covX Q ⟨d, hd⟩
      ⟨0, Nat.zero_lt_of_lt hd⟩ h ≠ 0 := by
    rw [finiteHorizonLoca_def]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hEntry) hcovX.diag_pos.ne') hQ.diag_pos.ne'
  rw [finiteHorizonGranger_eq_finiteHorizonLoca_mul_one_sub_penalty _ hcovX,
    mul_div_cancel_left₀ _ hloca]; ring

/-- **Horizon invariance**: for all `h₁, h₂ ≥ d` (`a ≠ 0`, `c ≠ 0`),
`1 - F^{GC}_{3p}(h) / F^{op}(h)` is independent of horizon `h`. -/
theorem finiteHorizon_penalty_horizon_invariant {N d : ℕ} (hd : d < N) {a c : ℝ} (ha : a ≠ 0)
    (hc : c ≠ 0) {covX Q : Matrix (Fin N) (Fin N) ℝ} (hcovX : covX.PosDef) (hQ : Q.PosDef)
    {h₁ h₂ : ℕ} (hh₁ : d ≤ h₁) (hh₂ : d ≤ h₂) :
    1 - finiteHorizonGranger (burgersChainProp N a c) covX Q ⟨d, hd⟩ ⟨0, Nat.zero_lt_of_lt hd⟩
      h₁ / finiteHorizonLoca (burgersChainProp N a c) covX Q ⟨d, hd⟩ ⟨0, Nat.zero_lt_of_lt hd⟩
      h₁ = 1 - finiteHorizonGranger (burgersChainProp N a c) covX Q ⟨d, hd⟩
      ⟨0, Nat.zero_lt_of_lt hd⟩ h₂ / finiteHorizonLoca (burgersChainProp N a c) covX Q ⟨d, hd⟩
      ⟨0, Nat.zero_lt_of_lt hd⟩ h₂ := by
  rw [finiteHorizon_penalty_ratio_eq hd ha hc hcovX hQ hh₁,
    finiteHorizon_penalty_ratio_eq hd ha hc hcovX hQ hh₂]

/-- Main-text `N = 8` chain (`a = 0.8, c = 0.2, d = 3`): equal peaks at `h = 14, 15` and identical
penalty equal to `chainMultipleR2 covX 0`. -/
theorem burgers8_peak_penalty_invariant :
    let A := burgersChainProp 8 (4 / 5) (1 / 5)
    let Q := burgersNoiseCov 8
    let covX := burgersStatCov 8 (4 / 5) (1 / 5)
    finiteHorizonLoca A covX Q 3 0 14 = finiteHorizonLoca A covX Q 3 0 15 ∧
      finiteHorizonGranger A covX Q 3 0 14 = finiteHorizonGranger A covX Q 3 0 15 ∧
      1 - finiteHorizonGranger A covX Q 3 0 14 / finiteHorizonLoca A covX Q 3 0 14 =
        chainMultipleR2 covX 0 ∧
      1 - finiteHorizonGranger A covX Q 3 0 15 / finiteHorizonLoca A covX Q 3 0 15 =
        chainMultipleR2 covX 0 := by
  intro A Q covX
  have hcovX := burgersStatCov_posDef 8 (by norm_num : |(4 / 5 : ℝ)| < 1) (1 / 5)
  have hpen (h : ℕ) (hh : 3 ≤ h) : 1 - finiteHorizonGranger A covX Q 3 0 h /
      finiteHorizonLoca A covX Q 3 0 h = chainMultipleR2 covX 0 := by
    rw [← chainPenalty_eq_chainMultipleR2 hcovX 0]
    exact finiteHorizon_penalty_ratio_eq (N := 8) (d := 3) (by omega) (a := 4 / 5) (c := 1 / 5)
      (by norm_num) (by norm_num) hcovX (burgersNoiseCov_posDef 8) hh
  have hentry (h : ℕ) (hh : 3 ≤ h) : (A ^ h) 3 0 = chainImpulse (4 / 5) (1 / 5) 3 h := by
    simpa [A, hh] using burgersChainProp_pow_entry_zero (N := 8) (d := 3) (by omega) _ _ h
  refine ⟨?_, ?_, hpen 14 (by omega), hpen 15 (by omega)⟩ <;> simp only [finiteHorizonLoca_def,
    finiteHorizonGranger_def, hentry 14 (by omega), hentry 15 (by omega),
    chainImpulse_fourFifths_14_eq_15]

end LyapunovAndFiniteHorizonCausality

section Table1SensitivityN4

private noncomputable def exactStatCov4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
  ![250 / 9, 1000 / 81, 4000 / 729, 16000 / 6561],
  ![1000 / 81, 12275 / 729, 24700 / 2187, 396400 / 59049],
  ![4000 / 729, 24700 / 2187, 289100 / 19683, 5721700 / 531441],
  ![16000 / 6561, 396400 / 59049, 5721700 / 531441, 66865325 / 4782969]]

private lemma burgers4_statCov_eq : burgersStatCov 4 (4 / 5) (1 / 5) = exactStatCov4 := by
  refine (burgersStatCov_unique (by norm_num) (1 / 5) ?_).symm
  ext i j; fin_cases i <;> fin_cases j <;> (simp [exactStatCov4, Matrix.mul_apply,
    Fin.sum_univ_four, burgersChainProp_apply, burgersNoiseCov_apply]; norm_num)

/-- Exact rational conditional source variance `covX_{0 | (1, 2, 3)}` for `N = 4` (Table 1). -/
theorem burgers4_condSourceVar_eq :
    condSourceVar (burgersStatCov 4 (4 / 5) (1 / 5)) 0 = 362248611409750 / 20549065182111 := by
  have hcovX := burgersStatCov_posDef 4 (by norm_num : |(4 / 5 : ℝ)| < 1) (1 / 5)
  rw [condSourceVar_of_posDef hcovX 0, burgers4_statCov_eq]
  let idx : {k : Fin 4 // k ≠ 0} → Fin 4 := Subtype.val
  let Szz := exactStatCov4.submatrix idx idx
  let w : {k : Fin 4 // k ≠ 0} → ℝ := fun k ↦ if k.1 = 1 then 2273871552840 / 2283229464679
    else if k.1 = 2 then -888865650000 / 2283229464679 else -9068760000 / 2283229464679
  have huniv : (Finset.univ : Finset {k : Fin 4 // k ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have hsolve : Szz *ᵥ w = fun k ↦ exactStatCov4 k.1 0 := by
    ext ⟨k, hk⟩; fin_cases k
    · exact absurd rfl hk
    all_goals simp only [Matrix.mulVec, dotProduct, huniv, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, Szz, exactStatCov4, idx, w, Matrix.submatrix_apply,
      Matrix.of_apply, Fin.isValue, ↓reduceIte]; norm_num
  have hinv_b : Szz⁻¹ *ᵥ (fun k ↦ exactStatCov4 k.1 0) = w := by rw [← hsolve,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Szz (isUnit_iff_ne_zero.mpr (((by
      rwa [← burgers4_statCov_eq] : exactStatCov4.PosDef).submatrix
      Subtype.val_injective).det_pos.ne')), Matrix.one_mulVec]
  change exactStatCov4 0 0 - ((exactStatCov4.submatrix (fun _ : Fin 1 ↦ 0) idx) * Szz⁻¹ *
    (exactStatCov4.submatrix idx (fun _ : Fin 1 ↦ 0))) 0 0 = _
  rw [show ((exactStatCov4.submatrix (fun _ : Fin 1 ↦ 0) idx) * Szz⁻¹ *
      (exactStatCov4.submatrix idx (fun _ : Fin 1 ↦ 0))) 0 0 =
      ∑ k : {k : Fin 4 // k ≠ 0}, exactStatCov4 0 k.1 * w k by
    rw [Matrix.mul_assoc, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (Szz⁻¹ * exactStatCov4.submatrix idx (fun _ : Fin 1 ↦ 0)) k 0 = w k by
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congr_fun hinv_b k,
      Matrix.submatrix_apply], huniv]
  simp [exactStatCov4, w]; norm_num

/-- Exact Table 1 check for `N = 4` (`a = 0.8, c = 0.2, Q = diag(10, 1, 1, 1)` at `h = 15`):
`F^{GC}_{3p}/F^{op} ∈ (0.6345, 0.6347)` (`0.6346`) and `𝒫_{3p} ∈ (0.3653, 0.3655)` (`0.3654`). -/
theorem burgers4_table1_verification :
    let A := burgersChainProp 4 (4 / 5) (1 / 5)
    let Q := burgersNoiseCov 4
    let covX := burgersStatCov 4 (4 / 5) (1 / 5)
    let ratio := finiteHorizonGranger A covX Q 3 0 15 / finiteHorizonLoca A covX Q 3 0 15
    let penalty := 1 - ratio
    ratio = 1448994445639 / 2283229464679 ∧ penalty = 834235019040 / 2283229464679 ∧
      ratio ∈ Set.Ioo (0.6345 : ℝ) 0.6347 ∧ penalty ∈ Set.Ioo (0.3653 : ℝ) 0.3655 := by
  intro A Q covX ratio penalty
  have hpen_val : penalty = 834235019040 / 2283229464679 := by
    rw [show penalty = chainPenalty covX 0 from finiteHorizon_penalty_ratio_eq (N := 4) (d := 3)
        (by omega) (by norm_num) (by norm_num) (burgersStatCov_posDef 4 (by norm_num) (1 / 5))
        (burgersNoiseCov_posDef 4) (by omega), chainPenalty_def, burgers4_condSourceVar_eq,
      show covX 0 0 = 250 / 9 by simp [covX, burgers4_statCov_eq, exactStatCov4]]; norm_num
  have hrat_val : ratio = 1448994445639 / 2283229464679 := by
    rw [show ratio = 1 - penalty by dsimp [penalty]; ring, hpen_val]; norm_num
  exact ⟨hrat_val, hpen_val, by rw [hrat_val]; constructor <;> norm_num,
    by rw [hpen_val]; constructor <;> norm_num⟩

end Table1SensitivityN4

end Papers.arxiv_2610_32867
