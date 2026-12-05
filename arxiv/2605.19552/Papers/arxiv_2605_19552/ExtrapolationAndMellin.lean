module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Asymptotics
public import PaperLib.NumericalAnalysis.Approximation.DiscreteExtrapolation
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2605_19552.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MellinTransform

/-!
# Extrapolation Methods and Fixed-Degree Free Energies

This module formalizes Appendices B and C of `arXiv:2605.19552v3` (*Large Order Enumerative
Geometry, Black Holes and Black Rings*):

1. **Appendix B — Richardson transform, logarithmic Richardson, and the $E$-algorithm**:
   Specializes `NumericalAnalysis.discreteRichardson`, `NumericalAnalysis.logRichardson`, and
   `NumericalAnalysis.eAlgorithm` to inverse-power, inverse-logarithmic, and general asymptotic
   expansions (`\eqref{defRichardN}`, `\eqref{logrichardson}`, `\eqref{flimdgen}`); computes the
   exact $(N+1)$-th remainder via Lagrange interpolation; clarifies $R_1[R_1[j \mapsto j^{-2}]]_d$;
   and exhibits **Erratum 4** (`\eqref{E_N}`) for the unbound denominator index $k$.
2. **Appendix C — Fixed-degree topological free energy $F_d(\lambda)$**:
   Defines `fixedDegreeFreeEnergy` (`\eqref{defFd}`), proves exponential bounds on
   $\|2 \sin(\lambda/2)\|$ and Castelnuovo boundary growth (`\eqref{leadCast}`), formalizes the
   saddle-point genus $g_*$ (`\eqref{gsp-Fd}`, noting the $2\xi$ vs $\xi$ typo between L3593 and
   L3602), proves `gamma_le_one_third_iff` and `saddle_exponent_le_five_thirds` ($\gamma \le 1/3$,
   `\eqref{3665}`), and deduces Mariño's conjecture $\log |F_d| \sim d^2$ (`\eqref{expectFd}`) from
   explicit Gaussian GV hypotheses with an unconditional non-vacuity witness on `X5`.

## Source correspondence

- `DTgrowthpap_v3.tex` (`arXiv:2605.19552v3`), Appendices B and C.
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter MeasureTheory Metric Set
open scoped Topology

/-! ### Appendix B: Richardson Transform, Logarithmic Richardson, and the $E$-Algorithm -/

section AppendixB

/-- Eliminating inverse-power modes `c p / d ^ p` (`1 ≤ p ≤ N`) by `discreteRichardson`. -/
theorem discreteRichardson_inv_pow_series_elim {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (N : ℕ)
    {d : ℕ} (hd : 1 ≤ d) (uStar : 𝕜) (c : ℕ → 𝕜) :
    NumericalAnalysis.discreteRichardson (𝕜 := 𝕜) N
        (fun j ↦ uStar + ∑ p ∈ Finset.Icc 1 N, c p / (j : 𝕜) ^ p) d =
      uStar := by
  have h := NumericalAnalysis.discreteRichardson_asymptotic_sum_elim (𝕜 := 𝕜) N hd uStar c
  refine (congrArg (fun f ↦ NumericalAnalysis.discreteRichardson (𝕜 := 𝕜) N f d) ?_).trans h
  ext j; simp only [smul_eq_mul, mul_comm, div_eq_mul_inv]

private lemma prod_erase_range_sub_real (N k : ℕ) (hk : k ≤ N) :
    ∏ l ∈ (Finset.range (N + 1)).erase k, ((k : ℝ) - (l : ℝ)) =
      (-1 : ℝ) ^ (k + N) * ((Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ)) := by
  induction N generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ N ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
      have h1n : ∀ n : ℕ, ∏ l ∈ Finset.range n, ((l + 1 : ℕ) : ℝ) = (Nat.factorial n : ℝ) := by
        intro n; induction n with
        | zero => simp
        | succ n ihn => rw [Finset.prod_range_succ, ihn, Nat.factorial_succ]; push_cast; ring
      have hfac : ∏ l ∈ Finset.range (N + 1), (((N + 1 : ℕ) : ℝ) - (l : ℝ)) =
          ((Nat.factorial (N + 1) : ℕ) : ℝ) := by
        rw [← Finset.prod_range_reflect (fun l ↦ ((N + 1 : ℕ) : ℝ) - (l : ℝ)) (N + 1),
          ← h1n (N + 1)]
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hlN : l ≤ N := Finset.mem_range_succ_iff.mp hl
        have hc : ((N - l : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (N - l) + (l + 1) = N + 1)
        simp only [Nat.add_one_sub_one]; linarith
      rw [hfac, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
        show (N + 1) + (N + 1) = 2 * (N + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [Finset.range_add_one, Finset.erase_insert_of_ne (by omega),
        Finset.prod_insert fun h ↦ Finset.notMem_range_self (Finset.mem_of_mem_erase h),
        ih k (by omega)]
      have hdiff : (k : ℝ) - ((N + 1 : ℕ) : ℝ) = -((N - k + 1 : ℕ) : ℝ) := by
        have hc : (k : ℝ) + ((N - k + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + (N - k + 1) = N + 1)
        linarith
      have hfac : ((N - k + 1 : ℕ) : ℝ) * (Nat.factorial (N - k) : ℝ) =
          (Nat.factorial (N + 1 - k) : ℝ) := by
        rw [show N + 1 - k = (N - k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      rw [hdiff, show k + (N + 1) = (k + N) + 1 by omega, pow_succ]
      linear_combination (-((-1 : ℝ) ^ (k + N) * (Nat.factorial k : ℝ))) * hfac

private lemma lagrange_nodal_inv_sum {N : ℕ} {v : ℕ → ℝ}
    (hv_inj : Set.InjOn v (Finset.range (N + 1))) (hv_ne : ∀ k ∈ Finset.range (N + 1), v k ≠ 0) :
    (∑ k ∈ Finset.range (N + 1),
      (∏ l ∈ (Finset.range (N + 1)).erase k, (v k - v l))⁻¹ * (v k)⁻¹) =
      (-1 : ℝ) ^ N / ∏ k ∈ Finset.range (N + 1), v k := by
  let s : Finset ℕ := Finset.range (N + 1)
  have h1 := Lagrange.eval_interpolate_not_at_node (F := ℝ) (s := s) (v := v) (r := 1) (x := 0)
    fun k hk h0 ↦ hv_ne k hk h0.symm
  rw [Lagrange.interpolate_one hv_inj ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩,
    Polynomial.eval_one] at h1
  have hnodal : (Lagrange.nodal s v).eval (0 : ℝ) = (-1 : ℝ) ^ (N + 1) * ∏ k ∈ s, v k := by
    rw [Lagrange.eval_nodal, show (∏ k ∈ s, ((0 : ℝ) - v k)) = ∏ k ∈ s, (-1 : ℝ) * v k from
      Finset.prod_congr rfl fun _ _ ↦ by ring, Finset.prod_mul_distrib]; simp [s]
  have hsum : (∑ k ∈ s, Lagrange.nodalWeight s v k * ((0 : ℝ) - v k)⁻¹ * (1 : ℕ → ℝ) k) =
      -(∑ k ∈ s, (∏ l ∈ s.erase k, (v k - v l))⁻¹ * (v k)⁻¹) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, Pi.one_apply]; ring
  rw [hnodal, hsum] at h1
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr hv_ne)]
  have h1' : (-1 : ℝ) ^ N * (∏ k ∈ s, v k) *
      (∑ k ∈ s, (∏ l ∈ s.erase k, (v k - v l))⁻¹ * (v k)⁻¹) = 1 := by
    rw [show (-1 : ℝ) ^ N * (∏ k ∈ s, v k) *
        (∑ k ∈ s, (∏ l ∈ s.erase k, (v k - v l))⁻¹ * (v k)⁻¹) =
      ((-1 : ℝ) ^ (N + 1) * ∏ k ∈ s, v k) *
        -(∑ k ∈ s, (∏ l ∈ s.erase k, (v k - v l))⁻¹ * (v k)⁻¹) by rw [pow_succ]; ring, ← h1]
  have h2 := congrArg ((-1 : ℝ) ^ N * ·) h1'
  simp only [mul_one, ← mul_assoc] at h2
  rw [← sq, show ((-1 : ℝ) ^ N) ^ 2 = 1 by rw [sq, ← mul_pow]; norm_num, one_mul] at h2
  linarith [h2]

/-- Exact `(N + 1)`-th inverse-power remainder of `discreteRichardson`:
`(R_N[j ↦ j ^ (-(N + 1))])_d = (-1) ^ N / ∏_{k=0}^N (d + k)` for `d ≥ 1`. -/
theorem discreteRichardson_inv_pow_succ (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    NumericalAnalysis.discreteRichardson (𝕜 := ℝ) N (fun j ↦ ((j : ℝ) ^ (N + 1))⁻¹) d =
      (-1 : ℝ) ^ N / ∏ k ∈ Finset.range (N + 1), ((d + k : ℕ) : ℝ) := by
  let v : ℕ → ℝ := fun k ↦ ((d + k : ℕ) : ℝ)
  have hv_inj : Set.InjOn v (Finset.range (N + 1)) := fun a _ b _ hab ↦ by
    have : d + a = d + b := Nat.cast_injective hab; omega
  have hv_ne : ∀ k ∈ Finset.range (N + 1), v k ≠ 0 := fun k _ ↦ by dsimp [v]; positivity
  rw [← lagrange_nodal_inv_sum hv_inj hv_ne, NumericalAnalysis.discreteRichardson_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hprod_eq : ∏ l ∈ (Finset.range (N + 1)).erase k, (v k - v l) =
      (-1 : ℝ) ^ (k + N) * ((Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ)) := by
    rw [show ∏ l ∈ (Finset.range (N + 1)).erase k, (v k - v l) =
        ∏ l ∈ (Finset.range (N + 1)).erase k, ((k : ℝ) - (l : ℝ)) from
      Finset.prod_congr rfl fun l _ ↦ by dsimp [v]; push_cast; ring]
    exact prod_erase_range_sub_real N k (Finset.mem_range_succ_iff.mp hk)
  have hvk : v k = (d + k : ℝ) := by dsimp [v]; push_cast; rfl
  have hfac_ne : (Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ) ≠ 0 := by positivity
  rw [hprod_eq, smul_eq_mul, Nat.cast_add, hvk, pow_succ, mul_inv, mul_inv]
  field_simp [hvk ▸ hv_ne k hk, hfac_ne, pow_ne_zero (k + N) (by norm_num : (-1 : ℝ) ≠ 0)]
  rw [sq, ← mul_pow]; norm_num

/-- `O(d ^ (-(N + 1)))` bound on `R_N[j ↦ j ^ (-(N + 1))]_d`. -/
theorem discreteRichardson_inv_pow_succ_isBigO (N : ℕ) :
    (fun d : ℕ ↦ NumericalAnalysis.discreteRichardson (𝕜 := ℝ) N
        (fun j ↦ ((j : ℝ) ^ (N + 1))⁻¹) d) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ (N + 1))⁻¹) := by
  refine IsBigO.of_bound 1 ((eventually_ge_atTop (1 : ℕ)).mono fun d hd ↦ ?_)
  rw [discreteRichardson_inv_pow_succ N hd, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, one_div, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg d) _))]
  have hprod_ge : (d : ℝ) ^ (N + 1) ≤ ∏ k ∈ Finset.range (N + 1), ((d + k : ℕ) : ℝ) := by
    calc (d : ℝ) ^ (N + 1) = ∏ _k ∈ Finset.range (N + 1), (d : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range (N + 1), ((d + k : ℕ) : ℝ) := by
          gcongr with k _; exact_mod_cast Nat.le_add_right d k
  have hd_pos : 0 < (d : ℝ) ^ (N + 1) := pow_pos (by exact_mod_cast hd) _
  rw [Real.norm_of_nonneg (hd_pos.le.trans hprod_ge)]
  exact inv_anti₀ hd_pos hprod_ge

/-- Error suppression to `O(d ^ (-(N + 1)))` when `s_d` expands to `N + 1` inverse powers plus
a remainder `rem d = O(d ^ (-(2 * N + 1)))`. -/
theorem discreteRichardson_error_isBigO (N : ℕ) (uStar : ℝ) (c : ℕ → ℝ) (cNext : ℝ)
    {rem : ℕ → ℝ} (hrem : rem =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ (2 * N + 1))⁻¹)) :
    (fun d : ℕ ↦ NumericalAnalysis.discreteRichardson (𝕜 := ℝ) N
        (fun j ↦ uStar + (∑ p ∈ Finset.Icc 1 N, c p / (j : ℝ) ^ p) +
          cNext / (j : ℝ) ^ (N + 1) + rem j) d - uStar) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ (N + 1))⁻¹) := by
  let w : ℕ → ℕ → ℝ := fun k d ↦ (-1 : ℝ) ^ (k + N) * ((d + k : ℝ) ^ N /
    ((Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ)))
  have hmain : ∀ᶠ d : ℕ in atTop,
      NumericalAnalysis.discreteRichardson (𝕜 := ℝ) N
          (fun j ↦ uStar + (∑ p ∈ Finset.Icc 1 N, c p / (j : ℝ) ^ p) +
            cNext / (j : ℝ) ^ (N + 1) + rem j) d - uStar =
        cNext * NumericalAnalysis.discreteRichardson (𝕜 := ℝ) N
          (fun j ↦ ((j : ℝ) ^ (N + 1))⁻¹) d +
          NumericalAnalysis.discreteRichardson (𝕜 := ℝ) N rem d := by
    refine (eventually_ge_atTop (1 : ℕ)).mono fun d hd ↦ ?_
    rw [NumericalAnalysis.discreteRichardson_add, NumericalAnalysis.discreteRichardson_add,
      discreteRichardson_inv_pow_series_elim N hd uStar c]
    have hsm := NumericalAnalysis.discreteRichardson_smul (𝕜 := ℝ) N cNext
      (fun j ↦ ((j : ℝ) ^ (N + 1))⁻¹) d
    simp only [smul_eq_mul, ← div_eq_mul_inv] at hsm; rw [hsm]; ring
  have h1 := (discreteRichardson_inv_pow_succ_isBigO N).const_mul_left cNext
  have hterm : ∀ k : ℕ, (fun d : ℕ ↦ w k d • rem (d + k)) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ (N + 1))⁻¹) := fun k ↦ by
    have hwt : (fun d : ℕ ↦ w k d) =O[atTop] (fun d : ℕ ↦ (d : ℝ) ^ N) := by
      refine IsBigO.of_bound
        ((1 + (k : ℝ)) ^ N / ((Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ)))
        ((eventually_ge_atTop (1 : ℕ)).mono fun d hd ↦ ?_)
      have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hfac : 0 < (Nat.factorial k : ℝ) * (Nat.factorial (N - k) : ℝ) := by positivity
      have hdk : (d + k : ℝ) ^ N ≤ (1 + (k : ℝ)) ^ N * (d : ℝ) ^ N := by
        rw [← mul_pow]; gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp only [w]
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hfac.le,
        Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hdk hfac.le
    have hr : (fun d : ℕ ↦ rem (d + k)) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ (2 * N + 1))⁻¹) := by
      refine (hrem.comp_tendsto (tendsto_add_atTop_nat k)).trans
        (IsBigO.of_bound 1 ((eventually_ge_atTop (1 : ℕ)).mono fun d hd ↦ ?_))
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      dsimp only [Function.comp_def]
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (pow_pos hd_pos _)
        (pow_le_pow_left₀ hd_pos.le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) _)
    refine (hwt.mul hr).congr' (Eventually.of_forall fun d ↦ by simp [smul_eq_mul])
      ((eventually_ge_atTop (1 : ℕ)).mono fun d hd ↦ ?_)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; rw [show 2 * N + 1 = N + (N + 1) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero N hd_ne), one_mul]
  have h2 : (fun d : ℕ ↦ NumericalAnalysis.discreteRichardson (𝕜 := ℝ) N rem d) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ (N + 1))⁻¹) := by
    simp_rw [NumericalAnalysis.discreteRichardson_def]
    rw [show (fun d ↦ ∑ k ∈ Finset.range (N + 1), w k d • rem (d + k)) =
        ∑ k ∈ Finset.range (N + 1), fun d : ℕ ↦ w k d • rem (d + k) from by ext d; simp [w]]
    exact IsBigO.sum fun k _ ↦ hterm k
  exact (h1.add h2).congr' (hmain.mono fun _ hd ↦ hd.symm) EventuallyEq.rfl

/-- Exact evaluation of `R_1[j ↦ j⁻²]_d = -1 / (d (d + 1))`. -/
theorem discreteRichardson_one_inv_sq {d : ℕ} (hd : 1 ≤ d) :
    NumericalAnalysis.discreteRichardson (𝕜 := ℝ) 1 (fun j ↦ ((j : ℝ) ^ 2)⁻¹) d =
      -(1 : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [NumericalAnalysis.discreteRichardson_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [smul_eq_mul]; field_simp [hd0, hd1]; ring

/-- Clarification of `L3440–3442`: literal iterated `R_1[R_1[j ↦ j⁻²]]_d = 1 / ((d + 1)(d + 2))`,
whereas `R_2[j ↦ j⁻²]_d = 0`. -/
theorem discreteRichardson_comp_one_one_inv_sq {d : ℕ} (hd : 1 ≤ d) :
    NumericalAnalysis.discreteRichardson (𝕜 := ℝ) 1
        (NumericalAnalysis.discreteRichardson (𝕜 := ℝ) 1 (fun j ↦ ((j : ℝ) ^ 2)⁻¹)) d =
      1 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) ∧
      NumericalAnalysis.discreteRichardson (𝕜 := ℝ) 2 (fun j ↦ ((j : ℝ) ^ 2)⁻¹) d = 0 := by
  constructor
  · have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    rw [NumericalAnalysis.discreteRichardson_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_add, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      mul_one, pow_one, Nat.sub_self, Nat.add_zero, smul_eq_mul,
      discreteRichardson_one_inv_sq hd, discreteRichardson_one_inv_sq (by omega : 1 ≤ d + 1)]
    push_cast; field_simp [hd1, hd2]; ring
  · simpa using NumericalAnalysis.discreteRichardson_inv_pow_eq_zero
      (𝕜 := ℝ) (E := ℝ) (N := 2) (p := 2) (d := d) (by omega) le_rfl hd 1

/-- Eliminating inverse-logarithmic modes `b p / (log d)^p` (`1 ≤ p ≤ N`) by `logRichardson`. -/
theorem logRichardson_inv_log_pow_series_elim (N : ℕ) {d : ℕ} (hd : 2 ≤ d) (uStar : ℝ)
    (b : ℕ → ℝ) :
    NumericalAnalysis.logRichardson N
        (fun j ↦ uStar + ∑ p ∈ Finset.Icc 1 N, b p / (Real.log (j : ℝ)) ^ p) d =
      uStar := by
  have h := NumericalAnalysis.logRichardson_asymptotic_sum_elim N hd uStar b
  refine (congrArg (fun f ↦ NumericalAnalysis.logRichardson N f d) ?_).trans h
  ext j; simp only [smul_eq_mul, mul_comm, div_eq_mul_inv]

/-- Exact `(N + 1)`-th inverse-logarithmic remainder of `logRichardson`:
`(L_N[j ↦ (log j) ^ (-(N + 1))])_d = (-1)^N / ∏_{m=0}^N log(d + m)` for `2 ≤ d`. -/
theorem logRichardson_inv_log_pow_succ (N : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    NumericalAnalysis.logRichardson N (fun j ↦ ((Real.log (j : ℝ)) ^ (N + 1))⁻¹) d =
      (-1 : ℝ) ^ N / ∏ m ∈ Finset.range (N + 1), Real.log ((d + m : ℕ) : ℝ) := by
  let v : ℕ → ℝ := fun m ↦ Real.log ((d + m : ℕ) : ℝ)
  have hlog_pos : ∀ m, 0 < v m := fun m ↦ Real.log_pos (by exact_mod_cast (by omega : 1 < d + m))
  have hv_inj : Set.InjOn v (Finset.range (N + 1)) := fun a _ b _ hab ↦ by
    have : d + a = d + b := Nat.cast_injective
      (Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) hab)
    omega
  rw [← lagrange_nodal_inv_sum hv_inj fun m _ ↦ (hlog_pos m).ne',
    NumericalAnalysis.logRichardson_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod_eq : ∏ l ∈ (Finset.range (N + 1)).erase m, (v m - v l) =
      ∏ l ∈ (Finset.range (N + 1)).erase m, Real.log ((d + m : ℝ) / (d + l : ℝ)) :=
    Finset.prod_congr rfl fun l _ ↦ by
      dsimp [v]; rw [Nat.cast_add, Nat.cast_add, Real.log_div (by positivity) (by positivity)]
  have hlm : Real.log (d + m : ℝ) = v m := by dsimp [v]; push_cast; rfl
  rw [hprod_eq, smul_eq_mul, hlm, show Real.log ((d + m : ℕ) : ℝ) = v m from rfl, pow_succ]
  field_simp [(hlog_pos m).ne']

/-- `O((log d) ^ (-(N + 1)))` bound on `L_N[j ↦ (log j) ^ (-(N + 1))]_d`. -/
theorem logRichardson_inv_log_pow_succ_isBigO (N : ℕ) :
    (fun d : ℕ ↦ NumericalAnalysis.logRichardson N
        (fun j ↦ ((Real.log (j : ℝ)) ^ (N + 1))⁻¹) d) =O[atTop]
      (fun d : ℕ ↦ ((Real.log (d : ℝ)) ^ (N + 1))⁻¹) := by
  refine IsBigO.of_bound 1 ((eventually_ge_atTop (2 : ℕ)).mono fun d hd ↦ ?_)
  rw [logRichardson_inv_log_pow_succ N hd, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, one_div]
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
  have hpow_pos : 0 < Real.log (d : ℝ) ^ (N + 1) := pow_pos hlog_pos _
  have hprod_ge : Real.log (d : ℝ) ^ (N + 1) ≤
      ∏ m ∈ Finset.range (N + 1), Real.log ((d + m : ℕ) : ℝ) := by
    calc Real.log (d : ℝ) ^ (N + 1) = ∏ _m ∈ Finset.range (N + 1), Real.log (d : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ m ∈ Finset.range (N + 1), Real.log ((d + m : ℕ) : ℝ) := by
          gcongr with m _; exact Nat.le_add_right d m
  rw [Real.norm_of_nonneg (hpow_pos.le.trans hprod_ge),
    Real.norm_of_nonneg (inv_nonneg.mpr hpow_pos.le)]
  exact inv_anti₀ hpow_pos hprod_ge

/-- General `E`-algorithm elimination theorem (`\eqref{flimdgen}`) over `ℝ`. -/
theorem eAlgorithm_asymptotic_elim (f : ℕ → ℕ → ℝ) {N d : ℕ} (uStar : ℝ) (c : ℕ → ℝ)
    (hden : ∀ n, 1 ≤ n → n ≤ N → ∀ j, d ≤ j → j + n ≤ d + N →
      NumericalAnalysis.eAlgAux f (n - 1) n (j + 1) -
        NumericalAnalysis.eAlgAux f (n - 1) n j ≠ 0) :
    NumericalAnalysis.eAlgorithm f
        (fun j ↦ uStar + ∑ k ∈ Finset.Icc 1 N, c k * f k j) N d =
      uStar := by
  have h := NumericalAnalysis.eAlgorithm_elim (E := ℝ) f uStar c hden
  refine (congrArg (fun s ↦ NumericalAnalysis.eAlgorithm f s N d) ?_).trans h
  ext j; simp only [smul_eq_mul, mul_comm]

/-- Literal defective $E$-algorithm recursion from `\eqref{E_N}` (`DTgrowthpap_v1.tex:3475`), where
the denominator carries an unbound parameter `k` (`f_{N-1, k}(d+1) - f_{N-1, N}(d)`). -/
@[expose] def eAlgorithmUnrepaired {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (f : ℕ → ℕ → 𝕜) (s : ℕ → E) (k : ℕ) : ℕ → ℕ → E
  | 0, d => s d
  | N + 1, d =>
    let prevS := eAlgorithmUnrepaired f s k N
    let prevF := NumericalAnalysis.eAlgAux f N
    prevS d - ((prevF (N + 1) d) / (prevF k (d + 1) - prevF (N + 1) d)) •
      (prevS (d + 1) - prevS d)

/-- Definitional unfolding of `eAlgorithmUnrepaired`. -/
theorem eAlgorithmUnrepaired_def {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (f : ℕ → ℕ → 𝕜) (s : ℕ → E) (k N d : ℕ) :
    eAlgorithmUnrepaired f s k N d = match N with
      | 0 => s d
      | N' + 1 =>
        let prevS := eAlgorithmUnrepaired f s k N'
        let prevF := NumericalAnalysis.eAlgAux f N'
        prevS d - ((prevF (N' + 1) d) / (prevF k (d + 1) - prevF (N' + 1) d)) •
          (prevS (d + 1) - prevS d) := by
  cases N <;> rfl

/-- Base case `N = 0` for `eAlgorithmUnrepaired`. -/
@[simp]
theorem eAlgorithmUnrepaired_zero {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (f : ℕ → ℕ → 𝕜) (s : ℕ → E) (k d : ℕ) :
    eAlgorithmUnrepaired f s k 0 d = s d := rfl

/-- One-step recursion identity for `eAlgorithmUnrepaired`. -/
theorem eAlgorithmUnrepaired_rec {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (f : ℕ → ℕ → 𝕜) (s : ℕ → E) (k N d : ℕ) :
    eAlgorithmUnrepaired f s k (N + 1) d =
      eAlgorithmUnrepaired f s k N d -
        (NumericalAnalysis.eAlgAux f N (N + 1) d /
          (NumericalAnalysis.eAlgAux f N k (d + 1) -
            NumericalAnalysis.eAlgAux f N (N + 1) d)) •
          (eAlgorithmUnrepaired f s k N (d + 1) - eAlgorithmUnrepaired f s k N d) := rfl

/-- **Erratum 4 witness (`\eqref{E_N}`, `DTgrowthpap_v1.tex:3475`)**: for
`f k j = ((j : ℚ) ^ k)⁻¹`, `N = 1`, `k = 2`, `d = 1`, and `s j = uStar + c * f 1 j` (`c ≠ 0`),
the literal defective formula evaluates to `uStar + c / 3 ≠ uStar`, whereas
`NumericalAnalysis.eAlgorithm` eliminates the `f 1` error term cleanly (`= uStar`). -/
theorem eAlgorithmUnrepaired_erratum_N1 (uStar c : ℚ) (hc : c ≠ 0) :
    let f : ℕ → ℕ → ℚ := fun k j ↦ ((j : ℚ) ^ k)⁻¹
    let s : ℕ → ℚ := fun j ↦ uStar + c * f 1 j
    eAlgorithmUnrepaired f s 2 1 1 = uStar + c / 3 ∧
      eAlgorithmUnrepaired f s 2 1 1 ≠ uStar ∧
      NumericalAnalysis.eAlgorithm f s 1 1 = uStar := by
  dsimp only
  have h1 : eAlgorithmUnrepaired (fun k j : ℕ ↦ ((j : ℚ) ^ k)⁻¹)
      (fun j ↦ uStar + c * ((j : ℚ) ^ 1)⁻¹) 2 1 1 = uStar + c / 3 := by
    rw [eAlgorithmUnrepaired_rec, eAlgorithmUnrepaired_zero, eAlgorithmUnrepaired_zero,
      NumericalAnalysis.eAlgAux_zero, NumericalAnalysis.eAlgAux_zero]
    norm_num [smul_eq_mul]; ring
  refine ⟨h1, by rw [h1]; intro heq; apply hc; linarith, ?_⟩
  rw [NumericalAnalysis.eAlgorithm_rec, NumericalAnalysis.eAlgorithm_zero,
    NumericalAnalysis.eAlgorithm_zero, NumericalAnalysis.eAlgAux_zero]
  norm_num [smul_eq_mul]; ring

end AppendixB

/-! ### Appendix C: Growth of Topological Free Energies at Fixed Degree `F_d(λ)` -/

section AppendixC

/-- Fixed-degree topological free energy `F_d(λ)` (`\eqref{defFd}`):
`∑_{g=0}^{gmax d} ∑_{k ∣ d} (GV_{d/k}^{(g)} / k) (2 sin(k λ / 2))^{2g - 2}`. -/
@[expose] noncomputable def fixedDegreeFreeEnergy (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ)
    (d : ℕ) (lam : ℂ) : ℂ :=
  ∑ g ∈ Finset.range (gmax d + 1),
    ∑ k ∈ d.divisors,
      ((gv (d / k) g : ℂ) / (k : ℂ)) *
        (2 * Complex.sin ((k : ℂ) * lam / 2)) ^ (2 * (g : ℤ) - 2)

/-- Definitional unfolding of `fixedDegreeFreeEnergy`. -/
theorem fixedDegreeFreeEnergy_def (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (lam : ℂ) :
    fixedDegreeFreeEnergy gmax gv d lam =
      ∑ g ∈ Finset.range (gmax d + 1),
        ∑ k ∈ d.divisors,
          ((gv (d / k) g : ℂ) / (k : ℂ)) *
            (2 * Complex.sin ((k : ℂ) * lam / 2)) ^ (2 * (g : ℤ) - 2) := rfl

/-- Castelnuovo boundary `(g = gmax d, k = 1)` contribution to `F_d(λ)`. -/
@[expose] noncomputable def castelnuovoBoundaryTerm (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ)
    (d : ℕ) (lam : ℂ) : ℂ :=
  (gv d (gmax d) : ℂ) * (2 * Complex.sin (lam / 2)) ^ (2 * (gmax d : ℤ) - 2)

/-- Definitional unfolding of `castelnuovoBoundaryTerm`. -/
theorem castelnuovoBoundaryTerm_def (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (lam : ℂ) :
    castelnuovoBoundaryTerm gmax gv d lam =
      (gv d (gmax d) : ℂ) * (2 * Complex.sin (lam / 2)) ^ (2 * (gmax d : ℤ) - 2) := rfl

/-- Leading asymptotic formula `\frac{1}{2} (d^2 / \kappa + d) |\mathrm{Im}\,\lambda|` from
`\eqref{leadCast}`. -/
@[expose] noncomputable def castelnuovoLogGrowth (kappa d : ℕ) (lam : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((d : ℝ) ^ 2 / (kappa : ℝ) + (d : ℝ)) * |lam.im|

/-- Definitional unfolding of `castelnuovoLogGrowth`. -/
theorem castelnuovoLogGrowth_def (kappa d : ℕ) (lam : ℂ) :
    castelnuovoLogGrowth kappa d lam =
      (1 / 2 : ℝ) * ((d : ℝ) ^ 2 / (kappa : ℝ) + (d : ℝ)) * |lam.im| := rfl

private lemma norm_two_mul_sin_eq (z : ℂ) :
    ‖2 * Complex.sin z‖ = ‖Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))‖ := by
  have hs : 2 * Complex.sin z =
      (Complex.exp (-(Complex.I * z)) - Complex.exp (Complex.I * z)) * Complex.I := by
    change 2 * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2) = _
    ring_nf
  rw [hs, norm_mul, Complex.norm_I, mul_one, ← norm_neg, neg_sub]

private lemma norm_cexp_I_mul_div_two (lam : ℂ) :
    ‖Complex.exp (Complex.I * (lam / 2))‖ = Real.exp (-lam.im / 2) ∧
      ‖Complex.exp (-(Complex.I * (lam / 2)))‖ = Real.exp (lam.im / 2) := by
  have him : (Complex.I * (lam / 2)).re = -lam.im / 2 := by simp [Complex.mul_re]; ring
  exact ⟨by rw [Complex.norm_exp, him],
    by rw [Complex.norm_exp, Complex.neg_re, him]; congr 1; ring⟩

/-- Exact upper bound `‖2 sin(λ / 2)‖ ≤ exp(|Im λ| / 2) * (1 + exp(-|Im λ|))`. -/
theorem norm_two_mul_sin_div_two_le (lam : ℂ) :
    ‖2 * Complex.sin (lam / 2)‖ ≤ Real.exp (|lam.im| / 2) * (1 + Real.exp (-|lam.im|)) := by
  obtain ⟨h1, h2⟩ := norm_cexp_I_mul_div_two lam
  rw [norm_two_mul_sin_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [h1, h2, mul_add, mul_one, ← Real.exp_add,
    show |lam.im| / 2 + -|lam.im| = -|lam.im| / 2 by ring]
  rcases le_or_gt 0 lam.im with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h, neg_neg, add_comm]

/-- Exact lower bound `exp(|Im λ| / 2) * (1 - exp(-|Im λ|)) ≤ ‖2 sin(λ / 2)‖`. -/
theorem le_norm_two_mul_sin_div_two (lam : ℂ) :
    Real.exp (|lam.im| / 2) * (1 - Real.exp (-|lam.im|)) ≤ ‖2 * Complex.sin (lam / 2)‖ := by
  obtain ⟨h1, h2⟩ := norm_cexp_I_mul_div_two lam
  rw [norm_two_mul_sin_eq, mul_sub, mul_one, ← Real.exp_add,
    show |lam.im| / 2 + -|lam.im| = -|lam.im| / 2 by ring]
  rcases le_or_gt 0 lam.im with h | h
  · rw [abs_of_nonneg h, ← h1, ← h2]; exact (norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)
  · rw [abs_of_neg h, neg_neg, ← h1, ← h2]; exact norm_sub_norm_le _ _

private lemma log_norm_two_mul_sin_div_two_lower {lam : ℂ} (him : 2 ≤ |lam.im|) :
    |lam.im| / 2 - 1 / 4 < Real.log ‖2 * Complex.sin (lam / 2)‖ := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hexp_ge : (6 / 7 : ℝ) < 1 - Real.exp (-|lam.im|) := by
    have hinv : Real.exp (-2) < 1 / 7 := by
      rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)).mpr (by linarith)
    linarith [Real.exp_le_exp.mpr (by linarith : -|lam.im| ≤ -2)]
  have hnorm_ge : Real.exp (|lam.im| / 2) * (6 / 7) < ‖2 * Complex.sin (lam / 2)‖ :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hexp_ge (Real.exp_pos _))
      (le_norm_two_mul_sin_div_two lam)
  have hquarter : Real.exp (-1 / 4 : ℝ) < 6 / 7 := by
    have he4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.exp_neg]
    by_contra hnot; rw [not_lt] at hnot
    have h4 : (6 / 7 : ℝ) ^ 4 ≤ (Real.exp 1)⁻¹ := by
      simpa only [inv_pow, he4] using pow_le_pow_left₀ (by norm_num) hnot 4
    have hlt : (Real.exp 1)⁻¹ < (2.7 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he1
    norm_num at h4 hlt; linarith
  have hfin : Real.exp (|lam.im| / 2 - 1 / 4) < ‖2 * Complex.sin (lam / 2)‖ := by
    rw [sub_eq_add_neg, Real.exp_add, show -(1 / 4 : ℝ) = -1 / 4 by norm_num]
    exact lt_trans (mul_lt_mul_of_pos_left hquarter (Real.exp_pos _)) hnorm_ge
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hfin

/-- For `2 ≤ |Im λ|`, `1 < ‖2 sin(λ / 2)‖` and `0 < log ‖2 sin(λ / 2)‖`. -/
theorem one_lt_norm_two_mul_sin_div_two {lam : ℂ} (him : 2 ≤ |lam.im|) :
    1 < ‖2 * Complex.sin (lam / 2)‖ ∧ 0 < Real.log ‖2 * Complex.sin (lam / 2)‖ := by
  have hlog : 0 < Real.log ‖2 * Complex.sin (lam / 2)‖ := by
    linarith [log_norm_two_mul_sin_div_two_lower him]
  have hnorm_pos : 0 < ‖2 * Complex.sin (lam / 2)‖ := by
    have hexp : Real.exp (-|lam.im|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sub_pos.mpr hexp))
      (le_norm_two_mul_sin_div_two lam)
  exact ⟨(Real.log_pos_iff hnorm_pos.le).mp hlog, hlog⟩

private lemma two_mul_gmax_sub_two_bounds {kappa d : ℕ} (hk : 0 < kappa) :
    (d : ℝ) ^ 2 / (kappa : ℝ) + (d : ℝ) - 2 ≤ 2 * (castelnuovoMaxGenus kappa d : ℝ) - 2 ∧
      2 * (castelnuovoMaxGenus kappa d : ℝ) - 2 ≤ (d : ℝ) ^ 2 / (kappa : ℝ) + (d : ℝ) := by
  have hk_pos : (0 : ℝ) < (kappa : ℝ) := by exact_mod_cast hk
  have hdiv_le : 2 * (kappa : ℝ) * (((d * d + kappa * d) / (2 * kappa) : ℕ) : ℝ) ≤
      (d : ℝ) * (d : ℝ) + (kappa : ℝ) * (d : ℝ) := by
    exact_mod_cast (by linarith [Nat.mul_div_le (d * d + kappa * d) (2 * kappa)] :
      2 * kappa * ((d * d + kappa * d) / (2 * kappa)) ≤ d * d + kappa * d)
  have hdiv_ge : (d : ℝ) * (d : ℝ) + (kappa : ℝ) * (d : ℝ) - 2 * (kappa : ℝ) ≤
      2 * (kappa : ℝ) * (((d * d + kappa * d) / (2 * kappa) : ℕ) : ℝ) := by
    have hlt : ((d * d + kappa * d : ℕ) : ℝ) <
        (((d * d + kappa * d) / (2 * kappa) : ℕ) : ℝ) * (2 * (kappa : ℝ)) + 2 * (kappa : ℝ) := by
      exact_mod_cast Nat.lt_div_mul_add (a := d * d + kappa * d) (b := 2 * kappa) (by omega)
    push_cast at hlt; linarith
  rw [castelnuovoMaxGenus_def]; push_cast
  have hq : 2 * ((((d * d + kappa * d) / (2 * kappa) : ℕ) : ℝ) + 1) - 2 =
      2 * (((d * d + kappa * d) / (2 * kappa) : ℕ) : ℝ) := by ring
  rw [hq]
  refine ⟨?_, ?_⟩
  · rw [show (d : ℝ) ^ 2 / (kappa : ℝ) + (d : ℝ) - 2 =
        ((d : ℝ) * (d : ℝ) + (kappa : ℝ) * (d : ℝ) - 2 * (kappa : ℝ)) / (kappa : ℝ) by
      field_simp [hk_pos.ne'], div_le_iff₀ hk_pos]
    linarith
  · rw [show (d : ℝ) ^ 2 / (kappa : ℝ) + (d : ℝ) =
        ((d : ℝ) * (d : ℝ) + (kappa : ℝ) * (d : ℝ)) / (kappa : ℝ) by field_simp [hk_pos.ne'],
      le_div_iff₀ hk_pos]
    linarith

private lemma tendsto_two_mul_gmax_sub_two_div_sq {kappa : ℕ} (hk : 0 < kappa) :
    Tendsto (fun d : ℕ ↦
        (2 * (castelnuovoMaxGenus kappa d : ℝ) - 2) / ((d : ℝ) ^ 2 / (kappa : ℝ)))
      atTop (𝓝 1) := by
  have hk_pos : (0 : ℝ) < (kappa : ℝ) := by exact_mod_cast hk
  have hlow : ∀ᶠ d : ℕ in atTop,
      1 + (kappa : ℝ) / (d : ℝ) - 2 * (kappa : ℝ) / (d : ℝ) ^ 2 ≤
        (2 * (castelnuovoMaxGenus kappa d : ℝ) - 2) / ((d : ℝ) ^ 2 / (kappa : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [le_div_iff₀ (div_pos (pow_pos hd_pos 2) hk_pos),
      show (1 + (kappa : ℝ) / (d : ℝ) - 2 * (kappa : ℝ) / (d : ℝ) ^ 2) *
          ((d : ℝ) ^ 2 / (kappa : ℝ)) = (d : ℝ) ^ 2 / (kappa : ℝ) + (d : ℝ) - 2 by
        field_simp [hd_pos.ne', hk_pos.ne']]
    exact (two_mul_gmax_sub_two_bounds (d := d) hk).1
  have hhigh : ∀ᶠ d : ℕ in atTop,
      (2 * (castelnuovoMaxGenus kappa d : ℝ) - 2) / ((d : ℝ) ^ 2 / (kappa : ℝ)) ≤
        1 + (kappa : ℝ) / (d : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [div_le_iff₀ (div_pos (pow_pos hd_pos 2) hk_pos),
      show (1 + (kappa : ℝ) / (d : ℝ)) * ((d : ℝ) ^ 2 / (kappa : ℝ)) =
          (d : ℝ) ^ 2 / (kappa : ℝ) + (d : ℝ) by field_simp [hd_pos.ne', hk_pos.ne']]
    exact (two_mul_gmax_sub_two_bounds (d := d) hk).2
  have hA : Tendsto (fun d : ℕ ↦ 2 * (kappa : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hB : Tendsto (fun d : ℕ ↦ (kappa : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds.add hB).sub hA)
    (by simpa using tendsto_const_nhds.add hB) hlow hhigh

/-- Leading growth of `log ‖castelnuovoBoundaryTerm‖` as `d → ∞` (`\eqref{leadCast}`). -/
theorem castelnuovoBoundaryTerm_log_norm_isEquivalent {kappa : ℕ} (hk : 0 < kappa)
    (gv : ℕ → ℕ → ℤ) {lam : ℂ} (him : 2 ≤ |lam.im|)
    (hconst : ∃ C ≥ (1 : ℝ), ∀ᶠ d : ℕ in atTop,
      (1 : ℝ) ≤ (Int.natAbs (gv d (castelnuovoMaxGenus kappa d)) : ℝ) ∧
        (Int.natAbs (gv d (castelnuovoMaxGenus kappa d)) : ℝ) ≤ C) :
    (fun d : ℕ ↦ Real.log ‖castelnuovoBoundaryTerm (castelnuovoMaxGenus kappa) gv d lam‖) ~[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖) := by
  obtain ⟨C, _, hgv⟩ := hconst
  have hM := one_lt_norm_two_mul_sin_div_two him
  have hk_pos : (0 : ℝ) < (kappa : ℝ) := by exact_mod_cast hk
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hev : ∀ᶠ d : ℕ in atTop,
        Real.log ‖castelnuovoBoundaryTerm (castelnuovoMaxGenus kappa) gv d lam‖ /
          (((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖) =
        Real.log (Int.natAbs (gv d (castelnuovoMaxGenus kappa d)) : ℝ) /
            (((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖) +
          (2 * (castelnuovoMaxGenus kappa d : ℝ) - 2) / ((d : ℝ) ^ 2 / (kappa : ℝ)) := by
      filter_upwards [hgv] with d hd
      have hgv_pos : (0 : ℝ) < (Int.natAbs (gv d (castelnuovoMaxGenus kappa d)) : ℝ) := by
        linarith [hd.1]
      rw [castelnuovoBoundaryTerm_def, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.cast_natCast, norm_zpow,
        Real.log_mul hgv_pos.ne' (zpow_ne_zero _ (lt_trans zero_lt_one hM.1).ne'),
        Real.log_zpow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, add_div,
        mul_div_mul_right _ _ hM.2.ne']
    have hden_top : Tendsto (fun d : ℕ ↦
        ((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖) atTop atTop :=
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        hk_pos).atTop_mul_const hM.2
    have hterm1 : Tendsto (fun d : ℕ ↦
        Real.log (Int.natAbs (gv d (castelnuovoMaxGenus kappa d)) : ℝ) /
          (((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := Real.log C)).div_atTop hden_top) ?_ ?_
      · filter_upwards [hgv] with d hd
        exact div_nonneg (Real.log_nonneg hd.1) (mul_nonneg (div_nonneg (sq_nonneg _) hk_pos.le)
          hM.2.le)
      · filter_upwards [hgv] with d hd
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith [hd.1]) hd.2)
          (mul_nonneg (div_nonneg (sq_nonneg _) hk_pos.le) hM.2.le)
    have hadd := hterm1.add (tendsto_two_mul_gmax_sub_two_div_sq hk)
    rw [zero_add] at hadd
    exact hadd.congr' (hev.mono fun _ hd ↦ hd.symm)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    exact (mul_pos (div_pos (pow_pos hd_pos 2) hk_pos) hM.2).ne'

/-- Quadratic genus exponent `S(g)` inside `\eqref{Fdint}` with Gaussian GV ansatz
`\eqref{GV-gauss-new-res}` (`L₁ = log(V/(4π²) d_k log d_k)`, `L₂ = log(V/(2π²) d_k log d_k)`). -/
@[expose] noncomputable def saddlePointAction (V d_k A_inv L_1 L_2 w g : ℂ) : ℂ :=
  2 * (Real.pi : ℂ) * V * d_k - L_2 ^ 2 * A_inv⁻¹ * g ^ 2 + (2 * g - 2) * L_1 + (g - 1) * w

/-- Definitional unfolding of `saddlePointAction`. -/
theorem saddlePointAction_def (V d_k A_inv L_1 L_2 w g : ℂ) :
    saddlePointAction V d_k A_inv L_1 L_2 w g =
      2 * (Real.pi : ℂ) * V * d_k - L_2 ^ 2 * A_inv⁻¹ * g ^ 2 +
        (2 * g - 2) * L_1 + (g - 1) * w := rfl

/-- Sharp saddle-point genus `g_* = (A⁻¹ / L₂²) * (L₁ + w / 2)` matching `\eqref{contr-saddle}`
(`L3602`, where `ξ = V / (4π²)` in `L₁` and `2ξ = V / (2π²)` in `L₂`). Note that `L3593`
`\eqref{gsp-Fd}` mistakenly writes `V / (2π²)` in the numerator (`L₁` replaced by `L₂`). -/
@[expose] noncomputable def saddlePointGenus (A_inv L_1 L_2 w : ℂ) : ℂ :=
  (A_inv / L_2 ^ 2) * (L_1 + w / 2)

/-- Definitional unfolding of `saddlePointGenus`. -/
theorem saddlePointGenus_def (A_inv L_1 L_2 w : ℂ) :
    saddlePointGenus A_inv L_1 L_2 w = (A_inv / L_2 ^ 2) * (L_1 + w / 2) := rfl

/-- Literal `L3593` `\eqref{gsp-Fd}` expression `(A⁻¹ / L₂²) * (L₂ + w / 2)` with `L₂` instead of
`L₁` in the numerator. -/
@[expose] noncomputable def saddlePointGenusLiteral (A_inv L_2 w : ℂ) : ℂ :=
  (A_inv / L_2 ^ 2) * (L_2 + w / 2)

/-- Definitional unfolding of `saddlePointGenusLiteral`. -/
theorem saddlePointGenusLiteral_def (A_inv L_2 w : ℂ) :
    saddlePointGenusLiteral A_inv L_2 w = (A_inv / L_2 ^ 2) * (L_2 + w / 2) := rfl

/-- Derivative and critical-point vanishing of `saddlePointAction` at `saddlePointGenus`, plus
exact completed-square decomposition for `\eqref{contr-saddle}`. -/
theorem saddlePointAction_critical_and_square (V d_k A_inv L_1 L_2 w g : ℂ)
    (hA : A_inv ≠ 0) (hL2 : L_2 ≠ 0) :
    HasDerivAt (saddlePointAction V d_k A_inv L_1 L_2 w)
      (-2 * L_2 ^ 2 * A_inv⁻¹ * g + (2 * L_1 + w)) g ∧
      -2 * L_2 ^ 2 * A_inv⁻¹ * saddlePointGenus A_inv L_1 L_2 w + (2 * L_1 + w) = 0 ∧
      saddlePointAction V d_k A_inv L_1 L_2 w g =
        2 * (Real.pi : ℂ) * V * d_k + A_inv * ((L_1 + w / 2) / L_2) ^ 2 - 2 * L_1 - w -
          L_2 ^ 2 * A_inv⁻¹ * (g - saddlePointGenus A_inv L_1 L_2 w) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hd1 := (hasDerivAt_const g (2 * (Real.pi : ℂ) * V * d_k)).fun_sub
      ((hasDerivAt_pow 2 g).const_mul (L_2 ^ 2 * A_inv⁻¹))
    have hd2 := (((hasDerivAt_id g).const_mul 2).sub_const 2).mul_const L_1
    have hd3 := ((hasDerivAt_id g).sub_const 1).mul_const w
    exact ((hd1.fun_add hd2).fun_add hd3).congr_deriv (by ring)
  · rw [saddlePointGenus_def]; field_simp [hA, hL2]; ring
  · rw [saddlePointAction_def, saddlePointGenus_def]; field_simp [hA, hL2]; ring

/-- The `\eqref{3665}` saddle-vs-Castelnuovo exponent condition:
`(3 - γ) / 2 ≤ 2 - 2 * γ ↔ γ ≤ 1 / 3`. -/
theorem gamma_le_one_third_iff (γ : ℝ) :
    (3 - γ) / 2 ≤ 2 - 2 * γ ↔ γ ≤ 1 / 3 := by constructor <;> intro h <;> linarith

/-- Under `γ ≤ 1 / 3`, the multicover saddle-point scaling exponent `(3 + γ) / 2` in
`\eqref{contr-saddle}` is at most `5 / 3 < 2`. -/
theorem saddle_exponent_le_five_thirds {γ : ℝ} (hγ : γ ≤ 1 / 3) :
    (3 + γ) / 2 ≤ 5 / 3 := by linarith

private lemma rpow_isLittleO_rpow {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] (fun x : ℝ ↦ x ^ b) := by
  refine Asymptotics.isLittleO_of_tendsto'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun x hx h ↦
      absurd h (Real.rpow_pos_of_pos hx b).ne') ?_
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only
      rw [← Real.rpow_sub hx, show -(b - a) = a - b by ring])

/-- Under `γ ≤ 1 / 3`, the multicover saddle-point growth `d ^ ((3 + γ) / 2) / (log d)^2` is
strictly subquadratic (`=o[atTop] d^2`), matching `L3669`. -/
theorem saddle_rpow_isLittleO_sq {γ : ℝ} (hγ : γ ≤ 1 / 3) :
    (fun d : ℕ ↦ (d : ℝ) ^ ((3 + γ) / 2) / (Real.log (d : ℝ)) ^ 2) =o[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ 2) := by
  have h2 : (fun d : ℕ ↦ (d : ℝ) ^ ((3 + γ) / 2)) =o[atTop] (fun d : ℕ ↦ (d : ℝ) ^ 2) :=
    ((rpow_isLittleO_rpow (by linarith : (3 + γ) / 2 < 2)).comp_tendsto
      tendsto_natCast_atTop_atTop).congr' EventuallyEq.rfl
      ((eventually_ge_atTop (1 : ℕ)).mono fun _ _ ↦ by simp)
  have hbound : (fun d : ℕ ↦ (d : ℝ) ^ ((3 + γ) / 2) / (Real.log (d : ℝ)) ^ 2) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ ((3 + γ) / 2)) := by
    refine IsBigO.of_bound 1 ((eventually_ge_atTop (3 : ℕ)).mono fun d hd ↦ ?_)
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog : 1 < Real.log (d : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he1 (by exact_mod_cast hd))
    rw [one_mul, norm_div, Real.norm_of_nonneg (sq_nonneg _)]
    exact div_le_self (norm_nonneg _) (by nlinarith)
  exact hbound.trans_isLittleO h2

private lemma multicover_log_bound {lam : ℂ} (him : 2 ≤ |lam.im|) {k : ℕ} (hk2 : 2 ≤ k) :
    Real.log ‖2 * Complex.sin ((k : ℂ) * lam / 2)‖ ≤ (k : ℝ) * (|lam.im| / 2) + 1 / 16 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have habs_eq : |((k : ℂ) * lam).im| = (k : ℝ) * |lam.im| := by
    simp [Complex.mul_im, abs_mul, abs_of_pos hk_pos]
  have hexp_le : Real.exp (-((k : ℝ) * |lam.im|)) ≤ 1 / 16 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (16 : ℝ) < Real.exp 4 := by
      have h := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 4 ≠ 0)
      rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
    have hlt2 : Real.exp (-4 : ℝ) < 1 / 16 := by
      rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 4)).mpr (by linarith)
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans hlt2.le
  have h16 : 0 < 1 - Real.exp (-((k : ℝ) * |lam.im|)) := by linarith [hexp_le]
  have hnorm_pos : 0 < ‖2 * Complex.sin ((k : ℂ) * lam / 2)‖ := by
    have hlo := le_norm_two_mul_sin_div_two ((k : ℂ) * lam)
    rw [habs_eq, mul_div_assoc] at hlo
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) h16)
      (by simpa only [mul_div_assoc] using hlo)
  have h1p : Real.log (1 + Real.exp (-((k : ℝ) * |lam.im|))) ≤ 1 / 16 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-((k : ℝ) * |lam.im|)))]
  have hup := norm_two_mul_sin_div_two_le ((k : ℂ) * lam)
  rw [habs_eq, mul_div_assoc] at hup
  have hlg := Real.log_le_log hnorm_pos (by simpa only [mul_div_assoc] using hup)
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlg; linarith

private lemma tendsto_poly_mul_exp_subquadratic {A B L₁ L₀ : ℝ} (hA : 0 < A) :
    Tendsto (fun d : ℕ ↦ ((d : ℝ) ^ 3 + 1) *
        Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ) + L₁ * (d : ℝ) + L₀ - A * (d : ℝ) ^ 2))
      atTop (𝓝 0) := by
  have hsub : ∀ᶠ (d : ℕ) in atTop,
      B * (d : ℝ) ^ (5 / 3 : ℝ) + L₁ * (d : ℝ) + L₀ - A * (d : ℝ) ^ 2 ≤ -(A / 2) * (d : ℝ) ^ 2 := by
    have ha : (fun d : ℕ ↦ B * (d : ℝ) ^ (5 / 3 : ℝ)) =o[atTop] (fun d : ℕ ↦ (d : ℝ) ^ 2) :=
      (((rpow_isLittleO_rpow (by norm_num : (5 / 3 : ℝ) < 2)).comp_tendsto
        tendsto_natCast_atTop_atTop).const_mul_left B).congr' EventuallyEq.rfl
        ((eventually_ge_atTop (1 : ℕ)).mono fun _ _ ↦ by simp)
    have hb : (fun d : ℕ ↦ L₁ * (d : ℝ)) =o[atTop] (fun d : ℕ ↦ (d : ℝ) ^ 2) :=
      (((rpow_isLittleO_rpow (by norm_num : (1 : ℝ) < 2)).comp_tendsto
        tendsto_natCast_atTop_atTop).const_mul_left L₁).congr'
        ((eventually_ge_atTop (1 : ℕ)).mono fun _ _ ↦ by simp)
        ((eventually_ge_atTop (1 : ℕ)).mono fun _ _ ↦ by simp)
    have hc₀ : (fun _ : ℕ ↦ L₀) =o[atTop] (fun d : ℕ ↦ (d : ℝ) ^ 2) :=
      isLittleO_const_left.mpr (Or.inr (by
        simpa only [Function.comp_def, Real.norm_eq_abs, abs_pow] using
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_abs_atTop_atTop.comp tendsto_natCast_atTop_atTop))))
    filter_upwards [((ha.add hb).add hc₀).bound (by linarith : 0 < A / 2)] with d hd
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs] at hd
    linarith [le_abs_self (B * (d : ℝ) ^ (5 / 3 : ℝ) + L₁ * (d : ℝ) + L₀)]
  have hlim_exp : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hterm : ∀ k : ℕ, Tendsto (fun d : ℕ ↦
      (d : ℝ) ^ k * Real.exp (-(A / 2) * (d : ℝ) ^ 2)) atTop (𝓝 0) := fun k ↦ by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by linarith : 0 < A / 2) (k : ℝ)
    have h0 := (ho.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).mul
      (hlim_exp.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h0
    refine h0.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun d _ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.rpow_natCast, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  have hgauss : Tendsto (fun d : ℕ ↦ ((d : ℝ) ^ 3 + 1) * Real.exp (-(A / 2) * (d : ℝ) ^ 2))
      atTop (𝓝 0) := by simpa [add_mul] using (hterm 3).add (hterm 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgauss
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hsub] with d hd; gcongr

private lemma uniform_gv_bound_of_subquadratic {kappa : ℕ} {gv : ℕ → ℕ → ℤ}
    (hgv_sub : ∃ B ≥ (0 : ℝ), ∀ᶠ (d : ℕ) in atTop, ∀ g ≤ castelnuovoMaxGenus kappa d,
      (Int.natAbs (gv d g) : ℝ) ≤ Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ))) :
    ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ d : ℕ, ∀ g ≤ castelnuovoMaxGenus kappa d,
      (Int.natAbs (gv d g) : ℝ) ≤ Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ) + C) := by
  obtain ⟨B, hB, h1⟩ := hgv_sub
  rw [eventually_atTop] at h1; obtain ⟨D, hD⟩ := h1
  let F : ℕ → ℕ → ℝ := fun d' g' ↦ Real.log ((Int.natAbs (gv d' g') : ℝ) + 1)
  let C : ℝ := ∑ d' ∈ Finset.range D, ∑ g ∈ Finset.range (castelnuovoMaxGenus kappa d' + 1), F d' g
  have hF_nn : ∀ d' g', 0 ≤ F d' g' := fun d' g' ↦
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Int.natAbs (gv d' g'))])
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hF_nn _ _
  refine ⟨B, hB, C, hC, fun (d : ℕ) g hg ↦ ?_⟩
  by_cases hdD : D ≤ d
  · exact (hD d hdD g hg).trans (Real.exp_le_exp.mpr (by linarith))
  · have hterm : F d g ≤ C :=
      (Finset.single_le_sum (f := F d) (fun g' _ ↦ hF_nn d g')
        (Finset.mem_range.mpr (by omega))).trans (Finset.single_le_sum
        (f := fun d' ↦ ∑ g' ∈ Finset.range (castelnuovoMaxGenus kappa d' + 1), F d' g')
        (fun d' _ ↦ Finset.sum_nonneg fun g' _ ↦ hF_nn d' g') (Finset.mem_range.mpr (by omega)))
    have hlog1 : (Int.natAbs (gv d g) : ℝ) + 1 ≤ Real.exp C := by
      rw [← Real.exp_log (by positivity : 0 < (Int.natAbs (gv d g) : ℝ) + 1)]
      exact Real.exp_le_exp.mpr hterm
    have hbd : C ≤ B * (d : ℝ) ^ (5 / 3 : ℝ) + C := by
      linarith [mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg d) (5 / 3 : ℝ))]
    linarith [Real.exp_le_exp.mpr hbd]

private lemma gmax_succ_mul_le {kappa : ℕ} (hk : 0 < kappa) (d : ℕ) :
    (castelnuovoMaxGenus kappa d + 1 : ℝ) * (d : ℝ) ≤
      (1 / (2 * (kappa : ℝ)) + 3) * ((d : ℝ) ^ 3 + 1) := by
  have hk_pos : (0 : ℝ) < (kappa : ℝ) := by exact_mod_cast hk
  have hdiv : (((d * d + kappa * d) / (2 * kappa) : ℕ) : ℝ) ≤
      ((d : ℝ) ^ 2 + (kappa : ℝ) * (d : ℝ)) / (2 * (kappa : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (by linarith [Nat.mul_div_le (d * d + kappa * d) (2 * kappa)])
  rw [castelnuovoMaxGenus_def]; push_cast
  have h1d : (d : ℝ) ≤ (d : ℝ) ^ 2 + 1 := by nlinarith
  have hd3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 + 1 := by nlinarith [sq_nonneg ((d : ℝ) - 1)]
  have hd13 : (d : ℝ) ≤ (d : ℝ) ^ 3 + 1 := by nlinarith
  have hc1 : ((d : ℝ) ^ 2 + (kappa : ℝ) * (d : ℝ)) / (2 * (kappa : ℝ)) * (d : ℝ) ≤
      (1 / (2 * (kappa : ℝ)) + 1) * ((d : ℝ) ^ 3 + 1) := by
    rw [show ((d : ℝ) ^ 2 + (kappa : ℝ) * (d : ℝ)) / (2 * (kappa : ℝ)) * (d : ℝ) =
        (1 / (2 * (kappa : ℝ))) * (d : ℝ) ^ 3 + (1 / 2) * (d : ℝ) ^ 2 by
      field_simp [hk_pos.ne']]
    nlinarith [div_pos one_pos (by positivity : 0 < 2 * (kappa : ℝ))]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

private lemma tendsto_log_gmax_div_sq {kappa : ℕ} (hk : 0 < kappa) :
    Tendsto (fun d : ℕ ↦ Real.log ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1) / (d : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have h2 : ∀ᶠ (d : ℕ) in atTop,
      Real.log ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1) / (d : ℝ) ^ 2 ≤
        2 * ((d : ℝ) + (kappa : ℝ) + 2) / (d : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d _
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hsq_le : ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1) ≤
        ((d : ℝ) + (kappa : ℝ) + 2) ^ 2 := by
      have h2g := (two_mul_gmax_sub_two_bounds (d := d) hk).2
      have h1k : (1 : ℝ) ≤ (kappa : ℝ) := by exact_mod_cast hk
      nlinarith [div_le_self (sq_nonneg (d : ℝ)) h1k]
    have hy_pos : 0 < (castelnuovoMaxGenus kappa d + 1 : ℝ) + 1 := by positivity
    calc Real.log ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1)
        = 2 * Real.log (Real.sqrt ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1)) := by
          rw [← Real.log_rpow (Real.sqrt_pos.mpr hy_pos), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hy_pos.le]; norm_num
      _ ≤ 2 * (Real.sqrt ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1) - 1) := by
          gcongr; exact Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)
      _ ≤ 2 * ((d : ℝ) + (kappa : ℝ) + 2) := by
          linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩]
  have h1d : Tendsto (fun d : ℕ ↦ (2 : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2d : Tendsto (fun d : ℕ ↦ (2 * ((kappa : ℝ) + 2)) / (d : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hadd := h1d.add h2d; rw [add_zero] at hadd
  have hlim_r : Tendsto (fun d : ℕ ↦ 2 * ((d : ℝ) + (kappa : ℝ) + 2) / (d : ℝ) ^ 2) atTop (𝓝 0) :=
    hadd.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun d hd1 ↦ by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd_ne]; ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_r
    (Eventually.of_forall fun d ↦ div_nonneg
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (castelnuovoMaxGenus kappa d)]))
      (sq_nonneg _)) h2

/-- Under Castelnuovo vanishing and `O(exp(B d^{5/3}))` GV growth, the multicover (`k ≥ 2`) part
of `F_d(λ)` (`|Im λ| ≥ 2`) is subdominant to
`exp(-B' d^{5/3}) ‖2 sin(λ / 2)‖^{2 gmax(d) - 2}`. -/
theorem fixedDegreeFreeEnergy_multicover_subdominant {kappa : ℕ} {gv : ℕ → ℕ → ℤ} {lam : ℂ}
    (hkappa : 0 < kappa) (him : 2 ≤ |lam.im|)
    (hvan : ∀ d g, castelnuovoMaxGenus kappa d < g → gv d g = 0)
    (hgv_sub : ∃ B ≥ (0 : ℝ), ∀ᶠ (d : ℕ) in atTop, ∀ g ≤ castelnuovoMaxGenus kappa d,
      (Int.natAbs (gv d g) : ℝ) ≤ Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ)))
    (B' : ℝ) :
    (fun d : ℕ ↦ ∑ g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1),
      ∑ k ∈ d.divisors with 2 ≤ k,
        ((gv (d / k) g : ℂ) / (k : ℂ)) *
          (2 * Complex.sin ((k : ℂ) * lam / 2)) ^ (2 * (g : ℤ) - 2)) =o[atTop]
      (fun d : ℕ ↦ Real.exp (-B' * (d : ℝ) ^ (5 / 3 : ℝ)) *
        ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2)) := by
  obtain ⟨B, _, C, _, hgv_all⟩ := uniform_gv_bound_of_subquadratic hgv_sub
  have hM := one_lt_norm_two_mul_sin_div_two him
  have hM_pos : 0 < ‖2 * Complex.sin (lam / 2)‖ := lt_trans zero_lt_one hM.1
  have hk_pos : (0 : ℝ) < (kappa : ℝ) := by exact_mod_cast hkappa
  have hlim_low := log_norm_two_mul_sin_div_two_lower him
  let A₀ : ℝ := 15 / (64 * (kappa : ℝ))
  let L₁ : ℝ := |lam.im| / 2 + 1 / 16 + 2 * Real.log ‖2 * Complex.sin (lam / 2)‖
  let L₀ : ℝ := C + 2 * Real.log ‖2 * Complex.sin (lam / 2)‖
  let E : ℕ → ℝ := fun d ↦
    Real.exp ((B + B') * (d : ℝ) ^ (5 / 3 : ℝ) + L₁ * (d : ℝ) + L₀ - A₀ * (d : ℝ) ^ 2)
  let S : ℕ → ℝ := fun d ↦ Real.exp (-B' * (d : ℝ) ^ (5 / 3 : ℝ)) *
    ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2)
  have hdom : Tendsto (fun d : ℕ ↦ ((castelnuovoMaxGenus kappa d + 1 : ℝ) * (d : ℝ)) * E d)
      atTop (𝓝 0) := by
    have ht := (tendsto_poly_mul_exp_subquadratic (B := B + B') (L₁ := L₁) (L₀ := L₀)
      (by positivity : 0 < A₀)).const_mul (1 / (2 * (kappa : ℝ)) + 3)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun d ↦ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (gmax_succ_mul_le hkappa d) (Real.exp_pos _).le)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hdom.eventually (Iio_mem_nhds hc)] with d hd_lt
  have hterm_le : ∀ g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1),
      ∀ k ∈ d.divisors.filter (2 ≤ ·),
        ‖((gv (d / k) g : ℂ) / (k : ℂ)) *
          (2 * Complex.sin ((k : ℂ) * lam / 2)) ^ (2 * (g : ℤ) - 2)‖ ≤ E d * S d := by
    intro g _ k hk
    obtain ⟨_, hk2⟩ := Finset.mem_filter.mp hk
    by_cases hgv0 : castelnuovoMaxGenus kappa (d / k) < g
    · rw [hvan (d / k) g hgv0, Int.cast_zero, zero_div, zero_mul, norm_zero]
      positivity
    · push Not at hgv0
      have hk_pos_n : 0 < k := by omega
      have hgv_le : ‖(gv (d / k) g : ℂ) / (k : ℂ)‖ ≤ Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ) + C) := by
        rw [norm_div, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
          Complex.norm_natCast]
        have h1 : (Int.natAbs (gv (d / k) g) : ℝ) / (k : ℝ) ≤ (Int.natAbs (gv (d / k) g) : ℝ) :=
          div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk_pos_n)
        have hpow_le : ((d / k : ℕ) : ℝ) ^ (5 / 3 : ℝ) ≤ (d : ℝ) ^ (5 / 3 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self d k)
            (by norm_num)
        exact h1.trans ((hgv_all (d / k) g hgv0).trans (Real.exp_le_exp.mpr (by gcongr)))
      have hM_k : 1 < ‖2 * Complex.sin ((k : ℂ) * lam / 2)‖ := by
        refine (one_lt_norm_two_mul_sin_div_two ?_).1
        have him_k : |((k : ℂ) * lam).im| = (k : ℝ) * |lam.im| := by
          simp [Complex.mul_im, abs_mul, abs_of_pos (by exact_mod_cast hk_pos_n : (0 : ℝ) < k)]
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos_n
        rw [him_k]; nlinarith [him]
      have hsin_pow : ‖(2 * Complex.sin ((k : ℂ) * lam / 2)) ^ (2 * (g : ℤ) - 2)‖ ≤
          Real.exp ((d : ℝ) ^ 2 / (kappa : ℝ) * (|lam.im| / 4 + 1 / 64) +
            (|lam.im| / 2 + 1 / 16) * (d : ℝ)) := by
        rw [norm_zpow, ← Real.rpow_intCast,
          ← Real.exp_log (Real.rpow_pos_of_pos (lt_trans zero_lt_one hM_k) _),
          Real.log_rpow (lt_trans zero_lt_one hM_k)]
        refine Real.exp_le_exp.mpr ?_
        have hlog_pos_k : 0 ≤ Real.log ‖2 * Complex.sin ((k : ℂ) * lam / 2)‖ :=
          (Real.log_pos hM_k).le
        have hg_exp : (2 * (g : ℤ) - 2 : ℝ) ≤ 2 * (castelnuovoMaxGenus kappa (d / k) : ℝ) - 2 := by
          exact_mod_cast (by omega :
            2 * (g : ℤ) - 2 ≤ 2 * (castelnuovoMaxGenus kappa (d / k) : ℤ) - 2)
        have hdk_r : ((d / k : ℕ) : ℝ) ≤ (d : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hk_pos_n : (0 : ℝ) < k)]
          exact_mod_cast Nat.div_mul_le_self d k
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have h1k : |lam.im| / (2 * (k : ℝ)) ≤ |lam.im| / 4 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        have h2k : 1 / (16 * (k : ℝ) ^ 2) ≤ (1 / 64 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        have h3k : 1 / (16 * (k : ℝ)) ≤ (1 / 16 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        calc ((2 * (g : ℤ) - 2 : ℤ) : ℝ) * Real.log ‖2 * Complex.sin ((k : ℂ) * lam / 2)‖
            ≤ (2 * (castelnuovoMaxGenus kappa (d / k) : ℝ) - 2) *
                Real.log ‖2 * Complex.sin ((k : ℂ) * lam / 2)‖ := by
              push_cast; exact mul_le_mul_of_nonneg_right hg_exp hlog_pos_k
          _ ≤ (((d / k : ℕ) : ℝ) ^ 2 / (kappa : ℝ) + ((d / k : ℕ) : ℝ)) *
                ((k : ℝ) * (|lam.im| / 2) + 1 / 16) :=
              mul_le_mul (two_mul_gmax_sub_two_bounds hkappa (d := d / k)).2
                (multicover_log_bound him hk2) hlog_pos_k (by positivity)
          _ ≤ (((d : ℝ) / (k : ℝ)) ^ 2 / (kappa : ℝ) + (d : ℝ) / (k : ℝ)) *
                ((k : ℝ) * (|lam.im| / 2) + 1 / 16) := by gcongr
          _ = (d : ℝ) ^ 2 / (kappa : ℝ) * (|lam.im| / (2 * (k : ℝ)) + 1 / (16 * (k : ℝ) ^ 2)) +
                (|lam.im| / 2 + 1 / (16 * (k : ℝ))) * (d : ℝ) := by
              field_simp [hk_pos.ne', (by positivity : (k : ℝ) ≠ 0)]
          _ ≤ (d : ℝ) ^ 2 / (kappa : ℝ) * (|lam.im| / 4 + 1 / 64) +
                (|lam.im| / 2 + 1 / 16) * (d : ℝ) := by gcongr
      have hcast_low : Real.exp ((d : ℝ) ^ 2 / (kappa : ℝ) * (|lam.im| / 2 - 1 / 4) -
            2 * Real.log ‖2 * Complex.sin (lam / 2)‖) ≤
          ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2) := by
        rw [← Real.rpow_intCast, ← Real.exp_log (Real.rpow_pos_of_pos hM_pos _),
          Real.log_rpow hM_pos]
        refine Real.exp_le_exp.mpr ?_
        have h2g_ge := (two_mul_gmax_sub_two_bounds hkappa (d := d)).1
        have hll := mul_le_mul_of_nonneg_left hlim_low.le
          (by positivity : 0 ≤ (d : ℝ) ^ 2 / (kappa : ℝ))
        push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg d) hM.2.le,
          mul_le_mul_of_nonneg_right h2g_ge hM.2.le]
      rw [norm_mul]
      calc ‖(gv (d / k) g : ℂ) / (k : ℂ)‖ *
            ‖(2 * Complex.sin ((k : ℂ) * lam / 2)) ^ (2 * (g : ℤ) - 2)‖
          ≤ Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ) + C) *
              Real.exp ((d : ℝ) ^ 2 / (kappa : ℝ) * (|lam.im| / 4 + 1 / 64) +
                (|lam.im| / 2 + 1 / 16) * (d : ℝ)) :=
            mul_le_mul hgv_le hsin_pow (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp ((B + B') * (d : ℝ) ^ (5 / 3 : ℝ) + C + (|lam.im| / 2 + 1 / 16) * (d : ℝ) +
              (d : ℝ) ^ 2 / (kappa : ℝ) * ((|lam.im| / 4 + 1 / 64) - (|lam.im| / 2 - 1 / 4)) +
              2 * Real.log ‖2 * Complex.sin (lam / 2)‖) *
            (Real.exp (-B' * (d : ℝ) ^ (5 / 3 : ℝ)) *
              Real.exp ((d : ℝ) ^ 2 / (kappa : ℝ) * (|lam.im| / 2 - 1 / 4) -
                2 * Real.log ‖2 * Complex.sin (lam / 2)‖)) := by
            simp_rw [← Real.exp_add]; congr 1; ring
        _ ≤ E d * S d := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hcast_low (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
            refine Real.exp_le_exp.mpr ?_
            have hlin : (|lam.im| / 4 + 1 / 64) - (|lam.im| / 2 - 1 / 4) ≤ -15 / 64 := by
              linarith [him]
            have hA_eq : (d : ℝ) ^ 2 / (kappa : ℝ) * ((|lam.im| / 4 + 1 / 64) -
                (|lam.im| / 2 - 1 / 4)) ≤ -A₀ * (d : ℝ) ^ 2 := by
              calc (d : ℝ) ^ 2 / (kappa : ℝ) * ((|lam.im| / 4 + 1 / 64) -
                      (|lam.im| / 2 - 1 / 4))
                  ≤ (d : ℝ) ^ 2 / (kappa : ℝ) * (-15 / 64) :=
                    mul_le_mul_of_nonneg_left hlin (by positivity)
                _ = -A₀ * (d : ℝ) ^ 2 := by dsimp [A₀]; field_simp [hk_pos.ne']
            have hL_nn : 0 ≤ 2 * Real.log ‖2 * Complex.sin (lam / 2)‖ * (d : ℝ) :=
              mul_nonneg (mul_nonneg zero_le_two hM.2.le) (Nat.cast_nonneg d)
            dsimp only [L₁, L₀]; linarith
  have hcard_div : ((d.divisors.filter (2 ≤ ·)).card : ℝ) ≤ (d : ℝ) := by
    have hsub : d.divisors.filter (2 ≤ ·) ⊆ Finset.Icc 1 d := fun k hk ↦ by
      rw [Finset.mem_filter] at hk; exact Finset.mem_Icc.mpr ⟨by omega, Nat.divisor_le hk.1⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hsum_le : ‖∑ g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1),
      ∑ k ∈ d.divisors with 2 ≤ k, ((gv (d / k) g : ℂ) / (k : ℂ)) *
        (2 * Complex.sin ((k : ℂ) * lam / 2)) ^ (2 * (g : ℤ) - 2)‖ ≤
      ((castelnuovoMaxGenus kappa d + 1 : ℝ) * (d : ℝ)) * E d * S d := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1),
          ‖∑ k ∈ d.divisors with 2 ≤ k, ((gv (d / k) g : ℂ) / (k : ℂ)) *
            (2 * Complex.sin ((k : ℂ) * lam / 2)) ^ (2 * (g : ℤ) - 2)‖
        ≤ ∑ _g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1), (d : ℝ) * (E d * S d) := by
          refine Finset.sum_le_sum fun g hg ↦ (norm_sum_le _ _).trans ?_
          exact (Finset.sum_le_sum fun k hk ↦ hterm_le g hg k hk).trans
            (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard_div (by positivity))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  refine hsum_le.trans ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ S d)]
  exact mul_le_mul_of_nonneg_right (le_of_lt hd_lt) (by positivity)

/-- **Mariño's conjecture (`\eqref{expectFd}`, `\eqref{leadCast}`)**: under Castelnuovo vanishing,
subquadratic `O(exp(B d^{5/3}))` GV growth, and `k = 1` Castelnuovo non-cancellation (`|Im λ| ≥ 2`),
`log ‖F_d(λ)‖ ~ (d² / κ) log ‖2 sin(λ / 2)‖` as `d → ∞`, and
`log ‖F_d(λ)‖ / d² → log ‖2 sin(λ / 2)‖ / κ > 0`. -/
theorem fixedDegreeFreeEnergy_marino_asymptotics {kappa : ℕ} {gv : ℕ → ℕ → ℤ} {lam : ℂ}
    (hkappa : 0 < kappa) (him : 2 ≤ |lam.im|)
    (hvan : ∀ d g, castelnuovoMaxGenus kappa d < g → gv d g = 0)
    (hgv_sub : ∃ B ≥ (0 : ℝ), ∀ᶠ (d : ℕ) in atTop, ∀ g ≤ castelnuovoMaxGenus kappa d,
      (Int.natAbs (gv d g) : ℝ) ≤ Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ)))
    (hk1_noncancel : ∃ B' ≥ (0 : ℝ), ∀ᶠ (d : ℕ) in atTop,
      Real.exp (-B' * (d : ℝ) ^ (5 / 3 : ℝ)) *
          ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2) ≤
        ‖∑ g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1),
          (gv d g : ℂ) * (2 * Complex.sin (lam / 2)) ^ (2 * (g : ℤ) - 2)‖) :
    (fun d : ℕ ↦ Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖) ~[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖) ∧
      Tendsto (fun d : ℕ ↦
          Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖ / (d : ℝ) ^ 2)
        atTop (𝓝 (Real.log ‖2 * Complex.sin (lam / 2)‖ / (kappa : ℝ))) ∧
      0 < Real.log ‖2 * Complex.sin (lam / 2)‖ / (kappa : ℝ) := by
  obtain ⟨B', hB', hk1⟩ := hk1_noncancel
  obtain ⟨B, hB, C, hC, hgv_all⟩ := uniform_gv_bound_of_subquadratic hgv_sub
  have hM := one_lt_norm_two_mul_sin_div_two him
  have hM_pos : 0 < ‖2 * Complex.sin (lam / 2)‖ := lt_trans zero_lt_one hM.1
  have hk_pos : (0 : ℝ) < (kappa : ℝ) := by exact_mod_cast hkappa
  have htail_half :=
    (fixedDegreeFreeEnergy_multicover_subdominant hkappa him hvan hgv_sub B').bound
      (by norm_num : (0 : ℝ) < 1 / 2)
  let main : ℕ → ℂ := fun d ↦ ∑ g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1),
    (gv d g : ℂ) * (2 * Complex.sin (lam / 2)) ^ (2 * (g : ℤ) - 2)
  let tail : ℕ → ℂ := fun d ↦ ∑ g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1),
    ∑ k ∈ d.divisors with 2 ≤ k, ((gv (d / k) g : ℂ) / (k : ℂ)) *
      (2 * Complex.sin ((k : ℂ) * lam / 2)) ^ (2 * (g : ℤ) - 2)
  have hsplit : ∀ d : ℕ, 1 ≤ d →
      fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam = main d + tail d := fun d _ ↦ by
    rw [fixedDegreeFreeEnergy_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hdiv_eq : d.divisors = insert 1 (d.divisors.filter (2 ≤ ·)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun hk ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ ⟨one_dvd d, by omega⟩) And.left⟩
      have hk0 : k ≠ 0 := by rintro rfl; exact hk.2 (zero_dvd_iff.mp hk.1)
      exact if hk1 : k = 1 then Or.inl hk1 else Or.inr ⟨hk, by omega⟩
    conv_lhs => rw [hdiv_eq, Finset.sum_insert (by simp : 1 ∉ d.divisors.filter (2 ≤ ·))]
    simp [Nat.div_one]
  have hlow : ∀ᶠ (d : ℕ) in atTop,
      (1 / 2 : ℝ) * Real.exp (-B' * (d : ℝ) ^ (5 / 3 : ℝ)) *
          ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2) ≤
        ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖ := by
    filter_upwards [hk1, htail_half, eventually_ge_atTop (1 : ℕ)] with d hk1_d htail_d hd1
    rw [hsplit d hd1]
    have hnn : 0 ≤ Real.exp (-B' * (d : ℝ) ^ (5 / 3 : ℝ)) *
        ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2) := by positivity
    rw [Real.norm_of_nonneg hnn, ← mul_assoc] at htail_d
    have hrev := norm_sub_norm_le (main d) (-tail d)
    rw [sub_neg_eq_add, norm_neg] at hrev; linarith
  have hhigh : ∀ᶠ (d : ℕ) in atTop,
      ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖ ≤
        (((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1) * Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ) + C)) *
          ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2) := by
    filter_upwards [htail_half, eventually_ge_atTop (1 : ℕ)] with d htail_d hd1
    rw [hsplit d hd1]
    have hk1_le : ‖main d‖ ≤
        (castelnuovoMaxGenus kappa d + 1 : ℝ) * Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ) + C) *
          ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1),
            ‖(gv d g : ℂ) * (2 * Complex.sin (lam / 2)) ^ (2 * (g : ℤ) - 2)‖
          ≤ ∑ _g ∈ Finset.range (castelnuovoMaxGenus kappa d + 1),
              Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ) + C) *
                ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2) :=
            Finset.sum_le_sum fun g hg ↦ by
              have hg_le : g ≤ castelnuovoMaxGenus kappa d := Finset.mem_range_succ_iff.mp hg
              rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
                Int.cast_natCast, norm_zpow]
              exact mul_le_mul (hgv_all d g hg_le)
                (zpow_le_zpow_right₀ hM.1.le (by omega)) (by positivity) (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hnn : 0 ≤ Real.exp (-B' * (d : ℝ) ^ (5 / 3 : ℝ)) *
        ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2) := by positivity
    rw [Real.norm_of_nonneg hnn, ← mul_assoc] at htail_d
    have h_nn : 0 ≤ (d : ℝ) ^ (5 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) (5 / 3 : ℝ)
    have he1 : Real.exp (-B' * (d : ℝ) ^ (5 / 3 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have he2 : 1 ≤ Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ) + C) := Real.one_le_exp (by nlinarith)
    have htail_le : ‖tail d‖ ≤ Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ) + C) *
        ‖2 * Complex.sin (lam / 2)‖ ^ (2 * (castelnuovoMaxGenus kappa d : ℤ) - 2) :=
      htail_d.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact (norm_add_le _ _).trans (by nlinarith)
  have hrpow_div : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (5 / 3 : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) :=
    ((rpow_isLittleO_rpow (by norm_num : (5 / 3 : ℝ) < 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr' (eventually_ge_atTop 1 |>.mono fun _ _ ↦ by simp)
  have hlog_div : Tendsto (fun d : ℕ ↦
      Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖ /
        (((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖))
      atTop (𝓝 1) := by
    let den : ℕ → ℝ := fun d ↦ ((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖
    let lowF : ℕ → ℝ := fun d ↦
      (2 * (castelnuovoMaxGenus kappa d : ℝ) - 2) / ((d : ℝ) ^ 2 / (kappa : ℝ)) -
        (Real.log 2 + B' * (d : ℝ) ^ (5 / 3 : ℝ)) / den d
    let highF : ℕ → ℝ := fun d ↦
      (2 * (castelnuovoMaxGenus kappa d : ℝ) - 2) / ((d : ℝ) ^ 2 / (kappa : ℝ)) +
        (Real.log ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1) + B * (d : ℝ) ^ (5 / 3 : ℝ) + C) /
          den d
    have hmul_den : ∀ d : ℕ, 1 ≤ d →
        (2 * (castelnuovoMaxGenus kappa d : ℝ) - 2) / ((d : ℝ) ^ 2 / (kappa : ℝ)) * den d =
          (2 * (castelnuovoMaxGenus kappa d : ℝ) - 2) * Real.log ‖2 * Complex.sin (lam / 2)‖ := by
      intro d hd1
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [den]; field_simp [hd_ne, hk_pos.ne']
    have h_le_low : ∀ᶠ (d : ℕ) in atTop, lowF d ≤
        Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖ / den d := by
      filter_upwards [hlow, eventually_ge_atTop (1 : ℕ)] with d hd hd1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hden_pos : 0 < den d := mul_pos (div_pos (pow_pos hd_pos 2) hk_pos) hM.2
      have hlog_le := Real.log_le_log (by positivity) hd
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_div one_ne_zero (by norm_num),
        Real.log_one, zero_sub, Real.log_exp, Real.log_zpow] at hlog_le
      push_cast at hlog_le; dsimp only [lowF]
      rw [le_div_iff₀ hden_pos, sub_mul, div_mul_cancel₀ _ hden_pos.ne', hmul_den d hd1]; linarith
    have h_le_high : ∀ᶠ (d : ℕ) in atTop,
        Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖ / den d ≤
          highF d := by
      filter_upwards [hlow, hhigh, eventually_ge_atTop (1 : ℕ)] with d hld hd hd1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hden_pos : 0 < den d := mul_pos (div_pos (pow_pos hd_pos 2) hk_pos) hM.2
      have hlog_le := Real.log_le_log (lt_of_lt_of_le (by positivity) hld) hd
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_zpow] at hlog_le
      push_cast at hlog_le; dsimp only [highF]
      rw [div_le_iff₀ hden_pos, add_mul, div_mul_cancel₀ _ hden_pos.ne', hmul_den d hd1]; linarith
    have h1_div : Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    let cDen : ℝ := (kappa : ℝ) / Real.log ‖2 * Complex.sin (lam / 2)‖
    have hlow_lim : Tendsto lowF atTop (𝓝 1) := by
      have ht : Tendsto (fun d : ℕ ↦
          (Real.log 2 + B' * (d : ℝ) ^ (5 / 3 : ℝ)) / den d) atTop (𝓝 0) := by
        simp_rw [show ∀ d : ℕ, (Real.log 2 + B' * (d : ℝ) ^ (5 / 3 : ℝ)) / den d =
            cDen * (Real.log 2 * (1 / (d : ℝ) ^ 2) +
              B' * ((d : ℝ) ^ (5 / 3 : ℝ) / (d : ℝ) ^ 2)) from fun d ↦ by
          dsimp only [den, cDen]; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, inv_div]; ring]
        simpa using ((h1_div.const_mul (Real.log 2)).add (hrpow_div.const_mul B')).const_mul cDen
      simpa using (tendsto_two_mul_gmax_sub_two_div_sq hkappa).sub ht
    have hhigh_lim : Tendsto highF atTop (𝓝 1) := by
      have ht : Tendsto (fun d : ℕ ↦
          (Real.log ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1) +
            B * (d : ℝ) ^ (5 / 3 : ℝ) + C) / den d) atTop (𝓝 0) := by
        simp_rw [show ∀ d : ℕ,
            (Real.log ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1) +
              B * (d : ℝ) ^ (5 / 3 : ℝ) + C) / den d =
            cDen * (Real.log ((castelnuovoMaxGenus kappa d + 1 : ℝ) + 1) / (d : ℝ) ^ 2 +
              B * ((d : ℝ) ^ (5 / 3 : ℝ) / (d : ℝ) ^ 2) + C * (1 / (d : ℝ) ^ 2)) from fun d ↦ by
          dsimp only [den, cDen]; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, inv_div]; ring]
        simpa using ((((tendsto_log_gmax_div_sq hkappa).add
          (hrpow_div.const_mul B)).add (h1_div.const_mul C))).const_mul cDen
      simpa using (tendsto_two_mul_gmax_sub_two_div_sq hkappa).add ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim h_le_low h_le_high
  refine ⟨(Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr hlog_div, ?_, div_pos hM.2 hk_pos⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    exact (mul_pos (div_pos (pow_pos hd_pos 2) hk_pos) hM.2).ne'
  · have heq : ∀ d : ℕ,
        Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖ / (d : ℝ) ^ 2 =
          (Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖ /
            (((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖)) *
            (Real.log ‖2 * Complex.sin (lam / 2)‖ / (kappa : ℝ)) := fun d ↦ by
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        let A := Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖
        let L := Real.log ‖2 * Complex.sin (lam / 2)‖
        have hL_ne : L ≠ 0 := hM.2.ne'
        change A / (d : ℝ) ^ 2 = (A / (((d : ℝ) ^ 2 / (kappa : ℝ)) * L)) * (L / (kappa : ℝ))
        field_simp [hd_ne, hk_pos.ne', hL_ne]
    simp_rw [heq]
    simpa using hlog_div.mul_const (Real.log ‖2 * Complex.sin (lam / 2)‖ / (kappa : ℝ))

/-- Automatic non-cancellation specialization of `fixedDegreeFreeEnergy_marino_asymptotics` along
`λ = π + i y` (`|y| ≥ 2`), where `2 sin(λ / 2) = 2 cosh(y / 2) > 0` is real so any nonnegative GV
table with `1 ≤ gv d (gmax(d))` satisfies `log ‖F_d(λ)‖ ~ (d² / κ) log(2 cosh(y / 2))`. -/
theorem fixedDegreeFreeEnergy_marino_of_re_eq_pi {kappa : ℕ} {gv : ℕ → ℕ → ℤ} {y : ℝ}
    (hkappa : 0 < kappa) (hy : 2 ≤ |y|)
    (hvan : ∀ d g, castelnuovoMaxGenus kappa d < g → gv d g = 0)
    (hgv_sub : ∃ B ≥ (0 : ℝ), ∀ᶠ (d : ℕ) in atTop, ∀ g ≤ castelnuovoMaxGenus kappa d,
      (Int.natAbs (gv d g) : ℝ) ≤ Real.exp (B * (d : ℝ) ^ (5 / 3 : ℝ)))
    (hgv_nn : ∀ᶠ (d : ℕ) in atTop, (∀ g ≤ castelnuovoMaxGenus kappa d, 0 ≤ gv d g) ∧
      1 ≤ gv d (castelnuovoMaxGenus kappa d)) :
    let lam : ℂ := (Real.pi : ℂ) + (y : ℂ) * Complex.I
    (fun d : ℕ ↦ Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖) ~[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2 / (kappa : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖) ∧
      Tendsto (fun d : ℕ ↦
          Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus kappa) gv d lam‖ / (d : ℝ) ^ 2)
        atTop (𝓝 (Real.log ‖2 * Complex.sin (lam / 2)‖ / (kappa : ℝ))) ∧
      0 < Real.log ‖2 * Complex.sin (lam / 2)‖ / (kappa : ℝ) := by
  intro lam
  have him : 2 ≤ |lam.im| := by simpa [lam] using hy
  have hsin_eq : 2 * Complex.sin (lam / 2) = ((2 * Real.cosh (y / 2) : ℝ) : ℂ) := by
    have hdiv : lam / 2 = ((Real.pi / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [lam]; push_cast; ring
    rw [hdiv, Complex.sin_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh]
    push_cast; ring
  refine fixedDegreeFreeEnergy_marino_asymptotics hkappa him hvan hgv_sub ⟨0, le_rfl, ?_⟩
  filter_upwards [hgv_nn] with d ⟨hnn, htop⟩
  let G := castelnuovoMaxGenus kappa d
  let r : ℝ := 2 * Real.cosh (y / 2)
  have hr_pos : 0 < r := mul_pos two_pos (Real.cosh_pos _)
  have hcast_sum : (∑ g ∈ Finset.range (G + 1), (gv d g : ℂ) * (2 * Complex.sin (lam / 2)) ^
      (2 * (g : ℤ) - 2)) =
      ((∑ g ∈ Finset.range (G + 1), (gv d g : ℝ) * r ^ (2 * (g : ℤ) - 2) : ℝ) : ℂ) := by
    rw [hsin_eq]; dsimp only [r]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_zpow,
      Complex.ofReal_ofNat]
  have hsum_ge : r ^ (2 * (G : ℤ) - 2) ≤
      ∑ g ∈ Finset.range (G + 1), (gv d g : ℝ) * r ^ (2 * (g : ℤ) - 2) := by
    have hmem : G ∈ Finset.range (G + 1) := Finset.mem_range.mpr (Nat.lt_succ_self G)
    have hsingle := Finset.single_le_sum (f := fun g : ℕ ↦ (gv d g : ℝ) * r ^ (2 * (g : ℤ) - 2))
      (fun g hg ↦ mul_nonneg (Int.cast_nonneg (hnn g (Finset.mem_range_succ_iff.mp hg)))
        (zpow_nonneg hr_pos.le _)) hmem
    have h1 : (1 : ℝ) ≤ (gv d G : ℝ) := by exact_mod_cast htop
    exact (le_mul_of_one_le_left (zpow_nonneg hr_pos.le _) h1).trans hsingle
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul, hcast_sum, hsin_eq, Complex.norm_real,
    Real.norm_of_nonneg hr_pos.le, Complex.norm_real,
    Real.norm_of_nonneg ((zpow_nonneg hr_pos.le _).trans hsum_ge)]
  exact hsum_ge

/-- Unconditional non-vacuity witness for `fixedDegreeFreeEnergy_marino_asymptotics` on the
quintic threefold `X5` at generic complex string coupling `λ = 5 + 25 i`. -/
theorem marino_fixedDegree_X5_witness :
    let gv : ℕ → ℕ → ℤ := fun d g ↦ if g ≤ castelnuovoMaxGenus X5.kappaNat d then 1 else 0
    let lam : ℂ := 5 + 25 * Complex.I
    (fun d : ℕ ↦ Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus X5.kappaNat) gv d lam‖)
      ~[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2 / (X5.kappaNat : ℝ)) * Real.log ‖2 * Complex.sin (lam / 2)‖) ∧
      Tendsto (fun d : ℕ ↦
          Real.log ‖fixedDegreeFreeEnergy (castelnuovoMaxGenus X5.kappaNat) gv d lam‖ / (d : ℝ) ^ 2)
        atTop (𝓝 (Real.log ‖2 * Complex.sin (lam / 2)‖ / (X5.kappaNat : ℝ))) ∧
      0 < Real.log ‖2 * Complex.sin (lam / 2)‖ / (X5.kappaNat : ℝ) := by
  intro gv lam
  have him : 2 ≤ |lam.im| := by simp [lam]; norm_num
  have hM := one_lt_norm_two_mul_sin_div_two him
  have hM_gt2 : 2 < ‖2 * Complex.sin (lam / 2)‖ := by
    have hlow := log_norm_two_mul_sin_div_two_lower him
    have hlog2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
    rw [show |lam.im| = 25 by simp [lam]] at hlow
    exact (Real.log_lt_log_iff (by norm_num) (lt_trans zero_lt_one hM.1)).mp (by linarith)
  refine fixedDegreeFreeEnergy_marino_asymptotics X5.kappaNat_pos him
    (fun d g hg ↦ by dsimp only [gv]; exact ite_eq_right (not_le.mpr hg))
    ⟨0, le_rfl, Eventually.of_forall fun d g hg ↦ by dsimp only [gv]; rw [ite_eq_left hg]; simp⟩
    ⟨1, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd1
  let G : ℕ := castelnuovoMaxGenus X5.kappaNat d
  let w : ℂ := 2 * Complex.sin (lam / 2)
  have hsum_eq : (∑ g ∈ Finset.range (G + 1), (gv d g : ℂ) * w ^ (2 * (g : ℤ) - 2)) =
      w ^ (2 * (G : ℤ) - 2) + ∑ g ∈ Finset.range G, w ^ (2 * (g : ℤ) - 2) := by
    rw [Finset.sum_range_succ, add_comm]
    refine congrArg₂ (· + ·) (by dsimp only [gv, G]; rw [ite_eq_left le_rfl]; simp)
      (Finset.sum_congr rfl fun g hg ↦ ?_)
    dsimp only [gv, G] at hg ⊢; rw [ite_eq_left (Finset.mem_range.mp hg).le]; simp
  have htail_le : ‖∑ g ∈ Finset.range G, w ^ (2 * (g : ℤ) - 2)‖ ≤
      (1 / 3 : ℝ) * ‖w‖ ^ (2 * (G : ℤ) - 2) := by
    have hnorm : ‖∑ g ∈ Finset.range G, w ^ (2 * (g : ℤ) - 2)‖ ≤
        ‖w‖ ^ (-2 : ℤ) * ∑ g ∈ Finset.range G, (‖w‖ ^ 2) ^ g := by
      refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [norm_zpow, show 2 * (g : ℤ) - 2 = (-2 : ℤ) + (2 * g : ℕ) by omega,
        zpow_add₀ (lt_trans (by norm_num) hM_gt2).ne', zpow_natCast, pow_mul]
    have hgeom : ∑ g ∈ Finset.range G, (‖w‖ ^ 2) ^ g = ((‖w‖ ^ 2) ^ G - 1) / (‖w‖ ^ 2 - 1) :=
      geom_sum_eq (by nlinarith : ‖w‖ ^ 2 ≠ 1) G
    have h3 : (3 : ℝ) ≤ ‖w‖ ^ 2 - 1 := by nlinarith
    have hgeom_le : ((‖w‖ ^ 2) ^ G - 1) / (‖w‖ ^ 2 - 1) ≤ (1 / 3 : ℝ) * (‖w‖ ^ 2) ^ G := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (sq_nonneg ‖w‖) G]
    have hcomb : ‖w‖ ^ (-2 : ℤ) * ((1 / 3 : ℝ) * (‖w‖ ^ 2) ^ G) =
        (1 / 3 : ℝ) * ‖w‖ ^ (2 * (G : ℤ) - 2) := by
      rw [← pow_mul, ← zpow_natCast, mul_left_comm,
        ← zpow_add₀ (lt_trans (by norm_num) hM_gt2).ne',
        show (-2 : ℤ) + ((2 * G : ℕ) : ℤ) = 2 * (G : ℤ) - 2 by omega]
    exact hnorm.trans
      ((mul_le_mul_of_nonneg_left (hgeom ▸ hgeom_le) (by positivity)).trans_eq hcomb)
  have hexp_le : Real.exp (-1 * (d : ℝ) ^ (5 / 3 : ℝ)) ≤ 2 / 3 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) ^ (5 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hd1) (by norm_num)
    have h1 : Real.exp (-1 * (d : ℝ) ^ (5 / 3 : ℝ)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1 : ℝ) < 2 / 3 := by
      rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith)
    linarith
  rw [hsum_eq]
  have hrev := norm_sub_norm_le
    (w ^ (2 * (G : ℤ) - 2)) (-∑ g ∈ Finset.range G, w ^ (2 * (g : ℤ) - 2))
  rw [sub_neg_eq_add, norm_neg, norm_zpow] at hrev
  exact (mul_le_mul_of_nonneg_right hexp_le (by positivity)).trans (by linarith)

end AppendixC

end Papers.arxiv_2605_19552
