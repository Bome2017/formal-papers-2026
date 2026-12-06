module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral
public import Papers.arxiv_2608_13164.Eigenproblem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Order.IntermediateValue

/-!
# Purely Imaginary Eigenvalue Roots of the MCV Transcendental Equation

This module formalizes the analytic core of Appendix A.1 (`Imaginary eigenvalues`) of Mátyás
Szücs and Tamás Fülöp, *Exact analytical solution for the non-selfadjoint problem of
Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition*
(`arXiv:2608.13164v1`, lines 1720--1831), verified under standard Lean axioms:

* The purely imaginary root function `imagRootFn` (`g(β)`) obtained under `ω = i β`, its
  smoothness, Maclaurin series, termwise derivative series, and asymptotic behavior at `+∞`.
* Separating parameters `sepEps1`, `sepEps2`, `sepEps3`, boundary cases `ε = ±1` and `ε = 0`, and
  complete monotonicity properties on `[0, ∞)`.
* Unimodality in the intermediate negative regime `sepEps2 Bi < ε < 0` and slope sign-change on
  `ε = sepEps3 Bi` for `1 < Bi < 3` (with the 5-regime classification and Appendix A.1 errata
  counterexamples in `ImaginaryRootsRegimes`).
-/

public section

namespace Papers.arxiv_2608_13164

open Filter Set
open scoped Topology

/-! ### Imaginary root function `imagRootFn` and bridge to `omegaTranscendental` -/

/-- Purely imaginary transcendental root function
`g(β; ε) = (1 - ε cosh β) - Bi (1 + ε) sinhc β` obtained from `f(i β)`. -/
@[nolint defsWithUnderscore]
noncomputable def imagRootFn (Bi ε β : ℝ) : ℝ :=
  (1 - ε * Real.cosh β) - Bi * (1 + ε) * Real.sinhc β

/-- Unapplied definition of `imagRootFn`. -/
theorem imagRootFn_def (Bi ε : ℝ) :
    imagRootFn Bi ε = fun β ↦ (1 - ε * Real.cosh β) - Bi * (1 + ε) * Real.sinhc β := by
  rfl

/-- Evaluation formula for `imagRootFn`. -/
@[simp]
theorem imagRootFn_apply (Bi ε β : ℝ) :
    imagRootFn Bi ε β = (1 - ε * Real.cosh β) - Bi * (1 + ε) * Real.sinhc β := by
  rfl

/-- Away from `0`, `imagRootFn` simplifies to `(1 - ε cosh β) - Bi (1 + ε) (sinh β / β)`. -/
theorem imagRootFn_eq_of_ne_zero {Bi ε β : ℝ} (hβ : β ≠ 0) :
    imagRootFn Bi ε β = (1 - ε * Real.cosh β) - Bi * (1 + ε) * (Real.sinh β / β) := by
  rw [imagRootFn_apply, Real.sinhc_of_ne_zero hβ]

/-- Even parity `imagRootFn Bi ε (-β) = imagRootFn Bi ε β`. -/
theorem imagRootFn_even (Bi ε β : ℝ) : imagRootFn Bi ε (-β) = imagRootFn Bi ε β := by
  simp [imagRootFn_apply]

/-- Evenness predicate `Function.Even (imagRootFn Bi ε)`. -/
theorem even_imagRootFn (Bi ε : ℝ) : Function.Even (imagRootFn Bi ε) :=
  imagRootFn_even Bi ε

/-- Initial value at the origin: `imagRootFn Bi ε 0 = 1 - Bi - ε * (1 + Bi)`. -/
theorem imagRootFn_zero (Bi ε : ℝ) : imagRootFn Bi ε 0 = 1 - Bi - ε * (1 + Bi) := by
  simp only [imagRootFn_apply, Real.cosh_zero, mul_one, Real.sinhc_zero]; ring

/-- Sign criterion at `β = 0`: `0 < imagRootFn Bi ε 0 ↔ ε < (1 - Bi) / (1 + Bi)` for `0 < Bi`. -/
theorem imagRootFn_zero_pos_iff {Bi : ℝ} (hBi : 0 < Bi) (ε : ℝ) :
    0 < imagRootFn Bi ε 0 ↔ ε < (1 - Bi) / (1 + Bi) := by
  rw [imagRootFn_zero, lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

/-- Nonnegativity criterion at `β = 0`: `0 ≤ imagRootFn Bi ε 0 ↔ ε ≤ (1 - Bi) / (1 + Bi)`. -/
theorem imagRootFn_zero_nonneg_iff {Bi : ℝ} (hBi : 0 < Bi) (ε : ℝ) :
    0 ≤ imagRootFn Bi ε 0 ↔ ε ≤ (1 - Bi) / (1 + Bi) := by
  rw [imagRootFn_zero, le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

/-- Negativity criterion at `β = 0`: `imagRootFn Bi ε 0 < 0 ↔ (1 - Bi) / (1 + Bi) < ε`. -/
theorem imagRootFn_zero_neg_iff {Bi : ℝ} (hBi : 0 < Bi) (ε : ℝ) :
    imagRootFn Bi ε 0 < 0 ↔ (1 - Bi) / (1 + Bi) < ε := by
  rw [imagRootFn_zero, div_lt_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

/-- Along the purely imaginary axis `ω = i β`, `omegaTranscendental Bi ε (I * β)` matches
`imagRootFn Bi ε β` for all `β ≠ 0`. -/
theorem omegaTranscendental_I_mul_eq {Bi ε β : ℝ} (hβ : β ≠ 0) :
    omegaTranscendental Bi ε (Complex.I * β) = ((imagRootFn Bi ε β : ℝ) : ℂ) := by
  have hcos : Complex.cos (Complex.I * (β : ℂ)) = ((Real.cosh β : ℝ) : ℂ) := by
    rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hsin : Complex.sin (Complex.I * (β : ℂ)) = ((Real.sinh β : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hdiv : Complex.sin (Complex.I * (β : ℂ)) / (Complex.I * (β : ℂ)) =
      ((Real.sinh β / β : ℝ) : ℂ) := by
    rw [hsin, Complex.ofReal_div]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    field_simp
  rw [omegaTranscendental_apply, hcos, hdiv, imagRootFn_eq_of_ne_zero hβ]
  push_cast; ring

/-- Along the purely imaginary axis `ω = i β`, `(omegaTranscendental Bi ε (I * β)).im = 0`
identically for all `Bi, ε, β : ℝ` (`imagRootFn` is the real part, not imaginary part). -/
theorem omegaTranscendental_I_mul_im_eq_zero (Bi ε β : ℝ) :
    (omegaTranscendental Bi ε (Complex.I * β)).im = 0 := by
  by_cases hβ : β = 0
  · subst hβ
    simp [omegaTranscendental_apply]
  · rw [omegaTranscendental_I_mul_eq hβ, Complex.ofReal_im]

/-- Equivalence between purely imaginary roots `ν = i (β / 2)` of `transcendentalEq τHat Bi` and
real roots `β ≠ 0` of `imagRootFn Bi (epsParam τHat Bi) β = 0` for `τHat ≥ 0`. -/
theorem transcendentalEq_I_mul_half_iff {τHat Bi β : ℝ} (hτ : 0 ≤ τHat) (hβ : β ≠ 0) :
    transcendentalEq τHat Bi (Complex.I * (β / 2)) = 0 ↔
      imagRootFn Bi (epsParam τHat Bi) β = 0 := by
  have hν : Complex.I * ((β : ℂ) / 2) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hβ) two_ne_zero)
  have htwo : (2 : ℂ) * (Complex.I * ((β : ℂ) / 2)) = Complex.I * (β : ℂ) := by ring
  rw [← omegaTranscendental_two_mul_eq_zero_iff hτ hν, htwo, omegaTranscendental_I_mul_eq hβ,
    Complex.ofReal_eq_zero]

/-- Purely imaginary half-plane membership `InRootHalfPlane (I * (β / 2))` for `0 < β`. -/
theorem inRootHalfPlane_I_mul_half {β : ℝ} (hβ : 0 < β) :
    InRootHalfPlane (Complex.I * (β / 2)) := by
  rw [inRootHalfPlane_iff]
  exact Or.inr ⟨by simp, by simp [half_pos hβ]⟩

/-! ### Taylor expansion, smoothness, derivatives, and asymptotic limits -/

/-- Maclaurin series expansion of `imagRootFn Bi ε` around `0`. -/
theorem hasSum_imagRootFn (Bi ε β : ℝ) :
    HasSum (fun k : ℕ ↦ -(((1 + 2 * ((k + 1 : ℕ) : ℝ) + Bi) * ε + Bi) /
        ((2 * (k + 1) + 1).factorial : ℝ)) * β ^ (2 * (k + 1)))
      (imagRootFn Bi ε β - imagRootFn Bi ε 0) := by
  have hc : HasSum (fun k : ℕ ↦ β ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
      (Real.cosh β - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh β)
    simpa [Finset.sum_range_one] using h
  have hs : HasSum (fun k : ℕ ↦ β ^ (2 * (k + 1)) / ((2 * (k + 1) + 1).factorial : ℝ))
      (Real.sinhc β - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_sinhc β)
    simpa [Finset.sum_range_one] using h
  have hcomb := (hc.mul_left (-ε)).add (hs.mul_left (-Bi * (1 + ε)))
  have hval : -ε * (Real.cosh β - 1) + -Bi * (1 + ε) * (Real.sinhc β - 1) =
      imagRootFn Bi ε β - imagRootFn Bi ε 0 := by
    rw [imagRootFn_apply, imagRootFn_zero]; ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
      (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * (k + 1)).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]; field_simp; ring

/-- Smoothness `ContDiff ℝ n (imagRootFn Bi ε)` for every order `n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_imagRootFn (Bi ε : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (imagRootFn Bi ε) :=
  (contDiff_const.sub (contDiff_const.mul Real.contDiff_cosh)).sub
    (contDiff_const.mul Real.contDiff_sinhc)

/-- Continuity of `imagRootFn Bi ε`. -/
@[fun_prop]
theorem continuous_imagRootFn (Bi ε : ℝ) : Continuous (imagRootFn Bi ε) :=
  (contDiff_imagRootFn Bi ε (n := 0)).continuous

/-- Differentiability of `imagRootFn Bi ε`. -/
@[fun_prop]
theorem differentiable_imagRootFn (Bi ε : ℝ) : Differentiable ℝ (imagRootFn Bi ε) :=
  (contDiff_imagRootFn Bi ε (n := 1)).differentiable one_ne_zero

/-- Derivative of `imagRootFn Bi ε` away from `0`. -/
theorem hasDerivAt_imagRootFn_of_ne_zero (Bi ε : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    HasDerivAt (imagRootFn Bi ε)
      (-ε * Real.sinh β - Bi * (1 + ε) * ((β * Real.cosh β - Real.sinh β) / β ^ 2)) β := by
  rw [imagRootFn_def]
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - ε * Real.cosh x) (-ε * Real.sinh β) β := by
    simpa using ((Real.hasDerivAt_cosh β).const_mul ε).const_sub 1
  have hd2 : HasDerivAt (fun x : ℝ ↦ Bi * (1 + ε) * Real.sinhc x)
      (Bi * (1 + ε) * ((β * Real.cosh β - Real.sinh β) / β ^ 2)) β :=
    (Real.hasDerivAt_sinhc_of_ne_zero hβ).const_mul (Bi * (1 + ε))
  exact hd1.sub hd2

/-- Derivative of `imagRootFn Bi ε` at `0` vanishes identically. -/
theorem hasDerivAt_imagRootFn_zero (Bi ε : ℝ) : HasDerivAt (imagRootFn Bi ε) 0 0 := by
  rw [imagRootFn_def]
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - ε * Real.cosh x) 0 0 := by
    simpa using ((Real.hasDerivAt_cosh 0).const_mul ε).const_sub 1
  have hd2 : HasDerivAt (fun x : ℝ ↦ Bi * (1 + ε) * Real.sinhc x) 0 0 := by
    simpa using (Real.hasDerivAt_sinhc_zero.const_mul (Bi * (1 + ε)))
  simpa only [sub_zero] using hd1.fun_sub hd2

/-- Pointwise derivative `deriv (imagRootFn Bi ε) 0 = 0`. -/
@[simp]
theorem deriv_imagRootFn_zero (Bi ε : ℝ) : deriv (imagRootFn Bi ε) 0 = 0 :=
  (hasDerivAt_imagRootFn_zero Bi ε).deriv

/-- Continuity of `deriv (imagRootFn Bi ε)`. -/
@[fun_prop]
theorem continuous_deriv_imagRootFn (Bi ε : ℝ) : Continuous (deriv (imagRootFn Bi ε)) :=
  (contDiff_imagRootFn Bi ε (n := 1)).continuous_deriv le_rfl

private theorem hasSum_deriv_sinhc_of_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    HasSum (fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ)) / ((2 * (k + 1) + 1).factorial : ℝ) *
        β ^ (2 * k + 1)) ((β * Real.cosh β - Real.sinh β) / β ^ 2) := by
  have hc : HasSum (fun n : ℕ ↦ β ^ (2 * n + 1) / ((2 * n).factorial : ℝ)) (β * Real.cosh β) := by
    refine ((Real.hasSum_cosh β).mul_left β).congr_fun fun n ↦ ?_
    rw [pow_succ', mul_div_assoc]
  have hsub := hc.sub (Real.hasSum_sinh β)
  have hshift : HasSum (fun k : ℕ ↦
      β ^ (2 * (k + 1) + 1) / ((2 * (k + 1)).factorial : ℝ) -
        β ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ))
      (β * Real.cosh β - Real.sinh β) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsub
    simpa [Finset.sum_range_one] using h
  have hmul := hshift.mul_left (β ^ 2)⁻¹
  rw [inv_mul_eq_div] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
      (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * (k + 1)).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow : β ^ (2 * (k + 1) + 1) = β ^ 2 * β ^ (2 * k + 1) := by ring
  have hne1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, hpow]; field_simp; ring

/-- Termwise Maclaurin power series for `deriv (imagRootFn Bi ε) β` at every `β : ℝ`. -/
theorem hasSum_deriv_imagRootFn (Bi ε β : ℝ) :
    HasSum (fun k : ℕ ↦ -((2 * ((k + 1 : ℕ) : ℝ) *
        ((1 + 2 * ((k + 1 : ℕ) : ℝ) + Bi) * ε + Bi)) /
        ((2 * (k + 1) + 1).factorial : ℝ)) * β ^ (2 * k + 1))
      (deriv (imagRootFn Bi ε) β) := by
  by_cases hβ : β = 0
  · subst hβ
    rw [deriv_imagRootFn_zero]
    convert hasSum_zero with k
    simp [zero_pow (Nat.succ_ne_zero (2 * k))]
  · rw [(hasDerivAt_imagRootFn_of_ne_zero Bi ε hβ).deriv]
    have hs1 := (Real.hasSum_sinh β).mul_left (-ε)
    have hs2 := (hasSum_deriv_sinhc_of_ne_zero hβ).mul_left (-Bi * (1 + ε))
    have hcomb := hs1.add hs2
    have hval : -ε * Real.sinh β + -Bi * (1 + ε) * ((β * Real.cosh β - Real.sinh β) / β ^ 2) =
        -ε * Real.sinh β - Bi * (1 + ε) * ((β * Real.cosh β - Real.sinh β) / β ^ 2) := by ring
    rw [hval] at hcomb
    refine hcomb.congr_fun fun k ↦ ?_
    have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ)) * ((2 * k + 1).factorial : ℝ) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by ring
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]; push_cast; ring
    have hne1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (2 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hne3 : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]; field_simp; ring

/-- Asymptotic divergence `imagRootFn Bi ε β → +∞` as `β → +∞` when `-1 ≤ ε < 0`. -/
theorem tendsto_imagRootFn_atTop_pos (Bi : ℝ) {ε : ℝ} (hε1 : -1 ≤ ε) (hε0 : ε < 0) :
    Tendsto (imagRootFn Bi ε) atTop atTop := by
  have hneg : 0 < -ε := neg_pos.mpr hε0
  have hcosh_top : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono (fun β ↦ ?_) (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-β)]
  refine tendsto_atTop_mono' _ ?_ (hcosh_top.const_mul_atTop (half_pos hneg))
  filter_upwards [eventually_ge_atTop (max 1 (2 * |Bi| * (1 + ε) / (-ε)))] with β hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hβ)
  have h1e : 0 ≤ 1 + ε := by linarith
  have hsinhc_le : Real.sinhc β ≤ Real.cosh β / β := by
    rw [Real.sinhc_of_ne_zero hβ_pos.ne']
    exact div_le_div_of_nonneg_right (Real.sinh_lt_cosh (x := β)).le hβ_pos.le
  have hbi_bound : Bi * (1 + ε) * Real.sinhc β ≤ (-ε / 2) * Real.cosh β := by
    have hmul_le : 2 * |Bi| * (1 + ε) ≤ β * -ε :=
      (div_le_iff₀ hneg).mp ((le_max_right _ _).trans hβ)
    calc Bi * (1 + ε) * Real.sinhc β
        ≤ |Bi| * (1 + ε) * (Real.cosh β / β) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Bi) h1e)
            (Real.sinhc_pos β).le).trans
            (mul_le_mul_of_nonneg_left hsinhc_le (mul_nonneg (abs_nonneg Bi) h1e))
      _ = (|Bi| * (1 + ε) / β) * Real.cosh β := by ring
      _ ≤ (-ε / 2) * Real.cosh β := mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ hβ_pos zero_lt_two).mpr (by linarith)) (Real.cosh_pos β).le
  rw [imagRootFn_apply]; linarith

/-- Asymptotic divergence `imagRootFn Bi ε β → -∞` as `β → +∞` when `0 ≤ ε` and `0 < Bi`. -/
theorem tendsto_imagRootFn_atTop_neg {Bi ε : ℝ} (hε : 0 ≤ ε) (hBi : 0 < Bi) :
    Tendsto (imagRootFn Bi ε) atTop atBot := by
  have hexp_div : Tendsto (fun β : ℝ ↦ Real.exp β / β) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  have hsinhc_top : Tendsto Real.sinhc atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_atTop_add_const_right _ (-1) hexp_div).atTop_div_const zero_lt_two)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    rw [Real.sinhc_of_ne_zero hβ_pos.ne', Real.sinh_eq]
    have hdiv_le : Real.exp (-β) / β ≤ 1 :=
      (div_le_one hβ_pos).mpr ((Real.exp_le_one_iff.mpr (by linarith)).trans hβ)
    calc (Real.exp β / β - 1) / 2 ≤ (Real.exp β / β - Real.exp (-β) / β) / 2 := by linarith
      _ = (Real.exp β - Real.exp (-β)) / 2 / β := by ring
  have hneg_bot : Tendsto (fun β : ℝ ↦ -(Bi * (1 + ε) * Real.sinhc β)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hsinhc_top.const_mul_atTop (mul_pos hBi (by linarith)))
  have hscale : Tendsto (fun β : ℝ ↦ 1 - Bi * (1 + ε) * Real.sinhc β) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ (1 : ℝ) hneg_bot
  refine tendsto_atBot_mono (fun β ↦ ?_) hscale
  rw [imagRootFn_apply]; linarith [mul_nonneg hε (Real.cosh_pos β).le]

/-! ### Separating parameters, boundary cases `ε = ±1`, `ε = 0`, and monotonicity -/

/-- First separating parameter `ε₁ = 0`. -/
@[nolint defsWithUnderscore]
def sepEps1 : ℝ := 0

/-- Second separating parameter `ε₂(Bi) = -Bi / (3 + Bi)`. -/
@[nolint defsWithUnderscore]
noncomputable def sepEps2 (Bi : ℝ) : ℝ := -Bi / (3 + Bi)

/-- Third separating parameter `ε₃(Bi) = (1 - Bi) / (1 + Bi)`. -/
@[nolint defsWithUnderscore]
noncomputable def sepEps3 (Bi : ℝ) : ℝ := (1 - Bi) / (1 + Bi)

/-- Evaluation formula for `sepEps1`. -/
@[simp]
theorem sepEps1_apply : sepEps1 = 0 := by rfl

/-- Evaluation formula for `sepEps2`. -/
@[simp]
theorem sepEps2_apply (Bi : ℝ) : sepEps2 Bi = -Bi / (3 + Bi) := by rfl

/-- Evaluation formula for `sepEps3`. -/
@[simp]
theorem sepEps3_apply (Bi : ℝ) : sepEps3 Bi = (1 - Bi) / (1 + Bi) := by rfl

/-- Bounds `-1 < sepEps2 Bi < 0` for `Bi > 0`. -/
theorem sepEps2_mem_Ioo {Bi : ℝ} (hBi : 0 < Bi) : sepEps2 Bi ∈ Ioo (-1) 0 := by
  have hden : 0 < 3 + Bi := by linarith
  rw [mem_Ioo, sepEps2_apply, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨by linarith, by linarith⟩

/-- Bounds `-1 < sepEps3 Bi < 1` for `Bi > 0`. -/
theorem sepEps3_mem_Ioo {Bi : ℝ} (hBi : 0 < Bi) : sepEps3 Bi ∈ Ioo (-1) 1 := by
  have hden : 0 < 1 + Bi := by linarith
  rw [mem_Ioo, sepEps3_apply, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨by linarith, by linarith⟩

/-- Initial value `imagRootFn Bi sepEps1 0 = 1 - Bi`. -/
theorem imagRootFn_sepEps1_zero (Bi : ℝ) : imagRootFn Bi sepEps1 0 = 1 - Bi := by
  simp

/-- Initial value `imagRootFn Bi (sepEps2 Bi) 0 = (3 - Bi) / (3 + Bi)`. -/
theorem imagRootFn_sepEps2_zero {Bi : ℝ} (hBi : Bi ≠ -3) :
    imagRootFn Bi (sepEps2 Bi) 0 = (3 - Bi) / (3 + Bi) := by
  have hden : 3 + Bi ≠ 0 := by intro h; apply hBi; linarith
  rw [imagRootFn_zero, sepEps2_apply]; field_simp; ring

/-- Initial value `imagRootFn Bi (sepEps3 Bi) 0 = 0` for `Bi ≠ -1`. -/
theorem imagRootFn_sepEps3_zero {Bi : ℝ} (hBi : Bi ≠ -1) :
    imagRootFn Bi (sepEps3 Bi) 0 = 0 := by
  have hden : 1 + Bi ≠ 0 := by intro h; apply hBi; linarith
  rw [imagRootFn_zero, sepEps3_apply]; field_simp; ring

/-- Regime 1 ordering (`0 < Bi < 1`): `sepEps2 Bi < sepEps1 < sepEps3 Bi`. -/
theorem sepEps_order_regime1 {Bi : ℝ} (hBi0 : 0 < Bi) (hBi1 : Bi < 1) :
    sepEps2 Bi < sepEps1 ∧ sepEps1 < sepEps3 Bi :=
  ⟨(sepEps2_mem_Ioo hBi0).2, div_pos (by linarith) (by linarith)⟩

/-- Regime 2 ordering (`Bi = 1`): `sepEps2 1 < sepEps3 1 = sepEps1`. -/
theorem sepEps_order_regime2 : sepEps2 1 < sepEps3 1 ∧ sepEps3 1 = sepEps1 := by
  norm_num [sepEps1, sepEps2, sepEps3]

/-- Regime 3 ordering (`1 < Bi < 3`): `sepEps2 Bi < sepEps3 Bi < sepEps1`. -/
theorem sepEps_order_regime3 {Bi : ℝ} (hBi1 : 1 < Bi) (hBi3 : Bi < 3) :
    sepEps2 Bi < sepEps3 Bi ∧ sepEps3 Bi < sepEps1 := by
  refine ⟨?_, ?_⟩
  · rw [sepEps2_apply, sepEps3_apply, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [sepEps3_apply, sepEps1_apply, div_lt_iff₀ (by linarith)]; linarith

/-- Regime 4 ordering (`Bi = 3`): `sepEps2 3 = sepEps3 3 < sepEps1`. -/
theorem sepEps_order_regime4 : sepEps2 3 = sepEps3 3 ∧ sepEps3 3 < sepEps1 := by
  norm_num [sepEps1, sepEps2, sepEps3]

/-- Regime 5 ordering (`Bi > 3`): `sepEps3 Bi < sepEps2 Bi < sepEps1`. -/
theorem sepEps_order_regime5 {Bi : ℝ} (hBi3 : 3 < Bi) :
    sepEps3 Bi < sepEps2 Bi ∧ sepEps2 Bi < sepEps1 := by
  refine ⟨?_, (sepEps2_mem_Ioo (by linarith)).2⟩
  rw [sepEps3_apply, sepEps2_apply, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Negative slope for all `β > 0` when `0 ≤ ε` and `Bi > 0`. -/
theorem deriv_imagRootFn_neg_of_nonneg {Bi ε β : ℝ} (hε : 0 ≤ ε) (hBi : 0 < Bi) (hβ : 0 < β) :
    deriv (imagRootFn Bi ε) β < 0 := by
  rw [(hasDerivAt_imagRootFn_of_ne_zero Bi ε hβ.ne').deriv]
  have h2 : 0 < iteratedDeriv 2 Real.hyperbolicSineIntegral β :=
    Real.iteratedDeriv_hyperbolicSineIntegral_pos_of_pos (by norm_num) hβ
  rw [Real.iteratedDeriv_hyperbolicSineIntegral_two_of_ne_zero hβ.ne'] at h2
  have hsinhc_deriv_pos : 0 < (β * Real.cosh β - Real.sinh β) / β ^ 2 := by
    have heq : (β * Real.cosh β - Real.sinh β) / β ^ 2 =
        Real.cosh β / β - Real.sinh β / β ^ 2 := by field_simp
    rwa [heq]
  have h1 : 0 ≤ ε * Real.sinh β := mul_nonneg hε (Real.sinh_pos_iff.mpr hβ).le
  have hprod : 0 < Bi * (1 + ε) * ((β * Real.cosh β - Real.sinh β) / β ^ 2) :=
    mul_pos (mul_pos hBi (by linarith)) hsinhc_deriv_pos
  linarith

/-- Strict antitonicity on `[0, ∞)` when `0 ≤ ε` and `Bi > 0`. -/
theorem strictAntiOn_imagRootFn_of_nonneg {Bi ε : ℝ} (hε : 0 ≤ ε) (hBi : 0 < Bi) :
    StrictAntiOn (imagRootFn Bi ε) (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_imagRootFn Bi ε).continuousOn fun β hβ ↦ by
    rw [interior_Ici] at hβ; exact deriv_imagRootFn_neg_of_nonneg hε hBi hβ

/-- Closed-form Taylor coefficient evaluation at `ε = sepEps2 Bi`:
`((1 + 2(k+1) + Bi) * sepEps2 Bi + Bi) = -2 * Bi * k / (3 + Bi)`. -/
theorem imagRootFn_sepEps2_coeff {Bi : ℝ} (hBi : Bi ≠ -3) (k : ℕ) :
    (1 + 2 * ((k + 1 : ℕ) : ℝ) + Bi) * sepEps2 Bi + Bi = -2 * Bi * (k : ℝ) / (3 + Bi) := by
  have hden : 3 + Bi ≠ 0 := by intro h; apply hBi; linarith
  rw [sepEps2_apply]; push_cast; field_simp; ring

private noncomputable def imagRootDerivCoeff (Bi ε : ℝ) (k : ℕ) : ℝ :=
  -((2 * ((k + 1 : ℕ) : ℝ) * ((1 + 2 * ((k + 1 : ℕ) : ℝ) + Bi) * ε + Bi)) /
    ((2 * (k + 1) + 1).factorial : ℝ))

/-- Positive slope for all `β > 0` when `ε ≤ sepEps2 Bi` (including `-1 ≤ ε ≤ sepEps2 Bi`) and
`Bi > 0`. -/
theorem deriv_imagRootFn_pos_of_le_sepEps2 {Bi ε β : ℝ} (hε2 : ε ≤ sepEps2 Bi)
    (hBi : 0 < Bi) (hβ : 0 < β) : 0 < deriv (imagRootFn Bi ε) β := by
  have hs := hasSum_deriv_imagRootFn Bi ε β
  have hc0 : (3 + Bi) * ε + Bi ≤ 0 := by
    linarith [(le_div_iff₀ (by linarith : 0 < 3 + Bi)).mp (by simpa [sepEps2_apply] using hε2)]
  have hε_neg : ε < 0 := lt_of_le_of_lt hε2 (sepEps2_mem_Ioo hBi).2
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ imagRootDerivCoeff Bi ε k * β ^ (2 * k + 1) := fun k ↦ by
    have hk1 : (3 + Bi) ≤ 1 + 2 * ((k + 1 : ℕ) : ℝ) + Bi := by push_cast; linarith
    have hk_le : (1 + 2 * ((k + 1 : ℕ) : ℝ) + Bi) * ε + Bi ≤ 0 := by
      linarith [mul_le_mul_of_nonpos_right hk1 hε_neg.le]
    have hnum : 0 ≤ -(2 * ((k + 1 : ℕ) : ℝ) * ((1 + 2 * ((k + 1 : ℕ) : ℝ) + Bi) * ε + Bi)) := by
      nlinarith [show (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) by positivity]
    dsimp [imagRootDerivCoeff]; rw [← neg_div]
    exact mul_nonneg (div_nonneg hnum (Nat.cast_nonneg _)) (pow_nonneg hβ.le _)
  have h1_pos : 0 < imagRootDerivCoeff Bi ε 1 * β ^ (2 * 1 + 1) := by
    have h1 : (1 + 2 * ((1 + 1 : ℕ) : ℝ) + Bi) * ε + Bi < 0 := by push_cast; linarith
    have hnum : 0 < -(2 * ((1 + 1 : ℕ) : ℝ) * ((1 + 2 * ((1 + 1 : ℕ) : ℝ) + Bi) * ε + Bi)) := by
      nlinarith [show (0 : ℝ) < 2 * ((1 + 1 : ℕ) : ℝ) by positivity]
    dsimp [imagRootDerivCoeff]; rw [← neg_div]
    exact mul_pos (div_pos hnum (Nat.cast_pos.mpr (Nat.factorial_pos _))) (pow_pos hβ _)
  rw [← hs.tsum_eq]
  exact hs.summable.tsum_pos hterm_nonneg 1 h1_pos

/-- Strict monotonicity on `[0, ∞)` when `ε ≤ sepEps2 Bi` (including `-1 ≤ ε ≤ sepEps2 Bi`) and
`Bi > 0`. -/
theorem strictMonoOn_imagRootFn_of_le_sepEps2 {Bi ε : ℝ} (hε2 : ε ≤ sepEps2 Bi) (hBi : 0 < Bi) :
    StrictMonoOn (imagRootFn Bi ε) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_imagRootFn Bi ε).continuousOn fun β hβ ↦ by
    rw [interior_Ici] at hβ; exact deriv_imagRootFn_pos_of_le_sepEps2 hε2 hBi hβ

/-- Boundary case `ε = 1`: `imagRootFn Bi 1` is strictly decreasing, negative on `[0, ∞)`,
and has no positive roots. -/
theorem imagRootFn_one_no_roots {Bi : ℝ} (hBi : 0 < Bi) :
    StrictAntiOn (imagRootFn Bi 1) (Ici 0) ∧
      (∀ β ≥ 0, imagRootFn Bi 1 β < 0) ∧
      {β : ℝ | 0 < β ∧ imagRootFn Bi 1 β = 0} = ∅ := by
  have hanti : StrictAntiOn (imagRootFn Bi 1) (Ici 0) :=
    strictAntiOn_imagRootFn_of_nonneg zero_le_one hBi
  have h0 : imagRootFn Bi 1 0 < 0 := by simp; linarith
  have hneg : ∀ β ≥ 0, imagRootFn Bi 1 β < 0 := fun β hβ ↦
    (eq_or_lt_of_le hβ).elim (fun h ↦ h ▸ h0) fun hp ↦ (hanti self_mem_Ici hβ hp).trans h0
  refine ⟨hanti, hneg, ?_⟩
  ext β; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  exact fun hβ ↦ (hneg β hβ.le).ne

/-- Boundary case `ε = -1`: `imagRootFn Bi (-1)` is strictly increasing, strictly positive on `ℝ`,
and has no positive roots. -/
theorem imagRootFn_neg_one_no_roots (Bi : ℝ) :
    StrictMonoOn (imagRootFn Bi (-1)) (Ici 0) ∧
      (∀ β : ℝ, 0 < imagRootFn Bi (-1) β) ∧
      {β : ℝ | 0 < β ∧ imagRootFn Bi (-1) β = 0} = ∅ := by
  have hform : ∀ β : ℝ, imagRootFn Bi (-1) β = 1 + Real.cosh β := fun β ↦ by
    simp [imagRootFn_apply]
  have hmono : StrictMonoOn (imagRootFn Bi (-1)) (Ici 0) := fun a ha b hb hab ↦ by
    rw [hform a, hform b]; linarith [Real.cosh_strictMonoOn ha hb hab]
  have hpos : ∀ β : ℝ, 0 < imagRootFn Bi (-1) β := fun β ↦ by
    rw [hform]; linarith [Real.cosh_pos β]
  refine ⟨hmono, hpos, ?_⟩
  ext β; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ (hpos β).ne'

/-- Boundary case `ε = 0` when `Bi ≥ 1`: strictly decreasing, negative on `(0, ∞)`, and zero
positive roots. -/
theorem imagRootFn_zero_eps_no_roots {Bi : ℝ} (hBi : 1 ≤ Bi) :
    StrictAntiOn (imagRootFn Bi 0) (Ici 0) ∧
      (∀ β > 0, imagRootFn Bi 0 β < 0) ∧
      {β : ℝ | 0 < β ∧ imagRootFn Bi 0 β = 0} = ∅ := by
  have hanti := strictAntiOn_imagRootFn_of_nonneg le_rfl (by linarith : 0 < Bi)
  have h0 : imagRootFn Bi 0 0 ≤ 0 := by simp; linarith
  have hneg : ∀ β > 0, imagRootFn Bi 0 β < 0 := fun β hβ ↦
    (hanti self_mem_Ici hβ.le hβ).trans_le h0
  refine ⟨hanti, hneg, ?_⟩
  ext β; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  exact fun hβ ↦ (hneg β hβ).ne

/-- Boundary case `ε = 0` when `0 < Bi < 1`: strictly decreasing with a unique positive root. -/
theorem imagRootFn_zero_eps_unique_root {Bi : ℝ} (hBi0 : 0 < Bi) (hBi1 : Bi < 1) :
    ∃! β : ℝ, 0 < β ∧ imagRootFn Bi 0 β = 0 := by
  have hanti := strictAntiOn_imagRootFn_of_nonneg le_rfl hBi0
  have h0 : 0 < imagRootFn Bi 0 0 := by simp; linarith
  obtain ⟨B, hB⟩ := (tendsto_imagRootFn_atTop_neg le_rfl hBi0).eventually (eventually_lt_atBot 0)
    |>.and (eventually_ge_atTop (1 : ℝ)) |>.exists
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc' (lt_of_lt_of_le zero_lt_one hB.2).le
    (continuous_imagRootFn Bi 0).continuousOn ⟨hB.1.le, h0.le⟩
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_mem.1 fun h0eq ↦ by
    rw [← h0eq] at hβ_eq; rw [hβ_eq] at h0; exact lt_irrefl 0 h0
  refine ⟨β, ⟨hβ_pos, hβ_eq⟩, fun β' ⟨hβ'_pos, hβ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy β' β with hlt | rfl | hgt
  · exact absurd (hβ'_eq.trans hβ_eq.symm) (hanti hβ'_pos.le hβ_pos.le hlt).ne'
  · rfl
  · exact absurd (hβ_eq.trans hβ'_eq.symm) (hanti hβ_pos.le hβ'_pos.le hgt).ne'

/-- Separating curve `ε = sepEps3 Bi` has strictly negative slope on `(0, ∞)` when
`0 < Bi ≤ 1`. -/
theorem strictAntiOn_imagRootFn_sepEps3_of_le_one {Bi : ℝ} (hBi0 : 0 < Bi) (hBi1 : Bi ≤ 1) :
    StrictAntiOn (imagRootFn Bi (sepEps3 Bi)) (Ici 0) :=
  strictAntiOn_imagRootFn_of_nonneg (div_nonneg (by linarith) (by linarith)) hBi0

/-- Separating curve `ε = sepEps3 Bi` has strictly positive slope on `(0, ∞)` when `3 ≤ Bi`. -/
theorem strictMonoOn_imagRootFn_sepEps3_of_three_le {Bi : ℝ} (hBi3 : 3 ≤ Bi) :
    StrictMonoOn (imagRootFn Bi (sepEps3 Bi)) (Ici 0) := by
  have hle : sepEps3 Bi ≤ sepEps2 Bi := by
    rw [sepEps3_apply, sepEps2_apply, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact strictMonoOn_imagRootFn_of_le_sepEps2 hle (by linarith)

/-! ### Unimodality in the intermediate negative regime `sepEps2 Bi < ε < 0` -/

private theorem hasSum_deriv_imagRootFn_div_pow {Bi ε : ℝ} (M : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    HasSum (fun j : ℕ ↦ imagRootDerivCoeff Bi ε (j + (M + 1)) * β ^ (2 * j + 2))
      (deriv (imagRootFn Bi ε) β / β ^ (2 * M + 1) -
        ∑ k ∈ Finset.range (M + 1), imagRootDerivCoeff Bi ε k * β⁻¹ ^ (2 * (M - k))) := by
  have hsum := (hasSum_deriv_imagRootFn Bi ε β).mul_left (β ^ (2 * M + 1))⁻¹
  rw [inv_mul_eq_div] at hsum
  have hsh := (hasSum_nat_add_iff' (M + 1)).mpr hsum
  have hhead : ∑ k ∈ Finset.range (M + 1),
      (β ^ (2 * M + 1))⁻¹ * (imagRootDerivCoeff Bi ε k * β ^ (2 * k + 1)) =
      ∑ k ∈ Finset.range (M + 1), imagRootDerivCoeff Bi ε k * β⁻¹ ^ (2 * (M - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : β ^ (2 * M + 1) = β ^ (2 * (M - k)) * β ^ (2 * k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [inv_pow, hpow]; field_simp
  rw [← hhead]
  refine hsh.congr_fun fun j ↦ ?_
  dsimp [imagRootDerivCoeff]
  have hpow : β ^ (2 * (j + (M + 1)) + 1) = β ^ (2 * M + 1) * β ^ (2 * j + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]; field_simp

private theorem deriv_imagRootFn_neg_small_of_sepEps2_lt {Bi ε : ℝ} (hBi : 0 < Bi)
    (hε2 : sepEps2 Bi < ε) : ∃ β₁ : ℝ, 0 < β₁ ∧ deriv (imagRootFn Bi ε) β₁ < 0 := by
  have hc0 : 0 < (3 + Bi) * ε + Bi := by
    linarith [(div_lt_iff₀ (by linarith : 0 < 3 + Bi)).mp (by simpa [sepEps2_apply] using hε2)]
  let a := imagRootDerivCoeff Bi ε
  have ha0 : a 0 < 0 := by
    dsimp [a, imagRootDerivCoeff]
    have hnum : 0 < 2 * ((0 + 1 : ℕ) : ℝ) * ((1 + 2 * ((0 + 1 : ℕ) : ℝ) + Bi) * ε + Bi) := by
      push_cast; linarith
    exact neg_lt_zero.mpr (div_pos hnum (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  have hs_one : Summable a :=
    (hasSum_deriv_imagRootFn Bi ε 1).summable.congr fun k ↦ by
      dsimp [a, imagRootDerivCoeff]; simp
  have hs_abs : Summable (fun j : ℕ ↦ |a (j + 1)|) :=
    hs_one.abs.comp_injective (add_left_injective 1)
  let S : ℝ := ∑' j : ℕ, |a (j + 1)|
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ abs_nonneg _
  let β₁ : ℝ := min (1 / 2) (Real.sqrt ((-a 0) / (2 * (S + 1))))
  have hrad : 0 < (-a 0) / (2 * (S + 1)) := div_pos (neg_pos.mpr ha0) (by linarith)
  have hβ₁_pos : 0 < β₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr hrad)
  have hβ₁_le_one : β₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hβ₁_sq : β₁ ^ 2 ≤ (-a 0) / (2 * (S + 1)) := by
    calc β₁ ^ 2 ≤ (Real.sqrt ((-a 0) / (2 * (S + 1)))) ^ 2 :=
          pow_le_pow_left₀ hβ₁_pos.le (min_le_right _ _) 2
      _ = (-a 0) / (2 * (S + 1)) := Real.sq_sqrt hrad.le
  have hs_tail : HasSum (fun j : ℕ ↦ a (j + 1) * β₁ ^ (2 * j + 2))
      (deriv (imagRootFn Bi ε) β₁ / β₁ - a 0) := by
    simpa [a] using hasSum_deriv_imagRootFn_div_pow (Bi := Bi) (ε := ε) 0 hβ₁_pos.ne'
  have hs_tail' : Summable (fun j : ℕ ↦ a (j + 1) * β₁ ^ (2 * j)) :=
    hs_abs.of_norm_bounded fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₁_pos.le _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hβ₁_pos.le hβ₁_le_one)
  have htail_eq : deriv (imagRootFn Bi ε) β₁ / β₁ - a 0 =
      β₁ ^ 2 * ∑' j : ℕ, a (j + 1) * β₁ ^ (2 * j) := by
    rw [← hs_tail.tsum_eq, ← hs_tail'.tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [pow_add]; ring
  have htail_bound : |∑' j : ℕ, a (j + 1) * β₁ ^ (2 * j)| ≤ S :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm hs_tail'.norm).trans
      (hs_tail'.norm.tsum_le_tsum (fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₁_pos.le _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hβ₁_pos.le hβ₁_le_one)) hs_abs))
  have hdiv_neg : deriv (imagRootFn Bi ε) β₁ / β₁ < 0 := by
    have hmul_le : β₁ ^ 2 * ∑' j : ℕ, a (j + 1) * β₁ ^ (2 * j) ≤ (-a 0) / 2 :=
      calc β₁ ^ 2 * ∑' j : ℕ, a (j + 1) * β₁ ^ (2 * j)
          ≤ β₁ ^ 2 * S := mul_le_mul_of_nonneg_left (abs_le.mp htail_bound).2 (sq_nonneg β₁)
        _ ≤ ((-a 0) / (2 * (S + 1))) * (S + 1) :=
            mul_le_mul hβ₁_sq (by linarith) hS (div_nonneg (neg_nonneg.mpr ha0.le) (by linarith))
        _ = (-a 0) / 2 := by field_simp [show (S + 1) ≠ 0 by linarith]
    linarith
  exact ⟨β₁, hβ₁_pos, (div_neg_iff.mp hdiv_neg).elim (fun h ↦ absurd hβ₁_pos h.2.not_gt) (·.1)⟩

/-- In the intermediate negative regime `sepEps2 Bi < ε < 0`, any positive critical point
`βstar > 0` with `deriv (imagRootFn Bi ε) βstar = 0` witnesses strict unimodality of
`imagRootFn Bi ε` on `[0, ∞)` and uniqueness of the critical point. -/
theorem imagRootFn_unimodal_at_crit {Bi ε βstar : ℝ} (hBi : 0 < Bi) (hε2 : sepEps2 Bi < ε)
    (hε0 : ε < 0) (hβstar : 0 < βstar) (hd : deriv (imagRootFn Bi ε) βstar = 0) :
    (∀ β ∈ Ioo 0 βstar, deriv (imagRootFn Bi ε) β < 0) ∧
      (∀ β ∈ Ioi βstar, 0 < deriv (imagRootFn Bi ε) β) ∧
      StrictAntiOn (imagRootFn Bi ε) (Icc 0 βstar) ∧
      StrictMonoOn (imagRootFn Bi ε) (Ici βstar) ∧
      (∀ β ≥ 0, β ≠ βstar → imagRootFn Bi ε βstar < imagRootFn Bi ε β) := by
  classical
  let c : ℕ → ℝ := fun k ↦ (1 + 2 * ((k + 1 : ℕ) : ℝ) + Bi) * ε + Bi
  have hc0 : 0 < c 0 := by
    dsimp [c]; push_cast
    linarith [(div_lt_iff₀ (by linarith : 0 < 3 + Bi)).mp (by simpa [sepEps2_apply] using hε2)]
  have hc_anti : StrictAnti c := fun m n hmn ↦ by
    dsimp [c]; have : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn; push_cast; nlinarith
  have hex : ∃ n : ℕ, c n ≤ 0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (c 0 / (-2 * ε))
    have hmul : c 0 < (N : ℝ) * (-2 * ε) := (div_lt_iff₀ (by linarith)).mp hN
    refine ⟨N, ?_⟩
    dsimp [c] at hc0 hmul ⊢; push_cast at hc0 hmul ⊢; linarith
  let M₀ : ℕ := Nat.find hex
  have hM₀_spec : c M₀ ≤ 0 := Nat.find_spec hex
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero fun h0 ↦ absurd (h0 ▸ hM₀_spec) hc0.not_ge
  let M : ℕ := M₀ - 1
  have hM_succ : M + 1 = M₀ := Nat.sub_add_cancel hM₀_pos
  have hc_pos : ∀ k ≤ M, 0 < c k := fun k hk ↦ not_le.mp (Nat.find_min hex (by omega : k < M₀))
  have hc_le : c (M + 1) ≤ 0 := hM_succ ▸ hM₀_spec
  let a := imagRootDerivCoeff Bi ε
  have ha_neg : ∀ k ≤ M, a k ≤ 0 := fun k hk ↦ by
    dsimp [a, imagRootDerivCoeff]
    exact neg_nonpos.mpr
      (div_nonneg (mul_nonneg (by positivity) (hc_pos k hk).le) (Nat.cast_nonneg _))
  have ha_nonneg : ∀ k : ℕ, M + 1 ≤ k → 0 ≤ a k := fun k hk ↦ by
    have hck : c k ≤ 0 := (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ hc_le)
      fun h ↦ ((hc_anti h).trans_le hc_le).le
    dsimp [a, imagRootDerivCoeff]; rw [← neg_div]
    exact div_nonneg (by nlinarith) (Nat.cast_nonneg _)
  have ha_M2_pos : 0 < a (M + 2) := by
    have hck : c (M + 2) < 0 := (hc_anti (by omega : M + 1 < M + 2)).trans_le hc_le
    dsimp [a, imagRootDerivCoeff]; rw [← neg_div]
    have hpos : (0 : ℝ) < 2 * ((M + 2 + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (by nlinarith) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  let h : ℝ → ℝ := fun β ↦ deriv (imagRootFn Bi ε) β / β ^ (2 * M + 1)
  have hmono_h : StrictMonoOn h (Ioi 0) := by
    intro β₁ hβ₁ β₂ hβ₂ hlt
    have hs1 := hasSum_deriv_imagRootFn_div_pow (Bi := Bi) (ε := ε) M hβ₁.ne'
    have hs2 := hasSum_deriv_imagRootFn_div_pow (Bi := Bi) (ε := ε) M hβ₂.ne'
    have hhead_le : ∑ k ∈ Finset.range (M + 1), a k * β₁⁻¹ ^ (2 * (M - k)) ≤
        ∑ k ∈ Finset.range (M + 1), a k * β₂⁻¹ ^ (2 * (M - k)) :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hβ₂.le) ((inv_le_inv₀ hβ₂ hβ₁).mpr hlt.le) _)
        (ha_neg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have htail_lt : ∑' j : ℕ, a (j + (M + 1)) * β₁ ^ (2 * j + 2) <
        ∑' j : ℕ, a (j + (M + 1)) * β₂ ^ (2 * j + 2) := by
      refine hs2.summable.tsum_lt_tsum_of_nonneg (i := 1)
        (fun j ↦ mul_nonneg (ha_nonneg _ (by omega)) (pow_nonneg hβ₁.le _))
        (fun j ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hβ₁.le hlt.le _) (ha_nonneg _ (by omega))) ?_
      rw [show 1 + (M + 1) = M + 2 by omega]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hβ₁.le (by omega)) ha_M2_pos
    linarith [hs1.tsum_eq, hs2.tsum_eq]
  have hh_star : h βstar = 0 := by simp [h, hd]
  have hneg_left : ∀ β ∈ Ioo 0 βstar, deriv (imagRootFn Bi ε) β < 0 := fun β hβ ↦ by
    have hmul : deriv (imagRootFn Bi ε) β = h β * β ^ (2 * M + 1) :=
      (div_mul_cancel₀ _ (pow_pos hβ.1 _).ne').symm
    rw [hmul]; exact mul_neg_of_neg_of_pos (hh_star ▸ hmono_h hβ.1 hβstar hβ.2) (pow_pos hβ.1 _)
  have hpos_right : ∀ β ∈ Ioi βstar, 0 < deriv (imagRootFn Bi ε) β := fun β hβ ↦ by
    have hβpos : 0 < β := hβstar.trans hβ
    have hmul : deriv (imagRootFn Bi ε) β = h β * β ^ (2 * M + 1) :=
      (div_mul_cancel₀ _ (pow_pos hβpos _).ne').symm
    rw [hmul]; exact mul_pos (hh_star ▸ hmono_h hβstar hβpos hβ) (pow_pos hβpos _)
  have hanti : StrictAntiOn (imagRootFn Bi ε) (Icc 0 βstar) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 βstar) (continuous_imagRootFn Bi ε).continuousOn
      fun β hβ ↦ by rw [interior_Icc] at hβ; exact hneg_left β hβ
  have hmono : StrictMonoOn (imagRootFn Bi ε) (Ici βstar) :=
    strictMonoOn_of_deriv_pos (convex_Ici βstar) (continuous_imagRootFn Bi ε).continuousOn
      fun β hβ ↦ by rw [interior_Ici] at hβ; exact hpos_right β hβ
  refine ⟨hneg_left, hpos_right, hanti, hmono, fun β hβ hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hβ, hlt.le⟩ ⟨hβstar.le, le_rfl⟩ hlt
  · exact hmono self_mem_Ici hgt.le hgt

/-- Key unimodality theorem in the intermediate negative regime `sepEps2 Bi < ε < 0`:
existence and uniqueness of the positive critical point `βstar > 0` together with complete sign,
monotonicity, and strict global minimizer behavior on `[0, ∞)`. -/
theorem imagRootFn_unimodal_of_sepEps2_lt_of_neg {Bi ε : ℝ} (hBi : 0 < Bi)
    (hε2 : sepEps2 Bi < ε) (hε0 : ε < 0) :
    ∃! βstar : ℝ, 0 < βstar ∧ deriv (imagRootFn Bi ε) βstar = 0 ∧
      (∀ β ∈ Ioo 0 βstar, deriv (imagRootFn Bi ε) β < 0) ∧
      (∀ β ∈ Ioi βstar, 0 < deriv (imagRootFn Bi ε) β) ∧
      StrictAntiOn (imagRootFn Bi ε) (Icc 0 βstar) ∧
      StrictMonoOn (imagRootFn Bi ε) (Ici βstar) ∧
      (∀ β ≥ 0, β ≠ βstar → imagRootFn Bi ε βstar < imagRootFn Bi ε β) := by
  have hε1 : -1 ≤ ε := (sepEps2_mem_Ioo hBi).1.le.trans hε2.le
  obtain ⟨β₁, hβ₁_pos, hβ₁_neg⟩ := deriv_imagRootFn_neg_small_of_sepEps2_lt hBi hε2
  obtain ⟨βR, hβR⟩ := (tendsto_imagRootFn_atTop_pos Bi hε1 hε0).eventually
    (eventually_gt_atTop (imagRootFn Bi ε β₁)) |>.and (eventually_ge_atTop (β₁ + 1)) |>.exists
  have hβ₁R : β₁ < βR := by linarith [hβR.2]
  obtain ⟨β₂, hβ₂_mem, hβ₂_slope⟩ := exists_hasDerivAt_eq_slope (imagRootFn Bi ε)
    (deriv (imagRootFn Bi ε)) hβ₁R (continuous_imagRootFn Bi ε).continuousOn
    fun β _ ↦ (differentiable_imagRootFn Bi ε β).hasDerivAt
  have hβ₂_pos : 0 < deriv (imagRootFn Bi ε) β₂ := by
    rw [hβ₂_slope]; exact div_pos (sub_pos.mpr hβR.1) (sub_pos.mpr hβ₁R)
  obtain ⟨βstar, hβstar_mem, hβstar_eq⟩ := intermediate_value_Icc hβ₂_mem.1.le
    (continuous_deriv_imagRootFn Bi ε).continuousOn ⟨hβ₁_neg.le, hβ₂_pos.le⟩
  have hβstar_pos : 0 < βstar := lt_of_lt_of_le hβ₁_pos hβstar_mem.1
  have pkg := imagRootFn_unimodal_at_crit hBi hε2 hε0 hβstar_pos hβstar_eq
  refine ⟨βstar, ⟨hβstar_pos, hβstar_eq, pkg⟩, fun β' ⟨hβ'_pos, hβ'_d, _⟩ ↦ ?_⟩
  rcases lt_trichotomy β' βstar with hlt | rfl | hgt
  · exact absurd hβ'_d (pkg.1 β' ⟨hβ'_pos, hlt⟩).ne
  · rfl
  · exact absurd hβ'_d (pkg.2.1 β' hgt).ne'

/-- Separating curve `ε = sepEps3 Bi` has indefinite slope on `(0, ∞)` when `1 < Bi < 3`. -/
theorem deriv_imagRootFn_sepEps3_sign_change {Bi : ℝ} (hBi1 : 1 < Bi) (hBi3 : Bi < 3) :
    (∃ β > 0, deriv (imagRootFn Bi (sepEps3 Bi)) β < 0) ∧
      (∃ β > 0, 0 < deriv (imagRootFn Bi (sepEps3 Bi)) β) := by
  have hord := sepEps_order_regime3 hBi1 hBi3
  obtain ⟨βstar, ⟨hβstar_pos, _, hneg, hpos, _⟩, -⟩ :=
    imagRootFn_unimodal_of_sepEps2_lt_of_neg (by linarith) hord.1 (by simpa using hord.2)
  exact ⟨⟨βstar / 2, half_pos hβstar_pos,
      hneg (βstar / 2) ⟨half_pos hβstar_pos, half_lt_self hβstar_pos⟩⟩,
    ⟨βstar + 1, by linarith, hpos (βstar + 1) (mem_Ioi.mpr (by linarith))⟩⟩

end Papers.arxiv_2608_13164

end
