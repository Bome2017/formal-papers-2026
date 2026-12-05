module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A root finding method with
   arbitrary order of convergence", arXiv:2601.22187 (v2), https://arxiv.org/abs/2601.22187.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions for the Polynomial Fixed-Point Root-Finding Method

Core definitions and basic regularity properties for the arbitrary-order polynomial fixed-point
iteration computing `a ^ (1 / M)` (`a > 0`, `M ≥ 1`, `P : ℕ`).

## Main declarations

- `Papers.arxiv_2601_22187.baseFun`: the auxiliary polynomial `t ↦ 1 - t ^ M / a`.
- `Papers.arxiv_2601_22187.normFactor`: the product `∏ ℓ ∈ Icc 1 P, (1 + 1 / (ℓ * M))`.
- `Papers.arxiv_2601_22187.fixedPointFun`: the integral fixed-point map
  `x ↦ normFactor M P * ∫ t in 0..x, baseFun a M t ^ P`.
- `Papers.arxiv_2601_22187.fixedPointSeq`: the fixed-point iteration `x_{n+1} = F(x_n)`.
- `Papers.arxiv_2601_22187.polyCoeff`: the explicit monomial coefficients `c_k` (`0 ≤ k ≤ P`).
- `Papers.arxiv_2601_22187.fixedPointPoly`: the explicit `Polynomial ℝ` representation of `F`.
- `Papers.arxiv_2601_22187.asymptoticErrorConst`: the asymptotic error constant of order `P + 1`.

## Source correspondence

- `fp_rootfinding_by_integral.tex` (Abstract, Section 1 Theorem,
  Section 2.4, and Section 3.2).

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_22187

open scoped Nat
open Finset intervalIntegral

/-- The auxiliary function `f(t) = 1 - t ^ M / a` whose positive root is `a ^ (1 / M)`. -/
noncomputable def baseFun (a : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  1 - t ^ M / a

lemma baseFun_def (a : ℝ) (M : ℕ) (t : ℝ) :
    baseFun a M t = 1 - t ^ M / a := rfl

@[simp, grind =]
lemma baseFun_zero (a : ℝ) {M : ℕ} (hM : 0 < M) :
    baseFun a M 0 = 1 := by
  simp [baseFun, zero_pow hM.ne']

/-- The normalization factor `∏_{ℓ=1}^P (1 + 1 / (ℓ * M))` scaling the integral in `F(x)`. -/
noncomputable def normFactor (M P : ℕ) : ℝ :=
  ∏ ℓ ∈ Finset.Icc 1 P, (1 + 1 / ((ℓ : ℝ) * M))

lemma normFactor_def (M P : ℕ) :
    normFactor M P = ∏ ℓ ∈ Finset.Icc 1 P, (1 + 1 / ((ℓ : ℝ) * M)) := rfl

@[simp, grind =]
lemma normFactor_zero_right (M : ℕ) :
    normFactor M 0 = 1 := by
  simp [normFactor]

lemma normFactor_succ (M P : ℕ) :
    normFactor M (P + 1) = normFactor M P * (1 + 1 / (((P + 1 : ℕ) : ℝ) * M)) := by
  simp [normFactor, Finset.prod_Icc_succ_top (Nat.succ_pos P)]

/-- Every factor in `normFactor M P` is strictly positive when `0 < M`. -/
lemma normFactor_pos {M : ℕ} (hM : 0 < M) (P : ℕ) :
    0 < normFactor M P := by
  unfold normFactor
  refine Finset.prod_pos fun ℓ hℓ ↦ ?_
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hℓ).1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  positivity

lemma normFactor_ne_zero {M : ℕ} (hM : 0 < M) (P : ℕ) :
    normFactor M P ≠ 0 :=
  (normFactor_pos hM P).ne'

/-- The fixed-point function `F(x) = ∏_{ℓ=1}^P (1 + 1 / (ℓ * M)) * ∫_0^x (1 - t ^ M / a) ^ P dt`. -/
noncomputable def fixedPointFun (a : ℝ) (M P : ℕ) (x : ℝ) : ℝ :=
  normFactor M P * ∫ t in (0 : ℝ)..x, baseFun a M t ^ P

lemma fixedPointFun_def (a : ℝ) (M P : ℕ) (x : ℝ) :
    fixedPointFun a M P x = normFactor M P * ∫ t in (0 : ℝ)..x, baseFun a M t ^ P := rfl

@[simp, grind =]
lemma fixedPointFun_zero (a : ℝ) (M P : ℕ) :
    fixedPointFun a M P 0 = 0 := by
  simp [fixedPointFun]

/-- The fixed-point iteration sequence `x_{n+1} = F(x_n)` starting at `x₀`. -/
noncomputable def fixedPointSeq (a : ℝ) (M P : ℕ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  (fixedPointFun a M P)^[n] x₀

lemma fixedPointSeq_def (a : ℝ) (M P : ℕ) (x₀ : ℝ) (n : ℕ) :
    fixedPointSeq a M P x₀ n = (fixedPointFun a M P)^[n] x₀ := rfl

@[simp, grind =]
lemma fixedPointSeq_zero (a : ℝ) (M P : ℕ) (x₀ : ℝ) :
    fixedPointSeq a M P x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma fixedPointSeq_succ (a : ℝ) (M P : ℕ) (x₀ : ℝ) (n : ℕ) :
    fixedPointSeq a M P x₀ (n + 1) = fixedPointFun a M P (fixedPointSeq a M P x₀ n) :=
  Function.iterate_succ_apply' (fixedPointFun a M P) n x₀

/-- The `k`-th monomial coefficient `c_k` of the fixed-point polynomial `F(x)`. -/
noncomputable def polyCoeff (a : ℝ) (M P k : ℕ) : ℝ :=
  normFactor M P * ((-1 : ℝ) ^ k / a ^ k) * (Nat.choose P k : ℝ) / ((k * M + 1 : ℕ) : ℝ)

lemma polyCoeff_def (a : ℝ) (M P k : ℕ) :
    polyCoeff a M P k =
      normFactor M P * ((-1 : ℝ) ^ k / a ^ k) * (Nat.choose P k : ℝ) / ((k * M + 1 : ℕ) : ℝ) := rfl

/-- The explicit polynomial `∑_{k=0}^P c_k X^{k * M + 1}` representing `F(x)`. -/
noncomputable def fixedPointPoly (a : ℝ) (M P : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P + 1), Polynomial.C (polyCoeff a M P k) * Polynomial.X ^ (k * M + 1)

lemma fixedPointPoly_def (a : ℝ) (M P : ℕ) :
    fixedPointPoly a M P =
      ∑ k ∈ Finset.range (P + 1), Polynomial.C (polyCoeff a M P k) * Polynomial.X ^ (k * M + 1) :=
  rfl

/-- The asymptotic error constant `((-1)^P / ((P+1)! * (a^P)^(1/M))) * ∏_{ℓ=1}^P (1 + ℓ * M)`
governing convergence of order `P + 1`. -/
noncomputable def asymptoticErrorConst (a : ℝ) (M P : ℕ) : ℝ :=
  ((P + 1).factorial : ℝ)⁻¹ * (((-1 : ℝ) ^ P / (a ^ P) ^ ((1 : ℝ) / M)) *
    ∏ ℓ ∈ Finset.Icc 1 P, (1 + (ℓ : ℝ) * M))

lemma asymptoticErrorConst_def (a : ℝ) (M P : ℕ) :
    asymptoticErrorConst a M P =
      ((P + 1).factorial : ℝ)⁻¹ * (((-1 : ℝ) ^ P / (a ^ P) ^ ((1 : ℝ) / M)) *
        ∏ ℓ ∈ Finset.Icc 1 P, (1 + (ℓ : ℝ) * M)) := rfl

/-- `baseFun a M` is `C^∞` on `ℝ`. -/
lemma contDiff_baseFun (a : ℝ) (M : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (baseFun a M) := by
  unfold baseFun
  fun_prop

/-- `baseFun a M ^ P` is `C^∞` on `ℝ`. -/
lemma contDiff_baseFun_pow (a : ℝ) (M P : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ baseFun a M t ^ P) :=
  (contDiff_baseFun a M).pow P

/-- `fixedPointFun a M P` is `C^∞` on `ℝ`. -/
lemma contDiff_fixedPointFun (a : ℝ) (M P : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fixedPointFun a M P) := by
  unfold fixedPointFun
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, baseFun a M t ^ P) (baseFun a M x ^ P) x :=
    fun x ↦ intervalIntegral.integral_hasDerivAt_right
      ((contDiff_baseFun_pow a M P).continuous.intervalIntegrable 0 x)
      ((contDiff_baseFun_pow a M P).continuous.stronglyMeasurableAtFilter _ _)
      (contDiff_baseFun_pow a M P).continuous.continuousAt
  have hdiff : Differentiable ℝ (fun u ↦ ∫ t in (0 : ℝ)..u, baseFun a M t ^ P) :=
    fun x ↦ (hderiv x).differentiableAt
  have hderiv_eq : deriv (fun u ↦ ∫ t in (0 : ℝ)..u, baseFun a M t ^ P) =
      fun x ↦ baseFun a M x ^ P := by
    ext x
    exact (hderiv x).deriv
  have hint : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∫ t in (0 : ℝ)..x, baseFun a M t ^ P) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨hdiff, ?_⟩
    rw [hderiv_eq]
    exact contDiff_baseFun_pow a M P
  exact contDiff_const.mul hint

end Papers.arxiv_2601_22187
