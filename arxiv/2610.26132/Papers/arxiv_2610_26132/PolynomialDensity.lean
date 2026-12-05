module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2610_26132.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Topology.Compactness.Compact

/-!
# Polynomial-Tested Continuity Problem and `C^1` Bernstein Density

This module defines the polynomial-tested compactified occupation measure problem
(`problem_measure_compact`), constructs explicit tensor-product Bernstein polynomial
approximants on compact boxes in `C^1`, and proves that any polynomial-tested weighted
continuity solution extends to all `C^1` test functions (`IsWeightedContinuitySolution`).

## Main declarations

- `Papers.«arxiv-2610.26132».evalTrivariatePoly`
- `Papers.«arxiv-2610.26132».contDiff_evalTrivariatePoly`
- `Papers.«arxiv-2610.26132».IsPolynomialContinuitySolution`
- `Papers.«arxiv-2610.26132».compactifiedMeasureOpt`
- `Papers.«arxiv-2610.26132».isWeightedContinuitySolution_of_isPolynomialContinuitySolution`

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Section 4,
`\label{problem_measure_compact}` and the polynomial-to-`C^1` density step in the proof of
`\label{thm:no_relaxation_gap}`).
-/

public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_26132

/-! ### Polynomial-Tested Weighted Continuity Problem (`problem_measure_compact`) -/

/-- Evaluation of a trivariate polynomial `P : MvPolynomial (Fin 3) ℝ` at `(t, z, w) : ℝ × ℝ × ℝ`.
-/
noncomputable def evalTrivariatePoly (P : MvPolynomial (Fin 3) ℝ) (Y : ℝ × ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![Y.1, Y.2.1, Y.2.2] P

/-- Definitional formula for `evalTrivariatePoly`. -/
theorem evalTrivariatePoly_def (P : MvPolynomial (Fin 3) ℝ) (Y : ℝ × ℝ × ℝ) :
    evalTrivariatePoly P Y = MvPolynomial.eval ![Y.1, Y.2.1, Y.2.2] P := by
  unfold evalTrivariatePoly; rfl

/-- Evaluation of a trivariate polynomial is `C^1` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_evalTrivariatePoly (P : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ 1 (evalTrivariatePoly P) := by
  have hpi : ContDiff ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ (![Y.1, Y.2.1, Y.2.2] : Fin 3 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
  have hev : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ MvPolynomial.eval x P) := by
    simp_rw [MvPolynomial.eval_eq]
    fun_prop
  exact hev.comp hpi

/-- Feasibility predicate for Problem (16) (`problem_measure_compact`): the weighted continuity
equation tested against all trivariate polynomials `ϕ ∈ ℝ[t, z, w]` together with support and
mass constraints. -/
def IsPolynomialContinuitySolution (f : ℝ[X]) (q : ℕ) (T xMin xMax C : ℝ)
    (η₀ ν ηT : Measure (ℝ × ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure η₀ ∧
  IsFiniteMeasure ν ∧
  IsFiniteMeasure ηT ∧
  η₀ (compactInitialSpaceTime q xMin xMax)ᶜ = 0 ∧
  ν (compactSpaceTime q T)ᶜ = 0 ∧
  ηT (compactSpaceTime q T)ᶜ = 0 ∧
  ν.real univ ≤ C ∧
  ∀ P : MvPolynomial (Fin 3) ℝ,
    ∫ Y, liouvilleDifferential f q (evalTrivariatePoly P) Y ∂ν =
      (∫ Y, evalTrivariatePoly P Y ∂ηT) - ∫ Y, evalTrivariatePoly P Y ∂η₀

/-- Definitional formula for `IsPolynomialContinuitySolution`. -/
theorem isPolynomialContinuitySolution_def (f : ℝ[X]) (q : ℕ) (T xMin xMax C : ℝ)
    (η₀ ν ηT : Measure (ℝ × ℝ × ℝ)) :
    IsPolynomialContinuitySolution f q T xMin xMax C η₀ ν ηT =
      (IsProbabilityMeasure η₀ ∧
       IsFiniteMeasure ν ∧
       IsFiniteMeasure ηT ∧
       η₀ (compactInitialSpaceTime q xMin xMax)ᶜ = 0 ∧
       ν (compactSpaceTime q T)ᶜ = 0 ∧
       ηT (compactSpaceTime q T)ᶜ = 0 ∧
       ν.real univ ≤ C ∧
       ∀ P : MvPolynomial (Fin 3) ℝ,
         ∫ Y, liouvilleDifferential f q (evalTrivariatePoly P) Y ∂ν =
           (∫ Y, evalTrivariatePoly P Y ∂ηT) - ∫ Y, evalTrivariatePoly P Y ∂η₀) := by
  unfold IsPolynomialContinuitySolution; rfl

/-- Optimal value `p_c^*` of the compactified polynomial-tested occupation measure problem
(`problem_measure_compact`). -/
noncomputable def compactifiedMeasureOpt (f : ℝ[X]) (q : ℕ) (T xMin xMax C : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (η₀ ν ηT : Measure (ℝ × ℝ × ℝ)),
    IsPolynomialContinuitySolution f q T xMin xMax C η₀ ν ηT ∧
    v = ∫ Y, Y.2.1 ^ q ∂ηT }

/-- Definitional formula for `compactifiedMeasureOpt`. -/
theorem compactifiedMeasureOpt_def (f : ℝ[X]) (q : ℕ) (T xMin xMax C : ℝ) :
    compactifiedMeasureOpt f q T xMin xMax C =
      sSup { v : ℝ | ∃ (η₀ ν ηT : Measure (ℝ × ℝ × ℝ)),
        IsPolynomialContinuitySolution f q T xMin xMax C η₀ ν ηT ∧
        v = ∫ Y, Y.2.1 ^ q ∂ηT } := by
  unfold compactifiedMeasureOpt; rfl

/-! ### `C^1` Approximation by Trivariate Polynomials via Tensor-Product Bernstein Polynomials -/

private noncomputable def bernEval (n i : ℕ) (u : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n i).eval u

private lemma bernEval_eq (n i : ℕ) (u : ℝ) :
    bernEval n i u = (n.choose i : ℝ) * u ^ i * (1 - u) ^ (n - i) := by
  simp [bernEval, bernsteinPolynomial]

private lemma bernEval_nonneg {n i : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ bernEval n i u := by
  rw [bernEval_eq]
  have hu0 := hu.1
  have hu1 := hu.2
  positivity

private lemma sum3_rot {α : Type*} [AddCommMonoid α] (s₁ s₂ s₃ : Finset ℕ)
    (F : ℕ → ℕ → ℕ → α) :
    (∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, F i j k) = ∑ k ∈ s₃, ∑ i ∈ s₁, ∑ j ∈ s₂, F i j k :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_bernEval (n : ℕ) (u : ℝ) :
    ∑ i ∈ Finset.range (n + 1), bernEval n i u = 1 := by
  have h := congr_arg (Polynomial.eval u) (bernsteinPolynomial.sum ℝ n)
  simpa [bernEval, Polynomial.eval_finsetSum] using h

private lemma sum_bernEval_sq_le {n : ℕ} (hn : n ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∑ i ∈ Finset.range (n + 1), (u - (i : ℝ) / n) ^ 2 * bernEval n i u ≤ (1 : ℝ) / (n : ℝ) := by
  have h := congr_arg (Polynomial.eval u) (bernsteinPolynomial.variance ℝ n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    Polynomial.eval_one, nsmul_eq_mul] at h
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsum :
      ∑ i ∈ Finset.range (n + 1), (u - (i : ℝ) / n) ^ 2 * bernEval n i u =
        u * (1 - u) / n := by
    have hmul :
        ((n : ℝ) ^ 2) * ∑ i ∈ Finset.range (n + 1), (u - (i : ℝ) / n) ^ 2 * bernEval n i u =
          (n : ℝ) * u * (1 - u) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
      dsimp [bernEval]
      have hsq : ((n : ℝ) ^ 2) * (u - (i : ℝ) / n) ^ 2 = ((n : ℝ) * u - i) ^ 2 := by
        field_simp [hnpos.ne']
      rw [← mul_assoc, hsq]
    rw [eq_div_iff hnpos.ne']
    nlinarith [sq_pos_of_pos hnpos]
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ hnpos.le
  nlinarith [hu.1, hu.2]

private lemma hasDerivAt_bernEval_sum {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (fun x ↦ ∑ i ∈ Finset.range (n + 1), c i * bernEval n i x)
      (∑ m ∈ Finset.range n, (n : ℝ) * (c (m + 1) - c m) * bernEval (n - 1) m u) u := by
  have hd : HasDerivAt (fun x ↦ ∑ i ∈ Finset.range (n + 1), c i * bernEval n i x)
      (∑ i ∈ Finset.range (n + 1), c i * (bernsteinPolynomial ℝ n i).derivative.eval u) u := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((bernsteinPolynomial ℝ n i).hasDerivAt u).const_mul (c i)
  refine hd.congr_deriv ?_
  rw [Finset.sum_range_succ']
  have hzero : (bernsteinPolynomial ℝ n 0).derivative.eval u =
      -(n : ℝ) * bernEval (n - 1) 0 u := by
    rw [bernsteinPolynomial.derivative_zero]
    simp [bernEval]
  have hsucc : ∀ m : ℕ, (bernsteinPolynomial ℝ n (m + 1)).derivative.eval u =
      (n : ℝ) * (bernEval (n - 1) m u - bernEval (n - 1) (m + 1) u) := fun m ↦ by
    rw [bernsteinPolynomial.derivative_succ]
    simp [bernEval]
  simp_rw [hzero, hsucc]
  have htele :
      ∑ m ∈ Finset.range n,
        c (m + 1) * ((n : ℝ) * (bernEval (n - 1) m u - bernEval (n - 1) (m + 1) u)) =
      ∑ m ∈ Finset.range n, (n : ℝ) * c (m + 1) * bernEval (n - 1) m u -
        ∑ m ∈ Finset.range n, (n : ℝ) * c (m + 1) * bernEval (n - 1) (m + 1) u := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [htele]
  have hshift :
      ∑ m ∈ Finset.range n, (n : ℝ) * c (m + 1) * bernEval (n - 1) (m + 1) u =
        (∑ m ∈ Finset.range n, (n : ℝ) * c m * bernEval (n - 1) m u) -
          (n : ℝ) * c 0 * bernEval (n - 1) 0 u := by
    have hsplit1 :
        ∑ m ∈ Finset.range (n + 1), (n : ℝ) * c m * bernEval (n - 1) m u =
          (∑ m ∈ Finset.range n, (n : ℝ) * c m * bernEval (n - 1) m u) +
            (n : ℝ) * c n * bernEval (n - 1) n u := Finset.sum_range_succ _ n
    have hsplit2 :
        ∑ m ∈ Finset.range (n + 1), (n : ℝ) * c m * bernEval (n - 1) m u =
          (∑ m ∈ Finset.range n, (n : ℝ) * c (m + 1) * bernEval (n - 1) (m + 1) u) +
            (n : ℝ) * c 0 * bernEval (n - 1) 0 u := Finset.sum_range_succ' _ n
    have hvan : bernEval (n - 1) n u = 0 := by
      simp [bernEval, bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : n - 1 < n)]
    rw [hvan, mul_zero, add_zero] at hsplit1
    linarith
  rw [hshift]
  have hsub :
      ∑ m ∈ Finset.range n, (n : ℝ) * c (m + 1) * bernEval (n - 1) m u -
        ∑ m ∈ Finset.range n, (n : ℝ) * c m * bernEval (n - 1) m u =
      ∑ m ∈ Finset.range n, (n : ℝ) * (c (m + 1) - c m) * bernEval (n - 1) m u := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

private noncomputable def bernGridSum (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → ℝ)
    (Y : ℝ × ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n₁ + 1), ∑ j ∈ Finset.range (n₂ + 1), ∑ k ∈ Finset.range (n₃ + 1),
    a i j k * bernEval n₁ i Y.1 * bernEval n₂ j Y.2.1 * bernEval n₃ k Y.2.2

private lemma tendsto_bernGridSum_uniform {n₁ n₂ n₃ : ℕ → ℕ}
    (hn₁ : ∀ m ≥ 1, m ≤ n₁ m) (hn₂ : ∀ m ≥ 1, m ≤ n₂ m) (hn₃ : ∀ m ≥ 1, m ≤ n₃ m)
    (a : ℕ → ℕ → ℕ → ℕ → ℝ) {h : ℝ × ℝ × ℝ → ℝ}
    (hh_cont : ContinuousOn h (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (ha_unif : ∀ ε > 0, ∃ N ≥ 1, ∀ m ≥ N, ∀ i ≤ n₁ m, ∀ j ≤ n₂ m, ∀ k ≤ n₃ m,
      |a m i j k - h ((i : ℝ) / n₁ m, (j : ℝ) / n₂ m, (k : ℝ) / n₃ m)| < ε) :
    ∀ ε > 0, ∃ N ≥ 1, ∀ m ≥ N, ∀ Y ∈ Icc (0 : ℝ) 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1),
      |bernGridSum (n₁ m) (n₂ m) (n₃ m) (a m) Y - h Y| < ε := by
  intro ε hε
  let K01 : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
  have hK01 : IsCompact K01 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hh_uc : UniformContinuousOn h K01 := hK01.uniformContinuousOn_of_continuous hh_cont
  obtain ⟨B, hB⟩ := hK01.exists_bound_of_continuousOn hh_cont
  let M_b := max B (max (ε / 2) 1)
  have hM_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [Metric.uniformContinuousOn_iff] at hh_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hh_uc (ε / 4) (by linarith)
  obtain ⟨N₁, hN₁_ge, hN₁⟩ := ha_unif (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (40 * M_b / (δ ^ 2 * ε))
  refine ⟨max N₁ (max N₂ 1), le_trans (le_max_right N₂ 1) (le_max_right N₁ _),
    fun m hm Y hY ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  have hmN₁ : N₁ ≤ m := le_trans (le_max_left _ _) hm
  have hmN₂ : N₂ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hn₁_pos : 0 < n₁ m := lt_of_lt_of_le Nat.zero_lt_one (hm1.trans (hn₁ m hm1))
  have hn₂_pos : 0 < n₂ m := lt_of_lt_of_le Nat.zero_lt_one (hm1.trans (hn₂ m hm1))
  have hn₃_pos : 0 < n₃ m := lt_of_lt_of_le Nat.zero_lt_one (hm1.trans (hn₃ m hm1))
  let w (i j k : ℕ) : ℝ := bernEval (n₁ m) i Y.1 * bernEval (n₂ m) j Y.2.1 * bernEval (n₃ m) k Y.2.2
  have hw_nonneg : ∀ i j k, 0 ≤ w i j k := fun i j k ↦
    mul_nonneg (mul_nonneg (bernEval_nonneg hY.1) (bernEval_nonneg hY.2.1))
      (bernEval_nonneg hY.2.2)
  let I3 := (Finset.range (n₁ m + 1)) ×ˢ ((Finset.range (n₂ m + 1)) ×ˢ (Finset.range (n₃ m + 1)))
  have hw_sum : ∑ p ∈ I3, w p.1 p.2.1 p.2.2 = 1 := by
    simp only [I3, w, Finset.sum_product, ← Finset.mul_sum, sum_bernEval, mul_one]
  have hdiff_eq : bernGridSum (n₁ m) (n₂ m) (n₃ m) (a m) Y - h Y =
      ∑ p ∈ I3, (a m p.1 p.2.1 p.2.2 - h Y) * w p.1 p.2.1 p.2.2 := by
    have hsum : bernGridSum (n₁ m) (n₂ m) (n₃ m) (a m) Y =
        ∑ p ∈ I3, a m p.1 p.2.1 p.2.2 * w p.1 p.2.1 p.2.2 := by
      simp only [bernGridSum, I3, w, Finset.sum_product, mul_assoc]
    have hconst : h Y = ∑ p ∈ I3, h Y * w p.1 p.2.1 p.2.2 := by
      rw [← Finset.mul_sum, hw_sum, mul_one]
    rw [hsum]
    nth_rw 1 [hconst]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ (sub_mul _ _ _).symm
  let Good : Finset (ℕ × ℕ × ℕ) :=
    I3.filter fun p ↦ dist ((p.1 : ℝ) / n₁ m, (p.2.1 : ℝ) / n₂ m, (p.2.2 : ℝ) / n₃ m) Y < δ
  have hpt_mem : ∀ p ∈ I3,
      ((p.1 : ℝ) / n₁ m, (p.2.1 : ℝ) / n₂ m, (p.2.2 : ℝ) / n₃ m) ∈ K01 := by
    intro p hp
    simp only [I3, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
    exact ⟨⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hp.1) (Nat.cast_nonneg _)⟩,
      ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hp.2.1) (Nat.cast_nonneg _)⟩,
      ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hp.2.2) (Nat.cast_nonneg _)⟩⟩
  have hgood_bound : ∑ p ∈ Good, |a m p.1 p.2.1 p.2.2 - h Y| * w p.1 p.2.1 p.2.2 ≤ 3 * ε / 4 := by
    calc ∑ p ∈ Good, |a m p.1 p.2.1 p.2.2 - h Y| * w p.1 p.2.1 p.2.2
        ≤ ∑ p ∈ Good, (3 * ε / 4) * w p.1 p.2.1 p.2.2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpI3 : p ∈ I3 := (Finset.mem_filter.mp hp).1
          have hpdist : dist ((p.1 : ℝ) / n₁ m, (p.2.1 : ℝ) / n₂ m, (p.2.2 : ℝ) / n₃ m) Y < δ :=
            (Finset.mem_filter.mp hp).2
          have hp_range := hpI3
          simp only [I3, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp_range
          have h1 := hN₁ m hmN₁ p.1 hp_range.1 p.2.1 hp_range.2.1 p.2.2 hp_range.2.2
          have h2 : |h ((p.1 : ℝ) / n₁ m, (p.2.1 : ℝ) / n₂ m, (p.2.2 : ℝ) / n₃ m) - h Y| <
              ε / 4 := by
            rw [← Real.dist_eq]
            exact hδ _ (hpt_mem p hpI3) Y hY hpdist
          have htri : |a m p.1 p.2.1 p.2.2 - h Y| ≤ 3 * ε / 4 := by
            have := abs_sub_le (a m p.1 p.2.1 p.2.2)
              (h ((p.1 : ℝ) / n₁ m, (p.2.1 : ℝ) / n₂ m, (p.2.2 : ℝ) / n₃ m)) (h Y)
            linarith
          exact mul_le_mul_of_nonneg_right htri (hw_nonneg _ _ _)
      _ = (3 * ε / 4) * ∑ p ∈ Good, w p.1 p.2.1 p.2.2 := by rw [← Finset.mul_sum]
      _ ≤ (3 * ε / 4) * ∑ p ∈ I3, w p.1 p.2.1 p.2.2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p _ _ ↦ hw_nonneg _ _ _
      _ = 3 * ε / 4 := by rw [hw_sum, mul_one]
  have hbad_bound :
      ∑ p ∈ I3 \ Good, |a m p.1 p.2.1 p.2.2 - h Y| * w p.1 p.2.1 p.2.2 < ε / 4 := by
    have h1 : ∀ p ∈ I3 \ Good, |a m p.1 p.2.1 p.2.2 - h Y| ≤ 3 * M_b := by
      intro p hp
      have hpI3 := (Finset.mem_sdiff.mp hp).1
      have hp_range := hpI3
      simp only [I3, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp_range
      have ha1 := hN₁ m hmN₁ p.1 hp_range.1 p.2.1 hp_range.2.1 p.2.2 hp_range.2.2
      have hb1 : ‖h ((p.1 : ℝ) / n₁ m, (p.2.1 : ℝ) / n₂ m, (p.2.2 : ℝ) / n₃ m)‖ ≤ B :=
        hB _ (hpt_mem p hpI3)
      have hb2 : ‖h Y‖ ≤ B := hB Y hY
      rw [Real.norm_eq_abs] at hb1 hb2
      have htri := abs_sub_le (a m p.1 p.2.1 p.2.2)
        (h ((p.1 : ℝ) / n₁ m, (p.2.1 : ℝ) / n₂ m, (p.2.2 : ℝ) / n₃ m)) (h Y)
      have hsub2 := abs_sub (h ((p.1 : ℝ) / n₁ m, (p.2.1 : ℝ) / n₂ m, (p.2.2 : ℝ) / n₃ m)) (h Y)
      have hεM : ε / 2 ≤ M_b := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith [le_max_left B (max (ε / 2) 1)]
    have h2 : ∀ p ∈ I3 \ Good,
        1 ≤ ((Y.1 - (p.1 : ℝ) / n₁ m) ^ 2 + (Y.2.1 - (p.2.1 : ℝ) / n₂ m) ^ 2 +
          (Y.2.2 - (p.2.2 : ℝ) / n₃ m) ^ 2) / δ ^ 2 := by
      intro p hp
      have hnot : ¬ dist ((p.1 : ℝ) / n₁ m, (p.2.1 : ℝ) / n₂ m, (p.2.2 : ℝ) / n₃ m) Y < δ := by
        intro hlt
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hlt⟩)
      rw [not_lt] at hnot
      simp only [Prod.dist_eq, le_max_iff] at hnot
      rw [one_le_div (sq_pos_of_pos hδ_pos)]
      rcases hnot with hd1 | hd2 | hd3
      · rw [Real.dist_eq, abs_sub_comm] at hd1
        have hsq : δ ^ 2 ≤ (Y.1 - (p.1 : ℝ) / n₁ m) ^ 2 := by
          nlinarith [hδ_pos, hd1, sq_abs (Y.1 - (p.1 : ℝ) / n₁ m)]
        linarith [sq_nonneg (Y.2.1 - (p.2.1 : ℝ) / n₂ m), sq_nonneg (Y.2.2 - (p.2.2 : ℝ) / n₃ m)]
      · rw [Real.dist_eq, abs_sub_comm] at hd2
        have hsq : δ ^ 2 ≤ (Y.2.1 - (p.2.1 : ℝ) / n₂ m) ^ 2 := by
          nlinarith [hδ_pos, hd2, sq_abs (Y.2.1 - (p.2.1 : ℝ) / n₂ m)]
        linarith [sq_nonneg (Y.1 - (p.1 : ℝ) / n₁ m), sq_nonneg (Y.2.2 - (p.2.2 : ℝ) / n₃ m)]
      · rw [Real.dist_eq, abs_sub_comm] at hd3
        have hsq : δ ^ 2 ≤ (Y.2.2 - (p.2.2 : ℝ) / n₃ m) ^ 2 := by
          nlinarith [hδ_pos, hd3, sq_abs (Y.2.2 - (p.2.2 : ℝ) / n₃ m)]
        linarith [sq_nonneg (Y.1 - (p.1 : ℝ) / n₁ m), sq_nonneg (Y.2.1 - (p.2.1 : ℝ) / n₂ m)]
    calc ∑ p ∈ I3 \ Good, |a m p.1 p.2.1 p.2.2 - h Y| * w p.1 p.2.1 p.2.2
        ≤ ∑ p ∈ I3 \ Good,
            (3 * M_b / δ ^ 2) * ((Y.1 - (p.1 : ℝ) / n₁ m) ^ 2 + (Y.2.1 - (p.2.1 : ℝ) / n₂ m) ^ 2 +
              (Y.2.2 - (p.2.2 : ℝ) / n₃ m) ^ 2) * w p.1 p.2.1 p.2.2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have ha := h1 p hp
          have hb := h2 p hp
          have hw := hw_nonneg p.1 p.2.1 p.2.2
          have h3 : |a m p.1 p.2.1 p.2.2 - h Y| ≤
              (3 * M_b / δ ^ 2) * ((Y.1 - (p.1 : ℝ) / n₁ m) ^ 2 +
                (Y.2.1 - (p.2.1 : ℝ) / n₂ m) ^ 2 + (Y.2.2 - (p.2.2 : ℝ) / n₃ m) ^ 2) := by
            calc |a m p.1 p.2.1 p.2.2 - h Y|
                ≤ 3 * M_b := ha
              _ = (3 * M_b) * 1 := (mul_one _).symm
              _ ≤ (3 * M_b) * (((Y.1 - (p.1 : ℝ) / n₁ m) ^ 2 +
                    (Y.2.1 - (p.2.1 : ℝ) / n₂ m) ^ 2 + (Y.2.2 - (p.2.2 : ℝ) / n₃ m) ^ 2) / δ ^ 2) :=
                  mul_le_mul_of_nonneg_left hb (by positivity)
              _ = _ := by ring
          exact mul_le_mul_of_nonneg_right h3 hw
      _ ≤ ∑ p ∈ I3,
            (3 * M_b / δ ^ 2) * ((Y.1 - (p.1 : ℝ) / n₁ m) ^ 2 + (Y.2.1 - (p.2.1 : ℝ) / n₂ m) ^ 2 +
              (Y.2.2 - (p.2.2 : ℝ) / n₃ m) ^ 2) * w p.1 p.2.1 p.2.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ ↦ ?_
          have hw := hw_nonneg p.1 p.2.1 p.2.2
          positivity
      _ = (3 * M_b / δ ^ 2) *
            ((∑ i ∈ Finset.range (n₁ m + 1), (Y.1 - (i : ℝ) / n₁ m) ^ 2 * bernEval (n₁ m) i Y.1) +
             (∑ j ∈ Finset.range (n₂ m + 1),
               (Y.2.1 - (j : ℝ) / n₂ m) ^ 2 * bernEval (n₂ m) j Y.2.1) +
             (∑ k ∈ Finset.range (n₃ m + 1),
               (Y.2.2 - (k : ℝ) / n₃ m) ^ 2 * bernEval (n₃ m) k Y.2.2)) := by
          have hs1 : ∑ p ∈ I3, (Y.1 - (p.1 : ℝ) / n₁ m) ^ 2 * w p.1 p.2.1 p.2.2 =
              ∑ i ∈ Finset.range (n₁ m + 1),
                (Y.1 - (i : ℝ) / n₁ m) ^ 2 * bernEval (n₁ m) i Y.1 := by
            dsimp [I3, w]
            simp only [Finset.sum_product, ← Finset.mul_sum, sum_bernEval, mul_one]
          have hs2 : ∑ p ∈ I3, (Y.2.1 - (p.2.1 : ℝ) / n₂ m) ^ 2 * w p.1 p.2.1 p.2.2 =
              ∑ j ∈ Finset.range (n₂ m + 1),
                (Y.2.1 - (j : ℝ) / n₂ m) ^ 2 * bernEval (n₂ m) j Y.2.1 := by
            dsimp [I3, w]
            simp only [Finset.sum_product]
            have hinner : ∀ i j : ℕ,
                (∑ k ∈ Finset.range (n₃ m + 1),
                  (Y.2.1 - (j : ℝ) / n₂ m) ^ 2 *
                    (bernEval (n₁ m) i Y.1 * bernEval (n₂ m) j Y.2.1 * bernEval (n₃ m) k Y.2.2)) =
                bernEval (n₁ m) i Y.1 *
                  ((Y.2.1 - (j : ℝ) / n₂ m) ^ 2 * bernEval (n₂ m) j Y.2.1) := by
              intro i j
              calc ∑ k ∈ Finset.range (n₃ m + 1),
                    (Y.2.1 - (j : ℝ) / n₂ m) ^ 2 *
                      (bernEval (n₁ m) i Y.1 * bernEval (n₂ m) j Y.2.1 * bernEval (n₃ m) k Y.2.2)
                  = (bernEval (n₁ m) i Y.1 *
                      ((Y.2.1 - (j : ℝ) / n₂ m) ^ 2 * bernEval (n₂ m) j Y.2.1)) *
                      ∑ k ∈ Finset.range (n₃ m + 1), bernEval (n₃ m) k Y.2.2 := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ ↦ by ring
                _ = bernEval (n₁ m) i Y.1 *
                      ((Y.2.1 - (j : ℝ) / n₂ m) ^ 2 * bernEval (n₂ m) j Y.2.1) := by
                    rw [sum_bernEval, mul_one]
            simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sum_bernEval, one_mul]
          have hs3 : ∑ p ∈ I3, (Y.2.2 - (p.2.2 : ℝ) / n₃ m) ^ 2 * w p.1 p.2.1 p.2.2 =
              ∑ k ∈ Finset.range (n₃ m + 1),
                (Y.2.2 - (k : ℝ) / n₃ m) ^ 2 * bernEval (n₃ m) k Y.2.2 := by
            dsimp [I3, w]
            simp only [Finset.sum_product]
            let S3 := ∑ k ∈ Finset.range (n₃ m + 1),
              (Y.2.2 - (k : ℝ) / n₃ m) ^ 2 * bernEval (n₃ m) k Y.2.2
            have hinner : ∀ i j : ℕ,
                (∑ k ∈ Finset.range (n₃ m + 1),
                  (Y.2.2 - (k : ℝ) / n₃ m) ^ 2 *
                    (bernEval (n₁ m) i Y.1 * bernEval (n₂ m) j Y.2.1 * bernEval (n₃ m) k Y.2.2)) =
                bernEval (n₁ m) i Y.1 * (bernEval (n₂ m) j Y.2.1 * S3) := by
              intro i j
              dsimp [S3]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sum_bernEval, one_mul]
            rfl
          have hlin : ∑ p ∈ I3, (3 * M_b / δ ^ 2) *
              ((Y.1 - (p.1 : ℝ) / n₁ m) ^ 2 + (Y.2.1 - (p.2.1 : ℝ) / n₂ m) ^ 2 +
                (Y.2.2 - (p.2.2 : ℝ) / n₃ m) ^ 2) * w p.1 p.2.1 p.2.2 =
              (3 * M_b / δ ^ 2) *
                ((∑ p ∈ I3, (Y.1 - (p.1 : ℝ) / n₁ m) ^ 2 * w p.1 p.2.1 p.2.2) +
                 (∑ p ∈ I3, (Y.2.1 - (p.2.1 : ℝ) / n₂ m) ^ 2 * w p.1 p.2.1 p.2.2) +
                 (∑ p ∈ I3, (Y.2.2 - (p.2.2 : ℝ) / n₃ m) ^ 2 * w p.1 p.2.1 p.2.2)) := by
            simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ by ring
          rw [hlin, hs1, hs2, hs3]
      _ ≤ (3 * M_b / δ ^ 2) * (1 / (n₁ m : ℝ) + 1 / (n₂ m : ℝ) + 1 / (n₃ m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact add_le_add (add_le_add (sum_bernEval_sq_le hn₁_pos.ne' hY.1)
            (sum_bernEval_sq_le hn₂_pos.ne' hY.2.1)) (sum_bernEval_sq_le hn₃_pos.ne' hY.2.2)
      _ ≤ (3 * M_b / δ ^ 2) * (3 / (m : ℝ)) := by
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1' : 1 / (n₁ m : ℝ) ≤ 1 / (m : ℝ) :=
            one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr (hn₁ m hm1))
          have h2' : 1 / (n₂ m : ℝ) ≤ 1 / (m : ℝ) :=
            one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr (hn₂ m hm1))
          have h3' : 1 / (n₃ m : ℝ) ≤ 1 / (m : ℝ) :=
            one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr (hn₃ m hm1))
          linarith [h1', h2', h3',
            show 1 / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) = 3 / (m : ℝ) by ring]
      _ < ε / 4 := by
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
          have hlt : 40 * M_b / (δ ^ 2 * ε) < m := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hmN₂)
          have hden : 0 < δ ^ 2 * ε := by positivity
          rw [div_lt_iff₀ hden] at hlt
          have hmul' : (3 * M_b / δ ^ 2) * (3 / (m : ℝ)) = (9 * M_b) / (δ ^ 2 * m) := by ring
          rw [hmul', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hδ_pos, hM_pos]
  rw [hdiff_eq]
  calc |∑ p ∈ I3, (a m p.1 p.2.1 p.2.2 - h Y) * w p.1 p.2.1 p.2.2|
      ≤ ∑ p ∈ I3, |(a m p.1 p.2.1 p.2.2 - h Y) * w p.1 p.2.1 p.2.2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ I3, |a m p.1 p.2.1 p.2.2 - h Y| * w p.1 p.2.1 p.2.2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw_nonneg _ _ _)]
    _ = (∑ p ∈ Good, |a m p.1 p.2.1 p.2.2 - h Y| * w p.1 p.2.1 p.2.2) +
          ∑ p ∈ I3 \ Good, |a m p.1 p.2.1 p.2.2 - h Y| * w p.1 p.2.1 p.2.2 :=
        (Finset.sum_sdiff (Finset.filter_subset _ I3)).symm.trans (by rw [add_comm])
    _ < 3 * ε / 4 + ε / 4 := add_lt_add_of_le_of_lt hgood_bound hbad_bound
    _ = ε := by ring

private noncomputable def polyToMv3 (r : Fin 3) (p : ℝ[X]) : MvPolynomial (Fin 3) ℝ :=
  p.eval₂ MvPolynomial.C (MvPolynomial.X r)

private lemma eval_polyToMv3 (r : Fin 3) (p : ℝ[X]) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (polyToMv3 r p) = p.eval (x r) := by
  dsimp [polyToMv3]
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.eval₂_add, ihp, ihq]
  | monomial n c => simp [Polynomial.eval₂_monomial]

private noncomputable def bernsteinGridPoly3 (n : ℕ) (g : ℝ × ℝ × ℝ → ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
    MvPolynomial.C (g ((i : ℝ) / n, (j : ℝ) / n, (k : ℝ) / n)) *
      polyToMv3 0 (bernsteinPolynomial ℝ n i) *
      polyToMv3 1 (bernsteinPolynomial ℝ n j) *
      polyToMv3 2 (bernsteinPolynomial ℝ n k)

private lemma evalTrivariatePoly_bernsteinGridPoly3 (n : ℕ) (g : ℝ × ℝ × ℝ → ℝ)
    (Y : ℝ × ℝ × ℝ) :
    evalTrivariatePoly (bernsteinGridPoly3 n g) Y =
      bernGridSum n n n
        (fun i j k ↦ g ((i : ℝ) / n, (j : ℝ) / n, (k : ℝ) / n)) Y := by
  simp [evalTrivariatePoly, bernsteinGridPoly3, bernGridSum, eval_polyToMv3, bernEval]

private noncomputable def affineRescalePoly3 (M : ℝ) (Q : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun r : Fin 3 ↦ MvPolynomial.C (1 / (2 * M)) * MvPolynomial.X r + MvPolynomial.C (1 / 2)) Q

private lemma evalTrivariatePoly_affineRescalePoly3 {M : ℝ} (hM : M ≠ 0)
    (Q : MvPolynomial (Fin 3) ℝ) (Y : ℝ × ℝ × ℝ) :
    evalTrivariatePoly (affineRescalePoly3 M Q) Y =
      evalTrivariatePoly Q
        ((Y.1 + M) / (2 * M), (Y.2.1 + M) / (2 * M), (Y.2.2 + M) / (2 * M)) := by
  have hev : ∀ x : Fin 3 → ℝ,
      MvPolynomial.eval x (affineRescalePoly3 M Q) =
        MvPolynomial.eval (fun r : Fin 3 ↦ (1 / (2 * M)) * x r + 1 / 2) Q := by
    intro x
    dsimp [affineRescalePoly3]
    induction Q using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.eval₂_C]
    | add p q ihp ihq => rw [MvPolynomial.eval₂_add, map_add, map_add, ihp, ihq]
    | mul_X p r ihp =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_add,
        MvPolynomial.eval_C, MvPolynomial.eval_X, ihp]
  rw [evalTrivariatePoly, hev]
  dsimp [evalTrivariatePoly]
  refine congr_arg (fun f ↦ MvPolynomial.eval f Q) (funext fun r ↦ ?_)
  fin_cases r <;> simp <;> field_simp [hM]

private lemma exists_mvPolynomial_approx_c1 {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 3) ℝ,
      ∀ Y ∈ Icc (-M) M ×ˢ (Icc (-M) M ×ˢ Icc (-M) M),
        |evalTrivariatePoly P Y - φ Y| < ε ∧
        |fderiv ℝ (evalTrivariatePoly P) Y (1, 0, 0) - fderiv ℝ φ Y (1, 0, 0)| < ε ∧
        |fderiv ℝ (evalTrivariatePoly P) Y (0, 1, 0) - fderiv ℝ φ Y (0, 1, 0)| < ε ∧
        |fderiv ℝ (evalTrivariatePoly P) Y (0, 0, 1) - fderiv ℝ φ Y (0, 0, 1)| < ε := by
  let σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun U ↦ (M * (2 * U.1 - 1), M * (2 * U.2.1 - 1), M * (2 * U.2.2 - 1))
  let g : ℝ × ℝ × ℝ → ℝ := φ ∘ σ
  have hσ_cd : ContDiff ℝ 1 σ := by
    unfold σ
    fun_prop
  have hg_cd : ContDiff ℝ 1 g := hφ.comp hσ_cd
  let K01 : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
  have hK01 : IsCompact K01 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let dg1 : ℝ × ℝ × ℝ → ℝ := fun U ↦ fderiv ℝ g U (1, 0, 0)
  let dg2 : ℝ × ℝ × ℝ → ℝ := fun U ↦ fderiv ℝ g U (0, 1, 0)
  let dg3 : ℝ × ℝ × ℝ → ℝ := fun U ↦ fderiv ℝ g U (0, 0, 1)
  have hdg1_c : Continuous dg1 := (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdg2_c : Continuous dg2 := (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdg3_c : Continuous dg3 := (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let η : ℝ := min ε (2 * M * ε)
  have hη : 0 < η := lt_min hε (by positivity)
  obtain ⟨N0, hN0_ge, hN0⟩ := tendsto_bernGridSum_uniform
    (n₁ := fun m ↦ m) (n₂ := fun m ↦ m) (n₃ := fun m ↦ m)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun m i j k ↦ g ((i : ℝ) / m, (j : ℝ) / m, (k : ℝ) / m))
    hg_cd.continuous.continuousOn
    (fun δ hδ ↦ ⟨1, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simpa using hδ⟩)
    η hη
  have huc1 : UniformContinuousOn dg1 K01 :=
    hK01.uniformContinuousOn_of_continuous hdg1_c.continuousOn
  have huc2 : UniformContinuousOn dg2 K01 :=
    hK01.uniformContinuousOn_of_continuous hdg2_c.continuousOn
  have huc3 : UniformContinuousOn dg3 K01 :=
    hK01.uniformContinuousOn_of_continuous hdg3_c.continuousOn
  have hdiff1 : ∀ δ > 0, ∃ N : ℕ, N ≥ 1 ∧ ∀ m ≥ N, ∀ i ≤ m, ∀ j ≤ m + 1, ∀ k ≤ m + 1,
      |(m + 1 : ℝ) * (g (((i : ℝ) + 1) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)) -
        g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1))) -
        dg1 ((i : ℝ) / m, (j : ℝ) / (m + 1), (k : ℝ) / (m + 1))| < δ := by
    intro δ hδ
    rw [Metric.uniformContinuousOn_iff] at huc1
    obtain ⟨r, hr_pos, hr⟩ := huc1 δ hδ
    obtain ⟨Nr, hNr⟩ := exists_nat_gt (2 / r)
    refine ⟨max Nr 1, le_max_right _ _, fun m hm i hi j hj k hk ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right Nr 1) hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    let a0 : ℝ := (i : ℝ) / ((m : ℝ) + 1)
    let b0 : ℝ := ((i : ℝ) + 1) / ((m : ℝ) + 1)
    have hab : a0 < b0 := by dsimp [a0, b0]; rw [div_lt_div_iff_of_pos_right hm1_pos]; linarith
    let y0 : ℝ := (j : ℝ) / ((m : ℝ) + 1)
    let z0 : ℝ := (k : ℝ) / ((m : ℝ) + 1)
    have hline : ∀ s : ℝ, HasDerivAt (fun t ↦ g (t, y0, z0)) (dg1 (s, y0, z0)) s := fun s ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ (t, y0, z0)) (1, 0, 0) s :=
        (hasDerivAt_id s).prodMk ((hasDerivAt_const s y0).prodMk (hasDerivAt_const s z0))
      have hg_d : HasFDerivAt g (fderiv ℝ g (s, y0, z0)) (s, y0, z0) :=
        (hg_cd.differentiable one_ne_zero (s, y0, z0)).hasFDerivAt
      have hres := hg_d.comp_hasDerivAt s harg
      exact hres
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ g (t, y0, z0))
      (fun t ↦ dg1 (t, y0, z0)) hab
      (fun s _ ↦ (hline s).continuousAt.continuousWithinAt) (fun s _ ↦ hline s)
    have hslope : (m + 1 : ℝ) * (g (b0, y0, z0) - g (a0, y0, z0)) = dg1 (ξ, y0, z0) := by
      have hba : b0 - a0 = 1 / ((m : ℝ) + 1) := by dsimp [a0, b0]; ring
      rw [hba, div_eq_mul_inv, one_div, inv_inv, mul_comm] at hξ_eq
      exact hξ_eq.symm
    have hξ_K : (ξ, y0, z0) ∈ K01 := by
      have ha0 : 0 ≤ a0 := by dsimp [a0]; positivity
      have hb1 : b0 ≤ 1 := by
        dsimp [b0]; rw [div_le_one hm1_pos]; exact_mod_cast Nat.succ_le_succ hi
      refine ⟨⟨le_trans ha0 hξ_mem.1.le, le_trans hξ_mem.2.le hb1⟩,
        ⟨by dsimp [y0]; positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hm1_pos.le⟩,
        ⟨by dsimp [z0]; positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hm1_pos.le⟩⟩
    have him_K : ((i : ℝ) / m, y0, z0) ∈ K01 :=
      ⟨⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hi) hm_pos.le⟩, hξ_K.2.1, hξ_K.2.2⟩
    have hdist_lt : dist (ξ, y0, z0) ((i : ℝ) / m, y0, z0) < r := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      have h0 : 0 < r := hr_pos
      have hξ_diff : |ξ - (i : ℝ) / m| ≤ 2 / ((m : ℝ) + 1) := by
        have h1 : |ξ - a0| ≤ 1 / ((m : ℝ) + 1) := by
          rw [abs_of_pos (sub_pos.mpr hξ_mem.1)]
          have : b0 - a0 = 1 / ((m : ℝ) + 1) := by dsimp [a0, b0]; ring
          linarith [hξ_mem.2]
        have h2 : |a0 - (i : ℝ) / m| ≤ 1 / ((m : ℝ) + 1) := by
          dsimp [a0]
          have heq : (i : ℝ) / ((m : ℝ) + 1) - (i : ℝ) / m =
              -((i : ℝ) / (m * ((m : ℝ) + 1))) := by field_simp [hm_pos.ne', hm1_pos.ne']; ring
          rw [heq, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hm1_pos]
          have him : (i : ℝ) ≤ m := Nat.cast_le.mpr hi
          nlinarith
        have hadd : 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by ring
        linarith [abs_sub_le ξ a0 ((i : ℝ) / m)]
      have hm_gt : 2 / r < m := lt_of_lt_of_le hNr (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
      rw [div_lt_iff₀ hr_pos] at hm_gt
      have h2r : 2 / ((m : ℝ) + 1) < r := by
        rw [div_lt_iff₀ hm1_pos]
        nlinarith
      simpa [max_eq_left h0.le] using lt_of_le_of_lt hξ_diff h2r
    rw [show (((i : ℝ) + 1) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)) = (b0, y0, z0)
      by rfl,
      show ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)) = (a0, y0, z0) by rfl,
      hslope, ← Real.dist_eq]
    exact hr _ hξ_K _ him_K hdist_lt
  have hdiff2 : ∀ δ > 0, ∃ N : ℕ, N ≥ 1 ∧ ∀ m ≥ N, ∀ i ≤ m + 1, ∀ j ≤ m, ∀ k ≤ m + 1,
      |(m + 1 : ℝ) * (g ((i : ℝ) / (m + 1), ((j : ℝ) + 1) / (m + 1), (k : ℝ) / (m + 1)) -
        g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1))) -
        dg2 ((i : ℝ) / (m + 1), (j : ℝ) / m, (k : ℝ) / (m + 1))| < δ := by
    intro δ hδ
    rw [Metric.uniformContinuousOn_iff] at huc2
    obtain ⟨r, hr_pos, hr⟩ := huc2 δ hδ
    obtain ⟨Nr, hNr⟩ := exists_nat_gt (2 / r)
    refine ⟨max Nr 1, le_max_right _ _, fun m hm i hi j hj k hk ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right Nr 1) hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    let a0 : ℝ := (j : ℝ) / ((m : ℝ) + 1)
    let b0 : ℝ := ((j : ℝ) + 1) / ((m : ℝ) + 1)
    have hab : a0 < b0 := by dsimp [a0, b0]; rw [div_lt_div_iff_of_pos_right hm1_pos]; linarith
    let x0 : ℝ := (i : ℝ) / ((m : ℝ) + 1)
    let z0 : ℝ := (k : ℝ) / ((m : ℝ) + 1)
    have hline : ∀ s : ℝ, HasDerivAt (fun t ↦ g (x0, t, z0)) (dg2 (x0, s, z0)) s := fun s ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ (x0, t, z0)) (0, 1, 0) s :=
        (hasDerivAt_const s x0).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s z0))
      have hg_d : HasFDerivAt g (fderiv ℝ g (x0, s, z0)) (x0, s, z0) :=
        (hg_cd.differentiable one_ne_zero (x0, s, z0)).hasFDerivAt
      have hres := hg_d.comp_hasDerivAt s harg
      exact hres
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ g (x0, t, z0))
      (fun t ↦ dg2 (x0, t, z0)) hab
      (fun s _ ↦ (hline s).continuousAt.continuousWithinAt) (fun s _ ↦ hline s)
    have hslope : (m + 1 : ℝ) * (g (x0, b0, z0) - g (x0, a0, z0)) = dg2 (x0, ξ, z0) := by
      have hba : b0 - a0 = 1 / ((m : ℝ) + 1) := by dsimp [a0, b0]; ring
      rw [hba, div_eq_mul_inv, one_div, inv_inv, mul_comm] at hξ_eq
      exact hξ_eq.symm
    have hξ_K : (x0, ξ, z0) ∈ K01 := by
      have ha0 : 0 ≤ a0 := by dsimp [a0]; positivity
      have hb1 : b0 ≤ 1 := by
        dsimp [b0]; rw [div_le_one hm1_pos]; exact_mod_cast Nat.succ_le_succ hj
      refine ⟨⟨by dsimp [x0]; positivity, div_le_one_of_le₀ (by exact_mod_cast hi) hm1_pos.le⟩,
        ⟨le_trans ha0 hξ_mem.1.le, le_trans hξ_mem.2.le hb1⟩,
        ⟨by dsimp [z0]; positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hm1_pos.le⟩⟩
    have hjm_K : (x0, (j : ℝ) / m, z0) ∈ K01 :=
      ⟨hξ_K.1, ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hj) hm_pos.le⟩, hξ_K.2.2⟩
    have hdist_lt : dist (x0, ξ, z0) (x0, (j : ℝ) / m, z0) < r := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      have h0 : 0 < r := hr_pos
      have hξ_diff : |ξ - (j : ℝ) / m| ≤ 2 / ((m : ℝ) + 1) := by
        have h1 : |ξ - a0| ≤ 1 / ((m : ℝ) + 1) := by
          rw [abs_of_pos (sub_pos.mpr hξ_mem.1)]
          have : b0 - a0 = 1 / ((m : ℝ) + 1) := by dsimp [a0, b0]; ring
          linarith [hξ_mem.2]
        have h2 : |a0 - (j : ℝ) / m| ≤ 1 / ((m : ℝ) + 1) := by
          dsimp [a0]
          have heq : (j : ℝ) / ((m : ℝ) + 1) - (j : ℝ) / m =
              -((j : ℝ) / (m * ((m : ℝ) + 1))) := by field_simp [hm_pos.ne', hm1_pos.ne']; ring
          rw [heq, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hm1_pos]
          have hjm : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
          nlinarith
        have hadd : 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by ring
        linarith [abs_sub_le ξ a0 ((j : ℝ) / m)]
      have hm_gt : 2 / r < m := lt_of_lt_of_le hNr (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
      rw [div_lt_iff₀ hr_pos] at hm_gt
      have h2r : 2 / ((m : ℝ) + 1) < r := by
        rw [div_lt_iff₀ hm1_pos]
        nlinarith
      simpa [max_eq_left h0.le] using lt_of_le_of_lt hξ_diff h2r
    rw [show ((i : ℝ) / (m + 1), ((j : ℝ) + 1) / (m + 1), (k : ℝ) / (m + 1)) = (x0, b0, z0)
      by rfl,
      show ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)) = (x0, a0, z0) by rfl,
      hslope, ← Real.dist_eq]
    exact hr _ hξ_K _ hjm_K hdist_lt
  have hdiff3 : ∀ δ > 0, ∃ N : ℕ, N ≥ 1 ∧ ∀ m ≥ N, ∀ i ≤ m + 1, ∀ j ≤ m + 1, ∀ k ≤ m,
      |(m + 1 : ℝ) * (g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), ((k : ℝ) + 1) / (m + 1)) -
        g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1))) -
        dg3 ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / m)| < δ := by
    intro δ hδ
    rw [Metric.uniformContinuousOn_iff] at huc3
    obtain ⟨r, hr_pos, hr⟩ := huc3 δ hδ
    obtain ⟨Nr, hNr⟩ := exists_nat_gt (2 / r)
    refine ⟨max Nr 1, le_max_right _ _, fun m hm i hi j hj k hk ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right Nr 1) hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    let a0 : ℝ := (k : ℝ) / ((m : ℝ) + 1)
    let b0 : ℝ := ((k : ℝ) + 1) / ((m : ℝ) + 1)
    have hab : a0 < b0 := by dsimp [a0, b0]; rw [div_lt_div_iff_of_pos_right hm1_pos]; linarith
    let x0 : ℝ := (i : ℝ) / ((m : ℝ) + 1)
    let y0 : ℝ := (j : ℝ) / ((m : ℝ) + 1)
    have hline : ∀ s : ℝ, HasDerivAt (fun t ↦ g (x0, y0, t)) (dg3 (x0, y0, s)) s := fun s ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ (x0, y0, t)) (0, 0, 1) s :=
        (hasDerivAt_const s x0).prodMk ((hasDerivAt_const s y0).prodMk (hasDerivAt_id s))
      have hg_d : HasFDerivAt g (fderiv ℝ g (x0, y0, s)) (x0, y0, s) :=
        (hg_cd.differentiable one_ne_zero (x0, y0, s)).hasFDerivAt
      have hres := hg_d.comp_hasDerivAt s harg
      exact hres
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ g (x0, y0, t))
      (fun t ↦ dg3 (x0, y0, t)) hab
      (fun s _ ↦ (hline s).continuousAt.continuousWithinAt) (fun s _ ↦ hline s)
    have hslope : (m + 1 : ℝ) * (g (x0, y0, b0) - g (x0, y0, a0)) = dg3 (x0, y0, ξ) := by
      have hba : b0 - a0 = 1 / ((m : ℝ) + 1) := by dsimp [a0, b0]; ring
      rw [hba, div_eq_mul_inv, one_div, inv_inv, mul_comm] at hξ_eq
      exact hξ_eq.symm
    have hξ_K : (x0, y0, ξ) ∈ K01 := by
      have ha0 : 0 ≤ a0 := by dsimp [a0]; positivity
      have hb1 : b0 ≤ 1 := by
        dsimp [b0]; rw [div_le_one hm1_pos]; exact_mod_cast Nat.succ_le_succ hk
      refine ⟨⟨by dsimp [x0]; positivity, div_le_one_of_le₀ (by exact_mod_cast hi) hm1_pos.le⟩,
        ⟨by dsimp [y0]; positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hm1_pos.le⟩,
        ⟨le_trans ha0 hξ_mem.1.le, le_trans hξ_mem.2.le hb1⟩⟩
    have hkm_K : (x0, y0, (k : ℝ) / m) ∈ K01 :=
      ⟨hξ_K.1, hξ_K.2.1, ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hk) hm_pos.le⟩⟩
    have hdist_lt : dist (x0, y0, ξ) (x0, y0, (k : ℝ) / m) < r := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      have h0 : 0 < r := hr_pos
      have hξ_diff : |ξ - (k : ℝ) / m| ≤ 2 / ((m : ℝ) + 1) := by
        have h1 : |ξ - a0| ≤ 1 / ((m : ℝ) + 1) := by
          rw [abs_of_pos (sub_pos.mpr hξ_mem.1)]
          have : b0 - a0 = 1 / ((m : ℝ) + 1) := by dsimp [a0, b0]; ring
          linarith [hξ_mem.2]
        have h2 : |a0 - (k : ℝ) / m| ≤ 1 / ((m : ℝ) + 1) := by
          dsimp [a0]
          have heq : (k : ℝ) / ((m : ℝ) + 1) - (k : ℝ) / m =
              -((k : ℝ) / (m * ((m : ℝ) + 1))) := by field_simp [hm_pos.ne', hm1_pos.ne']; ring
          rw [heq, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hm1_pos]
          have hkm : (k : ℝ) ≤ m := Nat.cast_le.mpr hk
          nlinarith
        have hadd : 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by ring
        linarith [abs_sub_le ξ a0 ((k : ℝ) / m)]
      have hm_gt : 2 / r < m := lt_of_lt_of_le hNr (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
      rw [div_lt_iff₀ hr_pos] at hm_gt
      have h2r : 2 / ((m : ℝ) + 1) < r := by
        rw [div_lt_iff₀ hm1_pos]
        nlinarith
      simpa [max_eq_left h0.le] using lt_of_le_of_lt hξ_diff h2r
    rw [show ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), ((k : ℝ) + 1) / (m + 1)) = (x0, y0, b0)
      by rfl,
      show ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)) = (x0, y0, a0) by rfl,
      hslope, ← Real.dist_eq]
    exact hr _ hξ_K _ hkm_K hdist_lt
  obtain ⟨N1, hN1_ge, hN1⟩ := tendsto_bernGridSum_uniform
    (n₁ := fun m ↦ m) (n₂ := fun m ↦ m + 1) (n₃ := fun m ↦ m + 1)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ Nat.le_succ _) (fun _ _ ↦ Nat.le_succ _)
    (fun m i j k ↦ (m + 1 : ℝ) *
      (g (((i : ℝ) + 1) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)) -
        g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1))))
    hdg1_c.continuousOn
    (fun δ hδ ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hdiff1 δ hδ) η hη
  obtain ⟨N2, hN2_ge, hN2⟩ := tendsto_bernGridSum_uniform
    (n₁ := fun m ↦ m + 1) (n₂ := fun m ↦ m) (n₃ := fun m ↦ m + 1)
    (fun _ _ ↦ Nat.le_succ _) (fun _ _ ↦ le_rfl) (fun _ _ ↦ Nat.le_succ _)
    (fun m i j k ↦ (m + 1 : ℝ) *
      (g ((i : ℝ) / (m + 1), ((j : ℝ) + 1) / (m + 1), (k : ℝ) / (m + 1)) -
        g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1))))
    hdg2_c.continuousOn
    (fun δ hδ ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hdiff2 δ hδ) η hη
  obtain ⟨N3, hN3_ge, hN3⟩ := tendsto_bernGridSum_uniform
    (n₁ := fun m ↦ m + 1) (n₂ := fun m ↦ m + 1) (n₃ := fun m ↦ m)
    (fun _ _ ↦ Nat.le_succ _) (fun _ _ ↦ Nat.le_succ _) (fun _ _ ↦ le_rfl)
    (fun m i j k ↦ (m + 1 : ℝ) *
      (g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), ((k : ℝ) + 1) / (m + 1)) -
        g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1))))
    hdg3_c.continuousOn
    (fun δ hδ ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hdiff3 δ hδ) η hη
  let m := max N0 (max N1 (max N2 N3))
  have hm1 : 1 ≤ m := le_trans hN0_ge (le_max_left _ _)
  let n := m + 1
  refine ⟨affineRescalePoly3 M (bernsteinGridPoly3 n g), fun Y hY ↦ ?_⟩
  let invσ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun Z ↦ ((Z.1 + M) / (2 * M), (Z.2.1 + M) / (2 * M), (Z.2.2 + M) / (2 * M))
  let U := invσ Y
  have hU_mem : U ∈ K01 := by
    refine ⟨⟨div_nonneg (by linarith [hY.1.1]) (by positivity), ?_⟩,
      ⟨div_nonneg (by linarith [hY.2.1.1]) (by positivity), ?_⟩,
      ⟨div_nonneg (by linarith [hY.2.2.1]) (by positivity), ?_⟩⟩
    · dsimp [U, invσ]; rw [div_le_one (by positivity)]; linarith [hY.1.2]
    · dsimp [U, invσ]; rw [div_le_one (by positivity)]; linarith [hY.2.1.2]
    · dsimp [U, invσ]; rw [div_le_one (by positivity)]; linarith [hY.2.2.2]
  have hinvσ : ∀ Z : ℝ × ℝ × ℝ, σ (invσ Z) = Z := fun Z ↦ by
    have hstep : ∀ z : ℝ, M * (2 * ((z + M) / (2 * M)) - 1) = z := fun z ↦ by
      rw [mul_div_assoc', mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
        mul_sub, mul_one, mul_div_cancel₀ _ hM.ne']
      ring
    ext <;> dsimp [σ, invσ] <;> exact hstep _
  have hσU : σ U = Y := hinvσ Y
  let B_n : ℝ × ℝ × ℝ → ℝ := fun Z ↦ bernGridSum n n n
    (fun i j k ↦ g ((i : ℝ) / n, (j : ℝ) / n, (k : ℝ) / n)) Z
  have hP_eq : evalTrivariatePoly (affineRescalePoly3 M (bernsteinGridPoly3 n g)) = B_n ∘ invσ := by
    ext Z
    rw [evalTrivariatePoly_affineRescalePoly3 hM.ne', evalTrivariatePoly_bernsteinGridPoly3]
    rfl
  have hφ_eq : φ = g ∘ invσ := funext fun Z ↦ by
    dsimp [g]
    rw [hinvσ]
  have hB_cd : ContDiff ℝ 1 B_n := by
    dsimp [B_n, bernGridSum, bernEval]
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ ?_
    have hp1 : ContDiff ℝ 1 (fun Z : ℝ × ℝ × ℝ ↦ (bernsteinPolynomial ℝ n i).eval Z.1) := by
      simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    have hp2 : ContDiff ℝ 1 (fun Z : ℝ × ℝ × ℝ ↦ (bernsteinPolynomial ℝ n j).eval Z.2.1) := by
      simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    have hp3 : ContDiff ℝ 1 (fun Z : ℝ × ℝ × ℝ ↦ (bernsteinPolynomial ℝ n k).eval Z.2.2) := by
      simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    exact ((contDiff_const.mul hp1).mul hp2).mul hp3
  have hdB1 : fderiv ℝ B_n U (1, 0, 0) =
      bernGridSum m (m + 1) (m + 1)
        (fun i j k ↦ (m + 1 : ℝ) *
          (g (((i : ℝ) + 1) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)) -
            g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)))) U := by
    have hline : HasDerivAt (fun x ↦ B_n (x, U.2.1, U.2.2)) (fderiv ℝ B_n U (1, 0, 0)) U.1 := by
      have harg : HasDerivAt (fun x : ℝ ↦ (x, U.2.1, U.2.2)) (1, 0, 0) U.1 :=
        (hasDerivAt_id U.1).prodMk
          ((hasDerivAt_const U.1 U.2.1).prodMk (hasDerivAt_const U.1 U.2.2))
      exact ((hB_cd.differentiable one_ne_zero U).hasFDerivAt.comp_hasDerivAt U.1 harg)
    have hfun : (fun x ↦ B_n (x, U.2.1, U.2.2)) =
        fun x ↦ ∑ i ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            g ((i : ℝ) / n, (j : ℝ) / n, (k : ℝ) / n) * bernEval n j U.2.1 * bernEval n k U.2.2) *
            bernEval n i x := by
      ext x
      dsimp [B_n, bernGridSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun] at hline
    have hd := hasDerivAt_bernEval_sum (n := n) (by omega)
      (fun i ↦ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        g ((i : ℝ) / n, (j : ℝ) / n, (k : ℝ) / n) * bernEval n j U.2.1 * bernEval n k U.2.2) U.1
    rw [hline.unique hd]
    dsimp [bernGridSum, n]
    simp only [Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdB2 : fderiv ℝ B_n U (0, 1, 0) =
      bernGridSum (m + 1) m (m + 1)
        (fun i j k ↦ (m + 1 : ℝ) *
          (g ((i : ℝ) / (m + 1), ((j : ℝ) + 1) / (m + 1), (k : ℝ) / (m + 1)) -
            g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)))) U := by
    have hline : HasDerivAt (fun y ↦ B_n (U.1, y, U.2.2)) (fderiv ℝ B_n U (0, 1, 0)) U.2.1 := by
      have harg : HasDerivAt (fun y : ℝ ↦ (U.1, y, U.2.2)) (0, 1, 0) U.2.1 :=
        (hasDerivAt_const U.2.1 U.1).prodMk
          ((hasDerivAt_id U.2.1).prodMk (hasDerivAt_const U.2.1 U.2.2))
      exact ((hB_cd.differentiable one_ne_zero U).hasFDerivAt.comp_hasDerivAt U.2.1 harg)
    have hfun : (fun y ↦ B_n (U.1, y, U.2.2)) =
        fun y ↦ ∑ j ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            g ((i : ℝ) / n, (j : ℝ) / n, (k : ℝ) / n) * bernEval n i U.1 * bernEval n k U.2.2) *
            bernEval n j y := by
      ext y
      dsimp [B_n, bernGridSum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun] at hline
    have hd := hasDerivAt_bernEval_sum (n := n) (by omega)
      (fun j ↦ ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        g ((i : ℝ) / n, (j : ℝ) / n, (k : ℝ) / n) * bernEval n i U.1 * bernEval n k U.2.2) U.2.1
    rw [hline.unique hd]
    dsimp [bernGridSum, n]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdB3 : fderiv ℝ B_n U (0, 0, 1) =
      bernGridSum (m + 1) (m + 1) m
        (fun i j k ↦ (m + 1 : ℝ) *
          (g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), ((k : ℝ) + 1) / (m + 1)) -
            g ((i : ℝ) / (m + 1), (j : ℝ) / (m + 1), (k : ℝ) / (m + 1)))) U := by
    have hline : HasDerivAt (fun z ↦ B_n (U.1, U.2.1, z)) (fderiv ℝ B_n U (0, 0, 1)) U.2.2 := by
      have harg : HasDerivAt (fun z : ℝ ↦ (U.1, U.2.1, z)) (0, 0, 1) U.2.2 :=
        (hasDerivAt_const U.2.2 U.1).prodMk
          ((hasDerivAt_const U.2.2 U.2.1).prodMk (hasDerivAt_id U.2.2))
      exact ((hB_cd.differentiable one_ne_zero U).hasFDerivAt.comp_hasDerivAt U.2.2 harg)
    have hfun : (fun z ↦ B_n (U.1, U.2.1, z)) =
        fun z ↦ ∑ k ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            g ((i : ℝ) / n, (j : ℝ) / n, (k : ℝ) / n) * bernEval n i U.1 * bernEval n j U.2.1) *
            bernEval n k z := by
      ext z
      dsimp [B_n, bernGridSum]
      rw [sum3_rot]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hfun] at hline
    have hd := hasDerivAt_bernEval_sum (n := n) (by omega)
      (fun k ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        g ((i : ℝ) / n, (j : ℝ) / n, (k : ℝ) / n) * bernEval n i U.1 * bernEval n j U.2.1) U.2.2
    rw [hline.unique hd]
    dsimp [bernGridSum, n]
    simp only [Nat.cast_add, Nat.cast_one]
    conv_rhs => rw [sum3_rot]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ ↦ by ring
  have hchain : ∀ {h : ℝ × ℝ × ℝ → ℝ} (hh : ContDiff ℝ 1 h) (v : ℝ × ℝ × ℝ),
      fderiv ℝ (h ∘ invσ) Y v =
        (1 / (2 * M)) * fderiv ℝ h U v := by
    intro h hh v
    have hinv_d : HasFDerivAt invσ
        ((1 / (2 * M)) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) Y := by
      have hlin : invσ = fun Z : ℝ × ℝ × ℝ ↦
          (1 / (2 * M)) • Z + ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) := by
        have hstep : ∀ z : ℝ, (z + M) / (2 * M) = 1 / (2 * M) * z + 1 / 2 := fun z ↦ by
          have h1 : M / (2 * M) = 1 / 2 := by simpa using mul_div_mul_right (1 : ℝ) 2 hM.ne'
          rw [add_div, h1]
          ring
        ext Z <;> dsimp [invσ] <;> simpa only [smul_eq_mul] using hstep _
      rw [hlin]
      exact ((ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.const_smul
        (1 / (2 * M))).add_const _
    have hcomp := (hh.differentiable one_ne_zero U).hasFDerivAt.comp Y hinv_d
    rw [hcomp.fderiv]
    simp [smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP_eq, hφ_eq]
    exact lt_of_lt_of_le (hN0 n (Nat.le_trans (le_max_left _ _) (Nat.le_succ m)) U hU_mem)
      (min_le_left _ _)
  · rw [hP_eq, hφ_eq, hchain hB_cd, hchain hg_cd, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (2 * M)), hdB1]
    have hlt := lt_of_lt_of_le
      (hN1 m (le_trans (le_max_left _ _) (le_max_right _ _)) U hU_mem) (min_le_right _ _)
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  · rw [hP_eq, hφ_eq, hchain hB_cd, hchain hg_cd, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (2 * M)), hdB2]
    have hlt := lt_of_lt_of_le
      (hN2 m (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        U hU_mem) (min_le_right _ _)
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  · rw [hP_eq, hφ_eq, hchain hB_cd, hchain hg_cd, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (2 * M)), hdB3]
    have hlt := lt_of_lt_of_le
      (hN3 m (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        U hU_mem) (min_le_right _ _)
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith

/-! ### No Relaxation Gap (`thm:no_relaxation_gap`) -/

/-- Any triple `(η₀, ν, ηT)` satisfying the polynomial-tested weighted continuity equation
(`IsPolynomialContinuitySolution`) satisfies the `C^1`-tested weighted continuity equation
(`IsWeightedContinuitySolution`) by `C^1` density of polynomials on `[-M, M]^3`. -/
theorem isWeightedContinuitySolution_of_isPolynomialContinuitySolution
    {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q) {T xMin xMax C : ℝ} (hT : 0 < T)
    {η₀ ν ηT : Measure (ℝ × ℝ × ℝ)}
    (hsol : IsPolynomialContinuitySolution f q T xMin xMax C η₀ ν ηT) :
    IsWeightedContinuitySolution f q T xMin xMax C η₀ ν ηT := by
  obtain ⟨hη₀_prob, hν_fin, hηT_fin, hη₀_supp, hν_supp, hηT_supp, hν_mass, hpoly⟩ := hsol
  refine ⟨hη₀_prob, hν_fin, hηT_fin, hη₀_supp, hν_supp, hηT_supp, hν_mass, fun φ hφ ↦ ?_⟩
  let M : ℝ := max T 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
  let Kbox : Set (ℝ × ℝ × ℝ) := Icc (-M) M ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)
  have hKbox_comp : IsCompact Kbox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub_K : compactSpaceTime q T ⊆ Kbox := by
    intro Y hY
    rw [mem_compactSpaceTime_iff, mem_compactStateSpace_iff] at hY
    have hz : -1 ≤ Y.2.1 ∧ Y.2.1 ≤ 1 := abs_le.mp (le_of_pow_le_pow_left₀ hq0.ne' zero_le_one (by
      rw [hq.pow_abs, one_pow]; linarith [hq.pow_nonneg Y.2.2]))
    have hw : -1 ≤ Y.2.2 ∧ Y.2.2 ≤ 1 := abs_le.mp (le_of_pow_le_pow_left₀ hq0.ne' zero_le_one (by
      rw [hq.pow_abs, one_pow]; linarith [hq.pow_nonneg Y.2.1]))
    refine ⟨⟨by linarith [hY.1.1], hY.1.2.trans (le_max_left T 1)⟩,
      ⟨by linarith [hz.1, le_max_right T 1], by linarith [hz.2, le_max_right T 1]⟩,
      ⟨by linarith [hw.1, le_max_right T 1], by linarith [hw.2, le_max_right T 1]⟩⟩
  have hsub_init : compactInitialSpaceTime q xMin xMax ⊆ Kbox := by
    refine Subset.trans ?_ hsub_K
    intro Y hY
    rw [mem_compactInitialSpaceTime_iff, mem_compactInitialSet_iff] at hY
    exact ⟨⟨hY.1.ge, hY.1.le.trans hT.le⟩, hY.2.1⟩
  have hη₀_K : η₀ Kboxᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hsub_init) hη₀_supp
  have hν_K : ν Kboxᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hsub_K) hν_supp
  have hηT_K : ηT Kboxᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hsub_K) hηT_supp
  let ρ := integrabilityExponent f.natDegree
  have hcoeff_cont : Continuous (fun Y : ℝ × ℝ × ℝ ↦
      |Y.2.2 ^ ρ| + |MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldZ f q)| +
        |MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldW f q)|) := by
    have hp : Continuous (fun Y : ℝ × ℝ × ℝ ↦ (![Y.2.1, Y.2.2] : Fin 2 → ℝ)) :=
      continuous_pi fun i ↦ Fin.cases continuous_snd.fst
        (fun j ↦ Fin.cases continuous_snd.snd (fun k ↦ Fin.elim0 k) j) i
    have hmvp : ∀ Q : MvPolynomial (Fin 2) ℝ, Continuous (fun p ↦ MvPolynomial.eval p Q) :=
      fun Q ↦ by simp_rw [MvPolynomial.eval_eq]; fun_prop
    exact ((continuous_abs.comp (continuous_snd.snd.pow ρ)).add
      (continuous_abs.comp ((hmvp _).comp hp))).add
      (continuous_abs.comp ((hmvp _).comp hp))
  obtain ⟨Bc, hBc⟩ := hKbox_comp.exists_bound_of_continuousOn hcoeff_cont.continuousOn
  let B := max Bc 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right Bc 1)
  have hcont_L : ∀ {ψ : ℝ × ℝ × ℝ → ℝ},
      ContDiff ℝ 1 ψ → Continuous (liouvilleDifferential f q ψ) := by
    intro ψ hψ
    have hfderiv := hψ.continuous_fderiv one_ne_zero
    have hp : Continuous (fun Y : ℝ × ℝ × ℝ ↦ (![Y.2.1, Y.2.2] : Fin 2 → ℝ)) :=
      continuous_pi fun i ↦ Fin.cases continuous_snd.fst
        (fun j ↦ Fin.cases continuous_snd.snd (fun k ↦ Fin.elim0 k) j) i
    have hmvp : ∀ Q : MvPolynomial (Fin 2) ℝ, Continuous (fun p ↦ MvPolynomial.eval p Q) :=
      fun Q ↦ by simp_rw [MvPolynomial.eval_eq]; fun_prop
    exact (((hfderiv.clm_apply continuous_const).mul (continuous_snd.snd.pow _)).add
      ((hfderiv.clm_apply continuous_const).mul ((hmvp _).comp hp))).add
      ((hfderiv.clm_apply continuous_const).mul ((hmvp _).comp hp))
  have hint_ae_bound : ∀ (μ : Measure (ℝ × ℝ × ℝ)), IsFiniteMeasure μ → μ Kboxᶜ = 0 →
      ∀ (g₁ g₂ : ℝ × ℝ × ℝ → ℝ), Continuous g₁ → Continuous g₂ →
      ∀ {δ : ℝ}, 0 ≤ δ → (∀ Y ∈ Kbox, |g₁ Y - g₂ Y| ≤ δ) →
      |(∫ Y, g₁ Y ∂μ) - ∫ Y, g₂ Y ∂μ| ≤ δ * μ.real univ := by
    intro μ hμ_fin hμK g₁ g₂ hg₁ hg₂ δ hδ hbound
    have hμ_res : μ.restrict Kbox = μ :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμK)
    have hi1 : Integrable g₁ μ := by
      rw [← hμ_res]
      exact hg₁.continuousOn.integrableOn_compact hKbox_comp
    have hi2 : Integrable g₂ μ := by
      rw [← hμ_res]
      exact hg₂.continuousOn.integrableOn_compact hKbox_comp
    rw [← integral_sub hi1 hi2]
    calc |∫ Y, (g₁ Y - g₂ Y) ∂μ|
        ≤ ∫ Y, ‖g₁ Y - g₂ Y‖ ∂μ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ _, δ ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const δ) ?_
          filter_upwards [mem_ae_iff.mpr hμK] with Y hY
          rw [Real.norm_eq_abs]
          exact hbound Y hY
      _ = δ * μ.real univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  have heps : ∀ ε > 0,
      |(∫ Y, liouvilleDifferential f q φ Y ∂ν) - ((∫ Y, φ Y ∂ηT) - ∫ Y, φ Y ∂η₀)| ≤
        ε * (max C 0 + ηT.real univ + 1) := by
    intro ε hε
    let δ := ε / B
    have hδ : 0 < δ := div_pos hε hB_pos
    obtain ⟨P, hP⟩ := exists_mvPolynomial_approx_c1 hφ hM hδ
    have hP_val : ∀ Y ∈ Kbox, |evalTrivariatePoly P Y - φ Y| ≤ ε := fun Y hY ↦ by
      have h1 := (hP Y hY).1.le
      have hB1 : 1 ≤ B := le_max_right Bc 1
      have hdiv : ε / B ≤ ε := div_le_self hε.le hB1
      exact h1.trans hdiv
    have hP_liouv : ∀ Y ∈ Kbox,
        |liouvilleDifferential f q (evalTrivariatePoly P) Y -
          liouvilleDifferential f q φ Y| ≤ ε := by
      intro Y hY
      obtain ⟨_, hd1, hd2, hd3⟩ := hP Y hY
      have hc := hBc Y hY
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hc
      have hcB : |Y.2.2 ^ ρ| + |MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldZ f q)| +
          |MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldW f q)| ≤ B :=
        hc.trans (le_max_left Bc 1)
      simp only [liouvilleDifferential_def]
      set a1 := fderiv ℝ (evalTrivariatePoly P) Y (1, 0, 0) - fderiv ℝ φ Y (1, 0, 0)
      set a2 := fderiv ℝ (evalTrivariatePoly P) Y (0, 1, 0) - fderiv ℝ φ Y (0, 1, 0)
      set a3 := fderiv ℝ (evalTrivariatePoly P) Y (0, 0, 1) - fderiv ℝ φ Y (0, 0, 1)
      set c1 := Y.2.2 ^ ρ
      set c2 := MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldZ f q)
      set c3 := MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldW f q)
      have hsplit : (fderiv ℝ (evalTrivariatePoly P) Y (1, 0, 0) * c1 +
          fderiv ℝ (evalTrivariatePoly P) Y (0, 1, 0) * c2 +
          fderiv ℝ (evalTrivariatePoly P) Y (0, 0, 1) * c3) -
          (fderiv ℝ φ Y (1, 0, 0) * c1 + fderiv ℝ φ Y (0, 1, 0) * c2 +
            fderiv ℝ φ Y (0, 0, 1) * c3) = a1 * c1 + a2 * c2 + a3 * c3 := by ring
      rw [hsplit]
      calc |a1 * c1 + a2 * c2 + a3 * c3|
          ≤ |a1 * c1 + a2 * c2| + |a3 * c3| := abs_add_le _ _
        _ ≤ |a1 * c1| + |a2 * c2| + |a3 * c3| := by linarith [abs_add_le (a1 * c1) (a2 * c2)]
        _ = |a1| * |c1| + |a2| * |c2| + |a3| * |c3| := by simp only [abs_mul]
        _ ≤ δ * |c1| + δ * |c2| + δ * |c3| := by
            gcongr
        _ = δ * (|c1| + |c2| + |c3|) := by ring
        _ ≤ δ * B := mul_le_mul_of_nonneg_left hcB hδ.le
        _ = ε := by dsimp [δ]; field_simp [hB_pos.ne']
    have hb_ν := hint_ae_bound ν hν_fin hν_K
      (liouvilleDifferential f q (evalTrivariatePoly P)) (liouvilleDifferential f q φ)
      (hcont_L (contDiff_evalTrivariatePoly P)) (hcont_L hφ) hε.le hP_liouv
    have hb_ηT := hint_ae_bound ηT hηT_fin hηT_K (evalTrivariatePoly P) φ
      (contDiff_evalTrivariatePoly P).continuous hφ.continuous hε.le hP_val
    have hb_η₀ := hint_ae_bound η₀ inferInstance hη₀_K (evalTrivariatePoly P) φ
      (contDiff_evalTrivariatePoly P).continuous hφ.continuous hε.le hP_val
    rw [probReal_univ] at hb_η₀
    have hpolyP := hpoly P
    have hν_le_max : ν.real univ ≤ max C 0 := hν_mass.trans (le_max_left C 0)
    have h1 : ε * ν.real univ ≤ ε * max C 0 := mul_le_mul_of_nonneg_left hν_le_max hε.le
    have habs_tri :
        |(∫ Y, liouvilleDifferential f q φ Y ∂ν) - ((∫ Y, φ Y ∂ηT) - ∫ Y, φ Y ∂η₀)| ≤
          |(∫ Y, liouvilleDifferential f q (evalTrivariatePoly P) Y ∂ν) -
            ∫ Y, liouvilleDifferential f q φ Y ∂ν| +
          |(∫ Y, evalTrivariatePoly P Y ∂ηT) - ∫ Y, φ Y ∂ηT| +
          |(∫ Y, evalTrivariatePoly P Y ∂η₀) - ∫ Y, φ Y ∂η₀| := by
      have hdiff_id :
          (∫ Y, liouvilleDifferential f q φ Y ∂ν) - ((∫ Y, φ Y ∂ηT) - ∫ Y, φ Y ∂η₀) =
          -((∫ Y, liouvilleDifferential f q (evalTrivariatePoly P) Y ∂ν) -
              ∫ Y, liouvilleDifferential f q φ Y ∂ν) +
            ((∫ Y, evalTrivariatePoly P Y ∂ηT) - ∫ Y, φ Y ∂ηT) -
            ((∫ Y, evalTrivariatePoly P Y ∂η₀) - ∫ Y, φ Y ∂η₀) := by linarith
      rw [hdiff_id]
      have h1' := abs_sub
        (-((∫ Y, liouvilleDifferential f q (evalTrivariatePoly P) Y ∂ν) -
            ∫ Y, liouvilleDifferential f q φ Y ∂ν) +
          ((∫ Y, evalTrivariatePoly P Y ∂ηT) - ∫ Y, φ Y ∂ηT))
        ((∫ Y, evalTrivariatePoly P Y ∂η₀) - ∫ Y, φ Y ∂η₀)
      have h2' := abs_add_le
        (-((∫ Y, liouvilleDifferential f q (evalTrivariatePoly P) Y ∂ν) -
            ∫ Y, liouvilleDifferential f q φ Y ∂ν))
        ((∫ Y, evalTrivariatePoly P Y ∂ηT) - ∫ Y, φ Y ∂ηT)
      rw [abs_neg] at h2'
      linarith
    linarith
  have hpos_coeff : 0 < max C 0 + ηT.real univ + 1 := by
    have := measureReal_nonneg (μ := ηT) (s := univ)
    linarith [le_max_right C 0]
  have hzero : |(∫ Y, liouvilleDifferential f q φ Y ∂ν) - ((∫ Y, φ Y ∂ηT) - ∫ Y, φ Y ∂η₀)| ≤ 0 := by
    by_contra! hgt
    set E := |(∫ Y, liouvilleDifferential f q φ Y ∂ν) - ((∫ Y, φ Y ∂ηT) - ∫ Y, φ Y ∂η₀)|
    have hE := heps (E / (2 * (max C 0 + ηT.real univ + 1))) (by positivity)
    have hdiv2 : (E / (2 * (max C 0 + ηT.real univ + 1))) * (max C 0 + ηT.real univ + 1) =
        E / 2 := by
      field_simp [hpos_coeff.ne']
    rw [hdiv2] at hE
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))


end Papers.arxiv_2610_26132
