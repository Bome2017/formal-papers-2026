module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shulin Lyu, Yuanfei Lyu, "Hankel
   Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé
   III' Equation", arXiv:2603.00391 (v1), https://arxiv.org/abs/2603.00391. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00391.Weight
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.LadderOperator
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonal Polynomial System, Hankel Determinant, Smoothness, and Ladder Operators

This module constructs the monic orthogonal polynomial system `{P_n(x; t)}` for the general-`m`
singularly perturbed Laguerre weight `perturbedWeight m α t` on `(0, +∞)` (`t ∈ ValidParam m hm`),
proves its Hankel determinant factorizations (Heine's multiple-integral representation and
`D_n = ∏_{j < n} h_j`), establishes joint `C^∞` smoothness of all orthogonal-polynomial quantities
and auxiliary quantities `R_{n,i}`, `r_{n,i}` on `ValidParam m hm`, verifies the Chen--Ismail
integration-by-parts structure `Polynomial.HasLadderIBP`, identifies the paper's Laguerre-type
coefficients `A_n`, `B_n` with `Polynomial.chenIsmailA`, `Polynomial.chenIsmailB`, and exports the
lowering/raising ladder equations and compatibility conditions `(S_1)`, `(S_2)`, `(S_2')`.

## Main declarations

* `monicPoly`, `normSq`, `recAlpha`, `recBeta`, `subleadingP`, `momentLinMap`, `hankelDet`:
  the Gram--Schmidt monic orthogonal polynomials, squared norms, three-term recurrence
  coefficients, subleading coefficients, moment functional, and Hankel determinant.
* `isMonicOrthogonalOn_perturbedWeight`, `momentLinMap_apply`,
  `isOrthogonalFamily_perturbedWeight`, `hankelDet_eq_prod_normSq`, `hankelDet_pos`,
  `recBeta_eq_hankelDet_ratio`, `three_term_recurrence_perturbed`,
  `recAlpha_eq_subleadingP_sub`, `sum_recAlpha_eq_neg_subleadingP`, `recBeta_eq_normSq_div`,
  `christoffelDarboux_perturbed`, `det_vandermonde_sq_eq_prod`, `hankelDet_eq_heine_integral`,
  `hankelDet_eq_heine_integral_prod`: orthogonality, recurrence identities, Christoffel--Darboux,
  `D_n = ∏ h_j`, and Heine's formula.
* `contDiffOn_monicPoly_coeff`, `contDiffOn_normSq`, `contDiffOn_log_normSq`,
  `contDiffOn_subleadingP`, `contDiffOn_recAlpha`, `contDiffOn_recBeta`,
  `contDiffOn_log_recBeta`, `contDiffOn_hankelDet`, `contDiffOn_log_hankelDet`: joint `C^∞`
  smoothness on `ValidParam m hm`.
* `auxR`, `auxr`, `contDiffOn_auxR`, `contDiffOn_auxr`, `auxR_div_pos`, `auxR_pos_of_pos`,
  `auxR_neg_of_neg`, `auxR_ne_zero`, `auxR_mul_pos`: general-`m` auxiliary quantities `R_{n,i}`,
  `r_{n,i}`, their `C^∞` smoothness, and strict sign/nonvanishing properties.
* `chenIsmailKernel`, `laguerreKernel`, `paperA`, `paperB`, `chenIsmailKernel_mul_sub`,
  `laguerreKernel_mul_sub`, `laguerreKernel_div_z_eq`, `hasLadderIBP_perturbedWeight`,
  `paperA_eq_chenIsmailA`, `paperB_eq_chenIsmailB`, `paper_lowering_eq`, `paper_raising_eq`,
  `paper_raising_eq_pred`, `paper_compatibility_s1`, `paper_compatibility_s2`,
  `paper_compatibility_s2prime`: ladder-operator kernels, integration by parts, identification of
  `A_n`/`B_n`, and the full ladder and compatibility system.

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`):
* `\eqref{HD}`: `hankelDet_eq_heine_integral`, `hankelDet_eq_heine_integral_prod`.
* `\eqref{Dnhn}`: `hankelDet_eq_prod_normSq`.
* `\eqref{or}`–`\eqref{a12}` and Christoffel--Darboux: `isMonicOrthogonalOn_perturbedWeight`,
  `three_term_recurrence_perturbed`, `recAlpha_eq_subleadingP_sub`,
  `sum_recAlpha_eq_neg_subleadingP`, `recBeta_eq_normSq_div`, `christoffelDarboux_perturbed`.
* `\eqref{lo}`–`(S_2')`: `paperA`, `paperB`, `paper_lowering_eq`, `paper_raising_eq`,
  `paper_raising_eq_pred`, `paper_compatibility_s1`, `paper_compatibility_s2`,
  `paper_compatibility_s2prime`.
* `\eqref{mdefRr}`: `auxR`, `auxr`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00391

open Filter Finset MeasureTheory Set
open scoped ContDiff Matrix Polynomial Topology

/-! ### Monic orthogonal polynomials, Hankel determinant, and Heine's formula -/

/-- The sequence of monic orthogonal polynomials `P_n(x; t)` for `perturbedWeight m α t` on
`(0, +∞)`, constructed via Gram--Schmidt orthogonalization. -/
noncomputable def monicPoly (m : ℕ) (α : ℝ) (t : Fin m → ℝ) : ℕ → ℝ[X] :=
  Polynomial.gramSchmidtMonicPoly (Set.Ioi 0) (perturbedWeight m α t)

theorem monicPoly_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) :
    monicPoly m α t = Polynomial.gramSchmidtMonicPoly (Set.Ioi 0) (perturbedWeight m α t) :=
  rfl

@[simp]
theorem monicPoly_zero (m : ℕ) (α : ℝ) (t : Fin m → ℝ) : monicPoly m α t 0 = 1 :=
  Polynomial.gramSchmidtMonicPoly_zero (Set.Ioi 0) (perturbedWeight m α t)

/-- Each `monicPoly m α t n` is monic. -/
theorem monicPoly_monic (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    (monicPoly m α t n).Monic :=
  Polynomial.gramSchmidtMonicPoly_monic (Set.Ioi 0) (perturbedWeight m α t) n

/-- Each `monicPoly m α t n` has degree `n`. -/
theorem monicPoly_natDegree (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    (monicPoly m α t n).natDegree = n :=
  Polynomial.gramSchmidtMonicPoly_natDegree (Set.Ioi 0) (perturbedWeight m α t) n

/-- The squared `L²`-norm `h_n(t) = ∫_0^∞ P_n(x; t)^2 w(x; t) dx`. -/
noncomputable def normSq (m : ℕ) (α : ℝ) (t : Fin m → ℝ) : ℕ → ℝ :=
  Polynomial.gramSchmidtNormSq (Set.Ioi 0) (perturbedWeight m α t)

theorem normSq_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    normSq m α t n =
      ∫ x in Set.Ioi 0, ((monicPoly m α t n).eval x) ^ 2 * perturbedWeight m α t x :=
  rfl

/-- The diagonal three-term recurrence coefficient `α_n(t)`. -/
noncomputable def recAlpha (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) : ℝ :=
  Polynomial.monicRecAlpha (Set.Ioi 0) (perturbedWeight m α t) (monicPoly m α t)
    (normSq m α t) n

theorem recAlpha_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    recAlpha m α t n =
      Polynomial.monicRecAlpha (Set.Ioi 0) (perturbedWeight m α t) (monicPoly m α t)
        (normSq m α t) n :=
  rfl

/-- The off-diagonal three-term recurrence coefficient `β_n(t) = h_n(t) / h_{n-1}(t)`
(`β_0 = 0`). -/
noncomputable def recBeta (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) : ℝ :=
  Polynomial.monicRecBeta (normSq m α t) n

theorem recBeta_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    recBeta m α t n = Polynomial.monicRecBeta (normSq m α t) n :=
  rfl

@[simp]
theorem recBeta_zero (m : ℕ) (α : ℝ) (t : Fin m → ℝ) : recBeta m α t 0 = 0 :=
  rfl

/-- The subleading coefficient `p(n, t) = [x^{n-1}] P_n(x; t)` (`p(0, t) = 0`). -/
noncomputable def subleadingP (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) : ℝ :=
  Polynomial.subleadingCoeff (monicPoly m α t) n

theorem subleadingP_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    subleadingP m α t n = Polynomial.subleadingCoeff (monicPoly m α t) n :=
  rfl

@[simp]
theorem subleadingP_zero (m : ℕ) (α : ℝ) (t : Fin m → ℝ) : subleadingP m α t 0 = 0 :=
  rfl

/-- The linear moment functional on `ℝ[X]` associated with the monomial moments
`k ↦ laurentMoment m α t (k : ℤ)`. -/
noncomputable def momentLinMap (m : ℕ) (α : ℝ) (t : Fin m → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  PaperLib.Polynomial.momentFunctional (fun k ↦ laurentMoment m α t (k : ℤ))

theorem momentLinMap_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) :
    momentLinMap m α t =
      PaperLib.Polynomial.momentFunctional (fun k ↦ laurentMoment m α t (k : ℤ)) :=
  rfl

/-- The `n × n` Hankel determinant `D_n(t) = det (μ_{i+j}(t))_{0 ≤ i, j < n}`. -/
noncomputable def hankelDet (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) : ℝ :=
  (PaperLib.Polynomial.hankelMatrix (momentLinMap m α t) n).det

theorem hankelDet_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) :
    hankelDet m α t n = (PaperLib.Polynomial.hankelMatrix (momentLinMap m α t) n).det :=
  rfl

@[simp]
theorem hankelDet_zero (m : ℕ) (α : ℝ) (t : Fin m → ℝ) : hankelDet m α t 0 = 1 := by
  simp [hankelDet_def]

/-- For every `t ∈ ValidParam m hm`, `(monicPoly m α t, normSq m α t)` forms a monic orthogonal
polynomial sequence on `(0, +∞)` for `perturbedWeight m α t`. -/
theorem isMonicOrthogonalOn_perturbedWeight {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) :
    Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) (perturbedWeight m α t)
      (monicPoly m α t) (normSq m α t) :=
  Polynomial.isMonicOrthogonalOn_gramSchmidt (Set.Ioi 0) (perturbedWeight m α t)
    (integrableOn_pow_mul_perturbedWeight α ht)
    (integral_eval_sq_mul_perturbedWeight_pos α ht)

/-- Every squared norm `normSq m α t n` is strictly positive on `ValidParam m hm`. -/
theorem normSq_pos {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    (n : ℕ) : 0 < normSq m α t n :=
  (isMonicOrthogonalOn_perturbedWeight α ht).normSq_pos n

/-- Every squared norm `normSq m α t n` is nonzero on `ValidParam m hm`. -/
theorem normSq_ne_zero {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    (n : ℕ) : normSq m α t n ≠ 0 :=
  (normSq_pos α ht n).ne'

/-- For `1 ≤ n`, `recBeta m α t n = normSq m α t n / normSq m α t (n - 1)`. -/
theorem recBeta_eq_normSq_div (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    recBeta m α t n = normSq m α t n / normSq m α t (n - 1) := by
  rw [recBeta_def, Polynomial.monicRecBeta_def, ite_eq_right (Nat.one_le_iff_ne_zero.mp hn)]

/-- For `1 ≤ n` and `t ∈ ValidParam m hm`, `recBeta m α t n` is strictly positive. -/
theorem recBeta_pos {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    {n : ℕ} (hn : 1 ≤ n) : 0 < recBeta m α t n :=
  Polynomial.monicRecBeta_pos (normSq_pos α ht) (Nat.one_le_iff_ne_zero.mp hn)

/-- For `1 ≤ n` and `t ∈ ValidParam m hm`, `recBeta m α t n` is nonzero. -/
theorem recBeta_ne_zero {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    {n : ℕ} (hn : 1 ≤ n) : recBeta m α t n ≠ 0 :=
  (recBeta_pos α ht hn).ne'

/-- On `ValidParam m hm`, evaluating `momentLinMap m α t` on a polynomial `Q` equals the weighted
integral `∫ x in Set.Ioi 0, Q.eval x * perturbedWeight m α t x`. -/
theorem momentLinMap_apply {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (Q : ℝ[X]) :
    momentLinMap m α t Q = ∫ x in Set.Ioi 0, Q.eval x * perturbedWeight m α t x := by
  rw [momentLinMap_def, PaperLib.Polynomial.momentFunctional_apply]
  have hfun : (fun x ↦ Q.eval x * perturbedWeight m α t x) =
      fun x ↦ ∑ k ∈ Q.support, Q.coeff k * (x ^ k * perturbedWeight m α t x) := by
    ext x
    rw [Q.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, laurentMoment_def]
    simp only [zpow_natCast]
  · intro k _
    exact (integrableOn_pow_mul_perturbedWeight α ht k).const_mul (Q.coeff k)

/-- On `ValidParam m hm`, `monicPoly m α t` is a formal orthogonal family for `momentLinMap`. -/
theorem isOrthogonalFamily_perturbedWeight {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) :
    PaperLib.Polynomial.IsOrthogonalFamily (momentLinMap m α t) (monicPoly m α t) := by
  have hO := isMonicOrthogonalOn_perturbedWeight α ht
  refine ⟨fun i ↦ ⟨hO.natDegree i, (hO.monic i).ne_zero⟩, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [momentLinMap_apply α ht]
    simpa only [Polynomial.eval_mul] using hO.integral_mul_eq_zero hij
  · rw [momentLinMap_apply α ht]
    have hsq : ∫ x in Set.Ioi 0, ((monicPoly m α t i) ^ 2).eval x * perturbedWeight m α t x =
        normSq m α t i := by
      simpa only [Polynomial.eval_pow] using hO.integral_sq_eq i
    rw [hsq]
    exact hO.normSq_ne_zero i

/-- Hankel determinant product representation `D_n(t) = ∏_{j=0}^{n-1} h_j(t)`. -/
theorem hankelDet_eq_prod_normSq {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    hankelDet m α t n = ∏ j ∈ Finset.range n, normSq m α t j := by
  have hF := isOrthogonalFamily_perturbedWeight α ht
  have hO := isMonicOrthogonalOn_perturbedWeight α ht
  have hprod := hF.prod_leadingCoeff_sq_mul_det_hankelMatrix n
  have hlc : ∏ i : Fin n, (monicPoly m α t i).leadingCoeff = 1 :=
    Finset.prod_eq_one fun i _ ↦ (hO.monic i).leadingCoeff
  rw [hlc, one_pow, one_mul, ← hankelDet_def] at hprod
  rw [hprod, Fin.prod_univ_eq_prod_range (fun j ↦ momentLinMap m α t (monicPoly m α t j ^ 2)) n]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [momentLinMap_apply α ht]
  simpa only [Polynomial.eval_pow] using hO.integral_sq_eq j

/-- Every Hankel determinant `hankelDet m α t n` is strictly positive on `ValidParam m hm`. -/
theorem hankelDet_pos {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    (n : ℕ) : 0 < hankelDet m α t n := by
  rw [hankelDet_eq_prod_normSq α ht n]
  exact Finset.prod_pos fun j _ ↦ normSq_pos α ht j

/-- Every Hankel determinant `hankelDet m α t n` is nonzero on `ValidParam m hm`. -/
theorem hankelDet_ne_zero {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    (n : ℕ) : hankelDet m α t n ≠ 0 :=
  (hankelDet_pos α ht n).ne'

/-- Hankel-ratio formula `β_n(t) = D_{n+1}(t) D_{n-1}(t) / D_n(t)^2` for `1 ≤ n`. -/
theorem recBeta_eq_hankelDet_ratio {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) {n : ℕ} (hn : 1 ≤ n) :
    recBeta m α t n =
      hankelDet m α t (n + 1) * hankelDet m α t (n - 1) / hankelDet m α t n ^ 2 := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ k =>
    rw [recBeta_def, Polynomial.monicRecBeta_succ, Nat.add_sub_cancel,
      hankelDet_eq_prod_normSq α ht (k + 2), hankelDet_eq_prod_normSq α ht (k + 1),
      hankelDet_eq_prod_normSq α ht k, Finset.prod_range_succ _ (k + 1),
      Finset.prod_range_succ _ k]
    have hDk : ∏ j ∈ Finset.range k, normSq m α t j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ normSq_ne_zero α ht j
    have hk : normSq m α t k ≠ 0 := normSq_ne_zero α ht k
    field_simp [hDk, hk]

/-- Three-term recurrence relation `X * P_n = P_{n+1} + α_n P_n + β_n P_{n-1}`. -/
theorem three_term_recurrence_perturbed {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    Polynomial.X * monicPoly m α t n =
      monicPoly m α t (n + 1) + Polynomial.C (recAlpha m α t n) * monicPoly m α t n +
        Polynomial.C (recBeta m α t n) * monicPoly m α t (n - 1) :=
  (isMonicOrthogonalOn_perturbedWeight α ht).three_term_recurrence n

/-- Pointwise evaluation of the three-term recurrence relation at `x : ℝ`. -/
theorem three_term_recurrence_eval_perturbed {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) (x : ℝ) :
    x * (monicPoly m α t n).eval x =
      (monicPoly m α t (n + 1)).eval x + recAlpha m α t n * (monicPoly m α t n).eval x +
        recBeta m α t n * (monicPoly m α t (n - 1)).eval x :=
  (isMonicOrthogonalOn_perturbedWeight α ht).three_term_recurrence_eval n x

/-- Subleading-coefficient difference formula `α_n = p(n, t) - p(n + 1, t)`. -/
theorem recAlpha_eq_subleadingP_sub {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    recAlpha m α t n = subleadingP m α t n - subleadingP m α t (n + 1) :=
  (isMonicOrthogonalOn_perturbedWeight α ht).monicRecAlpha_eq_subleadingCoeff_sub n

/-- Telescoping sum `∑_{j=0}^{n-1} α_j = -p(n, t)`. -/
theorem sum_recAlpha_eq_neg_subleadingP {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    ∑ j ∈ Finset.range n, recAlpha m α t j = -subleadingP m α t n :=
  (isMonicOrthogonalOn_perturbedWeight α ht).sum_monicRecAlpha_eq_neg_subleadingCoeff n

/-- Christoffel--Darboux identity for `monicPoly m α t`. -/
theorem christoffelDarboux_perturbed {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) (z y : ℝ) :
    (z - y) * Polynomial.christoffelDarbouxKernel (monicPoly m α t) (normSq m α t) (n + 1) z y =
      ((monicPoly m α t (n + 1)).eval z * (monicPoly m α t n).eval y -
        (monicPoly m α t n).eval z * (monicPoly m α t (n + 1)).eval y) / normSq m α t n :=
  (isMonicOrthogonalOn_perturbedWeight α ht).christoffelDarboux n z y

/-- Explicit squared-product form of the squared Vandermonde determinant:
`(Matrix.vandermonde x).det ^ 2 = ∏ i, ∏_{i < j} (x i - x j) ^ 2`. -/
theorem det_vandermonde_sq_eq_prod {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.vandermonde x).det ^ 2 =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (x i - x j) ^ 2 := by
  rw [Matrix.det_vandermonde, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_pow]
  have hIoi : Finset.Ioi i = Finset.univ.filter (i < ·) := by
    ext j; simp
  rw [hIoi]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- **Heine's formula** (`\eqref{HD}`): the Hankel determinant equals `(n!)⁻¹` times the `n`-fold
integral of the squared Vandermonde determinant against the product weight on `(0, +∞)^n`. -/
theorem hankelDet_eq_heine_integral {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    hankelDet m α t n =
      (n.factorial : ℝ)⁻¹ *
        ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
          (Matrix.vandermonde x).det ^ 2 * ∏ k : Fin n, perturbedWeight m α t (x k) := by
  classical
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let H : Fin n → Fin n → ℝ := fun i j ↦ laurentMoment m α t (((i : ℕ) + (j : ℕ)) : ℤ)
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict
      (Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))) = Measure.pi (fun _ : Fin n ↦ μ) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hexpand : ∀ x : Fin n → ℝ,
      (Matrix.vandermonde x).det ^ 2 * ∏ k : Fin n, perturbedWeight m α t (x k) =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ k : Fin n, (x k ^ ((σ k : ℕ) + (τ k : ℕ)) * perturbedWeight m α t (x k)) := by
    intro x
    have hdet : (Matrix.vandermonde x).det =
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n, x k ^ (σ k : ℕ) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Units.smul_def, zsmul_eq_mul, Matrix.vandermonde_apply]
    rw [hdet, sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hprod :
        (∏ k : Fin n, x k ^ (σ k : ℕ)) * (∏ k : Fin n, x k ^ (τ k : ℕ)) *
            (∏ k : Fin n, perturbedWeight m α t (x k)) =
          ∏ k : Fin n, (x k ^ ((σ k : ℕ) + (τ k : ℕ)) * perturbedWeight m α t (x k)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ by rw [pow_add]
    calc
      (Equiv.Perm.sign σ : ℝ) * (∏ k, x k ^ (σ k : ℕ)) *
          ((Equiv.Perm.sign τ : ℝ) * (∏ k, x k ^ (τ k : ℕ))) *
          (∏ k, perturbedWeight m α t (x k))
          = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ((∏ k, x k ^ (σ k : ℕ)) * (∏ k, x k ^ (τ k : ℕ)) *
                (∏ k, perturbedWeight m α t (x k))) := by ring
      _ = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ k, (x k ^ ((σ k : ℕ) + (τ k : ℕ)) * perturbedWeight m α t (x k)) := by rw [hprod]
  have hint_prod : ∀ σ τ : Equiv.Perm (Fin n),
      Integrable (fun x : Fin n → ℝ ↦
        ∏ k : Fin n, (x k ^ ((σ k : ℕ) + (τ k : ℕ)) * perturbedWeight m α t (x k)))
        (Measure.pi fun _ : Fin n ↦ μ) := fun σ τ ↦
    MeasureTheory.Integrable.fintype_prod fun k ↦
      integrableOn_pow_mul_perturbedWeight α ht ((σ k : ℕ) + (τ k : ℕ))
  have hint_eval :
      ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
          (Matrix.vandermonde x).det ^ 2 * ∏ k : Fin n, perturbedWeight m α t (x k) =
        (n.factorial : ℝ) * hankelDet m α t n := by
    simp_rw [hexpand]
    rw [hmeas, MeasureTheory.integral_finsetSum _ fun σ _ ↦
      MeasureTheory.integrable_finsetSum _ fun τ _ ↦ (hint_prod σ τ).const_mul _]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        ∫ x, (∑ τ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ k : Fin n, (x k ^ ((σ k : ℕ) + (τ k : ℕ)) * perturbedWeight m α t (x k)))
          ∂(Measure.pi fun _ : Fin n ↦ μ) =
          hankelDet m α t n := by
      intro σ
      rw [MeasureTheory.integral_finsetSum _ fun τ _ ↦ (hint_prod σ τ).const_mul _]
      have hterm : ∀ τ : Equiv.Perm (Fin n),
          ∫ x, (((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ k : Fin n, (x k ^ ((σ k : ℕ) + (τ k : ℕ)) * perturbedWeight m α t (x k)))
            ∂(Measure.pi fun _ : Fin n ↦ μ) =
            (Equiv.Perm.sign (τ * σ⁻¹) : ℝ) * ∏ j : Fin n, H ((τ * σ⁻¹) j) j := by
        intro τ
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ μ)
            (fun k y ↦ y ^ ((σ k : ℕ) + (τ k : ℕ)) * perturbedWeight m α t y)]
        have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) =
            (Equiv.Perm.sign (τ * σ⁻¹) : ℝ) := by
          rw [map_mul, map_inv]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign]
        congr 1
        refine Fintype.prod_equiv σ _ _ fun k ↦ ?_
        simp only [H, laurentMoment_def, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply, add_comm, ← Nat.cast_add, zpow_natCast]
        rfl
      simp_rw [hterm]
      rw [Fintype.sum_equiv (Equiv.mulRight σ⁻¹)
        (fun τ : Equiv.Perm (Fin n) ↦
          (Equiv.Perm.sign (τ * σ⁻¹) : ℝ) * ∏ j : Fin n, H ((τ * σ⁻¹) j) j)
        (fun ρ : Equiv.Perm (Fin n) ↦
          (Equiv.Perm.sign ρ : ℝ) * ∏ j : Fin n, H (ρ j) j)
        (fun _ ↦ rfl)]
      rw [hankelDet_def, Matrix.det_apply]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp [H, Units.smul_def, zsmul_eq_mul, momentLinMap_def]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hint_eval, inv_mul_cancel_left₀ (by positivity)]

/-- Product-form Heine's formula combining `hankelDet_eq_heine_integral` and
`det_vandermonde_sq_eq_prod`. -/
theorem hankelDet_eq_heine_integral_prod {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) :
    hankelDet m α t n =
      (n.factorial : ℝ)⁻¹ *
        ∫ x in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (x i - x j) ^ 2) *
            ∏ k : Fin n, perturbedWeight m α t (x k) := by
  simpa only [det_vandermonde_sq_eq_prod] using hankelDet_eq_heine_integral α ht n

/-! ### Joint `C^∞` smoothness on `ValidParam m hm` -/

private lemma integrableOn_zpow_mul_eval_mul_perturbedWeight {m : ℕ} {hm : 1 ≤ m} (α : ℝ)
    {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm) (s : ℤ) (Q : ℝ[X]) :
    IntegrableOn (fun x ↦ x ^ s * Q.eval x * perturbedWeight m α t x) (Set.Ioi 0) := by
  have hfun : ∀ x ∈ Set.Ioi (0 : ℝ),
      x ^ s * Q.eval x * perturbedWeight m α t x =
        ∑ k ∈ Finset.range (Q.natDegree + 1),
          Q.coeff k * (x ^ (s + (k : ℤ)) * perturbedWeight m α t x) := by
    intro x hx
    rw [Q.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_add₀ (ne_of_gt hx), zpow_natCast]
    ring
  refine IntegrableOn.congr_fun
    (MeasureTheory.integrable_finsetSum (Finset.range (Q.natDegree + 1)) fun k _ ↦
      (integrableOn_zpow_mul_perturbedWeight α ht (s + (k : ℤ))).const_mul (Q.coeff k))
    (fun x hx ↦ (hfun x hx).symm) measurableSet_Ioi

private lemma integral_zpow_eval_mul_eval_eq_double_sum {m : ℕ} {hm : 1 ≤ m} (α : ℝ)
    {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm) (Q R : ℝ[X]) {d e : ℕ}
    (hQ : Q.natDegree ≤ d) (hR : R.natDegree ≤ e) (s : ℤ) :
    ∫ x in Set.Ioi 0, x ^ s * Q.eval x * R.eval x * perturbedWeight m α t x =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        Q.coeff i * R.coeff j * laurentMoment m α t (s + ((i + j : ℕ) : ℤ)) := by
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      x ^ s * Q.eval x * R.eval x * perturbedWeight m α t x =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
          (Q.coeff i * R.coeff j) * (x ^ (s + ((i + j : ℕ) : ℤ)) * perturbedWeight m α t x) := by
    intro x hx
    calc
      x ^ s * Q.eval x * R.eval x * perturbedWeight m α t x
          = (∑ i ∈ Finset.range (d + 1), x ^ s * (Q.coeff i * x ^ i)) *
              (∑ j ∈ Finset.range (e + 1), R.coeff j * x ^ j) * perturbedWeight m α t x := by
            rw [Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQ), Finset.mul_sum,
              R.eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
      _ = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
            (Q.coeff i * R.coeff j) *
              (x ^ (s + ((i + j : ℕ) : ℤ)) * perturbedWeight m α t x) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [zpow_add₀ (ne_of_gt hx), zpow_natCast, pow_add]
            ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_const_mul, laurentMoment_def]
    · intro j _
      exact (integrableOn_zpow_mul_perturbedWeight α ht _).const_mul _
  · intro i _
    exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (integrableOn_zpow_mul_perturbedWeight α ht _).const_mul _

private lemma contDiffOn_integral_zpow_eval_mul_eval {m : ℕ} (hm : 1 ≤ m) (α : ℝ)
    {P Q : (Fin m → ℝ) → ℝ[X]} {d e : ℕ}
    (hPd : ∀ t ∈ ValidParam m hm, (P t).natDegree ≤ d)
    (hQd : ∀ t ∈ ValidParam m hm, (Q t).natDegree ≤ e)
    (hPc : ∀ i ≤ d, ContDiffOn ℝ ∞ (fun t ↦ (P t).coeff i) (ValidParam m hm))
    (hQc : ∀ j ≤ e, ContDiffOn ℝ ∞ (fun t ↦ (Q t).coeff j) (ValidParam m hm))
    (s : ℤ) :
    ContDiffOn ℝ ∞
      (fun t ↦ ∫ x in Set.Ioi 0, x ^ s * (P t).eval x * (Q t).eval x * perturbedWeight m α t x)
      (ValidParam m hm) := by
  have hsum : ContDiffOn ℝ ∞
      (fun t ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (P t).coeff i * (Q t).coeff j * laurentMoment m α t (s + ((i + j : ℕ) : ℤ)))
      (ValidParam m hm) := by
    refine ContDiffOn.sum fun i hi ↦ ContDiffOn.sum fun j hj ↦ ?_
    exact ((hPc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).mul
      (hQc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).mul
      (contDiffOn_laurentMoment m hm α _)
  exact hsum.congr fun t ht ↦
    integral_zpow_eval_mul_eval_eq_double_sum α ht (P t) (Q t) (hPd t ht) (hQd t ht) s

/-- Every coefficient `t ↦ (monicPoly m α t n).coeff k` is jointly `C^∞` on `ValidParam m hm`. -/
theorem contDiffOn_monicPoly_coeff (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n k : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ (monicPoly m α t n).coeff k) (ValidParam m hm) := by
  revert k
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    have hcoeff_eq : ∀ t, (monicPoly m α t n).coeff k =
        (Polynomial.X ^ n : ℝ[X]).coeff k -
          ∑ j ∈ Finset.range n,
            ((∫ x in Set.Ioi 0, x ^ n * (monicPoly m α t j).eval x * perturbedWeight m α t x) /
              normSq m α t j) * (monicPoly m α t j).coeff k := by
      intro t
      rw [monicPoly_def, Polynomial.gramSchmidtMonicPoly_eq, Polynomial.coeff_sub]
      congr 1
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, normSq_def, monicPoly_def]
    have hsum : ContDiffOn ℝ ∞
        (fun t ↦ (Polynomial.X ^ n : ℝ[X]).coeff k -
          ∑ j ∈ Finset.range n,
            ((∫ x in Set.Ioi 0, x ^ n * (monicPoly m α t j).eval x * perturbedWeight m α t x) /
              normSq m α t j) * (monicPoly m α t j).coeff k)
        (ValidParam m hm) := by
      refine contDiffOn_const.sub (ContDiffOn.sum fun j hj ↦ ?_)
      have hjn : j < n := Finset.mem_range.mp hj
      have hnum : ContDiffOn ℝ ∞
          (fun t ↦ ∫ x in Set.Ioi 0, x ^ n * (monicPoly m α t j).eval x * perturbedWeight m α t x)
          (ValidParam m hm) := by
        have hraw := contDiffOn_integral_zpow_eval_mul_eval hm α
          (P := fun _ ↦ (Polynomial.X ^ n : ℝ[X])) (Q := fun t ↦ monicPoly m α t j)
          (d := n) (e := j) (fun _ _ ↦ by simp)
          (fun t _ ↦ le_of_eq (monicPoly_natDegree m α t j))
          (fun _ _ ↦ contDiffOn_const) (fun r _ ↦ ih j hjn r) 0
        exact hraw.congr fun t _ ↦ by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          simp
      have hden : ContDiffOn ℝ ∞ (fun t ↦ normSq m α t j) (ValidParam m hm) := by
        have hraw := contDiffOn_integral_zpow_eval_mul_eval hm α
          (P := fun t ↦ monicPoly m α t j) (Q := fun t ↦ monicPoly m α t j)
          (d := j) (e := j)
          (fun t _ ↦ le_of_eq (monicPoly_natDegree m α t j))
          (fun t _ ↦ le_of_eq (monicPoly_natDegree m α t j))
          (fun r _ ↦ ih j hjn r) (fun r _ ↦ ih j hjn r) 0
        exact hraw.congr fun t _ ↦ by
          rw [normSq_def]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          simp only [zpow_zero, one_mul]; ring
      exact (hnum.div hden fun t ht ↦ normSq_ne_zero α ht j).mul (ih j hjn k)
    exact hsum.congr fun t _ ↦ hcoeff_eq t

/-- Every squared norm `t ↦ normSq m α t n` is jointly `C^∞` on `ValidParam m hm`. -/
theorem contDiffOn_normSq (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ normSq m α t n) (ValidParam m hm) := by
  have hraw := contDiffOn_integral_zpow_eval_mul_eval hm α
    (P := fun t ↦ monicPoly m α t n) (Q := fun t ↦ monicPoly m α t n) (d := n) (e := n)
    (fun t _ ↦ le_of_eq (monicPoly_natDegree m α t n))
    (fun t _ ↦ le_of_eq (monicPoly_natDegree m α t n))
    (fun r _ ↦ contDiffOn_monicPoly_coeff m hm α n r)
    (fun r _ ↦ contDiffOn_monicPoly_coeff m hm α n r) 0
  exact hraw.congr fun t _ ↦ by
    rw [normSq_def]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [zpow_zero, one_mul]; ring

/-- Every logarithmic squared norm `t ↦ Real.log (normSq m α t n)` is jointly `C^∞` on
`ValidParam m hm`. -/
theorem contDiffOn_log_normSq (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ Real.log (normSq m α t n)) (ValidParam m hm) :=
  (contDiffOn_normSq m hm α n).log fun _ ht ↦ normSq_ne_zero α ht n

/-- Every subleading coefficient `t ↦ subleadingP m α t n` is jointly `C^∞` on
`ValidParam m hm`. -/
theorem contDiffOn_subleadingP (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ subleadingP m α t n) (ValidParam m hm) := by
  cases n with
  | zero => simpa only [subleadingP_zero] using contDiffOn_const
  | succ k =>
    simpa only [subleadingP_def, Polynomial.subleadingCoeff_succ] using
      contDiffOn_monicPoly_coeff m hm α (k + 1) k

/-- Every diagonal recurrence coefficient `t ↦ recAlpha m α t n` is jointly `C^∞` on
`ValidParam m hm`. -/
theorem contDiffOn_recAlpha (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ recAlpha m α t n) (ValidParam m hm) :=
  ((contDiffOn_subleadingP m hm α n).sub (contDiffOn_subleadingP m hm α (n + 1))).congr
    fun _ ht ↦ recAlpha_eq_subleadingP_sub α ht n

/-- Every off-diagonal recurrence coefficient `t ↦ recBeta m α t n` is jointly `C^∞` on
`ValidParam m hm`. -/
theorem contDiffOn_recBeta (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ recBeta m α t n) (ValidParam m hm) := by
  cases n with
  | zero => simpa only [recBeta_zero] using contDiffOn_const
  | succ k =>
    have hdiv := (contDiffOn_normSq m hm α (k + 1)).div (contDiffOn_normSq m hm α k)
      fun _ ht ↦ normSq_ne_zero α ht k
    exact hdiv.congr fun t _ ↦ by
      rw [recBeta_def, Polynomial.monicRecBeta_succ]; rfl

/-- For `1 ≤ n`, `t ↦ Real.log (recBeta m α t n)` is jointly `C^∞` on `ValidParam m hm`. -/
theorem contDiffOn_log_recBeta (m : ℕ) (hm : 1 ≤ m) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ ∞ (fun t ↦ Real.log (recBeta m α t n)) (ValidParam m hm) :=
  (contDiffOn_recBeta m hm α n).log fun _ ht ↦ recBeta_ne_zero α ht hn

/-- Every Hankel determinant `t ↦ hankelDet m α t n` is jointly `C^∞` on `ValidParam m hm`. -/
theorem contDiffOn_hankelDet (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ hankelDet m α t n) (ValidParam m hm) := by
  have hprod : ContDiffOn ℝ ∞ (fun t ↦ ∏ j ∈ Finset.range n, normSq m α t j) (ValidParam m hm) := by
    induction n with
    | zero => simpa using contDiffOn_const
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (contDiffOn_normSq m hm α k)
  exact hprod.congr fun _ ht ↦ hankelDet_eq_prod_normSq α ht n

/-- Every logarithmic Hankel determinant `t ↦ Real.log (hankelDet m α t n)` is jointly `C^∞` on
`ValidParam m hm`. -/
theorem contDiffOn_log_hankelDet (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ Real.log (hankelDet m α t n)) (ValidParam m hm) :=
  (contDiffOn_hankelDet m hm α n).log fun _ ht ↦ hankelDet_ne_zero α ht n

/-! ### General-`m` auxiliary quantities `R_{n,i}` and `r_{n,i}` -/

/-- The general-`m` auxiliary quantity
`R_{n,i}(t) = ((i + 1) * t_i / h_n(t)) * ∫_0^∞ P_n(y; t)^2 w(y; t) / y^{i+1} dy`. -/
noncomputable def auxR (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  (((i : ℕ) + 1 : ℝ) * t i / normSq m α t n) *
    ∫ y in Set.Ioi 0, ((monicPoly m α t n).eval y) ^ 2 * perturbedWeight m α t y /
      y ^ ((i : ℕ) + 1)

theorem auxR_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    auxR m α t n i =
      (((i : ℕ) + 1 : ℝ) * t i / normSq m α t n) *
        ∫ y in Set.Ioi 0, ((monicPoly m α t n).eval y) ^ 2 * perturbedWeight m α t y /
          y ^ ((i : ℕ) + 1) :=
  rfl

/-- The general-`m` auxiliary quantity
`r_{n,i}(t) = ((i + 1) * t_i / h_{n-1}(t)) * ∫_0^∞ P_n(y; t) P_{n-1}(y; t) w(y; t) / y^{i+1} dy`
for `n ≥ 1`, and `r_{0,i}(t) = 0`. -/
noncomputable def auxr (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  if n = 0 then 0
  else (((i : ℕ) + 1 : ℝ) * t i / normSq m α t (n - 1)) *
    ∫ y in Set.Ioi 0, (monicPoly m α t n).eval y * (monicPoly m α t (n - 1)).eval y *
      perturbedWeight m α t y / y ^ ((i : ℕ) + 1)

theorem auxr_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    auxr m α t n i =
      if n = 0 then 0
      else (((i : ℕ) + 1 : ℝ) * t i / normSq m α t (n - 1)) *
        ∫ y in Set.Ioi 0, (monicPoly m α t n).eval y * (monicPoly m α t (n - 1)).eval y *
          perturbedWeight m α t y / y ^ ((i : ℕ) + 1) :=
  rfl

@[simp, grind =]
theorem auxr_zero (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (i : Fin m) :
    auxr m α t 0 i = 0 :=
  rfl

@[simp, grind =]
theorem auxr_succ (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    auxr m α t (n + 1) i =
      (((i : ℕ) + 1 : ℝ) * t i / normSq m α t n) *
        ∫ y in Set.Ioi 0, (monicPoly m α t (n + 1)).eval y * (monicPoly m α t n).eval y *
          perturbedWeight m α t y / y ^ ((i : ℕ) + 1) := by
  simp [auxr_def]

/-- Every auxiliary quantity `t ↦ auxR m α t n i` is jointly `C^∞` on `ValidParam m hm`. -/
theorem contDiffOn_auxR (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun t ↦ auxR m α t n i) (ValidParam m hm) := by
  have hcoord : ContDiffOn ℝ ∞ (fun t : Fin m → ℝ ↦ t i) (ValidParam m hm) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).contDiff.contDiffOn
  have hpref : ContDiffOn ℝ ∞ (fun t ↦ ((i : ℕ) + 1 : ℝ) * t i / normSq m α t n)
      (ValidParam m hm) :=
    (contDiffOn_const.mul hcoord).div (contDiffOn_normSq m hm α n)
      fun _ ht ↦ normSq_ne_zero α ht n
  have hint : ContDiffOn ℝ ∞
      (fun t ↦ ∫ y in Set.Ioi 0, ((monicPoly m α t n).eval y) ^ 2 * perturbedWeight m α t y /
        y ^ ((i : ℕ) + 1)) (ValidParam m hm) := by
    have hraw := contDiffOn_integral_zpow_eval_mul_eval hm α
      (P := fun t ↦ monicPoly m α t n) (Q := fun t ↦ monicPoly m α t n) (d := n) (e := n)
      (fun t _ ↦ le_of_eq (monicPoly_natDegree m α t n))
      (fun t _ ↦ le_of_eq (monicPoly_natDegree m α t n))
      (fun r _ ↦ contDiffOn_monicPoly_coeff m hm α n r)
      (fun r _ ↦ contDiffOn_monicPoly_coeff m hm α n r) (-(((i : ℕ) + 1 : ℕ) : ℤ))
    exact hraw.congr fun t _ ↦ MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      rw [zpow_neg, zpow_natCast]; ring
  exact hpref.mul hint

/-- Every auxiliary quantity `t ↦ auxr m α t n i` is jointly `C^∞` on `ValidParam m hm`. -/
theorem contDiffOn_auxr (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (n : ℕ) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun t ↦ auxr m α t n i) (ValidParam m hm) := by
  cases n with
  | zero => simpa only [auxr_zero] using contDiffOn_const
  | succ k =>
    have hcoord : ContDiffOn ℝ ∞ (fun t : Fin m → ℝ ↦ t i) (ValidParam m hm) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).contDiff.contDiffOn
    have hpref : ContDiffOn ℝ ∞ (fun t ↦ ((i : ℕ) + 1 : ℝ) * t i / normSq m α t k)
        (ValidParam m hm) :=
      (contDiffOn_const.mul hcoord).div (contDiffOn_normSq m hm α k)
        fun _ ht ↦ normSq_ne_zero α ht k
    have hint : ContDiffOn ℝ ∞
        (fun t ↦ ∫ y in Set.Ioi 0, (monicPoly m α t (k + 1)).eval y * (monicPoly m α t k).eval y *
          perturbedWeight m α t y / y ^ ((i : ℕ) + 1)) (ValidParam m hm) := by
      have hraw := contDiffOn_integral_zpow_eval_mul_eval hm α
        (P := fun t ↦ monicPoly m α t (k + 1)) (Q := fun t ↦ monicPoly m α t k)
        (d := k + 1) (e := k)
        (fun t _ ↦ le_of_eq (monicPoly_natDegree m α t (k + 1)))
        (fun t _ ↦ le_of_eq (monicPoly_natDegree m α t k))
        (fun r _ ↦ contDiffOn_monicPoly_coeff m hm α (k + 1) r)
        (fun r _ ↦ contDiffOn_monicPoly_coeff m hm α k r) (-(((i : ℕ) + 1 : ℕ) : ℤ))
      exact hraw.congr fun t _ ↦ MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        rw [zpow_neg, zpow_natCast]; ring
    simpa only [auxr_succ] using hpref.mul hint

/-- Strict positivity of the unnormalized integral appearing in `auxR m α t n i`. -/
theorem auxR_div_pos {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    (n : ℕ) (i : Fin m) :
    0 < ∫ y in Set.Ioi 0, ((monicPoly m α t n).eval y) ^ 2 * perturbedWeight m α t y /
      y ^ ((i : ℕ) + 1) := by
  let Q : ℝ[X] := monicPoly m α t n
  have hQ : Q ≠ 0 := (monicPoly_monic m α t n).ne_zero
  obtain ⟨x₀, hx₀_mem, hx₀_not_root⟩ :=
    ((Set.Ioo_infinite one_lt_two).sdiff Q.roots.toFinset.finite_toSet).nonempty
  have hx₀_ne : Q.eval x₀ ≠ 0 := fun heval ↦ hx₀_not_root <| by
    simp [Multiset.mem_toFinset, Polynomial.mem_roots hQ, heval]
  have hx₀_pos : 0 < x₀ := lt_trans zero_lt_one hx₀_mem.1
  have hpos_x₀ : 0 < (Q.eval x₀) ^ 2 * perturbedWeight m α t x₀ / x₀ ^ ((i : ℕ) + 1) :=
    div_pos (mul_pos (sq_pos_of_ne_zero hx₀_ne) (perturbedWeight_pos m α t hx₀_pos))
      (pow_pos hx₀_pos _)
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun y hy ↦ lt_of_lt_of_le zero_lt_one hy.1
  have hcont : ContinuousOn
      (fun y ↦ (Q.eval y) ^ 2 * perturbedWeight m α t y / y ^ ((i : ℕ) + 1)) (Set.Icc (1 : ℝ) 2) :=
    (((Q.continuous.pow 2).continuousOn).mul ((continuousOn_perturbedWeight m α t).mono hsub)).div
      (continuousOn_pow ((i : ℕ) + 1)) fun y hy ↦ pow_ne_zero _ (ne_of_gt (hsub hy))
  have hint_pos : 0 < ∫ y in (1 : ℝ)..2,
      (Q.eval y) ^ 2 * perturbedWeight m α t y / y ^ ((i : ℕ) + 1) :=
    intervalIntegral.integral_pos one_lt_two hcont
      (fun y hy ↦ div_nonneg (mul_nonneg (sq_nonneg _) (perturbedWeight_nonneg m α t y))
        (pow_nonneg (hsub (Set.Ioc_subset_Icc_self hy)).le _))
      ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem, hpos_x₀⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hint_pos
  have hint_all : IntegrableOn
      (fun y ↦ (Q.eval y) ^ 2 * perturbedWeight m α t y / y ^ ((i : ℕ) + 1)) (Set.Ioi 0) := by
    refine (integrableOn_zpow_mul_eval_mul_perturbedWeight α ht (-(((i : ℕ) + 1 : ℕ) : ℤ))
      (Q ^ 2)).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [zpow_neg, zpow_natCast, Polynomial.eval_pow]; ring
  have hmono : ∫ y in Set.Ioc (1 : ℝ) 2,
        (Q.eval y) ^ 2 * perturbedWeight m α t y / y ^ ((i : ℕ) + 1) ≤
      ∫ y in Set.Ioi 0, (Q.eval y) ^ 2 * perturbedWeight m α t y / y ^ ((i : ℕ) + 1) := by
    refine MeasureTheory.setIntegral_mono_set hint_all ?_
      (Filter.Eventually.of_forall fun y hy ↦ lt_trans zero_lt_one hy.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact div_nonneg (mul_nonneg (sq_nonneg _) (perturbedWeight_nonneg m α t y))
      (pow_nonneg (Set.mem_Ioi.mp hy).le _)
  exact lt_of_lt_of_le hint_pos hmono

/-- `auxR m α t n i > 0` whenever `t i > 0` and `t ∈ ValidParam m hm`. -/
theorem auxR_pos_of_pos {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    (n : ℕ) {i : Fin m} (hti : 0 < t i) : 0 < auxR m α t n i :=
  mul_pos (div_pos (mul_pos (by positivity) hti) (normSq_pos α ht n)) (auxR_div_pos α ht n i)

/-- `auxR m α t n i < 0` whenever `t i < 0` and `t ∈ ValidParam m hm`. -/
theorem auxR_neg_of_neg {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    (n : ℕ) {i : Fin m} (hti : t i < 0) : auxR m α t n i < 0 :=
  mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hti) (normSq_pos α ht n))
    (auxR_div_pos α ht n i)

/-- `auxR m α t n i ≠ 0` whenever `t i ≠ 0` and `t ∈ ValidParam m hm`. -/
theorem auxR_ne_zero {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    (n : ℕ) {i : Fin m} (hti : t i ≠ 0) : auxR m α t n i ≠ 0 := by
  rcases lt_or_gt_of_ne hti with h | h
  · exact (auxR_neg_of_neg α ht n h).ne
  · exact (auxR_pos_of_pos α ht n h).ne'

/-- `t i * auxR m α t n i > 0` whenever `t i ≠ 0` and `t ∈ ValidParam m hm`. -/
theorem auxR_mul_pos {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ} (ht : t ∈ ValidParam m hm)
    (n : ℕ) {i : Fin m} (hti : t i ≠ 0) : 0 < t i * auxR m α t n i := by
  rcases lt_or_gt_of_ne hti with h | h
  · exact mul_pos_of_neg_of_neg h (auxR_neg_of_neg α ht n h)
  · exact mul_pos h (auxR_pos_of_pos α ht n h)

/-! ### Difference-quotient kernels, `HasLadderIBP`, and paper ladder operators -/

/-- The Chen--Ismail difference-quotient kernel `(v'(z) - v'(y)) / (z - y)` for
`perturbedPotentialDeriv m α t`. -/
noncomputable def chenIsmailKernel (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (z y : ℝ) : ℝ :=
  α / (z * y) +
    ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k *
      ∑ j ∈ Finset.range ((k : ℕ) + 2), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 2 - j))

theorem chenIsmailKernel_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (z y : ℝ) :
    chenIsmailKernel m α t z y =
      α / (z * y) +
        ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k *
          ∑ j ∈ Finset.range ((k : ℕ) + 2), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 2 - j)) :=
  rfl

/-- The Laguerre-type difference-quotient kernel `(z v'(z) - y v'(y)) / (z - y)`, independent
of `α`. -/
noncomputable def laguerreKernel (m : ℕ) (t : Fin m → ℝ) (z y : ℝ) : ℝ :=
  1 + ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k *
    ∑ j ∈ Finset.range ((k : ℕ) + 1), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 1 - j))

theorem laguerreKernel_def (m : ℕ) (t : Fin m → ℝ) (z y : ℝ) :
    laguerreKernel m t z y =
      1 + ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k *
        ∑ j ∈ Finset.range ((k : ℕ) + 1), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 1 - j)) :=
  rfl

/-- The paper's ladder operator coefficient `A_n(z)` defined by `\eqref{defAn}`. -/
noncomputable def paperA (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (1 / z) *
    ((∫ y in Set.Ioi 0, laguerreKernel m t z y * ((monicPoly m α t n).eval y) ^ 2 *
        perturbedWeight m α t y) / normSq m α t n)

theorem paperA_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (z : ℝ) :
    paperA m α t n z =
      (1 / z) *
        ((∫ y in Set.Ioi 0, laguerreKernel m t z y * ((monicPoly m α t n).eval y) ^ 2 *
            perturbedWeight m α t y) / normSq m α t n) :=
  rfl

/-- The paper's ladder operator coefficient `B_n(z)` defined by `\eqref{defBn}` (`B_0(z) = 0`). -/
noncomputable def paperB (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  if n = 0 then 0
  else (1 / z) *
    ((∫ y in Set.Ioi 0, laguerreKernel m t z y * (monicPoly m α t n).eval y *
        (monicPoly m α t (n - 1)).eval y * perturbedWeight m α t y) / normSq m α t (n - 1) -
      (n : ℝ))

theorem paperB_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (z : ℝ) :
    paperB m α t n z =
      if n = 0 then 0
      else (1 / z) *
        ((∫ y in Set.Ioi 0, laguerreKernel m t z y * (monicPoly m α t n).eval y *
            (monicPoly m α t (n - 1)).eval y * perturbedWeight m α t y) / normSq m α t (n - 1) -
          (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem paperB_zero (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (z : ℝ) :
    paperB m α t 0 z = 0 :=
  rfl

@[simp, grind =]
theorem paperB_succ (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (n : ℕ) (z : ℝ) :
    paperB m α t (n + 1) z =
      (1 / z) *
        ((∫ y in Set.Ioi 0, laguerreKernel m t z y * (monicPoly m α t (n + 1)).eval y *
            (monicPoly m α t n).eval y * perturbedWeight m α t y) / normSq m α t n -
          ((n + 1 : ℕ) : ℝ)) := by
  simp [paperB_def]

private lemma inv_pow_diff_telescope {z y : ℝ} (hz : z ≠ 0) (hy : y ≠ 0) (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / (z ^ (j + 1) * y ^ (N - j))) * (z - y) =
      1 / y ^ N - 1 / z ^ N := by
  rw [Finset.sum_mul]
  have hterm : ∀ j ∈ Finset.range N,
      1 / (z ^ (j + 1) * y ^ (N - j)) * (z - y) =
        1 / (z ^ j * y ^ (N - j)) - 1 / (z ^ (j + 1) * y ^ (N - (j + 1))) := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ y (N - (j + 1)), pow_succ z j]
    field_simp [hz, hy]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun j ↦ 1 / (z ^ j * y ^ (N - j))) N]
  simp

/-- Difference-quotient identity `chenIsmailKernel m α t z y * (z - y) = v'(z) - v'(y)` for
`z ≠ 0` and `y ≠ 0`. -/
theorem chenIsmailKernel_mul_sub (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {z y : ℝ} (hz : z ≠ 0)
    (hy : y ≠ 0) :
    chenIsmailKernel m α t z y * (z - y) =
      perturbedPotentialDeriv m α t z - perturbedPotentialDeriv m α t y := by
  rw [chenIsmailKernel_def, add_mul, Finset.sum_mul]
  have hsum : ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k *
      (∑ j ∈ Finset.range ((k : ℕ) + 2), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 2 - j))) * (z - y) =
      (∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k / y ^ ((k : ℕ) + 2)) -
        ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k / z ^ ((k : ℕ) + 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, inv_pow_diff_telescope hz hy ((k : ℕ) + 2)]
    ring
  rw [hsum, perturbedPotentialDeriv_def, perturbedPotentialDeriv_def]
  field_simp [hz, hy]
  ring

/-- Weighted difference-quotient identity
`laguerreKernel m t z y * (z - y) = z * v'(z) - y * v'(y)` for `z ≠ 0` and `y ≠ 0`. -/
theorem laguerreKernel_mul_sub (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {z y : ℝ} (hz : z ≠ 0)
    (hy : y ≠ 0) :
    laguerreKernel m t z y * (z - y) =
      z * perturbedPotentialDeriv m α t z - y * perturbedPotentialDeriv m α t y := by
  rw [laguerreKernel_def, add_mul, one_mul, Finset.sum_mul]
  have hsum : ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k *
      (∑ j ∈ Finset.range ((k : ℕ) + 1), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 1 - j))) * (z - y) =
      (∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k / y ^ ((k : ℕ) + 1)) -
        ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k / z ^ ((k : ℕ) + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, inv_pow_diff_telescope hz hy ((k : ℕ) + 1)]
    ring
  have hmul : ∀ u : ℝ, u ≠ 0 →
      u * perturbedPotentialDeriv m α t u =
        -α + u - ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k / u ^ ((k : ℕ) + 1) := by
    intro u hu
    rw [perturbedPotentialDeriv_def, mul_sub, mul_add, mul_div_cancel₀ (-α) hu, mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ u ((k : ℕ) + 1)]
    field_simp [hu]
  rw [hsum, hmul z hz, hmul y hy]
  ring

/-- Algebraic bridge between the Laguerre and Chen--Ismail kernels valid for all `z ≠ 0, y ≠ 0`:
`laguerreKernel m t z y / z = chenIsmailKernel m α t z y + v'(y) / z`. -/
theorem laguerreKernel_div_z_eq (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {z y : ℝ} (hz : z ≠ 0)
    (hy : y ≠ 0) :
    laguerreKernel m t z y / z =
      chenIsmailKernel m α t z y + perturbedPotentialDeriv m α t y / z := by
  have hsplit : ∀ k : Fin m,
      ∑ j ∈ Finset.range ((k : ℕ) + 2), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 2 - j)) =
        1 / (z * y ^ ((k : ℕ) + 2)) +
          (∑ j ∈ Finset.range ((k : ℕ) + 1), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 1 - j))) / z := by
    intro k
    rw [Finset.sum_range_succ', Nat.sub_zero, zero_add, pow_one, add_comm, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : (k : ℕ) + 2 - (j + 1) = (k : ℕ) + 1 - j := by omega
    rw [hsub, pow_succ z (j + 1)]
    field_simp [hz, hy]
  rw [laguerreKernel_def, chenIsmailKernel_def, perturbedPotentialDeriv_def, add_div,
    Finset.sum_div, sub_div, add_div, Finset.sum_div]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hcancel :
      ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k * (1 / (z * y ^ ((k : ℕ) + 2))) =
        ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k / y ^ ((k : ℕ) + 2) / z :=
    Finset.sum_congr rfl fun k _ ↦ by field_simp [hz, hy]
  have hmatch :
      ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k *
          ((∑ j ∈ Finset.range ((k : ℕ) + 1), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 1 - j))) / z) =
        ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k *
          (∑ j ∈ Finset.range ((k : ℕ) + 1), 1 / (z ^ (j + 1) * y ^ ((k : ℕ) + 1 - j))) / z :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcancel, hmatch]
  have hα : α / (z * y) + -α / y / z = 0 := by field_simp [hz, hy]; ring
  linarith

/-- On `ValidParam m hm`, the perturbed Laguerre weight satisfies `Polynomial.HasLadderIBP` on
`(0, +∞)` with external potential derivative `perturbedPotentialDeriv m α t`, kernel
`chenIsmailKernel m α t`, and spectral domain `{z : ℝ | z ≠ 0}`. -/
theorem hasLadderIBP_perturbedWeight {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) :
    Polynomial.HasLadderIBP (Set.Ioi 0) (perturbedWeight m α t) (perturbedPotentialDeriv m α t)
      (chenIsmailKernel m α t) {z : ℝ | z ≠ 0} := by
  have hint_vDeriv : ∀ Q : ℝ[X],
      IntegrableOn (fun y ↦ Q.eval y * perturbedPotentialDeriv m α t y * perturbedWeight m α t y)
        (Set.Ioi 0) := by
    intro Q
    have hfun : ∀ y ∈ Set.Ioi (0 : ℝ),
        Q.eval y * perturbedPotentialDeriv m α t y * perturbedWeight m α t y =
          (-α) * (y ^ (-1 : ℤ) * Q.eval y * perturbedWeight m α t y) +
            (y ^ (0 : ℤ) * Q.eval y * perturbedWeight m α t y) -
            ∑ k : Fin m, (((k : ℕ) + 1 : ℝ) * t k) *
              (y ^ (-(((k : ℕ) + 2 : ℕ) : ℤ)) * Q.eval y * perturbedWeight m α t y) := by
      intro y hy
      rw [perturbedPotentialDeriv_def, mul_sub, mul_add, sub_mul, add_mul, Finset.mul_sum,
        Finset.sum_mul]
      simp_rw [zpow_neg, zpow_one, zpow_zero, zpow_natCast]
      congr 1
      · field_simp [ne_of_gt hy]
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hint : IntegrableOn
        (fun y ↦ (-α) * (y ^ (-1 : ℤ) * Q.eval y * perturbedWeight m α t y) +
          (y ^ (0 : ℤ) * Q.eval y * perturbedWeight m α t y) -
          ∑ k : Fin m, (((k : ℕ) + 1 : ℝ) * t k) *
            (y ^ (-(((k : ℕ) + 2 : ℕ) : ℤ)) * Q.eval y * perturbedWeight m α t y))
        (Set.Ioi 0) :=
      (((integrableOn_zpow_mul_eval_mul_perturbedWeight α ht (-1) Q).const_mul (-α)).add
        (integrableOn_zpow_mul_eval_mul_perturbedWeight α ht 0 Q)).sub
        (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
          (integrableOn_zpow_mul_eval_mul_perturbedWeight α ht
            (-(((k : ℕ) + 2 : ℕ) : ℤ)) Q).const_mul (((k : ℕ) + 1 : ℝ) * t k))
    exact hint.congr_fun (fun y hy ↦ (hfun y hy).symm) measurableSet_Ioi
  refine
    { nullMeasurableSet := measurableSet_Ioi.nullMeasurableSet
      kernel_mul_sub := fun z hz y hy ↦ chenIsmailKernel_mul_sub m α t hz (ne_of_gt hy)
      integrable_kernel := fun z _ Q ↦ ?_
      integrable_vDeriv := hint_vDeriv
      ibp := fun Q ↦ ?_ }
  · have hfun : ∀ y ∈ Set.Ioi (0 : ℝ),
        chenIsmailKernel m α t z y * Q.eval y * perturbedWeight m α t y =
          (α / z) * (y ^ (-1 : ℤ) * Q.eval y * perturbedWeight m α t y) +
            ∑ k : Fin m, ∑ j ∈ Finset.range ((k : ℕ) + 2),
              ((((k : ℕ) + 1 : ℝ) * t k) / z ^ (j + 1)) *
                (y ^ (-(((k : ℕ) + 2 - j : ℕ) : ℤ)) * Q.eval y * perturbedWeight m α t y) := by
      intro y _
      rw [chenIsmailKernel_def, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · rw [zpow_neg, zpow_one]; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zpow_neg, zpow_natCast]; ring
    have hint : IntegrableOn
        (fun y ↦ (α / z) * (y ^ (-1 : ℤ) * Q.eval y * perturbedWeight m α t y) +
          ∑ k : Fin m, ∑ j ∈ Finset.range ((k : ℕ) + 2),
            ((((k : ℕ) + 1 : ℝ) * t k) / z ^ (j + 1)) *
              (y ^ (-(((k : ℕ) + 2 - j : ℕ) : ℤ)) * Q.eval y * perturbedWeight m α t y))
        (Set.Ioi 0) :=
      ((integrableOn_zpow_mul_eval_mul_perturbedWeight α ht (-1) Q).const_mul (α / z)).add
        (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
          MeasureTheory.integrable_finsetSum (Finset.range ((k : ℕ) + 2)) fun j _ ↦
            (integrableOn_zpow_mul_eval_mul_perturbedWeight α ht (-(((k : ℕ) + 2 - j : ℕ) : ℤ))
              Q).const_mul _)
    exact hint.congr_fun (fun y hy ↦ (hfun y hy).symm) measurableSet_Ioi
  · let f : ℝ → ℝ := fun y ↦ Q.eval y * perturbedWeight m α t y
    let f' : ℝ → ℝ := fun y ↦ (Polynomial.derivative Q).eval y * perturbedWeight m α t y -
      Q.eval y * perturbedPotentialDeriv m α t y * perturbedWeight m α t y
    have hf0 : f 0 = 0 := by simp [f]
    have hf_expand : f = fun y ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * (y ^ (k : ℤ) * perturbedWeight m α t y) := by
      ext y
      simp only [f, Q.eval_eq_sum_range, Finset.sum_mul, zpow_natCast]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have ht0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      rw [hf_expand]
      simpa using tendsto_finsetSum (Finset.range (Q.natDegree + 1)) fun k _ ↦
        (tendsto_zpow_mul_perturbedWeight_zero α ht (k : ℤ)).const_mul (Q.coeff k)
    have htTop : Tendsto f atTop (𝓝 0) := by
      rw [hf_expand]
      simpa using tendsto_finsetSum (Finset.range (Q.natDegree + 1)) fun k _ ↦
        (tendsto_zpow_mul_perturbedWeight_atTop α ht (k : ℤ)).const_mul (Q.coeff k)
    have hcont : ContinuousWithinAt f (Set.Ici 0) 0 := by
      have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
        ext x; simp [le_iff_eq_or_lt, eq_comm]
      rw [hIci, continuousWithinAt_insert_self]
      simpa [ContinuousWithinAt, hf0] using ht0
    have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' y) y := by
      intro y hy
      have hmul := (Q.hasDerivAt y).mul (hasDerivAt_perturbedWeight m α t hy)
      have hval : (Polynomial.derivative Q).eval y * perturbedWeight m α t y +
          Q.eval y * (-perturbedPotentialDeriv m α t y * perturbedWeight m α t y) = f' y := by
        dsimp only [f']; ring
      rwa [hval] at hmul
    have hf'_int : IntegrableOn f' (Set.Ioi 0) :=
      (integrableOn_eval_mul_perturbedWeight α ht (Polynomial.derivative Q)).sub (hint_vDeriv Q)
    have hint_zero : ∫ y in Set.Ioi 0, f' y = 0 := by
      rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'_int htTop, hf0,
        sub_zero]
    rw [MeasureTheory.integral_sub
      (integrableOn_eval_mul_perturbedWeight α ht (Polynomial.derivative Q))
      (hint_vDeriv Q)] at hint_zero
    linarith

/-- Identification of the paper's `paperA` with `Polynomial.chenIsmailA` for all `z ≠ 0`. -/
theorem paperA_eq_chenIsmailA {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperA m α t n z =
      Polynomial.chenIsmailA (Set.Ioi 0) (perturbedWeight m α t) (chenIsmailKernel m α t)
        (monicPoly m α t) (normSq m α t) n z := by
  have hO := isMonicOrthogonalOn_perturbedWeight α ht
  have hL := hasLadderIBP_perturbedWeight α ht
  let P := monicPoly m α t
  have hv_zero : ∫ y in Set.Ioi 0, ((P n).eval y) ^ 2 * perturbedPotentialDeriv m α t y *
      perturbedWeight m α t y = 0 := by
    have hsq : (fun y ↦ ((P n).eval y) ^ 2 * perturbedPotentialDeriv m α t y *
        perturbedWeight m α t y) =
        fun y ↦ (P n * P n).eval y * perturbedPotentialDeriv m α t y *
          perturbedWeight m α t y := by
      ext y; simp only [Polynomial.eval_mul]; ring
    rw [hsq, hL.ibp (P n * P n)]
    have hd : (fun y ↦ (Polynomial.derivative (P n * P n)).eval y * perturbedWeight m α t y) =
        fun y ↦ 2 * ((Polynomial.derivative (P n)).eval y * (P n).eval y *
          perturbedWeight m α t y) := by
      ext y; simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]; ring
    rw [hd, MeasureTheory.integral_const_mul]
    have hdeg : Polynomial.derivative (P n) = 0 ∨ (Polynomial.derivative (P n)).natDegree < n := by
      by_cases h0 : Polynomial.derivative (P n) = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        have hpos : 0 < (P n).natDegree := by
          by_contra hle; push Not at hle
          exact h0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hle),
            Polynomial.derivative_C])
        exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le (P n))
          (by rw [hO.natDegree n] at hpos ⊢; omega)
    rw [hO.integral_eval_mul_eq_zero_of_natDegree_lt hdeg, mul_zero]
  have hsplit : ∫ y in Set.Ioi 0, (1 / z) * (laguerreKernel m t z y * ((P n).eval y) ^ 2 *
        perturbedWeight m α t y) =
      (∫ y in Set.Ioi 0, chenIsmailKernel m α t z y * ((P n).eval y) ^ 2 *
          perturbedWeight m α t y) +
        (1 / z) * ∫ y in Set.Ioi 0, ((P n).eval y) ^ 2 * perturbedPotentialDeriv m α t y *
          perturbedWeight m α t y := by
    have hcongr : ∀ y ∈ Set.Ioi (0 : ℝ),
        (1 / z) * (laguerreKernel m t z y * ((P n).eval y) ^ 2 * perturbedWeight m α t y) =
          chenIsmailKernel m α t z y * ((P n).eval y) ^ 2 * perturbedWeight m α t y +
            (1 / z) * (((P n).eval y) ^ 2 * perturbedPotentialDeriv m α t y *
              perturbedWeight m α t y) := by
      intro y hy
      have hbridge := laguerreKernel_div_z_eq m α t hz (ne_of_gt hy)
      linear_combination (((P n).eval y) ^ 2 * perturbedWeight m α t y) * hbridge
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_add,
      MeasureTheory.integral_const_mul]
    · exact (hL.integrable_kernel z hz (P n * P n)).congr_fun
        (fun y _ ↦ by simp only [Polynomial.eval_mul]; ring) measurableSet_Ioi
    · exact ((hL.integrable_vDeriv (P n * P n)).congr_fun
        (fun y _ ↦ by simp only [Polynomial.eval_mul]; ring) measurableSet_Ioi).const_mul (1 / z)
  rw [paperA_def, Polynomial.chenIsmailA_def, mul_div_assoc', ← MeasureTheory.integral_const_mul,
    hsplit, hv_zero, mul_zero, add_zero]

/-- Identification of the paper's `paperB` with `Polynomial.chenIsmailB` for all `z ≠ 0`. -/
theorem paperB_eq_chenIsmailB {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperB m α t n z =
      Polynomial.chenIsmailB (Set.Ioi 0) (perturbedWeight m α t) (chenIsmailKernel m α t)
        (monicPoly m α t) (normSq m α t) n z := by
  cases n with
  | zero => simp
  | succ k =>
    have hO := isMonicOrthogonalOn_perturbedWeight α ht
    have hL := hasLadderIBP_perturbedWeight α ht
    let P := monicPoly m α t
    have hv_val : ∫ y in Set.Ioi 0, (P (k + 1)).eval y * (P k).eval y *
        perturbedPotentialDeriv m α t y * perturbedWeight m α t y =
        ((k + 1 : ℕ) : ℝ) * normSq m α t k := by
      have hmul : (fun y ↦ (P (k + 1)).eval y * (P k).eval y *
          perturbedPotentialDeriv m α t y * perturbedWeight m α t y) =
          fun y ↦ (P (k + 1) * P k).eval y * perturbedPotentialDeriv m α t y *
            perturbedWeight m α t y := by
        ext y; simp only [Polynomial.eval_mul]
      rw [hmul, hL.ibp (P (k + 1) * P k)]
      have hderiv_mul : (fun y ↦ (Polynomial.derivative (P (k + 1) * P k)).eval y *
          perturbedWeight m α t y) =
          fun y ↦ (Polynomial.derivative (P (k + 1))).eval y * (P k).eval y *
              perturbedWeight m α t y +
            (Polynomial.derivative (P k)).eval y * (P (k + 1)).eval y *
              perturbedWeight m α t y := by
        ext y
        simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
        ring
      rw [hderiv_mul, MeasureTheory.integral_add
        (hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.derivative (P (k + 1))) (P k))
        (hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.derivative (P k)) (P (k + 1)))]
      have hterm2 : ∫ y in Set.Ioi 0, (Polynomial.derivative (P k)).eval y * (P (k + 1)).eval y *
          perturbedWeight m α t y = 0 := by
        refine hO.integral_eval_mul_eq_zero_of_natDegree_lt ?_
        by_cases h0 : Polynomial.derivative (P k) = 0
        · exact Or.inl h0
        · exact Or.inr (lt_of_le_of_lt (Polynomial.natDegree_derivative_le (P k))
            (by rw [hO.natDegree k]; omega))
      let R : ℝ[X] := Polynomial.derivative (P (k + 1)) - Polynomial.C ((k + 1 : ℕ) : ℝ) * P k
      have hR_lt : R = 0 ∨ R.natDegree < k := by
        by_cases h0 : R = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          have hcoeff : ∀ j, k ≤ j → R.coeff j = 0 := by
            intro j hj
            simp only [R, Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
            rcases eq_or_lt_of_le hj with rfl | hlt
            · have hp1 : (P (k + 1)).coeff (k + 1) = 1 := by
                have h := (hO.monic (k + 1)).coeff_natDegree
                rwa [hO.natDegree (k + 1)] at h
              have hq1 : (P k).coeff k = 1 := by
                have h := (hO.monic k).coeff_natDegree
                rwa [hO.natDegree k] at h
              rw [hp1, hq1]; push_cast; ring
            · have hpk : (P (k + 1)).coeff (j + 1) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree (k + 1)]; omega)
              have hqk : (P k).coeff j = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree k]; exact hlt)
              simp [hpk, hqk]
          by_contra hle; push Not at hle
          exact (Polynomial.leadingCoeff_ne_zero.mpr h0) (hcoeff _ hle)
      have hR_zero : ∫ y in Set.Ioi 0, R.eval y * (P k).eval y * perturbedWeight m α t y = 0 :=
        hO.integral_eval_mul_eq_zero_of_natDegree_lt hR_lt
      have hR_expand : (fun y ↦ R.eval y * (P k).eval y * perturbedWeight m α t y) =
          fun y ↦ (Polynomial.derivative (P (k + 1))).eval y * (P k).eval y *
              perturbedWeight m α t y -
            ((k + 1 : ℕ) : ℝ) * (((P k).eval y) ^ 2 * perturbedWeight m α t y) := by
        ext y; simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring
      rw [hR_expand, MeasureTheory.integral_sub
        (hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.derivative (P (k + 1))) (P k))
        (((hO.integrable k k).congr_fun (fun y _ ↦ by ring) measurableSet_Ioi).const_mul _),
        MeasureTheory.integral_const_mul, hO.integral_sq_eq k] at hR_zero
      linarith
    have hsplit : ∫ y in Set.Ioi 0, (1 / z) * (laguerreKernel m t z y * (P (k + 1)).eval y *
          (P k).eval y * perturbedWeight m α t y) =
        (∫ y in Set.Ioi 0, chenIsmailKernel m α t z y * (P (k + 1)).eval y * (P k).eval y *
            perturbedWeight m α t y) +
          (1 / z) * ∫ y in Set.Ioi 0, (P (k + 1)).eval y * (P k).eval y *
            perturbedPotentialDeriv m α t y * perturbedWeight m α t y := by
      have hcongr : ∀ y ∈ Set.Ioi (0 : ℝ),
          (1 / z) * (laguerreKernel m t z y * (P (k + 1)).eval y * (P k).eval y *
              perturbedWeight m α t y) =
            chenIsmailKernel m α t z y * (P (k + 1)).eval y * (P k).eval y *
                perturbedWeight m α t y +
              (1 / z) * ((P (k + 1)).eval y * (P k).eval y *
                perturbedPotentialDeriv m α t y * perturbedWeight m α t y) := by
        intro y hy
        have hbridge := laguerreKernel_div_z_eq m α t hz (ne_of_gt hy)
        linear_combination ((P (k + 1)).eval y * (P k).eval y * perturbedWeight m α t y) * hbridge
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_add,
        MeasureTheory.integral_const_mul]
      · exact (hL.integrable_kernel z hz (P (k + 1) * P k)).congr_fun
          (fun y _ ↦ by simp only [Polynomial.eval_mul]; ring) measurableSet_Ioi
      · exact ((hL.integrable_vDeriv (P (k + 1) * P k)).congr_fun
          (fun y _ ↦ by simp only [Polynomial.eval_mul]) measurableSet_Ioi).const_mul (1 / z)
    rw [paperB_succ, Polynomial.chenIsmailB_succ, mul_sub, mul_div_assoc',
      ← MeasureTheory.integral_const_mul, hsplit, hv_val]
    have hk0 : normSq m α t k ≠ 0 := normSq_ne_zero α ht k
    field_simp [hz, hk0]
    ring

/-- Lowering ladder operator equation (`\eqref{lo}`) for `monicPoly m α t` and `paperA`/`paperB`:
`P_n'(z) + B_n(z) P_n(z) = β_n A_n(z) P_{n-1}(z)` for all `z ≠ 0`. -/
theorem paper_lowering_eq {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (Polynomial.derivative (monicPoly m α t n)).eval z +
        paperB m α t n z * (monicPoly m α t n).eval z =
      recBeta m α t n * paperA m α t n z * (monicPoly m α t (n - 1)).eval z := by
  rw [paperA_eq_chenIsmailA α ht n hz, paperB_eq_chenIsmailB α ht n hz, recBeta_def]
  exact (hasLadderIBP_perturbedWeight α ht).lowering_eq
    (isMonicOrthogonalOn_perturbedWeight α ht) n hz

/-- Raising ladder operator equation (`\eqref{ro}` at index `n`) for `monicPoly m α t`:
`P_n'(z) - (B_{n+1}(z) + v'(z)) P_n(z) = -A_n(z) P_{n+1}(z)` for all `z ≠ 0`. -/
theorem paper_raising_eq {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (Polynomial.derivative (monicPoly m α t n)).eval z -
        (paperB m α t (n + 1) z + perturbedPotentialDeriv m α t z) * (monicPoly m α t n).eval z =
      -paperA m α t n z * (monicPoly m α t (n + 1)).eval z := by
  rw [paperA_eq_chenIsmailA α ht n hz, paperB_eq_chenIsmailB α ht (n + 1) hz]
  exact (hasLadderIBP_perturbedWeight α ht).raising_eq
    (isMonicOrthogonalOn_perturbedWeight α ht) n hz

/-- Shifted raising ladder operator equation (`\eqref{ro}`) for `1 ≤ n` and `z ≠ 0`:
`P_{n-1}'(z) - (B_n(z) + v'(z)) P_{n-1}(z) = -A_{n-1}(z) P_n(z)`. -/
theorem paper_raising_eq_pred {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z ≠ 0) :
    (Polynomial.derivative (monicPoly m α t (n - 1))).eval z -
        (paperB m α t n z + perturbedPotentialDeriv m α t z) *
          (monicPoly m α t (n - 1)).eval z =
      -paperA m α t (n - 1) z * (monicPoly m α t n).eval z := by
  rw [paperA_eq_chenIsmailA α ht (n - 1) hz, paperB_eq_chenIsmailB α ht n hz]
  exact (hasLadderIBP_perturbedWeight α ht).raising_eq_pred
    (isMonicOrthogonalOn_perturbedWeight α ht) hn hz

/-- First compatibility condition `(S_1)` for `paperA` and `paperB`:
`B_{n+1}(z) + B_n(z) = (z - α_n) A_n(z) - v'(z)` for all `z ≠ 0`. -/
theorem paper_compatibility_s1 {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    paperB m α t (n + 1) z + paperB m α t n z =
      (z - recAlpha m α t n) * paperA m α t n z - perturbedPotentialDeriv m α t z := by
  rw [paperA_eq_chenIsmailA α ht n hz, paperB_eq_chenIsmailB α ht (n + 1) hz,
    paperB_eq_chenIsmailB α ht n hz, recAlpha_def]
  exact (hasLadderIBP_perturbedWeight α ht).compatibility_s1
    (isMonicOrthogonalOn_perturbedWeight α ht) n hz

/-- Second compatibility condition `(S_2)` for `paperA` and `paperB`:
`1 + (z - α_n) (B_{n+1}(z) - B_n(z)) = β_{n+1} A_{n+1}(z) - β_n A_{n-1}(z)` for all `z ≠ 0`. -/
theorem paper_compatibility_s2 {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    1 + (z - recAlpha m α t n) * (paperB m α t (n + 1) z - paperB m α t n z) =
      recBeta m α t (n + 1) * paperA m α t (n + 1) z -
        recBeta m α t n * paperA m α t (n - 1) z := by
  rw [paperA_eq_chenIsmailA α ht (n + 1) hz, paperA_eq_chenIsmailA α ht (n - 1) hz,
    paperB_eq_chenIsmailB α ht (n + 1) hz, paperB_eq_chenIsmailB α ht n hz, recAlpha_def,
    recBeta_def, recBeta_def]
  exact (hasLadderIBP_perturbedWeight α ht).compatibility_s2
    (isMonicOrthogonalOn_perturbedWeight α ht) n hz

/-- Summed compatibility condition `(S_2')` for `paperA` and `paperB`:
`B_n(z)^2 + v'(z) B_n(z) + ∑_{j=0}^{n-1} A_j(z) = β_n A_n(z) A_{n-1}(z)` for all `z ≠ 0`. -/
theorem paper_compatibility_s2prime {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (paperB m α t n z) ^ 2 + perturbedPotentialDeriv m α t z * paperB m α t n z +
        ∑ j ∈ Finset.range n, paperA m α t j z =
      recBeta m α t n * paperA m α t n z * paperA m α t (n - 1) z := by
  have hsum : ∑ j ∈ Finset.range n, paperA m α t j z =
      ∑ j ∈ Finset.range n,
        Polynomial.chenIsmailA (Set.Ioi 0) (perturbedWeight m α t) (chenIsmailKernel m α t)
          (monicPoly m α t) (normSq m α t) j z :=
    Finset.sum_congr rfl fun j _ ↦ paperA_eq_chenIsmailA α ht j hz
  rw [hsum, paperA_eq_chenIsmailA α ht n hz, paperA_eq_chenIsmailA α ht (n - 1) hz,
    paperB_eq_chenIsmailB α ht n hz, recBeta_def]
  exact (hasLadderIBP_perturbedWeight α ht).compatibility_s2prime
    (isMonicOrthogonalOn_perturbedWeight α ht) n hz

end Papers.arxiv_2603_00391

end
