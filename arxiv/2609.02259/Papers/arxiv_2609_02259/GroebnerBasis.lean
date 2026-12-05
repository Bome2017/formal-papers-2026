module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Dell'Accio, F. Di Tommaso, R. Lammirato,
   F. Larosa, "Scattered data interpolation on the torus by compactly supported multinode
   Shepard operators", arXiv:2609.02259, https://arxiv.org/abs/2609.02259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_02259/README.md.
-/

public import Mathlib.Data.Finsupp.MonomialOrder
public import Papers.arxiv_2609_02259.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Gröbner-Based Polynomial Spaces and Vandermonde Unisolvency on the Torus

This module formalizes the algebraic description of polynomial restriction spaces on the embedded
torus $\mathcal{T}_{R,r} \subset \mathbb{R}^3$ for $0 < r < R$: the quartic locus equivalence,
bijectivity of the periodic toroidal parametrization, the lexicographic Gröbner basis
$\{F_{R,r}\}$, bounded-degree division and direct-sum decomposition, the vanishing ideal
$I(\mathcal{T}_{R,r}) = \langle F_{R,r}\rangle$, the reduced basis and dimension formula for
$\mathcal{H}_d(\mathcal{T}_{R,r})$, and the Vandermonde criterion for unisolvency.

## Main declarations

* `Papers.arxiv_2609_02259.mem_torusSet_iff_eval_torusQuartic_eq_zero`,
  `Papers.arxiv_2609_02259.torusEvalLM_torusQuartic`,
  `Papers.arxiv_2609_02259.torusParam_bijective`: quartic locus equivalence and bijectivity of
  the periodic parametrization $\Phi : \mathbb{T}^2 \to \mathcal{T}_{R,r}$.
* `Papers.arxiv_2609_02259.torusQuartic_ne_zero`,
  `Papers.arxiv_2609_02259.lex_degree_torusQuartic`,
  `Papers.arxiv_2609_02259.lex_leadingCoeff_torusQuartic`,
  `Papers.arxiv_2609_02259.isGroebnerBasis_torusQuartic`: lexicographic leading monomial $x^4$
  and Gröbner basis $\{F_{R,r}\}$.
* `Papers.arxiv_2609_02259.reducedPolySpan_le_ambientPolySpace`,
  `Papers.arxiv_2609_02259.mem_reducedPolySpan_iff`,
  `Papers.arxiv_2609_02259.existsUnique_div_torusQuartic`,
  `Papers.arxiv_2609_02259.ideal_span_torusQuartic_inf_ambientPolySpace_inf_reducedPolySpan`,
  `Papers.arxiv_2609_02259.ideal_span_torusQuartic_inf_ambientPolySpace_sup_reducedPolySpan`:
  bounded-degree division and direct-sum decomposition modulo $F_{R,r}$.
* `Papers.arxiv_2609_02259.eq_zero_of_mem_reducedPolySpan_of_torusEvalLM_eq_zero`,
  `Papers.arxiv_2609_02259.torusEvalLM_eq_zero_iff_mem_span_torusQuartic`,
  `Papers.arxiv_2609_02259.torusPolySpaceQuotientEquiv`: vanishing ideal
  $I(\mathcal{T}_{R,r}) = \langle F_{R,r}\rangle$ and quotient space isomorphism.
* `Papers.arxiv_2609_02259.torusReducedBasis`,
  `Papers.arxiv_2609_02259.moduleFinite_torusPolySpace`,
  `Papers.arxiv_2609_02259.card_reducedExponentFinset`,
  `Papers.arxiv_2609_02259.choose_add_three_sub_choose_sub_one`,
  `Papers.arxiv_2609_02259.finrank_torusPolySpace`,
  `Papers.arxiv_2609_02259.torusDimFormula_table`: reduced basis of
  $\mathcal{H}_d(\mathcal{T}_{R,r})$, dimension formula, and benchmark degree table.
* `Papers.arxiv_2609_02259.IsTorusUnisolvent.card_eq`,
  `Papers.arxiv_2609_02259.isTorusUnisolvent_iff_isUnit_vandermonde`,
  `Papers.arxiv_2609_02259.existsUnique_vandermonde_mulVec_of_isTorusUnisolvent`,
  `Papers.arxiv_2609_02259.localTorusInterp_eq_sum_of_vandermonde_mulVec`: Vandermonde
  unisolvency equivalence and unique local polynomial interpolation.

## Source correspondence

* `paper.tex` (`arXiv:2609.02259`):
  `\label{sec:prelim}`, `\label{eq:dim_torus}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02259

open Set Function Matrix
open scoped BigOperators MonomialOrder

/-! ### 1. Quartic Locus and Parametrization Bijectivity -/

/-- The embedded torus $\mathcal{T}_{R,r}$ coincides with the real zero locus of the quartic
polynomial $F_{R,r}(x,y,z)$ whenever $0 < r < R$. -/
theorem mem_torusSet_iff_eval_torusQuartic_eq_zero {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ torusSet R r ↔ MvPolynomial.eval (WithLp.ofLp p) (torusQuartic R r) = 0 := by
  rw [mem_torusSet_iff, eval_torusQuartic]
  set ρ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hfac : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + (R ^ 2 - r ^ 2)) ^ 2 -
      4 * R ^ 2 * (p 0 ^ 2 + p 1 ^ 2) =
      ((ρ - R) ^ 2 + p 2 ^ 2 - r ^ 2) * ((ρ + R) ^ 2 + p 2 ^ 2 - r ^ 2) := by
    rw [← hρ_sq]; ring
  have hpos : 0 < (ρ + R) ^ 2 + p 2 ^ 2 - r ^ 2 := by
    have hsq : r ^ 2 < (ρ + R) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    linarith [sq_nonneg (p 2)]
  change _ ↔ (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + (R ^ 2 - r ^ 2)) ^ 2 -
      4 * R ^ 2 * (p 0 ^ 2 + p 1 ^ 2) = 0
  rw [hfac, mul_eq_zero, or_iff_left hpos.ne', sub_eq_zero]

/-- The defining quartic polynomial $F_{R,r}$ restricts to zero on $\mathcal{T}_{R,r}$ whenever
$0 < r < R$. -/
theorem torusEvalLM_torusQuartic {R r : ℝ} (hRr : r < R) (hr : 0 < r) :
    torusEvalLM R r (torusQuartic R r) = 0 := by
  ext x
  rw [torusEvalLM_apply, Pi.zero_apply]
  exact (mem_torusSet_iff_eval_torusQuartic_eq_zero hRr hr).mp x.2

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  let z : ℂ := ⟨a, b⟩
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [z, sq] using hab
  have hnorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  refine ⟨Complex.arg z, ?_, ?_⟩
  · simpa [z, hnorm] using Complex.norm_mul_cos_arg z
  · simpa [z, hnorm] using Complex.norm_mul_sin_arg z

/-- The descended periodic parametrization $\Phi : \mathbb{T}^2 \to \mathcal{T}_{R,r}$ is
bijective whenever $0 < r < R$. -/
theorem torusParam_bijective {R r : ℝ} (hRr : r < R) (hr : 0 < r) :
    Function.Bijective (torusParam hRr.le hr.le) := by
  constructor
  · intro p₁ p₂ hp
    obtain ⟨θ₁, hθ₁⟩ := QuotientAddGroup.mk_surjective (p₁ 0)
    obtain ⟨φ₁, hφ₁⟩ := QuotientAddGroup.mk_surjective (p₁ 1)
    obtain ⟨θ₂, hθ₂⟩ := QuotientAddGroup.mk_surjective (p₂ 0)
    obtain ⟨φ₂, hφ₂⟩ := QuotientAddGroup.mk_surjective (p₂ 1)
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁, φ₁]
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₂, φ₂]
    have hp₁ : p₁ = periodicQuot u₁ := by
      ext i; fin_cases i
      · simpa [u₁, periodicQuot_apply, PiLp.toLp_apply] using hθ₁.symm
      · simpa [u₁, periodicQuot_apply, PiLp.toLp_apply] using hφ₁.symm
    have hp₂ : p₂ = periodicQuot u₂ := by
      ext i; fin_cases i
      · simpa [u₂, periodicQuot_apply, PiLp.toLp_apply] using hθ₂.symm
      · simpa [u₂, periodicQuot_apply, PiLp.toLp_apply] using hφ₂.symm
    rw [hp₁, hp₂, torusParam_periodicQuot, torusParam_periodicQuot] at hp
    have hval := congrArg (fun x : Torus R r ↦ (x : EuclideanSpace ℝ (Fin 3))) hp
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hval
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hval
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hval
    simp only [coe_torusParamLift, torusParamRaw_apply_zero, torusParamRaw_apply_one,
      torusParamRaw_apply_two, u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    have hsinθ : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hr.ne' h2
    have hrad_sq : (R + r * Real.cos θ₁) ^ 2 = (R + r * Real.cos θ₂) ^ 2 := by
      calc (R + r * Real.cos θ₁) ^ 2
          = ((R + r * Real.cos θ₁) * Real.cos φ₁) ^ 2 +
              ((R + r * Real.cos θ₁) * Real.sin φ₁) ^ 2 := by
            nlinarith [Real.cos_sq_add_sin_sq φ₁]
        _ = ((R + r * Real.cos θ₂) * Real.cos φ₂) ^ 2 +
              ((R + r * Real.cos θ₂) * Real.sin φ₂) ^ 2 := by rw [h0, h1]
        _ = (R + r * Real.cos θ₂) ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq φ₂]
    have hrad1_pos : 0 < R + r * Real.cos θ₁ := by nlinarith [Real.neg_one_le_cos θ₁]
    have hrad2_pos : 0 < R + r * Real.cos θ₂ := by nlinarith [Real.neg_one_le_cos θ₂]
    have hrad_eq : R + r * Real.cos θ₁ = R + r * Real.cos θ₂ := by nlinarith
    have hcosθ : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr.ne' (by linarith)
    have hcosφ : Real.cos φ₁ = Real.cos φ₂ :=
      mul_left_cancel₀ hrad1_pos.ne' (by rwa [← hrad_eq] at h0)
    have hsinφ : Real.sin φ₁ = Real.sin φ₂ :=
      mul_left_cancel₀ hrad1_pos.ne' (by rwa [← hrad_eq] at h1)
    rw [hp₁, hp₂]
    ext i; fin_cases i
    · simp only [u₁, u₂, periodicQuot_apply]
      exact Real.Angle.cos_sin_inj hcosθ hsinθ
    · simp only [u₁, u₂, periodicQuot_apply]
      exact Real.Angle.cos_sin_inj hcosφ hsinφ
  · intro x
    let p : EuclideanSpace ℝ (Fin 3) := x.1
    have hx := mem_torusSet_iff.mp x.2
    set ρ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
    have hρ_sq : ρ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hρ_pos : 0 < ρ := by
      have h1 : (ρ - R) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (p 2)]
      have h2 : |ρ - R| ≤ r := by simpa [abs_of_pos hr] using sq_le_sq.mp h1
      linarith [neg_le_abs (ρ - R)]
    have hxy_unit : (p 0 / ρ) ^ 2 + (p 1 / ρ) ^ 2 = 1 := by
      field_simp [hρ_pos.ne']; exact hρ_sq.symm
    have hθ_unit : ((ρ - R) / r) ^ 2 + (p 2 / r) ^ 2 = 1 := by
      field_simp [hr.ne']; exact hx
    obtain ⟨φ, hcosφ, hsinφ⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hxy_unit
    obtain ⟨θ, hcosθ, hsinθ⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hθ_unit
    refine ⟨periodicQuot (WithLp.toLp 2 ![θ, φ]), ?_⟩
    apply Subtype.ext
    rw [coe_torusParam_periodicQuot]
    ext i; fin_cases i
    · change torusParamRaw R r (WithLp.toLp 2 ![θ, φ]) 0 = p 0
      rw [torusParamRaw_apply_zero]
      change (R + r * Real.cos θ) * Real.cos φ = p 0
      rw [hcosθ, hcosφ]
      field_simp [hr.ne', hρ_pos.ne']; ring
    · change torusParamRaw R r (WithLp.toLp 2 ![θ, φ]) 1 = p 1
      rw [torusParamRaw_apply_one]
      change (R + r * Real.cos θ) * Real.sin φ = p 1
      rw [hcosθ, hsinφ]
      field_simp [hr.ne', hρ_pos.ne']; ring
    · change torusParamRaw R r (WithLp.toLp 2 ![θ, φ]) 2 = p 2
      rw [torusParamRaw_apply_two]
      change r * Real.sin θ = p 2
      rw [hsinθ]
      field_simp [hr.ne']

/-! ### 2. Lexicographic Monomial Order and Gröbner Basis -/

private noncomputable def torusQuarticTail (R r : ℝ) : MvPolynomial (Fin 3) ℝ :=
  torusQuartic R r - MvPolynomial.monomial (Finsupp.single 0 4) 1

private lemma torusQuartic_eq_add_tail (R r : ℝ) :
    torusQuartic R r = MvPolynomial.monomial (Finsupp.single 0 4) 1 + torusQuarticTail R r := by
  simp [torusQuarticTail]

private lemma torusQuarticTail_eq (R r : ℝ) :
    let S : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.C (R ^ 2 - r ^ 2)
    torusQuarticTail R r =
      2 * MvPolynomial.X 0 ^ 2 * S + S ^ 2 -
        MvPolynomial.C (4 * R ^ 2) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by
  dsimp
  rw [torusQuarticTail, torusQuartic_def, ← MvPolynomial.X_pow_eq_monomial]
  ring

private lemma degreeOf_zero_torusQuarticTail_le (R r : ℝ) :
    (torusQuarticTail R r).degreeOf 0 ≤ 2 := by
  let S : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.C (R ^ 2 - r ^ 2)
  have hS0 : S.degreeOf 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ (by rw [MvPolynomial.degreeOf_C]))
    refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_pow_le 0 _ 2).trans
        (by rw [MvPolynomial.degreeOf_X_of_ne (by decide), mul_zero])
    · exact (MvPolynomial.degreeOf_pow_le 0 _ 2).trans
        (by rw [MvPolynomial.degreeOf_X_of_ne (by decide), mul_zero])
  rw [torusQuarticTail_eq, sub_eq_add_neg]
  refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
      have h1 : (2 * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2).degreeOf 0 ≤ 2 := by
        rw [show (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 from rfl]
        exact (MvPolynomial.degreeOf_C_mul_le _ 0 2).trans
          (by rw [MvPolynomial.degreeOf_X_self_pow])
      exact (add_le_add h1 hS0.le).trans (by norm_num)
    · exact (MvPolynomial.degreeOf_pow_le 0 S 2).trans (by omega)
  · rw [show -(MvPolynomial.C (4 * R ^ 2) *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 + MvPolynomial.X 1 ^ 2)) =
        MvPolynomial.C (-(4 * R ^ 2)) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) by
        rw [map_neg, neg_mul]]
    refine (MvPolynomial.degreeOf_C_mul_le _ 0 _).trans ?_
    refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.degreeOf_X_self_pow]
    · exact (MvPolynomial.degreeOf_pow_le 0 _ 2).trans
        (by rw [MvPolynomial.degreeOf_X_of_ne (by decide), mul_zero]; exact Nat.zero_le _)

private lemma totalDegree_torusQuarticTail_le (R r : ℝ) :
    (torusQuarticTail R r).totalDegree ≤ 4 := by
  let S : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.C (R ^ 2 - r ^ 2)
  have hS : S.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans
      (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
  rw [torusQuarticTail_eq, sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · have h1 : (2 * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 2 := by
        rw [show (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 from rfl]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 hS)
    · exact (MvPolynomial.totalDegree_pow S 2).trans (by omega)
  · rw [show -(MvPolynomial.C (4 * R ^ 2) *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 + MvPolynomial.X 1 ^ 2)) =
        MvPolynomial.C (-(4 * R ^ 2)) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) by
        rw [map_neg, neg_mul]]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))

private lemma single_zero_four_notMem_tail (R r : ℝ) :
    Finsupp.single (0 : Fin 3) 4 ∉ (torusQuarticTail R r).support := by
  intro hm
  have hle := MvPolynomial.degreeOf_le_iff.mp (degreeOf_zero_torusQuarticTail_le R r) _ hm
  simp at hle

/-- The total degree of the torus quartic polynomial $F_{R,r}$ is at most $4$. -/
theorem totalDegree_torusQuartic_le (R r : ℝ) : (torusQuartic R r).totalDegree ≤ 4 := by
  rw [torusQuartic_eq_add_tail]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_torusQuarticTail_le R r))
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- The quartic defining polynomial $F_{R,r}$ is nonzero for every $R, r \in \mathbb{R}$. -/
theorem torusQuartic_ne_zero (R r : ℝ) : torusQuartic R r ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 3) ℝ ↦ p.coeff (Finsupp.single 0 4)) h0
  rw [torusQuartic_eq_add_tail, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    MvPolynomial.notMem_support_iff.mp (single_zero_four_notMem_tail R r), add_zero,
    AddMonoidAlgebra.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff

/-- Under `MonomialOrder.lex` on `Fin 3`, the leading monomial of $F_{R,r}$ is $x^4$. -/
theorem lex_degree_torusQuartic (R r : ℝ) :
    (MonomialOrder.lex).degree (torusQuartic R r) = Finsupp.single 0 4 := by
  classical
  have hmem : Finsupp.single (0 : Fin 3) 4 ∈ (torusQuartic R r).support := by
    rw [MvPolynomial.mem_support_iff, torusQuartic_eq_add_tail, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      MvPolynomial.notMem_support_iff.mp (single_zero_four_notMem_tail R r), add_zero]
    exact one_ne_zero
  apply (MonomialOrder.lex : MonomialOrder (Fin 3)).toSyn.injective
  refine le_antisymm ?_ (MonomialOrder.lex.le_degree hmem)
  rw [MonomialOrder.degree_le_iff]
  intro α hα
  rw [torusQuartic_eq_add_tail] at hα
  rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hm | hm
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
  · have hle := MvPolynomial.degreeOf_le_iff.mp (degreeOf_zero_torusQuarticTail_le R r) α hm
    rw [MonomialOrder.lex_le_iff]
    right
    rw [Finsupp.Lex.lt_iff]
    exact ⟨0, fun j hj ↦ False.elim ((Nat.not_lt_zero _) hj), by simp; omega⟩

/-- Under `MonomialOrder.lex` on `Fin 3`, the leading coefficient of $F_{R,r}$ is $1$. -/
theorem lex_leadingCoeff_torusQuartic (R r : ℝ) :
    (MonomialOrder.lex).leadingCoeff (torusQuartic R r) = 1 := by
  rw [MonomialOrder.leadingCoeff, lex_degree_torusQuartic, torusQuartic_eq_add_tail,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    MvPolynomial.notMem_support_iff.mp (single_zero_four_notMem_tail R r), add_zero]

/-- The singleton $\{F_{R,r}\}$ is a lexicographic Gröbner basis for the principal ideal
$\langle F_{R,r}\rangle$. -/
theorem isGroebnerBasis_torusQuartic (R r : ℝ) :
    (MonomialOrder.lex).IsGroebnerBasis {torusQuartic R r} (Ideal.span {torusQuartic R r}) := by
  refine (MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree fun g hg _ ↦ ?_).mpr
    ⟨Ideal.subset_span, fun p hp hp0 ↦ ?_⟩
  · rcases Set.mem_singleton_iff.mp hg with rfl
    rw [lex_leadingCoeff_torusQuartic]
    exact isUnit_one
  · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    have hq0 : q ≠ 0 := fun hq ↦ hp0 (by simp [hq])
    refine ⟨torusQuartic R r, Set.mem_singleton _, torusQuartic_ne_zero R r, ?_⟩
    rw [(MonomialOrder.lex).degree_mul (torusQuartic_ne_zero R r) hq0]
    exact le_self_add

/-! ### 3. Bounded-Degree Division and Direct Sum Decomposition -/

/-- Every Gröbner-reduced polynomial in $\mathcal{R}_d$ has total degree at most $d$. -/
theorem reducedPolySpan_le_ambientPolySpace (d : ℕ) :
    reducedPolySpan d ≤ ambientPolySpace d := by
  rw [reducedPolySpan_def, Submodule.span_le]
  rintro _ ⟨α, hα, rfl⟩
  rw [SetLike.mem_coe, mem_ambientPolySpace_iff, torusMonomial_def]
  exact (MvPolynomial.totalDegree_monomial_le α 1).trans
    (by simpa [Finsupp.sum, Finsupp.degree_apply] using (mem_reducedExponentFinset_iff.mp hα).2)

/-- Membership in the reduced polynomial span $\mathcal{R}_d$ is equivalent to having total degree
at most $d$ and $x$-degree at most $3$. -/
theorem mem_reducedPolySpan_iff {d : ℕ} {p : MvPolynomial (Fin 3) ℝ} :
    p ∈ reducedPolySpan d ↔ p.totalDegree ≤ d ∧ ∀ α ∈ p.support, α 0 ≤ 3 := by
  constructor
  · intro hp
    refine ⟨mem_ambientPolySpace_iff.mp (reducedPolySpan_le_ambientPolySpace d hp), ?_⟩
    rw [reducedPolySpan_def] at hp
    induction hp using Submodule.span_induction with
    | mem _ h =>
      rintro β hβ
      rcases h with ⟨α, hα, rfl⟩
      rw [torusMonomial_def] at hβ
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)]
      exact (mem_reducedExponentFinset_iff.mp hα).1
    | zero => intro _ hβ; simp at hβ
    | add _ _ _ _ ha hb =>
      intro β hβ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h1 | h2
      · exact ha β h1
      · exact hb β h2
    | smul _ _ _ ha => exact fun β hβ ↦ ha β (MvPolynomial.support_smul hβ)
  · rintro ⟨hdeg, hx⟩
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hmem : α ∈ reducedExponentFinset d := by
      refine mem_reducedExponentFinset_iff.mpr ⟨hx α hα, ?_⟩
      simpa [Finsupp.degree_apply, Finsupp.sum] using (MvPolynomial.le_totalDegree hα).trans hdeg
    have hmon : torusMonomial α ∈ reducedPolySpan d := by
      rw [reducedPolySpan_def]
      exact Submodule.subset_span ⟨α, hmem, rfl⟩
    rw [← mul_one (p.coeff α), ← smul_eq_mul, ← MvPolynomial.smul_monomial, ← torusMonomial_def]
    exact Submodule.smul_mem _ _ hmon

private lemma isRemainder_torusQuartic_of_mem_reducedPolySpan {R r : ℝ} {d : ℕ}
    {p g q : MvPolynomial (Fin 3) ℝ} (hp : p = torusQuartic R r * g + q)
    (hq : q ∈ reducedPolySpan d) :
    (MonomialOrder.lex).IsRemainder p {torusQuartic R r} q := by
  classical
  have hq_deg := (mem_reducedPolySpan_iff.mp hq).2
  rw [MonomialOrder.isRemainder_iff]
  refine ⟨⟨Finsupp.single ⟨torusQuartic R r, Set.mem_singleton _⟩ g, ?_, ?_⟩, ?_⟩
  · simp [Finsupp.linearCombination_single, hp, mul_comm]
  · intro b
    obtain rfl : b = ⟨torusQuartic R r, Set.mem_singleton _⟩ := Subtype.ext b.2
    rw [Finsupp.single_eq_same]
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hF0 := torusQuartic_ne_zero R r
      have hdeg_Fg : (MonomialOrder.lex).degree (torusQuartic R r * g) =
          Finsupp.single 0 4 + (MonomialOrder.lex).degree g := by
        rw [(MonomialOrder.lex).degree_mul hF0 hg0, lex_degree_torusQuartic]
      have hpos0 : (0 : Fin 3 →₀ ℕ) ≺[MonomialOrder.lex]
          (MonomialOrder.lex).degree (torusQuartic R r * g) := by
        rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
        exact ⟨0, fun j hj ↦ False.elim ((Nat.not_lt_zero _) hj), by rw [hdeg_Fg]; simp⟩
      have hq_lt : (MonomialOrder.lex).degree q ≺[MonomialOrder.lex]
          (MonomialOrder.lex).degree (torusQuartic R r * g) := by
        rw [MonomialOrder.degree_lt_iff hpos0]
        intro c hc
        rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
        refine ⟨0, fun j hj ↦ False.elim ((Nat.not_lt_zero _) hj), ?_⟩
        have h4 : 4 ≤ ((MonomialOrder.lex).degree (torusQuartic R r * g)) 0 := by
          rw [hdeg_Fg]; simp
        have hc3 : c 0 ≤ 3 := hq_deg c hc
        change c 0 < ((MonomialOrder.lex).degree (torusQuartic R r * g)) 0
        omega
      have hp_deg : (MonomialOrder.lex).degree p =
          (MonomialOrder.lex).degree (torusQuartic R r * g) := by
        rw [hp]; exact (MonomialOrder.lex).degree_add_of_lt hq_lt
      have hp0 : p ≠ 0 := by
        intro hpz
        have h0 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 0) hp_deg
        rw [hpz, MonomialOrder.degree_zero, hdeg_Fg] at h0
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply,
          Finsupp.single_eq_same] at h0
        omega
      rw [(MonomialOrder.lex).toWithBotSyn_withBotDegree_add_le_iff hF0 hg0 hp0,
        hp_deg, (MonomialOrder.lex).degree_mul hF0 hg0, map_add]
  · intro c hc b hb _
    rcases Set.mem_singleton_iff.mp hb with rfl
    rw [lex_degree_torusQuartic]
    intro hle
    have h4 : 4 ≤ c 0 := by simpa using hle 0
    have hc3 : c 0 ≤ 3 := hq_deg c hc
    omega

private lemma exists_div_torusQuartic_aux (R r : ℝ) (d k : ℕ) :
    ∀ p : MvPolynomial (Fin 3) ℝ,
      p ∈ ambientPolySpace d →
      (∀ α ∈ p.support, α 0 ≤ k) →
      ∃ g q : MvPolynomial (Fin 3) ℝ,
        p = torusQuartic R r * g + q ∧
        q ∈ reducedPolySpan d ∧
        (d < 4 → g = 0) ∧
        (4 ≤ d → g ∈ ambientPolySpace (d - 4)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hp hk
    by_cases hk3 : k ≤ 3
    · exact ⟨0, p, by simp, mem_reducedPolySpan_iff.mpr ⟨mem_ambientPolySpace_iff.mp hp,
        fun α hα ↦ (hk α hα).trans hk3⟩, fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩
    · classical
      let s := p.support.filter fun α : Fin 3 →₀ ℕ ↦ 4 ≤ α 0
      let h : MvPolynomial (Fin 3) ℝ :=
        ∑ α ∈ s, MvPolynomial.monomial (α - Finsupp.single 0 4) (p.coeff α)
      have hs_sub : ∀ α ∈ s, Finsupp.single (0 : Fin 3) 4 ≤ α := by
        intro α hα j
        fin_cases j
        · simpa [s] using (Finset.mem_filter.mp hα).2
        · simp
        · simp
      have hh_deg : d < 4 → h = 0 := by
        intro hd
        have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ by
          have hmem := Finset.mem_filter.mp hα
          have hαd : α.degree ≤ d := by
            simpa [Finsupp.degree_apply, Finsupp.sum] using
              (MvPolynomial.le_totalDegree hmem.1).trans (mem_ambientPolySpace_iff.mp hp)
          have hα0 : α 0 ≤ α.degree := Finsupp.le_degree 0 α
          omega
        simp [h, hs0]
      have hh_amb : 4 ≤ d → h ∈ ambientPolySpace (d - 4) := by
        intro hd
        refine Submodule.sum_mem _ fun α hα ↦ ?_
        rw [mem_ambientPolySpace_iff]
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        have hmem := Finset.mem_filter.mp hα
        have hαd : α.degree ≤ d := by
          simpa [Finsupp.degree_apply, Finsupp.sum] using
            (MvPolynomial.le_totalDegree hmem.1).trans (mem_ambientPolySpace_iff.mp hp)
        have hsum : (Finsupp.single (0 : Fin 3) 4).degree +
            (α - Finsupp.single (0 : Fin 3) 4).degree = α.degree := by
          rw [← map_add, add_tsub_cancel_of_le (hs_sub α hα)]
        have h4 : (Finsupp.single (0 : Fin 3) 4).degree = 4 := by simp
        change Finsupp.degree (α - Finsupp.single 0 4) ≤ d - 4
        omega
      have hh_supp : ∀ γ ∈ h.support, γ 0 ≤ k - 4 := by
        intro γ hγ
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ) with ⟨α, hα, hγα⟩
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγα)]
        have hkα := hk α (Finset.mem_filter.mp hα).1
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have hp_split :
          p - MvPolynomial.monomial (Finsupp.single 0 4) 1 * h =
            ∑ α ∈ p.support.filter (fun α : Fin 3 →₀ ℕ ↦ ¬ 4 ≤ α 0),
              MvPolynomial.monomial α (p.coeff α) := by
        have hmul : MvPolynomial.monomial (Finsupp.single 0 4) (1 : ℝ) * h =
            ∑ α ∈ s, MvPolynomial.monomial α (p.coeff α) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α hα ↦ by
            rw [MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hs_sub α hα)]
        rw [hmul, sub_eq_iff_eq_add']
        conv_lhs =>
          rw [p.as_sum, ← Finset.sum_filter_add_sum_filter_not p.support (fun α ↦ 4 ≤ α 0)]
      have htail_amb : torusQuarticTail R r * h ∈ ambientPolySpace d := by
        by_cases hd : d < 4
        · simp [hh_deg hd]
        · have hd4 : 4 ≤ d := Nat.le_of_not_lt hd
          rw [mem_ambientPolySpace_iff]
          have ht := totalDegree_torusQuarticTail_le R r
          have hg := mem_ambientPolySpace_iff.mp (hh_amb hd4)
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hlead_amb : MvPolynomial.monomial (Finsupp.single 0 4) (1 : ℝ) * h ∈
          ambientPolySpace d := by
        by_cases hd : d < 4
        · simp [hh_deg hd]
        · have hd4 : 4 ≤ d := Nat.le_of_not_lt hd
          rw [mem_ambientPolySpace_iff]
          have h1 :
              (MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 4) (1 : ℝ)).totalDegree ≤ 4 :=
            (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          have hg := mem_ambientPolySpace_iff.mp (hh_amb hd4)
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      let p' := p - torusQuartic R r * h
      have hp'_eq : p' = (p - MvPolynomial.monomial (Finsupp.single 0 4) 1 * h) -
          torusQuarticTail R r * h := by
        dsimp [p']; rw [torusQuartic_eq_add_tail, add_mul]; ring
      have hp'_amb : p' ∈ ambientPolySpace d := by
        rw [hp'_eq]; exact sub_mem (sub_mem hp hlead_amb) htail_amb
      have hp'_supp : ∀ δ ∈ p'.support, δ 0 ≤ max 3 (k - 2) := by
        intro δ hδ
        rw [hp'_eq] at hδ
        rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hδ) with h1 | h2
        · rw [hp_split] at h1
          rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum h1) with ⟨α, hα, hδα⟩
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hδα)]
          have hnot : ¬ 4 ≤ α 0 := (Finset.mem_filter.mp hα).2
          omega
        · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2) with ⟨β, hβ, γ, hγ, rfl⟩
          have hβ2 : β 0 ≤ 2 :=
            MvPolynomial.degreeOf_le_iff.mp (degreeOf_zero_torusQuarticTail_le R r) β hβ
          have hγk := hh_supp γ hγ
          simp only [Finsupp.coe_add, Pi.add_apply]
          omega
      obtain ⟨g', q', hdecomp, hq', hg'lt, hg'ge⟩ :=
        ih (max 3 (k - 2)) (by omega) p' hp'_amb hp'_supp
      refine ⟨h + g', q', ?_, hq', fun hd ↦ by rw [hh_deg hd, hg'lt hd, add_zero],
        fun hd ↦ add_mem (hh_amb hd) (hg'ge hd)⟩
      rw [mul_add, add_assoc, ← hdecomp]
      dsimp [p']; ring

/-- **Bounded-degree division by $F_{R,r}$**: every polynomial $p \in \mathcal{P}_d(\mathbb{R}^3)$
admits a unique decomposition $p = F_{R,r} g + q$ with remainder $q \in \mathcal{R}_d$, quotient
$g \in \mathcal{P}_{d-4}(\mathbb{R}^3)$ (and $g = 0$ for $d < 4$), and
`(MonomialOrder.lex).IsRemainder p {torusQuartic R r} q`. -/
theorem existsUnique_div_torusQuartic {R r : ℝ} {d : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ ambientPolySpace d) :
    ∃! gq : MvPolynomial (Fin 3) ℝ × MvPolynomial (Fin 3) ℝ,
      p = torusQuartic R r * gq.1 + gq.2 ∧
      gq.2 ∈ reducedPolySpan d ∧
      (d < 4 → gq.1 = 0) ∧
      (4 ≤ d → gq.1 ∈ ambientPolySpace (d - 4)) ∧
      (MonomialOrder.lex).IsRemainder p {torusQuartic R r} gq.2 := by
  obtain ⟨g, q, h1, h2, h3, h4⟩ :=
    exists_div_torusQuartic_aux R r d (p.degreeOf 0) p hp
      (fun _ hα ↦ MvPolynomial.le_degreeOf_of_mem_support 0 hα)
  refine ⟨⟨g, q⟩, ⟨h1, h2, h3, h4, isRemainder_torusQuartic_of_mem_reducedPolySpan h1 h2⟩, ?_⟩
  rintro ⟨g', q'⟩ ⟨h1', _, _, _, hrem'⟩
  have hrem := isRemainder_torusQuartic_of_mem_reducedPolySpan h1 h2
  have hqq' : q' = q := (isGroebnerBasis_torusQuartic R r).eq_of_isRemainder hrem' hrem
  subst hqq'
  have hgg' : torusQuartic R r * g' = torusQuartic R r * g :=
    add_right_cancel (h1'.symm.trans h1)
  exact Prod.ext (mul_left_cancel₀ (torusQuartic_ne_zero R r) hgg') rfl

/-- The intersection of $\langle F_{R,r}\rangle \cap \mathcal{P}_d(\mathbb{R}^3)$ and the
reduced subspace $\mathcal{R}_d$ is trivial. -/
theorem ideal_span_torusQuartic_inf_ambientPolySpace_inf_reducedPolySpan (R r : ℝ) (d : ℕ) :
    (Ideal.span {torusQuartic R r}).restrictScalars ℝ ⊓ ambientPolySpace d ⊓ reducedPolySpan d =
      ⊥ := by
  rw [eq_bot_iff]
  rintro q ⟨⟨hqI, _⟩, hqR⟩
  rw [Submodule.mem_bot]
  have hrem0 : (MonomialOrder.lex).IsRemainder q {torusQuartic R r} 0 :=
    (isGroebnerBasis_torusQuartic R r).isRemainder_zero_iff_mem.mpr hqI
  have hremq : (MonomialOrder.lex).IsRemainder q {torusQuartic R r} q :=
    isRemainder_torusQuartic_of_mem_reducedPolySpan (g := 0) (by simp) hqR
  exact (isGroebnerBasis_torusQuartic R r).eq_of_isRemainder hremq hrem0

/-- Every degree-$d$ polynomial space decomposes as the sum of
$\langle F_{R,r}\rangle \cap \mathcal{P}_d(\mathbb{R}^3)$ and the reduced subspace $\mathcal{R}_d$.
-/
theorem ideal_span_torusQuartic_inf_ambientPolySpace_sup_reducedPolySpan (R r : ℝ) (d : ℕ) :
    ((Ideal.span {torusQuartic R r}).restrictScalars ℝ ⊓ ambientPolySpace d) ⊔ reducedPolySpan d =
      ambientPolySpace d := by
  refine le_antisymm (sup_le inf_le_right (reducedPolySpan_le_ambientPolySpace d)) ?_
  intro p hp
  obtain ⟨⟨g, q⟩, ⟨hp_eq, hq, _, _, _⟩, _⟩ := existsUnique_div_torusQuartic (R := R) (r := r) hp
  have hFg_ideal : torusQuartic R r * g ∈ (Ideal.span {torusQuartic R r}).restrictScalars ℝ :=
    Ideal.mul_mem_right g _ (Ideal.subset_span (Set.mem_singleton _))
  have hFg_amb : torusQuartic R r * g ∈ ambientPolySpace d := by
    rw [show torusQuartic R r * g = p - q by rw [hp_eq, add_sub_cancel_right]]
    exact sub_mem hp (reducedPolySpan_le_ambientPolySpace d hq)
  rw [hp_eq]
  exact Submodule.add_mem_sup ⟨hFg_ideal, hFg_amb⟩ hq

/-! ### 4. Vanishing Ideal and Quotient Isomorphism -/

/-- A reduced polynomial $q \in \mathcal{R}_d$ that vanishes identically on $\mathcal{T}_{R,r}$
($0 < r < R$) is the zero polynomial. -/
theorem eq_zero_of_mem_reducedPolySpan_of_torusEvalLM_eq_zero {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    {d : ℕ} {q : MvPolynomial (Fin 3) ℝ} (hq : q ∈ reducedPolySpan d)
    (hvan : torusEvalLM R r q = 0) : q = 0 := by
  classical
  have hq_deg := (mem_reducedPolySpan_iff.mp hq).2
  let qc : ℕ → MvPolynomial (Fin 3) ℝ := fun i ↦
    ∑ α ∈ q.support.filter (fun α : Fin 3 →₀ ℕ ↦ α 0 = i),
      MvPolynomial.monomial (α - Finsupp.single 0 i) (q.coeff α)
  have hqc_zero_deg : ∀ i, ∀ β ∈ (qc i).support, β 0 = 0 := by
    intro i β hβ
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hβ) with ⟨α, hα, hβα⟩
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβα)]
    simp [(Finset.mem_filter.mp hα).2]
  have hqc_eval_indep : ∀ i (x y z : ℝ),
      MvPolynomial.eval ![x, y, z] (qc i) = MvPolynomial.eval ![0, y, z] (qc i) := by
    intro i x y z
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    fin_cases j
    · simp [hqc_zero_deg i β hβ]
    · simp
    · simp
  have hq_decomp : q = ∑ i ∈ Finset.range 4, MvPolynomial.X 0 ^ i * qc i := by
    have hterm : ∀ i ∈ Finset.range 4,
        MvPolynomial.X (R := ℝ) 0 ^ i * qc i =
          ∑ α ∈ q.support.filter (fun α : Fin 3 →₀ ℕ ↦ α 0 = i),
            MvPolynomial.monomial α (q.coeff α) := by
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hαi : α 0 = i := (Finset.mem_filter.mp hα).2
      have hle : Finsupp.single (0 : Fin 3) i ≤ α := by
        intro j; fin_cases j <;> simp [hαi]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le hle]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion]
    · have hsupp_eq : (Finset.range 4).biUnion
          (fun i ↦ q.support.filter (fun α : Fin 3 →₀ ℕ ↦ α 0 = i)) = q.support := by
        ext α
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hα, _⟩ ↦ hα, fun hα ↦ ⟨α 0, Nat.lt_succ_of_le (hq_deg α hα), hα, rfl⟩⟩
      rw [hsupp_eq]; exact q.as_sum
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun α hαi hαj ↦
        hij ((Finset.mem_filter.mp hαi).2.symm.trans (Finset.mem_filter.mp hαj).2)
  have hqc_van : ∀ y ∈ Set.Ioo (-(R - r)) (R - r), ∀ z ∈ Set.Ioo (-r) r,
      ∀ i ∈ Finset.range 4, MvPolynomial.eval ![0, y, z] (qc i) = 0 := by
    intro y hy z hz
    set s := Real.sqrt (r ^ 2 - z ^ 2)
    have hz_sq : z ^ 2 < r ^ 2 := by nlinarith [hz.1, hz.2]
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt (by linarith)
    have hs_le_r : s ≤ r := by nlinarith [sq_nonneg z]
    have hRs_pos : 0 < R - s := by linarith
    have hy_sq1 : y ^ 2 < (R - s) ^ 2 := by
      nlinarith [mul_pos (show 0 < (R - s) - y by linarith [hy.2])
        (show 0 < (R - s) + y by linarith [hy.1])]
    have hy_sq2 : (R - s) ^ 2 - y ^ 2 < (R + s) ^ 2 - y ^ 2 := by nlinarith
    let x₃ := Real.sqrt ((R - s) ^ 2 - y ^ 2)
    let x₁ := Real.sqrt ((R + s) ^ 2 - y ^ 2)
    let pts : Fin 4 → ℝ := ![x₁, -x₁, x₃, -x₃]
    have hx₃_pos : 0 < x₃ := Real.sqrt_pos.mpr (by linarith)
    have hx₃_lt_x₁ : x₃ < x₁ := Real.sqrt_lt_sqrt (by linarith) hy_sq2
    have hpts_inj : Function.Injective pts := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [pts] at hab ⊢ <;> linarith
    have hmem_pt : ∀ {x t : ℝ}, 0 ≤ t → x ^ 2 + y ^ 2 = t ^ 2 → (t - R) ^ 2 + z ^ 2 = r ^ 2 →
        WithLp.toLp 2 ![x, y, z] ∈ torusSet R r := by
      intro x t ht hxy htz
      rw [mem_torusSet_iff]
      change (Real.sqrt (x ^ 2 + y ^ 2) - R) ^ 2 + z ^ 2 = r ^ 2
      rw [hxy, Real.sqrt_sq ht, htz]
    have hmem_torus : ∀ m : Fin 4, WithLp.toLp 2 ![pts m, y, z] ∈ torusSet R r := by
      intro m
      fin_cases m
      · exact hmem_pt (t := R + s) (by linarith)
          (by simp [pts, x₁]; linarith [Real.sq_sqrt (show 0 ≤ (R + s) ^ 2 - y ^ 2 by linarith)])
          (by linarith [hs_sq])
      · exact hmem_pt (t := R + s) (by linarith)
          (by simp [pts, x₁]; linarith [Real.sq_sqrt (show 0 ≤ (R + s) ^ 2 - y ^ 2 by linarith)])
          (by linarith [hs_sq])
      · exact hmem_pt (t := R - s) hRs_pos.le
          (by simp [pts, x₃]; linarith [Real.sq_sqrt (show 0 ≤ (R - s) ^ 2 - y ^ 2 by linarith)])
          (by linarith [hs_sq])
      · exact hmem_pt (t := R - s) hRs_pos.le
          (by simp [pts, x₃]; linarith [Real.sq_sqrt (show 0 ≤ (R - s) ^ 2 - y ^ 2 by linarith)])
          (by linarith [hs_sq])
    let P : Polynomial ℝ :=
      ∑ i ∈ Finset.range 4, Polynomial.C (MvPolynomial.eval ![0, y, z] (qc i)) * Polynomial.X ^ i
    have hP_deg : P.natDegree < 4 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      exact ⟨by decide, fun i hi ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (Finset.mem_range.mp hi)⟩
    have hP_eval : ∀ m : Fin 4, P.eval (pts m) = 0 := by
      intro m
      have hvan_m := congrFun hvan ⟨WithLp.toLp 2 ![pts m, y, z], hmem_torus m⟩
      rw [torusEvalLM_apply, Pi.zero_apply, WithLp.ofLp_toLp, hq_decomp, map_sum] at hvan_m
      dsimp only [P]
      calc Polynomial.evalRingHom (pts m)
            (∑ i ∈ Finset.range 4,
              Polynomial.C (MvPolynomial.eval ![0, y, z] (qc i)) * Polynomial.X ^ i)
          = ∑ i ∈ Finset.range 4, Polynomial.evalRingHom (pts m)
              (Polynomial.C (MvPolynomial.eval ![0, y, z] (qc i)) * Polynomial.X ^ i) :=
            map_sum (Polynomial.evalRingHom (pts m)) _ _
        _ = ∑ i ∈ Finset.range 4, MvPolynomial.eval ![0, y, z] (qc i) * pts m ^ i :=
            Finset.sum_congr rfl fun i _ ↦ by simp
        _ = ∑ i ∈ Finset.range 4, pts m ^ i * MvPolynomial.eval ![pts m, y, z] (qc i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hqc_eval_indep i (pts m) y z, mul_comm]
        _ = ∑ i ∈ Finset.range 4,
              MvPolynomial.eval ![pts m, y, z] (MvPolynomial.X 0 ^ i * qc i) :=
            Finset.sum_congr rfl fun i _ ↦ by simp
        _ = 0 := hvan_m
    have hP0 : P = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hpts_inj hP_eval
        (by simpa using hP_deg)
    intro i hi
    have hcoeff := congrArg (Polynomial.lcoeff ℝ i) hP0
    simp only [P, map_sum, map_zero, Polynomial.lcoeff_apply] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simp only [Polynomial.coeff_C_mul_X_pow, ite_true] at hcoeff
      exact hcoeff
    · intro j _ hji
      simp [hji.symm]
    · intro hni
      exact False.elim (hni hi)
  have hqc_zero : ∀ i ∈ Finset.range 4, qc i = 0 := by
    intro i hi
    let s : Fin 3 → Set ℝ := fun j ↦ match j with
      | 0 => Set.univ
      | 1 => Set.Ioo (-(R - r)) (R - r)
      | 2 => Set.Ioo (-r) r
    have hs_inf : ∀ j : Fin 3, (s j).Infinite := fun j ↦ by
      fin_cases j
      · exact Set.infinite_univ
      · exact Set.Ioo_infinite (by linarith)
      · exact Set.Ioo_infinite (by linarith)
    refine MvPolynomial.funext_set s hs_inf fun v hv ↦ ?_
    have hv1 : v 1 ∈ Set.Ioo (-(R - r)) (R - r) := hv 1 (Set.mem_univ _)
    have hv2 : v 2 ∈ Set.Ioo (-r) r := hv 2 (Set.mem_univ _)
    have hveq : v = ![v 0, v 1, v 2] := by ext j; fin_cases j <;> rfl
    rw [hveq, hqc_eval_indep i (v 0) (v 1) (v 2), hqc_van (v 1) hv1 (v 2) hv2 i hi, map_zero]
  rw [hq_decomp]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hqc_zero i hi, mul_zero]

/-- **Vanishing ideal of the torus**: for $0 < r < R$, a trivariate polynomial $p$ vanishes on
$\mathcal{T}_{R,r}$ if and only if $p \in \langle F_{R,r} \rangle$. -/
theorem torusEvalLM_eq_zero_iff_mem_span_torusQuartic {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (p : MvPolynomial (Fin 3) ℝ) :
    torusEvalLM R r p = 0 ↔ p ∈ Ideal.span {torusQuartic R r} := by
  constructor
  · intro hp
    obtain ⟨⟨g, q⟩, ⟨hp_eq, hqR, _, _, _⟩, _⟩ :=
      existsUnique_div_torusQuartic (R := R) (r := r)
        (mem_ambientPolySpace_iff.mpr le_rfl : p ∈ ambientPolySpace p.totalDegree)
    have hFg_van : torusEvalLM R r (torusQuartic R r * g) = 0 := by
      ext x
      rw [torusEvalLM_apply, map_mul, Pi.zero_apply]
      have hF0 := congrFun (torusEvalLM_torusQuartic hRr hr) x
      rw [torusEvalLM_apply, Pi.zero_apply] at hF0
      rw [hF0, zero_mul]
    have hq_van : torusEvalLM R r q = 0 := by
      rw [show q = p - torusQuartic R r * g by rw [hp_eq, add_sub_cancel_left], map_sub, hp,
        hFg_van, sub_zero]
    rw [hp_eq, eq_zero_of_mem_reducedPolySpan_of_torusEvalLM_eq_zero hRr hr hqR hq_van, add_zero]
    exact Ideal.mul_mem_right g _ (Ideal.subset_span (Set.mem_singleton _))
  · intro hp
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
    ext x
    rw [torusEvalLM_apply, map_mul, Pi.zero_apply]
    have hF0 := congrFun (torusEvalLM_torusQuartic hRr hr) x
    rw [torusEvalLM_apply, Pi.zero_apply] at hF0
    rw [hF0, zero_mul]

/-- Explicit linear isomorphism
$\mathcal{P}_d(\mathbb{R}^3) / (\mathcal{P}_d(\mathbb{R}^3) \cap \langle F_{R,r}\rangle) \simeq
\mathcal{H}_d(\mathcal{T}_{R,r})$ for $0 < r < R$. -/
noncomputable def torusPolySpaceQuotientEquiv {R r : ℝ} (hRr : r < R) (hr : 0 < r) (d : ℕ) :
    (ambientPolySpace d ⧸
      (((Ideal.span {torusQuartic R r}).restrictScalars ℝ).comap
        (ambientPolySpace d).subtype)) ≃ₗ[ℝ]
      torusPolySpace R r d :=
  let φ : ambientPolySpace d →ₗ[ℝ] (Torus R r → ℝ) :=
    (torusEvalLM R r).comp (ambientPolySpace d).subtype
  have hker : LinearMap.ker φ =
      ((Ideal.span {torusQuartic R r}).restrictScalars ℝ).comap
        (ambientPolySpace d).subtype := by
    ext p; simp [φ, torusEvalLM_eq_zero_iff_mem_span_torusQuartic hRr hr]
  have hrange : LinearMap.range φ = torusPolySpace R r d := by
    rw [LinearMap.range_comp, Submodule.range_subtype, torusPolySpace_def]
  (Submodule.quotEquivOfEq _ _ hker).symm.trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))

/-- Evaluating `torusPolySpaceQuotientEquiv` on a quotient class `Submodule.Quotient.mk p` returns
the restriction `torusEvalLM R r p.1`. -/
@[simp]
theorem torusPolySpaceQuotientEquiv_mk {R r : ℝ} (hRr : r < R) (hr : 0 < r) (d : ℕ)
    (p : ambientPolySpace d) :
    (torusPolySpaceQuotientEquiv hRr hr d (Submodule.Quotient.mk p) : Torus R r → ℝ) =
      torusEvalLM R r p.1 := by rfl

/-! ### 5. Reduced Toroidal Basis and Dimension Formula -/

private lemma torusMonomial_mem_ambientPolySpace {d : ℕ} {α : Fin 3 →₀ ℕ}
    (hα : α ∈ reducedExponentFinset d) : torusMonomial α ∈ ambientPolySpace d := by
  refine reducedPolySpan_le_ambientPolySpace d ?_
  rw [reducedPolySpan_def]
  exact Submodule.subset_span ⟨α, hα, rfl⟩

/-- The reduced monomial basis of $\mathcal{H}_d(\mathcal{T}_{R,r})$ indexed by
`reducedExponentFinset d`, for $0 < r < R$. -/
noncomputable def torusReducedBasis {R r : ℝ} (hRr : r < R) (hr : 0 < r) (d : ℕ) :
    Module.Basis (reducedExponentFinset d) ℝ (torusPolySpace R r d) :=
  let v : reducedExponentFinset d → torusPolySpace R r d := fun α ↦
    ⟨torusEvalLM R r (torusMonomial α.1), by
      rw [torusPolySpace_def]
      exact Submodule.mem_map_of_mem (torusMonomial_mem_ambientPolySpace α.2)⟩
  Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc α
      let q : MvPolynomial (Fin 3) ℝ := ∑ β : reducedExponentFinset d, c β • torusMonomial β.1
      have hqR : q ∈ reducedPolySpan d := Submodule.sum_mem _ fun β _ ↦
        Submodule.smul_mem _ _ (by
          rw [reducedPolySpan_def]; exact Submodule.subset_span ⟨β.1, β.2, rfl⟩)
      have hvan : torusEvalLM R r q = 0 := by
        have hval := congrArg Subtype.val hc
        simpa [q, v, map_sum, map_smul] using hval
      have hq0 : q = 0 := eq_zero_of_mem_reducedPolySpan_of_torusEvalLM_eq_zero hRr hr hqR hvan
      have hcoeff := congrArg (fun p : MvPolynomial (Fin 3) ℝ ↦ p.coeff α.1) hq0
      simp only [q, MvPolynomial.coeff_sum, torusMonomial_def, AddMonoidAlgebra.coeff_zero]
        at hcoeff
      rw [Finset.sum_eq_single α] at hcoeff
      · simpa [MvPolynomial.coeff_smul] using hcoeff
      · intro β _ hβα
        have hne : β.1 ≠ α.1 := fun h ↦ hβα (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, hne]
      · intro hni
        exact False.elim (hni (Finset.mem_univ α)))
    (by
      rintro ⟨f, hf⟩ _
      rw [torusPolySpace_def, Submodule.mem_map] at hf
      obtain ⟨p, hp_amb, rfl⟩ := hf
      obtain ⟨⟨g, q⟩, ⟨hp_eq, hqR, _, _, _⟩, _⟩ :=
        existsUnique_div_torusQuartic (R := R) (r := r) hp_amb
      have hFg_van : torusEvalLM R r (torusQuartic R r * g) = 0 := by
        ext x
        rw [torusEvalLM_apply, map_mul, Pi.zero_apply]
        have hF0 := congrFun (torusEvalLM_torusQuartic hRr hr) x
        rw [torusEvalLM_apply, Pi.zero_apply] at hF0
        rw [hF0, zero_mul]
      have hfeq : torusEvalLM R r p = torusEvalLM R r q := by
        rw [hp_eq, map_add, hFg_van, zero_add]
      have hq_sum : q = ∑ α : reducedExponentFinset d, q.coeff α.1 • torusMonomial α.1 := by
        have hq_mem := mem_reducedPolySpan_iff.mp hqR
        conv_lhs => rw [q.as_sum]
        symm
        rw [Finset.sum_coe_sort (reducedExponentFinset d)
          (fun α ↦ q.coeff α • torusMonomial α)]
        have hmon_eq : ∀ α : Fin 3 →₀ ℕ,
            q.coeff α • torusMonomial α = MvPolynomial.monomial α (q.coeff α) := by
          intro α
          rw [torusMonomial_def, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        simp_rw [hmon_eq]
        refine (Finset.sum_subset (fun α hα ↦ ?_) (fun α _ hα ↦ ?_)).symm
        · refine mem_reducedExponentFinset_iff.mpr ⟨hq_mem.2 α hα, ?_⟩
          simpa [Finsupp.degree_apply, Finsupp.sum] using
            (MvPolynomial.le_totalDegree hα).trans hq_mem.1
        · rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]
      have hmem_span : (⟨torusEvalLM R r p, by
            rw [torusPolySpace_def]; exact Submodule.mem_map_of_mem hp_amb⟩ :
            torusPolySpace R r d) =
          ∑ α : reducedExponentFinset d, q.coeff α.1 • v α := by
        apply Subtype.ext
        dsimp only
        rw [hfeq]
        conv_lhs => rw [hq_sum]
        rw [map_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_smul, SetLike.val_smul]
      rw [hmem_span]
      exact Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))

/-- The reduced basis vector indexed by $\alpha \in \mathcal{B}_d$ restricts the monomial
`torusMonomial α.1` to $\mathcal{T}_{R,r}$. -/
@[simp]
theorem coe_torusReducedBasis_apply {R r : ℝ} (hRr : r < R) (hr : 0 < r) (d : ℕ)
    (α : reducedExponentFinset d) :
    (torusReducedBasis hRr hr d α : Torus R r → ℝ) = torusEvalLM R r (torusMonomial α.1) := by
  simp [torusReducedBasis]

/-- The polynomial restriction space $\mathcal{H}_d(\mathcal{T}_{R,r})$ is finite-dimensional
over $\mathbb{R}$ for $0 < r < R$. -/
theorem moduleFinite_torusPolySpace {R r : ℝ} (hRr : r < R) (hr : 0 < r) (d : ℕ) :
    Module.Finite ℝ (torusPolySpace R r d) :=
  Module.Finite.of_basis (torusReducedBasis hRr hr d)

private lemma choose_three_mul_six (n : ℕ) :
    6 * (n + 3).choose 3 = (n + 3) * (n + 2) * (n + 1) := by
  have h3 := Nat.add_one_mul_choose_eq (n + 2) 2
  have h2 := Nat.add_one_mul_choose_eq (n + 1) 1
  rw [Nat.choose_one_right] at h2
  nlinarith

/-- Binomial difference identity $\binom{d+3}{3} - \binom{d-1}{3} = 2(d^2 + 1)$ for $d \ge 4$. -/
theorem choose_add_three_sub_choose_sub_one {d : ℕ} (hd : 4 ≤ d) :
    (d + 3).choose 3 - (d - 1).choose 3 = 2 * (d ^ 2 + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have ha : 6 * (k + 4 + 3).choose 3 = (k + 7) * (k + 6) * (k + 5) := by
    simpa [Nat.add_assoc] using choose_three_mul_six (k + 4)
  have hb : 6 * (k + 4 - 1).choose 3 = (k + 3) * (k + 2) * (k + 1) := by
    simpa using choose_three_mul_six k
  have hid : (k + 7) * (k + 6) * (k + 5) =
      (k + 3) * (k + 2) * (k + 1) + 6 * (2 * ((k + 4) ^ 2 + 1)) := by ring
  have hmul : 6 * (k + 4 + 3).choose 3 =
      6 * ((k + 4 - 1).choose 3 + 2 * ((k + 4) ^ 2 + 1)) := by linarith
  have hsum : (k + 4 + 3).choose 3 = (k + 4 - 1).choose 3 + 2 * ((k + 4) ^ 2 + 1) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) hmul
  omega

private lemma card_ambientExponentFinset (d : ℕ) :
    ((Finset.range (d + 1)).biUnion ((Finset.univ : Finset (Fin 3)).finsuppAntidiag ·)).card =
      (d + 3).choose 3 := by
  rw [Finset.card_biUnion]
  · simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose]
  · intro k _ l _ hkl
    refine Finset.disjoint_left.2 fun s hk hl ↦ hkl ?_
    rw [Finset.mem_finsuppAntidiag] at hk hl
    exact hk.1.symm.trans hl.1

/-- The cardinality of the reduced monomial exponent finset $\mathcal{B}_d$ equals
`torusDimFormula d`. -/
theorem card_reducedExponentFinset (d : ℕ) :
    (reducedExponentFinset d).card = torusDimFormula d := by
  classical
  let A : ℕ → Finset (Fin 3 →₀ ℕ) := fun m ↦
    (Finset.range (m + 1)).biUnion ((Finset.univ : Finset (Fin 3)).finsuppAntidiag ·)
  have hmemA : ∀ m (α : Fin 3 →₀ ℕ), α ∈ A m ↔ α.degree ≤ m := by
    intro m α
    simp only [A, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
      Finsupp.degree_eq_sum]
    exact ⟨fun ⟨k, hk, hsum, _⟩ ↦ hsum.le.trans (Nat.lt_succ_iff.mp hk),
      fun hdeg ↦ ⟨Finset.univ.sum ⇑α, Nat.lt_succ_of_le hdeg, rfl, Finset.subset_univ _⟩⟩
  by_cases hd : d ≤ 3
  · have hfilt : reducedExponentFinset d = A d := by
      ext α; rw [mem_reducedExponentFinset_iff, hmemA]
      exact ⟨And.right, fun hdeg ↦ ⟨(Finsupp.le_degree 0 α).trans (hdeg.trans hd), hdeg⟩⟩
    rw [hfilt, card_ambientExponentFinset, torusDimFormula_of_le_three hd]
  · have hd4 : 4 ≤ d := Nat.lt_of_not_ge hd
    let B := (A d).filter (fun α : Fin 3 →₀ ℕ ↦ ¬ α 0 ≤ 3)
    have hsplit : (reducedExponentFinset d).card + B.card = (A d).card := by
      simpa [reducedExponentFinset_def, A, B] using
        Finset.card_filter_add_card_filter_not (s := A d) (fun α : Fin 3 →₀ ℕ ↦ α 0 ≤ 3)
    have hB_card : B.card = (A (d - 4)).card := by
      refine Finset.card_bij (fun α _ ↦ α - Finsupp.single 0 4) ?_ ?_ ?_
      · intro α hα
        have hmem := Finset.mem_filter.mp hα
        rw [hmemA] at hmem ⊢
        have hle : Finsupp.single (0 : Fin 3) 4 ≤ α := by
          intro j; fin_cases j <;> simp; omega
        have hsum : (Finsupp.single (0 : Fin 3) 4).degree +
            (α - Finsupp.single (0 : Fin 3) 4).degree = α.degree := by
          rw [← map_add, add_tsub_cancel_of_le hle]
        have h4 : (Finsupp.single (0 : Fin 3) 4).degree = 4 := by simp
        omega
      · intro α₁ hα₁ α₂ hα₂ heq
        have hle1 : Finsupp.single (0 : Fin 3) 4 ≤ α₁ := by
          intro j; have h1 := (Finset.mem_filter.mp hα₁).2; fin_cases j <;> simp; omega
        have hle2 : Finsupp.single (0 : Fin 3) 4 ≤ α₂ := by
          intro j; have h2 := (Finset.mem_filter.mp hα₂).2; fin_cases j <;> simp; omega
        calc α₁ = Finsupp.single 0 4 + (α₁ - Finsupp.single 0 4) :=
              (add_tsub_cancel_of_le hle1).symm
          _ = Finsupp.single 0 4 + (α₂ - Finsupp.single 0 4) := by rw [heq]
          _ = α₂ := add_tsub_cancel_of_le hle2
      · intro β hβ
        rw [hmemA] at hβ
        refine ⟨β + Finsupp.single 0 4, Finset.mem_filter.mpr ⟨?_, by simp⟩,
          add_tsub_cancel_right _ _⟩
        rw [hmemA, map_add]
        have h4 : (Finsupp.single (0 : Fin 3) 4).degree = 4 := by simp
        omega
    rw [hB_card, card_ambientExponentFinset, card_ambientExponentFinset,
      show d - 4 + 3 = d - 1 by omega] at hsplit
    have hcard : (reducedExponentFinset d).card = (d + 3).choose 3 - (d - 1).choose 3 := by omega
    rw [hcard, choose_add_three_sub_choose_sub_one hd4, torusDimFormula_of_four_le hd4]

private lemma two_mul_sum_range_sub (m : ℕ) :
    2 * ∑ j ∈ Finset.range (m + 1), (m - j + 1) = (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', mul_add]
    have hcongr : ∑ j ∈ Finset.range (m + 1), (m + 1 - (j + 1) + 1) =
        ∑ j ∈ Finset.range (m + 1), (m - j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      omega
    rw [hcongr, ih]
    simp only [Nat.sub_zero]
    ring

/-- Nested summation identity matching the reduced basis enumeration in Appendix A:
$\sum_{i=0}^{\min(3, d)} \sum_{j=0}^{d - i} (d - i - j + 1) = m_d$. -/
theorem card_reducedExponentFinset_nested_sum (d : ℕ) :
    ∑ i ∈ Finset.range (min 3 d + 1), ∑ j ∈ Finset.range (d - i + 1), (d - i - j + 1) =
      torusDimFormula d := by
  by_cases hd : d ≤ 3
  · rw [torusDimFormula_of_le_three hd]
    interval_cases d <;> decide
  · have hd4 : 4 ≤ d := Nat.lt_of_not_ge hd
    have hmin : min 3 d = 3 := min_eq_left (by omega)
    rw [hmin, torusDimFormula_of_four_le hd4]
    have h2 : 2 * ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (d - i + 1), (d - i - j + 1) =
        ∑ i ∈ Finset.range 4, (d - i + 1) * (d - i + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcongr : ∑ j ∈ Finset.range (d - i + 1), (d - i - j + 1) =
          ∑ j ∈ Finset.range (d - i + 1), ((d - i) - j + 1) := rfl
      rw [hcongr, two_mul_sum_range_sub (d - i)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd4
    have h2' : 2 * ∑ i ∈ Finset.range 4,
          ∑ j ∈ Finset.range (k + 4 - i + 1), (k + 4 - i - j + 1) =
        (k + 5) * (k + 6) + (k + 4) * (k + 5) + (k + 3) * (k + 4) + (k + 2) * (k + 3) := by
      rw [h2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      simp only [Nat.sub_zero, show k + 4 - 1 = k + 3 by omega,
        show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega]
    have hrhs : (k + 5) * (k + 6) + (k + 4) * (k + 5) + (k + 3) * (k + 4) + (k + 2) * (k + 3) =
        2 * (2 * ((k + 4) ^ 2 + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h2'.trans hrhs)

/-- The dimension of the degree-$d$ polynomial restriction space $\mathcal{H}_d(\mathcal{T}_{R,r})$
equals `torusDimFormula d` whenever $0 < r < R$. -/
theorem finrank_torusPolySpace {R r : ℝ} (hRr : r < R) (hr : 0 < r) (d : ℕ) :
    Module.finrank ℝ (torusPolySpace R r d) = torusDimFormula d := by
  rw [Module.finrank_eq_card_basis (torusReducedBasis hRr hr d), Fintype.card_coe,
    card_reducedExponentFinset]

/-- Benchmark dimension values $m_d = \dim \mathcal{H}_d(\mathcal{T}_{R,r})$ for degrees
$0 \le d \le 6$. -/
theorem torusDimFormula_table :
    torusDimFormula 0 = 1 ∧ torusDimFormula 1 = 4 ∧ torusDimFormula 2 = 10 ∧
      torusDimFormula 3 = 20 ∧ torusDimFormula 4 = 34 ∧ torusDimFormula 5 = 52 ∧
      torusDimFormula 6 = 74 := by
  simp only [torusDimFormula_of_le_three (by decide : 0 ≤ 3),
    torusDimFormula_of_le_three (by decide : 1 ≤ 3),
    torusDimFormula_of_le_three (by decide : 2 ≤ 3),
    torusDimFormula_of_le_three (by decide : 3 ≤ 3),
    torusDimFormula_of_four_le (by decide : 4 ≤ 4),
    torusDimFormula_of_four_le (by decide : 4 ≤ 5),
    torusDimFormula_of_four_le (by decide : 4 ≤ 6)]
  decide

/-! ### 6. Vandermonde Unisolvency -/

/-- Every stencil $\sigma \subset \mathcal{T}_{R,r}$ unisolvent for
$\mathcal{H}_d(\mathcal{T}_{R,r})$ ($0 < r < R$) has cardinality `torusDimFormula d`. -/
theorem IsTorusUnisolvent.card_eq {R r : ℝ} (hRr : r < R) (hr : 0 < r) {d : ℕ}
    {σ : Finset (Torus R r)} (h : IsTorusUnisolvent R r d σ) :
    σ.card = torusDimFormula d := by
  rw [← Fintype.card_coe σ, ← Submodule.IsUnisolvent.finrank_eq h,
    finrank_torusPolySpace hRr hr d]

private lemma vandermonde_mulVecLin_eq {R r : ℝ} {d m : ℕ} {ιB : Type*}
    (B : Module.Basis ιB ℝ (torusPolySpace R r d)) {σ : Finset (Torus R r)}
    (eΞ : Fin m ≃ σ) (eB : Fin m ≃ ιB) :
    (torusVandermonde (fun i ↦ (eΞ i).1) (fun k ↦ (B (eB k)).1)).mulVecLin =
      (LinearEquiv.funCongrLeft ℝ ℝ eΞ).toLinearMap ∘ₗ
        ((torusPolySpace R r d).nodalEvalMap (fun y : σ ↦ torusPointEvalLM y.1)) ∘ₗ
        (B.reindex eB.symm).equivFun.symm.toLinearMap := by
  refine LinearMap.ext fun c ↦ funext fun i ↦ ?_
  simp only [Matrix.mulVecLin_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.funCongrLeft_apply, Matrix.mulVec, dotProduct,
    torusVandermonde_apply, Module.Basis.equivFun_symm_apply, Module.Basis.reindex_apply,
    Equiv.symm_symm]
  change ∑ k : Fin m, (B (eB k)).1 (eΞ i).1 * c k =
    (torusPolySpace R r d).nodalEvalMap (fun y : σ ↦ torusPointEvalLM y.1)
      (∑ k : Fin m, c k • B (eB k)) (eΞ i)
  rw [Submodule.nodalEvalMap_apply, torusPointEvalLM_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A finite stencil $\sigma \subset \mathcal{T}_{R,r}$ is unisolvent for
$\mathcal{H}_d(\mathcal{T}_{R,r})$ if and only if the Vandermonde matrix with respect to any
indexed basis of $\mathcal{H}_d(\mathcal{T}_{R,r})$ is a unit. -/
theorem isTorusUnisolvent_iff_isUnit_vandermonde {R r : ℝ} {d m : ℕ} {ιB : Type*}
    (B : Module.Basis ιB ℝ (torusPolySpace R r d)) {σ : Finset (Torus R r)}
    (eΞ : Fin m ≃ σ) (eB : Fin m ≃ ιB) :
    IsTorusUnisolvent R r d σ ↔
      IsUnit (torusVandermonde (fun i ↦ (eΞ i).1) (fun k ↦ (B (eB k)).1)) := by
  let V := torusVandermonde (fun i ↦ (eΞ i).1) (fun k ↦ (B (eB k)).1)
  have hlin : V.toLin' =
      (LinearEquiv.funCongrLeft ℝ ℝ eΞ).toLinearMap ∘ₗ
        ((torusPolySpace R r d).nodalEvalMap (fun y : σ ↦ torusPointEvalLM y.1)) ∘ₗ
        (B.reindex eB.symm).equivFun.symm.toLinearMap := by
    rw [Matrix.toLin'_apply']; exact vandermonde_mulVecLin_eq B eΞ eB
  rw [← Matrix.isUnit_toLin'_iff, Module.End.isUnit_iff, hlin, isTorusUnisolvent_iff,
    Submodule.isUnisolvent_iff]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  rw [← Function.comp_assoc,
    Function.Bijective.of_comp_iff _ (B.reindex eB.symm).equivFun.symm.bijective,
    Function.Bijective.of_comp_iff' (LinearEquiv.funCongrLeft ℝ ℝ eΞ).bijective]

/-- Specialization of `isTorusUnisolvent_iff_isUnit_vandermonde` to the reduced monomial basis
`torusReducedBasis hRr hr d` when $\sigma$ has cardinality `torusDimFormula d`. -/
theorem isTorusUnisolvent_iff_isUnit_reducedVandermonde {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    {d : ℕ} {σ : Finset (Torus R r)} (hcard : σ.card = torusDimFormula d) :
    IsTorusUnisolvent R r d σ ↔
      ∀ (eΞ : Fin (torusDimFormula d) ≃ σ)
        (eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d),
        IsUnit (torusVandermonde (fun i ↦ (eΞ i).1)
          (fun k ↦ torusEvalLM R r (torusMonomial (eB k).1))) := by
  have heq : ∀ eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d,
      (fun k ↦ torusEvalLM R r (torusMonomial (eB k).1)) =
        (fun k ↦ (torusReducedBasis hRr hr d (eB k)).1) := by
    intro eB; ext k x; rw [coe_torusReducedBasis_apply]
  constructor
  · intro h eΞ eB
    rw [heq eB]
    exact (isTorusUnisolvent_iff_isUnit_vandermonde (torusReducedBasis hRr hr d) eΞ eB).mp h
  · intro hall
    have hσ : Fintype.card σ = torusDimFormula d := by simpa using hcard
    have hB : Fintype.card (reducedExponentFinset d) = torusDimFormula d := by
      simpa using card_reducedExponentFinset d
    let eΞ : Fin (torusDimFormula d) ≃ σ := (Fintype.equivFinOfCardEq hσ).symm
    let eB : Fin (torusDimFormula d) ≃ reducedExponentFinset d :=
      (Fintype.equivFinOfCardEq hB).symm
    have hunit := hall eΞ eB
    rw [heq eB] at hunit
    exact (isTorusUnisolvent_iff_isUnit_vandermonde (torusReducedBasis hRr hr d) eΞ eB).mpr hunit

/-- When $\sigma \subset \mathcal{T}_{R,r}$ is unisolvent for $\mathcal{H}_d(\mathcal{T}_{R,r})$,
the Vandermonde linear system $V c = f|_{\sigma}$ admits a unique coefficient vector $c$ for
every target function $f : \mathcal{T}_{R,r} \to \mathbb{R}$. -/
theorem existsUnique_vandermonde_mulVec_of_isTorusUnisolvent {R r : ℝ} {d m : ℕ} {ιB : Type*}
    (B : Module.Basis ιB ℝ (torusPolySpace R r d)) {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) (eΞ : Fin m ≃ σ) (eB : Fin m ≃ ιB)
    (f : Torus R r → ℝ) :
    ∃! c : Fin m → ℝ,
      torusVandermonde (fun i ↦ (eΞ i).1) (fun k ↦ (B (eB k)).1) *ᵥ c =
        (fun i ↦ f (eΞ i).1) := by
  let V := torusVandermonde (fun i ↦ (eΞ i).1) (fun k ↦ (B (eB k)).1)
  have hunit : IsUnit V := (isTorusUnisolvent_iff_isUnit_vandermonde B eΞ eB).mp h
  have hbij : Function.Bijective V.mulVecLin := by
    rw [← Matrix.toLin'_apply', ← Module.End.isUnit_iff, Matrix.isUnit_toLin'_iff]
    exact hunit
  exact hbij.existsUnique (fun i ↦ f (eΞ i).1)

/-- The local toroidal polynomial interpolant `localTorusInterp R r d σ f` equals the basis
expansion $\sum_k c_k \beta_k$ for the unique solution $c$ of the Vandermonde system
$V c = f|_{\sigma}$. -/
theorem localTorusInterp_eq_sum_of_vandermonde_mulVec {R r : ℝ} {d m : ℕ} {ιB : Type*}
    (B : Module.Basis ιB ℝ (torusPolySpace R r d)) {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) (eΞ : Fin m ≃ σ) (eB : Fin m ≃ ιB)
    (f : Torus R r → ℝ) {c : Fin m → ℝ}
    (hc : torusVandermonde (fun i ↦ (eΞ i).1) (fun k ↦ (B (eB k)).1) *ᵥ c =
      (fun i ↦ f (eΞ i).1)) :
    localTorusInterp R r d σ f = ∑ k : Fin m, c k • (B (eB k)).1 := by
  let p : torusPolySpace R r d := ∑ k : Fin m, c k • B (eB k)
  have hp_val : p.1 = ∑ k : Fin m, c k • (B (eB k)).1 := by
    simp [p]
  have heq : ∀ y : σ, torusPointEvalLM y.1 (localTorusInterp R r d σ f) =
      torusPointEvalLM y.1 p.1 := by
    intro y
    rw [torusPointEvalLM_apply, torusPointEvalLM_apply, localTorusInterp_apply_of_mem h f y.2]
    have hyi := congrFun hc (eΞ.symm y)
    simp only [Matrix.mulVec, dotProduct, torusVandermonde_apply, Equiv.apply_symm_apply] at hyi
    rw [hp_val, Finset.sum_apply, ← hyi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  exact (h.eq_of_forall_apply_eq (localTorusInterp_mem R r d σ f) p.2 heq).trans hp_val

end Papers.arxiv_2609_02259

end
