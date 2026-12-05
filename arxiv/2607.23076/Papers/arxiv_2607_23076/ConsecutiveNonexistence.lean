/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "On the Frobenius Number of
   Quotients of Numerical Semigroups", arXiv:2607.23076, https://arxiv.org/abs/2607.23076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23076.ConsecutiveExactFormula
public import Papers.arxiv_2607_23076.PolynomialDescriptions
public import Papers.arxiv_2607_23076.PolynomialSpecialization

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch Counts, Fixed-`p` Degree Bounds, and Global Nonexistence for `⟨a, a + 1⟩ / p`

This module formalizes Section 5.2, Section 6, Theorem 1.4, and Corollary 1.5 of Feihu Liu's
*"On the Frobenius Number of Quotients of Numerical Semigroups"* (`arXiv:2607.23076`), under
standard Lean axioms:

1. **Branch sets and fiber-size bounds (Section 5.2)**:
   - `Papers.arxiv_2607_23076.branchSet` (`ℬ_p`),
     `Papers.arxiv_2607_23076.branchSetUnits` (`ℬ_p^×`),
     `Papers.arxiv_2607_23076.branchMvPoly`,
     `Papers.arxiv_2607_23076.minimalFixedPoly` (`Ψ_p(X, Y)`).
   - `Papers.arxiv_2607_23076.card_fiber_stopIndex_stopValue_le_two` and
     `Papers.arxiv_2607_23076.card_fiber_units_le_two` (`lem:fiber-two`).
   - `Papers.arxiv_2607_23076.card_branchSet_ge` and
     `Papers.arxiv_2607_23076.card_branchSetUnits_ge` (`prop:branch-count`).
   - `Papers.arxiv_2607_23076.branchPoly_injective` and
     `Papers.arxiv_2607_23076.branchMvPoly_injective` (`lem:distinct-polynomials`).
2. **Fixed-`p` minimal `Y`-degree theorems (Section 5.2)**:
   - `Papers.arxiv_2607_23076.thm_fixed_p_degree` (`thm:fixed-p-degree`):
     `Ψ_p(a, G(a, p)) = 0` for all `a > p`, `deg_Y Ψ_p = |ℬ_p|`, and every nonzero relation
     `H ∈ ℂ[X, Y]` has `deg_Y H ≥ |ℬ_p|`.
   - `Papers.arxiv_2607_23076.cor_unbounded_fixed_p` (`cor:unbounded-fixed-p`):
     `deg_Y H ≥ ⌈p / 2⌉` for prime `p`.
   - `Papers.arxiv_2607_23076.thm_fixed_p_prime_a` (`thm:fixed-p-prime-a`):
     for prime `p > 2`, if `H(a, G(a, p)) = 0` for all primes `a > p`, then
     `deg_Y H ≥ |ℬ_p^×| ≥ (p - 1) / 2`.
3. **Global three-variable nonexistence and Zariski density (Section 6.1)**:
   - `Papers.arxiv_2607_23076.no_poly_relation_consecutive_all`,
     `Papers.arxiv_2607_23076.not_hasPolyRelation_consecutive_all` (`thm:global-all-a`),
     `Papers.arxiv_2607_23076.dense_affineZariski_consecutiveGraph_all` (`cor:zariski-all-a`).
   - `Papers.arxiv_2607_23076.no_poly_relation_consecutive_pp`,
     `Papers.arxiv_2607_23076.not_hasPolyRelation_consecutive_pp` (`thm:global-prime-prime`),
     `Papers.arxiv_2607_23076.dense_affineZariski_consecutiveGraph_pp`
     (`cor:zariski-prime-prime`), `Papers.arxiv_2607_23076.thm_intro_reduced`
     (`thm:intro-reduced`).
4. **Four-variable vanishing ideal, Zariski closure, and corollaries (Section 6.2)**:
   - `Papers.arxiv_2607_23076.liftedGraphPP` (`Γ̃_pp`),
     `Papers.arxiv_2607_23076.vanishingIdeal_liftedGraphPP` and
     `Papers.arxiv_2607_23076.zariskiClosure_liftedGraphPP` (`thm:four-variable-ideal`).
   - `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_consecutive_pp`,
     `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_consecutive_all`,
     `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_consecutive_full`
     (`cor:no-finite-poly-reduced`).
   - `Papers.arxiv_2607_23076.not_hasFiniteRationalDescription_consecutive_pp`,
     `Papers.arxiv_2607_23076.not_hasFiniteRationalDescription_consecutive_full`
     (`cor:no-finite-rational`), and `Papers.arxiv_2607_23076.cor_intro_reduced_pp`
     (`Corollary-II-PP`).

## Main declarations

- `Papers.arxiv_2607_23076.branchSet`, `Papers.arxiv_2607_23076.branchSet_def`,
  `Papers.arxiv_2607_23076.mem_branchSet_iff`,
  `Papers.arxiv_2607_23076.branchSetUnits`, `Papers.arxiv_2607_23076.branchSetUnits_def`,
  `Papers.arxiv_2607_23076.mem_branchSetUnits_iff`,
  `Papers.arxiv_2607_23076.branchSetUnits_subset_branchSet`,
  `Papers.arxiv_2607_23076.branchMvPoly`, `Papers.arxiv_2607_23076.branchMvPoly_def`,
  `Papers.arxiv_2607_23076.eval_branchMvPoly`,
  `Papers.arxiv_2607_23076.minimalFixedPoly`, `Papers.arxiv_2607_23076.minimalFixedPoly_def`,
  `Papers.arxiv_2607_23076.minimalFixedPoly_ne_zero`,
  `Papers.arxiv_2607_23076.degLast_minimalFixedPoly`.
- `Papers.arxiv_2607_23076.card_fiber_stopIndex_stopValue_le_two`,
  `Papers.arxiv_2607_23076.card_fiber_units_le_two`,
  `Papers.arxiv_2607_23076.card_branchSet_ge`,
  `Papers.arxiv_2607_23076.card_branchSetUnits_ge`,
  `Papers.arxiv_2607_23076.branchPoly_injective`,
  `Papers.arxiv_2607_23076.branchMvPoly_injective`.
- `Papers.arxiv_2607_23076.thm_fixed_p_degree`,
  `Papers.arxiv_2607_23076.cor_unbounded_fixed_p`,
  `Papers.arxiv_2607_23076.thm_fixed_p_prime_a`.
- `Papers.arxiv_2607_23076.consecutiveFrobFun`,
  `Papers.arxiv_2607_23076.consecutiveFrobFun_def`,
  `Papers.arxiv_2607_23076.consecutiveFrobFun_apply`,
  `Papers.arxiv_2607_23076.paramSetDAllFin`, `Papers.arxiv_2607_23076.paramSetDAllFin_def`,
  `Papers.arxiv_2607_23076.mem_paramSetDAllFin_iff`,
  `Papers.arxiv_2607_23076.paramSetDPPFin`, `Papers.arxiv_2607_23076.paramSetDPPFin_def`,
  `Papers.arxiv_2607_23076.mem_paramSetDPPFin_iff`,
  `Papers.arxiv_2607_23076.no_poly_relation_consecutive_all`,
  `Papers.arxiv_2607_23076.not_hasPolyRelation_consecutive_all`,
  `Papers.arxiv_2607_23076.dense_affineZariski_consecutiveGraph_all`,
  `Papers.arxiv_2607_23076.no_poly_relation_consecutive_pp`,
  `Papers.arxiv_2607_23076.not_hasPolyRelation_consecutive_pp`,
  `Papers.arxiv_2607_23076.dense_affineZariski_consecutiveGraph_pp`,
  `Papers.arxiv_2607_23076.thm_intro_reduced`.
- `Papers.arxiv_2607_23076.liftedGraphPP`, `Papers.arxiv_2607_23076.liftedGraphPP_def`,
  `Papers.arxiv_2607_23076.mem_liftedGraphPP_iff`,
  `Papers.arxiv_2607_23076.vanishingIdeal_liftedGraphPP`,
  `Papers.arxiv_2607_23076.zariskiClosure_liftedGraphPP`,
  `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_consecutive_pp`,
  `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_consecutive_all`,
  `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_consecutive_full`,
  `Papers.arxiv_2607_23076.not_hasFiniteRationalDescription_consecutive_pp`,
  `Papers.arxiv_2607_23076.not_hasFiniteRationalDescription_consecutive_full`,
  `Papers.arxiv_2607_23076.cor_intro_reduced_pp`.

## Source correspondence

Source: `FNQuotientNoExist.tex` (`arXiv:2607.23076`).

- `\label{lem:fiber-two}`: `card_fiber_stopIndex_stopValue_le_two`, `card_fiber_units_le_two`.
- `\label{prop:branch-count}`: `card_branchSet_ge`, `card_branchSetUnits_ge`.
- `\label{lem:distinct-polynomials}`: `branchPoly_injective`, `branchMvPoly_injective`.
- `\label{thm:fixed-p-degree}`: `thm_fixed_p_degree`.
- `\label{cor:unbounded-fixed-p}`: `cor_unbounded_fixed_p`.
- `\label{thm:fixed-p-prime-a}`: `thm_fixed_p_prime_a`.
- `\label{thm:global-all-a}`: `no_poly_relation_consecutive_all`,
  `not_hasPolyRelation_consecutive_all`.
- `\label{cor:zariski-all-a}`: `dense_affineZariski_consecutiveGraph_all`.
- `\label{thm:global-prime-prime}`: `no_poly_relation_consecutive_pp`,
  `not_hasPolyRelation_consecutive_pp`.
- `\label{cor:zariski-prime-prime}`: `dense_affineZariski_consecutiveGraph_pp`.
- `\label{thm:intro-reduced}`: `thm_intro_reduced`.
- `\label{thm:four-variable-ideal}`: `vanishingIdeal_liftedGraphPP`,
  `zariskiClosure_liftedGraphPP`.
- `\label{cor:no-finite-poly-reduced}`: `not_hasFinitePolyDescription_consecutive_pp`,
  `not_hasFinitePolyDescription_consecutive_all`,
  `not_hasFinitePolyDescription_consecutive_full`.
- `\label{cor:no-finite-rational}`: `not_hasFiniteRationalDescription_consecutive_pp`,
  `not_hasFiniteRationalDescription_consecutive_full`.
- `\label{Corollary-II-PP}`: `cor_intro_reduced_pp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23076

section BranchSetsAndFixedP

/-- The set of distinct branch pairs `ℬ_p := {(I_p(r), J_p(r)) : 0 ≤ r < p}` from Section 5.2. -/
noncomputable def branchSet (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range p).image (fun r ↦ (stopIndex p r, stopValue p r))

/-- Definitional unfolding of `branchSet`. -/
theorem branchSet_def (p : ℕ) :
    branchSet p = (Finset.range p).image (fun r ↦ (stopIndex p r, stopValue p r)) := by
  rfl

/-- Membership characterization for `branchSet`. -/
@[simp]
theorem mem_branchSet_iff {p : ℕ} {ij : ℕ × ℕ} :
    ij ∈ branchSet p ↔ ∃ r < p, (stopIndex p r, stopValue p r) = ij := by
  simp [branchSet_def]

/-- The set of branch pairs arising from nonzero residues
`ℬ_p^× := {(I_p(r), J_p(r)) : 1 ≤ r < p}`. -/
noncomputable def branchSetUnits (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 p).image (fun r ↦ (stopIndex p r, stopValue p r))

/-- Definitional unfolding of `branchSetUnits`. -/
theorem branchSetUnits_def (p : ℕ) :
    branchSetUnits p = (Finset.Ico 1 p).image (fun r ↦ (stopIndex p r, stopValue p r)) := by
  rfl

/-- Membership characterization for `branchSetUnits`. -/
@[simp]
theorem mem_branchSetUnits_iff {p : ℕ} {ij : ℕ × ℕ} :
    ij ∈ branchSetUnits p ↔ ∃ r, 1 ≤ r ∧ r < p ∧ (stopIndex p r, stopValue p r) = ij := by
  simp [branchSetUnits_def, and_assoc]

/-- Inclusion `ℬ_p^× ⊆ ℬ_p`. -/
theorem branchSetUnits_subset_branchSet (p : ℕ) : branchSetUnits p ⊆ branchSet p := by
  intro ij hij
  rcases mem_branchSetUnits_iff.mp hij with ⟨r, _, hrp, rfl⟩
  exact mem_branchSet_iff.mpr ⟨r, hrp, rfl⟩

/-- The branch polynomial `P_{p;i,j}(X)` viewed in `MvPolynomial (Fin 1) ℂ`. -/
noncomputable def branchMvPoly (p i j : ℕ) : MvPolynomial (Fin 1) ℂ :=
  MvPolynomial.C ((p : ℂ)⁻¹) *
    (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((i + 1 : ℕ) : ℂ) * MvPolynomial.X 0 -
      MvPolynomial.C ((j + 1 : ℕ) : ℂ))

/-- Definitional unfolding of `branchMvPoly`. -/
theorem branchMvPoly_def (p i j : ℕ) :
    branchMvPoly p i j =
      MvPolynomial.C ((p : ℂ)⁻¹) *
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((i + 1 : ℕ) : ℂ) * MvPolynomial.X 0 -
          MvPolynomial.C ((j + 1 : ℕ) : ℂ)) := by
  rfl

/-- Evaluation of `branchMvPoly p i j` agrees with `branchPoly p i j`. -/
@[simp]
theorem eval_branchMvPoly (p i j : ℕ) (v : Fin 1 → ℂ) :
    MvPolynomial.eval v (branchMvPoly p i j) = (branchPoly p i j).eval (v 0) := by
  rw [branchMvPoly_def, eval_branchPoly]
  simp [div_eq_inv_mul]

/-- The explicit minimal fixed-`p` polynomial relation
`Ψ_p(X, Y) := ∏_{(i, j) ∈ ℬ_p} (p * Y - X^2 + (i + 1) * X + (j + 1))` in `ℂ[X, Y]`. -/
noncomputable def minimalFixedPoly (p : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∏ ij ∈ branchSet p,
    (MvPolynomial.C (p : ℂ) * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C ((ij.1 + 1 : ℕ) : ℂ) * MvPolynomial.X 0 +
      MvPolynomial.C ((ij.2 + 1 : ℕ) : ℂ))

/-- Definitional unfolding of `minimalFixedPoly`. -/
theorem minimalFixedPoly_def (p : ℕ) :
    minimalFixedPoly p =
      ∏ ij ∈ branchSet p,
        (MvPolynomial.C (p : ℂ) * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C ((ij.1 + 1 : ℕ) : ℂ) * MvPolynomial.X 0 +
          MvPolynomial.C ((ij.2 + 1 : ℕ) : ℂ)) := by
  rfl

private lemma minimalFixedPoly_factor_polyCoord (p i j : ℕ) :
    polyCoordEquiv ℂ (Fin.last 1)
      (MvPolynomial.C (p : ℂ) * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C ((i + 1 : ℕ) : ℂ) * MvPolynomial.X 0 +
        MvPolynomial.C ((j + 1 : ℕ) : ℂ)) =
      Polynomial.C (MvPolynomial.C (p : ℂ)) * Polynomial.X +
        Polynomial.C (-MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C ((i + 1 : ℕ) : ℂ) * MvPolynomial.X 0 +
          MvPolynomial.C ((j + 1 : ℕ) : ℂ)) := by
  have h0 : (0 : Fin 2) = (Fin.last 1).succAbove 0 := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [map_add, map_add, map_sub, map_mul, map_pow, map_mul, h1,
    polyCoordEquiv_X_same, h0, polyCoordEquiv_X_succAbove]
  simp only [polyCoordEquiv_C, map_add, map_neg, map_pow, map_mul]
  ring

private lemma minimalFixedPoly_factor_ne_zero {p : ℕ} (hp : 0 < p) (i j : ℕ) :
    (MvPolynomial.C (p : ℂ) * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C ((i + 1 : ℕ) : ℂ) * MvPolynomial.X 0 +
      MvPolynomial.C ((j + 1 : ℕ) : ℂ) : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h0
  have h1 := congrArg (polyCoordEquiv ℂ (Fin.last 1)) h0
  rw [minimalFixedPoly_factor_polyCoord, map_zero] at h1
  have hc := congrArg (fun q : Polynomial (MvPolynomial (Fin 1) ℂ) ↦ q.coeff 1) h1
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    Polynomial.coeff_zero, one_ne_zero, ↓reduceIte, add_zero] at hc
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  exact hp_ne (MvPolynomial.C_injective (Fin 1) ℂ (by simpa using hc))

private lemma minimalFixedPoly_factor_natDegree {p : ℕ} (hp : 0 < p) (i j : ℕ) :
    (polyCoordEquiv ℂ (Fin.last 1)
      (MvPolynomial.C (p : ℂ) * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C ((i + 1 : ℕ) : ℂ) * MvPolynomial.X 0 +
        MvPolynomial.C ((j + 1 : ℕ) : ℂ))).natDegree = 1 := by
  rw [minimalFixedPoly_factor_polyCoord]
  have hp_ne : (MvPolynomial.C (p : ℂ) : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
    intro h0
    exact (Nat.cast_ne_zero.mpr hp.ne') (MvPolynomial.C_injective (Fin 1) ℂ (by simpa using h0))
  have hdeg1 : (Polynomial.C (MvPolynomial.C (p : ℂ)) * Polynomial.X :
      Polynomial (MvPolynomial (Fin 1) ℂ)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hp_ne, Polynomial.natDegree_X]
  have hlt : (Polynomial.C (-MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C ((i + 1 : ℕ) : ℂ) * MvPolynomial.X 0 +
      MvPolynomial.C ((j + 1 : ℕ) : ℂ)) : Polynomial (MvPolynomial (Fin 1) ℂ)).natDegree <
      (Polynomial.C (MvPolynomial.C (p : ℂ)) * Polynomial.X :
        Polynomial (MvPolynomial (Fin 1) ℂ)).natDegree := by
    rw [hdeg1, Polynomial.natDegree_C]
    exact Nat.zero_lt_one
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg1]

/-- For `p ≥ 2`, `Ψ_p(X, Y)` is nonzero. -/
theorem minimalFixedPoly_ne_zero {p : ℕ} (hp : 2 ≤ p) : minimalFixedPoly p ≠ 0 := by
  rw [minimalFixedPoly_def, Finset.prod_ne_zero_iff]
  intro ij _
  exact minimalFixedPoly_factor_ne_zero (by omega) ij.1 ij.2

/-- For `p ≥ 2`, the `Y`-degree of `Ψ_p(X, Y)` equals `|ℬ_p|`. -/
theorem degLast_minimalFixedPoly {p : ℕ} (hp : 2 ≤ p) :
    degLast (minimalFixedPoly p) = (branchSet p).card := by
  have hp0 : 0 < p := by omega
  rw [degLast_def, minimalFixedPoly_def, map_prod]
  have hne : ∀ ij ∈ branchSet p,
      polyCoordEquiv ℂ (Fin.last 1)
        (MvPolynomial.C (p : ℂ) * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C ((ij.1 + 1 : ℕ) : ℂ) * MvPolynomial.X 0 +
          MvPolynomial.C ((ij.2 + 1 : ℕ) : ℂ)) ≠ 0 := by
    intro ij _ h0
    exact minimalFixedPoly_factor_ne_zero hp0 ij.1 ij.2
      ((polyCoordEquiv ℂ (Fin.last 1)).injective (by simpa using h0))
  rw [Polynomial.natDegree_prod _ _ hne]
  calc ∑ ij ∈ branchSet p,
        (polyCoordEquiv ℂ (Fin.last 1)
          (MvPolynomial.C (p : ℂ) * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 +
            MvPolynomial.C ((ij.1 + 1 : ℕ) : ℂ) * MvPolynomial.X 0 +
            MvPolynomial.C ((ij.2 + 1 : ℕ) : ℂ))).natDegree
      = ∑ _ij ∈ branchSet p, 1 := by
        refine Finset.sum_congr rfl fun ij _ ↦
          minimalFixedPoly_factor_natDegree hp0 ij.1 ij.2
    _ = (branchSet p).card := by simp

/-- **Fiber-size bound (`lem:fiber-two`, full residue set)**: for prime `p` and any `i, j : ℕ`,
at most two residues `r ∈ {0, …, p - 1}` satisfy `(I_p(r), J_p(r)) = (i, j)`. -/
theorem card_fiber_stopIndex_stopValue_le_two {p : ℕ} (hp : Nat.Prime p) (i j : ℕ) :
    ((Finset.range p).filter (fun r ↦ stopIndex p r = i ∧ stopValue p r = j)).card ≤ 2 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let Q : Polynomial (ZMod p) :=
    Polynomial.X ^ 2 - Polynomial.C ((i + 1 : ℕ) : ZMod p) * Polynomial.X -
      Polynomial.C ((j + 1 : ℕ) : ZMod p)
  have hQ_deg : Q.natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 -
        Polynomial.C ((i + 1 : ℕ) : ZMod p) * Polynomial.X :
          Polynomial (ZMod p)).natDegree = 2 := by
      have hlt : (Polynomial.C ((i + 1 : ℕ) : ZMod p) * Polynomial.X).natDegree <
          (Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree := by
        calc (Polynomial.C ((i + 1 : ℕ) : ZMod p) * Polynomial.X).natDegree
            ≤ (Polynomial.C ((i + 1 : ℕ) : ZMod p)).natDegree + Polynomial.X.natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + 1 := by simp
          _ < (Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree := by simp
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
      simp
    have h2 : (Polynomial.C ((j + 1 : ℕ) : ZMod p) : Polynomial (ZMod p)).natDegree <
        (Polynomial.X ^ 2 -
          Polynomial.C ((i + 1 : ℕ) : ZMod p) * Polynomial.X :
            Polynomial (ZMod p)).natDegree := by
      rw [h1]
      simp
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQ_deg
    omega
  let F : Finset ℕ :=
    (Finset.range p).filter (fun r ↦ stopIndex p r = i ∧ stopValue p r = j)
  let FZ : Finset (ZMod p) := F.image (fun r : ℕ ↦ (r : ZMod p))
  have hinj : Set.InjOn (fun r : ℕ ↦ (r : ZMod p)) (F : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have h2 : r₂ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hval := congrArg ZMod.val heq
    simpa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] using hval
  have hcard : FZ.card = F.card := Finset.card_image_of_injOn hinj
  have hroots : ∀ z ∈ FZ, Q.IsRoot z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    obtain ⟨hI, hJ⟩ := (Finset.mem_filter.mp hr).2
    have hmod := stopValue_modEq hp.two_le r
    rw [hI, hJ] at hmod
    have hzmod : ((r : ℤ) ^ 2 - (r : ℤ) - 1 - ((i : ℤ) * (r : ℤ) + (j : ℤ))) ≡ 0
        [ZMOD (p : ℤ)] := by
      have hsub := hmod.symm.sub (Int.ModEq.refl ((i : ℤ) * (r : ℤ) + (j : ℤ)))
      simpa using hsub
    have hz_eq : (((r : ℤ) ^ 2 - (r : ℤ) - 1 - ((i : ℤ) * (r : ℤ) + (j : ℤ)) : ℤ) : ZMod p) =
        0 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ 0 p).mpr hzmod
    rw [Polynomial.IsRoot]
    dsimp only [Q]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Nat.cast_add, Nat.cast_one]
    push_cast at hz_eq
    linear_combination hz_eq
  have hle := card_roots_le_natDegree hQ_ne FZ hroots
  rw [hcard, hQ_deg] at hle
  exact hle

/-- **Fiber-size bound (`lem:fiber-two`, nonzero residues)**: for prime `p` and any `i, j : ℕ`,
at most two nonzero residues `r ∈ {1, …, p - 1}` satisfy `(I_p(r), J_p(r)) = (i, j)`. -/
theorem card_fiber_units_le_two {p : ℕ} (hp : Nat.Prime p) (i j : ℕ) :
    ((Finset.Ico 1 p).filter (fun r ↦ stopIndex p r = i ∧ stopValue p r = j)).card ≤ 2 := by
  refine (Finset.card_le_card ?_).trans (card_fiber_stopIndex_stopValue_le_two hp i j)
  intro r hr
  rw [Finset.mem_filter] at hr ⊢
  exact ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hr.1).2, hr.2⟩

/-- **Branch count lower bound (`prop:branch-count`, all residues)**: for every prime `p`,
`|ℬ_p| ≥ ⌈p / 2⌉` (equivalently `p ≤ 2 * |ℬ_p|` and `(p + 1) / 2 ≤ |ℬ_p|`). -/
theorem card_branchSet_ge {p : ℕ} (hp : Nat.Prime p) :
    p ≤ 2 * (branchSet p).card ∧ (p + 1) / 2 ≤ (branchSet p).card ∧
      Nat.ceil ((p : ℝ) / 2) ≤ (branchSet p).card := by
  have hfib : (Finset.range p).card =
      ∑ ij ∈ branchSet p,
        ((Finset.range p).filter (fun r ↦ (stopIndex p r, stopValue p r) = ij)).card := by
    rw [branchSet_def]
    exact Finset.card_eq_sum_card_image (fun r ↦ (stopIndex p r, stopValue p r)) (Finset.range p)
  have hsum_le : ∑ ij ∈ branchSet p,
      ((Finset.range p).filter (fun r ↦ (stopIndex p r, stopValue p r) = ij)).card ≤
      ∑ _ij ∈ branchSet p, 2 := by
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    have hfilt : (Finset.range p).filter (fun r ↦ (stopIndex p r, stopValue p r) = ij) =
        (Finset.range p).filter (fun r ↦ stopIndex p r = ij.1 ∧ stopValue p r = ij.2) := by
      ext r
      simp [Prod.ext_iff]
    rw [hfilt]
    exact card_fiber_stopIndex_stopValue_le_two hp ij.1 ij.2
  rw [Finset.card_range] at hfib
  simp only [Finset.sum_const, smul_eq_mul] at hsum_le
  have h2 : p ≤ 2 * (branchSet p).card := by omega
  have hdiv : (p + 1) / 2 ≤ (branchSet p).card := by omega
  have hceil : Nat.ceil ((p : ℝ) / 2) ≤ (branchSet p).card := by
    rw [Nat.ceil_le]
    have h2r : (p : ℝ) ≤ 2 * ((branchSet p).card : ℝ) := by exact_mod_cast h2
    linarith
  exact ⟨h2, hdiv, hceil⟩

/-- **Branch count lower bound (`prop:branch-count`, nonzero residues)**: for every odd prime `p`,
`2 ∣ p - 1` and `|ℬ_p^×| ≥ (p - 1) / 2` (equivalently `p - 1 ≤ 2 * |ℬ_p^×|`). -/
theorem card_branchSetUnits_ge {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    2 ∣ p - 1 ∧ p - 1 ≤ 2 * (branchSetUnits p).card ∧ (p - 1) / 2 ≤ (branchSetUnits p).card := by
  have hodd : Odd p := hp.odd_of_ne_two hp2.ne'
  have hdvd : 2 ∣ p - 1 := by
    rcases hodd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hfib : (Finset.Ico 1 p).card =
      ∑ ij ∈ branchSetUnits p,
        ((Finset.Ico 1 p).filter (fun r ↦ (stopIndex p r, stopValue p r) = ij)).card := by
    rw [branchSetUnits_def]
    exact Finset.card_eq_sum_card_image (fun r ↦ (stopIndex p r, stopValue p r)) (Finset.Ico 1 p)
  have hsum_le : ∑ ij ∈ branchSetUnits p,
      ((Finset.Ico 1 p).filter (fun r ↦ (stopIndex p r, stopValue p r) = ij)).card ≤
      ∑ _ij ∈ branchSetUnits p, 2 := by
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    have hfilt : (Finset.Ico 1 p).filter (fun r ↦ (stopIndex p r, stopValue p r) = ij) =
        (Finset.Ico 1 p).filter (fun r ↦ stopIndex p r = ij.1 ∧ stopValue p r = ij.2) := by
      ext r
      simp [Prod.ext_iff]
    rw [hfilt]
    exact card_fiber_units_le_two hp ij.1 ij.2
  rw [Nat.card_Ico] at hfib
  simp only [Finset.sum_const, smul_eq_mul] at hsum_le
  exact ⟨hdvd, by omega, by omega⟩

/-- **Distinctness of branch polynomials (`lem:distinct-polynomials`, univariate)**: for `p ≥ 2`,
`P_{p;i,j}(X) = P_{p;i',j'}(X)` in `ℂ[X]` implies `(i, j) = (i', j')`. -/
theorem branchPoly_injective {p : ℕ} (hp : 2 ≤ p) {i j i' j' : ℕ}
    (heq : branchPoly p i j = branchPoly p i' j') :
    i = i' ∧ j = j' := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hev0 := congrArg (fun q : Polynomial ℂ ↦ q.eval 0) heq
  have hev1 := congrArg (fun q : Polynomial ℂ ↦ q.eval 1) heq
  simp only [eval_branchPoly] at hev0 hev1
  have h0 : -((j + 1 : ℕ) : ℂ) = -((j' + 1 : ℕ) : ℂ) := by
    have := (div_left_inj₀ hp_ne).mp hev0
    simpa using this
  have hj : j = j' := by
    have : ((j + 1 : ℕ) : ℂ) = ((j' + 1 : ℕ) : ℂ) := neg_inj.mp h0
    have hnat : j + 1 = j' + 1 := Nat.cast_injective this
    omega
  have h1 : 1 - ((i + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ) =
      1 - ((i' + 1 : ℕ) : ℂ) - ((j' + 1 : ℕ) : ℂ) := by
    have := (div_left_inj₀ hp_ne).mp hev1
    simpa using this
  have hi : i = i' := by
    rw [hj] at h1
    have : ((i + 1 : ℕ) : ℂ) = ((i' + 1 : ℕ) : ℂ) := by linear_combination -h1
    have hnat : i + 1 = i' + 1 := Nat.cast_injective this
    omega
  exact ⟨hi, hj⟩

/-- **Distinctness of branch polynomials (`lem:distinct-polynomials`, `MvPolynomial (Fin 1) ℂ`)**:
for `p ≥ 2`, `(i, j) ↦ branchMvPoly p i j` is injective. -/
theorem branchMvPoly_injective {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (fun ij : ℕ × ℕ ↦ branchMvPoly p ij.1 ij.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ heq
  have hpoly : branchPoly p i j = branchPoly p i' j' := by
    apply Polynomial.funext
    intro z
    have hv := congrArg (MvPolynomial.eval (![z] : Fin 1 → ℂ)) heq
    simpa [eval_branchMvPoly] using hv
  obtain ⟨hi, hj⟩ := branchPoly_injective hp hpoly
  exact Prod.ext hi hj

private lemma substLast_branchMvPoly_eq_zero_of_infinite {p r : ℕ} (hp : 2 ≤ p) (hr : r < p)
    (H : MvPolynomial (Fin 2) ℂ) (S : Set ℕ) (hS_inf : S.Infinite)
    (hS_gt : ∀ a ∈ S, p < a) (hS_mod : ∀ a ∈ S, a ≡ r [MOD p])
    (hH_van : ∀ a ∈ S, MvPolynomial.eval ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] H = 0) :
    substLast (branchMvPoly p (stopIndex p r) (stopValue p r)) H = 0 := by
  let gMv : MvPolynomial (Fin 1) ℂ :=
    substLast (branchMvPoly p (stopIndex p r) (stopValue p r)) H
  let g : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) gMv
  have hgeval : ∀ z : ℂ, g.eval z = MvPolynomial.eval ![z] gMv := by
    intro z
    dsimp only [g]
    induction gMv using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p₁ k hp₁ =>
      fin_cases k
      simp [map_mul, hp₁]
  have hroots : ∀ a ∈ S, g.IsRoot (a : ℂ) := by
    intro a ha
    rw [Polynomial.IsRoot, hgeval (a : ℂ)]
    dsimp only [gMv]
    rw [eval_substLast, eval_branchMvPoly]
    have hvec : Fin.snoc (![(a : ℂ)] : Fin 1 → ℂ)
        ((branchPoly p (stopIndex p r) (stopValue p r)).eval ((![(a : ℂ)] : Fin 1 → ℂ) 0)) =
        ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] := by
      have hG := consecutiveQuotFrob_eq_eval_residuePoly_of_modEq hp (hS_gt a ha) hr (hS_mod a ha)
      rw [residuePoly_def] at hG
      simp only [Matrix.cons_val_zero, ← hG]
      ext j
      fin_cases j <;> rfl
    rw [hvec]
    exact hH_van a ha
  have hinf_roots : {z : ℂ | g.IsRoot z}.Infinite := by
    refine (hS_inf.image Nat.cast_injective.injOn).mono ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hroots a ha
  have hg0 : g = 0 := Polynomial.eq_zero_of_infinite_isRoot g hinf_roots
  have hvan : gMv ∈ MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin 1 → ℂ)) := by
    intro v _
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id]
    have hv : v = ![v 0] := by
      ext j
      fin_cases j
      rfl
    rw [hv, ← hgeval (v 0), hg0, Polynomial.eval_zero]
  rwa [MvPolynomial.vanishingIdeal_univ, Submodule.mem_bot] at hvan

/-- **Fixed-`p` minimal `Y`-degree theorem (`thm:fixed-p-degree`)**: for fixed `p ≥ 2`:
1. `Ψ_p(X, Y)` is nonzero, has `Y`-degree `|ℬ_p|`, and satisfies `Ψ_p(a, G(a, p)) = 0` for all
   `a > p`;
2. every nonzero `H ∈ ℂ[X, Y]` satisfying `H(a, G(a, p)) = 0` for all `a > p` has
   `deg_Y H ≥ |ℬ_p|`. -/
theorem thm_fixed_p_degree {p : ℕ} (hp : 2 ≤ p) :
    (minimalFixedPoly p ≠ 0 ∧ degLast (minimalFixedPoly p) = (branchSet p).card ∧
      ∀ a : ℕ, p < a →
        MvPolynomial.eval ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] (minimalFixedPoly p) = 0) ∧
    (∀ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 →
      (∀ a : ℕ, p < a → MvPolynomial.eval ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] H = 0) →
      (branchSet p).card ≤ degLast H) := by
  refine ⟨⟨minimalFixedPoly_ne_zero hp, degLast_minimalFixedPoly hp, fun a ha ↦ ?_⟩,
    fun H hH hvan ↦ ?_⟩
  · rw [minimalFixedPoly_def, map_prod]
    have hmem : (stopIndex p (a % p), stopValue p (a % p)) ∈ branchSet p :=
      mem_branchSet_iff.mpr ⟨a % p, Nat.mod_lt a (by omega), rfl⟩
    refine Finset.prod_eq_zero hmem ?_
    have hG := consecutiveQuotFrob_eq_eval_residuePoly hp ha
    rw [residuePoly_def, eval_branchPoly] at hG
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (p : ℂ) * (consecutiveQuotFrob a p : ℂ) =
        (a : ℂ) ^ 2 - ((stopIndex p (a % p) + 1 : ℕ) : ℂ) * (a : ℂ) -
          ((stopValue p (a % p) + 1 : ℕ) : ℂ) := by
      rw [hG, mul_div_cancel₀ _ hp_ne]
    simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hmul
  · let s : Finset (MvPolynomial (Fin 1) ℂ) :=
      (branchSet p).image (fun ij ↦ branchMvPoly p ij.1 ij.2)
    have hcard : s.card = (branchSet p).card :=
      Finset.card_image_of_injective _ (branchMvPoly_injective hp)
    have hroots : ∀ Φ ∈ s, substLast Φ H = 0 := by
      intro Φ hΦ
      rcases Finset.mem_image.mp hΦ with ⟨ij, hij, rfl⟩
      rcases mem_branchSet_iff.mp hij with ⟨r, hrp, rfl⟩
      let S : Set ℕ := Set.range (fun k : ℕ ↦ (k + 2) * p + r)
      have hS_inf : S.Infinite := by
        refine Set.infinite_range_of_injective fun k₁ k₂ heq ↦ ?_
        have hmul : (k₁ + 2) * p = (k₂ + 2) * p := by omega
        have hsucc := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) hmul
        omega
      have hS_gt : ∀ a ∈ S, p < a := by
        rintro _ ⟨k, rfl⟩
        dsimp only
        have h2p : 2 * p ≤ (k + 2) * p := Nat.mul_le_mul_right p (by omega)
        omega
      refine substLast_branchMvPoly_eq_zero_of_infinite hp hrp H S hS_inf hS_gt ?_ ?_
      · rintro _ ⟨k, rfl⟩
        rw [Nat.ModEq, Nat.mul_add_mod_self_right]
      · intro a ha
        exact hvan a (hS_gt a ha)
    have hle := card_roots_substLast_le_degLast hH s hroots
    rwa [hcard] at hle

/-- **Unbounded fixed-`p` degree (`cor:unbounded-fixed-p`)**: for prime `p`, every nonzero
`H ∈ ℂ[X, Y]` satisfying `H(a, G(a, p)) = 0` for all `a > p` satisfies
`deg_Y H ≥ ⌈p / 2⌉` (and `(p + 1) / 2 ≤ deg_Y H`). -/
theorem cor_unbounded_fixed_p {p : ℕ} (hp : Nat.Prime p) {H : MvPolynomial (Fin 2) ℂ}
    (hH : H ≠ 0)
    (hvan : ∀ a : ℕ, p < a → MvPolynomial.eval ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] H = 0) :
    (p + 1) / 2 ≤ degLast H ∧ Nat.ceil ((p : ℝ) / 2) ≤ degLast H := by
  have hdeg := (thm_fixed_p_degree hp.two_le).2 H hH hvan
  obtain ⟨_, hdiv, hceil⟩ := card_branchSet_ge hp
  exact ⟨hdiv.trans hdeg, hceil.trans hdeg⟩

/-- **Fixed-`p` degree bound on prime `a` (`thm:fixed-p-prime-a`)**: for prime `p > 2`, every
nonzero `H ∈ ℂ[X, Y]` satisfying `H(a, G(a, p)) = 0` for all primes `a > p` satisfies
`deg_Y H ≥ |ℬ_p^×| ≥ (p - 1) / 2`. -/
theorem thm_fixed_p_prime_a {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    {H : MvPolynomial (Fin 2) ℂ} (hH : H ≠ 0)
    (hvan : ∀ a : ℕ, Nat.Prime a → p < a →
      MvPolynomial.eval ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] H = 0) :
    (branchSetUnits p).card ≤ degLast H ∧ (p - 1) / 2 ≤ degLast H := by
  let s : Finset (MvPolynomial (Fin 1) ℂ) :=
    (branchSetUnits p).image (fun ij ↦ branchMvPoly p ij.1 ij.2)
  have hcard : s.card = (branchSetUnits p).card :=
    Finset.card_image_of_injective _ (branchMvPoly_injective hp.two_le)
  have hroots : ∀ Φ ∈ s, substLast Φ H = 0 := by
    intro Φ hΦ
    rcases Finset.mem_image.mp hΦ with ⟨ij, hij, rfl⟩
    rcases mem_branchSetUnits_iff.mp hij with ⟨r, hr1, hrp, rfl⟩
    have hcop : r.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr1 hrp)).symm
    have hinf_all := dirichlet_infinite_primes_modEq hp.two_le hcop
    let S : Set ℕ := {a : ℕ | Nat.Prime a ∧ a ≡ r [MOD p] ∧ p < a}
    have hS_inf : S.Infinite := by
      have hdiff : {a : ℕ | Nat.Prime a ∧ a ≡ r [MOD p]} \ {a : ℕ | a ≤ p} ⊆ S := by
        rintro a ⟨⟨hap, hmod⟩, hnot⟩
        exact ⟨hap, hmod, lt_of_not_ge hnot⟩
      exact (hinf_all.sdiff (Set.finite_le_nat p)).mono hdiff
    refine substLast_branchMvPoly_eq_zero_of_infinite hp.two_le hrp H S hS_inf
      (fun _ ha ↦ ha.2.2) (fun _ ha ↦ ha.2.1) (fun a ha ↦ hvan a ha.1 ha.2.2)
  have hle := card_roots_substLast_le_degLast hH s hroots
  rw [hcard] at hle
  exact ⟨hle, (card_branchSetUnits_ge hp hp2).2.2.trans hle⟩

end BranchSetsAndFixedP

section GlobalNonexistenceAndFourVarIdeal

/-- The consecutive-generator quotient Frobenius function `(a, p) ↦ G(a, p)` as a `ℂ`-valued
function on `Fin 2 → ℕ`. -/
noncomputable def consecutiveFrobFun : (Fin 2 → ℕ) → ℂ :=
  fun x ↦ (consecutiveQuotFrob (x 0) (x 1) : ℂ)

/-- Definitional unfolding of `consecutiveFrobFun`. -/
theorem consecutiveFrobFun_def :
    consecutiveFrobFun = fun x ↦ (consecutiveQuotFrob (x 0) (x 1) : ℂ) := by
  rfl

/-- Evaluation of `consecutiveFrobFun` at `x : Fin 2 → ℕ`. -/
@[simp]
theorem consecutiveFrobFun_apply (x : Fin 2 → ℕ) :
    consecutiveFrobFun x = (consecutiveQuotFrob (x 0) (x 1) : ℂ) := by
  rfl

/-- The parameter domain `𝒟_all` embedded in `Fin 2 → ℕ`. -/
def paramSetDAllFin : Set (Fin 2 → ℕ) :=
  {x : Fin 2 → ℕ | (x 0, x 1) ∈ paramSetDAll}

/-- Definitional unfolding of `paramSetDAllFin`. -/
theorem paramSetDAllFin_def :
    paramSetDAllFin = {x : Fin 2 → ℕ | (x 0, x 1) ∈ paramSetDAll} := by
  rfl

/-- Membership characterization for `paramSetDAllFin`. -/
@[simp]
theorem mem_paramSetDAllFin_iff {x : Fin 2 → ℕ} :
    x ∈ paramSetDAllFin ↔ (x 0, x 1) ∈ paramSetDAll := by
  rfl

/-- The parameter domain `𝒟_pp` embedded in `Fin 2 → ℕ`. -/
def paramSetDPPFin : Set (Fin 2 → ℕ) :=
  {x : Fin 2 → ℕ | (x 0, x 1) ∈ paramSetDPP}

/-- Definitional unfolding of `paramSetDPPFin`. -/
theorem paramSetDPPFin_def :
    paramSetDPPFin = {x : Fin 2 → ℕ | (x 0, x 1) ∈ paramSetDPP} := by
  rfl

/-- Membership characterization for `paramSetDPPFin`. -/
@[simp]
theorem mem_paramSetDPPFin_iff {x : Fin 2 → ℕ} :
    x ∈ paramSetDPPFin ↔ (x 0, x 1) ∈ paramSetDPP := by
  rfl

/-- **Global nonexistence on `𝒟_all` (`thm:global-all-a`, explicit witness form)**: for every
nonzero `F ∈ ℂ[X, T, Y]`, there exists `(a, p) ∈ 𝒟_all` with `F(a, p, G(a, p)) ≠ 0`. -/
theorem no_poly_relation_consecutive_all (F : MvPolynomial (Fin 3) ℂ) (hF : F ≠ 0) :
    ∃ a p : ℕ, (a, p) ∈ paramSetDAll ∧
      MvPolynomial.eval ![(a : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)] F ≠ 0 := by
  by_contra! hall
  obtain ⟨hfinC, hdeg_spec⟩ := specialization_three_var hF
  have hfinN : {p : ℕ | specCoord (1 : Fin 3) (p : ℂ) F = 0}.Finite :=
    hfinC.preimage Nat.cast_injective.injOn
  obtain ⟨M, hM⟩ := hfinN.bddAbove
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max M (2 * degLast F + 1) + 1)
  have hp_gt_M : M < p := by omega
  let Fp : MvPolynomial (Fin 2) ℂ := specCoord (1 : Fin 3) (p : ℂ) F
  have hFp_ne : Fp ≠ 0 := by
    intro h0
    have hp_mem : p ∈ {q : ℕ | specCoord (1 : Fin 3) (q : ℂ) F = 0} := h0
    exact (not_le_of_gt hp_gt_M) (hM hp_mem)
  have hFp_van : ∀ a : ℕ, p < a →
      MvPolynomial.eval ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] Fp = 0 := by
    intro a ha
    dsimp only [Fp]
    rw [eval_specCoord]
    have hvec : Fin.insertNth (1 : Fin 3) (p : ℂ) ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] =
        ![(a : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)] := by
      ext j
      fin_cases j <;> rfl
    rw [hvec]
    exact hall a p (mem_paramSetDAll_iff.mpr ⟨hp_prime, ha⟩)
  have hlo : (p + 1) / 2 ≤ degLast Fp := (cor_unbounded_fixed_p hp_prime hFp_ne hFp_van).1
  have hhi : degLast Fp ≤ degLast F := hdeg_spec (p : ℂ)
  omega

/-- **Global nonexistence on `𝒟_all` (`thm:global-all-a`)**: `consecutiveFrobFun` satisfies no
nonzero polynomial relation on `paramSetDAllFin`. -/
theorem not_hasPolyRelation_consecutive_all :
    ¬ HasPolyRelation paramSetDAllFin consecutiveFrobFun := by
  rw [hasPolyRelation_iff]
  rintro ⟨F, hF, hall⟩
  obtain ⟨a, p, hmem, hne⟩ := no_poly_relation_consecutive_all F hF
  apply hne
  let x : Fin 2 → ℕ := ![a, p]
  have hx : x ∈ paramSetDAllFin := hmem
  have hval := hall x hx
  have hvec : Fin.snoc (fun i ↦ (x i : ℂ)) (consecutiveFrobFun x) =
      ![(a : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)] := by
    rw [consecutiveFrobFun_apply]
    ext j
    fin_cases j <;> rfl
  rwa [hvec] at hval

/-- **Zariski density on `𝒟_all` (`cor:zariski-all-a`)**: the graph
`Γ_all = {(a, p, G(a, p)) : (a, p) ∈ 𝒟_all}` is Zariski dense in `ℂ^3`. -/
theorem dense_affineZariski_consecutiveGraph_all :
    @Dense (Fin 3 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3))
      (graphSet paramSetDAllFin consecutiveFrobFun) :=
  (dense_affineZariski_graphSet_iff paramSetDAllFin consecutiveFrobFun).mpr
    not_hasPolyRelation_consecutive_all

/-- **Global nonexistence on `𝒟_pp` (`thm:global-prime-prime`, explicit witness form)**: for every
nonzero `F ∈ ℂ[X, T, Y]`, there exists `(a, p) ∈ 𝒟_pp` with `F(a, p, G(a, p)) ≠ 0`. -/
theorem no_poly_relation_consecutive_pp (F : MvPolynomial (Fin 3) ℂ) (hF : F ≠ 0) :
    ∃ a p : ℕ, (a, p) ∈ paramSetDPP ∧
      MvPolynomial.eval ![(a : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)] F ≠ 0 := by
  by_contra! hall
  obtain ⟨hfinC, hdeg_spec⟩ := specialization_three_var hF
  have hfinN : {p : ℕ | specCoord (1 : Fin 3) (p : ℂ) F = 0}.Finite :=
    hfinC.preimage Nat.cast_injective.injOn
  obtain ⟨M, hM⟩ := hfinN.bddAbove
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max M (2 * degLast F + 3) + 1)
  have hp_gt_M : M < p := by omega
  have hp2 : 2 < p := by omega
  let Fp : MvPolynomial (Fin 2) ℂ := specCoord (1 : Fin 3) (p : ℂ) F
  have hFp_ne : Fp ≠ 0 := by
    intro h0
    have hp_mem : p ∈ {q : ℕ | specCoord (1 : Fin 3) (q : ℂ) F = 0} := h0
    exact (not_le_of_gt hp_gt_M) (hM hp_mem)
  have hFp_van : ∀ a : ℕ, Nat.Prime a → p < a →
      MvPolynomial.eval ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] Fp = 0 := by
    intro a ha_prime ha
    dsimp only [Fp]
    rw [eval_specCoord]
    have hvec : Fin.insertNth (1 : Fin 3) (p : ℂ) ![(a : ℂ), (consecutiveQuotFrob a p : ℂ)] =
        ![(a : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)] := by
      ext j
      fin_cases j <;> rfl
    rw [hvec]
    exact hall a p (mem_paramSetDPP_iff.mpr ⟨ha_prime, hp_prime, hp2, ha⟩)
  have hlo : (p - 1) / 2 ≤ degLast Fp := (thm_fixed_p_prime_a hp_prime hp2 hFp_ne hFp_van).2
  have hhi : degLast Fp ≤ degLast F := hdeg_spec (p : ℂ)
  omega

/-- **Global nonexistence on `𝒟_pp` (`thm:global-prime-prime`)**: `consecutiveFrobFun` satisfies
no nonzero polynomial relation on `paramSetDPPFin`. -/
theorem not_hasPolyRelation_consecutive_pp :
    ¬ HasPolyRelation paramSetDPPFin consecutiveFrobFun := by
  rw [hasPolyRelation_iff]
  rintro ⟨F, hF, hall⟩
  obtain ⟨a, p, hmem, hne⟩ := no_poly_relation_consecutive_pp F hF
  apply hne
  let x : Fin 2 → ℕ := ![a, p]
  have hx : x ∈ paramSetDPPFin := hmem
  have hval := hall x hx
  have hvec : Fin.snoc (fun i ↦ (x i : ℂ)) (consecutiveFrobFun x) =
      ![(a : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)] := by
    rw [consecutiveFrobFun_apply]
    ext j
    fin_cases j <;> rfl
  rwa [hvec] at hval

/-- **Zariski density on `𝒟_pp` (`cor:zariski-prime-prime`)**: the graph
`Γ_pp = {(a, p, G(a, p)) : (a, p) ∈ 𝒟_pp}` is Zariski dense in `ℂ^3`. -/
theorem dense_affineZariski_consecutiveGraph_pp :
    @Dense (Fin 3 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3))
      (graphSet paramSetDPPFin consecutiveFrobFun) :=
  (dense_affineZariski_graphSet_iff paramSetDPPFin consecutiveFrobFun).mpr
    not_hasPolyRelation_consecutive_pp

/-- **Introduction reduced nonexistence theorem (`thm:intro-reduced`)**: no nonzero polynomial
`F ∈ ℂ[X_1, X_2, X_3]` vanishes on `(a, p, G(a, p))` over `𝒟_all`, nor even over `𝒟_pp`. -/
theorem thm_intro_reduced :
    ¬ HasPolyRelation paramSetDAllFin consecutiveFrobFun ∧
      ¬ HasPolyRelation paramSetDPPFin consecutiveFrobFun :=
  ⟨not_hasPolyRelation_consecutive_all, not_hasPolyRelation_consecutive_pp⟩

/-- The lifted four-variable graph
`Γ̃_pp := {(a, a + 1, p, G(a, p)) : (a, p) ∈ 𝒟_pp} ⊆ ℂ^4` (`thm:four-variable-ideal`). -/
def liftedGraphPP : Set (Fin 4 → ℂ) :=
  {v : Fin 4 → ℂ | ∃ a p : ℕ, (a, p) ∈ paramSetDPP ∧
    v = ![(a : ℂ), ((a + 1 : ℕ) : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)]}

/-- Definitional unfolding of `liftedGraphPP`. -/
theorem liftedGraphPP_def :
    liftedGraphPP =
      {v : Fin 4 → ℂ | ∃ a p : ℕ, (a, p) ∈ paramSetDPP ∧
        v = ![(a : ℂ), ((a + 1 : ℕ) : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)]} := by
  rfl

/-- Membership characterization for `liftedGraphPP`. -/
@[simp]
theorem mem_liftedGraphPP_iff {v : Fin 4 → ℂ} :
    v ∈ liftedGraphPP ↔ ∃ a p : ℕ, (a, p) ∈ paramSetDPP ∧
      v = ![(a : ℂ), ((a + 1 : ℕ) : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)] :=
  Iff.rfl

private lemma eval_restrict_hyperplane (a p y : ℂ) (P : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.eval ![a, p, y]
      (MvPolynomial.aeval
        (![MvPolynomial.X 0, MvPolynomial.X 0 + 1, MvPolynomial.X 1, MvPolynomial.X 2] :
          Fin 4 → MvPolynomial (Fin 3) ℂ) P) =
      MvPolynomial.eval ![a, a + 1, p, y] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
  | mul_X p₁ k hp₁ =>
    simp only [map_mul, hp₁, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases k <;> simp

/-- **Four-variable vanishing ideal (`thm:four-variable-ideal`, ideal equality)**:
`I(Γ̃_pp) = (X_2 - X_1 - 1)` in `ℂ[X_1, X_2, T, Y]`. -/
theorem vanishingIdeal_liftedGraphPP :
    MvPolynomial.vanishingIdeal ℂ liftedGraphPP =
      Ideal.span ({MvPolynomial.X 1 - MvPolynomial.X 0 - 1} : Set (MvPolynomial (Fin 4) ℂ)) := by
  apply le_antisymm
  · intro H hH
    rw [mem_ideal_span_X_one_sub_X_zero_sub_one_iff]
    let Hhat : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.aeval
        (![MvPolynomial.X 0, MvPolynomial.X 0 + 1, MvPolynomial.X 1, MvPolynomial.X 2] :
          Fin 4 → MvPolynomial (Fin 3) ℂ) H
    by_contra hHhat_ne
    obtain ⟨a, p, hmem, hne⟩ := no_poly_relation_consecutive_pp Hhat hHhat_ne
    apply hne
    have hpt : ![(a : ℂ), ((a + 1 : ℕ) : ℂ), (p : ℂ), (consecutiveQuotFrob a p : ℂ)] ∈
        liftedGraphPP :=
      ⟨a, p, hmem, rfl⟩
    have hvan := hH _ hpt
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] at hvan
    have hev := eval_restrict_hyperplane (a : ℂ) (p : ℂ) (consecutiveQuotFrob a p : ℂ) H
    simpa [Hhat, Nat.cast_add, Nat.cast_one, hev] using hvan
  · rw [Ideal.span_le]
    rintro H rfl
    intro v hv
    rcases hv with ⟨a, p, _, rfl⟩
    simp only [map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_add, Nat.cast_one]
    ring

/-- **Four-variable Zariski closure (`thm:four-variable-ideal`, closure equality)**: the Zariski
closure of `Γ̃_pp` in `ℂ^4` is the hyperplane `V(X_2 - X_1 - 1) = {v : v 1 - v 0 - 1 = 0}`. -/
theorem zariskiClosure_liftedGraphPP :
    MvPolynomial.zariskiClosure ℂ liftedGraphPP =
      MvPolynomial.zeroLocus ℂ
        (Ideal.span ({MvPolynomial.X 1 - MvPolynomial.X 0 - 1} : Set (MvPolynomial (Fin 4) ℂ))) ∧
    @closure (Fin 4 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 4)) liftedGraphPP =
      {v : Fin 4 → ℂ | v 1 - v 0 - 1 = 0} := by
  have hcl : MvPolynomial.zariskiClosure ℂ liftedGraphPP =
      MvPolynomial.zeroLocus ℂ
        (Ideal.span ({MvPolynomial.X 1 - MvPolynomial.X 0 - 1} :
          Set (MvPolynomial (Fin 4) ℂ))) := by
    rw [MvPolynomial.zariskiClosure_apply, vanishingIdeal_liftedGraphPP]
  have hzero : MvPolynomial.zeroLocus ℂ
      (Ideal.span ({MvPolynomial.X 1 - MvPolynomial.X 0 - 1} :
        Set (MvPolynomial (Fin 4) ℂ))) =
      {v : Fin 4 → ℂ | v 1 - v 0 - 1 = 0} := by
    ext v
    change (∀ p ∈ Ideal.span ({MvPolynomial.X 1 - MvPolynomial.X 0 - 1} :
        Set (MvPolynomial (Fin 4) ℂ)), MvPolynomial.aeval v p = 0) ↔
      v 1 - v 0 - 1 = 0
    constructor
    · intro hv
      have h1 := hv (MvPolynomial.X 1 - MvPolynomial.X 0 - 1) (Ideal.subset_span rfl)
      simpa [map_sub, map_one, MvPolynomial.aeval_X] using h1
    · intro hv p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp [map_mul, map_sub, map_one, MvPolynomial.aeval_X, hv]
  refine ⟨hcl, ?_⟩
  rw [AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure, hcl, hzero]

/-- **No finite polynomial description on `𝒟_pp` (`cor:no-finite-poly-reduced`, part 1)**. -/
theorem not_hasFinitePolyDescription_consecutive_pp :
    ¬ HasFinitePolyDescription paramSetDPPFin consecutiveFrobFun :=
  fun h ↦ not_hasPolyRelation_consecutive_pp (hasPolyRelation_of_hasFinitePolyDescription h)

/-- **No finite polynomial description on `𝒟_all` (`cor:no-finite-poly-reduced`, part 2)**. -/
theorem not_hasFinitePolyDescription_consecutive_all :
    ¬ HasFinitePolyDescription paramSetDAllFin consecutiveFrobFun :=
  fun h ↦ not_hasPolyRelation_consecutive_all (hasPolyRelation_of_hasFinitePolyDescription h)

/-- **No finite polynomial description on `a > p ≥ 2` (`cor:no-finite-poly-reduced`, part 3)**. -/
theorem not_hasFinitePolyDescription_consecutive_full :
    ¬ HasFinitePolyDescription {x : Fin 2 → ℕ | 2 ≤ x 1 ∧ x 1 < x 0} consecutiveFrobFun := by
  intro h
  apply not_hasFinitePolyDescription_consecutive_pp
  rw [hasFinitePolyDescription_iff] at h ⊢
  rcases h with ⟨m, f, hf⟩
  refine ⟨m, f, fun x hx ↦ hf x ?_⟩
  rw [mem_paramSetDPPFin_iff, mem_paramSetDPP_iff] at hx
  exact ⟨by omega, hx.2.2.2⟩

/-- **No finite rational description on `𝒟_pp` (`cor:no-finite-rational`)**. -/
theorem not_hasFiniteRationalDescription_consecutive_pp :
    ¬ HasFiniteRationalDescription paramSetDPPFin consecutiveFrobFun :=
  fun h ↦ not_hasPolyRelation_consecutive_pp (hasPolyRelation_of_hasFiniteRationalDescription h)

/-- **No finite rational description on `a > p ≥ 2` (`Corollary-II-PP`, rational full-domain
part)**. -/
theorem not_hasFiniteRationalDescription_consecutive_full :
    ¬ HasFiniteRationalDescription {x : Fin 2 → ℕ | 2 ≤ x 1 ∧ x 1 < x 0} consecutiveFrobFun := by
  intro h
  apply not_hasFiniteRationalDescription_consecutive_pp
  rw [hasFiniteRationalDescription_iff] at h ⊢
  rcases h with ⟨m, R, hR⟩
  refine ⟨m, R, fun x hx ↦ hR x ?_⟩
  rw [mem_paramSetDPPFin_iff, mem_paramSetDPP_iff] at hx
  exact ⟨by omega, hx.2.2.2⟩

/-- **Introduction reduced corollary (`Corollary-II-PP`)**: neither finite polynomial descriptions
nor finite rational descriptions exist for `G(a, p)` on `𝒟_pp`, nor on all integer pairs
`a > p ≥ 2`. -/
theorem cor_intro_reduced_pp :
    ¬ HasFinitePolyDescription paramSetDPPFin consecutiveFrobFun ∧
    ¬ HasFiniteRationalDescription paramSetDPPFin consecutiveFrobFun ∧
    ¬ HasFinitePolyDescription {x : Fin 2 → ℕ | 2 ≤ x 1 ∧ x 1 < x 0} consecutiveFrobFun ∧
    ¬ HasFiniteRationalDescription {x : Fin 2 → ℕ | 2 ≤ x 1 ∧ x 1 < x 0} consecutiveFrobFun :=
  ⟨not_hasFinitePolyDescription_consecutive_pp,
   not_hasFiniteRationalDescription_consecutive_pp,
   not_hasFinitePolyDescription_consecutive_full,
   not_hasFiniteRationalDescription_consecutive_full⟩

end GlobalNonexistenceAndFourVarIdeal

end Papers.arxiv_2607_23076
