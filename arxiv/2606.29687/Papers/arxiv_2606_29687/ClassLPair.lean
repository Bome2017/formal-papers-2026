module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.BernsteinLax
public import PaperLib.GroupTheory.ArithmeticHypergeometric.Defs

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.LinearCombination

/-!
# Class-$L$ $\mathrm{SU}(2)$ Polynomial Pairs and Conjugate-Reciprocal Operations

This module defines class-$L$ $\mathrm{SU}(2)$ polynomial pairs $(R, T)$ arising from the QSP
Laurent parametrization of the lifted per-mode QAOA propagator, using canonical
`Polynomial.conjReverse` (`PaperLib.Analysis.Polynomial.BernsteinLax`) and
`Polynomial.IsSignReciprocal` (`PaperLib.GroupTheory.ArithmeticHypergeometric.Defs`), together
with unit-circle and field-inversion helpers.

## Main declarations

- `Papers.«arxiv-2606.29687».IsClassLPair`: class-$L$ $\mathrm{SU}(2)$ polynomial pair $(R, T)$
  with $R$ $(L, 1)$-sign-reciprocal (palindromic), $T$ $(L, -1)$-sign-reciprocal (antipalindromic),
  and $\|R(w)\|^2 + \|T(w)\|^2 = 1$ on $\|w\| = 1$.
- `Papers.«arxiv-2606.29687».IsClassLPair.eval_inv_R`,
  `Papers.«arxiv-2606.29687».IsClassLPair.eval_inv_T`: Laurent inversion symmetries of $R$ and $T$.
- `Papers.«arxiv-2606.29687».unitCircle_infinite`,
  `Papers.«arxiv-2606.29687».eq_of_eq_on_unit_circle`: unit-circle polynomial identity
  principle.
- `Papers.«arxiv-2606.29687».isSignReciprocal_mul_eval_inv`,
  `Papers.«arxiv-2606.29687».isSignReciprocal_of_infinite_eval_inv`,
  `Papers.«arxiv-2606.29687».isSignReciprocal_conjReverse`: field-inversion and
  conjugate-reciprocal preservation lemmas for `Polynomial.IsSignReciprocal`.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{sec:qsp}`, `\label{eq:classL}`: `IsClassLPair`, `IsClassLPair.eval_inv_R`,
    `IsClassLPair.eval_inv_T`.

-/

public section

namespace Papers.arxiv_2606_29687

open Polynomial
open scoped BigOperators ComplexConjugate

/-- Upper bound `natDegree ≤ L` for `Polynomial.conjReverse L P`. -/
lemma natDegree_conjReverse_le (L : ℕ) (P : ℂ[X]) : (P.conjReverse L).natDegree ≤ L :=
  natDegree_le_iff_degree_le.mpr (degree_conjReverse_le L P)

/-- Vanishing of coefficients strictly above formal degree `L` for sign-reciprocal polynomials. -/
lemma coeff_gt_eq_zero_of_isSignReciprocal {R : Type*} [Semiring R] {L : ℕ} {ε : R}
    {P : R[X]} (hP : P.IsSignReciprocal L ε) {j : ℕ} (hj : j > L) : P.coeff j = 0 :=
  (isSignReciprocal_iff_coeff.mp hP).1 j hj

/-- Functional equation $w^L P(w^{-1}) = \varepsilon P(w)$ over any field for a sign-reciprocal
polynomial. -/
lemma isSignReciprocal_mul_eval_inv {K : Type*} [Field K] {L : ℕ} {ε : K} {P : K[X]}
    (hP : P.IsSignReciprocal L ε) {w : K} (hw : w ≠ 0) :
    w ^ L * P.eval w⁻¹ = ε * P.eval w := by
  let : Invertible w⁻¹ := ⟨w, mul_inv_cancel₀ hw, inv_mul_cancel₀ hw⟩
  have hr := eval₂_reflect_mul_pow (RingHom.id K) w⁻¹ L P hP.natDegree_le
  have hinv : (⅟(w⁻¹) : K) = w := rfl
  rw [hinv, eval₂_id, eval₂_id, hP.reflect_eq, eval_mul, eval_C] at hr
  have hmul : (ε * P.eval w) * (w⁻¹) ^ L * w ^ L = P.eval w⁻¹ * w ^ L :=
    congrArg (· * w ^ L) hr
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hw, one_pow, mul_one, mul_comm (P.eval w⁻¹)] at hmul
  exact hmul.symm

/-- The unit circle $\{w \in \mathbb{C} \mid \|w\| = 1\}$ is infinite. -/
lemma unitCircle_infinite : Set.Infinite {w : ℂ | ‖w‖ = 1} := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  let s : Set ℝ := Set.Ioo 0 1
  have hs : s.Infinite := Set.Ioo_infinite zero_lt_one
  have hinj : Set.InjOn f s := by
    intro t₁ ht₁ t₂ ht₂ h
    have hcos : Real.cos t₁ = Real.cos t₂ := by
      simpa [f, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact Real.injOn_cos ⟨ht₁.1.le, ht₁.2.le.trans hpi⟩ ⟨ht₂.1.le, ht₂.2.le.trans hpi⟩ hcos
  refine (hs.image hinj).mono ?_
  rintro _ ⟨t, _, rfl⟩
  exact Complex.norm_exp_ofReal_mul_I t

/-- Two complex polynomials agreeing pointwise on the unit circle are equal. -/
lemma eq_of_eq_on_unit_circle {P Q : ℂ[X]}
    (h : ∀ w : ℂ, ‖w‖ = 1 → P.eval w = Q.eval w) : P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q (unitCircle_infinite.mono fun w hw ↦ h w hw)

/-- Characterization of `Polynomial.IsSignReciprocal` from degree bound and functional equation on
an infinite set of nonzero points. -/
lemma isSignReciprocal_of_infinite_eval_inv {K : Type*} [Field K] {L : ℕ} {ε : K}
    {P : K[X]} (hdeg : P.natDegree ≤ L) {S : Set K} (hS : S.Infinite)
    (hzero : ∀ w ∈ S, w ≠ 0) (heq : ∀ w ∈ S, w ^ L * P.eval w⁻¹ = ε * P.eval w) :
    P.IsSignReciprocal L ε := by
  refine isSignReciprocal_iff.mpr
    ⟨natDegree_le_iff_degree_le.mp hdeg, eq_of_infinite_eval_eq _ _ (hS.mono fun w hw ↦ ?_)⟩
  have hw0 : w ≠ 0 := hzero w hw
  let : Invertible w⁻¹ := ⟨w, mul_inv_cancel₀ hw0, inv_mul_cancel₀ hw0⟩
  have hr := eval₂_reflect_mul_pow (RingHom.id K) w⁻¹ L P hdeg
  have hinv : (⅟(w⁻¹) : K) = w := rfl
  rw [hinv, eval₂_id, eval₂_id] at hr
  have hmul : (P.reflect L).eval w * (w⁻¹) ^ L * w ^ L = P.eval w⁻¹ * w ^ L :=
    congrArg (· * w ^ L) hr
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hw0, one_pow, mul_one, mul_comm (P.eval w⁻¹)] at hmul
  simpa [eval_mul, eval_C] using hmul.trans (heq w hw)

/-- Characterization of `Polynomial.IsSignReciprocal` over an infinite field outside a finite
exclusion set. -/
lemma isSignReciprocal_of_cofinite_eval_inv {K : Type*} [Field K] [Infinite K]
    {L : ℕ} {ε : K} {P : K[X]} (hdeg : P.natDegree ≤ L) (S : Finset K)
    (heq : ∀ w : K, w ∉ S → w ≠ 0 → w ^ L * P.eval w⁻¹ = ε * P.eval w) :
    P.IsSignReciprocal L ε :=
  isSignReciprocal_of_infinite_eval_inv hdeg
    (Set.infinite_univ.sdiff ((Set.finite_singleton (0 : K)).union S.finite_toSet))
    (fun _ hw h0 ↦ hw.2 (Or.inl h0))
    (fun w hw ↦ heq w (fun hm ↦ hw.2 (Or.inr hm)) (fun h0 ↦ hw.2 (Or.inl h0)))

/-- Degree-$L$ conjugate-reciprocal preserves $(L, \varepsilon)$-sign-reciprocity for real
$\varepsilon = \overline{\varepsilon}$. -/
lemma isSignReciprocal_conjReverse {L : ℕ} {ε : ℂ} {P : ℂ[X]} (hε : star ε = ε)
    (hP : P.IsSignReciprocal L ε) :
    (P.conjReverse L).IsSignReciprocal L ε := by
  rw [isSignReciprocal_iff_coeff]
  refine ⟨fun _ hk ↦ coeff_conjReverse_eq_zero_of_gt hk, fun i hi ↦ ?_⟩
  have hsub : L - i ≤ L := Nat.sub_le L i
  simp only [coeff_conjReverse, hsub, ↓reduceIte, hi, Nat.sub_sub_self hi]
  have h := hP.coeff_sub hsub
  rw [Nat.sub_sub_self hi] at h
  rw [h, map_mul, show (starRingEnd ℂ) ε = ε from hε]

/-- A class-$L$ $\mathrm{SU}(2)$ polynomial pair $(R, T)$ consists of an $(L, 1)$-sign-reciprocal
(palindromic) polynomial $R$, an $(L, -1)$-sign-reciprocal (antipalindromic) polynomial $T$, and the
unit-circle normalization $\|R(w)\|^2 + \|T(w)\|^2 = 1$ for all $\|w\| = 1$. -/
structure IsClassLPair (L : ℕ) (R T : ℂ[X]) : Prop where
  /-- $R$ is $(L, 1)$-sign-reciprocal (palindromic of formal degree $L$). -/
  palindromic_R : R.IsSignReciprocal L 1
  /-- $T$ is $(L, -1)$-sign-reciprocal (antipalindromic of formal degree $L$). -/
  antipalindromic_T : T.IsSignReciprocal L (-1)
  /-- Unitarity on the unit circle: $\|R(w)\|^2 + \|T(w)\|^2 = 1$ for $\|w\| = 1$. -/
  unit_circle : ∀ w : ℂ, ‖w‖ = 1 → ‖R.eval w‖ ^ 2 + ‖T.eval w‖ ^ 2 = 1

/-- Functional equation $w^L R(w^{-1}) = R(w)$ for the first component of a class-$L$ pair. -/
lemma IsClassLPair.eval_inv_R {L : ℕ} {R T : ℂ[X]} (h : IsClassLPair L R T)
    {w : ℂ} (hw : w ≠ 0) :
    w ^ L * R.eval w⁻¹ = R.eval w := by
  simpa using isSignReciprocal_mul_eval_inv h.palindromic_R hw

/-- Functional equation $w^L T(w^{-1}) = -T(w)$ for the second component of a class-$L$ pair. -/
lemma IsClassLPair.eval_inv_T {L : ℕ} {R T : ℂ[X]} (h : IsClassLPair L R T)
    {w : ℂ} (hw : w ≠ 0) :
    w ^ L * T.eval w⁻¹ = -T.eval w := by
  simpa using isSignReciprocal_mul_eval_inv h.antipalindromic_T hw

end Papers.arxiv_2606_29687
