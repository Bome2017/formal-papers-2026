module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang and Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2605_29311.LinearizedBasis

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-!
# Concrete Finite-Field Linearized Curves and Discrepancy Witnesses

This module constructs $\mathbb{F}_8 = \mathbb{F}_2[X] / (X^3 + X + 1)$ (`GF8`) and four concrete
linearized function fields instantiating `IsLinearizedEquation` from `arXiv:2605.29311`:
`Example56` (genus $12$ over $\mathbb{F}_8$), `Example52AlgClosure` and `Example52GF8` (genus $14$
over $\overline{\mathbb{F}}_8$ and $\mathbb{F}_8$), `Cor43Counterexample` (genus $2$ over
$\mathbb{F}_2$), and `Prop53Counterexample` (genus $1$ over $\mathbb{F}_3$).

## Main declarations

- `Papers.«arxiv-2605.29311».irreducible_cubic_zmod2`, `GF8`, `card_gf8`, `enatCard_gf8`,
  `gf8Alpha`, `gf8CubicPoly`, `cubic_factorization_gf8`, `irreducible_quad_gf8`,
  `quartic_factorization_gf8`, `splits_quartic_gf8`, `splits_octic_gf8`, `eval_gf8Alpha_trace16`,
  `not_splits_trace16_gf8`.
- `Papers.«arxiv-2605.29311».Example56`, `Example52`, `Example52AlgClosure`, `Example52GF8`,
  `Cor43Counterexample`, `Prop53Counterexample`.

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- `\label{section5}` (`main_4_.tex:821–832, 844, 901–920`): `GF8`, `eval_gf8Alpha_trace16`,
  `not_splits_trace16_gf8`, `Example56`, `Example52`, `Example52AlgClosure`, `Example52GF8`,
  `Prop53Counterexample`.
- `\label{Gamma_some_equal}` (`main_4_.tex:573–579`): `Cor43Counterexample`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2605_29311

open TauCeti
open _root_.Polynomial AlgebraicGeometry

/-! ### 1. Concrete Finite Field `GF8` and Linearized Polynomials -/

private lemma irreducible_X_add_one {K : Type*} [Field K] : Irreducible (X + 1 : K[X]) := by
  simpa using irreducible_X_sub_C (-1 : K)
private lemma natDegree_X_add_one {R : Type*} [Semiring R] [Nontrivial R] :
    (X + 1 : R[X]).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
private lemma monic_X_sq_add_X_add_one {R : Type*} [Semiring R] :
    (X ^ 2 + X + 1 : R[X]).Monic := by
  nontriviality R; rw [add_assoc]
  exact (monic_X_pow 2).add_of_left ((degree_add_le X 1).trans_lt
    (max_lt (by rw [degree_X, degree_X_pow]; decide)
      (degree_one_le.trans_lt (by rw [degree_X_pow]; decide))))
private lemma natDegree_X_sq_add_X {R : Type*} [Semiring R] [Nontrivial R] :
    (X ^ 2 + X : R[X]).natDegree = 2 := by compute_degree!
private lemma natDegree_X_sq_add_X_add_one {R : Type*} [Semiring R] [Nontrivial R] :
    (X ^ 2 + X + 1 : R[X]).natDegree = 2 := by simp [natDegree_X_sq_add_X]
private lemma natDegree_cubic_zmod2 : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 3
  · rw [natDegree_X_pow, natDegree_X_add_one]; decide
private lemma two_eq_zero_char2 {R : Type*} [NonAssocSemiring R] [CharP R 2] : (2 : R) = 0 := by
  simpa using (CharP.cast_eq_zero R 2 : ((2 : ℕ) : R) = 0)
private lemma add_self_char2 {R : Type*} [CommRing R] [CharP R 2] (a : R) : a + a = 0 := by
  have h2 : (2 : R) = 0 := two_eq_zero_char2; linear_combination a * h2
private lemma neg_eq_self_char2 {R : Type*} [CommRing R] [CharP R 2] (a : R) : -a = a := by
  have h2 : (2 : R) = 0 := two_eq_zero_char2; linear_combination -a * h2

/-- The cubic polynomial `X ^ 3 + X + 1` is irreducible over `ZMod 2`. -/
theorem irreducible_cubic_zmod2 : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_cubic_zmod2]; decide)
    fun x ↦ ?_
  rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one]; fin_cases x <;> decide
/-- Typeclass witness of `irreducible_cubic_zmod2`, endowing `GF8` with its `Field` structure. -/
scoped instance instFactIrreducibleCubicZMod2 : Fact (Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X])) :=
  ⟨irreducible_cubic_zmod2⟩
/-- Concrete model of the finite field `𝔽₈ = 𝔽₂[X] / (X ^ 3 + X + 1)`. -/
abbrev GF8 : Type := AdjoinRoot (X ^ 3 + X + 1 : (ZMod 2)[X])
/-- `GF8` has characteristic `2`. -/
scoped instance instCharPGF8 : CharP GF8 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) GF8).injective 2
/-- Finite-type instance on `GF8` induced by its degree-`3` power basis over `ZMod 2`. -/
scoped instance instFintypeGF8 : Fintype GF8 :=
  let pb := AdjoinRoot.powerBasis irreducible_cubic_zmod2.ne_zero
  Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm.toEquiv
/-- `GF8` has `8` elements. -/
theorem card_gf8 : Fintype.card GF8 = 8 := by
  let pb := AdjoinRoot.powerBasis irreducible_cubic_zmod2.ne_zero
  have hdim : pb.dim = 3 := (AdjoinRoot.powerBasis_dim _).trans natDegree_cubic_zmod2
  exact (Fintype.card_congr pb.basis.equivFun.toEquiv).trans (by simp [ZMod.card 2, hdim])
/-- `ENat.card GF8` is `8`. -/
theorem enatCard_gf8 : ENat.card GF8 = 8 := by rw [ENat.card_eq_coe_fintype_card, card_gf8]; rfl
/-- Every element of `GF8` satisfies `x ^ 8 = x`. -/
theorem gf8_pow_eight (x : GF8) : x ^ 8 = x := by simpa [card_gf8] using FiniteField.pow_card x

/-- Distinguished root `α` of `X ^ 3 + X + 1` generating `GF8` over `ZMod 2`. -/
def gf8Alpha : GF8 := AdjoinRoot.root (X ^ 3 + X + 1 : (ZMod 2)[X])
/-- Unfolding of `gf8Alpha`. -/
theorem gf8Alpha_def : gf8Alpha = AdjoinRoot.root (X ^ 3 + X + 1 : (ZMod 2)[X]) := rfl
/-- Defining cubic relation `gf8Alpha ^ 3 = gf8Alpha + 1` in `GF8`. -/
theorem gf8Alpha_pow_three : gf8Alpha ^ 3 = gf8Alpha + 1 := by
  have hroot := AdjoinRoot.eval₂_root (X ^ 3 + X + 1 : (ZMod 2)[X])
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, ← gf8Alpha_def] at hroot
  have h2 : (2 : GF8) = 0 := two_eq_zero_char2; linear_combination hroot - (gf8Alpha + 1) * h2
private lemma gf8Alpha_pow_four : gf8Alpha ^ 4 = gf8Alpha ^ 2 + gf8Alpha := by
  calc gf8Alpha ^ 4 = gf8Alpha * gf8Alpha ^ 3 := by ring
    _ = gf8Alpha ^ 2 + gf8Alpha := by rw [gf8Alpha_pow_three]; ring
private lemma gf8Alpha_ne_zero : gf8Alpha ≠ 0 := fun h0 ↦ by
  have h := gf8Alpha_pow_three; rw [h0] at h; norm_num at h
private lemma gf8Alpha_ne_sq : gf8Alpha ≠ gf8Alpha ^ 2 := fun h ↦ by
  have h3 : gf8Alpha ^ 3 = gf8Alpha := by
    calc gf8Alpha ^ 3 = gf8Alpha * gf8Alpha ^ 2 := by ring
      _ = gf8Alpha := by rw [← h, ← sq, ← h]
  exact one_ne_zero (α := GF8) (by linear_combination gf8Alpha_pow_three.symm.trans h3)
private lemma gf8Alpha_ne_pow_four : gf8Alpha ≠ gf8Alpha ^ 4 := fun h ↦ by
  rw [gf8Alpha_pow_four] at h
  exact gf8Alpha_ne_zero (mul_self_eq_zero.mp (by linear_combination -h))
private lemma gf8Alpha_sq_ne_pow_four : gf8Alpha ^ 2 ≠ gf8Alpha ^ 4 := fun h ↦ by
  rw [gf8Alpha_pow_four] at h; exact gf8Alpha_ne_zero (by linear_combination -h)

/-- Complete linear factorization of `X ^ 3 + X + 1` over `GF8`. -/
theorem cubic_factorization_gf8 : (X ^ 3 + X + 1 : GF8[X]) =
    (X - C gf8Alpha) * (X - C (gf8Alpha ^ 2)) * (X - C (gf8Alpha ^ 4)) := by
  have hα : (C gf8Alpha : GF8[X]) ^ 3 = C gf8Alpha + 1 := by
    rw [← map_pow, gf8Alpha_pow_three, map_add, map_one]
  have h2 : (2 : GF8[X]) = 0 := two_eq_zero_char2; rw [map_pow, map_pow]
  linear_combination
    (C gf8Alpha * X ^ 2 - (C gf8Alpha ^ 3 + C gf8Alpha ^ 2 + C gf8Alpha + 3) * X +
      (C gf8Alpha ^ 4 + C gf8Alpha ^ 2 + C gf8Alpha + 1)) * hα +
    ((C gf8Alpha ^ 2 + C gf8Alpha) * X ^ 2 - (C gf8Alpha ^ 2 + 2 * C gf8Alpha + 1) * X +
      (C gf8Alpha ^ 2 + C gf8Alpha + 1)) * h2

/-- The quadratic polynomial `X ^ 2 + X + 1` is irreducible over `GF8`. -/
theorem irreducible_quad_gf8 : Irreducible (X ^ 2 + X + 1 : GF8[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_X_sq_add_X_add_one]; decide) fun x hx ↦ ?_
  have hx0 : x ^ 2 + x + 1 = 0 := by simpa [IsRoot.def] using hx
  have hx3 : x ^ 3 = 1 := by linear_combination (x - 1) * hx0
  have hx2 : x ^ 2 = x := (calc x ^ 2 = (x ^ 3) ^ 2 * x ^ 2 := by rw [hx3]; ring
    _ = x ^ 8 := by ring).trans (gf8_pow_eight x)
  have h2 : (2 : GF8) = 0 := two_eq_zero_char2
  exact one_ne_zero (α := GF8) (by linear_combination hx0 - hx2 - x * h2)

/-- Explicit linear factorization of `X ^ 4 + X ^ 2 + X` over `GF8`. -/
theorem quartic_factorization_gf8 : (X ^ 4 + X ^ 2 + X : GF8[X]) =
    X * (X - C gf8Alpha) * (X - C (gf8Alpha ^ 2)) * (X - C (gf8Alpha + gf8Alpha ^ 2)) := by
  have h4 : gf8Alpha + gf8Alpha ^ 2 = gf8Alpha ^ 4 := by rw [gf8Alpha_pow_four, add_comm]
  calc (X ^ 4 + X ^ 2 + X : GF8[X]) = X * (X ^ 3 + X + 1) := by ring
    _ = X * (X - C gf8Alpha) * (X - C (gf8Alpha ^ 2)) * (X - C (gf8Alpha + gf8Alpha ^ 2)) := by
        rw [cubic_factorization_gf8, h4]; ring
/-- `X ^ 4 + X ^ 2 + X` splits completely over `GF8`. -/
theorem splits_quartic_gf8 : (X ^ 4 + X ^ 2 + X : GF8[X]).Splits := by
  rw [quartic_factorization_gf8]
  exact (((Splits.X).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
/-- `X ^ 8 + X` splits completely over `GF8`. -/
theorem splits_octic_gf8 : (X ^ 8 + X : GF8[X]).Splits := by
  have hsub : (X ^ 8 + X : GF8[X]) = X ^ Fintype.card GF8 - X := by
    rw [card_gf8, sub_eq_add_neg, neg_eq_self_char2]
  rw [hsub, splits_iff_card_roots, natDegree_X_pow_sub_X Fintype.one_lt_card,
    FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def, Finset.card_univ]
/-- `X ^ 8 + X` factors over all `8` elements of `GF8`. -/
theorem octic_eq_prod_gf8 : (X ^ 8 + X : GF8[X]) = ∏ a : GF8, (X - C a) := by
  have hsub : (X ^ 8 + X : GF8[X]) = X ^ Fintype.card GF8 - X := by
    rw [card_gf8, sub_eq_add_neg, neg_eq_self_char2]
  have hmon : (X ^ Fintype.card GF8 - X : GF8[X]).Monic :=
    (monic_X_pow _).sub_of_left (degree_X_le.trans_lt (by rw [degree_X_pow, card_gf8]; decide))
  have hprod := (hsub ▸ splits_octic_gf8).eq_prod_roots
  rw [hmon.leadingCoeff, map_one, one_mul, FiniteField.roots_X_pow_card_sub_X] at hprod
  exact hsub.trans hprod

/-- Evaluating `X ^ 8 + X ^ 4 + X ^ 2 + X` at `gf8Alpha` yields `gf8Alpha` (nonzero in `GF8`). -/
theorem eval_gf8Alpha_trace16 :
    (X ^ 8 + X ^ 4 + X ^ 2 + X : GF8[X]).eval gf8Alpha = gf8Alpha := by
  have h2 : (2 : GF8) = 0 := two_eq_zero_char2
  simp only [eval_add, eval_pow, eval_X, gf8_pow_eight, gf8Alpha_pow_four]
  linear_combination (gf8Alpha ^ 2 + gf8Alpha) * h2
/-- `X ^ 8 + X ^ 4 + X ^ 2 + X` does not split completely over `GF8`. -/
theorem not_splits_trace16_gf8 : ¬ (X ^ 8 + X ^ 4 + X ^ 2 + X : GF8[X]).Splits := fun hsp ↦ by
  set L : GF8[X] := X ^ 8 + X ^ 4 + X ^ 2 + X
  have hL : L.IsQLinearized 2 :=
    (((IsQLinearized.X_pow 2 3).add (IsQLinearized.X_pow 2 2)).add
      (IsQLinearized.X_pow 2 1)).add (IsQLinearized.X 2)
  have hdeg : L.natDegree = 2 ^ 3 := by dsimp only [L]; compute_degree!
  have hc1 : L.coeff 1 ≠ 0 := by simp [L]
  have hcard : Fintype.card (rootAddSubgroup L) = Fintype.card GF8 := by
    rw [card_rootAddSubgroup hL hdeg hc1 hsp, card_gf8]; rfl
  obtain ⟨y, hy⟩ :=
    ((Fintype.bijective_iff_injective_and_card (Subtype.val : rootAddSubgroup L → GF8)).mpr
      ⟨Subtype.val_injective, hcard⟩).2 gf8Alpha
  exact gf8Alpha_ne_zero <| eval_gf8Alpha_trace16.symm.trans <|
    (mem_rootAddSubgroup_iff hL (ne_zero_of_coeff_one_ne_zero hc1)).mp (hy ▸ y.2)

/-! ### Shared Denominator Factors of `X ^ 3 + X + 1` over `GF8`-Algebras -/

/-- Linear factors `X - α`, `X - α ^ 2`, `X - α ^ 4` of `X ^ 3 + X + 1` over a `GF8`-algebra `K`. -/
def gf8CubicPoly (K : Type*) [Field K] [Algebra GF8 K] : ℕ → K[X]
  | 1 => X - C (algebraMap GF8 K gf8Alpha)
  | 2 => X - C (algebraMap GF8 K (gf8Alpha ^ 2))
  | 3 => X - C (algebraMap GF8 K (gf8Alpha ^ 4))
  | _ => 1

section GF8CubicPolyAPI
private def gf8CubicRoot : ℕ → GF8 | 1 => gf8Alpha | 2 => gf8Alpha ^ 2 | _ => gf8Alpha ^ 4
private lemma gf8CubicPoly_eq_X_sub_C {K : Type*} [Field K] [Algebra GF8 K] {i : ℕ}
    (hi : i ∈ Finset.Icc 1 3) :
    gf8CubicPoly K i = X - C (algebraMap GF8 K (gf8CubicRoot i)) := by
  rw [Finset.mem_Icc] at hi; obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  exacts [rfl, rfl, rfl]
private lemma gf8CubicPoly_monic {K : Type*} [Field K] [Algebra GF8 K] {i : ℕ}
    (hi : i ∈ Finset.Icc 1 3) : (gf8CubicPoly K i).Monic := by
  rw [gf8CubicPoly_eq_X_sub_C hi]; exact monic_X_sub_C _
private lemma gf8CubicPoly_irreducible {K : Type*} [Field K] [Algebra GF8 K] {i : ℕ}
    (hi : i ∈ Finset.Icc 1 3) : Irreducible (gf8CubicPoly K i) := by
  rw [gf8CubicPoly_eq_X_sub_C hi]; exact irreducible_X_sub_C _
private lemma gf8CubicPoly_natDegree {K : Type*} [Field K] [Algebra GF8 K] {i : ℕ}
    (hi : i ∈ Finset.Icc 1 3) : (gf8CubicPoly K i).natDegree = 1 := by
  rw [gf8CubicPoly_eq_X_sub_C hi]; exact natDegree_X_sub_C _
private lemma gf8CubicPoly_placeDeg {K : Type*} [Field K] [Algebra GF8 K] {i : ℕ}
    (hi : i ≤ 3) : placeDeg (gf8CubicPoly K) i = 1 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rfl
  · rw [placeDeg_of_ne_zero _ hi0]; exact gf8CubicPoly_natDegree (Finset.mem_Icc.mpr ⟨by omega, hi⟩)
private lemma gf8CubicPoly_injOn {K : Type*} [Field K] [Algebra GF8 K] :
    Set.InjOn (gf8CubicPoly K) (Finset.Icc 1 3) := by
  intro i hi j hj hij
  have hc := congrArg (fun f : K[X] ↦ -f.coeff 0)
    ((gf8CubicPoly_eq_X_sub_C hi).symm.trans (hij.trans (gf8CubicPoly_eq_X_sub_C hj)))
  have hr : gf8CubicRoot i = gf8CubicRoot j := (algebraMap GF8 K).injective (by simpa using hc)
  rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    exacts [rfl, (gf8Alpha_ne_sq hr).elim, (gf8Alpha_ne_pow_four hr).elim]
  · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    exacts [(gf8Alpha_ne_sq hr.symm).elim, rfl, (gf8Alpha_sq_ne_pow_four hr).elim]
  · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    exacts [(gf8Alpha_ne_pow_four hr.symm).elim, (gf8Alpha_sq_ne_pow_four hr.symm).elim, rfl]
private lemma gf8CubicPoly_ne_X_and_X_add_one {K : Type*} [Field K] [Algebra GF8 K] {i : ℕ}
    (hi : i ∈ Finset.Icc 1 3) : gf8CubicPoly K i ≠ X ∧ gf8CubicPoly K i ≠ X + 1 := by
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF8 K).injective 2
  have heval : (X ^ 3 + X + 1 : GF8[X]).eval (gf8CubicRoot i) = 0 := by
    rw [cubic_factorization_gf8, eval_mul, eval_mul]; rw [Finset.mem_Icc] at hi
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp [gf8CubicRoot]
  have hr0 : gf8CubicRoot i ≠ 0 := fun h0 ↦ by rw [h0] at heval; simp at heval
  have hr1 : gf8CubicRoot i ≠ 1 := fun h1 ↦ one_ne_zero (α := GF8) <| by
    rw [h1] at heval
    simpa only [eval_add, eval_pow, eval_X, eval_one, one_pow, add_self_char2, zero_add] using heval
  rw [gf8CubicPoly_eq_X_sub_C hi]
  exact ⟨fun h ↦ hr0 ((map_eq_zero_iff _ (algebraMap GF8 K).injective).mp
      (by have hc := congrArg (·.coeff 0) h; simpa using hc)),
    fun h ↦ hr1 ((algebraMap GF8 K).injective (by
      have hc := congrArg (·.coeff 0) h
      simp only [coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero, coeff_one, zero_sub, zero_add,
        neg_eq_self_char2] at hc
      exact hc.trans (map_one _).symm))⟩
private lemma prod_gf8CubicPoly_eq {K : Type*} [Field K] [Algebra GF8 K] :
    ∏ i ∈ Finset.Icc 1 3, algebraMap K[X] (RatFunc K) (gf8CubicPoly K i) ^ (1 : ℕ) =
      RatFunc.X ^ 3 + RatFunc.X + 1 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hfac := congrArg (Polynomial.map (algebraMap GF8 K)) cubic_factorization_gf8
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C] at hfac
  rw [hIcc]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton, pow_one,
    gf8CubicPoly, ← map_mul]
  rw [← mul_assoc, ← hfac]; simp [RatFunc.algebraMap_X]
private lemma sum_natDegree_gf8CubicPoly (K : Type*) [Field K] [Algebra GF8 K] :
    ∑ i ∈ Finset.Icc 1 3, 1 * (gf8CubicPoly K i).natDegree = 3 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have h1 : ∀ i ∈ Finset.Icc 1 3, 1 * (gf8CubicPoly K i).natDegree = 1 := fun i hi ↦ by
    rw [one_mul]; exact gf8CubicPoly_natDegree hi
  rw [Finset.sum_congr rfl h1, hIcc]; decide
end GF8CubicPolyAPI

/-! ### 2. Curve 1 — Example 5.6 (`main_4_.tex:901–920`) -/

namespace Example56
/-- Linearized polynomial `L(Y) = Y ^ 4 + Y ^ 2 + Y` over `GF8`. -/
def L : GF8[X] := X ^ 4 + X ^ 2 + X
/-- Denominator irreducible factors `p_i(X)` (`1..3` factor `X ^ 3 + X + 1` over `GF8`). -/
def pPoly : ℕ → GF8[X] := gf8CubicPoly GF8
/-- Denominator exponents `n_i = 1`. -/
def nExp : ℕ → ℕ := fun _ ↦ 1
@[simp] theorem nExp_apply (i : ℕ) : nExp i = 1 := rfl
/-- Numerator irreducible factors `q_1 = X`, `q_2 = X + 1`, `q_3 = X ^ 2 + X + 1` over `GF8`. -/
def qPoly : ℕ → GF8[X] | 1 => X | 2 => X + 1 | 3 => X ^ 2 + X + 1 | _ => 1
/-- Numerator multiplicities `m_1 = 2`, `m_2 = 2`, `m_3 = 1`. -/
def mExp : ℕ → ℕ | 1 => 2 | 2 => 2 | _ => 1
/-- Function field `F = 𝔽₈(x, y)` of `y^4 + y^2 + y = x^2(x + 1)^2(x^2 + x + 1)/(x^3 + x + 1)`. -/
abbrev FunctionField : Type :=
  Papers.arxiv_2605_29311.FunctionField GF8 L 3 3 1 pPoly qPoly nExp mExp

/-- `rhsRatFunc` equals `(X ^ 2 * (X + 1) ^ 2 * (X ^ 2 + X + 1)) / (X ^ 3 + X + 1)`. -/
theorem rhsRatFunc_eq : rhsRatFunc GF8 3 3 1 pPoly qPoly nExp mExp =
    (RatFunc.X ^ 2 * (RatFunc.X + 1) ^ 2 * (RatFunc.X ^ 2 + RatFunc.X + 1)) /
      (RatFunc.X ^ 3 + RatFunc.X + 1) := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [rhsRatFunc_def]
  change algebraMap GF8 (RatFunc GF8) 1 *
      (∏ j ∈ Finset.Icc 1 3, algebraMap GF8[X] (RatFunc GF8) (qPoly j) ^ mExp j) /
      (∏ i ∈ Finset.Icc 1 3, algebraMap GF8[X] (RatFunc GF8) (gf8CubicPoly GF8 i) ^ 1) = _
  rw [prod_gf8CubicPoly_eq, map_one, one_mul, hIcc]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton,
    qPoly, mExp, pow_one, map_add, map_pow, map_one, RatFunc.algebraMap_X]; ring
@[simp] theorem nZero_eq : nZero 3 3 pPoly qPoly nExp mExp = 3 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [nZero_def, show ∑ i ∈ Finset.Icc 1 3, nExp i * (pPoly i).natDegree = 3 from
    sum_natDegree_gf8CubicPoly GF8, hIcc]; simp [qPoly, mExp, natDegree_X_sq_add_X]

/-- `Example56` satisfies all standing linearized-equation hypotheses over `GF8`. -/
instance instIsLinearizedEquation :
    IsLinearizedEquation GF8 2 2 L 3 3 1 pPoly qPoly nExp mExp :=
  ⟨((IsQLinearized.X_pow 2 2).add (IsQLinearized.X_pow 2 1)).add (IsQLinearized.X 2),
    by decide, by dsimp only [L]; compute_degree!, by simp [L], splits_quartic_gf8, by decide,
    one_ne_zero,
    rfl, rfl, gf8CubicPoly_monic, gf8CubicPoly_irreducible, fun _ ↦ Nat.one_pos,
    fun _ ↦ Nat.coprime_one_left 2,
    fun {j} hj ↦ by
      rw [Finset.mem_Icc] at hj; obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      exacts [monic_X, monic_X_add_C 1, monic_X_sq_add_X_add_one],
    fun {j} hj ↦ by
      rw [Finset.mem_Icc] at hj; obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      exacts [irreducible_X, irreducible_X_add_one, irreducible_quad_gf8],
    fun {j} hj ↦ by
      rw [Finset.mem_Icc] at hj; obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      all_goals decide,
    gf8CubicPoly_injOn,
    fun i hi j hj hij ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      have h0 := congrArg (·.coeff 0) hij; have hd := congrArg natDegree hij
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals
        obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        all_goals first | rfl | exact False.elim (by simp [qPoly, natDegree_X_sq_add_X] at h0 hd),
    fun {i j} hi hj hEq ↦ by
      have hne := gf8CubicPoly_ne_X_and_X_add_one (K := GF8) hi
      rw [Finset.mem_Icc] at hj; obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · exact hne.1 hEq
      · exact hne.2 hEq
      · have hd := congrArg natDegree hEq
        change (gf8CubicPoly GF8 i).natDegree = (X ^ 2 + X + 1 : GF8[X]).natDegree at hd
        rw [gf8CubicPoly_natDegree hi, natDegree_X_sq_add_X_add_one] at hd; omega,
    by rw [nZero_eq]; exact Or.inr ⟨by decide, by decide⟩⟩

/-- The pole index set of `Example56` is `{0, 1, 2, 3}`. -/
theorem poleIndexSet_eq : poleIndexSet 3 (nZero 3 3 pPoly qPoly nExp mExp) = {0, 1, 2, 3} := by
  rw [nZero_eq, poleIndexSet_def]; decide
/-- Every ramified pole place of `Example56` has degree `1`. -/
theorem placeDeg_eq {i : ℕ} (hi : i ∈ ({0, 1, 2, 3} : Finset ℕ)) : placeDeg pPoly i = 1 :=
  gf8CubicPoly_placeDeg (by fin_cases hi <;> decide)
@[simp] theorem poleMult_of_ne_zero_eq (n₀ : ℤ) {i : ℕ} (hi : i ≠ 0) :
    poleMult nExp n₀ i = 1 := poleMult_of_ne_zero nExp n₀ hi
/-- Pole multiplicity on `{0, 1, 2, 3}` sends `0 ↦ 3` and `1, 2, 3 ↦ 1`. -/
theorem poleMult_eq {i : ℕ} (hi : i ∈ ({0, 1, 2, 3} : Finset ℕ)) :
    poleMult nExp (nZero 3 3 pPoly qPoly nExp mExp) i = if i = 0 then 3 else 1 := by
  fin_cases hi <;> simp
@[simp] theorem totalPoleOrder_eq : totalPoleOrder 3 3 pPoly qPoly nExp mExp = 6 := by
  rw [totalPoleOrder_def, poleIndexSet_eq,
    Finset.sum_congr rfl (fun i hi ↦ by rw [placeDeg_eq hi, mul_one])]; simp
@[simp] theorem genus_eq_twelve : genus GF8 FunctionField = 12 := by
  rw [genus_eq (p := 2) (n := 2), totalPoleOrder_eq, poleIndexSet_eq,
    Finset.sum_congr rfl (fun i hi ↦ placeDeg_eq hi)]; decide
end Example56

/-! ### 3. Curve 2 — Example 5.2 (`main_4_.tex:821–832`) -/

namespace Example52
/-- Denominator factors `p_i(X)` of `X ^ 3 + X + 1` over a `GF8`-algebra `K`. -/
abbrev pPoly (K : Type*) [Field K] [Algebra GF8 K] : ℕ → K[X] := gf8CubicPoly K
/-- Numerator factors `q_1 = X`, `q_2 = X + 1` of `x(x + 1)/(x ^ 3 + x + 1)` over `K`. -/
def qPoly (K : Type*) [Field K] : ℕ → K[X] | 1 => X | 2 => X + 1 | _ => 1
/-- Unit exponent profile `i ↦ 1` shared by denominator and numerator factors. -/
def nExp : ℕ → ℕ := fun _ ↦ 1
/-- Numerator multiplicities `m_j = 1`. -/
abbrev mExp : ℕ → ℕ := nExp
@[simp] theorem nExp_apply (i : ℕ) : nExp i = 1 := rfl
@[simp] theorem poleMult_nExp (n₀ : ℤ) {i : ℕ} (hi : i ≠ 0) :
    poleMult nExp n₀ i = 1 := poleMult_of_ne_zero nExp n₀ hi
/-- `rhsRatFunc` equals `(X * (X + 1)) / (X ^ 3 + X + 1)` in `RatFunc K`. -/
theorem rhsRatFunc_eq (K : Type*) [Field K] [Algebra GF8 K] :
    rhsRatFunc K 3 2 1 (pPoly K) (qPoly K) nExp mExp =
      (RatFunc.X * (RatFunc.X + 1)) / (RatFunc.X ^ 3 + RatFunc.X + 1) := by
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [rhsRatFunc_def]
  change algebraMap K (RatFunc K) 1 *
      (∏ j ∈ Finset.Icc 1 2, algebraMap K[X] (RatFunc K) (qPoly K j) ^ 1) /
      (∏ i ∈ Finset.Icc 1 3, algebraMap K[X] (RatFunc K) (gf8CubicPoly K i) ^ 1) = _
  rw [prod_gf8CubicPoly_eq, map_one, one_mul, hIcc2]; simp [qPoly, RatFunc.algebraMap_X]
@[simp] theorem nZero_eq (K : Type*) [Field K] [Algebra GF8 K] :
    nZero 3 2 (pPoly K) (qPoly K) nExp mExp = -1 := by
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [nZero_def, show ∑ i ∈ Finset.Icc 1 3, nExp i * (pPoly K i).natDegree = 3 from
    sum_natDegree_gf8CubicPoly K, hIcc2]; simp [qPoly]
/-- Parametric `IsLinearizedEquation` constructor for `x(x + 1)/(x ^ 3 + x + 1)`. -/
theorem isLinearizedEquation {K : Type*} [Field K] [Algebra GF8 K] {L : K[X]}
    (hL : L.IsQLinearized 2) (hdeg : L.natDegree = 2 ^ 3) (hc1 : L.coeff 1 ≠ 0) (hsp : L.Splits) :
    IsLinearizedEquation K 2 3 L 3 2 1 (pPoly K) (qPoly K) nExp mExp :=
  ⟨hL, by decide, hdeg, hc1, hsp, by decide, one_ne_zero, rfl, rfl, gf8CubicPoly_monic,
    gf8CubicPoly_irreducible, fun _ ↦ Nat.one_pos, fun _ ↦ Nat.coprime_one_left 2,
    fun {j} hj ↦ by
      rw [Finset.mem_Icc] at hj; obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      exacts [monic_X, monic_X_add_C 1],
    fun {j} hj ↦ by
      rw [Finset.mem_Icc] at hj; obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      exacts [irreducible_X, irreducible_X_add_one],
    fun _ ↦ Nat.one_pos, gf8CubicPoly_injOn,
    fun i hi j hj hij ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj; obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      all_goals
        obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
        all_goals first | rfl | exact False.elim (by
          have hc := congrArg (·.coeff 0) hij; simp [qPoly] at hc),
    fun {_ j} hi hj ↦ by
      rw [Finset.mem_Icc] at hj; obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      exacts [(gf8CubicPoly_ne_X_and_X_add_one hi).1, (gf8CubicPoly_ne_X_and_X_add_one hi).2],
    by rw [nZero_eq]; exact Or.inl (by decide)⟩
/-- The pole index set of `x(x + 1)/(x ^ 3 + x + 1)` is `{1, 2, 3}`. -/
theorem poleIndexSet_eq (K : Type*) [Field K] [Algebra GF8 K] :
    poleIndexSet 3 (nZero 3 2 (pPoly K) (qPoly K) nExp mExp) = {1, 2, 3} := by
  rw [nZero_eq, poleIndexSet_def]; decide
@[simp] theorem totalPoleOrder_eq (K : Type*) [Field K] [Algebra GF8 K] :
    totalPoleOrder 3 2 (pPoly K) (qPoly K) nExp mExp = 3 := by
  rw [totalPoleOrder_def, poleIndexSet_eq,
    Finset.sum_congr rfl (fun i hi ↦ by
      rw [gf8CubicPoly_placeDeg (by fin_cases hi <;> decide), mul_one])]; simp
end Example52

namespace Example52AlgClosure
/-- Algebraic closure `𝔽̄₈` of `GF8`. -/
abbrev BaseField : Type := AlgebraicClosure GF8
/-- `BaseField = AlgebraicClosure GF8` has characteristic `2`. -/
scoped instance instCharPBaseField : CharP BaseField 2 :=
  charP_of_injective_algebraMap (algebraMap GF8 BaseField).injective 2
/-- Linearized polynomial `L(Y) = Y ^ 8 + Y ^ 4 + Y ^ 2 + Y` over `BaseField`. -/
def L : BaseField[X] := X ^ 8 + X ^ 4 + X ^ 2 + X
/-- Function field of `y ^ 8 + y ^ 4 + y ^ 2 + y = x(x + 1)/(x ^ 3 + x + 1)` over `𝔽̄₈`. -/
abbrev FunctionField : Type := Papers.arxiv_2605_29311.FunctionField BaseField L 3 2 1
  (Example52.pPoly BaseField) (Example52.qPoly BaseField) Example52.nExp Example52.mExp
/-- `Example52AlgClosure` satisfies `IsLinearizedEquation` over `AlgebraicClosure GF8`. -/
instance instIsLinearizedEquation : IsLinearizedEquation BaseField 2 3 L 3 2 1
    (Example52.pPoly BaseField) (Example52.qPoly BaseField) Example52.nExp Example52.mExp :=
  Example52.isLinearizedEquation
    ((((IsQLinearized.X_pow 2 3).add (IsQLinearized.X_pow 2 2)).add
      (IsQLinearized.X_pow 2 1)).add (IsQLinearized.X 2))
    (by dsimp only [L]; compute_degree!) (by simp [L]) (IsAlgClosed.splits L)
@[simp] theorem genus_eq_fourteen : genus BaseField FunctionField = 14 := by
  rw [genus_eq (p := 2) (n := 3), Example52.totalPoleOrder_eq, Example52.poleIndexSet_eq,
    Finset.sum_congr rfl (fun i hi ↦ gf8CubicPoly_placeDeg (by fin_cases hi <;> decide))]; decide
end Example52AlgClosure

namespace Example52GF8
/-- `GF8`-split degree-`8` linearized polynomial `L(Y) = Y ^ 8 + Y`. -/
def L : GF8[X] := X ^ 8 + X
/-- Function field of `y ^ 8 + y = x(x + 1)/(x ^ 3 + x + 1)` over `GF8`. -/
abbrev FunctionField : Type := Papers.arxiv_2605_29311.FunctionField GF8 L 3 2 1
  (Example52.pPoly GF8) (Example52.qPoly GF8) Example52.nExp Example52.mExp
/-- `Example52GF8` satisfies `IsLinearizedEquation` over `GF8`. -/
instance instIsLinearizedEquation : IsLinearizedEquation GF8 2 3 L 3 2 1
    (Example52.pPoly GF8) (Example52.qPoly GF8) Example52.nExp Example52.mExp :=
  Example52.isLinearizedEquation ((IsQLinearized.X_pow 2 3).add (IsQLinearized.X 2))
    (by dsimp only [L]; compute_degree!) (by simp [L]) splits_octic_gf8
@[simp] theorem genus_eq_fourteen : genus GF8 FunctionField = 14 := by
  rw [genus_eq (p := 2) (n := 3), Example52.totalPoleOrder_eq, Example52.poleIndexSet_eq,
    Finset.sum_congr rfl (fun i hi ↦ gf8CubicPoly_placeDeg (by fin_cases hi <;> decide))]; decide
end Example52GF8

/-! ### 4. Curve 3 — Unshifted Exponent Discrepancy Witness (`main_4_.tex:573–579`) -/

namespace Cor43Counterexample
/-- Artin–Schreier polynomial `L(Y) = Y ^ 2 + Y` over `ZMod 2`. -/
def L : (ZMod 2)[X] := X ^ 2 + X
/-- Denominator factors `p_1 = X`, `p_2 = X + 1` over `ZMod 2`. -/
def pPoly : ℕ → (ZMod 2)[X] | 1 => X | 2 => X + 1 | _ => 1
/-- Denominator multiplicities `n_1 = 3`, `n_2 = 1` (`3 ≡ 1 [MOD 2]`). -/
def nExp : ℕ → ℕ | 1 => 3 | _ => 1
/-- Numerator irreducible quadratic `q_1 = X ^ 2 + X + 1` over `ZMod 2`. -/
def qPoly : ℕ → (ZMod 2)[X] | 1 => X ^ 2 + X + 1 | _ => 1
/-- Numerator multiplicity `m_1 = 2`. -/
def mExp : ℕ → ℕ | 1 => 2 | _ => 1
/-- Function field of `y ^ 2 + y = (x ^ 2 + x + 1) ^ 2 / (x ^ 3 (x + 1))` over `ZMod 2`. -/
abbrev FunctionField : Type :=
  Papers.arxiv_2605_29311.FunctionField (ZMod 2) L 2 1 1 pPoly qPoly nExp mExp

private lemma irreducible_quad_zmod2 : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_X_sq_add_X_add_one]; decide) fun x ↦ ?_
  rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one]; fin_cases x <;> decide
private lemma mem_one_two {i : ℕ} (hi : i ∈ Finset.Icc 1 2) : i = 1 ∨ i = 2 := by
  rw [Finset.mem_Icc] at hi; omega
private lemma mem_one_one {j : ℕ} (hj : j ∈ Finset.Icc 1 1) : j = 1 := by
  rw [Finset.mem_Icc] at hj; omega

/-- `rhsRatFunc` equals `(X ^ 2 + X + 1) ^ 2 / (X ^ 3 * (X + 1))` in `RatFunc (ZMod 2)`. -/
theorem rhsRatFunc_eq : rhsRatFunc (ZMod 2) 2 1 1 pPoly qPoly nExp mExp =
    (RatFunc.X ^ 2 + RatFunc.X + 1) ^ 2 / (RatFunc.X ^ 3 * (RatFunc.X + 1)) := by
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [rhsRatFunc_def, hIcc2, hIcc1]; simp [pPoly, qPoly, nExp, mExp, RatFunc.algebraMap_X]
@[simp] theorem nZero_eq : nZero 2 1 pPoly qPoly nExp mExp = 0 := by
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [nZero_def, hIcc2, hIcc1]; simp [pPoly, qPoly, nExp, mExp, natDegree_X_sq_add_X]

/-- `Cor43Counterexample` satisfies `IsLinearizedEquation` over `ZMod 2`. -/
instance instIsLinearizedEquation :
    IsLinearizedEquation (ZMod 2) 2 1 L 2 1 1 pPoly qPoly nExp mExp :=
  ⟨(IsQLinearized.X_pow 2 1).add (IsQLinearized.X 2), by decide, by dsimp only [L]; compute_degree!,
    by simp [L], by
      have hfac : L = X * (X - C 1) := by
        have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_char2
        dsimp only [L]; rw [map_one]; linear_combination X * h2
      rw [hfac]; exact Splits.X.mul (Splits.X_sub_C 1),
    by decide, one_ne_zero, rfl, rfl,
    fun hi ↦ by rcases mem_one_two hi with rfl | rfl; exacts [monic_X, monic_X_add_C 1],
    fun hi ↦ by rcases mem_one_two hi with rfl | rfl; exacts [irreducible_X, irreducible_X_add_one],
    fun hi ↦ by rcases mem_one_two hi with rfl | rfl <;> decide,
    fun hi ↦ by rcases mem_one_two hi with rfl | rfl <;> decide,
    fun hj ↦ by obtain rfl := mem_one_one hj; exact monic_X_sq_add_X_add_one,
    fun hj ↦ by obtain rfl := mem_one_one hj; exact irreducible_quad_zmod2,
    fun hj ↦ by obtain rfl := mem_one_one hj; decide,
    fun i hi j hj hij ↦ by
      rcases mem_one_two hi with rfl | rfl <;> rcases mem_one_two hj with rfl | rfl <;>
        first | rfl | exact False.elim (by have hc := congrArg (·.coeff 0) hij; simp [pPoly] at hc),
    fun _ hi _ hj _ ↦ (mem_one_one hi).trans (mem_one_one hj).symm,
    fun hi hj hEq ↦ by
      obtain rfl := mem_one_one hj; rcases mem_one_two hi with rfl | rfl <;>
        (have hd := congrArg natDegree hEq; simp [pPoly, qPoly, natDegree_X_sq_add_X] at hd),
    by rw [nZero_eq]; exact Or.inl le_rfl⟩

/-- The pole index set of `Cor43Counterexample` is `{1, 2}`. -/
theorem poleIndexSet_eq : poleIndexSet 2 (nZero 2 1 pPoly qPoly nExp mExp) = {1, 2} := by
  rw [nZero_eq, poleIndexSet_def]; decide
/-- The zero index set of `Cor43Counterexample` is `{1}`. -/
theorem zeroIndexSet_eq : zeroIndexSet 1 (nZero 2 1 pPoly qPoly nExp mExp) = {1} := by
  rw [nZero_eq, zeroIndexSet_def]; decide
@[simp] theorem placeDeg_one : placeDeg pPoly 1 = 1 := by
  rw [placeDeg_of_ne_zero _ (by decide)]; exact natDegree_X
@[simp] theorem placeDeg_two : placeDeg pPoly 2 = 1 := by
  rw [placeDeg_of_ne_zero _ (by decide)]; exact natDegree_X_add_one
@[simp] theorem poleMult_one (n₀ : ℤ) : poleMult nExp n₀ 1 = 3 := rfl
@[simp] theorem poleMult_two (n₀ : ℤ) : poleMult nExp n₀ 2 = 1 := rfl
/-- The pole multiplicities satisfy `n_1 ≡ n_2 [MOD 2]` (`3 ≡ 1 [MOD 2]`). -/
theorem poleMult_one_modEq_two : poleMult nExp (nZero 2 1 pPoly qPoly nExp mExp) 1 ≡
    poleMult nExp (nZero 2 1 pPoly qPoly nExp mExp) 2 [MOD 2] := by
  rw [poleMult_one, poleMult_two]; decide
@[simp] theorem totalPoleOrder_eq : totalPoleOrder 2 1 pPoly qPoly nExp mExp = 4 := by
  rw [totalPoleOrder_def, poleIndexSet_eq]; simp
@[simp] theorem genus_eq_two : genus (ZMod 2) FunctionField = 2 := by
  rw [genus_eq (p := 2) (n := 1), totalPoleOrder_eq, poleIndexSet_eq]; simp
/-- Totally ramified rational place `Q_1` over `(x)`. -/
def Q₁ : Place (ZMod 2) FunctionField :=
  ramifiedPlace (p := 2) (n := 1) 1 (by rw [poleIndexSet_eq]; decide)
/-- Totally ramified rational place `Q_2` over `(x + 1)`. -/
def Q₂ : Place (ZMod 2) FunctionField :=
  ramifiedPlace (p := 2) (n := 1) 2 (by rw [poleIndexSet_eq]; decide)
/-- Nonzero root `1 ∈ rootAddSubgroup L` of `L(Y) = Y ^ 2 + Y` in `ZMod 2`. -/
def rootOne : rootAddSubgroup L :=
  ⟨1, (mem_rootAddSubgroup_iff ((IsQLinearized.X_pow 2 1).add (IsQLinearized.X 2))
    (ne_zero_of_coeff_one_ne_zero (by change (X ^ 2 + X : (ZMod 2)[X]).coeff 1 ≠ 0; simp))).mpr (by
      change eval 1 (X ^ 2 + X : (ZMod 2)[X]) = 0; simp only [eval_add, eval_pow, eval_X]; decide)⟩
/-- Split zero place `R_{1, 0}` over `(x ^ 2 + x + 1)` where `genY` vanishes. -/
def R₀ : Place (ZMod 2) FunctionField :=
  splitZeroPlace (p := 2) (n := 1) 1 (by rw [zeroIndexSet_eq]; decide) 0
/-- Unshifted witness `p_1(x) ^ (-1) * p_2(x) ^ 0 * z` (`z = y ^ (-1) * q_1(x) ^ 2 * (y / (y - 1))`)
at `t = 2, u = 2, λ = 1, i = 1, j_1 = 1, j_2 = 0`. -/
def unshiftedWitness : FunctionFieldˣ :=
  let nz {f : (ZMod 2)[X]} (hf : f.coeff 1 ≠ 0) : algebraMap (ZMod 2)[X] FunctionField f ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (ZMod 2)[X] (RatFunc (ZMod 2))]
    exact (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero (ne_zero_of_coeff_one_ne_zero hf))
  let p1 := Units.mk0 _ (nz (f := pPoly 1) (by simp [pPoly]))
  let p2 := Units.mk0 _ (nz (f := pPoly 2) (by simp [pPoly, coeff_one]))
  let q1 := Units.mk0 _ (nz (f := qPoly 1) (by simp [qPoly, coeff_one]))
  let y := Units.mk0 (genY (ZMod 2) L 2 1 1 pPoly qPoly nExp mExp -
      algebraMap (ZMod 2) FunctionField ((0 : rootAddSubgroup L) : ZMod 2))
    (genY_sub_ne_zero (p := 2) (n := 1) 0)
  let y1 := Units.mk0 (genY (ZMod 2) L 2 1 1 pPoly qPoly nExp mExp -
      algebraMap (ZMod 2) FunctionField (rootOne : ZMod 2))
    (genY_sub_ne_zero (p := 2) (n := 1) rootOne)
  p1 ^ (-1 : ℤ) * p2 ^ (0 : ℤ) * (y ^ (-1 : ℤ) * q1 ^ (2 : ℕ) * (y / y1))

/-- Principal divisor `(unshiftedWitness)_F = 2 R_{1, 0} + Q_1 + Q_2 - 3 D_0`. -/
theorem principal_unshiftedWitness :
    Divisor.principal (isFunctionField (p := 2) (n := 1)) unshiftedWitness =
      (2 : ℤ) • WeilDivisor.ofPoint R₀ + WeilDivisor.ofPoint Q₁ + WeilDivisor.ofPoint Q₂ -
        (3 : ℤ) • inftyConormDivisor (K := ZMod 2) (L := L) (s := 2) (r := 1) (α := 1)
          (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) := by
  classical
  let hF : IsFunctionField (ZMod 2) FunctionField := isFunctionField (p := 2) (n := 1)
  have hm1 : 1 ∈ poleIndexSet 2 (nZero 2 1 pPoly qPoly nExp mExp) := by rw [poleIndexSet_eq]; decide
  have hm2 : 2 ∈ poleIndexSet 2 (nZero 2 1 pPoly qPoly nExp mExp) := by rw [poleIndexSet_eq]; decide
  have hz1 : 1 ∈ zeroIndexSet 1 (nZero 2 1 pPoly qPoly nExp mExp) := by rw [zeroIndexSet_eq]; decide
  let R₁ : Place (ZMod 2) FunctionField := splitZeroPlace (p := 2) (n := 1) 1 hz1 rootOne
  have huniv : (Finset.univ : Finset (rootAddSubgroup L)) = {0, rootOne} := by
    ext ⟨hv, hmem⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    revert hmem; fin_cases hv <;> intro hmem
    exacts [Or.inl (Subtype.ext rfl), Or.inr (Subtype.ext rfl)]
  have h01 : (0 : rootAddSubgroup L) ≠ rootOne := fun h ↦
    zero_ne_one (congrArg Subtype.val h : (0 : ZMod 2) = 1)
  have hq1_deg : zeroPlaceDeg qPoly 1 = 2 :=
    (zeroPlaceDeg_of_ne_zero _ (by decide)).trans natDegree_X_sq_add_X_add_one
  have haz : (zeroIndexSet 1 (nZero 2 1 pPoly qPoly nExp mExp)).attach = {⟨1, hz1⟩} := by
    ext ⟨j, hj⟩; exact iff_of_true (Finset.mem_attach _ _)
      (Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp (zeroIndexSet_eq ▸ hj))))
  have hap : (poleIndexSet 2 (nZero 2 1 pPoly qPoly nExp mExp)).attach =
      {⟨1, hm1⟩, ⟨2, hm2⟩} := by
    ext ⟨i, hi⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp (poleIndexSet_eq ▸ hi) with rfl | hi2
    exacts [Or.inl rfl, Or.inr (Subtype.ext (Finset.mem_singleton.mp hi2))]
  dsimp only [unshiftedWitness]
  rw [← zpow_natCast _ 2, Divisor.principal_mul, Divisor.principal_mul, Divisor.principal_zpow,
    Divisor.principal_zpow, Divisor.principal_mul, Divisor.principal_mul, Divisor.principal_zpow,
    Divisor.principal_zpow, Divisor.principal_div,
    principal_pPoly (p := 2) (n := 1) 1 hm1, principal_qPoly (p := 2) (n := 1) 1 hz1,
    principal_genY_sub (p := 2) (n := 1) rootOne,
    hq1_deg, placeDeg_one, huniv, Finset.sum_insert (Finset.notMem_singleton.mpr h01),
    Finset.sum_singleton, haz, hap, Finset.sum_singleton,
    Finset.sum_insert (by simp : (⟨1, hm1⟩ :
      {x // x ∈ poleIndexSet 2 (nZero 2 1 pPoly qPoly nExp mExp)}) ∉ {⟨2, hm2⟩}),
    Finset.sum_singleton, zeroMult_of_ne_zero _ _ (by decide : (1 : ℕ) ≠ 0)]
  simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, mExp, poleMult_one, poleMult_two,
    zero_zsmul, neg_one_zsmul, one_zsmul, add_zero]
  change -((2 : ℤ) • WeilDivisor.ofPoint Q₁ - inftyConormDivisor) +
      ((-(Divisor.principal hF _) +
        (2 : ℤ) • ((WeilDivisor.ofPoint R₀ + WeilDivisor.ofPoint R₁) -
          (2 : ℤ) • inftyConormDivisor)) +
        (Divisor.principal hF _ - ((2 : ℤ) • WeilDivisor.ofPoint R₁ -
          ((3 : ℤ) • WeilDivisor.ofPoint Q₁ + WeilDivisor.ofPoint Q₂)))) = _
  abel

private lemma restrict_Q1_ne_infty :
    Q₁.restrict (ZMod 2) (RatFunc (ZMod 2)) ≠ Place.infty (ZMod 2) := by
  rw [Q₁, restrict_ramifiedPlace, basePolePlace_of_ne_zero instIsLinearizedEquation _ (by decide)]
  exact Place.adicOfIrreducible_ne_infty _

/-- Pole divisor of `unshiftedWitness`: `(unshiftedWitness)_∞ = 3 D_0`. -/
theorem poles_unshiftedWitness :
    Divisor.poles (isFunctionField (p := 2) (n := 1)) unshiftedWitness =
      (3 : ℤ) • inftyConormDivisor (K := ZMod 2) (L := L) (s := 2) (r := 1) (α := 1)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) := by
  let hF : IsFunctionField (ZMod 2) FunctionField := isFunctionField (p := 2) (n := 1)
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_poles, ← Divisor.coeff_principal hF, principal_unshiftedWitness]
  have hR0 : R₀.restrict (ZMod 2) (RatFunc (ZMod 2)) ≠ Place.infty (ZMod 2) := by
    rw [R₀, restrict_splitZeroPlace,
      baseZeroPlace_of_ne_zero instIsLinearizedEquation _ (by decide)]
    exact Place.adicOfIrreducible_ne_infty _
  have hQ2 : Q₂.restrict (ZMod 2) (RatFunc (ZMod 2)) ≠ Place.infty (ZMod 2) := by
    rw [Q₂, restrict_ramifiedPlace, basePolePlace_of_ne_zero instIsLinearizedEquation _ (by decide)]
    exact Place.adicOfIrreducible_ne_infty _
  rcases eq_or_ne (P.restrict (ZMod 2) (RatFunc (ZMod 2))) (Place.infty (ZMod 2)) with hinf | hninf
  · have hram : 0 ≤ (Place.ramificationIdx (RatFunc (ZMod 2)) P : ℤ) := Nat.cast_nonneg _
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne (fun h : P = R₀ ↦ hR0 (h ▸ hinf)),
      WeilDivisor.coeff_ofPoint_of_ne (fun h : P = Q₁ ↦ restrict_Q1_ne_infty (h ▸ hinf)),
      WeilDivisor.coeff_ofPoint_of_ne (fun h : P = Q₂ ↦ hQ2 (h ▸ hinf)),
      inftyConormDivisor_def, Divisor.coeff_conorm, hinf, WeilDivisor.coeff_ofPoint_self]; omega
  · have hA : 0 ≤ ((2 : ℤ) • WeilDivisor.ofPoint R₀ + WeilDivisor.ofPoint Q₁ +
        WeilDivisor.ofPoint Q₂).coeff P :=
      WeilDivisor.coeff_le_coeff (add_nonneg (add_nonneg
        (zsmul_nonneg (WeilDivisor.ofPoint_nonneg R₀) (by decide))
        (WeilDivisor.ofPoint_nonneg Q₁)) (WeilDivisor.ofPoint_nonneg Q₂)) P
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, inftyConormDivisor_def,
      Divisor.coeff_conorm, WeilDivisor.coeff_ofPoint_of_ne hninf, mul_zero, sub_zero] at hA ⊢
    omega

/-- The unshifted witness does not have pole divisor `3 Q_1 + 1 Q_2`. -/
theorem poles_unshiftedWitness_ne :
    Divisor.poles (isFunctionField (p := 2) (n := 1)) unshiftedWitness ≠
      (3 : ℤ) • WeilDivisor.ofPoint Q₁ + (1 : ℤ) • WeilDivisor.ofPoint Q₂ := fun hEq ↦ by
  have hcoeff := congrArg (fun D : Divisor (ZMod 2) FunctionField ↦ D.coeff Q₁)
    (poles_unshiftedWitness.symm.trans hEq)
  have hQ12 : Q₁ ≠ Q₂ := fun h ↦ by
    have hinj := ramifiedPlace_injective (p := 2) (n := 1) _ _ h; omega
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
    WeilDivisor.coeff_ofPoint_of_ne hQ12, inftyConormDivisor_def, Divisor.coeff_conorm,
    WeilDivisor.coeff_ofPoint_of_ne restrict_Q1_ne_infty, mul_zero, mul_one, add_zero] at hcoeff
  omega
end Cor43Counterexample

/-! ### 5. Curve 4 — Multiplicity Discrepancy Witness at `s = 0` (`main_4_.tex:844`) -/

namespace Prop53Counterexample
/-- Artin–Schreier polynomial `L(Y) = Y ^ 3 - Y` over `ZMod 3`. -/
def L : (ZMod 3)[X] := X ^ 3 - X
/-- Trivial denominator `p_i = 1` (`s = 0`). -/
def pPoly : ℕ → (ZMod 3)[X] := fun _ ↦ 1
/-- Denominator exponents `n_i = 1`. -/
def nExp : ℕ → ℕ := fun _ ↦ 1
@[simp] theorem nExp_apply (i : ℕ) : nExp i = 1 := rfl
/-- Numerator irreducible factor `q_1 = X` over `ZMod 3`. -/
def qPoly : ℕ → (ZMod 3)[X] | 1 => X | _ => 1
/-- Numerator multiplicity `m_1 = 2`. -/
def mExp : ℕ → ℕ | 1 => 2 | _ => 1
/-- Function field of `y ^ 3 - y = x ^ 2` over `ZMod 3`. -/
abbrev FunctionField : Type :=
  Papers.arxiv_2605_29311.FunctionField (ZMod 3) L 0 1 1 pPoly qPoly nExp mExp

/-- `rhsRatFunc` equals `X ^ 2` in `RatFunc (ZMod 3)`. -/
theorem rhsRatFunc_eq : rhsRatFunc (ZMod 3) 0 1 1 pPoly qPoly nExp mExp = RatFunc.X ^ 2 := by
  have hIcc0 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [rhsRatFunc_def, hIcc0, hIcc1]; simp [qPoly, mExp, RatFunc.algebraMap_X]
@[simp] theorem nZero_eq : nZero 0 1 pPoly qPoly nExp mExp = 2 := by
  have hIcc0 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [nZero_def, hIcc0, hIcc1]; simp [qPoly, mExp]

private lemma not_mem_Icc_one_zero {i : ℕ} (hi : i ∈ Finset.Icc 1 0) : False := by
  rw [Finset.mem_Icc] at hi; omega
private lemma eq_one_of_mem_Icc_one_one {j : ℕ} (hj : j ∈ Finset.Icc 1 1) : j = 1 := by
  rw [Finset.mem_Icc] at hj; omega

/-- `Prop53Counterexample` satisfies `IsLinearizedEquation` over `ZMod 3`. -/
instance instIsLinearizedEquation :
    IsLinearizedEquation (ZMod 3) 3 1 L 0 1 1 pPoly qPoly nExp mExp :=
  ⟨(IsQLinearized.X_pow 3 1).sub (IsQLinearized.X 3), by decide, by dsimp only [L]; compute_degree!,
    by simp [L], by
      have hfac : L = X * (X - C 1) * (X - C (-1)) := by
        dsimp only [L]; simp only [map_one, map_neg]; ring
      rw [hfac]; exact ((Splits.X).mul (Splits.X_sub_C 1)).mul (Splits.X_sub_C (-1)),
    by decide, one_ne_zero, rfl, rfl,
    fun hi ↦ (not_mem_Icc_one_zero hi).elim, fun hi ↦ (not_mem_Icc_one_zero hi).elim,
    fun hi ↦ (not_mem_Icc_one_zero hi).elim, fun hi ↦ (not_mem_Icc_one_zero hi).elim,
    fun hj ↦ eq_one_of_mem_Icc_one_one hj ▸ monic_X,
    fun hj ↦ eq_one_of_mem_Icc_one_one hj ▸ irreducible_X,
    fun hj ↦ by rw [eq_one_of_mem_Icc_one_one hj]; decide,
    fun _ hi ↦ (not_mem_Icc_one_zero hi).elim,
    fun _ hi _ hj _ ↦ (eq_one_of_mem_Icc_one_one hi).trans (eq_one_of_mem_Icc_one_one hj).symm,
    fun hi ↦ (not_mem_Icc_one_zero hi).elim,
    by rw [nZero_eq]; exact Or.inr ⟨by decide, by decide⟩⟩

/-- The pole index set of `Prop53Counterexample` is `{0}`. -/
theorem poleIndexSet_eq : poleIndexSet 0 (nZero 0 1 pPoly qPoly nExp mExp) = {0} := by
  rw [nZero_eq, poleIndexSet_def]; decide
@[simp] theorem totalPoleOrder_eq : totalPoleOrder 0 1 pPoly qPoly nExp mExp = 2 := by
  rw [totalPoleOrder_def, poleIndexSet_eq]; simp
@[simp] theorem genus_eq_one : genus (ZMod 3) FunctionField = 1 := by
  rw [genus_eq (p := 3) (n := 1), totalPoleOrder_eq, poleIndexSet_eq]; simp
/-- The unique totally ramified rational place `Q_0` over `Place.infty (ZMod 3)`. -/
def Q₀ : Place (ZMod 3) FunctionField :=
  ramifiedPlace (p := 3) (n := 1) 0 (by rw [poleIndexSet_eq]; decide)
/-- Definitional unfolding of `Q₀` as `ramifiedPlace 0 _`. -/
theorem Q₀_def :
    Q₀ = ramifiedPlace (p := 3) (n := 1) 0 (by rw [poleIndexSet_eq]; decide) := rfl
/-- The generator `genY` packaged as a unit in `FunctionFieldˣ`. -/
def genYUnit : FunctionFieldˣ := Units.mk0 (genY (ZMod 3) L 0 1 1 pPoly qPoly nExp mExp) (by
  simpa using genY_sub_ne_zero (K := ZMod 3) (p := 3) (n := 1) (L := L) (s := 0) (r := 1)
    (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0)
/-- The pole divisor of `genY` is `2 Q_0`, exhibiting pole order `2 < 3 = p ^ n` at `Q_0`. -/
theorem poles_genYUnit :
    Divisor.poles (isFunctionField (p := 3) (n := 1)) genYUnit =
      (2 : ℤ) • WeilDivisor.ofPoint Q₀ := by
  have hm0 : 0 ∈ poleIndexSet 0 (nZero 0 1 pPoly qPoly nExp mExp) := by
    rw [poleIndexSet_eq]; decide
  refine Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg _ (n := 2) ?_ fun Q hQ ↦ ?_
  · simpa [genYUnit, Q₀] using ord_ramifiedPlace_genY_sub (K := ZMod 3) (p := 3) (n := 1) (L := L)
      (s := 0) (r := 1) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      0 hm0 0
  · refine Q.mem_integers_iff_ord_nonneg.mp ?_
    have hmem := genY_sub_mem_integers_of_restrict_ne (K := ZMod 3) (p := 3) (n := 1) (L := L)
      (s := 0) (r := 1) (α := 1) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      Q (fun i hi hEq ↦ by
        obtain rfl : i = 0 := Finset.mem_singleton.mp (poleIndexSet_eq ▸ hi)
        exact hQ ((eq_ramifiedPlace_iff (p := 3) (n := 1) (L := L) (α := 1) hm0).mpr hEq)) 0
    simpa [genYUnit] using hmem
end Prop53Counterexample

end Papers.arxiv_2605_29311
end
