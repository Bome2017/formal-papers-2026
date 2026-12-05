module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang and Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.RingTheory.AdjoinRoot
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.Algebra.CharP.Frobenius
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Linearized Function Fields: Construction, Base Places, and Irreducibility

This module formalizes the algebraic function field model $F = K(x, y)$ over $K(x)$ defined by
$$L(y) = \alpha \cdot \frac{\prod_{j=0}^{r} q_j(x)^{m_j}}{\prod_{i=0}^{s} p_i(x)^{n_i}}$$
from `arXiv:2605.29311`, including the split separable $p$-linearized polynomial dictionary,
index sets and multiplicities at infinity and finite places, base places of $K(x)$, irreducibility
of the defining polynomial over $K(x)$, and Galois and exact-constant-field properties.

Ramification, splitting, and the Hurwitz genus formula live in
`Papers.«arxiv-2605.29311».LinearizedRamification`, and principal divisors and local integral
bases live in `Papers.«arxiv-2605.29311».LinearizedBasis`.

## Main declarations

- `Papers.«arxiv-2605.29311».rootAddSubgroup`,
  `Papers.«arxiv-2605.29311».constRootSubgroup`: finite additive subgroup of roots of a
  split separable $p$-linearized polynomial in $K$ and its embedding in `RatFunc K`.
- `Papers.«arxiv-2605.29311».nZero`, `Papers.«arxiv-2605.29311».mZero`,
  `Papers.«arxiv-2605.29311».poleIndexSet`, `Papers.«arxiv-2605.29311».zeroIndexSet`,
  `Papers.«arxiv-2605.29311».placeDeg`, `Papers.«arxiv-2605.29311».zeroPlaceDeg`,
  `Papers.«arxiv-2605.29311».poleMult`, `Papers.«arxiv-2605.29311».zeroMult`,
  `Papers.«arxiv-2605.29311».totalPoleOrder`: pole/zero index sets, degrees, and orders.
- `Papers.«arxiv-2605.29311».rhsRatFunc`,
  `Papers.«arxiv-2605.29311».equationPolynomial`,
  `Papers.«arxiv-2605.29311».monicEquationPolynomial`,
  `Papers.«arxiv-2605.29311».FunctionField`, `Papers.«arxiv-2605.29311».genX`,
  `Papers.«arxiv-2605.29311».genY`, `Papers.«arxiv-2605.29311».IsLinearizedEquation`:
  equation polynomials, function field $F = K(x, y)$, generators, and standing hypotheses.
- `Papers.«arxiv-2605.29311».basePolePlace`, `Papers.«arxiv-2605.29311».baseZeroPlace`,
  `Papers.«arxiv-2605.29311».irreducible_monicEquationPolynomial`,
  `Papers.«arxiv-2605.29311».isFunctionField`,
  `Papers.«arxiv-2605.29311».isIntegrallyClosedIn`: base places, irreducibility, and exact
  constants.

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- `\label{equation1}`: `rhsRatFunc`, `rhsRatFunc_eq_zpow_Icc_zero`, `FunctionField`,
  `IsLinearizedEquation`, `aeval_genY_eq_rhsRatFunc`, `sum_poleMult_mul_placeDeg_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29311

open TauCeti

open _root_.Polynomial
open scoped _root_.IntermediateField WithZero Pointwise
open AlgebraicGeometry

/-! ### 1. Split Separable `p`-Linearized Polynomial Dictionary -/

section LinearizedPolynomialDict

variable {K : Type*} [Field K]

/-- Evaluation of a `p`-linearized polynomial `L ∈ K[X]` on any commutative `K`-algebra `A` is
additive in characteristic `p`. -/
theorem aeval_add_of_isQLinearized {p : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) {A : Type*} [CommRing A] [Algebra K A] (a b : A) :
    aeval (a + b) L = aeval a L + aeval b L := by
  nontriviality A
  have _ : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap (Fact.out : p.Prime).one_lt).mp hL
  clear hL
  induction f using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, map_add, map_add, map_add, hg, hh]; ring
  | monomial i c =>
    rw [qLinearizedMap_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_mul, aeval_C, map_pow, aeval_X, add_pow_char_pow a b p i, mul_add]

/-- Evaluating a `p`-linearized polynomial `L ∈ K[X]` at `0` in any `K`-algebra gives `0`. -/
theorem aeval_zero_of_isQLinearized {p : ℕ} [Fact p.Prime] {L : K[X]}
    (hL : L.IsQLinearized p) {A : Type*} [CommRing A] [Algebra K A] : aeval (0 : A) L = 0 := by
  rw [aeval_def, eval₂_at_zero, hL.coeff_zero (Fact.out : p.Prime).one_lt, map_zero]

/-- Evaluation of a `p`-linearized polynomial `L ∈ K[X]` commutes with negation in char `p`. -/
theorem aeval_neg_of_isQLinearized {p : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) {A : Type*} [CommRing A] [Algebra K A] (a : A) :
    aeval (-a) L = -aeval a L :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← aeval_add_of_isQLinearized hL, neg_add_cancel, aeval_zero_of_isQLinearized hL]

/-- Evaluation of a `p`-linearized polynomial `L ∈ K[X]` preserves subtraction in char `p`. -/
theorem aeval_sub_of_isQLinearized {p : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) {A : Type*} [CommRing A] [Algebra K A] (a b : A) :
    aeval (a - b) L = aeval a L - aeval b L := by
  rw [sub_eq_add_neg, aeval_add_of_isQLinearized hL, aeval_neg_of_isQLinearized hL,
    ← sub_eq_add_neg]

/-- Evaluation of a `p`-linearized polynomial `L ∈ K[X]` on `K` is additive in char `p`. -/
theorem eval_add_of_isQLinearized {p : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) (a b : K) : L.eval (a + b) = L.eval a + L.eval b := by
  simpa only [coe_aeval_eq_eval] using aeval_add_of_isQLinearized hL (A := K) a b

/-- The formal derivative of a `p`-linearized polynomial `L ∈ K[X]` in char `p` is `C (L.coeff 1)`.
-/
theorem derivative_eq_C_coeff_one_of_isQLinearized {p : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) : derivative L = C (L.coeff 1) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap hp).mp hL
  clear hL
  induction f using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, derivative_add, coeff_add, map_add, hg, hh]
  | monomial i c =>
    rw [qLinearizedMap_monomial, derivative_monomial, coeff_monomial]
    rcases i with _ | i
    · simp
    · have hpow0 : ((p ^ (i + 1) : ℕ) : K) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow (Nat.succ_ne_zero i)]
      simp [hpow0, hp.ne']

/-- A `p`-linearized polynomial `L ∈ K[X]` in char `p` with `L.coeff 1 ≠ 0` is separable. -/
theorem separable_of_isQLinearized {p : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) (hc1 : L.coeff 1 ≠ 0) : L.Separable := by
  rw [separable_def, derivative_eq_C_coeff_one_of_isQLinearized hL]
  exact ⟨0, C (L.coeff 1)⁻¹, by simp [← C_mul, hc1]⟩

/-- Any polynomial with nonzero linear coefficient `L.coeff 1 ≠ 0` is nonzero. -/
theorem ne_zero_of_coeff_one_ne_zero {L : K[X]} (hc1 : L.coeff 1 ≠ 0) : L ≠ 0 := by
  rintro rfl; exact hc1 (coeff_zero 1)

/-- The finite additive subgroup of `K` associated to `L ∈ K[X]`; for nonzero `p`-linearized
`L` in char `p`, its elements are precisely `{x ∈ K | L.eval x = 0}`. -/
def rootAddSubgroup (L : K[X]) : AddSubgroup K where
  carrier := {x : K | x = 0 ∨ (0 < L.natDegree ∧ ∀ y : K, L.eval (x + y) = L.eval y)}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨hdeg, ha⟩
    · simpa only [zero_add] using hb
    · rcases hb with rfl | ⟨_, hb⟩
      · exact Or.inr ⟨hdeg, by simpa only [add_zero] using ha⟩
      · exact Or.inr ⟨hdeg, fun y ↦ by rw [add_assoc, ha, hb]⟩
  neg_mem' {a} ha := by
    rcases ha with rfl | ⟨hdeg, ha⟩
    · exact Or.inl neg_zero
    · exact Or.inr ⟨hdeg, fun y ↦ by rw [← ha (-a + y), add_neg_cancel_left]⟩

/-- Defining carrier characterization of `rootAddSubgroup`. -/
theorem rootAddSubgroup_def (L : K[X]) : (rootAddSubgroup L : Set K) =
    {x : K | x = 0 ∨ (0 < L.natDegree ∧ ∀ y : K, L.eval (x + y) = L.eval y)} := rfl

noncomputable instance instFintypeRootAddSubgroup (L : K[X]) : Fintype (rootAddSubgroup L) := by
  classical
  by_cases hdeg : 0 < L.natDegree
  · let P : K[X] := L - C (L.eval 0)
    have hP0 : P ≠ 0 := by
      have : 0 < P.natDegree := by rw [natDegree_sub_C]; exact hdeg
      exact ne_zero_of_natDegree_gt this
    have hsub : (rootAddSubgroup L : Set K) ⊆ (P.roots.toFinset : Set K) := fun x hx ↦ by
      have hx' : x = 0 ∨ (0 < L.natDegree ∧ ∀ y : K, L.eval (x + y) = L.eval y) := hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
      rcases hx' with rfl | ⟨_, hx'⟩
      · simp [P]
      · have hx0 := hx' 0; rw [add_zero] at hx0; simp [P, hx0]
    have _ : Finite (rootAddSubgroup L) := (P.roots.toFinset.finite_toSet.subset hsub).to_subtype
    exact Fintype.ofFinite (rootAddSubgroup L)
  · have hsub : (rootAddSubgroup L : Set K) ⊆ ({0} : Set K) := fun x hx ↦ by
      have hx' : x = 0 ∨ (0 < L.natDegree ∧ ∀ y : K, L.eval (x + y) = L.eval y) := hx
      exact hx'.elim Set.mem_singleton_of_eq fun h ↦ False.elim (hdeg h.1)
    have _ : Finite (rootAddSubgroup L) := ((Set.finite_singleton (0 : K)).subset hsub).to_subtype
    exact Fintype.ofFinite (rootAddSubgroup L)

/-- Membership in `rootAddSubgroup L` holds iff `L.eval x = 0` for nonzero `p`-linearized `L`. -/
@[grind =]
theorem mem_rootAddSubgroup_iff {p : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) (hL0 : L ≠ 0) {x : K} : x ∈ rootAddSubgroup L ↔ L.eval x = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hdeg : 0 < L.natDegree := Nat.pos_of_ne_zero fun hd0 ↦
    hL0 ((eq_C_of_natDegree_eq_zero hd0).trans (by rw [hL.coeff_zero hp, map_zero]))
  change (x = 0 ∨ (0 < L.natDegree ∧ ∀ y : K, L.eval (x + y) = L.eval y)) ↔ L.eval x = 0
  refine ⟨?_, fun hx ↦ Or.inr ⟨hdeg, fun y ↦ by rw [eval_add_of_isQLinearized hL, hx, zero_add]⟩⟩
  rintro (rfl | ⟨_, hx⟩)
  · exact hL.eval_zero hp
  · have h0 := hx 0; rwa [add_zero, hL.eval_zero hp] at h0

/-- The roots of `L` in `Finset.univ : Finset (rootAddSubgroup L)` equal `L.roots.toFinset`. -/
theorem map_univ_rootAddSubgroup_eq_toFinset_roots [DecidableEq K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {L : K[X]} (hL : L.IsQLinearized p) (hc1 : L.coeff 1 ≠ 0) :
    (Finset.univ : Finset (rootAddSubgroup L)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      L.roots.toFinset := by
  have hL0 := ne_zero_of_coeff_one_ne_zero hc1
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, Subtype.exists]
  rw [Multiset.mem_toFinset, mem_roots hL0, IsRoot.def, ← mem_rootAddSubgroup_iff hL hL0]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Cardinality of `rootAddSubgroup L` is `p ^ n` for split separable `p`-linearized `L`. -/
theorem card_rootAddSubgroup {p n : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) (hdeg : L.natDegree = p ^ n) (hc1 : L.coeff 1 ≠ 0)
    (hsp : L.Splits) : Fintype.card (rootAddSubgroup L) = p ^ n := by
  classical
  have hmap := congrArg Finset.card (map_univ_rootAddSubgroup_eq_toFinset_roots hL hc1)
  rwa [Finset.card_map, Finset.card_univ,
    Multiset.toFinset_card_of_nodup (nodup_roots (separable_of_isQLinearized hL hc1)),
    ← hsp.natDegree_eq_card_roots, hdeg] at hmap

/-- `Nat.card` form of `card_rootAddSubgroup`. -/
theorem natCard_rootAddSubgroup {p n : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) (hdeg : L.natDegree = p ^ n) (hc1 : L.coeff 1 ≠ 0)
    (hsp : L.Splits) : Nat.card (rootAddSubgroup L) = p ^ n := by
  rw [Nat.card_eq_fintype_card, card_rootAddSubgroup hL hdeg hc1 hsp]

/-- Every split separable `p`-linearized `L ∈ K[X]` of degree `p ^ n` equals
`C L.leadingCoeff * (rootAddSubgroup L).additivePolynomial`. -/
theorem eq_C_leadingCoeff_mul_additivePolynomial {p n : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) (hdeg : L.natDegree = p ^ n) (hc1 : L.coeff 1 ≠ 0)
    (hsp : L.Splits) : L = C L.leadingCoeff * (rootAddSubgroup L).additivePolynomial := by
  have hL0 := ne_zero_of_coeff_one_ne_zero hc1
  have hlc := leadingCoeff_ne_zero.mpr hL0
  have hcard := card_rootAddSubgroup hL hdeg hc1 hsp
  set V := rootAddSubgroup L
  set R : K[X] := C L.leadingCoeff * V.additivePolynomial
  have hdeg_eq : L.degree = R.degree := by
    rw [degree_eq_natDegree hL0, hdeg, degree_C_mul hlc, V.degree_additivePolynomial, hcard]
  have hlc_eq : L.leadingCoeff = R.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, V.monic_additivePolynomial.leadingCoeff, mul_one]
  refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ)
    (v := ((↑) : V → K)) Subtype.val_injective.injOn ?_ fun c _ ↦ ?_
  · rw [Finset.card_univ, hcard]
    have hlt := degree_sub_lt_left hdeg_eq hL0 hlc_eq
    rwa [degree_eq_natDegree hL0, hdeg] at hlt
  · have hadd : V.additivePolynomial.eval (c : K) = 0 := by
      rw [AddSubgroup.additivePolynomial_eq_prod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp)
    rw [(mem_rootAddSubgroup_iff hL hL0).mp c.2, eval_mul, eval_C, hadd, mul_zero]

variable (K) in
/-- Constant embedding of `rootAddSubgroup L` as a finite additive subgroup of `RatFunc K`. -/
def constRootSubgroup (L : K[X]) : AddSubgroup (RatFunc K) :=
  (rootAddSubgroup L).map (algebraMap K (RatFunc K)).toAddMonoidHom

variable (K) in
/-- Unfolding of `constRootSubgroup`. -/
theorem constRootSubgroup_def (L : K[X]) :
    constRootSubgroup K L = (rootAddSubgroup L).map (algebraMap K (RatFunc K)).toAddMonoidHom := rfl

/-- Membership in `constRootSubgroup K L` iff constant lift from `rootAddSubgroup L`. -/
@[simp, grind =]
theorem mem_constRootSubgroup_iff {L : K[X]} {c : RatFunc K} :
    c ∈ constRootSubgroup K L ↔ ∃ x ∈ rootAddSubgroup L, algebraMap K (RatFunc K) x = c :=
  AddSubgroup.mem_map

/-- Additive equivalence between `rootAddSubgroup L` and `constRootSubgroup K L`. -/
def rootEquivConstRoot (L : K[X]) : rootAddSubgroup L ≃+ constRootSubgroup K L :=
  AddSubgroup.equivMapOfInjective (rootAddSubgroup L) (algebraMap K (RatFunc K)).toAddMonoidHom
    (algebraMap K (RatFunc K)).injective

/-- Evaluating `rootEquivConstRoot` applies the constant embedding into `RatFunc K`. -/
@[simp, grind =]
theorem coe_rootEquivConstRoot_apply (L : K[X]) (x : rootAddSubgroup L) :
    (rootEquivConstRoot L x : RatFunc K) = algebraMap K (RatFunc K) (x : K) := rfl

noncomputable instance instFintypeConstRootSubgroup (L : K[X]) :
    Fintype (constRootSubgroup K L) :=
  Fintype.ofEquiv (rootAddSubgroup L) (rootEquivConstRoot L).toEquiv

/-- Every element of `constRootSubgroup K L` is algebraic over `K`. -/
theorem isAlgebraic_of_mem_constRootSubgroup {L : K[X]} {c : RatFunc K}
    (hc : c ∈ constRootSubgroup K L) : IsAlgebraic K c := by
  obtain ⟨x, -, rfl⟩ := mem_constRootSubgroup_iff.mp hc; exact isAlgebraic_algebraMap x

/-- Cardinality of `constRootSubgroup K L` equals that of `rootAddSubgroup L`. -/
@[simp]
theorem card_constRootSubgroup_eq (L : K[X]) :
    Fintype.card (constRootSubgroup K L) = Fintype.card (rootAddSubgroup L) :=
  (Fintype.card_congr (rootEquivConstRoot L).toEquiv).symm

/-- Cardinality of `constRootSubgroup K L` is `p ^ n` for split separable `p`-linearized `L`. -/
theorem card_constRootSubgroup {p n : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) (hdeg : L.natDegree = p ^ n) (hc1 : L.coeff 1 ≠ 0)
    (hsp : L.Splits) : Fintype.card (constRootSubgroup K L) = p ^ n := by
  rw [card_constRootSubgroup_eq, card_rootAddSubgroup hL hdeg hc1 hsp]

/-- The additive polynomial of `constRootSubgroup K L` is the constant-mapped `a_V`. -/
theorem additivePolynomial_constRootSubgroup (L : K[X]) :
    (constRootSubgroup K L).additivePolynomial =
      (rootAddSubgroup L).additivePolynomial.map (algebraMap K (RatFunc K)) := by
  rw [AddSubgroup.additivePolynomial_eq_prod, AddSubgroup.additivePolynomial_eq_prod,
    Polynomial.map_prod]
  exact (Fintype.prod_equiv (rootEquivConstRoot L).toEquiv _ _ fun x ↦ by simp).symm

end LinearizedPolynomialDict

/-! ### 2. Linearized Function Field Construction and Standing Hypotheses -/

section Construction

variable {K : Type*} [Field K]

/-- Order balance at infinity `n_0 = ∑_{j=1}^r m_j deg(q_j) - ∑_{i=1}^s n_i deg(p_i)`. -/
def nZero (s r : ℕ) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) : ℤ :=
  ((∑ j ∈ Finset.Icc 1 r, mExp j * (qPoly j).natDegree : ℕ) : ℤ) -
    ((∑ i ∈ Finset.Icc 1 s, nExp i * (pPoly i).natDegree : ℕ) : ℤ)

/-- Unfolding of `nZero`. -/
theorem nZero_def (s r : ℕ) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) :
    nZero s r pPoly qPoly nExp mExp =
      ((∑ j ∈ Finset.Icc 1 r, mExp j * (qPoly j).natDegree : ℕ) : ℤ) -
        ((∑ i ∈ Finset.Icc 1 s, nExp i * (pPoly i).natDegree : ℕ) : ℤ) := rfl

/-- Negated order balance at infinity `m_0 = -n_0`. -/
def mZero (s r : ℕ) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) : ℤ :=
  -nZero s r pPoly qPoly nExp mExp

/-- Unfolding of `mZero`. -/
theorem mZero_def (s r : ℕ) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) :
    mZero s r pPoly qPoly nExp mExp = -nZero s r pPoly qPoly nExp mExp := rfl

/-- Pole index set `I`: `{1, …, s}` if `n₀ ≤ 0` and `{0, 1, …, s}` if `0 < n₀`. -/
def poleIndexSet (s : ℕ) (n₀ : ℤ) : Finset ℕ :=
  if n₀ ≤ 0 then Finset.Icc 1 s else Finset.Icc 0 s

/-- Unfolding of `poleIndexSet`. -/
theorem poleIndexSet_def (s : ℕ) (n₀ : ℤ) :
    poleIndexSet s n₀ = if n₀ ≤ 0 then Finset.Icc 1 s else Finset.Icc 0 s := rfl

/-- `0 ∈ poleIndexSet s n₀` iff `0 < n₀`. -/
@[simp, grind =]
theorem zero_mem_poleIndexSet_iff {s : ℕ} {n₀ : ℤ} : 0 ∈ poleIndexSet s n₀ ↔ 0 < n₀ := by
  rw [poleIndexSet_def]; split_ifs <;> simp <;> omega

/-- Positive indices in `poleIndexSet s n₀` are `1..s`. -/
theorem mem_poleIndexSet_iff_of_ne_zero {s i : ℕ} {n₀ : ℤ} (hi : i ≠ 0) :
    i ∈ poleIndexSet s n₀ ↔ i ∈ Finset.Icc 1 s := by
  rw [poleIndexSet_def]; split_ifs
  · rfl
  · simp only [Finset.mem_Icc]; omega

/-- Any `i ∈ 1..s` belongs to `poleIndexSet s n₀`. -/
theorem mem_poleIndexSet_of_mem_Icc {s i : ℕ} {n₀ : ℤ} (hi : i ∈ Finset.Icc 1 s) :
    i ∈ poleIndexSet s n₀ :=
  (mem_poleIndexSet_iff_of_ne_zero (by rw [Finset.mem_Icc] at hi; omega)).mpr hi

/-- Zero index set `J`: `{1, …, r}` if `0 ≤ n₀` and `{0, 1, …, r}` if `n₀ < 0`. -/
def zeroIndexSet (r : ℕ) (n₀ : ℤ) : Finset ℕ :=
  if 0 ≤ n₀ then Finset.Icc 1 r else Finset.Icc 0 r

/-- Unfolding of `zeroIndexSet`. -/
theorem zeroIndexSet_def (r : ℕ) (n₀ : ℤ) :
    zeroIndexSet r n₀ = if 0 ≤ n₀ then Finset.Icc 1 r else Finset.Icc 0 r := rfl

/-- `0 ∈ zeroIndexSet r n₀` iff `n₀ < 0`. -/
@[simp, grind =]
theorem zero_mem_zeroIndexSet_iff {r : ℕ} {n₀ : ℤ} : 0 ∈ zeroIndexSet r n₀ ↔ n₀ < 0 := by
  rw [zeroIndexSet_def]; split_ifs <;> simp <;> omega

/-- Positive indices in `zeroIndexSet r n₀` are `1..r`. -/
theorem mem_zeroIndexSet_iff_of_ne_zero {r j : ℕ} {n₀ : ℤ} (hj : j ≠ 0) :
    j ∈ zeroIndexSet r n₀ ↔ j ∈ Finset.Icc 1 r := by
  rw [zeroIndexSet_def]; split_ifs
  · rfl
  · simp only [Finset.mem_Icc]; omega

/-- Any `j ∈ 1..r` belongs to `zeroIndexSet r n₀`. -/
theorem mem_zeroIndexSet_of_mem_Icc {r j : ℕ} {n₀ : ℤ} (hj : j ∈ Finset.Icc 1 r) :
    j ∈ zeroIndexSet r n₀ :=
  (mem_zeroIndexSet_iff_of_ne_zero (by rw [Finset.mem_Icc] at hj; omega)).mpr hj

/-- Base place degree `d_i` for pole places (`d_0 = 1`, `d_i = deg(p_i)` for `i ≠ 0`). -/
def placeDeg (pPoly : ℕ → K[X]) (i : ℕ) : ℕ := if i = 0 then 1 else (pPoly i).natDegree

/-- `placeDeg` at index `0` is `1`. -/
@[simp, grind =] theorem placeDeg_zero (pPoly : ℕ → K[X]) : placeDeg pPoly 0 = 1 := rfl
/-- `placeDeg` at `i ≠ 0` is `(pPoly i).natDegree`. -/
theorem placeDeg_of_ne_zero (pPoly : ℕ → K[X]) {i : ℕ} (hi : i ≠ 0) :
    placeDeg pPoly i = (pPoly i).natDegree := ite_eq_right hi

/-- Base place degree `e_j` for zero places (`e_0 = 1`, `e_j = deg(q_j)` for `j ≠ 0`). -/
def zeroPlaceDeg (qPoly : ℕ → K[X]) (j : ℕ) : ℕ := if j = 0 then 1 else (qPoly j).natDegree

/-- `zeroPlaceDeg` at index `0` is `1`. -/
@[simp, grind =] theorem zeroPlaceDeg_zero (qPoly : ℕ → K[X]) : zeroPlaceDeg qPoly 0 = 1 := rfl
/-- `zeroPlaceDeg` at `j ≠ 0` is `(qPoly j).natDegree`. -/
theorem zeroPlaceDeg_of_ne_zero (qPoly : ℕ → K[X]) {j : ℕ} (hj : j ≠ 0) :
    zeroPlaceDeg qPoly j = (qPoly j).natDegree := ite_eq_right hj

/-- Pole multiplicity `n_i` as `ℕ` on `i ∈ I` (`n_0.toNat` at `0`, `nExp i` for `i ≠ 0`). -/
def poleMult (nExp : ℕ → ℕ) (n₀ : ℤ) (i : ℕ) : ℕ := if i = 0 then n₀.toNat else nExp i

/-- `poleMult` at index `0` is `n₀.toNat`. -/
@[simp, grind =]
theorem poleMult_zero (nExp : ℕ → ℕ) (n₀ : ℤ) : poleMult nExp n₀ 0 = n₀.toNat := rfl
/-- `poleMult` at `i ≠ 0` is `nExp i`. -/
theorem poleMult_of_ne_zero (nExp : ℕ → ℕ) (n₀ : ℤ) {i : ℕ} (hi : i ≠ 0) :
    poleMult nExp n₀ i = nExp i := ite_eq_right hi

/-- Zero multiplicity `m_j` as `ℕ` on `j ∈ J` (`(-n_0).toNat` at `0`, `mExp j` for `j ≠ 0`). -/
def zeroMult (mExp : ℕ → ℕ) (n₀ : ℤ) (j : ℕ) : ℕ := if j = 0 then (-n₀).toNat else mExp j

/-- `zeroMult` at index `0` is `(-n₀).toNat`. -/
@[simp, grind =]
theorem zeroMult_zero (mExp : ℕ → ℕ) (n₀ : ℤ) : zeroMult mExp n₀ 0 = (-n₀).toNat := rfl
/-- `zeroMult` at `j ≠ 0` is `mExp j`. -/
theorem zeroMult_of_ne_zero (mExp : ℕ → ℕ) (n₀ : ℤ) {j : ℕ} (hj : j ≠ 0) :
    zeroMult mExp n₀ j = mExp j := ite_eq_right hj

/-- Weighted degree balance `∑_{i ∈ I} n_i d_i = ∑_{j ∈ J} m_j e_j`. -/
theorem sum_poleMult_mul_placeDeg_eq (s r : ℕ) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    ∑ i ∈ poleIndexSet s n₀, poleMult nExp n₀ i * placeDeg pPoly i =
      ∑ j ∈ zeroIndexSet r n₀, zeroMult mExp n₀ j * zeroPlaceDeg qPoly j := by
  intro n₀
  have hIcc0 : ∀ k : ℕ, Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := fun k ↦ by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0not : ∀ k : ℕ, 0 ∉ Finset.Icc 1 k := by simp
  have hsumP : ∑ i ∈ Finset.Icc 1 s, poleMult nExp n₀ i * placeDeg pPoly i =
      ∑ i ∈ Finset.Icc 1 s, nExp i * (pPoly i).natDegree :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi0 : i ≠ 0 := by rw [Finset.mem_Icc] at hi; omega
      rw [poleMult_of_ne_zero _ _ hi0, placeDeg_of_ne_zero _ hi0]
  have hsumQ : ∑ j ∈ Finset.Icc 1 r, zeroMult mExp n₀ j * zeroPlaceDeg qPoly j =
      ∑ j ∈ Finset.Icc 1 r, mExp j * (qPoly j).natDegree :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
      rw [zeroMult_of_ne_zero _ _ hj0, zeroPlaceDeg_of_ne_zero _ hj0]
  have hn₀_eq : n₀ = ((∑ j ∈ Finset.Icc 1 r, mExp j * (qPoly j).natDegree : ℕ) : ℤ) -
      ((∑ i ∈ Finset.Icc 1 s, nExp i * (pPoly i).natDegree : ℕ) : ℤ) := rfl
  rw [poleIndexSet_def, zeroIndexSet_def]
  by_cases hle : n₀ ≤ 0
  · rw [ite_eq_left hle, hsumP]
    by_cases hge : 0 ≤ n₀
    · rw [ite_eq_left hge, hsumQ]; omega
    · rw [ite_eq_right hge, hIcc0 r, Finset.sum_insert (h0not r), hsumQ, zeroMult_zero,
        zeroPlaceDeg_zero, mul_one]; omega
  · have hge : 0 ≤ n₀ := by omega
    rw [ite_eq_right hle, ite_eq_left hge, hIcc0 s, Finset.sum_insert (h0not s), hsumP, hsumQ,
      poleMult_zero, placeDeg_zero, mul_one]; omega

/-- Total weighted pole order `m = ∑_{i ∈ I} n_i d_i`. -/
def totalPoleOrder (s r : ℕ) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) : ℕ :=
  let n₀ := nZero s r pPoly qPoly nExp mExp
  ∑ i ∈ poleIndexSet s n₀, poleMult nExp n₀ i * placeDeg pPoly i

/-- Unfolding of `totalPoleOrder`. -/
theorem totalPoleOrder_def (s r : ℕ) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) :
    totalPoleOrder s r pPoly qPoly nExp mExp =
      ∑ i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        poleMult nExp (nZero s r pPoly qPoly nExp mExp) i * placeDeg pPoly i := rfl

section EquationObjects

variable (K) (L : K[X]) (s r : ℕ) (α : K) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ)

/-- Right-hand side `α · (∏_{j=1}^r q_j(x)^{m_j}) / (∏_{i=1}^s p_i(x)^{n_i})` in `RatFunc K`. -/
noncomputable def rhsRatFunc : RatFunc K :=
  algebraMap K (RatFunc K) α *
    (∏ j ∈ Finset.Icc 1 r, algebraMap K[X] (RatFunc K) (qPoly j) ^ mExp j) /
    (∏ i ∈ Finset.Icc 1 s, algebraMap K[X] (RatFunc K) (pPoly i) ^ nExp i)

/-- Unfolding of `rhsRatFunc`. -/
theorem rhsRatFunc_def : rhsRatFunc K s r α pPoly qPoly nExp mExp =
    algebraMap K (RatFunc K) α *
      (∏ j ∈ Finset.Icc 1 r, algebraMap K[X] (RatFunc K) (qPoly j) ^ mExp j) /
      (∏ i ∈ Finset.Icc 1 s, algebraMap K[X] (RatFunc K) (pPoly i) ^ nExp i) := rfl

/-- Monic-normalized right-hand side `L.leadingCoeff⁻¹ · rhsRatFunc` in `RatFunc K`. -/
noncomputable def monicRhsRatFunc : RatFunc K :=
  algebraMap K (RatFunc K) L.leadingCoeff⁻¹ * rhsRatFunc K s r α pPoly qPoly nExp mExp

/-- Unfolding of `monicRhsRatFunc`. -/
theorem monicRhsRatFunc_def : monicRhsRatFunc K L s r α pPoly qPoly nExp mExp =
    algebraMap K (RatFunc K) L.leadingCoeff⁻¹ * rhsRatFunc K s r α pPoly qPoly nExp mExp := rfl

/-- Unnormalized defining polynomial `L(Y) - rhsRatFunc` in `(RatFunc K)[X]`. -/
noncomputable def equationPolynomial : (RatFunc K)[X] :=
  L.map (algebraMap K (RatFunc K)) - C (rhsRatFunc K s r α pPoly qPoly nExp mExp)

/-- Unfolding of `equationPolynomial`. -/
theorem equationPolynomial_def : equationPolynomial K L s r α pPoly qPoly nExp mExp =
    L.map (algebraMap K (RatFunc K)) - C (rhsRatFunc K s r α pPoly qPoly nExp mExp) := rfl

/-- Monic-normalized defining polynomial `L.leadingCoeff⁻¹ · equationPolynomial` over `RatFunc K`.
-/
noncomputable def monicEquationPolynomial : (RatFunc K)[X] :=
  C (algebraMap K (RatFunc K) L.leadingCoeff⁻¹) *
    equationPolynomial K L s r α pPoly qPoly nExp mExp

/-- Unfolding of `monicEquationPolynomial`. -/
theorem monicEquationPolynomial_def : monicEquationPolynomial K L s r α pPoly qPoly nExp mExp =
    C (algebraMap K (RatFunc K) L.leadingCoeff⁻¹) *
      equationPolynomial K L s r α pPoly qPoly nExp mExp := rfl

/-- Linearized function field `F = K(x, y)` adjoining a root of `monicEquationPolynomial`. -/
abbrev FunctionField : Type _ :=
  AdjoinRoot (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp)

/-- The `x`-coordinate in `FunctionField`: the image of `RatFunc.X`. -/
noncomputable def genX : FunctionField K L s r α pPoly qPoly nExp mExp :=
  algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) RatFunc.X

/-- Unfolding of `genX`. -/
theorem genX_def : genX K L s r α pPoly qPoly nExp mExp =
    algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) RatFunc.X := rfl

/-- The `y`-coordinate in `FunctionField`: the adjoined root of `monicEquationPolynomial`. -/
noncomputable def genY : FunctionField K L s r α pPoly qPoly nExp mExp :=
  AdjoinRoot.root (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp)

/-- Unfolding of `genY`. -/
theorem genY_def : genY K L s r α pPoly qPoly nExp mExp =
    AdjoinRoot.root (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp) := rfl

end EquationObjects

/-- Rewrites `rhsRatFunc` using `0..r` and `0..s` products including `q_0^{m_0}` and `p_0^{n_0}`. -/
theorem rhsRatFunc_eq_zpow_Icc_zero {s r : ℕ} (α : K) {pPoly qPoly : ℕ → K[X]}
    (nExp mExp : ℕ → ℕ) (hp0 : pPoly 0 = 1) (hq0 : qPoly 0 = 1) :
    rhsRatFunc K s r α pPoly qPoly nExp mExp = algebraMap K (RatFunc K) α *
        (∏ j ∈ Finset.Icc 0 r, algebraMap K[X] (RatFunc K) (qPoly j) ^
          (if j = 0 then mZero s r pPoly qPoly nExp mExp else (mExp j : ℤ))) /
        (∏ i ∈ Finset.Icc 0 s, algebraMap K[X] (RatFunc K) (pPoly i) ^
          (if i = 0 then nZero s r pPoly qPoly nExp mExp else (nExp i : ℤ))) := by
  have hIcc0 : ∀ k : ℕ, Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := fun k ↦ by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0not : ∀ k : ℕ, 0 ∉ Finset.Icc 1 k := by simp
  have hprodQ : ∏ j ∈ Finset.Icc 1 r, algebraMap K[X] (RatFunc K) (qPoly j) ^ mExp j =
      ∏ j ∈ Finset.Icc 1 r, algebraMap K[X] (RatFunc K) (qPoly j) ^
        (if j = 0 then mZero s r pPoly qPoly nExp mExp else (mExp j : ℤ)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [ite_eq_right (by rw [Finset.mem_Icc] at hj; omega), zpow_natCast]
  have hprodP : ∏ i ∈ Finset.Icc 1 s, algebraMap K[X] (RatFunc K) (pPoly i) ^ nExp i =
      ∏ i ∈ Finset.Icc 1 s, algebraMap K[X] (RatFunc K) (pPoly i) ^
        (if i = 0 then nZero s r pPoly qPoly nExp mExp else (nExp i : ℤ)) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [ite_eq_right (by rw [Finset.mem_Icc] at hi; omega), zpow_natCast]
  rw [hIcc0 r, hIcc0 s, Finset.prod_insert (h0not r), Finset.prod_insert (h0not s),
    hq0, hp0, map_one, one_zpow, one_zpow, one_mul, one_mul, rhsRatFunc_def, hprodQ, hprodP]

/-- Monic defining polynomial in additive polynomial form `a_V(X) - monicRhsRatFunc`. -/
theorem monicEquationPolynomial_eq_additivePolynomial_sub_C {p n : ℕ} [Fact p.Prime] [CharP K p]
    {L : K[X]} (hL : L.IsQLinearized p) (hdeg : L.natDegree = p ^ n) (hc1 : L.coeff 1 ≠ 0)
    (hsp : L.Splits) (s r : ℕ) (α : K) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) :
    monicEquationPolynomial K L s r α pPoly qPoly nExp mExp =
      (constRootSubgroup K L).additivePolynomial -
        C (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp) := by
  have hlc : L.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_coeff_one_ne_zero hc1)
  have hmap : L.map (algebraMap K (RatFunc K)) =
      C (algebraMap K (RatFunc K) L.leadingCoeff) *
        (rootAddSubgroup L).additivePolynomial.map (algebraMap K (RatFunc K)) := by
    conv_lhs => rw [eq_C_leadingCoeff_mul_additivePolynomial hL hdeg hc1 hsp]
    rw [Polynomial.map_mul, map_C]
  rw [monicEquationPolynomial_def, equationPolynomial_def, mul_sub, ← C_mul,
    ← monicRhsRatFunc_def, additivePolynomial_constRootSubgroup, hmap, ← mul_assoc, ← C_mul,
    ← map_mul, inv_mul_cancel₀ hlc, map_one, C_1, one_mul]

/-- `genY` is a root of `monicEquationPolynomial`. -/
@[simp]
theorem aeval_genY_monicEquationPolynomial (L : K[X]) (s r : ℕ) (α : K) (pPoly qPoly : ℕ → K[X])
    (nExp mExp : ℕ → ℕ) :
    aeval (genY K L s r α pPoly qPoly nExp mExp)
      (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp) = 0 := by
  rw [genY_def, aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]

/-- Defining linearized curve equation `L(genY) = rhsRatFunc` in `FunctionField`. -/
theorem aeval_genY_eq_rhsRatFunc {L : K[X]} (hL0 : L ≠ 0) (s r : ℕ) (α : K)
    (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) :
    aeval (genY K L s r α pPoly qPoly nExp mExp) L =
      algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)
        (rhsRatFunc K s r α pPoly qPoly nExp mExp) := by
  have hlc : L.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hL0
  have h : aeval (genY K L s r α pPoly qPoly nExp mExp)
      (C (algebraMap K (RatFunc K) L.leadingCoeff⁻¹) *
        equationPolynomial K L s r α pPoly qPoly nExp mExp) = 0 :=
    (congrArg (aeval (genY K L s r α pPoly qPoly nExp mExp))
      (monicEquationPolynomial_def K L s r α pPoly qPoly nExp mExp)).symm.trans
      (aeval_genY_monicEquationPolynomial L s r α pPoly qPoly nExp mExp)
  rw [map_mul, aeval_C] at h
  have hmul := congrArg
    (algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)
      (algebraMap K (RatFunc K) L.leadingCoeff) * ·) h
  rw [mul_zero, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hlc, map_one, map_one,
    one_mul] at hmul
  rwa [equationPolynomial_def, map_sub, aeval_map_algebraMap, aeval_C, sub_eq_zero] at hmul

/-- Additive-polynomial curve equation `a_V(genY) = monicRhsRatFunc`. -/
theorem aeval_genY_additivePolynomial {p n : ℕ} [Fact p.Prime] [CharP K p] {L : K[X]}
    (hL : L.IsQLinearized p) (hdeg : L.natDegree = p ^ n) (hc1 : L.coeff 1 ≠ 0)
    (hsp : L.Splits) (s r : ℕ) (α : K) (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) :
    aeval (genY K L s r α pPoly qPoly nExp mExp) (constRootSubgroup K L).additivePolynomial =
      algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)
        (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp) := by
  have h : aeval (genY K L s r α pPoly qPoly nExp mExp)
      ((constRootSubgroup K L).additivePolynomial -
        C (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp)) = 0 :=
    (congrArg (aeval (genY K L s r α pPoly qPoly nExp mExp))
      (monicEquationPolynomial_eq_additivePolynomial_sub_C
        hL hdeg hc1 hsp s r α pPoly qPoly nExp mExp)).symm.trans
      (aeval_genY_monicEquationPolynomial L s r α pPoly qPoly nExp mExp)
  rwa [map_sub, aeval_C, sub_eq_zero] at h

end Construction

/-- Standing hypotheses on the linearized function field equation
`L(y) = α · (∏_{j=0}^r q_j(x)^{m_j}) / (∏_{i=0}^s p_i(x)^{n_i})` over `K(x)`. -/
class IsLinearizedEquation (K : Type*) [Field K] (p n : outParam ℕ) (L : K[X]) (s r : ℕ) (α : K)
    (pPoly qPoly : ℕ → K[X]) (nExp mExp : ℕ → ℕ) : Prop where
  /-- `L` is `p`-linearized. -/
  isQLinearized : L.IsQLinearized p
  /-- The degree exponent `n` is positive (`p ^ n ≥ 2`, so `F / K(x)` is nontrivial). -/
  n_pos : 0 < n
  /-- `L` has degree `p ^ n`. -/
  natDegree_eq : L.natDegree = p ^ n
  /-- `L.coeff 1 ≠ 0`, making `L` separable in characteristic `p`. -/
  coeff_one_ne_zero : L.coeff 1 ≠ 0
  /-- `L` splits completely over `K`. -/
  splits : L.Splits
  /-- At least one of `s` or `r` is nonzero. -/
  sr_ne_zero : (s, r) ≠ (0, 0)
  /-- The leading scalar `α` is nonzero. -/
  alpha_ne_zero : α ≠ 0
  /-- Normalization `p_0 = 1`. -/
  pPoly_zero : pPoly 0 = 1
  /-- Normalization `q_0 = 1`. -/
  qPoly_zero : qPoly 0 = 1
  /-- Each `p_i` (`1 ≤ i ≤ s`) is monic. -/
  pPoly_monic : ∀ {i : ℕ}, i ∈ Finset.Icc 1 s → (pPoly i).Monic
  /-- Each `p_i` (`1 ≤ i ≤ s`) is irreducible in `K[X]`. -/
  pPoly_irreducible : ∀ {i : ℕ}, i ∈ Finset.Icc 1 s → Irreducible (pPoly i)
  /-- Each `n_i` (`1 ≤ i ≤ s`) is positive. -/
  nExp_pos : ∀ {i : ℕ}, i ∈ Finset.Icc 1 s → 0 < nExp i
  /-- Each `n_i` (`1 ≤ i ≤ s`) is coprime to `p`. -/
  nExp_coprime : ∀ {i : ℕ}, i ∈ Finset.Icc 1 s → Nat.Coprime (nExp i) p
  /-- Each `q_j` (`1 ≤ j ≤ r`) is monic. -/
  qPoly_monic : ∀ {j : ℕ}, j ∈ Finset.Icc 1 r → (qPoly j).Monic
  /-- Each `q_j` (`1 ≤ j ≤ r`) is irreducible in `K[X]`. -/
  qPoly_irreducible : ∀ {j : ℕ}, j ∈ Finset.Icc 1 r → Irreducible (qPoly j)
  /-- Each `m_j` (`1 ≤ j ≤ r`) is positive. -/
  mExp_pos : ∀ {j : ℕ}, j ∈ Finset.Icc 1 r → 0 < mExp j
  /-- `p_1, …, p_s` are pairwise distinct. -/
  pPoly_injOn : Set.InjOn pPoly (Finset.Icc 1 s)
  /-- `q_1, …, q_r` are pairwise distinct. -/
  qPoly_injOn : Set.InjOn qPoly (Finset.Icc 1 r)
  /-- `p_1, …, p_s` and `q_1, …, q_r` are disjoint. -/
  pPoly_ne_qPoly : ∀ {i j : ℕ}, i ∈ Finset.Icc 1 s → j ∈ Finset.Icc 1 r → pPoly i ≠ qPoly j
  /-- Either `n_0 ≤ 0`, or `0 < n_0` and `gcd(n_0, p) = 1`. -/
  nZero_le_zero_or_pos_coprime :
    nZero s r pPoly qPoly nExp mExp ≤ 0 ∨
      (0 < nZero s r pPoly qPoly nExp mExp ∧
        Nat.Coprime (nZero s r pPoly qPoly nExp mExp).toNat p)

/-! ### 3. Base Places, Valuation Orders on `RatFunc K`, and Field Extension Structure -/

section BasePlacesAndIrreducibility

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}

/-- `L ≠ 0` follows from `IsLinearizedEquation`. -/
theorem IsLinearizedEquation.L_ne_zero
    (h : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) : L ≠ 0 :=
  ne_zero_of_coeff_one_ne_zero h.coeff_one_ne_zero

/-- `L.leadingCoeff ≠ 0` follows from `IsLinearizedEquation`. -/
theorem IsLinearizedEquation.leadingCoeff_ne_zero
    (h : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) : L.leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr h.L_ne_zero

/-- The pole index set `I` is nonempty under `IsLinearizedEquation`. -/
theorem poleIndexSet_nonempty (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) :
    (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).Nonempty := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ heq.sr_ne_zero (hr0 ▸ rfl)
    have h1 : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
    have hpos := Nat.mul_pos (heq.mExp_pos h1) (heq.qPoly_irreducible h1).natDegree_pos
    have hsum : 0 < ∑ j ∈ Finset.Icc 1 r, mExp j * (qPoly j).natDegree := lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun j ↦ mExp j * (qPoly j).natDegree)
        (fun _ _ ↦ Nat.zero_le _) h1)
    have hn0 : 0 < nZero 0 r pPoly qPoly nExp mExp := by
      rw [nZero_def, Finset.Icc_eq_empty_of_lt (by decide : 1 > 0), Finset.sum_empty, Nat.cast_zero,
        sub_zero, Int.natCast_pos]; exact hsum
    exact ⟨0, zero_mem_poleIndexSet_iff.mpr hn0⟩
  · exact ⟨1, mem_poleIndexSet_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩)⟩

/-- Every pole multiplicity `poleMult` on `i ∈ I` is positive. -/
theorem poleMult_pos (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) {i : ℕ}
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    0 < poleMult nExp (nZero s r pPoly qPoly nExp mExp) i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · have := zero_mem_poleIndexSet_iff.mp hi; rw [poleMult_zero]; omega
  · rw [poleMult_of_ne_zero _ _ hi0]
    exact heq.nExp_pos ((mem_poleIndexSet_iff_of_ne_zero hi0).mp hi)

/-- Every pole multiplicity `poleMult` on `i ∈ I` is coprime to `p`. -/
theorem poleMult_coprime (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) {i : ℕ}
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    Nat.Coprime (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i) p := by
  rcases eq_or_ne i 0 with rfl | hi0
  · have := zero_mem_poleIndexSet_iff.mp hi; rw [poleMult_zero]
    exact heq.nZero_le_zero_or_pos_coprime.elim (fun hle ↦ by omega) And.right
  · rw [poleMult_of_ne_zero _ _ hi0]
    exact heq.nExp_coprime ((mem_poleIndexSet_iff_of_ne_zero hi0).mp hi)

/-- Every pole place degree `placeDeg` on `i ∈ I` is positive. -/
theorem placeDeg_pos (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) {i : ℕ}
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) : 0 < placeDeg pPoly i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rw [placeDeg_of_ne_zero _ hi0]
    exact (heq.pPoly_irreducible ((mem_poleIndexSet_iff_of_ne_zero hi0).mp hi)).natDegree_pos

/-- Every zero multiplicity `zeroMult` on `j ∈ J` is positive. -/
theorem zeroMult_pos (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) {j : ℕ}
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) :
    0 < zeroMult mExp (nZero s r pPoly qPoly nExp mExp) j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · have := zero_mem_zeroIndexSet_iff.mp hj; rw [zeroMult_zero]; omega
  · rw [zeroMult_of_ne_zero _ _ hj0]
    exact heq.mExp_pos ((mem_zeroIndexSet_iff_of_ne_zero hj0).mp hj)

/-- Base pole place `P_i ∈ Place K (RatFunc K)` (`i ∈ I`): `Place.infty K` at `0`, `P_{p_i}` for
`1 ≤ i ≤ s`. -/
noncomputable def basePolePlace (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (i : ℕ) (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) : Place K (RatFunc K) :=
  if hi0 : i = 0 then Place.infty K
  else Place.adicOfIrreducible (heq.pPoly_irreducible ((mem_poleIndexSet_iff_of_ne_zero hi0).mp hi))

/-- `basePolePlace` at `i = 0` is `Place.infty K`. -/
@[simp, grind =]
theorem basePolePlace_zero (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (hi : 0 ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    basePolePlace heq 0 hi = Place.infty K := rfl

/-- `basePolePlace` at `i ≠ 0` is `Place.adicOfIrreducible` of `p_i`. -/
theorem basePolePlace_of_ne_zero (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    {i : ℕ} (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (hi0 : i ≠ 0) :
    basePolePlace heq i hi = Place.adicOfIrreducible
      (heq.pPoly_irreducible ((mem_poleIndexSet_iff_of_ne_zero hi0).mp hi)) := dite_eq_right hi0

/-- The degree of `basePolePlace heq i hi` is `placeDeg pPoly i`. -/
@[simp, grind =]
theorem degree_basePolePlace (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (i : ℕ) (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    (basePolePlace heq i hi).degree = placeDeg pPoly i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rw [basePolePlace_of_ne_zero heq hi hi0, Place.degree_adicOfIrreducible,
      placeDeg_of_ne_zero _ hi0]

/-- `i ↦ basePolePlace heq i hi` is injective on `poleIndexSet`. -/
theorem basePolePlace_injective (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    {i₁ i₂ : ℕ} (hi₁ : i₁ ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hi₂ : i₂ ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (h : basePolePlace heq i₁ hi₁ = basePolePlace heq i₂ hi₂) : i₁ = i₂ := by
  rcases eq_or_ne i₁ 0 with rfl | h1 <;> rcases eq_or_ne i₂ 0 with rfl | h2
  · rfl
  · rw [basePolePlace_zero, basePolePlace_of_ne_zero heq hi₂ h2] at h
    exact False.elim ((Place.adicOfIrreducible_ne_infty _).symm h)
  · rw [basePolePlace_of_ne_zero heq hi₁ h1, basePolePlace_zero] at h
    exact False.elim (Place.adicOfIrreducible_ne_infty _ h)
  · rw [basePolePlace_of_ne_zero heq hi₁ h1, basePolePlace_of_ne_zero heq hi₂ h2,
      Place.adicOfIrreducible_eq_adicOfIrreducible_iff] at h
    have hm1 := (mem_poleIndexSet_iff_of_ne_zero h1).mp hi₁
    have hm2 := (mem_poleIndexSet_iff_of_ne_zero h2).mp hi₂
    exact heq.pPoly_injOn hm1 hm2
      (eq_of_monic_of_associated (heq.pPoly_monic hm1) (heq.pPoly_monic hm2) h)

/-- Base zero place `S_j ∈ Place K (RatFunc K)` (`j ∈ J`): `Place.infty K` at `0`, `P_{q_j}` for
`1 ≤ j ≤ r`. -/
noncomputable def baseZeroPlace (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (j : ℕ) (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) : Place K (RatFunc K) :=
  if hj0 : j = 0 then Place.infty K
  else Place.adicOfIrreducible (heq.qPoly_irreducible ((mem_zeroIndexSet_iff_of_ne_zero hj0).mp hj))

/-- `baseZeroPlace` at `j = 0` is `Place.infty K`. -/
@[simp, grind =]
theorem baseZeroPlace_zero (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (hj : 0 ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) :
    baseZeroPlace heq 0 hj = Place.infty K := rfl

/-- `baseZeroPlace` at `j ≠ 0` is `Place.adicOfIrreducible` of `q_j`. -/
theorem baseZeroPlace_of_ne_zero (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    {j : ℕ} (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) (hj0 : j ≠ 0) :
    baseZeroPlace heq j hj = Place.adicOfIrreducible
      (heq.qPoly_irreducible ((mem_zeroIndexSet_iff_of_ne_zero hj0).mp hj)) := dite_eq_right hj0

/-- The degree of `baseZeroPlace heq j hj` is `zeroPlaceDeg qPoly j`. -/
@[simp, grind =]
theorem degree_baseZeroPlace (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (j : ℕ) (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) :
    (baseZeroPlace heq j hj).degree = zeroPlaceDeg qPoly j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rw [baseZeroPlace_of_ne_zero heq hj hj0, Place.degree_adicOfIrreducible,
      zeroPlaceDeg_of_ne_zero _ hj0]

/-- `j ↦ baseZeroPlace heq j hj` is injective on `zeroIndexSet`. -/
theorem baseZeroPlace_injective (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp))
    (hj₂ : j₂ ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp))
    (h : baseZeroPlace heq j₁ hj₁ = baseZeroPlace heq j₂ hj₂) : j₁ = j₂ := by
  rcases eq_or_ne j₁ 0 with rfl | h1 <;> rcases eq_or_ne j₂ 0 with rfl | h2
  · rfl
  · rw [baseZeroPlace_zero, baseZeroPlace_of_ne_zero heq hj₂ h2] at h
    exact False.elim ((Place.adicOfIrreducible_ne_infty _).symm h)
  · rw [baseZeroPlace_of_ne_zero heq hj₁ h1, baseZeroPlace_zero] at h
    exact False.elim (Place.adicOfIrreducible_ne_infty _ h)
  · rw [baseZeroPlace_of_ne_zero heq hj₁ h1, baseZeroPlace_of_ne_zero heq hj₂ h2,
      Place.adicOfIrreducible_eq_adicOfIrreducible_iff] at h
    have hm1 := (mem_zeroIndexSet_iff_of_ne_zero h1).mp hj₁
    have hm2 := (mem_zeroIndexSet_iff_of_ne_zero h2).mp hj₂
    exact heq.qPoly_injOn hm1 hm2
      (eq_of_monic_of_associated (heq.qPoly_monic hm1) (heq.qPoly_monic hm2) h)

/-- Base pole places and base zero places are disjoint. -/
theorem basePolePlace_ne_baseZeroPlace
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) {i j : ℕ}
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) :
    basePolePlace heq i hi ≠ baseZeroPlace heq j hj := by
  intro h
  rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
  · have := zero_mem_poleIndexSet_iff.mp hi; have := zero_mem_zeroIndexSet_iff.mp hj; omega
  · rw [basePolePlace_zero, baseZeroPlace_of_ne_zero heq hj hj0] at h
    exact (Place.adicOfIrreducible_ne_infty _).symm h
  · rw [basePolePlace_of_ne_zero heq hi hi0, baseZeroPlace_zero] at h
    exact Place.adicOfIrreducible_ne_infty _ h
  · rw [basePolePlace_of_ne_zero heq hi hi0, baseZeroPlace_of_ne_zero heq hj hj0,
      Place.adicOfIrreducible_eq_adicOfIrreducible_iff] at h
    have hmP := (mem_poleIndexSet_iff_of_ne_zero hi0).mp hi
    have hmQ := (mem_zeroIndexSet_iff_of_ne_zero hj0).mp hj
    exact heq.pPoly_ne_qPoly hmP hmQ
      (eq_of_monic_of_associated (heq.pPoly_monic hmP) (heq.qPoly_monic hmQ) h)

/-- `rhsRatFunc` is nonzero in `RatFunc K` under `IsLinearizedEquation`. -/
theorem rhsRatFunc_ne_zero (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) :
    rhsRatFunc K s r α pPoly qPoly nExp mExp ≠ 0 := by
  rw [rhsRatFunc_def]
  refine div_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr heq.alpha_ne_zero) ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero _ (RatFunc.algebraMap_ne_zero (heq.qPoly_irreducible hj).ne_zero)
  · exact Finset.prod_ne_zero_iff.mpr fun i hi ↦
      pow_ne_zero _ (RatFunc.algebraMap_ne_zero (heq.pPoly_irreducible hi).ne_zero)

/-- `monicRhsRatFunc` is nonzero in `RatFunc K` under `IsLinearizedEquation`. -/
theorem monicRhsRatFunc_ne_zero (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) :
    monicRhsRatFunc K L s r α pPoly qPoly nExp mExp ≠ 0 :=
  mul_ne_zero ((_root_.map_ne_zero _).mpr (inv_ne_zero heq.leadingCoeff_ne_zero))
    (rhsRatFunc_ne_zero heq)

private lemma ord_rhsRatFunc_expand (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (P : Place K (RatFunc K)) :
    P.ord (rhsRatFunc K s r α pPoly qPoly nExp mExp) =
      (∑ j ∈ Finset.Icc 1 r, (mExp j : ℤ) * P.ord (algebraMap K[X] (RatFunc K) (qPoly j))) -
        (∑ i ∈ Finset.Icc 1 s, (nExp i : ℤ) * P.ord (algebraMap K[X] (RatFunc K) (pPoly i))) := by
  have hα : algebraMap K (RatFunc K) α ≠ 0 := (_root_.map_ne_zero _).mpr heq.alpha_ne_zero
  have hQ : ∀ j ∈ Finset.Icc 1 r, algebraMap K[X] (RatFunc K) (qPoly j) ^ mExp j ≠ 0 :=
    fun j hj ↦ pow_ne_zero _ (RatFunc.algebraMap_ne_zero (heq.qPoly_irreducible hj).ne_zero)
  have hP : ∀ i ∈ Finset.Icc 1 s, algebraMap K[X] (RatFunc K) (pPoly i) ^ nExp i ≠ 0 :=
    fun i hi ↦ pow_ne_zero _ (RatFunc.algebraMap_ne_zero (heq.pPoly_irreducible hi).ne_zero)
  rw [rhsRatFunc_def, P.ord_div (mul_ne_zero hα (Finset.prod_ne_zero_iff.mpr hQ))
      (Finset.prod_ne_zero_iff.mpr hP),
    P.ord_mul hα (Finset.prod_ne_zero_iff.mpr hQ), Place.ord_algebraMap, zero_add,
    P.ord_prod _ hQ, P.ord_prod _ hP]
  simp only [Place.ord_pow]

/-- `monicRhsRatFunc` and `rhsRatFunc` have equal order at every place of `RatFunc K`. -/
@[simp]
theorem ord_monicRhsRatFunc_eq (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (P : Place K (RatFunc K)) : P.ord (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp) =
      P.ord (rhsRatFunc K s r α pPoly qPoly nExp mExp) := by
  rw [monicRhsRatFunc_def, P.ord_mul
    ((_root_.map_ne_zero _).mpr (inv_ne_zero heq.leadingCoeff_ne_zero)) (rhsRatFunc_ne_zero heq),
    Place.ord_algebraMap, zero_add]

/-- Order of `rhsRatFunc` at `Place.infty K` is `-n_0`. -/
theorem ord_infty_rhsRatFunc (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) :
    (Place.infty K).ord (rhsRatFunc K s r α pPoly qPoly nExp mExp) =
      -nZero s r pPoly qPoly nExp mExp := by
  rw [ord_rhsRatFunc_expand heq, nZero_def]
  have hsum : ∀ (k : ℕ) (e : ℕ → ℕ) (f : ℕ → K[X]),
      ∑ j ∈ Finset.Icc 1 k, (e j : ℤ) * (Place.infty K).ord (algebraMap K[X] (RatFunc K) (f j)) =
        -((∑ j ∈ Finset.Icc 1 k, e j * (f j).natDegree : ℕ) : ℤ) := fun k e f ↦ by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Place.ord_infty, RatFunc.intDegree_polynomial]; push_cast; ring
  rw [hsum, hsum]; ring

/-- Order of `rhsRatFunc` at `basePolePlace heq i hi` is `-n_i`. -/
@[simp, grind =]
theorem ord_basePolePlace_rhsRatFunc
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (i : ℕ) (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    (basePolePlace heq i hi).ord (rhsRatFunc K s r α pPoly qPoly nExp mExp) =
      -(poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · have := zero_mem_poleIndexSet_iff.mp hi
    rw [basePolePlace_zero, ord_infty_rhsRatFunc heq, poleMult_zero]; omega
  · classical
    have hmP := (mem_poleIndexSet_iff_of_ne_zero hi0).mp hi
    rw [basePolePlace_of_ne_zero heq hi hi0, poleMult_of_ne_zero _ _ hi0, ord_rhsRatFunc_expand heq]
    have hsumQ : ∑ j ∈ Finset.Icc 1 r, (mExp j : ℤ) *
        (Place.adicOfIrreducible (heq.pPoly_irreducible hmP)).ord
          (algebraMap K[X] (RatFunc K) (qPoly j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Place.ord_adicOfIrreducible_algebraMap_irreducible _ (heq.qPoly_irreducible hj),
          ite_eq_right, mul_zero]
        exact fun hassoc ↦ heq.pPoly_ne_qPoly hmP hj
          (eq_of_monic_of_associated (heq.pPoly_monic hmP) (heq.qPoly_monic hj) hassoc)
    have hsumP : ∑ i' ∈ Finset.Icc 1 s, (nExp i' : ℤ) *
        (Place.adicOfIrreducible (heq.pPoly_irreducible hmP)).ord
          (algebraMap K[X] (RatFunc K) (pPoly i')) = (nExp i : ℤ) := by
      rw [Finset.sum_eq_single i]
      · rw [Place.ord_adicOfIrreducible_algebraMap_irreducible _ (heq.pPoly_irreducible hmP),
          ite_eq_left (Associated.refl _), mul_one]
      · intro i' hi' hne
        rw [Place.ord_adicOfIrreducible_algebraMap_irreducible _ (heq.pPoly_irreducible hi'),
          ite_eq_right, mul_zero]
        exact fun hassoc ↦ hne (heq.pPoly_injOn hi' hmP
          (eq_of_monic_of_associated (heq.pPoly_monic hi') (heq.pPoly_monic hmP) hassoc.symm))
      · exact fun hnot ↦ False.elim (hnot hmP)
    rw [hsumQ, hsumP, zero_sub]

/-- Order of `rhsRatFunc` at `baseZeroPlace heq j hj` is `m_j`. -/
@[simp, grind =]
theorem ord_baseZeroPlace_rhsRatFunc
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (j : ℕ) (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) :
    (baseZeroPlace heq j hj).ord (rhsRatFunc K s r α pPoly qPoly nExp mExp) =
      (zeroMult mExp (nZero s r pPoly qPoly nExp mExp) j : ℤ) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · have := zero_mem_zeroIndexSet_iff.mp hj
    rw [baseZeroPlace_zero, ord_infty_rhsRatFunc heq, zeroMult_zero]; omega
  · classical
    have hmQ := (mem_zeroIndexSet_iff_of_ne_zero hj0).mp hj
    rw [baseZeroPlace_of_ne_zero heq hj hj0, zeroMult_of_ne_zero _ _ hj0, ord_rhsRatFunc_expand heq]
    have hsumQ : ∑ j' ∈ Finset.Icc 1 r, (mExp j' : ℤ) *
        (Place.adicOfIrreducible (heq.qPoly_irreducible hmQ)).ord
          (algebraMap K[X] (RatFunc K) (qPoly j')) = (mExp j : ℤ) := by
      rw [Finset.sum_eq_single j]
      · rw [Place.ord_adicOfIrreducible_algebraMap_irreducible _ (heq.qPoly_irreducible hmQ),
          ite_eq_left (Associated.refl _), mul_one]
      · intro j' hj' hne
        rw [Place.ord_adicOfIrreducible_algebraMap_irreducible _ (heq.qPoly_irreducible hj'),
          ite_eq_right, mul_zero]
        exact fun hassoc ↦ hne (heq.qPoly_injOn hj' hmQ
          (eq_of_monic_of_associated (heq.qPoly_monic hj') (heq.qPoly_monic hmQ) hassoc.symm))
      · exact fun hnot ↦ False.elim (hnot hmQ)
    have hsumP : ∑ i ∈ Finset.Icc 1 s, (nExp i : ℤ) *
        (Place.adicOfIrreducible (heq.qPoly_irreducible hmQ)).ord
          (algebraMap K[X] (RatFunc K) (pPoly i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Place.ord_adicOfIrreducible_algebraMap_irreducible _ (heq.pPoly_irreducible hi),
          ite_eq_right, mul_zero]
        exact fun hassoc ↦ heq.pPoly_ne_qPoly hi hmQ
          (eq_of_monic_of_associated (heq.pPoly_monic hi) (heq.qPoly_monic hmQ) hassoc.symm)
    rw [hsumQ, hsumP, sub_zero]

/-- Outside `{basePolePlace}` and `{baseZeroPlace}`, `rhsRatFunc` has order `0`. -/
theorem ord_rhsRatFunc_eq_zero_of_ne
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) {P : Place K (RatFunc K)}
    (hP_pole : ∀ i (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)),
      P ≠ basePolePlace heq i hi)
    (hP_zero : ∀ j (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)),
      P ≠ baseZeroPlace heq j hj) :
    P.ord (rhsRatFunc K s r α pPoly qPoly nExp mExp) = 0 := by
  classical
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨π, hπi, rfl⟩
  · rw [ord_infty_rhsRatFunc heq]
    have : ¬ 0 < nZero s r pPoly qPoly nExp mExp := fun hpos ↦
      hP_pole 0 (zero_mem_poleIndexSet_iff.mpr hpos) rfl
    have : ¬ nZero s r pPoly qPoly nExp mExp < 0 := fun hneg ↦
      hP_zero 0 (zero_mem_zeroIndexSet_iff.mpr hneg) rfl
    omega
  · rw [ord_rhsRatFunc_expand heq]
    have hsumQ : ∑ j ∈ Finset.Icc 1 r, (mExp j : ℤ) *
        (Place.adicOfIrreducible hπi).ord (algebraMap K[X] (RatFunc K) (qPoly j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Place.ord_adicOfIrreducible_algebraMap_irreducible hπi (heq.qPoly_irreducible hj),
          ite_eq_right, mul_zero]
        intro hassoc
        have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
        have hjJ := mem_zeroIndexSet_of_mem_Icc (n₀ := nZero s r pPoly qPoly nExp mExp) hj
        exact hP_zero j hjJ ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hπi _).mpr hassoc
          |>.trans (baseZeroPlace_of_ne_zero heq hjJ hj0).symm)
    have hsumP : ∑ i ∈ Finset.Icc 1 s, (nExp i : ℤ) *
        (Place.adicOfIrreducible hπi).ord (algebraMap K[X] (RatFunc K) (pPoly i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Place.ord_adicOfIrreducible_algebraMap_irreducible hπi (heq.pPoly_irreducible hi),
          ite_eq_right, mul_zero]
        intro hassoc
        have hi0 : i ≠ 0 := by rw [Finset.mem_Icc] at hi; omega
        have hiI := mem_poleIndexSet_of_mem_Icc (n₀ := nZero s r pPoly qPoly nExp mExp) hi
        exact hP_pole i hiI ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hπi _).mpr hassoc
          |>.trans (basePolePlace_of_ne_zero heq hiI hi0).symm)
    rw [hsumQ, hsumP, sub_zero]

/-- Outside `{basePolePlace}`, `monicRhsRatFunc` lies in `P.integers`. -/
theorem monicRhsRatFunc_mem_integers_of_ne_basePolePlace
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) {P : Place K (RatFunc K)}
    (hP_pole : ∀ i (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)),
      P ≠ basePolePlace heq i hi) :
    monicRhsRatFunc K L s r α pPoly qPoly nExp mExp ∈ P.integers := by
  rw [P.mem_integers_iff_ord_nonneg, ord_monicRhsRatFunc_eq heq]
  by_cases hex : ∃ j : ℕ, ∃ hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp),
      P = baseZeroPlace heq j hj
  · obtain ⟨j, hj, rfl⟩ := hex
    rw [ord_baseZeroPlace_rhsRatFunc heq j hj]; exact Int.natCast_nonneg _
  · push Not at hex; rw [ord_rhsRatFunc_eq_zero_of_ne heq hP_pole hex]

/-- At `basePolePlace heq i hi`, `monicRhsRatFunc` has order coprime to `|constRootSubgroup|`. -/
theorem gcd_card_ord_basePolePlace_monicRhsRatFunc [Fact p.Prime] [CharP K p]
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp)
    (i : ℕ) (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    Int.gcd (Fintype.card (constRootSubgroup K L))
      ((basePolePlace heq i hi).ord (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp)) = 1 := by
  rw [card_constRootSubgroup heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero heq.splits,
    ord_monicRhsRatFunc_eq heq, ord_basePolePlace_rhsRatFunc heq i hi, Int.gcd_neg,
    Int.gcd_natCast_natCast]
  exact ((poleMult_coprime heq hi).pow_right n).symm

/-- `monicEquationPolynomial` is monic. -/
theorem monic_monicEquationPolynomial [Fact p.Prime] [CharP K p]
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) :
    (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp).Monic := by
  rw [monicEquationPolynomial_eq_additivePolynomial_sub_C heq.isQLinearized heq.natDegree_eq
    heq.coeff_one_ne_zero heq.splits]
  exact (constRootSubgroup K L).monic_additivePolynomial_sub_C _

/-- `monicEquationPolynomial` has degree `p ^ n`. -/
theorem natDegree_monicEquationPolynomial [Fact p.Prime] [CharP K p]
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) :
    (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp).natDegree = p ^ n := by
  rw [monicEquationPolynomial_eq_additivePolynomial_sub_C heq.isQLinearized heq.natDegree_eq
    heq.coeff_one_ne_zero heq.splits, (constRootSubgroup K L).natDegree_additivePolynomial_sub_C,
    card_constRootSubgroup heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero heq.splits]

/-- **Irreducibility of `monicEquationPolynomial`** over `RatFunc K`. -/
theorem irreducible_monicEquationPolynomial [Fact p.Prime] [CharP K p]
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) :
    Irreducible (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp) := by
  have hg_monic := monic_monicEquationPolynomial heq
  have hg_deg := natDegree_monicEquationPolynomial heq
  have hg_not_unit := not_isUnit_of_natDegree_pos _
    (hg_deg ▸ pow_pos (Fact.out : p.Prime).pos n)
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_monic.ne_zero
  have _ : Fact (Irreducible q) := ⟨hq_irr⟩
  let y' : AdjoinRoot q := AdjoinRoot.root q
  have hgen' : (RatFunc K)⟮y'⟯ = ⊤ := IntermediateField.adjoin_root_eq_top q
  have hy'_g : aeval y' (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp) = 0 := by
    obtain ⟨w, hw⟩ := hq_dvd
    rw [hw, map_mul, aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root, zero_mul]
  have hy'_add : aeval y' (constRootSubgroup K L).additivePolynomial =
      algebraMap (RatFunc K) (AdjoinRoot q) (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp) := by
    rwa [monicEquationPolynomial_eq_additivePolynomial_sub_C heq.isQLinearized heq.natDegree_eq
      heq.coeff_one_ne_zero heq.splits, map_sub, aeval_C, sub_eq_zero] at hy'_g
  obtain ⟨i₀, hi₀⟩ := poleIndexSet_nonempty heq
  have h0 : aeval (0 : RatFunc K) (constRootSubgroup K L).additivePolynomial = 0 :=
    (constRootSubgroup K L).aeval_additivePolynomial_algebraMap (constRootSubgroup K L).zero_mem
  have hfin := finrank_eq_card_of_exists_reduced_additivePolynomial_pole
    (constRootSubgroup K L) (IsFunctionField.ratFunc K)
    (fun _ hc ↦ isAlgebraic_of_mem_constRootSubgroup hc) hgen' hy'_add
    (basePolePlace heq i₀ hi₀) ⟨0,
      by rw [h0, sub_zero, ord_monicRhsRatFunc_eq heq, ord_basePolePlace_rhsRatFunc heq i₀ hi₀]
         have := poleMult_pos heq hi₀; omega,
      by rw [h0, sub_zero]; exact gcd_card_ord_basePolePlace_monicRhsRatFunc heq i₀ hi₀⟩
  rw [(AdjoinRoot.powerBasis hq_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    card_constRootSubgroup heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero heq.splits]
    at hfin
  exact (associated_of_dvd_of_natDegree_le hq_dvd hg_monic.ne_zero (by omega)).irreducible hq_irr

/-- `equationPolynomial` is irreducible over `RatFunc K` under `IsLinearizedEquation`. -/
theorem irreducible_equationPolynomial [Fact p.Prime] [CharP K p]
    (heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp) :
    Irreducible (equationPolynomial K L s r α pPoly qPoly nExp mExp) := by
  have hu := Polynomial.isUnit_C.mpr
    (Ne.isUnit ((_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr heq.leadingCoeff_ne_zero))
  have heq_mul : monicEquationPolynomial K L s r α pPoly qPoly nExp mExp *
      C (algebraMap K (RatFunc K) L.leadingCoeff) =
      equationPolynomial K L s r α pPoly qPoly nExp mExp := by
    rw [mul_comm, monicEquationPolynomial_def, ← mul_assoc, ← C_mul, ← map_mul,
      mul_inv_cancel₀ heq.leadingCoeff_ne_zero, map_one, C_1, one_mul]
  exact (Associated.irreducible ⟨hu.unit, by simpa using heq_mul⟩)
    (irreducible_monicEquationPolynomial heq)

/-- Typeclass witness of irreducibility supplying `Field (FunctionField ...)`. -/
scoped instance instFactIrreducibleMonicEquationPolynomial
    [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp] [Fact p.Prime] [CharP K p] :
    Fact (Irreducible (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp)) :=
  ⟨irreducible_monicEquationPolynomial heq⟩

section FieldProperties

variable {p n : ℕ}
variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]
variable [Fact p.Prime] [CharP K p]

/-- `genY` generates `FunctionField` over `RatFunc K`. -/
theorem adjoin_genY_eq_top : (RatFunc K)⟮genY K L s r α pPoly qPoly nExp mExp⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top _

/-- `[FunctionField : RatFunc K] = p ^ n`. -/
theorem finrank_eq :
    Module.finrank (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) = p ^ n := by
  have hirr : Irreducible (monicEquationPolynomial K L s r α pPoly qPoly nExp mExp) := Fact.out
  rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_monicEquationPolynomial heq]

/-- `FunctionField` is finite-dimensional over `RatFunc K`. -/
scoped instance instFiniteDimensionalRatFunc :
    FiniteDimensional (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) :=
  Module.finite_of_finrank_pos
    (by rw [finrank_eq (p := p) (n := n)]; exact pow_pos (Fact.out : p.Prime).pos n)

/-- `FunctionField` is Galois over `RatFunc K`. -/
scoped instance instIsGaloisRatFunc :
    IsGalois (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) :=
  (constRootSubgroup K L).isGalois_of_aeval_additivePolynomial_eq
    (aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq
      heq.coeff_one_ne_zero heq.splits s r α pPoly qPoly nExp mExp)
    (adjoin_genY_eq_top (p := p) (n := n))

/-- `FunctionField` is separable over `RatFunc K`. -/
scoped instance instIsSeparableRatFunc :
    Algebra.IsSeparable (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) := inferInstance

/-- `FunctionField` is an algebraic function field over `K`. -/
theorem isFunctionField : IsFunctionField K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
  (IsFunctionField.ratFunc K).finite_extension

include heq in
/-- `K` is the exact constant field (`IsIntegrallyClosedIn`) of `FunctionField`. -/
theorem isIntegrallyClosedIn :
    IsIntegrallyClosedIn K (FunctionField K L s r α pPoly qPoly nExp mExp) := by
  obtain ⟨i₀, hi₀⟩ := poleIndexSet_nonempty heq
  have h0 : aeval (0 : RatFunc K) (constRootSubgroup K L).additivePolynomial = 0 :=
    (constRootSubgroup K L).aeval_additivePolynomial_algebraMap (constRootSubgroup K L).zero_mem
  exact isIntegrallyClosedIn_of_exists_reduced_additivePolynomial_pole
    (constRootSubgroup K L) (IsFunctionField.ratFunc K) isIntegrallyClosedIn_ratFunc
    (fun _ hc ↦ isAlgebraic_of_mem_constRootSubgroup hc) (adjoin_genY_eq_top (p := p) (n := n))
    (aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq
      heq.coeff_one_ne_zero heq.splits s r α pPoly qPoly nExp mExp)
    (basePolePlace heq i₀ hi₀) ⟨0,
      by rw [h0, sub_zero, ord_monicRhsRatFunc_eq heq, ord_basePolePlace_rhsRatFunc heq i₀ hi₀]
         have := poleMult_pos heq hi₀; omega,
      by rw [h0, sub_zero]; exact gcd_card_ord_basePolePlace_monicRhsRatFunc heq i₀ hi₀⟩

/-- `genX` is transcendental over `K`. -/
theorem transcendental_genX : Transcendental K (genX K L s r α pPoly qPoly nExp mExp) := by
  rw [genX_def]
  exact (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc K)
      (FunctionField K L s r α pPoly qPoly nExp mExp))).mpr RatFunc.transcendental_X

include heq in
/-- `genX` is nonzero in `FunctionField`. -/
theorem genX_ne_zero : genX K L s r α pPoly qPoly nExp mExp ≠ 0 :=
  (transcendental_genX (p := p) (n := n)).ne_zero

end FieldProperties

end BasePlacesAndIrreducibility


end Papers.arxiv_2605_29311

end
