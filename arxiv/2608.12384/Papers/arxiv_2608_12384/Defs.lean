module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "Multi-point variants of
   the Newton-Raphson-Simpson method arising from organizing a formal zero according to a
   function $ϕ$", arXiv:2608.12384 (v1), https://arxiv.org/abs/2608.12384. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import TauCeti.Combinatorics.Tree.ReducedPlanar

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Indeterminate Coefficients, Formal Polynomial, and Rooted Plane Tree Weights

This module sets up the formal power series ring `FormalRing K d` carrying indeterminate
coefficients `a_0, a_1, ..., a_d` (with `a_1` invertible in the base field `RatFunc K` and
`a_i = 0` for `i > d`), the formal polynomial `f(z) = ∑_{i=0}^d a_i z^i`, and the recursive
monomial weight `w(T)` on `TauCeti.ReducedPlanarTree`.

## Main declarations

- `Papers.arxiv_2608_12384.IndetIdx`, `Papers.arxiv_2608_12384.idxZero`,
  `Papers.arxiv_2608_12384.idxOf`: indices for the formal power series indeterminates
  `a_0, a_2, ..., a_d`.
- `Papers.arxiv_2608_12384.FormalRing`: the multivariate formal power series ring
  `MvPowerSeries (IndetIdx d) (RatFunc K)`.
- `Papers.arxiv_2608_12384.indetCoeff`: the formal coefficient `a_i` (`a_1 = RatFunc.X`,
  `a_i = X i` for `i ≤ d, i ≠ 1`, and `a_i = 0` for `i > d`).
- `Papers.arxiv_2608_12384.formalPoly`: the formal degree-`≤ d` polynomial
  `∑_{i=0}^d a_i z^i` over `FormalRing K d`.
- `Papers.arxiv_2608_12384.treeWeight`: the recursive weight `w(T)` assigned to each
  rooted plane tree `T : TauCeti.ReducedPlanarTree`.
- `Papers.arxiv_2608_12384.coeff_treeWeight_eq_zero_of_numLeaves_ne`,
  `Papers.arxiv_2608_12384.constantCoeff_treeWeight`: homogeneity in the `a_0`-degree
  (`μ idxZero = T.numLeaves`), establishing that every tree weight has zero constant term and
  only finitely many trees contribute to any fixed monomial coefficient.

## Source correspondence

Corresponds to `Final_methods.tex` (`arXiv:2608.12384v1`):
- Section 1, Definition 1 (lines 65–71): `FormalRing`, `indetCoeff`, `formalPoly`,
  `indetCoeff_eq_zero_of_gt`, `formalPoly_eval`.
- Section 1, Definition 2 (lines 73–87): `TauCeti.ReducedPlanarTree`,
  `treeWeight`, `treeWeight_leaf`, `treeWeight_node`.
-/

public section

namespace Papers.arxiv_2608_12384

open TauCeti

section RingAndPoly

variable (K : Type*) [Field K]

/-- Index type for the formal power series indeterminates `a_0, a_2, ..., a_d`, excluding index `1`
since `a_1` is realized as the invertible indeterminate `RatFunc.X` in the coefficient field. -/
abbrev IndetIdx (d : ℕ) : Type := {i : Fin (d + 1) // i.val ≠ 1}

/-- The index corresponding to the constant-term indeterminate `a_0`. -/
def idxZero (d : ℕ) : IndetIdx d := ⟨⟨0, Nat.zero_lt_succ d⟩, Nat.zero_ne_one⟩

theorem idxZero_def (d : ℕ) : idxZero d = ⟨⟨0, Nat.zero_lt_succ d⟩, Nat.zero_ne_one⟩ := by rfl

@[simp]
theorem idxZero_val (d : ℕ) : (idxZero d).1.val = 0 := by rfl

/-- The index corresponding to an indeterminate `a_i` with `2 ≤ i ≤ d`. -/
def idxOf (d i : ℕ) (hi2 : 2 ≤ i) (hid : i ≤ d) : IndetIdx d :=
  ⟨⟨i, Nat.lt_succ_of_le hid⟩, by dsimp; omega⟩

theorem idxOf_def (d i : ℕ) (hi2 : 2 ≤ i) (hid : i ≤ d) :
    idxOf d i hi2 hid = ⟨⟨i, Nat.lt_succ_of_le hid⟩, by dsimp; omega⟩ := by rfl

@[simp]
theorem idxOf_val (d i : ℕ) (hi2 : 2 ≤ i) (hid : i ≤ d) : (idxOf d i hi2 hid).1.val = i := by rfl

@[simp]
theorem idxOf_ne_idxZero (d i : ℕ) (hi2 : 2 ≤ i) (hid : i ≤ d) :
    idxOf d i hi2 hid ≠ idxZero d := by
  intro h
  have hv := congrArg (fun x : IndetIdx d ↦ x.1.val) h
  simp only [idxOf_val, idxZero_val] at hv
  omega

/-- The formal power series ring `K(a_1)[[a_0, a_2, ..., a_d]]` in which the formal zero and its
partial sums live, realized via `MvPowerSeries` over `RatFunc K`. -/
abbrev FormalRing (d : ℕ) : Type _ := MvPowerSeries (IndetIdx d) (RatFunc K)

/-- The `i`-th formal indeterminate coefficient `a_i` in `FormalRing K d`: `a_1` is the invertible
indeterminate `RatFunc.X`, `a_i` for `i ≤ d` and `i ≠ 1` is the power series variable `X i`, and
`a_i = 0` for `i > d`. -/
noncomputable def indetCoeff (d i : ℕ) : FormalRing K d :=
  if h : i ≤ d then
    if h1 : i = 1 then
      MvPowerSeries.C (RatFunc.X : RatFunc K)
    else
      MvPowerSeries.X ⟨⟨i, Nat.lt_succ_of_le h⟩, h1⟩
  else
    0

theorem indetCoeff_def (d i : ℕ) :
    indetCoeff K d i =
      if h : i ≤ d then
        if h1 : i = 1 then
          MvPowerSeries.C (RatFunc.X : RatFunc K)
        else
          MvPowerSeries.X ⟨⟨i, Nat.lt_succ_of_le h⟩, h1⟩
      else
        0 := by rfl

@[simp]
theorem indetCoeff_zero (d : ℕ) : indetCoeff K d 0 = MvPowerSeries.X (idxZero d) := by
  rw [indetCoeff_def, dite_eq_left (Nat.zero_le d), dite_eq_right Nat.zero_ne_one, idxZero_def]

@[simp]
theorem indetCoeff_one {d : ℕ} (hd : 1 ≤ d) :
    indetCoeff K d 1 = MvPowerSeries.C (RatFunc.X : RatFunc K) := by
  rw [indetCoeff_def, dite_eq_left hd, dite_eq_left rfl]

theorem indetCoeff_of_two_le {d i : ℕ} (hi2 : 2 ≤ i) (hid : i ≤ d) :
    indetCoeff K d i = MvPowerSeries.X (idxOf d i hi2 hid) := by
  rw [indetCoeff_def, dite_eq_left hid, dite_eq_right (by omega : i ≠ 1), idxOf_def]

@[simp]
theorem indetCoeff_eq_zero_of_gt {d i : ℕ} (hi : d < i) : indetCoeff K d i = 0 := by
  rw [indetCoeff_def, dite_eq_right (Nat.not_le_of_gt hi)]

theorem constantCoeff_indetCoeff_one {d : ℕ} (hd : 1 ≤ d) :
    MvPowerSeries.constantCoeff (indetCoeff K d 1) = (RatFunc.X : RatFunc K) := by
  rw [indetCoeff_one K hd, MvPowerSeries.constantCoeff_C]

theorem constantCoeff_indetCoeff_one_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    MvPowerSeries.constantCoeff (indetCoeff K d 1) ≠ 0 := by
  rw [constantCoeff_indetCoeff_one K hd]
  exact RatFunc.X_ne_zero

theorem isUnit_indetCoeff_one {d : ℕ} (hd : 1 ≤ d) : IsUnit (indetCoeff K d 1) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_indetCoeff_one K hd]
  exact isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero

theorem indetCoeff_one_mul_inv {d : ℕ} (hd : 1 ≤ d) :
    indetCoeff K d 1 * (indetCoeff K d 1)⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel _ (constantCoeff_indetCoeff_one_ne_zero K hd)

theorem inv_mul_indetCoeff_one {d : ℕ} (hd : 1 ≤ d) :
    (indetCoeff K d 1)⁻¹ * indetCoeff K d 1 = 1 :=
  MvPowerSeries.inv_mul_cancel _ (constantCoeff_indetCoeff_one_ne_zero K hd)

@[simp]
theorem constantCoeff_indetCoeff_of_ne_one {d i : ℕ} (hi : i ≠ 1) :
    MvPowerSeries.constantCoeff (indetCoeff K d i) = 0 := by
  rw [indetCoeff_def]
  by_cases hid : i ≤ d
  · rw [dite_eq_left hid, dite_eq_right hi, MvPowerSeries.constantCoeff_X]
  · rw [dite_eq_right hid, map_zero]

/-- The formal polynomial `f(z) = ∑_{i=0}^d a_i z^i` with indeterminate coefficients in
`FormalRing K d`. -/
noncomputable def formalPoly (d : ℕ) : Polynomial (FormalRing K d) :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (indetCoeff K d i)

theorem formalPoly_def (d : ℕ) :
    formalPoly K d = ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (indetCoeff K d i) := by
  rfl

@[simp]
theorem coeff_formalPoly (d i : ℕ) : (formalPoly K d).coeff i = indetCoeff K d i := by
  rw [formalPoly_def]
  change Polynomial.lcoeff (FormalRing K d) i
    (∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (indetCoeff K d j)) = indetCoeff K d i
  rw [map_sum]
  by_cases hi : i ≤ d
  · rw [Finset.sum_eq_single i]
    · exact Polynomial.coeff_monomial_same i _
    · intro j _ hji
      exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hji)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · have hgt : d < i := Nat.lt_of_not_ge hi
    rw [indetCoeff_eq_zero_of_gt K hgt]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := by
      have := Finset.mem_range.mp hj
      omega
    exact Polynomial.coeff_monomial_of_ne _ hji.symm

theorem formalPoly_eval (d : ℕ) (z : FormalRing K d) :
    (formalPoly K d).eval z = ∑ i ∈ Finset.range (d + 1), indetCoeff K d i * z ^ i := by
  rw [formalPoly_def]
  change Polynomial.evalRingHom z
    (∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (indetCoeff K d i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Polynomial.eval_monomial

theorem formalPoly_natDegree_le (d : ℕ) : (formalPoly K d).natDegree ≤ d := by
  rw [formalPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (Polynomial.natDegree_monomial_le _).trans hid

end RingAndPoly

section TreeWeights

variable (K : Type*) [Field K]

/-- The recursive formal weight `w(T)` of a rooted plane tree `T : TauCeti.ReducedPlanarTree`,
defined by `w(()) = -a_0 / a_1` and `w((T_1, ..., T_l)) = (-a_l / a_1) ∏_{i=1}^l w(T_i)`. -/
noncomputable def treeWeight (d : ℕ) : ReducedPlanarTree → FormalRing K d
  | .leaf => -(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹)
  | .node n children =>
      -(indetCoeff K d (n + 2) * (indetCoeff K d 1)⁻¹) *
        ∏ i : Fin (n + 2), treeWeight d (children i)

@[simp]
theorem treeWeight_leaf (d : ℕ) :
    treeWeight K d .leaf = -(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) := by rfl

@[simp]
theorem treeWeight_node (d n : ℕ) (children : Fin (n + 2) → ReducedPlanarTree) :
    treeWeight K d (.node n children) =
      -(indetCoeff K d (n + 2) * (indetCoeff K d 1)⁻¹) *
        ∏ i : Fin (n + 2), treeWeight K d (children i) := by rfl

theorem treeWeight_node_of_gt {d n : ℕ} (hn : d < n + 2)
    (children : Fin (n + 2) → ReducedPlanarTree) :
    treeWeight K d (.node n children) = 0 := by
  rw [treeWeight_node, indetCoeff_eq_zero_of_gt K hn, zero_mul, neg_zero, zero_mul]

private theorem coeff_mul_eq_zero_of_support {d : ℕ} {f g : FormalRing K d} {a b : ℕ}
    (hf : ∀ μ : IndetIdx d →₀ ℕ, μ (idxZero d) ≠ a → MvPowerSeries.coeff μ f = 0)
    (hg : ∀ μ : IndetIdx d →₀ ℕ, μ (idxZero d) ≠ b → MvPowerSeries.coeff μ g = 0)
    {μ : IndetIdx d →₀ ℕ} (hμ : μ (idxZero d) ≠ a + b) :
    MvPowerSeries.coeff μ (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hadd : p.1 + p.2 = μ := Finset.mem_antidiagonal.mp hp
  have hcoord : p.1 (idxZero d) + p.2 (idxZero d) = μ (idxZero d) := by
    rw [← Finsupp.add_apply, hadd]
  by_cases h1 : p.1 (idxZero d) = a
  · have h2 : p.2 (idxZero d) ≠ b := by omega
    rw [hg p.2 h2, mul_zero]
  · rw [hf p.1 h1, zero_mul]

private theorem coeff_finset_prod_eq_zero_of_support {ι : Type*} {d : ℕ}
    (s : Finset ι) (f : ι → FormalRing K d) (deg : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ μ : IndetIdx d →₀ ℕ, μ (idxZero d) ≠ deg i →
      MvPowerSeries.coeff μ (f i) = 0) :
    ∀ μ : IndetIdx d →₀ ℕ, μ (idxZero d) ≠ ∑ i ∈ s, deg i →
      MvPowerSeries.coeff μ (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro μ hμ
    simp only [Finset.sum_empty] at hμ
    simp only [Finset.prod_empty, MvPowerSeries.coeff_one]
    have hμ0 : μ ≠ 0 := by
      intro h0
      subst h0
      exact hμ rfl
    exact ite_eq_right hμ0
  | @insert a s ha ih =>
    intro μ hμ
    rw [Finset.sum_insert ha] at hμ
    rw [Finset.prod_insert ha]
    refine coeff_mul_eq_zero_of_support K (hf a (Finset.mem_insert_self a s)) ?_ hμ
    exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- Every monomial appearing in `treeWeight K d T` has `a_0`-exponent equal to `T.numLeaves`. -/
theorem coeff_treeWeight_eq_zero_of_numLeaves_ne {d : ℕ} (hd : 1 ≤ d) (T : ReducedPlanarTree)
    {μ : IndetIdx d →₀ ℕ} (hμ : μ (idxZero d) ≠ T.numLeaves) :
    MvPowerSeries.coeff μ (treeWeight K d T) = 0 := by
  classical
  induction T generalizing μ with
  | leaf =>
    rw [ReducedPlanarTree.numLeaves_leaf] at hμ
    rw [treeWeight_leaf, indetCoeff_zero, indetCoeff_one K hd, MvPowerSeries.C_inv,
      map_neg, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X]
    have hne : μ ≠ Finsupp.single (idxZero d) 1 := by
      intro heq
      subst heq
      simp at hμ
    rw [ite_eq_right hne, zero_mul, neg_zero]
  | node n children ih =>
    rw [ReducedPlanarTree.numLeaves_node] at hμ
    by_cases hn : n + 2 ≤ d
    · rw [treeWeight_node]
      have hfactor : ∀ ν : IndetIdx d →₀ ℕ, ν (idxZero d) ≠ 0 →
          MvPowerSeries.coeff ν (-(indetCoeff K d (n + 2) * (indetCoeff K d 1)⁻¹)) = 0 := by
        intro ν hν
        rw [indetCoeff_of_two_le K (by omega) hn, indetCoeff_one K hd, MvPowerSeries.C_inv,
          map_neg, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X]
        have hne : ν ≠ Finsupp.single (idxOf d (n + 2) (by omega) hn) 1 := by
          intro heq
          subst heq
          have : (Finsupp.single (idxOf d (n + 2) (by omega) hn) 1) (idxZero d) = 0 :=
            Finsupp.single_eq_of_ne (idxOf_ne_idxZero d (n + 2) (by omega) hn).symm
          exact hν this
        rw [ite_eq_right hne, zero_mul, neg_zero]
      have hprod : ∀ ν : IndetIdx d →₀ ℕ,
          ν (idxZero d) ≠ ∑ i : Fin (n + 2), (children i).numLeaves →
          MvPowerSeries.coeff ν (∏ i : Fin (n + 2), treeWeight K d (children i)) = 0 :=
        coeff_finset_prod_eq_zero_of_support K Finset.univ
          (fun i ↦ treeWeight K d (children i)) (fun i ↦ (children i).numLeaves)
          (fun i _ ν hν ↦ ih i hν)
      refine coeff_mul_eq_zero_of_support K hfactor hprod ?_
      simpa only [zero_add] using hμ
    · rw [treeWeight_node_of_gt K (Nat.lt_of_not_ge hn), map_zero]

/-- Every rooted plane tree weight has zero constant coefficient, since `T.numLeaves ≥ 1`. -/
@[simp]
theorem constantCoeff_treeWeight {d : ℕ} (hd : 1 ≤ d) (T : ReducedPlanarTree) :
    MvPowerSeries.constantCoeff (treeWeight K d T) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine coeff_treeWeight_eq_zero_of_numLeaves_ne K hd T ?_
  have hpos := T.numLeaves_pos
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

end TreeWeights

end Papers.arxiv_2608_12384
