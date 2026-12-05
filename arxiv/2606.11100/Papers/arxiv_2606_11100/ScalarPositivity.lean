module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Augusto Ferrante, "On the Positivity of a Class of Cauchy-Like Matrices",
arXiv:2606.11100 (v1), https://arxiv.org/abs/2606.11100. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11100.Preliminaries

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Scalar Positivity, Subset Decompositions, and Remainder Expansion

This module formalizes Section 3.2 (Lemma 3.1) and the combinatorial subset decompositions and
remainder-positivity analysis from Section 3.4 of Augusto Ferrante's
*On the Positivity of a Class of Cauchy-Like Matrices* (`arXiv:2606.11100v1`):

1. **Scalar quantities `s_{p,q}(x)`** (`Papers.arxiv_2606_11100.scalarSymm`): alternating
   elementary-symmetric bilinear expressions `∑_{a=0}^μ (-1)^{μ-a} e_a(x) e_{μ+ν+1-a}(x)`
   (`μ = min p q`, `ν = max p q`) together with their subset restrictions
   `Papers.arxiv_2606_11100.scalarSymmOn`.
2. **Explicit positive combinatorial expansion and nonnegativity (Lemma 3.1)**:
   `Papers.arxiv_2606_11100.scalarSymm_eq_positive_expansion` and
   `Papers.arxiv_2606_11100.scalarSymm_nonneg` (`s_{p,q}(x) ≥ 0` for all `p, q : ℕ` when
   `0 ≤ x_i`), as well as vanishing for out-of-range degrees
   (`Papers.arxiv_2606_11100.scalarSymm_eq_zero_of_le`).
3. **Subset decompositions along `I ⊔ Iᶜ`**: elementary-symmetric convolution formulas for `e_r(x)`
   and `e_r^{(i)}(x)` (`Papers.arxiv_2606_11100.esymmNodes_eq_sum_compl`,
   `Papers.arxiv_2606_11100.esymmNodesExcept_eq_sum_compl`).
4. **Remainder `R_{p,q}(x_I, x_J)`**: explicit positive expansion
   (`Papers.arxiv_2606_11100.remainderSymm_eq_explicit`) and nonnegativity
   (`Papers.arxiv_2606_11100.remainderSymm_nonneg`) used in the induction step for proper
   principal minors containing index `0`.

## Main declarations

* `Papers.arxiv_2606_11100.esymmOn`, `Papers.arxiv_2606_11100.esymmOnExcept`,
  `Papers.arxiv_2606_11100.scalarSymmOn`, `Papers.arxiv_2606_11100.scalarSymm`
* `Papers.arxiv_2606_11100.scalarSymm_comm`, `Papers.arxiv_2606_11100.scalarSymm_zero_left`,
  `Papers.arxiv_2606_11100.scalarSymm_one_left`, `Papers.arxiv_2606_11100.scalarSymm_eq_zero_of_le`
* `Papers.arxiv_2606_11100.scalarSymm_eq_positive_expansion`,
  `Papers.arxiv_2606_11100.scalarSymm_nonneg`
* `Papers.arxiv_2606_11100.esymmNodes_eq_sum_compl`,
  `Papers.arxiv_2606_11100.esymmNodesExcept_eq_sum_compl`
* `Papers.arxiv_2606_11100.remainderSymm`, `Papers.arxiv_2606_11100.remainderSymm_eq_explicit`,
  `Papers.arxiv_2606_11100.remainderSymm_nonneg`

## Source correspondence

* `Cauchy-like-matrices.tex` (`arXiv:2606.11100v1`):
  - Section 3.2 (Lemma 3.1): `Papers.arxiv_2606_11100.scalarSymm`,
    `Papers.arxiv_2606_11100.scalarSymm_comm`, `Papers.arxiv_2606_11100.scalarSymm_zero_left`,
    `Papers.arxiv_2606_11100.scalarSymm_one_left`,
    `Papers.arxiv_2606_11100.scalarSymm_eq_positive_expansion`,
    `Papers.arxiv_2606_11100.scalarSymm_nonneg`
  - Section 3.4 (remainder expansion): `Papers.arxiv_2606_11100.esymmNodes_eq_sum_compl`,
    `Papers.arxiv_2606_11100.esymmNodesExcept_eq_sum_compl`,
    `Papers.arxiv_2606_11100.remainderSymm`, `Papers.arxiv_2606_11100.remainderSymm_eq_explicit`,
    `Papers.arxiv_2606_11100.remainderSymm_nonneg`
-/

@[expose] public section

namespace Papers.arxiv_2606_11100

open Finset

/-! ### 1. Subset elementary symmetric functions and `s_{p,q}` -/

section SubsetAndScalarDefs

variable {ι R : Type*}

/-- Elementary symmetric polynomial of degree `m` on the subfamily of `x` indexed by
`S : Finset ι`. -/
noncomputable def esymmOn [CommSemiring R] (x : ι → R) (S : Finset ι) (m : ℕ) : R :=
  (S.val.map x).esymm m

/-- Definitional equation for `esymmOn`. -/
theorem esymmOn_def [CommSemiring R] (x : ι → R) (S : Finset ι) (m : ℕ) :
    esymmOn x S m = (S.val.map x).esymm m :=
  rfl

/-- Subset-sum expansion of `esymmOn`. -/
theorem esymmOn_eq_sum_powersetCard [CommSemiring R] (x : ι → R) (S : Finset ι) (m : ℕ) :
    esymmOn x S m = (S.powersetCard m).sum fun t ↦ t.prod x := by
  rw [esymmOn_def, Finset.esymm_map_val]

@[simp, grind =]
theorem esymmOn_zero [CommSemiring R] (x : ι → R) (S : Finset ι) : esymmOn x S 0 = 1 := by
  simp [esymmOn_def]

@[simp, grind =]
theorem esymmOn_univ [Fintype ι] [CommSemiring R] (x : ι → R) (m : ℕ) :
    esymmOn x Finset.univ m = esymmNodes x m := by
  rw [esymmOn_def, esymmNodes_def]

/-- Nonnegativity of `esymmOn x S m` when all entries of `x` are nonnegative. -/
theorem esymmOn_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (S : Finset ι) (m : ℕ) :
    0 ≤ esymmOn x S m := by
  rw [esymmOn_eq_sum_powersetCard]
  exact Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun i _ ↦ hx i

/-- Restriction of `esymmOn x I m` along an enumeration `e : Fin I.card ≃ I` equals
`esymmNodes` on the restricted family `k ↦ x (e k).1`. -/
theorem esymmOn_eq_esymmNodes {n : ℕ} [CommSemiring R] (x : Fin n → R) (I : Finset (Fin n))
    (e : Fin I.card ≃ I) (m : ℕ) :
    esymmOn x I m = esymmNodes (fun k : Fin I.card ↦ x (e k).1) m := by
  have hset : I = Finset.univ.map ⟨fun k : Fin I.card ↦ (e k).1,
      Subtype.val_injective.comp e.injective⟩ := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun hj ↦ ⟨e.symm ⟨j, hj⟩, by simp⟩, fun ⟨k, hk⟩ ↦ hk ▸ (e k).2⟩
  rw [esymmOn_def, esymmNodes_def]
  nth_rw 1 [hset]
  rw [Finset.map_val, Multiset.map_map]
  rfl

/-- Leave-one-out elementary symmetric polynomial on `S : Finset ι`. -/
noncomputable def esymmOnExcept [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (S : Finset ι) (i : ι) (m : ℕ) : R :=
  ((S.erase i).val.map x).esymm m

/-- Definitional equation for `esymmOnExcept`. -/
theorem esymmOnExcept_def [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (S : Finset ι) (i : ι) (m : ℕ) :
    esymmOnExcept x S i m = ((S.erase i).val.map x).esymm m :=
  rfl

/-- Restriction of `esymmOnExcept x I i.1 m` along an enumeration `e : Fin I.card ≃ I` equals
`esymmNodesExcept` on the restricted family `k ↦ x (e k).1`. -/
theorem esymmOnExcept_eq_esymmNodesExcept {n : ℕ} [CommSemiring R] (x : Fin n → R)
    (I : Finset (Fin n)) (e : Fin I.card ≃ I) (i : I) (m : ℕ) :
    esymmOnExcept x I i.1 m = esymmNodesExcept (fun k : Fin I.card ↦ x (e k).1) (e.symm i) m := by
  have hset : I.erase i.1 = (Finset.univ.erase (e.symm i)).map
      ⟨fun k : Fin I.card ↦ (e k).1, Subtype.val_injective.comp e.injective⟩ := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_univ, and_true,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hji, hjI⟩
      refine ⟨e.symm ⟨j, hjI⟩, ?_, by simp⟩
      intro heq
      apply hji
      have := congrArg (fun k ↦ (e k).1) heq
      simpa using this
    · rintro ⟨k, hkne, rfl⟩
      exact ⟨fun heq ↦ hkne (e.eq_symm_apply.mpr (Subtype.ext heq)), (e k).2⟩
  rw [esymmOnExcept_def, esymmNodesExcept_def]
  nth_rw 1 [hset]
  rw [Finset.map_val, Multiset.map_map]
  rfl

private theorem multiset_esymm_add {R : Type*} [CommSemiring R] (s t : Multiset R) (p : ℕ) :
    (s + t).esymm p = ∑ a ∈ Finset.range (p + 1), s.esymm a * t.esymm (p - a) := by
  induction s using Multiset.induction_on generalizing p with
  | empty =>
    simp only [zero_add]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ ha
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      simp [Multiset.esymm_of_card_lt (by simp : (0 : Multiset R).card < b + 1)]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos p))).elim
  | cons x s ih =>
    rw [Multiset.cons_add]
    cases p with
    | zero => simp
    | succ q =>
      rw [Multiset.esymm_cons, ih (q + 1), ih q,
        Finset.sum_range_succ' (fun a ↦ s.esymm a * t.esymm (q + 1 - a)) (q + 1),
        Finset.sum_range_succ' (fun a ↦ (x ::ₘ s).esymm a * t.esymm (q + 1 - a)) (q + 1)]
      simp only [Nat.sub_zero, Multiset.esymm_zero, one_mul, Nat.succ_sub_succ_eq_sub,
        Multiset.esymm_cons, Finset.mul_sum]
      rw [add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring

/-- Subset decomposition of `esymmNodes`: for any `I : Finset ι`,
`e_p(x) = ∑_{a=0}^p e_a(x_{Iᶜ}) e_{p-a}(x_I)`. -/
theorem esymmNodes_eq_sum_compl [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (I : Finset ι) (p : ℕ) :
    esymmNodes x p = ∑ a ∈ Finset.range (p + 1), esymmOn x Iᶜ a * esymmOn x I (p - a) := by
  have hunion : (Finset.univ : Finset ι).val = Iᶜ.val + I.val := by
    have hdisj : Disjoint Iᶜ I := disjoint_compl_left
    have h := Finset.disjUnion_eq_union Iᶜ I hdisj
    have hu : Iᶜ ∪ I = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ]
      tauto
    rw [hu] at h
    rw [← h, Finset.disjUnion_val]
  rw [esymmNodes_def, hunion, Multiset.map_add, multiset_esymm_add]
  rfl

/-- Subset decomposition of `esymmNodesExcept`: for any `I : Finset ι` and `i ∈ I`,
`e_p^{(i)}(x) = ∑_{a=0}^p e_a(x_{Iᶜ}) e_{p-a}^{(i)}(x_I)`. -/
theorem esymmNodesExcept_eq_sum_compl [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (I : Finset ι) {i : ι} (hi : i ∈ I) (p : ℕ) :
    esymmNodesExcept x i p =
      ∑ a ∈ Finset.range (p + 1), esymmOn x Iᶜ a * esymmOnExcept x I i (p - a) := by
  have hunion : (Finset.univ.erase i).val = Iᶜ.val + (I.erase i).val := by
    have hdisj : Disjoint Iᶜ (I.erase i) := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      (Finset.mem_compl.mp hj₁) (Finset.erase_subset _ _ hj₂)
    have heq : Iᶜ.disjUnion (I.erase i) hdisj = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_disjUnion, Finset.mem_compl, Finset.mem_erase, Finset.mem_univ,
        and_true]
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]; tauto
    rw [← heq, Finset.disjUnion_val]
  rw [esymmNodesExcept_def, hunion, Multiset.map_add, multiset_esymm_add]
  rfl

/-- The scalar `s_{p,q}` on a subset `S : Finset ι` of nodes:
`s_{p,q}(x_S) = ∑_{a=0}^μ (-1)^{μ-a} e_a(x_S) e_{μ+ν+1-a}(x_S)` with `μ = min p q`,
`ν = max p q`. -/
noncomputable def scalarSymmOn [CommRing R] (x : ι → R) (S : Finset ι) (p q : ℕ) : R :=
  let μ := min p q
  let ν := max p q
  ∑ a ∈ Finset.range (μ + 1),
    (-1 : R) ^ (μ - a) * esymmOn x S a * esymmOn x S (μ + ν + 1 - a)

/-- Definitional equation for `scalarSymmOn`. -/
theorem scalarSymmOn_def [CommRing R] (x : ι → R) (S : Finset ι) (p q : ℕ) :
    scalarSymmOn x S p q =
      ∑ a ∈ Finset.range (min p q + 1),
        (-1 : R) ^ (min p q - a) * esymmOn x S a * esymmOn x S (min p q + max p q + 1 - a) :=
  rfl

/-- The alternating elementary-symmetric scalar `s_{p,q}(x)` on all nodes `x : ι → R`. -/
noncomputable def scalarSymm [Fintype ι] [CommRing R] (x : ι → R) (p q : ℕ) : R :=
  scalarSymmOn x Finset.univ p q

/-- Definitional equation for `scalarSymm`. -/
theorem scalarSymm_def [Fintype ι] [CommRing R] (x : ι → R) (p q : ℕ) :
    scalarSymm x p q =
      ∑ a ∈ Finset.range (min p q + 1),
        (-1 : R) ^ (min p q - a) * esymmNodes x a * esymmNodes x (min p q + max p q + 1 - a) := by
  rw [scalarSymm, scalarSymmOn_def]
  simp_rw [esymmOn_univ]

/-- Index symmetry `s_{p,q}(x) = s_{q,p}(x)`. -/
theorem scalarSymmOn_comm [CommRing R] (x : ι → R) (S : Finset ι) (p q : ℕ) :
    scalarSymmOn x S p q = scalarSymmOn x S q p := by
  simp only [scalarSymmOn_def, min_comm, max_comm]

/-- Index symmetry `s_{p,q}(x) = s_{q,p}(x)`. -/
theorem scalarSymm_comm [Fintype ι] [CommRing R] (x : ι → R) (p q : ℕ) :
    scalarSymm x p q = scalarSymm x q p :=
  scalarSymmOn_comm x Finset.univ p q

/-- Restriction of `scalarSymmOn x I p q` along an enumeration `e : Fin I.card ≃ I` equals
`scalarSymm` on the restricted family `k ↦ x (e k).1`. -/
theorem scalarSymmOn_eq_scalarSymm {n : ℕ} [CommRing R] (x : Fin n → R) (I : Finset (Fin n))
    (e : Fin I.card ≃ I) (p q : ℕ) :
    scalarSymmOn x I p q = scalarSymm (fun k : Fin I.card ↦ x (e k).1) p q := by
  rw [scalarSymmOn_def, scalarSymm_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [esymmOn_eq_esymmNodes x I e, esymmOn_eq_esymmNodes x I e]

/-- `s_{0,q}(x) = e_{q+1}(x)`. -/
theorem scalarSymm_zero_left [Fintype ι] [CommRing R] (x : ι → R) (q : ℕ) :
    scalarSymm x 0 q = esymmNodes x (q + 1) := by
  simp [scalarSymm_def]

/-- `s_{1,q}(x) = e_1(x) e_{q+1}(x) - e_{q+2}(x)` for `1 ≤ q`. -/
theorem scalarSymm_one_left [Fintype ι] [CommRing R] (x : ι → R) {q : ℕ} (hq : 1 ≤ q) :
    scalarSymm x 1 q = esymmNodes x 1 * esymmNodes x (q + 1) - esymmNodes x (q + 2) := by
  have hmin : min 1 q = 1 := min_eq_left hq
  have hmax : max 1 q = q := max_eq_right hq
  rw [scalarSymm_def, hmin, hmax, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_one, neg_mul, one_mul, esymmNodes_zero, Nat.sub_self, pow_zero]
  rw [show 1 + q + 1 = q + 2 by omega, show q + 2 - 1 = q + 1 by omega]
  ring

/-- Vanishing of `scalarSymm x p q` when `|ι| ≤ p` or `|ι| ≤ q`. -/
theorem scalarSymm_eq_zero_of_le [Fintype ι] [CommRing R] (x : ι → R) {p q : ℕ}
    (hpq : Fintype.card ι ≤ p ∨ Fintype.card ι ≤ q) :
    scalarSymm x p q = 0 := by
  rw [scalarSymm_def]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have ha_le : a ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hmax : Fintype.card ι ≤ max p q := by
    rcases hpq with h | h
    · exact h.trans (le_max_left p q)
    · exact h.trans (le_max_right p q)
  have hlt : Fintype.card ι < min p q + max p q + 1 - a := by omega
  rw [esymmNodes_eq_zero_of_lt x hlt, mul_zero]

end SubsetAndScalarDefs

/-! ### 2. Polynomial expansion of `s_{p,q}` and Lemma 3.1 -/

section PolynomialExpansion

private noncomputable def esymmPoly {n : ℕ} (S : Finset (Fin n)) (m : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ t ∈ S.powersetCard m, ∏ i ∈ t, MvPolynomial.X i

private theorem aeval_esymmPoly {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) (m : ℕ) :
    MvPolynomial.aeval x (esymmPoly S m) = esymmOn x S m := by
  rw [esymmPoly, esymmOn_eq_sum_powersetCard, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ MvPolynomial.aeval_X x i

private noncomputable def scalarSymmOnPoly {n : ℕ} (S : Finset (Fin n)) (p q : ℕ) :
    MvPolynomial (Fin n) ℤ :=
  ∑ a ∈ Finset.range (min p q + 1),
    ((-1 : ℤ) ^ (min p q - a) : MvPolynomial (Fin n) ℤ) *
      esymmPoly S a * esymmPoly S (min p q + max p q + 1 - a)

private theorem aeval_scalarSymmOnPoly {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) (p q : ℕ) :
    MvPolynomial.aeval x (scalarSymmOnPoly S p q) = scalarSymmOn x S p q := by
  rw [scalarSymmOnPoly, scalarSymmOn_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_intCast, aeval_esymmPoly, aeval_esymmPoly]
  norm_cast

private noncomputable def pairMonom {n : ℕ} (L T : Finset (Fin n)) : MvPolynomial (Fin n) ℤ :=
  (∏ i ∈ L, MvPolynomial.X i ^ 2) * (∏ j ∈ T, MvPolynomial.X j)

private theorem aeval_pairMonom {n : ℕ} (x : Fin n → ℝ) (L T : Finset (Fin n)) :
    MvPolynomial.aeval x (pairMonom L T) = (∏ i ∈ L, x i ^ 2) * (∏ j ∈ T, x j) := by
  rw [pairMonom, map_mul, map_prod, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ by simp

private theorem prod_X_mul_prod_X_eq_pairMonom {n : ℕ} (A B : Finset (Fin n)) :
    (∏ i ∈ A, MvPolynomial.X i) * (∏ j ∈ B, MvPolynomial.X j) =
      pairMonom (A ∩ B) (symmDiff A B) := by
  have hA : (A ∩ B) ∪ (A \ B) = A := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hB : (A ∩ B) ∪ (B \ A) = B := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisjA : Disjoint (A ∩ B) (A \ B) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisjB : Disjoint (A ∩ B) (B \ A) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hdisjAB : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hpA : ∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) =
      (∏ i ∈ A ∩ B, MvPolynomial.X i) * ∏ i ∈ A \ B, MvPolynomial.X i := by
    conv_lhs => rw [← hA]
    exact Finset.prod_union hdisjA
  have hpB : ∏ j ∈ B, (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) =
      (∏ j ∈ A ∩ B, MvPolynomial.X j) * ∏ j ∈ B \ A, MvPolynomial.X j := by
    conv_lhs => rw [← hB]
    exact Finset.prod_union hdisjB
  rw [hpA, hpB, pairMonom, show symmDiff A B = (A \ B) ∪ (B \ A) from rfl,
    Finset.prod_union hdisjAB]
  have hsq : (∏ i ∈ A ∩ B, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) *
      (∏ i ∈ A ∩ B, MvPolynomial.X i) = ∏ i ∈ A ∩ B, MvPolynomial.X i ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by ring
  rw [← hsq]
  ring

private theorem alternating_choose_sum (m N : ℕ) :
    (∑ h ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - h) * ((N + 1).choose h : ℤ)) =
      (N.choose m : ℤ) := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := N) (m := m)
  have hsign : ∀ h ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - h) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ h := fun h hh ↦ by
    have hle : h ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    calc (-1 : ℤ) ^ (m - h)
      _ = (-1 : ℤ) ^ (m - h) * ((-1 : ℤ) ^ h * (-1 : ℤ) ^ h) := by
          rw [← mul_pow]; norm_num
      _ = ((-1 : ℤ) ^ (m - h) * (-1 : ℤ) ^ h) * (-1 : ℤ) ^ h := by ring
      _ = (-1 : ℤ) ^ m * (-1 : ℤ) ^ h := by
          rw [← pow_add, Nat.sub_add_cancel hle]
  calc ∑ h ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - h) * ((N + 1).choose h : ℤ)
    _ = ∑ h ∈ Finset.range (m + 1), (-1 : ℤ) ^ m * ((-1 : ℤ) ^ h * ((N + 1).choose h : ℤ)) := by
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        rw [hsign h hh]; ring
    _ = (-1 : ℤ) ^ m * ∑ h ∈ Finset.range (m + 1), ((-1 : ℤ) ^ h * ((N + 1).choose h : ℤ)) := by
        rw [← Finset.mul_sum]
    _ = (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * (N.choose m : ℤ)) := by rw [h]
    _ = (N.choose m : ℤ) := by
        rw [← mul_assoc, ← mul_pow]; norm_num

private noncomputable def scalarLhsFinset {n : ℕ} (S : Finset (Fin n)) (μ ν : ℕ) :=
  (Finset.range (μ + 1)).sigma fun a ↦
    (S.powersetCard a).sigma fun _A ↦
      S.powersetCard (μ + ν + 1 - a)

private noncomputable def scalarRhsFinset {n : ℕ} (S : Finset (Fin n)) (μ ν : ℕ) :=
  (Finset.range (μ + 1)).sigma fun d ↦
    (S.powersetCard d).sigma fun L ↦
      ((S \ L).powersetCard (μ + ν + 1 - 2 * d)).sigma fun T ↦
        (Finset.range (μ - d + 1)).sigma fun h ↦
          T.powersetCard h

private theorem mem_scalarLhsFinset_iff {n : ℕ} {S : Finset (Fin n)} {μ ν : ℕ}
    {x : (_ : ℕ) × (_ : Finset (Fin n)) × Finset (Fin n)} :
    x ∈ scalarLhsFinset S μ ν ↔
      x.1 < μ + 1 ∧ x.2.1 ⊆ S ∧ x.2.1.card = x.1 ∧
        x.2.2 ⊆ S ∧ x.2.2.card = μ + ν + 1 - x.1 := by
  simp only [scalarLhsFinset, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
    and_assoc]

private theorem mem_scalarRhsFinset_iff {n : ℕ} {S : Finset (Fin n)} {μ ν : ℕ}
    {y : (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) × (_ : ℕ) × Finset (Fin n)} :
    y ∈ scalarRhsFinset S μ ν ↔
      y.1 < μ + 1 ∧ y.2.1 ⊆ S ∧ y.2.1.card = y.1 ∧
        y.2.2.1 ⊆ S \ y.2.1 ∧ y.2.2.1.card = μ + ν + 1 - 2 * y.1 ∧
        y.2.2.2.1 < μ - y.1 + 1 ∧ y.2.2.2.2 ⊆ y.2.2.1 ∧ y.2.2.2.2.card = y.2.2.2.1 := by
  simp only [scalarRhsFinset, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
    and_assoc]

private def scalarLhsToRhs {n : ℕ} (x : (_ : ℕ) × (_ : Finset (Fin n)) × Finset (Fin n)) :
    (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) × (_ : ℕ) × Finset (Fin n) :=
  ⟨(x.2.1 ∩ x.2.2).card, x.2.1 ∩ x.2.2, symmDiff x.2.1 x.2.2,
    (x.2.1 \ (x.2.1 ∩ x.2.2)).card, x.2.1 \ (x.2.1 ∩ x.2.2)⟩

private theorem scalarLhsToRhs_mem {n : ℕ} {S : Finset (Fin n)} {μ ν : ℕ}
    {x : (_ : ℕ) × (_ : Finset (Fin n)) × Finset (Fin n)} (hx : x ∈ scalarLhsFinset S μ ν) :
    scalarLhsToRhs x ∈ scalarRhsFinset S μ ν := by
  obtain ⟨ha_lt, hAS, hAc, hBS, hBc⟩ := mem_scalarLhsFinset_iff.mp hx
  have hAB_sub : x.2.1 ∩ x.2.2 ⊆ S := Finset.inter_subset_left.trans hAS
  have hsym_sub : symmDiff x.2.1 x.2.2 ⊆ S \ (x.2.1 ∩ x.2.2) := by
    intro z hz
    rw [Finset.mem_symmDiff] at hz
    rw [Finset.mem_sdiff, Finset.mem_inter]
    rcases hz with ⟨hzA, hzB⟩ | ⟨hzB, hzA⟩
    · exact ⟨hAS hzA, fun h ↦ hzB h.2⟩
    · exact ⟨hBS hzB, fun h ↦ hzA h.1⟩
  have hcard_inter_le : (x.2.1 ∩ x.2.2).card ≤ x.1 := by
    rw [← hAc]; exact Finset.card_le_card Finset.inter_subset_left
  have hcard_sym : (symmDiff x.2.1 x.2.2).card = μ + ν + 1 - 2 * (x.2.1 ∩ x.2.2).card := by
    have hdisj : Disjoint (x.2.1 \ x.2.2) (x.2.2 \ x.2.1) := disjoint_sdiff_sdiff
    have hABs : (x.2.1 \ x.2.2).card + (x.2.1 ∩ x.2.2).card = x.2.1.card :=
      Finset.card_sdiff_add_card_inter _ _
    have hBAs : (x.2.2 \ x.2.1).card + (x.2.1 ∩ x.2.2).card = x.2.2.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
    have h1 : (symmDiff x.2.1 x.2.2).card =
        (x.2.1 \ x.2.2).card + (x.2.2 \ x.2.1).card := by
      rw [show symmDiff x.2.1 x.2.2 = (x.2.1 \ x.2.2) ∪ (x.2.2 \ x.2.1) from rfl,
        Finset.card_union_of_disjoint hdisj]
    omega
  have hD_sub : x.2.1 \ (x.2.1 ∩ x.2.2) ⊆ symmDiff x.2.1 x.2.2 := fun z hz ↦ by
    rw [Finset.mem_sdiff, Finset.mem_inter] at hz
    exact Finset.mem_symmDiff.mpr (Or.inl ⟨hz.1, fun hB ↦ hz.2 ⟨hz.1, hB⟩⟩)
  have hD_card : (x.2.1 \ (x.2.1 ∩ x.2.2)).card = x.1 - (x.2.1 ∩ x.2.2).card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hAc]
  refine mem_scalarRhsFinset_iff.mpr ?_
  dsimp only [scalarLhsToRhs]
  exact ⟨by omega, hAB_sub, rfl, hsym_sub, hcard_sym, by rw [hD_card]; omega, hD_sub, rfl⟩

private theorem scalarLhsToRhs_inj {n : ℕ} {S : Finset (Fin n)} {μ ν : ℕ}
    {x₁ x₂ : (_ : ℕ) × (_ : Finset (Fin n)) × Finset (Fin n)}
    (hx₁ : x₁ ∈ scalarLhsFinset S μ ν) (hx₂ : x₂ ∈ scalarLhsFinset S μ ν)
    (heq : scalarLhsToRhs x₁ = scalarLhsToRhs x₂) : x₁ = x₂ := by
  obtain ⟨_, _, hAc₁, _, _⟩ := mem_scalarLhsFinset_iff.mp hx₁
  obtain ⟨_, _, hAc₂, _, _⟩ := mem_scalarLhsFinset_iff.mp hx₂
  have hL : x₁.2.1 ∩ x₁.2.2 = x₂.2.1 ∩ x₂.2.2 := congrArg (fun z ↦ z.2.1) heq
  have hsym : symmDiff x₁.2.1 x₁.2.2 = symmDiff x₂.2.1 x₂.2.2 :=
    congrArg (fun z ↦ z.2.2.1) heq
  have hD : x₁.2.1 \ (x₁.2.1 ∩ x₁.2.2) = x₂.2.1 \ (x₂.2.1 ∩ x₂.2.2) :=
    congrArg (fun z ↦ z.2.2.2.2) heq
  have hA : x₁.2.1 = x₂.2.1 := by
    rw [← Finset.union_sdiff_of_subset (Finset.inter_subset_left : x₁.2.1 ∩ x₁.2.2 ⊆ x₁.2.1),
      ← Finset.union_sdiff_of_subset (Finset.inter_subset_left : x₂.2.1 ∩ x₂.2.2 ⊆ x₂.2.1),
      hD, hL]
  have hB : x₁.2.2 = x₂.2.2 := by
    rw [show x₁.2.2 = symmDiff x₁.2.1 (symmDiff x₁.2.1 x₁.2.2) by simp,
      show x₂.2.2 = symmDiff x₂.2.1 (symmDiff x₂.2.1 x₂.2.2) by simp, hsym, hA]
  have ha : x₁.1 = x₂.1 := by
    rw [← hAc₁, ← hAc₂, hA]
  rcases x₁ with ⟨a₁, A₁, B₁⟩; rcases x₂ with ⟨a₂, A₂, B₂⟩
  simp only at ha hA hB
  subst ha; subst hA; subst hB; rfl

private theorem scalarLhsToRhs_surj {n : ℕ} {S : Finset (Fin n)} {μ ν : ℕ} (hμν : μ ≤ ν)
    {y : (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) × (_ : ℕ) × Finset (Fin n)}
    (hy : y ∈ scalarRhsFinset S μ ν) :
    ∃ x ∈ scalarLhsFinset S μ ν, scalarLhsToRhs x = y := by
  obtain ⟨hd_lt, hLS, hLc, hTSL, hTc, hh_lt, hDT, hDc⟩ := mem_scalarRhsFinset_iff.mp hy
  rcases y with ⟨d, L, T, h, D⟩
  dsimp only at hd_lt hLS hLc hTSL hTc hh_lt hDT hDc
  have hdisjLT : Disjoint L T := Finset.disjoint_left.mpr fun z hzL hzT ↦
    (Finset.mem_sdiff.mp (hTSL hzT)).2 hzL
  have hdisjLD : Disjoint L D := hdisjLT.mono_right hDT
  have hdisjLTD : Disjoint L (T \ D) := hdisjLT.mono_right Finset.sdiff_subset
  let A := L ∪ D
  let B := L ∪ (T \ D)
  have hAB_inter : A ∩ B = L := by
    ext z
    simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hzL | hzD, hzL' | ⟨_, hnzD⟩⟩
      · exact hzL
      · exact hzL
      · exact absurd hzD (fun h' ↦ Finset.disjoint_left.mp hdisjLD hzL' h')
      · exact absurd hzD hnzD
    · intro hzL; exact ⟨Or.inl hzL, Or.inl hzL⟩
  have hAB_sym : symmDiff A B = T := by
    ext z
    simp only [A, B, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hzL | hzD, hnot⟩ | ⟨hzL | ⟨hzT, _⟩, hnot⟩)
      · exact absurd (Or.inl hzL) hnot
      · exact hDT hzD
      · exact absurd (Or.inl hzL) hnot
      · exact hzT
    · intro hzT
      by_cases hzD : z ∈ D
      · left; refine ⟨Or.inr hzD, fun h' ↦ ?_⟩
        rcases h' with hzL | ⟨_, hnzD⟩
        · exact Finset.disjoint_left.mp hdisjLT hzL hzT
        · exact hnzD hzD
      · right; refine ⟨Or.inr ⟨hzT, hzD⟩, fun h' ↦ ?_⟩
        rcases h' with hzL | hzD'
        · exact Finset.disjoint_left.mp hdisjLT hzL hzT
        · exact hzD hzD'
  have hAD : A \ (A ∩ B) = D := by
    rw [hAB_inter]
    exact Finset.union_sdiff_cancel_left hdisjLD
  have hAcard : A.card = d + h := by
    rw [Finset.card_union_of_disjoint hdisjLD, hLc, hDc]
  have hBcard : B.card = μ + ν + 1 - (d + h) := by
    rw [Finset.card_union_of_disjoint hdisjLTD, hLc, Finset.card_sdiff_of_subset hDT, hTc, hDc]
    omega
  have hAS : A ⊆ S := Finset.union_subset hLS (hDT.trans (hTSL.trans Finset.sdiff_subset))
  have hBS : B ⊆ S :=
    Finset.union_subset hLS (Finset.sdiff_subset.trans (hTSL.trans Finset.sdiff_subset))
  refine ⟨⟨d + h, A, B⟩, ?_, ?_⟩
  · refine mem_scalarLhsFinset_iff.mpr ?_
    dsimp only
    exact ⟨by omega, hAS, hAcard, hBS, hBcard⟩
  · refine Sigma.ext (by simp [scalarLhsToRhs, hAB_inter, hLc]) ?_
    apply heq_of_eq
    dsimp only [scalarLhsToRhs]
    rw [hAD, hAB_inter, hAB_sym, hDc]

private theorem scalarSymmOnPoly_eq_positive_expansion_aux {n : ℕ} (S : Finset (Fin n))
    {μ ν : ℕ} (hμν : μ ≤ ν) :
    (∑ a ∈ Finset.range (μ + 1),
        ((-1 : ℤ) ^ (μ - a) : MvPolynomial (Fin n) ℤ) *
          esymmPoly S a * esymmPoly S (μ + ν + 1 - a)) =
      ∑ d ∈ Finset.range (μ + 1),
        (((μ + ν - 2 * d).choose (μ - d) : ℤ) : MvPolynomial (Fin n) ℤ) *
          ∑ L ∈ S.powersetCard d,
            ∑ T ∈ (S \ L).powersetCard (μ + ν + 1 - 2 * d), pairMonom L T := by
  have hlhs_sum :
      (∑ a ∈ Finset.range (μ + 1),
          ((-1 : ℤ) ^ (μ - a) : MvPolynomial (Fin n) ℤ) *
            esymmPoly S a * esymmPoly S (μ + ν + 1 - a)) =
        ∑ x ∈ scalarLhsFinset S μ ν,
          ((-1 : ℤ) ^ (μ - x.1) : MvPolynomial (Fin n) ℤ) *
            pairMonom (x.2.1 ∩ x.2.2) (symmDiff x.2.1 x.2.2) := by
    rw [scalarLhsFinset, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_sigma, esymmPoly, esymmPoly]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [mul_assoc, prod_X_mul_prod_X_eq_pairMonom A B]
  have hrhs_sum :
      (∑ d ∈ Finset.range (μ + 1),
          (((μ + ν - 2 * d).choose (μ - d) : ℤ) : MvPolynomial (Fin n) ℤ) *
            ∑ L ∈ S.powersetCard d,
              ∑ T ∈ (S \ L).powersetCard (μ + ν + 1 - 2 * d), pairMonom L T) =
        ∑ y ∈ scalarRhsFinset S μ ν,
          ((-1 : ℤ) ^ (μ - (y.1 + y.2.2.2.1)) : MvPolynomial (Fin n) ℤ) *
            pairMonom y.2.1 y.2.2.1 := by
    rw [scalarRhsFinset, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : d ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTcard : T.card = μ + ν + 1 - 2 * d := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.sum_sigma]
    have hconst : ∀ h ∈ Finset.range (μ - d + 1),
        (∑ _D ∈ T.powersetCard h,
            ((-1 : ℤ) ^ (μ - (d + h)) : MvPolynomial (Fin n) ℤ) * pairMonom L T) =
          (((T.card.choose h : ℤ) * (-1 : ℤ) ^ (μ - d - h) : ℤ) :
            MvPolynomial (Fin n) ℤ) * pairMonom L T := fun h _ ↦ by
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
        show μ - (d + h) = μ - d - h by omega]
      push_cast; ring
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    congr 1
    have hN : T.card = (μ + ν - 2 * d) + 1 := by omega
    rw [hN]
    have halt := alternating_choose_sum (μ - d) (μ + ν - 2 * d)
    have halt' :
        (∑ h ∈ Finset.range (μ - d + 1),
            ((μ + ν - 2 * d + 1).choose h : ℤ) * (-1 : ℤ) ^ (μ - d - h)) =
          ((μ + ν - 2 * d).choose (μ - d) : ℤ) := by
      simpa [mul_comm] using halt
    exact_mod_cast halt'.symm
  rw [hlhs_sum, hrhs_sum]
  refine Finset.sum_bij (fun x _ ↦ scalarLhsToRhs x)
    (fun _ hx ↦ scalarLhsToRhs_mem hx)
    (fun _ hx₁ _ hx₂ heq ↦ scalarLhsToRhs_inj hx₁ hx₂ heq)
    (fun _ hy ↦ let ⟨x, hx, heq⟩ := scalarLhsToRhs_surj hμν hy; ⟨x, hx, heq⟩)
    (fun x hx ↦ ?_)
  obtain ⟨_, _, hxa, _, _⟩ := mem_scalarLhsFinset_iff.mp hx
  have hsub : (x.2.1 ∩ x.2.2).card ≤ x.2.1.card := Finset.card_le_card Finset.inter_subset_left
  dsimp only [scalarLhsToRhs]
  rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hxa,
    Nat.add_sub_of_le (hxa ▸ hsub)]

private theorem scalarSymmOnPoly_eq_positive_expansion {n : ℕ} (S : Finset (Fin n)) (p q : ℕ) :
    scalarSymmOnPoly S p q =
      ∑ d ∈ Finset.range (min p q + 1),
        (((p + q - 2 * d).choose (min p q - d) : ℤ) : MvPolynomial (Fin n) ℤ) *
          ∑ L ∈ S.powersetCard d,
            ∑ T ∈ (S \ L).powersetCard (p + q + 1 - 2 * d), pairMonom L T := by
  have hsum : min p q + max p q = p + q := min_add_max p q
  rw [scalarSymmOnPoly]
  rw [scalarSymmOnPoly_eq_positive_expansion_aux S (min_le_max : min p q ≤ max p q), hsum]

/-- Real-valued positive expansion of `s_{p,q}(x)` into square-weighted monomials. -/
theorem scalarSymm_eq_positive_expansion {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    scalarSymm x p q =
      ∑ d ∈ Finset.range (min p q + 1),
        (((p + q - 2 * d).choose (min p q - d) : ℕ) : ℝ) *
          ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
            ∑ T ∈ (Finset.univ \ L).powersetCard (p + q + 1 - 2 * d),
              (∏ i ∈ L, x i ^ 2) * (∏ j ∈ T, x j) := by
  have h := congrArg (MvPolynomial.aeval x) (scalarSymmOnPoly_eq_positive_expansion Finset.univ p q)
  rw [aeval_scalarSymmOnPoly, show scalarSymmOn x Finset.univ p q = scalarSymm x p q from rfl] at h
  rw [h]
  simp only [map_sum, map_mul, map_intCast, aeval_pairMonom]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  norm_cast

/-- Scalar nonnegativity: for nonnegative nodes `x : Fin n → ℝ` (and in particular
positive nodes), `0 ≤ s_{p,q}(x)` for all `p, q : ℕ`. -/
theorem scalarSymm_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (p q : ℕ) :
    0 ≤ scalarSymm x p q := by
  rw [scalarSymm_eq_positive_expansion]
  refine Finset.sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  refine Finset.sum_nonneg fun L _ ↦ Finset.sum_nonneg fun T _ ↦ ?_
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ sq_nonneg (x i))
    (Finset.prod_nonneg fun j _ ↦ hx j)

end PolynomialExpansion

/-! ### 3. Remainder `R_{p,q}(x_I, x_J)` and explicit positive expansion -/

section Remainder

/-- The remainder scalar `R_{p,q}(x_I, x_J)` measuring `s_{p,q}(x)` minus its convolution over
the partition `(I, Iᶜ)`. -/
noncomputable def remainderSymm {n : ℕ} (x : Fin n → ℝ) (I : Finset (Fin n)) (p q : ℕ) : ℝ :=
  scalarSymm x p q -
    ∑ a ∈ Finset.range (p + 1),
      ∑ b ∈ Finset.range (q + 1),
        esymmOn x Iᶜ a * esymmOn x Iᶜ b * scalarSymmOn x I (p - a) (q - b)

/-- Definitional equation for `remainderSymm`. -/
theorem remainderSymm_def {n : ℕ} (x : Fin n → ℝ) (I : Finset (Fin n)) (p q : ℕ) :
    remainderSymm x I p q =
      scalarSymm x p q -
        ∑ a ∈ Finset.range (p + 1),
          ∑ b ∈ Finset.range (q + 1),
            esymmOn x Iᶜ a * esymmOn x Iᶜ b * scalarSymmOn x I (p - a) (q - b) :=
  rfl

private noncomputable def remainderSymmPoly {n : ℕ} (I : Finset (Fin n)) (p q : ℕ) :
    MvPolynomial (Fin n) ℤ :=
  scalarSymmOnPoly Finset.univ p q -
    ∑ a ∈ Finset.range (p + 1),
      ∑ b ∈ Finset.range (q + 1),
        esymmPoly Iᶜ a * esymmPoly Iᶜ b * scalarSymmOnPoly I (p - a) (q - b)

private theorem aeval_remainderSymmPoly {n : ℕ} (x : Fin n → ℝ) (I : Finset (Fin n)) (p q : ℕ) :
    MvPolynomial.aeval x (remainderSymmPoly I p q) = remainderSymm x I p q := by
  rw [remainderSymmPoly, remainderSymm_def, map_sub, aeval_scalarSymmOnPoly]
  simp only [map_sum, map_mul, aeval_esymmPoly, aeval_scalarSymmOnPoly]
  rfl

private noncomputable def convFinset {n : ℕ} (I : Finset (Fin n)) (p q : ℕ) :=
  (Finset.range (p + 1)).sigma fun a ↦
    (Finset.range (q + 1)).sigma fun b ↦
      (Iᶜ.powersetCard a).sigma fun _A ↦
        (Iᶜ.powersetCard b).sigma fun _B ↦
          (Finset.range (min (p - a) (q - b) + 1)).sigma fun dI ↦
            (I.powersetCard dI).sigma fun LI ↦
              (I \ LI).powersetCard ((p - a) + (q - b) + 1 - 2 * dI)

private noncomputable def targetFinset {n : ℕ} (I : Finset (Fin n)) (p q : ℕ) :=
  (Finset.range (min p q + 1)).sigma fun d ↦
    ((Finset.univ : Finset (Fin n)).powersetCard d).sigma fun L ↦
      (((Finset.univ \ L).powersetCard (p + q + 1 - 2 * d)).filter
          fun T ↦ (T ∩ I).Nonempty).sigma fun T ↦
        (Finset.range ((T ∩ Iᶜ).card + 1)).sigma fun h ↦
          (T ∩ Iᶜ).powersetCard h

private theorem mem_convFinset_iff {n : ℕ} {I : Finset (Fin n)} {p q : ℕ}
    {x : (_ : ℕ) × (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) ×
      (_ : ℕ) × (_ : Finset (Fin n)) × Finset (Fin n)} :
    x ∈ convFinset I p q ↔
      x.1 < p + 1 ∧ x.2.1 < q + 1 ∧
        x.2.2.1 ⊆ Iᶜ ∧ x.2.2.1.card = x.1 ∧
        x.2.2.2.1 ⊆ Iᶜ ∧ x.2.2.2.1.card = x.2.1 ∧
        x.2.2.2.2.1 < min (p - x.1) (q - x.2.1) + 1 ∧
        x.2.2.2.2.2.1 ⊆ I ∧ x.2.2.2.2.2.1.card = x.2.2.2.2.1 ∧
        x.2.2.2.2.2.2 ⊆ I \ x.2.2.2.2.2.1 ∧
        x.2.2.2.2.2.2.card = (p - x.1) + (q - x.2.1) + 1 - 2 * x.2.2.2.2.1 := by
  simp only [convFinset, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
    and_assoc]

private theorem mem_targetFinset_iff {n : ℕ} {I : Finset (Fin n)} {p q : ℕ}
    {y : (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) × (_ : ℕ) × Finset (Fin n)} :
    y ∈ targetFinset I p q ↔
      y.1 < min p q + 1 ∧ y.2.1 ⊆ Finset.univ ∧ y.2.1.card = y.1 ∧
        y.2.2.1 ⊆ Finset.univ \ y.2.1 ∧ y.2.2.1.card = p + q + 1 - 2 * y.1 ∧
        (y.2.2.1 ∩ I).Nonempty ∧ y.2.2.2.1 < (y.2.2.1 ∩ Iᶜ).card + 1 ∧
        y.2.2.2.2 ⊆ y.2.2.1 ∩ Iᶜ ∧ y.2.2.2.2.card = y.2.2.2.1 := by
  simp only [targetFinset, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
    Finset.mem_powersetCard, and_assoc]

private theorem target_binom_identity (p d tJ tI : ℕ) (hdp : d ≤ p) (htI : 1 ≤ tI) :
    (∑ h ∈ Finset.range (tJ + 1),
        (tJ.choose h : ℤ) *
          (if d + h ≤ p ∧ p - d - h ≤ tI - 1 then
            ((tI - 1).choose (p - d - h) : ℤ)
          else 0)) =
      (((tJ + tI - 1).choose (p - d) : ℤ)) := by
  have hvand : ((tJ + (tI - 1)).choose (p - d) : ℤ) =
      ∑ h ∈ Finset.range (p - d + 1), (tJ.choose h : ℤ) * ((tI - 1).choose (p - d - h) : ℤ) := by
    have hnat := Nat.add_choose_eq tJ (tI - 1) (p - d)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ tJ.choose x * (tI - 1).choose y)] at hnat
    exact_mod_cast hnat
  have hsum_eq : tJ + (tI - 1) = tJ + tI - 1 := by omega
  rw [← hsum_eq, hvand]
  let S : Finset ℕ := Finset.range (min tJ (p - d) + 1)
  have hS_sub_tJ : S ⊆ Finset.range (tJ + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))
  have hS_sub_pd : S ⊆ Finset.range (p - d + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))
  have hlhs :
      (∑ h ∈ Finset.range (tJ + 1),
          (tJ.choose h : ℤ) *
            (if d + h ≤ p ∧ p - d - h ≤ tI - 1 then
              ((tI - 1).choose (p - d - h) : ℤ)
            else 0)) =
        ∑ h ∈ S, (tJ.choose h : ℤ) * ((tI - 1).choose (p - d - h) : ℤ) := by
    rw [← Finset.sum_subset hS_sub_tJ]
    · refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hh_le : h ≤ p - d :=
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)).trans (min_le_right _ _)
      have hdh : d + h ≤ p := by omega
      by_cases hti : p - d - h ≤ tI - 1
      · simp [hdh, hti]
      · have hlt : tI - 1 < p - d - h := lt_of_not_ge hti
        simp [hdh, hti, Nat.choose_eq_zero_of_lt hlt]
    · intro h hh hnS
      simp only [S, Finset.mem_range] at hh hnS
      have hndh : ¬ (d + h ≤ p) := by omega
      simp [hndh]
  have hrhs :
      (∑ h ∈ Finset.range (p - d + 1), (tJ.choose h : ℤ) * ((tI - 1).choose (p - d - h) : ℤ)) =
        ∑ h ∈ S, (tJ.choose h : ℤ) * ((tI - 1).choose (p - d - h) : ℤ) := by
    rw [← Finset.sum_subset hS_sub_pd]
    intro h hh hnS
    simp only [S, Finset.mem_range] at hh hnS
    have hlt : tJ < h := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  exact hlhs.trans hrhs.symm

private theorem remainderSymmPoly_full_split {n : ℕ} (I : Finset (Fin n)) (p q : ℕ) :
    scalarSymmOnPoly Finset.univ p q =
      (∑ d ∈ Finset.range (min p q + 1),
          (((p + q - 2 * d).choose (min p q - d) : ℤ) : MvPolynomial (Fin n) ℤ) *
            ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
              ∑ T ∈ (Finset.univ \ L).powersetCard (p + q + 1 - 2 * d) with
                  (T ∩ I).Nonempty,
                pairMonom L T) +
        ∑ d ∈ Finset.range (min p q + 1),
          (((p + q - 2 * d).choose (min p q - d) : ℤ) : MvPolynomial (Fin n) ℤ) *
            ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
              ∑ T ∈ (Finset.univ \ L).powersetCard (p + q + 1 - 2 * d) with T ⊆ Iᶜ,
                pairMonom L T := by
  rw [scalarSymmOnPoly_eq_positive_expansion Finset.univ p q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  have hT_iff (T : Finset (Fin n)) : ¬ (T ∩ I).Nonempty ↔ T ⊆ Iᶜ := by
    simp [Finset.Nonempty, Finset.subset_iff]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ \ L).powersetCard (p + q + 1 - 2 * d))
    (p := fun T ↦ (T ∩ I).Nonempty)
    (f := fun T ↦ pairMonom L T)
  rw [← hsplit]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext T
  simp only [Finset.mem_filter, hT_iff]

private theorem remainderConv_eq_flat {n : ℕ} (I : Finset (Fin n)) (p q : ℕ) :
    (∑ a ∈ Finset.range (p + 1),
        ∑ b ∈ Finset.range (q + 1),
          esymmPoly Iᶜ a * esymmPoly Iᶜ b * scalarSymmOnPoly I (p - a) (q - b)) =
      ∑ x ∈ convFinset I p q,
        ((((p - x.1) + (q - x.2.1) - 2 * x.2.2.2.2.1).choose
            (min (p - x.1) (q - x.2.1) - x.2.2.2.2.1) : ℤ) :
            MvPolynomial (Fin n) ℤ) *
          pairMonom ((x.2.2.1 ∩ x.2.2.2.1) ∪ x.2.2.2.2.2.1)
            (symmDiff x.2.2.1 x.2.2.2.1 ∪ x.2.2.2.2.2.2) := by
  rw [convFinset, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [esymmPoly, esymmPoly, scalarSymmOnPoly_eq_positive_expansion I (p - a) (q - b),
    Finset.sum_sigma, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.sum_sigma, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [Finset.sum_sigma, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun dI _ ↦ ?_
  rw [Finset.sum_sigma, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun LI hLI ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun TI hTI ↦ ?_
  have hA_sub : A ⊆ Iᶜ := (Finset.mem_powersetCard.mp hA).1
  have hB_sub : B ⊆ Iᶜ := (Finset.mem_powersetCard.mp hB).1
  have hLI_sub : LI ⊆ I := (Finset.mem_powersetCard.mp hLI).1
  have hTI_sub : TI ⊆ I := (Finset.mem_powersetCard.mp hTI).1.trans Finset.sdiff_subset
  have hdisj_L : Disjoint (A ∩ B) LI := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
    Finset.mem_compl.mp (hA_sub (Finset.inter_subset_left hz1)) (hLI_sub hz2)
  have hdisj_T : Disjoint (symmDiff A B) TI := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    have hzJ : z ∈ Iᶜ := by
      rcases Finset.mem_symmDiff.mp hz1 with ⟨hzA, _⟩ | ⟨hzB, _⟩
      · exact hA_sub hzA
      · exact hB_sub hzB
    exact Finset.mem_compl.mp hzJ (hTI_sub hz2)
  have hmul_mon :
      ((∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) *
          (∏ j ∈ B, MvPolynomial.X j)) *
        pairMonom LI TI =
        pairMonom ((A ∩ B) ∪ LI) (symmDiff A B ∪ TI) := by
    rw [prod_X_mul_prod_X_eq_pairMonom A B, pairMonom, pairMonom, pairMonom,
      Finset.prod_union hdisj_L, Finset.prod_union hdisj_T]
    ring
  rw [mul_assoc _ _ (pairMonom LI TI), mul_left_comm _ _ (pairMonom LI TI), hmul_mon]

private theorem remainderTarget_eq_flat {n : ℕ} (I : Finset (Fin n)) {p q : ℕ} (hpq : p ≤ q) :
    (∑ d ∈ Finset.range (p + 1),
        (((p + q - 2 * d).choose (p - d) : ℤ) : MvPolynomial (Fin n) ℤ) *
          ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
            ∑ T ∈ (Finset.univ \ L).powersetCard (p + q + 1 - 2 * d) with
                (T ∩ I).Nonempty,
              pairMonom L T) =
      ∑ y ∈ (targetFinset I p q).filter
          (fun y ↦ y.1 + y.2.2.2.1 ≤ p ∧ p - y.1 - y.2.2.2.1 ≤ (y.2.2.1 ∩ I).card - 1),
        ((((y.2.2.1 ∩ I).card - 1).choose (p - y.1 - y.2.2.2.1) : ℤ) :
            MvPolynomial (Fin n) ℤ) *
          pairMonom y.2.1 y.2.2.1 := by
  have hmin : min p q = p := min_eq_left hpq
  rw [Finset.sum_filter]
  symm
  simp only [targetFinset, hmin]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : d ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  rw [Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hTpow, hTI_ne⟩ := Finset.mem_filter.mp hT
  have hTcard : T.card = p + q + 1 - 2 * d := (Finset.mem_powersetCard.mp hTpow).2
  have hTI_pos : 1 ≤ (T ∩ I).card := Finset.card_pos.mpr hTI_ne
  have hTsplit : (T ∩ Iᶜ).card + (T ∩ I).card = T.card := by
    have hdisj : Disjoint (T ∩ Iᶜ) (T ∩ I) := Finset.disjoint_left.mpr fun z h1 h2 ↦
      (Finset.mem_compl.mp (Finset.mem_inter.mp h1).2) (Finset.mem_inter.mp h2).2
    have hu : (T ∩ Iᶜ) ∪ (T ∩ I) = T := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hid := target_binom_identity p d (T ∩ Iᶜ).card (T ∩ I).card hd_le hTI_pos
  rw [Finset.sum_sigma]
  have hconst : ∀ h ∈ Finset.range ((T ∩ Iᶜ).card + 1),
      (∑ _DJ ∈ (T ∩ Iᶜ).powersetCard h,
          if d + h ≤ p ∧ p - d - h ≤ (T ∩ I).card - 1 then
            ((((T ∩ I).card - 1).choose (p - d - h) : ℤ) : MvPolynomial (Fin n) ℤ) *
              pairMonom L T
          else 0) =
        ((((T ∩ Iᶜ).card.choose h : ℤ) *
          (if d + h ≤ p ∧ p - d - h ≤ (T ∩ I).card - 1 then
            (((T ∩ I).card - 1).choose (p - d - h) : ℤ)
          else 0) : ℤ) : MvPolynomial (Fin n) ℤ) * pairMonom L T := fun h _ ↦ by
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    split_ifs
    · push_cast; ring
    · simp
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  congr 1
  have hcast :
      (∑ h ∈ Finset.range ((T ∩ Iᶜ).card + 1),
          ((((T ∩ Iᶜ).card.choose h : ℤ) *
            (if d + h ≤ p ∧ p - d - h ≤ (T ∩ I).card - 1 then
              (((T ∩ I).card - 1).choose (p - d - h) : ℤ)
            else 0) : ℤ) : MvPolynomial (Fin n) ℤ)) =
        ((∑ h ∈ Finset.range ((T ∩ Iᶜ).card + 1),
            ((T ∩ Iᶜ).card.choose h : ℤ) *
              (if d + h ≤ p ∧ p - d - h ≤ (T ∩ I).card - 1 then
                (((T ∩ I).card - 1).choose (p - d - h) : ℤ)
              else 0) : ℤ) : MvPolynomial (Fin n) ℤ) := by
    push_cast; rfl
  rw [hcast, hid, show (T ∩ Iᶜ).card + (T ∩ I).card - 1 = p + q - 2 * d by omega]

private def convToTarget {n : ℕ}
    (x : (_ : ℕ) × (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) ×
      (_ : ℕ) × (_ : Finset (Fin n)) × Finset (Fin n)) :
    (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) × (_ : ℕ) × Finset (Fin n) :=
  ⟨((x.2.2.1 ∩ x.2.2.2.1) ∪ x.2.2.2.2.2.1).card,
    (x.2.2.1 ∩ x.2.2.2.1) ∪ x.2.2.2.2.2.1,
    symmDiff x.2.2.1 x.2.2.2.1 ∪ x.2.2.2.2.2.2,
    (x.2.2.1 \ (x.2.2.1 ∩ x.2.2.2.1)).card,
    x.2.2.1 \ (x.2.2.1 ∩ x.2.2.2.1)⟩

private theorem convToTarget_mem {n : ℕ} {I : Finset (Fin n)} {p q : ℕ} (hpq : p ≤ q)
    {x : (_ : ℕ) × (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) ×
      (_ : ℕ) × (_ : Finset (Fin n)) × Finset (Fin n)}
    (hx : x ∈ convFinset I p q) :
    convToTarget x ∈ (targetFinset I p q).filter
      (fun y ↦ y.1 + y.2.2.2.1 ≤ p ∧ p - y.1 - y.2.2.2.1 ≤ (y.2.2.1 ∩ I).card - 1) := by
  obtain ⟨ha_lt, hb_lt, hAJ, hAc, hBJ, hBc, hdI_lt, hLI_sub, hLIc, hTI_sub, hTIc⟩ :=
    mem_convFinset_iff.mp hx
  rcases x with ⟨a, b, A, B, dI, LI, TI⟩
  dsimp only at ha_lt hb_lt hAJ hAc hBJ hBc hdI_lt hLI_sub hLIc hTI_sub hTIc ⊢
  have hLJ_sub : A ∩ B ⊆ Iᶜ := Finset.inter_subset_left.trans hAJ
  have hdisj_L : Disjoint (A ∩ B) LI := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
    Finset.mem_compl.mp (hLJ_sub hz1) (hLI_sub hz2)
  have hTJ_sub : symmDiff A B ⊆ Iᶜ := fun z hz ↦ by
    rcases Finset.mem_symmDiff.mp hz with ⟨hzA, _⟩ | ⟨hzB, _⟩
    · exact hAJ hzA
    · exact hBJ hzB
  have hTI_subI : TI ⊆ I := hTI_sub.trans Finset.sdiff_subset
  have hdisj_T : Disjoint (symmDiff A B) TI := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
    Finset.mem_compl.mp (hTJ_sub hz1) (hTI_subI hz2)
  have hdisj_LT : Disjoint ((A ∩ B) ∪ LI) (symmDiff A B ∪ TI) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        rcases Finset.mem_symmDiff.mp hz2 with ⟨_, hzB⟩ | ⟨_, hzA⟩
        · exact hzB (Finset.mem_inter.mp hz1).2
        · exact hzA (Finset.mem_inter.mp hz1).1
    · exact Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        Finset.mem_compl.mp (hLJ_sub hz1) (hTI_subI hz2)
    · exact Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        Finset.mem_compl.mp (hTJ_sub hz2) (hLI_sub hz1)
    · exact Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_sdiff.mp (hTI_sub hz2)).2 hz1
  have hLcard : ((A ∩ B) ∪ LI).card = (A ∩ B).card + dI := by
    rw [Finset.card_union_of_disjoint hdisj_L, hLIc]
  have hTJ_card : (symmDiff A B).card + 2 * (A ∩ B).card = a + b := by
    have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    have h1 : (A \ B).card + (A ∩ B).card = a := by
      rw [Finset.card_sdiff_add_card_inter, hAc]
    have h2 : (B \ A).card + (A ∩ B).card = b := by
      rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hBc]
    have h3 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
      rw [show symmDiff A B = (A \ B) ∪ (B \ A) from rfl, Finset.card_union_of_disjoint hdisj]
    omega
  have hTcard : (symmDiff A B ∪ TI).card = p + q + 1 - 2 * ((A ∩ B) ∪ LI).card := by
    rw [Finset.card_union_of_disjoint hdisj_T, hTIc, hLcard]
    omega
  have hT_inter_I : (symmDiff A B ∪ TI) ∩ I = TI := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hzI⟩ ↦ h.elim (fun hT ↦ absurd hzI (Finset.mem_compl.mp (hTJ_sub hT))) id,
      fun hz ↦ ⟨Or.inr hz, hTI_subI hz⟩⟩
  have hT_inter_J : (symmDiff A B ∪ TI) ∩ Iᶜ = symmDiff A B := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hzJ⟩ ↦ h.elim id (fun hT ↦ absurd (hTI_subI hT) (Finset.mem_compl.mp hzJ)),
      fun hz ↦ ⟨Or.inl hz, hTJ_sub hz⟩⟩
  have hD_sub : A \ (A ∩ B) ⊆ symmDiff A B := fun z hz ↦ by
    rw [Finset.mem_sdiff, Finset.mem_inter] at hz
    exact Finset.mem_symmDiff.mpr (Or.inl ⟨hz.1, fun hB ↦ hz.2 ⟨hz.1, hB⟩⟩)
  have hD_card : (A \ (A ∩ B)).card = a - (A ∩ B).card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hAc]
  have hAB_le_a : (A ∩ B).card ≤ a := by
    rw [← hAc]; exact Finset.card_le_card Finset.inter_subset_left
  have hAB_le_b : (A ∩ B).card ≤ b := by
    rw [← hBc]; exact Finset.card_le_card Finset.inter_subset_right
  have hd_le_min : ((A ∩ B) ∪ LI).card ≤ min p q := by
    rw [hLcard]
    omega
  have hTI_ne : TI.Nonempty := Finset.card_pos.mp (by rw [hTIc]; omega)
  refine Finset.mem_filter.mpr ⟨mem_targetFinset_iff.mpr ?_, ?_⟩
  · dsimp only [convToTarget]
    exact ⟨by omega, Finset.subset_univ _, rfl,
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj_LT.symm⟩, hTcard,
      by rwa [hT_inter_I],
      by rw [hT_inter_J]; exact Nat.lt_succ_of_le (Finset.card_le_card hD_sub),
      by rwa [hT_inter_J], rfl⟩
  · dsimp only [convToTarget]
    rw [hT_inter_I, hLcard, hD_card, hTIc]
    omega

private theorem convToTarget_inj {n : ℕ} {I : Finset (Fin n)} {p q : ℕ}
    {x₁ x₂ : (_ : ℕ) × (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) ×
      (_ : ℕ) × (_ : Finset (Fin n)) × Finset (Fin n)}
    (hx₁ : x₁ ∈ convFinset I p q) (hx₂ : x₂ ∈ convFinset I p q)
    (heq : convToTarget x₁ = convToTarget x₂) : x₁ = x₂ := by
  obtain ⟨_, _, hAJ₁, hAc₁, hBJ₁, hBc₁, _, hLI₁, hLIc₁, hTI₁, _⟩ := mem_convFinset_iff.mp hx₁
  obtain ⟨_, _, hAJ₂, hAc₂, hBJ₂, hBc₂, _, hLI₂, hLIc₂, hTI₂, _⟩ := mem_convFinset_iff.mp hx₂
  rcases x₁ with ⟨a₁, b₁, A₁, B₁, dI₁, LI₁, TI₁⟩
  rcases x₂ with ⟨a₂, b₂, A₂, B₂, dI₂, LI₂, TI₂⟩
  dsimp only at hAJ₁ hAc₁ hBJ₁ hBc₁ hLI₁ hLIc₁ hTI₁ hAJ₂ hAc₂ hBJ₂ hBc₂ hLI₂ hLIc₂ hTI₂
  have hL_eq : (A₁ ∩ B₁) ∪ LI₁ = (A₂ ∩ B₂) ∪ LI₂ := congrArg (fun z ↦ z.2.1) heq
  have hT_eq : symmDiff A₁ B₁ ∪ TI₁ = symmDiff A₂ B₂ ∪ TI₂ := congrArg (fun z ↦ z.2.2.1) heq
  have hD_eq : A₁ \ (A₁ ∩ B₁) = A₂ \ (A₂ ∩ B₂) := congrArg (fun z ↦ z.2.2.2.2) heq
  have hLI_eq : LI₁ = LI₂ := by
    have hi (A B LI : Finset (Fin n)) (hA : A ⊆ Iᶜ) (hLI : LI ⊆ I) :
        ((A ∩ B) ∪ LI) ∩ I = LI := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hzI⟩ ↦ h.elim (fun hAB ↦ absurd hzI
        (Finset.mem_compl.mp (hA hAB.1))) id, fun hz ↦ ⟨Or.inr hz, hLI hz⟩⟩
    rw [← hi A₁ B₁ LI₁ hAJ₁ hLI₁, ← hi A₂ B₂ LI₂ hAJ₂ hLI₂, hL_eq]
  have hLJ_eq : A₁ ∩ B₁ = A₂ ∩ B₂ := by
    have hi (A B LI : Finset (Fin n)) (hA : A ⊆ Iᶜ) (hLI : LI ⊆ I) :
        ((A ∩ B) ∪ LI) ∩ Iᶜ = A ∩ B := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hzJ⟩ ↦ h.elim id (fun hL ↦ absurd (hLI hL) (Finset.mem_compl.mp hzJ)),
        fun hz ↦ ⟨Or.inl hz, hA hz.1⟩⟩
    rw [← hi A₁ B₁ LI₁ hAJ₁ hLI₁, ← hi A₂ B₂ LI₂ hAJ₂ hLI₂, hL_eq]
  have hTI_eq : TI₁ = TI₂ := by
    have hi (A B TI : Finset (Fin n)) (hA : A ⊆ Iᶜ) (hB : B ⊆ Iᶜ) (hTI : TI ⊆ I) :
        (symmDiff A B ∪ TI) ∩ I = TI := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨h, hzI⟩ ↦ h.elim (fun hsym ↦ ?_) id, fun hz ↦ ⟨Or.inr hz, hTI hz⟩⟩
      rcases Finset.mem_symmDiff.mp hsym with ⟨hzA, _⟩ | ⟨hzB, _⟩
      · exact absurd hzI (Finset.mem_compl.mp (hA hzA))
      · exact absurd hzI (Finset.mem_compl.mp (hB hzB))
    rw [← hi A₁ B₁ TI₁ hAJ₁ hBJ₁ (hTI₁.trans Finset.sdiff_subset),
      ← hi A₂ B₂ TI₂ hAJ₂ hBJ₂ (hTI₂.trans Finset.sdiff_subset), hT_eq]
  have hTJ_eq : symmDiff A₁ B₁ = symmDiff A₂ B₂ := by
    have hi (A B TI : Finset (Fin n)) (hA : A ⊆ Iᶜ) (hB : B ⊆ Iᶜ) (hTI : TI ⊆ I) :
        (symmDiff A B ∪ TI) ∩ Iᶜ = symmDiff A B := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨h, hzJ⟩ ↦ h.elim id (fun hT ↦ absurd (hTI hT)
        (Finset.mem_compl.mp hzJ)), fun hz ↦ ⟨Or.inl hz, ?_⟩⟩
      rcases Finset.mem_symmDiff.mp hz with ⟨hzA, _⟩ | ⟨hzB, _⟩
      · exact hA hzA
      · exact hB hzB
    rw [← hi A₁ B₁ TI₁ hAJ₁ hBJ₁ (hTI₁.trans Finset.sdiff_subset),
      ← hi A₂ B₂ TI₂ hAJ₂ hBJ₂ (hTI₂.trans Finset.sdiff_subset), hT_eq]
  have hA_eq : A₁ = A₂ := by
    rw [← Finset.union_sdiff_of_subset (Finset.inter_subset_left : A₁ ∩ B₁ ⊆ A₁),
      ← Finset.union_sdiff_of_subset (Finset.inter_subset_left : A₂ ∩ B₂ ⊆ A₂), hD_eq, hLJ_eq]
  have hB_eq : B₁ = B₂ := by
    rw [show B₁ = symmDiff A₁ (symmDiff A₁ B₁) by simp,
      show B₂ = symmDiff A₂ (symmDiff A₂ B₂) by simp, hTJ_eq, hA_eq]
  have ha_eq : a₁ = a₂ := by rw [← hAc₁, ← hAc₂, hA_eq]
  have hb_eq : b₁ = b₂ := by rw [← hBc₁, ← hBc₂, hB_eq]
  have hdI_eq : dI₁ = dI₂ := by rw [← hLIc₁, ← hLIc₂, hLI_eq]
  subst ha_eq; subst hb_eq; subst hdI_eq; subst hA_eq; subst hB_eq; subst hLI_eq; subst hTI_eq
  rfl

private theorem convToTarget_surj {n : ℕ} {I : Finset (Fin n)} {p q : ℕ} (hpq : p ≤ q)
    {y : (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) × (_ : ℕ) × Finset (Fin n)}
    (hy : y ∈ (targetFinset I p q).filter
      (fun y ↦ y.1 + y.2.2.2.1 ≤ p ∧ p - y.1 - y.2.2.2.1 ≤ (y.2.2.1 ∩ I).card - 1)) :
    ∃ x ∈ convFinset I p q, convToTarget x = y := by
  obtain ⟨hy_mem, hy_cond⟩ := Finset.mem_filter.mp hy
  obtain ⟨hd_lt, _, hLc, hT_sdiff, hTc, hTI_ne, hh_lt, hDJ_sub, hDJc⟩ :=
    mem_targetFinset_iff.mp hy_mem
  rcases y with ⟨d, L, T, h, DJ⟩
  dsimp only at hd_lt hLc hT_sdiff hTc hTI_ne hh_lt hDJ_sub hDJc hy_cond
  have hL_split : L = (L ∩ Iᶜ) ∪ (L ∩ I) := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hdisj_L : Disjoint (L ∩ Iᶜ) (L ∩ I) := Finset.disjoint_left.mpr fun z h1 h2 ↦
    Finset.mem_compl.mp (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hLcard : (L ∩ Iᶜ).card + (L ∩ I).card = d := by
    rw [← Finset.card_union_of_disjoint hdisj_L, ← hL_split, hLc]
  have hT_split : T = (T ∩ Iᶜ) ∪ (T ∩ I) := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hdisj_T : Disjoint (T ∩ Iᶜ) (T ∩ I) := Finset.disjoint_left.mpr fun z h1 h2 ↦
    Finset.mem_compl.mp (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hTcard : (T ∩ Iᶜ).card + (T ∩ I).card = p + q + 1 - 2 * d := by
    rw [← Finset.card_union_of_disjoint hdisj_T, ← hT_split, hTc]
  have hdisj_LT : Disjoint L T := Finset.disjoint_left.mpr fun z hzL hzT ↦
    (Finset.mem_sdiff.mp (hT_sdiff hzT)).2 hzL
  have hdisj_LJ_TJ : Disjoint (L ∩ Iᶜ) (T ∩ Iᶜ) :=
    hdisj_LT.mono Finset.inter_subset_left Finset.inter_subset_left
  have hdisj_LI_TI : Disjoint (L ∩ I) (T ∩ I) :=
    hdisj_LT.mono Finset.inter_subset_left Finset.inter_subset_left
  have hdisj_LJ_DJ : Disjoint (L ∩ Iᶜ) DJ := hdisj_LJ_TJ.mono_right hDJ_sub
  have hdisj_LJ_TDJ : Disjoint (L ∩ Iᶜ) ((T ∩ Iᶜ) \ DJ) :=
    hdisj_LJ_TJ.mono_right Finset.sdiff_subset
  let A := (L ∩ Iᶜ) ∪ DJ
  let B := (L ∩ Iᶜ) ∪ ((T ∩ Iᶜ) \ DJ)
  have hAB_inter : A ∩ B = (L ∩ Iᶜ) := by
    ext z; simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hzL | hzD, hzL' | ⟨_, hnzD⟩⟩
      · exact hzL
      · exact hzL
      · exact absurd hzD (fun h' ↦ Finset.disjoint_left.mp hdisj_LJ_DJ
          (Finset.mem_inter.mpr hzL') h')
      · exact absurd hzD hnzD
    · intro hz; exact ⟨Or.inl hz, Or.inl hz⟩
  have hAB_sym : symmDiff A B = (T ∩ Iᶜ) := by
    ext z; simp only [A, B, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hzL | hzD, hnot⟩ | ⟨hzL | ⟨hzT, _⟩, hnot⟩)
      · exact absurd (Or.inl hzL) hnot
      · exact hDJ_sub hzD
      · exact absurd (Or.inl hzL) hnot
      · exact hzT
    · intro hzT
      by_cases hzD : z ∈ DJ
      · left; refine ⟨Or.inr hzD, fun h' ↦ ?_⟩
        rcases h' with hzL | ⟨_, hnzD⟩
        · exact Finset.disjoint_left.mp hdisj_LJ_TJ hzL hzT
        · exact hnzD hzD
      · right; refine ⟨Or.inr ⟨hzT, hzD⟩, fun h' ↦ ?_⟩
        rcases h' with hzL | hzD'
        · exact Finset.disjoint_left.mp hdisj_LJ_TJ hzL hzT
        · exact hzD hzD'
  have hAD : A \ (A ∩ B) = DJ := by
    rw [hAB_inter]; exact Finset.union_sdiff_cancel_left hdisj_LJ_DJ
  have hA_sub : A ⊆ Iᶜ :=
    Finset.union_subset Finset.inter_subset_right (hDJ_sub.trans Finset.inter_subset_right)
  have hB_sub : B ⊆ Iᶜ := Finset.union_subset Finset.inter_subset_right
    (Finset.sdiff_subset.trans Finset.inter_subset_right)
  have hA_card : A.card = (L ∩ Iᶜ).card + h := by
    rw [Finset.card_union_of_disjoint hdisj_LJ_DJ, hDJc]
  have hDJ_le_TJ : h ≤ (T ∩ Iᶜ).card := by rw [← hDJc]; exact Finset.card_le_card hDJ_sub
  have hB_card : B.card = (L ∩ Iᶜ).card + (T ∩ Iᶜ).card - h := by
    rw [Finset.card_union_of_disjoint hdisj_LJ_TDJ, Finset.card_sdiff_of_subset hDJ_sub, hDJc]
    omega
  have hTI_pos : 1 ≤ (T ∩ I).card := Finset.card_pos.mpr hTI_ne
  have hTI_card : (T ∩ I).card =
      (p - ((L ∩ Iᶜ).card + h)) + (q - ((L ∩ Iᶜ).card + (T ∩ Iᶜ).card - h)) +
        1 - 2 * (L ∩ I).card := by
    omega
  refine ⟨⟨(L ∩ Iᶜ).card + h, (L ∩ Iᶜ).card + (T ∩ Iᶜ).card - h, A, B,
    (L ∩ I).card, L ∩ I, T ∩ I⟩, ?_, ?_⟩
  · refine mem_convFinset_iff.mpr ?_
    dsimp only
    exact ⟨by omega, by omega, hA_sub, hA_card, hB_sub, hB_card, by omega,
      Finset.inter_subset_right, rfl,
      Finset.subset_sdiff.mpr ⟨Finset.inter_subset_right, hdisj_LI_TI.symm⟩, hTI_card⟩
  · refine Sigma.ext (by simp [convToTarget, hAB_inter, ← hL_split, hLc]) ?_
    apply heq_of_eq
    dsimp only [convToTarget]
    rw [hAD, hAB_inter, ← hL_split, hAB_sym, ← hT_split, hDJc]

private theorem convToTarget_val {n : ℕ} {I : Finset (Fin n)} {p q : ℕ}
    {x : (_ : ℕ) × (_ : ℕ) × (_ : Finset (Fin n)) × (_ : Finset (Fin n)) ×
      (_ : ℕ) × (_ : Finset (Fin n)) × Finset (Fin n)}
    (hx : x ∈ convFinset I p q) :
    ((((p - x.1) + (q - x.2.1) - 2 * x.2.2.2.2.1).choose
        (min (p - x.1) (q - x.2.1) - x.2.2.2.2.1) : ℤ) : MvPolynomial (Fin n) ℤ) *
        pairMonom ((x.2.2.1 ∩ x.2.2.2.1) ∪ x.2.2.2.2.2.1)
          (symmDiff x.2.2.1 x.2.2.2.1 ∪ x.2.2.2.2.2.2) =
      ((((((convToTarget x).2.2.1 ∩ I).card - 1).choose
          (p - (convToTarget x).1 - (convToTarget x).2.2.2.1) : ℤ) :
          MvPolynomial (Fin n) ℤ) *
        pairMonom (convToTarget x).2.1 (convToTarget x).2.2.1) := by
  obtain ⟨ha_lt, hb_lt, hAJ, hAc, hBJ, hBc, hdI_lt, hLI_sub, hLIc, hTI_sub, hTIc⟩ :=
    mem_convFinset_iff.mp hx
  rcases x with ⟨a, b, A, B, dI, LI, TI⟩
  dsimp only at ha_lt hb_lt hAJ hAc hBJ hBc hdI_lt hLI_sub hLIc hTI_sub hTIc ⊢
  have hLJ_sub : A ∩ B ⊆ Iᶜ := Finset.inter_subset_left.trans hAJ
  have hdisj_L : Disjoint (A ∩ B) LI := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
    Finset.mem_compl.mp (hLJ_sub hz1) (hLI_sub hz2)
  have hTJ_sub : symmDiff A B ⊆ Iᶜ := fun z hz ↦ by
    rcases Finset.mem_symmDiff.mp hz with ⟨hzA, _⟩ | ⟨hzB, _⟩
    · exact hAJ hzA
    · exact hBJ hzB
  have hTI_subI : TI ⊆ I := hTI_sub.trans Finset.sdiff_subset
  have hTI_inter : (symmDiff A B ∪ TI) ∩ I = TI := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hzI⟩ ↦ h.elim (fun hT ↦ absurd hzI (Finset.mem_compl.mp (hTJ_sub hT))) id,
      fun hz ↦ ⟨Or.inr hz, hTI_subI hz⟩⟩
  have hLcard : ((A ∩ B) ∪ LI).card = (A ∩ B).card + dI := by
    rw [Finset.card_union_of_disjoint hdisj_L, hLIc]
  have hDcard : (A \ (A ∩ B)).card = a - (A ∩ B).card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hAc]
  have h1 : (A ∩ B).card ≤ a := by
    rw [← hAc]; exact Finset.card_le_card Finset.inter_subset_left
  dsimp only [convToTarget]
  rw [hTI_inter, hLcard, hDcard, hTIc]
  congr 3
  have hnum : (p - a) + (q - b) - 2 * dI = (p - a) + (q - b) + 1 - 2 * dI - 1 := by omega
  by_cases hcmp : p - a ≤ q - b
  · rw [min_eq_left hcmp, hnum]
    congr 1; omega
  · have hgt : q - b < p - a := not_le.mp hcmp
    rw [min_eq_right hgt.le, ← hnum]
    have hsym := Nat.choose_symm (by omega : q - b - dI ≤ (p - a) + (q - b) - 2 * dI)
    rw [show (p - a) + (q - b) - 2 * dI - (q - b - dI) =
        p - ((A ∩ B).card + dI) - (a - (A ∩ B).card) by omega] at hsym
    exact hsym.symm

private theorem remainderSymmPoly_eq_explicit_aux {n : ℕ} (I : Finset (Fin n)) {p q : ℕ}
    (hpq : p ≤ q) :
    remainderSymmPoly I p q =
      ∑ d ∈ Finset.range (p + 1),
        (((p + q - 2 * d).choose (p - d) : ℤ) : MvPolynomial (Fin n) ℤ) *
          ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
            ∑ T ∈ (Finset.univ \ L).powersetCard (p + q + 1 - 2 * d) with T ⊆ Iᶜ,
              pairMonom L T := by
  have hmin : min p q = p := min_eq_left hpq
  have hfull := remainderSymmPoly_full_split I p q
  rw [hmin] at hfull
  have hconv_eq :
      (∑ a ∈ Finset.range (p + 1),
          ∑ b ∈ Finset.range (q + 1),
            esymmPoly Iᶜ a * esymmPoly Iᶜ b * scalarSymmOnPoly I (p - a) (q - b)) =
        ∑ d ∈ Finset.range (p + 1),
          (((p + q - 2 * d).choose (p - d) : ℤ) : MvPolynomial (Fin n) ℤ) *
            ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
              ∑ T ∈ (Finset.univ \ L).powersetCard (p + q + 1 - 2 * d) with
                  (T ∩ I).Nonempty,
                pairMonom L T := by
    rw [remainderConv_eq_flat I p q, remainderTarget_eq_flat I hpq]
    exact Finset.sum_bij (fun x _ ↦ convToTarget x)
      (fun _ hx ↦ convToTarget_mem hpq hx)
      (fun _ hx₁ _ hx₂ heq ↦ convToTarget_inj hx₁ hx₂ heq)
      (fun _ hy ↦ let ⟨x, hx, heq⟩ := convToTarget_surj hpq hy; ⟨x, hx, heq⟩)
      (fun _ hx ↦ convToTarget_val hx)
  rw [remainderSymmPoly, hfull, hconv_eq]
  ring

/-- **Explicit positive expansion of the remainder `R_{p,q}`**:
`R_{p,q}(x_I, x_J)` equals the subsum of positive terms in `s_{p,q}(x)` for which `T ⊆ Iᶜ`. -/
theorem remainderSymm_eq_explicit {n : ℕ} (x : Fin n → ℝ) (I : Finset (Fin n)) (p q : ℕ) :
    remainderSymm x I p q =
      ∑ d ∈ Finset.range (min p q + 1),
        (((p + q - 2 * d).choose (min p q - d) : ℕ) : ℝ) *
          ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
            ∑ T ∈ (Finset.univ \ L).powersetCard (p + q + 1 - 2 * d) with T ⊆ Iᶜ,
              (∏ i ∈ L, x i ^ 2) * (∏ j ∈ T, x j) := by
  have hpoly :
      remainderSymmPoly I p q =
        ∑ d ∈ Finset.range (min p q + 1),
          (((p + q - 2 * d).choose (min p q - d) : ℤ) : MvPolynomial (Fin n) ℤ) *
            ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
              ∑ T ∈ (Finset.univ \ L).powersetCard (p + q + 1 - 2 * d) with T ⊆ Iᶜ,
                pairMonom L T := by
    by_cases hpq : p ≤ q
    · simpa [min_eq_left hpq] using remainderSymmPoly_eq_explicit_aux I hpq
    · have hqp : q ≤ p := (not_le.mp hpq).le
      have hcomm : remainderSymmPoly I p q = remainderSymmPoly I q p := by
        simp only [remainderSymmPoly]
        have hs1 : scalarSymmOnPoly (Finset.univ : Finset (Fin n)) p q =
            scalarSymmOnPoly (Finset.univ : Finset (Fin n)) q p := by
          simp only [scalarSymmOnPoly, min_comm, max_comm]
        have hs2 :
            (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
                esymmPoly Iᶜ a * esymmPoly Iᶜ b * scalarSymmOnPoly I (p - a) (q - b)) =
              ∑ b ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + 1),
                esymmPoly Iᶜ b * esymmPoly Iᶜ a * scalarSymmOnPoly I (q - b) (p - a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [show scalarSymmOnPoly I (p - a) (q - b) = scalarSymmOnPoly I (q - b) (p - a) by
            simp only [scalarSymmOnPoly, min_comm, max_comm]]
          ring
        rw [hs1, hs2]
      rw [hcomm, remainderSymmPoly_eq_explicit_aux I hqp, min_eq_right hqp]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [add_comm q p]
  have hev := congrArg (MvPolynomial.aeval x) hpoly
  rw [aeval_remainderSymmPoly] at hev
  rw [hev]
  simp only [map_sum, map_mul, map_intCast, aeval_pairMonom]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  norm_cast

/-- **Nonnegativity of `R_{p,q}(x_I, x_J)`**: for nonnegative nodes `x : Fin n → ℝ`,
`0 ≤ R_{p,q}(x_I, x_J)` for every subset `I` and all `p, q : ℕ`. -/
theorem remainderSymm_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (I : Finset (Fin n)) (p q : ℕ) :
    0 ≤ remainderSymm x I p q := by
  rw [remainderSymm_eq_explicit]
  refine Finset.sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  refine Finset.sum_nonneg fun L _ ↦ Finset.sum_nonneg fun T _ ↦ ?_
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ sq_nonneg (x i))
    (Finset.prod_nonneg fun j _ ↦ hx j)

end Remainder

end Papers.arxiv_2606_11100
