module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Augusto Ferrante, "On the Positivity of a Class of Cauchy-Like Matrices",
arXiv:2606.11100 (v1), https://arxiv.org/abs/2606.11100. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Preliminaries, Rational Function Uniqueness, and Reciprocal Congruence Reduction

This module formalizes Sections 1 and 2 of Augusto Ferrante's
*On the Positivity of a Class of Cauchy-Like Matrices* (`arXiv:2606.11100v1`):

1. Elementary symmetric polynomials on finite node families and leave-one-out subfamilies
   (`Papers.arxiv_2606_11100.esymmNodes`, `Papers.arxiv_2606_11100.esymmNodesExcept`), the weights
   `r_i(k, l)` (`Papers.arxiv_2606_11100.cauchyLikeWeight`), the Cauchy-like matrix `C`
   (`Papers.arxiv_2606_11100.cauchyLike`), and the auxiliary reciprocal matrices `A_n^{(p,q)}(x)`
   (`Papers.arxiv_2606_11100.cauchyLikeAuxA`) and `B_n^{(r)}(x)`
   (`Papers.arxiv_2606_11100.cauchyLikeAuxB`).
2. Strict positive definiteness of the Cauchy matrix `(1 / (λ_i + λ_j))`
   (`Papers.arxiv_2606_11100.cauchy`, `Papers.arxiv_2606_11100.cauchy_posDef`).
3. Uniqueness of strictly proper rational functions with only simple poles at `-λ_i` from their
   values at `λ_1, …, λ_n`
   (`Papers.arxiv_2606_11100.eq_of_isStrictlyProper_of_denom_dvd_of_eval_eq`).
4. Reciprocal transformation `x_i = 1 / λ_i` and the symmetric diagonal congruence reduction
   `C = X D_{l-1}⁻¹ A_n^{(k-1,l-1)}(x) D_{l-1}⁻¹ X`
   (`Papers.arxiv_2606_11100.cauchyLike_eq_congruence`,
   `Papers.arxiv_2606_11100.cauchyLike_posSemidef_iff`).

## Main declarations

* `Papers.arxiv_2606_11100.esymmNodes`, `Papers.arxiv_2606_11100.esymmNodesExcept`
* `Papers.arxiv_2606_11100.cauchyLikeWeight`, `Papers.arxiv_2606_11100.cauchyLike`
* `Papers.arxiv_2606_11100.cauchyLikeAuxA`, `Papers.arxiv_2606_11100.cauchyLikeAuxB`
* `Papers.arxiv_2606_11100.cauchy`, `Papers.arxiv_2606_11100.cauchy_posDef`
* `Papers.arxiv_2606_11100.IsStrictlyProper`,
  `Papers.arxiv_2606_11100.eq_of_isStrictlyProper_of_denom_dvd_of_eval_eq`
* `Papers.arxiv_2606_11100.esymmNodesExcept_inv`, `Papers.arxiv_2606_11100.cauchyLikeWeight_eq_div`
* `Papers.arxiv_2606_11100.cauchyLike_eq_congruence`,
  `Papers.arxiv_2606_11100.cauchyLike_posSemidef_iff`

## Source correspondence

* `Cauchy-like-matrices.tex` (`arXiv:2606.11100v1`):
  - Section 1 (Eqs. (1.2)–(1.3)): `Papers.arxiv_2606_11100.esymmNodes`,
    `Papers.arxiv_2606_11100.esymmNodesExcept`, `Papers.arxiv_2606_11100.cauchyLikeWeight`,
    `Papers.arxiv_2606_11100.cauchyLike`
  - Section 2.1: `Papers.arxiv_2606_11100.cauchy`, `Papers.arxiv_2606_11100.cauchy_posDef`
  - Section 2.2 (Lemma 2.1):
    `Papers.arxiv_2606_11100.eq_of_isStrictlyProper_of_denom_dvd_of_eval_eq`
  - Section 2.3 (reciprocal reformulation): `Papers.arxiv_2606_11100.esymmNodesExcept_inv`,
    `Papers.arxiv_2606_11100.cauchyLikeWeight_eq_div`, `Papers.arxiv_2606_11100.cauchyLikeAuxA`,
    `Papers.arxiv_2606_11100.cauchyLike_eq_congruence`,
    `Papers.arxiv_2606_11100.cauchyLike_posSemidef_iff`
  - Section 3.1: `Papers.arxiv_2606_11100.cauchyLikeAuxB`,
    `Papers.arxiv_2606_11100.cauchyLikeAuxA_last_eq_congruence`
-/

@[expose] public section

namespace Papers.arxiv_2606_11100

/-! ### 1. Elementary symmetric polynomials and Cauchy-like matrices -/

section SymmetricDefs

open Matrix

variable {ι R : Type*}

/-- Elementary symmetric polynomial of degree `m` evaluated at the node family `x : ι → R`. -/
noncomputable def esymmNodes [Fintype ι] [CommSemiring R] (x : ι → R) (m : ℕ) : R :=
  (Finset.univ.val.map x).esymm m

/-- Definitional equation for `esymmNodes`. -/
theorem esymmNodes_def [Fintype ι] [CommSemiring R] (x : ι → R) (m : ℕ) :
    esymmNodes x m = (Finset.univ.val.map x).esymm m :=
  rfl

/-- Subset-sum expansion of `esymmNodes`. -/
theorem esymmNodes_eq_sum_powersetCard [Fintype ι] [CommSemiring R] (x : ι → R) (m : ℕ) :
    esymmNodes x m = ((Finset.univ : Finset ι).powersetCard m).sum fun t ↦ t.prod x := by
  rw [esymmNodes_def, Finset.esymm_map_val]

/-- Evaluation of `MvPolynomial.esymm` matches `esymmNodes`. -/
theorem esymmNodes_eq_aeval_esymm [Fintype ι] [CommSemiring R] (x : ι → R) (m : ℕ) :
    esymmNodes x m = MvPolynomial.aeval x (MvPolynomial.esymm ι R m) := by
  rw [esymmNodes_def, MvPolynomial.aeval_esymm_eq_multiset_esymm]

@[simp, grind =]
theorem esymmNodes_zero [Fintype ι] [CommSemiring R] (x : ι → R) : esymmNodes x 0 = 1 := by
  simp [esymmNodes_def]

/-- When `m` exceeds the number of nodes, `esymmNodes x m = 0`. -/
theorem esymmNodes_eq_zero_of_lt [Fintype ι] [CommSemiring R] (x : ι → R)
    {m : ℕ} (hm : Fintype.card ι < m) : esymmNodes x m = 0 := by
  rw [esymmNodes_def, Multiset.esymm_of_card_lt]
  simpa using hm

/-- Top-degree elementary symmetric polynomial equals the product of all nodes. -/
theorem esymmNodes_card [Fintype ι] [CommSemiring R] (x : ι → R) :
    esymmNodes x (Fintype.card ι) = ∏ i : ι, x i := by
  rw [esymmNodes_eq_sum_powersetCard, ← Finset.card_univ, Finset.powersetCard_self,
    Finset.sum_singleton]

/-- Positivity of `esymmNodes` when all nodes are positive and `m ≤ |ι|`. -/
theorem esymmNodes_pos [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {m : ℕ} (hm : m ≤ Fintype.card ι) : 0 < esymmNodes x m := by
  rw [esymmNodes_eq_sum_powersetCard]
  have hle : m ≤ (Finset.univ : Finset ι).card := by simpa using hm
  obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq hle
  refine Finset.sum_pos' (fun t _ ↦ Finset.prod_nonneg fun i _ ↦ (hx i).le)
    ⟨s, Finset.mem_powersetCard.mpr hs, Finset.prod_pos fun i _ ↦ hx i⟩

/-- Nonnegativity of `esymmNodes` when all nodes are nonnegative. -/
theorem esymmNodes_nonneg [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (m : ℕ) :
    0 ≤ esymmNodes x m := by
  rw [esymmNodes_eq_sum_powersetCard]
  exact Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun i _ ↦ hx i

/-- Leave-one-out elementary symmetric polynomial `e_m^{(i)}(x)` of degree `m` in the nodes
`{x_j : j ≠ i}`. -/
noncomputable def esymmNodesExcept [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (i : ι) (m : ℕ) : R :=
  ((Finset.univ.erase i).val.map x).esymm m

/-- Definitional equation for `esymmNodesExcept`. -/
theorem esymmNodesExcept_def [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (i : ι) (m : ℕ) :
    esymmNodesExcept x i m = ((Finset.univ.erase i).val.map x).esymm m :=
  rfl

/-- Subset-sum expansion of `esymmNodesExcept`. -/
theorem esymmNodesExcept_eq_sum_powersetCard [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (i : ι) (m : ℕ) :
    esymmNodesExcept x i m =
      ((Finset.univ.erase i).powersetCard m).sum fun t ↦ t.prod x := by
  rw [esymmNodesExcept_def, Finset.esymm_map_val]

@[simp, grind =]
theorem esymmNodesExcept_zero [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (i : ι) : esymmNodesExcept x i 0 = 1 := by
  simp [esymmNodesExcept_def]

/-- When `m ≥ |ι|`, the leave-one-out elementary symmetric polynomial vanishes. -/
theorem esymmNodesExcept_eq_zero_of_le [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (i : ι) {m : ℕ} (hm : Fintype.card ι ≤ m) :
    esymmNodesExcept x i m = 0 := by
  rw [esymmNodesExcept_def, Multiset.esymm_of_card_lt]
  have hcard : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  simpa [hcard] using (by omega : Fintype.card ι - 1 < m)

/-- Positivity of `esymmNodesExcept` when all nodes are positive and `m < |ι|`. -/
theorem esymmNodesExcept_pos [Fintype ι] [DecidableEq ι] {x : ι → ℝ} (hx : ∀ j, 0 < x j)
    (i : ι) {m : ℕ} (hm : m < Fintype.card ι) : 0 < esymmNodesExcept x i m := by
  rw [esymmNodesExcept_eq_sum_powersetCard]
  have hcard : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq (by omega : m ≤ (Finset.univ.erase i).card)
  refine Finset.sum_pos' (fun t _ ↦ Finset.prod_nonneg fun j _ ↦ (hx j).le)
    ⟨s, Finset.mem_powersetCard.mpr hs, Finset.prod_pos fun j _ ↦ hx j⟩

/-- Nonnegativity of `esymmNodesExcept` when all nodes are nonnegative. -/
theorem esymmNodesExcept_nonneg [Fintype ι] [DecidableEq ι] {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j)
    (i : ι) (m : ℕ) : 0 ≤ esymmNodesExcept x i m := by
  rw [esymmNodesExcept_eq_sum_powersetCard]
  exact Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun j _ ↦ hx j

/-- Pascal-style recursion relating `esymmNodes` to `esymmNodesExcept`:
`e_{m+1}(x) = e_{m+1}^{(i)}(x) + x_i e_m^{(i)}(x)`. -/
theorem esymmNodes_succ_eq_except [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (i : ι) (m : ℕ) :
    esymmNodes x (m + 1) = esymmNodesExcept x i (m + 1) + x i * esymmNodesExcept x i m := by
  have hins : (Finset.univ : Finset ι).val = i ::ₘ (Finset.univ.erase i).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase i _),
      Finset.insert_erase (Finset.mem_univ i)]
  rw [esymmNodes_def, hins, Multiset.map_cons, Multiset.esymm_cons, esymmNodesExcept_def,
    esymmNodesExcept_def]

/-- The ratio weight `r_i(k, l) = σ_{n-k}^{(i)} / σ_{n-l}^{(i)}`. -/
noncomputable def cauchyLikeWeight [Fintype ι] [DecidableEq ι] [Field R]
    (lam : ι → R) (k l : ℕ) (i : ι) : R :=
  esymmNodesExcept lam i (Fintype.card ι - k) / esymmNodesExcept lam i (Fintype.card ι - l)

/-- Definitional equation for `cauchyLikeWeight`. -/
theorem cauchyLikeWeight_def [Fintype ι] [DecidableEq ι] [Field R]
    (lam : ι → R) (k l : ℕ) (i : ι) :
    cauchyLikeWeight lam k l i =
      esymmNodesExcept lam i (Fintype.card ι - k) /
        esymmNodesExcept lam i (Fintype.card ι - l) :=
  rfl

/-- Positivity of `r_i(k, l)` for positive nodes and `1 ≤ k, l ≤ |ι|`. -/
theorem cauchyLikeWeight_pos [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} (hpos : ∀ j, 0 < lam j)
    {k l : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card ι) (hl1 : 1 ≤ l)
    (hl2 : l ≤ Fintype.card ι) (i : ι) :
    0 < cauchyLikeWeight lam k l i := by
  rw [cauchyLikeWeight_def]
  exact div_pos
    (esymmNodesExcept_pos hpos i (by omega))
    (esymmNodesExcept_pos hpos i (by omega))

/-- The Cauchy-like matrix `C` with entries `(r_i(k, l) + r_j(k, l)) / (λ_i + λ_j)`. -/
noncomputable def cauchyLike [Fintype ι] [DecidableEq ι] [Field R]
    (lam : ι → R) (k l : ℕ) : Matrix ι ι R :=
  Matrix.of fun i j ↦ (cauchyLikeWeight lam k l i + cauchyLikeWeight lam k l j) / (lam i + lam j)

/-- Definitional equation for `cauchyLike`. -/
theorem cauchyLike_def [Fintype ι] [DecidableEq ι] [Field R] (lam : ι → R) (k l : ℕ) :
    cauchyLike lam k l = Matrix.of fun i j ↦
      (cauchyLikeWeight lam k l i + cauchyLikeWeight lam k l j) / (lam i + lam j) :=
  rfl

/-- Entrywise evaluation of `cauchyLike`. -/
@[simp, grind =]
theorem cauchyLike_apply [Fintype ι] [DecidableEq ι] [Field R]
    (lam : ι → R) (k l : ℕ) (i j : ι) :
    cauchyLike lam k l i j =
      (cauchyLikeWeight lam k l i + cauchyLikeWeight lam k l j) / (lam i + lam j) :=
  rfl

/-- The auxiliary matrix `A_n^{(p,q)}(x)` with `(i, j)` entry
`(e_p^{(i)}(x) e_q^{(j)}(x) + e_p^{(j)}(x) e_q^{(i)}(x)) / (x_i + x_j)`. -/
noncomputable def cauchyLikeAuxA [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) (p q : ℕ) : Matrix ι ι R :=
  Matrix.of fun i j ↦
    (esymmNodesExcept x i p * esymmNodesExcept x j q +
      esymmNodesExcept x j p * esymmNodesExcept x i q) / (x i + x j)

/-- Definitional equation for `cauchyLikeAuxA`. -/
theorem cauchyLikeAuxA_def [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) (p q : ℕ) :
    cauchyLikeAuxA x p q = Matrix.of fun i j ↦
      (esymmNodesExcept x i p * esymmNodesExcept x j q +
        esymmNodesExcept x j p * esymmNodesExcept x i q) / (x i + x j) :=
  rfl

/-- Entrywise evaluation of `cauchyLikeAuxA`. -/
@[simp, grind =]
theorem cauchyLikeAuxA_apply [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) (p q : ℕ) (i j : ι) :
    cauchyLikeAuxA x p q i j =
      (esymmNodesExcept x i p * esymmNodesExcept x j q +
        esymmNodesExcept x j p * esymmNodesExcept x i q) / (x i + x j) :=
  rfl

/-- Index symmetry `A_n^{(p,q)}(x) = A_n^{(q,p)}(x)`. -/
theorem cauchyLikeAuxA_comm [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) (p q : ℕ) :
    cauchyLikeAuxA x p q = cauchyLikeAuxA x q p := by
  ext i j
  simp only [cauchyLikeAuxA_apply]
  ring

/-- Matrix symmetry of `cauchyLikeAuxA x p q`. -/
theorem cauchyLikeAuxA_isSymm [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) (p q : ℕ) :
    (cauchyLikeAuxA x p q).IsSymm := by
  ext i j
  simp only [transpose_apply, cauchyLikeAuxA_apply]
  rw [add_comm (esymmNodesExcept x j p * esymmNodesExcept x i q), add_comm (x j)]

/-- Over `ℝ`, `cauchyLikeAuxA x p q` is Hermitian. -/
theorem cauchyLikeAuxA_isHermitian [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (p q : ℕ) :
    (cauchyLikeAuxA x p q).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact cauchyLikeAuxA_isSymm x p q

/-- Vanishing of `cauchyLikeAuxA x p q` when `p ≥ |ι|` or `q ≥ |ι|`. -/
theorem cauchyLikeAuxA_eq_zero_of_le [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) {p q : ℕ} (hpq : Fintype.card ι ≤ p ∨ Fintype.card ι ≤ q) :
    cauchyLikeAuxA x p q = 0 := by
  ext i j
  simp only [cauchyLikeAuxA_apply, Matrix.zero_apply]
  rcases hpq with hp | hq
  · simp [esymmNodesExcept_eq_zero_of_le x i hp, esymmNodesExcept_eq_zero_of_le x j hp]
  · simp [esymmNodesExcept_eq_zero_of_le x i hq, esymmNodesExcept_eq_zero_of_le x j hq]

/-- The auxiliary matrix `B_n^{(r)}(x)` with `(i, j)` entry
`(x_i e_r^{(i)}(x) + x_j e_r^{(j)}(x)) / (x_i + x_j)`. -/
noncomputable def cauchyLikeAuxB [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) (r : ℕ) : Matrix ι ι R :=
  Matrix.of fun i j ↦
    (x i * esymmNodesExcept x i r + x j * esymmNodesExcept x j r) / (x i + x j)

/-- Definitional equation for `cauchyLikeAuxB`. -/
theorem cauchyLikeAuxB_def [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) (r : ℕ) :
    cauchyLikeAuxB x r = Matrix.of fun i j ↦
      (x i * esymmNodesExcept x i r + x j * esymmNodesExcept x j r) / (x i + x j) :=
  rfl

/-- Entrywise evaluation of `cauchyLikeAuxB`. -/
@[simp, grind =]
theorem cauchyLikeAuxB_apply [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) (r : ℕ) (i j : ι) :
    cauchyLikeAuxB x r i j =
      (x i * esymmNodesExcept x i r + x j * esymmNodesExcept x j r) / (x i + x j) :=
  rfl

end SymmetricDefs

/-! ### 1b. Cauchy matrix and positive definiteness (Section 2.1) -/

section CauchyMatrix

open Matrix

/-- The Cauchy matrix with `(i, j)` entry `(x i + y j)⁻¹`. -/
def cauchy {m n R : Type*} [Add R] [Inv R] (x : m → R) (y : n → R) : Matrix m n R :=
  Matrix.of fun i j ↦ (x i + y j)⁻¹

/-- Definitional equation for `cauchy`. -/
theorem cauchy_def {m n R : Type*} [Add R] [Inv R] (x : m → R) (y : n → R) :
    cauchy x y = Matrix.of fun i j ↦ (x i + y j)⁻¹ :=
  rfl

/-- Entrywise evaluation of `cauchy`. -/
@[simp, grind =]
theorem cauchy_apply {m n R : Type*} [Add R] [Inv R] (x : m → R) (y : n → R) (i : m) (j : n) :
    cauchy x y i j = (x i + y j)⁻¹ :=
  rfl

/-- Symmetry of the square Cauchy matrix `cauchy x x`. -/
theorem cauchy_isSymm {m R : Type*} [AddCommMagma R] [Inv R] (x : m → R) :
    (cauchy x x).IsSymm := by
  ext i j
  simp only [transpose_apply, cauchy_apply, add_comm]

/-- Hermitian property of the real square Cauchy matrix `cauchy x x`. -/
theorem cauchy_isHermitian {m : Type*} (x : m → ℝ) :
    (cauchy x x).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact cauchy_isSymm x

/-- Positive definiteness of the real Cauchy matrix `((x i + x j)⁻¹)` for positive pairwise
distinct nodes `x : Fin n → ℝ`. -/
theorem cauchy_posDef :
    ∀ {n : ℕ} {x : Fin n → ℝ}, (∀ i, 0 < x i) → Function.Injective x →
      (cauchy x x).PosDef := by
  intro n
  induction n with
  | zero =>
    intro x _ _
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨cauchy_isHermitian x, fun v hv ↦ absurd (Subsingleton.elim v 0) hv⟩
  | succ m ih =>
    intro x hx_pos hx_inj
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨cauchy_isHermitian x, fun v hv ↦ ?_⟩
    let y : Fin m → ℝ := fun i ↦ x i.succ
    have hy_pos : ∀ i, 0 < y i := fun i ↦ hx_pos i.succ
    have hy_inj : Function.Injective y := hx_inj.comp (Fin.succ_injective m)
    have hK_pd : (cauchy y y).PosDef := ih hy_pos hy_inj
    let c : ℝ := v 0
    let u : Fin m → ℝ := fun i ↦ v i.succ
    let w : Fin m → ℝ := fun i ↦ ((y i - x 0) / (y i + x 0)) * u i
    let s : ℝ := c + ∑ i : Fin m, (2 * x 0 / (y i + x 0)) * u i
    have hx0_pos : 0 < x 0 := hx_pos 0
    have hquad :
        star v ⬝ᵥ cauchy x x *ᵥ v =
          (1 / (2 * x 0)) * s ^ 2 + star w ⬝ᵥ cauchy y y *ᵥ w := by
      have hterm_id (i j : Fin m) :
          u i * ((y i + y j)⁻¹ * u j) =
            (1 / (2 * x 0)) *
                (((2 * x 0 / (y i + x 0)) * u i) * ((2 * x 0 / (y j + x 0)) * u j)) +
              w i * ((y i + y j)⁻¹ * w j) := by
        have hx0 : x 0 ≠ 0 := hx0_pos.ne'
        have hix : y i + x 0 ≠ 0 := (add_pos (hy_pos i) hx0_pos).ne'
        have hjx : y j + x 0 ≠ 0 := (add_pos (hy_pos j) hx0_pos).ne'
        have hij : y i + y j ≠ 0 := (add_pos (hy_pos i) (hy_pos j)).ne'
        dsimp only [w]
        field_simp
        ring
      have hLHS :
          star v ⬝ᵥ cauchy x x *ᵥ v =
            c * ((x 0 + x 0)⁻¹ * c) +
              (∑ j : Fin m, c * ((x 0 + y j)⁻¹ * u j)) +
              (∑ i : Fin m, u i * ((y i + x 0)⁻¹ * c)) +
              ∑ i : Fin m, ∑ j : Fin m, u i * ((y i + y j)⁻¹ * u j) := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_succ,
          cauchy_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        dsimp only [c, u, y]
        ring
      have hRHS_sq :
          (1 / (2 * x 0)) * s ^ 2 =
            c * ((x 0 + x 0)⁻¹ * c) +
              (∑ j : Fin m, c * ((x 0 + y j)⁻¹ * u j)) +
              (∑ i : Fin m, u i * ((y i + x 0)⁻¹ * c)) +
              ∑ i : Fin m, ∑ j : Fin m,
                (1 / (2 * x 0)) *
                  (((2 * x 0 / (y i + x 0)) * u i) * ((2 * x 0 / (y j + x 0)) * u j)) := by
        have hs_sq :
            s ^ 2 = c ^ 2 + 2 * c * (∑ i : Fin m, (2 * x 0 / (y i + x 0)) * u i) +
              ∑ i : Fin m, ∑ j : Fin m,
                ((2 * x 0 / (y i + x 0)) * u i) * ((2 * x 0 / (y j + x 0)) * u j) := by
          dsimp only [s]
          rw [add_sq]
          congr 1
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        have hdouble :
            (1 / (2 * x 0)) *
                ∑ i : Fin m, ∑ j : Fin m,
                  ((2 * x 0 / (y i + x 0)) * u i) * ((2 * x 0 / (y j + x 0)) * u j) =
              ∑ i : Fin m, ∑ j : Fin m,
                (1 / (2 * x 0)) *
                  (((2 * x 0 / (y i + x 0)) * u i) * ((2 * x 0 / (y j + x 0)) * u j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        have hc2 : (1 / (2 * x 0)) * c ^ 2 = c * ((x 0 + x 0)⁻¹ * c) := by
          have hx0 : x 0 ≠ 0 := hx0_pos.ne'
          have hx02 : x 0 + x 0 ≠ 0 := (add_pos hx0_pos hx0_pos).ne'
          field_simp
          ring
        have hlin :
            (1 / (2 * x 0)) * (2 * c * ∑ i : Fin m, (2 * x 0 / (y i + x 0)) * u i) =
              (∑ j : Fin m, c * ((x 0 + y j)⁻¹ * u j)) +
                (∑ i : Fin m, u i * ((y i + x 0)⁻¹ * c)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hx0 : x 0 ≠ 0 := hx0_pos.ne'
          have hix : y i + x 0 ≠ 0 := (add_pos (hy_pos i) hx0_pos).ne'
          have hxi : x 0 + y i ≠ 0 := (add_pos hx0_pos (hy_pos i)).ne'
          field_simp
          ring
        rw [hs_sq, mul_add, mul_add, hdouble, hc2, hlin]
        ring
      have hRHS_w :
          star w ⬝ᵥ cauchy y y *ᵥ w =
            ∑ i : Fin m, ∑ j : Fin m, w i * ((y i + y j)⁻¹ * w j) := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, cauchy_apply, Finset.mul_sum]
      have hsum_eq :
          (∑ i : Fin m, ∑ j : Fin m, u i * ((y i + y j)⁻¹ * u j)) =
            (∑ i : Fin m, ∑ j : Fin m,
                (1 / (2 * x 0)) *
                  (((2 * x 0 / (y i + x 0)) * u i) * ((2 * x 0 / (y j + x 0)) * u j))) +
              ∑ i : Fin m, ∑ j : Fin m, w i * ((y i + y j)⁻¹ * w j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ hterm_id i j
      rw [hLHS, hRHS_sq, hRHS_w, hsum_eq]
      ring
    rw [hquad]
    have hfirst_nonneg : 0 ≤ (1 / (2 * x 0)) * s ^ 2 :=
      mul_nonneg (one_div_nonneg.mpr (mul_pos two_pos hx0_pos).le) (sq_nonneg s)
    by_cases hu : u = 0
    · have hc_ne : c ≠ 0 := by
        intro hc0
        apply hv
        ext a
        refine Fin.cases hc0 (fun i ↦ congrFun hu i) a
      have hw0 : w = 0 := by ext i; simp [w, hu]
      have hs_eq : s = c := by simp [s, hu]
      rw [hw0, hs_eq]
      simp only [dotProduct, Pi.star_apply, Pi.zero_apply, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      exact mul_pos (one_div_pos.mpr (mul_pos two_pos hx0_pos)) (sq_pos_of_ne_zero hc_ne)
    · have hw_ne : w ≠ 0 := by
        intro hw0
        apply hu
        ext i
        have hwi := congrFun hw0 i
        simp only [w, Pi.zero_apply, mul_eq_zero] at hwi
        have hne : (y i - x 0) / (y i + x 0) ≠ 0 := by
          refine div_ne_zero (sub_ne_zero.mpr ?_) (add_pos (hy_pos i) hx0_pos).ne'
          exact fun h ↦ Fin.succ_ne_zero i (hx_inj h)
        exact hwi.resolve_left hne
      have hsecond_pos : 0 < star w ⬝ᵥ cauchy y y *ᵥ w :=
        hK_pd.dotProduct_mulVec_pos hw_ne
      exact add_pos_of_nonneg_of_pos hfirst_nonneg hsecond_pos

end CauchyMatrix

/-! ### 2. Rational function uniqueness from reflected evaluations (Lemma 2.1) -/

section RationalUniqueness

open Polynomial

/-- A rational function `g : RatFunc K` is strictly proper if it is zero or has strictly negative
degree (`deg(num) < deg(denom)`). -/
def IsStrictlyProper {K : Type*} [Field K] (g : RatFunc K) : Prop :=
  g = 0 ∨ g.intDegree < 0

/-- The zero rational function is strictly proper. -/
@[simp]
theorem isStrictlyProper_zero {K : Type*} [Field K] :
    IsStrictlyProper (0 : RatFunc K) :=
  Or.inl rfl

/-- Integer degree of a quotient of nonzero rational functions. -/
theorem ratFunc_intDegree_div {K : Type*} [Field K] {p q : RatFunc K}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p / q).intDegree = p.intDegree - q.intDegree := by
  have h := congrArg RatFunc.intDegree (div_mul_cancel₀ p hq)
  rw [RatFunc.intDegree_mul (div_ne_zero hp hq) hq] at h
  omega

/-- The sum of two strictly proper rational functions is strictly proper. -/
theorem isStrictlyProper_add {K : Type*} [Field K] {g₁ g₂ : RatFunc K}
    (h₁ : IsStrictlyProper g₁) (h₂ : IsStrictlyProper g₂) :
    IsStrictlyProper (g₁ + g₂) := by
  rcases h₁ with rfl | h₁
  · simpa using h₂
  · rcases h₂ with rfl | h₂
    · rw [add_zero]
      exact Or.inr h₁
    · by_cases hsum : g₁ + g₂ = 0
      · exact Or.inl hsum
      · refine Or.inr ?_
        have h1 : g₁.num.natDegree < g₁.denom.natDegree := by
          rw [RatFunc.intDegree] at h₁
          omega
        have h2 : g₂.num.natDegree < g₂.denom.natDegree := by
          rw [RatFunc.intDegree] at h₂
          omega
        set P : Polynomial K := g₁.num * g₂.denom + g₁.denom * g₂.num
        set Q : Polynomial K := g₁.denom * g₂.denom
        have hQ_ne : Q ≠ 0 := mul_ne_zero g₁.denom_ne_zero g₂.denom_ne_zero
        have heq : g₁ + g₂ =
            algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) Q := by
          nth_rw 1 [← RatFunc.num_div_denom g₁, ← RatFunc.num_div_denom g₂]
          rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero g₁.denom_ne_zero)
            (RatFunc.algebraMap_ne_zero g₂.denom_ne_zero)]
          simp only [P, Q, map_add, map_mul]
        have hP_ne : P ≠ 0 := by
          intro hP0
          apply hsum
          rw [heq, hP0, map_zero, zero_div]
        have hQ_deg : Q.natDegree = g₁.denom.natDegree + g₂.denom.natDegree :=
          Polynomial.natDegree_mul g₁.denom_ne_zero g₂.denom_ne_zero
        have hP_deg : P.natDegree < Q.natDegree := by
          have hle1 : (g₁.num * g₂.denom).natDegree ≤ g₁.num.natDegree + g₂.denom.natDegree :=
            Polynomial.natDegree_mul_le
          have hle2 : (g₁.denom * g₂.num).natDegree ≤ g₁.denom.natDegree + g₂.num.natDegree :=
            Polynomial.natDegree_mul_le
          have hle : P.natDegree ≤
              max (g₁.num * g₂.denom).natDegree (g₁.denom * g₂.num).natDegree :=
            Polynomial.natDegree_add_le _ _
          omega
        rw [heq, ratFunc_intDegree_div (RatFunc.algebraMap_ne_zero hP_ne)
          (RatFunc.algebraMap_ne_zero hQ_ne),
          RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
        omega

/-- A finite sum of strictly proper rational functions is strictly proper. -/
theorem isStrictlyProper_sum {ι K : Type*} [Field K] (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, IsStrictlyProper (f i)) :
    IsStrictlyProper (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isStrictlyProper_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A strictly proper real rational function whose denominator divides `P(s) = ∏ k, (s + λ_k)`
(having at most simple poles at `-λ_i` and no other poles) is uniquely determined by its values
at the `n` distinct positive nodes `λ_1, …, λ_n`. -/
theorem eq_of_isStrictlyProper_of_denom_dvd_of_eval_eq {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i : Fin n, 0 < lam i) (hlam_inj : Function.Injective lam)
    {g₁ g₂ : RatFunc ℝ}
    (hg₁_prop : IsStrictlyProper g₁) (hg₂_prop : IsStrictlyProper g₂)
    (hg₁_dvd : g₁.denom ∣ ∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k)))
    (hg₂_dvd : g₂.denom ∣ ∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k)))
    (heval : ∀ i : Fin n, g₁.eval (RingHom.id ℝ) (lam i) = g₂.eval (RingHom.id ℝ) (lam i)) :
    g₁ = g₂ := by
  let P : ℝ[X] := ∏ k : Fin n, (Polynomial.X + Polynomial.C (lam k))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod _ _ fun k _ ↦ (Polynomial.monic_X_add_C (lam k)).ne_zero]
    simp
  have extract_num (g : RatFunc ℝ) (hg_prop : IsStrictlyProper g) (hg_dvd : g.denom ∣ P) :
      ∃ Q : ℝ[X], Q.degree < n ∧
        g = algebraMap ℝ[X] (RatFunc ℝ) Q / algebraMap ℝ[X] (RatFunc ℝ) P ∧
        ∀ i : Fin n, g.eval (RingHom.id ℝ) (lam i) = Q.eval (lam i) / P.eval (lam i) := by
    obtain ⟨d, hd⟩ := hg_dvd
    have hd_ne : d ≠ 0 := fun hd0 ↦ hP_ne (by rw [hd, hd0, mul_zero])
    refine ⟨g.num * d, ?_, ?_, fun i ↦ ?_⟩
    · rcases hg_prop with rfl | hdeg
      · simp
      · have hg_ne : g ≠ 0 := fun hg0 ↦ by simp [hg0] at hdeg
        have hnat : g.num.natDegree < g.denom.natDegree := by
          rw [RatFunc.intDegree] at hdeg
          omega
        have hmul_ne : g.num * d ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hg_ne) hd_ne
        rw [Polynomial.degree_eq_natDegree hmul_ne, Polynomial.natDegree_mul
          (RatFunc.num_ne_zero hg_ne) hd_ne]
        have hPnat : g.denom.natDegree + d.natDegree = n := by
          rw [← Polynomial.natDegree_mul g.denom_ne_zero hd_ne, ← hd, hP_deg]
        exact_mod_cast (by omega : g.num.natDegree + d.natDegree < n)
    · have hd_alg_ne : algebraMap ℝ[X] (RatFunc ℝ) d ≠ 0 := RatFunc.algebraMap_ne_zero hd_ne
      nth_rw 1 [← RatFunc.num_div_denom g, hd, map_mul, map_mul]
      rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero g.denom_ne_zero)
        (mul_ne_zero (RatFunc.algebraMap_ne_zero g.denom_ne_zero) hd_alg_ne)]
      ring
    · have hPeval_ne : P.eval (lam i) ≠ 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (add_pos (hlam_pos i) (hlam_pos k)).ne'
      have hdeval_ne : d.eval (lam i) ≠ 0 := by
        intro hd0
        apply hPeval_ne
        rw [hd, Polynomial.eval_mul, hd0, mul_zero]
      rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, hd, Polynomial.eval_mul,
        Polynomial.eval_mul, mul_div_mul_right _ _ hdeval_ne]
  obtain ⟨Q₁, hQ₁_deg, hQ₁_eq, hQ₁_eval⟩ := extract_num g₁ hg₁_prop hg₁_dvd
  obtain ⟨Q₂, hQ₂_deg, hQ₂_eq, hQ₂_eval⟩ := extract_num g₂ hg₂_prop hg₂_dvd
  have hQ_sub_zero : Q₁ - Q₂ = 0 := by
    by_contra hne
    have hsub_deg : (Q₁ - Q₂).natDegree < n := by
      have hdeg_lt : (Q₁ - Q₂).degree < (n : WithBot ℕ) :=
        lt_of_le_of_lt (Polynomial.degree_sub_le Q₁ Q₂) (max_lt hQ₁_deg hQ₂_deg)
      rw [Polynomial.degree_eq_natDegree hne] at hdeg_lt
      exact_mod_cast hdeg_lt
    have hroots : Finset.univ.image lam ⊆ (Q₁ - Q₂).roots.toFinset := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, sub_eq_zero]
      have hPeval_pos : 0 < P.eval (lam i) := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_pos fun k _ ↦ add_pos (hlam_pos i) (hlam_pos k)
      have hev := heval i
      rw [hQ₁_eval i, hQ₂_eval i] at hev
      exact div_left_inj₀ hPeval_pos.ne' |>.mp hev
    have hcard_le : n ≤ (Q₁ - Q₂).natDegree := by
      calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
        _ = (Finset.univ.image lam).card := (Finset.card_image_of_injective _ hlam_inj).symm
        _ ≤ (Q₁ - Q₂).roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ (Q₁ - Q₂).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Q₁ - Q₂).natDegree := Polynomial.card_roots' _
    omega
  have hQ_eq : Q₁ = Q₂ := sub_eq_zero.mp hQ_sub_zero
  rw [hQ₁_eq, hQ₂_eq, hQ_eq]

end RationalUniqueness

/-! ### 3. Reciprocal transformation and congruence reduction (Section 2.3 & 3.1) -/

section Reformulation

open Matrix

/-- Reciprocal node family `x_i = λ_i⁻¹`. -/
def recipNodes {ι R : Type*} [Inv R] (lam : ι → R) : ι → R :=
  fun i ↦ (lam i)⁻¹

/-- Definitional equation for `recipNodes`. -/
theorem recipNodes_def {ι R : Type*} [Inv R] (lam : ι → R) :
    recipNodes lam = fun i ↦ (lam i)⁻¹ :=
  rfl

@[simp, grind =]
theorem recipNodes_apply {ι R : Type*} [Inv R] (lam : ι → R) (i : ι) :
    recipNodes lam i = (lam i)⁻¹ :=
  rfl

/-- Positivity of reciprocal nodes `x_i = λ_i⁻¹` when `0 < λ_i`. -/
theorem recipNodes_pos {ι : Type*} {lam : ι → ℝ} (hpos : ∀ i, 0 < lam i) (i : ι) :
    0 < recipNodes lam i :=
  inv_pos.mpr (hpos i)

/-- Injectivity of reciprocal nodes `x_i = λ_i⁻¹` when `λ` is injective. -/
theorem recipNodes_injective {ι R : Type*} [DivisionRing R] {lam : ι → R}
    (hinj : Function.Injective lam) : Function.Injective (recipNodes lam) :=
  fun _ _ h ↦ hinj (inv_injective h)

/-- Reciprocal identity for leave-one-out elementary symmetric polynomials:
for `1 ≤ m ≤ n` and nowhere-vanishing `λ`,
`σ_{n-m}^{(i)}(λ) = (∏_{j ≠ i} λ_j) * e_{m-1}^{(i)}(x)` where `x_j = λ_j⁻¹`. -/
theorem esymmNodesExcept_inv {n : ℕ} {K : Type*} [Field K] {lam : Fin n → K}
    (hlam : ∀ j, lam j ≠ 0) (i : Fin n) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n) :
    esymmNodesExcept lam i (n - m) =
      (∏ j ∈ Finset.univ.erase i, lam j) *
        esymmNodesExcept (recipNodes lam) i (m - 1) := by
  rw [esymmNodesExcept_eq_sum_powersetCard, esymmNodesExcept_eq_sum_powersetCard, Finset.mul_sum]
  let U : Finset (Fin n) := Finset.univ.erase i
  have hU_card : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_bij (fun S _ ↦ U \ S) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
    (fun T hT ↦ ?_) (fun S hS ↦ ?_)
  · obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hSU, hU_card, hScard]
    omega
  · have hS₁U := (Finset.mem_powersetCard.mp hS₁).1
    have hS₂U := (Finset.mem_powersetCard.mp hS₂).1
    rw [← Finset.sdiff_sdiff_eq_self hS₁U, ← Finset.sdiff_sdiff_eq_self hS₂U, heq]
  · obtain ⟨hTU, hTcard⟩ := Finset.mem_powersetCard.mp hT
    refine ⟨U \ T, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩,
      Finset.sdiff_sdiff_eq_self hTU⟩
    rw [Finset.card_sdiff_of_subset hTU, hU_card, hTcard]
    omega
  · have hSU : S ⊆ U := (Finset.mem_powersetCard.mp hS).1
    have hsplit : ∏ j ∈ U, lam j = (∏ j ∈ S, lam j) * ∏ j ∈ U \ S, lam j :=
      (Finset.prod_sdiff hSU).symm.trans (mul_comm _ _)
    have hinv_prod : (∏ j ∈ U \ S, lam j) * ∏ j ∈ U \ S, recipNodes lam j = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ mul_inv_cancel₀ (hlam j)
    calc ∏ j ∈ S, lam j
      _ = (∏ j ∈ S, lam j) * ((∏ j ∈ U \ S, lam j) * ∏ j ∈ U \ S, recipNodes lam j) := by
          rw [hinv_prod, mul_one]
      _ = ((∏ j ∈ S, lam j) * ∏ j ∈ U \ S, lam j) * ∏ j ∈ U \ S, recipNodes lam j := by
          ring
      _ = (∏ j ∈ U, lam j) * ∏ j ∈ U \ S, recipNodes lam j := by
          rw [hsplit]

/-- Reciprocal formula for the weight `r_i(k, l)`:
for `1 ≤ k, l ≤ n` and nonzero `λ`,
`r_i(k, l) = e_{k-1}^{(i)}(x) / e_{l-1}^{(i)}(x)` where `x_j = λ_j⁻¹`. -/
theorem cauchyLikeWeight_eq_div {n : ℕ} {K : Type*} [Field K] {lam : Fin n → K}
    (hlam : ∀ j, lam j ≠ 0) (i : Fin n) {k l : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n) (hl1 : 1 ≤ l) (hl2 : l ≤ n) :
    cauchyLikeWeight lam k l i =
      esymmNodesExcept (recipNodes lam) i (k - 1) /
        esymmNodesExcept (recipNodes lam) i (l - 1) := by
  rw [cauchyLikeWeight_def, Fintype.card_fin,
    esymmNodesExcept_inv hlam i hk1 hk2,
    esymmNodesExcept_inv hlam i hl1 hl2]
  have hprod_ne : (∏ j ∈ Finset.univ.erase i, lam j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlam j
  exact mul_div_mul_left _ _ hprod_ne

/-- **Diagonal congruence reduction**: for `1 ≤ k, l ≤ n` and positive `λ`, setting
`x_i = λ_i⁻¹`, `X = diag(x)`, and `D_{l-1} = diag(e_{l-1}^{(1)}(x), …, e_{l-1}^{(n)}(x))`,
the Cauchy-like matrix factors as
`C = (X * D_{l-1}⁻¹) * A_n^{(k-1,l-1)}(x) * (X * D_{l-1}⁻¹)ᵀ`. -/
theorem cauchyLike_eq_congruence {n : ℕ} {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i)
    {k l : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) (hl1 : 1 ≤ l) (hl2 : l ≤ n) :
    let x := recipNodes lam
    let M : Matrix (Fin n) (Fin n) ℝ :=
      diagonal x * diagonal (fun i ↦ (esymmNodesExcept x i (l - 1))⁻¹)
    cauchyLike lam k l = M * cauchyLikeAuxA x (k - 1) (l - 1) * Mᵀ := by
  intro x M
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i ↦ (hpos i).ne'
  have hx_pos : ∀ i, 0 < x i := fun i ↦ recipNodes_pos hpos i
  have he_pos : ∀ i, 0 < esymmNodesExcept x i (l - 1) :=
    fun i ↦ esymmNodesExcept_pos hx_pos i (by rw [Fintype.card_fin]; omega)
  have hMT : Mᵀ = M := by
    simp only [M, diagonal_mul_diagonal, diagonal_transpose]
  ext i j
  rw [hMT]
  dsimp only [M]
  rw [diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [cauchyLike_apply, cauchyLikeWeight_eq_div hlam_ne _ hk1 hk2 hl1 hl2,
    cauchyLikeAuxA_apply]
  have hlam_sum : lam i + lam j = (x i + x j) / (x i * x j) := by
    have hi : lam i = (x i)⁻¹ := by simp [x]
    have hj : lam j = (x j)⁻¹ := by simp [x]
    rw [hi, hj]
    have hxi : x i ≠ 0 := (hx_pos i).ne'
    have hxj : x j ≠ 0 := (hx_pos j).ne'
    field_simp
    ring
  rw [hlam_sum]
  have hei : esymmNodesExcept (recipNodes lam) i (l - 1) ≠ 0 := (he_pos i).ne'
  have hej : esymmNodesExcept (recipNodes lam) j (l - 1) ≠ 0 := (he_pos j).ne'
  have hxi : x i ≠ 0 := (hx_pos i).ne'
  have hxj : x j ≠ 0 := (hx_pos j).ne'
  have hsum_x : x i + x j ≠ 0 := (add_pos (hx_pos i) (hx_pos j)).ne'
  dsimp only [x]
  field_simp

/-- **Congruence equivalence for positive semidefiniteness**: for `1 ≤ k, l ≤ n` and positive `λ`,
`C` is positive semidefinite if and only if `A_n^{(k-1,l-1)}(x)` is positive semidefinite. -/
theorem cauchyLike_posSemidef_iff {n : ℕ} {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i)
    {k l : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) (hl1 : 1 ≤ l) (hl2 : l ≤ n) :
    (cauchyLike lam k l).PosSemidef ↔
      (cauchyLikeAuxA (recipNodes lam) (k - 1) (l - 1)).PosSemidef := by
  let x := recipNodes lam
  let M : Matrix (Fin n) (Fin n) ℝ :=
    diagonal x * diagonal (fun i ↦ (esymmNodesExcept x i (l - 1))⁻¹)
  have hx_pos : ∀ i, 0 < x i := fun i ↦ recipNodes_pos hpos i
  have he_pos : ∀ i, 0 < esymmNodesExcept x i (l - 1) :=
    fun i ↦ esymmNodesExcept_pos hx_pos i (by rw [Fintype.card_fin]; omega)
  have hM_unit : IsUnit M := by
    change IsUnit (diagonal x * diagonal fun i ↦ (esymmNodesExcept x i (l - 1))⁻¹)
    rw [diagonal_mul_diagonal, isUnit_iff_isUnit_det, det_diagonal]
    exact isUnit_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (hx_pos i).ne' (inv_ne_zero (he_pos i).ne')
  have hcongr := cauchyLike_eq_congruence hpos hk1 hk2 hl1 hl2
  dsimp only at hcongr
  rw [hcongr]
  have hstar : star M = Mᵀ := rfl
  have hiff := Matrix.IsUnit.posSemidef_star_right_conjugate_iff hM_unit
    (x := cauchyLikeAuxA x (k - 1) (l - 1))
  rw [hstar] at hiff
  exact hiff

/-- Special congruence formula for `l = n`:
`A_n^{(k-1,n-1)}(x) = e_n(x) • (X⁻¹ * B_n^{(k-1)}(x) * X⁻¹)`. -/
theorem cauchyLikeAuxA_last_eq_congruence {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (k : ℕ) :
    cauchyLikeAuxA x k (n - 1) =
      esymmNodes x n • (diagonal (fun i ↦ (x i)⁻¹) * cauchyLikeAuxB x k *
        diagonal (fun i ↦ (x i)⁻¹)) := by
  have he_prod : esymmNodes x n = ∏ j : Fin n, x j := by
    simpa [Fintype.card_fin] using esymmNodes_card x
  have he_last (j : Fin n) : esymmNodesExcept x j (n - 1) = esymmNodes x n / x j := by
    rw [esymmNodesExcept_eq_sum_powersetCard, he_prod]
    have hcard : (Finset.univ.erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [← hcard, Finset.powersetCard_self, Finset.sum_singleton]
    have hsplit : ∏ k : Fin n, x k = x j * ∏ k ∈ Finset.univ.erase j, x k :=
      (Finset.mul_prod_erase Finset.univ x (Finset.mem_univ j)).symm
    rw [hsplit, mul_div_cancel_left₀ _ (hx j).ne']
  ext i j
  simp only [cauchyLikeAuxA_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
    Matrix.mul_diagonal, cauchyLikeAuxB_apply, he_last]
  have hxi : x i ≠ 0 := (hx i).ne'
  have hxj : x j ≠ 0 := (hx j).ne'
  have hsum : x i + x j ≠ 0 := (add_pos (hx i) (hx j)).ne'
  field_simp

end Reformulation

end Papers.arxiv_2606_11100
