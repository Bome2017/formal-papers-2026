module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun,
   "A Novel Approach to Counterexamples of the Polujan-Pott Conjecture via Set-Partition
   Permutations", arXiv:2609.13968, https://arxiv.org/abs/2609.13968v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun,
"A Novel Approach to Counterexamples of the Polujan-Pott Conjecture via Set-Partition Permutations",
arXiv:2609.13968 (v1), https://arxiv.org/abs/2609.13968v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2609_13968/README.md.
-/

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Operations

/-!
# The Square-Zero Algebra $I_t$ and Its Minimal Dimension Characterization

This module formalizes the algebraic foundation for the counterexamples to the Polujan–Pott
conjecture: the truncated polynomial ring
$R_t = \mathbb{F}_2[u_1, \dots, u_t] / \langle u_1^2, \dots, u_t^2 \rangle$, its maximal
square-zero ideal $I_t = \langle u_1, \dots, u_t \rangle \subset R_t$, the canonical subset
monomial basis $\{e_S : \emptyset \neq S \subseteq [t]\}$, the multiplicative rules and
nilpotency index $t + 1$ of $I_t$, and the minimality characterization showing that any
finite-dimensional commutative square-zero $\mathbb{F}_2$-algebra $R$ with $R^t \neq 0$ satisfies
$\dim_{\mathbb{F}_2}(R) \ge 2^t - 1$ with equality if and only if $R \cong I_t$.

## Main declarations

- `Papers.arxiv_2609_13968.squareIdeal`, `Papers.arxiv_2609_13968.TruncatedPolyRing`,
  `Papers.arxiv_2609_13968.genU`, `Papers.arxiv_2609_13968.maximalSquareZeroIdeal`,
  `Papers.arxiv_2609_13968.SquareZeroIdeal`, `Papers.arxiv_2609_13968.NonemptySubsets`,
  `Papers.arxiv_2609_13968.monomialBasisElem`, `Papers.arxiv_2609_13968.idealBasisElem`:
  the quotient ring $R_t$, its generators $u_i$, the ideal $I_t$, nonempty subset indices, and
  monomial basis elements $e_S$.
- `Papers.arxiv_2609_13968.truncatedPolyRingEquivFun`,
  `Papers.arxiv_2609_13968.truncatedPolyRingBasis`,
  `Papers.arxiv_2609_13968.squareZeroIdealEquivFun`,
  `Papers.arxiv_2609_13968.squareZeroIdealBasis`,
  `Papers.arxiv_2609_13968.finrank_squareZeroIdeal`,
  `Papers.arxiv_2609_13968.card_squareZeroIdeal`,
  `Papers.arxiv_2609_13968.instIsLocalRingTruncatedPolyRing`,
  `Papers.arxiv_2609_13968.maximalIdeal_truncatedPolyRing`:
  explicit coordinate identifications, vector-space bases, dimension formula
  $\dim_{\mathbb{F}_2}(I_t) = 2^t - 1$, cardinality $2^{2^t - 1}$, and the proof that $R_t$ is
  a local ring with unique maximal ideal $I_t$.
- `Papers.arxiv_2609_13968.monomialBasisElem_mul`,
  `Papers.arxiv_2609_13968.idealBasisElem_mul`,
  `Papers.arxiv_2609_13968.sq_eq_zero_of_mem_maximalSquareZeroIdeal`,
  `Papers.arxiv_2609_13968.ideal_mul_self_eq_zero`,
  `Papers.arxiv_2609_13968.maximalSquareZeroIdeal_pow_ne_bot`,
  `Papers.arxiv_2609_13968.maximalSquareZeroIdeal_pow_succ_eq_bot`,
  `Papers.arxiv_2609_13968.maximalSquareZeroIdeal_pow_eq_bot_iff`,
  `Papers.arxiv_2609_13968.nilpotencyIndex_maximalSquareZeroIdeal`:
  basis multiplication rules, the square-zero property $r^2 = 0$, and nilpotency index $t + 1$.
- `Papers.arxiv_2609_13968.nonemptyProd`, `Papers.arxiv_2609_13968.nonUnitalFinProd`,
  `Papers.arxiv_2609_13968.exists_nonUnitalFinProd_ne_zero_iff_span_ne_bot`,
  `Papers.arxiv_2609_13968.linearIndependent_nonemptyProd`,
  `Papers.arxiv_2609_13968.finrank_ge_of_squareZero`,
  `Papers.arxiv_2609_13968.minimalSquareZeroEquiv`,
  `Papers.arxiv_2609_13968.finrank_eq_iff_nonempty_nonUnitalAlgEquiv`,
  `Papers.arxiv_2609_13968.squareZeroIdeal_satisfies_minimalDimension_hypotheses`:
  minimal dimension bound $\dim_{\mathbb{F}_2}(R) \ge 2^t - 1$, rigidity $R \cong I_t$ at
  equality, and canonical intended-domain witness for $I_t$.

## Source correspondence

All references are to Section IV-A ("The vector space $I_t$", lines 388–474) of
`proof_.tex` (`arXiv:2609.13968v1`):

- Quotient ring $R_t$ and ideal $I_t$ (lines 394–406, equations (5)–(7)):
  `squareIdeal`, `TruncatedPolyRing`, `genU`, `maximalSquareZeroIdeal`, `SquareZeroIdeal`,
  `NonemptySubsets`, `monomialBasisElem`, `idealBasisElem`, `truncatedPolyRingEquivFun`,
  `truncatedPolyRingBasis`, `squareZeroIdealEquivFun`, `squareZeroIdealBasis`,
  `finrank_squareZeroIdeal`, `instIsLocalRingTruncatedPolyRing`,
  `maximalIdeal_truncatedPolyRing`.
- Proposition `\label{prop:mult-rules}` (lines 414–442):
  `monomialBasisElem_mul`, `idealBasisElem_mul`, `sq_eq_zero_of_mem_maximalSquareZeroIdeal`,
  `ideal_mul_self_eq_zero`, `maximalSquareZeroIdeal_pow_ne_bot`,
  `maximalSquareZeroIdeal_pow_succ_eq_bot`, `nilpotencyIndex_maximalSquareZeroIdeal`.
- Theorem `\label{lem:minimal-dimension}` (lines 447–474):
  `nonemptyProd`, `nonUnitalFinProd`, `exists_nonUnitalFinProd_ne_zero_iff_span_ne_bot`,
  `linearIndependent_nonemptyProd`, `finrank_ge_of_squareZero`,
  `minimalSquareZeroEquiv`, `finrank_eq_iff_nonempty_nonUnitalAlgEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2609_13968

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod_two_eq_one_of_ne_zero : ∀ {v : ZMod 2}, v ≠ 0 → v = 1 := by decide

/-! ### Quotient polynomial ring $R_t$ and maximal square-zero ideal $I_t$ -/

section RingAndIdealDefs

/-- The ideal $\langle u_1^2, \dots, u_t^2 \rangle \subset \mathbb{F}_2[u_1, \dots, u_t]$
generated by the squares of all $t$ indeterminates. -/
noncomputable def squareIdeal (t : ℕ) : Ideal (MvPolynomial (Fin t) (ZMod 2)) :=
  Ideal.span (Set.range fun i : Fin t ↦ (MvPolynomial.X i) ^ 2)

/-- Definitional unfolding of `squareIdeal`. -/
theorem squareIdeal_def (t : ℕ) :
    squareIdeal t = Ideal.span (Set.range fun i : Fin t ↦ (MvPolynomial.X i) ^ 2) := rfl

/-- Every squared indeterminate $u_i^2$ lies in `squareIdeal t`. -/
theorem X_sq_mem_squareIdeal {t : ℕ} (i : Fin t) :
    (MvPolynomial.X i : MvPolynomial (Fin t) (ZMod 2)) ^ 2 ∈ squareIdeal t :=
  Ideal.subset_span ⟨i, rfl⟩

/-- The truncated polynomial ring
$R_t = \mathbb{F}_2[u_1, \dots, u_t] / \langle u_1^2, \dots, u_t^2 \rangle$. -/
abbrev TruncatedPolyRing (t : ℕ) : Type := MvPolynomial (Fin t) (ZMod 2) ⧸ squareIdeal t

/-- The $i$-th canonical generator $u_i \in R_t$ for $i \in \mathrm{Fin}\,t$. -/
noncomputable def genU {t : ℕ} (i : Fin t) : TruncatedPolyRing t :=
  Ideal.Quotient.mk (squareIdeal t) (MvPolynomial.X i)

/-- Definitional unfolding of `genU`. -/
theorem genU_def {t : ℕ} (i : Fin t) :
    genU i = Ideal.Quotient.mk (squareIdeal t) (MvPolynomial.X i) := rfl

/-- Every generator $u_i \in R_t$ satisfies $u_i^2 = 0$. -/
@[simp, grind =]
theorem genU_sq {t : ℕ} (i : Fin t) : genU i ^ 2 = 0 := by
  rw [genU_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact X_sq_mem_squareIdeal i

/-- Every generator $u_i \in R_t$ satisfies $u_i \cdot u_i = 0$. -/
@[simp, grind =]
theorem genU_mul_self {t : ℕ} (i : Fin t) : genU i * genU i = 0 := by rw [← pow_two, genU_sq]

/-- The ideal $I_t = \langle u_1, \dots, u_t \rangle \subset R_t$. -/
noncomputable def maximalSquareZeroIdeal (t : ℕ) : Ideal (TruncatedPolyRing t) :=
  Ideal.span (Set.range (genU (t := t)))

/-- Definitional unfolding of `maximalSquareZeroIdeal`. -/
theorem maximalSquareZeroIdeal_def (t : ℕ) :
    maximalSquareZeroIdeal t = Ideal.span (Set.range (genU (t := t))) := rfl

/-- Every generator $u_i$ lies in `maximalSquareZeroIdeal t`. -/
theorem genU_mem_maximalSquareZeroIdeal {t : ℕ} (i : Fin t) :
    genU i ∈ maximalSquareZeroIdeal t := Ideal.subset_span ⟨i, rfl⟩

/-- The non-unital commutative $\mathbb{F}_2$-algebra carrier $I_t$ underlying
`maximalSquareZeroIdeal t`. -/
abbrev SquareZeroIdeal (t : ℕ) : Type := maximalSquareZeroIdeal t

instance instIsScalarTowerSquareZeroIdeal (t : ℕ) :
    IsScalarTower (ZMod 2) (SquareZeroIdeal t) (SquareZeroIdeal t) :=
  ⟨fun c x y ↦ Subtype.ext (smul_mul_assoc c x.1 y.1)⟩

instance instSMulCommClassSquareZeroIdeal (t : ℕ) :
    SMulCommClass (ZMod 2) (SquareZeroIdeal t) (SquareZeroIdeal t) :=
  ⟨fun c x y ↦ Subtype.ext (mul_smul_comm c x.1 y.1).symm⟩

/-- The type of nonempty subsets of $\mathrm{Fin}\,t$. -/
abbrev NonemptySubsets (t : ℕ) : Type := {S : Finset (Fin t) // S.Nonempty}

/-- There are $2^t - 1$ nonempty subsets of $\mathrm{Fin}\,t$. -/
@[simp]
theorem card_nonemptySubsets (t : ℕ) : Fintype.card (NonemptySubsets t) = 2 ^ t - 1 := by
  classical
  have hfilter : (Finset.univ.filter fun S : Finset (Fin t) ↦ S.Nonempty) =
      Finset.univ.erase (∅ : Finset (Fin t)) := by
    ext S; simp [Finset.nonempty_iff_ne_empty]
  rw [Fintype.card_subtype, hfilter, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- The monomial element $e_S = \prod_{i \in S} u_i \in R_t$ for $S \subseteq \mathrm{Fin}\,t$. -/
noncomputable def monomialBasisElem {t : ℕ} (S : Finset (Fin t)) : TruncatedPolyRing t :=
  ∏ i ∈ S, genU i

/-- Definitional unfolding of `monomialBasisElem`. -/
theorem monomialBasisElem_def {t : ℕ} (S : Finset (Fin t)) :
    monomialBasisElem S = ∏ i ∈ S, genU i := rfl

/-- The empty product $e_\emptyset \in R_t$ is $1$. -/
@[simp, grind =]
theorem monomialBasisElem_empty (t : ℕ) : monomialBasisElem (∅ : Finset (Fin t)) = 1 := by
  simp [monomialBasisElem_def]

/-- On a singleton $\{i\}$, $e_{\{i\}} = u_i$. -/
@[simp, grind =]
theorem monomialBasisElem_singleton {t : ℕ} (i : Fin t) :
    monomialBasisElem ({i} : Finset (Fin t)) = genU i := by simp [monomialBasisElem_def]

/-- For every nonempty subset $S \subseteq \mathrm{Fin}\,t$, $e_S \in I_t$. -/
theorem monomialBasisElem_mem_maximalSquareZeroIdeal {t : ℕ} (S : NonemptySubsets t) :
    monomialBasisElem S.1 ∈ maximalSquareZeroIdeal t := by
  classical
  obtain ⟨i, hi⟩ := S.2
  rw [monomialBasisElem_def, ← Finset.mul_prod_erase S.1 genU hi]
  exact Ideal.mul_mem_right _ _ (genU_mem_maximalSquareZeroIdeal i)

/-- The basis element $e_S \in I_t$ indexed by a nonempty subset $S \subseteq \mathrm{Fin}\,t$. -/
noncomputable def idealBasisElem {t : ℕ} (S : NonemptySubsets t) : SquareZeroIdeal t :=
  ⟨monomialBasisElem S.1, monomialBasisElem_mem_maximalSquareZeroIdeal S⟩

/-- Definitional unfolding of `idealBasisElem`. -/
theorem idealBasisElem_def {t : ℕ} (S : NonemptySubsets t) :
    idealBasisElem S = ⟨monomialBasisElem S.1, monomialBasisElem_mem_maximalSquareZeroIdeal S⟩ :=
  rfl

/-- Coercing `idealBasisElem S` to $R_t$ gives `monomialBasisElem S.1`. -/
@[simp, grind =]
theorem coe_idealBasisElem {t : ℕ} (S : NonemptySubsets t) :
    (idealBasisElem S : TruncatedPolyRing t) = monomialBasisElem S.1 := rfl

end RingAndIdealDefs

/-! ### Multiplication rules on monomial basis elements -/

section BasisMultiplication

/-- For any subsets $S, T \subseteq \mathrm{Fin}\,t$, $e_S e_T = e_{S \cup T}$ when
$S \cap T = \emptyset$ and $e_S e_T = 0$ otherwise. -/
theorem monomialBasisElem_mul {t : ℕ} (S T : Finset (Fin t)) :
    monomialBasisElem S * monomialBasisElem T =
      if Disjoint S T then monomialBasisElem (S ∪ T) else 0 := by
  classical
  by_cases h : Disjoint S T
  · simp only [h, ↓reduceIte, monomialBasisElem_def, ← Finset.prod_union h]
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hkS, hkT⟩ := Finset.not_disjoint_iff.mp h
    rw [monomialBasisElem_def, monomialBasisElem_def, ← Finset.mul_prod_erase S genU hkS,
      ← Finset.mul_prod_erase T genU hkT]
    have hmul : genU k * (∏ i ∈ S.erase k, genU i) * (genU k * ∏ i ∈ T.erase k, genU i) =
        (genU k * genU k) * ((∏ i ∈ S.erase k, genU i) * ∏ i ∈ T.erase k, genU i) := by ring
    rw [hmul, genU_mul_self, zero_mul]

/-- When $S$ and $T$ are disjoint, $e_S e_T = e_{S \cup T}$ in $R_t$. -/
theorem monomialBasisElem_mul_of_disjoint {t : ℕ} {S T : Finset (Fin t)} (h : Disjoint S T) :
    monomialBasisElem S * monomialBasisElem T = monomialBasisElem (S ∪ T) := by
  simp [monomialBasisElem_mul, h]

/-- When $S$ and $T$ are not disjoint, $e_S e_T = 0$ in $R_t$. -/
theorem monomialBasisElem_mul_of_not_disjoint {t : ℕ} {S T : Finset (Fin t)}
    (h : ¬ Disjoint S T) :
    monomialBasisElem S * monomialBasisElem T = 0 := by
  simp [monomialBasisElem_mul, h]

/-- For any nonempty subset $S \subseteq \mathrm{Fin}\,t$, $e_S^2 = 0$ in $R_t$. -/
@[simp, grind =]
theorem monomialBasisElem_mul_self {t : ℕ} {S : Finset (Fin t)} (hS : S.Nonempty) :
    monomialBasisElem S * monomialBasisElem S = 0 :=
  monomialBasisElem_mul_of_not_disjoint (by simpa [disjoint_self] using hS.ne_empty)

/-- Multiplication of basis elements in $I_t$: $e_S e_T = e_{S \cup T}$ if $S \cap T = \emptyset$,
and $e_S e_T = 0$ otherwise. -/
theorem idealBasisElem_mul {t : ℕ} (S T : NonemptySubsets t) :
    idealBasisElem S * idealBasisElem T =
      if Disjoint S.1 T.1 then
        idealBasisElem ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩
      else 0 := by
  apply Subtype.ext
  change monomialBasisElem S.1 * monomialBasisElem T.1 = _
  rw [monomialBasisElem_mul]
  split_ifs <;> rfl

/-- When $S$ and $T$ are disjoint nonempty subsets, $e_S e_T = e_{S \cup T}$ in $I_t$. -/
theorem idealBasisElem_mul_of_disjoint {t : ℕ} {S T : NonemptySubsets t} (h : Disjoint S.1 T.1) :
    idealBasisElem S * idealBasisElem T =
      idealBasisElem ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩ := by
  simp [idealBasisElem_mul, h]

/-- When $S$ and $T$ are not disjoint nonempty subsets, $e_S e_T = 0$ in $I_t$. -/
theorem idealBasisElem_mul_of_not_disjoint {t : ℕ} {S T : NonemptySubsets t}
    (h : ¬ Disjoint S.1 T.1) :
    idealBasisElem S * idealBasisElem T = 0 := by
  simp [idealBasisElem_mul, h]

/-- Every basis element $e_S \in I_t$ squares to zero. -/
@[grind =]
theorem idealBasisElem_mul_self {t : ℕ} (S : NonemptySubsets t) :
    idealBasisElem S * idealBasisElem S = 0 := by
  apply Subtype.ext
  simpa using monomialBasisElem_mul_self S.2

end BasisMultiplication

/-! ### Subset convolution algebra and coordinate identifications -/

section CoordinateModel

@[ext]
private structure SubsetConvAlg (t : ℕ) where
  coeff : Finset (Fin t) → ZMod 2

private instance instZeroSubsetConvAlg (t : ℕ) : Zero (SubsetConvAlg t) := ⟨⟨0⟩⟩
private instance instAddSubsetConvAlg (t : ℕ) : Add (SubsetConvAlg t) :=
  ⟨fun a b ↦ ⟨a.coeff + b.coeff⟩⟩
private instance instNegSubsetConvAlg (t : ℕ) : Neg (SubsetConvAlg t) := ⟨fun a ↦ ⟨-a.coeff⟩⟩
private instance instSubSubsetConvAlg (t : ℕ) : Sub (SubsetConvAlg t) :=
  ⟨fun a b ↦ ⟨a.coeff - b.coeff⟩⟩
private instance instSMulSubsetConvAlg (t : ℕ) : SMul (ZMod 2) (SubsetConvAlg t) :=
  ⟨fun r a ↦ ⟨r • a.coeff⟩⟩

private instance instAddCommGroupSubsetConvAlg (t : ℕ) : AddCommGroup (SubsetConvAlg t) where
  add_assoc a b c := by ext U; exact add_assoc (a.coeff U) (b.coeff U) (c.coeff U)
  zero_add a := by ext U; exact zero_add (a.coeff U)
  add_zero a := by ext U; exact add_zero (a.coeff U)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext U; exact neg_add_cancel (a.coeff U)
  add_comm a b := by ext U; exact add_comm (a.coeff U) (b.coeff U)
  sub_eq_add_neg a b := by ext U; exact sub_eq_add_neg (a.coeff U) (b.coeff U)

private instance instOneSubsetConvAlg (t : ℕ) : One (SubsetConvAlg t) :=
  ⟨⟨fun S ↦ if S = ∅ then 1 else 0⟩⟩

private instance instMulSubsetConvAlg (t : ℕ) : Mul (SubsetConvAlg t) :=
  ⟨fun a b ↦ ⟨fun U ↦ by classical exact ∑ S ∈ U.powerset, a.coeff S * b.coeff (U \ S)⟩⟩

private lemma subsetConvAlg_mul_coeff {t : ℕ} (a b : SubsetConvAlg t) (U : Finset (Fin t)) :
    (a * b).coeff U = by classical exact ∑ S ∈ U.powerset, a.coeff S * b.coeff (U \ S) := rfl

private lemma subsetConvAlg_one_coeff {t : ℕ} (U : Finset (Fin t)) :
    (1 : SubsetConvAlg t).coeff U = if U = ∅ then 1 else 0 := rfl

private lemma subsetConvAlg_add_coeff {t : ℕ} (a b : SubsetConvAlg t) (U : Finset (Fin t)) :
    (a + b).coeff U = a.coeff U + b.coeff U := rfl

private lemma subsetConvAlg_smul_coeff {t : ℕ} (r : ZMod 2) (a : SubsetConvAlg t)
    (U : Finset (Fin t)) : (r • a).coeff U = r * a.coeff U := rfl

private lemma subsetConvAlg_mul_assoc {t : ℕ} (a b c : SubsetConvAlg t) :
    a * b * c = a * (b * c) := by
  classical
  ext U
  simp only [subsetConvAlg_mul_coeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma' (s := U.powerset) (t := fun W ↦ W.powerset)
    (f := fun W S ↦ a.coeff S * b.coeff (W \ S) * c.coeff (U \ W))]
  rw [Finset.sum_sigma' (s := U.powerset) (t := fun S ↦ (U \ S).powerset)
    (f := fun S T ↦ a.coeff S * (b.coeff T * c.coeff ((U \ S) \ T)))]
  refine Finset.sum_bij
    (fun p _ ↦ (⟨p.2, p.1 \ p.2⟩ : Sigma fun _ : Finset (Fin t) ↦ Finset (Fin t)))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 Finset.Subset.rfl⟩
  · simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    cases p₁ with | mk W₁ S₁ =>
    cases p₂ with | mk W₂ S₂ =>
    simp only [Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, hdiff⟩
    have hdiff' : W₁ \ S₁ = W₂ \ S₁ := eq_of_heq hdiff
    have hW : W₁ = W₂ := by
      calc W₁ = S₁ ∪ (W₁ \ S₁) := (Finset.union_sdiff_of_subset hp₁.2).symm
        _ = S₁ ∪ (W₂ \ S₁) := by rw [hdiff']
        _ = W₂ := Finset.union_sdiff_of_subset hp₂.2
    subst hW; rfl
  · simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
    refine ⟨⟨q.1 ∪ q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · have hdisj : Disjoint q.1 q.2 :=
        Finset.disjoint_of_subset_right hq.2 disjoint_sdiff_self_right
      ext1
      · rfl
      · exact heq_of_eq (Finset.union_sdiff_cancel_left hdisj)
  · simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    have hsdiff : U \ p.1 = (U \ p.2) \ (p.1 \ p.2) := by
      ext x
      simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨hxU, hxp1⟩ ↦ ⟨⟨hxU, fun hxp2 ↦ hxp1 (hp.2 hxp2)⟩, fun h ↦ hxp1 h.1⟩,
        fun ⟨⟨hxU, hxp2⟩, hnot⟩ ↦ ⟨hxU, fun hxp1 ↦ hnot ⟨hxp1, hxp2⟩⟩⟩
    rw [hsdiff, mul_assoc]

private instance instCommRingSubsetConvAlg (t : ℕ) : CommRing (SubsetConvAlg t) where
  mul_assoc := subsetConvAlg_mul_assoc
  one_mul a := by
    classical
    ext U
    simp only [subsetConvAlg_mul_coeff, subsetConvAlg_one_coeff, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [Finset.empty_subset]
  mul_one a := by
    classical
    ext U
    rw [subsetConvAlg_mul_coeff]
    have hsum : (∑ S ∈ U.powerset, a.coeff S * (1 : SubsetConvAlg t).coeff (U \ S)) =
        ∑ S ∈ U.powerset, (if S = U then a.coeff S else 0) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [subsetConvAlg_one_coeff]
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      have hiff : U \ S = ∅ ↔ S = U := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        exact ⟨fun h ↦ Finset.Subset.antisymm hSU h, fun h ↦ h ▸ Finset.Subset.rfl⟩
      simp [hiff]
    rw [hsum, Finset.sum_ite_eq']
    simp
  npow := npowRec
  left_distrib a b c := by
    classical ext U
    simp only [subsetConvAlg_mul_coeff, subsetConvAlg_add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    classical ext U
    simp only [subsetConvAlg_mul_coeff, subsetConvAlg_add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    classical ext U; simp [subsetConvAlg_mul_coeff, show (0 : SubsetConvAlg t).coeff = 0 from rfl]
  mul_zero a := by
    classical ext U; simp [subsetConvAlg_mul_coeff, show (0 : SubsetConvAlg t).coeff = 0 from rfl]
  mul_comm a b := by
    classical
    ext U
    simp only [subsetConvAlg_mul_coeff]
    refine Finset.sum_bij (fun S _ ↦ U \ S)
      (fun S _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun S₁ hS₁ S₂ hS₂ h ↦ ?_) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
    · rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₁),
        ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₂), h]
    · exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
    · rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS), mul_comm]

private instance instAlgebraSubsetConvAlg (t : ℕ) : Algebra (ZMod 2) (SubsetConvAlg t) where
  algebraMap :=
    { toFun := fun r ↦ ⟨fun U ↦ if U = ∅ then r else 0⟩
      map_one' := rfl
      map_mul' := fun r s ↦ by
        classical
        ext U
        simp only [subsetConvAlg_mul_coeff, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq']
        by_cases hU : U = ∅ <;> simp [hU]
      map_zero' := by ext U; simp [show (0 : SubsetConvAlg t).coeff = 0 from rfl]
      map_add' := fun r s ↦ by
        ext U
        change (if U = ∅ then r + s else 0) = (if U = ∅ then r else 0) + (if U = ∅ then s else 0)
        split_ifs <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' r a := by
    classical
    ext U
    rw [subsetConvAlg_smul_coeff, subsetConvAlg_mul_coeff]
    change r * a.coeff U = ∑ S ∈ U.powerset, (if S = ∅ then r else 0) * a.coeff (U \ S)
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_powerset, Finset.empty_subset,
      ↓reduceIte, Finset.sdiff_empty]

private def convSingle {t : ℕ} (S : Finset (Fin t)) : SubsetConvAlg t :=
  ⟨fun U ↦ if U = S then 1 else 0⟩

private lemma convSingle_gen_sq {t : ℕ} (i : Fin t) :
    convSingle ({i} : Finset (Fin t)) ^ 2 = 0 := by
  classical
  rw [pow_two]
  ext U
  rw [subsetConvAlg_mul_coeff]
  refine (Finset.sum_eq_zero fun S _ ↦ ?_).trans rfl
  change (if S = {i} then (1 : ZMod 2) else 0) * (if U \ S = {i} then 1 else 0) = 0
  split_ifs with h1 h2
  · exfalso
    have hi1 : i ∈ S := h1 ▸ Finset.mem_singleton_self i
    have hi2 : i ∈ U \ S := h2 ▸ Finset.mem_singleton_self i
    exact (Finset.mem_sdiff.mp hi2).2 hi1
  all_goals simp

private lemma prod_convSingle {t : ℕ} (S : Finset (Fin t)) :
    (∏ i ∈ S, convSingle ({i} : Finset (Fin t))) = convSingle S := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; rfl
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, ih]
    ext U
    rw [subsetConvAlg_mul_coeff]
    change (∑ A ∈ U.powerset,
      (if A = {i} then (1 : ZMod 2) else 0) * (if U \ A = S then 1 else 0)) =
      if U = insert i S then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    by_cases hU : {i} ∈ U.powerset
    · simp only [hU, ↓reduceIte]
      have hiU : i ∈ U := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hU)
      by_cases h : U = insert i S
      · have h2 : insert i S \ {i} = S := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hi]
        simp [h, h2]
      · have h1 : U \ {i} ≠ S := fun h' ↦ h (by rw [← h', Finset.insert_sdiff_self_of_mem hiU])
        simp [h, h1]
    · simp only [hU, ↓reduceIte]
      have hne : U ≠ insert i S := fun h ↦ hU (Finset.mem_powerset.mpr
        (Finset.singleton_subset_iff.mpr (h ▸ Finset.mem_insert_self i S)))
      simp [hne]

private noncomputable def toSubsetConv (t : ℕ) : TruncatedPolyRing t →ₐ[ZMod 2] SubsetConvAlg t :=
  Ideal.Quotient.liftₐ (squareIdeal t)
    (MvPolynomial.aeval fun i : Fin t ↦ convSingle ({i} : Finset (Fin t))) (by
      intro p hp
      change p ∈ squareIdeal t at hp
      rw [squareIdeal_def, Ideal.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, rfl⟩ := hp
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul, map_pow, MvPolynomial.aeval_X, convSingle_gen_sq, mul_zero])

private lemma toSubsetConv_monomialBasisElem {t : ℕ} (S : Finset (Fin t)) :
    toSubsetConv t (monomialBasisElem S) = convSingle S := by
  rw [monomialBasisElem_def, map_prod]
  have hgen : ∀ i : Fin t, toSubsetConv t (genU i) = convSingle ({i} : Finset (Fin t)) :=
    fun i ↦ MvPolynomial.aeval_X _ i
  simp_rw [hgen]
  exact prod_convSingle S

/-- The linear map sending a coefficient family $(c_S)_{S \subseteq \mathrm{Fin}\,t}$ over
$\mathbb{F}_2$ to the linear combination $\sum_S c_S e_S \in R_t$. -/
noncomputable def basisSum (t : ℕ) :
    (Finset (Fin t) → ZMod 2) →ₗ[ZMod 2] TruncatedPolyRing t where
  toFun c := ∑ S : Finset (Fin t), c S • monomialBasisElem S
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Definitional unfolding of `basisSum`. -/
theorem basisSum_def (t : ℕ) :
    basisSum t =
      { toFun := fun c ↦ ∑ S : Finset (Fin t), c S • monomialBasisElem S
        map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] } :=
  rfl

/-- Evaluation of `basisSum`. -/
@[simp, grind =]
theorem basisSum_apply (t : ℕ) (c : Finset (Fin t) → ZMod 2) :
    basisSum t c = ∑ S : Finset (Fin t), c S • monomialBasisElem S :=
  rfl

private lemma basisSum_injective (t : ℕ) : Function.Injective (basisSum t) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext T
  have hmap : toSubsetConv t (basisSum t c) = 0 := by rw [hc, map_zero]
  rw [basisSum_apply, map_sum] at hmap
  have hcoeff :
      (∑ S : Finset (Fin t), toSubsetConv t (c S • monomialBasisElem S)).coeff T = 0 := by
    rw [hmap]; rfl
  have hsum_coeff :
      (∑ S : Finset (Fin t), toSubsetConv t (c S • monomialBasisElem S)).coeff T =
        ∑ S : Finset (Fin t), c S * (convSingle S).coeff T := by
    clear hmap hcoeff
    induction (Finset.univ : Finset (Finset (Fin t))) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | @insert S s hS ih =>
      rw [Finset.sum_insert hS, Finset.sum_insert hS, subsetConvAlg_add_coeff, ih,
        map_smul, toSubsetConv_monomialBasisElem, subsetConvAlg_smul_coeff]
  rw [hsum_coeff] at hcoeff
  simpa [convSingle] using hcoeff

private lemma basisSum_surjective (t : ℕ) : Function.Surjective (basisSum t) := by
  classical
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (squareIdeal t) p ∈ LinearMap.range (basisSum t)
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    rw [basisSum_apply, Finset.sum_eq_single ∅]
    · rw [Pi.single_eq_same, monomialBasisElem_empty, ← Algebra.algebraMap_eq_smul_one]; rfl
    · intro S _ hS; simp [Pi.single_eq_of_ne hS]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | add p q hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, ← genU_def]
    obtain ⟨c, hc⟩ := hp
    rw [← hc, basisSum_apply, Finset.sum_mul]
    refine Submodule.sum_mem _ fun S _ ↦ ?_
    rw [Algebra.smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    rw [← monomialBasisElem_singleton i, monomialBasisElem_mul]
    split_ifs with hdisj
    · refine ⟨Pi.single (S ∪ {i}) 1, ?_⟩
      simp [basisSum_apply]
    · exact Submodule.zero_mem _

/-- `basisSum t` is a bijection between coefficient functions
$\mathcal{P}(\mathrm{Fin}\,t) \to \mathbb{F}_2$ and $R_t$. -/
theorem basisSum_bijective (t : ℕ) : Function.Bijective (basisSum t) :=
  ⟨basisSum_injective t, basisSum_surjective t⟩

/-- Explicit $\mathbb{F}_2$-linear equivalence between $R_t$ and coefficient functions
$\mathcal{P}(\mathrm{Fin}\,t) \to \mathbb{F}_2$, whose inverse maps $c$ to
$\sum_S c_S e_S$. -/
noncomputable def truncatedPolyRingEquivFun (t : ℕ) :
    TruncatedPolyRing t ≃ₗ[ZMod 2] (Finset (Fin t) → ZMod 2) :=
  (LinearEquiv.ofBijective (basisSum t) (basisSum_bijective t)).symm

/-- Definitional unfolding of `truncatedPolyRingEquivFun`. -/
theorem truncatedPolyRingEquivFun_def (t : ℕ) :
    truncatedPolyRingEquivFun t =
      (LinearEquiv.ofBijective (basisSum t) (basisSum_bijective t)).symm :=
  rfl

/-- The inverse of `truncatedPolyRingEquivFun t` sends a coefficient function
$c$ to $\sum_{S \subseteq \mathrm{Fin}\,t} c_S e_S$. -/
@[simp, grind =]
theorem truncatedPolyRingEquivFun_symm_apply (t : ℕ) (c : Finset (Fin t) → ZMod 2) :
    (truncatedPolyRingEquivFun t).symm c = ∑ S : Finset (Fin t), c S • monomialBasisElem S :=
  rfl

/-- `truncatedPolyRingEquivFun t` sends $e_S$ to the indicator vector at $S$. -/
@[simp, grind =]
theorem truncatedPolyRingEquivFun_monomialBasisElem {t : ℕ} (S : Finset (Fin t)) :
    truncatedPolyRingEquivFun t (monomialBasisElem S) = by
      classical exact Pi.single S 1 := by
  classical
  apply (truncatedPolyRingEquivFun t).symm.injective
  rw [LinearEquiv.symm_apply_apply, truncatedPolyRingEquivFun_symm_apply]
  simp

/-- `truncatedPolyRingEquivFun t` sends $1$ to the indicator vector at $\emptyset$. -/
@[simp]
theorem truncatedPolyRingEquivFun_one (t : ℕ) :
    truncatedPolyRingEquivFun t 1 = by classical exact Pi.single ∅ 1 := by
  rw [← monomialBasisElem_empty t]
  exact truncatedPolyRingEquivFun_monomialBasisElem ∅

/-- `truncatedPolyRingEquivFun t` sends $u_i$ to the indicator vector at $\{i\}$. -/
@[simp]
theorem truncatedPolyRingEquivFun_genU {t : ℕ} (i : Fin t) :
    truncatedPolyRingEquivFun t (genU i) = by classical exact Pi.single {i} 1 := by
  rw [← monomialBasisElem_singleton i]
  exact truncatedPolyRingEquivFun_monomialBasisElem {i}

/-- The ring $R_t$ is nontrivial for every $t$. -/
instance instNontrivialTruncatedPolyRing (t : ℕ) : Nontrivial (TruncatedPolyRing t) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun x ↦ truncatedPolyRingEquivFun t x ∅) h
  simp at h1

/-- The ring $R_t$ has characteristic $2$. -/
instance instCharPTwoTruncatedPolyRing (t : ℕ) : CharP (TruncatedPolyRing t) 2 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 2) (TruncatedPolyRing t))) 2

/-- Finiteness of $R_t$ via its coordinate identification with `Finset (Fin t) → ZMod 2`. -/
noncomputable instance instFintypeTruncatedPolyRing (t : ℕ) : Fintype (TruncatedPolyRing t) :=
  Fintype.ofEquiv (Finset (Fin t) → ZMod 2) (truncatedPolyRingEquivFun t).toEquiv.symm

/-- The $\mathbb{F}_2$-vector space basis $\{e_S : S \subseteq \mathrm{Fin}\,t\}$ of $R_t$. -/
noncomputable def truncatedPolyRingBasis (t : ℕ) :
    Module.Basis (Finset (Fin t)) (ZMod 2) (TruncatedPolyRing t) :=
  Module.Basis.ofEquivFun (truncatedPolyRingEquivFun t)

/-- Definitional unfolding of `truncatedPolyRingBasis`. -/
theorem truncatedPolyRingBasis_def (t : ℕ) :
    truncatedPolyRingBasis t = Module.Basis.ofEquivFun (truncatedPolyRingEquivFun t) :=
  rfl

/-- Evaluating `truncatedPolyRingBasis t` at $S$ returns `monomialBasisElem S`. -/
@[simp, grind =]
theorem truncatedPolyRingBasis_apply {t : ℕ} (S : Finset (Fin t)) :
    truncatedPolyRingBasis t S = monomialBasisElem S := by
  classical
  rw [truncatedPolyRingBasis_def]
  have h := congrFun (Module.Basis.coe_ofEquivFun (truncatedPolyRingEquivFun t)) S
  rw [h, truncatedPolyRingEquivFun_symm_apply]
  simp

/-- The $S$-th coordinate of $x \in R_t$ in `truncatedPolyRingBasis t` equals
`truncatedPolyRingEquivFun t x S`. -/
@[grind =]
theorem truncatedPolyRingBasis_repr_apply {t : ℕ} (x : TruncatedPolyRing t)
    (S : Finset (Fin t)) :
    (truncatedPolyRingBasis t).repr x S = truncatedPolyRingEquivFun t x S := by
  rw [truncatedPolyRingBasis_def, Module.Basis.ofEquivFun_repr_apply]

/-- Every monomial basis element $e_S \in R_t$ is nonzero. -/
theorem monomialBasisElem_ne_zero {t : ℕ} (S : Finset (Fin t)) :
    monomialBasisElem S ≠ 0 := by
  intro h
  have h1 := congrArg (fun x ↦ truncatedPolyRingEquivFun t x S) h
  simp at h1

/-- Every ideal basis element $e_S \in I_t$ is nonzero. -/
theorem idealBasisElem_ne_zero {t : ℕ} (S : NonemptySubsets t) :
    idealBasisElem S ≠ 0 :=
  fun h ↦ monomialBasisElem_ne_zero S.1 (congrArg Subtype.val h)

private noncomputable def augHom (t : ℕ) : TruncatedPolyRing t →ₐ[ZMod 2] ZMod 2 :=
  Ideal.Quotient.liftₐ (squareIdeal t) (MvPolynomial.aeval fun _ : Fin t ↦ (0 : ZMod 2)) (by
    intro p hp
    change p ∈ squareIdeal t at hp
    rw [squareIdeal_def, Ideal.mem_span_range_iff_exists_fun] at hp
    obtain ⟨c, rfl⟩ := hp
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp)

private lemma augHom_genU {t : ℕ} (i : Fin t) : augHom t (genU i) = 0 :=
  MvPolynomial.aeval_X _ i

private lemma augHom_eq_repr_empty {t : ℕ} (x : TruncatedPolyRing t) :
    augHom t x = (truncatedPolyRingBasis t).repr x ∅ := by
  have hx : x = ∑ S : Finset (Fin t),
      (truncatedPolyRingEquivFun t x S) • monomialBasisElem S :=
    ((truncatedPolyRingEquivFun t).symm_apply_apply x).symm
  conv_lhs => rw [hx]
  rw [map_sum]
  have hterm : ∀ S : Finset (Fin t),
      augHom t ((truncatedPolyRingEquivFun t x S) • monomialBasisElem S) =
        if S = ∅ then (truncatedPolyRingBasis t).repr x ∅ else 0 := by
    intro S
    rw [map_smul, smul_eq_mul]
    by_cases hS : S = ∅
    · subst hS
      simp only [monomialBasisElem_empty, map_one, mul_one, ↓reduceIte,
        truncatedPolyRingBasis_repr_apply]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hmon : augHom t (monomialBasisElem S) = 0 := by
        rw [monomialBasisElem_def, ← Finset.mul_prod_erase S genU hi, map_mul, augHom_genU,
          zero_mul]
      simp only [hmon, mul_zero, hS, ↓reduceIte]
  simp_rw [hterm]
  simp

/-- An element $x \in R_t$ belongs to $I_t$ if and only if its constant coordinate vanishes. -/
@[grind =]
theorem mem_maximalSquareZeroIdeal_iff {t : ℕ} (x : TruncatedPolyRing t) :
    x ∈ maximalSquareZeroIdeal t ↔ (truncatedPolyRingBasis t).repr x ∅ = 0 := by
  constructor
  · intro hx
    rw [← augHom_eq_repr_empty]
    have hle : maximalSquareZeroIdeal t ≤ RingHom.ker (augHom t).toRingHom := by
      rw [maximalSquareZeroIdeal_def, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact augHom_genU i
    exact hle hx
  · intro h0
    have hx : x = ∑ S : Finset (Fin t),
        (truncatedPolyRingEquivFun t x S) • monomialBasisElem S :=
      ((truncatedPolyRingEquivFun t).symm_apply_apply x).symm
    rw [hx]
    refine Submodule.sum_mem _ fun S _ ↦ ?_
    by_cases hS : S = ∅
    · subst hS
      rw [truncatedPolyRingBasis_repr_apply] at h0
      rw [h0, zero_smul]
      exact Ideal.zero_mem _
    · rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _
        (monomialBasisElem_mem_maximalSquareZeroIdeal ⟨S, Finset.nonempty_iff_ne_empty.mpr hS⟩)

/-- Explicit $\mathbb{F}_2$-linear equivalence between $I_t$ and functions from nonempty subsets
of $\mathrm{Fin}\,t$ to $\mathbb{F}_2$. -/
noncomputable def squareZeroIdealEquivFun (t : ℕ) :
    SquareZeroIdeal t ≃ₗ[ZMod 2] (NonemptySubsets t → ZMod 2) where
  toFun r S := truncatedPolyRingEquivFun t r.1 S.1
  map_add' r₁ r₂ := by ext S; simp
  map_smul' a r := by ext S; simp
  invFun c := ∑ S : NonemptySubsets t, c S • idealBasisElem S
  left_inv r := by
    classical
    apply Subtype.ext
    have hr0 : truncatedPolyRingEquivFun t r.1 ∅ = 0 := by
      rw [← truncatedPolyRingBasis_repr_apply, ← mem_maximalSquareZeroIdeal_iff]
      exact r.2
    have hr : r.1 = ∑ S : Finset (Fin t),
        (truncatedPolyRingEquivFun t r.1 S) • monomialBasisElem S :=
      ((truncatedPolyRingEquivFun t).symm_apply_apply r.1).symm
    change (maximalSquareZeroIdeal t).subtype
      (∑ S : NonemptySubsets t, (truncatedPolyRingEquivFun t r.1 S.1) • idealBasisElem S) = r.1
    rw [map_sum]
    simp only [Submodule.subtype_apply]
    conv_rhs => rw [hr]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin t) ↦ S.Nonempty)]
    have hnot : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin t) ↦ ¬ S.Nonempty),
        (truncatedPolyRingEquivFun t r.1 S) • monomialBasisElem S) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Finset.mem_filter] at hS
      rw [Finset.not_nonempty_iff_eq_empty.mp hS.2, hr0, zero_smul]
    rw [hnot, add_zero]
    refine Finset.sum_bij (fun S _ ↦ S.1)
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun S hS ↦ ?_) (fun S _ ↦ rfl)
    rw [Finset.mem_filter] at hS
    exact ⟨⟨S, hS.2⟩, Finset.mem_univ _, rfl⟩
  right_inv c := by
    classical
    ext T
    change truncatedPolyRingEquivFun t
      ((maximalSquareZeroIdeal t).subtype (∑ S : NonemptySubsets t, c S • idealBasisElem S)) T.1 =
      c T
    rw [map_sum]
    simp only [Submodule.subtype_apply]
    change truncatedPolyRingEquivFun t
      (∑ S : NonemptySubsets t, c S • monomialBasisElem S.1) T.1 = c T
    simp only [map_sum, map_smul, truncatedPolyRingEquivFun_monomialBasisElem, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single T]
    · simp
    · intro S _ hST
      have hne : T.1 ≠ S.1 := fun h ↦ hST (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding of `squareZeroIdealEquivFun`. -/
theorem squareZeroIdealEquivFun_def (t : ℕ) :
    squareZeroIdealEquivFun t =
      { toFun := fun r S ↦ truncatedPolyRingEquivFun t r.1 S.1
        map_add' := fun _ _ ↦ by ext S; simp
        map_smul' := fun _ _ ↦ by ext S; simp
        invFun := fun c ↦ ∑ S : NonemptySubsets t, c S • idealBasisElem S
        left_inv := (squareZeroIdealEquivFun t).left_inv
        right_inv := (squareZeroIdealEquivFun t).right_inv } :=
  rfl

/-- Applying `squareZeroIdealEquivFun t` to `r` evaluates the coordinate map of `(r : R_t)`. -/
@[simp, grind =]
theorem squareZeroIdealEquivFun_apply {t : ℕ} (r : SquareZeroIdeal t) (S : NonemptySubsets t) :
    squareZeroIdealEquivFun t r S = truncatedPolyRingEquivFun t r.1 S.1 :=
  rfl

/-- Applying the inverse of `squareZeroIdealEquivFun t` to `c` yields
$\sum_{\emptyset \neq S \subseteq [t]} c_S e_S$. -/
@[simp, grind =]
theorem squareZeroIdealEquivFun_symm_apply (t : ℕ) (c : NonemptySubsets t → ZMod 2) :
    (squareZeroIdealEquivFun t).symm c = ∑ S : NonemptySubsets t, c S • idealBasisElem S :=
  rfl

/-- `squareZeroIdealEquivFun t` maps `idealBasisElem S` to the indicator vector at $S$. -/
@[simp, grind =]
theorem squareZeroIdealEquivFun_idealBasisElem {t : ℕ} (S : NonemptySubsets t) :
    squareZeroIdealEquivFun t (idealBasisElem S) = by classical exact Pi.single S 1 := by
  classical
  ext T
  rw [squareZeroIdealEquivFun_apply, coe_idealBasisElem,
    truncatedPolyRingEquivFun_monomialBasisElem]
  by_cases h : T = S
  · subst h; simp
  · have h1 : T.1 ≠ S.1 := fun heq ↦ h (Subtype.ext heq)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h1]

/-- Finiteness of $I_t$ via `squareZeroIdealEquivFun`. -/
noncomputable instance instFintypeSquareZeroIdeal (t : ℕ) : Fintype (SquareZeroIdeal t) :=
  Fintype.ofEquiv (NonemptySubsets t → ZMod 2) (squareZeroIdealEquivFun t).toEquiv.symm

/-- The $\mathbb{F}_2$-vector space basis $\{e_S : \emptyset \neq S \subseteq \mathrm{Fin}\,t\}$
of $I_t$. -/
noncomputable def squareZeroIdealBasis (t : ℕ) :
    Module.Basis (NonemptySubsets t) (ZMod 2) (SquareZeroIdeal t) :=
  Module.Basis.ofEquivFun (squareZeroIdealEquivFun t)

/-- Definitional unfolding of `squareZeroIdealBasis`. -/
theorem squareZeroIdealBasis_def (t : ℕ) :
    squareZeroIdealBasis t = Module.Basis.ofEquivFun (squareZeroIdealEquivFun t) :=
  rfl

/-- Evaluating `squareZeroIdealBasis t` at $S$ returns `idealBasisElem S`. -/
@[simp, grind =]
theorem squareZeroIdealBasis_apply {t : ℕ} (S : NonemptySubsets t) :
    squareZeroIdealBasis t S = idealBasisElem S := by
  classical
  rw [squareZeroIdealBasis_def]
  have h := congrFun (Module.Basis.coe_ofEquivFun (squareZeroIdealEquivFun t)) S
  rw [h, squareZeroIdealEquivFun_symm_apply]
  simp

/-- The $S$-th coordinate of $r \in I_t$ in `squareZeroIdealBasis t` equals
`squareZeroIdealEquivFun t r S`. -/
@[grind =]
theorem squareZeroIdealBasis_repr_apply {t : ℕ} (r : SquareZeroIdeal t) (S : NonemptySubsets t) :
    (squareZeroIdealBasis t).repr r S = squareZeroIdealEquivFun t r S := by
  rw [squareZeroIdealBasis_def, Module.Basis.ofEquivFun_repr_apply]

/-- The dimension of $R_t$ over $\mathbb{F}_2$ is $2^t$. -/
theorem finrank_truncatedPolyRing (t : ℕ) :
    Module.finrank (ZMod 2) (TruncatedPolyRing t) = 2 ^ t := by
  rw [Module.finrank_eq_card_basis (truncatedPolyRingBasis t), Fintype.card_finset,
    Fintype.card_fin]

/-- The cardinality of $R_t$ is $2^{2^t}$. -/
theorem card_truncatedPolyRing (t : ℕ) :
    Fintype.card (TruncatedPolyRing t) = 2 ^ (2 ^ t) := by
  rw [Fintype.card_congr (truncatedPolyRingEquivFun t).toEquiv, Fintype.card_fun, ZMod.card,
    Fintype.card_finset, Fintype.card_fin]

/-- The dimension of $I_t$ over $\mathbb{F}_2$ is $2^t - 1$. -/
theorem finrank_squareZeroIdeal (t : ℕ) :
    Module.finrank (ZMod 2) (SquareZeroIdeal t) = 2 ^ t - 1 := by
  rw [Module.finrank_eq_card_basis (squareZeroIdealBasis t), card_nonemptySubsets]

/-- The cardinality of $I_t$ is $2^{2^t - 1}$. -/
theorem card_squareZeroIdeal (t : ℕ) :
    Fintype.card (SquareZeroIdeal t) = 2 ^ (2 ^ t - 1) := by
  rw [Fintype.card_congr (squareZeroIdealEquivFun t).toEquiv, Fintype.card_fun, ZMod.card,
    card_nonemptySubsets]

end CoordinateModel

/-! ### Square-zero property, local ring structure, and nilpotency index -/

section SquareZeroLocalNilpotency

/-- Every element $r \in I_t$ satisfies $r^2 = 0$ in $R_t$. -/
theorem sq_eq_zero_of_mem_maximalSquareZeroIdeal {t : ℕ} {r : TruncatedPolyRing t}
    (hr : r ∈ maximalSquareZeroIdeal t) : r ^ 2 = 0 := by
  have h2 : (2 : TruncatedPolyRing t) = 0 := CharTwo.two_eq_zero
  let sqZeroIdeal : Ideal (TruncatedPolyRing t) :=
    { carrier := {x | x ^ 2 = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred] at ha hb ⊢
        rw [add_sq, ha, hb, zero_add, add_zero, h2, zero_mul, zero_mul]
      smul_mem' := fun c {x} hx ↦ by
        rw [Set.mem_ofPred] at hx ⊢
        rw [smul_eq_mul, mul_pow, hx, mul_zero] }
  have hle : maximalSquareZeroIdeal t ≤ sqZeroIdeal := by
    rw [maximalSquareZeroIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact genU_sq i
  exact hle hr

/-- Every element $r \in I_t$ satisfies $r \cdot r = 0$ in $R_t$. -/
theorem mul_self_eq_zero_of_mem_maximalSquareZeroIdeal {t : ℕ} {r : TruncatedPolyRing t}
    (hr : r ∈ maximalSquareZeroIdeal t) : r * r = 0 := by
  rw [← pow_two, sq_eq_zero_of_mem_maximalSquareZeroIdeal hr]

/-- Every element $r \in I_t$ satisfies $r \cdot r = 0$. -/
@[simp]
theorem ideal_mul_self_eq_zero {t : ℕ} (r : SquareZeroIdeal t) : r * r = 0 :=
  Subtype.ext (mul_self_eq_zero_of_mem_maximalSquareZeroIdeal r.2)

/-- For every $r \in I_t$, $(1 + r)^2 = 1$ in $R_t$. -/
theorem add_one_sq_eq_one_of_mem_maximalSquareZeroIdeal {t : ℕ} {r : TruncatedPolyRing t}
    (hr : r ∈ maximalSquareZeroIdeal t) : (1 + r) ^ 2 = 1 := by
  have h2 : (2 : TruncatedPolyRing t) = 0 := CharTwo.two_eq_zero
  rw [add_sq, one_pow, mul_one, h2, zero_mul, add_zero,
    sq_eq_zero_of_mem_maximalSquareZeroIdeal hr, add_zero]

/-- For every $r \in I_t$, $1 + r$ is a unit in $R_t$ (with inverse $1 + r$). -/
theorem isUnit_one_add_of_mem_maximalSquareZeroIdeal {t : ℕ} {r : TruncatedPolyRing t}
    (hr : r ∈ maximalSquareZeroIdeal t) : IsUnit (1 + r) :=
  ⟨⟨1 + r, 1 + r, by rw [← pow_two, add_one_sq_eq_one_of_mem_maximalSquareZeroIdeal hr],
    by rw [← pow_two, add_one_sq_eq_one_of_mem_maximalSquareZeroIdeal hr]⟩, rfl⟩

/-- An element $x \in R_t$ is a unit if and only if $x \notin I_t$. -/
theorem isUnit_iff_notMem_maximalSquareZeroIdeal {t : ℕ} (x : TruncatedPolyRing t) :
    IsUnit x ↔ x ∉ maximalSquareZeroIdeal t := by
  constructor
  · intro hx hmem
    have hsq : IsUnit (x ^ 2) := hx.pow 2
    rw [sq_eq_zero_of_mem_maximalSquareZeroIdeal hmem, isUnit_zero_iff] at hsq
    exact zero_ne_one hsq
  · intro hx
    have hc : (truncatedPolyRingBasis t).repr x ∅ = 1 :=
      zmod_two_eq_one_of_ne_zero ((mem_maximalSquareZeroIdeal_iff x).not.mp hx)
    have hr : x - 1 ∈ maximalSquareZeroIdeal t := by
      rw [mem_maximalSquareZeroIdeal_iff, map_sub, Finsupp.sub_apply]
      have h1 : (truncatedPolyRingBasis t).repr (1 : TruncatedPolyRing t) ∅ = 1 := by
        rw [truncatedPolyRingBasis_repr_apply, truncatedPolyRingEquivFun_one]; simp
      rw [hc, h1, sub_self]
    have hinv : 1 + (x - 1) = x := by ring
    rw [← hinv]
    exact isUnit_one_add_of_mem_maximalSquareZeroIdeal hr

/-- The ring $R_t$ is a local ring. -/
instance instIsLocalRingTruncatedPolyRing (t : ℕ) : IsLocalRing (TruncatedPolyRing t) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
    by_cases ha : a ∈ maximalSquareZeroIdeal t
    · right
      rw [isUnit_iff_notMem_maximalSquareZeroIdeal, mem_maximalSquareZeroIdeal_iff, map_sub,
        Finsupp.sub_apply]
      have ha0 : (truncatedPolyRingBasis t).repr a ∅ = 0 :=
        (mem_maximalSquareZeroIdeal_iff a).mp ha
      have h1 : (truncatedPolyRingBasis t).repr (1 : TruncatedPolyRing t) ∅ = 1 := by
        rw [truncatedPolyRingBasis_repr_apply, truncatedPolyRingEquivFun_one]; simp
      rw [ha0, h1, sub_zero]
      exact one_ne_zero
    · left
      exact (isUnit_iff_notMem_maximalSquareZeroIdeal a).mpr ha

/-- The ideal $I_t$ is the unique maximal ideal of the local ring $R_t$. -/
theorem maximalIdeal_truncatedPolyRing (t : ℕ) :
    IsLocalRing.maximalIdeal (TruncatedPolyRing t) = maximalSquareZeroIdeal t := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_notMem_maximalSquareZeroIdeal,
    not_not]

private lemma finset_prod_mem_ideal_pow {A ι : Type*} [CommRing A] (I : Ideal A)
    (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, f i ∈ I) :
    (∏ i ∈ s, f i) ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact Ideal.mul_mem_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The $t$-th ideal power $I_t^t$ is nonzero, witnessed by $\prod_{i \in \mathrm{Fin}\,t} u_i$. -/
theorem maximalSquareZeroIdeal_pow_ne_bot (t : ℕ) :
    (maximalSquareZeroIdeal t) ^ t ≠ ⊥ := by
  intro hbot
  have hmem : monomialBasisElem (Finset.univ : Finset (Fin t)) ∈
      (maximalSquareZeroIdeal t) ^ t := by
    rw [monomialBasisElem_def]
    simpa using finset_prod_mem_ideal_pow (maximalSquareZeroIdeal t)
      (Finset.univ : Finset (Fin t)) genU (fun i _ ↦ genU_mem_maximalSquareZeroIdeal i)
  rw [hbot, Ideal.mem_bot] at hmem
  exact monomialBasisElem_ne_zero Finset.univ hmem

private noncomputable def spanCardGE (t k : ℕ) : Submodule (ZMod 2) (TruncatedPolyRing t) :=
  Submodule.span (ZMod 2) {x : TruncatedPolyRing t | ∃ S : Finset (Fin t), k ≤ S.card ∧
    x = monomialBasisElem S}

private lemma mem_spanCardGE_zero {t : ℕ} (x : TruncatedPolyRing t) : x ∈ spanCardGE t 0 := by
  have hx : x = ∑ S : Finset (Fin t),
      (truncatedPolyRingEquivFun t x S) • monomialBasisElem S :=
    ((truncatedPolyRingEquivFun t).symm_apply_apply x).symm
  rw [hx]
  exact Submodule.sum_mem _ fun S _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, Nat.zero_le _, rfl⟩)

private lemma mem_spanCardGE_one_of_mem_maximalSquareZeroIdeal {t : ℕ}
    {y : TruncatedPolyRing t} (hy : y ∈ maximalSquareZeroIdeal t) : y ∈ spanCardGE t 1 := by
  have hy0 : (truncatedPolyRingBasis t).repr y ∅ = 0 :=
    (mem_maximalSquareZeroIdeal_iff y).mp hy
  have hy_sum : y = ∑ S : Finset (Fin t),
      (truncatedPolyRingEquivFun t y S) • monomialBasisElem S :=
    ((truncatedPolyRingEquivFun t).symm_apply_apply y).symm
  rw [hy_sum]
  refine Submodule.sum_mem _ fun S _ ↦ ?_
  by_cases hS : S = ∅
  · subst hS
    rw [truncatedPolyRingBasis_repr_apply] at hy0
    rw [hy0, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨S, Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS), rfl⟩)

private lemma spanCardGE_mul_spanCardGE {t k₁ k₂ : ℕ} {x y : TruncatedPolyRing t}
    (hx : x ∈ spanCardGE t k₁) (hy : y ∈ spanCardGE t k₂) :
    x * y ∈ spanCardGE t (k₁ + k₂) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T, hT, rfl⟩ := hy
      rw [monomialBasisElem_mul]
      split_ifs with hdisj
      · refine Submodule.subset_span ⟨S ∪ T, ?_, rfl⟩
        rw [Finset.card_union_of_disjoint hdisj]
        exact Nat.add_le_add hS hT
      · exact Submodule.zero_mem _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact Submodule.add_mem _ hy₁ hy₂
    | smul a y _ hy => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ a hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂
  | smul a x _ hx => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ a hx

/-- The $(t+1)$-th ideal power $I_t^{t+1}$ is zero. -/
theorem maximalSquareZeroIdeal_pow_succ_eq_bot (t : ℕ) :
    (maximalSquareZeroIdeal t) ^ (t + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hpow : ∀ k : ℕ, ∀ z ∈ (maximalSquareZeroIdeal t) ^ k, z ∈ spanCardGE t k := by
    intro k
    induction k with
    | zero => intro z _; exact mem_spanCardGE_zero z
    | succ k ih =>
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz (fun m hm n hn ↦ ?_)
        (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      exact spanCardGE_mul_spanCardGE (ih m hm)
        (mem_spanCardGE_one_of_mem_maximalSquareZeroIdeal hn)
  have hmem := hpow (t + 1) x hx
  have hbot : spanCardGE t (t + 1) = ⊥ := by
    rw [spanCardGE, Submodule.span_eq_bot]
    rintro _ ⟨S, hcard, rfl⟩
    have hle : S.card ≤ t := by simpa using Finset.card_le_univ S
    exact False.elim (Nat.not_lt_of_ge hle hcard)
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

/-- For every $k : \mathbb{N}$, $I_t^k = 0$ if and only if $t + 1 \le k$. -/
theorem maximalSquareZeroIdeal_pow_eq_bot_iff {t k : ℕ} :
    (maximalSquareZeroIdeal t) ^ k = ⊥ ↔ t + 1 ≤ k := by
  constructor
  · intro hbot
    by_contra hlt
    have hle : k ≤ t := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    apply maximalSquareZeroIdeal_pow_ne_bot (k + m)
    rw [pow_add, hbot, Ideal.bot_mul]
  · intro hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, maximalSquareZeroIdeal_pow_succ_eq_bot, Ideal.bot_mul]

/-- The least positive integer $k$ with $I_t^k = 0$ is $t + 1$. -/
theorem isLeast_pow_eq_bot_maximalSquareZeroIdeal (t : ℕ) :
    IsLeast {k : ℕ | 1 ≤ k ∧ (maximalSquareZeroIdeal t) ^ k = ⊥} (t + 1) :=
  ⟨⟨Nat.succ_pos t, maximalSquareZeroIdeal_pow_succ_eq_bot t⟩,
    fun _ hk ↦ maximalSquareZeroIdeal_pow_eq_bot_iff.mp hk.2⟩

/-- The nilpotency index of $I_t$, defined as the least positive integer $k$ such that $I_t^k = 0$,
equals $t + 1$. -/
theorem nilpotencyIndex_maximalSquareZeroIdeal (t : ℕ) :
    sInf {k : ℕ | 1 ≤ k ∧ (maximalSquareZeroIdeal t) ^ k = ⊥} = t + 1 :=
  (isLeast_pow_eq_bot_maximalSquareZeroIdeal t).csInf_eq

end SquareZeroLocalNilpotency

/-! ### Minimal dimension characterization of $I_t$ -/

section MinimalDimension

section NonUnitalProducts

variable {R : Type*} [NonUnitalCommRing R] [Module (ZMod 2) R]
  [IsScalarTower (ZMod 2) R R] [SMulCommClass (ZMod 2) R R]

private lemma fst_prod_inr_eq_zero {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (f : ι → R) :
    (∏ i ∈ S, (f i : Unitization (ZMod 2) R)).fst = 0 := by
  classical
  refine Finset.prod_induction_nonempty (fun i ↦ (f i : Unitization (ZMod 2) R))
    (fun x : Unitization (ZMod 2) R ↦ x.fst = 0)
    (fun a b ha hb ↦ by simp [ha, hb]) hS (fun i _ ↦ by simp)

/-- Product $\prod_{i \in S} u_i \in R$ of a family $u : \mathrm{Fin}\,t \to R$ over a nonempty
subset $S \subseteq \mathrm{Fin}\,t$ in a non-unital commutative $\mathbb{F}_2$-algebra $R$,
realized via the unitization `Unitization (ZMod 2) R`. -/
def nonemptyProd {t : ℕ} (u : Fin t → R) (S : NonemptySubsets t) : R :=
  (∏ i ∈ S.1, (u i : Unitization (ZMod 2) R)).snd

/-- Definitional unfolding of `nonemptyProd`. -/
theorem nonemptyProd_def {t : ℕ} (u : Fin t → R) (S : NonemptySubsets t) :
    nonemptyProd u S = (∏ i ∈ S.1, (u i : Unitization (ZMod 2) R)).snd :=
  rfl

/-- Embedding `nonemptyProd u S` into `Unitization (ZMod 2) R` equals the product of the embedded
generators over $S$. -/
theorem inr_nonemptyProd {t : ℕ} (u : Fin t → R) (S : NonemptySubsets t) :
    ((nonemptyProd u S : R) : Unitization (ZMod 2) R) =
      ∏ i ∈ S.1, (u i : Unitization (ZMod 2) R) :=
  Unitization.ext (fst_prod_inr_eq_zero S.2 u).symm rfl

/-- On a singleton $\{i\}$, `nonemptyProd u ⟨{i}, _⟩` equals `u i`. -/
@[simp, grind =]
theorem nonemptyProd_singleton {t : ℕ} (u : Fin t → R) (i : Fin t) :
    nonemptyProd u ⟨{i}, Finset.singleton_nonempty i⟩ = u i := by
  simp [nonemptyProd_def]

/-- In any square-zero commutative $\mathbb{F}_2$-algebra $R$, the subset products
$e_S = \prod_{i \in S} u_i$ satisfy $e_S e_T = e_{S \cup T}$ if $S \cap T = \emptyset$ and
$e_S e_T = 0$ otherwise. -/
theorem nonemptyProd_mul (hsq : ∀ r : R, r * r = 0) {t : ℕ} (u : Fin t → R)
    (S T : NonemptySubsets t) :
    nonemptyProd u S * nonemptyProd u T =
      if Disjoint S.1 T.1 then
        nonemptyProd u ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩
      else 0 := by
  classical
  apply Unitization.inr_injective (R := ZMod 2)
  rw [Unitization.inr_mul, inr_nonemptyProd, inr_nonemptyProd]
  split_ifs with hdisj
  · rw [inr_nonemptyProd, ← Finset.prod_union hdisj]
  · rw [Unitization.inr_zero]
    obtain ⟨k, hkS, hkT⟩ := Finset.not_disjoint_iff.mp hdisj
    rw [← Finset.mul_prod_erase S.1 (fun i ↦ (u i : Unitization (ZMod 2) R)) hkS,
      ← Finset.mul_prod_erase T.1 (fun i ↦ (u i : Unitization (ZMod 2) R)) hkT]
    have hmul :
        (u k : Unitization (ZMod 2) R) *
            (∏ i ∈ S.1.erase k, (u i : Unitization (ZMod 2) R)) *
            ((u k : Unitization (ZMod 2) R) *
              ∏ i ∈ T.1.erase k, (u i : Unitization (ZMod 2) R)) =
          ((u k : Unitization (ZMod 2) R) * (u k : Unitization (ZMod 2) R)) *
            ((∏ i ∈ S.1.erase k, (u i : Unitization (ZMod 2) R)) *
              ∏ i ∈ T.1.erase k, (u i : Unitization (ZMod 2) R)) := by ring
    rw [hmul, ← Unitization.inr_mul, hsq (u k), Unitization.inr_zero, zero_mul]

/-- The $t$-fold product $u_0 \cdots u_{t-1} \in R$ of a tuple $u : \mathrm{Fin}\,t \to R$ in a
non-unital commutative $\mathbb{F}_2$-algebra $R$ (returning $0$ for $t = 0$). -/
def nonUnitalFinProd {t : ℕ} (u : Fin t → R) : R :=
  (∏ i : Fin t, (u i : Unitization (ZMod 2) R)).snd

/-- Definitional unfolding of `nonUnitalFinProd`. -/
theorem nonUnitalFinProd_def {t : ℕ} (u : Fin t → R) :
    nonUnitalFinProd u = (∏ i : Fin t, (u i : Unitization (ZMod 2) R)).snd :=
  rfl

/-- For $t \ge 1$, `nonUnitalFinProd u` coincides with `nonemptyProd u ⟨Finset.univ, _⟩`. -/
theorem nonUnitalFinProd_eq_nonemptyProd {t : ℕ} (ht : 1 ≤ t) (u : Fin t → R) :
    nonUnitalFinProd u =
      nonemptyProd u ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩⟩ :=
  rfl

/-- For $t = 0$, `nonUnitalFinProd u` equals $0$. -/
@[simp]
theorem nonUnitalFinProd_zero (u : Fin 0 → R) : nonUnitalFinProd u = 0 := by
  simp [nonUnitalFinProd_def]

/-- Non-vanishing of some $t$-fold product $\prod_{i : \mathrm{Fin}\,t} u_i \neq 0$ in $R$ is
equivalent to nontriviality of the $\mathbb{F}_2$-linear span of all $t$-fold products
($R^t \neq 0$). -/
theorem exists_nonUnitalFinProd_ne_zero_iff_span_ne_bot (t : ℕ) :
    (∃ u : Fin t → R, nonUnitalFinProd u ≠ 0) ↔
      Submodule.span (ZMod 2) (Set.range (nonUnitalFinProd (R := R) (t := t))) ≠ ⊥ := by
  rw [ne_eq, Submodule.span_eq_bot]
  push Not
  simp [Set.mem_range]

end NonUnitalProducts

section MinimalDimensionTheorems

variable {R : Type*} [NonUnitalCommRing R] [Module (ZMod 2) R]
  [IsScalarTower (ZMod 2) R R] [SMulCommClass (ZMod 2) R R]

/-- If $R$ is a commutative square-zero $\mathbb{F}_2$-algebra and $u_1 \cdots u_t \neq 0$ for
$t \ge 1$, then the $2^t - 1$ subset products
$\{\prod_{i \in S} u_i : \emptyset \neq S \subseteq [t]\}$ are linearly independent over
$\mathbb{F}_2$. -/
theorem linearIndependent_nonemptyProd (hsq : ∀ r : R, r * r = 0) {t : ℕ} (ht : 1 ≤ t)
    {u : Fin t → R} (hu : nonUnitalFinProd u ≠ 0) :
    LinearIndependent (ZMod 2) (nonemptyProd u) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push Not at hne
  let nz : Finset (NonemptySubsets t) := Finset.univ.filter fun S ↦ c S ≠ 0
  have hnz : nz.Nonempty := by
    obtain ⟨S, hS⟩ := hne
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
  obtain ⟨S₀, hS₀mem, hmin⟩ := Finset.exists_min_image nz (fun S ↦ S.1.card) hnz
  have hcS₀_one : c S₀ = 1 :=
    zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hS₀mem).2
  have hprod_ne :
      nonemptyProd u ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩⟩ ≠ 0 := by
    rwa [← nonUnitalFinProd_eq_nonemptyProd ht u]
  by_cases hfull : S₀.1 = Finset.univ
  · have hsingle : ∀ S : NonemptySubsets t, S ≠ S₀ → c S = 0 := by
      intro S hSS₀
      by_contra hnzS
      have hcard_le : S₀.1.card ≤ S.1.card :=
        hmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hnzS⟩)
      have hsub : S.1 ⊂ S₀.1 := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hSS₀ (Subtype.ext heq)⟩
        rw [hfull]; exact Finset.subset_univ _
      exact Nat.not_lt_of_ge hcard_le (Finset.card_lt_card hsub)
    rw [Finset.sum_eq_single S₀ (fun S _ hSS₀ ↦ by rw [hsingle S hSS₀, zero_smul])
      (fun h ↦ False.elim (h (Finset.mem_univ S₀))), hcS₀_one, one_smul] at hsum
    have hS₀_univ : S₀ = ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩⟩ :=
      Subtype.ext hfull
    rw [hS₀_univ] at hsum
    exact hprod_ne hsum
  · have hcompl_ne : (Finset.univ \ S₀.1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hfull (Finset.Subset.antisymm (Finset.subset_univ _) hempty)
    let T₀ : NonemptySubsets t := ⟨Finset.univ \ S₀.1, hcompl_ne⟩
    have hmul : (∑ S : NonemptySubsets t, c S • nonemptyProd u S) * nonemptyProd u T₀ = 0 := by
      rw [hsum, zero_mul]
    rw [Finset.sum_mul] at hmul
    have hterm : ∀ S : NonemptySubsets t, S ≠ S₀ →
        (c S • nonemptyProd u S) * nonemptyProd u T₀ = 0 := by
      intro S hSS₀
      rw [smul_mul_assoc]
      by_cases hcS : c S = 0
      · rw [hcS, zero_smul]
      · have hnotdisj : ¬ Disjoint S.1 T₀.1 := by
          intro hdisj
          have hsub : S.1 ⊆ S₀.1 := fun x hx ↦ by
            by_contra hxS₀
            exact Finset.disjoint_left.mp hdisj hx
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS₀⟩)
          have hssub : S.1 ⊂ S₀.1 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hSS₀ (Subtype.ext heq)⟩
          have hcard_le : S₀.1.card ≤ S.1.card :=
            hmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcS⟩)
          exact Nat.not_lt_of_ge hcard_le (Finset.card_lt_card hssub)
        simp only [nonemptyProd_mul hsq u S T₀, hnotdisj, ↓reduceIte, smul_zero]
    rw [Finset.sum_eq_single S₀ (fun S _ hSS₀ ↦ hterm S hSS₀)
      (fun h ↦ False.elim (h (Finset.mem_univ S₀)))] at hmul
    have hdisj0 : Disjoint S₀.1 T₀.1 := disjoint_sdiff_self_right
    have hunion0 : S₀.1 ∪ T₀.1 = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    simp only [nonemptyProd_mul hsq u S₀ T₀, hdisj0, ↓reduceIte, hcS₀_one, one_smul] at hmul
    have hU : (⟨S₀.1 ∪ T₀.1, S₀.2.mono Finset.subset_union_left⟩ : NonemptySubsets t) =
        ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩⟩ :=
      Subtype.ext hunion0
    rw [hU] at hmul
    exact hprod_ne hmul

/-- If $R$ is a finite-dimensional commutative square-zero algebra over $\mathbb{F}_2$ with
$R^t \neq 0$ for $t \ge 1$, then $\dim_{\mathbb{F}_2}(R) \ge 2^t - 1$. -/
theorem finrank_ge_of_squareZero [FiniteDimensional (ZMod 2) R]
    (hsq : ∀ r : R, r * r = 0) {t : ℕ} (ht : 1 ≤ t)
    (hu : ∃ u : Fin t → R, nonUnitalFinProd u ≠ 0) :
    2 ^ t - 1 ≤ Module.finrank (ZMod 2) R := by
  obtain ⟨u, hu_ne⟩ := hu
  simpa [card_nonemptySubsets] using
    (linearIndependent_nonemptyProd hsq ht hu_ne).fintype_card_le_finrank

/-- Given a finite-dimensional commutative square-zero algebra $R$ over $\mathbb{F}_2$ of
dimension $2^t - 1$ ($t \ge 1$) and $u : \mathrm{Fin}\,t \to R$ with $u_1 \cdots u_t \neq 0$,
construct the explicit non-unital $\mathbb{F}_2$-algebra isomorphism
$R \simeqₙₐ[\mathbb{F}_2] I_t$. -/
noncomputable def minimalSquareZeroEquiv
    (hsq : ∀ r : R, r * r = 0) {t : ℕ} (ht : 1 ≤ t)
    (hdim : Module.finrank (ZMod 2) R = 2 ^ t - 1)
    {u : Fin t → R} (hu : nonUnitalFinProd u ≠ 0) :
    R ≃ₙₐ[ZMod 2] SquareZeroIdeal t :=
  have : Nonempty (NonemptySubsets t) :=
    ⟨⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩⟩⟩
  let b : Module.Basis (NonemptySubsets t) (ZMod 2) R :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_nonemptyProd hsq ht hu)
      (by rw [card_nonemptySubsets, hdim])
  let φ : R ≃ₗ[ZMod 2] SquareZeroIdeal t := b.equiv (squareZeroIdealBasis t) (Equiv.refl _)
  { toFun := φ
    invFun := φ.symm
    left_inv := φ.left_inv
    right_inv := φ.right_inv
    map_add' := φ.map_add
    map_smul' := φ.map_smul
    map_mul' := fun x y ↦ by
      have hbasis_mul : ∀ S T : NonemptySubsets t, φ (b S * b T) = φ (b S) * φ (b T) := by
        intro S T
        have hbS : b S = nonemptyProd u S := by simp [b]
        have hbT : b T = nonemptyProd u T := by simp [b]
        have hphiS : φ (b S) = idealBasisElem S := by simp [φ]
        have hphiT : φ (b T) = idealBasisElem T := by simp [φ]
        rw [hphiS, hphiT, hbS, hbT, nonemptyProd_mul hsq u S T, idealBasisElem_mul]
        split_ifs with hdisj
        · have hbU : nonemptyProd u ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩ =
              b ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩ := by simp [b]
          rw [hbU]; simp [φ]
        · exact map_zero φ
      have hleft : ∀ a : R, ∀ T : NonemptySubsets t, φ (a * b T) = φ a * φ (b T) := by
        intro a T
        have hlin : φ.toLinearMap.comp ((LinearMap.mul (ZMod 2) R).flip (b T)) =
            ((LinearMap.mul (ZMod 2) (SquareZeroIdeal t)).flip (φ (b T))).comp
              φ.toLinearMap :=
          b.ext fun S ↦ hbasis_mul S T
        exact DFunLike.congr_fun hlin a
      have hright : ∀ a c : R, φ (a * c) = φ a * φ c := by
        intro a c
        have hlin : φ.toLinearMap.comp (LinearMap.mul (ZMod 2) R a) =
            (LinearMap.mul (ZMod 2) (SquareZeroIdeal t) (φ a)).comp φ.toLinearMap :=
          b.ext fun T ↦ hleft a T
        exact DFunLike.congr_fun hlin c
      exact hright x y }

/-- Equality $\dim_{\mathbb{F}_2}(R) = 2^t - 1$ holds for a finite-dimensional commutative
square-zero $\mathbb{F}_2$-algebra $R$ with $R^t \neq 0$ ($t \ge 1$) if and only if $R$ is
isomorphic to $I_t$ as a non-unital $\mathbb{F}_2$-algebra. -/
theorem finrank_eq_iff_nonempty_nonUnitalAlgEquiv
    (hsq : ∀ r : R, r * r = 0) {t : ℕ} (ht : 1 ≤ t)
    (hu : ∃ u : Fin t → R, nonUnitalFinProd u ≠ 0) :
    Module.finrank (ZMod 2) R = 2 ^ t - 1 ↔ Nonempty (R ≃ₙₐ[ZMod 2] SquareZeroIdeal t) := by
  constructor
  · intro hdim
    obtain ⟨u, hu_ne⟩ := hu
    exact ⟨minimalSquareZeroEquiv hsq ht hdim hu_ne⟩
  · rintro ⟨e⟩
    let eLin : R ≃ₗ[ZMod 2] SquareZeroIdeal t :=
      { toFun := e
        map_add' := map_add e
        map_smul' := map_smul e
        invFun := e.symm
        left_inv := e.symm_apply_apply
        right_inv := e.apply_symm_apply }
    rw [LinearEquiv.finrank_eq eLin, finrank_squareZeroIdeal]

/-- Intended-domain witness: for every $t \ge 1$, the algebra $I_t$ itself is a
finite-dimensional commutative square-zero $\mathbb{F}_2$-algebra satisfying $I_t^t \neq 0$ and
$\dim_{\mathbb{F}_2}(I_t) = 2^t - 1$. -/
theorem squareZeroIdeal_satisfies_minimalDimension_hypotheses (t : ℕ) (ht : 1 ≤ t) :
    (∀ r : SquareZeroIdeal t, r * r = 0) ∧
      (∃ u : Fin t → SquareZeroIdeal t, nonUnitalFinProd u ≠ 0) ∧
      Module.finrank (ZMod 2) (SquareZeroIdeal t) = 2 ^ t - 1 := by
  refine ⟨ideal_mul_self_eq_zero, ?_, finrank_squareZeroIdeal t⟩
  let u : Fin t → SquareZeroIdeal t := fun i ↦ idealBasisElem ⟨{i}, Finset.singleton_nonempty i⟩
  refine ⟨u, ?_⟩
  have heq : nonUnitalFinProd u =
      idealBasisElem ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩⟩ := by
    apply Subtype.ext
    rw [nonUnitalFinProd_eq_nonemptyProd ht u]
    have hcoe : ∀ S : NonemptySubsets t,
        (nonemptyProd (R := SquareZeroIdeal t) u S : TruncatedPolyRing t) =
          monomialBasisElem S.1 := by
      intro S
      induction S using Subtype.rec with
      | mk S hS =>
        classical
        induction S using Finset.induction_on with
        | empty => simp at hS
        | @insert i S hi ih =>
          by_cases hSne : S.Nonempty
          · have hdisj : Disjoint ({i} : Finset (Fin t)) S := by simp [hi]
            have hmul := nonemptyProd_mul (R := SquareZeroIdeal t) ideal_mul_self_eq_zero u
              ⟨{i}, Finset.singleton_nonempty i⟩ ⟨S, hSne⟩
            simp only [hdisj, ↓reduceIte, nonemptyProd_singleton] at hmul
            have hS' : ({i} ∪ S) = insert i S := Finset.singleton_union _ _
            have hmul' : u i * nonemptyProd u ⟨S, hSne⟩ =
                nonemptyProd u ⟨insert i S, Finset.insert_nonempty i S⟩ := by
              convert hmul using 2
              exact Subtype.ext hS'.symm
            rw [← hmul', MulMemClass.coe_mul, ih hSne, coe_idealBasisElem]
            change monomialBasisElem {i} * monomialBasisElem S = monomialBasisElem (insert i S)
            rw [monomialBasisElem_singleton, monomialBasisElem_def, monomialBasisElem_def,
              Finset.prod_insert hi]
          · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
            subst hSe
            simp [u, nonemptyProd_singleton]
    exact hcoe _
  rw [heq]
  exact idealBasisElem_ne_zero _

end MinimalDimensionTheorems

end MinimalDimension

end Papers.arxiv_2609_13968
