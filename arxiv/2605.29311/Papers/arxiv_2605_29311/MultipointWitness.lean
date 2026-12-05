module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang, Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29311.OnePointWeierstrass

import Papers.arxiv_2605_29311.FloorCeil

/-!
# Multipoint Witness Functions, Two-Place Minimal Sets, and Index Uniqueness

This module introduces the parametrized multipoint locus $\Gamma_\lambda(Q_{l_1}, \dots, Q_{l_t})$
and explicit rational witness functions from Section 4 of `arXiv:2605.29311`, computes their
principal and pole divisors, establishes the two-place equality
$\Gamma(Q_{l_1}, Q_{l_2}) = \Gamma_\lambda(Q_{l_1}, Q_{l_2})$, and proves the index-equality
lemma for coordinates of elements of $\Gamma(Q_{l_1}, \dots, Q_{l_t})$.

## Main declarations

- `Papers.«arxiv-2605.29311».pPolyUnit`, `Papers.«arxiv-2605.29311».qPolyUnit`,
  `Papers.«arxiv-2605.29311».genYSubUnit`: units in $F^\times$ corresponding to $p_i(x)$,
  $q_j(x)$, and $y - \beta$.
- `Papers.«arxiv-2605.29311».multipointGammaParam`: the parametrized locus
  $\Gamma_\lambda(Q_{l_1}, \dots, Q_{l_t})$ indexed by an injection
  `idx : Fin t ↪ poleIndexSet s n₀`.
- `Papers.«arxiv-2605.29311».multipointBaseZ`, `Papers.«arxiv-2605.29311».multipointWitness`:
  explicit witness function $z$ and full pole-realizing unit in $F^\times$.
- `Papers.«arxiv-2605.29311».principal_multipointWitness`,
  `Papers.«arxiv-2605.29311».poles_multipointWitness`,
  `Papers.«arxiv-2605.29311».multipointGammaParam_subset_semigroup`: exact principal and pole
  divisors of the witness functions and inclusion $\Gamma_\lambda \subseteq H$.
- `Papers.«arxiv-2605.29311».multipointGamma_pair_eq_multipointGammaParam`: two-place
  characterization $\Gamma(Q_{l_1}, Q_{l_2}) = \Gamma_\lambda(Q_{l_1}, Q_{l_2})$.
- `Papers.«arxiv-2605.29311».same_param_index_of_mem_multipointGamma`: equality of the parameter
  index $i$ across all coordinates of any tuple in $\Gamma(Q_{l_1}, \dots, Q_{l_t})$.

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- Definition of $\Gamma_\lambda$ (`main_4_.tex:669–677`): `multipointGammaParam`,
  `mem_multipointGammaParam_iff`.
- Witness function and pole divisor (`main_4_.tex:539–543, 606–619, 683–706`):
  `multipointBaseZ`, `multipointWitness`, `principal_multipointWitness`, `poles_multipointWitness`,
  `multipointGammaParam_subset_semigroup`.
- `\label{Gamma_two_places}` (`main_4_.tex:593–599`):
  `multipointGamma_pair_eq_multipointGammaParam`.
- `\label{i_is_same}` (`main_4_.tex:634–639`): `same_param_index_of_mem_multipointGamma`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29311

open TauCeti

open _root_.Polynomial _root_.TauCeti.AlgebraicGeometry _root_.FunctionField.Weierstrass

/-! ### 1. Parametrized Locus `Γ_λ`, Units, and Explicit Witness Functions -/

section ParamDefs

variable {K : Type*} [Field K] {p n : ℕ} {s r : ℕ}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}

/-- The parametrized target sum `m ⌈i λ / p^n⌉ - ∑_{k ∈ I} ⌊i λ n_k / p^n⌋ d_k +
∑_{r₀ < t} ⌊i λ n_{l_{r₀}} / p^n⌋` defining `Γ_λ`. -/
def multipointSumTarget {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (lam : ℤ) (i : ℕ) : ℤ :=
  let n₀ := nZero s r pPoly qPoly nExp mExp
  (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
      ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
    (∑ k ∈ poleIndexSet s n₀,
      ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
        (placeDeg pPoly k : ℤ)) +
    ∑ r₀ : Fin t,
      ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋

/-- Unfolding of `multipointSumTarget`. -/
theorem multipointSumTarget_def {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (lam : ℤ) (i : ℕ) :
    multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
      (nExp := nExp) (mExp := mExp) idx lam i =
      (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
          ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
        (∑ k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
          ⌊(((i : ℤ) * lam *
              (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ)) +
        ∑ r₀ : Fin t,
          ⌊(((i : ℤ) * lam *
              (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋ := rfl

/-- The parametrized set `Γ_λ(Q_{l_1}, …, Q_{l_t})` of multipoint Weierstrass pole tuples. -/
def multipointGammaParam {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (lam : ℤ) :
    Set (Fin t → ℕ) :=
  let n₀ := nZero s r pPoly qPoly nExp mExp
  {a | (∀ r₀ : Fin t, 0 < a r₀) ∧
    ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : Fin t → ℤ,
      (∀ r₀ : Fin t,
        ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀) ∧
      (∑ r₀ : Fin t, j r₀ =
        multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
          (nExp := nExp) (mExp := mExp) idx lam i) ∧
      ∀ r₀ : Fin t,
        (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) -
          (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)}

/-- Unfolding of `multipointGammaParam`. -/
theorem multipointGammaParam_def {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (lam : ℤ) :
    multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
      (nExp := nExp) (mExp := mExp) idx lam =
      {a | (∀ r₀ : Fin t, 0 < a r₀) ∧
        ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : Fin t → ℤ,
          (∀ r₀ : Fin t,
            ⌈(((i : ℤ) * lam *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀) ∧
          (∑ r₀ : Fin t, j r₀ =
            multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly)
              (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx lam i) ∧
          ∀ r₀ : Fin t,
            (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) -
              (i : ℤ) * lam *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ)} := rfl

/-- Membership characterization for `multipointGammaParam`. -/
@[simp, grind =]
theorem mem_multipointGammaParam_iff {t : ℕ}
    {idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)} {lam : ℤ} {a : Fin t → ℕ} :
    a ∈ multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
      (nExp := nExp) (mExp := mExp) idx lam ↔
      (∀ r₀ : Fin t, 0 < a r₀) ∧
        ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : Fin t → ℤ,
          (∀ r₀ : Fin t,
            ⌈(((i : ℤ) * lam *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀) ∧
          (∑ r₀ : Fin t, j r₀ =
            multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly)
              (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx lam i) ∧
          ∀ r₀ : Fin t,
            (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) -
              (i : ℤ) * lam *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) := Iff.rfl

end ParamDefs

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}
variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]
variable [Fact p.Prime] [CharP K p]

section WitnessDefs

/-- The factor `p_i(x)` (`i ∈ I`) viewed as a unit in `FunctionFieldˣ`. -/
def pPolyUnit (i : ℕ) (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ :=
  Units.mk0 (algebraMap K[X] (FunctionField K L s r α pPoly qPoly nExp mExp) (pPoly i)) (by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K)]
    refine (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero ?_)
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [heq.pPoly_zero]; exact one_ne_zero
    · exact (heq.pPoly_irreducible ((mem_poleIndexSet_iff_of_ne_zero hi0).mp hi)).ne_zero)

/-- Unfolding of `pPolyUnit`. -/
theorem pPolyUnit_def (i : ℕ) (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    ((pPolyUnit (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (nExp := nExp)
        (mExp := mExp) i hi : FunctionField K L s r α pPoly qPoly nExp mExp)) =
      algebraMap K[X] (FunctionField K L s r α pPoly qPoly nExp mExp) (pPoly i) := rfl

/-- The factor `q_j(x)` (`j ∈ J`) viewed as a unit in `FunctionFieldˣ`. -/
def qPolyUnit (j : ℕ) (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) :
    (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ :=
  Units.mk0 (algebraMap K[X] (FunctionField K L s r α pPoly qPoly nExp mExp) (qPoly j)) (by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K)]
    refine (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero ?_)
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [heq.qPoly_zero]; exact one_ne_zero
    · exact (heq.qPoly_irreducible ((mem_zeroIndexSet_iff_of_ne_zero hj0).mp hj)).ne_zero)

/-- Unfolding of `qPolyUnit`. -/
theorem qPolyUnit_def (j : ℕ) (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) :
    ((qPolyUnit (p := p) (n := n) (L := L) (s := s) (α := α) (pPoly := pPoly) (nExp := nExp)
        (mExp := mExp) j hj : FunctionField K L s r α pPoly qPoly nExp mExp)) =
      algebraMap K[X] (FunctionField K L s r α pPoly qPoly nExp mExp) (qPoly j) := rfl

/-- The linear factor `genY - β` (`β ∈ rootAddSubgroup L`) viewed as a unit in `FunctionFieldˣ`. -/
def genYSubUnit (β : rootAddSubgroup L) :
    (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ :=
  Units.mk0 (genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K))
    (genY_sub_ne_zero (p := p) (n := n) β)

/-- Unfolding of `genYSubUnit`. -/
theorem genYSubUnit_def (β : rootAddSubgroup L) :
    ((genYSubUnit (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) β :
        FunctionField K L s r α pPoly qPoly nExp mExp)) =
      genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K) := rfl

/-- At `β = 0`, `genYSubUnit 0` coerces to `genY`. -/
@[simp, grind =]
theorem coe_genYSubUnit_zero :
    ((genYSubUnit (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0 :
        FunctionField K L s r α pPoly qPoly nExp mExp)) =
      genY K L s r α pPoly qPoly nExp mExp := by
  simp [genYSubUnit_def]

/-- The explicit auxiliary unit
`z = y^(-i λ) * (∏_{k ∈ J} q_k(x)^(m_k ⌈i λ / p^n⌉)) * (∏_{β ≠ 0} (y / (y - β)))^⌈i λ / p^n⌉`
in `FunctionFieldˣ`. -/
def multipointBaseZ (lam : ℤ) (i : ℕ) :
    (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ :=
  let _ : DecidableEq (rootAddSubgroup L) := Classical.decEq _
  let n₀ := nZero s r pPoly qPoly nExp mExp
  let c : ℤ := ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉
  let y₀ := genYSubUnit (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0
  y₀ ^ (-(i : ℤ) * lam) *
    (∏ k ∈ (zeroIndexSet r n₀).attach,
      (qPolyUnit (p := p) (n := n) (L := L) (s := s) (α := α) (pPoly := pPoly) (nExp := nExp)
        (mExp := mExp) k.1 k.2) ^ ((zeroMult mExp n₀ k.1 : ℤ) * c)) *
    (∏ β ∈ (Finset.univ : Finset (rootAddSubgroup L)).erase 0,
      y₀ / genYSubUnit (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) β) ^ c

/-- Unfolding of `multipointBaseZ`. -/
theorem multipointBaseZ_def (lam : ℤ) (i : ℕ) :
    multipointBaseZ (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) lam i =
      let _ : DecidableEq (rootAddSubgroup L) := Classical.decEq _
      let n₀ := nZero s r pPoly qPoly nExp mExp
      let c : ℤ := ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉
      let y₀ := genYSubUnit (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0
      y₀ ^ (-(i : ℤ) * lam) *
        (∏ k ∈ (zeroIndexSet r n₀).attach,
          (qPolyUnit (p := p) (n := n) (L := L) (s := s) (α := α) (pPoly := pPoly) (nExp := nExp)
            (mExp := mExp) k.1 k.2) ^ ((zeroMult mExp n₀ k.1 : ℤ) * c)) *
        (∏ β ∈ (Finset.univ : Finset (rootAddSubgroup L)).erase 0,
          y₀ / genYSubUnit (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
            (qPoly := qPoly) (nExp := nExp) (mExp := mExp) β) ^ c := rfl

/-- The full multipoint witness unit
`(∏_{r₀} p_{l_{r₀}}(x)^(-j_{r₀})) * (∏_{k ∈ I \ im(l)} p_k(x)^(-⌊i λ n_k / p^n⌋)) * z`
in `FunctionFieldˣ`. -/
def multipointWitness {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (lam : ℤ) (i : ℕ)
    (j : Fin t → ℤ) : (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ :=
  let n₀ := nZero s r pPoly qPoly nExp mExp
  (∏ r₀ : Fin t,
    (pPolyUnit (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      (idx r₀).1 (idx r₀).2) ^ (-j r₀)) *
  (∏ k ∈ ((poleIndexSet s n₀).attach.filter fun k ↦ ∀ r₀ : Fin t, idx r₀ ≠ k),
    (pPolyUnit (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      k.1 k.2) ^ (-⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌋)) *
  multipointBaseZ (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp) lam i

/-- Unfolding of `multipointWitness`. -/
theorem multipointWitness_def {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (lam : ℤ) (i : ℕ)
    (j : Fin t → ℤ) :
    multipointWitness (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx lam i j =
      let n₀ := nZero s r pPoly qPoly nExp mExp
      (∏ r₀ : Fin t,
        (pPolyUnit (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (nExp := nExp)
          (mExp := mExp) (idx r₀).1 (idx r₀).2) ^ (-j r₀)) *
      (∏ k ∈ ((poleIndexSet s n₀).attach.filter fun k ↦ ∀ r₀ : Fin t, idx r₀ ≠ k),
        (pPolyUnit (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (nExp := nExp)
          (mExp := mExp) k.1 k.2) ^ (-⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋)) *
      multipointBaseZ (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) lam i := rfl

/-- The `Fin t`-indexed family of totally ramified pole places `Q_{l_{r₀}}`. -/
def ramifiedPlaceTuple {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    Fin t → Place K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
  fun r₀ ↦ ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
    (idx r₀).1 (idx r₀).2

/-- Unfolding of `ramifiedPlaceTuple`. -/
@[simp, grind =]
theorem ramifiedPlaceTuple_apply {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (r₀ : Fin t) :
    ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
      idx r₀ =
      ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
        (idx r₀).1 (idx r₀).2 := rfl

/-- `ramifiedPlaceTuple idx` is injective whenever `idx` is an embedding into `poleIndexSet`. -/
theorem ramifiedPlaceTuple_injective {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    Function.Injective (ramifiedPlaceTuple (K := K) (p := p) (n := n) (L := L) (s := s) (r := r)
      (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx) :=
  fun _ _ hEq ↦ idx.injective (Subtype.ext (ramifiedPlace_injective (p := p) (n := n) _ _ hEq))

end WitnessDefs

/-! ### 2. Principal and Pole Divisors of `multipointWitness` -/

section WitnessDivisors

private lemma principal_prod_units {ι : Type*} (S : Finset ι)
    (u : ι → (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ) :
    Divisor.principal (isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r)
        (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      (∏ x ∈ S, u x) =
      ∑ x ∈ S, Divisor.principal (isFunctionField (p := p) (n := n)) (u x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Divisor.principal_one]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, Divisor.principal_mul, ih]

/-- **Principal divisor of `multipointBaseZ`**:
`(z)_F = ∑_{k ∈ J} m_k (p^n ⌈i λ / p^n⌉ - i λ) R_{k, 0} + ∑_{k ∈ I} (i λ n_k) Q_k -
(m ⌈i λ / p^n⌉) D_0`. -/
theorem principal_multipointBaseZ (lam : ℤ) (i : ℕ) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    let c : ℤ := ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉
    Divisor.principal (isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r)
        (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      (multipointBaseZ (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) lam i) =
      (∑ k ∈ (zeroIndexSet r n₀).attach,
          ((zeroMult mExp n₀ k.1 : ℤ) * (((p ^ n : ℕ) : ℤ) * c - (i : ℤ) * lam)) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0)) +
        (∑ k ∈ (poleIndexSet s n₀).attach,
          ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ)) •
            WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) k.1 k.2)) -
        ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) * c) •
          inftyConormDivisor (K := K) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
            (qPoly := qPoly) (nExp := nExp) (mExp := mExp) := by
  classical
  intro n₀ c
  let hF := isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  let D₀ := inftyConormDivisor (K := K) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  let V : Finset (rootAddSubgroup L) := Finset.univ
  have hcardV : V.card = p ^ n := by
    simpa [V] using card_rootAddSubgroup heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero
      heq.splits
  have hcard_erase : ((V.erase 0).card : ℤ) = ((p ^ n : ℕ) : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), hcardV]
    have hpos : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : p.Prime).pos
    omega
  have hm_eq : (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) =
      ∑ k ∈ (zeroIndexSet r n₀).attach,
        (zeroMult mExp n₀ k.1 : ℤ) * (zeroPlaceDeg qPoly k.1 : ℤ) := by
    rw [totalPoleOrder_def, sum_poleMult_mul_placeDeg_eq, ← Finset.sum_attach (zeroIndexSet r n₀)]
    simp [Nat.cast_sum]; rfl
  rw [multipointBaseZ_def, Divisor.principal_mul, Divisor.principal_mul, Divisor.principal_zpow,
    principal_prod_units, Divisor.principal_zpow, principal_prod_units]
  have hpart1 :
      (-(i : ℤ) * lam) • Divisor.principal hF (genYSubUnit (p := p) (n := n) 0) =
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          ((-(i : ℤ) * lam) * (zeroMult mExp n₀ k.1 : ℤ)) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0)) +
        (∑ k ∈ (poleIndexSet s n₀).attach,
          ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ)) •
            WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) k.1 k.2)) := by
    rw [genYSubUnit, principal_genY_sub (p := p) (n := n) 0, smul_sub, Finset.smul_sum,
      Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_smul, ← neg_smul]; congr 1; ring
  have hpart2 :
      ∑ k ∈ (zeroIndexSet r n₀).attach,
          Divisor.principal hF
            ((qPolyUnit (p := p) (n := n) k.1 k.2) ^ ((zeroMult mExp n₀ k.1 : ℤ) * c)) =
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          ((zeroMult mExp n₀ k.1 : ℤ) * c) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0)) +
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          ∑ β ∈ V.erase 0,
            ((zeroMult mExp n₀ k.1 : ℤ) * c) •
              WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 β)) -
        ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) * c) • D₀ := by
    have hterm : ∀ k ∈ (zeroIndexSet r n₀).attach,
        Divisor.principal hF
          ((qPolyUnit (p := p) (n := n) k.1 k.2) ^ ((zeroMult mExp n₀ k.1 : ℤ) * c)) =
        ((zeroMult mExp n₀ k.1 : ℤ) * c) •
          WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0) +
        (∑ β ∈ V.erase 0,
          ((zeroMult mExp n₀ k.1 : ℤ) * c) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 β)) -
        ((zeroMult mExp n₀ k.1 : ℤ) * (zeroPlaceDeg qPoly k.1 : ℤ) * c) • D₀ := fun k _ ↦ by
      rw [Divisor.principal_zpow, qPolyUnit, principal_qPoly (p := p) (n := n) k.1 k.2, smul_sub,
        ← Finset.add_sum_erase (s := V) _ (Finset.mem_univ (0 : rootAddSubgroup L)), smul_add,
        Finset.smul_sum, smul_smul]
      congr 2; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_smul, hm_eq, Finset.sum_mul]
  have hpart3 :
      c • (∑ β ∈ V.erase 0,
          Divisor.principal hF
            (genYSubUnit (p := p) (n := n) 0 / genYSubUnit (p := p) (n := n) β)) =
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          (c * (((p ^ n : ℕ) : ℤ) - 1) * (zeroMult mExp n₀ k.1 : ℤ)) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0)) -
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          ∑ β ∈ V.erase 0,
            ((zeroMult mExp n₀ k.1 : ℤ) * c) •
              WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 β)) := by
    have hdiv : ∀ β ∈ V.erase 0,
        Divisor.principal hF
          (genYSubUnit (p := p) (n := n) 0 / genYSubUnit (p := p) (n := n) β) =
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          (zeroMult mExp n₀ k.1 : ℤ) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0)) -
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          (zeroMult mExp n₀ k.1 : ℤ) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 β)) := fun β _ ↦ by
      rw [Divisor.principal_div, genYSubUnit, genYSubUnit,
        principal_genY_sub (p := p) (n := n) 0, principal_genY_sub (p := p) (n := n) β]
      abel
    rw [Finset.sum_congr rfl hdiv, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
      ← natCast_zsmul, hcard_erase, smul_smul, Finset.smul_sum, Finset.sum_comm,
      Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_smul, mul_comm]
  have hpart3' :
      ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ •
        (∑ β ∈ @Finset.erase _ (Classical.decEq _) Finset.univ 0,
          Divisor.principal hF
            (genYSubUnit (p := p) (n := n) 0 / genYSubUnit (p := p) (n := n) β)) =
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          (c * (((p ^ n : ℕ) : ℤ) - 1) * (zeroMult mExp n₀ k.1 : ℤ)) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0)) -
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          ∑ β ∈ V.erase 0,
            ((zeroMult mExp n₀ k.1 : ℤ) * c) •
              WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 β)) := by
    convert hpart3 using 2
    exact Finset.sum_congr (by ext; simp [V]) fun _ _ ↦ rfl
  rw [hpart1, hpart2, hpart3']
  have hcombine :
      (∑ k ∈ (zeroIndexSet r n₀).attach,
          ((-(i : ℤ) * lam) * (zeroMult mExp n₀ k.1 : ℤ)) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) (L := L) (α := α) k.1 k.2 0)) +
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          ((zeroMult mExp n₀ k.1 : ℤ) * c) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) (L := L) (α := α) k.1 k.2 0)) +
        (∑ k ∈ (zeroIndexSet r n₀).attach,
          (c * (((p ^ n : ℕ) : ℤ) - 1) * (zeroMult mExp n₀ k.1 : ℤ)) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) (L := L) (α := α) k.1 k.2 0)) =
      ∑ k ∈ (zeroIndexSet r n₀).attach,
        ((zeroMult mExp n₀ k.1 : ℤ) * (((p ^ n : ℕ) : ℤ) * c - (i : ℤ) * lam)) •
          WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) (L := L) (α := α) k.1 k.2 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, ← add_smul]
    congr 1; ring
  change _ = _ - _ • D₀
  rw [← hcombine]; abel

/-- **Principal divisor of `multipointWitness`**: under `d_{l_{r₀}} = 1` and the
`multipointSumTarget` sum condition, the `D_0` terms cancel completely and
`(w)_F = ∑_{k ∈ J} m_k (p^n ⌈i λ / p^n⌉ - i λ) R_{k, 0} +
  ∑_{k ∈ I \ im(l)} (i λ n_k - p^n ⌊i λ n_k / p^n⌋) Q_k -
  ∑_{r₀} (j_{r₀} p^n - i λ n_{l_{r₀}}) Q_{l_{r₀}}`. -/
theorem principal_multipointWitness {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1) (lam : ℤ) (i : ℕ) (j : Fin t → ℤ)
    (hsum : ∑ r₀ : Fin t, j r₀ =
      multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx lam i) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    let c : ℤ := ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉
    Divisor.principal (isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r)
        (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      (multipointWitness (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx lam i j) =
      (∑ k ∈ (zeroIndexSet r n₀).attach,
          ((zeroMult mExp n₀ k.1 : ℤ) * (((p ^ n : ℕ) : ℤ) * c - (i : ℤ) * lam)) •
            WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0)) +
        (∑ k ∈ ((poleIndexSet s n₀).attach.filter fun k ↦ ∀ r₀ : Fin t, idx r₀ ≠ k),
          ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) -
            ((p ^ n : ℕ) : ℤ) *
              ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋) •
            WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) k.1 k.2)) -
        ∑ r₀ : Fin t,
          (j r₀ * ((p ^ n : ℕ) : ℤ) - (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) •
            WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) := by
  intro n₀ c
  let hF := isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  let D₀ := inftyConormDivisor (K := K) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  let S₁ : Finset {x // x ∈ poleIndexSet s n₀} := Finset.univ.map idx
  let S₂ : Finset {x // x ∈ poleIndexSet s n₀} :=
    (poleIndexSet s n₀).attach.filter fun k ↦ ∀ r₀ : Fin t, idx r₀ ≠ k
  have hS₂_eq : S₂ = (poleIndexSet s n₀).attach \ S₁ := by
    ext k
    simp only [S₂, S₁, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ,
      true_and, not_exists]
  have hpart_I : ∀ f : {x // x ∈ poleIndexSet s n₀} → Divisor K
      (FunctionField K L s r α pPoly qPoly nExp mExp),
      ∑ k ∈ (poleIndexSet s n₀).attach, f k = (∑ r₀ : Fin t, f (idx r₀)) + ∑ k ∈ S₂, f k := by
    intro f
    have hsub : S₁ ⊆ (poleIndexSet s n₀).attach := fun k _ ↦ Finset.mem_attach _ k
    rw [hS₂_eq, ← Finset.sum_sdiff hsub, add_comm, Finset.sum_map]
  have hpart_Z : ∀ f : {x // x ∈ poleIndexSet s n₀} → ℤ,
      ∑ k ∈ (poleIndexSet s n₀).attach, f k = (∑ r₀ : Fin t, f (idx r₀)) + ∑ k ∈ S₂, f k := by
    intro f
    have hsub : S₁ ⊆ (poleIndexSet s n₀).attach := fun k _ ↦ Finset.mem_attach _ k
    rw [hS₂_eq, ← Finset.sum_sdiff hsub, add_comm, Finset.sum_map]
  rw [multipointWitness_def, Divisor.principal_mul, Divisor.principal_mul, principal_prod_units,
    principal_prod_units, principal_multipointBaseZ (p := p) (n := n) lam i]
  have hP1 :
      ∑ r₀ : Fin t, Divisor.principal hF
          ((pPolyUnit (p := p) (n := n) (idx r₀).1 (idx r₀).2) ^ (-j r₀)) =
        (∑ r₀ : Fin t, (-(j r₀ * ((p ^ n : ℕ) : ℤ))) •
          WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2)) +
        (∑ r₀ : Fin t, j r₀) • D₀ := by
    have ht : ∀ r₀ : Fin t, Divisor.principal hF
        ((pPolyUnit (p := p) (n := n) (idx r₀).1 (idx r₀).2) ^ (-j r₀)) =
        (-(j r₀ * ((p ^ n : ℕ) : ℤ))) •
          WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) +
        j r₀ • D₀ := fun r₀ ↦ by
      rw [Divisor.principal_zpow, pPolyUnit,
        principal_pPoly (p := p) (n := n) (idx r₀).1 (idx r₀).2, hd r₀, Nat.cast_one, one_zsmul,
        smul_sub, smul_smul, neg_smul, sub_neg_eq_add]
      congr 1; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun r₀ _ ↦ ht r₀, Finset.sum_add_distrib, Finset.sum_smul]
  have hP2 :
      ∑ k ∈ S₂, Divisor.principal hF
          ((pPolyUnit (p := p) (n := n) k.1 k.2) ^
            (-⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋)) =
        (∑ k ∈ S₂, (-(((p ^ n : ℕ) : ℤ) *
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋)) •
          WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) k.1 k.2)) +
        (∑ k ∈ S₂,
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
            (placeDeg pPoly k.1 : ℤ)) • D₀ := by
    have ht : ∀ k ∈ S₂, Divisor.principal hF
        ((pPolyUnit (p := p) (n := n) k.1 k.2) ^
          (-⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋)) =
        (-(((p ^ n : ℕ) : ℤ) *
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋)) •
          WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) k.1 k.2) +
        (⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
            (placeDeg pPoly k.1 : ℤ)) • D₀ := fun k _ ↦ by
      rw [Divisor.principal_zpow, pPolyUnit, principal_pPoly (p := p) (n := n) k.1 k.2, smul_sub,
        smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_smul]
  have hD0_coeff :
      (∑ r₀ : Fin t, j r₀) +
        (∑ k ∈ S₂,
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
            (placeDeg pPoly k.1 : ℤ)) -
        (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) * c = 0 := by
    have hsplit := hpart_Z fun k ↦
      ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
        (placeDeg pPoly k.1 : ℤ)
    have hattach : ∑ k ∈ (poleIndexSet s n₀).attach,
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
          (placeDeg pPoly k.1 : ℤ) =
        ∑ k ∈ poleIndexSet s n₀,
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
            (placeDeg pPoly k : ℤ) :=
      Finset.sum_attach (poleIndexSet s n₀) fun k ↦
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
          (placeDeg pPoly k : ℤ)
    have hS1 : ∑ r₀ : Fin t,
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
          (placeDeg pPoly (idx r₀).1 : ℤ) =
        ∑ r₀ : Fin t,
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ :=
      Finset.sum_congr rfl fun r₀ _ ↦ by rw [hd r₀, Nat.cast_one, mul_one]
    rw [hsum, multipointSumTarget_def]
    linarith [hsplit, hattach, hS1]
  have hD0_zero :
      (∑ r₀ : Fin t, j r₀) • D₀ +
        (∑ k ∈ S₂,
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
            (placeDeg pPoly k.1 : ℤ)) • D₀ -
        ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) * c) • D₀ = 0 := by
    rw [← add_smul, ← sub_smul, hD0_coeff, zero_smul]
  let Qp : {x // x ∈ poleIndexSet s n₀} → Place K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
    fun k ↦ ramifiedPlace (p := p) (n := n) (L := L) (α := α) k.1 k.2
  let R₀ : {x // x ∈ zeroIndexSet r n₀} → Place K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
    fun k ↦ splitZeroPlace (p := p) (n := n) (L := L) (α := α) k.1 k.2 0
  have hQ_S1 :
      (∑ r₀ : Fin t, (-(j r₀ * ((p ^ n : ℕ) : ℤ))) • WeilDivisor.ofPoint (Qp (idx r₀))) +
        (∑ r₀ : Fin t, ((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) •
          WeilDivisor.ofPoint (Qp (idx r₀))) =
        -(∑ r₀ : Fin t,
          (j r₀ * ((p ^ n : ℕ) : ℤ) - (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) •
            WeilDivisor.ofPoint (Qp (idx r₀))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r₀ _ ↦ by rw [← add_smul, ← neg_smul]; congr 1; ring
  have hQ_S2 :
      (∑ k ∈ S₂, (-(((p ^ n : ℕ) : ℤ) *
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋)) •
          WeilDivisor.ofPoint (Qp k)) +
        (∑ k ∈ S₂, ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ)) •
          WeilDivisor.ofPoint (Qp k)) =
        ∑ k ∈ S₂,
          ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) -
            ((p ^ n : ℕ) : ℤ) *
              ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋) •
            WeilDivisor.ofPoint (Qp k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul]; congr 1; ring
  change (∑ r₀ : Fin t, Divisor.principal hF
        ((pPolyUnit (p := p) (n := n) (idx r₀).1 (idx r₀).2) ^ (-j r₀))) +
      (∑ k ∈ S₂, Divisor.principal hF
        ((pPolyUnit (p := p) (n := n) k.1 k.2) ^
          (-⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋))) +
      ((∑ k ∈ (zeroIndexSet r n₀).attach,
          ((zeroMult mExp n₀ k.1 : ℤ) * (((p ^ n : ℕ) : ℤ) * c - (i : ℤ) * lam)) •
            WeilDivisor.ofPoint (R₀ k)) +
        (∑ k ∈ (poleIndexSet s n₀).attach,
          ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ)) • WeilDivisor.ofPoint (Qp k)) -
        ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) * c) • D₀) = _
  rw [hP1, hP2, hpart_I fun k ↦
      ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ)) • WeilDivisor.ofPoint (Qp k)]
  have hrearr :
      ((∑ r₀ : Fin t, (-(j r₀ * ((p ^ n : ℕ) : ℤ))) • WeilDivisor.ofPoint (Qp (idx r₀))) +
        (∑ r₀ : Fin t, j r₀) • D₀) +
      ((∑ k ∈ S₂, (-(((p ^ n : ℕ) : ℤ) *
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋)) •
          WeilDivisor.ofPoint (Qp k)) +
        (∑ k ∈ S₂,
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
            (placeDeg pPoly k.1 : ℤ)) • D₀) +
      ((∑ k ∈ (zeroIndexSet r n₀).attach,
          ((zeroMult mExp n₀ k.1 : ℤ) * (((p ^ n : ℕ) : ℤ) * c - (i : ℤ) * lam)) •
            WeilDivisor.ofPoint (R₀ k)) +
        ((∑ r₀ : Fin t, ((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) •
            WeilDivisor.ofPoint (Qp (idx r₀))) +
          ∑ k ∈ S₂, ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ)) •
            WeilDivisor.ofPoint (Qp k)) -
        ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) * c) • D₀) =
      (∑ k ∈ (zeroIndexSet r n₀).attach,
          ((zeroMult mExp n₀ k.1 : ℤ) * (((p ^ n : ℕ) : ℤ) * c - (i : ℤ) * lam)) •
            WeilDivisor.ofPoint (R₀ k)) +
        ((∑ k ∈ S₂, (-(((p ^ n : ℕ) : ℤ) *
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋)) •
            WeilDivisor.ofPoint (Qp k)) +
          ∑ k ∈ S₂, ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ)) •
            WeilDivisor.ofPoint (Qp k)) +
        ((∑ r₀ : Fin t, (-(j r₀ * ((p ^ n : ℕ) : ℤ))) • WeilDivisor.ofPoint (Qp (idx r₀))) +
          ∑ r₀ : Fin t, ((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) •
            WeilDivisor.ofPoint (Qp (idx r₀))) +
        ((∑ r₀ : Fin t, j r₀) • D₀ +
          (∑ k ∈ S₂,
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly k.1 : ℤ)) • D₀ -
          ((totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) * c) • D₀) := by abel
  rw [hrearr, hQ_S2, hQ_S1, hD0_zero, add_zero, ← sub_eq_add_neg]

/-- **Pole divisor of `multipointWitness`**: for every parameter tuple `(i, j)` satisfying the
lower bounds and sum condition of `Γ_λ`,
`(multipointWitness idx lam i j)_∞ = ∑_{r₀} (j_{r₀} p^n - i λ n_{l_{r₀}}) Q_{l_{r₀}}`. -/
theorem poles_multipointWitness {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1) (lam : ℤ) (i : ℕ) (j : Fin t → ℤ)
    (hlo : ∀ r₀ : Fin t,
      ⌈(((i : ℤ) * lam *
          (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀)
    (hsum : ∑ r₀ : Fin t, j r₀ =
      multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx lam i) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    Divisor.poles (isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      (multipointWitness (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx lam i j) =
      ∑ r₀ : Fin t,
        (j r₀ * ((p ^ n : ℕ) : ℤ) - (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) •
          WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) := by
  intro n₀
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  let hF := isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  let c : ℤ := ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉
  let S₂ := (poleIndexSet s n₀).attach.filter fun k ↦ ∀ r₀ : Fin t, idx r₀ ≠ k
  let Dpos₁ : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
    ∑ k ∈ (zeroIndexSet r n₀).attach,
      ((zeroMult mExp n₀ k.1 : ℤ) * (((p ^ n : ℕ) : ℤ) * c - (i : ℤ) * lam)) •
        WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0)
  let Dpos₂ : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
    ∑ k ∈ S₂,
      ((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) -
        ((p ^ n : ℕ) : ℤ) *
          ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋) •
        WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) k.1 k.2)
  let Dneg : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
    ∑ r₀ : Fin t,
      (j r₀ * ((p ^ n : ℕ) : ℤ) - (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) •
        WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2)
  have hDpos₁_nn : 0 ≤ Dpos₁ := Finset.sum_nonneg fun k _ ↦ zsmul_nonneg
    (WeilDivisor.ofPoint_nonneg _)
    (mul_nonneg (Int.natCast_nonneg _)
      (sub_nonneg.mpr (FloorCeil.le_natCast_mul_ceil_intCast_div hN ((i : ℤ) * lam))))
  have hDpos₂_nn : 0 ≤ Dpos₂ := Finset.sum_nonneg fun k _ ↦ zsmul_nonneg
    (WeilDivisor.ofPoint_nonneg _)
    (sub_nonneg.mpr (FloorCeil.natCast_mul_floor_intCast_div_le hN _))
  have hDneg_nn : 0 ≤ Dneg := Finset.sum_nonneg fun r₀ _ ↦ zsmul_nonneg
    (WeilDivisor.ofPoint_nonneg _) (by
      have hc := FloorCeil.le_natCast_mul_ceil_intCast_div hN
        ((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ))
      have hm := mul_le_mul_of_nonneg_left (hlo r₀) (Int.natCast_nonneg (p ^ n))
      linarith)
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_poles, ← Divisor.coeff_principal hF,
    principal_multipointWitness (p := p) (n := n) idx hd lam i j hsum]
  change max (-(Dpos₁ + Dpos₂ - Dneg).coeff Q) 0 = Dneg.coeff Q
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add]
  have h1 := WeilDivisor.coeff_le_coeff hDpos₁_nn Q
  have h2 := WeilDivisor.coeff_le_coeff hDpos₂_nn Q
  have h3 := WeilDivisor.coeff_le_coeff hDneg_nn Q
  rw [WeilDivisor.coeff_zero] at h1 h2 h3
  by_cases hQ : ∃ r₀ : Fin t, Q = ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2
  · obtain ⟨r₀, rfl⟩ := hQ
    have hD1_zero : Dpos₁.coeff (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) = 0 := by
      dsimp only [Dpos₁]
      rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      change _ * (WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) k.1 k.2 0)).coeff _ = 0
      rw [WeilDivisor.coeff_ofPoint_of_ne, mul_zero]
      exact fun hEq ↦ basePolePlace_ne_baseZeroPlace heq (idx r₀).2 k.2
        (by rw [← restrict_ramifiedPlace (idx r₀).1 (idx r₀).2, hEq, restrict_splitZeroPlace])
    have hD2_zero : Dpos₂.coeff (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) = 0 := by
      dsimp only [Dpos₂]
      rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      change _ * (WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) k.1 k.2)).coeff _ = 0
      rw [WeilDivisor.coeff_ofPoint_of_ne, mul_zero]
      intro hEq
      exact (Finset.mem_filter.mp hk).2 r₀
        (Subtype.ext (ramifiedPlace_injective (p := p) (n := n) (idx r₀).2 k.2 hEq))
    rw [hD1_zero, hD2_zero]; omega
  · push Not at hQ
    have hD3_zero : Dneg.coeff Q = 0 := by
      dsimp only [Dneg]
      rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun r₀ _ ↦ ?_
      change _ * (WeilDivisor.ofPoint _).coeff Q = 0
      rw [WeilDivisor.coeff_ofPoint_of_ne (hQ r₀), mul_zero]
    rw [hD3_zero]; omega

/-- Every tuple in `Γ_λ(Q_{l_1}, …, Q_{l_t})` belongs to `H(Q_{l_1}, …, Q_{l_t})`, realized by
`multipointWitness`. -/
theorem multipointGammaParam_subset_semigroup {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1) (lam : ℤ) :
    multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
      (nExp := nExp) (mExp := mExp) idx lam ⊆
      multipointWeierstrassSemigroup
        (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx) := by
  rintro a ⟨-, i, -, j, hlo, hsum, ha⟩
  rw [mem_multipointWeierstrassSemigroup_iff]
  refine ⟨multipointWitness (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx lam i j, ?_⟩
  rw [poles_multipointWitness (p := p) (n := n) idx hd lam i j hlo hsum,
    multipointWeierstrassDivisor_def]
  exact Finset.sum_congr rfl fun r₀ _ ↦ by rw [ha r₀]; rfl

end WitnessDivisors

/-! ### 3. Two-Place Minimal Generating Set (`\label{Gamma_two_places}`) -/

section TwoPlaces

/-- **Two-place minimal generating set**: for any two distinct totally ramified rational pole
places `Q_{l_1}, Q_{l_2}` (`d_{l_1} = d_{l_2} = 1`) and any integer `lam` with
`Int.gcd (p : ℤ) lam = 1`, `Γ(Q_{l_1}, Q_{l_2}) = Γ_λ(Q_{l_1}, Q_{l_2})`. -/
theorem multipointGamma_pair_eq_multipointGammaParam
    (idx : Fin 2 ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin 2, placeDeg pPoly (idx r₀).1 = 1)
    {lam : ℤ} (hlam : Int.gcd (p : ℤ) lam = 1) :
    multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx) =
      multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx lam := by
  let n₀ := nZero s r pPoly qPoly nExp mExp
  let hF := isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  let Q₁ := ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
    (idx 0).1 (idx 0).2
  let Q₂ := ramifiedPlace (p := p) (n := n) (L := L) (α := α) (qPoly := qPoly) (mExp := mExp)
    (idx 1).1 (idx 1).2
  have htuple : ramifiedPlaceTuple (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx = ![Q₁, Q₂] := by
    ext r₀; fin_cases r₀ <;> rfl
  have hQ12 : Q₁ ≠ Q₂ := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := idx.injective (Subtype.ext (ramifiedPlace_injective _ _ h))
    exact absurd h01 (by decide)
  have hdeg1 : Q₁.degree = 1 := (degree_ramifiedPlace _ _).trans (hd 0)
  have hdeg2 : Q₂.degree = 1 := (degree_ramifiedPlace _ _).trans (hd 1)
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hcf : ∀ (r₀ : Fin 2) {i : ℕ}, i ∈ Finset.Icc 1 (p ^ n - 1) →
      ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ = 1 := fun r₀ {i} hi ↦ by
    have hi_b := Finset.mem_Icc.mp hi
    have hgcd : Int.gcd (lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) ((p ^ n : ℕ) : ℤ) = 1 := by
      have hc1 : Nat.Coprime lam.natAbs p := Nat.coprime_comm.mp hlam
      have hc2 : Nat.Coprime (poleMult nExp n₀ (idx r₀).1) p := poleMult_coprime heq (idx r₀).2
      rw [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        ← Nat.coprime_iff_gcd_eq_one]
      exact (hc1.mul_left hc2).pow_right n
    simpa only [mul_assoc] using
      FloorCeil.ceil_sub_floor_natCast_mul_div_of_gcd_eq_one hi_b.1 (by omega : i < p ^ n) hgcd
  rw [htuple]
  symm
  refine eq_multipointGamma_pair_of_bijOn hF hQ12 hdeg1 hdeg2 ?_ ?_ ?_
  · intro a ha
    have haH : a ∈ multipointWeierstrassSemigroup hF ![Q₁, Q₂] :=
      htuple ▸ multipointGammaParam_subset_semigroup (p := p) (n := n) idx hd lam ha
    obtain ⟨-, i, hi, j, hlo, hsum, ha_eq⟩ := ha
    rw [Fin.sum_univ_two, multipointSumTarget_def, Fin.sum_univ_two] at hsum
    have hgap1 : Q₁.IsGap (a 0) :=
      (isGap_ramifiedPlace_iff_exists_param (idx 0).2 (hd 0) hlam (a 0)).mpr
        ⟨i, hi, j 0, hlo 0, by linarith [hlo 1, hcf 1 hi], ha_eq 0⟩
    have hgap2 : Q₂.IsGap (a 1) :=
      (isGap_ramifiedPlace_iff_exists_param (idx 1).2 (hd 1) hlam (a 1)).mpr
        ⟨i, hi, j 1, hlo 1, by linarith [hlo 0, hcf 0 hi], ha_eq 1⟩
    exact ⟨haH, hgap1, hgap2⟩
  · refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ h0 ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨-, i, hi, j, hlo, hsum, ha_eq⟩ := ha
      rw [Fin.sum_univ_two, multipointSumTarget_def, Fin.sum_univ_two] at hsum
      exact (isGap_ramifiedPlace_iff_exists_param (idx 0).2 (hd 0) hlam (a 0)).mpr
        ⟨i, hi, j 0, hlo 0, by linarith [hlo 1, hcf 1 hi], ha_eq 0⟩
    · dsimp only at h0
      obtain ⟨-, i₁, hi₁, j₁, -, hsum₁, ha₁_eq⟩ := ha₁
      obtain ⟨-, i₂, hi₂, j₂, -, hsum₂, ha₂_eq⟩ := ha₂
      obtain ⟨rfl, hj0⟩ := gap_param_unique (K := K) (p := p) (n := n) (L := L) (α := α)
        (idx 0).2 hlam hi₁ hi₂ (by rw [← ha₁_eq 0, ← ha₂_eq 0, h0])
      rw [Fin.sum_univ_two] at hsum₁ hsum₂
      have hj1 : j₁ 1 = j₂ 1 := by linarith
      ext r₀; fin_cases r₀
      · exact h0
      · exact Nat.cast_injective (R := ℤ)
          (by change (a₁ 1 : ℤ) = (a₂ 1 : ℤ); rw [ha₁_eq 1, ha₂_eq 1, hj1])
    · obtain ⟨i, hi, j₀, hlo₀, hhi₀, hx_eq⟩ :=
        (isGap_ramifiedPlace_iff_exists_param (idx 0).2 (hd 0) hlam x).mp hx
      let j₁ : ℤ := multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly)
          (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx lam i - j₀
      have hj₁_lo :
          ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌉ ≤ j₁ := by
        dsimp only [j₁]; rw [multipointSumTarget_def, Fin.sum_univ_two]; linarith [hcf 1 hi]
      have hval₁_pos : 0 < j₁ * ((p ^ n : ℕ) : ℤ) -
          (i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ) := by
        have hle := mul_le_mul_of_nonneg_left hj₁_lo (Int.natCast_nonneg (p ^ n))
        have hc1 := hcf 1 hi
        have hcl_ge : (((p ^ n : ℕ) : ℤ)) *
            ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌉ >
            (i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ) := by
          have := FloorCeil.le_natCast_mul_ceil_intCast_div hN
            ((i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ))
          have hnot_eq : ((p ^ n : ℕ) : ℤ) *
              ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌉ ≠
              (i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ) := fun hEq ↦ by
            have hdvd : ((p ^ n : ℕ) : ℤ) ∣
                (i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ) := ⟨_, hEq.symm⟩
            have h0 := FloorCeil.ceil_sub_floor_intCast_div_natCast_of_dvd hN hdvd
            omega
          omega
        linarith
      let y : ℕ := (j₁ * ((p ^ n : ℕ) : ℤ) -
        (i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ)).toNat
      have hy_cast : (y : ℤ) = j₁ * ((p ^ n : ℕ) : ℤ) -
          (i : ℤ) * lam * (poleMult nExp n₀ (idx 1).1 : ℤ) := Int.toNat_of_nonneg hval₁_pos.le
      refine ⟨![x, y], ⟨fun r₀ ↦ ?_, i, hi, ![j₀, j₁], fun r₀ ↦ ?_, ?_, fun r₀ ↦ ?_⟩, rfl⟩
      · fin_cases r₀
        · exact Nat.pos_of_ne_zero fun hx0 ↦
            (Q₁.isGap_iff_not_isPoleNumber 0).mp (hx0 ▸ hx) Q₁.isPoleNumber_zero
        · exact Int.natCast_pos.mp (hy_cast ▸ hval₁_pos)
      · fin_cases r₀ <;> assumption
      · simp [Fin.sum_univ_two, j₁]
      · fin_cases r₀ <;> assumption
  · intro a₁ ha₁ a₂ ha₂ h1
    dsimp only at h1
    obtain ⟨-, i₁, hi₁, j₁, -, hsum₁, ha₁_eq⟩ := ha₁
    obtain ⟨-, i₂, hi₂, j₂, -, hsum₂, ha₂_eq⟩ := ha₂
    obtain ⟨rfl, hj1⟩ := gap_param_unique (K := K) (p := p) (n := n) (L := L) (α := α)
      (idx 1).2 hlam hi₁ hi₂ (by rw [← ha₁_eq 1, ← ha₂_eq 1, h1])
    rw [Fin.sum_univ_two] at hsum₁ hsum₂
    have hj0 : j₁ 0 = j₂ 0 := by linarith
    ext r₀; fin_cases r₀
    · exact Nat.cast_injective (R := ℤ)
        (by change (a₁ 0 : ℤ) = (a₂ 0 : ℤ); rw [ha₁_eq 0, ha₂_eq 0, hj0])
    · exact h1

end TwoPlaces

/-! ### 4. Index Equality Across Coordinates (`\label{i_is_same}`) -/

section SameIndex

/-- **Parameter-index equality across coordinates**: for `2 ≤ t`, rational pole places
`Q_{l_1}, …, Q_{l_t}` (`d_{l_k} = 1`), and `Int.gcd (p : ℤ) lam = 1`, if
`a ∈ Γ(Q_{l_1}, …, Q_{l_t})` has each coordinate represented as
`a r₀ = j r₀ * p ^ n - i r₀ * lam * n_{l_{r₀}}` with `1 ≤ i r₀ ≤ p ^ n - 1`, then
`i r₀ = i r₁` for all `r₀, r₁ : Fin t`. -/
theorem same_param_index_of_mem_multipointGamma {t : ℕ} (ht : 2 ≤ t)
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1)
    {lam : ℤ} (hlam : Int.gcd (p : ℤ) lam = 1)
    {a : Fin t → ℕ}
    (ha : a ∈ multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
      (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx))
    {i : Fin t → ℕ} (hi : ∀ r₀ : Fin t, i r₀ ∈ Finset.Icc 1 (p ^ n - 1))
    {j : Fin t → ℤ}
    (ha_eq : ∀ r₀ : Fin t, (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) -
      (i r₀ : ℤ) * lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ))
    (r₀ r₁ : Fin t) : i r₀ = i r₁ := by
  classical
  let n₀ := nZero s r pPoly qPoly nExp mExp
  let hF := isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  by_contra hne_i
  have hne_r : r₀ ≠ r₁ := fun h ↦ hne_i (congrArg i h)
  have hdeg : ∀ r : Fin t,
      (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx r).degree = 1 :=
    fun r ↦ (degree_ramifiedPlace _ _).trans (hd r)
  have hdim_all := ((mem_multipointGamma_iff_dim hF ht
    (ramifiedPlaceTuple_injective idx) hdeg a).mp ha).2
  obtain ⟨hdim_r0, hdim_r01⟩ := hdim_all r₀ r₁ hne_r
  obtain ⟨hdim_r1, -⟩ := hdim_all r₁ r₀ hne_r.symm
  -- Rewrite the four divisors as `∑ r, coeff r • Q_{l_r}`
  let P : Fin t → Place K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
    ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx
  let aZ : Fin t → ℤ := fun r ↦ (a r : ℤ)
  let aZ0 : Fin t → ℤ := fun r ↦ if r = r₀ then (a r : ℤ) - 1 else (a r : ℤ)
  let aZ1 : Fin t → ℤ := fun r ↦ if r = r₁ then (a r : ℤ) - 1 else (a r : ℤ)
  let aZ01 : Fin t → ℤ := fun r ↦
    if r = r₀ ∨ r = r₁ then (a r : ℤ) - 1 else (a r : ℤ)
  have hdiv_A : multipointWeierstrassDivisor P a =
      ∑ r : Fin t, aZ r • WeilDivisor.ofPoint (P r) :=
    multipointWeierstrassDivisor_def P a
  have hdiv_sub_single : ∀ q : Fin t,
      multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P q) =
        ∑ r : Fin t, (if r = q then (a r : ℤ) - 1 else (a r : ℤ)) • WeilDivisor.ofPoint (P r) :=
      fun q ↦ by
    rw [hdiv_A, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    simp only [↓reduceIte, sub_smul, one_smul]
    have hrest : ∑ r ∈ Finset.univ.erase q,
        (if r = q then (a r : ℤ) - 1 else (a r : ℤ)) • WeilDivisor.ofPoint (P r) =
        ∑ r ∈ Finset.univ.erase q, aZ r • WeilDivisor.ofPoint (P r) :=
      Finset.sum_congr rfl fun r hr ↦ by simp [aZ, (Finset.mem_erase.mp hr).1]
    rw [hrest]; abel
  have hdiv_A0 : multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P r₀) =
      ∑ r : Fin t, aZ0 r • WeilDivisor.ofPoint (P r) :=
    hdiv_sub_single r₀
  have hdiv_A1 : multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P r₁) =
      ∑ r : Fin t, aZ1 r • WeilDivisor.ofPoint (P r) :=
    hdiv_sub_single r₁
  have hdiv_A01 : multipointWeierstrassDivisor P a -
      WeilDivisor.ofPoint (P r₀) - WeilDivisor.ofPoint (P r₁) =
      ∑ r : Fin t, aZ01 r • WeilDivisor.ofPoint (P r) := by
    rw [hdiv_A0, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
    have h1 : aZ0 r₁ = (a r₁ : ℤ) := by simp [aZ0, hne_r.symm]
    have h2 : aZ01 r₁ = (a r₁ : ℤ) - 1 := by simp [aZ01]
    rw [h1, h2, sub_smul, one_smul]
    have hrest : ∑ r ∈ Finset.univ.erase r₁, aZ01 r • WeilDivisor.ofPoint (P r) =
        ∑ r ∈ Finset.univ.erase r₁, aZ0 r • WeilDivisor.ofPoint (P r) :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hne1 := (Finset.mem_erase.mp hr).1
        simp [aZ01, aZ0, hne1]
    rw [hrest]; abel
  -- Unique residue `u₀, u₁ < p ^ n` where `a r₀ - u₀ n_{l_{r₀}} ≡ 0` and `a r₁ - u₁ n_{l_{r₁}} ≡ 0`
  obtain ⟨u₀, ⟨hu₀_lt, hu₀_dvd⟩, hu₀_uniq⟩ :=
    existsUnique_lt_pow_and_dvd_sub_poleMult (K := K) (p := p) (n := n) (L := L) (α := α)
      (idx r₀).2 (a r₀ : ℤ)
  obtain ⟨u₁, ⟨hu₁_lt, hu₁_dvd⟩, hu₁_uniq⟩ :=
    existsUnique_lt_pow_and_dvd_sub_poleMult (K := K) (p := p) (n := n) (L := L) (α := α)
      (idx r₁).2 (a r₁ : ℤ)
  have hu_mod : ∀ (q : Fin t) {u : ℕ},
      ((p ^ n : ℕ) : ℤ) ∣
        ((a q : ℤ) - (u : ℤ) * (poleMult nExp n₀ (idx q).1 : ℤ)) →
      ((p ^ n : ℕ) : ℤ) ∣ ((u : ℤ) + (i q : ℤ) * lam) := fun q {u} hdvd ↦ by
    have hgcd : Int.gcd (poleMult nExp n₀ (idx q).1 : ℤ) ((p ^ n : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
      exact (poleMult_coprime heq (idx q).2).pow_right n
    obtain ⟨m₀, hm₀⟩ := hdvd
    refine (FloorCeil.dvd_mul_iff_dvd_of_gcd_eq_one hgcd _).mp ⟨j q - m₀, ?_⟩
    have hq := ha_eq q
    linarith
  have hu₀_ne_u₁ : u₀ ≠ u₁ := fun hEq ↦ by
    subst hEq
    have hd0 := hu_mod r₀ hu₀_dvd
    have hd1 := hu_mod r₁ hu₁_dvd
    have hsub : ((p ^ n : ℕ) : ℤ) ∣ ((i r₀ : ℤ) - (i r₁ : ℤ)) * lam := by
      obtain ⟨q₀, hq₀⟩ := hd0
      obtain ⟨q₁, hq₁⟩ := hd1
      exact ⟨q₀ - q₁, by linarith⟩
    have hlam_pn : Int.gcd lam ((p ^ n : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_def, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
      exact (Nat.coprime_comm.mp hlam).pow_right n
    obtain ⟨q, hq⟩ := (FloorCeil.dvd_mul_iff_dvd_of_gcd_eq_one hlam_pn _).mp hsub
    have hb0 := Finset.mem_Icc.mp (hi r₀)
    have hb1 := Finset.mem_Icc.mp (hi r₁)
    have hlt0 : (i r₀ : ℤ) < ((p ^ n : ℕ) : ℤ) := by omega
    have hlt1 : (i r₁ : ℤ) < ((p ^ n : ℕ) : ℤ) := by omega
    have hpos0 : (0 : ℤ) < (i r₀ : ℤ) := by omega
    have hpos1 : (0 : ℤ) < (i r₁ : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    exact hne_i (by omega)
  -- Express the k-th summand `S(k)` for `aZ` and track jumps at `u₀` and `u₁`
  let S : (Fin t → ℤ) → ℕ → ℤ := fun c k ↦
    (∑ r : Fin t,
        ⌊((c r - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r).1 : ℤ)) +
      (∑ m ∈ poleIndexSet s n₀ \ Finset.univ.image (Subtype.val ∘ idx),
        ⌊((-(k : ℤ) * (poleMult nExp n₀ m : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
          (placeDeg pPoly m : ℤ))
  have hS0 : ∀ k < p ^ n, S aZ0 k = if k = u₀ then S aZ k - 1 else S aZ k := fun k hk ↦ by
    have hterm : ∀ r : Fin t,
        ⌊((aZ0 r - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r).1 : ℤ) =
        ⌊((aZ r - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r).1 : ℤ) -
          if r = r₀ ∧ k = u₀ then 1 else 0 := fun r ↦ by
      by_cases hr : r = r₀
      · subst hr; simp only [aZ0, aZ, ↓reduceIte, hd r, Nat.cast_one, mul_one, true_and]
        have hsub_eq : ((a r : ℤ) - 1 - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ)) =
            ((a r : ℤ) - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ)) - 1 := by ring
        rw [hsub_eq]
        by_cases hku : k = u₀
        · subst hku; simp only [↓reduceIte]
          exact FloorCeil.floor_sub_one_div_eq_sub_one_of_dvd hN hu₀_dvd
        · simp only [hku, ↓reduceIte, sub_zero]
          exact FloorCeil.floor_sub_one_div_eq_of_not_dvd hN fun hdvd ↦ hku (hu₀_uniq k ⟨hk, hdvd⟩)
      · simp [aZ0, aZ, hr]
    dsimp only [S]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_sub_distrib]
    by_cases hku : k = u₀
    · subst hku; simp [Finset.sum_ite_eq']; ring
    · simp [hku]
  have hS1 : ∀ k < p ^ n, S aZ1 k = if k = u₁ then S aZ k - 1 else S aZ k := fun k hk ↦ by
    have hterm : ∀ r : Fin t,
        ⌊((aZ1 r - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r).1 : ℤ) =
        ⌊((aZ r - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r).1 : ℤ) -
          if r = r₁ ∧ k = u₁ then 1 else 0 := fun r ↦ by
      by_cases hr : r = r₁
      · subst hr; simp only [aZ1, aZ, ↓reduceIte, hd r, Nat.cast_one, mul_one, true_and]
        have hsub_eq : ((a r : ℤ) - 1 - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ)) =
            ((a r : ℤ) - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ)) - 1 := by ring
        rw [hsub_eq]
        by_cases hku : k = u₁
        · subst hku; simp only [↓reduceIte]
          exact FloorCeil.floor_sub_one_div_eq_sub_one_of_dvd hN hu₁_dvd
        · simp only [hku, ↓reduceIte, sub_zero]
          exact FloorCeil.floor_sub_one_div_eq_of_not_dvd hN fun hdvd ↦ hku (hu₁_uniq k ⟨hk, hdvd⟩)
      · simp [aZ1, aZ, hr]
    dsimp only [S]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_sub_distrib]
    by_cases hku : k = u₁
    · subst hku; simp [Finset.sum_ite_eq']; ring
    · simp [hku]
  have hS01 : ∀ k < p ^ n, S aZ01 k =
      if k = u₀ then S aZ k - 1 else if k = u₁ then S aZ k - 1 else S aZ k := fun k hk ↦ by
    have hterm : ∀ r : Fin t,
        ⌊((aZ01 r - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r).1 : ℤ) =
        ⌊((aZ r - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r).1 : ℤ) -
          (if r = r₀ ∧ k = u₀ then 1 else 0) - (if r = r₁ ∧ k = u₁ then 1 else 0) := fun r ↦ by
      by_cases hr0 : r = r₀
      · subst hr0
        simp only [aZ01, aZ, true_or, ↓reduceIte, hd r, Nat.cast_one, mul_one, true_and, hne_r,
          false_and, sub_zero]
        have hsub_eq : ((a r : ℤ) - 1 - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ)) =
            ((a r : ℤ) - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ)) - 1 := by ring
        rw [hsub_eq]
        by_cases hku : k = u₀
        · subst hku; simp only [↓reduceIte]
          exact FloorCeil.floor_sub_one_div_eq_sub_one_of_dvd hN hu₀_dvd
        · simp only [hku, ↓reduceIte, sub_zero]
          exact FloorCeil.floor_sub_one_div_eq_of_not_dvd hN fun hdvd ↦ hku (hu₀_uniq k ⟨hk, hdvd⟩)
      · by_cases hr1 : r = r₁
        · subst hr1
          simp only [aZ01, aZ, or_true, ↓reduceIte, hd r, Nat.cast_one, mul_one, hr0, false_and,
            sub_zero, true_and]
          have hsub_eq : ((a r : ℤ) - 1 - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ)) =
              ((a r : ℤ) - (k : ℤ) * (poleMult nExp n₀ (idx r).1 : ℤ)) - 1 := by ring
          rw [hsub_eq]
          by_cases hku : k = u₁
          · subst hku; simp only [↓reduceIte]
            exact FloorCeil.floor_sub_one_div_eq_sub_one_of_dvd hN hu₁_dvd
          · simp only [hku, ↓reduceIte, sub_zero]
            exact FloorCeil.floor_sub_one_div_eq_of_not_dvd hN fun hdvd ↦
              hku (hu₁_uniq k ⟨hk, hdvd⟩)
        · simp [aZ01, aZ, hr0, hr1]
    dsimp only [S]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    by_cases hku0 : k = u₀
    · subst hku0; simp [Finset.sum_ite_eq', hu₀_ne_u₁]; ring
    · by_cases hku1 : k = u₁
      · subst hku1; simp [Finset.sum_ite_eq', hku0]; ring
      · simp [hku0, hku1]
  -- Extract `S aZ u₀ ≥ 0`, `S aZ u₁ ≥ 0`, and contradiction from `hdim_r01`
  have hdimZ : ∀ c : Fin t → ℤ,
      (Divisor.dim (k := K) (F := FunctionField K L s r α pPoly qPoly nExp mExp)
          (∑ r : Fin t, c r • WeilDivisor.ofPoint (P r)) : ℤ) =
        ∑ k ∈ Finset.range (p ^ n), max (0 : ℤ) (S c k + 1) :=
    fun c ↦ dim_sum_ramifiedPlace_of_inj (p := p) (n := n) idx c
  have h0Z : ∑ k ∈ Finset.range (p ^ n), max (0 : ℤ) (S aZ k + 1) =
      (∑ k ∈ Finset.range (p ^ n), max (0 : ℤ) (S aZ0 k + 1)) + 1 := by
    have h0 := congrArg (Nat.cast (R := ℤ)) hdim_r0
    change ((multipointWeierstrassDivisor P a).dim : ℤ) =
      (((multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P r₀)).dim + 1 : ℕ) : ℤ)
      at h0
    rw [hdiv_A0, hdiv_A, Nat.cast_add, Nat.cast_one, hdimZ aZ, hdimZ aZ0] at h0; exact h0
  have h1Z : ∑ k ∈ Finset.range (p ^ n), max (0 : ℤ) (S aZ k + 1) =
      (∑ k ∈ Finset.range (p ^ n), max (0 : ℤ) (S aZ1 k + 1)) + 1 := by
    have h1 := congrArg (Nat.cast (R := ℤ)) hdim_r1
    change ((multipointWeierstrassDivisor P a).dim : ℤ) =
      (((multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P r₁)).dim + 1 : ℕ) : ℤ)
      at h1
    rw [hdiv_A1, hdiv_A, Nat.cast_add, Nat.cast_one, hdimZ aZ, hdimZ aZ1] at h1; exact h1
  have h01Z : ∑ k ∈ Finset.range (p ^ n), max (0 : ℤ) (S aZ k + 1) =
      (∑ k ∈ Finset.range (p ^ n), max (0 : ℤ) (S aZ01 k + 1)) + 1 := by
    have h01 := congrArg (Nat.cast (R := ℤ)) hdim_r01
    change ((multipointWeierstrassDivisor P a).dim : ℤ) =
      (((multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P r₀) -
          WeilDivisor.ofPoint (P r₁)).dim + 1 : ℕ) : ℤ) at h01
    rw [hdiv_A01, hdiv_A, Nat.cast_add, Nat.cast_one, hdimZ aZ, hdimZ aZ01] at h01; exact h01
  have hdiff0 : max (0 : ℤ) (S aZ u₀ + 1) = max (0 : ℤ) (S aZ u₀) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu₀_lt),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu₀_lt), hS0 u₀ hu₀_lt] at h0Z
    simp only [↓reduceIte] at h0Z
    have hrest : ∑ k ∈ (Finset.range (p ^ n)).erase u₀, max (0 : ℤ) (S aZ0 k + 1) =
        ∑ k ∈ (Finset.range (p ^ n)).erase u₀, max (0 : ℤ) (S aZ k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [hS0 k (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))]
        simp [(Finset.mem_erase.mp hk).1]
    rw [hrest] at h0Z; omega
  have hdiff1 : max (0 : ℤ) (S aZ u₁ + 1) = max (0 : ℤ) (S aZ u₁) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu₁_lt),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu₁_lt), hS1 u₁ hu₁_lt] at h1Z
    simp only [↓reduceIte] at h1Z
    have hrest : ∑ k ∈ (Finset.range (p ^ n)).erase u₁, max (0 : ℤ) (S aZ1 k + 1) =
        ∑ k ∈ (Finset.range (p ^ n)).erase u₁, max (0 : ℤ) (S aZ k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [hS1 k (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))]
        simp [(Finset.mem_erase.mp hk).1]
    rw [hrest] at h1Z; omega
  have hSu0_nn : 0 ≤ S aZ u₀ := by omega
  have hSu1_nn : 0 ≤ S aZ u₁ := by omega
  have hu1_mem_er : u₁ ∈ (Finset.range (p ^ n)).erase u₀ :=
    Finset.mem_erase.mpr ⟨hu₀_ne_u₁.symm, Finset.mem_range.mpr hu₁_lt⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu₀_lt),
    ← Finset.add_sum_erase _ _ hu1_mem_er,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu₀_lt),
    ← Finset.add_sum_erase _ _ hu1_mem_er,
    hS01 u₀ hu₀_lt, hS01 u₁ hu₁_lt] at h01Z
  simp only [↓reduceIte, hu₀_ne_u₁.symm] at h01Z
  have hrest01 : ∑ k ∈ ((Finset.range (p ^ n)).erase u₀).erase u₁, max (0 : ℤ) (S aZ01 k + 1) =
      ∑ k ∈ ((Finset.range (p ^ n)).erase u₀).erase u₁, max (0 : ℤ) (S aZ k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk1 := (Finset.mem_erase.mp hk).1
      have hk0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hklt := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
      rw [hS01 k hklt]; simp [hk0, hk1]
  rw [hrest01] at h01Z; omega

end SameIndex

end Papers.arxiv_2605_29311

end
