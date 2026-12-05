module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang and Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29311.LinearizedField
public import TauCeti.FieldTheory.ArtinSchreier.Additive
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import Papers.arxiv_2605_29311.FloorCeil
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Genus
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Ramification, Split Zero Places, and Hurwitz Genus of Linearized Function Fields

This module establishes the ramification and splitting behaviour of places in the linearized
function field extension $F / K(x)$ defined by
$$L(y) = \alpha \cdot \frac{\prod_{j=0}^{r} q_j(x)^{m_j}}{\prod_{i=0}^{s} p_i(x)^{n_i}}$$
(`Papers.«arxiv-2605.29311».LinearizedField`), together with the Hurwitz genus formula.

## Main declarations

- `Papers.«arxiv-2605.29311».galoisTrans`: Galois automorphism $y \mapsto y + \beta$ for a
  root $\beta \in V = \{\beta \in K \mid L(\beta) = 0\}$.
- `Papers.«arxiv-2605.29311».ramifiedPlace`: the unique totally ramified place $Q_i$ of $F$
  above $P_i$ ($i \in I$), with `ramificationIdx = p ^ n`, `degree = placeDeg pPoly i`, and
  `ord (genY - β) = -n_i`.
- `Papers.«arxiv-2605.29311».splitZeroPlace`: the unique unramified place $R_{j, \beta}$ of
  $F$ above $S_j$ ($j \in J$, $\beta \in V$) at which `genY - β` vanishes, with
  `ramificationIdx = 1`, `degree = zeroPlaceDeg qPoly j`, `ord (genY - β) = m_j`, and
  `ord (genY - γ) = 0` for $\gamma \neq \beta$.
- `Papers.«arxiv-2605.29311».two_mul_genus_eq`,
  `Papers.«arxiv-2605.29311».genus_eq`: the Hurwitz genus formula
  $$g(F) = \frac{(p^n - 1)\left(\sum_{i \in I} n_i d_i + \sum_{i \in I} d_i - 2\right)}{2}.$$

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- `\label{equation1}` (ramification and Hurwitz genus):
  `Papers.«arxiv-2605.29311».ramifiedPlace`,
  `Papers.«arxiv-2605.29311».splitZeroPlace`,
  `Papers.«arxiv-2605.29311».two_mul_genus_eq`,
  `Papers.«arxiv-2605.29311».genus_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29311

open TauCeti

open _root_.Polynomial
open scoped _root_.IntermediateField WithZero Pointwise

section RamificationAndGenus

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}
variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]
variable [Fact p.Prime] [CharP K p]

/-- Galois automorphism `σ_β : F ≃ₐ[RatFunc K] F` translating `genY ↦ genY + β`. -/
def galoisTrans (β : rootAddSubgroup L) :
    FunctionField K L s r α pPoly qPoly nExp mExp ≃ₐ[RatFunc K]
      FunctionField K L s r α pPoly qPoly nExp mExp :=
  ((constRootSubgroup K L).artinSchreierAutEquiv
    (aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero
      heq.splits s r α pPoly qPoly nExp mExp)
    (adjoin_genY_eq_top (p := p) (n := n))
    (by rw [finrank_eq (p := p) (n := n), card_constRootSubgroup heq.isQLinearized
      heq.natDegree_eq heq.coeff_one_ne_zero heq.splits])).symm
    (Multiplicative.ofAdd (rootEquivConstRoot L β))

/-- Action of `galoisTrans β` on `genY`. -/
@[simp, grind =]
theorem galoisTrans_genY (β : rootAddSubgroup L) :
    galoisTrans (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) β
      (genY K L s r α pPoly qPoly nExp mExp) =
      genY K L s r α pPoly qPoly nExp mExp +
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K) := by
  have hs := (constRootSubgroup K L).artinSchreierAutEquiv_symm_apply
    (aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero
      heq.splits s r α pPoly qPoly nExp mExp)
    (adjoin_genY_eq_top (p := p) (n := n))
    (by rw [finrank_eq (p := p) (n := n), card_constRootSubgroup heq.isQLinearized
      heq.natDegree_eq heq.coeff_one_ne_zero heq.splits])
    (Multiplicative.ofAdd (rootEquivConstRoot L β))
  simp [galoisTrans, coe_rootEquivConstRoot_apply, IsScalarTower.algebraMap_apply K (RatFunc K)]

/-- Action of `galoisTrans (γ - β)` on `genY - γ` produces `genY - β`. -/
theorem galoisTrans_sub (γ β : rootAddSubgroup L) :
    galoisTrans (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) (γ - β)
      (genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (γ : K)) =
      genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K) := by
  rw [map_sub, IsScalarTower.algebraMap_apply K (RatFunc K), AlgEquiv.commutes,
    ← IsScalarTower.algebraMap_apply K (RatFunc K), galoisTrans_genY]
  simp only [AddSubgroup.coe_sub, map_sub]; ring

/-- For each `i ∈ I`, there is a unique place `Q_i` over `basePolePlace i hi`, and it is totally
ramified of degree `placeDeg pPoly i`. -/
theorem existsUnique_restrict_eq_basePolePlace (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    ∃ Q : Place K (FunctionField K L s r α pPoly qPoly nExp mExp),
      Q.restrict K (RatFunc K) = basePolePlace heq i hi ∧
      Place.IsTotallyRamified (RatFunc K) Q ∧
      Q.degree = placeDeg pPoly i ∧
      ∀ Q' : Place K (FunctionField K L s r α pPoly qPoly nExp mExp),
        Q'.restrict K (RatFunc K) = basePolePlace heq i hi → Q' = Q := by
  obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k := K) (k' := K)
    (F := RatFunc K) (F' := FunctionField K L s r α pPoly qPoly nExp mExp)
    (IsFunctionField.ratFunc K) (isFunctionField (p := p) (n := n)) (basePolePlace heq i hi)
  dsimp only at hQ
  have hu : (Q.restrict K (RatFunc K)).ord
      (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp) < 0 := by
    rw [hQ, ord_monicRhsRatFunc_eq heq, ord_basePolePlace_rhsRatFunc heq i hi]
    have := poleMult_pos heq hi; omega
  have hcop : Int.gcd (Fintype.card (constRootSubgroup K L))
      ((Q.restrict K (RatFunc K)).ord (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp)) = 1 := by
    rw [hQ]; exact gcd_card_ord_basePolePlace_monicRhsRatFunc heq i hi
  have htot := Place.isTotallyRamified_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one K
    (RatFunc K) (constRootSubgroup K L) (fun _ hc ↦ isAlgebraic_of_mem_constRootSubgroup hc)
    (adjoin_genY_eq_top (p := p) (n := n))
    (aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq
      heq.coeff_one_ne_zero heq.splits s r α pPoly qPoly nExp mExp) hu hcop
  refine ⟨Q, hQ, htot, ?_, fun Q' hQ' ↦ Place.eq_of_isTotallyRamified K (RatFunc K) htot
    (hQ'.trans hQ.symm)⟩
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) Q, hQ,
    degree_basePolePlace, Place.relativeDegree_eq_one_of_isTotallyRamified K (RatFunc K) htot,
    mul_one]

/-- The unique totally ramified place `Q_i` of `FunctionField` over `basePolePlace i hi`. -/
noncomputable def ramifiedPlace (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    Place K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
  (existsUnique_restrict_eq_basePolePlace (p := p) (n := n) i hi).choose

/-- Restriction of `ramifiedPlace i hi` to `RatFunc K` is `basePolePlace heq i hi`. -/
@[simp, grind =]
theorem restrict_ramifiedPlace (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi).restrict K (RatFunc K) =
      basePolePlace heq i hi :=
  (existsUnique_restrict_eq_basePolePlace (p := p) (n := n) i hi).choose_spec.1

/-- `ramifiedPlace i hi` is totally ramified over `RatFunc K`. -/
theorem isTotallyRamified_ramifiedPlace (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    Place.IsTotallyRamified (RatFunc K)
      (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi) :=
  (existsUnique_restrict_eq_basePolePlace (p := p) (n := n) i hi).choose_spec.2.1

/-- Ramification index of `ramifiedPlace i hi` over `RatFunc K` is `p ^ n`. -/
@[simp, grind =]
theorem ramificationIdx_ramifiedPlace (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    Place.ramificationIdx (RatFunc K)
      (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi) = p ^ n := by
  have htot := isTotallyRamified_ramifiedPlace (K := K) (p := p) (n := n) (L := L)
    (s := s) (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    i hi
  rw [Place.isTotallyRamified_iff] at htot
  have hfin := finrank_eq (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  exact htot.trans hfin

/-- Degree of `ramifiedPlace i hi` is `placeDeg pPoly i`. -/
@[simp, grind =]
theorem degree_ramifiedPlace (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi).degree = placeDeg pPoly i :=
  (existsUnique_restrict_eq_basePolePlace (p := p) (n := n) i hi).choose_spec.2.2.1

/-- A place of `FunctionField` equals `ramifiedPlace i hi` iff it restricts to `basePolePlace`. -/
theorem eq_ramifiedPlace_iff {i : ℕ}
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    {Q : Place K (FunctionField K L s r α pPoly qPoly nExp mExp)} :
    Q = ramifiedPlace (p := p) (n := n) i hi ↔
      Q.restrict K (RatFunc K) = basePolePlace heq i hi :=
  ⟨fun h ↦ h ▸ restrict_ramifiedPlace i hi,
    (existsUnique_restrict_eq_basePolePlace (p := p) (n := n) i hi).choose_spec.2.2.2 Q⟩

/-- `i ↦ ramifiedPlace i hi` is injective on `poleIndexSet`. -/
theorem ramifiedPlace_injective {i₁ i₂ : ℕ}
    (hi₁ : i₁ ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hi₂ : i₂ ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (h : ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i₁ hi₁ =
      ramifiedPlace (p := p) (n := n) i₂ hi₂) : i₁ = i₂ :=
  basePolePlace_injective heq hi₁ hi₂
    (by rw [← restrict_ramifiedPlace i₁ hi₁, ← restrict_ramifiedPlace i₂ hi₂, h])

/-- At `ramifiedPlace i hi`, `genY - β` has order `-n_i` for every root `β ∈ rootAddSubgroup L`. -/
@[simp, grind =]
theorem ord_ramifiedPlace_genY_sub (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (β : rootAddSubgroup L) :
    (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi).ord
      (genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) =
      -(poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) := by
  have hy_ord : (ramifiedPlace (p := p) (n := n) i hi).ord
      (genY K L s r α pPoly qPoly nExp mExp) =
      -(poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) := by
    have hres := Place.ord_eq_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one K (RatFunc K)
      (constRootSubgroup K L) (fun _ hc ↦ isAlgebraic_of_mem_constRootSubgroup hc)
      (adjoin_genY_eq_top (p := p) (n := n))
      (aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq
        heq.coeff_one_ne_zero heq.splits s r α pPoly qPoly nExp mExp)
      (P' := ramifiedPlace (p := p) (n := n) i hi)
      (by rw [restrict_ramifiedPlace, ord_monicRhsRatFunc_eq heq,
            ord_basePolePlace_rhsRatFunc heq i hi]
          have := poleMult_pos heq hi; omega)
      (by rw [restrict_ramifiedPlace]; exact gcd_card_ord_basePolePlace_monicRhsRatFunc heq i hi)
    rwa [restrict_ramifiedPlace, ord_monicRhsRatFunc_eq heq,
      ord_basePolePlace_rhsRatFunc heq i hi] at hres
  rcases eq_or_ne (β : K) 0 with hβ0 | hβne
  · simp [hβ0, hy_ord]
  · have hy0 : genY K L s r α pPoly qPoly nExp mExp ≠ 0 := fun hz ↦ by
      rw [hz, Place.ord_zero] at hy_ord; have := poleMult_pos heq hi; omega
    have hβ_ord : (ramifiedPlace (p := p) (n := n) i hi).ord
        (algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) = 0 :=
      Place.ord_algebraMap _ _
    have hne : (ramifiedPlace (p := p) (n := n) i hi).ord (genY K L s r α pPoly qPoly nExp mExp) ≠
        (ramifiedPlace (p := p) (n := n) i hi).ord
          (-algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) := by
      rw [Place.ord_neg, hβ_ord, hy_ord]; have := poleMult_pos heq hi; omega
    rw [sub_eq_add_neg, Place.ord_add_eq_min_of_ord_ne _ hy0
      (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr hβne)) hne, Place.ord_neg, hβ_ord, hy_ord]
    have := poleMult_pos heq hi; omega

/-- Away from `{basePolePlace}`, `genY - β` belongs to `P.integers`. -/
theorem genY_sub_mem_integers_of_restrict_ne
    (P : Place K (FunctionField K L s r α pPoly qPoly nExp mExp))
    (hP : ∀ i (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)),
      P.restrict K (RatFunc K) ≠ basePolePlace heq i hi)
    (β : rootAddSubgroup L) :
    genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K) ∈ P.integers := by
  have hy_mem : genY K L s r α pPoly qPoly nExp mExp ∈ P.integers := by
    refine P.mem_integers_of_isIntegral (R := (P.restrict K (RatFunc K)).integers)
      (fun r ↦ (Place.mem_integers_restrict_iff K (RatFunc K) P r.1).mp r.2) ?_
    have hu := monicRhsRatFunc_mem_integers_of_ne_basePolePlace heq hP
    let φ : (P.restrict K (RatFunc K)).integers[X] :=
      (∏ c : constRootSubgroup K L,
        (X - C (⟨(c : RatFunc K), (P.restrict K (RatFunc K)).mem_integers_iff_ord_nonneg.mpr
          (Place.ord_eq_zero_of_isAlgebraic _
            (isAlgebraic_of_mem_constRootSubgroup c.2)).symm.le⟩ :
          (P.restrict K (RatFunc K)).integers))) -
        C ⟨monicRhsRatFunc K L s r α pPoly qPoly nExp mExp, hu⟩
    have hφ_monic : φ.Monic := by
      refine (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).sub_of_left
        (degree_C_le.trans_lt ?_)
      rw [degree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
      simp only [degree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
      exact_mod_cast Fintype.card_pos (α := constRootSubgroup K L)
    refine ⟨φ, hφ_monic, ?_⟩
    have hmap' : φ.map (algebraMap (P.restrict K (RatFunc K)).integers
        (FunctionField K L s r α pPoly qPoly nExp mExp)) =
        ((constRootSubgroup K L).additivePolynomial -
          C (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp)).map
          (algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)) := by
      simp only [φ, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_X, Polynomial.map_C,
        (constRootSubgroup K L).additivePolynomial_eq_prod]
      have hcoe : ∀ x : (P.restrict K (RatFunc K)).integers,
          algebraMap (P.restrict K (RatFunc K)).integers
            (FunctionField K L s r α pPoly qPoly nExp mExp) x =
            algebraMap (RatFunc K)
              (FunctionField K L s r α pPoly qPoly nExp mExp) (x : RatFunc K) :=
        fun x ↦ IsScalarTower.algebraMap_apply _ (RatFunc K) _ x
      simp only [hcoe]
    rw [eval₂_eq_eval_map, hmap', eval_map_algebraMap, map_sub, aeval_C,
      aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero
        heq.splits, sub_self]
  exact sub_mem hy_mem (P.algebraMap_mem_integers (β : K))

/-- Product identity over roots of `L`: `∏_{β ∈ rootAddSubgroup L} (genY - β) = monicRhsRatFunc`.
-/
theorem prod_genY_sub_eq_monicRhsRatFunc :
    ∏ β : rootAddSubgroup L,
      (genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) =
      algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)
        (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp) := by
  have h := aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq
    heq.coeff_one_ne_zero heq.splits s r α pPoly qPoly nExp mExp
  rw [(constRootSubgroup K L).aeval_additivePolynomial] at h
  have hprod : ∏ c : constRootSubgroup K L,
      (genY K L s r α pPoly qPoly nExp mExp -
        algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (c : RatFunc K)) =
      ∏ β : rootAddSubgroup L,
        (genY K L s r α pPoly qPoly nExp mExp -
          algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) :=
    (Fintype.prod_equiv (rootEquivConstRoot L).toEquiv _ _ fun β ↦ by
      change _ = genY K L s r α pPoly qPoly nExp mExp -
        algebraMap (RatFunc K) _ (algebraMap K (RatFunc K) (β : K))
      rw [IsScalarTower.algebraMap_apply K (RatFunc K)]).symm
  rwa [hprod] at h

/-- Every root difference `genY - β` is nonzero in `FunctionField`. -/
theorem genY_sub_ne_zero (β : rootAddSubgroup L) :
    genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K) ≠ 0 := by
  intro hz
  have hprod := prod_genY_sub_eq_monicRhsRatFunc (p := p) (n := n) (L := L) (s := s) (r := r)
    (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  rw [Finset.prod_eq_zero (Finset.mem_univ β) hz] at hprod
  exact monicRhsRatFunc_ne_zero heq
    ((algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)).injective
      (by simpa using hprod.symm))

private lemma exists_pos_of_sum_int_pos {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (hsum : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hle; push Not at hle
  have h0 : ∑ i ∈ s, f i ≤ 0 := Finset.sum_nonpos fun i hi ↦ hle i hi; omega

/-- For each `j ∈ J` and `β ∈ rootAddSubgroup L`, there is a unique place `R_{j, β}` of
`FunctionField` over `baseZeroPlace j hj` with `0 < R_{j, β}.ord (genY - β)`. -/
theorem existsUnique_splitZeroPlace (j : ℕ)
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) (β : rootAddSubgroup L) :
    ∃ R : Place K (FunctionField K L s r α pPoly qPoly nExp mExp),
      R.restrict K (RatFunc K) = baseZeroPlace heq j hj ∧
      0 < R.ord (genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) ∧
      Place.ramificationIdx (RatFunc K) R = 1 ∧
      R.degree = zeroPlaceDeg qPoly j ∧
      ∀ R' : Place K (FunctionField K L s r α pPoly qPoly nExp mExp),
        R'.restrict K (RatFunc K) = baseZeroPlace heq j hj →
        0 < R'.ord (genY K L s r α pPoly qPoly nExp mExp -
          algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) → R' = R := by
  classical
  let F := FunctionField K L s r α pPoly qPoly nExp mExp
  let S := baseZeroPlace heq j hj
  let diff : rootAddSubgroup L → F := fun γ ↦
    genY K L s r α pPoly qPoly nExp mExp - algebraMap K F (γ : K)
  have hdiff_ne : ∀ γ : rootAddSubgroup L, diff γ ≠ 0 := genY_sub_ne_zero (p := p) (n := n)
  have hu_int : monicRhsRatFunc K L s r α pPoly qPoly nExp mExp ∈ S.integers :=
    monicRhsRatFunc_mem_integers_of_ne_basePolePlace heq fun i hi hEq ↦
      basePolePlace_ne_baseZeroPlace heq hi hj hEq.symm
  have hres_eq : ∀ {R : Place K F}, R.restrict K (RatFunc K) = S →
      Place.ramificationIdx (RatFunc K) R = 1 ∧
        R.ord (algebraMap (RatFunc K) F (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp)) =
          (zeroMult mExp (nZero s r pPoly qPoly nExp mExp) j : ℤ) := by
    intro R hR
    have hram := Place.ramificationIdx_eq_one_of_aeval_additivePolynomial_eq_of_mem_integers K
      (RatFunc K) (constRootSubgroup K L) (fun _ hc ↦ isAlgebraic_of_mem_constRootSubgroup hc)
      (adjoin_genY_eq_top (p := p) (n := n))
      (aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq
        heq.coeff_one_ne_zero heq.splits s r α pPoly qPoly nExp mExp) (hR ▸ hu_int)
    refine ⟨hram, ?_⟩
    rw [Place.ord_algebraMap_restrict K (RatFunc K) R, hram, hR, Nat.cast_one, one_mul,
      ord_monicRhsRatFunc_eq heq, ord_baseZeroPlace_rhsRatFunc heq j hj]
  have hunique_γ : ∀ {R : Place K F} {γ₁ γ₂ : rootAddSubgroup L},
      0 < R.ord (diff γ₁) → 0 < R.ord (diff γ₂) → γ₁ = γ₂ := by
    intro R γ₁ γ₂ h1 h2; by_contra hne
    have hsub_ne : (γ₂ : K) - (γ₁ : K) ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h.symm)
    have hsub_eq : diff γ₁ - diff γ₂ = algebraMap K F ((γ₂ : K) - (γ₁ : K)) := by
      simp only [diff, map_sub]; ring
    have hlt1 := (R.valuation_lt_one_iff_ord_pos (hdiff_ne γ₁)).mpr h1
    have hlt2 := (R.valuation_lt_one_iff_ord_pos (hdiff_ne γ₂)).mpr h2
    have hlt := (R.valuation.map_sub _ _).trans_lt (max_lt hlt1 hlt2)
    rw [hsub_eq, R.isTrivialOn.eq_one _ hsub_ne] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨R₀, hR₀⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc K)
    (isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)) S
  have hsum₀ : ∑ γ : rootAddSubgroup L, R₀.ord (diff γ) =
      (zeroMult mExp (nZero s r pPoly qPoly nExp mExp) j : ℤ) := by
    have h := congrArg R₀.ord (prod_genY_sub_eq_monicRhsRatFunc (p := p) (n := n) (L := L)
      (s := s) (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
    rw [R₀.ord_prod Finset.univ (fun γ _ ↦ hdiff_ne γ)] at h
    exact h.trans (hres_eq hR₀).2
  obtain ⟨γ₀, -, hγ₀_pos⟩ := exists_pos_of_sum_int_pos
    (by rw [hsum₀]; exact_mod_cast zeroMult_pos heq hj)
  let σ := galoisTrans (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) (γ₀ - β)
  let R : Place K F := σ • R₀
  have hR_res : R.restrict K (RatFunc K) = S := by rw [Place.restrict_smul]; exact hR₀
  have hR_pos : 0 < R.ord (diff β) := by
    dsimp only [diff]
    rw [← galoisTrans_sub (p := p) (n := n) γ₀ β, Place.ord_smul_apply]
    exact hγ₀_pos
  have hR_ram : Place.ramificationIdx (RatFunc K) R = 1 := (hres_eq hR_res).1
  let τ : rootAddSubgroup L → Place K F := fun γ ↦
    galoisTrans (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) (β - γ) • R
  have hτ_res : ∀ γ, (τ γ).restrict K (RatFunc K) = S := fun γ ↦ by
    simp [τ, Place.restrict_smul, hR_res]
  have hτ_pos : ∀ γ, 0 < (τ γ).ord (diff γ) := fun γ ↦ by
    dsimp only [diff]
    rw [← galoisTrans_sub (p := p) (n := n) β γ]
    dsimp only [τ]
    rw [Place.ord_smul_apply]
    exact hR_pos
  have hτ_inj : Function.Injective τ := fun γ₁ γ₂ hEq ↦ hunique_γ (hτ_pos γ₁) (hEq ▸ hτ_pos γ₂)
  have hset := Place.image_eq_setOf_restrict_eq (k := K) (k' := K) (F := RatFunc K) (F' := F)
    (P := S) (s := Finset.univ) τ (fun γ _ ↦ hτ_res γ) hτ_inj.injOn (by
      rw [Finset.card_univ, card_rootAddSubgroup heq.isQLinearized heq.natDegree_eq
        heq.coeff_one_ne_zero heq.splits, finrank_eq (p := p) (n := n)])
  have hR_deg : R.degree = zeroPlaceDeg qPoly j := by
    have hsplit : S.IsSplitCompletely (k' := K) (F' := F) := by
      rw [Place.isSplitCompletely_def, ← hset, hτ_inj.injOn.ncard_image, Set.ncard_coe_finset,
        Finset.card_univ, card_rootAddSubgroup heq.isQLinearized heq.natDegree_eq
          heq.coeff_one_ne_zero heq.splits, finrank_eq (p := p) (n := n)]
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) R, hR_res,
      degree_baseZeroPlace, hsplit.relativeDegree_eq_one hR_res, mul_one]
  refine ⟨R, hR_res, hR_pos, hR_ram, hR_deg, fun R' hR' hR'_pos ↦ ?_⟩
  have hmem : R' ∈ τ '' (Finset.univ : Finset (rootAddSubgroup L)) := by rw [hset]; exact hR'
  obtain ⟨γ, -, rfl⟩ := hmem
  have hγ_eq : γ = β := hunique_γ (hτ_pos γ) hR'_pos
  subst hγ_eq
  have h1 : galoisTrans (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) (0 : rootAddSubgroup L) =
      1 := by
    have hz : Multiplicative.ofAdd (rootEquivConstRoot L (0 : rootAddSubgroup L)) = 1 := by
      rw [map_zero]; rfl
    change ((constRootSubgroup K L).artinSchreierAutEquiv _ _ _).symm
      (Multiplicative.ofAdd (rootEquivConstRoot L 0)) = 1
    rw [hz]
    exact MulEquiv.map_one _
  simp [τ, sub_self, h1]

/-- The unique place `R_{j, β}` of `FunctionField` over `baseZeroPlace j hj` with
`0 < R_{j, β}.ord (genY - β)`. -/
noncomputable def splitZeroPlace (j : ℕ)
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) (β : rootAddSubgroup L) :
    Place K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
  (existsUnique_splitZeroPlace (p := p) (n := n) j hj β).choose

/-- Restriction of `splitZeroPlace j hj β` to `RatFunc K` is `baseZeroPlace heq j hj`. -/
@[simp, grind =]
theorem restrict_splitZeroPlace (j : ℕ)
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) (β : rootAddSubgroup L) :
    (splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j hj β).restrict K (RatFunc K) =
      baseZeroPlace heq j hj :=
  (existsUnique_splitZeroPlace (p := p) (n := n) j hj β).choose_spec.1

/-- `genY - β` has positive order at `splitZeroPlace j hj β`. -/
theorem ord_splitZeroPlace_pos (j : ℕ)
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) (β : rootAddSubgroup L) :
    0 < (splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j hj β).ord
      (genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) :=
  (existsUnique_splitZeroPlace (p := p) (n := n) j hj β).choose_spec.2.1

/-- `splitZeroPlace j hj β` is unramified (`e = 1`) over `RatFunc K`. -/
@[simp, grind =]
theorem ramificationIdx_splitZeroPlace (j : ℕ)
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) (β : rootAddSubgroup L) :
    Place.ramificationIdx (RatFunc K)
      (splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j hj β) = 1 :=
  (existsUnique_splitZeroPlace (p := p) (n := n) j hj β).choose_spec.2.2.1

/-- Degree of `splitZeroPlace j hj β` is `zeroPlaceDeg qPoly j`. -/
@[simp, grind =]
theorem degree_splitZeroPlace (j : ℕ)
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) (β : rootAddSubgroup L) :
    (splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j hj β).degree = zeroPlaceDeg qPoly j :=
  (existsUnique_splitZeroPlace (p := p) (n := n) j hj β).choose_spec.2.2.2.1

/-- Characterization of `splitZeroPlace j hj β` by restriction and positivity of `ord (genY - β)`.
-/
theorem eq_splitZeroPlace_of_ord_pos {j : ℕ}
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) {β : rootAddSubgroup L}
    {R : Place K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hR : R.restrict K (RatFunc K) = baseZeroPlace heq j hj)
    (hpos : 0 < R.ord (genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K))) :
    R = splitZeroPlace (p := p) (n := n) j hj β :=
  (existsUnique_splitZeroPlace (p := p) (n := n) j hj β).choose_spec.2.2.2.2 R hR hpos

/-- For `γ ≠ β`, `genY - γ` has order `0` at `splitZeroPlace j hj β`. -/
theorem ord_splitZeroPlace_genY_sub_of_ne (j : ℕ)
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) {β γ : rootAddSubgroup L}
    (hne : γ ≠ β) :
    (splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j hj β).ord
      (genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (γ : K)) = 0 := by
  let R := splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j hj β
  have hnn : 0 ≤ R.ord (genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (γ : K)) :=
    R.mem_integers_iff_ord_nonneg.mp (genY_sub_mem_integers_of_restrict_ne R (fun i hi hEq ↦ by
      rw [restrict_splitZeroPlace] at hEq
      exact basePolePlace_ne_baseZeroPlace heq hi hj hEq.symm) γ)
  by_contra hnz
  have hpos : 0 < R.ord (genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (γ : K)) :=
    lt_of_le_of_ne hnn (Ne.symm hnz)
  have hlt1 := (R.valuation_lt_one_iff_ord_pos
    (genY_sub_ne_zero (p := p) (n := n) β)).mpr (ord_splitZeroPlace_pos j hj β)
  have hlt2 := (R.valuation_lt_one_iff_ord_pos (genY_sub_ne_zero (p := p) (n := n) γ)).mpr hpos
  have hlt := (R.valuation.map_sub _ _).trans_lt (max_lt hlt1 hlt2)
  have hsub : (genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) -
      (genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (γ : K)) =
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) ((γ : K) - (β : K)) := by
    simp only [map_sub]; ring
  rw [hsub, R.isTrivialOn.eq_one _ (sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h))] at hlt
  exact lt_irrefl _ hlt

/-- At `splitZeroPlace j hj β`, `genY - β` has order `m_j`. -/
@[simp, grind =]
theorem ord_splitZeroPlace_genY_sub (j : ℕ)
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) (β : rootAddSubgroup L) :
    (splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j hj β).ord
      (genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) =
      (zeroMult mExp (nZero s r pPoly qPoly nExp mExp) j : ℤ) := by
  let R := splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j hj β
  have h := congrArg R.ord (prod_genY_sub_eq_monicRhsRatFunc (p := p) (n := n) (L := L) (s := s)
    (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
  rw [R.ord_prod Finset.univ (fun γ _ ↦ genY_sub_ne_zero (p := p) (n := n) γ),
    Place.ord_algebraMap_restrict K (RatFunc K) R, ramificationIdx_splitZeroPlace,
    restrict_splitZeroPlace, ord_monicRhsRatFunc_eq heq, ord_baseZeroPlace_rhsRatFunc heq j hj,
    Nat.cast_one, one_mul] at h
  rw [← h, Finset.sum_eq_single β]
  · intro γ _ hne; exact ord_splitZeroPlace_genY_sub_of_ne j hj hne
  · intro hnot; exact False.elim (hnot (Finset.mem_univ β))

/-- `(j, β) ↦ splitZeroPlace j hj β` is injective in both arguments. -/
theorem splitZeroPlace_injective {j₁ j₂ : ℕ}
    (hj₁ : j₁ ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp))
    (hj₂ : j₂ ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) {β₁ β₂ : rootAddSubgroup L}
    (h : splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j₁ hj₁ β₁ =
      splitZeroPlace (p := p) (n := n) j₂ hj₂ β₂) : j₁ = j₂ ∧ β₁ = β₂ := by
  have hj : j₁ = j₂ := baseZeroPlace_injective heq hj₁ hj₂
    (by rw [← restrict_splitZeroPlace j₁ hj₁ β₁, ← restrict_splitZeroPlace j₂ hj₂ β₂, h])
  subst hj; refine ⟨rfl, ?_⟩; by_contra hne
  have hord := ord_splitZeroPlace_genY_sub_of_ne (p := p) (n := n) (α := α) j₁ hj₁
    (β := β₁) (γ := β₂) (Ne.symm hne)
  rw [h, ord_splitZeroPlace_genY_sub] at hord
  have := zeroMult_pos heq hj₁; omega

/-- Every place over `baseZeroPlace j hj` is `splitZeroPlace j hj β` for a unique root `β`. -/
theorem existsUnique_splitZeroPlace_of_restrict_eq {j : ℕ}
    (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp))
    {Q : Place K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hQ : Q.restrict K (RatFunc K) = baseZeroPlace heq j hj) :
    ∃! β : rootAddSubgroup L, Q = splitZeroPlace (p := p) (n := n) j hj β := by
  have hsum : ∑ γ : rootAddSubgroup L, Q.ord (genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (γ : K)) =
      Place.ramificationIdx (RatFunc K) Q *
        (zeroMult mExp (nZero s r pPoly qPoly nExp mExp) j : ℤ) := by
    have h := congrArg Q.ord (prod_genY_sub_eq_monicRhsRatFunc (p := p) (n := n) (L := L)
      (s := s) (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
    rw [Q.ord_prod Finset.univ (fun γ _ ↦ genY_sub_ne_zero (p := p) (n := n) γ),
      Place.ord_algebraMap_restrict K (RatFunc K) Q, hQ, ord_monicRhsRatFunc_eq heq,
      ord_baseZeroPlace_rhsRatFunc heq j hj] at h
    exact h
  obtain ⟨β, -, hβ_pos⟩ := exists_pos_of_sum_int_pos (by
    rw [hsum]; exact mul_pos (by exact_mod_cast Place.ramificationIdx_pos (RatFunc K) Q)
      (by exact_mod_cast zeroMult_pos heq hj))
  refine ⟨β, eq_splitZeroPlace_of_ord_pos hj hQ hβ_pos, fun γ hγ ↦ ?_⟩
  exact (splitZeroPlace_injective hj hj
    (hγ.symm.trans (eq_splitZeroPlace_of_ord_pos hj hQ hβ_pos))).2

/-- Outside `{basePolePlace}` and `{baseZeroPlace}`, `genY - β` has order `0`. -/
theorem ord_genY_sub_eq_zero_of_restrict_ne
    {Q : Place K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hQ_pole : ∀ i (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)),
      Q.restrict K (RatFunc K) ≠ basePolePlace heq i hi)
    (hQ_zero : ∀ j (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)),
      Q.restrict K (RatFunc K) ≠ baseZeroPlace heq j hj)
    (β : rootAddSubgroup L) :
    Q.ord (genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K)) = 0 := by
  have hnonneg : ∀ γ : rootAddSubgroup L,
      0 ≤ Q.ord (genY K L s r α pPoly qPoly nExp mExp -
        algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (γ : K)) := fun γ ↦
    Q.mem_integers_iff_ord_nonneg.mp (genY_sub_mem_integers_of_restrict_ne Q hQ_pole γ)
  have hsum : ∑ γ : rootAddSubgroup L, Q.ord (genY K L s r α pPoly qPoly nExp mExp -
      algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (γ : K)) = 0 := by
    have h := congrArg Q.ord (prod_genY_sub_eq_monicRhsRatFunc (p := p) (n := n) (L := L)
      (s := s) (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
    rw [Q.ord_prod Finset.univ (fun γ _ ↦ genY_sub_ne_zero (p := p) (n := n) γ),
      Place.ord_algebraMap_restrict K (RatFunc K) Q, ord_monicRhsRatFunc_eq heq,
      ord_rhsRatFunc_eq_zero_of_ne heq hQ_pole hQ_zero, mul_zero] at h
    exact h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun γ _ ↦ hnonneg γ)).mp hsum β (Finset.mem_univ β)

/-- **Hurwitz genus formula (doubled)**:
`2 * g(F) = (p ^ n - 1) * (∑ i ∈ I, n_i d_i + ∑ i ∈ I, d_i - 2)`. -/
theorem two_mul_genus_eq :
    2 * (genus K (FunctionField K L s r α pPoly qPoly nExp mExp) : ℤ) =
      ((p ^ n : ℤ) - 1) *
        ((∑ i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
            (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) * placeDeg pPoly i) +
          (∑ i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
            (placeDeg pPoly i : ℤ)) - 2) := by
  classical
  let n₀ := nZero s r pPoly qPoly nExp mExp
  let I := poleIndexSet s n₀
  let S : Finset (Place K (RatFunc K)) := I.attach.image fun i ↦ basePolePlace heq i.1 i.2
  have hS : S.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := poleIndexSet_nonempty heq
    exact ⟨basePolePlace heq i₀ hi₀, Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩⟩
  let m : Place K (RatFunc K) → ℕ :=
    fun P ↦ (-P.ord (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp)).toNat
  have hpole : ∀ P ∈ S, ∃ w : RatFunc K,
      P.ord (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp -
        aeval w (constRootSubgroup K L).additivePolynomial) = -(m P : ℤ) ∧
      0 < m P ∧ (Fintype.card (constRootSubgroup K L)).Coprime (m P) := by
    intro P hP; obtain ⟨⟨i, hi⟩, -, rfl⟩ := Finset.mem_image.mp hP
    have hord : (basePolePlace heq i hi).ord (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp) =
        -(poleMult nExp n₀ i : ℤ) := by
      rw [ord_monicRhsRatFunc_eq heq, ord_basePolePlace_rhsRatFunc heq i hi]
    have hm_eq : m (basePolePlace heq i hi) = poleMult nExp n₀ i := by
      dsimp only [m]; rw [hord, neg_neg, Int.toNat_natCast]
    have h0 : aeval (0 : RatFunc K) (constRootSubgroup K L).additivePolynomial = 0 :=
      (constRootSubgroup K L).aeval_additivePolynomial_algebraMap (constRootSubgroup K L).zero_mem
    refine ⟨0, by rw [h0, sub_zero, hord, hm_eq], hm_eq ▸ poleMult_pos heq hi, ?_⟩
    rw [hm_eq, card_constRootSubgroup heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero
      heq.splits]
    exact (poleMult_coprime heq hi).symm.pow_left n
  have hreg : ∀ P ∉ S, ∃ w : RatFunc K, monicRhsRatFunc K L s r α pPoly qPoly nExp mExp -
      aeval w (constRootSubgroup K L).additivePolynomial ∈ P.integers := fun P hP ↦ by
    have h0 : aeval (0 : RatFunc K) (constRootSubgroup K L).additivePolynomial = 0 :=
      (constRootSubgroup K L).aeval_additivePolynomial_algebraMap (constRootSubgroup K L).zero_mem
    refine ⟨0, ?_⟩
    rw [h0, sub_zero]
    exact monicRhsRatFunc_mem_integers_of_ne_basePolePlace heq
      fun i hi hEq ↦ hP (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hEq.symm⟩)
  have hH := two_mul_genus_sub_two_eq_of_exists_reduced_additivePolynomial_poles
    (constRootSubgroup K L) (IsFunctionField.ratFunc K) isIntegrallyClosedIn_ratFunc
    (fun _ hc ↦ isAlgebraic_of_mem_constRootSubgroup hc) (adjoin_genY_eq_top (p := p) (n := n))
    (aeval_genY_additivePolynomial heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero
      heq.splits s r α pPoly qPoly nExp mExp) S m hS hpole hreg
  rw [genus_ratFunc K, Nat.cast_zero, mul_zero, zero_sub, card_constRootSubgroup
    heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero heq.splits] at hH
  have hsumS : ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) =
      (∑ i ∈ I, (poleMult nExp n₀ i : ℤ) * placeDeg pPoly i) + ∑ i ∈ I, (placeDeg pPoly i : ℤ) := by
    have hinj : Function.Injective (fun i : {x // x ∈ I} ↦ basePolePlace heq i.1 i.2) :=
      fun a b h ↦ Subtype.ext (basePolePlace_injective heq a.2 b.2 h)
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h), ← Finset.sum_attach (s := I)
      (f := fun i ↦ (poleMult nExp n₀ i : ℤ) * placeDeg pPoly i), ← Finset.sum_attach (s := I)
      (f := fun i ↦ (placeDeg pPoly i : ℤ)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hord : (basePolePlace heq i.1 i.2).ord
        (monicRhsRatFunc K L s r α pPoly qPoly nExp mExp) = -(poleMult nExp n₀ i.1 : ℤ) := by
      rw [ord_monicRhsRatFunc_eq heq, ord_basePolePlace_rhsRatFunc heq i.1 i.2]
    have hm_eq : m (basePolePlace heq i.1 i.2) = poleMult nExp n₀ i.1 := by
      dsimp only [m]; rw [hord, neg_neg, Int.toNat_natCast]
    rw [hm_eq, degree_basePolePlace]; ring
  rw [hsumS] at hH; push_cast at hH ⊢; linarith

/-- **Hurwitz genus formula**:
`g(F) = (p ^ n - 1) * (∑ i ∈ I, n_i d_i + ∑ i ∈ I, d_i - 2) / 2`. -/
theorem genus_eq :
    genus K (FunctionField K L s r α pPoly qPoly nExp mExp) =
      (p ^ n - 1) *
        (totalPoleOrder s r pPoly qPoly nExp mExp +
          ∑ i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp), placeDeg pPoly i - 2) / 2 := by
  have h2g := two_mul_genus_eq (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  have hpn_pos : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : p.Prime).pos
  have hsum_le : 2 ≤ totalPoleOrder s r pPoly qPoly nExp mExp +
      ∑ i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp), placeDeg pPoly i :=
    FloorCeil.two_le_sum_mul_add_sum_of_nonempty (poleIndexSet_nonempty heq)
      (fun _ hi ↦ poleMult_pos heq hi) (fun _ hi ↦ placeDeg_pos heq hi)
  have h2g_nat : 2 * genus K (FunctionField K L s r α pPoly qPoly nExp mExp) =
      (p ^ n - 1) * (totalPoleOrder s r pPoly qPoly nExp mExp +
        ∑ i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp), placeDeg pPoly i - 2) := by
    zify [hpn_pos, hsum_le]
    simpa only [totalPoleOrder_def, Nat.cast_sum, Nat.cast_mul] using h2g
  omega

end RamificationAndGenus

end Papers.arxiv_2605_29311

end
