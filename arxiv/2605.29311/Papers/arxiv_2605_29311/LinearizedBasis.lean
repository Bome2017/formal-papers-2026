module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang and Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29311.LinearizedRamification
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.Basic

import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-!
# Principal Divisors, Local Integral Bases, and Valuation Independence

This module establishes the principal divisor identities (`principal_pPoly`, `principal_qPoly`,
`principal_genY_sub`), the local integral basis theorem away from the ramified places
`{basePolePlace i hi | i ∈ I}` (`isIntegralBasis_powerBasisGenY`), and the strict ultrametric
valuation independence of the power basis `{1, y, …, y ^ (p ^ n - 1)}` at each totally ramified
place `Q_i` (`ord_ramifiedPlace_sum_eq_min`, `le_ord_ramifiedPlace_sum_iff`).

## Main declarations

- `Papers.«arxiv-2605.29311».inftyConormDivisor`: $D_0 = \mathrm{Con}_{F / K(x)}(P_0)$.
- `Papers.«arxiv-2605.29311».principal_pPoly`,
  `Papers.«arxiv-2605.29311».principal_qPoly`,
  `Papers.«arxiv-2605.29311».principal_genY_sub`: principal divisors of $p_i(x)$, $q_j(x)$,
  and $y - \beta$.
- `Papers.«arxiv-2605.29311».powerBasisGenY`: the power basis $\{1, y, \dots, y^{p^n-1}\}$
  of $F$ over $K(x)$.
- `Papers.«arxiv-2605.29311».coord_mem_integers_of_forall_restrict_eq_mem_integers`,
  `Papers.«arxiv-2605.29311».isIntegralBasis_powerBasisGenY`: coordinate regularity and
  local integral basis away from $\{P_i \mid i \in I\}$.
- `Papers.«arxiv-2605.29311».ord_ramifiedPlace_mul_genY_pow`,
  `Papers.«arxiv-2605.29311».ord_ramifiedPlace_sum_eq_min`,
  `Papers.«arxiv-2605.29311».le_ord_ramifiedPlace_sum_iff`: valuation independence at $Q_i$.

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- `\label{divisor1}`: `Papers.«arxiv-2605.29311».principal_pPoly`.
- `\label{divisor2}`: `Papers.«arxiv-2605.29311».principal_qPoly`.
- `\label{divisor3}`: `Papers.«arxiv-2605.29311».principal_genY_sub`.
- Section 3, integral basis and valuation independence (`main_4_.tex:350–360`):
  `Papers.«arxiv-2605.29311».isIntegralBasis_powerBasisGenY`,
  `Papers.«arxiv-2605.29311».ord_ramifiedPlace_sum_eq_min`,
  `Papers.«arxiv-2605.29311».le_ord_ramifiedPlace_sum_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29311

open TauCeti

open _root_.Polynomial
open scoped _root_.IntermediateField WithZero Pointwise
open AlgebraicGeometry

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}
variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]
variable [Fact p.Prime] [CharP K p]

/-! ### 1. Principal Divisors -/

section PrincipalDivisors

/-- Conorm `D_0 = Con_{F/K(x)}(P_0)` of the place at infinity `P_0 = Place.infty K`. -/
noncomputable def inftyConormDivisor :
    Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
  Divisor.conorm K (FunctionField K L s r α pPoly qPoly nExp mExp)
    (WeilDivisor.ofPoint (Place.infty K))

/-- Unfolding of `inftyConormDivisor`. -/
theorem inftyConormDivisor_def :
    inftyConormDivisor (K := K) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) =
      Divisor.conorm K (FunctionField K L s r α pPoly qPoly nExp mExp)
        (WeilDivisor.ofPoint (Place.infty K)) := rfl

/-- **Principal divisor of `p_i(x)`** (`i ∈ I`, including `i = 0`):
`(p_i(x))_F = p ^ n Q_i - d_i D_0`. -/
theorem principal_pPoly (i : ℕ) (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    Divisor.principal (isFunctionField (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      (Units.mk0 (algebraMap K[X] (FunctionField K L s r α pPoly qPoly nExp mExp) (pPoly i))
        (by
          rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K)]
          refine (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero ?_)
          rcases eq_or_ne i 0 with rfl | hi0
          · rw [heq.pPoly_zero]; exact one_ne_zero
          · exact (heq.pPoly_irreducible ((mem_poleIndexSet_iff_of_ne_zero hi0).mp hi)).ne_zero)) =
      (p ^ n : ℤ) • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) i hi) -
        (placeDeg pPoly i : ℤ) • inftyConormDivisor (K := K) (L := L) (s := s) (r := r) (α := α)
          (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) := by
  let F := FunctionField K L s r α pPoly qPoly nExp mExp
  have hpi0 : pPoly i ≠ 0 := by
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [heq.pPoly_zero]; exact one_ne_zero
    · exact (heq.pPoly_irreducible ((mem_poleIndexSet_iff_of_ne_zero hi0).mp hi)).ne_zero
  let u₀ : (RatFunc K)ˣ := Units.mk0 (algebraMap K[X] (RatFunc K) (pPoly i))
    (RatFunc.algebraMap_ne_zero hpi0)
  have hu_eq : Units.map (algebraMap (RatFunc K) F : RatFunc K →* F) u₀ =
      Units.mk0 (algebraMap K[X] F (pPoly i)) (by
        rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K)]
        exact (_root_.map_ne_zero _).mpr u₀.ne_zero) :=
    Units.ext (IsScalarTower.algebraMap_apply K[X] (RatFunc K) F (pPoly i)).symm
  rw [← hu_eq, ← Divisor.conorm_principal K F (IsFunctionField.ratFunc K)
      (isFunctionField (p := p) (n := n))]
  rcases eq_or_ne i 0 with rfl | hi0
  · have h1 : u₀ = 1 := Units.ext (by simp [u₀, heq.pPoly_zero])
    rw [h1, Divisor.principal_one, map_zero, placeDeg_zero, Nat.cast_one, one_zsmul,
      inftyConormDivisor_def, Divisor.conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum]
    have hsing : (Place.finite_setOf_restrict_eq (k' := K) (F' := F) K (RatFunc K)
        (Place.infty K)).toFinset = {ramifiedPlace (p := p) (n := n) 0 hi} := by
      ext Q; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, Set.mem_ofPred_eq]
      rw [eq_ramifiedPlace_iff hi, basePolePlace_zero]
    rw [hsing, Finset.sum_singleton, ramificationIdx_ramifiedPlace, Nat.cast_pow, sub_self]
  · have hirr := heq.pPoly_irreducible ((mem_poleIndexSet_iff_of_ne_zero hi0).mp hi)
    rw [Divisor.principal_irreducible hirr, map_sub, map_nsmul, natCast_zsmul,
      placeDeg_of_ne_zero _ hi0, inftyConormDivisor_def, Divisor.conorm_ofPoint,
      WeilDivisor.ofFinsetWithMultiplicity_eq_sum]
    have hsing : (Place.finite_setOf_restrict_eq (k' := K) (F' := F) K (RatFunc K)
        (Place.adicOfIrreducible hirr)).toFinset = {ramifiedPlace (p := p) (n := n) i hi} := by
      ext Q; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, Set.mem_ofPred_eq]
      rw [eq_ramifiedPlace_iff hi, basePolePlace_of_ne_zero heq hi hi0]
    rw [hsing, Finset.sum_singleton, ramificationIdx_ramifiedPlace, Nat.cast_pow]

/-- **Principal divisor of `q_j(x)`** (`j ∈ J`, including `j = 0`):
`(q_j(x))_F = ∑_{β ∈ rootAddSubgroup L} R_{j, β} - e_j D_0`. -/
theorem principal_qPoly (j : ℕ) (hj : j ∈ zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)) :
    Divisor.principal (isFunctionField (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      (Units.mk0 (algebraMap K[X] (FunctionField K L s r α pPoly qPoly nExp mExp) (qPoly j))
        (by
          rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K)]
          refine (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero ?_)
          rcases eq_or_ne j 0 with rfl | hj0
          · rw [heq.qPoly_zero]; exact one_ne_zero
          · exact (heq.qPoly_irreducible ((mem_zeroIndexSet_iff_of_ne_zero hj0).mp hj)).ne_zero)) =
      (∑ β : rootAddSubgroup L, WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) j hj β)) -
        (zeroPlaceDeg qPoly j : ℤ) • inftyConormDivisor (K := K) (L := L) (s := s) (r := r)
          (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) := by
  classical
  let F := FunctionField K L s r α pPoly qPoly nExp mExp
  have hqj0 : qPoly j ≠ 0 := by
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [heq.qPoly_zero]; exact one_ne_zero
    · exact (heq.qPoly_irreducible ((mem_zeroIndexSet_iff_of_ne_zero hj0).mp hj)).ne_zero
  let u₀ : (RatFunc K)ˣ := Units.mk0 (algebraMap K[X] (RatFunc K) (qPoly j))
    (RatFunc.algebraMap_ne_zero hqj0)
  have hu_eq : Units.map (algebraMap (RatFunc K) F : RatFunc K →* F) u₀ =
      Units.mk0 (algebraMap K[X] F (qPoly j)) (by
        rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K)]
        exact (_root_.map_ne_zero _).mpr u₀.ne_zero) :=
    Units.ext (IsScalarTower.algebraMap_apply K[X] (RatFunc K) F (qPoly j)).symm
  rw [← hu_eq, ← Divisor.conorm_principal K F (IsFunctionField.ratFunc K)
      (isFunctionField (p := p) (n := n))]
  have hcon_S : Divisor.conorm K F (WeilDivisor.ofPoint (baseZeroPlace heq j hj)) =
      ∑ β : rootAddSubgroup L, WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) j hj β) := by
    rw [Divisor.conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum]
    have hbij : (Place.finite_setOf_restrict_eq (k' := K) (F' := F) K (RatFunc K)
        (baseZeroPlace heq j hj)).toFinset = (Finset.univ : Finset (rootAddSubgroup L)).image
          (splitZeroPlace (p := p) (n := n) j hj) := by
      ext Q; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact ⟨fun hQ ↦ let ⟨β, hβ, _⟩ := existsUnique_splitZeroPlace_of_restrict_eq hj hQ
        ⟨β, hβ.symm⟩, fun ⟨β, hβ⟩ ↦ hβ ▸ restrict_splitZeroPlace j hj β⟩
    rw [hbij, Finset.sum_image (fun β₁ _ β₂ _ hEq ↦ (splitZeroPlace_injective hj hj hEq).2)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [ramificationIdx_splitZeroPlace, Nat.cast_one, one_zsmul]
  rcases eq_or_ne j 0 with rfl | hj0
  · have h1 : u₀ = 1 := Units.ext (by simp [u₀, heq.qPoly_zero])
    rw [h1, Divisor.principal_one, map_zero, zeroPlaceDeg_zero, Nat.cast_one, one_zsmul,
      inftyConormDivisor_def, ← baseZeroPlace_zero heq hj, hcon_S, sub_self]
  · have hirr := heq.qPoly_irreducible ((mem_zeroIndexSet_iff_of_ne_zero hj0).mp hj)
    rw [Divisor.principal_irreducible hirr, map_sub, map_nsmul, natCast_zsmul,
      zeroPlaceDeg_of_ne_zero _ hj0, ← baseZeroPlace_of_ne_zero heq hj hj0, hcon_S]
    rfl

/-- **Principal divisor of `genY - β`** for every root `β ∈ rootAddSubgroup L`:
`(y - β)_F = ∑_{j ∈ J} m_j R_{j, β} - ∑_{i ∈ I} n_i Q_i`. -/
theorem principal_genY_sub (β : rootAddSubgroup L) :
    Divisor.principal (isFunctionField (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))
      (Units.mk0 (genY K L s r α pPoly qPoly nExp mExp -
          algebraMap K (FunctionField K L s r α pPoly qPoly nExp mExp) (β : K))
        (genY_sub_ne_zero (p := p) (n := n) β)) =
      (∑ j ∈ (zeroIndexSet r (nZero s r pPoly qPoly nExp mExp)).attach,
        (zeroMult mExp (nZero s r pPoly qPoly nExp mExp) j.1 : ℤ) •
          WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) j.1 j.2 β)) -
      (∑ i ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).attach,
        (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i.1 : ℤ) •
          WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) i.1 i.2)) := by
  classical
  let n₀ := nZero s r pPoly qPoly nExp mExp
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub]
  change _ =
    (∑ j ∈ (zeroIndexSet r n₀).attach, (zeroMult mExp n₀ j.1 : ℤ) •
      WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) j.1 j.2 β)) Q -
    (∑ i ∈ (poleIndexSet s n₀).attach, (poleMult nExp n₀ i.1 : ℤ) •
      WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) i.1 i.2)) Q
  simp only [Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  change _ =
    (∑ j ∈ (zeroIndexSet r n₀).attach, (zeroMult mExp n₀ j.1 : ℤ) *
      (WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) j.1 j.2 β)).coeff Q) -
    (∑ i ∈ (poleIndexSet s n₀).attach, (poleMult nExp n₀ i.1 : ℤ) *
      (WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) i.1 i.2)).coeff Q)
  by_cases hpole : ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s n₀,
      Q.restrict K (RatFunc K) = basePolePlace heq i hi
  · obtain ⟨i, hi, hQ⟩ := hpole
    have hQ_eq := (eq_ramifiedPlace_iff hi).mpr hQ
    subst hQ_eq
    have hzero_sum : ∑ j ∈ (zeroIndexSet r n₀).attach, (zeroMult mExp n₀ j.1 : ℤ) *
        (WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) j.1 j.2 β)).coeff
          (ramifiedPlace (p := p) (n := n) i hi) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [WeilDivisor.coeff_ofPoint_of_ne, mul_zero]
        exact fun hEq ↦ basePolePlace_ne_baseZeroPlace heq hi j.2
          (by rw [← restrict_ramifiedPlace i hi, hEq, restrict_splitZeroPlace])
    have hpole_sum : ∑ i' ∈ (poleIndexSet s n₀).attach, (poleMult nExp n₀ i'.1 : ℤ) *
        (WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (α := α) i'.1 i'.2)).coeff
          (ramifiedPlace (p := p) (n := n) i hi) = (poleMult nExp n₀ i : ℤ) := by
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · rw [WeilDivisor.coeff_ofPoint_self, mul_one]
      · intro i' _ hne
        have hneq : ramifiedPlace (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
            (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i'.1 i'.2 ≠
            ramifiedPlace (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
              (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi := fun hEq ↦
          hne (Subtype.ext (ramifiedPlace_injective (p := p) (n := n) (L := L) (s := s) (r := r)
            (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i'.2 hi hEq))
        rw [WeilDivisor.coeff_ofPoint_of_ne hneq.symm, mul_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_attach _ _))
    rw [ord_ramifiedPlace_genY_sub, hzero_sum, hpole_sum, zero_sub]
  · push Not at hpole
    have hpole_sum : ∑ i ∈ (poleIndexSet s n₀).attach, (poleMult nExp n₀ i.1 : ℤ) *
        (WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) i.1 i.2)).coeff Q = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [WeilDivisor.coeff_ofPoint_of_ne, mul_zero]
        exact fun hEq ↦ hpole i.1 i.2 (by rw [hEq, restrict_ramifiedPlace])
    by_cases hzero : ∃ j : ℕ, ∃ hj : j ∈ zeroIndexSet r n₀,
        Q.restrict K (RatFunc K) = baseZeroPlace heq j hj
    · obtain ⟨j, hj, hQ⟩ := hzero
      obtain ⟨γ, hQ_eq, _⟩ := existsUnique_splitZeroPlace_of_restrict_eq hj hQ
      subst hQ_eq
      have hzero_sum : ∑ j' ∈ (zeroIndexSet r n₀).attach, (zeroMult mExp n₀ j'.1 : ℤ) *
          (WeilDivisor.ofPoint
            (splitZeroPlace (p := p) (n := n) (α := α) j'.1 j'.2 β)).coeff
            (splitZeroPlace (p := p) (n := n) j hj γ) =
          if γ = β then (zeroMult mExp n₀ j : ℤ) else 0 := by
        split_ifs with hγβ
        · subst hγβ; rw [Finset.sum_eq_single ⟨j, hj⟩]
          · rw [WeilDivisor.coeff_ofPoint_self, mul_one]
          · intro j' _ hne
            have hneq : splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
                (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j'.1 j'.2 γ ≠
                splitZeroPlace (p := p) (n := n) j hj γ := fun hEq ↦
              hne (Subtype.ext (splitZeroPlace_injective (p := p) (n := n) (α := α) j'.2 hj hEq).1)
            rw [WeilDivisor.coeff_ofPoint_of_ne hneq.symm, mul_zero]
          · exact fun hnot ↦ False.elim (hnot (Finset.mem_attach _ _))
        · exact Finset.sum_eq_zero fun j' _ ↦ by
            have hneq : splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
                (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j'.1 j'.2 β ≠
                splitZeroPlace (p := p) (n := n) j hj γ := fun hEq ↦
              hγβ (splitZeroPlace_injective (p := p) (n := n) (α := α) hj j'.2 hEq.symm).2
            rw [WeilDivisor.coeff_ofPoint_of_ne hneq.symm, mul_zero]
      rw [hzero_sum, hpole_sum, sub_zero]
      split_ifs with hγβ
      · subst hγβ; exact ord_splitZeroPlace_genY_sub j hj γ
      · exact ord_splitZeroPlace_genY_sub_of_ne j hj (Ne.symm hγβ)
    · push Not at hzero
      have hzero_sum : ∑ j ∈ (zeroIndexSet r n₀).attach, (zeroMult mExp n₀ j.1 : ℤ) *
          (WeilDivisor.ofPoint (splitZeroPlace (p := p) (n := n) j.1 j.2 β)).coeff Q = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [WeilDivisor.coeff_ofPoint_of_ne, mul_zero]
          exact fun hEq ↦ hzero j.1 j.2 (by rw [hEq, restrict_splitZeroPlace])
      rw [ord_genY_sub_eq_zero_of_restrict_ne hpole hzero β, hzero_sum, hpole_sum, sub_zero]

end PrincipalDivisors

/-! ### 2. Power Basis, Local Integral Basis, and Valuation Independence -/

section IntegralBasisAndValuations

/-- The power basis `{1, genY, …, genY ^ (p ^ n - 1)}` of `FunctionField` over `RatFunc K`. -/
noncomputable def powerBasisGenY :
    Module.Basis (Fin (p ^ n)) (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) :=
  (AdjoinRoot.powerBasis (irreducible_monicEquationPolynomial heq).ne_zero).basis.reindex
    (finCongr (by simp [AdjoinRoot.powerBasis_dim, natDegree_monicEquationPolynomial heq]))

/-- The `k`-th vector of `powerBasisGenY` is `genY ^ (k : ℕ)`. -/
@[simp, grind =]
theorem powerBasisGenY_apply (k : Fin (p ^ n)) :
    powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) k =
      genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) := by
  simp only [powerBasisGenY, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis_gen, genY_def, finCongr_symm, finCongr_apply, Fin.val_cast]

/-- **Coordinate regularity away from `{basePolePlace}`**: if `P ∉ {basePolePlace i hi | i ∈ I}`
and `∑ k, z_k * genY ^ k ∈ Q.integers` for every `Q` over `P`, then every `z_k ∈ P.integers`. -/
theorem coord_mem_integers_of_forall_restrict_eq_mem_integers {P : Place K (RatFunc K)}
    (hP : ∀ i (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)),
      P ≠ basePolePlace heq i hi)
    (z : Fin (p ^ n) → RatFunc K)
    (hz : ∀ Q : Place K (FunctionField K L s r α pPoly qPoly nExp mExp),
      Q.restrict K (RatFunc K) = P →
        ∑ k : Fin (p ^ n),
          algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
            genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) ∈ Q.integers) :
    ∀ k : Fin (p ^ n), z k ∈ P.integers := by
  classical
  let F := FunctionField K L s r α pPoly qPoly nExp mExp
  let V := rootAddSubgroup L
  let y := genY K L s r α pPoly qPoly nExp mExp
  let zSum : F := ∑ k : Fin (p ^ n), algebraMap (RatFunc K) F (z k) * y ^ (k : ℕ)
  have hcard : Fintype.card V = p ^ n :=
    card_rootAddSubgroup heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero heq.splits
  let c₀ : K := ∏ᶠ c : {c : V // c ≠ 0}, -(c : K)
  have hc₀ : c₀ ≠ 0 := finprod_ne_zero fun c ↦ by simpa using c.2
  let σ := galoisTrans (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  let qPolyF : V → F[X] := fun β ↦
    ∏ γ ∈ (Finset.univ : Finset V).erase β, (X - C (y + algebraMap K F (γ : K)))
  have hq_self : ∀ β : V, (qPolyF β).eval (y + algebraMap K F (β : K)) = algebraMap K F c₀ := by
    intro β; dsimp only [qPolyF, c₀]
    rw [eval_prod, finprod_eq_prod_of_fintype, map_prod,
      ← Finset.prod_subtype ((Finset.univ : Finset V).erase 0) (by simp)
        (fun c : V ↦ algebraMap K F (-(c : K)))]
    refine Finset.prod_nbij' (fun γ ↦ γ - β) (fun δ ↦ β + δ) ?_ ?_ ?_ ?_ ?_
    · intro γ hγ; rw [Finset.mem_erase] at hγ ⊢
      exact ⟨sub_ne_zero.mpr hγ.1, Finset.mem_univ _⟩
    · intro δ hδ; rw [Finset.mem_erase] at hδ ⊢
      exact ⟨fun h ↦ hδ.1 (add_eq_left.mp h), Finset.mem_univ _⟩
    · intro γ _; abel
    · intro δ _; abel
    · intro γ _
      simp only [eval_sub, eval_X, eval_C, map_neg, AddSubgroup.coe_sub, map_sub]
      ring
  have hq_ne : ∀ {β γ : V}, γ ≠ β → (qPolyF β).eval (y + algebraMap K F (γ : K)) = 0 := by
    intro β γ hne; dsimp only [qPolyF]; rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ γ⟩) (by simp)
  have hlag : ∀ j : Fin (p ^ n), (X ^ (j : ℕ) : F[X]) = C (algebraMap K F c₀⁻¹) *
      ∑ β : V, C ((y + algebraMap K F (β : K)) ^ (j : ℕ)) * qPolyF β := by
    intro j
    have hdeg_rhs : (C (algebraMap K F c₀⁻¹) *
        ∑ β : V, C ((y + algebraMap K F (β : K)) ^ (j : ℕ)) * qPolyF β).degree < (p ^ n : ℕ) := by
      refine (degree_mul_le _ _).trans_lt ?_
      have hdeg_sum : (∑ β : V, C ((y + algebraMap K F (β : K)) ^ (j : ℕ)) * qPolyF β).degree ≤
          ((p ^ n - 1 : ℕ) : WithBot ℕ) := by
        refine (degree_sum_le _ _).trans ?_
        rw [Finset.sup_le_iff]
        intro β _
        refine (degree_mul_le _ _).trans ?_
        have hdegq : (qPolyF β).degree = ((p ^ n - 1 : ℕ) : WithBot ℕ) := by
          dsimp only [qPolyF]; rw [degree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
          simp only [degree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ β), Finset.card_univ, hcard]
        calc (C ((y + algebraMap K F (β : K)) ^ (j : ℕ))).degree + (qPolyF β).degree
            ≤ 0 + ((p ^ n - 1 : ℕ) : WithBot ℕ) := add_le_add degree_C_le hdegq.le
          _ = ((p ^ n - 1 : ℕ) : WithBot ℕ) := zero_add _
      calc (C (algebraMap K F c₀⁻¹)).degree +
            (∑ β : V, C ((y + algebraMap K F (β : K)) ^ (j : ℕ)) * qPolyF β).degree
          ≤ 0 + ((p ^ n - 1 : ℕ) : WithBot ℕ) := add_le_add degree_C_le hdeg_sum
        _ < (p ^ n : ℕ) := by
            rw [zero_add]
            exact_mod_cast Nat.sub_lt (pow_pos (Fact.out : p.Prime).pos n) Nat.one_pos
    have hdeg_lhs : (X ^ (j : ℕ) : F[X]).degree < (p ^ n : ℕ) := by
      rw [degree_X_pow]; exact_mod_cast j.isLt
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ)
      (v := fun β : V ↦ y + algebraMap K F (β : K)) ?_ ?_ fun γ _ ↦ ?_
    · intro β₁ _ β₂ _ hEq; exact Subtype.ext ((algebraMap K F).injective (add_left_cancel hEq))
    · rw [Finset.card_univ, hcard]; exact (degree_sub_le _ _).trans_lt (max_lt hdeg_lhs hdeg_rhs)
    · rw [eval_X_pow, eval_mul, eval_C]
      have heval_sum :
          (∑ β : V, C ((y + algebraMap K F (β : K)) ^ (j : ℕ)) * qPolyF β).eval
            (y + algebraMap K F (γ : K)) =
          ∑ β : V, (C ((y + algebraMap K F (β : K)) ^ (j : ℕ)) * qPolyF β).eval
            (y + algebraMap K F (γ : K)) :=
        map_sum (evalRingHom (y + algebraMap K F (γ : K))) _ _
      rw [heval_sum, Finset.sum_eq_single γ]
      · rw [eval_mul, eval_C, hq_self γ, mul_left_comm, ← map_mul, inv_mul_cancel₀ hc₀, map_one,
          mul_one]
      · intro β _ hne; rw [eval_mul, eval_C, hq_ne hne.symm, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ γ))
  have hcoeff_eq : ∀ k : Fin (p ^ n), algebraMap (RatFunc K) F (z k) =
      algebraMap K F c₀⁻¹ * ∑ β : V, σ β zSum * (qPolyF β).coeff (k : ℕ) := by
    intro k
    have hsum_poly : ∑ j : Fin (p ^ n), algebraMap (RatFunc K) F (z j) • (X ^ (j : ℕ) : F[X]) =
        C (algebraMap K F c₀⁻¹) * ∑ β : V, C (σ β zSum) * qPolyF β := by
      calc ∑ j : Fin (p ^ n), algebraMap (RatFunc K) F (z j) • (X ^ (j : ℕ) : F[X])
          = ∑ j : Fin (p ^ n), algebraMap (RatFunc K) F (z j) • (C (algebraMap K F c₀⁻¹) *
              ∑ β : V, C ((y + algebraMap K F (β : K)) ^ (j : ℕ)) * qPolyF β) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hlag j]
        _ = C (algebraMap K F c₀⁻¹) * ∑ β : V, (∑ j : Fin (p ^ n),
              C (algebraMap (RatFunc K) F (z j) * (y + algebraMap K F (β : K)) ^ (j : ℕ))) *
              qPolyF β := by
            simp only [smul_eq_C_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [C_mul]; ring
        _ = C (algebraMap K F c₀⁻¹) * ∑ β : V, C (σ β zSum) * qPolyF β := by
            congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
            have hσz : σ β zSum = ∑ j : Fin (p ^ n),
                algebraMap (RatFunc K) F (z j) * (y + algebraMap K F (β : K)) ^ (j : ℕ) := by
              dsimp only [zSum]; rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_mul, AlgEquiv.commutes, map_pow, galoisTrans_genY]
            rw [hσz, map_sum]
    have hkc := congrArg (fun f : F[X] ↦ f.coeff (k : ℕ)) hsum_poly
    rw [finsetSum_coeff, Finset.sum_eq_single k] at hkc
    · simp only [smul_eq_C_mul, coeff_C_mul, coeff_X_pow_self, mul_one, finsetSum_coeff] at hkc
      exact hkc
    · intro j _ hne
      simp only [smul_eq_C_mul, coeff_C_mul, coeff_X_pow,
        ite_eq_right (Fin.val_injective.ne hne).symm, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
  intro k
  have hint : IsIntegral P.integers (algebraMap (RatFunc K) F (z k)) := by
    refine (Place.isIntegral_iff_forall_restrict_eq_mem_integers
      (k := K) (k' := K) (F := RatFunc K) (F' := F)
      (isFunctionField (p := p) (n := n)) P).mpr fun Q hQ ↦ ?_
    rw [hcoeff_eq k]
    refine mul_mem (Q.algebraMap_mem_integers c₀⁻¹) (sum_mem fun β _ ↦ mul_mem ?_ ?_)
    · have hσQ : ((σ β).symm • Q).restrict K (RatFunc K) = P := by rw [Place.restrict_smul, hQ]
      have hmem : zSum ∈ ((σ β).symm • Q).integers := hz ((σ β).symm • Q) hσQ
      rw [Place.mem_integers_smul_iff, AlgEquiv.symm_symm] at hmem
      exact hmem
    · have hy_mem : y ∈ Q.integers := by
        simpa [sub_zero] using
          genY_sub_mem_integers_of_restrict_ne Q (fun i hi hEq ↦ hP i hi (hQ ▸ hEq)) 0
      let φ : Q.integers[X] :=
        ∏ γ ∈ (Finset.univ : Finset V).erase β,
          (X - C (⟨y + algebraMap K F (γ : K), add_mem hy_mem (Q.algebraMap_mem_integers _)⟩ :
            Q.integers))
      have hφ : φ.map Q.integers.subtype = qPolyF β := by
        simp only [φ, qPolyF, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C]
        rfl
      rw [← hφ, coeff_map]; exact Subtype.prop _
  exact (Place.isIntegral_algebraMap_iff_mem_integers (k := K) (F := RatFunc K) (F' := F)
    (P := P)).mp hint

/-- **The power basis `{1, genY, …, genY ^ (p ^ n - 1)}` is an integral basis at every place
`P ∉ {basePolePlace i hi | i ∈ I}`**. -/
theorem isIntegralBasis_powerBasisGenY {P : Place K (RatFunc K)}
    (hP : ∀ i (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)),
      P ≠ basePolePlace heq i hi) :
    P.IsIntegralBasis (FunctionField K L s r α pPoly qPoly nExp mExp)
      (powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)) := by
  let b := powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  rw [Place.isIntegralBasis_iff_isIntegral_iff_repr_mem]; intro x; constructor
  · intro hx
    refine coord_mem_integers_of_forall_restrict_eq_mem_integers hP (b.repr x) fun Q hQ ↦ ?_
    have hsum : ∑ k : Fin (p ^ n), algebraMap (RatFunc K) _ (b.repr x k) *
        genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) = x := by
      have hs := b.sum_repr x
      simp_rw [b, powerBasisGenY_apply, Algebra.smul_def] at hs; exact hs
    rw [hsum]
    exact (Place.isIntegral_iff_forall_restrict_eq_mem_integers
      (isFunctionField (p := p) (n := n)) P).mp hx Q hQ
  · intro hcoord
    have hsum : x = ∑ k : Fin (p ^ n),
        algebraMap P.integers (FunctionField K L s r α pPoly qPoly nExp mExp)
          ⟨b.repr x k, hcoord k⟩ * genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) := by
      have hs := (b.sum_repr x).symm
      simp only [b, powerBasisGenY_apply, Algebra.smul_def] at hs
      convert hs using 2 with k
      rw [IsScalarTower.algebraMap_apply P.integers (RatFunc K)]
      rfl
    rw [hsum]
    refine IsIntegral.sum _ fun k _ ↦ IsIntegral.mul isIntegral_algebraMap (IsIntegral.pow ?_ _)
    rw [Place.isIntegral_iff_forall_restrict_eq_mem_integers (isFunctionField (p := p) (n := n)) P]
    intro Q hQ
    simpa [sub_zero] using
      genY_sub_mem_integers_of_restrict_ne Q (fun i hi hEq ↦ hP i hi (hQ ▸ hEq)) 0

/-- At `ramifiedPlace i hi`, each nonzero basis term `z_k * genY ^ k` has order
`p ^ n * P_i.ord (z_k) - k * n_i`. -/
theorem ord_ramifiedPlace_mul_genY_pow (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) {z : RatFunc K} (hz : z ≠ 0)
    (k : ℕ) :
    (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi).ord
      (algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) z *
        genY K L s r α pPoly qPoly nExp mExp ^ k) =
      (p ^ n : ℤ) * (basePolePlace heq i hi).ord z -
        (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) := by
  have hy_ord : (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi).ord
      (genY K L s r α pPoly qPoly nExp mExp) =
      -(poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) := by
    simpa using ord_ramifiedPlace_genY_sub (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi 0
  have hy_ne : genY K L s r α pPoly qPoly nExp mExp ≠ 0 := by
    simpa using genY_sub_ne_zero (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0
  rw [(ramifiedPlace (p := p) (n := n) i hi).ord_mul ((_root_.map_ne_zero _).mpr hz)
      (pow_ne_zero k hy_ne), Place.ord_algebraMap_restrict K (RatFunc K),
    ramificationIdx_ramifiedPlace, restrict_ramifiedPlace, Place.ord_pow, hy_ord, Nat.cast_pow]
  ring

/-- **Strict ultrametric valuation independence at `ramifiedPlace i hi`**: the orders of nonzero
summands `z_k * genY ^ k` are pairwise distinct modulo `p ^ n`, so the order of
`∑ k, z_k * genY ^ k` equals the minimum of the orders of its nonzero summands. -/
theorem ord_ramifiedPlace_sum_eq_min (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (z : Fin (p ^ n) → RatFunc K) (hne : ∃ k : Fin (p ^ n), z k ≠ 0) :
    ∃ k₀ : Fin (p ^ n), z k₀ ≠ 0 ∧
      (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi).ord
        (∑ k : Fin (p ^ n),
          algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
            genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ)) =
        (ramifiedPlace (p := p) (n := n) i hi).ord
          (algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k₀) *
            genY K L s r α pPoly qPoly nExp mExp ^ (k₀ : ℕ)) ∧
      ∀ k : Fin (p ^ n), z k ≠ 0 →
        (ramifiedPlace (p := p) (n := n) i hi).ord
          (algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k₀) *
            genY K L s r α pPoly qPoly nExp mExp ^ (k₀ : ℕ)) ≤
          (ramifiedPlace (p := p) (n := n) i hi).ord
            (algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
              genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ)) := by
  classical
  let Q := ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi
  let term : Fin (p ^ n) → FunctionField K L s r α pPoly qPoly nExp mExp := fun k ↦
    algebraMap (RatFunc K) _ (z k) * genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ)
  let S := (Finset.univ : Finset (Fin (p ^ n))).filter (fun k ↦ z k ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨k₀, hk₀, hmin⟩ := S.exists_min_image (fun k ↦ Q.ord (term k)) hS
  have hk₀_ne : z k₀ ≠ 0 := (Finset.mem_filter.mp hk₀).2
  have hterm_ne : ∀ k ∈ S, term k ≠ 0 := fun k hk ↦ by
    have hy_ne : genY K L s r α pPoly qPoly nExp mExp ≠ 0 := by
      simpa using genY_sub_ne_zero (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr (Finset.mem_filter.mp hk).2) (pow_ne_zero _ hy_ne)
  have hinj_ord : ∀ {k₁ k₂ : Fin (p ^ n)}, z k₁ ≠ 0 → z k₂ ≠ 0 →
      Q.ord (term k₁) = Q.ord (term k₂) → k₁ = k₂ := by
    intro k₁ k₂ hz1 hz2 hEq
    rw [ord_ramifiedPlace_mul_genY_pow i hi hz1, ord_ramifiedPlace_mul_genY_pow i hi hz2] at hEq
    have hdvd : ((p ^ n : ℕ) : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) *
        (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) :=
      ⟨(basePolePlace heq i hi).ord (z k₁) - (basePolePlace heq i hi).ord (z k₂),
        by push_cast; linarith⟩
    have hgcd : IsCoprime ((p ^ n : ℕ) : ℤ)
        (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (poleMult_coprime heq hi).symm.pow_left n
    obtain ⟨q, hq⟩ := hgcd.dvd_of_dvd_mul_right hdvd
    have hk1 : (k₁ : ℤ) < p ^ n := by exact_mod_cast k₁.isLt
    have hk2 : (k₂ : ℤ) < p ^ n := by exact_mod_cast k₂.isLt
    have hpn_pos : (0 : ℤ) < (p ^ n : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos n
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hneg | rfl | hpos
      · have hle : ((p ^ n : ℕ) : ℤ) * q ≤ -((p ^ n : ℕ) : ℤ) := by nlinarith
        omega
      · rfl
      · have hge : ((p ^ n : ℕ) : ℤ) ≤ ((p ^ n : ℕ) : ℤ) * q := by nlinarith
        omega
    rw [hq0, mul_zero] at hq
    exact Fin.ext (by omega)
  have hstrict : ∀ k ∈ S, k ≠ k₀ → Q.ord (term k₀) < Q.ord (term k) := fun k hk hne ↦
    lt_of_le_of_ne (hmin k hk) fun hEq ↦ hne (hinj_ord (Finset.mem_filter.mp hk).2 hk₀_ne hEq.symm)
  have hsum_eq : ∑ k : Fin (p ^ n), term k = ∑ k ∈ S, term k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hz
    · rfl
    · push Not at hz; simp [term, hz]
  refine ⟨k₀, hk₀_ne, ?_, fun k hk ↦ hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩
  rw [hsum_eq]
  exact Q.ord_sum_eq_of_forall_lt hk₀ (hterm_ne k₀ hk₀) hstrict

/-- **Componentwise valuation characterization at `ramifiedPlace i hi`**: when `∑ k, z_k y^k ≠ 0`,
`a ≤ Q_i.ord (∑ k, z_k y^k)` holds iff `a ≤ Q_i.ord (z_k y^k)` for every `k` with `z_k ≠ 0`. -/
theorem le_ord_ramifiedPlace_sum_iff (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (z : Fin (p ^ n) → RatFunc K) (a : ℤ) :
    (∑ k : Fin (p ^ n),
        algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
          genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) ≠ 0 →
      a ≤ (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi).ord
        (∑ k : Fin (p ^ n),
          algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
            genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ))) ↔
      ∀ k : Fin (p ^ n), z k ≠ 0 →
        a ≤ (ramifiedPlace (p := p) (n := n) i hi).ord
          (algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
            genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ)) := by
  by_cases hne : ∃ k : Fin (p ^ n), z k ≠ 0
  · obtain ⟨k₀, hk₀_ne, hord_eq, hmin⟩ := ord_ramifiedPlace_sum_eq_min (p := p) (n := n) (L := L)
      (α := α) i hi z hne
    have hsum_ne : ∑ k : Fin (p ^ n),
        algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
          genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) ≠ 0 := by
      let b := powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      intro h0
      have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent z
        (by simpa [b, powerBasisGenY_apply, Algebra.smul_def] using h0) k₀
      exact hk₀_ne hlin
    rw [hord_eq]
    exact ⟨fun h k hk ↦ le_trans (h hsum_ne) (hmin k hk), fun h _ ↦ h k₀ hk₀_ne⟩
  · push Not at hne
    have hsum0 : ∑ k : Fin (p ^ n),
        algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
          genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hne k]
    exact ⟨fun _ k hk ↦ absurd (hne k) hk, fun _ h0 ↦ absurd hsum0 h0⟩

end IntegralBasisAndValuations

end Papers.arxiv_2605_29311

end
