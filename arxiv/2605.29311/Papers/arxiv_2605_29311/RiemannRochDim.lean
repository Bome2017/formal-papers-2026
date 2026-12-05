module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang and Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.FieldTheory.FunctionField.WeierstrassSemigroup
public import Papers.arxiv_2605_29311.LinearizedBasis

/-!
# Riemann–Roch Decomposition and Dimension Formula on Linearized Function Fields

This module establishes the direct-sum decomposition of Riemann–Roch spaces $\mathcal{L}(D)$
supported on the totally ramified pole places $\{Q_i \mid i \in I\}$ of a linearized function field
$F = K(x, y)$ over $K(x)$, together with the closed Riemann–Roch dimension formulas for divisors
supported on $\{Q_i \mid i \in I\}$.

## Main declarations

- `Papers.«arxiv-2605.29311».genYPowUnit`,
  `Papers.«arxiv-2605.29311».componentBaseDivisor`,
  `Papers.«arxiv-2605.29311».mulGenYPowLinearMap`,
  `Papers.«arxiv-2605.29311».componentSubmodule`: unit powers $y^k \in F^\times$, base
  divisors $(D + (y^k)_F)|_{K(x)}$ on $K(x)$, and component subspaces
  $\mathcal{L}((D + (y^k)_F)|_{K(x)}) y^k \subseteq F$.
- `Papers.«arxiv-2605.29311».mul_genY_pow_mem_riemannRochSpace_iff`,
  `Papers.«arxiv-2605.29311».sum_mul_genY_pow_mem_riemannRochSpace_iff`,
  `Papers.«arxiv-2605.29311».riemannRochSpaceEquivPi`,
  `Papers.«arxiv-2605.29311».riemannRochSpace_eq_iSup`,
  `Papers.«arxiv-2605.29311».iSupIndep_componentSubmodule`,
  `Papers.«arxiv-2605.29311».dim_eq_sum_dim_componentBaseDivisor`: direct-sum decomposition
  $$\mathcal{L}(D) = \bigoplus_{k=0}^{p^n - 1} \mathcal{L}\bigl((D + (y^k)_F)|_{K(x)}\bigr) y^k$$
  for divisors $D$ with $\mathrm{supp}(D) \subseteq \{Q_i \mid i \in I\}$.
- `Papers.«arxiv-2605.29311».componentBaseDivisor_eq_sum`: explicit prime-divisor expansion
  of $(D + (y^k)_F)|_{K(x)}$ for $0 \le k < p^n$.
- `Papers.«arxiv-2605.29311».dim_of_support_subset_ramifiedPlace`,
  `Papers.«arxiv-2605.29311».dim_sum_ramifiedPlace_of_equiv`,
  `Papers.«arxiv-2605.29311».dim_sum_ramifiedPlace_of_inj`,
  `Papers.«arxiv-2605.29311».dim_zsmul_ramifiedPlace`: closed floor-sum formulas for
  $\ell(D)$ in intrinsic, permutation-indexed, embedding-indexed, and single-place forms.

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- `\label{LD_oplus}`: `Papers.«arxiv-2605.29311».sum_mul_genY_pow_mem_riemannRochSpace_iff`,
  `Papers.«arxiv-2605.29311».riemannRochSpaceEquivPi`,
  `Papers.«arxiv-2605.29311».riemannRochSpace_eq_iSup`,
  `Papers.«arxiv-2605.29311».iSupIndep_componentSubmodule`.
- `\label{D_dim}`: `Papers.«arxiv-2605.29311».dim_sum_ramifiedPlace_of_equiv`,
  `Papers.«arxiv-2605.29311».dim_of_support_subset_ramifiedPlace`,
  `Papers.«arxiv-2605.29311».dim_sum_ramifiedPlace_of_inj`,
  `Papers.«arxiv-2605.29311».dim_zsmul_ramifiedPlace`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29311

open TauCeti

open _root_.Polynomial
open scoped WithZero
open _root_.TauCeti.AlgebraicGeometry

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}
variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]
variable [Fact p.Prime] [CharP K p]

/-! ### 1. Component Divisors and Component Submodules -/

section ComponentObjects

/-- The generator `genY` is nonzero in `FunctionField`. -/
theorem genY_ne_zero : genY K L s r α pPoly qPoly nExp mExp ≠ 0 := by
  simpa using genY_sub_ne_zero (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0

/-- The power `genY ^ k` packaged as a unit in `(FunctionField ...)ˣ`. -/
def genYPowUnit (k : ℕ) : (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ :=
  Units.mk0 (genY K L s r α pPoly qPoly nExp mExp ^ k)
    (pow_ne_zero k (genY_ne_zero (p := p) (n := n)))

/-- Unfolding of `genYPowUnit`. -/
theorem genYPowUnit_def (k : ℕ) :
    genYPowUnit (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) k =
      Units.mk0 (genY K L s r α pPoly qPoly nExp mExp ^ k)
        (pow_ne_zero k (genY_ne_zero (p := p) (n := n))) := rfl

@[simp, grind =]
theorem coe_genYPowUnit (k : ℕ) :
    ((genYPowUnit (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) k :
      (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ) :
      FunctionField K L s r α pPoly qPoly nExp mExp) =
      genY K L s r α pPoly qPoly nExp mExp ^ k := rfl

@[simp, grind =]
theorem genYPowUnit_zero :
    genYPowUnit (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0 = 1 :=
  Units.ext (by simp)

/-- Maharaj's base divisor `(D + (y^k)_F)|_{K(x)}` on `RatFunc K` associated to a divisor `D` on
`FunctionField` and an exponent `k : ℕ`. -/
def componentBaseDivisor
    (D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)) (k : ℕ) :
    Divisor K (RatFunc K) :=
  (D + Divisor.principal (isFunctionField (p := p) (n := n)) (genYPowUnit k)).restrictSubfield
    (IsFunctionField.ratFunc K)
    (isFunctionField (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp))

/-- Unfolding of `componentBaseDivisor`. -/
theorem componentBaseDivisor_def
    (D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)) (k : ℕ) :
    componentBaseDivisor D k =
      (D + Divisor.principal (isFunctionField (p := p) (n := n)) (genYPowUnit k)).restrictSubfield
        (IsFunctionField.ratFunc K) (isFunctionField (p := p) (n := n)) := rfl

/-- The `K`-linear embedding `RatFunc K →ₗ[K] FunctionField` sending `z ↦ z · y^k`. -/
def mulGenYPowLinearMap (k : ℕ) :
    RatFunc K →ₗ[K] FunctionField K L s r α pPoly qPoly nExp mExp :=
  (LinearMap.mulRight K (genY K L s r α pPoly qPoly nExp mExp ^ k)).comp
    ((Algebra.linearMap (RatFunc K)
      (FunctionField K L s r α pPoly qPoly nExp mExp)).restrictScalars K)

/-- Unfolding of `mulGenYPowLinearMap`. -/
theorem mulGenYPowLinearMap_def (k : ℕ) :
    mulGenYPowLinearMap (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) k =
      (LinearMap.mulRight K (genY K L s r α pPoly qPoly nExp mExp ^ k)).comp
        ((Algebra.linearMap (RatFunc K)
          (FunctionField K L s r α pPoly qPoly nExp mExp)).restrictScalars K) := rfl

@[simp, grind =]
theorem mulGenYPowLinearMap_apply (k : ℕ) (z : RatFunc K) :
    mulGenYPowLinearMap (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) k z =
      algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) z *
        genY K L s r α pPoly qPoly nExp mExp ^ k := rfl

/-- Multiplication by `y^k` after `algebraMap (RatFunc K) FunctionField` is injective. -/
theorem mulGenYPowLinearMap_injective (k : ℕ) :
    Function.Injective (mulGenYPowLinearMap (K := K) (p := p) (n := n) (L := L) (s := s) (r := r)
      (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) k) := by
  intro z₁ z₂ hEq
  simp only [mulGenYPowLinearMap_apply] at hEq
  have hy : genY K L s r α pPoly qPoly nExp mExp ^ k ≠ 0 :=
    pow_ne_zero k (genY_ne_zero (p := p) (n := n))
  exact (algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)).injective
    (mul_right_cancel₀ hy hEq)

/-- The `k`-th component subspace `L((D + (y^k)_F)|_{K(x)}) · y^k` of `FunctionField` over `K`. -/
def componentSubmodule
    (D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)) (k : ℕ) :
    Submodule K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
  (riemannRochSpace (componentBaseDivisor D k)).map (mulGenYPowLinearMap k)

/-- Unfolding of `componentSubmodule`. -/
theorem componentSubmodule_def
    (D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)) (k : ℕ) :
    componentSubmodule D k =
      (riemannRochSpace (componentBaseDivisor D k)).map (mulGenYPowLinearMap k) := rfl

@[simp, grind =]
theorem mem_componentSubmodule_iff
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)} {k : ℕ}
    {f : FunctionField K L s r α pPoly qPoly nExp mExp} :
    f ∈ componentSubmodule D k ↔
      ∃ z ∈ riemannRochSpace (componentBaseDivisor D k),
        algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) z *
          genY K L s r α pPoly qPoly nExp mExp ^ k = f := by
  rw [componentSubmodule_def, Submodule.mem_map]
  simp only [mulGenYPowLinearMap_apply]

/-- For any divisor `D` on `FunctionField`, any `k : ℕ`, and any `z : RatFunc K`,
`z · y^k ∈ L(D)` holds if and only if `z ∈ L((D + (y^k)_F)|_{K(x)})`. -/
theorem mul_genY_pow_mem_riemannRochSpace_iff
    (D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)) (k : ℕ) (z : RatFunc K) :
    algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) z *
      genY K L s r α pPoly qPoly nExp mExp ^ k ∈ riemannRochSpace D ↔
      z ∈ riemannRochSpace (componentBaseDivisor D k) := by
  rw [componentBaseDivisor_def,
    ← Divisor.algebraMap_mem_riemannRochSpace_iff _ (IsFunctionField.ratFunc K)
      (isFunctionField (p := p) (n := n))]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hzF : algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) z ≠ 0 :=
      (_root_.map_ne_zero _).mpr hz
    have hyF : genY K L s r α pPoly qPoly nExp mExp ^ k ≠ 0 :=
      pow_ne_zero k (genY_ne_zero (p := p) (n := n))
    rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hzF hyF),
      mem_riemannRochSpace_iff_neg_le_ord hzF]
    refine forall_congr' fun Q ↦ ?_
    rw [Q.ord_mul hzF hyF, WeilDivisor.coeff_add, Divisor.coeff_principal, coe_genYPowUnit]
    omega

/-- Every component subspace `L((D + (y^k)_F)|_{K(x)}) · y^k` is contained in `L(D)`. -/
theorem componentSubmodule_le_riemannRochSpace
    (D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)) (k : ℕ) :
    componentSubmodule D k ≤ riemannRochSpace D := by
  rintro f ⟨z, hz, rfl⟩
  exact (mul_genY_pow_mem_riemannRochSpace_iff D k z).mpr hz

end ComponentObjects

/-! ### 2. Direct-Sum Decomposition of Riemann–Roch Spaces -/

section DirectSumDecomposition

/-- For a divisor `D` supported within `{ramifiedPlace i hi | i ∈ I}` and coefficients
`z : Fin (p ^ n) → RatFunc K`, the linear combination `∑ k, z_k y^k` belongs to `L(D)` if and only
if each individual summand `z_k y^k` belongs to `L(D)`. -/
theorem sum_mul_genY_pow_mem_riemannRochSpace_iff
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi)
    (z : Fin (p ^ n) → RatFunc K) :
    ∑ k : Fin (p ^ n),
      algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
        genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) ∈ riemannRochSpace D ↔
      ∀ k : Fin (p ^ n),
        algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
          genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) ∈ riemannRochSpace D := by
  let F := FunctionField K L s r α pPoly qPoly nExp mExp
  let n₀ := nZero s r pPoly qPoly nExp mExp
  let y := genY K L s r α pPoly qPoly nExp mExp
  let b := powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  refine ⟨fun hzSum k ↦ ?_, fun hall ↦ sum_mem fun k _ ↦ hall k⟩
  rcases eq_or_ne (z k) 0 with hzk0 | hzk
  · simp [hzk0]
  have hzF : algebraMap (RatFunc K) F (z k) ≠ 0 := (_root_.map_ne_zero _).mpr hzk
  have hyF : y ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (genY_ne_zero (p := p) (n := n))
  have hsum_ne : ∑ j : Fin (p ^ n), algebraMap (RatFunc K) F (z j) * y ^ (j : ℕ) ≠ 0 := by
    intro h0
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent z
      (by simpa only [b, y, powerBasisGenY_apply, Algebra.smul_def] using h0) k
    exact hzk hlin
  rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hzF hyF)]
  intro Q
  by_cases hpole : ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s n₀,
      Q.restrict K (RatFunc K) = basePolePlace heq i hi
  · obtain ⟨i, hi, hQ⟩ := hpole
    rw [(eq_ramifiedPlace_iff hi).mpr hQ]
    have hQi := (mem_riemannRochSpace_iff_neg_le_ord hsum_ne).mp hzSum
      (ramifiedPlace (p := p) (n := n) i hi)
    exact (le_ord_ramifiedPlace_sum_iff i hi z _).mp (fun _ ↦ hQi) k hzk
  · push Not at hpole
    have hcoeff0 : ∀ Q' : Place K F, Q'.restrict K (RatFunc K) = Q.restrict K (RatFunc K) →
        D.coeff Q' = 0 := fun Q' hQ' ↦ by
      by_contra hne
      obtain ⟨i, hi, rfl⟩ := hsupp Q' (WeilDivisor.mem_support_iff.mpr hne)
      rw [restrict_ramifiedPlace] at hQ'
      exact hpole i hi hQ'.symm
    have hcoord := coord_mem_integers_of_forall_restrict_eq_mem_integers
      (P := Q.restrict K (RatFunc K)) hpole z fun Q' hQ' ↦ by
        have hval := mem_riemannRochSpace_iff.mp hzSum Q'
        rw [hcoeff0 Q' hQ', WithZero.exp_zero] at hval
        exact Q'.mem_integers_iff.mpr hval
    have hzk_int : algebraMap (RatFunc K) F (z k) ∈ Q.integers :=
      (Place.mem_integers_restrict_iff K (RatFunc K) Q (z k)).mp (hcoord k)
    have hy_int : y ∈ Q.integers := by
      simpa [y, sub_zero] using genY_sub_mem_integers_of_restrict_ne Q hpole 0
    have hmul_int : algebraMap (RatFunc K) F (z k) * y ^ (k : ℕ) ∈ Q.integers :=
      mul_mem hzk_int (pow_mem hy_int _)
    rw [hcoeff0 Q rfl, neg_zero]
    exact Q.mem_integers_iff_ord_nonneg.mp hmul_int

/-- Coordinatewise characterization of `∑ k, z_k y^k ∈ L(D)` in terms of `componentBaseDivisor`
for divisors `D` supported within `{ramifiedPlace i hi | i ∈ I}`. -/
theorem sum_mul_genY_pow_mem_riemannRochSpace_iff_componentBaseDivisor
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi)
    (z : Fin (p ^ n) → RatFunc K) :
    ∑ k : Fin (p ^ n),
      algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (z k) *
        genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) ∈ riemannRochSpace D ↔
      ∀ k : Fin (p ^ n), z k ∈ riemannRochSpace (componentBaseDivisor D (k : ℕ)) := by
  rw [sum_mul_genY_pow_mem_riemannRochSpace_iff hsupp]
  exact forall_congr' fun k ↦ mul_genY_pow_mem_riemannRochSpace_iff D (k : ℕ) (z k)

/-- Expansion of any element of `FunctionField` in `powerBasisGenY`. -/
theorem sum_powerBasisGenY_repr
    (x : FunctionField K L s r α pPoly qPoly nExp mExp) :
    ∑ k : Fin (p ^ n),
      algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)
        ((powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
          (qPoly := qPoly) (nExp := nExp) (mExp := mExp)).repr x k) *
        genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) = x := by
  have hs := (powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)).sum_repr x
  simpa only [powerBasisGenY_apply, Algebra.smul_def] using hs

/-- Direct-sum `K`-linear equivalence between `L(D)` and
`∀ k : Fin (p ^ n), L((D + (y^k)_F)|_{K(x)})` for any divisor `D` supported within
`{ramifiedPlace i hi | i ∈ I}`. -/
def riemannRochSpaceEquivPi
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi) :
    riemannRochSpace D ≃ₗ[K]
      ∀ k : Fin (p ^ n), riemannRochSpace (componentBaseDivisor D (k : ℕ)) where
  toFun f k :=
    ⟨(powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)).repr f.1 k,
      (sum_mul_genY_pow_mem_riemannRochSpace_iff_componentBaseDivisor hsupp _).mp
        (by rw [sum_powerBasisGenY_repr]; exact f.2) k⟩
  map_add' f₁ f₂ := by
    ext k
    simp only [Submodule.coe_add, map_add, Finsupp.coe_add, Pi.add_apply]
  map_smul' c f := by
    ext k
    simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply]
    rw [← IsScalarTower.algebraMap_smul (RatFunc K) c f.1, LinearEquiv.map_smul,
      Finsupp.coe_smul, Pi.smul_apply, IsScalarTower.algebraMap_smul]
  invFun g :=
    ⟨∑ k : Fin (p ^ n),
        algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)
          (g k : RatFunc K) * genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ),
      (sum_mul_genY_pow_mem_riemannRochSpace_iff_componentBaseDivisor hsupp
        (fun k ↦ (g k : RatFunc K))).mpr fun k ↦ (g k).2⟩
  left_inv f := Subtype.ext (sum_powerBasisGenY_repr f.1)
  right_inv g := by
    ext k
    let b := powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
    change b.repr (∑ j : Fin (p ^ n),
      algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (g j : RatFunc K) *
        genY K L s r α pPoly qPoly nExp mExp ^ (j : ℕ)) k = (g k : RatFunc K)
    have hrew : ∑ j : Fin (p ^ n),
        algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (g j : RatFunc K) *
          genY K L s r α pPoly qPoly nExp mExp ^ (j : ℕ) =
        ∑ j : Fin (p ^ n), (g j : RatFunc K) • b j :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [b]
        rw [powerBasisGenY_apply, Algebra.smul_def]
    rw [hrew, map_sum, Finsupp.finsetSum_apply]
    simp only [LinearEquiv.map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp, grind =]
theorem riemannRochSpaceEquivPi_apply
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi)
    (f : riemannRochSpace D) (k : Fin (p ^ n)) :
    (riemannRochSpaceEquivPi hsupp f k : RatFunc K) =
      (powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp)).repr
        (f : FunctionField K L s r α pPoly qPoly nExp mExp) k := rfl

@[simp, grind =]
theorem riemannRochSpaceEquivPi_symm_apply
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi)
    (g : ∀ k : Fin (p ^ n), riemannRochSpace (componentBaseDivisor D (k : ℕ))) :
    ((riemannRochSpaceEquivPi hsupp).symm g :
      FunctionField K L s r α pPoly qPoly nExp mExp) =
      ∑ k : Fin (p ^ n),
        algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp)
          (g k : RatFunc K) *
          genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) := rfl

/-- The component subspaces `componentSubmodule D (k : ℕ)` (`k : Fin (p ^ n)`) are independent as
`K`-submodules of `FunctionField`. -/
theorem iSupIndep_componentSubmodule
    (D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)) :
    iSupIndep (fun k : Fin (p ^ n) ↦ componentSubmodule D (k : ℕ)) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum0 k hk
  have hex : ∀ j : Fin (p ^ n), ∃ z : RatFunc K,
      (j ∈ S → v j = algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) z *
        genY K L s r α pPoly qPoly nExp mExp ^ (j : ℕ)) ∧
      (j ∉ S → z = 0) := fun j ↦ by
    by_cases hj : j ∈ S
    · obtain ⟨z, -, hzj⟩ := mem_componentSubmodule_iff.mp (hv j hj)
      exact ⟨z, fun _ ↦ hzj.symm, fun hnot ↦ absurd hj hnot⟩
    · exact ⟨0, fun hmem ↦ absurd hmem hj, fun _ ↦ rfl⟩
  choose z hz_in hz_out using hex
  let b := powerBasisGenY (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
    (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  have htot : ∑ j : Fin (p ^ n), z j • b j = 0 := by
    have hsplit : ∑ j : Fin (p ^ n), z j • b j = ∑ j ∈ S, v j := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [b]
        rw [powerBasisGenY_apply, Algebra.smul_def, hz_in j hj]
      · intro j _ hj; rw [hz_out j hj, zero_smul]
    exact hsplit.trans hsum0
  have hzk0 : z k = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent z htot k
  rw [hz_in k hk, hzk0, map_zero, zero_mul]

/-- For a divisor `D` supported within `{ramifiedPlace i hi | i ∈ I}`, `L(D)` is the supremum of
its component subspaces `componentSubmodule D (k : ℕ)` over `k : Fin (p ^ n)`. -/
theorem riemannRochSpace_eq_iSup
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi) :
    riemannRochSpace D = ⨆ k : Fin (p ^ n), componentSubmodule D (k : ℕ) := by
  refine le_antisymm ?_ (iSup_le fun k ↦ componentSubmodule_le_riemannRochSpace D (k : ℕ))
  intro f hf
  let g := riemannRochSpaceEquivPi hsupp ⟨f, hf⟩
  have hf_eq : f = ∑ k : Fin (p ^ n),
      algebraMap (RatFunc K) (FunctionField K L s r α pPoly qPoly nExp mExp) (g k : RatFunc K) *
        genY K L s r α pPoly qPoly nExp mExp ^ (k : ℕ) := by
    simpa only [g, riemannRochSpaceEquivPi_apply] using (sum_powerBasisGenY_repr f).symm
  rw [hf_eq]
  refine sum_mem fun k _ ↦ Submodule.mem_iSup_of_mem k ?_
  exact mem_componentSubmodule_iff.mpr ⟨(g k : RatFunc K), (g k).2, rfl⟩

/-- Dimension additivity across the direct-sum decomposition of `L(D)` indexed by `Fin (p ^ n)`. -/
theorem dim_eq_sum_dim_componentBaseDivisor
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi) :
    D.dim = ∑ k : Fin (p ^ n), (componentBaseDivisor D (k : ℕ)).dim := by
  have _ : ∀ k : Fin (p ^ n),
      FiniteDimensional K (riemannRochSpace (componentBaseDivisor D (k : ℕ))) :=
    fun k ↦ finiteDimensional_riemannRochSpace (IsFunctionField.ratFunc K) _
  rw [Divisor.dim_def, (riemannRochSpaceEquivPi hsupp).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun k _ ↦ (Divisor.dim_def _).symm

/-- Dimension additivity across the direct-sum decomposition of `L(D)` indexed by
`Finset.range (p ^ n)`. -/
theorem dim_eq_sum_range_dim_componentBaseDivisor
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi) :
    D.dim = ∑ k ∈ Finset.range (p ^ n), (componentBaseDivisor D k).dim := by
  rw [dim_eq_sum_dim_componentBaseDivisor hsupp, ← Fin.sum_univ_eq_sum_range]

end DirectSumDecomposition

/-! ### 3. Explicit Component Divisor and Closed Riemann–Roch Dimension Formulas -/

section DimensionFormulas

/-- At each base pole place `P_i` (`i ∈ I`), `componentBaseDivisor D k` has coefficient
`⌊(D(Q_i) - k n_i) / p^n⌋`. -/
theorem coeff_componentBaseDivisor_basePolePlace
    (D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)) (k : ℕ) (i : ℕ)
    (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) :
    (componentBaseDivisor D k).coeff (basePolePlace heq i hi) =
      ⌊((D.coeff (ramifiedPlace (p := p) (n := n) i hi) -
          (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌋ := by
  rw [componentBaseDivisor_def,
    Divisor.coeff_restrictSubfield_of_isTotallyRamified _ (IsFunctionField.ratFunc K)
      (isFunctionField (p := p) (n := n))
      (isTotallyRamified_ramifiedPlace (p := p) (n := n) i hi)
      (restrict_ramifiedPlace (p := p) (n := n) i hi)
      (ramificationIdx_ramifiedPlace (p := p) (n := n) i hi)]
  have hy_ord : (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi).ord
      (genY K L s r α pPoly qPoly nExp mExp) =
      -(poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) := by
    simpa using ord_ramifiedPlace_genY_sub (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i hi 0
  rw [WeilDivisor.coeff_add, Divisor.coeff_principal, coe_genYPowUnit, Place.ord_pow, hy_ord]
  have hsub : D.coeff (ramifiedPlace (p := p) (n := n) i hi) +
      (k : ℤ) * -(poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) =
      D.coeff (ramifiedPlace (p := p) (n := n) i hi) -
        (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) := by ring
  rw [hsub]

/-- Away from `{basePolePlace i hi | i ∈ I}`, `componentBaseDivisor D k` has coefficient `0` for
every `0 ≤ k < p ^ n` when `supp(D) ⊆ {ramifiedPlace i hi | i ∈ I}`. -/
theorem coeff_componentBaseDivisor_of_ne_basePolePlace
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi)
    {k : ℕ} (hk : k < p ^ n) {P : Place K (RatFunc K)}
    (hP : ∀ i (hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)),
      P ≠ basePolePlace heq i hi) :
    (componentBaseDivisor D k).coeff P = 0 := by
  let F := FunctionField K L s r α pPoly qPoly nExp mExp
  let n₀ := nZero s r pPoly qPoly nExp mExp
  have hD0 : ∀ Q : Place K F, Q.restrict K (RatFunc K) = P → D.coeff Q = 0 := fun Q hQ ↦ by
    by_contra hne
    obtain ⟨i, hi, rfl⟩ := hsupp Q (WeilDivisor.mem_support_iff.mpr hne)
    rw [restrict_ramifiedPlace] at hQ
    exact hP i hi hQ.symm
  rw [componentBaseDivisor_def]
  refine le_antisymm ?_ ?_
  · have hexQ : ∃ Q : Place K F, Q.restrict K (RatFunc K) = P ∧
        (k : ℤ) * Q.ord (genY K L s r α pPoly qPoly nExp mExp) = 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional
          (IsFunctionField.ratFunc K) (isFunctionField (p := p) (n := n) (L := L) (s := s)
            (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)) P
        exact ⟨Q, hQ, by simp⟩
      · have hcard : 1 < Fintype.card (rootAddSubgroup L) := by
          rw [card_rootAddSubgroup heq.isQLinearized heq.natDegree_eq heq.coeff_one_ne_zero
            heq.splits]
          omega
        obtain ⟨β, hβ0⟩ := Fintype.exists_ne_of_one_lt_card hcard 0
        by_cases hzero : ∃ j : ℕ, ∃ hj : j ∈ zeroIndexSet r n₀, P = baseZeroPlace heq j hj
        · obtain ⟨j, hj, rfl⟩ := hzero
          refine ⟨splitZeroPlace (p := p) (n := n) j hj β, restrict_splitZeroPlace j hj β, ?_⟩
          have hord0 : (splitZeroPlace (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
              (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) j hj β).ord
              (genY K L s r α pPoly qPoly nExp mExp) = 0 := by
            simpa using ord_splitZeroPlace_genY_sub_of_ne (p := p) (n := n) (L := L) (s := s)
              (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
              j hj hβ0.symm
          rw [hord0, mul_zero]
        · push Not at hzero
          obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional
            (IsFunctionField.ratFunc K) (isFunctionField (p := p) (n := n) (L := L) (s := s)
              (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)) P
          dsimp only at hQ
          refine ⟨Q, hQ, ?_⟩
          have hord0 : Q.ord (genY K L s r α pPoly qPoly nExp mExp) = 0 := by
            simpa using ord_genY_sub_eq_zero_of_restrict_ne (p := p) (n := n) (Q := Q)
              (fun i hi ↦ by rw [hQ]; exact hP i hi)
              (fun j hj ↦ by rw [hQ]; exact hzero j hj) 0
          rw [hord0, mul_zero]
    obtain ⟨Q, hQ, hord0⟩ := hexQ
    rw [Divisor.coeff_restrictSubfield]
    refine Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨Q, (Set.Finite.mem_toFinset _).mpr hQ, ?_⟩)
    rw [WeilDivisor.coeff_add, hD0 Q hQ, zero_add, Divisor.coeff_principal, coe_genYPowUnit,
      Place.ord_pow, hord0, Int.cast_zero, zero_div, Int.floor_zero]
  · rw [Divisor.le_coeff_restrictSubfield_iff]
    intro Q hQ
    have hy_nn : 0 ≤ Q.ord (genY K L s r α pPoly qPoly nExp mExp) :=
      Q.mem_integers_iff_ord_nonneg.mp (by
        simpa [sub_zero] using
          genY_sub_mem_integers_of_restrict_ne Q (fun i hi ↦ by rw [hQ]; exact hP i hi) 0)
    rw [WeilDivisor.coeff_add, hD0 Q hQ, zero_add, Divisor.coeff_principal, coe_genYPowUnit,
      Place.ord_pow]
    have hnum_nn : (0 : ℚ) ≤ (((k : ℤ) * Q.ord (genY K L s r α pPoly qPoly nExp mExp) : ℤ) : ℚ) :=
      by exact_mod_cast mul_nonneg (Int.natCast_nonneg k) hy_nn
    exact Int.floor_nonneg.mpr (div_nonneg hnum_nn (Nat.cast_nonneg _))

/-- Explicit expansion of `(D + (y^k)_F)|_{K(x)}` on `RatFunc K` for `0 ≤ k < p ^ n` and any
divisor `D` supported within `{ramifiedPlace i hi | i ∈ I}`. -/
theorem componentBaseDivisor_eq_sum
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi)
    {k : ℕ} (hk : k < p ^ n) :
    componentBaseDivisor D k =
      ∑ i ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).attach,
        ⌊((D.coeff (ramifiedPlace (p := p) (n := n) i.1 i.2) -
            (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i.1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ •
          WeilDivisor.ofPoint (basePolePlace heq i.1 i.2) := by
  classical
  let n₀ := nZero s r pPoly qPoly nExp mExp
  refine WeilDivisor.ext fun P ↦ ?_
  change (componentBaseDivisor D k).coeff P =
    (∑ i ∈ (poleIndexSet s n₀).attach,
      ⌊((D.coeff (ramifiedPlace (p := p) (n := n) i.1 i.2) -
          (k : ℤ) * (poleMult nExp n₀ i.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ •
        WeilDivisor.ofPoint (basePolePlace heq i.1 i.2)) P
  simp only [Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hex : ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s n₀, P = basePolePlace heq i hi
  · obtain ⟨i, hi, rfl⟩ := hex
    rw [coeff_componentBaseDivisor_basePolePlace, Finset.sum_eq_single ⟨i, hi⟩]
    · change _ = _ * (WeilDivisor.ofPoint (basePolePlace heq i hi)).coeff (basePolePlace heq i hi)
      rw [WeilDivisor.coeff_ofPoint_self, mul_one]
    · intro i' _ hne
      have hPne : basePolePlace heq i hi ≠ basePolePlace heq i'.1 i'.2 := fun hEq ↦
        hne (Subtype.ext (basePolePlace_injective heq hi i'.2 hEq).symm)
      change _ * (WeilDivisor.ofPoint (basePolePlace heq i'.1 i'.2)).coeff
        (basePolePlace heq i hi) = 0
      rw [WeilDivisor.coeff_ofPoint_of_ne hPne, mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_attach _ _))
  · push Not at hex
    rw [coeff_componentBaseDivisor_of_ne_basePolePlace hsupp hk hex]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    change _ * (WeilDivisor.ofPoint (basePolePlace heq i.1 i.2)).coeff P = 0
    rw [WeilDivisor.coeff_ofPoint_of_ne (hex i.1 i.2), mul_zero]

/-- Degree of `componentBaseDivisor D k` for `0 ≤ k < p ^ n` and `supp(D) ⊆ {Q_i | i ∈ I}`. -/
theorem degree_componentBaseDivisor
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi)
    {k : ℕ} (hk : k < p ^ n) :
    (componentBaseDivisor D k).degree =
      ∑ i ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).attach,
        ⌊((D.coeff (ramifiedPlace (p := p) (n := n) i.1 i.2) -
            (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i.1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌋ *
          (placeDeg pPoly i.1 : ℤ) := by
  rw [componentBaseDivisor_eq_sum hsupp hk, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, degree_basePolePlace]

/-- Intrinsic `ℕ`-valued Riemann–Roch dimension formula for any divisor `D` supported within
`{ramifiedPlace i hi | i ∈ I}`. -/
theorem dim_of_support_subset_ramifiedPlace_toNat
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi) :
    D.dim =
      ∑ k ∈ Finset.range (p ^ n),
        ((∑ i ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).attach,
            ⌊((D.coeff (ramifiedPlace (p := p) (n := n) i.1 i.2) -
                (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i.1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly i.1 : ℤ)) + 1).toNat := by
  rw [dim_eq_sum_range_dim_componentBaseDivisor hsupp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Divisor.dim_ratFunc, degree_componentBaseDivisor hsupp (Finset.mem_range.mp hk)]

/-- Intrinsic `ℤ`-valued `max 0` Riemann–Roch dimension formula for any divisor `D` supported
within `{ramifiedPlace i hi | i ∈ I}`. -/
theorem dim_of_support_subset_ramifiedPlace
    {D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp)}
    (hsupp : ∀ Q ∈ D.support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi) :
    (D.dim : ℤ) =
      ∑ k ∈ Finset.range (p ^ n),
        max (0 : ℤ)
          ((∑ i ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).attach,
              ⌊((D.coeff (ramifiedPlace (p := p) (n := n) i.1 i.2) -
                  (k : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i.1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ *
                (placeDeg pPoly i.1 : ℤ)) + 1) := by
  rw [dim_of_support_subset_ramifiedPlace_toNat hsupp, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by omega

private lemma support_sum_ramifiedPlace_subset {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (a : Fin t → ℤ) :
    ∀ Q ∈ (∑ r₀ : Fin t,
        a r₀ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r)
          (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
          (idx r₀).1 (idx r₀).2)).support,
      ∃ i : ℕ, ∃ hi : i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        Q = ramifiedPlace (p := p) (n := n) i hi := by
  intro Q hQ
  rw [WeilDivisor.mem_support_iff] at hQ
  by_contra hnot
  push Not at hnot
  apply hQ
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun r₀ _ ↦ ?_
  change (a r₀ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2)).coeff
    Q = 0
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hnot (idx r₀).1 (idx r₀).2),
    mul_zero]

private lemma coeff_sum_ramifiedPlace_of_inj_apply {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (a : Fin t → ℤ)
    (r₀ : Fin t) :
    (∑ r₁ : Fin t,
      a r₁ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r)
        (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        (idx r₁).1 (idx r₁).2)).coeff
      (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) = a r₀ := by
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single r₀]
  · change (a r₀ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n)
      (idx r₀).1 (idx r₀).2)).coeff (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) = a r₀
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
  · intro r₁ _ hne
    have hQne : ramifiedPlace (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) (idx r₀).1 (idx r₀).2 ≠
        ramifiedPlace (p := p) (n := n) (idx r₁).1 (idx r₁).2 := fun hEq ↦
      hne (idx.injective (Subtype.ext (ramifiedPlace_injective (idx r₀).2 (idx r₁).2 hEq))).symm
    change (a r₁ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n)
      (idx r₁).1 (idx r₁).2)).coeff (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) = 0
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQne, mul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ r₀))

private lemma coeff_sum_ramifiedPlace_of_inj_of_forall_ne {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (a : Fin t → ℤ)
    {i : poleIndexSet s (nZero s r pPoly qPoly nExp mExp)} (hi : ∀ r₀ : Fin t, idx r₀ ≠ i) :
    (∑ r₁ : Fin t,
      a r₁ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r)
        (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        (idx r₁).1 (idx r₁).2)).coeff
      (ramifiedPlace (p := p) (n := n) i.1 i.2) = 0 := by
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
  have hQne : ramifiedPlace (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) i.1 i.2 ≠
      ramifiedPlace (p := p) (n := n) (idx r₁).1 (idx r₁).2 := fun hEq ↦
    hi r₁ (Subtype.ext (ramifiedPlace_injective (idx r₁).2 i.2 hEq.symm))
  change (a r₁ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n)
    (idx r₁).1 (idx r₁).2)).coeff (ramifiedPlace (p := p) (n := n) i.1 i.2) = 0
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQne, mul_zero]

private lemma sum_attach_floor_of_inj {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (a : Fin t → ℤ) (k : ℕ) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    let D : Divisor K (FunctionField K L s r α pPoly qPoly nExp mExp) :=
      ∑ r₀ : Fin t, a r₀ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n)
        (idx r₀).1 (idx r₀).2)
    ∑ i ∈ (poleIndexSet s n₀).attach,
      ⌊((D.coeff (ramifiedPlace (p := p) (n := n) i.1 i.2) -
          (k : ℤ) * (poleMult nExp n₀ i.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
        (placeDeg pPoly i.1 : ℤ) =
      (∑ r₀ : Fin t,
          ⌊((a r₀ - (k : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r₀).1 : ℤ)) +
        (∑ i ∈ poleIndexSet s n₀ \ Finset.univ.image (Subtype.val ∘ idx),
          ⌊((-(k : ℤ) * (poleMult nExp n₀ i : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
            (placeDeg pPoly i : ℤ)) := by
  classical
  intro n₀ D
  let I := poleIndexSet s n₀
  let S₁ : Finset I := Finset.univ.map idx
  have hattach_univ : I.attach = (Finset.univ : Finset I) := rfl
  rw [hattach_univ, ← Finset.sum_sdiff (Finset.subset_univ S₁), add_comm]
  congr 1
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [coeff_sum_ramifiedPlace_of_inj_apply]
  · refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_sdiff, Finset.mem_map] at hi
      rw [Finset.mem_sdiff]
      refine ⟨i.2, fun hmem ↦ hi.2 ?_⟩
      obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.mp hmem
      exact ⟨r₀, Finset.mem_univ r₀, Subtype.ext hr₀⟩
    · intro i₁ _ i₂ _ hEq
      exact Subtype.ext hEq
    · intro m hm
      rw [Finset.mem_sdiff] at hm
      refine ⟨⟨m, hm.1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ hm.2 ?_⟩, rfl⟩
      obtain ⟨r₀, -, hr₀⟩ := Finset.mem_map.mp hmem
      exact Finset.mem_image.mpr ⟨r₀, Finset.mem_univ r₀, congrArg Subtype.val hr₀⟩
    · intro i hi
      rw [Finset.mem_sdiff, Finset.mem_map] at hi
      have hne : ∀ r₀ : Fin t, idx r₀ ≠ i := fun r₀ hEq ↦ hi.2 ⟨r₀, Finset.mem_univ r₀, hEq⟩
      rw [coeff_sum_ramifiedPlace_of_inj_of_forall_ne idx a hne, zero_sub, neg_mul]

/-- Multipoint Riemann–Roch dimension formula (`ℤ`-valued `max 0` form) for any `Fin t` embedding
into `poleIndexSet`. -/
theorem dim_sum_ramifiedPlace_of_inj {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (a : Fin t → ℤ) :
    (Divisor.dim (∑ r₀ : Fin t,
        a r₀ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r)
          (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
          (idx r₀).1 (idx r₀).2)) : ℤ) =
      ∑ k ∈ Finset.range (p ^ n),
        max (0 : ℤ)
          ((∑ r₀ : Fin t,
              ⌊((a r₀ - (k : ℤ) *
                  (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r₀).1 : ℤ)) +
            (∑ i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp) \
                Finset.univ.image (Subtype.val ∘ idx),
              ⌊((-(k : ℤ) *
                  (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly i : ℤ)) + 1) := by
  rw [dim_of_support_subset_ramifiedPlace
    (support_sum_ramifiedPlace_subset (p := p) (n := n) (L := L) (α := α) idx a)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  exact sum_attach_floor_of_inj (p := p) (n := n) (L := L) (α := α) idx a k

/-- Multipoint Riemann–Roch dimension formula (`ℕ`-valued `.toNat` form) for any `Fin t` embedding
into `poleIndexSet`. -/
theorem dim_sum_ramifiedPlace_of_inj_toNat {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (a : Fin t → ℤ) :
    Divisor.dim (∑ r₀ : Fin t,
      a r₀ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r)
        (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        (idx r₀).1 (idx r₀).2)) =
      ∑ k ∈ Finset.range (p ^ n),
        ((∑ r₀ : Fin t,
            ⌊((a r₀ - (k : ℤ) *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly (idx r₀).1 : ℤ)) +
          (∑ i ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp) \
              Finset.univ.image (Subtype.val ∘ idx),
            ⌊((-(k : ℤ) *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly i : ℤ)) + 1).toNat := by
  apply Nat.cast_injective (R := ℤ)
  rw [dim_sum_ramifiedPlace_of_inj idx a, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by omega

/-- Closed Riemann–Roch dimension formula (`ℤ`-valued `max 0` form) for a divisor
`∑_{r < t} a_r Q_{l_r}` indexed by the first `t` entries (`t ≤ |I|`) of any enumeration
`l : Fin |I| ≃ I` of `poleIndexSet`. -/
theorem dim_sum_ramifiedPlace_of_equiv
    (l : Fin (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card ≃
      poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    {t : ℕ} (ht : t ≤ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card)
    (a : Fin t → ℤ) :
    (Divisor.dim (∑ r₀ : Fin t,
        a r₀ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r)
          (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
          (l (Fin.castLE ht r₀)).1 (l (Fin.castLE ht r₀)).2)) : ℤ) =
      ∑ k ∈ Finset.range (p ^ n),
        max (0 : ℤ)
          ((∑ r₀ : Fin t,
              ⌊((a r₀ - (k : ℤ) *
                  (poleMult nExp (nZero s r pPoly qPoly nExp mExp)
                    (l (Fin.castLE ht r₀)).1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ *
                (placeDeg pPoly (l (Fin.castLE ht r₀)).1 : ℤ)) +
            (∑ r₀ ∈ (Finset.Ico t
                (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card).attach,
              ⌊((-(k : ℤ) *
                  (poleMult nExp (nZero s r pPoly qPoly nExp mExp)
                    (l ⟨r₀.1, (Finset.mem_Ico.mp r₀.2).2⟩).1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ *
                (placeDeg pPoly (l ⟨r₀.1, (Finset.mem_Ico.mp r₀.2).2⟩).1 : ℤ)) + 1) := by
  let n₀ := nZero s r pPoly qPoly nExp mExp
  let idx : Fin t ↪ poleIndexSet s n₀ := (Fin.castLEEmb ht).trans l.toEmbedding
  have hdim := dim_sum_ramifiedPlace_of_inj (K := K) (p := p) (n := n) (L := L) (s := s) (r := r)
    (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx a
  refine hdim.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  congr 2
  congr 1
  symm
  refine Finset.sum_bij (fun r₀ _ ↦ (l ⟨r₀.1, (Finset.mem_Ico.mp r₀.2).2⟩).1) ?_ ?_ ?_ ?_
  · intro r₀ _
    rw [Finset.mem_sdiff]
    refine ⟨(l ⟨r₀.1, (Finset.mem_Ico.mp r₀.2).2⟩).2, fun hmem ↦ ?_⟩
    obtain ⟨r₁, -, hr₁⟩ := Finset.mem_image.mp hmem
    have hEq : Fin.castLE ht r₁ = ⟨r₀.1, (Finset.mem_Ico.mp r₀.2).2⟩ :=
      l.injective (Subtype.ext hr₁)
    have hlt := r₁.isLt
    have hge := (Finset.mem_Ico.mp r₀.2).1
    have hval := congrArg Fin.val hEq
    dsimp only [Fin.val_castLE] at hval
    omega
  · intro r₁ _ r₂ _ hEq
    have hlEq := l.injective (Subtype.ext hEq)
    exact Subtype.ext (congrArg Fin.val hlEq)
  · intro m hm
    rw [Finset.mem_sdiff] at hm
    let u : Fin (poleIndexSet s n₀).card := l.symm ⟨m, hm.1⟩
    have hu_ge : t ≤ u.1 := by
      by_contra hlt
      apply hm.2
      refine Finset.mem_image.mpr ⟨⟨u.1, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, ?_⟩
      change (l u).1 = m
      simp [u]
    have hu_mem : u.1 ∈ Finset.Ico t (poleIndexSet s n₀).card := Finset.mem_Ico.mpr ⟨hu_ge, u.isLt⟩
    refine ⟨⟨u.1, hu_mem⟩, Finset.mem_attach _ _, ?_⟩
    change (l u).1 = m
    simp [u]
  · intro r₀ _
    rfl

/-- `ℕ`-valued `.toNat` version of `dim_sum_ramifiedPlace_of_equiv`. -/
theorem dim_sum_ramifiedPlace_of_equiv_toNat
    (l : Fin (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card ≃
      poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    {t : ℕ} (ht : t ≤ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card)
    (a : Fin t → ℤ) :
    Divisor.dim (∑ r₀ : Fin t,
      a r₀ • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (s := s) (r := r)
        (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        (l (Fin.castLE ht r₀)).1 (l (Fin.castLE ht r₀)).2)) =
      ∑ k ∈ Finset.range (p ^ n),
        ((∑ r₀ : Fin t,
            ⌊((a r₀ - (k : ℤ) *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp)
                  (l (Fin.castLE ht r₀)).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly (l (Fin.castLE ht r₀)).1 : ℤ)) +
          (∑ r₀ ∈ (Finset.Ico t
              (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card).attach,
            ⌊((-(k : ℤ) *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp)
                  (l ⟨r₀.1, (Finset.mem_Ico.mp r₀.2).2⟩).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ *
              (placeDeg pPoly (l ⟨r₀.1, (Finset.mem_Ico.mp r₀.2).2⟩).1 : ℤ)) + 1).toNat := by
  apply Nat.cast_injective (R := ℤ)
  rw [dim_sum_ramifiedPlace_of_equiv l ht a, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by omega

/-- Single-place Riemann–Roch dimension formula (`ℤ`-valued `max 0` form) for `a • Q_l` (`l ∈ I`).
-/
theorem dim_zsmul_ramifiedPlace {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (a : ℤ) :
    (Divisor.dim (a • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (s := s)
        (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l hl)) : ℤ) =
      ∑ k ∈ Finset.range (p ^ n),
        max (0 : ℤ)
          (⌊((a - (k : ℤ) *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly l : ℤ) +
            (∑ i ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).erase l,
              ⌊((-(k : ℤ) *
                  (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly i : ℤ)) + 1) := by
  let idx : Fin 1 ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp) :=
    ⟨fun _ ↦ ⟨l, hl⟩, fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂⟩
  have hdim := dim_sum_ramifiedPlace_of_inj (K := K) (p := p) (n := n) (L := L) (s := s) (r := r)
    (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx (fun _ ↦ a)
  rw [Fin.sum_univ_one] at hdim
  have himg : (Finset.univ : Finset (Fin 1)).image (Subtype.val ∘ idx) = {l} := by
    rw [Finset.univ_unique, Finset.image_singleton]
    rfl
  refine hdim.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Fin.sum_univ_one, himg, Finset.sdiff_singleton_eq_erase]
  rfl

/-- `ℕ`-valued `.toNat` version of `dim_zsmul_ramifiedPlace`. -/
theorem dim_zsmul_ramifiedPlace_toNat {l : ℕ}
    (hl : l ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) (a : ℤ) :
    Divisor.dim (a • WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (L := L) (s := s)
        (r := r) (α := α) (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
        l hl)) =
      ∑ k ∈ Finset.range (p ^ n),
        (⌊((a - (k : ℤ) *
              (poleMult nExp (nZero s r pPoly qPoly nExp mExp) l : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly l : ℤ) +
          (∑ i ∈ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).erase l,
            ⌊((-(k : ℤ) *
                (poleMult nExp (nZero s r pPoly qPoly nExp mExp) i : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly i : ℤ)) + 1).toNat := by
  apply Nat.cast_injective (R := ℤ)
  rw [dim_zsmul_ramifiedPlace hl a, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by omega

end DimensionFormulas

end Papers.arxiv_2605_29311

end
