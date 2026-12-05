module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, Zander Karaganis,
   "Impacted Buildings for GL(2)", arXiv:2601.08365v1, https://arxiv.org/abs/2601.08365. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Building.SerreTree
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2601_08365.IdealTypes
public import Papers.arxiv_2601_08365.TreeBranchCounting
public import Papers.arxiv_2601_08365.UnitFiltration

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Bruhat–Tits Building Dictionary and Canonical Impacted Buildings

Formalizes the Bruhat–Tits building dictionary (Section 5.1, L1150–1168), Proposition 11, the
split apartment `\widetilde{\mathcal{O}}_m`
(Section 5.4, L1623–1655), and the canonical Bruhat–Tits impacted buildings $\mathscr{B}_U$,
$\mathscr{B}_R$, $\mathscr{B}_S$ with their canonical `WayOut` $k \mapsto [\mathcal{O}_k]$
for Malors Espinosa and Zander Karaganis, *Impacted Buildings for $\mathrm{GL}(2)$*
(`arXiv:2601.08365v1`), under standard Lean axioms.

* **Bruhat–Tits vertex graph helpers**: `isUnit_coe_of_irreducible`, `btLocallyFinite`,
  `btVertexGraph_isTree`, `btVertexGraph_isRegularOfDegree`.
* **Building dictionary**: `integralClosureUnitHom`, `mulLeftGL`, `latticeOrderFullRank`,
  `latticeOrderVertex`, `mainOrderVertex`, `dist_mainOrderVertex`,
  `mulLeftGL_unit_fixes_mainOrderVertex`, `idealVertex`, `idealVertex_eq_smul`,
  `idealVertex_eq_iff`, `idealVertex_eq_iff_exists_orderUnits`.
* **Unramified building**: `unramifiedBuildingBT`, `unramifiedWayOutBT` (valid for an arbitrary
  monogenic generator `Δ`, including residue characteristic 2).
* **Ramified building and Proposition 11**: `ramified_adjoin_integerRingEquiv_eq_top`,
  `ramified_mulLeftGL_pi_latticeOrderFullRank`, `ramified_mulLeftGL_pi_mainOrderVertex`,
  `isAdjacent_mainOrderVertex_zero_pi`, `ramifiedBuildingBT`, `ramifiedWayOutBT`.
* **Split apartment and building**: `splitIntegralEquiv`, `splitDelta`,
  `splitDelta_adjoin_eq_top`, `splitAptUnit`, `splitApt`, `dist_splitApt`,
  `mainOrderVertex_one_notMem_range_splitApt`, `splitBuildingBT`, `splitWayOutBT`.

## Source correspondence

Corresponds to Section 5.1 (`L1150–1168`), Proposition `\label{prop: the other lattices
description}` (`L1388–1411`), and the split apartment `\widetilde{\mathcal{O}}_m`
(`L1623–1655`) of `arXiv:2601.08365v1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Matrix ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped Pointwise

namespace Papers.arxiv_2601_08365

private lemma coe_ne_zero {K : Type*} [Field K] [ValuativeRel K] {r : 𝒪[K]} (hr : r ≠ 0) :
    (r : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hr

private lemma algMap_int_eq {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (r : 𝒪[K]) : algebraMap 𝒪[K] L r = algebraMap K L (r : K) := rfl

private lemma isUnit_one_add_mem_max {R : Type*} [CommRing R] [IsLocalRing R] {m : R}
    (hm : m ∈ maximalIdeal R) : IsUnit (1 + m) :=
  notMem_maximalIdeal.mp fun h ↦ Ideal.IsPrime.ne_top inferInstance
    (Ideal.eq_top_of_isUnit_mem _ (by simpa using (maximalIdeal R).sub_mem h hm :
      (1 : R) ∈ maximalIdeal R) isUnit_one)

/-! ### 1. Bruhat–Tits vertex-graph helpers -/

section VertexGraphHelpers

variable {K : Type*} [Field K] [ValuativeRel K]

/-- An irreducible element `p : 𝒪[K]` maps to a unit in `K`. -/
theorem isUnit_coe_of_irreducible {p : 𝒪[K]} (hp : Irreducible p) :
    IsUnit (algebraMap 𝒪[K] K p) :=
  let _ : IsFractionRing 𝒪[K] K :=
    Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
  BruhatTits.isUnit_algebraMap_of_irreducible hp

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Local finiteness of the Bruhat–Tits vertex graph of `PGL_2(K)` (kept as a `def` rather than a
global instance). -/
@[instance_reducible]
def btLocallyFinite {p : 𝒪[K]} (hp : Irreducible p) :
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).LocallyFinite :=
  let _ : IsFractionRing 𝒪[K] K :=
    Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
  BruhatTits.locallyFiniteVertexGraph (K := K) p hp (isUnit_coe_of_irreducible hp)

/-- The Bruhat–Tits vertex graph of `PGL_2(K)` is a tree. -/
theorem btVertexGraph_isTree {p : 𝒪[K]} (hp : Irreducible p) :
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).IsTree :=
  let _ : IsFractionRing 𝒪[K] K :=
    Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
  BruhatTits.vertexGraph_isTree (K := K) hp

/-- The Bruhat–Tits vertex graph of `PGL_2(K)` is regular of degree `Nat.card 𝓀[K] + 1`. -/
theorem btVertexGraph_isRegularOfDegree {p : 𝒪[K]} (hp : Irreducible p)
    [hLF : (BruhatTits.vertexGraph (K := K) (n := 2) p
      (isUnit_coe_of_irreducible hp)).LocallyFinite] :
    (BruhatTits.vertexGraph (K := K) (n := 2) p
      (isUnit_coe_of_irreducible hp)).IsRegularOfDegree (Nat.card 𝓀[K] + 1) :=
  let _ : IsFractionRing 𝒪[K] K :=
    Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
  BruhatTits.vertexGraph_isRegularOfDegree (K := K) p hp

end VertexGraphHelpers

/-! ### 2. The Bruhat–Tits building dictionary -/

section BuildingDictionary

/-- Canonical inclusion of unit groups `(integralClosure 𝒪[K] L)ˣ →* Lˣ`. -/
def integralClosureUnitHom (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L] :
    (integralClosure 𝒪[K] L)ˣ →* Lˣ :=
  Units.map (integralClosure 𝒪[K] L).subtype.toMonoidHom

theorem integralClosureUnitHom_def (K L : Type*) [Field K] [ValuativeRel K] [CommRing L]
    [Algebra K L] :
    integralClosureUnitHom K L = Units.map (integralClosure 𝒪[K] L).subtype.toMonoidHom := by
  rfl

@[simp] theorem coe_integralClosureUnitHom {K L : Type*} [Field K] [ValuativeRel K] [CommRing L]
    [Algebra K L] (u : (integralClosure 𝒪[K] L)ˣ) :
    ((integralClosureUnitHom K L u : Lˣ) : L) = ((u : integralClosure 𝒪[K] L) : L) := by rfl

section LatticesAndMainVertices

variable {K : Type*} [Field K] [ValuativeRel K]

/-- The full-rank `𝒪[K]`-lattice in `K^2` corresponding to `latticeOrder K L p (Δ : L) m`,
namely `diag(1, p^m) • stdLattice 𝒪[K] K 2`. -/
def latticeOrderFullRank {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) :
    BruhatTits.FullRankLattice 𝒪[K] K 2 :=
  BruhatTits.diagOneZPow p (isUnit_coe_of_irreducible hp) m • BruhatTits.stdLattice 𝒪[K] K 2

theorem latticeOrderFullRank_def {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) :
    latticeOrderFullRank hp m =
      BruhatTits.diagOneZPow p (isUnit_coe_of_irreducible hp) m •
        BruhatTits.stdLattice 𝒪[K] K 2 := by
  rfl

/-- The Bruhat–Tits vertex `[𝒪_m]` of `latticeOrderFullRank hp m` for `m : ℤ`. -/
def latticeOrderVertex {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) :
    BruhatTits.LatticeVertex 𝒪[K] K 2 :=
  BruhatTits.LatticeVertex.mk (latticeOrderFullRank hp m)

theorem latticeOrderVertex_def {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) :
    latticeOrderVertex hp m = BruhatTits.LatticeVertex.mk (latticeOrderFullRank hp m) := by rfl

@[simp] theorem latticeOrderVertex_eq_stdApartment {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) :
    latticeOrderVertex hp m = BruhatTits.stdApartment p (isUnit_coe_of_irreducible hp) m := by
  rw [latticeOrderVertex_def, latticeOrderFullRank_def, BruhatTits.stdApartment_apply]

/-- The Bruhat–Tits vertex `[𝒪_n]` of the `n`-th order in the main sequence for `n : ℕ`. -/
def mainOrderVertex {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    BruhatTits.LatticeVertex 𝒪[K] K 2 :=
  latticeOrderVertex hp (n : ℤ)

theorem mainOrderVertex_def {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    mainOrderVertex hp n = latticeOrderVertex hp (n : ℤ) := by rfl

@[simp] theorem mainOrderVertex_eq_stdApartment {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    mainOrderVertex hp n = BruhatTits.stdApartment p (isUnit_coe_of_irreducible hp) (n : ℤ) := by
  rw [mainOrderVertex_def, latticeOrderVertex_eq_stdApartment]

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Isometric distance along `latticeOrderVertex`: `dist [𝒪_i] [𝒪_j] = |i - j|`. -/
theorem dist_latticeOrderVertex {p : 𝒪[K]} (hp : Irreducible p) (i j : ℤ) :
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
      (latticeOrderVertex hp i) (latticeOrderVertex hp j) = (i - j).natAbs := by
  let _ : IsFractionRing 𝒪[K] K :=
    Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
  rw [latticeOrderVertex_eq_stdApartment, latticeOrderVertex_eq_stdApartment]
  exact BruhatTits.dist_stdApartment hp i j

/-- Isometric distance along `mainOrderVertex`: `dist [𝒪_i] [𝒪_j] = Nat.dist i j`. -/
theorem dist_mainOrderVertex {p : 𝒪[K]} (hp : Irreducible p) (i j : ℕ) :
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
      (mainOrderVertex hp i) (mainOrderVertex hp j) = Nat.dist i j := by
  rw [mainOrderVertex_def, mainOrderVertex_def, dist_latticeOrderVertex]
  rcases le_total i j with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij]; omega
  · rw [Nat.dist_eq_sub_of_le_right hji]; omega

theorem latticeOrderVertex_injective {p : 𝒪[K]} (hp : Irreducible p) :
    Function.Injective (latticeOrderVertex (K := K) hp) := by
  let _ : IsFractionRing 𝒪[K] K :=
    Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
  intro i j hij
  rw [latticeOrderVertex_eq_stdApartment, latticeOrderVertex_eq_stdApartment] at hij
  exact BruhatTits.stdApartment_injective (K := K) hp hij

theorem mainOrderVertex_injective {p : 𝒪[K]} (hp : Irreducible p) :
    Function.Injective (mainOrderVertex (K := K) hp) := by
  intro i j h
  exact Int.ofNat.inj (latticeOrderVertex_injective hp h)

theorem isAdjacent_latticeOrderVertex_add_one {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) :
    BruhatTits.IsAdjacent p (latticeOrderVertex hp m) (latticeOrderVertex hp (m + 1)) := by
  let _ : IsFractionRing 𝒪[K] K :=
    Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
  rw [latticeOrderVertex_eq_stdApartment, latticeOrderVertex_eq_stdApartment]
  exact BruhatTits.isAdjacent_stdApartment_add_one (K := K) hp m

theorem isAdjacent_mainOrderVertex_succ {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    BruhatTits.IsAdjacent p (mainOrderVertex hp n) (mainOrderVertex hp (n + 1)) := by
  simpa only [mainOrderVertex_def, Nat.cast_add, Nat.cast_one] using
    isAdjacent_latticeOrderVertex_add_one hp (n : ℤ)

end LatticesAndMainVertices

section MulLeftAndIdeals

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

/-- Matrix representation `Lˣ →* GL (Fin 2) K` of left multiplication by units of `L` in the
basis `ambientBasis hdim hΔ = {1, Δ}`. -/
def mulLeftGL (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) : Lˣ →* GL (Fin 2) K :=
  Units.map ((LinearMap.toMatrixAlgEquiv (ambientBasis hdim hΔ)).toAlgHom.comp
    (Algebra.lmul K L)).toMonoidHom

theorem mulLeftGL_def (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    mulLeftGL hdim hΔ = Units.map ((LinearMap.toMatrixAlgEquiv
      (ambientBasis hdim hΔ)).toAlgHom.comp (Algebra.lmul K L)).toMonoidHom := by
  rfl

theorem coe_mulLeftGL (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (g : Lˣ) :
    (mulLeftGL hdim hΔ g : Matrix (Fin 2) (Fin 2) K) =
      LinearMap.toMatrix (ambientBasis hdim hΔ) (ambientBasis hdim hΔ)
        (LinearMap.mulLeft K (g : L)) := by
  rw [mulLeftGL_def]
  change LinearMap.toMatrix (ambientBasis hdim hΔ) (ambientBasis hdim hΔ)
    (Algebra.lmul K L (g : L)) = _
  rfl

theorem mulLeftGL_mulVec (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (g : Lˣ) (x : L) :
    (mulLeftGL hdim hΔ g : Matrix (Fin 2) (Fin 2) K) *ᵥ (ambientBasis hdim hΔ).equivFun x =
      (ambientBasis hdim hΔ).equivFun ((g : L) * x) := by
  rw [coe_mulLeftGL, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]
  rfl

@[simp] theorem mulLeftGL_algebraMap (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (c : Kˣ) :
    mulLeftGL hdim hΔ (Units.map (algebraMap K L : K →* L) c) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  rw [mulLeftGL_def]
  ext i j
  change (((LinearMap.toMatrixAlgEquiv (ambientBasis hdim hΔ)).toAlgHom.comp
    (Algebra.lmul K L)) (algebraMap K L (c : K))) i j = _
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
    GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem mulLeftGL_injective (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) : Function.Injective (mulLeftGL hdim hΔ) := by
  intro g₁ g₂ h
  apply Units.ext
  have hm := congrArg (fun M : GL (Fin 2) K ↦ (M : Matrix (Fin 2) (Fin 2) K)) h
  rw [mulLeftGL_def] at hm
  change (LinearMap.toMatrixAlgEquiv (ambientBasis hdim hΔ)) (Algebra.lmul K L (g₁ : L)) =
    (LinearMap.toMatrixAlgEquiv (ambientBasis hdim hΔ)) (Algebra.lmul K L (g₂ : L)) at hm
  exact Algebra.lmul_injective ((LinearMap.toMatrixAlgEquiv (ambientBasis hdim hΔ)).injective hm)

theorem equivFun_symm_ambientBasis_apply (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (v : Fin 2 → K) :
    (ambientBasis hdim hΔ).equivFun.symm v =
      algebraMap K L (v 0) + algebraMap K L (v 1) * (Δ : L) := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, ambientBasis_zero, ambientBasis_one,
    Algebra.smul_def, Algebra.smul_def, mul_one]

theorem equivFun_ambientBasis_pair (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (x y : K) :
    (ambientBasis hdim hΔ).equivFun (algebraMap K L x + algebraMap K L y * (Δ : L)) =
      ![x, y] := by
  apply (ambientBasis hdim hΔ).equivFun.symm.injective
  simp only [LinearEquiv.symm_apply_apply, equivFun_symm_ambientBasis_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma mem_latticeOrderFullRank_iff_coords {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ)
    (v : Fin 2 → K) :
    v ∈ latticeOrderFullRank hp m ↔ ∃ a b : 𝒪[K], v = ![(a : K), (b : K) * (p : K) ^ m] := by
  rw [latticeOrderFullRank_def, BruhatTits.mem_smul_fullRankLattice_iff_exists]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha⟩ := hu 0
    obtain ⟨b, hb⟩ := hu 1
    refine ⟨a, b, ?_⟩
    rw [BruhatTits.diagOneZPow_coe]
    ext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i
    · change (1 : K) * u 0 = (a : K)
      rw [one_mul, ← ha]; rfl
    · change (p : K) ^ m * u 1 = (b : K) * (p : K) ^ m
      rw [← hb, mul_comm]; rfl
  · rintro ⟨a, b, rfl⟩
    refine ⟨![(a : K), (b : K)], fun i ↦ by fin_cases i <;> [exact ⟨a, rfl⟩; exact ⟨b, rfl⟩], ?_⟩
    rw [BruhatTits.diagOneZPow_coe]
    ext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i
    · change (1 : K) * (a : K) = (a : K)
      rw [one_mul]
    · change (p : K) ^ m * (b : K) = (b : K) * (p : K) ^ m
      rw [mul_comm]

/-- Lattice dictionary: `v ∈ latticeOrderFullRank hp m` iff
`(ambientBasis hdim hΔ).equivFun.symm v` lies in `latticeOrder K L p (Δ : L) m`. -/
theorem mem_latticeOrderFullRank_iff (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) (v : Fin 2 → K) :
    v ∈ latticeOrderFullRank hp m ↔
      (ambientBasis hdim hΔ).equivFun.symm v ∈ latticeOrder K L p (Δ : L) m := by
  rw [mem_latticeOrderFullRank_iff_coords hp m v, mem_latticeOrder_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, b, ?_⟩
    simp only [equivFun_symm_ambientBasis_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, algMap_int_eq, map_mul, mul_one, mul_assoc]
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b, ?_⟩
    have hv := congrArg (ambientBasis hdim hΔ).equivFun hab.symm
    rw [LinearEquiv.apply_symm_apply] at hv
    rw [hv]
    simp only [Algebra.smul_def, mul_one, ← mul_assoc, ← map_mul, algMap_int_eq,
      equivFun_ambientBasis_pair]

/-- Action dictionary: `v ∈ mulLeftGL hdim hΔ g • latticeOrderFullRank hp m` iff
`(ambientBasis hdim hΔ).equivFun.symm v` lies in the `g`-translate of
`latticeOrder K L p (Δ : L) m`. -/
theorem mulLeftGL_smul_latticeOrderFullRank (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (g : Lˣ) (m : ℤ) (v : Fin 2 → K) :
    v ∈ mulLeftGL hdim hΔ g • latticeOrderFullRank hp m ↔
      (ambientBasis hdim hΔ).equivFun.symm v ∈
        (latticeOrder K L p (Δ : L) m).map
          ((LinearMap.mulLeft K (g : L)).restrictScalars 𝒪[K]) := by
  have hmv : (mulLeftGL hdim hΔ g⁻¹ : Matrix (Fin 2) (Fin 2) K) *ᵥ v =
      (ambientBasis hdim hΔ).equivFun
        (((g⁻¹ : Lˣ) : L) * (ambientBasis hdim hΔ).equivFun.symm v) := by
    simpa only [LinearEquiv.apply_symm_apply] using
      mulLeftGL_mulVec hdim hΔ g⁻¹ ((ambientBasis hdim hΔ).equivFun.symm v)
  rw [BruhatTits.mem_smul_fullRankLattice_iff, ← map_inv, hmv,
    mem_latticeOrderFullRank_iff hdim hΔ hp m, LinearEquiv.symm_apply_apply, Submodule.mem_map]
  constructor
  · intro hv
    refine ⟨((g⁻¹ : Lˣ) : L) * (ambientBasis hdim hΔ).equivFun.symm v, hv, ?_⟩
    change (g : L) * (((g⁻¹ : Lˣ) : L) * _) = _
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  · rintro ⟨w, hw, hwg⟩
    change (g : L) * w = (ambientBasis hdim hΔ).equivFun.symm v at hwg
    have hwinv : ((g⁻¹ : Lˣ) : L) * (ambientBasis hdim hΔ).equivFun.symm v = w := by
      rw [← hwg, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    exact hwinv ▸ hw

private lemma mulLeftGL_smul_latticeOrderFullRank_iff_preimage (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (g : Lˣ) (m : ℤ) (v : Fin 2 → K) :
    v ∈ mulLeftGL hdim hΔ g • latticeOrderFullRank hp m ↔
      ((g⁻¹ : Lˣ) : L) * (ambientBasis hdim hΔ).equivFun.symm v ∈
        latticeOrder K L p (Δ : L) m := by
  rw [BruhatTits.mem_smul_fullRankLattice_iff, ← map_inv]
  have hmv : (mulLeftGL hdim hΔ g⁻¹ : Matrix (Fin 2) (Fin 2) K) *ᵥ v =
      (ambientBasis hdim hΔ).equivFun
        (((g⁻¹ : Lˣ) : L) * (ambientBasis hdim hΔ).equivFun.symm v) := by
    simpa only [LinearEquiv.apply_symm_apply] using
      mulLeftGL_mulVec hdim hΔ g⁻¹ ((ambientBasis hdim hΔ).equivFun.symm v)
  rw [hmv, mem_latticeOrderFullRank_iff hdim hΔ hp m, LinearEquiv.symm_apply_apply]

/-- Every unit `u ∈ orderUnits K L p m` stabilizes `latticeOrderFullRank hp k` for `k ≤ m`. -/
theorem mulLeftGL_unit_fixes_latticeOrderFullRank (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {k m : ℕ} (hkm : k ≤ m) {u : (integralClosure 𝒪[K] L)ˣ}
    (hu : u ∈ orderUnits K L p m) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L u) • latticeOrderFullRank hp (k : ℤ) =
      latticeOrderFullRank hp (k : ℤ) := by
  have huk := orderUnits_le_of_le p hkm hu
  rw [mem_orderUnits_iff] at huk
  apply BruhatTits.FullRankLattice.ext
  intro v
  rw [mulLeftGL_smul_latticeOrderFullRank_iff_preimage hdim hΔ hp,
    mem_latticeOrderFullRank_iff hdim hΔ hp, latticeOrder_natCast_eq_mainOrder hdim p hΔ k]
  change (((u⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) *
    (ambientBasis hdim hΔ).equivFun.symm v) ∈ mainOrder K L p k ↔
    (ambientBasis hdim hΔ).equivFun.symm v ∈ mainOrder K L p k
  refine ⟨fun hx ↦ ?_, fun hx ↦ (mainOrder K L p k).mul_mem huk.2 hx⟩
  have heq : (ambientBasis hdim hΔ).equivFun.symm v =
      (u.1 : L) * (((u⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) *
        (ambientBasis hdim hΔ).equivFun.symm v) := by
    rw [← mul_assoc, ← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Subalgebra.coe_one, one_mul]
  exact heq ▸ (mainOrder K L p k).mul_mem huk.1 hx

/-- Every unit `u ∈ orderUnits K L p m` fixes the vertex `mainOrderVertex hp k` for `k ≤ m`. -/
theorem mulLeftGL_unit_fixes_mainOrderVertex (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {k m : ℕ} (hkm : k ≤ m) {u : (integralClosure 𝒪[K] L)ˣ}
    (hu : u ∈ orderUnits K L p m) :
    mulLeftGL hdim hΔ (integralClosureUnitHom K L u) • mainOrderVertex hp k =
      mainOrderVertex hp k := by
  rw [mainOrderVertex_def, latticeOrderVertex_def, BruhatTits.LatticeVertex.smul_mk,
    mulLeftGL_unit_fixes_latticeOrderFullRank hdim hΔ hp hkm hu]

private lemma isUnit_of_ideal_eq_span (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I : RankTwoIdeal K L p n) {α : mainOrder K L p n}
    (hα : I.ideal = Ideal.span {α}) : IsUnit (α : L) := by
  obtain ⟨a, haI, ha⟩ := (finite_quotient_iff_exists_isUnit hdim hp.ne_zero I.ideal).mp
    I.finite_quotient
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hα ▸ haI)
  rw [hc, Subalgebra.coe_mul] at ha
  exact isUnit_of_mul_isUnit_left ha

/-- The Bruhat–Tits vertex represented by a principal rank-2 ideal `I` of `mainOrder K L p n`. -/
def idealVertex (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) : BruhatTits.LatticeVertex 𝒪[K] K 2 :=
  mulLeftGL hdim hΔ
    (isUnit_of_ideal_eq_span hdim hp I (Classical.choose_spec hpr.principal)).unit •
    mainOrderVertex hp n

theorem idealVertex_eq_smul_unit (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) {α : mainOrder K L p n}
    (hα : I.ideal = Ideal.span {α}) {u : Lˣ} (hu : (u : L) = (α : L)) :
    idealVertex hdim hΔ hp I hpr = mulLeftGL hdim hΔ u • mainOrderVertex hp n := by
  let α₀ := Classical.choose hpr.principal
  have hα₀ : I.ideal = Ideal.span {α₀} := Classical.choose_spec hpr.principal
  have hu₀ := isUnit_of_ideal_eq_span hdim hp I hα₀
  have hsp : (Ideal.span {α₀} : Ideal (mainOrder K L p n)) = Ideal.span {α} := hα₀.symm.trans hα
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hsp ▸ Ideal.subset_span rfl)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hsp.symm ▸ Ideal.subset_span rfl)
  have hrs : s * r = 1 := Subtype.ext <| hu₀.mul_right_cancel (by
    have h1 := congrArg Subtype.val hr; have h2 := congrArg Subtype.val hs
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, one_mul]
    simp only [Subalgebra.coe_mul] at h1 h2
    linear_combination -(r : L) * h2 - h1)
  let s_unit : (mainOrder K L p n)ˣ := ⟨s, r, hrs, mul_comm s r ▸ hrs⟩
  let u_ord : orderUnits K L p n := (orderUnitsEquiv K L p n).symm s_unit
  have hueq : u = hu₀.unit * integralClosureUnitHom K L u_ord.1 := by
    apply Units.ext
    rw [hu, Units.val_mul, coe_integralClosureUnitHom, coe_orderUnitsEquiv_symm_apply,
      IsUnit.unit_spec]
    change (α : L) = (α₀ : L) * (s : L)
    rw [← Subalgebra.coe_mul, ← hs]
  rw [idealVertex, hueq, map_mul, mul_smul,
    mulLeftGL_unit_fixes_mainOrderVertex hdim hΔ hp le_rfl u_ord.2]

/-- Generator independence of `idealVertex`: any generator `α` of `I.ideal` yields
`mulLeftGL hdim hΔ hα.unit • mainOrderVertex hp n`. -/
theorem idealVertex_eq_smul (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) {α : mainOrder K L p n}
    (hα : I.ideal = Ideal.span {α}) (hαu : IsUnit (α : L)) :
    idealVertex hdim hΔ hp I hpr = mulLeftGL hdim hΔ hαu.unit • mainOrderVertex hp n :=
  idealVertex_eq_smul_unit hdim hΔ hp I hpr hα hαu.unit_spec

private lemma mem_mulLeftGL_smul_mainOrder_iff_ideal (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I : RankTwoIdeal K L p n) {α : mainOrder K L p n}
    (hα : I.ideal = Ideal.span {α}) (hαu : IsUnit (α : L)) (v : Fin 2 → K) :
    v ∈ mulLeftGL hdim hΔ hαu.unit • latticeOrderFullRank hp (n : ℤ) ↔
      (ambientBasis hdim hΔ).equivFun.symm v ∈ ((↑) '' (I.ideal : Set (mainOrder K L p n)) :
        Set L) := by
  rw [mulLeftGL_smul_latticeOrderFullRank hdim hΔ hp,
    latticeOrder_natCast_eq_mainOrder hdim p hΔ n, Submodule.mem_map]
  simp only [Set.mem_image, SetLike.mem_coe, hα, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, hw, hvw⟩
    refine ⟨α * ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, ?_⟩
    rw [Subalgebra.coe_mul]; exact hvw
  · rintro ⟨x, ⟨r, rfl⟩, hxv⟩
    refine ⟨(r : L), r.2, ?_⟩
    change (hαu.unit : L) * (r : L) = _
    rw [hαu.unit_spec, ← Subalgebra.coe_mul, hxv]

/-- Lattice homothety characterization of equality of `idealVertex`: two principal rank-2 ideals
`I, J` of `mainOrder K L p n` represent the same Bruhat–Tits vertex iff their embedded
`𝒪[K]`-lattices in `L` are `Kˣ`-homothetic. -/
theorem idealVertex_eq_iff (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I J : RankTwoIdeal K L p n) (hpr₁ : I.ideal.IsPrincipal) (hpr₂ : J.ideal.IsPrincipal) :
    idealVertex hdim hΔ hp I hpr₁ = idealVertex hdim hΔ hp J hpr₂ ↔
      ∃ c : Kˣ, (c : K) • ((↑) '' (I.ideal : Set (mainOrder K L p n)) : Set L) =
        ((↑) '' (J.ideal : Set (mainOrder K L p n)) : Set L) := by
  obtain ⟨α, hα⟩ := hpr₁.principal; obtain ⟨β, hβ⟩ := hpr₂.principal
  have hαu := isUnit_of_ideal_eq_span hdim hp I hα
  have hβu := isUnit_of_ideal_eq_span hdim hp J hβ
  rw [idealVertex_eq_smul hdim hΔ hp I hpr₁ hα hαu,
    idealVertex_eq_smul hdim hΔ hp J hpr₂ hβ hβu, mainOrderVertex_def, latticeOrderVertex_def,
    BruhatTits.LatticeVertex.smul_mk, BruhatTits.LatticeVertex.smul_mk,
    BruhatTits.LatticeVertex.mk_eq_mk_iff, BruhatTits.homothetic_def]
  refine exists_congr fun c ↦ ?_
  rw [BruhatTits.FullRankLattice.ext_iff]
  constructor
  · intro h
    ext x
    have hv := h ((ambientBasis hdim hΔ).equivFun x)
    rw [BruhatTits.mem_scalar_smul_fullRankLattice_iff,
      mem_mulLeftGL_smul_mainOrder_iff_ideal hdim hΔ hp I hα hαu,
      mem_mulLeftGL_smul_mainOrder_iff_ideal hdim hΔ hp J hβ hβu,
      LinearEquiv.map_smul, LinearEquiv.symm_apply_apply] at hv
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ c.ne_zero, ← Units.val_inv_eq_inv_val]
    exact hv
  · intro h v
    have hx := Set.ext_iff.mp h ((ambientBasis hdim hΔ).equivFun.symm v)
    rw [BruhatTits.mem_scalar_smul_fullRankLattice_iff,
      mem_mulLeftGL_smul_mainOrder_iff_ideal hdim hΔ hp I hα hαu,
      mem_mulLeftGL_smul_mainOrder_iff_ideal hdim hΔ hp J hβ hβu,
      LinearEquiv.map_smul]
    rwa [Set.mem_smul_set_iff_inv_smul_mem₀ c.ne_zero, ← Units.val_inv_eq_inv_val] at hx

/-- Generator-and-unit characterization of equality of `idealVertex`: `I = (α)` and `J = (β)`
represent the same Bruhat–Tits vertex iff `β = c • (u * α)` for some `c : Kˣ` and
`u ∈ orderUnits K L p n`. -/
theorem idealVertex_eq_iff_exists_orderUnits (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I J : RankTwoIdeal K L p n) (hpr₁ : I.ideal.IsPrincipal)
    (hpr₂ : J.ideal.IsPrincipal) {α β : mainOrder K L p n} (hα : I.ideal = Ideal.span {α})
    (hβ : J.ideal = Ideal.span {β}) :
    idealVertex hdim hΔ hp I hpr₁ = idealVertex hdim hΔ hp J hpr₂ ↔
      ∃ (c : Kˣ) (u : orderUnits K L p n), (β : L) = (c : K) • ((u.1.1 : L) * (α : L)) := by
  have hαu := isUnit_of_ideal_eq_span hdim hp I hα
  have hβu := isUnit_of_ideal_eq_span hdim hp J hβ
  rw [idealVertex_eq_smul hdim hΔ hp I hpr₁ hα hαu,
    idealVertex_eq_smul hdim hΔ hp J hpr₂ hβ hβu, mainOrderVertex_def, latticeOrderVertex_def,
    BruhatTits.LatticeVertex.smul_mk, BruhatTits.LatticeVertex.smul_mk,
    BruhatTits.LatticeVertex.mk_eq_mk_iff, BruhatTits.homothetic_def]
  constructor
  · rintro ⟨c, hc⟩
    let cL : Lˣ := Units.map (algebraMap K L : K →* L) c
    let w : Lˣ := (cL * hαu.unit)⁻¹ * hβu.unit
    have hc' : mulLeftGL hdim hΔ (cL * hαu.unit) • latticeOrderFullRank hp (n : ℤ) =
        mulLeftGL hdim hΔ hβu.unit • latticeOrderFullRank hp (n : ℤ) := by
      rw [map_mul, mul_smul, mulLeftGL_algebraMap]; exact hc
    have hw_fix : mulLeftGL hdim hΔ w • latticeOrderFullRank hp (n : ℤ) =
        latticeOrderFullRank hp (n : ℤ) := by
      rw [show w = (cL * hαu.unit)⁻¹ * hβu.unit from rfl, map_mul, mul_smul, ← hc', map_inv,
        inv_smul_smul]
    have hmem_main : ∀ (g : Lˣ), mulLeftGL hdim hΔ g • latticeOrderFullRank hp (n : ℤ) =
        latticeOrderFullRank hp (n : ℤ) → (g : L) ∈ mainOrder K L p n := fun g hg ↦ by
      have hv : (ambientBasis hdim hΔ).equivFun (g : L) ∈ latticeOrderFullRank hp (n : ℤ) := by
        rw [← hg, mulLeftGL_smul_latticeOrderFullRank_iff_preimage hdim hΔ hp,
          LinearEquiv.symm_apply_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          latticeOrder_natCast_eq_mainOrder hdim p hΔ n]
        exact (mainOrder K L p n).one_mem
      rw [mem_latticeOrderFullRank_iff hdim hΔ hp, LinearEquiv.symm_apply_apply,
        latticeOrder_natCast_eq_mainOrder hdim p hΔ n] at hv
      exact hv
    have hw1 : (w : L) ∈ mainOrder K L p n := hmem_main w hw_fix
    have hw2 : ((w⁻¹ : Lˣ) : L) ∈ mainOrder K L p n :=
      hmem_main w⁻¹ (by rw [map_inv, inv_smul_eq_iff]; exact hw_fix.symm)
    let wIC : (integralClosure 𝒪[K] L)ˣ :=
      { val := ⟨(w : L), mainOrder_le_integralClosure p n hw1⟩
        inv := ⟨((w⁻¹ : Lˣ) : L), mainOrder_le_integralClosure p n hw2⟩
        val_inv := Subtype.ext (by simp)
        inv_val := Subtype.ext (by simp) }
    refine ⟨c, ⟨wIC, mem_orderUnits_iff.mpr ⟨hw1, hw2⟩⟩, ?_⟩
    have hbw : (β : L) = ((cL * hαu.unit : Lˣ) : L) * (w : L) := by
      rw [← hβu.unit_spec,
        show hβu.unit = (cL * hαu.unit) * w from (mul_inv_cancel_left _ _).symm]
      rfl
    have hcL : ((cL : Lˣ) : L) = algebraMap K L (c : K) := rfl
    rw [hbw]
    change ((cL * hαu.unit : Lˣ) : L) * (w : L) = (c : K) • ((w : L) * (α : L))
    rw [Units.val_mul, hcL, IsUnit.unit_spec, Algebra.smul_def]
    ring
  · rintro ⟨c, u, hbu⟩
    let cL : Lˣ := Units.map (algebraMap K L : K →* L) c
    refine ⟨c, ?_⟩
    have hcL : ((cL : Lˣ) : L) = algebraMap K L (c : K) := rfl
    have hbu' : hβu.unit = cL * hαu.unit * integralClosureUnitHom K L u.1 := Units.ext <| by
      rw [IsUnit.unit_spec, hbu, Units.val_mul, Units.val_mul, hcL, IsUnit.unit_spec,
        coe_integralClosureUnitHom, Algebra.smul_def]
      ring
    rw [hbu', map_mul, map_mul, mul_smul, mul_smul,
      mulLeftGL_unit_fixes_latticeOrderFullRank hdim hΔ hp le_rfl u.2, mulLeftGL_algebraMap]

end MulLeftAndIdeals

end BuildingDictionary

/-! ### 3. Unramified Bruhat–Tits impacted building (`B_U`) -/

section UnramifiedBT

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Canonical **unramified Bruhat–Tits impacted building** $\mathscr{B}_U$ on `vertexGraph`
with single-vertex basin `{[𝒪_0]}` (valid over any nonarchimedean local field `K`, including
residue characteristic `2`, using any monogenic generator `Δ` from
`exists_integralClosure_adjoin_eq_top`). -/
def unramifiedBuildingBT {p : 𝒪[K]} (hp : Irreducible p) :
    ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)) :=
  let _ := btLocallyFinite hp
  unramifiedBuilding
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp))
    (btVertexGraph_isTree hp) (btVertexGraph_isRegularOfDegree hp)
    (le_trans (by decide) (two_le_natCard_residueField K)) (mainOrderVertex hp 0)

@[simp, grind =] theorem unramifiedBuildingBT_basin {p : 𝒪[K]} (hp : Irreducible p) :
    (unramifiedBuildingBT hp).basin = {mainOrderVertex hp 0} := by
  let _ := btLocallyFinite hp
  change (unramifiedBuilding _ _ _ _ _).basin = _
  simp

theorem unramifiedBuildingBT_eq {p : 𝒪[K]} (hp : Irreducible p)
    [hLF : (BruhatTits.vertexGraph (K := K) (n := 2) p
      (isUnit_coe_of_irreducible hp)).LocallyFinite] :
    unramifiedBuildingBT hp =
      unramifiedBuilding
        (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp))
        (btVertexGraph_isTree hp) (btVertexGraph_isRegularOfDegree hp)
        (le_trans (by decide) (two_le_natCard_residueField K)) (mainOrderVertex hp 0) := by
  ext v; simp

/-- Canonical `WayOut` `k ↦ [𝒪_k]` in `unramifiedBuildingBT hp`. -/
def unramifiedWayOutBT {p : 𝒪[K]} (hp : Irreducible p) : (unramifiedBuildingBT hp).WayOut :=
  ImpactedBuilding.WayOut.ofRay (unramifiedBuildingBT hp) (mainOrderVertex hp)
    (dist_mainOrderVertex hp) (by simp) fun hmem ↦ by
      rw [unramifiedBuildingBT_basin, Set.mem_singleton_iff] at hmem
      exact absurd (mainOrderVertex_injective hp hmem) (by decide)

@[simp, grind =] theorem unramifiedWayOutBT_vertex {p : 𝒪[K]} (hp : Irreducible p) (k : ℕ) :
    (unramifiedWayOutBT hp).vertex k = mainOrderVertex hp k := by
  exact congrFun (ImpactedBuilding.WayOut.ofRay_vertex _ _ _ _ _) k

end UnramifiedBT

/-! ### 4. Ramified Proposition 11 and impacted building (`B_R`) -/

section RamifiedBT

section RamifiedProp11

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- In a totally ramified quadratic extension `L/K`, any uniformizer `π : 𝒪[L]` maps via
`integerRingEquivIntegralClosure` to an `𝒪[K]`-algebra generator of `integralClosure 𝒪[K] L`. -/
theorem ramified_adjoin_integerRingEquiv_eq_top [Module.Finite K L]
    (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L) {π : 𝒪[L]}
    (hπ : Irreducible π) :
    Algebra.adjoin 𝒪[K] {TauCeti.integerRingEquivIntegralClosure K L π} = ⊤ := by
  let e := TauCeti.integerRingEquivIntegralClosure K L
  have hgen := (ramified_uniformizer_generator hdim hram hπ).1
  rw [show Algebra.adjoin 𝒪[K] {e π} = (Algebra.adjoin 𝒪[K] {π}).map e.toAlgHom by
      simp [AlgHom.map_adjoin], hgen, eq_top_iff]
  exact fun y _ ↦ Subalgebra.mem_map.mpr ⟨e.symm y, trivial, e.apply_symm_apply y⟩

/-- Lattice equality for a totally ramified uniformizer `π`:
`π 𝒪_n = p^{n+1} 𝒪_{-(n+1)}` in `FullRankLattice 𝒪[K] K 2`. -/
theorem ramified_mulLeftGL_pi_latticeOrderFullRank [Module.Finite K L]
    (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]}
    (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (hΔ_coe : (Δ : L) = (π : L))
    {u : Lˣ} (hu : (u : L) = (π : L)) (n : ℕ) :
    mulLeftGL hdim hΔ u • latticeOrderFullRank hp (n : ℤ) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) ((isUnit_coe_of_irreducible hp).unit ^ (n + 1)) •
        latticeOrderFullRank hp (-(n + 1 : ℤ)) := by
  obtain ⟨-, -, hsq, -, hδ_irr, -⟩ := ramified_uniformizer_generator hdim hram hπ
  set τ : 𝒪[K] := Algebra.trace 𝒪[K] 𝒪[L] π
  set δ : 𝒪[K] := Algebra.norm 𝒪[K] π
  obtain ⟨δ₀, hδ₀⟩ := IsDiscreteValuationRing.associated_of_irreducible 𝒪[K] hp hδ_irr
  have hpi_sq : (π : L) ^ 2 = algebraMap 𝒪[K] L τ * (π : L) -
      algebraMap 𝒪[K] L p * algebraMap 𝒪[K] L (δ₀ : 𝒪[K]) := by
    have h := congrArg (fun t : 𝒪[L] ↦ (t : L)) hsq
    rw [← hδ₀] at h
    push_cast at h
    rw [algMap_int_eq, algMap_int_eq, algMap_int_eq]
    linear_combination h
  let p_unit : Kˣ := (isUnit_coe_of_irreducible hp).unit
  have hp_coe : (p_unit : K) = (p : K) := IsUnit.unit_spec _
  apply BruhatTits.FullRankLattice.ext
  intro v
  let z : L := (ambientBasis hdim hΔ).equivFun.symm v
  have hlhs : v ∈ mulLeftGL hdim hΔ u • latticeOrderFullRank hp (n : ℤ) ↔
      ∃ x y : 𝒪[K], z = (π : L) * (algebraMap 𝒪[K] L x +
        algebraMap 𝒪[K] L (y * p ^ n) * (π : L)) := by
    rw [mulLeftGL_smul_latticeOrderFullRank_iff_preimage hdim hΔ hp, mem_latticeOrder_iff]
    constructor
    · rintro ⟨x, y, hxy⟩
      refine ⟨x, y, ?_⟩
      have hxy' : (π : L) * (((u⁻¹ : Lˣ) : L) * z) =
          (π : L) * (x • (1 : L) + y • (algebraMap K L ((p : K) ^ (n : ℤ)) * (Δ : L))) :=
        congrArg ((π : L) * ·) hxy.symm
      rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at hxy'
      rw [hxy']
      simp only [hu, Algebra.smul_def, mul_one, zpow_natCast, hΔ_coe, algMap_int_eq, map_mul,
        map_pow, mul_assoc]
    · rintro ⟨x, y, hz⟩
      refine ⟨x, y, ?_⟩
      have hz' : ((u⁻¹ : Lˣ) : L) * z = ((u⁻¹ : Lˣ) : L) *
          ((u : L) * (algebraMap 𝒪[K] L x + algebraMap 𝒪[K] L (y * p ^ n) * (π : L))) :=
        congrArg (((u⁻¹ : Lˣ) : L) * ·) (hu ▸ hz)
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hz'
      rw [hz']
      simp only [Algebra.smul_def, mul_one, zpow_natCast, hΔ_coe, algMap_int_eq, map_mul,
        map_pow, mul_assoc]
  have hrhs : v ∈ Matrix.GeneralLinearGroup.scalar (Fin 2) (p_unit ^ (n + 1)) •
      latticeOrderFullRank hp (-(n + 1 : ℤ)) ↔
      ∃ a b : 𝒪[K], z = algebraMap 𝒪[K] L (p ^ (n + 1) * a) +
        algebraMap 𝒪[K] L b * (π : L) := by
    rw [BruhatTits.mem_scalar_smul_fullRankLattice_iff,
      mem_latticeOrderFullRank_iff hdim hΔ hp, LinearEquiv.map_smul, mem_latticeOrder_iff]
    have hpu_nz : (p : K) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (coe_ne_zero hp.ne_zero)
    have hinv_coe : (((p_unit ^ (n + 1))⁻¹ : Kˣ) : K) = ((p : K) ^ (n + 1))⁻¹ := by
      simp [hp_coe]
    have hpow_L : (algebraMap K L (p : K)) ^ (n + 1) *
        algebraMap K L ((p : K) ^ (-(n + 1 : ℤ))) = 1 := by
      rw [← map_pow, ← map_mul, ← zpow_natCast, ← zpow_add₀ (coe_ne_zero hp.ne_zero)]
      simp
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨a, b, ?_⟩
      have hab' : (p : K) ^ (n + 1) •
          (a • (1 : L) + b • (algebraMap K L ((p : K) ^ (-(n + 1 : ℤ))) * (Δ : L))) =
          (p : K) ^ (n + 1) • ((((p_unit ^ (n + 1))⁻¹ : Kˣ) : K) • z) :=
        congrArg ((p : K) ^ (n + 1) • ·) hab
      rw [smul_smul, hinv_coe, mul_inv_cancel₀ hpu_nz, one_smul] at hab'
      rw [← hab']
      simp only [Algebra.smul_def, mul_one, hΔ_coe, algMap_int_eq, map_mul, map_pow]
      linear_combination algebraMap K L (b : K) * (π : L) * hpow_L
    · rintro ⟨a, b, hz⟩
      refine ⟨a, b, ?_⟩
      change _ = _ • z
      rw [hz, hinv_coe]
      simp only [Algebra.smul_def, mul_one, hΔ_coe, algMap_int_eq, map_mul, map_pow, map_inv₀]
      have hpow_neg : algebraMap K L ((p : K) ^ (-(n + 1 : ℤ))) =
          (algebraMap K L (p : K) ^ (n + 1))⁻¹ := by
        rw [_root_.zpow_neg, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast, map_inv₀, map_pow]
      rw [hpow_neg]
      have hL_inv : (algebraMap K L (p : K) ^ (n + 1))⁻¹ * algebraMap K L (p : K) ^ (n + 1) =
          1 := inv_mul_cancel₀ (pow_ne_zero _ (by simp [coe_ne_zero hp.ne_zero]))
      linear_combination -(algebraMap K L (a : K) * hL_inv)
  rw [hlhs, hrhs]
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨-(δ₀ : 𝒪[K]) * y, x + y * p ^ n * τ, ?_⟩
    rw [hxy]
    simp only [map_add, map_mul, map_neg, map_pow]
    linear_combination algebraMap 𝒪[K] L y * algebraMap 𝒪[K] L p ^ n * hpi_sq
  · rintro ⟨a, b, hab⟩
    let y : 𝒪[K] := -((δ₀⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) * a
    let x : 𝒪[K] := b - y * p ^ n * τ
    refine ⟨x, y, ?_⟩
    have hy : -(δ₀ : 𝒪[K]) * y = a := by
      dsimp [y]
      rw [neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]
    rw [hab]
    have hmul : algebraMap 𝒪[K] L (p ^ (n + 1) * a) =
        algebraMap 𝒪[K] L (p ^ (n + 1) * (-(δ₀ : 𝒪[K]) * y)) := by rw [hy]
    rw [hmul]
    simp only [x, map_sub, map_mul, map_neg, map_pow]
    linear_combination -(algebraMap 𝒪[K] L y * algebraMap 𝒪[K] L p ^ n * hpi_sq)

/-- Vertex equality for a totally ramified uniformizer `π`:
`[π 𝒪_n] = [𝒪_{-(n+1)}]` in `LatticeVertex 𝒪[K] K 2`. -/
theorem ramified_mulLeftGL_pi_mainOrderVertex [Module.Finite K L] (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {u : Lˣ} (hu : (u : L) = (π : L)) (n : ℕ) :
    mulLeftGL hdim hΔ u • mainOrderVertex hp n = latticeOrderVertex hp (-(n + 1 : ℤ)) := by
  rw [mainOrderVertex_def, latticeOrderVertex_def, BruhatTits.LatticeVertex.smul_mk,
    ramified_mulLeftGL_pi_latticeOrderFullRank hdim hram hp hπ hΔ hΔ_coe hu n,
    BruhatTits.LatticeVertex.mk_scalar_smul, latticeOrderVertex_def]

end RamifiedProp11

section RamifiedBuilding

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem isAdjacent_mainOrderVertex_zero_neg_one {p : 𝒪[K]} (hp : Irreducible p) :
    BruhatTits.IsAdjacent p (mainOrderVertex hp 0) (latticeOrderVertex hp (-1)) := by
  rw [mainOrderVertex_def, Nat.cast_zero]
  have hadj := isAdjacent_latticeOrderVertex_add_one hp (-1)
  rw [neg_add_cancel] at hadj
  exact BruhatTits.IsAdjacent.symm (isUnit_coe_of_irreducible hp) hadj

/-- Adjacency of `[𝒪_0]` and `[π 𝒪_0]` in the Bruhat–Tits tree for a totally ramified
uniformizer `π`. -/
theorem isAdjacent_mainOrderVertex_zero_pi {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {u : Lˣ} (hu : (u : L) = (π : L)) :
    BruhatTits.IsAdjacent p (mainOrderVertex hp 0)
      (mulLeftGL hdim hΔ u • mainOrderVertex hp 0) := by
  rw [ramified_mulLeftGL_pi_mainOrderVertex hdim hram hp hπ hΔ hΔ_coe hu 0]
  simpa using isAdjacent_mainOrderVertex_zero_neg_one hp

/-- Canonical **ramified Bruhat–Tits impacted building** $\mathscr{B}_R$ on `vertexGraph`
with single-chamber basin `{[𝒪_0], [𝒪_{-1}]}` (`= {[𝒪_0], [π 𝒪_0]}`). -/
def ramifiedBuildingBT {p : 𝒪[K]} (hp : Irreducible p) :
    ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)) :=
  let _ := btLocallyFinite hp
  ramifiedBuilding
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp))
    (btVertexGraph_isTree hp) (btVertexGraph_isRegularOfDegree hp)
    (le_trans (by decide) (two_le_natCard_residueField K))
    (mainOrderVertex hp 0) (latticeOrderVertex hp (-1))
    ((BruhatTits.vertexGraph_adj_iff _).mpr (isAdjacent_mainOrderVertex_zero_neg_one hp))

@[simp, grind =] theorem ramifiedBuildingBT_basin {p : 𝒪[K]} (hp : Irreducible p) :
    (ramifiedBuildingBT hp).basin = {mainOrderVertex hp 0, latticeOrderVertex hp (-1)} := by
  let _ := btLocallyFinite hp
  change (ramifiedBuilding _ _ _ _ _ _ _).basin = _
  simp

theorem ramifiedBuildingBT_basin_eq_pi {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) {u : Lˣ} (hu : (u : L) = (π : L)) :
    (ramifiedBuildingBT hp).basin =
      {mainOrderVertex hp 0, mulLeftGL hdim hΔ u • mainOrderVertex hp 0} := by
  rw [ramifiedBuildingBT_basin,
    ramified_mulLeftGL_pi_mainOrderVertex hdim hram hp hπ hΔ hΔ_coe hu 0]
  simp

theorem ramifiedBuildingBT_eq {p : 𝒪[K]} (hp : Irreducible p)
    [hLF : (BruhatTits.vertexGraph (K := K) (n := 2) p
      (isUnit_coe_of_irreducible hp)).LocallyFinite] :
    ramifiedBuildingBT hp =
      ramifiedBuilding
        (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp))
        (btVertexGraph_isTree hp) (btVertexGraph_isRegularOfDegree hp)
        (le_trans (by decide) (two_le_natCard_residueField K))
        (mainOrderVertex hp 0) (latticeOrderVertex hp (-1))
        ((BruhatTits.vertexGraph_adj_iff _).mpr
          (isAdjacent_mainOrderVertex_zero_neg_one hp)) := by
  ext v; simp

/-- Canonical `WayOut` `k ↦ [𝒪_k]` in `ramifiedBuildingBT hp`. -/
def ramifiedWayOutBT {p : 𝒪[K]} (hp : Irreducible p) : (ramifiedBuildingBT hp).WayOut :=
  ImpactedBuilding.WayOut.ofRay (ramifiedBuildingBT hp) (mainOrderVertex hp)
    (dist_mainOrderVertex hp) (by simp) fun hmem ↦ by
      rw [ramifiedBuildingBT_basin, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | h1
      · exact absurd (mainOrderVertex_injective hp h0) (by decide)
      · rw [mainOrderVertex_def] at h1
        exact absurd (latticeOrderVertex_injective hp h1) (by decide)

@[simp, grind =] theorem ramifiedWayOutBT_vertex {p : 𝒪[K]} (hp : Irreducible p) (k : ℕ) :
    (ramifiedWayOutBT hp).vertex k = mainOrderVertex hp k := by
  exact congrFun (ImpactedBuilding.WayOut.ofRay_vertex _ _ _ _ _) k

end RamifiedBuilding

end RamifiedBT

/-! ### 5. Split apartment `𝒪̃_m` and impacted building (`B_S`) -/

section SplitBT

section SplitFinrank

variable {K L : Type*} [Field K] [CommRing L] [Algebra K L]

private lemma split_isReduced (e : L ≃ₐ[K] K × K) : IsReduced L :=
  ⟨fun _ ⟨m, hm⟩ ↦ e.injective (by
    rw [map_zero]; exact IsNilpotent.eq_zero ⟨m, by rw [← map_pow e, hm, map_zero]⟩)⟩

private lemma split_moduleFinite (e : L ≃ₐ[K] K × K) : Module.Finite K L :=
  Module.Finite.equiv e.symm.toLinearEquiv

private lemma split_finrank_eq_two (e : L ≃ₐ[K] K × K) : Module.finrank K L = 2 := by
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

end SplitFinrank

section SplitUnit

variable {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]

/-- The unit `e⁻¹(1, p^m) ∈ Lˣ` generating the split apartment vertex `[𝒪̃_m]`. -/
def splitAptUnit (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) : Lˣ :=
  Units.map e.symm.toMonoidHom
    (MulEquiv.prodUnits.symm (1, (isUnit_coe_of_irreducible hp).unit ^ m))

@[simp] theorem coe_splitAptUnit (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) :
    (splitAptUnit e hp m : L) = e.symm (1, (p : K) ^ m) := by
  change e.symm (1, (((isUnit_coe_of_irreducible hp).unit ^ m : Kˣ) : K)) = _
  rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]
  rfl

@[simp] theorem splitAptUnit_zero (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) :
    splitAptUnit e hp 0 = 1 := by
  apply Units.ext; simp

theorem splitAptUnit_add (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (i j : ℤ) :
    splitAptUnit e hp (i + j) = splitAptUnit e hp i * splitAptUnit e hp j := by
  apply Units.ext
  rw [Units.val_mul, coe_splitAptUnit, coe_splitAptUnit, coe_splitAptUnit, ← map_mul e.symm,
    Prod.mk_mul_mk, mul_one, zpow_add₀ (coe_ne_zero hp.ne_zero)]

end SplitUnit

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L]

/-- Integral-closure equivalence `integralClosure 𝒪[K] L ≃ₐ[𝒪[K]] 𝒪[K] × 𝒪[K]` induced by
`e : L ≃ₐ[K] K × K`. -/
def splitIntegralEquiv (e : L ≃ₐ[K] K × K) :
    integralClosure 𝒪[K] L ≃ₐ[𝒪[K]] 𝒪[K] × 𝒪[K] :=
  (e.restrictScalars 𝒪[K]).mapIntegralClosure.trans (integralClosureProdEquiv K)

/-- The canonical split `𝒪[K]`-algebra generator `Δ = e⁻¹(1, p)` of `integralClosure 𝒪[K] L`. -/
def splitDelta (e : L ≃ₐ[K] K × K) (p : 𝒪[K]) : integralClosure 𝒪[K] L :=
  (splitIntegralEquiv e).symm (1, p)

@[simp] theorem coe_splitDelta (e : L ≃ₐ[K] K × K) (p : 𝒪[K]) :
    (splitDelta e p : L) = e.symm (1, (p : K)) := by
  apply e.injective
  rw [e.apply_symm_apply]
  have h1 : (splitIntegralEquiv e) (splitDelta e p) = (1, p) :=
    (splitIntegralEquiv e).apply_symm_apply (1, p)
  have h2 := coe_integralClosureProdEquiv_apply
    ((e.restrictScalars 𝒪[K]).mapIntegralClosure (splitDelta e p))
  change (((splitIntegralEquiv e (splitDelta e p)).1 : 𝒪[K]) : K) = _ ∧
    (((splitIntegralEquiv e (splitDelta e p)).2 : 𝒪[K]) : K) = _ at h2
  rw [h1, AlgEquiv.coe_mapIntegralClosure] at h2
  exact Prod.ext h2.1.symm h2.2.symm

theorem splitDelta_adjoin_eq_top (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) :
    Algebra.adjoin 𝒪[K] {splitDelta e p} = ⊤ := by
  obtain ⟨hgen, -⟩ := split_uniformizer_generator (K := K) hp
  rw [eq_top_iff]
  intro y _
  let φ := (e.restrictScalars 𝒪[K]).mapIntegralClosure
  have hmem : φ y ∈ Algebra.adjoin 𝒪[K] {(integralClosureProdEquiv K).symm (1, p)} :=
    hgen.symm ▸ trivial
  have hback : ∀ z ∈ Algebra.adjoin 𝒪[K] {(integralClosureProdEquiv K).symm (1, p)},
      φ.symm z ∈ Algebra.adjoin 𝒪[K] {splitDelta e p} := fun z hz ↦ by
    refine Algebra.adjoin_induction (fun _ hx ↦ ?_) (fun r ↦ ?_)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Subalgebra.add_mem _ ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ ha hb) hz
    · rw [Set.mem_singleton_iff.mp hx]
      have hsd : φ.symm ((integralClosureProdEquiv K).symm (1, p)) = splitDelta e p := rfl
      rw [hsd]
      exact Algebra.subset_adjoin rfl
    · rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ r
  simpa using hback (φ y) hmem

/-- The **split apartment** vertex `[𝒪̃_m] = [e⁻¹(1, p^m) · 𝒪_0]` in
`LatticeVertex 𝒪[K] K 2`. -/
def splitApt (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ) :
    BruhatTits.LatticeVertex 𝒪[K] K 2 :=
  let _ := split_isReduced e
  let _ := split_moduleFinite e
  mulLeftGL (split_finrank_eq_two e) (splitDelta_adjoin_eq_top e hp)
    (splitAptUnit e hp m) • mainOrderVertex hp 0

theorem splitApt_def (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (m : ℤ)
    [IsReduced L] [Module.Finite K L] (hdim : Module.finrank K L = 2) :
    splitApt e hp m = mulLeftGL hdim (splitDelta_adjoin_eq_top e hp)
      (splitAptUnit e hp m) • mainOrderVertex hp 0 := by
  rfl

@[simp] theorem splitApt_zero (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) :
    splitApt e hp 0 = mainOrderVertex hp 0 := by
  have _ := split_isReduced e
  have _ := split_moduleFinite e
  rw [splitApt_def e hp 0 (split_finrank_eq_two e), splitAptUnit_zero, map_one, one_smul]

private def splitBasisMatrix (p : 𝒪[K]) : Matrix (Fin 2) (Fin 2) 𝒪[K] :=
  Matrix.of ![![1, 1], ![1, p]]

private lemma isUnit_det_splitBasisMatrix {p : 𝒪[K]} (hp : Irreducible p) :
    IsUnit (splitBasisMatrix p).det := by
  have h1mp : IsUnit (1 - p) := by
    simpa [sub_eq_add_neg] using isUnit_one_add_mem_max
      (𝓂[K].neg_mem (hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self p))
  have hdet : (splitBasisMatrix p).det = -(1 - p) := by
    simp [splitBasisMatrix, Matrix.det_fin_two]
  rw [hdet]
  exact h1mp.neg

private def splitBasisGL {p : 𝒪[K]} (hp : Irreducible p) : GL (Fin 2) 𝒪[K] :=
  Matrix.nonsingInvUnit (splitBasisMatrix p) (isUnit_det_splitBasisMatrix hp)

private lemma coe_splitBasisGL_map {p : 𝒪[K]} (hp : Irreducible p) :
    (Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) (splitBasisGL hp) :
      Matrix (Fin 2) (Fin 2) K) = Matrix.of ![![1, 1], ![1, (p : K)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma splitBasisGL_mul_splitAptUnit (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    (m : ℤ) [IsReduced L] [Module.Finite K L] :
    let hdim := split_finrank_eq_two e
    let hΔ := splitDelta_adjoin_eq_top e hp
    let C := Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) (splitBasisGL hp)
    C * mulLeftGL hdim hΔ (splitAptUnit e hp m) =
      BruhatTits.diagOneZPow p (isUnit_coe_of_irreducible hp) m * C := by
  intro hdim hΔ C
  have hCv : ∀ v : Fin 2 → K, (C : Matrix (Fin 2) (Fin 2) K) *ᵥ v =
      ![(e ((ambientBasis hdim hΔ).equivFun.symm v)).1,
        (e ((ambientBasis hdim hΔ).equivFun.symm v)).2] := fun v ↦ by
    have heΔ : e (splitDelta e p : L) = (1, (p : K)) := by simp
    have heb : e ((ambientBasis hdim hΔ).equivFun.symm v) =
        (v 0 + v 1, v 0 + (p : K) * v 1) := by
      rw [equivFun_symm_ambientBasis_apply, map_add e, AlgEquiv.commutes, map_mul e,
        AlgEquiv.commutes, heΔ]
      ext
      · simp
      · simp [mul_comm]
    rw [coe_splitBasisGL_map hp, heb]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
  have hcol : ((C : Matrix (Fin 2) (Fin 2) K) *
        (mulLeftGL hdim hΔ (splitAptUnit e hp m) : Matrix (Fin 2) (Fin 2) K)) *ᵥ
        Pi.single j 1 =
      ((BruhatTits.diagOneZPow p (isUnit_coe_of_irreducible hp) m :
          Matrix (Fin 2) (Fin 2) K) * (C : Matrix (Fin 2) (Fin 2) K)) *ᵥ
        Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hv := mulLeftGL_mulVec hdim hΔ (splitAptUnit e hp m)
      ((ambientBasis hdim hΔ).equivFun.symm (Pi.single j 1))
    rw [LinearEquiv.apply_symm_apply] at hv
    have heq : (BruhatTits.diagOneZPow p (isUnit_coe_of_irreducible hp) m :
        Matrix (Fin 2) (Fin 2) K) *ᵥ
        ![(e ((ambientBasis hdim hΔ).equivFun.symm (Pi.single j 1))).1,
          (e ((ambientBasis hdim hΔ).equivFun.symm (Pi.single j 1))).2] =
        ![((1, (p : K) ^ m) * e ((ambientBasis hdim hΔ).equivFun.symm (Pi.single j 1))).1,
          ((1, (p : K) ^ m) * e ((ambientBasis hdim hΔ).equivFun.symm (Pi.single j 1))).2] := by
      rw [BruhatTits.diagOneZPow_coe]
      ext k
      rw [Matrix.mulVec_diagonal]
      fin_cases k <;> rfl
    calc (C : Matrix (Fin 2) (Fin 2) K) *ᵥ
          ((mulLeftGL hdim hΔ (splitAptUnit e hp m) : Matrix (Fin 2) (Fin 2) K) *ᵥ Pi.single j 1)
        = (C : Matrix (Fin 2) (Fin 2) K) *ᵥ ((ambientBasis hdim hΔ).equivFun
            ((splitAptUnit e hp m : L) *
              (ambientBasis hdim hΔ).equivFun.symm (Pi.single j 1))) := by rw [hv]
      _ = ![((1, (p : K) ^ m) * e ((ambientBasis hdim hΔ).equivFun.symm (Pi.single j 1))).1,
            ((1, (p : K) ^ m) *
              e ((ambientBasis hdim hΔ).equivFun.symm (Pi.single j 1))).2] := by
            rw [hCv, LinearEquiv.symm_apply_apply, map_mul e, coe_splitAptUnit,
              e.apply_symm_apply]
      _ = (BruhatTits.diagOneZPow p (isUnit_coe_of_irreducible hp) m :
            Matrix (Fin 2) (Fin 2) K) *ᵥ ((C : Matrix (Fin 2) (Fin 2) K) *ᵥ Pi.single j 1) := by
            rw [hCv, ← heq]
  have hcol_i := congrFun hcol i
  simp only [Matrix.mulVec_single_one] at hcol_i
  exact hcol_i

private lemma splitBasisGL_fixes_mainOrderVertex_zero {p : 𝒪[K]} (hp : Irreducible p) :
    let C := Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) (splitBasisGL hp)
    C • mainOrderVertex hp 0 = mainOrderVertex hp 0 := by
  intro C
  let _ : IsFractionRing 𝒪[K] K :=
    Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
  have hstab : C ∈ MulAction.stabilizer (GL (Fin 2) K) (BruhatTits.stdLattice 𝒪[K] K 2) :=
    (BruhatTits.mem_stabilizer_stdLattice_iff_exists_gl_fractionRing).mpr ⟨splitBasisGL hp, rfl⟩
  rw [mainOrderVertex_def, latticeOrderVertex_def, latticeOrderFullRank_def, Nat.cast_zero,
    BruhatTits.diagOneZPow_zero, one_smul, BruhatTits.LatticeVertex.smul_mk,
    MulAction.mem_stabilizer_iff.mp hstab]

private lemma splitApt_eq_inv_splitBasisGL_smul (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (m : ℤ) :
    let C := Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) (splitBasisGL hp)
    splitApt e hp m = C⁻¹ • latticeOrderVertex hp m := by
  intro C
  have _ := split_isReduced e
  have _ := split_moduleFinite e
  have hmul : mulLeftGL (split_finrank_eq_two e) (splitDelta_adjoin_eq_top e hp)
      (splitAptUnit e hp m) =
      C⁻¹ * BruhatTits.diagOneZPow p (isUnit_coe_of_irreducible hp) m * C := by
    rw [mul_assoc, ← splitBasisGL_mul_splitAptUnit e hp m, inv_mul_cancel_left]
  rw [splitApt_def e hp m (split_finrank_eq_two e), hmul, mul_smul, mul_smul,
    splitBasisGL_fixes_mainOrderVertex_zero hp, mainOrderVertex_def, latticeOrderVertex_def,
    latticeOrderFullRank_def, Nat.cast_zero, BruhatTits.diagOneZPow_zero, one_smul,
    BruhatTits.LatticeVertex.smul_mk, BruhatTits.LatticeVertex.smul_mk,
    ← latticeOrderFullRank_def, ← BruhatTits.LatticeVertex.smul_mk, ← latticeOrderVertex_def]

/-- `splitApt` embeds `(ℤ, |i - j|)` isometrically into `BruhatTits.vertexGraph`. -/
theorem dist_splitApt (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (i j : ℤ) :
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
      (splitApt e hp i) (splitApt e hp j) = (i - j).natAbs := by
  rw [splitApt_eq_inv_splitBasisGL_smul e hp i, splitApt_eq_inv_splitBasisGL_smul e hp j,
    BruhatTits.dist_smul, dist_latticeOrderVertex]

theorem splitApt_injective (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) :
    Function.Injective (splitApt e hp) := fun i j hij ↦ by
  have hd : (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)).dist
      (splitApt e hp i) (splitApt e hp j) = 0 := by rw [hij, SimpleGraph.dist_self]
  rw [dist_splitApt e hp] at hd; omega

/-- The first step `[𝒪_1]` of the main ray lies outside the split apartment `{[𝒪̃_m]}`. -/
theorem mainOrderVertex_one_notMem_range_splitApt (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) : mainOrderVertex hp 1 ∉ Set.range (splitApt e hp) := by
  rintro ⟨m, hm⟩
  let C := Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) (splitBasisGL hp)
  have heq : C • mainOrderVertex hp 1 = latticeOrderVertex hp m := by
    rw [← hm, splitApt_eq_inv_splitBasisGL_smul e hp m, smul_inv_smul]
  rw [mainOrderVertex_def, Nat.cast_one, latticeOrderVertex_def, latticeOrderVertex_def,
    BruhatTits.LatticeVertex.smul_mk, BruhatTits.LatticeVertex.mk_eq_mk_iff,
    BruhatTits.homothetic_def] at heq
  obtain ⟨c, hc⟩ := heq
  have hCm : (C : Matrix (Fin 2) (Fin 2) K) = Matrix.of ![![1, 1], ![1, (p : K)]] :=
    coe_splitBasisGL_map hp
  have hv10 : ![(1 : K), 0] ∈ latticeOrderFullRank hp (1 : ℤ) :=
    (mem_latticeOrderFullRank_iff_coords hp 1 _).mpr ⟨1, 0, by simp⟩
  have hC11 : (C : Matrix (Fin 2) (Fin 2) K) *ᵥ ![(1 : K), 0] = ![(1 : K), 1] := by
    rw [hCm]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have h11_mem : ![(1 : K), 1] ∈ C • latticeOrderFullRank hp (1 : ℤ) := by
    rw [← hC11]
    exact BruhatTits.mem_smul_fullRankLattice_iff_exists.mpr ⟨![(1 : K), 0], hv10, rfl⟩
  have hcc_mem : ![(c : K), (c : K)] ∈ latticeOrderFullRank hp m := by
    rw [← hc, BruhatTits.mem_scalar_smul_fullRankLattice_iff]
    simpa [Units.inv_mul] using h11_mem
  obtain ⟨a₁, _, ha₁⟩ := (mem_latticeOrderFullRank_iff_coords hp m _).mp hcc_mem
  have hc_eq : (c : K) = (a₁ : K) := congrFun ha₁ 0
  have h10_m : ![(1 : K), 0] ∈ latticeOrderFullRank hp m :=
    (mem_latticeOrderFullRank_iff_coords hp m _).mpr ⟨1, 0, by simp⟩
  have hcinv_mem : ((c⁻¹ : Kˣ) : K) • ![(1 : K), 0] ∈ C • latticeOrderFullRank hp (1 : ℤ) :=
    BruhatTits.mem_scalar_smul_fullRankLattice_iff.mp (hc.symm ▸ h10_m)
  obtain ⟨u, hu, huC⟩ := BruhatTits.mem_smul_fullRankLattice_iff_exists.mp hcinv_mem
  obtain ⟨a₂, b₂, rfl⟩ := (mem_latticeOrderFullRank_iff_coords hp (1 : ℤ) u).mp hu
  have hrow0 := congrFun huC 0
  have hrow1 := congrFun huC 1
  rw [hCm] at hrow0 hrow1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, one_mul, Pi.smul_apply, smul_eq_mul,
    mul_zero] at hrow0 hrow1
  rw [Units.val_inv_eq_inv_val] at hrow0
  have hcinv_eq : ((c⁻¹ : Kˣ) : K) = (b₂ : K) * (1 - (p : K)) * (p : K) := by
    rw [Units.val_inv_eq_inv_val]
    linear_combination -hrow0 + hrow1
  have hp_unit : IsUnit p := isUnit_iff_exists_inv.mpr ⟨a₁ * (b₂ * (1 - p)), Subtype.ext (by
    push_cast
    calc (p : K) * ((a₁ : K) * ((b₂ : K) * (1 - (p : K))))
        = (a₁ : K) * ((b₂ : K) * (1 - (p : K)) * (p : K)) := by ring
      _ = (c : K) * ((c⁻¹ : Kˣ) : K) := by rw [← hc_eq, ← hcinv_eq]
      _ = 1 := Units.mul_inv c)⟩
  exact hp.not_isUnit hp_unit

/-- Canonical **split Bruhat–Tits impacted building** $\mathscr{B}_S$ on `vertexGraph`
with apartment basin `{[𝒪̃_m] | m ∈ ℤ}`. -/
def splitBuildingBT (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) :
    ImpactedBuilding
      (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp)) :=
  let _ := btLocallyFinite hp
  splitBuilding
    (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp))
    (btVertexGraph_isTree hp) (btVertexGraph_isRegularOfDegree hp)
    (two_le_natCard_residueField K) (splitApt e hp) (dist_splitApt e hp)

@[simp, grind =] theorem splitBuildingBT_basin (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) : (splitBuildingBT e hp).basin = Set.range (splitApt e hp) := by
  let _ := btLocallyFinite hp
  change (splitBuilding _ _ _ _ _ _).basin = _
  simp

theorem splitBuildingBT_eq (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    [hLF : (BruhatTits.vertexGraph (K := K) (n := 2) p
      (isUnit_coe_of_irreducible hp)).LocallyFinite] :
    splitBuildingBT e hp =
      splitBuilding
        (BruhatTits.vertexGraph (K := K) (n := 2) p (isUnit_coe_of_irreducible hp))
        (btVertexGraph_isTree hp) (btVertexGraph_isRegularOfDegree hp)
        (two_le_natCard_residueField K) (splitApt e hp) (dist_splitApt e hp) := by
  ext v; simp

/-- Canonical `WayOut` `k ↦ [𝒪_k]` in `splitBuildingBT e hp`. -/
def splitWayOutBT (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) :
    (splitBuildingBT e hp).WayOut :=
  ImpactedBuilding.WayOut.ofRay (splitBuildingBT e hp) (mainOrderVertex hp)
    (dist_mainOrderVertex hp)
    (by rw [splitBuildingBT_basin]; exact ⟨0, splitApt_zero e hp⟩)
    (by rw [splitBuildingBT_basin]; exact mainOrderVertex_one_notMem_range_splitApt e hp)

@[simp, grind =] theorem splitWayOutBT_vertex (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    (k : ℕ) : (splitWayOutBT e hp).vertex k = mainOrderVertex hp k := by
  exact congrFun (ImpactedBuilding.WayOut.ofRay_vertex _ _ _ _ _) k

end SplitBT

end Papers.arxiv_2601_08365
