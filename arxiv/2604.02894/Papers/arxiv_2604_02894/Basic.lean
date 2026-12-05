module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.MaximalSumFree
public import PaperLib.Combinatorics.Additive.SumFree
public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Sum-Free Hierarchy, Normal Sets, VL-Configurations, and Kneser Foundations

This module formalizes the foundational definitions and preliminary results from Christian Reiher
and Sofia Zotova, *"Large sum-free sets in finite vector spaces II"* (`arXiv:2604.02894`), in Lean
with standard axioms:

1. **Sum-free hierarchy**: The recursive hierarchy `SFSet G k` of `k`-non-extendable sum-free
   subsets of an additive commutative group `G`, the extremal cardinalities `sfNumber G k`, the
   extremal families `maxSFSet G k`, monotonicity, attainment, and `AddEquiv` transport.
2. **Coordinate helpers, affine hyperplanes, normal sum-free sets, and linear isomorphism**:
   Coordinate constructors `vec2` and `vec3` over `ZMod 5`, affine hyperplanes
   `IsAffineHyperplane`, normal sum-free sets `IsNormalSumFree` and their linear-functional
   characterization, and linear isomorphism `AreLinearlyIso` / `AreIso` with invariance of
   sum-freeness, cardinality, normality, maximality, and additive aperiodicity.
3. **Kneser's theorem, `Fact 2.3`, and `maxSFSet G 0` rigidity**: Bridges to Kneser's addition
   theorem (`kneser_add`) and sumset pigeonhole (`add_eq_univ_of_ncard_add_ncard_gt`), the bound
   `|A| + |B| + |C| ≤ 6 · 5^(n - 1)` for `(A + B) ∩ C = ∅` in `(ZMod 5)^n` (`fact_2_3_sum_le`),
   the exact value `sfNumber (Fin n → ZMod 5) 0 = 2 · 5^(n - 1)` (`sfNumber_zero`), the
   characterization of `maxSFSet (Fin n → ZMod 5) 0` as sets `H ∪ (-H)` for affine hyperplanes
   `0 ∉ H` (`mem_maxSFSet_zero_iff`), the characterization of `SFSet (Fin n → ZMod 5) 1` as
   non-normal sum-free sets (`mem_SFSet_one_iff`), and periodicity of normal maximal sum-free sets
   for `n ≥ 2` (`IsNormalSumFree.not_isAddAperiodic_of_isMaximalSumFree`).
4. **Lev–Versteegen configuration `Λ` and `VL`-sets**: Explicit construction of `lambdaSet` and
   `lambdaFinset` in `Fin 3 → ZMod 5`, verification that `lambdaSet` has size `28`, is maximal
   sum-free, non-normal, and additively aperiodic, satisfies `Λ ∪ (Λ + Λ) ∪ (Λ - Λ) = univ`, and
   induces `IsVLSet` in `Fin n → ZMod 5` (`n ≥ 3`) with `28 · 5^(n - 3) ≤ sfNumber _ 1`.

## Source correspondence

- Introduction & Definition 6.1: `SFSet`, `sfNumber`, `maxSFSet`,
  `mem_maxSFSet_zero_iff`, `mem_SFSet_one_iff`.
- Definition 1.2: `lambdaSet`, `lambdaFinset`, `IsVLSet`, `le_sfNumber_one`.
- Theorem 2.1, Corollary 2.2, Fact 2.3:
  `kneser_add`, `add_eq_univ_of_ncard_add_ncard_gt`, `fact_2_3_sum_le`, `sfNumber_zero`.
- Section 6: `lambdaSet_union_add_sub_eq_univ`,
  `lambdaSet_isAddAperiodic`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2604_02894

/-! ### 1. Sum-Free Hierarchy -/

section SumFreeHierarchy

/-- Maximum `Set.ncard` of a member of a family of subsets `S : Set (Set G)` (with `sSup ∅ = 0`). -/
noncomputable def maxCardOf {G : Type*} (S : Set (Set G)) : ℕ :=
  sSup (Set.ncard '' S)

/-- The subfamily of sets in `S : Set (Set G)` attaining the maximum cardinality `maxCardOf S`. -/
noncomputable def topLayerOf {G : Type*} (S : Set (Set G)) : Set (Set G) :=
  {A ∈ S | A.ncard = maxCardOf S}

/-- The recursive sum-free hierarchy `SFSet G k` of an additive commutative group `G`:
`SFSet G 0` is the family of all sum-free subsets of `G`, and `SFSet G (k + 1)` consists of those
sets in `SFSet G k` that are not contained in any maximum-size set of `SFSet G k`. -/
noncomputable def SFSet (G : Type*) [AddCommGroup G] : ℕ → Set (Set G)
  | 0 => {A : Set G | A.IsSumFree}
  | k + 1 => {A ∈ SFSet G k | ¬ ∃ B ∈ topLayerOf (SFSet G k), A ⊆ B}

/-- The `k`-th sum-free number `sfNumber G k` of a finite additive commutative group `G`, defined as
the maximum cardinality of a set in `SFSet G k` (or `0` if `SFSet G k` is empty). -/
@[nolint unusedArguments]
noncomputable def sfNumber (G : Type*) [AddCommGroup G] [Finite G] (k : ℕ) : ℕ :=
  sSup (Set.ncard '' SFSet G k)

/-- The family `maxSFSet G k` of sets in `SFSet G k` attaining `sfNumber G k`. -/
noncomputable def maxSFSet (G : Type*) [AddCommGroup G] [Finite G] (k : ℕ) : Set (Set G) :=
  {A ∈ SFSet G k | A.ncard = sfNumber G k}

/-- Unfolding of `SFSet G 0` as the family of all sum-free subsets of `G`. -/
@[simp]
theorem SFSet_zero (G : Type*) [AddCommGroup G] :
    SFSet G 0 = {A : Set G | A.IsSumFree} :=
  rfl

/-- Recursive unfolding of `SFSet G (k + 1)`. -/
@[simp]
theorem SFSet_succ (G : Type*) [AddCommGroup G] (k : ℕ) :
    SFSet G (k + 1) = {A ∈ SFSet G k | ¬ ∃ B ∈ topLayerOf (SFSet G k), A ⊆ B} :=
  rfl

/-- Definitional unfolding of `sfNumber G k`. -/
@[simp]
theorem sfNumber_def (G : Type*) [AddCommGroup G] [Finite G] (k : ℕ) :
    sfNumber G k = sSup (Set.ncard '' SFSet G k) :=
  rfl

/-- Definitional unfolding of `maxSFSet G k`. -/
@[simp]
theorem maxSFSet_def (G : Type*) [AddCommGroup G] [Finite G] (k : ℕ) :
    maxSFSet G k = {A ∈ SFSet G k | A.ncard = sfNumber G k} :=
  rfl

private lemma bddAbove_ncard_image {G : Type*} [Finite G] (S : Set (Set G)) :
    BddAbove (Set.ncard '' S) := by
  refine ⟨Nat.card G, ?_⟩
  rintro _ ⟨A, -, rfl⟩
  exact (Set.ncard_le_ncard (Set.subset_univ A)).trans_eq (Set.ncard_univ G)

/-- The hierarchy `SFSet G` is antitone in `k`: `SFSet G m ⊆ SFSet G k` whenever `k ≤ m`. -/
theorem SFSet_antitone (G : Type*) [AddCommGroup G] : Antitone (SFSet G) :=
  antitone_nat_of_succ_le fun _ _ hA ↦ hA.1

/-- Every set in `SFSet G k` has cardinality at most `sfNumber G k`. -/
theorem le_sfNumber {G : Type*} [AddCommGroup G] [Finite G] {k : ℕ} {A : Set G}
    (hA : A ∈ SFSet G k) : A.ncard ≤ sfNumber G k :=
  le_csSup (bddAbove_ncard_image (SFSet G k)) ⟨A, hA, rfl⟩

/-- If every set in `SFSet G k` has cardinality at most `m`, then `sfNumber G k ≤ m`. -/
theorem sfNumber_le {G : Type*} [AddCommGroup G] [Finite G] {k m : ℕ}
    (h : ∀ A ∈ SFSet G k, A.ncard ≤ m) : sfNumber G k ≤ m := by
  rw [sfNumber_def]
  by_cases hne : (Set.ncard '' SFSet G k).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨A, hA, rfl⟩
    exact h A hA
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le m

/-- Whenever `SFSet G k` is nonempty, there exists `A ∈ SFSet G k` with `A.ncard = sfNumber G k`. -/
theorem exists_ncard_eq_sfNumber {G : Type*} [AddCommGroup G] [Finite G] {k : ℕ}
    (hne : (SFSet G k).Nonempty) : ∃ A ∈ SFSet G k, A.ncard = sfNumber G k := by
  obtain ⟨A₀, hA₀⟩ := hne
  have himg_ne : (Set.ncard '' SFSet G k).Nonempty := ⟨A₀.ncard, A₀, hA₀, rfl⟩
  have himg_fin : (Set.ncard '' SFSet G k).Finite :=
    (Set.finite_Iic (Nat.card G)).subset fun _ hx ↦ by
      obtain ⟨A, _, rfl⟩ := hx
      exact (Set.ncard_le_ncard (Set.subset_univ A)).trans_eq (Set.ncard_univ G)
  obtain ⟨A, hA, hcard⟩ := himg_ne.csSup_mem himg_fin
  exact ⟨A, hA, hcard⟩

private lemma mem_SFSet_image_iff_step {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (k : ℕ)
    (hGH : ∀ (e : G ≃+ H) (A : Set G), e '' A ∈ SFSet H k ↔ A ∈ SFSet G k)
    (hHG : ∀ (e : H ≃+ G) (B : Set H), e '' B ∈ SFSet G k ↔ B ∈ SFSet H k)
    (e : G ≃+ H) (A : Set G) :
    e '' A ∈ SFSet H (k + 1) ↔ A ∈ SFSet G (k + 1) := by
  have hmax : maxCardOf (SFSet H k) = maxCardOf (SFSet G k) := by
    simp only [maxCardOf]
    congr 1
    ext n
    simp only [Set.mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨e.symm '' B, (hHG e.symm B).mpr hB, ?_⟩
      exact Set.ncard_image_of_injective B e.symm.injective
    · rintro ⟨A', hA', rfl⟩
      refine ⟨e '' A', (hGH e A').mpr hA', ?_⟩
      exact Set.ncard_image_of_injective A' e.injective
  simp only [SFSet_succ, Set.mem_sep_iff, hGH e A, and_congr_right_iff]
  intro _
  refine not_congr ?_
  constructor
  · rintro ⟨B, ⟨hB_sf, hB_card⟩, hAB⟩
    refine ⟨e.symm '' B, ⟨(hHG e.symm B).mpr hB_sf, ?_⟩, ?_⟩
    · rw [Set.ncard_image_of_injective B e.symm.injective, ← hmax]
      exact hB_card
    · intro x hxA
      exact ⟨e x, hAB ⟨x, hxA, rfl⟩, e.symm_apply_apply x⟩
  · rintro ⟨B, ⟨hB_sf, hB_card⟩, hAB⟩
    refine ⟨e '' B, ⟨(hGH e B).mpr hB_sf, ?_⟩, Set.image_mono hAB⟩
    rw [Set.ncard_image_of_injective B e.injective, hmax]
    exact hB_card

universe u v

private lemma mem_SFSet_image_iff_aux (k : ℕ) :
    (∀ {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (A : Set G),
      e '' A ∈ SFSet H k ↔ A ∈ SFSet G k) ∧
    (∀ {G : Type v} {H : Type u} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (A : Set G),
      e '' A ∈ SFSet H k ↔ A ∈ SFSet G k) := by
  induction k with
  | zero =>
    refine ⟨fun e A ↦ ?_, fun e A ↦ ?_⟩
    · simp only [SFSet_zero, Set.mem_ofPred_eq]; exact e.isSumFree_image_iff
    · simp only [SFSet_zero, Set.mem_ofPred_eq]; exact e.isSumFree_image_iff
  | succ k ih =>
    exact ⟨fun e A ↦ mem_SFSet_image_iff_step k ih.1 ih.2 e A,
      fun e A ↦ mem_SFSet_image_iff_step k ih.2 ih.1 e A⟩

/-- Membership in `SFSet` is preserved under additive group isomorphisms. -/
theorem AddEquiv.mem_SFSet_image_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (k : ℕ) {A : Set G} :
    e '' A ∈ SFSet H k ↔ A ∈ SFSet G k :=
  (mem_SFSet_image_iff_aux k).1 e A

/-- Isomorphic finite additive commutative groups have equal `sfNumber G k`. -/
theorem AddEquiv.sfNumber_eq {G H : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup H] [Finite H] (e : G ≃+ H) (k : ℕ) :
    sfNumber G k = sfNumber H k := by
  simp only [sfNumber_def]
  congr 1
  ext n
  simp only [Set.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨e '' A, (AddEquiv.mem_SFSet_image_iff e k).mpr hA,
      Set.ncard_image_of_injective A e.injective⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨e.symm '' B, (AddEquiv.mem_SFSet_image_iff e.symm k).mpr hB,
      Set.ncard_image_of_injective B e.symm.injective⟩

/-- Membership in `maxSFSet` is preserved under additive group isomorphisms. -/
theorem AddEquiv.mem_maxSFSet_image_iff {G H : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup H] [Finite H] (e : G ≃+ H) (k : ℕ) {A : Set G} :
    e '' A ∈ maxSFSet H k ↔ A ∈ maxSFSet G k := by
  simp only [maxSFSet_def, Set.mem_sep_iff, AddEquiv.mem_SFSet_image_iff e k,
    Set.ncard_image_of_injective A e.injective, AddEquiv.sfNumber_eq e k]

end SumFreeHierarchy

/-! ### 2. Coordinate Helpers, Affine Hyperplanes, Normal Sets, and Isomorphism -/

section CoordinatesAndNormal

/-- Construct a 2-tuple in `Fin 2 → ZMod 5` from two coordinates. -/
def vec2 (x y : ZMod 5) : Fin 2 → ZMod 5 := ![x, y]

/-- Construct a 3-tuple in `Fin 3 → ZMod 5` from three coordinates. -/
def vec3 (x y z : ZMod 5) : Fin 3 → ZMod 5 := ![x, y, z]

/-- First coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_zero (x y : ZMod 5) : vec2 x y 0 = x := rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_one (x y : ZMod 5) : vec2 x y 1 = y := rfl

/-- First coordinate of `vec3 x y z`. -/
@[simp]
theorem vec3_zero (x y z : ZMod 5) : vec3 x y z 0 = x := rfl

/-- Second coordinate of `vec3 x y z`. -/
@[simp]
theorem vec3_one (x y z : ZMod 5) : vec3 x y z 1 = y := rfl

/-- Third coordinate of `vec3 x y z`. -/
@[simp]
theorem vec3_two (x y z : ZMod 5) : vec3 x y z 2 = z := rfl

/-- An affine subspace `H` of `Fin n → ZMod 5` is an *affine hyperplane* if it is nonempty and
its direction submodule has dimension `n - 1` (written `finrank H.direction + 1 = n`). -/
def IsAffineHyperplane {n : ℕ} (H : AffineSubspace (ZMod 5) (Fin n → ZMod 5)) : Prop :=
  (H : Set (Fin n → ZMod 5)).Nonempty ∧ Module.finrank (ZMod 5) H.direction + 1 = n

/-- A subset `A` of `Fin n → ZMod 5` is *normal* (`IsNormalSumFree A`) if it is contained in
`H ∪ (-H)` for some affine hyperplane `H` not passing through the origin. -/
def IsNormalSumFree {n : ℕ} (A : Set (Fin n → ZMod 5)) : Prop :=
  ∃ H : AffineSubspace (ZMod 5) (Fin n → ZMod 5),
    IsAffineHyperplane H ∧ (0 : Fin n → ZMod 5) ∉ H ∧ A ⊆ (H : Set _) ∪ -(H : Set _)

private def linearLevelSet {n : ℕ} (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5) (c : ZMod 5) :
    AffineSubspace (ZMod 5) (Fin n → ZMod 5) where
  carrier := {x | φ x = c}
  smul_vsub_vadd_mem' r x₁ x₂ x₃ hx₁ hx₂ hx₃ := by
    have h₁ : φ x₁ = c := hx₁
    have h₂ : φ x₂ = c := hx₂
    have h₃ : φ x₃ = c := hx₃
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
      smul_eq_mul, h₁, h₂, h₃, sub_self, mul_zero, zero_add]

private lemma linearLevelSet_isAffineHyperplane {n : ℕ}
    (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5) (hφ : Function.Surjective φ) (c : ZMod 5) :
    IsAffineHyperplane (linearLevelSet φ c) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨p, hp⟩ := hφ c
  have hp_mem : p ∈ linearLevelSet φ c := hp
  refine ⟨⟨p, hp_mem⟩, ?_⟩
  have hdir : (linearLevelSet φ c).direction = LinearMap.ker φ := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp_mem, LinearMap.mem_ker]
    change φ (v + p) = c ↔ φ v = 0
    rw [map_add, hp, add_eq_right]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  rw [hdir, add_comm]
  exact hrk

/-- Characterization of `IsNormalSumFree` via surjective linear functionals: `A ⊆ (ZMod 5)^n` is
normal iff there is a surjective `ZMod 5`-linear map `φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5`
taking values in `{1, -1}` on `A`. -/
theorem isNormalSumFree_iff_exists_linearMap {n : ℕ} {A : Set (Fin n → ZMod 5)} :
    IsNormalSumFree A ↔
      ∃ φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5,
        Function.Surjective φ ∧ ∀ x ∈ A, φ x = 1 ∨ φ x = -1 := by
  constructor
  · rintro ⟨H, ⟨⟨p, hp⟩, hdim⟩, h0, hsub⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let V := Fin n → ZMod 5
    have hq_dim : Module.finrank (ZMod 5) (V ⧸ H.direction) = 1 := by
      have h : Module.finrank (ZMod 5) (V ⧸ H.direction) +
          Module.finrank (ZMod 5) H.direction = n :=
        (Submodule.finrank_quotient_add_finrank H.direction).trans
          (Module.finrank_fin_fun (ZMod 5) : Module.finrank (ZMod 5) (Fin n → ZMod 5) = n)
      omega
    have hq_dim' : Module.finrank (ZMod 5) (V ⧸ H.direction) = Module.finrank (ZMod 5) (ZMod 5) :=
      hq_dim.trans (Module.finrank_self (ZMod 5)).symm
    let e : (V ⧸ H.direction) ≃ₗ[ZMod 5] ZMod 5 :=
      LinearEquiv.ofFinrankEq (V ⧸ H.direction) (ZMod 5) hq_dim'
    let ψ : V →ₗ[ZMod 5] ZMod 5 := e.toLinearMap.comp H.direction.mkQ
    have hψ_surj : Function.Surjective ψ := e.surjective.comp (Submodule.mkQ_surjective _)
    have hψ_ker : ∀ v ∈ H.direction, ψ v = 0 := fun v hv ↦ by
      simp [ψ, (Submodule.Quotient.mk_eq_zero H.direction).mpr hv]
    have hψ_p_ne : ψ p ≠ 0 := by
      intro hp0
      have hmk0 : H.direction.mkQ p = 0 := e.injective (hp0.trans (map_zero e).symm)
      have hp_dir : p ∈ H.direction := (Submodule.Quotient.mk_eq_zero H.direction).mp hmk0
      have h0_mem : (0 : V) ∈ H := by
        have hneg : -p ∈ H.direction := H.direction.neg_mem hp_dir
        have hvadd := AffineSubspace.vadd_mem_of_mem_direction hneg hp
        simpa using hvadd
      exact h0 h0_mem
    let φ : V →ₗ[ZMod 5] ZMod 5 := (ψ p)⁻¹ • ψ
    refine ⟨φ, ?_, ?_⟩
    · intro y
      obtain ⟨x, hx⟩ := hψ_surj (ψ p * y)
      refine ⟨x, ?_⟩
      simp [φ, hx, inv_mul_cancel_left₀ hψ_p_ne]
    · intro x hxA
      have hψ_H : ∀ z ∈ H, ψ z = ψ p := fun z hz ↦ by
        have hsub_dir : z - p ∈ H.direction := AffineSubspace.vsub_mem_direction hz hp
        have h0' := hψ_ker (z - p) hsub_dir
        rw [map_sub, sub_eq_zero] at h0'
        exact h0'
      rcases hsub hxA with hxH | hxNegH
      · left
        simp [φ, hψ_H x hxH, inv_mul_cancel₀ hψ_p_ne]
      · right
        have hnx : -x ∈ H := Set.mem_neg.mp hxNegH
        have h1 : φ (-x) = 1 := by simp [φ, hψ_H (-x) hnx, inv_mul_cancel₀ hψ_p_ne]
        rw [map_neg, neg_eq_iff_eq_neg] at h1
        exact h1
  · rintro ⟨φ, hφ, hvals⟩
    refine ⟨linearLevelSet φ 1, linearLevelSet_isAffineHyperplane φ hφ 1, ?_, ?_⟩
    · change φ 0 ≠ 1
      rw [map_zero]
      decide
    · intro x hxA
      rcases hvals x hxA with h1 | hm1
      · exact Or.inl h1
      · right
        change φ (-x) = 1
        rw [map_neg, hm1, neg_neg]

/-- Every normal subset of `Fin n → ZMod 5` is sum-free. -/
theorem IsNormalSumFree.isSumFree {n : ℕ} {A : Set (Fin n → ZMod 5)}
    (hA : IsNormalSumFree A) : A.IsSumFree := by
  obtain ⟨φ, _, hvals⟩ := isNormalSumFree_iff_exists_linearMap.mp hA
  intro x hx y hy hxy
  have hx' := hvals x hx
  have hy' := hvals y hy
  have hxy' := hvals (x + y) hxy
  rw [map_add] at hxy'
  rcases hx' with hx1 | hx1 <;> rcases hy' with hy1 | hy1 <;>
    rw [hx1, hy1] at hxy' <;> revert hxy' <;> decide

/-- Normality is hereditary under taking subsets. -/
theorem IsNormalSumFree.mono {n : ℕ} {A B : Set (Fin n → ZMod 5)}
    (hBA : B ⊆ A) (hA : IsNormalSumFree A) : IsNormalSumFree B := by
  obtain ⟨H, hH, h0, hsub⟩ := hA
  exact ⟨H, hH, h0, hBA.trans hsub⟩

/-- Normality is preserved under linear equivalences between coordinate spaces over `ZMod 5`. -/
theorem IsNormalSumFree.linearEquiv {n m : ℕ} {A : Set (Fin n → ZMod 5)}
    (hA : IsNormalSumFree A)
    (e : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin m → ZMod 5)) :
    IsNormalSumFree (e '' A) := by
  obtain ⟨φ, hφ, hvals⟩ := isNormalSumFree_iff_exists_linearMap.mp hA
  refine isNormalSumFree_iff_exists_linearMap.mpr
    ⟨φ.comp e.symm.toLinearMap, hφ.comp e.symm.surjective, ?_⟩
  rintro y ⟨x, hxA, rfl⟩
  simpa using hvals x hxA

/-- Equivalence of `IsNormalSumFree` under linear equivalences between coordinate spaces. -/
theorem IsNormalSumFree.linearEquiv_iff {n m : ℕ} {A : Set (Fin n → ZMod 5)}
    (e : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin m → ZMod 5)) :
    IsNormalSumFree (e '' A) ↔ IsNormalSumFree A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.linearEquiv e⟩
  have himg : e.symm '' (e '' A) = A := by ext x; simp
  exact himg ▸ h.linearEquiv e.symm

/-- Two subsets `A ⊆ V` and `B ⊆ W` of `ZMod 5`-modules are *linearly isomorphic* if there is a
`ZMod 5`-linear equivalence `e : V ≃ₗ[ZMod 5] W` mapping `A` onto `B`. -/
def AreLinearlyIso {V W : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [AddCommGroup W] [Module (ZMod 5) W] (A : Set V) (B : Set W) : Prop :=
  ∃ e : V ≃ₗ[ZMod 5] W, e '' A = B

/-- Two subsets `A, B ⊆ (Fin n → ZMod 5)` are *isomorphic* if they are linearly isomorphic. -/
def AreIso {n : ℕ} (A B : Set (Fin n → ZMod 5)) : Prop :=
  AreLinearlyIso A B

/-- `AreLinearlyIso` is reflexive. -/
theorem AreLinearlyIso.refl {V : Type*} [AddCommGroup V] [Module (ZMod 5) V] (A : Set V) :
    AreLinearlyIso A A :=
  ⟨LinearEquiv.refl (ZMod 5) V, Set.image_id A⟩

/-- `AreLinearlyIso` is symmetric. -/
theorem AreLinearlyIso.symm {V W : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [AddCommGroup W] [Module (ZMod 5) W] {A : Set V} {B : Set W}
    (h : AreLinearlyIso A B) : AreLinearlyIso B A := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.symm, by ext x; simp⟩

/-- `AreLinearlyIso` is transitive. -/
theorem AreLinearlyIso.trans {U V W : Type*} [AddCommGroup U] [Module (ZMod 5) U]
    [AddCommGroup V] [Module (ZMod 5) V] [AddCommGroup W] [Module (ZMod 5) W]
    {A : Set U} {B : Set V} {C : Set W}
    (h₁ : AreLinearlyIso A B) (h₂ : AreLinearlyIso B C) : AreLinearlyIso A C := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.trans e₂, by ext x; simp⟩

/-- `AreIso` is reflexive. -/
theorem AreIso.refl {n : ℕ} (A : Set (Fin n → ZMod 5)) : AreIso A A :=
  AreLinearlyIso.refl A

/-- `AreIso` is symmetric. -/
theorem AreIso.symm {n : ℕ} {A B : Set (Fin n → ZMod 5)} (h : AreIso A B) : AreIso B A :=
  AreLinearlyIso.symm h

/-- `AreIso` is transitive. -/
theorem AreIso.trans {n : ℕ} {A B C : Set (Fin n → ZMod 5)}
    (h₁ : AreIso A B) (h₂ : AreIso B C) : AreIso A C :=
  AreLinearlyIso.trans h₁ h₂

/-- Linearly isomorphic subsets have equal `Set.ncard`. -/
theorem AreLinearlyIso.ncard_eq {V W : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [AddCommGroup W] [Module (ZMod 5) W] {A : Set V} {B : Set W}
    (h : AreLinearlyIso A B) : A.ncard = B.ncard := by
  obtain ⟨e, rfl⟩ := h
  exact (Set.ncard_image_of_injective A e.injective).symm

/-- Isomorphic subsets of `Fin n → ZMod 5` have equal `Set.ncard`. -/
theorem AreIso.ncard_eq {n : ℕ} {A B : Set (Fin n → ZMod 5)} (h : AreIso A B) :
    A.ncard = B.ncard :=
  AreLinearlyIso.ncard_eq h

/-- Sum-freeness is invariant under `AreLinearlyIso`. -/
theorem AreLinearlyIso.isSumFree_iff {V W : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [AddCommGroup W] [Module (ZMod 5) W] {A : Set V} {B : Set W}
    (h : AreLinearlyIso A B) : A.IsSumFree ↔ B.IsSumFree := by
  obtain ⟨e, rfl⟩ := h
  exact e.toAddEquiv.isSumFree_image_iff.symm

/-- Sum-freeness is invariant under `AreIso`. -/
theorem AreIso.isSumFree_iff {n : ℕ} {A B : Set (Fin n → ZMod 5)} (h : AreIso A B) :
    A.IsSumFree ↔ B.IsSumFree :=
  AreLinearlyIso.isSumFree_iff h

/-- Normality is invariant under `AreLinearlyIso` between coordinate spaces. -/
theorem AreLinearlyIso.isNormalSumFree_iff {n m : ℕ}
    {A : Set (Fin n → ZMod 5)} {B : Set (Fin m → ZMod 5)}
    (h : AreLinearlyIso A B) : IsNormalSumFree A ↔ IsNormalSumFree B := by
  obtain ⟨e, rfl⟩ := h
  exact (IsNormalSumFree.linearEquiv_iff e).symm

/-- Normality is invariant under `AreIso`. -/
theorem AreIso.isNormalSumFree_iff {n : ℕ} {A B : Set (Fin n → ZMod 5)} (h : AreIso A B) :
    IsNormalSumFree A ↔ IsNormalSumFree B :=
  AreLinearlyIso.isNormalSumFree_iff h

/-- Maximal sum-freeness is invariant under `AreLinearlyIso`. -/
theorem AreLinearlyIso.isMaximalSumFree_iff {V W : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [AddCommGroup W] [Module (ZMod 5) W] {A : Set V} {B : Set W}
    (h : AreLinearlyIso A B) : A.IsMaximalSumFree ↔ B.IsMaximalSumFree := by
  obtain ⟨e, rfl⟩ := h
  exact e.toAddEquiv.isMaximalSumFree_image_iff.symm

/-- Maximal sum-freeness is invariant under `AreIso`. -/
theorem AreIso.isMaximalSumFree_iff {n : ℕ} {A B : Set (Fin n → ZMod 5)} (h : AreIso A B) :
    A.IsMaximalSumFree ↔ B.IsMaximalSumFree :=
  AreLinearlyIso.isMaximalSumFree_iff h

/-- Additive aperiodicity is invariant under `AreLinearlyIso`. -/
theorem AreLinearlyIso.isAddAperiodic_iff {V W : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [AddCommGroup W] [Module (ZMod 5) W] {A : Set V} {B : Set W}
    (h : AreLinearlyIso A B) : A.IsAddAperiodic ↔ B.IsAddAperiodic := by
  obtain ⟨e, rfl⟩ := h
  exact e.toAddEquiv.isAddAperiodic_image_iff.symm

/-- Additive aperiodicity is invariant under `AreIso`. -/
theorem AreIso.isAddAperiodic_iff {n : ℕ} {A B : Set (Fin n → ZMod 5)} (h : AreIso A B) :
    A.IsAddAperiodic ↔ B.IsAddAperiodic :=
  AreLinearlyIso.isAddAperiodic_iff h

end CoordinatesAndNormal

/-! ### 3. Kneser's Theorem, Corollary 2.2, Fact 2.3, and `maxSFSet G 0` Rigidity -/

section KneserAndFact23

/-- **Kneser's Addition Theorem** (subtraction-free form): for finite nonempty subsets `A, B` of
an additive commutative group `G` with stabilizer `K = AddAction.stabilizer G (A + B)`,
`#(A + K) + #(B + K) ≤ #(A + B) + #K`. -/
theorem kneser_add_le {G : Type*} [AddCommGroup G] {A B : Set G}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + (AddAction.stabilizer G (A + B) : Set G)).ncard +
      (B + (AddAction.stabilizer G (A + B) : Set G)).ncard ≤
      (A + B).ncard + (AddAction.stabilizer G (A + B) : Set G).ncard := by
  classical
  let Af : Finset G := hA_fin.toFinset
  let Bf : Finset G := hB_fin.toFinset
  have hAf_coe : (Af : Set G) = A := hA_fin.coe_toFinset
  have hBf_coe : (Bf : Set G) = B := hB_fin.coe_toFinset
  have hAf_ne : Af.Nonempty := hA_fin.toFinset_nonempty.mpr hA
  have hBf_ne : Bf.Nonempty := hB_fin.toFinset_nonempty.mpr hB
  have hAB_coe : ((Af + Bf : Finset G) : Set G) = A + B := by
    rw [Finset.coe_add, hAf_coe, hBf_coe]
  have hK_coe : (((Af + Bf).addStabilizer : Finset G) : Set G) =
      (AddAction.stabilizer G (A + B) : Set G) := by
    ext x
    simp only [SetLike.mem_coe,
      Finset.mem_addStabilizer_iff_mem_stabilizer (hAf_ne.add hBf_ne),
      AddAction.mem_stabilizer_iff]
    rw [← Finset.coe_inj, Finset.coe_vadd_finset, hAB_coe]
  have hfin := Finset.card_add_stabilizer_add_le hAf_ne hBf_ne
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
    ← Set.ncard_coe_finset, Finset.coe_add, Finset.coe_add, Finset.coe_add,
    hAf_coe, hBf_coe, hK_coe] at hfin
  exact hfin

/-- **Kneser's Addition Theorem**: for finite nonempty subsets `A, B` of an additive commutative
group `G` with stabilizer `K = AddAction.stabilizer G (A + B)`,
`#(A + K) + #(B + K) - #K ≤ #(A + B)`. -/
theorem kneser_add {G : Type*} [AddCommGroup G] {A B : Set G}
    (hA_fin : A.Finite) (hB_fin : B.Finite) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + (AddAction.stabilizer G (A + B) : Set G)).ncard +
      (B + (AddAction.stabilizer G (A + B) : Set G)).ncard -
      (AddAction.stabilizer G (A + B) : Set G).ncard ≤
      (A + B).ncard :=
  Nat.sub_le_of_le_add (kneser_add_le hA_fin hB_fin hA hB)

/-- **Sumset Pigeonhole Covering**: if `A, B` are subsets of a finite additive commutative group `G`
satisfying `Nat.card G < A.ncard + B.ncard`, then `A + B = Set.univ`. -/
theorem add_eq_univ_of_ncard_add_ncard_gt {G : Type*} [AddCommGroup G] [Finite G]
    {A B : Set G} (h : Nat.card G < A.ncard + B.ncard) :
    A + B = Set.univ :=
  Set.add_eq_univ_of_ncard_add_ncard_gt h

private lemma natCard_fin_zmod_five (n : ℕ) : Nat.card (Fin n → ZMod 5) = 5 ^ n := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private lemma ncard_univ_fin_zmod_five (n : ℕ) :
    (Set.univ : Set (Fin n → ZMod 5)).ncard = 5 ^ n := by
  rw [Set.ncard_univ, natCard_fin_zmod_five]

private lemma ncard_submodule_fin_zmod_five {n : ℕ}
    (W : Submodule (ZMod 5) (Fin n → ZMod 5)) :
    (W : Set (Fin n → ZMod 5)).ncard = 5 ^ Module.finrank (ZMod 5) W := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← Nat.card_coe_set_eq]
  change Nat.card W = 5 ^ Module.finrank (ZMod 5) W
  rw [Module.natCard_eq_pow_finrank (K := ZMod 5), Nat.card_zmod]

private lemma ncard_affineHyperplane {n : ℕ}
    {H : AffineSubspace (ZMod 5) (Fin n → ZMod 5)} (hH : IsAffineHyperplane H) :
    (H : Set (Fin n → ZMod 5)).ncard = 5 ^ (n - 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hne, hdim⟩ := hH
  have hcard : Nat.card H = Nat.card (ZMod 5) ^ Module.finrank (ZMod 5) H.direction :=
    AffineSubspace.natCard_eq_pow_finrank_direction hne
  rw [Nat.card_zmod, show Module.finrank (ZMod 5) H.direction = n - 1 by omega] at hcard
  exact (Nat.card_coe_set_eq (H : Set (Fin n → ZMod 5))).symm.trans hcard

private lemma disjoint_self_neg_of_zero_notMem {n : ℕ}
    {H : AffineSubspace (ZMod 5) (Fin n → ZMod 5)}
    (h0 : (0 : Fin n → ZMod 5) ∉ H) :
    Disjoint (H : Set (Fin n → ZMod 5)) (-(H : Set (Fin n → ZMod 5))) := by
  rw [Set.disjoint_left]
  intro x hxH hxNeg
  have hnx : -x ∈ H := Set.mem_neg.mp hxNeg
  have hmem := H.smul_vsub_vadd_mem (3 : ZMod 5) hnx hxH hxH
  have hzero : (3 : ZMod 5) • ((-x) -ᵥ x) +ᵥ x = 0 := by
    ext i
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Pi.neg_apply, smul_eq_mul, Pi.zero_apply]
    have h1 : -x i - x i = (-2 : ZMod 5) * x i := by ring
    have h2 : (3 : ZMod 5) * (-2 : ZMod 5) = -1 := by decide
    rw [h1, ← mul_assoc, h2]
    ring
  exact h0 (hzero ▸ hmem)

private lemma ncard_neg_eq {V : Type*} [AddCommGroup V] (S : Set V) : (-S).ncard = S.ncard := by
  have himg : -S = (fun x : V ↦ -x) '' S := by
    ext x
    exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩
  rw [himg]
  exact Set.ncard_image_of_injective S neg_injective

private lemma ncard_union_neg_affineHyperplane {n : ℕ}
    {H : AffineSubspace (ZMod 5) (Fin n → ZMod 5)}
    (hH : IsAffineHyperplane H) (h0 : (0 : Fin n → ZMod 5) ∉ H) :
    ((H : Set (Fin n → ZMod 5)) ∪ -(H : Set (Fin n → ZMod 5))).ncard = 2 * 5 ^ (n - 1) := by
  rw [Set.ncard_union_eq (disjoint_self_neg_of_zero_notMem h0) (Set.toFinite _) (Set.toFinite _),
    ncard_neg_eq, ncard_affineHyperplane hH, two_mul]

/-- Sum-disjoint cardinality bound in `(ZMod 5)^n`: if `A, B, C ⊆ Fin n → ZMod 5` (`1 ≤ n`) are
nonempty subsets with `Disjoint (A + B) C`, then `A.ncard + B.ncard + C.ncard ≤ 6 * 5 ^ (n - 1)`. -/
theorem fact_2_3_sum_le {n : ℕ} (hn : 1 ≤ n) {A B C : Set (Fin n → ZMod 5)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint (A + B) C) :
    A.ncard + B.ncard + C.ncard ≤ 6 * 5 ^ (n - 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let V := Fin n → ZMod 5
  let K_sub : AddSubgroup V := AddAction.stabilizer V (A + B)
  let W : Submodule (ZMod 5) V := AddSubgroup.toZModSubmodule 5 K_sub
  let K : Set V := (K_sub : Set V)
  have hW_coe : (W : Set V) = K := rfl
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    obtain ⟨c, hc⟩ := hC
    have hdiff_mem : c - (a + b) ∈ K_sub := by
      have : c - (a + b) ∈ (⊤ : Submodule (ZMod 5) V) := Submodule.mem_top
      rw [← htop] at this
      exact this
    have hstab : (c - (a + b)) +ᵥ (A + B) = A + B :=
      (AddAction.mem_stabilizer_iff).mp hdiff_mem
    have hc_in_AB : c ∈ A + B := by
      rw [← hstab]
      exact ⟨a + b, Set.add_mem_add ha hb, by simp⟩
    exact Set.disjoint_left.mp hdisj hc_in_AB hc
  have hW_lt : W < ⊤ := lt_top_iff_ne_top.mpr hW_ne_top
  have hW_finrank_le : Module.finrank (ZMod 5) W ≤ n - 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hW_lt
    have htop_dim : Module.finrank (ZMod 5) (⊤ : Submodule (ZMod 5) V) = n := by
      rw [finrank_top]
      exact Module.finrank_fin_fun (ZMod 5)
    omega
  have hK_le : K.ncard ≤ 5 ^ (n - 1) := by
    rw [← hW_coe, ncard_submodule_fin_zmod_five W]
    exact Nat.pow_le_pow_right (by norm_num) hW_finrank_le
  have hAK_le : A.ncard ≤ (A + K).ncard :=
    Set.ncard_le_ncard (fun a ha ↦ ⟨a, ha, 0, K_sub.zero_mem, add_zero a⟩) (Set.toFinite _)
  have hBK_le : B.ncard ≤ (B + K).ncard :=
    Set.ncard_le_ncard (fun b hb ↦ ⟨b, hb, 0, K_sub.zero_mem, add_zero b⟩) (Set.toFinite _)
  have hABC_le : (A + B).ncard + C.ncard ≤ 5 ^ n := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ← ncard_univ_fin_zmod_five n]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hkneser := kneser_add_le (Set.toFinite A) (Set.toFinite B) hA hB
  change (A + K).ncard + (B + K).ncard ≤ (A + B).ncard + K.ncard at hkneser
  have hpow : 5 ^ n = 5 * 5 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ']
  omega

/-- Exact value of the zeroth sum-free number in `(ZMod 5)^n`: for every `1 ≤ n`,
`sfNumber (Fin n → ZMod 5) 0 = 2 * 5 ^ (n - 1)`. -/
theorem sfNumber_zero {n : ℕ} (hn : 1 ≤ n) :
    sfNumber (Fin n → ZMod 5) 0 = 2 * 5 ^ (n - 1) := by
  refine le_antisymm ?_ ?_
  · refine sfNumber_le fun A hA ↦ ?_
    rw [SFSet_zero, Set.mem_ofPred_eq, Set.isSumFree_iff_disjoint_add] at hA
    by_cases hne : A.Nonempty
    · have h := fact_2_3_sum_le hn hne hne hne hA
      omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      exact Nat.zero_le _
  · let φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5 := LinearMap.proj ⟨0, hn⟩
    have hφ : Function.Surjective φ := fun c ↦ ⟨fun _ ↦ c, rfl⟩
    let H := linearLevelSet φ 1
    have hH : IsAffineHyperplane H := linearLevelSet_isAffineHyperplane φ hφ 1
    have h0 : (0 : Fin n → ZMod 5) ∉ H := by
      change φ 0 ≠ 1
      rw [map_zero]
      decide
    let B : Set (Fin n → ZMod 5) := (H : Set _) ∪ -(H : Set _)
    have hB_norm : IsNormalSumFree B := ⟨H, hH, h0, Set.Subset.rfl⟩
    have hB_mem : B ∈ SFSet (Fin n → ZMod 5) 0 := hB_norm.isSumFree
    have hB_card : B.ncard = 2 * 5 ^ (n - 1) := ncard_union_neg_affineHyperplane hH h0
    exact hB_card ▸ le_sfNumber hB_mem

private lemma zmod5_sumFree_card_two (S : Finset (ZMod 5))
    (hS : Set.IsSumFree (S : Set (ZMod 5))) (hcard : S.card = 2) :
    ∃ c : ZMod 5, c ≠ 0 ∧ (S : Set (ZMod 5)) = {c, -c} := by
  have hall : ∀ T : Finset (ZMod 5),
      Set.IsSumFree (T : Set (ZMod 5)) → T.card = 2 →
        ∃ c : ZMod 5, c ≠ 0 ∧ T = {c, -c} := by
    decide
  obtain ⟨c, hc0, rfl⟩ := hall S hS hcard
  exact ⟨c, hc0, by simp⟩

/-- Characterization of maximum sum-free subsets of `Fin n → ZMod 5` (`1 ≤ n`): `A` belongs to
`maxSFSet (Fin n → ZMod 5) 0` if and only if `A = H ∪ (-H)` for an affine hyperplane `H` not
passing through the origin. -/
theorem mem_maxSFSet_zero_iff {n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ZMod 5)} :
    A ∈ maxSFSet (Fin n → ZMod 5) 0 ↔
      ∃ H : AffineSubspace (ZMod 5) (Fin n → ZMod 5),
        IsAffineHyperplane H ∧ (0 : Fin n → ZMod 5) ∉ H ∧ A = (H : Set _) ∪ -(H : Set _) := by
  constructor
  · rintro ⟨hA_sf, hA_card⟩
    rw [SFSet_zero, Set.mem_ofPred_eq] at hA_sf
    rw [sfNumber_zero hn] at hA_card
    have hne : A.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hA_card]; positivity)
    have h0_ne_1 : (0 : ZMod 5) ≠ 1 := by decide
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let V := Fin n → ZMod 5
    let K_sub : AddSubgroup V := AddAction.stabilizer V (A + A)
    let W : Submodule (ZMod 5) V := AddSubgroup.toZModSubmodule 5 K_sub
    let K : Set V := (K_sub : Set V)
    have hW_coe : (W : Set V) = K := rfl
    have hdisj : Disjoint (A + A) A := Set.isSumFree_iff_disjoint_add.mp hA_sf
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      obtain ⟨a, ha⟩ := hne
      have hdiff_mem : a - (a + a) ∈ K_sub := by
        have : a - (a + a) ∈ (⊤ : Submodule (ZMod 5) V) := Submodule.mem_top
        rw [← htop] at this
        exact this
      have hstab : (a - (a + a)) +ᵥ (A + A) = A + A :=
        (AddAction.mem_stabilizer_iff).mp hdiff_mem
      have ha_in_AA : a ∈ A + A := by
        rw [← hstab]
        exact ⟨a + a, Set.add_mem_add ha ha, by simp⟩
      exact Set.disjoint_left.mp hdisj ha_in_AA ha
    have hW_finrank_le : Module.finrank (ZMod 5) W ≤ n - 1 := by
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_ne_top)
      have htop_dim : Module.finrank (ZMod 5) (⊤ : Submodule (ZMod 5) V) = n := by
        rw [finrank_top]
        exact Module.finrank_fin_fun (ZMod 5)
      omega
    have hK_le : K.ncard ≤ 5 ^ (n - 1) := by
      rw [← hW_coe, ncard_submodule_fin_zmod_five W]
      exact Nat.pow_le_pow_right (by norm_num) hW_finrank_le
    have hAK_sub : A ⊆ A + K := fun a ha ↦ ⟨a, ha, 0, K_sub.zero_mem, add_zero a⟩
    have hAK_le : A.ncard ≤ (A + K).ncard := Set.ncard_le_ncard hAK_sub (Set.toFinite _)
    have hAA_le : (A + A).ncard + A.ncard ≤ 5 ^ n := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        ← ncard_univ_fin_zmod_five n]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have hkneser := kneser_add_le (Set.toFinite A) (Set.toFinite A) hne hne
    change (A + K).ncard + (A + K).ncard ≤ (A + A).ncard + K.ncard at hkneser
    have hpow : 5 ^ n = 5 * 5 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ']
    have hK_eq : K.ncard = 5 ^ (n - 1) := by omega
    have hAK_card : (A + K).ncard = A.ncard := by omega
    have hW_dim : Module.finrank (ZMod 5) W = n - 1 := by
      rw [← hW_coe, ncard_submodule_fin_zmod_five W] at hK_eq
      exact Nat.pow_right_injective (by norm_num : 1 < 5) hK_eq
    have hAK_eq : A + K = A :=
      (Set.eq_of_subset_of_ncard_le hAK_sub hAK_card.le (Set.toFinite _)).symm
    have hq_dim : Module.finrank (ZMod 5) (V ⧸ W) = 1 := by
      have h : Module.finrank (ZMod 5) (V ⧸ W) + Module.finrank (ZMod 5) W = n :=
        (Submodule.finrank_quotient_add_finrank W).trans
          (Module.finrank_fin_fun (ZMod 5) : Module.finrank (ZMod 5) (Fin n → ZMod 5) = n)
      omega
    have hq_dim' : Module.finrank (ZMod 5) (V ⧸ W) = Module.finrank (ZMod 5) (ZMod 5) :=
      hq_dim.trans (Module.finrank_self (ZMod 5)).symm
    let e : (V ⧸ W) ≃ₗ[ZMod 5] ZMod 5 := LinearEquiv.ofFinrankEq (V ⧸ W) (ZMod 5) hq_dim'
    let π : V →ₗ[ZMod 5] ZMod 5 := e.toLinearMap.comp W.mkQ
    have hπ_surj : Function.Surjective π := e.surjective.comp (Submodule.mkQ_surjective W)
    have hπ_ker : LinearMap.ker π = W := by
      ext v
      simp only [π, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        EmbeddingLike.map_eq_zero_iff]
      exact Submodule.Quotient.mk_eq_zero W
    let S : Set (ZMod 5) := π '' A
    have hA_pre : A = π ⁻¹' S := by
      ext x
      refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨a, ha, hax⟩
      have hsub : x - a ∈ W := by
        rw [← hπ_ker, LinearMap.mem_ker, map_sub, hax, sub_self]
      have hmem : a + (x - a) ∈ A + K := Set.add_mem_add ha hsub
      rwa [add_sub_cancel, hAK_eq] at hmem
    have hS_sf : S.IsSumFree := by
      intro c₁ hc₁ c₂ hc₂ hc12
      obtain ⟨a₁, ha₁, rfl⟩ := hc₁
      obtain ⟨a₂, ha₂, rfl⟩ := hc₂
      have hsum_mem : a₁ + a₂ ∈ π ⁻¹' S := by
        simpa only [Set.mem_preimage, map_add] using hc12
      rw [← hA_pre] at hsum_mem
      exact hA_sf ha₁ ha₂ hsum_mem
    let s : ZMod 5 → V := Function.surjInv hπ_surj
    have hs : ∀ c : ZMod 5, π (s c) = c := Function.surjInv_eq hπ_surj
    have hker_mem : ∀ w ∈ W, π w = 0 := fun w hw ↦ LinearMap.mem_ker.mp (hπ_ker.symm ▸ hw)
    let f : S × W ≃ A :=
      { toFun := fun p ↦ ⟨s p.1.1 + p.2.1, by
          rw [hA_pre, Set.mem_preimage, map_add, hs, hker_mem p.2.1 p.2.2, add_zero]
          exact p.1.2⟩
        invFun := fun x ↦ ⟨⟨π x.1, Set.mem_preimage.mp (hA_pre ▸ x.2)⟩,
          ⟨x.1 - s (π x.1), by rw [← hπ_ker, LinearMap.mem_ker, map_sub, hs, sub_self]⟩⟩
        left_inv := fun p ↦ by
          have hp2 : π p.2.1 = 0 := hker_mem p.2.1 p.2.2
          ext
          · simp [map_add, hs, hp2]
          · simp [map_add, hs, hp2]
        right_inv := fun x ↦ Subtype.ext (add_sub_cancel (s (π x.1)) x.1) }
    have hcard_prod : A.ncard = S.ncard * Nat.card W := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr f.symm, Nat.card_prod, Nat.card_coe_set_eq]
    have hW_natCard : Nat.card W = 5 ^ (n - 1) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 5), Nat.card_zmod, hW_dim]
    rw [hA_card, hW_natCard] at hcard_prod
    have hS_card : S.ncard = 2 :=
      Nat.mul_right_cancel (by positivity : 0 < 5 ^ (n - 1)) hcard_prod.symm
    classical
    let Sf : Finset (ZMod 5) := S.toFinset
    have hSf_coe : (Sf : Set (ZMod 5)) = S := Set.coe_toFinset S
    have hSf_card : Sf.card = 2 := by
      rw [← Set.ncard_coe_finset, hSf_coe, hS_card]
    have hSf_sf : Set.IsSumFree (Sf : Set (ZMod 5)) := hSf_coe ▸ hS_sf
    obtain ⟨c, hc0, hS_eq⟩ := zmod5_sumFree_card_two Sf hSf_sf hSf_card
    rw [hSf_coe] at hS_eq
    let φ : V →ₗ[ZMod 5] ZMod 5 := c⁻¹ • π
    have hφ_surj : Function.Surjective φ := fun y ↦ by
      obtain ⟨x, hx⟩ := hπ_surj (c * y)
      exact ⟨x, by simp [φ, hx, inv_mul_cancel_left₀ hc0]⟩
    refine ⟨linearLevelSet φ 1, linearLevelSet_isAffineHyperplane φ hφ_surj 1, ?_, ?_⟩
    · change φ 0 ≠ 1
      rw [map_zero]
      exact h0_ne_1
    · ext x
      rw [hA_pre, Set.mem_preimage, hS_eq]
      simp only [Set.mem_union, Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
      change π x = c ∨ π x = -c ↔ φ x = 1 ∨ φ (-x) = 1
      simp only [φ, LinearMap.smul_apply, smul_eq_mul, map_neg, neg_eq_iff_eq_neg]
      constructor
      · rintro (h | h)
        · exact Or.inl (by rw [h, inv_mul_cancel₀ hc0])
        · exact Or.inr (by rw [h, mul_neg, inv_mul_cancel₀ hc0])
      · rintro (h1 | hm1)
        · left
          calc π x = c * (c⁻¹ * π x) := (mul_inv_cancel_left₀ hc0 (π x)).symm
            _ = c * 1 := by rw [h1]
            _ = c := mul_one c
        · right
          calc π x = c * (c⁻¹ * π x) := (mul_inv_cancel_left₀ hc0 (π x)).symm
            _ = c * (-1) := by rw [hm1]
            _ = -c := mul_neg_one c
  · rintro ⟨H, hH, h0, rfl⟩
    rw [maxSFSet_def, Set.mem_sep_iff, SFSet_zero, Set.mem_ofPred_eq, sfNumber_zero hn]
    have hnorm : IsNormalSumFree ((H : Set _) ∪ -(H : Set _)) := ⟨H, hH, h0, Set.Subset.rfl⟩
    exact ⟨hnorm.isSumFree, ncard_union_neg_affineHyperplane hH h0⟩

/-- Characterization of `SFSet (Fin n → ZMod 5) 1` (`1 ≤ n`): a subset `A ⊆ (ZMod 5)^n` belongs
to `SFSet (Fin n → ZMod 5) 1` if and only if `A` is sum-free and not normal. -/
theorem mem_SFSet_one_iff {n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ZMod 5)} :
    A ∈ SFSet (Fin n → ZMod 5) 1 ↔ A.IsSumFree ∧ ¬ IsNormalSumFree A := by
  have htop : topLayerOf (SFSet (Fin n → ZMod 5) 0) = maxSFSet (Fin n → ZMod 5) 0 := rfl
  rw [SFSet_succ, htop, Set.mem_sep_iff, SFSet_zero, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor
  · rintro ⟨B, hB, hAB⟩
    obtain ⟨H, hH, h0, rfl⟩ := (mem_maxSFSet_zero_iff hn).mp hB
    exact ⟨H, hH, h0, hAB⟩
  · rintro ⟨H, hH, h0, hAB⟩
    exact ⟨(H : Set _) ∪ -(H : Set _),
      (mem_maxSFSet_zero_iff hn).mpr ⟨H, hH, h0, rfl⟩, hAB⟩

/-- For `2 ≤ n`, every normal maximal sum-free subset of `Fin n → ZMod 5` is periodic
(`¬ A.IsAddAperiodic`), since `A = H ∪ (-H)` is stabilized by `H.direction ≠ ⊥`. -/
theorem IsNormalSumFree.not_isAddAperiodic_of_isMaximalSumFree {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hnorm : IsNormalSumFree A) (hmax : A.IsMaximalSumFree) :
    ¬ A.IsAddAperiodic := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨H, hH, h0, hsub⟩ := hnorm
  let B : Set (Fin n → ZMod 5) := (H : Set _) ∪ -(H : Set _)
  have hB_norm : IsNormalSumFree B := ⟨H, hH, h0, Set.Subset.rfl⟩
  have hAB : A = B := hmax.eq_of_subset hB_norm.isSumFree hsub
  have hdir_pos : 0 < Module.finrank (ZMod 5) H.direction := by
    have hdim := hH.2
    omega
  have hdir_ne_bot : H.direction ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdir_pos
    omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne_bot
  have hstab : v +ᵥ B = B := by
    have hstep : ∀ w ∈ H.direction, w +ᵥ B ⊆ B := by
      intro w hw x hx
      obtain ⟨y, hyB, rfl⟩ := Set.mem_vadd_set.mp hx
      rcases hyB with hyH | hyNegH
      · exact Or.inl (AffineSubspace.vadd_mem_of_mem_direction hw hyH)
      · right
        rw [Set.mem_neg] at hyNegH ⊢
        have hneg_mem : (-w) +ᵥ (-y) ∈ H :=
          AffineSubspace.vadd_mem_of_mem_direction (H.direction.neg_mem hw) hyNegH
        simpa [vadd_eq_add, neg_add, add_comm] using hneg_mem
    refine Set.Subset.antisymm (hstep v hv_mem) ?_
    intro y hyB
    refine Set.mem_vadd_set.mpr ⟨(-v) +ᵥ y, hstep (-v) (H.direction.neg_mem hv_mem)
      (Set.mem_vadd_set.mpr ⟨y, hyB, rfl⟩), ?_⟩
    simp
  rw [hAB]
  intro haper
  exact hv0 (haper.eq_zero_of_vadd_eq hstab)

end KneserAndFact23

/-! ### 4. Lev–Versteegen Configuration `Λ` and `VL`-Sets -/

section VLConfiguration

/-- Base 2D cross `{(1,0), (-1,0), (0,1), (0,-1)}` in `Fin 2 → ZMod 5`. -/
def lambdaBase2D : Finset (Fin 2 → ZMod 5) :=
  {vec2 1 0, vec2 (-1) 0, vec2 0 1, vec2 0 (-1)}

/-- Eight sporadic 3D points of the Lev–Versteegen configuration `Λ` in `Fin 3 → ZMod 5`. -/
def lambdaTail3D : Finset (Fin 3 → ZMod 5) :=
  {vec3 (-1) 2 0, vec3 (-1) 2 1, vec3 2 1 1, vec3 2 1 2,
   vec3 1 (-2) 0, vec3 1 (-2) (-1), vec3 (-2) (-1) (-1), vec3 (-2) (-1) (-2)}

/-- Computable `Finset` carrier for the Lev–Versteegen configuration `Λ ⊆ (ZMod 5)^3`. -/
def lambdaFinset : Finset (Fin 3 → ZMod 5) :=
  ((lambdaBase2D ×ˢ (Finset.univ : Finset (ZMod 5))).image
    fun p ↦ vec3 (p.1 0) (p.1 1) p.2) ∪ lambdaTail3D

/-- The Lev–Versteegen configuration `Λ ⊆ (ZMod 5)^3` of size `28`. -/
def lambdaSet : Set (Fin 3 → ZMod 5) :=
  ((fun p : (Fin 2 → ZMod 5) × ZMod 5 ↦ vec3 (p.1 0) (p.1 1) p.2) ''
    ((lambdaBase2D : Set (Fin 2 → ZMod 5)) ×ˢ (Set.univ : Set (ZMod 5)))) ∪
  (lambdaTail3D : Set (Fin 3 → ZMod 5))

/-- Coercing `lambdaFinset` to `Set (Fin 3 → ZMod 5)` equals `lambdaSet`. -/
@[simp]
theorem coe_lambdaFinset : (lambdaFinset : Set (Fin 3 → ZMod 5)) = lambdaSet := by
  simp [lambdaFinset, lambdaSet]

/-- A subset `A` of `Fin n → ZMod 5` is a *`VL`-set* (`IsVLSet A`) if `3 ≤ n` and `A` is linearly
isomorphic to `lambdaSet ×ˢ Set.univ ⊆ (Fin 3 → ZMod 5) × (Fin (n - 3) → ZMod 5)`. -/
def IsVLSet {n : ℕ} (A : Set (Fin n → ZMod 5)) : Prop :=
  3 ≤ n ∧
    AreLinearlyIso A (lambdaSet ×ˢ (Set.univ : Set (Fin (n - 3) → ZMod 5)))

private def inLambda (x y z : ZMod 5) : Bool :=
  ((x == 1 || x == -1) && y == 0) ||
  ((y == 1 || y == -1) && x == 0) ||
  (x == -1 && y == 2 && (z == 0 || z == 1)) ||
  (x == 2 && y == 1 && (z == 1 || z == 2)) ||
  (x == 1 && y == -2 && (z == 0 || z == -1)) ||
  (x == -2 && y == -1 && (z == -1 || z == -2))

private def lambdaList : List (ZMod 5 × ZMod 5 × ZMod 5) :=
  [ (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 0, 4),
    (-1, 0, 0), (-1, 0, 1), (-1, 0, 2), (-1, 0, 3), (-1, 0, 4),
    (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 1, 4),
    (0, -1, 0), (0, -1, 1), (0, -1, 2), (0, -1, 3), (0, -1, 4),
    (-1, 2, 0), (-1, 2, 1), (2, 1, 1), (2, 1, 2),
    (1, -2, 0), (1, -2, -1), (-2, -1, -1), (-2, -1, -2) ]

private lemma inLambda_spec :
    ∀ x y z : ZMod 5,
      inLambda x y z = true ↔
        ((x = 1 ∨ x = -1) ∧ y = 0) ∨
        ((y = 1 ∨ y = -1) ∧ x = 0) ∨
        (x = -1 ∧ y = 2 ∧ (z = 0 ∨ z = 1)) ∨
        (x = 2 ∧ y = 1 ∧ (z = 1 ∨ z = 2)) ∨
        (x = 1 ∧ y = -2 ∧ (z = 0 ∨ z = -1)) ∨
        (x = -2 ∧ y = -1 ∧ (z = -1 ∨ z = -2)) := by
  decide

private lemma vec3_eq_iff (x y z : ZMod 5) (v : Fin 3 → ZMod 5) :
    vec3 x y z = v ↔ x = v 0 ∧ y = v 1 ∧ z = v 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i
    fin_cases i <;> rfl

private lemma mem_lambdaBase_part_iff (x y z : ZMod 5) :
    (∃ p : (Fin 2 → ZMod 5) × ZMod 5,
      p.1 ∈ lambdaBase2D ∧ vec3 (p.1 0) (p.1 1) p.2 = vec3 x y z) ↔
      ((x = 1 ∨ x = -1) ∧ y = 0) ∨ ((y = 1 ∨ y = -1) ∧ x = 0) := by
  simp only [lambdaBase2D, Finset.mem_insert, Finset.mem_singleton, vec3_eq_iff,
    vec3_zero, vec3_one, vec3_two]
  constructor
  · rintro ⟨⟨u, w⟩, rfl | rfl | rfl | rfl, h1, h2, _⟩ <;> simp at h1 h2
    · exact Or.inl ⟨Or.inl h1.symm, h2.symm⟩
    · exact Or.inl ⟨Or.inr h1.symm, h2.symm⟩
    · exact Or.inr ⟨Or.inl h2.symm, h1.symm⟩
    · exact Or.inr ⟨Or.inr h2.symm, h1.symm⟩
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩)
    · exact ⟨(vec2 1 0, z), Or.inl rfl, rfl, rfl, rfl⟩
    · exact ⟨(vec2 (-1) 0, z), Or.inr (Or.inl rfl), rfl, rfl, rfl⟩
    · exact ⟨(vec2 0 1, z), Or.inr (Or.inr (Or.inl rfl)), rfl, rfl, rfl⟩
    · exact ⟨(vec2 0 (-1), z), Or.inr (Or.inr (Or.inr rfl)), rfl, rfl, rfl⟩

private lemma mem_lambdaTail3D_iff (x y z : ZMod 5) :
    vec3 x y z ∈ lambdaTail3D ↔
      (x = -1 ∧ y = 2 ∧ (z = 0 ∨ z = 1)) ∨
      (x = 2 ∧ y = 1 ∧ (z = 1 ∨ z = 2)) ∨
      (x = 1 ∧ y = -2 ∧ (z = 0 ∨ z = -1)) ∨
      (x = -2 ∧ y = -1 ∧ (z = -1 ∨ z = -2)) := by
  simp only [lambdaTail3D, Finset.mem_insert, Finset.mem_singleton, vec3_eq_iff,
    vec3_zero, vec3_one, vec3_two]
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, rfl, Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr rfl⟩))
  · rintro (⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
      ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩) <;> simp

private lemma inLambda_eq_true_iff (x y z : ZMod 5) :
    inLambda x y z = true ↔ vec3 x y z ∈ lambdaSet := by
  rw [inLambda_spec, lambdaSet, Set.mem_union, Set.mem_image]
  simp only [Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true]
  rw [mem_lambdaBase_part_iff, mem_lambdaTail3D_iff, or_assoc]

private lemma lambdaList_length : lambdaList.length = 28 := by decide

private lemma lambdaList_nodup : lambdaList.Nodup := by decide

private lemma inLambda_eq_contains :
    ∀ x y z : ZMod 5, inLambda x y z = lambdaList.contains (x, y, z) := by
  decide

private lemma mem_lambdaList_iff (x y z : ZMod 5) :
    (x, y, z) ∈ lambdaList ↔ inLambda x y z = true := by
  rw [inLambda_eq_contains, List.contains_iff_mem]

/-- The Lev–Versteegen configuration `lambdaSet` has cardinality `28`. -/
theorem lambdaSet_ncard : lambdaSet.ncard = 28 := by
  let f : ZMod 5 × ZMod 5 × ZMod 5 → Fin 3 → ZMod 5 := fun p ↦ vec3 p.1 p.2.1 p.2.2
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    have h0 : x₁ = x₂ := congr_fun h 0
    have h1 : y₁ = y₂ := congr_fun h 1
    have h2 : z₁ = z₂ := congr_fun h 2
    subst h0 h1 h2
    rfl
  have himg : f '' (lambdaList.toFinset : Set (ZMod 5 × ZMod 5 × ZMod 5)) = lambdaSet := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset, f]
    constructor
    · rintro ⟨⟨x, y, z⟩, hp, rfl⟩
      exact (inLambda_eq_true_iff x y z).mp ((mem_lambdaList_iff x y z).mp hp)
    · intro hv
      refine ⟨(v 0, v 1, v 2), (mem_lambdaList_iff (v 0) (v 1) (v 2)).mpr
        ((inLambda_eq_true_iff (v 0) (v 1) (v 2)).mpr ?_), ?_⟩
      · rwa [show vec3 (v 0) (v 1) (v 2) = v from (vec3_eq_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩]
      · exact (vec3_eq_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup lambdaList_nodup, lambdaList_length]

private lemma lambdaList_sumFree_bool :
    (lambdaList.all fun a ↦ lambdaList.all fun b ↦
      !inLambda (a.1 + b.1) (a.2.1 + b.2.1) (a.2.2 + b.2.2)) = true := by
  decide

/-- The Lev–Versteegen configuration `lambdaSet` is sum-free. -/
theorem lambdaSet_isSumFree : lambdaSet.IsSumFree := by
  intro u hu v hv huv
  have hu' : inLambda (u 0) (u 1) (u 2) = true :=
    (inLambda_eq_true_iff (u 0) (u 1) (u 2)).mpr
      (by rwa [show vec3 (u 0) (u 1) (u 2) = u from (vec3_eq_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩])
  have hv' : inLambda (v 0) (v 1) (v 2) = true :=
    (inLambda_eq_true_iff (v 0) (v 1) (v 2)).mpr
      (by rwa [show vec3 (v 0) (v 1) (v 2) = v from (vec3_eq_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩])
  have huv' : inLambda (u 0 + v 0) (u 1 + v 1) (u 2 + v 2) = true :=
    (inLambda_eq_true_iff (u 0 + v 0) (u 1 + v 1) (u 2 + v 2)).mpr
      (by rwa [show vec3 (u 0 + v 0) (u 1 + v 1) (u 2 + v 2) = u + v from
        (vec3_eq_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩])
  have hu_mem : (u 0, u 1, u 2) ∈ lambdaList := (mem_lambdaList_iff _ _ _).mpr hu'
  have hv_mem : (v 0, v 1, v 2) ∈ lambdaList := (mem_lambdaList_iff _ _ _).mpr hv'
  have h1 := List.all_eq_true.mp lambdaList_sumFree_bool (u 0, u 1, u 2) hu_mem
  have h2 := List.all_eq_true.mp h1 (v 0, v 1, v 2) hv_mem
  dsimp only at h2
  rw [huv'] at h2
  contradiction

private lemma lambdaList_not_normal_bool :
    ∀ c₁ c₂ c₃ : ZMod 5,
      (lambdaList.all fun p ↦
        (c₁ * p.1 + c₂ * p.2.1 + c₃ * p.2.2 == 1) ||
          (c₁ * p.1 + c₂ * p.2.1 + c₃ * p.2.2 == -1)) = false := by
  decide

/-- The Lev–Versteegen configuration `lambdaSet` is not normal. -/
theorem not_isNormalSumFree_lambdaSet : ¬ IsNormalSumFree lambdaSet := by
  intro hnorm
  obtain ⟨φ, _, hvals⟩ := isNormalSumFree_iff_exists_linearMap.mp hnorm
  let c₁ : ZMod 5 := φ (Pi.single 0 1)
  let c₂ : ZMod 5 := φ (Pi.single 1 1)
  let c₃ : ZMod 5 := φ (Pi.single 2 1)
  have hall : (lambdaList.all fun p ↦
      (c₁ * p.1 + c₂ * p.2.1 + c₃ * p.2.2 == 1) ||
        (c₁ * p.1 + c₂ * p.2.1 + c₃ * p.2.2 == -1)) = true := by
    refine List.all_eq_true.mpr fun p hp ↦ ?_
    have hv_mem : vec3 p.1 p.2.1 p.2.2 ∈ lambdaSet :=
      (inLambda_eq_true_iff p.1 p.2.1 p.2.2).mp ((mem_lambdaList_iff p.1 p.2.1 p.2.2).mp hp)
    have hval := hvals (vec3 p.1 p.2.1 p.2.2) hv_mem
    have hv_eq : vec3 p.1 p.2.1 p.2.2 =
        p.1 • Pi.single 0 1 + p.2.1 • Pi.single 1 1 + p.2.2 • Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp
    rw [hv_eq, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hval
    have hsum : p.1 * c₁ + p.2.1 * c₂ + p.2.2 * c₃ =
        c₁ * p.1 + c₂ * p.2.1 + c₃ * p.2.2 := by ring
    rw [hsum] at hval
    rcases hval with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hfalse := lambdaList_not_normal_bool c₁ c₂ c₃
  rw [hall] at hfalse
  contradiction

private lemma lambdaList_aperiodic_bool :
    ∀ g₁ g₂ g₃ : ZMod 5,
      (g₁ == 0 && g₂ == 0 && g₃ == 0) = false →
        (lambdaList.all fun p ↦ inLambda (g₁ + p.1) (g₂ + p.2.1) (g₃ + p.2.2)) = false := by
  decide

/-- The Lev–Versteegen configuration `lambdaSet` is additively aperiodic. -/
theorem lambdaSet_isAddAperiodic : lambdaSet.IsAddAperiodic := by
  rw [Set.isAddAperiodic_iff_forall_ne_zero]
  intro g hg hstab
  have hne0 : (g 0 == 0 && g 1 == 0 && g 2 == 0) = false := by
    by_contra htrue
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at htrue
    apply hg
    ext i
    fin_cases i
    · exact htrue.1.1
    · exact htrue.1.2
    · exact htrue.2
  have hfalse := lambdaList_aperiodic_bool (g 0) (g 1) (g 2) hne0
  have htrue :
      (lambdaList.all fun p ↦ inLambda (g 0 + p.1) (g 1 + p.2.1) (g 2 + p.2.2)) = true := by
    refine List.all_eq_true.mpr fun p hp ↦ ?_
    have hp_mem : vec3 p.1 p.2.1 p.2.2 ∈ lambdaSet :=
      (inLambda_eq_true_iff p.1 p.2.1 p.2.2).mp ((mem_lambdaList_iff p.1 p.2.1 p.2.2).mp hp)
    have hgp_mem : g + vec3 p.1 p.2.1 p.2.2 ∈ lambdaSet := by
      rw [← hstab]
      exact Set.mem_vadd_set.mpr ⟨vec3 p.1 p.2.1 p.2.2, hp_mem, rfl⟩
    have hgp_eq : vec3 (g 0 + p.1) (g 1 + p.2.1) (g 2 + p.2.2) = g + vec3 p.1 p.2.1 p.2.2 := by
      ext i
      fin_cases i <;> rfl
    exact (inLambda_eq_true_iff _ _ _).mpr (hgp_eq ▸ hgp_mem)
  rw [htrue] at hfalse
  contradiction

private lemma lambdaList_covering_bool :
    ∀ x y z : ZMod 5,
      (inLambda x y z ||
        lambdaList.any fun a ↦
          inLambda (x - a.1) (y - a.2.1) (z - a.2.2) ||
            inLambda (a.1 - x) (a.2.1 - y) (a.2.2 - z)) = true := by
  decide

/-- `lambdaSet ∪ (lambdaSet + lambdaSet) ∪ (lambdaSet - lambdaSet) = Set.univ`. -/
theorem lambdaSet_union_add_sub_eq_univ :
    lambdaSet ∪ (lambdaSet + lambdaSet) ∪ (lambdaSet - lambdaSet) = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, Set.mem_union]
  have hcov := lambdaList_covering_bool (v 0) (v 1) (v 2)
  simp only [Bool.or_eq_true, List.any_eq_true] at hcov
  have hv_eq : vec3 (v 0) (v 1) (v 2) = v := (vec3_eq_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩
  rcases hcov with hv_in | ⟨a, ha_mem, hadd | hsub⟩
  · exact Or.inl (Or.inl (hv_eq ▸ (inLambda_eq_true_iff (v 0) (v 1) (v 2)).mp hv_in))
  · refine Or.inl (Or.inr ⟨vec3 a.1 a.2.1 a.2.2, ?_,
      vec3 (v 0 - a.1) (v 1 - a.2.1) (v 2 - a.2.2), ?_, ?_⟩)
    · exact (inLambda_eq_true_iff _ _ _).mp ((mem_lambdaList_iff _ _ _).mp ha_mem)
    · exact (inLambda_eq_true_iff _ _ _).mp hadd
    · ext i; fin_cases i <;> simp
  · refine Or.inr ⟨vec3 a.1 a.2.1 a.2.2, ?_,
      vec3 (a.1 - v 0) (a.2.1 - v 1) (a.2.2 - v 2), ?_, ?_⟩
    · exact (inLambda_eq_true_iff _ _ _).mp ((mem_lambdaList_iff _ _ _).mp ha_mem)
    · exact (inLambda_eq_true_iff _ _ _).mp hsub
    · ext i; fin_cases i <;> simp

/-- The Lev–Versteegen configuration `lambdaSet` is maximal sum-free. -/
theorem lambdaSet_isMaximalSumFree : lambdaSet.IsMaximalSumFree := by
  have hnt : Nontrivial (Fin 3 → ZMod 5) := ⟨⟨0, vec3 1 0 0, fun h ↦ by
    have h0 : (0 : ZMod 5) = 1 := congr_fun h 0
    revert h0
    decide⟩⟩
  refine Set.isMaximalSumFree_iff_subset_union.mpr ⟨lambdaSet_isSumFree, ?_, fun x hx ↦ ?_⟩
  · exact ⟨vec3 1 0 0, (inLambda_eq_true_iff 1 0 0).mp (by decide)⟩
  · have huniv : x ∈ lambdaSet ∪ (lambdaSet + lambdaSet) ∪ (lambdaSet - lambdaSet) := by
      rw [lambdaSet_union_add_sub_eq_univ]
      exact Set.mem_univ x
    rcases huniv with (hx' | hxAA) | hxSub
    · exact (hx hx').elim
    · exact Or.inr (Or.inl hxAA)
    · exact Or.inr (Or.inr hxSub)

/-- Being a `VL`-set is invariant under linear equivalences between coordinate spaces. -/
theorem IsVLSet.linearEquiv {n m : ℕ} {A : Set (Fin n → ZMod 5)}
    (hA : IsVLSet A) (e : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin m → ZMod 5)) :
    IsVLSet (e '' A) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hnm : n = m := by
    have h1 : Module.finrank (ZMod 5) (Fin n → ZMod 5) = n := Module.finrank_fin_fun (ZMod 5)
    have h2 : Module.finrank (ZMod 5) (Fin m → ZMod 5) = m := Module.finrank_fin_fun (ZMod 5)
    rw [← h1, ← h2]
    exact e.finrank_eq
  subst hnm
  obtain ⟨hn, hIso⟩ := hA
  refine ⟨hn, (AreLinearlyIso.symm ⟨e, rfl⟩).trans hIso⟩

/-- Every `VL`-set is sum-free. -/
theorem IsVLSet.isSumFree {n : ℕ} {A : Set (Fin n → ZMod 5)} (hA : IsVLSet A) :
    A.IsSumFree := by
  obtain ⟨_, hIso⟩ := hA
  rw [hIso.isSumFree_iff]
  have hpre : lambdaSet ×ˢ (Set.univ : Set (Fin (n - 3) → ZMod 5)) =
      (AddMonoidHom.fst (Fin 3 → ZMod 5) (Fin (n - 3) → ZMod 5)) ⁻¹' lambdaSet := by
    ext ⟨x, y⟩
    simp
  rw [hpre]
  exact lambdaSet_isSumFree.preimage _

/-- Every `VL`-set in `Fin n → ZMod 5` has cardinality `28 * 5 ^ (n - 3)`. -/
theorem IsVLSet.ncard {n : ℕ} {A : Set (Fin n → ZMod 5)} (hA : IsVLSet A) :
    A.ncard = 28 * 5 ^ (n - 3) := by
  obtain ⟨_, hIso⟩ := hA
  rw [hIso.ncard_eq, Set.ncard_prod, lambdaSet_ncard, ncard_univ_fin_zmod_five]

/-- No `VL`-set is normal. -/
theorem IsVLSet.not_isNormalSumFree {n : ℕ} {A : Set (Fin n → ZMod 5)} (hA : IsVLSet A) :
    ¬ IsNormalSumFree A := by
  intro hnorm
  obtain ⟨_, e, he⟩ := hA
  obtain ⟨φ, _, hvals⟩ := isNormalSumFree_iff_exists_linearMap.mp hnorm
  let ι : (Fin 3 → ZMod 5) →ₗ[ZMod 5] ((Fin 3 → ZMod 5) × (Fin (n - 3) → ZMod 5)) :=
    LinearMap.inl (ZMod 5) (Fin 3 → ZMod 5) (Fin (n - 3) → ZMod 5)
  let ψ : (Fin 3 → ZMod 5) →ₗ[ZMod 5] ZMod 5 := (φ.comp e.symm.toLinearMap).comp ι
  have hψ_vals : ∀ x ∈ lambdaSet, ψ x = 1 ∨ ψ x = -1 := by
    intro x hx
    have hx_prod : ι x ∈ lambdaSet ×ˢ (Set.univ : Set (Fin (n - 3) → ZMod 5)) :=
      ⟨hx, Set.mem_univ 0⟩
    rw [← he] at hx_prod
    obtain ⟨y, hyA, hyx⟩ := hx_prod
    have hy_eq : e.symm (ι x) = y := e.injective (by simp [hyx])
    simpa [ψ, hy_eq] using hvals y hyA
  have hψ_surj : Function.Surjective ψ := by
    have hx0 : vec3 1 0 0 ∈ lambdaSet := (inLambda_eq_true_iff 1 0 0).mp (by decide)
    have hsq : ψ (vec3 1 0 0) * ψ (vec3 1 0 0) = 1 := by
      rcases hψ_vals (vec3 1 0 0) hx0 with h1 | h1 <;> rw [h1] <;> decide
    intro c
    refine ⟨(c * ψ (vec3 1 0 0)) • vec3 1 0 0, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, hsq, mul_one]
  exact not_isNormalSumFree_lambdaSet
    (isNormalSumFree_iff_exists_linearMap.mpr ⟨ψ, hψ_surj, hψ_vals⟩)

/-- Every `VL`-set in `Fin n → ZMod 5` belongs to `SFSet (Fin n → ZMod 5) 1`. -/
theorem IsVLSet.mem_SFSet_one {n : ℕ} {A : Set (Fin n → ZMod 5)} (hA : IsVLSet A) :
    A ∈ SFSet (Fin n → ZMod 5) 1 :=
  (mem_SFSet_one_iff (by have := hA.1; omega)).mpr ⟨hA.isSumFree, hA.not_isNormalSumFree⟩

private def splitFin3Equiv {n : ℕ} (hn : 3 ≤ n) :
    (Fin n → ZMod 5) ≃ₗ[ZMod 5] ((Fin 3 → ZMod 5) × (Fin (n - 3) → ZMod 5)) where
  toFun v := (fun i : Fin 3 ↦ v ⟨i, by omega⟩, fun j : Fin (n - 3) ↦ v ⟨3 + j, by omega⟩)
  invFun p k := if hk : (k : ℕ) < 3 then p.1 ⟨k, hk⟩ else p.2 ⟨k - 3, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext k
    dsimp only
    split_ifs with hk
    · rfl
    · exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp [i.isLt]
    · dsimp only
      split_ifs with hk
      · omega
      · exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- Lower bound on `sfNumber (Fin n → ZMod 5) 1` for `3 ≤ n`:
`28 * 5 ^ (n - 3) ≤ sfNumber (Fin n → ZMod 5) 1`. -/
theorem le_sfNumber_one {n : ℕ} (hn : 3 ≤ n) :
    28 * 5 ^ (n - 3) ≤ sfNumber (Fin n → ZMod 5) 1 := by
  let e := splitFin3Equiv hn
  let A : Set (Fin n → ZMod 5) :=
    e.symm '' (lambdaSet ×ˢ (Set.univ : Set (Fin (n - 3) → ZMod 5)))
  have hA_vl : IsVLSet A := by
    refine ⟨hn, ⟨e, ?_⟩⟩
    ext x
    simp only [A, Set.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  calc 28 * 5 ^ (n - 3) = A.ncard := hA_vl.ncard.symm
    _ ≤ sfNumber (Fin n → ZMod 5) 1 := le_sfNumber hA_vl.mem_SFSet_one

/-- For `1 ≤ n`, there exists an affine hyperplane `H` in `Fin n → ZMod 5` not containing `0`. -/
theorem exists_isAffineHyperplane_zero_notMem {n : ℕ} (hn : 1 ≤ n) :
    ∃ H : AffineSubspace (ZMod 5) (Fin n → ZMod 5),
      IsAffineHyperplane H ∧ (0 : Fin n → ZMod 5) ∉ H := by
  let φ : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
    LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin n ↦ ZMod 5) ⟨0, hn⟩
  have hφ : Function.Surjective φ := fun c ↦ ⟨fun _ ↦ c, LinearMap.proj_apply _ _⟩
  refine ⟨linearLevelSet φ 1, linearLevelSet_isAffineHyperplane φ hφ 1, ?_⟩
  change φ 0 ≠ 1
  rw [map_zero]
  decide

/-- For `1 ≤ n`, there exists a nonempty normal sum-free subset of `Fin n → ZMod 5`. -/
theorem exists_nonempty_isNormalSumFree {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Set (Fin n → ZMod 5), A.Nonempty ∧ IsNormalSumFree A := by
  obtain ⟨H, hH, h0⟩ := exists_isAffineHyperplane_zero_notMem hn
  exact ⟨(H : Set _) ∪ -(H : Set _), hH.1.mono Set.subset_union_left,
    ⟨H, hH, h0, Set.Subset.rfl⟩⟩

/-- The Lev–Versteegen configuration `lambdaSet` is a `VL`-set in `Fin 3 → ZMod 5`. -/
theorem lambdaSet_isVLSet : IsVLSet lambdaSet := by
  let e := splitFin3Equiv (le_refl 3)
  refine ⟨le_refl 3, ⟨e, ?_⟩⟩
  ext ⟨y, z⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hx1 : (e x).1 = x := funext fun _ ↦ rfl
    have hy : (e x).1 = y := congrArg Prod.fst hxy
    rwa [← hy, hx1]
  · intro hy
    refine ⟨y, hy, Prod.ext (funext fun _ ↦ rfl) (funext fun j ↦ ?_)⟩
    exact Fin.elim0 j

/-- For `3 ≤ n`, there exists a `VL`-set in `Fin n → ZMod 5`. -/
theorem exists_isVLSet {n : ℕ} (hn : 3 ≤ n) : ∃ A : Set (Fin n → ZMod 5), IsVLSet A := by
  let e := splitFin3Equiv hn
  refine ⟨e.symm '' (lambdaSet ×ˢ (Set.univ : Set (Fin (n - 3) → ZMod 5))), hn, ⟨e, ?_⟩⟩
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩

end VLConfiguration

end Papers.arxiv_2604_02894
