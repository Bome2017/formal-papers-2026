module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2608_20152.ExpectationFormula
public import Papers.arxiv_2608_20152.Model
public import Papers.arxiv_2608_20152.SimplexEncoder

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Generalized Random Access Problem: Balanced Quasi-Arcs and Recovering Subset Counts

Formalizes under standard Lean axioms the combinatorial definition, projective incidence
properties, and exact recovering subset counts `α_I(s)` for balanced quasi-arcs in dimension
three from Section 7 of Gruica, Petrillo, and Zullo, "The Generalized Random Access Problem
for Linear Codes" (`arXiv:2608.20152v1`).

## Main declarations

- **Balanced quasi-arcs in dimension three** (Section 7):
  `BalancedQuasiArc`, `BalancedQuasiArc.points`, `BalancedQuasiArc.mem_points`,
  `BalancedQuasiArc.card_points`, `BalancedQuasiArc.projSystem`,
  `BalancedQuasiArc.generatorMatrix`, `BalancedQuasiArc.rank_generatorMatrix`.
- **Recovering subset counts and expected value definitions** (Section 7):
  `alphaCount_quasiArc_singleton`, `alphaCount_quasiArc_pair`, `alphaCount_quasiArc_univ`,
  and `quasiArcExpectedValue`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 7: `BalancedQuasiArc`,
    `alphaCount_quasiArc_singleton`,
    `alphaCount_quasiArc_pair`,
    `alphaCount_quasiArc_univ`, and `quasiArcExpectedValue`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix
open scoped LinearAlgebra.Projectivization

/-! ### Section 7: Balanced Quasi-Arcs in Dimension Three -/

section DimensionThree

/-- A balanced quasi-arc `𝒢_x` of weight `x` in `ℙ F (Fin 3 → F)` with respect to the three
fundamental points `E_0 = [1:0:0]`, `E_1 = [0:1:0]`, `E_2 = [0:0:1]`. -/
@[ext]
structure BalancedQuasiArc (F : Type*) [Field F] (x : ℕ) where
  /-- Points of `𝒢_x` on the fundamental line `E_0 E_1` outside `{E_0, E_1}`. -/
  G₁ : Finset (Projectivization F (Fin 3 → F))
  /-- Points of `𝒢_x` on the fundamental line `E_1 E_2` outside `{E_1, E_2}`. -/
  G₂ : Finset (Projectivization F (Fin 3 → F))
  /-- Points of `𝒢_x` on the fundamental line `E_2 E_0` outside `{E_2, E_0}`. -/
  G₃ : Finset (Projectivization F (Fin 3 → F))
  /-- Cardinality of `G₁` equals `x`. -/
  card_G₁ : G₁.card = x
  /-- Cardinality of `G₂` equals `x`. -/
  card_G₂ : G₂.card = x
  /-- Cardinality of `G₃` equals `x`. -/
  card_G₃ : G₃.card = x
  /-- `G₁` lies on `E_0 E_1`. -/
  subset_line₀₁ :
    ∀ p ∈ G₁, p ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) (k := 3) 0) (fundamentalPoint (F := F) (k := 3) 1)
  /-- `G₂` lies on `E_1 E_2`. -/
  subset_line₁₂ :
    ∀ p ∈ G₂, p ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) (k := 3) 1) (fundamentalPoint (F := F) (k := 3) 2)
  /-- `G₃` lies on `E_2 E_0`. -/
  subset_line₂₀ :
    ∀ p ∈ G₃, p ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) (k := 3) 2) (fundamentalPoint (F := F) (k := 3) 0)
  /-- `G₁` contains no fundamental point. -/
  not_mem_fund₀ : ∀ i : Fin 3, fundamentalPoint (F := F) (k := 3) i ∉ G₁
  /-- `G₂` contains no fundamental point. -/
  not_mem_fund₁ : ∀ i : Fin 3, fundamentalPoint (F := F) (k := 3) i ∉ G₂
  /-- `G₃` contains no fundamental point. -/
  not_mem_fund₂ : ∀ i : Fin 3, fundamentalPoint (F := F) (k := 3) i ∉ G₃
  /-- Every projective line distinct from the three fundamental lines meets `𝒢_x` in at most
  two points. -/
  secant_le_two :
    ∀ L : Projectivization.Subspace F (Fin 3 → F),
      Module.finrank F L.submodule = 2 →
      L ≠ Projectivization.joinLine
        (fundamentalPoint (F := F) (k := 3) 0) (fundamentalPoint (F := F) (k := 3) 1) →
      L ≠ Projectivization.joinLine
        (fundamentalPoint (F := F) (k := 3) 1) (fundamentalPoint (F := F) (k := 3) 2) →
      L ≠ Projectivization.joinLine
        (fundamentalPoint (F := F) (k := 3) 2) (fundamentalPoint (F := F) (k := 3) 0) →
      ∀ S : Finset (Projectivization F (Fin 3 → F)),
        (∀ p ∈ S, (p = fundamentalPoint (F := F) (k := 3) 0 ∨
          p = fundamentalPoint (F := F) (k := 3) 1 ∨
          p = fundamentalPoint (F := F) (k := 3) 2 ∨
          p ∈ G₁ ∨ p ∈ G₂ ∨ p ∈ G₃) ∧ p ∈ L) →
        S.card ≤ 2

namespace BalancedQuasiArc

variable {F : Type*} [Field F] {x : ℕ}

/-- The underlying point set `𝒢_x = {E_0, E_1, E_2} ∪ G₁ ∪ G₂ ∪ G₃` in `ℙ F (Fin 3 → F)`. -/
noncomputable def points (Q : BalancedQuasiArc F x) :
    Finset (Projectivization F (Fin 3 → F)) := by
  classical
  exact insert (fundamentalPoint (F := F) (k := 3) 0)
    (insert (fundamentalPoint (F := F) (k := 3) 1)
      (insert (fundamentalPoint (F := F) (k := 3) 2) (Q.G₁ ∪ Q.G₂ ∪ Q.G₃)))

/-- Membership characterization of `BalancedQuasiArc.points`. -/
@[simp]
theorem mem_points (Q : BalancedQuasiArc F x) (p : Projectivization F (Fin 3 → F)) :
    p ∈ Q.points ↔
      p = fundamentalPoint (F := F) (k := 3) 0 ∨
        p = fundamentalPoint (F := F) (k := 3) 1 ∨
        p = fundamentalPoint (F := F) (k := 3) 2 ∨
        p ∈ Q.G₁ ∨ p ∈ Q.G₂ ∨ p ∈ Q.G₃ := by
  classical
  change p ∈ insert (fundamentalPoint (F := F) (k := 3) 0)
    (insert (fundamentalPoint (F := F) (k := 3) 1)
      (insert (fundamentalPoint (F := F) (k := 3) 2) (Q.G₁ ∪ Q.G₂ ∪ Q.G₃))) ↔ _
  simp

/-- Finset-union unfolding of `BalancedQuasiArc.points` under `[DecidableEq]`. -/
theorem points_def [DecidableEq (Projectivization F (Fin 3 → F))] (Q : BalancedQuasiArc F x) :
    Q.points = insert (fundamentalPoint (F := F) (k := 3) 0)
      (insert (fundamentalPoint (F := F) (k := 3) 1)
        (insert (fundamentalPoint (F := F) (k := 3) 2) (Q.G₁ ∪ Q.G₂ ∪ Q.G₃))) := by
  ext p
  simp [mem_points]

end BalancedQuasiArc

section QuasiArcGeometry

private lemma span_range_fundamentalPoint_eq_top (F : Type*) [Field F] :
    Projectivization.Subspace.span
      (Set.range (fundamentalPoint (F := F) : Fin 3 → Projectivization F (Fin 3 → F))) = ⊤ := by
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_span, Projectivization.Subspace.submodule.map_top]
  refine top_unique fun v hv ↦ ?_
  rw [← (Pi.basisFun F (Fin 3)).span_eq] at hv
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨m, rfl⟩
  exact Submodule.mem_iSup_of_mem (fundamentalPoint (F := F) m)
    (Submodule.mem_iSup_of_mem ⟨m, rfl⟩ (by simp))

private lemma fundamentalPoint_notMem_joinLine {F : Type*} [Field F] {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    fundamentalPoint (F := F) k ∉
      Projectivization.joinLine (fundamentalPoint (F := F) i) (fundamentalPoint (F := F) j) := by
  intro hkmem
  let L := Projectivization.joinLine (fundamentalPoint (F := F) i) (fundamentalPoint (F := F) j)
  have hL2 : Module.finrank F L.submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
      (fundamentalPoint_injective.ne hij)
  have hle : (⊤ : Projectivization.Subspace F (Fin 3 → F)) ≤ L := by
    rw [← span_range_fundamentalPoint_eq_top F, Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨m, rfl⟩
    have hm : m = i ∨ m = j ∨ m = k := by omega
    rcases hm with rfl | rfl | rfl
    · exact Projectivization.mem_joinLine_left _ _
    · exact Projectivization.mem_joinLine_right _ _
    · exact hkmem
  have h3le2 : Module.finrank F (Fin 3 → F) ≤ 2 := by
    rw [← hL2, ← finrank_top F (Fin 3 → F)]
    have hsub := Projectivization.Subspace.submodule.monotone hle
    rw [Projectivization.Subspace.submodule.map_top] at hsub
    exact Submodule.finrank_mono hsub
  rw [Module.finrank_fin_fun] at h3le2
  omega

private lemma joinLine_fundamentalPoint_inter {F : Type*} [Field F] {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p : Projectivization F (Fin 3 → F))
    (hp1 : p ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) i) (fundamentalPoint (F := F) j))
    (hp2 : p ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) j) (fundamentalPoint (F := F) k)) :
    p = fundamentalPoint (F := F) j := by
  by_contra hpj
  have hle1 : Projectivization.joinLine p (fundamentalPoint (F := F) j) ≤
      Projectivization.joinLine (fundamentalPoint (F := F) i) (fundamentalPoint (F := F) j) :=
    Projectivization.joinLine_le_iff.mpr ⟨hp1, Projectivization.mem_joinLine_right _ _⟩
  have hle2 : Projectivization.joinLine p (fundamentalPoint (F := F) j) ≤
      Projectivization.joinLine (fundamentalPoint (F := F) j) (fundamentalPoint (F := F) k) :=
    Projectivization.joinLine_le_iff.mpr ⟨hp2, Projectivization.mem_joinLine_left _ _⟩
  have heq1 : Projectivization.joinLine p (fundamentalPoint (F := F) j) =
      Projectivization.joinLine (fundamentalPoint (F := F) i) (fundamentalPoint (F := F) j) := by
    apply Projectivization.Subspace.submodule.injective
    exact Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle1)
      ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpj).trans
        (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
          (fundamentalPoint_injective.ne hij)).symm)
  have heq2 : Projectivization.joinLine p (fundamentalPoint (F := F) j) =
      Projectivization.joinLine (fundamentalPoint (F := F) j) (fundamentalPoint (F := F) k) := by
    apply Projectivization.Subspace.submodule.injective
    exact Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle2)
      ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpj).trans
        (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
          (fundamentalPoint_injective.ne hjk)).symm)
  have hkmem : fundamentalPoint (F := F) k ∈
      Projectivization.joinLine (fundamentalPoint (F := F) i) (fundamentalPoint (F := F) j) := by
    rw [← heq1, heq2]
    exact Projectivization.mem_joinLine_right _ _
  exact fundamentalPoint_notMem_joinLine hij hjk hik hkmem

private lemma joinLine_fundamentalPoint_ne {F : Type*} [Field F]
    {a b c d : Fin 3} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ({a, b} : Finset (Fin 3)) ≠ {c, d}) :
    Projectivization.joinLine (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b) ≠
      Projectivization.joinLine (fundamentalPoint (F := F) c) (fundamentalPoint (F := F) d) := by
  intro heq
  have hmem : ∀ u ∈ ({c, d} : Finset (Fin 3)), u ∈ ({a, b} : Finset (Fin 3)) := by
    intro u hu
    have hu_line : fundamentalPoint (F := F) u ∈
        Projectivization.joinLine (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b) := by
      rw [heq]
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Projectivization.mem_joinLine_left _ _
      · rw [Finset.mem_singleton.mp hu']; exact Projectivization.mem_joinLine_right _ _
    by_contra hua
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hua
    exact fundamentalPoint_notMem_joinLine hab (Ne.symm hua.2) (Ne.symm hua.1) hu_line
  have hsub : ({c, d} : Finset (Fin 3)) ⊆ {a, b} := hmem
  have hcard1 : ({c, d} : Finset (Fin 3)).card = 2 := Finset.card_pair hcd
  have hcard2 : ({a, b} : Finset (Fin 3)).card = 2 := Finset.card_pair hab
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

end QuasiArcGeometry

namespace BalancedQuasiArc

variable {F : Type*} [Field F] {x : ℕ} (Q : BalancedQuasiArc F x)

/-- Cardinality of `Q.points` equals `3 * x + 3`. -/
theorem card_points : Q.points.card = 3 * x + 3 := by
  classical
  rw [points_def]
  have hd12 : Disjoint Q.G₁ Q.G₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    Q.not_mem_fund₁ 1 (joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide)
      p (Q.subset_line₀₁ p hp1) (Q.subset_line₁₂ p hp2) ▸ hp2)
  have hd13 : Disjoint Q.G₁ Q.G₃ := Finset.disjoint_left.mpr fun p hp1 hp3 ↦
    Q.not_mem_fund₀ 0 (joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide)
      p (Q.subset_line₂₀ p hp3) (Q.subset_line₀₁ p hp1) ▸ hp1)
  have hd23 : Disjoint Q.G₂ Q.G₃ := Finset.disjoint_left.mpr fun p hp2 hp3 ↦
    Q.not_mem_fund₁ 2 (joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide)
      p (Q.subset_line₁₂ p hp2) (Q.subset_line₂₀ p hp3) ▸ hp2)
  have hU : (Q.G₁ ∪ Q.G₂ ∪ Q.G₃).card = 3 * x := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, Q.card_G₁, Q.card_G₂, Q.card_G₃]
    omega
  have hnot : ∀ i : Fin 3, fundamentalPoint (F := F) i ∉ Q.G₁ ∪ Q.G₂ ∪ Q.G₃ := fun i hi ↦ by
    rcases Finset.mem_union.mp hi with hi12 | hi3
    · rcases Finset.mem_union.mp hi12 with hi1 | hi2
      · exact Q.not_mem_fund₀ i hi1
      · exact Q.not_mem_fund₁ i hi2
    · exact Q.not_mem_fund₂ i hi3
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fundamentalPoint_injective.ne (by decide), fundamentalPoint_injective.ne (by decide),
        hnot 0⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fundamentalPoint_injective.ne (by decide), hnot 1⟩),
    Finset.card_insert_of_notMem (hnot 2), hU]

/-- The projective system `Fin (3 * x + 3) → ℙ F (Fin 3 → F)` enumerating `Q.points`. -/
noncomputable def projSystem : Fin (3 * x + 3) → Projectivization F (Fin 3 → F) :=
  fun j ↦ ((Fintype.equivFin Q.points).symm
    (Fin.cast (by rw [Fintype.card_coe, Q.card_points]) j) : Projectivization F (Fin 3 → F))

/-- `Q.projSystem` is injective. -/
theorem projSystem_injective : Function.Injective Q.projSystem :=
  Subtype.val_injective.comp ((Fintype.equivFin Q.points).symm.injective.comp
    (Fin.cast_injective _))

/-- The range of `Q.projSystem` equals `(Q.points : Set (ℙ F (Fin 3 → F)))`. -/
theorem range_projSystem :
    Set.range Q.projSystem = (Q.points : Set (Projectivization F (Fin 3 → F))) := by
  ext p
  simp only [projSystem, Set.mem_range, SetLike.mem_coe]
  constructor
  · rintro ⟨j, rfl⟩
    exact ((Fintype.equivFin Q.points).symm _).2
  · intro hp
    exact ⟨Fin.cast (by rw [Fintype.card_coe, Q.card_points])
      (Fintype.equivFin Q.points ⟨p, hp⟩), by simp⟩

/-- A `3 × (3 * x + 3)` generator matrix associated to `Q`. -/
noncomputable def generatorMatrix : Matrix (Fin 3) (Fin (3 * x + 3)) F :=
  generatorMatrixOfProjSystem Q.projSystem

/-- Definitional unfolding of `BalancedQuasiArc.generatorMatrix`. -/
theorem generatorMatrix_def :
    Q.generatorMatrix = generatorMatrixOfProjSystem Q.projSystem := rfl

/-- `Q.generatorMatrix` has full rank `3`. -/
theorem rank_generatorMatrix : Q.generatorMatrix.rank = 3 := by
  rw [generatorMatrix_def]
  apply rank_generatorMatrixOfProjSystem_of_span_eq_top
  rw [Q.range_projSystem]
  refine top_unique (le_of_eq_of_le (span_range_fundamentalPoint_eq_top F).symm
    (Projectivization.Subspace.span_le_subspace_iff.mpr ?_))
  rintro _ ⟨i, rfl⟩
  exact Projectivization.Subspace.subset_span _ (by
    rw [Finset.mem_coe, Q.mem_points]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl)))

private noncomputable def fundLinePts₀₁ : Finset (Projectivization F (Fin 3 → F)) := by
  classical
  exact insert (fundamentalPoint (F := F) 0) (insert (fundamentalPoint (F := F) 1) Q.G₁)

private noncomputable def fundLinePts₁₂ : Finset (Projectivization F (Fin 3 → F)) := by
  classical
  exact insert (fundamentalPoint (F := F) 1) (insert (fundamentalPoint (F := F) 2) Q.G₂)

private noncomputable def fundLinePts₂₀ : Finset (Projectivization F (Fin 3 → F)) := by
  classical
  exact insert (fundamentalPoint (F := F) 2) (insert (fundamentalPoint (F := F) 0) Q.G₃)

private lemma card_fundLinePts₀₁ : Q.fundLinePts₀₁.card = x + 2 := by
  classical
  rw [fundLinePts₀₁,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fundamentalPoint_injective.ne (by decide), Q.not_mem_fund₀ 0⟩),
    Finset.card_insert_of_notMem (Q.not_mem_fund₀ 1), Q.card_G₁]

private lemma card_fundLinePts₁₂ : Q.fundLinePts₁₂.card = x + 2 := by
  classical
  rw [fundLinePts₁₂,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fundamentalPoint_injective.ne (by decide), Q.not_mem_fund₁ 1⟩),
    Finset.card_insert_of_notMem (Q.not_mem_fund₁ 2), Q.card_G₂]

private lemma card_fundLinePts₂₀ : Q.fundLinePts₂₀.card = x + 2 := by
  classical
  rw [fundLinePts₂₀,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fundamentalPoint_injective.ne (by decide), Q.not_mem_fund₂ 2⟩),
    Finset.card_insert_of_notMem (Q.not_mem_fund₂ 0), Q.card_G₃]

private lemma fundLinePts₀₁_subset_points : Q.fundLinePts₀₁ ⊆ Q.points := by
  classical
  intro p hp
  rw [fundLinePts₀₁, Finset.mem_insert, Finset.mem_insert] at hp
  rw [points_def]
  rcases hp with rfl | rfl | hp
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ hp))))

private lemma fundLinePts₁₂_subset_points : Q.fundLinePts₁₂ ⊆ Q.points := by
  classical
  intro p hp
  rw [fundLinePts₁₂, Finset.mem_insert, Finset.mem_insert] at hp
  rw [points_def]
  rcases hp with rfl | rfl | hp
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ hp))))

private lemma fundLinePts₂₀_subset_points : Q.fundLinePts₂₀ ⊆ Q.points := by
  classical
  intro p hp
  rw [fundLinePts₂₀, Finset.mem_insert, Finset.mem_insert] at hp
  rw [points_def]
  rcases hp with rfl | rfl | hp
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ hp)))

private lemma mem_fundLinePts₀₁_iff (p : Projectivization F (Fin 3 → F)) :
    p ∈ Q.fundLinePts₀₁ ↔
      p ∈ Q.points ∧ p ∈ Projectivization.joinLine
        (fundamentalPoint (F := F) 0) (fundamentalPoint (F := F) 1) := by
  classical
  refine ⟨fun hp ↦ ⟨Q.fundLinePts₀₁_subset_points hp, ?_⟩, fun ⟨hp, hL⟩ ↦ ?_⟩
  · rw [fundLinePts₀₁, Finset.mem_insert, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact Projectivization.mem_joinLine_left _ _
    · exact Projectivization.mem_joinLine_right _ _
    · exact Q.subset_line₀₁ p hp
  · rw [points_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_union, Finset.mem_union] at hp
    rw [fundLinePts₀₁]
    rcases hp with rfl | rfl | rfl | (hp1 | hp2) | hp3
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact absurd hL (fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp1)
    · have hp1' : p = fundamentalPoint (F := F) 1 :=
        joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide) p
          hL (Q.subset_line₁₂ p hp2)
      exact absurd (hp1' ▸ hp2) (Q.not_mem_fund₁ 1)
    · have hp0' : p = fundamentalPoint (F := F) 0 :=
        joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide) p
          (Q.subset_line₂₀ p hp3) hL
      exact absurd (hp0' ▸ hp3) (Q.not_mem_fund₂ 0)

private lemma mem_fundLinePts₁₂_iff (p : Projectivization F (Fin 3 → F)) :
    p ∈ Q.fundLinePts₁₂ ↔
      p ∈ Q.points ∧ p ∈ Projectivization.joinLine
        (fundamentalPoint (F := F) 1) (fundamentalPoint (F := F) 2) := by
  classical
  refine ⟨fun hp ↦ ⟨Q.fundLinePts₁₂_subset_points hp, ?_⟩, fun ⟨hp, hL⟩ ↦ ?_⟩
  · rw [fundLinePts₁₂, Finset.mem_insert, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact Projectivization.mem_joinLine_left _ _
    · exact Projectivization.mem_joinLine_right _ _
    · exact Q.subset_line₁₂ p hp
  · rw [points_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_union, Finset.mem_union] at hp
    rw [fundLinePts₁₂]
    rcases hp with rfl | rfl | rfl | (hp1 | hp2) | hp3
    · exact absurd hL (fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have hp1' : p = fundamentalPoint (F := F) 1 :=
        joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide) p
          (Q.subset_line₀₁ p hp1) hL
      exact absurd (hp1' ▸ hp1) (Q.not_mem_fund₀ 1)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp2)
    · have hp2' : p = fundamentalPoint (F := F) 2 :=
        joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide) p
          hL (Q.subset_line₂₀ p hp3)
      exact absurd (hp2' ▸ hp3) (Q.not_mem_fund₂ 2)

private lemma mem_fundLinePts₂₀_iff (p : Projectivization F (Fin 3 → F)) :
    p ∈ Q.fundLinePts₂₀ ↔
      p ∈ Q.points ∧ p ∈ Projectivization.joinLine
        (fundamentalPoint (F := F) 2) (fundamentalPoint (F := F) 0) := by
  classical
  refine ⟨fun hp ↦ ⟨Q.fundLinePts₂₀_subset_points hp, ?_⟩, fun ⟨hp, hL⟩ ↦ ?_⟩
  · rw [fundLinePts₂₀, Finset.mem_insert, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact Projectivization.mem_joinLine_left _ _
    · exact Projectivization.mem_joinLine_right _ _
    · exact Q.subset_line₂₀ p hp
  · rw [points_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_union, Finset.mem_union] at hp
    rw [fundLinePts₂₀]
    rcases hp with rfl | rfl | rfl | (hp1 | hp2) | hp3
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact absurd hL (fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide))
    · exact Finset.mem_insert_self _ _
    · have hp0' : p = fundamentalPoint (F := F) 0 :=
        joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide) p
          hL (Q.subset_line₀₁ p hp1)
      exact absurd (hp0' ▸ hp1) (Q.not_mem_fund₀ 0)
    · have hp2' : p = fundamentalPoint (F := F) 2 :=
        joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide) p
          (Q.subset_line₁₂ p hp2) hL
      exact absurd (hp2' ▸ hp2) (Q.not_mem_fund₁ 2)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp3)

private lemma alphaCount_generatorMatrix_eq (I : Finset (Fin 3)) (s : ℕ)
    [DecidablePred fun S : Finset (Projectivization F (Fin 3 → F)) ↦
      ∀ i ∈ I, fundamentalPoint (F := F) i ∈
        Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))] :
    alphaCount Q.generatorMatrix I s =
      ((Q.points.powersetCard s).filter
        (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
          ∀ i ∈ I, fundamentalPoint (F := F) i ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))))).card := by
  classical
  rw [generatorMatrix_def, ← projAlphaCount_eq_alphaCount, projAlphaCount_def]
  let e := Fintype.equivFin Q.points
  refine Finset.card_bij (fun (T : Finset (Fin (3 * x + 3))) _ ↦ T.image Q.projSystem)
    ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard, isProjRecoveringSet_iff_mem_span] at hT
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun p hp ↦ ?_, (Finset.card_image_of_injective T Q.projSystem_injective).trans
      hT.1.2⟩, fun i hi ↦ ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact ((e.symm _).2)
    · rw [Finset.coe_image]
      exact hT.2 i hi
  · intro T₁ _ T₂ _ h
    exact Finset.image_injective Q.projSystem_injective h
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    let T : Finset (Fin (3 * x + 3)) :=
      S.attach.image (fun p ↦ Fin.cast (by rw [Fintype.card_coe, Q.card_points])
        (e ⟨p.1, hS.1.1 p.2⟩))
    have hTimg : T.image Q.projSystem = S := by
      ext p
      simp only [T, projSystem, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        dsimp [e]; simp [hq]
      · intro hp
        exact ⟨_, ⟨p, hp, rfl⟩, by dsimp [e]; simp⟩
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩,
      hTimg⟩
    · rw [← Finset.card_image_of_injective T Q.projSystem_injective, hTimg]
      exact hS.1.2
    · rw [isProjRecoveringSet_iff_mem_span, ← Finset.coe_image, hTimg]
      exact hS.2

private lemma choose_sub_alphaCount_generatorMatrix (I : Finset (Fin 3)) (s : ℕ)
    [DecidablePred fun S : Finset (Projectivization F (Fin 3 → F)) ↦
      ∀ i ∈ I, fundamentalPoint (F := F) i ∈
        Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))] :
    (3 * x + 3).choose s - alphaCount Q.generatorMatrix I s =
      ((Q.points.powersetCard s).filter
        (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
          ¬ ∀ i ∈ I, fundamentalPoint (F := F) i ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))))).card := by
  rw [alphaCount_generatorMatrix_eq]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Q.points.powersetCard s)
    (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
      ∀ i ∈ I, fundamentalPoint (F := F) i ∈
        Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))))
  rw [Finset.card_powersetCard, Q.card_points] at hsum
  exact (Nat.eq_sub_of_add_eq' hsum).symm

private lemma subset_fundLine_of_not_recovering_univ
    {S : Finset (Projectivization F (Fin 3 → F))} (hSQ : S ⊆ Q.points) (hS3 : 3 ≤ S.card)
    (hnot : ¬ ∀ i : Fin 3, fundamentalPoint (F := F) i ∈
      Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) :
    S ⊆ Q.fundLinePts₀₁ ∨ S ⊆ Q.fundLinePts₁₂ ∨ S ⊆ Q.fundLinePts₂₀ := by
  let W := Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))
  have hW_le3 : Module.finrank F W.submodule ≤ 3 :=
    (Submodule.finrank_le W.submodule).trans_eq (Module.finrank_fin_fun F)
  have hW_ne3 : Module.finrank F W.submodule ≠ 3 := by
    intro h3
    have hWtop : W = ⊤ := Projectivization.Subspace.submodule.injective (by
      rw [Projectivization.Subspace.submodule.map_top]
      exact Submodule.eq_top_of_finrank_eq (h3.trans (Module.finrank_fin_fun F).symm))
    apply hnot
    intro i
    change fundamentalPoint (F := F) i ∈ W
    rw [hWtop, ← SetLike.mem_coe, Projectivization.Subspace.coe_top]
    trivial
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have h2le : 2 ≤ Module.finrank F W.submodule := by
    rw [← Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq]
    exact Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone
      (Projectivization.joinLine_le_iff.mpr
        ⟨Projectivization.Subspace.subset_span _ hp, Projectivization.Subspace.subset_span _ hq⟩))
  have hW2 : Module.finrank F W.submodule = 2 := by omega
  by_contra hnone
  push Not at hnone
  have hne01 : W ≠ Projectivization.joinLine
      (fundamentalPoint (F := F) 0) (fundamentalPoint (F := F) 1) := by
    intro heq
    apply hnone.1
    intro r hr
    exact (Q.mem_fundLinePts₀₁_iff r).mpr
      ⟨hSQ hr, heq ▸ Projectivization.Subspace.subset_span _ hr⟩
  have hne12 : W ≠ Projectivization.joinLine
      (fundamentalPoint (F := F) 1) (fundamentalPoint (F := F) 2) := by
    intro heq
    apply hnone.2.1
    intro r hr
    exact (Q.mem_fundLinePts₁₂_iff r).mpr
      ⟨hSQ hr, heq ▸ Projectivization.Subspace.subset_span _ hr⟩
  have hne20 : W ≠ Projectivization.joinLine
      (fundamentalPoint (F := F) 2) (fundamentalPoint (F := F) 0) := by
    intro heq
    apply hnone.2.2
    intro r hr
    exact (Q.mem_fundLinePts₂₀_iff r).mpr
      ⟨hSQ hr, heq ▸ Projectivization.Subspace.subset_span _ hr⟩
  have hle2 := Q.secant_le_two W hW2 hne01 hne12 hne20 S
    (fun r hr ↦ ⟨(Q.mem_points r).mp (hSQ hr), Projectivization.Subspace.subset_span _ hr⟩)
  omega

private lemma disjoint_powersetCard_fundLinePts₀₁_₁₂ {s : ℕ} (hs : 3 ≤ s) :
    Disjoint (Q.fundLinePts₀₁.powersetCard s) (Q.fundLinePts₁₂.powersetCard s) := by
  rw [Finset.disjoint_left]
  intro S hS1 hS2
  rw [Finset.mem_powersetCard] at hS1 hS2
  have hsub : S ⊆ {fundamentalPoint (F := F) (k := 3) 1} := by
    intro p hp
    have hp1 := (Q.mem_fundLinePts₀₁_iff p).mp (hS1.1 hp)
    have hp2 := (Q.mem_fundLinePts₁₂_iff p).mp (hS2.1 hp)
    rw [Finset.mem_singleton]
    exact joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide) p hp1.2 hp2.2
  have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  omega

private lemma disjoint_powersetCard_fundLinePts₁₂_₂₀ {s : ℕ} (hs : 3 ≤ s) :
    Disjoint (Q.fundLinePts₁₂.powersetCard s) (Q.fundLinePts₂₀.powersetCard s) := by
  rw [Finset.disjoint_left]
  intro S hS1 hS2
  rw [Finset.mem_powersetCard] at hS1 hS2
  have hsub : S ⊆ {fundamentalPoint (F := F) (k := 3) 2} := by
    intro p hp
    have hp1 := (Q.mem_fundLinePts₁₂_iff p).mp (hS1.1 hp)
    have hp2 := (Q.mem_fundLinePts₂₀_iff p).mp (hS2.1 hp)
    rw [Finset.mem_singleton]
    exact joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide) p hp1.2 hp2.2
  have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  omega

private lemma disjoint_powersetCard_fundLinePts₂₀_₀₁ {s : ℕ} (hs : 3 ≤ s) :
    Disjoint (Q.fundLinePts₂₀.powersetCard s) (Q.fundLinePts₀₁.powersetCard s) := by
  rw [Finset.disjoint_left]
  intro S hS1 hS2
  rw [Finset.mem_powersetCard] at hS1 hS2
  have hsub : S ⊆ {fundamentalPoint (F := F) (k := 3) 0} := by
    intro p hp
    have hp1 := (Q.mem_fundLinePts₂₀_iff p).mp (hS1.1 hp)
    have hp2 := (Q.mem_fundLinePts₀₁_iff p).mp (hS2.1 hp)
    rw [Finset.mem_singleton]
    exact joinLine_fundamentalPoint_inter (by decide) (by decide) (by decide) p hp1.2 hp2.2
  have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  omega

end BalancedQuasiArc

section QuasiArcSpanHelper

private lemma span_fundLine_eq {F : Type*} [Field F] {a b : Fin 3} (hab : a ≠ b)
    {Lpts : Finset (Projectivization F (Fin 3 → F))}
    (hLpts : ∀ p ∈ Lpts, p ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b))
    {S : Finset (Projectivization F (Fin 3 → F))} (hSL : S ⊆ Lpts) (hS2 : 2 ≤ S.card) :
    Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))) =
      Projectivization.joinLine (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hle1 : Projectivization.joinLine p q ≤
      Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))) :=
    Projectivization.joinLine_le_iff.mpr
      ⟨Projectivization.Subspace.subset_span _ hp, Projectivization.Subspace.subset_span _ hq⟩
  have hle2 : Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))) ≤
      Projectivization.joinLine (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b) :=
    Projectivization.Subspace.span_le_subspace_iff.mpr (fun r hr ↦ hLpts r (hSL hr))
  have h2a : Module.finrank F (Projectivization.joinLine p q).submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq
  have h2b : Module.finrank F
      (Projectivization.joinLine
        (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b)).submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (fundamentalPoint_injective.ne hab)
  have hdim : Module.finrank F
      (Projectivization.Subspace.span
        (S : Set (Projectivization F (Fin 3 → F)))).submodule = 2 := by
    apply le_antisymm
    · rw [← h2b]
      exact Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hle2)
    · rw [← h2a]
      exact Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hle1)
  apply Projectivization.Subspace.submodule.injective
  exact Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle2)
    (hdim.trans h2b.symm)

end QuasiArcSpanHelper

section QuasiArcAlphaAndExpectation

private lemma choose_sub_alphaCount_univ_of_three_le
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : I.card = 3) {s : ℕ} (hs : 3 ≤ s) :
    (3 * x + 3).choose s - alphaCount Q.generatorMatrix I s = 3 * (x + 2).choose s := by
  classical
  have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simp [hI])
  subst hIuniv
  rw [Q.choose_sub_alphaCount_generatorMatrix]
  have hfilt : (Q.points.powersetCard s).filter
      (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
        ¬ ∀ i ∈ (Finset.univ : Finset (Fin 3)), fundamentalPoint (F := F) i ∈
          Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
      Q.fundLinePts₀₁.powersetCard s ∪
        (Q.fundLinePts₁₂.powersetCard s ∪ Q.fundLinePts₂₀.powersetCard s) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, forall_true_left,
      Finset.mem_union]
    constructor
    · rintro ⟨⟨hSQ, hScard⟩, hnot⟩
      rcases Q.subset_fundLine_of_not_recovering_univ hSQ (hScard ▸ hs) hnot with h | h | h
      · exact Or.inl ⟨h, hScard⟩
      · exact Or.inr (Or.inl ⟨h, hScard⟩)
      · exact Or.inr (Or.inr ⟨h, hScard⟩)
    · rintro (⟨hS, hScard⟩ | ⟨hS, hScard⟩ | ⟨hS, hScard⟩)
      · refine ⟨⟨hS.trans Q.fundLinePts₀₁_subset_points, hScard⟩, fun hall ↦ ?_⟩
        have hspan := span_fundLine_eq (by decide)
          (fun p hp ↦ (Q.mem_fundLinePts₀₁_iff p).mp hp |>.2) hS (by omega)
        have h2mem := hall 2
        rw [hspan] at h2mem
        exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h2mem
      · refine ⟨⟨hS.trans Q.fundLinePts₁₂_subset_points, hScard⟩, fun hall ↦ ?_⟩
        have hspan := span_fundLine_eq (by decide)
          (fun p hp ↦ (Q.mem_fundLinePts₁₂_iff p).mp hp |>.2) hS (by omega)
        have h0mem := hall 0
        rw [hspan] at h0mem
        exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h0mem
      · refine ⟨⟨hS.trans Q.fundLinePts₂₀_subset_points, hScard⟩, fun hall ↦ ?_⟩
        have hspan := span_fundLine_eq (by decide)
          (fun p hp ↦ (Q.mem_fundLinePts₂₀_iff p).mp hp |>.2) hS (by omega)
        have h1mem := hall 1
        rw [hspan] at h1mem
        exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h1mem
  rw [hfilt,
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
      ⟨Q.disjoint_powersetCard_fundLinePts₀₁_₁₂ hs,
        (Q.disjoint_powersetCard_fundLinePts₂₀_₀₁ hs).symm⟩),
    Finset.card_union_of_disjoint (Q.disjoint_powersetCard_fundLinePts₁₂_₂₀ hs),
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    Q.card_fundLinePts₀₁, Q.card_fundLinePts₁₂, Q.card_fundLinePts₂₀]
  ring

private lemma choose_sub_alphaCount_pair_of_three_le
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : I.card = 2) {s : ℕ} (hs : 3 ≤ s) :
    (3 * x + 3).choose s - alphaCount Q.generatorMatrix I s = 2 * (x + 2).choose s := by
  classical
  rw [Q.choose_sub_alphaCount_generatorMatrix]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hI
  have hcases : ({a, b} : Finset (Fin 3)) = {0, 1} ∨
      ({a, b} : Finset (Fin 3)) = {1, 2} ∨
      ({a, b} : Finset (Fin 3)) = {2, 0} := by
    have h012 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨
        (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) := by omega
    rcases h012 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl (Finset.pair_comm 1 0)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm 2 1))
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr (Finset.pair_comm 0 2))
  rcases hcases with hIeq | hIeq | hIeq <;> rw [hIeq]
  · have hfilt : (Q.points.powersetCard s).filter
        (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
          ¬ ∀ i ∈ ({0, 1} : Finset (Fin 3)), fundamentalPoint (F := F) i ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
        Q.fundLinePts₁₂.powersetCard s ∪ Q.fundLinePts₂₀.powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.mem_union]
      constructor
      · rintro ⟨⟨hSQ, hScard⟩, hnot⟩
        have hnot3 : ¬ ∀ i : Fin 3, fundamentalPoint (F := F) i ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))) :=
          fun h ↦ hnot ⟨h 0, h 1⟩
        rcases Q.subset_fundLine_of_not_recovering_univ hSQ (hScard ▸ hs) hnot3 with h | h | h
        · exfalso
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₀₁_iff p).mp hp |>.2) h (by omega)
          apply hnot
          rw [hspan]
          exact ⟨Projectivization.mem_joinLine_left _ _, Projectivization.mem_joinLine_right _ _⟩
        · exact Or.inl ⟨h, hScard⟩
        · exact Or.inr ⟨h, hScard⟩
      · rintro (⟨hS, hScard⟩ | ⟨hS, hScard⟩)
        · refine ⟨⟨hS.trans Q.fundLinePts₁₂_subset_points, hScard⟩, fun ⟨h0, _⟩ ↦ ?_⟩
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₁₂_iff p).mp hp |>.2) hS (by omega)
          rw [hspan] at h0
          exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h0
        · refine ⟨⟨hS.trans Q.fundLinePts₂₀_subset_points, hScard⟩, fun ⟨_, h1⟩ ↦ ?_⟩
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₂₀_iff p).mp hp |>.2) hS (by omega)
          rw [hspan] at h1
          exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h1
    rw [hfilt, Finset.card_union_of_disjoint (Q.disjoint_powersetCard_fundLinePts₁₂_₂₀ hs),
      Finset.card_powersetCard, Finset.card_powersetCard,
      Q.card_fundLinePts₁₂, Q.card_fundLinePts₂₀]
    ring
  · have hfilt : (Q.points.powersetCard s).filter
        (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
          ¬ ∀ i ∈ ({1, 2} : Finset (Fin 3)), fundamentalPoint (F := F) i ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
        Q.fundLinePts₂₀.powersetCard s ∪ Q.fundLinePts₀₁.powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.mem_union]
      constructor
      · rintro ⟨⟨hSQ, hScard⟩, hnot⟩
        have hnot3 : ¬ ∀ i : Fin 3, fundamentalPoint (F := F) i ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))) :=
          fun h ↦ hnot ⟨h 1, h 2⟩
        rcases Q.subset_fundLine_of_not_recovering_univ hSQ (hScard ▸ hs) hnot3 with h | h | h
        · exact Or.inr ⟨h, hScard⟩
        · exfalso
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₁₂_iff p).mp hp |>.2) h (by omega)
          apply hnot
          rw [hspan]
          exact ⟨Projectivization.mem_joinLine_left _ _, Projectivization.mem_joinLine_right _ _⟩
        · exact Or.inl ⟨h, hScard⟩
      · rintro (⟨hS, hScard⟩ | ⟨hS, hScard⟩)
        · refine ⟨⟨hS.trans Q.fundLinePts₂₀_subset_points, hScard⟩, fun ⟨h1, _⟩ ↦ ?_⟩
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₂₀_iff p).mp hp |>.2) hS (by omega)
          rw [hspan] at h1
          exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h1
        · refine ⟨⟨hS.trans Q.fundLinePts₀₁_subset_points, hScard⟩, fun ⟨_, h2⟩ ↦ ?_⟩
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₀₁_iff p).mp hp |>.2) hS (by omega)
          rw [hspan] at h2
          exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h2
    rw [hfilt, Finset.card_union_of_disjoint (Q.disjoint_powersetCard_fundLinePts₂₀_₀₁ hs),
      Finset.card_powersetCard, Finset.card_powersetCard,
      Q.card_fundLinePts₂₀, Q.card_fundLinePts₀₁]
    ring
  · have hfilt : (Q.points.powersetCard s).filter
        (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
          ¬ ∀ i ∈ ({2, 0} : Finset (Fin 3)), fundamentalPoint (F := F) i ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
        Q.fundLinePts₀₁.powersetCard s ∪ Q.fundLinePts₁₂.powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.mem_union]
      constructor
      · rintro ⟨⟨hSQ, hScard⟩, hnot⟩
        have hnot3 : ¬ ∀ i : Fin 3, fundamentalPoint (F := F) i ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))) :=
          fun h ↦ hnot ⟨h 2, h 0⟩
        rcases Q.subset_fundLine_of_not_recovering_univ hSQ (hScard ▸ hs) hnot3 with h | h | h
        · exact Or.inl ⟨h, hScard⟩
        · exact Or.inr ⟨h, hScard⟩
        · exfalso
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₂₀_iff p).mp hp |>.2) h (by omega)
          apply hnot
          rw [hspan]
          exact ⟨Projectivization.mem_joinLine_left _ _, Projectivization.mem_joinLine_right _ _⟩
      · rintro (⟨hS, hScard⟩ | ⟨hS, hScard⟩)
        · refine ⟨⟨hS.trans Q.fundLinePts₀₁_subset_points, hScard⟩, fun ⟨h2, _⟩ ↦ ?_⟩
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₀₁_iff p).mp hp |>.2) hS (by omega)
          rw [hspan] at h2
          exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h2
        · refine ⟨⟨hS.trans Q.fundLinePts₁₂_subset_points, hScard⟩, fun ⟨_, h0⟩ ↦ ?_⟩
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₁₂_iff p).mp hp |>.2) hS (by omega)
          rw [hspan] at h0
          exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h0
    rw [hfilt, Finset.card_union_of_disjoint (Q.disjoint_powersetCard_fundLinePts₀₁_₁₂ hs),
      Finset.card_powersetCard, Finset.card_powersetCard,
      Q.card_fundLinePts₀₁, Q.card_fundLinePts₁₂]
    ring

private lemma choose_sub_alphaCount_singleton_of_three_le
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) (i : Fin 3) {s : ℕ} (hs : 3 ≤ s) :
    (3 * x + 3).choose s - alphaCount Q.generatorMatrix {i} s = (x + 2).choose s := by
  classical
  rw [Q.choose_sub_alphaCount_generatorMatrix]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · have hfilt : (Q.points.powersetCard s).filter
        (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
          ¬ ∀ j ∈ ({0} : Finset (Fin 3)), fundamentalPoint (F := F) j ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
        Q.fundLinePts₁₂.powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton, forall_eq]
      constructor
      · rintro ⟨⟨hSQ, hScard⟩, hnot⟩
        have hnot3 : ¬ ∀ j : Fin 3, fundamentalPoint (F := F) j ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))) :=
          fun h ↦ hnot (h 0)
        rcases Q.subset_fundLine_of_not_recovering_univ hSQ (hScard ▸ hs) hnot3 with h | h | h
        · exfalso
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₀₁_iff p).mp hp |>.2) h (by omega)
          apply hnot
          rw [hspan]
          exact Projectivization.mem_joinLine_left _ _
        · exact ⟨h, hScard⟩
        · exfalso
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₂₀_iff p).mp hp |>.2) h (by omega)
          apply hnot
          rw [hspan]
          exact Projectivization.mem_joinLine_right _ _
      · rintro ⟨hS, hScard⟩
        refine ⟨⟨hS.trans Q.fundLinePts₁₂_subset_points, hScard⟩, fun h0 ↦ ?_⟩
        have hspan := span_fundLine_eq (by decide)
          (fun p hp ↦ (Q.mem_fundLinePts₁₂_iff p).mp hp |>.2) hS (by omega)
        rw [hspan] at h0
        exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h0
    rw [hfilt, Finset.card_powersetCard, Q.card_fundLinePts₁₂]
  · have hfilt : (Q.points.powersetCard s).filter
        (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
          ¬ ∀ j ∈ ({1} : Finset (Fin 3)), fundamentalPoint (F := F) j ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
        Q.fundLinePts₂₀.powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton, forall_eq]
      constructor
      · rintro ⟨⟨hSQ, hScard⟩, hnot⟩
        have hnot3 : ¬ ∀ j : Fin 3, fundamentalPoint (F := F) j ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))) :=
          fun h ↦ hnot (h 1)
        rcases Q.subset_fundLine_of_not_recovering_univ hSQ (hScard ▸ hs) hnot3 with h | h | h
        · exfalso
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₀₁_iff p).mp hp |>.2) h (by omega)
          apply hnot
          rw [hspan]
          exact Projectivization.mem_joinLine_right _ _
        · exfalso
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₁₂_iff p).mp hp |>.2) h (by omega)
          apply hnot
          rw [hspan]
          exact Projectivization.mem_joinLine_left _ _
        · exact ⟨h, hScard⟩
      · rintro ⟨hS, hScard⟩
        refine ⟨⟨hS.trans Q.fundLinePts₂₀_subset_points, hScard⟩, fun h1 ↦ ?_⟩
        have hspan := span_fundLine_eq (by decide)
          (fun p hp ↦ (Q.mem_fundLinePts₂₀_iff p).mp hp |>.2) hS (by omega)
        rw [hspan] at h1
        exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h1
    rw [hfilt, Finset.card_powersetCard, Q.card_fundLinePts₂₀]
  · have hfilt : (Q.points.powersetCard s).filter
        (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
          ¬ ∀ j ∈ ({2} : Finset (Fin 3)), fundamentalPoint (F := F) j ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
        Q.fundLinePts₀₁.powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton, forall_eq]
      constructor
      · rintro ⟨⟨hSQ, hScard⟩, hnot⟩
        have hnot3 : ¬ ∀ j : Fin 3, fundamentalPoint (F := F) j ∈
            Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))) :=
          fun h ↦ hnot (h 2)
        rcases Q.subset_fundLine_of_not_recovering_univ hSQ (hScard ▸ hs) hnot3 with h | h | h
        · exact ⟨h, hScard⟩
        · exfalso
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₁₂_iff p).mp hp |>.2) h (by omega)
          apply hnot
          rw [hspan]
          exact Projectivization.mem_joinLine_right _ _
        · exfalso
          have hspan := span_fundLine_eq (by decide)
            (fun p hp ↦ (Q.mem_fundLinePts₂₀_iff p).mp hp |>.2) h (by omega)
          apply hnot
          rw [hspan]
          exact Projectivization.mem_joinLine_left _ _
      · rintro ⟨hS, hScard⟩
        refine ⟨⟨hS.trans Q.fundLinePts₀₁_subset_points, hScard⟩, fun h2 ↦ ?_⟩
        have hspan := span_fundLine_eq (by decide)
          (fun p hp ↦ (Q.mem_fundLinePts₀₁_iff p).mp hp |>.2) hS (by omega)
        rw [hspan] at h2
        exact fundamentalPoint_notMem_joinLine (by decide) (by decide) (by decide) h2
    rw [hfilt, Finset.card_powersetCard, Q.card_fundLinePts₀₁]

private lemma mem_span_singleton_proj_iff {F : Type*} [Field F]
    (p q : Projectivization F (Fin 3 → F)) :
    q ∈ Projectivization.Subspace.span ({p} : Set (Projectivization F (Fin 3 → F))) ↔ q = p := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ Projectivization.Subspace.subset_span _ rfl⟩
  have hle : Projectivization.Subspace.span ({q} : Set (Projectivization F (Fin 3 → F))) ≤
      Projectivization.Subspace.span ({p} : Set (Projectivization F (Fin 3 → F))) :=
    Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hq)
  have hsub : q.submodule ≤ p.submodule := by
    rw [← Projectivization.Subspace.submodule_span_singleton q,
      ← Projectivization.Subspace.submodule_span_singleton p]
    exact Projectivization.Subspace.submodule.monotone hle
  exact Projectivization.submodule_injective
    (Submodule.eq_of_le_of_finrank_eq hsub (q.finrank_submodule.trans p.finrank_submodule.symm))

private lemma alphaCount_quasiArc_one_singleton
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) (i : Fin 3) :
    alphaCount Q.generatorMatrix {i} 1 = 1 := by
  classical
  rw [Q.alphaCount_generatorMatrix_eq]
  have hfilt : (Q.points.powersetCard 1).filter
      (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
        ∀ j ∈ ({i} : Finset (Fin 3)), fundamentalPoint (F := F) j ∈
          Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
      ({({fundamentalPoint (F := F) (k := 3) i} : Finset (Projectivization F (Fin 3 → F)))} :
        Finset (Finset (Projectivization F (Fin 3 → F)))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨⟨_, hScard⟩, hi⟩
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hScard
      rw [Finset.coe_singleton, mem_span_singleton_proj_iff] at hi
      rw [hi]
    · rintro rfl
      refine ⟨⟨Finset.singleton_subset_iff.mpr ?_, Finset.card_singleton _⟩,
        by rw [Finset.coe_singleton, mem_span_singleton_proj_iff]⟩
      rw [Q.mem_points]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  rw [hfilt, Finset.card_singleton]

private lemma alphaCount_quasiArc_one_of_two_le
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : 2 ≤ I.card) :
    alphaCount Q.generatorMatrix I 1 = 0 := by
  classical
  rw [Q.alphaCount_generatorMatrix_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hall
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hpa := (mem_span_singleton_proj_iff p (fundamentalPoint (F := F) a)).mp
    (by simpa using hall a ha)
  have hpb := (mem_span_singleton_proj_iff p (fundamentalPoint (F := F) b)).mp
    (by simpa using hall b hb)
  exact hab (fundamentalPoint_injective (hpa.trans hpb.symm))

private lemma alphaCount_quasiArc_two_univ
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : I.card = 3) :
    alphaCount Q.generatorMatrix I 2 = 0 := by
  classical
  have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simp [hI])
  subst hIuniv
  rw [Q.alphaCount_generatorMatrix_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hall
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
  have hspan : Projectivization.Subspace.span
      (({p, q} : Finset (Projectivization F (Fin 3 → F))) :
        Set (Projectivization F (Fin 3 → F))) = Projectivization.joinLine p q := by
    rw [Finset.coe_insert, Finset.coe_singleton, Projectivization.joinLine_def]
  have htop : (⊤ : Projectivization.Subspace F (Fin 3 → F)) ≤ Projectivization.joinLine p q := by
    rw [← hspan, ← span_range_fundamentalPoint_eq_top F,
      Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨m, rfl⟩
    exact hall m (Finset.mem_univ m)
  have h3le2 : Module.finrank F (Fin 3 → F) ≤ 2 := by
    rw [← Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq,
      ← finrank_top F (Fin 3 → F)]
    have hsub := Projectivization.Subspace.submodule.monotone htop
    rw [Projectivization.Subspace.submodule.map_top] at hsub
    exact Submodule.finrank_mono hsub
  rw [Module.finrank_fin_fun] at h3le2
  omega

private lemma filter_powersetCard_two_pair_eq
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {a b : Fin 3} (hab : a ≠ b)
    (Lpts : Finset (Projectivization F (Fin 3 → F)))
    (hLmem : ∀ p, p ∈ Lpts ↔ p ∈ Q.points ∧
      p ∈ Projectivization.joinLine (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b))
    [DecidablePred fun S : Finset (Projectivization F (Fin 3 → F)) ↦
      ∀ i ∈ ({a, b} : Finset (Fin 3)), fundamentalPoint (F := F) i ∈
        Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))] :
    ((Q.points.powersetCard 2).filter
      (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
        ∀ i ∈ ({a, b} : Finset (Fin 3)), fundamentalPoint (F := F) i ∈
          Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F))))).card =
      (x + 2).choose 2 := by
  have hLcard : Lpts.card = x + 2 := by
    have hab' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨
        (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) := by omega
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have heq : Lpts = Q.fundLinePts₀₁ := by ext p; rw [hLmem p, Q.mem_fundLinePts₀₁_iff p]
      rw [heq, Q.card_fundLinePts₀₁]
    · have heq : Lpts = Q.fundLinePts₀₁ := by
        ext p; rw [hLmem p, Q.mem_fundLinePts₀₁_iff p, Projectivization.joinLine_comm]
      rw [heq, Q.card_fundLinePts₀₁]
    · have heq : Lpts = Q.fundLinePts₁₂ := by ext p; rw [hLmem p, Q.mem_fundLinePts₁₂_iff p]
      rw [heq, Q.card_fundLinePts₁₂]
    · have heq : Lpts = Q.fundLinePts₁₂ := by
        ext p; rw [hLmem p, Q.mem_fundLinePts₁₂_iff p, Projectivization.joinLine_comm]
      rw [heq, Q.card_fundLinePts₁₂]
    · have heq : Lpts = Q.fundLinePts₂₀ := by ext p; rw [hLmem p, Q.mem_fundLinePts₂₀_iff p]
      rw [heq, Q.card_fundLinePts₂₀]
    · have heq : Lpts = Q.fundLinePts₂₀ := by
        ext p; rw [hLmem p, Q.mem_fundLinePts₂₀_iff p, Projectivization.joinLine_comm]
      rw [heq, Q.card_fundLinePts₂₀]
  have hset : (Q.points.powersetCard 2).filter
      (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
        ∀ i ∈ ({a, b} : Finset (Fin 3)), fundamentalPoint (F := F) i ∈
          Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
      Lpts.powersetCard 2 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · classical
      rintro ⟨⟨hSQ, hScard⟩, haS, hbS⟩
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hScard
      have hspan : Projectivization.Subspace.span
          (({p, q} : Finset (Projectivization F (Fin 3 → F))) :
            Set (Projectivization F (Fin 3 → F))) = Projectivization.joinLine p q := by
        rw [Finset.coe_insert, Finset.coe_singleton, Projectivization.joinLine_def]
      rw [hspan] at haS hbS
      have hle : Projectivization.joinLine
          (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b) ≤
          Projectivization.joinLine p q :=
        Projectivization.joinLine_le_iff.mpr ⟨haS, hbS⟩
      have heq : Projectivization.joinLine p q =
          Projectivization.joinLine
            (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b) := by
        apply Projectivization.Subspace.submodule.injective
        exact (Submodule.eq_of_le_of_finrank_eq
          (Projectivization.Subspace.submodule.monotone hle)
          ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
            (fundamentalPoint_injective.ne hab)).trans
            (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq).symm)).symm
      refine ⟨fun r hr ↦ (hLmem r).mpr ⟨hSQ hr, ?_⟩, hScard⟩
      rw [← heq]
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Projectivization.mem_joinLine_left _ _
      · rw [Finset.mem_singleton.mp hr']; exact Projectivization.mem_joinLine_right _ _
    · rintro ⟨hSL, hScard⟩
      have hspan := span_fundLine_eq hab (fun p hp ↦ ((hLmem p).mp hp).2) hSL (by omega)
      refine ⟨⟨fun r hr ↦ ((hLmem r).mp (hSL hr)).1, hScard⟩, ?_⟩
      rw [hspan]
      exact ⟨Projectivization.mem_joinLine_left _ _, Projectivization.mem_joinLine_right _ _⟩
  rw [hset, Finset.card_powersetCard, hLcard]

private lemma alphaCount_quasiArc_two_pair
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : I.card = 2) :
    alphaCount Q.generatorMatrix I 2 = (x + 2).choose 2 := by
  classical
  rw [Q.alphaCount_generatorMatrix_eq]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hI
  exact filter_powersetCard_two_pair_eq Q hab
    (Q.points.filter (fun p ↦ p ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) a) (fundamentalPoint (F := F) b)))
    (fun p ↦ by rw [Finset.mem_filter])

private lemma alphaCount_quasiArc_two_singleton_aux
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {i j k : Fin 3}
    (hcyc : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1))
    (P₁ P₂ : Finset (Projectivization F (Fin 3 → F)))
    (hP₁ : ∀ p, p ∈ P₁ ↔ p ∈ Q.points ∧
      p ∈ Projectivization.joinLine (fundamentalPoint (F := F) i) (fundamentalPoint (F := F) j))
    (hP₂ : ∀ p, p ∈ P₂ ↔ p ∈ Q.points ∧
      p ∈ Projectivization.joinLine (fundamentalPoint (F := F) k) (fundamentalPoint (F := F) i))
    (hP₁_card : P₁.card = x + 2) (hP₂_card : P₂.card = x + 2) :
    alphaCount Q.generatorMatrix {i} 2 = 2 * (x + 2).choose 2 + x := by
  classical
  have hij : i ≠ j := by
    rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have hjk : j ≠ k := by
    rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have hik : i ≠ k := by
    rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  rw [Q.alphaCount_generatorMatrix_eq]
  let Ei := fundamentalPoint (F := F) (k := 3) i
  let A : Finset (Finset (Projectivization F (Fin 3 → F))) :=
    (Q.points.erase Ei).image (fun r ↦ insert Ei {r})
  let B : Finset (Finset (Projectivization F (Fin 3 → F))) :=
    (P₁.erase Ei).powersetCard 2
  let C : Finset (Finset (Projectivization F (Fin 3 → F))) :=
    (P₂.erase Ei).powersetCard 2
  have hEiQ : Ei ∈ Q.points := by
    rw [Q.points_def]
    rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hEiP₁ : Ei ∈ P₁ := (hP₁ Ei).mpr ⟨hEiQ, Projectivization.mem_joinLine_left _ _⟩
  have hEiP₂ : Ei ∈ P₂ := (hP₂ Ei).mpr ⟨hEiQ, Projectivization.mem_joinLine_right _ _⟩
  have hfilt : (Q.points.powersetCard 2).filter
      (fun S : Finset (Projectivization F (Fin 3 → F)) ↦
        ∀ u ∈ ({i} : Finset (Fin 3)), fundamentalPoint (F := F) u ∈
          Projectivization.Subspace.span (S : Set (Projectivization F (Fin 3 → F)))) =
      A ∪ (B ∪ C) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton, forall_eq,
      Finset.mem_union]
    constructor
    · rintro ⟨⟨hSQ, hScard⟩, hEiS⟩
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hScard
      by_cases hpE : p = Ei
      · refine Or.inl (Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr
          ⟨fun h ↦ hpq (hpE.trans h.symm),
            hSQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
          by rw [hpE]⟩)
      · by_cases hqE : q = Ei
        · refine Or.inl (Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr
            ⟨hpE, hSQ (Finset.mem_insert_self _ _)⟩, by rw [hqE, Finset.pair_comm]⟩)
        · refine Or.inr ?_
          have hspan_pq : Projectivization.Subspace.span
              (({p, q} : Finset (Projectivization F (Fin 3 → F))) :
                Set (Projectivization F (Fin 3 → F))) = Projectivization.joinLine p q := by
            rw [Finset.coe_insert, Finset.coe_singleton, Projectivization.joinLine_def]
          rw [hspan_pq] at hEiS
          have hTcard :
              (insert Ei ({p, q} : Finset (Projectivization F (Fin 3 → F)))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨Ne.symm hpE, Ne.symm hqE⟩), Finset.card_pair hpq]
          have hline_cases :
              Projectivization.joinLine p q = Projectivization.joinLine
                (fundamentalPoint (F := F) 0) (fundamentalPoint (F := F) 1) ∨
              Projectivization.joinLine p q = Projectivization.joinLine
                (fundamentalPoint (F := F) 1) (fundamentalPoint (F := F) 2) ∨
              Projectivization.joinLine p q = Projectivization.joinLine
                (fundamentalPoint (F := F) 2) (fundamentalPoint (F := F) 0) := by
            by_contra hno
            push Not at hno
            have hle2 := Q.secant_le_two (Projectivization.joinLine p q)
              (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq)
              hno.1 hno.2.1 hno.2.2
              (insert Ei ({p, q} : Finset (Projectivization F (Fin 3 → F))))
              (fun r hr ↦ by
                rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl
                · exact ⟨(Q.mem_points _).mp hEiQ, hEiS⟩
                · exact ⟨(Q.mem_points _).mp (hSQ (Finset.mem_insert_self _ _)),
                    Projectivization.mem_joinLine_left _ _⟩
                · exact ⟨(Q.mem_points _).mp
                    (hSQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                    Projectivization.mem_joinLine_right _ _⟩)
            omega
          have hL_not_jk : Projectivization.joinLine p q ≠ Projectivization.joinLine
              (fundamentalPoint (F := F) j) (fundamentalPoint (F := F) k) := by
            intro heq
            rw [heq] at hEiS
            exact fundamentalPoint_notMem_joinLine hjk hik.symm hij.symm hEiS
          have hL_ij_or_ki :
              Projectivization.joinLine p q = Projectivization.joinLine
                (fundamentalPoint (F := F) i) (fundamentalPoint (F := F) j) ∨
              Projectivization.joinLine p q = Projectivization.joinLine
                (fundamentalPoint (F := F) k) (fundamentalPoint (F := F) i) := by
            rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · rcases hline_cases with h | h | h
              · exact Or.inl h
              · exact absurd h hL_not_jk
              · exact Or.inr h
            · rcases hline_cases with h | h | h
              · exact Or.inr h
              · exact Or.inl h
              · exact absurd h hL_not_jk
            · rcases hline_cases with h | h | h
              · exact absurd h hL_not_jk
              · exact Or.inr h
              · exact Or.inl h
          rcases hL_ij_or_ki with hLij | hLki
          · refine Or.inl (Finset.mem_powersetCard.mpr ⟨fun r hr ↦ ?_, hScard⟩)
            rw [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hrp | hrq
            · rw [hrp]
              exact Finset.mem_erase.mpr ⟨hpE, (hP₁ p).mpr ⟨hSQ (Finset.mem_insert_self _ _),
                hLij ▸ Projectivization.mem_joinLine_left _ _⟩⟩
            · rw [hrq]
              exact Finset.mem_erase.mpr ⟨hqE, (hP₁ q).mpr
                ⟨hSQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                  hLij ▸ Projectivization.mem_joinLine_right _ _⟩⟩
          · refine Or.inr (Finset.mem_powersetCard.mpr ⟨fun r hr ↦ ?_, hScard⟩)
            rw [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hrp | hrq
            · rw [hrp]
              exact Finset.mem_erase.mpr ⟨hpE, (hP₂ p).mpr ⟨hSQ (Finset.mem_insert_self _ _),
                hLki ▸ Projectivization.mem_joinLine_left _ _⟩⟩
            · rw [hrq]
              exact Finset.mem_erase.mpr ⟨hqE, (hP₂ q).mpr
                ⟨hSQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                  hLki ▸ Projectivization.mem_joinLine_right _ _⟩⟩
    · rintro (hSA | hSB | hSC)
      · rcases Finset.mem_image.mp hSA with ⟨r, hr, rfl⟩
        have hrE : r ≠ Ei := (Finset.mem_erase.mp hr).1
        refine ⟨⟨fun u hu ↦ ?_, Finset.card_pair hrE.symm⟩,
          Projectivization.Subspace.subset_span _ (Finset.mem_insert_self _ _)⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hEiQ
        · exact (Finset.mem_erase.mp hr).2
      · rw [Finset.mem_powersetCard] at hSB
        have hSP₁ : S ⊆ P₁ := hSB.1.trans (Finset.erase_subset _ _)
        have hspan := span_fundLine_eq hij (fun p hp ↦ ((hP₁ p).mp hp).2) hSP₁ (by omega)
        refine ⟨⟨fun r hr ↦ ((hP₁ r).mp (hSP₁ hr)).1, hSB.2⟩, ?_⟩
        rw [hspan]
        exact Projectivization.mem_joinLine_left _ _
      · rw [Finset.mem_powersetCard] at hSC
        have hSP₂ : S ⊆ P₂ := hSC.1.trans (Finset.erase_subset _ _)
        have hspan := span_fundLine_eq hik.symm (fun p hp ↦ ((hP₂ p).mp hp).2) hSP₂ (by omega)
        refine ⟨⟨fun r hr ↦ ((hP₂ r).mp (hSP₂ hr)).1, hSC.2⟩, ?_⟩
        rw [hspan]
        exact Projectivization.mem_joinLine_right _ _
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    rcases Finset.mem_image.mp hSA with ⟨r, _, rfl⟩
    exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSB).1
      (Finset.mem_insert_self _ _))).1 rfl
  have hdAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro S hSA hSC
    rcases Finset.mem_image.mp hSA with ⟨r, _, rfl⟩
    exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSC).1
      (Finset.mem_insert_self _ _))).1 rfl
  have hdBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro S hSB hSC
    rw [Finset.mem_powersetCard] at hSB hSC
    obtain ⟨p, hpS, q, hqS, _⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hp1 := hSB.1 hpS
    have hp2 := hSC.1 hpS
    have hpE : p ≠ Ei := (Finset.mem_erase.mp hp1).1
    have hp_eq : p = Ei := joinLine_fundamentalPoint_inter hik.symm hij hjk.symm p
      ((hP₂ p).mp (Finset.mem_erase.mp hp2).2).2
      ((hP₁ p).mp (Finset.mem_erase.mp hp1).2).2
    exact hpE hp_eq
  have hAcard : A.card = 3 * x + 2 := by
    rw [Finset.card_image_of_injOn (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_),
      Finset.card_erase_of_mem hEiQ, Q.card_points]
    · omega
    · have hr₁E : r₁ ≠ Ei := (Finset.mem_erase.mp hr₁).1
      have hmem : r₁ ∈ insert Ei ({r₂} : Finset (Projectivization F (Fin 3 → F))) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hr₁E
  have hBcard : B.card = (x + 1).choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hEiP₁, hP₁_card]
    congr 1
  have hCcard : C.card = (x + 1).choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hEiP₂, hP₂_card]
    congr 1
  have hch : (x + 2).choose 2 = (x + 1).choose 2 + (x + 1) := by
    have h2 : x + 2 = (x + 1) + 1 := rfl
    rw [h2, Nat.choose_succ_succ, Nat.choose_one_right]
    ring
  rw [hfilt, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdAB, hdAC⟩),
    Finset.card_union_of_disjoint hdBC, hAcard, hBcard, hCcard, hch]
  ring

private lemma alphaCount_quasiArc_two_singleton
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) (i : Fin 3) :
    alphaCount Q.generatorMatrix {i} 2 = 2 * (x + 2).choose 2 + x := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact alphaCount_quasiArc_two_singleton_aux Q (Or.inl ⟨rfl, rfl, rfl⟩)
      Q.fundLinePts₀₁ Q.fundLinePts₂₀
      Q.mem_fundLinePts₀₁_iff Q.mem_fundLinePts₂₀_iff
      Q.card_fundLinePts₀₁ Q.card_fundLinePts₂₀
  · exact alphaCount_quasiArc_two_singleton_aux Q (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      Q.fundLinePts₁₂ Q.fundLinePts₀₁
      Q.mem_fundLinePts₁₂_iff Q.mem_fundLinePts₀₁_iff
      Q.card_fundLinePts₁₂ Q.card_fundLinePts₀₁
  · exact alphaCount_quasiArc_two_singleton_aux Q (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      Q.fundLinePts₂₀ Q.fundLinePts₁₂
      Q.mem_fundLinePts₂₀_iff Q.mem_fundLinePts₁₂_iff
      Q.card_fundLinePts₂₀ Q.card_fundLinePts₁₂

/-- Recovering subset count `α_I(s)` for a balanced quasi-arc when `|I| = 1`. -/
theorem alphaCount_quasiArc_singleton
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) (i : Fin 3) {s : ℕ} (hs1 : 1 ≤ s) :
    alphaCount Q.generatorMatrix {i} s =
      if s = 1 then 1
      else if s = 2 then 2 * (x + 2).choose 2 + x
      else (3 * x + 3).choose s - (x + 2).choose s := by
  classical
  split_ifs with hs1' hs2'
  · subst hs1'; exact alphaCount_quasiArc_one_singleton Q i
  · subst hs2'; exact alphaCount_quasiArc_two_singleton Q i
  · have hs3 : 3 ≤ s := by omega
    have hsub := choose_sub_alphaCount_singleton_of_three_le Q i hs3
    have hle : alphaCount Q.generatorMatrix {i} s ≤ (3 * x + 3).choose s := by
      simpa [Q.card_points] using alphaCount_le_choose Q.generatorMatrix {i} s
    omega

/-- Recovering subset count `α_I(s)` for a balanced quasi-arc when `|I| = 2`. -/
theorem alphaCount_quasiArc_pair
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : I.card = 2) {s : ℕ} (hs1 : 1 ≤ s) :
    alphaCount Q.generatorMatrix I s =
      if s = 1 then 0
      else if s = 2 then (x + 2).choose 2
      else (3 * x + 3).choose s - 2 * (x + 2).choose s := by
  classical
  split_ifs with hs1' hs2'
  · subst hs1'; exact alphaCount_quasiArc_one_of_two_le Q (by omega : 2 ≤ I.card)
  · subst hs2'; exact alphaCount_quasiArc_two_pair Q hI
  · have hs3 : 3 ≤ s := by omega
    have hsub := choose_sub_alphaCount_pair_of_three_le Q hI hs3
    have hle : alphaCount Q.generatorMatrix I s ≤ (3 * x + 3).choose s := by
      simpa [Q.card_points] using alphaCount_le_choose Q.generatorMatrix I s
    omega

/-- Recovering subset count `α_I(s)` for a balanced quasi-arc when `|I| = 3`. -/
theorem alphaCount_quasiArc_univ
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : I.card = 3) {s : ℕ} (hs1 : 1 ≤ s) :
    alphaCount Q.generatorMatrix I s =
      if s ≤ 2 then 0
      else (3 * x + 3).choose s - 3 * (x + 2).choose s := by
  classical
  split_ifs with hs2'
  · have hs12 : s = 1 ∨ s = 2 := by omega
    rcases hs12 with rfl | rfl
    · exact alphaCount_quasiArc_one_of_two_le Q (by omega : 2 ≤ I.card)
    · exact alphaCount_quasiArc_two_univ Q hI
  · have hs3 : 3 ≤ s := by omega
    have hsub := choose_sub_alphaCount_univ_of_three_le Q hI hs3
    have hle : alphaCount Q.generatorMatrix I s ≤ (3 * x + 3).choose s := by
      simpa [Q.card_points] using alphaCount_le_choose Q.generatorMatrix I s
    omega

/-- Closed expected recovery time formula `E_m^{QA}(x)` for a balanced quasi-arc of weight `x`
and `|I| = m ∈ {1, 2, 3}`. -/
noncomputable def quasiArcExpectedValue (m x : ℕ) : ℝ :=
  let tail : ℝ := ∑ s ∈ Finset.Ico 3 (x + 3),
    ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)
  if m = 1 then
    3 + 2 / ((3 * x + 1 : ℕ) : ℝ) -
      ((2 * (x + 2) * (x + 1) + 2 * x : ℕ) : ℝ) /
        (((3 * x + 2 : ℕ) : ℝ) * ((3 * x + 1 : ℕ) : ℝ)) + tail
  else if m = 2 then
    3 + 2 / ((3 * x + 1 : ℕ) : ℝ) + 1 / ((3 * x + 2 : ℕ) : ℝ) -
      (((x + 2) * (x + 1) : ℕ) : ℝ) /
        (((3 * x + 2 : ℕ) : ℝ) * ((3 * x + 1 : ℕ) : ℝ)) + 2 * tail
  else
    3 + 2 / ((3 * x + 1 : ℕ) : ℝ) + 1 / ((3 * x + 2 : ℕ) : ℝ) + 3 * tail

/-- Definitional unfolding of `quasiArcExpectedValue`. -/
theorem quasiArcExpectedValue_def (m x : ℕ) :
    quasiArcExpectedValue m x =
      let tail : ℝ := ∑ s ∈ Finset.Ico 3 (x + 3),
        ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)
      if m = 1 then
        3 + 2 / ((3 * x + 1 : ℕ) : ℝ) -
          ((2 * (x + 2) * (x + 1) + 2 * x : ℕ) : ℝ) /
            (((3 * x + 2 : ℕ) : ℝ) * ((3 * x + 1 : ℕ) : ℝ)) + tail
      else if m = 2 then
        3 + 2 / ((3 * x + 1 : ℕ) : ℝ) + 1 / ((3 * x + 2 : ℕ) : ℝ) -
          (((x + 2) * (x + 1) : ℕ) : ℝ) /
            (((3 * x + 2 : ℕ) : ℝ) * ((3 * x + 1 : ℕ) : ℝ)) + 2 * tail
      else
        3 + 2 / ((3 * x + 1 : ℕ) : ℝ) + 1 / ((3 * x + 2 : ℕ) : ℝ) + 3 * tail := rfl

end QuasiArcAlphaAndExpectation

end DimensionThree

end Papers.arxiv_2608_20152
