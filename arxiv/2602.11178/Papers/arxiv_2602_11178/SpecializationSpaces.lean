module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Maxton, "Normal Spaces via Urysohn's
   Lemma as a Lifting Property", arXiv:2602.11178, https://arxiv.org/abs/2602.11178. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Topology.Category.TopCat.ULift
public import Mathlib.Topology.Separation.Regular

import Mathlib.Tactic.DeriveFintype

/-!
# Lifting from the Initial Space and Finite Specialization Spaces

This module establishes the foundational categorical and finite-space infrastructure used in the
lifting-property characterization of topological separation axioms:

1. **Initial-object lifting in `TopCat`**: equivalences reducing
   `HasLiftingProperty (initial.to X) p` to factorization of every continuous map `X → B` through
   `p : E → B`, including universe-lifted targets via `TopCat.uliftFunctor`.
2. **Specialization-preorder example**: the five-point spaces `τ` (`TauVertex`) and `τ†`
   (`TauDualVertex`) together with the monotone continuous map `tauToTauDual : C(τ, τ†)` having
   empty fibers over `L†` and `R†`.
3. **Three-point base spaces**: the three-point space `S₃` (`ThreePointBase`) classifying pairs of
   disjoint closed sets via `continuousToThreePointBaseEquiv`, together with a proof that `S₃` is
   not normal, and the reversed three-point space `ThreePointReversed` classifying pairs of
   disjoint open sets.

## Main declarations

- `Papers.arxiv_2602_11178.hasLiftingProperty_initial_to_iff`
- `Papers.arxiv_2602_11178.hasLiftingProperty_initial_to_of_iff`
- `Papers.arxiv_2602_11178.hasLiftingProperty_initial_to_uliftFunctor_iff`
- `Papers.arxiv_2602_11178.TauVertex`, `Papers.arxiv_2602_11178.TauDualVertex`,
  `Papers.arxiv_2602_11178.tauToTauDual`
- `Papers.arxiv_2602_11178.ThreePointBase`,
  `Papers.arxiv_2602_11178.continuousToThreePointBaseEquiv`,
  `Papers.arxiv_2602_11178.not_normalSpace_threePointBase`
- `Papers.arxiv_2602_11178.ThreePointReversed`,
  `Papers.arxiv_2602_11178.continuousToThreePointReversedEquiv`
-/

public section

namespace Papers.arxiv_2602_11178

open CategoryTheory CategoryTheory.Limits Set Topology

universe u

private lemma specializes_iff_of_open_basis {α : Type*} [TopologicalSpace α] {x y : α}
    (nbhd : α → Set α) (R : α → α → Prop)
    (hopen : ∀ b, IsOpen (nbhd b)) (hmem : ∀ b, b ∈ nbhd b)
    (hnbhd : ∀ a b, a ∈ nbhd b → R a b)
    (hspec : ∀ a b U, R a b → IsOpen U → b ∈ U → a ∈ U) :
    x ⤳ y ↔ R x y := by
  rw [specializes_iff_forall_open]
  exact ⟨fun h ↦ hnbhd x y (h (nbhd y) (hopen y) (hmem y)), fun h U hU hy ↦ hspec x y U h hU hy⟩

section InitialLifting

/-- A morphism `p : E ⟶ B` in `TopCat.{u}` has the right lifting property against `initial.to X`
if and only if every morphism `χ : X ⟶ B` factors through `p`. -/
theorem hasLiftingProperty_initial_to_iff {X : TopCat.{u}} {E B : TopCat.{u}} (p : E ⟶ B) :
    HasLiftingProperty (CategoryTheory.Limits.initial.to X) p ↔
      ∀ χ : X ⟶ B, ∃ l : X ⟶ E, l ≫ p = χ := by
  refine ⟨fun _ χ ↦ ?_, fun h ↦ ⟨fun {f} {g} sq ↦ ?_⟩⟩
  · have sq : CommSq (initial.to E) (initial.to X) p χ := ⟨initial.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  · obtain ⟨l, hl⟩ := h g
    exact ⟨⟨{ l := l, fac_left := initial.hom_ext _ _, fac_right := hl }⟩⟩

/-- Lifting `initial.to (TopCat.of X)` against `TopCat.ofHom p` for a continuous map `p : C(E, B)`
in the same universe `u` is equivalent to factoring every `χ : C(X, B)` through `p`. -/
theorem hasLiftingProperty_initial_to_of_iff {X : Type u} [TopologicalSpace X]
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) :
    HasLiftingProperty (CategoryTheory.Limits.initial.to (TopCat.of X)) (TopCat.ofHom p) ↔
      ∀ χ : C(X, B), ∃ l : C(X, E), p.comp l = χ := by
  rw [hasLiftingProperty_initial_to_iff]
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · obtain ⟨l, hl⟩ := h (TopCat.ofHom χ)
    exact ⟨l.hom, congr_arg TopCat.Hom.hom hl⟩
  · obtain ⟨l, hl⟩ := h χ.hom
    exact ⟨TopCat.ofHom l, by rw [← TopCat.ofHom_comp, hl, TopCat.ofHom_hom]⟩

/-- Lifting `initial.to (TopCat.of X)` against the universe-lifted morphism
`TopCat.uliftFunctor.{u, 0}.map (TopCat.ofHom p)` for `p : C(E, B)` with `E, B : Type 0` is
equivalent to factoring every `χ : C(X, B)` through `p`. -/
theorem hasLiftingProperty_initial_to_uliftFunctor_iff {X : Type u} [TopologicalSpace X]
    {E B : Type 0} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) :
    HasLiftingProperty (CategoryTheory.Limits.initial.to (TopCat.of X))
        (TopCat.uliftFunctor.{u, 0}.map (TopCat.ofHom p)) ↔
      ∀ χ : C(X, B), ∃ l : C(X, E), p.comp l = χ := by
  rw [hasLiftingProperty_initial_to_iff]
  let eE := (TopCat.of E).uliftFunctorObjHomeo.{u}
  let eB := (TopCat.of B).uliftFunctorObjHomeo.{u}
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · obtain ⟨l, hl⟩ := h (TopCat.ofHom (ContinuousMap.comp ⟨eB, eB.continuous⟩ χ))
    refine ⟨ContinuousMap.comp ⟨eE.symm, eE.symm.continuous⟩ l.hom, ContinuousMap.ext fun x ↦ ?_⟩
    calc p (eE.symm (l x))
        = eB.symm (TopCat.uliftFunctor.{u, 0}.map (TopCat.ofHom p) (l x)) :=
          (TopCat.uliftFunctorObjHomeo_symm_naturality_apply (TopCat.ofHom p) (l x)).symm
      _ = eB.symm ((l ≫ TopCat.uliftFunctor.{u, 0}.map (TopCat.ofHom p)) x) := rfl
      _ = eB.symm ((TopCat.ofHom (ContinuousMap.comp ⟨eB, eB.continuous⟩ χ)) x) :=
          congrArg eB.symm (ConcreteCategory.congr_hom hl x)
      _ = eB.symm (eB (χ x)) := rfl
      _ = χ x := eB.symm_apply_apply (χ x)
  · obtain ⟨l, hl⟩ := h (ContinuousMap.comp ⟨eB.symm, eB.symm.continuous⟩ χ.hom)
    refine ⟨TopCat.ofHom (ContinuousMap.comp ⟨eE, eE.continuous⟩ l), TopCat.ext fun x ↦ ?_⟩
    have hpt : p (l x) = eB.symm (χ x) := DFunLike.congr_fun hl x
    calc (TopCat.ofHom (ContinuousMap.comp ⟨eE, eE.continuous⟩ l) ≫
            TopCat.uliftFunctor.{u, 0}.map (TopCat.ofHom p)) x
        = TopCat.uliftFunctor.{u, 0}.map (TopCat.ofHom p) (eE (l x)) := rfl
      _ = eB (p (l x)) := TopCat.uliftFunctorObjHomeo_naturality_apply (TopCat.ofHom p) (l x)
      _ = eB (eB.symm (χ x)) := congrArg eB hpt
      _ = χ x := eB.apply_symm_apply (χ x)

end InitialLifting

section TauSpaces

/-- The five-point specialization space `τ` with specialization arrows
`L ⤳ z`, `M ⤳ z`, `M ⤳ o`, and `R ⤳ o`. -/
inductive TauVertex : Type
  /-- Left open endpoint `L`. -/
  | L
  /-- Left closed interior point `0`. -/
  | z
  /-- Middle open point `M`. -/
  | M
  /-- Right closed interior point `1`. -/
  | o
  /-- Right open endpoint `R`. -/
  | R
  deriving DecidableEq

/-- `TauVertex` is a finite type of five points. -/
instance : Fintype TauVertex := derive_fintype% _

/-- Open sets on `TauVertex` are lower sets with respect to the specialization order
`L ⤳ z`, `M ⤳ z`, `M ⤳ o`, `R ⤳ o`. -/
instance : TopologicalSpace TauVertex where
  IsOpen U :=
    (TauVertex.z ∈ U → TauVertex.L ∈ U ∧ TauVertex.M ∈ U) ∧
      (TauVertex.o ∈ U → TauVertex.M ∈ U ∧ TauVertex.R ∈ U)
  isOpen_univ := ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ ⟨trivial, trivial⟩⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun ⟨hzs, hzt⟩ ↦ ⟨⟨(hs.1 hzs).1, (ht.1 hzt).1⟩, ⟨(hs.1 hzs).2, (ht.1 hzt).2⟩⟩,
      fun ⟨hos, hot⟩ ↦ ⟨⟨(hs.2 hos).1, (ht.2 hot).1⟩, ⟨(hs.2 hos).2, (ht.2 hot).2⟩⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨U, hUS, hzU⟩ ↦ ⟨⟨U, hUS, ((hS U hUS).1 hzU).1⟩, ⟨U, hUS, ((hS U hUS).1 hzU).2⟩⟩,
      fun ⟨U, hUS, hoU⟩ ↦ ⟨⟨U, hUS, ((hS U hUS).2 hoU).1⟩, ⟨U, hUS, ((hS U hUS).2 hoU).2⟩⟩⟩

/-- Openness characterization on `TauVertex`. -/
@[simp]
theorem tauVertex_isOpen_iff (U : Set TauVertex) :
    IsOpen U ↔
      (TauVertex.z ∈ U → TauVertex.L ∈ U ∧ TauVertex.M ∈ U) ∧
        (TauVertex.o ∈ U → TauVertex.M ∈ U ∧ TauVertex.R ∈ U) :=
  Iff.rfl

/-- Closedness characterization on `TauVertex`. -/
@[simp]
theorem tauVertex_isClosed_iff (F : Set TauVertex) :
    IsClosed F ↔
      (TauVertex.L ∈ F → TauVertex.z ∈ F) ∧
        (TauVertex.M ∈ F → TauVertex.z ∈ F ∧ TauVertex.o ∈ F) ∧
        (TauVertex.R ∈ F → TauVertex.o ∈ F) := by
  rw [← isOpen_compl_iff, tauVertex_isOpen_iff]
  simp only [mem_compl_iff]
  tauto

/-- Specialization preorder characterization on `TauVertex`. -/
@[simp]
theorem tauVertex_specializes_iff (x y : TauVertex) :
    x ⤳ y ↔
      x = y ∨ (x = .L ∧ y = .z) ∨ (x = .M ∧ (y = .z ∨ y = .o)) ∨ (x = .R ∧ y = .o) := by
  let nbhd : TauVertex → Set TauVertex
    | .L => {.L} | .z => {.L, .M, .z} | .M => {.M} | .o => {.M, .o, .R} | .R => {.R}
  let rel (a b : TauVertex) : Prop :=
    a = b ∨ (a = .L ∧ b = .z) ∨ (a = .M ∧ (b = .z ∨ b = .o)) ∨ (a = .R ∧ b = .o)
  refine specializes_iff_of_open_basis nbhd rel
    (fun b ↦ by cases b <;> simp [nbhd]) (fun b ↦ by cases b <;> simp [nbhd])
    (fun a b hx ↦ by cases a <;> cases b <;> simp_all [nbhd, rel])
    (fun a b U h hU hy ↦ by
      rw [tauVertex_isOpen_iff] at hU; dsimp only [rel] at h; cases a <;> cases b <;>
        (simp only [reduceCtorEq] at h; tauto))

/-- The dual five-point specialization space `τ†` with specialization arrows
`z ⤳ L`, `z ⤳ M`, `o ⤳ M`, and `o ⤳ R`. -/
inductive TauDualVertex : Type
  /-- Left closed endpoint `L†`. -/
  | L
  /-- Left open interior point `0†`. -/
  | z
  /-- Middle closed point `M†`. -/
  | M
  /-- Right open interior point `1†`. -/
  | o
  /-- Right closed endpoint `R†`. -/
  | R
  deriving DecidableEq

/-- `TauDualVertex` is a finite type of five points. -/
instance : Fintype TauDualVertex := derive_fintype% _

/-- Open sets on `TauDualVertex` are lower sets with respect to the specialization order
`z ⤳ L`, `z ⤳ M`, `o ⤳ M`, `o ⤳ R`. -/
instance : TopologicalSpace TauDualVertex where
  IsOpen U :=
    (TauDualVertex.L ∈ U → TauDualVertex.z ∈ U) ∧
      (TauDualVertex.M ∈ U → TauDualVertex.z ∈ U ∧ TauDualVertex.o ∈ U) ∧
      (TauDualVertex.R ∈ U → TauDualVertex.o ∈ U)
  isOpen_univ := ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun ⟨hLs, hLt⟩ ↦ ⟨hs.1 hLs, ht.1 hLt⟩,
      fun ⟨hMs, hMt⟩ ↦ ⟨⟨(hs.2.1 hMs).1, (ht.2.1 hMt).1⟩, ⟨(hs.2.1 hMs).2, (ht.2.1 hMt).2⟩⟩,
      fun ⟨hRs, hRt⟩ ↦ ⟨hs.2.2 hRs, ht.2.2 hRt⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨U, hUS, hLU⟩ ↦ ⟨U, hUS, (hS U hUS).1 hLU⟩,
      fun ⟨U, hUS, hMU⟩ ↦
        ⟨⟨U, hUS, ((hS U hUS).2.1 hMU).1⟩, ⟨U, hUS, ((hS U hUS).2.1 hMU).2⟩⟩,
      fun ⟨U, hUS, hRU⟩ ↦ ⟨U, hUS, (hS U hUS).2.2 hRU⟩⟩

/-- Openness characterization on `TauDualVertex`. -/
@[simp]
theorem tauDualVertex_isOpen_iff (U : Set TauDualVertex) :
    IsOpen U ↔
      (TauDualVertex.L ∈ U → TauDualVertex.z ∈ U) ∧
        (TauDualVertex.M ∈ U → TauDualVertex.z ∈ U ∧ TauDualVertex.o ∈ U) ∧
        (TauDualVertex.R ∈ U → TauDualVertex.o ∈ U) :=
  Iff.rfl

/-- Closedness characterization on `TauDualVertex`. -/
@[simp]
theorem tauDualVertex_isClosed_iff (F : Set TauDualVertex) :
    IsClosed F ↔
      (TauDualVertex.z ∈ F → TauDualVertex.L ∈ F ∧ TauDualVertex.M ∈ F) ∧
        (TauDualVertex.o ∈ F → TauDualVertex.M ∈ F ∧ TauDualVertex.R ∈ F) := by
  rw [← isOpen_compl_iff, tauDualVertex_isOpen_iff]
  simp only [mem_compl_iff]
  tauto

/-- Specialization preorder characterization on `TauDualVertex`. -/
@[simp]
theorem tauDualVertex_specializes_iff (x y : TauDualVertex) :
    x ⤳ y ↔ x = y ∨ (x = .z ∧ (y = .L ∨ y = .M)) ∨ (x = .o ∧ (y = .M ∨ y = .R)) := by
  let nbhd : TauDualVertex → Set TauDualVertex
    | .L => {.z, .L} | .z => {.z} | .M => {.z, .M, .o} | .o => {.o} | .R => {.o, .R}
  let rel (a b : TauDualVertex) : Prop :=
    a = b ∨ (a = .z ∧ (b = .L ∨ b = .M)) ∨ (a = .o ∧ (b = .M ∨ b = .R))
  refine specializes_iff_of_open_basis nbhd rel
    (fun b ↦ by cases b <;> simp [nbhd]) (fun b ↦ by cases b <;> simp [nbhd])
    (fun a b hx ↦ by cases a <;> cases b <;> simp_all [nbhd, rel])
    (fun a b U h hU hy ↦ by
      rw [tauDualVertex_isOpen_iff] at hU; dsimp only [rel] at h; cases a <;> cases b <;>
        (simp only [reduceCtorEq] at h; tauto))

/-- The continuous map `τ → τ†` sending `L ↦ z`, `R ↦ o`, and `{z, M, o}` to `M`. -/
def tauToTauDual : C(TauVertex, TauDualVertex) where
  toFun
    | .L => .z
    | .z => .M
    | .M => .M
    | .o => .M
    | .R => .o
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [tauDualVertex_isOpen_iff] at hU
    rw [tauVertex_isOpen_iff]
    exact ⟨fun hz ↦ ⟨(hU.2.1 hz).1, hz⟩, fun ho ↦ ⟨ho, (hU.2.1 ho).2⟩⟩

/-- Value of `tauToTauDual` at `TauVertex.L`. -/
@[simp]
theorem tauToTauDual_L : tauToTauDual .L = .z := by rfl

/-- Value of `tauToTauDual` at `TauVertex.z`. -/
@[simp]
theorem tauToTauDual_z : tauToTauDual .z = .M := by rfl

/-- Value of `tauToTauDual` at `TauVertex.M`. -/
@[simp]
theorem tauToTauDual_M : tauToTauDual .M = .M := by rfl

/-- Value of `tauToTauDual` at `TauVertex.o`. -/
@[simp]
theorem tauToTauDual_o : tauToTauDual .o = .M := by rfl

/-- Value of `tauToTauDual` at `TauVertex.R`. -/
@[simp]
theorem tauToTauDual_R : tauToTauDual .R = .o := by rfl

/-- The closed endpoint `TauDualVertex.L` has empty preimage under `tauToTauDual`. -/
theorem tauToTauDual_preimage_L_eq_empty : tauToTauDual ⁻¹' {TauDualVertex.L} = ∅ := by
  ext x
  cases x <;> simp

/-- The closed endpoint `TauDualVertex.R` has empty preimage under `tauToTauDual`. -/
theorem tauToTauDual_preimage_R_eq_empty : tauToTauDual ⁻¹' {TauDualVertex.R} = ∅ := by
  ext x
  cases x <;> simp

end TauSpaces

section ThreePointSpaces

/-- The three-point specialization space `S₃ = {0' ← 0 → 1'}` with open point `center` and closed
points `zeroPrime` and `onePrime`. -/
inductive ThreePointBase : Type
  /-- The closed point `0'`. -/
  | zeroPrime
  /-- The open central point `0`. -/
  | center
  /-- The closed point `1'`. -/
  | onePrime
  deriving DecidableEq

/-- `ThreePointBase` is a finite type of three points. -/
instance : Fintype ThreePointBase := derive_fintype% _

/-- Open sets on `ThreePointBase` are sets that contain `center` whenever they contain either
`zeroPrime` or `onePrime`. -/
instance : TopologicalSpace ThreePointBase where
  IsOpen U :=
    (ThreePointBase.zeroPrime ∈ U → ThreePointBase.center ∈ U) ∧
      (ThreePointBase.onePrime ∈ U → ThreePointBase.center ∈ U)
  isOpen_univ := ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun ⟨hzs, hzt⟩ ↦ ⟨hs.1 hzs, ht.1 hzt⟩, fun ⟨hos, hot⟩ ↦ ⟨hs.2 hos, ht.2 hot⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨U, hUS, hzU⟩ ↦ ⟨U, hUS, (hS U hUS).1 hzU⟩,
      fun ⟨U, hUS, hoU⟩ ↦ ⟨U, hUS, (hS U hUS).2 hoU⟩⟩

/-- Openness characterization on `ThreePointBase`. -/
@[simp]
theorem isOpen_threePointBase_iff (U : Set ThreePointBase) :
    IsOpen U ↔
      (ThreePointBase.zeroPrime ∈ U → ThreePointBase.center ∈ U) ∧
        (ThreePointBase.onePrime ∈ U → ThreePointBase.center ∈ U) :=
  Iff.rfl

/-- Closedness characterization on `ThreePointBase`. -/
@[simp]
theorem isClosed_threePointBase_iff (F : Set ThreePointBase) :
    IsClosed F ↔
      (ThreePointBase.center ∈ F →
        ThreePointBase.zeroPrime ∈ F ∧ ThreePointBase.onePrime ∈ F) := by
  rw [← isOpen_compl_iff, isOpen_threePointBase_iff]
  simp only [mem_compl_iff]
  tauto

/-- Specialization preorder characterization on `ThreePointBase`. -/
@[simp]
theorem threePointBase_specializes_iff (x y : ThreePointBase) :
    x ⤳ y ↔ x = y ∨ x = ThreePointBase.center := by
  let nbhd : ThreePointBase → Set ThreePointBase
    | .zeroPrime => {.zeroPrime, .center} | .center => {.center} | .onePrime => {.onePrime, .center}
  let rel (a b : ThreePointBase) : Prop := a = b ∨ a = ThreePointBase.center
  refine specializes_iff_of_open_basis nbhd rel
    (fun b ↦ by cases b <;> simp [nbhd]) (fun b ↦ by cases b <;> simp [nbhd])
    (fun a b hx ↦ by cases a <;> cases b <;> simp_all [nbhd, rel])
    (fun a b U h hU hy ↦ by
      rw [isOpen_threePointBase_iff] at hU; dsimp only [rel] at h; cases a <;> cases b <;>
        (simp only [reduceCtorEq] at h; tauto))

/-- The singleton `{ThreePointBase.center}` is open in `ThreePointBase`. -/
theorem isOpen_singleton_center_threePointBase :
    IsOpen ({ThreePointBase.center} : Set ThreePointBase) := by
  simp

/-- The singleton `{ThreePointBase.zeroPrime}` is closed in `ThreePointBase`. -/
theorem isClosed_singleton_zeroPrime_threePointBase :
    IsClosed ({ThreePointBase.zeroPrime} : Set ThreePointBase) := by
  simp

/-- The singleton `{ThreePointBase.onePrime}` is closed in `ThreePointBase`. -/
theorem isClosed_singleton_onePrime_threePointBase :
    IsClosed ({ThreePointBase.onePrime} : Set ThreePointBase) := by
  simp

/-- Continuous maps `X → ThreePointBase` are in canonical bijection with pairs of disjoint closed
subsets of `X`, obtained by taking the fibers over `zeroPrime` and `onePrime`. -/
noncomputable def continuousToThreePointBaseEquiv (X : Type*) [TopologicalSpace X] :
    C(X, ThreePointBase) ≃
      { p : Set X × Set X // IsClosed p.1 ∧ IsClosed p.2 ∧ Disjoint p.1 p.2 } where
  toFun χ :=
    ⟨(χ ⁻¹' {ThreePointBase.zeroPrime}, χ ⁻¹' {ThreePointBase.onePrime}),
      isClosed_singleton_zeroPrime_threePointBase.preimage χ.continuous,
      isClosed_singleton_onePrime_threePointBase.preimage χ.continuous,
      disjoint_left.mpr fun _ hx0 hx1 ↦ ThreePointBase.noConfusion (hx0.symm.trans hx1)⟩
  invFun p :=
    { toFun := by
        classical
        exact fun x ↦
          if x ∈ p.1.1 then ThreePointBase.zeroPrime
          else if x ∈ p.1.2 then ThreePointBase.onePrime
          else ThreePointBase.center
      continuous_toFun := by
        classical
        rw [continuous_def]
        intro U hU
        rw [isOpen_threePointBase_iff] at hU
        by_cases hc : ThreePointBase.center ∈ U
        · by_cases hz : ThreePointBase.zeroPrime ∈ U <;>
            by_cases ho : ThreePointBase.onePrime ∈ U
          · convert isOpen_univ
            ext x
            simp only [mem_preimage]
            split_ifs <;> simp [hc, hz, ho]
          · convert p.2.2.1.isOpen_compl
            ext x
            simp only [mem_preimage]
            split_ifs with h1 h2
            · simp [hz, p.2.2.2.notMem_of_mem_left h1]
            · simp [ho, h2]
            · simp [hc, h2]
          · convert p.2.1.isOpen_compl
            ext x
            simp only [mem_preimage]
            split_ifs with h1 h2
            · simp [hz, h1]
            · simp [ho, h1]
            · simp [hc, h1]
          · convert (p.2.1.union p.2.2.1).isOpen_compl
            ext x
            simp only [mem_preimage]
            split_ifs with h1 h2
            · simp [hz, h1]
            · simp [ho, h2]
            · simp [hc, h1, h2]
        · have hU0 : ThreePointBase.zeroPrime ∉ U := fun h ↦ hc (hU.1 h)
          have hU1 : ThreePointBase.onePrime ∉ U := fun h ↦ hc (hU.2 h)
          convert isOpen_empty
          ext x
          simp only [mem_preimage]
          split_ifs <;> simp [hc, hU0, hU1] }
  left_inv χ := by
    classical
    ext x
    dsimp only [ContinuousMap.coe_mk]
    cases h : χ x <;> simp [h]
  right_inv p := by
    classical
    ext x
    · simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff]
      split_ifs with h1 h2 <;> simp [h1]
    · simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff]
      split_ifs with h1 h2
      · simp [p.2.2.2.notMem_of_mem_left h1]
      · simp [h2]
      · simp [h2]

/-- Forward evaluation of `continuousToThreePointBaseEquiv`. -/
@[simp]
theorem continuousToThreePointBaseEquiv_apply {X : Type*} [TopologicalSpace X]
    (χ : C(X, ThreePointBase)) :
    (continuousToThreePointBaseEquiv X χ).1 =
      (χ ⁻¹' {ThreePointBase.zeroPrime}, χ ⁻¹' {ThreePointBase.onePrime}) := by
  rfl

/-- Pointwise evaluation of `(continuousToThreePointBaseEquiv X).symm` for any decidable predicates
on the closed pair. -/
@[simp]
theorem continuousToThreePointBaseEquiv_symm_apply {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsClosed p.1 ∧ IsClosed p.2 ∧ Disjoint p.1 p.2 })
    (x : X) [Decidable (x ∈ p.1.1)] [Decidable (x ∈ p.1.2)] :
    (continuousToThreePointBaseEquiv X).symm p x =
      if x ∈ p.1.1 then ThreePointBase.zeroPrime
      else if x ∈ p.1.2 then ThreePointBase.onePrime
      else ThreePointBase.center := by
  dsimp [continuousToThreePointBaseEquiv]
  split_ifs with h1 h2 <;> simp_all

/-- Evaluation of `(continuousToThreePointBaseEquiv X).symm` on the first closed set. -/
@[simp]
theorem continuousToThreePointBaseEquiv_symm_apply_of_mem_fst {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsClosed p.1 ∧ IsClosed p.2 ∧ Disjoint p.1 p.2 })
    {x : X} (hx : x ∈ p.1.1) :
    (continuousToThreePointBaseEquiv X).symm p x = ThreePointBase.zeroPrime := by
  classical
  simp [hx]

/-- Evaluation of `(continuousToThreePointBaseEquiv X).symm` on the second closed set. -/
@[simp]
theorem continuousToThreePointBaseEquiv_symm_apply_of_mem_snd {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsClosed p.1 ∧ IsClosed p.2 ∧ Disjoint p.1 p.2 })
    {x : X} (hx : x ∈ p.1.2) :
    (continuousToThreePointBaseEquiv X).symm p x = ThreePointBase.onePrime := by
  classical
  simp [p.2.2.2.notMem_of_mem_right hx, hx]

/-- Evaluation of `(continuousToThreePointBaseEquiv X).symm` outside both closed sets. -/
@[simp]
theorem continuousToThreePointBaseEquiv_symm_apply_of_notMem {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsClosed p.1 ∧ IsClosed p.2 ∧ Disjoint p.1 p.2 })
    {x : X} (hx₁ : x ∉ p.1.1) (hx₂ : x ∉ p.1.2) :
    (continuousToThreePointBaseEquiv X).symm p x = ThreePointBase.center := by
  classical
  simp [hx₁, hx₂]

/-- The preimage of `{ThreePointBase.zeroPrime}` under `(continuousToThreePointBaseEquiv X).symm p`
is `p.1.1`. -/
@[simp]
theorem continuousToThreePointBaseEquiv_symm_preimage_zeroPrime {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsClosed p.1 ∧ IsClosed p.2 ∧ Disjoint p.1 p.2 }) :
    (continuousToThreePointBaseEquiv X).symm p ⁻¹' {ThreePointBase.zeroPrime} = p.1.1 :=
  congrArg Prod.fst (congrArg Subtype.val ((continuousToThreePointBaseEquiv X).apply_symm_apply p))

/-- The preimage of `{ThreePointBase.onePrime}` under `(continuousToThreePointBaseEquiv X).symm p`
is `p.1.2`. -/
@[simp]
theorem continuousToThreePointBaseEquiv_symm_preimage_onePrime {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsClosed p.1 ∧ IsClosed p.2 ∧ Disjoint p.1 p.2 }) :
    (continuousToThreePointBaseEquiv X).symm p ⁻¹' {ThreePointBase.onePrime} = p.1.2 :=
  congrArg Prod.snd (congrArg Subtype.val ((continuousToThreePointBaseEquiv X).apply_symm_apply p))

/-- The preimage of `{ThreePointBase.center}` under `(continuousToThreePointBaseEquiv X).symm p`
is `(p.1.1 ∪ p.1.2)ᶜ`. -/
theorem continuousToThreePointBaseEquiv_symm_preimage_center {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsClosed p.1 ∧ IsClosed p.2 ∧ Disjoint p.1 p.2 }) :
    (continuousToThreePointBaseEquiv X).symm p ⁻¹' {ThreePointBase.center} =
      (p.1.1 ∪ p.1.2)ᶜ := by
  classical
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_union, not_or]
  constructor
  · intro hx
    refine ⟨fun hx1 ↦ ?_, fun hx2 ↦ ?_⟩
    · rw [continuousToThreePointBaseEquiv_symm_apply_of_mem_fst p hx1] at hx
      exact ThreePointBase.noConfusion hx
    · rw [continuousToThreePointBaseEquiv_symm_apply_of_mem_snd p hx2] at hx
      exact ThreePointBase.noConfusion hx
  · rintro ⟨hx1, hx2⟩
    exact continuousToThreePointBaseEquiv_symm_apply_of_notMem p hx1 hx2

/-- The three-point base space `ThreePointBase` is not normal: the disjoint closed singletons
`{zeroPrime}` and `{onePrime}` cannot be separated by disjoint open neighborhoods because every
open neighborhood of either contains `center`. -/
theorem not_normalSpace_threePointBase : ¬NormalSpace ThreePointBase := by
  intro h
  obtain ⟨U, V, hU, hV, h0U, h1V, hUV⟩ := normal_separation
    isClosed_singleton_zeroPrime_threePointBase
    isClosed_singleton_onePrime_threePointBase
    (disjoint_singleton.mpr (by decide))
  rw [isOpen_threePointBase_iff] at hU hV
  have hcU : ThreePointBase.center ∈ U := hU.1 (h0U (mem_singleton _))
  have hcV : ThreePointBase.center ∈ V := hV.2 (h1V (mem_singleton _))
  exact hUV.notMem_of_mem_left hcU hcV

/-- The reversed three-point specialization space `{0' → center ← 1'}` with open points
`zeroPrime` and `onePrime` and closed point `center`. -/
inductive ThreePointReversed : Type
  /-- The open point `0'`. -/
  | zeroPrime
  /-- The closed central point. -/
  | center
  /-- The open point `1'`. -/
  | onePrime
  deriving DecidableEq

/-- `ThreePointReversed` is a finite type of three points. -/
instance : Fintype ThreePointReversed := derive_fintype% _

/-- Open sets on `ThreePointReversed` are sets that contain both `zeroPrime` and `onePrime`
whenever they contain `center`. -/
instance : TopologicalSpace ThreePointReversed where
  IsOpen U :=
    ThreePointReversed.center ∈ U →
      ThreePointReversed.zeroPrime ∈ U ∧ ThreePointReversed.onePrime ∈ U
  isOpen_univ _ := ⟨trivial, trivial⟩
  isOpen_inter _ _ hs ht := fun ⟨hcs, hct⟩ ↦ ⟨⟨(hs hcs).1, (ht hct).1⟩, ⟨(hs hcs).2, (ht hct).2⟩⟩
  isOpen_sUnion _ hS := fun ⟨U, hUS, hcU⟩ ↦
    ⟨⟨U, hUS, (hS U hUS hcU).1⟩, ⟨U, hUS, (hS U hUS hcU).2⟩⟩

/-- Openness characterization on `ThreePointReversed`. -/
@[simp]
theorem isOpen_threePointReversed_iff (U : Set ThreePointReversed) :
    IsOpen U ↔
      (ThreePointReversed.center ∈ U →
        ThreePointReversed.zeroPrime ∈ U ∧ ThreePointReversed.onePrime ∈ U) :=
  Iff.rfl

/-- Closedness characterization on `ThreePointReversed`. -/
@[simp]
theorem isClosed_threePointReversed_iff (F : Set ThreePointReversed) :
    IsClosed F ↔
      (ThreePointReversed.zeroPrime ∈ F → ThreePointReversed.center ∈ F) ∧
        (ThreePointReversed.onePrime ∈ F → ThreePointReversed.center ∈ F) := by
  rw [← isOpen_compl_iff, isOpen_threePointReversed_iff]
  simp only [mem_compl_iff]
  tauto

/-- Specialization preorder characterization on `ThreePointReversed`. -/
@[simp]
theorem threePointReversed_specializes_iff (x y : ThreePointReversed) :
    x ⤳ y ↔ x = y ∨ y = ThreePointReversed.center := by
  let nbhd : ThreePointReversed → Set ThreePointReversed
    | .zeroPrime => {.zeroPrime} | .center => {.zeroPrime, .center, .onePrime}
    | .onePrime => {.onePrime}
  let rel (a b : ThreePointReversed) : Prop := a = b ∨ b = ThreePointReversed.center
  refine specializes_iff_of_open_basis nbhd rel
    (fun b ↦ by cases b <;> simp [nbhd]) (fun b ↦ by cases b <;> simp [nbhd])
    (fun a b hx ↦ by cases a <;> cases b <;> simp_all [nbhd, rel])
    (fun a b U h hU hy ↦ by
      rw [isOpen_threePointReversed_iff] at hU; dsimp only [rel] at h; cases a <;> cases b <;>
        (simp only [reduceCtorEq] at h; tauto))

/-- The singleton `{ThreePointReversed.zeroPrime}` is open in `ThreePointReversed`. -/
theorem isOpen_singleton_zeroPrime_threePointReversed :
    IsOpen ({ThreePointReversed.zeroPrime} : Set ThreePointReversed) := by
  simp

/-- The singleton `{ThreePointReversed.onePrime}` is open in `ThreePointReversed`. -/
theorem isOpen_singleton_onePrime_threePointReversed :
    IsOpen ({ThreePointReversed.onePrime} : Set ThreePointReversed) := by
  simp

/-- The singleton `{ThreePointReversed.center}` is closed in `ThreePointReversed`. -/
theorem isClosed_singleton_center_threePointReversed :
    IsClosed ({ThreePointReversed.center} : Set ThreePointReversed) := by
  simp

/-- Continuous maps `X → ThreePointReversed` are in canonical bijection with pairs of disjoint
open subsets of `X`, obtained by taking the fibers over `zeroPrime` and `onePrime`. -/
noncomputable def continuousToThreePointReversedEquiv (X : Type*) [TopologicalSpace X] :
    C(X, ThreePointReversed) ≃
      { p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint p.1 p.2 } where
  toFun χ :=
    ⟨(χ ⁻¹' {ThreePointReversed.zeroPrime}, χ ⁻¹' {ThreePointReversed.onePrime}),
      isOpen_singleton_zeroPrime_threePointReversed.preimage χ.continuous,
      isOpen_singleton_onePrime_threePointReversed.preimage χ.continuous,
      disjoint_left.mpr fun _ hx0 hx1 ↦ ThreePointReversed.noConfusion (hx0.symm.trans hx1)⟩
  invFun p :=
    { toFun := by
        classical
        exact fun x ↦
          if x ∈ p.1.1 then ThreePointReversed.zeroPrime
          else if x ∈ p.1.2 then ThreePointReversed.onePrime
          else ThreePointReversed.center
      continuous_toFun := by
        classical
        rw [continuous_def]
        intro U hU
        rw [isOpen_threePointReversed_iff] at hU
        by_cases hc : ThreePointReversed.center ∈ U
        · have hz := (hU hc).1
          have ho := (hU hc).2
          convert isOpen_univ
          ext x
          simp only [mem_preimage]
          split_ifs <;> simp [hc, hz, ho]
        · by_cases hz : ThreePointReversed.zeroPrime ∈ U <;>
            by_cases ho : ThreePointReversed.onePrime ∈ U
          · convert p.2.1.union p.2.2.1
            ext x
            simp only [mem_preimage]
            split_ifs with h1 h2
            · simp [hz, h1]
            · simp [ho, h2]
            · simp [hc, h1, h2]
          · convert p.2.1
            ext x
            simp only [mem_preimage]
            split_ifs with h1 h2
            · simp [hz, h1]
            · simp [ho, p.2.2.2.notMem_of_mem_right h2]
            · simp [hc, h1]
          · convert p.2.2.1
            ext x
            simp only [mem_preimage]
            split_ifs with h1 h2
            · simp [hz, p.2.2.2.notMem_of_mem_left h1]
            · simp [ho, h2]
            · simp [hc, h2]
          · convert isOpen_empty
            ext x
            simp only [mem_preimage]
            split_ifs <;> simp [hc, hz, ho] }
  left_inv χ := by
    classical
    ext x
    dsimp only [ContinuousMap.coe_mk]
    cases h : χ x <;> simp [h]
  right_inv p := by
    classical
    ext x
    · simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff]
      split_ifs with h1 h2 <;> simp [h1]
    · simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff]
      split_ifs with h1 h2
      · simp [p.2.2.2.notMem_of_mem_left h1]
      · simp [h2]
      · simp [h2]

/-- Forward evaluation of `continuousToThreePointReversedEquiv`. -/
@[simp]
theorem continuousToThreePointReversedEquiv_apply {X : Type*} [TopologicalSpace X]
    (χ : C(X, ThreePointReversed)) :
    (continuousToThreePointReversedEquiv X χ).1 =
      (χ ⁻¹' {ThreePointReversed.zeroPrime}, χ ⁻¹' {ThreePointReversed.onePrime}) := by
  rfl

/-- Pointwise evaluation of `(continuousToThreePointReversedEquiv X).symm` for any decidable
predicates on the open pair. -/
@[simp]
theorem continuousToThreePointReversedEquiv_symm_apply {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint p.1 p.2 })
    (x : X) [Decidable (x ∈ p.1.1)] [Decidable (x ∈ p.1.2)] :
    (continuousToThreePointReversedEquiv X).symm p x =
      if x ∈ p.1.1 then ThreePointReversed.zeroPrime
      else if x ∈ p.1.2 then ThreePointReversed.onePrime
      else ThreePointReversed.center := by
  dsimp [continuousToThreePointReversedEquiv]
  split_ifs with h1 h2 <;> simp_all

/-- Evaluation of `(continuousToThreePointReversedEquiv X).symm` on the first open set. -/
@[simp]
theorem continuousToThreePointReversedEquiv_symm_apply_of_mem_fst {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint p.1 p.2 })
    {x : X} (hx : x ∈ p.1.1) :
    (continuousToThreePointReversedEquiv X).symm p x = ThreePointReversed.zeroPrime := by
  classical
  simp [hx]

/-- Evaluation of `(continuousToThreePointReversedEquiv X).symm` on the second open set. -/
@[simp]
theorem continuousToThreePointReversedEquiv_symm_apply_of_mem_snd {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint p.1 p.2 })
    {x : X} (hx : x ∈ p.1.2) :
    (continuousToThreePointReversedEquiv X).symm p x = ThreePointReversed.onePrime := by
  classical
  simp [p.2.2.2.notMem_of_mem_right hx, hx]

/-- Evaluation of `(continuousToThreePointReversedEquiv X).symm` outside both open sets. -/
@[simp]
theorem continuousToThreePointReversedEquiv_symm_apply_of_notMem {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint p.1 p.2 })
    {x : X} (hx₁ : x ∉ p.1.1) (hx₂ : x ∉ p.1.2) :
    (continuousToThreePointReversedEquiv X).symm p x = ThreePointReversed.center := by
  classical
  simp [hx₁, hx₂]

/-- The preimage of `{ThreePointReversed.zeroPrime}` under
`(continuousToThreePointReversedEquiv X).symm p` is `p.1.1`. -/
@[simp]
theorem continuousToThreePointReversedEquiv_symm_preimage_zeroPrime {X : Type*}
    [TopologicalSpace X] (p : { p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint p.1 p.2 }) :
    (continuousToThreePointReversedEquiv X).symm p ⁻¹' {ThreePointReversed.zeroPrime} = p.1.1 :=
  congrArg Prod.fst
    (congrArg Subtype.val ((continuousToThreePointReversedEquiv X).apply_symm_apply p))

/-- The preimage of `{ThreePointReversed.onePrime}` under
`(continuousToThreePointReversedEquiv X).symm p` is `p.1.2`. -/
@[simp]
theorem continuousToThreePointReversedEquiv_symm_preimage_onePrime {X : Type*}
    [TopologicalSpace X] (p : { p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint p.1 p.2 }) :
    (continuousToThreePointReversedEquiv X).symm p ⁻¹' {ThreePointReversed.onePrime} = p.1.2 :=
  congrArg Prod.snd
    (congrArg Subtype.val ((continuousToThreePointReversedEquiv X).apply_symm_apply p))

/-- The preimage of `{ThreePointReversed.center}` under
`(continuousToThreePointReversedEquiv X).symm p` is `(p.1.1 ∪ p.1.2)ᶜ`. -/
theorem continuousToThreePointReversedEquiv_symm_preimage_center {X : Type*} [TopologicalSpace X]
    (p : { p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint p.1 p.2 }) :
    (continuousToThreePointReversedEquiv X).symm p ⁻¹' {ThreePointReversed.center} =
      (p.1.1 ∪ p.1.2)ᶜ := by
  classical
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_union, not_or]
  constructor
  · intro hx
    refine ⟨fun hx1 ↦ ?_, fun hx2 ↦ ?_⟩
    · rw [continuousToThreePointReversedEquiv_symm_apply_of_mem_fst p hx1] at hx
      exact ThreePointReversed.noConfusion hx
    · rw [continuousToThreePointReversedEquiv_symm_apply_of_mem_snd p hx2] at hx
      exact ThreePointReversed.noConfusion hx
  · rintro ⟨hx1, hx2⟩
    exact continuousToThreePointReversedEquiv_symm_apply_of_notMem p hx1 hx2

end ThreePointSpaces

end Papers.arxiv_2602_11178
