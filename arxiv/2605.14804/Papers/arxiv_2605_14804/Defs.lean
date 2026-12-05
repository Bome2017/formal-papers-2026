module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea C. Burgess, David A. Pike, Shahriyar
   Pourakbar-Saffar, "Uniquely 2-colourable 4-cycle decompositions", arXiv:2605.14804,
   https://arxiv.org/abs/2605.14804. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.SimpleGraph.DecompositionColoring
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Uniquely 2-Colourable 4-Cycle Decompositions

This module defines alternating, super-alternating, partially alternating, and exclusively
(partially) alternating 2-colourings on part-wise totally ordered complete multipartite graphs;
the ordered part carrier `LPoint l` (`L_{l,2,2}`) together with its cyclic successor, `α`-, `β`-,
and `γ`-partitions, twin-pair counts, and `α`/`β`/`γ`-decompositions of `BG_{l₁,l₂}`; and
homochromatic, heterochromatic, proto-anchored, and anchored cycle decompositions.

## Main declarations

* Alternating colourings: `IsAltColoring`, `IsSuperAltColoring`, `IsExclusivelyAltColorable`,
  `IsPartiallyAltColoring`, `IsExclusivelyPartiallyAltColorable`.
* Ordered `4l`-vertex part carrier: `LPoint`, `LPoint.equivFin`, `LPoint.orderIsoFin`,
  `LPoint.succ`, `LPoint.pred`, `LPoint.alphaEquiv`, `LPoint.betaEquiv`, `LPoint.gammaEquiv`,
  `IsAlphaFree`, `IsBetaFree`, `IsGammaFree`, `alphaTwinCount`, `betaTwinCount`.
* Complete bipartite and multipartite graphs and decompositions: `BG`, `MG`,
  `alphaDecomp`, `betaDecomp`, `gammaDecomp`.
* Anchoring: `AreHomochromatic`, `AreHeterochromatic`, `IsProtoAnchored`, `IsAnchored`.

## Source correspondence

`U2C4CD_-_arXiv_submission.tex` (`arXiv:2605.14804`):
* Section 1 (lines 186–187): `IsAltColoring`, `IsSuperAltColoring`, `IsExclusivelyAltColorable`,
  `IsPartiallyAltColoring`, `IsExclusivelyPartiallyAltColorable`.
* Section 2 (lines 383–455): `LPoint`, `LPoint.succ`, `LPoint.alphaEquiv`, `LPoint.betaEquiv`,
  `LPoint.gammaEquiv`, `IsAlphaFree`, `IsBetaFree`, `IsGammaFree`, `alphaTwinCount`,
  `betaTwinCount`, `BG`, `MG`, `alphaDecomp`, `betaDecomp`, `gammaDecomp`.
* Section 3 (lines 540–544): `AreHomochromatic`, `AreHeterochromatic`, `IsProtoAnchored`,
  `IsAnchored`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14804

open SimpleGraph

section AltColoring

variable {h : ℕ} {V W : Fin h → Type*} {G : SimpleGraph (Σ i, V i)} {ι α : Type*}

/-- A weak colouring `φ` of a decomposition `B` of a part-wise linearly ordered multipartite graph
is an **alt-colouring** if consecutive vertices inside every part receive distinct colours. -/
def IsAltColoring [∀ i, LinearOrder (V i)] (B : ι → G.Subgraph)
    (φ : (Σ i, V i) → α) : Prop :=
  IsWeakDecompColoring B φ ∧ ∀ (i : Fin h) (x y : V i), x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩

/-- Definitional expansion of `IsAltColoring`. -/
theorem isAltColoring_def [∀ i, LinearOrder (V i)] (B : ι → G.Subgraph)
    (φ : (Σ i, V i) → α) :
    IsAltColoring B φ =
      (IsWeakDecompColoring B φ ∧ ∀ (i : Fin h) (x y : V i), x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩) := by
  rfl

@[simp, grind =]
theorem isAltColoring_iff [∀ i, LinearOrder (V i)] {B : ι → G.Subgraph}
    {φ : (Σ i, V i) → α} :
    IsAltColoring B φ ↔
      IsWeakDecompColoring B φ ∧ ∀ (i : Fin h) (x y : V i), x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩ := by
  rfl

/-- An alt-colouring `φ` is a **super-alt-colouring** if the last vertex of each part `i` and
the first vertex of part `i + 1` receive distinct colours. -/
def IsSuperAltColoring [∀ i, LinearOrder (V i)] (B : ι → G.Subgraph)
    (φ : (Σ i, V i) → α) : Prop :=
  IsAltColoring B φ ∧
    ∀ (i : Fin h) (hi : i.val + 1 < h) (u : V i) (v : V ⟨i.val + 1, hi⟩),
      IsMax u → IsMin v → φ ⟨i, u⟩ ≠ φ ⟨⟨i.val + 1, hi⟩, v⟩

/-- Definitional expansion of `IsSuperAltColoring`. -/
theorem isSuperAltColoring_def [∀ i, LinearOrder (V i)] (B : ι → G.Subgraph)
    (φ : (Σ i, V i) → α) :
    IsSuperAltColoring B φ = (IsAltColoring B φ ∧
      ∀ (i : Fin h) (hi : i.val + 1 < h) (u : V i) (v : V ⟨i.val + 1, hi⟩),
        IsMax u → IsMin v → φ ⟨i, u⟩ ≠ φ ⟨⟨i.val + 1, hi⟩, v⟩) := by
  rfl

@[simp, grind =]
theorem isSuperAltColoring_iff [∀ i, LinearOrder (V i)] {B : ι → G.Subgraph}
    {φ : (Σ i, V i) → α} :
    IsSuperAltColoring B φ ↔ IsAltColoring B φ ∧
      ∀ (i : Fin h) (hi : i.val + 1 < h) (u : V i) (v : V ⟨i.val + 1, hi⟩),
        IsMax u → IsMin v → φ ⟨i, u⟩ ≠ φ ⟨⟨i.val + 1, hi⟩, v⟩ := by
  rfl

/-- A decomposition `B` is **exclusively alt-colourable** if it admits a super-alt-colouring and
every weak `2`-colouring of `B` is an alt-colouring. -/
def IsExclusivelyAltColorable [∀ i, LinearOrder (V i)] (B : ι → G.Subgraph) : Prop :=
  (∃ φ : (Σ i, V i) → Fin 2, IsSuperAltColoring B φ) ∧
    ∀ φ : (Σ i, V i) → Fin 2, IsWeakDecompColoring B φ → IsAltColoring B φ

/-- Definitional expansion of `IsExclusivelyAltColorable`. -/
theorem isExclusivelyAltColorable_def [∀ i, LinearOrder (V i)] (B : ι → G.Subgraph) :
    IsExclusivelyAltColorable B = ((∃ φ : (Σ i, V i) → Fin 2, IsSuperAltColoring B φ) ∧
      ∀ φ : (Σ i, V i) → Fin 2, IsWeakDecompColoring B φ → IsAltColoring B φ) := by
  rfl

@[simp, grind =]
theorem isExclusivelyAltColorable_iff [∀ i, LinearOrder (V i)] {B : ι → G.Subgraph} :
    IsExclusivelyAltColorable B ↔ (∃ φ : (Σ i, V i) → Fin 2, IsSuperAltColoring B φ) ∧
      ∀ φ : (Σ i, V i) → Fin 2, IsWeakDecompColoring B φ → IsAltColoring B φ := by
  rfl

/-- A weak colouring `φ` of `B` is **partially alt** if there exists a part `V i` of size at
least `2` on which consecutive vertices receive distinct colours. -/
def IsPartiallyAltColoring [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (B : ι → G.Subgraph) (φ : (Σ i, V i) → α) : Prop :=
  IsWeakDecompColoring B φ ∧
    ∃ i : Fin h, 2 ≤ Fintype.card (V i) ∧ ∀ x y : V i, x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩

/-- Definitional expansion of `IsPartiallyAltColoring`. -/
theorem isPartiallyAltColoring_def [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (B : ι → G.Subgraph) (φ : (Σ i, V i) → α) :
    IsPartiallyAltColoring B φ = (IsWeakDecompColoring B φ ∧
      ∃ i : Fin h, 2 ≤ Fintype.card (V i) ∧ ∀ x y : V i, x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩) := by
  rfl

@[simp, grind =]
theorem isPartiallyAltColoring_iff [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    {B : ι → G.Subgraph} {φ : (Σ i, V i) → α} :
    IsPartiallyAltColoring B φ ↔ IsWeakDecompColoring B φ ∧
      ∃ i : Fin h, 2 ≤ Fintype.card (V i) ∧ ∀ x y : V i, x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩ := by
  rfl

/-- A decomposition `B` is **exclusively partially alt-colourable** if every weak `2`-colouring
of `B` is a partially alt-colouring. -/
def IsExclusivelyPartiallyAltColorable [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (B : ι → G.Subgraph) : Prop :=
  ∀ φ : (Σ i, V i) → Fin 2, IsWeakDecompColoring B φ → IsPartiallyAltColoring B φ

/-- Definitional expansion of `IsExclusivelyPartiallyAltColorable`. -/
theorem isExclusivelyPartiallyAltColorable_def [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (B : ι → G.Subgraph) :
    IsExclusivelyPartiallyAltColorable B =
      ∀ φ : (Σ i, V i) → Fin 2, IsWeakDecompColoring B φ → IsPartiallyAltColoring B φ := by
  rfl

@[simp, grind =]
theorem isExclusivelyPartiallyAltColorable_iff [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    {B : ι → G.Subgraph} :
    IsExclusivelyPartiallyAltColorable B ↔
      ∀ φ : (Σ i, V i) → Fin 2, IsWeakDecompColoring B φ → IsPartiallyAltColoring B φ := by
  rfl

private lemma orderIso_covBy_iff {A B : Type*} [LinearOrder A] [LinearOrder B] (e : A ≃o B)
    {x y : A} : x ⋖ y ↔ e x ⋖ e y := by
  simp only [CovBy, e.lt_iff_lt]
  constructor
  · rintro ⟨hlt, hno⟩
    refine ⟨hlt, fun z' hz1 hz2 ↦ ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z'
    exact @hno z (e.lt_iff_lt.mp hz1) (e.lt_iff_lt.mp hz2)
  · rintro ⟨hlt, hno⟩
    exact ⟨hlt, fun z hz1 hz2 ↦ @hno (e z) (e.lt_iff_lt.mpr hz1) (e.lt_iff_lt.mpr hz2)⟩

/-- Transporting `IsExclusivelyAltColorable` along part-wise order isomorphisms. -/
theorem isExclusivelyAltColorable_congr [∀ i, LinearOrder (V i)] [∀ i, LinearOrder (W i)]
    {G' : SimpleGraph (Σ i, W i)} {B : ι → G.Subgraph} (ePart : ∀ i : Fin h, V i ≃o W i)
    (eG : G ≃g G') (he : ∀ i x, eG ⟨i, x⟩ = ⟨i, ePart i x⟩) :
    IsExclusivelyAltColorable B ↔
      IsExclusivelyAltColorable (fun i ↦ (B i).map eG.toHom) := by
  have hcov : ∀ (i : Fin h) (x y : V i), x ⋖ y ↔ ePart i x ⋖ ePart i y := fun i _ _ ↦
    orderIso_covBy_iff (ePart i)
  have hmax : ∀ (i : Fin h) (u : V i), IsMax u ↔ IsMax (ePart i u) := fun i u ↦ by
    simp [IsMax, (ePart i).surjective.forall]
  have hmin : ∀ (i : Fin h) (v : V i), IsMin v ↔ IsMin (ePart i v) := fun i v ↦ by
    simp [IsMin, (ePart i).surjective.forall]
  have hsuper : ∀ ψ : (Σ i, W i) → Fin 2,
      IsSuperAltColoring (fun i ↦ (B i).map eG.toHom) ψ ↔ IsSuperAltColoring B (ψ ∘ eG) := by
    intro ψ
    simp only [isSuperAltColoring_iff, isAltColoring_iff, isWeakDecompColoring_map_iff]
    constructor
    · rintro ⟨⟨hweak, halt⟩, hbd⟩
      refine ⟨⟨hweak, fun i x y hxy ↦ ?_⟩, fun i hi u v hu hv ↦ ?_⟩
      · have hne := halt i (ePart i x) (ePart i y) ((hcov i x y).mp hxy)
        simpa [Function.comp_def, he] using hne
      · have hne := hbd i hi (ePart i u) (ePart ⟨i.val + 1, hi⟩ v)
          ((hmax i u).mp hu) ((hmin ⟨i.val + 1, hi⟩ v).mp hv)
        simpa [Function.comp_def, he] using hne
    · rintro ⟨⟨hweak, halt⟩, hbd⟩
      refine ⟨⟨hweak, fun i x' y' hxy ↦ ?_⟩, fun i hi u' v' hu hv ↦ ?_⟩
      · obtain ⟨x, rfl⟩ := (ePart i).surjective x'
        obtain ⟨y, rfl⟩ := (ePart i).surjective y'
        have hne := halt i x y ((hcov i x y).mpr hxy)
        simpa [Function.comp_def, he] using hne
      · obtain ⟨u, rfl⟩ := (ePart i).surjective u'
        obtain ⟨v, rfl⟩ := (ePart ⟨i.val + 1, hi⟩).surjective v'
        have hne := hbd i hi u v ((hmax i u).mpr hu) ((hmin ⟨i.val + 1, hi⟩ v).mpr hv)
        simpa [Function.comp_def, he] using hne
  have halt_iff : ∀ ψ : (Σ i, W i) → Fin 2,
      IsAltColoring (fun i ↦ (B i).map eG.toHom) ψ ↔ IsAltColoring B (ψ ∘ eG) := by
    intro ψ
    simp only [isAltColoring_iff, isWeakDecompColoring_map_iff]
    constructor
    · rintro ⟨hweak, halt⟩
      refine ⟨hweak, fun i x y hxy ↦ ?_⟩
      simpa [Function.comp_def, he] using halt i (ePart i x) (ePart i y) ((hcov i x y).mp hxy)
    · rintro ⟨hweak, halt⟩
      refine ⟨hweak, fun i x' y' hxy ↦ ?_⟩
      obtain ⟨x, rfl⟩ := (ePart i).surjective x'
      obtain ⟨y, rfl⟩ := (ePart i).surjective y'
      simpa [Function.comp_def, he] using halt i x y ((hcov i x y).mpr hxy)
  simp only [isExclusivelyAltColorable_iff]
  constructor
  · rintro ⟨⟨φ, hφ⟩, hall⟩
    refine ⟨⟨φ ∘ eG.symm, (hsuper (φ ∘ eG.symm)).mpr (by simpa [Function.comp_def] using hφ)⟩,
      fun ψ hψ ↦ (halt_iff ψ).mpr (hall (ψ ∘ eG) ((isWeakDecompColoring_map_iff eG ψ).mp hψ))⟩
  · rintro ⟨⟨ψ, hψ⟩, hall⟩
    refine ⟨⟨ψ ∘ eG, (hsuper ψ).mp hψ⟩, fun φ hφ ↦ ?_⟩
    have hψ' := hall (φ ∘ eG.symm) (hφ.congr eG)
    have halt := (halt_iff (φ ∘ eG.symm)).mp hψ'
    simpa [Function.comp_def] using halt

end AltColoring

section LPointSection

/-- The `4 * l`-element ordered set `L_{l,2,2} = Fin l × Fin 2 × Fin 2` equipped with the
lexicographic order. -/
@[ext]
structure LPoint (l : ℕ) where
  /-- First coordinate in `Fin l`. -/
  fst : Fin l
  /-- Second coordinate in `Fin 2`. -/
  snd : Fin 2
  /-- Third coordinate in `Fin 2`. -/
  trd : Fin 2
  deriving DecidableEq

private def lpointToFin {l : ℕ} (x : LPoint l) : Fin (4 * l) :=
  ⟨4 * x.fst.val + 2 * x.snd.val + x.trd.val, by omega⟩

private def finToLPoint {l : ℕ} (k : Fin (4 * l)) : LPoint l :=
  ⟨⟨k.val / 4, by omega⟩, ⟨(k.val % 4) / 2, by omega⟩, ⟨k.val % 2, by omega⟩⟩

/-- Canonical equivalence `LPoint l ≃ Fin (4 * l)` matching lexicographic order. -/
def LPoint.equivFin (l : ℕ) : LPoint l ≃ Fin (4 * l) where
  toFun := lpointToFin
  invFun := finToLPoint
  left_inv x := by
    ext <;> dsimp [lpointToFin, finToLPoint] <;> omega
  right_inv k := by
    ext; dsimp [lpointToFin, finToLPoint]; omega

/-- Coordinate formula for `LPoint.equivFin`. -/
theorem LPoint.equivFin_apply {l : ℕ} (x : LPoint l) :
    (LPoint.equivFin l x).val = 4 * x.fst.val + 2 * x.snd.val + x.trd.val := by rfl

private lemma lpoint_trd_val {l : ℕ} (x : LPoint l) :
    x.trd.val = (LPoint.equivFin l x).val % 2 := by
  rw [LPoint.equivFin_apply]
  omega

instance (l : ℕ) : Fintype (LPoint l) :=
  Fintype.ofEquiv (Fin (4 * l)) (LPoint.equivFin l).symm

@[simp]
theorem LPoint.card (l : ℕ) : Fintype.card (LPoint l) = 4 * l := by
  rw [Fintype.card_congr (LPoint.equivFin l), Fintype.card_fin]

instance (l : ℕ) : LinearOrder (LPoint l) :=
  LinearOrder.lift' (LPoint.equivFin l) (LPoint.equivFin l).injective

/-- Lexicographic order isomorphism `LPoint l ≃o Fin (4 * l)`. -/
def LPoint.orderIsoFin (l : ℕ) : LPoint l ≃o Fin (4 * l) where
  toEquiv := LPoint.equivFin l
  map_rel_iff' := Iff.rfl

@[simp]
theorem LPoint.orderIsoFin_apply {l : ℕ} (x : LPoint l) :
    LPoint.orderIsoFin l x = LPoint.equivFin l x := by rfl

/-- Characterization of `x ≤ y` in `LPoint l` via `LPoint.equivFin`. -/
theorem LPoint.le_iff {l : ℕ} {x y : LPoint l} :
    x ≤ y ↔ LPoint.equivFin l x ≤ LPoint.equivFin l y := by rfl

/-- Characterization of `x < y` in `LPoint l` via `LPoint.equivFin`. -/
theorem LPoint.lt_iff {l : ℕ} {x y : LPoint l} :
    x < y ↔ LPoint.equivFin l x < LPoint.equivFin l y := by rfl

/-- Cyclic successor `x^▷` in `LPoint l`, wrapping `(l - 1, 1, 1)` to `(0, 0, 0)`. -/
def LPoint.succ {l : ℕ} (x : LPoint l) : LPoint l :=
  (LPoint.equivFin l).symm
    ⟨((LPoint.equivFin l x).val + 1) % (4 * l), Nat.mod_lt _ (by have := x.fst.isLt; omega)⟩

/-- Cyclic predecessor in `LPoint l`, inverse to `LPoint.succ`. -/
def LPoint.pred {l : ℕ} (x : LPoint l) : LPoint l :=
  (LPoint.equivFin l).symm
    ⟨((LPoint.equivFin l x).val + (4 * l - 1)) % (4 * l),
      Nat.mod_lt _ (by have := x.fst.isLt; omega)⟩

@[simp]
theorem LPoint.equivFin_succ {l : ℕ} (x : LPoint l) :
    (LPoint.equivFin l x.succ).val = ((LPoint.equivFin l x).val + 1) % (4 * l) := by
  simp [LPoint.succ]

@[simp]
theorem LPoint.equivFin_pred {l : ℕ} (x : LPoint l) :
    (LPoint.equivFin l x.pred).val = ((LPoint.equivFin l x).val + (4 * l - 1)) % (4 * l) := by
  simp [LPoint.pred]

@[simp]
theorem LPoint.pred_succ {l : ℕ} (x : LPoint l) : x.succ.pred = x := by
  apply (LPoint.equivFin l).injective
  ext
  have hx := (LPoint.equivFin l x).isLt
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; omega)
  simp only [LPoint.equivFin_pred, LPoint.equivFin_succ]
  rw [Nat.mod_add_mod,
    show (LPoint.equivFin l x).val + 1 + (4 * l - 1) = (LPoint.equivFin l x).val + 4 * l by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hx]

@[simp]
theorem LPoint.succ_pred {l : ℕ} (x : LPoint l) : x.pred.succ = x := by
  apply (LPoint.equivFin l).injective
  ext
  have hx := (LPoint.equivFin l x).isLt
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; omega)
  simp only [LPoint.equivFin_succ, LPoint.equivFin_pred]
  rw [Nat.mod_add_mod,
    show (LPoint.equivFin l x).val + (4 * l - 1) + 1 = (LPoint.equivFin l x).val + 4 * l by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- Immediate successor relation `x ⋖ y` in `LPoint l` means `y` has index `index(x) + 1`. -/
theorem LPoint.covBy_iff {l : ℕ} {x y : LPoint l} :
    x ⋖ y ↔ (LPoint.equivFin l x).val + 1 = (LPoint.equivFin l y).val := by
  rw [orderIso_covBy_iff (LPoint.orderIsoFin l), CovBy]
  simp only [LPoint.orderIsoFin_apply, Fin.lt_def]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hlt' : (LPoint.equivFin l x).val + 1 < (LPoint.equivFin l y).val := by omega
    let z : Fin (4 * l) := ⟨(LPoint.equivFin l x).val + 1,
      lt_trans hlt' (LPoint.equivFin l y).isLt⟩
    exact @hno z (by dsimp [z]; omega) (by dsimp [z]; omega)
  · intro heq
    refine ⟨by omega, fun z hxz hzy ↦ ?_⟩
    omega

/-- `LPoint.succ` agrees with `CovBy` for every non-maximum vertex. -/
theorem LPoint.covBy_succ_of_lt {l : ℕ} {x : LPoint l}
    (hx : (LPoint.equivFin l x).val + 1 < 4 * l) : x ⋖ x.succ := by
  rw [LPoint.covBy_iff, LPoint.equivFin_succ, Nat.mod_eq_of_lt hx]

/-- The `α`-partition of `LPoint l` into pairs `{(i, j, 0), (i, j, 1)}`. -/
def LPoint.alphaEquiv (l : ℕ) : (Fin l × Fin 2) × Fin 2 ≃ LPoint l where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun x := ((x.fst, x.snd), x.trd)
  left_inv p := by rcases p with ⟨⟨i, j⟩, c⟩; rfl
  right_inv x := by rcases x with ⟨i, j, c⟩; rfl

@[simp]
theorem LPoint.alphaEquiv_apply (l : ℕ) (i : Fin l) (j c : Fin 2) :
    LPoint.alphaEquiv l ((i, j), c) = ⟨i, j, c⟩ := by rfl

/-- The `β`-partition of `LPoint l` into pairs `{⟨i, j, 1⟩, ⟨i, j, 1⟩.succ}`. -/
def LPoint.betaEquiv (l : ℕ) : (Fin l × Fin 2) × Fin 2 ≃ LPoint l where
  toFun p := if p.2 = 0 then ⟨p.1.1, p.1.2, 1⟩ else LPoint.succ ⟨p.1.1, p.1.2, 1⟩
  invFun x :=
    if x.trd = 1 then ((x.fst, x.snd), 0) else ((x.pred.fst, x.pred.snd), 1)
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, c⟩
    fin_cases c
    · simp
    · have htrd : (LPoint.succ ⟨i, j, 1⟩).trd.val = 0 := by
        rw [lpoint_trd_val, LPoint.equivFin_succ,
          Nat.mod_mod_of_dvd _ ⟨2 * l, by ring⟩, LPoint.equivFin_apply]
        dsimp only
        have h1 : (1 : Fin 2).val = 1 := rfl
        rw [h1]
        omega
      have hne1 : (LPoint.succ ⟨i, j, 1⟩).trd ≠ 1 := by
        intro heq; simp [heq] at htrd
      simp [hne1]
  right_inv x := by
    by_cases hx : x.trd = 1
    · simp only [hx, ↓reduceIte]
      ext <;> simp [hx]
    · have hx0 : x.trd.val = 0 := by have h := x.trd.isLt; omega
      have hpred1 : x.pred.trd = 1 := by
        ext; dsimp
        rw [lpoint_trd_val, LPoint.equivFin_pred, LPoint.equivFin_apply,
          Nat.mod_mod_of_dvd _ ⟨2 * l, by ring⟩]
        have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 x.fst)
        omega
      have hpred_eq : (⟨x.pred.fst, x.pred.snd, 1⟩ : LPoint l) = x.pred := by
        ext <;> simp [hpred1]
      simp [hx, hpred_eq]

@[simp]
theorem LPoint.betaEquiv_zero (l : ℕ) (i : Fin l) (j : Fin 2) :
    LPoint.betaEquiv l ((i, j), 0) = ⟨i, j, 1⟩ := by
  simp [LPoint.betaEquiv]

@[simp]
theorem LPoint.betaEquiv_one (l : ℕ) (i : Fin l) (j : Fin 2) :
    LPoint.betaEquiv l ((i, j), 1) = LPoint.succ ⟨i, j, 1⟩ := by
  simp [LPoint.betaEquiv]

/-- The `γ`-partition of `LPoint l` into pairs `Γ_{i,c} = {(i, 0, c), (i, 1, c)}`. -/
def LPoint.gammaEquiv (l : ℕ) : (Fin l × Fin 2) × Fin 2 ≃ LPoint l where
  toFun p := ⟨p.1.1, p.2, p.1.2⟩
  invFun x := ((x.fst, x.trd), x.snd)
  left_inv p := by rcases p with ⟨⟨i, c⟩, j⟩; rfl
  right_inv x := by rcases x with ⟨i, j, c⟩; rfl

@[simp]
theorem LPoint.gammaEquiv_apply (l : ℕ) (i : Fin l) (c j : Fin 2) :
    LPoint.gammaEquiv l ((i, c), j) = ⟨i, j, c⟩ := by rfl

/-- A 2-colouring `φ : LPoint l → Fin 2` is **`α`-free** if no `α`-pair is monochromatic. -/
def IsAlphaFree {l : ℕ} (φ : LPoint l → Fin 2) : Prop :=
  ∀ i : Fin l, ∀ j : Fin 2, φ ⟨i, j, 0⟩ ≠ φ ⟨i, j, 1⟩

/-- Definitional expansion of `IsAlphaFree`. -/
theorem isAlphaFree_def {l : ℕ} (φ : LPoint l → Fin 2) :
    IsAlphaFree φ = ∀ i : Fin l, ∀ j : Fin 2, φ ⟨i, j, 0⟩ ≠ φ ⟨i, j, 1⟩ := by rfl

@[simp, grind =]
theorem isAlphaFree_iff {l : ℕ} {φ : LPoint l → Fin 2} :
    IsAlphaFree φ ↔ ∀ i : Fin l, ∀ j : Fin 2, φ ⟨i, j, 0⟩ ≠ φ ⟨i, j, 1⟩ := by rfl

/-- A 2-colouring `φ : LPoint l → Fin 2` is **`β`-free** if no `β`-pair is monochromatic. -/
def IsBetaFree {l : ℕ} (φ : LPoint l → Fin 2) : Prop :=
  ∀ i : Fin l, ∀ j : Fin 2, φ ⟨i, j, 1⟩ ≠ φ (LPoint.succ ⟨i, j, 1⟩)

/-- Definitional expansion of `IsBetaFree`. -/
theorem isBetaFree_def {l : ℕ} (φ : LPoint l → Fin 2) :
    IsBetaFree φ = ∀ i : Fin l, ∀ j : Fin 2, φ ⟨i, j, 1⟩ ≠ φ (LPoint.succ ⟨i, j, 1⟩) := by rfl

@[simp, grind =]
theorem isBetaFree_iff {l : ℕ} {φ : LPoint l → Fin 2} :
    IsBetaFree φ ↔ ∀ i : Fin l, ∀ j : Fin 2, φ ⟨i, j, 1⟩ ≠ φ (LPoint.succ ⟨i, j, 1⟩) := by rfl

/-- A 2-colouring `φ : LPoint l → Fin 2` is **`γ`-free** if no `γ`-pair is monochromatic. -/
def IsGammaFree {l : ℕ} (φ : LPoint l → Fin 2) : Prop :=
  ∀ i : Fin l, ∀ c : Fin 2, φ ⟨i, 0, c⟩ ≠ φ ⟨i, 1, c⟩

/-- Definitional expansion of `IsGammaFree`. -/
theorem isGammaFree_def {l : ℕ} (φ : LPoint l → Fin 2) :
    IsGammaFree φ = ∀ i : Fin l, ∀ c : Fin 2, φ ⟨i, 0, c⟩ ≠ φ ⟨i, 1, c⟩ := by rfl

@[simp, grind =]
theorem isGammaFree_iff {l : ℕ} {φ : LPoint l → Fin 2} :
    IsGammaFree φ ↔ ∀ i : Fin l, ∀ c : Fin 2, φ ⟨i, 0, c⟩ ≠ φ ⟨i, 1, c⟩ := by rfl

/-- Number of `α`-twin-pairs of colour `c` under `φ : LPoint l → Fin 2`. -/
def alphaTwinCount {l : ℕ} (φ : LPoint l → Fin 2) (c : Fin 2) : ℕ :=
  (Finset.univ.filter fun p : Fin l × Fin 2 ↦
    φ (LPoint.alphaEquiv l (p, 0)) = c ∧ φ (LPoint.alphaEquiv l (p, 1)) = c).card

/-- Definitional expansion of `alphaTwinCount`. -/
theorem alphaTwinCount_def {l : ℕ} (φ : LPoint l → Fin 2) (c : Fin 2) :
    alphaTwinCount φ c = (Finset.univ.filter fun p : Fin l × Fin 2 ↦
      φ (LPoint.alphaEquiv l (p, 0)) = c ∧ φ (LPoint.alphaEquiv l (p, 1)) = c).card := by rfl

/-- Number of `β`-twin-pairs of colour `c` under `φ : LPoint l → Fin 2`. -/
def betaTwinCount {l : ℕ} (φ : LPoint l → Fin 2) (c : Fin 2) : ℕ :=
  (Finset.univ.filter fun p : Fin l × Fin 2 ↦
    φ (LPoint.betaEquiv l (p, 0)) = c ∧ φ (LPoint.betaEquiv l (p, 1)) = c).card

/-- Definitional expansion of `betaTwinCount`. -/
theorem betaTwinCount_def {l : ℕ} (φ : LPoint l → Fin 2) (c : Fin 2) :
    betaTwinCount φ c = (Finset.univ.filter fun p : Fin l × Fin 2 ↦
      φ (LPoint.betaEquiv l (p, 0)) = c ∧ φ (LPoint.betaEquiv l (p, 1)) = c).card := by rfl

end LPointSection

section BipartiteAndMultipartite

/-- The complete bipartite graph `BG_{l₁, l₂}` with parts `LPoint l₁` and `LPoint l₂`. -/
abbrev BG (l₁ l₂ : ℕ) : SimpleGraph (LPoint l₁ ⊕ LPoint l₂) :=
  completeBipartiteGraph (LPoint l₁) (LPoint l₂)

/-- The complete `h`-partite graph `MG(ls)` with part sizes `4 * ls i`. -/
abbrev MG {h : ℕ} (ls : Fin h → ℕ) : SimpleGraph (Σ i : Fin h, LPoint (ls i)) :=
  completeMultipartiteGraph (fun i : Fin h ↦ LPoint (ls i))

/-- The `α`-decomposition `BD(A₀, A₁)` of `BG l₁ l₂`. -/
def alphaDecomp (l₁ l₂ : ℕ) :
    (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2) → (BG l₁ l₂).Subgraph :=
  bipartitePairFourCycleDecomp (LPoint.alphaEquiv l₁) (LPoint.alphaEquiv l₂)

/-- Definitional expansion of `alphaDecomp`. -/
theorem alphaDecomp_def (l₁ l₂ : ℕ) (q : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2)) :
    alphaDecomp l₁ l₂ q =
      bipartitePairFourCycleDecomp (LPoint.alphaEquiv l₁) (LPoint.alphaEquiv l₂) q := by rfl

/-- The `β`-decomposition `BD(B₀, B₁)` of `BG l₁ l₂`. -/
def betaDecomp (l₁ l₂ : ℕ) :
    (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2) → (BG l₁ l₂).Subgraph :=
  bipartitePairFourCycleDecomp (LPoint.betaEquiv l₁) (LPoint.betaEquiv l₂)

/-- Definitional expansion of `betaDecomp`. -/
theorem betaDecomp_def (l₁ l₂ : ℕ) (q : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2)) :
    betaDecomp l₁ l₂ q =
      bipartitePairFourCycleDecomp (LPoint.betaEquiv l₁) (LPoint.betaEquiv l₂) q := by rfl

/-- A single `4`-cycle piece of the `γ`-decomposition of `BG l₁ l₂`, pairing `Γ_{p.1, p.2}` with
an `α`-pair when `p.1.val = 0` and with a `β`-pair when `p.1.val ≠ 0`. -/
def gammaCycleCopy (l₁ l₂ : ℕ) (q : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2)) :
    Copy (cycleGraph 4) (BG l₁ l₂) :=
  if q.1.1.val = 0 then
    bipartitePairFourCycleCopy (LPoint.gammaEquiv l₁) (LPoint.alphaEquiv l₂) q
  else
    bipartitePairFourCycleCopy (LPoint.gammaEquiv l₁) (LPoint.betaEquiv l₂) q

/-- The `γ`-decomposition of `BG l₁ l₂` (`1 < l₁`). -/
def gammaDecomp (l₁ l₂ : ℕ) :
    (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2) → (BG l₁ l₂).Subgraph :=
  fun q ↦ (gammaCycleCopy l₁ l₂ q).toSubgraph

/-- Definitional expansion of `gammaDecomp`. -/
theorem gammaDecomp_def (l₁ l₂ : ℕ) (q : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2)) :
    gammaDecomp l₁ l₂ q = (gammaCycleCopy l₁ l₂ q).toSubgraph := by rfl

@[simp]
theorem gammaDecomp_eq_alpha (l₁ l₂ : ℕ) {q : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2)}
    (hq : q.1.1.val = 0) :
    gammaDecomp l₁ l₂ q =
      bipartitePairFourCycleDecomp (LPoint.gammaEquiv l₁) (LPoint.alphaEquiv l₂) q := by
  rw [gammaDecomp, gammaCycleCopy, bipartitePairFourCycleDecomp_def]
  simp [hq]

@[simp]
theorem gammaDecomp_eq_beta (l₁ l₂ : ℕ) {q : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2)}
    (hq : q.1.1.val ≠ 0) :
    gammaDecomp l₁ l₂ q =
      bipartitePairFourCycleDecomp (LPoint.gammaEquiv l₁) (LPoint.betaEquiv l₂) q := by
  rw [gammaDecomp, gammaCycleCopy, bipartitePairFourCycleDecomp_def]
  simp [hq]

end BipartiteAndMultipartite

section Anchoring

variable {V ι α : Type*} {G : SimpleGraph V}

/-- Sets `S 0, ..., S (k - 1)` are **homochromatic** under `φ` if their union receives at most
one colour. -/
def AreHomochromatic {k : ℕ} (S : Fin k → Set V) (φ : V → α) : Prop :=
  ∃ c : α, ∀ (j : Fin k) (v : V), v ∈ S j → φ v = c

/-- Definitional expansion of `AreHomochromatic`. -/
theorem areHomochromatic_def {k : ℕ} (S : Fin k → Set V) (φ : V → α) :
    AreHomochromatic S φ = ∃ c : α, ∀ (j : Fin k) (v : V), v ∈ S j → φ v = c := by rfl

@[simp, grind =]
theorem areHomochromatic_iff {k : ℕ} {S : Fin k → Set V} {φ : V → α} :
    AreHomochromatic S φ ↔ ∃ c : α, ∀ (j : Fin k) (v : V), v ∈ S j → φ v = c := by rfl

/-- Sets `S 0, ..., S (k - 1)` are **pairwise heterochromatic** under `φ` if each nonempty `S j`
is monochromatic and distinct `S j₁`, `S j₂` receive distinct colours. -/
def AreHeterochromatic {k : ℕ} (S : Fin k → Set V) (φ : V → α) : Prop :=
  (∀ (j : Fin k) (u v : V), u ∈ S j → v ∈ S j → φ u = φ v) ∧
    ∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ → ∀ (u v : V), u ∈ S j₁ → v ∈ S j₂ → φ u ≠ φ v

/-- Definitional expansion of `AreHeterochromatic`. -/
theorem areHeterochromatic_def {k : ℕ} (S : Fin k → Set V) (φ : V → α) :
    AreHeterochromatic S φ = ((∀ (j : Fin k) (u v : V), u ∈ S j → v ∈ S j → φ u = φ v) ∧
      ∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ → ∀ (u v : V), u ∈ S j₁ → v ∈ S j₂ → φ u ≠ φ v) := by
  rfl

@[simp, grind =]
theorem areHeterochromatic_iff {k : ℕ} {S : Fin k → Set V} {φ : V → α} :
    AreHeterochromatic S φ ↔ (∀ (j : Fin k) (u v : V), u ∈ S j → v ∈ S j → φ u = φ v) ∧
      ∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ → ∀ (u v : V), u ∈ S j₁ → v ∈ S j₂ → φ u ≠ φ v := by
  rfl

/-- A subgraph family `B` is **proto-anchored** to `{S i}_{i : Fin r}` (`0 < r`) if the sets
within each `S i` are pairwise disjoint and there is a unique weak `k`-colouring `ψ` of `B`
making every `S i` heterochromatic and satisfying `ψ (S 0 c) ⊆ {c}`. -/
def IsProtoAnchored {k r : ℕ} (B : ι → G.Subgraph) (S : Fin r → Fin k → Set V) : Prop :=
  0 < k ∧ 0 < r ∧ (∀ i : Fin r, Pairwise (fun c₁ c₂ ↦ Disjoint (S i c₁) (S i c₂))) ∧
    ∃! ψ : V → Fin k, IsWeakDecompColoring B ψ ∧
      (∀ i : Fin r, AreHeterochromatic (S i) ψ) ∧
      ∀ (hr : 0 < r) (c : Fin k) (v : V), v ∈ S ⟨0, hr⟩ c → ψ v = c

/-- Definitional expansion of `IsProtoAnchored`. -/
theorem isProtoAnchored_def {k r : ℕ} (B : ι → G.Subgraph) (S : Fin r → Fin k → Set V) :
    IsProtoAnchored B S = (0 < k ∧ 0 < r ∧
      (∀ i : Fin r, Pairwise (fun c₁ c₂ ↦ Disjoint (S i c₁) (S i c₂))) ∧
      ∃! ψ : V → Fin k, IsWeakDecompColoring B ψ ∧
        (∀ i : Fin r, AreHeterochromatic (S i) ψ) ∧
        ∀ (hr : 0 < r) (c : Fin k) (v : V), v ∈ S ⟨0, hr⟩ c → ψ v = c) := by
  rfl

@[simp, grind =]
theorem isProtoAnchored_iff {k r : ℕ} {B : ι → G.Subgraph} {S : Fin r → Fin k → Set V} :
    IsProtoAnchored B S ↔ 0 < k ∧ 0 < r ∧
      (∀ i : Fin r, Pairwise (fun c₁ c₂ ↦ Disjoint (S i c₁) (S i c₂))) ∧
      ∃! ψ : V → Fin k, IsWeakDecompColoring B ψ ∧
        (∀ i : Fin r, AreHeterochromatic (S i) ψ) ∧
        ∀ (hr : 0 < r) (c : Fin k) (v : V), v ∈ S ⟨0, hr⟩ c → ψ v = c := by
  rfl

/-- A subgraph family `B` is **anchored** to `T : Fin k → Set V` if it is proto-anchored to the
singleton family `(fun _ : Fin 1 ↦ T)`. -/
def IsAnchored {k : ℕ} (B : ι → G.Subgraph) (T : Fin k → Set V) : Prop :=
  IsProtoAnchored B (fun _ : Fin 1 ↦ T)

/-- Definitional expansion of `IsAnchored`. -/
theorem isAnchored_def {k : ℕ} (B : ι → G.Subgraph) (T : Fin k → Set V) :
    IsAnchored B T = IsProtoAnchored B (fun _ : Fin 1 ↦ T) := by rfl

@[simp, grind =]
theorem isAnchored_iff {k : ℕ} {B : ι → G.Subgraph} {T : Fin k → Set V} :
    IsAnchored B T ↔ 0 < k ∧ Pairwise (fun c₁ c₂ ↦ Disjoint (T c₁) (T c₂)) ∧
      ∃! ψ : V → Fin k, IsWeakDecompColoring B ψ ∧ AreHeterochromatic T ψ ∧
        ∀ (c : Fin k) (v : V), v ∈ T c → ψ v = c := by
  simp only [IsAnchored, isProtoAnchored_iff, Nat.zero_lt_one, true_and, Fin.forall_fin_one]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨ψ, ⟨hcol, hhet, h0⟩, huniq⟩
    exact ⟨ψ, ⟨hcol, hhet, fun c v hv ↦ h0 (by decide) c v hv⟩,
      fun φ ⟨h1, h2, h3⟩ ↦ huniq φ ⟨h1, h2, fun _ c v hv ↦ h3 c v hv⟩⟩
  · rintro ⟨ψ, ⟨hcol, hhet, h0⟩, huniq⟩
    exact ⟨ψ, ⟨hcol, hhet, fun _ c v hv ↦ h0 c v hv⟩,
      fun φ ⟨h1, h2, h3⟩ ↦ huniq φ ⟨h1, h2, fun c v hv ↦ h3 (by decide) c v hv⟩⟩

end Anchoring

end Papers.arxiv_2605_14804
