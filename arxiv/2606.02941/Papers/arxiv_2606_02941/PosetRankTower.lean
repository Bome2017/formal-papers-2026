module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Agnew, "On Local Finiteness of
   Modal K4 Algebras", arXiv:2606.02941, https://arxiv.org/abs/2606.02941. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02941.Splitting
public import Mathlib.Logic.Relation
public import Mathlib.Order.RelIso.Basic
public import Mathlib.SetTheory.Ordinal.Rank
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Disjoint Union Frame $D$, Poset Ranks, and Infinite Descending $\Diamond$-Towers

This module formalizes the relational notions, minimal-element rank decomposition, and
tower-to-embedding construction in Section 3 of Gabriel Agnew, *On Local Finiteness of Modal K4
Algebras* (`arXiv:2606.02941`, lines 377–493):

1. **Disjoint union of Kripke frames and the frame $D$**: `DisjointUnionRel`, `FrameDPoint`,
   `frameDRel`, and Definition 3.8 (`IsDFree`).
2. **Well-foundedness, Noetherianity, and finite height**: `strictRel`, `IsFrameWellFounded`,
   `IsFrameNoetherian`, `HasFiniteHeight`, and `isFrameWellFounded_le_iff_wellFoundedLT`.
3. **Poset layer decomposition**: `posetLayer`, `posetLayer_iff_rank_eq`, and
   `exists_strictMono_fin_of_mem_posetLayer`.
4. **Infinite tower intersection**:
   `infinite_tower_inter_posetLayer_nonempty`.
5. **Main embedding lemma**:
   `not_isDFree_of_wellFoundedLT_of_hasInfiniteDiamondTower_of_cover` and
   `not_isFrameWellFounded_or_not_isDFree_of_hasInfiniteDiamondTower`.

## Main declarations

- `Papers.arxiv_2606_02941.DisjointUnionRel`, `Papers.arxiv_2606_02941.FrameDPoint`,
  `Papers.arxiv_2606_02941.frameDRel`, `Papers.arxiv_2606_02941.IsDFree`: disjoint union of
  Kripke frames, frame $D$, and $D$-freeness.
- `Papers.arxiv_2606_02941.strictRel`, `Papers.arxiv_2606_02941.IsFrameWellFounded`,
  `Papers.arxiv_2606_02941.IsFrameNoetherian`, `Papers.arxiv_2606_02941.HasFiniteHeight`:
  order-theoretic Kripke-frame properties.
- `Papers.arxiv_2606_02941.posetLayer`, `Papers.arxiv_2606_02941.posetLayer_iff_rank_eq`,
  `Papers.arxiv_2606_02941.exists_strictMono_fin_of_mem_posetLayer`,
  `Papers.arxiv_2606_02941.infinite_tower_inter_posetLayer_nonempty`,
  `Papers.arxiv_2606_02941.not_isFrameWellFounded_or_not_isDFree_of_hasInfiniteDiamondTower`.

## Source correspondence

Corresponds to `main__3_.tex` (`arXiv:2606.02941`):

- Disjoint union and Definition 3.8 (lines 377–389): `DisjointUnionRel`, `FrameDPoint`,
  `frameDRel`, `IsDFree`.
- Frame order properties (lines 106–112, 391–393): `strictRel`, `IsFrameWellFounded`,
  `IsFrameNoetherian`, `HasFiniteHeight`.
- `\label{claim1}` (lines 409–411): `posetLayer`, `posetLayer_iff_rank_eq`,
  `exists_strictMono_fin_of_mem_posetLayer`.
- `\label{claim2}` (lines 415–428): `infinite_tower_inter_posetLayer_nonempty`.
- `\label{lemma:tower&wf_implies_Dfree}` (lines 430–493):
  `not_isDFree_of_wellFoundedLT_of_hasInfiniteDiamondTower_of_cover`,
  `not_isFrameWellFounded_or_not_isDFree_of_hasInfiniteDiamondTower`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Proposition 3.6).
-/

@[expose] public section

namespace Papers.arxiv_2606_02941

open KripkeFrame ModalAlgebra
open scoped Function

/-! ### Disjoint union of Kripke frames, frame $D$, and $D$-freeness -/

section DisjointUnionAndD

/-- The accessibility relation on the disjoint union $\bigsqcup_{i \in I} (X_i, R_i)$ of a family
of Kripke frames: `(i, x)` relates to `(j, y)` iff `i = j` and `R i x y` (modulo cast). -/
def DisjointUnionRel {I : Type*} {X : I → Type*} (R : ∀ i, X i → X i → Prop)
    (p q : Σ i, X i) : Prop :=
  ∃ h : p.1 = q.1, R q.1 (h ▸ p.2) q.2

lemma disjointUnionRel_def {I : Type*} {X : I → Type*} (R : ∀ i, X i → X i → Prop)
    (p q : Σ i, X i) :
    DisjointUnionRel R p q = (∃ h : p.1 = q.1, R q.1 (h ▸ p.2) q.2) := rfl

lemma disjointUnionRel_iff {I : Type*} {X : I → Type*} {R : ∀ i, X i → X i → Prop}
    {p q : Σ i, X i} :
    DisjointUnionRel R p q ↔ ∃ h : p.1 = q.1, R q.1 (h ▸ p.2) q.2 := Iff.rfl

@[simp, grind =] lemma disjointUnionRel_mk_iff {I : Type*} {X : I → Type*}
    {R : ∀ i, X i → X i → Prop} {i : I} {x y : X i} :
    DisjointUnionRel R ⟨i, x⟩ ⟨i, y⟩ ↔ R i x y :=
  ⟨fun ⟨rfl, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Disjoint union of transitive frames is transitive. -/
instance instIsTransDisjointUnionRel {I : Type*} {X : I → Type*}
    (R : ∀ i, X i → X i → Prop) [∀ i, IsTrans (X i) (R i)] :
    IsTrans (Σ i, X i) (DisjointUnionRel R) where
  trans := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨h₁, hxy⟩ ⟨h₂, hyz⟩
    dsimp only at h₁ h₂ hxy hyz; subst h₁ h₂
    exact ⟨rfl, Trans.trans hxy hyz⟩

/-- Disjoint union of reflexive frames is reflexive. -/
instance instReflDisjointUnionRel {I : Type*} {X : I → Type*}
    (R : ∀ i, X i → X i → Prop) [∀ i, Std.Refl (R i)] :
    Std.Refl (DisjointUnionRel R) where
  refl p := ⟨rfl, Std.Refl.refl p.2⟩

/-- Carrier points of the disjoint union frame $D = \bigsqcup_{n \in \mathbb{N}} (n, \le_n)$. -/
abbrev FrameDPoint : Type := Σ n : ℕ, Fin n

/-- Accessibility relation on $D = \bigsqcup_{n \in \mathbb{N}} (n, \le_n)$. -/
def frameDRel : FrameDPoint → FrameDPoint → Prop :=
  DisjointUnionRel (fun _ : ℕ ↦ (· ≤ ·))

lemma frameDRel_def (p q : FrameDPoint) :
    frameDRel p q = DisjointUnionRel (fun _ : ℕ ↦ (· ≤ ·)) p q := rfl

lemma frameDRel_iff {p q : FrameDPoint} :
    frameDRel p q ↔ p.1 = q.1 ∧ (p.2 : ℕ) ≤ (q.2 : ℕ) := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  constructor <;> rintro ⟨h, hle⟩ <;> dsimp only at h hle <;> subst h <;> exact ⟨rfl, hle⟩

@[simp, grind =] lemma frameDRel_mk_iff {n : ℕ} {x y : Fin n} :
    frameDRel ⟨n, x⟩ ⟨n, y⟩ ↔ x ≤ y :=
  disjointUnionRel_mk_iff

/-- `frameDRel` is transitive. -/
instance instIsTransFrameDRel : IsTrans FrameDPoint frameDRel :=
  instIsTransDisjointUnionRel (fun _ : ℕ ↦ (· ≤ ·))

/-- `frameDRel` is reflexive. -/
instance instReflFrameDRel : Std.Refl frameDRel :=
  instReflDisjointUnionRel (fun _ : ℕ ↦ (· ≤ ·))

/-- A Kripke frame `(X, R)` is **$D$-free** (`IsDFree R`) if $D$ does not embed as a relational
substructure of the reflexive closure `(X, Relation.ReflGen R)`. -/
def IsDFree {X : Type*} (R : X → X → Prop) : Prop :=
  IsEmpty (frameDRel ↪r Relation.ReflGen R)

lemma isDFree_def {X : Type*} (R : X → X → Prop) :
    IsDFree R = IsEmpty (frameDRel ↪r Relation.ReflGen R) := rfl

lemma isDFree_iff {X : Type*} {R : X → X → Prop} :
    IsDFree R ↔ ¬ Nonempty (frameDRel ↪r Relation.ReflGen R) :=
  not_nonempty_iff.symm

@[simp, grind =] theorem isDFree_reflGen_iff {X : Type*} {R : X → X → Prop} :
    IsDFree (Relation.ReflGen R) ↔ IsDFree R := by
  rw [isDFree_def, isDFree_def, @Relation.reflGen_eq_self _ (Relation.ReflGen R)
    ⟨fun _ ↦ Relation.ReflGen.refl⟩]

end DisjointUnionAndD

/-! ### Strict part, well-foundedness, Noetherianity, and finite height -/

section FrameOrderConditions

/-- Strict part `strictRel R x y` of a binary relation `R`, holding iff `R x y ∧ ¬ R y x`. -/
def strictRel {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ¬ R y x

lemma strictRel_def {X : Type*} (R : X → X → Prop) (x y : X) :
    strictRel R x y = (R x y ∧ ¬ R y x) := rfl

lemma strictRel_iff {X : Type*} {R : X → X → Prop} {x y : X} :
    strictRel R x y ↔ R x y ∧ ¬ R y x := Iff.rfl

@[simp, grind =] theorem strictRel_reflGen_iff {X : Type*} {R : X → X → Prop} {x y : X} :
    strictRel (Relation.ReflGen R) x y ↔ strictRel R x y := by
  simp only [strictRel_iff, Relation.reflGen_iff]
  refine ⟨?_, fun ⟨hxy, hnyx⟩ ↦ ⟨Or.inr hxy, by rintro (rfl | hyx) <;> exact hnyx ‹_›⟩⟩
  rintro ⟨rfl | hxy, hnyx⟩
  · exact False.elim (hnyx (Or.inl rfl))
  · exact ⟨hxy, fun hyx ↦ hnyx (Or.inr hyx)⟩

/-- If `R` is transitive, then `strictRel R` is transitive. -/
instance instIsTransStrictRel {X : Type*} (R : X → X → Prop) [IsTrans X R] :
    IsTrans X (strictRel R) where
  trans _ _ _ hxy hyz := ⟨Trans.trans hxy.1 hyz.1, fun hzx ↦ hxy.2 (Trans.trans hyz.1 hzx)⟩

/-- `strictRel R` is always irreflexive. -/
instance instIrreflStrictRel {X : Type*} (R : X → X → Prop) : Std.Irrefl (strictRel R) where
  irrefl _ h := h.2 h.1

lemma strictRel_le_iff_lt {X : Type*} [Preorder X] {x y : X} :
    strictRel (fun a b : X ↦ a ≤ b) x y ↔ x < y :=
  lt_iff_le_not_ge.symm

/-- A Kripke frame `(X, R)` is **well-founded** (`IsFrameWellFounded R`) if its strict part
`strictRel R` admits no infinite descending chain. -/
def IsFrameWellFounded {X : Type*} (R : X → X → Prop) : Prop :=
  WellFounded (strictRel R)

lemma isFrameWellFounded_def {X : Type*} (R : X → X → Prop) :
    IsFrameWellFounded R = WellFounded (strictRel R) := rfl

lemma isFrameWellFounded_iff {X : Type*} {R : X → X → Prop} :
    IsFrameWellFounded R ↔ WellFounded (strictRel R) := Iff.rfl

@[simp, grind =] theorem isFrameWellFounded_reflGen_iff {X : Type*} {R : X → X → Prop} :
    IsFrameWellFounded (Relation.ReflGen R) ↔ IsFrameWellFounded R := by
  simp only [isFrameWellFounded_def, show strictRel (Relation.ReflGen R) = strictRel R from
    funext fun _ ↦ funext fun _ ↦ propext strictRel_reflGen_iff]

/-- A Kripke frame `(X, R)` is **Noetherian** (`IsFrameNoetherian R`) if its strict part
`strictRel R` is converse well-founded (admits no infinite ascending chain). -/
def IsFrameNoetherian {X : Type*} (R : X → X → Prop) : Prop :=
  WellFounded (fun x y ↦ strictRel R y x)

lemma isFrameNoetherian_def {X : Type*} (R : X → X → Prop) :
    IsFrameNoetherian R = WellFounded (fun x y ↦ strictRel R y x) := rfl

lemma isFrameNoetherian_iff {X : Type*} {R : X → X → Prop} :
    IsFrameNoetherian R ↔ WellFounded (fun x y ↦ strictRel R y x) := Iff.rfl

@[simp, grind =] theorem isFrameNoetherian_reflGen_iff {X : Type*} {R : X → X → Prop} :
    IsFrameNoetherian (Relation.ReflGen R) ↔ IsFrameNoetherian R := by
  simp only [isFrameNoetherian_def,
    show (fun x y ↦ strictRel (Relation.ReflGen R) y x) = (fun x y ↦ strictRel R y x) from
      funext fun _ ↦ funext fun _ ↦ propext strictRel_reflGen_iff]

/-- A Kripke frame `(X, R)` has **finite height** (`HasFiniteHeight R`) if there is a finite
upper bound `N : ℕ` on the length of strict `strictRel R`-chains. -/
def HasFiniteHeight {X : Type*} (R : X → X → Prop) : Prop :=
  ∃ N : ℕ, ∀ f : Fin N → X, ¬ (∀ i j : Fin N, i < j → strictRel R (f i) (f j))

lemma hasFiniteHeight_def {X : Type*} (R : X → X → Prop) :
    HasFiniteHeight R =
      (∃ N : ℕ, ∀ f : Fin N → X, ¬ (∀ i j : Fin N, i < j → strictRel R (f i) (f j))) := rfl

lemma hasFiniteHeight_iff {X : Type*} {R : X → X → Prop} :
    HasFiniteHeight R ↔
      ∃ N : ℕ, ∀ f : Fin N → X, ¬ (∀ i j : Fin N, i < j → strictRel R (f i) (f j)) := Iff.rfl

@[simp, grind =] theorem hasFiniteHeight_reflGen_iff {X : Type*} {R : X → X → Prop} :
    HasFiniteHeight (Relation.ReflGen R) ↔ HasFiniteHeight R := by
  simp only [hasFiniteHeight_def, strictRel_reflGen_iff]

/-- On a poset `(X, ≤)`, `IsFrameWellFounded (· ≤ ·)` coincides with `WellFoundedLT X`. -/
theorem isFrameWellFounded_le_iff_wellFoundedLT {X : Type*} [PartialOrder X] :
    IsFrameWellFounded (fun x y : X ↦ x ≤ y) ↔ WellFoundedLT X := by
  rw [isFrameWellFounded_def, show strictRel (fun x y : X ↦ x ≤ y) = (· < ·) from
    funext fun _ ↦ funext fun _ ↦ propext strictRel_le_iff_lt]

end FrameOrderConditions

/-! ### Minimal-element layers and ordinal rank (Lemma 3.10) -/

section PosetLayers

/-- Inductive minimal-element layers $M_{n+1}$ of a strict relation `lt`: `posetLayer lt 0` is
the set of `lt`-minimal elements, and `posetLayer lt (n + 1)` is the set of minimal elements
outside `⋃ j ≤ n, posetLayer lt j`. -/
def posetLayer {X : Type*} (lt : X → X → Prop) (n : ℕ) : Set X :=
  (Nat.rec (motive := fun _ ↦ Set X × Set X)
    ({x | ∀ y, ¬ lt y x}, {x | ∀ y, ¬ lt y x})
    (fun _ ih ↦ ({x | x ∉ ih.2 ∧ ∀ y, lt y x → y ∈ ih.2},
      ih.2 ∪ {x | x ∉ ih.2 ∧ ∀ y, lt y x → y ∈ ih.2})) n).1

private lemma mem_posetLayerCumul_iff {X : Type*} (lt : X → X → Prop) (n : ℕ) (x : X) :
    x ∈ (Nat.rec (motive := fun _ ↦ Set X × Set X)
      ({x | ∀ y, ¬ lt y x}, {x | ∀ y, ¬ lt y x})
      (fun _ ih ↦ ({x | x ∉ ih.2 ∧ ∀ y, lt y x → y ∈ ih.2},
        ih.2 ∪ {x | x ∉ ih.2 ∧ ∀ y, lt y x → y ∈ ih.2})) n).2 ↔
      ∃ j ≤ n, x ∈ posetLayer lt j := by
  induction n with
  | zero =>
    change x ∈ {x | ∀ y, ¬ lt y x} ↔ ∃ j ≤ 0, x ∈ posetLayer lt j
    simp [posetLayer]
  | succ k ih =>
    simp only [Set.mem_union, posetLayer, Nat.le_succ_iff]
    constructor
    · rintro (hx | hx)
      · obtain ⟨j, hj, hxj⟩ := ih.mp hx; exact ⟨j, Or.inl hj, hxj⟩
      · exact ⟨k + 1, Or.inr rfl, hx⟩
    · rintro ⟨j, hj | rfl, hxj⟩
      · exact Or.inl (ih.mpr ⟨j, hj, hxj⟩)
      · exact Or.inr hxj

lemma posetLayer_zero {X : Type*} (lt : X → X → Prop) :
    posetLayer lt 0 = {x | ∀ y, ¬ lt y x} := rfl

lemma posetLayer_succ {X : Type*} (lt : X → X → Prop) (n : ℕ) :
    posetLayer lt (n + 1) =
      {x | (∀ j ≤ n, x ∉ posetLayer lt j) ∧ ∀ y, lt y x → ∃ j ≤ n, y ∈ posetLayer lt j} := by
  ext x
  change (x ∉ (Nat.rec (motive := fun _ ↦ Set X × Set X) _ _ n).2 ∧
    ∀ y, lt y x → y ∈ (Nat.rec (motive := fun _ ↦ Set X × Set X) _ _ n).2) ↔ _
  simp only [mem_posetLayerCumul_iff, Set.mem_ofPred_eq]; push Not; rfl

@[simp, grind =] lemma mem_posetLayer_zero_iff {X : Type*} {lt : X → X → Prop} {x : X} :
    x ∈ posetLayer lt 0 ↔ ∀ y, ¬ lt y x := Iff.rfl

@[simp, grind =] lemma mem_posetLayer_succ_iff {X : Type*} {lt : X → X → Prop} {n : ℕ} {x : X} :
    x ∈ posetLayer lt (n + 1) ↔
      (∀ j ≤ n, x ∉ posetLayer lt j) ∧ ∀ y, lt y x → ∃ j ≤ n, y ∈ posetLayer lt j := by
  rw [posetLayer_succ]; rfl

/-- Distinct minimal-element layers are pairwise disjoint. -/
theorem pairwise_disjoint_posetLayer {X : Type*} (lt : X → X → Prop) :
    Pairwise (Disjoint on posetLayer lt) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this lt hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Function.onFun, Set.disjoint_left]
  exact fun x hxi hxk ↦ (mem_posetLayer_succ_iff.mp hxk).1 i (Nat.lt_succ_iff.mp hlt) hxi

/-- An element of `posetLayer lt (n + 1)` has an immediate `lt`-predecessor in
`posetLayer lt n`. -/
theorem exists_lt_mem_posetLayer_of_mem_posetLayer_succ {X : Type*} (lt : X → X → Prop)
    {n : ℕ} {x : X} (hx : x ∈ posetLayer lt (n + 1)) :
    ∃ y, lt y x ∧ y ∈ posetLayer lt n := by
  obtain ⟨hnot, hpred⟩ := mem_posetLayer_succ_iff.mp hx
  have hxn : x ∉ posetLayer lt n := hnot n le_rfl
  cases n with
  | zero =>
    rw [mem_posetLayer_zero_iff, not_forall_not] at hxn
    obtain ⟨y, hyx⟩ := hxn
    obtain ⟨j, hj, hyj⟩ := hpred y hyx
    exact ⟨y, hyx, Nat.le_zero.mp hj ▸ hyj⟩
  | succ m =>
    rw [mem_posetLayer_succ_iff, not_and] at hxn
    have hfail := hxn (fun j hj ↦ hnot j (Nat.le_succ_of_le hj))
    push Not at hfail
    obtain ⟨y, hyx, hy_not⟩ := hfail
    obtain ⟨j, hj, hyj⟩ := hpred y hyx
    have hjm : j = m + 1 := by
      by_contra hne
      exact hy_not j (Nat.lt_succ_iff.mp (lt_of_le_of_ne hj hne)) hyj
    exact ⟨y, hyx, hjm ▸ hyj⟩

/-- In a well-founded poset `(X, ≤)`, `posetLayer (· < ·) n` equals the set of elements of
ordinal rank `n`. -/
theorem posetLayer_iff_rank_eq {X : Type*} [PartialOrder X] [WellFoundedLT X]
    {n : ℕ} {x : X} :
    x ∈ posetLayer (· < ·) n ↔ WellFounded.rank (α := X) (· < ·) x = (n : Ordinal) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases n with
    | zero =>
      rw [mem_posetLayer_zero_iff, Nat.cast_zero]
      refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
      · rw [← le_zero_iff, WellFounded.rank_eq]
        exact Ordinal.iSup_le fun b ↦ absurd b.2 (h b.1)
      · have hlt := WellFounded.rank_lt_of_rel (r := (· < ·)) hy
        rw [h] at hlt
        exact absurd hlt (not_lt_of_ge zero_le)
    | succ k =>
      rw [mem_posetLayer_succ_iff]
      refine ⟨fun ⟨hnot, hpred⟩ ↦ ?_, fun h ↦ ⟨fun j hj hmem ↦ ?_, fun y hy ↦ ?_⟩⟩
      · have hle : WellFounded.rank (α := X) (· < ·) x ≤ ((k + 1 : ℕ) : Ordinal) := by
          rw [WellFounded.rank_eq]
          refine Ordinal.iSup_le fun b ↦ ?_
          obtain ⟨j, hj, hbj⟩ := hpred b.1 b.2
          rw [(ih j (Nat.lt_succ_of_le hj)).mp hbj, Order.succ_eq_add_one, ← Nat.cast_succ]
          exact Nat.cast_le.mpr (Nat.succ_le_succ hj)
        refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
        obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp (hlt.trans (Ordinal.natCast_lt_omega0 (k + 1)))
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hj ▸ hlt))
        exact hnot j hjk ((ih j (Nat.lt_succ_of_le hjk)).mpr hj)
      · have hxj := (ih j (Nat.lt_succ_of_le hj)).mp hmem
        rw [h] at hxj
        have : k + 1 = j := Nat.cast_inj.mp hxj
        omega
      · have hlt : WellFounded.rank (α := X) (· < ·) y < ((k + 1 : ℕ) : Ordinal) := by
          rw [← h]; exact WellFounded.rank_lt_of_rel (r := (· < ·)) hy
        obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp (hlt.trans (Ordinal.natCast_lt_omega0 (k + 1)))
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hj ▸ hlt))
        exact ⟨j, hjk, (ih j (Nat.lt_succ_of_le hjk)).mpr hj⟩

/-- From any element `x ∈ posetLayer (· < ·) r` with `n ≤ r`, we can extract a strictly
increasing chain of length `n + 1` ending at `x` whose `i`-th entry lies in
`posetLayer (· < ·) (r - n + i)`. -/
theorem exists_strictMono_fin_of_mem_posetLayer {X : Type*} [PartialOrder X]
    {r n : ℕ} (hnr : n ≤ r) {x : X} (hx : x ∈ posetLayer (· < ·) r) :
    ∃ c : Fin (n + 1) → X, StrictMono c ∧ c (Fin.last n) = x ∧
      ∀ i : Fin (n + 1), c i ∈ posetLayer (· < ·) (r - n + i.1) := by
  induction n generalizing r x with
  | zero =>
    refine ⟨fun _ ↦ x, fun a b hab ↦ absurd hab (by omega), rfl, fun i ↦ ?_⟩
    simpa [Fin.eq_zero i] using hx
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    obtain ⟨y, hyx, hy⟩ := exists_lt_mem_posetLayer_of_mem_posetLayer_succ (· < ·) hx
    obtain ⟨c', hc', hlast, hlayer⟩ := ih (Nat.le_of_succ_le_succ hnr) hy
    let c : Fin (m + 2) → X := fun i ↦ if h : i.1 < m + 1 then c' ⟨i.1, h⟩ else x
    refine ⟨c, ?_, ?_, ?_⟩
    · intro a b hab
      have hlt : a.1 < b.1 := hab
      have hblt : b.1 < m + 2 := b.isLt
      dsimp only [c]
      split_ifs with ha hb <;> try omega
      · exact hc' hab
      · exact lt_of_le_of_lt (hc'.monotone (Fin.le_last ⟨a.1, ha⟩)) (hlast.symm ▸ hyx)
    · dsimp only [c]
      split_ifs with h
      · exact absurd h (by simp [Fin.last])
      · rfl
    · intro i
      dsimp only [c]
      split_ifs with hi
      · have hidx : k - m + i.1 = k + 1 - (m + 1) + i.1 := by omega
        exact hidx ▸ hlayer ⟨i.1, hi⟩
      · have hilt : i.1 < m + 2 := i.isLt
        have hidx : k + 1 - (m + 1) + i.1 = k + 1 := by omega
        exact hidx ▸ hx

end PosetLayers

/-! ### Tower intersections with poset layers (Lemma 3.11) -/

section TowerLayerIntersection

private lemma diamondTower_ofSet_symm_nonempty {W : Type*} {R : W → W → Prop}
    {T : ℕ → ComplexAlgebra R} (hT : IsDiamondTower T) (i : ℕ) :
    (ComplexAlgebra.ofSet.symm (T i)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  apply hT.ne_bot i
  rw [← ComplexAlgebra.ofSet.apply_symm_apply (T i), hemp, ComplexAlgebra.ofSet_bot]

private lemma diamondTower_ofSet_symm_pairwise_disjoint {W : Type*} {R : W → W → Prop}
    {T : ℕ → ComplexAlgebra R} (hT : IsDiamondTower T) :
    Pairwise (Disjoint on fun i ↦ ComplexAlgebra.ofSet.symm (T i)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have hmem : x ∈ ComplexAlgebra.ofSet.symm (T i ⊓ T j) := by
    rw [ComplexAlgebra.ofSet_symm_inf]; exact ⟨hxi, hxj⟩
  rwa [disjoint_iff.mp (hT.pairwise_disjoint hij), ComplexAlgebra.ofSet_symm_bot] at hmem

private lemma diamondTower_not_le_of_lt {X : Type*} [PartialOrder X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    {i j : ℕ} (hij : i < j) {x y : X}
    (hx : x ∈ ComplexAlgebra.ofSet.symm (T i))
    (hy : y ∈ ComplexAlgebra.ofSet.symm (T j)) : ¬ x ≤ y := by
  intro hxy
  have hbot : x ∈ (⊥ : ComplexAlgebra (fun x y : X ↦ x ≤ y)) := by
    rw [← disjoint_iff.mp (hT.disjoint_diamond_of_lt hij), ComplexAlgebra.mem_inf_iff]
    exact ⟨ComplexAlgebra.mem_ofSet_symm_iff.mp hx,
      ComplexAlgebra.mem_diamond_iff.mpr ⟨y, ComplexAlgebra.mem_ofSet_symm_iff.mp hy, hxy⟩⟩
  exact ComplexAlgebra.mem_bot_iff.mp hbot

private lemma diamondTower_exists_mem_rank_ge {X : Type*} [PartialOrder X] [WellFoundedLT X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T) :
    ∀ k m : ℕ, ∃ x ∈ ComplexAlgebra.ofSet.symm (T m),
      (k : Ordinal) ≤ WellFounded.rank (α := X) (· < ·) x
  | 0, m =>
    let ⟨x, hx⟩ := diamondTower_ofSet_symm_nonempty hT m
    ⟨x, hx, by simp⟩
  | k + 1, m => by
    obtain ⟨y, hy, hrank⟩ := diamondTower_exists_mem_rank_ge hT k (m + 1)
    obtain ⟨x, hxT, hyx⟩ := ComplexAlgebra.mem_diamond_iff.mp
      (hT.succ_le_diamond m (ComplexAlgebra.mem_ofSet_symm_iff.mp hy))
    have hx := ComplexAlgebra.mem_ofSet_symm_iff.mpr hxT
    have hne : y ≠ x := by
      rintro rfl
      exact Set.disjoint_left.mp
        (diamondTower_ofSet_symm_pairwise_disjoint hT (Nat.ne_of_gt (Nat.lt_succ_self m))) hy hx
    have hrank_x : (k : Ordinal) < WellFounded.rank (α := X) (· < ·) x :=
      lt_of_le_of_lt hrank (WellFounded.rank_lt_of_rel (r := (· < ·)) (lt_of_le_of_ne hyx hne))
    refine ⟨x, hx, ?_⟩
    rw [Nat.cast_succ, ← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hrank_x

/-- In a well-founded poset whose complex algebra admits a covering infinite descending
$\Diamond$-tower `T`, every minimal-element layer `posetLayer (· < ·) n` intersects infinitely
many tower layers `T j`. -/
theorem infinite_tower_inter_posetLayer_nonempty {X : Type*} [PartialOrder X] [WellFoundedLT X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ) (n : ℕ) :
    {j : ℕ | (ComplexAlgebra.ofSet.symm (T j) ∩ posetLayer (· < ·) n).Nonempty}.Infinite := by
  let tSet : ℕ → Set X := fun j ↦ ComplexAlgebra.ofSet.symm (T j)
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  let m : ℕ := B + 1
  have hm : ∀ j ≥ m, Disjoint (tSet j) (posetLayer (· < ·) n) := by
    intro j hj
    rw [Set.disjoint_left]
    exact fun x hxj hxn ↦ by have hjB : j ≤ B := hB ⟨x, hxj, hxn⟩; omega
  let Y : Set X := {x | (∀ i < n, x ∉ posetLayer (· < ·) i) ∧ ∀ j < m, x ∉ tSet j}
  have hYne : Y.Nonempty := by
    obtain ⟨x, hxm, hrank⟩ := diamondTower_exists_mem_rank_ge hT n m
    refine ⟨x, fun i hi hxi ↦ ?_, fun j hj hxj ↦ Set.disjoint_left.mp
      (diamondTower_ofSet_symm_pairwise_disjoint hT (Nat.ne_of_lt hj)) hxj hxm⟩
    rw [posetLayer_iff_rank_eq.mp hxi] at hrank
    have : n ≤ i := Nat.cast_le.mp hrank
    omega
  obtain ⟨y, hyY, hymin⟩ := WellFounded.has_min (inferInstance : WellFoundedLT X) Y hYne
  obtain ⟨l, hyl⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ y)
  have hml : m ≤ l := not_lt.mp fun hlt ↦ hyY.2 l hlt hyl
  have hy_lt : ∀ z < y, ∃ i < n, z ∈ posetLayer (· < ·) i := by
    intro z hzy
    by_contra hnone; push Not at hnone
    exact hymin z ⟨hnone, fun j hj hzj ↦
      diamondTower_not_le_of_lt hT (lt_of_lt_of_le hj hml) hzj hyl hzy.le⟩ hzy
  apply Set.disjoint_left.mp (hm l hml) hyl
  cases n with
  | zero =>
    rw [mem_posetLayer_zero_iff]
    exact fun z hzy ↦ by obtain ⟨i, hi, _⟩ := hy_lt z hzy; omega
  | succ k =>
    rw [mem_posetLayer_succ_iff]
    refine ⟨fun i hi ↦ hyY.1 i (Nat.lt_succ_of_le hi), fun z hzy ↦ ?_⟩
    obtain ⟨i, hi, hzi⟩ := hy_lt z hzy
    exact ⟨i, Nat.lt_succ_iff.mp hi, hzi⟩

end TowerLayerIntersection

/-! ### Embedding $D$ from a tower on a well-founded poset (Lemma 3.12) -/

section TowerWellFoundedImpliesNotDFree

private lemma exists_ge_of_infinite_nat {S : Set ℕ} (hS : S.Infinite) (n : ℕ) :
    ∃ j ∈ S, n ≤ j := by
  by_contra h; push Not at h
  exact hS ((Set.finite_lt_nat n).subset fun j hj ↦ h j hj)

private def towerLayerIdx : ℕ → ℕ
  | 0 => 0
  | n + 1 => towerLayerIdx n + n + 2

private lemma le_towerLayerIdx (n : ℕ) : n ≤ towerLayerIdx n := by
  induction n with | zero => exact le_rfl | succ n ih => simp only [towerLayerIdx]; omega

private lemma towerLayerIdx_mono : Monotone towerLayerIdx :=
  monotone_nat_of_le_succ fun n ↦ by simp only [towerLayerIdx]; omega

private lemma towerLayerIdx_lt_sub_succ (n : ℕ) :
    towerLayerIdx n < towerLayerIdx (n + 1) - (n + 1) := by
  simp only [towerLayerIdx]; omega

private structure EmbeddingState {X : Type*} [Preorder X] (lt : X → X → Prop)
    (towerIdx : X → ℕ) (n : ℕ) : Type _ where
  c : Fin (n + 1) → X
  hc : StrictMono c
  hlayer : ∀ i : Fin (n + 1), c i ∈ posetLayer lt (towerLayerIdx n - n + i.1)
  tb : ℕ
  htb : ∀ i : Fin (n + 1), towerIdx (c i) < tb

private noncomputable def coverTowerIdx {X : Type*} [LE X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)}
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ) (x : X) : ℕ :=
  Classical.choose (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x))

private lemma mem_of_coverTowerIdx {X : Type*} [LE X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)}
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ) (x : X) :
    x ∈ ComplexAlgebra.ofSet.symm (T (coverTowerIdx hcov x)) :=
  Classical.choose_spec (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x))

private lemma coverTowerIdx_eq_of_mem {X : Type*} [LE X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ) {x : X} {j : ℕ}
    (hx : x ∈ ComplexAlgebra.ofSet.symm (T j)) : coverTowerIdx hcov x = j := by
  by_contra hne
  exact Set.disjoint_left.mp (diamondTower_ofSet_symm_pairwise_disjoint hT hne)
    (mem_of_coverTowerIdx hcov x) hx

private noncomputable def baseEmbeddingState {X : Type*} [PartialOrder X] [WellFoundedLT X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ) :
    EmbeddingState (X := X) (· < ·) (coverTowerIdx hcov) 0 :=
  let hmem := Classical.choose_spec (infinite_tower_inter_posetLayer_nonempty hT hcov 0).nonempty
  let x := Classical.choose hmem
  { c := fun _ ↦ x
    hc := fun a b hab ↦ absurd hab (by omega)
    hlayer := fun i ↦ by simpa [Fin.eq_zero i, towerLayerIdx] using (Classical.choose_spec hmem).2
    tb := 1 + coverTowerIdx hcov x
    htb := fun _ ↦ Nat.lt_one_add_iff.mpr le_rfl }

private noncomputable def nextLayerPair {X : Type*} [PartialOrder X] [WellFoundedLT X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ)
    (n tb : ℕ) : ℕ × X :=
  let hex := exists_ge_of_infinite_nat
    (infinite_tower_inter_posetLayer_nonempty hT hcov (towerLayerIdx (n + 1))) tb
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex).1)

private lemma nextLayerPair_spec {X : Type*} [PartialOrder X] [WellFoundedLT X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ) (n tb : ℕ) :
    tb ≤ (nextLayerPair hT hcov n tb).1 ∧
      (nextLayerPair hT hcov n tb).2 ∈
        ComplexAlgebra.ofSet.symm (T (nextLayerPair hT hcov n tb).1) ∧
      (nextLayerPair hT hcov n tb).2 ∈ posetLayer (· < ·) (towerLayerIdx (n + 1)) :=
  let hj := Classical.choose_spec (exists_ge_of_infinite_nat
    (infinite_tower_inter_posetLayer_nonempty hT hcov (towerLayerIdx (n + 1))) tb)
  let hz := Classical.choose_spec hj.1
  ⟨hj.2, hz.1, hz.2⟩

private noncomputable def stepEmbeddingState {X : Type*} [PartialOrder X] [WellFoundedLT X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ)
    (n : ℕ) (s : EmbeddingState (X := X) (· < ·) (coverTowerIdx hcov) n) :
    EmbeddingState (X := X) (· < ·) (coverTowerIdx hcov) (n + 1) :=
  let hchain := exists_strictMono_fin_of_mem_posetLayer (le_towerLayerIdx (n + 1))
    (nextLayerPair_spec hT hcov n s.tb).2.2
  let c' := Classical.choose hchain
  let hc' := Classical.choose_spec hchain
  { c := c'
    hc := hc'.1
    hlayer := hc'.2.2
    tb := max s.tb (1 + Finset.univ.sup fun q ↦ coverTowerIdx hcov (c' q))
    htb := fun q ↦ lt_of_lt_of_le
      (Nat.lt_one_add_iff.mpr (Finset.le_sup (f := fun r ↦ coverTowerIdx hcov (c' r))
        (Finset.mem_univ q)))
      (le_max_right _ _) }

private lemma stepEmbeddingState_tb_le_coverTowerIdx_last {X : Type*} [PartialOrder X]
    [WellFoundedLT X] {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ)
    (n : ℕ) (s : EmbeddingState (X := X) (· < ·) (coverTowerIdx hcov) n) :
    s.tb ≤ coverTowerIdx hcov ((stepEmbeddingState hT hcov n s).c (Fin.last (n + 1))) := by
  let hp := nextLayerPair_spec hT hcov n s.tb
  let hchain := exists_strictMono_fin_of_mem_posetLayer (le_towerLayerIdx (n + 1)) hp.2.2
  have hlast : (stepEmbeddingState hT hcov n s).c (Fin.last (n + 1)) =
      (nextLayerPair hT hcov n s.tb).2 := (Classical.choose_spec hchain).2.1
  rw [hlast, coverTowerIdx_eq_of_mem hT hcov hp.2.1]
  exact hp.1

private noncomputable def towerEmbeddingSeq {X : Type*} [PartialOrder X] [WellFoundedLT X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ) :
    ∀ n : ℕ, EmbeddingState (X := X) (· < ·) (coverTowerIdx hcov) n
  | 0 => baseEmbeddingState hT hcov
  | n + 1 => stepEmbeddingState hT hcov n (towerEmbeddingSeq hT hcov n)

/-- On a well-founded poset `(X, ≤)`, if `ComplexAlgebra (· ≤ ·)` contains a covering infinite
descending $\Diamond$-tower, then `(X, ≤)` is not $D$-free. -/
theorem not_isDFree_of_wellFoundedLT_of_hasInfiniteDiamondTower_of_cover
    {X : Type*} [PartialOrder X] [WellFoundedLT X]
    {T : ℕ → ComplexAlgebra (fun x y : X ↦ x ≤ y)} (hT : IsDiamondTower T)
    (hcov : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)) = Set.univ) :
    ¬ IsDFree (fun x y : X ↦ x ≤ y) := by
  let seq := towerEmbeddingSeq hT hcov
  have htb_mono : ∀ {k l : ℕ}, k ≤ l → (seq k).tb ≤ (seq l).tb := by
    intro k l hkl
    induction l with
    | zero => rw [Nat.le_zero.mp hkl]
    | succ l ih =>
      rcases Nat.eq_or_lt_of_le hkl with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)
  have hnot_le_of_lt : ∀ {k l : ℕ}, k < l →
      ∀ (p : Fin (k + 1)) (q : Fin (l + 1)), ¬ ((seq k).c p ≤ (seq l).c q) := by
    intro k l hkl p q hle
    obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have hxz := hle.trans ((seq (l' + 1)).hc.monotone (Fin.le_last q))
    have hij := lt_of_lt_of_le ((seq k).htb p)
      ((htb_mono (Nat.lt_succ_iff.mp hkl)).trans
        (stepEmbeddingState_tb_le_coverTowerIdx_last hT hcov l' (seq l')))
    exact diamondTower_not_le_of_lt hT hij
      (mem_of_coverTowerIdx hcov _) (mem_of_coverTowerIdx hcov _) hxz
  have hnot_ge_of_lt : ∀ {k l : ℕ}, k < l →
      ∀ (p : Fin (k + 1)) (q : Fin (l + 1)), ¬ ((seq l).c q ≤ (seq k).c p) := by
    intro k l hkl p q hle
    obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have hlayer_p : towerLayerIdx k - k + p.1 ≤ towerLayerIdx l' := by
      have hp := Nat.le_of_lt_succ p.isLt; have hk := le_towerLayerIdx k
      have hm := towerLayerIdx_mono (Nat.lt_succ_iff.mp hkl); omega
    have hlayer_lt : towerLayerIdx k - k + p.1 < towerLayerIdx (l' + 1) - (l' + 1) + q.1 :=
      lt_of_le_of_lt hlayer_p
        (lt_of_lt_of_le (towerLayerIdx_lt_sub_succ l') (Nat.le_add_right _ _))
    have hrank_lt : WellFounded.rank (α := X) (· < ·) ((seq k).c p) <
        WellFounded.rank (α := X) (· < ·) ((seq (l' + 1)).c q) := by
      rw [posetLayer_iff_rank_eq.mp ((seq k).hlayer p),
        posetLayer_iff_rank_eq.mp ((seq (l' + 1)).hlayer q)]
      exact Nat.cast_lt.mpr hlayer_lt
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hrank_lt; exact lt_irrefl _ hrank_lt
    · exact lt_asymm hrank_lt (WellFounded.rank_lt_of_rel (r := (· < ·)) hlt)
  let f : FrameDPoint → X := fun p ↦ match p with
    | ⟨0, q⟩ => Fin.elim0 q | ⟨n + 1, q⟩ => (seq n).c q
  have hmap : ∀ {a b : FrameDPoint},
      Relation.ReflGen (fun x y : X ↦ x ≤ y) (f a) (f b) ↔ frameDRel a b := by
    intro a b
    rcases a with ⟨_ | n₁, q₁⟩
    · exact Fin.elim0 q₁
    · rcases b with ⟨_ | n₂, q₂⟩
      · exact Fin.elim0 q₂
      · rw [@Relation.reflGen_eq_self _ (fun x y : X ↦ x ≤ y) ⟨fun _ ↦ le_rfl⟩]
        rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
        · exact ⟨fun h ↦ False.elim (hnot_le_of_lt hlt q₁ q₂ h),
            fun h ↦ False.elim (Nat.ne_of_lt (Nat.succ_lt_succ hlt) (frameDRel_iff.mp h).1)⟩
        · exact ((seq n₁).hc.le_iff_le).trans frameDRel_mk_iff.symm
        · exact ⟨fun h ↦ False.elim (hnot_ge_of_lt hgt q₂ q₁ h),
            fun h ↦ False.elim (Nat.ne_of_gt (Nat.succ_lt_succ hgt) (frameDRel_iff.mp h).1)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : frameDRel a b := hmap.mp (by rw [hab])
    have h2 : frameDRel b a := hmap.mp (by rw [hab])
    rcases a with ⟨n₁, q₁⟩; rcases b with ⟨n₂, q₂⟩
    obtain ⟨hn, hle1⟩ := frameDRel_iff.mp h1; obtain ⟨_, hle2⟩ := frameDRel_iff.mp h2
    dsimp only at hn hle1 hle2; subst hn
    exact congrArg (Sigma.mk n₁) (Fin.ext (le_antisymm hle1 hle2))
  rw [isDFree_iff, not_not]
  exact ⟨⟨⟨f, hinj⟩, hmap⟩⟩

/-- If the complex algebra of a poset `(X, ≤)` contains an infinite descending $\Diamond$-tower,
then `(X, ≤)` is either not well-founded or not $D$-free. -/
theorem not_isFrameWellFounded_or_not_isDFree_of_hasInfiniteDiamondTower
    {X : Type*} [PartialOrder X]
    (hTower : HasInfiniteDiamondTower (ComplexAlgebra (fun x y : X ↦ x ≤ y))) :
    ¬ IsFrameWellFounded (fun x y : X ↦ x ≤ y) ∨ ¬ IsDFree (fun x y : X ↦ x ≤ y) := by
  by_cases hwf : IsFrameWellFounded (fun x y : X ↦ x ≤ y)
  · right
    have _ : WellFoundedLT X := isFrameWellFounded_le_iff_wellFoundedLT.mp hwf
    obtain ⟨T, hT⟩ := hTower
    let U : Set X := ⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T i)
    let RU : U → U → Prop := fun x y ↦ x ≤ y
    let T_U : ℕ → ComplexAlgebra RU :=
      fun i ↦ ComplexAlgebra.ofSet {u : U | u.1 ∈ ComplexAlgebra.ofSet.symm (T i)}
    have hmem_TU : ∀ {i : ℕ} {u : U},
        u ∈ T_U i ↔ u.1 ∈ ComplexAlgebra.ofSet.symm (T i) := fun {i u} ↦
      ComplexAlgebra.mem_ofSet_iff (R := RU)
    have hT_U : IsDiamondTower T_U :=
      { ne_bot := fun i hbot ↦ by
          obtain ⟨x, hx⟩ := diamondTower_ofSet_symm_nonempty hT i
          have hmem : (⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩⟩ : U) ∈ T_U i := hmem_TU.mpr hx
          rw [hbot] at hmem; exact ComplexAlgebra.mem_bot_iff.mp hmem
        pairwise_disjoint := fun i j hij ↦ by
          rw [Function.onFun, disjoint_iff]; apply ComplexAlgebra.ext; intro u
          rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
          exact ⟨fun ⟨hi, hj⟩ ↦ Set.disjoint_left.mp
            (diamondTower_ofSet_symm_pairwise_disjoint hT hij)
            (hmem_TU.mp hi) (hmem_TU.mp hj), False.elim⟩
        succ_le_diamond := fun i u hu ↦ by
          have huT : u.1 ∈ T (i + 1) := ComplexAlgebra.mem_ofSet_symm_iff.mp (hmem_TU.mp hu)
          obtain ⟨v, hvT, huv⟩ := ComplexAlgebra.mem_diamond_iff.mp (hT.succ_le_diamond i huT)
          have hv := ComplexAlgebra.mem_ofSet_symm_iff.mpr hvT
          exact (ComplexAlgebra.mem_diamond_iff (R := RU)).mpr
            ⟨⟨v, Set.mem_iUnion.mpr ⟨i, hv⟩⟩, hmem_TU.mpr hv, huv⟩
        disjoint_diamond_succ := fun i ↦ by
          rw [disjoint_iff]; apply ComplexAlgebra.ext; intro u
          rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
          refine ⟨fun ⟨hu1, hu2⟩ ↦ ?_, False.elim⟩
          obtain ⟨v, hv, huv⟩ := (ComplexAlgebra.mem_diamond_iff (R := RU)).mp hu2
          have hbot : u.1 ∈ (⊥ : ComplexAlgebra (fun x y : X ↦ x ≤ y)) := by
            rw [← disjoint_iff.mp (hT.disjoint_diamond_succ i), ComplexAlgebra.mem_inf_iff]
            exact ⟨ComplexAlgebra.mem_ofSet_symm_iff.mp (hmem_TU.mp hu1),
              ComplexAlgebra.mem_diamond_iff.mpr
                ⟨v.1, ComplexAlgebra.mem_ofSet_symm_iff.mp (hmem_TU.mp hv), huv⟩⟩
          exact ComplexAlgebra.mem_bot_iff.mp hbot }
    have hcov_U : (⋃ i : ℕ, ComplexAlgebra.ofSet.symm (T_U i)) = Set.univ := by
      ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp u.2
      exact ⟨i, ComplexAlgebra.mem_ofSet_symm_iff.mpr (hmem_TU.mpr hi)⟩
    have hnotDFree_U :=
      not_isDFree_of_wellFoundedLT_of_hasInfiniteDiamondTower_of_cover hT_U hcov_U
    rw [isDFree_iff, not_not] at hnotDFree_U ⊢
    obtain ⟨e⟩ := hnotDFree_U
    refine ⟨⟨⟨fun p ↦ (e p).1, fun _ _ hpq ↦ e.injective (Subtype.ext hpq)⟩, fun {p q} ↦ ?_⟩⟩
    rw [@Relation.reflGen_eq_self _ (fun x y : X ↦ x ≤ y) ⟨fun _ ↦ le_rfl⟩]
    refine ⟨fun h ↦ e.map_rel_iff'.mp (Relation.ReflGen.single h), fun h ↦ ?_⟩
    have h' := e.map_rel_iff'.mpr h
    rw [Relation.reflGen_iff] at h'
    rcases h' with heq | hle
    · change (e.toEmbedding p).1 ≤ (e.toEmbedding q).1; rw [heq]
    · exact hle
  · exact Or.inl hwf

end TowerWellFoundedImpliesNotDFree

end Papers.arxiv_2606_02941
