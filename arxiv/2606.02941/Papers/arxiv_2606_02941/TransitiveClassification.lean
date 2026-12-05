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

public import Papers.arxiv_2606_02941.PosetRankTower
public import Papers.arxiv_2606_02941.ComplexClassification
import Mathlib.Order.Antisymmetrization

/-!
# Classification of Tunable Transitive Kripke Frames

This module formalizes Lemmas 3.13, 3.14, 3.15, and Theorem 3.16 of Gabriel Agnew,
*On Local Finiteness of Modal K4 Algebras* (`arXiv:2606.02941`, lines 495–545):

1. **Relational embeddings and reflexivity invariance (Lemma 3.15)**:
   `IsDiamondTower.of_relEmbedding`, `hasInfiniteDiamondTower_complexAlgebra_of_relEmbedding`, and
   `hasInfiniteDiamondTower_complexAlgebra_reflGen_iff`, showing that adding or removing reflexive
   loops does not affect the existence of an infinite descending $\Diamond$-tower in a complex
   modal algebra.
2. **Non-tunability of $D$ and $(\omega, \le^{-1})$ (Lemma 3.13)**: `frameDTowerLayer`,
   `hasInfiniteDiamondTower_complexAlgebra_frameDRel`,
   `hasInfiniteDiamondTower_complexAlgebra_revNatRel`, `not_isTunable_frameDRel`,
   `not_isTunable_revNatRel`, `not_isLocallyFinite_complexAlgebra_frameDRel`, and
   `not_isLocallyFinite_complexAlgebra_revNatRel`.
3. **Quasi-ordering classification via skeleton quotient (Lemma 3.14)**:
   `isFrameWellFounded_and_isDFree_iff_not_hasInfiniteDiamondTower_of_isPreorder`, proved by
   projecting a $\Diamond$-tower to the antisymmetrization skeleton and embedding
   $(\omega, \ge)$ or $D$ in the converse direction.
4. **Classification of locally finite complex $K4$ algebras / tunable transitive frames
   (Theorem 3.16)**: `isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree` and
   `isTunable_iff_isFrameWellFounded_and_isDFree`, together with non-degenerate intended-domain
   witnesses for $(\mathbb{N}, \le)$ and $(D, \mathrm{frameDRel})$ under standard Lean axioms.

## Main declarations

- `IsDiamondTower.of_relEmbedding`,
  `hasInfiniteDiamondTower_complexAlgebra_of_relEmbedding`,
  `hasInfiniteDiamondTower_complexAlgebra_reflGen_iff`.
- `frameDTowerLayer`, `not_isTunable_frameDRel`, `not_isTunable_revNatRel`.
- `isFrameWellFounded_and_isDFree_iff_not_hasInfiniteDiamondTower_of_isPreorder`.
- `isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree`,
  `isTunable_iff_isFrameWellFounded_and_isDFree`.

## Source correspondence

Corresponds to `main__3_.tex` (`arXiv:2606.02941`):

- `\label{lemma:D&idc_not_tunable}` (lines 495–507): `frameDTowerLayer`,
  `hasInfiniteDiamondTower_complexAlgebra_frameDRel`,
  `hasInfiniteDiamondTower_complexAlgebra_revNatRel`, `not_isTunable_frameDRel`,
  `not_isTunable_revNatRel`, `not_isLocallyFinite_complexAlgebra_frameDRel`,
  `not_isLocallyFinite_complexAlgebra_revNatRel`.
- `\label{lemma:quasi-ordeing_classification}` (lines 509–524):
  `isFrameWellFounded_and_isDFree_iff_not_hasInfiniteDiamondTower_of_isPreorder`.
- `\label{lemma:reflexivity_doesn't_matter}` (lines 526–534):
  `hasInfiniteDiamondTower_complexAlgebra_reflGen_iff`.
- `\label{thm:classification_of_tunable_transitive_frames}` (lines 538–545):
  `isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree`,
  `isTunable_iff_isFrameWellFounded_and_isDFree`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Proposition 3.6).
-/

public section

namespace Papers.arxiv_2606_02941

open KripkeFrame ModalAlgebra
open scoped Function

/-! ### Relational embeddings and reflexivity invariance (Lemma 3.15) -/

section RelEmbeddingAndReflGen

/-- Pushing an infinite descending $\Diamond$-tower in `ComplexAlgebra r` forward along a
relational embedding `e : r ↪r s` yields an infinite descending $\Diamond$-tower in
`ComplexAlgebra s`. -/
theorem IsDiamondTower.of_relEmbedding {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop}
    (e : r ↪r s) {T : ℕ → ComplexAlgebra r} (hT : IsDiamondTower T) :
    IsDiamondTower
      (fun i ↦ ComplexAlgebra.ofSet (R := s) (e '' ComplexAlgebra.ofSet.symm (T i))) where
  ne_bot i hbot := by
    have hemp : e '' ComplexAlgebra.ofSet.symm (T i) = ∅ :=
      ComplexAlgebra.ofSet.injective (hbot.trans ComplexAlgebra.ofSet_bot.symm)
    have hT_ne : (ComplexAlgebra.ofSet.symm (T i)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦
        hT.ne_bot i (ComplexAlgebra.ofSet.symm.injective h)
    obtain ⟨x, hx⟩ := hT_ne
    have hmem : e x ∈ (∅ : Set Y) := hemp ▸ ⟨x, hx, rfl⟩
    exact hmem
  pairwise_disjoint i j hij := by
    rw [Function.onFun, disjoint_iff]
    apply ComplexAlgebra.ext
    intro y
    rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
    refine ⟨fun ⟨hyi, hyj⟩ ↦ ?_, False.elim⟩
    obtain ⟨x₁, hx₁, rfl⟩ := (ComplexAlgebra.mem_ofSet_iff (R := s)).mp hyi
    obtain ⟨x₂, hx₂, heq⟩ := (ComplexAlgebra.mem_ofSet_iff (R := s)).mp hyj
    have hxeq : x₂ = x₁ := e.injective heq
    subst hxeq
    have hbot : x₂ ∈ (⊥ : ComplexAlgebra r) := by
      rw [← disjoint_iff.mp (hT.pairwise_disjoint hij), ComplexAlgebra.mem_inf_iff]
      exact ⟨ComplexAlgebra.mem_ofSet_symm_iff.mp hx₁,
        ComplexAlgebra.mem_ofSet_symm_iff.mp hx₂⟩
    exact ComplexAlgebra.mem_bot_iff.mp hbot
  succ_le_diamond i := by
    rw [ComplexAlgebra.le_iff_subset]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (ComplexAlgebra.mem_ofSet_iff (R := s)).mp hy
    obtain ⟨z, hz, hxz⟩ := (ComplexAlgebra.mem_diamond_iff (R := r)).mp
      (hT.succ_le_diamond i (ComplexAlgebra.mem_ofSet_symm_iff.mp hx))
    exact (ComplexAlgebra.mem_diamond_iff (R := s)).mpr
      ⟨e z, (ComplexAlgebra.mem_ofSet_iff (R := s)).mpr
        ⟨z, ComplexAlgebra.mem_ofSet_symm_iff.mpr hz, rfl⟩, e.map_rel_iff.mpr hxz⟩
  disjoint_diamond_succ i := by
    rw [disjoint_iff]
    apply ComplexAlgebra.ext
    intro y
    rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
    refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, False.elim⟩
    obtain ⟨x, hx, rfl⟩ := (ComplexAlgebra.mem_ofSet_iff (R := s)).mp hy₁
    obtain ⟨z, hz, hxz⟩ := (ComplexAlgebra.mem_diamond_iff (R := s)).mp hy₂
    obtain ⟨w, hw, rfl⟩ := (ComplexAlgebra.mem_ofSet_iff (R := s)).mp hz
    have hbot : x ∈ (⊥ : ComplexAlgebra r) := by
      rw [← disjoint_iff.mp (hT.disjoint_diamond_succ i), ComplexAlgebra.mem_inf_iff]
      exact ⟨ComplexAlgebra.mem_ofSet_symm_iff.mp hx,
        (ComplexAlgebra.mem_diamond_iff (R := r)).mpr
          ⟨w, ComplexAlgebra.mem_ofSet_symm_iff.mp hw, e.map_rel_iff.mp hxz⟩⟩
    exact ComplexAlgebra.mem_bot_iff.mp hbot

/-- Existence of an infinite descending $\Diamond$-tower in `ComplexAlgebra r` transfers along a
relational embedding `e : r ↪r s`. -/
theorem hasInfiniteDiamondTower_complexAlgebra_of_relEmbedding
    {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop} (e : r ↪r s)
    (h : HasInfiniteDiamondTower (ComplexAlgebra r)) :
    HasInfiniteDiamondTower (ComplexAlgebra s) :=
  let ⟨_, hT⟩ := h
  ⟨_, hT.of_relEmbedding e⟩

/-- **Lemma 3.15**: For any Kripke frame `(X, R)`, `ComplexAlgebra (Relation.ReflGen R)` contains
an infinite descending $\Diamond$-tower if and only if `ComplexAlgebra R` does. -/
theorem hasInfiniteDiamondTower_complexAlgebra_reflGen_iff {X : Type*} {R : X → X → Prop} :
    HasInfiniteDiamondTower (ComplexAlgebra (Relation.ReflGen R)) ↔
      HasInfiniteDiamondTower (ComplexAlgebra R) := by
  constructor
  · rintro ⟨T, hT⟩
    let T' : ℕ → ComplexAlgebra R :=
      fun i ↦ ComplexAlgebra.ofSet (ComplexAlgebra.ofSet.symm (T i))
    refine ⟨T', ?_⟩
    refine
      { ne_bot := fun i hbot ↦ hT.ne_bot i (ComplexAlgebra.ofSet.symm.injective
          (ComplexAlgebra.ofSet.injective (hbot.trans ComplexAlgebra.ofSet_bot.symm)))
        pairwise_disjoint := fun i j hij ↦ by
          rw [Function.onFun, disjoint_iff]
          apply ComplexAlgebra.ext
          intro x
          rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
          refine ⟨fun ⟨hxi, hxj⟩ ↦ ?_, False.elim⟩
          have hbot : x ∈ (⊥ : ComplexAlgebra (Relation.ReflGen R)) := by
            rw [← disjoint_iff.mp (hT.pairwise_disjoint hij), ComplexAlgebra.mem_inf_iff]
            exact ⟨(ComplexAlgebra.mem_ofSet_iff (R := R)).mp hxi,
              (ComplexAlgebra.mem_ofSet_iff (R := R)).mp hxj⟩
          exact ComplexAlgebra.mem_bot_iff.mp hbot
        succ_le_diamond := fun i ↦ by
          rw [ComplexAlgebra.le_iff_subset]
          intro x hx
          have hxT : x ∈ T (i + 1) :=
            ComplexAlgebra.mem_ofSet_symm_iff.mp ((ComplexAlgebra.mem_ofSet_iff (R := R)).mp hx)
          obtain ⟨y, hyT, hxy⟩ := (ComplexAlgebra.mem_diamond_iff (R := Relation.ReflGen R)).mp
            (hT.succ_le_diamond i hxT)
          have hRxy : R x y := by
            cases hxy with
            | refl =>
              have hbot : x ∈ (⊥ : ComplexAlgebra (Relation.ReflGen R)) := by
                rw [← disjoint_iff.mp (hT.pairwise_disjoint (Nat.succ_ne_self i)),
                  ComplexAlgebra.mem_inf_iff]
                exact ⟨hxT, hyT⟩
              exact False.elim (ComplexAlgebra.mem_bot_iff.mp hbot)
            | single h => exact h
          exact (ComplexAlgebra.mem_diamond_iff (R := R)).mpr
            ⟨y, (ComplexAlgebra.mem_ofSet_iff (R := R)).mpr
              (ComplexAlgebra.mem_ofSet_symm_iff.mpr hyT), hRxy⟩
        disjoint_diamond_succ := fun i ↦ by
          rw [disjoint_iff]
          apply ComplexAlgebra.ext
          intro x
          rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
          refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, False.elim⟩
          obtain ⟨y, hy, hxy⟩ := (ComplexAlgebra.mem_diamond_iff (R := R)).mp hx₂
          have hbot : x ∈ (⊥ : ComplexAlgebra (Relation.ReflGen R)) := by
            rw [← disjoint_iff.mp (hT.disjoint_diamond_succ i), ComplexAlgebra.mem_inf_iff]
            exact ⟨ComplexAlgebra.mem_ofSet_symm_iff.mp
                ((ComplexAlgebra.mem_ofSet_iff (R := R)).mp hx₁),
              (ComplexAlgebra.mem_diamond_iff (R := Relation.ReflGen R)).mpr
                ⟨y, ComplexAlgebra.mem_ofSet_symm_iff.mp
                  ((ComplexAlgebra.mem_ofSet_iff (R := R)).mp hy), Relation.ReflGen.single hxy⟩⟩
          exact ComplexAlgebra.mem_bot_iff.mp hbot }
  · rintro ⟨T, hT⟩
    let T' : ℕ → ComplexAlgebra (Relation.ReflGen R) :=
      fun i ↦ ComplexAlgebra.ofSet (ComplexAlgebra.ofSet.symm (T i))
    refine ⟨T', ?_⟩
    refine
      { ne_bot := fun i hbot ↦ hT.ne_bot i (ComplexAlgebra.ofSet.symm.injective
          (ComplexAlgebra.ofSet.injective (hbot.trans ComplexAlgebra.ofSet_bot.symm)))
        pairwise_disjoint := fun i j hij ↦ by
          rw [Function.onFun, disjoint_iff]
          apply ComplexAlgebra.ext
          intro x
          rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
          refine ⟨fun ⟨hxi, hxj⟩ ↦ ?_, False.elim⟩
          have hbot : x ∈ (⊥ : ComplexAlgebra R) := by
            rw [← disjoint_iff.mp (hT.pairwise_disjoint hij), ComplexAlgebra.mem_inf_iff]
            exact ⟨(ComplexAlgebra.mem_ofSet_iff (R := Relation.ReflGen R)).mp hxi,
              (ComplexAlgebra.mem_ofSet_iff (R := Relation.ReflGen R)).mp hxj⟩
          exact ComplexAlgebra.mem_bot_iff.mp hbot
        succ_le_diamond := fun i ↦ by
          rw [ComplexAlgebra.le_iff_subset]
          intro x hx
          have hxT : x ∈ T (i + 1) := ComplexAlgebra.mem_ofSet_symm_iff.mp
            ((ComplexAlgebra.mem_ofSet_iff (R := Relation.ReflGen R)).mp hx)
          obtain ⟨y, hyT, hxy⟩ :=
            (ComplexAlgebra.mem_diamond_iff (R := R)).mp (hT.succ_le_diamond i hxT)
          exact (ComplexAlgebra.mem_diamond_iff (R := Relation.ReflGen R)).mpr
            ⟨y, (ComplexAlgebra.mem_ofSet_iff (R := Relation.ReflGen R)).mpr
              (ComplexAlgebra.mem_ofSet_symm_iff.mpr hyT), Relation.ReflGen.single hxy⟩
        disjoint_diamond_succ := fun i ↦ by
          rw [disjoint_iff]
          apply ComplexAlgebra.ext
          intro x
          rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
          refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, False.elim⟩
          have hxT : x ∈ T i := ComplexAlgebra.mem_ofSet_symm_iff.mp
            ((ComplexAlgebra.mem_ofSet_iff (R := Relation.ReflGen R)).mp hx₁)
          obtain ⟨y, hy, hxy⟩ := (ComplexAlgebra.mem_diamond_iff (R := Relation.ReflGen R)).mp hx₂
          have hyT : y ∈ T (i + 1) := ComplexAlgebra.mem_ofSet_symm_iff.mp
            ((ComplexAlgebra.mem_ofSet_iff (R := Relation.ReflGen R)).mp hy)
          have hRxy : R x y := by
            cases hxy with
            | refl =>
              have hbot : x ∈ (⊥ : ComplexAlgebra R) := by
                rw [← disjoint_iff.mp (hT.pairwise_disjoint (Nat.ne_of_lt (Nat.lt_succ_self i))),
                  ComplexAlgebra.mem_inf_iff]
                exact ⟨hxT, hyT⟩
              exact False.elim (ComplexAlgebra.mem_bot_iff.mp hbot)
            | single h => exact h
          have hbot : x ∈ (⊥ : ComplexAlgebra R) := by
            rw [← disjoint_iff.mp (hT.disjoint_diamond_succ i), ComplexAlgebra.mem_inf_iff]
            exact ⟨hxT, (ComplexAlgebra.mem_diamond_iff (R := R)).mpr ⟨y, hyT, hRxy⟩⟩
          exact ComplexAlgebra.mem_bot_iff.mp hbot }

end RelEmbeddingAndReflGen

/-! ### Non-tunability of $D$ and $(\omega, \le^{-1})$ (Lemma 3.13) -/

section FrameDAndRevNat

/-- The $k$-th layer $D_{k+1} = \{(i, i - k - 1) \mid i \ge k + 1\}$ of the canonical infinite
descending $\Diamond$-tower in `ComplexAlgebra frameDRel`. -/
def frameDTowerLayer (k : ℕ) : ComplexAlgebra frameDRel :=
  ComplexAlgebra.ofSet {p : FrameDPoint | p.2.1 + k + 1 = p.1}

/-- Definitional unfolding of `frameDTowerLayer`. -/
lemma frameDTowerLayer_def (k : ℕ) :
    frameDTowerLayer k = ComplexAlgebra.ofSet {p : FrameDPoint | p.2.1 + k + 1 = p.1} := by rfl

/-- Membership characterization for `frameDTowerLayer k`. -/
@[simp, grind =] lemma mem_frameDTowerLayer_iff {k : ℕ} {p : FrameDPoint} :
    p ∈ frameDTowerLayer k ↔ p.2.1 + k + 1 = p.1 := by rfl

/-- `frameDTowerLayer` is an infinite descending $\Diamond$-tower in
`ComplexAlgebra frameDRel`. -/
theorem isDiamondTower_frameDTowerLayer : IsDiamondTower frameDTowerLayer where
  ne_bot k hbot := by
    have h0 : (⟨k + 1, ⟨0, Nat.zero_lt_succ k⟩⟩ : FrameDPoint) ∈ frameDTowerLayer k := by
      rw [mem_frameDTowerLayer_iff]; dsimp only; omega
    have hmem : (⟨k + 1, ⟨0, Nat.zero_lt_succ k⟩⟩ : FrameDPoint) ∈
        (⊥ : ComplexAlgebra frameDRel) := hbot ▸ h0
    exact ComplexAlgebra.mem_bot_iff.mp hmem
  pairwise_disjoint i j hij := by
    rw [Function.onFun, disjoint_iff]
    apply ComplexAlgebra.ext
    intro p
    rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff, mem_frameDTowerLayer_iff,
      mem_frameDTowerLayer_iff]
    refine ⟨fun ⟨hi, hj⟩ ↦ hij (by omega), False.elim⟩
  succ_le_diamond k := by
    rw [ComplexAlgebra.le_iff_subset]
    intro p hp
    rw [mem_frameDTowerLayer_iff] at hp
    rw [ComplexAlgebra.mem_diamond_iff]
    refine ⟨⟨p.1, ⟨p.2.1 + 1, by omega⟩⟩, mem_frameDTowerLayer_iff.mpr (by dsimp only; omega), ?_⟩
    rw [frameDRel_iff]
    exact ⟨rfl, Nat.le_succ p.2.1⟩
  disjoint_diamond_succ k := by
    rw [disjoint_iff]
    apply ComplexAlgebra.ext
    intro p
    rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff, mem_frameDTowerLayer_iff,
      ComplexAlgebra.mem_diamond_iff]
    refine ⟨fun ⟨hp, q, hq, hpq⟩ ↦ ?_, False.elim⟩
    rw [mem_frameDTowerLayer_iff] at hq
    rw [frameDRel_iff] at hpq
    omega

/-- `ComplexAlgebra frameDRel` contains an infinite descending $\Diamond$-tower. -/
theorem hasInfiniteDiamondTower_complexAlgebra_frameDRel :
    HasInfiniteDiamondTower (ComplexAlgebra frameDRel) :=
  ⟨frameDTowerLayer, isDiamondTower_frameDTowerLayer⟩

/-- `ComplexAlgebra revNatRel` contains an infinite descending $\Diamond$-tower. -/
theorem hasInfiniteDiamondTower_complexAlgebra_revNatRel :
    HasInfiniteDiamondTower (ComplexAlgebra revNatRel) :=
  hasInfiniteDiamondTower_of_subalgebra finiteCofiniteRevNat
    isK4_and_hasInfiniteDiamondTower_and_isLocallyFinite_finiteCofiniteRevNat.2.2.1

/-- `ComplexAlgebra frameDRel` is not locally finite. -/
theorem not_isLocallyFinite_complexAlgebra_frameDRel :
    ¬ IsLocallyFinite (ComplexAlgebra frameDRel) :=
  not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower
    hasInfiniteDiamondTower_complexAlgebra_frameDRel

/-- `ComplexAlgebra revNatRel` is not locally finite. -/
theorem not_isLocallyFinite_complexAlgebra_revNatRel :
    ¬ IsLocallyFinite (ComplexAlgebra revNatRel) :=
  not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower
    hasInfiniteDiamondTower_complexAlgebra_revNatRel

/-- The Kripke frame $D = \bigsqcup_{n \in \mathbb{N}} (n, \le_n)$ is not tunable. -/
theorem not_isTunable_frameDRel : ¬ IsTunable frameDRel := by
  rw [← isLocallyFinite_complexAlgebra_iff_isTunable]
  exact not_isLocallyFinite_complexAlgebra_frameDRel

/-- The Kripke frame $(\mathbb{N}, \ge)$ is not tunable. -/
theorem not_isTunable_revNatRel : ¬ IsTunable revNatRel := by
  rw [← isLocallyFinite_complexAlgebra_iff_isTunable]
  exact not_isLocallyFinite_complexAlgebra_revNatRel

end FrameDAndRevNat

/-! ### Quasi-order skeleton classification (Lemma 3.14) -/

section QuasiOrderClassification

private lemma hasInfiniteDiamondTower_antisymmetrization {X : Type*} [Preorder X]
    (hTower : HasInfiniteDiamondTower (ComplexAlgebra (fun x y : X ↦ x ≤ y))) :
    HasInfiniteDiamondTower
      (ComplexAlgebra (fun A B : Antisymmetrization X (· ≤ ·) ↦ A ≤ B)) := by
  obtain ⟨T, hT⟩ := hTower
  have hTrans : IsTrans X (fun x y : X ↦ x ≤ y) := ⟨fun _ _ _ ↦ le_trans⟩
  let π : X → Antisymmetrization X (· ≤ ·) := toAntisymmetrization (· ≤ ·)
  let T' : ℕ → ComplexAlgebra (fun A B : Antisymmetrization X (· ≤ ·) ↦ A ≤ B) :=
    fun i ↦ ComplexAlgebra.ofSet (π '' ComplexAlgebra.ofSet.symm (T i))
  refine ⟨T', ?_⟩
  refine
    { ne_bot := fun i hbot ↦ by
        have hemp : π '' ComplexAlgebra.ofSet.symm (T i) = ∅ :=
          ComplexAlgebra.ofSet.injective (hbot.trans ComplexAlgebra.ofSet_bot.symm)
        have hT_ne : (ComplexAlgebra.ofSet.symm (T i)).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun h ↦
            hT.ne_bot i (ComplexAlgebra.ofSet.symm.injective h)
        obtain ⟨x, hx⟩ := hT_ne
        have hmem : π x ∈ (∅ : Set (Antisymmetrization X (· ≤ ·))) := hemp ▸ ⟨x, hx, rfl⟩
        exact hmem
      pairwise_disjoint := fun i j hij ↦ by
        rw [Function.onFun, disjoint_iff]
        apply ComplexAlgebra.ext
        intro A
        rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
        refine ⟨fun ⟨hAi, hAj⟩ ↦ ?_, False.elim⟩
        obtain ⟨x, hx, rfl⟩ := (ComplexAlgebra.mem_ofSet_iff).mp hAi
        obtain ⟨y, hy, hyx⟩ := (ComplexAlgebra.mem_ofSet_iff).mp hAj
        have hanti : AntisymmRel (· ≤ ·) y x := (toAntisymmetrization_eq (· ≤ ·) y x).mp hyx
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hbot : x ∈ (⊥ : ComplexAlgebra (fun a b : X ↦ a ≤ b)) := by
            rw [← disjoint_iff.mp (hT.disjoint_diamond_of_lt hlt), ComplexAlgebra.mem_inf_iff]
            exact ⟨ComplexAlgebra.mem_ofSet_symm_iff.mp hx,
              ComplexAlgebra.mem_diamond_iff.mpr
                ⟨y, ComplexAlgebra.mem_ofSet_symm_iff.mp hy, hanti.ge⟩⟩
          exact ComplexAlgebra.mem_bot_iff.mp hbot
        · exact hij rfl
        · have hbot : y ∈ (⊥ : ComplexAlgebra (fun a b : X ↦ a ≤ b)) := by
            rw [← disjoint_iff.mp (hT.disjoint_diamond_of_lt hgt), ComplexAlgebra.mem_inf_iff]
            exact ⟨ComplexAlgebra.mem_ofSet_symm_iff.mp hy,
              ComplexAlgebra.mem_diamond_iff.mpr
                ⟨x, ComplexAlgebra.mem_ofSet_symm_iff.mp hx, hanti.le⟩⟩
          exact ComplexAlgebra.mem_bot_iff.mp hbot
      succ_le_diamond := fun i ↦ by
        rw [ComplexAlgebra.le_iff_subset]
        intro A hA
        obtain ⟨x, hx, rfl⟩ := (ComplexAlgebra.mem_ofSet_iff).mp hA
        obtain ⟨y, hy, hxy⟩ := ComplexAlgebra.mem_diamond_iff.mp
          (hT.succ_le_diamond i (ComplexAlgebra.mem_ofSet_symm_iff.mp hx))
        exact ComplexAlgebra.mem_diamond_iff.mpr
          ⟨π y, (ComplexAlgebra.mem_ofSet_iff).mpr
            ⟨y, ComplexAlgebra.mem_ofSet_symm_iff.mpr hy, rfl⟩,
            toAntisymmetrization_le_toAntisymmetrization_iff.mpr hxy⟩
      disjoint_diamond_succ := fun i ↦ by
        rw [disjoint_iff]
        apply ComplexAlgebra.ext
        intro A
        rw [ComplexAlgebra.mem_inf_iff, ComplexAlgebra.mem_bot_iff]
        refine ⟨fun ⟨hA₁, hA₂⟩ ↦ ?_, False.elim⟩
        obtain ⟨x, hx, rfl⟩ := (ComplexAlgebra.mem_ofSet_iff).mp hA₁
        obtain ⟨B, hB, hAB⟩ := ComplexAlgebra.mem_diamond_iff.mp hA₂
        obtain ⟨y, hy, rfl⟩ := (ComplexAlgebra.mem_ofSet_iff).mp hB
        have hxy : x ≤ y := toAntisymmetrization_le_toAntisymmetrization_iff.mp hAB
        have hbot : x ∈ (⊥ : ComplexAlgebra (fun a b : X ↦ a ≤ b)) := by
          rw [← disjoint_iff.mp (hT.disjoint_diamond_succ i), ComplexAlgebra.mem_inf_iff]
          exact ⟨ComplexAlgebra.mem_ofSet_symm_iff.mp hx,
            ComplexAlgebra.mem_diamond_iff.mpr
              ⟨y, ComplexAlgebra.mem_ofSet_symm_iff.mp hy, hxy⟩⟩
        exact ComplexAlgebra.mem_bot_iff.mp hbot }

private lemma not_isFrameWellFounded_or_not_isDFree_of_preorder {X : Type*} [Preorder X]
    (hTower : HasInfiniteDiamondTower (ComplexAlgebra (fun x y : X ↦ x ≤ y))) :
    ¬ IsFrameWellFounded (fun x y : X ↦ x ≤ y) ∨ ¬ IsDFree (fun x y : X ↦ x ≤ y) := by
  have hSkTower := hasInfiniteDiamondTower_antisymmetrization hTower
  rcases not_isFrameWellFounded_or_not_isDFree_of_hasInfiniteDiamondTower hSkTower with hwf | hD
  · left
    intro hwfX
    apply hwf
    rw [isFrameWellFounded_le_iff_wellFoundedLT, wellFoundedLT_antisymmetrization_iff]
    rw [isFrameWellFounded_def, show strictRel (fun x y : X ↦ x ≤ y) = (· < ·) from
      funext fun _ ↦ funext fun _ ↦ propext strictRel_le_iff_lt] at hwfX
    exact hwfX
  · right
    rw [isDFree_iff, not_not] at hD ⊢
    obtain ⟨e⟩ := hD
    rw [@Relation.reflGen_eq_self _ (fun A B : Antisymmetrization X (· ≤ ·) ↦ A ≤ B)
      ⟨fun _ ↦ le_rfl⟩] at e
    rw [@Relation.reflGen_eq_self _ (fun x y : X ↦ x ≤ y) ⟨fun _ ↦ le_rfl⟩]
    exact ⟨e.trans (OrderEmbedding.ofAntisymmetrization X)⟩

private lemma hasInfiniteDiamondTower_of_not_isFrameWellFounded_of_isPreorder
    {X : Type*} {R : X → X → Prop} [IsPreorder X R] (hwf : ¬ IsFrameWellFounded R) :
    HasInfiniteDiamondTower (ComplexAlgebra R) := by
  rw [isFrameWellFounded_def, wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at hwf
  obtain ⟨f, hf⟩ := hwf
  have hstrict_lt : ∀ {m n : ℕ}, m < n → strictRel R (f n) (f m) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    clear hmn
    induction k with
    | zero => simpa using hf m
    | succ k ih => exact Trans.trans (hf (m + k + 1)) ih
  have hinj : Function.Injective f := by
    intro m n heq
    by_contra hne
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact (hstrict_lt hlt).2 (heq ▸ refl_of R (f m))
    · exact hne rfl
    · exact (hstrict_lt hgt).2 (heq ▸ refl_of R (f n))
  let e : revNatRel ↪r R :=
    { toFun := f
      inj' := hinj
      map_rel_iff' := fun {m n} ↦ by
        rw [revNatRel_iff]
        constructor
        · intro hR
          by_contra hlt
          rw [not_le] at hlt
          exact (hstrict_lt hlt).2 hR
        · intro hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact refl_of R (f n)
          · exact (hstrict_lt hlt).1 }
  exact hasInfiniteDiamondTower_complexAlgebra_of_relEmbedding e
    hasInfiniteDiamondTower_complexAlgebra_revNatRel

/-- **Lemma 3.14**: A quasi-order (preorder) `(X, R)` is well-founded and $D$-free if and only if
`ComplexAlgebra R` admits no infinite descending $\Diamond$-towers. -/
theorem isFrameWellFounded_and_isDFree_iff_not_hasInfiniteDiamondTower_of_isPreorder
    {X : Type*} {R : X → X → Prop} [IsPreorder X R] :
    IsFrameWellFounded R ∧ IsDFree R ↔ ¬ HasInfiniteDiamondTower (ComplexAlgebra R) := by
  constructor
  · rintro ⟨hwf, hD⟩ hTower
    let _ : Preorder X := { le := R, le_refl := refl_of R, le_trans := fun _ _ _ ↦ trans_of R }
    rcases not_isFrameWellFounded_or_not_isDFree_of_preorder hTower with hwf' | hD'
    · exact hwf' hwf
    · exact hD' hD
  · intro hNoTower
    by_contra hNot
    apply hNoTower
    rw [not_and_or] at hNot
    rcases hNot with hwf | hD
    · exact hasInfiniteDiamondTower_of_not_isFrameWellFounded_of_isPreorder hwf
    · rw [isDFree_iff, not_not] at hD
      obtain ⟨e⟩ := hD
      rw [@Relation.reflGen_eq_self _ R ⟨refl_of R⟩] at e
      exact hasInfiniteDiamondTower_complexAlgebra_of_relEmbedding e
        hasInfiniteDiamondTower_complexAlgebra_frameDRel

end QuasiOrderClassification

/-! ### Classification of tunable transitive frames (Theorem 3.16) and witnesses -/

section TransitiveClassification

/-- **Theorem 3.16 (Complex $K4$ algebra formulation)**: For any transitive Kripke frame `(X, R)`,
`ComplexAlgebra R` is locally finite if and only if `(X, R)` is well-founded and $D$-free. -/
theorem isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree
    {X : Type*} {R : X → X → Prop} [IsTrans X R] :
    IsLocallyFinite (ComplexAlgebra R) ↔ IsFrameWellFounded R ∧ IsDFree R := by
  rw [isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower,
    ← hasInfiniteDiamondTower_complexAlgebra_reflGen_iff,
    ← isFrameWellFounded_and_isDFree_iff_not_hasInfiniteDiamondTower_of_isPreorder,
    isFrameWellFounded_reflGen_iff, isDFree_reflGen_iff]

/-- **Theorem 3.16 (Tunable frame formulation)**: A transitive Kripke frame `(X, R)` is tunable
if and only if it is well-founded and $D$-free. -/
theorem isTunable_iff_isFrameWellFounded_and_isDFree
    {X : Type*} {R : X → X → Prop} [IsTrans X R] :
    IsTunable R ↔ IsFrameWellFounded R ∧ IsDFree R := by
  rw [← isLocallyFinite_complexAlgebra_iff_isTunable,
    isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree]

/-- $(\mathbb{N}, \le)$ is well-founded in the sense of Kripke frames. -/
theorem isFrameWellFounded_nat_le : IsFrameWellFounded (fun m n : ℕ ↦ m ≤ n) :=
  isFrameWellFounded_le_iff_wellFoundedLT.mpr inferInstance

/-- $(\mathbb{N}, \le)$ is $D$-free. -/
theorem isDFree_nat_le : IsDFree (fun m n : ℕ ↦ m ≤ n) := by
  rw [isDFree_iff]
  rintro ⟨e⟩
  have h1 : ¬ (e ⟨1, ⟨0, by decide⟩⟩ ≤ e ⟨2, ⟨0, by decide⟩⟩) := fun hle ↦ by
    have hr := e.map_rel_iff.mp (Relation.ReflGen.single hle)
    exact absurd (frameDRel_iff.mp hr).1 (by decide)
  have h2 : ¬ (e ⟨2, ⟨0, by decide⟩⟩ ≤ e ⟨1, ⟨0, by decide⟩⟩) := fun hle ↦ by
    have hr := e.map_rel_iff.mp (Relation.ReflGen.single hle)
    exact absurd (frameDRel_iff.mp hr).1 (by decide)
  exact (le_total (e ⟨1, ⟨0, by decide⟩⟩) (e ⟨2, ⟨0, by decide⟩⟩)).elim h1 h2

/-- Concrete intended-domain witness: `ComplexAlgebra (· ≤ · : ℕ → ℕ → Prop)` is locally finite
via Theorem 3.16 (despite $(\mathbb{N}, \le)$ having infinite ascending chains). -/
theorem isLocallyFinite_complexAlgebra_nat_le :
    IsLocallyFinite (ComplexAlgebra (fun m n : ℕ ↦ m ≤ n)) :=
  isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree.mpr
    ⟨isFrameWellFounded_nat_le, isDFree_nat_le⟩

/-- Independence of well-foundedness from $D$-freeness: `frameDRel` is well-founded. -/
theorem isFrameWellFounded_frameDRel : IsFrameWellFounded frameDRel := by
  rw [isFrameWellFounded_def]
  refine Subrelation.wf (fun {p q} h ↦ ?_)
    (InvImage.wf (fun p : FrameDPoint ↦ p.2.1) wellFounded_lt)
  obtain ⟨hpq, hnqp⟩ := strictRel_iff.mp h
  obtain ⟨h1, hle⟩ := frameDRel_iff.mp hpq
  refine lt_of_le_of_ne hle fun heq ↦ hnqp ?_
  rw [frameDRel_iff]
  exact ⟨h1.symm, heq.symm.le⟩

/-- Independence of well-foundedness from $D$-freeness: `frameDRel` is not $D$-free. -/
theorem not_isDFree_frameDRel : ¬ IsDFree frameDRel := by
  rw [isDFree_iff, not_not]
  rw [Relation.reflGen_eq_self]
  exact ⟨RelEmbedding.refl frameDRel⟩

end TransitiveClassification

end Papers.arxiv_2606_02941
