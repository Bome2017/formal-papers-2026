module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Ducourtial, "Tuples as sets",
   arXiv:2606.18474, https://arxiv.org/abs/2606.18474v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18474.GoodPairs
import Mathlib.Tactic.FinCases

/-!
# Tuples as Sets: Explicit Depth-3 Encoding of 5-Tuples

This module formalizes the explicit 5-tuple map $f \in \mathcal{F}^{(5)}_3$ from Section 4 of
Adrian Ducourtial, *Tuples as sets* (`arXiv:2606.18474v1`), proving under standard Lean axioms
that $f$ belongs to $\mathcal{F}^{(5)}_3$ and is injective over every domain $D_0$, so that
$(5, 3)$ is a good pair.

## Main declarations

- `Papers.arxiv_2606_18474.fiveTupleFn`: explicit depth-3 set encoding $D_0^5 \to D_3$.
- `Papers.arxiv_2606_18474.fiveTupleFn_mem_fnClass`: membership $f \in \mathcal{F}^{(5)}_3$.
- `Papers.arxiv_2606_18474.fiveTupleFn_injective`: injectivity of `fiveTupleFn` over any $D_0$.
- `Papers.arxiv_2606_18474.isGoodPair_five_three`: $(5, 3)$ is a good pair over any $D_0$.

## Source correspondence

- Section 4, Theorem 4.1(iii) upper-bound construction: `fiveTupleFn`, `fiveTupleFn_mem_fnClass`,
  `fiveTupleFn_injective`, `isGoodPair_five_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_18474

universe u

section FiveTupleEncoding

/-- Explicit depth-3 encoding $f : D_0^5 \to D_3$ sending $(x_1, \dots, x_5)$ to
$$\big\{
  \{\{x_1, x_2\}, \{x_1, x_2, x_4, x_5\}, \{x_1, x_3\}, \{x_1, x_4, x_5\}, \{x_5\}\},
  \{\{x_1, x_4\}, \{x_3\}\},
  \{\{x_2, x_3\}, \{x_2, x_3, x_4\}\},
  \{\{x_4\}\}
\big\}.$$ -/
noncomputable def fiveTupleFn (D₀ : Type u) (x : Fin 5 → D₀) :
    IteratedNonemptyFinset D₀ 3 :=
  let _ := Classical.decEq D₀
  let _ := Classical.decEq (IteratedNonemptyFinset D₀ 1)
  let _ := Classical.decEq (IteratedNonemptyFinset D₀ 2)
  let b1 : IteratedNonemptyFinset D₀ 2 :=
    mkLevel
      {mkLevel {x 0, x 1} (Finset.insert_nonempty _ _),
        mkLevel {x 0, x 1, x 3, x 4} (Finset.insert_nonempty _ _),
        mkLevel {x 0, x 2} (Finset.insert_nonempty _ _),
        mkLevel {x 0, x 3, x 4} (Finset.insert_nonempty _ _),
        mkLevel {x 4} (Finset.singleton_nonempty _)}
      (Finset.insert_nonempty _ _)
  let b2 : IteratedNonemptyFinset D₀ 2 :=
    mkLevel
      {mkLevel {x 0, x 3} (Finset.insert_nonempty _ _),
        mkLevel {x 2} (Finset.singleton_nonempty _)}
      (Finset.insert_nonempty _ _)
  let b3 : IteratedNonemptyFinset D₀ 2 :=
    mkLevel
      {mkLevel {x 1, x 2} (Finset.insert_nonempty _ _),
        mkLevel {x 1, x 2, x 3} (Finset.insert_nonempty _ _)}
      (Finset.insert_nonempty _ _)
  let b4 : IteratedNonemptyFinset D₀ 2 :=
    mkLevel
      {mkLevel {x 3} (Finset.singleton_nonempty _)}
      (Finset.singleton_nonempty _)
  mkLevel {b1, b2, b3, b4} (Finset.insert_nonempty _ _)

private noncomputable def evalSet1 {D₀ : Type u} (S : Finset (Fin 5)) (hS : S.Nonempty) :
    (Fin 5 → D₀) → IteratedNonemptyFinset D₀ 1 :=
  let _ := Classical.decEq D₀
  fun x ↦ mkLevel (S.image x) (hS.image x)

private lemma mem_unLevel_evalSet1 {D₀ : Type u} (S : Finset (Fin 5)) (hS : S.Nonempty)
    (x : Fin 5 → D₀) (z : D₀) :
    z ∈ unLevel (evalSet1 S hS x) ↔ ∃ i ∈ S, x i = z := by
  change z ∈ @Finset.image _ _ (Classical.decEq D₀) x S ↔ _
  exact @Finset.mem_image _ _ (Classical.decEq D₀) _ _ _

private lemma evalSet1_mem_fnClass {D₀ : Type u} (S : Finset (Fin 5)) (hS : S.Nonempty) :
    evalSet1 (D₀ := D₀) S hS ∈ fnClass D₀ 5 1 := by
  classical
  let G : Finset ((Fin 5 → D₀) → IteratedNonemptyFinset D₀ 0) := S.image (projFn D₀ 5)
  refine ⟨G, hS.image _, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
    exact projFn_mem_fnClass 5 i
  · funext x
    apply levelExt
    intro z
    rw [mem_unLevel_evalSet1, mem_unLevel_collectFn]
    simp only [G, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨projFn D₀ 5 i, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩

private noncomputable def evalSet2 {D₀ : Type u}
    (F : Finset (Finset (Fin 5))) (hF : F.Nonempty) (hF_ne : ∀ S ∈ F, S.Nonempty) :
    (Fin 5 → D₀) → IteratedNonemptyFinset D₀ 2 :=
  let _ := Classical.decEq (IteratedNonemptyFinset D₀ 1)
  fun x ↦ mkLevel
    (F.attach.image fun S ↦ evalSet1 S.1 (hF_ne S.1 S.2) x)
    ((Finset.attach_nonempty_iff.mpr hF).image _)

private lemma mem_unLevel_evalSet2 {D₀ : Type u}
    (F : Finset (Finset (Fin 5))) (hF : F.Nonempty) (hF_ne : ∀ S ∈ F, S.Nonempty)
    (x : Fin 5 → D₀) (u : IteratedNonemptyFinset D₀ 1) :
    u ∈ unLevel (evalSet2 F hF hF_ne x) ↔
      ∃ (S : Finset (Fin 5)) (hS : S ∈ F), evalSet1 S (hF_ne S hS) x = u := by
  change u ∈ @Finset.image _ _ (Classical.decEq _) _ F.attach ↔ _
  rw [@Finset.mem_image _ _ (Classical.decEq _)]
  constructor
  · rintro ⟨⟨S, hS⟩, _, rfl⟩
    exact ⟨S, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨⟨S, hS⟩, Finset.mem_attach _ _, rfl⟩

private lemma evalSet2_mem_fnClass {D₀ : Type u}
    (F : Finset (Finset (Fin 5))) (hF : F.Nonempty) (hF_ne : ∀ S ∈ F, S.Nonempty) :
    evalSet2 (D₀ := D₀) F hF hF_ne ∈ fnClass D₀ 5 2 := by
  classical
  let G : Finset ((Fin 5 → D₀) → IteratedNonemptyFinset D₀ 1) :=
    F.attach.image fun S ↦ evalSet1 S.1 (hF_ne S.1 S.2)
  have hG : G.Nonempty := (Finset.attach_nonempty_iff.mpr hF).image _
  refine ⟨G, hG, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨S, _, rfl⟩
    exact evalSet1_mem_fnClass S.1 (hF_ne S.1 S.2)
  · funext x
    apply levelExt
    intro u
    rw [mem_unLevel_evalSet2, mem_unLevel_collectFn]
    simp only [G, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨S, hS, rfl⟩

private lemma four_or_iff {α : Type*} {b p1 p2 p3 p4 q1 q2 q3 q4 : α}
    (e1 : p1 = q1) (e2 : p2 = q2) (e3 : p3 = q3) (e4 : p4 = q4) :
    (p1 = b ∨ p2 = b ∨ p3 = b ∨ p4 = b) ↔ (b = q1 ∨ b = q2 ∨ b = q3 ∨ b = q4) := by
  subst e1 e2 e3 e4; simp [eq_comm]

/-- The explicit 5-tuple encoding `fiveTupleFn` belongs to $\mathcal{F}^{(5)}_3$ over any
domain $D_0$. -/
theorem fiveTupleFn_mem_fnClass (D₀ : Type u) :
    fiveTupleFn D₀ ∈ fnClass D₀ 5 3 := by
  classical
  let F1 : Finset (Finset (Fin 5)) := {{0, 1}, {0, 1, 3, 4}, {0, 2}, {0, 3, 4}, {4}}
  let F2 : Finset (Finset (Fin 5)) := {{0, 3}, {2}}
  let F3 : Finset (Finset (Fin 5)) := {{1, 2}, {1, 2, 3}}
  let F4 : Finset (Finset (Fin 5)) := {{3}}
  have hF1 : ∀ S ∈ F1, S.Nonempty := by decide
  have hF2 : ∀ S ∈ F2, S.Nonempty := by decide
  have hF3 : ∀ S ∈ F3, S.Nonempty := by decide
  have hF4 : ∀ S ∈ F4, S.Nonempty := by decide
  let g1 : (Fin 5 → D₀) → IteratedNonemptyFinset D₀ 2 := evalSet2 F1 (by decide) hF1
  let g2 : (Fin 5 → D₀) → IteratedNonemptyFinset D₀ 2 := evalSet2 F2 (by decide) hF2
  let g3 : (Fin 5 → D₀) → IteratedNonemptyFinset D₀ 2 := evalSet2 F3 (by decide) hF3
  let g4 : (Fin 5 → D₀) → IteratedNonemptyFinset D₀ 2 := evalSet2 F4 (by decide) hF4
  refine ⟨{g1, g2, g3, g4}, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact evalSet2_mem_fnClass F1 (by decide) hF1
    · exact evalSet2_mem_fnClass F2 (by decide) hF2
    · exact evalSet2_mem_fnClass F3 (by decide) hF3
    · exact evalSet2_mem_fnClass F4 (by decide) hF4
  · funext x
    apply levelExt
    intro b
    rw [mem_unLevel_collectFn]
    dsimp only [fiveTupleFn]
    simp only [unLevel_mkLevel, @Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    have hev {S : Finset (Fin 5)} (hS : S.Nonempty) {A : Finset D₀} (hA : A.Nonempty)
        (h : ∀ z, (∃ i ∈ S, x i = z) ↔ z ∈ A) : evalSet1 S hS x = mkLevel A hA :=
      levelExt fun z ↦ (mem_unLevel_evalSet1 S hS x z).trans (h z)
    refine (four_or_iff ?_ ?_ ?_ ?_).symm
    · apply levelExt; intro u; rw [mem_unLevel_evalSet2]
      simp only [F1, unLevel_mkLevel, @Finset.mem_insert _ (Classical.decEq _),
        Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨S, rfl | rfl | rfl | rfl | rfl, rfl⟩
        · exact Or.inl (hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm])
        · exact Or.inr (Or.inl (hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm]))
        · exact Or.inr (Or.inr (Or.inl (hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm])))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hev _ _ fun z ↦ by simp [eq_comm]))))
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨{0, 1}, by simp, hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm]⟩
        · exact ⟨{0, 1, 3, 4}, by simp, hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm]⟩
        · exact ⟨{0, 2}, by simp, hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm]⟩
        · exact ⟨{0, 3, 4}, by simp, hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm]⟩
        · exact ⟨{4}, by simp, hev _ _ fun z ↦ by simp [eq_comm]⟩
    · apply levelExt; intro u; rw [mem_unLevel_evalSet2]
      simp only [F2, unLevel_mkLevel, @Finset.mem_insert _ (Classical.decEq _),
        Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨S, rfl | rfl, rfl⟩
        · exact Or.inl (hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm])
        · exact Or.inr (hev _ _ fun z ↦ by simp [eq_comm])
      · rintro (rfl | rfl)
        · exact ⟨{0, 3}, by simp, hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm]⟩
        · exact ⟨{2}, by simp, hev _ _ fun z ↦ by simp [eq_comm]⟩
    · apply levelExt; intro u; rw [mem_unLevel_evalSet2]
      simp only [F3, unLevel_mkLevel, @Finset.mem_insert _ (Classical.decEq _),
        Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨S, rfl | rfl, rfl⟩
        · exact Or.inl (hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm])
        · exact Or.inr (hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm])
      · rintro (rfl | rfl)
        · exact ⟨{1, 2}, by simp, hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm]⟩
        · exact ⟨{1, 2, 3}, by simp, hev _ _ fun z ↦ by
            simp [@Finset.mem_insert _ (Classical.decEq D₀), eq_comm]⟩
    · apply levelExt; intro u; rw [mem_unLevel_evalSet2]
      simp only [F4, unLevel_mkLevel, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl, rfl⟩; exact hev _ _ fun z ↦ by simp [eq_comm]
      · rintro rfl; exact ⟨{3}, by simp, hev _ _ fun z ↦ by simp [eq_comm]⟩

private def block1 {D₀ : Type u} [DecidableEq D₀] (x : Fin 5 → D₀) : Finset (Finset D₀) :=
  {{x 0, x 1}, {x 0, x 1, x 3, x 4}, {x 0, x 2}, {x 0, x 3, x 4}, {x 4}}

private def block2 {D₀ : Type u} [DecidableEq D₀] (x : Fin 5 → D₀) : Finset (Finset D₀) :=
  {{x 0, x 3}, {x 2}}

private def block3 {D₀ : Type u} [DecidableEq D₀] (x : Fin 5 → D₀) : Finset (Finset D₀) :=
  {{x 1, x 2}, {x 1, x 2, x 3}}

private def block4 {D₀ : Type u} (x : Fin 5 → D₀) : Finset (Finset D₀) :=
  {{x 3}}

private def rawFiveTuple {D₀ : Type u} [DecidableEq D₀] (x : Fin 5 → D₀) :
    Finset (Finset (Finset D₀)) :=
  {block1 x, block2 x, block3 x, block4 x}

private def toRaw2 {D₀ : Type u} [DecidableEq D₀]
    (b : IteratedNonemptyFinset D₀ 2) : Finset (Finset D₀) :=
  (unLevel b).image unLevel

private def toRaw3 {D₀ : Type u} [DecidableEq D₀]
    (f : IteratedNonemptyFinset D₀ 3) : Finset (Finset (Finset D₀)) :=
  (unLevel f).image toRaw2

private lemma toRaw3_fiveTupleFn {D₀ : Type u} [DecidableEq D₀] (x : Fin 5 → D₀) :
    toRaw3 (fiveTupleFn D₀ x) = rawFiveTuple x := by
  ext B
  simp only [toRaw3, fiveTupleFn, unLevel_mkLevel, Finset.mem_image,
    @Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton, rawFiveTuple,
    Finset.mem_insert, exists_eq_or_imp, exists_eq_left]
  have hp2 : ∀ a b : D₀,
      (unLevel (let _ := Classical.decEq D₀; mkLevel {a, b} (Finset.insert_nonempty _ _))) =
        {a, b} := fun a b ↦ by
    ext z; simp [@Finset.mem_insert _ (Classical.decEq D₀)]
  have hp3 : ∀ a b c : D₀,
      (unLevel (let _ := Classical.decEq D₀; mkLevel {a, b, c} (Finset.insert_nonempty _ _))) =
        {a, b, c} := fun a b c ↦ by
    ext z; simp [@Finset.mem_insert _ (Classical.decEq D₀)]
  have hp4 : ∀ a b c d : D₀,
      (unLevel (let _ := Classical.decEq D₀; mkLevel {a, b, c, d} (Finset.insert_nonempty _ _))) =
        {a, b, c, d} := fun a b c d ↦ by
    ext z; simp [@Finset.mem_insert _ (Classical.decEq D₀)]
  refine four_or_iff ?_ ?_ ?_ ?_
  · ext S
    simp only [toRaw2, unLevel_mkLevel, Finset.mem_image,
      @Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, hp2, hp3, hp4, block1, Finset.mem_insert]
    simp [eq_comm]
  · ext S
    simp only [toRaw2, unLevel_mkLevel, Finset.mem_image,
      @Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, hp2, block2, Finset.mem_insert]
    simp [eq_comm]
  · ext S
    simp only [toRaw2, unLevel_mkLevel, Finset.mem_image,
      @Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, hp2, hp3, block3, Finset.mem_insert]
    simp [eq_comm]
  · ext S
    simp [toRaw2, block4]

private lemma rawFiveTuple_fourth_coord {D₀ : Type u} [DecidableEq D₀] {x y : Fin 5 → D₀}
    (hxy : rawFiveTuple x = rawFiveTuple y) : x 3 = y 3 := by
  have hmem : block4 y ∈ rawFiveTuple x := by
    rw [hxy]; simp [rawFiveTuple]
  simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · have hs : ({x 0, x 1, x 3, x 4} : Finset D₀) ∈ block4 y := by rw [h]; simp [block1]
    have hx3 : x 3 ∈ ({y 3} : Finset D₀) := by rw [← Finset.mem_singleton.mp hs]; simp
    exact Finset.mem_singleton.mp hx3
  · have hs : ({x 0, x 3} : Finset D₀) ∈ block4 y := by rw [h]; simp [block2]
    have hx3 : x 3 ∈ ({y 3} : Finset D₀) := by rw [← Finset.mem_singleton.mp hs]; simp
    exact Finset.mem_singleton.mp hx3
  · have hs : ({x 1, x 2, x 3} : Finset D₀) ∈ block4 y := by rw [h]; simp [block3]
    have hx3 : x 3 ∈ ({y 3} : Finset D₀) := by rw [← Finset.mem_singleton.mp hs]; simp
    exact Finset.mem_singleton.mp hx3
  · exact Finset.singleton_injective (Finset.singleton_injective h.symm)

private lemma rawFiveTuple_not_third_ne {D₀ : Type u} [DecidableEq D₀] {u v : Fin 5 → D₀}
    (huv : rawFiveTuple u = rawFiveTuple v) (hu3 : u 3 = v 3)
    (hne : u 2 ≠ v 2) (hu23 : u 2 ≠ u 3) : False := by
  have hb2u : block2 u ∈ rawFiveTuple v := by rw [← huv]; simp [rawFiveTuple]
  simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton] at hb2u
  have hstep : u 0 = u 2 ∧ v 0 = u 2 ∧ v 2 = u 3 := by
    rcases hb2u with h1 | h2 | h3 | h4
    · have h02 : ({v 0, v 2} : Finset D₀) ∈ block2 u := by rw [h1]; simp [block1]
      have h034 : ({v 0, v 3, v 4} : Finset D₀) ∈ block2 u := by rw [h1]; simp [block1]
      have h0134 : ({v 0, v 1, v 3, v 4} : Finset D₀) ∈ block2 u := by rw [h1]; simp [block1]
      have hv4 : ({v 4} : Finset D₀) ∈ block2 u := by rw [h1]; simp [block1]
      simp only [block2, Finset.mem_insert, Finset.mem_singleton] at h02 h034 h0134 hv4
      have h02_eq : ({v 0, v 2} : Finset D₀) = {u 0, u 3} :=
        h02.resolve_right fun h ↦ hne (Finset.mem_singleton.mp (by rw [← h]; simp)).symm
      have h034_eq : ({v 0, v 3, v 4} : Finset D₀) = {u 0, u 3} :=
        h034.resolve_right fun h ↦
          hu23 ((Finset.mem_singleton.mp (by rw [← h]; simp)).symm.trans hu3.symm)
      have h0134_eq : ({v 0, v 1, v 3, v 4} : Finset D₀) = {u 0, u 3} :=
        h0134.resolve_right fun h ↦
          hu23 ((Finset.mem_singleton.mp (by rw [← h]; simp)).symm.trans hu3.symm)
      rcases hv4 with hv4_pair | hv4_sing
      · have hv04 : v 0 = v 4 :=
          Finset.mem_singleton.mp (by rw [hv4_pair, ← h0134_eq]; simp)
        have hv34 : v 3 = v 4 :=
          Finset.mem_singleton.mp (by rw [hv4_pair, ← h0134_eq]; simp)
        have hu2_in : ({u 2} : Finset D₀) ∈ block1 v := by rw [← h1]; simp [block2]
        simp only [block1, Finset.mem_insert, Finset.mem_singleton] at hu2_in
        rcases hu2_in with h | h | h | h | h
        · have : v 0 ∈ ({u 2} : Finset D₀) := by rw [h]; simp
          exact absurd ((Finset.mem_singleton.mp this).symm.trans
            (hv04.trans (hv34.symm.trans hu3.symm))) hu23
        · have : v 3 ∈ ({u 2} : Finset D₀) := by rw [h]; simp
          exact absurd ((Finset.mem_singleton.mp this).symm.trans hu3.symm) hu23
        · have : v 0 ∈ ({u 2} : Finset D₀) := by rw [h]; simp
          exact absurd ((Finset.mem_singleton.mp this).symm.trans
            (hv04.trans (hv34.symm.trans hu3.symm))) hu23
        · have : v 3 ∈ ({u 2} : Finset D₀) := by rw [h]; simp
          exact absurd ((Finset.mem_singleton.mp this).symm.trans hu3.symm) hu23
        · exact absurd ((Finset.singleton_injective h).trans (hv34.symm.trans hu3.symm)) hu23
      · have hv4_eq : v 4 = u 2 := Finset.singleton_injective hv4_sing
        have hu2_mem : u 2 ∈ ({u 0, u 3} : Finset D₀) := by rw [← h034_eq, ← hv4_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_mem
        have hu0 : u 0 = u 2 := (hu2_mem.resolve_right hu23).symm
        have hv2_mem : v 2 ∈ ({u 2, u 3} : Finset D₀) := by rw [← hu0, ← h02_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_mem
        have hv2 : v 2 = u 3 := hv2_mem.resolve_left hne.symm
        have hu2_v : u 2 ∈ ({v 0, v 2} : Finset D₀) := by rw [h02_eq, hu0]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_v
        have hv0 : v 0 = u 2 := (hu2_v.resolve_right hne).symm
        exact ⟨hu0, hv0, hv2⟩
    · have hu2_in : ({u 2} : Finset D₀) ∈ block2 v := by rw [← h2]; simp [block2]
      simp only [block2, Finset.mem_insert, Finset.mem_singleton] at hu2_in
      rcases hu2_in with h | h
      · have : v 3 ∈ ({u 2} : Finset D₀) := by rw [h]; simp
        exact absurd ((Finset.mem_singleton.mp this).symm.trans hu3.symm) hu23
      · exact absurd (Finset.singleton_injective h) hne
    · have hu2_in : ({u 2} : Finset D₀) ∈ block3 v := by rw [← h3]; simp [block2]
      simp only [block3, Finset.mem_insert, Finset.mem_singleton] at hu2_in
      rcases hu2_in with h | h <;>
        exact absurd (Finset.mem_singleton.mp (by rw [h]; simp)).symm hne
    · have hu2_in : ({u 2} : Finset D₀) ∈ block4 v := by rw [← h4]; simp [block2]
      simp only [block4, Finset.mem_singleton] at hu2_in
      exact absurd ((Finset.singleton_injective hu2_in).trans hu3.symm) hu23
  rcases hstep with ⟨hu0, hv0, hv2⟩
  have hb2v : block2 v ∈ rawFiveTuple u := by rw [huv]; simp [rawFiveTuple]
  simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton] at hb2v
  rcases hb2v with h1 | h2 | h3 | h4
  · have hmem : ({u 0, u 2} : Finset D₀) ∈ block2 v := by rw [h1]; simp [block1]
    simp only [block2, Finset.mem_insert, Finset.mem_singleton, hu0, hv0, hv2, ← hu3] at hmem
    rcases hmem with h | h
    · have : u 3 ∈ ({u 2, u 2} : Finset D₀) := by rw [h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at this
      exact hu23 this.symm
    · have : u 2 ∈ ({u 3} : Finset D₀) := by rw [← h]; simp
      exact hu23 (Finset.mem_singleton.mp this)
  · have hmem : ({u 2} : Finset D₀) ∈ block2 v := by rw [h2]; simp [block2]
    simp only [block2, Finset.mem_insert, Finset.mem_singleton, hv0, hv2, ← hu3] at hmem
    rcases hmem with h | h
    · have : u 3 ∈ ({u 2} : Finset D₀) := by rw [h]; simp
      exact hu23 (Finset.mem_singleton.mp this).symm
    · exact hu23 (Finset.singleton_injective h)
  · have hmem : ({v 2} : Finset D₀) ∈ block3 u := by rw [← h3]; simp [block2]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton, hv2] at hmem
    rcases hmem with h | h <;>
      exact hu23 (Finset.mem_singleton.mp (by rw [h]; simp : u 2 ∈ {u 3}))
  · have hmem : ({v 0, v 3} : Finset D₀) ∈ block4 u := by rw [← h4]; simp [block2]
    simp only [block4, Finset.mem_singleton, hv0, ← hu3] at hmem
    exact hu23 (Finset.mem_singleton.mp (by rw [← hmem]; simp))

private lemma rawFiveTuple_third_coord {D₀ : Type u} [DecidableEq D₀] {x y : Fin 5 → D₀}
    (hxy : rawFiveTuple x = rawFiveTuple y) (h3 : x 3 = y 3) : x 2 = y 2 := by
  by_contra hne
  by_cases hx23 : x 2 = x 3
  · have hy23 : y 2 ≠ y 3 := fun hy ↦ hne (hx23.trans (h3.trans hy.symm))
    exact rawFiveTuple_not_third_ne hxy.symm h3.symm (Ne.symm hne) hy23
  · exact rawFiveTuple_not_third_ne hxy h3 hne hx23

private lemma rawFiveTuple_zero_mem {D₀ : Type u} [DecidableEq D₀] {u v : Fin 5 → D₀}
    (huv : rawFiveTuple u = rawFiveTuple v) (hu3 : u 3 = v 3) (hu2 : u 2 = v 2)
    (hne : u 0 ≠ v 0) : u 0 = u 2 ∨ u 0 = u 3 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hu02, hu03⟩
  have hb2u : block2 u ∈ rawFiveTuple v := by rw [← huv]; simp [rawFiveTuple]
  simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton] at hb2u
  rcases hb2u with h1 | h2 | h3 | h4
  · have hv4 : ({v 4} : Finset D₀) ∈ block2 u := by rw [h1]; simp [block1]
    have h034 : ({v 0, v 3, v 4} : Finset D₀) ∈ block2 u := by rw [h1]; simp [block1]
    simp only [block2, Finset.mem_insert, Finset.mem_singleton] at hv4 h034
    have hv4_eq : v 4 = u 2 := by
      rcases hv4 with h | h
      · have hu04 : u 0 = v 4 := Finset.mem_singleton.mp (by rw [h]; simp)
        have hu34 : u 3 = v 4 := Finset.mem_singleton.mp (by rw [h]; simp)
        exact absurd (hu04.trans hu34.symm) hu03
      · exact Finset.singleton_injective h
    rcases h034 with h034_pair | h034_sing
    · have hu0_mem : u 0 ∈ ({v 0, v 3, v 4} : Finset D₀) := by rw [h034_pair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, ← hu3, hv4_eq] at hu0_mem
      rcases hu0_mem with h | h | h
      · exact hne h
      · exact hu03 h
      · exact hu02 h
    · have hv0_eq : v 0 = u 2 := Finset.mem_singleton.mp (by rw [← h034_sing]; simp)
      have hv3_eq : v 3 = u 2 := Finset.mem_singleton.mp (by rw [← h034_sing]; simp)
      have hu32 : u 3 = u 2 := hu3.trans hv3_eq
      have hu03_in : ({u 0, u 3} : Finset D₀) ∈ block1 v := by rw [← h1]; simp [block2]
      simp only [block1, Finset.mem_insert, Finset.mem_singleton, hv0_eq, hv3_eq,
        hv4_eq, ← hu2] at hu03_in
      have hv1_eq : v 1 = u 0 := by
        rcases hu03_in with h | h | h | h | h
        · have : u 0 ∈ ({u 2, v 1} : Finset D₀) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact (this.resolve_left hu02).symm
        · have : u 0 ∈ ({u 2, v 1, u 2, u 2} : Finset D₀) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at this
          exact ((this.resolve_left hu02).resolve_right hu02).symm
        · have : u 0 ∈ ({u 2, u 2} : Finset D₀) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at this
          exact absurd this hu02
        · have : u 0 ∈ ({u 2, u 2, u 2} : Finset D₀) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at this
          exact absurd this hu02
        · exact absurd (Finset.mem_singleton.mp (by rw [← h]; simp)) hu02
      have hmem3 {S : Finset D₀} (hS : S ∈ block3 v) : u 0 ∈ S ∧ u 2 ∈ S := by
        simp only [block3, Finset.mem_insert, Finset.mem_singleton, hv1_eq, ← hu2, hv3_eq] at hS
        rcases hS with rfl | rfl <;> simp
      have hb3v : block3 v ∈ rawFiveTuple u := by rw [huv]; simp [rawFiveTuple]
      simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton] at hb3v
      have hu1_eq : u 1 = u 0 := by
        rcases hb3v with g1 | g2 | g3 | g4
        · obtain ⟨h0, h2⟩ := hmem3 (by rw [g1]; simp [block1] : ({u 4} : Finset D₀) ∈ block3 v)
          exact absurd ((Finset.mem_singleton.mp h0).trans (Finset.mem_singleton.mp h2).symm) hu02
        · obtain ⟨h0, _⟩ := hmem3 (by rw [g2]; simp [block2] : ({u 2} : Finset D₀) ∈ block3 v)
          exact absurd (Finset.mem_singleton.mp h0) hu02
        · obtain ⟨h0, _⟩ := hmem3 (by rw [g3]; simp [block3] : ({u 1, u 2} : Finset D₀) ∈ block3 v)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h0
          exact (h0.resolve_right hu02).symm
        · obtain ⟨h0, _⟩ := hmem3 (by rw [g4]; simp [block4] : ({u 3} : Finset D₀) ∈ block3 v)
          exact absurd ((Finset.mem_singleton.mp h0).trans hu32) hu02
      have hb1u : block1 u ∈ rawFiveTuple v := by rw [← huv]; simp [rawFiveTuple]
      simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton] at hb1u
      have hsing_u0 : ({u 0, u 1} : Finset D₀) = {u 0} := by simp [hu1_eq]
      have hu2_in_u0 : u 2 ∈ ({u 0} : Finset D₀) := by
        rcases hb1u with k1 | k2 | k3 | k4
        · have : ({u 0} : Finset D₀) ∈ block1 v := by rw [← hsing_u0, ← k1]; simp [block1]
          simp only [block1, Finset.mem_insert, Finset.mem_singleton, hv0_eq, hv1_eq,
            ← hu2, hv3_eq, hv4_eq] at this
          rcases this with k | k | k | k | k <;> (rw [k]; simp)
        · have : ({u 0} : Finset D₀) ∈ block2 v := by rw [← hsing_u0, ← k2]; simp [block1]
          simp only [block2, Finset.mem_insert, Finset.mem_singleton, hv0_eq, ← hu2,
            hv3_eq] at this
          rcases this with k | k <;> (rw [k]; simp)
        · exact (hmem3 (by rw [← hsing_u0, ← k3]; simp [block1])).2
        · have : ({u 0} : Finset D₀) ∈ block4 v := by rw [← hsing_u0, ← k4]; simp [block1]
          simp only [block4, Finset.mem_singleton, hv3_eq] at this
          rw [this]; simp
      exact hu02 (Finset.mem_singleton.mp hu2_in_u0).symm
  · have hmem : ({u 0, u 3} : Finset D₀) ∈ block2 v := by rw [← h2]; simp [block2]
    simp only [block2, Finset.mem_insert, Finset.mem_singleton, ← hu2, ← hu3] at hmem
    rcases hmem with h | h
    · have : u 0 ∈ ({v 0, u 3} : Finset D₀) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim hne hu03
    · exact hu02 (Finset.mem_singleton.mp (by rw [← h]; simp))
  · have hu2_in : ({u 2} : Finset D₀) ∈ block3 v := by rw [← h3]; simp [block2]
    have hu03_in : ({u 0, u 3} : Finset D₀) ∈ block3 v := by rw [← h3]; simp [block2]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton, ← hu2, ← hu3] at hu2_in hu03_in
    have hv12 : v 1 = u 2 := by
      rcases hu2_in with h | h <;> exact Finset.mem_singleton.mp (by rw [h]; simp)
    rw [hv12] at hu03_in
    rcases hu03_in with h | h
    · have : u 0 ∈ ({u 2, u 2} : Finset D₀) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at this
      exact hu02 this
    · have : u 0 ∈ ({u 2, u 2, u 3} : Finset D₀) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact (this.resolve_left hu02).elim hu02 hu03
  · have hmem : ({u 0, u 3} : Finset D₀) ∈ block4 v := by rw [← h4]; simp [block2]
    simp only [block4, Finset.mem_singleton, ← hu3] at hmem
    exact hu03 (Finset.mem_singleton.mp (by rw [← hmem]; simp))

private lemma rawFiveTuple_not_swap_zero {D₀ : Type u} [DecidableEq D₀] {u v : Fin 5 → D₀}
    (huv : rawFiveTuple u = rawFiveTuple v) (hu3 : u 3 = v 3) (hu2 : u 2 = v 2)
    (hne23 : u 2 ≠ u 3) (hu0 : u 0 = u 2) (hv0 : v 0 = u 3) : False := by
  have hboth {S : Finset D₀} (hS : S ∈ block2 v) (h2 : u 2 ∈ S) (h3 : u 3 ∈ S) : False := by
    simp only [block2, Finset.mem_insert, Finset.mem_singleton, hv0, ← hu2, ← hu3] at hS
    rcases hS with rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at h2
      exact hne23 h2
    · exact hne23 (Finset.mem_singleton.mp h3).symm
  have hb2v : block2 v ∈ rawFiveTuple u := by rw [huv]; simp [rawFiveTuple]
  simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton] at hb2v
  rcases hb2v with h1 | h2 | h3 | h4
  · exact hboth (by rw [h1]; simp [block1] : ({u 0, u 3, u 4} : Finset D₀) ∈ _)
      (by simp [hu0]) (by simp)
  · exact hboth (by rw [h2]; simp [block2] : ({u 0, u 3} : Finset D₀) ∈ _)
      (by simp [hu0]) (by simp)
  · exact hboth (by rw [h3]; simp [block3] : ({u 1, u 2, u 3} : Finset D₀) ∈ _)
      (by simp) (by simp)
  · have hmem : ({v 2} : Finset D₀) ∈ block4 u := by rw [← h4]; simp [block2]
    simp only [block4, Finset.mem_singleton, ← hu2] at hmem
    exact hne23 (Finset.singleton_injective hmem)

private lemma rawFiveTuple_first_coord {D₀ : Type u} [DecidableEq D₀] {x y : Fin 5 → D₀}
    (hxy : rawFiveTuple x = rawFiveTuple y) (h3 : x 3 = y 3) (h2 : x 2 = y 2) :
    x 0 = y 0 := by
  by_contra hne
  have hx := rawFiveTuple_zero_mem hxy h3 h2 hne
  have hy := rawFiveTuple_zero_mem hxy.symm h3.symm h2.symm (Ne.symm hne)
  rcases hx with hx02 | hx03 <;> rcases hy with hy02 | hy03
  · exact hne (hx02.trans (h2.trans hy02.symm))
  · have hne23 : x 2 ≠ x 3 := fun h ↦ hne (hx02.trans (h.trans (h3.trans hy03.symm)))
    exact rawFiveTuple_not_swap_zero hxy h3 h2 hne23 hx02 (hy03.trans h3.symm)
  · have hne23 : y 2 ≠ y 3 := fun h ↦ Ne.symm hne (hy02.trans (h.trans (h3.symm.trans hx03.symm)))
    exact rawFiveTuple_not_swap_zero hxy.symm h3.symm h2.symm hne23 hy02 (hx03.trans h3)
  · exact hne (hx03.trans (h3.trans hy03.symm))

private lemma rawFiveTuple_one_mem {D₀ : Type u} [DecidableEq D₀] {u v : Fin 5 → D₀}
    (huv : rawFiveTuple u = rawFiveTuple v) (hu2 : u 2 = v 2)
    (hu3 : u 3 = v 3) (hne : u 1 ≠ v 1) : u 1 = u 2 ∨ u 1 = u 3 := by
  have hb3u : block3 u ∈ rawFiveTuple v := by rw [← huv]; simp [rawFiveTuple]
  simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton] at hb3u
  rcases hb3u with h1 | h2 | h3 | h4
  · have hv4 : ({v 4} : Finset D₀) ∈ block3 u := by rw [h1]; simp [block1]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton] at hv4
    rcases hv4 with h | h <;>
      exact Or.inl ((Finset.mem_singleton.mp (by rw [h]; simp : u 1 ∈ {v 4})).trans
        (Finset.mem_singleton.mp (by rw [h]; simp : u 2 ∈ {v 4})).symm)
  · have hv2 : ({v 2} : Finset D₀) ∈ block3 u := by rw [h2]; simp [block2]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton, ← hu2] at hv2
    rcases hv2 with h | h <;>
      exact Or.inl (Finset.mem_singleton.mp (by rw [h]; simp))
  · have hmem : ({u 1, u 2} : Finset D₀) ∈ block3 v := by rw [← h3]; simp [block3]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton, ← hu2, ← hu3] at hmem
    rcases hmem with h | h
    · have : u 1 ∈ ({v 1, u 2} : Finset D₀) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact Or.inl (this.resolve_left hne)
    · have : u 1 ∈ ({v 1, u 2, u 3} : Finset D₀) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left hne
  · have hmem : ({u 1, u 2} : Finset D₀) ∈ block4 v := by rw [← h4]; simp [block3]
    simp only [block4, Finset.mem_singleton, ← hu3] at hmem
    exact Or.inr (Finset.mem_singleton.mp (by rw [← hmem]; simp))

private lemma rawFiveTuple_not_swap_one {D₀ : Type u} [DecidableEq D₀] {u v : Fin 5 → D₀}
    (huv : rawFiveTuple u = rawFiveTuple v) (hu2 : u 2 = v 2) (hu3 : u 3 = v 3)
    (hne23 : u 2 ≠ u 3) (hu1 : u 1 = u 3) (hv1 : v 1 = u 2) : False := by
  have hb3u : block3 u ∈ rawFiveTuple v := by rw [← huv]; simp [rawFiveTuple]
  simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton] at hb3u
  rcases hb3u with h1 | h2 | h3 | h4
  · have hv4 : ({v 4} : Finset D₀) ∈ block3 u := by rw [h1]; simp [block1]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton, hu1] at hv4
    rcases hv4 with h | h <;>
      exact hne23 ((Finset.mem_singleton.mp (by rw [h]; simp : u 2 ∈ {v 4})).trans
        (Finset.mem_singleton.mp (by rw [h]; simp : u 3 ∈ {v 4})).symm)
  · have hv2 : ({v 2} : Finset D₀) ∈ block3 u := by rw [h2]; simp [block2]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton, hu1, ← hu2] at hv2
    rcases hv2 with h | h <;>
      exact hne23 (Finset.mem_singleton.mp (by rw [h]; simp)).symm
  · have hv12 : ({v 1, v 2} : Finset D₀) ∈ block3 u := by rw [h3]; simp [block3]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton, hu1, hv1, ← hu2] at hv12
    rcases hv12 with h | h <;>
      exact hne23 (by
        have : u 3 ∈ ({u 2, u 2} : Finset D₀) := by rw [h]; simp
        exact (by simpa using this : u 3 = u 2).symm)
  · have hv3 : ({v 3} : Finset D₀) ∈ block3 u := by rw [h4]; simp [block4]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton, hu1, ← hu3] at hv3
    rcases hv3 with h | h <;>
      exact hne23 (Finset.mem_singleton.mp (by rw [h]; simp))

private lemma rawFiveTuple_second_coord {D₀ : Type u} [DecidableEq D₀] {x y : Fin 5 → D₀}
    (hxy : rawFiveTuple x = rawFiveTuple y) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) : x 1 = y 1 := by
  by_contra hne
  have hx := rawFiveTuple_one_mem hxy h2 h3 hne
  have hy := rawFiveTuple_one_mem hxy.symm h2.symm h3.symm (Ne.symm hne)
  rcases hx with hx12 | hx13 <;> rcases hy with hy12 | hy13
  · exact hne (hx12.trans (h2.trans hy12.symm))
  · have hne23 : y 2 ≠ y 3 := fun h ↦ hne (hx12.trans (h2.trans (h.trans hy13.symm)))
    exact rawFiveTuple_not_swap_one hxy.symm h2.symm h3.symm hne23 hy13 (hx12.trans h2)
  · have hne23 : x 2 ≠ x 3 := fun h ↦ hne (hx13.trans (h.symm.trans (h2.trans hy12.symm)))
    exact rawFiveTuple_not_swap_one hxy h2 h3 hne23 hx13 (hy12.trans h2.symm)
  · exact hne (hx13.trans (h3.trans hy13.symm))

private lemma block1_mem_other_blocks {D₀ : Type u} [DecidableEq D₀] {u : Fin 5 → D₀}
    (h : block1 u = block2 u ∨ block1 u = block3 u ∨ block1 u = block4 u) :
    u 4 = u 2 := by
  rcases h with h2 | h3 | h4
  · have hu4 : ({u 4} : Finset D₀) ∈ block2 u := by rw [← h2]; simp [block1]
    simp only [block2, Finset.mem_insert, Finset.mem_singleton] at hu4
    rcases hu4 with hpair | hsing
    · have hu04 : u 0 = u 4 := Finset.mem_singleton.mp (by rw [hpair]; simp)
      have hu34 : u 3 = u 4 := Finset.mem_singleton.mp (by rw [hpair]; simp)
      have hu02 : ({u 0, u 2} : Finset D₀) ∈ block2 u := by rw [← h2]; simp [block1]
      simp only [block2, Finset.mem_insert, Finset.mem_singleton, hu04, hu34] at hu02
      rcases hu02 with g | g
      · have : u 2 ∈ ({u 4, u 4} : Finset D₀) := by rw [← g]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at this
        exact this.symm
      · exact Finset.mem_singleton.mp (by rw [← g]; simp)
    · exact Finset.singleton_injective hsing
  · have hu4 : ({u 4} : Finset D₀) ∈ block3 u := by rw [← h3]; simp [block1]
    simp only [block3, Finset.mem_insert, Finset.mem_singleton] at hu4
    rcases hu4 with g | g <;>
      exact (Finset.mem_singleton.mp (by rw [g]; simp)).symm
  · have hu4 : ({u 4} : Finset D₀) ∈ block4 u := by rw [← h4]; simp [block1]
    have hu02 : ({u 0, u 2} : Finset D₀) ∈ block4 u := by rw [← h4]; simp [block1]
    simp only [block4, Finset.mem_singleton] at hu4 hu02
    have hu43 : u 4 = u 3 := Finset.singleton_injective hu4
    have hu23 : u 2 = u 3 := Finset.mem_singleton.mp (by rw [← hu02]; simp)
    exact hu43.trans hu23.symm

private lemma block1_eq_fourth {D₀ : Type u} [DecidableEq D₀] {u v : Fin 5 → D₀}
    (hb1 : block1 u = block1 v) (hne : u 4 ≠ v 4) : u 4 = v 0 := by
  have hu4 : ({u 4} : Finset D₀) ∈ block1 v := by rw [← hb1]; simp [block1]
  simp only [block1, Finset.mem_insert, Finset.mem_singleton] at hu4
  rcases hu4 with h | h | h | h | h
  · exact (Finset.mem_singleton.mp (by rw [h]; simp)).symm
  · exact (Finset.mem_singleton.mp (by rw [h]; simp)).symm
  · exact (Finset.mem_singleton.mp (by rw [h]; simp)).symm
  · exact (Finset.mem_singleton.mp (by rw [h]; simp)).symm
  · exact absurd (Finset.singleton_injective h) hne

private lemma rawFiveTuple_fifth_coord {D₀ : Type u} [DecidableEq D₀] {x y : Fin 5 → D₀}
    (hxy : rawFiveTuple x = rawFiveTuple y) (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x 4 = y 4 := by
  by_contra hne
  by_cases hb1 : block1 x = block1 y
  · have hx4 : x 4 = y 0 := block1_eq_fourth hb1 hne
    have hy4 : y 4 = x 0 := block1_eq_fourth hb1.symm (Ne.symm hne)
    exact hne (hx4.trans (h0.symm.trans hy4.symm))
  · have hb2_eq : block2 y = block2 x := by simp [block2, h0, h2, h3]
    have hb3_eq : block3 y = block3 x := by simp [block3, h1, h2, h3]
    have hb4_eq : block4 y = block4 x := by simp [block4, h3]
    have hx_in : block1 x ∈ rawFiveTuple y := by rw [← hxy]; simp [rawFiveTuple]
    have hy_in : block1 y ∈ rawFiveTuple x := by rw [hxy]; simp [rawFiveTuple]
    simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton,
      hb2_eq, hb3_eq, hb4_eq] at hx_in
    simp only [rawFiveTuple, Finset.mem_insert, Finset.mem_singleton,
      ← hb2_eq, ← hb3_eq, ← hb4_eq] at hy_in
    have hx42 : x 4 = x 2 := block1_mem_other_blocks (hx_in.resolve_left hb1)
    have hy42 : y 4 = y 2 := block1_mem_other_blocks (hy_in.resolve_left (Ne.symm hb1))
    exact hne (hx42.trans (h2.trans hy42.symm))

/-- The explicit 5-tuple encoding `fiveTupleFn` is injective over any domain $D_0$. -/
theorem fiveTupleFn_injective (D₀ : Type u) :
    Function.Injective (fiveTupleFn D₀) := by
  classical
  intro x y hxy
  have hraw : rawFiveTuple x = rawFiveTuple y := by
    simpa only [toRaw3_fiveTupleFn] using congrArg toRaw3 hxy
  have h3 : x 3 = y 3 := rawFiveTuple_fourth_coord hraw
  have h2 : x 2 = y 2 := rawFiveTuple_third_coord hraw h3
  have h0 : x 0 = y 0 := rawFiveTuple_first_coord hraw h3 h2
  have h1 : x 1 = y 1 := rawFiveTuple_second_coord hraw h2 h3
  have h4 : x 4 = y 4 := rawFiveTuple_fifth_coord hraw h0 h1 h2 h3
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- The pair $(5, 3)$ is a good pair over any domain $D_0$. -/
theorem isGoodPair_five_three (D₀ : Type u) : IsGoodPair D₀ 5 3 :=
  ⟨by decide, by decide, fiveTupleFn D₀,
    fiveTupleFn_mem_fnClass D₀, fiveTupleFn_injective D₀⟩

end FiveTupleEncoding

end Papers.arxiv_2606_18474
