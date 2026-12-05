module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Kubyshkina and Mattia Petrolo,
   "Ignorance with(out) Grasping", arXiv:2603.09569 (arXiv:2603.09569v1,
   Ignorance_without_grasping.tex), https://arxiv.org/abs/2603.09569v1. Original paper copyright
   (c) 2026 Ekaterina Kubyshkina and Mattia Petrolo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Basic.Rel
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Topic Models and Topic-Sensitive Kripke Models

This module formalizes the topic models (`TopicModel`), canonical two-set topic lattices
(`TwoSetTopic`), and topic-sensitive Kripke models (`TopicSensitiveModel`) used as the shared
semantic carrier for the hyperintensional ignorance logics `HIW`, `HIU`, and `HDI` in Ekaterina
Kubyshkina and Mattia Petrolo, *Ignorance with(out) Grasping* (`arXiv:2603.09569v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_09569.TopicModel`: topic carrier `(T, ⊔, topicAssign, grasped)` over a
  join-semilattice `[SemilatticeSup T]`.
- `Papers.arxiv_2603_09569.topicParthood_iff_sup_eq_right`: topic parthood `a ≤ b ↔ a ⊔ b = b`.
- `Papers.arxiv_2603_09569.TopicModel.ofGraspedSet`: two-element `Bool` topic model from a
  grasped-variable set `S : Set K`.
- `Papers.arxiv_2603_09569.TwoSetTopic`, `Papers.arxiv_2603_09569.TwoSetTopic.topicModel`:
  canonical two-set topic carrier `{Sᶜ, S}` and its `TopicModel`.
- `Papers.arxiv_2603_09569.TopicSensitiveModel`: topic-sensitive Kripke model `(W, R, v, T)`.
- `Papers.arxiv_2603_09569.exists_nontrivial_topicSensitiveModel`: non-vacuity witness on
  nontrivial world and topic carriers.

## Source correspondence

- `Ignorance_without_grasping.tex` (Section 3.1, lines 262–290): `TopicModel`,
  `topicParthood_iff_sup_eq_right`,
  `TopicSensitiveModel`.
- `Ignorance_without_grasping.tex` (Appendices A–C): `TwoSetTopic`,
  `TwoSetTopic.topicModel`.

## Formalization Notes

See `README.md#formalization-notes` (note on canonical topic-set orientation in
`\label{canmodID}`).
-/

@[expose] public section

namespace Papers.arxiv_2603_09569

section TopicModels

universe u t w

/-- A topic model `(T, ⊔, topicAssign, grasped)` consisting of a join-semilattice `T` of topics,
a topic assignment `topicAssign : K → T` on propositional variables, and a designated grasped-topic
fusion `grasped : T`. -/
@[ext]
structure TopicModel (K : Type u) (T : Type t) [SemilatticeSup T] where
  /-- Assignment of a topic to each propositional variable. -/
  topicAssign : K → T
  /-- Totality of topics grasped by the agent. -/
  grasped : T

/-- Topic parthood `a ≤ b` coincides with `a ⊔ b = b` in any join-semilattice. -/
theorem topicParthood_iff_sup_eq_right {T : Type t} [SemilatticeSup T] (a b : T) :
    a ≤ b ↔ a ⊔ b = b := sup_eq_right.symm

namespace TopicModel

/-- Any topic model witnesses that its topic carrier `T` is nonempty via `grasped`. -/
theorem nonempty_carrier {K : Type u} {T : Type t} [SemilatticeSup T]
    (M : TopicModel K T) : Nonempty T := ⟨M.grasped⟩

/-- Canonical two-element `Bool` topic model determined by a set `S : Set K` of grasped
propositional variables: `grasped = false` and `topicAssign p ≤ grasped ↔ p ∈ S`. -/
noncomputable def ofGraspedSet {K : Type u} (S : Set K) : TopicModel K Bool where
  topicAssign p := by classical exact decide (p ∉ S)
  grasped := false

theorem ofGraspedSet_grasped {K : Type u} (S : Set K) :
    (ofGraspedSet S).grasped = false := rfl

theorem ofGraspedSet_topicAssign_eq_false {K : Type u} {S : Set K} {p : K} (hp : p ∈ S) :
    (ofGraspedSet S).topicAssign p = false := by
  classical simp [ofGraspedSet, hp]

theorem ofGraspedSet_topicAssign_eq_true {K : Type u} {S : Set K} {p : K} (hp : p ∉ S) :
    (ofGraspedSet S).topicAssign p = true := by
  classical simp [ofGraspedSet, hp]

@[simp] theorem ofGraspedSet_topicAssign_le_grasped_iff {K : Type u} (S : Set K) (p : K) :
    (ofGraspedSet S).topicAssign p ≤ (ofGraspedSet S).grasped ↔ p ∈ S := by
  by_cases hp : p ∈ S
  · simp [ofGraspedSet_grasped, ofGraspedSet_topicAssign_eq_false hp, hp]
  · simp [ofGraspedSet_grasped, ofGraspedSet_topicAssign_eq_true hp, hp]

end TopicModel

/-- Two-set topic carrier `{Sᶜ, S} ⊆ Set K` used in canonical models where `S` is the set of
grasped propositional variables. -/
@[ext]
structure TwoSetTopic (K : Type u) (S : Set K) : Type u where
  /-- Underlying subset of propositional variables. -/
  carrier : Set K
  /-- Every topic element equals either `Sᶜ` (ungrasped) or `S` (grasped). -/
  mem_pair : carrier = Sᶜ ∨ carrier = S

namespace TwoSetTopic

variable {K : Type u} {S : Set K}

/-- The ungrasped topic `Sᶜ` in `TwoSetTopic K S`. -/
def ungrasped (S : Set K) : TwoSetTopic K S := ⟨Sᶜ, Or.inl rfl⟩

/-- The grasped topic `S` in `TwoSetTopic K S`. -/
def grasped (S : Set K) : TwoSetTopic K S := ⟨S, Or.inr rfl⟩

/-- Topic fusion `⊔` on `TwoSetTopic K S`, returning `ungrasped S` whenever either argument is
`Sᶜ` and `grasped S` otherwise. -/
noncomputable instance instMax : Max (TwoSetTopic K S) where
  max x y := @ite _ (x.carrier = Sᶜ ∨ y.carrier = Sᶜ) (Classical.propDecidable _)
    (ungrasped S) (grasped S)

private lemma max_eq_ite (x y : TwoSetTopic K S) :
    x ⊔ y = @ite _ (x.carrier = Sᶜ ∨ y.carrier = Sᶜ) (Classical.propDecidable _)
      (ungrasped S) (grasped S) := rfl

private lemma subsingleton_of_eq_compl (h : S = Sᶜ) (x y : TwoSetTopic K S) : x = y := by
  ext1; rcases x.mem_pair with hx | hx <;> rcases y.mem_pair with hy | hy <;>
    rw [hx, hy] <;> first | exact h | exact h.symm

/-- Join-semilattice structure on `TwoSetTopic K S` with bottom `grasped S` (`S`) and top
`ungrasped S` (`Sᶜ`). -/
noncomputable instance instSemilatticeSup : SemilatticeSup (TwoSetTopic K S) :=
  SemilatticeSup.mk'
    (fun x y ↦ by
      by_cases h : S = Sᶜ
      · exact subsingleton_of_eq_compl h _ _
      · rcases x.mem_pair with hx | hx <;> rcases y.mem_pair with hy | hy <;>
          simp [max_eq_ite, ungrasped, grasped, hx, hy, h])
    (fun x y z ↦ by
      by_cases h : S = Sᶜ
      · exact subsingleton_of_eq_compl h _ _
      · rcases x.mem_pair with hx | hx <;> rcases y.mem_pair with hy | hy <;>
          rcases z.mem_pair with hz | hz <;>
          simp [max_eq_ite, ungrasped, grasped, hx, hy, hz, h])
    (fun x ↦ by
      by_cases h : S = Sᶜ
      · exact subsingleton_of_eq_compl h _ _
      · rcases x.mem_pair with hx | hx <;> ext <;>
          simp [max_eq_ite, ungrasped, grasped, hx, h])

/-- Canonical two-set topic model `TopicModel K (TwoSetTopic K S)` associated with a set
`S : Set K` of grasped propositional variables. -/
noncomputable def topicModel (S : Set K) : TopicModel K (TwoSetTopic K S) where
  topicAssign p := @ite _ (p ∈ S) (Classical.propDecidable _) (grasped S) (ungrasped S)
  grasped := grasped S

theorem topicModel_grasped (S : Set K) : (topicModel S).grasped = grasped S := rfl

@[simp] theorem topicModel_topicAssign_le_grasped_iff (S : Set K) (p : K) :
    (topicModel S).topicAssign p ≤ (topicModel S).grasped ↔ p ∈ S := by
  change (topicModel S).topicAssign p ⊔ grasped S = grasped S ↔ p ∈ S
  by_cases hp : p ∈ S
  · simp [topicModel, hp]
  · have hne : Sᶜ ≠ S := fun h ↦ by have hmem : p ∈ Sᶜ := hp; rw [h] at hmem; exact hp hmem
    simp [topicModel, hp, max_eq_ite, ungrasped, grasped, hne, TwoSetTopic.ext_iff]

/-- In `TwoSetTopic.topicModel S`, atom `p` is assigned topic `c` iff `p ∈ c.carrier`. -/
theorem topicModel_topicAssign_eq_iff (S : Set K) (p : K) (c : TwoSetTopic K S) :
    (topicModel S).topicAssign p = c ↔ p ∈ c.carrier := by
  by_cases hp : p ∈ S
  · have hne : S ≠ Sᶜ := fun h ↦ by have hmem : p ∈ Sᶜ := h ▸ hp; exact hmem hp
    rcases c.mem_pair with hc | hc
    · have hc' : grasped S ≠ c := fun heq ↦ hne ((congrArg TwoSetTopic.carrier heq).trans hc)
      simp [topicModel, hp, hc, hc', show ¬ (p ∈ Sᶜ) from not_not.mpr hp]
    · simp [topicModel, hp, grasped, hc, TwoSetTopic.ext_iff]
  · have hne : Sᶜ ≠ S := fun h ↦ by have hmem : p ∈ Sᶜ := hp; rw [h] at hmem; exact hp hmem
    rcases c.mem_pair with hc | hc
    · simp [topicModel, hp, ungrasped, hc, TwoSetTopic.ext_iff, show p ∈ Sᶜ from hp]
    · have hc' : ungrasped S ≠ c := fun heq ↦ hne ((congrArg TwoSetTopic.carrier heq).trans hc)
      simp [topicModel, hp, hc, hc']

end TwoSetTopic

/-- A topic-sensitive Kripke model `(W, R, v, T)` combining a relational Kripke model `(rel, val)`
with a topic model `topic`. -/
@[ext]
structure TopicSensitiveModel (K : Type u) (W : Type w) (T : Type t) [SemilatticeSup T] where
  /-- Accessibility relation `R` on possible worlds. -/
  rel : SetRel W W
  /-- Propositional valuation assigning to each variable the set of worlds where it holds. -/
  val : K → Set W
  /-- Underlying topic model assigning topics to variables and fixing grasped topics. -/
  topic : TopicModel K T

/-- Non-vacuity witness: over any nontrivial atom type `K`, there exists a topic-sensitive Kripke
model with nontrivial world and topic carriers where some variable is grasped and another is not. -/
theorem exists_nontrivial_topicSensitiveModel {K : Type u} [Nontrivial K] :
    ∃ (p q : K) (M : TopicSensitiveModel K Bool Bool),
      M.topic.topicAssign p ≤ M.topic.grasped ∧ ¬ (M.topic.topicAssign q ≤ M.topic.grasped) := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne K
  refine ⟨p, q, ⟨{(false, true)}, fun _ ↦ {false}, TopicModel.ofGraspedSet {p}⟩, ?_⟩
  simp [hpq.symm]

end TopicModels

end Papers.arxiv_2603_09569
