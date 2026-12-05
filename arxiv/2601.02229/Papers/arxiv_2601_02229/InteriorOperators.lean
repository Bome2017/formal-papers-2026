module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas H Hamel, "Extended real number
   arithmetics via Dedekind cuts", arXiv:2601.02229, https://arxiv.org/abs/2601.02229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ResiduatedNucleus
public import Papers.arxiv_2601_02229.Cuts

import Mathlib.Tactic.Linarith

/-!
# Kuratowski Interior Operators and Cut Bijections

This module formalizes the second half of Section 3 of Andreas H. Hamel,
*Extended real number arithmetics via Dedekind cuts* (`arXiv:2601.02229`):

- **Kuratowski interior operators $I$ and $J$**: the interior maps
  $I : \mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+) \to \mathcal{L}$ and
  $J : \mathcal{P}(\mathbb{Q}, \mathbb{Q}_+) \to \mathcal{U}$ removing greatest/least elements,
  their order-theoretic characterizations, and their Kuratowski interior axioms.
- **Pairwise bijections among $\mathcal{D}_L$, $\mathcal{D}_U$, $\mathcal{L}$, and $\mathcal{U}$**:
  explicit equivalences between lower/upper cut pairs and lower/upper sets, together with the
  complement-interior bijection $A \mapsto J(\mathbb{Q} \setminus A)$ between $\mathcal{L}$ and
  $\mathcal{U}$.

## Main declarations

- `Papers.arxiv_2601_02229.lowerInteriorSet`, `Papers.arxiv_2601_02229.lowerInterior`,
  `Papers.arxiv_2601_02229.lowerInterior_isKuratowskiInterior`,
  `Papers.arxiv_2601_02229.lowerInterior_isInteriorOperator`
- `Papers.arxiv_2601_02229.upperInteriorSet`, `Papers.arxiv_2601_02229.upperInterior`,
  `Papers.arxiv_2601_02229.upperInterior_isKuratowskiInterior`,
  `Papers.arxiv_2601_02229.upperInterior_isInteriorOperator`
- `Papers.arxiv_2601_02229.lowerCutPairEquivLowerCut`,
  `Papers.arxiv_2601_02229.upperCutPairEquivUpperCut`,
  `Papers.arxiv_2601_02229.lowerCutEquivUpperCut`,
  `Papers.arxiv_2601_02229.lowerCutPairEquivUpperCutPair`,
  `Papers.arxiv_2601_02229.lowerCutPairEquivUpperCut`,
  `Papers.arxiv_2601_02229.upperCutPairEquivLowerCut`

## Source correspondence

From `ExtendedDedekind01-26.tex`:

- `\label{PropIntensiveClosure}`: `lowerInteriorSet`, `mem_lowerInteriorSet_iff`,
  `lowerInterior`, `lowerInterior_isKuratowskiInterior`, `lowerInterior_isInteriorOperator`
- `\label{RemUpperSets}`: `upperInteriorSet`, `mem_upperInteriorSet_iff`, `upperInterior`,
  `upperInterior_isKuratowskiInterior`, `upperInterior_isInteriorOperator`
- `\label{ThmOneToOneStructures}`: `lowerCutPairEquivLowerCut`, `upperCutPairEquivUpperCut`,
  `lowerCutEquivUpperCut`, `lowerCutPairEquivUpperCutPair`, `lowerCutPairEquivUpperCut`,
  `upperCutPairEquivLowerCut`

## Formalization Notes

None in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2601_02229

open Set

/-! ### Kuratowski interior operators $I$ and $J$ -/

section InteriorOperators

/-- Pointwise formula for the interior map $I(A)$: removes the greatest element of $A$ if one
exists, and leaves $A$ unchanged otherwise. -/
noncomputable def lowerInteriorSet (A : Set ℚ) : Set ℚ := by
  classical exact if h : ∃ a ∈ A, ∀ x ∈ A, x ≤ a then A \ {Classical.choose h} else A

/-- For any downward-closed set $A \in \mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+)$, $p \in I(A)$
if and only if $p$ is strictly below some element of $A$. -/
theorem mem_lowerInteriorSet_iff (A : LowerSetQ) (p : ℚ) :
    p ∈ lowerInteriorSet A ↔ ∃ a ∈ A, p < a := by
  classical
  unfold lowerInteriorSet
  split_ifs with h
  · set a₀ := Classical.choose h
    obtain ⟨ha₀, hmax⟩ := Classical.choose_spec h
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hpA, hpne⟩ ↦ ⟨a₀, ha₀, lt_of_le_of_ne (hmax p hpA) hpne⟩, fun ⟨a, ha, hpa⟩ ↦ ?_⟩
    refine ⟨A.downward hpa ha, fun heq ↦ ?_⟩
    subst heq
    exact not_lt_of_ge (hmax a ha) hpa
  · push Not at h
    refine ⟨fun hpA ↦ h p hpA, fun ⟨a, ha, hpa⟩ ↦ A.downward hpa ha⟩

/-- The Kuratowski interior operator $I : \mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+) \to
\mathcal{L}$. -/
noncomputable def lowerInterior (A : LowerSetQ) : LowerCut where
  carrier := lowerInteriorSet A
  downward a a' ha'a ha := by
    rw [mem_lowerInteriorSet_iff] at ha ⊢
    obtain ⟨b, hb, hab⟩ := ha
    exact ⟨b, hb, ha'a.trans hab⟩
  no_greatest a ha := by
    rw [mem_lowerInteriorSet_iff] at ha
    obtain ⟨b, hb, hab⟩ := ha
    refine ⟨(a + b) / 2, ?_, by linarith⟩
    rw [mem_lowerInteriorSet_iff]
    exact ⟨b, hb, by linarith⟩

@[simp]
theorem mem_lowerInterior (A : LowerSetQ) (p : ℚ) :
    p ∈ lowerInterior A ↔ ∃ a ∈ A, p < a :=
  mem_lowerInteriorSet_iff A p

/-- On an element $A \in \mathcal{L}$, $I(A) = A$. -/
@[simp]
theorem lowerInterior_of_lowerCut (A : LowerCut) : lowerInterior A.toLowerSetQ = A := by
  ext p
  change p ∈ lowerInterior A.toLowerSetQ ↔ p ∈ A
  rw [mem_lowerInterior]
  exact ⟨fun ⟨a, ha, hpa⟩ ↦ A.downward hpa ha, fun hp ↦ A.no_greatest p hp⟩

/-- $I(\emptyset) = \emptyset$. -/
@[simp]
theorem lowerInterior_empty : lowerInterior ⟨∅, fun _ _ _ h ↦ h.elim⟩ = LowerCut.empty := by
  ext p
  change p ∈ lowerInterior _ ↔ p ∈ LowerCut.empty
  rw [mem_lowerInterior]
  exact ⟨fun ⟨_, ha, _⟩ ↦ ha.elim, fun hp ↦ hp.elim⟩

/-- $I(\mathbb{Q}) = \mathbb{Q}$. -/
@[simp]
theorem lowerInterior_univ :
    lowerInterior ⟨Set.univ, fun _ _ _ _ ↦ Set.mem_univ _⟩ = LowerCut.univ := by
  ext p
  change p ∈ lowerInterior _ ↔ p ∈ LowerCut.univ
  rw [mem_lowerInterior]
  exact ⟨fun _ ↦ Set.mem_univ p, fun _ ↦ ⟨p + 1, Set.mem_univ _, lt_add_one p⟩⟩

/-- The Kuratowski interior axioms for $I$ on $\mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+)$:
$I(\mathbb{Q}) = \mathbb{Q}$, $I(A) \subseteq A$, $I(I(A)) = I(A)$, and
$I(A \cap A') = I(A) \cap I(A')$. -/
theorem lowerInterior_isKuratowskiInterior :
    (lowerInterior ⟨Set.univ, fun _ _ _ _ ↦ Set.mem_univ _⟩ = LowerCut.univ) ∧
      (∀ A : LowerSetQ, (lowerInterior A : Set ℚ) ⊆ A) ∧
      (∀ A : LowerSetQ, lowerInterior (lowerInterior A).toLowerSetQ = lowerInterior A) ∧
      (∀ A A' : LowerSetQ,
        (lowerInterior ⟨(A : Set ℚ) ∩ A', fun _ _ hlt hmem ↦
          ⟨A.downward hlt hmem.1, A'.downward hlt hmem.2⟩⟩ : Set ℚ) =
          (lowerInterior A : Set ℚ) ∩ (lowerInterior A' : Set ℚ)) := by
  refine ⟨lowerInterior_univ, fun A p hp ↦ ?_, fun A ↦ lowerInterior_of_lowerCut _, ?_⟩
  · obtain ⟨a, ha, hpa⟩ := (mem_lowerInterior A p).1 hp
    exact A.downward hpa ha
  · intro A A'
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_lowerInterior]
    refine ⟨fun ⟨a, ⟨ha, ha'⟩, hpa⟩ ↦ ⟨⟨a, ha, hpa⟩, ⟨a, ha', hpa⟩⟩, ?_⟩
    rintro ⟨⟨a, ha, hpa⟩, ⟨a', ha', hpa'⟩⟩
    refine ⟨min a a', ⟨?_, ?_⟩, lt_min hpa hpa'⟩
    · rcases le_total a a' with hle | hle
      · rwa [min_eq_left hle]
      · rw [min_eq_right hle]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact ha
        · exact A.downward hlt ha
    · rcases le_total a a' with hle | hle
      · rw [min_eq_left hle]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact ha'
        · exact A'.downward hlt ha'
      · rwa [min_eq_right hle]

/-- $I$ is an interior operator on $\mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+)$ in the sense of
`ResiduatedLattice.IsInteriorOperator`. -/
theorem lowerInterior_isInteriorOperator :
    let : PartialOrder LowerSetQ := PartialOrder.lift (fun A : LowerSetQ ↦ (A : Set ℚ))
      SetLike.coe_injective
    ResiduatedLattice.IsInteriorOperator (fun A : LowerSetQ ↦ (lowerInterior A).toLowerSetQ) := by
  let : PartialOrder LowerSetQ := PartialOrder.lift (fun A : LowerSetQ ↦ (A : Set ℚ))
    SetLike.coe_injective
  refine ⟨fun A A' hAA' p hp ↦ ?_, fun A ↦ ?_, fun A ↦ lowerInterior_isKuratowskiInterior.2.1 A⟩
  · obtain ⟨a, ha, hpa⟩ := (mem_lowerInterior A p).1 hp
    exact (mem_lowerInterior A' p).2 ⟨a, hAA' ha, hpa⟩
  · ext p
    exact Set.ext_iff.1 (congrArg SetLike.coe (lowerInterior_of_lowerCut (lowerInterior A))) p

/-- Pointwise formula for the upper interior map $J(B)$: removes the least element of $B$ if one
exists, and leaves $B$ unchanged otherwise. -/
noncomputable def upperInteriorSet (B : Set ℚ) : Set ℚ := by
  classical exact if h : ∃ b ∈ B, ∀ x ∈ B, b ≤ x then B \ {Classical.choose h} else B

/-- For any upward-closed set $B \in \mathcal{P}(\mathbb{Q}, \mathbb{Q}_+)$, $q \in J(B)$
if and only if $q$ is strictly above some element of $B$. -/
theorem mem_upperInteriorSet_iff (B : UpperSetQ) (q : ℚ) :
    q ∈ upperInteriorSet B ↔ ∃ b ∈ B, b < q := by
  classical
  unfold upperInteriorSet
  split_ifs with h
  · set b₀ := Classical.choose h
    obtain ⟨hb₀, hmin⟩ := Classical.choose_spec h
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hqB, hqne⟩ ↦ ⟨b₀, hb₀, lt_of_le_of_ne (hmin q hqB) (Ne.symm hqne)⟩,
      fun ⟨b, hb, hbq⟩ ↦ ?_⟩
    refine ⟨B.upward hbq hb, fun heq ↦ ?_⟩
    subst heq
    exact not_lt_of_ge (hmin b hb) hbq
  · push Not at h
    refine ⟨fun hqB ↦ h q hqB, fun ⟨b, hb, hbq⟩ ↦ B.upward hbq hb⟩

/-- The Kuratowski interior operator $J : \mathcal{P}(\mathbb{Q}, \mathbb{Q}_+) \to
\mathcal{U}$. -/
noncomputable def upperInterior (B : UpperSetQ) : UpperCut where
  carrier := upperInteriorSet B
  upward b b' hbb' hb := by
    rw [mem_upperInteriorSet_iff] at hb ⊢
    obtain ⟨a, ha, hab⟩ := hb
    exact ⟨a, ha, hab.trans hbb'⟩
  no_least b hb := by
    rw [mem_upperInteriorSet_iff] at hb
    obtain ⟨a, ha, hab⟩ := hb
    refine ⟨(a + b) / 2, ?_, by linarith⟩
    rw [mem_upperInteriorSet_iff]
    exact ⟨a, ha, by linarith⟩

@[simp]
theorem mem_upperInterior (B : UpperSetQ) (q : ℚ) :
    q ∈ upperInterior B ↔ ∃ b ∈ B, b < q :=
  mem_upperInteriorSet_iff B q

/-- On an element $B \in \mathcal{U}$, $J(B) = B$. -/
@[simp]
theorem upperInterior_of_upperCut (B : UpperCut) : upperInterior B.toUpperSetQ = B := by
  ext q
  change q ∈ upperInterior B.toUpperSetQ ↔ q ∈ B
  rw [mem_upperInterior]
  exact ⟨fun ⟨b, hb, hbq⟩ ↦ B.upward hbq hb, fun hq ↦ B.no_least q hq⟩

/-- $J(\emptyset) = \emptyset$. -/
@[simp]
theorem upperInterior_empty : upperInterior ⟨∅, fun _ _ _ h ↦ h.elim⟩ = UpperCut.empty := by
  ext q
  change q ∈ upperInterior _ ↔ q ∈ UpperCut.empty
  rw [mem_upperInterior]
  exact ⟨fun ⟨_, hb, _⟩ ↦ hb.elim, fun hq ↦ hq.elim⟩

/-- $J(\mathbb{Q}) = \mathbb{Q}$. -/
@[simp]
theorem upperInterior_univ :
    upperInterior ⟨Set.univ, fun _ _ _ _ ↦ Set.mem_univ _⟩ = UpperCut.univ := by
  ext q
  change q ∈ upperInterior _ ↔ q ∈ UpperCut.univ
  rw [mem_upperInterior]
  exact ⟨fun _ ↦ Set.mem_univ q, fun _ ↦ ⟨q - 1, Set.mem_univ _, sub_one_lt q⟩⟩

/-- The Kuratowski interior axioms for $J$ on $\mathcal{P}(\mathbb{Q}, \mathbb{Q}_+)$:
$J(\mathbb{Q}) = \mathbb{Q}$, $J(B) \subseteq B$, $J(J(B)) = J(B)$, and
$J(B \cap B') = J(B) \cap J(B')$. -/
theorem upperInterior_isKuratowskiInterior :
    (upperInterior ⟨Set.univ, fun _ _ _ _ ↦ Set.mem_univ _⟩ = UpperCut.univ) ∧
      (∀ B : UpperSetQ, (upperInterior B : Set ℚ) ⊆ B) ∧
      (∀ B : UpperSetQ, upperInterior (upperInterior B).toUpperSetQ = upperInterior B) ∧
      (∀ B B' : UpperSetQ,
        (upperInterior ⟨(B : Set ℚ) ∩ B', fun _ _ hlt hmem ↦
          ⟨B.upward hlt hmem.1, B'.upward hlt hmem.2⟩⟩ : Set ℚ) =
          (upperInterior B : Set ℚ) ∩ (upperInterior B' : Set ℚ)) := by
  refine ⟨upperInterior_univ, fun B q hq ↦ ?_, fun B ↦ upperInterior_of_upperCut _, ?_⟩
  · obtain ⟨b, hb, hbq⟩ := (mem_upperInterior B q).1 hq
    exact B.upward hbq hb
  · intro B B'
    ext q
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_upperInterior]
    refine ⟨fun ⟨b, ⟨hb, hb'⟩, hbq⟩ ↦ ⟨⟨b, hb, hbq⟩, ⟨b, hb', hbq⟩⟩, ?_⟩
    rintro ⟨⟨b, hb, hbq⟩, ⟨b', hb', hbq'⟩⟩
    refine ⟨max b b', ⟨?_, ?_⟩, max_lt hbq hbq'⟩
    · rcases le_total b b' with hle | hle
      · rw [max_eq_right hle]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hb
        · exact B.upward hlt hb
      · rwa [max_eq_left hle]
    · rcases le_total b b' with hle | hle
      · rwa [max_eq_right hle]
      · rw [max_eq_left hle]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hb'
        · exact B'.upward hlt hb'

/-- $J$ is an interior operator on $\mathcal{P}(\mathbb{Q}, \mathbb{Q}_+)$ in the sense of
`ResiduatedLattice.IsInteriorOperator`. -/
theorem upperInterior_isInteriorOperator :
    let : PartialOrder UpperSetQ := PartialOrder.lift (fun B : UpperSetQ ↦ (B : Set ℚ))
      SetLike.coe_injective
    ResiduatedLattice.IsInteriorOperator (fun B : UpperSetQ ↦ (upperInterior B).toUpperSetQ) := by
  let : PartialOrder UpperSetQ := PartialOrder.lift (fun B : UpperSetQ ↦ (B : Set ℚ))
    SetLike.coe_injective
  refine ⟨fun B B' hBB' q hq ↦ ?_, fun B ↦ ?_, fun B ↦ upperInterior_isKuratowskiInterior.2.1 B⟩
  · obtain ⟨b, hb, hbq⟩ := (mem_upperInterior B q).1 hq
    exact (mem_upperInterior B' q).2 ⟨b, hBB' hb, hbq⟩
  · ext q
    exact Set.ext_iff.1 (congrArg SetLike.coe (upperInterior_of_upperCut (upperInterior B))) q

/-! ### Bijections among $\mathcal{D}_L$, $\mathcal{D}_U$, $\mathcal{L}$, and $\mathcal{U}$ -/

/-- One-to-one correspondence between $\mathcal{D}_L$ and $\mathcal{L}$. -/
def lowerCutPairEquivLowerCut : LowerCutPair ≃ LowerCut where
  toFun c :=
    { carrier := c.lower
      downward := fun _ _ ha'a ha ↦
        ((isLowerCutPair_iff c.lower c.upper).1 ⟨c, rfl, rfl⟩).2.1 _ ha _ ha'a
      no_greatest := c.no_greatest }
  invFun A :=
    { lower := A.carrier
      upper := A.carrierᶜ
      partition := fun q ↦ by
        by_cases hq : q ∈ A.carrier
        · exact ⟨Or.inl hq, fun h ↦ h.2 hq⟩
        · exact ⟨Or.inr hq, fun h ↦ hq h.1⟩
      lt_of_mem := fun p hp q hq ↦ by
        by_contra! hqp
        rcases eq_or_lt_of_le hqp with rfl | hlt
        · exact hq hp
        · exact hq (A.downward hlt hp)
      no_greatest := A.no_greatest }
  left_inv c := by
    ext : 1
    · rfl
    · exact ((isLowerCutPair_iff c.lower c.upper).1 ⟨c, rfl, rfl⟩).1.symm
  right_inv A := by
    ext q
    rfl

/-- One-to-one correspondence between $\mathcal{D}_U$ and $\mathcal{U}$. -/
def upperCutPairEquivUpperCut : UpperCutPair ≃ UpperCut where
  toFun c :=
    { carrier := c.upper
      upward := fun _ _ hbb' hb ↦
        ((isUpperCutPair_iff c.lower c.upper).1 ⟨c, rfl, rfl⟩).2.1 _ hb _ hbb'
      no_least := c.no_least }
  invFun B :=
    { lower := B.carrierᶜ
      upper := B.carrier
      partition := fun q ↦ by
        by_cases hq : q ∈ B.carrier
        · exact ⟨Or.inr hq, fun h ↦ h.1 hq⟩
        · exact ⟨Or.inl hq, fun h ↦ hq h.2⟩
      lt_of_mem := fun p hp q hq ↦ by
        by_contra! hqp
        rcases eq_or_lt_of_le hqp with rfl | hlt
        · exact hp hq
        · exact hp (B.upward hlt hq)
      no_least := B.no_least }
  left_inv c := by
    ext : 1
    · exact ((isUpperCutPair_iff c.lower c.upper).1 ⟨c, rfl, rfl⟩).1.symm
    · rfl
  right_inv B := by
    ext q
    rfl

/-- Explicit complement-interior bijection $A \mapsto J(\mathbb{Q} \setminus A)$ between
$\mathcal{L}$ and $\mathcal{U}$. -/
noncomputable def lowerCutEquivUpperCut : LowerCut ≃ UpperCut where
  toFun A := upperInterior ⟨(A : Set ℚ)ᶜ, fun _ _ hbb' hb ha' ↦ hb (A.downward hbb' ha')⟩
  invFun B := lowerInterior ⟨(B : Set ℚ)ᶜ, fun _ _ ha'a ha hb' ↦ ha (B.upward ha'a hb')⟩
  left_inv A := by
    ext p
    change p ∈ lowerInterior _ ↔ p ∈ A
    rw [mem_lowerInterior]
    refine ⟨?_, fun hpA ↦ ?_⟩
    · rintro ⟨a, ha_not, hpa⟩
      change ¬(a ∈ upperInterior _) at ha_not
      rw [mem_upperInterior] at ha_not
      by_contra hpA
      exact ha_not ⟨p, hpA, hpa⟩
    · obtain ⟨a', ha'A, hpa'⟩ := A.no_greatest p hpA
      refine ⟨a', ?_, hpa'⟩
      change ¬(a' ∈ upperInterior _)
      rw [mem_upperInterior]
      rintro ⟨b, hb_not, hba'⟩
      exact hb_not (A.downward hba' ha'A)
  right_inv B := by
    ext q
    change q ∈ upperInterior _ ↔ q ∈ B
    rw [mem_upperInterior]
    refine ⟨?_, fun hqB ↦ ?_⟩
    · rintro ⟨b, hb_not, hbq⟩
      change ¬(b ∈ lowerInterior _) at hb_not
      rw [mem_lowerInterior] at hb_not
      by_contra hqB
      exact hb_not ⟨q, hqB, hbq⟩
    · obtain ⟨b', hb'B, hb'q⟩ := B.no_least q hqB
      refine ⟨b', ?_, hb'q⟩
      change ¬(b' ∈ lowerInterior _)
      rw [mem_lowerInterior]
      rintro ⟨a, ha_not, hb'a⟩
      exact ha_not (B.upward hb'a hb'B)

/-- One-to-one correspondence between $\mathcal{D}_L$ and $\mathcal{D}_U$. -/
noncomputable def lowerCutPairEquivUpperCutPair : LowerCutPair ≃ UpperCutPair :=
  (lowerCutPairEquivLowerCut.trans lowerCutEquivUpperCut).trans upperCutPairEquivUpperCut.symm

/-- One-to-one correspondence between $\mathcal{D}_L$ and $\mathcal{U}$. -/
noncomputable def lowerCutPairEquivUpperCut : LowerCutPair ≃ UpperCut :=
  lowerCutPairEquivLowerCut.trans lowerCutEquivUpperCut

/-- One-to-one correspondence between $\mathcal{D}_U$ and $\mathcal{L}$. -/
noncomputable def upperCutPairEquivLowerCut : UpperCutPair ≃ LowerCut :=
  upperCutPairEquivUpperCut.trans lowerCutEquivUpperCut.symm

end InteriorOperators

end Papers.arxiv_2601_02229
