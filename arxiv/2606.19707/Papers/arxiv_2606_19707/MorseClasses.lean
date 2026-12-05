module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
   "Axiomatic Justification in Constructive Morse Set Theory", arXiv:2606.19707 (v1),
   https://arxiv.org/abs/2606.19707. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.SetTheory.ZFC.Class

/-!
# Constructive Morse Set Theory Class and Function Foundations

Class-level foundations for Constructive Morse Set Theory (CMST) built directly on Mathlib's
`ZFSet.{u}` and `ZFClass.{u}` (`Set ZFSet.{u}`), formalizing the class, pair/triple, definite
description, relation, and function apparatus of Douglas S. Bridges, *Axiomatic Justification in
Constructive Morse Set Theory* (`arXiv:2606.19707v1`, §4.2.1–4.2.4 and supporting §2 lemmas, in
standard Lean axioms).

## Main declarations

* **Canonical ordinals and triples (`ZFSet`)**: `ZFSet.one`, `ZFSet.two`, `ZFSet.triple`,
  `ZFSet.triple_inj`, `ZFSet.pair_ne_triple`.
* **Class constants and extensionality (`ZFClass`)**: `ZFClass.one`, `ZFClass.two`,
  `ZFClass.eq_empty_iff_forall_notCMem`, `ZFClass.eq_one_iff_forall_cmem`,
  `ZFClass.subset_iff_forall_cmem`, `ZFClass.eq_iff_forall_cmem`.
* **Proposition-as-class and classifier**: `ZFClass.propClass`, `ZFClass.univ_subset_propClass_iff`,
  `ZFClass.iInter_self_eq_empty`, `ZFClass.propClass_eq_empty_branch`,
  `ZFClass.propClass_eq_one_branch`, `ZFClass.classify`, `ZFClass.cmem_classify_iff`.
* **Definite description**: `ZFClass.morseThe`, `ZFClass.mem_morseThe_iff`,
  `ZFClass.morseThe_eq_of_unique`, `ZFClass.morseThe_eq_of_existsUnique`, `ZFClass.morseThe_spec`,
  `ZFClass.morseThe_eq_univ_of_not_existsUnique`.
* **Ordered pairs, ordered triples, and coordinates**: `ZFClass.morsePair`, `ZFClass.IsOrderedPair`,
  `ZFClass.morseTriple`, `ZFClass.IsOrderedTriple`, `ZFClass.not_isOrderedPair_and_isOrderedTriple`,
  `ZFClass.morseCrd`, `ZFClass.crd1`, `ZFClass.crd2`, `ZFClass.crd3`.
* **Binary classifier, relations, and functions**: `ZFClass.classify2`, `ZFClass.IsRelation`,
  `ZFClass.dmn`, `ZFClass.rng`, `ZFClass.IsFunction`, `ZFClass.IsFunction.cmem_univ_of_dmn`,
  `ZFClass.IsOn`, `ZFClass.IsOnTo`, `ZFClass.onClass`, `ZFClass.toClass`, `ZFClass.mapsClass`,
  `ZFClass.coe_funs`, `ZFClass.coe_cmem_mapsClass_iff_isFunc`, `ZFClass.morseApp`,
  `ZFClass.IsFunction.ext`, `ZFClass.morseLambda`.

## Source correspondence

* `arXiv_Axiomatic_justification_theory_180626.tex`:
  `\subsection{4.2 \ \ Definitional axioms for justification theory}` items 1 (`ZFClass.morseThe`),
  2 (`ZFClass.morseCrd`), 3 (`ZFClass.IsOnTo`), and 4 (`ZFClass.morseApp`), together with the
  supporting §1–2 results cited in §4.4 (`1.5.6`, `2.11.24`, `2.12.7`, `2.13.7`, `2.16.74`,
  `2.16.77`, `2.16.79`, `2.16.80`, `2.19.77`, `2.20.63`, `2.20.64`, `2.20.168`, `2.20.186`,
  `2.21.56`, `2.21.92`).

-/

@[expose] public section

open scoped ZFClass

namespace Papers.arxiv_2606_19707

universe u

namespace ZFSet

open _root_.ZFSet

/-! ### Constants `1`, `2` and ordered triples in `ZFSet` -/

/-- The von Neumann ordinal `1 = {∅}` as a ZFC set. -/
def one : ZFSet.{u} := {∅}

theorem one_def : one.{u} = {∅} := rfl

@[simp, grind =]
theorem mem_one_iff {x : ZFSet.{u}} : x ∈ one ↔ x = ∅ :=
  mem_singleton

/-- The empty set belongs to `ZFSet.one`. -/
theorem empty_mem_one : (∅ : ZFSet.{u}) ∈ one :=
  mem_one_iff.mpr rfl

/-- `∅` is distinct from `ZFSet.one`. -/
theorem empty_ne_one : (∅ : ZFSet.{u}) ≠ one := by
  intro h
  have hmem : (∅ : ZFSet.{u}) ∈ one := empty_mem_one
  rw [← h] at hmem
  exact notMem_empty ∅ hmem

/-- `ZFSet.one` is nonempty. -/
theorem one_ne_empty : one.{u} ≠ ∅ :=
  empty_ne_one.symm

/-- The von Neumann ordinal `2 = {∅, 1}` as a ZFC set. -/
def two : ZFSet.{u} := insert one {∅}

theorem two_def : two.{u} = insert one {∅} := rfl

@[simp, grind =]
theorem mem_two_iff {x : ZFSet.{u}} : x ∈ two ↔ x = one ∨ x = ∅ := by
  simp [two]

/-- `∅` is distinct from `ZFSet.two`. -/
theorem empty_ne_two : (∅ : ZFSet.{u}) ≠ two := by
  intro h
  have hmem : (∅ : ZFSet.{u}) ∈ two := mem_two_iff.mpr (Or.inr rfl)
  rw [← h] at hmem
  exact notMem_empty ∅ hmem

/-- `ZFSet.one` is distinct from `ZFSet.two`. -/
theorem one_ne_two : one.{u} ≠ two := by
  intro h
  have hmem : one.{u} ∈ two := mem_two_iff.mpr (Or.inl rfl)
  rw [← h] at hmem
  exact mem_irrefl one hmem

/-- Morse ordered triple `(a, b, c) = {(∅, a), (1, b), (2, c)}` as a ZFC set. -/
def triple (a b c : ZFSet.{u}) : ZFSet.{u} :=
  insert (pair ∅ a) (insert (pair one b) {pair two c})

theorem triple_def (a b c : ZFSet.{u}) :
    triple a b c = insert (pair ∅ a) (insert (pair one b) {pair two c}) := rfl

@[simp, grind =]
theorem mem_triple_iff {a b c z : ZFSet.{u}} :
    z ∈ triple a b c ↔ z = pair ∅ a ∨ z = pair one b ∨ z = pair two c := by
  simp [triple]

@[simp]
theorem triple_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ZFSet.{u}} :
    triple a₁ b₁ c₁ = triple a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : pair (∅ : ZFSet.{u}) a₁ ∈ triple a₂ b₂ c₂ := by
      rw [← h]
      simp
    have h2 : pair one.{u} b₁ ∈ triple a₂ b₂ c₂ := by
      rw [← h]
      simp
    have h3 : pair two.{u} c₁ ∈ triple a₂ b₂ c₂ := by
      rw [← h]
      simp
    simp only [mem_triple_iff, pair_inj] at h1 h2 h3
    rcases h1 with ⟨_, ha⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
    · rcases h2 with ⟨h10, _⟩ | ⟨_, hb⟩ | ⟨h12, _⟩
      · exact False.elim (empty_ne_one h10.symm)
      · rcases h3 with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, hc⟩
        · exact False.elim (empty_ne_two h20.symm)
        · exact False.elim (one_ne_two h21.symm)
        · exact ⟨ha, hb, hc⟩
      · exact False.elim (one_ne_two h12)
    · exact False.elim (empty_ne_one h01)
    · exact False.elim (empty_ne_two h02)
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma pigeonhole_three_in_two {α : Type*} {p₀ p₁ p₂ s t : α}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (h0 : p₀ = s ∨ p₀ = t) (h1 : p₁ = s ∨ p₁ = t) (h2 : p₂ = s ∨ p₂ = t) : False := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)

/-- A Kuratowski ordered pair is never equal to a Morse ordered triple. -/
theorem pair_ne_triple {x y a b c : ZFSet.{u}} : pair x y ≠ triple a b c := by
  intro h
  have hmem : ∀ z, z ∈ triple a b c → z = ({x} : ZFSet.{u}) ∨ z = {x, y} := by
    intro z hz
    rw [← h, pair, mem_pair] at hz
    exact hz
  have h01 : pair (∅ : ZFSet.{u}) a ≠ pair one b := by
    simp [empty_ne_one]
  have h02 : pair (∅ : ZFSet.{u}) a ≠ pair two c := by
    simp [empty_ne_two]
  have h12 : pair one.{u} b ≠ pair two c := by
    simp [one_ne_two]
  exact pigeonhole_three_in_two h01 h02 h12
    (hmem _ (mem_triple_iff.mpr (Or.inl rfl)))
    (hmem _ (mem_triple_iff.mpr (Or.inr (Or.inl rfl))))
    (hmem _ (mem_triple_iff.mpr (Or.inr (Or.inr rfl))))

end ZFSet

namespace ZFClass

open _root_.ZFClass

/-! ### Class constants, extensionality, and proposition-as-class -/

/-- Any class belonging to another class belongs to the universal class. -/
theorem cmem_univ_of_cmem {A B : ZFClass.{u}} (h : A ᶜ∈ B) : A ᶜ∈ .univ :=
  let ⟨x, hx, _⟩ := h
  ⟨x, hx, trivial⟩

/-- The canonical singleton `{∅}` as a class. -/
def one : ZFClass.{u} := (ZFSet.one : ZFClass.{u})

theorem one_def : (one : ZFClass.{u}) = (ZFSet.one : ZFClass.{u}) := rfl

/-- The canonical two-element set `{∅, 1}` as a class. -/
def two : ZFClass.{u} := (ZFSet.two : ZFClass.{u})

theorem two_def : (two : ZFClass.{u}) = (ZFSet.two : ZFClass.{u}) := rfl

@[simp, grind =]
theorem cmem_one_iff {A : ZFClass.{u}} : A ᶜ∈ one ↔ A = ∅ := by
  refine ⟨?_, fun h ↦ ⟨∅, h ▸ coe_empty, ZFSet.empty_mem_one⟩⟩
  rintro ⟨x, rfl, hx⟩
  rw [ZFSet.mem_one_iff.mp hx, coe_empty]

@[simp high]
theorem empty_cmem_one : (∅ : ZFClass.{u}) ᶜ∈ one :=
  cmem_one_iff.mpr rfl

@[simp high]
theorem empty_cmem_univ : (∅ : ZFClass.{u}) ᶜ∈ .univ :=
  cmem_univ.mpr ⟨∅, coe_empty⟩

@[simp high]
theorem one_cmem_univ : one.{u} ᶜ∈ .univ :=
  cmem_univ.mpr ⟨ZFSet.one, rfl⟩

@[simp high]
theorem two_cmem_univ : two.{u} ᶜ∈ .univ :=
  cmem_univ.mpr ⟨ZFSet.two, rfl⟩

@[simp, grind =]
theorem cmem_two_iff {A : ZFClass.{u}} : A ᶜ∈ two ↔ A = one ∨ A = ∅ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl, hx⟩
    rcases ZFSet.mem_two_iff.mp hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr coe_empty
  · rcases h with rfl | rfl
    · exact ⟨ZFSet.one, rfl, ZFSet.mem_two_iff.mpr (Or.inl rfl)⟩
    · exact ⟨∅, coe_empty, ZFSet.mem_two_iff.mpr (Or.inr rfl)⟩

/-- `∅` is distinct from `ZFClass.one`. -/
theorem empty_ne_one : (∅ : ZFClass.{u}) ≠ one := by
  rw [← coe_empty, one_def]
  exact SetLike.coe_injective.ne ZFSet.empty_ne_one

/-- `ZFClass.one` is nonempty. -/
theorem one_ne_empty : one.{u} ≠ ∅ :=
  empty_ne_one.symm

/-- `∅` is distinct from `ZFClass.two`. -/
theorem empty_ne_two : (∅ : ZFClass.{u}) ≠ two := by
  rw [← coe_empty, two_def]
  exact SetLike.coe_injective.ne ZFSet.empty_ne_two

/-- `ZFClass.one` is distinct from `ZFClass.two`. -/
theorem one_ne_two : one.{u} ≠ two := by
  rw [one_def, two_def]
  exact SetLike.coe_injective.ne ZFSet.one_ne_two

/-- A class is empty if and only if no class belongs to it. -/
theorem eq_empty_iff_forall_notCMem {A : ZFClass.{u}} : A = ∅ ↔ ∀ X : ZFClass.{u}, X ᶜ∉ A := by
  refine ⟨fun h X hX ↦ ?_, fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · rw [h] at hX
    exact notCMem_empty hX
  · exact h ↑x (coe_cmem.mpr hx)

/-- A class equals `ZFClass.one` if and only if `∅` is its sole class member. -/
theorem eq_one_iff_forall_cmem {A : ZFClass.{u}} :
    A = one ↔ ∀ X : ZFClass.{u}, (X ᶜ∈ A ↔ X = ∅) := by
  refine ⟨fun h X ↦ h ▸ cmem_one_iff, fun h ↦ Set.ext fun x ↦ ?_⟩
  rw [← coe_cmem, h ↑x, ← cmem_one_iff, coe_cmem]

/-- Subclass inclusion is characterized by class-level membership. -/
theorem subset_iff_forall_cmem {A B : ZFClass.{u}} :
    A ⊆ B ↔ ∀ X : ZFClass.{u}, X ᶜ∈ A → X ᶜ∈ B := by
  refine ⟨fun h X ⟨x, hx, hxa⟩ ↦ ⟨x, hx, h hxa⟩, fun h x hx ↦ ?_⟩
  exact coe_cmem.mp (h ↑x (coe_cmem.mpr hx))

/-- Class extensionality in terms of class-level membership. -/
theorem eq_iff_forall_cmem {A B : ZFClass.{u}} :
    A = B ↔ ∀ X : ZFClass.{u}, (X ᶜ∈ A ↔ X ᶜ∈ B) := by
  refine ⟨fun h X ↦ h ▸ Iff.rfl, fun h ↦ Set.Subset.antisymm ?_ ?_⟩
  · exact subset_iff_forall_cmem.mpr fun X hX ↦ (h X).mp hX
  · exact subset_iff_forall_cmem.mpr fun X hX ↦ (h X).mpr hX

/-- Representation of a proposition as a class (`{z | p}`), equal to `.univ` when `p` holds and
`∅` when `p` fails. -/
def propClass (p : Prop) : ZFClass.{u} := {_z : ZFSet.{u} | p}

theorem propClass_def (p : Prop) : (propClass p : ZFClass.{u}) = {_z : ZFSet.{u} | p} := rfl

@[simp, grind =]
theorem mem_propClass_iff {p : Prop} {z : ZFSet.{u}} : z ∈ propClass p ↔ p :=
  Iff.rfl

@[simp, grind =]
theorem cmem_propClass_iff {p : Prop} {A : ZFClass.{u}} : A ᶜ∈ propClass p ↔ A ᶜ∈ .univ ∧ p :=
  ⟨fun ⟨x, hx, hp⟩ ↦ ⟨⟨x, hx, trivial⟩, hp⟩, fun ⟨⟨x, hx, _⟩, hp⟩ ↦ ⟨x, hx, hp⟩⟩

@[simp]
theorem propClass_true : (propClass True : ZFClass.{u}) = .univ := rfl

@[simp]
theorem propClass_false : (propClass False : ZFClass.{u}) = ∅ := rfl

/-- Neveln's trick: `.univ ⊆ propClass p` holds if and only if `p` holds. -/
theorem univ_subset_propClass_iff {p : Prop} : (.univ : ZFClass.{u}) ⊆ propClass p ↔ p :=
  ⟨fun h ↦ h (Set.mem_univ (∅ : ZFSet.{u})), fun hp _ _ ↦ hp⟩

/-- The intersection of all classes is empty. -/
theorem iInter_self_eq_empty : (⋂ X : ZFClass.{u}, X) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hz ↦ Set.mem_iInter.mp hz ∅

/-- Left branch evaluation of a disjoint union controlled by `propClass`. -/
theorem propClass_eq_empty_branch {X A B : ZFClass.{u}} (hX : X = ∅) :
    (propClass (X = ∅) ∩ A) ∪ (propClass (X = one) ∩ B) = A := by
  subst hX
  simp [empty_ne_one]

/-- Right branch evaluation of a disjoint union controlled by `propClass`. -/
theorem propClass_eq_one_branch {X A B : ZFClass.{u}} (hX : X = one) :
    (propClass (X = ∅) ∩ A) ∪ (propClass (X = one) ∩ B) = B := by
  subst hX
  simp [one_ne_empty]

/-! ### Classifier and definite description -/

/-- The class `{x : ZFSet.{u} | u ↑x}` of all sets satisfying a class predicate `u`. -/
def classify (u : ZFClass.{u} → Prop) : ZFClass.{u} := {x : ZFSet.{u} | u ↑x}

theorem classify_def (u : ZFClass.{u} → Prop) : classify u = {x : ZFSet.{u} | u ↑x} := rfl

@[simp, grind =]
theorem mem_classify_iff {u : ZFClass.{u} → Prop} {x : ZFSet.{u}} : x ∈ classify u ↔ u ↑x :=
  Iff.rfl

@[simp, grind =]
theorem cmem_classify_iff {u : ZFClass.{u} → Prop} {A : ZFClass.{u}} :
    A ᶜ∈ classify u ↔ A ᶜ∈ .univ ∧ u A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨⟨x, rfl, trivial⟩, hx⟩
  · rintro ⟨⟨x, rfl, _⟩, hu⟩
    exact ⟨x, rfl, hu⟩

/-- Morse's definite description operator: returns the unique class `X` satisfying `u X` when
`∃! X, u X`, and defaults to `.univ` otherwise. -/
def morseThe (u : ZFClass.{u} → Prop) : ZFClass.{u} :=
  propClass (∃! X : ZFClass.{u}, u X) ⇨ (⋂ X : ZFClass.{u}, (propClass (u X) ⇨ X))

theorem morseThe_def (u : ZFClass.{u} → Prop) :
    morseThe u =
      propClass (∃! X : ZFClass.{u}, u X) ⇨ (⋂ X : ZFClass.{u}, (propClass (u X) ⇨ X)) := rfl

/-- Membership characterization of `ZFClass.morseThe`. -/
theorem mem_morseThe_iff {u : ZFClass.{u} → Prop} {z : ZFSet.{u}} :
    z ∈ morseThe u ↔ (∃! X : ZFClass.{u}, u X) → ∀ X : ZFClass.{u}, u X → z ∈ X := by
  simp only [morseThe, himp_eq, Set.mem_union, Set.mem_compl_iff,
    Set.mem_iInter, mem_propClass_iff]
  grind

/-- If `X₀` is the unique class satisfying `u`, then `morseThe u = X₀`. -/
theorem morseThe_eq_of_unique {u : ZFClass.{u} → Prop} {X₀ : ZFClass.{u}}
    (h₀ : u X₀) (huniq : ∀ Y : ZFClass.{u}, u Y → Y = X₀) : morseThe u = X₀ := by
  ext z
  rw [mem_morseThe_iff]
  refine ⟨fun hz ↦ hz ⟨X₀, h₀, huniq⟩ X₀ h₀, fun hz _ Y hY ↦ ?_⟩
  rw [huniq Y hY]
  exact hz

/-- If `∃! X, u X` and `u X₀`, then `morseThe u = X₀`. -/
theorem morseThe_eq_of_existsUnique {u : ZFClass.{u} → Prop} (hu : ∃! X : ZFClass.{u}, u X)
    {X₀ : ZFClass.{u}} (h₀ : u X₀) : morseThe u = X₀ := by
  obtain ⟨X₁, h₁, huniq⟩ := hu
  obtain rfl := huniq X₀ h₀
  exact morseThe_eq_of_unique h₁ huniq

/-- If there is a unique class satisfying `u`, then `morseThe u` satisfies `u`. -/
theorem morseThe_spec {u : ZFClass.{u} → Prop} (hu : ∃! X : ZFClass.{u}, u X) : u (morseThe u) := by
  obtain ⟨X₀, h₀, huniq⟩ := hu
  rw [morseThe_eq_of_unique h₀ huniq]
  exact h₀

/-- When `u` does not hold of a unique class, `morseThe u` defaults to `.univ`. -/
theorem morseThe_eq_univ_of_not_existsUnique {u : ZFClass.{u} → Prop}
    (hnu : ¬ ∃! X : ZFClass.{u}, u X) : morseThe u = .univ :=
  Set.eq_univ_iff_forall.mpr fun _ ↦ mem_morseThe_iff.mpr fun h ↦ absurd h hnu

/-! ### Ordered pairs, ordered triples, and coordinates -/

/-- Class-level Kuratowski ordered pair `(A, B)`, yielding `.univ` if either `A` or `B` is a
proper class. -/
def morsePair (A B : ZFClass.{u}) : ZFClass.{u} :=
  {z : ZFSet.{u} |
    (A ᶜ∈ .univ ∧ B ᶜ∈ .univ) → ∃ a b : ZFSet.{u}, ↑a = A ∧ ↑b = B ∧ z ∈ ZFSet.pair a b}

theorem morsePair_def (A B : ZFClass.{u}) :
    morsePair A B =
      {z : ZFSet.{u} |
        (A ᶜ∈ .univ ∧ B ᶜ∈ .univ) → ∃ a b : ZFSet.{u}, ↑a = A ∧ ↑b = B ∧ z ∈ ZFSet.pair a b} := rfl

@[simp]
theorem coe_pair (a b : ZFSet.{u}) : morsePair ↑a ↑b = ↑(ZFSet.pair a b) := by
  ext z
  refine ⟨fun h ↦ ?_, fun hz _ ↦ ⟨a, b, rfl, rfl, hz⟩⟩
  obtain ⟨a', b', ha, hb, hz⟩ := h ⟨⟨a, rfl, trivial⟩, ⟨b, rfl, trivial⟩⟩
  obtain rfl := SetLike.coe_injective ha
  obtain rfl := SetLike.coe_injective hb
  exact hz

/-- If either `A` or `B` is not in `.univ`, `morsePair A B = .univ`. -/
theorem morsePair_eq_univ_of_not {A B : ZFClass.{u}} (h : ¬ (A ᶜ∈ .univ ∧ B ᶜ∈ .univ)) :
    morsePair A B = .univ :=
  Set.eq_univ_iff_forall.mpr fun _ hab ↦ absurd hab h

@[simp high, grind =]
theorem morsePair_cmem_univ_iff {A B : ZFClass.{u}} :
    morsePair A B ᶜ∈ .univ ↔ A ᶜ∈ .univ ∧ B ᶜ∈ .univ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot
    rw [morsePair_eq_univ_of_not hnot] at h
    exact univ_notCMem_univ h
  · rintro ⟨⟨a, rfl, _⟩, ⟨b, rfl, _⟩⟩
    rw [coe_pair]
    exact cmem_univ.mpr ⟨ZFSet.pair a b, rfl⟩

/-- Injectivity of `morsePair` when the components of the left-hand pair belong to `.univ`. -/
theorem morsePair_inj_of_cmem_univ {A₁ B₁ A₂ B₂ : ZFClass.{u}}
    (hA₁ : A₁ ᶜ∈ .univ) (hB₁ : B₁ ᶜ∈ .univ) (h : morsePair A₁ B₁ = morsePair A₂ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have h₂ : morsePair A₂ B₂ ᶜ∈ .univ := by
    rw [← h]
    exact morsePair_cmem_univ_iff.mpr ⟨hA₁, hB₁⟩
  obtain ⟨hA₂, hB₂⟩ := morsePair_cmem_univ_iff.mp h₂
  obtain ⟨a₁, rfl⟩ := cmem_univ.mp hA₁
  obtain ⟨b₁, rfl⟩ := cmem_univ.mp hB₁
  obtain ⟨a₂, rfl⟩ := cmem_univ.mp hA₂
  obtain ⟨b₂, rfl⟩ := cmem_univ.mp hB₂
  rw [coe_pair, coe_pair] at h
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (SetLike.coe_injective h)
  exact ⟨rfl, rfl⟩

/-- Predicate expressing that `P` is a set-level ordered pair `morsePair A B` with
`A, B ᶜ∈ .univ`. -/
def IsOrderedPair (P : ZFClass.{u}) : Prop :=
  ∃ A B : ZFClass.{u}, A ᶜ∈ .univ ∧ B ᶜ∈ .univ ∧ P = morsePair A B

theorem isOrderedPair_def (P : ZFClass.{u}) :
    IsOrderedPair P = ∃ A B : ZFClass.{u}, A ᶜ∈ .univ ∧ B ᶜ∈ .univ ∧ P = morsePair A B := rfl

/-- Set-level characterization of `ZFClass.IsOrderedPair`. -/
theorem isOrderedPair_iff_exists_zfSet {P : ZFClass.{u}} :
    IsOrderedPair P ↔ ∃ a b : ZFSet.{u}, P = ↑(ZFSet.pair a b) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hA, hB, rfl⟩
    obtain ⟨a, rfl⟩ := cmem_univ.mp hA
    obtain ⟨b, rfl⟩ := cmem_univ.mp hB
    exact ⟨a, b, coe_pair a b⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨↑a, ↑b, cmem_univ.mpr ⟨a, rfl⟩, cmem_univ.mpr ⟨b, rfl⟩, (coe_pair a b).symm⟩

/-- Every ordered pair belongs to `.univ`. -/
theorem IsOrderedPair.cmem_univ {P : ZFClass.{u}} (hP : IsOrderedPair P) : P ᶜ∈ .univ := by
  obtain ⟨a, b, rfl⟩ := isOrderedPair_iff_exists_zfSet.mp hP
  exact ZFClass.cmem_univ.mpr ⟨ZFSet.pair a b, rfl⟩

@[simp, grind =]
theorem isOrderedPair_morsePair_iff {A B : ZFClass.{u}} :
    IsOrderedPair (morsePair A B) ↔ A ᶜ∈ .univ ∧ B ᶜ∈ .univ :=
  ⟨fun h ↦ morsePair_cmem_univ_iff.mp h.cmem_univ, fun ⟨hA, hB⟩ ↦ ⟨A, B, hA, hB, rfl⟩⟩

theorem isOrderedPair_coe_pair (a b : ZFSet.{u}) : IsOrderedPair ↑(ZFSet.pair a b) :=
  isOrderedPair_iff_exists_zfSet.mpr ⟨a, b, rfl⟩

@[simp]
theorem isOrderedPair_kuratowski (a b : ZFSet.{u}) :
    IsOrderedPair ({{a}, {a, b}} : ZFClass.{u}) := by
  rw [← ZFSet.coe_pair a b]
  exact isOrderedPair_coe_pair a b

@[simp]
theorem isOrderedPair_singleton_singleton (a : ZFSet.{u}) :
    IsOrderedPair ({{a}} : ZFClass.{u}) := by
  have h := isOrderedPair_coe_pair a a
  simpa using h

/-- Class-level Morse ordered triple `(A, B, C)`, yielding `.univ` if any component is not in
`.univ`. -/
def morseTriple (A B C : ZFClass.{u}) : ZFClass.{u} :=
  {z : ZFSet.{u} |
    (A ᶜ∈ .univ ∧ B ᶜ∈ .univ ∧ C ᶜ∈ .univ) →
      ∃ a b c : ZFSet.{u}, ↑a = A ∧ ↑b = B ∧ ↑c = C ∧ z ∈ ZFSet.triple a b c}

theorem morseTriple_def (A B C : ZFClass.{u}) :
    morseTriple A B C =
      {z : ZFSet.{u} |
        (A ᶜ∈ .univ ∧ B ᶜ∈ .univ ∧ C ᶜ∈ .univ) →
          ∃ a b c : ZFSet.{u}, ↑a = A ∧ ↑b = B ∧ ↑c = C ∧ z ∈ ZFSet.triple a b c} := rfl

@[simp]
theorem coe_triple (a b c : ZFSet.{u}) : morseTriple ↑a ↑b ↑c = ↑(ZFSet.triple a b c) := by
  ext z
  refine ⟨fun h ↦ ?_, fun hz _ ↦ ⟨a, b, c, rfl, rfl, rfl, hz⟩⟩
  obtain ⟨a', b', c', ha, hb, hc, hz⟩ :=
    h ⟨⟨a, rfl, trivial⟩, ⟨b, rfl, trivial⟩, ⟨c, rfl, trivial⟩⟩
  obtain rfl := SetLike.coe_injective ha
  obtain rfl := SetLike.coe_injective hb
  obtain rfl := SetLike.coe_injective hc
  exact hz

/-- If any of `A`, `B`, `C` is not in `.univ`, `morseTriple A B C = .univ`. -/
theorem morseTriple_eq_univ_of_not {A B C : ZFClass.{u}}
    (h : ¬ (A ᶜ∈ .univ ∧ B ᶜ∈ .univ ∧ C ᶜ∈ .univ)) : morseTriple A B C = .univ :=
  Set.eq_univ_iff_forall.mpr fun _ habc ↦ absurd habc h

@[simp high, grind =]
theorem morseTriple_cmem_univ_iff {A B C : ZFClass.{u}} :
    morseTriple A B C ᶜ∈ .univ ↔ A ᶜ∈ .univ ∧ B ᶜ∈ .univ ∧ C ᶜ∈ .univ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot
    rw [morseTriple_eq_univ_of_not hnot] at h
    exact univ_notCMem_univ h
  · rintro ⟨⟨a, rfl, _⟩, ⟨b, rfl, _⟩, ⟨c, rfl, _⟩⟩
    rw [coe_triple]
    exact cmem_univ.mpr ⟨ZFSet.triple a b c, rfl⟩

/-- Injectivity of `morseTriple` when the components of the left-hand triple belong to `.univ`. -/
theorem morseTriple_inj_of_cmem_univ {A₁ B₁ C₁ A₂ B₂ C₂ : ZFClass.{u}}
    (hA₁ : A₁ ᶜ∈ .univ) (hB₁ : B₁ ᶜ∈ .univ) (hC₁ : C₁ ᶜ∈ .univ)
    (h : morseTriple A₁ B₁ C₁ = morseTriple A₂ B₂ C₂) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ := by
  have h₂ : morseTriple A₂ B₂ C₂ ᶜ∈ .univ := by
    rw [← h]
    exact morseTriple_cmem_univ_iff.mpr ⟨hA₁, hB₁, hC₁⟩
  obtain ⟨hA₂, hB₂, hC₂⟩ := morseTriple_cmem_univ_iff.mp h₂
  obtain ⟨a₁, rfl⟩ := cmem_univ.mp hA₁
  obtain ⟨b₁, rfl⟩ := cmem_univ.mp hB₁
  obtain ⟨c₁, rfl⟩ := cmem_univ.mp hC₁
  obtain ⟨a₂, rfl⟩ := cmem_univ.mp hA₂
  obtain ⟨b₂, rfl⟩ := cmem_univ.mp hB₂
  obtain ⟨c₂, rfl⟩ := cmem_univ.mp hC₂
  rw [coe_triple, coe_triple] at h
  obtain ⟨rfl, rfl, rfl⟩ := ZFSet.triple_inj.mp (SetLike.coe_injective h)
  exact ⟨rfl, rfl, rfl⟩

/-- Predicate expressing that `T` is a set-level ordered triple `morseTriple A B C` with
`A, B, C ᶜ∈ .univ`. -/
def IsOrderedTriple (T : ZFClass.{u}) : Prop :=
  ∃ A B C : ZFClass.{u}, A ᶜ∈ .univ ∧ B ᶜ∈ .univ ∧ C ᶜ∈ .univ ∧ T = morseTriple A B C

theorem isOrderedTriple_def (T : ZFClass.{u}) :
    IsOrderedTriple T =
      ∃ A B C : ZFClass.{u}, A ᶜ∈ .univ ∧ B ᶜ∈ .univ ∧ C ᶜ∈ .univ ∧ T = morseTriple A B C := rfl

/-- Set-level characterization of `ZFClass.IsOrderedTriple`. -/
theorem isOrderedTriple_iff_exists_zfSet {T : ZFClass.{u}} :
    IsOrderedTriple T ↔ ∃ a b c : ZFSet.{u}, T = ↑(ZFSet.triple a b c) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, C, hA, hB, hC, rfl⟩
    obtain ⟨a, rfl⟩ := cmem_univ.mp hA
    obtain ⟨b, rfl⟩ := cmem_univ.mp hB
    obtain ⟨c, rfl⟩ := cmem_univ.mp hC
    exact ⟨a, b, c, coe_triple a b c⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨↑a, ↑b, ↑c, cmem_univ.mpr ⟨a, rfl⟩, cmem_univ.mpr ⟨b, rfl⟩,
      cmem_univ.mpr ⟨c, rfl⟩, (coe_triple a b c).symm⟩

/-- Every ordered triple belongs to `.univ`. -/
theorem IsOrderedTriple.cmem_univ {T : ZFClass.{u}} (hT : IsOrderedTriple T) : T ᶜ∈ .univ := by
  obtain ⟨a, b, c, rfl⟩ := isOrderedTriple_iff_exists_zfSet.mp hT
  exact ZFClass.cmem_univ.mpr ⟨ZFSet.triple a b c, rfl⟩

@[simp, grind =]
theorem isOrderedTriple_morseTriple_iff {A B C : ZFClass.{u}} :
    IsOrderedTriple (morseTriple A B C) ↔ A ᶜ∈ .univ ∧ B ᶜ∈ .univ ∧ C ᶜ∈ .univ :=
  ⟨fun h ↦ morseTriple_cmem_univ_iff.mp h.cmem_univ,
    fun ⟨hA, hB, hC⟩ ↦ ⟨A, B, C, hA, hB, hC, rfl⟩⟩

@[simp]
theorem isOrderedTriple_coe_triple (a b c : ZFSet.{u}) :
    IsOrderedTriple ↑(ZFSet.triple a b c) :=
  isOrderedTriple_iff_exists_zfSet.mpr ⟨a, b, c, rfl⟩

/-- No class is both an ordered pair and an ordered triple. -/
theorem not_isOrderedPair_and_isOrderedTriple {X : ZFClass.{u}} :
    ¬ (IsOrderedPair X ∧ IsOrderedTriple X) := by
  rintro ⟨hp, ht⟩
  obtain ⟨x, y, rfl⟩ := isOrderedPair_iff_exists_zfSet.mp hp
  obtain ⟨a, b, c, h⟩ := isOrderedTriple_iff_exists_zfSet.mp ht
  exact ZFSet.pair_ne_triple (SetLike.coe_injective h)

/-- Morse coordinate operator `crd x T = ⋃ y, propClass ((x, y) ∈ T) ∩ y`. -/
def morseCrd (x T : ZFClass.{u}) : ZFClass.{u} :=
  ⋃ y : ZFClass.{u}, propClass (morsePair x y ᶜ∈ T) ∩ y

theorem morseCrd_def (x T : ZFClass.{u}) :
    morseCrd x T = ⋃ y : ZFClass.{u}, propClass (morsePair x y ᶜ∈ T) ∩ y := rfl

/-- Membership characterization of `ZFClass.morseCrd`. -/
theorem mem_morseCrd_iff {x T : ZFClass.{u}} {z : ZFSet.{u}} :
    z ∈ morseCrd x T ↔ ∃ y : ZFClass.{u}, morsePair x y ᶜ∈ T ∧ z ∈ y := by
  simp [morseCrd]

private lemma morsePair_cmem_coe_triple_iff {a b c : ZFSet.{u}} {x y : ZFClass.{u}} :
    morsePair x y ᶜ∈ (↑(ZFSet.triple a b c) : ZFClass.{u}) ↔
      (x = ∅ ∧ y = ↑a) ∨ (x = one ∧ y = ↑b) ∨ (x = two ∧ y = ↑c) := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨hxu, hyu⟩ := morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem h)
    obtain ⟨x₀, rfl⟩ := cmem_univ.mp hxu
    obtain ⟨y₀, rfl⟩ := cmem_univ.mp hyu
    rw [coe_pair, coe_cmem, SetLike.mem_coe, ZFSet.mem_triple_iff] at h
    rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h
    · exact Or.inl ⟨coe_empty, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [← coe_empty, coe_pair, coe_cmem, SetLike.mem_coe, ZFSet.mem_triple_iff]
      exact Or.inl rfl
    · rw [one_def, coe_pair, coe_cmem, SetLike.mem_coe, ZFSet.mem_triple_iff]
      exact Or.inr (Or.inl rfl)
    · rw [two_def, coe_pair, coe_cmem, SetLike.mem_coe, ZFSet.mem_triple_iff]
      exact Or.inr (Or.inr rfl)

private lemma morsePair_cmem_morseTriple_iff {A B C x y : ZFClass.{u}}
    (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) (hC : C ᶜ∈ .univ) :
    morsePair x y ᶜ∈ morseTriple A B C ↔
      (x = ∅ ∧ y = A) ∨ (x = one ∧ y = B) ∨ (x = two ∧ y = C) := by
  obtain ⟨a, rfl⟩ := cmem_univ.mp hA
  obtain ⟨b, rfl⟩ := cmem_univ.mp hB
  obtain ⟨c, rfl⟩ := cmem_univ.mp hC
  rw [coe_triple]
  exact morsePair_cmem_coe_triple_iff

@[simp]
theorem morseCrd_empty_morseTriple {A B C : ZFClass.{u}}
    (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) (hC : C ᶜ∈ .univ) :
    morseCrd ∅ (morseTriple A B C) = A := by
  ext z
  simp only [mem_morseCrd_iff, morsePair_cmem_morseTriple_iff hA hB hC]
  refine ⟨?_, fun hz ↦ ⟨A, Or.inl ⟨trivial, rfl⟩, hz⟩⟩
  rintro ⟨y, ⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h02, _⟩, hy⟩
  · exact hy
  · exact False.elim (empty_ne_one h01)
  · exact False.elim (empty_ne_two h02)

@[simp]
theorem morseCrd_one_morseTriple {A B C : ZFClass.{u}}
    (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) (hC : C ᶜ∈ .univ) :
    morseCrd one (morseTriple A B C) = B := by
  ext z
  simp only [mem_morseCrd_iff, morsePair_cmem_morseTriple_iff hA hB hC]
  refine ⟨?_, fun hz ↦ ⟨B, Or.inr (Or.inl ⟨trivial, rfl⟩), hz⟩⟩
  rintro ⟨y, ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨h12, _⟩, hy⟩
  · exact False.elim (one_ne_empty h10)
  · exact hy
  · exact False.elim (one_ne_two h12)

@[simp]
theorem morseCrd_two_morseTriple {A B C : ZFClass.{u}}
    (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) (hC : C ᶜ∈ .univ) :
    morseCrd two (morseTriple A B C) = C := by
  ext z
  simp only [mem_morseCrd_iff, morsePair_cmem_morseTriple_iff hA hB hC]
  refine ⟨?_, fun hz ↦ ⟨C, Or.inr (Or.inr ⟨trivial, rfl⟩), hz⟩⟩
  rintro ⟨y, ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, rfl⟩, hy⟩
  · exact False.elim (empty_ne_two h20.symm)
  · exact False.elim (one_ne_two h21.symm)
  · exact hy

@[simp]
theorem morseCrd_empty_coe_triple (a b c : ZFSet.{u}) :
    morseCrd ∅ ↑(ZFSet.triple a b c) = ↑a := by
  rw [← coe_triple a b c]
  exact morseCrd_empty_morseTriple
    (cmem_univ.mpr ⟨a, rfl⟩) (cmem_univ.mpr ⟨b, rfl⟩) (cmem_univ.mpr ⟨c, rfl⟩)

@[simp]
theorem morseCrd_one_coe_triple (a b c : ZFSet.{u}) :
    morseCrd one ↑(ZFSet.triple a b c) = ↑b := by
  rw [← coe_triple a b c]
  exact morseCrd_one_morseTriple
    (cmem_univ.mpr ⟨a, rfl⟩) (cmem_univ.mpr ⟨b, rfl⟩) (cmem_univ.mpr ⟨c, rfl⟩)

@[simp]
theorem morseCrd_two_coe_triple (a b c : ZFSet.{u}) :
    morseCrd two ↑(ZFSet.triple a b c) = ↑c := by
  rw [← coe_triple a b c]
  exact morseCrd_two_morseTriple
    (cmem_univ.mpr ⟨a, rfl⟩) (cmem_univ.mpr ⟨b, rfl⟩) (cmem_univ.mpr ⟨c, rfl⟩)

/-- First coordinate operator for ordered pairs and ordered triples. -/
def crd1 (T : ZFClass.{u}) : ZFClass.{u} :=
  morseThe fun A ↦
    A ᶜ∈ .univ ∧
      ((∃ B : ZFClass.{u}, B ᶜ∈ .univ ∧ T = morsePair A B) ∨
        ∃ B C : ZFClass.{u}, B ᶜ∈ .univ ∧ C ᶜ∈ .univ ∧ T = morseTriple A B C)

/-- Second coordinate operator for ordered pairs and ordered triples. -/
def crd2 (T : ZFClass.{u}) : ZFClass.{u} :=
  morseThe fun B ↦
    B ᶜ∈ .univ ∧
      ((∃ A : ZFClass.{u}, A ᶜ∈ .univ ∧ T = morsePair A B) ∨
        ∃ A C : ZFClass.{u}, A ᶜ∈ .univ ∧ C ᶜ∈ .univ ∧ T = morseTriple A B C)

/-- Third coordinate operator for ordered triples, given by `morseCrd two T`. -/
def crd3 (T : ZFClass.{u}) : ZFClass.{u} :=
  morseCrd two T

theorem crd1_def (T : ZFClass.{u}) :
    crd1 T =
      morseThe fun A ↦
        A ᶜ∈ .univ ∧
          ((∃ B : ZFClass.{u}, B ᶜ∈ .univ ∧ T = morsePair A B) ∨
            ∃ B C : ZFClass.{u}, B ᶜ∈ .univ ∧ C ᶜ∈ .univ ∧ T = morseTriple A B C) := rfl

theorem crd2_def (T : ZFClass.{u}) :
    crd2 T =
      morseThe fun B ↦
        B ᶜ∈ .univ ∧
          ((∃ A : ZFClass.{u}, A ᶜ∈ .univ ∧ T = morsePair A B) ∨
            ∃ A C : ZFClass.{u}, A ᶜ∈ .univ ∧ C ᶜ∈ .univ ∧ T = morseTriple A B C) := rfl

theorem crd3_def (T : ZFClass.{u}) : crd3 T = morseCrd two T := rfl

@[simp]
theorem crd1_morsePair {A B : ZFClass.{u}} (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) :
    crd1 (morsePair A B) = A := by
  refine morseThe_eq_of_unique ⟨hA, Or.inl ⟨B, hB, rfl⟩⟩ fun Y hY ↦ ?_
  rcases hY with ⟨hYu, ⟨B', hB', hEq⟩ | ⟨B', C', hB', hC', hEq⟩⟩
  · exact (morsePair_inj_of_cmem_univ hYu hB' hEq.symm).1
  · exact False.elim (not_isOrderedPair_and_isOrderedTriple
      ⟨⟨A, B, hA, hB, rfl⟩, ⟨Y, B', C', hYu, hB', hC', hEq⟩⟩)

@[simp]
theorem crd2_morsePair {A B : ZFClass.{u}} (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) :
    crd2 (morsePair A B) = B := by
  refine morseThe_eq_of_unique ⟨hB, Or.inl ⟨A, hA, rfl⟩⟩ fun Y hY ↦ ?_
  rcases hY with ⟨hYu, ⟨A', hA', hEq⟩ | ⟨A', C', hA', hC', hEq⟩⟩
  · exact (morsePair_inj_of_cmem_univ hA' hYu hEq.symm).2
  · exact False.elim (not_isOrderedPair_and_isOrderedTriple
      ⟨⟨A, B, hA, hB, rfl⟩, ⟨A', Y, C', hA', hYu, hC', hEq⟩⟩)

@[simp]
theorem crd1_morseTriple {A B C : ZFClass.{u}}
    (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) (hC : C ᶜ∈ .univ) :
    crd1 (morseTriple A B C) = A := by
  refine morseThe_eq_of_unique ⟨hA, Or.inr ⟨B, C, hB, hC, rfl⟩⟩ fun Y hY ↦ ?_
  rcases hY with ⟨hYu, ⟨B', hB', hEq⟩ | ⟨B', C', hB', hC', hEq⟩⟩
  · exact False.elim (not_isOrderedPair_and_isOrderedTriple
      ⟨⟨Y, B', hYu, hB', hEq⟩, ⟨A, B, C, hA, hB, hC, rfl⟩⟩)
  · exact (morseTriple_inj_of_cmem_univ hYu hB' hC' hEq.symm).1

@[simp]
theorem crd2_morseTriple {A B C : ZFClass.{u}}
    (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) (hC : C ᶜ∈ .univ) :
    crd2 (morseTriple A B C) = B := by
  refine morseThe_eq_of_unique ⟨hB, Or.inr ⟨A, C, hA, hC, rfl⟩⟩ fun Y hY ↦ ?_
  rcases hY with ⟨hYu, ⟨A', hA', hEq⟩ | ⟨A', C', hA', hC', hEq⟩⟩
  · exact False.elim (not_isOrderedPair_and_isOrderedTriple
      ⟨⟨A', Y, hA', hYu, hEq⟩, ⟨A, B, C, hA, hB, hC, rfl⟩⟩)
  · exact (morseTriple_inj_of_cmem_univ hA' hYu hC' hEq.symm).2.1

@[simp]
theorem crd3_morseTriple {A B C : ZFClass.{u}}
    (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) (hC : C ᶜ∈ .univ) :
    crd3 (morseTriple A B C) = C :=
  morseCrd_two_morseTriple hA hB hC

theorem crd1_coe_pair (a b : ZFSet.{u}) : crd1 ↑(ZFSet.pair a b) = ↑a := by
  rw [← coe_pair a b]
  exact crd1_morsePair (cmem_univ.mpr ⟨a, rfl⟩) (cmem_univ.mpr ⟨b, rfl⟩)

theorem crd2_coe_pair (a b : ZFSet.{u}) : crd2 ↑(ZFSet.pair a b) = ↑b := by
  rw [← coe_pair a b]
  exact crd2_morsePair (cmem_univ.mpr ⟨a, rfl⟩) (cmem_univ.mpr ⟨b, rfl⟩)

@[simp]
theorem crd1_kuratowski (a b : ZFSet.{u}) : crd1 ({{a}, {a, b}} : ZFClass.{u}) = ↑a := by
  rw [← ZFSet.coe_pair a b]
  exact crd1_coe_pair a b

@[simp]
theorem crd2_kuratowski (a b : ZFSet.{u}) : crd2 ({{a}, {a, b}} : ZFClass.{u}) = ↑b := by
  rw [← ZFSet.coe_pair a b]
  exact crd2_coe_pair a b

@[simp]
theorem crd1_singleton_singleton (a : ZFSet.{u}) : crd1 ({{a}} : ZFClass.{u}) = ↑a := by
  have h := crd1_coe_pair a a
  simpa using h

@[simp]
theorem crd2_singleton_singleton (a : ZFSet.{u}) : crd2 ({{a}} : ZFClass.{u}) = ↑a := by
  have h := crd2_coe_pair a a
  simpa using h

@[simp]
theorem crd1_coe_triple (a b c : ZFSet.{u}) : crd1 ↑(ZFSet.triple a b c) = ↑a := by
  rw [← coe_triple a b c]
  exact crd1_morseTriple
    (cmem_univ.mpr ⟨a, rfl⟩) (cmem_univ.mpr ⟨b, rfl⟩) (cmem_univ.mpr ⟨c, rfl⟩)

@[simp]
theorem crd2_coe_triple (a b c : ZFSet.{u}) : crd2 ↑(ZFSet.triple a b c) = ↑b := by
  rw [← coe_triple a b c]
  exact crd2_morseTriple
    (cmem_univ.mpr ⟨a, rfl⟩) (cmem_univ.mpr ⟨b, rfl⟩) (cmem_univ.mpr ⟨c, rfl⟩)

@[simp]
theorem crd3_coe_triple (a b c : ZFSet.{u}) : crd3 ↑(ZFSet.triple a b c) = ↑c := by
  rw [← coe_triple a b c]
  exact crd3_morseTriple
    (cmem_univ.mpr ⟨a, rfl⟩) (cmem_univ.mpr ⟨b, rfl⟩) (cmem_univ.mpr ⟨c, rfl⟩)

/-- Every ordered pair equals `morsePair (crd1 P) (crd2 P)`. -/
theorem IsOrderedPair.eq_morsePair {P : ZFClass.{u}} (hP : IsOrderedPair P) :
    P = morsePair (crd1 P) (crd2 P) := by
  obtain ⟨A, B, hA, hB, rfl⟩ := hP
  rw [crd1_morsePair hA hB, crd2_morsePair hA hB]

/-- The first coordinate of an ordered pair belongs to `.univ`. -/
theorem IsOrderedPair.crd1_cmem_univ {P : ZFClass.{u}} (hP : IsOrderedPair P) :
    crd1 P ᶜ∈ .univ := by
  obtain ⟨A, B, hA, hB, rfl⟩ := hP
  rwa [crd1_morsePair hA hB]

/-- The second coordinate of an ordered pair belongs to `.univ`. -/
theorem IsOrderedPair.crd2_cmem_univ {P : ZFClass.{u}} (hP : IsOrderedPair P) :
    crd2 P ᶜ∈ .univ := by
  obtain ⟨A, B, hA, hB, rfl⟩ := hP
  rwa [crd2_morsePair hA hB]

/-- Every ordered triple equals `morseTriple (crd1 T) (crd2 T) (crd3 T)`. -/
theorem IsOrderedTriple.eq_morseTriple {T : ZFClass.{u}} (hT : IsOrderedTriple T) :
    T = morseTriple (crd1 T) (crd2 T) (crd3 T) := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hT
  rw [crd1_morseTriple hA hB hC, crd2_morseTriple hA hB hC, crd3_morseTriple hA hB hC]

/-- The first coordinate of an ordered triple belongs to `.univ`. -/
theorem IsOrderedTriple.crd1_cmem_univ {T : ZFClass.{u}} (hT : IsOrderedTriple T) :
    crd1 T ᶜ∈ .univ := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hT
  rwa [crd1_morseTriple hA hB hC]

/-- The second coordinate of an ordered triple belongs to `.univ`. -/
theorem IsOrderedTriple.crd2_cmem_univ {T : ZFClass.{u}} (hT : IsOrderedTriple T) :
    crd2 T ᶜ∈ .univ := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hT
  rwa [crd2_morseTriple hA hB hC]

/-- The third coordinate of an ordered triple belongs to `.univ`. -/
theorem IsOrderedTriple.crd3_cmem_univ {T : ZFClass.{u}} (hT : IsOrderedTriple T) :
    crd3 T ᶜ∈ .univ := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hT
  rwa [crd3_morseTriple hA hB hC]

/-- For an ordered triple `T`, `crd1 T = morseCrd ∅ T`. -/
theorem IsOrderedTriple.crd1_eq_morseCrd {T : ZFClass.{u}} (hT : IsOrderedTriple T) :
    crd1 T = morseCrd ∅ T := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hT
  rw [crd1_morseTriple hA hB hC, morseCrd_empty_morseTriple hA hB hC]

/-- For an ordered triple `T`, `crd2 T = morseCrd one T`. -/
theorem IsOrderedTriple.crd2_eq_morseCrd {T : ZFClass.{u}} (hT : IsOrderedTriple T) :
    crd2 T = morseCrd one T := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hT
  rw [crd2_morseTriple hA hB hC, morseCrd_one_morseTriple hA hB hC]

/-- For an ordered triple `T`, `crd3 T = morseCrd two T`. -/
theorem IsOrderedTriple.crd3_eq_morseCrd {T : ZFClass.{u}} (hT : IsOrderedTriple T) :
    crd3 T = morseCrd two T := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hT
  rw [crd3_morseTriple hA hB hC, morseCrd_two_morseTriple hA hB hC]

/-! ### Binary classifier, relations, domains, ranges, and functions -/

/-- Binary classifier `classify2 r` consisting of all set-level ordered pairs `(x, y)` satisfying
`r x y`. -/
def classify2 (r : ZFClass.{u} → ZFClass.{u} → Prop) : ZFClass.{u} :=
  classify (fun t ↦ IsOrderedPair t ∧ r (crd1 t) (crd2 t))

theorem classify2_def (r : ZFClass.{u} → ZFClass.{u} → Prop) :
    classify2 r = classify (fun t ↦ IsOrderedPair t ∧ r (crd1 t) (crd2 t)) := rfl

@[simp, grind =]
theorem morsePair_cmem_classify2_iff {r : ZFClass.{u} → ZFClass.{u} → Prop} {x y : ZFClass.{u}} :
    morsePair x y ᶜ∈ classify2 r ↔ x ᶜ∈ .univ ∧ y ᶜ∈ .univ ∧ r x y := by
  rw [classify2, cmem_classify_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hpair, hr⟩
    obtain ⟨hx, hy⟩ := isOrderedPair_morsePair_iff.mp hpair
    rw [crd1_morsePair hx hy, crd2_morsePair hx hy] at hr
    exact ⟨hx, hy, hr⟩
  · rintro ⟨hx, hy, hr⟩
    refine ⟨morsePair_cmem_univ_iff.mpr ⟨hx, hy⟩,
      isOrderedPair_morsePair_iff.mpr ⟨hx, hy⟩, ?_⟩
    rwa [crd1_morsePair hx hy, crd2_morsePair hx hy]

/-- Membership characterization of `ZFClass.classify2` for arbitrary classes. -/
theorem cmem_classify2_iff {r : ZFClass.{u} → ZFClass.{u} → Prop} {t : ZFClass.{u}} :
    t ᶜ∈ classify2 r ↔ IsOrderedPair t ∧ r (crd1 t) (crd2 t) := by
  rw [classify2, cmem_classify_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.cmem_univ, h⟩⟩

/-- A class `R` is a relation if every member of `R` is an ordered pair. -/
def IsRelation (R : ZFClass.{u}) : Prop :=
  ∀ z : ZFClass.{u}, z ᶜ∈ R → IsOrderedPair z

theorem isRelation_def (R : ZFClass.{u}) :
    IsRelation R = (∀ z : ZFClass.{u}, z ᶜ∈ R → IsOrderedPair z) := rfl

@[simp]
theorem isRelation_empty : IsRelation (∅ : ZFClass.{u}) :=
  fun _ hz ↦ False.elim (notCMem_empty hz)

@[simp]
theorem isRelation_classify2 (r : ZFClass.{u} → ZFClass.{u} → Prop) :
    IsRelation (classify2 r) :=
  fun _ hz ↦ (cmem_classify2_iff.mp hz).1

/-- Domain of a class `R`: all sets `x` for which there exists `y` with `(x, y) ᶜ∈ R`. -/
def dmn (R : ZFClass.{u}) : ZFClass.{u} :=
  classify (fun x ↦ ∃ y : ZFClass.{u}, morsePair x y ᶜ∈ R)

/-- Range of a class `R`: all sets `y` for which there exists `x` with `(x, y) ᶜ∈ R`. -/
def rng (R : ZFClass.{u}) : ZFClass.{u} :=
  classify (fun y ↦ ∃ x : ZFClass.{u}, morsePair x y ᶜ∈ R)

theorem dmn_def (R : ZFClass.{u}) :
    dmn R = classify (fun x ↦ ∃ y : ZFClass.{u}, morsePair x y ᶜ∈ R) := rfl

theorem rng_def (R : ZFClass.{u}) :
    rng R = classify (fun y ↦ ∃ x : ZFClass.{u}, morsePair x y ᶜ∈ R) := rfl

@[simp, grind =]
theorem cmem_dmn_iff {R x : ZFClass.{u}} :
    x ᶜ∈ dmn R ↔ ∃ y : ZFClass.{u}, morsePair x y ᶜ∈ R := by
  rw [dmn, cmem_classify_iff]
  refine ⟨fun h ↦ h.2, fun ⟨y, hy⟩ ↦ ?_⟩
  exact ⟨(morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem hy)).1, ⟨y, hy⟩⟩

@[simp, grind =]
theorem cmem_rng_iff {R y : ZFClass.{u}} :
    y ᶜ∈ rng R ↔ ∃ x : ZFClass.{u}, morsePair x y ᶜ∈ R := by
  rw [rng, cmem_classify_iff]
  refine ⟨fun h ↦ h.2, fun ⟨x, hx⟩ ↦ ?_⟩
  exact ⟨(morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem hx)).2, ⟨x, hx⟩⟩

@[simp]
theorem dmn_empty : dmn (∅ : ZFClass.{u}) = ∅ := by
  rw [eq_empty_iff_forall_notCMem]
  intro x hx
  obtain ⟨y, hy⟩ := cmem_dmn_iff.mp hx
  exact notCMem_empty hy

@[simp]
theorem rng_empty : rng (∅ : ZFClass.{u}) = ∅ := by
  rw [eq_empty_iff_forall_notCMem]
  intro y hy
  obtain ⟨x, hx⟩ := cmem_rng_iff.mp hy
  exact notCMem_empty hx

/-- The domain of a relation that belongs to `.univ` also belongs to `.univ`. -/
theorem IsRelation.dmn_cmem_univ {R : ZFClass.{u}} (hR : IsRelation R) (hRu : R ᶜ∈ .univ) :
    dmn R ᶜ∈ .univ := by
  classical
  obtain ⟨r₀, rfl⟩ := cmem_univ.mp hRu
  let fstSet : ZFSet.{u} → ZFSet.{u} :=
    fun z ↦ Classical.epsilon fun a ↦ ∃ b : ZFSet.{u}, z = ZFSet.pair a b
  have defFst : ZFSet.Definable₁ fstSet := Classical.allZFSetDefinable _
  let D : ZFSet.{u} := @ZFSet.image fstSet defFst r₀
  refine cmem_univ.mpr ⟨D, Set.ext fun x ↦ ?_⟩
  rw [SetLike.mem_coe, ZFSet.mem_image, ← coe_cmem, cmem_dmn_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hzr, rfl⟩
    have hpair : IsOrderedPair (z : ZFClass.{u}) := hR ↑z (coe_cmem.mpr hzr)
    obtain ⟨a, b, hab⟩ := isOrderedPair_iff_exists_zfSet.mp hpair
    have hex : ∃ a' : ZFSet.{u}, ∃ b' : ZFSet.{u}, z = ZFSet.pair a' b' :=
      ⟨a, b, SetLike.coe_injective hab⟩
    obtain ⟨b', hzb⟩ := Classical.epsilon_spec hex
    refine ⟨↑b', ?_⟩
    rw [coe_pair, coe_cmem, SetLike.mem_coe, ← hzb]
    exact hzr
  · rintro ⟨y, hy⟩
    obtain ⟨_, hyu⟩ := morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem hy)
    obtain ⟨b, rfl⟩ := cmem_univ.mp hyu
    rw [coe_pair, coe_cmem, SetLike.mem_coe] at hy
    refine ⟨ZFSet.pair x b, hy, ?_⟩
    have hex : ∃ a' : ZFSet.{u}, ∃ b' : ZFSet.{u}, ZFSet.pair x b = ZFSet.pair a' b' :=
      ⟨x, b, rfl⟩
    obtain ⟨b', hEq⟩ := Classical.epsilon_spec hex
    exact (ZFSet.pair_inj.mp hEq).1.symm

/-- The range of a relation that belongs to `.univ` also belongs to `.univ`. -/
theorem IsRelation.rng_cmem_univ {R : ZFClass.{u}} (hR : IsRelation R) (hRu : R ᶜ∈ .univ) :
    rng R ᶜ∈ .univ := by
  classical
  obtain ⟨r₀, rfl⟩ := cmem_univ.mp hRu
  let sndSet : ZFSet.{u} → ZFSet.{u} :=
    fun z ↦ Classical.epsilon fun b ↦ ∃ a : ZFSet.{u}, z = ZFSet.pair a b
  have defSnd : ZFSet.Definable₁ sndSet := Classical.allZFSetDefinable _
  let G : ZFSet.{u} := @ZFSet.image sndSet defSnd r₀
  refine cmem_univ.mpr ⟨G, Set.ext fun y ↦ ?_⟩
  rw [SetLike.mem_coe, ZFSet.mem_image, ← coe_cmem, cmem_rng_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hzr, rfl⟩
    have hpair : IsOrderedPair (z : ZFClass.{u}) := hR ↑z (coe_cmem.mpr hzr)
    obtain ⟨a, b, hab⟩ := isOrderedPair_iff_exists_zfSet.mp hpair
    have hex : ∃ b' : ZFSet.{u}, ∃ a' : ZFSet.{u}, z = ZFSet.pair a' b' :=
      ⟨b, a, SetLike.coe_injective hab⟩
    obtain ⟨a', hzb⟩ := Classical.epsilon_spec hex
    refine ⟨↑a', ?_⟩
    rw [coe_pair, coe_cmem, SetLike.mem_coe, ← hzb]
    exact hzr
  · rintro ⟨x, hx⟩
    obtain ⟨hxu, _⟩ := morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem hx)
    obtain ⟨a, rfl⟩ := cmem_univ.mp hxu
    rw [coe_pair, coe_cmem, SetLike.mem_coe] at hx
    refine ⟨ZFSet.pair a y, hx, ?_⟩
    have hex : ∃ b' : ZFSet.{u}, ∃ a' : ZFSet.{u}, ZFSet.pair a y = ZFSet.pair a' b' :=
      ⟨y, a, rfl⟩
    obtain ⟨a', hEq⟩ := Classical.epsilon_spec hex
    exact (ZFSet.pair_inj.mp hEq).2.symm

/-- A class `f` is a function if it is a single-valued relation. -/
def IsFunction (f : ZFClass.{u}) : Prop :=
  IsRelation f ∧ ∀ x y₁ y₂ : ZFClass.{u}, morsePair x y₁ ᶜ∈ f → morsePair x y₂ ᶜ∈ f → y₁ = y₂

theorem isFunction_def (f : ZFClass.{u}) :
    IsFunction f =
      (IsRelation f ∧
        ∀ x y₁ y₂ : ZFClass.{u}, morsePair x y₁ ᶜ∈ f → morsePair x y₂ ᶜ∈ f → y₁ = y₂) := rfl

@[simp]
theorem isFunction_empty : IsFunction (∅ : ZFClass.{u}) :=
  ⟨isRelation_empty, fun _ _ _ h ↦ False.elim (notCMem_empty h)⟩

/-- Underlying relation property of a function. -/
theorem IsFunction.isRelation {f : ZFClass.{u}} (hf : IsFunction f) : IsRelation f :=
  hf.1

/-- The domain of a function belonging to `.univ` also belongs to `.univ`. -/
theorem IsFunction.dmn_cmem_univ {f : ZFClass.{u}} (hf : IsFunction f) (hfu : f ᶜ∈ .univ) :
    dmn f ᶜ∈ .univ :=
  hf.1.dmn_cmem_univ hfu

/-- A function whose domain belongs to `.univ` itself belongs to `.univ`. -/
theorem IsFunction.cmem_univ_of_dmn {f : ZFClass.{u}} (hf : IsFunction f) (hdu : dmn f ᶜ∈ .univ) :
    f ᶜ∈ .univ := by
  classical
  obtain ⟨D, hD⟩ := cmem_univ.mp hdu
  let val : ZFSet.{u} → ZFSet.{u} :=
    fun a ↦ Classical.epsilon fun b ↦ morsePair ↑a ↑b ᶜ∈ f
  have defVal : ZFSet.Definable₁ val := Classical.allZFSetDefinable _
  let F : ZFSet.{u} := @ZFSet.map val defVal D
  refine cmem_univ.mpr ⟨F, Set.ext fun z ↦ ?_⟩
  rw [SetLike.mem_coe, ZFSet.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, haD, rfl⟩
    have haDmn : (a : ZFClass.{u}) ᶜ∈ dmn f := by
      rw [← hD, coe_cmem, SetLike.mem_coe]
      exact haD
    obtain ⟨y, hy⟩ := cmem_dmn_iff.mp haDmn
    obtain ⟨_, hyu⟩ := morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem hy)
    obtain ⟨b, rfl⟩ := cmem_univ.mp hyu
    have hval : morsePair ↑a ↑(val a) ᶜ∈ f :=
      Classical.epsilon_spec (p := fun b : ZFSet.{u} ↦ morsePair ↑a ↑b ᶜ∈ f) ⟨b, hy⟩
    rwa [coe_pair, coe_cmem] at hval
  · intro hzf
    have hpair : IsOrderedPair (z : ZFClass.{u}) := hf.1 ↑z (coe_cmem.mpr hzf)
    obtain ⟨a, b, hzab⟩ := isOrderedPair_iff_exists_zfSet.mp hpair
    have hz_eq : z = ZFSet.pair a b := SetLike.coe_injective hzab
    have habf : morsePair ↑a ↑b ᶜ∈ f := by
      rw [coe_pair, ← hzab]
      exact coe_cmem.mpr hzf
    have haD : a ∈ D := by
      rw [← SetLike.mem_coe, ← coe_cmem, hD, cmem_dmn_iff]
      exact ⟨↑b, habf⟩
    have hval : morsePair ↑a ↑(val a) ᶜ∈ f :=
      Classical.epsilon_spec (p := fun b : ZFSet.{u} ↦ morsePair ↑a ↑b ᶜ∈ f) ⟨b, habf⟩
    have hEq : (val a : ZFClass.{u}) = ↑b := hf.2 ↑a ↑(val a) ↑b hval habf
    refine ⟨a, haD, ?_⟩
    rw [SetLike.coe_injective hEq, hz_eq]

/-- The range of a function whose domain belongs to `.univ` also belongs to `.univ`. -/
theorem IsFunction.rng_cmem_univ {f : ZFClass.{u}} (hf : IsFunction f) (hdu : dmn f ᶜ∈ .univ) :
    rng f ᶜ∈ .univ :=
  hf.1.rng_cmem_univ (hf.cmem_univ_of_dmn hdu)

/-! ### Function spaces `IsOn`, `IsOnTo`, `onClass`, `toClass`, `mapsClass` -/

/-- `IsOn A f` holds when `f` is a function with domain `A`. -/
def IsOn (A f : ZFClass.{u}) : Prop :=
  IsFunction f ∧ dmn f = A

/-- `IsOnTo A B f` holds when `f` is a function with domain `A` and range contained in `B`. -/
def IsOnTo (A B f : ZFClass.{u}) : Prop :=
  IsFunction f ∧ dmn f = A ∧ rng f ⊆ B

/-- The class of all set-sized functions with domain `A`. -/
def onClass (A : ZFClass.{u}) : ZFClass.{u} :=
  classify (IsOn A)

/-- The class of all set-sized functions whose range is contained in `B`. -/
def toClass (B : ZFClass.{u}) : ZFClass.{u} :=
  classify (fun f ↦ IsFunction f ∧ rng f ⊆ B)

/-- The class of all set-sized functions from `A` into `B`. -/
def mapsClass (A B : ZFClass.{u}) : ZFClass.{u} :=
  classify (IsOnTo A B)

theorem isOn_def (A f : ZFClass.{u}) : IsOn A f = (IsFunction f ∧ dmn f = A) := rfl

theorem isOnTo_def (A B f : ZFClass.{u}) :
    IsOnTo A B f = (IsFunction f ∧ dmn f = A ∧ rng f ⊆ B) := rfl

theorem onClass_def (A : ZFClass.{u}) : onClass A = classify (IsOn A) := rfl

theorem toClass_def (B : ZFClass.{u}) :
    toClass B = classify (fun f ↦ IsFunction f ∧ rng f ⊆ B) := rfl

theorem mapsClass_def (A B : ZFClass.{u}) : mapsClass A B = classify (IsOnTo A B) := rfl

@[simp, grind =]
theorem cmem_onClass_iff {A f : ZFClass.{u}} : f ᶜ∈ onClass A ↔ f ᶜ∈ .univ ∧ IsOn A f := by
  rw [onClass, cmem_classify_iff]

@[simp, grind =]
theorem cmem_toClass_iff {B f : ZFClass.{u}} :
    f ᶜ∈ toClass B ↔ f ᶜ∈ .univ ∧ IsFunction f ∧ rng f ⊆ B := by
  rw [toClass, cmem_classify_iff]

@[simp, grind =]
theorem cmem_mapsClass_iff {A B f : ZFClass.{u}} :
    f ᶜ∈ mapsClass A B ↔ f ᶜ∈ .univ ∧ IsOnTo A B f := by
  rw [mapsClass, cmem_classify_iff]

/-- `mapsClass A B` is the intersection `onClass A ∩ toClass B`. -/
theorem mapsClass_eq_onClass_inter_toClass (A B : ZFClass.{u}) :
    mapsClass A B = onClass A ∩ toClass B := by
  ext f
  simp only [mapsClass, onClass, toClass, mem_classify_iff, Set.mem_inter_iff, IsOnTo, IsOn]
  tauto

@[simp]
theorem isOnTo_empty_right_iff {A f : ZFClass.{u}} : IsOnTo A ∅ f ↔ A = ∅ ∧ f = ∅ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hf, rfl, hr⟩
    have hfe : f = ∅ := by
      rw [eq_empty_iff_forall_notCMem]
      intro z hz
      obtain ⟨A', B', _, _, rfl⟩ := hf.1 z hz
      have hB : B' ᶜ∈ (∅ : ZFClass.{u}) :=
        subset_iff_forall_cmem.mp hr B' (cmem_rng_iff.mpr ⟨A', hz⟩)
      exact notCMem_empty hB
    subst hfe
    exact ⟨dmn_empty, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨isFunction_empty, dmn_empty, by simp⟩

/-- When `A ᶜ∈ .univ`, `f ᶜ∈ onClass A` holds if and only if `IsOn A f`. -/
theorem cmem_onClass_iff_isOn_of_cmem_univ {A f : ZFClass.{u}} (hA : A ᶜ∈ .univ) :
    f ᶜ∈ onClass A ↔ IsOn A f := by
  rw [cmem_onClass_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.cmem_univ_of_dmn (h.2.symm ▸ hA), h⟩⟩

/-- When `A ᶜ∈ .univ`, `f ᶜ∈ mapsClass A B` holds if and only if `IsOnTo A B f`. -/
theorem cmem_mapsClass_iff_isOnTo_of_cmem_univ {A B f : ZFClass.{u}} (hA : A ᶜ∈ .univ) :
    f ᶜ∈ mapsClass A B ↔ IsOnTo A B f := by
  rw [cmem_mapsClass_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.cmem_univ_of_dmn (h.2.1.symm ▸ hA), h⟩⟩

/-- Bridge between class-level `mapsClass` and Mathlib's `ZFSet.IsFunc`. -/
theorem coe_cmem_mapsClass_iff_isFunc {x y f : ZFSet.{u}} :
    (f : ZFClass.{u}) ᶜ∈ mapsClass (x : ZFClass.{u}) (y : ZFClass.{u}) ↔ ZFSet.IsFunc x y f := by
  rw [cmem_mapsClass_iff_isOnTo_of_cmem_univ (cmem_univ.mpr ⟨x, rfl⟩)]
  refine ⟨?_, ?_⟩
  · rintro ⟨hf, hd, hr⟩
    refine ⟨fun z hzf ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨A, B, hAu, hBu, hzab⟩ := hf.1 ↑z (coe_cmem.mpr hzf)
      obtain ⟨a, rfl⟩ := cmem_univ.mp hAu
      obtain ⟨b, rfl⟩ := cmem_univ.mp hBu
      have habf : morsePair ↑a ↑b ᶜ∈ (f : ZFClass.{u}) := hzab ▸ coe_cmem.mpr hzf
      have ha_x : a ∈ x := by
        rw [← SetLike.mem_coe, ← coe_cmem, ← hd, cmem_dmn_iff]
        exact ⟨↑b, habf⟩
      have hb_y : b ∈ y := by
        rw [← SetLike.mem_coe, ← coe_cmem]
        exact subset_iff_forall_cmem.mp hr ↑b (cmem_rng_iff.mpr ⟨↑a, habf⟩)
      rw [coe_pair] at hzab
      rw [SetLike.coe_injective hzab]
      exact ZFSet.pair_mem_prod.mpr ⟨ha_x, hb_y⟩
    · have ha_dmn : (a : ZFClass.{u}) ᶜ∈ dmn (f : ZFClass.{u}) := by
        rw [hd, coe_cmem, SetLike.mem_coe]
        exact ha
      obtain ⟨B, hB⟩ := cmem_dmn_iff.mp ha_dmn
      obtain ⟨_, hBu⟩ := morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem hB)
      obtain ⟨b, rfl⟩ := cmem_univ.mp hBu
      rw [coe_pair, coe_cmem] at hB
      refine ⟨b, hB, fun b' hb' ↦ ?_⟩
      have hB' : morsePair ↑a ↑b' ᶜ∈ (f : ZFClass.{u}) := by
        rw [coe_pair, coe_cmem]
        exact hb'
      exact SetLike.coe_injective (hf.2 ↑a ↑b' ↑b hB' (by rw [coe_pair, coe_cmem]; exact hB))
  · rintro ⟨hsub, huniq⟩
    have hrel : IsRelation (f : ZFClass.{u}) := by
      intro Z hZ
      obtain ⟨z, rfl, hzf⟩ := hZ
      obtain ⟨a, _, b, _, rfl⟩ := ZFSet.mem_prod.mp (hsub hzf)
      exact isOrderedPair_coe_pair a b
    have hfun : IsFunction (f : ZFClass.{u}) := by
      refine ⟨hrel, fun X Y₁ Y₂ h₁ h₂ ↦ ?_⟩
      obtain ⟨hXu, hY₁u⟩ := morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem h₁)
      obtain ⟨_, hY₂u⟩ := morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem h₂)
      obtain ⟨a, rfl⟩ := cmem_univ.mp hXu
      obtain ⟨b₁, rfl⟩ := cmem_univ.mp hY₁u
      obtain ⟨b₂, rfl⟩ := cmem_univ.mp hY₂u
      rw [coe_pair, coe_cmem] at h₁ h₂
      obtain ⟨a', ha', _, _, hpair⟩ := ZFSet.mem_prod.mp (hsub h₁)
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp hpair.symm
      obtain ⟨b₀, _, hbu⟩ := huniq a' ha'
      have hb₁ := hbu b₁ h₁
      have hb₂ := hbu b₂ h₂
      rw [hb₁, hb₂]
    refine ⟨hfun, ?_, ?_⟩
    · refine eq_iff_forall_cmem.mpr fun A ↦ ?_
      rw [cmem_dmn_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨Y, hY⟩
        obtain ⟨hAu, hYu⟩ := morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem hY)
        obtain ⟨a, rfl⟩ := cmem_univ.mp hAu
        obtain ⟨b, rfl⟩ := cmem_univ.mp hYu
        rw [coe_pair, coe_cmem] at hY
        obtain ⟨a', ha', _, _, hpair⟩ := ZFSet.mem_prod.mp (hsub hY)
        obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp hpair
        exact coe_cmem.mpr ha'
      · intro hA
        obtain ⟨a, rfl, ha⟩ := hA
        obtain ⟨b, hb, _⟩ := huniq a ha
        exact ⟨↑b, by rwa [coe_pair, coe_cmem]⟩
    · refine subset_iff_forall_cmem.mpr fun B hB ↦ ?_
      obtain ⟨X, hX⟩ := cmem_rng_iff.mp hB
      obtain ⟨hXu, hBu⟩ := morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem hX)
      obtain ⟨a, rfl⟩ := cmem_univ.mp hXu
      obtain ⟨b, rfl⟩ := cmem_univ.mp hBu
      rw [coe_pair, coe_cmem] at hX
      obtain ⟨_, _, b', hb', hpair⟩ := ZFSet.mem_prod.mp (hsub hX)
      obtain ⟨_, rfl⟩ := ZFSet.pair_inj.mp hpair
      exact coe_cmem.mpr hb'

@[simp]
theorem coe_funs (x y : ZFSet.{u}) :
    (ZFSet.funs x y : ZFClass.{u}) = mapsClass (x : ZFClass.{u}) (y : ZFClass.{u}) := by
  ext f
  rw [SetLike.mem_coe, ZFSet.mem_funs, ← coe_cmem_mapsClass_iff_isFunc, coe_cmem]

/-! ### Function application `morseApp` and lambda abstraction `morseLambda` -/

/-- Function application `.f x = morseThe (fun y ↦ (x, y) ᶜ∈ f)`. -/
def morseApp (f x : ZFClass.{u}) : ZFClass.{u} :=
  morseThe (fun y ↦ morsePair x y ᶜ∈ f)

theorem morseApp_def (f x : ZFClass.{u}) :
    morseApp f x = morseThe (fun y ↦ morsePair x y ᶜ∈ f) := rfl

/-- If `f` is a function and `x ᶜ∈ dmn f`, then `(x, morseApp f x) ᶜ∈ f`. -/
theorem IsFunction.morsePair_morseApp_cmem {f x : ZFClass.{u}}
    (hf : IsFunction f) (hx : x ᶜ∈ dmn f) : morsePair x (morseApp f x) ᶜ∈ f := by
  obtain ⟨y₀, hy₀⟩ := cmem_dmn_iff.mp hx
  exact morseThe_spec ⟨y₀, hy₀, fun y hy ↦ hf.2 x y y₀ hy hy₀⟩

/-- If `f` is a function and `x ᶜ∈ dmn f`, then `morseApp f x ᶜ∈ rng f`. -/
theorem IsFunction.morseApp_cmem_rng {f x : ZFClass.{u}}
    (hf : IsFunction f) (hx : x ᶜ∈ dmn f) : morseApp f x ᶜ∈ rng f :=
  cmem_rng_iff.mpr ⟨x, hf.morsePair_morseApp_cmem hx⟩

/-- If `f` is a function and `x ᶜ∈ dmn f`, then `morseApp f x ᶜ∈ .univ`. -/
theorem IsFunction.morseApp_cmem_univ {f x : ZFClass.{u}}
    (hf : IsFunction f) (hx : x ᶜ∈ dmn f) : morseApp f x ᶜ∈ .univ :=
  (morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem (hf.morsePair_morseApp_cmem hx))).2

/-- For a function `f` and `x ᶜ∈ dmn f`, `(x, y) ᶜ∈ f` holds if and only if `y = morseApp f x`. -/
theorem IsFunction.morsePair_cmem_iff_eq_morseApp {f x y : ZFClass.{u}}
    (hf : IsFunction f) (hx : x ᶜ∈ dmn f) : morsePair x y ᶜ∈ f ↔ y = morseApp f x :=
  ⟨fun hy ↦ hf.2 x y (morseApp f x) hy (hf.morsePair_morseApp_cmem hx),
    fun h ↦ h ▸ hf.morsePair_morseApp_cmem hx⟩

/-- If `f` is a function and `(x, y) ᶜ∈ f`, then `morseApp f x = y`. -/
theorem IsFunction.eq_morseApp_of_morsePair_cmem {f x y : ZFClass.{u}}
    (hf : IsFunction f) (hxy : morsePair x y ᶜ∈ f) : morseApp f x = y :=
  morseThe_eq_of_unique hxy fun y' hy' ↦ hf.2 x y' y hy' hxy

private lemma isFunction_subset_of_ext {f g : ZFClass.{u}} (hf : IsFunction f) (hg : IsFunction g)
    (hd : dmn f ⊆ dmn g) (h : ∀ x : ZFClass.{u}, x ᶜ∈ dmn f → morseApp f x = morseApp g x) :
    ∀ z : ZFClass.{u}, z ᶜ∈ f → z ᶜ∈ g := by
  intro z hz
  obtain ⟨a, b, ha, hb, rfl⟩ := hf.1 z hz
  have had : a ᶜ∈ dmn f := cmem_dmn_iff.mpr ⟨b, hz⟩
  have hbe : b = morseApp g a := (hf.eq_morseApp_of_morsePair_cmem hz).symm.trans (h a had)
  rw [hbe]
  exact hg.morsePair_morseApp_cmem (subset_iff_forall_cmem.mp hd a had)

/-- Extensionality for class functions with equal domains and equal pointwise applications. -/
theorem IsFunction.ext {f g : ZFClass.{u}} (hf : IsFunction f) (hg : IsFunction g)
    (hd : dmn f = dmn g) (h : ∀ x : ZFClass.{u}, x ᶜ∈ dmn f → morseApp f x = morseApp g x) :
    f = g := by
  refine eq_iff_forall_cmem.mpr fun z ↦ ⟨?_, ?_⟩
  · exact isFunction_subset_of_ext hf hg hd.subset h z
  · exact isFunction_subset_of_ext hg hf hd.symm.subset
      (fun x hx ↦ (h x (hd.symm ▸ hx)).symm) z

/-- If `IsOnTo A B f` and `x ᶜ∈ A`, then `morseApp f x ᶜ∈ B`. -/
theorem IsOnTo.morseApp_cmem {A B f x : ZFClass.{u}}
    (hf : IsOnTo A B f) (hx : x ᶜ∈ A) : morseApp f x ᶜ∈ B :=
  subset_iff_forall_cmem.mp hf.2.2 (morseApp f x) (hf.1.morseApp_cmem_rng (hf.2.1.symm ▸ hx))

/-- If `IsOn A f` and `x ᶜ∈ A`, then `morseApp f x ᶜ∈ .univ`. -/
theorem IsOn.morseApp_cmem_univ {A f x : ZFClass.{u}}
    (hf : IsOn A f) (hx : x ᶜ∈ A) : morseApp f x ᶜ∈ .univ :=
  hf.1.morseApp_cmem_univ (hf.2.symm ▸ hx)

/-- Lambda abstraction `⋊ x ∈ A, τ x` as the binary-classifier graph of `τ` on `A`. -/
def morseLambda (A : ZFClass.{u}) (τ : ZFClass.{u} → ZFClass.{u}) : ZFClass.{u} :=
  classify2 (fun x y ↦ x ᶜ∈ A ∧ y = τ x)

theorem morseLambda_def (A : ZFClass.{u}) (τ : ZFClass.{u} → ZFClass.{u}) :
    morseLambda A τ = classify2 (fun x y ↦ x ᶜ∈ A ∧ y = τ x) := rfl

@[simp, grind =]
theorem morsePair_cmem_morseLambda_iff {A : ZFClass.{u}} {τ : ZFClass.{u} → ZFClass.{u}}
    {x y : ZFClass.{u}} :
    morsePair x y ᶜ∈ morseLambda A τ ↔ x ᶜ∈ A ∧ y ᶜ∈ .univ ∧ y = τ x := by
  rw [morseLambda, morsePair_cmem_classify2_iff]
  exact ⟨fun ⟨_, hy, hxA, hyτ⟩ ↦ ⟨hxA, hy, hyτ⟩,
    fun ⟨hxA, hy, hyτ⟩ ↦ ⟨cmem_univ_of_cmem hxA, hy, hxA, hyτ⟩⟩

/-- Every lambda abstraction `morseLambda A τ` is a function. -/
theorem isFunction_morseLambda (A : ZFClass.{u}) (τ : ZFClass.{u} → ZFClass.{u}) :
    IsFunction (morseLambda A τ) := by
  refine ⟨isRelation_classify2 _, fun x y₁ y₂ h₁ h₂ ↦ ?_⟩
  rw [morsePair_cmem_morseLambda_iff] at h₁ h₂
  exact h₁.2.2.trans h₂.2.2.symm

/-- Exact description of the domain of `morseLambda A τ`. -/
theorem dmn_morseLambda (A : ZFClass.{u}) (τ : ZFClass.{u} → ZFClass.{u}) :
    dmn (morseLambda A τ) = classify (fun x ↦ x ᶜ∈ A ∧ τ x ᶜ∈ .univ) := by
  refine eq_iff_forall_cmem.mpr fun x ↦ ?_
  rw [cmem_dmn_iff, cmem_classify_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨hxA, hyu, rfl⟩ := morsePair_cmem_morseLambda_iff.mp hy
    exact ⟨cmem_univ_of_cmem hxA, hxA, hyu⟩
  · rintro ⟨_, hxA, hτu⟩
    exact ⟨τ x, morsePair_cmem_morseLambda_iff.mpr ⟨hxA, hτu, rfl⟩⟩

/-- Class-membership characterization of `dmn (morseLambda A τ)`. -/
theorem cmem_dmn_morseLambda_iff {A : ZFClass.{u}} {τ : ZFClass.{u} → ZFClass.{u}}
    {x : ZFClass.{u}} :
    x ᶜ∈ dmn (morseLambda A τ) ↔ x ᶜ∈ A ∧ τ x ᶜ∈ .univ := by
  rw [dmn_morseLambda, cmem_classify_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨cmem_univ_of_cmem h.1, h⟩⟩

/-- If `τ x ᶜ∈ .univ` for all `x ᶜ∈ A`, then `dmn (morseLambda A τ) = A`. -/
theorem dmn_morseLambda_eq_of_forall_cmem_univ {A : ZFClass.{u}}
    {τ : ZFClass.{u} → ZFClass.{u}} (hτ : ∀ x : ZFClass.{u}, x ᶜ∈ A → τ x ᶜ∈ .univ) :
    dmn (morseLambda A τ) = A := by
  refine eq_iff_forall_cmem.mpr fun x ↦ ?_
  rw [cmem_dmn_morseLambda_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hτ x hx⟩⟩

@[simp]
theorem morseApp_morseLambda {A : ZFClass.{u}} {τ : ZFClass.{u} → ZFClass.{u}}
    {x : ZFClass.{u}} (hx : x ᶜ∈ A) (hτ : τ x ᶜ∈ .univ) :
    morseApp (morseLambda A τ) x = τ x :=
  (isFunction_morseLambda A τ).eq_morseApp_of_morsePair_cmem
    (morsePair_cmem_morseLambda_iff.mpr ⟨hx, hτ, rfl⟩)

/-- If `τ` maps elements of `A` into `.univ`, then `IsOn A (morseLambda A τ)`. -/
theorem isOn_morseLambda_of_forall_cmem_univ {A : ZFClass.{u}}
    {τ : ZFClass.{u} → ZFClass.{u}} (hτ : ∀ x : ZFClass.{u}, x ᶜ∈ A → τ x ᶜ∈ .univ) :
    IsOn A (morseLambda A τ) :=
  ⟨isFunction_morseLambda A τ, dmn_morseLambda_eq_of_forall_cmem_univ hτ⟩

/-- If `τ` maps elements of `A` into `B`, then `IsOnTo A B (morseLambda A τ)`. -/
theorem isOnTo_morseLambda {A B : ZFClass.{u}} {τ : ZFClass.{u} → ZFClass.{u}}
    (hτ : ∀ x : ZFClass.{u}, x ᶜ∈ A → τ x ᶜ∈ B) :
    IsOnTo A B (morseLambda A τ) := by
  refine ⟨isFunction_morseLambda A τ, ?_, ?_⟩
  · exact dmn_morseLambda_eq_of_forall_cmem_univ fun x hx ↦ cmem_univ_of_cmem (hτ x hx)
  · refine subset_iff_forall_cmem.mpr fun y hy ↦ ?_
    obtain ⟨x, hx⟩ := cmem_rng_iff.mp hy
    obtain ⟨hxA, _, rfl⟩ := morsePair_cmem_morseLambda_iff.mp hx
    exact hτ x hxA

/-- If `A ᶜ∈ .univ`, then `morseLambda A τ ᶜ∈ .univ` for any `τ`. -/
theorem morseLambda_cmem_univ_of_cmem_univ {A : ZFClass.{u}}
    {τ : ZFClass.{u} → ZFClass.{u}} (hA : A ᶜ∈ .univ) : morseLambda A τ ᶜ∈ .univ := by
  obtain ⟨a₀, rfl⟩ := cmem_univ.mp hA
  refine (isFunction_morseLambda ↑a₀ τ).cmem_univ_of_dmn ?_
  refine cmem_univ.mpr ⟨a₀.sep fun x ↦ τ ↑x ᶜ∈ .univ, Set.ext fun x ↦ ?_⟩
  rw [SetLike.mem_coe, ZFSet.mem_sep, ← coe_cmem, cmem_dmn_morseLambda_iff, coe_cmem,
    SetLike.mem_coe]

/-- If `A ᶜ∈ .univ` and `τ` maps elements of `A` into `B`, then
`morseLambda A τ ᶜ∈ mapsClass A B`. -/
theorem morseLambda_cmem_mapsClass {A B : ZFClass.{u}} {τ : ZFClass.{u} → ZFClass.{u}}
    (hA : A ᶜ∈ .univ) (hτ : ∀ x : ZFClass.{u}, x ᶜ∈ A → τ x ᶜ∈ B) :
    morseLambda A τ ᶜ∈ mapsClass A B :=
  (cmem_mapsClass_iff_isOnTo_of_cmem_univ hA).mpr (isOnTo_morseLambda hτ)

end ZFClass

end Papers.arxiv_2606_19707
