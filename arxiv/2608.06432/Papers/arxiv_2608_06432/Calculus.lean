module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Looney, Jonah McDonald, Allison
   Klingler, Gloria Wu, Jonad Pulaj, Haoze Wu, "Solution Space Partitioning for Extremal Set
   Theory", arXiv:2608.06432, https://arxiv.org/abs/2608.06432, DOI:
   https://doi.org/10.34727/2026/isbn.978-3-85448-093-8_75. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jesse Looney, Jonah McDonald,
Allison Klingler, Gloria Wu, Jonad Pulaj, and Haoze Wu, "Solution Space Partitioning
for Extremal Set Theory", arXiv:2608.06432, https://arxiv.org/abs/2608.06432
(DOI: 10.34727/2026/isbn.978-3-85448-093-8_75).
Original paper copyright (c) 2026 the authors, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2608_06432/README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ChvatalKleitman
public import PaperLib.Combinatorics.SetFamily.CriticalCover
public import PaperLib.Combinatorics.SetFamily.MaximalIntersecting
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Core Solution-Space Partitioning Calculus for Extremal Set Theory

This module formalizes the preliminaries (§2, §4) and core partitioning proof system (§4.1 and
Appendix A) for finite set families over `[n]` (`Fin n`), including stars, family isomorphism
equivalence classes, existential and isomorphism-invariant family predicates, Chvátal's
counterexample predicate and its connection to `Finset.HasChvatalStarBoundOn`, extension-completion
pairs, node and state concretizations, the `Branch` and `Prune` inference rules, counterexample
preservation, pairwise-disjointness preservation, node magnitudes, and strong normalization via
lexicographic tuples of magnitude counts.

## Main declarations

- `Papers.arxiv_2608_06432.principalStar`, `Papers.arxiv_2608_06432.IsStar`,
  `Papers.arxiv_2608_06432.IsStar.intersecting`, `Papers.arxiv_2608_06432.isoClass`: stars and
  isomorphism equivalence classes of families on `Fin n`.
- `Papers.arxiv_2608_06432.existsPred`, `Papers.arxiv_2608_06432.IsIsoInvariant`,
  `Papers.arxiv_2608_06432.IsSatisfiable`: existential lifting, isomorphism invariance, and
  satisfiability of family predicates.
- `Papers.arxiv_2608_06432.chvatalPred`, `Papers.arxiv_2608_06432.isIsoInvariant_chvatalPred`,
  `Papers.arxiv_2608_06432.not_existsPred_chvatalPred_univ_iff_hasChvatalStarBoundOn`,
  `Papers.arxiv_2608_06432.not_isSatisfiable_chvatalPred_iff_hasChvatalStarBoundOn`,
  `Papers.arxiv_2608_06432.not_isSatisfiable_chvatalPred_of_le_three`,
  `Papers.arxiv_2608_06432.not_existsPred_chvatalPred_univ_of_le_three`,
  `Papers.arxiv_2608_06432.chvatalPred_zero_empty`: Chvátal's counterexample predicate and
  bridges.
- `Papers.arxiv_2608_06432.IsExtCompPair`, `Papers.arxiv_2608_06432.basicExt`,
  `Papers.arxiv_2608_06432.basicComp`,
  `Papers.arxiv_2608_06432.isExtCompPair_basicExt_basicComp`: extension-completion pairs and the
  basic single-set extension / superset completion pair.
- `Papers.arxiv_2608_06432.Node`, `Papers.arxiv_2608_06432.compSet`,
  `Papers.arxiv_2608_06432.Node.concretization`, `Papers.arxiv_2608_06432.stateConcretization`,
  `Papers.arxiv_2608_06432.Node.branchLeft`, `Papers.arxiv_2608_06432.Node.branchRight`,
  `Papers.arxiv_2608_06432.CanBranch`, `Papers.arxiv_2608_06432.BranchStep`,
  `Papers.arxiv_2608_06432.PruneStep`, `Papers.arxiv_2608_06432.SymbreakStep`,
  `Papers.arxiv_2608_06432.SymbreakSteps`,
  `Papers.arxiv_2608_06432.exists_symbreakSteps_iff_reflTransGen`: nodes, concretizations, and
  inference rules of `symbreak`.
- `Papers.arxiv_2608_06432.children_concretization_union`,
  `Papers.arxiv_2608_06432.children_concretization_inter`,
  `Papers.arxiv_2608_06432.disjoint_children_concretization`,
  `Papers.arxiv_2608_06432.existsPred_stateConcretization_iff_of_symbreakStep`,
  `Papers.arxiv_2608_06432.existsPred_stateConcretization_iff_of_symbreakSteps`,
  `Papers.arxiv_2608_06432.existsPred_stateConcretization_iff_of_reflTransGen`,
  `Papers.arxiv_2608_06432.pairwiseDisjoint_of_symbreakStep`,
  `Papers.arxiv_2608_06432.pairwiseDisjoint_of_symbreakSteps`,
  `Papers.arxiv_2608_06432.pairwiseDisjoint_of_reflTransGen`: partition soundness, completeness,
  and disjointness preservation.
- `Papers.arxiv_2608_06432.not_canBranch_of_concretization_eq_empty`,
  `Papers.arxiv_2608_06432.Node.magnitude`,
  `Papers.arxiv_2608_06432.concretization_eq_empty_of_magnitude_eq_zero`,
  `Papers.arxiv_2608_06432.magnitude_branchLeft_lt`,
  `Papers.arxiv_2608_06432.magnitude_branchRight_lt`,
  `Papers.arxiv_2608_06432.magnitude_branchChildren_lt`,
  `Papers.arxiv_2608_06432.isTerminating_symbreakStep`,
  `Papers.arxiv_2608_06432.not_exists_infinite_symbreakStep_seq`: node magnitudes and termination.

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2608.06432`):

- §2 & §4 (`main.tex` L142–191), `\label{eq:ext-comp-property}`:
  `Papers.arxiv_2608_06432.principalStar`, `Papers.arxiv_2608_06432.IsStar`,
  `Papers.arxiv_2608_06432.IsStar.intersecting`, `Papers.arxiv_2608_06432.isoClass`,
  `Papers.arxiv_2608_06432.existsPred`, `Papers.arxiv_2608_06432.IsIsoInvariant`,
  `Papers.arxiv_2608_06432.IsSatisfiable`, `Papers.arxiv_2608_06432.chvatalPred`,
  `Papers.arxiv_2608_06432.IsExtCompPair`, `Papers.arxiv_2608_06432.basicExt`,
  `Papers.arxiv_2608_06432.basicComp`,
  `Papers.arxiv_2608_06432.isExtCompPair_basicExt_basicComp`.
- §4.1 (`main.tex` L192–225): `Papers.arxiv_2608_06432.Node`, `Papers.arxiv_2608_06432.compSet`,
  `Papers.arxiv_2608_06432.Node.concretization`, `Papers.arxiv_2608_06432.stateConcretization`,
  `Papers.arxiv_2608_06432.CanBranch`, `Papers.arxiv_2608_06432.BranchStep`,
  `Papers.arxiv_2608_06432.PruneStep`, `Papers.arxiv_2608_06432.SymbreakStep`,
  `Papers.arxiv_2608_06432.SymbreakSteps`,
  `Papers.arxiv_2608_06432.symbreakSteps_example_emptySet`.
- `\label{lem:children-union}`: `Papers.arxiv_2608_06432.children_concretization_union`,
  `Papers.arxiv_2608_06432.CanBranch.children_concretization_union`.
- `\label{lem:children-intersection}`: `Papers.arxiv_2608_06432.children_concretization_inter`,
  `Papers.arxiv_2608_06432.disjoint_children_concretization`.
- `\label{thm:symbreak-preserves-counterexamples}` (`appendix.tex` L9–40):
  `Papers.arxiv_2608_06432.existsPred_stateConcretization_iff_of_symbreakStep`,
  `Papers.arxiv_2608_06432.existsPred_stateConcretization_iff_of_symbreakSteps`,
  `Papers.arxiv_2608_06432.existsPred_stateConcretization_iff_of_reflTransGen`.
- `\label{thm:symbreak-preserves-disjoint}` (`appendix.tex` L42–49):
  `Papers.arxiv_2608_06432.pairwiseDisjoint_of_symbreakStep`,
  `Papers.arxiv_2608_06432.pairwiseDisjoint_of_symbreakSteps`,
  `Papers.arxiv_2608_06432.pairwiseDisjoint_of_reflTransGen`.
- `\label{lem:no-branch-on-empty}`:
  `Papers.arxiv_2608_06432.not_canBranch_of_concretization_eq_empty`.
- `\label{lem:magnitude-zero-implies-empty}`: `Papers.arxiv_2608_06432.Node.magnitude`,
  `Papers.arxiv_2608_06432.concretization_eq_empty_of_magnitude_eq_zero`.
- `\label{lem:branch-decreases-magnitude}`: `Papers.arxiv_2608_06432.magnitude_branchLeft_lt`,
  `Papers.arxiv_2608_06432.magnitude_branchRight_lt`,
  `Papers.arxiv_2608_06432.magnitude_branchChildren_lt`.
- `\label{thm:symbreak-terminates}` (`appendix.tex` L51–67):
  `Papers.arxiv_2608_06432.isTerminating_symbreakStep`,
  `Papers.arxiv_2608_06432.not_exists_infinite_symbreakStep_seq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2608_06432

/-! ### 1. Stars, family isomorphism classes, and family predicates -/

section Preliminaries

variable {n : ℕ}

/-- The principal star `{s ∈ d | e ∈ s}` of a family `d` on `Fin n` centered at `e : Fin n`. -/
def principalStar (d : Finset (Finset (Fin n))) (e : Fin n) : Finset (Finset (Fin n)) :=
  {s ∈ d | e ∈ s}
theorem principalStar_def (d : Finset (Finset (Fin n))) (e : Fin n) :
    principalStar d e = {s ∈ d | e ∈ s} := rfl
@[simp, grind =]
theorem mem_principalStar {d : Finset (Finset (Fin n))} {e : Fin n} {s : Finset (Fin n)} :
    s ∈ principalStar d e ↔ s ∈ d ∧ e ∈ s := Finset.mem_filter

/-- A family `f : Finset (Finset (Fin n))` is a star if some `e : Fin n` lies in every `s ∈ f`. -/
def IsStar (f : Finset (Finset (Fin n))) : Prop := ∃ e : Fin n, ∀ s ∈ f, e ∈ s
theorem isStar_def (f : Finset (Finset (Fin n))) : IsStar f = ∃ e : Fin n, ∀ s ∈ f, e ∈ s := rfl
@[simp, grind =]
theorem isStar_iff {f : Finset (Finset (Fin n))} : IsStar f ↔ ∃ e : Fin n, ∀ s ∈ f, e ∈ s :=
  Iff.rfl

/-- Every principal star `{s ∈ d | e ∈ s}` is a star family. -/
theorem isStar_principalStar (d : Finset (Finset (Fin n))) (e : Fin n) :
    IsStar (principalStar d e) := ⟨e, fun _ hs ↦ (mem_principalStar.mp hs).2⟩

/-- Every star family is an intersecting family. -/
theorem IsStar.intersecting {f : Finset (Finset (Fin n))} (hf : IsStar f) :
    (f : Set (Finset (Fin n))).Intersecting :=
  let ⟨e, he⟩ := hf; fun s hs t ht ↦ Finset.not_disjoint_iff.mpr ⟨e, he s hs, he t ht⟩

/-- The equivalence class `[f]` of `f : Finset (Finset (Fin n))` under `Finset.FamilyIsomorphic`. -/
noncomputable def isoClass (f : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) := by
  classical exact {g ∈ Finset.univ | Finset.FamilyIsomorphic f g}
theorem isoClass_def (f : Finset (Finset (Fin n))) :
    isoClass f =
      @Finset.filter (Finset (Finset (Fin n))) (Finset.FamilyIsomorphic f)
        (Classical.decPred _) Finset.univ := by
  classical ext g; simp [isoClass]
@[simp, grind =]
theorem mem_isoClass {f g : Finset (Finset (Fin n))} :
    g ∈ isoClass f ↔ Finset.FamilyIsomorphic f g := by classical simp [isoClass]

/-- Every family belongs to its own isomorphism equivalence class (`f ∈ [f]`). -/
theorem self_mem_isoClass (f : Finset (Finset (Fin n))) : f ∈ isoClass f :=
  mem_isoClass.mpr (Finset.FamilyIsomorphic.refl f)

/-- Symmetry of membership in `isoClass`: `g ∈ [f] ↔ f ∈ [g]`. -/
theorem mem_isoClass_comm {f g : Finset (Finset (Fin n))} :
    g ∈ isoClass f ↔ f ∈ isoClass g := by
  simp only [mem_isoClass]; exact ⟨Finset.FamilyIsomorphic.symm, Finset.FamilyIsomorphic.symm⟩

/-- Two families have the same isomorphism equivalence class if and only if they are isomorphic. -/
theorem isoClass_eq_iff {f g : Finset (Finset (Fin n))} :
    isoClass f = isoClass g ↔ Finset.FamilyIsomorphic f g := by
  refine ⟨fun h ↦ mem_isoClass.mp (h ▸ self_mem_isoClass g), fun h ↦ ?_⟩
  ext k; simp only [mem_isoClass]; exact ⟨h.symm.trans, h.trans⟩

/-- Existential predicate `φ_∃(F)` lifted from `φ` to a finite collection of families `F`. -/
def existsPred (φ : Finset (Finset (Fin n)) → Prop) (F : Finset (Finset (Finset (Fin n)))) : Prop :=
  ∃ f ∈ F, φ f
theorem existsPred_def (φ : Finset (Finset (Fin n)) → Prop) (F : Finset (Finset (Finset (Fin n)))) :
    existsPred φ F = ∃ f ∈ F, φ f := rfl
@[simp, grind =]
theorem existsPred_iff {φ : Finset (Finset (Fin n)) → Prop}
    {F : Finset (Finset (Finset (Fin n)))} : existsPred φ F ↔ ∃ f ∈ F, φ f := Iff.rfl

/-- `existsPred φ` is false on the empty collection of families. -/
theorem existsPred_empty (φ : Finset (Finset (Fin n)) → Prop) : ¬ existsPred φ ∅ := by simp

/-- On a singleton collection `{f}`, `existsPred φ {f}` holds if and only if `φ f` holds. -/
theorem existsPred_singleton (φ : Finset (Finset (Fin n)) → Prop) (f : Finset (Finset (Fin n))) :
    existsPred φ {f} ↔ φ f := by simp

/-- `existsPred φ` distributes over binary union of collections of families. -/
theorem existsPred_union (φ : Finset (Finset (Fin n)) → Prop)
    (F₁ F₂ : Finset (Finset (Finset (Fin n)))) :
    existsPred φ (F₁ ∪ F₂) ↔ existsPred φ F₁ ∨ existsPred φ F₂ := by
  simp only [existsPred_iff, Finset.mem_union]
  exact ⟨fun ⟨f, hf, hφ⟩ ↦ hf.elim (fun h1 ↦ Or.inl ⟨f, h1, hφ⟩) (fun h2 ↦ Or.inr ⟨f, h2, hφ⟩),
    fun h ↦ h.elim (fun ⟨f, h1, hφ⟩ ↦ ⟨f, Or.inl h1, hφ⟩) (fun ⟨f, h2, hφ⟩ ↦ ⟨f, Or.inr h2, hφ⟩)⟩

/-- `existsPred φ` distributes over indexed finite unions `Finset.biUnion`. -/
theorem existsPred_biUnion {ι : Type*} (φ : Finset (Finset (Fin n)) → Prop) (s : Finset ι)
    (F : ι → Finset (Finset (Finset (Fin n)))) :
    existsPred φ (s.biUnion F) ↔ ∃ i ∈ s, existsPred φ (F i) := by
  simp only [existsPred_iff, Finset.mem_biUnion]
  exact ⟨fun ⟨f, ⟨i, hi, hf⟩, hφ⟩ ↦ ⟨i, hi, f, hf, hφ⟩,
    fun ⟨i, hi, f, hf, hφ⟩ ↦ ⟨f, ⟨i, hi, hf⟩, hφ⟩⟩

/-- A family predicate `φ` on `Fin n` is isomorphism-invariant if `φ f ↔ φ g` whenever `f ≅ g`. -/
def IsIsoInvariant (φ : Finset (Finset (Fin n)) → Prop) : Prop :=
  ∀ ⦃f g : Finset (Finset (Fin n))⦄, Finset.FamilyIsomorphic f g → (φ f ↔ φ g)
theorem isIsoInvariant_def (φ : Finset (Finset (Fin n)) → Prop) :
    IsIsoInvariant φ =
      ∀ ⦃f g : Finset (Finset (Fin n))⦄, Finset.FamilyIsomorphic f g → (φ f ↔ φ g) := rfl
@[grind =]
theorem isIsoInvariant_iff {φ : Finset (Finset (Fin n)) → Prop} :
    IsIsoInvariant φ ↔
      ∀ ⦃f g : Finset (Finset (Fin n))⦄, Finset.FamilyIsomorphic f g → (φ f ↔ φ g) := Iff.rfl

/-- A family predicate `φ` on `Fin n` is satisfiable if some family `g` satisfies `φ g`. -/
def IsSatisfiable (φ : Finset (Finset (Fin n)) → Prop) : Prop := ∃ g : Finset (Finset (Fin n)), φ g
theorem isSatisfiable_def (φ : Finset (Finset (Fin n)) → Prop) :
    IsSatisfiable φ = ∃ g : Finset (Finset (Fin n)), φ g := rfl
@[simp, grind =]
theorem isSatisfiable_iff {φ : Finset (Finset (Fin n)) → Prop} :
    IsSatisfiable φ ↔ ∃ g : Finset (Finset (Fin n)), φ g := Iff.rfl

/-- `existsPred φ` on `Finset.univ` is equivalent to satisfiability `IsSatisfiable φ`. -/
theorem existsPred_univ_iff_isSatisfiable (φ : Finset (Finset (Fin n)) → Prop) :
    existsPred φ Finset.univ ↔ IsSatisfiable φ := by simp

end Preliminaries

/-! ### 2. Chvátal's counterexample predicate and small-`n` bridge -/

section ChvatalPredicate

/-- Chvátal's counterexample predicate `φ^{Chv}` on `Fin n`: `g` is intersecting and every
principal star in `g.downwardClosure` has cardinality strictly smaller than `#g`. -/
def chvatalPred (n : ℕ) (g : Finset (Finset (Fin n))) : Prop :=
  (g : Set (Finset (Fin n))).Intersecting ∧ ∀ e : Fin n, #{s ∈ g.downwardClosure | e ∈ s} < #g
theorem chvatalPred_def (n : ℕ) (g : Finset (Finset (Fin n))) :
    chvatalPred n g =
      ((g : Set (Finset (Fin n))).Intersecting ∧
        ∀ e : Fin n, #{s ∈ g.downwardClosure | e ∈ s} < #g) := rfl
@[simp, grind =]
theorem chvatalPred_iff {n : ℕ} {g : Finset (Finset (Fin n))} :
    chvatalPred n g ↔
      (g : Set (Finset (Fin n))).Intersecting ∧
        ∀ e : Fin n, #{s ∈ g.downwardClosure | e ∈ s} < #g := Iff.rfl

private lemma downwardClosure_map_finsetCongr {n : ℕ} (π : Fin n ≃ Fin n)
    (g : Finset (Finset (Fin n))) :
    (g.map π.finsetCongr.toEmbedding).downwardClosure =
      g.downwardClosure.map π.finsetCongr.toEmbedding := by
  ext s'
  simp only [Finset.mem_downwardClosure, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hs'⟩
    refine ⟨s'.map π.symm.toEmbedding, ⟨a, ha, fun x hx ↦ ?_⟩, by ext y; simp⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (hs' hy); simpa [← hzy] using hz
  · rintro ⟨_, ⟨a, ha, hsa⟩, rfl⟩
    exact ⟨a.map π.toEmbedding, ⟨a, ha, rfl⟩, Finset.map_subset_map.mpr hsa⟩

private lemma card_star_downwardClosure_map {n : ℕ} (π : Fin n ≃ Fin n)
    (g : Finset (Finset (Fin n))) (e : Fin n) :
    #{s' ∈ (g.map π.finsetCongr.toEmbedding).downwardClosure | π e ∈ s'} =
      #{s ∈ g.downwardClosure | e ∈ s} := by
  rw [downwardClosure_map_finsetCongr]
  refine Finset.card_nbij' (·.map π.symm.toEmbedding) (·.map π.toEmbedding)
    ?_ ?_ (fun _ _ ↦ by ext y; simp) (fun _ _ ↦ by ext x; simp)
  · intro s' hs'
    obtain ⟨hs'm, hπe⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs')
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hs'm
    have hmap : (π.finsetCongr.toEmbedding s).map π.symm.toEmbedding = s := by
      ext x; simp [Equiv.finsetCongr_apply]
    rw [Finset.mem_coe, Finset.mem_filter]; dsimp only; rw [hmap]
    exact ⟨hs, hmap ▸ Finset.mem_map.mpr ⟨π e, hπe, by simp⟩⟩
  · intro s hs
    obtain ⟨hsg, hes⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_map_of_mem π.finsetCongr.toEmbedding hsg,
        Finset.mem_map_of_mem π.toEmbedding hes⟩)

/-- Chvátal's counterexample predicate `chvatalPred n` is isomorphism-invariant. -/
theorem isIsoInvariant_chvatalPred (n : ℕ) : IsIsoInvariant (chvatalPred n) := by
  have himp : ∀ {f g : Finset (Finset (Fin n))},
      Finset.FamilyIsomorphic f g → chvatalPred n f → chvatalPred n g := by
    rintro f g ⟨π, rfl⟩ ⟨hint, hstar⟩
    have hIso : Finset.FamilyIsomorphic f (f.map π.finsetCongr.toEmbedding) := ⟨π, rfl⟩
    refine ⟨hIso.intersecting_iff.mp hint, fun e' ↦ ?_⟩
    rw [← π.apply_symm_apply e', card_star_downwardClosure_map π f (π.symm e'), ← hIso.card_eq]
    exact hstar (π.symm e')
  exact fun _ _ h ↦ ⟨himp h, himp h.symm⟩

/-- For positive `n` (`[NeZero n]`), `chvatalPred n` is unsatisfiable if and only if
`Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))` holds. -/
theorem not_isSatisfiable_chvatalPred_iff_hasChvatalStarBoundOn (n : ℕ) [NeZero n] :
    ¬ IsSatisfiable (chvatalPred n) ↔
      Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  rw [Finset.hasChvatalStarBoundOn_iff_exists_mem
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, NeZero.pos n⟩⟩)]
  refine ⟨fun hnot 𝒟 _ hlow 𝒜 h𝒜 hinter ↦ ?_, fun hbound ⟨g, hinter, hstar⟩ ↦ ?_⟩
  · by_contra! hlt
    have hsub : 𝒜.downwardClosure ⊆ 𝒟 := fun s hs ↦
      let ⟨a, ha, hsa⟩ := Finset.mem_downwardClosure.mp hs; hlow hsa (h𝒜 ha)
    exact hnot ⟨𝒜, hinter, fun e ↦
      (Finset.card_le_card fun s hs ↦ by
        rw [Finset.mem_filter] at hs ⊢; exact ⟨hsub hs.1, hs.2⟩).trans_lt
      (hlt e (Finset.mem_univ e))⟩
  · obtain ⟨e, _, hle⟩ := hbound (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
      (Finset.isLowerSet_downwardClosure g) (Finset.subset_downwardClosure g) hinter
    exact (not_lt_of_ge hle) (hstar e)

/-- For positive `n` (`[NeZero n]`), `¬ existsPred (chvatalPred n) Finset.univ` is equivalent to
`Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))`. -/
theorem not_existsPred_chvatalPred_univ_iff_hasChvatalStarBoundOn (n : ℕ) [NeZero n] :
    ¬ existsPred (chvatalPred n) Finset.univ ↔
      Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  rw [existsPred_univ_iff_isSatisfiable, not_isSatisfiable_chvatalPred_iff_hasChvatalStarBoundOn]

/-- For `1 ≤ n ≤ 3`, Chvátal's counterexample predicate `chvatalPred n` is unsatisfiable. -/
theorem not_isSatisfiable_chvatalPred_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ¬ IsSatisfiable (chvatalPred n) := by
  have hne : NeZero n := ⟨by omega⟩
  rw [not_isSatisfiable_chvatalPred_iff_hasChvatalStarBoundOn]
  exact Finset.hasChvatalStarBoundOn_of_card_le_three (by simpa using hn3)

/-- For `1 ≤ n ≤ 3`, `¬ existsPred (chvatalPred n) Finset.univ` holds unconditionally. -/
theorem not_existsPred_chvatalPred_univ_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ¬ existsPred (chvatalPred n) Finset.univ := by
  rw [existsPred_univ_iff_isSatisfiable]; exact not_isSatisfiable_chvatalPred_of_le_three hn1 hn3

/-- Sharpness at `n = 0`: on `Fin 0`, `∅` vacuously satisfies `chvatalPred 0 ∅`, showing why
positive ground-set size `1 ≤ n` is required. -/
theorem chvatalPred_zero_empty : chvatalPred 0 ∅ :=
  ⟨fun _ hs ↦ False.elim (Finset.notMem_empty _ hs), fun e ↦ Fin.elim0 e⟩

end ChvatalPredicate

/-! ### 3. Extension-completion pairs and basic instantiation -/

section ExtCompPairs

variable {n : ℕ}

/-- A pair `ext, comp` is an extension-completion pair if `comp g ⊂ comp f` for all `g ∈ ext f`. -/
def IsExtCompPair
    (ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))) : Prop :=
  ∀ f : Finset (Finset (Fin n)), ∀ g ∈ ext f, comp g ⊂ comp f
theorem isExtCompPair_def
    (ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))) :
    IsExtCompPair ext comp = ∀ f : Finset (Finset (Fin n)), ∀ g ∈ ext f, comp g ⊂ comp f := rfl
@[grind =]
theorem isExtCompPair_iff
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))} :
    IsExtCompPair ext comp ↔ ∀ f : Finset (Finset (Fin n)), ∀ g ∈ ext f, comp g ⊂ comp f := Iff.rfl

/-- The basic single-set extension function `ext(f) = {f ∪ {s} | s ∈ 2^{[n]} \ f}`. -/
def basicExt (f : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) :=
  (Finset.univ \ f).image (insert · f)
theorem basicExt_def (f : Finset (Finset (Fin n))) :
    basicExt f = (Finset.univ \ f).image (insert · f) := rfl
@[simp, grind =]
theorem mem_basicExt {f g : Finset (Finset (Fin n))} :
    g ∈ basicExt f ↔ ∃ s ∉ f, insert s f = g := by simp [basicExt]

/-- The basic superset completion function `comp(f) = {g ∈ 2^{2^{[n]}} | f ⊆ g}`. -/
def basicComp (f : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) :=
  {g ∈ Finset.univ | f ⊆ g}
theorem basicComp_def (f : Finset (Finset (Fin n))) :
    basicComp f = {g ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))) | f ⊆ g} := rfl
@[simp, grind =]
theorem mem_basicComp {f g : Finset (Finset (Fin n))} : g ∈ basicComp f ↔ f ⊆ g := by
  simp [basicComp]
@[simp]
theorem basicComp_empty : basicComp (∅ : Finset (Finset (Fin n))) = Finset.univ := by ext g; simp

/-- The basic functions `basicExt` and `basicComp` form an extension-completion pair. -/
theorem isExtCompPair_basicExt_basicComp : IsExtCompPair (basicExt (n := n)) (basicComp (n := n)) :=
  fun f _ hg ↦ by
    obtain ⟨s, hs, rfl⟩ := mem_basicExt.mp hg
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun h hh ↦ ?_, fun hEq ↦ ?_⟩
    · exact mem_basicComp.mpr ((Finset.subset_insert s f).trans (mem_basicComp.mp hh))
    · have hf : f ∈ basicComp f := mem_basicComp.mpr Finset.Subset.rfl
      rw [← hEq, mem_basicComp] at hf; exact hs (hf (Finset.mem_insert_self s f))

end ExtCompPairs

/-! ### 4. Nodes, concretizations, and the `symbreak` inference rules -/

section CoreProofSystem

variable {n : ℕ}

/-- A partitioning node `N = ⟨curr, banned⟩` over `Fin n`, consisting of a current partial family
`curr` (`f`) and a finite collection `banned` (`B`) of banned subfamilies. -/
@[ext]
structure Node (n : ℕ) where
  /-- The current partial family `f` that candidate completions must extend. -/
  curr : Finset (Finset (Fin n))
  /-- The collection `B` of banned families whose completions are excluded. -/
  banned : Finset (Finset (Finset (Fin n)))
  deriving DecidableEq

/-- Canonical equivalence between `Node n` and the product of its `curr` and `banned` fields. -/
def Node.equivProd (n : ℕ) :
    Node n ≃ Finset (Finset (Fin n)) × Finset (Finset (Finset (Fin n))) where
  toFun N := (N.curr, N.banned)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem Node.equivProd_apply (N : Node n) : Node.equivProd n N = (N.curr, N.banned) := rfl
@[simp]
theorem Node.equivProd_symm_apply
    (p : Finset (Finset (Fin n)) × Finset (Finset (Finset (Fin n)))) :
    (Node.equivProd n).symm p = ⟨p.1, p.2⟩ := rfl

/-- Finite type instance on `Node n`. -/
instance instFintypeNode (n : ℕ) : Fintype (Node n) := Fintype.ofEquiv _ (Node.equivProd n).symm

/-- Collective completion `comp(B) = ⋃_{b ∈ B} comp(b)` of a finite collection `B` of families. -/
def compSet (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (B : Finset (Finset (Finset (Fin n)))) : Finset (Finset (Finset (Fin n))) := B.biUnion comp
theorem compSet_def (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (B : Finset (Finset (Finset (Fin n)))) : compSet comp B = B.biUnion comp := rfl
@[simp, grind =]
theorem mem_compSet {comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {B : Finset (Finset (Finset (Fin n)))} {g : Finset (Finset (Fin n))} :
    g ∈ compSet comp B ↔ ∃ b ∈ B, g ∈ comp b := Finset.mem_biUnion
@[simp]
theorem compSet_empty (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))) :
    compSet comp ∅ = ∅ := rfl
@[simp]
theorem compSet_singleton (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (b : Finset (Finset (Fin n))) : compSet comp {b} = comp b := by ext g; simp
@[simp]
theorem compSet_insert (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (p : Finset (Finset (Fin n))) (B : Finset (Finset (Finset (Fin n)))) :
    compSet comp (insert p B) = comp p ∪ compSet comp B := by
  rw [compSet_def, Finset.biUnion_insert, ← compSet_def]
@[simp]
theorem compSet_union (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (B₁ B₂ : Finset (Finset (Finset (Fin n)))) :
    compSet comp (B₁ ∪ B₂) = compSet comp B₁ ∪ compSet comp B₂ := by
  ext g; simp only [mem_compSet, Finset.mem_union]
  exact ⟨fun ⟨b, hb, hg⟩ ↦ hb.elim (fun h1 ↦ Or.inl ⟨b, h1, hg⟩) (fun h2 ↦ Or.inr ⟨b, h2, hg⟩),
    fun h ↦ h.elim (fun ⟨b, h1, hg⟩ ↦ ⟨b, Or.inl h1, hg⟩) (fun ⟨b, h2, hg⟩ ↦ ⟨b, Or.inr h2, hg⟩)⟩

/-- Concretization `N^# = comp(N.curr) \ comp(N.banned)` of a node `N` with respect to `comp`. -/
def Node.concretization (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (N : Node n) : Finset (Finset (Finset (Fin n))) := comp N.curr \ compSet comp N.banned
theorem Node.concretization_def (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (N : Node n) : N.concretization comp = comp N.curr \ compSet comp N.banned := rfl
@[simp, grind =]
theorem Node.mem_concretization {comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {N : Node n} {g : Finset (Finset (Fin n))} :
    g ∈ N.concretization comp ↔ g ∈ comp N.curr ∧ g ∉ compSet comp N.banned := Finset.mem_sdiff

/-- Concretization `𝒩^# = ⋃_{N ∈ 𝒩} N^#` of a state (finite collection of nodes) `𝒩`. -/
def stateConcretization (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (𝒩 : Finset (Node n)) : Finset (Finset (Finset (Fin n))) := 𝒩.biUnion (Node.concretization comp)
theorem stateConcretization_def (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (𝒩 : Finset (Node n)) : stateConcretization comp 𝒩 = 𝒩.biUnion (Node.concretization comp) :=
  rfl
@[simp, grind =]
theorem mem_stateConcretization {comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {𝒩 : Finset (Node n)} {g : Finset (Finset (Fin n))} :
    g ∈ stateConcretization comp 𝒩 ↔ ∃ N ∈ 𝒩, g ∈ N.concretization comp := Finset.mem_biUnion
@[simp]
theorem stateConcretization_empty
    (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))) :
    stateConcretization comp ∅ = ∅ := rfl
@[simp]
theorem stateConcretization_singleton
    (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))) (N : Node n) :
    stateConcretization comp {N} = N.concretization comp := by ext g; simp
@[simp]
theorem stateConcretization_insert
    (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (N : Node n) (𝒩 : Finset (Node n)) :
    stateConcretization comp (insert N 𝒩) =
      N.concretization comp ∪ stateConcretization comp 𝒩 := by
  rw [stateConcretization_def, Finset.biUnion_insert, ← stateConcretization_def]
@[simp]
theorem stateConcretization_union
    (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (𝒩₁ 𝒩₂ : Finset (Node n)) :
    stateConcretization comp (𝒩₁ ∪ 𝒩₂) =
      stateConcretization comp 𝒩₁ ∪ stateConcretization comp 𝒩₂ := by
  ext g; simp only [mem_stateConcretization, Finset.mem_union]
  exact ⟨fun ⟨N, hN, hg⟩ ↦ hN.elim (fun h1 ↦ Or.inl ⟨N, h1, hg⟩) (fun h2 ↦ Or.inr ⟨N, h2, hg⟩),
    fun h ↦ h.elim (fun ⟨N, h1, hg⟩ ↦ ⟨N, Or.inl h1, hg⟩) (fun ⟨N, h2, hg⟩ ↦ ⟨N, Or.inr h2, hg⟩)⟩

/-- The left child `⟨p, N.banned⟩` spawned when branching node `N` on extension `p`. -/
def Node.branchLeft (N : Node n) (p : Finset (Finset (Fin n))) : Node n := ⟨p, N.banned⟩
theorem Node.branchLeft_def (N : Node n) (p : Finset (Finset (Fin n))) :
    N.branchLeft p = ⟨p, N.banned⟩ := rfl
@[simp]
theorem Node.branchLeft_curr (N : Node n) (p : Finset (Finset (Fin n))) :
    (N.branchLeft p).curr = p := rfl
@[simp]
theorem Node.branchLeft_banned (N : Node n) (p : Finset (Finset (Fin n))) :
    (N.branchLeft p).banned = N.banned := rfl

/-- The right child `⟨N.curr, insert p N.banned⟩` spawned when branching node `N` on `p`. -/
def Node.branchRight (N : Node n) (p : Finset (Finset (Fin n))) : Node n :=
  ⟨N.curr, insert p N.banned⟩
theorem Node.branchRight_def (N : Node n) (p : Finset (Finset (Fin n))) :
    N.branchRight p = ⟨N.curr, insert p N.banned⟩ := rfl
@[simp]
theorem Node.branchRight_curr (N : Node n) (p : Finset (Finset (Fin n))) :
    (N.branchRight p).curr = N.curr := rfl
@[simp]
theorem Node.branchRight_banned (N : Node n) (p : Finset (Finset (Fin n))) :
    (N.branchRight p).banned = insert p N.banned := rfl

/-- Side condition for applying the `Branch` rule to node `N` with extension `p`: `p ∈ ext N.curr`
and `comp p` is not already contained in `compSet comp N.banned`. -/
def CanBranch (ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (N : Node n) (p : Finset (Finset (Fin n))) : Prop :=
  p ∈ ext N.curr ∧ ¬ comp p ⊆ compSet comp N.banned
theorem canBranch_def (ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (N : Node n) (p : Finset (Finset (Fin n))) :
    CanBranch ext comp N p = (p ∈ ext N.curr ∧ ¬ comp p ⊆ compSet comp N.banned) := rfl
@[simp, grind =]
theorem canBranch_iff {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {N : Node n} {p : Finset (Finset (Fin n))} :
    CanBranch ext comp N p ↔ p ∈ ext N.curr ∧ ¬ comp p ⊆ compSet comp N.banned := Iff.rfl

/-- One-step application of the `Branch` inference rule replacing `N ∈ 𝒩` with its two children
`N.branchLeft p` and `N.branchRight p`. -/
def BranchStep (ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (𝒩 𝒩' : Finset (Node n)) : Prop :=
  ∃ N ∈ 𝒩, ∃ p : Finset (Finset (Fin n)),
    CanBranch ext comp N p ∧ 𝒩' = 𝒩.erase N ∪ {N.branchLeft p, N.branchRight p}
theorem branchStep_def (ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (𝒩 𝒩' : Finset (Node n)) :
    BranchStep ext comp 𝒩 𝒩' =
      ∃ N ∈ 𝒩, ∃ p : Finset (Finset (Fin n)),
        CanBranch ext comp N p ∧ 𝒩' = 𝒩.erase N ∪ {N.branchLeft p, N.branchRight p} := rfl
@[grind =]
theorem branchStep_iff {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {𝒩 𝒩' : Finset (Node n)} :
    BranchStep ext comp 𝒩 𝒩' ↔
      ∃ N ∈ 𝒩, ∃ p : Finset (Finset (Fin n)),
        CanBranch ext comp N p ∧ 𝒩' = 𝒩.erase N ∪ {N.branchLeft p, N.branchRight p} := Iff.rfl

/-- One-step application of the `Prune` inference rule removing `N ∈ 𝒩` when
`¬ existsPred φ (N.concretization comp)`. -/
def PruneStep (φ : Finset (Finset (Fin n)) → Prop)
    (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (𝒩 𝒩' : Finset (Node n)) : Prop :=
  ∃ N ∈ 𝒩, ¬ existsPred φ (N.concretization comp) ∧ 𝒩' = 𝒩.erase N
theorem pruneStep_def (φ : Finset (Finset (Fin n)) → Prop)
    (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))) (𝒩 𝒩' : Finset (Node n)) :
    PruneStep φ comp 𝒩 𝒩' = ∃ N ∈ 𝒩, ¬ existsPred φ (N.concretization comp) ∧ 𝒩' = 𝒩.erase N :=
  rfl
@[grind =]
theorem pruneStep_iff {φ : Finset (Finset (Fin n)) → Prop}
    {comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))} {𝒩 𝒩' : Finset (Node n)} :
    PruneStep φ comp 𝒩 𝒩' ↔ ∃ N ∈ 𝒩, ¬ existsPred φ (N.concretization comp) ∧ 𝒩' = 𝒩.erase N :=
  Iff.rfl

/-- One-step transition `SymbreakStep φ ext comp` of `symbreak(φ, ext, comp)`, applying either
`BranchStep` or `PruneStep`. -/
def SymbreakStep (φ : Finset (Finset (Fin n)) → Prop)
    (ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (𝒩 𝒩' : Finset (Node n)) : Prop :=
  BranchStep ext comp 𝒩 𝒩' ∨ PruneStep φ comp 𝒩 𝒩'
theorem symbreakStep_def (φ : Finset (Finset (Fin n)) → Prop)
    (ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (𝒩 𝒩' : Finset (Node n)) :
    SymbreakStep φ ext comp 𝒩 𝒩' = (BranchStep ext comp 𝒩 𝒩' ∨ PruneStep φ comp 𝒩 𝒩') := rfl
@[grind =]
theorem symbreakStep_iff {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {𝒩 𝒩' : Finset (Node n)} :
    SymbreakStep φ ext comp 𝒩 𝒩' ↔ BranchStep ext comp 𝒩 𝒩' ∨ PruneStep φ comp 𝒩 𝒩' := Iff.rfl

/-- Exact `k`-step derivation relation in `symbreak(φ, ext, comp)`, recording that `𝒩ₖ` is
obtained from `𝒩₀` after `k` applications of `Branch` and `Prune`. -/
inductive SymbreakSteps (φ : Finset (Finset (Fin n)) → Prop)
    (ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))) :
    ℕ → Finset (Node n) → Finset (Node n) → Prop where
  /-- Zero rule applications leave the state unchanged. -/
  | zero (𝒩 : Finset (Node n)) : SymbreakSteps φ ext comp 0 𝒩 𝒩
  /-- Applying one `SymbreakStep` after `k` steps produces a `(k + 1)`-step derivation. -/
  | succ {k : ℕ} {𝒩₀ 𝒩ₖ 𝒩ₖ₁ : Finset (Node n)} :
      SymbreakSteps φ ext comp k 𝒩₀ 𝒩ₖ → SymbreakStep φ ext comp 𝒩ₖ 𝒩ₖ₁ →
      SymbreakSteps φ ext comp (k + 1) 𝒩₀ 𝒩ₖ₁

/-- Equivalence between `∃ k, SymbreakSteps φ ext comp k 𝒩₀ 𝒩'` and the reflexive-transitive
closure `Relation.ReflTransGen (SymbreakStep φ ext comp) 𝒩₀ 𝒩'`. -/
theorem exists_symbreakSteps_iff_reflTransGen {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {𝒩₀ 𝒩' : Finset (Node n)} :
    (∃ k : ℕ, SymbreakSteps φ ext comp k 𝒩₀ 𝒩') ↔
      Relation.ReflTransGen (SymbreakStep φ ext comp) 𝒩₀ 𝒩' := by
  constructor
  · rintro ⟨_, hsteps⟩
    induction hsteps with
    | zero => exact .refl
    | succ _ hstep ih => exact ih.tail hstep
  · intro hrt
    induction hrt with
    | refl => exact ⟨0, .zero _⟩
    | tail _ hstep ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .succ hk hstep⟩

end CoreProofSystem

/-! ### 5. Worked derivation on `{∅}` for intersecting families -/

section WorkedExample

variable {n : ℕ}

@[simp]
theorem root_concretization_basicComp :
    (⟨∅, ∅⟩ : Node n).concretization basicComp = Finset.univ := by
  ext g; simp [Node.concretization_def]

/-- Branching the root node `⟨∅, ∅⟩` on `{∅}` is valid under `basicExt` and `basicComp`. -/
theorem canBranch_root_singleton_empty : CanBranch (basicExt (n := n)) basicComp ⟨∅, ∅⟩ {∅} := by
  refine ⟨mem_basicExt.mpr ⟨∅, Finset.notMem_empty ∅, by ext s; simp⟩, fun hsub ↦ ?_⟩
  have hin := hsub (mem_basicComp.mpr Finset.Subset.rfl); simp at hin

/-- No family in `(⟨{∅}, ∅⟩ : Node n).concretization basicComp` is intersecting. -/
theorem not_existsPred_intersecting_singleton_empty :
    ¬ existsPred (fun f : Finset (Finset (Fin n)) ↦ (f : Set (Finset (Fin n))).Intersecting)
        ((⟨{∅}, ∅⟩ : Node n).concretization basicComp) := by
  rintro ⟨f, hf, hint⟩
  have hempty := (mem_basicComp.mp (Node.mem_concretization.mp hf).1) (Finset.mem_singleton_self ∅)
  exact hint hempty hempty (Finset.disjoint_empty_left ∅)

/-- Two-step worked derivation on `Fin n`: starting from `{⟨∅, ∅⟩}` in
`symbreak(Intersecting, basicExt, basicComp)`, branching on `{∅}` yields
`{⟨{∅}, ∅⟩, ⟨∅, {{∅}}⟩}`, and pruning `⟨{∅}, ∅⟩` yields `{⟨∅, {{∅}}⟩}`. -/
theorem symbreakSteps_example_emptySet :
    let φ : Finset (Finset (Fin n)) → Prop := fun f ↦ (f : Set (Finset (Fin n))).Intersecting
    let N : Node n := ⟨∅, ∅⟩
    let N₁ : Node n := ⟨{∅}, ∅⟩
    let N₂ : Node n := ⟨∅, {{∅}}⟩
    BranchStep basicExt basicComp {N} {N₁, N₂} ∧
      PruneStep φ basicComp {N₁, N₂} {N₂} ∧
      SymbreakSteps φ basicExt basicComp 2 {N} {N₂} := by
  intro φ N N₁ N₂
  have hbranch : BranchStep basicExt basicComp {N} {N₁, N₂} :=
    ⟨N, Finset.mem_singleton_self N, {∅}, canBranch_root_singleton_empty, by
      simp [N, N₁, N₂, Node.branchLeft_def, Node.branchRight_def]⟩
  have hne : N₁ ≠ N₂ := fun h ↦ Finset.singleton_ne_empty ∅ (congrArg Node.curr h)
  have hprune : PruneStep φ basicComp {N₁, N₂} {N₂} :=
    ⟨N₁, by simp, not_existsPred_intersecting_singleton_empty, by
      ext M; simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun hEq ↦ ⟨hEq ▸ hne.symm, Or.inr hEq⟩, fun ⟨hneM, hM⟩ ↦ hM.resolve_left hneM⟩⟩
  exact ⟨hbranch, hprune, .succ (.succ (.zero {N}) (Or.inl hbranch)) (Or.inr hprune)⟩

end WorkedExample

/-! ### 6. Partition properties: counterexample preservation and pairwise disjointness -/

section SoundnessCompletenessAndDisjointness

variable {n : ℕ}

/-- The union of the concretizations of `N.branchLeft p` and `N.branchRight p` equals
`N.concretization comp` whenever `IsExtCompPair ext comp` and `p ∈ ext N.curr`. -/
theorem children_concretization_union
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {N : Node n} {p : Finset (Finset (Fin n))}
    (hp : p ∈ ext N.curr) :
    (N.branchLeft p).concretization comp ∪ (N.branchRight p).concretization comp =
      N.concretization comp := by
  have hsub : comp p ⊆ comp N.curr := (hext N.curr p hp).subset
  ext g
  simp only [Finset.mem_union, Node.mem_concretization, Node.branchLeft_curr,
    Node.branchLeft_banned, Node.branchRight_curr, Node.branchRight_banned, compSet_insert]
  refine ⟨?_, fun ⟨hgf, hgB⟩ ↦ ?_⟩
  · rintro (⟨hgp, hgB⟩ | ⟨hgf, hnot⟩)
    · exact ⟨hsub hgp, hgB⟩
    · exact ⟨hgf, fun hgB ↦ hnot (Or.inr hgB)⟩
  · exact if hgp : g ∈ comp p then Or.inl ⟨hgp, hgB⟩ else Or.inr ⟨hgf, fun h ↦ h.elim hgp hgB⟩

/-- Specialization of `children_concretization_union` under `CanBranch ext comp N p`. -/
theorem CanBranch.children_concretization_union
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch ext comp N p) :
    (N.branchLeft p).concretization comp ∪ (N.branchRight p).concretization comp =
      N.concretization comp :=
  Papers.arxiv_2608_06432.children_concretization_union hext hcan.1

/-- The concretizations of `N.branchLeft p` and `N.branchRight p` have empty intersection. -/
theorem children_concretization_inter
    (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (N : Node n) (p : Finset (Finset (Fin n))) :
    (N.branchLeft p).concretization comp ∩ (N.branchRight p).concretization comp = ∅ := by
  ext g
  simp only [Finset.mem_inter, Node.mem_concretization, Node.branchLeft_curr,
    Node.branchLeft_banned, Node.branchRight_curr, Node.branchRight_banned, compSet_insert,
    Finset.mem_union, Finset.notMem_empty, iff_false]
  exact fun ⟨⟨hgp, _⟩, _, hnot⟩ ↦ hnot (Or.inl hgp)

/-- The concretizations of `N.branchLeft p` and `N.branchRight p` are disjoint. -/
theorem disjoint_children_concretization
    (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (N : Node n) (p : Finset (Finset (Fin n))) :
    Disjoint ((N.branchLeft p).concretization comp) ((N.branchRight p).concretization comp) :=
  Finset.disjoint_iff_inter_eq_empty.mpr (children_concretization_inter comp N p)

/-- A `BranchStep` leaves the state concretization unchanged under `IsExtCompPair ext comp`. -/
theorem stateConcretization_eq_of_branchStep
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {𝒩 𝒩' : Finset (Node n)} (hstep : BranchStep ext comp 𝒩 𝒩') :
    stateConcretization comp 𝒩' = stateConcretization comp 𝒩 := by
  obtain ⟨N, hN, p, hcan, rfl⟩ := hstep
  rw [stateConcretization_union, stateConcretization_insert, stateConcretization_singleton,
    hcan.children_concretization_union hext, Finset.union_comm, ← stateConcretization_insert,
    Finset.insert_erase hN]

/-- Single-step soundness and completeness of `symbreak`: under `IsExtCompPair ext comp`, any
`SymbreakStep φ ext comp 𝒩 𝒩'` preserves `existsPred φ (stateConcretization comp ·)`. -/
theorem existsPred_stateConcretization_iff_of_symbreakStep {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {𝒩 𝒩' : Finset (Node n)}
    (hstep : SymbreakStep φ ext comp 𝒩 𝒩') :
    existsPred φ (stateConcretization comp 𝒩') ↔ existsPred φ (stateConcretization comp 𝒩) := by
  rcases hstep with hbranch | ⟨N, hN, hprune, rfl⟩
  · rw [stateConcretization_eq_of_branchStep hext hbranch]
  · have hsplit : stateConcretization comp 𝒩 =
        N.concretization comp ∪ stateConcretization comp (𝒩.erase N) := by
      rw [← stateConcretization_insert, Finset.insert_erase hN]
    rw [hsplit, existsPred_union]; exact ⟨Or.inr, fun h ↦ h.resolve_left hprune⟩

/-- `k`-step soundness and completeness of `symbreak`: after `k` applications of `Branch` and
`Prune` starting from `𝒩₀`, `existsPred φ (stateConcretization comp 𝒩ₖ)` is equivalent to
`existsPred φ (stateConcretization comp 𝒩₀)`. -/
theorem existsPred_stateConcretization_iff_of_symbreakSteps {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {k : ℕ} {𝒩₀ 𝒩ₖ : Finset (Node n)}
    (hsteps : SymbreakSteps φ ext comp k 𝒩₀ 𝒩ₖ) :
    existsPred φ (stateConcretization comp 𝒩ₖ) ↔ existsPred φ (stateConcretization comp 𝒩₀) := by
  induction hsteps with
  | zero => exact Iff.rfl
  | succ _ hstep ih =>
    exact (existsPred_stateConcretization_iff_of_symbreakStep hext hstep).trans ih

/-- Reflexive-transitive soundness and completeness of `symbreak` via `Relation.ReflTransGen`. -/
theorem existsPred_stateConcretization_iff_of_reflTransGen {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {𝒩₀ 𝒩' : Finset (Node n)}
    (hrt : Relation.ReflTransGen (SymbreakStep φ ext comp) 𝒩₀ 𝒩') :
    existsPred φ (stateConcretization comp 𝒩') ↔ existsPred φ (stateConcretization comp 𝒩₀) :=
  let ⟨_, hsteps⟩ := exists_symbreakSteps_iff_reflTransGen.mpr hrt
  existsPred_stateConcretization_iff_of_symbreakSteps hext hsteps

/-- Single-step preservation of pairwise-disjoint node concretizations under `SymbreakStep`. -/
theorem pairwiseDisjoint_of_symbreakStep {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {𝒩 𝒩' : Finset (Node n)}
    (hstep : SymbreakStep φ ext comp 𝒩 𝒩')
    (hdisj : (𝒩 : Set (Node n)).PairwiseDisjoint (Node.concretization comp)) :
    (𝒩' : Set (Node n)).PairwiseDisjoint (Node.concretization comp) := by
  rcases hstep with ⟨N, hN, p, hcan, rfl⟩ | ⟨N, _, _, rfl⟩
  · have hunion := hcan.children_concretization_union hext
    have hsubL : (N.branchLeft p).concretization comp ⊆ N.concretization comp :=
      hunion ▸ Finset.subset_union_left
    have hsubR : (N.branchRight p).concretization comp ⊆ N.concretization comp :=
      hunion ▸ Finset.subset_union_right
    have hLR := disjoint_children_concretization comp N p
    intro M₁ hM₁ M₂ hM₂ hne
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_erase] at hM₁ hM₂
    rcases hM₁ with ⟨hne₁, hM₁⟩ | rfl | rfl <;> rcases hM₂ with ⟨hne₂, hM₂⟩ | rfl | rfl
    · exact hdisj hM₁ hM₂ hne
    · exact (hdisj hM₁ hN hne₁).mono_right hsubL
    · exact (hdisj hM₁ hN hne₁).mono_right hsubR
    · exact (hdisj hN hM₂ hne₂.symm).mono_left hsubL
    · exact (hne rfl).elim
    · exact hLR
    · exact (hdisj hN hM₂ hne₂.symm).mono_left hsubR
    · exact hLR.symm
    · exact (hne rfl).elim
  · exact hdisj.subset (Finset.coe_subset.mpr (Finset.erase_subset N 𝒩))

/-- `k`-step preservation of pairwise-disjoint node concretizations under `SymbreakSteps`. -/
theorem pairwiseDisjoint_of_symbreakSteps {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {k : ℕ} {𝒩₀ 𝒩ₖ : Finset (Node n)}
    (hsteps : SymbreakSteps φ ext comp k 𝒩₀ 𝒩ₖ)
    (hdisj : (𝒩₀ : Set (Node n)).PairwiseDisjoint (Node.concretization comp)) :
    (𝒩ₖ : Set (Node n)).PairwiseDisjoint (Node.concretization comp) := by
  induction hsteps with
  | zero => exact hdisj
  | succ _ hstep ih => exact pairwiseDisjoint_of_symbreakStep hext hstep (ih hdisj)

/-- Reflexive-transitive preservation of pairwise-disjoint node concretizations via
`Relation.ReflTransGen`. -/
theorem pairwiseDisjoint_of_reflTransGen {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {𝒩₀ 𝒩' : Finset (Node n)}
    (hrt : Relation.ReflTransGen (SymbreakStep φ ext comp) 𝒩₀ 𝒩')
    (hdisj : (𝒩₀ : Set (Node n)).PairwiseDisjoint (Node.concretization comp)) :
    (𝒩' : Set (Node n)).PairwiseDisjoint (Node.concretization comp) :=
  let ⟨_, hsteps⟩ := exists_symbreakSteps_iff_reflTransGen.mpr hrt
  pairwiseDisjoint_of_symbreakSteps hext hsteps hdisj

end SoundnessCompletenessAndDisjointness

/-! ### 7. Node magnitudes and termination of `symbreak` -/

section MagnitudeAndTermination

variable {n : ℕ}

/-- The `Branch` rule cannot be applied to any node with an empty concretization. -/
theorem not_canBranch_of_concretization_eq_empty
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {N : Node n} (hempty : N.concretization comp = ∅)
    (p : Finset (Finset (Fin n))) : ¬ CanBranch ext comp N p := fun ⟨hp, hnot⟩ ↦
  hnot ((hext N.curr p hp).subset.trans (Finset.sdiff_eq_empty_iff_subset.mp hempty))

/-- Magnitude `‖N‖ = |comp(N.curr)| · |2^{2^{[n]}} \ comp(N.banned)|` of a node `N` with respect to
`comp`. -/
def Node.magnitude (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (N : Node n) : ℕ :=
  #(comp N.curr) * #(Finset.univ \ compSet comp N.banned)
theorem Node.magnitude_def (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (N : Node n) : N.magnitude comp = #(comp N.curr) * #(Finset.univ \ compSet comp N.banned) :=
  rfl

/-- Any node of magnitude zero has an empty concretization (`‖N‖ = 0 → N^# = ∅`). -/
theorem concretization_eq_empty_of_magnitude_eq_zero
    {comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {N : Node n} (hmag : N.magnitude comp = 0) : N.concretization comp = ∅ := by
  rw [Node.magnitude_def, mul_eq_zero, Finset.card_eq_zero, Finset.card_eq_zero,
    Finset.sdiff_eq_empty_iff_subset] at hmag
  rcases hmag with hcurr | hbanned
  · rw [Node.concretization_def, hcurr, Finset.empty_sdiff]
  · rw [Node.concretization_def, Finset.sdiff_eq_empty_iff_subset]
    exact (Finset.subset_univ _).trans hbanned

/-- Branching node `N` on `p` strictly decreases the magnitude of `N.branchLeft p`. -/
theorem magnitude_branchLeft_lt
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch ext comp N p) : (N.branchLeft p).magnitude comp < N.magnitude comp := by
  have hmag_ne : N.magnitude comp ≠ 0 := fun hz ↦
    not_canBranch_of_concretization_eq_empty hext
      (concretization_eq_empty_of_magnitude_eq_zero hz) p hcan
  have hpos_right : 0 < #(Finset.univ \ compSet comp N.banned) :=
    Nat.pos_of_ne_zero fun h0 ↦ hmag_ne (by rw [Node.magnitude_def, h0, mul_zero])
  rw [Node.magnitude_def, Node.magnitude_def, Node.branchLeft_curr, Node.branchLeft_banned]
  exact Nat.mul_lt_mul_of_pos_right (Finset.card_lt_card (hext N.curr p hcan.1)) hpos_right

/-- Branching node `N` on `p` strictly decreases the magnitude of `N.branchRight p`. -/
theorem magnitude_branchRight_lt
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch ext comp N p) : (N.branchRight p).magnitude comp < N.magnitude comp := by
  have hmag_ne : N.magnitude comp ≠ 0 := fun hz ↦
    not_canBranch_of_concretization_eq_empty hext
      (concretization_eq_empty_of_magnitude_eq_zero hz) p hcan
  have hpos_left : 0 < #(comp N.curr) :=
    Nat.pos_of_ne_zero fun h0 ↦ hmag_ne (by rw [Node.magnitude_def, h0, zero_mul])
  obtain ⟨g, hgp, hgB⟩ := Finset.not_subset.mp hcan.2
  have hssub : Finset.univ \ compSet comp (insert p N.banned) ⊂
      Finset.univ \ compSet comp N.banned := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun h hh ↦ ?_, fun hEq ↦ ?_⟩
    · rw [Finset.mem_sdiff, compSet_insert, Finset.mem_union] at hh
      exact Finset.mem_sdiff.mpr ⟨hh.1, fun hB ↦ hh.2 (Or.inr hB)⟩
    · have hg_mem : g ∈ Finset.univ \ compSet comp N.banned :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgB⟩
      rw [← hEq, Finset.mem_sdiff, compSet_insert, Finset.mem_union] at hg_mem
      exact hg_mem.2 (Or.inl hgp)
  rw [Node.magnitude_def, Node.magnitude_def, Node.branchRight_curr, Node.branchRight_banned]
  exact Nat.mul_lt_mul_of_pos_left (Finset.card_lt_card hssub) hpos_left

/-- Both children `N.branchLeft p` and `N.branchRight p` have strictly smaller magnitude than
`N`. -/
theorem magnitude_branchChildren_lt
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {N : Node n} {p : Finset (Finset (Fin n))}
    (hcan : CanBranch ext comp N p) :
    (N.branchLeft p).magnitude comp < N.magnitude comp ∧
      (N.branchRight p).magnitude comp < N.magnitude comp :=
  ⟨magnitude_branchLeft_lt hext hcan, magnitude_branchRight_lt hext hcan⟩

private lemma magnitude_le_pow_pow
    (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))) (N : Node n) :
    N.magnitude comp ≤ 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := by
  have hcard : Fintype.card (Finset (Finset (Fin n))) = 2 ^ (2 ^ n) := by
    rw [Fintype.card_finset, Fintype.card_finset, Fintype.card_fin]
  rw [Node.magnitude_def, ← hcard]
  exact Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)

private def magCountTuple (comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))))
    (m : ℕ) (𝒩 : Finset (Node n)) (idx : Fin (m + 1)) : ℕ :=
  #{M ∈ 𝒩 | M.magnitude comp = m - idx.val}

private lemma filter_erase_eq_of_ne {α : Type*} [DecidableEq α] (s : Finset α) (a : α)
    (P : α → Prop) [DecidablePred P] (ha : ¬ P a) :
    {x ∈ s.erase a | P x} = {x ∈ s | P x} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_erase, and_congr_left_iff]
  exact fun hx ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun hEq ↦ ha (hEq ▸ hx), h⟩⟩

private lemma filter_erase_comm {α : Type*} [DecidableEq α] (s : Finset α) (a : α)
    (P : α → Prop) [DecidablePred P] : {x ∈ s.erase a | P x} = ({x ∈ s | P x}).erase a := by
  ext x; simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]

private lemma filter_union_pair_eq_of_not {α : Type*} [DecidableEq α] (s : Finset α) (a b : α)
    (P : α → Prop) [DecidablePred P] (ha : ¬ P a) (hb : ¬ P b) :
    {x ∈ s ∪ {a, b} | P x} = {x ∈ s | P x} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    and_congr_left_iff]
  refine fun hx ↦ ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with hs | rfl | rfl
  · exact hs
  · exact (ha hx).elim
  · exact (hb hx).elim

private lemma tupleLex_erase_of_mem
    {comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))} {m : ℕ}
    {𝒩 : Finset (Node n)} {N : Node n} (hN : N ∈ 𝒩) (hNm : N.magnitude comp ≤ m) :
    Relation.TupleLex (· < ·) (magCountTuple comp m (𝒩.erase N)) (magCountTuple comp m 𝒩) := by
  let i : Fin (m + 1) := ⟨m - N.magnitude comp, by omega⟩
  refine ⟨i, fun j hj ↦ ?_, ?_⟩
  · have hj_ne : N.magnitude comp ≠ m - j.val := by change j.val < m - N.magnitude comp at hj; omega
    simp only [magCountTuple]; exact congrArg Finset.card (filter_erase_eq_of_ne _ _ _ hj_ne)
  · simp only [magCountTuple, show m - i.val = N.magnitude comp by simp [i]; omega,
      filter_erase_comm]
    exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hN, rfl⟩)

private lemma tupleLex_magCountTuple_of_symbreakStep {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) {m : ℕ} {𝒩 𝒩' : Finset (Node n)}
    (hbound : ∀ M ∈ 𝒩, M.magnitude comp ≤ m) (hstep : SymbreakStep φ ext comp 𝒩 𝒩') :
    Relation.TupleLex (· < ·) (magCountTuple comp m 𝒩') (magCountTuple comp m 𝒩) := by
  rcases hstep with ⟨N, hN, p, hcan, rfl⟩ | ⟨N, hN, _, rfl⟩
  · have hNm : N.magnitude comp ≤ m := hbound N hN
    have hL := magnitude_branchLeft_lt hext hcan
    have hR := magnitude_branchRight_lt hext hcan
    have hcoord : ∀ j : Fin (m + 1), N.magnitude comp ≤ m - j.val →
        magCountTuple comp m (𝒩.erase N ∪ {N.branchLeft p, N.branchRight p}) j =
          magCountTuple comp m (𝒩.erase N) j := fun j hj ↦ by
      simp only [magCountTuple]
      rw [filter_union_pair_eq_of_not _ _ _ _ (by omega) (by omega)]
    let i : Fin (m + 1) := ⟨m - N.magnitude comp, by omega⟩
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · have hj_gt : N.magnitude comp < m - j.val := by
        change j.val < m - N.magnitude comp at hj; omega
      rw [hcoord j hj_gt.le]; simp only [magCountTuple]
      exact congrArg Finset.card (filter_erase_eq_of_ne _ _ _ (by omega))
    · rw [hcoord i (by simp [i]; omega)]
      simp only [magCountTuple, show m - i.val = N.magnitude comp by simp [i]; omega,
        filter_erase_comm]
      exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hN, rfl⟩)
  · exact tupleLex_erase_of_mem hN (hbound N hN)

/-- Termination (strong normalization) of `SymbreakStep φ ext comp` for any extension-completion
pair `(ext, comp)`: `SymbreakStep φ ext comp` satisfies `Relation.IsTerminating`, proved via
`Relation.wellFounded_tupleLex` on the `(m + 1)`-tuple of node-magnitude counts. -/
theorem isTerminating_symbreakStep {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) :
    Relation.IsTerminating (SymbreakStep φ ext comp) := by
  let m : ℕ := 2 ^ (2 ^ n) * 2 ^ (2 ^ n)
  have hwf_lex : WellFounded (Relation.TupleLex ((· < ·) : ℕ → ℕ → Prop) (n := m + 1)) :=
    Relation.wellFounded_tupleLex (wellFounded_lt (α := ℕ)) (m + 1)
  exact Subrelation.wf
    (fun {𝒩' 𝒩} hstep ↦
      tupleLex_magCountTuple_of_symbreakStep hext (fun M _ ↦ magnitude_le_pow_pow comp M) hstep)
    (InvImage.wf (magCountTuple comp m) hwf_lex)

/-- There is no infinite sequence of `Branch` and `Prune` rule applications in any proof system
`symbreak(φ, ext, comp)` when `(ext, comp)` is an extension-completion pair; proved directly by the
paper's dynamic `m = max_{N ∈ s 0} ‖N‖` lexicographic tuple descent over `Relation.TupleLex`. -/
theorem not_exists_infinite_symbreakStep_seq {φ : Finset (Finset (Fin n)) → Prop}
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : IsExtCompPair ext comp) :
    ¬ ∃ s : ℕ → Finset (Node n), ∀ k : ℕ, SymbreakStep φ ext comp (s k) (s (k + 1)) := by
  rintro ⟨s, hs⟩
  let m : ℕ := (s 0).sup (Node.magnitude comp)
  have hbound : ∀ k : ℕ, ∀ M ∈ s k, M.magnitude comp ≤ m := by
    intro k
    induction k with
    | zero => exact fun M hM ↦ Finset.le_sup (f := Node.magnitude comp) hM
    | succ k ih =>
      rcases hs k with ⟨N, hN, p, hcan, hEq⟩ | ⟨N, _, _, hEq⟩
      · rw [hEq]; intro M hM
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton] at hM
        rcases hM with ⟨_, hMk⟩ | rfl | rfl
        · exact ih M hMk
        · exact (magnitude_branchLeft_lt hext hcan).le.trans (ih N hN)
        · exact (magnitude_branchRight_lt hext hcan).le.trans (ih N hN)
      · rw [hEq]; exact fun M hM ↦ ih M (Finset.mem_of_mem_erase hM)
  have hwf_lex : WellFounded (Relation.TupleLex ((· < ·) : ℕ → ℕ → Prop) (n := m + 1)) :=
    Relation.wellFounded_tupleLex (wellFounded_lt (α := ℕ)) (m + 1)
  have hno_chain : ∀ t : Fin (m + 1) → ℕ,
      Acc (Relation.TupleLex (· < ·)) t → ∀ k : ℕ, magCountTuple comp m (s k) = t → False := by
    intro t hacc
    induction hacc with
    | intro t _ ih =>
      intro k htk
      exact ih _ (htk ▸ tupleLex_magCountTuple_of_symbreakStep hext (hbound k) (hs k)) (k + 1) rfl
  exact hno_chain (magCountTuple comp m (s 0)) (hwf_lex.apply _) 0 rfl

end MagnitudeAndTermination

end Papers.arxiv_2608_06432
