module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geevarghese Philip, Erlend Raa Vågset,
   "ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes",
   arXiv:2603.05406, https://arxiv.org/abs/2603.05406, DOI:
   https://doi.org/10.4230/LIPIcs.SoCG.2026.85. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05406.Defs
import Mathlib.Tactic

/-!
# Simplicial Aglets and Triangulated Surface Gadgets for the WiPS Reduction

This module formalizes the two-dimensional simplicial surface building blocks and aglet-relative
collapse calculus of Section 4 (`00ARXIVmain.tex:617-684`) and Appendix B
(`00ARXIVmain.tex:2111-2166`) of Geevarghese Philip and Erlend Raa Vågset, *ETH-Tight Complexity
of Optimal Morse Matching on Bounded-Treewidth Complexes* (`arXiv:2603.05406`, SoCG 2026):

* `HasTrianglePeelingMod` and `IsErasibleModAglet` (**Definition 21 — Aglet**,
  `00ARXIVmain.tex:2111-2116`): erasibility modulo a protected set of boundary 1-simplices, with
  equivalence `isErasibleModAglet_empty_iff` at empty aglet.
* `triComplex` and `PeelsTo`: pure two-dimensional triangle-hypergraph complexes, modular union
  pushouts (`PeelsTo.union_right`, `PeelsTo.union_left`, `PeelsTo.glue_peel`), top coface degree
  bounds, and exact bridge to `IsErasibleModAglet` and `deleteTwoSimplices`.
* `Circle3`, `capTriangles` (3-triangle lock cap with `capDetonator`), `prismTriangles` (6-triangle
  cylinder), `pantsTriangles` (11-triangle orientable pair-of-pants surface), and `handleTriangles`
  (22-triangle genus-1 lock handle with interior meridian pinch circle): verified for exact edge
  coface degrees, directional collapses modulo aglets, single-triangle deletion erasibility, and
  two-core persistence away from boundary circles.
-/

public section

namespace Papers.arxiv_2603_05406

/-! ### Aglet-relative triangle peelings (`IsErasibleModAglet`) and `PeelsTo` -/

section AgletCalculus

/-- `(1, 2)`-peeling sequence of `K` avoiding an aglet edge set `A` (`00ARXIVmain.tex:2111-2116`).
-/
inductive HasTrianglePeelingMod {ι : Type*} [DecidableEq ι]
    (A : Set (Finset ι)) :
    _root_.PreAbstractSimplicialComplex ι → List (Finset ι × Finset ι) → Prop
  | nil {K : _root_.PreAbstractSimplicialComplex ι} (hdim : K.dimension ≤ 1) :
      HasTrianglePeelingMod A K []
  | cons {K : _root_.PreAbstractSimplicialComplex ι} {e τ : Finset ι}
      {rest : List (Finset ι × Finset ι)}
      (hfree : _root_.PreAbstractSimplicialComplex.IsFreePair K e τ)
      (he : e.card = 2) (hτ : τ.card = 3) (heA : e ∉ A)
      (hrest : HasTrianglePeelingMod A (_root_.PreAbstractSimplicialComplex.deletion K e) rest) :
      HasTrianglePeelingMod A K ((e, τ) :: rest)

/-- **Definition 21 (Aglet, `00ARXIVmain.tex:2111-2116`)**: a two-dimensional simplicial complex
`K` is *erasible modulo the aglet* `A` if it admits a sequence of `(1, 2)`-elementary collapses to
dimension at most `1` in which no collapsed edge belongs to `A`. -/
@[expose] def IsErasibleModAglet {ι : Type*} [DecidableEq ι]
    (K : _root_.PreAbstractSimplicialComplex ι) (A : Set (Finset ι)) : Prop :=
  ∃ l : List (Finset ι × Finset ι), HasTrianglePeelingMod A K l

theorem HasTrianglePeelingMod.toHasTrianglePeeling {ι : Type*} [DecidableEq ι]
    {A : Set (Finset ι)} {K : _root_.PreAbstractSimplicialComplex ι}
    {l : List (Finset ι × Finset ι)} (h : HasTrianglePeelingMod A K l) :
    Morse.PreAbstractSimplicialComplex.HasTrianglePeeling K l := by
  induction h with
  | nil hdim => exact .nil hdim
  | cons hfree he hτ _ _ ih => exact .cons hfree he hτ ih

theorem HasTrianglePeelingMod.isErasible {ι : Type*} [DecidableEq ι]
    {A : Set (Finset ι)} {K : _root_.PreAbstractSimplicialComplex ι}
    {l : List (Finset ι × Finset ι)} (h : HasTrianglePeelingMod A K l) :
    Morse.PreAbstractSimplicialComplex.IsErasible K :=
  h.toHasTrianglePeeling.isErasible

/-- With empty aglet `A = ∅`, `IsErasibleModAglet K ∅` coincides with `IsErasible K` on any
two-dimensional complex `K`. -/
theorem isErasibleModAglet_empty_iff {ι : Type*} [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι}
    (hK : Morse.PreAbstractSimplicialComplex.IsTwoDim K) :
    IsErasibleModAglet K ∅ ↔ Morse.PreAbstractSimplicialComplex.IsErasible K := by
  constructor
  · rintro ⟨l, hl⟩
    exact hl.isErasible
  · intro her
    obtain ⟨l, hl⟩ :=
      Morse.PreAbstractSimplicialComplex.exists_hasTrianglePeeling_of_isErasible hK her
    clear hK her
    refine ⟨l, ?_⟩
    induction hl with
    | nil hdim => exact .nil hdim
    | cons hfree he hτ _ ih => exact .cons hfree he hτ (Set.notMem_empty _) ih

/-- Pure two-dimensional precomplex generated by a finite set of triangles `T`. -/
@[expose] def triComplex {ι : Type*} (T : Finset (Finset ι)) :
    _root_.PreAbstractSimplicialComplex ι :=
  TauCeti.PreAbstractSimplicialComplex.ofGenerators (T : Set (Finset ι))

theorem mem_triComplex {ι : Type*} {T : Finset (Finset ι)} {σ : Finset ι} :
    σ ∈ triComplex T ↔ σ.Nonempty ∧ ∃ τ ∈ T, σ ⊆ τ := by
  simpa only [triComplex, Finset.mem_coe] using
    (TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators (T := (T : Set (Finset ι))) (σ := σ))

theorem isTwoDim_triComplex {ι : Type*} {T : Finset (Finset ι)}
    (hT : ∀ τ ∈ T, τ.card = 3) :
    Morse.PreAbstractSimplicialComplex.IsTwoDim (triComplex T) := by
  intro σ hσ
  obtain ⟨_, τ, hτ, hστ⟩ := mem_triComplex.mp hσ
  exact (Finset.card_le_card hστ).trans (hT τ hτ).le

/-- In `triComplex T` (with 3-element generators), the 3-element faces are precisely `T`. -/
theorem mem_triComplex_card_three_iff {ι : Type*} {T : Finset (Finset ι)}
    (hT : ∀ τ ∈ T, τ.card = 3) {σ : Finset ι} :
    (σ ∈ triComplex T ∧ σ.card = 3) ↔ σ ∈ T := by
  rw [mem_triComplex]
  constructor
  · rintro ⟨⟨_, τ, hτ, hστ⟩, hcard⟩
    have hτ3 := hT τ hτ
    have heq := Finset.eq_of_subset_of_card_le hστ (by omega)
    exact heq ▸ hτ
  · intro hσ
    have hcard := hT σ hσ
    exact ⟨⟨Finset.card_pos.mp (by omega), σ, hσ, Finset.Subset.rfl⟩, hcard⟩

theorem triComplex_union {ι : Type*} [DecidableEq ι] (T₁ T₂ : Finset (Finset ι)) :
    triComplex (T₁ ∪ T₂) = triComplex T₁ ⊔ triComplex T₂ := by
  refine SetLike.ext fun σ => ?_
  change σ ∈ triComplex (T₁ ∪ T₂) ↔ σ ∈ triComplex T₁ ∨ σ ∈ triComplex T₂
  simp only [mem_triComplex, Finset.mem_union]
  constructor
  · rintro ⟨hne, τ, hτ₁ | hτ₂, hστ⟩
    · exact Or.inl ⟨hne, τ, hτ₁, hστ⟩
    · exact Or.inr ⟨hne, τ, hτ₂, hστ⟩
  · rintro (⟨hne, τ, hτ₁, hστ⟩ | ⟨hne, τ, hτ₂, hστ⟩)
    · exact ⟨hne, τ, Or.inl hτ₁, hστ⟩
    · exact ⟨hne, τ, Or.inr hτ₂, hστ⟩

/-- Top coface degree of `triComplex T` is bounded by the maximum number of triangles in `T`
containing any 2-element finset. -/
theorem hasTopCofaceDegreeAtMost_triComplex {ι : Type*} [DecidableEq ι]
    {T : Finset (Finset ι)} (hT : ∀ τ ∈ T, τ.card = 3) {d : ℕ}
    (hd : ∀ e : Finset ι, e.card = 2 → (T.filter (e ⊆ ·)).card ≤ d) :
    HasTopCofaceDegreeAtMost (triComplex T) d := by
  intro e _ he2
  have hset : {τ : Finset ι | τ ∈ triComplex T ∧ τ.card = 3 ∧ e ⊆ τ} =
      ↑(T.filter (e ⊆ ·)) := by
    ext τ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, ← and_assoc,
      mem_triComplex_card_three_iff hT]
  rw [hset, Set.ncard_coe_finset]
  exact hd e he2

/-- Combinatorial triangle-set peeling relation avoiding aglet edges in `A`. -/
inductive PeelsTo {ι : Type*} [DecidableEq ι] (A : Set (Finset ι)) :
    Finset (Finset ι) → Finset (Finset ι) → Prop
  | refl (T : Finset (Finset ι)) : PeelsTo A T T
  | step {T T' : Finset (Finset ι)} {e τ : Finset ι}
      (hτ : τ ∈ T) (he2 : e.card = 2) (heA : e ∉ A) (heτ : e ⊆ τ)
      (huniq : ∀ τ' ∈ T, e ⊆ τ' → τ' = τ)
      (hrest : PeelsTo A (T.erase τ) T') : PeelsTo A T T'

theorem PeelsTo.trans {ι : Type*} [DecidableEq ι] {A : Set (Finset ι)}
    {T₁ T₂ T₃ : Finset (Finset ι)} (h₁₂ : PeelsTo A T₁ T₂) (h₂₃ : PeelsTo A T₂ T₃) :
    PeelsTo A T₁ T₃ := by
  induction h₁₂ with
  | refl => exact h₂₃
  | step hτ he2 heA heτ huniq _ ih => exact .step hτ he2 heA heτ huniq (ih h₂₃)

theorem PeelsTo.mono_aglet {ι : Type*} [DecidableEq ι] {A₁ A₂ : Set (Finset ι)}
    (hsub : A₁ ⊆ A₂) {T T' : Finset (Finset ι)} (h : PeelsTo A₂ T T') :
    PeelsTo A₁ T T' := by
  induction h with
  | refl T => exact .refl T
  | step hτ he2 heA heτ huniq _ ih =>
    exact .step hτ he2 (fun h1 => heA (hsub h1)) heτ huniq ih

theorem PeelsTo.subset {ι : Type*} [DecidableEq ι] {A : Set (Finset ι)}
    {T T' : Finset (Finset ι)} (h : PeelsTo A T T') : T' ⊆ T := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ _ _ _ _ _ ih => exact ih.trans (Finset.erase_subset _ _)

/-- **Pushout of `PeelsTo` along a union**: if `T₁` peels to `T₁'` modulo `A` and every 2-element
edge shared between `T₁` and `T₂` belongs to `A`, then `T₁ ∪ T₂` peels to `T₁' ∪ T₂` modulo `A`. -/
theorem PeelsTo.union_right {ι : Type*} [DecidableEq ι] {A : Set (Finset ι)}
    {T₁ T₁' : Finset (Finset ι)} (T₂ : Finset (Finset ι))
    (h : PeelsTo A T₁ T₁')
    (hsep : ∀ τ₁ ∈ T₁, ∀ τ₂ ∈ T₂, ∀ e : Finset ι, e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ → e ∈ A) :
    PeelsTo A (T₁ ∪ T₂) (T₁' ∪ T₂) := by
  induction h with
  | refl T => exact .refl (T ∪ T₂)
  | @step T T'' e τ hτ he2 heA heτ huniq _ ih =>
    have hnot_T₂ : ∀ τ₂ ∈ T₂, ¬ e ⊆ τ₂ := fun τ₂ hτ₂ heτ₂ =>
      heA (hsep τ hτ τ₂ hτ₂ e he2 heτ heτ₂)
    have hτ_not_T₂ : τ ∉ T₂ := fun hτ₂ => hnot_T₂ τ hτ₂ heτ
    have herase_union : (T ∪ T₂).erase τ = T.erase τ ∪ T₂ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, hxT | hxT₂⟩
        · exact Or.inl ⟨hne, hxT⟩
        · exact Or.inr hxT₂
      · rintro (⟨hne, hxT⟩ | hxT₂)
        · exact ⟨hne, Or.inl hxT⟩
        · exact ⟨fun h => hτ_not_T₂ (h ▸ hxT₂), Or.inr hxT₂⟩
    refine .step (Finset.mem_union_left _ hτ) he2 heA heτ (fun τ' hτ' heτ' => ?_) ?_
    · rcases Finset.mem_union.mp hτ' with h₁ | h₂
      · exact huniq τ' h₁ heτ'
      · exact (hnot_T₂ τ' h₂ heτ').elim
    · rw [herase_union]
      exact ih fun τ₁ hτ₁ => hsep τ₁ (Finset.erase_subset _ _ hτ₁)

theorem PeelsTo.union_left {ι : Type*} [DecidableEq ι] {A : Set (Finset ι)}
    (T₁ : Finset (Finset ι)) {T₂ T₂' : Finset (Finset ι)}
    (h : PeelsTo A T₂ T₂')
    (hsep : ∀ τ₁ ∈ T₁, ∀ τ₂ ∈ T₂, ∀ e : Finset ι, e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ → e ∈ A) :
    PeelsTo A (T₁ ∪ T₂) (T₁ ∪ T₂') := by
  rw [Finset.union_comm T₁ T₂, Finset.union_comm T₁ T₂']
  exact h.union_right T₁ fun τ₂ hτ₂ τ₁ hτ₁ e he2 heτ₂ heτ₁ =>
    hsep τ₁ hτ₁ τ₂ hτ₂ e he2 heτ₁ heτ₂

/-- Special case of `PeelsTo.union_right` when `T₁` peels completely to `∅`. -/
theorem PeelsTo.peel_union_left {ι : Type*} [DecidableEq ι] {A : Set (Finset ι)}
    {T₁ : Finset (Finset ι)} (T₂ : Finset (Finset ι))
    (h : PeelsTo A T₁ ∅)
    (hsep : ∀ τ₁ ∈ T₁, ∀ τ₂ ∈ T₂, ∀ e : Finset ι, e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ → e ∈ A) :
    PeelsTo A (T₁ ∪ T₂) T₂ := by
  simpa only [Finset.empty_union] using h.union_right T₂ hsep

/-- Extending an aglet with edges `B` that never occur inside `T`. -/
theorem PeelsTo.avoid_disjoint {ι : Type*} [DecidableEq ι] {A B : Set (Finset ι)}
    {T T' : Finset (Finset ι)} (h : PeelsTo A T T')
    (hdisj : ∀ τ ∈ T, ∀ e ∈ B, ¬ e ⊆ τ) :
    PeelsTo (A ∪ B) T T' := by
  induction h with
  | refl T₀ => exact .refl T₀
  | @step T₀ T'' e τ hτ he2 heA heτ huniq _ ih =>
    have heB : e ∉ B := fun hb => hdisj τ hτ e hb heτ
    refine .step hτ he2 (fun hmem => hmem.elim heA heB) heτ huniq ?_
    exact ih fun τ₁ hτ₁ => hdisj τ₁ (Finset.erase_subset _ _ hτ₁)

/-- Sequential gluing of modular peelings across a shared boundary interface `S`. -/
theorem PeelsTo.glue_peel {ι : Type*} [DecidableEq ι] {A S : Set (Finset ι)}
    {T₁ T₂ : Finset (Finset ι)}
    (h₁ : PeelsTo (A ∪ S) T₁ ∅)
    (hsep : ∀ τ₁ ∈ T₁, ∀ τ₂ ∈ T₂, ∀ e : Finset ι,
      e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ → e ∈ A ∪ S)
    (h₂ : PeelsTo A T₂ ∅) :
    PeelsTo A (T₁ ∪ T₂) ∅ :=
  ((h₁.peel_union_left T₂ hsep).mono_aglet Set.subset_union_left).trans h₂

/-- **Bridge from `PeelsTo` to `IsErasibleModAglet`**: for any two-dimensional precomplex `K` whose
3-element faces coincide with `T`, `PeelsTo A T ∅` yields `IsErasibleModAglet K A`. -/
theorem PeelsTo.isErasibleModAglet {ι : Type*} [DecidableEq ι] {A : Set (Finset ι)}
    {T : Finset (Finset ι)} (hpeel : PeelsTo A T ∅) :
    ∀ {K : _root_.PreAbstractSimplicialComplex ι},
      Morse.PreAbstractSimplicialComplex.IsTwoDim K →
      (∀ σ : Finset ι, (σ ∈ K ∧ σ.card = 3) ↔ σ ∈ T) →
      IsErasibleModAglet K A := by
  generalize hE : (∅ : Finset (Finset ι)) = E at hpeel
  induction hpeel with
  | refl T₀ =>
    subst hE
    intro K hK2 hKT
    refine ⟨[], .nil (Morse.PreAbstractSimplicialComplex.dimension_le_one_iff_card_le_two.mpr
      fun σ hσ => ?_)⟩
    have hle3 := hK2 σ hσ
    by_contra hgt2
    have hcard3 : σ.card = 3 := by omega
    exact Finset.notMem_empty σ ((hKT σ).mp ⟨hσ, hcard3⟩)
  | @step T₀ T' e τ hτ he2 heA heτ huniq _ ih =>
    subst hE
    intro K hK2 hKT
    obtain ⟨hτK, hτ3⟩ := (hKT τ).mpr hτ
    have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
    have heK : e ∈ K := (K.isRelLowerSet_faces hτK).2 heτ he_ne
    have hssub : e ⊂ τ := Finset.ssubset_iff_subset_ne.mpr ⟨heτ, fun h => by rw [h] at he2; omega⟩
    have hfree : _root_.PreAbstractSimplicialComplex.IsFreePair K e τ := by
      refine ⟨heK, hτK, hssub, fun ω hω heω => ?_⟩
      have hle3 : ω.card ≤ 3 := hK2 ω hω
      have hge2 : 2 ≤ ω.card := he2 ▸ Finset.card_le_card heω
      rcases (show ω.card = 2 ∨ ω.card = 3 by omega) with hc2 | hc3
      · exact Or.inl (Finset.eq_of_subset_of_card_le heω (by omega)).symm
      · exact Or.inr (huniq ω ((hKT ω).mp ⟨hω, hc3⟩) heω)
    have hK'2 : Morse.PreAbstractSimplicialComplex.IsTwoDim
        (_root_.PreAbstractSimplicialComplex.deletion K e) :=
      hK2.mono _root_.PreAbstractSimplicialComplex.deletion_le
    have hKT' : ∀ σ : Finset ι,
        (σ ∈ _root_.PreAbstractSimplicialComplex.deletion K e ∧ σ.card = 3) ↔ σ ∈ T₀.erase τ := by
      intro σ
      rw [_root_.PreAbstractSimplicialComplex.mem_deletion, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hσK, hnot_e⟩, hσ3⟩
        have hσT : σ ∈ T₀ := (hKT σ).mp ⟨hσK, hσ3⟩
        exact ⟨fun hστ => hnot_e (hστ ▸ heτ), hσT⟩
      · rintro ⟨hne, hσT⟩
        obtain ⟨hσK, hσ3⟩ := (hKT σ).mpr hσT
        exact ⟨⟨hσK, fun heσ => hne (huniq σ hσT heσ)⟩, hσ3⟩
    obtain ⟨rest, hrest⟩ := ih rfl hK'2 hKT'
    exact ⟨(e, τ) :: rest, .cons hfree he2 hτ3 heA hrest⟩

/-- Corollary of `PeelsTo.isErasibleModAglet` for `deleteTwoSimplices (triComplex T) S`. -/
theorem PeelsTo.isErasible_deleteTwoSimplices {ι : Type*} [DecidableEq ι]
    {T : Finset (Finset ι)} (hT : ∀ τ ∈ T, τ.card = 3) (S : Finset (Finset ι))
    (hpeel : PeelsTo (∅ : Set (Finset ι)) (T \ S) ∅) :
    Morse.PreAbstractSimplicialComplex.IsErasible
      (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
        (triComplex T) (S : Set (Finset ι))) := by
  have hK2 : Morse.PreAbstractSimplicialComplex.IsTwoDim (triComplex T) := isTwoDim_triComplex hT
  have hdel2 : Morse.PreAbstractSimplicialComplex.IsTwoDim
      (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
        (triComplex T) (S : Set (Finset ι))) :=
    hK2.mono (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices_le _ _)
  rw [← isErasibleModAglet_empty_iff hdel2]
  refine hpeel.isErasibleModAglet hdel2 fun σ => ?_
  rw [Morse.PreAbstractSimplicialComplex.mem_deleteTwoSimplices_of_isTwoDim hK2,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hσK, hnot⟩, hσ3⟩
    exact ⟨(mem_triComplex_card_three_iff hT).mp ⟨hσK, hσ3⟩, fun hσS => hnot ⟨hσ3, hσS⟩⟩
  · rintro ⟨hσT, hnotS⟩
    obtain ⟨hσK, hσ3⟩ := (mem_triComplex_card_three_iff hT).mpr hσT
    exact ⟨⟨hσK, fun ⟨_, hS⟩ => hnotS hS⟩, hσ3⟩

end AgletCalculus

/-! ### Shallow-depth `List`-based finite-template verifier and injective embedding transport -/

section TemplateTransport

/-- Map a finset along an embedding `f : α ↪ β`. -/
@[expose] def mapFace {α β : Type*} (f : α ↪ β) (σ : Finset α) : Finset β :=
  σ.map f

theorem mapFace_injective {α β : Type*} (f : α ↪ β) :
    Function.Injective (mapFace f) := by
  intro σ₁ σ₂ h
  ext a
  have hmem := Finset.ext_iff.mp h (f a)
  simpa only [mapFace, Finset.mem_map, f.injective.eq_iff, exists_eq_right] using hmem

/-- Map a family of finsets along `f : α ↪ β`. -/
@[expose] def mapTriSet {α β : Type*} (f : α ↪ β) (T : Finset (Finset α)) :
    Finset (Finset β) :=
  T.map ⟨mapFace f, mapFace_injective f⟩

@[simp]
theorem mem_mapTriSet {α β : Type*} (f : α ↪ β) {T : Finset (Finset α)} {σ : Finset β} :
    σ ∈ mapTriSet f T ↔ ∃ σ₀ ∈ T, mapFace f σ₀ = σ := by
  simp [mapTriSet]

@[simp]
theorem card_mapFace {α β : Type*} (f : α ↪ β) (σ : Finset α) :
    (mapFace f σ).card = σ.card :=
  Finset.card_map f

theorem mapFace_subset_mapFace {α β : Type*} (f : α ↪ β) {σ τ : Finset α} :
    mapFace f σ ⊆ mapFace f τ ↔ σ ⊆ τ :=
  Finset.map_subset_map

theorem mapTriSet_card_three {α β : Type*} (f : α ↪ β) {T : Finset (Finset α)}
    (hT : ∀ τ ∈ T, τ.card = 3) :
    ∀ τ ∈ mapTriSet f T, τ.card = 3 := by
  intro τ hτ
  obtain ⟨τ₀, hτ₀, rfl⟩ := (mem_mapTriSet f).mp hτ
  rw [card_mapFace, hT τ₀ hτ₀]

theorem mapTriSet_erase {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (T : Finset (Finset α)) (τ : Finset α) :
    mapTriSet f (T.erase τ) = (mapTriSet f T).erase (mapFace f τ) := by
  ext σ
  simp only [mem_mapTriSet, Finset.mem_erase]
  constructor
  · rintro ⟨σ₀, ⟨hne, hσ₀⟩, rfl⟩
    exact ⟨fun h => hne (mapFace_injective f h), σ₀, hσ₀, rfl⟩
  · rintro ⟨hne, σ₀, hσ₀, rfl⟩
    exact ⟨σ₀, ⟨fun h => hne (congrArg (mapFace f) h), hσ₀⟩, rfl⟩

theorem mapTriSet_union {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (T₁ T₂ : Finset (Finset α)) :
    mapTriSet f (T₁ ∪ T₂) = mapTriSet f T₁ ∪ mapTriSet f T₂ := by
  simp [mapTriSet, Finset.map_union]

/-- Transporting `PeelsTo` along an injective vertex map `f : α ↪ β`. -/
theorem PeelsTo.map_emb {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    {A : Finset (Finset α)} {T T' : Finset (Finset α)}
    (h : PeelsTo (A : Set (Finset α)) T T') :
    PeelsTo (mapTriSet f A : Set (Finset β)) (mapTriSet f T) (mapTriSet f T') := by
  induction h with
  | refl T₀ => exact .refl _
  | @step T₀ T'' e τ hτ he2 heA heτ huniq _ ih =>
    have hτ' : mapFace f τ ∈ mapTriSet f T₀ := (mem_mapTriSet f).mpr ⟨τ, hτ, rfl⟩
    have he2' : (mapFace f e).card = 2 := by rw [card_mapFace, he2]
    have heA' : mapFace f e ∉ (mapTriSet f A : Set (Finset β)) := by
      rw [Finset.mem_coe, mem_mapTriSet]
      rintro ⟨e₀, he₀, heq⟩
      exact heA (Finset.mem_coe.mpr ((mapFace_injective f heq) ▸ he₀))
    have heτ' : mapFace f e ⊆ mapFace f τ := (mapFace_subset_mapFace f).mpr heτ
    refine .step hτ' he2' heA' heτ' (fun σ hσ heσ => ?_) ?_
    · obtain ⟨τ₀, hτ₀, rfl⟩ := (mem_mapTriSet f).mp hσ
      rw [mapFace_subset_mapFace] at heσ
      exact congrArg (mapFace f) (huniq τ₀ hτ₀ heσ)
    · rw [← mapTriSet_erase]
      exact ih

private theorem filter_mapTriSet_card_exact {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (T : Finset (Finset α)) (e₀ : Finset α) :
    ((mapTriSet f T).filter (mapFace f e₀ ⊆ ·)).card = (T.filter (e₀ ⊆ ·)).card := by
  have hfilt : (mapTriSet f T).filter (mapFace f e₀ ⊆ ·) =
      mapTriSet f (T.filter (e₀ ⊆ ·)) := by
    ext σ
    simp only [Finset.mem_filter, mem_mapTriSet]
    constructor
    · rintro ⟨⟨τ₀, hτ₀, rfl⟩, heσ⟩
      exact ⟨τ₀, ⟨hτ₀, (mapFace_subset_mapFace f).mp heσ⟩, rfl⟩
    · rintro ⟨τ₀, ⟨hτ₀, he₀τ₀⟩, rfl⟩
      exact ⟨⟨τ₀, hτ₀, rfl⟩, (mapFace_subset_mapFace f).mpr he₀τ₀⟩
  rw [hfilt, mapTriSet, Finset.card_map]

private theorem filter_mapTriSet_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (T B : Finset (Finset α)) {d : ℕ}
    (hdeg : ∀ e₀ : Finset α, e₀.card = 2 → e₀ ∉ B → (T.filter (e₀ ⊆ ·)).card ≤ d)
    {e : Finset β} (he2 : e.card = 2) (he_not : e ∉ mapTriSet f B) :
    ((mapTriSet f T).filter (e ⊆ ·)).card ≤ d := by
  classical
  by_cases hsub : ∀ x ∈ e, x ∈ Set.range f
  · let e₀ : Finset α := e.preimage f f.injective.injOn
    have hmap : mapFace f e₀ = e := by
      ext y
      simp only [mapFace, e₀, Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hy
        obtain ⟨a, ha_eq⟩ := hsub y hy
        exact ⟨a, ha_eq.symm ▸ hy, ha_eq⟩
    rw [← hmap, filter_mapTriSet_card_exact]
    have he₀2 : e₀.card = 2 := by rw [← card_mapFace f, hmap]; exact he2
    have he₀_notB : e₀ ∉ B := fun hB => he_not ((mem_mapTriSet f).mpr ⟨e₀, hB, hmap⟩)
    exact hdeg e₀ he₀2 he₀_notB
  · have hemp : (mapTriSet f T).filter (e ⊆ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ hσ heσ
      obtain ⟨τ₀, _, rfl⟩ := (mem_mapTriSet f).mp hσ
      refine hsub fun x hx => ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (heσ hx)
      exact ⟨a, rfl⟩
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le d

private theorem mapTriSet_card_and_range {m : ℕ} (emb : Fin m ↪ ℕ)
    {T : Finset (Finset (Fin m))} (hT3 : ∀ τ₀ ∈ T, τ₀.card = 3)
    {R : Finset ℕ} (hrange : ∀ a : Fin m, emb a ∈ R) :
    (∀ τ ∈ mapTriSet emb T, τ.card = 3 ∧ τ ⊆ R) ∧
    (∀ e : Finset ℕ, ¬ e ⊆ R → (mapTriSet emb T).filter (e ⊆ ·) = ∅) := by
  refine ⟨fun τ hτ => ⟨mapTriSet_card_three emb hT3 τ hτ, fun x hx => ?_⟩,
    fun e hnot => Finset.filter_eq_empty_iff.mpr fun τ hτ heτ => hnot fun x hx => ?_⟩
  · obtain ⟨_, _, rfl⟩ := (mem_mapTriSet emb).mp hτ
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact hrange a
  · obtain ⟨_, _, rfl⟩ := (mem_mapTriSet emb).mp hτ
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (heτ hx)
    exact hrange a

/-- Triangle finset `{a, b, c}` of a vertex triple on `Fin m`. -/
@[expose] def triFinset {m : ℕ} (t : Fin m × Fin m × Fin m) : Finset (Fin m) :=
  {t.1, t.2.1, t.2.2}

/-- Edge finset `{x, y}` of a vertex pair on `Fin m`. -/
@[expose] def edgeFinset {m : ℕ} (e : Fin m × Fin m) : Finset (Fin m) :=
  {e.1, e.2}

/-- Finite triangle family induced by a list of triples on `Fin m`. -/
@[expose] def trisFinset {m : ℕ} (ts : List (Fin m × Fin m × Fin m)) : Finset (Finset (Fin m)) :=
  (ts.map triFinset).toFinset

/-- Finite edge family induced by a list of pairs on `Fin m`. -/
@[expose] def edgesFinset {m : ℕ} (es : List (Fin m × Fin m)) : Finset (Finset (Fin m)) :=
  (es.map edgeFinset).toFinset

private def edgeSubEdge {m : ℕ} (e₁ e₂ : Fin m × Fin m) : Bool :=
  (e₁.1 == e₂.1 || e₁.1 == e₂.2) && (e₁.2 == e₂.1 || e₁.2 == e₂.2)

private def sameEdge {m : ℕ} (e₁ e₂ : Fin m × Fin m) : Bool :=
  edgeSubEdge e₁ e₂ && edgeSubEdge e₂ e₁

private def edgeSubTri {m : ℕ} (e : Fin m × Fin m) (t : Fin m × Fin m × Fin m) : Bool :=
  (e.1 == t.1 || e.1 == t.2.1 || e.1 == t.2.2) &&
    (e.2 == t.1 || e.2 == t.2.1 || e.2 == t.2.2)

private def triSubTri {m : ℕ} (t₁ t₂ : Fin m × Fin m × Fin m) : Bool :=
  (t₁.1 == t₂.1 || t₁.1 == t₂.2.1 || t₁.1 == t₂.2.2) &&
    (t₁.2.1 == t₂.1 || t₁.2.1 == t₂.2.1 || t₁.2.1 == t₂.2.2) &&
    (t₁.2.2 == t₂.1 || t₁.2.2 == t₂.2.1 || t₁.2.2 == t₂.2.2)

private def sameTri {m : ℕ} (t₁ t₂ : Fin m × Fin m × Fin m) : Bool :=
  triSubTri t₁ t₂ && triSubTri t₂ t₁

private theorem edgeSubEdge_iff {m : ℕ} {e₁ e₂ : Fin m × Fin m} :
    edgeSubEdge e₁ e₂ = true ↔ edgeFinset e₁ ⊆ edgeFinset e₂ := by
  simp only [edgeSubEdge, edgeFinset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton]

private theorem sameEdge_iff {m : ℕ} {e₁ e₂ : Fin m × Fin m} :
    sameEdge e₁ e₂ = true ↔ edgeFinset e₁ = edgeFinset e₂ := by
  rw [sameEdge, Bool.and_eq_true, edgeSubEdge_iff, edgeSubEdge_iff, Finset.Subset.antisymm_iff]

private theorem edgeSubTri_iff {m : ℕ} {e : Fin m × Fin m} {t : Fin m × Fin m × Fin m} :
    edgeSubTri e t = true ↔ edgeFinset e ⊆ triFinset t := by
  simp only [edgeSubTri, edgeFinset, triFinset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton,
    or_assoc]

private theorem triSubTri_iff {m : ℕ} {t₁ t₂ : Fin m × Fin m × Fin m} :
    triSubTri t₁ t₂ = true ↔ triFinset t₁ ⊆ triFinset t₂ := by
  simp only [triSubTri, triFinset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton,
    or_assoc, and_assoc]

private theorem sameTri_iff {m : ℕ} {t₁ t₂ : Fin m × Fin m × Fin m} :
    sameTri t₁ t₂ = true ↔ triFinset t₁ = triFinset t₂ := by
  rw [sameTri, Bool.and_eq_true, triSubTri_iff, triSubTri_iff, Finset.Subset.antisymm_iff]

private theorem any_sameEdge_iff {m : ℕ} {e : Fin m × Fin m} {es : List (Fin m × Fin m)} :
    es.any (sameEdge e) = true ↔ edgeFinset e ∈ edgesFinset es := by
  simp only [List.any_eq_true, sameEdge_iff, edgesFinset, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨e', he', heq⟩ => ⟨e', he', heq.symm⟩, fun ⟨e', he', heq⟩ => ⟨e', he', heq.symm⟩⟩

private def nodupTris {m : ℕ} : List (Fin m × Fin m × Fin m) → Bool
  | [] => true
  | t :: rest => !(rest.any (sameTri t)) && nodupTris rest

private theorem nodupTris_iff {m : ℕ} :
    ∀ {ts : List (Fin m × Fin m × Fin m)}, nodupTris ts = true ↔ (ts.map triFinset).Nodup
  | [] => by simp [nodupTris]
  | t :: rest => by
    simp only [nodupTris, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true,
      List.map_cons, List.nodup_cons, List.mem_map, nodupTris_iff]
    refine and_congr_left' ⟨fun h ⟨t', ht', heq⟩ => ?_, fun h t' ht' => ?_⟩
    · have ht := sameTri_iff.mpr heq.symm
      rw [h t' ht'] at ht
      contradiction
    · rw [Bool.eq_false_iff]
      intro hst
      exact h ⟨t', ht', (sameTri_iff.mp hst).symm⟩

private def validTris {m : ℕ} (ts : List (Fin m × Fin m × Fin m)) : Bool :=
  nodupTris ts && ts.all fun t => (t.1 != t.2.1) && (t.2.1 != t.2.2) && (t.2.2 != t.1)

private theorem validTris_card_three {m : ℕ} {ts : List (Fin m × Fin m × Fin m)}
    (hv : validTris ts = true) :
    ∀ τ ∈ trisFinset ts, τ.card = 3 := by
  simp only [validTris, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hv
  intro τ hτ
  simp only [trisFinset, List.mem_toFinset, List.mem_map] at hτ
  obtain ⟨t, ht, rfl⟩ := hτ
  obtain ⟨⟨hne01, hne12⟩, hne20⟩ := hv.2 t ht
  dsimp only [triFinset]
  have h0 : t.1 ∉ ({t.2.1, t.2.2} : Finset (Fin m)) := by simp [hne01, hne20.symm]
  rw [Finset.card_insert_of_notMem h0, Finset.card_pair hne12]

private theorem nodup_toFinset_filter_card {α : Type*} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → ∀ (p : α → Prop) [DecidablePred p],
      (L.toFinset.filter p).card = (L.filter fun x => decide (p x)).length
  | [], _, _, _ => by simp
  | a :: as, hnd, p, _ => by
    obtain ⟨ha, hnd_as⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.filter_insert]
    have ha_not : a ∉ as.toFinset.filter p := fun h =>
      ha (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
    by_cases hp : p a
    · simp [hp, Finset.card_insert_of_notMem ha_not, nodup_toFinset_filter_card hnd_as p]
    · simp [hp, nodup_toFinset_filter_card hnd_as p]

private theorem filter_edgeSubTri_length {m : ℕ} {ts : List (Fin m × Fin m × Fin m)}
    (hnd : (ts.map triFinset).Nodup) (e : Fin m × Fin m) :
    ((trisFinset ts).filter (edgeFinset e ⊆ ·)).card = (ts.filter (edgeSubTri e)).length := by
  rw [trisFinset, nodup_toFinset_filter_card hnd (edgeFinset e ⊆ ·), List.filter_map]
  have hfn : ((fun x => decide (edgeFinset e ⊆ x)) ∘ triFinset) = edgeSubTri e := by
    ext t
    rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, edgeSubTri_iff]
  rw [hfn, List.length_map]

private def triEdges {m : ℕ} (t : Fin m × Fin m × Fin m) : List (Fin m × Fin m) :=
  [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

/-- Shallow-depth executable greedy peeling checker on `List (Fin m × Fin m × Fin m)`. -/
private def canPeelList {m : ℕ} (B : List (Fin m × Fin m)) :
    ℕ → List (Fin m × Fin m × Fin m) → Bool
  | 0, ts => ts.isEmpty
  | _ + 1, [] => true
  | fuel + 1, ts =>
    match (ts.flatMap triEdges).find? fun e =>
        (e.1 != e.2) && !(B.any (sameEdge e)) && ((ts.filter (edgeSubTri e)).length == 1) with
    | none => false
    | some e => canPeelList B fuel (ts.filter fun t => !edgeSubTri e t)

private theorem peelsTo_of_canPeelList {m : ℕ} (B : List (Fin m × Fin m)) :
    ∀ (fuel : ℕ) {ts : List (Fin m × Fin m × Fin m)},
      (ts.map triFinset).Nodup →
      canPeelList B fuel ts = true →
      PeelsTo (edgesFinset B : Set (Finset (Fin m))) (trisFinset ts) ∅
  | 0, ts, _, h => by
    have hemp : ts = [] := List.isEmpty_iff.mp h
    subst hemp
    exact .refl ∅
  | fuel + 1, [], _, _ => .refl ∅
  | fuel + 1, t₀ :: ts₀, hnd, h => by
    let ts := t₀ :: ts₀
    change canPeelList B (fuel + 1) ts = true at h
    unfold canPeelList at h
    let pred : Fin m × Fin m → Bool := fun e =>
      (e.1 != e.2) && !(B.any (sameEdge e)) && ((ts.filter (edgeSubTri e)).length == 1)
    cases hfind : (ts.flatMap triEdges).find? pred with
    | none => rw [hfind] at h; contradiction
    | some e =>
      rw [hfind] at h
      have hpred : pred e = true := List.find?_some (p := pred) hfind
      simp only [pred, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at hpred
      obtain ⟨⟨hne_e, hnotB⟩, hlen1⟩ := hpred
      have he2 : (edgeFinset e).card = 2 := Finset.card_pair hne_e
      have heA : edgeFinset e ∉ (edgesFinset B : Set (Finset (Fin m))) := by
        rw [Finset.mem_coe, ← any_sameEdge_iff, hnotB]
        decide
      have hcard1 : ((trisFinset ts).filter (edgeFinset e ⊆ ·)).card = 1 := by
        rw [filter_edgeSubTri_length hnd e, hlen1]
      obtain ⟨τ, hτ_eq⟩ := Finset.card_eq_one.mp hcard1
      have hτ_mem : τ ∈ (trisFinset ts).filter (edgeFinset e ⊆ ·) :=
        hτ_eq ▸ Finset.mem_singleton_self τ
      obtain ⟨hτT, heτ⟩ := Finset.mem_filter.mp hτ_mem
      have huniq : ∀ τ' ∈ trisFinset ts, edgeFinset e ⊆ τ' → τ' = τ := fun τ' hτ' heτ' =>
        Finset.mem_singleton.mp (hτ_eq ▸ Finset.mem_filter.mpr ⟨hτ', heτ'⟩)
      let ts' := ts.filter fun t => !edgeSubTri e t
      have hnd' : (ts'.map triFinset).Nodup :=
        hnd.sublist ((List.filter_sublist).map triFinset)
      have htris_eq : trisFinset ts' = (trisFinset ts).erase τ := by
        ext σ
        simp only [trisFinset, ts', List.mem_toFinset, List.mem_map, List.mem_filter,
          Bool.not_eq_true', Finset.mem_erase]
        constructor
        · rintro ⟨t, ⟨ht, hfalse⟩, rfl⟩
          have hnot_sub : ¬ edgeFinset e ⊆ triFinset t := by
            rw [← edgeSubTri_iff, hfalse]; decide
          exact ⟨fun heq => hnot_sub (heq ▸ heτ), t, ht, rfl⟩
        · rintro ⟨hne_στ, t, ht, rfl⟩
          refine ⟨t, ⟨ht, ?_⟩, rfl⟩
          rw [Bool.eq_false_iff]
          intro hsub_b
          exact hne_στ (huniq (triFinset t)
            (List.mem_toFinset.mpr (List.mem_map_of_mem ht)) (edgeSubTri_iff.mp hsub_b))
      have ih := peelsTo_of_canPeelList B fuel hnd' h
      rw [htris_eq] at ih
      exact .step hτT he2 heA heτ huniq ih

private def canPeelEraseList {m : ℕ} (B : List (Fin m × Fin m)) (fuel : ℕ)
    (ts : List (Fin m × Fin m × Fin m)) : Bool :=
  ts.all fun t => canPeelList B fuel (ts.filter fun t' => !sameTri t t')

private theorem peelsTo_erase_of_canPeelEraseList {m : ℕ} {B : List (Fin m × Fin m)} {fuel : ℕ}
    {ts : List (Fin m × Fin m × Fin m)} (hnd : (ts.map triFinset).Nodup)
    (h : canPeelEraseList B fuel ts = true) :
    ∀ τ ∈ trisFinset ts,
      PeelsTo (edgesFinset B : Set (Finset (Fin m))) ((trisFinset ts).erase τ) ∅ := by
  rw [canPeelEraseList, List.all_eq_true] at h
  intro τ hτ
  simp only [trisFinset, List.mem_toFinset, List.mem_map] at hτ
  obtain ⟨t, ht, rfl⟩ := hτ
  let ts' := ts.filter fun t' => !sameTri t t'
  have hnd' : (ts'.map triFinset).Nodup :=
    hnd.sublist ((List.filter_sublist).map triFinset)
  have hpeel := peelsTo_of_canPeelList B fuel hnd' (h t ht)
  have heq : trisFinset ts' = (trisFinset ts).erase (triFinset t) := by
    ext σ
    simp only [trisFinset, ts', List.mem_toFinset, List.mem_map, List.mem_filter,
      Bool.not_eq_true', Finset.mem_erase]
    constructor
    · rintro ⟨t', ⟨ht', hfalse⟩, rfl⟩
      have hne : triFinset t' ≠ triFinset t := fun heq => by
        have hs := sameTri_iff.mpr heq.symm
        rw [hfalse] at hs; contradiction
      exact ⟨hne, t', ht', rfl⟩
    · rintro ⟨hne, t', ht', rfl⟩
      refine ⟨t', ⟨ht', ?_⟩, rfl⟩
      rw [Bool.eq_false_iff]
      intro hs
      exact hne (sameTri_iff.mp hs).symm
  rwa [heq] at hpeel

private def isTwoCoreList {m : ℕ} (B : List (Fin m × Fin m))
    (ts : List (Fin m × Fin m × Fin m)) : Bool :=
  ts.all fun t => (triEdges t).all fun e =>
    B.any (sameEdge e) || ts.any fun t' => !sameTri t' t && edgeSubTri e t'

private theorem twoCore_of_isTwoCoreList {m : ℕ} {B : List (Fin m × Fin m)}
    {ts : List (Fin m × Fin m × Fin m)} (hv : validTris ts = true)
    (h : isTwoCoreList B ts = true) (f : Fin m ↪ ℕ) :
    ∀ τ ∈ mapTriSet f (trisFinset ts), ∀ v ∈ τ,
      τ.erase v ∈ mapTriSet f (edgesFinset B) ∨
        ∃ τ' ∈ mapTriSet f (trisFinset ts), τ' ≠ τ ∧ τ.erase v ⊂ τ' := by
  have hv_all : ∀ t ∈ ts, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    simp only [validTris, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, and_assoc] at hv
    exact hv.2
  have hcard3 := validTris_card_three hv
  rw [isTwoCoreList, List.all_eq_true] at h
  intro τ hτ v hv_mem
  obtain ⟨τ₀, hτ₀, rfl⟩ := (mem_mapTriSet f).mp hτ
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv_mem
  have herase_map : (mapFace f τ₀).erase (f v₀) = mapFace f (τ₀.erase v₀) := by
    ext x
    simp only [mapFace, Finset.mem_erase, Finset.mem_map]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun h' => hne (congrArg f h'), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
      exact ⟨fun h' => hne (f.injective h'), a, ha, rfl⟩
  rw [herase_map]
  have hτ₀_mem := hτ₀
  simp only [trisFinset, List.mem_toFinset, List.mem_map] at hτ₀_mem
  obtain ⟨t, ht, htf_eq⟩ := hτ₀_mem
  subst htf_eq
  obtain ⟨hne01, hne12, hne20⟩ := hv_all t ht
  have he_mem : ∃ e ∈ triEdges t, (triFinset t).erase v₀ = edgeFinset e := by
    simp only [triFinset, Finset.mem_insert, Finset.mem_singleton] at hv₀
    rcases hv₀ with rfl | rfl | rfl
    · refine ⟨(t.2.1, t.2.2), by simp [triEdges], ?_⟩
      ext x; simp [triFinset, edgeFinset, hne01, hne20.symm]
    · refine ⟨(t.2.2, t.1), by simp [triEdges], ?_⟩
      ext x
      simp only [triFinset, edgeFinset, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, ne_eq]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inr rfl
        · exact (hne rfl).elim
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨hne12.symm, Or.inr (Or.inr rfl)⟩
        · exact ⟨hne01, Or.inl rfl⟩
    · refine ⟨(t.1, t.2.1), by simp [triEdges], ?_⟩
      ext x
      simp only [triFinset, edgeFinset, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, ne_eq]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hne rfl).elim
      · rintro (rfl | rfl)
        · exact ⟨hne20.symm, Or.inl rfl⟩
        · exact ⟨hne12, Or.inr (Or.inl rfl)⟩
  obtain ⟨e, he_tri, herase_eq⟩ := he_mem
  rw [herase_eq]
  have hedge_ok := List.all_eq_true.mp (h t ht) e he_tri
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hedge_ok
  rcases hedge_ok with hB | ⟨t', ht', hnot_same, he_sub⟩
  · exact Or.inl ((mem_mapTriSet f).mpr ⟨edgeFinset e, any_sameEdge_iff.mp
      (List.any_eq_true.mpr hB), rfl⟩)
  · have ht'_mem : triFinset t' ∈ trisFinset ts :=
      List.mem_toFinset.mpr (List.mem_map_of_mem ht')
    have hne_t' : triFinset t' ≠ triFinset t := fun heq => by
      rw [sameTri_iff.mpr heq] at hnot_same; contradiction
    have hsub_t' : edgeFinset e ⊆ triFinset t' := edgeSubTri_iff.mp he_sub
    have he_card : (edgeFinset e).card = 2 := by
      rw [← herase_eq, Finset.card_erase_of_mem hv₀, hcard3 _ hτ₀]
    have ht'_card : (triFinset t').card = 3 := hcard3 _ ht'_mem
    have hne_et' : edgeFinset e ≠ triFinset t' := fun heq => by rw [heq] at he_card; omega
    refine Or.inr ⟨mapFace f (triFinset t'), (mem_mapTriSet f).mpr ⟨triFinset t', ht'_mem, rfl⟩,
      fun heq => hne_t' (mapFace_injective f heq), ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨(mapFace_subset_mapFace f).mpr hsub_t', fun heq => hne_et' (mapFace_injective f heq)⟩

private def allEdgePairs (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun a =>
    ((List.finRange m).filter fun b => decide (a < b)).map fun b => (a, b)

private theorem exists_mem_allEdgePairs {m : ℕ} {e₀ : Finset (Fin m)} (he₀ : e₀.card = 2) :
    ∃ p ∈ allEdgePairs m, edgeFinset p = e₀ := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he₀
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨(a, b), ?_, rfl⟩
    simp only [allEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨a, List.mem_finRange a, b, ⟨List.mem_finRange b, hlt⟩, rfl⟩
  · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
    simp only [allEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨b, List.mem_finRange b, a, ⟨List.mem_finRange a, hgt⟩, rfl⟩

private def degCheckList {m : ℕ} (B : List (Fin m × Fin m)) (d : ℕ)
    (ts : List (Fin m × Fin m × Fin m)) : Bool :=
  (allEdgePairs m).all fun e =>
    let c := (ts.filter (edgeSubTri e)).length
    if B.any (sameEdge e) then c == 1 else decide (c ≤ d)

private theorem deg_of_degCheckList {m : ℕ} {B : List (Fin m × Fin m)} {d : ℕ}
    {ts : List (Fin m × Fin m × Fin m)} (hnd : (ts.map triFinset).Nodup)
    (hdeg : degCheckList B d ts = true) :
    ∀ e₀ : Finset (Fin m), e₀.card = 2 →
      (e₀ ∈ edgesFinset B → ((trisFinset ts).filter (e₀ ⊆ ·)).card = 1) ∧
      (e₀ ∉ edgesFinset B → ((trisFinset ts).filter (e₀ ⊆ ·)).card ≤ d) := by
  rw [degCheckList, List.all_eq_true] at hdeg
  intro e₀ he₀2
  obtain ⟨p, hp, rfl⟩ := exists_mem_allEdgePairs he₀2
  have hp_ok := hdeg p hp
  rw [filter_edgeSubTri_length hnd p]
  by_cases hB : edgeFinset p ∈ edgesFinset B
  · have hany : B.any (sameEdge p) = true := any_sameEdge_iff.mpr hB
    simp only [hany, ↓reduceIte, beq_iff_eq] at hp_ok
    exact ⟨fun _ => hp_ok, fun hnot => (hnot hB).elim⟩
  · have hany : B.any (sameEdge p) = false := by
      rw [Bool.eq_false_iff]; intro ht; exact hB (any_sameEdge_iff.mp ht)
    simp only [hany, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hp_ok
    exact ⟨fun hmem => (hB hmem).elim, fun _ => hp_ok⟩

private def pinchDegCheckList {m : ℕ} (P : List (Fin m × Fin m))
    (ts : List (Fin m × Fin m × Fin m)) : Bool :=
  P.all fun e => (ts.filter (edgeSubTri e)).length == 2

private theorem pinchDeg_of_pinchDegCheckList {m : ℕ} {P : List (Fin m × Fin m)}
    {ts : List (Fin m × Fin m × Fin m)} (hnd : (ts.map triFinset).Nodup)
    (hp : pinchDegCheckList P ts = true) :
    ∀ e₀ ∈ edgesFinset P, ((trisFinset ts).filter (e₀ ⊆ ·)).card = 2 := by
  rw [pinchDegCheckList, List.all_eq_true] at hp
  intro e₀ he₀
  simp only [edgesFinset, List.mem_toFinset, List.mem_map] at he₀
  obtain ⟨p, hp_mem, rfl⟩ := he₀
  rw [filter_edgeSubTri_length hnd p]
  exact beq_iff_eq.mp (hp p hp_mem)

private def noSubsetList {m : ℕ} (vs : List (Fin m))
    (ts : List (Fin m × Fin m × Fin m)) : Bool :=
  ts.all fun t => !(decide (t.1 ∈ vs) && decide (t.2.1 ∈ vs) && decide (t.2.2 ∈ vs))

private theorem not_subset_of_noSubsetList {m : ℕ} {vs : List (Fin m)}
    {ts : List (Fin m × Fin m × Fin m)} (h : noSubsetList vs ts = true)
    (emb : Fin m ↪ ℕ) {S : Finset ℕ}
    (hS : ∀ x, x ∈ S ↔ ∃ a ∈ vs, emb a = x) :
    ∀ τ ∈ mapTriSet emb (trisFinset ts), ¬ τ ⊆ S := by
  rw [noSubsetList, List.all_eq_true] at h
  intro τ hτ hsub
  obtain ⟨τ₀, hτ₀, rfl⟩ := (mem_mapTriSet emb).mp hτ
  simp only [trisFinset, List.mem_toFinset, List.mem_map] at hτ₀
  obtain ⟨⟨a, b, c⟩, ht_mem, rfl⟩ := hτ₀
  have hok := h (a, b, c) ht_mem
  have hmem : ∀ x ∈ ([a, b, c] : List (Fin m)), x ∈ vs := by
    intro x hx
    have hex : emb x ∈ mapFace emb (triFinset (a, b, c)) := by
      simp only [mapFace, triFinset, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := (hS (emb x)).mp (hsub hex)
    exact emb.injective heq ▸ hy
  have ha : a ∈ vs := hmem a (by simp)
  have hb : b ∈ vs := hmem b (by simp)
  have hc : c ∈ vs := hmem c (by simp)
  simp [ha, hb, hc] at hok

/-- Injective embedding `Fin m ↪ ℕ` defined directly by indexing into a `Nodup` vertex list. -/
private theorem nodup_getElem_inj {α : Type*} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hnd, 0, _ + 1, _, _, heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact (hnd.1 (heq ▸ List.getElem_mem _)).elim
  | _ :: _, hnd, _ + 1, 0, _, _, heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact (hnd.1 (heq.symm ▸ List.getElem_mem _)).elim
  | _ :: _, hnd, _ + 1, _ + 1, _, _, heq => by
    simp only [List.nodup_cons, List.getElem_cons_succ] at hnd heq
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 _ _ heq)

/-- Embedding `Fin m ↪ ℕ` backed by a duplicate-free list `l` of length `m`. -/
private def listEmb {m : ℕ} (l : List ℕ) (hm : l.length = m) (hnd : l.Nodup) : Fin m ↪ ℕ where
  toFun i := l[i.1]'(hm ▸ i.2)
  inj' i j h := Fin.ext (nodup_getElem_inj hnd (hm ▸ i.2) (hm ▸ j.2) h)

end TemplateTransport

/-! ### `Circle3` and the four triangulated 2-manifold building blocks -/

section SurfaceGadgets

/-- A triangulated boundary 3-cycle of three pairwise-distinct vertices in `ℕ`. -/
@[ext]
structure Circle3 where
  /-- First vertex of the 3-cycle. -/
  v0 : ℕ
  /-- Second vertex of the 3-cycle. -/
  v1 : ℕ
  /-- Third vertex of the 3-cycle. -/
  v2 : ℕ
  /-- Distinctness `v0 ≠ v1`. -/
  ne01 : v0 ≠ v1
  /-- Distinctness `v1 ≠ v2`. -/
  ne12 : v1 ≠ v2
  /-- Distinctness `v2 ≠ v0`. -/
  ne20 : v2 ≠ v0
  deriving DecidableEq

/-- Fresh 3-cycle on `{base, base + 1, base + 2}`. -/
@[expose, simps] def mkCircle3 (base : ℕ) : Circle3 where
  v0 := base
  v1 := base + 1
  v2 := base + 2
  ne01 := by omega
  ne12 := by omega
  ne20 := by omega

/-- Ordered vertex list `[v0, v1, v2]` of a `Circle3`. -/
@[expose] def Circle3.toList (C : Circle3) : List ℕ :=
  [C.v0, C.v1, C.v2]

/-- Vertex finset `{v0, v1, v2}` of a `Circle3`. -/
@[expose] def Circle3.verts (C : Circle3) : Finset ℕ :=
  {C.v0, C.v1, C.v2}

/-- Edge finset `{{v0, v1}, {v1, v2}, {v2, v0}}` of a `Circle3`. -/
@[expose] def Circle3.edges (C : Circle3) : Finset (Finset ℕ) :=
  {{C.v0, C.v1}, {C.v1, C.v2}, {C.v2, C.v0}}

theorem Circle3.toList_nodup (C : Circle3) : C.toList.Nodup := by
  simp [Circle3.toList, C.ne01, C.ne12, C.ne20.symm]

theorem Circle3.mem_toList_iff (C : Circle3) (x : ℕ) :
    x ∈ C.toList ↔ x ∈ C.verts := by
  simp [Circle3.toList, Circle3.verts]

theorem Circle3.toList_toFinset (C : Circle3) : C.toList.toFinset = C.verts := by
  ext x; simp [Circle3.toList, Circle3.verts]

theorem Circle3.verts_card (C : Circle3) : C.verts.card = 3 := by
  dsimp only [Circle3.verts]
  have h0 : C.v0 ∉ ({C.v1, C.v2} : Finset ℕ) := by simp [C.ne01, C.ne20.symm]
  rw [Finset.card_insert_of_notMem h0, Finset.card_pair C.ne12]

theorem Circle3.edge_card {C : Circle3} {e : Finset ℕ} (he : e ∈ C.edges) : e.card = 2 := by
  simp only [Circle3.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact Finset.card_pair C.ne01
  · exact Finset.card_pair C.ne12
  · exact Finset.card_pair C.ne20

theorem Circle3.edge_subset_verts {C : Circle3} {e : Finset ℕ} (he : e ∈ C.edges)
    : e ⊆ C.verts := by
  simp only [Circle3.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> intro x hx <;>
    simp only [Circle3.verts, Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto

theorem Circle3.mem_edges_iff {C : Circle3} {e : Finset ℕ} :
    e ∈ C.edges ↔ e.card = 2 ∧ e ⊆ C.verts := by
  refine ⟨fun he => ⟨C.edge_card he, C.edge_subset_verts he⟩, fun ⟨he2, hsub⟩ => ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
  have ha := hsub (Finset.mem_insert_self a {b})
  have hb := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  simp only [Circle3.verts, Finset.mem_insert, Finset.mem_singleton] at ha hb
  simp only [Circle3.edges, Finset.mem_insert, Finset.mem_singleton]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (hab rfl).elim | exact Or.inl rfl | exact Or.inl (Finset.pair_comm _ _) |
      exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl (Finset.pair_comm _ _)) |
      exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr (Finset.pair_comm _ _))

theorem mkCircle3_verts_bounds (base : ℕ) {v : ℕ} (hv : v ∈ (mkCircle3 base).verts) :
    base ≤ v ∧ v < base + 3 := by
  simp only [Circle3.verts, mkCircle3, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> omega

private theorem nodup_append_of_disjoint {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hd : Disjoint l₁.toFinset l₂.toFinset) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun _ hx₁ _ hx₂ h =>
    Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hx₁) (h ▸ List.mem_toFinset.mpr hx₂)⟩

private theorem mapFace_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (a b : α) : mapFace f {a, b} = {f a, f b} := by ext x; simp [mapFace]

private theorem mapFace_triple {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (a b c : α) : mapFace f {a, b, c} = {f a, f b, f c} := by ext x; simp [mapFace]

private theorem mapTriSet_trisFinset {m : ℕ} (emb : Fin m ↪ ℕ) (l : List (Fin m × Fin m × Fin m)) :
    mapTriSet emb (trisFinset l) =
      (l.map fun t => ({emb t.1, emb t.2.1, emb t.2.2} : Finset ℕ)).toFinset := by
  ext τ
  simp only [mem_mapTriSet, trisFinset, List.mem_toFinset, List.mem_map, triFinset]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (mapFace_triple emb t.1 t.2.1 t.2.2).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨{t.1, t.2.1, t.2.2}, ⟨t, ht, rfl⟩,
    mapFace_triple emb t.1 t.2.1 t.2.2⟩

private theorem mapTriSet_edges3 {m : ℕ} (emb : Fin m ↪ ℕ) (i₀ i₁ i₂ : Fin m) (C : Circle3)
    (h0 : emb i₀ = C.v0) (h1 : emb i₁ = C.v1) (h2 : emb i₂ = C.v2) :
    mapTriSet emb (edgesFinset [(i₀, i₁), (i₁, i₂), (i₂, i₀)]) = C.edges := by
  have h01 : mapFace emb {i₀, i₁} = {C.v0, C.v1} := by rw [mapFace_pair, h0, h1]
  have h12 : mapFace emb {i₁, i₂} = {C.v1, C.v2} := by rw [mapFace_pair, h1, h2]
  have h20 : mapFace emb {i₂, i₀} = {C.v2, C.v0} := by rw [mapFace_pair, h2, h0]
  ext e
  simp only [mem_mapTriSet, edgesFinset, edgeFinset, List.map, List.toFinset_cons,
    List.toFinset_nil, Finset.insert_empty, Finset.mem_insert, Finset.mem_singleton, Circle3.edges]
  constructor
  · rintro ⟨_, rfl | rfl | rfl, rfl⟩
    · exact Or.inl h01
    · exact Or.inr (Or.inl h12)
    · exact Or.inr (Or.inr h20)
  · rintro (rfl | rfl | rfl)
    · exact ⟨{i₀, i₁}, Or.inl rfl, h01⟩
    · exact ⟨{i₁, i₂}, Or.inr (Or.inl rfl), h12⟩
    · exact ⟨{i₂, i₀}, Or.inr (Or.inr rfl), h20⟩

/-! #### 1. Lock cap disc (`Fin 4` template: apex `0` over boundary `(1, 2, 3)`) -/

private def capL0 : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 1)]

private def capBL0 : List (Fin 4 × Fin 4) :=
  [(1, 2), (2, 3), (3, 1)]

private theorem capL0_valid : validTris capL0 = true := by decide
private theorem capL0_peel_free : canPeelList [] 3 capL0 = true := by decide
private theorem capL0_peel_erase : canPeelEraseList capBL0 3 capL0 = true := by decide
private theorem capL0_twoCore : isTwoCoreList capBL0 capL0 = true := by decide
private theorem capL0_deg : degCheckList capBL0 2 capL0 = true := by decide

private def capEmb (apex : ℕ) (U : Circle3) (hapex : apex ∉ U.verts) : Fin 4 ↪ ℕ :=
  listEmb (apex :: U.toList) rfl
    (List.nodup_cons.mpr ⟨fun h => hapex ((U.mem_toList_iff apex).mp h), U.toList_nodup⟩)

/-- 3-triangle lock cap disc from `apex` over boundary 3-cycle `U`. -/
def capTriangles (apex : ℕ) (U : Circle3) (hapex : apex ∉ U.verts) :
    Finset (Finset ℕ) :=
  mapTriSet (capEmb apex U hapex) (trisFinset capL0)

/-- Marked detonator triangle `{apex, U.v0, U.v1}` of `capTriangles` (`00ARXIVmain.tex:636`). -/
@[expose] def capDetonator (apex : ℕ) (U : Circle3) : Finset ℕ :=
  {apex, U.v0, U.v1}

theorem capDetonator_mem (apex : ℕ) (U : Circle3) (hapex : apex ∉ U.verts) :
    capDetonator apex U ∈ capTriangles apex U hapex := by
  rw [capTriangles, mem_mapTriSet]
  exact ⟨{0, 1, 2}, by simp [trisFinset, capL0, triFinset], mapFace_triple _ 0 1 2⟩

theorem capTriangles_props (apex : ℕ) (U : Circle3) (hapex : apex ∉ U.verts) :
    (∀ τ ∈ capTriangles apex U hapex, τ.card = 3 ∧ τ ⊆ insert apex U.verts) ∧
    PeelsTo (∅ : Set (Finset ℕ)) (capTriangles apex U hapex) ∅ ∧
    (∀ τ ∈ capTriangles apex U hapex,
      PeelsTo (U.edges : Set (Finset ℕ)) ((capTriangles apex U hapex).erase τ) ∅) ∧
    (∀ τ ∈ capTriangles apex U hapex, ∀ v ∈ τ,
      τ.erase v ∈ U.edges ∨ ∃ τ' ∈ capTriangles apex U hapex, τ' ≠ τ ∧ τ.erase v ⊂ τ') ∧
    (∀ e : Finset ℕ, e.card = 2 →
      (e ∈ U.edges → ((capTriangles apex U hapex).filter (e ⊆ ·)).card = 1) ∧
      (e ∉ U.edges → ((capTriangles apex U hapex).filter (e ⊆ ·)).card ≤ 2) ∧
      (¬ e ⊆ insert apex U.verts → (capTriangles apex U hapex).filter (e ⊆ ·) = ∅)) := by
  let emb := capEmb apex U hapex
  have hnd : (capL0.map triFinset).Nodup :=
    nodupTris_iff.mp (Bool.and_eq_true _ _ |>.mp capL0_valid).1
  have hB : mapTriSet emb (edgesFinset capBL0) = U.edges :=
    mapTriSet_edges3 emb 1 2 3 U rfl rfl rfl
  have hrange : ∀ a : Fin 4, emb a ∈ insert apex U.verts := fun a => by
    have hm : emb a ∈ (apex :: U.toList).toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    simpa only [List.toFinset_cons, U.toList_toFinset] using hm
  have hcr := mapTriSet_card_and_range emb (validTris_card_three capL0_valid) hrange
  refine ⟨hcr.1, ?_, ?_, ?_, ?_⟩
  · have hp := (peelsTo_of_canPeelList [] 3 hnd capL0_peel_free).map_emb emb
    simpa [capTriangles, edgesFinset, mapTriSet] using hp
  · intro τ hτ
    rw [capTriangles] at hτ ⊢
    obtain ⟨τ₀, hτ₀, rfl⟩ := (mem_mapTriSet emb).mp hτ
    rw [← mapTriSet_erase, ← hB]
    exact (peelsTo_erase_of_canPeelEraseList hnd capL0_peel_erase τ₀ hτ₀).map_emb emb
  · rw [capTriangles, ← hB]
    exact twoCore_of_isTwoCoreList capL0_valid capL0_twoCore emb
  · intro e he2
    refine ⟨?_, ?_, hcr.2 e⟩
    · intro heU
      rw [← hB, mem_mapTriSet] at heU
      obtain ⟨e₀, he₀B, rfl⟩ := heU
      have he₀2 : e₀.card = 2 := by rw [← card_mapFace emb]; exact he2
      rw [capTriangles, filter_mapTriSet_card_exact]
      exact (deg_of_degCheckList hnd capL0_deg e₀ he₀2).1 he₀B
    · intro he_notU
      rw [← hB] at he_notU
      rw [capTriangles]
      exact filter_mapTriSet_card_le emb (trisFinset capL0) (edgesFinset capBL0)
        (fun e₀ he₀2 hnot => (deg_of_degCheckList hnd capL0_deg e₀ he₀2).2 hnot) he2 he_notU

/-! #### 2. Cylinder / collar prism (`Fin 6` template: `U = (0, 1, 2)` to `V = (3, 4, 5)`) -/

private def prismL0 : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 4), (0, 3, 4), (1, 2, 5), (1, 4, 5), (2, 0, 3), (2, 5, 3)]

private def prismUL0 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 0)]
private def prismVL0 : List (Fin 6 × Fin 6) := [(3, 4), (4, 5), (5, 3)]

private theorem prismL0_valid : validTris prismL0 = true := by decide
private theorem prismL0_peel_from_U : canPeelList prismVL0 6 prismL0 = true := by decide
private theorem prismL0_peel_from_V : canPeelList prismUL0 6 prismL0 = true := by decide
private theorem prismL0_peel_erase :
    canPeelEraseList (prismUL0 ++ prismVL0) 6 prismL0 = true := by decide
private theorem prismL0_twoCore : isTwoCoreList (prismUL0 ++ prismVL0) prismL0 = true := by decide
private theorem prismL0_deg : degCheckList (prismUL0 ++ prismVL0) 2 prismL0 = true := by decide

private def prismEmb (U V : Circle3) (hdisj : Disjoint U.verts V.verts) : Fin 6 ↪ ℕ :=
  listEmb (U.toList ++ V.toList) rfl
    (nodup_append_of_disjoint U.toList_nodup V.toList_nodup
      (by rwa [U.toList_toFinset, V.toList_toFinset]))

/-- 6-triangle cylinder / collar prism connecting disjoint 3-cycles `U` and `V`. -/
def prismTriangles (U V : Circle3) (hdisj : Disjoint U.verts V.verts) :
    Finset (Finset ℕ) :=
  mapTriSet (prismEmb U V hdisj) (trisFinset prismL0)

private theorem edgesFinset_append {m : ℕ} (l₁ l₂ : List (Fin m × Fin m)) :
    edgesFinset (l₁ ++ l₂) = edgesFinset l₁ ∪ edgesFinset l₂ := by
  simp [edgesFinset, List.map_append, List.toFinset_append]

theorem prismTriangles_props (U V : Circle3) (hdisj : Disjoint U.verts V.verts) :
    (∀ τ ∈ prismTriangles U V hdisj, τ.card = 3 ∧ τ ⊆ U.verts ∪ V.verts) ∧
    PeelsTo (V.edges : Set (Finset ℕ)) (prismTriangles U V hdisj) ∅ ∧
    PeelsTo (U.edges : Set (Finset ℕ)) (prismTriangles U V hdisj) ∅ ∧
    (∀ τ ∈ prismTriangles U V hdisj,
      PeelsTo (↑(U.edges ∪ V.edges)) ((prismTriangles U V hdisj).erase τ) ∅) ∧
    (∀ τ ∈ prismTriangles U V hdisj, ∀ v ∈ τ,
      τ.erase v ∈ U.edges ∪ V.edges ∨
        ∃ τ' ∈ prismTriangles U V hdisj, τ' ≠ τ ∧ τ.erase v ⊂ τ') ∧
    (∀ e : Finset ℕ, e.card = 2 →
      (e ∈ U.edges ∪ V.edges → ((prismTriangles U V hdisj).filter (e ⊆ ·)).card = 1) ∧
      (e ∉ U.edges ∪ V.edges → ((prismTriangles U V hdisj).filter (e ⊆ ·)).card ≤ 2) ∧
      (¬ e ⊆ U.verts ∪ V.verts → (prismTriangles U V hdisj).filter (e ⊆ ·) = ∅)) := by
  let emb := prismEmb U V hdisj
  have hnd : (prismL0.map triFinset).Nodup :=
    nodupTris_iff.mp (Bool.and_eq_true _ _ |>.mp prismL0_valid).1
  have hU : mapTriSet emb (edgesFinset prismUL0) = U.edges :=
    mapTriSet_edges3 emb 0 1 2 U rfl rfl rfl
  have hV : mapTriSet emb (edgesFinset prismVL0) = V.edges :=
    mapTriSet_edges3 emb 3 4 5 V rfl rfl rfl
  have hUV : mapTriSet emb (edgesFinset (prismUL0 ++ prismVL0)) = U.edges ∪ V.edges := by
    rw [edgesFinset_append, mapTriSet_union, hU, hV]
  have hrange : ∀ a : Fin 6, emb a ∈ U.verts ∪ V.verts := fun a => by
    have hm : emb a ∈ (U.toList ++ V.toList).toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    simpa only [List.toFinset_append, U.toList_toFinset, V.toList_toFinset] using hm
  have hcr := mapTriSet_card_and_range emb (validTris_card_three prismL0_valid) hrange
  refine ⟨hcr.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prismTriangles, ← hV]
    exact (peelsTo_of_canPeelList prismVL0 6 hnd prismL0_peel_from_U).map_emb emb
  · rw [prismTriangles, ← hU]
    exact (peelsTo_of_canPeelList prismUL0 6 hnd prismL0_peel_from_V).map_emb emb
  · intro τ hτ
    rw [prismTriangles] at hτ ⊢
    obtain ⟨τ₀, hτ₀, rfl⟩ := (mem_mapTriSet emb).mp hτ
    rw [← mapTriSet_erase, ← hUV]
    exact (peelsTo_erase_of_canPeelEraseList hnd prismL0_peel_erase τ₀ hτ₀).map_emb emb
  · rw [prismTriangles, ← hUV]
    exact twoCore_of_isTwoCoreList prismL0_valid prismL0_twoCore emb
  · intro e he2
    refine ⟨?_, ?_, hcr.2 e⟩
    · intro heB
      rw [← hUV, mem_mapTriSet] at heB
      obtain ⟨e₀, he₀, rfl⟩ := heB
      have he₀2 : e₀.card = 2 := by rw [← card_mapFace emb]; exact he2
      rw [prismTriangles, filter_mapTriSet_card_exact]
      exact (deg_of_degCheckList hnd prismL0_deg e₀ he₀2).1 he₀
    · intro he_notB
      rw [← hUV] at he_notB
      rw [prismTriangles]
      exact filter_mapTriSet_card_le emb (trisFinset prismL0)
        (edgesFinset (prismUL0 ++ prismVL0))
        (fun e₀ he₀2 hnot => (deg_of_degCheckList hnd prismL0_deg e₀ he₀2).2 hnot) he2 he_notB

/-! #### 3. Orientable pair-of-pants 2-manifold (`Fin 9` template: `A = 0..2`, `B = 3..5`, `C =
  6..8`) -/

private def pantsL0 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 6, 7), (1, 2, 8), (1, 7, 8), (2, 0, 6), (2, 8, 6),
   (3, 4, 1), (3, 0, 1), (4, 5, 7), (4, 1, 7), (5, 3, 0), (5, 7, 0)]

private def pantsAL0 : List (Fin 9 × Fin 9) := [(0, 1), (1, 2), (2, 0)]
private def pantsBL0 : List (Fin 9 × Fin 9) := [(3, 4), (4, 5), (5, 3)]
private def pantsCL0 : List (Fin 9 × Fin 9) := [(6, 7), (7, 8), (8, 6)]

private theorem pantsL0_valid : validTris pantsL0 = true := by decide
private theorem pantsL0_peel_from_A :
    canPeelList (pantsBL0 ++ pantsCL0) 11 pantsL0 = true := by decide
private theorem pantsL0_peel_from_B :
    canPeelList (pantsAL0 ++ pantsCL0) 11 pantsL0 = true := by decide
private theorem pantsL0_peel_from_C :
    canPeelList (pantsAL0 ++ pantsBL0) 11 pantsL0 = true := by decide
private theorem pantsL0_peel_erase :
    canPeelEraseList (pantsAL0 ++ pantsBL0 ++ pantsCL0) 11 pantsL0 = true := by decide
private theorem pantsL0_twoCore :
    isTwoCoreList (pantsAL0 ++ pantsBL0 ++ pantsCL0) pantsL0 = true := by decide
private theorem pantsL0_deg :
    degCheckList (pantsAL0 ++ pantsBL0 ++ pantsCL0) 2 pantsL0 = true := by decide

private def pantsEmb (A B C : Circle3) (hAB : Disjoint A.verts B.verts)
    (hBC : Disjoint B.verts C.verts) (hCA : Disjoint C.verts A.verts) : Fin 9 ↪ ℕ :=
  listEmb (A.toList ++ B.toList ++ C.toList) rfl
    (nodup_append_of_disjoint
      (nodup_append_of_disjoint A.toList_nodup B.toList_nodup
        (by rwa [A.toList_toFinset, B.toList_toFinset]))
      C.toList_nodup
      (by
        rw [List.toFinset_append, A.toList_toFinset, B.toList_toFinset, C.toList_toFinset]
        exact Finset.disjoint_union_left.mpr ⟨hCA.symm, hBC⟩))

/-- 11-triangle orientable pair-of-pants 2-manifold connecting pairwise-disjoint 3-cycles
`A`, `B`, `C`. -/
def pantsTriangles (A B C : Circle3) (hAB : Disjoint A.verts B.verts)
    (hBC : Disjoint B.verts C.verts) (hCA : Disjoint C.verts A.verts) : Finset (Finset ℕ) :=
  mapTriSet (pantsEmb A B C hAB hBC hCA) (trisFinset pantsL0)

theorem pantsTriangles_props (A B C : Circle3) (hAB : Disjoint A.verts B.verts)
    (hBC : Disjoint B.verts C.verts) (hCA : Disjoint C.verts A.verts) :
    (∀ τ ∈ pantsTriangles A B C hAB hBC hCA, τ.card = 3 ∧ τ ⊆ A.verts ∪ B.verts ∪ C.verts) ∧
    PeelsTo (↑(B.edges ∪ C.edges)) (pantsTriangles A B C hAB hBC hCA) ∅ ∧
    PeelsTo (↑(A.edges ∪ C.edges)) (pantsTriangles A B C hAB hBC hCA) ∅ ∧
    PeelsTo (↑(A.edges ∪ B.edges)) (pantsTriangles A B C hAB hBC hCA) ∅ ∧
    (∀ τ ∈ pantsTriangles A B C hAB hBC hCA,
      PeelsTo (↑(A.edges ∪ B.edges ∪ C.edges)) ((pantsTriangles A B C hAB hBC hCA).erase τ) ∅) ∧
    (∀ τ ∈ pantsTriangles A B C hAB hBC hCA, ∀ v ∈ τ,
      τ.erase v ∈ A.edges ∪ B.edges ∪ C.edges ∨
        ∃ τ' ∈ pantsTriangles A B C hAB hBC hCA, τ' ≠ τ ∧ τ.erase v ⊂ τ') ∧
    (∀ e : Finset ℕ, e.card = 2 →
      (e ∈ A.edges ∪ B.edges ∪ C.edges →
        ((pantsTriangles A B C hAB hBC hCA).filter (e ⊆ ·)).card = 1) ∧
      (e ∉ A.edges ∪ B.edges ∪ C.edges →
        ((pantsTriangles A B C hAB hBC hCA).filter (e ⊆ ·)).card ≤ 2) ∧
      (¬ e ⊆ A.verts ∪ B.verts ∪ C.verts →
        (pantsTriangles A B C hAB hBC hCA).filter (e ⊆ ·) = ∅)) := by
  let emb := pantsEmb A B C hAB hBC hCA
  have hnd : (pantsL0.map triFinset).Nodup :=
    nodupTris_iff.mp (Bool.and_eq_true _ _ |>.mp pantsL0_valid).1
  have hA : mapTriSet emb (edgesFinset pantsAL0) = A.edges :=
    mapTriSet_edges3 emb 0 1 2 A rfl rfl rfl
  have hB : mapTriSet emb (edgesFinset pantsBL0) = B.edges :=
    mapTriSet_edges3 emb 3 4 5 B rfl rfl rfl
  have hC : mapTriSet emb (edgesFinset pantsCL0) = C.edges :=
    mapTriSet_edges3 emb 6 7 8 C rfl rfl rfl
  have hBC_eq : mapTriSet emb (edgesFinset (pantsBL0 ++ pantsCL0)) = B.edges ∪ C.edges := by
    rw [edgesFinset_append, mapTriSet_union, hB, hC]
  have hAC_eq : mapTriSet emb (edgesFinset (pantsAL0 ++ pantsCL0)) = A.edges ∪ C.edges := by
    rw [edgesFinset_append, mapTriSet_union, hA, hC]
  have hAB_eq : mapTriSet emb (edgesFinset (pantsAL0 ++ pantsBL0)) = A.edges ∪ B.edges := by
    rw [edgesFinset_append, mapTriSet_union, hA, hB]
  have hABC_eq :
      mapTriSet emb (edgesFinset (pantsAL0 ++ pantsBL0 ++ pantsCL0)) =
        A.edges ∪ B.edges ∪ C.edges := by
    rw [edgesFinset_append, edgesFinset_append, mapTriSet_union, mapTriSet_union, hA, hB, hC]
  have hrange : ∀ a : Fin 9, emb a ∈ A.verts ∪ B.verts ∪ C.verts := fun a => by
    have hm : emb a ∈ (A.toList ++ B.toList ++ C.toList).toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    simpa only [List.toFinset_append, A.toList_toFinset, B.toList_toFinset,
      C.toList_toFinset] using hm
  have hcr := mapTriSet_card_and_range emb (validTris_card_three pantsL0_valid) hrange
  refine ⟨hcr.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pantsTriangles, ← hBC_eq]
    exact (peelsTo_of_canPeelList _ 11 hnd pantsL0_peel_from_A).map_emb emb
  · rw [pantsTriangles, ← hAC_eq]
    exact (peelsTo_of_canPeelList _ 11 hnd pantsL0_peel_from_B).map_emb emb
  · rw [pantsTriangles, ← hAB_eq]
    exact (peelsTo_of_canPeelList _ 11 hnd pantsL0_peel_from_C).map_emb emb
  · intro τ hτ
    rw [pantsTriangles] at hτ ⊢
    obtain ⟨τ₀, hτ₀, rfl⟩ := (mem_mapTriSet emb).mp hτ
    rw [← mapTriSet_erase, ← hABC_eq]
    exact (peelsTo_erase_of_canPeelEraseList hnd pantsL0_peel_erase τ₀ hτ₀).map_emb emb
  · rw [pantsTriangles, ← hABC_eq]
    exact twoCore_of_isTwoCoreList pantsL0_valid pantsL0_twoCore emb
  · intro e he2
    refine ⟨?_, ?_, hcr.2 e⟩
    · intro heB
      rw [← hABC_eq, mem_mapTriSet] at heB
      obtain ⟨e₀, he₀, rfl⟩ := heB
      have he₀2 : e₀.card = 2 := by rw [← card_mapFace emb]; exact he2
      rw [pantsTriangles, filter_mapTriSet_card_exact]
      exact (deg_of_degCheckList hnd pantsL0_deg e₀ he₀2).1 he₀
    · intro he_notB
      rw [← hABC_eq] at he_notB
      rw [pantsTriangles]
      exact filter_mapTriSet_card_le emb (trisFinset pantsL0)
        (edgesFinset (pantsAL0 ++ pantsBL0 ++ pantsCL0))
        (fun e₀ he₀2 hnot => (deg_of_degCheckList hnd pantsL0_deg e₀ he₀2).2 hnot) he2 he_notB

/-! #### 4. Genus-1 lock handle (`Fin 12` template: `A = 0..2`, `B = 3..5`, `P = 6..8`, `M =
  9..11`) -/

private def handleL0 : List (Fin 12 × Fin 12 × Fin 12) :=
  [(0, 1, 6), (0, 2, 9), (0, 6, 8), (0, 8, 10), (0, 9, 10), (1, 2, 11), (1, 6, 7),
   (1, 7, 10), (1, 10, 11), (2, 9, 11), (3, 4, 6), (3, 5, 10), (3, 6, 8), (3, 8, 11),
   (3, 10, 11), (4, 5, 9), (4, 6, 7), (4, 7, 11), (4, 9, 11), (5, 9, 10),
   (7, 8, 10), (7, 8, 11)]

private def handleAL0 : List (Fin 12 × Fin 12) := [(0, 1), (1, 2), (2, 0)]
private def handleBL0 : List (Fin 12 × Fin 12) := [(3, 4), (4, 5), (5, 3)]
private def handlePL0 : List (Fin 12 × Fin 12) := [(6, 7), (7, 8), (8, 6)]

private theorem handleL0_valid : validTris handleL0 = true := by decide
private theorem handleL0_peel_from_A :
    canPeelList (handleBL0 ++ handlePL0) 22 handleL0 = true := by decide
private theorem handleL0_peel_from_B :
    canPeelList (handleAL0 ++ handlePL0) 22 handleL0 = true := by decide
private theorem handleL0_peel_erase :
    canPeelEraseList (handleAL0 ++ handleBL0 ++ handlePL0) 22 handleL0 = true := by decide
private theorem handleL0_twoCore :
    isTwoCoreList (handleAL0 ++ handleBL0) handleL0 = true := by decide
private theorem handleL0_deg :
    degCheckList (handleAL0 ++ handleBL0) 2 handleL0 = true := by decide
private theorem handleL0_pinchDeg :
    pinchDegCheckList handlePL0 handleL0 = true := by decide

private def handleEmb (A B P M : Circle3)
    (hAB : Disjoint A.verts B.verts) (hAP : Disjoint A.verts P.verts)
    (hAM : Disjoint A.verts M.verts) (hBP : Disjoint B.verts P.verts)
    (hBM : Disjoint B.verts M.verts) (hPM : Disjoint P.verts M.verts) : Fin 12 ↪ ℕ :=
  listEmb (A.toList ++ B.toList ++ P.toList ++ M.toList) rfl
    (nodup_append_of_disjoint
      (nodup_append_of_disjoint
        (nodup_append_of_disjoint A.toList_nodup B.toList_nodup
          (by rwa [A.toList_toFinset, B.toList_toFinset]))
        P.toList_nodup
        (by
          rw [List.toFinset_append, A.toList_toFinset, B.toList_toFinset, P.toList_toFinset]
          exact Finset.disjoint_union_left.mpr ⟨hAP, hBP⟩))
      M.toList_nodup
      (by
        rw [List.toFinset_append, List.toFinset_append, A.toList_toFinset, B.toList_toFinset,
          P.toList_toFinset, M.toList_toFinset]
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hAM, hBM⟩, hPM⟩))

/-- 22-triangle orientable genus-1 lock handle connecting boundary 3-cycles `A` and `B`, with
interior meridian pinch 3-cycle `P` and internal auxiliary 3-cycle `M`. -/
def handleTriangles (A B P M : Circle3)
    (hAB : Disjoint A.verts B.verts) (hAP : Disjoint A.verts P.verts)
    (hAM : Disjoint A.verts M.verts) (hBP : Disjoint B.verts P.verts)
    (hBM : Disjoint B.verts M.verts) (hPM : Disjoint P.verts M.verts) : Finset (Finset ℕ) :=
  mapTriSet (handleEmb A B P M hAB hAP hAM hBP hBM hPM) (trisFinset handleL0)

theorem handleTriangles_props (A B P M : Circle3)
    (hAB : Disjoint A.verts B.verts) (hAP : Disjoint A.verts P.verts)
    (hAM : Disjoint A.verts M.verts) (hBP : Disjoint B.verts P.verts)
    (hBM : Disjoint B.verts M.verts) (hPM : Disjoint P.verts M.verts) :
    let H := handleTriangles A B P M hAB hAP hAM hBP hBM hPM
    (∀ τ ∈ H, τ.card = 3 ∧ τ ⊆ A.verts ∪ B.verts ∪ P.verts ∪ M.verts) ∧
    PeelsTo (↑(B.edges ∪ P.edges)) H ∅ ∧
    PeelsTo (↑(A.edges ∪ P.edges)) H ∅ ∧
    (∀ τ ∈ H, PeelsTo (↑(A.edges ∪ B.edges ∪ P.edges)) (H.erase τ) ∅) ∧
    (∀ τ ∈ H, ∀ v ∈ τ,
      τ.erase v ∈ A.edges ∪ B.edges ∨ ∃ τ' ∈ H, τ' ≠ τ ∧ τ.erase v ⊂ τ') ∧
    (∀ e : Finset ℕ, e.card = 2 →
      (e ∈ A.edges ∪ B.edges → (H.filter (e ⊆ ·)).card = 1) ∧
      (e ∈ P.edges → (H.filter (e ⊆ ·)).card = 2) ∧
      (e ∉ A.edges ∪ B.edges → (H.filter (e ⊆ ·)).card ≤ 2) ∧
      (¬ e ⊆ A.verts ∪ B.verts ∪ P.verts ∪ M.verts → H.filter (e ⊆ ·) = ∅)) := by
  let emb := handleEmb A B P M hAB hAP hAM hBP hBM hPM
  have hnd : (handleL0.map triFinset).Nodup :=
    nodupTris_iff.mp (Bool.and_eq_true _ _ |>.mp handleL0_valid).1
  have hA : mapTriSet emb (edgesFinset handleAL0) = A.edges :=
    mapTriSet_edges3 emb 0 1 2 A rfl rfl rfl
  have hB : mapTriSet emb (edgesFinset handleBL0) = B.edges :=
    mapTriSet_edges3 emb 3 4 5 B rfl rfl rfl
  have hP : mapTriSet emb (edgesFinset handlePL0) = P.edges :=
    mapTriSet_edges3 emb 6 7 8 P rfl rfl rfl
  have hBP_eq : mapTriSet emb (edgesFinset (handleBL0 ++ handlePL0)) = B.edges ∪ P.edges := by
    rw [edgesFinset_append, mapTriSet_union, hB, hP]
  have hAP_eq : mapTriSet emb (edgesFinset (handleAL0 ++ handlePL0)) = A.edges ∪ P.edges := by
    rw [edgesFinset_append, mapTriSet_union, hA, hP]
  have hAB_eq : mapTriSet emb (edgesFinset (handleAL0 ++ handleBL0)) = A.edges ∪ B.edges := by
    rw [edgesFinset_append, mapTriSet_union, hA, hB]
  have hABP_eq : mapTriSet emb (edgesFinset (handleAL0 ++ handleBL0 ++ handlePL0)) =
      A.edges ∪ B.edges ∪ P.edges := by
    rw [edgesFinset_append, edgesFinset_append, mapTriSet_union, mapTriSet_union, hA, hB, hP]
  have hrange : ∀ a : Fin 12, emb a ∈ A.verts ∪ B.verts ∪ P.verts ∪ M.verts := fun a => by
    have hm : emb a ∈ (A.toList ++ B.toList ++ P.toList ++ M.toList).toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    simpa only [List.toFinset_append, A.toList_toFinset, B.toList_toFinset, P.toList_toFinset,
      M.toList_toFinset] using hm
  have hcr := mapTriSet_card_and_range emb (validTris_card_three handleL0_valid) hrange
  refine ⟨hcr.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [handleTriangles, ← hBP_eq]
    exact (peelsTo_of_canPeelList _ 22 hnd handleL0_peel_from_A).map_emb emb
  · rw [handleTriangles, ← hAP_eq]
    exact (peelsTo_of_canPeelList _ 22 hnd handleL0_peel_from_B).map_emb emb
  · intro τ hτ
    rw [handleTriangles] at hτ ⊢
    obtain ⟨τ₀, hτ₀, rfl⟩ := (mem_mapTriSet emb).mp hτ
    rw [← mapTriSet_erase, ← hABP_eq]
    exact (peelsTo_erase_of_canPeelEraseList hnd handleL0_peel_erase τ₀ hτ₀).map_emb emb
  · rw [handleTriangles, ← hAB_eq]
    exact twoCore_of_isTwoCoreList handleL0_valid handleL0_twoCore emb
  · intro e he2
    refine ⟨fun heB => ?_, fun heP => ?_, fun he_notB => ?_, hcr.2 e⟩
    · rw [← hAB_eq, mem_mapTriSet] at heB; obtain ⟨e₀, he₀, rfl⟩ := heB
      have he₀2 : e₀.card = 2 := by rw [← card_mapFace emb]; exact he2
      rw [handleTriangles, filter_mapTriSet_card_exact]
      exact (deg_of_degCheckList hnd handleL0_deg e₀ he₀2).1 he₀
    · rw [← hP, mem_mapTriSet] at heP; obtain ⟨e₀, he₀, rfl⟩ := heP
      rw [handleTriangles, filter_mapTriSet_card_exact]
      exact pinchDeg_of_pinchDegCheckList hnd handleL0_pinchDeg e₀ he₀
    · rw [← hAB_eq] at he_notB; rw [handleTriangles]
      exact filter_mapTriSet_card_le emb (trisFinset handleL0)
        (edgesFinset (handleAL0 ++ handleBL0))
        (fun e₀ he₀2 hnot => (deg_of_degCheckList hnd handleL0_deg e₀ he₀2).2 hnot) he2 he_notB

private theorem verts_mem_iff_list3 {m : ℕ} (emb : Fin m ↪ ℕ) (i₀ i₁ i₂ : Fin m) (C : Circle3)
    (h0 : emb i₀ = C.v0) (h1 : emb i₁ = C.v1) (h2 : emb i₂ = C.v2) (x : ℕ) :
    x ∈ C.verts ↔ ∃ a ∈ ([i₀, i₁, i₂] : List (Fin m)), emb a = x := by
  simp only [Circle3.verts, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨by rintro (rfl | rfl | rfl)
            · exact ⟨i₀, Or.inl rfl, h0⟩
            · exact ⟨i₁, Or.inr (Or.inl rfl), h1⟩
            · exact ⟨i₂, Or.inr (Or.inr rfl), h2⟩,
    by rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> [exact Or.inl h0; exact Or.inr (Or.inl h1);
        exact Or.inr (Or.inr h2)]⟩

theorem capTriangles_not_subset (apex : ℕ) (U : Circle3) (hapex : apex ∉ U.verts) :
    ∀ τ ∈ capTriangles apex U hapex, ¬ τ ⊆ U.verts :=
  not_subset_of_noSubsetList (vs := [1, 2, 3]) (by decide) (capEmb apex U hapex)
    (verts_mem_iff_list3 _ 1 2 3 U rfl rfl rfl)

theorem prismTriangles_not_subset (U V : Circle3) (hdisj : Disjoint U.verts V.verts) :
    ∀ τ ∈ prismTriangles U V hdisj, ¬ τ ⊆ U.verts ∧ ¬ τ ⊆ V.verts := fun τ hτ =>
  ⟨not_subset_of_noSubsetList (vs := [0, 1, 2]) (by decide) (prismEmb U V hdisj)
      (verts_mem_iff_list3 _ 0 1 2 U rfl rfl rfl) τ hτ,
   not_subset_of_noSubsetList (vs := [3, 4, 5]) (by decide) (prismEmb U V hdisj)
      (verts_mem_iff_list3 _ 3 4 5 V rfl rfl rfl) τ hτ⟩

theorem pantsTriangles_not_subset (A B C : Circle3) (hAB : Disjoint A.verts B.verts)
    (hBC : Disjoint B.verts C.verts) (hCA : Disjoint C.verts A.verts) :
    ∀ τ ∈ pantsTriangles A B C hAB hBC hCA,
      ¬ τ ⊆ A.verts ∧ ¬ τ ⊆ B.verts ∧ ¬ τ ⊆ C.verts := fun τ hτ =>
  ⟨not_subset_of_noSubsetList (vs := [0, 1, 2]) (by decide) (pantsEmb A B C hAB hBC hCA)
      (verts_mem_iff_list3 _ 0 1 2 A rfl rfl rfl) τ hτ,
   not_subset_of_noSubsetList (vs := [3, 4, 5]) (by decide) (pantsEmb A B C hAB hBC hCA)
      (verts_mem_iff_list3 _ 3 4 5 B rfl rfl rfl) τ hτ,
   not_subset_of_noSubsetList (vs := [6, 7, 8]) (by decide) (pantsEmb A B C hAB hBC hCA)
      (verts_mem_iff_list3 _ 6 7 8 C rfl rfl rfl) τ hτ⟩

theorem handleTriangles_not_subset (A B P M : Circle3)
    (hAB : Disjoint A.verts B.verts) (hAP : Disjoint A.verts P.verts)
    (hAM : Disjoint A.verts M.verts) (hBP : Disjoint B.verts P.verts)
    (hBM : Disjoint B.verts M.verts) (hPM : Disjoint P.verts M.verts) :
    ∀ τ ∈ handleTriangles A B P M hAB hAP hAM hBP hBM hPM,
      ¬ τ ⊆ A.verts ∧ ¬ τ ⊆ B.verts ∧ ¬ τ ⊆ P.verts ∧ ¬ τ ⊆ M.verts := fun τ hτ =>
  let emb := handleEmb A B P M hAB hAP hAM hBP hBM hPM
  ⟨not_subset_of_noSubsetList (vs := [0, 1, 2]) (by decide) emb
      (verts_mem_iff_list3 _ 0 1 2 A rfl rfl rfl) τ hτ,
   not_subset_of_noSubsetList (vs := [3, 4, 5]) (by decide) emb
      (verts_mem_iff_list3 _ 3 4 5 B rfl rfl rfl) τ hτ,
   not_subset_of_noSubsetList (vs := [6, 7, 8]) (by decide) emb
      (verts_mem_iff_list3 _ 6 7 8 P rfl rfl rfl) τ hτ,
   not_subset_of_noSubsetList (vs := [9, 10, 11]) (by decide) emb
      (verts_mem_iff_list3 _ 9 10 11 M rfl rfl rfl) τ hτ⟩

theorem capTriangles_eq (apex : ℕ) (U : Circle3) (hapex : apex ∉ U.verts) :
    capTriangles apex U hapex =
      ([({apex, U.v0, U.v1} : Finset ℕ), {apex, U.v1, U.v2}, {apex, U.v2, U.v0}]).toFinset := by
  rw [capTriangles, mapTriSet_trisFinset]; rfl

theorem prismTriangles_eq (U V : Circle3) (hdisj : Disjoint U.verts V.verts) :
    prismTriangles U V hdisj =
      ([({U.v0, U.v1, V.v1} : Finset ℕ), {U.v0, V.v0, V.v1}, {U.v1, U.v2, V.v2},
        {U.v1, V.v1, V.v2}, {U.v2, U.v0, V.v0}, {U.v2, V.v2, V.v0}]).toFinset := by
  rw [prismTriangles, mapTriSet_trisFinset]; rfl

theorem handleTriangles_eq (A B P M : Circle3)
    (hAB : Disjoint A.verts B.verts) (hAP : Disjoint A.verts P.verts)
    (hAM : Disjoint A.verts M.verts) (hBP : Disjoint B.verts P.verts)
    (hBM : Disjoint B.verts M.verts) (hPM : Disjoint P.verts M.verts) :
    handleTriangles A B P M hAB hAP hAM hBP hBM hPM =
      ([({A.v0, A.v1, P.v0} : Finset ℕ), {A.v0, A.v2, M.v0}, {A.v0, P.v0, P.v2},
        {A.v0, P.v2, M.v1}, {A.v0, M.v0, M.v1}, {A.v1, A.v2, M.v2}, {A.v1, P.v0, P.v1},
        {A.v1, P.v1, M.v1}, {A.v1, M.v1, M.v2}, {A.v2, M.v0, M.v2}, {B.v0, B.v1, P.v0},
        {B.v0, B.v2, M.v1}, {B.v0, P.v0, P.v2}, {B.v0, P.v2, M.v2}, {B.v0, M.v1, M.v2},
        {B.v1, B.v2, M.v0}, {B.v1, P.v0, P.v1}, {B.v1, P.v1, M.v2}, {B.v1, M.v0, M.v2},
        {B.v2, M.v0, M.v1}, {P.v1, P.v2, M.v1}, {P.v1, P.v2, M.v2}]).toFinset := by
  rw [handleTriangles, mapTriSet_trisFinset]; rfl

end SurfaceGadgets

end Papers.arxiv_2603_05406
