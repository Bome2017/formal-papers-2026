module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.VietorisCloseds

/-!
# Extended Vietoris Hyperspace $\mathrm{Cld}^*(X)$

This module constructs the extended Vietoris hyperspace $\mathrm{Cld}^*(X) = \mathrm{Cld}(X)
\oplus \{\emptyset\}$ (`OptVietorisCloseds X`), representing all closed subsets of $X$ (possibly
empty) with $\emptyset$ isolated and clopen, together with its `SetLike`, `ofIsClosed`, continuous
binary union, hit/miss open families `upperOpen` / `lowerOpen`, and hit/miss continuity criterion.

## Main declarations

- `Papers.arxiv_2608_13086.OptVietorisCloseds`: extended hyperspace
  $\mathrm{Cld}^*(X) = \mathrm{Cld}(X) \oplus \{\emptyset\}$.
- `Papers.arxiv_2608_13086.OptVietorisCloseds.empty`, `ofCloseds`, `ofIsClosed`, `union`,
  `homeomorphSum`, `continuous_iff_upper_lower`, `continuous_union`: API for $\mathrm{Cld}^*(X)$.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - §2 (L224–248): `OptVietorisCloseds`, hit/miss continuity, and `continuous_union`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-- The extended hyperspace $\mathrm{Cld}^*(X) = \mathrm{Cld}(X) \oplus \{\emptyset\}$,
representing all closed subsets of $X$ (possibly empty) with $\emptyset$ as an isolated clopen
point. -/
structure OptVietorisCloseds (X : Type*) [TopologicalSpace X] where
  /-- Underlying optional nonempty closed subset (`none` represents $\emptyset$). -/
  toOption : Option (VietorisCloseds X)

namespace OptVietorisCloseds

section Core

variable {X : Type*} [TopologicalSpace X]

/-- Empty closed set $\emptyset$ in $\mathrm{Cld}^*(X)$. -/
@[expose] def empty : OptVietorisCloseds X := ⟨none⟩

/-- Embedding of `VietorisCloseds X` into $\mathrm{Cld}^*(X)$. -/
@[expose] def ofCloseds (A : VietorisCloseds X) : OptVietorisCloseds X := ⟨some A⟩

/-- Definitional unfolding of `OptVietorisCloseds.empty`. -/
theorem empty_def : (empty : OptVietorisCloseds X) = ⟨none⟩ := by
  rfl

/-- Definitional unfolding of `OptVietorisCloseds.ofCloseds`. -/
theorem ofCloseds_def (A : VietorisCloseds X) : ofCloseds A = ⟨some A⟩ := by
  rfl

/-- Equivalence between `OptVietorisCloseds X` and `VietorisCloseds X ⊕ Unit`. -/
@[expose] def equivSum : OptVietorisCloseds X ≃ VietorisCloseds X ⊕ Unit where
  toFun B := match B.toOption with
    | some A => Sum.inl A
    | none => Sum.inr ()
  invFun s := match s with
    | Sum.inl A => ofCloseds A
    | Sum.inr () => empty
  left_inv B := by rcases B with ⟨_ | _⟩ <;> rfl
  right_inv s := by rcases s with _ | ⟨⟩ <;> rfl

@[simp]
theorem equivSum_empty : equivSum (empty : OptVietorisCloseds X) = Sum.inr () := by
  rfl

@[simp]
theorem equivSum_ofCloseds (A : VietorisCloseds X) :
    equivSum (ofCloseds A) = Sum.inl A := by
  rfl

@[simp]
theorem equivSum_symm_inl (A : VietorisCloseds X) :
    equivSum.symm (Sum.inl A) = ofCloseds A := by
  rfl

@[simp]
theorem equivSum_symm_inr :
    equivSum.symm (Sum.inr ()) = (empty : OptVietorisCloseds X) := by
  rfl

instance instTopologicalSpace : TopologicalSpace (OptVietorisCloseds X) :=
  TopologicalSpace.induced equivSum inferInstance

/-- Homeomorphism between `OptVietorisCloseds X` and the topological disjoint sum
`VietorisCloseds X ⊕ Unit`. -/
def homeomorphSum : OptVietorisCloseds X ≃ₜ VietorisCloseds X ⊕ Unit where
  toEquiv := equivSum
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    rw [continuous_induced_rng]
    exact continuous_congr (fun s ↦ by rcases s with _ | ⟨⟩ <;> rfl) |>.mpr continuous_id

instance instSetLike : SetLike (OptVietorisCloseds X) X where
  coe B := match B.toOption with
    | none => ∅
    | some A => (A : Set X)
  coe_injective := by
    rintro ⟨_ | A⟩ ⟨_ | B⟩ h
    · rfl
    · exfalso; exact B.coe_ne_empty h.symm
    · exfalso; exact A.coe_ne_empty h
    · congr 2
      exact @SetLike.coe_injective (VietorisCloseds X) X _ A B h

/-- Extensionality for `OptVietorisCloseds X`. -/
@[ext]
theorem ext {A B : OptVietorisCloseds X} (h : (A : Set X) = B) : A = B :=
  SetLike.coe_injective h

@[simp]
theorem coe_empty : ((empty : OptVietorisCloseds X) : Set X) = ∅ := by
  rfl

@[simp]
theorem coe_ofCloseds (A : VietorisCloseds X) : (ofCloseds A : Set X) = A := by
  rfl

@[simp]
theorem mem_empty (x : X) : x ∉ (empty : OptVietorisCloseds X) :=
  Set.notMem_empty x

@[simp]
theorem mem_ofCloseds {A : VietorisCloseds X} {x : X} : x ∈ ofCloseds A ↔ x ∈ A := by
  rfl

/-- Every element of `OptVietorisCloseds X` is closed in $X$. -/
theorem isClosed (B : OptVietorisCloseds X) : IsClosed (B : Set X) := by
  rcases B with ⟨_ | A⟩
  · exact isClosed_empty
  · exact A.isClosed

/-- Characterization of `B = empty`. -/
theorem eq_empty_iff {B : OptVietorisCloseds X} : B = empty ↔ (B : Set X) = ∅ := by
  rw [← SetLike.coe_set_eq, coe_empty]

/-- Characterization of `B ≠ empty`. -/
theorem ne_empty_iff {B : OptVietorisCloseds X} : B ≠ empty ↔ (B : Set X).Nonempty := by
  rw [ne_eq, eq_empty_iff, Set.nonempty_iff_ne_empty]

/-- Lift a closed subset `s : Set X` to `OptVietorisCloseds X`. -/
noncomputable def ofIsClosed {s : Set X} (hs : IsClosed s) : OptVietorisCloseds X := by
  classical
  exact if hne : s.Nonempty then
    ofCloseds (VietorisCloseds.ofNonemptyCloseds ⟨⟨s, hs⟩, hne⟩)
  else empty

@[simp]
theorem coe_ofIsClosed {s : Set X} (hs : IsClosed s) : (ofIsClosed hs : Set X) = s := by
  classical
  by_cases hne : s.Nonempty
  · simp [ofIsClosed, hne]
  · simp only [ofIsClosed, hne, ↓reduceDIte, coe_empty]
    exact (Set.not_nonempty_iff_eq_empty.mp hne).symm

/-- Binary union on `OptVietorisCloseds X`. -/
noncomputable def union (A B : OptVietorisCloseds X) : OptVietorisCloseds X :=
  ofIsClosed (A.isClosed.union B.isClosed)

@[simp]
theorem coe_union (A B : OptVietorisCloseds X) :
    (union A B : Set X) = (A : Set X) ∪ B :=
  coe_ofIsClosed _

/-- Upper Vietoris subset $V^+ = \{B \in \mathrm{Cld}^*(X) \mid B \subseteq V\}$. -/
def upperOpen (V : Set X) : Set (OptVietorisCloseds X) :=
  {B | (B : Set X) ⊆ V}

/-- Definitional unfolding of `OptVietorisCloseds.upperOpen`. -/
theorem upperOpen_def (V : Set X) :
    upperOpen V = {B : OptVietorisCloseds X | (B : Set X) ⊆ V} := by
  rfl

@[simp]
theorem mem_upperOpen_iff {V : Set X} {B : OptVietorisCloseds X} :
    B ∈ upperOpen V ↔ (B : Set X) ⊆ V :=
  Iff.rfl

/-- Lower Vietoris subset $V^- = \{B \in \mathrm{Cld}^*(X) \mid B \cap V \neq \emptyset\}$. -/
def lowerOpen (V : Set X) : Set (OptVietorisCloseds X) :=
  {B | ((B : Set X) ∩ V).Nonempty}

/-- Definitional unfolding of `OptVietorisCloseds.lowerOpen`. -/
theorem lowerOpen_def (V : Set X) :
    lowerOpen V = {B : OptVietorisCloseds X | ((B : Set X) ∩ V).Nonempty} := by
  rfl

@[simp]
theorem mem_lowerOpen_iff {V : Set X} {B : OptVietorisCloseds X} :
    B ∈ lowerOpen V ↔ ((B : Set X) ∩ V).Nonempty :=
  Iff.rfl

/-- `upperOpen V` is open in `OptVietorisCloseds X` when `V` is open. -/
theorem isOpen_upperOpen {V : Set X} (hV : IsOpen V) : IsOpen (upperOpen V) := by
  rw [← homeomorphSum.symm.isOpen_preimage, isOpen_sum_iff]
  refine ⟨?_, ?_⟩
  · have hpre : Sum.inl ⁻¹' (homeomorphSum.symm ⁻¹' upperOpen V) =
        NonemptyCloseds.VietorisSubspace.upperOpen V := by
      ext A
      simp [homeomorphSum, NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff]
    rw [hpre]
    exact NonemptyCloseds.VietorisSubspace.isOpen_upperOpen hV
  · have hpre : Sum.inr ⁻¹' (homeomorphSum.symm ⁻¹' upperOpen V) = Set.univ := by
      ext u
      rcases u with ⟨⟩
      simp [homeomorphSum]
    rw [hpre]
    exact isOpen_univ

/-- `lowerOpen V` is open in `OptVietorisCloseds X` when `V` is open. -/
theorem isOpen_lowerOpen {V : Set X} (hV : IsOpen V) : IsOpen (lowerOpen V) := by
  rw [← homeomorphSum.symm.isOpen_preimage, isOpen_sum_iff]
  refine ⟨?_, ?_⟩
  · have hpre : Sum.inl ⁻¹' (homeomorphSum.symm ⁻¹' lowerOpen V) =
        NonemptyCloseds.VietorisSubspace.lowerOpen V := by
      ext A
      simp [homeomorphSum, NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff]
    rw [hpre]
    exact NonemptyCloseds.VietorisSubspace.isOpen_lowerOpen hV
  · have hpre : Sum.inr ⁻¹' (homeomorphSum.symm ⁻¹' lowerOpen V) = ∅ := by
      ext u
      rcases u with ⟨⟩
      simp [homeomorphSum]
    rw [hpre]
    exact isOpen_empty

/-- The singleton `{empty}` is open in `OptVietorisCloseds X`. -/
theorem isOpen_singleton_empty : IsOpen ({empty} : Set (OptVietorisCloseds X)) := by
  have heq : ({empty} : Set (OptVietorisCloseds X)) = upperOpen ∅ := by
    ext B; simp [eq_empty_iff]
  rw [heq]
  exact isOpen_upperOpen isOpen_empty

/-- The complement of `{empty}` is open in `OptVietorisCloseds X`. -/
theorem isOpen_compl_singleton_empty :
    IsOpen (({empty} : Set (OptVietorisCloseds X))ᶜ) := by
  have heq : ({empty} : Set (OptVietorisCloseds X))ᶜ = lowerOpen Set.univ := by
    ext B; simp [ne_empty_iff]
  rw [heq]
  exact isOpen_lowerOpen isOpen_univ

/-- `OptVietorisCloseds.ofCloseds` is an open embedding. -/
theorem isOpenEmbedding_ofCloseds :
    Topology.IsOpenEmbedding (ofCloseds : VietorisCloseds X → OptVietorisCloseds X) := by
  have hcomp : (ofCloseds : VietorisCloseds X → OptVietorisCloseds X) =
      homeomorphSum.symm ∘ Sum.inl := by
    ext A; rfl
  rw [hcomp]
  exact homeomorphSum.symm.isOpenEmbedding.comp Topology.IsOpenEmbedding.inl

/-- `OptVietorisCloseds.ofCloseds` is continuous. -/
theorem continuous_ofCloseds :
    Continuous (ofCloseds : VietorisCloseds X → OptVietorisCloseds X) :=
  isOpenEmbedding_ofCloseds.continuous

/-- `OptVietorisCloseds.ofCloseds` is a closed embedding. -/
theorem isClosedEmbedding_ofCloseds :
    Topology.IsClosedEmbedding (ofCloseds : VietorisCloseds X → OptVietorisCloseds X) := by
  have hcomp : (ofCloseds : VietorisCloseds X → OptVietorisCloseds X) =
      homeomorphSum.symm ∘ Sum.inl := by
    ext A; rfl
  rw [hcomp]
  exact homeomorphSum.symm.isClosedEmbedding.comp Topology.IsClosedEmbedding.inl

/-- Continuity criterion into `OptVietorisCloseds X` via hit and miss preimages. -/
theorem continuous_iff_upper_lower {Z : Type*} [TopologicalSpace Z]
    {g : Z → OptVietorisCloseds X} :
    Continuous g ↔
      ∀ V : Set X, IsOpen V → IsOpen (g ⁻¹' upperOpen V) ∧ IsOpen (g ⁻¹' lowerOpen V) := by
  constructor
  · intro hg V hV
    exact ⟨(isOpen_upperOpen hV).preimage hg, (isOpen_lowerOpen hV).preimage hg⟩
  · intro hpre
    classical
    rw [continuous_def]
    intro W hW
    let W₁ : Set (VietorisCloseds X) := ofCloseds ⁻¹' W
    have hW₁ : IsOpen W₁ := hW.preimage continuous_ofCloseds
    have hW_eq : W = (ofCloseds '' W₁) ∪ (if empty ∈ W then {empty} else ∅) := by
      ext B
      rcases B with ⟨_ | A⟩
      · change (empty : OptVietorisCloseds X) ∈ W ↔ _
        simp only [Set.mem_union, Set.mem_image, W₁, Set.mem_preimage]
        constructor
        · intro hem
          right
          have hmem : (empty : OptVietorisCloseds X) ∈
              if empty ∈ W then {empty} else (∅ : Set (OptVietorisCloseds X)) := by
            simp [hem]
          simpa [empty_def] using hmem
        · rintro (⟨C, -, hC⟩ | hright)
          · have hC' : ofCloseds C = empty := hC
            rw [ofCloseds_def, empty_def] at hC'
            cases hC'
          · by_cases hem : empty ∈ W
            · exact hem
            · simp [hem] at hright
      · change ofCloseds A ∈ W ↔ _
        simp only [Set.mem_union, Set.mem_image, W₁, Set.mem_preimage]
        constructor
        · intro hA
          exact Or.inl ⟨A, hA, rfl⟩
        · rintro (⟨C, hC, hCA⟩ | hright)
          · have hCA' : C = A := Option.some.inj (OptVietorisCloseds.mk.inj hCA)
            rwa [← hCA']
          · by_cases hem : empty ∈ W
            · simp only [hem, ↓reduceIte, Set.mem_singleton_iff] at hright
              rw [empty_def] at hright
              cases hright
            · simp [hem] at hright
    rw [hW_eq, preimage_union]
    refine IsOpen.union ?_ ?_
    · rw [isOpen_iff_forall_mem_open]
      intro z hz
      obtain ⟨A, hAW₁, hgz⟩ := hz
      obtain ⟨k, U₀, U, hU₀, hU, hAU, hUW₁⟩ :=
        NonemptyCloseds.VietorisSubspace.mem_nhds_iff.mp (hW₁.mem_nhds hAW₁)
      let S : Set Z :=
        (g ⁻¹' lowerOpen Set.univ) ∩ (g ⁻¹' upperOpen U₀) ∩ ⋂ i, g ⁻¹' lowerOpen (U i)
      refine ⟨S, fun z' hz' ↦ ?_, ?_, ?_⟩
      · obtain ⟨⟨hz'ne, hz'u⟩, hz'l⟩ := hz'
        rw [mem_preimage, mem_lowerOpen_iff, Set.inter_univ, ← ne_empty_iff] at hz'ne
        rcases hopt : g z' with ⟨_ | A'⟩
        · exact absurd (by rw [empty_def]; exact hopt) hz'ne
        · refine ⟨A', hUW₁ ?_, hopt.symm⟩
          rw [NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff]
          refine ⟨?_, fun i ↦ ?_⟩
          · have hz'u' := hz'u
            rw [mem_preimage, hopt, ← ofCloseds_def, mem_upperOpen_iff, coe_ofCloseds] at hz'u'
            exact hz'u'
          · have hz'li := Set.mem_iInter.mp hz'l i
            rw [mem_preimage, hopt, ← ofCloseds_def, mem_lowerOpen_iff, coe_ofCloseds] at hz'li
            exact hz'li
      · exact ((hpre Set.univ isOpen_univ).2.inter (hpre U₀ hU₀).1).inter
          (isOpen_iInter_of_finite fun i ↦ (hpre (U i) (hU i)).2)
      · rw [NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff] at hAU
        refine ⟨⟨?_, ?_⟩, Set.mem_iInter.mpr fun i ↦ ?_⟩
        · rw [mem_preimage, mem_lowerOpen_iff, Set.inter_univ, ← hgz, coe_ofCloseds]
          exact A.nonempty
        · rw [mem_preimage, mem_upperOpen_iff, ← hgz, coe_ofCloseds]
          exact hAU.1
        · rw [mem_preimage, mem_lowerOpen_iff, ← hgz, coe_ofCloseds]
          exact hAU.2 i
    · by_cases hem : empty ∈ W
      · simp only [hem, ↓reduceIte]
        have heq : ({empty} : Set (OptVietorisCloseds X)) = upperOpen ∅ := by
          ext B; simp [eq_empty_iff]
        rw [heq]
        exact (hpre ∅ isOpen_empty).1
      · simp [hem, preimage_empty, isOpen_empty]

/-- Binary union on `OptVietorisCloseds X` is jointly continuous. -/
theorem continuous_union :
    Continuous (fun p : OptVietorisCloseds X × OptVietorisCloseds X ↦ p.1.union p.2) := by
  rw [continuous_iff_upper_lower]
  intro V hV
  constructor
  · have hpre : (fun p : OptVietorisCloseds X × OptVietorisCloseds X ↦ p.1.union p.2) ⁻¹'
        upperOpen V = upperOpen V ×ˢ upperOpen V := by
      ext ⟨A, B⟩
      simp [Set.union_subset_iff]
    rw [hpre]
    exact (isOpen_upperOpen hV).prod (isOpen_upperOpen hV)
  · have hpre : (fun p : OptVietorisCloseds X × OptVietorisCloseds X ↦ p.1.union p.2) ⁻¹'
        lowerOpen V = lowerOpen V ×ˢ Set.univ ∪ Set.univ ×ˢ lowerOpen V := by
      ext ⟨A, B⟩
      simp [Set.union_inter_distrib_right]
    rw [hpre]
    exact ((isOpen_lowerOpen hV).prod isOpen_univ).union
      (isOpen_univ.prod (isOpen_lowerOpen hV))

end Core

end OptVietorisCloseds

end Papers.arxiv_2608_13086
