module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Burrieza, "Definability of
   Functional Properties in the Basic Modal-Temporal Language over Ordered Frames",
   arXiv:2607.01110 (v1), https://arxiv.org/abs/2607.01110. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01110.SyntaxSemantics

/-!
# Algebraic Characterisations, Functional Bisimulations, and Image-Modal Correspondence

This module formalizes Section 2.3.1 (Theorems 2.4, 2.6, 2.7, Remarks 2.5 and 2.8, and
Example 2.1) and the foundational definitions and lemmas of Section 3 (Definitions 3.1 and 3.2,
Lemma 3.3, Observation 1, and Lemma 3.4) of Alfredo Burrieza, *"Definability of Functional
Properties in the Basic Modal-Temporal Language over Ordered Frames"* (`arXiv:2607.01110v1`):

- **Section 2.3.1 (Per-Function and Class-Aggregate Characterisations)**:
  - Arrow-style image-inclusion characterisations of totality, injectivity, surjectivity,
    monotonicity, strict monotonicity, antitonicity, strict antitonicity, and constancy for a
    single partial function $f : A \rightharpoonup B$ with nonempty domain between linearly
    connected orders (`isTotalPFun_iff_subset`, `isInjectivePFun_iff_subset`,
    `isSurjectivePFun_iff_subset`, `isIncreasingPFun_iff_subset`, `isDecreasingPFun_iff_subset`,
    `isStrictlyIncreasingPFun_iff_subset`, `isStrictlyDecreasingPFun_iff_subset`,
    `isConstantPFun_iff_subset`).
  - General validity of the monotonicity, strict monotonicity, antitonicity, and strict
    antitonicity characterisations on arbitrary binary relations and across all five order types
    $\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}, \mathsf{LO}, \mathsf{sLO}$.
  - Multiflow class-aggregate characterisations of totality and surjectivity over linearly ordered
    and strictly linearly ordered functional frames (`satisfiesFuncProp_totality_iff`,
    `satisfiesFuncProp_surjectivity_iff`).
  - Counterexample functional frame $\Sigma$ with three strictly linearly ordered flows proving
    that the candidate class-aggregate arrow-style inclusion fails for injectivity
    (`exampleFalloFrame`, `exampleFalloFrame_not_injectivity_aggregate_subset`).
- **Section 3 Foundations (Definability, Bisimulations, p-Morphisms, Image-Modal Correspondence)**:
  - Bundled functional frames (`BundledFrame`) and frame-class definability predicates
    (`DefinesClass`, `SingleFormulaDefinesClass`, `IsDefinableClass`, `IsDefinableIn`,
    `SingleFormulaDefinesPropIn`, `orderFrameClass`, `orderPropFrameClass`), together with
    witness criteria and upward propagation of undefinability.
  - Functional bisimulations between functional models (`IsFunctionalBisimulation`), modal
    invariance (`IsFunctionalBisimulation.satisfies_iff`), and surjective frame p-morphisms
    (`SurjectiveFramePMorphism`) preserving validity on frames and their reflexive closures.
  - Singleton decomposition of aggregate images (`FunctionalFrame.fwImage_eq_biUnion_singleton`)
    and the unified image-modal correspondence equivalences relating $\square$, $G$, and $H$ to
    aggregate images and upper/lower segments.

## Main declarations

- `Papers.arxiv_2607_01110.isTotalPFun_iff_subset`,
  `Papers.arxiv_2607_01110.isInjectivePFun_iff_subset`,
  `Papers.arxiv_2607_01110.isSurjectivePFun_iff_subset`,
  `Papers.arxiv_2607_01110.isIncreasingPFun_iff_subset`,
  `Papers.arxiv_2607_01110.isDecreasingPFun_iff_subset`,
  `Papers.arxiv_2607_01110.isStrictlyIncreasingPFun_iff_subset`,
  `Papers.arxiv_2607_01110.isStrictlyDecreasingPFun_iff_subset`,
  `Papers.arxiv_2607_01110.isConstantPFun_iff_subset`
- `Papers.arxiv_2607_01110.FunctionalFrame.satisfiesFuncProp_totality_iff`,
  `Papers.arxiv_2607_01110.FunctionalFrame.satisfiesFuncProp_surjectivity_iff`
- `Papers.arxiv_2607_01110.exampleFalloFrame`,
  `Papers.arxiv_2607_01110.exampleFalloFrame_not_injectivity_aggregate_subset`
- `Papers.arxiv_2607_01110.BundledFrame`, `Papers.arxiv_2607_01110.DefinesClass`,
  `Papers.arxiv_2607_01110.IsDefinableIn`,
  `Papers.arxiv_2607_01110.SingleFormulaDefinesPropIn`
- `Papers.arxiv_2607_01110.IsFunctionalBisimulation`,
  `Papers.arxiv_2607_01110.IsFunctionalBisimulation.satisfies_iff`,
  `Papers.arxiv_2607_01110.SurjectiveFramePMorphism`
- `Papers.arxiv_2607_01110.FunctionalFrame.fwImage_eq_biUnion_singleton`,
  `Papers.arxiv_2607_01110.FunctionalFrame.toCoord_image_subset_truthSet_box_iff`,
  `Papers.arxiv_2607_01110.FunctionalFrame.setStrictSucc_fwImage_subset_truthSet_iff`,
  `Papers.arxiv_2607_01110.FunctionalFrame.setStrictPred_fwImage_subset_truthSet_iff`,
  `Papers.arxiv_2607_01110.FunctionalFrame.setWeakSucc_fwImage_subset_truthSet_iff`,
  `Papers.arxiv_2607_01110.FunctionalFrame.setWeakPred_fwImage_subset_truthSet_iff`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  - `\label{fundamentos}` (Theorem 2.4 and Remark 2.5)
  - `\label{local}` (Theorem 2.6)
  - `\label{caracterizafunciones}` (Theorem 2.7) and `\label{stlo}` (Remark 2.8)
  - `\label{fallo}` (Example 2.1)
  - `\label{def:definability}` (Definition 3.1)
  - `\label{bisimulacion}` (Definition 3.2) and `\label{invarianza}` (Lemma 3.3)
  - `\label{obs:singletons}` (Observation 1) and `\label{lem:image-modal-unified}` (Lemma 3.4)

## Formalization Notes

None in the sections formalized in this file.
-/

@[expose] public section

namespace Papers.arxiv_2607_01110

open Set

universe u

/-! ### Preliminary Lemmas on Partial Function Images of Singletons -/

section PFunSingletonLemmas

variable {A B : Type*} (R_B : B → B → Prop) (f : A →. B)

private lemma mem_pfun_image_singleton {a : A} {b : B} :
    b ∈ f.image {a} ↔ b ∈ f a := by
  simp [PFun.mem_image]

lemma pfun_image_singleton_eq_singleton_of_mem {a : A} {b : B} (hb : b ∈ f a) :
    f.image {a} = {b} := by
  ext b'
  simp only [mem_pfun_image_singleton, mem_singleton_iff]
  exact ⟨fun hb' ↦ Part.mem_unique hb' hb, fun hEq ↦ hEq ▸ hb⟩

lemma pfun_image_singleton_eq_empty_of_notMem_dom {a : A} (ha : a ∉ f.Dom) :
    f.image {a} = ∅ := by
  ext b
  simp only [mem_pfun_image_singleton, mem_empty_iff_false, iff_false]
  intro hb
  exact ha hb.1

lemma pfun_image_eq_empty_of_dom_eq_empty (hdom : f.Dom = ∅) (X : Set A) :
    f.image X = ∅ := by
  ext b
  simp only [PFun.mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro a _ hb
  have hmem : a ∈ f.Dom := hb.1
  rw [hdom] at hmem
  exact hmem

lemma setStrictPred_pfun_image_singleton_of_mem {a : A} {b : B} (hb : b ∈ f a) :
    setStrictPred R_B (f.image {a}) = strictPred R_B b := by
  rw [pfun_image_singleton_eq_singleton_of_mem f hb, setStrictPred_singleton]

lemma setStrictSucc_pfun_image_singleton_of_mem {a : A} {b : B} (hb : b ∈ f a) :
    setStrictSucc R_B (f.image {a}) = strictSucc R_B b := by
  rw [pfun_image_singleton_eq_singleton_of_mem f hb, setStrictSucc_singleton]

lemma setWeakPred_pfun_image_singleton_of_mem {a : A} {b : B} (hb : b ∈ f a) :
    setWeakPred R_B (f.image {a}) = weakPred R_B b := by
  rw [pfun_image_singleton_eq_singleton_of_mem f hb, setWeakPred_singleton]

lemma setWeakSucc_pfun_image_singleton_of_mem {a : A} {b : B} (hb : b ∈ f a) :
    setWeakSucc R_B (f.image {a}) = weakSucc R_B b := by
  rw [pfun_image_singleton_eq_singleton_of_mem f hb, setWeakSucc_singleton]

end PFunSingletonLemmas

/-! ### Section 2.3.1: Per-Function Characterisations -/

section PerFunctionCharacterisations

variable {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop} {f : A →. B}

/-! #### Monotonicity, Strict Monotonicity, Antitonicity, and Strict Antitonicity -/

/-- A partial function $f : A \rightharpoonup B$ between binary relations is increasing iff for
every $a \in A$ and $b \in f(a)$, $f(a\!\uparrow^\ast) \subseteq b\!\uparrow$. -/
theorem isIncreasingPFun_iff_subset :
    IsIncreasingPFun R_A R_B f ↔
      ∀ a : A, ∀ b ∈ f a, f.image (strictSucc R_A a) ⊆ weakSucc R_B b := by
  constructor
  · rintro h a b hb b' ⟨a', ha', hb'a'⟩
    exact h hb hb'a' ha'
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
    exact h a₁ b₁ hb₁ ⟨a₂, ha₂, hb₂⟩

/-- Set-lifted form of the increasing characterisation: $f$ is increasing iff for every
$a \in \mathrm{Dom}(f)$, $f(a\!\uparrow^\ast) \subseteq f(\{a\})\!\uparrow$. -/
theorem isIncreasingPFun_iff_setWeakSucc_subset :
    IsIncreasingPFun R_A R_B f ↔
      ∀ a ∈ f.Dom, f.image (strictSucc R_A a) ⊆ setWeakSucc R_B (f.image {a}) := by
  rw [isIncreasingPFun_iff_subset]
  constructor
  · intro h a ha
    have hb : (f a).get ha ∈ f a := Part.get_mem ha
    rw [setWeakSucc_pfun_image_singleton_of_mem R_B f hb]
    exact h a ((f a).get ha) hb
  · intro h a b hb
    have hsub := h a hb.1
    rwa [setWeakSucc_pfun_image_singleton_of_mem R_B f hb] at hsub

/-- For a reflexive target order type $\mathsf{O} \in \{\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}\}$,
standard order preservation $R_A(a_1, a_2) \Rightarrow R_B(f(a_1), f(a_2))$ is equivalent to the
arrow-style inclusion $f(a\!\uparrow^\ast) \subseteq f(\{a\})\!\uparrow$ for all
$a \in \mathrm{Dom}(f)$. -/
theorem forall_rel_imp_iff_setWeakSucc_subset_of_orderType {O : OrderType}
    (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (hR_B : O.Satisfies R_B) :
    (∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, b₁ ∈ f a₁ → b₂ ∈ f a₂ → R_A a₁ a₂ → R_B b₁ b₂) ↔
      ∀ a ∈ f.Dom, f.image (strictSucc R_A a) ⊆ setWeakSucc R_B (f.image {a}) :=
  (isIncreasingPFun_iff_of_refl R_A R_B f (hR_B.refl hO)).symm.trans
    isIncreasingPFun_iff_setWeakSucc_subset

/-- A partial function $f : A \rightharpoonup B$ between binary relations is decreasing iff for
every $a \in A$ and $b \in f(a)$, $f(a\!\uparrow^\ast) \subseteq b\!\downarrow$. -/
theorem isDecreasingPFun_iff_subset :
    IsDecreasingPFun R_A R_B f ↔
      ∀ a : A, ∀ b ∈ f a, f.image (strictSucc R_A a) ⊆ weakPred R_B b := by
  constructor
  · rintro h a b hb b' ⟨a', ha', hb'a'⟩
    exact h hb hb'a' ha'
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
    exact h a₁ b₁ hb₁ ⟨a₂, ha₂, hb₂⟩

/-- Set-lifted form of the decreasing characterisation: $f$ is decreasing iff for every
$a \in \mathrm{Dom}(f)$, $f(a\!\uparrow^\ast) \subseteq f(\{a\})\!\downarrow$. -/
theorem isDecreasingPFun_iff_setWeakPred_subset :
    IsDecreasingPFun R_A R_B f ↔
      ∀ a ∈ f.Dom, f.image (strictSucc R_A a) ⊆ setWeakPred R_B (f.image {a}) := by
  rw [isDecreasingPFun_iff_subset]
  constructor
  · intro h a ha
    have hb : (f a).get ha ∈ f a := Part.get_mem ha
    rw [setWeakPred_pfun_image_singleton_of_mem R_B f hb]
    exact h a ((f a).get ha) hb
  · intro h a b hb
    have hsub := h a hb.1
    rwa [setWeakPred_pfun_image_singleton_of_mem R_B f hb] at hsub

/-- For a reflexive target order type $\mathsf{O} \in \{\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}\}$,
standard order reversal $R_A(a_1, a_2) \Rightarrow R_B(f(a_2), f(a_1))$ is equivalent to the
arrow-style inclusion $f(a\!\uparrow^\ast) \subseteq f(\{a\})\!\downarrow$ for all
$a \in \mathrm{Dom}(f)$. -/
theorem forall_rel_rev_iff_setWeakPred_subset_of_orderType {O : OrderType}
    (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (hR_B : O.Satisfies R_B) :
    (∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, b₁ ∈ f a₁ → b₂ ∈ f a₂ → R_A a₁ a₂ → R_B b₂ b₁) ↔
      ∀ a ∈ f.Dom, f.image (strictSucc R_A a) ⊆ setWeakPred R_B (f.image {a}) :=
  (isDecreasingPFun_iff_of_refl R_A R_B f (hR_B.refl hO)).symm.trans
    isDecreasingPFun_iff_setWeakPred_subset

/-- A partial function $f : A \rightharpoonup B$ between binary relations is strictly increasing
iff for every $a \in A$ and $b \in f(a)$, $f(a\!\uparrow^\ast) \subseteq b\!\uparrow^\ast$. -/
theorem isStrictlyIncreasingPFun_iff_subset :
    IsStrictlyIncreasingPFun R_A R_B f ↔
      ∀ a : A, ∀ b ∈ f a, f.image (strictSucc R_A a) ⊆ strictSucc R_B b := by
  constructor
  · rintro h a b hb b' ⟨a', ha', hb'a'⟩
    exact h hb hb'a' ha'
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
    exact h a₁ b₁ hb₁ ⟨a₂, ha₂, hb₂⟩

/-- Set-lifted form of the strictly increasing characterisation: $f$ is strictly increasing iff for
every $a \in \mathrm{Dom}(f)$, $f(a\!\uparrow^\ast) \subseteq f(\{a\})\!\uparrow^\ast$. -/
theorem isStrictlyIncreasingPFun_iff_setStrictSucc_subset :
    IsStrictlyIncreasingPFun R_A R_B f ↔
      ∀ a ∈ f.Dom, f.image (strictSucc R_A a) ⊆ setStrictSucc R_B (f.image {a}) := by
  rw [isStrictlyIncreasingPFun_iff_subset]
  constructor
  · intro h a ha
    have hb : (f a).get ha ∈ f a := Part.get_mem ha
    rw [setStrictSucc_pfun_image_singleton_of_mem R_B f hb]
    exact h a ((f a).get ha) hb
  · intro h a b hb
    have hsub := h a hb.1
    rwa [setStrictSucc_pfun_image_singleton_of_mem R_B f hb] at hsub

/-- A partial function $f : A \rightharpoonup B$ between binary relations is strictly decreasing
iff for every $a \in A$ and $b \in f(a)$, $f(a\!\uparrow^\ast) \subseteq b\!\downarrow^\ast$. -/
theorem isStrictlyDecreasingPFun_iff_subset :
    IsStrictlyDecreasingPFun R_A R_B f ↔
      ∀ a : A, ∀ b ∈ f a, f.image (strictSucc R_A a) ⊆ strictPred R_B b := by
  constructor
  · rintro h a b hb b' ⟨a', ha', hb'a'⟩
    exact h hb hb'a' ha'
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ha₂
    exact h a₁ b₁ hb₁ ⟨a₂, ha₂, hb₂⟩

/-- Set-lifted form of the strictly decreasing characterisation: $f$ is strictly decreasing iff for
every $a \in \mathrm{Dom}(f)$, $f(a\!\uparrow^\ast) \subseteq f(\{a\})\!\downarrow^\ast$. -/
theorem isStrictlyDecreasingPFun_iff_setStrictPred_subset :
    IsStrictlyDecreasingPFun R_A R_B f ↔
      ∀ a ∈ f.Dom, f.image (strictSucc R_A a) ⊆ setStrictPred R_B (f.image {a}) := by
  rw [isStrictlyDecreasingPFun_iff_subset]
  constructor
  · intro h a ha
    have hb : (f a).get ha ∈ f a := Part.get_mem ha
    rw [setStrictPred_pfun_image_singleton_of_mem R_B f hb]
    exact h a ((f a).get ha) hb
  · intro h a b hb
    have hsub := h a hb.1
    rwa [setStrictPred_pfun_image_singleton_of_mem R_B f hb] at hsub

/-! #### Totality, Injectivity, Surjectivity, and Constancy over Linearly Connected Orders -/

/-- Over linearly connected relations $(A, R_A)$ and $(B, R_B)$, a partial function
$f : A \rightharpoonup B$ with nonempty domain is total iff for all $a \in A$,
$f(a\!\downarrow^\ast) \cup f(a\!\uparrow^\ast) \subseteq
f(\{a\})\!\downarrow^\ast \cup f(\{a\})\!\uparrow$. -/
theorem isTotalPFun_iff_subset
    (hA : IsLinearConnectedRel R_A) (hB : IsLinearConnectedRel R_B) (hf : f.Dom.Nonempty) :
    IsTotalPFun f ↔
      ∀ a : A,
        f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) ⊆
          setStrictPred R_B (f.image {a}) ∪ setWeakSucc R_B (f.image {a}) := by
  rw [isTotalPFun_iff_forall]
  constructor
  · intro htot a b' _
    have hb : (f a).get (htot a) ∈ f a := Part.get_mem (htot a)
    rw [setStrictPred_pfun_image_singleton_of_mem R_B f hb,
      setWeakSucc_pfun_image_singleton_of_mem R_B f hb,
      hB.strictPred_union_weakSucc_eq_univ ((f a).get (htot a))]
    trivial
  · intro hsub a
    by_contra ha
    rcases hf with ⟨a₀, ha₀⟩
    have hb₀ : (f a₀).get ha₀ ∈ f a₀ := Part.get_mem ha₀
    have hne : a₀ ≠ a := fun hEq ↦ ha (hEq ▸ ha₀)
    have ha₀_mem : a₀ ∈ strictPred R_A a ∪ strictSucc R_A a :=
      (hA.mem_strictPred_union_strictSucc_iff).mpr hne
    have hb₀_mem : (f a₀).get ha₀ ∈ f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) := by
      rcases ha₀_mem with hpred | hsucc
      · exact Or.inl ⟨a₀, hpred, hb₀⟩
      · exact Or.inr ⟨a₀, hsucc, hb₀⟩
    have hb₀_rhs := hsub a hb₀_mem
    rw [pfun_image_singleton_eq_empty_of_notMem_dom f ha,
      setStrictPred_empty, setWeakSucc_empty, union_empty] at hb₀_rhs
    exact hb₀_rhs

/-- Order-typed form of the per-function totality characterisation for $\mathsf{LO}$ and
$\mathsf{sLO}$. -/
theorem isTotalPFun_iff_subset_of_orderType {O₁ O₂ : OrderType}
    (hO₁ : O₁ = .LO ∨ O₁ = .sLO) (hO₂ : O₂ = .LO ∨ O₂ = .sLO)
    (hR_A : O₁.Satisfies R_A) (hR_B : O₂.Satisfies R_B) (hf : f.Dom.Nonempty) :
    IsTotalPFun f ↔
      ∀ a : A,
        f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) ⊆
          setStrictPred R_B (f.image {a}) ∪ setWeakSucc R_B (f.image {a}) :=
  isTotalPFun_iff_subset (hR_A.toIsLinearConnectedRel hO₁) (hR_B.toIsLinearConnectedRel hO₂) hf

/-- Over linearly connected relations $(A, R_A)$ and $(B, R_B)$, a partial function
$f : A \rightharpoonup B$ is injective iff for all $a \in A$ and $b \in f(a)$,
$f(a\!\downarrow^\ast) \cup f(a\!\uparrow^\ast) \subseteq b\!\downarrow^\ast \cup b\!\uparrow^\ast$.
-/
theorem isInjectivePFun_iff_subset
    (hA : IsLinearConnectedRel R_A) (hB : IsLinearConnectedRel R_B) :
    IsInjectivePFun f ↔
      ∀ a : A, ∀ b ∈ f a,
        f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) ⊆
          strictPred R_B b ∪ strictSucc R_B b := by
  constructor
  · intro hinj a b hb b' hb'
    have hmem : ∃ a' ∈ strictPred R_A a ∪ strictSucc R_A a, b' ∈ f a' := by
      rcases hb' with ⟨a', ha', hb'⟩ | ⟨a', ha', hb'⟩
      · exact ⟨a', Or.inl ha', hb'⟩
      · exact ⟨a', Or.inr ha', hb'⟩
    rcases hmem with ⟨a', ha', hb'a'⟩
    have hne_a : a' ≠ a := (hA.mem_strictPred_union_strictSucc_iff).mp ha'
    have hne_b : b' ≠ b := fun hEq ↦ hne_a (hinj (hEq ▸ hb'a') hb)
    exact (hB.mem_strictPred_union_strictSucc_iff).mpr hne_b
  · intro hsub a₁ a₂ b hb₁ hb₂
    by_contra hne
    have ha₂ : a₂ ∈ strictPred R_A a₁ ∪ strictSucc R_A a₁ :=
      (hA.mem_strictPred_union_strictSucc_iff).mpr (Ne.symm hne)
    have hb_lhs : b ∈ f.image (strictPred R_A a₁) ∪ f.image (strictSucc R_A a₁) := by
      rcases ha₂ with hpred | hsucc
      · exact Or.inl ⟨a₂, hpred, hb₂⟩
      · exact Or.inr ⟨a₂, hsucc, hb₂⟩
    have hb_rhs := hsub a₁ b hb₁ hb_lhs
    exact ((hB.mem_strictPred_union_strictSucc_iff).mp hb_rhs) rfl

/-- Set-lifted form of the per-function injectivity characterisation over linearly connected
relations: $f$ is injective iff for all $a \in \mathrm{Dom}(f)$,
$f(a\!\downarrow^\ast) \cup f(a\!\uparrow^\ast) \subseteq
f(\{a\})\!\downarrow^\ast \cup f(\{a\})\!\uparrow^\ast$. -/
theorem isInjectivePFun_iff_setStrict_subset
    (hA : IsLinearConnectedRel R_A) (hB : IsLinearConnectedRel R_B) :
    IsInjectivePFun f ↔
      ∀ a ∈ f.Dom,
        f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) ⊆
          setStrictPred R_B (f.image {a}) ∪ setStrictSucc R_B (f.image {a}) := by
  rw [isInjectivePFun_iff_subset hA hB]
  constructor
  · intro h a ha
    have hb : (f a).get ha ∈ f a := Part.get_mem ha
    rw [setStrictPred_pfun_image_singleton_of_mem R_B f hb,
      setStrictSucc_pfun_image_singleton_of_mem R_B f hb]
    exact h a ((f a).get ha) hb
  · intro h a b hb
    have hsub := h a hb.1
    rwa [setStrictPred_pfun_image_singleton_of_mem R_B f hb,
      setStrictSucc_pfun_image_singleton_of_mem R_B f hb] at hsub

/-- Order-typed form of the per-function injectivity characterisation for $\mathsf{LO}$ and
$\mathsf{sLO}$. -/
theorem isInjectivePFun_iff_subset_of_orderType {O₁ O₂ : OrderType}
    (hO₁ : O₁ = .LO ∨ O₁ = .sLO) (hO₂ : O₂ = .LO ∨ O₂ = .sLO)
    (hR_A : O₁.Satisfies R_A) (hR_B : O₂.Satisfies R_B) :
    IsInjectivePFun f ↔
      ∀ a ∈ f.Dom,
        f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) ⊆
          setStrictPred R_B (f.image {a}) ∪ setStrictSucc R_B (f.image {a}) :=
  isInjectivePFun_iff_setStrict_subset
    (hR_A.toIsLinearConnectedRel hO₁) (hR_B.toIsLinearConnectedRel hO₂)

/-- Over linearly connected relations $(A, R_A)$ and $(B, R_B)$, a partial function
$f : A \rightharpoonup B$ with nonempty domain is surjective iff for all $a \in A$,
$f(\{a\})\!\downarrow^\ast \cup f(\{a\})\!\uparrow^\ast \subseteq
f(a\!\downarrow^\ast) \cup f(a\!\uparrow^\ast)$. -/
theorem isSurjectivePFun_iff_subset
    (hA : IsLinearConnectedRel R_A) (hB : IsLinearConnectedRel R_B) (hf : f.Dom.Nonempty) :
    IsSurjectivePFun f ↔
      ∀ a : A,
        setStrictPred R_B (f.image {a}) ∪ setStrictSucc R_B (f.image {a}) ⊆
          f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) := by
  rw [isSurjectivePFun_iff_forall]
  constructor
  · intro hsurj a b' hb'
    have hmem : ∃ b ∈ f a, b' ∈ strictPred R_B b ∪ strictSucc R_B b := by
      rcases hb' with hpred | hsucc
      · rcases (mem_setStrictPred R_B).mp hpred with ⟨b, hb, hb'⟩
        exact ⟨b, (mem_pfun_image_singleton f).mp hb, Or.inl hb'⟩
      · rcases (mem_setStrictSucc R_B).mp hsucc with ⟨b, hb, hb'⟩
        exact ⟨b, (mem_pfun_image_singleton f).mp hb, Or.inr hb'⟩
    rcases hmem with ⟨b, hb, hb'⟩
    have hne_b : b' ≠ b := (hB.mem_strictPred_union_strictSucc_iff).mp hb'
    rcases hsurj b' with ⟨a', hb'a'⟩
    have hne_a : a' ≠ a := fun hEq ↦ hne_b (Part.mem_unique (hEq ▸ hb'a') hb)
    rcases (hA.mem_strictPred_union_strictSucc_iff).mpr hne_a with hpred | hsucc
    · exact Or.inl ⟨a', hpred, hb'a'⟩
    · exact Or.inr ⟨a', hsucc, hb'a'⟩
  · intro hsub b'
    rcases hf with ⟨a₀, ha₀⟩
    let b₀ := (f a₀).get ha₀
    have hb₀ : b₀ ∈ f a₀ := Part.get_mem ha₀
    by_cases hEq : b' = b₀
    · exact ⟨a₀, hEq ▸ hb₀⟩
    · have hb'_mem :
          b' ∈ setStrictPred R_B (f.image {a₀}) ∪ setStrictSucc R_B (f.image {a₀}) := by
        rw [setStrictPred_pfun_image_singleton_of_mem R_B f hb₀,
          setStrictSucc_pfun_image_singleton_of_mem R_B f hb₀]
        exact (hB.mem_strictPred_union_strictSucc_iff).mpr hEq
      rcases hsub a₀ hb'_mem with ⟨a', _, hb'a'⟩ | ⟨a', _, hb'a'⟩
      · exact ⟨a', hb'a'⟩
      · exact ⟨a', hb'a'⟩

/-- Order-typed form of the per-function surjectivity characterisation for $\mathsf{LO}$ and
$\mathsf{sLO}$. -/
theorem isSurjectivePFun_iff_subset_of_orderType {O₁ O₂ : OrderType}
    (hO₁ : O₁ = .LO ∨ O₁ = .sLO) (hO₂ : O₂ = .LO ∨ O₂ = .sLO)
    (hR_A : O₁.Satisfies R_A) (hR_B : O₂.Satisfies R_B) (hf : f.Dom.Nonempty) :
    IsSurjectivePFun f ↔
      ∀ a : A,
        setStrictPred R_B (f.image {a}) ∪ setStrictSucc R_B (f.image {a}) ⊆
          f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) :=
  isSurjectivePFun_iff_subset (hR_A.toIsLinearConnectedRel hO₁) (hR_B.toIsLinearConnectedRel hO₂) hf

/-- Over a linearly connected domain $(A, R_A)$, a partial function $f : A \rightharpoonup B$ is
constant iff for all $a \in A$ and $b \in f(a)$,
$f(a\!\downarrow^\ast) \cup f(a\!\uparrow^\ast) \subseteq \{b\}$. -/
theorem isConstantPFun_iff_subset (hA : IsLinearConnectedRel R_A) :
    IsConstantPFun f ↔
      ∀ a : A, ∀ b ∈ f a,
        f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) ⊆ {b} := by
  constructor
  · intro hcon a b hb b' hb'
    rw [mem_singleton_iff]
    rcases hb' with ⟨a', _, hb'a'⟩ | ⟨a', _, hb'a'⟩
    · exact hcon hb'a' hb
    · exact hcon hb'a' hb
  · intro hsub a₁ a₂ b₁ b₂ hb₁ hb₂
    by_cases hEq : a₂ = a₁
    · subst hEq
      exact Part.mem_unique hb₁ hb₂
    · have ha₂ : a₂ ∈ strictPred R_A a₁ ∪ strictSucc R_A a₁ :=
        (hA.mem_strictPred_union_strictSucc_iff).mpr hEq
      have hb₂_lhs : b₂ ∈ f.image (strictPred R_A a₁) ∪ f.image (strictSucc R_A a₁) := by
        rcases ha₂ with hpred | hsucc
        · exact Or.inl ⟨a₂, hpred, hb₂⟩
        · exact Or.inr ⟨a₂, hsucc, hb₂⟩
      have hb₂_eq : b₂ = b₁ := mem_singleton_iff.mp (hsub a₁ b₁ hb₁ hb₂_lhs)
      exact hb₂_eq.symm

/-- Set-lifted form of the per-function constancy characterisation over a linearly connected domain:
$f$ is constant iff for all $a \in \mathrm{Dom}(f)$,
$f(a\!\downarrow^\ast) \cup f(a\!\uparrow^\ast) \subseteq f(\{a\})$. -/
theorem isConstantPFun_iff_image_singleton_subset (hA : IsLinearConnectedRel R_A) :
    IsConstantPFun f ↔
      ∀ a ∈ f.Dom,
        f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) ⊆ f.image {a} := by
  rw [isConstantPFun_iff_subset hA]
  constructor
  · intro h a ha
    have hb : (f a).get ha ∈ f a := Part.get_mem ha
    rw [pfun_image_singleton_eq_singleton_of_mem f hb]
    exact h a ((f a).get ha) hb
  · intro h a b hb
    have hsub := h a hb.1
    rwa [pfun_image_singleton_eq_singleton_of_mem f hb] at hsub

/-- Order-typed form of the per-function constancy characterisation for $\mathsf{LO}$ and
$\mathsf{sLO}$. -/
theorem isConstantPFun_iff_subset_of_orderType {O : OrderType}
    (hO : O = .LO ∨ O = .sLO) (hR_A : O.Satisfies R_A) :
    IsConstantPFun f ↔
      ∀ a ∈ f.Dom,
        f.image (strictPred R_A a) ∪ f.image (strictSucc R_A a) ⊆ f.image {a} :=
  isConstantPFun_iff_image_singleton_subset (hR_A.toIsLinearConnectedRel hO)

end PerFunctionCharacterisations

/-! ### Section 2.3.1: Class-Aggregate Characterisations in Linear Orders -/

namespace FunctionalFrame

variable {W : Type u} (F : FunctionalFrame W)

/-- In a functional frame $\Sigma$ whose flow relations $R_w$ are linearly connected, all
accessibility functions in $\mathcal{F}$ are total iff for every coordinate $t_w \in
\mathrm{Coord}_\Sigma$,
$\mathcal{F}_w(t_w\!\downarrow^\ast) \cup \mathcal{F}_w(t_w\!\uparrow^\ast) \subseteq
\mathcal{F}_w(\{t_w\})\!\downarrow^\ast \cup \mathcal{F}_w(\{t_w\})\!\uparrow$. -/
theorem satisfiesFuncProp_totality_iff
    (hconn : ∀ w : W, IsLinearConnectedRel (F.R w)) :
    F.SatisfiesFuncProp .totality ↔
      ∀ (w : W) (t : F.T w),
        F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆
          setStrictPred F.coordRel (F.fwImage w {t}) ∪
            setWeakSucc F.coordRel (F.fwImage w {t}) := by
  constructor
  · intro htot w t ⟨w', u⟩ hu
    by_cases hdom : F.hasFunc w w'
    · have hsub :=
        (isTotalPFun_iff_subset (hconn w) (hconn w') hdom).mp (htot w w' hdom) t
      have hu' :
          u ∈ (F.func w w').image (strictPred (F.R w) t) ∪
            (F.func w w').image (strictSucc (F.R w) t) := by
        simpa only [mem_union, toCoord_mem_fwImage] using hu
      have hres := hsub hu'
      simpa only [mem_union, toCoord_mem_setStrictPred_fwImage,
        toCoord_mem_setWeakSucc_fwImage] using hres
    · have hEmpty : (F.func w w').Dom = ∅ := not_nonempty_iff_eq_empty.mp hdom
      have hu' :
          u ∈ (F.func w w').image (strictPred (F.R w) t) ∪
            (F.func w w').image (strictSucc (F.R w) t) := by
        simpa only [mem_union, toCoord_mem_fwImage] using hu
      rw [pfun_image_eq_empty_of_dom_eq_empty (F.func w w') hEmpty,
        pfun_image_eq_empty_of_dom_eq_empty (F.func w w') hEmpty, union_self] at hu'
      exact False.elim hu'
  · intro hsub w w' hdom
    refine (isTotalPFun_iff_subset (hconn w) (hconn w') hdom).mpr ?_
    intro t u hu
    have hu_coord :
        (⟨w', u⟩ : F.Coord) ∈
          F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) := by
      simpa only [mem_union, toCoord_mem_fwImage] using hu
    have hres := hsub w t hu_coord
    simpa only [mem_union, toCoord_mem_setStrictPred_fwImage,
      toCoord_mem_setWeakSucc_fwImage] using hres

/-- Specialization of the class-aggregate totality characterisation to $\mathsf{LO}$ and
$\mathsf{sLO}$ frames. -/
theorem satisfiesFuncProp_totality_iff_of_orderType {O : OrderType}
    (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O) :
    F.SatisfiesFuncProp .totality ↔
      ∀ (w : W) (t : F.T w),
        F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) ⊆
          setStrictPred F.coordRel (F.fwImage w {t}) ∪
            setWeakSucc F.coordRel (F.fwImage w {t}) :=
  F.satisfiesFuncProp_totality_iff fun w ↦ (hF w).toIsLinearConnectedRel hO

/-- In a functional frame $\Sigma$ whose flow relations $R_w$ are linearly connected, all
accessibility functions in $\mathcal{F}$ are surjective iff for every coordinate $t_w \in
\mathrm{Coord}_\Sigma$,
$\mathcal{F}_w(\{t_w\})\!\downarrow^\ast \cup \mathcal{F}_w(\{t_w\})\!\uparrow^\ast \subseteq
\mathcal{F}_w(t_w\!\downarrow^\ast) \cup \mathcal{F}_w(t_w\!\uparrow^\ast)$. -/
theorem satisfiesFuncProp_surjectivity_iff
    (hconn : ∀ w : W, IsLinearConnectedRel (F.R w)) :
    F.SatisfiesFuncProp .surjectivity ↔
      ∀ (w : W) (t : F.T w),
        setStrictPred F.coordRel (F.fwImage w {t}) ∪
          setStrictSucc F.coordRel (F.fwImage w {t}) ⊆
            F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) := by
  constructor
  · intro hsurj w t ⟨w', u⟩ hu
    by_cases hdom : F.hasFunc w w'
    · have hsub :=
        (isSurjectivePFun_iff_subset (hconn w) (hconn w') hdom).mp (hsurj w w' hdom) t
      have hu' :
          u ∈ setStrictPred (F.R w') ((F.func w w').image {t}) ∪
            setStrictSucc (F.R w') ((F.func w w').image {t}) := by
        simpa only [mem_union, toCoord_mem_setStrictPred_fwImage,
          toCoord_mem_setStrictSucc_fwImage] using hu
      have hres := hsub hu'
      simpa only [mem_union, toCoord_mem_fwImage] using hres
    · have hEmpty : (F.func w w').Dom = ∅ := not_nonempty_iff_eq_empty.mp hdom
      have hu' :
          u ∈ setStrictPred (F.R w') ((F.func w w').image {t}) ∪
            setStrictSucc (F.R w') ((F.func w w').image {t}) := by
        simpa only [mem_union, toCoord_mem_setStrictPred_fwImage,
          toCoord_mem_setStrictSucc_fwImage] using hu
      rw [pfun_image_eq_empty_of_dom_eq_empty (F.func w w') hEmpty,
        setStrictPred_empty, setStrictSucc_empty, union_self] at hu'
      exact False.elim hu'
  · intro hsub w w' hdom
    refine (isSurjectivePFun_iff_subset (hconn w) (hconn w') hdom).mpr ?_
    intro t u hu
    have hu_coord :
        (⟨w', u⟩ : F.Coord) ∈
          setStrictPred F.coordRel (F.fwImage w {t}) ∪
            setStrictSucc F.coordRel (F.fwImage w {t}) := by
      simpa only [mem_union, toCoord_mem_setStrictPred_fwImage,
        toCoord_mem_setStrictSucc_fwImage] using hu
    have hres := hsub w t hu_coord
    simpa only [mem_union, toCoord_mem_fwImage] using hres

/-- Specialization of the class-aggregate surjectivity characterisation to $\mathsf{LO}$ and
$\mathsf{sLO}$ frames. -/
theorem satisfiesFuncProp_surjectivity_iff_of_orderType {O : OrderType}
    (hO : O = .LO ∨ O = .sLO) (hF : F.IsOfOrderType O) :
    F.SatisfiesFuncProp .surjectivity ↔
      ∀ (w : W) (t : F.T w),
        setStrictPred F.coordRel (F.fwImage w {t}) ∪
          setStrictSucc F.coordRel (F.fwImage w {t}) ⊆
            F.fwImage w (strictPred (F.R w) t) ∪ F.fwImage w (strictSucc (F.R w) t) :=
  F.satisfiesFuncProp_surjectivity_iff fun w ↦ (hF w).toIsLinearConnectedRel hO

end FunctionalFrame

/-! ### Example 2.1: Limits of Arrow-Style Aggregate Characterisations -/

section ExampleFallo

/-- Flow carrier family for the 3-flow counterexample frame $\Sigma$:
$T_0 = \mathrm{Fin}\ 2 = \{0, 1\}$, $T_1 = \mathrm{Unit}$, $T_2 = \mathrm{Unit}$. -/
abbrev exampleFalloT : Fin 3 → Type
  | ⟨0, _⟩ => Fin 2
  | ⟨_ + 1, _⟩ => Unit

/-- Strict linear order relations on each flow of the 3-flow counterexample frame $\Sigma$:
$0 < 1$ on $T_0$, and the empty relation on $T_1$ and $T_2$. -/
def exampleFalloR : ∀ w : Fin 3, exampleFalloT w → exampleFalloT w → Prop
  | ⟨0, _⟩ => fun (t₁ t₂ : Fin 2) ↦ t₁ < t₂
  | ⟨_ + 1, _⟩ => fun _ _ ↦ False

/-- Partial accessibility functions of the 3-flow counterexample frame $\Sigma$:
$f_{01}(0) = ()$ and $f_{02}(1) = ()$, with all other functions empty. -/
def exampleFalloFunc : ∀ w w' : Fin 3, exampleFalloT w →. exampleFalloT w'
  | ⟨0, _⟩, ⟨1, _⟩ => fun (t : Fin 2) ↦ ⟨t = (0 : Fin 2), fun _ ↦ ()⟩
  | ⟨0, _⟩, ⟨2, _⟩ => fun (t : Fin 2) ↦ ⟨t = (1 : Fin 2), fun _ ↦ ()⟩
  | ⟨0, _⟩, ⟨0, _⟩ => fun _ ↦ Part.none
  | ⟨0, _⟩, ⟨_ + 3, _⟩ => fun _ ↦ Part.none
  | ⟨_ + 1, _⟩, _ => fun _ ↦ Part.none

/-- The 3-flow strict linear order functional frame $\Sigma$ showing that the candidate
class-aggregate arrow-style inclusion fails to characterise injectivity. -/
def exampleFalloFrame : FunctionalFrame (Fin 3) where
  nonempty_W := ⟨0⟩
  T := exampleFalloT
  nonempty_T
    | ⟨0, _⟩ => ⟨(0 : Fin 2)⟩
    | ⟨_ + 1, _⟩ => ⟨()⟩
  R := exampleFalloR
  func := exampleFalloFunc

theorem exampleFalloFrame_isOfOrderType_sLO :
    exampleFalloFrame.IsOfOrderType .sLO := by
  rintro ⟨_ | n, hn⟩
  · change IsStrictLinearOrderRel (fun (t₁ t₂ : Fin 2) ↦ t₁ < t₂)
    refine ⟨⟨fun x ↦ Nat.lt_irrefl x.val, fun _ _ _ hxy hyz ↦ Nat.lt_trans hxy hyz⟩,
      fun x y ↦ by omega⟩
  · change IsStrictLinearOrderRel (fun (_ _ : Unit) ↦ False)
    refine ⟨⟨fun _ ↦ id, fun _ _ _ h _ ↦ h⟩, fun x y ↦ Or.inr (Or.inl (Subsingleton.elim x y))⟩

theorem exampleFalloFrame_satisfiesFuncProp_injectivity :
    exampleFalloFrame.SatisfiesFuncProp .injectivity := by
  rintro ⟨_ | n, hn⟩ ⟨_ | _ | _ | m, hm⟩ _ a₁ a₂ b hb₁ hb₂
  · exact False.elim ( hb₁.1 : False )
  · have h₁ : a₁ = (0 : Fin 2) := hb₁.1
    have h₂ : a₂ = (0 : Fin 2) := hb₂.1
    exact h₁.trans h₂.symm
  · have h₁ : a₁ = (1 : Fin 2) := hb₁.1
    have h₂ : a₂ = (1 : Fin 2) := hb₂.1
    exact h₁.trans h₂.symm
  · omega
  · exact False.elim ( hb₁.1 : False )
  · exact False.elim ( hb₁.1 : False )
  · exact False.elim ( hb₁.1 : False )
  · exact False.elim ( hb₁.1 : False )

theorem zero_mem_exampleFalloFrame_fwDom :
    (0 : Fin 2) ∈ exampleFalloFrame.fwDom 0 :=
  mem_iUnion.mpr ⟨1, (rfl : (0 : Fin 2) = (0 : Fin 2))⟩

theorem exampleFalloFrame_not_injectivity_aggregate_subset :
    ¬ (exampleFalloFrame.fwImage 0 (strictPred (exampleFalloFrame.R 0) (0 : Fin 2)) ∪
        exampleFalloFrame.fwImage 0 (strictSucc (exampleFalloFrame.R 0) (0 : Fin 2)) ⊆
      setStrictPred exampleFalloFrame.coordRel (exampleFalloFrame.fwImage 0 {(0 : Fin 2)}) ∪
        setStrictSucc exampleFalloFrame.coordRel (exampleFalloFrame.fwImage 0 {(0 : Fin 2)})) := by
  intro hsub
  have hmem_lhs :
      (⟨2, ()⟩ : exampleFalloFrame.Coord) ∈
        exampleFalloFrame.fwImage 0 (strictPred (exampleFalloFrame.R 0) (0 : Fin 2)) ∪
          exampleFalloFrame.fwImage 0 (strictSucc (exampleFalloFrame.R 0) (0 : Fin 2)) := by
    refine Or.inr ⟨(1 : Fin 2), ?_, ?_⟩
    · change (0 : Fin 2) < (1 : Fin 2) ∧ (1 : Fin 2) ≠ (0 : Fin 2)
      decide
    · change ∃ h : (1 : Fin 2) = (1 : Fin 2), () = ()
      exact ⟨rfl, rfl⟩
  have hmem_rhs := hsub hmem_lhs
  rcases hmem_rhs with hpred | hsucc
  · rcases (mem_setStrictPred exampleFalloFrame.coordRel).mp hpred with
      ⟨⟨w, u⟩, _, ⟨⟨hEq, hR⟩, _⟩⟩
    cases hEq
    exact hR
  · rcases (mem_setStrictSucc exampleFalloFrame.coordRel).mp hsucc with
      ⟨⟨w, u⟩, _, ⟨⟨hEq, hR⟩, _⟩⟩
    cases hEq
    exact hR

end ExampleFallo

/-! ### Section 3 Foundations: Definability, Functional Bisimulations, and p-Morphisms -/

/-- A functional frame bundled with its flow-label carrier type $W$, forming the elements of frame
classes $\mathbb{K}, \mathbb{K}^{\mathsf{O}}, \mathbb{K}^{\mathsf{O}}_P$. -/
structure BundledFrame : Type (u + 1) where
  /-- Flow-label carrier type $W$. -/
  W : Type u
  /-- The underlying functional frame over $W$. -/
  frame : FunctionalFrame W

section Definability

variable {V : Type*}

/-- A set of formulas $\Gamma \subseteq L_{T\times W}$ *defines* a frame subclass
$\mathbb{K}_1 \subseteq \mathbb{K}_2$ in $\mathbb{K}_2$ if
$\mathbb{K}_1 = \{\Sigma \in \mathbb{K}_2 \mid \forall A \in \Gamma, \Sigma \models A\}$. -/
def DefinesClass (sem : TemporalSem) (Γ : Set (Formula V))
    (K₁ K₂ : Set BundledFrame.{u}) : Prop :=
  K₁ ⊆ K₂ ∧ K₁ = {S ∈ K₂ | ∀ A ∈ Γ, A.ValidInFrame sem S.frame}

/-- A single formula $A \in L_{T\times W}$ *defines* $\mathbb{K}_1$ in $\mathbb{K}_2$ if $\{A\}$
defines $\mathbb{K}_1$ in $\mathbb{K}_2$. -/
def SingleFormulaDefinesClass (sem : TemporalSem) (A : Formula V)
    (K₁ K₂ : Set BundledFrame.{u}) : Prop :=
  DefinesClass sem {A} K₁ K₂

/-- A subclass $\mathbb{K}_1$ is *$L_{T\times W}$-definable in* $\mathbb{K}_2$ if there exists a
set of formulas $\Gamma \subseteq L_{T\times W}$ defining $\mathbb{K}_1$ in $\mathbb{K}_2$. -/
def IsDefinableClass (sem : TemporalSem) (V : Type*)
    (K₁ K₂ : Set BundledFrame.{u}) : Prop :=
  ∃ Γ : Set (Formula V), DefinesClass sem Γ K₁ K₂

/-- A functional property $P$ is *$L_{T\times W}$-definable in* a frame class $\mathbb{K}_2$ if the
subclass $\{\Sigma \in \mathbb{K}_2 \mid \Sigma \in \mathbb{K}_P\}$ is definable in
$\mathbb{K}_2$. -/
def IsDefinableIn (sem : TemporalSem) (V : Type*) (P : FuncProp)
    (K₂ : Set BundledFrame.{u}) : Prop :=
  IsDefinableClass sem V {S ∈ K₂ | S.frame.SatisfiesFuncProp P} K₂

/-- A single formula $A \in L_{T\times W}$ *defines functional property* $P$ in $\mathbb{K}_2$ if
$A$ defines $\{\Sigma \in \mathbb{K}_2 \mid \Sigma \in \mathbb{K}_P\}$ in $\mathbb{K}_2$. -/
def SingleFormulaDefinesPropIn (sem : TemporalSem) (A : Formula V) (P : FuncProp)
    (K₂ : Set BundledFrame.{u}) : Prop :=
  SingleFormulaDefinesClass sem A {S ∈ K₂ | S.frame.SatisfiesFuncProp P} K₂

/-- The class $\mathbb{K}^{\mathsf{O}}$ of all bundled functional frames whose flow relations have
order type $\mathsf{O}$. -/
def orderFrameClass (O : OrderType) : Set BundledFrame.{u} :=
  {S | S.frame.IsOfOrderType O}

/-- The subclass $\mathbb{K}^{\mathsf{O}}_P \subseteq \mathbb{K}^{\mathsf{O}}$ of functional frames
of order type $\mathsf{O}$ whose accessibility functions satisfy functional property $P$. -/
def orderPropFrameClass (O : OrderType) (P : FuncProp) : Set BundledFrame.{u} :=
  {S ∈ orderFrameClass O | S.frame.SatisfiesFuncProp P}

@[simp]
lemma mem_orderFrameClass {O : OrderType} {S : BundledFrame.{u}} :
    S ∈ orderFrameClass O ↔ S.frame.IsOfOrderType O := Iff.rfl

@[simp]
lemma mem_orderPropFrameClass {O : OrderType} {P : FuncProp} {S : BundledFrame.{u}} :
    S ∈ orderPropFrameClass O P ↔
      S.frame.IsOfOrderType O ∧ S.frame.SatisfiesFuncProp P := Iff.rfl

theorem SingleFormulaDefinesPropIn.isDefinableIn
    {sem : TemporalSem} {A : Formula V} {P : FuncProp} {K₂ : Set BundledFrame.{u}}
    (h : SingleFormulaDefinesPropIn sem A P K₂) :
    IsDefinableIn sem V P K₂ :=
  ⟨{A}, h⟩

theorem singleFormulaDefinesPropIn_iff
    {sem : TemporalSem} {A : Formula V} {P : FuncProp} {K₂ : Set BundledFrame.{u}} :
    SingleFormulaDefinesPropIn sem A P K₂ ↔
      ∀ S ∈ K₂, (S.frame.SatisfiesFuncProp P ↔ A.ValidInFrame sem S.frame) := by
  simp only [SingleFormulaDefinesPropIn, SingleFormulaDefinesClass, DefinesClass,
    sep_subset, true_and, Set.ext_iff, mem_sep_iff, mem_singleton_iff, forall_eq]
  exact ⟨fun h S hS ↦ ⟨fun hP ↦ (h S).mp ⟨hS, hP⟩ |>.2, fun hA ↦ (h S).mpr ⟨hS, hA⟩ |>.2⟩,
    fun h S ↦ and_congr_right (h S)⟩

theorem singleFormulaDefinesPropIn_of_forall
    {sem : TemporalSem} {A : Formula V} {P : FuncProp} {K₂ : Set BundledFrame.{u}}
    (h : ∀ {W : Type u} (F : FunctionalFrame W),
      (⟨W, F⟩ : BundledFrame.{u}) ∈ K₂ →
        (F.SatisfiesFuncProp P ↔ A.ValidInFrame sem F)) :
    SingleFormulaDefinesPropIn sem A P K₂ :=
  singleFormulaDefinesPropIn_iff.mpr fun ⟨_, F⟩ hS ↦ h F hS

theorem definesClass_iff {sem : TemporalSem} {Γ : Set (Formula V)}
    {K₁ K₂ : Set BundledFrame.{u}} :
    DefinesClass sem Γ K₁ K₂ ↔
      K₁ ⊆ K₂ ∧ ∀ S ∈ K₂, (S ∈ K₁ ↔ ∀ A ∈ Γ, A.ValidInFrame sem S.frame) := by
  simp only [DefinesClass, Set.ext_iff, mem_sep_iff]
  refine and_congr_right fun hsub ↦ forall_congr' fun S ↦ ?_
  exact ⟨fun h _ ↦ ⟨fun h₁ ↦ (h.mp h₁).2, fun hΓ ↦ h.mpr ⟨‹_›, hΓ⟩⟩,
    fun h ↦ ⟨fun h₁ ↦ ⟨hsub h₁, (h (hsub h₁)).mp h₁⟩, fun ⟨hS, hΓ⟩ ↦ (h hS).mpr hΓ⟩⟩

theorem isDefinableIn_iff {sem : TemporalSem} {P : FuncProp} {K₂ : Set BundledFrame.{u}} :
    IsDefinableIn sem V P K₂ ↔
      ∃ Γ : Set (Formula V),
        ∀ S ∈ K₂, (S.frame.SatisfiesFuncProp P ↔ ∀ A ∈ Γ, A.ValidInFrame sem S.frame) := by
  simp only [IsDefinableIn, IsDefinableClass, definesClass_iff, sep_subset, true_and, mem_sep_iff]
  exact exists_congr fun Γ ↦ forall₂_congr fun S hS ↦ iff_congr (and_iff_right hS) Iff.rfl

/-- Witness criterion for undefinability: if $\Sigma_1, \Sigma_2 \in \mathbb{K}_2$ are such that
$\Sigma_1$ satisfies $P$, $\Sigma_2$ does not satisfy $P$, and every formula valid in $\Sigma_1$ is
valid in $\Sigma_2$, then $P$ is not definable in $\mathbb{K}_2$. -/
theorem not_isDefinableIn_of_witness
    {sem : TemporalSem} {P : FuncProp} {K₂ : Set BundledFrame.{u}}
    (S₁ S₂ : BundledFrame.{u})
    (hS₁ : S₁ ∈ K₂) (hS₂ : S₂ ∈ K₂)
    (hP₁ : S₁.frame.SatisfiesFuncProp P) (hP₂ : ¬ S₂.frame.SatisfiesFuncProp P)
    (hval : ∀ A : Formula V, A.ValidInFrame sem S₁.frame → A.ValidInFrame sem S₂.frame) :
    ¬ IsDefinableIn sem V P K₂ := by
  rintro ⟨Γ, _, hEq⟩
  have h₁ : S₁ ∈ {S ∈ K₂ | ∀ A ∈ Γ, A.ValidInFrame sem S.frame} := by
    rw [← hEq]
    exact ⟨hS₁, hP₁⟩
  have h₂ : S₂ ∈ {S ∈ K₂ | ∀ A ∈ Γ, A.ValidInFrame sem S.frame} :=
    ⟨hS₂, fun A hA ↦ hval A (h₁.2 A hA)⟩
  rw [← hEq] at h₂
  exact hP₂ h₂.2

/-- Definability of a functional property $P$ transfers downwards to any subclass
$\mathbb{K}_2 \subseteq \mathbb{K}_2'$. -/
theorem IsDefinableIn.mono
    {sem : TemporalSem} {P : FuncProp} {K₂ K₂' : Set BundledFrame.{u}}
    (hsub : K₂ ⊆ K₂') (hdef : IsDefinableIn sem V P K₂') :
    IsDefinableIn sem V P K₂ := by
  rcases hdef with ⟨Γ, _, hEq⟩
  refine ⟨Γ, sep_subset _ _, ?_⟩
  ext S
  simp only [mem_sep_iff]
  constructor
  · rintro ⟨hS, hP⟩
    have hmem : S ∈ {S ∈ K₂' | S.frame.SatisfiesFuncProp P} := ⟨hsub hS, hP⟩
    rw [hEq] at hmem
    exact ⟨hS, hmem.2⟩
  · rintro ⟨hS, hΓ⟩
    have hmem : S ∈ {S ∈ K₂' | ∀ A ∈ Γ, A.ValidInFrame sem S.frame} := ⟨hsub hS, hΓ⟩
    rw [← hEq] at hmem
    exact ⟨hS, hmem.2⟩

/-- Upward propagation of undefinability: if $P$ is undefinable in $\mathbb{K}_2$ and
$\mathbb{K}_2 \subseteq \mathbb{K}_2'$, then $P$ is undefinable in $\mathbb{K}_2'$. -/
theorem not_isDefinableIn_of_subset
    {sem : TemporalSem} {P : FuncProp} {K₂ K₂' : Set BundledFrame.{u}}
    (hsub : K₂ ⊆ K₂') (hundef : ¬ IsDefinableIn sem V P K₂) :
    ¬ IsDefinableIn sem V P K₂' :=
  fun hdef ↦ hundef (hdef.mono hsub)

end Definability

/-! ### Functional Bisimulations and Frame p-Morphisms -/

/-- Underlying temporal coordinate relation on $\mathrm{Coord}_\Sigma$ evaluated by `sem`:
`F.coordRel` under `.standard` and `irreflCore F.coordRel` under `.strict`. -/
def FunctionalFrame.semCoordRel {W : Type u} (F : FunctionalFrame W) (sem : TemporalSem) :
    F.Coord → F.Coord → Prop :=
  match sem with
  | .standard => F.coordRel
  | .strict => irreflCore F.coordRel

@[simp]
lemma FunctionalFrame.semCoordRel_standard {W : Type u} (F : FunctionalFrame W) :
    F.semCoordRel .standard = F.coordRel := rfl

@[simp]
lemma FunctionalFrame.semCoordRel_strict {W : Type u} (F : FunctionalFrame W) :
    F.semCoordRel .strict = irreflCore F.coordRel := rfl

/-- A nonempty binary relation $Z \subseteq \mathrm{Coord}_{\Sigma_1} \times
\mathrm{Coord}_{\Sigma_2}$ between two functional models $\mathcal{M}_1 = (\Sigma_1, h_1)$ and
$\mathcal{M}_2 = (\Sigma_2, h_2)$ is a *functional bisimulation* if related coordinates satisfy
atomic harmony and the forth-and-back conditions along $R$, $R^{-1}$, and $\mathcal{F}$. -/
structure IsFunctionalBisimulation (sem : TemporalSem)
    {W₁ W₂ : Type u} {V : Type*}
    {F₁ : FunctionalFrame W₁} {F₂ : FunctionalFrame W₂}
    (M₁ : FunctionalModel F₁ V) (M₂ : FunctionalModel F₂ V)
    (Z : F₁.Coord → F₂.Coord → Prop) : Prop where
  /-- The relation $Z$ is nonempty. -/
  nonempty : ∃ c₁ c₂, Z c₁ c₂
  /-- Condition 1: related coordinates agree on all propositional variables. -/
  atoms : ∀ ⦃c₁ c₂⦄, Z c₁ c₂ → ∀ p : V, c₁ ∈ M₁.val p ↔ c₂ ∈ M₂.val p
  /-- Condition 2: forth along the temporal relation. -/
  forth_rel : ∀ ⦃c₁ c₂ s₁⦄,
    Z c₁ c₂ → F₁.semCoordRel sem c₁ s₁ → ∃ s₂, F₂.semCoordRel sem c₂ s₂ ∧ Z s₁ s₂
  /-- Condition 3: back along the temporal relation. -/
  back_rel : ∀ ⦃c₁ c₂ s₂⦄,
    Z c₁ c₂ → F₂.semCoordRel sem c₂ s₂ → ∃ s₁, F₁.semCoordRel sem c₁ s₁ ∧ Z s₁ s₂
  /-- Condition 4: forth along the converse temporal relation. -/
  forth_rel_inv : ∀ ⦃c₁ c₂ s₁⦄,
    Z c₁ c₂ → F₁.semCoordRel sem s₁ c₁ → ∃ s₂, F₂.semCoordRel sem s₂ c₂ ∧ Z s₁ s₂
  /-- Condition 5: back along the converse temporal relation. -/
  back_rel_inv : ∀ ⦃c₁ c₂ s₂⦄,
    Z c₁ c₂ → F₂.semCoordRel sem s₂ c₂ → ∃ s₁, F₁.semCoordRel sem s₁ c₁ ∧ Z s₁ s₂
  /-- Condition 6: forth along the accessibility functions $\mathcal{F}$. -/
  forth_func : ∀ ⦃c₁ c₂ s₁⦄,
    Z c₁ c₂ → s₁ ∈ F₁.fwImage c₁.1 {c₁.2} → ∃ s₂ ∈ F₂.fwImage c₂.1 {c₂.2}, Z s₁ s₂
  /-- Condition 7: back along the accessibility functions $\mathcal{F}'$. -/
  back_func : ∀ ⦃c₁ c₂ s₂⦄,
    Z c₁ c₂ → s₂ ∈ F₂.fwImage c₂.1 {c₂.2} → ∃ s₁ ∈ F₁.fwImage c₁.1 {c₁.2}, Z s₁ s₂

/-- Invariance of modal-temporal satisfaction under a functional bisimulation $Z$: if
$c_1 Z c_2$, then $\mathcal{M}_1, c_1 \models A \iff \mathcal{M}_2, c_2 \models A$ for every
formula $A \in L_{T\times W}$. -/
theorem IsFunctionalBisimulation.satisfies_iff
    {W₁ W₂ : Type u} {V : Type*}
    {F₁ : FunctionalFrame W₁} {F₂ : FunctionalFrame W₂}
    {sem : TemporalSem} {M₁ : FunctionalModel F₁ V} {M₂ : FunctionalModel F₂ V}
    {Z : F₁.Coord → F₂.Coord → Prop}
    (hZ : IsFunctionalBisimulation sem M₁ M₂ Z)
    {c₁ : F₁.Coord} {c₂ : F₂.Coord} (hc : Z c₁ c₂) (A : Formula V) :
    A.Satisfies sem M₁ c₁ ↔ A.Satisfies sem M₂ c₂ := by
  induction A generalizing c₁ c₂ with
  | bot => rfl
  | var p => exact hZ.atoms hc p
  | imp A B ihA ihB =>
      simp only [Formula.satisfies_iff, Formula.mem_truthSet_imp]
      exact imp_congr (ihA hc) (ihB hc)
  | box A ih =>
      change F₁.fwImage c₁.1 {c₁.2} ⊆ A.truthSet sem M₁ ↔
        F₂.fwImage c₂.1 {c₂.2} ⊆ A.truthSet sem M₂
      simp only [subset_def]
      constructor
      · intro h₁ s₂ hs₂
        rcases hZ.back_func hc hs₂ with ⟨s₁, hs₁, hZs⟩
        exact (ih hZs).mp (h₁ s₁ hs₁)
      · intro h₂ s₁ hs₁
        rcases hZ.forth_func hc hs₁ with ⟨s₂, hs₂, hZs⟩
        exact (ih hZs).mpr (h₂ s₂ hs₂)
  | G A ih =>
      cases sem
      · change relImage F₁.coordRel c₁ ⊆ A.truthSet .standard M₁ ↔
          relImage F₂.coordRel c₂ ⊆ A.truthSet .standard M₂
        simp only [subset_def, mem_relImage]
        constructor
        · intro h₁ s₂ hs₂
          rcases hZ.back_rel hc hs₂ with ⟨s₁, hs₁, hZs⟩
          exact (ih hZs).mp (h₁ s₁ hs₁)
        · intro h₂ s₁ hs₁
          rcases hZ.forth_rel hc hs₁ with ⟨s₂, hs₂, hZs⟩
          exact (ih hZs).mpr (h₂ s₂ hs₂)
      · change strictSucc F₁.coordRel c₁ ⊆ A.truthSet .strict M₁ ↔
          strictSucc F₂.coordRel c₂ ⊆ A.truthSet .strict M₂
        simp only [subset_def, mem_strictSucc]
        constructor
        · intro h₁ s₂ hs₂
          rcases hZ.back_rel hc hs₂ with ⟨s₁, hs₁, hZs⟩
          exact (ih hZs).mp (h₁ s₁ hs₁)
        · intro h₂ s₁ hs₁
          rcases hZ.forth_rel hc hs₁ with ⟨s₂, hs₂, hZs⟩
          exact (ih hZs).mpr (h₂ s₂ hs₂)
  | H A ih =>
      cases sem
      · change relPreimage F₁.coordRel c₁ ⊆ A.truthSet .standard M₁ ↔
          relPreimage F₂.coordRel c₂ ⊆ A.truthSet .standard M₂
        simp only [subset_def, mem_relPreimage]
        constructor
        · intro h₁ s₂ hs₂
          rcases hZ.back_rel_inv hc hs₂ with ⟨s₁, hs₁, hZs⟩
          exact (ih hZs).mp (h₁ s₁ hs₁)
        · intro h₂ s₁ hs₁
          rcases hZ.forth_rel_inv hc hs₁ with ⟨s₂, hs₂, hZs⟩
          exact (ih hZs).mpr (h₂ s₂ hs₂)
      · change strictPred F₁.coordRel c₁ ⊆ A.truthSet .strict M₁ ↔
          strictPred F₂.coordRel c₂ ⊆ A.truthSet .strict M₂
        simp only [subset_def, mem_strictPred]
        constructor
        · intro h₁ s₂ hs₂
          rcases hZ.back_rel_inv hc ⟨hs₂.1, hs₂.2.symm⟩ with ⟨s₁, hs₁, hZs⟩
          exact (ih hZs).mp (h₁ s₁ ⟨hs₁.1, hs₁.2.symm⟩)
        · intro h₂ s₁ hs₁
          rcases hZ.forth_rel_inv hc ⟨hs₁.1, hs₁.2.symm⟩ with ⟨s₂, hs₂, hZs⟩
          exact (ih hZs).mpr (h₂ s₂ ⟨hs₂.1, hs₂.2.symm⟩)

/-- A surjective frame p-morphism $\varphi : \Sigma_1 \to \Sigma_2$ between functional frames is a
surjective coordinate map preserving and reflecting temporal accessibility ($R$ and $R^{-1}$) as
well as functional accessibility ($\mathcal{F}$). -/
structure SurjectiveFramePMorphism {W₁ W₂ : Type u}
    (F₁ : FunctionalFrame W₁) (F₂ : FunctionalFrame W₂) where
  /-- Underlying map on coordinates $\mathrm{Coord}_{\Sigma_1} \to \mathrm{Coord}_{\Sigma_2}$. -/
  toFun : F₁.Coord → F₂.Coord
  /-- Surjectivity of the coordinate map. -/
  surj : Function.Surjective toFun
  /-- Forward preservation of the temporal coordinate relation. -/
  map_rel : ∀ ⦃c₁ s₁ : F₁.Coord⦄, F₁.coordRel c₁ s₁ → F₂.coordRel (toFun c₁) (toFun s₁)
  /-- Backward lifting along the future temporal relation. -/
  back_rel : ∀ ⦃c₁ : F₁.Coord⦄ ⦃s₂ : F₂.Coord⦄,
    F₂.coordRel (toFun c₁) s₂ → ∃ s₁ : F₁.Coord, F₁.coordRel c₁ s₁ ∧ toFun s₁ = s₂
  /-- Backward lifting along the past temporal relation. -/
  back_rel_inv : ∀ ⦃c₁ : F₁.Coord⦄ ⦃s₂ : F₂.Coord⦄,
    F₂.coordRel s₂ (toFun c₁) → ∃ s₁ : F₁.Coord, F₁.coordRel s₁ c₁ ∧ toFun s₁ = s₂
  /-- Forward preservation of functional accessibility. -/
  map_func : ∀ ⦃c₁ s₁ : F₁.Coord⦄,
    s₁ ∈ F₁.fwImage c₁.1 {c₁.2} → toFun s₁ ∈ F₂.fwImage (toFun c₁).1 {(toFun c₁).2}
  /-- Backward lifting of functional accessibility. -/
  back_func : ∀ ⦃c₁ : F₁.Coord⦄ ⦃s₂ : F₂.Coord⦄,
    s₂ ∈ F₂.fwImage (toFun c₁).1 {(toFun c₁).2} →
      ∃ s₁ ∈ F₁.fwImage c₁.1 {c₁.2}, toFun s₁ = s₂

namespace SurjectiveFramePMorphism

variable {W₁ W₂ : Type u} {V : Type*}
  {F₁ : FunctionalFrame W₁} {F₂ : FunctionalFrame W₂}
  (pm : SurjectiveFramePMorphism F₁ F₂)

/-- Pullback of a functional model $\mathcal{M}_2$ along a surjective frame p-morphism $\varphi$,
defined by $h_1(p) := \varphi^{-1}(h_2(p))$. -/
def pullbackModel (M₂ : FunctionalModel F₂ V) : FunctionalModel F₁ V where
  val p := pm.toFun ⁻¹' (M₂.val p)

/-- The graph of a surjective frame p-morphism $\varphi : \Sigma_1 \to \Sigma_2$ is a standard
functional bisimulation between $\varphi^\ast(\mathcal{M}_2)$ and $\mathcal{M}_2$. -/
theorem isFunctionalBisimulation_standard (M₂ : FunctionalModel F₂ V) :
    IsFunctionalBisimulation .standard (pm.pullbackModel M₂) M₂
      (fun c₁ c₂ ↦ pm.toFun c₁ = c₂) where
  nonempty :=
    let ⟨c₁⟩ := F₁.instNonemptyCoord
    ⟨c₁, pm.toFun c₁, rfl⟩
  atoms := by
    intro c₁ c₂ hEq p
    subst hEq
    rfl
  forth_rel := by
    intro c₁ c₂ s₁ hEq hR
    subst hEq
    exact ⟨pm.toFun s₁, pm.map_rel hR, rfl⟩
  back_rel := by
    intro c₁ c₂ s₂ hEq hR
    subst hEq
    exact pm.back_rel hR
  forth_rel_inv := by
    intro c₁ c₂ s₁ hEq hR
    subst hEq
    exact ⟨pm.toFun s₁, pm.map_rel hR, rfl⟩
  back_rel_inv := by
    intro c₁ c₂ s₂ hEq hR
    subst hEq
    exact pm.back_rel_inv hR
  forth_func := by
    intro c₁ c₂ s₁ hEq hs₁
    subst hEq
    exact ⟨pm.toFun s₁, pm.map_func hs₁, rfl⟩
  back_func := by
    intro c₁ c₂ s₂ hEq hs₂
    subst hEq
    exact pm.back_func hs₂

/-- A surjective frame p-morphism preserves frame validity under the standard temporal
interpretation. -/
theorem validInFrame_standard (pm : SurjectiveFramePMorphism F₁ F₂) {A : Formula V}
    (h₁ : A.ValidInFrame .standard F₁) :
    A.ValidInFrame .standard F₂ := by
  intro M₂
  rw [Formula.validInModel_iff_forall]
  intro c₂
  rcases pm.surj c₂ with ⟨c₁, hEq⟩
  have hbisim := (pm.isFunctionalBisimulation_standard M₂).satisfies_iff hEq A
  have hc₁ : c₁ ∈ A.truthSet .standard (pm.pullbackModel M₂) :=
    (Formula.validInModel_iff_forall.mp (h₁ (pm.pullbackModel M₂))) c₁
  exact hbisim.mp hc₁

/-- Any surjective frame p-morphism $\varphi : \Sigma_1 \to \Sigma_2$ induces a surjective frame
p-morphism $\varphi^{\mathrm{RC}} : \Sigma_1^{\mathrm{RC}} \to \Sigma_2^{\mathrm{RC}}$ between
their reflexive closures with the same underlying coordinate map. -/
def reflClosure : SurjectiveFramePMorphism F₁.reflClosure F₂.reflClosure where
  toFun := pm.toFun
  surj := pm.surj
  map_rel := by
    intro c₁ s₁ hR
    rw [FunctionalFrame.reflClosure_coordRel_eq] at hR ⊢
    rcases hR with hR | rfl
    · exact Or.inl (pm.map_rel hR)
    · exact Or.inr rfl
  back_rel := by
    intro c₁ s₂ hR
    rw [FunctionalFrame.reflClosure_coordRel_eq] at hR
    rcases hR with hR | rfl
    · rcases pm.back_rel hR with ⟨s₁, hs₁, hEq⟩
      refine ⟨s₁, ?_, hEq⟩
      rw [FunctionalFrame.reflClosure_coordRel_eq]
      exact Or.inl hs₁
    · refine ⟨c₁, ?_, rfl⟩
      rw [FunctionalFrame.reflClosure_coordRel_eq]
      exact Or.inr rfl
  back_rel_inv := by
    intro c₁ s₂ hR
    rw [FunctionalFrame.reflClosure_coordRel_eq] at hR
    rcases hR with hR | rfl
    · rcases pm.back_rel_inv hR with ⟨s₁, hs₁, hEq⟩
      refine ⟨s₁, ?_, hEq⟩
      rw [FunctionalFrame.reflClosure_coordRel_eq]
      exact Or.inl hs₁
    · refine ⟨c₁, ?_, rfl⟩
      rw [FunctionalFrame.reflClosure_coordRel_eq]
      exact Or.inr rfl
  map_func := pm.map_func
  back_func := pm.back_func

/-- On irreflexive frames $\Sigma_1$ and $\Sigma_2$, a surjective frame p-morphism preserves frame
validity under both the standard and strict temporal interpretations. -/
theorem validInFrame_of_irrefl (pm : SurjectiveFramePMorphism F₁ F₂)
    (hirrefl₁ : ∀ (w : W₁) (t : F₁.T w), ¬ F₁.R w t t)
    (hirrefl₂ : ∀ (w : W₂) (t : F₂.T w), ¬ F₂.R w t t)
    (sem : TemporalSem) {A : Formula V}
    (h₁ : A.ValidInFrame sem F₁) :
    A.ValidInFrame sem F₂ := by
  cases sem
  · exact pm.validInFrame_standard h₁
  · have hstd₁ : A.ValidInFrame .standard F₁ := by
      intro M₁
      change A.truthSet .standard M₁ = univ
      rw [Formula.truthSet_standard_eq_strict_of_irrefl hirrefl₁ M₁ A]
      exact h₁ M₁
    have hstd₂ := pm.validInFrame_standard hstd₁
    intro M₂
    change A.truthSet .strict M₂ = univ
    rw [← Formula.truthSet_standard_eq_strict_of_irrefl hirrefl₂ M₂ A]
    exact hstd₂ M₂

/-- On irreflexive frames $\Sigma_1$ and $\Sigma_2$, a surjective frame p-morphism also preserves
frame validity between their reflexive closures $\Sigma_1^{\mathrm{RC}}$ and
$\Sigma_2^{\mathrm{RC}}$ under both the standard and strict temporal interpretations (Convention
RC). -/
theorem validInFrame_reflClosure_of_irrefl (pm : SurjectiveFramePMorphism F₁ F₂)
    (hirrefl₁ : ∀ (w : W₁) (t : F₁.T w), ¬ F₁.R w t t)
    (hirrefl₂ : ∀ (w : W₂) (t : F₂.T w), ¬ F₂.R w t t)
    (sem : TemporalSem) {A : Formula V}
    (h₁ : A.ValidInFrame sem F₁.reflClosure) :
    A.ValidInFrame sem F₂.reflClosure := by
  cases sem
  · exact pm.reflClosure.validInFrame_standard h₁
  · rw [Formula.validInFrame_strict_reflClosure_iff] at h₁ ⊢
    exact pm.validInFrame_of_irrefl hirrefl₁ hirrefl₂ .strict h₁

end SurjectiveFramePMorphism

/-! ### Observation 1 and Lemma 3.4: Singleton Decomposition and Image-Modal Correspondence -/

namespace FunctionalFrame

variable {W : Type u} {V : Type*} (F : FunctionalFrame W)

/-- Singleton decomposition of aggregate images: for every $X \subseteq T_w$,
$\mathcal{F}_w(X) = \bigcup_{t \in X} \mathcal{F}_w(\{t\})$. -/
theorem fwImage_eq_biUnion_singleton (w : W) (X : Set (F.T w)) :
    F.fwImage w X = ⋃ t ∈ X, F.fwImage w {t} := by
  ext c
  simp

/-- Image-modal correspondence for $\square$:
$\mathrm{toCoord}_w(X) \subseteq h(\square A) \iff \mathcal{F}_w(X) \subseteq h(A)$. -/
theorem toCoord_image_subset_truthSet_box_iff
    {sem : TemporalSem} {M : FunctionalModel F V} {A : Formula V}
    (w : W) (X : Set (F.T w)) :
    F.toCoord w '' X ⊆ A.box.truthSet sem M ↔ F.fwImage w X ⊆ A.truthSet sem M := by
  rw [image_subset_iff, F.fwImage_eq_biUnion_singleton w X, iUnion₂_subset_iff]
  rfl

/-- General strict upper-segment correspondence under `.strict` semantics for any coordinate set
$Y \subseteq \mathrm{Coord}_\Sigma$:
$Y\!\uparrow^\ast \subseteq h(A) \iff Y \subseteq h(G^\ast A)$. -/
theorem setStrictSucc_subset_truthSet_strict_iff
    {M : FunctionalModel F V} {A : Formula V} (Y : Set F.Coord) :
    setStrictSucc F.coordRel Y ⊆ A.truthSet .strict M ↔ Y ⊆ A.G.truthSet .strict M := by
  change (⋃ a ∈ Y, strictSucc F.coordRel a) ⊆ A.truthSet .strict M ↔ _
  rw [iUnion₂_subset_iff]
  rfl

/-- General strict lower-segment correspondence under `.strict` semantics for any coordinate set
$Y \subseteq \mathrm{Coord}_\Sigma$:
$Y\!\downarrow^\ast \subseteq h(A) \iff Y \subseteq h(H^\ast A)$. -/
theorem setStrictPred_subset_truthSet_strict_iff
    {M : FunctionalModel F V} {A : Formula V} (Y : Set F.Coord) :
    setStrictPred F.coordRel Y ⊆ A.truthSet .strict M ↔ Y ⊆ A.H.truthSet .strict M := by
  change (⋃ a ∈ Y, strictPred F.coordRel a) ⊆ A.truthSet .strict M ↔ _
  rw [iUnion₂_subset_iff]
  rfl

/-- General weak upper-segment correspondence under `.strict` semantics for any coordinate set
$Y \subseteq \mathrm{Coord}_\Sigma$:
$Y\!\uparrow \subseteq h(A) \iff Y \subseteq h(A \land G^\ast A)$. -/
theorem setWeakSucc_subset_truthSet_strict_iff
    {M : FunctionalModel F V} {A : Formula V} (Y : Set F.Coord) :
    setWeakSucc F.coordRel Y ⊆ A.truthSet .strict M ↔
      Y ⊆ (A.and A.G).truthSet .strict M := by
  constructor
  · intro h c hc
    rw [Formula.mem_truthSet_and]
    refine ⟨h (mem_setWeakSucc F.coordRel |>.mpr ⟨c, hc, self_mem_weakSucc F.coordRel c⟩), ?_⟩
    intro s hs
    exact h (mem_setWeakSucc F.coordRel |>.mpr ⟨c, hc, Or.inl hs⟩)
  · intro h s hs
    rcases (mem_setWeakSucc F.coordRel).mp hs with ⟨c, hc, hcs⟩
    have hcA := (Formula.mem_truthSet_and).mp (h hc)
    rcases (mem_weakSucc F.coordRel).mp hcs with hR | rfl
    · by_cases hEq : s = c
      · exact hEq ▸ hcA.1
      · exact hcA.2 ⟨hR, hEq⟩
    · exact hcA.1

/-- General weak lower-segment correspondence under `.strict` semantics for any coordinate set
$Y \subseteq \mathrm{Coord}_\Sigma$:
$Y\!\downarrow \subseteq h(A) \iff Y \subseteq h(A \land H^\ast A)$. -/
theorem setWeakPred_subset_truthSet_strict_iff
    {M : FunctionalModel F V} {A : Formula V} (Y : Set F.Coord) :
    setWeakPred F.coordRel Y ⊆ A.truthSet .strict M ↔
      Y ⊆ (A.and A.H).truthSet .strict M := by
  constructor
  · intro h c hc
    rw [Formula.mem_truthSet_and]
    refine ⟨h (mem_setWeakPred F.coordRel |>.mpr ⟨c, hc, self_mem_weakPred F.coordRel c⟩), ?_⟩
    intro s hs
    exact h (mem_setWeakPred F.coordRel |>.mpr ⟨c, hc, Or.inl hs⟩)
  · intro h s hs
    rcases (mem_setWeakPred F.coordRel).mp hs with ⟨c, hc, hcs⟩
    have hcA := (Formula.mem_truthSet_and).mp (h hc)
    rcases (mem_weakPred F.coordRel).mp hcs with hR | rfl
    · by_cases hEq : s = c
      · exact hEq ▸ hcA.1
      · exact hcA.2 ⟨hR, hEq⟩
    · exact hcA.1

/-- Strict upper-segment image-modal correspondence under `.strict` semantics:
$\mathcal{F}_w(X)\!\uparrow^\ast \subseteq h(A) \iff \mathcal{F}_w(X) \subseteq h(G^\ast A)$. -/
theorem setStrictSucc_fwImage_subset_truthSet_strict_iff
    {M : FunctionalModel F V} {A : Formula V} (w : W) (X : Set (F.T w)) :
    setStrictSucc F.coordRel (F.fwImage w X) ⊆ A.truthSet .strict M ↔
      F.fwImage w X ⊆ A.G.truthSet .strict M :=
  F.setStrictSucc_subset_truthSet_strict_iff (F.fwImage w X)

/-- Strict lower-segment image-modal correspondence under `.strict` semantics:
$\mathcal{F}_w(X)\!\downarrow^\ast \subseteq h(A) \iff \mathcal{F}_w(X) \subseteq h(H^\ast A)$. -/
theorem setStrictPred_fwImage_subset_truthSet_strict_iff
    {M : FunctionalModel F V} {A : Formula V} (w : W) (X : Set (F.T w)) :
    setStrictPred F.coordRel (F.fwImage w X) ⊆ A.truthSet .strict M ↔
      F.fwImage w X ⊆ A.H.truthSet .strict M :=
  F.setStrictPred_subset_truthSet_strict_iff (F.fwImage w X)

/-- On irreflexive frames ($\mathsf{sPRE}, \mathsf{sLO}$), for any temporal semantics `sem`,
$\mathcal{F}_w(X)\!\uparrow^\ast \subseteq h(A) \iff \mathcal{F}_w(X) \subseteq h(GA)$. -/
theorem setStrictSucc_fwImage_subset_truthSet_iff
    (hirrefl : ∀ (w : W) (t : F.T w), ¬ F.R w t t)
    {sem : TemporalSem} {M : FunctionalModel F V} {A : Formula V}
    (w : W) (X : Set (F.T w)) :
    setStrictSucc F.coordRel (F.fwImage w X) ⊆ A.truthSet sem M ↔
      F.fwImage w X ⊆ A.G.truthSet sem M := by
  cases sem
  · rw [Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A,
      Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A.G]
    exact F.setStrictSucc_fwImage_subset_truthSet_strict_iff w X
  · exact F.setStrictSucc_fwImage_subset_truthSet_strict_iff w X

/-- On irreflexive frames ($\mathsf{sPRE}, \mathsf{sLO}$), for any temporal semantics `sem`,
$\mathcal{F}_w(X)\!\downarrow^\ast \subseteq h(A) \iff \mathcal{F}_w(X) \subseteq h(HA)$. -/
theorem setStrictPred_fwImage_subset_truthSet_iff
    (hirrefl : ∀ (w : W) (t : F.T w), ¬ F.R w t t)
    {sem : TemporalSem} {M : FunctionalModel F V} {A : Formula V}
    (w : W) (X : Set (F.T w)) :
    setStrictPred F.coordRel (F.fwImage w X) ⊆ A.truthSet sem M ↔
      F.fwImage w X ⊆ A.H.truthSet sem M := by
  cases sem
  · rw [Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A,
      Formula.truthSet_standard_eq_strict_of_irrefl hirrefl M A.H]
    exact F.setStrictPred_fwImage_subset_truthSet_strict_iff w X
  · exact F.setStrictPred_fwImage_subset_truthSet_strict_iff w X

/-- On reflexive frames ($\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}$) under `.standard` semantics,
for any coordinate set $Y \subseteq \mathrm{Coord}_\Sigma$,
$Y\!\uparrow \subseteq h(A) \iff Y \subseteq h(GA)$. -/
theorem setWeakSucc_subset_truthSet_standard_iff
    (hrefl : ∀ (w : W) (t : F.T w), F.R w t t)
    {M : FunctionalModel F V} {A : Formula V} (Y : Set F.Coord) :
    setWeakSucc F.coordRel Y ⊆ A.truthSet .standard M ↔
      Y ⊆ A.G.truthSet .standard M := by
  have hCoordRefl : ∀ c : F.Coord, F.coordRel c c := fun ⟨w, t⟩ ↦ ⟨rfl, hrefl w t⟩
  change (⋃ a ∈ Y, weakSucc F.coordRel a) ⊆ A.truthSet .standard M ↔ _
  rw [iUnion₂_subset_iff]
  refine forall₂_congr fun c _ ↦ ?_
  rw [weakSucc_eq_relImage_of_refl F.coordRel hCoordRefl c]
  rfl

/-- On reflexive frames ($\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}$) under `.standard` semantics,
for any coordinate set $Y \subseteq \mathrm{Coord}_\Sigma$,
$Y\!\downarrow \subseteq h(A) \iff Y \subseteq h(HA)$. -/
theorem setWeakPred_subset_truthSet_standard_iff
    (hrefl : ∀ (w : W) (t : F.T w), F.R w t t)
    {M : FunctionalModel F V} {A : Formula V} (Y : Set F.Coord) :
    setWeakPred F.coordRel Y ⊆ A.truthSet .standard M ↔
      Y ⊆ A.H.truthSet .standard M := by
  have hCoordRefl : ∀ c : F.Coord, F.coordRel c c := fun ⟨w, t⟩ ↦ ⟨rfl, hrefl w t⟩
  change (⋃ a ∈ Y, weakPred F.coordRel a) ⊆ A.truthSet .standard M ↔ _
  rw [iUnion₂_subset_iff]
  refine forall₂_congr fun c _ ↦ ?_
  rw [weakPred_eq_relPreimage_of_refl F.coordRel hCoordRefl c]
  rfl

/-- On reflexive frames ($\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}$) under `.standard` semantics,
$\mathcal{F}_w(X)\!\uparrow \subseteq h(A) \iff \mathcal{F}_w(X) \subseteq h(GA)$. -/
theorem setWeakSucc_fwImage_subset_truthSet_iff
    (hrefl : ∀ (w : W) (t : F.T w), F.R w t t)
    {M : FunctionalModel F V} {A : Formula V} (w : W) (X : Set (F.T w)) :
    setWeakSucc F.coordRel (F.fwImage w X) ⊆ A.truthSet .standard M ↔
      F.fwImage w X ⊆ A.G.truthSet .standard M :=
  F.setWeakSucc_subset_truthSet_standard_iff hrefl (F.fwImage w X)

/-- On reflexive frames ($\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}$) under `.standard` semantics,
$\mathcal{F}_w(X)\!\downarrow \subseteq h(A) \iff \mathcal{F}_w(X) \subseteq h(HA)$. -/
theorem setWeakPred_fwImage_subset_truthSet_iff
    (hrefl : ∀ (w : W) (t : F.T w), F.R w t t)
    {M : FunctionalModel F V} {A : Formula V} (w : W) (X : Set (F.T w)) :
    setWeakPred F.coordRel (F.fwImage w X) ⊆ A.truthSet .standard M ↔
      F.fwImage w X ⊆ A.H.truthSet .standard M :=
  F.setWeakPred_subset_truthSet_standard_iff hrefl (F.fwImage w X)

end FunctionalFrame

end Papers.arxiv_2607_01110
