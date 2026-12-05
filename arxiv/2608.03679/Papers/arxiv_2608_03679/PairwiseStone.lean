module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Filip Jankovec, "The
   pairwise Stone space of an S4 De Morgan algebra", arXiv:2608.03679,
   https://arxiv.org/abs/2608.03679. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03679.Defs
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Separation.Basic

/-!
# Bitopological Spaces, Pairwise Stone Spaces, and $\mathbf{PS4D}$ Frames (`arXiv:2608.03679v1`)

This module defines bitopological spaces, pairwise compactness, pairwise zero-dimensionality,
pairwise Hausdorffness, pairwise Stone spaces, pairwise De Morgan Stone spaces, $\mathbf{PS4D}$
spaces, the lattice `Biclopen₁₂` of $(\tau_1, \delta_2)$-biclopen sets, and pairwise frame
morphisms from Joseph McDonald and Filip Jankovec, *The pairwise Stone space of an S4 De Morgan
algebra* (`arXiv:2608.03679v1`), strictly inside `namespace Papers.«arxiv-2608.03679»`.

## Main declarations

- `Papers.«arxiv-2608.03679».BitopologicalSpace`: a pair of topologies $(\tau_1, \tau_2)$ on a
  carrier type $X$ (without requiring `Nonempty X` so empty prime filter spectra of trivial
  algebras are handled uniformly).
- `Papers.«arxiv-2608.03679».BitopologicalSpace.Bicontinuous`, `BitopHomeomorph`,
  `TwistContinuous`: bitopological continuity, bihomeomorphisms, and twist continuity.
- `Papers.«arxiv-2608.03679».BitopologicalSpace.IsPairwiseCompact`,
  `IsPairwiseZeroDimensional`, `IsPairwiseHausdorff`, `IsPairwiseStoneSpace`: Salbany–Bezhanishvili
  pairwise Stone axioms.
- `Papers.«arxiv-2608.03679».PairwiseDeMorganStoneSpace`, `PS4DSpace`, `relImage`:
  pairwise De Morgan Stone spaces and $\mathbf{PS4D}$ spaces.
- `Papers.«arxiv-2608.03679».Biclopen₁₂`, `PairwiseDMFrameHom`, `PS4DFrameHom`:
  $(\tau_1, \delta_2)$-biclopen subsets and bicontinuous frame morphisms.

## Source correspondence

Formalizes Section 3.1 (Definitions 3.1 and 3.4, Remark 3.2), Definition 3.9
(`\label{pairwise S4 De Morgan space}`), Definition 4.5 (`\label{parwise frame homomorphism}`),
and Definitions 4.12 and 4.14 (`\label{pairwise de morgan stone space}`) of
`main.tex` (`arXiv:2608.03679v1`).
-/

public section

namespace Papers.arxiv_2608_03679

/-! ### Bitopological spaces and basic topological accessors -/

/-- A **bitopological space** $\langle X; \tau_1, \tau_2 \rangle$ consists of a carrier type $X$
equipped with two topologies `top₁` and `top₂`. Unlike the informal presentation, `Nonempty X` is
not assumed so that empty spectra of trivial one-element algebras are covered uniformly. -/
@[ext]
structure BitopologicalSpace (X : Type*) where
  /-- First topology $\tau_1$ on $X$. -/
  top₁ : TopologicalSpace X
  /-- Second topology $\tau_2$ on $X$. -/
  top₂ : TopologicalSpace X

namespace BitopologicalSpace

variable {X Y Z : Type*}

/-- Membership in the first topology $\tau_1$ of a bitopological space. -/
@[expose] def IsOpen₁ (B : BitopologicalSpace X) (U : Set X) : Prop :=
  @IsOpen X B.top₁ U

/-- Membership in the second topology $\tau_2$ of a bitopological space. -/
@[expose] def IsOpen₂ (B : BitopologicalSpace X) (U : Set X) : Prop :=
  @IsOpen X B.top₂ U

/-- Membership in the $\tau_1$-closed sets $\delta_1$ of a bitopological space. -/
@[expose] def IsClosed₁ (B : BitopologicalSpace X) (F : Set X) : Prop :=
  @IsClosed X B.top₁ F

/-- Membership in the $\tau_2$-closed sets $\delta_2$ of a bitopological space. -/
@[expose] def IsClosed₂ (B : BitopologicalSpace X) (F : Set X) : Prop :=
  @IsClosed X B.top₂ F

/-- Compactness with respect to the first topology $\tau_1$. -/
@[expose] def IsCompact₁ (B : BitopologicalSpace X) (K : Set X) : Prop :=
  @IsCompact X B.top₁ K

/-- Compactness with respect to the second topology $\tau_2$. -/
@[expose] def IsCompact₂ (B : BitopologicalSpace X) (K : Set X) : Prop :=
  @IsCompact X B.top₂ K

/-- A subset $U \subseteq X$ is **$ (\tau_1, \delta_2)$-biclopen** if
$U \in \tau_1 \cap \delta_2$. -/
@[expose] def IsBiclopen₁₂ (B : BitopologicalSpace X) (U : Set X) : Prop :=
  B.IsOpen₁ U ∧ B.IsClosed₂ U

/-- A subset $U \subseteq X$ is **$ (\delta_1, \tau_2)$-biclopen** if
$U \in \delta_1 \cap \tau_2$. -/
@[expose] def IsBiclopen₂₁ (B : BitopologicalSpace X) (U : Set X) : Prop :=
  B.IsClosed₁ U ∧ B.IsOpen₂ U

section AccessorAPI

variable {B : BitopologicalSpace X}

lemma isOpen₁_def (U : Set X) : B.IsOpen₁ U = @IsOpen X B.top₁ U := rfl
lemma isOpen₂_def (U : Set X) : B.IsOpen₂ U = @IsOpen X B.top₂ U := rfl
lemma isClosed₁_def (F : Set X) : B.IsClosed₁ F = @IsClosed X B.top₁ F := rfl
lemma isClosed₂_def (F : Set X) : B.IsClosed₂ F = @IsClosed X B.top₂ F := rfl
lemma isCompact₁_def (K : Set X) : B.IsCompact₁ K = @IsCompact X B.top₁ K := rfl
lemma isCompact₂_def (K : Set X) : B.IsCompact₂ K = @IsCompact X B.top₂ K := rfl

lemma isBiclopen₁₂_iff {U : Set X} :
    B.IsBiclopen₁₂ U ↔ B.IsOpen₁ U ∧ B.IsClosed₂ U := Iff.rfl

lemma isBiclopen₂₁_iff {U : Set X} :
    B.IsBiclopen₂₁ U ↔ B.IsClosed₁ U ∧ B.IsOpen₂ U := Iff.rfl

@[simp] lemma isOpen₁_empty : B.IsOpen₁ ∅ := @isOpen_empty X B.top₁
@[simp] lemma isOpen₁_univ : B.IsOpen₁ Set.univ := @isOpen_univ X B.top₁
@[simp] lemma isOpen₂_empty : B.IsOpen₂ ∅ := @isOpen_empty X B.top₂
@[simp] lemma isOpen₂_univ : B.IsOpen₂ Set.univ := @isOpen_univ X B.top₂
@[simp] lemma isClosed₁_empty : B.IsClosed₁ ∅ := @isClosed_empty X B.top₁
@[simp] lemma isClosed₁_univ : B.IsClosed₁ Set.univ := @isClosed_univ X B.top₁
@[simp] lemma isClosed₂_empty : B.IsClosed₂ ∅ := @isClosed_empty X B.top₂
@[simp] lemma isClosed₂_univ : B.IsClosed₂ Set.univ := @isClosed_univ X B.top₂
@[simp] lemma isBiclopen₁₂_empty : B.IsBiclopen₁₂ ∅ := ⟨isOpen₁_empty, isClosed₂_empty⟩
@[simp] lemma isBiclopen₁₂_univ : B.IsBiclopen₁₂ Set.univ := ⟨isOpen₁_univ, isClosed₂_univ⟩
@[simp] lemma isBiclopen₂₁_empty : B.IsBiclopen₂₁ ∅ := ⟨isClosed₁_empty, isOpen₂_empty⟩
@[simp] lemma isBiclopen₂₁_univ : B.IsBiclopen₂₁ Set.univ := ⟨isClosed₁_univ, isOpen₂_univ⟩

lemma IsOpen₁.inter {U V : Set X} (hU : B.IsOpen₁ U) (hV : B.IsOpen₁ V) :
    B.IsOpen₁ (U ∩ V) := by
  let _ := B.top₁
  exact _root_.IsOpen.inter hU hV

lemma IsOpen₁.union {U V : Set X} (hU : B.IsOpen₁ U) (hV : B.IsOpen₁ V) :
    B.IsOpen₁ (U ∪ V) := by
  let _ := B.top₁
  exact _root_.IsOpen.union hU hV

lemma IsOpen₁.sUnion {S : Set (Set X)} (hS : ∀ U ∈ S, B.IsOpen₁ U) :
    B.IsOpen₁ (⋃₀ S) := by
  let _ := B.top₁
  exact isOpen_sUnion hS

lemma IsOpen₂.inter {U V : Set X} (hU : B.IsOpen₂ U) (hV : B.IsOpen₂ V) :
    B.IsOpen₂ (U ∩ V) := by
  let _ := B.top₂
  exact _root_.IsOpen.inter hU hV

lemma IsOpen₂.union {U V : Set X} (hU : B.IsOpen₂ U) (hV : B.IsOpen₂ V) :
    B.IsOpen₂ (U ∪ V) := by
  let _ := B.top₂
  exact _root_.IsOpen.union hU hV

lemma IsOpen₂.sUnion {S : Set (Set X)} (hS : ∀ U ∈ S, B.IsOpen₂ U) :
    B.IsOpen₂ (⋃₀ S) := by
  let _ := B.top₂
  exact isOpen_sUnion hS

lemma IsClosed₁.inter {F G : Set X} (hF : B.IsClosed₁ F) (hG : B.IsClosed₁ G) :
    B.IsClosed₁ (F ∩ G) := by
  let _ := B.top₁
  exact _root_.IsClosed.inter hF hG

lemma IsClosed₁.union {F G : Set X} (hF : B.IsClosed₁ F) (hG : B.IsClosed₁ G) :
    B.IsClosed₁ (F ∪ G) := by
  let _ := B.top₁
  exact _root_.IsClosed.union hF hG

lemma IsClosed₂.inter {F G : Set X} (hF : B.IsClosed₂ F) (hG : B.IsClosed₂ G) :
    B.IsClosed₂ (F ∩ G) := by
  let _ := B.top₂
  exact _root_.IsClosed.inter hF hG

lemma IsClosed₂.union {F G : Set X} (hF : B.IsClosed₂ F) (hG : B.IsClosed₂ G) :
    B.IsClosed₂ (F ∪ G) := by
  let _ := B.top₂
  exact _root_.IsClosed.union hF hG

lemma IsBiclopen₁₂.inter {U V : Set X} (hU : B.IsBiclopen₁₂ U) (hV : B.IsBiclopen₁₂ V) :
    B.IsBiclopen₁₂ (U ∩ V) := ⟨hU.1.inter hV.1, hU.2.inter hV.2⟩

lemma IsBiclopen₁₂.union {U V : Set X} (hU : B.IsBiclopen₁₂ U) (hV : B.IsBiclopen₁₂ V) :
    B.IsBiclopen₁₂ (U ∪ V) := ⟨hU.1.union hV.1, hU.2.union hV.2⟩

lemma IsBiclopen₂₁.inter {U V : Set X} (hU : B.IsBiclopen₂₁ U) (hV : B.IsBiclopen₂₁ V) :
    B.IsBiclopen₂₁ (U ∩ V) := ⟨hU.1.inter hV.1, hU.2.inter hV.2⟩

lemma IsBiclopen₂₁.union {U V : Set X} (hU : B.IsBiclopen₂₁ U) (hV : B.IsBiclopen₂₁ V) :
    B.IsBiclopen₂₁ (U ∪ V) := ⟨hU.1.union hV.1, hU.2.union hV.2⟩

@[simp] lemma isOpen₁_compl_iff {U : Set X} : B.IsOpen₁ Uᶜ ↔ B.IsClosed₁ U := by
  let _ := B.top₁
  exact isOpen_compl_iff

@[simp] lemma isClosed₁_compl_iff {U : Set X} : B.IsClosed₁ Uᶜ ↔ B.IsOpen₁ U := by
  let _ := B.top₁
  exact isClosed_compl_iff

@[simp] lemma isOpen₂_compl_iff {U : Set X} : B.IsOpen₂ Uᶜ ↔ B.IsClosed₂ U := by
  let _ := B.top₂
  exact isOpen_compl_iff

@[simp] lemma isClosed₂_compl_iff {U : Set X} : B.IsClosed₂ Uᶜ ↔ B.IsOpen₂ U := by
  let _ := B.top₂
  exact isClosed_compl_iff

@[simp] lemma isBiclopen₁₂_compl_iff {U : Set X} :
    B.IsBiclopen₁₂ Uᶜ ↔ B.IsBiclopen₂₁ U := by
  simp [isBiclopen₁₂_iff, isBiclopen₂₁_iff]

@[simp] lemma isBiclopen₂₁_compl_iff {U : Set X} :
    B.IsBiclopen₂₁ Uᶜ ↔ B.IsBiclopen₁₂ U := by
  simp [isBiclopen₁₂_iff, isBiclopen₂₁_iff]

end AccessorAPI

/-! ### Continuity, bihomeomorphisms, and twist continuity -/

/-- A function $f : X \to Y$ between bitopological spaces is **bicontinuous** if it is
continuous from $(X, \tau_1)$ to $(Y, \tau'_1)$ and from $(X, \tau_2)$ to $(Y, \tau'_2)$. -/
@[expose] def Bicontinuous (B₁ : BitopologicalSpace X) (B₂ : BitopologicalSpace Y)
    (f : X → Y) : Prop :=
  @Continuous X Y B₁.top₁ B₂.top₁ f ∧ @Continuous X Y B₁.top₂ B₂.top₂ f

lemma bicontinuous_def (B₁ : BitopologicalSpace X) (B₂ : BitopologicalSpace Y) (f : X → Y) :
    Bicontinuous B₁ B₂ f ↔
      @Continuous X Y B₁.top₁ B₂.top₁ f ∧ @Continuous X Y B₁.top₂ B₂.top₂ f :=
  Iff.rfl

lemma Bicontinuous.id (B : BitopologicalSpace X) : Bicontinuous B B id :=
  ⟨@continuous_id X B.top₁, @continuous_id X B.top₂⟩

lemma Bicontinuous.comp {B₁ : BitopologicalSpace X} {B₂ : BitopologicalSpace Y}
    {B₃ : BitopologicalSpace Z} {g : Y → Z} {f : X → Y}
    (hg : Bicontinuous B₂ B₃ g) (hf : Bicontinuous B₁ B₂ f) :
    Bicontinuous B₁ B₃ (g ∘ f) := by
  refine ⟨?_, ?_⟩
  · let _ := B₁.top₁; let _ := B₂.top₁; let _ := B₃.top₁
    exact hg.1.comp hf.1
  · let _ := B₁.top₂; let _ := B₂.top₂; let _ := B₃.top₂
    exact hg.2.comp hf.2

lemma Bicontinuous.isOpen₁_preimage {B₁ : BitopologicalSpace X} {B₂ : BitopologicalSpace Y}
    {f : X → Y} (hf : Bicontinuous B₁ B₂ f) {U : Set Y} (hU : B₂.IsOpen₁ U) :
    B₁.IsOpen₁ (f ⁻¹' U) :=
  @Continuous.isOpen_preimage X Y B₁.top₁ B₂.top₁ f hf.1 U hU

lemma Bicontinuous.isOpen₂_preimage {B₁ : BitopologicalSpace X} {B₂ : BitopologicalSpace Y}
    {f : X → Y} (hf : Bicontinuous B₁ B₂ f) {U : Set Y} (hU : B₂.IsOpen₂ U) :
    B₁.IsOpen₂ (f ⁻¹' U) :=
  @Continuous.isOpen_preimage X Y B₁.top₂ B₂.top₂ f hf.2 U hU

lemma Bicontinuous.isClosed₂_preimage {B₁ : BitopologicalSpace X} {B₂ : BitopologicalSpace Y}
    {f : X → Y} (hf : Bicontinuous B₁ B₂ f) {F : Set Y} (hF : B₂.IsClosed₂ F) :
    B₁.IsClosed₂ (f ⁻¹' F) :=
  isOpen₂_compl_iff.mp (hf.isOpen₂_preimage (isOpen₂_compl_iff.mpr hF))

lemma Bicontinuous.isBiclopen₁₂_preimage {B₁ : BitopologicalSpace X} {B₂ : BitopologicalSpace Y}
    {f : X → Y} (hf : Bicontinuous B₁ B₂ f) {U : Set Y} (hU : B₂.IsBiclopen₁₂ U) :
    B₁.IsBiclopen₁₂ (f ⁻¹' U) :=
  ⟨hf.isOpen₁_preimage hU.1, hf.isClosed₂_preimage hU.2⟩

/-- A **bihomeomorphism** between bitopological spaces $B_1$ and $B_2$ is a bijection whose
forward and inverse maps are both bicontinuous. -/
@[ext]
structure BitopHomeomorph (B₁ : BitopologicalSpace X) (B₂ : BitopologicalSpace Y)
    extends X ≃ Y where
  /-- Forward map is bicontinuous. -/
  bicontinuous_toFun : Bicontinuous B₁ B₂ toFun
  /-- Inverse map is bicontinuous. -/
  bicontinuous_invFun : Bicontinuous B₂ B₁ invFun

namespace BitopHomeomorph

variable {B₁ : BitopologicalSpace X} {B₂ : BitopologicalSpace Y} {B₃ : BitopologicalSpace Z}

/-- `EquivLike` instance for bihomeomorphisms. -/
instance instEquivLike : EquivLike (BitopHomeomorph B₁ B₂) X Y where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h h' := by
    obtain ⟨⟨_, _, _, _⟩, _, _⟩ := f
    obtain ⟨⟨_, _, _, _⟩, _, _⟩ := g
    congr

@[simp]
lemma coe_toEquiv (e : BitopHomeomorph B₁ B₂) : ⇑e.toEquiv = e := rfl

variable (B₁) in
/-- Reflexive (identity) bihomeomorphism. -/
@[expose] protected def refl : BitopHomeomorph B₁ B₁ where
  toEquiv := Equiv.refl X
  bicontinuous_toFun := Bicontinuous.id B₁
  bicontinuous_invFun := Bicontinuous.id B₁

@[simp]
lemma refl_apply (x : X) : BitopHomeomorph.refl B₁ x = x := rfl

/-- Inverse of a bihomeomorphism. -/
@[expose] protected def symm (e : BitopHomeomorph B₁ B₂) : BitopHomeomorph B₂ B₁ where
  toEquiv := e.toEquiv.symm
  bicontinuous_toFun := e.bicontinuous_invFun
  bicontinuous_invFun := e.bicontinuous_toFun

@[simp] lemma symm_apply_apply (e : BitopHomeomorph B₁ B₂) (x : X) : e.symm (e x) = x :=
  e.left_inv x

@[simp] lemma apply_symm_apply (e : BitopHomeomorph B₁ B₂) (y : Y) : e (e.symm y) = y :=
  e.right_inv y

/-- Composition of bihomeomorphisms. -/
@[expose] protected def trans (e₁ : BitopHomeomorph B₁ B₂) (e₂ : BitopHomeomorph B₂ B₃) :
    BitopHomeomorph B₁ B₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  bicontinuous_toFun := e₂.bicontinuous_toFun.comp e₁.bicontinuous_toFun
  bicontinuous_invFun := e₁.bicontinuous_invFun.comp e₂.bicontinuous_invFun

end BitopHomeomorph

/-- A self-map $g : X \to X$ on a bitopological space $(X; \tau_1, \tau_2)$ is
**twist continuous** if $g^{-1}[U] \in \tau_2$ for all $U \in \tau_1$ and $g^{-1}[U] \in \tau_1$
for all $U \in \tau_2$. -/
@[expose] def TwistContinuous (B : BitopologicalSpace X) (g : X → X) : Prop :=
  @Continuous X X B.top₂ B.top₁ g ∧ @Continuous X X B.top₁ B.top₂ g

lemma twistContinuous_iff {B : BitopologicalSpace X} {g : X → X} :
    B.TwistContinuous g ↔
      (∀ U : Set X, B.IsOpen₁ U → B.IsOpen₂ (g ⁻¹' U)) ∧
      (∀ U : Set X, B.IsOpen₂ U → B.IsOpen₁ (g ⁻¹' U)) :=
  ⟨fun h ↦ ⟨fun U hU ↦ @Continuous.isOpen_preimage X X B.top₂ B.top₁ g h.1 U hU,
      fun U hU ↦ @Continuous.isOpen_preimage X X B.top₁ B.top₂ g h.2 U hU⟩,
    fun h ↦ ⟨(@continuous_def X X B.top₂ B.top₁ g).mpr h.1,
      (@continuous_def X X B.top₁ B.top₂ g).mpr h.2⟩⟩

lemma TwistContinuous.isOpen₂_preimage {B : BitopologicalSpace X} {g : X → X}
    (hg : B.TwistContinuous g) {U : Set X} (hU : B.IsOpen₁ U) :
    B.IsOpen₂ (g ⁻¹' U) :=
  @Continuous.isOpen_preimage X X B.top₂ B.top₁ g hg.1 U hU

lemma TwistContinuous.isOpen₁_preimage {B : BitopologicalSpace X} {g : X → X}
    (hg : B.TwistContinuous g) {U : Set X} (hU : B.IsOpen₂ U) :
    B.IsOpen₁ (g ⁻¹' U) :=
  @Continuous.isOpen_preimage X X B.top₁ B.top₂ g hg.2 U hU

lemma TwistContinuous.isClosed₁_preimage {B : BitopologicalSpace X} {g : X → X}
    (hg : B.TwistContinuous g) {F : Set X} (hF : B.IsClosed₂ F) :
    B.IsClosed₁ (g ⁻¹' F) :=
  isOpen₁_compl_iff.mp (hg.isOpen₁_preimage (isOpen₂_compl_iff.mpr hF))

lemma TwistContinuous.isClosed₂_preimage {B : BitopologicalSpace X} {g : X → X}
    (hg : B.TwistContinuous g) {F : Set X} (hF : B.IsClosed₁ F) :
    B.IsClosed₂ (g ⁻¹' F) :=
  isOpen₂_compl_iff.mp (hg.isOpen₂_preimage (isOpen₁_compl_iff.mpr hF))

/-- For a twist continuous map $g$, the complement preimage $U^* = (g^{-1}[U])^c$ of a
$(\tau_1, \delta_2)$-biclopen set $U$ is again $(\tau_1, \delta_2)$-biclopen. -/
lemma TwistContinuous.isBiclopen₁₂_preimage_compl {B : BitopologicalSpace X} {g : X → X}
    (hg : B.TwistContinuous g) {U : Set X} (hU : B.IsBiclopen₁₂ U) :
    B.IsBiclopen₁₂ (g ⁻¹' U)ᶜ :=
  ⟨isOpen₁_compl_iff.mpr (hg.isClosed₁_preimage hU.2),
    isClosed₂_compl_iff.mpr (hg.isOpen₂_preimage hU.1)⟩

/-! ### Pairwise Stone spaces -/

/-- A bitopological space $(X; \tau_1, \tau_2)$ is **pairwise compact** if every cover of $X$ by
sets in $\tau_1 \cup \tau_2$ admits a finite subcover. -/
@[expose] def IsPairwiseCompact (B : BitopologicalSpace X) : Prop :=
  ∀ S : Set (Set X), (∀ U ∈ S, B.IsOpen₁ U ∨ B.IsOpen₂ U) → Set.univ ⊆ ⋃₀ S →
    ∃ T ⊆ S, T.Finite ∧ Set.univ ⊆ ⋃₀ T

/-- Indexed finite-subcover elimination principle for pairwise compact spaces. -/
lemma IsPairwiseCompact.elim_finite_subcover {B : BitopologicalSpace X}
    (hB : B.IsPairwiseCompact) {ι : Type*} (U : ι → Set X)
    (hU : ∀ i : ι, B.IsOpen₁ (U i) ∨ B.IsOpen₂ (U i)) (hcov : Set.univ ⊆ ⋃ i, U i) :
    ∃ s : Finset ι, Set.univ ⊆ ⋃ i ∈ s, U i := by
  classical
  have hcov' : Set.univ ⊆ ⋃₀ (Set.range U) := by
    simpa [Set.sUnion_range] using hcov
  obtain ⟨T, hTS, hTfin, hTcov⟩ := hB (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hU i) hcov'
  have hidx : ∀ u ∈ T, ∃ i : ι, U i = u := fun u hu ↦ hTS hu
  choose idx hidx_eq using hidx
  refine ⟨hTfin.toFinset.attach.image (fun u ↦ idx u.1 (hTfin.mem_toFinset.mp u.2)), ?_⟩
  intro x hx
  obtain ⟨u, huT, hxu⟩ := hTcov hx
  refine Set.mem_iUnion.mpr ⟨idx u huT, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨⟨u, hTfin.mem_toFinset.mpr huT⟩, Finset.mem_attach _ _, rfl⟩
  · simpa [hidx_eq u huT] using hxu

/-- A bitopological space $(X; \tau_1, \tau_2)$ is **pairwise zero-dimensional** if
$\beta_1 = \tau_1 \cap \delta_2$ is a basis for $\tau_1$ and $\beta_2 = \tau_2 \cap \delta_1$ is a
basis for $\tau_2$. -/
@[expose] def IsPairwiseZeroDimensional (B : BitopologicalSpace X) : Prop :=
  @TopologicalSpace.IsTopologicalBasis X B.top₁ {U : Set X | B.IsBiclopen₁₂ U} ∧
    @TopologicalSpace.IsTopologicalBasis X B.top₂ {V : Set X | B.IsBiclopen₂₁ V}

/-- A bitopological space $(X; \tau_1, \tau_2)$ is **pairwise Hausdorff** (in the sense of
Salbany and Bezhanishvili et al.) if any two distinct points $x \neq y$ can be separated by
disjoint sets $U \in \tau_1$ and $V \in \tau_2$ with either $x \in U, y \in V$ or
$y \in U, x \in V$. -/
@[expose] def IsPairwiseHausdorff (B : BitopologicalSpace X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    ∃ U V : Set X, B.IsOpen₁ U ∧ B.IsOpen₂ V ∧ Disjoint U V ∧
      ((x ∈ U ∧ y ∈ V) ∨ (y ∈ U ∧ x ∈ V))

/-- Kelly's strong (asymmetric) pairwise Hausdorff condition requiring $x \in U \in \tau_1$ and
$y \in V \in \tau_2$ for every ordered pair of distinct points $x \neq y$. -/
@[expose] def IsStrongPairwiseHausdorff (B : BitopologicalSpace X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    ∃ U V : Set X, B.IsOpen₁ U ∧ B.IsOpen₂ V ∧ Disjoint U V ∧ x ∈ U ∧ y ∈ V

/-- Every strongly pairwise Hausdorff bitopological space is pairwise Hausdorff. -/
lemma IsStrongPairwiseHausdorff.isPairwiseHausdorff {B : BitopologicalSpace X}
    (hh : B.IsStrongPairwiseHausdorff) : B.IsPairwiseHausdorff :=
  fun _ _ hne ↦
    let ⟨U, V, hU, hV, hdisj, hx, hy⟩ := hh hne
    ⟨U, V, hU, hV, hdisj, Or.inl ⟨hx, hy⟩⟩

/-- A **pairwise Stone space** is a bitopological space that is pairwise compact, pairwise
zero-dimensional, and pairwise Hausdorff. -/
structure IsPairwiseStoneSpace (B : BitopologicalSpace X) : Prop where
  /-- Pairwise compactness. -/
  pairwiseCompact : B.IsPairwiseCompact
  /-- Pairwise zero-dimensionality. -/
  pairwiseZeroDimensional : B.IsPairwiseZeroDimensional
  /-- Pairwise Hausdorff separation. -/
  pairwiseHausdorff : B.IsPairwiseHausdorff

end BitopologicalSpace

/-! ### Relational images, pairwise De Morgan Stone spaces, and $\mathbf{PS4D}$ spaces -/

section PS4DSpaces

variable {X Y Z : Type*}

/-- Forward image $R[U] := \{y \in X \mid \exists x \in U,\, R\,x\,y\}$ of a subset $U$ under a
binary relation $R$. -/
@[expose] def relImage (R : X → X → Prop) (U : Set X) : Set X :=
  {y : X | ∃ x ∈ U, R x y}

lemma relImage_def (R : X → X → Prop) (U : Set X) :
    relImage R U = {y : X | ∃ x ∈ U, R x y} := rfl

@[simp, grind =]
lemma mem_relImage_iff {R : X → X → Prop} {U : Set X} {y : X} :
    y ∈ relImage R U ↔ ∃ x ∈ U, R x y := Iff.rfl

@[simp] lemma relImage_empty (R : X → X → Prop) : relImage R ∅ = ∅ := by ext; simp

@[simp] lemma relImage_union (R : X → X → Prop) (U V : Set X) :
    relImage R (U ∪ V) = relImage R U ∪ relImage R V := by
  ext y
  simp only [mem_relImage_iff, Set.mem_union]
  exact
    ⟨fun ⟨x, hx, hxy⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hxy⟩) (fun h ↦ Or.inr ⟨x, h, hxy⟩),
      fun h ↦ h.elim (fun ⟨x, hx, hxy⟩ ↦ ⟨x, Or.inl hx, hxy⟩)
        (fun ⟨x, hx, hxy⟩ ↦ ⟨x, Or.inr hx, hxy⟩)⟩

lemma subset_relImage_of_refl {R : X → X → Prop} (hR : Std.Refl R) (U : Set X) :
    U ⊆ relImage R U :=
  fun x hx ↦ ⟨x, hx, hR.refl x⟩

lemma relImage_relImage_subset_of_trans {R : X → X → Prop} (hR : IsTrans X R) (U : Set X) :
    relImage R (relImage R U) ⊆ relImage R U := by
  rintro y ⟨w, ⟨z, hz, hzw⟩, hwy⟩
  exact ⟨z, hz, hR.trans z w y hzw hwy⟩

/-- A **pairwise De Morgan Stone space** $\langle X; g, \tau_1, \tau_2 \rangle$ is a pairwise
Stone space equipped with a twist continuous involution $g : X \to X$. -/
structure PairwiseDeMorganStoneSpace (B : BitopologicalSpace X) (g : X → X) : Prop where
  /-- Underlying pairwise Stone space axioms. -/
  isPairwiseStone : B.IsPairwiseStoneSpace
  /-- Twist continuity of the involution $g$. -/
  twistContinuous_g : B.TwistContinuous g
  /-- Involutivity $g(g(x)) = x$. -/
  involutive_g : Function.Involutive g

/-- A **pairwise S4 De Morgan Stone space** (**$\mathbf{PS4D}$-space**)
$\langle X; g, R, \tau_1, \tau_2 \rangle$ is a pairwise De Morgan Stone space equipped with a
reflexive and transitive relation $R$ such that $(\tau_1, \delta_2)$-biclopen sets are closed under
$R[-]$ and non-related pairs $(x, y) \notin R$ are separated by some
$U \in \tau_1 \cap \delta_2$. -/
structure PS4DSpace (B : BitopologicalSpace X) (g : X → X) (R : X → X → Prop) : Prop
    extends PairwiseDeMorganStoneSpace B g where
  /-- Reflexivity of $R$. -/
  refl_R : Std.Refl R
  /-- Transitivity of $R$. -/
  trans_R : IsTrans X R
  /-- Closure of $(\tau_1, \delta_2)$-biclopen sets under $R[-]$. -/
  relImage_biclopen : ∀ ⦃U : Set X⦄, B.IsBiclopen₁₂ U → B.IsBiclopen₁₂ (relImage R U)
  /-- Separation axiom: $\neg R\,x\,y$ implies $\exists U \in \tau_1 \cap \delta_2$ with
  $x \in U$ and $y \notin R[U]$. -/
  sep_not_rel : ∀ ⦃x y : X⦄, ¬ R x y →
    ∃ U : Set X, B.IsBiclopen₁₂ U ∧ x ∈ U ∧ y ∉ relImage R U

/-! ### $(\tau_1, \delta_2)$-biclopen subsets and pairwise frame morphisms -/

/-- The bounded distributive lattice `Biclopen₁₂ B` of $(\tau_1, \delta_2)$-biclopen subsets of a
bitopological space $B$. -/
@[ext]
structure Biclopen₁₂ (B : BitopologicalSpace X) where
  /-- Underlying subset of $X$. -/
  carrier : Set X
  /-- Openness in $\tau_1$. -/
  isOpen₁' : B.IsOpen₁ carrier
  /-- Closedness in $\tau_2$. -/
  isClosed₂' : B.IsClosed₂ carrier

namespace Biclopen₁₂

variable {B : BitopologicalSpace X}

/-- `SetLike` instance viewing a `Biclopen₁₂ B` element as a subset of `X`. -/
instance instSetLike : SetLike (Biclopen₁₂ B) X where
  coe U := U.carrier
  coe_injective U V h := by cases U; cases V; congr

/-- Partial order on `Biclopen₁₂ B` ordered by subset inclusion. -/
instance instPartialOrder : PartialOrder (Biclopen₁₂ B) :=
  .ofSetLike (Biclopen₁₂ B)

lemma isOpen₁ (U : Biclopen₁₂ B) : B.IsOpen₁ (U : Set X) := U.isOpen₁'
lemma isClosed₂ (U : Biclopen₁₂ B) : B.IsClosed₂ (U : Set X) := U.isClosed₂'
lemma isBiclopen₁₂ (U : Biclopen₁₂ B) : B.IsBiclopen₁₂ (U : Set X) := ⟨U.isOpen₁', U.isClosed₂'⟩

@[simp]
lemma mem_mk {s : Set X} {h₁ : B.IsOpen₁ s} {h₂ : B.IsClosed₂ s} {x : X} :
    x ∈ (⟨s, h₁, h₂⟩ : Biclopen₁₂ B) ↔ x ∈ s := Iff.rfl

/-- Binary join (`∪`) on `Biclopen₁₂ B`. -/
instance instMax : Max (Biclopen₁₂ B) where
  max U V := ⟨(U : Set X) ∪ V, U.isOpen₁'.union V.isOpen₁', U.isClosed₂'.union V.isClosed₂'⟩

/-- Binary meet (`∩`) on `Biclopen₁₂ B`. -/
instance instMin : Min (Biclopen₁₂ B) where
  min U V := ⟨(U : Set X) ∩ V, U.isOpen₁'.inter V.isOpen₁', U.isClosed₂'.inter V.isClosed₂'⟩

/-- Top element (`Set.univ`) of `Biclopen₁₂ B`. -/
instance instTop : Top (Biclopen₁₂ B) where
  top := ⟨Set.univ, BitopologicalSpace.isOpen₁_univ, BitopologicalSpace.isClosed₂_univ⟩

/-- Bottom element (`∅`) of `Biclopen₁₂ B`. -/
instance instBot : Bot (Biclopen₁₂ B) where
  bot := ⟨∅, BitopologicalSpace.isOpen₁_empty, BitopologicalSpace.isClosed₂_empty⟩

/-- Distributive lattice structure on `Biclopen₁₂ B`. -/
instance instDistribLattice : DistribLattice (Biclopen₁₂ B) :=
  SetLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Bounded order structure on `Biclopen₁₂ B`. -/
instance instBoundedOrder : BoundedOrder (Biclopen₁₂ B) :=
  BoundedOrder.lift ((↑) : _ → Set X) (fun _ _ ↦ id) rfl rfl

/-- `Biclopen₁₂ B` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Biclopen₁₂ B) := ⟨⊥⟩

@[simp] lemma coe_sup (U V : Biclopen₁₂ B) : ((U ⊔ V : Biclopen₁₂ B) : Set X) = ↑U ∪ ↑V := rfl
@[simp] lemma coe_inf (U V : Biclopen₁₂ B) : ((U ⊓ V : Biclopen₁₂ B) : Set X) = ↑U ∩ ↑V := rfl
@[simp] lemma coe_top : ((⊤ : Biclopen₁₂ B) : Set X) = Set.univ := rfl
@[simp] lemma coe_bot : ((⊥ : Biclopen₁₂ B) : Set X) = ∅ := rfl

@[simp] lemma mem_sup_iff {U V : Biclopen₁₂ B} {x : X} : x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl
@[simp] lemma mem_inf_iff {U V : Biclopen₁₂ B} {x : X} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
@[simp] lemma mem_top {x : X} : x ∈ (⊤ : Biclopen₁₂ B) := trivial
@[simp] lemma notMem_bot {x : X} : x ∉ (⊥ : Biclopen₁₂ B) := False.elim

end Biclopen₁₂

/-- A **bicontinuous frame morphism** between pairwise De Morgan Stone spaces is a
bicontinuous map $f : X \to Y$ commuting with the involutions ($f(g_1(x)) = g_2(f(x))$). -/
structure PairwiseDMFrameHom (B₁ : BitopologicalSpace X) (g₁ : X → X)
    (B₂ : BitopologicalSpace Y) (g₂ : Y → Y) where
  /-- Underlying map $X \to Y$. -/
  toFun : X → Y
  /-- Bicontinuity with respect to $(B_1, B_2)$. -/
  bicontinuous' : BitopologicalSpace.Bicontinuous B₁ B₂ toFun
  /-- Commutation with the involutions: $f(g_1(x)) = g_2(f(x))$. -/
  map_g' : ∀ x : X, toFun (g₁ x) = g₂ (toFun x)

namespace PairwiseDMFrameHom

/-- `FunLike` instance for `PairwiseDMFrameHom`. -/
instance instFunLike {B₁ : BitopologicalSpace X} {g₁ : X → X}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} :
    FunLike (PairwiseDMFrameHom B₁ g₁ B₂ g₂) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
lemma toFun_eq_coe {B₁ : BitopologicalSpace X} {g₁ : X → X}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} (f : PairwiseDMFrameHom B₁ g₁ B₂ g₂) :
    f.toFun = f := rfl

/-- Two `PairwiseDMFrameHom` morphisms are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {B₁ : BitopologicalSpace X} {g₁ : X → X}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {f₁ f₂ : PairwiseDMFrameHom B₁ g₁ B₂ g₂}
    (h : ∀ x, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

lemma bicontinuous {B₁ : BitopologicalSpace X} {g₁ : X → X}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} (f : PairwiseDMFrameHom B₁ g₁ B₂ g₂) :
    BitopologicalSpace.Bicontinuous B₁ B₂ f :=
  f.bicontinuous'

lemma map_g {B₁ : BitopologicalSpace X} {g₁ : X → X}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} (f : PairwiseDMFrameHom B₁ g₁ B₂ g₂) (x : X) :
    f (g₁ x) = g₂ (f x) :=
  f.map_g' x

/-- Identity bicontinuous frame morphism for pairwise De Morgan Stone spaces. -/
@[expose] protected def id (B : BitopologicalSpace X) (g : X → X) :
    PairwiseDMFrameHom B g B g where
  toFun := _root_.id
  bicontinuous' := BitopologicalSpace.Bicontinuous.id B
  map_g' _ := rfl

@[simp]
lemma id_apply (B : BitopologicalSpace X) (g : X → X) (x : X) :
    PairwiseDMFrameHom.id B g x = x := rfl

/-- Composition of bicontinuous frame morphisms for pairwise De Morgan Stone spaces. -/
@[expose] def comp {B₁ : BitopologicalSpace X} {g₁ : X → X}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {B₃ : BitopologicalSpace Z} {g₃ : Z → Z}
    (f₂ : PairwiseDMFrameHom B₂ g₂ B₃ g₃) (f₁ : PairwiseDMFrameHom B₁ g₁ B₂ g₂) :
    PairwiseDMFrameHom B₁ g₁ B₃ g₃ where
  toFun := f₂ ∘ f₁
  bicontinuous' := f₂.bicontinuous'.comp f₁.bicontinuous'
  map_g' x := by simp [f₁.map_g, f₂.map_g]

@[simp]
lemma comp_apply {B₁ : BitopologicalSpace X} {g₁ : X → X}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {B₃ : BitopologicalSpace Z} {g₃ : Z → Z}
    (f₂ : PairwiseDMFrameHom B₂ g₂ B₃ g₃) (f₁ : PairwiseDMFrameHom B₁ g₁ B₂ g₂) (x : X) :
    f₂.comp f₁ x = f₂ (f₁ x) := rfl

end PairwiseDMFrameHom

/-- A **pairwise frame morphism** between $\mathbf{PS4D}$-spaces is a bicontinuous frame morphism
$f : X \to Y$ also satisfying $f^{-1}[R'[U]] = R[f^{-1}[U]]$ for every
$U \in \tau'_1 \cap \delta'_2$. -/
structure PS4DFrameHom (B₁ : BitopologicalSpace X) (g₁ : X → X) (R₁ : X → X → Prop)
    (B₂ : BitopologicalSpace Y) (g₂ : Y → Y) (R₂ : Y → Y → Prop)
    extends PairwiseDMFrameHom B₁ g₁ B₂ g₂ where
  /-- Frame morphism condition on $(\tau'_1, \delta'_2)$-biclopen sets:
  $f^{-1}[R_2[U]] = R_1[f^{-1}[U]]$. -/
  preimage_relImage' : ∀ ⦃U : Set Y⦄, B₂.IsBiclopen₁₂ U →
    toFun ⁻¹' relImage R₂ U = relImage R₁ (toFun ⁻¹' U)

namespace PS4DFrameHom

/-- `FunLike` instance for `PS4DFrameHom`. -/
instance instFunLike {B₁ : BitopologicalSpace X} {g₁ : X → X} {R₁ : X → X → Prop}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {R₂ : Y → Y → Prop} :
    FunLike (PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _, _⟩, _⟩ := f
    obtain ⟨⟨_, _, _⟩, _⟩ := g
    congr

@[simp]
lemma coe_toPairwiseDMFrameHom {B₁ : BitopologicalSpace X} {g₁ : X → X} {R₁ : X → X → Prop}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {R₂ : Y → Y → Prop}
    (f : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) : ⇑f.toPairwiseDMFrameHom = f := rfl

/-- Two `PS4DFrameHom` morphisms are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {B₁ : BitopologicalSpace X} {g₁ : X → X} {R₁ : X → X → Prop}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {R₂ : Y → Y → Prop}
    {f₁ f₂ : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂} (h : ∀ x, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

lemma bicontinuous {B₁ : BitopologicalSpace X} {g₁ : X → X} {R₁ : X → X → Prop}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {R₂ : Y → Y → Prop}
    (f : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) :
    BitopologicalSpace.Bicontinuous B₁ B₂ f :=
  f.bicontinuous'

lemma map_g {B₁ : BitopologicalSpace X} {g₁ : X → X} {R₁ : X → X → Prop}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {R₂ : Y → Y → Prop}
    (f : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) (x : X) : f (g₁ x) = g₂ (f x) :=
  f.map_g' x

lemma preimage_relImage {B₁ : BitopologicalSpace X} {g₁ : X → X} {R₁ : X → X → Prop}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {R₂ : Y → Y → Prop}
    (f : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) {U : Set Y} (hU : B₂.IsBiclopen₁₂ U) :
    f ⁻¹' relImage R₂ U = relImage R₁ (f ⁻¹' U) :=
  f.preimage_relImage' hU

/-- Identity pairwise frame morphism for $\mathbf{PS4D}$-spaces. -/
@[expose] protected def id (B : BitopologicalSpace X) (g : X → X) (R : X → X → Prop) :
    PS4DFrameHom B g R B g R where
  toPairwiseDMFrameHom := PairwiseDMFrameHom.id B g
  preimage_relImage' _ _ := rfl

@[simp]
lemma id_apply (B : BitopologicalSpace X) (g : X → X) (R : X → X → Prop) (x : X) :
    PS4DFrameHom.id B g R x = x := rfl

/-- Composition of pairwise frame morphisms for $\mathbf{PS4D}$-spaces. -/
@[expose] def comp {B₁ : BitopologicalSpace X} {g₁ : X → X} {R₁ : X → X → Prop}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {R₂ : Y → Y → Prop}
    {B₃ : BitopologicalSpace Z} {g₃ : Z → Z} {R₃ : Z → Z → Prop}
    (f₂ : PS4DFrameHom B₂ g₂ R₂ B₃ g₃ R₃) (f₁ : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) :
    PS4DFrameHom B₁ g₁ R₁ B₃ g₃ R₃ where
  toPairwiseDMFrameHom := f₂.toPairwiseDMFrameHom.comp f₁.toPairwiseDMFrameHom
  preimage_relImage' U hU := by
    change f₁ ⁻¹' (f₂ ⁻¹' relImage R₃ U) = relImage R₁ (f₁ ⁻¹' (f₂ ⁻¹' U))
    rw [f₂.preimage_relImage hU, f₁.preimage_relImage (f₂.bicontinuous.isBiclopen₁₂_preimage hU)]

@[simp]
lemma comp_apply {B₁ : BitopologicalSpace X} {g₁ : X → X} {R₁ : X → X → Prop}
    {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {R₂ : Y → Y → Prop}
    {B₃ : BitopologicalSpace Z} {g₃ : Z → Z} {R₃ : Z → Z → Prop}
    (f₂ : PS4DFrameHom B₂ g₂ R₂ B₃ g₃ R₃) (f₁ : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) (x : X) :
    f₂.comp f₁ x = f₂ (f₁ x) := rfl

end PS4DFrameHom

end PS4DSpaces

end Papers.arxiv_2608_03679
