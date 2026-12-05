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

public import Papers.arxiv_2608_03679.Representation
public import Mathlib.Topology.Order.Priestley
public import Mathlib.Topology.Sets.Order
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.Hom
public import Mathlib.Topology.Sets.Compacts

/-!
# De Morgan Priestley and De Morgan Spectral Representations

This module formalizes De Morgan Priestley spaces and De Morgan spectral spaces together with
their prime filter spectra and representation theorems from Joseph McDonald and Filip Jankovec,
*The pairwise Stone space of an S4 De Morgan algebra* (`arXiv:2608.03679v1`), strictly inside
`namespace Papers.«arxiv-2608.03679»`:

- **Dual negation on subsets**:
  - `dualStar g U = {x | g x ∉ U}` (`dualStar_eq_preimage_compl`, `dualStar_dualStar`) and closure
    of clopen upsets under continuous order-reversing maps
    (`priestley_dualStar_isClopen_and_isUpperSet`).
- **De Morgan Priestley spaces and Priestley representation**:
  - `DeMorganPriestleySpace` on Mathlib's `PriestleySpace`, the prime filter Priestley spectrum
    `PriestleySpectrum A`, the dual De Morgan algebra `PriestleyClopenUpsets` wrapping
    `ClopenUpperSet`, and the representation isomorphism `priestleyRepresentationEquiv`.
- **De Morgan spectral spaces and spectral representation**:
  - `DeMorganSpectralSpace` on Mathlib's `SpectralSpace`, the prime filter spectral space
    `SpectralSpectrum A`, the dual De Morgan algebra `SpectralCompactOpens` wrapping
    `TopologicalSpace.CompactOpens`, and the representation isomorphism
    `spectralRepresentationEquiv`.

## Main declarations

- `Papers.«arxiv-2608.03679».dualStar`, `priestley_dualStar_isClopen_and_isUpperSet`: dual set
  negation $U^* = \{x \in X \mid g(x) \notin U\}$ and its action on clopen upsets.
- `Papers.«arxiv-2608.03679».DeMorganPriestleySpace`, `PriestleySpectrum`,
  `PriestleyClopenUpsets`, `priestleySpectrum_isDeMorganPriestleySpace`,
  `priestleyRepresentationEquiv`: De Morgan Priestley spaces and Priestley representation.
- `Papers.«arxiv-2608.03679».DeMorganSpectralSpace`, `SpectralSpectrum`, `SpectralCompactOpens`,
  `spectralSpectrum_isDeMorganSpectralSpace`, `spectralRepresentationEquiv`: De Morgan spectral
  spaces and spectral representation.

## Source correspondence

Formalizes Section 4.3 (`main.tex:657-663` and Proposition 4.17(1) `main.tex:667`) of
`main.tex` (`arXiv:2608.03679v1`).
-/

public section

namespace Papers.arxiv_2608_03679

open BitopologicalSpace InvolutionLattice TopologicalSpace

/-! ### Dual negation operation $U^*$ on subsets -/

section DualStar

variable {X : Type*}

/-- Dual set negation $U^* := \{x \in X \mid g(x) \notin U\}$ associated to $g : X \to X$. -/
@[expose] def dualStar (g : X → X) (U : Set X) : Set X :=
  {x : X | g x ∉ U}

/-- Definitional unfolding of `dualStar`. -/
lemma dualStar_def (g : X → X) (U : Set X) : dualStar g U = {x : X | g x ∉ U} := rfl

/-- Membership characterization for `dualStar g U`. -/
@[simp, grind =] lemma mem_dualStar_iff {g : X → X} {U : Set X} {x : X} :
    x ∈ dualStar g U ↔ g x ∉ U := Iff.rfl

/-- `dualStar g U` equals the preimage under `g` of the complement `Uᶜ`. -/
lemma dualStar_eq_preimage_compl (g : X → X) (U : Set X) : dualStar g U = g ⁻¹' Uᶜ := rfl

/-- `dualStar g U` equals the complement of the preimage `g ⁻¹' U`. -/
lemma dualStar_eq_compl_preimage (g : X → X) (U : Set X) : dualStar g U = (g ⁻¹' U)ᶜ := rfl

/-- `dualStar g` reverses subset inclusion. -/
lemma dualStar_antitone (g : X → X) : Antitone (dualStar g) :=
  fun _ _ hUV _ hx hgx ↦ hx (hUV hgx)

/-- When `g` is involutive, `dualStar g` is an involution on `Set X`. -/
@[simp]
lemma dualStar_dualStar {g : X → X} (hg : Function.Involutive g) (U : Set X) :
    dualStar g (dualStar g U) = U := by
  ext x
  change ¬ ¬ g (g x) ∈ U ↔ x ∈ U
  rw [Classical.not_not, hg x]

end DualStar

/-! ### De Morgan Priestley spaces and Priestley representation -/

section DeMorganPriestley

/-- In any preordered topological space, if $U$ is a clopen upper set and $g : X \to X$ is a
continuous order-reversing map, then $U^* = \{x \mid g(x) \notin U\}$ is also a clopen upper
set. -/
theorem priestley_dualStar_isClopen_and_isUpperSet {X : Type*} [Preorder X] [TopologicalSpace X]
    {g : X → X} {U : Set X} (hU : IsClopen U ∧ IsUpperSet U) (hg_cont : Continuous g)
    (hg_anti : Antitone g) :
    IsClopen (dualStar g U) ∧ IsUpperSet (dualStar g U) := by
  refine ⟨?_, fun x y hxy hx hgy ↦ hx (hU.2 (hg_anti hxy) hgy)⟩
  rw [dualStar_eq_preimage_compl]
  exact hU.1.compl.preimage hg_cont

/-- A **De Morgan Priestley space** $\langle X; \le, g, \tau \rangle$ is a compact Priestley space
equipped with a continuous order-inverting involution $g : X \to X$. -/
structure DeMorganPriestleySpace (X : Type*) [PartialOrder X] [TopologicalSpace X]
    (g : X → X) : Prop where
  /-- Compactness of the underlying topological space. -/
  compact : CompactSpace X
  /-- Priestley separation axiom on $(X, \le, \tau)$. -/
  priestley : PriestleySpace X
  /-- Continuity of the involution $g$ with respect to $\tau$. -/
  continuous_g : Continuous g
  /-- Order-inversion of $g$ ($x \le y \implies g(y) \le g(x)$). -/
  antitone_g : Antitone g
  /-- Involutivity $g(g(x)) = x$. -/
  involutive_g : Function.Involutive g

/-- Dual De Morgan algebra $\mathcal{A}_0(X) = \delta \cap \tau \cap \mu$ of clopen upper sets of
a De Morgan Priestley space $(X; \le, g, \tau)$, wrapping `ClopenUpperSet X` with involution
$U^* = \{x \in X \mid g(x) \notin U\}$. -/
@[ext]
structure PriestleyClopenUpsets (X : Type*) [PartialOrder X] [TopologicalSpace X] (g : X → X)
    (hX : DeMorganPriestleySpace X g) where
  /-- Underlying clopen upper set of $X$. -/
  toClopenUpperSet : ClopenUpperSet X

namespace PriestleyClopenUpsets

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] {g : X → X}
  {hX : DeMorganPriestleySpace X g}

instance instSetLike : SetLike (PriestleyClopenUpsets X g hX) X where
  coe U := (U.toClopenUpperSet : Set X)
  coe_injective U V h := by cases U; cases V; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (PriestleyClopenUpsets X g hX) :=
  .ofSetLike (PriestleyClopenUpsets X g hX)

@[simp] lemma coe_toClopenUpperSet (U : PriestleyClopenUpsets X g hX) :
    (U.toClopenUpperSet : Set X) = (U : Set X) := rfl
@[simp] lemma mem_toClopenUpperSet {U : PriestleyClopenUpsets X g hX} {x : X} :
    x ∈ U.toClopenUpperSet ↔ x ∈ U := Iff.rfl
@[simp] lemma coe_mk (U : ClopenUpperSet X) :
    ((⟨U⟩ : PriestleyClopenUpsets X g hX) : Set X) = (U : Set X) := rfl
@[simp] lemma mem_mk {U : ClopenUpperSet X} {x : X} :
    x ∈ (⟨U⟩ : PriestleyClopenUpsets X g hX) ↔ x ∈ U := Iff.rfl

lemma isClopen (U : PriestleyClopenUpsets X g hX) : IsClopen (U : Set X) :=
  U.toClopenUpperSet.isClopen

lemma isUpperSet (U : PriestleyClopenUpsets X g hX) : IsUpperSet (U : Set X) :=
  U.toClopenUpperSet.upper

instance instMax : Max (PriestleyClopenUpsets X g hX) := ⟨fun U V ↦ ⟨U.1 ⊔ V.1⟩⟩
instance instMin : Min (PriestleyClopenUpsets X g hX) := ⟨fun U V ↦ ⟨U.1 ⊓ V.1⟩⟩
instance instTop : Top (PriestleyClopenUpsets X g hX) := ⟨⟨⊤⟩⟩
instance instBot : Bot (PriestleyClopenUpsets X g hX) := ⟨⟨⊥⟩⟩

@[simp] lemma coe_sup (U V : PriestleyClopenUpsets X g hX) :
    ((U ⊔ V : PriestleyClopenUpsets X g hX) : Set X) = ↑U ∪ ↑V := rfl
@[simp] lemma coe_inf (U V : PriestleyClopenUpsets X g hX) :
    ((U ⊓ V : PriestleyClopenUpsets X g hX) : Set X) = ↑U ∩ ↑V := rfl
@[simp] lemma coe_top : ((⊤ : PriestleyClopenUpsets X g hX) : Set X) = Set.univ := rfl
@[simp] lemma coe_bot : ((⊥ : PriestleyClopenUpsets X g hX) : Set X) = ∅ := rfl

instance instDistribLattice : DistribLattice (PriestleyClopenUpsets X g hX) :=
  SetLike.coe_injective.distribLattice _ .rfl .rfl coe_sup coe_inf

instance instBoundedOrder : BoundedOrder (PriestleyClopenUpsets X g hX) :=
  BoundedOrder.lift ((↑) : _ → Set X) (fun _ _ ↦ id) coe_top coe_bot

instance instInhabited : Inhabited (PriestleyClopenUpsets X g hX) := ⟨⊥⟩

/-- De Morgan algebra structure on `PriestleyClopenUpsets X g hX` with involution `dualStar g`. -/
instance instDeMorganAlgebra :
    InvolutionLattice.DeMorganAlgebra (PriestleyClopenUpsets X g hX) where
  inv U :=
    let h := priestley_dualStar_isClopen_and_isUpperSet ⟨U.isClopen, U.isUpperSet⟩
      hX.continuous_g hX.antitone_g
    ⟨⟨⟨dualStar g (U : Set X), h.1⟩, h.2⟩⟩
  inv_antitone _ _ hUV := dualStar_antitone g hUV
  inv_inv U := SetLike.coe_injective (dualStar_dualStar hX.involutive_g (U : Set X))

@[simp] lemma coe_inv (U : PriestleyClopenUpsets X g hX) :
    ((InvolutionLattice.inv U : PriestleyClopenUpsets X g hX) : Set X) = dualStar g (U : Set X) :=
  rfl
@[simp, grind =] lemma mem_inv_iff {U : PriestleyClopenUpsets X g hX} {x : X} :
    x ∈ InvolutionLattice.inv U ↔ g x ∉ U := Iff.rfl

end PriestleyClopenUpsets

/-- Prime filter Priestley spectrum $\mathcal{S}_0(A) = \langle \mathfrak{P}(A); \subseteq,
\tau(\sigma) \rangle$ of a bounded distributive lattice $A$, wrapping `Spectrum A` with the
Priestley topology generated by $\sigma = \{\phi_+(a) \mid a \in A\} \cup
\{\phi_-(a) \mid a \in A\}$. -/
@[ext]
structure PriestleySpectrum (A : Type*) [DistribLattice A] [BoundedOrder A] where
  /-- Underlying prime filter in `Spectrum A`. -/
  ofPriestley : Spectrum A

namespace PriestleySpectrum

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

instance instSetLike : SetLike (PriestleySpectrum A) A where
  coe x := (x.ofPriestley : Set A)
  coe_injective x y h := by cases x; cases y; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (PriestleySpectrum A) :=
  .ofSetLike (PriestleySpectrum A)

@[simp] lemma mem_ofPriestley {x : PriestleySpectrum A} {a : A} : a ∈ x.ofPriestley ↔ a ∈ x :=
  Iff.rfl
@[simp] lemma mem_mk {x : Spectrum A} {a : A} : a ∈ (⟨x⟩ : PriestleySpectrum A) ↔ a ∈ x := Iff.rfl
lemma le_iff {x y : PriestleySpectrum A} : x ≤ y ↔ ∀ ⦃a : A⦄, a ∈ x → a ∈ y := Iff.rfl
@[simp] lemma top_mem (x : PriestleySpectrum A) : (⊤ : A) ∈ x := x.ofPriestley.top_mem
@[simp] lemma bot_notMem (x : PriestleySpectrum A) : (⊥ : A) ∉ x := x.ofPriestley.bot_notMem
lemma mem_of_le {x : PriestleySpectrum A} {a b : A} (hab : a ≤ b) (ha : a ∈ x) : b ∈ x :=
  x.ofPriestley.mem_of_le hab ha
@[simp] lemma inf_mem_iff {x : PriestleySpectrum A} {a b : A} : a ⊓ b ∈ x ↔ a ∈ x ∧ b ∈ x :=
  x.ofPriestley.inf_mem_iff
@[simp] lemma sup_mem_iff {x : PriestleySpectrum A} {a b : A} : a ⊔ b ∈ x ↔ a ∈ x ∨ b ∈ x :=
  x.ofPriestley.sup_mem_iff
@[simp] lemma finsetInf_mem_iff {ι : Type*} {x : PriestleySpectrum A} {s : Finset ι}
    {f : ι → A} : s.inf f ∈ x ↔ ∀ i ∈ s, f i ∈ x := x.ofPriestley.finsetInf_mem_iff
@[simp] lemma finsetSup_mem_iff {ι : Type*} {x : PriestleySpectrum A} {s : Finset ι}
    {f : ι → A} : s.sup f ∈ x ↔ ∃ i ∈ s, f i ∈ x := x.ofPriestley.finsetSup_mem_iff

variable (A) in
/-- Canonical order isomorphism between `PriestleySpectrum A` and `Spectrum A`. -/
@[expose] def equivSpectrum : PriestleySpectrum A ≃o Spectrum A where
  toFun := ofPriestley
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] lemma equivSpectrum_apply (x : PriestleySpectrum A) : equivSpectrum A x = x.ofPriestley :=
  rfl
@[simp] lemma equivSpectrum_symm_apply (x : Spectrum A) : (equivSpectrum A).symm x = ⟨x⟩ := rfl

/-- Positive subbasic clopen upset $\phi(a) = \{x \in \mathfrak{P}(A) \mid a \in x\}$ in
`PriestleySpectrum A`. -/
@[expose] def basicOpen (a : A) : Set (PriestleySpectrum A) := {x | a ∈ x}

/-- Negative subbasic clopen downset $\mathfrak{P}(A) \setminus \phi(a) =
\{x \in \mathfrak{P}(A) \mid a \notin x\}$ in `PriestleySpectrum A`. -/
@[expose] def basicCompl (a : A) : Set (PriestleySpectrum A) := {x | a ∉ x}

@[simp, grind =] lemma mem_basicOpen_iff {a : A} {x : PriestleySpectrum A} :
    x ∈ basicOpen a ↔ a ∈ x := Iff.rfl
@[simp, grind =] lemma mem_basicCompl_iff {a : A} {x : PriestleySpectrum A} :
    x ∈ basicCompl a ↔ a ∉ x := Iff.rfl
lemma basicCompl_eq_compl_basicOpen (a : A) : basicCompl a = (basicOpen a)ᶜ := rfl
@[simp] lemma basicOpen_inf (a b : A) : basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by
  ext x; simp
@[simp] lemma basicOpen_sup (a b : A) : basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b := by
  ext x; simp
@[simp] lemma basicOpen_top : basicOpen (⊤ : A) = Set.univ := by ext x; simp
@[simp] lemma basicOpen_bot : basicOpen (⊥ : A) = ∅ := by ext x; simp

/-- Priestley topology on `PriestleySpectrum A`, generated by the subbasis
$\sigma = \{\phi(a) \mid a \in A\} \cup \{\mathfrak{P}(A) \setminus \phi(a) \mid a \in A\}$. -/
instance instTopologicalSpace : TopologicalSpace (PriestleySpectrum A) :=
  TopologicalSpace.generateFrom
    (Set.range (basicOpen (A := A)) ∪ Set.range (basicCompl (A := A)))

/-- Every `basicOpen a` is clopen in `PriestleySpectrum A`. -/
theorem isClopen_basicOpen (a : A) : IsClopen (basicOpen a) := by
  refine ⟨?_, TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)⟩
  rw [← isOpen_compl_iff, ← basicCompl_eq_compl_basicOpen]
  exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)

/-- Every `basicCompl a` is clopen in `PriestleySpectrum A`. -/
theorem isClopen_basicCompl (a : A) : IsClopen (basicCompl a) :=
  basicCompl_eq_compl_basicOpen a ▸ (isClopen_basicOpen a).compl

/-- Every `basicOpen a` is an upper set in `PriestleySpectrum A`. -/
theorem isUpperSet_basicOpen (a : A) : IsUpperSet (basicOpen a) := fun _ _ hxy hx ↦ hxy hx

/-- Every `basicCompl a` is a lower set in `PriestleySpectrum A`. -/
theorem isLowerSet_basicCompl (a : A) : IsLowerSet (basicCompl a) :=
  fun _ _ hyx hx hy ↦ hx (hyx hy)

private noncomputable def indicator (x : PriestleySpectrum A) (a : A) : Bool := by
  classical exact decide (a ∈ x)

private lemma indicator_eq_true_iff {x : PriestleySpectrum A} {a : A} :
    indicator x a = true ↔ a ∈ x := by classical simp [indicator]

private lemma indicator_eq_false_iff {x : PriestleySpectrum A} {a : A} :
    indicator x a = false ↔ a ∉ x := by classical simp [indicator]

private lemma indicator_injective : Function.Injective (indicator (A := A)) := fun _ _ h ↦
  SetLike.ext fun a ↦ by rw [← indicator_eq_true_iff, ← indicator_eq_true_iff, h]

private lemma instTopologicalSpace_eq_induced :
    (instTopologicalSpace : TopologicalSpace (PriestleySpectrum A)) =
      TopologicalSpace.induced (indicator (A := A)) Pi.topologicalSpace := by
  let sub : Set (Set (PriestleySpectrum A)) :=
    Set.range (basicOpen (A := A)) ∪ Set.range (basicCompl (A := A))
  refine le_antisymm ?_ (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_)
  · change TopologicalSpace.generateFrom sub ≤ TopologicalSpace.induced indicator
      (⨅ a : A, TopologicalSpace.induced (fun g : A → Bool ↦ g a) instTopologicalSpaceBool)
    rw [induced_iInf, le_iInf_iff]
    intro a
    rw [induced_compose, TopologicalSpace.le_def]
    intro s hs
    obtain ⟨u, -, rfl⟩ := isOpen_induced_iff.mp hs
    by_cases htu : true ∈ u <;> by_cases hfu : false ∈ u
    · have hu : u = Set.univ := by ext b; cases b <;> simp [htu, hfu]
      rw [hu, Set.preimage_univ]
      exact @isOpen_univ _ (TopologicalSpace.generateFrom sub)
    · have hu : u = {true} := by ext b; cases b <;> simp [htu, hfu]
      have heq : ((fun g : A → Bool ↦ g a) ∘ indicator) ⁻¹' {true} = basicOpen a := by
        ext x; simp [indicator_eq_true_iff]
      rw [hu, heq]
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
    · have hu : u = {false} := by ext b; cases b <;> simp [htu, hfu]
      have heq : ((fun g : A → Bool ↦ g a) ∘ indicator) ⁻¹' {false} = basicCompl a := by
        ext x; simp [indicator_eq_false_iff]
      rw [hu, heq]
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
    · have hu : u = ∅ := by ext b; cases b <;> simp [htu, hfu]
      rw [hu, Set.preimage_empty]
      exact @isOpen_empty _ (TopologicalSpace.generateFrom sub)
  · rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · have heq : basicOpen a = indicator ⁻¹' ((fun g : A → Bool ↦ g a) ⁻¹' {true}) := by
        ext x; simp [indicator_eq_true_iff]
      rw [heq]
      exact isOpen_induced ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply a))
    · have heq : basicCompl a = indicator ⁻¹' ((fun g : A → Bool ↦ g a) ⁻¹' {false}) := by
        ext x; simp [indicator_eq_false_iff]
      rw [heq]
      exact isOpen_induced ((isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply a))

private def indicatorConstraintSet : Set (A → Bool) :=
  {g | g ⊤ = true} ∩ {g | g ⊥ = false} ∩
    (⋂ (a : A) (b : A), {g | g (a ⊓ b) = (g a && g b)}) ∩
    (⋂ (a : A) (b : A), {g | g (a ⊔ b) = (g a || g b)})

private lemma isClosed_indicatorConstraintSet :
    IsClosed (indicatorConstraintSet (A := A)) := by
  have hand : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
  have hor : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
  refine (((isClosed_eq (continuous_apply (⊤ : A)) continuous_const).inter
    (isClosed_eq (continuous_apply (⊥ : A)) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : A → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hand.comp hpair)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : A → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hor.comp hpair)

private lemma range_indicator_eq :
    Set.range (indicator (A := A)) = indicatorConstraintSet (A := A) := by
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨⟨indicator_eq_true_iff.mpr x.top_mem, indicator_eq_false_iff.mpr x.bot_notMem⟩,
      Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp [indicator_eq_true_iff])⟩,
      Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp [indicator_eq_true_iff])⟩
  · rintro ⟨⟨⟨htop, hbot⟩, hinf⟩, hsup⟩
    have hinf' : ∀ a b : A, g (a ⊓ b) = (g a && g b) := fun a b ↦ Set.mem_iInter₂.mp hinf a b
    have hsup' : ∀ a b : A, g (a ⊔ b) = (g a || g b) := fun a b ↦ Set.mem_iInter₂.mp hsup a b
    let F : Order.PFilter A := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : A | g a = true}) ⟨⊤, htop⟩
        (fun a ha b hb ↦ ⟨a ⊓ b, show g (a ⊓ b) = true by rw [hinf', ha, hb]; rfl,
          inf_le_left, inf_le_right⟩)
        (fun {a b} hab ha ↦ show g b = true by
          rw [← congrArg g (sup_eq_right.mpr hab), hsup', ha, Bool.true_or])
    have hPrime : F.IsPrime := ⟨{
      IsLowerSet := fun a b hba ha hb ↦ ha (show g a = true by
        rw [← congrArg g (sup_eq_right.mpr hba), hsup', show g b = true from hb, Bool.true_or])
      Nonempty := ⟨⊥, fun h ↦ Bool.false_ne_true (hbot.symm.trans h)⟩
      Directed := fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦
        ((Bool.or_eq_true (g a) (g b)).mp ((hsup' a b).symm.trans hab)).elim ha hb,
        le_sup_left, le_sup_right⟩ }⟩
    exact ⟨⟨⟨F, hPrime⟩⟩, funext fun a ↦
      Bool.eq_iff_iff.mpr (indicator_eq_true_iff (x := ⟨⟨F, hPrime⟩⟩) (a := a))⟩

private lemma isClosedEmbedding_indicator :
    Topology.IsClosedEmbedding (indicator (A := A)) where
  eq_induced := instTopologicalSpace_eq_induced
  injective := indicator_injective
  isClosed_range := (range_indicator_eq (A := A)) ▸ isClosed_indicatorConstraintSet (A := A)

/-- Compactness of `PriestleySpectrum A`. -/
instance instCompactSpace : CompactSpace (PriestleySpectrum A) :=
  isClosedEmbedding_indicator.compactSpace

/-- Hausdorff separation of `PriestleySpectrum A`. -/
instance instT2Space : T2Space (PriestleySpectrum A) :=
  isClosedEmbedding_indicator.t2Space

/-- Priestley separation on `PriestleySpectrum A`: whenever `¬ x ≤ y`, some clopen upper set
`basicOpen a` contains `x` and omits `y`. -/
instance instPriestleySpace : PriestleySpace (PriestleySpectrum A) where
  priestley {x y} hnot := by
    rw [le_iff] at hnot
    push Not at hnot
    obtain ⟨a, hax, hay⟩ := hnot
    exact ⟨basicOpen a, isClopen_basicOpen a, isUpperSet_basicOpen a, hax, hay⟩

/-- A subset of `PriestleySpectrum A` is a clopen upper set if and only if it equals `basicOpen a`
for some `a : A`. -/
theorem isClopen_and_isUpperSet_iff {U : Set (PriestleySpectrum A)} :
    (IsClopen U ∧ IsUpperSet U) ↔ ∃ a : A, U = basicOpen a := by
  refine ⟨fun ⟨hUcl, hUup⟩ ↦ ?_, ?_⟩
  · classical
    let Uc : Set (PriestleySpectrum A) := Uᶜ
    have hpoint : ∀ p : U, ∃ c : A, p.1 ∈ basicOpen c ∧ basicOpen c ⊆ U := fun p ↦ by
      have hsep : ∀ q : Uc, ∃ a : A, a ∈ p.1 ∧ a ∉ q.1 := fun q ↦ by
        have hnot : ¬ p.1 ≤ q.1 := fun hpq ↦ q.2 (hUup hpq p.2)
        rw [le_iff] at hnot
        push Not at hnot
        exact hnot
      choose a ha_mem ha_not using hsep
      obtain ⟨s, hs⟩ := hUcl.compl.isClosed.isCompact.elim_finite_subcover
        (fun q : Uc ↦ basicCompl (a q)) (fun q ↦ (isClopen_basicCompl (a q)).isOpen)
        (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ha_not ⟨y, hy⟩⟩)
      refine ⟨s.inf a, finsetInf_mem_iff.mpr fun q _ ↦ ha_mem q, fun y hy ↦ ?_⟩
      by_contra hyU
      obtain ⟨q, hqs, hyq⟩ := Set.mem_iUnion₂.mp (hs hyU)
      exact hyq (finsetInf_mem_iff.mp hy q hqs)
    choose c hc_mem hc_sub using hpoint
    obtain ⟨t, ht⟩ := hUcl.isClosed.isCompact.elim_finite_subcover
      (fun p : U ↦ basicOpen (c p)) (fun p ↦ (isClopen_basicOpen (c p)).isOpen)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hc_mem ⟨x, hx⟩⟩)
    refine ⟨t.sup c, Set.Subset.antisymm ?_ ?_⟩
    · intro x hxU
      obtain ⟨p, hpt, hxp⟩ := Set.mem_iUnion₂.mp (ht hxU)
      exact finsetSup_mem_iff.mpr ⟨p, hpt, hxp⟩
    · intro x hx
      obtain ⟨p, _, hxp⟩ := finsetSup_mem_iff.mp hx
      exact hc_sub p hxp
  · rintro ⟨a, rfl⟩
    exact ⟨isClopen_basicOpen a, isUpperSet_basicOpen a⟩

/-- A subset of `PriestleySpectrum A` is a clopen lower set if and only if it equals
`basicCompl a` for some `a : A`. -/
theorem isClopen_and_isLowerSet_iff {V : Set (PriestleySpectrum A)} :
    (IsClopen V ∧ IsLowerSet V) ↔ ∃ a : A, V = basicCompl a := by
  have h : (IsClopen V ∧ IsLowerSet V) ↔ (IsClopen Vᶜ ∧ IsUpperSet Vᶜ) :=
    ⟨fun ⟨hcl, hlo⟩ ↦ ⟨hcl.compl, hlo.compl⟩,
      fun ⟨hcl, hup⟩ ↦ ⟨by simpa using hcl.compl, by simpa using hup.compl⟩⟩
  rw [h, isClopen_and_isUpperSet_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · rw [basicCompl_eq_compl_basicOpen, ← ha, compl_compl]
  · rw [ha, basicCompl_eq_compl_basicOpen, compl_compl]

end PriestleySpectrum

/-- Canonical involution $g_A : \mathrm{PriestleySpectrum}\,A \to \mathrm{PriestleySpectrum}\,A$
for a De Morgan algebra $A$. -/
@[expose] def priestleySpectrumInv {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    (x : PriestleySpectrum A) : PriestleySpectrum A :=
  ⟨spectrumInv x.ofPriestley⟩

@[simp, grind =]
lemma mem_priestleySpectrumInv_iff {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    {x : PriestleySpectrum A} {a : A} :
    a ∈ priestleySpectrumInv x ↔ InvolutionLattice.inv a ∉ x := by
  change a ∈ spectrumInv x.ofPriestley ↔ _
  simp

/-- `priestleySpectrumInv` is an involution on `PriestleySpectrum A`. -/
theorem priestleySpectrumInv_involutive {A : Type*} [InvolutionLattice.DeMorganAlgebra A] :
    Function.Involutive (priestleySpectrumInv (A := A)) :=
  fun x ↦ PriestleySpectrum.ext (spectrumInv_spectrumInv x.ofPriestley)

/-- `priestleySpectrumInv` is order-inverting on `PriestleySpectrum A`. -/
theorem priestleySpectrumInv_antitone {A : Type*} [InvolutionLattice.DeMorganAlgebra A] :
    Antitone (priestleySpectrumInv (A := A)) := by
  intro x y hxy a hgy
  rw [mem_priestleySpectrumInv_iff] at hgy ⊢
  exact fun hax ↦ hgy (hxy hax)

/-- `priestleySpectrumInv` is continuous with respect to the Priestley topology on
`PriestleySpectrum A`. -/
theorem continuous_priestleySpectrumInv {A : Type*} [InvolutionLattice.DeMorganAlgebra A] :
    Continuous (priestleySpectrumInv (A := A)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · have heq : priestleySpectrumInv ⁻¹' PriestleySpectrum.basicOpen a =
        PriestleySpectrum.basicCompl (InvolutionLattice.inv a) := by
      ext x; simp
    rw [heq]
    exact (PriestleySpectrum.isClopen_basicCompl _).isOpen
  · have heq : priestleySpectrumInv ⁻¹' PriestleySpectrum.basicCompl a =
        PriestleySpectrum.basicOpen (InvolutionLattice.inv a) := by
      ext x; simp
    rw [heq]
    exact (PriestleySpectrum.isClopen_basicOpen _).isOpen

/-- For every De Morgan algebra $A$, `(PriestleySpectrum A, priestleySpectrumInv)` is a De Morgan
Priestley space. -/
theorem priestleySpectrum_isDeMorganPriestleySpace (A : Type*)
    [InvolutionLattice.DeMorganAlgebra A] :
    DeMorganPriestleySpace (PriestleySpectrum A) priestleySpectrumInv where
  compact := inferInstance
  priestley := inferInstance
  continuous_g := continuous_priestleySpectrumInv
  antitone_g := priestleySpectrumInv_antitone
  involutive_g := priestleySpectrumInv_involutive

/-- Priestley representation homomorphism $\phi : A \to \mathcal{A}_0(\mathcal{S}_0(A))$ sending
$a \in A$ to the clopen upper set `PriestleySpectrum.basicOpen a`. -/
def priestleyRepresentationHom (A : Type*) [InvolutionLattice.DeMorganAlgebra A] :
    DeMorganHom A
      (PriestleyClopenUpsets (PriestleySpectrum A) priestleySpectrumInv
        (priestleySpectrum_isDeMorganPriestleySpace A)) where
  toFun a := ⟨⟨⟨PriestleySpectrum.basicOpen a, PriestleySpectrum.isClopen_basicOpen a⟩,
    PriestleySpectrum.isUpperSet_basicOpen a⟩⟩
  map_sup' a b := SetLike.coe_injective (PriestleySpectrum.basicOpen_sup a b)
  map_inf' a b := SetLike.coe_injective (PriestleySpectrum.basicOpen_inf a b)
  map_top' := SetLike.coe_injective PriestleySpectrum.basicOpen_top
  map_bot' := SetLike.coe_injective PriestleySpectrum.basicOpen_bot
  map_inv' a := SetLike.coe_injective <| by
    ext x
    change x ∈ PriestleySpectrum.basicOpen (InvolutionLattice.inv a) ↔
      x ∈ dualStar priestleySpectrumInv (PriestleySpectrum.basicOpen a)
    simp

@[simp]
lemma coe_priestleyRepresentationHom_apply {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    (a : A) :
    ((priestleyRepresentationHom A a :
        PriestleyClopenUpsets (PriestleySpectrum A) priestleySpectrumInv
          (priestleySpectrum_isDeMorganPriestleySpace A)) :
      Set (PriestleySpectrum A)) = PriestleySpectrum.basicOpen a := by
  rfl

/-- `priestleyRepresentationHom A` is bijective. -/
theorem priestleyRepresentationHom_bijective (A : Type*) [InvolutionLattice.DeMorganAlgebra A] :
    Function.Bijective (priestleyRepresentationHom A) := by
  refine ⟨fun a b hab ↦ ?_, fun U ↦ ?_⟩
  · refine phiPlus_injective ?_
    ext x
    have hx := Set.ext_iff.mp (congrArg SetLike.coe hab) ⟨x⟩
    simpa using hx
  · obtain ⟨a, ha⟩ :=
      PriestleySpectrum.isClopen_and_isUpperSet_iff.mp ⟨U.isClopen, U.isUpperSet⟩
    exact ⟨a, SetLike.coe_injective ha.symm⟩

/-- Priestley representation isomorphism $A \simeq \mathcal{A}_0(\mathcal{S}_0(A))$ for any
De Morgan algebra $A$. -/
noncomputable def priestleyRepresentationEquiv (A : Type*)
    [InvolutionLattice.DeMorganAlgebra A] :
    DeMorganEquiv A
      (PriestleyClopenUpsets (PriestleySpectrum A) priestleySpectrumInv
        (priestleySpectrum_isDeMorganPriestleySpace A)) :=
  DeMorganEquiv.ofBijective (priestleyRepresentationHom A)
    (priestleyRepresentationHom_bijective A)

@[simp]
lemma coe_priestleyRepresentationEquiv_apply {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    (a : A) :
    ((priestleyRepresentationEquiv A a :
        PriestleyClopenUpsets (PriestleySpectrum A) priestleySpectrumInv
          (priestleySpectrum_isDeMorganPriestleySpace A)) :
      Set (PriestleySpectrum A)) = PriestleySpectrum.basicOpen a := by
  rfl

@[simp, grind =]
lemma mem_priestleyRepresentationEquiv_iff {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    {a : A} {x : PriestleySpectrum A} :
    x ∈ priestleyRepresentationEquiv A a ↔ a ∈ x := by
  rfl

end DeMorganPriestley

/-! ### De Morgan spectral spaces, spectral representation, and morphism comparisons -/

section DeMorganSpectral

/-- A **De Morgan spectral space** $\langle X; g, \tau \rangle$ is a spectral space equipped with
an involution $g : X \to X$ that reverses the specialization order and preserves compact open
sets under `dualStar g`. -/
structure DeMorganSpectralSpace (X : Type*) [TopologicalSpace X] (g : X → X) : Prop where
  /-- Underlying spectral space structure. -/
  spectral : SpectralSpace X
  /-- Specialization order-inversion of $g$. -/
  antitone_specLe :
    ∀ ⦃x y : X⦄, specLe ‹TopologicalSpace X› x y → specLe ‹TopologicalSpace X› (g y) (g x)
  /-- Involutivity $g(g(x)) = x$. -/
  involutive_g : Function.Involutive g
  /-- Closure of compact open subsets under $U \mapsto U^* = \{x \mid g(x) \notin U\}$. -/
  dualStar_compactOpen :
    ∀ ⦃U : Set X⦄, IsCompact U → IsOpen U → IsCompact (dualStar g U) ∧ IsOpen (dualStar g U)

/-- Dual De Morgan algebra $\mathcal{A}_0(X) = \sigma \cap \tau$ of compact open sets of a
De Morgan spectral space $(X; g, \tau)$, wrapping `TopologicalSpace.CompactOpens X` with
involution $U^* = \{x \in X \mid g(x) \notin U\}$. -/
@[ext]
structure SpectralCompactOpens (X : Type*) [TopologicalSpace X] (g : X → X)
    (hX : DeMorganSpectralSpace X g) where
  /-- Underlying compact open subset of $X$. -/
  toCompactOpens : CompactOpens X

namespace SpectralCompactOpens

variable {X : Type*} [TopologicalSpace X] {g : X → X} {hX : DeMorganSpectralSpace X g}

instance instSetLike : SetLike (SpectralCompactOpens X g hX) X where
  coe U := (U.toCompactOpens : Set X)
  coe_injective U V h := by cases U; cases V; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (SpectralCompactOpens X g hX) :=
  .ofSetLike (SpectralCompactOpens X g hX)

@[simp] lemma coe_toCompactOpens (U : SpectralCompactOpens X g hX) :
    (U.toCompactOpens : Set X) = (U : Set X) := rfl
@[simp] lemma mem_toCompactOpens {U : SpectralCompactOpens X g hX} {x : X} :
    x ∈ U.toCompactOpens ↔ x ∈ U := Iff.rfl
@[simp] lemma coe_mk (U : CompactOpens X) :
    ((⟨U⟩ : SpectralCompactOpens X g hX) : Set X) = (U : Set X) := rfl
@[simp] lemma mem_mk {U : CompactOpens X} {x : X} :
    x ∈ (⟨U⟩ : SpectralCompactOpens X g hX) ↔ x ∈ U := Iff.rfl

lemma isCompact (U : SpectralCompactOpens X g hX) : IsCompact (U : Set X) :=
  U.toCompactOpens.isCompact

lemma isOpen (U : SpectralCompactOpens X g hX) : IsOpen (U : Set X) :=
  U.toCompactOpens.isOpen

instance instMax : Max (SpectralCompactOpens X g hX) := ⟨fun U V ↦ ⟨U.1 ⊔ V.1⟩⟩
instance instMin : Min (SpectralCompactOpens X g hX) :=
  ⟨fun U V ↦ by have := hX.spectral; exact ⟨U.1 ⊓ V.1⟩⟩
instance instTop : Top (SpectralCompactOpens X g hX) := ⟨by have := hX.spectral; exact ⟨⊤⟩⟩
instance instBot : Bot (SpectralCompactOpens X g hX) := ⟨⟨⊥⟩⟩

@[simp] lemma coe_sup (U V : SpectralCompactOpens X g hX) :
    ((U ⊔ V : SpectralCompactOpens X g hX) : Set X) = ↑U ∪ ↑V := rfl
@[simp] lemma coe_inf (U V : SpectralCompactOpens X g hX) :
    ((U ⊓ V : SpectralCompactOpens X g hX) : Set X) = ↑U ∩ ↑V := rfl
@[simp] lemma coe_top : ((⊤ : SpectralCompactOpens X g hX) : Set X) = Set.univ := rfl
@[simp] lemma coe_bot : ((⊥ : SpectralCompactOpens X g hX) : Set X) = ∅ := rfl

instance instDistribLattice : DistribLattice (SpectralCompactOpens X g hX) :=
  SetLike.coe_injective.distribLattice _ .rfl .rfl coe_sup coe_inf

instance instBoundedOrder : BoundedOrder (SpectralCompactOpens X g hX) :=
  BoundedOrder.lift ((↑) : _ → Set X) (fun _ _ ↦ id) coe_top coe_bot

instance instInhabited : Inhabited (SpectralCompactOpens X g hX) := ⟨⊥⟩

/-- De Morgan algebra structure on `SpectralCompactOpens X g hX` with involution `dualStar g`. -/
instance instDeMorganAlgebra :
    InvolutionLattice.DeMorganAlgebra (SpectralCompactOpens X g hX) where
  inv U :=
    let h := hX.dualStar_compactOpen U.isCompact U.isOpen
    ⟨⟨⟨dualStar g (U : Set X), h.1⟩, h.2⟩⟩
  inv_antitone _ _ hUV := dualStar_antitone g hUV
  inv_inv U := SetLike.coe_injective (dualStar_dualStar hX.involutive_g (U : Set X))

@[simp] lemma coe_inv (U : SpectralCompactOpens X g hX) :
    ((InvolutionLattice.inv U : SpectralCompactOpens X g hX) : Set X) = dualStar g (U : Set X) :=
  rfl
@[simp, grind =] lemma mem_inv_iff {U : SpectralCompactOpens X g hX} {x : X} :
    x ∈ InvolutionLattice.inv U ↔ g x ∉ U := Iff.rfl

end SpectralCompactOpens

/-- Prime filter spectral space $\mathcal{S}_0(A) = \langle \mathfrak{P}(A); \tau(\beta) \rangle$
of a bounded distributive lattice $A$, wrapping `Spectrum A` with the spectral topology generated
by $\beta = \{\phi_+(a) \mid a \in A\}$. -/
@[ext]
structure SpectralSpectrum (A : Type*) [DistribLattice A] [BoundedOrder A] where
  /-- Underlying prime filter in `Spectrum A`. -/
  ofSpectral : Spectrum A

namespace SpectralSpectrum

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

instance instSetLike : SetLike (SpectralSpectrum A) A where
  coe x := (x.ofSpectral : Set A)
  coe_injective x y h := by cases x; cases y; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (SpectralSpectrum A) :=
  .ofSetLike (SpectralSpectrum A)

@[simp] lemma mem_ofSpectral {x : SpectralSpectrum A} {a : A} :
    a ∈ x.ofSpectral ↔ a ∈ x := Iff.rfl
@[simp] lemma mem_mk {x : Spectrum A} {a : A} : a ∈ (⟨x⟩ : SpectralSpectrum A) ↔ a ∈ x := Iff.rfl
lemma le_iff {x y : SpectralSpectrum A} : x ≤ y ↔ ∀ ⦃a : A⦄, a ∈ x → a ∈ y := Iff.rfl
@[simp] lemma top_mem (x : SpectralSpectrum A) : (⊤ : A) ∈ x := x.ofSpectral.top_mem
@[simp] lemma bot_notMem (x : SpectralSpectrum A) : (⊥ : A) ∉ x := x.ofSpectral.bot_notMem
lemma mem_of_le {x : SpectralSpectrum A} {a b : A} (hab : a ≤ b) (ha : a ∈ x) : b ∈ x :=
  x.ofSpectral.mem_of_le hab ha
@[simp] lemma inf_mem_iff {x : SpectralSpectrum A} {a b : A} : a ⊓ b ∈ x ↔ a ∈ x ∧ b ∈ x :=
  x.ofSpectral.inf_mem_iff
@[simp] lemma sup_mem_iff {x : SpectralSpectrum A} {a b : A} : a ⊔ b ∈ x ↔ a ∈ x ∨ b ∈ x :=
  x.ofSpectral.sup_mem_iff
@[simp] lemma finsetInf_mem_iff {ι : Type*} {x : SpectralSpectrum A} {s : Finset ι}
    {f : ι → A} : s.inf f ∈ x ↔ ∀ i ∈ s, f i ∈ x := x.ofSpectral.finsetInf_mem_iff
@[simp] lemma finsetSup_mem_iff {ι : Type*} {x : SpectralSpectrum A} {s : Finset ι}
    {f : ι → A} : s.sup f ∈ x ↔ ∃ i ∈ s, f i ∈ x := x.ofSpectral.finsetSup_mem_iff

variable (A) in
/-- Canonical order isomorphism between `SpectralSpectrum A` and `Spectrum A`. -/
@[expose] def equivSpectrum : SpectralSpectrum A ≃o Spectrum A where
  toFun := ofSpectral
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Basic compact open set $\phi(a) = \{x \in \mathfrak{P}(A) \mid a \in x\}$ in
`SpectralSpectrum A`. -/
@[expose] def basicOpen (a : A) : Set (SpectralSpectrum A) := {x | a ∈ x}

@[simp, grind =] lemma mem_basicOpen_iff {a : A} {x : SpectralSpectrum A} :
    x ∈ basicOpen a ↔ a ∈ x := Iff.rfl
@[simp] lemma basicOpen_inf (a b : A) : basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by
  ext x; simp
@[simp] lemma basicOpen_sup (a b : A) : basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b := by
  ext x; simp
@[simp] lemma basicOpen_top : basicOpen (⊤ : A) = Set.univ := by ext x; simp
@[simp] lemma basicOpen_bot : basicOpen (⊥ : A) = ∅ := by ext x; simp

/-- Spectral topology on `SpectralSpectrum A`, generated by `{basicOpen a | a : A}`. -/
instance instTopologicalSpace : TopologicalSpace (SpectralSpectrum A) :=
  TopologicalSpace.generateFrom (Set.range (basicOpen (A := A)))

/-- Every `basicOpen a` is open in `SpectralSpectrum A`. -/
theorem isOpen_basicOpen (a : A) : IsOpen (basicOpen a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- `Set.range basicOpen` is a topological basis for `SpectralSpectrum A`. -/
theorem isTopologicalBasis_basicOpen :
    TopologicalSpace.IsTopologicalBasis (Set.range (basicOpen (A := A))) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x ⟨hxa, hxb⟩
    exact ⟨basicOpen (a ⊓ b), ⟨a ⊓ b, rfl⟩, by simp [hxa, hxb], by simp⟩
  sUnion_eq := Set.sUnion_eq_univ_iff.mpr fun _ ↦ ⟨basicOpen ⊤, ⟨⊤, rfl⟩, by simp⟩
  eq_generateFrom := rfl

private def ofPriestleySpectrum (x : PriestleySpectrum A) : SpectralSpectrum A :=
  ⟨x.ofPriestley⟩

private lemma continuous_ofPriestleySpectrum :
    Continuous (ofPriestleySpectrum (A := A)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨a, rfl⟩
  exact (PriestleySpectrum.isClopen_basicOpen a).isOpen

private lemma surjective_ofPriestleySpectrum :
    Function.Surjective (ofPriestleySpectrum (A := A)) :=
  fun x ↦ ⟨⟨x.ofSpectral⟩, rfl⟩

/-- `SpectralSpectrum A` is $T_0$. -/
instance instT0Space : T0Space (SpectralSpectrum A) where
  t0 _ _ hxy := SetLike.ext fun a ↦
    inseparable_iff_forall_isOpen.mp hxy (basicOpen a) (isOpen_basicOpen a)

/-- `SpectralSpectrum A` is compact. -/
instance instCompactSpace : CompactSpace (SpectralSpectrum A) where
  isCompact_univ := by
    rw [← Set.range_eq_univ.mpr (surjective_ofPriestleySpectrum (A := A))]
    exact isCompact_range (continuous_ofPriestleySpectrum (A := A))

/-- Every `basicOpen a` is compact in `SpectralSpectrum A`. -/
theorem isCompact_basicOpen (a : A) : IsCompact (basicOpen a) := by
  have himg : basicOpen a = ofPriestleySpectrum '' PriestleySpectrum.basicOpen a := by
    ext x
    exact ⟨fun hx ↦ ⟨⟨x.ofSpectral⟩, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [himg]
  exact (PriestleySpectrum.isClopen_basicOpen a).isClosed.isCompact.image
    (continuous_ofPriestleySpectrum (A := A))

/-- A subset of `SpectralSpectrum A` is compact and open if and only if it equals `basicOpen a`
for some `a : A`. -/
theorem isCompact_and_isOpen_iff {U : Set (SpectralSpectrum A)} :
    (IsCompact U ∧ IsOpen U) ↔ ∃ a : A, U = basicOpen a := by
  refine ⟨fun ⟨hUc, hUo⟩ ↦ ?_, ?_⟩
  · classical
    have hbas : ∀ x : U, ∃ a : A, x.1 ∈ basicOpen a ∧ basicOpen a ⊆ U := fun x ↦ by
      obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ := isTopologicalBasis_basicOpen.isOpen_iff.mp hUo x.1 x.2
      exact ⟨a, hxa, haU⟩
    choose f hf_mem hf_sub using hbas
    obtain ⟨s, hs⟩ := hUc.elim_finite_subcover (fun x : U ↦ basicOpen (f x))
      (fun x ↦ isOpen_basicOpen (f x))
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hf_mem ⟨y, hy⟩⟩)
    refine ⟨s.sup f, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs hy)
      exact finsetSup_mem_iff.mpr ⟨x, hxs, hyx⟩
    · intro y hy
      obtain ⟨x, _, hyx⟩ := finsetSup_mem_iff.mp hy
      exact hf_sub x hyx
  · rintro ⟨a, rfl⟩
    exact ⟨isCompact_basicOpen a, isOpen_basicOpen a⟩

/-- `SpectralSpectrum A` is prespectral. -/
instance instPrespectralSpace : PrespectralSpace (SpectralSpectrum A) :=
  PrespectralSpace.of_isTopologicalBasis' isTopologicalBasis_basicOpen isCompact_basicOpen

/-- `SpectralSpectrum A` is quasi-separated. -/
instance instQuasiSeparatedSpace : QuasiSeparatedSpace (SpectralSpectrum A) where
  inter_isCompact U V hUo hUc hVo hVc := by
    obtain ⟨a, rfl⟩ := isCompact_and_isOpen_iff.mp ⟨hUc, hUo⟩
    obtain ⟨b, rfl⟩ := isCompact_and_isOpen_iff.mp ⟨hVc, hVo⟩
    rw [← basicOpen_inf]
    exact isCompact_basicOpen (a ⊓ b)

/-- `SpectralSpectrum A` is quasi-sober: every irreducible closed subset has a generic point. -/
instance instQuasiSober : QuasiSober (SpectralSpectrum A) where
  sober {S} hSirr hScl := by
    let F : Order.PFilter A := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def
        (F := {a : A | (S ∩ basicOpen a).Nonempty})
        ⟨⊤, by simpa using hSirr.nonempty⟩
        (fun a (ha : (S ∩ basicOpen a).Nonempty) b (hb : (S ∩ basicOpen b).Nonempty) ↦
          ⟨a ⊓ b, show (S ∩ basicOpen (a ⊓ b)).Nonempty by
            rw [basicOpen_inf]
            exact hSirr.isPreirreducible (basicOpen a) (basicOpen b) (isOpen_basicOpen a)
              (isOpen_basicOpen b) ha hb,
            inf_le_left, inf_le_right⟩)
        (fun {a b} hab ⟨y, hyS, hya⟩ ↦ ⟨y, hyS, y.mem_of_le hab hya⟩)
    have hPrime : F.IsPrime := by
      rw [Order.PFilter.isPrime_iff]
      refine ⟨fun a b hba ha ⟨y, hyS, hyb⟩ ↦ ha ⟨y, hyS, y.mem_of_le hba hyb⟩,
        ⟨⊥, by simp [F, Order.IsPFilter.toPFilter]⟩, fun a ha b hb ↦ ⟨a ⊔ b, ?_, le_sup_left,
          le_sup_right⟩⟩
      rintro ⟨y, hyS, hyab⟩
      change ¬ (S ∩ basicOpen a).Nonempty at ha
      change ¬ (S ∩ basicOpen b).Nonempty at hb
      rcases sup_mem_iff.mp hyab with hya | hyb
      · exact ha ⟨y, hyS, hya⟩
      · exact hb ⟨y, hyS, hyb⟩
    let x₀ : SpectralSpectrum A := ⟨⟨F, hPrime⟩⟩
    have hx₀_mem : ∀ {a : A}, a ∈ x₀ ↔ (S ∩ basicOpen a).Nonempty := Iff.rfl
    have hx₀S : x₀ ∈ S := by
      by_contra hx₀not
      obtain ⟨_, ⟨a, rfl⟩, hxa, haS⟩ :=
        isTopologicalBasis_basicOpen.isOpen_iff.mp hScl.isOpen_compl x₀ hx₀not
      obtain ⟨y, hyS, hya⟩ := hx₀_mem.mp hxa
      exact haS hya hyS
    refine ⟨x₀, isGenericPoint_def.mpr (Set.Subset.antisymm ?_ ?_)⟩
    · exact closure_minimal (Set.singleton_subset_iff.mpr hx₀S) hScl
    · intro y hyS
      refine mem_closure_iff.mpr fun U hUo hyU ↦ ?_
      obtain ⟨_, ⟨a, rfl⟩, hya, haU⟩ := isTopologicalBasis_basicOpen.isOpen_iff.mp hUo y hyU
      exact ⟨x₀, haU (hx₀_mem.mpr ⟨y, hyS, hya⟩), rfl⟩

/-- `SpectralSpectrum A` is a `SpectralSpace`. -/
instance instSpectralSpace : SpectralSpace (SpectralSpectrum A) where

/-- Specialization order `specLe` on `SpectralSpectrum A` coincides with prime filter inclusion
`x ≤ y`. -/
theorem specLe_iff_le {x y : SpectralSpectrum A} :
    specLe instTopologicalSpace x y ↔ x ≤ y := by
  rw [specLe_iff_forall_isOpen]
  refine ⟨fun h a hax ↦ h (basicOpen a) (isOpen_basicOpen a) hax, fun hxy U hU hxU ↦ ?_⟩
  obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ := isTopologicalBasis_basicOpen.isOpen_iff.mp hU x hxU
  exact haU (hxy hxa)

end SpectralSpectrum

/-- Canonical involution $g_A : \mathrm{SpectralSpectrum}\,A \to \mathrm{SpectralSpectrum}\,A$ for
a De Morgan algebra $A$. -/
@[expose] def spectralSpectrumInv {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    (x : SpectralSpectrum A) : SpectralSpectrum A :=
  ⟨spectrumInv x.ofSpectral⟩

@[simp, grind =]
lemma mem_spectralSpectrumInv_iff {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    {x : SpectralSpectrum A} {a : A} :
    a ∈ spectralSpectrumInv x ↔ InvolutionLattice.inv a ∉ x := by
  change a ∈ spectrumInv x.ofSpectral ↔ _
  simp

/-- `spectralSpectrumInv` is an involution on `SpectralSpectrum A`. -/
theorem spectralSpectrumInv_involutive {A : Type*} [InvolutionLattice.DeMorganAlgebra A] :
    Function.Involutive (spectralSpectrumInv (A := A)) :=
  fun x ↦ SpectralSpectrum.ext (spectrumInv_spectrumInv x.ofSpectral)

/-- `dualStar spectralSpectrumInv` maps `SpectralSpectrum.basicOpen a` to
`SpectralSpectrum.basicOpen (-a)`. -/
@[simp]
theorem dualStar_spectralSpectrumInv_basicOpen {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    (a : A) :
    dualStar spectralSpectrumInv (SpectralSpectrum.basicOpen a) =
      SpectralSpectrum.basicOpen (InvolutionLattice.inv a) := by
  ext x
  simp

/-- For every De Morgan algebra $A$, `(SpectralSpectrum A, spectralSpectrumInv)` is a De Morgan
spectral space. -/
theorem spectralSpectrum_isDeMorganSpectralSpace (A : Type*)
    [InvolutionLattice.DeMorganAlgebra A] :
    DeMorganSpectralSpace (SpectralSpectrum A) spectralSpectrumInv where
  spectral := inferInstance
  antitone_specLe {_ _} hxy := by
    rw [SpectralSpectrum.specLe_iff_le] at hxy ⊢
    intro a hgy
    rw [mem_spectralSpectrumInv_iff] at hgy ⊢
    exact fun hax ↦ hgy (hxy hax)
  involutive_g := spectralSpectrumInv_involutive
  dualStar_compactOpen {U} hUc hUo := by
    obtain ⟨a, rfl⟩ := SpectralSpectrum.isCompact_and_isOpen_iff.mp ⟨hUc, hUo⟩
    rw [dualStar_spectralSpectrumInv_basicOpen]
    exact ⟨SpectralSpectrum.isCompact_basicOpen _, SpectralSpectrum.isOpen_basicOpen _⟩

/-- Spectral representation homomorphism $\phi : A \to \mathcal{A}_0(\mathcal{S}_0(A))$ sending
$a \in A$ to the compact open set `SpectralSpectrum.basicOpen a`. -/
def spectralRepresentationHom (A : Type*) [InvolutionLattice.DeMorganAlgebra A] :
    DeMorganHom A
      (SpectralCompactOpens (SpectralSpectrum A) spectralSpectrumInv
        (spectralSpectrum_isDeMorganSpectralSpace A)) where
  toFun a := ⟨⟨⟨SpectralSpectrum.basicOpen a, SpectralSpectrum.isCompact_basicOpen a⟩,
    SpectralSpectrum.isOpen_basicOpen a⟩⟩
  map_sup' a b := SetLike.coe_injective (SpectralSpectrum.basicOpen_sup a b)
  map_inf' a b := SetLike.coe_injective (SpectralSpectrum.basicOpen_inf a b)
  map_top' := SetLike.coe_injective SpectralSpectrum.basicOpen_top
  map_bot' := SetLike.coe_injective SpectralSpectrum.basicOpen_bot
  map_inv' a := SetLike.coe_injective <| by
    ext x
    change x ∈ SpectralSpectrum.basicOpen (InvolutionLattice.inv a) ↔
      x ∈ dualStar spectralSpectrumInv (SpectralSpectrum.basicOpen a)
    simp

@[simp]
lemma coe_spectralRepresentationHom_apply {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    (a : A) :
    ((spectralRepresentationHom A a :
        SpectralCompactOpens (SpectralSpectrum A) spectralSpectrumInv
          (spectralSpectrum_isDeMorganSpectralSpace A)) :
      Set (SpectralSpectrum A)) = SpectralSpectrum.basicOpen a := by
  rfl

/-- `spectralRepresentationHom A` is bijective. -/
theorem spectralRepresentationHom_bijective (A : Type*) [InvolutionLattice.DeMorganAlgebra A] :
    Function.Bijective (spectralRepresentationHom A) := by
  refine ⟨fun a b hab ↦ ?_, fun U ↦ ?_⟩
  · refine phiPlus_injective ?_
    ext x
    have hx := Set.ext_iff.mp (congrArg SetLike.coe hab) ⟨x⟩
    simpa using hx
  · obtain ⟨a, ha⟩ :=
      SpectralSpectrum.isCompact_and_isOpen_iff.mp ⟨U.isCompact, U.isOpen⟩
    exact ⟨a, SetLike.coe_injective ha.symm⟩

/-- Spectral representation isomorphism $A \simeq \mathcal{A}_0(\mathcal{S}_0(A))$ for any
De Morgan algebra $A$. -/
noncomputable def spectralRepresentationEquiv (A : Type*)
    [InvolutionLattice.DeMorganAlgebra A] :
    DeMorganEquiv A
      (SpectralCompactOpens (SpectralSpectrum A) spectralSpectrumInv
        (spectralSpectrum_isDeMorganSpectralSpace A)) :=
  DeMorganEquiv.ofBijective (spectralRepresentationHom A)
    (spectralRepresentationHom_bijective A)

@[simp]
lemma coe_spectralRepresentationEquiv_apply {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    (a : A) :
    ((spectralRepresentationEquiv A a :
        SpectralCompactOpens (SpectralSpectrum A) spectralSpectrumInv
          (spectralSpectrum_isDeMorganSpectralSpace A)) :
      Set (SpectralSpectrum A)) = SpectralSpectrum.basicOpen a := by
  rfl

@[simp, grind =]
lemma mem_spectralRepresentationEquiv_iff {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    {a : A} {x : SpectralSpectrum A} :
    x ∈ spectralRepresentationEquiv A a ↔ a ∈ x := by
  rfl

end DeMorganSpectral

end Papers.arxiv_2608_03679
