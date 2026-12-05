module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Spectral duality for some
   modal and residuated groupoid expansions of De Morgan algebras", arXiv:2606.03389 (v1),
   https://arxiv.org/abs/2606.03389v1.
   Original paper copyright (c) 2026 Joseph McDonald, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2606_03389.DeMorganAlgebras
public import Papers.arxiv_2606_03389.SpectralDualityBase

import PaperLib.Logic.NonClassical.ModalAlgebra

/-!
# Spectral Duality for S4 De Morgan Algebras and De Morgan Algebras

Formalizes Section 3 of Joseph McDonald, *Spectral duality for some modal and residuated groupoid
expansions of De Morgan algebras* (`arXiv:2606.03389v1`):

- **Frames and spaces**: `DeMorganFrame`, `S4DeMorganFrame`, `DeMorganSpectralSpace`,
  `S4DeMorganSpectralSpace` (with set operators $U^* = \{x \mid g(x) \notin U\}$ and
  $\nabla_R U = \{y \mid \exists x \in U,\, R\, x\, y\}$).
- **Prime spectrum construction**: for any `S4DeMorganAlgebra A`, equipping
  `PrimeFilterSpectrum A` with $g_A(x) = \{a \mid -a \notin x\}$ and
  $x R_A y \iff \forall a \in x,\, \nabla a \in y$ gives an `S4DeMorganFrame` and an
  `S4DeMorganSpectralSpace` (Lemmas 3.9 and 3.11), and $\phi(a)^* = \phi(-a)$,
  $\nabla_{R_A}\phi(a) = \phi(\nabla a)$ (proved via the Prime Filter Theorem applied to
  ${\uparrow}a$ and $\{b \mid \nabla b \notin x\}$).
- **Dual algebra of compact opens**: for any `S4DeMorganSpectralSpace X`, `CompactOpens X` is an
  `S4DeMorganAlgebra` under $\cap, \cup, (-)^*, \emptyset, X, \nabla_R$ (Lemma 3.12).
- **Algebraic representation and spatial realization**:
  `S4DeMorganAlgebra.repEquiv : A ≃ CompactOpens (PrimeFilterSpectrum A)` (Theorem 3.13),
  `S4DeMorganSpectralSpace.evalHomeomorph`, `evalPrimeFilter_modalRel_iff` (Theorem 3.15), and
  `evalPrimeFilter_invMap` (Theorem 3.16).
- **Spectral frame morphisms and categorical duality**: `S4DMSpectralHom`, `DMSpectralHom`,
  concrete categories `S4DMAlgCat`, `S4DMSpecCat`, `DMAlgCat`, `DMSpecCat`, contravariant functors
  $\mathcal{S}_F$, $\mathcal{A}_F$ (Lemmas 3.22, 3.23), their full faithfulness (Lemmas 3.24, 3.25),
  and the dual equivalences `s4DeMorganDuality : S4DMAlgCatᵒᵖ ≌ S4DMSpecCat` (Theorem 3.26) and
  `deMorganDuality : DMAlgCatᵒᵖ ≌ DMSpecCat` (Theorem 3.29).

## Main declarations

- `DeMorganFrame`, `S4DeMorganFrame`, `DeMorganFrame.starOp`, `S4DeMorganFrame.nablaOp`.
- `DeMorganSpectralSpace`, `S4DeMorganSpectralSpace`.
- `PrimeFilterSpectrum.invMap`, `PrimeFilterSpectrum.modalRel`,
  `PrimeFilterSpectrum.instDeMorganFrame`, `PrimeFilterSpectrum.instS4DeMorganFrame`,
  `PrimeFilterSpectrum.instDeMorganSpectralSpace`,
  `PrimeFilterSpectrum.instS4DeMorganSpectralSpace`.
- `TopologicalSpace.CompactOpens.instDeMorganAlgebra`,
  `TopologicalSpace.CompactOpens.instS4DeMorganAlgebra`.
- `S4DeMorganAlgebra.repEquiv`, `DeMorganAlgebra.repEquiv`.
- `S4DeMorganSpectralSpace.evalHomeomorph`, `S4DeMorganSpectralSpace.evalPrimeFilter_modalRel_iff`,
  `DeMorganSpectralSpace.evalPrimeFilter_invMap`.
- `S4DMSpectralHom`, `DMSpectralHom`, `S4DMAlgCat`, `S4DMSpecCat`, `DMAlgCat`, `DMSpecCat`.
- `s4DMToSpecFunctor`, `s4SpecToDMFunctor`, `s4DeMorganDuality`,
  `dmToSpecFunctor`, `dmSpecToDMFunctor`, `deMorganDuality`.

## Source correspondence

From `main.tex` (Section 3, `arXiv:2606.03389v1`):

- Definition 3.2 (`\label{de morgan frame}`, lines 211–220): `S4DeMorganFrame`, `DeMorganFrame`,
  `DeMorganFrame.starOp`, `S4DeMorganFrame.nablaOp`.
- Definition 3.3 (`\label{modal de morgan spectral space}`, lines 222–230):
  `S4DeMorganSpectralSpace`.
- Definition 3.6 (`\label{prime spectrum}`, lines 272–281): `PrimeFilterSpectrum.invMap`,
  `PrimeFilterSpectrum.modalRel`.
- Lemma 3.9 (`\label{lemma 3.9}`, lines 311–323) & Remark 3.10 (lines 324–326):
  `PrimeFilterSpectrum.invMap_antitone`, `PrimeFilterSpectrum.invMap_invMap`,
  `PrimeFilterSpectrum.instDeMorganFrame`, `PrimeFilterSpectrum.modalRel_refl`,
  `PrimeFilterSpectrum.modalRel_trans`, `PrimeFilterSpectrum.instS4DeMorganFrame`,
  `PrimeFilterSpectrum.not_isPFilter_invCompl_principal_top_deMorganDiamond`,
  `PrimeFilterSpectrum.invMap_eq_id_of_booleanAlgebra`.
- Lemma 3.11 (`\label{lemma 3.11}`, lines 327–343):
  `PrimeFilterSpectrum.instS4DeMorganSpectralSpace`.
- Lemma 3.12 (`\label{space to algebra}`, lines 345–357):
  `TopologicalSpace.CompactOpens.instS4DeMorganAlgebra`.
- Theorem 3.13 (`\label{rep theorem}`, lines 358–366): `S4DeMorganAlgebra.repEquiv`.
- Theorem 3.14 (`\label{homeo}`, lines 370–389): `S4DeMorganSpectralSpace.evalHomeomorph`.
- Theorem 3.15 (`\label{relaitonal iso}`, lines 393–398):
  `S4DeMorganSpectralSpace.evalPrimeFilter_modalRel_iff`.
- Theorem 3.16 (`\label{theorem 3.16}`, lines 399–413):
  `DeMorganSpectralSpace.evalPrimeFilter_invMap`.
- Definitions 3.17–3.21 (`\label{spectral frame morphism}`, `\label{category of spec spaces}`,
  lines 416–458) & Proposition 3.20 (`\label{composition}`): `S4DMAlgCat`, `S4DMSpectralHom`,
  `S4DMSpectralHom.comp`, `S4DMSpecCat`.
- Lemma 3.22 (`\label{homo to spec}`, lines 459–490): `S4DeMorganHom.comapSpectralHom`.
- Lemma 3.23 (`\label{spec to homo}`, lines 493–506): `S4DMSpectralHom.comapAlgebraHom`.
- Lemma 3.24 (`\label{fully faithful 1}`, lines 509–516): `s4DMToSpecFunctorFullyFaithful`.
- Lemma 3.25 (`\label{fully faithful 2}`, lines 518–525): `s4SpecToDMFunctorFullyFaithful`.
- Theorem 3.26 (`\label{duality}`, lines 526–538): `s4DeMorganDuality`.
- Definitions 3.27–3.28 (lines 540–554) & Theorem 3.29 (`\label{dem duality}`, lines 557–562):
  `DeMorganSpectralSpace`, `DMSpectralHom`, `DMAlgCat`, `DMSpecCat`, `deMorganDuality`.
-/

@[expose] public section

open CategoryTheory InvolutionLattice TopologicalSpace Topology

namespace Papers.arxiv_2606_03389

/-! ### De Morgan frames and S4 De Morgan frames -/

/-- A *De Morgan frame* is a partially ordered set `X` equipped with an order-reversing involution
`invMap : X → X`. -/
class DeMorganFrame (X : Type*) extends PartialOrder X where
  /-- Order-reversing involution $g : X \to X$. -/
  invMap : X → X
  /-- Order-inversion: $x \le y \implies g(y) \le g(x)$. -/
  invMap_antitone : Antitone invMap
  /-- Involution: $g(g(x)) = x$. -/
  invMap_invMap (x : X) : invMap (invMap x) = x

/-- An *S4 De Morgan frame* is a De Morgan frame equipped with a reflexive transitive binary
relation `modalRel : X → X → Prop`. -/
class S4DeMorganFrame (X : Type*) extends DeMorganFrame X where
  /-- Accessibility relation $R \subseteq X \times X$. -/
  modalRel : X → X → Prop
  /-- Reflexivity of $R$. -/
  modalRel_refl (x : X) : modalRel x x
  /-- Transitivity of $R$. -/
  modalRel_trans {x y z : X} : modalRel x y → modalRel y z → modalRel x z

namespace DeMorganFrame

/-- The star complement operator $U^* = \{x \in X \mid g(x) \notin U\}$ induced by an involution
`g : X → X`. -/
def starOp {X : Type*} (g : X → X) (U : Set X) : Set X := {x | g x ∉ U}

/-- Explicit formula for `DeMorganFrame.starOp`. -/
lemma starOp_def {X : Type*} (g : X → X) (U : Set X) : starOp g U = {x | g x ∉ U} := rfl

/-- Membership characterization of `DeMorganFrame.starOp`. -/
@[simp, grind =]
lemma mem_starOp_iff {X : Type*} {g : X → X} {U : Set X} {x : X} :
    x ∈ starOp g U ↔ g x ∉ U := Iff.rfl

/-- `starOp` is order-reversing with respect to subset inclusion. -/
theorem starOp_antitone {X : Type*} (g : X → X) : Antitone (starOp g) :=
  fun _ _ hUV _ hx h ↦ hx (hUV h)

/-- `starOp g` is an involution whenever `g` is an involution. -/
@[simp, grind =]
theorem starOp_starOp {X : Type*} {g : X → X} (hg : Function.Involutive g) (U : Set X) :
    starOp g (starOp g U) = U := by
  ext x
  simp only [mem_starOp_iff, not_not, hg x]

/-- Preimage commutes with `starOp` along a map commuting with `g`. -/
theorem preimage_starOp {X Y : Type*} {gX : X → X} {gY : Y → Y} {f : X → Y}
    (hfg : ∀ x, f (gX x) = gY (f x)) (U : Set Y) :
    f ⁻¹' starOp gY U = starOp gX (f ⁻¹' U) := by
  ext x
  simp only [Set.mem_preimage, mem_starOp_iff, ← hfg x]

end DeMorganFrame

namespace S4DeMorganFrame

/-- The relational image operator $\nabla_R U = R[U] = \{y \in X \mid \exists x \in U,\, R x y\}$
induced by a binary relation `R : X → X → Prop`. -/
def nablaOp {X : Type*} (R : X → X → Prop) (U : Set X) : Set X := {y | ∃ x ∈ U, R x y}

/-- Explicit formula for `S4DeMorganFrame.nablaOp`. -/
lemma nablaOp_def {X : Type*} (R : X → X → Prop) (U : Set X) :
    nablaOp R U = {y | ∃ x ∈ U, R x y} := rfl

/-- Membership characterization of `S4DeMorganFrame.nablaOp`. -/
@[simp, grind =]
lemma mem_nablaOp_iff {X : Type*} {R : X → X → Prop} {U : Set X} {y : X} :
    y ∈ nablaOp R U ↔ ∃ x ∈ U, R x y := Iff.rfl

/-- `nablaOp R ∅ = ∅`. -/
@[simp, grind =]
theorem nablaOp_empty {X : Type*} (R : X → X → Prop) : nablaOp R ∅ = ∅ := by
  ext y; simp

/-- `nablaOp R (U ∪ V) = nablaOp R U ∪ nablaOp R V`. -/
@[simp, grind =]
theorem nablaOp_union {X : Type*} (R : X → X → Prop) (U V : Set X) :
    nablaOp R (U ∪ V) = nablaOp R U ∪ nablaOp R V := by
  ext y
  simp only [mem_nablaOp_iff, Set.mem_union]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hxy⟩) (fun h ↦ Or.inr ⟨x, h, hxy⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hxy⟩ ↦ ⟨x, Or.inl hx, hxy⟩)
      (fun ⟨x, hx, hxy⟩ ↦ ⟨x, Or.inr hx, hxy⟩)⟩

/-- If `R` is reflexive, then `U ⊆ nablaOp R U`. -/
theorem subset_nablaOp {X : Type*} {R : X → X → Prop} (hrefl : ∀ x, R x x) (U : Set X) :
    U ⊆ nablaOp R U :=
  fun x hx ↦ ⟨x, hx, hrefl x⟩

/-- If `R` is transitive, then `nablaOp R (nablaOp R U) ⊆ nablaOp R U`. -/
theorem nablaOp_nablaOp_subset {X : Type*} {R : X → X → Prop}
    (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z) (U : Set X) :
    nablaOp R (nablaOp R U) ⊆ nablaOp R U := by
  rintro x ⟨y, ⟨z, hz, hzy⟩, hyx⟩
  exact ⟨z, hz, htrans hzy hyx⟩

end S4DeMorganFrame

/-! ### De Morgan spectral spaces and S4 De Morgan spectral spaces -/

/-- A *De Morgan spectral space* is a spectral space `X` equipped with a
specialization-order-inverting involution `invMap : X → X` (meaning `y ⤳ x → invMap x ⤳ invMap y`,
corresponding to $x \leqslant y \implies g(y) \leqslant g(x)$) such that `starOp invMap U` is
compact open whenever `U` is compact open. -/
class DeMorganSpectralSpace (X : Type*) [TopologicalSpace X] extends SpectralSpace X where
  /-- Specialization-inverting involution $g : X \to X$. -/
  invMap : X → X
  /-- Specialization-inversion: if $x \leqslant y$ (`y ⤳ x`), then $g(y) \leqslant g(x)$
  (`invMap x ⤳ invMap y`). -/
  invMap_specializes : ∀ ⦃x y : X⦄, y ⤳ x → invMap x ⤳ invMap y
  /-- Involution: $g(g(x)) = x$. -/
  invMap_invMap (x : X) : invMap (invMap x) = x
  /-- Closure of compact opens under `starOp`: if $U \in \Omega(X)$, then $U^* \in \Omega(X)$. -/
  isCompact_starOp {U : Set X} : IsCompact U → IsOpen U → IsCompact (DeMorganFrame.starOp invMap U)
  /-- Openness of `starOp` on compact opens: if $U \in \Omega(X)$, then $U^* \in O(X)$. -/
  isOpen_starOp {U : Set X} : IsCompact U → IsOpen U → IsOpen (DeMorganFrame.starOp invMap U)

/-- An *S4 De Morgan spectral space* is a De Morgan spectral space `X` equipped with a reflexive
transitive relation `modalRel` such that $\nabla_R U \in \Omega(X)$ for every $U \in \Omega(X)$ and
non-related points are separated: if `¬ modalRel x y`, there exists $U \in \Omega(X)$ with $x \in U$
and $y \notin \nabla_R U$. -/
class S4DeMorganSpectralSpace (X : Type*) [TopologicalSpace X] extends
    DeMorganSpectralSpace X where
  /-- Reflexive transitive accessibility relation $R \subseteq X \times X$. -/
  modalRel : X → X → Prop
  /-- Reflexivity of $R$. -/
  modalRel_refl (x : X) : modalRel x x
  /-- Transitivity of $R$. -/
  modalRel_trans {x y z : X} : modalRel x y → modalRel y z → modalRel x z
  /-- Compactness of $\nabla_R U$ for $U \in \Omega(X)$. -/
  isCompact_nablaOp {U : Set X} :
    IsCompact U → IsOpen U → IsCompact (S4DeMorganFrame.nablaOp modalRel U)
  /-- Openness of $\nabla_R U$ for $U \in \Omega(X)$. -/
  isOpen_nablaOp {U : Set X} :
    IsCompact U → IsOpen U → IsOpen (S4DeMorganFrame.nablaOp modalRel U)
  /-- Relational separation by compact opens: if $\neg (x R y)$, there exists $U \in \Omega(X)$
  with $x \in U$ and $y \notin \nabla_R U$. -/
  exists_compactOpen_sep_of_not_modalRel {x y : X} :
    ¬ modalRel x y → ∃ U : CompactOpens X, x ∈ U ∧ y ∉ S4DeMorganFrame.nablaOp modalRel (U : Set X)

namespace DeMorganSpectralSpace

variable {X : Type*} [TopologicalSpace X] [DeMorganSpectralSpace X]

/-- The specialization poset `Specialization X` of a De Morgan spectral space forms a
`DeMorganFrame`. -/
@[instance_reducible]
def toDeMorganFrame : DeMorganFrame (Specialization X) where
  invMap x := Specialization.toEquiv (invMap (Specialization.ofEquiv x))
  invMap_antitone _ _ h := invMap_specializes h
  invMap_invMap x := congrArg Specialization.toEquiv (invMap_invMap (Specialization.ofEquiv x))

/-- `starOp` on `CompactOpens X` for a De Morgan spectral space `X`. -/
def starCompactOpen (U : CompactOpens X) : CompactOpens X :=
  ⟨⟨DeMorganFrame.starOp invMap (U : Set X), isCompact_starOp U.isCompact U.isOpen⟩,
    isOpen_starOp U.isCompact U.isOpen⟩

/-- Carrier of `DeMorganSpectralSpace.starCompactOpen`. -/
@[simp, grind =]
lemma coe_starCompactOpen (U : CompactOpens X) :
    (starCompactOpen U : Set X) = DeMorganFrame.starOp invMap (U : Set X) := rfl

/-- Membership in `DeMorganSpectralSpace.starCompactOpen`. -/
@[simp, grind =]
lemma mem_starCompactOpen_iff (U : CompactOpens X) (x : X) :
    x ∈ starCompactOpen U ↔ invMap x ∉ U := Iff.rfl

end DeMorganSpectralSpace

namespace S4DeMorganSpectralSpace

variable {X : Type*} [TopologicalSpace X] [S4DeMorganSpectralSpace X]

/-- The specialization poset `Specialization X` of an S4 De Morgan spectral space forms an
`S4DeMorganFrame`. -/
@[instance_reducible]
def toS4DeMorganFrame : S4DeMorganFrame (Specialization X) where
  __ := DeMorganSpectralSpace.toDeMorganFrame (X := X)
  modalRel x y := modalRel (Specialization.ofEquiv x) (Specialization.ofEquiv y)
  modalRel_refl x := modalRel_refl (Specialization.ofEquiv x)
  modalRel_trans h₁ h₂ := modalRel_trans h₁ h₂

/-- `nablaOp` on `CompactOpens X` for an S4 De Morgan spectral space `X`. -/
def nablaCompactOpen (U : CompactOpens X) : CompactOpens X :=
  ⟨⟨S4DeMorganFrame.nablaOp modalRel (U : Set X), isCompact_nablaOp U.isCompact U.isOpen⟩,
    isOpen_nablaOp U.isCompact U.isOpen⟩

/-- Carrier of `S4DeMorganSpectralSpace.nablaCompactOpen`. -/
@[simp, grind =]
lemma coe_nablaCompactOpen (U : CompactOpens X) :
    (nablaCompactOpen U : Set X) = S4DeMorganFrame.nablaOp modalRel (U : Set X) := rfl

/-- Membership in `S4DeMorganSpectralSpace.nablaCompactOpen`. -/
@[simp, grind =]
lemma mem_nablaCompactOpen_iff (U : CompactOpens X) (y : X) :
    y ∈ nablaCompactOpen U ↔ ∃ x ∈ U, modalRel x y := Iff.rfl

end S4DeMorganSpectralSpace

/-! ### Dual algebra $\mathcal{A}_0(X) = \Omega(X)$ -/

namespace TopologicalSpace.CompactOpens

/-- The compact open subsets of a `DeMorganSpectralSpace X` form a `DeMorganAlgebra`. -/
instance instDeMorganAlgebra {X : Type*} [TopologicalSpace X] [DeMorganSpectralSpace X] :
    DeMorganAlgebra (CompactOpens X) where
  inv := DeMorganSpectralSpace.starCompactOpen
  inv_antitone _ _ hUV := DeMorganFrame.starOp_antitone DeMorganSpectralSpace.invMap hUV
  inv_inv U := CompactOpens.ext
    (DeMorganFrame.starOp_starOp DeMorganSpectralSpace.invMap_invMap (U : Set X))

/-- Carrier of `InvolutionLattice.inv` on `CompactOpens X` of a `DeMorganSpectralSpace`. -/
@[simp, grind =]
lemma coe_inv {X : Type*} [TopologicalSpace X] [DeMorganSpectralSpace X] (U : CompactOpens X) :
    ((InvolutionLattice.inv U : CompactOpens X) : Set X) =
      DeMorganFrame.starOp DeMorganSpectralSpace.invMap (U : Set X) := rfl

/-- Membership in `InvolutionLattice.inv U` on `CompactOpens X`. -/
@[simp, grind =]
lemma mem_inv_iff {X : Type*} [TopologicalSpace X] [DeMorganSpectralSpace X]
    (U : CompactOpens X) (x : X) :
    x ∈ InvolutionLattice.inv U ↔ DeMorganSpectralSpace.invMap x ∉ U := Iff.rfl

/-- The compact open subsets of an `S4DeMorganSpectralSpace X` form an `S4DeMorganAlgebra`. -/
instance instS4DeMorganAlgebra {X : Type*} [TopologicalSpace X] [S4DeMorganSpectralSpace X] :
    S4DeMorganAlgebra (CompactOpens X) where
  nabla := S4DeMorganSpectralSpace.nablaCompactOpen
  nabla_sup U V := CompactOpens.ext
    (S4DeMorganFrame.nablaOp_union S4DeMorganSpectralSpace.modalRel (U : Set X) (V : Set X))
  nabla_bot := CompactOpens.ext (S4DeMorganFrame.nablaOp_empty S4DeMorganSpectralSpace.modalRel)
  le_nabla U := S4DeMorganFrame.subset_nablaOp S4DeMorganSpectralSpace.modalRel_refl (U : Set X)
  nabla_nabla_le U := S4DeMorganFrame.nablaOp_nablaOp_subset (R := S4DeMorganSpectralSpace.modalRel)
    (fun _ _ _ h₁ h₂ ↦ S4DeMorganSpectralSpace.modalRel_trans h₁ h₂) (U : Set X)

/-- Carrier of `S4DeMorganAlgebra.nabla` on `CompactOpens X`. -/
@[simp, grind =]
lemma coe_nabla {X : Type*} [TopologicalSpace X] [S4DeMorganSpectralSpace X] (U : CompactOpens X) :
    ((S4DeMorganAlgebra.nabla U : CompactOpens X) : Set X) =
      S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (U : Set X) := rfl

/-- Membership in `S4DeMorganAlgebra.nabla U` on `CompactOpens X`. -/
@[simp, grind =]
lemma mem_nabla_iff {X : Type*} [TopologicalSpace X] [S4DeMorganSpectralSpace X]
    (U : CompactOpens X) (y : X) :
    y ∈ S4DeMorganAlgebra.nabla U ↔ ∃ x ∈ U, S4DeMorganSpectralSpace.modalRel x y := Iff.rfl

end TopologicalSpace.CompactOpens

/-! ### Prime spectrum $\mathcal{S}_0(A)$ of De Morgan and S4 De Morgan algebras -/

namespace PrimeFilterSpectrum

section DeMorgan

variable {A : Type*} [DeMorganAlgebra A]

/-- The Bimbó involution $g_A(x) = \{a \in A \mid -a \notin x\}$ on the prime filter spectrum
$\mathfrak{P}(A)$ of a De Morgan algebra `A`. -/
def invMap (x : PrimeFilterSpectrum A) : PrimeFilterSpectrum A where
  toPFilter :=
    (Order.IsPFilter.of_def (F := {a : A | inv a ∉ x})
      ⟨⊤, by
        simp only [Set.mem_ofPred_eq, InvolutionLattice.inv_top, bot_notMem,
          not_false_eq_true]⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, by
        simp only [Set.mem_ofPred_eq, InvolutionLattice.inv_inf, sup_mem_iff, not_or]
        exact ⟨ha, hb⟩, inf_le_left, inf_le_right⟩)
      (fun hab ha h ↦ ha (x.mem_of_le (inv_antitone hab) h))).toPFilter
  isPrime' := by
    refine ⟨⟨?_, ⟨⊥, ?_⟩, ?_⟩⟩
    · intro a b hab hb ha
      exact hb (fun h ↦ ha (x.mem_of_le (inv_antitone hab) h))
    · change ¬ (inv (⊥ : A) ∉ x)
      simp
    · intro a ha b hb
      refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
      change ¬ (inv (a ⊔ b) ∉ x)
      rw [not_not, InvolutionLattice.inv_sup, inf_mem_iff]
      exact ⟨not_not.mp ha, not_not.mp hb⟩

/-- Membership characterization of `PrimeFilterSpectrum.invMap`. -/
@[simp, grind =]
lemma mem_invMap_iff {x : PrimeFilterSpectrum A} {a : A} : a ∈ invMap x ↔ inv a ∉ x := Iff.rfl

/-- `PrimeFilterSpectrum.invMap` is order-reversing with respect to inclusion. -/
theorem invMap_antitone : Antitone (invMap (A := A)) :=
  fun _ _ hxy _ ha h ↦ ha (hxy h)

/-- `PrimeFilterSpectrum.invMap` is an involution. -/
@[simp, grind =]
theorem invMap_invMap (x : PrimeFilterSpectrum A) : invMap (invMap x) = x := by
  ext a
  simp only [mem_invMap_iff, not_not, InvolutionLattice.inv_inv]

/-- `PrimeFilterSpectrum A` equipped with inclusion and `invMap` is a `DeMorganFrame`. -/
instance instDeMorganFrame : DeMorganFrame (PrimeFilterSpectrum A) where
  invMap := invMap
  invMap_antitone := invMap_antitone
  invMap_invMap := invMap_invMap

/-- On `PrimeFilterSpectrum A`, `starOp invMap (phi a) = phi (inv a)`. -/
@[simp, grind =]
theorem starOp_phi (a : A) : DeMorganFrame.starOp invMap (phi a) = phi (inv a) := by
  ext x
  simp only [DeMorganFrame.mem_starOp_iff, mem_phi_iff, mem_invMap_iff, not_not]

/-- For a non-prime filter $F$ on a De Morgan algebra `A`, the set $\{a \in A \mid -a \notin F\}$
need not be a filter: on `DeMorganDiamond`, taking $F = {\uparrow}\top = \{\top\}$ yields a set
containing both incomparable atoms $(\mathrm{true}, \mathrm{false})$ and
$(\mathrm{false}, \mathrm{true})$ while omitting their meet $\bot$. -/
theorem not_isPFilter_invCompl_principal_top_deMorganDiamond :
    ¬ Order.IsPFilter {a : DeMorganDiamond |
        InvolutionLattice.inv a ∉ Order.PFilter.principal (⊤ : DeMorganDiamond)} := by
  intro h
  have ha : (⟨true, false⟩ : DeMorganDiamond) ∈ h.toPFilter := by
    change InvolutionLattice.inv (DeMorganDiamond.mk true false) ∉ Order.PFilter.principal ⊤
    rw [Order.PFilter.mem_principal]
    decide
  have hb : (⟨false, true⟩ : DeMorganDiamond) ∈ h.toPFilter := by
    change InvolutionLattice.inv (DeMorganDiamond.mk false true) ∉ Order.PFilter.principal ⊤
    rw [Order.PFilter.mem_principal]
    decide
  have hab : (⟨true, false⟩ : DeMorganDiamond) ⊓ ⟨false, true⟩ ∈ h.toPFilter :=
    h.toPFilter.inf_mem ha hb
  change InvolutionLattice.inv ((⟨true, false⟩ : DeMorganDiamond) ⊓ ⟨false, true⟩) ∉
    Order.PFilter.principal ⊤ at hab
  exact hab (Order.PFilter.mem_principal.mpr (by decide))

/-- On a Boolean algebra, `PrimeFilterSpectrum.invMap` is the identity map on prime filters
(ultrafilters). -/
theorem invMap_eq_id_of_booleanAlgebra {B : Type*} [BooleanAlgebra B]
    (x : PrimeFilterSpectrum B) : invMap x = x := by
  ext a
  rw [mem_invMap_iff, BooleanAlgebra.inv_eq_compl]
  refine ⟨fun hac ↦ ?_, fun ha hac ↦ ?_⟩
  · have htop : a ⊔ aᶜ ∈ x := by rw [sup_compl_eq_top]; exact x.top_mem
    exact (sup_mem_iff.mp htop).resolve_right hac
  · have hbot : a ⊓ aᶜ ∈ x := inf_mem_iff.mpr ⟨ha, hac⟩
    rw [inf_compl_eq_bot] at hbot
    exact x.bot_notMem hbot

/-- The prime filter spectrum of any De Morgan algebra `A` is a `DeMorganSpectralSpace`. -/
instance instDeMorganSpectralSpace : DeMorganSpectralSpace (PrimeFilterSpectrum A) where
  invMap := invMap
  invMap_specializes := fun _ _ h ↦
    specializes_iff_le.mpr (invMap_antitone (specializes_iff_le.mp h))
  invMap_invMap := invMap_invMap
  isCompact_starOp := fun hUc hUo ↦ by
    obtain ⟨a, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hUc hUo
    rw [starOp_phi]
    exact isCompact_phi (inv a)
  isOpen_starOp := fun hUc hUo ↦ by
    obtain ⟨a, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hUc hUo
    rw [starOp_phi]
    exact isOpen_phi (inv a)

end DeMorgan

section S4DeMorgan

variable {A : Type*} [S4DeMorganAlgebra A]

/-- The canonical accessibility relation $R_A$ on $\mathfrak{P}(A)$ given by
$x R_A y \iff \forall a \in x,\, \nabla a \in y$. -/
def modalRel (x y : PrimeFilterSpectrum A) : Prop :=
  ∀ ⦃a : A⦄, a ∈ x → S4DeMorganAlgebra.nabla a ∈ y

/-- Unfolding characterization of `PrimeFilterSpectrum.modalRel`. -/
@[grind =]
lemma modalRel_iff {x y : PrimeFilterSpectrum A} :
    modalRel x y ↔ ∀ ⦃a : A⦄, a ∈ x → S4DeMorganAlgebra.nabla a ∈ y := Iff.rfl

/-- `PrimeFilterSpectrum.modalRel` is reflexive. -/
theorem modalRel_refl (x : PrimeFilterSpectrum A) : modalRel x x :=
  fun a ha ↦ x.mem_of_le (S4DeMorganAlgebra.le_nabla a) ha

/-- `PrimeFilterSpectrum.modalRel` is transitive. -/
theorem modalRel_trans {x y z : PrimeFilterSpectrum A} (hxy : modalRel x y) (hyz : modalRel y z) :
    modalRel x z :=
  fun a ha ↦ z.mem_of_le (S4DeMorganAlgebra.nabla_nabla_le a) (hyz (hxy ha))

/-- `PrimeFilterSpectrum A` equipped with inclusion, `invMap`, and `modalRel` is an
`S4DeMorganFrame`. -/
instance instS4DeMorganFrame : S4DeMorganFrame (PrimeFilterSpectrum A) where
  modalRel := modalRel
  modalRel_refl := modalRel_refl
  modalRel_trans := modalRel_trans

/-- On `PrimeFilterSpectrum A`, $\nabla_{R_A}\phi(a) = \phi(\nabla a)$ for every $a \in A$, proved
via the Prime Filter Theorem on ${\uparrow}a$ and the ideal $\{b \in A \mid \nabla b \notin x\}$.
-/
@[simp, grind =]
theorem nablaOp_phi (a : A) :
    S4DeMorganFrame.nablaOp modalRel (phi a) = phi (S4DeMorganAlgebra.nabla a) := by
  ext x
  simp only [S4DeMorganFrame.mem_nablaOp_iff, mem_phi_iff]
  constructor
  · rintro ⟨y, hay, hyx⟩
    exact hyx hay
  · intro hna
    let Iset : Set A := {b : A | S4DeMorganAlgebra.nabla b ∉ x}
    have hI : Order.IsIdeal Iset := by
      refine ⟨?_, ⟨⊥, by simp [Iset, S4DeMorganAlgebra.nabla_bot]⟩, ?_⟩
      · intro b₁ b₂ hb₁₂ hb₂ hb₁
        exact hb₂ (x.mem_of_le (S4DeMorganAlgebra.nabla_mono hb₁₂) hb₁)
      · intro b₁ hb₁ b₂ hb₂
        refine ⟨b₁ ⊔ b₂, ?_, le_sup_left, le_sup_right⟩
        change S4DeMorganAlgebra.nabla (b₁ ⊔ b₂) ∉ x
        rw [S4DeMorganAlgebra.nabla_sup, sup_mem_iff, not_or]
        exact ⟨hb₁, hb₂⟩
    have hdisj : Disjoint (Order.PFilter.principal a : Set A) (hI.toIdeal : Set A) := by
      rw [Set.disjoint_left]
      intro c hac hcI
      exact hcI
        (x.mem_of_le (S4DeMorganAlgebra.nabla_mono (Order.PFilter.mem_principal.mp hac)) hna)
    obtain ⟨P, hP, haP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    refine ⟨⟨P, hP⟩, haP (Order.PFilter.mem_principal.mpr le_rfl), fun b hbP ↦ ?_⟩
    by_contra hnb
    exact Set.disjoint_left.mp hPI hbP hnb

/-- For any `S4DeMorganAlgebra A`, `PrimeFilterSpectrum A` with `invMap` and `modalRel` is an
`S4DeMorganSpectralSpace`. -/
instance instS4DeMorganSpectralSpace : S4DeMorganSpectralSpace (PrimeFilterSpectrum A) where
  modalRel := modalRel
  modalRel_refl := modalRel_refl
  modalRel_trans := modalRel_trans
  isCompact_nablaOp := fun hUc hUo ↦ by
    obtain ⟨a, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hUc hUo
    rw [nablaOp_phi]
    exact isCompact_phi (S4DeMorganAlgebra.nabla a)
  isOpen_nablaOp := fun hUc hUo ↦ by
    obtain ⟨a, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hUc hUo
    rw [nablaOp_phi]
    exact isOpen_phi (S4DeMorganAlgebra.nabla a)
  exists_compactOpen_sep_of_not_modalRel := fun {x y} hnot ↦ by
    simp only [modalRel_iff, not_forall] at hnot
    obtain ⟨a, hax, hnay⟩ := hnot
    refine ⟨phiCompactOpen a, hax, ?_⟩
    rw [coe_phiCompactOpen, nablaOp_phi]
    exact hnay

end S4DeMorgan

end PrimeFilterSpectrum

/-! ### Representation theorems and spatial realization -/

namespace DeMorganAlgebra

/-- Algebraic representation for De Morgan algebras: every `DeMorganAlgebra A` is isomorphic to
`CompactOpens (PrimeFilterSpectrum A)`. -/
noncomputable def repEquiv (A : Type*) [DeMorganAlgebra A] :
    DeMorganEquiv A (CompactOpens (PrimeFilterSpectrum A)) where
  toRelIso := PrimeFilterSpectrum.phiOrderIso
  map_inv' a := CompactOpens.ext (PrimeFilterSpectrum.starOp_phi a).symm

/-- Evaluation of `DeMorganAlgebra.repEquiv`. -/
@[simp, grind =]
lemma repEquiv_apply {A : Type*} [DeMorganAlgebra A] (a : A) :
    repEquiv A a = PrimeFilterSpectrum.phiCompactOpen a := rfl

end DeMorganAlgebra

namespace S4DeMorganAlgebra

/-- Every `S4DeMorganAlgebra A` is isomorphic to
$\mathcal{A}_0(\mathcal{S}_0(A)) = \Omega(\mathfrak{P}(A))$. -/
noncomputable def repEquiv (A : Type*) [S4DeMorganAlgebra A] :
    S4DeMorganEquiv A (CompactOpens (PrimeFilterSpectrum A)) where
  toDeMorganEquiv := DeMorganAlgebra.repEquiv A
  map_nabla' a := CompactOpens.ext (PrimeFilterSpectrum.nablaOp_phi a).symm

/-- Evaluation of `S4DeMorganAlgebra.repEquiv`. -/
@[simp, grind =]
lemma repEquiv_apply {A : Type*} [S4DeMorganAlgebra A] (a : A) :
    repEquiv A a = PrimeFilterSpectrum.phiCompactOpen a := rfl

end S4DeMorganAlgebra

namespace DeMorganSpectralSpace

variable {X : Type*} [TopologicalSpace X] [DeMorganSpectralSpace X]

/-- For any De Morgan spectral space `X` (and in particular any S4 De Morgan spectral space),
spatial evaluation commutes with the involution: $\psi(g(x)) = g_{\Omega(X)}(\psi(x))$. -/
theorem evalPrimeFilter_invMap (x : X) :
    SpectralSpace.evalPrimeFilter (invMap x) =
      PrimeFilterSpectrum.invMap (SpectralSpace.evalPrimeFilter x) := by
  ext U
  simp only [SpectralSpace.mem_evalPrimeFilter_iff, PrimeFilterSpectrum.mem_invMap_iff,
    TopologicalSpace.CompactOpens.mem_inv_iff, not_not]

end DeMorganSpectralSpace

namespace S4DeMorganSpectralSpace

variable {X : Type*} [TopologicalSpace X] [S4DeMorganSpectralSpace X]

/-- Every S4 De Morgan spectral space `X` is homeomorphic to `PrimeFilterSpectrum (CompactOpens X)`.
-/
noncomputable def evalHomeomorph : X ≃ₜ PrimeFilterSpectrum (CompactOpens X) :=
  SpectralSpace.evalHomeomorph

/-- Evaluation of `S4DeMorganSpectralSpace.evalHomeomorph`. -/
@[simp, grind =]
lemma evalHomeomorph_apply (x : X) : evalHomeomorph x = SpectralSpace.evalPrimeFilter x := rfl

/-- Spatial evaluation $\psi$ is a relational isomorphism between $\langle X; R \rangle$ and
$\langle \mathfrak{P}(\Omega(X)); R_{\Omega(X)} \rangle$:
$x R y \iff \psi(x) R_{\Omega(X)} \psi(y)$. -/
theorem evalPrimeFilter_modalRel_iff {x y : X} :
    modalRel x y ↔
      PrimeFilterSpectrum.modalRel
        (SpectralSpace.evalPrimeFilter x) (SpectralSpace.evalPrimeFilter y) := by
  constructor
  · intro hxy U hxU
    exact ⟨x, hxU, hxy⟩
  · intro h
    by_contra hnot
    obtain ⟨U, hxU, hyU⟩ := exists_compactOpen_sep_of_not_modalRel hnot
    exact hyU (h hxU)

end S4DeMorganSpectralSpace

/-! ### Spectral frame morphisms -/

/-- A *spectral frame morphism* between De Morgan spectral spaces is a spectral map `f : X → Y`
satisfying `f (invMap x) = invMap (f x)`. -/
structure DMSpectralHom (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [DeMorganSpectralSpace X] [DeMorganSpectralSpace Y] extends SpectralMap X Y where
  /-- Equivariance with respect to the De Morgan involution $g$. -/
  map_invMap' (x : X) :
    toFun (DeMorganSpectralSpace.invMap x) = DeMorganSpectralSpace.invMap (toFun x)

namespace DMSpectralHom

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [DeMorganSpectralSpace X] [DeMorganSpectralSpace Y] [DeMorganSpectralSpace Z]

/-- `FunLike` instance for `DMSpectralHom`. -/
instance instFunLike : FunLike (DMSpectralHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    have : f = g := DFunLike.coe_injective h
    subst this; rfl

/-- `SpectralMapClass` instance for `DMSpectralHom`. -/
instance instSpectralMapClass : SpectralMapClass (DMSpectralHom X Y) X Y where
  map_spectral f := f.spectral'

/-- Extensionality for `DMSpectralHom`. -/
@[ext]
theorem ext {f g : DMSpectralHom X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Equivariance of a `DMSpectralHom` with respect to `DeMorganSpectralSpace.invMap`. -/
@[simp, grind =]
theorem map_invMap (f : DMSpectralHom X Y) (x : X) :
    f (DeMorganSpectralSpace.invMap x) = DeMorganSpectralSpace.invMap (f x) := f.map_invMap' x

variable (X) in
/-- Identity `DMSpectralHom`. -/
protected def id : DMSpectralHom X X where
  toSpectralMap := SpectralMap.id X
  map_invMap' _ := rfl

/-- Evaluation of `DMSpectralHom.id`. -/
@[simp, grind =]
lemma id_apply (x : X) : DMSpectralHom.id X x = x := rfl

/-- Composition of `DMSpectralHom`s. -/
def comp (g : DMSpectralHom Y Z) (f : DMSpectralHom X Y) : DMSpectralHom X Z where
  toSpectralMap := g.toSpectralMap.comp f.toSpectralMap
  map_invMap' x := by
    change g (f (DeMorganSpectralSpace.invMap x)) = DeMorganSpectralSpace.invMap (g (f x))
    rw [f.map_invMap, g.map_invMap]

/-- Evaluation of `DMSpectralHom.comp`. -/
@[simp, grind =]
lemma comp_apply (g : DMSpectralHom Y Z) (f : DMSpectralHom X Y) (x : X) :
    g.comp f x = g (f x) := rfl

/-- Left identity law for `DMSpectralHom.comp`. -/
@[simp]
lemma id_comp (f : DMSpectralHom X Y) : (DMSpectralHom.id Y).comp f = f := rfl

/-- Right identity law for `DMSpectralHom.comp`. -/
@[simp]
lemma comp_id (f : DMSpectralHom X Y) : f.comp (DMSpectralHom.id X) = f := rfl

/-- Associativity of `DMSpectralHom.comp`. -/
@[simp]
lemma comp_assoc {W : Type*} [TopologicalSpace W] [DeMorganSpectralSpace W]
    (h : DMSpectralHom Z W) (g : DMSpectralHom Y Z) (f : DMSpectralHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Preimage along a `DMSpectralHom` induces a `DeMorganHom` on `CompactOpens`. -/
def comapAlgebraHom (f : DMSpectralHom X Y) : DeMorganHom (CompactOpens Y) (CompactOpens X) where
  toBoundedLatticeHom := TopologicalSpace.CompactOpens.comapHom (map_spectral f)
  map_inv' U := CompactOpens.ext (DeMorganFrame.preimage_starOp f.map_invMap (U : Set Y))

/-- Evaluation of `DMSpectralHom.comapAlgebraHom`. -/
@[simp, grind =]
lemma coe_comapAlgebraHom (f : DMSpectralHom X Y) (U : CompactOpens Y) :
    (f.comapAlgebraHom U : Set X) = f ⁻¹' (U : Set Y) := rfl

variable (X) in
/-- Spatial evaluation $\psi$ is a `DMSpectralHom`. -/
def evalHom : DMSpectralHom X (PrimeFilterSpectrum (CompactOpens X)) where
  toFun := SpectralSpace.evalPrimeFilter
  spectral' :=
    ⟨SpectralSpace.evalHomeomorph.continuous, fun U hUo hUc ↦ by
      obtain ⟨K, rfl⟩ := PrimeFilterSpectrum.exists_phi_eq_of_isCompact_isOpen hUc hUo
      rw [SpectralSpace.preimage_evalPrimeFilter_phi]
      exact K.isCompact⟩
  map_invMap' := DeMorganSpectralSpace.evalPrimeFilter_invMap

/-- Evaluation of `DMSpectralHom.evalHom`. -/
@[simp, grind =]
lemma evalHom_apply (x : X) : evalHom X x = SpectralSpace.evalPrimeFilter x := rfl

variable (X) in
/-- Inverse of spatial evaluation $\psi^{-1}$ is a `DMSpectralHom`. -/
noncomputable def evalSymmHom : DMSpectralHom (PrimeFilterSpectrum (CompactOpens X)) X where
  toFun := SpectralSpace.evalHomeomorph.symm
  spectral' :=
    ⟨SpectralSpace.evalHomeomorph.symm.continuous, fun U hUo hUc ↦ by
      let K : CompactOpens X := ⟨⟨U, hUc⟩, hUo⟩
      have hpre : SpectralSpace.evalHomeomorph.symm ⁻¹' (K : Set X) =
          PrimeFilterSpectrum.phi K := by
        ext P
        obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
        simp only [Set.mem_preimage, PrimeFilterSpectrum.mem_phi_iff,
          SpectralSpace.mem_evalPrimeFilter_iff]
        change SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph x) ∈ (K : Set X) ↔ _
        rw [Homeomorph.symm_apply_apply]
        rfl
      change IsCompact (SpectralSpace.evalHomeomorph.symm ⁻¹' (K : Set X))
      rw [hpre]
      exact PrimeFilterSpectrum.isCompact_phi K⟩
  map_invMap' P := by
    obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
    change SpectralSpace.evalHomeomorph.symm
        (PrimeFilterSpectrum.invMap (SpectralSpace.evalPrimeFilter x)) =
      DeMorganSpectralSpace.invMap
        (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter x))
    rw [← DeMorganSpectralSpace.evalPrimeFilter_invMap]
    change SpectralSpace.evalHomeomorph.symm
        (SpectralSpace.evalHomeomorph (DeMorganSpectralSpace.invMap x)) =
      DeMorganSpectralSpace.invMap
        (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph x))
    simp only [Homeomorph.symm_apply_apply]

/-- Evaluation of `DMSpectralHom.evalSymmHom`. -/
@[simp, grind =]
lemma evalSymmHom_apply (P : PrimeFilterSpectrum (CompactOpens X)) :
    evalSymmHom X P = SpectralSpace.evalHomeomorph.symm P := rfl

end DMSpectralHom

/-- A *spectral frame morphism* between S4 De Morgan spectral spaces is a De Morgan spectral frame
morphism `f : X → Y` satisfying $f^{-1}[\nabla_R U] = \nabla_R f^{-1}[U]$ for every compact open
$U \in \Omega(Y)$. -/
structure S4DMSpectralHom (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [S4DeMorganSpectralSpace X] [S4DeMorganSpectralSpace Y] extends DMSpectralHom X Y where
  /-- Preservation of relational saturation on compact opens:
  $f^{-1}[\nabla_R U] = \nabla_R f^{-1}[U]$. -/
  preimage_nablaOp' (U : CompactOpens Y) :
    toFun ⁻¹' S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (U : Set Y) =
      S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (toFun ⁻¹' (U : Set Y))

namespace S4DMSpectralHom

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [S4DeMorganSpectralSpace X] [S4DeMorganSpectralSpace Y] [S4DeMorganSpectralSpace Z]

/-- `FunLike` instance for `S4DMSpectralHom`. -/
instance instFunLike : FunLike (S4DMSpectralHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    have : f = g := DFunLike.coe_injective h
    subst this; rfl

/-- `SpectralMapClass` instance for `S4DMSpectralHom`. -/
instance instSpectralMapClass : SpectralMapClass (S4DMSpectralHom X Y) X Y where
  map_spectral f := f.spectral'

/-- Extensionality for `S4DMSpectralHom`. -/
@[ext]
theorem ext {f g : S4DMSpectralHom X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Equivariance of an `S4DMSpectralHom` with respect to `invMap`. -/
@[simp, grind =]
theorem map_invMap (f : S4DMSpectralHom X Y) (x : X) :
    f (DeMorganSpectralSpace.invMap x) = DeMorganSpectralSpace.invMap (f x) :=
  f.toDMSpectralHom.map_invMap x

/-- Preimage commutes with `nablaOp` on compact opens for an `S4DMSpectralHom`. -/
@[simp, grind =]
theorem preimage_nablaOp (f : S4DMSpectralHom X Y) (U : CompactOpens Y) :
    f ⁻¹' S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (U : Set Y) =
      S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (f ⁻¹' (U : Set Y)) :=
  f.preimage_nablaOp' U

variable (X) in
/-- Identity `S4DMSpectralHom`. -/
protected def id : S4DMSpectralHom X X where
  toDMSpectralHom := DMSpectralHom.id X
  preimage_nablaOp' _ := rfl

/-- Evaluation of `S4DMSpectralHom.id`. -/
@[simp, grind =]
lemma id_apply (x : X) : S4DMSpectralHom.id X x = x := rfl

/-- Composition of S4 De Morgan spectral frame morphisms is an S4 De Morgan spectral frame
morphism. -/
def comp (g : S4DMSpectralHom Y Z) (f : S4DMSpectralHom X Y) : S4DMSpectralHom X Z where
  toDMSpectralHom := g.toDMSpectralHom.comp f.toDMSpectralHom
  preimage_nablaOp' U := by
    change f ⁻¹' (g ⁻¹' S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (U : Set Z)) =
      S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (f ⁻¹' (g ⁻¹' (U : Set Z)))
    rw [g.preimage_nablaOp U]
    let gU : CompactOpens Y := TopologicalSpace.CompactOpens.comap (map_spectral g) U
    exact f.preimage_nablaOp gU

/-- Evaluation of `S4DMSpectralHom.comp`. -/
@[simp, grind =]
lemma comp_apply (g : S4DMSpectralHom Y Z) (f : S4DMSpectralHom X Y) (x : X) :
    g.comp f x = g (f x) := rfl

/-- Left identity law for `S4DMSpectralHom.comp`. -/
@[simp]
lemma id_comp (f : S4DMSpectralHom X Y) : (S4DMSpectralHom.id Y).comp f = f := rfl

/-- Right identity law for `S4DMSpectralHom.comp`. -/
@[simp]
lemma comp_id (f : S4DMSpectralHom X Y) : f.comp (S4DMSpectralHom.id X) = f := rfl

/-- Associativity of `S4DMSpectralHom.comp`. -/
@[simp]
lemma comp_assoc {W : Type*} [TopologicalSpace W] [S4DeMorganSpectralSpace W]
    (h : S4DMSpectralHom Z W) (g : S4DMSpectralHom Y Z) (f : S4DMSpectralHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Preimage along an `S4DMSpectralHom` induces an `S4DeMorganHom` on `CompactOpens`. -/
def comapAlgebraHom (f : S4DMSpectralHom X Y) :
    S4DeMorganHom (CompactOpens Y) (CompactOpens X) where
  toDeMorganHom := f.toDMSpectralHom.comapAlgebraHom
  map_nabla' U := CompactOpens.ext (f.preimage_nablaOp U)

/-- Evaluation of `S4DMSpectralHom.comapAlgebraHom`. -/
@[simp, grind =]
lemma coe_comapAlgebraHom (f : S4DMSpectralHom X Y) (U : CompactOpens Y) :
    (f.comapAlgebraHom U : Set X) = f ⁻¹' (U : Set Y) := rfl

variable (X) in
/-- Spatial evaluation $\psi$ is an `S4DMSpectralHom`. -/
def evalHom : S4DMSpectralHom X (PrimeFilterSpectrum (CompactOpens X)) where
  toDMSpectralHom := DMSpectralHom.evalHom X
  preimage_nablaOp' U := by
    obtain ⟨K, hK⟩ := PrimeFilterSpectrum.exists_phi_eq_of_isCompact_isOpen U.isCompact U.isOpen
    rw [← hK]
    change SpectralSpace.evalPrimeFilter ⁻¹'
        S4DeMorganFrame.nablaOp PrimeFilterSpectrum.modalRel (PrimeFilterSpectrum.phi K) =
      S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel
        (SpectralSpace.evalPrimeFilter ⁻¹' PrimeFilterSpectrum.phi K)
    rw [PrimeFilterSpectrum.nablaOp_phi, SpectralSpace.preimage_evalPrimeFilter_phi,
      SpectralSpace.preimage_evalPrimeFilter_phi]
    rfl

/-- Evaluation of `S4DMSpectralHom.evalHom`. -/
@[simp, grind =]
lemma evalHom_apply (x : X) : evalHom X x = SpectralSpace.evalPrimeFilter x := rfl

variable (X) in
/-- Inverse of spatial evaluation $\psi^{-1}$ is an `S4DMSpectralHom`. -/
noncomputable def evalSymmHom : S4DMSpectralHom (PrimeFilterSpectrum (CompactOpens X)) X where
  toDMSpectralHom := DMSpectralHom.evalSymmHom X
  preimage_nablaOp' U := by
    ext P
    obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
    have hsymm : ∀ y : X,
        SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter y) = y := fun y ↦
      SpectralSpace.evalHomeomorph.symm_apply_apply y
    change (∃ z ∈ (U : Set X), S4DeMorganSpectralSpace.modalRel z
        (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter x))) ↔
      ∃ Q, SpectralSpace.evalHomeomorph.symm Q ∈ (U : Set X) ∧
        PrimeFilterSpectrum.modalRel Q (SpectralSpace.evalPrimeFilter x)
    rw [hsymm x]
    constructor
    · rintro ⟨z, hzU, hzx⟩
      refine ⟨SpectralSpace.evalPrimeFilter z, ?_, ?_⟩
      · rw [hsymm z]; exact hzU
      · exact S4DeMorganSpectralSpace.evalPrimeFilter_modalRel_iff.mp hzx
    · rintro ⟨Q, hQU, hQP⟩
      obtain ⟨z, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective Q
      rw [hsymm z] at hQU
      exact ⟨z, hQU, S4DeMorganSpectralSpace.evalPrimeFilter_modalRel_iff.mpr hQP⟩

/-- Evaluation of `S4DMSpectralHom.evalSymmHom`. -/
@[simp, grind =]
lemma evalSymmHom_apply (P : PrimeFilterSpectrum (CompactOpens X)) :
    evalSymmHom X P = SpectralSpace.evalHomeomorph.symm P := rfl

end S4DMSpectralHom

/-! ### Contravariant spectral maps from algebra homomorphisms (Lemma 3.22) -/

namespace DeMorganHom

variable {A B : Type*} [DeMorganAlgebra A] [DeMorganAlgebra B]

/-- Pullback along a `DeMorganHom` is a `DMSpectralHom`. -/
def comapSpectralHom (h : DeMorganHom A B) :
    DMSpectralHom (PrimeFilterSpectrum B) (PrimeFilterSpectrum A) where
  toFun := PrimeFilterSpectrum.comap h.toBoundedLatticeHom
  spectral' := PrimeFilterSpectrum.isSpectralMap_comap h.toBoundedLatticeHom
  map_invMap' x := by
    ext a
    change InvolutionLattice.inv (h a) ∉ x ↔ h (InvolutionLattice.inv a) ∉ x
    rw [h.map_inv]

/-- Evaluation of `DeMorganHom.comapSpectralHom`. -/
@[simp, grind =]
lemma comapSpectralHom_apply (h : DeMorganHom A B) (x : PrimeFilterSpectrum B) :
    h.comapSpectralHom x = PrimeFilterSpectrum.comap h.toBoundedLatticeHom x := rfl

end DeMorganHom

namespace S4DeMorganHom

variable {A B : Type*} [S4DeMorganAlgebra A] [S4DeMorganAlgebra B]

/-- Pullback along an `S4DeMorganHom` is an `S4DMSpectralHom`. -/
def comapSpectralHom (h : S4DeMorganHom A B) :
    S4DMSpectralHom (PrimeFilterSpectrum B) (PrimeFilterSpectrum A) where
  toDMSpectralHom := h.toDeMorganHom.comapSpectralHom
  preimage_nablaOp' U := by
    obtain ⟨a, ha⟩ := PrimeFilterSpectrum.exists_phi_eq_of_isCompact_isOpen U.isCompact U.isOpen
    rw [← ha]
    change PrimeFilterSpectrum.comap h.toBoundedLatticeHom ⁻¹'
        S4DeMorganFrame.nablaOp PrimeFilterSpectrum.modalRel (PrimeFilterSpectrum.phi a) =
      S4DeMorganFrame.nablaOp PrimeFilterSpectrum.modalRel
        (PrimeFilterSpectrum.comap h.toBoundedLatticeHom ⁻¹' PrimeFilterSpectrum.phi a)
    rw [PrimeFilterSpectrum.nablaOp_phi, PrimeFilterSpectrum.preimage_comap_phi,
      PrimeFilterSpectrum.preimage_comap_phi, PrimeFilterSpectrum.nablaOp_phi]
    change PrimeFilterSpectrum.phi (h (S4DeMorganAlgebra.nabla a)) =
      PrimeFilterSpectrum.phi (S4DeMorganAlgebra.nabla (h a))
    rw [h.map_nabla]

/-- Evaluation of `S4DeMorganHom.comapSpectralHom`. -/
@[simp, grind =]
lemma comapSpectralHom_apply (h : S4DeMorganHom A B) (x : PrimeFilterSpectrum B) :
    h.comapSpectralHom x = PrimeFilterSpectrum.comap h.toBoundedLatticeHom x := rfl

end S4DeMorganHom

/-! ### Categories $\mathbf{S4DM}$, $\mathbf{S4DMSpec}$, $\mathbf{DM}$, $\mathbf{DMSpec}$ and
categorical dualities (Lemmas 3.24–3.25, Theorems 3.26 & 3.29) -/

universe u

/-- Concrete category $\mathbf{S4DM}$ of S4 De Morgan algebras and their homomorphisms. -/
structure S4DMAlgCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `S4DeMorganAlgebra` instance on `carrier`. -/
  [str : S4DeMorganAlgebra carrier]

namespace S4DMAlgCat

/-- Coercion of an `S4DMAlgCat` object to its underlying type. -/
instance instCoeSort : CoeSort S4DMAlgCat.{u} (Type u) := ⟨S4DMAlgCat.carrier⟩

/-- `S4DeMorganAlgebra` instance on the carrier of an `S4DMAlgCat` object. -/
instance instS4DeMorganAlgebra (A : S4DMAlgCat.{u}) : S4DeMorganAlgebra A := A.str

/-- Construct an object of `S4DMAlgCat`. -/
abbrev of (A : Type u) [S4DeMorganAlgebra A] : S4DMAlgCat.{u} := ⟨A⟩

/-- Morphisms in `S4DMAlgCat`. -/
@[ext]
structure Hom (A B : S4DMAlgCat.{u}) : Type u where
  /-- Underlying `S4DeMorganHom`. -/
  hom : S4DeMorganHom A B

/-- Category structure on `S4DMAlgCat`. -/
instance instCategory : Category S4DMAlgCat.{u} where
  Hom := Hom
  id A := ⟨S4DeMorganHom.id A⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Construct a morphism in `S4DMAlgCat`. -/
def ofHom {A B : Type u} [S4DeMorganAlgebra A] [S4DeMorganAlgebra B] (f : S4DeMorganHom A B) :
    of A ⟶ of B := ⟨f⟩

@[simp] lemma id_hom (A : S4DMAlgCat.{u}) : (𝟙 A : A ⟶ A).hom = S4DeMorganHom.id A := rfl
@[simp] lemma comp_hom {A B C : S4DMAlgCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Construct an isomorphism in `S4DMAlgCat` from an `S4DeMorganEquiv`. -/
def isoOfEquiv {A B : S4DMAlgCat.{u}} (e : S4DeMorganEquiv A B) : A ≅ B where
  hom := ⟨e.toS4DeMorganHom⟩
  inv := ⟨e.symm.toS4DeMorganHom⟩
  hom_inv_id := Hom.ext (S4DeMorganHom.ext fun a ↦ e.symm_apply_apply a)
  inv_hom_id := Hom.ext (S4DeMorganHom.ext fun b ↦ e.apply_symm_apply b)

end S4DMAlgCat

/-- Concrete category $\mathbf{S4DMSpec}$ of S4 De Morgan spectral spaces and their spectral frame
morphisms. -/
structure S4DMSpecCat : Type (u + 1) where
  /-- Underlying topological carrier type. -/
  carrier : Type u
  /-- Topology on `carrier`. -/
  [top : TopologicalSpace carrier]
  /-- `S4DeMorganSpectralSpace` instance on `carrier`. -/
  [str : S4DeMorganSpectralSpace carrier]

namespace S4DMSpecCat

/-- Coercion of an `S4DMSpecCat` object to its underlying type. -/
instance instCoeSort : CoeSort S4DMSpecCat.{u} (Type u) := ⟨S4DMSpecCat.carrier⟩

/-- `TopologicalSpace` instance on the carrier of an `S4DMSpecCat` object. -/
instance instTopologicalSpace (X : S4DMSpecCat.{u}) : TopologicalSpace X := X.top

/-- `S4DeMorganSpectralSpace` instance on the carrier of an `S4DMSpecCat` object. -/
instance instS4DeMorganSpectralSpace (X : S4DMSpecCat.{u}) : S4DeMorganSpectralSpace X := X.str

/-- Construct an object of `S4DMSpecCat`. -/
abbrev of (X : Type u) [TopologicalSpace X] [S4DeMorganSpectralSpace X] : S4DMSpecCat.{u} := ⟨X⟩

/-- Morphisms in `S4DMSpecCat`. -/
@[ext]
structure Hom (X Y : S4DMSpecCat.{u}) : Type u where
  /-- Underlying `S4DMSpectralHom`. -/
  hom : S4DMSpectralHom X Y

/-- Category structure on `S4DMSpecCat`. -/
instance instCategory : Category S4DMSpecCat.{u} where
  Hom := Hom
  id X := ⟨S4DMSpectralHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Construct a morphism in `S4DMSpecCat`. -/
def ofHom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [S4DeMorganSpectralSpace X] [S4DeMorganSpectralSpace Y] (f : S4DMSpectralHom X Y) :
    of X ⟶ of Y := ⟨f⟩

@[simp] lemma id_hom (X : S4DMSpecCat.{u}) : (𝟙 X : X ⟶ X).hom = S4DMSpectralHom.id X := rfl
@[simp] lemma comp_hom {X Y Z : S4DMSpecCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

end S4DMSpecCat

/-- The contravariant spectrum functor $\mathcal{S}_F : \mathbf{S4DM}^{\mathrm{op}} \to
\mathbf{S4DMSpec}$. -/
def s4DMToSpecFunctor : S4DMAlgCat.{u}ᵒᵖ ⥤ S4DMSpecCat.{u} where
  obj A := S4DMSpecCat.of (PrimeFilterSpectrum A.unop)
  map f := ⟨S4DeMorganHom.comapSpectralHom f.unop.hom⟩
  map_id _ :=
    S4DMSpecCat.Hom.ext (S4DMSpectralHom.ext fun _ ↦ PrimeFilterSpectrum.ext fun _ ↦ Iff.rfl)
  map_comp _ _ :=
    S4DMSpecCat.Hom.ext (S4DMSpectralHom.ext fun _ ↦ PrimeFilterSpectrum.ext fun _ ↦ Iff.rfl)

/-- The contravariant compact-open algebra functor $\mathcal{A}_F : \mathbf{S4DMSpec} \to
\mathbf{S4DM}^{\mathrm{op}}$. -/
def s4SpecToDMFunctor : S4DMSpecCat.{u} ⥤ S4DMAlgCat.{u}ᵒᵖ where
  obj X := Opposite.op (S4DMAlgCat.of (CompactOpens X))
  map f := Quiver.Hom.op ⟨f.hom.comapAlgebraHom⟩
  map_id _ :=
    Quiver.Hom.unop_inj (S4DMAlgCat.Hom.ext (S4DeMorganHom.ext fun _ ↦ CompactOpens.ext rfl))
  map_comp _ _ :=
    Quiver.Hom.unop_inj (S4DMAlgCat.Hom.ext (S4DeMorganHom.ext fun _ ↦ CompactOpens.ext rfl))

/-- Unit natural isomorphism $\mathrm{id}_{\mathbf{S4DM}^{\mathrm{op}}} \cong \mathcal{S}_F \circ
\mathcal{A}_F$ given componentwise by `S4DeMorganAlgebra.repEquiv`. -/
noncomputable def s4DualityUnitIso :
    𝟭 S4DMAlgCat.{u}ᵒᵖ ≅ s4DMToSpecFunctor.{u} ⋙ s4SpecToDMFunctor.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := Quiver.Hom.op ⟨(S4DeMorganAlgebra.repEquiv A.unop).symm.toS4DeMorganHom⟩
        inv := Quiver.Hom.op ⟨(S4DeMorganAlgebra.repEquiv A.unop).toS4DeMorganHom⟩
        hom_inv_id := Quiver.Hom.unop_inj (S4DMAlgCat.Hom.ext (S4DeMorganHom.ext fun a ↦
          (S4DeMorganAlgebra.repEquiv A.unop).symm_apply_apply a))
        inv_hom_id := Quiver.Hom.unop_inj (S4DMAlgCat.Hom.ext (S4DeMorganHom.ext fun U ↦
          (S4DeMorganAlgebra.repEquiv A.unop).apply_symm_apply U)) })
    (fun {A B} f ↦ by
      apply Quiver.Hom.unop_inj
      apply S4DMAlgCat.Hom.ext
      apply S4DeMorganHom.ext
      intro U
      have hcomm : ∀ b : B.unop,
          (S4DeMorganHom.comapSpectralHom f.unop.hom).comapAlgebraHom
              (S4DeMorganAlgebra.repEquiv B.unop b) =
            S4DeMorganAlgebra.repEquiv A.unop (f.unop.hom b) := fun b ↦
        CompactOpens.ext (PrimeFilterSpectrum.preimage_comap_phi f.unop.hom.toBoundedLatticeHom b)
      have hval := hcomm ((S4DeMorganAlgebra.repEquiv B.unop).symm U)
      have hB : (S4DeMorganAlgebra.repEquiv B.unop)
          ((S4DeMorganAlgebra.repEquiv B.unop).symm U) = U :=
        (S4DeMorganAlgebra.repEquiv B.unop).right_inv U
      rw [hB] at hval
      apply (S4DeMorganAlgebra.repEquiv A.unop).toRelIso.injective
      change (S4DeMorganAlgebra.repEquiv A.unop)
          (f.unop.hom ((S4DeMorganAlgebra.repEquiv B.unop).symm U)) =
        (S4DeMorganAlgebra.repEquiv A.unop)
          ((S4DeMorganAlgebra.repEquiv A.unop).symm
            ((S4DeMorganHom.comapSpectralHom f.unop.hom).comapAlgebraHom U))
      have hA : (S4DeMorganAlgebra.repEquiv A.unop)
          ((S4DeMorganAlgebra.repEquiv A.unop).symm
            ((S4DeMorganHom.comapSpectralHom f.unop.hom).comapAlgebraHom U)) =
          (S4DeMorganHom.comapSpectralHom f.unop.hom).comapAlgebraHom U :=
        (S4DeMorganAlgebra.repEquiv A.unop).right_inv _
      rw [hA]
      exact hval.symm)

/-- Counit natural isomorphism $\mathcal{A}_F \circ \mathcal{S}_F \cong
\mathrm{id}_{\mathbf{S4DMSpec}}$ given componentwise by `S4DMSpectralHom.evalSymmHom` and
`S4DMSpectralHom.evalHom`. -/
noncomputable def s4DualityCounitIso :
    s4SpecToDMFunctor.{u} ⋙ s4DMToSpecFunctor.{u} ≅ 𝟭 S4DMSpecCat.{u} :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ⟨S4DMSpectralHom.evalSymmHom X⟩
        inv := ⟨S4DMSpectralHom.evalHom X⟩
        hom_inv_id := S4DMSpecCat.Hom.ext (S4DMSpectralHom.ext fun P ↦
          SpectralSpace.evalHomeomorph.apply_symm_apply P)
        inv_hom_id := S4DMSpecCat.Hom.ext (S4DMSpectralHom.ext fun x ↦
          SpectralSpace.evalHomeomorph.symm_apply_apply x) })
    (fun {X Y} f ↦ by
      apply S4DMSpecCat.Hom.ext
      apply S4DMSpectralHom.ext
      intro P
      obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
      have hnat : PrimeFilterSpectrum.comap (f.hom.comapAlgebraHom.toBoundedLatticeHom)
          (SpectralSpace.evalPrimeFilter x) = SpectralSpace.evalPrimeFilter (f.hom x) :=
        SpectralSpace.evalPrimeFilter_comp_eq (map_spectral f.hom) x
      change SpectralSpace.evalHomeomorph.symm
          (PrimeFilterSpectrum.comap f.hom.comapAlgebraHom.toBoundedLatticeHom
            (SpectralSpace.evalPrimeFilter x)) =
        f.hom (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter x))
      rw [hnat]
      exact (SpectralSpace.evalHomeomorph.symm_apply_apply (f.hom x)).trans
        (congrArg f.hom (SpectralSpace.evalHomeomorph.symm_apply_apply x).symm))

/-- Dual equivalence $\mathbf{S4DM}^{\mathrm{op}} \simeq \mathbf{S4DMSpec}$ between S4 De Morgan
algebras and S4 De Morgan spectral spaces. -/
noncomputable def s4DeMorganDuality : S4DMAlgCat.{u}ᵒᵖ ≌ S4DMSpecCat.{u} :=
  CategoryTheory.Equivalence.mk s4DMToSpecFunctor s4SpecToDMFunctor
    s4DualityUnitIso s4DualityCounitIso

/-- The contravariant functor $\mathcal{S}_F : \mathbf{S4DM}^{\mathrm{op}} \to \mathbf{S4DMSpec}$
is fully faithful. -/
noncomputable def s4DMToSpecFunctorFullyFaithful : s4DMToSpecFunctor.{u}.FullyFaithful :=
  s4DeMorganDuality.{u}.fullyFaithfulFunctor

/-- The contravariant functor $\mathcal{A}_F : \mathbf{S4DMSpec} \to \mathbf{S4DM}^{\mathrm{op}}$
is fully faithful. -/
noncomputable def s4SpecToDMFunctorFullyFaithful : s4SpecToDMFunctor.{u}.FullyFaithful :=
  s4DeMorganDuality.{u}.fullyFaithfulInverse

/-! ### De Morgan category duality $\mathbf{DM}^{\mathrm{op}} \simeq \mathbf{DMSpec}$ (Theorem 3.29)
-/

/-- Concrete category $\mathbf{DM}$ of De Morgan algebras and their homomorphisms. -/
structure DMAlgCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `DeMorganAlgebra` instance on `carrier`. -/
  [str : DeMorganAlgebra carrier]

namespace DMAlgCat

/-- Coercion of a `DMAlgCat` object to its underlying type. -/
instance instCoeSort : CoeSort DMAlgCat.{u} (Type u) := ⟨DMAlgCat.carrier⟩

/-- `DeMorganAlgebra` instance on the carrier of a `DMAlgCat` object. -/
instance instDeMorganAlgebra (A : DMAlgCat.{u}) : DeMorganAlgebra A := A.str

/-- Construct an object of `DMAlgCat`. -/
abbrev of (A : Type u) [DeMorganAlgebra A] : DMAlgCat.{u} := ⟨A⟩

/-- Morphisms in `DMAlgCat`. -/
@[ext]
structure Hom (A B : DMAlgCat.{u}) : Type u where
  /-- Underlying `DeMorganHom`. -/
  hom : DeMorganHom A B

/-- Category structure on `DMAlgCat`. -/
instance instCategory : Category DMAlgCat.{u} where
  Hom := Hom
  id A := ⟨DeMorganHom.id A⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Construct an isomorphism in `DMAlgCat` from a `DeMorganEquiv`. -/
def isoOfEquiv {A B : DMAlgCat.{u}} (e : DeMorganEquiv A B) : A ≅ B where
  hom := ⟨e.toDeMorganHom⟩
  inv := ⟨e.symm.toDeMorganHom⟩
  hom_inv_id := Hom.ext (DeMorganHom.ext fun a ↦ e.symm_apply_apply a)
  inv_hom_id := Hom.ext (DeMorganHom.ext fun b ↦ e.apply_symm_apply b)

end DMAlgCat

/-- Concrete category $\mathbf{DMSpec}$ of De Morgan spectral spaces and their spectral frame
morphisms. -/
structure DMSpecCat : Type (u + 1) where
  /-- Underlying topological carrier type. -/
  carrier : Type u
  /-- Topology on `carrier`. -/
  [top : TopologicalSpace carrier]
  /-- `DeMorganSpectralSpace` instance on `carrier`. -/
  [str : DeMorganSpectralSpace carrier]

namespace DMSpecCat

/-- Coercion of a `DMSpecCat` object to its underlying type. -/
instance instCoeSort : CoeSort DMSpecCat.{u} (Type u) := ⟨DMSpecCat.carrier⟩

/-- `TopologicalSpace` instance on the carrier of a `DMSpecCat` object. -/
instance instTopologicalSpace (X : DMSpecCat.{u}) : TopologicalSpace X := X.top

/-- `DeMorganSpectralSpace` instance on the carrier of a `DMSpecCat` object. -/
instance instDeMorganSpectralSpace (X : DMSpecCat.{u}) : DeMorganSpectralSpace X := X.str

/-- Construct an object of `DMSpecCat`. -/
abbrev of (X : Type u) [TopologicalSpace X] [DeMorganSpectralSpace X] : DMSpecCat.{u} := ⟨X⟩

/-- Morphisms in `DMSpecCat`. -/
@[ext]
structure Hom (X Y : DMSpecCat.{u}) : Type u where
  /-- Underlying `DMSpectralHom`. -/
  hom : DMSpectralHom X Y

/-- Category structure on `DMSpecCat`. -/
instance instCategory : Category DMSpecCat.{u} where
  Hom := Hom
  id X := ⟨DMSpectralHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

end DMSpecCat

/-- The contravariant spectrum functor $\mathcal{S}_F : \mathbf{DM}^{\mathrm{op}} \to
\mathbf{DMSpec}$. -/
def dmToSpecFunctor : DMAlgCat.{u}ᵒᵖ ⥤ DMSpecCat.{u} where
  obj A := DMSpecCat.of (PrimeFilterSpectrum A.unop)
  map f := ⟨DeMorganHom.comapSpectralHom f.unop.hom⟩
  map_id _ := DMSpecCat.Hom.ext (DMSpectralHom.ext fun _ ↦ PrimeFilterSpectrum.ext fun _ ↦ Iff.rfl)
  map_comp _ _ :=
    DMSpecCat.Hom.ext (DMSpectralHom.ext fun _ ↦ PrimeFilterSpectrum.ext fun _ ↦ Iff.rfl)

/-- The contravariant compact-open algebra functor $\mathcal{A}_F : \mathbf{DMSpec} \to
\mathbf{DM}^{\mathrm{op}}$. -/
def dmSpecToDMFunctor : DMSpecCat.{u} ⥤ DMAlgCat.{u}ᵒᵖ where
  obj X := Opposite.op (DMAlgCat.of (CompactOpens X))
  map f := Quiver.Hom.op ⟨f.hom.comapAlgebraHom⟩
  map_id _ :=
    Quiver.Hom.unop_inj (DMAlgCat.Hom.ext (DeMorganHom.ext fun _ ↦ CompactOpens.ext rfl))
  map_comp _ _ :=
    Quiver.Hom.unop_inj (DMAlgCat.Hom.ext (DeMorganHom.ext fun _ ↦ CompactOpens.ext rfl))

/-- Unit natural isomorphism for De Morgan spectral duality. -/
noncomputable def dmDualityUnitIso :
    𝟭 DMAlgCat.{u}ᵒᵖ ≅ dmToSpecFunctor.{u} ⋙ dmSpecToDMFunctor.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := Quiver.Hom.op ⟨(DeMorganAlgebra.repEquiv A.unop).symm.toDeMorganHom⟩
        inv := Quiver.Hom.op ⟨(DeMorganAlgebra.repEquiv A.unop).toDeMorganHom⟩
        hom_inv_id := Quiver.Hom.unop_inj (DMAlgCat.Hom.ext (DeMorganHom.ext fun a ↦
          (DeMorganAlgebra.repEquiv A.unop).symm_apply_apply a))
        inv_hom_id := Quiver.Hom.unop_inj (DMAlgCat.Hom.ext (DeMorganHom.ext fun U ↦
          (DeMorganAlgebra.repEquiv A.unop).apply_symm_apply U)) })
    (fun {A B} f ↦ by
      apply Quiver.Hom.unop_inj
      apply DMAlgCat.Hom.ext
      apply DeMorganHom.ext
      intro U
      have hcomm : ∀ b : B.unop,
          (DeMorganHom.comapSpectralHom f.unop.hom).comapAlgebraHom
              (DeMorganAlgebra.repEquiv B.unop b) =
            DeMorganAlgebra.repEquiv A.unop (f.unop.hom b) := fun b ↦
        CompactOpens.ext (PrimeFilterSpectrum.preimage_comap_phi f.unop.hom.toBoundedLatticeHom b)
      have hval := hcomm ((DeMorganAlgebra.repEquiv B.unop).symm U)
      have hB : (DeMorganAlgebra.repEquiv B.unop)
          ((DeMorganAlgebra.repEquiv B.unop).symm U) = U :=
        (DeMorganAlgebra.repEquiv B.unop).right_inv U
      rw [hB] at hval
      apply (DeMorganAlgebra.repEquiv A.unop).toRelIso.injective
      change (DeMorganAlgebra.repEquiv A.unop)
          (f.unop.hom ((DeMorganAlgebra.repEquiv B.unop).symm U)) =
        (DeMorganAlgebra.repEquiv A.unop)
          ((DeMorganAlgebra.repEquiv A.unop).symm
            ((DeMorganHom.comapSpectralHom f.unop.hom).comapAlgebraHom U))
      have hA : (DeMorganAlgebra.repEquiv A.unop)
          ((DeMorganAlgebra.repEquiv A.unop).symm
            ((DeMorganHom.comapSpectralHom f.unop.hom).comapAlgebraHom U)) =
          (DeMorganHom.comapSpectralHom f.unop.hom).comapAlgebraHom U :=
        (DeMorganAlgebra.repEquiv A.unop).right_inv _
      rw [hA]
      exact hval.symm)

/-- Counit natural isomorphism for De Morgan spectral duality. -/
noncomputable def dmDualityCounitIso :
    dmSpecToDMFunctor.{u} ⋙ dmToSpecFunctor.{u} ≅ 𝟭 DMSpecCat.{u} :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ⟨DMSpectralHom.evalSymmHom X⟩
        inv := ⟨DMSpectralHom.evalHom X⟩
        hom_inv_id := DMSpecCat.Hom.ext (DMSpectralHom.ext fun P ↦
          SpectralSpace.evalHomeomorph.apply_symm_apply P)
        inv_hom_id := DMSpecCat.Hom.ext (DMSpectralHom.ext fun x ↦
          SpectralSpace.evalHomeomorph.symm_apply_apply x) })
    (fun {X Y} f ↦ by
      apply DMSpecCat.Hom.ext
      apply DMSpectralHom.ext
      intro P
      obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
      have hnat : PrimeFilterSpectrum.comap f.hom.comapAlgebraHom.toBoundedLatticeHom
          (SpectralSpace.evalPrimeFilter x) = SpectralSpace.evalPrimeFilter (f.hom x) :=
        SpectralSpace.evalPrimeFilter_comp_eq (map_spectral f.hom) x
      change SpectralSpace.evalHomeomorph.symm
          (PrimeFilterSpectrum.comap f.hom.comapAlgebraHom.toBoundedLatticeHom
            (SpectralSpace.evalPrimeFilter x)) =
        f.hom (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter x))
      rw [hnat]
      exact (SpectralSpace.evalHomeomorph.symm_apply_apply (f.hom x)).trans
        (congrArg f.hom (SpectralSpace.evalHomeomorph.symm_apply_apply x).symm))

/-- Dual equivalence $\mathbf{DM}^{\mathrm{op}} \simeq \mathbf{DMSpec}$ between De Morgan algebras
and De Morgan spectral spaces. -/
noncomputable def deMorganDuality : DMAlgCat.{u}ᵒᵖ ≌ DMSpecCat.{u} :=
  CategoryTheory.Equivalence.mk dmToSpecFunctor dmSpecToDMFunctor
    dmDualityUnitIso dmDualityCounitIso

/-- Full faithfulness of $\mathcal{S}_F : \mathbf{DM}^{\mathrm{op}} \to \mathbf{DMSpec}$. -/
noncomputable def dmToSpecFunctorFullyFaithful : dmToSpecFunctor.{u}.FullyFaithful :=
  deMorganDuality.{u}.fullyFaithfulFunctor

/-- Full faithfulness of $\mathcal{A}_F : \mathbf{DMSpec} \to \mathbf{DM}^{\mathrm{op}}$. -/
noncomputable def dmSpecToDMFunctorFullyFaithful : dmSpecToDMFunctor.{u}.FullyFaithful :=
  deMorganDuality.{u}.fullyFaithfulInverse

end Papers.arxiv_2606_03389
