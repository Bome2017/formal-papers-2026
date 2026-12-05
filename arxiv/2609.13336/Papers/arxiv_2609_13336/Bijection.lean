module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth, "NOC NOC,
   who's there? Clustering systems of tree-child and normal networks", arXiv:2609.13336,
   https://arxiv.org/abs/2609.13336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth,
"NOC NOC, who's there? Clustering systems of tree-child and normal networks",
arXiv:2609.13336 (v1), https://arxiv.org/abs/2609.13336.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.13336/README.md.
-/

public import Papers.arxiv_2609_13336.HasseRealization
public import Papers.arxiv_2609_13336.SeparatedUniqueness

/-!
# Bijective Correspondences and Enumeration of Normal Networks (`arXiv:2609.13336`)

This module formalizes Corollary 9 from Section 4 and the
enumerative consequences ($q_n$ and $q_{n,k}$) from Section 5 of Anna Lindeberg and Marc Hellmuth,
*"NOC NOC, who's there? Clustering systems of tree-child and normal networks"*
(`arXiv:2609.13336v1`):

1. **Normality of `separatedNetwork` and realizability characterizations**:
   `isNormal_separatedNetwork_of_hasNOCProperty`, `isNormal_separatedNetwork_iff`,
   `isNormal_hasseNetwork_iff`, `exists_isNormal_isPhylogenetic_isSeparated_realizes_iff`,
   `exists_isNormal_isStrongPhylogenetic_realizes_iff`, and
   `iso_of_isNormal_isStrongPhylogenetic_of_clusteringSystem_eq`.
2. **Bijective correspondences with $\mathsf{NOC}(X)$ (Corollary 9)**:
   `NOCClusteringSystem`, `StrongPhylogeneticNormalNetwork`, `StrongPhylogeneticNormalIsoClass`,
   `SeparatedPhylogeneticNormalNetwork`, `SeparatedPhylogeneticNormalIsoClass`,
   `strongPhylogeneticNormalIsoClassEquivNOC`, `separatedPhylogeneticNormalIsoClassEquivNOC`,
   `strongPhylogeneticNormalIsoClassEquivSeparated`, and
   `strongPhylogeneticNormalIsoClassEquivSeparated_spec`.
3. **Enumeration of normal networks by cluster system and reticulation count (Section 5)**:
   `nocClusteringSystemCount` ($q_n$), `card_strongPhylogeneticNormalIsoClass_eq`,
   `card_separatedPhylogeneticNormalIsoClass_eq`,
   `card_strongPhylogeneticNormalIsoClass_eq_card_separatedPhylogeneticNormalIsoClass`,
   `isReticulation_hasseNetwork_iff_isClusterReticulation`,
   `reticulationCount_hasseNetwork_eq_card_filter_isClusterReticulation`,
   `StrongPhylogeneticNormalIsoClass.reticulationCount`,
   `nocClusteringSystemWithReticulationsCount` ($q_{n,k}$),
   `strongPhylogeneticNormalIsoClassWithReticulationsEquiv`, and
   `card_strongPhylogeneticNormalIsoClass_with_reticulations_eq`.
4. **Intended-domain non-vacuity and concrete benchmarks on `Fin 2` and `Fin 3`**, including a
   proof that the separated realization of `extremalNOCSystem 3` is not strong-phylogenetic
   (confirming that the two bijective classes of normal networks are genuinely distinct).

## Main declarations

* `PhylogeneticNetwork.isNormal_separatedNetwork_of_hasNOCProperty`,
  `PhylogeneticNetwork.isNormal_separatedNetwork_iff`,
  `PhylogeneticNetwork.isNormal_hasseNetwork_iff`,
  `PhylogeneticNetwork.exists_isNormal_isPhylogenetic_isSeparated_realizes_iff`,
  `PhylogeneticNetwork.exists_isNormal_isStrongPhylogenetic_realizes_iff`
* `PhylogeneticNetwork.NOCClusteringSystem`,
  `PhylogeneticNetwork.StrongPhylogeneticNormalIsoClass`,
  `PhylogeneticNetwork.SeparatedPhylogeneticNormalIsoClass`,
  `PhylogeneticNetwork.strongPhylogeneticNormalIsoClassEquivNOC`,
  `PhylogeneticNetwork.separatedPhylogeneticNormalIsoClassEquivNOC`,
  `PhylogeneticNetwork.strongPhylogeneticNormalIsoClassEquivSeparated`,
  `PhylogeneticNetwork.strongPhylogeneticNormalIsoClassEquivSeparated_spec`
* `PhylogeneticNetwork.nocClusteringSystemCount`,
  `PhylogeneticNetwork.card_strongPhylogeneticNormalIsoClass_eq`,
  `PhylogeneticNetwork.card_separatedPhylogeneticNormalIsoClass_eq`,
  `PhylogeneticNetwork.nocClusteringSystemWithReticulationsCount`,
  `PhylogeneticNetwork.strongPhylogeneticNormalIsoClassWithReticulationsEquiv`,
  `PhylogeneticNetwork.card_strongPhylogeneticNormalIsoClass_with_reticulations_eq`
* `PhylogeneticNetwork.nocClusteringSystemCount_pos`,
  `PhylogeneticNetwork.extremalNOCClusteringSystemThree_realizations`,
  `PhylogeneticNetwork.reticulationCount_hasseNetwork_extremalNOCClusteringSystemThree`,
  `PhylogeneticNetwork.not_isStrongPhylogenetic_separatedNetwork_extremalNOCThree`

## Source correspondence

`main.tex` (`arXiv:2609.13336v1`):

* Section 4 (Corollary 9, lines 510–557):
  `isNormal_separatedNetwork_of_hasNOCProperty`, `isNormal_separatedNetwork_iff`,
  `exists_isNormal_isPhylogenetic_isSeparated_realizes_iff`,
  `exists_isNormal_isStrongPhylogenetic_realizes_iff`,
  `iso_of_isNormal_isStrongPhylogenetic_of_clusteringSystem_eq`,
  `NOCClusteringSystem`, `StrongPhylogeneticNormalIsoClass`,
  `SeparatedPhylogeneticNormalIsoClass`, `strongPhylogeneticNormalIsoClassEquivNOC`,
  `separatedPhylogeneticNormalIsoClassEquivNOC`,
  `strongPhylogeneticNormalIsoClassEquivSeparated`,
  `strongPhylogeneticNormalIsoClassEquivSeparated_spec`.
* Section 5 (lines 569–580): `nocClusteringSystemCount`,
  `card_strongPhylogeneticNormalIsoClass_eq`, `card_separatedPhylogeneticNormalIsoClass_eq`,
  `card_strongPhylogeneticNormalIsoClass_eq_card_separatedPhylogeneticNormalIsoClass`,
  `isReticulation_hasseNetwork_iff_isClusterReticulation`,
  `reticulationCount_hasseNetwork_eq_card_filter_isClusterReticulation`,
  `StrongPhylogeneticNormalIsoClass.reticulationCount`,
  `nocClusteringSystemWithReticulationsCount`,
  `strongPhylogeneticNormalIsoClassWithReticulationsEquiv`,
  `card_strongPhylogeneticNormalIsoClass_with_reticulations_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13336

open Finset Function Relation

universe u

namespace PhylogeneticNetwork

/-! ### 1. Normality of `separatedNetwork` and class realizability characterizations -/

section RealizabilityAndUniqueness

variable {X : Type u} [Fintype X]

/-- If a clustering system `ℭ` has the NOC property, then its canonical separated realization
`separatedNetwork hℭ` is a normal network. -/
theorem isNormal_separatedNetwork_of_hasNOCProperty {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (hnoc : HasNOCProperty ℭ) :
    (separatedNetwork hℭ).IsNormal :=
  isNormal_iff_isSemiRegular_and_hasNOCProperty.mpr
    ⟨isSemiRegular_separatedNetwork hℭ, by rwa [clusteringSystem_separatedNetwork hℭ]⟩

/-- The canonical separated network `separatedNetwork hℭ` is normal if and only if `ℭ` has the NOC
property. -/
@[simp] theorem isNormal_separatedNetwork_iff {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) :
    (separatedNetwork hℭ).IsNormal ↔ HasNOCProperty ℭ :=
  ⟨fun hN ↦ clusteringSystem_separatedNetwork hℭ ▸ hN.hasNOCProperty_clusteringSystem,
    isNormal_separatedNetwork_of_hasNOCProperty hℭ⟩

/-- The Hasse network `hasseNetwork hℭ` is normal if and only if `ℭ` has the NOC property. -/
@[simp] theorem isNormal_hasseNetwork_iff {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).IsNormal ↔ HasNOCProperty ℭ :=
  ⟨fun hN ↦ clusteringSystem_hasseNetwork hℭ ▸ hN.hasNOCProperty_clusteringSystem,
    isNormal_hasseNetwork_of_hasNOCProperty hℭ⟩

/-- A clustering system `ℭ` has the NOC property if and only if it is realized by a phylogenetic,
separated, and normal network. -/
theorem exists_isNormal_isPhylogenetic_isSeparated_realizes_iff {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) :
    HasNOCProperty ℭ ↔
      ∃ N : PhylogeneticNetwork X,
        N.IsNormal ∧ N.IsPhylogenetic ∧ N.IsSeparated ∧ N.clusteringSystem = ℭ := by
  constructor
  · intro hnoc
    exact ⟨separatedNetwork hℭ, isNormal_separatedNetwork_of_hasNOCProperty hℭ hnoc,
      isPhylogenetic_separatedNetwork hℭ, isSeparated_separatedNetwork hℭ,
      clusteringSystem_separatedNetwork hℭ⟩
  · rintro ⟨N, hN, -, -, rfl⟩
    exact hN.hasNOCProperty_clusteringSystem

/-- A clustering system `ℭ` has the NOC property if and only if it is realized by a
strong-phylogenetic normal network. -/
theorem exists_isNormal_isStrongPhylogenetic_realizes_iff {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) :
    HasNOCProperty ℭ ↔
      ∃ N : PhylogeneticNetwork X,
        N.IsNormal ∧ N.IsStrongPhylogenetic ∧ N.clusteringSystem = ℭ := by
  constructor
  · intro hnoc
    exact ⟨hasseNetwork hℭ, isNormal_hasseNetwork_of_hasNOCProperty hℭ hnoc,
      isStrongPhylogenetic_hasseNetwork hℭ, clusteringSystem_hasseNetwork hℭ⟩
  · rintro ⟨N, hN, -, rfl⟩
    exact hN.hasNOCProperty_clusteringSystem

/-- Any strong-phylogenetic normal network realizing a clustering system `ℭ` is isomorphic to
`hasseNetwork hℭ`. -/
theorem iso_hasseNetwork_of_isNormal_isStrongPhylogenetic {N : PhylogeneticNetwork X}
    (hN : N.IsNormal) (hSP : N.IsStrongPhylogenetic) {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (hReal : N.Realizes ℭ) :
    Nonempty (N.Iso (hasseNetwork hℭ)) :=
  (hN.isRegular_iff_isStrongPhylogenetic.mpr hSP).iso_hasseNetwork hℭ hReal

/-- Any two strong-phylogenetic normal networks on `X` with the same clustering system are
isomorphic. -/
theorem iso_of_isNormal_isStrongPhylogenetic_of_clusteringSystem_eq
    {N₁ N₂ : PhylogeneticNetwork X} (hN₁ : N₁.IsNormal) (hSP₁ : N₁.IsStrongPhylogenetic)
    (hN₂ : N₂.IsNormal) (hSP₂ : N₂.IsStrongPhylogenetic)
    (hC : N₁.clusteringSystem = N₂.clusteringSystem) :
    Nonempty (N₁.Iso N₂) :=
  IsRegular.iso_of_clusteringSystem_eq
    (hN₁.isRegular_iff_isStrongPhylogenetic.mpr hSP₁)
    (hN₂.isRegular_iff_isStrongPhylogenetic.mpr hSP₂)
    hC

/-- Any phylogenetic, separated, and normal network realizing a clustering system `ℭ` is isomorphic
to `separatedNetwork hℭ`. -/
theorem iso_separatedNetwork_of_isNormal_isPhylogenetic_isSeparated
    {N : PhylogeneticNetwork X} (hN : N.IsNormal) (hPhyl : N.IsPhylogenetic)
    (hSep : N.IsSeparated) {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ)
    (hReal : N.Realizes ℭ) :
    Nonempty (N.Iso (separatedNetwork hℭ)) :=
  iso_separatedNetwork_of_isSemiRegular_isPhylogenetic_isSeparated
    hN.isSemiRegular hPhyl hSep hℭ hReal

end RealizabilityAndUniqueness

/-! ### 2. Bijective correspondences for strong-phylogenetic and separated normal networks -/

/-- The type $\mathsf{NOC}(X)$ of clustering systems on `X` satisfying the NOC property. -/
def NOCClusteringSystem (X : Type u) [Fintype X] : Type u :=
  {ℭ : Finset (Finset X) // IsClusteringSystem ℭ ∧ HasNOCProperty ℭ}

/-- Definitional unfolding of `PhylogeneticNetwork.NOCClusteringSystem`. -/
lemma nocClusteringSystem_def (X : Type u) [Fintype X] :
    NOCClusteringSystem X =
      {ℭ : Finset (Finset X) // IsClusteringSystem ℭ ∧ HasNOCProperty ℭ} :=
  rfl

/-- The subtype of strong-phylogenetic normal networks on `X`. -/
def StrongPhylogeneticNormalNetwork (X : Type u) [Fintype X] : Type (u + 1) :=
  {N : PhylogeneticNetwork X // N.IsStrongPhylogenetic ∧ N.IsNormal}

/-- Definitional unfolding of `PhylogeneticNetwork.StrongPhylogeneticNormalNetwork`. -/
lemma strongPhylogeneticNormalNetwork_def (X : Type u) [Fintype X] :
    StrongPhylogeneticNormalNetwork X =
      {N : PhylogeneticNetwork X // N.IsStrongPhylogenetic ∧ N.IsNormal} :=
  rfl

/-- The isomorphism setoid on `StrongPhylogeneticNormalNetwork X`. -/
def strongPhylogeneticNormalSetoid (X : Type u) [Fintype X] :
    Setoid (StrongPhylogeneticNormalNetwork X) where
  r A B := A.1.IsIsomorphic B.1
  iseqv := ⟨fun A ↦ IsIsomorphic.refl A.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Isomorphism classes of strong-phylogenetic normal networks on `X`. -/
def StrongPhylogeneticNormalIsoClass (X : Type u) [Fintype X] : Type (u + 1) :=
  Quotient (strongPhylogeneticNormalSetoid X)

/-- Definitional unfolding of `PhylogeneticNetwork.StrongPhylogeneticNormalIsoClass`. -/
lemma strongPhylogeneticNormalIsoClass_def (X : Type u) [Fintype X] :
    StrongPhylogeneticNormalIsoClass X = Quotient (strongPhylogeneticNormalSetoid X) :=
  rfl

/-- The subtype of phylogenetic and separated normal networks on `X`. -/
def SeparatedPhylogeneticNormalNetwork (X : Type u) [Fintype X] : Type (u + 1) :=
  {N : PhylogeneticNetwork X // N.IsPhylogenetic ∧ N.IsSeparated ∧ N.IsNormal}

/-- Definitional unfolding of `PhylogeneticNetwork.SeparatedPhylogeneticNormalNetwork`. -/
lemma separatedPhylogeneticNormalNetwork_def (X : Type u) [Fintype X] :
    SeparatedPhylogeneticNormalNetwork X =
      {N : PhylogeneticNetwork X // N.IsPhylogenetic ∧ N.IsSeparated ∧ N.IsNormal} :=
  rfl

/-- The isomorphism setoid on `SeparatedPhylogeneticNormalNetwork X`. -/
def separatedPhylogeneticNormalSetoid (X : Type u) [Fintype X] :
    Setoid (SeparatedPhylogeneticNormalNetwork X) where
  r A B := A.1.IsIsomorphic B.1
  iseqv := ⟨fun A ↦ IsIsomorphic.refl A.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Isomorphism classes of phylogenetic, separated, normal networks on `X`. -/
def SeparatedPhylogeneticNormalIsoClass (X : Type u) [Fintype X] : Type (u + 1) :=
  Quotient (separatedPhylogeneticNormalSetoid X)

/-- Definitional unfolding of `PhylogeneticNetwork.SeparatedPhylogeneticNormalIsoClass`. -/
lemma separatedPhylogeneticNormalIsoClass_def (X : Type u) [Fintype X] :
    SeparatedPhylogeneticNormalIsoClass X = Quotient (separatedPhylogeneticNormalSetoid X) :=
  rfl

section Bijections

variable {X : Type u} [Fintype X]

/-- Every member of `NOCClusteringSystem X` is a clustering system on `X`. -/
theorem NOCClusteringSystem.isClusteringSystem (ℭ : NOCClusteringSystem X) :
    IsClusteringSystem ℭ.1 :=
  ℭ.2.1

/-- Every member of `NOCClusteringSystem X` satisfies the NOC property. -/
theorem NOCClusteringSystem.hasNOCProperty (ℭ : NOCClusteringSystem X) :
    HasNOCProperty ℭ.1 :=
  ℭ.2.2

/-- Extensionality for `PhylogeneticNetwork.NOCClusteringSystem`. -/
@[ext] theorem NOCClusteringSystem.ext {ℭ₁ ℭ₂ : NOCClusteringSystem X} (h : ℭ₁.1 = ℭ₂.1) :
    ℭ₁ = ℭ₂ :=
  Subtype.ext h

/-- Decidable equality on `NOCClusteringSystem X`. -/
instance instDecidableEqNOCClusteringSystem [DecidableEq X] :
    DecidableEq (NOCClusteringSystem X) :=
  inferInstanceAs (DecidableEq {ℭ : Finset (Finset X) // IsClusteringSystem ℭ ∧ HasNOCProperty ℭ})

/-- Fintype instance on `NOCClusteringSystem X`. -/
noncomputable instance instFintypeNOCClusteringSystem : Fintype (NOCClusteringSystem X) := by
  classical
  exact Subtype.fintype (fun ℭ : Finset (Finset X) ↦ IsClusteringSystem ℭ ∧ HasNOCProperty ℭ)

/-- Every member of `StrongPhylogeneticNormalNetwork X` is strong-phylogenetic. -/
theorem StrongPhylogeneticNormalNetwork.isStrongPhylogenetic
    (A : StrongPhylogeneticNormalNetwork X) : A.1.IsStrongPhylogenetic :=
  A.2.1

/-- Every member of `StrongPhylogeneticNormalNetwork X` is normal. -/
theorem StrongPhylogeneticNormalNetwork.isNormal
    (A : StrongPhylogeneticNormalNetwork X) : A.1.IsNormal :=
  A.2.2

/-- Every member of `StrongPhylogeneticNormalNetwork X` is regular. -/
theorem StrongPhylogeneticNormalNetwork.isRegular
    (A : StrongPhylogeneticNormalNetwork X) : A.1.IsRegular :=
  A.isNormal.isRegular_iff_isStrongPhylogenetic.mpr A.isStrongPhylogenetic

/-- The NOC clustering system of a strong-phylogenetic normal network. -/
noncomputable def StrongPhylogeneticNormalNetwork.nocClusteringSystem
    (A : StrongPhylogeneticNormalNetwork X) : NOCClusteringSystem X :=
  ⟨A.1.clusteringSystem, A.1.isClusteringSystem_clusteringSystem,
    A.isNormal.hasNOCProperty_clusteringSystem⟩

/-- The underlying cluster family of `A.nocClusteringSystem` is `A.1.clusteringSystem`. -/
@[simp] theorem StrongPhylogeneticNormalNetwork.nocClusteringSystem_coe
    (A : StrongPhylogeneticNormalNetwork X) :
    A.nocClusteringSystem.1 = A.1.clusteringSystem :=
  rfl

/-- The isomorphism class of a strong-phylogenetic normal network `A`. -/
def StrongPhylogeneticNormalIsoClass.mk (A : StrongPhylogeneticNormalNetwork X) :
    StrongPhylogeneticNormalIsoClass X :=
  Quotient.mk (strongPhylogeneticNormalSetoid X) A

/-- Two strong-phylogenetic normal networks represent the same isomorphism class if and only if they
are isomorphic. -/
@[simp] theorem StrongPhylogeneticNormalIsoClass.mk_eq_mk_iff
    {A B : StrongPhylogeneticNormalNetwork X} :
    StrongPhylogeneticNormalIsoClass.mk A = StrongPhylogeneticNormalIsoClass.mk B ↔
      Nonempty (A.1.Iso B.1) :=
  Quotient.eq

/-- Every member of `SeparatedPhylogeneticNormalNetwork X` is phylogenetic. -/
theorem SeparatedPhylogeneticNormalNetwork.isPhylogenetic
    (A : SeparatedPhylogeneticNormalNetwork X) : A.1.IsPhylogenetic :=
  A.2.1

/-- Every member of `SeparatedPhylogeneticNormalNetwork X` is separated. -/
theorem SeparatedPhylogeneticNormalNetwork.isSeparated
    (A : SeparatedPhylogeneticNormalNetwork X) : A.1.IsSeparated :=
  A.2.2.1

/-- Every member of `SeparatedPhylogeneticNormalNetwork X` is normal. -/
theorem SeparatedPhylogeneticNormalNetwork.isNormal
    (A : SeparatedPhylogeneticNormalNetwork X) : A.1.IsNormal :=
  A.2.2.2

/-- The NOC clustering system of a phylogenetic, separated, normal network. -/
noncomputable def SeparatedPhylogeneticNormalNetwork.nocClusteringSystem
    (A : SeparatedPhylogeneticNormalNetwork X) : NOCClusteringSystem X :=
  ⟨A.1.clusteringSystem, A.1.isClusteringSystem_clusteringSystem,
    A.isNormal.hasNOCProperty_clusteringSystem⟩

/-- The underlying cluster family of `A.nocClusteringSystem` is `A.1.clusteringSystem`. -/
@[simp] theorem SeparatedPhylogeneticNormalNetwork.nocClusteringSystem_coe
    (A : SeparatedPhylogeneticNormalNetwork X) :
    A.nocClusteringSystem.1 = A.1.clusteringSystem :=
  rfl

/-- The isomorphism class of a phylogenetic, separated, normal network `A`. -/
def SeparatedPhylogeneticNormalIsoClass.mk (A : SeparatedPhylogeneticNormalNetwork X) :
    SeparatedPhylogeneticNormalIsoClass X :=
  Quotient.mk (separatedPhylogeneticNormalSetoid X) A

/-- Two phylogenetic, separated, normal networks represent the same isomorphism class if and only if
they are isomorphic. -/
@[simp] theorem SeparatedPhylogeneticNormalIsoClass.mk_eq_mk_iff
    {A B : SeparatedPhylogeneticNormalNetwork X} :
    SeparatedPhylogeneticNormalIsoClass.mk A = SeparatedPhylogeneticNormalIsoClass.mk B ↔
      Nonempty (A.1.Iso B.1) :=
  Quotient.eq

/-- The clustering system map $N \mapsto \mathfrak{C}_N$ on isomorphism classes of
strong-phylogenetic normal networks. -/
noncomputable def StrongPhylogeneticNormalIsoClass.clusteringSystem
    (c : StrongPhylogeneticNormalIsoClass X) : NOCClusteringSystem X :=
  Quotient.liftOn c StrongPhylogeneticNormalNetwork.nocClusteringSystem
    fun _ _ ⟨ψ⟩ ↦ NOCClusteringSystem.ext ψ.clusteringSystem_eq.symm

/-- Evaluation of `StrongPhylogeneticNormalIsoClass.clusteringSystem` on a representative `A`. -/
@[simp, grind =] theorem StrongPhylogeneticNormalIsoClass.clusteringSystem_mk
    (A : StrongPhylogeneticNormalNetwork X) :
    (StrongPhylogeneticNormalIsoClass.mk A).clusteringSystem = A.nocClusteringSystem :=
  rfl

/-- The clustering system map $N \mapsto \mathfrak{C}_N$ on isomorphism classes of phylogenetic,
separated, normal networks. -/
noncomputable def SeparatedPhylogeneticNormalIsoClass.clusteringSystem
    (d : SeparatedPhylogeneticNormalIsoClass X) : NOCClusteringSystem X :=
  Quotient.liftOn d SeparatedPhylogeneticNormalNetwork.nocClusteringSystem
    fun _ _ ⟨ψ⟩ ↦ NOCClusteringSystem.ext ψ.clusteringSystem_eq.symm

/-- Evaluation of `SeparatedPhylogeneticNormalIsoClass.clusteringSystem` on a representative `A`.
-/
@[simp, grind =] theorem SeparatedPhylogeneticNormalIsoClass.clusteringSystem_mk
    (A : SeparatedPhylogeneticNormalNetwork X) :
    (SeparatedPhylogeneticNormalIsoClass.mk A).clusteringSystem = A.nocClusteringSystem :=
  rfl

/-- The canonical strong-phylogenetic normal network `hasseNetwork` realizing `ℭ ∈ NOC(X)`. -/
noncomputable def NOCClusteringSystem.toStrongPhylogeneticNormalNetwork
    (ℭ : NOCClusteringSystem X) : StrongPhylogeneticNormalNetwork X :=
  ⟨hasseNetwork ℭ.isClusteringSystem,
    isStrongPhylogenetic_hasseNetwork ℭ.isClusteringSystem,
    isNormal_hasseNetwork_of_hasNOCProperty ℭ.isClusteringSystem ℭ.hasNOCProperty⟩

/-- The isomorphism class of the canonical strong-phylogenetic normal network `hasseNetwork`
realizing `ℭ ∈ NOC(X)`. -/
noncomputable def NOCClusteringSystem.toStrongPhylogeneticNormalIsoClass
    (ℭ : NOCClusteringSystem X) : StrongPhylogeneticNormalIsoClass X :=
  StrongPhylogeneticNormalIsoClass.mk ℭ.toStrongPhylogeneticNormalNetwork

/-- The canonical phylogenetic, separated, normal network `separatedNetwork` realizing
`ℭ ∈ NOC(X)`. -/
noncomputable def NOCClusteringSystem.toSeparatedPhylogeneticNormalNetwork
    (ℭ : NOCClusteringSystem X) : SeparatedPhylogeneticNormalNetwork X :=
  ⟨separatedNetwork ℭ.isClusteringSystem,
    isPhylogenetic_separatedNetwork ℭ.isClusteringSystem,
    isSeparated_separatedNetwork ℭ.isClusteringSystem,
    isNormal_separatedNetwork_of_hasNOCProperty ℭ.isClusteringSystem ℭ.hasNOCProperty⟩

/-- The isomorphism class of the canonical phylogenetic, separated, normal network
`separatedNetwork` realizing `ℭ ∈ NOC(X)`. -/
noncomputable def NOCClusteringSystem.toSeparatedPhylogeneticNormalIsoClass
    (ℭ : NOCClusteringSystem X) : SeparatedPhylogeneticNormalIsoClass X :=
  SeparatedPhylogeneticNormalIsoClass.mk ℭ.toSeparatedPhylogeneticNormalNetwork

/-- The clustering system map $N \mapsto \mathfrak{C}_N$ induces a bijection from isomorphism
classes of strong-phylogenetic normal networks on `X` onto $\mathsf{NOC}(X)$, with inverse given
by the Hasse network realization $\mathcal{H}(\mathfrak{C})$. -/
noncomputable def strongPhylogeneticNormalIsoClassEquivNOC :
    StrongPhylogeneticNormalIsoClass X ≃ NOCClusteringSystem X where
  toFun := StrongPhylogeneticNormalIsoClass.clusteringSystem
  invFun := NOCClusteringSystem.toStrongPhylogeneticNormalIsoClass
  left_inv c := by
    refine Quotient.inductionOn c fun A ↦ ?_
    exact StrongPhylogeneticNormalIsoClass.mk_eq_mk_iff.mpr
      (iso_of_isNormal_isStrongPhylogenetic_of_clusteringSystem_eq
        (isNormal_hasseNetwork_of_hasNOCProperty
          A.nocClusteringSystem.isClusteringSystem A.nocClusteringSystem.hasNOCProperty)
        (isStrongPhylogenetic_hasseNetwork A.nocClusteringSystem.isClusteringSystem)
        A.isNormal A.isStrongPhylogenetic
        (clusteringSystem_hasseNetwork A.nocClusteringSystem.isClusteringSystem))
  right_inv ℭ := NOCClusteringSystem.ext (clusteringSystem_hasseNetwork ℭ.isClusteringSystem)

/-- Forward application of `strongPhylogeneticNormalIsoClassEquivNOC`. -/
@[simp, grind =] theorem strongPhylogeneticNormalIsoClassEquivNOC_apply
    (c : StrongPhylogeneticNormalIsoClass X) :
    strongPhylogeneticNormalIsoClassEquivNOC c = c.clusteringSystem :=
  rfl

/-- Inverse application of `strongPhylogeneticNormalIsoClassEquivNOC`. -/
@[simp, grind =] theorem strongPhylogeneticNormalIsoClassEquivNOC_symm_apply
    (ℭ : NOCClusteringSystem X) :
    strongPhylogeneticNormalIsoClassEquivNOC.symm ℭ = ℭ.toStrongPhylogeneticNormalIsoClass :=
  rfl

/-- The clustering system map $N \mapsto \mathfrak{C}_N$ induces a bijection from isomorphism
classes of phylogenetic, separated, normal networks on `X` onto $\mathsf{NOC}(X)$, with inverse
given by the canonical separated realization `separatedNetwork`. -/
noncomputable def separatedPhylogeneticNormalIsoClassEquivNOC :
    SeparatedPhylogeneticNormalIsoClass X ≃ NOCClusteringSystem X where
  toFun := SeparatedPhylogeneticNormalIsoClass.clusteringSystem
  invFun := NOCClusteringSystem.toSeparatedPhylogeneticNormalIsoClass
  left_inv d := by
    refine Quotient.inductionOn d fun A ↦ ?_
    exact SeparatedPhylogeneticNormalIsoClass.mk_eq_mk_iff.mpr
      (iso_of_isNormal_isPhylogenetic_isSeparated_of_clusteringSystem_eq
        (isNormal_separatedNetwork_of_hasNOCProperty
          A.nocClusteringSystem.isClusteringSystem A.nocClusteringSystem.hasNOCProperty)
        (isPhylogenetic_separatedNetwork A.nocClusteringSystem.isClusteringSystem)
        (isSeparated_separatedNetwork A.nocClusteringSystem.isClusteringSystem)
        A.isNormal A.isPhylogenetic A.isSeparated
        (clusteringSystem_separatedNetwork A.nocClusteringSystem.isClusteringSystem))
  right_inv ℭ := NOCClusteringSystem.ext (clusteringSystem_separatedNetwork ℭ.isClusteringSystem)

/-- Forward application of `separatedPhylogeneticNormalIsoClassEquivNOC`. -/
@[simp, grind =] theorem separatedPhylogeneticNormalIsoClassEquivNOC_apply
    (d : SeparatedPhylogeneticNormalIsoClass X) :
    separatedPhylogeneticNormalIsoClassEquivNOC d = d.clusteringSystem :=
  rfl

/-- Inverse application of `separatedPhylogeneticNormalIsoClassEquivNOC`. -/
@[simp, grind =] theorem separatedPhylogeneticNormalIsoClassEquivNOC_symm_apply
    (ℭ : NOCClusteringSystem X) :
    separatedPhylogeneticNormalIsoClassEquivNOC.symm ℭ =
      ℭ.toSeparatedPhylogeneticNormalIsoClass :=
  rfl

/-- Canonical bijection between isomorphism classes of strong-phylogenetic normal networks on `X`
and isomorphism classes of phylogenetic, separated, normal networks on `X` preserving the
clustering system. -/
noncomputable def strongPhylogeneticNormalIsoClassEquivSeparated :
    StrongPhylogeneticNormalIsoClass X ≃ SeparatedPhylogeneticNormalIsoClass X :=
  strongPhylogeneticNormalIsoClassEquivNOC.trans separatedPhylogeneticNormalIsoClassEquivNOC.symm

/-- Forward application of `strongPhylogeneticNormalIsoClassEquivSeparated`. -/
@[simp, grind =] theorem strongPhylogeneticNormalIsoClassEquivSeparated_apply
    (c : StrongPhylogeneticNormalIsoClass X) :
    strongPhylogeneticNormalIsoClassEquivSeparated c =
      c.clusteringSystem.toSeparatedPhylogeneticNormalIsoClass :=
  rfl

/-- Inverse application of `strongPhylogeneticNormalIsoClassEquivSeparated`. -/
@[simp, grind =] theorem strongPhylogeneticNormalIsoClassEquivSeparated_symm_apply
    (d : SeparatedPhylogeneticNormalIsoClass X) :
    strongPhylogeneticNormalIsoClassEquivSeparated.symm d =
      d.clusteringSystem.toStrongPhylogeneticNormalIsoClass :=
  rfl

/-- `strongPhylogeneticNormalIsoClassEquivSeparated` preserves the clustering system. -/
theorem clusteringSystem_strongPhylogeneticNormalIsoClassEquivSeparated
    (c : StrongPhylogeneticNormalIsoClass X) :
    (strongPhylogeneticNormalIsoClassEquivSeparated c).clusteringSystem = c.clusteringSystem :=
  separatedPhylogeneticNormalIsoClassEquivNOC.apply_symm_apply c.clusteringSystem

/-- `strongPhylogeneticNormalIsoClassEquivSeparated.symm` preserves the clustering system. -/
theorem clusteringSystem_strongPhylogeneticNormalIsoClassEquivSeparated_symm
    (d : SeparatedPhylogeneticNormalIsoClass X) :
    (strongPhylogeneticNormalIsoClassEquivSeparated.symm d).clusteringSystem = d.clusteringSystem :=
  strongPhylogeneticNormalIsoClassEquivNOC.apply_symm_apply d.clusteringSystem

/-- Uniqueness characterization of `strongPhylogeneticNormalIsoClassEquivSeparated`: a
strong-phylogenetic normal network class `c` is mapped to the unique phylogenetic, separated,
normal network class `d` satisfying `d.clusteringSystem = c.clusteringSystem`. -/
theorem strongPhylogeneticNormalIsoClassEquivSeparated_spec
    (c : StrongPhylogeneticNormalIsoClass X) (d : SeparatedPhylogeneticNormalIsoClass X) :
    d = strongPhylogeneticNormalIsoClassEquivSeparated c ↔
      d.clusteringSystem = c.clusteringSystem := by
  constructor
  · rintro rfl
    exact clusteringSystem_strongPhylogeneticNormalIsoClassEquivSeparated c
  · intro h
    apply separatedPhylogeneticNormalIsoClassEquivNOC.injective
    rw [separatedPhylogeneticNormalIsoClassEquivNOC_apply, h,
      ← clusteringSystem_strongPhylogeneticNormalIsoClassEquivSeparated c,
      separatedPhylogeneticNormalIsoClassEquivNOC_apply]

end Bijections

/-! ### 3. Enumerative consequences ($q_n$ and $q_{n,k}$) from Section 5 -/

/-- The number $q_n = |\mathsf{NOC}(X)|$ of clustering systems on `X` satisfying the NOC property.
-/
noncomputable def nocClusteringSystemCount (X : Type u) [Fintype X] : ℕ :=
  Fintype.card (NOCClusteringSystem X)

/-- Definitional unfolding of `PhylogeneticNetwork.nocClusteringSystemCount`. -/
lemma nocClusteringSystemCount_def (X : Type u) [Fintype X] :
    nocClusteringSystemCount X = Fintype.card (NOCClusteringSystem X) :=
  rfl

/-- The number $q_{n,k}$ of NOC clustering systems `ℭ` on `X` whose Hasse network
`hasseNetwork ℭ.isClusteringSystem` has exactly `k` reticulation vertices. -/
noncomputable def nocClusteringSystemWithReticulationsCount
    (X : Type u) [Fintype X] (k : ℕ) : ℕ :=
  Fintype.card
    {ℭ : NOCClusteringSystem X // (hasseNetwork ℭ.isClusteringSystem).reticulationCount = k}

/-- Definitional unfolding of `PhylogeneticNetwork.nocClusteringSystemWithReticulationsCount`. -/
lemma nocClusteringSystemWithReticulationsCount_def (X : Type u) [Fintype X] (k : ℕ) :
    nocClusteringSystemWithReticulationsCount X k =
      Fintype.card
        {ℭ : NOCClusteringSystem X // (hasseNetwork ℭ.isClusteringSystem).reticulationCount = k} :=
  rfl

section Enumeration

variable {X : Type u} [Fintype X]

/-- Fintype instance on `StrongPhylogeneticNormalIsoClass X` via
`strongPhylogeneticNormalIsoClassEquivNOC`. -/
noncomputable instance instFintypeStrongPhylogeneticNormalIsoClass :
    Fintype (StrongPhylogeneticNormalIsoClass X) :=
  Fintype.ofEquiv (NOCClusteringSystem X) strongPhylogeneticNormalIsoClassEquivNOC.symm

/-- Fintype instance on `SeparatedPhylogeneticNormalIsoClass X` via
`separatedPhylogeneticNormalIsoClassEquivNOC`. -/
noncomputable instance instFintypeSeparatedPhylogeneticNormalIsoClass :
    Fintype (SeparatedPhylogeneticNormalIsoClass X) :=
  Fintype.ofEquiv (NOCClusteringSystem X) separatedPhylogeneticNormalIsoClassEquivNOC.symm

/-- The number of isomorphism classes of strong-phylogenetic normal networks on `X` equals
`nocClusteringSystemCount X` ($q_n$). -/
theorem card_strongPhylogeneticNormalIsoClass_eq :
    Fintype.card (StrongPhylogeneticNormalIsoClass X) = nocClusteringSystemCount X :=
  Fintype.card_congr strongPhylogeneticNormalIsoClassEquivNOC

/-- The number of isomorphism classes of phylogenetic, separated, normal networks on `X` equals
`nocClusteringSystemCount X` ($q_n$). -/
theorem card_separatedPhylogeneticNormalIsoClass_eq :
    Fintype.card (SeparatedPhylogeneticNormalIsoClass X) = nocClusteringSystemCount X :=
  Fintype.card_congr separatedPhylogeneticNormalIsoClassEquivNOC

/-- The number of isomorphism classes of strong-phylogenetic normal networks on `X` equals the
number of isomorphism classes of phylogenetic, separated, normal networks on `X`. -/
theorem card_strongPhylogeneticNormalIsoClass_eq_card_separatedPhylogeneticNormalIsoClass :
    Fintype.card (StrongPhylogeneticNormalIsoClass X) =
      Fintype.card (SeparatedPhylogeneticNormalIsoClass X) :=
  Fintype.card_congr strongPhylogeneticNormalIsoClassEquivSeparated

/-- In `hasseNetwork hℭ`, the indegree of a cluster vertex `B` equals the number of its cover
parents `(coverParents ℭ B.1).card`. -/
theorem inDegree_hasseNetwork_eq_card_coverParents {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (B : {C : Finset X // C ∈ ℭ}) :
    (hasseNetwork hℭ).digraph.inDegree B = (coverParents ℭ B.1).card := by
  classical
  rw [@Digraph.inDegree_eq_card_filter _ _ (hasseNetwork hℭ).digraph (Classical.decRel _)]
  refine Finset.card_bij (fun A _ ↦ A.1) ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter] at hA
    exact mem_coverParents.mpr ⟨A.2, hA.2⟩
  · intro A₁ _ A₂ _ hEq
    exact Subtype.ext hEq
  · intro P hP
    obtain ⟨hPℭ, hcov⟩ := mem_coverParents.mp hP
    exact ⟨⟨P, hPℭ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩, rfl⟩

/-- A cluster vertex `B` in `hasseNetwork hℭ` is a reticulation vertex if and only if `B.1` is a
cluster reticulation in `ℭ` (`1 < (coverParents ℭ B.1).card`). -/
theorem isReticulation_hasseNetwork_iff_isClusterReticulation {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (B : {C : Finset X // C ∈ ℭ}) :
    (hasseNetwork hℭ).IsReticulation B ↔ IsClusterReticulation ℭ B.1 := by
  rw [isReticulation_iff, isClusterReticulation_iff, inDegree_hasseNetwork_eq_card_coverParents]

/-- The number of reticulation vertices in `hasseNetwork hℭ` equals the number of cluster
reticulations in `ℭ`. -/
theorem reticulationCount_hasseNetwork_eq_card_filter_isClusterReticulation {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).reticulationCount =
      (@Finset.filter (Finset X) (IsClusterReticulation ℭ) (Classical.decPred _) ℭ).card := by
  classical
  rw [reticulationCount_def]
  refine Finset.card_bij (fun B _ ↦ B.1) ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨B.2, (isReticulation_hasseNetwork_iff_isClusterReticulation hℭ B).mp hB.2⟩
  · intro B₁ _ B₂ _ hEq
    exact Subtype.ext hEq
  · intro C hC
    rw [Finset.mem_filter] at hC
    exact ⟨⟨C, hC.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isReticulation_hasseNetwork_iff_isClusterReticulation hℭ ⟨C, hC.1⟩).mpr hC.2⟩, rfl⟩

/-- The reticulation count of an isomorphism class of strong-phylogenetic normal networks on `X`. -/
noncomputable def StrongPhylogeneticNormalIsoClass.reticulationCount
    (c : StrongPhylogeneticNormalIsoClass X) : ℕ :=
  Quotient.liftOn c (fun A : StrongPhylogeneticNormalNetwork X ↦ A.1.reticulationCount)
    fun _ _ ⟨ψ⟩ ↦ ψ.reticulationCount_eq.symm

/-- Evaluation of `StrongPhylogeneticNormalIsoClass.reticulationCount` on a representative `A`. -/
@[simp, grind =] theorem StrongPhylogeneticNormalIsoClass.reticulationCount_mk
    (A : StrongPhylogeneticNormalNetwork X) :
    (StrongPhylogeneticNormalIsoClass.mk A).reticulationCount = A.1.reticulationCount :=
  rfl

/-- The reticulation count of `ℭ.toStrongPhylogeneticNormalIsoClass` is the reticulation count of
`hasseNetwork ℭ.isClusteringSystem`. -/
@[simp] theorem NOCClusteringSystem.reticulationCount_toStrongPhylogeneticNormalIsoClass
    (ℭ : NOCClusteringSystem X) :
    ℭ.toStrongPhylogeneticNormalIsoClass.reticulationCount =
      (hasseNetwork ℭ.isClusteringSystem).reticulationCount :=
  rfl

/-- For every isomorphism class `c : StrongPhylogeneticNormalIsoClass X`, `c.reticulationCount`
equals the reticulation count of the Hasse network of `c.clusteringSystem`. -/
theorem StrongPhylogeneticNormalIsoClass.reticulationCount_eq_hasseNetwork
    (c : StrongPhylogeneticNormalIsoClass X) :
    c.reticulationCount = (hasseNetwork c.clusteringSystem.isClusteringSystem).reticulationCount :=
  congrArg StrongPhylogeneticNormalIsoClass.reticulationCount
    (strongPhylogeneticNormalIsoClassEquivNOC.symm_apply_apply c).symm

/-- Bijection between isomorphism classes of strong-phylogenetic normal networks on `X` with
exactly `k` reticulation vertices and NOC clustering systems on `X` whose Hasse network has
exactly `k` reticulation vertices. -/
noncomputable def strongPhylogeneticNormalIsoClassWithReticulationsEquiv (k : ℕ) :
    {c : StrongPhylogeneticNormalIsoClass X // c.reticulationCount = k} ≃
      {ℭ : NOCClusteringSystem X // (hasseNetwork ℭ.isClusteringSystem).reticulationCount = k} :=
  Equiv.subtypeEquiv strongPhylogeneticNormalIsoClassEquivNOC fun c ↦ by
    rw [strongPhylogeneticNormalIsoClassEquivNOC_apply,
      ← StrongPhylogeneticNormalIsoClass.reticulationCount_eq_hasseNetwork]

/-- Forward application of `strongPhylogeneticNormalIsoClassWithReticulationsEquiv`. -/
@[simp, grind =] theorem strongPhylogeneticNormalIsoClassWithReticulationsEquiv_apply_coe
    (k : ℕ) (c : {c : StrongPhylogeneticNormalIsoClass X // c.reticulationCount = k}) :
    (strongPhylogeneticNormalIsoClassWithReticulationsEquiv k c).1 = c.1.clusteringSystem :=
  rfl

/-- Inverse application of `strongPhylogeneticNormalIsoClassWithReticulationsEquiv`. -/
@[simp, grind =] theorem strongPhylogeneticNormalIsoClassWithReticulationsEquiv_symm_apply_coe
    (k : ℕ)
    (ℭ : {ℭ : NOCClusteringSystem X // (hasseNetwork ℭ.isClusteringSystem).reticulationCount = k}) :
    ((strongPhylogeneticNormalIsoClassWithReticulationsEquiv k).symm ℭ).1 =
      ℭ.1.toStrongPhylogeneticNormalIsoClass :=
  rfl

/-- The number of isomorphism classes of strong-phylogenetic normal networks on `X` with exactly
`k` reticulation vertices equals `nocClusteringSystemWithReticulationsCount X k` ($q_{n,k}$). -/
theorem card_strongPhylogeneticNormalIsoClass_with_reticulations_eq (k : ℕ) :
    Fintype.card {c : StrongPhylogeneticNormalIsoClass X // c.reticulationCount = k} =
      nocClusteringSystemWithReticulationsCount X k :=
  Fintype.card_congr (strongPhylogeneticNormalIsoClassWithReticulationsEquiv k)

end Enumeration

/-! ### 4. Intended-domain non-vacuity and concrete benchmarks on `Fin 2` and `Fin 3` -/

section NonVacuityAndBenchmarks

variable {X : Type u} [Fintype X]

/-- For every nonempty finite leaf type `X`, `NOCClusteringSystem X` is nonempty. -/
instance instNonemptyNOCClusteringSystem [Nonempty X] : Nonempty (NOCClusteringSystem X) := by
  obtain ⟨ℭ, hℭ, hnoc, -⟩ := exists_isClusteringSystem_hasNOCProperty_card_eq (X := X)
  exact ⟨⟨ℭ, hℭ, hnoc⟩⟩

/-- For every nonempty finite leaf type `X`, `StrongPhylogeneticNormalIsoClass X` is nonempty. -/
instance instNonemptyStrongPhylogeneticNormalIsoClass [Nonempty X] :
    Nonempty (StrongPhylogeneticNormalIsoClass X) :=
  ⟨strongPhylogeneticNormalIsoClassEquivNOC.symm (Classical.arbitrary (NOCClusteringSystem X))⟩

/-- For every nonempty finite leaf type `X`, `SeparatedPhylogeneticNormalIsoClass X` is nonempty. -/
instance instNonemptySeparatedPhylogeneticNormalIsoClass [Nonempty X] :
    Nonempty (SeparatedPhylogeneticNormalIsoClass X) :=
  ⟨separatedPhylogeneticNormalIsoClassEquivNOC.symm (Classical.arbitrary (NOCClusteringSystem X))⟩

/-- For every nonempty finite leaf type `X`, $q_n = \mathrm{nocClusteringSystemCount}\; X > 0$. -/
theorem nocClusteringSystemCount_pos [Nonempty X] : 0 < nocClusteringSystemCount X :=
  Fintype.card_pos

/-- `cherryNetworkFinTwo` bundled as a `StrongPhylogeneticNormalNetwork (Fin 2)`. -/
def cherryStrongPhylogeneticNormalNetwork : StrongPhylogeneticNormalNetwork (Fin 2) :=
  ⟨cherryNetworkFinTwo, cherryNetworkFinTwo_properties.1, isNormal_cherryNetworkFinTwo⟩

/-- `cherryNetworkFinTwo` bundled as a `SeparatedPhylogeneticNormalNetwork (Fin 2)`. -/
def cherrySeparatedPhylogeneticNormalNetwork : SeparatedPhylogeneticNormalNetwork (Fin 2) :=
  ⟨cherryNetworkFinTwo, cherryNetworkFinTwo_properties.1.isPhylogenetic,
    cherryNetworkFinTwo_properties.2.1, isNormal_cherryNetworkFinTwo⟩

/-- The isomorphism class of `cherryStrongPhylogeneticNormalNetwork` has `0` reticulations. -/
theorem reticulationCount_cherryStrongPhylogeneticNormalIsoClass :
    (StrongPhylogeneticNormalIsoClass.mk cherryStrongPhylogeneticNormalNetwork).reticulationCount =
      0 :=
  cherryNetworkFinTwo_properties.2.2

/-- On `Fin 2`, there is at least one NOC clustering system with `0` reticulations ($q_{2,0} > 0$).
-/
theorem nocClusteringSystemWithReticulationsCount_fin_two_zero_pos :
    0 < nocClusteringSystemWithReticulationsCount (Fin 2) 0 := by
  rw [nocClusteringSystemWithReticulationsCount_def]
  have : Nonempty
      {ℭ : NOCClusteringSystem (Fin 2) //
        (hasseNetwork ℭ.isClusteringSystem).reticulationCount = 0} :=
    ⟨strongPhylogeneticNormalIsoClassWithReticulationsEquiv 0
      ⟨StrongPhylogeneticNormalIsoClass.mk cherryStrongPhylogeneticNormalNetwork,
        reticulationCount_cherryStrongPhylogeneticNormalIsoClass⟩⟩
  exact Fintype.card_pos

/-- The extremal NOC clustering system on `Fin 3` bundled as a `NOCClusteringSystem (Fin 3)`. -/
def extremalNOCClusteringSystemThree : NOCClusteringSystem (Fin 3) :=
  ⟨extremalNOCSystem 3, isClusteringSystem_extremalNOCSystem, hasNOCProperty_extremalNOCSystem 3⟩

/-- `extremalNOCClusteringSystemThree` has `6 = 3 * 4 / 2` clusters. -/
@[simp] theorem card_extremalNOCClusteringSystemThree :
    extremalNOCClusteringSystemThree.1.card = 6 :=
  card_extremalNOCSystem 3

/-- Both canonical network realizations (`hasseNetwork` and `separatedNetwork`) of
`extremalNOCClusteringSystemThree` are normal networks on `Fin 3` realizing
`extremalNOCSystem 3`. -/
theorem extremalNOCClusteringSystemThree_realizations :
    let N₁ := extremalNOCClusteringSystemThree.toStrongPhylogeneticNormalNetwork.1
    let N₂ := extremalNOCClusteringSystemThree.toSeparatedPhylogeneticNormalNetwork.1
    N₁.IsNormal ∧ N₁.IsStrongPhylogenetic ∧ N₁.clusteringSystem = extremalNOCSystem 3 ∧
      N₂.IsNormal ∧ N₂.IsPhylogenetic ∧ N₂.IsSeparated ∧
      N₂.clusteringSystem = extremalNOCSystem 3 :=
  ⟨extremalNOCClusteringSystemThree.toStrongPhylogeneticNormalNetwork.isNormal,
    extremalNOCClusteringSystemThree.toStrongPhylogeneticNormalNetwork.isStrongPhylogenetic,
    clusteringSystem_hasseNetwork extremalNOCClusteringSystemThree.isClusteringSystem,
    extremalNOCClusteringSystemThree.toSeparatedPhylogeneticNormalNetwork.isNormal,
    extremalNOCClusteringSystemThree.toSeparatedPhylogeneticNormalNetwork.isPhylogenetic,
    extremalNOCClusteringSystemThree.toSeparatedPhylogeneticNormalNetwork.isSeparated,
    clusteringSystem_separatedNetwork extremalNOCClusteringSystemThree.isClusteringSystem⟩

end NonVacuityAndBenchmarks

section ConcreteThreeReticulations

private instance instDecidableCoversIn {X : Type u} [DecidableEq X] (ℭ : Finset (Finset X))
    (A B : Finset X) : Decidable (CoversIn ℭ A B) :=
  inferInstanceAs (Decidable (B ⊂ A ∧ ¬ ∃ C ∈ ℭ, B ⊂ C ∧ C ⊂ A))

private lemma isClusterReticulation_iff_decide {X : Type u} [DecidableEq X] (ℭ : Finset (Finset X))
    (B : Finset X) :
    IsClusterReticulation ℭ B ↔
      1 < (ℭ.filter (fun A ↦ CoversIn ℭ A B)).card := by
  rw [isClusterReticulation_iff, coverParents_def]
  congr!

/-- In `extremalNOCSystem 3`, `{0}` is a cluster reticulation (covered by both `{0, 1}` and
`{0, 2}`). -/
theorem isClusterReticulation_zero_extremalNOCSystem_three :
    IsClusterReticulation (extremalNOCSystem 3) {0} := by
  rw [isClusterReticulation_iff_decide]
  decide

/-- The canonical separated normal network realizing `extremalNOCSystem 3` is not
strong-phylogenetic (its upper reticulation vertex for `{0}` has outdegree `1`), demonstrating that
the strong-phylogenetic and separated classes of normal networks are genuinely distinct. -/
theorem not_isStrongPhylogenetic_separatedNetwork_extremalNOCThree :
    ¬ (separatedNetwork
      extremalNOCClusteringSystemThree.isClusteringSystem).IsStrongPhylogenetic := by
  intro hsp
  let c₀ : {C : Finset (Fin 3) // C ∈ extremalNOCSystem 3} :=
    ⟨{0}, extremalNOCClusteringSystemThree.isClusteringSystem.singleton_mem 0⟩
  have hret : IsClusterReticulation (extremalNOCSystem 3) c₀.1 :=
    isClusterReticulation_zero_extremalNOCSystem_three
  have hout :
      (separatedNetwork extremalNOCClusteringSystemThree.isClusteringSystem).digraph.outDegree
        (topVertex c₀) = 1 :=
    outDegree_topVertex_of_isClusterReticulation hret
  exact hsp (topVertex c₀) hout

/-- In `extremalNOCSystem 3`, `{0}` is the unique cluster reticulation (covered by both `{0, 1}`
and `{0, 2}`), so its canonical strong-phylogenetic normal network `hasseNetwork` has exactly `1`
reticulation vertex. -/
theorem reticulationCount_hasseNetwork_extremalNOCClusteringSystemThree :
    (hasseNetwork extremalNOCClusteringSystemThree.isClusteringSystem).reticulationCount = 1 := by
  classical
  change (hasseNetwork (isClusteringSystem_extremalNOCSystem (n := 3))).reticulationCount = 1
  rw [reticulationCount_hasseNetwork_eq_card_filter_isClusterReticulation]
  have hfilter :
      @Finset.filter (Finset (Fin 3)) (IsClusterReticulation (extremalNOCSystem 3))
        (Classical.decPred _) (extremalNOCSystem 3) =
      (extremalNOCSystem 3).filter (fun B ↦
        1 < ((extremalNOCSystem 3).filter (fun A ↦
          CoversIn (extremalNOCSystem 3) A B)).card) := by
    ext B
    simp only [Finset.mem_filter, isClusterReticulation_iff_decide]
  rw [hfilter]
  decide

/-- On `Fin 3`, there is at least one NOC clustering system with `1` reticulation ($q_{3,1} > 0$).
-/
theorem nocClusteringSystemWithReticulationsCount_fin_three_one_pos :
    0 < nocClusteringSystemWithReticulationsCount (Fin 3) 1 := by
  rw [nocClusteringSystemWithReticulationsCount_def]
  have : Nonempty
      {ℭ : NOCClusteringSystem (Fin 3) //
        (hasseNetwork ℭ.isClusteringSystem).reticulationCount = 1} :=
    ⟨⟨extremalNOCClusteringSystemThree,
      reticulationCount_hasseNetwork_extremalNOCClusteringSystemThree⟩⟩
  exact Fintype.card_pos

end ConcreteThreeReticulations

end PhylogeneticNetwork

end Papers.arxiv_2609_13336
