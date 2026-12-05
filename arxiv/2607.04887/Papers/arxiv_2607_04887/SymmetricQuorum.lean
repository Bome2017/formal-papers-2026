module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Amores-Sesar, Christian Cachin,
   Simon Holmgaard Kamp, Juan Villacis, "Symmetry all the way down", arXiv:2607.04887,
   https://arxiv.org/abs/2607.04887. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems
public import Mathlib.Order.Antichain
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Symmetric Byzantine Quorum Systems and the $Q^3$-Condition

This module formalizes Section 2 (`sec:preliminaries`, `sec:symmetric-trust`) of
Ignacio Amores-Sesar, Christian Cachin, Simon Holmgaard Kamp, and Juan Villacis,
*Symmetry all the way down* (`arXiv:2607.04887`), reusing
`Cslib.Distributed.ByzantineQuorum.QuorumSystem` and
`Cslib.Distributed.ByzantineQuorum.QuorumSystem.IsAvailableFor`.

## Main definitions

* `Papers.arxiv_2607_04887.downwardClosure`: the downward closure $\mathcal{A}^*$ of a family.
* `Papers.arxiv_2607_04887.bijectiveComplement`: the bijective complement $\overline{\mathcal{S}}$
  of a family of subsets.
* `Papers.arxiv_2607_04887.canonicalQuorum` / `canonicalFailProne`: canonical dual constructions.
* `Papers.arxiv_2607_04887.minimizeQuorums`: inclusion-minimal elements of a quorum system.
* `Papers.arxiv_2607_04887.IsConsistentFor`, `IsSymmetricBQS`, `IsMinimalSymmetricBQS`:
  Definition 2.1 (`def:quorum`).
* `Papers.arxiv_2607_04887.SatisfiesQ3`: Definition 2.2 ($Q^3$-condition).

## Main results

* `Papers.arxiv_2607_04887.exists_isSymmetricBQS_iff_satisfiesQ3` and
  `Papers.arxiv_2607_04887.exists_isMinimalSymmetricBQS_iff_satisfiesQ3`:
  Lemma 2.1 (`lem:canon`, Byzantine quorum system existence iff $Q^3(\mathcal{F})$).
* `Papers.arxiv_2607_04887.isSymmetricBQS_canonicalQuorum_of_satisfiesQ3` and
  `Papers.arxiv_2607_04887.isMinimalSymmetricBQS_canonicalQuorum_of_satisfiesQ3`:
  validity of the canonical quorum system $\overline{\mathcal{F}}$.
* `Papers.arxiv_2607_04887.isThresholdDisseminationQuorumSystem_iff_isSymmetricBQS`:
  equivalence with upstream threshold dissemination quorum systems.
* `Papers.arxiv_2607_04887.canonicalQuorum_not_isAntichain_of_non_antichain`:
  witness showing that $\overline{\mathcal{F}}$ requires $\mathcal{F}$ to be an antichain
  to satisfy the strict antichain clause of Definition 2.1.
-/

public section

namespace Papers.arxiv_2607_04887

open Cslib.Distributed.ByzantineQuorum

/-! ### Downward closure, bijective complement, and minimization -/

/-- Downward closure $\mathcal{A}^* = \{A' \mid \exists A \in \mathcal{A},\, A' \subseteq A\}$
of a finite family of process subsets (`main.tex:301`). -/
def downwardClosure {P : Type*} [DecidableEq P] (𝒜 : Finset (Finset P)) : Finset (Finset P) :=
  𝒜.biUnion Finset.powerset

/-- Membership characterization for `downwardClosure`. -/
theorem mem_downwardClosure_iff {P : Type*} [DecidableEq P]
    {𝒜 : Finset (Finset P)} {A' : Finset P} :
    A' ∈ downwardClosure 𝒜 ↔ ∃ A ∈ 𝒜, A' ⊆ A := by
  simp only [downwardClosure, Finset.mem_biUnion, Finset.mem_powerset]

/-- Every member of a family lies in its downward closure. -/
theorem subset_downwardClosure {P : Type*} [DecidableEq P] (𝒜 : Finset (Finset P)) :
    𝒜 ⊆ downwardClosure 𝒜 := fun A hA =>
  mem_downwardClosure_iff.mpr ⟨A, hA, Finset.Subset.refl A⟩

/-- The empty set lies in `downwardClosure 𝒜` if and only if `𝒜` is nonempty. -/
@[simp]
theorem empty_mem_downwardClosure_iff {P : Type*} [DecidableEq P] {𝒜 : Finset (Finset P)} :
    ∅ ∈ downwardClosure 𝒜 ↔ 𝒜.Nonempty := by
  simp only [mem_downwardClosure_iff, Finset.empty_subset, and_true, Finset.Nonempty]

/-- Downward closure is closed under taking subsets. -/
theorem mem_downwardClosure_of_subset {P : Type*} [DecidableEq P]
    {𝒜 : Finset (Finset P)} {A₁ A₂ : Finset P}
    (hsub : A₁ ⊆ A₂) (hA₂ : A₂ ∈ downwardClosure 𝒜) :
    A₁ ∈ downwardClosure 𝒜 := by
  obtain ⟨A, hA, hA₂A⟩ := mem_downwardClosure_iff.mp hA₂
  exact mem_downwardClosure_iff.mpr ⟨A, hA, hsub.trans hA₂A⟩

/-- Downward closure is idempotent. -/
@[simp]
theorem downwardClosure_idempotent {P : Type*} [DecidableEq P] (𝒜 : Finset (Finset P)) :
    downwardClosure (downwardClosure 𝒜) = downwardClosure 𝒜 := by
  ext A
  simp only [mem_downwardClosure_iff]
  constructor
  · rintro ⟨B, ⟨C, hC, hBC⟩, hAB⟩
    exact ⟨C, hC, hAB.trans hBC⟩
  · rintro ⟨C, hC, hAC⟩
    exact ⟨C, ⟨C, hC, Finset.Subset.refl C⟩, hAC⟩

/-- Bijective complement $\overline{\mathcal{S}}$ of a family of subsets of a finite process
universe `P` (`main.tex:378`): all complements `Finset.univ \ S` for `S ∈ 𝒮`. -/
def bijectiveComplement {P : Type*} [Fintype P] [DecidableEq P]
    (𝒮 : Finset (Finset P)) : Finset (Finset P) :=
  𝒮.image fun S => Finset.univ \ S

/-- Membership characterization for `bijectiveComplement`. -/
theorem mem_bijectiveComplement_iff {P : Type*} [Fintype P] [DecidableEq P]
    {𝒮 : Finset (Finset P)} {T : Finset P} :
    T ∈ bijectiveComplement 𝒮 ↔ Finset.univ \ T ∈ 𝒮 := by
  simp only [bijectiveComplement, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hinv : Finset.univ \ (Finset.univ \ S) = S := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    rwa [hinv]
  · intro hT
    refine ⟨Finset.univ \ T, hT, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]

/-- Complementing a set in `𝒮` lands in `bijectiveComplement 𝒮`. -/
theorem sdiff_mem_bijectiveComplement {P : Type*} [Fintype P] [DecidableEq P]
    {𝒮 : Finset (Finset P)} {S : Finset P} (hS : S ∈ 𝒮) :
    Finset.univ \ S ∈ bijectiveComplement 𝒮 :=
  Finset.mem_image.mpr ⟨S, hS, rfl⟩

/-- Bijective complement is an involution. -/
@[simp]
theorem bijectiveComplement_involutive {P : Type*} [Fintype P] [DecidableEq P]
    (𝒮 : Finset (Finset P)) :
    bijectiveComplement (bijectiveComplement 𝒮) = 𝒮 := by
  ext S
  simp only [mem_bijectiveComplement_iff]
  have hinv : Finset.univ \ (Finset.univ \ S) = S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  rw [hinv]

/-- Bijective complement preserves and reflects the antichain property. -/
theorem isAntichain_bijectiveComplement_iff {P : Type*} [Fintype P] [DecidableEq P]
    {𝒮 : Finset (Finset P)} :
    IsAntichain (· ⊆ ·) (bijectiveComplement 𝒮 : Set (Finset P)) ↔
      IsAntichain (· ⊆ ·) (𝒮 : Set (Finset P)) := by
  have himp : ∀ {𝒜 : Finset (Finset P)},
      IsAntichain (· ⊆ ·) (𝒜 : Set (Finset P)) →
        IsAntichain (· ⊆ ·) (bijectiveComplement 𝒜 : Set (Finset P)) := by
    intro 𝒜 hA S₁ hS₁ S₂ hS₂ hne hsub
    rw [Finset.mem_coe, mem_bijectiveComplement_iff] at hS₁ hS₂
    have hrev : Finset.univ \ S₂ ⊆ Finset.univ \ S₁ :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
    have hne' : Finset.univ \ S₂ ≠ Finset.univ \ S₁ := by
      intro heq
      apply hne
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      tauto
    exact hA hS₂ hS₁ hne' hrev
  exact ⟨fun h => bijectiveComplement_involutive 𝒮 ▸ himp h, himp⟩

/-- The canonical quorum system $\overline{\mathcal{F}}$ associated to a fail-prone system
`ℱ` (`main.tex:378`). -/
def canonicalQuorum {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (Finset P)) : QuorumSystem P :=
  ⟨bijectiveComplement ℱ⟩

/-- The canonical fail-prone system $\overline{\mathcal{Q}}$ associated to a quorum system
`qs` (`main.tex:427`, `main.tex:616`). -/
def canonicalFailProne {P : Type*} [Fintype P] [DecidableEq P]
    (qs : QuorumSystem P) : Finset (Finset P) :=
  bijectiveComplement qs.quorums

/-- Membership in `canonicalQuorum ℱ`. -/
theorem mem_canonicalQuorum_iff {P : Type*} [Fintype P] [DecidableEq P]
    {ℱ : Finset (Finset P)} {Q : Finset P} :
    Q ∈ (canonicalQuorum ℱ).quorums ↔ Finset.univ \ Q ∈ ℱ :=
  mem_bijectiveComplement_iff

/-- Membership in `canonicalFailProne qs`. -/
theorem mem_canonicalFailProne_iff {P : Type*} [Fintype P] [DecidableEq P]
    {qs : QuorumSystem P} {F : Finset P} :
    F ∈ canonicalFailProne qs ↔ Finset.univ \ F ∈ qs.quorums :=
  mem_bijectiveComplement_iff

/-- Complementing a fail-prone set yields a quorum in `canonicalQuorum ℱ`. -/
theorem sdiff_mem_canonicalQuorum {P : Type*} [Fintype P] [DecidableEq P]
    {ℱ : Finset (Finset P)} {F : Finset P} (hF : F ∈ ℱ) :
    Finset.univ \ F ∈ (canonicalQuorum ℱ).quorums :=
  sdiff_mem_bijectiveComplement hF

/-- Complementing a quorum yields a fail-prone set in `canonicalFailProne qs`. -/
theorem sdiff_mem_canonicalFailProne {P : Type*} [Fintype P] [DecidableEq P]
    {qs : QuorumSystem P} {Q : Finset P} (hQ : Q ∈ qs.quorums) :
    Finset.univ \ Q ∈ canonicalFailProne qs :=
  sdiff_mem_bijectiveComplement hQ

/-- `canonicalFailProne` is a left inverse to `canonicalQuorum`. -/
@[simp]
theorem canonicalFailProne_canonicalQuorum {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (Finset P)) :
    canonicalFailProne (canonicalQuorum ℱ) = ℱ :=
  bijectiveComplement_involutive ℱ

/-- `canonicalQuorum` is a left inverse to `canonicalFailProne`. -/
@[simp]
theorem canonicalQuorum_canonicalFailProne {P : Type*} [Fintype P] [DecidableEq P]
    (qs : QuorumSystem P) :
    canonicalQuorum (canonicalFailProne qs) = qs := by
  ext Q
  simp only [mem_canonicalQuorum_iff, mem_canonicalFailProne_iff]
  have hinv : Finset.univ \ (Finset.univ \ Q) = Q := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  rw [hinv]

/-- Inclusion-minimal quorums of a quorum system `qs`: retains those `Q ∈ qs.quorums` containing
no strict subset in `qs.quorums`. -/
def minimizeQuorums {P : Type*} [DecidableEq P] (qs : QuorumSystem P) : QuorumSystem P :=
  ⟨qs.quorums.filter fun Q => ∀ Q' ∈ qs.quorums, Q' ⊆ Q → Q' = Q⟩

/-- Membership characterization for `minimizeQuorums`. -/
theorem mem_minimizeQuorums_iff {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {Q : Finset P} :
    Q ∈ (minimizeQuorums qs).quorums ↔
      Q ∈ qs.quorums ∧ ∀ Q' ∈ qs.quorums, Q' ⊆ Q → Q' = Q := by
  simp only [minimizeQuorums, Finset.mem_filter]

/-- `minimizeQuorums qs` is a subcollection of `qs`. -/
theorem minimizeQuorums_subset {P : Type*} [DecidableEq P] (qs : QuorumSystem P) :
    (minimizeQuorums qs).quorums ⊆ qs.quorums :=
  Finset.filter_subset _ _

/-- `minimizeQuorums qs` always forms an antichain under inclusion. -/
theorem isAntichain_minimizeQuorums {P : Type*} [DecidableEq P] (qs : QuorumSystem P) :
    IsAntichain (· ⊆ ·) ((minimizeQuorums qs).quorums : Set (Finset P)) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hne hsub
  rw [Finset.mem_coe, mem_minimizeQuorums_iff] at hQ₁ hQ₂
  exact hne (hQ₂.2 Q₁ hQ₁.1 hsub)

/-- Every quorum in `qs` contains an inclusion-minimal quorum in `minimizeQuorums qs`. -/
theorem exists_minimizeQuorums_subset {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {Q : Finset P} (hQ : Q ∈ qs.quorums) :
    ∃ Q' ∈ (minimizeQuorums qs).quorums, Q' ⊆ Q := by
  let sub := qs.quorums.filter (· ⊆ Q)
  have hne : sub.Nonempty := ⟨Q, Finset.mem_filter.mpr ⟨hQ, Finset.Subset.refl Q⟩⟩
  obtain ⟨Q', hQ'sub, hmin⟩ := Finset.exists_min_image sub Finset.card hne
  obtain ⟨hQ'mem, hQ'le⟩ := Finset.mem_filter.mp hQ'sub
  refine ⟨Q', mem_minimizeQuorums_iff.mpr ⟨hQ'mem, fun R hR hRQ' => ?_⟩, hQ'le⟩
  have hRsub : R ∈ sub := Finset.mem_filter.mpr ⟨hR, hRQ'.trans hQ'le⟩
  exact Finset.eq_of_subset_of_card_le hRQ' (hmin R hRsub)

/-! ### Definition 2.1 (`def:quorum`) and Definition 2.2 ($Q^3$-condition) -/

/-- Quorum consistency for a fail-prone system `ℱ` (Definition 2.1, `main.tex:355-359`):
the intersection of any two quorums is not contained in any fail-prone set. -/
def IsConsistentFor {P : Type*} [DecidableEq P]
    (qs : QuorumSystem P) (ℱ : Set (Finset P)) : Prop :=
  ∀ Q₁ ∈ qs.quorums, ∀ Q₂ ∈ qs.quorums, ∀ F ∈ ℱ, ¬ (Q₁ ∩ Q₂ ⊆ F)

/-- Characterization of quorum consistency. -/
theorem isConsistentFor_iff {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {ℱ : Set (Finset P)} :
    IsConsistentFor qs ℱ ↔
      ∀ Q₁ ∈ qs.quorums, ∀ Q₂ ∈ qs.quorums, ∀ F ∈ ℱ, ¬ (Q₁ ∩ Q₂ ⊆ F) :=
  Iff.rfl

/-- A symmetric Byzantine quorum system for `ℱ` satisfying Consistency and Availability
(Definition 2.1, `main.tex:349-365`, reusing `QuorumSystem.IsAvailableFor`). -/
structure IsSymmetricBQS {P : Type*} [DecidableEq P]
    (qs : QuorumSystem P) (ℱ : Set (Finset P)) : Prop where
  /-- Consistency: the intersection of any two quorums is not contained in any `F ∈ ℱ`. -/
  consistent : IsConsistentFor qs ℱ
  /-- Availability: every `F ∈ ℱ` is disjoint from at least one quorum. -/
  available : qs.IsAvailableFor ℱ

/-- A symmetric Byzantine quorum system for `ℱ` additionally satisfying the antichain
("no set is contained in another") clause of Definition 2.1 (`main.tex:351`). -/
structure IsMinimalSymmetricBQS {P : Type*} [DecidableEq P]
    (qs : QuorumSystem P) (ℱ : Set (Finset P)) : Prop extends IsSymmetricBQS qs ℱ where
  /-- Antichain minimality: no quorum is strictly contained in another. -/
  antichain : IsAntichain (· ⊆ ·) (qs.quorums : Set (Finset P))

/-- Consistency is preserved under passing to a subcollection of quorums. -/
theorem IsConsistentFor.mono_quorums {P : Type*} [DecidableEq P]
    {qs₁ qs₂ : QuorumSystem P} {ℱ : Set (Finset P)}
    (hsub : qs₁.quorums ⊆ qs₂.quorums) (hcons : IsConsistentFor qs₂ ℱ) :
    IsConsistentFor qs₁ ℱ :=
  fun Q₁ hQ₁ Q₂ hQ₂ F hF => hcons Q₁ (hsub hQ₁) Q₂ (hsub hQ₂) F hF

/-- Consistency is antitone in the fail-prone family. -/
theorem IsConsistentFor.anti_faults {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {ℱ₁ ℱ₂ : Set (Finset P)}
    (hsub : ℱ₁ ⊆ ℱ₂) (hcons : IsConsistentFor qs ℱ₂) :
    IsConsistentFor qs ℱ₁ :=
  fun Q₁ hQ₁ Q₂ hQ₂ F hF => hcons Q₁ hQ₁ Q₂ hQ₂ F (hsub hF)

/-- Availability is antitone in the fail-prone family. -/
theorem isAvailableFor_anti_faults {P : Type*}
    {qs : QuorumSystem P} {ℱ₁ ℱ₂ : Set (Finset P)}
    (hsub : ℱ₁ ⊆ ℱ₂) (havail : qs.IsAvailableFor ℱ₂) :
    qs.IsAvailableFor ℱ₁ :=
  fun F hF => havail F (hsub hF)

/-- `IsSymmetricBQS` is antitone in the fail-prone family. -/
theorem IsSymmetricBQS.anti_faults {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {ℱ₁ ℱ₂ : Set (Finset P)}
    (hsub : ℱ₁ ⊆ ℱ₂) (hbqs : IsSymmetricBQS qs ℱ₂) :
    IsSymmetricBQS qs ℱ₁ where
  consistent := hbqs.consistent.anti_faults hsub
  available := isAvailableFor_anti_faults hsub hbqs.available

/-- Minimizing a symmetric BQS preserves Consistency and Availability while enforcing the
antichain clause of Definition 2.1. -/
theorem IsSymmetricBQS.toMinimal {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {ℱ : Set (Finset P)} (hbqs : IsSymmetricBQS qs ℱ) :
    IsMinimalSymmetricBQS (minimizeQuorums qs) ℱ where
  consistent := hbqs.consistent.mono_quorums (minimizeQuorums_subset qs)
  available F hF := by
    obtain ⟨Q, hQ, hdisj⟩ := hbqs.available F hF
    obtain ⟨Q', hQ', hQ'Q⟩ := exists_minimizeQuorums_subset hQ
    exact ⟨Q', hQ', Finset.disjoint_of_subset_left hQ'Q hdisj⟩
  antichain := isAntichain_minimizeQuorums qs

/-- Consistency and Availability for `ℱ` automatically extend to the downward closure `ℱ*`. -/
theorem IsSymmetricBQS.downwardClosure {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {ℱ : Finset (Finset P)}
    (hbqs : IsSymmetricBQS qs (ℱ : Set (Finset P))) :
    IsSymmetricBQS qs (downwardClosure ℱ : Set (Finset P)) where
  consistent Q₁ hQ₁ Q₂ hQ₂ F' hF' hsub := by
    obtain ⟨F, hF, hF'F⟩ := mem_downwardClosure_iff.mp (Finset.mem_coe.mp hF')
    exact hbqs.consistent Q₁ hQ₁ Q₂ hQ₂ F hF (hsub.trans hF'F)
  available F' hF' := by
    obtain ⟨F, hF, hF'F⟩ := mem_downwardClosure_iff.mp (Finset.mem_coe.mp hF')
    obtain ⟨Q, hQ, hdisj⟩ := hbqs.available F hF
    exact ⟨Q, hQ, Finset.disjoint_of_subset_right hF'F hdisj⟩

/-- Bridge to upstream `Cslib.Distributed.ByzantineQuorum`: a `b`-threshold dissemination quorum
system is precisely a symmetric Byzantine quorum system for `thresholdAdversary P b`. -/
theorem isThresholdDisseminationQuorumSystem_iff_isSymmetricBQS {P : Type*} [DecidableEq P]
    {qs : QuorumSystem P} {b : ℕ} :
    qs.IsThresholdDisseminationQuorumSystem b ↔
      IsSymmetricBQS qs (thresholdAdversary P b) := by
  constructor
  · rintro ⟨havail, hcons⟩
    refine ⟨fun Q₁ hQ₁ Q₂ hQ₂ F hF hsub => ?_, havail⟩
    obtain ⟨x, hx⟩ := hcons Q₁ hQ₁ Q₂ hQ₂ F (mem_thresholdAdversary_iff.mp hF)
    rw [Finset.mem_sdiff] at hx
    exact hx.2 (hsub hx.1)
  · rintro ⟨hcons, havail⟩
    refine ⟨havail, fun Q₁ hQ₁ Q₂ hQ₂ F hF => ?_⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hcons Q₁ hQ₁ Q₂ hQ₂ F (mem_thresholdAdversary_iff.mpr hF) hemp

/-- The $Q^3$-condition on a fail-prone system `ℱ` (Definition 2.2, `main.tex:369-375`):
no three fail-prone sets cover the process universe $\mathcal{P}$. -/
def SatisfiesQ3 {P : Type*} [Fintype P] [DecidableEq P] (ℱ : Set (Finset P)) : Prop :=
  ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∀ F₃ ∈ ℱ, ¬ (Finset.univ ⊆ F₁ ∪ F₂ ∪ F₃)

/-- Characterization of the $Q^3$-condition. -/
theorem satisfiesQ3_iff {P : Type*} [Fintype P] [DecidableEq P] {ℱ : Set (Finset P)} :
    SatisfiesQ3 ℱ ↔ ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∀ F₃ ∈ ℱ, ¬ (Finset.univ ⊆ F₁ ∪ F₂ ∪ F₃) :=
  Iff.rfl

/-- `SatisfiesQ3` is antitone in the fail-prone family. -/
theorem SatisfiesQ3.anti {P : Type*} [Fintype P] [DecidableEq P]
    {ℱ₁ ℱ₂ : Set (Finset P)} (hsub : ℱ₁ ⊆ ℱ₂) (hq3 : SatisfiesQ3 ℱ₂) :
    SatisfiesQ3 ℱ₁ :=
  fun F₁ h₁ F₂ h₂ F₃ h₃ => hq3 F₁ (hsub h₁) F₂ (hsub h₂) F₃ (hsub h₃)

/-- A family satisfies $Q^3$ if and only if its downward closure satisfies $Q^3$. -/
theorem satisfiesQ3_downwardClosure_iff {P : Type*} [Fintype P] [DecidableEq P]
    {ℱ : Finset (Finset P)} :
    SatisfiesQ3 (downwardClosure ℱ : Set (Finset P)) ↔ SatisfiesQ3 (ℱ : Set (Finset P)) := by
  constructor
  · exact fun h => h.anti (Finset.coe_subset.mpr (subset_downwardClosure ℱ))
  · intro h F₁' h₁' F₂' h₂' F₃' h₃' hcov
    obtain ⟨F₁, h₁, hsub₁⟩ := mem_downwardClosure_iff.mp (Finset.mem_coe.mp h₁')
    obtain ⟨F₂, h₂, hsub₂⟩ := mem_downwardClosure_iff.mp (Finset.mem_coe.mp h₂')
    obtain ⟨F₃, h₃, hsub₃⟩ := mem_downwardClosure_iff.mp (Finset.mem_coe.mp h₃')
    have hcov' : Finset.univ ⊆ F₁ ∪ F₂ ∪ F₃ :=
      hcov.trans (Finset.union_subset_union (Finset.union_subset_union hsub₁ hsub₂) hsub₃)
    exact h F₁ h₁ F₂ h₂ F₃ h₃ hcov'

/-! ### Lemma 2.1 (`lem:canon`): Byzantine quorum system existence -/

/-- Necessity of $Q^3(\mathcal{F})$: if any symmetric Byzantine quorum system exists for `ℱ`,
then `ℱ` satisfies the $Q^3$-condition (Lemma 2.1, `main.tex:380-385`). -/
theorem satisfiesQ3_of_isSymmetricBQS {P : Type*} [Fintype P] [DecidableEq P]
    {qs : QuorumSystem P} {ℱ : Set (Finset P)} (hbqs : IsSymmetricBQS qs ℱ) :
    SatisfiesQ3 ℱ := by
  intro F₁ hF₁ F₂ hF₂ F₃ hF₃ hcov
  obtain ⟨Q₁, hQ₁, hdisj₁⟩ := hbqs.available F₁ hF₁
  obtain ⟨Q₂, hQ₂, hdisj₂⟩ := hbqs.available F₂ hF₂
  apply hbqs.consistent Q₁ hQ₁ Q₂ hQ₂ F₃ hF₃
  intro p hp
  have hmem := hcov (Finset.mem_univ p)
  simp only [Finset.mem_union] at hmem
  have hp₁ : p ∉ F₁ := Finset.disjoint_left.mp hdisj₁ (Finset.mem_inter.mp hp).1
  have hp₂ : p ∉ F₂ := Finset.disjoint_left.mp hdisj₂ (Finset.mem_inter.mp hp).2
  rcases hmem with (h₁ | h₂) | h₃
  · exact absurd h₁ hp₁
  · exact absurd h₂ hp₂
  · exact h₃

/-- Sufficiency via the canonical quorum system (Lemma 2.1, `main.tex:384`): if $Q^3(\mathcal{F})$
holds, then $\overline{\mathcal{F}}$ satisfies Consistency and Availability for `ℱ`. -/
theorem isSymmetricBQS_canonicalQuorum_of_satisfiesQ3 {P : Type*} [Fintype P] [DecidableEq P]
    {ℱ : Finset (Finset P)} (hq3 : SatisfiesQ3 (ℱ : Set (Finset P))) :
    IsSymmetricBQS (canonicalQuorum ℱ) (ℱ : Set (Finset P)) where
  consistent Q₁ hQ₁ Q₂ hQ₂ F₃ hF₃ hsub := by
    have hF₁ : Finset.univ \ Q₁ ∈ ℱ := mem_canonicalQuorum_iff.mp hQ₁
    have hF₂ : Finset.univ \ Q₂ ∈ ℱ := mem_canonicalQuorum_iff.mp hQ₂
    apply hq3 (Finset.univ \ Q₁) hF₁ (Finset.univ \ Q₂) hF₂ F₃ hF₃
    intro p _
    by_cases hp₁ : p ∈ Q₁
    · by_cases hp₂ : p ∈ Q₂
      · exact Finset.mem_union_right _ (hsub (Finset.mem_inter.mpr ⟨hp₁, hp₂⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp₂⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp₁⟩))
  available F hF := ⟨Finset.univ \ F, sdiff_mem_bijectiveComplement hF, Finset.sdiff_disjoint⟩

/-- When `ℱ` is an antichain (the standard maximal fail-prone set convention) and satisfies
$Q^3(\mathcal{F})$, the canonical quorum system $\overline{\mathcal{F}}$ also satisfies the
antichain clause of Definition 2.1 (`main.tex:384`). -/
theorem isMinimalSymmetricBQS_canonicalQuorum_of_satisfiesQ3 {P : Type*} [Fintype P]
    [DecidableEq P] {ℱ : Finset (Finset P)}
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset P)))
    (hq3 : SatisfiesQ3 (ℱ : Set (Finset P))) :
    IsMinimalSymmetricBQS (canonicalQuorum ℱ) (ℱ : Set (Finset P)) where
  toIsSymmetricBQS := isSymmetricBQS_canonicalQuorum_of_satisfiesQ3 hq3
  antichain := isAntichain_bijectiveComplement_iff.mpr hanti

/-- For any fail-prone system `ℱ`, a symmetric Byzantine quorum system (Consistency + Availability)
exists if and only if $Q^3(\mathcal{F})$ holds (Lemma 2.1, `main.tex:380-385`). -/
theorem exists_isSymmetricBQS_iff_satisfiesQ3 {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (Finset P)) :
    (∃ qs : QuorumSystem P, IsSymmetricBQS qs (ℱ : Set (Finset P))) ↔
      SatisfiesQ3 (ℱ : Set (Finset P)) :=
  ⟨fun ⟨_, h⟩ => satisfiesQ3_of_isSymmetricBQS h,
    fun h => ⟨canonicalQuorum ℱ, isSymmetricBQS_canonicalQuorum_of_satisfiesQ3 h⟩⟩

/-- For any fail-prone system `ℱ`, an antichain symmetric Byzantine quorum system (all clauses of
Definition 2.1) exists if and only if $Q^3(\mathcal{F})$ holds (Lemma 2.1, `main.tex:380-385`). -/
theorem exists_isMinimalSymmetricBQS_iff_satisfiesQ3 {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (Finset P)) :
    (∃ qs : QuorumSystem P, IsMinimalSymmetricBQS qs (ℱ : Set (Finset P))) ↔
      SatisfiesQ3 (ℱ : Set (Finset P)) :=
  ⟨fun ⟨_, h⟩ => satisfiesQ3_of_isSymmetricBQS h.toIsSymmetricBQS,
    fun h => ⟨minimizeQuorums (canonicalQuorum ℱ),
      (isSymmetricBQS_canonicalQuorum_of_satisfiesQ3 h).toMinimal⟩⟩

/-- Witness showing that if a fail-prone system `ℱ` is not an antichain, `SatisfiesQ3 ℱ` still
holds while `canonicalQuorum ℱ` fails the antichain clause of Definition 2.1 (so minimizing
`canonicalQuorum ℱ` or assuming `ℱ` is an antichain is required for the strict antichain
clause). -/
theorem canonicalQuorum_not_isAntichain_of_non_antichain :
    let ℱ : Finset (Finset (Fin 4)) := {{0}, {0, 1}}
    SatisfiesQ3 (ℱ : Set (Finset (Fin 4))) ∧
      ¬ IsAntichain (· ⊆ ·) ((canonicalQuorum ℱ).quorums : Set (Finset (Fin 4))) := by
  intro ℱ
  constructor
  · intro F₁ h₁ F₂ h₂ F₃ h₃ hcov
    have h2 : (2 : Fin 4) ∈ F₁ ∪ F₂ ∪ F₃ := hcov (Finset.mem_univ 2)
    have hno : ∀ F ∈ ℱ, (2 : Fin 4) ∉ F := by decide
    simp only [Finset.mem_union] at h2
    rcases h2 with (h | h) | h
    · exact hno F₁ h₁ h
    · exact hno F₂ h₂ h
    · exact hno F₃ h₃ h
  · intro hanti
    have h1 : ({2, 3} : Finset (Fin 4)) ∈ (canonicalQuorum ℱ).quorums := by
      rw [mem_canonicalQuorum_iff]
      decide
    have h2 : ({1, 2, 3} : Finset (Fin 4)) ∈ (canonicalQuorum ℱ).quorums := by
      rw [mem_canonicalQuorum_iff]
      decide
    exact hanti h1 h2 (by decide) (by decide)

end Papers.arxiv_2607_04887
