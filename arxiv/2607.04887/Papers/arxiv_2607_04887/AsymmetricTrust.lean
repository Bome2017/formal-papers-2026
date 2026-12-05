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

public import Papers.arxiv_2607_04887.SymmetricQuorum
public import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Powerset

/-!
# Asymmetric Byzantine Quorum Systems, the $B^3$-Condition, and Process Depth

This module formalizes Section 3 (`sec:asymmetric`) of Ignacio Amores-Sesar, Christian Cachin,
Simon Holmgaard Kamp, and Juan Villacis, *Symmetry all the way down* (`arXiv:2607.04887`).

## Main definitions

* `Papers.arxiv_2607_04887.AsymmetricFailProne` and `AsymmetricQuorum`: process-indexed
  fail-prone and quorum systems $\mathbb{F}$ and $\mathbb{Q}$.
* `Papers.arxiv_2607_04887.canonicalAsymmetricQuorum` / `canonicalAsymmetricFailProne`:
  canonical dual constructions between $\mathbb{F}$ and $\mathbb{Q}$.
* `Papers.arxiv_2607_04887.IsAsymmetricBQS`, `IsMinimalAsymmetricBQS`:
  Definition 3.1 (`def:abqs`).
* `Papers.arxiv_2607_04887.IsKernel`, `kernels`: kernels $\mathcal{K}_i$ (`main.tex:412`).
* `Papers.arxiv_2607_04887.SatisfiesB3`, `SatisfiesB3Quorum`:
  Definition 3.2 (`def:b3`) and the canonical quorum convention (`main.tex:427`).
* `Papers.arxiv_2607_04887.Foresees`: foreseeing a fault set (`main.tex:429`).
* `Papers.arxiv_2607_04887.HasDepth`, `HasInfiniteDepth`, `maxDepth`:
  Definition 3.3 (`def:depth`) and maximal process depth (`main.tex:447`).

## Main results

* `Papers.arxiv_2607_04887.exists_isAsymmetricBQS_iff_satisfiesB3` and
  `Papers.arxiv_2607_04887.exists_isMinimalAsymmetricBQS_iff_satisfiesB3`:
  existence of an asymmetric Byzantine quorum system iff $B^3(\mathbb{F})$ (`main.tex:414, 427`).
* `Papers.arxiv_2607_04887.hasDepth_one_iff_foresees_canonical`: equivalence between depth $\ge 1$
  and foreseeing $F$ for canonical quorum systems.
* `Papers.arxiv_2607_04887.symmetric_hasDepth_dichotomy`: in symmetric quorum systems, every
  correct process has either infinite depth or maximal depth $0$ (`main.tex:447`).
-/

public section

namespace Papers.arxiv_2607_04887

open Cslib.Distributed.ByzantineQuorum

/-! ### Asymmetric fail-prone and quorum systems -/

/-- An asymmetric fail-prone system $\mathbb{F} = [\mathcal{F}_1, \dots, \mathcal{F}_n]$ assigns a
fail-prone system to each process (`main.tex:394`). -/
abbrev AsymmetricFailProne (P : Type*) := P → Finset (Finset P)

/-- An asymmetric quorum system $\mathbb{Q} = [\mathcal{Q}_1, \dots, \mathcal{Q}_n]$ assigns a
local quorum system to each process (`main.tex:397`). -/
abbrev AsymmetricQuorum (P : Type*) := P → QuorumSystem P

/-- Canonical asymmetric quorum system $\overline{\mathbb{F}}$ obtained by taking the bijective
complement pointwise (`main.tex:427`). -/
def canonicalAsymmetricQuorum {P : Type*} [Fintype P] [DecidableEq P]
    (𝔽 : AsymmetricFailProne P) : AsymmetricQuorum P :=
  fun i => canonicalQuorum (𝔽 i)

/-- Canonical asymmetric fail-prone system $\overline{\mathbb{Q}}$ associated to `ℚ`
(`main.tex:427`). -/
def canonicalAsymmetricFailProne {P : Type*} [Fintype P] [DecidableEq P]
    (ℚ : AsymmetricQuorum P) : AsymmetricFailProne P :=
  fun i => canonicalFailProne (ℚ i)

/-- Membership in the `i`-th local quorum system of `canonicalAsymmetricQuorum 𝔽`. -/
theorem mem_canonicalAsymmetricQuorum_iff {P : Type*} [Fintype P] [DecidableEq P]
    {𝔽 : AsymmetricFailProne P} {i : P} {Q : Finset P} :
    Q ∈ (canonicalAsymmetricQuorum 𝔽 i).quorums ↔ Finset.univ \ Q ∈ 𝔽 i :=
  mem_canonicalQuorum_iff

/-- Membership in the `i`-th local fail-prone system of `canonicalAsymmetricFailProne ℚ`. -/
theorem mem_canonicalAsymmetricFailProne_iff {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {i : P} {F : Finset P} :
    F ∈ canonicalAsymmetricFailProne ℚ i ↔ Finset.univ \ F ∈ (ℚ i).quorums :=
  mem_canonicalFailProne_iff

/-- Complementing a local quorum yields a fail-prone set in `canonicalAsymmetricFailProne ℚ`. -/
theorem sdiff_mem_canonicalAsymmetricFailProne {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {i : P} {Q : Finset P} (hQ : Q ∈ (ℚ i).quorums) :
    Finset.univ \ Q ∈ canonicalAsymmetricFailProne ℚ i :=
  sdiff_mem_canonicalFailProne hQ

/-- `canonicalAsymmetricFailProne` is a left inverse to `canonicalAsymmetricQuorum`. -/
@[simp]
theorem canonicalAsymmetricFailProne_canonicalAsymmetricQuorum {P : Type*} [Fintype P]
    [DecidableEq P] (𝔽 : AsymmetricFailProne P) :
    canonicalAsymmetricFailProne (canonicalAsymmetricQuorum 𝔽) = 𝔽 := by
  funext i
  exact canonicalFailProne_canonicalQuorum (𝔽 i)

/-- `canonicalAsymmetricQuorum` is a left inverse to `canonicalAsymmetricFailProne`. -/
@[simp]
theorem canonicalAsymmetricQuorum_canonicalAsymmetricFailProne {P : Type*} [Fintype P]
    [DecidableEq P] (ℚ : AsymmetricQuorum P) :
    canonicalAsymmetricQuorum (canonicalAsymmetricFailProne ℚ) = ℚ := by
  funext i
  exact canonicalQuorum_canonicalFailProne (ℚ i)

/-! ### Definition 3.1 (`def:abqs`), kernels, and Definition 3.2 (`def:b3`) -/

/-- Asymmetric quorum consistency (Definition 3.1, `main.tex:400-403`). -/
def IsAsymmetricConsistentFor {P : Type*} [DecidableEq P]
    (ℚ : AsymmetricQuorum P) (𝔽 : AsymmetricFailProne P) : Prop :=
  ∀ i j : P, ∀ Qᵢ ∈ (ℚ i).quorums, ∀ Qⱼ ∈ (ℚ j).quorums,
    ∀ Fᵢⱼ ∈ downwardClosure (𝔽 i) ∩ downwardClosure (𝔽 j), ¬ (Qᵢ ∩ Qⱼ ⊆ Fᵢⱼ)

/-- Characterization of asymmetric quorum consistency. -/
theorem isAsymmetricConsistentFor_iff {P : Type*} [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {𝔽 : AsymmetricFailProne P} :
    IsAsymmetricConsistentFor ℚ 𝔽 ↔
      ∀ i j : P, ∀ Qᵢ ∈ (ℚ i).quorums, ∀ Qⱼ ∈ (ℚ j).quorums,
        ∀ Fᵢⱼ ∈ downwardClosure (𝔽 i) ∩ downwardClosure (𝔽 j), ¬ (Qᵢ ∩ Qⱼ ⊆ Fᵢⱼ) :=
  Iff.rfl

/-- Asymmetric quorum availability (Definition 3.1, `main.tex:405-408`). -/
def IsAsymmetricAvailableFor {P : Type*}
    (ℚ : AsymmetricQuorum P) (𝔽 : AsymmetricFailProne P) : Prop :=
  ∀ i : P, (ℚ i).IsAvailableFor (𝔽 i : Set (Finset P))

/-- Characterization of asymmetric quorum availability. -/
theorem isAsymmetricAvailableFor_iff {P : Type*}
    {ℚ : AsymmetricQuorum P} {𝔽 : AsymmetricFailProne P} :
    IsAsymmetricAvailableFor ℚ 𝔽 ↔ ∀ i : P, (ℚ i).IsAvailableFor (𝔽 i : Set (Finset P)) :=
  Iff.rfl

/-- An asymmetric Byzantine quorum system $\mathbb{Q}$ for $\mathbb{F}$
(Definition 3.1, `main.tex:395-410`). -/
structure IsAsymmetricBQS {P : Type*} [DecidableEq P]
    (ℚ : AsymmetricQuorum P) (𝔽 : AsymmetricFailProne P) : Prop where
  /-- Consistency across all pairs of processes and common tolerated fault sets. -/
  consistent : IsAsymmetricConsistentFor ℚ 𝔽
  /-- Availability for every process's local fail-prone sets. -/
  available : IsAsymmetricAvailableFor ℚ 𝔽

/-- An asymmetric Byzantine quorum system whose local quorum systems are antichains
(combining Definitions 2.1 and 3.1). -/
structure IsMinimalAsymmetricBQS {P : Type*} [DecidableEq P]
    (ℚ : AsymmetricQuorum P) (𝔽 : AsymmetricFailProne P) : Prop extends IsAsymmetricBQS ℚ 𝔽 where
  /-- Each process's local quorum system forms an antichain under inclusion. -/
  antichain : ∀ i : P, IsAntichain (· ⊆ ·) ((ℚ i).quorums : Set (Finset P))

/-- Every local quorum system $\mathcal{Q}_i$ of an asymmetric BQS is a symmetric BQS for
$\mathcal{F}_i$ (`main.tex:397`). -/
theorem IsAsymmetricBQS.local_isSymmetricBQS {P : Type*} [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {𝔽 : AsymmetricFailProne P}
    (hbqs : IsAsymmetricBQS ℚ 𝔽) (i : P) :
    IsSymmetricBQS (ℚ i) (𝔽 i : Set (Finset P)) where
  consistent := isConsistentFor_iff.mpr fun Q₁ hQ₁ Q₂ hQ₂ F hF =>
    hbqs.consistent i i Q₁ hQ₁ Q₂ hQ₂ F
      (Finset.mem_inter.mpr ⟨subset_downwardClosure (𝔽 i) hF, subset_downwardClosure (𝔽 i) hF⟩)
  available := hbqs.available i

/-- Pointwise minimization turns any asymmetric BQS into an antichain asymmetric BQS. -/
theorem IsAsymmetricBQS.toMinimal {P : Type*} [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {𝔽 : AsymmetricFailProne P} (hbqs : IsAsymmetricBQS ℚ 𝔽) :
    IsMinimalAsymmetricBQS (fun i => minimizeQuorums (ℚ i)) 𝔽 where
  consistent i j Qᵢ hQᵢ Qⱼ hQⱼ Fᵢⱼ hFᵢⱼ :=
    hbqs.consistent i j Qᵢ (minimizeQuorums_subset (ℚ i) hQᵢ)
      Qⱼ (minimizeQuorums_subset (ℚ j) hQⱼ) Fᵢⱼ hFᵢⱼ
  available i F hF := by
    obtain ⟨Q, hQ, hdisj⟩ := hbqs.available i F hF
    obtain ⟨Q', hQ', hQ'Q⟩ := exists_minimizeQuorums_subset hQ
    exact ⟨Q', hQ', Finset.disjoint_of_subset_left hQ'Q hdisj⟩
  antichain i := isAntichain_minimizeQuorums (ℚ i)

/-- A kernel for a quorum system `qs` is a set of processes intersecting every quorum in `qs`
(`main.tex:412`). -/
def IsKernel {P : Type*} [DecidableEq P] (qs : QuorumSystem P) (K : Finset P) : Prop :=
  ∀ Q ∈ qs.quorums, (K ∩ Q).Nonempty

/-- Characterization of `IsKernel`. -/
theorem isKernel_iff {P : Type*} [DecidableEq P] {qs : QuorumSystem P} {K : Finset P} :
    IsKernel qs K ↔ ∀ Q ∈ qs.quorums, (K ∩ Q).Nonempty :=
  Iff.rfl

/-- Any superset of a kernel is a kernel. -/
theorem IsKernel.mono {P : Type*} [DecidableEq P] {qs : QuorumSystem P} {K₁ K₂ : Finset P}
    (hsub : K₁ ⊆ K₂) (hK : IsKernel qs K₁) : IsKernel qs K₂ := fun Q hQ =>
  (hK Q hQ).mono (Finset.inter_subset_inter hsub Finset.Subset.rfl)

/-- The collection $\mathcal{K}_i$ of all kernels of a quorum system `qs` (`main.tex:412`). -/
def kernels {P : Type*} [Fintype P] [DecidableEq P] (qs : QuorumSystem P) : Finset (Finset P) :=
  Finset.univ.powerset.filter fun K => ∀ Q ∈ qs.quorums, (K ∩ Q).Nonempty

/-- Membership characterization for `kernels`. -/
theorem mem_kernels_iff {P : Type*} [Fintype P] [DecidableEq P]
    {qs : QuorumSystem P} {K : Finset P} :
    K ∈ kernels qs ↔ IsKernel qs K := by
  simp only [kernels, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    IsKernel]

/-- The $B^3$-condition on an asymmetric fail-prone system $\mathbb{F}$
(Definition 3.2, `main.tex:415-425`). -/
def SatisfiesB3 {P : Type*} [Fintype P] [DecidableEq P] (𝔽 : AsymmetricFailProne P) : Prop :=
  ∀ i j : P, ∀ Fᵢ ∈ 𝔽 i, ∀ Fⱼ ∈ 𝔽 j,
    ∀ Fᵢⱼ ∈ downwardClosure (𝔽 i) ∩ downwardClosure (𝔽 j), ¬ (Finset.univ ⊆ Fᵢ ∪ Fⱼ ∪ Fᵢⱼ)

/-- Characterization of `SatisfiesB3`. -/
theorem satisfiesB3_iff {P : Type*} [Fintype P] [DecidableEq P] {𝔽 : AsymmetricFailProne P} :
    SatisfiesB3 𝔽 ↔
      ∀ i j : P, ∀ Fᵢ ∈ 𝔽 i, ∀ Fⱼ ∈ 𝔽 j,
        ∀ Fᵢⱼ ∈ downwardClosure (𝔽 i) ∩ downwardClosure (𝔽 j), ¬ (Finset.univ ⊆ Fᵢ ∪ Fⱼ ∪ Fᵢⱼ) :=
  Iff.rfl

/-- An asymmetric quorum system $\mathbb{Q}$ satisfies the $B^3$ property when its associated
canonical fail-prone system $\overline{\mathbb{Q}}$ satisfies $B^3$ (`main.tex:427`). -/
def SatisfiesB3Quorum {P : Type*} [Fintype P] [DecidableEq P] (ℚ : AsymmetricQuorum P) : Prop :=
  SatisfiesB3 (canonicalAsymmetricFailProne ℚ)

/-- Characterization of `SatisfiesB3Quorum`. -/
theorem satisfiesB3Quorum_iff {P : Type*} [Fintype P] [DecidableEq P] {ℚ : AsymmetricQuorum P} :
    SatisfiesB3Quorum ℚ ↔ SatisfiesB3 (canonicalAsymmetricFailProne ℚ) :=
  Iff.rfl

/-- Necessity of $B^3(\mathbb{F})$: any asymmetric Byzantine quorum system for $\mathbb{F}$ forces
$B^3(\mathbb{F})$ (`main.tex:414`). -/
theorem satisfiesB3_of_isAsymmetricBQS {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {𝔽 : AsymmetricFailProne P} (hbqs : IsAsymmetricBQS ℚ 𝔽) :
    SatisfiesB3 𝔽 := by
  intro i j Fᵢ hFᵢ Fⱼ hFⱼ Fᵢⱼ hFᵢⱼ hcov
  obtain ⟨Qᵢ, hQᵢ, hdisjᵢ⟩ := hbqs.available i Fᵢ hFᵢ
  obtain ⟨Qⱼ, hQⱼ, hdisjⱼ⟩ := hbqs.available j Fⱼ hFⱼ
  apply hbqs.consistent i j Qᵢ hQᵢ Qⱼ hQⱼ Fᵢⱼ hFᵢⱼ
  intro p hp
  have hmem := hcov (Finset.mem_univ p)
  simp only [Finset.mem_union] at hmem
  have hpᵢ : p ∉ Fᵢ := Finset.disjoint_left.mp hdisjᵢ (Finset.mem_inter.mp hp).1
  have hpⱼ : p ∉ Fⱼ := Finset.disjoint_left.mp hdisjⱼ (Finset.mem_inter.mp hp).2
  rcases hmem with (h₁ | h₂) | h₃
  · exact absurd h₁ hpᵢ
  · exact absurd h₂ hpⱼ
  · exact h₃

/-- Sufficiency via the canonical asymmetric quorum system (`main.tex:427`): if $B^3(\mathbb{F})$
holds, then $\overline{\mathbb{F}}$ is an asymmetric Byzantine quorum system for $\mathbb{F}$. -/
theorem isAsymmetricBQS_canonicalAsymmetricQuorum_of_satisfiesB3 {P : Type*} [Fintype P]
    [DecidableEq P] {𝔽 : AsymmetricFailProne P} (hb3 : SatisfiesB3 𝔽) :
    IsAsymmetricBQS (canonicalAsymmetricQuorum 𝔽) 𝔽 where
  consistent i j Qᵢ hQᵢ Qⱼ hQⱼ Fᵢⱼ hFᵢⱼ hsub := by
    have hFᵢ : Finset.univ \ Qᵢ ∈ 𝔽 i := mem_canonicalAsymmetricQuorum_iff.mp hQᵢ
    have hFⱼ : Finset.univ \ Qⱼ ∈ 𝔽 j := mem_canonicalAsymmetricQuorum_iff.mp hQⱼ
    apply hb3 i j (Finset.univ \ Qᵢ) hFᵢ (Finset.univ \ Qⱼ) hFⱼ Fᵢⱼ hFᵢⱼ
    intro p _
    by_cases hpᵢ : p ∈ Qᵢ
    · by_cases hpⱼ : p ∈ Qⱼ
      · exact Finset.mem_union_right _ (hsub (Finset.mem_inter.mpr ⟨hpᵢ, hpⱼ⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpⱼ⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpᵢ⟩))
  available i F hF :=
    ⟨Finset.univ \ F, sdiff_mem_canonicalQuorum hF, Finset.sdiff_disjoint⟩

/-- Existence of an asymmetric Byzantine quorum system for $\mathbb{F}$ is equivalent to
$B^3(\mathbb{F})$ (`main.tex:414`). -/
theorem exists_isAsymmetricBQS_iff_satisfiesB3 {P : Type*} [Fintype P] [DecidableEq P]
    (𝔽 : AsymmetricFailProne P) :
    (∃ ℚ : AsymmetricQuorum P, IsAsymmetricBQS ℚ 𝔽) ↔ SatisfiesB3 𝔽 :=
  ⟨fun ⟨_, h⟩ => satisfiesB3_of_isAsymmetricBQS h,
    fun h => ⟨canonicalAsymmetricQuorum 𝔽,
      isAsymmetricBQS_canonicalAsymmetricQuorum_of_satisfiesB3 h⟩⟩

/-- Existence of an antichain asymmetric Byzantine quorum system for $\mathbb{F}$ is equivalent to
$B^3(\mathbb{F})$ (`main.tex:414`). -/
theorem exists_isMinimalAsymmetricBQS_iff_satisfiesB3 {P : Type*} [Fintype P] [DecidableEq P]
    (𝔽 : AsymmetricFailProne P) :
    (∃ ℚ : AsymmetricQuorum P, IsMinimalAsymmetricBQS ℚ 𝔽) ↔ SatisfiesB3 𝔽 :=
  ⟨fun ⟨_, h⟩ => satisfiesB3_of_isAsymmetricBQS h.toIsAsymmetricBQS,
    fun h => ⟨fun i => minimizeQuorums (canonicalAsymmetricQuorum 𝔽 i),
      (isAsymmetricBQS_canonicalAsymmetricQuorum_of_satisfiesB3 h).toMinimal⟩⟩

/-- Every $B^3$-satisfying asymmetric quorum system is an asymmetric BQS for its canonical
fail-prone system (`main.tex:427`). -/
theorem SatisfiesB3Quorum.isAsymmetricBQS_canonical {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ) :
    IsAsymmetricBQS ℚ (canonicalAsymmetricFailProne ℚ) := by
  have h := isAsymmetricBQS_canonicalAsymmetricQuorum_of_satisfiesB3 hb3
  rwa [canonicalAsymmetricQuorum_canonicalAsymmetricFailProne] at h

/-- In any $B^3$-satisfying asymmetric quorum system, any two quorums of any two processes
intersect (`main.tex:769`, `main.tex:790`). -/
theorem SatisfiesB3Quorum.inter_nonempty {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ)
    {i j : P} {Qᵢ Qⱼ : Finset P} (hQᵢ : Qᵢ ∈ (ℚ i).quorums) (hQⱼ : Qⱼ ∈ (ℚ j).quorums) :
    (Qᵢ ∩ Qⱼ).Nonempty := by
  have hFi : (canonicalAsymmetricFailProne ℚ i).Nonempty :=
    ⟨Finset.univ \ Qᵢ, sdiff_mem_canonicalFailProne hQᵢ⟩
  have hFj : (canonicalAsymmetricFailProne ℚ j).Nonempty :=
    ⟨Finset.univ \ Qⱼ, sdiff_mem_canonicalFailProne hQⱼ⟩
  have hemp : ∅ ∈ downwardClosure (canonicalAsymmetricFailProne ℚ i) ∩
      downwardClosure (canonicalAsymmetricFailProne ℚ j) :=
    Finset.mem_inter.mpr
      ⟨empty_mem_downwardClosure_iff.mpr hFi, empty_mem_downwardClosure_iff.mpr hFj⟩
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hnot
  exact hb3.isAsymmetricBQS_canonical.consistent i j Qᵢ hQᵢ Qⱼ hQⱼ ∅ hemp
    (by rw [hnot])

/-! ### Foreseeing faults and Definition 3.3 (`def:depth`): Depth of a process -/

/-- Process `p` correctly foresees fault set `F` if `F ∈ (𝔽 p)*` (`main.tex:429`). -/
def Foresees {P : Type*} [DecidableEq P]
    (𝔽 : AsymmetricFailProne P) (p : P) (F : Finset P) : Prop :=
  F ∈ downwardClosure (𝔽 p)

/-- Membership form of `Foresees`. -/
theorem foresees_iff_mem_downwardClosure {P : Type*} [DecidableEq P]
    {𝔽 : AsymmetricFailProne P} {p : P} {F : Finset P} :
    Foresees 𝔽 p F ↔ F ∈ downwardClosure (𝔽 p) :=
  Iff.rfl

/-- Characterization of `Foresees`. -/
theorem foresees_iff {P : Type*} [DecidableEq P]
    {𝔽 : AsymmetricFailProne P} {p : P} {F : Finset P} :
    Foresees 𝔽 p F ↔ ∃ F' ∈ 𝔽 p, F ⊆ F' :=
  mem_downwardClosure_iff

/-- Recursive depth of a process `p` in an execution with faulty processes `F`
(Definition 3.3, `main.tex:432-445`):
* any correct process (`p ∉ F`) has depth `0`;
* a correct process `p` has depth `d + 1` if it has a quorum `Q ∈ ℚ p` whose members all have
  depth `d`. -/
def HasDepth {P : Type*} (ℚ : AsymmetricQuorum P) (F : Finset P) : ℕ → P → Prop
  | 0, p => p ∉ F
  | d + 1, p => p ∉ F ∧ ∃ Q ∈ (ℚ p).quorums, ∀ q ∈ Q, HasDepth ℚ F d q

/-- Base case of `HasDepth`: a process has depth `0` iff it is correct. -/
@[simp]
theorem hasDepth_zero_iff {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P} {p : P} :
    HasDepth ℚ F 0 p ↔ p ∉ F :=
  Iff.rfl

/-- Recursive step of `HasDepth`. -/
theorem hasDepth_succ_iff {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P} {d : ℕ} {p : P} :
    HasDepth ℚ F (d + 1) p ↔ p ∉ F ∧ ∃ Q ∈ (ℚ p).quorums, ∀ q ∈ Q, HasDepth ℚ F d q :=
  Iff.rfl

/-- Decidability of `HasDepth` for decidable equality on `P`. -/
instance instDecidableHasDepth {P : Type*} [DecidableEq P]
    (ℚ : AsymmetricQuorum P) (F : Finset P) : ∀ (d : ℕ) (p : P), Decidable (HasDepth ℚ F d p)
  | 0, p => decidable_of_iff' (p ∉ F) hasDepth_zero_iff
  | d + 1, p =>
    let : DecidablePred (HasDepth ℚ F d) := instDecidableHasDepth ℚ F d
    decidable_of_iff' (p ∉ F ∧ ∃ Q ∈ (ℚ p).quorums, ∀ q ∈ Q, HasDepth ℚ F d q) hasDepth_succ_iff

/-- Every process with depth `d` is correct (`p ∉ F`). -/
theorem HasDepth.correct {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P} {d : ℕ} {p : P}
    (hd : HasDepth ℚ F d p) : p ∉ F := by
  cases d with
  | zero => exact hd
  | succ _ => exact hd.1

/-- Monotonicity of depth (`main.tex:447`): a process with depth `d` also has depth `d'` for all
`d' ≤ d`. -/
theorem HasDepth.mono {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P} {d d' : ℕ} {p : P}
    (hle : d' ≤ d) (hd : HasDepth ℚ F d p) : HasDepth ℚ F d' p := by
  induction d generalizing d' p with
  | zero =>
    obtain rfl : d' = 0 := Nat.le_zero.mp hle
    exact hd
  | succ d ih =>
    cases d' with
    | zero => exact hd.1
    | succ d' =>
      obtain ⟨hp, Q, hQ, hmem⟩ := hd
      exact ⟨hp, Q, hQ, fun q hq => ih (Nat.le_of_succ_le_succ hle) (hmem q hq)⟩

/-- Exact equivalence with the existential `s ≥ d` phrasing of Definition 3.3 (`main.tex:442`). -/
theorem hasDepth_succ_iff_exists_ge {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P}
    {d : ℕ} {p : P} :
    HasDepth ℚ F (d + 1) p ↔
      p ∉ F ∧ ∃ Q ∈ (ℚ p).quorums, ∀ q ∈ Q, q ∉ F ∧ ∃ s, d ≤ s ∧ HasDepth ℚ F s q := by
  constructor
  · rintro ⟨hp, Q, hQ, hmem⟩
    exact ⟨hp, Q, hQ, fun q hq => ⟨(hmem q hq).correct, d, le_rfl, hmem q hq⟩⟩
  · rintro ⟨hp, Q, hQ, hmem⟩
    refine ⟨hp, Q, hQ, fun q hq => ?_⟩
    obtain ⟨_, s, hds, hs⟩ := hmem q hq
    exact hs.mono hds

/-- Depth is antitone in the faulty set `F`: fewer faults preserve process depth. -/
theorem HasDepth.anti_faults {P : Type*} {ℚ : AsymmetricQuorum P} {F₁ F₂ : Finset P}
    {d : ℕ} {p : P} (hsub : F₁ ⊆ F₂) (hd : HasDepth ℚ F₂ d p) : HasDepth ℚ F₁ d p := by
  induction d generalizing p with
  | zero => exact fun hp => hd (hsub hp)
  | succ d ih =>
    obtain ⟨hp, Q, hQ, hmem⟩ := hd
    exact ⟨fun h => hp (hsub h), Q, hQ, fun q hq => ih (hmem q hq)⟩

/-- Depth `1` means `p` is correct and possesses a quorum disjoint from `F`. -/
theorem hasDepth_one_iff_exists_disjoint {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P}
    {p : P} :
    HasDepth ℚ F 1 p ↔ p ∉ F ∧ ∃ Q ∈ (ℚ p).quorums, Disjoint Q F := by
  simp only [hasDepth_succ_iff, hasDepth_zero_iff, Finset.disjoint_left]

/-- For any canonical asymmetric quorum system `ℚ`, a process has depth at least `1` if and only if
it is correct and foresees `F` in its canonical fail-prone system (`main.tex:429, 788, 797`). -/
theorem hasDepth_one_iff_foresees_canonical {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {F : Finset P} {p : P} :
    HasDepth ℚ F 1 p ↔ p ∉ F ∧ Foresees (canonicalAsymmetricFailProne ℚ) p F := by
  rw [hasDepth_one_iff_exists_disjoint, foresees_iff]
  constructor
  · rintro ⟨hp, Q, hQ, hdisj⟩
    refine ⟨hp, Finset.univ \ Q, sdiff_mem_canonicalFailProne hQ, ?_⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩
  · rintro ⟨hp, F', hF', hFF'⟩
    refine ⟨hp, Finset.univ \ F', mem_canonicalAsymmetricFailProne_iff.mp hF', ?_⟩
    exact Finset.disjoint_of_subset_right hFF' Finset.sdiff_disjoint

/-- A process has infinite depth if it has depth `d` for every natural number `d`
(`main.tex:447`). -/
def HasInfiniteDepth {P : Type*} (ℚ : AsymmetricQuorum P) (F : Finset P) (p : P) : Prop :=
  ∀ d : ℕ, HasDepth ℚ F d p

/-- Characterization of `HasInfiniteDepth`. -/
theorem hasInfiniteDepth_iff {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P} {p : P} :
    HasInfiniteDepth ℚ F p ↔ ∀ d : ℕ, HasDepth ℚ F d p :=
  Iff.rfl

/-- Maximal depth of a process in `Option ℕ∞` (`main.tex:447`): `none` if the process is faulty,
`some ⊤` if it has infinite depth, and `some (d : ℕ∞)` if `d` is its largest attained depth. -/
noncomputable def maxDepth {P : Type*} (ℚ : AsymmetricQuorum P) (F : Finset P) (p : P) :
    Option ℕ∞ := by
  classical
  exact if p ∈ F then none
    else some (sSup ((fun d : ℕ => (d : ℕ∞)) '' {d : ℕ | HasDepth ℚ F d p}))

/-- `maxDepth` is `none` if and only if the process is faulty. -/
theorem maxDepth_eq_none_iff {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P} {p : P} :
    maxDepth ℚ F p = none ↔ p ∈ F := by
  classical
  simp only [maxDepth]
  split_ifs with hp <;> simp [hp]

/-- `maxDepth` is `some ⊤` if and only if the process has infinite depth. -/
theorem maxDepth_eq_some_top_iff {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P} {p : P} :
    maxDepth ℚ F p = some ⊤ ↔ HasInfiniteDepth ℚ F p := by
  classical
  simp only [maxDepth]
  split_ifs with hp
  · constructor
    · intro h; cases h
    · intro hinf; exact absurd hp (hinf 0)
  · simp only [Option.some.injEq]
    constructor
    · intro hsup d
      by_contra hnot
      have hle : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | HasDepth ℚ F k p}) ≤ (d : ℕ∞) := by
        refine sSup_le ?_
        rintro _ ⟨k, hk, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.le_of_not_ge fun hdk => hnot (hk.mono hdk))
      rw [hsup] at hle
      exact ENat.natCast_ne_top d (top_unique hle)
    · intro hinf
      by_contra hne
      set s := sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | HasDepth ℚ F k p})
      lift s to ℕ using hne with m hm
      have hge : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
        rw [hm]
        exact le_sSup ⟨m + 1, hinf (m + 1), rfl⟩
      have : m + 1 ≤ m := WithTop.coe_le_coe.mp hge
      omega

/-- `maxDepth` is `some (d : ℕ∞)` if and only if `p` has depth `d` and does not have depth
`d + 1`. -/
theorem maxDepth_eq_some_coe_iff {P : Type*} {ℚ : AsymmetricQuorum P} {F : Finset P}
    {p : P} {d : ℕ} :
    maxDepth ℚ F p = some (d : ℕ∞) ↔ HasDepth ℚ F d p ∧ ¬ HasDepth ℚ F (d + 1) p := by
  classical
  simp only [maxDepth]
  split_ifs with hp
  · constructor
    · intro h; cases h
    · rintro ⟨hd, _⟩; exact absurd hp hd.correct
  · simp only [Option.some.injEq]
    constructor
    · intro hsup
      constructor
      · by_contra hnot
        have hle : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | HasDepth ℚ F k p}) ≤
            ((d - 1 : ℕ) : ℕ∞) := by
          refine sSup_le ?_
          rintro _ ⟨k, hk, rfl⟩
          have hlt : k < d := Nat.lt_of_not_ge fun hdk => hnot (hk.mono hdk)
          exact WithTop.coe_le_coe.mpr (Nat.le_sub_one_of_lt hlt)
        rw [hsup] at hle
        have hdd : d ≤ d - 1 := WithTop.coe_le_coe.mp hle
        cases d with
        | zero => exact hnot hp
        | succ d' => omega
      · intro hsucc
        have hge : ((d + 1 : ℕ) : ℕ∞) ≤
            sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | HasDepth ℚ F k p}) :=
          le_sSup ⟨d + 1, hsucc, rfl⟩
        rw [hsup] at hge
        have : d + 1 ≤ d := WithTop.coe_le_coe.mp hge
        omega
    · rintro ⟨hd, hnot⟩
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨k, hk, rfl⟩
        have hlt : k < d + 1 := Nat.lt_of_not_ge fun hdk => hnot (hk.mono hdk)
        exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hlt)
      · exact le_sSup ⟨d, hd, rfl⟩

/-- Depth dichotomy for symmetric quorum systems (`main.tex:447`): in a symmetric system where
every process adopts the same `qs`, every correct process has either depth $\infty$ (when a
fault-free quorum exists) or maximal depth $0$ (otherwise). -/
theorem symmetric_hasDepth_dichotomy {P : Type*} (qs : QuorumSystem P) (F : Finset P)
    {p : P} (hp : p ∉ F) :
    ((∃ Q ∈ qs.quorums, Disjoint Q F) ∧ HasInfiniteDepth (fun _ => qs) F p) ∨
      ((∀ Q ∈ qs.quorums, ¬ Disjoint Q F) ∧ maxDepth (fun _ => qs) F p = some 0) := by
  by_cases hq : ∃ Q ∈ qs.quorums, Disjoint Q F
  · left
    refine ⟨hq, fun d => ?_⟩
    obtain ⟨Q, hQ, hdisj⟩ := hq
    induction d generalizing p with
    | zero => exact hp
    | succ d ih =>
      exact ⟨hp, Q, hQ, fun q hqQ => ih (Finset.disjoint_left.mp hdisj hqQ)⟩
  · right
    push Not at hq
    refine ⟨hq, ?_⟩
    rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, maxDepth_eq_some_coe_iff]
    refine ⟨hp, fun h1 => ?_⟩
    obtain ⟨_, Q, hQ, hdisj⟩ := hasDepth_one_iff_exists_disjoint.mp h1
    exact hq Q hQ hdisj

end Papers.arxiv_2607_04887
