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

public import Papers.arxiv_2607_04887.AsymmetricTrust
public import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# The Quorum Compiler $\mathcal{DC}$, Soundness at Depth 2, and Impossibility at Depth 1

This module formalizes Section 4 (`sec:compiler-d2`, `sec:compilers-impossible`),
Section 5.1 (`sec:compiler-cost`), and Appendix A (`ap:proofs`) of
Ignacio Amores-Sesar, Christian Cachin, Simon Holmgaard Kamp, and Juan Villacis,
*Symmetry all the way down* (`arXiv:2607.04887`).

## Main definitions

* `Papers.arxiv_2607_04887.depthFailures`: depth-induced failure sets $\mathcal{F}[d]$
  (Definition 4.1, `def:di-failures`).
* `Papers.arxiv_2607_04887.QuorumCompiler`, `ImplementsCompiler`, `ImplementsMinimalCompiler`,
  `ImplementsUniversalCompiler`: depth-parametrized quorum compilers $\mathcal{C}[d]$
  (Definition 4.2).
* `Papers.arxiv_2607_04887.expandList`, `expandQuorum`, `compilerDC`:
  Algorithm 1 (`alg:compiler`) and compiler $\mathcal{DC}$ (Definition 4.3, `def:s`).
* `Papers.arxiv_2607_04887.threeProcCounterexample`: the 3-process asymmetric quorum system
  used to prove impossibility of $\mathcal{C}[1]$ (`main.tex:811-817`).
* `Papers.arxiv_2607_04887.filterParties`, `onTheFlyHasCompiledQuorum`, `onTheFlyCheck`:
  on-the-fly quorum-inclusion test and its query counter (Section 5.1, `main.tex:689-696`).

## Main results

* `Papers.arxiv_2607_04887.expandList_eq_expandQuorum`: equivalence between the recursive
  Algorithm 1 expansion and the order-independent `expandQuorum` construction.
* `Papers.arxiv_2607_04887.exists_kernel_subset_sdiff_of_hasDepth_one`:
  Lemma 4.3 (`lem:q-always-k`).
* `Papers.arxiv_2607_04887.not_inter_subset_of_hasDepth_one`:
  Corollary 4.1 (`lem:d1-intersect`).
* `Papers.arxiv_2607_04887.satisfiesQ3_canonicalFailProne_compilerDC`:
  Lemma 4.1 (`lem:asym-collapse-d2`).
* `Papers.arxiv_2607_04887.compilerDC_implements_C2` and
  `Papers.arxiv_2607_04887.minimizeQuorums_compilerDC_implements_minimal_C2`:
  Lemma 4.2 (`lem:d2-compiler-valid`).
* `Papers.arxiv_2607_04887.not_exists_compiler_C1_fin3`,
  `Papers.arxiv_2607_04887.not_exists_compiler_C1_of_three_le_card`, and
  `Papers.arxiv_2607_04887.not_exists_universal_compiler_C1`:
  Lemma 4.4 (`lem:d1-compiler-impossible`), together with the sharp converse
  `Papers.arxiv_2607_04887.exists_compiler_C1_of_card_le_two` for `|P| ≤ 2`.
* `Papers.arxiv_2607_04887.onTheFlyHasCompiledQuorum_iff` and
  `Papers.arxiv_2607_04887.onTheFlyCheck_spec`: exactness and `≤ 2n` query bound for
  Section 5.1, plus counterexamples `compilerDC_not_antichain_fin4`,
  `not_satisfiesQ3_compilerDC_of_noncanonical`, and `restrictedFilterParties_incomplete`.
-/

public section

namespace Papers.arxiv_2607_04887

open Cslib.Distributed.ByzantineQuorum

/-! ### Definition 4.1 (`def:di-failures`) and Definition 4.2 ($\mathcal{C}[d]$) -/

/-- The set $\mathcal{F}[d]$ of all failure patterns leaving at least one process with depth at
least `d` (Definition 4.1, `main.tex:552-555`). -/
def depthFailures {P : Type*} [Fintype P] [DecidableEq P]
    (ℚ : AsymmetricQuorum P) (d : ℕ) : Finset (Finset P) :=
  Finset.univ.powerset.filter fun F => ∃ p : P, HasDepth ℚ F d p

/-- Membership characterization for `depthFailures`. -/
theorem mem_depthFailures_iff {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {d : ℕ} {F : Finset P} :
    F ∈ depthFailures ℚ d ↔ ∃ p : P, HasDepth ℚ F d p := by
  simp only [depthFailures, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

/-- `depthFailures ℚ d` is antitone in the depth parameter `d`. -/
theorem depthFailures_anti {P : Type*} [Fintype P] [DecidableEq P]
    (ℚ : AsymmetricQuorum P) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    depthFailures ℚ d₂ ⊆ depthFailures ℚ d₁ := by
  intro F hF
  rw [mem_depthFailures_iff] at hF ⊢
  obtain ⟨p, hp⟩ := hF
  exact ⟨p, hp.mono hle⟩

/-- `depthFailures ℚ d` is downward-closed under subset inclusion of faulty sets. -/
theorem mem_depthFailures_of_subset {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {d : ℕ} {F₁ F₂ : Finset P}
    (hsub : F₁ ⊆ F₂) (hF₂ : F₂ ∈ depthFailures ℚ d) :
    F₁ ∈ depthFailures ℚ d := by
  rw [mem_depthFailures_iff] at hF₂ ⊢
  obtain ⟨p, hp⟩ := hF₂
  exact ⟨p, hp.anti_faults hsub⟩

/-- A quorum compiler on a fixed process universe `P` maps asymmetric quorum systems to symmetric
quorum systems (Definition 4.2, `main.tex:561-568`). -/
abbrev QuorumCompiler (P : Type*) := AsymmetricQuorum P → QuorumSystem P

/-- A quorum compiler `C` implements $\mathcal{C}[d]$ on `P` if for every $B^3$-satisfying
asymmetric quorum system `ℚ`, `C ℚ` satisfies Consistency and Availability for $\mathcal{F}[d]$
(Definition 4.2, `main.tex:561-568`). -/
def ImplementsCompiler {P : Type*} [Fintype P] [DecidableEq P]
    (d : ℕ) (C : QuorumCompiler P) : Prop :=
  ∀ ℚ : AsymmetricQuorum P, SatisfiesB3Quorum ℚ →
    IsSymmetricBQS (C ℚ) (depthFailures ℚ d : Set (Finset P))

/-- Characterization of `ImplementsCompiler`. -/
theorem implementsCompiler_iff {P : Type*} [Fintype P] [DecidableEq P]
    {d : ℕ} {C : QuorumCompiler P} :
    ImplementsCompiler d C ↔
      ∀ ℚ : AsymmetricQuorum P, SatisfiesB3Quorum ℚ →
        IsSymmetricBQS (C ℚ) (depthFailures ℚ d : Set (Finset P)) :=
  Iff.rfl

/-- Strengthened compiler specification additionally enforcing the antichain clause of
Definition 2.1 on the output symmetric quorum system. -/
def ImplementsMinimalCompiler {P : Type*} [Fintype P] [DecidableEq P]
    (d : ℕ) (C : QuorumCompiler P) : Prop :=
  ∀ ℚ : AsymmetricQuorum P, SatisfiesB3Quorum ℚ →
    IsMinimalSymmetricBQS (C ℚ) (depthFailures ℚ d : Set (Finset P))

/-- Characterization of `ImplementsMinimalCompiler`. -/
theorem implementsMinimalCompiler_iff {P : Type*} [Fintype P] [DecidableEq P]
    {d : ℕ} {C : QuorumCompiler P} :
    ImplementsMinimalCompiler d C ↔
      ∀ ℚ : AsymmetricQuorum P, SatisfiesB3Quorum ℚ →
        IsMinimalSymmetricBQS (C ℚ) (depthFailures ℚ d : Set (Finset P)) :=
  Iff.rfl

/-- Universe-polymorphic compiler specification across all finite process sets `P : Type u`. -/
def ImplementsUniversalCompiler.{u} (d : ℕ)
    (C : ∀ {P : Type u} [Fintype P] [DecidableEq P], QuorumCompiler P) : Prop :=
  ∀ (P : Type u) [Fintype P] [DecidableEq P], ImplementsCompiler d (C (P := P))

/-! ### Algorithm 1 (`alg:compiler`) and Definition 4.3 (`def:s`): Compiler $\mathcal{DC}$ -/

/-- Recursive `expand` routine of Algorithm 1 (`main.tex:587-593`): given the remaining processes
`l` of an originating quorum and the accumulated union `cur`, returns all symmetric quorums formed
by choosing one local quorum from `(ℚ p).quorums` for each `p ∈ l` and taking their union. -/
def expandList {P : Type*} [DecidableEq P] (ℚ : AsymmetricQuorum P) :
    List P → Finset P → Finset (Finset P)
  | [], cur => {cur}
  | p :: ps, cur => (ℚ p).quorums.biUnion fun Q' => expandList ℚ ps (cur ∪ Q')

/-- Order-independent expansion of an originating quorum `Q`: the collection of all unions
`Q.biUnion g` formed by selecting one quorum `g p ∈ (ℚ p).quorums` for each `p ∈ Q`
(Definition 4.3, `main.tex:600-612`). -/
def expandQuorum {P : Type*} [DecidableEq P] (ℚ : AsymmetricQuorum P) (Q : Finset P) :
    Finset (Finset P) :=
  (Q.pi fun p => (ℚ p).quorums).image fun f => Q.attach.biUnion fun p => f p.1 p.2

/-- Membership characterization for `expandQuorum`. -/
theorem mem_expandQuorum_iff {P : Type*} [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {Q S : Finset P} :
    S ∈ expandQuorum ℚ Q ↔
      ∃ g : P → Finset P, (∀ p ∈ Q, g p ∈ (ℚ p).quorums) ∧ S = Q.biUnion g := by
  simp only [expandQuorum, Finset.mem_image, Finset.mem_pi]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun p => if hp : p ∈ Q then f p hp else ∅, fun p hp => ?_, ?_⟩
    · simp only [hp, ↓reduceDIte]
      exact hf p hp
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨p, hp, hx⟩
        exact ⟨p, hp, by simpa only [hp, ↓reduceDIte] using hx⟩
      · rintro ⟨p, hp, hx⟩
        exact ⟨p, hp, by simpa only [hp, ↓reduceDIte] using hx⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun p _ => g p, fun p hp => hg p hp, ?_⟩
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, hx⟩ => ⟨a, ha, hx⟩, fun ⟨a, ha, hx⟩ => ⟨a, ha, hx⟩⟩

/-- Membership characterization for Algorithm 1's `expandList` along any duplicate-free list `l`. -/
theorem mem_expandList_iff {P : Type*} [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {l : List P} (hnd : l.Nodup) {cur S : Finset P} :
    S ∈ expandList ℚ l cur ↔
      ∃ g : P → Finset P, (∀ p ∈ l, g p ∈ (ℚ p).quorums) ∧ S = cur ∪ l.toFinset.biUnion g := by
  induction l generalizing cur with
  | nil =>
    simp only [expandList, Finset.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, List.toFinset_nil, Finset.biUnion_empty, Finset.union_empty, true_and,
      exists_const]
  | cons p ps ih =>
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    simp only [expandList, Finset.mem_biUnion]
    constructor
    · rintro ⟨Q', hQ', hmem⟩
      obtain ⟨g, hg, rfl⟩ := (ih hps_nd).mp hmem
      refine ⟨fun q => if q = p then Q' else g q, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqps
        · simp only [↓reduceIte, hQ']
        · have hne : q ≠ p := fun h => hp_not (h ▸ hqps)
          simp only [hne, ↓reduceIte, hg q hqps]
      · ext x
        simp only [List.toFinset_cons, Finset.biUnion_insert, ↓reduceIte, Finset.mem_union,
          Finset.mem_biUnion, List.mem_toFinset]
        constructor
        · rintro ((hx | hx) | ⟨q, hq, hx⟩)
          · exact Or.inl hx
          · exact Or.inr (Or.inl hx)
          · have hne : q ≠ p := fun h => hp_not (h ▸ hq)
            exact Or.inr (Or.inr ⟨q, hq, by simpa only [hne, ↓reduceIte] using hx⟩)
        · rintro (hx | hx | ⟨q, hq, hx⟩)
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr hx)
          · have hne : q ≠ p := fun h => hp_not (h ▸ hq)
            exact Or.inr ⟨q, hq, by simpa only [hne, ↓reduceIte] using hx⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g p, hg p List.mem_cons_self, (ih hps_nd).mpr ⟨g, fun q hq =>
        hg q (List.mem_cons_of_mem p hq), ?_⟩⟩
      simp only [List.toFinset_cons, Finset.biUnion_insert, Finset.union_assoc]

/-- Algorithm 1's `expandList ℚ l ∅` computes `expandQuorum ℚ Q` for any duplicate-free
enumeration `l` of `Q` (`main.tex:587-593`). -/
theorem expandList_eq_expandQuorum {P : Type*} [DecidableEq P]
    (ℚ : AsymmetricQuorum P) {l : List P} (hnd : l.Nodup) {Q : Finset P} (hl : l.toFinset = Q) :
    expandList ℚ l ∅ = expandQuorum ℚ Q := by
  ext S
  rw [mem_expandList_iff hnd, mem_expandQuorum_iff]
  simp only [Finset.empty_union, hl]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, fun p hp => hg p (List.mem_toFinset.mp (hl.symm ▸ hp)), rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, fun p hp => hg p (hl ▸ List.mem_toFinset.mpr hp), rfl⟩

/-- The asymmetric-to-symmetric quorum compiler $\mathcal{DC}$
(Algorithm 1 and Definition 4.3, `main.tex:575-612`). -/
def compilerDC {P : Type*} [Fintype P] [DecidableEq P]
    (ℚ : AsymmetricQuorum P) : QuorumSystem P :=
  ⟨Finset.univ.biUnion fun i => (ℚ i).quorums.biUnion (expandQuorum ℚ)⟩

/-- Membership characterization for `compilerDC ℚ`: a set `S` is a compiled symmetric quorum iff
it is the expansion of some originating quorum `Q ∈ (ℚ i).quorums` (`O(S)` in `main.tex:616`). -/
theorem mem_compilerDC_iff {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {S : Finset P} :
    S ∈ (compilerDC ℚ).quorums ↔
      ∃ i : P, ∃ Q ∈ (ℚ i).quorums,
        ∃ g : P → Finset P, (∀ p ∈ Q, g p ∈ (ℚ p).quorums) ∧ S = Q.biUnion g := by
  simp only [compilerDC, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_expandQuorum_iff]

/-! ### Lemma 4.3 (`lem:q-always-k`) and Corollary 4.1 (`lem:d1-intersect`) -/

/-- Strong form of Lemma 4.3 (`lem:q-always-k`, `main.tex:637-643`, proof `main.tex:795-798`):
in a $B^3$-satisfying canonical asymmetric quorum system, if processes `i` and `j` both have depth
at least `1` under faulty set `F`, then for any quorum `Qᵢ ∈ (ℚ i).quorums`, the set `Qᵢ \ F`
is itself a kernel for `j`. -/
theorem sdiff_mem_kernels_of_hasDepth_one {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ)
    {F : Finset P} {i j : P}
    (hi : HasDepth ℚ F 1 i) (hj : HasDepth ℚ F 1 j)
    {Qᵢ : Finset P} (hQᵢ : Qᵢ ∈ (ℚ i).quorums) :
    Qᵢ \ F ∈ kernels (ℚ j) := by
  rw [mem_kernels_iff, isKernel_iff]
  intro Qⱼ hQⱼ
  have hFi : F ∈ downwardClosure (canonicalAsymmetricFailProne ℚ i) :=
    foresees_iff_mem_downwardClosure.mp (hasDepth_one_iff_foresees_canonical.mp hi).2
  have hFj : F ∈ downwardClosure (canonicalAsymmetricFailProne ℚ j) :=
    foresees_iff_mem_downwardClosure.mp (hasDepth_one_iff_foresees_canonical.mp hj).2
  have hnot := (isAsymmetricConsistentFor_iff.mp hb3.isAsymmetricBQS_canonical.consistent)
    i j Qᵢ hQᵢ Qⱼ hQⱼ F (Finset.mem_inter.mpr ⟨hFi, hFj⟩)
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hnot
  intro p hp
  by_contra hpF
  have hmem : p ∈ (Qᵢ \ F) ∩ Qⱼ :=
    Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hp).1, hpF⟩,
      (Finset.mem_inter.mp hp).2⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty p hmem

/-- Lemma 4.3 (`lem:q-always-k`, `main.tex:637-640`): given faulty processes `F`, a process `i`
with `depth(i) ≥ 1`, any quorum `Qᵢ ∈ ℚ i`, and any process `j` with `depth(j) ≥ 1`, there exists
a kernel `Kⱼ ∈ 𝒦ⱼ` such that `Kⱼ ⊆ Qᵢ \ F`. -/
theorem exists_kernel_subset_sdiff_of_hasDepth_one {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ)
    {F : Finset P} {i j : P}
    (hi : HasDepth ℚ F 1 i) (hj : HasDepth ℚ F 1 j)
    {Qᵢ : Finset P} (hQᵢ : Qᵢ ∈ (ℚ i).quorums) :
    ∃ Kⱼ ∈ kernels (ℚ j), Kⱼ ⊆ Qᵢ \ F :=
  ⟨Qᵢ \ F, sdiff_mem_kernels_of_hasDepth_one hb3 hi hj hQᵢ, Finset.Subset.refl _⟩

/-- Corollary 4.1 (`lem:d1-intersect`, `main.tex:646-649`): given faulty processes `F` and two
processes `i, j` with depth at least `1`, the intersection of any quorum `Qᵢ ∈ ℚ i` and any
quorum `Qⱼ ∈ ℚ j` is not contained in `F`. -/
theorem not_inter_subset_of_hasDepth_one {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ)
    {F : Finset P} {i j : P}
    (hi : HasDepth ℚ F 1 i) (hj : HasDepth ℚ F 1 j)
    {Qᵢ Qⱼ : Finset P} (hQᵢ : Qᵢ ∈ (ℚ i).quorums) (hQⱼ : Qⱼ ∈ (ℚ j).quorums) :
    ¬ (Qᵢ ∩ Qⱼ ⊆ F) := by
  obtain ⟨Kⱼ, hKⱼ, hKsub⟩ := exists_kernel_subset_sdiff_of_hasDepth_one hb3 hi hj hQᵢ
  obtain ⟨p, hp⟩ := (isKernel_iff.mp (mem_kernels_iff.mp hKⱼ)) Qⱼ hQⱼ
  intro hsub
  obtain ⟨hpK, hpQⱼ⟩ := Finset.mem_inter.mp hp
  obtain ⟨hpQᵢ, hpF⟩ := Finset.mem_sdiff.mp (hKsub hpK)
  exact hpF (hsub (Finset.mem_inter.mpr ⟨hpQᵢ, hpQⱼ⟩))

/-! ### Lemma 4.1 (`lem:asym-collapse-d2`): $B^3(\mathbb{F}) \implies Q^3(\mathcal{N})$ -/

/-- Lemma 4.1 (`lem:asym-collapse-d2`, `main.tex:619-625`, proof `main.tex:764-776`):
for any $B^3$-satisfying canonical asymmetric quorum system `ℚ`, the canonical fail-prone system
$\mathcal{N} = \overline{\mathcal{DC}(\mathbb{Q})}$ satisfies the $Q^3$-condition. -/
theorem satisfiesQ3_canonicalFailProne_compilerDC {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ) :
    SatisfiesQ3 (canonicalFailProne (compilerDC ℚ) : Set (Finset P)) := by
  rw [satisfiesQ3_iff]
  intro N₁ hN₁ N₂ hN₂ N₃ hN₃ hcov
  have hS₁ : Finset.univ \ N₁ ∈ (compilerDC ℚ).quorums := mem_canonicalFailProne_iff.mp hN₁
  have hS₂ : Finset.univ \ N₂ ∈ (compilerDC ℚ).quorums := mem_canonicalFailProne_iff.mp hN₂
  have hS₃ : Finset.univ \ N₃ ∈ (compilerDC ℚ).quorums := mem_canonicalFailProne_iff.mp hN₃
  -- Step 1: unpack the originating quorums O(S₁), O(S₂), O(S₃) and their local expansions.
  obtain ⟨a₁, Q₁, hQ₁, g₁, hg₁, hS₁_eq⟩ := mem_compilerDC_iff.mp hS₁
  obtain ⟨a₂, Q₂, hQ₂, g₂, hg₂, hS₂_eq⟩ := mem_compilerDC_iff.mp hS₂
  obtain ⟨a₃, Q₃, hQ₃, g₃, hg₃, hS₃_eq⟩ := mem_compilerDC_iff.mp hS₃
  -- Step 2: asymmetric consistency gives pᵢ ∈ Q₁ ∩ Q₂ and pⱼ ∈ Q₂ ∩ Q₃.
  obtain ⟨pᵢ, hpᵢ⟩ := hb3.inter_nonempty hQ₁ hQ₂
  obtain ⟨pⱼ, hpⱼ⟩ := hb3.inter_nonempty hQ₂ hQ₃
  obtain ⟨hpᵢQ₁, hpᵢQ₂⟩ := Finset.mem_inter.mp hpᵢ
  obtain ⟨hpⱼQ₂, hpⱼQ₃⟩ := Finset.mem_inter.mp hpⱼ
  -- Step 3: relate N₁, N₂, N₃ to canonical fail-prone sets at pᵢ and pⱼ.
  have hsub_compl : ∀ {N Q S : Finset P}, Q ⊆ S → S = Finset.univ \ N → N ⊆ Finset.univ \ Q := by
    intro N Q S hQS hSN x hxN
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxQ => ?_⟩
    have hxS : x ∈ Finset.univ \ N := hSN ▸ hQS hxQ
    exact (Finset.mem_sdiff.mp hxS).2 hxN
  have hN₁_sub : N₁ ⊆ Finset.univ \ g₁ pᵢ :=
    hsub_compl (Finset.subset_biUnion_of_mem g₁ hpᵢQ₁) hS₁_eq.symm
  have hN₂_sub_i : N₂ ⊆ Finset.univ \ g₂ pᵢ :=
    hsub_compl (Finset.subset_biUnion_of_mem g₂ hpᵢQ₂) hS₂_eq.symm
  have hN₂_sub_j : N₂ ⊆ Finset.univ \ g₂ pⱼ :=
    hsub_compl (Finset.subset_biUnion_of_mem g₂ hpⱼQ₂) hS₂_eq.symm
  have hN₃_sub : N₃ ⊆ Finset.univ \ g₃ pⱼ :=
    hsub_compl (Finset.subset_biUnion_of_mem g₃ hpⱼQ₃) hS₃_eq.symm
  have hFᵢ : Finset.univ \ g₁ pᵢ ∈ canonicalAsymmetricFailProne ℚ pᵢ :=
    sdiff_mem_canonicalAsymmetricFailProne (hg₁ pᵢ hpᵢQ₁)
  have hFᵢ' : Finset.univ \ g₂ pᵢ ∈ canonicalAsymmetricFailProne ℚ pᵢ :=
    sdiff_mem_canonicalAsymmetricFailProne (hg₂ pᵢ hpᵢQ₂)
  have hFⱼ : Finset.univ \ g₂ pⱼ ∈ canonicalAsymmetricFailProne ℚ pⱼ :=
    sdiff_mem_canonicalAsymmetricFailProne (hg₂ pⱼ hpⱼQ₂)
  have hFⱼ' : Finset.univ \ g₃ pⱼ ∈ canonicalAsymmetricFailProne ℚ pⱼ :=
    sdiff_mem_canonicalAsymmetricFailProne (hg₃ pⱼ hpⱼQ₃)
  have hN₂_ij : N₂ ∈ downwardClosure (canonicalAsymmetricFailProne ℚ pᵢ) ∩
      downwardClosure (canonicalAsymmetricFailProne ℚ pⱼ) :=
    Finset.mem_inter.mpr
      ⟨mem_downwardClosure_iff.mpr ⟨Finset.univ \ g₂ pᵢ, hFᵢ', hN₂_sub_i⟩,
       mem_downwardClosure_iff.mpr ⟨Finset.univ \ g₂ pⱼ, hFⱼ, hN₂_sub_j⟩⟩
  -- Step 4: apply B³(𝔽) to (pᵢ, pⱼ, Fᵢ, Fⱼ', N₂).
  apply (satisfiesB3_iff.mp (satisfiesB3Quorum_iff.mp hb3))
    pᵢ pⱼ (Finset.univ \ g₁ pᵢ) hFᵢ (Finset.univ \ g₃ pⱼ) hFⱼ' N₂ hN₂_ij
  intro x hx
  have hx' := hcov hx
  simp only [Finset.mem_union] at hx' ⊢
  rcases hx' with (h₁ | h₂) | h₃
  · exact Or.inl (Or.inl (hN₁_sub h₁))
  · exact Or.inr h₂
  · exact Or.inl (Or.inr (hN₃_sub h₃))

/-- Restated directly in terms of an asymmetric fail-prone system `𝔽` and its canonical quorum
system `ℚ = canonicalAsymmetricQuorum 𝔽` (Lemma 4.1, `main.tex:619-622`). -/
theorem satisfiesQ3_canonicalFailProne_compilerDC_of_satisfiesB3 {P : Type*} [Fintype P]
    [DecidableEq P] {𝔽 : AsymmetricFailProne P} (hb3 : SatisfiesB3 𝔽) :
    SatisfiesQ3
      (canonicalFailProne (compilerDC (canonicalAsymmetricQuorum 𝔽)) : Set (Finset P)) := by
  apply satisfiesQ3_canonicalFailProne_compilerDC
  rw [satisfiesB3Quorum_iff, canonicalAsymmetricFailProne_canonicalAsymmetricQuorum]
  exact hb3

/-- Minimizing the compiled quorums preserves $Q^3(\mathcal{N})$. -/
theorem satisfiesQ3_canonicalFailProne_minimizeQuorums_compilerDC {P : Type*} [Fintype P]
    [DecidableEq P] {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ) :
    SatisfiesQ3 (canonicalFailProne (minimizeQuorums (compilerDC ℚ)) : Set (Finset P)) := by
  refine (satisfiesQ3_canonicalFailProne_compilerDC hb3).anti ?_
  intro N hN
  rw [Finset.mem_coe, mem_canonicalFailProne_iff] at hN ⊢
  exact minimizeQuorums_subset (compilerDC ℚ) hN

/-! ### Lemma 4.2 (`lem:d2-compiler-valid`): $\mathcal{DC}$ implements $\mathcal{C}[2]$ -/

/-- Lemma 4.2 (`lem:d2-compiler-valid`, `main.tex:627-634`, proof `main.tex:778-793`):
for every $B^3$-satisfying canonical asymmetric quorum system `ℚ`, `compilerDC ℚ` is a valid
symmetric Byzantine quorum system for $\mathcal{F}[2]$. -/
theorem isSymmetricBQS_compilerDC_depthFailures_two {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ) :
    IsSymmetricBQS (compilerDC ℚ) (depthFailures ℚ 2 : Set (Finset P)) where
  consistent := isConsistentFor_iff.mpr fun S₁ hS₁ S₂ hS₂ F hF hsub => by
    -- Step 1: unpack F ∈ ℱ[2] to find a process pᵢ with depth ≥ 2 and quorum Qᵢ of depth ≥ 1.
    obtain ⟨pᵢ, hpᵢ_d2⟩ := mem_depthFailures_iff.mp (Finset.mem_coe.mp hF)
    obtain ⟨_, Qᵢ, hQᵢ, hQᵢ_d1⟩ := hasDepth_succ_iff.mp hpᵢ_d2
    -- Step 2: unpack originating quorums O(S₁) ∈ ℚ pⱼ and O(S₂) ∈ ℚ pₖ.
    obtain ⟨pⱼ, O₁, hO₁, g₁, hg₁, hS₁_eq⟩ := mem_compilerDC_iff.mp hS₁
    obtain ⟨pₖ, O₂, hO₂, g₂, hg₂, hS₂_eq⟩ := mem_compilerDC_iff.mp hS₂
    -- Step 3: intersect Qᵢ with O₁ and O₂ via asymmetric consistency.
    obtain ⟨pₘ, hpₘ⟩ := hb3.inter_nonempty hQᵢ hO₁
    obtain ⟨pₙ, hpₙ⟩ := hb3.inter_nonempty hQᵢ hO₂
    obtain ⟨hpₘQᵢ, hpₘO₁⟩ := Finset.mem_inter.mp hpₘ
    obtain ⟨hpₙQᵢ, hpₙO₂⟩ := Finset.mem_inter.mp hpₙ
    -- Step 4: apply Corollary 4.1 to the inner quorums Aₘ = g₁ pₘ ⊆ S₁ and Bₙ = g₂ pₙ ⊆ S₂.
    have hAₘ_sub : g₁ pₘ ⊆ S₁ := hS₁_eq ▸ Finset.subset_biUnion_of_mem g₁ hpₘO₁
    have hBₙ_sub : g₂ pₙ ⊆ S₂ := hS₂_eq ▸ Finset.subset_biUnion_of_mem g₂ hpₙO₂
    exact not_inter_subset_of_hasDepth_one hb3 (hQᵢ_d1 pₘ hpₘQᵢ) (hQᵢ_d1 pₙ hpₙQᵢ)
      (hg₁ pₘ hpₘO₁) (hg₂ pₙ hpₙO₂)
      ((Finset.inter_subset_inter hAₘ_sub hBₙ_sub).trans hsub)
  available F hF := by
    obtain ⟨pᵢ, hdepth⟩ := mem_depthFailures_iff.mp (Finset.mem_coe.mp hF)
    obtain ⟨_, Qᵢ, hQᵢ, hQᵢ_d1⟩ := hasDepth_succ_iff.mp hdepth
    -- Choose for each p ∈ Qᵢ a local quorum disjoint from F.
    have hex : ∀ p : P, ∃ Qp : Finset P, p ∈ Qᵢ → Qp ∈ (ℚ p).quorums ∧ Disjoint Qp F := by
      intro p
      by_cases hp : p ∈ Qᵢ
      · obtain ⟨_, Qp, hQp, hdisj⟩ := hasDepth_one_iff_exists_disjoint.mp (hQᵢ_d1 p hp)
        exact ⟨Qp, fun _ => ⟨hQp, hdisj⟩⟩
      · exact ⟨∅, fun h => absurd h hp⟩
    choose g hg using hex
    refine ⟨Qᵢ.biUnion g, mem_compilerDC_iff.mpr ⟨pᵢ, Qᵢ, hQᵢ, g, fun p hp => (hg p hp).1, rfl⟩,
      ?_⟩
    refine Finset.disjoint_left.mpr fun x hx => ?_
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (hg p hp).2 hxp

/-- Lemma 4.2 (`lem:d2-compiler-valid`, `main.tex:627-631`): the compiler $\mathcal{DC}$
implements $\mathcal{C}[2]$ on any finite process universe `P`. -/
theorem compilerDC_implements_C2 {P : Type*} [Fintype P] [DecidableEq P] :
    ImplementsCompiler 2 (compilerDC (P := P)) :=
  fun _ hb3 => isSymmetricBQS_compilerDC_depthFailures_two hb3

/-- Universe-polymorphic form of Lemma 4.2 (`lem:d2-compiler-valid`). -/
theorem compilerDC_implements_universal_C2.{u} :
    ImplementsUniversalCompiler.{u} 2 (fun {P} _ _ => compilerDC (P := P)) :=
  fun _ _ _ => compilerDC_implements_C2

/-- Minimizing $\mathcal{DC}(\mathbb{Q})$ additionally enforces the antichain clause of
Definition 2.1 while still implementing $\mathcal{C}[2]$. -/
theorem minimizeQuorums_compilerDC_implements_minimal_C2 {P : Type*} [Fintype P] [DecidableEq P] :
    ImplementsMinimalCompiler 2 (fun ℚ : AsymmetricQuorum P => minimizeQuorums (compilerDC ℚ)) :=
  fun _ hb3 => (isSymmetricBQS_compilerDC_depthFailures_two hb3).toMinimal

/-! ### Lemma 4.4 (`lem:d1-compiler-impossible`): No compiler implements $\mathcal{C}[1]$ -/

/-- The 3-process asymmetric quorum system from the proof of Lemma 4.4 (`main.tex:811-817`):
$\mathcal{Q}_0 = \{\{0, 1\}\}$, $\mathcal{Q}_1 = \{\{1, 2\}\}$, $\mathcal{Q}_2 = \{\{2, 0\}\}$. -/
def threeProcCounterexample : AsymmetricQuorum (Fin 3)
  | 0 => ⟨{{0, 1}}⟩
  | 1 => ⟨{{1, 2}}⟩
  | 2 => ⟨{{2, 0}}⟩

/-- Each local quorum system of `threeProcCounterexample` is a singleton, hence an antichain. -/
theorem isAntichain_threeProcCounterexample (i : Fin 3) :
    IsAntichain (· ⊆ ·) ((threeProcCounterexample i).quorums : Set (Finset (Fin 3))) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hne _
  rw [Finset.mem_coe] at hQ₁ hQ₂
  fin_cases i <;>
    simp only [threeProcCounterexample, Finset.mem_singleton] at hQ₁ hQ₂ <;>
    exact hne (hQ₁.trans hQ₂.symm)

/-- `threeProcCounterexample` satisfies the $B^3$ property (`main.tex:819`). -/
theorem satisfiesB3Quorum_threeProcCounterexample :
    SatisfiesB3Quorum threeProcCounterexample := by
  rw [satisfiesB3Quorum_iff, satisfiesB3_iff]
  intro i j Fᵢ hFᵢ Fⱼ hFⱼ Fᵢⱼ hFᵢⱼ hcov
  have hsingle : ∀ k : Fin 3, canonicalAsymmetricFailProne threeProcCounterexample k =
      {{(k + 2 : Fin 3)}} := by
    intro k
    have hq : ∀ {Q A : Finset (Fin 3)}, (threeProcCounterexample k).quorums = {Q} →
        Finset.univ \ Q = A → canonicalAsymmetricFailProne threeProcCounterexample k = {A} := by
      intro Q A hQ hQA
      ext F
      rw [mem_canonicalAsymmetricFailProne_iff, hQ, Finset.mem_singleton, Finset.mem_singleton]
      constructor
      · intro h
        rw [← hQA, ← h]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      · rintro rfl
        rw [← hQA]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    fin_cases k
    · exact hq rfl (by decide)
    · exact hq rfl (by decide)
    · exact hq rfl (by decide)
  rw [hsingle i] at hFᵢ
  rw [hsingle j] at hFⱼ
  rw [Finset.mem_singleton] at hFᵢ hFⱼ
  subst hFᵢ hFⱼ
  obtain ⟨A, hA, hsubA⟩ := mem_downwardClosure_iff.mp (Finset.mem_inter.mp hFᵢⱼ).1
  rw [hsingle i, Finset.mem_singleton] at hA
  subst hA
  have hsub_pair : ({i + 2} : Finset (Fin 3)) ∪ {j + 2} ∪ Fᵢⱼ ⊆ {i + 2} ∪ {j + 2} :=
    Finset.union_subset (Finset.Subset.refl _) (hsubA.trans Finset.subset_union_left)
  have hcard_le : (({i + 2} : Finset (Fin 3)) ∪ {j + 2}).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (by simp only [Finset.card_singleton]; omega)
  have hcard_univ : 3 ≤ (({i + 2} : Finset (Fin 3)) ∪ {j + 2}).card := by
    have := Finset.card_le_card (hcov.trans hsub_pair)
    simpa only [Finset.card_univ, Fintype.card_fin] using this
  omega

/-- Every singleton fault set lies in $\mathcal{F}[1]$ for `threeProcCounterexample`
(`main.tex:827-833`). -/
theorem singleton_mem_depthFailures_one_threeProcCounterexample (k : Fin 3) :
    ({k} : Finset (Fin 3)) ∈ depthFailures threeProcCounterexample 1 := by
  rw [mem_depthFailures_iff]
  fin_cases k
  · refine ⟨1, hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {1, 2}, by decide, by decide⟩⟩
  · refine ⟨2, hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {2, 0}, by decide, by decide⟩⟩
  · refine ⟨0, hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {0, 1}, by decide, by decide⟩⟩

/-- For `threeProcCounterexample`, $\mathcal{F}[1]$ fails the $Q^3$-condition (`main.tex:839`). -/
theorem not_satisfiesQ3_depthFailures_one_threeProcCounterexample :
    ¬ SatisfiesQ3 (depthFailures threeProcCounterexample 1 : Set (Finset (Fin 3))) := by
  intro hq3
  exact (satisfiesQ3_iff.mp hq3)
    {0} (singleton_mem_depthFailures_one_threeProcCounterexample 0)
    {1} (singleton_mem_depthFailures_one_threeProcCounterexample 1)
    {2} (singleton_mem_depthFailures_one_threeProcCounterexample 2) (by decide)

/-- Direct proof following `main.tex:825-835` (and `lem:canon`): no symmetric Byzantine quorum
system tolerates $\mathcal{F}[1]$ of `threeProcCounterexample`. -/
theorem not_isSymmetricBQS_depthFailures_one_threeProcCounterexample (qs : QuorumSystem (Fin 3)) :
    ¬ IsSymmetricBQS qs (depthFailures threeProcCounterexample 1 : Set (Finset (Fin 3))) :=
  fun hbqs =>
    not_satisfiesQ3_depthFailures_one_threeProcCounterexample (satisfiesQ3_of_isSymmetricBQS hbqs)

/-- Lemma 4.4 (`lem:d1-compiler-impossible`, `main.tex:663-669`): there exists no compiler
implementing $\mathcal{C}[1]$ on `Fin 3`. -/
theorem not_exists_compiler_C1_fin3 :
    ¬ ∃ C : QuorumCompiler (Fin 3), ImplementsCompiler 1 C := by
  rintro ⟨C, hC⟩
  exact not_isSymmetricBQS_depthFailures_one_threeProcCounterexample (C threeProcCounterexample)
    (hC threeProcCounterexample satisfiesB3Quorum_threeProcCounterexample)

/-- Strengthened Lemma 4.4: for every finite process universe `P` with at least 3 processes,
no compiler implements $\mathcal{C}[1]$ on `P`. -/
theorem not_exists_compiler_C1_of_three_le_card {P : Type*} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) :
    ¬ ∃ C : QuorumCompiler P, ImplementsCompiler 1 C := by
  -- Extract three distinct processes p₀, p₁, p₂ ∈ P.
  obtain ⟨s, -, hscard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) hcard
  obtain ⟨p₀, p₁, p₂, h01, h02, h12, -⟩ := Finset.card_eq_three.mp hscard
  -- Embed the 3-process counterexample on {p₀, p₁, p₂}, with Q_p = {univ} elsewhere.
  let ℚ : AsymmetricQuorum P := fun p =>
    if p = p₀ then ⟨{{p₀, p₁}}⟩
    else if p = p₁ then ⟨{{p₁, p₂}}⟩
    else if p = p₂ then ⟨{{p₂, p₀}}⟩
    else ⟨{Finset.univ}⟩
  have hF_char : ∀ p : P, canonicalAsymmetricFailProne ℚ p =
      if p = p₀ then {Finset.univ \ {p₀, p₁}}
      else if p = p₁ then {Finset.univ \ {p₁, p₂}}
      else if p = p₂ then {Finset.univ \ {p₂, p₀}}
      else {∅} := by
    intro p
    ext F
    rw [mem_canonicalAsymmetricFailProne_iff]
    by_cases hp0 : p = p₀
    · simp only [ℚ, hp0, ↓reduceIte, Finset.mem_singleton]
      constructor
      · intro h
        ext x; have hx := Finset.ext_iff.mp h x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        tauto
      · rintro rfl
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    · by_cases hp1 : p = p₁
      · simp only [ℚ, hp1, h01.symm, ↓reduceIte, Finset.mem_singleton]
        constructor
        · intro h
          ext x; have hx := Finset.ext_iff.mp h x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          tauto
        · rintro rfl
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      · by_cases hp2 : p = p₂
        · simp only [ℚ, hp2, h02.symm, h12.symm, ↓reduceIte, Finset.mem_singleton]
          constructor
          · intro h
            ext x; have hx := Finset.ext_iff.mp h x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton] at hx ⊢
            tauto
          · rintro rfl
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        · simp only [ℚ, hp0, hp1, hp2, ↓reduceIte, Finset.mem_singleton]
          constructor
          · intro h
            ext x; have hx := Finset.ext_iff.mp h x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false] at hx ⊢
            exact hx.mpr trivial
          · rintro rfl
            simp only [Finset.sdiff_empty]
  -- Verify B³(ℚ): for every pair (i, j), at least one of p₀, p₁, p₂ avoids Fᵢ ∪ Fⱼ ∪ Fᵢⱼ.
  have hb3 : SatisfiesB3Quorum ℚ := by
    rw [satisfiesB3Quorum_iff, satisfiesB3_iff]
    intro i j Fᵢ hFᵢ Fⱼ hFⱼ Fᵢⱼ hFᵢⱼ hcov
    have hFᵢⱼ_int := Finset.mem_inter.mp hFᵢⱼ
    rw [mem_downwardClosure_iff] at hFᵢⱼ_int
    obtain ⟨⟨A, hA, hsubA⟩, hB'⟩ := hFᵢⱼ_int
    rw [mem_downwardClosure_iff] at hB'
    obtain ⟨B, hB, hsubB⟩ := hB'
    rw [hF_char i] at hFᵢ hA
    rw [hF_char j] at hFⱼ hB
    -- Helper: check each of the 4 × 4 cases for i and j.
    have hnot_cov : ∀ (q : P), q ∉ Fᵢ → q ∉ Fⱼ → (q ∉ A ∨ q ∉ B) → False := by
      intro q hqi hqj hqAB
      have hq := hcov (Finset.mem_univ q)
      simp only [Finset.mem_union] at hq
      rcases hq with (h | h) | h
      · exact hqi h
      · exact hqj h
      · exact hqAB.elim (fun hA' => hA' (hsubA h)) (fun hB' => hB' (hsubB h))
    by_cases hi0 : i = p₀ <;> by_cases hi1 : i = p₁ <;> by_cases hi2 : i = p₂ <;>
      by_cases hj0 : j = p₀ <;> by_cases hj1 : j = p₁ <;> by_cases hj2 : j = p₂ <;>
      simp only [hi0, hi1, hi2, hj0, hj1, hj2, h01.symm, h02.symm, h12.symm,
        ↓reduceIte, Finset.mem_singleton] at hFᵢ hA hFⱼ hB
    all_goals try exact h01 (hi0.symm.trans hi1)
    all_goals try exact h02 (hi0.symm.trans hi2)
    all_goals try exact h12 (hi1.symm.trans hi2)
    all_goals try exact h01 (hj0.symm.trans hj1)
    all_goals try exact h02 (hj0.symm.trans hj2)
    all_goals try exact h12 (hj1.symm.trans hj2)
    all_goals subst hFᵢ hA hFⱼ hB
    -- Remaining 16 cases: pick the witnessing element in {p₀, p₁, p₂}.
    · exact hnot_cov p₀ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₁ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₀ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₀ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₁ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₁ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₂ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₁ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₀ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₂ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₂ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₂ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₀ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₁ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₂ (by simp) (by simp) (Or.inl (by simp))
    · exact hnot_cov p₀ (by simp) (by simp) (Or.inl (by simp))
  -- Show the three complements lie in ℱ[1] and cover Finset.univ, violating Q³(ℱ[1]).
  have hmem0 : Finset.univ \ {p₀, p₁} ∈ depthFailures ℚ 1 := by
    rw [mem_depthFailures_iff]
    refine ⟨p₀, hasDepth_one_iff_exists_disjoint.mpr ⟨by simp, {p₀, p₁}, ?_, ?_⟩⟩
    · simp only [ℚ, ↓reduceIte, Finset.mem_singleton]
    · exact Finset.sdiff_disjoint.symm
  have hmem1 : Finset.univ \ {p₁, p₂} ∈ depthFailures ℚ 1 := by
    rw [mem_depthFailures_iff]
    refine ⟨p₁, hasDepth_one_iff_exists_disjoint.mpr ⟨by simp, {p₁, p₂}, ?_, ?_⟩⟩
    · simp only [ℚ, h01.symm, ↓reduceIte, Finset.mem_singleton]
    · exact Finset.sdiff_disjoint.symm
  have hmem2 : Finset.univ \ {p₂, p₀} ∈ depthFailures ℚ 1 := by
    rw [mem_depthFailures_iff]
    refine ⟨p₂, hasDepth_one_iff_exists_disjoint.mpr ⟨by simp, {p₂, p₀}, ?_, ?_⟩⟩
    · simp only [ℚ, h02.symm, h12.symm, ↓reduceIte, Finset.mem_singleton]
    · exact Finset.sdiff_disjoint.symm
  rintro ⟨C, hC⟩
  have hq3 := satisfiesQ3_of_isSymmetricBQS (hC ℚ hb3)
  apply (satisfiesQ3_iff.mp hq3) (Finset.univ \ {p₀, p₁}) hmem0 (Finset.univ \ {p₁, p₂}) hmem1
    (Finset.univ \ {p₂, p₀}) hmem2
  intro x _
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  by_cases hx0 : x = p₀
  · exact Or.inl (Or.inr ⟨hx0 ▸ h01, hx0 ▸ h02⟩)
  · by_cases hx1 : x = p₁
    · exact Or.inr ⟨hx1 ▸ h12, hx1 ▸ h01.symm⟩
    · exact Or.inl (Or.inl ⟨hx0, hx1⟩)

/-- Universe-polymorphic form of Lemma 4.4 (`lem:d1-compiler-impossible`): no universal compiler
implements $\mathcal{C}[1]$. -/
theorem not_exists_universal_compiler_C1.{u} :
    ¬ ∃ C : ∀ {P : Type u} [Fintype P] [DecidableEq P], QuorumCompiler P,
        ImplementsUniversalCompiler.{u} 1 C := by
  rintro ⟨C, hC⟩
  have hcard : 3 ≤ Fintype.card (ULift.{u} (Fin 3)) := by
    simp only [Fintype.card_ulift, Fintype.card_fin, le_refl]
  exact not_exists_compiler_C1_of_three_le_card hcard
    ⟨C (P := ULift.{u} (Fin 3)), hC (ULift.{u} (Fin 3))⟩

/-- Sharpness converse to Lemma 4.4: when `Fintype.card P ≤ 2`, a compiler implementing
$\mathcal{C}[1]$ does exist (the canonical quorum system of $\mathcal{F}[1]$). -/
theorem exists_compiler_C1_of_card_le_two {P : Type*} [Fintype P] [DecidableEq P]
    (hcard : Fintype.card P ≤ 2) :
    ∃ C : QuorumCompiler P, ImplementsCompiler 1 C := by
  refine ⟨fun ℚ => canonicalQuorum (depthFailures ℚ 1), fun ℚ hb3 => ?_⟩
  apply isSymmetricBQS_canonicalQuorum_of_satisfiesQ3
  rw [satisfiesQ3_iff]
  intro F₁ hF₁ F₂ hF₂ F₃ hF₃ hcov
  -- Every F ∈ ℱ[1] has a correct process p ∉ F, so F.card < |P| ≤ 2, hence F.card ≤ 1.
  have hlt : ∀ F ∈ depthFailures ℚ 1, F.card < Fintype.card P := by
    intro F hF
    obtain ⟨p, hp⟩ := mem_depthFailures_iff.mp hF
    have hssub : F ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h =>
      hp.correct (h ▸ Finset.mem_univ p)
    exact Finset.card_lt_card hssub
  -- If two distinct singletons {a}, {b} both lie in ℱ[1], then P = {a, b} and B³ fails.
  have hno_two_singletons : ∀ {a b : P}, a ≠ b →
      ({a} : Finset P) ∈ depthFailures ℚ 1 → ({b} : Finset P) ∈ depthFailures ℚ 1 → False := by
    intro a b hab ha hb
    obtain ⟨pₐ, hpₐ⟩ := mem_depthFailures_iff.mp ha
    obtain ⟨p_b, hp_b⟩ := mem_depthFailures_iff.mp hb
    obtain ⟨_, Qₐ, hQₐ, hdisjₐ⟩ := hasDepth_one_iff_exists_disjoint.mp hpₐ
    obtain ⟨_, Q_b, hQ_b, hdisj_b⟩ := hasDepth_one_iff_exists_disjoint.mp hp_b
    have haF : a ∈ Finset.univ \ Qₐ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
        Finset.disjoint_right.mp hdisjₐ (Finset.mem_singleton_self a)⟩
    have hbF : b ∈ Finset.univ \ Q_b :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ b,
        Finset.disjoint_right.mp hdisj_b (Finset.mem_singleton_self b)⟩
    have hFₐ : Finset.univ \ Qₐ ∈ canonicalAsymmetricFailProne ℚ pₐ :=
      sdiff_mem_canonicalAsymmetricFailProne hQₐ
    have hF_b : Finset.univ \ Q_b ∈ canonicalAsymmetricFailProne ℚ p_b :=
      sdiff_mem_canonicalAsymmetricFailProne hQ_b
    have hemp : ∅ ∈ downwardClosure (canonicalAsymmetricFailProne ℚ pₐ) ∩
        downwardClosure (canonicalAsymmetricFailProne ℚ p_b) :=
      Finset.mem_inter.mpr
        ⟨empty_mem_downwardClosure_iff.mpr ⟨_, hFₐ⟩,
         empty_mem_downwardClosure_iff.mpr ⟨_, hF_b⟩⟩
    apply (satisfiesB3_iff.mp (satisfiesB3Quorum_iff.mp hb3)) pₐ p_b _ hFₐ _ hF_b ∅ hemp
    intro x _
    have hpair : ({a, b} : Finset P) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hab]
      have hle : ({a, b} : Finset P).card ≤ Fintype.card P := Finset.card_le_univ _
      rw [Finset.card_pair hab] at hle
      omega
    have hxab : x ∈ ({a, b} : Finset P) := hpair.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
    rcases hxab with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ haF)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hbF)
  -- Check cases on Fintype.card P ≤ 2.
  have hpos : 0 < Fintype.card P := by
    obtain ⟨p, _⟩ := mem_depthFailures_iff.mp (Finset.mem_coe.mp hF₁)
    exact Fintype.card_pos_iff.mpr ⟨p⟩
  have hmem_one_pt : ∀ (x y : P), x ∈ F₁ ∪ F₂ ∪ F₃ → y ∈ F₁ ∪ F₂ ∪ F₃ → x = y := by
    intro x y hx hy
    by_contra hxy
    have hsing : ∀ z, z ∈ F₁ ∪ F₂ ∪ F₃ → ({z} : Finset P) ∈ depthFailures ℚ 1 := by
      intro z hz
      simp only [Finset.mem_union] at hz
      rcases hz with (hz₁ | hz₂) | hz₃
      · exact mem_depthFailures_of_subset (Finset.singleton_subset_iff.mpr hz₁)
          (Finset.mem_coe.mp hF₁)
      · exact mem_depthFailures_of_subset (Finset.singleton_subset_iff.mpr hz₂)
          (Finset.mem_coe.mp hF₂)
      · exact mem_depthFailures_of_subset (Finset.singleton_subset_iff.mpr hz₃)
          (Finset.mem_coe.mp hF₃)
    exact hno_two_singletons hxy (hsing x hx) (hsing y hy)
  -- Therefore F₁ ∪ F₂ ∪ F₃ has cardinality at most 1; yet Finset.univ ⊆ F₁ ∪ F₂ ∪ F₃.
  have hsub1 : (F₁ ∪ F₂ ∪ F₃).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy => hmem_one_pt x y hx hy
  have huniv_le : Fintype.card P ≤ 1 :=
    (Finset.card_le_card hcov).trans hsub1
  have hlt1 : F₁.card = 0 := Nat.lt_one_iff.mp ((hlt F₁ (Finset.mem_coe.mp hF₁)).trans_le huniv_le)
  have hlt2 : F₂.card = 0 := Nat.lt_one_iff.mp ((hlt F₂ (Finset.mem_coe.mp hF₂)).trans_le huniv_le)
  have hlt3 : F₃.card = 0 := Nat.lt_one_iff.mp ((hlt F₃ (Finset.mem_coe.mp hF₃)).trans_le huniv_le)
  rw [Finset.card_eq_zero.mp hlt1, Finset.card_eq_zero.mp hlt2, Finset.card_eq_zero.mp hlt3] at hcov
  simp only [Finset.union_empty, Finset.subset_empty] at hcov
  have : Fintype.card P = 0 := by rw [← Finset.card_univ, hcov, Finset.card_empty]
  omega

/-! ### Section 5.1 (`sec:compiler-cost`): On-the-fly quorum inclusion check -/

/-- Step 1 of the on-the-fly inclusion check (`main.tex:691`): the set `M'` of all parties
`p ∈ P` possessing a local quorum fully contained in `M`. -/
def filterParties {P : Type*} [Fintype P] [DecidableEq P]
    (ℚ : AsymmetricQuorum P) (M : Finset P) : Finset P :=
  Finset.univ.filter fun p => ∃ Q ∈ (ℚ p).quorums, Q ⊆ M

/-- Membership characterization for `filterParties`. -/
theorem mem_filterParties_iff {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {M : Finset P} {p : P} :
    p ∈ filterParties ℚ M ↔ ∃ Q ∈ (ℚ p).quorums, Q ⊆ M := by
  simp only [filterParties, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Step 2 of the on-the-fly inclusion check (`main.tex:692`): checks whether some party `p ∈ P`
has an originating quorum `Q ∈ (ℚ p).quorums` contained in `filterParties ℚ M`. -/
def onTheFlyHasCompiledQuorum {P : Type*} [Fintype P] [DecidableEq P]
    (ℚ : AsymmetricQuorum P) (M : Finset P) : Prop :=
  ∃ p : P, ∃ Q ∈ (ℚ p).quorums, Q ⊆ filterParties ℚ M

/-- Exactness of the two-step on-the-fly inclusion check (Section 5.1, `main.tex:689-696`):
`M` contains a compiled quorum from `compilerDC ℚ` if and only if `onTheFlyHasCompiledQuorum ℚ M`
holds. -/
theorem onTheFlyHasCompiledQuorum_iff {P : Type*} [Fintype P] [DecidableEq P]
    {ℚ : AsymmetricQuorum P} {M : Finset P} :
    onTheFlyHasCompiledQuorum ℚ M ↔ ∃ S ∈ (compilerDC ℚ).quorums, S ⊆ M := by
  constructor
  · rintro ⟨i, Q, hQ, hQM'⟩
    have hex : ∀ p : P, ∃ Qp : Finset P, p ∈ Q → Qp ∈ (ℚ p).quorums ∧ Qp ⊆ M := by
      intro p
      by_cases hp : p ∈ Q
      · obtain ⟨Qp, hQp, hQpM⟩ := mem_filterParties_iff.mp (hQM' hp)
        exact ⟨Qp, fun _ => ⟨hQp, hQpM⟩⟩
      · exact ⟨∅, fun h => absurd h hp⟩
    choose g hg using hex
    refine ⟨Q.biUnion g, mem_compilerDC_iff.mpr ⟨i, Q, hQ, g, fun p hp => (hg p hp).1, rfl⟩, ?_⟩
    exact Finset.biUnion_subset.mpr fun p hp => (hg p hp).2
  · rintro ⟨S, hS, hSM⟩
    obtain ⟨i, Q, hQ, g, hg, rfl⟩ := mem_compilerDC_iff.mp hS
    refine ⟨i, Q, hQ, fun p hp => mem_filterParties_iff.mpr ⟨g p, hg p hp, ?_⟩⟩
    exact (Finset.subset_biUnion_of_mem g hp).trans hSM

/-- Oracle-instrumented two-step evaluator modeling single-party quorum-inclusion queries
`(party, candidateSet)`: given a list `procs` enumerating `P` and a single-party quorum-inclusion
oracle `oracle : P → Finset P → Bool`, returns `(result, queryTrace)` recording every oracle call
made (`main.tex:690-696`). -/
def onTheFlyEval {P : Type*} [DecidableEq P] (procs : List P)
    (oracle : P → Finset P → Bool) (M : Finset P) : Bool × List (P × Finset P) :=
  let step1Queries := procs.map fun p => (p, M)
  let M' : Finset P := (procs.filter fun p => oracle p M).toFinset
  let step2Queries := procs.map fun p => (p, M')
  let found := procs.any fun p => oracle p M'
  (found, step1Queries ++ step2Queries)

/-- Correctness and exact `2n` query bound of the two-step on-the-fly procedure
(Section 5.1, `main.tex:696`). -/
theorem onTheFlyEval_spec {P : Type*} [Fintype P] [DecidableEq P]
    (ℚ : AsymmetricQuorum P) (M : Finset P)
    {procs : List P} (hnd : procs.Nodup) (hmem : ∀ p : P, p ∈ procs) :
    let oracle : P → Finset P → Bool := fun p S => decide (∃ Q ∈ (ℚ p).quorums, Q ⊆ S)
    let res := onTheFlyEval procs oracle M
    (res.1 = true ↔ ∃ S ∈ (compilerDC ℚ).quorums, S ⊆ M) ∧
      res.2.length = 2 * Fintype.card P := by
  intro oracle res
  have hM' : (procs.filter fun p => oracle p M).toFinset = filterParties ℚ M := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, hmem p, true_and, oracle, decide_eq_true_eq,
      mem_filterParties_iff]
  constructor
  · rw [← onTheFlyHasCompiledQuorum_iff]
    simp only [res, onTheFlyEval, List.any_eq_true, hM', oracle, decide_eq_true_eq,
      onTheFlyHasCompiledQuorum]
    constructor
    · rintro ⟨p, _, Q, hQ, hQM'⟩
      exact ⟨p, Q, hQ, hQM'⟩
    · rintro ⟨p, Q, hQ, hQM'⟩
      exact ⟨p, hmem p, Q, hQ, hQM'⟩
  · have hlen : procs.length = Fintype.card P := by
      have hto : procs.toFinset = Finset.univ := by
        ext p
        simp only [List.mem_toFinset, Finset.mem_univ, hmem p]
      rw [← Finset.card_univ, ← hto, List.toFinset_card_of_nodup hnd]
    simp only [res, onTheFlyEval, List.length_append, List.length_map, hlen]
    omega

/-! ### Formalization-note witnesses (counterexamples to boundary slips) -/

/-- Witness showing that `compilerDC` produces non-minimal supersets even on the canonical
3-of-4 threshold symmetric quorum system (whose local quorum systems are antichains), so raw
`compilerDC` satisfies Consistency and Availability (Definition 4.2) while `minimizeQuorums` is
needed if the antichain clause of Definition 2.1 is enforced. -/
theorem compilerDC_not_antichain_fin4 :
    let qs : QuorumSystem (Fin 4) := ⟨Finset.univ.powerset.filter fun Q => Q.card = 3⟩
    let ℚ : AsymmetricQuorum (Fin 4) := fun _ => qs
    (∀ i : Fin 4, IsAntichain (· ⊆ ·) ((ℚ i).quorums : Set (Finset (Fin 4)))) ∧
      SatisfiesB3Quorum ℚ ∧
      ¬ IsAntichain (· ⊆ ·) ((compilerDC ℚ).quorums : Set (Finset (Fin 4))) := by
  intro qs ℚ
  refine ⟨?_, ?_, ?_⟩
  · intro _ Q₁ hQ₁ Q₂ hQ₂ hne hsub
    rw [Finset.mem_coe] at hQ₁ hQ₂
    simp only [ℚ, qs, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and] at hQ₁ hQ₂
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  · rw [satisfiesB3Quorum_iff, satisfiesB3_iff]
    intro i j Fᵢ hFᵢ Fⱼ hFⱼ Fᵢⱼ hFᵢⱼ hcov
    have hcard_le1 : ∀ k F, F ∈ canonicalAsymmetricFailProne ℚ k → F.card ≤ 1 := by
      intro k F hF
      rw [mem_canonicalAsymmetricFailProne_iff] at hF
      simp only [ℚ, qs, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF
      have hcompl : (Finset.univ \ F).card + F.card = 4 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
        simpa only [Finset.card_univ, Fintype.card_fin] using this
      omega
    have h1 := hcard_le1 i Fᵢ hFᵢ
    have h2 := hcard_le1 j Fⱼ hFⱼ
    obtain ⟨A, hA, hsubA⟩ := mem_downwardClosure_iff.mp (Finset.mem_inter.mp hFᵢⱼ).1
    have h3 : Fᵢⱼ.card ≤ 1 := (Finset.card_le_card hsubA).trans (hcard_le1 i A hA)
    have hu : (Fᵢ ∪ Fⱼ ∪ Fᵢⱼ).card ≤ 3 := by
      calc (Fᵢ ∪ Fⱼ ∪ Fᵢⱼ).card
          ≤ (Fᵢ ∪ Fⱼ).card + Fᵢⱼ.card := Finset.card_union_le _ _
        _ ≤ Fᵢ.card + Fⱼ.card + Fᵢⱼ.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 3 := by omega
    have h4 : 4 ≤ (Fᵢ ∪ Fⱼ ∪ Fᵢⱼ).card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hcov
    omega
  · intro hanti
    have hq012 : ({0, 1, 2} : Finset (Fin 4)) ∈ qs.quorums := by
      simp only [qs, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      decide
    have hq013 : ({0, 1, 3} : Finset (Fin 4)) ∈ qs.quorums := by
      simp only [qs, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      decide
    have hmem3 : ({0, 1, 2} : Finset (Fin 4)) ∈ (compilerDC ℚ).quorums := by
      rw [mem_compilerDC_iff]
      refine ⟨0, {0, 1, 2}, hq012, fun _ => {0, 1, 2}, fun _ _ => hq012, ?_⟩
      decide
    have hmem4 : (Finset.univ : Finset (Fin 4)) ∈ (compilerDC ℚ).quorums := by
      rw [mem_compilerDC_iff]
      refine ⟨0, {0, 1, 2}, hq012,
        fun p => if p = 0 then {0, 1, 3} else {0, 1, 2},
        fun p _ => by
          dsimp only [ℚ]
          split_ifs
          · exact hq013
          · exact hq012, ?_⟩
      decide
    exact hanti hmem3 hmem4 (by decide) (by decide)

/-- Witness showing that the standing canonical assumption (`main.tex:427`) is essential for
Lemma 4.1, Lemma 4.2, Lemma 4.3, and Corollary 4.1: on `Fin 3`, the non-canonical asymmetric BQS
`ℚ_i = {{0,1}, {1,2}, {0,2}}` for the $B^3$-satisfying fail-prone system `𝔽_i = {∅}` fails
$Q^3(\overline{\mathcal{DC}(\mathbb{Q})})$ and Corollary 4.1. -/
theorem not_satisfiesQ3_compilerDC_of_noncanonical :
    let 𝔽 : AsymmetricFailProne (Fin 3) := fun _ => {∅}
    let ℚ : AsymmetricQuorum (Fin 3) := fun _ => ⟨{{0, 1}, {1, 2}, {0, 2}}⟩
    SatisfiesB3 𝔽 ∧ IsAsymmetricBQS ℚ 𝔽 ∧
      ¬ SatisfiesQ3 (canonicalFailProne (compilerDC ℚ) : Set (Finset (Fin 3))) := by
  intro 𝔽 ℚ
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesB3_iff]
    intro i j Fᵢ hFᵢ Fⱼ hFⱼ Fᵢⱼ hFᵢⱼ hcov
    rw [Finset.mem_singleton] at hFᵢ hFⱼ
    subst hFᵢ hFⱼ
    obtain ⟨A, hA, hsubA⟩ := mem_downwardClosure_iff.mp (Finset.mem_inter.mp hFᵢⱼ).1
    rw [Finset.mem_singleton] at hA
    subst hA
    rw [Finset.subset_empty.mp hsubA] at hcov
    exact absurd (hcov (Finset.mem_univ (0 : Fin 3))) (by decide)
  · refine ⟨isAsymmetricConsistentFor_iff.mpr fun i j Qᵢ hQᵢ Qⱼ hQⱼ Fᵢⱼ hFᵢⱼ hsub => ?_,
      isAsymmetricAvailableFor_iff.mpr fun i F hF => ?_⟩
    · obtain ⟨A, hA, hsubA⟩ := mem_downwardClosure_iff.mp (Finset.mem_inter.mp hFᵢⱼ).1
      rw [Finset.mem_singleton] at hA
      subst hA
      rw [Finset.subset_empty.mp hsubA] at hsub
      have hinter : ∀ Q₁ ∈ (ℚ i).quorums, ∀ Q₂ ∈ (ℚ j).quorums, (Q₁ ∩ Q₂).Nonempty := by
        decide
      obtain ⟨x, hx⟩ := hinter Qᵢ hQᵢ Qⱼ hQⱼ
      exact Finset.notMem_empty x (hsub hx)
    · simp only [𝔽, Finset.mem_coe, Finset.mem_singleton] at hF
      subst hF
      exact ⟨{0, 1}, by decide, Finset.disjoint_empty_right _⟩
  · intro hq3
    have hmem : ∀ Q ∈ ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}} : Finset (Finset (Fin 3))),
        Q ∈ (compilerDC ℚ).quorums := by
      intro Q hQ
      rw [mem_compilerDC_iff]
      refine ⟨0, Q, hQ, fun _ => Q, fun _ _ => hQ, ?_⟩
      ext x
      simp only [Finset.mem_biUnion]
      exact ⟨fun hx => ⟨x, hx, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
    have hN0 : ({2} : Finset (Fin 3)) ∈ canonicalFailProne (compilerDC ℚ) := by
      rw [mem_canonicalFailProne_iff]
      exact hmem {0, 1} (by decide)
    have hN1 : ({0} : Finset (Fin 3)) ∈ canonicalFailProne (compilerDC ℚ) := by
      rw [mem_canonicalFailProne_iff]
      exact hmem {1, 2} (by decide)
    have hN2 : ({1} : Finset (Fin 3)) ∈ canonicalFailProne (compilerDC ℚ) := by
      rw [mem_canonicalFailProne_iff]
      exact hmem {0, 2} (by decide)
    exact (satisfiesQ3_iff.mp hq3) {2} hN0 {0} hN1 {1} hN2 (by decide)

/-- Counterexample to the literal `$M' \subseteq M$` slip in Section 5.1 (`main.tex:691`):
on a 4-process canonical $B^3$-satisfying asymmetric quorum system (where every local quorum system
is a singleton antichain), `M = {0, 1, 2}` contains a compiled quorum in `compilerDC ℚ`, yet
`filterParties ℚ M = {1, 2, 3} ⊈ M`, and restricting `M'` to `filterParties ℚ M ∩ M` fails to
detect any originating quorum. -/
theorem restrictedFilterParties_incomplete :
    let ℚ : AsymmetricQuorum (Fin 4) := fun p =>
      if p = 0 then ⟨{{1, 2, 3}}⟩ else ⟨{{0, 1, 2}}⟩
    let M : Finset (Fin 4) := {0, 1, 2}
    SatisfiesB3Quorum ℚ ∧
      (∃ S ∈ (compilerDC ℚ).quorums, S ⊆ M) ∧
      ¬ (filterParties ℚ M ⊆ M) ∧
      ¬ (∃ p : Fin 4, ∃ Q ∈ (ℚ p).quorums, Q ⊆ filterParties ℚ M ∩ M) := by
  intro ℚ M
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [satisfiesB3Quorum_iff, satisfiesB3_iff]
    intro i j Fᵢ hFᵢ Fⱼ hFⱼ Fᵢⱼ hFᵢⱼ hcov
    have hno1 : ∀ k F, F ∈ canonicalAsymmetricFailProne ℚ k → (1 : Fin 4) ∉ F := by
      intro k F hFk
      rw [mem_canonicalAsymmetricFailProne_iff] at hFk
      by_cases hk : k = 0
      · simp only [ℚ, hk, ↓reduceIte, Finset.mem_singleton] at hFk
        have h1mem : (1 : Fin 4) ∈ Finset.univ \ F :=
          hFk ▸ (by decide : (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)))
        exact (Finset.mem_sdiff.mp h1mem).2
      · simp only [ℚ, hk, ↓reduceIte, Finset.mem_singleton] at hFk
        have h1mem : (1 : Fin 4) ∈ Finset.univ \ F :=
          hFk ▸ (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))
        exact (Finset.mem_sdiff.mp h1mem).2
    have h1 := hcov (Finset.mem_univ (1 : Fin 4))
    obtain ⟨A, hA, hsubA⟩ := mem_downwardClosure_iff.mp (Finset.mem_inter.mp hFᵢⱼ).1
    simp only [Finset.mem_union] at h1
    rcases h1 with (h | h) | h
    · exact hno1 i Fᵢ hFᵢ h
    · exact hno1 j Fⱼ hFⱼ h
    · exact hno1 i A hA (hsubA h)
  · refine ⟨M, mem_compilerDC_iff.mpr ⟨0, {1, 2, 3}, by decide, fun _ => M, ?_, ?_⟩,
      Finset.Subset.refl M⟩
    · intro p hp
      have hne : p ≠ 0 := by
        intro h; subst h; exact absurd hp (by decide)
      simp only [ℚ, hne, ↓reduceIte, Finset.mem_singleton, M]
    · decide
  · intro hsub
    have h3 : (3 : Fin 4) ∈ filterParties ℚ M :=
      mem_filterParties_iff.mpr ⟨M, by decide, Finset.Subset.refl M⟩
    exact absurd (hsub h3) (by decide)
  · rintro ⟨p, Q, hQ, hQsub⟩
    have hsubM : Q ⊆ M := hQsub.trans Finset.inter_subset_right
    have h0_not : (0 : Fin 4) ∉ filterParties ℚ M := by
      rw [mem_filterParties_iff]
      rintro ⟨Q₀, hQ₀, hQ₀M⟩
      have heq : Q₀ = {1, 2, 3} := by
        simpa only [ℚ, ↓reduceIte, Finset.mem_singleton] using hQ₀
      subst heq
      exact absurd (hQ₀M (by decide : (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)))) (by decide)
    by_cases hp : p = 0
    · subst hp
      have heq : Q = {1, 2, 3} := by
        simpa only [ℚ, ↓reduceIte, Finset.mem_singleton] using hQ
      subst heq
      exact absurd (hsubM (by decide : (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)))) (by decide)
    · have heq : Q = M := by
        simpa only [ℚ, hp, ↓reduceIte, Finset.mem_singleton] using hQ
      subst heq
      exact h0_not (Finset.mem_inter.mp (hQsub (by decide : (0 : Fin 4) ∈ M))).1

end Papers.arxiv_2607_04887
