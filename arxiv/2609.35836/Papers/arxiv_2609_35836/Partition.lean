module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sichen Wang, "A Tight Fractional Version of Generalized Tuza's Conjecture", arXiv:2609.35836,
https://arxiv.org/abs/2609.35836. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2609_35836/README.md. -/

public import Papers.arxiv_2609_35836.FractionalDuality

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Edge Partition and Global Counting Inequality

This module formalizes the edge partition $H \setminus M = P \sqcup R$, the fiber decomposition
$P = \bigsqcup_{e \in M} P_e$, the $(r - 1)$-subset family $\mathcal{S}$ of cardinality $r\nu$,
and the counting inequality $r\,y(M) + y(P) + 2\,y(R) \le r\,\nu(H)$ relative to a maximum
$(r - 1)$-matching $M$.

## Main declarations

- `Papers.arxiv_2609_35836.sharedCodimOneEdges`: edges in $M$ sharing $r - 1$ vertices with a
  given edge $f$.
- `Papers.arxiv_2609_35836.uniqueOverlapEdges`,
  `Papers.arxiv_2609_35836.multiOverlapEdges`,
  `Papers.arxiv_2609_35836.uniqueOverlapFiber`: the sets $P$, $R$, and $P_e$ ($e \in M$).
- `Papers.arxiv_2609_35836.codimOneSubsets`,
  `Papers.arxiv_2609_35836.card_codimOneSubsets_eq`: the family $\mathcal{S}$ of
  $(r - 1)$-subsets of edges of $M$ and its cardinality $|\mathcal{S}| = r\,\nu(H)$.
- `Papers.arxiv_2609_35836.count_ineq_of_isMaxCodimOneMatching`: the global counting inequality
  $r\,y(M) + y(P) + 2\,y(R) \le r\,\nu(H)$ for $1 \le r$.

## Source correspondence

- `fractional-tuza.tex` (`arXiv:2609.35836`):
  - Partition, fiber decomposition, $|\mathcal{S}| = r\nu$, and Equation `(1)` (`\label{eq:count}`,
    lines 47–51): `sharedCodimOneEdges`, `uniqueOverlapEdges`, `multiOverlapEdges`,
    `uniqueOverlapFiber`, `codimOneSubsets`, `card_codimOneSubsets_eq`,
    `sum_edges_eq_sum_matching_add_unique_add_multi`, `sum_uniqueOverlapEdges_eq_sum_fibers`,
    `count_ineq_of_isMaxCodimOneMatching`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35836

open Finset
open TauCeti (UniformHypergraph)

section PartitionAndCounting

variable {r : ℕ} {V : Type*}

/-- The edges of `M` that share `r - 1` vertices with `f`. -/
noncomputable def sharedCodimOneEdges
    (r : ℕ) (M : Finset (Finset V)) (f : Finset V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun e ↦ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e ∧ s ⊆ f)
    (Classical.decPred _) M

/-- Definitional unfolding of `sharedCodimOneEdges`. -/
lemma sharedCodimOneEdges_def (r : ℕ) (M : Finset (Finset V)) (f : Finset V) :
    sharedCodimOneEdges r M f =
      @Finset.filter (Finset V) (fun e ↦ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e ∧ s ⊆ f)
        (Classical.decPred _) M := by rfl

/-- Membership characterization for `sharedCodimOneEdges`. -/
@[simp, grind =]
theorem mem_sharedCodimOneEdges_iff {r : ℕ} {M : Finset (Finset V)} {e f : Finset V} :
    e ∈ sharedCodimOneEdges r M f ↔
      e ∈ M ∧ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e ∧ s ⊆ f := by
  classical
  rw [sharedCodimOneEdges_def]
  simp

/-- The edges `P` outside `M` that share `r - 1` vertices with a unique edge of `M`. -/
noncomputable def uniqueOverlapEdges (H : UniformHypergraph r V)
    (M : Finset (Finset V)) : Finset (Finset V) :=
  let _ := Classical.decEq V
  @Finset.filter (Finset V) (fun f ↦ (sharedCodimOneEdges r M f).card = 1)
    (Classical.decPred _) (H.edges \ M)

/-- Definitional unfolding of `uniqueOverlapEdges`. -/
lemma uniqueOverlapEdges_def (H : UniformHypergraph r V) (M : Finset (Finset V)) :
    uniqueOverlapEdges H M =
      let _ := Classical.decEq V
      @Finset.filter (Finset V) (fun f ↦ (sharedCodimOneEdges r M f).card = 1)
        (Classical.decPred _) (H.edges \ M) := by rfl

/-- Membership characterization for `uniqueOverlapEdges`. -/
@[simp, grind =]
theorem mem_uniqueOverlapEdges_iff {H : UniformHypergraph r V}
    {M : Finset (Finset V)} {f : Finset V} :
    f ∈ uniqueOverlapEdges H M ↔
      f ∈ H.edges ∧ f ∉ M ∧ (sharedCodimOneEdges r M f).card = 1 := by
  classical
  rw [uniqueOverlapEdges_def]
  simp [and_assoc]

/-- The edges `R` outside `M` not in `P` (sharing `r - 1` vertices with at least two edges of `M`
when `M` is maximal). -/
noncomputable def multiOverlapEdges (H : UniformHypergraph r V)
    (M : Finset (Finset V)) : Finset (Finset V) :=
  let _ := Classical.decEq V
  (H.edges \ M) \ uniqueOverlapEdges H M

/-- Definitional unfolding of `multiOverlapEdges`. -/
lemma multiOverlapEdges_def (H : UniformHypergraph r V) (M : Finset (Finset V)) :
    multiOverlapEdges H M =
      let _ := Classical.decEq V
      (H.edges \ M) \ uniqueOverlapEdges H M := by rfl

/-- Membership characterization for `multiOverlapEdges`. -/
@[simp, grind =]
theorem mem_multiOverlapEdges_iff {H : UniformHypergraph r V}
    {M : Finset (Finset V)} {f : Finset V} :
    f ∈ multiOverlapEdges H M ↔
      f ∈ H.edges ∧ f ∉ M ∧ (sharedCodimOneEdges r M f).card ≠ 1 := by
  classical
  rw [multiOverlapEdges_def, Finset.mem_sdiff, Finset.mem_sdiff, mem_uniqueOverlapEdges_iff,
    and_assoc]
  exact and_congr_right fun hfH ↦ and_congr_right fun hfM ↦ by simp [hfH, hfM]

/-- For a maximum-size $(r - 1)$-matching `M`, every edge `f ∈ R` shares `r - 1` vertices with at
least two edges of `M`. -/
theorem mem_multiOverlapEdges_iff_two_le {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : IsCodimOneMatching H M)
    (hMcard : M.card = codimOneMatchingNum H) {f : Finset V} :
    f ∈ multiOverlapEdges H M ↔
      f ∈ H.edges ∧ f ∉ M ∧ 2 ≤ (sharedCodimOneEdges r M f).card := by
  classical
  rw [mem_multiOverlapEdges_iff]
  refine and_congr_right fun hfH ↦ and_congr_right fun hfM ↦ ⟨fun hne1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hmax : ∀ M' : Finset (Finset V), IsCodimOneMatching H M' → M ⊆ M' → M' = M := by
      intro M' hM' hsub
      have hle := hM'.card_le_codimOneMatchingNum
      rw [← hMcard] at hle
      exact (Finset.eq_of_subset_of_card_le hsub hle).symm
    obtain ⟨e, heM, s, hscard, hse, hsf⟩ :=
      exists_subset_of_isMaximalCodimOneMatching hM hmax hfH
    have hpos : 0 < (sharedCodimOneEdges r M f).card :=
      Finset.card_pos.mpr ⟨e, mem_sharedCodimOneEdges_iff.mpr ⟨heM, s, hscard, hse, hsf⟩⟩
    omega
  · omega

/-- The fiber `P_e` of edges in `P` that share `r - 1` vertices with `e ∈ M`. -/
noncomputable def uniqueOverlapFiber (H : UniformHypergraph r V)
    (M : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun f ↦ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e ∧ s ⊆ f)
    (Classical.decPred _) (uniqueOverlapEdges H M)

/-- Definitional unfolding of `uniqueOverlapFiber`. -/
lemma uniqueOverlapFiber_def (H : UniformHypergraph r V)
    (M : Finset (Finset V)) (e : Finset V) :
    uniqueOverlapFiber H M e =
      @Finset.filter (Finset V) (fun f ↦ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e ∧ s ⊆ f)
        (Classical.decPred _) (uniqueOverlapEdges H M) := by rfl

/-- Membership characterization for `uniqueOverlapFiber`. -/
@[simp, grind =]
theorem mem_uniqueOverlapFiber_iff {H : UniformHypergraph r V}
    {M : Finset (Finset V)} {e f : Finset V} :
    f ∈ uniqueOverlapFiber H M e ↔
      f ∈ uniqueOverlapEdges H M ∧ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e ∧ s ⊆ f := by
  classical
  simp [uniqueOverlapFiber_def]

/-- `M` and `P` are disjoint. -/
theorem disjoint_matching_uniqueOverlapEdges (H : UniformHypergraph r V)
    (M : Finset (Finset V)) : Disjoint M (uniqueOverlapEdges H M) := by
  rw [Finset.disjoint_left]
  intro f hfM hfP
  exact (mem_uniqueOverlapEdges_iff.mp hfP).2.1 hfM

/-- `M` and `R` are disjoint. -/
theorem disjoint_matching_multiOverlapEdges (H : UniformHypergraph r V)
    (M : Finset (Finset V)) : Disjoint M (multiOverlapEdges H M) := by
  rw [Finset.disjoint_left]
  intro f hfM hfR
  exact (mem_multiOverlapEdges_iff.mp hfR).2.1 hfM

/-- `P` and `R` are disjoint. -/
theorem disjoint_uniqueOverlapEdges_multiOverlapEdges (H : UniformHypergraph r V)
    (M : Finset (Finset V)) : Disjoint (uniqueOverlapEdges H M) (multiOverlapEdges H M) := by
  rw [Finset.disjoint_left]
  intro f hfP hfR
  exact (mem_multiOverlapEdges_iff.mp hfR).2.2 (mem_uniqueOverlapEdges_iff.mp hfP).2.2

/-- When `M ⊆ H.edges`, `M ∪ P ∪ R = H.edges`. -/
theorem union_matching_uniqueOverlap_multiOverlap [DecidableEq V] {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : M ⊆ H.edges) :
    M ∪ uniqueOverlapEdges H M ∪ multiOverlapEdges H M = H.edges := by
  classical
  ext f
  simp only [Finset.mem_union, mem_uniqueOverlapEdges_iff, mem_multiOverlapEdges_iff]
  constructor
  · rintro ((hfM | ⟨hfH, _⟩) | ⟨hfH, _⟩)
    · exact hM hfM
    · exact hfH
    · exact hfH
  · intro hfH
    by_cases hfM : f ∈ M
    · exact Or.inl (Or.inl hfM)
    · by_cases h1 : (sharedCodimOneEdges r M f).card = 1
      · exact Or.inl (Or.inr ⟨hfH, hfM, h1⟩)
      · exact Or.inr ⟨hfH, hfM, h1⟩

/-- Splitting `y(H)` across `M`, `P`, and `R`. -/
theorem sum_edges_eq_sum_matching_add_unique_add_multi {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : M ⊆ H.edges) (y : Finset V → ℝ) :
    ∑ f ∈ H.edges, y f =
      (∑ f ∈ M, y f) + (∑ f ∈ uniqueOverlapEdges H M, y f) +
        (∑ f ∈ multiOverlapEdges H M, y f) := by
  classical
  have hunion := union_matching_uniqueOverlap_multiOverlap hM
  have h1 : Disjoint M (uniqueOverlapEdges H M) := disjoint_matching_uniqueOverlapEdges H M
  have h2 : Disjoint (M ∪ uniqueOverlapEdges H M) (multiOverlapEdges H M) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_matching_multiOverlapEdges H M, disjoint_uniqueOverlapEdges_multiOverlapEdges H M⟩
  rw [← hunion, Finset.sum_union h2, Finset.sum_union h1]

/-- The fibers `P_e` for `e ∈ M` are pairwise disjoint. -/
theorem pairwiseDisjoint_uniqueOverlapFiber (H : UniformHypergraph r V)
    (M : Finset (Finset V)) :
    (M : Set (Finset V)).PairwiseDisjoint (uniqueOverlapFiber H M) := by
  classical
  intro e₁ he₁ e₂ he₂ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  rw [mem_uniqueOverlapFiber_iff] at hf₁ hf₂
  have hcard1 : (sharedCodimOneEdges r M f).card = 1 :=
    (mem_uniqueOverlapEdges_iff.mp hf₁.1).2.2
  have he₁' : e₁ ∈ sharedCodimOneEdges r M f :=
    mem_sharedCodimOneEdges_iff.mpr ⟨he₁, hf₁.2⟩
  have he₂' : e₂ ∈ sharedCodimOneEdges r M f :=
    mem_sharedCodimOneEdges_iff.mpr ⟨he₂, hf₂.2⟩
  exact hne (Finset.card_le_one.mp hcard1.le e₁ he₁' e₂ he₂')

/-- The fibers `P_e` (`e ∈ M`) cover `P`. -/
theorem biUnion_uniqueOverlapFiber_eq [DecidableEq V] (H : UniformHypergraph r V)
    (M : Finset (Finset V)) :
    M.biUnion (uniqueOverlapFiber H M) = uniqueOverlapEdges H M := by
  classical
  ext f
  simp only [Finset.mem_biUnion, mem_uniqueOverlapFiber_iff]
  constructor
  · rintro ⟨_, _, hfP, _⟩
    exact hfP
  · intro hfP
    have hcard1 : (sharedCodimOneEdges r M f).card = 1 := (mem_uniqueOverlapEdges_iff.mp hfP).2.2
    have hpos : 0 < (sharedCodimOneEdges r M f).card := by
      rw [hcard1]; exact Nat.one_pos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    rw [mem_sharedCodimOneEdges_iff] at he
    exact ⟨e, he.1, hfP, he.2⟩

/-- Summing `y` over `P` equals summing `y(P_e)` over `e ∈ M`. -/
theorem sum_uniqueOverlapEdges_eq_sum_fibers (H : UniformHypergraph r V)
    (M : Finset (Finset V)) (y : Finset V → ℝ) :
    ∑ f ∈ uniqueOverlapEdges H M, y f = ∑ e ∈ M, ∑ f ∈ uniqueOverlapFiber H M e, y f := by
  classical
  rw [← biUnion_uniqueOverlapFiber_eq H M,
    Finset.sum_biUnion (pairwiseDisjoint_uniqueOverlapFiber H M)]

/-- The family `S` of `(r - 1)`-subsets of edges in `M`. -/
noncomputable def codimOneSubsets (r : ℕ) (M : Finset (Finset V)) : Finset (Finset V) :=
  let _ := Classical.decEq V
  M.biUnion fun e ↦ e.powersetCard (r - 1)

/-- Definitional unfolding of `codimOneSubsets`. -/
lemma codimOneSubsets_def (r : ℕ) (M : Finset (Finset V)) :
    codimOneSubsets r M =
      let _ := Classical.decEq V
      M.biUnion fun e ↦ e.powersetCard (r - 1) := by rfl

/-- Membership characterization for `codimOneSubsets`. -/
@[simp, grind =]
theorem mem_codimOneSubsets_iff {r : ℕ} {M : Finset (Finset V)} {s : Finset V} :
    s ∈ codimOneSubsets r M ↔ ∃ e ∈ M, s ⊆ e ∧ s.card = r - 1 := by
  classical
  rw [codimOneSubsets_def]
  simp [Finset.mem_powersetCard]

/-- Each `(r - 1)`-subset in `codimOneSubsets r M` lies in a unique edge of `M`, and
`#(codimOneSubsets r M) = r * ν(H)` when `M` is a maximum $(r - 1)$-matching and `1 ≤ r`. -/
theorem card_codimOneSubsets_eq {H : UniformHypergraph r V} (hr : 1 ≤ r)
    {M : Finset (Finset V)} (hM : IsCodimOneMatching H M)
    (hMcard : M.card = codimOneMatchingNum H) :
    (codimOneSubsets r M).card = r * codimOneMatchingNum H := by
  classical
  have hSdisj : (M : Set (Finset V)).PairwiseDisjoint (fun e ↦ e.powersetCard (r - 1)) := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hM.pairwise he₁ he₂ hne ⟨s, hs₁.2, hs₁.1, hs₂.1⟩
  rw [codimOneSubsets_def]
  have heq : (let _ := Classical.decEq V; M.biUnion fun e ↦ e.powersetCard (r - 1)) =
      M.biUnion fun e ↦ e.powersetCard (r - 1) := by
    convert rfl
  rw [heq, Finset.card_biUnion hSdisj]
  have hterm : ∀ e ∈ M, (e.powersetCard (r - 1)).card = r := fun e heM ↦ by
    rw [Finset.card_powersetCard, H.edge_card e (hM.subset_edges heM)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp [Nat.choose_succ_self_right]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hMcard, mul_comm]

/-- Global counting inequality for a maximum $(r - 1)$-matching `M` and any fractional
$(r - 1)$-matching `y` when `1 ≤ r`: `r * y(M) + y(P) + 2 * y(R) ≤ r * ν(H)`. -/
theorem count_ineq_of_isMaxCodimOneMatching {H : UniformHypergraph r V}
    {y : Finset V → ℝ} (hr : 1 ≤ r) (hy : IsFracCodimOneMatching H y)
    {M : Finset (Finset V)} (hM : IsCodimOneMatching H M)
    (hMcard : M.card = codimOneMatchingNum H) :
    (r : ℝ) * (∑ f ∈ M, y f) + (∑ f ∈ uniqueOverlapEdges H M, y f) +
      2 * (∑ f ∈ multiOverlapEdges H M, y f) ≤ (r : ℝ) * (codimOneMatchingNum H : ℝ) := by
  classical
  let S : Finset (Finset V) := codimOneSubsets r M
  have hScard : S.card = r * codimOneMatchingNum H :=
    card_codimOneSubsets_eq hr hM hMcard
  have hsum_S : ∑ s ∈ S, ∑ f ∈ H.edges.filter (s ⊆ ·), y f ≤
      (r : ℝ) * (codimOneMatchingNum H : ℝ) := by
    calc
      ∑ s ∈ S, ∑ f ∈ H.edges.filter (s ⊆ ·), y f
          ≤ ∑ _s ∈ S, (1 : ℝ) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rcases mem_codimOneSubsets_iff.mp hs with ⟨_, _, _, hscard⟩
            exact hy.sum_filter_le_one hscard
      _ = (S.card : ℝ) := by simp
      _ = (r : ℝ) * (codimOneMatchingNum H : ℝ) := by exact_mod_cast hScard
  have hswap : ∑ s ∈ S, ∑ f ∈ H.edges.filter (s ⊆ ·), y f =
      ∑ f ∈ H.edges, ((S.filter (· ⊆ f)).card : ℝ) * y f := by
    have h1 : ∀ s ∈ S, ∑ f ∈ H.edges.filter (s ⊆ ·), y f =
        ∑ f ∈ H.edges, (if s ⊆ f then y f else 0) := fun s _ ↦ Finset.sum_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hM_bound : (r : ℝ) * (∑ f ∈ M, y f) ≤
      ∑ f ∈ M, ((S.filter (· ⊆ f)).card : ℝ) * y f := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f hfM ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hy.nonneg (hM.subset_edges hfM))
    have hsub : f.powersetCard (r - 1) ⊆ S.filter (· ⊆ f) := by
      intro s hs
      rw [Finset.mem_powersetCard] at hs
      exact Finset.mem_filter.mpr ⟨mem_codimOneSubsets_iff.mpr ⟨f, hfM, hs.1, hs.2⟩, hs.1⟩
    have hcard : r ≤ (S.filter (· ⊆ f)).card := by
      calc
        r = (f.powersetCard (r - 1)).card := by
          rw [Finset.card_powersetCard, H.edge_card f (hM.subset_edges hfM)]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
          simp [Nat.choose_succ_self_right]
        _ ≤ (S.filter (· ⊆ f)).card := Finset.card_le_card hsub
    exact_mod_cast hcard
  have hP_bound : ∑ f ∈ uniqueOverlapEdges H M, y f ≤
      ∑ f ∈ uniqueOverlapEdges H M, ((S.filter (· ⊆ f)).card : ℝ) * y f := by
    refine Finset.sum_le_sum fun f hfP ↦ ?_
    have hfP' := mem_uniqueOverlapEdges_iff.mp hfP
    have hpos : 0 < (sharedCodimOneEdges r M f).card := by
      rw [hfP'.2.2]; exact Nat.one_pos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    rw [mem_sharedCodimOneEdges_iff] at he
    obtain ⟨s, hscard, hse, hsf⟩ := he.2
    have hs_mem : s ∈ S.filter (· ⊆ f) :=
      Finset.mem_filter.mpr ⟨mem_codimOneSubsets_iff.mpr ⟨e, he.1, hse, hscard⟩, hsf⟩
    have h1 : (1 : ℝ) ≤ ((S.filter (· ⊆ f)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨s, hs_mem⟩
    calc
      y f = 1 * y f := (one_mul _).symm
      _ ≤ ((S.filter (· ⊆ f)).card : ℝ) * y f :=
        mul_le_mul_of_nonneg_right h1 (hy.nonneg hfP'.1)
  have hR_bound : 2 * (∑ f ∈ multiOverlapEdges H M, y f) ≤
      ∑ f ∈ multiOverlapEdges H M, ((S.filter (· ⊆ f)).card : ℝ) * y f := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f hfR ↦ ?_
    have hfR' := (mem_multiOverlapEdges_iff_two_le hM hMcard).mp hfR
    refine mul_le_mul_of_nonneg_right ?_ (hy.nonneg hfR'.1)
    have hcard2 : 2 ≤ (sharedCodimOneEdges r M f).card := hfR'.2.2
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (sharedCodimOneEdges r M f).card)
    rw [mem_sharedCodimOneEdges_iff] at he₁ he₂
    obtain ⟨s₁, hs₁card, hs₁e, hs₁f⟩ := he₁.2
    obtain ⟨s₂, hs₂card, hs₂e, hs₂f⟩ := he₂.2
    have hs_ne : s₁ ≠ s₂ := by
      intro heq
      subst heq
      exact hM.pairwise he₁.1 he₂.1 hne ⟨s₁, hs₁card, hs₁e, hs₂e⟩
    have hs₁_mem : s₁ ∈ S.filter (· ⊆ f) :=
      Finset.mem_filter.mpr ⟨mem_codimOneSubsets_iff.mpr ⟨e₁, he₁.1, hs₁e, hs₁card⟩, hs₁f⟩
    have hs₂_mem : s₂ ∈ S.filter (· ⊆ f) :=
      Finset.mem_filter.mpr ⟨mem_codimOneSubsets_iff.mpr ⟨e₂, he₂.1, hs₂e, hs₂card⟩, hs₂f⟩
    have h2 : 2 ≤ (S.filter (· ⊆ f)).card :=
      Finset.one_lt_card.mpr ⟨s₁, hs₁_mem, s₂, hs₂_mem, hs_ne⟩
    exact_mod_cast h2
  have hsplit := sum_edges_eq_sum_matching_add_unique_add_multi hM.subset_edges
    (fun f ↦ ((S.filter (· ⊆ f)).card : ℝ) * y f)
  linarith

end PartitionAndCounting

end Papers.arxiv_2609_35836
