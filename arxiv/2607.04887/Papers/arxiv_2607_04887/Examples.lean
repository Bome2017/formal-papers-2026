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

public import Papers.arxiv_2607_04887.Compiler
import Mathlib.Tactic.FinCases

/-!
# Example 4.1 and Joint Non-Vacuity Witnesses

This module formalizes Example 4.1 (`ex:1`, `main.tex:519-535`) of Ignacio Amores-Sesar,
Christian Cachin, Simon Holmgaard Kamp, and Juan Villacis, *Symmetry all the way down*
(`arXiv:2607.04887`), together with joint non-vacuity witnesses for the main theorems on
non-degenerate 5-process systems.

Processes $\mathcal{P} = \{p_1, p_2, p_3, p_4, p_5\}$ are indexed by `Fin 5` via
$0 \leftrightarrow p_1$, $1 \leftrightarrow p_2$, $2 \leftrightarrow p_3$, $3 \leftrightarrow p_4$,
and $4 \leftrightarrow p_5$.

## Main definitions

* `Papers.arxiv_2607_04887.example41Quorum`: the 5-process asymmetric quorum system $\mathbb{Q}$
  from Example 4.1 (`main.tex:524-529`).

## Main results

* `Papers.arxiv_2607_04887.satisfiesB3Quorum_example41`: $\mathbb{Q}$ satisfies $B^3$.
* `Papers.arxiv_2607_04887.example41_depthFailures_one_members` and
  `Papers.arxiv_2607_04887.not_satisfiesQ3_example41_depthFailures_one`:
  $\mathcal{F}[1]$ contains $\{p_3, p_4, p_5\}$ and all singletons, violating $Q^3$.
* `Papers.arxiv_2607_04887.example41_depths_at_345`: for $F = \{p_3, p_4, p_5\}$,
  $p_2$ has maximal depth $0$ and $p_1$ has maximal depth $1$.
* `Papers.arxiv_2607_04887.example41_depthFailures_two_eq`:
  exact characterization $\mathcal{F}[2] = \{\emptyset, \{p_4\}, \{p_5\}\}$.
* `Papers.arxiv_2607_04887.threshold4of5_tolerates_example41_depthFailures_two`:
  `Cslib.Distributed.ByzantineQuorum.thresholdQuorums (Fin 5) 4` tolerates all of
  $\mathcal{F}[2]$ and strictly more failure scenarios.
* `Papers.arxiv_2607_04887.example41_q1_not_antichain`: witness that $\mathcal{Q}_1$ in
  Example 4.1 contains $\{p_1, p_2\} \subsetneq \{p_1, p_2, p_3, p_5\}$.
* `Papers.arxiv_2607_04887.nonvacuity_example41_compilerDC`: non-degenerate joint
  inhabitation witness for Lemmas 4.1, 4.2, 4.3, and Corollary 4.1.
-/

public section

namespace Papers.arxiv_2607_04887

open Cslib.Distributed.ByzantineQuorum

/-- The 5-process asymmetric quorum system of Example 4.1 (`ex:1`, `main.tex:524-529`),
identifying `0, 1, 2, 3, 4 : Fin 5` with $p_1, p_2, p_3, p_4, p_5$. -/
def example41Quorum : AsymmetricQuorum (Fin 5)
  | 0 => ⟨{{0, 1}, {0, 1, 2, 4}}⟩
  | 1 => ⟨{{1, 2, 3}, {0, 1, 2, 4}}⟩
  | 2 => ⟨{{0, 2, 3}, {0, 1, 2, 4}}⟩
  | 3 => ⟨{{1, 2, 3, 4}, {0, 1, 2, 4}}⟩
  | 4 => ⟨{{1, 2, 3, 4}, {0, 1, 2, 4}}⟩

/-- Explicit canonical fail-prone system of `example41Quorum`. -/
private def example41FailProne : AsymmetricFailProne (Fin 5)
  | 0 => {{2, 3, 4}, {3}}
  | 1 => {{0, 4}, {3}}
  | 2 => {{1, 4}, {3}}
  | 3 => {{0}, {3}}
  | 4 => {{0}, {3}}

private lemma canonicalAsymmetricFailProne_example41 (k : Fin 5) :
    canonicalAsymmetricFailProne example41Quorum k = example41FailProne k := by
  have hpair : ∀ {Q₁ Q₂ A₁ A₂ : Finset (Fin 5)},
      (example41Quorum k).quorums = {Q₁, Q₂} →
      example41FailProne k = {A₁, A₂} →
      Finset.univ \ Q₁ = A₁ →
      Finset.univ \ Q₂ = A₂ →
      canonicalAsymmetricFailProne example41Quorum k = example41FailProne k := by
    intro Q₁ Q₂ A₁ A₂ hQ hA h1 h2
    ext F
    rw [mem_canonicalAsymmetricFailProne_iff, hQ, hA]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hinv : ∀ {X Y : Finset (Fin 5)}, Finset.univ \ X = Y →
        (Finset.univ \ F = X ↔ F = Y) := by
      intro X Y hXY
      constructor
      · intro h
        rw [← hXY, ← h]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      · rintro rfl
        rw [← hXY]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact or_congr (hinv h1) (hinv h2)
  fin_cases k
  · exact hpair rfl rfl (by decide) (by decide)
  · exact hpair rfl rfl (by decide) (by decide)
  · exact hpair rfl rfl (by decide) (by decide)
  · exact hpair rfl rfl (by decide) (by decide)
  · exact hpair rfl rfl (by decide) (by decide)

/-- Color assignment witnessing $B^3$ for `example41Quorum`: each process's fail-prone sets can
contain at most one element of `{0, 1, 2}`, determined by `example41Color k`. -/
private def example41Color : Fin 5 → Fin 5
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0

private lemma mem_example41FailProne_color {k c : Fin 5} {F : Finset (Fin 5)}
    (hF : F ∈ example41FailProne k) (hc : c ∈ ({0, 1, 2} : Finset (Fin 5))) (hcF : c ∈ F) :
    c = example41Color k := by
  fin_cases k <;>
  · simp only [example41FailProne, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl <;>
    · fin_cases c <;> first | rfl | exact absurd hcF (by decide) | exact absurd hc (by decide)

/-- Example 4.1 (`main.tex:521`): `example41Quorum` satisfies the $B^3$ property. -/
theorem satisfiesB3Quorum_example41 : SatisfiesB3Quorum example41Quorum := by
  rw [satisfiesB3Quorum_iff, satisfiesB3_iff]
  intro i j Fᵢ hFᵢ Fⱼ hFⱼ Fᵢⱼ hFᵢⱼ hcov
  rw [canonicalAsymmetricFailProne_example41] at hFᵢ hFⱼ
  obtain ⟨A, hA, hsubA⟩ := mem_downwardClosure_iff.mp (Finset.mem_inter.mp hFᵢⱼ).1
  rw [canonicalAsymmetricFailProne_example41] at hA
  -- Every c ∈ {0, 1, 2} covered by Fᵢ ∪ Fⱼ ∪ Fᵢⱼ must equal example41Color i or example41Color j.
  have hsub_pair : ({0, 1, 2} : Finset (Fin 5)) ⊆ {example41Color i, example41Color j} := by
    intro c hc
    have hcmem := hcov (Finset.mem_univ c)
    simp only [Finset.mem_union] at hcmem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcmem with (h | h) | h
    · exact Or.inl (mem_example41FailProne_color hFᵢ hc h)
    · exact Or.inr (mem_example41FailProne_color hFⱼ hc h)
    · exact Or.inl (mem_example41FailProne_color hA hc (hsubA h))
  have h3 : 3 ≤ ({example41Color i, example41Color j} : Finset (Fin 5)).card := by
    have := Finset.card_le_card hsub_pair
    simpa only [show ({0, 1, 2} : Finset (Fin 5)).card = 3 by decide] using this
  have h2 : ({example41Color i, example41Color j} : Finset (Fin 5)).card ≤ 2 :=
    Finset.card_le_two
  omega

/-- Example 4.1 (`main.tex:533`): the failure patterns $\{p_3, p_4, p_5\}$, $\{p_1\}$, $\{p_2\}$,
$\{p_3\}$, $\{p_4\}$, and $\{p_5\}$ all belong to $\mathcal{F}[1]$ (are tolerated at depth 1). -/
theorem example41_depthFailures_one_members :
    ({2, 3, 4} : Finset (Fin 5)) ∈ depthFailures example41Quorum 1 ∧
      ({0} : Finset (Fin 5)) ∈ depthFailures example41Quorum 1 ∧
      ({1} : Finset (Fin 5)) ∈ depthFailures example41Quorum 1 ∧
      ({2} : Finset (Fin 5)) ∈ depthFailures example41Quorum 1 ∧
      ({3} : Finset (Fin 5)) ∈ depthFailures example41Quorum 1 ∧
      ({4} : Finset (Fin 5)) ∈ depthFailures example41Quorum 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_depthFailures_iff]
    exact ⟨0, hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {0, 1}, by decide, by decide⟩⟩
  · rw [mem_depthFailures_iff]
    exact ⟨1, hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {1, 2, 3}, by decide, by decide⟩⟩
  · rw [mem_depthFailures_iff]
    exact ⟨2, hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {0, 2, 3}, by decide, by decide⟩⟩
  · rw [mem_depthFailures_iff]
    exact ⟨0, hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {0, 1}, by decide, by decide⟩⟩
  · rw [mem_depthFailures_iff]
    exact ⟨0, hasDepth_one_iff_exists_disjoint.mpr
      ⟨by decide, {0, 1, 2, 4}, by decide, by decide⟩⟩
  · rw [mem_depthFailures_iff]
    exact ⟨0, hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {0, 1}, by decide, by decide⟩⟩

/-- Example 4.1 (`main.tex:533`): $\mathcal{F}[1]$ fails $Q^3$, so no symmetric Byzantine quorum
system can tolerate all depth-1 failure patterns of `example41Quorum`. -/
theorem not_satisfiesQ3_example41_depthFailures_one :
    ¬ SatisfiesQ3 (depthFailures example41Quorum 1 : Set (Finset (Fin 5))) := by
  intro hq3
  obtain ⟨h234, h0, h1, _, _, _⟩ := example41_depthFailures_one_members
  exact (satisfiesQ3_iff.mp hq3) {2, 3, 4} h234 {0} h0 {1} h1 (by decide)

/-- Corollary of Example 4.1 (`main.tex:533`): no symmetric Byzantine quorum system tolerates
$\mathcal{F}[1]$ of `example41Quorum`. -/
theorem not_isSymmetricBQS_example41_depthFailures_one (qs : QuorumSystem (Fin 5)) :
    ¬ IsSymmetricBQS qs (depthFailures example41Quorum 1 : Set (Finset (Fin 5))) :=
  fun hbqs => not_satisfiesQ3_example41_depthFailures_one (satisfiesQ3_of_isSymmetricBQS hbqs)

/-- Example 4.1 (`main.tex:533`): when $F = \{p_3, p_4, p_5\}$, process $p_2$ has maximal depth $0$,
process $p_1$ has maximal depth $1$, and no process has depth $2$. -/
theorem example41_depths_at_345 :
    maxDepth example41Quorum {2, 3, 4} 1 = some 0 ∧
      maxDepth example41Quorum {2, 3, 4} 0 = some 1 ∧
      ({2, 3, 4} : Finset (Fin 5)) ∉ depthFailures example41Quorum 2 := by
  have h1_not_d1 : ¬ HasDepth example41Quorum {2, 3, 4} 1 1 := by
    rw [hasDepth_one_iff_exists_disjoint]
    rintro ⟨_, Q, hQ, hdisj⟩
    simp only [example41Quorum, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl <;> exact absurd hdisj (by decide)
  have h0_d1 : HasDepth example41Quorum {2, 3, 4} 1 0 :=
    hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {0, 1}, by decide, by decide⟩
  have h0_not_d2 : ¬ HasDepth example41Quorum {2, 3, 4} 2 0 := by
    rw [hasDepth_succ_iff]
    rintro ⟨_, Q, hQ, hmem⟩
    simp only [example41Quorum, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact h1_not_d1 (hmem 1 (by decide))
    · exact h1_not_d1 (hmem 1 (by decide))
  refine ⟨?_, ?_, ?_⟩
  · rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, maxDepth_eq_some_coe_iff]
    exact ⟨by decide, h1_not_d1⟩
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, maxDepth_eq_some_coe_iff]
    exact ⟨h0_d1, h0_not_d2⟩
  · rw [mem_depthFailures_iff]
    rintro ⟨p, hp⟩
    fin_cases p
    · exact h0_not_d2 hp
    · exact h1_not_d1 (hp.mono (by omega))
    · exact hp.correct (by decide)
    · exact hp.correct (by decide)
    · exact hp.correct (by decide)

/-- Helper: concrete depth-1 absence check for `example41Quorum`. -/
private lemma example41_not_hasDepth_one (F : Finset (Fin 5)) (p : Fin 5)
    (h : ∀ Q ∈ (example41Quorum p).quorums, ¬ Disjoint Q F) :
    ¬ HasDepth example41Quorum F 1 p := by
  rw [hasDepth_one_iff_exists_disjoint]
  rintro ⟨_, Q, hQ, hdisj⟩
  exact h Q hQ hdisj

/-- Helper: concrete depth-2 absence check for `example41Quorum`. -/
private lemma example41_not_mem_depthFailures_two (F : Finset (Fin 5))
    (hbad : ∀ p : Fin 5, ∀ Q ∈ (example41Quorum p).quorums,
      ∃ q ∈ Q, ¬ HasDepth example41Quorum F 1 q) :
    F ∉ depthFailures example41Quorum 2 := by
  rw [mem_depthFailures_iff]
  rintro ⟨p, hp⟩
  obtain ⟨_, Q, hQ, hmem⟩ := hasDepth_succ_iff.mp hp
  obtain ⟨q, hqQ, hqnot⟩ := hbad p Q hQ
  exact hqnot (hmem q hqQ)

/-- Example 4.1 (`main.tex:533`): when $F = \{p_5\}$, process $p_1$ has exact maximal depth $2$. -/
theorem example41_maxDepth_at_p5 :
    maxDepth example41Quorum {4} 0 = some 2 := by
  have hd1_0 : HasDepth example41Quorum {4} 1 0 :=
    hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {0, 1}, by decide, by decide⟩
  have hd1_1 : HasDepth example41Quorum {4} 1 1 :=
    hasDepth_one_iff_exists_disjoint.mpr ⟨by decide, {1, 2, 3}, by decide, by decide⟩
  have hd2_0 : HasDepth example41Quorum {4} 2 0 := by
    rw [hasDepth_succ_iff]
    refine ⟨by decide, {0, 1}, by decide, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hd1_0
    · exact hd1_1
  have hnot_d1_3 : ¬ HasDepth example41Quorum {4} 1 3 :=
    example41_not_hasDepth_one {4} 3 (by decide)
  have hnot_d2_1 : ¬ HasDepth example41Quorum {4} 2 1 := by
    rw [hasDepth_succ_iff]
    rintro ⟨_, Q, hQ, hmem⟩
    simp only [example41Quorum, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact hnot_d1_3 (hmem 3 (by decide))
    · exact (hmem 4 (by decide)).correct (by decide)
  have hnot_d3_0 : ¬ HasDepth example41Quorum {4} 3 0 := by
    rw [hasDepth_succ_iff]
    rintro ⟨_, Q, hQ, hmem⟩
    simp only [example41Quorum, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact hnot_d2_1 (hmem 1 (by decide))
    · exact hnot_d2_1 (hmem 1 (by decide))
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, maxDepth_eq_some_coe_iff]
  exact ⟨hd2_0, hnot_d3_0⟩

/-- Example 4.1 (`main.tex:533`): when $F = \{p_4\}$, every correct process
$p \in \{p_1, p_2, p_3, p_5\}$ has infinite depth. -/
theorem example41_infiniteDepth_at_p4 {p : Fin 5} (hp : p ≠ 3) :
    HasInfiniteDepth example41Quorum {3} p := by
  rw [hasInfiniteDepth_iff]
  intro d
  induction d generalizing p with
  | zero =>
    rw [hasDepth_zero_iff, Finset.mem_singleton]
    exact hp
  | succ d ih =>
    rw [hasDepth_succ_iff]
    have hq_mem : ({0, 1, 2, 4} : Finset (Fin 5)) ∈ (example41Quorum p).quorums := by
      fin_cases p <;> decide
    refine ⟨by rw [Finset.mem_singleton]; exact hp, {0, 1, 2, 4}, hq_mem, fun q hq => ih ?_⟩
    intro h3
    subst h3
    exact absurd hq (by decide)

/-- Example 4.1 (`main.tex:533`): exact characterization of the depth-2 failure patterns of
`example41Quorum`: $\mathcal{F}[2] = \{\emptyset, \{p_4\}, \{p_5\}\}$. -/
theorem example41_depthFailures_two_eq :
    depthFailures example41Quorum 2 = {∅, {3}, {4}} := by
  have hnot0 : ({0} : Finset (Fin 5)) ∉ depthFailures example41Quorum 2 := by
    apply example41_not_mem_depthFailures_two
    have h2 : ¬ HasDepth example41Quorum {0} 1 2 := example41_not_hasDepth_one {0} 2 (by decide)
    intro p Q hQ
    fin_cases p <;>
    · simp only [example41Quorum, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · first
        | exact ⟨0, by decide, fun hd => hd.correct (by decide)⟩
        | exact ⟨2, by decide, h2⟩
      · exact ⟨0, by decide, fun hd => hd.correct (by decide)⟩
  have hnot1 : ({1} : Finset (Fin 5)) ∉ depthFailures example41Quorum 2 := by
    apply example41_not_mem_depthFailures_two
    have h0 : ¬ HasDepth example41Quorum {1} 1 0 := example41_not_hasDepth_one {1} 0 (by decide)
    intro p Q hQ
    fin_cases p <;>
    · simp only [example41Quorum, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · first
        | exact ⟨1, by decide, fun hd => hd.correct (by decide)⟩
        | exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, fun hd => hd.correct (by decide)⟩
  have hnot2 : ({2} : Finset (Fin 5)) ∉ depthFailures example41Quorum 2 := by
    apply example41_not_mem_depthFailures_two
    have h1 : ¬ HasDepth example41Quorum {2} 1 1 := example41_not_hasDepth_one {2} 1 (by decide)
    intro p Q hQ
    fin_cases p <;>
    · simp only [example41Quorum, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · first
        | exact ⟨1, by decide, h1⟩
        | exact ⟨2, by decide, fun hd => hd.correct (by decide)⟩
      · exact ⟨2, by decide, fun hd => hd.correct (by decide)⟩
  have hnot34 : ({3, 4} : Finset (Fin 5)) ∉ depthFailures example41Quorum 2 := by
    apply example41_not_mem_depthFailures_two
    have h1 : ¬ HasDepth example41Quorum {3, 4} 1 1 :=
      example41_not_hasDepth_one {3, 4} 1 (by decide)
    intro p Q hQ
    fin_cases p <;>
    · simp only [example41Quorum, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · first
        | exact ⟨1, by decide, h1⟩
        | exact ⟨3, by decide, fun hd => hd.correct (by decide)⟩
      · exact ⟨4, by decide, fun hd => hd.correct (by decide)⟩
  have hmem3 : ({3} : Finset (Fin 5)) ∈ depthFailures example41Quorum 2 :=
    mem_depthFailures_iff.mpr
      ⟨0, hasInfiniteDepth_iff.mp (example41_infiniteDepth_at_p4 (p := 0) (by decide)) 2⟩
  have hmem4 : ({4} : Finset (Fin 5)) ∈ depthFailures example41Quorum 2 := by
    rw [mem_depthFailures_iff]
    have hmax := example41_maxDepth_at_p5
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, maxDepth_eq_some_coe_iff] at hmax
    exact ⟨0, hmax.1⟩
  have hmem0 : (∅ : Finset (Fin 5)) ∈ depthFailures example41Quorum 2 :=
    mem_depthFailures_of_subset (Finset.empty_subset {3}) hmem3
  ext F
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hF
    have h0' : (0 : Fin 5) ∉ F := fun h =>
      hnot0 (mem_depthFailures_of_subset (Finset.singleton_subset_iff.mpr h) hF)
    have h1' : (1 : Fin 5) ∉ F := fun h =>
      hnot1 (mem_depthFailures_of_subset (Finset.singleton_subset_iff.mpr h) hF)
    have h2' : (2 : Fin 5) ∉ F := fun h =>
      hnot2 (mem_depthFailures_of_subset (Finset.singleton_subset_iff.mpr h) hF)
    have hsub34 : F ⊆ {3, 4} := by
      intro x hx
      fin_cases x
      · exact absurd hx h0'
      · exact absurd hx h1'
      · exact absurd hx h2'
      · decide
      · decide
    have hne34 : F ≠ {3, 4} := fun h => hnot34 (h ▸ hF)
    by_cases h3 : (3 : Fin 5) ∈ F
    · right; left
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hx' := hsub34 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · rfl
        · exfalso
          apply hne34
          apply Finset.Subset.antisymm hsub34
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
      · rintro rfl; exact h3
    · by_cases h4 : (4 : Fin 5) ∈ F
      · right; right
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hx' := hsub34 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact absurd hx h3
          · rfl
        · rintro rfl; exact h4
      · left
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx' := hsub34 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact h3 hx
        · exact h4 hx
  · rintro (rfl | rfl | rfl)
    exacts [hmem0, hmem3, hmem4]

/-- Example 4.1 (`main.tex:533`): the 4-out-of-5 symmetric threshold quorum system
`thresholdQuorums (Fin 5) 4` tolerates all failure scenarios in $\mathcal{F}[2]$ of
`example41Quorum`, and strictly more (every singleton fault, including $\{p_1\}$ which is not in
$\mathcal{F}[2]$). -/
theorem threshold4of5_tolerates_example41_depthFailures_two :
    IsSymmetricBQS (thresholdQuorums (Fin 5) 4)
        (depthFailures example41Quorum 2 : Set (Finset (Fin 5))) ∧
      IsSymmetricBQS (thresholdQuorums (Fin 5) 4) (thresholdAdversary (Fin 5) 1) ∧
      ({0} : Finset (Fin 5)) ∈ thresholdAdversary (Fin 5) 1 ∧
      ({0} : Finset (Fin 5)) ∉ depthFailures example41Quorum 2 := by
  have h4of5 : IsSymmetricBQS (thresholdQuorums (Fin 5) 4) (thresholdAdversary (Fin 5) 1) := by
    rw [← isThresholdDisseminationQuorumSystem_iff_isSymmetricBQS]
    exact isThresholdDisseminationQuorumSystem_thresholdQuorums_sub (P := Fin 5) (b := 1)
      (by simp only [Fintype.card_fin]; omega)
  have hsub : (depthFailures example41Quorum 2 : Set (Finset (Fin 5))) ⊆
      thresholdAdversary (Fin 5) 1 := by
    intro F hF
    rw [Finset.mem_coe, example41_depthFailures_two_eq] at hF
    rw [mem_thresholdAdversary_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl <;> decide
  refine ⟨h4of5.anti_faults hsub, h4of5, by rw [mem_thresholdAdversary_iff]; decide, ?_⟩
  rw [example41_depthFailures_two_eq]
  decide

/-- Witness noting that in Example 4.1 (`main.tex:524`), $\mathcal{Q}_1$ contains
$\{p_1, p_2\} \subsetneq \{p_1, p_2, p_3, p_5\}$, violating the strict antichain clause of
Definition 2.1 while satisfying Consistency, Availability, and $B^3$. -/
theorem example41_q1_not_antichain :
    ¬ IsAntichain (· ⊆ ·) ((example41Quorum 0).quorums : Set (Finset (Fin 5))) := by
  intro hanti
  have h1 : ({0, 1} : Finset (Fin 5)) ∈ (example41Quorum 0).quorums := by decide
  have h2 : ({0, 1, 2, 4} : Finset (Fin 5)) ∈ (example41Quorum 0).quorums := by decide
  exact hanti h1 h2 (by decide) (by decide)

/-- Non-degenerate joint non-vacuity witness on the 5-process asymmetric system `example41Quorum`:
the hypotheses and conclusions of Lemmas 4.1, 4.2, 4.3, and Corollary 4.1 are jointly inhabited
with nonempty compiled quorums and nonempty depth-2 failure sets. -/
theorem nonvacuity_example41_compilerDC :
    SatisfiesB3Quorum example41Quorum ∧
      SatisfiesQ3
        (canonicalFailProne (compilerDC example41Quorum) : Set (Finset (Fin 5))) ∧
      IsSymmetricBQS (compilerDC example41Quorum)
        (depthFailures example41Quorum 2 : Set (Finset (Fin 5))) ∧
      IsMinimalSymmetricBQS (minimizeQuorums (compilerDC example41Quorum))
        (depthFailures example41Quorum 2 : Set (Finset (Fin 5))) ∧
      (compilerDC example41Quorum).quorums.Nonempty ∧
      (depthFailures example41Quorum 2).Nonempty := by
  have hb3 := satisfiesB3Quorum_example41
  have hne_f2 : (depthFailures example41Quorum 2).Nonempty := by
    rw [example41_depthFailures_two_eq]
    exact ⟨{4}, by decide⟩
  have hne_dc : (compilerDC example41Quorum).quorums.Nonempty := by
    obtain ⟨S, hS, _⟩ :=
      (isSymmetricBQS_compilerDC_depthFailures_two hb3).available {4}
        (by rw [Finset.mem_coe, example41_depthFailures_two_eq]; decide)
    exact ⟨S, hS⟩
  exact ⟨hb3,
    satisfiesQ3_canonicalFailProne_compilerDC hb3,
    isSymmetricBQS_compilerDC_depthFailures_two hb3,
    implementsMinimalCompiler_iff.mp minimizeQuorums_compilerDC_implements_minimal_C2
      example41Quorum hb3,
    hne_dc, hne_f2⟩

end Papers.arxiv_2607_04887
