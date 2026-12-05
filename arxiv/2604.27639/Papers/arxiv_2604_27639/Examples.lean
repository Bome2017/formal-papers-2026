module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pach, "How large part of a graph can
   be covered by the neighborhoods of k vertices?", arXiv:2604.27639,
   https://arxiv.org/abs/2604.27639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2604_27639.MainTheorem

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Tightness Constructions: Binomial Random Graphs and Clique-Plus-Isolated Graphs

This module formalizes both sharpness examples from Section 1 of János Pach, *"How large part of a
graph can be covered by the neighborhoods of $k$ vertices?"* (`arXiv:2604.27639`, dated
`2026-04-30`), establishing that the lower bound $\min\{1 - (1 - c)^k, \sqrt{c}\}\,n$ in
Theorem 1 is asymptotically tight:

1. **Example 1 — Erdős–Rényi random graph $G(n, c)$ (line 85)**:
   On any finite vertex set $V$ and any $k$-tuple `u : Fin k → V` of pairwise distinct vertices,
   for every vertex $v \notin \mathrm{range}(u)$ the event $v \notin \bigcup_{i=0}^{k-1} N(u_i)$
   occurs with exact probability $(1 - c)^k$ under `SimpleGraph.binomialRandom` (`G(V, c)`).
   Consequently, the external coverage count
   $X(G) = \bigl|\bigcup_{i=0}^{k-1} N_G(u_i) \setminus \{u_0, \dots, u_{k-1}\}\bigr|$ has exact
   law `Bin(|V| - k, 1 - (1 - c)^k)` and exact expectation
   $(|V| - k)(1 - (1 - c)^k)$. Combining the multiplicative Chernoff upper-tail bound
   (`ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial`) with a union bound
   over all $n^k$ choices of $k$-tuples proves that for fixed $k \ge 1$, $0 < c < 1$, and
   $\varepsilon > 0$, as $n \to \infty$ the probability that **every** $k$-tuple covers at most
   $(1 - (1 - c)^k + \varepsilon) n$ vertices tends to $1$.
2. **Example 2 — Clique plus isolated vertices $G'$ (line 87)**:
   The explicit graph `cliquePlusIsolated n m` on `Fin n` consisting of a clique on the first $m$
   vertices and $n - m$ isolated vertices, with $m = \lceil \sqrt{c}\, n \rceil + 1$ (provided
   $m \le n$). We prove:
   - $\overline{d}(G') = m(m - 1) / n \ge c n$,
   - for every $k$-tuple `u : Fin k → Fin n`, $|N(u_0) \cup \cdots \cup N(u_{k-1})| \le m$, hence
     $h(G') \le \lceil \sqrt{c}\, n \rceil + 1$.
3. **Intended-domain non-vacuity witnesses**:
   Concrete non-`⊤`, non-`⊥` graphs — the 6-cycle `cycleGraph 6` (`2`-regular with nontrivial
   complement having common neighbors) and the irregular graph `cliquePlusIsolated 10 5` —
   verifying joint satisfiability of `exists_neighborUnion_ge` and
   `exists_pair_neighborUnion_ge_of_isRegular`.

## Main declarations

- `Papers.arxiv_2604_27639.externalNeighborUnion`,
  `Papers.arxiv_2604_27639.coverageProb`:
  the external neighborhood union $\bigcup_{i=0}^{k-1} N_G(u_i) \setminus \{u_0, \dots, u_{k-1}\}$
  and complement coverage probability $1 - (1 - p)^m \in [0, 1]$.
- `Papers.arxiv_2604_27639.binomialRandom_real_notMem_neighborUnion`,
  `Papers.arxiv_2604_27639.binomialRandom_real_notMem_neighborUnion_of_injective`,
  `Papers.arxiv_2604_27639.hasLaw_card_externalNeighborUnion_binomialRandom`,
  `Papers.arxiv_2604_27639.integral_card_externalNeighborUnion_binomialRandom`,
  `Papers.arxiv_2604_27639.binomialRandom_real_exists_externalNeighborUnion_ge_le_exp`,
  `Papers.arxiv_2604_27639.tendsto_binomialRandom_real_forall_neighborUnion_le`:
  exact non-coverage probability, exact binomial law, expected external coverage
  $(n - k)(1 - (1 - c)^k)$, finite-$n$ Chernoff + union bound, and asymptotic almost-sure upper
  bound in $G(n, c)$.
- `Papers.arxiv_2604_27639.cliquePlusIsolated`,
  `Papers.arxiv_2604_27639.degree_cliquePlusIsolated`,
  `Papers.arxiv_2604_27639.averageDegree_cliquePlusIsolated`,
  `Papers.arxiv_2604_27639.averageDegree_cliquePlusIsolated_ge`,
  `Papers.arxiv_2604_27639.card_neighborUnion_cliquePlusIsolated_le`,
  `Papers.arxiv_2604_27639.maxNeighborUnionCard_cliquePlusIsolated_le`,
  `Papers.arxiv_2604_27639.exists_cliquePlusIsolated_tight`:
  the clique-plus-isolated construction $G'$ with $m = \lceil \sqrt{c}\, n \rceil + 1$, its exact
  average degree $\ge c n$, and its uniform coverage upper bound $\le m$.
- `Papers.arxiv_2604_27639.exists_nontrivial_main_theorem_witness`:
  concrete non-`⊤`, non-`⊥` regular (`C_6`) and irregular (`cliquePlusIsolated 10 5`)
  intended-domain non-vacuity witness for `exists_neighborUnion_ge` and
  `exists_pair_neighborUnion_ge_of_isRegular`.

## Source correspondence

Corresponds to `GriffithsProblem.tex` (`arXiv:2604.27639`):
- Section 1, Example 1 (line 85): `externalNeighborUnion`,
  `binomialRandom_real_notMem_neighborUnion`,
  `binomialRandom_real_notMem_neighborUnion_of_injective`,
  `hasLaw_card_externalNeighborUnion_binomialRandom`,
  `integral_card_externalNeighborUnion_binomialRandom`,
  `binomialRandom_real_exists_externalNeighborUnion_ge_le_exp`,
  `tendsto_binomialRandom_real_forall_neighborUnion_le`.
- Section 1, Example 2 (line 87): `cliquePlusIsolated`, `degree_cliquePlusIsolated`,
  `averageDegree_cliquePlusIsolated`, `averageDegree_cliquePlusIsolated_ge`,
  `card_neighborUnion_cliquePlusIsolated_le`, `maxNeighborUnionCard_cliquePlusIsolated_le`,
  `exists_cliquePlusIsolated_tight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_27639

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Example 1: Erdős–Rényi random graph `G(n, c)` -/

section RandomGraphExample

variable {V : Type*}

/-- The external neighborhood union $\bigcup_{i=0}^{k-1} N_G(u_i) \setminus \{u_0, \dots, u_{k-1}\}$
of a $k$-tuple `u : Fin k → V` in a finite simple graph `G`. -/
noncomputable def externalNeighborUnion [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (u : Fin k → V) : Finset V := by
  classical exact neighborUnion G u \ Finset.univ.image u

/-- Definitional expansion of `externalNeighborUnion`. -/
theorem externalNeighborUnion_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (u : Fin k → V) :
    externalNeighborUnion G u = neighborUnion G u \ Finset.univ.image u := by
  classical
  ext x
  simp [externalNeighborUnion]

/-- Membership criterion for `externalNeighborUnion`. -/
@[simp, grind =]
theorem mem_externalNeighborUnion [Fintype V] (G : SimpleGraph V) {k : ℕ} (u : Fin k → V)
    (x : V) :
    x ∈ externalNeighborUnion G u ↔ (∃ i : Fin k, G.Adj (u i) x) ∧ ∀ i : Fin k, u i ≠ x := by
  classical
  simp [externalNeighborUnion, Finset.mem_sdiff, Finset.mem_image]

/-- Total neighborhood-union size is bounded above by the external neighborhood-union size plus
the number of distinct tuple vertices (at most `k`). -/
theorem card_neighborUnion_le_card_externalNeighborUnion_add [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (u : Fin k → V) :
    #(neighborUnion G u) ≤ #(externalNeighborUnion G u) + k := by
  classical
  have hsub : neighborUnion G u ⊆ externalNeighborUnion G u ∪ Finset.univ.image u := by
    intro x hx
    rw [Finset.mem_union, mem_externalNeighborUnion, Finset.mem_image]
    by_cases hmem : ∃ i : Fin k, u i = x
    · exact Or.inr ⟨hmem.choose, Finset.mem_univ _, hmem.choose_spec⟩
    · push Not at hmem
      exact Or.inl ⟨(mem_neighborUnion G u x).mp hx, hmem⟩
  have himg : #(Finset.univ.image u) ≤ k :=
    (Finset.card_image_le).trans_eq (by simp)
  calc #(neighborUnion G u)
      ≤ #(externalNeighborUnion G u ∪ Finset.univ.image u) := Finset.card_le_card hsub
    _ ≤ #(externalNeighborUnion G u) + #(Finset.univ.image u) := Finset.card_union_le _ _
    _ ≤ #(externalNeighborUnion G u) + k := Nat.add_le_add_left himg _

/-- Complement-probability unit-interval value `1 - (1 - p) ^ m`. -/
noncomputable def coverageProb (p : unitInterval) (m : ℕ) : unitInterval :=
  ⟨1 - (1 - (p : ℝ)) ^ m,
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])),
    by linarith [pow_nonneg (sub_nonneg.mpr p.2.2) m]⟩

/-- Definitional expansion of `(coverageProb p m : ℝ)`. -/
@[simp, grind =]
theorem coe_coverageProb (p : unitInterval) (m : ℕ) :
    (coverageProb p m : ℝ) = 1 - (1 - (p : ℝ)) ^ m := by
  rfl

private def starFromFinset [DecidableEq V] (v : V) (S : Finset V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((S.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))

private lemma edgeSet_starFromFinset [DecidableEq V] {v : V} {S : Finset V} (hv : v ∉ S) :
    (starFromFinset v S).edgeSet =
      ((S.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V)) := by
  have hdisj : Disjoint ((S.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))
      Sym2.diagSet := Set.disjoint_left.mpr fun e he hdiag ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact hv ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hw)
  rw [starFromFinset, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]

private lemma starFromFinset_edge_ncard [DecidableEq V] {v : V} {S : Finset V} (hv : v ∉ S) :
    (starFromFinset v S).edgeSet.ncard = #S := by
  rw [edgeSet_starFromFinset hv, Set.ncard_coe_finset]
  exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- Exact probability that a fixed vertex `v ∉ range u` avoids all neighborhoods `N_G(u_i)` in
`G(V, p)`: when `u : Fin k → V` is injective, this equals `(1 - p) ^ k` (and in general
`(1 - p) ^ |image u|`). -/
theorem binomialRandom_real_notMem_neighborUnion [Fintype V] [DecidableEq V] (p : unitInterval)
    {k : ℕ} (u : Fin k → V) {v : V} (hv : ∀ i : Fin k, u i ≠ v) :
    (G(V, p)).real {G : SimpleGraph V | v ∉ neighborUnion G u} =
      (1 - (p : ℝ)) ^ #(Finset.univ.image u) := by
  let S : Finset V := Finset.univ.image u
  have hvS : v ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hv
  have heq : {G : SimpleGraph V | v ∉ neighborUnion G u} =
      {G : SimpleGraph V | Disjoint (starFromFinset v S) G} := by
    ext G
    simp only [Set.mem_ofPred_eq, mem_neighborUnion, not_exists, disjoint_iff,
      ← edgeSet_eq_empty, edgeSet_inf, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff,
      edgeSet_starFromFinset hvS, Finset.mem_coe, Finset.mem_image, not_and]
    constructor
    · rintro hG e ⟨w, hwS, rfl⟩ hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwS
      exact hG i (G.adj_symm hadj)
    · intro hG i hadj
      have hmem : u i ∈ S := Finset.mem_image_of_mem u (Finset.mem_univ i)
      exact hG s(v, u i) ⟨u i, hmem, rfl⟩ (G.adj_symm hadj)
  rw [heq, binomialRandom_real_disjoint p (Set.toFinite _), starFromFinset_edge_ncard hvS]

/-- Specialized non-coverage probability for an injective `k`-tuple `u`:
`P(v ∉ N(u₀) ∪ ⋯ ∪ N(u_{k-1})) = (1 - p) ^ k`. -/
theorem binomialRandom_real_notMem_neighborUnion_of_injective [Fintype V] (p : unitInterval)
    {k : ℕ} {u : Fin k → V} (hu : Function.Injective u) {v : V} (hv : ∀ i : Fin k, u i ≠ v) :
    (G(V, p)).real {G : SimpleGraph V | v ∉ neighborUnion G u} = (1 - (p : ℝ)) ^ k := by
  classical
  rw [binomialRandom_real_notMem_neighborUnion p u hv, Finset.card_image_of_injective _ hu,
    Finset.card_univ, Fintype.card_fin]

private lemma externalNeighborUnion_prob_subset_eq [Fintype V] [DecidableEq V] (p : unitInterval)
    {k : ℕ} (u : Fin k → V) {A : Finset V} (hA : A ⊆ Finset.univ \ Finset.univ.image u) :
    (G(V, p)).real {G : SimpleGraph V | externalNeighborUnion G u = A} =
      (coverageProb p #(Finset.univ.image u) : ℝ) ^ #A *
        (1 - (coverageProb p #(Finset.univ.image u) : ℝ)) ^
          (#(Finset.univ \ Finset.univ.image u) - #A) := by
  classical
  let S : Finset V := Finset.univ.image u
  let W : Finset V := Finset.univ \ S
  have hAW : A ⊆ W := hA
  let edgeOf : V → Finset (Sym2 V) := fun v ↦ S.image fun w ↦ s(v, w)
  have hedge_card : ∀ v ∈ W, #(edgeOf v) = #S := fun v hv ↦ by
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hedge_nonDiag : ∀ v ∈ W, (edgeOf v : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    intro v hv e he
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    intro hdiag
    exact hvS ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hwS)
  have hedge_disj : Set.PairwiseDisjoint (W : Set V) edgeOf := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (edgeOf v₁) (edgeOf v₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨w₁, hw₁S, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨w₂, hw₂S, heq⟩ := Finset.mem_image.mp he₂
    have hv₁S : v₁ ∉ S := (Finset.mem_sdiff.mp hv₁).2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hv₁S hw₂S
  let ev : V → Set (Set (Sym2 V)) := fun v ↦
    if v ∈ A then {E : Set (Sym2 V) | ∃ e ∈ edgeOf v, e ∈ E}
    else {E : Set (Sym2 V) | Disjoint (edgeOf v : Set (Sym2 V)) E}
  have hev_pre : fromEdgeSet ⁻¹' {G : SimpleGraph V | externalNeighborUnion G u = A} =
      ⋂ v ∈ W, ev v := by
    ext E
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.ext_iff, mem_externalNeighborUnion,
      Set.mem_iInter, ev]
    constructor
    · intro hG v hvW
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hvW).2
      have hne_u : ∀ i : Fin k, u i ≠ v := fun i h ↦
        hvS (h ▸ Finset.mem_image_of_mem u (Finset.mem_univ i))
      by_cases hvA : v ∈ A
      · simp only [hvA, ↓reduceIte, Set.mem_ofPred_eq]
        obtain ⟨⟨i, hadj⟩, _⟩ := (hG v).mpr hvA
        refine ⟨s(v, u i),
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem u (Finset.mem_univ i)), ?_⟩
        have hadj' : (fromEdgeSet E).Adj v (u i) := (fromEdgeSet E).adj_symm hadj
        rw [SimpleGraph.fromEdgeSet_adj] at hadj'
        exact hadj'.1
      · simp only [hvA, ↓reduceIte, Set.mem_ofPred_eq, Set.disjoint_left]
        intro e heE heIn
        obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp heE)
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwS
        have hadj : (fromEdgeSet E).Adj (u i) v := by
          rw [fromEdgeSet_adj]
          exact ⟨by rwa [Sym2.eq_swap], hne_u i⟩
        exact hvA ((hG v).mp ⟨⟨i, hadj⟩, hne_u⟩)
    · intro hE v
      constructor
      · rintro ⟨⟨i, hadj⟩, hne_u⟩
        have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact hne_u⟩
        by_contra hvA
        have hdisj := hE v hvW
        simp only [hvA, ↓reduceIte, Set.mem_ofPred_eq, Set.disjoint_left] at hdisj
        have hmem_e : s(v, u i) ∈ (edgeOf v : Set (Sym2 V)) :=
          Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))
        have hmem_E : s(v, u i) ∈ E := by
          have hadj' : (fromEdgeSet E).Adj v (u i) := (fromEdgeSet E).adj_symm hadj
          rw [SimpleGraph.fromEdgeSet_adj] at hadj'
          exact hadj'.1
        exact hdisj hmem_e hmem_E
      · intro hvA
        have hvW : v ∈ W := hAW hvA
        have hvS : v ∉ S := (Finset.mem_sdiff.mp hvW).2
        have hne_u : ∀ i : Fin k, u i ≠ v := fun i h ↦
          hvS (h ▸ Finset.mem_image_of_mem u (Finset.mem_univ i))
        have hex := hE v hvW
        simp only [hvA, ↓reduceIte, Set.mem_ofPred_eq] at hex
        obtain ⟨e, he_edge, he_E⟩ := hex
        obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp he_edge
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwS
        refine ⟨⟨i, ?_⟩, hne_u⟩
        rw [fromEdgeSet_adj]
        exact ⟨by rwa [Sym2.eq_swap], hne_u i⟩
  have hmeas_ev : ∀ v ∈ W, MeasurableSet (ev v) := fun v _ ↦ by
    by_cases hvA : v ∈ A
    · simp only [ev, hvA, ↓reduceIte]
      have heq : {E : Set (Sym2 V) | ∃ e ∈ edgeOf v, e ∈ E} =
          ⋃ e ∈ edgeOf v, {E : Set (Sym2 V) | e ∈ E} := by ext E; simp
      rw [heq]
      exact (edgeOf v).measurableSet_biUnion fun e _ ↦ measurableSet_mem e
    · simp only [ev, hvA, ↓reduceIte]
      exact measurableSet_disjoint_finset (edgeOf v)
  have hprob_ev : ∀ v ∈ W,
      (setBer(Sym2.diagSetᶜ, p)).real (ev v) =
        if v ∈ A then (coverageProb p #S : ℝ) else 1 - (coverageProb p #S : ℝ) := by
    intro v hvW
    by_cases hvA : v ∈ A
    · simp only [ev, hvA, ↓reduceIte, coe_coverageProb]
      have hcompl : {E : Set (Sym2 V) | ∃ e ∈ edgeOf v, e ∈ E} =
          {E : Set (Sym2 V) | Disjoint (edgeOf v : Set (Sym2 V)) E}ᶜ := by
        ext E
        simp [Set.disjoint_left]
      rw [hcompl, probReal_compl_eq_one_sub (measurableSet_disjoint_finset (edgeOf v)),
        setBernoulli_real_disjoint_finset p (hedge_nonDiag v hvW), hedge_card v hvW]
    · simp only [ev, hvA, ↓reduceIte, coe_coverageProb, sub_sub_cancel]
      rw [setBernoulli_real_disjoint_finset p (hedge_nonDiag v hvW), hedge_card v hvW]
  have hpi : ∀ T : Finset V, T ⊆ W →
      (setBer(Sym2.diagSetᶜ, p)).real (⋂ v ∈ T, ev v) =
        ∏ v ∈ T, (setBer(Sym2.diagSetᶜ, p)).real (ev v) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      simp
    | @insert v T hvT ih =>
      intro hTW
      have hvW : v ∈ W := hTW (Finset.mem_insert_self v T)
      have hTW' : T ⊆ W := (Finset.subset_insert v T).trans hTW
      have hdisj_reg : Disjoint (edgeOf v : Set (Sym2 V))
          (⋃ w ∈ T, (edgeOf w : Set (Sym2 V))) := by
        rw [Set.disjoint_iUnion_right]
        intro w
        rw [Set.disjoint_iUnion_right]
        intro hwT
        exact Finset.disjoint_coe.mpr (hedge_disj hvW (hTW' hwT) (fun h ↦ hvT (h ▸ hwT)))
      let R₁ : Set (Sym2 V) := (edgeOf v : Set (Sym2 V))
      let R₂ : Set (Sym2 V) := ⋃ w ∈ T, (edgeOf w : Set (Sym2 V))
      have hind := indepFun_inter_setBernoulli (u := Sym2.diagSetᶜ) (p := p) hdisj_reg
      have hpre1 : ev v = (fun E : Set (Sym2 V) ↦ E ∩ R₁) ⁻¹' (ev v) := by
        ext E
        by_cases hvA : v ∈ A
        · simp only [ev, hvA, ↓reduceIte, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff,
            R₁, Finset.mem_coe]
          exact ⟨fun ⟨e, he1, he2⟩ ↦ ⟨e, he1, he2, he1⟩, fun ⟨e, he1, he2, _⟩ ↦ ⟨e, he1, he2⟩⟩
        · simp only [ev, hvA, ↓reduceIte, Set.mem_preimage, Set.mem_ofPred_eq, Set.disjoint_left,
            Set.mem_inter_iff, R₁]
          exact ⟨fun h e he1 ⟨he2, _⟩ ↦ h he1 he2, fun h e he1 he2 ↦ h he1 ⟨he2, he1⟩⟩
      have hpre2 : (⋂ w ∈ T, ev w) =
          (fun E : Set (Sym2 V) ↦ E ∩ R₂) ⁻¹' (⋂ w ∈ T, ev w) := by
        ext E
        simp only [Set.mem_preimage, Set.mem_iInter]
        refine forall₂_congr fun w hwT ↦ ?_
        have hsub : (edgeOf w : Set (Sym2 V)) ⊆ R₂ :=
          Set.subset_biUnion_of_mem (u := fun x ↦ (edgeOf x : Set (Sym2 V))) hwT
        by_cases hwA : w ∈ A
        · simp only [ev, hwA, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_inter_iff]
          exact ⟨fun ⟨e, he1, he2⟩ ↦ ⟨e, he1, he2, hsub (Finset.mem_coe.mpr he1)⟩,
            fun ⟨e, he1, he2, _⟩ ↦ ⟨e, he1, he2⟩⟩
        · simp only [ev, hwA, ↓reduceIte, Set.mem_ofPred_eq, Set.disjoint_left, Set.mem_inter_iff]
          exact ⟨fun h e he1 ⟨he2, _⟩ ↦ h he1 he2,
            fun h e he1 he2 ↦ h he1 ⟨he2, hsub he1⟩⟩
      have hmeas2 : MeasurableSet (⋂ w ∈ T, ev w) :=
        T.measurableSet_biInter fun w hwT ↦ hmeas_ev w (hTW' hwT)
      have hstep :
          (setBer(Sym2.diagSetᶜ, p)).real (ev v ∩ ⋂ w ∈ T, ev w) =
            (setBer(Sym2.diagSetᶜ, p)).real (ev v) *
              (setBer(Sym2.diagSetᶜ, p)).real (⋂ w ∈ T, ev w) := by
        have hmul := hind.measure_inter_preimage_eq_mul (ev v) (⋂ w ∈ T, ev w)
          (hmeas_ev v hvW) hmeas2
        rw [← hpre1, ← hpre2] at hmul
        simp only [measureReal_def, hmul, ENNReal.toReal_mul]
      rw [Finset.set_biInter_insert, hstep, ih hTW', Finset.prod_insert hvT]
  rw [← binomialRandomMeasure_eq_binomialRandom V p,
    measureReal_def, binomialRandomMeasure_apply p (Set.toFinite _).measurableSet,
    ← measureReal_def, hev_pre, hpi W Finset.Subset.rfl]
  rw [Finset.prod_congr rfl hprob_ev]
  have hpart : W = A ∪ (W \ A) := (Finset.union_sdiff_of_subset hAW).symm
  have hdisjA : Disjoint A (W \ A) := disjoint_sdiff_self_right
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hdisjA]
  have hp1 : (∏ v ∈ A, if v ∈ A then (coverageProb p #S : ℝ) else 1 - (coverageProb p #S : ℝ)) =
      (coverageProb p #S : ℝ) ^ #A := by
    rw [Finset.prod_congr rfl fun v hv ↦ ite_eq_left hv, Finset.prod_const]
  have hp2 :
      (∏ v ∈ W \ A, if v ∈ A then (coverageProb p #S : ℝ) else 1 - (coverageProb p #S : ℝ)) =
        (1 - (coverageProb p #S : ℝ)) ^ (#W - #A) := by
    rw [Finset.prod_congr rfl fun v hv ↦ ite_eq_right (Finset.mem_sdiff.mp hv).2,
      Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hAW]
  rw [hp1, hp2]

/-- Exact binomial law of the external neighborhood-union cardinality
`#(externalNeighborUnion G u)` under `G(V, p)`: for any `k`-tuple `u : Fin k → V` with `m`
distinct vertices (`m = #(Finset.univ.image u)`), `#(externalNeighborUnion G u)` has law
`Bin(|V| - m, 1 - (1 - p) ^ m)`. -/
theorem hasLaw_card_externalNeighborUnion_binomialRandom [Fintype V] [DecidableEq V]
    (p : unitInterval) {k : ℕ} (u : Fin k → V) :
    HasLaw (fun G : SimpleGraph V ↦ #(externalNeighborUnion G u))
      Bin(Fintype.card V - #(Finset.univ.image u), coverageProb p #(Finset.univ.image u))
      G(V, p) := by
  classical
  let S : Finset V := Finset.univ.image u
  let W : Finset V := Finset.univ \ S
  have hWcard : #W = Fintype.card V - #S := by
    simp [W, Finset.card_sdiff]
  refine ⟨(measurable_of_fintype_simpleGraph _).aemeasurable,
    Measure.ext_of_measureReal_singleton fun r ↦ ?_⟩
  rw [map_measureReal_apply (measurable_of_fintype_simpleGraph _) (measurableSet_singleton r),
    binomial_real_singleton]
  have hpre : (fun G : SimpleGraph V ↦ #(externalNeighborUnion G u)) ⁻¹' {r} =
      ⋃ A ∈ W.powersetCard r, {G : SimpleGraph V | externalNeighborUnion G u = A} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_powersetCard,
      Set.mem_ofPred_eq]
    constructor
    · intro hr
      refine ⟨externalNeighborUnion G u, ⟨?_, hr⟩, rfl⟩
      intro x hx
      rw [mem_externalNeighborUnion] at hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hx.2⟩
    · rintro ⟨A, ⟨_, hAr⟩, hGA⟩
      rw [hGA, hAr]
  have hdisj : Set.PairwiseDisjoint (↑(W.powersetCard r) : Set (Finset V))
      (fun A ↦ {G : SimpleGraph V | externalNeighborUnion G u = A}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpre, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ A ∈ W.powersetCard r,
      (G(V, p)).real {G : SimpleGraph V | externalNeighborUnion G u = A} =
        (coverageProb p #S : ℝ) ^ r *
          (1 - (coverageProb p #S : ℝ)) ^ (Fintype.card V - #S - r) := fun A hA ↦ by
    obtain ⟨hAW, hAr⟩ := Finset.mem_powersetCard.mp hA
    rw [externalNeighborUnion_prob_subset_eq p u hAW, hAr, hWcard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    hWcard]
  ring

/-- Exact expectation of the external neighborhood-union size for an injective `k`-tuple `u` in
`G(V, p)`:
$\mathbb{E}\bigl[\bigl|\bigcup_{i=0}^{k-1} N_G(u_i) \setminus \{u_0, \dots, u_{k-1}\}\bigr|\bigr]
= (|V| - k)(1 - (1 - p)^k)$. -/
theorem integral_card_externalNeighborUnion_binomialRandom [Fintype V] (p : unitInterval)
    {k : ℕ} {u : Fin k → V} (hu : Function.Injective u) :
    ∫ G, (#(externalNeighborUnion G u) : ℝ) ∂G(V, p) =
      ((Fintype.card V - k : ℕ) : ℝ) * (1 - (1 - (p : ℝ)) ^ k) := by
  classical
  have himg : #(Finset.univ.image u) = k := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  have hlaw := hasLaw_card_externalNeighborUnion_binomialRandom p u
  rw [himg] at hlaw
  have hmap : ∫ G, (#(externalNeighborUnion G u) : ℝ) ∂G(V, p) =
      ∫ r : ℕ, (r : ℝ) ∂Bin(Fintype.card V - k, coverageProb p k) := by
    rw [← hlaw.map_eq, integral_map (measurable_of_fintype_simpleGraph _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [hmap, integral_binomial, ← Nat.range_succ_eq_Iic]
  set m : ℕ := Fintype.card V - k
  set q : ℝ := (coverageProb p k : ℝ)
  have hq : q = 1 - (1 - (p : ℝ)) ^ k := coe_coverageProb p k
  have hsum :
      ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℝ) * q ^ r * (1 - q) ^ (m - r)) • (r : ℝ) =
        (m : ℝ) * q := by
    cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, smul_eq_mul, mul_zero, add_zero]
      have hterm : ∀ r ∈ Finset.range (m' + 1),
          (m' + 1).choose (r + 1) * q ^ (r + 1) * (1 - q) ^ (m' + 1 - (r + 1)) *
            ((r + 1 : ℕ) : ℝ) =
          ((m' + 1 : ℕ) : ℝ) * q *
            ((m'.choose r : ℝ) * q ^ r * (1 - q) ^ (m' - r)) := fun r _ ↦ by
        have hc : ((m' + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
            ((m' + 1 : ℕ) : ℝ) * (m'.choose r : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m' r).symm
        rw [Nat.succ_sub_succ, pow_succ]
        calc ((m' + 1).choose (r + 1) : ℝ) * (q ^ r * q) * (1 - q) ^ (m' - r) *
              ((r + 1 : ℕ) : ℝ)
            = (((m' + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
                (q * (q ^ r * (1 - q) ^ (m' - r))) := by ring
          _ = (((m' + 1 : ℕ) : ℝ) * (m'.choose r : ℝ)) *
                (q * (q ^ r * (1 - q) ^ (m' - r))) := by rw [hc]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbinom := add_pow q (1 - q) m'
      rw [add_sub_cancel, one_pow] at hbinom
      have h1 : (∑ r ∈ Finset.range (m' + 1), (m'.choose r : ℝ) * q ^ r * (1 - q) ^ (m' - r)) =
          1 := by
        calc _ = ∑ r ∈ Finset.range (m' + 1), q ^ r * (1 - q) ^ (m' - r) * (m'.choose r : ℝ) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 1 := hbinom.symm
      rw [h1, mul_one]
  simpa [hq] using hsum

/-- Finite-$n$ Chernoff + union upper bound on the probability that **some** $k$-tuple in
`G(V, p)` has external neighborhood union exceeding `(1 + δ) * (1 - (1 - p) ^ k) * |V|`. -/
theorem binomialRandom_real_exists_externalNeighborUnion_ge_le_exp [Fintype V] (p : unitInterval)
    (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (G(V, p)).real
        {G : SimpleGraph V |
          ∃ u : Fin k → V,
            (1 + δ) * ((1 - (1 - (p : ℝ)) ^ k) * (Fintype.card V : ℝ)) ≤
              (#(externalNeighborUnion G u) : ℝ)} ≤
      (Fintype.card V : ℝ) ^ k *
        Real.exp (-((1 - (1 - (p : ℝ)) ^ k) * ((Fintype.card V - k : ℕ) : ℝ)) *
          δ ^ 2 / (2 + 2 * δ / 3)) := by
  classical
  set q : ℝ := 1 - (1 - (p : ℝ)) ^ k
  have hq0 : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))
  let B : (Fin k → V) → Set (SimpleGraph V) := fun u ↦
    {G : SimpleGraph V |
      (1 + δ) * (q * (Fintype.card V : ℝ)) ≤ (#(externalNeighborUnion G u) : ℝ)}
  have hsub :
      {G : SimpleGraph V |
          ∃ u : Fin k → V,
            (1 + δ) * (q * (Fintype.card V : ℝ)) ≤ (#(externalNeighborUnion G u) : ℝ)} ⊆
        ⋃ u ∈ (Finset.univ : Finset (Fin k → V)), B u := by
    intro G ⟨u, hu⟩
    exact Set.mem_biUnion (Finset.mem_univ u) hu
  have hbound : ∀ u : Fin k → V,
      (G(V, p)).real (B u) ≤
        Real.exp (-(q * ((Fintype.card V - k : ℕ) : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) := by
    intro u
    set m : ℕ := #(Finset.univ.image u)
    have hmk : m ≤ k := (Finset.card_image_le).trans_eq (by simp)
    have hlaw := hasLaw_card_externalNeighborUnion_binomialRandom p u
    set qm : ℝ := (coverageProb p m : ℝ)
    have hqm_le : qm ≤ q := by
      simp only [qm, q, coe_coverageProb]
      have hpow : (1 - (p : ℝ)) ^ k ≤ (1 - (p : ℝ)) ^ m :=
        pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]) hmk
      linarith
    have hqm0 : 0 ≤ qm := (coverageProb p m).2.1
    set μm : ℝ := qm * ((Fintype.card V - m : ℕ) : ℝ)
    have hμm_le : μm ≤ q * (Fintype.card V : ℝ) := by
      have hcard_le : ((Fintype.card V - m : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le _ _)
      exact mul_le_mul hqm_le hcard_le (Nat.cast_nonneg _) hq0
    by_cases hm0 : m = 0
    · have hk0 : k = 0 := by
        by_contra hkne
        have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hkne⟩⟩
        have himg_pos : 0 < #(Finset.univ.image u) := Finset.card_pos.mpr (hne.image u)
        omega
      subst hk0
      have hq_zero : q = 0 := by simp [q]
      rw [hq_zero]
      simp only [zero_mul, neg_zero, zero_div, Real.exp_zero]
      exact measureReal_le_one
    · by_cases hμm_pos : 0 < μm
      · set target : ℝ := (1 + δ) * (q * (Fintype.card V : ℝ))
        set δ' : ℝ := target / μm - 1
        have hδ_le : δ ≤ δ' := by
          dsimp only [δ', target]
          rw [le_sub_iff_add_le, le_div_iff₀ hμm_pos]
          calc (δ + 1) * μm = (1 + δ) * μm := by ring
            _ ≤ (1 + δ) * (q * (Fintype.card V : ℝ)) :=
                mul_le_mul_of_nonneg_left hμm_le (by linarith)
        have hδ'0 : 0 ≤ δ' := hδ.trans hδ_le
        have htarget_eq : (1 + δ') * μm = target := by
          dsimp only [δ']
          field_simp [hμm_pos.ne']
          ring
        have hB_eq : B u = {G : SimpleGraph V |
            (1 + δ') * (((coverageProb p m : ℝ)) * ((Fintype.card V - m : ℕ) : ℝ)) ≤
              (#(externalNeighborUnion G u) : ℝ)} := by
          ext G
          simp only [B, Set.mem_ofPred_eq, target, μm, qm] at htarget_eq ⊢
          rw [htarget_eq]
        rw [hB_eq]
        have hch := measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial hlaw hδ'0
        refine hch.trans (Real.exp_le_exp.mpr ?_)
        have hden1 : 0 < 2 + 2 * δ / 3 := by linarith
        have hden2 : 0 < 2 + 2 * δ' / 3 := by linarith
        have hμ_ge_target : δ * (q * ((Fintype.card V - k : ℕ) : ℝ)) ≤ δ' * μm := by
          have h1 : δ' * μm = target - μm := by
            dsimp only [δ']
            field_simp [hμm_pos.ne']
          rw [h1]
          have h3 : q * ((Fintype.card V - k : ℕ) : ℝ) ≤ q * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) hq0
          dsimp only [target]
          nlinarith
        have hfrac : δ / (2 + 2 * δ / 3) ≤ δ' / (2 + 2 * δ' / 3) := by
          rw [div_le_div_iff₀ hden1 hden2]
          nlinarith
        have hprod :
            (δ * (q * ((Fintype.card V - k : ℕ) : ℝ))) * (δ / (2 + 2 * δ / 3)) ≤
              (δ' * μm) * (δ' / (2 + 2 * δ' / 3)) :=
          mul_le_mul hμ_ge_target hfrac (div_nonneg hδ hden1.le)
            (mul_nonneg hδ'0 hμm_pos.le)
        have hlhs : -(q * ((Fintype.card V - k : ℕ) : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3) =
            -((δ * (q * ((Fintype.card V - k : ℕ) : ℝ))) * (δ / (2 + 2 * δ / 3))) := by ring
        have hrhs : -((coverageProb p m : ℝ) * ((Fintype.card V - m : ℕ) : ℝ)) * δ' ^ 2 /
              (2 + 2 * δ' / 3) =
            -((δ' * μm) * (δ' / (2 + 2 * δ' / 3))) := by
          dsimp only [μm, qm]; ring
        rw [hlhs, hrhs]
        linarith
      · have hμm_zero : μm = 0 := le_antisymm (not_lt.mp hμm_pos)
          (mul_nonneg hqm0 (Nat.cast_nonneg _))
        rcases mul_eq_zero.mp hμm_zero with hqm0' | hVm0
        · have hp0 : (p : ℝ) = 0 := by
            have hpow1 : (1 - (p : ℝ)) ^ m = 1 := by
              simp only [qm, coe_coverageProb] at hqm0'
              linarith
            by_contra hpne
            have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hpne)
            have hlt : (1 - (p : ℝ)) ^ m < 1 :=
              pow_lt_one₀ (sub_nonneg.mpr p.2.2) (by linarith) hm0
            linarith
          have hq_zero : q = 0 := by simp [q, hp0]
          rw [hq_zero]
          simp only [zero_mul, neg_zero, zero_div, Real.exp_zero]
          exact measureReal_le_one
        · have hVk0 : Fintype.card V - k = 0 := by
            have hVm0' : Fintype.card V - m = 0 := Nat.cast_eq_zero.mp hVm0
            omega
          rw [hVk0]
          simp only [Nat.cast_zero, mul_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
          exact measureReal_le_one
  calc (G(V, p)).real
        {G : SimpleGraph V |
          ∃ u : Fin k → V,
            (1 + δ) * (q * (Fintype.card V : ℝ)) ≤ (#(externalNeighborUnion G u) : ℝ)}
      ≤ (G(V, p)).real (⋃ u ∈ (Finset.univ : Finset (Fin k → V)), B u) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin k → V)), (G(V, p)).real (B u) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin k → V)),
          Real.exp (-(q * ((Fintype.card V - k : ℕ) : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) :=
        Finset.sum_le_sum fun u _ ↦ hbound u
    _ = (Fintype.card V : ℝ) ^ k *
          Real.exp (-(q * ((Fintype.card V - k : ℕ) : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow]

/-- Asymptotic almost-sure neighborhood-coverage upper bound in `G(n, p)`: for fixed `k ≥ 1`,
constant edge probability `p` with `0 < p < 1`, and any `ε > 0`, as `n → ∞` the probability that
every `k`-tuple in `G(Fin n, p)` covers at most `(1 - (1 - p) ^ k + ε) * n` vertices tends to `1`.
-/
theorem tendsto_binomialRandom_real_forall_neighborUnion_le {k : ℕ} (hk : 1 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ∀ u : Fin k → Fin n,
            (#(neighborUnion G u) : ℝ) ≤ (1 - (1 - (p : ℝ)) ^ k + ε) * (n : ℝ)})
      atTop (nhds 1) := by
  set q : ℝ := 1 - (1 - (p : ℝ)) ^ k
  have hq_pos : 0 < q := by
    have hlt : (1 - (p : ℝ)) ^ k < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    dsimp only [q]; linarith
  set δ : ℝ := ε / (2 * q)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  set α : ℝ := q * δ ^ 2 / (2 + 2 * δ / 3)
  have hα_pos : 0 < α := by
    have hden : 0 < 2 + 2 * δ / 3 := by linarith
    exact div_pos (mul_pos hq_pos (sq_pos_of_pos hδ_pos)) hden
  have hgood_to_bad : ∀ n : ℕ, (2 * (k : ℝ)) / ε < (n : ℝ) →
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ∃ u : Fin k → Fin n,
            (1 - (1 - (p : ℝ)) ^ k + ε) * (n : ℝ) < (#(neighborUnion G u) : ℝ)} ≤
      (n : ℝ) ^ k * Real.exp (-(α * ((n - k : ℕ) : ℝ))) := by
    intro n hn_large
    have hsub :
        {G : SimpleGraph (Fin n) |
            ∃ u : Fin k → Fin n,
              (1 - (1 - (p : ℝ)) ^ k + ε) * (n : ℝ) < (#(neighborUnion G u) : ℝ)} ⊆
          {G : SimpleGraph (Fin n) |
            ∃ u : Fin k → Fin n,
              (1 + δ) * (q * (n : ℝ)) ≤ (#(externalNeighborUnion G u) : ℝ)} := by
      intro G ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have hcard : (#(neighborUnion G u) : ℝ) ≤ (#(externalNeighborUnion G u) : ℝ) + (k : ℝ) := by
        exact_mod_cast card_neighborUnion_le_card_externalNeighborUnion_add G u
      have hεn : (k : ℝ) < (ε / 2) * (n : ℝ) := by
        have h1 : 2 * (k : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_large
        linarith
      have hδq : (1 + δ) * (q * (n : ℝ)) = (q + ε / 2) * (n : ℝ) := by
        dsimp only [δ]
        field_simp [hq_pos.ne']
      dsimp only [q] at hδq ⊢
      linarith
    have hmon := measureReal_mono (μ := G(Fin n, p)) hsub (measure_ne_top _ _)
    have hch :=
      binomialRandom_real_exists_externalNeighborUnion_ge_le_exp (V := Fin n) p k hδ_pos.le
    simp only [Fintype.card_fin] at hch
    refine hmon.trans (hch.trans_eq ?_)
    congr 2
    dsimp only [α]
    ring
  have hbad_zero :
      Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ∃ u : Fin k → Fin n,
            (1 - (1 - (p : ℝ)) ^ k + ε) * (n : ℝ) < (#(neighborUnion G u) : ℝ)})
      atTop (nhds 0) := by
    have hupper_zero :
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-(α * ((n - k : ℕ) : ℝ))))
          atTop (nhds 0) := by
      have hexp_shift : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) ^ k * Real.exp (-(α * ((n - k : ℕ) : ℝ))) =
            Real.exp (α * (k : ℝ)) * ((n : ℝ) ^ k * Real.exp (-(α * (n : ℝ)))) := by
        filter_upwards [Filter.eventually_ge_atTop k] with n hnk
        rw [Nat.cast_sub hnk]
        have harg : -(α * ((n : ℝ) - (k : ℝ))) = α * (k : ℝ) + -(α * (n : ℝ)) := by ring
        rw [harg, Real.exp_add]
        ring
      have hpoly_exp :
          Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-(α * (n : ℝ)))) atTop (nhds 0) := by
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        have h2 : Tendsto (fun n : ℕ ↦ α * (n : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hα_pos tendsto_natCast_atTop_atTop
        have h3 := h1.comp h2
        have h4 :
            Tendsto (fun n : ℕ ↦ (α ^ k)⁻¹ * ((α * (n : ℝ)) ^ k * Real.exp (-(α * (n : ℝ)))))
              atTop (nhds ((α ^ k)⁻¹ * 0)) := h3.const_mul (α ^ k)⁻¹
        rw [mul_zero] at h4
        refine h4.congr fun n ↦ ?_
        rw [mul_pow]
        have hαk : α ^ k ≠ 0 := pow_ne_zero k hα_pos.ne'
        field_simp [hαk]
      have h5 := hpoly_exp.const_mul (Real.exp (α * (k : ℝ)))
      rw [mul_zero] at h5
      exact h5.congr' (hexp_shift.mono fun _ h ↦ h.symm)
    refine squeeze_zero_norm' ?_ hupper_zero
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 * (k : ℝ) / ε))] with n hn
    have hn_real : 2 * (k : ℝ) / ε < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hgood_to_bad n hn_real
  have hcompl : ∀ n : ℕ,
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ∀ u : Fin k → Fin n,
            (#(neighborUnion G u) : ℝ) ≤ (1 - (1 - (p : ℝ)) ^ k + ε) * (n : ℝ)} =
      1 - (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ∃ u : Fin k → Fin n,
            (1 - (1 - (p : ℝ)) ^ k + ε) * (n : ℝ) < (#(neighborUnion G u) : ℝ)} := fun n ↦ by
    have hset :
        {G : SimpleGraph (Fin n) |
          ∀ u : Fin k → Fin n,
            (#(neighborUnion G u) : ℝ) ≤ (1 - (1 - (p : ℝ)) ^ k + ε) * (n : ℝ)} =
        {G : SimpleGraph (Fin n) |
          ∃ u : Fin k → Fin n,
            (1 - (1 - (p : ℝ)) ^ k + ε) * (n : ℝ) < (#(neighborUnion G u) : ℝ)}ᶜ := by
      ext G
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_lt]
    rw [hset, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ∃ u : Fin k → Fin n,
            (1 - (1 - (p : ℝ)) ^ k + ε) * (n : ℝ) < (#(neighborUnion G u) : ℝ)})
      atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hbad_zero
  rw [sub_zero] at hlim
  exact hlim.congr fun n ↦ (hcompl n).symm

end RandomGraphExample

/-! ### 2. Example 2: Clique of size `⌈√c · n⌉ + 1` plus isolated vertices -/

section CliquePlusIsolatedExample

/-- The simple graph `G'` on `Fin n` consisting of a complete graph on the first `m` vertices
(`v.1 < m`) and isolated vertices on the remaining vertices (`m ≤ v.1`). -/
def cliquePlusIsolated (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.1 < m ∧ v.1 < m
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `cliquePlusIsolated n m`. -/
instance instDecidableRelCliquePlusIsolated (n m : ℕ) :
    DecidableRel (cliquePlusIsolated n m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.1 < m ∧ v.1 < m))

/-- Adjacency characterization for `cliquePlusIsolated n m`. -/
@[simp, grind =]
theorem cliquePlusIsolated_adj (n m : ℕ) (u v : Fin n) :
    (cliquePlusIsolated n m).Adj u v ↔ u ≠ v ∧ u.1 < m ∧ v.1 < m := by
  rfl

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun v : Fin n ↦ v.1 < m) = m := by
  let e : Fin m ↪ Fin n := Fin.castLEEmb hm
  have hmap : (Finset.univ : Finset (Fin m)).map e =
      Finset.univ.filter fun v : Fin n ↦ v.1 < m := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e,
      Fin.castLEEmb_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Degree of a vertex in `cliquePlusIsolated n m` when `m ≤ n`: vertices in the clique have
degree `m - 1`, and vertices outside have degree `0`. -/
theorem degree_cliquePlusIsolated {n m : ℕ} (hm : m ≤ n) (u : Fin n) :
    (cliquePlusIsolated n m).degree u = if u.1 < m then m - 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hu : u.1 < m
  · simp only [hu, ↓reduceIte]
    have hfilt : (cliquePlusIsolated n m).neighborFinset u =
        (Finset.univ.filter fun v : Fin n ↦ v.1 < m).erase u := by
      ext v
      simp only [mem_neighborFinset, cliquePlusIsolated_adj, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and, hu]
      exact ⟨fun ⟨hne, hv⟩ ↦ ⟨hne.symm, hv⟩, fun ⟨hne, hv⟩ ↦ ⟨hne.symm, hv⟩⟩
    have hu_mem : u ∈ Finset.univ.filter fun v : Fin n ↦ v.1 < m :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    rw [hfilt, Finset.card_erase_of_mem hu_mem, card_filter_val_lt hm]
  · simp only [hu, ↓reduceIte]
    have hemp : (cliquePlusIsolated n m).neighborFinset u = ∅ := by
      ext v
      simp [hu]
    rw [hemp, Finset.card_empty]

/-- Exact average degree of `cliquePlusIsolated n m` when `m ≤ n`:
$\overline{d}(G') = \frac{m (m - 1)}{n}$. -/
theorem averageDegree_cliquePlusIsolated {n m : ℕ} (hm : m ≤ n) :
    (cliquePlusIsolated n m).averageDegree = ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) / (n : ℝ) := by
  rw [averageDegree_eq_sum_degrees_div, Fintype.card_fin]
  congr 1
  have hsum : ∑ u : Fin n, ((cliquePlusIsolated n m).degree u : ℝ) =
      ∑ _u ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m), ((m - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [degree_cliquePlusIsolated hm u]
    split_ifs <;> simp
  rw [hsum, Finset.sum_const, card_filter_val_lt hm, nsmul_eq_mul]

/-- Average-degree lower bound for a clique of size $m = \lceil \sqrt{c}\, n \rceil + 1 \le n$
with remaining vertices isolated: whenever `0 < n`, `0 ≤ c`, and
`⌈√c * n⌉₊ + 1 ≤ n`, `cliquePlusIsolated n (⌈√c * n⌉₊ + 1)` has average degree at least `c * n`.
-/
theorem averageDegree_cliquePlusIsolated_ge {n : ℕ} (hn : 0 < n) {c : ℝ} (hc0 : 0 ≤ c)
    (hm : Nat.ceil (Real.sqrt c * (n : ℝ)) + 1 ≤ n) :
    c * (n : ℝ) ≤ (cliquePlusIsolated n (Nat.ceil (Real.sqrt c * (n : ℝ)) + 1)).averageDegree := by
  set r : ℕ := Nat.ceil (Real.sqrt c * (n : ℝ))
  have hr : Real.sqrt c * (n : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [averageDegree_cliquePlusIsolated hm, le_div_iff₀ hn_pos, Nat.add_sub_cancel]
  have hsq : c * (n : ℝ) * (n : ℝ) = (Real.sqrt c * (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc0]
    ring
  have h1 : (Real.sqrt c * (n : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg c) hn_pos.le) hr 2
  have h2 : (r : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) * (r : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  linarith

/-- Every neighborhood union in `cliquePlusIsolated n m` is contained in the `m`-vertex clique, so
its cardinality is at most `m` (regardless of `k`). -/
theorem card_neighborUnion_cliquePlusIsolated_le {n m : ℕ} (hm : m ≤ n) {k : ℕ}
    (u : Fin k → Fin n) :
    #(neighborUnion (cliquePlusIsolated n m) u) ≤ m := by
  have hsub : neighborUnion (cliquePlusIsolated n m) u ⊆
      Finset.univ.filter fun v : Fin n ↦ v.1 < m := by
    intro v hv
    obtain ⟨i, hadj⟩ := (mem_neighborUnion (cliquePlusIsolated n m) u v).mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.2⟩
  exact (Finset.card_le_card hsub).trans_eq (card_filter_val_lt hm)

/-- Uniform upper bound on `maxNeighborUnionCard` for `cliquePlusIsolated n m`:
$h(G') \le m$ for every $k \in \mathbb{N}$. -/
theorem maxNeighborUnionCard_cliquePlusIsolated_le {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (k : ℕ) :
    maxNeighborUnionCard (cliquePlusIsolated n m) k ≤ m := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [maxNeighborUnionCard_le_iff (cliquePlusIsolated n m) (Or.inr hne)]
  intro u
  exact card_neighborUnion_cliquePlusIsolated_le hm u

/-- Packaged tightness of the clique-plus-isolated construction: for every `0 < n` and `0 ≤ c`
with `⌈√c * n⌉₊ + 1 ≤ n`, there exists a simple graph `G'` on `Fin n` with
`c * n ≤ G'.averageDegree` such that for every `k` and every `k`-tuple `u : Fin k → Fin n`,
`#(neighborUnion G' u) ≤ ⌈√c * n⌉₊ + 1`. -/
theorem exists_cliquePlusIsolated_tight {n : ℕ} (hn : 0 < n) {c : ℝ} (hc0 : 0 ≤ c)
    (hm : Nat.ceil (Real.sqrt c * (n : ℝ)) + 1 ≤ n) :
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
      c * (n : ℝ) ≤ G'.averageDegree ∧
      ∀ (k : ℕ) (u : Fin k → Fin n),
        #(neighborUnion G' u) ≤ Nat.ceil (Real.sqrt c * (n : ℝ)) + 1 :=
  ⟨cliquePlusIsolated n (Nat.ceil (Real.sqrt c * (n : ℝ)) + 1),
    instDecidableRelCliquePlusIsolated n _,
    averageDegree_cliquePlusIsolated_ge hn hc0 hm,
    fun _ u ↦ card_neighborUnion_cliquePlusIsolated_le hm u⟩

end CliquePlusIsolatedExample

/-! ### 3. Concrete intended-domain non-vacuity witnesses -/

section NonVacuity

/-- Concrete non-`⊤`, non-`⊥` intended-domain witness verifying joint satisfiability of the main
neighborhood-coverage theorem (`exists_neighborUnion_ge`) and the regular `k = 2` complement
averaging bound (`exists_pair_neighborUnion_ge_of_isRegular`): on `Fin 6`, `G = cycleGraph 6` is
`2`-regular with `G ≠ ⊤`, `G ≠ ⊥`, average degree `2 = (1 / 3) * 6`, nontrivial complement common
neighbors (`0 < #(Gᶜ.neighborFinset 0 ∩ Gᶜ.neighborFinset 1)`), and `maxNeighborUnionCard G 2 = 4`;
simultaneously, `H = cliquePlusIsolated 10 5` is a non-regular, non-`⊤`, non-`⊥` graph on `Fin 10`
with average degree `2 = (1 / 5) * 10` and `maxNeighborUnionCard H 2 = 5`. -/
theorem exists_nontrivial_main_theorem_witness :
    (∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (_ : DecidableRel Gᶜ.Adj),
      G ≠ ⊤ ∧ G ≠ ⊥ ∧
      G.IsRegularOfDegree 2 ∧
      G.averageDegree = (1 / 3 : ℝ) * (Fintype.card (Fin 6) : ℝ) ∧
      0 < #(Gᶜ.neighborFinset (0 : Fin 6) ∩ Gᶜ.neighborFinset (1 : Fin 6)) ∧
      maxNeighborUnionCard G 2 = 4) ∧
    (∃ (H : SimpleGraph (Fin 10)) (_ : DecidableRel H.Adj),
      H ≠ ⊤ ∧ H ≠ ⊥ ∧ (¬ ∃ d : ℕ, H.IsRegularOfDegree d) ∧
      H.averageDegree = (1 / 5 : ℝ) * (Fintype.card (Fin 10) : ℝ) ∧
      maxNeighborUnionCard H 2 = 5) := by
  constructor
  · refine ⟨SimpleGraph.cycleGraph 6, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro htop
      have hadj : (SimpleGraph.cycleGraph 6).Adj (0 : Fin 6) (2 : Fin 6) := by
        rw [htop]
        decide
      exact (by decide : ¬ (SimpleGraph.cycleGraph 6).Adj (0 : Fin 6) (2 : Fin 6)) hadj
    · intro hbot
      have hadj : (SimpleGraph.cycleGraph 6).Adj (0 : Fin 6) (1 : Fin 6) := by decide
      rw [hbot] at hadj
      exact hadj
    · intro v
      exact SimpleGraph.cycleGraph_degree_three_le (n := 3) (v := v)
    · have hreg : (SimpleGraph.cycleGraph 6).IsRegularOfDegree 2 := fun v ↦
        SimpleGraph.cycleGraph_degree_three_le (n := 3) (v := v)
      rw [hreg.averageDegree_eq, Fintype.card_fin]
      norm_num
    · refine Finset.card_pos.mpr ⟨(3 : Fin 6), ?_⟩
      simp only [Finset.mem_inter, mem_neighborFinset, compl_adj]
      decide
    · refine le_antisymm ?_ ?_
      · rw [maxNeighborUnionCard_le_iff _ (Or.inr inferInstance)]
        intro u
        calc #(neighborUnion (SimpleGraph.cycleGraph 6) u)
            ≤ ∑ i : Fin 2, (SimpleGraph.cycleGraph 6).degree (u i) :=
              card_neighborUnion_le_sum (SimpleGraph.cycleGraph 6) u
          _ = ∑ _i : Fin 2, 2 := Finset.sum_congr rfl fun i _ ↦
              SimpleGraph.cycleGraph_degree_three_le (n := 3) (v := u i)
          _ = 4 := by norm_num
      · rw [le_maxNeighborUnionCard_iff _ (Or.inr inferInstance)]
        refine ⟨![(0 : Fin 6), (3 : Fin 6)], ?_⟩
        have hsub : ({(1 : Fin 6), 2, 4, 5} : Finset (Fin 6)) ⊆
            neighborUnion (SimpleGraph.cycleGraph 6) ![(0 : Fin 6), (3 : Fin 6)] := by
          intro x hx
          rw [mem_neighborUnion]
          fin_cases hx
          · exact ⟨0, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
        exact (by decide : 4 ≤ #({(1 : Fin 6), 2, 4, 5} : Finset (Fin 6))).trans
          (Finset.card_le_card hsub)
  · refine ⟨cliquePlusIsolated 10 5, instDecidableRelCliquePlusIsolated 10 5,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro htop
      have hadj : (cliquePlusIsolated 10 5).Adj (0 : Fin 10) (5 : Fin 10) := by
        rw [htop]
        decide
      exact (by decide : ¬ (cliquePlusIsolated 10 5).Adj (0 : Fin 10) (5 : Fin 10)) hadj
    · intro hbot
      have hadj : (cliquePlusIsolated 10 5).Adj (0 : Fin 10) (1 : Fin 10) := by decide
      rw [hbot] at hadj
      exact hadj
    · rintro ⟨d, hd⟩
      have h0 : (cliquePlusIsolated 10 5).degree (0 : Fin 10) = 4 := by
        rw [degree_cliquePlusIsolated (by omega)]; decide
      have h5 : (cliquePlusIsolated 10 5).degree (5 : Fin 10) = 0 := by
        rw [degree_cliquePlusIsolated (by omega)]; decide
      have hd0 := hd (0 : Fin 10)
      have hd5 := hd (5 : Fin 10)
      omega
    · rw [averageDegree_cliquePlusIsolated (by omega), Fintype.card_fin]
      norm_num
    · refine le_antisymm (maxNeighborUnionCard_cliquePlusIsolated_le (by omega) (by omega) 2) ?_
      rw [le_maxNeighborUnionCard_iff _ (Or.inr inferInstance)]
      refine ⟨![(0 : Fin 10), (1 : Fin 10)], ?_⟩
      have hsub : ({(0 : Fin 10), 1, 2, 3, 4} : Finset (Fin 10)) ⊆
          neighborUnion (cliquePlusIsolated 10 5) ![(0 : Fin 10), (1 : Fin 10)] := by
        intro x hx
        rw [mem_neighborUnion]
        fin_cases hx
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      exact (by decide : 5 ≤ #({(0 : Fin 10), 1, 2, 3, 4} : Finset (Fin 10))).trans
        (Finset.card_le_card hsub)

end NonVacuity

end Papers.arxiv_2604_27639
