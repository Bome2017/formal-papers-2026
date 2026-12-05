module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Abdulaziz, Thomas Ammer, Christoph
   Madlener, "Formal Primal-Dual Algorithm Analysis", arXiv:2604.20807,
   https://arxiv.org/abs/2604.20807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20807.MatchingLP
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Hungarian Method (`arXiv:2604.20807`, Section 3)

Formalizes Section 3 of *Formal Primal-Dual Algorithm Analysis* (`arXiv:2604.20807`):

* **Augmenting paths (`main.tex:770`)**: `IsAugmentingPath`.
* **PathSearch specification `(P1)`–`(P3)` (`main.tex:816-821`)**: `PathSearchFlag`,
  `PathSearchResult`, `PathSearchSpec`.
* **Algorithm 2 (`algo:hungarian`, `main.tex:791-806`) & Lemma 5 (`main.tex:823-826`)**:
  `hungarianLoop`, `hungarianMethod`, `hungarianMethod_correct`, and
  `hungarianMethod_eq_none_iff`.
* **Concrete verified alternating-forest `PathSearch` (`main.tex:828-835`)**:
  `alternatingForestPathSearch`, `alternatingForestPathSearchSpec`, and the unconditional
  instantiation `hungarianMethodConcrete` / `hungarianMethodConcrete_correct`.
-/

public section

namespace Papers.arxiv_2604_20807

section AugmentingAndSpec

variable {V : Type*} [DecidableEq V]

/-- An `M`-augmenting path `p` in `G` (`main.tex:770`): a subset `p ⊆ G.edgeSet` whose symmetric
difference `M ⊕ p` is a matching in `G` with strictly larger cardinality `|M ⊕ p| > |M|`. -/
structure IsAugmentingPath (G : SimpleGraph V) (M p : Finset (Sym2 V)) : Prop where
  /-- Every edge in `p` belongs to `G`. -/
  subset_edges : ∀ e ∈ p, e ∈ G.edgeSet
  /-- The symmetric difference `M ⊕ p` is a matching in `G`. -/
  matching_symmDiff : IsMatching G (symmDiff M p)
  /-- Augmentation strictly increases matching cardinality. -/
  card_lt : M.card < (symmDiff M p).card

/-- Status flag returned by `PathSearch` in Algorithm 2 (`main.tex:800-805`, `817-820`). -/
inductive PathSearchFlag
  /-- Dual LP is unbounded (witnessing infeasibility of perfect matchings). -/
  | dualUnbounded
  /-- Every vertex in `L` is already covered by `M`. -/
  | lMatched
  /-- A new mp-feasible potential and tight `M`-augmenting path were found. -/
  | nextIteration
  deriving DecidableEq

/-- Output record `(flag, π', p)` of `PathSearch` (`main.tex:800`). -/
structure PathSearchResult (V : Type*) where
  /-- Status flag controlling the top loop of Algorithm 2. -/
  flag : PathSearchFlag
  /-- Updated vertex potential `π'`. -/
  potential : V → ℝ
  /-- Tight augmenting path `p` (used when `flag = .nextIteration`). -/
  augPath : Finset (Sym2 V)

/-- Abstract specification `(P1)`–`(P3)` of the `PathSearch` subprocedure in Algorithm 2
(`main.tex:816-821`), mirroring the stepwise-refinement locale of the paper. -/
structure PathSearchSpec [Fintype V] (G : SimpleGraph V) (L R : Finset V) (w : Sym2 V → ℝ) where
  /-- Subprocedure `PathSearch(E, L, R, w, M, π)`. -/
  search : Finset (Sym2 V) → (V → ℝ) → PathSearchResult V
  /-- `(P1)`: `flag = dual-unbounded` implies the dual objective `π'(V)` is unbounded above. -/
  dualUnbounded_spec : ∀ M π,
    IsMatching (tightGraph G w π) M → IsMPFeasiblePotential G w π →
    (search M π).flag = .dualUnbounded →
    ∀ B : ℝ, ∃ π', IsMPFeasiblePotential G w π' ∧ B < potentialSum π'
  /-- `(P2)`: `flag = L-matched` implies `L ⊆ ⋃ M`. -/
  lMatched_spec : ∀ M π,
    IsMatching (tightGraph G w π) M → IsMPFeasiblePotential G w π →
    (search M π).flag = .lMatched →
    L ⊆ matchedVertices M
  /-- `(P3)`: `flag = next-iteration` yields an mp-feasible `π'` keeping `M` and `p` tight
  with `p` an `M`-augmenting path. -/
  nextIteration_spec : ∀ M π,
    IsMatching (tightGraph G w π) M → IsMPFeasiblePotential G w π →
    (search M π).flag = .nextIteration →
    IsMPFeasiblePotential G w (search M π).potential ∧
      (∀ e ∈ M, IsTight w (search M π).potential e) ∧
      (∀ e ∈ (search M π).augPath, IsTight w (search M π).potential e) ∧
      IsAugmentingPath G M (search M π).augPath

end AugmentingAndSpec

section HungarianTopLoop

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem isMatching_tightGraph_symmDiff {G : SimpleGraph V} {w : Sym2 V → ℝ} {π' : V → ℝ}
    {M p : Finset (Sym2 V)}
    (hMtight : ∀ e ∈ M, IsTight w π' e) (hptight : ∀ e ∈ p, IsTight w π' e)
    (haug : IsAugmentingPath G M p) :
    IsMatching (tightGraph G w π') (symmDiff M p) := by
  refine ⟨fun e he ↦ mem_edgeSet_tightGraph_iff.mpr ⟨haug.matching_symmDiff.subset_edges e he, ?_⟩,
    haug.matching_symmDiff.disjoint⟩
  rcases Finset.mem_symmDiff.mp he with ⟨heM, _⟩ | ⟨hep, _⟩
  · exact hMtight e heM
  · exact hptight e hep

/-- Main `while` loop of Algorithm 2 (`algo:hungarian`, `main.tex:800-805`), proved terminating
via well-founded recursion on `|L| - |M|`. Returns `none` for `infeasible` and `some M` for a
matching `M`. -/
def hungarianLoop {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (spec : PathSearchSpec G L R w) (hB : IsBipartition G L R)
    (M : Finset (Sym2 V)) (π : V → ℝ)
    (hM : IsMatching (tightGraph G w π) M) (hπ : IsMPFeasiblePotential G w π) :
    Option (Finset (Sym2 V)) :=
  if _h1 : (spec.search M π).flag = .dualUnbounded then none
  else if _h2 : (spec.search M π).flag = .lMatched then some M
  else
    have hflag : (spec.search M π).flag = .nextIteration := by
      cases h : (spec.search M π).flag <;> simp_all
    have hP3 := spec.nextIteration_spec M π hM hπ hflag
    have hM' : IsMatching (tightGraph G w (spec.search M π).potential)
        (symmDiff M (spec.search M π).augPath) :=
      isMatching_tightGraph_symmDiff hP3.2.1 hP3.2.2.1 hP3.2.2.2
    hungarianLoop spec hB (symmDiff M (spec.search M π).augPath)
      (spec.search M π).potential hM' hP3.1
termination_by L.card - M.card
decreasing_by
  have hle : (symmDiff M (spec.search M π).augPath).card ≤ L.card :=
    hP3.2.2.2.matching_symmDiff.card_le_left hB
  have hlt : M.card < (symmDiff M (spec.search M π).augPath).card := hP3.2.2.2.card_lt
  omega

/-- **Algorithm 2 (`algo:hungarian`, `main.tex:791-806`)**:
checks `|L| = |R|`, initializes `M = ∅`, and executes `hungarianLoop`. Returns `none` for
`infeasible` and `some M` for a min-weight perfect matching `M`. -/
def hungarianMethod {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (spec : PathSearchSpec G L R w) (hB : IsBipartition G L R)
    {π : V → ℝ} (hπ : IsMPFeasiblePotential G w π) :
    Option (Finset (Sym2 V)) :=
  if L.card ≠ R.card then none
  else hungarianLoop spec hB ∅ π (isMatching_empty _) hπ

private theorem hungarianLoop_spec {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (spec : PathSearchSpec G L R w) (hB : IsBipartition G L R) (hcard : L.card = R.card)
    (M : Finset (Sym2 V)) (π : V → ℝ)
    (hM : IsMatching (tightGraph G w π) M) (hπ : IsMPFeasiblePotential G w π) :
    match hungarianLoop spec hB M π hM hπ with
    | none => ¬ ∃ M' : Finset (Sym2 V), IsPerfectMatching G M'
    | some M_out => IsMinWeightPerfectMatching G w M_out := by
  rw [hungarianLoop]
  split_ifs with h1 h2
  · rintro ⟨M', hM'⟩
    obtain ⟨π', hπ', hgt⟩ :=
      spec.dualUnbounded_spec M π hM hπ h1 (matchingWeight w M')
    have hwd := potentialSum_le_matchingWeight_of_perfect hM' hπ'
    linarith
  · have hL : L ⊆ matchedVertices M := spec.lMatched_spec M π hM hπ h2
    have hMG : IsMatching G M := hM.mono (tightGraph_le G w π)
    have hperf : IsPerfectMatching G M := isPerfectMatching_of_left_subset hB hcard hMG hL
    have htight : ∀ e ∈ M, IsTight w π e := fun e he ↦
      (mem_edgeSet_tightGraph_iff.mp (hM.subset_edges e he)).2
    exact (isMinWeightPerfectMatching_of_mpFeasible_potential hperf hπ htight).1
  · have hflag : (spec.search M π).flag = .nextIteration := by
      cases h : (spec.search M π).flag <;> simp_all
    have hP3 := spec.nextIteration_spec M π hM hπ hflag
    have hM' : IsMatching (tightGraph G w (spec.search M π).potential)
        (symmDiff M (spec.search M π).augPath) :=
      isMatching_tightGraph_symmDiff hP3.2.1 hP3.2.2.1 hP3.2.2.2
    exact hungarianLoop_spec spec hB hcard (symmDiff M (spec.search M π).augPath)
      (spec.search M π).potential hM' hP3.1
termination_by L.card - M.card
decreasing_by
  have hle : (symmDiff M (spec.search M π).augPath).card ≤ L.card :=
    hP3.2.2.2.matching_symmDiff.card_le_left hB
  have hlt : M.card < (symmDiff M (spec.search M π).augPath).card := hP3.2.2.2.card_lt
  omega

/-- **Lemma 5 (`main.tex:823-826`) — Hungarian Method termination and correctness**:
Given a bipartite graph `(G, L, R)`, real edge weights `w`, an initially mp-feasible potential `π`,
and any `PathSearch` satisfying `(P1)`–`(P3)`, Algorithm 2 terminates (total function) and:
* if `G` has a perfect matching, it returns `some M` with `IsMinWeightPerfectMatching G w M`;
* if it returns `none` (`infeasible`), then `G` has no perfect matching. -/
theorem hungarianMethod_correct {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (spec : PathSearchSpec G L R w) (hB : IsBipartition G L R)
    {π : V → ℝ} (hπ : IsMPFeasiblePotential G w π) :
    match hungarianMethod spec hB hπ with
    | none => ¬ ∃ M : Finset (Sym2 V), IsPerfectMatching G M
    | some M => IsMinWeightPerfectMatching G w M := by
  unfold hungarianMethod
  split_ifs with hcard
  · rintro ⟨M, hM⟩
    exact hcard (hM.card_left_eq_card_right hB)
  · push Not at hcard
    exact hungarianLoop_spec spec hB hcard ∅ π (isMatching_empty _) hπ

/-- Corollary of Lemma 5: if a perfect matching exists, Algorithm 2 returns a min-weight perfect
matching (`main.tex:825`). -/
theorem hungarianMethod_returns_minWeight_of_exists_perfect {G : SimpleGraph V} {L R : Finset V}
    {w : Sym2 V → ℝ} (spec : PathSearchSpec G L R w) (hB : IsBipartition G L R)
    {π : V → ℝ} (hπ : IsMPFeasiblePotential G w π)
    (hex : ∃ M : Finset (Sym2 V), IsPerfectMatching G M) :
    ∃ M : Finset (Sym2 V),
      hungarianMethod spec hB hπ = some M ∧ IsMinWeightPerfectMatching G w M := by
  have hc := hungarianMethod_correct spec hB hπ
  cases hres : hungarianMethod spec hB hπ with
  | none =>
    rw [hres] at hc
    exact absurd hex hc
  | some M =>
    rw [hres] at hc
    exact ⟨M, rfl, hc⟩

/-- Corollary of Lemma 5: Algorithm 2 returns `infeasible` (`none`) iff no perfect matching
exists. -/
theorem hungarianMethod_eq_none_iff {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (spec : PathSearchSpec G L R w) (hB : IsBipartition G L R)
    {π : V → ℝ} (hπ : IsMPFeasiblePotential G w π) :
    hungarianMethod spec hB hπ = none ↔ ¬ ∃ M : Finset (Sym2 V), IsPerfectMatching G M := by
  have hc := hungarianMethod_correct spec hB hπ
  cases hres : hungarianMethod spec hB hπ with
  | none =>
    rw [hres] at hc
    exact ⟨fun _ ↦ hc, fun _ ↦ rfl⟩
  | some M =>
    rw [hres] at hc
    exact ⟨(fun h ↦ by cases h), fun hno ↦ absurd ⟨M, hc.isPerfectMatching⟩ hno⟩

end HungarianTopLoop

section AlternatingForestPathSearch

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def afLeft (H : SimpleGraph V) (L R : Finset V) (M : Finset (Sym2 V)) :
    ℕ → Finset V
  | 0 => L \ matchedVertices M
  | k + 1 => by
    classical
    exact afLeft H L R M k ∪
      L.filter fun u ↦ ∃ v ∈ R, (∃ u' ∈ afLeft H L R M k, H.Adj u' v) ∧ s(u, v) ∈ M

private noncomputable def afRight (H : SimpleGraph V) (L R : Finset V) (M : Finset (Sym2 V))
    (k : ℕ) : Finset V := by
  classical
  exact R.filter fun v ↦ ∃ u ∈ afLeft H L R M k, H.Adj u v

private theorem afLeft_subset_left (H : SimpleGraph V) (L R : Finset V) (M : Finset (Sym2 V))
    (k : ℕ) : afLeft H L R M k ⊆ L := by
  induction k with
  | zero => exact Finset.sdiff_subset
  | succ k ih =>
    classical
    exact Finset.union_subset ih (Finset.filter_subset _ L)

private theorem afRight_subset_right (H : SimpleGraph V) (L R : Finset V) (M : Finset (Sym2 V))
    (k : ℕ) : afRight H L R M k ⊆ R := by
  classical
  exact Finset.filter_subset _ R

private theorem afLeft_mono (H : SimpleGraph V) (L R : Finset V) (M : Finset (Sym2 V))
    {i j : ℕ} (h : i ≤ j) : afLeft H L R M i ⊆ afLeft H L R M j := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    classical
    exact ih.trans Finset.subset_union_left

private theorem afRight_mono (H : SimpleGraph V) (L R : Finset V) (M : Finset (Sym2 V))
    {i j : ℕ} (h : i ≤ j) : afRight H L R M i ⊆ afRight H L R M j := by
  classical
  intro v hv
  obtain ⟨hvR, u, hu, huv⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvR, u, afLeft_mono H L R M h hu, huv⟩

private theorem afLeft_fixpoint (H : SimpleGraph V) (L R : Finset V) (M : Finset (Sym2 V)) :
    afLeft H L R M (L.card + 1) = afLeft H L R M L.card := by
  classical
  have hstep_eq : ∀ k, afLeft H L R M (k + 1) = afLeft H L R M k →
      ∀ m, afLeft H L R M (k + m) = afLeft H L R M k := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih =>
      change afLeft H L R M (k + m + 1) = afLeft H L R M k
      simp only [afLeft, ih]
      exact hk
  by_contra hne
  have hstrict : ∀ k ≤ L.card, afLeft H L R M k ⊂ afLeft H L R M (k + 1) := by
    intro k hk
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ hne ?_⟩
    have h1 := hstep_eq k heq.symm (L.card + 1 - k)
    have h2 := hstep_eq k heq.symm (L.card - k)
    have hk1 : k + (L.card + 1 - k) = L.card + 1 := by omega
    have hk2 : k + (L.card - k) = L.card := by omega
    rw [hk1] at h1
    rw [hk2] at h2
    exact h1.trans h2.symm
  have hcard : ∀ k ≤ L.card + 1, k ≤ (afLeft H L R M k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt := Finset.card_lt_card (hstrict k (by omega))
      have ih' := ih (by omega)
      omega
  have hge := hcard (L.card + 1) le_rfl
  have hle := Finset.card_le_card (afLeft_subset_left H L R M (L.card + 1))
  omega

private theorem mem_afLeft_of_matched_mem_afRight {H : SimpleGraph V} {L R : Finset V}
    {M : Finset (Sym2 V)} {u v : V} (huL : u ∈ L) (hv : v ∈ afRight H L R M L.card)
    (huvM : s(u, v) ∈ M) : u ∈ afLeft H L R M L.card := by
  classical
  obtain ⟨hvR, u', hu', hu'v⟩ := Finset.mem_filter.mp hv
  have hmem : u ∈ afLeft H L R M (L.card + 1) :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huL, v, hvR, ⟨u', hu', hu'v⟩, huvM⟩)
  rwa [afLeft_fixpoint] at hmem

private theorem exists_even_alt_path {H : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition H L R) {M : Finset (Sym2 V)} (hM : IsMatching H M) :
    ∀ (k : ℕ) (u : V),
      u ∈ afLeft H L R M k → (∀ j < k, u ∉ afLeft H L R M j) →
      ∃ p : Finset (Sym2 V),
        (∀ e ∈ p, e ∈ H.edgeSet) ∧
        IsMatching H (symmDiff M p) ∧
        (symmDiff M p).card = M.card ∧
        u ∉ matchedVertices (symmDiff M p) ∧
        (∀ e ∈ p, ∀ y ∈ R, y ∈ e → ∃ j < k, y ∈ afRight H L R M j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro u hu0 _
    have hsd : symmDiff M (∅ : Finset (Sym2 V)) = M := by
      ext e
      simp [Finset.mem_symmDiff]
    refine ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_, by rw [hsd], ?_,
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · rw [hsd]; exact hM
    · rw [hsd]; exact (Finset.mem_sdiff.mp hu0).2
  | succ k ih =>
    intro u huk1 hfirst
    have hunotk : u ∉ afLeft H L R M k := hfirst k (Nat.lt_succ_self k)
    have hfilt : u ∈ L.filter fun x ↦
        ∃ v ∈ R, (∃ u' ∈ afLeft H L R M k, H.Adj u' v) ∧ s(x, v) ∈ M := by
      rcases Finset.mem_union.mp huk1 with h | h
      · exact absurd h hunotk
      · exact h
    obtain ⟨huL, v, hvR, ⟨u', hu'k, hu'v⟩, huvM⟩ := Finset.mem_filter.mp hfilt
    have hvnot : ∀ j < k, v ∉ afRight H L R M j := by
      intro j hj hvj
      obtain ⟨_, w, hwj, hwv⟩ := Finset.mem_filter.mp hvj
      have hu_j1 : u ∈ afLeft H L R M (j + 1) :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huL, v, hvR, ⟨w, hwj, hwv⟩, huvM⟩)
      exact hfirst (j + 1) (Nat.succ_lt_succ hj) hu_j1
    have hu'first : ∀ j < k, u' ∉ afLeft H L R M j := by
      intro j hj hu'j
      exact hvnot j hj (Finset.mem_filter.mpr ⟨hvR, u', hu'j, hu'v⟩)
    obtain ⟨p', hp'E, hM', hcard', hu'free, hp'R⟩ := ih u' hu'k hu'first
    set M' := symmDiff M p'
    have hv_not_p' : ∀ e ∈ p', v ∉ e := by
      intro e hep' hve
      obtain ⟨j, hjk, hvj⟩ := hp'R e hep' v hvR hve
      exact hvnot j hjk hvj
    have huv_not_p' : s(u, v) ∉ p' := fun h ↦ hv_not_p' _ h (Sym2.mem_mk_right u v)
    have hu'v_not_p' : s(u', v) ∉ p' := fun h ↦ hv_not_p' _ h (Sym2.mem_mk_right u' v)
    have huvM' : s(u, v) ∈ M' := Finset.mem_symmDiff.mpr (Or.inl ⟨huvM, huv_not_p'⟩)
    have huu' : u ≠ u' := fun heq ↦ hunotk (heq ▸ hu'k)
    have hu'v_not_M : s(u', v) ∉ M := by
      intro hmem
      have heq := hM.eq_of_mem hmem huvM (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨hbad, _⟩
      · exact huu' h.symm
      · exact absurd (hbad ▸ hvR)
          (Finset.disjoint_left.mp hB.disjoint (afLeft_subset_left H L R M k hu'k))
    have hu'v_not_M' : s(u', v) ∉ M' := by
      intro hmem
      rcases Finset.mem_symmDiff.mp hmem with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hu'v_not_M h1
      · exact hu'v_not_p' h2
    have hne_edges : s(u', v) ≠ s(u, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨hbad, _⟩
      · exact huu' h.symm
      · exact absurd (hbad ▸ hvR)
          (Finset.disjoint_left.mp hB.disjoint (afLeft_subset_left H L R M k hu'k))
    let p : Finset (Sym2 V) := insert s(u', v) (insert s(u, v) p')
    have hsymm : symmDiff M p = insert s(u', v) (M'.erase s(u, v)) := by
      ext e
      simp only [p, M', Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
      by_cases he1 : e = s(u', v)
      · subst he1
        simp [hu'v_not_M, hu'v_not_p', hne_edges]
      · by_cases he2 : e = s(u, v)
        · subst he2
          simp [huvM, huv_not_p', hne_edges.symm]
        · simp [he1, he2]
    have hM'' : IsMatching H (insert s(u', v) (M'.erase s(u, v))) := by
      refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne x hx₁ hx₂ ↦ ?_⟩
      · rcases Finset.mem_insert.mp he with rfl | he'
        · exact hu'v
        · exact hM'.subset_edges e (Finset.mem_of_mem_erase he')
      · have hdisj_new : ∀ e ∈ M'.erase s(u, v), ∀ x : V, x ∈ s(u', v) → x ∉ e := by
          intro e heM' x hxu'v hxe
          obtain ⟨hene, heM'0⟩ := Finset.mem_erase.mp heM'
          rcases Sym2.mem_iff.mp hxu'v with rfl | rfl
          · exact hu'free (mem_matchedVertices.mpr ⟨e, heM'0, hxe⟩)
          · exact hene (hM'.eq_of_mem heM'0 huvM' hxe (Sym2.mem_mk_right u x))
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · exact hne rfl
        · exact hdisj_new e₂ h₂' x hx₁ hx₂
        · exact hdisj_new e₁ h₁' x hx₂ hx₁
        · exact hM'.disjoint e₁ (Finset.mem_of_mem_erase h₁')
            e₂ (Finset.mem_of_mem_erase h₂') hne x hx₁ hx₂
    refine ⟨p, ?_, hsymm ▸ hM'', ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hu'v
      · rcases Finset.mem_insert.mp he' with rfl | hep'
        · exact hM.subset_edges _ huvM
        · exact hp'E e hep'
    · rw [hsymm, Finset.card_insert_of_notMem (fun h ↦ hu'v_not_M' (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem huvM']
      have hpos : 0 < M'.card := Finset.card_pos.mpr ⟨s(u, v), huvM'⟩
      omega
    · rw [hsymm, mem_matchedVertices]
      rintro ⟨e, he, hue⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact huu' rfl
        · exact Finset.disjoint_left.mp hB.disjoint huL hvR
      · obtain ⟨hene, heM'0⟩ := Finset.mem_erase.mp he'
        exact hene (hM'.eq_of_mem heM'0 huvM' hue (Sym2.mem_mk_left u v))
    · intro e he y hyR hye
      have hvk : v ∈ afRight H L R M k := Finset.mem_filter.mpr ⟨hvR, u', hu'k, hu'v⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hye with rfl | rfl
        · exact absurd hyR
            (Finset.disjoint_left.mp hB.disjoint (afLeft_subset_left H L R M k hu'k))
        · exact ⟨k, Nat.lt_succ_self k, hvk⟩
      · rcases Finset.mem_insert.mp he' with rfl | hep'
        · rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact absurd hyR (Finset.disjoint_left.mp hB.disjoint huL)
          · exact ⟨k, Nat.lt_succ_self k, hvk⟩
        · obtain ⟨j, hjk, hyj⟩ := hp'R e hep' y hyR hye
          exact ⟨j, Nat.lt_trans hjk (Nat.lt_succ_self k), hyj⟩

private theorem exists_tight_augmentingPath_of_free {H : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition H L R) {M : Finset (Sym2 V)} (hM : IsMatching H M)
    (hfree : ∃ v ∈ afRight H L R M L.card, v ∉ matchedVertices M) :
    ∃ p : Finset (Sym2 V), IsAugmentingPath H M p := by
  classical
  have hexk : ∃ k, ∃ v ∈ afRight H L R M k, v ∉ matchedVertices M := ⟨L.card, hfree⟩
  let k₀ : ℕ := Nat.find hexk
  obtain ⟨v, hvk₀, hvfree⟩ := Nat.find_spec hexk
  have hvnot : ∀ j < k₀, v ∉ afRight H L R M j := fun j hj hvj ↦
    Nat.find_min hexk hj ⟨v, hvj, hvfree⟩
  obtain ⟨hvR, u, huk₀, huv⟩ := Finset.mem_filter.mp hvk₀
  have hufirst : ∀ j < k₀, u ∉ afLeft H L R M j := fun j hj huj ↦
    hvnot j hj (Finset.mem_filter.mpr ⟨hvR, u, huj, huv⟩)
  obtain ⟨p', hp'E, hM', hcard', hufree, hp'R⟩ := exists_even_alt_path hB hM k₀ u huk₀ hufirst
  set M' := symmDiff M p'
  have hv_not_p' : ∀ e ∈ p', v ∉ e := fun e hep' hve ↦ by
    obtain ⟨j, hjk, hvj⟩ := hp'R e hep' v hvR hve
    exact hvnot j hjk hvj
  have hvfree' : v ∉ matchedVertices M' := by
    rw [mem_matchedVertices]
    rintro ⟨e, heM', hve⟩
    rcases Finset.mem_symmDiff.mp heM' with ⟨heM, _⟩ | ⟨hep', _⟩
    · exact hvfree (mem_matchedVertices.mpr ⟨e, heM, hve⟩)
    · exact hv_not_p' e hep' hve
  have huv_not_p' : s(u, v) ∉ p' := fun h ↦ hv_not_p' _ h (Sym2.mem_mk_right u v)
  have huv_not_M : s(u, v) ∉ M := fun h ↦
    hvfree (mem_matchedVertices.mpr ⟨s(u, v), h, Sym2.mem_mk_right u v⟩)
  have huv_not_M' : s(u, v) ∉ M' := fun h ↦
    hvfree' (mem_matchedVertices.mpr ⟨s(u, v), h, Sym2.mem_mk_right u v⟩)
  let p : Finset (Sym2 V) := insert s(u, v) p'
  have hsymm : symmDiff M p = insert s(u, v) M' := by
    ext e
    simp only [p, M', Finset.mem_symmDiff, Finset.mem_insert]
    by_cases he : e = s(u, v)
    · subst he
      simp [huv_not_M, huv_not_p']
    · simp [he]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | hep'
    · exact huv
    · exact hp'E e hep'
  · rw [hsymm]
    refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne x hx₁ hx₂ ↦ ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | heM'
      · exact huv
      · exact hM'.subset_edges e heM'
    · have hdisj_new : ∀ e ∈ M', ∀ x : V, x ∈ s(u, v) → x ∉ e := by
        intro e heM' x hxuv hxe
        rcases Sym2.mem_iff.mp hxuv with rfl | rfl
        · exact hufree (mem_matchedVertices.mpr ⟨e, heM', hxe⟩)
        · exact hvfree' (mem_matchedVertices.mpr ⟨e, heM', hxe⟩)
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact hne rfl
      · exact hdisj_new e₂ h₂' x hx₁ hx₂
      · exact hdisj_new e₁ h₁' x hx₂ hx₁
      · exact hM'.disjoint e₁ h₁' e₂ h₂' hne x hx₁ hx₂
  · rw [hsymm, Finset.card_insert_of_notMem huv_not_M', hcard']
    omega

private noncomputable def mpPdaUpdate (S T : Finset V) (π : V → ℝ) (δ : ℝ) (x : V) : ℝ :=
  if x ∈ S then π x + δ else if x ∈ T then π x - δ else π x

private theorem potentialSum_mpPdaUpdate {S T : Finset V} (hdisj : Disjoint S T)
    (π : V → ℝ) (δ : ℝ) :
    potentialSum (mpPdaUpdate S T π δ) =
      potentialSum π + ((S.card : ℝ) - (T.card : ℝ)) * δ := by
  have hpt : ∀ x : V, mpPdaUpdate S T π δ x =
      π x + (if x ∈ S then δ else 0) - (if x ∈ T then δ else 0) := by
    intro x
    by_cases hxS : x ∈ S
    · have hxT : x ∉ T := Finset.disjoint_left.mp hdisj hxS
      simp only [mpPdaUpdate, hxS, hxT, ↓reduceIte, sub_zero]
    · by_cases hxT : x ∈ T
      · simp only [mpPdaUpdate, hxS, hxT, ↓reduceIte, add_zero]
      · simp only [mpPdaUpdate, hxS, hxT, ↓reduceIte, add_zero, sub_zero]
  simp only [potentialSum_eq_sum, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem afRight_card_lt_afLeft_card {H : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition H L R) {M : Finset (Sym2 V)} (hM : IsMatching H M)
    (hnotL : ¬ L ⊆ matchedVertices M)
    (hallMatched : ∀ v ∈ afRight H L R M L.card, v ∈ matchedVertices M) :
    (afRight H L R M L.card).card < (afLeft H L R M L.card).card := by
  classical
  set S := afLeft H L R M L.card
  set T := afRight H L R M L.card
  have hmap : ∀ v ∈ T, ∃! u : V, u ∈ S ∧ s(u, v) ∈ M := by
    intro v hvT
    obtain ⟨e, heM, hve⟩ := mem_matchedVertices.mp (hallMatched v hvT)
    obtain ⟨u, huL, v', hv'R, rfl⟩ := hB.exists_mem_L_R (hM.subset_edges e heM)
    have hvv' : v = v' := by
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact absurd (afRight_subset_right H L R M L.card hvT)
          (Finset.disjoint_left.mp hB.disjoint huL)
      · rfl
    subst hvv'
    have huS : u ∈ S := mem_afLeft_of_matched_mem_afRight huL hvT heM
    refine ⟨u, ⟨huS, heM⟩, ?_⟩
    rintro u' ⟨hu'S, hu'vM⟩
    have heq := hM.eq_of_mem hu'vM heM (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨hbad, _⟩
    · exact h
    · exact absurd (hbad ▸ hv'R)
        (Finset.disjoint_left.mp hB.disjoint (afLeft_subset_left H L R M L.card hu'S))
  have hle : T.card ≤ (S ∩ matchedVertices M).card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ if h : v ∈ T then (hmap v h).choose else v) ?_ ?_
    · intro v hvT
      have hvT' : v ∈ T := Finset.mem_coe.mp hvT
      have hspec := (hmap v hvT').choose_spec.1
      simp only [Finset.mem_coe, hvT', ↓reduceDIte]
      exact Finset.mem_inter.mpr
        ⟨hspec.1, mem_matchedVertices.mpr ⟨s((hmap v hvT').choose, v), hspec.2,
          Sym2.mem_mk_left _ _⟩⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_coe] at hv₁ hv₂
      simp only [hv₁, hv₂, ↓reduceDIte] at heq
      have hs₁ := (hmap v₁ hv₁).choose_spec.1
      have hs₂ := (hmap v₂ hv₂).choose_spec.1
      have hsame := hM.eq_of_mem hs₁.2 (heq ▸ hs₂.2) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      rcases Sym2.eq_iff.mp hsame with ⟨_, h⟩ | ⟨hbad, _⟩
      · exact h
      · exact absurd (hbad ▸ afRight_subset_right H L R M L.card hv₂)
          (Finset.disjoint_left.mp hB.disjoint (afLeft_subset_left H L R M L.card hs₁.1))
  have hstrict : (S ∩ matchedVertices M) ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ hnotL ?_⟩
    intro u huL
    by_contra hufree
    have hu0 : u ∈ afLeft H L R M 0 := Finset.mem_sdiff.mpr ⟨huL, hufree⟩
    have huS : u ∈ S := afLeft_mono H L R M (Nat.zero_le _) hu0
    exact hufree (Finset.mem_inter.mp (heq.symm ▸ huS)).2
  exact lt_of_le_of_lt hle (Finset.card_lt_card hstrict)

private noncomputable def crossEdges (G : SimpleGraph V) (S T R : Finset V) :
    Finset (V × V) := by
  classical
  exact (S ×ˢ (R \ T)).filter fun p ↦ G.Adj p.1 p.2

private theorem mpPdaUpdate_step_properties {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R) {M : Finset (Sym2 V)} {π : V → ℝ}
    (hM : IsMatching (tightGraph G w π) M) (hπ : IsMPFeasiblePotential G w π)
    (hne : (crossEdges G (afLeft (tightGraph G w π) L R M L.card)
      (afRight (tightGraph G w π) L R M L.card) R).Nonempty) :
    let H := tightGraph G w π
    let S := afLeft H L R M L.card
    let T := afRight H L R M L.card
    let ε := (crossEdges G S T R).inf' hne fun p ↦ w s(p.1, p.2) - (π p.1 + π p.2)
    let π' := mpPdaUpdate S T π ε
    IsMPFeasiblePotential G w π' ∧
      IsMatching (tightGraph G w π') M ∧
      T.card < (afRight (tightGraph G w π') L R M L.card).card := by
  classical
  intro H S T ε π'
  have hSL : S ⊆ L := afLeft_subset_left H L R M L.card
  have hTR : T ⊆ R := afRight_subset_right H L R M L.card
  have hdisjST : Disjoint S T := Disjoint.mono hSL hTR hB.disjoint
  have hε_pos : 0 < ε := by
    simp only [ε, Finset.lt_inf'_iff]
    rintro ⟨u, v⟩ hp
    obtain ⟨hprod, huv⟩ := Finset.mem_filter.mp hp
    obtain ⟨huS, hvRT⟩ := Finset.mem_product.mp hprod
    obtain ⟨hvR, hvnotT⟩ := Finset.mem_sdiff.mp hvRT
    have huv' : G.Adj u v := huv
    have huS' : u ∈ S := huS
    have hvR' : v ∈ R := hvR
    have hvnotT' : v ∉ T := hvnotT
    have hle : π u + π v ≤ w s(u, v) := hπ.edge_le s(u, v) huv'
    have hne_tight : π u + π v ≠ w s(u, v) := fun heq ↦ by
      have ht : IsTight w π s(u, v) := isTight_iff.mpr heq
      exact hvnotT' (Finset.mem_filter.mpr ⟨hvR', u, huS', huv', ht⟩)
    change 0 < w s(u, v) - (π u + π v)
    exact sub_pos.mpr (lt_of_le_of_ne hle hne_tight)
  have hπ'_feas : IsMPFeasiblePotential G w π' := by
    refine ⟨fun e he ↦ ?_⟩
    obtain ⟨u, huL, v, hvR, rfl⟩ := hB.exists_mem_L_R he
    have huv : G.Adj u v := he
    have horig : π u + π v ≤ w s(u, v) := hπ.edge_le s(u, v) huv
    have hu_notT : u ∉ T := fun h ↦ Finset.disjoint_left.mp hB.disjoint huL (hTR h)
    have hv_notS : v ∉ S := fun h ↦ Finset.disjoint_left.mp hB.disjoint (hSL h) hvR
    simp only [edgePotentialSum_mk, π', mpPdaUpdate, hu_notT, hv_notS, ↓reduceIte]
    by_cases huS : u ∈ S <;> by_cases hvT : v ∈ T
    · simp only [huS, hvT, ↓reduceIte]
      linarith
    · simp only [huS, hvT, ↓reduceIte]
      have hmem : (u, v) ∈ crossEdges G S T R :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨huS, Finset.mem_sdiff.mpr ⟨hvR, hvT⟩⟩, huv⟩
      have hε_le : ε ≤ w s(u, v) - (π u + π v) :=
        Finset.inf'_le (fun p : V × V ↦ w s(p.1, p.2) - (π p.1 + π p.2)) hmem
      linarith
    · simp only [huS, hvT, ↓reduceIte]
      linarith
    · simp only [huS, hvT, ↓reduceIte]
      exact horig
  have hM_tight' : ∀ e ∈ M, IsTight w π' e := by
    intro e heM
    have heH : e ∈ H.edgeSet := hM.subset_edges e heM
    obtain ⟨heG, htight⟩ := mem_edgeSet_tightGraph_iff.mp heH
    obtain ⟨u, huL, v, hvR, rfl⟩ := hB.exists_mem_L_R heG
    have hu_notT : u ∉ T := fun h ↦ Finset.disjoint_left.mp hB.disjoint huL (hTR h)
    have hv_notS : v ∉ S := fun h ↦ Finset.disjoint_left.mp hB.disjoint (hSL h) hvR
    have hiff : u ∈ S ↔ v ∈ T := by
      constructor
      · intro huS
        exact Finset.mem_filter.mpr ⟨hvR, u, huS, heG, htight⟩
      · intro hvT
        exact mem_afLeft_of_matched_mem_afRight huL hvT heM
    rw [isTight_iff, edgePotentialSum_mk] at htight ⊢
    simp only [π', mpPdaUpdate, hu_notT, hv_notS, ↓reduceIte]
    by_cases huS : u ∈ S
    · have hvT : v ∈ T := hiff.mp huS
      simp only [huS, hvT, ↓reduceIte]
      linarith
    · have hvT : v ∉ T := fun h ↦ huS (hiff.mpr h)
      simp only [huS, hvT, ↓reduceIte]
      exact htight
  have hM' : IsMatching (tightGraph G w π') M :=
    ⟨fun e he ↦ mem_edgeSet_tightGraph_iff.mpr
      ⟨(mem_edgeSet_tightGraph_iff.mp (hM.subset_edges e he)).1, hM_tight' e he⟩, hM.disjoint⟩
  have hsub_LR : ∀ k ≤ L.card,
      afLeft H L R M k ⊆ afLeft (tightGraph G w π') L R M k ∧
        afRight H L R M k ⊆ afRight (tightGraph G w π') L R M k := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Finset.Subset.refl _, fun v hv ↦ ?_⟩
      obtain ⟨hvR, u, hu0, huv, htight⟩ := Finset.mem_filter.mp hv
      have huS : u ∈ S := afLeft_mono H L R M (Nat.zero_le _) hu0
      have hvT : v ∈ T := afRight_mono H L R M (Nat.zero_le _) hv
      have hv_notS : v ∉ S := Finset.disjoint_right.mp hdisjST hvT
      have htight' : IsTight w π' s(u, v) := by
        rw [isTight_iff, edgePotentialSum_mk] at htight ⊢
        simp only [π', mpPdaUpdate, huS, hvT, hv_notS, ↓reduceIte]
        linarith
      exact Finset.mem_filter.mpr ⟨hvR, u, hu0, huv, htight'⟩
    | succ k ih =>
      obtain ⟨ihL, ihR⟩ := ih (Nat.le_of_succ_le hk)
      have hL_succ : afLeft H L R M (k + 1) ⊆ afLeft (tightGraph G w π') L R M (k + 1) := by
        intro u hu
        rcases Finset.mem_union.mp hu with huk | hfilt
        · exact Finset.mem_union_left _ (ihL huk)
        · obtain ⟨huL, v, hvR, ⟨u', hu'k, hu'v⟩, huvM⟩ := Finset.mem_filter.mp hfilt
          have hvRk : v ∈ afRight H L R M k := Finset.mem_filter.mpr ⟨hvR, u', hu'k, hu'v⟩
          have hvRk' : v ∈ afRight (tightGraph G w π') L R M k := ihR hvRk
          obtain ⟨_, w', hw'k, hw'v⟩ := Finset.mem_filter.mp hvRk'
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨huL, v, hvR, ⟨w', hw'k, hw'v⟩, huvM⟩)
      refine ⟨hL_succ, fun v hv ↦ ?_⟩
      obtain ⟨hvR, u, huk1, huv, htight⟩ := Finset.mem_filter.mp hv
      have huS : u ∈ S := afLeft_mono H L R M hk huk1
      have hvT : v ∈ T := afRight_mono H L R M hk hv
      have hv_notS : v ∉ S := Finset.disjoint_right.mp hdisjST hvT
      have htight' : IsTight w π' s(u, v) := by
        rw [isTight_iff, edgePotentialSum_mk] at htight ⊢
        simp only [π', mpPdaUpdate, huS, hvT, hv_notS, ↓reduceIte]
        linarith
      exact Finset.mem_filter.mpr ⟨hvR, u, hL_succ huk1, huv, htight'⟩
  obtain ⟨hS_sub, hT_sub⟩ := hsub_LR L.card le_rfl
  obtain ⟨⟨u₀, v₀⟩, hp₀, hε_eq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun p : V × V ↦ w s(p.1, p.2) - (π p.1 + π p.2))
  obtain ⟨hprod₀, hu₀v₀⟩ := Finset.mem_filter.mp hp₀
  obtain ⟨hu₀S, hv₀RT⟩ := Finset.mem_product.mp hprod₀
  obtain ⟨hv₀R, hv₀notT⟩ := Finset.mem_sdiff.mp hv₀RT
  have hu₀S' : u₀ ∈ S := hu₀S
  have hv₀R' : v₀ ∈ R := hv₀R
  have hv₀notT' : v₀ ∉ T := hv₀notT
  have hu₀v₀' : G.Adj u₀ v₀ := hu₀v₀
  have hv₀_notS : v₀ ∉ S := fun h ↦ Finset.disjoint_left.mp hB.disjoint (hSL h) hv₀R'
  have htight₀ : IsTight w π' s(u₀, v₀) := by
    rw [isTight_iff, edgePotentialSum_mk]
    simp only [π', mpPdaUpdate, hu₀S', hv₀_notS, hv₀notT', ↓reduceIte]
    have hε₀ : ε = w s(u₀, v₀) - (π u₀ + π v₀) := hε_eq
    linarith
  have hv₀T' : v₀ ∈ afRight (tightGraph G w π') L R M L.card :=
    Finset.mem_filter.mpr ⟨hv₀R', u₀, hS_sub hu₀S', hu₀v₀', htight₀⟩
  have hssub : T ⊂ afRight (tightGraph G w π') L R M L.card :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub, fun heq ↦ hv₀notT' (heq ▸ hv₀T')⟩
  exact ⟨hπ'_feas, hM', Finset.card_lt_card hssub⟩

private noncomputable def afSearchLoop {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R) (M : Finset (Sym2 V)) (π : V → ℝ)
    (hM : IsMatching (tightGraph G w π) M) (hπ : IsMPFeasiblePotential G w π) :
    PathSearchResult V := by
  classical
  exact if L ⊆ matchedVertices M then
    ⟨.lMatched, π, ∅⟩
  else if hfree : ∃ v ∈ afRight (tightGraph G w π) L R M L.card, v ∉ matchedVertices M then
    have hBH : IsBipartition (tightGraph G w π) L R :=
      ⟨hB.disjoint, hB.union_eq_univ, fun u v huv ↦ hB.adj_sides u v huv.1⟩
    have hexp := exists_tight_augmentingPath_of_free hBH hM hfree
    ⟨.nextIteration, π, hexp.choose⟩
  else if hne : (crossEdges G (afLeft (tightGraph G w π) L R M L.card)
      (afRight (tightGraph G w π) L R M L.card) R).Nonempty then
    have hstep := mpPdaUpdate_step_properties hB hM hπ hne
    have hT_le :
        (afRight (tightGraph G w (mpPdaUpdate (afLeft (tightGraph G w π) L R M L.card)
          (afRight (tightGraph G w π) L R M L.card) π
          ((crossEdges G (afLeft (tightGraph G w π) L R M L.card)
            (afRight (tightGraph G w π) L R M L.card) R).inf' hne
            fun p ↦ w s(p.1, p.2) - (π p.1 + π p.2)))) L R M L.card).card ≤ R.card :=
      Finset.card_le_card (afRight_subset_right _ _ _ _ _)
    have hT_lt :
        (afRight (tightGraph G w π) L R M L.card).card <
        (afRight (tightGraph G w (mpPdaUpdate (afLeft (tightGraph G w π) L R M L.card)
          (afRight (tightGraph G w π) L R M L.card) π
          ((crossEdges G (afLeft (tightGraph G w π) L R M L.card)
            (afRight (tightGraph G w π) L R M L.card) R).inf' hne
            fun p ↦ w s(p.1, p.2) - (π p.1 + π p.2)))) L R M L.card).card := hstep.2.2
    afSearchLoop hB M (mpPdaUpdate (afLeft (tightGraph G w π) L R M L.card)
      (afRight (tightGraph G w π) L R M L.card) π
      ((crossEdges G (afLeft (tightGraph G w π) L R M L.card)
        (afRight (tightGraph G w π) L R M L.card) R).inf' hne
        fun p ↦ w s(p.1, p.2) - (π p.1 + π p.2))) hstep.2.1 hstep.1
  else
    ⟨.dualUnbounded, π, ∅⟩
termination_by R.card - (afRight (tightGraph G w π) L R M L.card).card
decreasing_by omega

private theorem afSearchLoop_spec {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R) (M : Finset (Sym2 V)) (π : V → ℝ)
    (hM : IsMatching (tightGraph G w π) M) (hπ : IsMPFeasiblePotential G w π) :
    let res := afSearchLoop hB M π hM hπ
    (res.flag = .dualUnbounded →
      ∀ B : ℝ, ∃ π', IsMPFeasiblePotential G w π' ∧ B < potentialSum π') ∧
    (res.flag = .lMatched → L ⊆ matchedVertices M) ∧
    (res.flag = .nextIteration →
      IsMPFeasiblePotential G w res.potential ∧
        (∀ e ∈ M, IsTight w res.potential e) ∧
        (∀ e ∈ res.augPath, IsTight w res.potential e) ∧
        IsAugmentingPath G M res.augPath) := by
  classical
  dsimp only
  rw [afSearchLoop]
  split_ifs with hL hfree hne
  · exact ⟨(fun h ↦ by cases h), (fun _ ↦ hL), (fun h ↦ by cases h)⟩
  · have hBH : IsBipartition (tightGraph G w π) L R :=
      ⟨hB.disjoint, hB.union_eq_univ, fun u v huv ↦ hB.adj_sides u v huv.1⟩
    have hexp := exists_tight_augmentingPath_of_free hBH hM hfree
    have haugH : IsAugmentingPath (tightGraph G w π) M hexp.choose := hexp.choose_spec
    refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ ?_⟩
    refine ⟨hπ, fun e he ↦ (mem_edgeSet_tightGraph_iff.mp (hM.subset_edges e he)).2,
      fun e he ↦ (mem_edgeSet_tightGraph_iff.mp (haugH.subset_edges e he)).2,
      ⟨fun e he ↦ (mem_edgeSet_tightGraph_iff.mp (haugH.subset_edges e he)).1,
        haugH.matching_symmDiff.mono (tightGraph_le G w π), haugH.card_lt⟩⟩
  · have hstep := mpPdaUpdate_step_properties hB hM hπ hne
    have hT_le :
        (afRight (tightGraph G w (mpPdaUpdate (afLeft (tightGraph G w π) L R M L.card)
          (afRight (tightGraph G w π) L R M L.card) π
          ((crossEdges G (afLeft (tightGraph G w π) L R M L.card)
            (afRight (tightGraph G w π) L R M L.card) R).inf' hne
            fun p ↦ w s(p.1, p.2) - (π p.1 + π p.2)))) L R M L.card).card ≤ R.card :=
      Finset.card_le_card (afRight_subset_right _ _ _ _ _)
    have hT_lt :
        (afRight (tightGraph G w π) L R M L.card).card <
        (afRight (tightGraph G w (mpPdaUpdate (afLeft (tightGraph G w π) L R M L.card)
          (afRight (tightGraph G w π) L R M L.card) π
          ((crossEdges G (afLeft (tightGraph G w π) L R M L.card)
            (afRight (tightGraph G w π) L R M L.card) R).inf' hne
            fun p ↦ w s(p.1, p.2) - (π p.1 + π p.2)))) L R M L.card).card := hstep.2.2
    exact afSearchLoop_spec hB M _ hstep.2.1 hstep.1
  · refine ⟨fun _ B ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
    set H := tightGraph G w π
    set S := afLeft H L R M L.card
    set T := afRight H L R M L.card
    have hBH : IsBipartition H L R :=
      ⟨hB.disjoint, hB.union_eq_univ, fun u v huv ↦ hB.adj_sides u v huv.1⟩
    have hallMatched : ∀ v ∈ T, v ∈ matchedVertices M := fun v hv ↦ by
      by_contra hnot
      exact hfree ⟨v, hv, hnot⟩
    have hcard_lt : T.card < S.card := afRight_card_lt_afLeft_card hBH hM hL hallMatched
    have hSL : S ⊆ L := afLeft_subset_left H L R M L.card
    have hTR : T ⊆ R := afRight_subset_right H L R M L.card
    have hdisjST : Disjoint S T := Disjoint.mono hSL hTR hB.disjoint
    let δ : ℝ := max 0 (B - potentialSum π) + 1
    have hδ_pos : 0 < δ := by
      have : 0 ≤ max (0 : ℝ) (B - potentialSum π) := le_max_left _ _
      linarith
    refine ⟨mpPdaUpdate S T π δ, ⟨fun e he ↦ ?_⟩, ?_⟩
    · obtain ⟨u, huL, v, hvR, rfl⟩ := hB.exists_mem_L_R he
      have huv : G.Adj u v := he
      have horig : π u + π v ≤ w s(u, v) := hπ.edge_le s(u, v) huv
      have hu_notT : u ∉ T := fun h ↦ Finset.disjoint_left.mp hB.disjoint huL (hTR h)
      have hv_notS : v ∉ S := fun h ↦ Finset.disjoint_left.mp hB.disjoint (hSL h) hvR
      simp only [edgePotentialSum_mk, mpPdaUpdate, hu_notT, hv_notS, ↓reduceIte]
      by_cases huS : u ∈ S <;> by_cases hvT : v ∈ T
      · simp only [huS, hvT, ↓reduceIte]
        linarith
      · exfalso
        exact hne ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨huS, Finset.mem_sdiff.mpr ⟨hvR, hvT⟩⟩, huv⟩⟩
      · simp only [huS, hvT, ↓reduceIte]
        linarith
      · simp only [huS, hvT, ↓reduceIte]
        exact horig
    · rw [potentialSum_mpPdaUpdate hdisjST π δ]
      have hdiff : (1 : ℝ) ≤ (S.card : ℝ) - (T.card : ℝ) := by
        have h1 : T.card + 1 ≤ S.card := hcard_lt
        have h1R : (T.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast h1
        linarith
      have hmax : B - potentialSum π ≤ max 0 (B - potentialSum π) := le_max_right _ _
      nlinarith
termination_by R.card - (afRight (tightGraph G w π) L R M L.card).card
decreasing_by omega

/-- Concrete alternating-forest `PathSearch` implementation (`main.tex:828-835`) combining
alternating forest growth with primal-dual adjustments. -/
noncomputable def alternatingForestPathSearch {G : SimpleGraph V} {L R : Finset V}
    {w : Sym2 V → ℝ} (hB : IsBipartition G L R) (M : Finset (Sym2 V)) (π : V → ℝ) :
    PathSearchResult V := by
  classical
  exact if h : IsMatching (tightGraph G w π) M ∧ IsMPFeasiblePotential G w π then
    afSearchLoop hB M π h.1 h.2
  else
    ⟨.dualUnbounded, π, ∅⟩

private theorem alternatingForestPathSearch_eq {G : SimpleGraph V} {L R : Finset V}
    {w : Sym2 V → ℝ} (hB : IsBipartition G L R) {M : Finset (Sym2 V)} {π : V → ℝ}
    (hM : IsMatching (tightGraph G w π) M) (hπ : IsMPFeasiblePotential G w π) :
    alternatingForestPathSearch (w := w) hB M π = afSearchLoop hB M π hM hπ := by
  classical
  unfold alternatingForestPathSearch
  split_ifs with h
  · rfl
  · exact absurd ⟨hM, hπ⟩ h

/-- Verification that `alternatingForestPathSearch` satisfies `(P1)`–`(P3)` for every bipartite
graph `(G, L, R)` and every real weight function `w` (`main.tex:817-821`, `828-835`). -/
noncomputable def alternatingForestPathSearchSpec {G : SimpleGraph V} {L R : Finset V}
    {w : Sym2 V → ℝ} (hB : IsBipartition G L R) : PathSearchSpec G L R w where
  search := alternatingForestPathSearch (w := w) hB
  dualUnbounded_spec M π hM hπ hflag := by
    rw [alternatingForestPathSearch_eq hB hM hπ] at hflag
    exact (afSearchLoop_spec hB M π hM hπ).1 hflag
  lMatched_spec M π hM hπ hflag := by
    rw [alternatingForestPathSearch_eq hB hM hπ] at hflag
    exact (afSearchLoop_spec hB M π hM hπ).2.1 hflag
  nextIteration_spec M π hM hπ hflag := by
    rw [alternatingForestPathSearch_eq hB hM hπ] at hflag ⊢
    exact (afSearchLoop_spec hB M π hM hπ).2.2 hflag

/-- End-to-end concrete Hungarian Method instantiated with `alternatingForestPathSearchSpec`
(zero abstract subprocedure assumptions). -/
noncomputable def hungarianMethodConcrete {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R) {π : V → ℝ} (hπ : IsMPFeasiblePotential G w π) :
    Option (Finset (Sym2 V)) :=
  hungarianMethod (alternatingForestPathSearchSpec hB) hB hπ

/-- Total correctness of `hungarianMethodConcrete` on every bipartite graph with real weights
and any initially mp-feasible potential. -/
theorem hungarianMethodConcrete_correct {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R) {π : V → ℝ} (hπ : IsMPFeasiblePotential G w π) :
    match hungarianMethodConcrete hB hπ with
    | none => ¬ ∃ M : Finset (Sym2 V), IsPerfectMatching G M
    | some M => IsMinWeightPerfectMatching G w M :=
  hungarianMethod_correct (alternatingForestPathSearchSpec hB) hB hπ

/-- If a perfect matching exists, `hungarianMethodConcrete` returns a min-weight perfect
matching. -/
theorem hungarianMethodConcrete_returns_minWeight_of_exists_perfect {G : SimpleGraph V}
    {L R : Finset V} {w : Sym2 V → ℝ} (hB : IsBipartition G L R)
    {π : V → ℝ} (hπ : IsMPFeasiblePotential G w π)
    (hex : ∃ M : Finset (Sym2 V), IsPerfectMatching G M) :
    ∃ M : Finset (Sym2 V),
      hungarianMethodConcrete hB hπ = some M ∧ IsMinWeightPerfectMatching G w M :=
  hungarianMethod_returns_minWeight_of_exists_perfect
    (alternatingForestPathSearchSpec hB) hB hπ hex

/-- `hungarianMethodConcrete` returns `none` iff no perfect matching exists. -/
theorem hungarianMethodConcrete_eq_none_iff {G : SimpleGraph V} {L R : Finset V}
    {w : Sym2 V → ℝ} (hB : IsBipartition G L R)
    {π : V → ℝ} (hπ : IsMPFeasiblePotential G w π) :
    hungarianMethodConcrete hB hπ = none ↔ ¬ ∃ M : Finset (Sym2 V), IsPerfectMatching G M :=
  hungarianMethod_eq_none_iff (alternatingForestPathSearchSpec hB) hB hπ

end AlternatingForestPathSearch

end Papers.arxiv_2604_20807
