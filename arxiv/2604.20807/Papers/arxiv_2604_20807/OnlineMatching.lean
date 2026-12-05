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
public import Mathlib.Analysis.Complex.Exponential
public import CslibFrontier.Algorithms.Online.BipartiteMatching.Ranking
import CslibFrontier.Probability.TupleSampler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Bipartite Matching and RANKING (`arXiv:2604.20807`, Section 4)

Formalizes Section 4 of *Formal Primal-Dual Algorithm Analysis* (`arXiv:2604.20807`):

* **Algorithm 3 (`algo:ranking`, `main.tex:852-865`)**: `rankingStep`, `rankingDetOnGraph`,
  `expectedRankingSize` operating directly on a finite bipartite graph `(G, L, R)` and an arrival
  order `ω : List V` of the online side `R`.
* **Bridge to `CslibFrontier.Algorithms.Online.BipartiteMatching.Ranking`**:
  `arrivalsOfGraph`, `card_rankingDetOnGraph_eq_cslib`, and `expectedRankingSize_eq_cslib`.
* **Matrix-LP Randomized Primal-Dual Bound (`main.tex:878-896`)**:
  `ranking_grid_bound_via_matrix_lp`, connecting `LinearProgram.expected_primal_dual_bound` and
  `MatchingLP.incidenceMatrix` directly to the Devanur–Jain–Kleinberg dual potentials
  `djkDualLeft`/`djkDualRight`.
* **Theorem 6 (`main.tex:873-876`)**: `ranking_expected_size_ge` and `ranking_competitive_ratio`
  establishing `1 - 1 / Real.exp 1 ≤ expectedRankingSize G L ω / n` for any instance with a
  maximum-cardinality matching of size `n > 0`.
-/

open Cslib.Algorithms.Online.BipartiteMatching
open Matrix

public section

namespace Papers.arxiv_2604_20807

section OnlineRankingDefs

variable {V : Type*}

/-- Offline neighborhood `γ(u) ∩ L` of an arriving online vertex `u`, viewed as a `Finset` in the
subtype `{v : V // v ∈ L}`. -/
noncomputable def offlineNeighbors (G : SimpleGraph V) (L : Finset V) (u : V) :
    Finset {v : V // v ∈ L} := by
  classical
  exact L.attach.filter fun v ↦ G.Adj v.1 u

theorem mem_offlineNeighbors_iff {G : SimpleGraph V} {L : Finset V} {u : V}
    {v : {x : V // x ∈ L}} :
    v ∈ offlineNeighbors G L u ↔ G.Adj v.1 u := by
  classical
  simp [offlineNeighbors]

/-- Arrival sequence `List (Finset {v // v ∈ L})` induced by an arrival order `ω : List V` of
the online side (`main.tex:859`, `869`). -/
noncomputable def arrivalsOfGraph (G : SimpleGraph V) (L : Finset V) (ω : List V) :
    List (Finset {v : V // v ∈ L}) :=
  ω.map (offlineNeighbors G L)

@[simp]
theorem length_arrivalsOfGraph (G : SimpleGraph V) (L : Finset V) (ω : List V) :
    (arrivalsOfGraph G L ω).length = ω.length :=
  List.length_map _

/-- A valid arrival order `ω` of the online side `R`: a duplicate-free enumeration of `R`
(`main.tex:859`, `869`). -/
structure IsArrivalOrder (R : Finset V) (ω : List V) : Prop where
  /-- Every online vertex arrives at most once. -/
  nodup : ω.Nodup
  /-- The vertices arriving in `ω` are precisely `R`. -/
  mem_iff : ∀ u : V, u ∈ ω ↔ u ∈ R

/-- A maximum-cardinality matching in `G` (`main.tex:874`). -/
structure IsMaxCardMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop where
  /-- `M` is a matching in `G`. -/
  isMatching : IsMatching G M
  /-- No matching in `G` has strictly larger cardinality. -/
  card_ge : ∀ M' : Finset (Sym2 V), IsMatching G M' → M'.card ≤ M.card

variable [Fintype V] [DecidableEq V]

/-- One step of Algorithm 3 (`main.tex:861-862`): given offline permutation `σ`, current matching
`M`, and arriving vertex `u`, match `u` to the unmatched neighbor `v ∈ γ(u) ∩ L` minimizing
`σ(v)`, if one exists. -/
noncomputable def rankingStep (G : SimpleGraph V) (L : Finset V)
    (σ : {v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L}))
    (M : Finset (Sym2 V)) (u : V) : Finset (Sym2 V) :=
  let U : Finset {v : V // v ∈ L} :=
    (offlineNeighbors G L u).filter fun v ↦ v.1 ∉ matchedVertices M
  match minByKey (fun v ↦ (σ v : ℕ)) (Fin.val_injective.comp σ.injective) U with
  | some v => insert s(v.1, u) M
  | none => M

/-- Auxiliary fold executing Algorithm 3 from an initial matching `M` over remaining arrivals
`ω`. -/
noncomputable def rankingDetOnGraphFrom (G : SimpleGraph V) (L : Finset V)
    (σ : {v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L})) :
    Finset (Sym2 V) → List V → Finset (Sym2 V)
  | M, [] => M
  | M, u :: rest => rankingDetOnGraphFrom G L σ (rankingStep G L σ M u) rest

/-- Deterministic execution of Algorithm 3 (`algo:ranking`, `main.tex:852-865`) on `(G, L, ω)`
for a fixed permutation `σ` of the offline vertices `L`. -/
noncomputable def rankingDetOnGraph (G : SimpleGraph V) (L : Finset V)
    (σ : {v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L})) (ω : List V) :
    Finset (Sym2 V) :=
  rankingDetOnGraphFrom G L σ ∅ ω

/-- Expected matching cardinality `𝔼_{M ~ RANKING(G, ω)}[|M|]` over a uniformly random
permutation `σ` of `L` (`main.tex:860`, `875`). -/
noncomputable def expectedRankingSize (G : SimpleGraph V) (L : Finset V) (ω : List V) : ℝ :=
  (∑ σ : {v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L}),
      ((rankingDetOnGraph G L σ ω).card : ℝ)) /
    (Fintype.card ({v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L})) : ℝ)

end OnlineRankingDefs

section RankingBridgeAndTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

private def matchedLeftSub (L : Finset V) (M : Finset (Sym2 V)) : Finset {v : V // v ∈ L} :=
  Finset.univ.filter fun v ↦ v.1 ∈ matchedVertices M

private theorem mem_matchedLeftSub {L : Finset V} {M : Finset (Sym2 V)} {v : {x : V // x ∈ L}} :
    v ∈ matchedLeftSub L M ↔ v.1 ∈ matchedVertices M := by
  simp [matchedLeftSub]

private theorem rankingStep_spec {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R)
    (σ : {v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L}))
    {M : Finset (Sym2 V)} (hM : IsMatching G M) {u : V} (huR : u ∈ R)
    (hu_free : u ∉ matchedVertices M) :
    IsMatching G (rankingStep G L σ M u) ∧
      matchedLeftSub L (rankingStep G L σ M u) =
        updateMatched (matchedLeftSub L M)
          (onlineStep (matchedLeftSub L M) (offlineNeighbors G L u)
            ((rankingDet σ).choose [] (matchedLeftSub L M) (offlineNeighbors G L u))) ∧
      (∀ w ∈ R, w ≠ u → w ∉ matchedVertices M → w ∉ matchedVertices (rankingStep G L σ M u)) := by
  have hfilt_eq :
      ((offlineNeighbors G L u).filter fun v ↦ v.1 ∉ matchedVertices M) =
        offlineNeighbors G L u \ matchedLeftSub L M := by
    ext v
    simp [Finset.mem_filter, Finset.mem_sdiff, mem_matchedLeftSub]
  have honline :
      onlineStep (matchedLeftSub L M) (offlineNeighbors G L u)
          ((rankingDet σ).choose [] (matchedLeftSub L M) (offlineNeighbors G L u)) =
        minByKey (fun v ↦ (σ v : ℕ)) (Fin.val_injective.comp σ.injective)
          (offlineNeighbors G L u \ matchedLeftSub L M) := by
    exact onlineStep_rankingByKey (fun v ↦ (σ v : ℕ)) (Fin.val_injective.comp σ.injective)
      [] (matchedLeftSub L M) (offlineNeighbors G L u)
  rw [honline]
  unfold rankingStep
  dsimp only
  rw [hfilt_eq]
  cases hm : minByKey (fun v ↦ (σ v : ℕ)) (Fin.val_injective.comp σ.injective)
      (offlineNeighbors G L u \ matchedLeftSub L M) with
  | none =>
    refine ⟨hM, rfl, fun _ _ _ h ↦ h⟩
  | some v =>
    obtain ⟨hvU, _⟩ := (minByKey_eq_some_iff _ _ _ v).mp hm
    obtain ⟨hvN, hvnotS⟩ := Finset.mem_sdiff.mp hvU
    have hvadj : G.Adj v.1 u := mem_offlineNeighbors_iff.mp hvN
    have hvfree : v.1 ∉ matchedVertices M := fun h ↦ hvnotS (mem_matchedLeftSub.mpr h)
    refine ⟨⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne x hx₁ hx₂ ↦ ?_⟩, ?_, ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | heM
      · exact hvadj
      · exact hM.subset_edges e heM
    · have hdisj_new : ∀ e ∈ M, ∀ x : V, x ∈ s(v.1, u) → x ∉ e := by
        intro e heM x hxvu hxe
        rcases Sym2.mem_iff.mp hxvu with rfl | rfl
        · exact hvfree (mem_matchedVertices.mpr ⟨e, heM, hxe⟩)
        · exact hu_free (mem_matchedVertices.mpr ⟨e, heM, hxe⟩)
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact hne rfl
      · exact hdisj_new e₂ h₂' x hx₁ hx₂
      · exact hdisj_new e₁ h₁' x hx₂ hx₁
      · exact hM.disjoint e₁ h₁' e₂ h₂' hne x hx₁ hx₂
    · ext x
      simp only [mem_matchedLeftSub, updateMatched, Finset.mem_insert, mem_matchedVertices]
      constructor
      · rintro ⟨e, he, hxe⟩
        rcases he with rfl | heM
        · rcases Sym2.mem_iff.mp hxe with hx | hx
          · exact Or.inl (Subtype.ext hx)
          · exact absurd (hx ▸ huR) (Finset.disjoint_left.mp hB.disjoint x.2)
        · exact Or.inr ⟨e, heM, hxe⟩
      · rintro (rfl | ⟨e, heM, hxe⟩)
        · exact ⟨s(x.1, u), Or.inl rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨e, Or.inr heM, hxe⟩
    · intro w hwR hwu hwfree
      rw [mem_matchedVertices]
      rintro ⟨e, he, hwe⟩
      rcases Finset.mem_insert.mp he with rfl | heM
      · rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact Finset.disjoint_left.mp hB.disjoint v.2 hwR
        · exact hwu rfl
      · exact hwfree (mem_matchedVertices.mpr ⟨e, heM, hwe⟩)

private theorem rankingDetOnGraphFrom_spec {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R)
    (σ : {v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L})) :
    ∀ (ω : List V) (hist : List (Finset {v : V // v ∈ L})) (M : Finset (Sym2 V)),
      IsMatching G M → ω.Nodup → (∀ u ∈ ω, u ∈ R ∧ u ∉ matchedVertices M) →
      IsMatching G (rankingDetOnGraphFrom G L σ M ω) ∧
        matchedLeftSub L (rankingDetOnGraphFrom G L σ M ω) =
          (rankingDet σ).matchedLeftFrom hist (matchedLeftSub L M) (arrivalsOfGraph G L ω) := by
  intro ω
  induction ω with
  | nil =>
    intro hist M hM _ _
    exact ⟨hM, rfl⟩
  | cons u rest ih =>
    intro hist M hM hnodup hRfree
    obtain ⟨hu_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨huR, hufree⟩ := hRfree u List.mem_cons_self
    obtain ⟨hM1, hS1, hrest_free1⟩ := rankingStep_spec hB σ hM huR hufree
    have hrest_cond : ∀ w ∈ rest, w ∈ R ∧ w ∉ matchedVertices (rankingStep G L σ M u) := by
      intro w hw
      obtain ⟨hwR, hwfree⟩ := hRfree w (List.mem_cons_of_mem u hw)
      exact ⟨hwR, hrest_free1 w hwR (fun heq ↦ hu_not_rest (heq ▸ hw)) hwfree⟩
    obtain ⟨hM_end, hS_end⟩ := ih (hist ++ [offlineNeighbors G L u]) (rankingStep G L σ M u)
      hM1 hrest_nodup hrest_cond
    refine ⟨hM_end, ?_⟩
    simp only [rankingDetOnGraphFrom, arrivalsOfGraph, List.map_cons, DetAlg.matchedLeftFrom]
    have hstep_indep :
        onlineStep (matchedLeftSub L M) (offlineNeighbors G L u)
            ((rankingDet σ).choose hist (matchedLeftSub L M) (offlineNeighbors G L u)) =
          onlineStep (matchedLeftSub L M) (offlineNeighbors G L u)
            ((rankingDet σ).choose [] (matchedLeftSub L M) (offlineNeighbors G L u)) := rfl
    rw [hstep_indep, ← hS1]
    exact hS_end

/-- Algorithm 3 always produces a valid matching of `G` for any permutation `σ` and arrival order
`ω` (`main.tex:852-865`). -/
theorem isMatching_rankingDetOnGraph {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {ω : List V} (hω : IsArrivalOrder R ω)
    (σ : {v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L})) :
    IsMatching G (rankingDetOnGraph G L σ ω) :=
  (rankingDetOnGraphFrom_spec hB σ ω [] ∅ (isMatching_empty G) hω.nodup
    fun u hu ↦ ⟨(hω.mem_iff u).mp hu, by simp⟩).1

/-- Exact cardinality correspondence between `rankingDetOnGraph` and
`Cslib.Algorithms.Online.BipartiteMatching.rankingDet`. -/
theorem card_rankingDetOnGraph_eq_cslib {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {ω : List V} (hω : IsArrivalOrder R ω)
    (σ : {v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L})) :
    (rankingDetOnGraph G L σ ω).card =
      ((rankingDet σ).runMatching (arrivalsOfGraph G L ω)).card := by
  have hspec := rankingDetOnGraphFrom_spec hB σ ω [] ∅ (isMatching_empty G) hω.nodup
    fun u hu ↦ ⟨(hω.mem_iff u).mp hu, by simp⟩
  have hM : IsMatching G (rankingDetOnGraph G L σ ω) := hspec.1
  have hML_empty : matchedLeftSub L (∅ : Finset (Sym2 V)) = ∅ := by
    ext v
    simp [mem_matchedLeftSub]
  have hleft_eq : matchedLeftSub L (rankingDetOnGraph G L σ ω) =
      (rankingDet σ).matchedLeft (arrivalsOfGraph G L ω) := by
    simpa only [rankingDetOnGraph, hML_empty, DetAlg.matchedLeft] using hspec.2
  have himg : (matchedLeftSub L (rankingDetOnGraph G L σ ω)).image Subtype.val =
      matchedVertices (rankingDetOnGraph G L σ ω) ∩ L := by
    ext v
    simp only [Finset.mem_image, mem_matchedLeftSub, Finset.mem_inter, Subtype.exists]
    exact ⟨fun ⟨a, haL, haM, hav⟩ ↦ ⟨hav ▸ haM, hav ▸ haL⟩, fun ⟨hvM, hvL⟩ ↦ ⟨v, hvL, hvM, rfl⟩⟩
  rw [← hM.card_matched_inter_left hB, ← himg,
    Finset.card_image_of_injective _ Subtype.val_injective, hleft_eq,
    DetAlg.card_runMatching_eq_card_matchedLeft]

/-- Exact equality between `expectedRankingSize G L ω` and
`Cslib.Algorithms.Online.BipartiteMatching.RandAlg.expectedMatchingSize (rankingAlg _)`. -/
theorem expectedRankingSize_eq_cslib {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {ω : List V} (hω : IsArrivalOrder R ω) :
    expectedRankingSize G L ω =
      RandAlg.expectedMatchingSize (rankingAlg {v : V // v ∈ L}) (arrivalsOfGraph G L ω) := by
  rw [expectedRankingSize, expectedMatchingSize_rankingAlg]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact_mod_cast card_rankingDetOnGraph_eq_cslib hB hω σ

private theorem exists_cslib_matching_of_isMatching {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {ω : List V} (hω : IsArrivalOrder R ω)
    {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    ∃ M' : Finset ({v : V // v ∈ L} × Fin (arrivalsOfGraph G L ω).length),
      Cslib.Algorithms.Lean.MaxFlow.IsMatching (graphOfArrivals (arrivalsOfGraph G L ω)) M' ∧
        M'.card = M.card := by
  classical
  let arrivals := arrivalsOfGraph G L ω
  have hlen : arrivals.length = ω.length := length_arrivalsOfGraph G L ω
  have hpair : ∀ e ∈ M,
      ∃! p : {v : V // v ∈ L} × Fin arrivals.length,
        e = s(p.1.1, ω[p.2.1]'(hlen ▸ p.2.2)) := by
    intro e he
    obtain ⟨u, huL, v, hvR, rfl⟩ := hB.exists_mem_L_R (hM.subset_edges e he)
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp ((hω.mem_iff v).mpr hvR)
    have hi_arr : i < arrivals.length := hlen.symm ▸ hi
    refine ⟨(⟨u, huL⟩, ⟨i, hi_arr⟩), by simp [hvi], ?_⟩
    rintro ⟨⟨u', hu'L⟩, ⟨j, hj⟩⟩ heq
    have hj_ω : j < ω.length := hlen ▸ hj
    have hvj : ω[j]'hj_ω ∈ R := (hω.mem_iff _).mp (List.getElem_mem _)
    rcases Sym2.eq_iff.mp heq with ⟨huu', hvv'⟩ | ⟨hbad, _⟩
    · have hij : j = i := by
        have hget : ω[j]'hj_ω = ω[i]'hi := hvv'.symm.trans hvi.symm
        exact (List.Nodup.getElem_inj_iff hω.nodup).mp hget
      exact Prod.ext (Subtype.ext huu'.symm) (Fin.ext hij)
    · exact absurd (hbad ▸ hvj) (Finset.disjoint_left.mp hB.disjoint huL)
  let M' : Finset ({v : V // v ∈ L} × Fin arrivals.length) :=
    M.attach.image fun e ↦ (hpair e.1 e.2).choose
  refine ⟨M', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨⟨e, heM⟩, _, rfl⟩ := Finset.mem_image.mp hp
    let c := (hpair e heM).choose
    have hc_lt : c.2.1 < ω.length := hlen ▸ c.2.2
    have hspec : e = s(c.1.1, ω[c.2.1]'hc_lt) := (hpair e heM).choose_spec.1
    have hadj : G.Adj c.1.1 (ω[c.2.1]'hc_lt) := by
      rw [← SimpleGraph.mem_edgeSet, ← hspec]
      exact hM.subset_edges e heM
    simp only [graphOfArrivals, arrivals, arrivalsOfGraph, List.getElem_map, decide_eq_true_eq,
      mem_offlineNeighbors_iff]
    exact hadj
  · intro u j₁ j₂ h₁ h₂
    obtain ⟨⟨e₁, he₁⟩, _, hp₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨e₂, he₂⟩, _, hp₂⟩ := Finset.mem_image.mp h₂
    have hs₁ : e₁ = s(u.1, ω[j₁.1]'(hlen ▸ j₁.2)) := by
      have := (hpair e₁ he₁).choose_spec.1
      simpa only [hp₁] using this
    have hs₂ : e₂ = s(u.1, ω[j₂.1]'(hlen ▸ j₂.2)) := by
      have := (hpair e₂ he₂).choose_spec.1
      simpa only [hp₂] using this
    have heeq : e₁ = e₂ :=
      hM.eq_of_mem he₁ he₂ (hs₁ ▸ Sym2.mem_mk_left _ _) (hs₂ ▸ Sym2.mem_mk_left _ _)
    subst heeq
    have : (u, j₁) = (u, j₂) := hp₁.symm.trans hp₂
    exact (Prod.mk.inj this).2
  · intro u₁ u₂ j h₁ h₂
    obtain ⟨⟨e₁, he₁⟩, _, hp₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨e₂, he₂⟩, _, hp₂⟩ := Finset.mem_image.mp h₂
    have hs₁ : e₁ = s(u₁.1, ω[j.1]'(hlen ▸ j.2)) := by
      have := (hpair e₁ he₁).choose_spec.1
      simpa only [hp₁] using this
    have hs₂ : e₂ = s(u₂.1, ω[j.1]'(hlen ▸ j.2)) := by
      have := (hpair e₂ he₂).choose_spec.1
      simpa only [hp₂] using this
    have heeq : e₁ = e₂ :=
      hM.eq_of_mem he₁ he₂ (hs₁ ▸ Sym2.mem_mk_right _ _) (hs₂ ▸ Sym2.mem_mk_right _ _)
    subst heeq
    have : (u₁, j) = (u₂, j) := hp₁.symm.trans hp₂
    exact (Prod.mk.inj this).1
  · rw [Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    dsimp only at heq
    set c₁ := (hpair e₁ he₁).choose
    set c₂ := (hpair e₂ he₂).choose
    have hs₁ : e₁ = s(c₁.1.1, ω[c₁.2.1]'(hlen ▸ c₁.2.2)) := (hpair e₁ he₁).choose_spec.1
    have hs₂ : e₂ = s(c₂.1.1, ω[c₂.2.1]'(hlen ▸ c₂.2.2)) := (hpair e₂ he₂).choose_spec.1
    have hc : c₁ = c₂ := heq
    have hmid : s(c₁.1.1, ω[c₁.2.1]'(hlen ▸ c₁.2.2)) = s(c₂.1.1, ω[c₂.2.1]'(hlen ▸ c₂.2.2)) :=
      congrArg (fun p : {v : V // v ∈ L} × Fin arrivals.length ↦
        s(p.1.1, ω[p.2.1]'(hlen ▸ p.2.2))) hc
    exact Subtype.ext (hs₁.trans (hmid.trans hs₂.symm))

/-- **Multiplicative `1 - 1/e` bound for RANKING (`main.tex:873-876`)**:
for every finite bipartite graph `(G, L, R)`, every arrival order `ω` of `R`, and every matching
`M` of `G` (without requiring `M.card > 0`),
`(1 - 1 / Real.exp 1) * |M| ≤ expectedRankingSize G L ω`. -/
theorem ranking_expected_size_ge {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {ω : List V} (hω : IsArrivalOrder R ω)
    {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (1 - 1 / Real.exp 1) * (M.card : ℝ) ≤ expectedRankingSize G L ω := by
  obtain ⟨M', hM', hcard⟩ := exists_cslib_matching_of_isMatching hB hω hM
  rw [expectedRankingSize_eq_cslib hB hω, ← hcard]
  have h := Cslib.Algorithms.Online.BipartiteMatching.ranking_competitive_ratio
    (L := {v : V // v ∈ L}) (arrivalsOfGraph G L ω) hM'
  rwa [Real.exp_neg, ← one_div] at h

/-- **Theorem 6 (`main.tex:873-876`)**:
The competitive ratio of RANKING for a bipartite instance `(G, L, R)` with arrival order `ω` and a
maximum cardinality matching `M` of size `n > 0` is at least `1 - 1 / e`:
`1 - 1 / Real.exp 1 ≤ expectedRankingSize G L ω / n`. -/
theorem ranking_competitive_ratio {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {ω : List V} (hω : IsArrivalOrder R ω)
    {M : Finset (Sym2 V)} {n : ℕ}
    (hM : IsMaxCardMatching G M) (hcard : M.card = n) (hn : 0 < n) :
    1 - 1 / Real.exp 1 ≤ expectedRankingSize G L ω / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn_pos]
  rw [← hcard]
  exact ranking_expected_size_ge hB hω hM.isMatching

/-- **Matrix-LP Randomized Primal-Dual Bound for Discrete RANKING (`main.tex:878-896`)**:
Demonstrates the paper's matrix-LP randomized primal-dual deduction directly using
`LinearProgram.expected_primal_dual_bound` and `MatchingLP.incidenceMatrix` together with the
Devanur–Jain–Kleinberg dual variables `djkDualLeft` and `djkDualRight` from `CslibFrontier`. -/
theorem ranking_grid_bound_via_matrix_lp {G : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition G L R) {ω : List V} (hω : IsArrivalOrder R ω)
    (K : ℕ) (hK : 0 < K)
    (ord : {v : V // v ∈ L} ≃ Fin (Fintype.card {v : V // v ∈ L}))
    {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) * (M.card : ℝ) ≤
      (∑ y : {v : V // v ∈ L} → Fin K,
          (((rankingGridDet y ord).runMatching (arrivalsOfGraph G L ω)).card : ℝ)) /
        (Fintype.card ({v : V // v ∈ L} → Fin K) : ℝ) := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let L' := {v : V // v ∈ L}
  let arrivals := arrivalsOfGraph G L ω
  have hlen : arrivals.length = ω.length := length_arrivalsOfGraph G L ω
  have hF_pos : (0 : ℝ) < 1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K := by
    have hlt1 : (K : ℝ) / ((K : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hpow_lt : ((K : ℝ) / ((K : ℝ) + 1)) ^ K < 1 :=
      pow_lt_one₀ (by positivity) hlt1 (Nat.ne_of_gt hK)
    linarith
  have hidx : ∀ u ∈ R, ∃! j : Fin arrivals.length, ω[j.1]'(hlen ▸ j.2) = u := by
    intro u huR
    obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp ((hω.mem_iff u).mpr huR)
    refine ⟨⟨i, hlen.symm ▸ hi⟩, hui, ?_⟩
    intro j hj
    exact Fin.ext ((List.Nodup.getElem_inj_iff hω.nodup).mp (hj.trans hui.symm))
  let π : (L' → Fin K) → V → ℝ := fun y v ↦
    if hvL : v ∈ L then djkDualLeft y ord arrivals ⟨v, hvL⟩
    else if hvR : v ∈ R then djkDualRight y ord arrivals (hidx v hvR).choose
    else 0
  let obj : (L' → Fin K) → ℝ := fun y ↦
    (((rankingGridDet y ord).runMatching arrivals).card : ℝ)
  have hπ_nonneg : ∀ y : L' → Fin K, 0 ≤ π y := by
    intro y v
    simp only [Pi.zero_apply, π]
    split_ifs with hvL hvR
    · exact djkDualLeft_nonneg y ord arrivals ⟨v, hvL⟩
    · exact djkDualRight_nonneg y ord arrivals (hidx v hvR).choose
    · exact le_rfl
  have hpoint : ∀ y : L' → Fin K, (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ π y = obj y := by
    intro y
    rw [dotProduct_one_eq_potentialSum, potentialSum_eq_sum, ← hB.union_eq_univ,
      Finset.sum_union hB.disjoint]
    have hLsum : ∑ v ∈ L, π y v = ∑ u : L', djkDualLeft y ord arrivals u := by
      symm
      refine Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hvL ↦ ⟨⟨v, hvL⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ ↦ ?_)
      simp only [π, u.2, ↓reduceDIte]
      rfl
    have hRsum : ∑ v ∈ R, π y v = ∑ j : Fin arrivals.length, djkDualRight y ord arrivals j := by
      symm
      refine Finset.sum_bij (fun j _ ↦ ω[j.1]'(hlen ▸ j.2))
        (fun j _ ↦ (hω.mem_iff _).mp (List.getElem_mem _))
        (fun j₁ _ j₂ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hω.nodup).mp h))
        (fun v hvR ↦ ⟨(hidx v hvR).choose, Finset.mem_univ _, (hidx v hvR).choose_spec.1⟩)
        (fun j _ ↦ ?_)
      have hvR : ω[j.1]'(hlen ▸ j.2) ∈ R := (hω.mem_iff _).mp (List.getElem_mem _)
      have hv_notL : ω[j.1]'(hlen ▸ j.2) ∉ L := Finset.disjoint_right.mp hB.disjoint hvR
      have hj_eq : (hidx (ω[j.1]'(hlen ▸ j.2)) hvR).choose = j :=
        ((hidx _ hvR).choose_spec.2 j rfl).symm
      simp only [π, hv_notL, hvR, ↓reduceDIte, hj_eq]
    rw [hLsum, hRsum]
    exact sum_djkDual_eq_card y ord arrivals
  have hexp :
      (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) • (fun _ : G.edgeFinset ↦ (1 : ℝ)) ≤
        (incidenceMatrix G)ᵀ *ᵥ
          (fun v : V ↦ (∑ y : L' → Fin K, π y v) / (Fintype.card (L' → Fin K) : ℝ)) := by
    intro e
    rw [incidenceMatrix_transpose_mulVec]
    have heG : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
    obtain ⟨u, huL, v, hvR, heuv⟩ := hB.exists_mem_L_R heG
    rw [heuv, edgePotentialSum_mk]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    have hcard_pos : (0 : ℝ) < (Fintype.card (L' → Fin K) : ℝ) := by positivity
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    rw [← add_div, le_div_iff₀ hcard_pos, ← Finset.sum_add_distrib]
    let u' : L' := ⟨u, huL⟩
    let j : Fin arrivals.length := (hidx v hvR).choose
    have hj_eq : ω[j.1]'(hlen ▸ j.2) = v := (hidx v hvR).choose_spec.1
    have hu'N : u' ∈ arrivals[j.1] := by
      simp only [arrivals, arrivalsOfGraph, List.getElem_map, u', hj_eq]
      rw [mem_offlineNeighbors_iff, ← SimpleGraph.mem_edgeSet, ← heuv]
      exact heG
    have hv_notL : v ∉ L := Finset.disjoint_right.mp hB.disjoint hvR
    have hterm : ∀ y : L' → Fin K,
        π y u + π y v = djkDualLeft y ord arrivals u' + djkDualRight y ord arrivals j := by
      intro y
      simp only [π, huL, hv_notL, hvR, ↓reduceDIte, u', j]
    simp_rw [hterm]
    have hKsum :
        (K : ℝ) * ((1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) * (Fintype.card (L' → Fin K) : ℝ)) ≤
          (K : ℝ) * ∑ y : L' → Fin K,
            (djkDualLeft y ord arrivals u' + djkDualRight y ord arrivals j) := by
      calc (K : ℝ) * ((1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) * (Fintype.card (L' → Fin K) : ℝ))
          = ∑ _y : L' → Fin K, (K : ℝ) * (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) := by
            simp [mul_left_comm, mul_comm]
        _ ≤ ∑ y : L' → Fin K, ∑ k : Fin K,
              (djkDualLeft (Function.update y u' k) ord arrivals u' +
                djkDualRight (Function.update y u' k) ord arrivals j) :=
            Finset.sum_le_sum fun y _ ↦ sum_djkDual_update_ge y ord arrivals u' j hu'N
        _ = ∑ k : Fin K, ∑ y : L' → Fin K,
              (djkDualLeft (Function.update y u' k) ord arrivals u' +
                djkDualRight (Function.update y u' k) ord arrivals j) := Finset.sum_comm
        _ = (K : ℝ) * ∑ y : L' → Fin K,
              (djkDualLeft y ord arrivals u' + djkDualRight y ord arrivals j) := by
            rw [Cslib.Probability.sum_sum_update_eq_card_nsmul_sum u'
              (fun (_ : Fin K) (y : L' → Fin K) ↦
                djkDualLeft y ord arrivals u' + djkDualRight y ord arrivals j),
              Fintype.card_fin, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hKsum hKpos
  have hbound := expected_primal_dual_bound hF_pos
    (isPrimalMaxFeasible_matchingIndicator hM) hπ_nonneg hpoint hexp
  have hdot : (fun _ : G.edgeFinset ↦ (1 : ℝ)) ⬝ᵥ matchingIndicator G M = (M.card : ℝ) := by
    rw [dotProduct_matchingIndicator_eq_matchingWeight (fun _ : Sym2 V ↦ (1 : ℝ)) hM,
      matchingWeight_const_one]
  rw [hdot] at hbound
  exact hbound

end RankingBridgeAndTheorem

end Papers.arxiv_2604_20807
