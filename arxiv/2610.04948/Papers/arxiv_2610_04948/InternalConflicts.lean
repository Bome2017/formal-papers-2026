module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hritiz Gogoi, "Social Optimality Does Not
   Imply Coalitional Stability in Unweighted Max-k-Cut Games", arXiv:2610.04948,
   https://arxiv.org/abs/2610.04948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04948.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Internal Conflicts in Improving Coalitions for Max-k-Cut Games

This module formalizes the internal–boundary edge accounting identity, necessary and sufficient
conditions for strong deviations from optimal colorings, the bounded-degree stability criterion,
and the sharp upper bound on surviving internal conflicts after a strong deviation from a Nash
equilibrium, together with the tightness family showing that post-deviation conflicts can exceed
the coalition size by an arbitrarily large factor.

## Main declarations

- `Papers.arxiv_2610_04948.deviation_identity`: exact cut-change identity relating the change in
  cut value under a coalitional deviation to the sum of coalition utility gains and the net
  reduction in internal monochromatic edges.
- `Papers.arxiv_2610_04948.necessary_internal_conflicts`,
  `Papers.arxiv_2610_04948.IsStrongEquilibrium.of_forall_inducedMonoEdgeCount_lt`: necessary
  lower bound `M_S(τ) + |S| ≤ M_S(σ)` for strong deviations from an optimal coloring and the
  resulting sufficient condition for strong equilibrium.
- `Papers.arxiv_2610_04948.colorNeighborCount_self_le_div_of_isNashEquilibrium`,
  `Papers.arxiv_2610_04948.isStrongEquilibrium_of_maxDegree_le`,
  `Papers.arxiv_2610_04948.isStrongEquilibrium_of_maxDegree_le_five`: same-color neighbor bound
  at a Nash equilibrium and strong equilibrium guarantee when `Δ(G) ≤ 2k - 1` (in particular,
  `Δ(G) ≤ 5` and `k ≥ 3`).
- `Papers.arxiv_2610_04948.post_deviation_conflicts`: upper bound
  `4 * M_S(τ) + |S| ≤ 2 * e(S)` on internal conflicts surviving a strong deviation from a Nash
  equilibrium.
- `Papers.arxiv_2610_04948.PostConflictVertex`,
  `Papers.arxiv_2610_04948.postConflictCoalition`,
  `Papers.arxiv_2610_04948.postConflictGraph`,
  `Papers.arxiv_2610_04948.postConflictSigma`,
  `Papers.arxiv_2610_04948.postConflictTau`,
  `Papers.arxiv_2610_04948.inducedMonoEdgeCount_postConflictTau_eq_bound`,
  `Papers.arxiv_2610_04948.exists_post_deviation_conflicts_eq`,
  `Papers.arxiv_2610_04948.postConflictTau_gt_card`,
  `Papers.arxiv_2610_04948.exists_postConflictTau_ratio_gt`: explicit family attaining equality
  in the post-deviation conflict bound for arbitrarily large coalitions and showing unbounded
  ratio `M_S(τ) / |S|`.
- `Papers.arxiv_2610_04948.inducedMonoEdgeCount_le_card_of_two_mul_inducedEdgeCount_le`,
  `Papers.arxiv_2610_04948.two_mul_inducedEdgeCount_ge_and_card_ge_seven_of_gt`: average-degree
  threshold `2e(S) ≤ 5|S|` ensuring `M_S(τ) ≤ |S|` and minimum coalition size `|S| ≥ 7` when
  `M_S(τ) > |S|`.

## Source correspondence

- Section 3.1: Lemma 6,
  Theorem 7, and Corollary 8.
- Section 3.2: Proposition 9
  and Example 10.
- Section 3.3: Corollary 11.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04948

open scoped Finset

section EdgePredicates

variable {V : Type*}

private def isInternalEdge (S : Finset V) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v ↦ u ∈ S ∧ v ∈ S, fun _ _ ↦ propext and_comm⟩ e

private def isExteriorEdge (S : Finset V) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v ↦ u ∉ S ∧ v ∉ S, fun _ _ ↦ propext and_comm⟩ e

private def isBoundaryEdge (S : Finset V) (e : Sym2 V) : Prop :=
  ¬ isInternalEdge S e ∧ ¬ isExteriorEdge S e

private instance instDecidablePredIsInternalEdge [DecidableEq V] (S : Finset V) :
    DecidablePred (isInternalEdge S) := fun e ↦
  Quot.recOnSubsingleton e fun p ↦ decidable_of_iff (p.1 ∈ S ∧ p.2 ∈ S) Iff.rfl

private instance instDecidablePredIsExteriorEdge [DecidableEq V] (S : Finset V) :
    DecidablePred (isExteriorEdge S) := fun e ↦
  Quot.recOnSubsingleton e fun p ↦ decidable_of_iff (p.1 ∉ S ∧ p.2 ∉ S) Iff.rfl

private instance instDecidablePredIsBoundaryEdge [DecidableEq V] (S : Finset V) :
    DecidablePred (isBoundaryEdge S) := fun e ↦
  inferInstanceAs (Decidable (¬ isInternalEdge S e ∧ ¬ isExteriorEdge S e))

private lemma isInternalEdge_sdiff (S : Finset V) (u v : V) :
    isInternalEdge S s(u, v) ↔ u ∈ S ∧ v ∈ S :=
  Iff.rfl

private lemma isExteriorEdge_sdiff (S : Finset V) (u v : V) :
    isExteriorEdge S s(u, v) ↔ u ∉ S ∧ v ∉ S :=
  Iff.rfl

private lemma isBoundaryEdge_sdiff (S : Finset V) (u v : V) :
    isBoundaryEdge S s(u, v) ↔ (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) := by
  simp only [isBoundaryEdge, isInternalEdge_sdiff, isExteriorEdge_sdiff]
  tauto

private lemma isInternalEdge_iff_forall_mem (S : Finset V) (e : Sym2 V) :
    isInternalEdge S e ↔ ∀ v ∈ e, v ∈ S := by
  induction e using Sym2.ind with
  | _ u v => simp [isInternalEdge_sdiff]

private lemma card_partition_internal_boundary_exterior [DecidableEq V]
    (F : Finset (Sym2 V)) (S : Finset V) :
    #F = #(F.filter (isInternalEdge S)) + #(F.filter (isBoundaryEdge S)) +
      #(F.filter (isExteriorEdge S)) := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ e ∈ F,
      (if isInternalEdge S e then 1 else 0) + (if isBoundaryEdge S e then 1 else 0) +
        (if isExteriorEdge S e then 1 else 0) = (1 : ℕ) := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
        simp [isInternalEdge_sdiff, isBoundaryEdge_sdiff, isExteriorEdge_sdiff, hu, hv]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]

end EdgePredicates

section InternalBoundaryAccounting

variable {V : Type*} (G : SimpleGraph V)

private def inducedBichromaticCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (S : Finset V) (ρ : V → κ) : ℕ :=
  #(G.edgeFinset.filter fun e ↦ isInternalEdge S e ∧ isBichromaticEdge G ρ e)

private def boundaryBichromaticCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (S : Finset V) (ρ : V → κ) : ℕ :=
  #(G.edgeFinset.filter fun e ↦ isBoundaryEdge S e ∧ isBichromaticEdge G ρ e)

private def exteriorBichromaticCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (S : Finset V) (ρ : V → κ) : ℕ :=
  #(G.edgeFinset.filter fun e ↦ isExteriorEdge S e ∧ isBichromaticEdge G ρ e)

private lemma cutValue_eq_internal_add_boundary_add_exterior [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ] (S : Finset V) (ρ : V → κ) :
    cutValue G ρ = inducedBichromaticCount G S ρ + boundaryBichromaticCount G S ρ +
      exteriorBichromaticCount G S ρ := by
  rw [cutValue_def, inducedBichromaticCount, boundaryBichromaticCount, exteriorBichromaticCount]
  have h := card_partition_internal_boundary_exterior
    (G.edgeFinset.filter (isBichromaticEdge G ρ)) S
  simp only [Finset.filter_filter] at h
  have h1 : (G.edgeFinset.filter fun e ↦ isBichromaticEdge G ρ e ∧ isInternalEdge S e) =
      G.edgeFinset.filter fun e ↦ isInternalEdge S e ∧ isBichromaticEdge G ρ e :=
    Finset.filter_congr fun _ _ ↦ and_comm
  have h2 : (G.edgeFinset.filter fun e ↦ isBichromaticEdge G ρ e ∧ isBoundaryEdge S e) =
      G.edgeFinset.filter fun e ↦ isBoundaryEdge S e ∧ isBichromaticEdge G ρ e :=
    Finset.filter_congr fun _ _ ↦ and_comm
  have h3 : (G.edgeFinset.filter fun e ↦ isBichromaticEdge G ρ e ∧ isExteriorEdge S e) =
      G.edgeFinset.filter fun e ↦ isExteriorEdge S e ∧ isBichromaticEdge G ρ e :=
    Finset.filter_congr fun _ _ ↦ and_comm
  rw [h1, h2, h3] at h
  exact h

private lemma inducedBichromaticCount_add_inducedMonoEdgeCount [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ] (S : Finset V) (ρ : V → κ) :
    inducedBichromaticCount G S ρ + inducedMonoEdgeCount G S ρ = inducedEdgeCount G S := by
  rw [inducedBichromaticCount, inducedMonoEdgeCount_def, inducedEdgeCount_def]
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hint : isInternalEdge S e
  · have hint' : ∀ v ∈ e, v ∈ S := (isInternalEdge_iff_forall_mem S e).mp hint
    by_cases hbi : isBichromaticEdge G ρ e
    · have hmono : ¬ isMonochromaticEdge G ρ e :=
        (not_isMonochromaticEdge_iff G ρ e).mpr hbi
      split_ifs <;> simp_all
    · have hmono : isMonochromaticEdge G ρ e :=
        (not_isBichromaticEdge_iff G ρ e).mp hbi
      split_ifs <;> simp_all
  · have hint' : ¬ ∀ v ∈ e, v ∈ S := fun h ↦ hint ((isInternalEdge_iff_forall_mem S e).mpr h)
    split_ifs <;> simp_all

private lemma exteriorBichromaticCount_eq_of_agree [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ] {σ τ : V → κ} {S : Finset V}
    (hagree : ∀ v, v ∉ S → τ v = σ v) :
    exteriorBichromaticCount G S τ = exteriorBichromaticCount G S σ := by
  rw [exteriorBichromaticCount, exteriorBichromaticCount]
  congr 1
  refine Finset.filter_congr fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [isExteriorEdge_sdiff, isBichromaticEdge_sdiff, and_congr_right_iff]
    intro hext
    rw [hagree u hext.1, hagree v hext.2]

private lemma sum_internal_bichromatic_eq_two_mul [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ] (S : Finset V) (ρ : V → κ) :
    ∑ v ∈ S, #((G.neighborFinset v).filter fun u ↦ u ∈ S ∧ ρ u ≠ ρ v) =
      2 * inducedBichromaticCount G S ρ := by
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ u ∈ S ∧ v ∈ S ∧ ρ u ≠ ρ v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
      loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩ }
  have hdeg_in : ∀ v ∈ S,
      H.degree v = #((G.neighborFinset v).filter fun u ↦ u ∈ S ∧ ρ u ≠ ρ v) := by
    intro v hv
    rw [← H.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, H]
    refine ⟨fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2.symm⟩, fun h ↦ ⟨h.1, hv, h.2.1, h.2.2.symm⟩⟩
  have hdeg_out : ∀ v ∉ S, H.degree v = 0 := by
    intro v hv
    rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext u
    simp [H, hv]
  have hedge : #H.edgeFinset = inducedBichromaticCount G S ρ := by
    rw [inducedBichromaticCount]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter,
        isInternalEdge_sdiff, isBichromaticEdge_sdiff, H]
      tauto
  have hsum : ∑ v ∈ S, H.degree v = ∑ v : V, H.degree v :=
    Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ hdeg_out v hv
  rw [← Finset.sum_congr rfl hdeg_in, hsum, ← hedge]
  exact H.sum_degrees_eq_twice_card_edges

private lemma sum_boundary_bichromatic_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (S : Finset V) (ρ : V → κ) :
    ∑ v ∈ S, #((G.neighborFinset v).filter fun u ↦ (u ∉ S ∧ ρ u ≠ ρ v)) =
      boundaryBichromaticCount G S ρ := by
  rw [boundaryBichromaticCount]
  have hprod : ∑ v ∈ S, #((G.neighborFinset v).filter fun u ↦ (u ∉ S ∧ ρ u ≠ ρ v)) =
      #((S ×ˢ (Finset.univ : Finset V)).filter
        fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.2 ∉ S ∧ ρ p.2 ≠ ρ p.1) := by
    simp only [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      simp [hadj]
    · intro u _ hu
      have hadj : ¬ G.Adj v u := by simpa using hu
      simp [hadj]
  rw [hprod]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hp.2.1, ?_, ?_⟩
    · rw [isBoundaryEdge_sdiff]
      exact Or.inl ⟨hp.1, hp.2.2.1⟩
    · rw [isBichromaticEdge_sdiff]
      exact hp.2.2.2.symm
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₁.1) hp₂.2.2.1
  · intro e he
    simp only [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he.1
      rw [isBoundaryEdge_sdiff] at he
      rw [isBichromaticEdge_sdiff] at he
      rcases he.2.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨(a, b), ?_, rfl⟩
        simp [ha, hb, hadj, he.2.2.symm]
      · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
        simp [ha, hb, hadj.symm, he.2.2]

private lemma sum_playerUtility_coalition_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (S : Finset V) (ρ : V → κ) :
    ∑ v ∈ S, playerUtility G ρ v =
      2 * inducedBichromaticCount G S ρ + boundaryBichromaticCount G S ρ := by
  have hsplit : ∀ v ∈ S, playerUtility G ρ v =
      #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ ρ u ≠ ρ v)) +
        #((G.neighborFinset v).filter fun u ↦ (u ∉ S ∧ ρ u ≠ ρ v)) := by
    intro v _
    rw [playerUtility_def]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ S <;> by_cases hcol : ρ u ≠ ρ v <;> simp [hu, hcol]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    sum_internal_bichromatic_eq_two_mul G S ρ, sum_boundary_bichromatic_eq G S ρ]

/-- **Deviation identity**: if colorings `σ` and `τ` agree outside `S`, then the change in cut
value equals the sum of utility gains over `S` minus the net reduction in internal monochromatic
edges. -/
theorem deviation_identity [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ τ : V → κ) (S : Finset V)
    (hagree : ∀ v, v ∉ S → τ v = σ v) :
    (cutValue G τ : ℤ) - (cutValue G σ : ℤ) =
      (∑ v ∈ S, ((playerUtility G τ v : ℤ) - (playerUtility G σ v : ℤ))) -
        ((inducedMonoEdgeCount G S σ : ℤ) - (inducedMonoEdgeCount G S τ : ℤ)) := by
  have hcut_τ := cutValue_eq_internal_add_boundary_add_exterior G S τ
  have hcut_σ := cutValue_eq_internal_add_boundary_add_exterior G S σ
  have hext := exteriorBichromaticCount_eq_of_agree G hagree
  have hint_τ := inducedBichromaticCount_add_inducedMonoEdgeCount G S τ
  have hint_σ := inducedBichromaticCount_add_inducedMonoEdgeCount G S σ
  have hsum_τ := sum_playerUtility_coalition_eq G S τ
  have hsum_σ := sum_playerUtility_coalition_eq G S σ
  have hsum_z : (∑ v ∈ S, ((playerUtility G τ v : ℤ) - (playerUtility G σ v : ℤ))) =
      ((∑ v ∈ S, playerUtility G τ v : ℕ) : ℤ) -
        ((∑ v ∈ S, playerUtility G σ v : ℕ) : ℤ) := by
    simp [Finset.sum_sub_distrib]
  omega

/-- Any strong deviation `(S, τ)` from an optimal `k`-coloring `σ` satisfies
`M_S(τ) + |S| ≤ M_S(σ)` and in particular `|S| ≤ M_S(σ)`. -/
theorem necessary_internal_conflicts [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} {σ τ : V → Fin k} {S : Finset V}
    (hopt : IsOptimalColoring G k σ) (hdev : IsStrongDeviation G σ S τ) :
    inducedMonoEdgeCount G S τ + #S ≤ inducedMonoEdgeCount G S σ ∧
      #S ≤ inducedMonoEdgeCount G S σ := by
  have hcut : cutValue G τ ≤ cutValue G σ := hopt τ
  have hid := deviation_identity G σ τ S hdev.2.1
  have hgain_each : ∀ v ∈ S, (1 : ℤ) ≤ (playerUtility G τ v : ℤ) - (playerUtility G σ v : ℤ) := by
    intro v hv
    have hlt := (hdev.2.2 v hv).2
    omega
  have hgain_sum : (#S : ℤ) ≤
      ∑ v ∈ S, ((playerUtility G τ v : ℤ) - (playerUtility G σ v : ℤ)) := by
    calc
      (#S : ℤ) = ∑ _v ∈ S, (1 : ℤ) := by simp
      _ ≤ ∑ v ∈ S, ((playerUtility G τ v : ℤ) - (playerUtility G σ v : ℤ)) :=
        Finset.sum_le_sum hgain_each
  omega

/-- An optimal `k`-coloring `σ` is a strong equilibrium whenever every nonempty vertex subset `S`
has strictly fewer than `|S|` internal monochromatic edges. -/
theorem IsStrongEquilibrium.of_forall_inducedMonoEdgeCount_lt [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {σ : V → Fin k}
    (hopt : IsOptimalColoring G k σ)
    (hlt : ∀ S : Finset V, S.Nonempty → inducedMonoEdgeCount G S σ < #S) :
    IsStrongEquilibrium G σ := by
  intro S τ hdev
  have hnec := (necessary_internal_conflicts G hopt hdev).2
  have hstrict := hlt S hdev.1
  omega

end InternalBoundaryAccounting

section BoundedDegreeAndPostConflicts

variable {V : Type*} (G : SimpleGraph V)

private lemma sum_internal_mono_eq_two_mul [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (S : Finset V) (ρ : V → κ) :
    ∑ v ∈ S, #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ ρ u = ρ v)) =
      2 * inducedMonoEdgeCount G S ρ := by
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ u ∈ S ∧ v ∈ S ∧ ρ u = ρ v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
      loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩ }
  have hdeg_in : ∀ v ∈ S,
      H.degree v = #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ ρ u = ρ v)) := by
    intro v hv
    rw [← H.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, H]
    refine ⟨fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2.symm⟩, fun h ↦ ⟨h.1, hv, h.2.1, h.2.2.symm⟩⟩
  have hdeg_out : ∀ v ∉ S, H.degree v = 0 := by
    intro v hv
    rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext u
    simp [H, hv]
  have hedge : #H.edgeFinset = inducedMonoEdgeCount G S ρ := by
    rw [inducedMonoEdgeCount_def]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, isMonochromaticEdge_sdiff, H]
      tauto
  have hsum : ∑ v ∈ S, H.degree v = ∑ v : V, H.degree v :=
    Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ hdeg_out v hv
  rw [← Finset.sum_congr rfl hdeg_in, hsum, ← hedge]
  exact H.sum_degrees_eq_twice_card_edges

/-- At a Nash equilibrium `σ`, every vertex `v` has at most `⌊d(v) / k⌋` neighbors sharing its
own color. -/
theorem colorNeighborCount_self_le_div_of_isNashEquilibrium [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {σ : V → Fin k}
    (hne : IsNashEquilibrium G σ) (v : V) :
    colorNeighborCount G σ v (σ v) ≤ G.degree v / k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 (σ v)
  · rw [Nat.le_div_iff_mul_le hk, mul_comm]
    have hle : ∀ c : Fin k, colorNeighborCount G σ v (σ v) ≤ colorNeighborCount G σ v c := by
      intro c
      have hne_c := hne v c
      rw [playerUtility_update_self] at hne_c
      have hsum := playerUtility_add_colorNeighborCount G σ v
      have hbd := colorNeighborCount_le_degree G σ v c
      omega
    calc
      k * colorNeighborCount G σ v (σ v) =
          ∑ _c : Fin k, colorNeighborCount G σ v (σ v) := by simp
      _ ≤ ∑ c : Fin k, colorNeighborCount G σ v c :=
        Finset.sum_le_sum fun c _ ↦ hle c
      _ = G.degree v := sum_colorNeighborCount_eq_degree G σ v

/-- If `Δ(G) ≤ 2k - 1`, then every optimal `k`-coloring of `G` is a strong equilibrium. -/
theorem isStrongEquilibrium_of_maxDegree_le [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} {σ : V → Fin k}
    (hdeg : G.maxDegree ≤ 2 * k - 1) (hopt : IsOptimalColoring G k σ) :
    IsStrongEquilibrium G σ := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro S _ hdev
    rcases hdev.1 with ⟨v, _⟩
    exact Fin.elim0 (σ v)
  · refine IsStrongEquilibrium.of_forall_inducedMonoEdgeCount_lt G hopt fun S hS ↦ ?_
    have hne : IsNashEquilibrium G σ := hopt.isNashEquilibrium G
    have hself : ∀ v ∈ S, colorNeighborCount G σ v (σ v) ≤ 1 := by
      intro v _
      have h1 := colorNeighborCount_self_le_div_of_isNashEquilibrium G hne v
      have h2 := G.degree_le_maxDegree v
      have hdiv : G.degree v / k ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      omega
    have hsum : 2 * inducedMonoEdgeCount G S σ ≤ #S := by
      calc
        2 * inducedMonoEdgeCount G S σ =
            ∑ v ∈ S, #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ σ u = σ v)) :=
          (sum_internal_mono_eq_two_mul G S σ).symm
        _ ≤ ∑ v ∈ S, colorNeighborCount G σ v (σ v) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [colorNeighborCount_def]
          refine Finset.card_le_card fun u hu ↦ ?_
          simp only [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, hu.2.2⟩
        _ ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum hself
        _ = #S := by simp
    have hpos : 1 ≤ #S := hS.card_pos
    omega

/-- In particular, whenever `Δ(G) ≤ 5` and `k ≥ 3`, every optimal `k`-coloring of `G` is a
strong equilibrium. -/
theorem isStrongEquilibrium_of_maxDegree_le_five [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} {σ : V → Fin k}
    (hdeg : G.maxDegree ≤ 5) (hk : 3 ≤ k) (hopt : IsOptimalColoring G k σ) :
    IsStrongEquilibrium G σ :=
  isStrongEquilibrium_of_maxDegree_le G (by omega) hopt

private lemma utility_sub_update_eq_internal_counts [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ] {σ τ : V → κ} {S : Finset V}
    (hagree : ∀ v, v ∉ S → τ v = σ v) {v : V} (hv : v ∈ S)
    (hgain : playerUtility G σ v < playerUtility G τ v)
    (hne : playerUtility G (Function.update σ v (τ v)) v ≤ playerUtility G σ v) :
    1 + #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u = τ v)) ≤
      #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ σ u = τ v)) := by
  have hutil_τ : playerUtility G τ v =
      #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u ≠ τ v)) +
        #((G.neighborFinset v).filter fun u ↦ (u ∉ S ∧ τ u ≠ τ v)) := by
    rw [playerUtility_def]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ S <;> by_cases hcol : τ u ≠ τ v <;> simp [hu, hcol]
  have hutil_upd : playerUtility G (Function.update σ v (τ v)) v =
      #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ σ u ≠ τ v)) +
        #((G.neighborFinset v).filter fun u ↦ (u ∉ S ∧ σ u ≠ τ v)) := by
    rw [playerUtility_def]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huv : u ≠ v := (G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm
    rw [Function.update_self, Function.update_of_ne huv]
    by_cases huS : u ∈ S <;> by_cases hcol : σ u ≠ τ v <;> simp [huS, hcol]
  have hbdry : #((G.neighborFinset v).filter fun u ↦ (u ∉ S ∧ τ u ≠ τ v)) =
      #((G.neighborFinset v).filter fun u ↦ (u ∉ S ∧ σ u ≠ τ v)) := by
    congr 1
    refine Finset.filter_congr fun u _ ↦ ?_
    exact and_congr_right fun huS ↦ by rw [hagree u huS]
  have hpart_τ : #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u ≠ τ v)) +
      #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u = τ v)) =
      #((G.neighborFinset v).filter fun u ↦ u ∈ S) := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ S <;> by_cases hcol : τ u = τ v <;> simp [hu, hcol]
  have hpart_σ : #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ σ u ≠ τ v)) +
      #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ σ u = τ v)) =
      #((G.neighborFinset v).filter fun u ↦ u ∈ S) := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ S <;> by_cases hcol : σ u = τ v <;> simp [hu, hcol]
  have _ := hv
  omega

/-- If `σ` is a Nash equilibrium and `(S, τ)` is a strong deviation, then
`4 * M_S(τ) + |S| ≤ 2 * e(S)`, and hence `M_S(τ) ≤ ⌊(2 * e(S) - |S|) / 4⌋`. -/
theorem post_deviation_conflicts [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] {σ τ : V → κ} {S : Finset V}
    (hne : IsNashEquilibrium G σ) (hdev : IsStrongDeviation G σ S τ) :
    4 * inducedMonoEdgeCount G S τ + #S ≤ 2 * inducedEdgeCount G S ∧
      inducedMonoEdgeCount G S τ ≤ (2 * inducedEdgeCount G S - #S) / 4 := by
  have heach : ∀ v ∈ S,
      1 + #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u = τ v)) ≤
        #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u ≠ τ v)) := by
    intro v hv
    have h1 := utility_sub_update_eq_internal_counts G hdev.2.1 hv
      (hdev.2.2 v hv).2 (hne v (τ v))
    have h2 : #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ σ u = τ v)) ≤
        #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u ≠ τ v)) := by
      refine Finset.card_le_card fun u hu ↦ ?_
      simp only [Finset.mem_filter] at hu ⊢
      have hchg : τ u ≠ σ u := (hdev.2.2 u hu.2.1).1
      exact ⟨hu.1, hu.2.1, fun heq ↦ hchg (heq.trans hu.2.2.symm)⟩
    omega
  have hsum : #S + 2 * inducedMonoEdgeCount G S τ ≤ 2 * inducedBichromaticCount G S τ := by
    calc
      #S + 2 * inducedMonoEdgeCount G S τ =
          (∑ _v ∈ S, 1) +
            ∑ v ∈ S, #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u = τ v)) := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, sum_internal_mono_eq_two_mul G S τ]
      _ = ∑ v ∈ S, (1 + #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u = τ v))) :=
        (Finset.sum_add_distrib).symm
      _ ≤ ∑ v ∈ S, #((G.neighborFinset v).filter fun u ↦ (u ∈ S ∧ τ u ≠ τ v)) :=
        Finset.sum_le_sum heach
      _ = 2 * inducedBichromaticCount G S τ := sum_internal_bichromatic_eq_two_mul G S τ
  have hsplit := inducedBichromaticCount_add_inducedMonoEdgeCount G S τ
  have hbound : 4 * inducedMonoEdgeCount G S τ + #S ≤ 2 * inducedEdgeCount G S := by omega
  refine ⟨hbound, ?_⟩
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

end BoundedDegreeAndPostConflicts

section SharpnessFamily

/-- Vertex type of the sharpness family for post-deviation internal conflicts: `Bool × Fin t`
indexes the coalition `S = X ∪ Y` of size `2t`, and `Fin k × Fin t` indexes the `k` anchor
sets `T_0, ..., T_{k-1}`, each of size `t`. -/
abbrev PostConflictVertex (k t : ℕ) : Type :=
  (Bool × Fin t) ⊕ (Fin k × Fin t)

/-- The deviating coalition `S = X ∪ Y` of size `2t`. -/
@[expose] def postConflictCoalition (k t : ℕ) : Finset (PostConflictVertex k t) :=
  Finset.univ.image Sum.inl

private def postConflictCoreAnchorAdj {k t : ℕ} (b : Bool) (j : Fin k) (r : Fin t) : Prop :=
  (if b then j.val = 1 ∧ r.val = 0 else j.val = 0 ∧ r.val = 0) ∨ 2 ≤ j.val

private def postConflictAdj (k t : ℕ) :
    PostConflictVertex k t → PostConflictVertex k t → Prop
  | Sum.inl p₁, Sum.inl p₂ => p₁ ≠ p₂
  | Sum.inl p, Sum.inr (j, r) => postConflictCoreAnchorAdj p.1 j r
  | Sum.inr (j, r), Sum.inl p => postConflictCoreAnchorAdj p.1 j r
  | Sum.inr (j₁, _), Sum.inr (j₂, _) => j₁ ≠ j₂

private lemma postConflictAdj_symm (k t : ℕ) : Std.Symm (postConflictAdj k t) where
  symm u v h := by
    cases u <;> cases v <;> simp only [postConflictAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm

private lemma postConflictAdj_loopless (k t : ℕ) : Std.Irrefl (postConflictAdj k t) where
  irrefl u h := by
    cases u <;> simp [postConflictAdj] at h

/-- Graph on `PostConflictVertex k t` in which `S` is a `2t`-clique, distinct anchor sets are
joined completely, `X` joins to `(0, 0)`, `Y` joins to `(1, 0)`, and all of `S` joins to `T_j`
for `j ≥ 2`. -/
def postConflictGraph (k t : ℕ) : SimpleGraph (PostConflictVertex k t) where
  Adj := postConflictAdj k t
  symm := postConflictAdj_symm k t
  loopless := postConflictAdj_loopless k t

instance instDecidableRelPostConflictGraphAdj (k t : ℕ) :
    DecidableRel (postConflictGraph k t).Adj := fun u v ↦
  match u, v with
  | Sum.inl p₁, Sum.inl p₂ => inferInstanceAs (Decidable (p₁ ≠ p₂))
  | Sum.inl p, Sum.inr (j, r) =>
    inferInstanceAs (Decidable ((if p.1 then j.val = 1 ∧ r.val = 0 else j.val = 0 ∧ r.val = 0) ∨
      2 ≤ j.val))
  | Sum.inr (j, r), Sum.inl p =>
    inferInstanceAs (Decidable ((if p.1 then j.val = 1 ∧ r.val = 0 else j.val = 0 ∧ r.val = 0) ∨
      2 ≤ j.val))
  | Sum.inr (j₁, _), Sum.inr (j₂, _) => inferInstanceAs (Decidable (j₁ ≠ j₂))

/-- Initial Nash-equilibrium `k`-coloring of `postConflictGraph k t`. -/
@[expose] def postConflictSigma (k t : ℕ) (hk : 2 ≤ k) : PostConflictVertex k t → Fin k
  | Sum.inl (false, _) => ⟨0, by omega⟩
  | Sum.inl (true, _) => ⟨1, by omega⟩
  | Sum.inr (j, _) => j

/-- Deviating `k`-coloring of `postConflictGraph k t` obtained by swapping colors `0` and `1` on
`postConflictCoalition k t`. -/
@[expose] def postConflictTau (k t : ℕ) (hk : 2 ≤ k) : PostConflictVertex k t → Fin k
  | Sum.inl (false, _) => ⟨1, by omega⟩
  | Sum.inl (true, _) => ⟨0, by omega⟩
  | Sum.inr (j, _) => j

/-- Unfolding lemma for `postConflictCoalition`. -/
theorem postConflictCoalition_def (k t : ℕ) :
    postConflictCoalition k t = Finset.univ.image Sum.inl :=
  rfl

@[simp]
theorem mem_postConflictCoalition_inl (k t : ℕ) (p : Bool × Fin t) :
    Sum.inl p ∈ postConflictCoalition k t :=
  Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩

@[simp]
theorem notMem_postConflictCoalition_inr (k t : ℕ) (q : Fin k × Fin t) :
    Sum.inr q ∉ postConflictCoalition k t := by
  simp [postConflictCoalition]

@[simp]
theorem postConflictGraph_adj_inl_inl (k t : ℕ) (p₁ p₂ : Bool × Fin t) :
    (postConflictGraph k t).Adj (Sum.inl p₁) (Sum.inl p₂) ↔ p₁ ≠ p₂ :=
  Iff.rfl

@[simp]
theorem postConflictGraph_adj_inr_inr (k t : ℕ) (q₁ q₂ : Fin k × Fin t) :
    (postConflictGraph k t).Adj (Sum.inr q₁) (Sum.inr q₂) ↔ q₁.1 ≠ q₂.1 :=
  Iff.rfl

@[simp]
theorem postConflictSigma_apply_inl_false (k t : ℕ) (hk : 2 ≤ k) (i : Fin t) :
    postConflictSigma k t hk (Sum.inl (false, i)) = ⟨0, by omega⟩ :=
  rfl

@[simp]
theorem postConflictSigma_apply_inl_true (k t : ℕ) (hk : 2 ≤ k) (i : Fin t) :
    postConflictSigma k t hk (Sum.inl (true, i)) = ⟨1, by omega⟩ :=
  rfl

@[simp]
theorem postConflictSigma_apply_inr (k t : ℕ) (hk : 2 ≤ k) (q : Fin k × Fin t) :
    postConflictSigma k t hk (Sum.inr q) = q.1 :=
  rfl

@[simp]
theorem postConflictTau_apply_inl_false (k t : ℕ) (hk : 2 ≤ k) (i : Fin t) :
    postConflictTau k t hk (Sum.inl (false, i)) = ⟨1, by omega⟩ :=
  rfl

@[simp]
theorem postConflictTau_apply_inl_true (k t : ℕ) (hk : 2 ≤ k) (i : Fin t) :
    postConflictTau k t hk (Sum.inl (true, i)) = ⟨0, by omega⟩ :=
  rfl

@[simp]
theorem postConflictTau_apply_inr (k t : ℕ) (hk : 2 ≤ k) (q : Fin k × Fin t) :
    postConflictTau k t hk (Sum.inr q) = q.1 :=
  rfl

/-- The coalition `postConflictCoalition k t` has cardinality `2 * t`. -/
theorem card_postConflictCoalition (k t : ℕ) :
    #(postConflictCoalition k t) = 2 * t := by
  rw [postConflictCoalition, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- The subgraph induced by `postConflictCoalition k t` is a clique on `2 * t` vertices, so it
contains `(2 * t).choose 2` edges. -/
theorem inducedEdgeCount_postConflictCoalition (k t : ℕ) :
    inducedEdgeCount (postConflictGraph k t) (postConflictCoalition k t) = (2 * t).choose 2 := by
  rw [inducedEdgeCount_def]
  have htop : #((⊤ : SimpleGraph (Bool × Fin t)).edgeFinset) = (2 * t).choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
  rw [← htop]
  symm
  refine Finset.card_bij (fun e _ ↦ e.map Sum.inl) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ p₁ p₂ =>
      simp only [SimpleGraph.mem_edgeFinset] at he
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, postConflictCoalition,
        Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨he, fun v hv ↦ ?_⟩
      simp only [Sym2.map] at hv
      rcases Sym2.mem_iff.mp hv with h | h
      · exact ⟨p₁, h.symm⟩
      · exact ⟨p₂, h.symm⟩
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Sum.inl_injective heq
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ postConflictCoalition k t := he.2 u (Sym2.mem_mk_left u v)
      have hv : v ∈ postConflictCoalition k t := he.2 v (Sym2.mem_mk_right u v)
      simp only [postConflictCoalition, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      rcases hu with ⟨p₁, rfl⟩
      rcases hv with ⟨p₂, rfl⟩
      have hne : p₁ ≠ p₂ := he.1
      refine ⟨s(p₁, p₂), ?_, rfl⟩
      simp [hne]

private lemma sum_fin_ite_eq {t : ℕ} (P : Fin t → Prop) [DecidablePred P] :
    (∑ i : Fin t, if P i then 1 else 0) = #((Finset.univ : Finset (Fin t)).filter P) := by
  rw [Finset.card_filter]

private lemma card_fin_eq_zero {t : ℕ} (ht : 1 ≤ t) :
    #((Finset.univ : Finset (Fin t)).filter fun r ↦ r.val = 0) = 1 := by
  have heq : ((Finset.univ : Finset (Fin t)).filter fun r ↦ r.val = 0) = {⟨0, ht⟩} := by
    ext r
    simp [Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private lemma card_fin_ne {t : ℕ} (i : Fin t) :
    #((Finset.univ : Finset (Fin t)).filter fun i' ↦ i' ≠ i) = t - 1 := by
  have heq : ((Finset.univ : Finset (Fin t)).filter fun i' ↦ i' ≠ i) = Finset.univ.erase i := by
    ext i'
    simp [and_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma colorNeighborCount_postConflictSigma_inl {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (b : Bool) (i : Fin t) (c : Fin k) :
    colorNeighborCount (postConflictGraph k t) (postConflictSigma k t hk)
      (Sum.inl (b, i)) c = t := by
  rw [colorNeighborCount_def, Finset.card_filter]
  have huniv : (∑ u ∈ (postConflictGraph k t).neighborFinset (Sum.inl (b, i)),
      if postConflictSigma k t hk u = c then 1 else 0) =
      (∑ b' : Bool, ∑ i' : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (b, i)) (Sum.inl (b', i')) ∧
          postConflictSigma k t hk (Sum.inl (b', i')) = c then 1 else 0) +
      (∑ j : Fin k, ∑ r : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (b, i)) (Sum.inr (j, r)) ∧
          postConflictSigma k t hk (Sum.inr (j, r)) = c then 1 else 0) := by
    have hsub : (∑ u ∈ (postConflictGraph k t).neighborFinset (Sum.inl (b, i)),
        if postConflictSigma k t hk u = c then 1 else 0) =
        ∑ u ∈ (Finset.univ : Finset (PostConflictVertex k t)),
          if (postConflictGraph k t).Adj (Sum.inl (b, i)) u ∧
            postConflictSigma k t hk u = c then 1 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hadj : (postConflictGraph k t).Adj (Sum.inl (b, i)) u := by simpa using hu
        simp [hadj]
      · intro u _ hu
        have hadj : ¬ (postConflictGraph k t).Adj (Sum.inl (b, i)) u := by simpa using hu
        simp [hadj]
    rw [hsub, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [huniv, Fintype.sum_bool]
  rcases eq_or_ne c.val 0 with hc0 | hc0
  · cases b
    · have ht1 : (∑ i' : Fin t,
          if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (true, i')) ∧
            postConflictSigma k t hk (Sum.inl (true, i')) = c then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        have hne : postConflictSigma k t hk (Sum.inl (true, i')) ≠ c := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
      have hf1 : (∑ i' : Fin t,
          if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (false, i')) ∧
            postConflictSigma k t hk (Sum.inl (false, i')) = c then 1 else 0) = t - 1 := by
        have hcongr : ∀ i' ∈ (Finset.univ : Finset (Fin t)),
            (if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (false, i')) ∧
              postConflictSigma k t hk (Sum.inl (false, i')) = c then 1 else 0) =
            if i' ≠ i then 1 else 0 := by
          intro i' _
          have hcol : postConflictSigma k t hk (Sum.inl (false, i')) = c := Fin.ext hc0.symm
          have hadj : (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (false, i')) ↔
              i' ≠ i := by
            simp [postConflictGraph, postConflictAdj, ne_comm]
          simp [hcol, hadj]
        rw [Finset.sum_congr rfl hcongr, sum_fin_ite_eq, card_fin_ne]
      have hr : (∑ j : Fin k, ∑ r : Fin t,
          if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inr (j, r)) ∧
            postConflictSigma k t hk (Sum.inr (j, r)) = c then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single c]
        · have hcongr : ∀ r ∈ (Finset.univ : Finset (Fin t)),
              (if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inr (c, r)) ∧
                postConflictSigma k t hk (Sum.inr (c, r)) = c then 1 else 0) =
              if r.val = 0 then 1 else 0 := by
            intro r _
            simp [postConflictGraph, postConflictAdj, postConflictCoreAnchorAdj, hc0]
          rw [Finset.sum_congr rfl hcongr, sum_fin_ite_eq, card_fin_eq_zero ht]
        · intro j _ hjc
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [hjc]
        · intro hc_mem
          exact absurd (Finset.mem_univ c) hc_mem
      rw [ht1, hf1, hr]
      omega
    · have ht1 : (∑ i' : Fin t,
          if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (true, i')) ∧
            postConflictSigma k t hk (Sum.inl (true, i')) = c then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        have hne : postConflictSigma k t hk (Sum.inl (true, i')) ≠ c := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
      have hf1 : (∑ i' : Fin t,
          if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (false, i')) ∧
            postConflictSigma k t hk (Sum.inl (false, i')) = c then 1 else 0) = t := by
        have hcongr : ∀ i' ∈ (Finset.univ : Finset (Fin t)),
            (if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (false, i')) ∧
              postConflictSigma k t hk (Sum.inl (false, i')) = c then 1 else 0) = 1 := by
          intro i' _
          have hcol : postConflictSigma k t hk (Sum.inl (false, i')) = c := Fin.ext hc0.symm
          simp [postConflictGraph, postConflictAdj, hcol]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      have hr : (∑ j : Fin k, ∑ r : Fin t,
          if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inr (j, r)) ∧
            postConflictSigma k t hk (Sum.inr (j, r)) = c then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hjc : j = c
        · subst hjc
          simp [postConflictGraph, postConflictAdj, postConflictCoreAnchorAdj, hc0]
        · simp [hjc]
      rw [ht1, hf1, hr]
      omega
  · rcases eq_or_ne c.val 1 with hc1 | hc1
    · cases b
      · have ht1 : (∑ i' : Fin t,
            if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (true, i')) ∧
              postConflictSigma k t hk (Sum.inl (true, i')) = c then 1 else 0) = t := by
          have hcongr : ∀ i' ∈ (Finset.univ : Finset (Fin t)),
              (if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (true, i')) ∧
                postConflictSigma k t hk (Sum.inl (true, i')) = c then 1 else 0) = 1 := by
            intro i' _
            have hcol : postConflictSigma k t hk (Sum.inl (true, i')) = c := Fin.ext hc1.symm
            simp [postConflictGraph, postConflictAdj, hcol]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
        have hf1 : (∑ i' : Fin t,
            if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (false, i')) ∧
              postConflictSigma k t hk (Sum.inl (false, i')) = c then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          have hne : postConflictSigma k t hk (Sum.inl (false, i')) ≠ c := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
        have hr : (∑ j : Fin k, ∑ r : Fin t,
            if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inr (j, r)) ∧
              postConflictSigma k t hk (Sum.inr (j, r)) = c then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hjc : j = c
          · subst hjc
            simp [postConflictGraph, postConflictAdj, postConflictCoreAnchorAdj, hc1]
          · simp [hjc]
        rw [ht1, hf1, hr]
        omega
      · have ht1 : (∑ i' : Fin t,
            if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (true, i')) ∧
              postConflictSigma k t hk (Sum.inl (true, i')) = c then 1 else 0) = t - 1 := by
          have hcongr : ∀ i' ∈ (Finset.univ : Finset (Fin t)),
              (if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (true, i')) ∧
                postConflictSigma k t hk (Sum.inl (true, i')) = c then 1 else 0) =
              if i' ≠ i then 1 else 0 := by
            intro i' _
            have hcol : postConflictSigma k t hk (Sum.inl (true, i')) = c := Fin.ext hc1.symm
            have hadj : (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (true, i')) ↔
                i' ≠ i := by
              simp [postConflictGraph, postConflictAdj, ne_comm]
            simp [hcol, hadj]
          rw [Finset.sum_congr rfl hcongr, sum_fin_ite_eq, card_fin_ne]
        have hf1 : (∑ i' : Fin t,
            if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (false, i')) ∧
              postConflictSigma k t hk (Sum.inl (false, i')) = c then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          have hne : postConflictSigma k t hk (Sum.inl (false, i')) ≠ c := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
        have hr : (∑ j : Fin k, ∑ r : Fin t,
            if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inr (j, r)) ∧
              postConflictSigma k t hk (Sum.inr (j, r)) = c then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single c]
          · have hcongr : ∀ r ∈ (Finset.univ : Finset (Fin t)),
                (if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inr (c, r)) ∧
                  postConflictSigma k t hk (Sum.inr (c, r)) = c then 1 else 0) =
                if r.val = 0 then 1 else 0 := by
              intro r _
              simp [postConflictGraph, postConflictAdj, postConflictCoreAnchorAdj, hc1]
            rw [Finset.sum_congr rfl hcongr, sum_fin_ite_eq, card_fin_eq_zero ht]
          · intro j _ hjc
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            simp [hjc]
          · intro hc_mem
            exact absurd (Finset.mem_univ c) hc_mem
        rw [ht1, hf1, hr]
        omega
    · have ht1 : (∑ i' : Fin t,
          if (postConflictGraph k t).Adj (Sum.inl (b, i)) (Sum.inl (true, i')) ∧
            postConflictSigma k t hk (Sum.inl (true, i')) = c then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        have hne : postConflictSigma k t hk (Sum.inl (true, i')) ≠ c := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
      have hf1 : (∑ i' : Fin t,
          if (postConflictGraph k t).Adj (Sum.inl (b, i)) (Sum.inl (false, i')) ∧
            postConflictSigma k t hk (Sum.inl (false, i')) = c then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        have hne : postConflictSigma k t hk (Sum.inl (false, i')) ≠ c := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
      have hr : (∑ j : Fin k, ∑ r : Fin t,
          if (postConflictGraph k t).Adj (Sum.inl (b, i)) (Sum.inr (j, r)) ∧
            postConflictSigma k t hk (Sum.inr (j, r)) = c then 1 else 0) = t := by
        rw [Finset.sum_eq_single c]
        · have hcongr : ∀ r ∈ (Finset.univ : Finset (Fin t)),
              (if (postConflictGraph k t).Adj (Sum.inl (b, i)) (Sum.inr (c, r)) ∧
                postConflictSigma k t hk (Sum.inr (c, r)) = c then 1 else 0) = 1 := by
            intro r _
            have hadj : (postConflictGraph k t).Adj (Sum.inl (b, i)) (Sum.inr (c, r)) := by
              simp only [postConflictGraph, postConflictAdj, postConflictCoreAnchorAdj]
              exact Or.inr (by omega)
            simp [hadj]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
        · intro j _ hjc
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [hjc]
        · intro hc_mem
          exact absurd (Finset.mem_univ c) hc_mem
      rw [ht1, hf1, hr]
      omega

private lemma colorNeighborCount_postConflictSigma_inr_self_le {k t : ℕ} (hk : 2 ≤ k)
    (j : Fin k) (r : Fin t) :
    colorNeighborCount (postConflictGraph k t) (postConflictSigma k t hk)
      (Sum.inr (j, r)) j ≤ t := by
  rw [colorNeighborCount_def, Finset.card_filter]
  have huniv : (∑ u ∈ (postConflictGraph k t).neighborFinset (Sum.inr (j, r)),
      if postConflictSigma k t hk u = j then 1 else 0) =
      (∑ b : Bool, ∑ i : Fin t,
        if (postConflictGraph k t).Adj (Sum.inr (j, r)) (Sum.inl (b, i)) ∧
          postConflictSigma k t hk (Sum.inl (b, i)) = j then 1 else 0) +
      (∑ j' : Fin k, ∑ r' : Fin t,
        if (postConflictGraph k t).Adj (Sum.inr (j, r)) (Sum.inr (j', r')) ∧
          postConflictSigma k t hk (Sum.inr (j', r')) = j then 1 else 0) := by
    have hsub : (∑ u ∈ (postConflictGraph k t).neighborFinset (Sum.inr (j, r)),
        if postConflictSigma k t hk u = j then 1 else 0) =
        ∑ u ∈ (Finset.univ : Finset (PostConflictVertex k t)),
          if (postConflictGraph k t).Adj (Sum.inr (j, r)) u ∧
            postConflictSigma k t hk u = j then 1 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hadj : (postConflictGraph k t).Adj (Sum.inr (j, r)) u := by simpa using hu
        simp [hadj]
      · intro u _ hu
        have hadj : ¬ (postConflictGraph k t).Adj (Sum.inr (j, r)) u := by simpa using hu
        simp [hadj]
    rw [hsub, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [huniv, Fintype.sum_bool]
  have hr : (∑ j' : Fin k, ∑ r' : Fin t,
      if (postConflictGraph k t).Adj (Sum.inr (j, r)) (Sum.inr (j', r')) ∧
        postConflictSigma k t hk (Sum.inr (j', r')) = j then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
    by_cases hj' : j' = j <;> simp [postConflictGraph, postConflictAdj, hj']
  rw [hr, add_zero]
  by_cases hj1 : j.val = 1
  · have hf0 : (∑ i : Fin t,
        if (postConflictGraph k t).Adj (Sum.inr (j, r)) (Sum.inl (false, i)) ∧
          postConflictSigma k t hk (Sum.inl (false, i)) = j then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : postConflictSigma k t hk (Sum.inl (false, i)) ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
    have ht_le : (∑ i : Fin t,
        if (postConflictGraph k t).Adj (Sum.inr (j, r)) (Sum.inl (true, i)) ∧
          postConflictSigma k t hk (Sum.inl (true, i)) = j then 1 else 0) ≤ t := by
      calc
        _ ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ = t := by simp
    omega
  · have ht0 : (∑ i : Fin t,
        if (postConflictGraph k t).Adj (Sum.inr (j, r)) (Sum.inl (true, i)) ∧
          postConflictSigma k t hk (Sum.inl (true, i)) = j then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : postConflictSigma k t hk (Sum.inl (true, i)) ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
    have hf_le : (∑ i : Fin t,
        if (postConflictGraph k t).Adj (Sum.inr (j, r)) (Sum.inl (false, i)) ∧
          postConflictSigma k t hk (Sum.inl (false, i)) = j then 1 else 0) ≤ t := by
      calc
        _ ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ = t := by simp
    omega

private lemma le_colorNeighborCount_postConflictSigma_inr_of_ne {k t : ℕ} (hk : 2 ≤ k)
    {j c : Fin k} (hcj : c ≠ j) (r : Fin t) :
    t ≤ colorNeighborCount (postConflictGraph k t) (postConflictSigma k t hk)
      (Sum.inr (j, r)) c := by
  rw [colorNeighborCount_def]
  have hsub : (Finset.univ : Finset (Fin t)).image (fun r' ↦ Sum.inr (c, r')) ⊆
      ((postConflictGraph k t).neighborFinset (Sum.inr (j, r))).filter
        (fun u ↦ postConflictSigma k t hk u = c) := by
    intro u hu
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨r', rfl⟩
    refine Finset.mem_filter.mpr ⟨((postConflictGraph k t).mem_neighborFinset _ _).mpr ?_, rfl⟩
    exact hcj.symm
  calc
    t = #((Finset.univ : Finset (Fin t)).image (fun r' ↦ Sum.inr (c, r'))) := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
        Finset.card_univ, Fintype.card_fin]
    _ ≤ #(((postConflictGraph k t).neighborFinset (Sum.inr (j, r))).filter
        (fun u ↦ postConflictSigma k t hk u = c)) := Finset.card_le_card hsub

/-- For `2 ≤ k` and `1 ≤ t`, `postConflictSigma k t hk` is a Nash equilibrium of
`postConflictGraph k t`. -/
theorem isNashEquilibrium_postConflictSigma {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    IsNashEquilibrium (postConflictGraph k t) (postConflictSigma k t hk) := by
  intro v c
  rw [playerUtility_update_self]
  have hsum := playerUtility_add_colorNeighborCount (postConflictGraph k t)
    (postConflictSigma k t hk) v
  have hbd := colorNeighborCount_le_degree (postConflictGraph k t)
    (postConflictSigma k t hk) v c
  cases v with
  | inl p =>
    rcases p with ⟨b, i⟩
    have hself := colorNeighborCount_postConflictSigma_inl hk ht b i
      (postConflictSigma k t hk (Sum.inl (b, i)))
    have hother := colorNeighborCount_postConflictSigma_inl hk ht b i c
    omega
  | inr q =>
    rcases q with ⟨j, r⟩
    have hself : colorNeighborCount (postConflictGraph k t) (postConflictSigma k t hk)
        (Sum.inr (j, r)) (postConflictSigma k t hk (Sum.inr (j, r))) ≤ t :=
      colorNeighborCount_postConflictSigma_inr_self_le hk j r
    by_cases hcj : c = j
    · subst hcj
      change (postConflictGraph k t).degree (Sum.inr (c, r)) -
          colorNeighborCount (postConflictGraph k t) (postConflictSigma k t hk)
            (Sum.inr (c, r)) (postConflictSigma k t hk (Sum.inr (c, r))) ≤ _
      omega
    · have hother := le_colorNeighborCount_postConflictSigma_inr_of_ne hk hcj r
      omega

private lemma colorNeighborCount_postConflictTau_inl_self {k t : ℕ} (hk : 2 ≤ k)
    (b : Bool) (i : Fin t) :
    colorNeighborCount (postConflictGraph k t) (postConflictTau k t hk) (Sum.inl (b, i))
      (postConflictTau k t hk (Sum.inl (b, i))) = t - 1 := by
  rw [colorNeighborCount_def, Finset.card_filter]
  have huniv : (∑ u ∈ (postConflictGraph k t).neighborFinset (Sum.inl (b, i)),
      if postConflictTau k t hk u = postConflictTau k t hk (Sum.inl (b, i)) then 1 else 0) =
      (∑ b' : Bool, ∑ i' : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (b, i)) (Sum.inl (b', i')) ∧
          postConflictTau k t hk (Sum.inl (b', i')) =
            postConflictTau k t hk (Sum.inl (b, i)) then 1 else 0) +
      (∑ j : Fin k, ∑ r : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (b, i)) (Sum.inr (j, r)) ∧
          postConflictTau k t hk (Sum.inr (j, r)) =
            postConflictTau k t hk (Sum.inl (b, i)) then 1 else 0) := by
    have hsub : (∑ u ∈ (postConflictGraph k t).neighborFinset (Sum.inl (b, i)),
        if postConflictTau k t hk u = postConflictTau k t hk (Sum.inl (b, i)) then 1 else 0) =
        ∑ u ∈ (Finset.univ : Finset (PostConflictVertex k t)),
          if (postConflictGraph k t).Adj (Sum.inl (b, i)) u ∧
            postConflictTau k t hk u = postConflictTau k t hk (Sum.inl (b, i)) then 1 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hadj : (postConflictGraph k t).Adj (Sum.inl (b, i)) u := by simpa using hu
        simp [hadj]
      · intro u _ hu
        have hadj : ¬ (postConflictGraph k t).Adj (Sum.inl (b, i)) u := by simpa using hu
        simp [hadj]
    rw [hsub, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [huniv, Fintype.sum_bool]
  cases b
  · have ht1 : (∑ i' : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (true, i')) ∧
          postConflictTau k t hk (Sum.inl (true, i')) =
            postConflictTau k t hk (Sum.inl (false, i)) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      have hne : postConflictTau k t hk (Sum.inl (true, i')) ≠
          postConflictTau k t hk (Sum.inl (false, i)) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
    have hf1 : (∑ i' : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (false, i')) ∧
          postConflictTau k t hk (Sum.inl (false, i')) =
            postConflictTau k t hk (Sum.inl (false, i)) then 1 else 0) = t - 1 := by
      have hcongr : ∀ i' ∈ (Finset.univ : Finset (Fin t)),
          (if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (false, i')) ∧
            postConflictTau k t hk (Sum.inl (false, i')) =
              postConflictTau k t hk (Sum.inl (false, i)) then 1 else 0) =
          if i' ≠ i then 1 else 0 := by
        intro i' _
        have hadj : (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inl (false, i')) ↔
            i' ≠ i := by
          simp [postConflictGraph, postConflictAdj, ne_comm]
        simp [hadj]
      rw [Finset.sum_congr rfl hcongr, sum_fin_ite_eq, card_fin_ne]
    have hr : (∑ j : Fin k, ∑ r : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (false, i)) (Sum.inr (j, r)) ∧
          postConflictTau k t hk (Sum.inr (j, r)) =
            postConflictTau k t hk (Sum.inl (false, i)) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hj : postConflictTau k t hk (Sum.inr (j, r)) =
          postConflictTau k t hk (Sum.inl (false, i))
      · have hj1 : j.val = 1 := congrArg Fin.val hj
        simp [postConflictGraph, postConflictAdj, postConflictCoreAnchorAdj, hj1]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj
    rw [ht1, hf1, hr, zero_add, add_zero]
  · have ht1 : (∑ i' : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (true, i')) ∧
          postConflictTau k t hk (Sum.inl (true, i')) =
            postConflictTau k t hk (Sum.inl (true, i)) then 1 else 0) = t - 1 := by
      have hcongr : ∀ i' ∈ (Finset.univ : Finset (Fin t)),
          (if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (true, i')) ∧
            postConflictTau k t hk (Sum.inl (true, i')) =
              postConflictTau k t hk (Sum.inl (true, i)) then 1 else 0) =
          if i' ≠ i then 1 else 0 := by
        intro i' _
        have hadj : (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (true, i')) ↔
            i' ≠ i := by
          simp [postConflictGraph, postConflictAdj, ne_comm]
        simp [hadj]
      rw [Finset.sum_congr rfl hcongr, sum_fin_ite_eq, card_fin_ne]
    have hf1 : (∑ i' : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inl (false, i')) ∧
          postConflictTau k t hk (Sum.inl (false, i')) =
            postConflictTau k t hk (Sum.inl (true, i)) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      have hne : postConflictTau k t hk (Sum.inl (false, i')) ≠
          postConflictTau k t hk (Sum.inl (true, i)) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
    have hr : (∑ j : Fin k, ∑ r : Fin t,
        if (postConflictGraph k t).Adj (Sum.inl (true, i)) (Sum.inr (j, r)) ∧
          postConflictTau k t hk (Sum.inr (j, r)) =
            postConflictTau k t hk (Sum.inl (true, i)) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hj : postConflictTau k t hk (Sum.inr (j, r)) =
          postConflictTau k t hk (Sum.inl (true, i))
      · have hj0 : j.val = 0 := congrArg Fin.val hj
        simp [postConflictGraph, postConflictAdj, postConflictCoreAnchorAdj, hj0]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj
    rw [ht1, hf1, hr, add_zero, add_zero]

/-- For `2 ≤ k` and `1 ≤ t`, `(postConflictCoalition k t, postConflictTau k t hk)` is a strong
deviation from `postConflictSigma k t hk`. -/
theorem isStrongDeviation_postConflictTau {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    IsStrongDeviation (postConflictGraph k t) (postConflictSigma k t hk)
      (postConflictCoalition k t) (postConflictTau k t hk) := by
  refine ⟨⟨Sum.inl (false, ⟨0, ht⟩),
    Finset.mem_image.mpr ⟨(false, ⟨0, ht⟩), Finset.mem_univ _, rfl⟩⟩, ?_, ?_⟩
  · intro v hv
    cases v with
    | inl p =>
      exfalso
      exact hv (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    | inr q => rfl
  · intro v hv
    simp only [postConflictCoalition, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨⟨b, i⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · cases b <;> simp [postConflictTau, postConflictSigma, Fin.ext_iff]
    · have hσ_sum := playerUtility_add_colorNeighborCount (postConflictGraph k t)
        (postConflictSigma k t hk) (Sum.inl (b, i))
      have hτ_sum := playerUtility_add_colorNeighborCount (postConflictGraph k t)
        (postConflictTau k t hk) (Sum.inl (b, i))
      have hσ_self := colorNeighborCount_postConflictSigma_inl hk ht b i
        (postConflictSigma k t hk (Sum.inl (b, i)))
      have hτ_self := colorNeighborCount_postConflictTau_inl_self hk b i
      omega

/-- After the deviation `postConflictTau k t hk`, the number of monochromatic edges inside
`postConflictCoalition k t` equals `t * (t - 1)`. -/
theorem inducedMonoEdgeCount_postConflictTau {k t : ℕ} (hk : 2 ≤ k) :
    inducedMonoEdgeCount (postConflictGraph k t) (postConflictCoalition k t)
      (postConflictTau k t hk) = t * (t - 1) := by
  rw [inducedMonoEdgeCount_def]
  have htop : #(((⊤ : SimpleGraph (Fin t)).edgeFinset).disjSum
      ((⊤ : SimpleGraph (Fin t)).edgeFinset)) = t * (t - 1) := by
    obtain ⟨q, hq⟩ := (Nat.even_mul_pred_self t).two_dvd
    rw [Finset.card_disjSum, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      Nat.choose_two_right, hq]
    omega
  rw [← htop]
  symm
  refine Finset.card_bij (fun x _ ↦ match x with
    | Sum.inl e => e.map fun i ↦ Sum.inl (false, i)
    | Sum.inr e => e.map fun i ↦ Sum.inl (true, i)) ?_ ?_ ?_
  · intro x hx
    cases x with
    | inl e =>
      induction e using Sym2.ind with
      | _ i₁ i₂ =>
        rw [Finset.inl_mem_disjSum, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx
        refine Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr (by simpa [postConflictGraph, postConflictAdj] using hx),
            fun v hv ↦ ?_, rfl⟩
        rcases Sym2.mem_iff.mp hv with h | h
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩
    | inr e =>
      induction e using Sym2.ind with
      | _ i₁ i₂ =>
        rw [Finset.inr_mem_disjSum, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx
        refine Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr (by simpa [postConflictGraph, postConflictAdj] using hx),
            fun v hv ↦ ?_, rfl⟩
        rcases Sym2.mem_iff.mp hv with h | h
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩
  · intro x₁ _ x₂ _ heq
    cases x₁ with
    | inl e₁ =>
      cases x₂ with
      | inl e₂ =>
        congr 1
        refine Sym2.map.injective (fun i₁ i₂ h ↦ ?_) heq
        exact (Prod.mk.inj (Sum.inl.inj h)).2
      | inr e₂ =>
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            simp at heq
    | inr e₁ =>
      cases x₂ with
      | inl e₂ =>
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            simp at heq
      | inr e₂ =>
        congr 1
        refine Sym2.map.injective (fun i₁ i₂ h ↦ ?_) heq
        exact (Prod.mk.inj (Sum.inl.inj h)).2
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ postConflictCoalition k t := he.2.1 u (Sym2.mem_mk_left u v)
      have hv : v ∈ postConflictCoalition k t := he.2.1 v (Sym2.mem_mk_right u v)
      simp only [postConflictCoalition, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      rcases hu with ⟨⟨b₁, i₁⟩, rfl⟩
      rcases hv with ⟨⟨b₂, i₂⟩, rfl⟩
      have hadj : (b₁, i₁) ≠ (b₂, i₂) := he.1
      have hcol : postConflictTau k t hk (Sum.inl (b₁, i₁)) =
          postConflictTau k t hk (Sum.inl (b₂, i₂)) := he.2.2
      cases b₁ <;> cases b₂ <;> simp [postConflictTau, Fin.ext_iff] at hcol
      · have hi : i₁ ≠ i₂ := fun h ↦ hadj (Prod.ext rfl h)
        refine ⟨Sum.inl s(i₁, i₂), ?_, rfl⟩
        simp [hi]
      · have hi : i₁ ≠ i₂ := fun h ↦ hadj (Prod.ext rfl h)
        refine ⟨Sum.inr s(i₁, i₂), ?_, rfl⟩
        simp [hi]

/-- `postConflictTau` attains equality in the post-deviation conflict upper bound
`M_S(τ) = ⌊(2 * e(S) - |S|) / 4⌋`. -/
theorem inducedMonoEdgeCount_postConflictTau_eq_bound {k t : ℕ} (hk : 2 ≤ k) :
    inducedMonoEdgeCount (postConflictGraph k t) (postConflictCoalition k t)
      (postConflictTau k t hk) =
      (2 * inducedEdgeCount (postConflictGraph k t) (postConflictCoalition k t) -
        #(postConflictCoalition k t)) / 4 := by
  rw [inducedMonoEdgeCount_postConflictTau hk, inducedEdgeCount_postConflictCoalition,
    card_postConflictCoalition]
  have heven : 2 ∣ 2 * t * (2 * t - 1) := dvd_mul_of_dvd_left (dvd_mul_right 2 t) _
  have hchoose : 2 * (2 * t).choose 2 = 2 * t * (2 * t - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' heven]
  rw [hchoose]
  have hmul : 2 * t * (2 * t - 1) - 2 * t = 4 * (t * (t - 1)) := by
    cases t with
    | zero => simp
    | succ m =>
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      have hge : 2 * (m + 1) ≤ 2 * (m + 1) * (2 * m + 1) := by nlinarith
      rw [h1, h2]
      zify [hge]
      ring
  rw [hmul, Nat.mul_div_cancel_left _ (by omega)]

/-- For every `k ≥ 2` and arbitrarily large coalition size threshold `N`, there exists a Nash
equilibrium and strong deviation attaining equality in the post-deviation conflict bound. -/
theorem exists_post_deviation_conflicts_eq {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (σ τ : V → Fin k) (S : Finset V),
      IsNashEquilibrium G σ ∧ IsStrongDeviation G σ S τ ∧ N ≤ #S ∧
        inducedMonoEdgeCount G S τ = (2 * inducedEdgeCount G S - #S) / 4 := by
  refine ⟨PostConflictVertex k (N + 1), inferInstance, inferInstance,
    postConflictGraph k (N + 1), inferInstance,
    postConflictSigma k (N + 1) hk, postConflictTau k (N + 1) hk,
    postConflictCoalition k (N + 1),
    isNashEquilibrium_postConflictSigma hk (Nat.succ_pos N),
    isStrongDeviation_postConflictTau hk (Nat.succ_pos N), ?_,
    inducedMonoEdgeCount_postConflictTau_eq_bound hk⟩
  rw [card_postConflictCoalition]
  omega

/-- For `2 ≤ k` and `4 ≤ t`, the surviving internal monochromatic edges strictly outnumber the
coalition size: `|S| < M_S(τ)`. -/
theorem postConflictTau_gt_card {k t : ℕ} (hk : 2 ≤ k) (ht : 4 ≤ t) :
    #(postConflictCoalition k t) <
      inducedMonoEdgeCount (postConflictGraph k t) (postConflictCoalition k t)
        (postConflictTau k t hk) := by
  rw [card_postConflictCoalition, inducedMonoEdgeCount_postConflictTau (t := t) hk]
  rcases Nat.exists_eq_add_of_le ht with ⟨m, rfl⟩
  have hsub : 4 + m - 1 = 3 + m := by omega
  rw [hsub]
  nlinarith

/-- For every `k ≥ 2`, the ratio `M_S(τ) / |S|` is unbounded across strong deviations from Nash
equilibria. -/
theorem exists_postConflictTau_ratio_gt {k : ℕ} (hk : 2 ≤ k) (C : ℕ) :
    ∃ t ≥ 1, C * #(postConflictCoalition k t) <
      inducedMonoEdgeCount (postConflictGraph k t) (postConflictCoalition k t)
        (postConflictTau k t hk) := by
  refine ⟨2 * C + 2, by omega, ?_⟩
  rw [card_postConflictCoalition, inducedMonoEdgeCount_postConflictTau (t := 2 * C + 2) hk]
  have hsub : 2 * C + 2 - 1 = 2 * C + 1 := by omega
  rw [hsub]
  nlinarith

end SharpnessFamily

section DensityCorollary

variable {V : Type*} (G : SimpleGraph V)

private lemma two_mul_inducedEdgeCount_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) :
    2 * inducedEdgeCount G S ≤ #S * (#S - 1) := by
  let H := G.induce (S : Set V)
  have hedge : #H.edgeFinset = inducedEdgeCount G S := by
    rw [inducedEdgeCount_def]
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, H] at he
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he, fun v hv ↦ ?_⟩
        simp only [Sym2.map] at hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact a.2
        · exact b.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ S := he.2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ S := he.2 v (Sym2.mem_mk_right u v)
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), SimpleGraph.mem_edgeFinset.mpr he.1, rfl⟩
  rw [← hedge, ← H.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : S, H.degree v ≤ ∑ _v : S, (#S - 1) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hlt : H.degree v < Fintype.card S := H.degree_lt_card_verts v
      rw [Fintype.card_coe] at hlt
      omega
    _ = #S * (#S - 1) := by simp

/-- If `σ` is a Nash equilibrium, `(S, τ)` is a strong deviation, and the induced subgraph on `S`
has average degree `2 * e(S) / |S| ≤ 5`, then `M_S(τ) ≤ |S|`. -/
theorem inducedMonoEdgeCount_le_card_of_two_mul_inducedEdgeCount_le [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ]
    {σ τ : V → κ} {S : Finset V}
    (hne : IsNashEquilibrium G σ) (hdev : IsStrongDeviation G σ S τ)
    (hdens : 2 * inducedEdgeCount G S ≤ 5 * #S) :
    inducedMonoEdgeCount G S τ ≤ #S := by
  have hbound := (post_deviation_conflicts G hne hdev).1
  omega

/-- Conversely, if `|S| < M_S(τ)` for a strong deviation `(S, τ)` from a Nash equilibrium `σ`,
then `2 * e(S) ≥ 5 * |S| + 4` and `|S| ≥ 7`. -/
theorem two_mul_inducedEdgeCount_ge_and_card_ge_seven_of_gt [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ]
    {σ τ : V → κ} {S : Finset V}
    (hne : IsNashEquilibrium G σ) (hdev : IsStrongDeviation G σ S τ)
    (hgt : #S < inducedMonoEdgeCount G S τ) :
    5 * #S + 4 ≤ 2 * inducedEdgeCount G S ∧ 7 ≤ #S := by
  have hbound := (post_deviation_conflicts G hne hdev).1
  have hdens : 5 * #S + 4 ≤ 2 * inducedEdgeCount G S := by omega
  refine ⟨hdens, ?_⟩
  have hclq := two_mul_inducedEdgeCount_le G S
  have hpos : 1 ≤ #S := hdev.1.card_pos
  rcases Nat.exists_eq_add_of_le hpos with ⟨m, hm⟩
  rw [hm] at hdens hclq
  have hsub : 1 + m - 1 = m := by omega
  rw [hsub] at hclq
  nlinarith

end DensityCorollary

end Papers.arxiv_2610_04948
