module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Bjarne Schülke, Xin Zhang,
   "Bootstrap percolation of extension hypergraphs", arXiv:2604.04607 (v1),
   https://arxiv.org/abs/2604.04607v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04607.GoodVertices
public import Papers.arxiv_2604_04607.TuranAndDigraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bootstrap Percolation of Extension Hypergraphs: Real Steps and Essential Pairs

Real steps (`IsRealStep`), `m`-essential copies `F_m` (`essentialCopy`), `m`-essential pairs `e_m`
(`essentialPair`), essential pair sets `ℰ_{≤ m}` (`essentialPairsLe`) and `ℰ^v`
(`essentialPairsAt`), Observation 3.3 (`obs_atMostTwiceEssential`), Lemma 3.6
(`lem_essential_bounded`), and Lemma 3.7 (`lem_matchingEssential`).

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`), Section 3:
  `IsRealStep`, `essentialCopy`, `essentialPair`, `obs_atMostTwiceEssential` (Observation 3.3),
  `essentialPairsLe`, `essentialPairs`, `essentialPairsAt`, `lem_essential_bounded` (Lemma 3.6),
  and `lem_matchingEssential` (Lemma 3.7).

## Formalization Notes

None.
-/

public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

/-! ### Real steps, essential copies `F_m`, and essential pairs `e_m` -/

section EssentialDefs

/-- A step `m ≥ 1` is a **real step** if `E(𝒞(H_m)) \ E(𝒞(H_{m-1}))` is nonempty. -/
def IsRealStep {U V : Type*} [DecidableEq U] [Fintype U] [Fintype V]
    (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) : Prop := by
  classical
  exact 1 ≤ m ∧
    (centerEdges G k hk (bootstrapProcess (kExtension G k hk) H m) \
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 1))).Nonempty

lemma isRealStep_iff {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H : UniformHypergraph k V} {m : ℕ} :
    IsRealStep G hk H m ↔
      1 ≤ m ∧
        (centerEdges G k hk (bootstrapProcess (kExtension G k hk) H m) \
          centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 1))).Nonempty := by
  dsimp only [IsRealStep]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩⟩ <;>
    · simp only [Finset.mem_sdiff] at hp ⊢; exact hp

/-- Every real step `m` satisfies `m ≤ runningTime (kExtension G k hk) H`. -/
theorem realStep_le_runningTime {U V : Type*} [DecidableEq U] [Fintype U] [Fintype V]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H : UniformHypergraph k V} {m : ℕ} (hm : IsRealStep G hk H m) :
    m ≤ runningTime (kExtension G k hk) H := by
  classical
  rw [isRealStep_iff] at hm; by_contra hlt
  have heq := bootstrapProcess_eq_of_runningTime_le (kExtension G k hk) H (by omega : _ ≤ m - 1)
  have hstep : bootstrapProcess (kExtension G k hk) H (m - 1) =
      bootstrapProcess (kExtension G k hk) H m := by rwa [show m - 1 + 1 = m by omega] at heq
  obtain ⟨p, hp⟩ := hm.2; rw [Finset.mem_sdiff, hstep] at hp; exact hp.2 hp.1

private lemma exists_essentialCopy {U V : Type*} [DecidableEq U] [Fintype U] [Fintype V]
    (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (hm : IsRealStep G hk H m) :
    ∃ F : MarkedCopy G k hk (bootstrapProcess (kExtension G k hk) H m),
      ∃ p ∈ F.centerGraph.edgeFinset,
        p ∉ centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 1)) := by
  classical
  obtain ⟨p, hp⟩ := (isRealStep_iff.mp hm).2
  rcases Finset.mem_sdiff.mp hp with ⟨hp_m, hp_not⟩
  obtain ⟨F, hpF⟩ := mem_centerEdges_iff_markedCopy.mp hp_m; exact ⟨F, p, hpF, hp_not⟩

/-- For a real step `m`, the chosen `m`-essential copy `F_m` of `F^{(k)}(G)` in `H_m`. -/
noncomputable def essentialCopy {U V : Type*} [DecidableEq U] [Fintype U] [Fintype V]
    (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (hm : IsRealStep G hk H m) :
    MarkedCopy G k hk (bootstrapProcess (kExtension G k hk) H m) :=
  (exists_essentialCopy G hk H m hm).choose

/-- The center graph of `essentialCopy` has at least one edge absent from `E(𝒞(H_{m-1}))`. -/
lemma essentialCopy_sdiff_nonempty {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (hm : IsRealStep G hk H m) :
    ((essentialCopy G hk H m hm).centerGraph.edgeFinset \
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 1))).Nonempty :=
  let ⟨p, hpF, hp_not⟩ := (exists_essentialCopy G hk H m hm).choose_spec
  ⟨p, Finset.mem_sdiff.mpr ⟨hpF, hp_not⟩⟩

private lemma exists_essentialPair {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (hm : IsRealStep G hk H m) :
    ∃ p ∈ (essentialCopy G hk H m hm).centerGraph.edgeFinset,
      ∀ q ∈ (essentialCopy G hk H m hm).centerGraph.edgeFinset,
        pairMatchDegree (bootstrapProcess (kExtension G k hk) H (m - 1)) p ≤
          pairMatchDegree (bootstrapProcess (kExtension G k hk) H (m - 1)) q :=
  let ⟨p₀, hp₀⟩ := essentialCopy_sdiff_nonempty G hk H m hm
  Finset.exists_min_image _ _ ⟨p₀, (Finset.mem_sdiff.mp hp₀).1⟩

/-- For a real step `m`, the `m`-essential pair `e_m ∈ E(C(F_m))` minimizing
`d^{\mathrm{match}}_{H_{m-1}}`. -/
noncomputable def essentialPair {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (hm : IsRealStep G hk H m) : Finset V :=
  (exists_essentialPair G hk H m hm).choose

lemma essentialPair_mem_centerGraph {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (hm : IsRealStep G hk H m) :
    essentialPair G hk H m hm ∈ (essentialCopy G hk H m hm).centerGraph.edgeFinset :=
  (exists_essentialPair G hk H m hm).choose_spec.1

lemma essentialPair_mem_centerEdges {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (hm : IsRealStep G hk H m) :
    essentialPair G hk H m hm ∈
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H m) :=
  mem_centerEdges_iff_markedCopy.mpr
    ⟨essentialCopy G hk H m hm, essentialPair_mem_centerGraph G hk H m hm⟩

lemma essentialPair_card_eq_two {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (hm : IsRealStep G hk H m) :
    #(essentialPair G hk H m hm) = 2 :=
  card_eq_two_of_mem_centerEdges (essentialPair_mem_centerEdges G hk H m hm)

lemma essentialPair_le_pairMatchDegree {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (hm : IsRealStep G hk H m)
    {q : Finset V} (hq : q ∈ (essentialCopy G hk H m hm).centerGraph.edgeFinset) :
    pairMatchDegree (bootstrapProcess (kExtension G k hk) H (m - 1))
        (essentialPair G hk H m hm) ≤
      pairMatchDegree (bootstrapProcess (kExtension G k hk) H (m - 1)) q :=
  (exists_essentialPair G hk H m hm).choose_spec.2 q hq

private lemma essentialPair_congr {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) {a b : ℕ} (ha : IsRealStep G hk H a)
    (hb : IsRealStep G hk H b) (hab : a = b) :
    essentialPair G hk H a ha = essentialPair G hk H b hb := by subst hab; rfl

/-- Predicate asserting that `p` is the `m`-essential pair at step `m`. -/
def IsEssentialAt {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) (p : Finset V) : Prop :=
  ∃ hm : IsRealStep G hk H m, essentialPair G hk H m hm = p

lemma isEssentialAt_iff {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H : UniformHypergraph k V} {m : ℕ} {p : Finset V} :
    IsEssentialAt G hk H m p ↔ ∃ hm : IsRealStep G hk H m, essentialPair G hk H m hm = p :=
  Iff.rfl

/-- The finset `ℰ_{≤ M}` of pairs that are `m`-essential for some `1 ≤ m ≤ M`. -/
noncomputable def essentialPairsLe {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (M : ℕ) : Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard 2).filter fun p ↦ ∃ m ∈ Finset.Icc 1 M, IsEssentialAt G hk H m p

lemma essentialPairsLe_def {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (M : ℕ) :
    essentialPairsLe G hk H M = by
      classical
      exact (Finset.univ.powersetCard 2).filter fun p ↦
        ∃ m ∈ Finset.Icc 1 M, IsEssentialAt G hk H m p := by rfl

@[simp]
lemma mem_essentialPairsLe_iff {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H : UniformHypergraph k V} {M : ℕ} {p : Finset V} :
    p ∈ essentialPairsLe G hk H M ↔ ∃ m, 1 ≤ m ∧ m ≤ M ∧ IsEssentialAt G hk H m p := by
  classical
  rw [essentialPairsLe_def]; simp only [Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨_, m, hm, hess⟩ ↦ ⟨m, (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, hess⟩,
    fun ⟨m, hm1, hmM, hm, hp⟩ ↦ ⟨⟨Finset.subset_univ _,
      hp ▸ essentialPair_card_eq_two G hk H m hm⟩, m, Finset.mem_Icc.mpr ⟨hm1, hmM⟩, hm, hp⟩⟩

/-- The finset `ℰ` of all essential pairs across the process up to `runningTime`. -/
noncomputable def essentialPairs {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) : Finset (Finset V) :=
  essentialPairsLe G hk H (runningTime (kExtension G k hk) H)

lemma essentialPairs_def {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) :
    essentialPairs G hk H = essentialPairsLe G hk H (runningTime (kExtension G k hk) H) := by rfl

@[simp]
lemma mem_essentialPairs_iff {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H : UniformHypergraph k V} {p : Finset V} :
    p ∈ essentialPairs G hk H ↔ ∃ m, IsEssentialAt G hk H m p := by
  classical
  rw [essentialPairs_def, mem_essentialPairsLe_iff]
  exact ⟨fun ⟨m, _, _, hm⟩ ↦ ⟨m, hm⟩,
    fun ⟨m, hm, hp⟩ ↦ ⟨m, (isRealStep_iff.mp hm).1, realStep_le_runningTime hm, hm, hp⟩⟩

/-- The finset `ℰ_{≤ M}^v` of pairs in `ℰ_{≤ M}` incident to `v`. -/
noncomputable def essentialPairsLeAt {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (M : ℕ) (v : V) : Finset (Finset V) :=
  (essentialPairsLe G hk H M).filter (v ∈ ·)

lemma essentialPairsLeAt_def {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (M : ℕ) (v : V) :
    essentialPairsLeAt G hk H M v = (essentialPairsLe G hk H M).filter (v ∈ ·) := by rfl

lemma mem_essentialPairsLeAt_iff {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H : UniformHypergraph k V} {M : ℕ} {v : V} {p : Finset V} :
    p ∈ essentialPairsLeAt G hk H M v ↔ p ∈ essentialPairsLe G hk H M ∧ v ∈ p := by
  rw [essentialPairsLeAt_def, Finset.mem_filter]

/-- The finset `ℰ^v` of all essential pairs containing `v`. -/
noncomputable def essentialPairsAt {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (v : V) : Finset (Finset V) :=
  (essentialPairs G hk H).filter (v ∈ ·)

lemma essentialPairsAt_def {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (v : V) :
    essentialPairsAt G hk H v = (essentialPairs G hk H).filter (v ∈ ·) := by rfl

lemma mem_essentialPairsAt_iff {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H : UniformHypergraph k V} {v : V} {p : Finset V} :
    p ∈ essentialPairsAt G hk H v ↔ p ∈ essentialPairs G hk H ∧ v ∈ p := by
  rw [essentialPairsAt_def, Finset.mem_filter]

end EssentialDefs

/-! ### Observation 3.3: At most twice essential -/

section AtMostTwice

private lemma centerGraph_edgeFinset_subset_centerEdges_of_pairMatchDegree_gt
    {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k)
    {H' H'' : UniformHypergraph k V} (F : MarkedCopy G k (Nat.le_of_succ_le hk) H'')
    (hdeg : ∀ q ∈ F.centerGraph.edgeFinset,
      Fintype.card U + (Fintype.card U).choose 2 * (k - 2) < pairMatchDegree H' q) :
    F.centerGraph.edgeFinset ⊆ centerEdges G k (Nat.le_of_succ_le hk) H' := by
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  let q_of : ↥G.edgeFinset → Finset V :=
    fun e ↦ e.1.toFinset.map ⟨F.centerVertex, F.centerVertex_injective⟩
  have hex : ∀ e : ↥G.edgeFinset, ∃ M, IsPairMatching H' (q_of e) M ∧
      #M = pairMatchDegree H' (q_of e) := fun e ↦
    exists_isPairMatching_card_eq_pairMatchDegree H' (q_of e)
  let M : ↥G.edgeFinset → Finset (Finset V) := fun e ↦ (hex e).choose
  have hM_spec : ∀ e, IsPairMatching H' (q_of e) (M e) ∧ #(M e) = pairMatchDegree H' (q_of e) :=
    fun e ↦ (hex e).choose_spec
  let B : Finset V := Finset.univ.image F.centerVertex
  have hM_size : ∀ e ∈ (Finset.univ : Finset ↥G.edgeFinset),
      #B + #(Finset.univ : Finset ↥G.edgeFinset) * (k - 2) < #(M e) := fun e _ ↦ by
    have hB : #B ≤ Fintype.card U := Finset.card_image_le.trans (by rw [Finset.card_univ])
    have hE : #(Finset.univ : Finset ↥G.edgeFinset) ≤ (Fintype.card U).choose 2 := by
      rw [Finset.card_univ, Fintype.card_coe]; exact card_edgeFinset_le_choose_two G
    rw [(hM_spec e).2]
    exact lt_of_le_of_lt (Nat.add_le_add hB (Nat.mul_le_mul_right _ hE))
      (hdeg (q_of e) (F.mem_centerGraph_edgeFinset_iff.mpr ⟨e, rfl⟩))
  obtain ⟨y, hy_mem, hy_disj⟩ := exists_pairwiseDisjoint_from_matchings B
    (Finset.univ : Finset ↥G.edgeFinset) (k - 2) M
    (fun e _ ↦ (isPairMatching_iff.mp (hM_spec e).1).2)
    (fun e _ u hu ↦ ⟨Finset.card_pos.mp
      (by have := ((isPairMatching_iff.mp (hM_spec e).1).1 u hu).1; omega),
      le_of_eq ((isPairMatching_iff.mp (hM_spec e).1).1 u hu).1⟩) hM_size
  let F' : MarkedCopy G k hk2 H' := markedCopyOfCenter hk2 F.centerVertex F.centerVertex_injective
    y (fun e ↦ ((isPairMatching_iff.mp (hM_spec e).1).1 (y e)
      (hy_mem e (Finset.mem_univ e)).1).1)
    (fun e ↦ (hy_mem e (Finset.mem_univ e)).2) (by simpa using hy_disj) fun e ↦ by
      have hmem := ((isPairMatching_iff.mp (hM_spec e).1).1
        (y e) (hy_mem e (Finset.mem_univ e)).1).2.2
      have hcomm : y e ∪ q_of e = e.1.toFinset.image F.centerVertex ∪ y e := by
        rw [Finset.union_comm]; simp [q_of, Finset.map_eq_image]
      rwa [← hcomm]
  have hcg_eq : F'.centerGraph = F.centerGraph := by
    refine CenterGraph.ext ?_ (funext fun v₁ ↦ funext fun v₂ ↦ propext ?_)
    · dsimp only [F']; rw [markedCopyOfCenter_centerGraph_verts]
      ext v; rw [Finset.mem_image, F.mem_centerGraph_verts_iff]
      exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_univ u, hu⟩⟩
    · dsimp only [F']; rw [markedCopyOfCenter_centerGraph_adj_iff, F.centerGraph_adj_iff]
  intro q hq; rw [← hcg_eq] at hq
  exact mem_centerEdges_iff_markedCopy.mpr ⟨F', hq⟩

private lemma contradiction_of_lt_pairMatchDegree {U V : Type*} [DecidableEq U] [Fintype U]
    [DecidableEq V] [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k)
    {H : UniformHypergraph k V} {m' : ℕ} (hm' : IsRealStep G (Nat.le_of_succ_le hk) H m')
    (hgt : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) <
      pairMatchDegree (bootstrapProcess (kExtension G k (Nat.le_of_succ_le hk)) H (m' - 1))
        (essentialPair G (Nat.le_of_succ_le hk) H m' hm')) : False := by
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  have hsub := centerGraph_edgeFinset_subset_centerEdges_of_pairMatchDegree_gt hk
    (essentialCopy G hk2 H m' hm') (fun q hq ↦
      lt_of_lt_of_le hgt (essentialPair_le_pairMatchDegree G hk2 H m' hm' hq))
  obtain ⟨q, hq⟩ := essentialCopy_sdiff_nonempty G hk2 H m' hm'
  rw [Finset.mem_sdiff] at hq; exact hq.2 (hsub hq.1)

/-- **Observation 3.3**: Every pair `p` is chosen as an `m`-essential pair for at most two
distinct steps `m ∈ [1, runningTime]`. -/
theorem obs_atMostTwiceEssential {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k V)
    (hn : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) +
      (Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + 1) * (k - 2) ≤ Fintype.card V) :
    ∀ p : Finset V, by
      classical
      exact #((Finset.Icc 1 (runningTime (kExtension G k (Nat.le_of_succ_le hk)) H)).filter
        fun m ↦ IsEssentialAt G (Nat.le_of_succ_le hk) H m p) ≤ 2 := by
  classical
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  intro p; by_contra hgt
  set S := (Finset.Icc 1 (runningTime (kExtension G k hk2) H)).filter
    fun m ↦ IsEssentialAt G hk2 H m p
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m₁ := S.min' hSne; let m₃ := S.max' hSne
  have hm₁_mem : m₁ ∈ S := Finset.min'_mem S hSne
  have hm₃_mem : m₃ ∈ S := Finset.max'_mem S hSne
  have hm₁_le_m₃ : m₁ + 1 ≤ m₃ - 1 := by
    by_contra hlt
    have hsub : S ⊆ {m₁, m₁ + 1} := fun x hx ↦ by
      have h1 := Finset.min'_le S x hx; have h2 := Finset.le_max' S x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hcard : #S ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  rcases (isEssentialAt_iff.mp (Finset.mem_filter.mp hm₁_mem).2) with ⟨hm₁, hp₁⟩
  rcases (isEssentialAt_iff.mp (Finset.mem_filter.mp hm₃_mem).2) with ⟨hm₃, hp₃⟩
  let F₁ := essentialCopy G hk2 H m₁ hm₁
  obtain ⟨e₀, he₀⟩ := F₁.mem_centerGraph_edgeFinset_iff.mp
    (hp₁ ▸ essentialPair_mem_centerGraph G hk2 H m₁ hm₁)
  have he₀_img : e₀.1.toFinset.image F₁.centerVertex = p := by
    simpa [Finset.map_eq_image] using he₀
  let M : ℕ := Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + 1
  have hsum : ∑ _ : Fin M, (k - 2) ≤ #(Finset.univ \ F₁.sub.verts) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    dsimp only [M]; have hF₁ := F₁.card_sub_verts_le
    have hE := Nat.mul_le_mul_right (k - 2) (card_edgeFinset_le_choose_two G); omega
  obtain ⟨w, hw_mem, hw_disj⟩ := exists_pairwiseDisjoint_finsets
    (Finset.univ \ F₁.sub.verts) (Finset.univ : Finset (Fin M)) (fun _ ↦ k - 2) hsum
  have hw_disj_F : ∀ a : Fin M, Disjoint (w a) F₁.sub.verts := fun a ↦
    Finset.disjoint_left.mpr fun v hv hvF ↦
      (Finset.mem_sdiff.mp ((hw_mem a (Finset.mem_univ a)).1 hv)).2 hvF
  have hw_inj : Set.InjOn w (Finset.univ : Finset (Fin M)) := fun a _ b _ hab ↦ by
    by_contra hne
    have hdisj := hw_disj (Finset.mem_univ a) (Finset.mem_univ b) hne
    dsimp only [Function.onFun] at hdisj; rw [hab, Finset.disjoint_self_iff_empty] at hdisj
    have hca := (hw_mem b (Finset.mem_univ b)).2; rw [hdisj, Finset.card_empty] at hca; omega
  have hdeg_m₁ : M ≤ pairMatchDegree (bootstrapProcess (kExtension G k hk2) H (m₁ + 1)) p := by
    have h := pairMatchDegree_ge_of_subset hk (p := p) hw_inj (fun a _ ↦
      ⟨(hw_mem a (Finset.mem_univ a)).2,
        (hw_disj_F a).mono_right (by
          rw [← he₀_img]; intro v hv
          rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact F₁.centerVertex_mem_verts u),
        by have hed := obs_almostFullDegree_one hk2 H F₁ (hw_mem a (Finset.mem_univ a)).2
              (hw_disj_F a) (e := e₀)
           rwa [he₀_img, Finset.union_comm] at hed⟩) hw_disj
    rwa [Finset.card_univ, Fintype.card_fin] at h
  exact contradiction_of_lt_pairMatchDegree hk hm₃ (by
    rw [hp₃]
    exact hdeg_m₁.trans (pairMatchDegree_mono (bootstrapProcess_edges_mono _ H hm₁_le_m₃) p))

end AtMostTwice

/-! ### Lemma 3.6: Bounded essential degree `|ℰ^v| ≤ c^3` -/

section EssentialBounded

private noncomputable def otherPairVertex {V : Type*} [DecidableEq V] (v : V) (p : Finset V) :
    V :=
  if h : (p.erase v).Nonempty then h.choose else v

private lemma eq_pair_otherPairVertex {V : Type*} [DecidableEq V] {v : V} {p : Finset V}
    (hv : v ∈ p) (hp2 : #p = 2) :
    p = {v, otherPairVertex v p} ∧ otherPairVertex v p ≠ v := by
  have hcard : #(p.erase v) = 1 := by rw [Finset.card_erase_of_mem hv, hp2]
  have hne : (p.erase v).Nonempty := Finset.card_pos.mp (by omega)
  have hw_mem : otherPairVertex v p ∈ p.erase v := by
    simp only [otherPairVertex, hne, ↓reduceDIte]; exact hne.choose_spec
  rcases Finset.mem_erase.mp hw_mem with ⟨hw_ne, hwp⟩
  refine ⟨(Finset.eq_of_subset_of_card_le ?_ ?_).symm, hw_ne⟩
  · exact Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hwp⟩
  · rw [hp2, Finset.card_pair hw_ne.symm]

private lemma card_filter_isEssentialAt_le_one {U V : Type*} [DecidableEq U] [Fintype U]
    [DecidableEq V] [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) (m : ℕ) : by
      classical
      exact #((Finset.univ : Finset (Finset V)).filter fun p ↦ IsEssentialAt G hk H m p) ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rcases isEssentialAt_iff.mp (Finset.mem_filter.mp hp₁).2 with ⟨_, rfl⟩
  rcases isEssentialAt_iff.mp (Finset.mem_filter.mp hp₂).2 with ⟨_, rfl⟩; rfl

private lemma isGoodVertex_of_card_essentialPairsLeAt {U V : Type*} [DecidableEq U] [Fintype U]
    [DecidableEq V] [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k c m : ℕ}
    (hk : 2 ≤ k) {H : UniformHypergraph k V} {v : V}
    (hc : c ≤ #(essentialPairsLeAt G hk H m v)) :
    IsGoodVertex G k hk c (bootstrapProcess (kExtension G k hk) H m) v := by
  rw [isGoodVertex_iff]
  let H_m := bootstrapProcess (kExtension G k hk) H m
  have hp_prop : ∀ p ∈ essentialPairsLeAt G hk H m v,
      p = {v, otherPairVertex v p} ∧ {v, otherPairVertex v p} ∈ centerEdges G k hk H_m := by
    intro p hp; rw [mem_essentialPairsLeAt_iff, mem_essentialPairsLe_iff] at hp
    rcases hp with ⟨⟨i, _, him, hi, rfl⟩, hv⟩
    obtain ⟨heq, _⟩ := eq_pair_otherPairVertex hv (essentialPair_card_eq_two G hk H i hi)
    exact ⟨heq, heq ▸ centerEdges_mono (bootstrapProcess_edges_mono (kExtension G k hk) H him)
      (essentialPair_mem_centerEdges G hk H i hi)⟩
  exact hc.trans (Finset.card_le_card_of_injOn (otherPairVertex v)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp_prop p hp).2⟩)
    fun p₁ hp₁ p₂ hp₂ heq ↦ by rw [(hp_prop p₁ hp₁).1, (hp_prop p₂ hp₂).1, heq])

/-- **Lemma 3.6**: Every vertex `v ∈ V` is contained in at most `c ^ 3` essential pairs. -/
theorem lem_essential_bounded {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k V) {c : ℕ}
    (hc2 : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + (k - 3) < c)
    (hn : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + c + c * (k - 3) ≤
      Fintype.card V) :
    ∀ v : V, #(essentialPairsAt G (Nat.le_of_succ_le hk) H v) ≤ c ^ 3 := by
  classical
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  by_cases hG_ne : G.edgeFinset.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hG_ne
    intro v
    have hempty : essentialPairsAt G hk2 H v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_essentialPairsAt_iff, mem_essentialPairs_iff] at hp
      rcases hp.1 with ⟨m, hm, _⟩
      have hm1 : 1 ≤ m := (isRealStep_iff.mp hm).1
      have hm0 := realStep_le_runningTime hm
      rw [runningTime_eq_zero_of_edgeFinset_empty hk2 hG_ne H] at hm0
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  have hc4 : 4 ≤ c := by
    obtain ⟨e₀, he₀⟩ := hG_ne; obtain ⟨a, b, hab, _⟩ := edge_eq_pair ⟨e₀, he₀⟩
    have hU2 : 2 ≤ Fintype.card U := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    have hch : 1 ≤ (Fintype.card U).choose 2 :=
      (Finset.card_pos.mpr ⟨e₀, he₀⟩).trans_le (card_edgeFinset_le_choose_two G)
    have hmul : 1 ≤ (Fintype.card U).choose 2 * (k - 2) :=
      Nat.succ_le_of_lt (Nat.mul_pos hch (by omega))
    omega
  have hc_cube : c ≤ c ^ 3 := by
    have hsq : c ≤ c * c := Nat.le_mul_self c
    exact hsq.trans (by rw [pow_succ', sq]; exact Nat.mul_le_mul_left c hsq)
  intro v
  let f : ℕ → ℕ := fun m ↦ #(essentialPairsLeAt G hk2 H m v)
  have hf_le : ∀ m, f (m + 1) ≤ f m + 1 := fun m ↦ by
    let E_last : Finset (Finset V) := Finset.univ.filter fun p ↦ IsEssentialAt G hk2 H (m + 1) p
    have hsub : essentialPairsLeAt G hk2 H (m + 1) v ⊆ essentialPairsLeAt G hk2 H m v ∪ E_last :=
      fun p hp ↦ by
        rw [mem_essentialPairsLeAt_iff, mem_essentialPairsLe_iff] at hp
        rcases hp with ⟨⟨i, hi1, him, hess⟩, hv⟩
        rcases Nat.lt_or_eq_of_le him with hlt | rfl
        · exact Finset.mem_union_left _ (mem_essentialPairsLeAt_iff.mpr
            ⟨mem_essentialPairsLe_iff.mpr ⟨i, hi1, by omega, hess⟩, hv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hess⟩)
    have hE : #E_last ≤ 1 := card_filter_isEssentialAt_le_one G hk2 H (m + 1)
    dsimp only [f]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  by_cases hlt : #(essentialPairsAt G hk2 H v) < c
  · exact (le_of_lt hlt).trans hc_cube
  · have hex_m : ∃ m, c ≤ f m :=
      ⟨runningTime (kExtension G k hk2) H, by change c ≤ #(essentialPairsAt G hk2 H v); omega⟩
    let m := Nat.find hex_m; have hm_spec : c ≤ f m := Nat.find_spec hex_m
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      have hf0 : f 0 = 0 := by
        dsimp only [f]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p hp; rw [mem_essentialPairsLeAt_iff, mem_essentialPairsLe_iff] at hp
        rcases hp with ⟨⟨i, hi1, hi0, _⟩, _⟩; omega
      rw [hm0, hf0] at hm_spec; omega
    have hm_prev : f (m - 1) < c := Nat.lt_of_not_ge (Nat.find_min hex_m (by omega))
    have hm_eq : f m = c := by
      have h1 := hf_le (m - 1); rw [show m - 1 + 1 = m by omega] at h1; omega
    obtain ⟨T, hT_card, hT_disj, hT_prop⟩ := obs_manyCenterEdges_good hk H hc2 hn
      (isGoodVertex_of_card_essentialPairsLeAt hk2 hm_spec)
    let H_m1 := bootstrapProcess (kExtension G k hk2) H (m + 1)
    let L : Finset V := Finset.univ.filter fun x ↦ ∀ u ∈ T, x ∈ hyperLink H_m1 (insert v u)
    have hL_comp : #(Finset.univ \ L) ≤ c ^ 2 := by
      have hsub : Finset.univ \ L ⊆
          T.biUnion fun u ↦ Finset.univ \ hyperLink H_m1 (insert v u) := fun x hx ↦ by
        have hnot : ¬ ∀ u ∈ T, x ∈ hyperLink H_m1 (insert v u) := fun h ↦
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        push Not at hnot; rcases hnot with ⟨u, huT, hxu⟩
        exact Finset.mem_biUnion.mpr ⟨u, huT, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxu⟩⟩
      have hcV : c ≤ Fintype.card V := by omega
      calc #(Finset.univ \ L)
          ≤ #(T.biUnion fun u ↦ Finset.univ \ hyperLink H_m1 (insert v u)) :=
            Finset.card_le_card hsub
        _ ≤ ∑ u ∈ T, #(Finset.univ \ hyperLink H_m1 (insert v u)) := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ T, c := Finset.sum_le_sum fun u hu ↦ by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
            have hlink : Fintype.card V - c ≤ #(hyperLink H_m1 (insert v u)) := (hT_prop u hu).2.2
            omega
        _ = c ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hT_card, sq]
    have hno_later : ∀ x ∈ L, ∀ m', m + 1 < m' → ¬ IsEssentialAt G hk2 H m' {v, x} := by
      intro x hxL m' hm' ⟨hm'_real, hm'_pair⟩
      have hdeg_m1 : c ≤ pairMatchDegree H_m1 {v, x} := by
        have hcard := pairMatchDegree_ge_of_subset hk (Set.injOn_id (T : Set (Finset V)))
          (fun u hu ↦ by
            have hu_prop := hT_prop u hu
            have hlink := mem_hyperLink_iff.mp ((Finset.mem_filter.mp hxL).2 u hu)
            have hdisj : Disjoint u {v, x} := Finset.disjoint_right.mpr fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hzx
              · exact hu_prop.2.1
              · rw [Finset.mem_singleton.mp hzx]
                exact fun h ↦ hlink.1 (Finset.mem_insert_of_mem h)
            have hunion : u ∪ {v, x} = insert x (insert v u) := by
              ext z; simp [Finset.mem_insert]; tauto
            exact ⟨hu_prop.1, hdisj, hunion ▸ hlink.2⟩) hT_disj
        rwa [hT_card] at hcard
      have hdeg_prev := hdeg_m1.trans (pairMatchDegree_mono
        (bootstrapProcess_edges_mono _ H (by omega : m + 1 ≤ m' - 1)) {v, x})
      exact contradiction_of_lt_pairMatchDegree hk hm'_real (by rw [hm'_pair]; omega)
    let E₀ := essentialPairsLeAt G hk2 H m v
    let E₁ : Finset (Finset V) := Finset.univ.filter fun p ↦ IsEssentialAt G hk2 H (m + 1) p
    let E₂ := (Finset.univ \ L).image fun x ↦ ({v, x} : Finset V)
    have hcover : essentialPairsAt G hk2 H v ⊆ E₀ ∪ E₁ ∪ E₂ := fun p hp ↦ by
      rw [mem_essentialPairsAt_iff, mem_essentialPairs_iff] at hp
      rcases hp with ⟨⟨m', hm', hm'_eq⟩, hv⟩
      have hm'1 : 1 ≤ m' := (isRealStep_iff.mp hm').1
      rcases lt_trichotomy m' (m + 1) with hlt' | rfl | hgt'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_essentialPairsLeAt_iff.mpr
          ⟨mem_essentialPairsLe_iff.mpr ⟨m', hm'1, by omega, hm', hm'_eq⟩, hv⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', hm'_eq⟩))
      · obtain ⟨heq, _⟩ := eq_pair_otherPairVertex hv
          (hm'_eq ▸ essentialPair_card_eq_two G hk2 H m' hm')
        have hx_not_L : otherPairVertex v p ∉ L := fun hxL ↦
          hno_later (otherPairVertex v p) hxL m' hgt' ⟨hm', hm'_eq.trans heq⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨otherPairVertex v p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not_L⟩, heq.symm⟩)
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (E₀ ∪ E₁) E₂; have h3 := Finset.card_union_le E₀ E₁
    have hE₁ : #E₁ ≤ 1 := card_filter_isEssentialAt_le_one G hk2 H (m + 1)
    have hE₂ : #E₂ ≤ c ^ 2 := Finset.card_image_le.trans hL_comp
    have hE₀ : #E₀ = c := hm_eq
    have hsq : c + 1 ≤ c ^ 2 := by
      rw [sq]; exact (by omega : c + 1 ≤ 2 * c).trans (Nat.mul_le_mul_right c (by omega))
    calc #(essentialPairsAt G hk2 H v) ≤ 2 * c ^ 2 := by omega
      _ ≤ c * c ^ 2 := Nat.mul_le_mul_right (c ^ 2) (by omega)
      _ = c ^ 3 := (pow_succ' c 2).symm

end EssentialBounded

/-! ### Lemma 3.7: Matching of essential pairs playing the same role -/

section MatchingEssential

/-- **Lemma 3.7**: If `Γ < runningTime`, there exist a `Γ₁`-subset `J ⊆ [1, Γ]` of real steps and
an edge `u₀ v₀` of `G` such that every `i ∈ J` has `e_i = {φ_{F_i}(u₀), φ_{F_i}(v₀)}` and
`e_i` is disjoint from `V(F_j)` for all `j ∈ J` with `j ≠ i`. -/
theorem lem_matchingEssential {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k V) {c Γ₁ Γ : ℕ}
    (hc2 : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + (k - 3) < c)
    (hΓ₁ : 1 ≤ Γ₁)
    (hΓ : 6 * (max 1 (Γ₁ * (Fintype.card U).choose 2) *
      (2 * ((Fintype.card U + (Fintype.card U).choose 2 * (k - 2)) * c ^ 3) + 1) + 1) + 2 < Γ)
    (hn_third : 2 * (Fintype.card U + (Fintype.card U).choose 2 * (k - 2)) +
      (Fintype.card U).choose 2 * (k - 2) ≤ Fintype.card V)
    (hn_twice : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) +
      (Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + 1) * (k - 2) ≤ Fintype.card V)
    (hn_ess : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + c + c * (k - 3) ≤
      Fintype.card V)
    (hrun : Γ < runningTime (kExtension G k (Nat.le_of_succ_le hk)) H) :
    ∃ (J : Finset ℕ) (u₀ v₀ : U),
      J ⊆ Finset.Icc 1 Γ ∧ #J = Γ₁ ∧ G.Adj u₀ v₀ ∧
      (∀ i ∈ J, ∃ hi : IsRealStep G (Nat.le_of_succ_le hk) H i,
        essentialPair G (Nat.le_of_succ_le hk) H i hi =
          {(essentialCopy G (Nat.le_of_succ_le hk) H i hi).centerVertex u₀,
           (essentialCopy G (Nat.le_of_succ_le hk) H i hi).centerVertex v₀}) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        ∀ (hi : IsRealStep G (Nat.le_of_succ_le hk) H i)
          (hj : IsRealStep G (Nat.le_of_succ_le hk) H j),
          Disjoint (essentialPair G (Nat.le_of_succ_le hk) H i hi)
            (essentialCopy G (Nat.le_of_succ_le hk) H j hj).sub.verts) := by
  classical
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  have hG_ne : G.edgeFinset.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := runningTime_eq_zero_of_edgeFinset_empty hk2 h H
    omega
  let D : ℕ := (Fintype.card U + (Fintype.card U).choose 2 * (k - 2)) * c ^ 3
  let r : ℕ := max 1 (Γ₁ * (Fintype.card U).choose 2)
  let K : ℕ := r * (2 * D + 1) + 1
  have hr1 : 1 ≤ r := le_max_of_le_right
    (Nat.mul_pos hΓ₁ ((Finset.card_pos.mpr hG_ne).trans_le (card_edgeFinset_le_choose_two G)))
  have hΓ_lt : 6 * K + 2 < Γ := hΓ
  let R : Finset ℕ := (Finset.Icc 1 Γ).filter fun i ↦ IsRealStep G hk2 H i
  have hex_real : ∀ t : Fin (2 * K + 1), ∃ i ∈ R, 3 * t.1 + 1 ≤ i ∧ i ≤ 3 * t.1 + 3 := fun t ↦ by
    have ht_lt : t.1 < 2 * K + 1 := t.2
    have hthird := obs_oneThirdRealStep hk2 H (by omega : 3 ≤ 3 * t.1 + 3)
      (by omega : 3 * t.1 + 3 ≤ runningTime (kExtension G k hk2) H) hn_third
    have hmk : ∀ i, 3 * t.1 + 1 ≤ i → i ≤ 3 * t.1 + 3 →
        (centerEdges G k hk2 (bootstrapProcess (kExtension G k hk2) H i) \
          centerEdges G k hk2 (bootstrapProcess (kExtension G k hk2) H (i - 1))).Nonempty →
        ∃ j ∈ R, 3 * t.1 + 1 ≤ j ∧ j ≤ 3 * t.1 + 3 := fun i hi1 hi3 hne ↦
      ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, isRealStep_iff.mpr ⟨by omega, hne⟩⟩, hi1, hi3⟩
    rcases hthird with h2 | h1 | h0
    · refine hmk (3 * t.1 + 1) (by omega) (by omega) ?_
      rwa [show 3 * t.1 + 3 - 2 = 3 * t.1 + 1 by omega,
        show 3 * t.1 + 3 - 3 = 3 * t.1 + 1 - 1 by omega] at h2
    · refine hmk (3 * t.1 + 2) (by omega) (by omega) ?_
      rwa [show 3 * t.1 + 3 - 1 = 3 * t.1 + 2 by omega,
        show 3 * t.1 + 3 - 2 = 3 * t.1 + 2 - 1 by omega] at h1
    · exact hmk (3 * t.1 + 3) (by omega) (by omega) h0
  let g : Fin (2 * K + 1) → ℕ := fun t ↦ (hex_real t).choose
  have hg_inj : Function.Injective g := fun t₁ t₂ heq ↦ by
    have h1 : 3 * t₁.1 + 1 ≤ g t₁ ∧ g t₁ ≤ 3 * t₁.1 + 3 := (hex_real t₁).choose_spec.2
    have h2 : 3 * t₂.1 + 1 ≤ g t₂ ∧ g t₂ ≤ 3 * t₂.1 + 3 := (hex_real t₂).choose_spec.2
    exact Fin.ext (by omega)
  have hR_card : 2 * K + 1 ≤ #R := by
    have hsub : (Finset.univ : Finset (Fin (2 * K + 1))).image g ⊆ R := fun _ hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩; exact (hex_real t).choose_spec.1
    simpa [Finset.card_image_of_injective _ hg_inj] using Finset.card_le_card hsub
  let P : Finset (Finset V) :=
    (Finset.univ.powersetCard 2).filter fun p ↦ ∃ i ∈ R, IsEssentialAt G hk2 H i p
  have hP_pick : ∀ p ∈ P, ∃ i ∈ R, IsEssentialAt G hk2 H i p := fun _ hp ↦
    (Finset.mem_filter.mp hp).2
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  let pick : Finset V → ℕ := fun p ↦ if hp : p ∈ P then (hP_pick p hp).choose else hR_ne.choose
  have hpick_spec : ∀ p (hp : p ∈ P), pick p ∈ R ∧ IsEssentialAt G hk2 H (pick p) p :=
    fun p hp ↦ by simp only [pick, hp, ↓reduceDIte]; exact (hP_pick p hp).choose_spec
  let J_tilde : Finset ℕ := P.image pick
  have hpick_inj : Set.InjOn pick P := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rcases (hpick_spec p₁ hp₁).2 with ⟨h1, hp₁_eq⟩
    rcases (hpick_spec p₂ hp₂).2 with ⟨h2, hp₂_eq⟩
    exact hp₁_eq.symm.trans ((essentialPair_congr G hk2 H h1 h2 heq).trans hp₂_eq)
  have hJ_tilde_sub : J_tilde ⊆ R := fun _ hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨p, hpP, rfl⟩; exact (hpick_spec p hpP).1
  have hR_le_P : #R ≤ 2 * #P := by
    let cov := P.biUnion fun p ↦
      (Finset.Icc 1 (runningTime (kExtension G k hk2) H)).filter
        fun m ↦ IsEssentialAt G hk2 H m p
    have hcov : R ⊆ cov := fun i hiR ↦ by
      have hi_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hiR).1
      have hi_real : IsRealStep G hk2 H i := (Finset.mem_filter.mp hiR).2
      have hpP : essentialPair G hk2 H i hi_real ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          essentialPair_card_eq_two G hk2 H i hi_real⟩, i, hiR, hi_real, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨_, hpP, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi_Icc.1, by omega⟩, hi_real, rfl⟩⟩
    calc #R ≤ #cov := Finset.card_le_card hcov
      _ ≤ ∑ p ∈ P, #((Finset.Icc 1 (runningTime (kExtension G k hk2) H)).filter
          fun m ↦ IsEssentialAt G hk2 H m p) := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum fun p _ ↦ obs_atMostTwiceEssential hk H hn_twice p
      _ = 2 * #P := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hJ_tilde_gt : r * (2 * D + 1) < Fintype.card ↥J_tilde := by
    rw [Fintype.card_coe, Finset.card_image_of_injOn hpick_inj]; omega
  have hreal_tilde : ∀ {i}, i ∈ J_tilde → IsRealStep G hk2 H i := fun hi ↦
    (Finset.mem_filter.mp (hJ_tilde_sub hi)).2
  have hpair_inj : ∀ a b : ↥J_tilde, essentialPair G hk2 H a.1 (hreal_tilde a.2) =
      essentialPair G hk2 H b.1 (hreal_tilde b.2) → a = b := fun a b heq ↦ by
    rcases Finset.mem_image.mp a.2 with ⟨pa, hpa, hpa_eq⟩
    rcases Finset.mem_image.mp b.2 with ⟨pb, hpb, hpb_eq⟩
    rcases (hpick_spec pa hpa).2 with ⟨hra, hpa_pair⟩
    rcases (hpick_spec pb hpb).2 with ⟨hrb, hpb_pair⟩
    have ha := (essentialPair_congr G hk2 H (hreal_tilde a.2) hra hpa_eq.symm).trans hpa_pair
    have hb := (essentialPair_congr G hk2 H (hreal_tilde b.2) hrb hpb_eq.symm).trans hpb_pair
    exact Subtype.ext (hpa_eq.symm.trans ((congrArg pick (ha.symm.trans (heq.trans hb))).trans
      hpb_eq))
  let A : SimpleGraph ↥J_tilde :=
    { Adj := fun a b ↦ a ≠ b ∧
        Disjoint (essentialPair G hk2 H a.1 (hreal_tilde a.2))
          (essentialCopy G hk2 H b.1 (hreal_tilde b.2)).sub.verts ∧
        Disjoint (essentialPair G hk2 H b.1 (hreal_tilde b.2))
          (essentialCopy G hk2 H a.1 (hreal_tilde a.2)).sub.verts
      symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let Bad : Finset (↥J_tilde × ↥J_tilde) := Finset.univ.filter fun z ↦ z.1 ≠ z.2 ∧
    ¬ Disjoint (essentialPair G hk2 H z.1.1 (hreal_tilde z.1.2))
      (essentialCopy G hk2 H z.2.1 (hreal_tilde z.2.2)).sub.verts
  have hBad_card : #Bad ≤ Fintype.card ↥J_tilde * D := by
    let B_of : ↥J_tilde → Finset (↥J_tilde × ↥J_tilde) := fun b ↦
      Finset.univ.filter fun z ↦ z.2 = b ∧ (z.1, b) ∈ Bad
    have hBad_cover : Bad ⊆ (Finset.univ : Finset ↥J_tilde).biUnion B_of := fun z hz ↦
      Finset.mem_biUnion.mpr
        ⟨z.2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hz⟩⟩
    calc #Bad ≤ #((Finset.univ : Finset ↥J_tilde).biUnion B_of) := Finset.card_le_card hBad_cover
      _ ≤ ∑ b : ↥J_tilde, #(B_of b) := Finset.card_biUnion_le
      _ ≤ ∑ _b : ↥J_tilde, D := Finset.sum_le_sum fun b _ ↦ by
          let Fb := essentialCopy G hk2 H b.1 (hreal_tilde b.2)
          let pairsB := Fb.sub.verts.biUnion fun v ↦ essentialPairsAt G hk2 H v
          let mapP : ↥J_tilde × ↥J_tilde → Finset V :=
            fun z ↦ essentialPair G hk2 H z.1.1 (hreal_tilde z.1.2)
          have hto : ∀ z ∈ B_of b, mapP z ∈ pairsB := fun z hz ↦ by
            rcases Finset.mem_filter.mp hz with ⟨_, _, hzBad⟩
            obtain ⟨v, hv⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hzBad).2.2
            exact Finset.mem_biUnion.mpr ⟨v, hv.2, mem_essentialPairsAt_iff.mpr
              ⟨mem_essentialPairs_iff.mpr ⟨z.1.1, hreal_tilde z.1.2, rfl⟩, hv.1⟩⟩
          have hinj_m : Set.InjOn mapP (B_of b) := fun z₁ hz₁ z₂ hz₂ heq ↦ Prod.ext
            (hpair_inj z₁.1 z₂.1 heq)
            ((Finset.mem_filter.mp hz₁).2.1.trans (Finset.mem_filter.mp hz₂).2.1.symm)
          calc #(B_of b) ≤ #pairsB := Finset.card_le_card_of_injOn mapP hto hinj_m
            _ ≤ ∑ v ∈ Fb.sub.verts, #(essentialPairsAt G hk2 H v) := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ Fb.sub.verts, c ^ 3 :=
                Finset.sum_le_sum fun v _ ↦ lem_essential_bounded hk H hc2 hn_ess v
            _ = #Fb.sub.verts * c ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ D := Nat.mul_le_mul_right _ Fb.card_sub_verts_le
      _ = Fintype.card ↥J_tilde * D := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hA_edges : (Fintype.card ↥J_tilde).choose 2 ≤
      #A.edgeFinset + Fintype.card ↥J_tilde * D := by
    let K_top := (⊤ : SimpleGraph ↥J_tilde)
    have hsub_miss : K_top.edgeFinset \ A.edgeFinset ⊆ Bad.image fun z ↦ s(z.1, z.2) :=
      fun e he ↦ by
        rcases Finset.mem_sdiff.mp he with ⟨heK, heA⟩
        induction e using Sym2.ind with | _ a b
        have hab : a ≠ b := K_top.not_isDiag_of_mem_edgeSet (K_top.mem_edgeFinset.mp heK)
        have hnot : ¬ A.Adj a b := fun hadj ↦ heA (A.mem_edgeFinset.mpr hadj)
        by_cases h1 : Disjoint (essentialPair G hk2 H a.1 (hreal_tilde a.2))
            (essentialCopy G hk2 H b.1 (hreal_tilde b.2)).sub.verts
        · have h2 : ¬ Disjoint (essentialPair G hk2 H b.1 (hreal_tilde b.2))
              (essentialCopy G hk2 H a.1 (hreal_tilde a.2)).sub.verts := fun h2 ↦
            hnot ⟨hab, h1, h2⟩
          exact Finset.mem_image.mpr
            ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm, h2⟩, Sym2.eq_swap⟩
        · exact Finset.mem_image.mpr
            ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, h1⟩, rfl⟩
    have hmiss_le : #(K_top.edgeFinset \ A.edgeFinset) ≤ Fintype.card ↥J_tilde * D :=
      (Finset.card_le_card hsub_miss).trans (Finset.card_image_le.trans hBad_card)
    have hsub_top : A.edgeFinset ⊆ K_top.edgeFinset := fun e he ↦ by
      induction e using Sym2.ind with | _ a b
      exact K_top.mem_edgeFinset.mpr (A.not_isDiag_of_mem_edgeSet (A.mem_edgeFinset.mp he))
    have hcard_sdiff := Finset.card_sdiff_of_subset hsub_top
    have hK_card : #K_top.edgeFinset = (Fintype.card ↥J_tilde).choose 2 :=
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two
    omega
  obtain ⟨S, hS_card, hS_clique⟩ :=
    exists_finset_isClique_of_edgeFinset_gt A hr1 hJ_tilde_gt hA_edges
  let J_hat : Finset ℕ := S.image Subtype.val
  have hJ_hat_card : #J_hat = r + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hS_card]
  have hJ_hat_sub : J_hat ⊆ J_tilde := fun _ hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩; exact a.2
  have hex_role : ∀ i (hi : i ∈ J_hat), ∃ e : ↥G.edgeFinset,
      e.1.toFinset.map ⟨(essentialCopy G hk2 H i (hreal_tilde (hJ_hat_sub hi))).centerVertex,
        (essentialCopy G hk2 H i (hreal_tilde (hJ_hat_sub hi))).centerVertex_injective⟩ =
      essentialPair G hk2 H i (hreal_tilde (hJ_hat_sub hi)) := fun i hi ↦
    (essentialCopy G hk2 H i (hreal_tilde (hJ_hat_sub hi))).mem_centerGraph_edgeFinset_iff.mp
      (essentialPair_mem_centerGraph G hk2 H i (hreal_tilde (hJ_hat_sub hi)))
  obtain ⟨e_def, he_def⟩ := hG_ne
  let role : ℕ → ↥G.edgeFinset := fun i ↦
    if hi : i ∈ J_hat then (hex_role i hi).choose else ⟨e_def, he_def⟩
  have hrole_eq : ∀ i (hi : i ∈ J_hat),
      (role i).1.toFinset.map ⟨(essentialCopy G hk2 H i (hreal_tilde (hJ_hat_sub hi))).centerVertex,
        (essentialCopy G hk2 H i (hreal_tilde (hJ_hat_sub hi))).centerVertex_injective⟩ =
      essentialPair G hk2 H i (hreal_tilde (hJ_hat_sub hi)) := fun i hi ↦ by
    simp only [role, hi, ↓reduceDIte]; exact (hex_role i hi).choose_spec
  have hex_e0 : ∃ e₀ : ↥G.edgeFinset, Γ₁ ≤ #(J_hat.filter fun i ↦ role i = e₀) := by
    by_contra hno; push Not at hno
    have hsum_lt : #J_hat ≤ #G.edgeFinset * Γ₁ := by
      have hcov : J_hat ⊆ (Finset.univ : Finset ↥G.edgeFinset).biUnion
          fun e ↦ J_hat.filter (fun i ↦ role i = e) := fun i hi ↦
        Finset.mem_biUnion.mpr ⟨role i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
      calc #J_hat ≤ #((Finset.univ : Finset ↥G.edgeFinset).biUnion
            fun e ↦ J_hat.filter (fun i ↦ role i = e)) := Finset.card_le_card hcov
        _ ≤ ∑ e : ↥G.edgeFinset, #(J_hat.filter fun i ↦ role i = e) := Finset.card_biUnion_le
        _ ≤ ∑ _e : ↥G.edgeFinset, Γ₁ := Finset.sum_le_sum fun e _ ↦ Nat.le_of_lt (hno e)
        _ = #G.edgeFinset * Γ₁ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    have hG_le : #G.edgeFinset * Γ₁ ≤ Γ₁ * (Fintype.card U).choose 2 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Γ₁ (card_edgeFinset_le_choose_two G)
    have hr_le : Γ₁ * (Fintype.card U).choose 2 ≤ r := le_max_right _ _
    omega
  obtain ⟨e₀, he₀_card⟩ := hex_e0
  obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq he₀_card
  obtain ⟨u₀, v₀, _, he₀_pair⟩ := edge_eq_pair e₀
  refine ⟨J, u₀, v₀, fun i hi ↦ ?_, hJ_card, G.mem_edgeFinset.mp (he₀_pair ▸ e₀.2), ?_, ?_⟩
  · exact (Finset.mem_filter.mp (hJ_tilde_sub
      (hJ_hat_sub (Finset.mem_filter.mp (hJ_sub hi)).1))).1
  · intro i hi
    rcases Finset.mem_filter.mp (hJ_sub hi) with ⟨hi_hat, hi_role⟩
    refine ⟨hreal_tilde (hJ_hat_sub hi_hat), ?_⟩
    rw [← hrole_eq i hi_hat, hi_role, he₀_pair]
    ext z; simp [Sym2.mem_toFinset, eq_comm]
  · intro i hi j hj hij _ _
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (hJ_sub hi)).1 with ⟨a, haS, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (hJ_sub hj)).1 with ⟨b, hbS, rfl⟩
    exact (hS_clique haS hbS (fun h ↦ hij (congrArg Subtype.val h))).2.1

end MatchingEssential

end Papers.arxiv_2604_04607
