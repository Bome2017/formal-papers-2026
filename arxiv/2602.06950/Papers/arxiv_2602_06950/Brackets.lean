module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, "Metric Dimensions of March
   Madness Brackets", arXiv:2602.06950, https://arxiv.org/abs/2602.06950. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06950.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Brackets, Scoring Systems, Bracket Metric Space, and Figure 1

Formalization of Definition 3 (`Bracket`), Lemma 3.4 (`bracket facts`), Lemma 3.5
(`bracket modification`), the choice bijection and bracket count formula, Definition 4
(`ScoringSystem`, `score`, `IsResolvingSet`, `metricDim`, `resolvingNumber`), the bracket metric
space remark, and the 4-player standard tournament example of Figure 1 from Sam Spiro,
*Metric Dimensions of March Madness Brackets* (`arXiv:2602.06950`).

## Main declarations

- **Brackets (Definition 3, Lemmas 3.4 & 3.5)**: `Bracket`, `modifyBracket`,
  `IsSingleEliminationTournament.bracket_apply_mem_reachingPlayers`,
  `IsSingleEliminationTournament.bracket_apply_eq_of_reachingPlayers_subset`,
  `IsSingleEliminationTournament.bracketEquivChoice`,
  `IsSingleEliminationTournament.card_bracket_eq_prod_inDegree`
- **Scoring systems, metric dimension, and resolving number (Definition 4 & Metric Remark)**:
  `ScoringSystem`, `score`, `DistinguishesBrackets`, `ResolvesBracket`, `IsResolvingSet`,
  `metricDim`, `resolvingNumber`, `bracketDist`, `ScoringSystem.bracketMetricSpace`,
  `metricDim_le_resolvingNumber`
- **Figure 1**: `figureTournament`,
  `isSingleEliminationTournament_figureTournament`, `figureBracket₁`, `figureBracket₂`,
  `score_figureBracket₁_figureBracket₂`, `isResolvingSet_figureBrackets`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Figure 1 (`\label{figure}`, `lines 161–198`),
  Def. 3 (`lines 215–221`), Def. 4 & Metric remark (`lines 223–232`),
  Resolving number definition (`line 272`), Lemma 3.4,
  Lemma 3.5.

## Formalization Notes

None.
-/

@[expose] public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

/-! ## Section 1: Brackets, Modification, and Choice Bijection -/

section Brackets
variable {V : Type*}

/-- **Definition 3**: A *bracket* of a digraph `D` is a map `B : V → V` into the player set `P(D)`
assigning to each source itself, and to each non-source vertex `u` the value `B v` for some
in-neighbor `v` of `u`. -/
@[ext]
structure Bracket (D : Digraph V) where
  /-- Assignment of the winning player at each vertex. -/
  toFun : V → V
  /-- Every vertex is assigned a player (source vertex) of `D`. -/
  isSource_apply' : ∀ v : V, D.IsSource (toFun v)
  /-- Every source vertex wins at itself. -/
  map_source' : ∀ v : V, D.IsSource v → toFun v = v
  /-- Every non-source vertex propagates the winner of one of its in-neighbors. -/
  exists_adj_apply_eq' : ∀ u : V, ¬ D.IsSource u → ∃ v : V, D.Adj v u ∧ toFun u = toFun v

instance (D : Digraph V) : CoeFun (Bracket D) (fun _ ↦ V → V) := ⟨Bracket.toFun⟩

@[simp] theorem Bracket.isSource_apply {D : Digraph V} (B : Bracket D) (v : V) :
    D.IsSource (B v) := B.isSource_apply' v

theorem Bracket.apply_mem_players [Fintype V] {D : Digraph V} (B : Bracket D) (v : V) :
    B v ∈ players D := mem_players_iff.mpr (B.isSource_apply v)

@[simp] theorem Bracket.map_source {D : Digraph V} (B : Bracket D) {v : V} (hv : D.IsSource v) :
    B v = v := B.map_source' v hv

theorem Bracket.exists_adj_apply_eq {D : Digraph V} (B : Bracket D) {u : V}
    (hu : ¬ D.IsSource u) : ∃ v : V, D.Adj v u ∧ B u = B v := B.exists_adj_apply_eq' u hu

noncomputable instance Bracket.instFintype [Fintype V] (D : Digraph V) :
    Fintype (Bracket D) := by
  classical
  exact Fintype.ofInjective Bracket.toFun fun _ _ h ↦ Bracket.ext h

/-- Transport a bracket along a digraph isomorphism `φ : D.Iso E`. -/
def Bracket.mapIso {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (B : Bracket D) : Bracket E where
  toFun w := φ (B (φ.symm w))
  isSource_apply' w := (Digraph.Iso.isSource_iff φ).mpr (B.isSource_apply _)
  map_source' w hw := by
    rw [B.map_source ((Digraph.Iso.isSource_iff φ.symm).mpr (by simpa using hw)),
      φ.apply_symm_apply]
  exists_adj_apply_eq' w hw := by
    have hns : ¬ D.IsSource (φ.symm w) :=
      fun h ↦ hw (by simpa using (Digraph.Iso.isSource_iff φ).mpr h)
    obtain ⟨v, hvu, heq⟩ := B.exists_adj_apply_eq hns
    exact ⟨φ v, (φ.symm.map_rel_iff).mp (by simpa using hvu), by simp [heq]⟩

@[simp] theorem Bracket.mapIso_apply {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (B : Bracket D) (w : W) : B.mapIso φ w = φ (B (φ.symm w)) := rfl

/-- Canonical equivalence between `Bracket D` and `Bracket E` induced by `φ : D.Iso E`. -/
def Bracket.equivOfIso {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    Bracket D ≃ Bracket E where
  toFun := Bracket.mapIso φ
  invFun := Bracket.mapIso φ.symm
  left_inv B := by ext v; simp
  right_inv B := by ext w; simp

@[simp] theorem Bracket.equivOfIso_apply {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (B : Bracket D) : Bracket.equivOfIso φ B = B.mapIso φ := rfl

/-- **Lemma 3.5**: Given a bracket `B` and a player `a ∈ P(D)`,
modifying `B` so that `a` wins every vertex `u` with `a ∈ P(u)` yields a valid bracket `B_a`. -/
noncomputable def modifyBracket [Fintype V] (D : Digraph V) (B : Bracket D) (a : V)
    (ha : a ∈ players D) : Bracket D where
  toFun u := @ite _ (a ∈ reachingPlayers D u) (Classical.propDecidable _) a (B u)
  isSource_apply' u := by
    by_cases h : a ∈ reachingPlayers D u
    · simp [h, mem_players_iff.mp ha]
    · simp [h, B.isSource_apply u]
  map_source' v hv := by
    by_cases h : a ∈ reachingPlayers D v
    · simp only [h, ↓reduceIte]
      rw [reachingPlayers_of_isSource hv, Finset.mem_singleton] at h; exact h
    · simp [h, B.map_source hv]
  exists_adj_apply_eq' x hx := by
    classical
    by_cases h : a ∈ reachingPlayers D x
    · have hbi : a ∈ (inNeighbors D x).biUnion (reachingPlayers D) := by
        rw [← reachingPlayers_eq_biUnion_inNeighbors hx]; exact h
      obtain ⟨v, hvx, hav⟩ := Finset.mem_biUnion.mp hbi
      exact ⟨v, mem_inNeighbors_iff.mp hvx, by simp [h, hav]⟩
    · obtain ⟨v, hvx, heq⟩ := B.exists_adj_apply_eq hx
      have hnv : a ∉ reachingPlayers D v := fun hav ↦ h (reachingPlayers_mono_of_adj hvx hav)
      exact ⟨v, hvx, by simp [h, hnv, heq]⟩

@[simp] theorem modifyBracket_apply_of_mem [Fintype V] {D : Digraph V} {B : Bracket D} {a u : V}
    (ha : a ∈ players D) (hau : a ∈ reachingPlayers D u) : modifyBracket D B a ha u = a := by
  simp [modifyBracket, hau]

@[simp] theorem modifyBracket_apply_of_notMem [Fintype V] {D : Digraph V} {B : Bracket D}
    {a u : V} (ha : a ∈ players D) (hau : a ∉ reachingPlayers D u) :
    modifyBracket D B a ha u = B u := by simp [modifyBracket, hau]

namespace IsSingleEliminationTournament
variable [Fintype V] {S : Digraph V} (hS : IsSingleEliminationTournament S)

include hS in
/-- **Lemma 3.4(i)**: For every bracket `B` and every vertex `u`,
`B u ∈ P(u)`. -/
theorem bracket_apply_mem_reachingPlayers (B : Bracket S) (u : V) :
    B u ∈ reachingPlayers S u := by
  induction u using hS.wf_transGen.induction with
  | h x ih =>
    by_cases hx : S.IsSource x
    · rw [B.map_source hx, reachingPlayers_of_isSource hx]; exact Finset.mem_singleton_self x
    · obtain ⟨v, hvx, heq⟩ := B.exists_adj_apply_eq hx
      rw [heq]; exact reachingPlayers_mono_of_adj hvx (ih v (.single hvx))

include hS in
/-- **Lemma 3.4(ii)**: If `B u ∈ P(v)` and `P(v) ⊆ P(u)`, then
`B v = B u`. -/
theorem bracket_apply_eq_of_reachingPlayers_subset (B : Bracket S) {u v : V}
    (hBu : B u ∈ reachingPlayers S v) (hsub : reachingPlayers S v ⊆ reachingPlayers S u) :
    B v = B u := by
  have huv : ReflTransGen S.Adj v u := hS.reachingPlayers_subset_iff.mp hsub; clear hsub
  induction huv with
  | refl => rfl
  | @tail w y hvw hwy ih =>
    have hny : ¬ S.IsSource y := fun hy ↦ hy w hwy
    obtain ⟨z, hzy, heq⟩ := B.exists_adj_apply_eq hny
    by_cases hzw : z = w
    · subst hzw; rw [heq]; exact ih (by rw [← heq]; exact hBu)
    · exfalso; have hBz : B y ∈ reachingPlayers S z := by
        rw [heq]; exact hS.bracket_apply_mem_reachingPlayers B z
      exact Finset.disjoint_left.mp (hS.pairwiseDisjoint_reachingPlayers_inNeighbors y
        (mem_inNeighbors_iff.mpr hwy) (mem_inNeighbors_iff.mpr hzy) (Ne.symm hzw))
        (reachingPlayers_mono_of_reflTransGen hvw hBu) hBz

include hS in
/-- Unique in-neighbor propagation: in a single-elimination tournament, if `B v₁ = B v₂` for two
in-neighbors `v₁, v₂` of `u`, then `v₁ = v₂`. -/
theorem eq_of_adj_of_bracket_eq (B : Bracket S) {u v₁ v₂ : V}
    (h₁ : S.Adj v₁ u) (h₂ : S.Adj v₂ u) (heq : B v₁ = B v₂) : v₁ = v₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hS.pairwiseDisjoint_reachingPlayers_inNeighbors u
    (mem_inNeighbors_iff.mpr h₁) (mem_inNeighbors_iff.mpr h₂) hne)
    (hS.bracket_apply_mem_reachingPlayers B v₁)
    (heq ▸ hS.bracket_apply_mem_reachingPlayers B v₂)

/-- Auxiliary recursion for `bracketOfChoice`. -/
noncomputable def bracketOfChoiceFun
    (c : (u : matchVertices S) → { v : V // v ∈ inNeighbors S u.1 }) : V → V :=
  hS.wf_transGen.fix fun x rec ↦
    @dite _ (S.IsSource x) (Classical.propDecidable _) (fun _ ↦ x) fun hx ↦
      let u := c ⟨x, mem_matchVertices_iff.mpr hx⟩; rec u.1 (.single (mem_inNeighbors_iff.mp u.2))

theorem bracketOfChoiceFun_source
    (c : (u : matchVertices S) → { v : V // v ∈ inNeighbors S u.1 }) {v : V} (hv : S.IsSource v) :
    bracketOfChoiceFun hS c v = v := by
  unfold bracketOfChoiceFun; rw [hS.wf_transGen.fix_eq]; simp [hv]

theorem bracketOfChoiceFun_match
    (c : (u : matchVertices S) → { v : V // v ∈ inNeighbors S u.1 }) (u : matchVertices S) :
    bracketOfChoiceFun hS c u.1 = bracketOfChoiceFun hS c (c u).1 := by
  have hu : ¬ S.IsSource u.1 := mem_matchVertices_iff.mp u.2
  unfold bracketOfChoiceFun; rw [hS.wf_transGen.fix_eq]; simp [hu]

/-- The bracket induced by selecting an in-neighbor winner `c u` at every match vertex `u`. -/
noncomputable def bracketOfChoice
    (c : (u : matchVertices S) → { v : V // v ∈ inNeighbors S u.1 }) : Bracket S where
  toFun := bracketOfChoiceFun hS c
  isSource_apply' v := by
    induction v using hS.wf_transGen.induction with
    | h x ih =>
      by_cases hx : S.IsSource x
      · rwa [bracketOfChoiceFun_source hS c hx]
      · rw [bracketOfChoiceFun_match hS c ⟨x, mem_matchVertices_iff.mpr hx⟩]
        exact ih _ (.single (mem_inNeighbors_iff.mp (c ⟨x, mem_matchVertices_iff.mpr hx⟩).2))
  map_source' _ hv := bracketOfChoiceFun_source hS c hv
  exists_adj_apply_eq' x hx :=
    ⟨(c ⟨x, mem_matchVertices_iff.mpr hx⟩).1,
      mem_inNeighbors_iff.mp (c ⟨x, mem_matchVertices_iff.mpr hx⟩).2,
      bracketOfChoiceFun_match hS c ⟨x, mem_matchVertices_iff.mpr hx⟩⟩

include hS in
/-- Every single-elimination tournament has at least one bracket. -/
theorem nonempty_bracket : Nonempty (Bracket S) := by
  classical
  exact ⟨hS.bracketOfChoice fun u ↦
    let ne : (inNeighbors S u.1).Nonempty := mem_matchVertices_iff_inNeighbors_nonempty.mp u.2
    ⟨Classical.choose ne, Classical.choose_spec ne⟩⟩

/-- Canonical bijection between brackets of `S` and choice functions selecting an in-neighbor
winner at every match vertex `u ∈ matchVertices S`. -/
noncomputable def bracketEquivChoice :
    Bracket S ≃ ((u : matchVertices S) → { v : V // v ∈ inNeighbors S u.1 }) :=
  let toChoice : Bracket S → ((u : matchVertices S) → { v : V // v ∈ inNeighbors S u.1 }) :=
    fun B u ↦
      have hu : ¬ S.IsSource u.1 := mem_matchVertices_iff.mp u.2
      let ex := B.exists_adj_apply_eq hu
      ⟨Classical.choose ex, mem_inNeighbors_iff.mpr (Classical.choose_spec ex).1⟩
  { toFun := toChoice, invFun := hS.bracketOfChoice
    left_inv := fun B ↦ by
      ext x
      induction x using hS.wf_transGen.induction with
      | h x ih =>
        by_cases hx : S.IsSource x
        · rw [(hS.bracketOfChoice (toChoice B)).map_source hx, B.map_source hx]
        · obtain ⟨v, hvx, heq⟩ := B.exists_adj_apply_eq hx
          have hspec := Classical.choose_spec (B.exists_adj_apply_eq hx)
          have hch : (toChoice B ⟨x, mem_matchVertices_iff.mpr hx⟩).1 = v :=
            hS.eq_of_adj_of_bracket_eq B hspec.1 hvx (hspec.2.symm.trans heq)
          have hdef : (hS.bracketOfChoice (toChoice B)).toFun x =
              bracketOfChoiceFun hS (toChoice B) x := rfl
          rw [hdef, bracketOfChoiceFun_match hS (toChoice B) ⟨x, mem_matchVertices_iff.mpr hx⟩, hch]
          exact (ih v (.single hvx)).trans heq.symm
    right_inv := fun c ↦ by
      funext u; apply Subtype.ext
      have hu : ¬ S.IsSource u.1 := mem_matchVertices_iff.mp u.2
      have hspec := Classical.choose_spec ((hS.bracketOfChoice c).exists_adj_apply_eq hu)
      have hm : (hS.bracketOfChoice c) u.1 = (hS.bracketOfChoice c) (c u).1 :=
        bracketOfChoiceFun_match hS c u
      exact hS.eq_of_adj_of_bracket_eq (hS.bracketOfChoice c) hspec.1
        (mem_inNeighbors_iff.mp (c u).2) (hspec.2.symm.trans hm) }

include hS in
/-- The number of brackets of a single-elimination tournament `S` equals the product of the
indegrees of its match vertices. -/
theorem card_bracket_eq_prod_inDegree :
    Fintype.card (Bracket S) = ∏ u ∈ matchVertices S, S.inDegree u := by
  classical
  rw [Fintype.card_congr hS.bracketEquivChoice, Fintype.card_pi]
  simp only [Fintype.card_coe, card_inNeighbors]
  rw [Finset.prod_coe_sort (matchVertices S) (fun u ↦ S.inDegree u)]

include hS in
theorem card_bracket_pos : 0 < Fintype.card (Bracket S) := by
  let _ := hS.nonempty_bracket
  exact Fintype.card_pos

end IsSingleEliminationTournament
end Brackets

/-! ## Section 2: Scoring Systems, Metric Dimension, Resolving Number, and Bracket Metric -/

section ScoringAndMetric
variable {V : Type*} [Fintype V]

/-- **Definition 4**: A *scoring system* on a digraph `D` assigns a strictly positive real score
`σ(x) > 0` to each match vertex `x ∈ matchVertices D`. -/
@[ext]
structure ScoringSystem (D : Digraph V) where
  /-- Points awarded for correctly predicting a match vertex. -/
  toFun : matchVertices D → ℝ
  /-- Every match carries strictly positive weight. -/
  pos' : ∀ x : matchVertices D, 0 < toFun x

instance (D : Digraph V) : CoeFun (ScoringSystem D) (fun _ ↦ matchVertices D → ℝ) :=
  ⟨ScoringSystem.toFun⟩

@[simp] theorem ScoringSystem.pos {D : Digraph V} (σ : ScoringSystem D) (x : matchVertices D) :
    0 < σ x := σ.pos' x

/-- Constant scoring system assigning `c > 0` to every match vertex of `D`. -/
def ScoringSystem.const (D : Digraph V) {c : ℝ} (hc : 0 < c) : ScoringSystem D where
  toFun _ := c
  pos' _ := hc

@[simp] theorem ScoringSystem.const_apply (D : Digraph V) {c : ℝ} (hc : 0 < c)
    (x : matchVertices D) : ScoringSystem.const D hc x = c := rfl

/-- The identically-1 scoring system on `D`. -/
def ScoringSystem.ones (D : Digraph V) : ScoringSystem D := ScoringSystem.const D zero_lt_one

@[simp] theorem ScoringSystem.ones_apply (D : Digraph V) (x : matchVertices D) :
    ScoringSystem.ones D x = 1 := rfl

/-- Transport a scoring system along a digraph isomorphism `φ : D.Iso E`. -/
def ScoringSystem.mapIso {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (σ : ScoringSystem D) : ScoringSystem E where
  toFun y := σ ⟨φ.symm y.1, by simpa using (iso_mem_matchVertices_iff φ.symm).mpr y.2⟩
  pos' y := σ.pos _

/-- The `σ`-score `score_σ(B, B') = ∑_{x ∈ M(D), B x = B' x} σ(x)` between two brackets. -/
noncomputable def score {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) : ℝ :=
  @Finset.sum (matchVertices D) ℝ _
    (@Finset.filter (matchVertices D) (fun x ↦ B x.1 = B' x.1) (Classical.decPred _) Finset.univ) σ

lemma score_def {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) :
    score σ B B' =
      @Finset.sum (matchVertices D) ℝ _
        (@Finset.filter (matchVertices D) (fun x ↦ B x.1 = B' x.1)
          (Classical.decPred _) Finset.univ)
        σ := rfl

theorem score_comm {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) :
    score σ B B' = score σ B' B := by
  classical
  simp only [score_def]; congr 1; ext x; simp [eq_comm]

theorem score_nonneg {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) :
    0 ≤ score σ B B' := by rw [score_def]; exact Finset.sum_nonneg fun x _ ↦ (σ.pos x).le

theorem score_self {D : Digraph V} (σ : ScoringSystem D) (B : Bracket D) :
    score σ B B = ∑ x : matchVertices D, σ x := by
  classical
  rw [score_def]; congr 1; ext x; simp

theorem score_le_score_self {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) :
    score σ B B' ≤ score σ B B := by
  rw [score_def, score_self]; exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ (σ.pos x).le

theorem score_eq_score_self_iff {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) :
    score σ B B' = score σ B B ↔ B = B' := by
  classical
  rw [score_def, score_self]
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  have hdiff : ∑ x : matchVertices D, (if B x.1 = B' x.1 then σ x else 0) =
      ∑ x : matchVertices D, σ x := by simpa [Finset.sum_filter] using heq
  have hzero : ∑ x : matchVertices D, (σ x - if B x.1 = B' x.1 then σ x else 0) = 0 := by
    rw [Finset.sum_sub_distrib, hdiff, sub_self]
  have hall : ∀ x ∈ (Finset.univ : Finset (matchVertices D)),
      σ x - (if B x.1 = B' x.1 then σ x else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
      split_ifs <;> linarith [σ.pos x]).mp hzero
  ext v
  by_cases hv : D.IsSource v
  · rw [B.map_source hv, B'.map_source hv]
  · have hmem : v ∈ matchVertices D := mem_matchVertices_iff.mpr hv
    have hx := hall ⟨v, hmem⟩ (Finset.mem_univ _)
    by_contra hne; simp only [hne, ↓reduceIte, sub_zero] at hx
    exact (σ.pos ⟨v, hmem⟩).ne' hx

theorem score_mapIso {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (σ : ScoringSystem D) (B B' : Bracket D) :
    score (σ.mapIso φ) (B.mapIso φ) (B'.mapIso φ) = score σ B B' := by
  classical
  simp only [score_def, Finset.sum_filter]
  let e : matchVertices D ≃ matchVertices E :=
    { toFun := fun x ↦ ⟨φ x.1, (iso_mem_matchVertices_iff φ).mpr x.2⟩
      invFun := fun y ↦
        ⟨φ.symm y.1, by simpa using (iso_mem_matchVertices_iff φ.symm).mpr y.2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  refine (Fintype.sum_equiv e _ _ fun x ↦ ?_).symm
  have h1 : B.mapIso φ (e x).1 = φ (B x.1) := by simp [e]
  have h2 : B'.mapIso φ (e x).1 = φ (B' x.1) := by simp [e]
  by_cases h : B x.1 = B' x.1
  · have h' : B.mapIso φ (e x).1 = B'.mapIso φ (e x).1 := by rw [h1, h2, h]
    simp only [h, h', ↓reduceIte, ScoringSystem.mapIso]
    exact congrArg σ (Subtype.ext (φ.symm_apply_apply x.1).symm)
  · have h' : B.mapIso φ (e x).1 ≠ B'.mapIso φ (e x).1 := by
      rw [h1, h2]; exact fun heq ↦ h (φ.injective heq)
    simp only [h, h', ↓reduceIte]

/-- A set `ℬ : Set (Bracket D)` *`σ`-distinguishes* a pair `(B, B')` if some `B₀ ∈ ℬ` has
`score σ B₀ B ≠ score σ B₀ B'`. -/
def DistinguishesBrackets {D : Digraph V} (σ : ScoringSystem D) (ℬ : Set (Bracket D))
    (B B' : Bracket D) : Prop := ∃ B₀ ∈ ℬ, score σ B₀ B ≠ score σ B₀ B'

lemma distinguishesBrackets_def {D : Digraph V} (σ : ScoringSystem D) (ℬ : Set (Bracket D))
    (B B' : Bracket D) :
    DistinguishesBrackets σ ℬ B B' = ∃ B₀ ∈ ℬ, score σ B₀ B ≠ score σ B₀ B' := rfl

@[simp, grind =] theorem distinguishesBrackets_iff {D : Digraph V} (σ : ScoringSystem D)
    (ℬ : Set (Bracket D)) (B B' : Bracket D) :
    DistinguishesBrackets σ ℬ B B' ↔ ∃ B₀ ∈ ℬ, score σ B₀ B ≠ score σ B₀ B' := .rfl

/-- **Problem 1 (`σ`-resolving a single bracket)**: A set `ℬ : Set (Bracket D)` *`σ`-resolves* a
bracket `R` if for every bracket `R' ≠ R`, some `B₀ ∈ ℬ` has `score σ B₀ R ≠ score σ B₀ R'`. -/
def ResolvesBracket {D : Digraph V} (σ : ScoringSystem D) (ℬ : Set (Bracket D))
    (R : Bracket D) : Prop := ∀ ⦃R' : Bracket D⦄, R' ≠ R → DistinguishesBrackets σ ℬ R R'

lemma resolvesBracket_def {D : Digraph V} (σ : ScoringSystem D) (ℬ : Set (Bracket D))
    (R : Bracket D) :
    ResolvesBracket σ ℬ R = ∀ ⦃R' : Bracket D⦄, R' ≠ R → DistinguishesBrackets σ ℬ R R' := rfl

@[simp, grind =] theorem resolvesBracket_iff {D : Digraph V} (σ : ScoringSystem D)
    (ℬ : Set (Bracket D)) (R : Bracket D) :
    ResolvesBracket σ ℬ R ↔ ∀ ⦃R' : Bracket D⦄, R' ≠ R → ∃ B₀ ∈ ℬ, score σ B₀ R ≠ score σ B₀ R' :=
  .rfl

/-- **Definition 4 (`σ`-resolving set)**: A set `ℬ : Set (Bracket D)` is *`σ`-resolving* if it
`σ`-resolves every bracket `R` of `D`. -/
def IsResolvingSet {D : Digraph V} (σ : ScoringSystem D) (ℬ : Set (Bracket D)) : Prop :=
  ∀ R : Bracket D, ResolvesBracket σ ℬ R

lemma isResolvingSet_def {D : Digraph V} (σ : ScoringSystem D) (ℬ : Set (Bracket D)) :
    IsResolvingSet σ ℬ = ∀ R : Bracket D, ResolvesBracket σ ℬ R := rfl

theorem isResolvingSet_iff_forall_resolvesBracket {D : Digraph V} (σ : ScoringSystem D)
    (ℬ : Set (Bracket D)) :
    IsResolvingSet σ ℬ ↔ ∀ R : Bracket D, ResolvesBracket σ ℬ R := .rfl

@[simp, grind =] theorem isResolvingSet_iff {D : Digraph V} (σ : ScoringSystem D)
    (ℬ : Set (Bracket D)) :
    IsResolvingSet σ ℬ ↔ ∀ ⦃B B' : Bracket D⦄, B ≠ B' → DistinguishesBrackets σ ℬ B B' :=
  ⟨fun h B _ hne ↦ h B hne.symm, fun h _ _ hne ↦ h hne.symm⟩

theorem IsResolvingSet.mono {D : Digraph V} {σ : ScoringSystem D} {ℬ₁ ℬ₂ : Set (Bracket D)}
    (hsub : ℬ₁ ⊆ ℬ₂) (h : IsResolvingSet σ ℬ₁) : IsResolvingSet σ ℬ₂ :=
  (isResolvingSet_iff σ _).mpr fun _ _ hne ↦
    let ⟨B₀, hB₀, hsc⟩ := (isResolvingSet_iff σ _).mp h hne; ⟨B₀, hsub hB₀, hsc⟩

theorem isResolvingSet_univ {D : Digraph V} (σ : ScoringSystem D) :
    IsResolvingSet σ (Set.univ : Set (Bracket D)) :=
  (isResolvingSet_iff σ _).mpr fun B _ hne ↦
    ⟨B, Set.mem_univ B, fun heq ↦ hne ((score_eq_score_self_iff σ B _).mp heq.symm)⟩

theorem isResolvingSet_finset_univ {D : Digraph V} (σ : ScoringSystem D) :
    IsResolvingSet σ ((Finset.univ : Finset (Bracket D)) : Set (Bracket D)) := by
  simpa using isResolvingSet_univ σ

theorem isResolvingSet_mapIso {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {σ : ScoringSystem D} {ℬ : Finset (Bracket D)}
    (h : IsResolvingSet σ (ℬ : Set (Bracket D))) :
    IsResolvingSet (σ.mapIso φ)
      ((ℬ.map (Bracket.equivOfIso φ).toEmbedding : Finset (Bracket E)) : Set (Bracket E)) := by
  rw [isResolvingSet_iff] at h ⊢
  intro C C' hne
  let B := C.mapIso φ.symm; let B' := C'.mapIso φ.symm
  have hBB' : B ≠ B' := fun heq ↦ hne (by
    ext w
    have hw := congrFun (congrArg Bracket.toFun heq) (φ.symm w)
    simpa [B, B'] using hw)
  obtain ⟨B₀, hB₀, hsc⟩ := h hBB'
  refine ⟨B₀.mapIso φ, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨B₀, hB₀, rfl⟩), fun heq ↦ hsc ?_⟩
  have hC : C = B.mapIso φ := by ext w; simp [B]
  have hC' : C' = B'.mapIso φ := by ext w; simp [B']
  rw [hC, hC', score_mapIso, score_mapIso] at heq; exact heq

theorem exists_finset_isResolvingSet {D : Digraph V} (σ : ScoringSystem D) :
    ∃ r : ℕ, ∃ ℬ : Finset (Bracket D), ℬ.card = r ∧ IsResolvingSet σ (ℬ : Set (Bracket D)) :=
  ⟨Fintype.card (Bracket D), Finset.univ, rfl, isResolvingSet_finset_univ σ⟩

theorem forall_card_ge_isResolvingSet_total {D : Digraph V} (σ : ScoringSystem D) :
    ∃ r : ℕ, ∀ ℬ : Finset (Bracket D), r ≤ ℬ.card → IsResolvingSet σ (ℬ : Set (Bracket D)) :=
  ⟨Fintype.card (Bracket D), fun ℬ hcard ↦ by
    rw [Finset.eq_univ_of_card ℬ (le_antisymm (Finset.card_le_univ ℬ) hcard)]
    exact isResolvingSet_finset_univ σ⟩

/-- **Definition 4 (Metric Dimension)**: `metricDim D σ` is the minimum size `dim(D, σ)` of a
`σ`-resolving set of brackets for `D`. -/
noncomputable def metricDim (D : Digraph V) (σ : ScoringSystem D) : ℕ :=
  @Nat.find (fun r ↦ ∃ ℬ : Finset (Bracket D), ℬ.card = r ∧ IsResolvingSet σ (ℬ : Set (Bracket D)))
    (Classical.decPred _) (exists_finset_isResolvingSet σ)

theorem metricDim_spec (D : Digraph V) (σ : ScoringSystem D) :
    ∃ ℬ : Finset (Bracket D), ℬ.card = metricDim D σ ∧ IsResolvingSet σ (ℬ : Set (Bracket D)) :=
  @Nat.find_spec
    (fun r ↦ ∃ ℬ : Finset (Bracket D), ℬ.card = r ∧ IsResolvingSet σ (ℬ : Set (Bracket D)))
    (Classical.decPred _) (exists_finset_isResolvingSet σ)

theorem metricDim_le_of_isResolvingSet {D : Digraph V} {σ : ScoringSystem D}
    {ℬ : Finset (Bracket D)} (h : IsResolvingSet σ (ℬ : Set (Bracket D))) :
    metricDim D σ ≤ ℬ.card :=
  @Nat.find_min'
    (fun r ↦ ∃ ℬ : Finset (Bracket D), ℬ.card = r ∧ IsResolvingSet σ (ℬ : Set (Bracket D)))
    (Classical.decPred _) (exists_finset_isResolvingSet σ) _ ⟨ℬ, rfl, h⟩

theorem not_isResolvingSet_of_card_lt_metricDim {D : Digraph V}
    {σ : ScoringSystem D} {ℬ : Finset (Bracket D)} (hlt : ℬ.card < metricDim D σ) :
    ¬ IsResolvingSet σ (ℬ : Set (Bracket D)) := fun h ↦
  (Nat.not_lt.mpr (metricDim_le_of_isResolvingSet h)) hlt

theorem metricDim_le_card_bracket (D : Digraph V) (σ : ScoringSystem D) :
    metricDim D σ ≤ Fintype.card (Bracket D) :=
  (metricDim_le_of_isResolvingSet (isResolvingSet_finset_univ σ)).trans Finset.card_univ.le

theorem metricDim_mapIso_le {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (σ : ScoringSystem D) : metricDim E (σ.mapIso φ) ≤ metricDim D σ := by
  obtain ⟨ℬ, hcard, hres⟩ := metricDim_spec D σ
  calc metricDim E (σ.mapIso φ)
      ≤ (ℬ.map (Bracket.equivOfIso φ).toEmbedding).card :=
        metricDim_le_of_isResolvingSet (isResolvingSet_mapIso φ hres)
    _ = ℬ.card := Finset.card_map _
    _ = metricDim D σ := hcard

theorem metricDim_mapIso_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (σ : ScoringSystem D) : metricDim E (σ.mapIso φ) = metricDim D σ := by
  refine le_antisymm (metricDim_mapIso_le φ σ) ?_
  have heq : (σ.mapIso φ).mapIso φ.symm = σ := by
    ext x; simp only [ScoringSystem.mapIso]; exact congrArg σ (Subtype.ext (φ.symm_apply_apply x.1))
  calc metricDim D σ = metricDim D ((σ.mapIso φ).mapIso φ.symm) := by rw [heq]
    _ ≤ metricDim E (σ.mapIso φ) := metricDim_mapIso_le φ.symm (σ.mapIso φ)

/-- **Definition (Resolving Number)**: `resolvingNumber D σ` is the minimum integer `r` such that
every set of `r` distinct brackets is a `σ`-resolving set for `D`. -/
noncomputable def resolvingNumber (D : Digraph V) (σ : ScoringSystem D) : ℕ :=
  @Nat.find
    (fun r ↦ ∀ ℬ : Finset (Bracket D), r ≤ ℬ.card → IsResolvingSet σ (ℬ : Set (Bracket D)))
    (Classical.decPred _) (forall_card_ge_isResolvingSet_total σ)

theorem resolvingNumber_le_card_bracket (D : Digraph V) (σ : ScoringSystem D) :
    resolvingNumber D σ ≤ Fintype.card (Bracket D) :=
  @Nat.find_min'
    (fun r ↦ ∀ ℬ : Finset (Bracket D), r ≤ ℬ.card → IsResolvingSet σ (ℬ : Set (Bracket D)))
    (Classical.decPred _) (forall_card_ge_isResolvingSet_total σ) _ fun ℬ hcard ↦ by
      rw [Finset.eq_univ_of_card ℬ (le_antisymm (Finset.card_le_univ ℬ) hcard)]
      exact isResolvingSet_finset_univ σ

theorem isResolvingSet_of_resolvingNumber_le (D : Digraph V)
    (σ : ScoringSystem D) {ℬ : Finset (Bracket D)} (h : resolvingNumber D σ ≤ ℬ.card) :
    IsResolvingSet σ (ℬ : Set (Bracket D)) :=
  (@Nat.find_spec
    (fun r ↦ ∀ ℬ : Finset (Bracket D), r ≤ ℬ.card → IsResolvingSet σ (ℬ : Set (Bracket D)))
    (Classical.decPred _) (forall_card_ge_isResolvingSet_total σ)) ℬ h

theorem resolvingNumber_le_iff {D : Digraph V} {σ : ScoringSystem D} {r : ℕ} :
    resolvingNumber D σ ≤ r ↔
      ∀ ℬ : Finset (Bracket D), ℬ.card = r → IsResolvingSet σ (ℬ : Set (Bracket D)) := by
  refine ⟨fun h ℬ hcard ↦ isResolvingSet_of_resolvingNumber_le D σ (hcard ▸ h), fun h ↦ ?_⟩
  refine @Nat.find_min'
    (fun r ↦ ∀ ℬ : Finset (Bracket D), r ≤ ℬ.card → IsResolvingSet σ (ℬ : Set (Bracket D)))
    (Classical.decPred _) (forall_card_ge_isResolvingSet_total σ) r fun ℬ hle ↦ ?_
  obtain ⟨ℬ', hsub, hcard⟩ := Finset.exists_subset_card_eq hle
  exact (h ℬ' hcard).mono (Finset.coe_subset.mpr hsub)

theorem lt_resolvingNumber_of_not_isResolvingSet {D : Digraph V}
    {σ : ScoringSystem D} {ℬ : Finset (Bracket D)}
    (hnot : ¬ IsResolvingSet σ (ℬ : Set (Bracket D))) :
    ℬ.card < resolvingNumber D σ := by
  by_contra hle; push Not at hle; exact hnot (isResolvingSet_of_resolvingNumber_le D σ hle)

theorem metricDim_le_resolvingNumber (D : Digraph V) (σ : ScoringSystem D) :
    metricDim D σ ≤ resolvingNumber D σ := by
  obtain ⟨ℬ, _, hcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ)
    ((resolvingNumber_le_card_bracket D σ).trans Finset.card_univ.ge)
  exact (metricDim_le_of_isResolvingSet (isResolvingSet_of_resolvingNumber_le D σ hcard.ge)).trans
    hcard.le

/-- The bracket metric `d_σ(B, B') = ∑_{x ∈ M(D)} σ(x) - score_σ(B, B')`. -/
noncomputable def bracketDist {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) : ℝ :=
  (∑ x : matchVertices D, σ x) - score σ B B'

lemma bracketDist_def {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) :
    bracketDist σ B B' = (∑ x : matchVertices D, σ x) - score σ B B' := rfl

theorem bracketDist_eq_sum_filter_ne {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) :
    bracketDist σ B B' =
      @Finset.sum (matchVertices D) ℝ _
        (@Finset.filter (matchVertices D) (fun x ↦ B x.1 ≠ B' x.1)
          (Classical.decPred _) Finset.univ)
        σ := by
  classical
  rw [bracketDist_def, score_def, Finset.sum_filter, Finset.sum_filter,
    sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : B x.1 = B' x.1 <;> simp [h]

theorem bracketDist_self {D : Digraph V} (σ : ScoringSystem D) (B : Bracket D) :
    bracketDist σ B B = 0 := by rw [bracketDist_def, score_self, sub_self]

theorem bracketDist_comm {D : Digraph V} (σ : ScoringSystem D) (B B' : Bracket D) :
    bracketDist σ B B' = bracketDist σ B' B := by rw [bracketDist_def, score_comm, bracketDist_def]

theorem bracketDist_triangle {D : Digraph V} (σ : ScoringSystem D) (B₁ B₂ B₃ : Bracket D) :
    bracketDist σ B₁ B₃ ≤ bracketDist σ B₁ B₂ + bracketDist σ B₂ B₃ := by
  classical
  simp only [bracketDist_eq_sum_filter_ne, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases h13 : B₁ x.1 = B₃ x.1
  · simp only [h13, ne_eq, not_true_eq_false, ↓reduceIte]; split_ifs <;> linarith [σ.pos x]
  · simp only [h13, ne_eq, not_false_eq_true, ↓reduceIte]
    by_cases h12 : B₁ x.1 = B₂ x.1
    · have h23 : B₂ x.1 ≠ B₃ x.1 := fun h ↦ h13 (h12.trans h)
      simp only [h12, not_true_eq_false, ↓reduceIte, h23, not_false_eq_true, zero_add, le_refl]
    · simp only [h12, not_false_eq_true, ↓reduceIte]; split_ifs <;> linarith [σ.pos x]

theorem eq_of_bracketDist_eq_zero {D : Digraph V} (σ : ScoringSystem D) {B B' : Bracket D}
    (h : bracketDist σ B B' = 0) : B = B' := by
  rw [bracketDist_def, sub_eq_zero, ← score_self σ B] at h
  exact (score_eq_score_self_iff σ B B').mp h.symm

/-- **Metric Remark**: For every scoring system `σ`, `bracketDist σ` makes `Bracket D` a genuine
`MetricSpace` whose `dist` is `bracketDist σ`. -/
@[instance_reducible]
noncomputable def ScoringSystem.bracketMetricSpace {D : Digraph V} (σ : ScoringSystem D) :
    MetricSpace (Bracket D) where
  dist := bracketDist σ
  dist_self := bracketDist_self σ
  dist_comm := bracketDist_comm σ
  dist_triangle := bracketDist_triangle σ
  eq_of_dist_eq_zero := eq_of_bracketDist_eq_zero σ
  toUniformSpace := UniformSpace.ofDist (bracketDist σ) (bracketDist_self σ)
    (bracketDist_comm σ) (bracketDist_triangle σ)
  uniformity_dist := rfl
  toBornology := Bornology.ofDist (bracketDist σ) (bracketDist_comm σ) (bracketDist_triangle σ)
  cobounded_sets := rfl

theorem distinguishesBrackets_iff_bracketDist_ne {D : Digraph V} (σ : ScoringSystem D)
    (ℬ : Set (Bracket D)) (B B' : Bracket D) :
    DistinguishesBrackets σ ℬ B B' ↔ ∃ B₀ ∈ ℬ, bracketDist σ B₀ B ≠ bracketDist σ B₀ B' := by
  simp only [distinguishesBrackets_iff, bracketDist_def, ne_eq, sub_right_inj]

end ScoringAndMetric

/-! ## Section 3: Concrete 4-Player Example from Figure 1 -/

section FigureOne

/-- **Figure 1**: The 7-vertex standard single-elimination tournament with
sink `0 = z`, semifinal matches `1 = x` and `2 = y`, and players `3 = a, 4 = b, 5 = c, 6 = d`. -/
def figureTournament : Digraph (Fin 7) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 1) ∨ (u = 5 ∧ v = 2) ∨ (u = 6 ∧ v = 2)

private lemma figureTournament_isSource_of_mem {a : Fin 7}
    (ha : a ∈ ({3, 4, 5, 6} : Finset (Fin 7))) : figureTournament.IsSource a := by
  fin_cases a <;> dsimp at ha <;> simp at ha <;> intro w hw <;>
    fin_cases w <;> simp [figureTournament] at hw

/-- Vertex `0` (`z`) is a match of `figureTournament`. -/
lemma figureTournament_mem_matchVertices_zero :
    (0 : Fin 7) ∈ matchVertices figureTournament := by
  rw [mem_matchVertices_iff]; intro h; exact h 1 (Or.inl ⟨rfl, rfl⟩)

/-- Vertex `1` (`x`) is a match of `figureTournament`. -/
lemma figureTournament_mem_matchVertices_one :
    (1 : Fin 7) ∈ matchVertices figureTournament := by
  rw [mem_matchVertices_iff]; intro h; exact h 3 (Or.inr (.inr (.inl ⟨rfl, rfl⟩)))

/-- Vertex `2` (`y`) is a match of `figureTournament`. -/
lemma figureTournament_mem_matchVertices_two :
    (2 : Fin 7) ∈ matchVertices figureTournament := by
  rw [mem_matchVertices_iff]; intro h; exact h 5 (Or.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))

theorem isSingleEliminationTournament_figureTournament :
    IsSingleEliminationTournament figureTournament := by
  refine ⟨⟨0, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro w hw; fin_cases w <;> simp [figureTournament] at hw
  · intro z hz; fin_cases z
    · rfl
    · exact absurd (Or.inl ⟨rfl, rfl⟩) (hz 0)
    · exact absurd (Or.inr (.inl ⟨rfl, rfl⟩)) (hz 0)
    · exact absurd (Or.inr (.inr (.inl ⟨rfl, rfl⟩))) (hz 1)
    · exact absurd (Or.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))) (hz 1)
    · exact absurd (Or.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) (hz 2)
    · exact absurd (Or.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))) (hz 2)
  · intro v hv
    have hout : ∀ u : Fin 7, u ≠ 0 → outNeighbors figureTournament u =
        {if u = 1 ∨ u = 2 then 0 else if u = 3 ∨ u = 4 then 1 else 2} := by
      intro u hu; ext w
      fin_cases u <;> fin_cases w <;> simp [figureTournament] at hu ⊢
    have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ fun w hw ↦ by fin_cases w <;> simp [figureTournament] at hw)
    rw [← card_outNeighbors, hout v hv0, Finset.card_singleton]
  · intro v h
    have hstep : ∀ x y : Fin 7, figureTournament.Adj x y → y.1 < x.1 := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp [figureTournament] at hxy ⊢
    have htr : ∀ {x y : Fin 7}, TransGen figureTournament.Adj x y → y.1 < x.1 := fun hp ↦ by
      induction hp with
      | single hxy => exact hstep _ _ hxy
      | tail _ hyz ih => exact Nat.lt_trans (hstep _ _ hyz) ih
    exact Nat.lt_irrefl v.1 (htr h)
  · intro v; fin_cases v <;> dsimp
    · have h2 : 2 ≤ (inNeighbors figureTournament 0).card :=
        Finset.one_lt_card.mpr
          ⟨1, by simp [figureTournament], 2, by simp [figureTournament], by decide⟩
      rw [card_inNeighbors] at h2; omega
    · have h2 : 2 ≤ (inNeighbors figureTournament 1).card :=
        Finset.one_lt_card.mpr
          ⟨3, by simp [figureTournament], 4, by simp [figureTournament], by decide⟩
      rw [card_inNeighbors] at h2; omega
    · have h2 : 2 ≤ (inNeighbors figureTournament 2).card :=
        Finset.one_lt_card.mpr
          ⟨5, by simp [figureTournament], 6, by simp [figureTournament], by decide⟩
      rw [card_inNeighbors] at h2; omega
    · rw [isSource_iff_inDegree_eq_zero.mp (figureTournament_isSource_of_mem (by simp))]; omega
    · rw [isSource_iff_inDegree_eq_zero.mp (figureTournament_isSource_of_mem (by simp))]; omega
    · rw [isSource_iff_inDegree_eq_zero.mp (figureTournament_isSource_of_mem (by simp))]; omega
    · rw [isSource_iff_inDegree_eq_zero.mp (figureTournament_isSource_of_mem (by simp))]; omega

/-- First bracket `B₁` in Figure 1: `a = 3` wins `x = 1` and `z = 0`, and `c = 5` wins `y = 2`. -/
def figureBracket₁ : Bracket figureTournament where
  toFun v := if v = 0 then 3 else if v = 1 then 3 else if v = 2 then 5 else v
  isSource_apply' v := by
    fin_cases v <;> dsimp <;> exact figureTournament_isSource_of_mem (by simp)
  map_source' v hv := by
    fin_cases v <;> dsimp at hv ⊢
    · exact absurd (Or.inl ⟨rfl, rfl⟩) (hv 1)
    · exact absurd (Or.inr (.inr (.inl ⟨rfl, rfl⟩))) (hv 3)
    · exact absurd (Or.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) (hv 5)
  exists_adj_apply_eq' u hu := by
    fin_cases u <;> dsimp at hu ⊢
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨3, Or.inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
    · exact ⟨5, Or.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), rfl⟩
    · exact absurd (figureTournament_isSource_of_mem (by simp)) hu
    · exact absurd (figureTournament_isSource_of_mem (by simp)) hu
    · exact absurd (figureTournament_isSource_of_mem (by simp)) hu
    · exact absurd (figureTournament_isSource_of_mem (by simp)) hu

/-- Second bracket `B₂` in Figure 1: `b = 4` wins `x = 1` and `z = 0`, and `c = 5` wins `y = 2`.
-/
def figureBracket₂ : Bracket figureTournament where
  toFun v := if v = 0 then 4 else if v = 1 then 4 else if v = 2 then 5 else v
  isSource_apply' v := by
    fin_cases v <;> dsimp <;> exact figureTournament_isSource_of_mem (by simp)
  map_source' v hv := by
    fin_cases v <;> dsimp at hv ⊢
    · exact absurd (Or.inl ⟨rfl, rfl⟩) (hv 1)
    · exact absurd (Or.inr (.inr (.inl ⟨rfl, rfl⟩))) (hv 3)
    · exact absurd (Or.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) (hv 5)
  exists_adj_apply_eq' u hu := by
    fin_cases u <;> dsimp at hu ⊢
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨4, Or.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))), rfl⟩
    · exact ⟨5, Or.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), rfl⟩
    · exact absurd (figureTournament_isSource_of_mem (by simp)) hu
    · exact absurd (figureTournament_isSource_of_mem (by simp)) hu
    · exact absurd (figureTournament_isSource_of_mem (by simp)) hu
    · exact absurd (figureTournament_isSource_of_mem (by simp)) hu

private lemma score_figureTournament (σ : ScoringSystem figureTournament)
    (B B' : Bracket figureTournament) :
    score σ B B' =
      (if B 0 = B' 0 then σ ⟨0, figureTournament_mem_matchVertices_zero⟩ else 0) +
      (if B 1 = B' 1 then σ ⟨1, figureTournament_mem_matchVertices_one⟩ else 0) +
      (if B 2 = B' 2 then σ ⟨2, figureTournament_mem_matchVertices_two⟩ else 0) := by
  classical
  have hm : (Finset.univ : Finset (matchVertices figureTournament)) =
      {⟨0, figureTournament_mem_matchVertices_zero⟩,
       ⟨1, figureTournament_mem_matchVertices_one⟩,
       ⟨2, figureTournament_mem_matchVertices_two⟩} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    fin_cases v <;> dsimp at hv ⊢
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact absurd (figureTournament_isSource_of_mem (by simp)) (mem_matchVertices_iff.mp hv)
    · exact absurd (figureTournament_isSource_of_mem (by simp)) (mem_matchVertices_iff.mp hv)
    · exact absurd (figureTournament_isSource_of_mem (by simp)) (mem_matchVertices_iff.mp hv)
    · exact absurd (figureTournament_isSource_of_mem (by simp)) (mem_matchVertices_iff.mp hv)
  rw [score_def, Finset.sum_filter, hm, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  dsimp only
  ring

/-- **Figure 1 caption**: `score_σ(B₁, B₂) = σ(y)` for every scoring system `σ`. -/
theorem score_figureBracket₁_figureBracket₂ (σ : ScoringSystem figureTournament) :
    score σ figureBracket₁ figureBracket₂ =
      σ ⟨2, figureTournament_mem_matchVertices_two⟩ := by
  rw [score_figureTournament]
  have h0 : figureBracket₁ 0 ≠ figureBracket₂ 0 := by decide
  have h1 : figureBracket₁ 1 ≠ figureBracket₂ 1 := by decide
  have h2 : figureBracket₁ 2 = figureBracket₂ 2 := rfl
  simp only [h0, h1, h2, ↓reduceIte, zero_add]

/-- **Figure 1 caption**: `{B₁, B₂}` is a `σ`-resolving set for every scoring system `σ`. -/
theorem isResolvingSet_figureBrackets (σ : ScoringSystem figureTournament) :
    IsResolvingSet σ ({figureBracket₁, figureBracket₂} : Set (Bracket figureTournament)) := by
  have hval : ∀ B : Bracket figureTournament,
      (B 1 = 3 ∨ B 1 = 4) ∧ (B 2 = 5 ∨ B 2 = 6) ∧ (B 0 = B 1 ∨ B 0 = B 2) := by
    intro B
    obtain ⟨u₁, hu₁, heq₁⟩ := B.exists_adj_apply_eq (u := 1)
      (mem_matchVertices_iff.mp figureTournament_mem_matchVertices_one)
    have hb₁ : B 1 = 3 ∨ B 1 = 4 := by
      fin_cases u₁ <;> dsimp at hu₁ <;> simp [figureTournament] at hu₁
      · left; rw [heq₁]; exact B.map_source (figureTournament_isSource_of_mem (by simp))
      · right; rw [heq₁]; exact B.map_source (figureTournament_isSource_of_mem (by simp))
    obtain ⟨u₂, hu₂, heq₂⟩ := B.exists_adj_apply_eq (u := 2)
      (mem_matchVertices_iff.mp figureTournament_mem_matchVertices_two)
    have hb₂ : B 2 = 5 ∨ B 2 = 6 := by
      fin_cases u₂ <;> dsimp at hu₂ <;> simp [figureTournament] at hu₂
      · left; rw [heq₂]; exact B.map_source (figureTournament_isSource_of_mem (by simp))
      · right; rw [heq₂]; exact B.map_source (figureTournament_isSource_of_mem (by simp))
    obtain ⟨u₀, hu₀, heq₀⟩ := B.exists_adj_apply_eq (u := 0)
      (mem_matchVertices_iff.mp figureTournament_mem_matchVertices_zero)
    have hb₀ : B 0 = B 1 ∨ B 0 = B 2 := by
      fin_cases u₀ <;> dsimp at hu₀ <;> simp [figureTournament] at hu₀
      · exact .inl heq₀
      · exact .inr heq₀
    exact ⟨hb₁, hb₂, hb₀⟩
  have hB₁_vals : figureBracket₁ 0 = 3 ∧ figureBracket₁ 1 = 3 ∧ figureBracket₁ 2 = 5 :=
    ⟨rfl, rfl, rfl⟩
  have hB₂_vals : figureBracket₂ 0 = 4 ∧ figureBracket₂ 1 = 4 ∧ figureBracket₂ 2 = 5 :=
    ⟨rfl, rfl, rfl⟩
  rw [isResolvingSet_iff]
  intro B B' hne
  by_cases h12 : score σ figureBracket₁ B ≠ score σ figureBracket₁ B'
  · exact ⟨figureBracket₁, by simp, h12⟩
  · push Not at h12
    by_cases h22 : score σ figureBracket₂ B ≠ score σ figureBracket₂ B'
    · exact ⟨figureBracket₂, by simp, h22⟩
    · push Not at h22
      exfalso
      have hsc1 := h12; have hsc2 := h22
      rw [score_figureTournament, score_figureTournament] at hsc1 hsc2
      obtain ⟨hb₁, hb₂, hb₀⟩ := hval B
      obtain ⟨hb₁', hb₂', hb₀'⟩ := hval B'
      have hpos0 := σ.pos ⟨0, figureTournament_mem_matchVertices_zero⟩
      have hpos1 := σ.pos ⟨1, figureTournament_mem_matchVertices_one⟩
      have hpos2 := σ.pos ⟨2, figureTournament_mem_matchVertices_two⟩
      have heq1 : B 1 = B' 1 := by
        rcases hb₁ with hB1 | hB1 <;> rcases hb₁' with hB1' | hB1' <;>
          rcases hb₂ with hB2 | hB2 <;> rcases hb₂' with hB2' | hB2' <;>
          rcases hb₀ with hB0 | hB0 <;> rcases hb₀' with hB0' | hB0' <;>
          simp [hB₁_vals, hB₂_vals, hB1, hB1', hB2, hB2', hB0, hB0'] at hsc1 hsc2 ⊢ <;> linarith
      have heq0 : B 0 = B' 0 := by
        rcases hb₁ with hB1 | hB1 <;> rcases hb₁' with hB1' | hB1' <;>
          rcases hb₂ with hB2 | hB2 <;> rcases hb₂' with hB2' | hB2' <;>
          rcases hb₀ with hB0 | hB0 <;> rcases hb₀' with hB0' | hB0' <;>
          simp [hB₁_vals, hB₂_vals, hB1, hB1', hB2, hB2', hB0, hB0'] at hsc1 hsc2 ⊢ <;> linarith
      have heq2 : B 2 = B' 2 := by
        rcases hb₂ with hB2 | hB2 <;> rcases hb₂' with hB2' | hB2' <;>
          simp [hB₁_vals, hB2, hB2', heq0, heq1] at hsc1 ⊢ <;> linarith
      apply hne; ext v
      have hv_eq : B.toFun v = B'.toFun v := by
        fin_cases v <;> dsimp
        · exact heq0
        · exact heq1
        · exact heq2
        · exact (B.map_source (figureTournament_isSource_of_mem (by simp))).trans
            (B'.map_source (figureTournament_isSource_of_mem (by simp))).symm
        · exact (B.map_source (figureTournament_isSource_of_mem (by simp))).trans
            (B'.map_source (figureTournament_isSource_of_mem (by simp))).symm
        · exact (B.map_source (figureTournament_isSource_of_mem (by simp))).trans
            (B'.map_source (figureTournament_isSource_of_mem (by simp))).symm
        · exact (B.map_source (figureTournament_isSource_of_mem (by simp))).trans
            (B'.map_source (figureTournament_isSource_of_mem (by simp))).symm
      exact congrArg Fin.val hv_eq

end FigureOne
end Papers.arxiv_2602_06950
