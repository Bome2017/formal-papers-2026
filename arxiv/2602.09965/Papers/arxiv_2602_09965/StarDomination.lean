module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09965.StarTransposition

/-!
# $SE^\ell$-Sets and $K_{1,\ell}$ Star Edge Decompositions of $ST_k^\ell$

Formalizes Section 3 (`\label{Galphak}`) of Italo J. Dejter, *"List and total colorings of
multiset permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`):
- Every first-entry class $S_i^k = \{v \in V_k^\ell \mid v_0 = i\}$ is an $SE^\ell$-set
  (`IsEllPerfectCode`) of $ST_k^\ell$, and every $D^\ell$-set $S_i^k(v)$ ($v \notin S_i^k$) is an
  independent set of $ST_k^\ell$.
- The $k$ classes $S_i^k$ ($i \in \mathrm{Fin}\ k$) partition $V_k^\ell$ into $SE^\ell$-sets.
- Each vertex $u \in S_i^k$ belongs to $(k - 1)\ell$ distinct $D^\ell$-sets with respect to $S_i^k$
  (for $1 < \ell$), and the induced $K_{1,\ell}$ stars partition the doubled edge set of
  $2ST_k^\ell$; when $k = 2$, each $S_i^2$ partitions the edge set of $ST_2^\ell$ into copies of
  $K_{1,\ell}$.
- Concrete benchmark witnesses for $ST_2^2 \cong C_6$, the Desargues graph $ST_2^3$, and $ST_3^2$.

## Main declarations

- `domEllSet_firstEntrySet_eq_image`, `isEllPerfectCode_firstEntrySet`,
  `isIndepSet_domEllSet_firstEntrySet`: every first-entry subset $S_i^k$ is an $SE^\ell$-set of
  $ST_k^\ell$ whose $D^\ell$-sets are independent.
- `starFirstEntryPartition`: vertex partition of $ST_k^\ell$ into $k$ $SE^\ell$-sets.
- `ncard_domEllSet_firstEntrySet_mem`, `induceInsertDomEllSetIsoCompleteBipartite`,
  `starTwoMultigraphEdgePartition`, `starTwoSymbolEdgePartition`: $K_{1,\ell}$ star incidence
  count `(k - 1) * ℓ`, induced $K_{1,\ell}$ subgraph isomorphism, edge partition of
  $2ST_k^\ell$, and edge partition of $ST_2^\ell$.
- `wordTwoTwo`, `cycleSixToMultisetTwoTwo`, `multisetTwoTwoToCycleSix`,
  `starTranspositionTwoTwoEquivCycleSix`, `card_multisetPerm_two_three`,
  `isRegularOfDegree_starTransposition_two_three`, `isRegularOfDegree_starTransposition_three_two`,
  `not_ncard_domEllSet_three_two_eq_five`: explicit $ST_2^2 \simeq_g C_6$, Desargues graph
  $ST_2^3$, and $ST_3^2$ witnesses and Corollary 4 erratum counterexample.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 3 (`\label{Galphak}`, lines 129–198): Theorem 2 (`\label{teo1}\label{t}`),
  Corollaries 3–5, and Examples 6–7 (`\label{ccc}`).

-/

@[expose] public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. $SE^\ell$-Sets $S_i^k$ of $ST_k^\ell$ -/

section FirstEntryEllCode

/-- For `v ∉ firstEntrySet k ℓ hk hℓ i`, its $D^\ell$-set in $S_i^k$ is the image under
`v.swapZero hk hℓ` of the positions `j` where `v j = i`. -/
theorem domEllSet_firstEntrySet_eq_image {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (i : Fin k)
    {v : MultisetPerm k ℓ} (hv : v ∉ MultisetPerm.firstEntrySet k ℓ hk hℓ i) :
    domEllSet (starTranspositionGraph k ℓ) (MultisetPerm.firstEntrySet k ℓ hk hℓ i) v =
      (MultisetPerm.swapZero hk hℓ v) '' {j : Fin (k * ℓ) | v j = i} := by
  have hv0 : v (MultisetPerm.zeroFin hk hℓ) ≠ i := hv
  ext u
  simp only [mem_domEllSet_iff, MultisetPerm.mem_firstEntrySet_iff,
    starTranspositionGraph_adj_iff hk hℓ, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hui, j, _, _, rfl⟩
    have hvj : v j = i := by
      simpa [MultisetPerm.swapZero_apply_zeroFin] using hui
    exact ⟨j, hvj, rfl⟩
  · rintro ⟨j, hvj, rfl⟩
    refine ⟨by simp [hvj], j, fun hj0 ↦ hv0 (hj0 ▸ hvj), ?_, rfl⟩
    exact fun h ↦ hv0 (h.trans hvj)

private lemma unique_common_neighbor_firstEntrySet {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ)
    (i : Fin k) {v : MultisetPerm k ℓ}
    (hv : v ∉ MultisetPerm.firstEntrySet k ℓ hk (Nat.zero_lt_of_lt hℓ) i) :
    {w : MultisetPerm k ℓ |
      ∀ u ∈ domEllSet (starTranspositionGraph k ℓ)
          (MultisetPerm.firstEntrySet k ℓ hk (Nat.zero_lt_of_lt hℓ) i) v,
        (starTranspositionGraph k ℓ).Adj u w} = {v} := by
  have hℓpos : 0 < ℓ := Nat.zero_lt_of_lt hℓ
  have hv0 : v (MultisetPerm.zeroFin hk hℓpos) ≠ i := hv
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hw
    let J : Finset (Fin (k * ℓ)) := Finset.univ.filter fun j ↦ v j = i
    have hJcard : 1 < J.card := by
      rw [v.card_filter_coe_eq i]
      exact hℓ
    obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp hJcard
    have hvj₁ : v j₁ = i := (Finset.mem_filter.mp hj₁).2
    have hvj₂ : v j₂ = i := (Finset.mem_filter.mp hj₂).2
    have hj₁z : j₁ ≠ MultisetPerm.zeroFin hk hℓpos := fun h ↦ hv0 (h ▸ hvj₁)
    have hj₂z : j₂ ≠ MultisetPerm.zeroFin hk hℓpos := fun h ↦ hv0 (h ▸ hvj₂)
    let u₁ := v.swapZero hk hℓpos j₁
    let u₂ := v.swapZero hk hℓpos j₂
    have hu₁_mem : u₁ ∈ domEllSet (starTranspositionGraph k ℓ)
        (MultisetPerm.firstEntrySet k ℓ hk hℓpos i) v := by
      rw [domEllSet_firstEntrySet_eq_image hk hℓpos i hv]
      exact ⟨j₁, hvj₁, rfl⟩
    have hu₂_mem : u₂ ∈ domEllSet (starTranspositionGraph k ℓ)
        (MultisetPerm.firstEntrySet k ℓ hk hℓpos i) v := by
      rw [domEllSet_firstEntrySet_eq_image hk hℓpos i hv]
      exact ⟨j₂, hvj₂, rfl⟩
    have hadj₁ : (starTranspositionGraph k ℓ).Adj u₁ w := hw u₁ hu₁_mem
    have hadj₂ : (starTranspositionGraph k ℓ).Adj u₂ w := hw u₂ hu₂_mem
    rw [starTranspositionGraph_adj_iff hk hℓpos] at hadj₁ hadj₂
    obtain ⟨m₁, _, _, eq₁⟩ := hadj₁
    obtain ⟨m₂, _, _, eq₂⟩ := hadj₂
    by_cases hm₁ : m₁ = j₁
    · subst hm₁
      exact eq₁.trans (MultisetPerm.swapZero_swapZero hk hℓpos v m₁)
    · by_cases hm₂ : m₂ = j₂
      · subst hm₂
        exact eq₂.trans (MultisetPerm.swapZero_swapZero hk hℓpos v m₂)
      · have hwj₁ : w j₁ = v (MultisetPerm.zeroFin hk hℓpos) := by
          rw [eq₁, MultisetPerm.swapZero_apply_of_ne hk hℓpos u₁ hj₁z (Ne.symm hm₁)]
          simp [u₁]
        have hj₁m₂ : j₁ = m₂ := by
          by_contra hne
          have hwj₁' : w j₁ = i := by
            rw [eq₂, MultisetPerm.swapZero_apply_of_ne hk hℓpos u₂ hj₁z hne]
            simp [u₂, MultisetPerm.swapZero_apply_of_ne hk hℓpos v hj₁z hj₁₂, hvj₁]
          exact hv0 (hwj₁.symm.trans hwj₁')
        subst hj₁m₂
        have hwj₁'' : w j₁ = i := by
          rw [eq₂]
          simp [u₂, hvj₂]
        exact absurd (hwj₁.symm.trans hwj₁'') hv0
  · rintro rfl u hu
    rw [mem_domEllSet_iff] at hu
    exact hu.2.symm

/-- For all `0 < k`, `0 < ℓ`, and `i : Fin k`, the first-entry subset `firstEntrySet k ℓ hk hℓ i`
($S_i^k$) is an $SE^\ell$-set (`IsEllPerfectCode`) of `starTranspositionGraph k ℓ`. -/
theorem isEllPerfectCode_firstEntrySet {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (i : Fin k) :
    IsEllPerfectCode (starTranspositionGraph k ℓ) ℓ
      (MultisetPerm.firstEntrySet k ℓ hk hℓ i) := by
  refine ⟨inferInstance, three_lt_egirth_starTranspositionGraph k ℓ, fun v hv ↦ ⟨?_, fun hℓ1 ↦ ?_⟩⟩
  · have hv0 : v (MultisetPerm.zeroFin hk hℓ) ≠ i := hv
    have hinj : Set.InjOn (MultisetPerm.swapZero hk hℓ v) {j : Fin (k * ℓ) | v j = i} := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hne₁ : v (MultisetPerm.zeroFin hk hℓ) ≠ v j₁ := fun h ↦ hv0 (h.trans hj₁)
      have hne₂ : v (MultisetPerm.zeroFin hk hℓ) ≠ v j₂ := fun h ↦ hv0 (h.trans hj₂)
      exact starTranspositionGraph_unique_index hk hℓ hne₁ hne₂ heq
    rw [domEllSet_firstEntrySet_eq_image hk hℓ i hv, hinj.ncard_image]
    have hset : {j : Fin (k * ℓ) | v j = i} =
        ((Finset.univ.filter fun j : Fin (k * ℓ) ↦ v j = i) : Set (Fin (k * ℓ))) := by
      ext j
      simp
    rw [hset, Set.ncard_coe_finset, v.card_filter_coe_eq i]
  · exact unique_common_neighbor_firstEntrySet hk hℓ1 i hv

/-- Every $D^\ell$-set `domEllSet (starTranspositionGraph k ℓ) (firstEntrySet k ℓ hk hℓ i) v` is
an independent set of `starTranspositionGraph k ℓ`. -/
theorem isIndepSet_domEllSet_firstEntrySet {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (i : Fin k)
    (v : MultisetPerm k ℓ) :
    (starTranspositionGraph k ℓ).IsIndepSet
      (domEllSet (starTranspositionGraph k ℓ) (MultisetPerm.firstEntrySet k ℓ hk hℓ i) v) :=
  (isEllPerfectCode_firstEntrySet hk hℓ i).isIndepSet_domEllSet v

/-- Vertex partition of `starTranspositionGraph k ℓ` into `k` pairwise disjoint $SE^\ell$-sets
`firstEntrySet k ℓ hk hℓ i` (`i : Fin k`). -/
theorem starFirstEntryPartition {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (MultisetPerm.firstEntrySet k ℓ hk hℓ) ∧
      (⋃ i : Fin k, MultisetPerm.firstEntrySet k ℓ hk hℓ i) = Set.univ ∧
      ∀ i : Fin k, IsEllPerfectCode (starTranspositionGraph k ℓ) ℓ
        (MultisetPerm.firstEntrySet k ℓ hk hℓ i) :=
  ⟨MultisetPerm.pairwiseDisjoint_firstEntrySet k ℓ hk hℓ,
    MultisetPerm.iUnion_firstEntrySet k ℓ hk hℓ,
    fun i ↦ isEllPerfectCode_firstEntrySet hk hℓ i⟩

end FirstEntryEllCode

/-! ### 2. $K_{1,\ell}$ Star Edge Decompositions of $2ST_k^\ell$ and $ST_2^\ell$ -/

section StarEdgePartition

/-- When `1 < ℓ`, every vertex `u ∈ firstEntrySet k ℓ hk hℓ i` belongs to `(k - 1) * ℓ` distinct
$D^\ell$-sets with respect to `firstEntrySet k ℓ hk hℓ i`. -/
theorem ncard_domEllSet_firstEntrySet_mem {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) (i : Fin k)
    {u : MultisetPerm k ℓ} (hu : u ∈ MultisetPerm.firstEntrySet k ℓ hk (Nat.zero_lt_of_lt hℓ) i) :
    {D : Set (MultisetPerm k ℓ) |
      ∃ v ∉ MultisetPerm.firstEntrySet k ℓ hk (Nat.zero_lt_of_lt hℓ) i,
        D = domEllSet (starTranspositionGraph k ℓ)
          (MultisetPerm.firstEntrySet k ℓ hk (Nat.zero_lt_of_lt hℓ) i) v ∧
        u ∈ D}.ncard = (k - 1) * ℓ := by
  have hℓpos : 0 < ℓ := Nat.zero_lt_of_lt hℓ
  have hcode := isEllPerfectCode_firstEntrySet hk hℓpos i
  let f : MultisetPerm k ℓ → Set (MultisetPerm k ℓ) :=
    fun v ↦ domEllSet (starTranspositionGraph k ℓ) (MultisetPerm.firstEntrySet k ℓ hk hℓpos i) v
  have hsetEq :
      {D : Set (MultisetPerm k ℓ) |
        ∃ v ∉ MultisetPerm.firstEntrySet k ℓ hk hℓpos i, D = f v ∧ u ∈ D} =
        f '' (starTranspositionGraph k ℓ).neighborSet u := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_neighborSet, f]
    constructor
    · rintro ⟨v, _, rfl, _, hadj⟩
      exact ⟨v, hadj.symm, rfl⟩
    · rintro ⟨v, hadj, rfl⟩
      have hv_not : v ∉ MultisetPerm.firstEntrySet k ℓ hk hℓpos i := by
        rw [MultisetPerm.mem_firstEntrySet_iff]
        rw [starTranspositionGraph_adj_iff hk hℓpos] at hadj
        obtain ⟨j, _, hne, rfl⟩ := hadj
        rw [MultisetPerm.swapZero_apply_zeroFin]
        have hui : u (MultisetPerm.zeroFin hk hℓpos) = i := hu
        exact fun h ↦ hne (hui.trans h.symm)
      exact ⟨v, hv_not, rfl, hu, hadj.symm⟩
  have hinj :
      Set.InjOn f ((starTranspositionGraph k ℓ).neighborSet u : Set (MultisetPerm k ℓ)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁_not : v₁ ∉ MultisetPerm.firstEntrySet k ℓ hk hℓpos i := by
      rw [mem_neighborSet, starTranspositionGraph_adj_iff hk hℓpos] at hv₁
      obtain ⟨j, _, hne, rfl⟩ := hv₁
      rw [MultisetPerm.mem_firstEntrySet_iff, MultisetPerm.swapZero_apply_zeroFin]
      have hui : u (MultisetPerm.zeroFin hk hℓpos) = i := hu
      exact fun h ↦ hne (hui.trans h.symm)
    have hadj_all : ∀ w ∈ f v₁, (starTranspositionGraph k ℓ).Adj w v₂ := by
      intro w hw
      rw [heq] at hw
      exact (mem_domEllSet_iff.mp hw).2.symm
    exact (hcode.eq_of_forall_adj_domEllSet hℓ hv₁_not hadj_all).symm
  rw [hsetEq, hinj.ncard_image, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    card_neighborSet_eq_degree]
  exact isRegularOfDegree_starTranspositionGraph hk hℓpos u

/-- For `v ∉ firstEntrySet k ℓ hk hℓ i`, the induced subgraph on `{v} ∪ S_i^k(v)` in
$ST_k^\ell$ is isomorphic to the complete bipartite graph $K_{1,\ell}$. -/
noncomputable def induceInsertDomEllSetIsoCompleteBipartite {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (i : Fin k) {v : MultisetPerm k ℓ} (hv : v ∉ MultisetPerm.firstEntrySet k ℓ hk hℓ i) :
    (starTranspositionGraph k ℓ).induce
        (insert v (domEllSet (starTranspositionGraph k ℓ)
          (MultisetPerm.firstEntrySet k ℓ hk hℓ i) v)) ≃g
      completeBipartiteGraph Unit (Fin ℓ) := by
  let S := MultisetPerm.firstEntrySet k ℓ hk hℓ i
  let D := domEllSet (starTranspositionGraph k ℓ) S v
  let U := insert v D
  let J := {j : Fin (k * ℓ) // v j = i}
  have hJcard : Fintype.card J = ℓ := by
    rw [Fintype.card_subtype]
    exact v.card_filter_coe_eq i
  let e : J ≃ Fin ℓ := Fintype.equivFinOfCardEq hJcard
  have hv0 : v (MultisetPerm.zeroFin hk hℓ) ≠ i := hv
  have hmemD : ∀ j : J, v.swapZero hk hℓ j.1 ∈ D := by
    intro j
    dsimp only [D, S]
    rw [domEllSet_firstEntrySet_eq_image hk hℓ i hv]
    exact ⟨j.1, j.2, rfl⟩
  let f : Unit ⊕ Fin ℓ → U
    | Sum.inl () => ⟨v, Set.mem_insert v D⟩
    | Sum.inr r => ⟨v.swapZero hk hℓ (e.symm r).1, Set.mem_insert_of_mem v (hmemD (e.symm r))⟩
  have hinj : Function.Injective f := by
    intro a b hab
    rcases a with ⟨⟩ | r₁ <;> rcases b with ⟨⟩ | r₂
    · rfl
    · exfalso
      have h0 := congrArg (fun x : U ↦ x.1 (MultisetPerm.zeroFin hk hℓ)) hab
      simp only [f, MultisetPerm.swapZero_apply_zeroFin] at h0
      exact hv0 (h0.trans (e.symm r₂).2)
    · exfalso
      have h0 := congrArg (fun x : U ↦ x.1 (MultisetPerm.zeroFin hk hℓ)) hab
      simp only [f, MultisetPerm.swapZero_apply_zeroFin] at h0
      exact hv0 (h0.symm.trans (e.symm r₁).2)
    · have heq : v.swapZero hk hℓ (e.symm r₁).1 = v.swapZero hk hℓ (e.symm r₂).1 :=
        congrArg Subtype.val hab
      have hj : (e.symm r₁).1 = (e.symm r₂).1 := starTranspositionGraph_unique_index hk hℓ
        (fun h ↦ hv0 (h.trans (e.symm r₁).2)) (fun h ↦ hv0 (h.trans (e.symm r₂).2)) heq
      exact congrArg Sum.inr (e.symm.injective (Subtype.ext hj))
  have hsurj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    rcases Set.mem_insert_iff.mp hu with rfl | huD
    · exact ⟨Sum.inl (), rfl⟩
    · dsimp only [D, S] at huD
      rw [domEllSet_firstEntrySet_eq_image hk hℓ i hv] at huD
      obtain ⟨j, hj, rfl⟩ := huD
      exact ⟨Sum.inr (e ⟨j, hj⟩), Subtype.ext (by simp [f])⟩
  refine (RelIso.ofSurjective ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩ ?_).symm
  · intro a b
    change (starTranspositionGraph k ℓ).Adj (f a).1 (f b).1 ↔
      (completeBipartiteGraph Unit (Fin ℓ)).Adj a b
    rcases a with ⟨⟩ | r₁ <;> rcases b with ⟨⟩ | r₂
    · simp [f]
    · simp only [f, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr,
        Sum.isRight_inl, Sum.isLeft_inr, and_self, Bool.false_eq_true, or_false, iff_true]
      exact starTranspositionGraph_adj_swapZero hk hℓ v (fun h ↦ hv0 (h.trans (e.symm r₂).2))
    · simp only [f, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inl,
        Sum.isRight_inr, Sum.isLeft_inl, and_self, Bool.false_eq_true, false_or, iff_true]
      exact (starTranspositionGraph_adj_swapZero hk hℓ v
        (fun h ↦ hv0 (h.trans (e.symm r₁).2))).symm
    · exact iff_of_false
        (fun hadj ↦ (isIndepSet_domEllSet_firstEntrySet hk hℓ i v)
          (hmemD (e.symm r₁)) (hmemD (e.symm r₂)) hadj.ne hadj)
        (by simp)
  · exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).surjective

/-- The directed edge star centered at `v ∉ firstEntrySet k ℓ hk hℓ i` with leaves in
`domEllSet (starTranspositionGraph k ℓ) (firstEntrySet k ℓ hk hℓ i) v`, representing a copy of
$K_{1,\ell}$ in the doubled multigraph $2ST_k^\ell$. -/
def firstEntryDartStar {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (i : Fin k)
    (v : MultisetPerm k ℓ) : Set (MultisetPerm k ℓ × MultisetPerm k ℓ) :=
  {p | p.2 = v ∧ p.1 ∈ domEllSet (starTranspositionGraph k ℓ)
    (MultisetPerm.firstEntrySet k ℓ hk hℓ i) v}

/-- Edge partition of the doubled multigraph $2ST_k^\ell$ (modeled by directed darts
`{p : MultisetPerm k ℓ × MultisetPerm k ℓ | (starTranspositionGraph k ℓ).Adj p.1 p.2}`): each
$K_{1,\ell}$ star `firstEntryDartStar hk hℓ i v` (`i : Fin k`, `v ∉ S_i^k`) has cardinality `ℓ`,
and they partition all darts of $ST_k^\ell$. -/
theorem starTwoMultigraphEdgePartition {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    let idx := {q : Fin k × MultisetPerm k ℓ // q.2 ∉ MultisetPerm.firstEntrySet k ℓ hk hℓ q.1}
    (Set.univ : Set idx).PairwiseDisjoint (fun q ↦ firstEntryDartStar hk hℓ q.1.1 q.1.2) ∧
      (⋃ q : idx, firstEntryDartStar hk hℓ q.1.1 q.1.2) =
        {p : MultisetPerm k ℓ × MultisetPerm k ℓ | (starTranspositionGraph k ℓ).Adj p.1 p.2} ∧
      ∀ q : idx, (firstEntryDartStar hk hℓ q.1.1 q.1.2).ncard = ℓ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨i₁, v₁⟩, hv₁⟩ _ ⟨⟨i₂, v₂⟩, hv₂⟩ _ hne
    refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨rfl, hu₁, _⟩ := hp₁
    obtain ⟨hv_eq, hu₂, _⟩ := hp₂
    have hi_eq : i₁ = i₂ := hu₁.symm.trans hu₂
    subst hi_eq hv_eq
    rfl
  · ext ⟨u, v⟩
    simp only [Set.mem_iUnion, firstEntryDartStar, Set.mem_ofPred_eq, mem_domEllSet_iff,
      MultisetPerm.mem_firstEntrySet_iff]
    constructor
    · rintro ⟨⟨⟨i, v'⟩, _⟩, rfl, _, hadj⟩
      exact hadj.symm
    · intro hadj
      have hadj' := hadj
      rw [starTranspositionGraph_adj_iff hk hℓ] at hadj'
      obtain ⟨j, _, hne, rfl⟩ := hadj'
      refine ⟨⟨⟨u (MultisetPerm.zeroFin hk hℓ), u.swapZero hk hℓ j⟩, ?_⟩, rfl, rfl, hadj.symm⟩
      rw [MultisetPerm.mem_firstEntrySet_iff, MultisetPerm.swapZero_apply_zeroFin]
      exact hne.symm
  · rintro ⟨⟨i, v⟩, hv⟩
    have hbij : firstEntryDartStar hk hℓ i v =
        (fun u : MultisetPerm k ℓ ↦ (u, v)) ''
          domEllSet (starTranspositionGraph k ℓ) (MultisetPerm.firstEntrySet k ℓ hk hℓ i) v := by
      ext ⟨u, w⟩
      simp only [firstEntryDartStar, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨hw, hu⟩ ↦ ⟨u, hu, rfl, hw.symm⟩, fun ⟨u', hu', h1, h2⟩ ↦ ⟨h2.symm, h1 ▸ hu'⟩⟩
    rw [hbij, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.1)]
    exact (isEllPerfectCode_firstEntrySet hk hℓ i).ncard_domEllSet_eq hv

/-- When `k = 2`, each first-entry subset `firstEntrySet 2 ℓ hk hℓ i` (`i : Fin 2`) partitions
the undirected edge set `(starTranspositionGraph 2 ℓ).edgeSet` into `K_{1,ℓ}` stars centered at
vertices outside `firstEntrySet 2 ℓ hk hℓ i`. -/
theorem starTwoSymbolEdgePartition {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin 2) :
    let S := MultisetPerm.firstEntrySet 2 ℓ (by decide) hℓ i
    let starEdges : MultisetPerm 2 ℓ → Set (Sym2 (MultisetPerm 2 ℓ)) :=
      fun v ↦ (fun u ↦ s(u, v)) '' domEllSet (starTranspositionGraph 2 ℓ) S v
    (Sᶜ).PairwiseDisjoint starEdges ∧
      (⋃ v ∈ Sᶜ, starEdges v) = (starTranspositionGraph 2 ℓ).edgeSet ∧
      ∀ v ∈ Sᶜ, (starEdges v).ncard = ℓ := by
  dsimp only
  have hk : (0 : ℕ) < 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ hne
    refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
    obtain ⟨u₁, hu₁, rfl⟩ := he₁
    obtain ⟨u₂, hu₂, heq⟩ := he₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · rfl
    · exfalso
      exact hv₁ (mem_domEllSet_iff.mp hu₂).1
  · ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_image, mem_domEllSet_iff,
      mem_edgeSet]
    constructor
    · rintro ⟨v, _, u, ⟨_, hadj⟩, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj.symm
      · exact hadj
    · intro hadj
      have hadj' := hadj
      rw [starTranspositionGraph_adj_iff hk hℓ] at hadj'
      obtain ⟨j, _, hne, rfl⟩ := hadj'
      by_cases ha : a ∈ MultisetPerm.firstEntrySet 2 ℓ hk hℓ i
      · have hb : a.swapZero hk hℓ j ∉ MultisetPerm.firstEntrySet 2 ℓ hk hℓ i := by
          rw [MultisetPerm.mem_firstEntrySet_iff, MultisetPerm.swapZero_apply_zeroFin]
          have hai : a (MultisetPerm.zeroFin hk hℓ) = i := ha
          exact fun h ↦ hne (hai.trans h.symm)
        exact ⟨a.swapZero hk hℓ j, hb, a, ⟨ha, hadj.symm⟩, rfl⟩
      · have hb : a.swapZero hk hℓ j ∈ MultisetPerm.firstEntrySet 2 ℓ hk hℓ i := by
          rw [MultisetPerm.mem_firstEntrySet_iff, MultisetPerm.swapZero_apply_zeroFin]
          have hai : a (MultisetPerm.zeroFin hk hℓ) ≠ i := ha
          fin_cases i
          · have h0 := (a (MultisetPerm.zeroFin hk hℓ)).isLt
            have hj := (a j).isLt
            have hai' : (a (MultisetPerm.zeroFin hk hℓ)).val ≠ 0 := fun h ↦ hai (Fin.ext h)
            have hne' : (a (MultisetPerm.zeroFin hk hℓ)).val ≠ (a j).val :=
              fun h ↦ hne (Fin.ext h)
            exact Fin.ext (by omega)
          · have h0 := (a (MultisetPerm.zeroFin hk hℓ)).isLt
            have hj := (a j).isLt
            have hai' : (a (MultisetPerm.zeroFin hk hℓ)).val ≠ 1 := fun h ↦ hai (Fin.ext h)
            have hne' : (a (MultisetPerm.zeroFin hk hℓ)).val ≠ (a j).val :=
              fun h ↦ hne (Fin.ext h)
            exact Fin.ext (by omega)
        exact ⟨a, ha, a.swapZero hk hℓ j, ⟨hb, hadj⟩, Sym2.eq_swap⟩
  · intro v hv
    have hinj : Set.InjOn (fun u ↦ s(u, v))
        (domEllSet (starTranspositionGraph 2 ℓ) (MultisetPerm.firstEntrySet 2 ℓ hk hℓ i) v) := by
      intro u₁ _ u₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · rfl
      · rfl
    rw [hinj.ncard_image]
    exact (isEllPerfectCode_firstEntrySet hk hℓ i).ncard_domEllSet_eq hv

end StarEdgePartition

/-! ### 3. Concrete Witnesses: $ST_2^2 \cong C_6$, Desargues Graph $ST_2^3$, and $ST_3^2$ -/

section ConcreteStarGraphs

/-- Construct a `2`-set permutation on `Fin 2` from four explicit coordinates satisfying exact
count `2` per symbol. -/
def wordTwoTwo (a b c d : Fin 2)
    (h : (Finset.univ.filter fun j : Fin (2 * 2) ↦ ![a, b, c, d] j = 0).card = 2 ∧
         (Finset.univ.filter fun j : Fin (2 * 2) ↦ ![a, b, c, d] j = 1).card = 2) :
    MultisetPerm 2 2 where
  toFun := ![a, b, c, d]
  card_filter_eq i := by
    fin_cases i
    · exact h.1
    · exact h.2

/-- Explicit enumeration `(0011, 1001, 0101, 1100, 0110, 1010)` of the `6`-cycle $ST_2^2$. -/
def cycleSixToMultisetTwoTwo : Fin 6 → MultisetPerm 2 2
  | ⟨0, _⟩ => wordTwoTwo 0 0 1 1 ⟨by decide, by decide⟩
  | ⟨1, _⟩ => wordTwoTwo 1 0 0 1 ⟨by decide, by decide⟩
  | ⟨2, _⟩ => wordTwoTwo 0 1 0 1 ⟨by decide, by decide⟩
  | ⟨3, _⟩ => wordTwoTwo 1 1 0 0 ⟨by decide, by decide⟩
  | ⟨4, _⟩ => wordTwoTwo 0 1 1 0 ⟨by decide, by decide⟩
  | ⟨5, _⟩ => wordTwoTwo 1 0 1 0 ⟨by decide, by decide⟩

/-- Explicit inverse map from `MultisetPerm 2 2` to `Fin 6` along `cycleSixToMultisetTwoTwo`. -/
def multisetTwoTwoToCycleSix (v : MultisetPerm 2 2) : Fin 6 :=
  if v = cycleSixToMultisetTwoTwo 0 then 0
  else if v = cycleSixToMultisetTwoTwo 1 then 1
  else if v = cycleSixToMultisetTwoTwo 2 then 2
  else if v = cycleSixToMultisetTwoTwo 3 then 3
  else if v = cycleSixToMultisetTwoTwo 4 then 4
  else 5

/-- Explicit graph isomorphism `cycleGraph 6 ≃g starTranspositionGraph 2 2` along the 6-cycle
`(0011, 1001, 0101, 1100, 0110, 1010)` from Section 3 of `te021026.tex`. -/
def starTranspositionTwoTwoEquivCycleSix :
    cycleGraph 6 ≃g starTranspositionGraph 2 2 where
  toFun := cycleSixToMultisetTwoTwo
  invFun := multisetTwoTwoToCycleSix
  left_inv x := by
    fin_cases x <;> decide
  right_inv v := by
    have hcard : Fintype.card (MultisetPerm 2 2) = 6 := MultisetPerm.card_multisetPerm_two_two
    have hinj : Function.Injective cycleSixToMultisetTwoTwo := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
    have hbij : Function.Bijective cycleSixToMultisetTwoTwo :=
      (Fintype.bijective_iff_injective_and_card cycleSixToMultisetTwoTwo).mpr
        ⟨hinj, by simp [hcard]⟩
    obtain ⟨x, rfl⟩ := hbij.2 v
    have hl : multisetTwoTwoToCycleSix (cycleSixToMultisetTwoTwo x) = x := by
      fin_cases x <;> decide
    rw [hl]
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> decide

/-- The Desargues graph $ST_2^3$ has `20` vertices. -/
theorem card_multisetPerm_two_three : Fintype.card (MultisetPerm 2 3) = 20 := by
  rw [MultisetPerm.card_multisetPerm]
  norm_num [Nat.factorial]

/-- The Desargues graph $ST_2^3$ is `3`-regular. -/
theorem isRegularOfDegree_starTransposition_two_three :
    (starTranspositionGraph 2 3).IsRegularOfDegree 3 :=
  isRegularOfDegree_starTranspositionGraph (by decide) (by decide)

/-- The multiset star transposition graph $ST_3^2$ is `4`-regular. -/
theorem isRegularOfDegree_starTransposition_three_two :
    (starTranspositionGraph 3 2).IsRegularOfDegree 4 :=
  isRegularOfDegree_starTranspositionGraph (by decide) (by decide)

/-- Counterexample in $ST_3^2$ to the `k * ℓ - 1` count stated in Corollary 4 of `te021026.tex`:
`canonicalWord 3 2` belongs to $S_0^3$, and lies in `(3 - 1) * 2 = 4` distinct $D^2$-sets with
respect to $S_0^3$, rather than `3 * 2 - 1 = 5`. -/
theorem not_ncard_domEllSet_three_two_eq_five :
    {D : Set (MultisetPerm 3 2) |
      ∃ v ∉ MultisetPerm.firstEntrySet 3 2 (by decide) (by decide) 0,
        D = domEllSet (starTranspositionGraph 3 2)
          (MultisetPerm.firstEntrySet 3 2 (by decide) (by decide) 0) v ∧
        MultisetPerm.canonicalWord 3 2 (by decide) ∈ D}.ncard ≠ 3 * 2 - 1 := by
  have hmem : MultisetPerm.canonicalWord 3 2 (by decide) ∈
      MultisetPerm.firstEntrySet 3 2 (by decide) (by decide) 0 := by
    rw [MultisetPerm.mem_firstEntrySet_iff]
    decide
  rw [ncard_domEllSet_firstEntrySet_mem (by decide) (by decide) 0 hmem]
  decide

end ConcreteStarGraphs

end Papers.arxiv_2602_09965
