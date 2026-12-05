module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28083/README.md.
-/

public import Papers.arxiv_2608_28083.BlockCovers

import Mathlib.Data.Finset.Max

/-!
# Block Graphs, `CI`-Matchings, and Cycles with Whiskers

This module formalizes the second and fourth parts of Section 5 (`Block.tex`, lines 162–204 and
313–335) of `arXiv:2608.28083`:
- **Block forests** (`IsBlockForest`): graphs every block of which is a clique (equivalently
  every connected component is a block graph), closed under induced subgraphs and containing all
  acyclic graphs (`IsAcyclic.isBlockForest`).
- **Remark `\label{rem:Lmax}` and Proposition `\label{pro:ci_bG}`**: every finite block forest
  (and in particular every finite block graph) satisfies
  `∃ P, 2 * P.aVal + P.bVal = 2 * |V| - b(G)` and for every $L$-maximal `CI`-matching `P`, admits
  a maximum clique matching `Q` of size `b(G)` satisfying $V(B_P) \subseteq V(Q)$ and
  $V(G) \setminus V(Q) \subseteq A_P$. Moreover, there is an $L$-maximal reduced `CI`-matching
  covering all free vertices such that every uncovered vertex has at least two neighbors in $A_P$.
- **Theorem `\label{the:blockgraph}`**: every finite block forest / block graph `G` satisfies
  $v_G(k) = (2|V| - b(G))(k - 1)$ for $1 \le k$ and $c_G(\mathfrak{m}) = 2|V| - b(G)$.
- **Cycles with whiskers (`\label{thm:2cycleswithwhiskers}`)**: deleting one whisker $\{u, v\}$
  attached to the cycle turns a cycle with whiskers (`IsCycleWithWhiskers G C`) into an acyclic
  graph (`isAcyclic_induce_compl_whisker_of_isCycleWithWhiskers`), yielding
  $v_G(k) = (2|V| - b(G))(k - 1)$ and $c_G(\mathfrak{m}) = 2|V| - b(G)$.

## Source correspondence

- `Block.tex` (lines 162–168, `\label{rem:Lmax}`): `cimatching_swap_unique_neighbor_A`,
  `exists_isLMaximal_remLMax`.
- `Block.tex` (lines 169–195, `\label{pro:ci_bG}`):
  `exists_isLMaximal_eq_two_mul_card_sub_cliqueMatchingNumber`,
  `exists_cliqueMatching_of_isLMaximal_of_isBlockForest`,
  `exists_cliqueMatching_of_isLMaximal_of_isBlockGraph`.
- `Block.tex` (lines 196–204, `\label{the:blockgraph}`): `diagNu_of_isBlockForest`,
  `diagFThreshold_of_isBlockForest`, `diagNu_of_isBlockGraph`, `diagFThreshold_of_isBlockGraph`.
- `Block.tex` (lines 313–334, `\label{thm:2cycleswithwhiskers}`): `IsCycleWithWhiskers`,
  `isAcyclic_induce_compl_whisker_of_isCycleWithWhiskers`, `diagNu_of_isCycleWithWhiskers`,
  `diagFThreshold_of_isCycleWithWhiskers`.

## Notes

- `Block.tex` (line 166, `\label{rem:Lmax}`(2)): when $N(v) \cap A_P = \{w\}$ is a singleton on a
  non-reduced $L$-maximal `CI`-matching (e.g. $P = (\{0, 3\}, \varnothing)$ on $P_4$), choosing a
  reduced $L$-maximal `CI`-matching (`exists_isLMaximal_remLMax`) ensures two distinct neighbors
  in $A_P$.
-/

public section

namespace Papers.arxiv_2608_28083

/-! ### 1. Block Forests and Graph-Isomorphism Helpers -/

section BlockForests

/-- A simple graph `G` is a *block forest* if every block (`SimpleGraph.IsBlock`) of `G` is a
clique (equivalently every connected component is a block graph). -/
@[expose] def IsBlockForest {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ B : Set V, G.IsBlock B → G.IsClique B

theorem isBlockForest_def {V : Type*} (G : SimpleGraph V) :
    IsBlockForest G ↔ ∀ B : Set V, G.IsBlock B → G.IsClique B := Iff.rfl

@[simp, grind =]
theorem isBlockForest_iff {V : Type*} (G : SimpleGraph V) :
    IsBlockForest G ↔ ∀ B : Set V, G.IsBlock B → G.IsClique B := Iff.rfl

theorem IsBlockForest.isClique_of_isBlock {V : Type*} {G : SimpleGraph V} (hG : IsBlockForest G)
    {B : Set V} (hB : G.IsBlock B) : G.IsClique B :=
  hG B hB

theorem isBlockGraph_iff_connected_and_isBlockForest {V : Type*} (G : SimpleGraph V) :
    IsBlockGraph G ↔ G.Connected ∧ IsBlockForest G :=
  Iff.rfl

theorem isBlockForest_of_isBlockGraph {V : Type*} {G : SimpleGraph V}
    (hG : IsBlockGraph G) : IsBlockForest G :=
  fun _ hB ↦ hG.isClique_of_isBlock hB

/-- `IsBlockForest` is hereditary under taking induced subgraphs. -/
theorem IsBlockForest.induce {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsBlockForest G)
    (S : Set V) : IsBlockForest (G.induce S) :=
  isBlock_isClique_induce hG S

/-- Every acyclic simple graph (forest or tree) is a block forest. -/
theorem IsAcyclic.isBlockForest {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    IsBlockForest G := by
  intro B hB
  by_cases hsub : B.Subsingleton
  · exact hsub.pairwise _
  · obtain ⟨u, v, hadj, rfl⟩ :=
      hG.exists_adj_pair_of_isBlock hB (Set.not_subsingleton_iff.mp hsub)
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · rw [Set.mem_singleton_iff.mp hy]; exact hadj
    · rw [Set.mem_singleton_iff.mp hx]; exact hadj.symm
    · exact (hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim

/-- `IsBlockForest` is invariant under graph isomorphism. -/
theorem IsBlockForest.iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsBlockForest H ↔ IsBlockForest G := by
  constructor
  · intro hH B hB x hx y hy hxy
    have hcl := hH (e '' B) (e.isBlock_image_iff.mpr hB)
    exact e.map_adj_iff.mp (hcl (Set.mem_image_of_mem e hx) (Set.mem_image_of_mem e hy)
      (e.injective.ne hxy))
  · intro hG C hC x hx y hy hxy
    have hcl := hG (e.symm '' C) (e.symm.isBlock_image_iff.mpr hC)
    exact e.symm.map_adj_iff.mp (hcl (Set.mem_image_of_mem e.symm hx)
      (Set.mem_image_of_mem e.symm hy) (e.symm.injective.ne hxy))

private theorem iso_cliqueMatchingNumber_le {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    cliqueMatchingNumber G ≤ cliqueMatchingNumber H := by
  classical
  obtain ⟨Q, hQ, hQc⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  let emb : V ↪ W := ⟨e, e.injective⟩
  have hQ' := hQ.map e.toHom e.injective
  have hsz : cliqueMatchingSize (Q.image (Finset.map emb)) = cliqueMatchingNumber G :=
    (cliqueMatchingSize_image_map hQ.2).trans hQc
  exact hsz ▸ cliqueMatchingSize_le_cliqueMatchingNumber hQ'

private theorem iso_cliqueMatchingNumber_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    cliqueMatchingNumber G = cliqueMatchingNumber H :=
  le_antisymm (iso_cliqueMatchingNumber_le e) (iso_cliqueMatchingNumber_le e.symm)

private theorem card_compl_pair {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    [Fintype ({u, v}ᶜ : Set V)] :
    Fintype.card ({u, v}ᶜ : Set V) + 2 = Fintype.card V := by
  classical
  have h1 : Fintype.card ({u, v}ᶜ : Set V) = (Finset.univ \ ({u, v} : Finset V)).card := by
    rw [Fintype.card_of_subtype (Finset.univ \ ({u, v} : Finset V)) (fun x ↦ by simp)]
  have h2 : (Finset.univ \ ({u, v} : Finset V)).card + ({u, v} : Finset V).card =
      Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  rw [h1, ← h2, Finset.card_pair huv]

private theorem isClique_pair_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : G.IsClique (({u, v} : Finset V) : Set V) := by
  intro x hx y hy hxy
  rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [(hxy rfl).elim, hadj, hadj.symm, (hxy rfl).elim]

private theorem two_mul_aVal_add_bVal_le_two_mul_card_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : CIMatching G) :
    2 * P.aVal + P.bVal ≤ 2 * Fintype.card V - cliqueMatchingNumber G := by
  obtain ⟨Q, hQ, hQc⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  have hlow := two_mul_aVal_add_bVal_mul_pred_le_diagNu P ℝ (by decide : 1 ≤ 2)
  have hup := diagNu_le_two_mul_card_sub_bVal (CIMatching.ofCliqueMatching G hQ) ℝ
    (by decide : 1 ≤ 2)
  have hQb : (CIMatching.ofCliqueMatching G hQ).bVal = cliqueMatchingNumber G := hQc
  rw [hQb] at hup
  omega

end BlockForests

/-! ### 2. `CI`-Matchings and Clique Matchings in Block Forests (`\label{pro:ci_bG}`) -/

section BlockForestCIMatchings

private theorem ciMatching_of_isEmpty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h0 : Fintype.card V = 0) :
    (∃ P : CIMatching G, 2 * P.aVal + P.bVal = 2 * Fintype.card V - cliqueMatchingNumber G) ∧
      (∀ P : CIMatching G, P.IsLMaximal → ∃ Q : Finset (Finset V),
        IsCliqueMatching G Q ∧ cliqueMatchingSize Q = cliqueMatchingNumber G ∧
        cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q ∧
        ∀ x : V, x ∉ cliqueMatchingVerts Q → x ∈ P.A) := by
  have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
  have hb0 : cliqueMatchingNumber G = 0 :=
    Nat.le_zero.mp (h0 ▸ cliqueMatchingNumber_le_card G)
  have ha0 : (CIMatching.empty G).aVal = 0 := rfl
  have hb0' : (CIMatching.empty G).bVal = 0 := by
    change cliqueMatchingSize (∅ : Finset (Finset V)) = 0
    exact cliqueMatchingSize_empty
  refine ⟨⟨CIMatching.empty G, by rw [ha0, hb0', h0, hb0]⟩, fun P _ ↦ ?_⟩
  exact ⟨∅, isCliqueMatching_empty G, by simp [hb0],
    fun x _ ↦ (hemp.false x).elim, fun x _ ↦ (hemp.false x).elim⟩

private theorem ciMatching_of_card_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h1 : Fintype.card V = 1) :
    (∃ P : CIMatching G, 2 * P.aVal + P.bVal = 2 * Fintype.card V - cliqueMatchingNumber G) ∧
      (∀ P : CIMatching G, P.IsLMaximal → ∃ Q : Finset (Finset V),
        IsCliqueMatching G Q ∧ cliqueMatchingSize Q = cliqueMatchingNumber G ∧
        cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q ∧
        ∀ x : V, x ∉ cliqueMatchingVerts Q → x ∈ P.A) := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hb0 : cliqueMatchingNumber G = 0 := by
    obtain ⟨Q, hQ, hQc⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
    by_contra hne
    have hpos : 0 < cliqueMatchingSize Q := Nat.pos_of_ne_zero (hQc ▸ hne)
    change 0 < (cliqueMatchingVerts Q).card at hpos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    obtain ⟨C, hC, _⟩ := mem_cliqueMatchingVerts.mp hv
    have hC_le : C.card ≤ 1 := (Finset.card_le_univ C).trans h1.le
    have hC_ge := hQ.two_le_card hC
    omega
  have hind : G.IsIndepSet ((Finset.univ : Finset V) : Set V) := fun x _ y _ hxy ↦
    (hxy (Subsingleton.elim x y)).elim
  let P₀ := CIMatching.ofIndepSet G hind
  have hP0a : P₀.aVal = 1 := by
    change (Finset.univ : Finset V).card = 1; rw [Finset.card_univ, h1]
  have hP0b : P₀.bVal = 0 := by simp [P₀]
  refine ⟨⟨P₀, by rw [hP0a, hP0b, h1, hb0]⟩, fun P hL ↦ ?_⟩
  have hL0 := (CIMatching.isLMaximal_iff.mp hL) P₀
  rw [hP0a, hP0b] at hL0
  have hPb0 : P.bVal = 0 := by
    have hle : P.bVal ≤ cliqueMatchingNumber G :=
      cliqueMatchingSize_le_cliqueMatchingNumber P.cliqueMatching
    omega
  have hPa1 : P.aVal = 1 := by have := P.aVal_add_bVal_le_card; omega
  have hPA_univ : P.A = Finset.univ := Finset.eq_univ_of_card P.A (by rw [h1]; exact hPa1)
  have hPB_emp : cliqueMatchingVerts P.B = ∅ :=
    Finset.card_eq_zero.mp (by change P.bVal = 0 at hPb0; exact hPb0)
  refine ⟨∅, isCliqueMatching_empty G, by simp [hb0], ?_, ?_⟩
  · rw [hPB_emp]; exact Finset.empty_subset _
  · intro x _; rw [hPA_univ]; exact Finset.mem_univ x

private theorem ciMatching_of_whiskerFree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V) (hwf : IsWhiskerFree G) :
    (∃ P : CIMatching G, 2 * P.aVal + P.bVal = 2 * Fintype.card V - cliqueMatchingNumber G) ∧
      (∀ P : CIMatching G, P.IsLMaximal → ∃ Q : Finset (Finset V),
        IsCliqueMatching G Q ∧ cliqueMatchingSize Q = cliqueMatchingNumber G ∧
        cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q ∧
        ∀ x : V, x ∉ cliqueMatchingVerts Q → x ∈ P.A) := by
  have hb : cliqueMatchingNumber G = Fintype.card V :=
    cliqueMatchingNumber_eq_card_of_isBlockGraph_whiskerFree hG hcard hwf
  obtain ⟨Q, hQ, hQc⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  have hQ_univ : cliqueMatchingVerts Q = Finset.univ :=
    Finset.eq_univ_of_card _ (by change cliqueMatchingSize Q = Fintype.card V; exact hQc.trans hb)
  refine ⟨⟨CIMatching.ofCliqueMatching G hQ, by simp [hb, hQc]; omega⟩, fun P _ ↦ ?_⟩
  refine ⟨Q, hQ, hQc, ?_, ?_⟩
  · rw [hQ_univ]; exact Finset.subset_univ _
  · intro x hx; rw [hQ_univ] at hx; exact (hx (Finset.mem_univ x)).elim

private noncomputable def restrictCIMatching {V : Type*} {G : SimpleGraph V}
    (P : CIMatching G) (S : Set V) [DecidablePred (· ∈ S)] (B₀ : Finset (Finset V))
    (hB₀_sub : B₀ ⊆ P.B) (hS : ∀ K ∈ B₀, ∀ x ∈ K, x ∈ S) : CIMatching (G.induce S) :=
  let _ := Classical.decEq V
  { A := P.A.subtype (· ∈ S)
    B := B₀.image (Finset.subtype (· ∈ S))
    indep := fun a ha b hb hab hadj ↦
      P.indep (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
        (fun h ↦ hab (Subtype.ext h)) hadj
    cliqueMatching := by
      refine ⟨fun K' hK' ↦ ?_, fun K₁' h₁ K₂' h₂ hne ↦ ?_⟩
      · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
        refine ⟨fun a ha b hb hab ↦ (P.cliqueMatching.isClique (hB₀_sub hK))
          (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
          (fun h ↦ hab (Subtype.ext h)), ?_⟩
        rw [Finset.card_subtype, Finset.filter_true_of_mem (hS K hK)]
        exact P.cliqueMatching.two_le_card (hB₀_sub hK)
      · obtain ⟨K₁, h₁', rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨K₂, h₂', rfl⟩ := Finset.mem_image.mp h₂
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Finset.disjoint_left.mp
          (P.cliqueMatching.2 (hB₀_sub h₁') (hB₀_sub h₂') (fun h ↦ hne (by subst h; rfl)))
          (Finset.mem_subtype.mp hx₁) (Finset.mem_subtype.mp hx₂)
    no_edge := fun a ha b hb hadj ↦ by
      obtain ⟨K', hK', hbK'⟩ := mem_cliqueMatchingVerts.mp hb
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
      exact P.no_edge a.1 (Finset.mem_subtype.mp ha) b.1
        (mem_cliqueMatchingVerts.mpr ⟨K, hB₀_sub hK, Finset.mem_subtype.mp hbK'⟩) hadj }

private theorem restrictCIMatching_aVal {V : Type*} {G : SimpleGraph V}
    (P : CIMatching G) (S : Set V) [DecidablePred (· ∈ S)] (B₀ : Finset (Finset V))
    (hB₀_sub : B₀ ⊆ P.B) (hS : ∀ K ∈ B₀, ∀ x ∈ K, x ∈ S) :
    (restrictCIMatching P S B₀ hB₀_sub hS).aVal = (P.A.filter (· ∈ S)).card := by
  change (P.A.subtype (· ∈ S)).card = (P.A.filter (· ∈ S)).card
  exact Finset.card_subtype _ _

private theorem restrictCIMatching_bVal {V : Type*} {G : SimpleGraph V}
    (P : CIMatching G) (S : Set V) [DecidablePred (· ∈ S)] (B₀ : Finset (Finset V))
    (hB₀_sub : B₀ ⊆ P.B) (hS : ∀ K ∈ B₀, ∀ x ∈ K, x ∈ S) :
    (restrictCIMatching P S B₀ hB₀_sub hS).bVal = cliqueMatchingSize B₀ := by
  classical
  let R := restrictCIMatching P S B₀ hB₀_sub hS
  have hcard_eq : ∀ K ∈ B₀, (K.subtype (· ∈ S)).card = K.card := fun K hK ↦ by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (hS K hK)]
  have hinj : ∀ K₁ ∈ B₀, ∀ K₂ ∈ B₀,
      K₁.subtype (· ∈ S) = K₂.subtype (· ∈ S) → K₁ = K₂ := fun K₁ h₁ K₂ h₂ heq ↦
    Finset.ext fun x ↦
      ⟨fun hx ↦ Finset.mem_subtype.mp (heq ▸ Finset.mem_subtype.mpr hx :
          (⟨x, hS K₁ h₁ x hx⟩ : S) ∈ _),
       fun hx ↦ Finset.mem_subtype.mp (heq.symm ▸ Finset.mem_subtype.mpr hx :
          (⟨x, hS K₂ h₂ x hx⟩ : S) ∈ _)⟩
  change cliqueMatchingSize R.B = cliqueMatchingSize B₀
  have hB₀ : IsCliqueMatching G B₀ := P.cliqueMatching.subset hB₀_sub
  rw [cliqueMatchingSize_eq_sum R.cliqueMatching.2, cliqueMatchingSize_eq_sum hB₀.2]
  change ∑ K' ∈ B₀.image (Finset.subtype (· ∈ S)), K'.card = _
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl hcard_eq

private theorem ciMatching_of_disconn.{u} {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hpos : 0 < Fintype.card V) (hnconn : ¬ G.Connected)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsBlockForest H →
      (∃ P : CIMatching H, 2 * P.aVal + P.bVal = 2 * Fintype.card W - cliqueMatchingNumber H) ∧
        (∀ P : CIMatching H, P.IsLMaximal → ∃ Q : Finset (Finset W),
          IsCliqueMatching H Q ∧ cliqueMatchingSize Q = cliqueMatchingNumber H ∧
          cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q ∧
          ∀ x : W, x ∉ cliqueMatchingVerts Q → x ∈ P.A))
    (hforest : IsBlockForest G) :
    (∃ P : CIMatching G, 2 * P.aVal + P.bVal = 2 * Fintype.card V - cliqueMatchingNumber G) ∧
      (∀ P : CIMatching G, P.IsLMaximal → ∃ Q : Finset (Finset V),
        IsCliqueMatching G Q ∧ cliqueMatchingSize Q = cliqueMatchingNumber G ∧
        cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q ∧
        ∀ x : V, x ∉ cliqueMatchingVerts Q → x ∈ P.A) := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
  let C : Set V := (G.connectedComponentMk v₀).supp
  have hCne : C.Nonempty := ⟨v₀, SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mpr rfl⟩
  have hCcomp_ne : (Cᶜ : Set V).Nonempty := by
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hno
    apply hnconn
    have _ : Nonempty V := ⟨v₀⟩
    refine ⟨fun x y ↦ ?_⟩
    have hxC : x ∈ C := by rw [hno]; exact Set.mem_univ x
    have hyC : y ∈ C := by rw [hno]; exact Set.mem_univ y
    have hx : G.Reachable x v₀ :=
      SimpleGraph.ConnectedComponent.eq.mp
        ((SimpleGraph.ConnectedComponent.mem_supp_iff (G.connectedComponentMk v₀) x).mp hxC)
    have hy : G.Reachable v₀ y :=
      (SimpleGraph.ConnectedComponent.eq.mp
        ((SimpleGraph.ConnectedComponent.mem_supp_iff (G.connectedComponentMk v₀) y).mp hyC)).symm
    exact hx.trans hy
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (Cᶜ : Set V) := Fintype.ofFinite (Cᶜ : Set V)
  let G₁ := G.induce C
  let G₂ := G.induce (Cᶜ : Set V)
  let eFun : C ⊕ (Cᶜ : Set V) → V := Sum.elim Subtype.val Subtype.val
  have heBij : Function.Bijective eFun := ⟨by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change a.1 = b.1 at h; exact (b.2 (h ▸ a.2)).elim
    · change a.1 = b.1 at h; exact (a.2 (h.symm ▸ b.2)).elim
    · exact congrArg Sum.inr (Subtype.ext h), fun x ↦ by
    by_cases hx : x ∈ C
    exacts [⟨Sum.inl ⟨x, hx⟩, rfl⟩, ⟨Sum.inr ⟨x, hx⟩, rfl⟩]⟩
  have hno_cross : ∀ (a : C) (b : (Cᶜ : Set V)), ¬ G.Adj a.1 b.1 := by
    intro a b hadj
    have hCa := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp a.2
    have hCb : G.connectedComponentMk b.1 = G.connectedComponentMk v₀ :=
      (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hCa
    exact b.2 ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hCb)
  let eIso : (G₁ ⊕g G₂) ≃g G :=
    { toEquiv := Equiv.ofBijective eFun heBij
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · change G₁.Adj a b ↔ (G₁ ⊕g G₂).Adj (Sum.inl a) (Sum.inl b)
          exact SimpleGraph.sum_adj_inl.symm
        · refine ⟨fun h ↦ (hno_cross a b h).elim, fun h ↦ by cases h⟩
        · refine ⟨fun h ↦ (hno_cross b a h.symm).elim, fun h ↦ by cases h⟩
        · change G₂.Adj a b ↔ (G₁ ⊕g G₂).Adj (Sum.inr a) (Sum.inr b)
          exact SimpleGraph.sum_adj_inr.symm }
  have hcard_sum : Fintype.card C + Fintype.card (Cᶜ : Set V) = Fintype.card V := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr eIso.toEquiv
  have hpos1 : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨⟨hCne.some, hCne.some_mem⟩⟩
  have hpos2 : 0 < Fintype.card (Cᶜ : Set V) :=
    Fintype.card_pos_iff.mpr ⟨⟨hCcomp_ne.some, hCcomp_ne.some_mem⟩⟩
  have hb_sum : cliqueMatchingNumber G = cliqueMatchingNumber G₁ + cliqueMatchingNumber G₂ := by
    rw [← iso_cliqueMatchingNumber_eq eIso, cliqueMatchingNumber_sum]
  obtain ⟨⟨P₁₀, hP₁₀⟩, hIH₁⟩ := hIH G₁ (by omega) (hforest.induce C)
  obtain ⟨⟨P₂₀, hP₂₀⟩, hIH₂⟩ := hIH G₂ (by omega) (hforest.induce Cᶜ)
  let f₁ : G₁ →g G := (SimpleGraph.Embedding.induce C).toHom
  let f₂ : G₂ →g G := (SimpleGraph.Embedding.induce (Cᶜ : Set V)).toHom
  let emb₁ : C ↪ V := ⟨f₁, Subtype.coe_injective⟩
  let emb₂ : (Cᶜ : Set V) ↪ V := ⟨f₂, Subtype.coe_injective⟩
  let combine : CIMatching G₁ → CIMatching G₂ → CIMatching G := fun P₁ P₂ ↦
    { A := P₁.A.map emb₁ ∪ P₂.A.map emb₂
      B := P₁.B.image (Finset.map emb₁) ∪ P₂.B.image (Finset.map emb₂)
      indep := by
        intro x hx y hy hxy hadj
        rw [Finset.coe_union, Set.mem_union] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
          exact P₁.indep ha hb (fun h ↦ hxy (congrArg Subtype.val h)) hadj
        · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
          obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
          exact hno_cross a b hadj
        · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
          obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
          exact hno_cross b a hadj.symm
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
          exact P₂.indep ha hb (fun h ↦ hxy (congrArg Subtype.val h)) hadj
      cliqueMatching := by
        have hB₁ := P₁.cliqueMatching.map f₁ Subtype.coe_injective
        have hB₂ := P₂.cliqueMatching.map f₂ Subtype.coe_injective
        refine ⟨fun K hK ↦ (Finset.mem_union.mp hK).elim (hB₁.1 K) (hB₂.1 K),
          fun K₁ h₁ K₂ h₂ hne ↦ ?_⟩
        have hdisj_elem : ∀ K₁ ∈ P₁.B.image (Finset.map emb₁),
            ∀ K₂ ∈ P₂.B.image (Finset.map emb₂), Disjoint K₁ K₂ := fun K₁ h₁' K₂ h₂' ↦
          Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁'
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₂'
            obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
            obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx₂
            change b.1 = a.1 at hb; exact b.2 (hb ▸ a.2)
        rcases Finset.mem_union.mp h₁ with ha | ha <;> rcases Finset.mem_union.mp h₂ with hb | hb
        exacts [hB₁.2 ha hb hne, hdisj_elem K₁ ha K₂ hb,
          (hdisj_elem K₂ hb K₁ ha).symm, hB₂.2 ha hb hne]
      no_edge := by
        intro a ha b hb hadj
        rw [Finset.mem_union] at ha; rw [mem_cliqueMatchingVerts] at hb
        obtain ⟨K, hKB, hbK⟩ := hb
        rcases ha with ha | ha <;> rcases Finset.mem_union.mp hKB with hK | hK
        · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
          obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hbK
          exact P₁.no_edge a' ha' b' (mem_cliqueMatchingVerts.mpr ⟨K', hK', hb'⟩) hadj
        · obtain ⟨a', _, rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨K', _, rfl⟩ := Finset.mem_image.mp hK
          obtain ⟨b', _, rfl⟩ := Finset.mem_map.mp hbK
          exact hno_cross a' b' hadj
        · obtain ⟨a', _, rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨K', _, rfl⟩ := Finset.mem_image.mp hK
          obtain ⟨b', _, rfl⟩ := Finset.mem_map.mp hbK
          exact hno_cross b' a' hadj.symm
        · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
          obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hbK
          exact P₂.no_edge a' ha' b' (mem_cliqueMatchingVerts.mpr ⟨K', hK', hb'⟩) hadj }
  have hcombine_a : ∀ P₁ P₂, (combine P₁ P₂).aVal = P₁.aVal + P₂.aVal := fun P₁ P₂ ↦ by
    change (P₁.A.map emb₁ ∪ P₂.A.map emb₂).card = P₁.A.card + P₂.A.card
    have hdisj : Disjoint (P₁.A.map emb₁) (P₂.A.map emb₂) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
        change b.1 = a.1 at hb; exact b.2 (hb ▸ a.2)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hcombine_b : ∀ P₁ P₂, (combine P₁ P₂).bVal = P₁.bVal + P₂.bVal := fun P₁ P₂ ↦ by
    change cliqueMatchingSize (combine P₁ P₂).B =
      cliqueMatchingSize P₁.B + cliqueMatchingSize P₂.B
    have hdisj : Disjoint (P₁.B.image (Finset.map emb₁)) (P₂.B.image (Finset.map emb₂)) :=
      Finset.disjoint_left.mpr fun K h1 h2 ↦ by
        obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨K₂, _, heq⟩ := Finset.mem_image.mp h2
        obtain ⟨a, ha⟩ := Finset.card_pos.mp
          (lt_of_lt_of_le (by decide) (P₁.cliqueMatching.two_le_card hK₁))
        obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (heq ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        change b.1 = a.1 at hb; exact b.2 (hb ▸ a.2)
    have hB := (combine P₁ P₂).cliqueMatching
    have hB₁ := P₁.cliqueMatching.map f₁ Subtype.coe_injective
    have hB₂ := P₂.cliqueMatching.map f₂ Subtype.coe_injective
    rw [cliqueMatchingSize_eq_sum hB.2]
    change ∑ K ∈ P₁.B.image (Finset.map emb₁) ∪ P₂.B.image (Finset.map emb₂), K.card = _
    rw [Finset.sum_union hdisj, ← cliqueMatchingSize_eq_sum hB₁.2,
      ← cliqueMatchingSize_eq_sum hB₂.2, cliqueMatchingSize_image_map P₁.cliqueMatching.2,
      cliqueMatchingSize_image_map P₂.cliqueMatching.2]
  have hble1 : cliqueMatchingNumber G₁ ≤ Fintype.card C := cliqueMatchingNumber_le_card G₁
  have hble2 : cliqueMatchingNumber G₂ ≤ Fintype.card (Cᶜ : Set V) :=
    cliqueMatchingNumber_le_card G₂
  refine ⟨⟨combine P₁₀ P₂₀, ?_⟩, fun P hL ↦ ?_⟩
  · rw [hcombine_a, hcombine_b]; omega
  · have hK_split : ∀ K ∈ P.B, (∀ x ∈ K, x ∈ C) ∨ (∀ x ∈ K, x ∈ (Cᶜ : Set V)) := fun K hKB ↦ by
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
        (lt_of_lt_of_le (by decide) (P.cliqueMatching.two_le_card hKB))
      by_cases hxC : x₀ ∈ C
      · left; intro y hy; by_contra hyC
        exact hno_cross ⟨x₀, hxC⟩ ⟨y, hyC⟩
          ((P.cliqueMatching.isClique hKB) hx₀ hy (fun h : x₀ = y ↦ hyC (h ▸ hxC)))
      · right; intro y hy; by_contra hyC; rw [Set.mem_compl_iff, not_not] at hyC
        exact hno_cross ⟨y, hyC⟩ ⟨x₀, hxC⟩
          ((P.cliqueMatching.isClique hKB) hy hx₀ (fun h : y = x₀ ↦ hxC (h ▸ hyC)))
    let B₁ := P.B.filter fun K ↦ ∀ x ∈ K, x ∈ C
    let B₂ := P.B.filter fun K ↦ ∀ x ∈ K, x ∈ (Cᶜ : Set V)
    let P₁ : CIMatching G₁ :=
      restrictCIMatching P C B₁ (Finset.filter_subset _ _)
        (fun K hK ↦ (Finset.mem_filter.mp hK).2)
    let P₂ : CIMatching G₂ :=
      restrictCIMatching P (Cᶜ : Set V) B₂ (Finset.filter_subset _ _)
        (fun K hK ↦ (Finset.mem_filter.mp hK).2)
    have ha_sum : P₁.aVal + P₂.aVal = P.aVal := by
      rw [restrictCIMatching_aVal, restrictCIMatching_aVal]
      change (P.A.filter (· ∈ C)).card + (P.A.filter (· ∈ Cᶜ)).card = P.A.card
      simpa only [Set.mem_compl_iff] using
        Finset.card_filter_add_card_filter_not (s := P.A) (· ∈ C)
    have hb_sum_P : P₁.bVal + P₂.bVal = P.bVal := by
      rw [restrictCIMatching_bVal, restrictCIMatching_bVal]
      have hpart : B₁ ∪ B₂ = P.B := by
        ext K; simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter]; constructor
        · rintro (h | h); exacts [h.1, h.1]
        · intro hK; rcases hK_split K hK with h | h; exacts [Or.inl ⟨hK, h⟩, Or.inr ⟨hK, h⟩]
      have hdisjF : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun K h1 h2 ↦ by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp
          (lt_of_lt_of_le (by decide) (P.cliqueMatching.two_le_card (Finset.mem_filter.mp h1).1))
        exact (Finset.mem_filter.mp h2).2 x hx ((Finset.mem_filter.mp h1).2 x hx)
      have hb_eq : P.bVal = ∑ K ∈ P.B, K.card := cliqueMatchingSize_eq_sum P.cliqueMatching.2
      rw [cliqueMatchingSize_eq_sum (P.cliqueMatching.2.mono (Finset.filter_subset _ _)),
        cliqueMatchingSize_eq_sum (P.cliqueMatching.2.mono (Finset.filter_subset _ _)),
        hb_eq, ← Finset.sum_union hdisjF, hpart]
    have hL1 : P₁.IsLMaximal := CIMatching.isLMaximal_iff.mpr fun P₁' ↦ by
      have h := (CIMatching.isLMaximal_iff.mp hL) (combine P₁' P₂)
      rw [hcombine_a, hcombine_b] at h; omega
    have hL2 : P₂.IsLMaximal := CIMatching.isLMaximal_iff.mpr fun P₂' ↦ by
      have h := (CIMatching.isLMaximal_iff.mp hL) (combine P₁ P₂')
      rw [hcombine_a, hcombine_b] at h; omega
    obtain ⟨Q₁, hQ₁, hQ₁c, _, hQ₁A⟩ := hIH₁ P₁ hL1
    obtain ⟨Q₂, hQ₂, hQ₂c, _, hQ₂A⟩ := hIH₂ P₂ hL2
    let Q := Q₁.image (Finset.map emb₁) ∪ Q₂.image (Finset.map emb₂)
    have hQ₁_map := hQ₁.map f₁ Subtype.coe_injective
    have hQ₂_map := hQ₂.map f₂ Subtype.coe_injective
    have hdisj_Q : Disjoint (Q₁.image (Finset.map emb₁)) (Q₂.image (Finset.map emb₂)) :=
      Finset.disjoint_left.mpr fun K h1 h2 ↦ by
        obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨K₂, _, heq⟩ := Finset.mem_image.mp h2
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hQ₁.two_le_card hK₁))
        obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (heq ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        change b.1 = a.1 at hb; exact b.2 (hb ▸ a.2)
    have hQ : IsCliqueMatching G Q := by
      refine ⟨fun K hK ↦ (Finset.mem_union.mp hK).elim (hQ₁_map.1 K) (hQ₂_map.1 K),
        fun K₁ h₁ K₂ h₂ hne ↦ ?_⟩
      have hdisj_elem : ∀ K₁ ∈ Q₁.image (Finset.map emb₁),
          ∀ K₂ ∈ Q₂.image (Finset.map emb₂), Disjoint K₁ K₂ := fun K₁ h₁' K₂ h₂' ↦
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁'
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₂'
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx₂
          change b.1 = a.1 at hb; exact b.2 (hb ▸ a.2)
      rcases Finset.mem_union.mp h₁ with ha | ha <;> rcases Finset.mem_union.mp h₂ with hb | hb
      exacts [hQ₁_map.2 ha hb hne, hdisj_elem K₁ ha K₂ hb,
        (hdisj_elem K₂ hb K₁ ha).symm, hQ₂_map.2 ha hb hne]
    have hQc : cliqueMatchingSize Q = cliqueMatchingNumber G := by
      rw [cliqueMatchingSize_eq_sum hQ.2, Finset.sum_union hdisj_Q,
        ← cliqueMatchingSize_eq_sum hQ₁_map.2, ← cliqueMatchingSize_eq_sum hQ₂_map.2,
        cliqueMatchingSize_image_map hQ₁.2, cliqueMatchingSize_image_map hQ₂.2,
        hQ₁c, hQ₂c, hb_sum]
    have hQA : ∀ x : V, x ∉ cliqueMatchingVerts Q → x ∈ P.A := by
      intro x hx_not
      by_cases hxC : x ∈ C
      · have hx1 : (⟨x, hxC⟩ : C) ∉ cliqueMatchingVerts Q₁ := fun hmem ↦ by
          obtain ⟨K₁, hK₁, hxK₁⟩ := mem_cliqueMatchingVerts.mp hmem
          exact hx_not (mem_cliqueMatchingVerts.mpr ⟨K₁.map emb₁,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨K₁, hK₁, rfl⟩),
            Finset.mem_map.mpr ⟨⟨x, hxC⟩, hxK₁, rfl⟩⟩)
        exact Finset.mem_subtype.mp (hQ₁A ⟨x, hxC⟩ hx1)
      · have hx2 : (⟨x, hxC⟩ : (Cᶜ : Set V)) ∉ cliqueMatchingVerts Q₂ := fun hmem ↦ by
          obtain ⟨K₂, hK₂, hxK₂⟩ := mem_cliqueMatchingVerts.mp hmem
          exact hx_not (mem_cliqueMatchingVerts.mpr ⟨K₂.map emb₂,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨K₂, hK₂, rfl⟩),
            Finset.mem_map.mpr ⟨⟨x, hxC⟩, hxK₂, rfl⟩⟩)
        exact Finset.mem_subtype.mp (hQ₂A ⟨x, hxC⟩ hx2)
    have hBQ : cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q := fun x hx ↦ by
      by_contra hx_not
      exact Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts (hQA x hx_not) hx
    exact ⟨Q, hQ, hQc, hBQ, hQA⟩

private theorem blockForest_ci_induction.{u} :
    ∀ (N : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ N → IsBlockForest G →
      (∃ P : CIMatching G, 2 * P.aVal + P.bVal = 2 * Fintype.card V - cliqueMatchingNumber G) ∧
        (∀ P : CIMatching G, P.IsLMaximal → ∃ Q : Finset (Finset V),
          IsCliqueMatching G Q ∧ cliqueMatchingSize Q = cliqueMatchingNumber G ∧
          cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q ∧
          ∀ x : V, x ∉ cliqueMatchingVerts Q → x ∈ P.A) := by
  intro N
  induction N using Nat.strong_induction_on with | ind N ih =>
  intro V _ G hle hforest
  have hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsBlockForest H →
      (∃ P : CIMatching H, 2 * P.aVal + P.bVal = 2 * Fintype.card W - cliqueMatchingNumber H) ∧
        (∀ P : CIMatching H, P.IsLMaximal → ∃ Q : Finset (Finset W),
          IsCliqueMatching H Q ∧ cliqueMatchingSize Q = cliqueMatchingNumber H ∧
          cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q ∧
          ∀ x : W, x ∉ cliqueMatchingVerts Q → x ∈ P.A) :=
    fun H hlt hHf ↦ ih _ (Nat.lt_of_lt_of_le hlt hle) H le_rfl hHf
  by_cases h0 : Fintype.card V = 0
  · exact ciMatching_of_isEmpty G h0
  · by_cases hconn : G.Connected
    · by_cases h1 : Fintype.card V = 1
      · exact ciMatching_of_card_one G h1
      · have hcard2 : 2 ≤ Fintype.card V := by omega
        by_cases hwf : IsWhiskerFree G
        · exact ciMatching_of_whiskerFree G ⟨hconn, hforest⟩ hcard2 hwf
        · classical
          simp only [isWhiskerFree_iff, isFreeVertex_iff, not_forall, not_not] at hwf
          obtain ⟨w, v, hwv⟩ := hwf
          obtain ⟨hdeg, hadj⟩ := neighborSet_eq_singleton_iff_degree_eq_one_and_adj.mp hwv
          have hw_uniq : ∀ z : V, G.Adj w z → z = v := fun z hz ↦ by
            have hz_mem : z ∈ G.neighborSet w := hz
            rwa [hwv, Set.mem_singleton_iff] at hz_mem
          let S : Set V := ({w, v}ᶜ : Set V)
          let H := G.induce S
          let _ : Fintype S := Fintype.ofFinite S
          have hcardS : Fintype.card S + 2 = Fintype.card V := card_compl_pair hadj.ne
          have hb_eq : cliqueMatchingNumber G = cliqueMatchingNumber H + 2 :=
            cliqueMatchingNumber_induce_sdiff_whisker hadj hdeg
          obtain ⟨⟨P_H0, hP_H0⟩, hIH_H⟩ := hIH H (by omega) (hforest.induce S)
          let emb : S ↪ V := ⟨Subtype.val, Subtype.coe_injective⟩
          let f : H →g G := (SimpleGraph.Embedding.induce S).toHom
          have hw_not_S : w ∉ S := fun h ↦ h (Set.mem_insert _ _)
          have hv_not_S : v ∉ S := fun h ↦ h (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          let P_star : CIMatching G :=
            { A := insert w (P_H0.A.map emb)
              B := P_H0.B.image (Finset.map emb)
              indep := by
                intro x hx y hy hxy hadjxy
                rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
                rcases hx with rfl | hx <;> rcases hy with rfl | hy
                · exact (hxy rfl).elim
                · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
                  exact hv_not_S ((hw_uniq b.1 hadjxy) ▸ b.2)
                · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
                  exact hv_not_S ((hw_uniq a.1 hadjxy.symm) ▸ a.2)
                · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
                  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
                  exact P_H0.indep ha hb (fun h ↦ hxy (congrArg Subtype.val h)) hadjxy
              cliqueMatching := P_H0.cliqueMatching.map f Subtype.coe_injective
              no_edge := by
                intro a ha b hb hadj_ab
                rw [Finset.mem_insert] at ha
                obtain ⟨K, hK, hbK⟩ := mem_cliqueMatchingVerts.mp hb
                obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
                obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hbK
                rcases ha with rfl | ha
                · exact hv_not_S ((hw_uniq b'.1 hadj_ab) ▸ b'.2)
                · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
                  exact P_H0.no_edge a' ha' b'
                    (mem_cliqueMatchingVerts.mpr ⟨K', hK', hb'⟩) hadj_ab }
          have hP_star_a : P_star.aVal = P_H0.aVal + 1 := by
            change (insert w (P_H0.A.map emb)).card = P_H0.A.card + 1
            have hw_not : w ∉ P_H0.A.map emb := fun h ↦ by
              obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h; exact hw_not_S (hx ▸ x.2)
            rw [Finset.card_insert_of_notMem hw_not, Finset.card_map]
          have hP_star_b : P_star.bVal = P_H0.bVal := by
            change cliqueMatchingSize (P_H0.B.image (Finset.map emb)) = cliqueMatchingSize P_H0.B
            exact cliqueMatchingSize_image_map P_H0.cliqueMatching.2
          have hbH_le : cliqueMatchingNumber H ≤ Fintype.card S := cliqueMatchingNumber_le_card H
          have hPa_star : 2 * P_star.aVal + P_star.bVal =
              2 * Fintype.card V - cliqueMatchingNumber G := by
            rw [hP_star_a, hP_star_b]; omega
          refine ⟨⟨P_star, hPa_star⟩, fun P hL ↦ ?_⟩
          have hP_val : 2 * P.aVal + P.bVal = 2 * Fintype.card V - cliqueMatchingNumber G :=
            le_antisymm (two_mul_aVal_add_bVal_le_two_mul_card_sub P)
              (hPa_star ▸ (CIMatching.isLMaximal_iff.mp hL) P_star)
          have hpair_clique : G.IsClique (({w, v} : Finset V) : Set V) :=
            isClique_pair_of_adj hadj
          have hC_w_eq : ∀ C ∈ P.B, w ∈ C → C = {w, v} := fun C hCB hwC ↦ by
            have hC_sub : C ⊆ {w, v} := fun x hx ↦ by
              by_cases hxw : x = w
              · simp [hxw]
              · simp [hw_uniq x ((P.cliqueMatching.isClique hCB) hwC hx (Ne.symm hxw))]
            exact Finset.eq_of_subset_of_card_le hC_sub
              (by rw [Finset.card_pair hadj.ne]; exact P.cliqueMatching.two_le_card hCB)
          have hP'_ex : ∃ P' : CIMatching G, P'.A = P.A ∧
              2 * P'.aVal + P'.bVal = 2 * P.aVal + P.bVal ∧
              ∀ C ∈ P'.B, C ⊆ Finset.univ.filter (· ∈ S) ∨ C = {w, v} := by
            by_cases hex : ∃ C ∈ P.B, v ∈ C ∧ C ≠ {w, v}
            · obtain ⟨C, hCB, hvC, hCne⟩ := hex
              have hw_not_C : w ∉ C := fun hwC ↦ hCne (hC_w_eq C hCB hwC)
              have hw_not_verts : w ∉ P.verts := by
                intro hwv_mem
                rcases CIMatching.mem_verts.mp hwv_mem with hwA | hwB
                · exact P.no_edge w hwA v (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hvC⟩) hadj
                · obtain ⟨C', hC'B, hwC'⟩ := mem_cliqueMatchingVerts.mp hwB
                  have hC'eq := hC_w_eq C' hC'B hwC'
                  have hvC' : v ∈ C' := by rw [hC'eq]; simp
                  have heq := mem_cliqueMatchingVerts_unique P.cliqueMatching.2 hCB hvC hC'B hvC'
                  exact hw_not_C (heq ▸ hwC')
              have hv_not_erase : v ∉ cliqueMatchingVerts (P.B.erase C) := fun h ↦ by
                obtain ⟨C', hC', hvC'⟩ := mem_cliqueMatchingVerts.mp h
                exact (Finset.ne_of_mem_erase hC')
                  (mem_cliqueMatchingVerts_unique P.cliqueMatching.2
                    (Finset.mem_of_mem_erase hC') hvC' hCB hvC)
              have hw_not_erase : w ∉ cliqueMatchingVerts (P.B.erase C) := fun h ↦
                hw_not_verts (P.cliqueMatchingVerts_subset_verts
                  (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) h))
              have hdisj_wv : Disjoint ({w, v} : Finset V) (cliqueMatchingVerts (P.B.erase C)) :=
                Finset.disjoint_left.mpr fun z hz hmem ↦ by
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact hw_not_erase hmem
                  · rw [Finset.mem_singleton.mp hz'] at hmem; exact hv_not_erase hmem
              have hC_card_eq2 : C.card = 2 := by
                by_contra hne2
                have h3 : 3 ≤ C.card := by have := P.cliqueMatching.two_le_card hCB; omega
                have hdisj_er : Disjoint (C.erase v) (cliqueMatchingVerts (P.B.erase C)) :=
                  Finset.disjoint_left.mpr fun z hz hmem ↦ by
                    obtain ⟨C', hC', hzC'⟩ := mem_cliqueMatchingVerts.mp hmem
                    exact (Finset.ne_of_mem_erase hC') (mem_cliqueMatchingVerts_unique
                      P.cliqueMatching.2 (Finset.mem_of_mem_erase hC') hzC'
                      hCB (Finset.mem_of_mem_erase hz))
                have hdisj_wv2 : Disjoint ({w, v} : Finset V)
                    (cliqueMatchingVerts (insert (C.erase v) (P.B.erase C))) := by
                  rw [cliqueMatchingVerts_insert, Finset.disjoint_union_right]
                  refine ⟨Finset.disjoint_left.mpr fun z hz hmem ↦ ?_, hdisj_wv⟩
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact hw_not_C (Finset.mem_of_mem_erase hmem)
                  · rw [Finset.mem_singleton.mp hz'] at hmem; exact Finset.notMem_erase v C hmem
                let B' := insert ({w, v} : Finset V) (insert (C.erase v) (P.B.erase C))
                have hB' : IsCliqueMatching G B' :=
                  ((P.cliqueMatching.erase C).insert
                    ((P.cliqueMatching.isClique hCB).subset (Finset.erase_subset v C))
                    (by rw [Finset.card_erase_of_mem hvC]; omega) hdisj_er).insert
                    hpair_clique (by rw [Finset.card_pair hadj.ne]) hdisj_wv2
                have hno_edge' : ∀ a ∈ P.A, ∀ b ∈ cliqueMatchingVerts B', ¬ G.Adj a b := by
                  intro a ha b hb hadj_ab
                  dsimp only [B'] at hb
                  rw [cliqueMatchingVerts_insert, cliqueMatchingVerts_insert, Finset.mem_union,
                    Finset.mem_union] at hb
                  rcases hb with hb | hb | hb
                  · rcases Finset.mem_insert.mp hb with hbw | hb'
                    · rw [hbw] at hadj_ab
                      exact Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts
                        ((hw_uniq a hadj_ab.symm) ▸ ha)
                        (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hvC⟩)
                    · rw [Finset.mem_singleton.mp hb'] at hadj_ab
                      exact P.no_edge a ha v (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hvC⟩) hadj_ab
                  · exact P.no_edge a ha b (mem_cliqueMatchingVerts.mpr
                      ⟨C, hCB, Finset.mem_of_mem_erase hb⟩) hadj_ab
                  · exact P.no_edge a ha b
                      (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) hb) hadj_ab
                let P_big : CIMatching G := ⟨P.A, B', P.indep, hB', hno_edge'⟩
                have hsz1 : cliqueMatchingSize B' =
                    2 + (C.card - 1 + cliqueMatchingSize (P.B.erase C)) := by
                  rw [cliqueMatchingSize_insert hdisj_wv2, cliqueMatchingSize_insert hdisj_er,
                    Finset.card_pair hadj.ne, Finset.card_erase_of_mem hvC]
                have hsz2 := cliqueMatchingSize_erase P.cliqueMatching.2 hCB
                have hPbig_b : P_big.bVal = P.bVal + 1 := by
                  change cliqueMatchingSize B' = cliqueMatchingSize P.B + 1; omega
                have hLbig := (CIMatching.isLMaximal_iff.mp hL) P_big
                have hPa_eq : P_big.aVal = P.aVal := rfl
                omega
              let B' := insert ({w, v} : Finset V) (P.B.erase C)
              have hB' : IsCliqueMatching G B' :=
                (P.cliqueMatching.erase C).insert hpair_clique
                  (by rw [Finset.card_pair hadj.ne]) hdisj_wv
              have hno_edge' : ∀ a ∈ P.A, ∀ b ∈ cliqueMatchingVerts B', ¬ G.Adj a b := by
                intro a ha b hb hadj_ab
                dsimp only [B'] at hb
                rw [cliqueMatchingVerts_insert, Finset.mem_union] at hb
                rcases hb with hb | hb
                · rcases Finset.mem_insert.mp hb with hbw | hb'
                  · rw [hbw] at hadj_ab
                    exact Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts
                      ((hw_uniq a hadj_ab.symm) ▸ ha) (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hvC⟩)
                  · rw [Finset.mem_singleton.mp hb'] at hadj_ab
                    exact P.no_edge a ha v (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hvC⟩) hadj_ab
                · exact P.no_edge a ha b (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) hb)
                    hadj_ab
              let P' : CIMatching G := ⟨P.A, B', P.indep, hB', hno_edge'⟩
              have hsz1 : cliqueMatchingSize B' = 2 + cliqueMatchingSize (P.B.erase C) := by
                rw [cliqueMatchingSize_insert hdisj_wv, Finset.card_pair hadj.ne]
              have hsz2 := cliqueMatchingSize_erase P.cliqueMatching.2 hCB
              have hPb' : P'.bVal = P.bVal := by
                change cliqueMatchingSize B' = cliqueMatchingSize P.B; omega
              refine ⟨P', rfl, by have : P'.aVal = P.aVal := rfl; rw [this, hPb'], fun K hK ↦ ?_⟩
              rcases Finset.mem_insert.mp hK with rfl | hKer
              · right; rfl
              · left; intro z hz
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, fun hzwv ↦ ?_⟩
                rcases hzwv with hzw | hzv
                · rw [hzw] at hz
                  exact hw_not_verts (P.cliqueMatchingVerts_subset_verts
                    (mem_cliqueMatchingVerts.mpr ⟨K, Finset.mem_of_mem_erase hKer, hz⟩))
                · rw [hzv] at hz
                  exact (Finset.ne_of_mem_erase hKer)
                    (mem_cliqueMatchingVerts_unique P.cliqueMatching.2
                      (Finset.mem_of_mem_erase hKer) hz hCB hvC)
            · push Not at hex
              refine ⟨P, rfl, rfl, fun K hK ↦ ?_⟩
              by_cases hKeq : K = {w, v}
              · right; exact hKeq
              · left; intro z hz
                rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun hzwv ↦ ?_⟩
                rcases hzwv with rfl | rfl
                · exact hKeq (hC_w_eq K hK hz)
                · exact hKeq (hex K hK hz)
          obtain ⟨P', hP'A, hP'val, hP'B⟩ := hP'_ex
          have hP'B_S : ∀ K ∈ P'.B.erase {w, v}, ∀ z ∈ K, z ∈ S := fun K hK z hz ↦ by
            rcases hP'B K (Finset.mem_of_mem_erase hK) with h | h
            · exact (Finset.mem_filter.mp (h hz)).2
            · exact ((Finset.ne_of_mem_erase hK) h).elim
          let P'_H : CIMatching H :=
            restrictCIMatching P' S (P'.B.erase {w, v}) (Finset.erase_subset _ _) hP'B_S
          have hP'_Hb : P'_H.bVal = cliqueMatchingSize (P'.B.erase {w, v}) :=
            restrictCIMatching_bVal P' S (P'.B.erase {w, v}) (Finset.erase_subset _ _) hP'B_S
          have hP'_step : 2 * P'.aVal + P'.bVal ≤ 2 * P'_H.aVal + P'_H.bVal + 2 := by
            by_cases hwv_mem : ({w, v} : Finset V) ∈ P'.B
            · have ha_eq : P'.aVal = P'_H.aVal := by
                rw [restrictCIMatching_aVal]
                change P'.A.card = (P'.A.filter (· ∈ S)).card
                congr 1; ext z; simp only [Finset.mem_filter]
                refine ⟨fun hzA ↦ ⟨hzA, fun hzwv ↦ ?_⟩, fun h ↦ h.1⟩
                rcases hzwv with hzw | hzv
                exacts [Finset.disjoint_left.mp P'.disjoint_A_cliqueMatchingVerts hzA
                    (mem_cliqueMatchingVerts.mpr ⟨{w, v}, hwv_mem, hzw ▸ by simp⟩),
                  Finset.disjoint_left.mp P'.disjoint_A_cliqueMatchingVerts hzA
                    (mem_cliqueMatchingVerts.mpr ⟨{w, v}, hwv_mem, hzv ▸ by simp⟩)]
              have hb_add := cliqueMatchingSize_erase P'.cliqueMatching.2 hwv_mem
              rw [Finset.card_pair hadj.ne] at hb_add
              have hb_eq' : P'_H.bVal + 2 = P'.bVal := by
                change cliqueMatchingSize (P'.B.erase {w, v}) + 2 =
                  cliqueMatchingSize P'.B at hb_add
                rw [hP'_Hb]; exact hb_add
              omega
            · have hb_eq' : P'_H.bVal = P'.bVal := by
                rw [hP'_Hb, Finset.erase_eq_of_notMem hwv_mem]; rfl
              have hA_split : P'.A.card =
                  (P'.A.filter (· ∈ S)).card + (P'.A.filter (· ∉ S)).card :=
                (Finset.card_filter_add_card_filter_not (· ∈ S)).symm
              have hA_notS_le : (P'.A.filter (· ∉ S)).card ≤ 1 := by
                refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
                rw [Finset.mem_filter] at ha hb
                have hS_not : ∀ z, z ∉ S → z = w ∨ z = v := fun z hz ↦ by
                  by_contra hno; push Not at hno; exact hz (by simp [S, hno.1, hno.2])
                rcases hS_not a ha.2 with rfl | rfl <;> rcases hS_not b hb.2 with rfl | rfl
                exacts [rfl, (P'.indep ha.1 hb.1 hadj.ne hadj).elim,
                  (P'.indep hb.1 ha.1 hadj.ne hadj).elim, rfl]
              have ha_le : P'.aVal ≤ P'_H.aVal + 1 := by
                rw [restrictCIMatching_aVal]
                change P'.A.card ≤ (P'.A.filter (· ∈ S)).card + 1; omega
              omega
          have hP'_HL : P'_H.IsLMaximal := CIMatching.isLMaximal_iff.mpr fun P'' ↦ by
            have hle'' := two_mul_aVal_add_bVal_le_two_mul_card_sub P''
            omega
          obtain ⟨Q_H, hQH, hQHc, _, hQHA⟩ := hIH_H P'_H hP'_HL
          let Q₀ := Q_H.image (Finset.map emb)
          have hQ₀ : IsCliqueMatching G Q₀ := hQH.map f Subtype.coe_injective
          have hdisj_Q₀ : Disjoint ({w, v} : Finset V) (cliqueMatchingVerts Q₀) :=
            Finset.disjoint_left.mpr fun z hz hmem ↦ by
              obtain ⟨K, hK, hzK⟩ := mem_cliqueMatchingVerts.mp hmem
              obtain ⟨K', _, rfl⟩ := Finset.mem_image.mp hK
              obtain ⟨z', _, hz'⟩ := Finset.mem_map.mp hzK
              rcases Finset.mem_insert.mp hz with hzw | hz2
              · exact hw_not_S (hzw ▸ hz' ▸ z'.2)
              · rw [Finset.mem_singleton.mp hz2] at hz'; exact hv_not_S (hz' ▸ z'.2)
          let Q := insert ({w, v} : Finset V) Q₀
          have hQ : IsCliqueMatching G Q :=
            hQ₀.insert hpair_clique (by rw [Finset.card_pair hadj.ne]) hdisj_Q₀
          have hQc : cliqueMatchingSize Q = cliqueMatchingNumber G := by
            rw [cliqueMatchingSize_insert hdisj_Q₀, Finset.card_pair hadj.ne,
              cliqueMatchingSize_image_map hQH.2, hQHc, hb_eq]; omega
          have hQA : ∀ z : V, z ∉ cliqueMatchingVerts Q → z ∈ P.A := fun z hz_not ↦ by
            have hz_not_wv : z ∉ ({w, v} : Finset V) := fun h ↦
              hz_not (mem_cliqueMatchingVerts.mpr ⟨{w, v}, Finset.mem_insert_self _ _, h⟩)
            have hzS : z ∈ S := fun h ↦ by
              rcases h with rfl | h'
              · exact hz_not_wv (by simp)
              · rw [Set.mem_singleton_iff.mp h'] at hz_not_wv; exact hz_not_wv (by simp)
            have hz_not_QH : (⟨z, hzS⟩ : S) ∉ cliqueMatchingVerts Q_H := fun hmem ↦ by
              obtain ⟨K', hK', hzK'⟩ := mem_cliqueMatchingVerts.mp hmem
              exact hz_not (mem_cliqueMatchingVerts.mpr ⟨K'.map emb,
                Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨K', hK', rfl⟩),
                Finset.mem_map.mpr ⟨⟨z, hzS⟩, hzK', rfl⟩⟩)
            have hz_in : (⟨z, hzS⟩ : S) ∈ P'_H.A := hQHA ⟨z, hzS⟩ hz_not_QH
            rw [← hP'A]; exact Finset.mem_subtype.mp hz_in
          have hBQ : cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q := fun z hz ↦ by
            by_contra hz_not
            exact Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts (hQA z hz_not) hz
          exact ⟨Q, hQ, hQc, hBQ, hQA⟩
    · exact ciMatching_of_disconn G (Nat.pos_of_ne_zero h0) hconn hIH hforest

/-- Explicit `{v, w}` swap of Remark `\label{rem:Lmax}`(2) (`Block.tex:166-167`): if
`v ∉ P.verts`, `w ∈ P.A`, and `w` is the unique neighbor of `v` in `P.A`, then removing `w` from
`P.A` and adding `{v, w}` to `P.B` yields an equivalent `CI`-matching `P'` with
`P'.bVal = P.bVal + 2`. -/
def cimatching_swap_unique_neighbor_A {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : CIMatching G) {v w : V} (hv : v ∉ P.verts) (hw : w ∈ P.A) (hadj : G.Adj v w)
    (huniq : ∀ u ∈ P.A, G.Adj v u → u = w) :
    { P' : CIMatching G //
      P'.A = P.A.erase w ∧ P'.B = insert {v, w} P.B ∧ P'.aVal = P.aVal - 1 ∧
        P'.bVal = P.bVal + 2 ∧ P.Equiv P' } := by
  have hdisj : Disjoint ({v, w} : Finset V) (cliqueMatchingVerts P.B) :=
    Finset.disjoint_left.mpr fun z hz hmem ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hv (P.cliqueMatchingVerts_subset_verts hmem)
      · rw [Finset.mem_singleton.mp hz'] at hmem
        exact Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts hw hmem
  have hcl : G.IsClique (({v, w} : Finset V) : Set V) := isClique_pair_of_adj hadj
  let P' : CIMatching G :=
    { A := P.A.erase w
      B := insert {v, w} P.B
      indep := P.indep.mono (by simp)
      cliqueMatching := P.cliqueMatching.insert hcl (by rw [Finset.card_pair hadj.ne]) hdisj
      no_edge := fun a ha b hb hadj_ab ↦ by
        rw [Finset.mem_erase] at ha
        rw [cliqueMatchingVerts_insert, Finset.mem_union] at hb
        rcases hb with hb | hb
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact ha.1 (huniq a ha.2 hadj_ab.symm)
          · rw [Finset.mem_singleton.mp hb'] at hadj_ab
            exact P.indep ha.2 hw ha.1 hadj_ab
        · exact P.no_edge a ha.2 b hb hadj_ab }
  have ha' : P'.aVal = P.aVal - 1 := by
    change (P.A.erase w).card = P.A.card - 1; exact Finset.card_erase_of_mem hw
  have hb' : P'.bVal = P.bVal + 2 := by
    change cliqueMatchingSize (insert {v, w} P.B) = cliqueMatchingSize P.B + 2
    rw [cliqueMatchingSize_insert hdisj, Finset.card_pair hadj.ne]; omega
  have heqv : P.Equiv P' := by
    rw [CIMatching.equiv_iff, ha', hb']
    have hpos : 1 ≤ P.aVal := Finset.card_pos.mpr ⟨w, hw⟩
    omega
  exact ⟨P', rfl, rfl, ha', hb', heqv⟩

/-- **Remark `\label{rem:Lmax}` (`Block.tex:162-168`)**: every finite block forest `G` admits an
$L$-maximal and reduced `CI`-matching `P` covering every free vertex (so no neighbor of a free
vertex lies in `P.A`), such that every `v ∉ P.verts` has at least two distinct neighbors in
`P.A`; moreover, if `G` is not clique-partitionable (`cliqueMatchingNumber G < Fintype.card V`),
then `P.A.Nonempty`. -/
theorem exists_isLMaximal_remLMax {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hforest : IsBlockForest G) :
    ∃ P : CIMatching G, P.IsLMaximal ∧ P.IsReduced ∧
      (∀ w : V, IsFreeVertex G w → w ∈ P.verts) ∧
      (∀ v w : V, IsFreeVertex G w → G.Adj v w → v ∉ P.A) ∧
      (∀ v : V, v ∉ P.verts → ∃ w z : V, w ≠ z ∧ w ∈ P.A ∧ z ∈ P.A ∧ G.Adj v w ∧ G.Adj v z) ∧
      (cliqueMatchingNumber G < Fintype.card V → P.A.Nonempty) := by
  classical
  let N := Fintype.card V + 1
  let freeCnt (P : CIMatching G) : ℕ :=
    (Finset.univ.filter fun w : V ↦ IsFreeVertex G w ∧ w ∈ P.verts).card
  let score (P : CIMatching G) : ℕ := (2 * P.aVal + P.bVal) * N * N + P.bVal * N + freeCnt P
  let S : Set ℕ := {m : ℕ | ∃ P : CIMatching G, score P = m}
  have hSne : S.Nonempty := ⟨score (CIMatching.empty G), CIMatching.empty G, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨(2 * Fintype.card V) * N * N + Fintype.card V * N + Fintype.card V, ?_⟩
    rintro _ ⟨P, rfl⟩
    have h1 : 2 * P.aVal + P.bVal ≤ 2 * Fintype.card V := by
      have := P.aVal_add_bVal_le_card; omega
    have h2 : P.bVal ≤ Fintype.card V := by have := P.aVal_add_bVal_le_card; omega
    have h3 : freeCnt P ≤ Fintype.card V := Finset.card_filter_le _ _ |>.trans (by simp)
    dsimp only [score]; gcongr
  obtain ⟨P, hPmax_eq⟩ := Nat.sSup_mem hSne hSbdd
  have hPmax : ∀ P' : CIMatching G, score P' ≤ score P := fun P' ↦
    hPmax_eq ▸ le_csSup hSbdd ⟨P', rfl⟩
  have hfree_le : freeCnt P ≤ Fintype.card V := Finset.card_filter_le _ _ |>.trans (by simp)
  have hb_le : P.bVal ≤ Fintype.card V := by have := P.aVal_add_bVal_le_card; omega
  have hL : P.IsLMaximal := CIMatching.isLMaximal_iff.mpr fun P' ↦ by
    have hs := hPmax P'
    by_contra hlt; push Not at hlt
    have hlt1 : 2 * P.aVal + P.bVal + 1 ≤ 2 * P'.aVal + P'.bVal := hlt
    have h1 := Nat.mul_le_mul_right N (Nat.mul_le_mul_right N hlt1)
    have hN_eq : N = Fintype.card V + 1 := rfl
    have h2 : P.bVal * N + freeCnt P < N * N := by
      calc P.bVal * N + freeCnt P
          ≤ Fintype.card V * N + Fintype.card V :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hb_le) hfree_le
        _ < Fintype.card V * N + N := by omega
        _ = N * N := by rw [hN_eq, Nat.add_mul, one_mul]
    have hmul : (2 * P.aVal + P.bVal + 1) * N * N =
        (2 * P.aVal + P.bVal) * N * N + N * N := by rw [Nat.add_mul, one_mul, Nat.add_mul]
    dsimp only [score] at hs; omega
  have hRed : P.IsReduced := CIMatching.isReduced_iff.mpr fun P' hEq ↦ by
    have hs := hPmax P'
    rw [CIMatching.equiv_iff] at hEq
    by_contra hlt; push Not at hlt
    have hlt1 : P.bVal + 1 ≤ P'.bVal := hlt
    have h1 : (P.bVal + 1) * N ≤ P'.bVal * N := Nat.mul_le_mul_right _ hlt1
    have hmul : (P.bVal + 1) * N = P.bVal * N + N := by rw [Nat.add_mul, one_mul]
    have hfreeN : freeCnt P < N := Nat.lt_succ_of_le hfree_le
    dsimp only [score] at hs; rw [← hEq] at hs; omega
  have hFree_mem : ∀ w : V, IsFreeVertex G w → w ∈ P.verts := by
    intro w ⟨v, hv⟩
    by_contra hw_not
    have hadj_wv : G.Adj w v := by
      rw [← SimpleGraph.mem_neighborSet, hv]; exact Set.mem_singleton v
    have hw_uniq : ∀ z : V, G.Adj w z → z = v := fun z hz ↦ by
      have hz_mem : z ∈ G.neighborSet w := hz; rwa [hv, Set.mem_singleton_iff] at hz_mem
    by_cases hv_verts : v ∈ P.verts
    · rcases CIMatching.mem_verts.mp hv_verts with hvA | hvB
      · obtain ⟨P', _, _, _, hb', heqv⟩ :=
          cimatching_swap_unique_neighbor_A P hw_not hvA hadj_wv (fun u _ h ↦ hw_uniq u h)
        have hlt := (CIMatching.isReduced_iff.mp hRed) P' heqv; omega
      · obtain ⟨C, hCB, hvC⟩ := mem_cliqueMatchingVerts.mp hvB
        have hv_not_A : v ∉ P.A := fun h ↦
          Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts h hvB
        have hdisj_wv : Disjoint ({w, v} : Finset V) (cliqueMatchingVerts (P.B.erase C)) :=
          Finset.disjoint_left.mpr fun z hz hmem ↦ by
            obtain ⟨C', hC', hzC'⟩ := mem_cliqueMatchingVerts.mp hmem
            rcases Finset.mem_insert.mp hz with hzw | hz'
            · exact hw_not (P.cliqueMatchingVerts_subset_verts
                (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) (hzw ▸ hmem)))
            · rw [Finset.mem_singleton.mp hz'] at hzC'
              exact (Finset.ne_of_mem_erase hC') (mem_cliqueMatchingVerts_unique
                P.cliqueMatching.2 (Finset.mem_of_mem_erase hC') hzC' hCB hvC)
        have hcl_wv : G.IsClique (({w, v} : Finset V) : Set V) := isClique_pair_of_adj hadj_wv
        by_cases hC3 : 3 ≤ C.card
        · have hdisj_er : Disjoint (C.erase v) (cliqueMatchingVerts (P.B.erase C)) :=
            Finset.disjoint_left.mpr fun z hz hmem ↦ by
              obtain ⟨C', hC', hzC'⟩ := mem_cliqueMatchingVerts.mp hmem
              exact (Finset.ne_of_mem_erase hC') (mem_cliqueMatchingVerts_unique
                P.cliqueMatching.2 (Finset.mem_of_mem_erase hC') hzC' hCB
                (Finset.mem_of_mem_erase hz))
          have hdisj_wv2 : Disjoint ({w, v} : Finset V)
              (cliqueMatchingVerts (insert (C.erase v) (P.B.erase C))) := by
            rw [cliqueMatchingVerts_insert, Finset.disjoint_union_right]
            refine ⟨Finset.disjoint_left.mpr fun z hz hmem ↦ ?_, hdisj_wv⟩
            rcases Finset.mem_insert.mp hz with hzw | hz'
            · exact hw_not (P.cliqueMatchingVerts_subset_verts
                (mem_cliqueMatchingVerts.mpr ⟨C, hCB, Finset.mem_of_mem_erase (hzw ▸ hmem)⟩))
            · rw [Finset.mem_singleton.mp hz'] at hmem; exact Finset.notMem_erase v C hmem
          let B' := insert ({w, v} : Finset V) (insert (C.erase v) (P.B.erase C))
          have hB' : IsCliqueMatching G B' :=
            ((P.cliqueMatching.erase C).insert
              ((P.cliqueMatching.isClique hCB).subset (Finset.erase_subset v C))
              (by rw [Finset.card_erase_of_mem hvC]; omega) hdisj_er).insert
              hcl_wv (by rw [Finset.card_pair hadj_wv.ne]) hdisj_wv2
          let P' : CIMatching G :=
            { A := P.A, B := B', indep := P.indep, cliqueMatching := hB'
              no_edge := fun a ha b hb hadj_ab ↦ by
                dsimp only [B'] at hb
                rw [cliqueMatchingVerts_insert, cliqueMatchingVerts_insert, Finset.mem_union,
                  Finset.mem_union] at hb
                rcases hb with hb | hb | hb
                · rcases Finset.mem_insert.mp hb with hbw | hb'
                  · rw [hbw] at hadj_ab; exact hv_not_A ((hw_uniq a hadj_ab.symm) ▸ ha)
                  · rw [Finset.mem_singleton.mp hb'] at hadj_ab
                    exact P.no_edge a ha v hvB hadj_ab
                · exact P.no_edge a ha b (mem_cliqueMatchingVerts.mpr
                    ⟨C, hCB, Finset.mem_of_mem_erase hb⟩) hadj_ab
                · exact P.no_edge a ha b
                    (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) hb) hadj_ab }
          have hsz1 : cliqueMatchingSize B' =
              2 + (C.card - 1 + cliqueMatchingSize (P.B.erase C)) := by
            rw [cliqueMatchingSize_insert hdisj_wv2, cliqueMatchingSize_insert hdisj_er,
              Finset.card_pair hadj_wv.ne, Finset.card_erase_of_mem hvC]
          have hsz2 := cliqueMatchingSize_erase P.cliqueMatching.2 hCB
          have hPb' : P'.bVal = P.bVal + 1 := by
            change cliqueMatchingSize B' = cliqueMatchingSize P.B + 1; omega
          have hL' := (CIMatching.isLMaximal_iff.mp hL) P'
          have hPa' : P'.aVal = P.aVal := rfl
          omega
        · have hC2 : C.card = 2 := by have := P.cliqueMatching.two_le_card hCB; omega
          obtain ⟨z, hzC, hzv⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) v
          have hC_eq : C = {v, z} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hvC (Finset.singleton_subset_iff.mpr hzC))
            (by rw [Finset.card_pair hzv.symm, hC2])).symm
          have hz_not_free : ¬ IsFreeVertex G z := by
            rintro ⟨y, hy⟩
            have hy_mem : v ∈ G.neighborSet z := (P.cliqueMatching.isClique hCB) hzC hvC hzv
            rw [hy, Set.mem_singleton_iff] at hy_mem; rw [← hy_mem] at hy
            have hz_uniq : ∀ u : V, G.Adj z u → u = v := fun u hu ↦ by
              have hu_mem : u ∈ G.neighborSet z := hu; rwa [hy, Set.mem_singleton_iff] at hu_mem
            have hzw : z ≠ w := fun h ↦ hw_not (P.cliqueMatchingVerts_subset_verts
              (mem_cliqueMatchingVerts.mpr ⟨C, hCB, h ▸ hzC⟩))
            have hz_not_A : z ∉ P.A := fun h ↦ Finset.disjoint_left.mp
              P.disjoint_A_cliqueMatchingVerts h (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hzC⟩)
            have hw_not_A : w ∉ P.A := fun h ↦ hw_not (P.A_subset_verts h)
            let A'' := insert w (insert z P.A)
            have hA'' : G.IsIndepSet (A'' : Set V) := fun a ha b hb hab hadj_ab ↦ by
              simp only [A'', Finset.coe_insert, Finset.mem_coe, Set.mem_insert_iff] at ha hb
              rcases ha with haw | haz | ha <;> rcases hb with hbw | hbz | hb
              exacts [hab (haw.trans hbw.symm), hzv (hw_uniq z (haw ▸ hbz ▸ hadj_ab)),
                hv_not_A ((hw_uniq b (haw ▸ hadj_ab)) ▸ hb),
                hzv (hw_uniq z (haz ▸ hbw ▸ hadj_ab.symm)), hab (haz.trans hbz.symm),
                hv_not_A ((hz_uniq b (haz ▸ hadj_ab)) ▸ hb),
                hv_not_A ((hw_uniq a (hbw ▸ hadj_ab.symm)) ▸ ha),
                hv_not_A ((hz_uniq a (hbz ▸ hadj_ab.symm)) ▸ ha), P.indep ha hb hab hadj_ab]
            have hno_edge'' :
                ∀ a ∈ A'', ∀ b ∈ cliqueMatchingVerts (P.B.erase C), ¬ G.Adj a b :=
              fun a ha b hb hadj_ab ↦ by
                simp only [A'', Finset.mem_insert] at ha
                rcases ha with rfl | rfl | ha
                exacts [Finset.disjoint_left.mp hdisj_wv (by simp) ((hw_uniq b hadj_ab) ▸ hb),
                  Finset.disjoint_left.mp hdisj_wv (by simp) ((hz_uniq b hadj_ab) ▸ hb),
                  P.no_edge a ha b
                    (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) hb) hadj_ab]
            let P'' : CIMatching G :=
              ⟨A'', P.B.erase C, hA'', P.cliqueMatching.erase C, hno_edge''⟩
            have hPa'' : P''.aVal = P.aVal + 2 := by
              change (insert w (insert z P.A)).card = P.A.card + 2
              have h1 : w ∉ insert z P.A := fun h ↦
                (Finset.mem_insert.mp h).elim (fun h' ↦ hzw h'.symm) hw_not_A
              rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hz_not_A]
            have hPb'' : P''.bVal + 2 = P.bVal := by
              have hsz := cliqueMatchingSize_erase P.cliqueMatching.2 hCB
              rw [hC2] at hsz; exact hsz
            have hL'' := (CIMatching.isLMaximal_iff.mp hL) P''
            omega
          let B' := insert ({w, v} : Finset V) (P.B.erase C)
          have hB' : IsCliqueMatching G B' :=
            (P.cliqueMatching.erase C).insert hcl_wv
              (by rw [Finset.card_pair hadj_wv.ne]) hdisj_wv
          let P' : CIMatching G :=
            { A := P.A, B := B', indep := P.indep, cliqueMatching := hB'
              no_edge := fun a ha b hb hadj_ab ↦ by
                dsimp only [B'] at hb; rw [cliqueMatchingVerts_insert, Finset.mem_union] at hb
                rcases hb with hb | hb
                · rcases Finset.mem_insert.mp hb with hbw | hb'
                  · rw [hbw] at hadj_ab; exact hv_not_A ((hw_uniq a hadj_ab.symm) ▸ ha)
                  · rw [Finset.mem_singleton.mp hb'] at hadj_ab
                    exact P.no_edge a ha v hvB hadj_ab
                · exact P.no_edge a ha b
                    (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) hb) hadj_ab }
          have hsz1 : cliqueMatchingSize B' = 2 + cliqueMatchingSize (P.B.erase C) := by
            rw [cliqueMatchingSize_insert hdisj_wv, Finset.card_pair hadj_wv.ne]
          have hsz2 := cliqueMatchingSize_erase P.cliqueMatching.2 hCB
          have hPa' : P'.aVal = P.aVal := rfl
          have hPb' : P'.bVal = P.bVal := by
            change cliqueMatchingSize B' = cliqueMatchingSize P.B; omega
          have hfree_lt : freeCnt P < freeCnt P' := by
            refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
            · rw [Finset.mem_filter] at hu ⊢
              refine ⟨Finset.mem_univ _, hu.2.1, ?_⟩
              rcases CIMatching.mem_verts.mp hu.2.2 with huA | huB
              · exact P'.A_subset_verts huA
              · obtain ⟨C', hC', huC'⟩ := mem_cliqueMatchingVerts.mp huB
                by_cases hCC' : C' = C
                · subst hCC'
                  have hu_ne_z : u ≠ z := fun h ↦ hz_not_free (h ▸ hu.2.1)
                  have huv_eq : u = v := by
                    rcases Finset.mem_insert.mp (hC_eq ▸ huC') with rfl | h1
                    exacts [rfl, (hu_ne_z (Finset.mem_singleton.mp h1)).elim]
                  exact P'.cliqueMatchingVerts_subset_verts (mem_cliqueMatchingVerts.mpr
                    ⟨{w, v}, Finset.mem_insert_self _ _, by simp [huv_eq]⟩)
                · exact P'.cliqueMatchingVerts_subset_verts (mem_cliqueMatchingVerts.mpr
                    ⟨C', Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCC', hC'⟩), huC'⟩)
            · have hw_in : w ∈ Finset.univ.filter
                  (fun u : V ↦ IsFreeVertex G u ∧ u ∈ P'.verts) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv⟩,
                  P'.cliqueMatchingVerts_subset_verts (mem_cliqueMatchingVerts.mpr
                    ⟨{w, v}, Finset.mem_insert_self _ _, by simp⟩)⟩
              exact hw_not (Finset.mem_filter.mp (hsub hw_in)).2.2
          have hs := hPmax P'; dsimp only [score] at hs; rw [hPa', hPb'] at hs; omega
    · let P' : CIMatching G :=
        { A := insert w P.A, B := P.B
          indep := fun a ha b hb hab hadj_ab ↦ by
            rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            exacts [(hab rfl).elim, hv_verts (P.A_subset_verts ((hw_uniq b hadj_ab) ▸ hb)),
              hv_verts (P.A_subset_verts ((hw_uniq a hadj_ab.symm) ▸ ha)),
              P.indep ha hb hab hadj_ab]
          cliqueMatching := P.cliqueMatching
          no_edge := fun a ha b hb hadj_ab ↦ by
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact hv_verts (P.cliqueMatchingVerts_subset_verts ((hw_uniq b hadj_ab) ▸ hb))
            · exact P.no_edge a ha b hb hadj_ab }
      have hw_not_A : w ∉ P.A := fun h ↦ hw_not (P.A_subset_verts h)
      have ha' : P'.aVal = P.aVal + 1 := by
        change (insert w P.A).card = P.A.card + 1; exact Finset.card_insert_of_notMem hw_not_A
      have hb' : P'.bVal = P.bVal := rfl
      have hL' := (CIMatching.isLMaximal_iff.mp hL) P'; omega
  have hAdj_free_not_A : ∀ v w : V, IsFreeVertex G w → G.Adj v w → v ∉ P.A := by
    intro v w hw hadj hvA
    rcases CIMatching.mem_verts.mp (hFree_mem w hw) with hwA | hwB
    · exact P.indep hvA hwA hadj.ne hadj
    · exact P.no_edge v hvA w hwB hadj
  obtain ⟨⟨P₀, hP₀⟩, hCI_Q⟩ := blockForest_ci_induction (Fintype.card V) G le_rfl hforest
  have hP_val : 2 * P.aVal + P.bVal = 2 * Fintype.card V - cliqueMatchingNumber G :=
    le_antisymm (two_mul_aVal_add_bVal_le_two_mul_card_sub P)
      (hP₀ ▸ (CIMatching.isLMaximal_iff.mp hL) P₀)
  have hNotVerts : ∀ v : V, v ∉ P.verts →
      ∃ w z : V, w ≠ z ∧ w ∈ P.A ∧ z ∈ P.A ∧ G.Adj v w ∧ G.Adj v z := by
    intro v hv_not
    obtain ⟨Q, hQ, hQc, hBQ, hQA⟩ := hCI_Q P hL
    let VQ := cliqueMatchingVerts Q
    have hVQ_card : VQ.card = cliqueMatchingNumber G := hQc
    have hv_VQ : v ∈ VQ := by
      by_contra hvQ; exact hv_not (P.A_subset_verts (hQA v hvQ))
    have hA_split : (P.A ∩ VQ).card + (Finset.univ \ VQ).card = P.aVal := by
      have hpart : (P.A ∩ VQ) ∪ (Finset.univ \ VQ) = P.A := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        exact ⟨fun h ↦ h.elim And.left (hQA x),
          fun hx ↦ by by_cases hxQ : x ∈ VQ; exacts [Or.inl ⟨hx, hxQ⟩, Or.inr hxQ]⟩
      have hdisj : Disjoint (P.A ∩ VQ) (Finset.univ \ VQ) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      change _ = P.A.card; rw [← Finset.card_union_of_disjoint hdisj, hpart]
    have hsdiff_card : (Finset.univ \ VQ).card + VQ.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    have hsum_eq : 2 * (P.A ∩ VQ).card + P.bVal = VQ.card := by omega
    have hK_le : ∀ K ∈ Q, 2 * (K ∩ P.A).card + (K ∩ cliqueMatchingVerts P.B).card ≤ K.card := by
      intro K hKQ
      have hKA_le : (K ∩ P.A).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        rw [Finset.mem_inter] at ha hb; by_contra hab
        exact P.indep ha.2 hb.2 hab ((hQ.isClique hKQ) ha.1 hb.1 hab)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hKA_le with h0 | h1
      · rw [h0]; simp only [mul_zero, zero_add]
        exact Finset.card_le_card Finset.inter_subset_left
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        have hwKA : w ∈ K ∩ P.A := hw ▸ Finset.mem_singleton_self w
        rw [Finset.mem_inter] at hwKA
        have hKB_emp : K ∩ cliqueMatchingVerts P.B = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            rw [Finset.mem_inter] at hx
            have hxw : x ≠ w := fun h ↦
              Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts hwKA.2 (h ▸ hx.2)
            exact P.no_edge w hwKA.2 x hx.2 ((hQ.isClique hKQ) hwKA.1 hx.1 hxw.symm)
        rw [h1, hKB_emp, Finset.card_empty, add_zero, mul_one]; exact hQ.two_le_card hKQ
    have hsum_PA : (P.A ∩ VQ).card = ∑ K ∈ Q, (K ∩ P.A).card := by
      have h1 : P.A ∩ VQ = Q.biUnion (fun K ↦ K ∩ P.A) := by
        ext x; simp only [Finset.mem_inter, mem_cliqueMatchingVerts, Finset.mem_biUnion, VQ]
        exact ⟨fun ⟨hxA, K, hK, hxK⟩ ↦ ⟨K, hK, hxK, hxA⟩,
          fun ⟨K, hK, hxK, hxA⟩ ↦ ⟨hxA, K, hK, hxK⟩⟩
      rw [h1]
      exact Finset.card_biUnion fun K₁ h₁ K₂ h₂ hne ↦
        Finset.disjoint_left.mpr fun x ha hb ↦ Finset.disjoint_left.mp (hQ.2 h₁ h₂ hne)
          (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
    have hsum_PB : P.bVal = ∑ K ∈ Q, (K ∩ cliqueMatchingVerts P.B).card := by
      have h1 : cliqueMatchingVerts P.B = Q.biUnion (fun K ↦ K ∩ cliqueMatchingVerts P.B) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
        refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx.2⟩
        obtain ⟨K, hK, hxK⟩ := mem_cliqueMatchingVerts.mp (hBQ hx); exact ⟨K, hK, hxK, hx⟩
      change (cliqueMatchingVerts P.B).card = _
      nth_rw 1 [h1]
      exact Finset.card_biUnion fun K₁ h₁ K₂ h₂ hne ↦
        Finset.disjoint_left.mpr fun x ha hb ↦ Finset.disjoint_left.mp (hQ.2 h₁ h₂ hne)
          (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
    have hVQ_sum : VQ.card = ∑ K ∈ Q, K.card := by
      change cliqueMatchingSize Q = _; exact cliqueMatchingSize_eq_sum hQ.2
    have hsum_comb :
        ∑ K ∈ Q, (2 * (K ∩ P.A).card + (K ∩ cliqueMatchingVerts P.B).card) = ∑ K ∈ Q, K.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum_PA, ← hsum_PB, ← hVQ_sum, hsum_eq]
    obtain ⟨K, hKQ, hvK⟩ := mem_cliqueMatchingVerts.mp hv_VQ
    have hK_eq : 2 * (K ∩ P.A).card + (K ∩ cliqueMatchingVerts P.B).card = K.card := by
      by_contra hne
      have hsum_lt := Finset.sum_lt_sum (fun K' hK' ↦ hK_le K' hK')
        ⟨K, hKQ, lt_of_le_of_ne (hK_le K hKQ) hne⟩
      omega
    have hKA_ne0 : (K ∩ P.A).card ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_add] at hK_eq
      have hsub : K ∩ cliqueMatchingVerts P.B ⊆ K.erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hv_not (P.cliqueMatchingVerts_subset_verts
          (h ▸ (Finset.mem_inter.mp hx).2)), (Finset.mem_inter.mp hx).1⟩
      have hcard_er := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvK] at hcard_er
      have h2 := hQ.two_le_card hKQ; omega
    obtain ⟨w, hwKA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hKA_ne0)
    rw [Finset.mem_inter] at hwKA
    have hvw : v ≠ w := fun h ↦ hv_not (P.A_subset_verts (h ▸ hwKA.2))
    have hadj_vw : G.Adj v w := (hQ.isClique hKQ) hvK hwKA.1 hvw
    have h_not_uniq : ¬ (∀ u ∈ P.A, G.Adj v u → u = w) := fun huniq ↦ by
      obtain ⟨P', _, _, _, hb', heqv⟩ :=
        cimatching_swap_unique_neighbor_A P hv_not hwKA.2 hadj_vw huniq
      have hlt := (CIMatching.isReduced_iff.mp hRed) P' heqv; omega
    push Not at h_not_uniq
    obtain ⟨z, hzA, hadj_vz, hzw⟩ := h_not_uniq
    exact ⟨w, z, hzw.symm, hwKA.2, hzA, hadj_vw, hadj_vz⟩
  have hPA_ne : cliqueMatchingNumber G < Fintype.card V → P.A.Nonempty := fun hlt ↦ by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have ha0 : P.aVal = 0 := by change P.A.card = 0; rw [hemp, Finset.card_empty]
    have hb_le' : P.bVal ≤ cliqueMatchingNumber G :=
      cliqueMatchingSize_le_cliqueMatchingNumber P.cliqueMatching
    omega
  exact ⟨P, hL, hRed, hFree_mem, hAdj_free_not_A, hNotVerts, hPA_ne⟩

/-- Every finite block forest `G` admits an $L$-maximal `CI`-matching `P` attaining
`2 * P.aVal + P.bVal = 2 * Fintype.card V - cliqueMatchingNumber G`. -/
theorem exists_isLMaximal_eq_two_mul_card_sub_cliqueMatchingNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hforest : IsBlockForest G) :
    ∃ P : CIMatching G, P.IsLMaximal ∧
      2 * P.aVal + P.bVal = 2 * Fintype.card V - cliqueMatchingNumber G := by
  obtain ⟨P, hP⟩ := (blockForest_ci_induction (Fintype.card V) G le_rfl hforest).1
  refine ⟨P, CIMatching.isLMaximal_iff.mpr fun P' ↦ ?_, hP⟩
  exact (two_mul_aVal_add_bVal_le_two_mul_card_sub P').trans_eq hP.symm

/-- **Proposition `\label{pro:ci_bG}` (block-forest form)**: if `G` is a finite block forest and
`P` is an $L$-maximal `CI`-matching of `G`, then there exists a maximum clique matching `Q` of
`G` (`cliqueMatchingSize Q = cliqueMatchingNumber G`) with
`cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q` and `Finset.univ \ cliqueMatchingVerts Q ⊆ P.A`.
-/
theorem exists_cliqueMatching_of_isLMaximal_of_isBlockForest {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hforest : IsBlockForest G) {P : CIMatching G}
    (hL : P.IsLMaximal) :
    ∃ Q : Finset (Finset V), IsCliqueMatching G Q ∧
      cliqueMatchingSize Q = cliqueMatchingNumber G ∧
      cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q ∧
      Finset.univ \ cliqueMatchingVerts Q ⊆ P.A := by
  obtain ⟨Q, hQ, hQc, hBQ, hQA⟩ :=
    (blockForest_ci_induction (Fintype.card V) G le_rfl hforest).2 P hL
  exact ⟨Q, hQ, hQc, hBQ, fun x hx ↦ hQA x (Finset.mem_sdiff.mp hx).2⟩

/-- **Proposition `\label{pro:ci_bG}` (`Block.tex:169-175`)**: for every finite block graph `G`
and every $L$-maximal `CI`-matching `P`, there exists a maximum clique matching `Q` of `G` with
`cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q` and `Finset.univ \ cliqueMatchingVerts Q ⊆ P.A`.
-/
theorem exists_cliqueMatching_of_isLMaximal_of_isBlockGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : IsBlockGraph G) {P : CIMatching G}
    (hL : P.IsLMaximal) :
    ∃ Q : Finset (Finset V), IsCliqueMatching G Q ∧
      cliqueMatchingSize Q = cliqueMatchingNumber G ∧
      cliqueMatchingVerts P.B ⊆ cliqueMatchingVerts Q ∧
      Finset.univ \ cliqueMatchingVerts Q ⊆ P.A :=
  exists_cliqueMatching_of_isLMaximal_of_isBlockForest (isBlockForest_of_isBlockGraph hG) hL

/-- **Theorem `\label{the:blockgraph}` (block-forest `diagNu`)**: for every finite block forest
`G` and `1 ≤ k`, `diagNu G K k = (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1)`. -/
theorem diagNu_of_isBlockForest {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hforest : IsBlockForest G) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1) := by
  obtain ⟨P, -, hP⟩ := exists_isLMaximal_eq_two_mul_card_sub_cliqueMatchingNumber hforest
  obtain ⟨Q, hQ, hQc⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  have hlow := hP ▸ two_mul_aVal_add_bVal_mul_pred_le_diagNu P K hk
  have hup := diagNu_le_two_mul_card_sub_bVal (CIMatching.ofCliqueMatching G hQ) K hk
  have hQb : (CIMatching.ofCliqueMatching G hQ).bVal = cliqueMatchingNumber G := hQc
  rw [hQb] at hup
  exact le_antisymm hup hlow

/-- **Theorem `\label{the:blockgraph}` (block-forest `diagFThreshold`)**: for every finite block
forest `G`, $c_G(\mathfrak{m}) = 2|V| - b(G)$. -/
theorem diagFThreshold_of_isBlockForest {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hforest : IsBlockForest G) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = 2 * (Fintype.card V : ℝ) - (cliqueMatchingNumber G : ℝ) := by
  have h := diagFThreshold_eq_of_diagNu_eq G K (fun hk ↦ diagNu_of_isBlockForest hforest K hk)
  have hle : cliqueMatchingNumber G ≤ 2 * Fintype.card V :=
    (cliqueMatchingNumber_le_card G).trans (by omega)
  rwa [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at h

/-- **Theorem `\label{the:blockgraph}` (`diagNu`, `Block.tex:196-200`)**: for every finite block
graph `G` and `1 ≤ k`,
`diagNu G K k = (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1)`. -/
theorem diagNu_of_isBlockGraph {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsBlockGraph G)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1) :=
  diagNu_of_isBlockForest (isBlockForest_of_isBlockGraph hG) K hk

/-- **Theorem `\label{the:blockgraph}` (`diagFThreshold`, `Block.tex:196-200`)**: for every finite
block graph `G`, $c_G(\mathfrak{m}) = 2|V| - b(G)$. -/
theorem diagFThreshold_of_isBlockGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = 2 * (Fintype.card V : ℝ) - (cliqueMatchingNumber G : ℝ) :=
  diagFThreshold_of_isBlockForest (isBlockForest_of_isBlockGraph hG) K

end BlockForestCIMatchings

/-! ### 3. Cycles with Whiskers (`\label{thm:2cycleswithwhiskers}`) -/

section CyclesWithWhiskers

/-- A simple graph `G` is a *cycle with at least one whisker* on cycle vertex set `C`
(`Block.tex:313-314`) if `3 ≤ C.card`, `G.induce (C : Set V)` is isomorphic to
`SimpleGraph.cycleGraph C.card`, every vertex `w ∉ C` is a free vertex whose unique neighbor lies
in `C`, and there is at least one whisker tip `w ∉ C`. -/
@[expose] def IsCycleWithWhiskers {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop :=
  3 ≤ C.card ∧ Nonempty (G.induce (C : Set V) ≃g SimpleGraph.cycleGraph C.card) ∧
    (∀ w : V, w ∉ C → ∃ v ∈ C, G.neighborSet w = {v}) ∧ (∃ w : V, w ∉ C)

theorem isCycleWithWhiskers_def {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    IsCycleWithWhiskers G C ↔
      3 ≤ C.card ∧ Nonempty (G.induce (C : Set V) ≃g SimpleGraph.cycleGraph C.card) ∧
        (∀ w : V, w ∉ C → ∃ v ∈ C, G.neighborSet w = {v}) ∧ (∃ w : V, w ∉ C) := Iff.rfl

@[simp, grind =]
theorem isCycleWithWhiskers_iff {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    IsCycleWithWhiskers G C ↔
      3 ≤ C.card ∧ Nonempty (G.induce (C : Set V) ≃g SimpleGraph.cycleGraph C.card) ∧
        (∀ w : V, w ∉ C → ∃ v ∈ C, G.neighborSet w = {v}) ∧ (∃ w : V, w ∉ C) := Iff.rfl

private theorem isAcyclic_cycleGraph_induce_compl (n : ℕ) (hn : 2 ≤ n) (v₀ : Fin n) :
    ((SimpleGraph.cycleGraph n).induce ({v₀}ᶜ : Set (Fin n))).IsAcyclic := by
  have _ : NeZero n := ⟨by omega⟩
  have hne : ∀ z : ({v₀}ᶜ : Set (Fin n)), z.1 - v₀ ≠ 0 := fun z ↦ sub_ne_zero.mpr z.2
  have hpos : ∀ z : ({v₀}ᶜ : Set (Fin n)), 0 < (z.1 - v₀).val := fun z ↦
    Nat.pos_of_ne_zero (fun h ↦ hne z (Fin.ext h))
  let fFun : ({v₀}ᶜ : Set (Fin n)) → Fin (n - 1) := fun x ↦
    ⟨(x.1 - v₀).val - 1, by have hlt := (x.1 - v₀).isLt; have := hpos x; omega⟩
  have hf_inj : Function.Injective fFun := fun x y h ↦ by
    have hval : (x.1 - v₀).val = (y.1 - v₀).val := by
      have h' := congrArg Fin.val h; dsimp only [fFun] at h'
      have := hpos x; have := hpos y; omega
    exact Subtype.ext (sub_left_inj.mp (Fin.ext hval))
  have hadj_aux : ∀ {a b : Fin n}, a ≠ 0 → b ≠ 0 → (a - b).val = 1 → a.val = b.val + 1 := by
    intro a b ha hb hab
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h ↦ ha (Fin.ext h))
    rw [Fin.val_sub] at hab
    by_cases hle : b.val ≤ a.val
    · have heq : n - b.val + a.val = n + (a.val - b.val) := by have := b.isLt; omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := a.isLt; omega)] at hab; omega
    · have hlt : a.val < b.val := Nat.lt_of_not_le hle
      have hlt_n : n - b.val + a.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt_n] at hab; have := b.isLt; omega
  let f : (SimpleGraph.cycleGraph n).induce ({v₀}ᶜ : Set (Fin n)) →g
      SimpleGraph.pathGraph (n - 1) :=
    { toFun := fFun
      map_rel' := by
        intro x y hxy
        change (SimpleGraph.cycleGraph n).Adj x.1 y.1 at hxy
        rw [SimpleGraph.cycleGraph_adj'] at hxy
        rw [SimpleGraph.pathGraph_adj]; dsimp only [fFun]
        have := hpos x; have := hpos y
        rcases hxy with h | h
        · have heq := hadj_aux (hne x) (hne y) (by rwa [sub_sub_sub_cancel_right]); right; omega
        · have heq := hadj_aux (hne y) (hne x) (by rwa [sub_sub_sub_cancel_right]); left; omega }
  exact (SimpleGraph.isAcyclic_pathGraph (n - 1)).comap f hf_inj

/-- Deleting any whisker `{u, v}` (`u ∉ C`, `G.neighborSet u = {v}`) from a cycle with whiskers
yields an acyclic graph (in particular a block forest). -/
theorem isAcyclic_induce_compl_whisker_of_isCycleWithWhiskers {V : Type*} {G : SimpleGraph V}
    {C : Finset V} (hG : IsCycleWithWhiskers G C) {u v : V} (huC : u ∉ C)
    (huv : G.neighborSet u = {v}) :
    (G.induce ({u, v}ᶜ : Set V)).IsAcyclic := by
  classical
  rcases hG with ⟨hC3, ⟨e⟩, hwhi, -⟩
  have hvC : v ∈ C := by
    obtain ⟨v', hv', huv'⟩ := hwhi u huC
    have hsing : ({v} : Set V) = {v'} := huv.symm.trans huv'
    have hvv' : v ∈ ({v'} : Set V) := hsing ▸ Set.mem_singleton v
    rwa [Set.mem_singleton_iff.mp hvv']
  intro a p hp
  have hp_mem_C : ∀ x ∈ p.support, x.1 ∈ C := fun x hx ↦ by
    by_contra hxC
    obtain ⟨w', -, hxw'⟩ := hwhi x.1 hxC
    let q := p.rotate x hx; have hq : q.IsCycle := hp.rotate hx
    have h1 : q.snd.1 ∈ G.neighborSet x.1 := q.adj_snd hq.not_nil
    have h2 : q.penultimate.1 ∈ G.neighborSet x.1 := (q.adj_penultimate hq.not_nil).symm
    rw [hxw', Set.mem_singleton_iff] at h1 h2
    exact hq.snd_ne_penultimate (Subtype.ext (h1.trans h2.symm))
  let T : Set V := (C : Set V) \ {v}
  have hp_mem_T : ∀ x ∈ p.support, x.1 ∈ T := fun x hx ↦
    ⟨hp_mem_C x hx, fun hxv ↦ x.2 (by simp [Set.mem_singleton_iff.mp hxv])⟩
  let qG := p.map (SimpleGraph.Embedding.induce ({u, v}ᶜ : Set V)).toHom
  have hqG : qG.IsCycle := hp.map Subtype.val_injective
  have hqG_T : ∀ z ∈ qG.support, z ∈ T := fun z hz ↦ by
    dsimp only [qG] at hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz; exact hp_mem_T x hx
  let qT := qG.induce T hqG_T
  have hqT_map : qT.map (SimpleGraph.Embedding.induce T).toHom = qG :=
    SimpleGraph.Walk.map_induce qG hqG_T
  have hqT : qT.IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp (by rwa [hqT_map])
  let v₀ : Fin C.card := e ⟨v, hvC⟩
  let g : G.induce T →g (SimpleGraph.cycleGraph C.card).induce ({v₀}ᶜ : Set (Fin C.card)) :=
    { toFun := fun x ↦ ⟨e ⟨x.1, x.2.1⟩, fun hmem ↦ by
        rw [Set.mem_singleton_iff] at hmem
        exact x.2.2 (congrArg Subtype.val (e.injective hmem))⟩
      map_rel' := fun {_ _} hxy ↦ e.map_rel_iff.mpr hxy }
  have hg_inj : Function.Injective g := fun x y h ↦ by
    have h1 : e ⟨x.1, x.2.1⟩ = e ⟨y.1, y.2.1⟩ := congrArg Subtype.val h
    have h2 : (⟨x.1, x.2.1⟩ : (C : Set V)) = ⟨y.1, y.2.1⟩ := e.injective h1
    exact Subtype.ext (congrArg (fun z : (C : Set V) ↦ z.1) h2)
  exact isAcyclic_cycleGraph_induce_compl C.card (by omega) v₀ _ (hqT.map hg_inj)

/-- **Theorem `\label{thm:2cycleswithwhiskers}` (`diagNu`, `Block.tex:313-318`)**: every finite
cycle with at least one whisker `G` satisfies
`diagNu G K k = (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1)` for `1 ≤ k`. -/
theorem diagNu_of_isCycleWithWhiskers {V : Type*} [Fintype V] {G : SimpleGraph V}
    {C : Finset V} (hG : IsCycleWithWhiskers G C) (K : Type*) [CommRing K] [Nontrivial K]
    {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1) := by
  classical
  obtain ⟨u, huC⟩ := hG.2.2.2
  obtain ⟨v, _, huv⟩ := hG.2.2.1 u huC
  have hcyc : (G.induce ({u, v}ᶜ : Set V)).IsAcyclic :=
    isAcyclic_induce_compl_whisker_of_isCycleWithWhiskers hG huC huv
  have hforest : IsBlockForest (G.induce ({u, v}ᶜ : Set V)) := IsAcyclic.isBlockForest hcyc
  let _ : Fintype ({u, v}ᶜ : Set V) := Fintype.ofFinite ({u, v}ᶜ : Set V)
  obtain ⟨hdeg, hadj⟩ := neighborSet_eq_singleton_iff_degree_eq_one_and_adj.mp huv
  have hcard : Fintype.card ({u, v}ᶜ : Set V) + 2 = Fintype.card V := card_compl_pair hadj.ne
  have hb_eq : cliqueMatchingNumber G = cliqueMatchingNumber (G.induce ({u, v}ᶜ : Set V)) + 2 :=
    cliqueMatchingNumber_induce_sdiff_whisker hadj hdeg
  have hbH_le : cliqueMatchingNumber (G.induce ({u, v}ᶜ : Set V)) ≤
      Fintype.card ({u, v}ᶜ : Set V) :=
    cliqueMatchingNumber_le_card _
  rw [diagNu_whisker G huv K hk, diagNu_of_isBlockForest hforest K hk, ← add_mul]
  congr 1; omega

/-- **Theorem `\label{thm:2cycleswithwhiskers}` (`diagFThreshold`, `Block.tex:313-318`)**: every
finite cycle with at least one whisker `G` satisfies $c_G(\mathfrak{m}) = 2|V| - b(G)$. -/
theorem diagFThreshold_of_isCycleWithWhiskers {V : Type*} [Fintype V] {G : SimpleGraph V}
    {C : Finset V} (hG : IsCycleWithWhiskers G C) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = 2 * (Fintype.card V : ℝ) - (cliqueMatchingNumber G : ℝ) := by
  have h := diagFThreshold_eq_of_diagNu_eq G K
    (fun hk ↦ diagNu_of_isCycleWithWhiskers hG K hk)
  have hle : cliqueMatchingNumber G ≤ 2 * Fintype.card V :=
    (cliqueMatchingNumber_le_card G).trans (by omega)
  rwa [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at h

end CyclesWithWhiskers

end Papers.arxiv_2608_28083
