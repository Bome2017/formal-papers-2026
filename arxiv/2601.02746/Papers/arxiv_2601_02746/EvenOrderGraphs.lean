module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import Papers.arxiv_2601_02746.Defs
public import Papers.arxiv_2601_02746.Reformulation

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Even-Order Graphs `E₈`, `E₁₀`, and `E₁₂`

Formalizes Section 4.2 (Definition 4.2, Figure 5, Theorem 6, Theorem 7, and Corollary 4.1) of
Akansha–Sivakumar (`arXiv:2601.02746v1`) inside `namespace Papers.arxiv_2601_02746` under
standard Lean axioms.

## Main declarations

- **Definition 4.2 (`def:evenverticesgraph`)**: `IsEvenOrderDesign` and structural properties
  (`card_eq_two_mul`, `connected`, `two_le_degree_and_ne_three`, `forall_triangle`,
  `not_isBipartite`, `not_isRegular`, `diam_eq_two`, `satisfiesCounterexampleConds`,
  `hasAckRowSpaceVec_of_adjNullity_eq_one`).
- **Figure 5 (`fig:custom_graph_labeled_8`)**: `evenGraph8`, `evenGraph10`, `evenGraph12`, degree
  sequences, and `IsEvenOrderDesign` proofs for `k = 4, 5, 6`.
- **Theorem 6 (`subsec:Ennutgraphs`), Theorem 7 & Corollary 4.1 (`acknut`)**:
  `evenGraph8_isNutGraph`, `evenGraph10_isNutGraph`, `evenGraph12_isCoreGraph`,
  `evenGraph12_adjNullity_eq_two`, `evenGraph12_adjMatrix_rank`, `evenGraph12_not_isNutGraph`,
  `*_satisfiesCounterexampleConds`, and `*_hasAckRowSpaceVec`.

## Source correspondence & errata

Corresponds to `arxivsub.tex` (lines 594–812). Theorem 6 claims
`E₁₂` is a nut graph via `x = (1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 2, 1)ᵀ ∈ ker A(E₁₂)`, which
proves `evenGraph12.IsCoreGraph` but not nullity `1`. Actually `evenGraph12` has rank `10` and
nullity `2` (`evenGraph12_adjNullity_eq_two`), with independent kernel vector
`(1, -1, -2, -1, -1, -1, 1, 1, 0, 1, 3, 0)ᵀ` vanishing at `8, 11`, so `¬ evenGraph12.IsNutGraph`.
Theorem 7 (`E₁₂ ∈ 𝒞`) and Corollary 4.1 (`HasAckRowSpaceVec`, via `{1, 2, 10}`) still hold.
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

/-! ### 1. Definition 4.2 (`IsEvenOrderDesign`) and General Properties -/

/-- Structural specification of Definition 4.2 (`def:evenverticesgraph`): a finite graph `G`
parameterized by `k ≥ 4` partitioned into a dominating vertex `vdom`, adjacent vertices `s₅`
(degree `5`) and `s₆` (degree `6`), a `k`-element set `V₄` of degree-`4` vertices each having a
`V₄`-neighbor (with at least one adjacent to both `s₅` and `s₆`), and a `(k - 3)`-element set `V₂`
of degree-`2` vertices (with at least one adjacent to `s₅`). -/
def IsEvenOrderDesign {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  4 ≤ k ∧ ∃ (vdom s₅ s₆ : V) (V₄ V₂ : Finset V),
    vdom ≠ s₅ ∧ vdom ≠ s₆ ∧ s₅ ≠ s₆ ∧ vdom ∉ V₄ ∧ s₅ ∉ V₄ ∧ s₆ ∉ V₄ ∧
    vdom ∉ V₂ ∧ s₅ ∉ V₂ ∧ s₆ ∉ V₂ ∧ Disjoint V₄ V₂ ∧
    (∀ v : V, v = vdom ∨ v = s₅ ∨ v = s₆ ∨ v ∈ V₄ ∨ v ∈ V₂) ∧ V₄.card = k ∧ V₂.card = k - 3 ∧
    G.IsUniversal vdom ∧ G.Adj s₅ s₆ ∧ (∀ u ∈ V₄, ∃ u' ∈ V₄, u' ≠ u ∧ G.Adj u u') ∧
    (∃ u ∈ V₄, G.Adj u s₅ ∧ G.Adj u s₆) ∧ (∃ w ∈ V₂, G.Adj w s₅) ∧
    (∃ _ : DecidableRel G.Adj, G.degree s₅ = 5 ∧ G.degree s₆ = 6 ∧
      (∀ u ∈ V₄, G.degree u = 4) ∧ (∀ w ∈ V₂, G.degree w = 2))

/-- Definitional expansion of `IsEvenOrderDesign`. -/
theorem isEvenOrderDesign_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsEvenOrderDesign G k = (4 ≤ k ∧ ∃ (vdom s₅ s₆ : V) (V₄ V₂ : Finset V),
      vdom ≠ s₅ ∧ vdom ≠ s₆ ∧ s₅ ≠ s₆ ∧ vdom ∉ V₄ ∧ s₅ ∉ V₄ ∧ s₆ ∉ V₄ ∧
      vdom ∉ V₂ ∧ s₅ ∉ V₂ ∧ s₆ ∉ V₂ ∧ Disjoint V₄ V₂ ∧
      (∀ v : V, v = vdom ∨ v = s₅ ∨ v = s₆ ∨ v ∈ V₄ ∨ v ∈ V₂) ∧ V₄.card = k ∧ V₂.card = k - 3 ∧
      G.IsUniversal vdom ∧ G.Adj s₅ s₆ ∧ (∀ u ∈ V₄, ∃ u' ∈ V₄, u' ≠ u ∧ G.Adj u u') ∧
      (∃ u ∈ V₄, G.Adj u s₅ ∧ G.Adj u s₆) ∧ (∃ w ∈ V₂, G.Adj w s₅) ∧
      (∃ _ : DecidableRel G.Adj, G.degree s₅ = 5 ∧ G.degree s₆ = 6 ∧
        (∀ u ∈ V₄, G.degree u = 4) ∧ (∀ w ∈ V₂, G.degree w = 2))) := by rfl

private lemma degree_eq_of_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (f₁ f₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v f₁ = @SimpleGraph.degree V G v f₂ :=
  congrArg (@SimpleGraph.degree V G v) (Subsingleton.elim f₁ f₂)

/-- Characterization of `IsEvenOrderDesign` for any decidable adjacency instance. -/
@[simp]
theorem isEvenOrderDesign_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [inst : DecidableRel G.Adj] (k : ℕ) :
    IsEvenOrderDesign G k ↔ 4 ≤ k ∧ ∃ (vdom s₅ s₆ : V) (V₄ V₂ : Finset V),
      vdom ≠ s₅ ∧ vdom ≠ s₆ ∧ s₅ ≠ s₆ ∧ vdom ∉ V₄ ∧ s₅ ∉ V₄ ∧ s₆ ∉ V₄ ∧
      vdom ∉ V₂ ∧ s₅ ∉ V₂ ∧ s₆ ∉ V₂ ∧ Disjoint V₄ V₂ ∧
      (∀ v : V, v = vdom ∨ v = s₅ ∨ v = s₆ ∨ v ∈ V₄ ∨ v ∈ V₂) ∧ V₄.card = k ∧ V₂.card = k - 3 ∧
      G.IsUniversal vdom ∧ G.Adj s₅ s₆ ∧ (∀ u ∈ V₄, ∃ u' ∈ V₄, u' ≠ u ∧ G.Adj u u') ∧
      (∃ u ∈ V₄, G.Adj u s₅ ∧ G.Adj u s₆) ∧ (∃ w ∈ V₂, G.Adj w s₅) ∧
      G.degree s₅ = 5 ∧ G.degree s₆ = 6 ∧
      (∀ u ∈ V₄, G.degree u = 4) ∧ (∀ w ∈ V₂, G.degree w = 2) := by
  rw [isEvenOrderDesign_def]
  refine and_congr_right fun _ ↦ ?_
  iterate 5 refine exists_congr fun _ ↦ ?_
  iterate 18 refine and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨_, h5, h6, h4, h2⟩ ↦ ⟨?_, ?_, fun u hu ↦ ?_, fun w hw ↦ ?_⟩, fun h ↦ ⟨inst, h⟩⟩
  · rwa [degree_eq_of_fintype G _ _ _]
  · rwa [degree_eq_of_fintype G _ _ _]
  · have := h4 u hu; rwa [degree_eq_of_fintype G _ _ _]
  · have := h2 w hw; rwa [degree_eq_of_fintype G _ _ _]

/-- Any graph satisfying `IsEvenOrderDesign G k` has exactly `2 * k` vertices. -/
theorem IsEvenOrderDesign.card_eq_two_mul {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : IsEvenOrderDesign G k) : Fintype.card V = 2 * k := by
  classical
  obtain ⟨hk, vdom, s₅, s₆, V₄, V₂, hv5, hv6, h56, hvV4, h5V4, h6V4, hvV2, h5V2, h6V2,
    hdisj, hcov, hc4, hc2, _⟩ := (isEvenOrderDesign_iff G k).mp h
  have huniv : Finset.univ = insert vdom (insert s₅ (insert s₆ (V₄ ∪ V₂))) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    exact hcov v
  rw [← Finset.card_univ, huniv,
    Finset.card_insert_of_notMem (by simp [hv5, hv6, hvV4, hvV2]),
    Finset.card_insert_of_notMem (by simp [h56, h5V4, h5V2]),
    Finset.card_insert_of_notMem (by simp [h6V4, h6V2]),
    Finset.card_union_of_disjoint hdisj, hc4, hc2]; omega

/-- Any graph satisfying `IsEvenOrderDesign G k` is nontrivial. -/
theorem IsEvenOrderDesign.nontrivial {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : IsEvenOrderDesign G k) : Nontrivial V :=
  Fintype.one_lt_card_iff_nontrivial.mp (by have := h.1; have := h.card_eq_two_mul; omega)

/-- Any graph satisfying `IsEvenOrderDesign G k` is connected (via its universal vertex). -/
theorem IsEvenOrderDesign.connected {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : IsEvenOrderDesign G k) : G.Connected := by
  classical
  obtain ⟨_, vdom, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdom, _⟩ :=
    (isEvenOrderDesign_iff G k).mp h
  have : Nonempty V := ⟨vdom⟩
  have hreach : ∀ v : V, G.Reachable vdom v := fun v ↦
    if hv : vdom = v then hv ▸ Reachable.refl vdom else Adj.reachable (hdom hv)
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma degree_of_isUniversal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (hv : G.IsUniversal v) : G.degree v = Fintype.card V - 1 := by
  classical
  have hnf : G.neighborFinset v = Finset.univ.erase v := Finset.ext fun w ↦ by
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hadj ↦ hadj.ne.symm, fun hne ↦ hv hne.symm⟩
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

/-- Every vertex in an `IsEvenOrderDesign` graph has degree at least `2` and distinct from `3`. -/
theorem IsEvenOrderDesign.two_le_degree_and_ne_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (h : IsEvenOrderDesign G k) (v : V) :
    2 ≤ G.degree v ∧ G.degree v ≠ 3 := by
  obtain ⟨hk, vdom, s₅, s₆, V₄, V₂, _, _, _, _, _, _, _, _, _, _, hcov, _, _, hdom, _, _, _, _,
    h5, h6, h4, h2⟩ := (isEvenOrderDesign_iff G k).mp h
  have hcard := h.card_eq_two_mul
  rcases hcov v with rfl | rfl | rfl | hv4 | hv2
  · rw [degree_of_isUniversal G hdom, hcard]; omega
  · omega
  · omega
  · rw [h4 v hv4]; decide
  · rw [h2 v hv2]; decide

/-- Every vertex and every edge of an `IsEvenOrderDesign` graph lies in a triangle. -/
theorem IsEvenOrderDesign.forall_triangle {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : IsEvenOrderDesign G k) :
    (∀ v : V, ∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ G.Adj w v) ∧
      (∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) := by
  classical
  obtain ⟨_, vdom, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdom, _⟩ :=
    (isEvenOrderDesign_iff G k).mp h
  have hex_other : ∀ x y : V, G.Adj y x → ∃ w : V, w ≠ y ∧ G.Adj x w := fun x y hyx ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G x y).mpr hyx.symm),
        card_neighborFinset_eq_degree]
      have := (h.two_le_degree_and_ne_three x).1; omega)
    rw [Finset.mem_erase, mem_neighborFinset] at hw; exact ⟨w, hw.1, hw.2⟩
  have hedge : ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w := fun u v huv ↦ by
    by_cases hu : u = vdom
    · subst hu; obtain ⟨w, hne, hvw⟩ := hex_other v u huv; exact ⟨w, hdom hne.symm, hvw⟩
    · by_cases hv : v = vdom
      · subst hv; obtain ⟨w, hne, huw⟩ := hex_other u v huv.symm; exact ⟨w, huw, hdom hne.symm⟩
      · exact ⟨vdom, (hdom (Ne.symm hu)).symm, (hdom (Ne.symm hv)).symm⟩
  refine ⟨fun v ↦ ?_, hedge⟩
  have hnt := h.nontrivial
  obtain ⟨u, huv⟩ := h.connected.preconnected.exists_adj_of_nontrivial v
  obtain ⟨w, hvw, huw⟩ := hedge v u huv; exact ⟨u, w, huv, huw, hvw.symm⟩

/-- Any graph satisfying `IsEvenOrderDesign G k` is non-bipartite. -/
theorem IsEvenOrderDesign.not_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : IsEvenOrderDesign G k) : ¬ G.IsBipartite := by
  classical
  obtain ⟨_, vdom, s₅, s₆, _, _, hv5, hv6, _, _, _, _, _, _, _, _, _, _, _, hdom, h56, _⟩ :=
    (isEvenOrderDesign_iff G k).mp h
  rintro ⟨c⟩; have := c.valid (hdom hv5); have := c.valid (hdom hv6); have := c.valid h56
  have := (c vdom).isLt; have := (c s₅).isLt; have := (c s₆).isLt; omega

/-- Any graph satisfying `IsEvenOrderDesign G k` is non-regular (`degree s₅ = 5 ≠ 6 = degree s₆`).
-/
theorem IsEvenOrderDesign.not_isRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (h : IsEvenOrderDesign G k) :
    ¬ ∃ d : ℕ, G.IsRegularOfDegree d := by
  obtain ⟨_, _, s₅, s₆, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h5, h6, _⟩ :=
    (isEvenOrderDesign_iff G k).mp h
  rintro ⟨d, hd⟩; have hd5 := hd s₅; have hd6 := hd s₆; omega

/-- Any graph satisfying `IsEvenOrderDesign G k` has diameter `2`. -/
theorem IsEvenOrderDesign.diam_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : IsEvenOrderDesign G k) : G.diam = 2 := by
  classical
  obtain ⟨hk, vdom, s₅, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdom, _, _, _, _,
    h5, _⟩ := (isEvenOrderDesign_iff G k).mp h
  have hnt := h.nontrivial; have hcard := h.card_eq_two_mul
  have hne_top : G ≠ ⊤ := fun htop ↦ by
    have hsub : Finset.univ.erase s₅ ⊆ G.neighborFinset s₅ := fun w hw ↦ by
      rw [mem_neighborFinset, htop, top_adj]; exact (Finset.mem_erase.mp hw).1.symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_neighborFinset_eq_degree, h5, hcard] at hle; omega
  have hecc : G.eccent vdom = 1 := (G.eccent_eq_one_iff vdom).mpr fun v hv ↦ hdom hv
  have hed_le : G.ediam ≤ 2 := (G.ediam_le_two_mul_eccent vdom).trans (by rw [hecc, mul_one])
  have hed_ne_top : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hed_le
  have hdiam_le : G.diam ≤ 2 :=
    Nat.cast_le.mp ((G.natCast_diam_eq_ediam_iff.mpr hed_ne_top).symm ▸ hed_le)
  have hdiam_ne0 : G.diam ≠ 0 := G.diam_ne_zero_of_ediam_ne_top hed_ne_top
  have hdiam_ne1 : G.diam ≠ 1 := G.diam_eq_one.not.mpr hne_top; omega

/-- Structural criterion for Theorem 7: any `IsEvenOrderDesign` graph that is a core graph with
`0` as a main eigenvalue lies in `𝒞` (`SatisfiesCounterexampleConds`). -/
theorem IsEvenOrderDesign.satisfiesCounterexampleConds {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (h : IsEvenOrderDesign G k)
    (hcore : G.IsCoreGraph) (hmain : G.IsMainEigenvalue 0) :
    SatisfiesCounterexampleConds G := by
  have htri := h.forall_triangle
  exact (satisfiesCounterexampleConds_iff G).mpr
    ⟨hcore, hmain, htri.1, htri.2, h.not_isRegular, h.connected, h.not_isBipartite,
      Or.inl h.diam_eq_two⟩

/-- Corollary 4.1 mechanism: an `IsEvenOrderDesign` graph of nullity `1` with a size-`3` zero-sum
subset satisfies `HasAckRowSpaceVec`, since no vertex has degree `3`. -/
theorem IsEvenOrderDesign.hasAckRowSpaceVec_of_adjNullity_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (h : IsEvenOrderDesign G k)
    (hnull : G.adjNullity = 1) {x : V → ℝ} (hx_ne : x ≠ 0) (hx_ker : G.adjMatrix ℝ *ᵥ x = 0)
    {S : Finset V} (hS_card : S.card = 3) (hS_sum : ∑ v ∈ S, x v = 0) :
    G.HasAckRowSpaceVec :=
  hasAckRowSpaceVec_of_isZeroSumSubset_of_forall_card_ne_degree hnull hx_ne hx_ker
    ((isZeroSumSubset_iff x S).mpr ⟨Finset.card_pos.mp (by omega), hS_sum⟩)
    (fun v hdeg ↦ (h.two_le_degree_and_ne_three v).2 (hdeg.symm.trans hS_card))

/-! ### 2. Figure 5 (`fig:custom_graph_labeled_8`): Concrete Graphs `E₈`, `E₁₀`, `E₁₂` -/

/-- Edge set of `E₈` (Figure 5, left, 0-indexed `0..7` for TikZ labels `1..8`). -/
def evenGraph8Edges : Finset (Sym2 (Fin 8)) :=
  { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(1, 2), s(2, 3),
    s(3, 4), s(4, 5), s(5, 6), s(6, 1), s(3, 7), s(3, 5), s(4, 6), s(1, 5), s(2, 5) }

/-- Definitional expansion of `evenGraph8Edges`. -/
theorem evenGraph8Edges_def :
    evenGraph8Edges = { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7),
      s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 1), s(3, 7), s(3, 5), s(4, 6),
      s(1, 5), s(2, 5) } := by rfl

/-- The `8`-vertex graph `E₈` from Figure 5 (`k = 4`). -/
def evenGraph8 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (evenGraph8Edges : Set (Sym2 (Fin 8)))

/-- Definitional expansion of `evenGraph8`. -/
theorem evenGraph8_def : evenGraph8 = fromEdgeSet (evenGraph8Edges : Set (Sym2 (Fin 8))) := by rfl

/-- Adjacency characterization for `evenGraph8`. -/
@[simp] theorem evenGraph8_adj (u v : Fin 8) :
    evenGraph8.Adj u v ↔ s(u, v) ∈ evenGraph8Edges ∧ u ≠ v := by
  rw [evenGraph8_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `evenGraph8`. -/
instance instDecidableRelEvenGraph8Adj : DecidableRel evenGraph8.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ evenGraph8Edges ∧ u ≠ v) (evenGraph8_adj u v).symm

private def evenGraph8Nbrs : Fin 8 → Finset (Fin 8) :=
  ![{1, 2, 3, 4, 5, 6, 7}, {0, 2, 5, 6}, {0, 1, 3, 5}, {0, 2, 4, 5, 7},
    {0, 3, 5, 6}, {0, 1, 2, 3, 4, 6}, {0, 1, 4, 5}, {0, 3}]

private lemma evenGraph8_neighborFinset (v : Fin 8) :
    evenGraph8.neighborFinset v = evenGraph8Nbrs v := by revert v; decide

/-- Degree sequence `[7, 4, 4, 5, 4, 6, 4, 2]` of `evenGraph8`. -/
theorem evenGraph8_degree (v : Fin 8) :
    evenGraph8.degree v = ![7, 4, 4, 5, 4, 6, 4, 2] v := by revert v; decide

/-- `evenGraph8` satisfies Definition 4.2 for `k = 4` (`vdom = 0`, `s₅ = 3`, `s₆ = 5`,
`V₄ = {1, 2, 4, 6}`, `V₂ = {7}`). -/
theorem isEvenOrderDesign_evenGraph8 : IsEvenOrderDesign evenGraph8 4 := by
  rw [isEvenOrderDesign_iff]
  refine ⟨by decide, 0, 3, 5, {1, 2, 4, 6}, {7}, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide,
    ?_, by decide, ?_, ⟨2, by decide⟩, ⟨7, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro w hw; fin_cases w <;> first | exact absurd rfl hw | decide
  · intro u hu; fin_cases u <;> simp at hu <;>
      first | exact ⟨2, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨6, by decide⟩
  · intro u hu; fin_cases u <;> simp_all [evenGraph8_degree]
  · intro w hw; fin_cases w <;> simp_all [evenGraph8_degree]

/-- Edge set of `E₁₀` (Figure 5, middle, 0-indexed `0..9` for TikZ labels `1..10`). -/
def evenGraph10Edges : Finset (Sym2 (Fin 10)) :=
  { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8), s(0, 9),
    s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 1), s(3, 8), s(5, 9),
    s(3, 5), s(4, 6), s(2, 7), s(1, 5) }

/-- Definitional expansion of `evenGraph10Edges`. -/
theorem evenGraph10Edges_def :
    evenGraph10Edges = { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7),
      s(0, 8), s(0, 9), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 1),
      s(3, 8), s(5, 9), s(3, 5), s(4, 6), s(2, 7), s(1, 5) } := by rfl

/-- The `10`-vertex graph `E₁₀` from Figure 5 (`k = 5`). -/
def evenGraph10 : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet (evenGraph10Edges : Set (Sym2 (Fin 10)))

/-- Definitional expansion of `evenGraph10`. -/
theorem evenGraph10_def :
    evenGraph10 = SimpleGraph.fromEdgeSet (evenGraph10Edges : Set (Sym2 (Fin 10))) := by rfl

/-- Adjacency characterization for `evenGraph10`. -/
@[simp] theorem evenGraph10_adj (u v : Fin 10) :
    evenGraph10.Adj u v ↔ s(u, v) ∈ evenGraph10Edges ∧ u ≠ v := by
  rw [evenGraph10_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `evenGraph10`. -/
instance instDecidableRelEvenGraph10Adj : DecidableRel evenGraph10.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ evenGraph10Edges ∧ u ≠ v) (evenGraph10_adj u v).symm

private def evenGraph10Nbrs : Fin 10 → Finset (Fin 10) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8, 9}, {0, 2, 5, 7}, {0, 1, 3, 7}, {0, 2, 4, 5, 8},
    {0, 3, 5, 6}, {0, 1, 3, 4, 6, 9}, {0, 4, 5, 7}, {0, 1, 2, 6}, {0, 3}, {0, 5}]

private lemma evenGraph10_neighborFinset (v : Fin 10) :
    evenGraph10.neighborFinset v = evenGraph10Nbrs v := by revert v; decide

/-- Degree sequence `[9, 4, 4, 5, 4, 6, 4, 4, 2, 2]` of `evenGraph10`. -/
theorem evenGraph10_degree (v : Fin 10) :
    evenGraph10.degree v = ![9, 4, 4, 5, 4, 6, 4, 4, 2, 2] v := by revert v; decide

/-- `evenGraph10` satisfies Definition 4.2 for `k = 5` (`vdom = 0`, `s₅ = 3`, `s₆ = 5`,
`V₄ = {1, 2, 4, 6, 7}`, `V₂ = {8, 9}`). -/
theorem isEvenOrderDesign_evenGraph10 : IsEvenOrderDesign evenGraph10 5 := by
  rw [isEvenOrderDesign_iff]
  refine ⟨by decide, 0, 3, 5, {1, 2, 4, 6, 7}, {8, 9}, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide,
    ?_, by decide, ?_, ⟨4, by decide⟩, ⟨8, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro w hw; fin_cases w <;> first | exact absurd rfl hw | decide
  · intro u hu; fin_cases u <;> simp at hu <;> first
      | exact ⟨2, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨4, by decide⟩
  · intro u hu; fin_cases u <;> simp_all [evenGraph10_degree]
  · intro w hw; fin_cases w <;> simp_all [evenGraph10_degree]

/-- Edge set of `E₁₂` (Figure 5, right, 0-indexed `0..11` for TikZ labels `1..12`). -/
def evenGraph12Edges : Finset (Sym2 (Fin 12)) :=
  { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8), s(0, 9),
    s(0, 10), s(0, 11), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 8),
    s(8, 1), s(1, 9), s(3, 10), s(5, 11), s(3, 5), s(4, 6), s(2, 7), s(5, 8) }

/-- Definitional expansion of `evenGraph12Edges`. -/
theorem evenGraph12Edges_def :
    evenGraph12Edges = { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7),
      s(0, 8), s(0, 9), s(0, 10), s(0, 11), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6),
      s(6, 7), s(7, 8), s(8, 1), s(1, 9), s(3, 10), s(5, 11), s(3, 5), s(4, 6), s(2, 7),
      s(5, 8) } := by rfl

/-- The `12`-vertex graph `E₁₂` from Figure 5 (`k = 6`). -/
def evenGraph12 : SimpleGraph (Fin 12) :=
  SimpleGraph.fromEdgeSet (evenGraph12Edges : Set (Sym2 (Fin 12)))

/-- Definitional expansion of `evenGraph12`. -/
theorem evenGraph12_def :
    evenGraph12 = SimpleGraph.fromEdgeSet (evenGraph12Edges : Set (Sym2 (Fin 12))) := by rfl

/-- Adjacency characterization for `evenGraph12`. -/
@[simp] theorem evenGraph12_adj (u v : Fin 12) :
    evenGraph12.Adj u v ↔ s(u, v) ∈ evenGraph12Edges ∧ u ≠ v := by
  rw [evenGraph12_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `evenGraph12`. -/
instance instDecidableRelEvenGraph12Adj : DecidableRel evenGraph12.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ evenGraph12Edges ∧ u ≠ v) (evenGraph12_adj u v).symm

private def evenGraph12Nbrs : Fin 12 → Finset (Fin 12) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, {0, 2, 8, 9}, {0, 1, 3, 7},
    {0, 2, 4, 5, 10}, {0, 3, 5, 6}, {0, 3, 4, 6, 8, 11}, {0, 4, 5, 7},
    {0, 2, 6, 8}, {0, 1, 5, 7}, {0, 1}, {0, 3}, {0, 5}]

private lemma evenGraph12_neighborFinset (v : Fin 12) :
    evenGraph12.neighborFinset v = evenGraph12Nbrs v := by revert v; decide

/-- Degree sequence `[11, 4, 4, 5, 4, 6, 4, 4, 4, 2, 2, 2]` of `evenGraph12`. -/
theorem evenGraph12_degree (v : Fin 12) :
    evenGraph12.degree v = ![11, 4, 4, 5, 4, 6, 4, 4, 4, 2, 2, 2] v := by revert v; decide

/-- `evenGraph12` satisfies Definition 4.2 for `k = 6` (`vdom = 0`, `s₅ = 3`, `s₆ = 5`,
`V₄ = {1, 2, 4, 6, 7, 8}`, `V₂ = {9, 10, 11}`). -/
theorem isEvenOrderDesign_evenGraph12 : IsEvenOrderDesign evenGraph12 6 := by
  rw [isEvenOrderDesign_iff]
  refine ⟨by decide, 0, 3, 5, {1, 2, 4, 6, 7, 8}, {9, 10, 11}, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide,
    by decide, ?_, by decide, ?_, ⟨4, by decide⟩, ⟨10, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro w hw; fin_cases w <;> first | exact absurd rfl hw | decide
  · intro u hu; fin_cases u <;> simp at hu <;> first
      | exact ⟨2, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨4, by decide⟩
  · intro u hu; fin_cases u <;> simp_all [evenGraph12_degree]
  · intro w hw; fin_cases w <;> simp_all [evenGraph12_degree]

/-! ### 3. Theorem 6 (`subsec:Ennutgraphs`) and Nullity-2 Erratum for `E₁₂` -/

private lemma sum_smul_adjMatrix_row_eq_mulVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    (∑ i : V, x i • G.adjMatrix ℝ i) = G.adjMatrix ℝ *ᵥ x := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, adjMatrix_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [adj_comm]

private lemma adjNullity_eq_one_of_ker_span {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx_ne : x ≠ 0)
    (hker : ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • x) :
    G.adjNullity = 1 := by
  have hx_mul : G.adjMatrix ℝ *ᵥ x = 0 := (hker x).mpr ⟨1, (one_smul ℝ x).symm⟩
  have hx_mem : (⟨x, hx_mul⟩ : LinearMap.ker (G.adjMatrix ℝ).mulVecLin) ≠ 0 :=
    fun h0 ↦ hx_ne (congrArg Subtype.val h0)
  rw [adjNullity_eq_finrank_ker, finrank_eq_one_iff_of_ne_zero' ⟨x, hx_mul⟩ hx_mem]
  rintro ⟨y, hy⟩; obtain ⟨c, hc⟩ := (hker y).mp hy; exact ⟨c, Subtype.ext hc.symm⟩

private lemma isNutGraph_of_ker_span {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx_ne : x ≠ 0) (hx_full : IsFullVector x)
    (hker : ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • x) :
    G.IsNutGraph := by
  rw [isNutGraph_iff]
  refine ⟨inferInstance, adjNullity_eq_one_of_ker_span G hx_ne hker, fun y hy hy_ne v ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (hker y).mp hy
  exact mul_ne_zero (fun hc0 ↦ hy_ne (by simp [hc0])) ((isFullVector_iff x).mp hx_full v)

/-- Explicit nowhere-zero kernel vector `(1, 1, -1, -1, -1, -1, 1, 2)ᵀ` of `evenGraph8`. -/
def evenGraph8KerVec : Fin 8 → ℝ := ![1, 1, -1, -1, -1, -1, 1, 2]

/-- Definitional expansion of `evenGraph8KerVec`. -/
theorem evenGraph8KerVec_def : evenGraph8KerVec = ![1, 1, -1, -1, -1, -1, 1, 2] := by rfl

/-- `evenGraph8KerVec` is nonzero. -/
theorem evenGraph8KerVec_ne_zero : evenGraph8KerVec ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 0; norm_num [evenGraph8KerVec_def] at h

/-- `evenGraph8KerVec` is nowhere zero. -/
theorem evenGraph8KerVec_isFull : IsFullVector evenGraph8KerVec :=
  (isFullVector_iff evenGraph8KerVec).mpr fun v ↦ by
    fin_cases v <;> norm_num [evenGraph8KerVec_def]

/-- `⟨evenGraph8KerVec, e⟩ = 1 ≠ 0`. -/
theorem evenGraph8KerVec_sum_eq_one : ∑ v : Fin 8, evenGraph8KerVec v = 1 := by
  simp [Fin.sum_univ_eight, evenGraph8KerVec_def]; norm_num

/-- Characterization of the real adjacency kernel of `evenGraph8`. -/
theorem evenGraph8_ker_iff (y : Fin 8 → ℝ) :
    evenGraph8.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • evenGraph8KerVec := by
  constructor
  · intro hy
    have row : ∀ k : Fin 8, ∑ w ∈ evenGraph8Nbrs k, y w = 0 := fun k ↦ by
      simpa [adjMatrix_mulVec_apply, evenGraph8_neighborFinset k] using congrFun hy k
    have r0 := row 0; have r1 := row 1; have r2 := row 2; have r3 := row 3
    have r4 := row 4; have r5 := row 5; have r6 := row 6; have r7 := row 7
    simp only [evenGraph8Nbrs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Fin.reduceEq, or_self,
      not_false_eq_true] at r0 r1 r2 r3 r4 r5 r6 r7
    refine ⟨y 0, ?_⟩; ext i; fin_cases i <;> simp [evenGraph8KerVec_def] <;> linarith
  · rintro ⟨c, rfl⟩
    ext i; rw [adjMatrix_mulVec_apply, Pi.zero_apply, evenGraph8_neighborFinset i]
    fin_cases i <;> simp [evenGraph8Nbrs, evenGraph8KerVec_def] <;> ring

/-- `evenGraph8KerVec` lies in `ker (evenGraph8.adjMatrix ℝ)`. -/
theorem evenGraph8KerVec_mulVec : evenGraph8.adjMatrix ℝ *ᵥ evenGraph8KerVec = 0 :=
  (evenGraph8_ker_iff evenGraph8KerVec).mpr ⟨1, (one_smul ℝ evenGraph8KerVec).symm⟩

/-- Row dependency `a¹ + a² + 2a⁸ + a⁷ - a³ - a⁴ - a⁵ - a⁶ = 0` for `evenGraph8` (0-indexed). -/
theorem evenGraph8_row_dependency :
    evenGraph8.adjMatrix ℝ 0 + evenGraph8.adjMatrix ℝ 1 + (2 : ℝ) • evenGraph8.adjMatrix ℝ 7 +
      evenGraph8.adjMatrix ℝ 6 - evenGraph8.adjMatrix ℝ 2 - evenGraph8.adjMatrix ℝ 3 -
      evenGraph8.adjMatrix ℝ 4 - evenGraph8.adjMatrix ℝ 5 = 0 := by
  have h := (sum_smul_adjMatrix_row_eq_mulVec evenGraph8 evenGraph8KerVec).trans
    evenGraph8KerVec_mulVec
  simp only [Fin.sum_univ_eight, evenGraph8KerVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_smul, neg_smul] at h
  rw [← h]; ext j; simp; ring

/-- `evenGraph8` has real adjacency nullity `1`. -/
theorem evenGraph8_adjNullity : evenGraph8.adjNullity = 1 :=
  adjNullity_eq_one_of_ker_span evenGraph8 evenGraph8KerVec_ne_zero evenGraph8_ker_iff

/-- **Theorem 6 (`k = 4`)**: `evenGraph8` is a nut graph. -/
theorem evenGraph8_isNutGraph : evenGraph8.IsNutGraph :=
  isNutGraph_of_ker_span evenGraph8 evenGraph8KerVec_ne_zero evenGraph8KerVec_isFull
    evenGraph8_ker_iff

/-- Nowhere-zero kernel vector `(1, -1, -1, -1, -1, -1, 1, 1, 2, 1)ᵀ` of `evenGraph10`. -/
def evenGraph10KerVec : Fin 10 → ℝ := ![1, -1, -1, -1, -1, -1, 1, 1, 2, 1]

/-- Definitional expansion of `evenGraph10KerVec`. -/
theorem evenGraph10KerVec_def : evenGraph10KerVec = ![1, -1, -1, -1, -1, -1, 1, 1, 2, 1] := by rfl

/-- `evenGraph10KerVec` is nonzero. -/
theorem evenGraph10KerVec_ne_zero : evenGraph10KerVec ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 0; norm_num [evenGraph10KerVec_def] at h

/-- `evenGraph10KerVec` is nowhere zero. -/
theorem evenGraph10KerVec_isFull : IsFullVector evenGraph10KerVec :=
  (isFullVector_iff evenGraph10KerVec).mpr fun v ↦ by
    fin_cases v <;> norm_num [evenGraph10KerVec_def]

/-- `⟨evenGraph10KerVec, e⟩ = 1 ≠ 0`. -/
theorem evenGraph10KerVec_sum_eq_one : ∑ v : Fin 10, evenGraph10KerVec v = 1 := by
  simp [Fin.sum_univ_succ, evenGraph10KerVec_def]; norm_num

/-- Characterization of the real adjacency kernel of `evenGraph10`. -/
theorem evenGraph10_ker_iff (y : Fin 10 → ℝ) :
    evenGraph10.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • evenGraph10KerVec := by
  constructor
  · intro hy
    have row : ∀ k : Fin 10, ∑ w ∈ evenGraph10Nbrs k, y w = 0 := fun k ↦ by
      simpa [adjMatrix_mulVec_apply, evenGraph10_neighborFinset k] using congrFun hy k
    have r0 := row 0; have r1 := row 1; have r2 := row 2; have r3 := row 3; have r4 := row 4
    have r5 := row 5; have r6 := row 6; have r7 := row 7; have r8 := row 8; have r9 := row 9
    simp only [evenGraph10Nbrs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Fin.reduceEq, or_self,
      not_false_eq_true] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
    refine ⟨y 0, ?_⟩; ext i; fin_cases i <;> simp [evenGraph10KerVec_def] <;> linarith
  · rintro ⟨c, rfl⟩
    ext i; rw [adjMatrix_mulVec_apply, Pi.zero_apply, evenGraph10_neighborFinset i]
    fin_cases i <;> simp [evenGraph10Nbrs, evenGraph10KerVec_def] <;> ring

/-- `evenGraph10KerVec` lies in `ker (evenGraph10.adjMatrix ℝ)`. -/
theorem evenGraph10KerVec_mulVec : evenGraph10.adjMatrix ℝ *ᵥ evenGraph10KerVec = 0 :=
  (evenGraph10_ker_iff evenGraph10KerVec).mpr ⟨1, (one_smul ℝ evenGraph10KerVec).symm⟩

/-- Row dependency `a¹ + a⁷ + a⁸ + 2a⁹ + a¹⁰ - a² - a³ - a⁴ - a⁵ - a⁶ = 0` for `evenGraph10`
(0-indexed). -/
theorem evenGraph10_row_dependency :
    evenGraph10.adjMatrix ℝ 0 + evenGraph10.adjMatrix ℝ 6 + evenGraph10.adjMatrix ℝ 7 +
      (2 : ℝ) • evenGraph10.adjMatrix ℝ 8 + evenGraph10.adjMatrix ℝ 9 -
      evenGraph10.adjMatrix ℝ 1 - evenGraph10.adjMatrix ℝ 2 - evenGraph10.adjMatrix ℝ 3 -
      evenGraph10.adjMatrix ℝ 4 - evenGraph10.adjMatrix ℝ 5 = 0 := by
  have h := (sum_smul_adjMatrix_row_eq_mulVec evenGraph10 evenGraph10KerVec).trans
    evenGraph10KerVec_mulVec
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, evenGraph10KerVec_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ, one_smul, neg_smul] at h
  rw [← h]; ext j; simp; ring

/-- `evenGraph10` has real adjacency nullity `1`. -/
theorem evenGraph10_adjNullity : evenGraph10.adjNullity = 1 :=
  adjNullity_eq_one_of_ker_span evenGraph10 evenGraph10KerVec_ne_zero evenGraph10_ker_iff

/-- **Theorem 6 (`k = 5`)**: `evenGraph10` is a nut graph. -/
theorem evenGraph10_isNutGraph : evenGraph10.IsNutGraph :=
  isNutGraph_of_ker_span evenGraph10 evenGraph10KerVec_ne_zero evenGraph10KerVec_isFull
    evenGraph10_ker_iff

/-- The nowhere-zero kernel vector `(1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 2, 1)ᵀ` exhibited in
Theorem 6 for `evenGraph12`. -/
def evenGraph12KerVec : Fin 12 → ℝ := ![1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 2, 1]

/-- Definitional expansion of `evenGraph12KerVec`. -/
theorem evenGraph12KerVec_def :
    evenGraph12KerVec = ![1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 2, 1] := by rfl

/-- Second linearly independent kernel vector `(1, -1, -2, -1, -1, -1, 1, 1, 0, 1, 3, 0)ᵀ` of
`evenGraph12`, vanishing at vertices `8` and `11`. -/
def evenGraph12KerVecAlt : Fin 12 → ℝ := ![1, -1, -2, -1, -1, -1, 1, 1, 0, 1, 3, 0]

/-- Definitional expansion of `evenGraph12KerVecAlt`. -/
theorem evenGraph12KerVecAlt_def :
    evenGraph12KerVecAlt = ![1, -1, -2, -1, -1, -1, 1, 1, 0, 1, 3, 0] := by rfl

/-- `evenGraph12KerVec` is nonzero. -/
theorem evenGraph12KerVec_ne_zero : evenGraph12KerVec ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 0; norm_num [evenGraph12KerVec_def] at h

/-- `evenGraph12KerVec` is nowhere zero. -/
theorem evenGraph12KerVec_isFull : IsFullVector evenGraph12KerVec :=
  (isFullVector_iff evenGraph12KerVec).mpr fun v ↦ by
    fin_cases v <;> norm_num [evenGraph12KerVec_def]

/-- `⟨evenGraph12KerVec, e⟩ = 1 ≠ 0`. -/
theorem evenGraph12KerVec_sum_eq_one : ∑ v : Fin 12, evenGraph12KerVec v = 1 := by
  simp [Fin.sum_univ_succ, evenGraph12KerVec_def]; norm_num

/-- Exact parameterization of `ker (evenGraph12.adjMatrix ℝ)` by `(y 0, y 2)`. -/
theorem evenGraph12_ker_iff (y : Fin 12 → ℝ) :
    evenGraph12.adjMatrix ℝ *ᵥ y = 0 ↔
      y = ![y 0, -y 0, y 2, -y 0, -y 0, -y 0, y 0, y 0,
        -2 * y 0 - y 2, y 0, y 0 - y 2, 2 * y 0 + y 2] := by
  constructor
  · intro hy
    have row : ∀ k : Fin 12, ∑ w ∈ evenGraph12Nbrs k, y w = 0 := fun k ↦ by
      simpa [adjMatrix_mulVec_apply, evenGraph12_neighborFinset k] using congrFun hy k
    have r0 := row 0; have r1 := row 1; have r2 := row 2; have r3 := row 3
    have r4 := row 4; have r5 := row 5; have r6 := row 6; have r7 := row 7
    have r8 := row 8; have r9 := row 9; have r10 := row 10; have r11 := row 11
    simp only [evenGraph12Nbrs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    ext i; fin_cases i <;> simp <;> linarith
  · intro hy
    rw [hy]; ext i; rw [adjMatrix_mulVec_apply, Pi.zero_apply, evenGraph12_neighborFinset i]
    fin_cases i <;> simp [evenGraph12Nbrs] <;> ring

/-- `evenGraph12KerVec` lies in `ker (evenGraph12.adjMatrix ℝ)`. -/
theorem evenGraph12KerVec_mulVec : evenGraph12.adjMatrix ℝ *ᵥ evenGraph12KerVec = 0 := by
  rw [evenGraph12_ker_iff]; ext i; fin_cases i <;> norm_num [evenGraph12KerVec_def]

/-- `evenGraph12KerVecAlt` lies in `ker (evenGraph12.adjMatrix ℝ)`. -/
theorem evenGraph12KerVecAlt_mulVec : evenGraph12.adjMatrix ℝ *ᵥ evenGraph12KerVecAlt = 0 := by
  rw [evenGraph12_ker_iff]; ext i; fin_cases i <;> norm_num [evenGraph12KerVecAlt_def]

/-- `evenGraph12KerVecAlt` is nonzero and vanishes at vertices `8` and `11`. -/
theorem evenGraph12KerVecAlt_vanishes :
    evenGraph12KerVecAlt ≠ 0 ∧ evenGraph12KerVecAlt 8 = 0 ∧ evenGraph12KerVecAlt 11 = 0 :=
  ⟨fun h0 ↦ by have h := congrFun h0 0; norm_num [evenGraph12KerVecAlt_def] at h,
    by norm_num [evenGraph12KerVecAlt_def], by norm_num [evenGraph12KerVecAlt_def]⟩

/-- Row dependency `a¹ + a⁷ + a⁸ + 2a¹¹ + a¹⁰ + a¹² - a² - a³ - a⁴ - a⁵ - a⁶ - a⁹ = 0` for
`evenGraph12` (0-indexed). -/
theorem evenGraph12_row_dependency :
    evenGraph12.adjMatrix ℝ 0 + evenGraph12.adjMatrix ℝ 6 + evenGraph12.adjMatrix ℝ 7 +
      (2 : ℝ) • evenGraph12.adjMatrix ℝ 10 + evenGraph12.adjMatrix ℝ 9 +
      evenGraph12.adjMatrix ℝ 11 - evenGraph12.adjMatrix ℝ 1 - evenGraph12.adjMatrix ℝ 2 -
      evenGraph12.adjMatrix ℝ 3 - evenGraph12.adjMatrix ℝ 4 - evenGraph12.adjMatrix ℝ 5 -
      evenGraph12.adjMatrix ℝ 8 = 0 := by
  have h := (sum_smul_adjMatrix_row_eq_mulVec evenGraph12 evenGraph12KerVec).trans
    evenGraph12KerVec_mulVec
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, evenGraph12KerVec_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ, one_smul, neg_smul] at h
  rw [← h]; ext j; simp; ring

/-- `evenGraph12KerVec` and `evenGraph12KerVecAlt` are linearly independent in `Fin 12 → ℝ`. -/
theorem evenGraph12_linearIndependent_kerVecs :
    LinearIndependent ℝ ![evenGraph12KerVec, evenGraph12KerVecAlt] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congrFun hc 0; have h2 := congrFun hc 2
  simp [Fin.sum_univ_two, evenGraph12KerVec_def, evenGraph12KerVecAlt_def] at h0 h2
  fin_cases i <;> dsimp <;> linarith

/-- **Verified erratum (`E₁₂` has nullity `2`)**: the real adjacency kernel of `evenGraph12` is
`2`-dimensional. -/
theorem evenGraph12_adjNullity_eq_two : evenGraph12.adjNullity = 2 := by
  rw [adjNullity_eq_finrank_ker]
  let e : LinearMap.ker (evenGraph12.adjMatrix ℝ).mulVecLin ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun ⟨y, _⟩ ↦ ![y 0, y 2]
      invFun := fun c ↦ ⟨![c 0, -c 0, c 1, -c 0, -c 0, -c 0, c 0, c 0, -2 * c 0 - c 1, c 0,
        c 0 - c 1, 2 * c 0 + c 1], by simp [evenGraph12_ker_iff]⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext ((evenGraph12_ker_iff y).mp hy).symm
      right_inv := fun c ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- `evenGraph12.adjMatrix ℝ` has rank `10` (complementing `adjNullity = 2` in dimension `12`). -/
theorem evenGraph12_adjMatrix_rank : (evenGraph12.adjMatrix ℝ).rank = 10 := by
  have hrk := evenGraph12.rank_adjMatrix_add_adjNullity
  rw [evenGraph12_adjNullity_eq_two, Fintype.card_fin] at hrk; omega

/-- `evenGraph12` is a core graph (witnessed by `evenGraph12KerVec`). -/
theorem evenGraph12_isCoreGraph : evenGraph12.IsCoreGraph :=
  (isCoreGraph_iff_exists_full_ker evenGraph12).mpr ⟨inferInstance, evenGraph12KerVec,
    evenGraph12KerVec_mulVec, (isFullVector_iff evenGraph12KerVec).mp evenGraph12KerVec_isFull⟩

/-- **Verified erratum (`E₁₂` is not a nut graph)**: `evenGraph12` has nullity `2 ≠ 1` and admits
the nonzero kernel vector `evenGraph12KerVecAlt` vanishing at vertices `8` and `11`. -/
theorem evenGraph12_not_isNutGraph : ¬ evenGraph12.IsNutGraph := by
  intro hnut; have hnull := ((isNutGraph_iff evenGraph12).mp hnut).2.1
  rw [evenGraph12_adjNullity_eq_two] at hnull; omega

/-! ### 4. Theorem 7 (`E₂ₖ ∈ 𝒞` for `k = 4, 5, 6`) -/

/-- `0` is a main eigenvalue of `evenGraph8` (`⟨evenGraph8KerVec, e⟩ = 1 ≠ 0`). -/
theorem evenGraph8_isMainEigenvalue_zero : evenGraph8.IsMainEigenvalue 0 :=
  (isMainEigenvalue_zero_iff evenGraph8).mpr
    ⟨evenGraph8KerVec, evenGraph8KerVec_mulVec, by rw [evenGraph8KerVec_sum_eq_one]; norm_num⟩

/-- `0` is a main eigenvalue of `evenGraph10` (`⟨evenGraph10KerVec, e⟩ = 1 ≠ 0`). -/
theorem evenGraph10_isMainEigenvalue_zero : evenGraph10.IsMainEigenvalue 0 :=
  (isMainEigenvalue_zero_iff evenGraph10).mpr
    ⟨evenGraph10KerVec, evenGraph10KerVec_mulVec, by rw [evenGraph10KerVec_sum_eq_one]; norm_num⟩

/-- `0` is a main eigenvalue of `evenGraph12` (`⟨evenGraph12KerVec, e⟩ = 1 ≠ 0`). -/
theorem evenGraph12_isMainEigenvalue_zero : evenGraph12.IsMainEigenvalue 0 :=
  (isMainEigenvalue_zero_iff evenGraph12).mpr
    ⟨evenGraph12KerVec, evenGraph12KerVec_mulVec, by rw [evenGraph12KerVec_sum_eq_one]; norm_num⟩

/-- **Theorem 7 (`k = 4`)**: `evenGraph8 ∈ 𝒞`. -/
theorem evenGraph8_satisfiesCounterexampleConds : SatisfiesCounterexampleConds evenGraph8 :=
  isEvenOrderDesign_evenGraph8.satisfiesCounterexampleConds
    evenGraph8_isNutGraph.isCoreGraph evenGraph8_isMainEigenvalue_zero

/-- **Theorem 7 (`k = 5`)**: `evenGraph10 ∈ 𝒞`. -/
theorem evenGraph10_satisfiesCounterexampleConds : SatisfiesCounterexampleConds evenGraph10 :=
  isEvenOrderDesign_evenGraph10.satisfiesCounterexampleConds
    evenGraph10_isNutGraph.isCoreGraph evenGraph10_isMainEigenvalue_zero

/-- **Theorem 7 (`k = 6`, valid via `evenGraph12_isCoreGraph`)**: `evenGraph12 ∈ 𝒞`. -/
theorem evenGraph12_satisfiesCounterexampleConds : SatisfiesCounterexampleConds evenGraph12 :=
  isEvenOrderDesign_evenGraph12.satisfiesCounterexampleConds
    evenGraph12_isCoreGraph evenGraph12_isMainEigenvalue_zero

/-! ### 5. Corollary 4.1 (`acknut`) -/

/-- **Corollary 4.1 (`k = 4`)**: `evenGraph8` satisfies the ACK row-space property via
Corollary 3.1 on the size-`3` zero-sum subset `{2, 3, 7}`. -/
theorem evenGraph8_hasAckRowSpaceVec : evenGraph8.HasAckRowSpaceVec :=
  isEvenOrderDesign_evenGraph8.hasAckRowSpaceVec_of_adjNullity_eq_one
    evenGraph8_adjNullity evenGraph8KerVec_ne_zero evenGraph8KerVec_mulVec (S := {2, 3, 7})
    (by decide) (by simp [Finset.sum_insert, evenGraph8KerVec_def]; norm_num)

/-- **Corollary 4.1 (`k = 5`)**: `evenGraph10` satisfies the ACK row-space property via
Corollary 3.1 on the size-`3` zero-sum subset `{2, 3, 8}`. -/
theorem evenGraph10_hasAckRowSpaceVec : evenGraph10.HasAckRowSpaceVec :=
  isEvenOrderDesign_evenGraph10.hasAckRowSpaceVec_of_adjNullity_eq_one
    evenGraph10_adjNullity evenGraph10KerVec_ne_zero evenGraph10KerVec_mulVec (S := {2, 3, 8})
    (by decide) (by simp [Finset.sum_insert, evenGraph10KerVec_def]; norm_num)

/-- **Corollary 4.1 (`k = 6`, repaired for nullity `2`)**: `evenGraph12` satisfies the ACK
row-space property via Proposition 3.1, using `{1, 2, 10}` (size `3`, orthogonal to the entire
`2`-dimensional kernel). -/
theorem evenGraph12_hasAckRowSpaceVec : evenGraph12.HasAckRowSpaceVec := by
  rw [hasAckRowSpaceVec_iff_exists_nondup_orth_ker]
  refine ⟨{1, 2, 10}, ⟨1, by decide⟩,
    isNonDuplicateSubset_of_forall_card_ne_degree evenGraph12 fun v hcard ↦
      (isEvenOrderDesign_evenGraph12.two_le_degree_and_ne_three v).2
        (hcard.symm.trans (by decide : ({1, 2, 10} : Finset (Fin 12)).card = 3)),
    fun y hy ↦ ?_⟩
  have hy_eq := (evenGraph12_ker_iff y).mp hy
  have h1 : y 1 = -y 0 := by simpa using congrFun hy_eq 1
  have h10 : y 10 = y 0 - y 2 := by simpa using congrFun hy_eq 10
  rw [charVec_dotProduct]; simp [Finset.sum_insert, h1, h10]

end Papers.arxiv_2601_02746
