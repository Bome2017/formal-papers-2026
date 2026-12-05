module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2602_23801.BipartiteDiracMatching
public import Papers.arxiv_2602_23801.ColoringDefs

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Traceback Machinery for Colourful Near-Perfect Bipartite Matchings

Inductive matching hierarchy predicate and trace-back augmentation lemmas for Section 3.1 of
`arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type conditions* by Xinbu
Cheng, Xinqi Huang, Hong Liu, Bin Wang, and Zhifei Yan).

## Main declarations

- **Matching hierarchy**: `hierarchyColorSet`, `IsMatchingHierarchy`.
- **Recursive trace-back**: `traceback_single`.
- **Claim `claim:traceback` (1)–(3)**: `claim_traceback_one_avoid`, `claim_traceback_one`,
  `claim_traceback_two`, `claim_traceback_three`.

## Source correspondence

- Section 3.1 (`\label{lem:matchingkey}` conditions (i)–(iv)): `IsMatchingHierarchy`.
- Section 3.1 (`\label{claim:traceback}` parts (1)–(3)): `claim_traceback_one`,
  `claim_traceback_two`, `claim_traceback_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Matching Hierarchy Specification -/

section Hierarchy
variable {V α : Type*}

/-- The cumulative color set `C_k = C₀ ∪ C(H_k)` at stage `k` of the matching hierarchy. -/
def hierarchyColorSet {G : SimpleGraph V} (H : ℕ → G.Subgraph) (χ : G.EdgeLabeling α)
    (C₀ : Set α) (k : ℕ) : Set α := C₀ ∪ subgraphColorSet (H k) χ

lemma hierarchyColorSet_def {G : SimpleGraph V} (H : ℕ → G.Subgraph) (χ : G.EdgeLabeling α)
    (C₀ : Set α) (k : ℕ) :
    hierarchyColorSet H χ C₀ k = C₀ ∪ subgraphColorSet (H k) χ := (rfl)

@[simp, grind =] theorem mem_hierarchyColorSet_iff {G : SimpleGraph V} {H : ℕ → G.Subgraph}
    {χ : G.EdgeLabeling α} {C₀ : Set α} {k : ℕ} {c : α} :
    c ∈ hierarchyColorSet H χ C₀ k ↔ c ∈ C₀ ∨ c ∈ subgraphColorSet (H k) χ := Iff.rfl

@[simp] theorem hierarchyColorSet_zero_of_bot {G : SimpleGraph V} {H : ℕ → G.Subgraph}
    (h0 : H 0 = ⊥) (χ : G.EdgeLabeling α) (C₀ : Set α) :
    hierarchyColorSet H χ C₀ 0 = C₀ := by simp [hierarchyColorSet_def, h0]

/-- Inductive matching hierarchy conditions (i)–(iv) from `\label{lem:matchingkey}` up to
stage `j` relative to leftover colors `C₀`, uncovered vertices `R`, and deficit `t`. -/
def IsMatchingHierarchy (G : SimpleGraph V) (χ : G.EdgeLabeling α) (C₀ : Set α) (R : Set V)
    (t : ℕ) (H : ℕ → G.Subgraph) (j : ℕ) : Prop :=
  H 0 = ⊥ ∧ (∀ m ≤ j, (H m).IsMatching) ∧ (∀ m < j, H m ≤ H (m + 1)) ∧
  (∀ m ≤ j, Disjoint (H m).verts R) ∧ (∀ m ≤ j, IsRainbowSubgraph (H m) χ) ∧
  (∀ m ≤ j, (H m).edgeSet.ncard = 4 * m * t) ∧
  (∀ m ≤ j, ∀ ⦃x y : V⦄, (H m).Adj x y →
    (coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) x R = ∅ ∨
     coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) y R = ∅) ∧
    8 * Real.sqrt (t : ℝ) ≤
      ((coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) x R).ncard : ℝ) +
      ((coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) y R).ncard : ℝ)) ∧
  (∀ m ≤ j, ∀ v ∈ R,
    Disjoint (coloredNeighbors G χ (hierarchyColorSet H χ C₀ m) v) R ∧
    4 * (m + 2) * t ≤ (coloredNeighbors G χ (hierarchyColorSet H χ C₀ m) v).ncard)

lemma isMatchingHierarchy_def (G : SimpleGraph V) (χ : G.EdgeLabeling α) (C₀ : Set α) (R : Set V)
    (t : ℕ) (H : ℕ → G.Subgraph) (j : ℕ) : IsMatchingHierarchy G χ C₀ R t H j = (H 0 = ⊥ ∧
      (∀ m ≤ j, (H m).IsMatching) ∧ (∀ m < j, H m ≤ H (m + 1)) ∧
      (∀ m ≤ j, Disjoint (H m).verts R) ∧ (∀ m ≤ j, IsRainbowSubgraph (H m) χ) ∧
      (∀ m ≤ j, (H m).edgeSet.ncard = 4 * m * t) ∧ (∀ m ≤ j, ∀ ⦃x y : V⦄, (H m).Adj x y →
        (coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) x R = ∅ ∨
         coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) y R = ∅) ∧
        8 * Real.sqrt (t : ℝ) ≤
          ((coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) x R).ncard : ℝ) +
          ((coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) y R).ncard : ℝ)) ∧
      (∀ m ≤ j, ∀ v ∈ R, Disjoint (coloredNeighbors G χ (hierarchyColorSet H χ C₀ m) v) R ∧
        4 * (m + 2) * t ≤ (coloredNeighbors G χ (hierarchyColorSet H χ C₀ m) v).ncard)) := (rfl)

namespace IsMatchingHierarchy
variable {G : SimpleGraph V} {χ : G.EdgeLabeling α} {C₀ : Set α} {R : Set V} {t : ℕ}
  {H : ℕ → G.Subgraph} {j : ℕ}

theorem bot (h : IsMatchingHierarchy G χ C₀ R t H j) : H 0 = ⊥ := h.1

theorem isMatching {m : ℕ} (h : IsMatchingHierarchy G χ C₀ R t H j) (hm : m ≤ j) :
    (H m).IsMatching := h.2.1 m hm

theorem step_le {m : ℕ} (h : IsMatchingHierarchy G χ C₀ R t H j) (hm : m < j) :
    H m ≤ H (m + 1) := h.2.2.1 m hm

theorem mono {a b : ℕ} (h : IsMatchingHierarchy G χ C₀ R t H j) (hab : a ≤ b) (hb : b ≤ j) :
    H a ≤ H b := by
  induction b with
  | zero => obtain rfl := Nat.le_zero.mp hab; exact le_rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    exacts [(ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)).trans (h.step_le hb), le_rfl]

theorem disjoint_verts {m : ℕ} (h : IsMatchingHierarchy G χ C₀ R t H j) (hm : m ≤ j) :
    Disjoint (H m).verts R := h.2.2.2.1 m hm

theorem isRainbow {m : ℕ} (h : IsMatchingHierarchy G χ C₀ R t H j) (hm : m ≤ j) :
    IsRainbowSubgraph (H m) χ := h.2.2.2.2.1 m hm

theorem edgeSet_ncard {m : ℕ} (h : IsMatchingHierarchy G χ C₀ R t H j) (hm : m ≤ j) :
    (H m).edgeSet.ncard = 4 * m * t := h.2.2.2.2.2.1 m hm

theorem adj_cond {m : ℕ} (h : IsMatchingHierarchy G χ C₀ R t H j) (hm : m ≤ j)
    {x y : V} (hxy : (H m).Adj x y) :
    (coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) x R = ∅ ∨
     coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) y R = ∅) ∧
    8 * Real.sqrt (t : ℝ) ≤
      ((coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) x R).ncard : ℝ) +
      ((coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ (m - 1)) y R).ncard : ℝ) :=
  h.2.2.2.2.2.2.1 m hm hxy

theorem uncovered_cond {m : ℕ} (h : IsMatchingHierarchy G χ C₀ R t H j) (hm : m ≤ j)
    {v : V} (hv : v ∈ R) : Disjoint (coloredNeighbors G χ (hierarchyColorSet H χ C₀ m) v) R ∧
      4 * (m + 2) * t ≤ (coloredNeighbors G χ (hierarchyColorSet H χ C₀ m) v).ncard :=
  h.2.2.2.2.2.2.2 m hm v hv

theorem colorSet_mono {a b : ℕ} (h : IsMatchingHierarchy G χ C₀ R t H j) (hab : a ≤ b)
    (hb : b ≤ j) : hierarchyColorSet H χ C₀ a ⊆ hierarchyColorSet H χ C₀ b :=
  Set.union_subset_union_right C₀ (subgraphColorSet_mono_le χ (h.mono hab hb))

end IsMatchingHierarchy

end Hierarchy

/-! ### 2. Single-Edge Trace-Back Augmentation -/

section TracebackSingle
variable {V α : Type*}

/-- Core single-edge trace-back lemma: starting from matching `K` covering all edges of `H k`
except possibly those whose colors lie in `badColors`, an external edge `xy` with color in
`C_k \ badColors` can be recursively swapped into `K` while introducing a fresh `C₀ \ badColors`
edge and maintaining matching size `+ 1`. -/
theorem traceback_single [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {C₀ : Set α} {R : Set V} {t : ℕ} {H : ℕ → G.Subgraph}
    {j : ℕ} (hHier : IsMatchingHierarchy G χ C₀ R t H j) :
    ∀ (k : ℕ), k ≤ j → ∀ (K : G.Subgraph) (x y : V) (hxy : G.Adj x y)
      (badVerts : Finset V) (badColors : Finset α),
      K.IsMatching → K.verts ⊆ (H j).verts ∪ (badVerts : Set V) →
      x ∉ K.verts → y ∉ K.verts →
      x ∈ (H j).verts ∪ (badVerts : Set V) → y ∈ (H j).verts ∪ (badVerts : Set V) →
      χ ⟨s(x, y), hxy⟩ ∈ hierarchyColorSet H χ C₀ k \ (badColors : Set α) →
      (∀ e ∈ (H k).edgeSet \ K.edgeSet, ∃ he : e ∈ G.edgeSet, χ ⟨e, he⟩ ∈ (badColors : Set α)) →
      (badVerts.card : ℝ) + (badColors.card : ℝ) + 2 * (k : ℝ) < 8 * Real.sqrt (t : ℝ) →
      ∃ (H' : G.Subgraph) (addedR : Finset V) (removedE : Finset (Sym2 V)) (cNew : α),
        H'.IsMatching ∧ Disjoint addedR badVerts ∧ (addedR : Set V) ⊆ R ∧
        addedR.card ≤ k ∧ (removedE : Set (Sym2 V)) ⊆ (H k).edgeSet ∧ removedE.card ≤ k ∧
        (∀ e ∈ removedE, ∃ he : e ∈ G.edgeSet, χ ⟨e, he⟩ ∉ (badColors : Set α)) ∧
        cNew ∈ C₀ \ (badColors : Set α) ∧
        H'.verts ⊆ K.verts ∪ {x, y} ∪ (addedR : Set V) ∧
        H'.edgeSet.ncard = K.edgeSet.ncard + 1 ∧ s(x, y) ∈ H'.edgeSet ∧
        subgraphColorSet K χ ⊆ subgraphColorSet H' χ ∧ cNew ∈ subgraphColorSet H' χ ∧
        (∀ e ∈ K.edgeSet, e ∈ (removedE : Set (Sym2 V)) ∨ e ∈ H'.edgeSet) := by
  classical
  intro k; induction k with
  | zero =>
    intro _ K x y hxy badVerts badColors hK _ hxK hyK _ _ hCol _ _
    have hDisj : Disjoint K.verts (G.subgraphOfAdj hxy).verts :=
      Set.disjoint_right.mpr fun v hv ↦ hv.elim (fun h ↦ h ▸ hxK) (fun h ↦ h ▸ hyK)
    let H' := K ⊔ G.subgraphOfAdj hxy
    have hcC0 : χ ⟨s(x, y), hxy⟩ ∈ C₀ \ (badColors : Set α) := by
      simpa [hierarchyColorSet_zero_of_bot hHier.bot] using hCol
    refine ⟨H', ∅, ∅, χ ⟨s(x, y), hxy⟩,
      isMatching_sup_of_disjoint_verts hK (Subgraph.IsMatching.subgraphOfAdj hxy) hDisj,
      Finset.disjoint_empty_left _, by simp, le_rfl, by simp, le_rfl, by simp, hcC0, ?_, ?_, ?_,
      subgraphColorSet_mono_le χ le_sup_left, ?_, fun _ he ↦ .inr ?_⟩
    · rw [Subgraph.verts_sup, subgraphOfAdj_verts]; simp
    · rw [edgeSet_ncard_sup_of_disjoint_verts hDisj, edgeSet_subgraphOfAdj, Set.ncard_singleton]
    · rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj]; exact .inr rfl
    · rw [subgraphColorSet_sup, subgraphColorSet_subgraphOfAdj]; exact .inr rfl
    · rw [Subgraph.edgeSet_sup]; exact .inl he
  | succ m ih =>
    intro hm1j K x y hxy badVerts badColors hK hKverts hxK hyK hxV hyV hCol hMissing hBound
    by_cases hcInM : χ ⟨s(x, y), hxy⟩ ∈ hierarchyColorSet H χ C₀ m
    · obtain ⟨H', addedR, removedE, cNew, hHm, hDisjA, hSubR, hCardA, hSubE, hCardE, hRemC,
          hcNew, hVerts, hCard, hxyIn, hSubCol, hcInH', hKeep⟩ :=
        ih (Nat.le_of_succ_le hm1j) K x y hxy badVerts badColors hK hKverts hxK hyK hxV hyV
          ⟨hcInM, hCol.2⟩ (fun e he ↦ hMissing e
            ⟨Subgraph.edgeSet_mono (hHier.step_le hm1j) he.1, he.2⟩)
          (by push_cast at hBound ⊢; linarith)
      exact ⟨H', addedR, removedE, cNew, hHm, hDisjA, hSubR, Nat.le_succ_of_le hCardA,
        hSubE.trans (Subgraph.edgeSet_mono (hHier.step_le hm1j)), Nat.le_succ_of_le hCardE,
        hRemC, hcNew, hVerts, hCard, hxyIn, hSubCol, hcInH', hKeep⟩
    · have hcHm1 : χ ⟨s(x, y), hxy⟩ ∈ subgraphColorSet (H (m + 1)) χ :=
        (mem_hierarchyColorSet_iff.mp hCol.1).elim (fun h ↦ False.elim (hcInM (.inl h))) id
      obtain ⟨⟨e₀, he₀G⟩, he₀H, he₀Col⟩ := mem_subgraphColorSet_iff.mp hcHm1
      induction e₀ using Sym2.ind with | h a₀ b₀ =>
      have ha₀b₀H : (H (m + 1)).Adj a₀ b₀ := Subgraph.mem_edgeSet.mp he₀H
      have ha₀b₀NotHm : s(a₀, b₀) ∉ (H m).edgeSet := fun hMem ↦
        hcInM (.inr (mem_subgraphColorSet_iff.mpr ⟨⟨s(a₀, b₀), he₀G⟩, hMem, he₀Col⟩))
      obtain ⟨hEmpty, hDegSum⟩ := hHier.adj_cond hm1j ha₀b₀H
      obtain ⟨a, b, hab, habNotHm, habCol, haGe⟩ : ∃ a b : V, ∃ hab : (H (m + 1)).Adj a b,
          s(a, b) ∉ (H m).edgeSet ∧ χ ⟨s(a, b), (H (m + 1)).adj_sub hab⟩ = χ ⟨s(x, y), hxy⟩ ∧
          8 * Real.sqrt (t : ℝ) ≤
            ((coloredNeighborsIn G χ (hierarchyColorSet H χ C₀ m) a R).ncard : ℝ) := by
        rcases hEmpty with haE | hbE
        · exact ⟨b₀, a₀, ha₀b₀H.symm, by rwa [Sym2.eq_swap],
            (congrArg χ (Subtype.ext Sym2.eq_swap)).symm.trans he₀Col,
            by rw [haE, Set.ncard_empty] at hDegSum; simpa using hDegSum⟩
        · rw [hbE, Set.ncard_empty] at hDegSum
          exact ⟨a₀, b₀, ha₀b₀H, ha₀b₀NotHm, he₀Col, by simpa using hDegSum⟩
      have habK : K.Adj a b := by_contra fun hNotK ↦
        let ⟨_, heBad⟩ := hMissing s(a, b) ⟨hab, hNotK⟩; hCol.2 (habCol ▸ heBad)
      let C_m := hierarchyColorSet H χ C₀ m; let S := coloredNeighborsIn G χ C_m a R
      let S₁ := coloredNeighborsIn G χ (C_m \ (badColors : Set α)) a R
      have hBnd1 : S.ncard ≤ S₁.ncard + badColors.card := by
        simpa [Set.ncard_coe_finset] using
          ncard_coloredNeighborsIn_le_sdiff_add hχ C_m (Finset.finite_toSet badColors) a R
      have hBnd2 : S₁.ncard ≤ (S₁ \ (badVerts : Set V)).ncard + badVerts.card := by
        have hSub : S₁ ⊆ (S₁ \ (badVerts : Set V)) ∪ (badVerts : Set V) := fun u hu ↦
          (Classical.em (u ∈ (badVerts : Set V))).elim .inr (.inl ⟨hu, ·⟩)
        simpa [Set.ncard_coe_finset] using
          (Set.ncard_le_ncard hSub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have hPos : 0 < (S₁ \ (badVerts : Set V)).ncard := by
        have hLeR : (S.ncard : ℝ) ≤ ((S₁ \ (badVerts : Set V)).ncard : ℝ) +
            (badVerts.card : ℝ) + (badColors.card : ℝ) := by exact_mod_cast (by omega :
          S.ncard ≤ (S₁ \ (badVerts : Set V)).ncard + badVerts.card + badColors.card)
        push_cast at hBound; exact_mod_cast (by linarith :
          (0 : ℝ) < ((S₁ \ (badVerts : Set V)).ncard : ℝ))
      obtain ⟨z, hzS₁, hzBadV⟩ := (Set.ncard_pos (Set.toFinite _)).mp hPos
      obtain ⟨⟨haz, hzCm⟩, hzR⟩ :=
        (mem_coloredNeighborsIn_iff.mp hzS₁).imp_left mem_coloredNeighbors_iff.mp
      have hzNotHj : z ∉ (H j).verts := Set.disjoint_right.mp (hHier.disjoint_verts le_rfl) hzR
      have hzNotK : z ∉ K.verts := fun hzK ↦
        hzNotHj ((hKverts hzK).elim id fun hBad ↦ False.elim (hzBadV hBad))
      have hzNeX : z ≠ x := fun h ↦ hxV.elim (fun hH ↦ hzNotHj (h ▸ hH)) (fun hB ↦ hzBadV (h ▸ hB))
      have hzNeY : z ≠ y := fun h ↦ hyV.elim (fun hH ↦ hzNotHj (h ▸ hH)) (fun hB ↦ hzBadV (h ▸ hB))
      let K₁ := submatchingOfEdgeSet K (K.edgeSet \ {s(a, b)})
      have hK₁verts : K₁.verts = K.verts \ {a, b} := by
        rw [verts_submatchingOfEdgeSet_sdiff hK (Set.singleton_subset_iff.mpr habK)]; ext v; simp
      have hDisjXy : Disjoint K₁.verts (G.subgraphOfAdj hxy).verts := by
        rw [hK₁verts, Set.disjoint_right]; rintro v (rfl | rfl) hv; exacts [hxK hv.1, hyK hv.1]
      let Knext := K₁ ⊔ G.subgraphOfAdj hxy
      have hKnextM : Knext.IsMatching := isMatching_sup_of_disjoint_verts
        (isMatching_submatchingOfEdgeSet hK _) (Subgraph.IsMatching.subgraphOfAdj hxy) hDisjXy
      have haHj : a ∈ (H j).verts := (hHier.mono hm1j le_rfl).1 ((H (m + 1)).edge_vert hab)
      have haNotKnext : a ∉ Knext.verts := by
        rw [Subgraph.verts_sup, hK₁verts, subgraphOfAdj_verts]; rintro (⟨_, ha⟩ | (rfl | rfl))
        exacts [ha (.inl rfl), hxK (K.edge_vert habK), hyK (K.edge_vert habK)]
      have hzNotKnext : z ∉ Knext.verts := by
        rw [Subgraph.verts_sup, hK₁verts, subgraphOfAdj_verts]; rintro (⟨hzK, _⟩ | (rfl | rfl))
        exacts [hzNotK hzK, hzNeX rfl, hzNeY rfl]
      let badVerts' := insert z badVerts
      have hKnextVerts : Knext.verts ⊆ (H j).verts ∪ (badVerts' : Set V) := fun v hv ↦ by
        rw [Subgraph.verts_sup, hK₁verts, subgraphOfAdj_verts] at hv
        rcases hv with ⟨hvK, _⟩ | (rfl | rfl)
        exacts [(hKverts hvK).imp id fun h ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem h),
          hxV.imp id fun h ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem h),
          hyV.imp id fun h ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem h)]
      have hMissNext : ∀ e ∈ (H m).edgeSet \ Knext.edgeSet,
          ∃ he : e ∈ G.edgeSet, χ ⟨e, he⟩ ∈ (badColors : Set α) := fun e ⟨heHm, heNotKn⟩ ↦
        hMissing e ⟨Subgraph.edgeSet_mono (hHier.step_le hm1j) heHm, fun heK ↦ heNotKn (by
          rw [Subgraph.edgeSet_sup, submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset]
          exact .inl ⟨heK, fun hEq ↦ habNotHm (hEq ▸ heHm)⟩)⟩
      have hBound' : (badVerts'.card : ℝ) + (badColors.card : ℝ) + 2 * (m : ℝ) <
          8 * Real.sqrt (t : ℝ) := by
        have hC : (badVerts'.card : ℝ) ≤ (badVerts.card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le z badVerts
        push_cast at hBound; linarith
      obtain ⟨H', addedR, removedE, cNew, hHm, hDisjA, hSubR, hCardA, hSubE, hCardE, hRemC,
          hcNew, hVerts, hCard, _, hSubCol, hcInH', hKeep⟩ :=
        ih (Nat.le_of_succ_le hm1j) Knext a z haz badVerts' badColors hKnextM hKnextVerts
          haNotKnext hzNotKnext (.inl haHj) (.inr (Finset.mem_coe.mpr (Finset.mem_insert_self z _)))
          hzCm hMissNext hBound'
      have hKnextCard : Knext.edgeSet.ncard = K.edgeSet.ncard := by
        have hK₁ :=
          Set.ncard_sdiff_singleton_add_one (Subgraph.mem_edgeSet.mpr habK) (Set.toFinite _)
        rw [edgeSet_ncard_sup_of_disjoint_verts hDisjXy, edgeSet_subgraphOfAdj, Set.ncard_singleton,
          submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset]; omega
      have hColKnext : subgraphColorSet Knext χ = subgraphColorSet K χ := by
        ext c; simp only [mem_subgraphColorSet_iff, Knext, K₁, Subgraph.edgeSet_sup,
          submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset, edgeSet_subgraphOfAdj,
          Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨e, (⟨he, _⟩ | hEq), rfl⟩
          · exact ⟨e, he, rfl⟩
          · exact ⟨⟨s(a, b), K.edgeSet_subset habK⟩, habK,
              habCol.trans (congrArg χ (Subtype.ext hEq.symm))⟩
        · rintro ⟨e, he, rfl⟩
          by_cases hEq : (e : Sym2 V) = s(a, b)
          · exact ⟨⟨s(x, y), hxy⟩, .inr rfl, ((congrArg χ (Subtype.ext hEq)).trans habCol).symm⟩
          · exact ⟨e, .inl ⟨he, hEq⟩, rfl⟩
      have hxyInKn : s(x, y) ∈ Knext.edgeSet := by
        rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj]; exact .inr rfl
      have hxyNotRem : s(x, y) ∉ (removedE : Set (Sym2 V)) := fun hMem ↦
        hcInM (.inr (mem_subgraphColorSet_iff.mpr ⟨⟨s(x, y), hxy⟩, hSubE hMem, rfl⟩))
      refine ⟨H', insert z addedR, insert s(a, b) removedE, cNew, hHm, ?_, ?_, ?_, ?_, ?_, ?_,
          hcNew, ?_, by omega, (hKeep s(x, y) hxyInKn).resolve_left hxyNotRem,
          by simpa [hColKnext] using hSubCol, hcInH', ?_⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨by simpa using hzBadV, hDisjA.mono_right (Finset.subset_insert z badVerts)⟩
      · rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hzR, hSubR⟩
      · exact (Finset.card_insert_le z addedR).trans (Nat.succ_le_succ hCardA)
      · rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hab, hSubE.trans (Subgraph.edgeSet_mono (hHier.step_le hm1j))⟩
      · exact (Finset.card_insert_le _ removedE).trans (Nat.succ_le_succ hCardE)
      · intro e he; rcases Finset.mem_insert.mp he with rfl | he'
        exacts [⟨(H (m + 1)).adj_sub hab, habCol ▸ hCol.2⟩, hRemC e he']
      · intro v hv; rcases hVerts hv with (hvK' | (rfl | hVz)) | hvA
        · rw [Subgraph.verts_sup, hK₁verts, subgraphOfAdj_verts] at hvK'
          exact hvK'.elim (fun h ↦ .inl (.inl h.1)) (fun h ↦ .inl (.inr h))
        · exact .inl (.inl (K.edge_vert habK))
        · rw [Set.mem_singleton_iff] at hVz; exact .inr (by simp [hVz])
        · exact .inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hvA))
      · intro e heK
        by_cases hEq : e = s(a, b)
        · exact .inl (Finset.mem_coe.mpr (hEq ▸ Finset.mem_insert_self _ _))
        · have heKn : e ∈ Knext.edgeSet := by
            rw [Subgraph.edgeSet_sup, submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset]
            exact .inl ⟨heK, hEq⟩
          exact (hKeep e heKn).imp (fun h ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem h)) id

end TracebackSingle

/-! ### 3. Claim `claim:traceback` (1)–(3) -/

section ClaimTraceback
variable {V α : Type*}

private lemma two_round_bound {t j i : ℕ} (ht : 1 ≤ t) (hji : j < i)
    (hi : (i : ℝ) < Real.sqrt (t : ℝ) / 2) {bV bC : ℕ} (hbV : bV ≤ 4 + j)
    (hbC : bC ≤ 3 + j) (hZero : j = 0 → bC ≤ 2) :
    (bV : ℝ) + (bC : ℝ) + 2 * (j : ℝ) < 8 * Real.sqrt (t : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast ht)
  rcases Nat.eq_zero_or_pos j with rfl | _
  · have ⟨_, _, _⟩ : (1 : ℝ) ≤ i ∧ (bV : ℝ) ≤ 4 ∧ (bC : ℝ) ≤ 2 :=
      ⟨by exact_mod_cast hji, by exact_mod_cast hbV, by exact_mod_cast hZero rfl⟩
    simp; linarith
  · have ⟨_, _, _⟩ : (j : ℝ) + 1 ≤ i ∧ (bV : ℝ) ≤ 4 + j ∧ (bC : ℝ) ≤ 3 + j :=
      ⟨by exact_mod_cast hji, by exact_mod_cast hbV, by exact_mod_cast hbC⟩
    linarith

/-- Claim `\label{claim:traceback}` (1) with an explicit `≤ 2`-vertex avoidance set in `R`. -/
theorem claim_traceback_one_avoid [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {C₀ : Set α} {R : Set V} {t : ℕ} (ht : 1 ≤ t)
    {H : ℕ → G.Subgraph} {j i : ℕ} (hji : j < i) (hi : (i : ℝ) < Real.sqrt (t : ℝ) / 2)
    (hHier : IsMatchingHierarchy G χ C₀ R t H j) {x y : V} (hxy : G.Adj x y)
    (hxH : x ∉ (H j).verts) (hyH : y ∉ (H j).verts)
    (hCol : χ ⟨s(x, y), hxy⟩ ∈ hierarchyColorSet H χ C₀ j)
    (avoidR : Finset V) (hAvoid : avoidR.card ≤ 2) :
    ∃ (H' : G.Subgraph) (cNew : α),
      H'.IsMatching ∧ H'.verts ⊆ (R \ (avoidR : Set V)) ∪ (H j).verts ∪ {x, y} ∧
      s(x, y) ∈ H'.edgeSet ∧ H'.edgeSet.ncard = (H j).edgeSet.ncard + 1 ∧
      cNew ∈ C₀ ∧ subgraphColorSet (H j) χ ⊆ subgraphColorSet H' χ ∧
      cNew ∈ subgraphColorSet H' χ := by
  classical
  let badV : Finset V := insert x (insert y avoidR)
  have hBadV : badV.card ≤ 4 := (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hAvoid)))
  obtain ⟨H', addedR, _, cNew, hHm, hDisjA, hSubR, _, _, _, _, hcNew, hVerts, hCard, hxyIn,
      hSubCol, hcInH', _⟩ :=
    traceback_single hχ hHier j le_rfl (H j) x y hxy badV ∅ (hHier.isMatching le_rfl)
      Set.subset_union_left hxH hyH
      (.inr (Finset.mem_coe.mpr (Finset.mem_insert_self x _)))
      (.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))))
      ⟨hCol, Finset.notMem_empty _⟩ (fun _ he ↦ False.elim (he.2 he.1))
      (by
        simpa using two_round_bound ht hji hi (hBadV.trans (Nat.le_add_right 4 j))
          (Nat.zero_le _) (fun _ ↦ by simp))
  refine ⟨H', cNew, hHm, fun v hv ↦ ?_, hxyIn, hCard, hcNew.1, hSubCol, hcInH'⟩
  rcases hVerts hv with (hvH | hvxy) | hvA
  exacts [.inl (.inr hvH), .inr hvxy, .inl (.inl ⟨hSubR hvA, fun hAv ↦
    Finset.disjoint_left.mp hDisjA hvA (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hAv))⟩)]

/-- Claim `\label{claim:traceback}` (1): single-edge augmentation of `H j`. -/
theorem claim_traceback_one [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {C₀ : Set α} {R : Set V} {t : ℕ} (ht : 1 ≤ t)
    {H : ℕ → G.Subgraph} {j i : ℕ} (hji : j < i) (hi : (i : ℝ) < Real.sqrt (t : ℝ) / 2)
    (hHier : IsMatchingHierarchy G χ C₀ R t H j) {x y : V} (hxy : G.Adj x y)
    (hxH : x ∉ (H j).verts) (hyH : y ∉ (H j).verts)
    (hCol : χ ⟨s(x, y), hxy⟩ ∈ hierarchyColorSet H χ C₀ j) :
    ∃ (H' : G.Subgraph) (cNew : α),
      H'.IsMatching ∧ H'.verts ⊆ R ∪ (H j).verts ∪ {x, y} ∧ s(x, y) ∈ H'.edgeSet ∧
      H'.edgeSet.ncard = (H j).edgeSet.ncard + 1 ∧ cNew ∈ C₀ ∧
      subgraphColorSet (H j) χ ⊆ subgraphColorSet H' χ ∧ cNew ∈ subgraphColorSet H' χ := by
  obtain ⟨H', cNew, hHm, hVerts, hxyIn, hCard, hcNew, hSubCol, hcInH'⟩ :=
    claim_traceback_one_avoid hχ ht hji hi hHier hxy hxH hyH hCol ∅ (by simp)
  exact ⟨H', cNew, hHm, hVerts.trans (by simp), hxyIn, hCard, hcNew, hSubCol, hcInH'⟩

private lemma card_four_le [DecidableEq V] (x y z w : V) :
    ({x, y, z, w} : Finset V).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ Finset.card_le_two)))

private lemma traceback_second_round [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {C₀ : Set α} {R : Set V} {t : ℕ} (ht : 1 ≤ t)
    {H : ℕ → G.Subgraph} {j i : ℕ} (hji : j < i) (hi : (i : ℝ) < Real.sqrt (t : ℝ) / 2)
    (hHier : IsMatchingHierarchy G χ C₀ R t H j) {K₀ H' : G.Subgraph} (hK₀le : K₀ ≤ H j)
    (hH'm : H'.IsMatching) {x y z w : V} (hzw : G.Adj z w) (hxH : x ∉ (H j).verts)
    (hzNotH' : z ∉ H'.verts) (hwNotH' : w ∉ H'.verts) (hxyIn₁ : s(x, y) ∈ H'.edgeSet)
    (hCard₁ : H'.edgeSet.ncard = K₀.edgeSet.ncard + 1)
    {addedR₁ : Finset V} (hSubR₁ : (addedR₁ : Set V) ⊆ R) (hCardA₁ : addedR₁.card ≤ j)
    {removedE₁ : Finset (Sym2 V)} (hCardE₁ : removedE₁.card ≤ j)
    {c₁ : α} (hc₁Ne : c₁ ≠ χ ⟨s(z, w), hzw⟩)
    (hRemNe : ∀ e ∈ removedE₁, ∃ he : e ∈ G.edgeSet, χ ⟨e, he⟩ ≠ χ ⟨s(z, w), hzw⟩)
    (hColZW : χ ⟨s(z, w), hzw⟩ ∈ hierarchyColorSet H χ C₀ j)
    (hVerts₁ : H'.verts ⊆ K₀.verts ∪ {x, y} ∪ (addedR₁ : Set V))
    (hKeep₁ : ∀ e ∈ K₀.edgeSet, e ∈ (removedE₁ : Set (Sym2 V)) ∨ e ∈ H'.edgeSet)
    (extraC : Finset α) (hExtraCard : extraC.card ≤ 1) (hExtraZero : j = 0 → extraC = ∅)
    (hZWNotExtra : χ ⟨s(z, w), hzw⟩ ∉ (extraC : Set α))
    (hMissK₀ : ∀ e ∈ (H j).edgeSet \ K₀.edgeSet,
      ∃ he : e ∈ G.edgeSet, χ ⟨e, he⟩ ∈ (extraC : Set α)) :
    ∃ (H'' : G.Subgraph) (c₂ : α), H''.IsMatching ∧ H''.verts ⊆ R ∪ (H j).verts ∪ {x, y, z, w} ∧
      s(x, y) ∈ H''.edgeSet ∧ s(z, w) ∈ H''.edgeSet ∧
      H''.edgeSet.ncard = K₀.edgeSet.ncard + 2 ∧ c₁ ≠ c₂ ∧ c₂ ∈ C₀ ∧
      subgraphColorSet H' χ ⊆ subgraphColorSet H'' χ ∧ c₂ ∈ subgraphColorSet H'' χ := by
  classical
  let badV₁ : Finset V := {x, y, z, w}; let badV₂ : Finset V := badV₁ ∪ addedR₁
  let remC₁ : Finset α := removedE₁.image fun e ↦ if he : e ∈ G.edgeSet then χ ⟨e, he⟩ else c₁
  let badC₂ : Finset α := extraC ∪ insert c₁ remC₁
  have hBadV₂ : badV₂.card ≤ 4 + j :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (card_four_le x y z w) hCardA₁)
  have hBadC₂ : badC₂.card ≤ 3 + j := by
    have h1 : badC₂.card ≤ extraC.card + (insert c₁ remC₁).card := Finset.card_union_le _ _
    have h2 := Finset.card_insert_le c₁ remC₁
    have h3 : remC₁.card ≤ removedE₁.card := Finset.card_image_le; omega
  have hZero : j = 0 → badC₂.card ≤ 2 := fun h0 ↦ by
    have hR0 : removedE₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [badC₂, hExtraZero h0, hR0, remC₁]
  have hzNotRem : χ ⟨s(z, w), hzw⟩ ∉ (badC₂ : Set α) := by
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
    rintro (hEx | hEq | ⟨e, heR, hEq⟩)
    · exact hZWNotExtra hEx
    · exact hc₁Ne hEq.symm
    · obtain ⟨heG, heNe⟩ := hRemNe e heR; simp only [heG, ↓reduceDIte] at hEq; exact heNe hEq
  have hMiss₂ : ∀ e ∈ (H j).edgeSet \ H'.edgeSet,
      ∃ he : e ∈ G.edgeSet, χ ⟨e, he⟩ ∈ (badC₂ : Set α) := fun e ⟨heHj, heNotH'⟩ ↦ by
    by_cases heK₀ : e ∈ K₀.edgeSet
    · have heG : e ∈ G.edgeSet := (H j).edgeSet_subset heHj
      exact ⟨heG, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨e, (hKeep₁ e heK₀).resolve_right heNotH', by simp [heG]⟩)))⟩
    · obtain ⟨heG, heEx⟩ := hMissK₀ e ⟨heHj, heK₀⟩
      exact ⟨heG, Finset.mem_coe.mpr (Finset.mem_union_left _ heEx)⟩
  have hH'Verts : H'.verts ⊆ (H j).verts ∪ (badV₂ : Set V) := fun v hv ↦ by
    rcases hVerts₁ hv with (hvK | (rfl | rfl)) | hvA
    exacts [.inl (hK₀le.1 hvK), .inr (by simp [badV₂, badV₁]), .inr (by simp [badV₂, badV₁]),
      .inr (Finset.mem_coe.mpr (Finset.mem_union_right _ hvA))]
  obtain ⟨H'', _, _, c₂, hH''m, _, hSubR₂, _, hSubE₂, _, _, hc₂, hVerts₂, hCard₂,
      hzwIn₂, hSubCol₂, hc₂In, hKeep₂⟩ :=
    traceback_single hχ hHier j le_rfl H' z w hzw badV₂ badC₂ hH'm hH'Verts hzNotH' hwNotH'
      (.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [badV₁]))))
      (.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [badV₁]))))
      ⟨hColZW, hzNotRem⟩ hMiss₂ (two_round_bound ht hji hi hBadV₂ hBadC₂ hZero)
  refine ⟨H'', c₂, hH''m, fun v hv ↦ ?_, (hKeep₂ s(x, y) hxyIn₁).resolve_left
      (fun hMem ↦ hxH ((H j).edge_vert (hSubE₂ hMem))), hzwIn₂, by omega,
      fun hEq ↦ hc₂.2 (Finset.mem_coe.mpr (Finset.mem_union_right _
        (hEq ▸ Finset.mem_insert_self c₁ _))), hc₂.1, hSubCol₂, hc₂In⟩
  rcases hVerts₂ hv with (hvH' | (rfl | rfl)) | hvA₂
  · rcases hVerts₁ hvH' with (hvK | (rfl | rfl)) | hvA₁
    exacts [.inl (.inr (hK₀le.1 hvK)), .inr (by simp), .inr (by simp), .inl (.inl (hSubR₁ hvA₁))]
  exacts [.inr (by simp), .inr (by simp), .inl (.inl (hSubR₂ hvA₂))]

/-- Claim `\label{claim:traceback}` (2): two-round trace-back for two vertex-disjoint external
edges `xy` and `zw` with distinct colors in `C_j`. -/
theorem claim_traceback_two [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {C₀ : Set α} {R : Set V} {t : ℕ} (ht : 1 ≤ t)
    {H : ℕ → G.Subgraph} {j i : ℕ} (hji : j < i) (hi : (i : ℝ) < Real.sqrt (t : ℝ) / 2)
    (hHier : IsMatchingHierarchy G χ C₀ R t H j) {x y z w : V} (hxy : G.Adj x y)
    (hzw : G.Adj z w) (hxH : x ∉ (H j).verts) (hyH : y ∉ (H j).verts) (hzH : z ∉ (H j).verts)
    (hwH : w ∉ (H j).verts) (hDisj : Disjoint ({x, y} : Set V) ({z, w} : Set V))
    (hColNe : χ ⟨s(x, y), hxy⟩ ≠ χ ⟨s(z, w), hzw⟩)
    (hColXY : χ ⟨s(x, y), hxy⟩ ∈ hierarchyColorSet H χ C₀ j)
    (hColZW : χ ⟨s(z, w), hzw⟩ ∈ hierarchyColorSet H χ C₀ j) :
    ∃ (H'' : G.Subgraph) (c₁ c₂ : α),
      H''.IsMatching ∧ H''.verts ⊆ R ∪ (H j).verts ∪ {x, y, z, w} ∧
      s(x, y) ∈ H''.edgeSet ∧ s(z, w) ∈ H''.edgeSet ∧
      H''.edgeSet.ncard = (H j).edgeSet.ncard + 2 ∧ c₁ ≠ c₂ ∧ c₁ ∈ C₀ ∧ c₂ ∈ C₀ ∧
      subgraphColorSet (H j) χ ⊆ subgraphColorSet H'' χ ∧
      c₁ ∈ subgraphColorSet H'' χ ∧ c₂ ∈ subgraphColorSet H'' χ := by
  classical
  let badV₁ : Finset V := {x, y, z, w}; let badC₁ : Finset α := {χ ⟨s(z, w), hzw⟩}
  obtain ⟨H', addedR₁, removedE₁, c₁, hH'm, hDisjA₁, hSubR₁, hCardA₁, _, hCardE₁, hRemC₁,
      hc₁, hVerts₁, hCard₁, hxyIn₁, hSubCol₁, hc₁In, hKeep₁⟩ :=
    traceback_single hχ hHier j le_rfl (H j) x y hxy badV₁ badC₁ (hHier.isMatching le_rfl)
      Set.subset_union_left hxH hyH (.inr (by simp [badV₁])) (.inr (by simp [badV₁]))
      ⟨hColXY, by simpa [badC₁] using hColNe⟩ (fun _ he ↦ False.elim (he.2 he.1))
      (two_round_bound ht hji hi ((card_four_le x y z w).trans (Nat.le_add_right 4 j))
        (by rw [Finset.card_singleton]; omega) (fun _ ↦ by rw [Finset.card_singleton]; omega))
  have hzNotH' : z ∉ H'.verts := fun hz ↦ (hVerts₁ hz).elim
    (fun h ↦ h.elim hzH (fun h' ↦ Set.disjoint_left.mp hDisj h' (.inl rfl)))
    (fun hA ↦ Finset.disjoint_left.mp hDisjA₁ hA (by simp [badV₁]))
  have hwNotH' : w ∉ H'.verts := fun hw ↦ (hVerts₁ hw).elim
    (fun h ↦ h.elim hwH (fun h' ↦ Set.disjoint_left.mp hDisj h' (.inr rfl)))
    (fun hA ↦ Finset.disjoint_left.mp hDisjA₁ hA (by simp [badV₁]))
  obtain ⟨H'', c₂, hH''m, hV₂, hxyIn₂, hzwIn₂, hCard₂, hcNe, hc₂, hSubCol₂, hc₂In⟩ :=
    traceback_second_round hχ ht hji hi hHier le_rfl hH'm hzw hxH hzNotH' hwNotH' hxyIn₁
      hCard₁ hSubR₁ hCardA₁ hCardE₁ (by simpa [badC₁] using hc₁.2)
      (fun e he ↦ let ⟨heG, hb⟩ := hRemC₁ e he; ⟨heG, by simpa [badC₁] using hb⟩)
      hColZW hVerts₁ hKeep₁ ∅ (by simp) (fun _ ↦ rfl) (by simp) (fun _ he ↦ absurd he.1 he.2)
  exact ⟨H'', c₁, c₂, hH''m, hV₂, hxyIn₂, hzwIn₂, hCard₂, hcNe, hc₁.1, hc₂,
    hSubCol₁.trans hSubCol₂, hSubCol₂ hc₁In, hc₂In⟩

/-- Claim `\label{claim:traceback}` (3): two-round trace-back when `y, w` are matched in `H_j`. -/
theorem claim_traceback_three [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling α}
    (hχ : G.IsProperEdgeColoring χ) {C₀ : Set α} {R : Set V} {t : ℕ} (ht : 1 ≤ t)
    {H : ℕ → G.Subgraph} {j i : ℕ} (hji : j < i) (hi : (i : ℝ) < Real.sqrt (t : ℝ) / 2)
    (hHier : IsMatchingHierarchy G χ C₀ R t H j) {x y z w : V} (hxy : G.Adj x y)
    (hzw : G.Adj z w) (hxH : x ∉ (H j).verts) (hzH : z ∉ (H j).verts)
    (hyw : (H j).Adj y w) (hDisj : Disjoint ({x, y} : Set V) ({z, w} : Set V))
    (hColNe : χ ⟨s(x, y), hxy⟩ ≠ χ ⟨s(z, w), hzw⟩)
    (hColXY : χ ⟨s(x, y), hxy⟩ ∈ hierarchyColorSet H χ C₀ j)
    (hColZW : χ ⟨s(z, w), hzw⟩ ∈ hierarchyColorSet H χ C₀ j) :
    ∃ (H'' : G.Subgraph) (c₁ c₂ : α),
      H''.IsMatching ∧ H''.verts ⊆ R ∪ (H j).verts ∪ {x, y, z, w} ∧
      s(x, y) ∈ H''.edgeSet ∧ s(z, w) ∈ H''.edgeSet ∧
      H''.edgeSet.ncard = (H j).edgeSet.ncard + 1 ∧ c₁ ≠ c₂ ∧ c₁ ∈ C₀ ∧ c₂ ∈ C₀ ∧
      subgraphColorSet (H j) χ \ {χ ⟨s(y, w), (H j).adj_sub hyw⟩} ⊆ subgraphColorSet H'' χ ∧
      c₁ ∈ subgraphColorSet H'' χ ∧ c₂ ∈ subgraphColorSet H'' χ := by
  classical
  have hjPos : j ≠ 0 := fun h0 ↦ by simp [h0, hHier.bot] at hyw
  let K₀ := submatchingOfEdgeSet (H j) ((H j).edgeSet \ {s(y, w)})
  have hK₀verts : K₀.verts = (H j).verts \ {y, w} := by
    rw [verts_submatchingOfEdgeSet_sdiff (hHier.isMatching le_rfl)
      (Set.singleton_subset_iff.mpr hyw)]; ext v; simp
  have hK₀card : K₀.edgeSet.ncard + 1 = (H j).edgeSet.ncard := by
    rw [submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset,
      Set.ncard_sdiff_singleton_add_one hyw (Set.toFinite _)]
  have hywG : G.Adj y w := (H j).adj_sub hyw
  have hColXY_yw : χ ⟨s(x, y), hxy⟩ ≠ χ ⟨s(y, w), hywG⟩ := fun hEq ↦ Set.disjoint_left.mp hDisj
    (.inl rfl) (.inr (inj_coloredNeighbors hχ y hxy.symm hywG (by simpa [Sym2.eq_swap] using hEq)))
  have hColZW_yw : χ ⟨s(z, w), hzw⟩ ≠ χ ⟨s(y, w), hywG⟩ := fun hEq ↦
    Set.disjoint_left.mp hDisj (.inr rfl) (.inl (inj_coloredNeighbors hχ w hywG.symm hzw.symm
      (by simpa [Sym2.eq_swap] using hEq.symm)))
  let badV₁ : Finset V := {x, y, z, w}
  let badC₁ : Finset α := {χ ⟨s(y, w), hywG⟩, χ ⟨s(z, w), hzw⟩}
  have hMissK₀ : ∀ e ∈ (H j).edgeSet \ K₀.edgeSet,
      ∃ he : e ∈ G.edgeSet, χ ⟨e, he⟩ ∈ ({χ ⟨s(y, w), hywG⟩} : Set α) := fun e ⟨heHj, heNot⟩ ↦
    have hEq : e = s(y, w) := by_contra fun hNe ↦ heNot
      (by rw [submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset]; exact ⟨heHj, hNe⟩)
    ⟨hEq ▸ hywG, congrArg χ (Subtype.ext hEq)⟩
  obtain ⟨H', addedR₁, removedE₁, c₁, hH'm, hDisjA₁, hSubR₁, hCardA₁, _, hCardE₁, hRemC₁,
      hc₁, hVerts₁, hCard₁, hxyIn₁, hSubCol₁, hc₁In, hKeep₁⟩ :=
    traceback_single hχ hHier j le_rfl K₀ x y hxy badV₁ badC₁
      (isMatching_submatchingOfEdgeSet (hHier.isMatching le_rfl) _)
      ((submatchingOfEdgeSet_le _ _).1.trans Set.subset_union_left)
      (fun h ↦ hxH (hK₀verts ▸ h).1) (fun h ↦ (hK₀verts ▸ h).2 (.inl rfl))
      (.inr (by simp [badV₁])) (.inr (by simp [badV₁])) ⟨hColXY, by simp [badC₁, hColXY_yw, hColNe]⟩
      (fun e he ↦ let ⟨heG, h⟩ := hMissK₀ e he
        ⟨heG, Finset.mem_coe.mpr (by simp [badC₁, Set.mem_singleton_iff.mp h])⟩)
      (two_round_bound ht hji hi ((card_four_le x y z w).trans (Nat.le_add_right 4 j))
        (Finset.card_le_two.trans (by omega)) (fun h ↦ absurd h hjPos))
  have hzNotH' : z ∉ H'.verts := fun hz ↦ (hVerts₁ hz).elim (fun h ↦ h.elim (fun hzK ↦
    hzH ((submatchingOfEdgeSet_le _ _).1 hzK)) (fun h' ↦ Set.disjoint_left.mp hDisj h' (.inl rfl)))
    (fun hA ↦ Finset.disjoint_left.mp hDisjA₁ hA (by simp [badV₁]))
  have hwNotH' : w ∉ H'.verts := fun hw ↦ (hVerts₁ hw).elim (fun h ↦ h.elim (fun hwK ↦
    (hK₀verts ▸ hwK).2 (.inr rfl)) (fun h' ↦ Set.disjoint_left.mp hDisj h' (.inr rfl)))
    (fun hA ↦ Finset.disjoint_left.mp hDisjA₁ hA (by simp [badV₁]))
  obtain ⟨H'', c₂, hH''m, hV₂, hxyIn₂, hzwIn₂, hCard₂, hcNe, hc₂, hSubCol₂, hc₂In⟩ :=
    traceback_second_round hχ ht hji hi hHier (submatchingOfEdgeSet_le _ _) hH'm hzw hxH
      hzNotH' hwNotH' hxyIn₁ hCard₁ hSubR₁ hCardA₁ hCardE₁
      (fun (h : c₁ = _) ↦ hc₁.2 (Finset.mem_coe.mpr (by simp [badC₁, h])))
      (fun e he ↦ let ⟨heG, hb⟩ := hRemC₁ e he
        ⟨heG, fun hEq ↦ hb (Finset.mem_coe.mpr (by simp [badC₁, hEq]))⟩)
      hColZW hVerts₁ hKeep₁ {χ ⟨s(y, w), hywG⟩} (by simp) (fun h ↦ absurd h hjPos)
      (by simpa using hColZW_yw)
      (fun e he ↦ let ⟨heG, h⟩ := hMissK₀ e he; ⟨heG, by simpa using h⟩)
  have hColDiff : subgraphColorSet (H j) χ \ {χ ⟨s(y, w), hywG⟩} ⊆ subgraphColorSet K₀ χ := by
    rintro c ⟨hcH, hcNe⟩; obtain ⟨e, he, rfl⟩ := mem_subgraphColorSet_iff.mp hcH
    refine mem_subgraphColorSet_iff.mpr ⟨e, ?_, rfl⟩
    rw [submatchingOfEdgeSet_edgeSet_of_subset Set.sdiff_subset]
    exact ⟨he, fun hEq ↦ hcNe (Set.mem_singleton_iff.mpr (congrArg χ (Subtype.ext hEq)))⟩
  exact ⟨H'', c₁, c₂, hH''m, hV₂, hxyIn₂, hzwIn₂, hCard₂.trans (by rw [← hK₀card]), hcNe, hc₁.1,
    hc₂, hColDiff.trans (hSubCol₁.trans hSubCol₂), hSubCol₂ hc₁In, hc₂In⟩

end ClaimTraceback

end Papers.arxiv_2602_23801
