module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Thu-Le Tran, Cao Minh Quang, Nguyen Chi Tam, and Kien Trung
Nguyen, "A Crawling Metric on the Space of Subtrees of a Tree", arXiv:2610.24448v1
(submitted 2026-10-17; updated 2026-10-20), https://arxiv.org/abs/2610.24448.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_24448.Metric

/-!
# Join-Length Formula and Crawling Characterization of the Metric

This module formalizes Section 3 of Tran, Quang, Tam, and Nguyen (arXiv:2610.24448v1),
interpreting the crawling distance `Papers.arxiv_2610_24448.crawlingDist` (`dist` on
`Papers.arxiv_2610_24448.Subtree G`) as the minimum cost of moving between subtrees via finite
overlapping chains without jumps:

1. **Join-length distance formula**: `crawlingDist_eq_sup_len_sub_half_add` and
   `dist_eq_sup_len_sub_half_add`, expressing `dist X Y` as
   `(X ⊔ Y).len - (1 / 2 : ℝ) * (X.len + Y.len)`.
2. **Crawls and cost functions**: `Crawl`, `crawlCostList`, `crawlSymmDiffCostList`,
   `Crawl.cost`, `Crawl.cost_nonneg`, `Crawl.cost_eq_symmDiff`, and the triangle-inequality lower
   bound `Crawl.dist_le_cost`.
3. **Optimal crawls and variational characterization**: `inflateDeflateCrawl`,
   `cost_inflateDeflateCrawl`, `deflateInflateCrawl`, `cost_deflateInflateCrawl`,
   `isLeast_range_crawl_cost`, and `sInf_range_crawl_cost_eq`.
4. **Concrete branching witness**: `fig1_crawl_witness` on `fig1Tree`.

## Main declarations

- `Papers.arxiv_2610_24448.crawlingDist_eq_sup_len_sub_half_add`,
  `Papers.arxiv_2610_24448.dist_eq_sup_len_sub_half_add`
- `Papers.arxiv_2610_24448.Crawl`, `Papers.arxiv_2610_24448.crawlCostList`,
  `Papers.arxiv_2610_24448.crawlSymmDiffCostList`, `Papers.arxiv_2610_24448.Crawl.cost`,
  `Papers.arxiv_2610_24448.Crawl.cost_def`, `Papers.arxiv_2610_24448.Crawl.cost_nonneg`,
  `Papers.arxiv_2610_24448.Crawl.cost_eq_symmDiff`, `Papers.arxiv_2610_24448.Crawl.dist_le_cost`
- `Papers.arxiv_2610_24448.inflateDeflateCrawl`,
  `Papers.arxiv_2610_24448.vertices_inflateDeflateCrawl`,
  `Papers.arxiv_2610_24448.cost_inflateDeflateCrawl`
- `Papers.arxiv_2610_24448.deflateInflateCrawl`,
  `Papers.arxiv_2610_24448.vertices_deflateInflateCrawl`,
  `Papers.arxiv_2610_24448.cost_deflateInflateCrawl`
- `Papers.arxiv_2610_24448.isLeast_range_crawl_cost`,
  `Papers.arxiv_2610_24448.sInf_range_crawl_cost_eq`
- `Papers.arxiv_2610_24448.fig1_crawl_witness`

## Source correspondence (arXiv:2610.24448v1)

- Section 3, Definition 3.1 (Crawl): `Crawl`, `crawlCostList`, `crawlSymmDiffCostList`,
  `Crawl.cost`, `Crawl.cost_eq_symmDiff`.
- Section 3, Proposition 3.2: `crawlingDist_eq_sup_len_sub_half_add`,
  `dist_eq_sup_len_sub_half_add`.
- Section 3, Proposition 3.3 (Inflate, then deflate): `inflateDeflateCrawl`,
  `cost_inflateDeflateCrawl`.
- Section 3, Proposition 3.4 (Deflate, then inflate): `deflateInflateCrawl`,
  `cost_deflateInflateCrawl`.
- Section 3, Theorem 3.5: `isLeast_range_crawl_cost`, `sInf_range_crawl_cost_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2610_24448

open MetricGraph MeasureTheory Set
open scoped symmDiff

/-! ### 1. Join-Length Representation of the Crawling Metric -/

section HullDistance

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

private lemma lengthMeasure_real_disjoint_union (A B : Set G.Point)
    (hBm : MeasurableSet B) (hd : Disjoint A B) :
    G.lengthMeasure.real (A ∪ B) = G.lengthMeasure.real A + G.lengthMeasure.real B := by
  rw [Measure.real_def, Measure.real_def, Measure.real_def,
    measure_union hd hBm, ENNReal.toReal_add (G.lengthMeasure_ne_top A) (G.lengthMeasure_ne_top B)]

private lemma lengthMeasure_real_union_sub_half_add (X Y : Subtree G) :
    G.lengthMeasure.real ((X : Set G.Point) ∪ Y) - (1 / 2 : ℝ) * (X.len + Y.len) =
      (1 / 2 : ℝ) * G.lengthMeasure.real ((X : Set G.Point) ∆ Y) := by
  have hXm := X.measurableSet_carrier
  have hYm := Y.measurableSet_carrier
  have hmX : X.len = G.lengthMeasure.real ((X : Set G.Point) \ Y) +
      G.lengthMeasure.real ((X : Set G.Point) ∩ Y) := by
    rw [Subtree.len_def]
    conv_lhs => rw [← Set.sdiff_union_inter (X : Set G.Point) Y]
    exact lengthMeasure_real_disjoint_union _ _ (hXm.inter hYm)
      (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2)
  have hmY : Y.len = G.lengthMeasure.real ((Y : Set G.Point) \ X) +
      G.lengthMeasure.real ((X : Set G.Point) ∩ Y) := by
    rw [Subtree.len_def, Set.inter_comm (X : Set G.Point)]
    conv_lhs => rw [← Set.sdiff_union_inter (Y : Set G.Point) X]
    exact lengthMeasure_real_disjoint_union _ _ (hYm.inter hXm)
      (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2)
  have hsd : G.lengthMeasure.real ((X : Set G.Point) ∆ Y) =
      G.lengthMeasure.real ((X : Set G.Point) \ Y) +
        G.lengthMeasure.real ((Y : Set G.Point) \ X) := by
    change G.lengthMeasure.real (((X : Set G.Point) \ Y) ∪ ((Y : Set G.Point) \ X)) = _
    exact lengthMeasure_real_disjoint_union _ _ (hYm.diff hXm) disjoint_sdiff_sdiff
  have hU_split : (X : Set G.Point) ∪ Y =
      ((X : Set G.Point) ∆ Y) ∪ ((X : Set G.Point) ∩ Y) := by
    ext x; simp only [mem_union, mem_symmDiff, mem_inter_iff]; tauto
  have hmU : G.lengthMeasure.real ((X : Set G.Point) ∪ Y) =
      G.lengthMeasure.real ((X : Set G.Point) ∆ Y) +
        G.lengthMeasure.real ((X : Set G.Point) ∩ Y) := by
    conv_lhs => rw [hU_split]
    refine lengthMeasure_real_disjoint_union _ _ (hXm.inter hYm) ?_
    rw [Set.disjoint_left]
    rintro x (⟨_, hxY⟩ | ⟨_, hxX⟩) ⟨hxX', hxY'⟩
    · exact hxY hxY'
    · exact hxX hxX'
  linarith

/-- Join-length formula for `crawlingDist`:
`crawlingDist X Y = (X ⊔ Y).len - (1 / 2 : ℝ) * (X.len + Y.len)`. -/
theorem crawlingDist_eq_sup_len_sub_half_add (X Y : Subtree G) :
    crawlingDist X Y = (X ⊔ Y).len - (1 / 2 : ℝ) * (X.len + Y.len) := by
  rw [Subtree.sup_len_eq, crawlingDist_eq]
  linarith [lengthMeasure_real_union_sub_half_add X Y]

/-- Join-length formula for `dist` on `Subtree G`:
`dist X Y = (X ⊔ Y).len - (1 / 2 : ℝ) * (X.len + Y.len)`. -/
theorem dist_eq_sup_len_sub_half_add (X Y : Subtree G) :
    dist X Y = (X ⊔ Y).len - (1 / 2 : ℝ) * (X.len + Y.len) := by
  rw [Subtree.dist_eq_crawlingDist, crawlingDist_eq_sup_len_sub_half_add]

end HullDistance

/-! ### 2. Crawls, Cost Formulas, and Metric Lower Bound -/

section CrawlDefs

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- A *crawl* from subtree `X` to subtree `Y` is a finite nonempty sequence
`Z₀, Z₁, ..., Zₖ` of subtrees starting at `X`, ending at `Y`, in which consecutive subtrees
overlap (`Zᵢ₋₁ ∩ Zᵢ ≠ ∅`). -/
@[ext]
structure Crawl (X Y : Subtree G) where
  /-- Underlying finite sequence of subtrees. -/
  vertices : List (Subtree G)
  /-- The sequence of subtrees is nonempty. -/
  nonempty : vertices ≠ []
  /-- The sequence begins at `X`. -/
  head_eq : vertices.head nonempty = X
  /-- The sequence terminates at `Y`. -/
  last_eq : vertices.getLast nonempty = Y
  /-- Consecutive subtrees in the sequence intersect. -/
  chain_overlap : vertices.IsChain (fun A B : Subtree G ↦ ((A : Set G.Point) ∩ B).Nonempty)

/-- Total crawling cost of a list of subtrees summed via `dist`. -/
noncomputable def crawlCostList : List (Subtree G) → ℝ
  | [] | [_] => 0
  | A :: B :: rest => dist A B + crawlCostList (B :: rest)

@[simp, grind =]
lemma crawlCostList_nil : crawlCostList (G := G) [] = 0 := rfl

@[simp, grind =]
lemma crawlCostList_singleton (A : Subtree G) : crawlCostList [A] = 0 := rfl

@[simp, grind =]
lemma crawlCostList_cons_cons (A B : Subtree G) (rest : List (Subtree G)) :
    crawlCostList (A :: B :: rest) = dist A B + crawlCostList (B :: rest) := rfl

/-- Total crawling cost of a list of subtrees summed via half symmetric-difference lengths. -/
noncomputable def crawlSymmDiffCostList : List (Subtree G) → ℝ
  | [] | [_] => 0
  | A :: B :: rest =>
      (1 / 2 : ℝ) * G.lengthMeasure.real ((A : Set G.Point) ∆ B) +
        crawlSymmDiffCostList (B :: rest)

@[simp, grind =]
lemma crawlSymmDiffCostList_nil : crawlSymmDiffCostList (G := G) [] = 0 := rfl

@[simp, grind =]
lemma crawlSymmDiffCostList_singleton (A : Subtree G) : crawlSymmDiffCostList [A] = 0 := rfl

@[simp, grind =]
lemma crawlSymmDiffCostList_cons_cons (A B : Subtree G) (rest : List (Subtree G)) :
    crawlSymmDiffCostList (A :: B :: rest) =
      (1 / 2 : ℝ) * G.lengthMeasure.real ((A : Set G.Point) ∆ B) +
        crawlSymmDiffCostList (B :: rest) := rfl

/-- Nonnegativity of `crawlCostList`. -/
lemma crawlCostList_nonneg : ∀ L : List (Subtree G), 0 ≤ crawlCostList L
  | [] | [_] => le_rfl
  | A :: B :: rest => add_nonneg (@dist_nonneg _ _ A B) (crawlCostList_nonneg (B :: rest))

/-- Nonnegativity of `crawlSymmDiffCostList`. -/
lemma crawlSymmDiffCostList_nonneg : ∀ L : List (Subtree G), 0 ≤ crawlSymmDiffCostList L
  | [] | [_] => le_rfl
  | _ :: B :: rest =>
      add_nonneg (mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg)
        (crawlSymmDiffCostList_nonneg (B :: rest))

/-- For any overlapping chain of subtrees, `crawlCostList L` equals `crawlSymmDiffCostList L`. -/
lemma crawlCostList_eq_crawlSymmDiffCostList :
    ∀ {L : List (Subtree G)},
      L.IsChain (fun A B : Subtree G ↦ ((A : Set G.Point) ∩ B).Nonempty) →
        crawlCostList L = crawlSymmDiffCostList L
  | [], _ => rfl
  | [_], _ => rfl
  | A :: B :: rest, hchain => by
      rw [List.isChain_cons_cons] at hchain
      have hAB : ¬ Disjoint (A : Set G.Point) B :=
        Set.not_disjoint_iff_nonempty_inter.mpr hchain.1
      rw [crawlCostList_cons_cons, crawlSymmDiffCostList_cons_cons,
        Subtree.dist_eq_crawlingDist, crawlingDist_eq_of_not_disjoint hAB,
        crawlCostList_eq_crawlSymmDiffCostList hchain.2]

private lemma dist_le_crawlCostList :
    ∀ (L : List (Subtree G)) (hne : L ≠ []),
      dist (L.head hne) (L.getLast hne) ≤ crawlCostList L
  | [], hne => absurd rfl hne
  | [A], _ => by simp
  | A :: B :: rest, _ => by
      have hneB : (B :: rest) ≠ [] := List.cons_ne_nil B rest
      have ih := dist_le_crawlCostList (B :: rest) hneB
      have hhead : (A :: B :: rest).head (List.cons_ne_nil A (B :: rest)) = A := rfl
      have hlast : (A :: B :: rest).getLast (List.cons_ne_nil A (B :: rest)) =
          (B :: rest).getLast hneB := rfl
      have hheadB : (B :: rest).head hneB = B := rfl
      rw [hhead, hlast, crawlCostList_cons_cons]
      rw [hheadB] at ih
      exact (dist_triangle A B ((B :: rest).getLast hneB)).trans (add_le_add le_rfl ih)

namespace Crawl

/-- Cost of a crawl `γ`, defined as the sum of crawling distances along consecutive steps. -/
noncomputable def cost {X Y : Subtree G} (γ : Crawl X Y) : ℝ :=
  crawlCostList γ.vertices

/-- Definitional unfolding of `Crawl.cost`. -/
lemma cost_def {X Y : Subtree G} (γ : Crawl X Y) :
    γ.cost = crawlCostList γ.vertices := rfl

/-- The cost of any crawl is nonnegative. -/
theorem cost_nonneg {X Y : Subtree G} (γ : Crawl X Y) : 0 ≤ γ.cost :=
  crawlCostList_nonneg γ.vertices

/-- Equivalent symmetric-difference formula for the cost of a crawl:
`γ.cost = crawlSymmDiffCostList γ.vertices`. -/
theorem cost_eq_symmDiff {X Y : Subtree G} (γ : Crawl X Y) :
    γ.cost = crawlSymmDiffCostList γ.vertices :=
  crawlCostList_eq_crawlSymmDiffCostList γ.chain_overlap

/-- Metric lower bound on crawl cost: `dist X Y ≤ γ.cost` for every crawl `γ` from `X` to `Y`. -/
theorem dist_le_cost {X Y : Subtree G} (γ : Crawl X Y) : dist X Y ≤ γ.cost := by
  have h := dist_le_crawlCostList γ.vertices γ.nonempty
  rwa [γ.head_eq, γ.last_eq, ← cost_def] at h

end Crawl

end CrawlDefs

/-! ### 3. Optimal Crawls and Variational Characterization of the Metric -/

section OptimalCrawls

variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsMetricTree]

/-- The inflate-then-deflate crawl `X → X ⊔ Y → Y`. -/
noncomputable def inflateDeflateCrawl (X Y : Subtree G) : Crawl X Y where
  vertices := [X, X ⊔ Y, Y]
  nonempty := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := rfl
  chain_overlap := by
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    refine ⟨?_, ?_, List.isChain_singleton _⟩
    · obtain ⟨x, hx⟩ := X.nonempty_carrier
      exact ⟨x, hx, (le_sup_left : X ≤ X ⊔ Y) hx⟩
    · obtain ⟨y, hy⟩ := Y.nonempty_carrier
      exact ⟨y, (le_sup_right : Y ≤ X ⊔ Y) hy, hy⟩

@[simp, grind =]
lemma vertices_inflateDeflateCrawl (X Y : Subtree G) :
    (inflateDeflateCrawl X Y).vertices = [X, X ⊔ Y, Y] := rfl

private lemma lengthMeasure_real_symmDiff_of_subset {A B : Subtree G} (hAB : A ≤ B) :
    G.lengthMeasure.real ((A : Set G.Point) ∆ B) = B.len - A.len := by
  have hsub : (A : Set G.Point) ⊆ B := Subtree.le_iff_subset.mp hAB
  have hsd : (A : Set G.Point) ∆ B = (B : Set G.Point) \ A := by
    ext x; simp only [mem_symmDiff, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hxA, hxB⟩ ↦ absurd (hsub hxA) hxB) id,
      fun ⟨hxB, hxA⟩ ↦ Or.inr ⟨hxB, hxA⟩⟩
  have hsplit : (B : Set G.Point) = ((B : Set G.Point) \ A) ∪ A :=
    (Set.sdiff_union_of_subset hsub).symm
  have hmB : B.len = G.lengthMeasure.real ((B : Set G.Point) \ A) + A.len := by
    rw [Subtree.len_def, Subtree.len_def]; conv_lhs => rw [hsplit]
    exact lengthMeasure_real_disjoint_union _ _ A.measurableSet_carrier disjoint_sdiff_self_left
  rw [hsd]; linarith

/-- Optimality of the inflate-then-deflate crawl:
`(inflateDeflateCrawl X Y).cost = dist X Y`. -/
theorem cost_inflateDeflateCrawl (X Y : Subtree G) :
    (inflateDeflateCrawl X Y).cost = dist X Y := by
  rw [Crawl.cost_eq_symmDiff, vertices_inflateDeflateCrawl,
    crawlSymmDiffCostList_cons_cons, crawlSymmDiffCostList_cons_cons,
    crawlSymmDiffCostList_singleton, add_zero, symmDiff_comm ((X ⊔ Y : Subtree G) : Set G.Point),
    lengthMeasure_real_symmDiff_of_subset (le_sup_left : X ≤ X ⊔ Y),
    lengthMeasure_real_symmDiff_of_subset (le_sup_right : Y ≤ X ⊔ Y),
    dist_eq_sup_len_sub_half_add]
  ring

/-- The deflate-then-inflate crawl `X → X ∩ Y → Y` when `X` and `Y` overlap. -/
noncomputable def deflateInflateCrawl (X Y : Subtree G)
    (hne : ((X : Set G.Point) ∩ Y).Nonempty) : Crawl X Y where
  vertices := [X, X.inter Y hne, Y]
  nonempty := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := rfl
  chain_overlap := by
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    have hne' := hne
    obtain ⟨z, hzX, hzY⟩ := hne'
    refine ⟨⟨z, hzX, (Subtree.mem_inter_iff X Y hne z).mpr ⟨hzX, hzY⟩⟩,
      ⟨z, (Subtree.mem_inter_iff X Y hne z).mpr ⟨hzX, hzY⟩, hzY⟩,
      List.isChain_singleton _⟩

@[simp, grind =]
lemma vertices_deflateInflateCrawl (X Y : Subtree G)
    (hne : ((X : Set G.Point) ∩ Y).Nonempty) :
    (deflateInflateCrawl X Y hne).vertices = [X, X.inter Y hne, Y] := rfl

/-- Optimality of the deflate-then-inflate crawl:
`(deflateInflateCrawl X Y hne).cost = dist X Y`. -/
theorem cost_deflateInflateCrawl (X Y : Subtree G)
    (hne : ((X : Set G.Point) ∩ Y).Nonempty) :
    (deflateInflateCrawl X Y hne).cost = dist X Y := by
  have hsd1 : (X : Set G.Point) ∆ ((X.inter Y hne : Subtree G) : Set G.Point) =
      (X : Set G.Point) \ Y := by
    rw [Subtree.coe_inter]; ext x; simp only [mem_symmDiff, mem_sdiff, mem_inter_iff]; tauto
  have hsd2 : ((X.inter Y hne : Subtree G) : Set G.Point) ∆ Y =
      (Y : Set G.Point) \ X := by
    rw [Subtree.coe_inter]; ext x; simp only [mem_symmDiff, mem_sdiff, mem_inter_iff]; tauto
  have hsd_sum : G.lengthMeasure.real ((X : Set G.Point) \ Y) +
      G.lengthMeasure.real ((Y : Set G.Point) \ X) =
      G.lengthMeasure.real ((X : Set G.Point) ∆ Y) := by
    change _ = G.lengthMeasure.real (((X : Set G.Point) \ Y) ∪ ((Y : Set G.Point) \ X))
    exact (lengthMeasure_real_disjoint_union _ _
      (Y.measurableSet_carrier.diff X.measurableSet_carrier) disjoint_sdiff_sdiff).symm
  have hnot : ¬ Disjoint (X : Set G.Point) Y := Set.not_disjoint_iff_nonempty_inter.mpr hne
  rw [Crawl.cost_eq_symmDiff, vertices_deflateInflateCrawl,
    crawlSymmDiffCostList_cons_cons, crawlSymmDiffCostList_cons_cons,
    crawlSymmDiffCostList_singleton, add_zero, hsd1, hsd2,
    Subtree.dist_eq_crawlingDist, crawlingDist_eq_of_not_disjoint hnot, ← mul_add, hsd_sum]

/-- The crawling distance `dist X Y` is the least element of the set of costs of crawls from `X`
to `Y`. -/
theorem isLeast_range_crawl_cost (X Y : Subtree G) :
    IsLeast (Set.range (fun γ : Crawl X Y ↦ γ.cost)) (dist X Y) :=
  ⟨⟨inflateDeflateCrawl X Y, cost_inflateDeflateCrawl X Y⟩, by
    rintro _ ⟨γ, rfl⟩
    exact γ.dist_le_cost⟩

/-- Variational characterization of the crawling metric:
`sInf (Set.range (fun γ : Crawl X Y ↦ γ.cost)) = dist X Y`. -/
theorem sInf_range_crawl_cost_eq (X Y : Subtree G) :
    sInf (Set.range (fun γ : Crawl X Y ↦ γ.cost)) = dist X Y :=
  (isLeast_range_crawl_cost X Y).csInf_eq

end OptimalCrawls

/-! ### 4. Concrete Branching Witness on Figure 1 -/

section Fig1Witness

private lemma fig1Tree_edgeMap_ne_edge_two_and_vertex_three (e : Fin 4) (he : e ≠ 2) (u : ℝ) :
    (∀ s, fig1Tree.edgeMap e u ≠ .edge 2 s) ∧ fig1Tree.edgeMap e u ≠ .vertex 3 := by
  by_cases hu0 : u ≤ 0
  · rw [fig1Tree.edgeMap_of_le_zero e hu0]
    refine And.intro (fun _ h ↦ by cases h) (fun h ↦ ?_)
    injection h with hv; revert hv; rw [fig1Tree_def]
    fin_cases e <;> decide
  · by_cases hul : fig1Tree.edgeLen e ≤ u
    · rw [fig1Tree.edgeMap_of_ge_edgeLen e hul]
      refine And.intro (fun _ h ↦ by cases h) (fun h ↦ ?_)
      injection h with hv; revert hv; rw [fig1Tree_def]
      fin_cases e <;> first | decide | exact absurd rfl he
    · rw [fig1Tree.edgeMap_of_mem_Ioo e ⟨not_le.mp hu0, not_le.mp hul⟩]
      exact And.intro (fun _ h ↦ by injection h with hee _; exact he hee) (fun h ↦ by cases h)

private lemma fig1_edgeMap_two_mem_fig1Subtree_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) :
    fig1Tree.edgeMap 2 t ∈ fig1Subtree ↔ t ≤ 2 := by
  have hlen2 : fig1Tree.edgeLen 2 = 4 := rfl
  have htgt2 : fig1Tree.tgt 2 = 3 := rfl
  constructor
  · intro hmem
    change fig1Tree.edgeMap 2 t ∈ (fig1Subtree : Set fig1Tree.Point) at hmem
    rw [fig1Subtree_def] at hmem
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · norm_num
    · rcases eq_or_lt_of_le ht.2 with rfl | ht4
      · rw [← hlen2, fig1Tree.edgeMap_edgeLen 2, htgt2] at hmem
        rcases hmem with (((⟨u, _, hu_eq⟩ | ⟨u, _, hu_eq⟩) | ⟨u, hu, hu_eq⟩) | ⟨u, _, hu_eq⟩)
        · exact absurd hu_eq (fig1Tree_edgeMap_ne_edge_two_and_vertex_three 0 (by decide) u).2
        · exact absurd hu_eq (fig1Tree_edgeMap_ne_edge_two_and_vertex_three 1 (by decide) u).2
        · rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · rw [fig1Tree.edgeMap_zero 2] at hu_eq; cases hu_eq
          · rw [fig1Tree.edgeMap_of_mem_Ioo 2 ⟨hu0, by linarith [hu.2, hlen2]⟩] at hu_eq
            cases hu_eq
        · exact absurd hu_eq (fig1Tree_edgeMap_ne_edge_two_and_vertex_three 3 (by decide) u).2
      · have hpt : fig1Tree.edgeMap 2 t = .edge 2 ⟨t, ht0, by linarith [hlen2]⟩ :=
          fig1Tree.edgeMap_of_mem_Ioo 2 ⟨ht0, by linarith [hlen2]⟩
        rcases hmem with (((⟨u, _, hu_eq⟩ | ⟨u, _, hu_eq⟩) | ⟨u, hu, hu_eq⟩) | ⟨u, _, hu_eq⟩)
        · exact absurd (hu_eq.trans hpt)
            ((fig1Tree_edgeMap_ne_edge_two_and_vertex_three 0 (by decide) u).1 _)
        · exact absurd (hu_eq.trans hpt)
            ((fig1Tree_edgeMap_ne_edge_two_and_vertex_three 1 (by decide) u).1 _)
        · have hinj : Set.InjOn (fig1Tree.edgeMap 2) (Set.Icc 0 4) := by
            rw [← hlen2]; exact (fig1Tree.injOn_edgeMap_Icc_iff 2).mpr (by decide)
          linarith [hinj ⟨hu.1, by linarith [hu.2]⟩ ht hu_eq, hu.2]
        · exact absurd (hu_eq.trans hpt)
            ((fig1Tree_edgeMap_ne_edge_two_and_vertex_three 3 (by decide) u).1 _)
  · intro ht2
    change fig1Tree.edgeMap 2 t ∈ (fig1Subtree : Set fig1Tree.Point)
    rw [fig1Subtree_def]; exact Or.inl (Or.inr ⟨t, ⟨ht.1, ht2⟩, rfl⟩)

private lemma fig1_coe_segment_edge_two {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) :
    ((Subtree.segment (fig1Tree.edgeMap 2 a) (fig1Tree.edgeMap 2 b) : Subtree fig1Tree) :
      Set fig1Tree.Point) = fig1Tree.edgeMap 2 '' Set.Icc a b := by
  have hlen2 : fig1Tree.edgeLen 2 = 4 := rfl
  have ha_icc : a ∈ Set.Icc 0 (fig1Tree.edgeLen 2) := ⟨ha, by linarith⟩
  have hb_icc : b ∈ Set.Icc 0 (fig1Tree.edgeLen 2) := ⟨ha.trans hab, by linarith⟩
  have hconv := Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
    (Metric.IsRealTree.isGeodesicallyConvex_metricSegment
      (Point.vertex (fig1Tree.src 2) : fig1Tree.Point) (.vertex (fig1Tree.tgt 2)))
  rw [fig1Tree.metricSegment_src_tgt_eq_closedEdgeSet 2] at hconv
  rw [Subtree.coe_segment]
  ext z; constructor
  · intro hz
    have hz_closed : z ∈ fig1Tree.closedEdgeSet 2 :=
      hconv _ ((fig1Tree.mem_closedEdgeSet_iff 2).mpr ⟨a, ha_icc, rfl⟩)
        _ ((fig1Tree.mem_closedEdgeSet_iff 2).mpr ⟨b, hb_icc, rfl⟩) hz
    obtain ⟨t, ht, rfl⟩ := (fig1Tree.mem_closedEdgeSet_iff 2).mp hz_closed
    rw [Metric.mem_metricSegment_iff,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2 ha_icc ht,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2 ht hb_icc,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2 ha_icc hb_icc,
      abs_of_nonneg (sub_nonneg.mpr hab)] at hz
    have hat : a ≤ t := by
      by_contra hlt; push Not at hlt
      rw [abs_of_neg (sub_neg.mpr hlt)] at hz
      linarith [le_abs_self (b - t)]
    have htb : t ≤ b := by
      by_contra hlt; push Not at hlt
      rw [abs_of_neg (sub_neg.mpr hlt)] at hz
      linarith [le_abs_self (t - a)]
    exact ⟨t, ⟨hat, htb⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have ht_icc : t ∈ Set.Icc 0 (fig1Tree.edgeLen 2) := ⟨ha.trans ht.1, by linarith [ht.2]⟩
    rw [Metric.mem_metricSegment_iff,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2 ha_icc ht_icc,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2 ht_icc hb_icc,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2 ha_icc hb_icc,
      abs_of_nonneg (sub_nonneg.mpr ht.1),
      abs_of_nonneg (sub_nonneg.mpr ht.2),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

/-- Concrete branching crawl witness on `fig1Tree`:
1. For `fig1Subtree` (length `7`) and the disjoint subtree `Z = [3, 4]` on edge `2` (length `1`),
   `fig1Subtree ⊔ Z` has length `9`, `inflateDeflateCrawl fig1Subtree Z` achieves the optimal cost
   `5 = dist fig1Subtree Z`, `sInf (Set.range (fun γ : Crawl fig1Subtree Z ↦ γ.cost)) = 5`, and
   crawling via `⊤ : Subtree fig1Tree` gives a strictly suboptimal crawl of cost `13 / 2`.
2. For `fig1Subtree` and the overlapping non-nested subtree `W = [1, 4]` on edge `2` (length `3`),
   `fig1Subtree.inter W hne` has length `1`, `fig1Subtree ⊔ W` has length `9`, both
   `inflateDeflateCrawl fig1Subtree W` and `deflateInflateCrawl fig1Subtree W hne` achieve the
   optimal cost `4 = dist fig1Subtree W`, and
   `sInf (Set.range (fun γ : Crawl fig1Subtree W ↦ γ.cost)) = 4`. -/
theorem fig1_crawl_witness :
    let Z : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 2 3) (fig1Tree.edgeMap 2 4)
    let W : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 2 1) (fig1Tree.edgeMap 2 4)
    ∃ (hne : ((fig1Subtree : Set fig1Tree.Point) ∩ W).Nonempty)
      (γDetour : Crawl fig1Subtree Z),
      (fig1Subtree ⊔ Z).len = 9 ∧
      (inflateDeflateCrawl fig1Subtree Z).cost = 5 ∧
      sInf (Set.range (fun γ : Crawl fig1Subtree Z ↦ γ.cost)) = 5 ∧
      γDetour.cost = 13 / 2 ∧
      dist fig1Subtree Z < γDetour.cost ∧
      ¬ fig1Subtree ≤ W ∧ ¬ W ≤ fig1Subtree ∧
      (fig1Subtree.inter W hne).len = 1 ∧
      (fig1Subtree ⊔ W).len = 9 ∧
      dist fig1Subtree W = 4 ∧
      (inflateDeflateCrawl fig1Subtree W).cost = 4 ∧
      (deflateInflateCrawl fig1Subtree W hne).cost = 4 ∧
      sInf (Set.range (fun γ : Crawl fig1Subtree W ↦ γ.cost)) = 4 := by
  let Z : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 2 3) (fig1Tree.edgeMap 2 4)
  let W : Subtree fig1Tree := Subtree.segment (fig1Tree.edgeMap 2 1) (fig1Tree.edgeMap 2 4)
  have hlen2 : fig1Tree.edgeLen 2 = 4 := rfl
  have hinj2 : Set.InjOn (fig1Tree.edgeMap 2) (Set.Icc 0 4) := by
    rw [← hlen2]; exact (fig1Tree.injOn_edgeMap_Icc_iff 2).mpr (by decide)
  obtain ⟨_, _, _, hZ_len, _, _, hdist_XZ, _⟩ := fig1Subtree_metric_bridge_witness
  have hsup_XZ : (fig1Subtree ⊔ Z).len = 9 := by
    have hd := dist_eq_sup_len_sub_half_add fig1Subtree Z
    rw [hdist_XZ, fig1Subtree_len, hZ_len] at hd
    linarith
  have htop_len : (⊤ : Subtree fig1Tree).len = 21 / 2 := by
    rw [Subtree.len_top, Fin.sum_univ_four]
    norm_num [fig1Tree_def]
  have hdist_X_top : dist fig1Subtree (⊤ : Subtree fig1Tree) = 7 / 4 := by
    rw [dist_eq_sup_len_sub_half_add, sup_top_eq, fig1Subtree_len, htop_len]
    norm_num
  have hdist_top_Z : dist (⊤ : Subtree fig1Tree) Z = 19 / 4 := by
    rw [dist_eq_sup_len_sub_half_add, top_sup_eq, hZ_len, htop_len]
    norm_num
  let γDetour : Crawl fig1Subtree Z :=
    { vertices := [fig1Subtree, ⊤, Z]
      nonempty := List.cons_ne_nil _ _
      head_eq := rfl
      last_eq := rfl
      chain_overlap := by
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨?_, ?_, List.isChain_singleton _⟩
        · obtain ⟨x, hx⟩ := fig1Subtree.nonempty_carrier
          exact ⟨x, hx, Subtree.mem_top x⟩
        · obtain ⟨z, hz⟩ := Z.nonempty_carrier
          exact ⟨z, Subtree.mem_top z, hz⟩ }
  have hDetour_cost : γDetour.cost = 13 / 2 := by
    rw [Crawl.cost_def]
    change crawlCostList [fig1Subtree, ⊤, Z] = 13 / 2
    rw [crawlCostList_cons_cons, crawlCostList_cons_cons, crawlCostList_singleton, add_zero,
      hdist_X_top, hdist_top_Z]
    norm_num
  have hW_coe : (W : Set fig1Tree.Point) = fig1Tree.edgeMap 2 '' Set.Icc 1 4 :=
    fig1_coe_segment_edge_two (by norm_num) (by norm_num) le_rfl
  have hW_len : W.len = 3 := by
    dsimp only [W]
    rw [Subtree.len_segment,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2 ⟨by norm_num, by rw [hlen2]; norm_num⟩
        ⟨by norm_num, by rw [hlen2]⟩]
    norm_num
  have hne : ((fig1Subtree : Set fig1Tree.Point) ∩ W).Nonempty := by
    refine ⟨fig1Tree.edgeMap 2 2, ?_, ?_⟩
    · exact (fig1_edgeMap_two_mem_fig1Subtree_iff ⟨by norm_num, by norm_num⟩).mpr le_rfl
    · rw [hW_coe]; exact ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hnot_XW : ¬ fig1Subtree ≤ W := by
    intro hle
    have h0_mem : fig1Tree.edgeMap 2 0 ∈ W :=
      hle ((fig1_edgeMap_two_mem_fig1Subtree_iff ⟨le_rfl, by norm_num⟩).mpr (by norm_num))
    change fig1Tree.edgeMap 2 0 ∈ (W : Set fig1Tree.Point) at h0_mem
    rw [hW_coe] at h0_mem
    obtain ⟨t, ht, ht_eq⟩ := h0_mem
    linarith [hinj2 ⟨by linarith [ht.1], ht.2⟩ ⟨le_rfl, by norm_num⟩ ht_eq, ht.1]
  have hnot_WX : ¬ W ≤ fig1Subtree := by
    intro hle
    have h3_mem : fig1Tree.edgeMap 2 3 ∈ fig1Subtree := by
      refine hle ?_
      change fig1Tree.edgeMap 2 3 ∈ (W : Set fig1Tree.Point)
      rw [hW_coe]; exact ⟨3, ⟨by norm_num, by norm_num⟩, rfl⟩
    have := (fig1_edgeMap_two_mem_fig1Subtree_iff ⟨by norm_num, by norm_num⟩).mp h3_mem
    norm_num at this
  have hinter_eq : fig1Subtree.inter W hne =
      Subtree.segment (fig1Tree.edgeMap 2 1) (fig1Tree.edgeMap 2 2) := by
    refine Subtree.coe_inj.mp ?_
    rw [Subtree.coe_inter, hW_coe,
      fig1_coe_segment_edge_two (by norm_num) (by norm_num) (by norm_num)]
    ext z; constructor
    · rintro ⟨hzX, t, ht, rfl⟩
      have ht2 := (fig1_edgeMap_two_mem_fig1Subtree_iff ⟨by linarith [ht.1], ht.2⟩).mp hzX
      exact ⟨t, ⟨ht.1, ht2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(fig1_edgeMap_two_mem_fig1Subtree_iff ⟨by linarith [ht.1], by linarith [ht.2]⟩).mpr
        ht.2, t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩
  have hinter_len : (fig1Subtree.inter W hne).len = 1 := by
    rw [hinter_eq, Subtree.len_segment,
      fig1Tree.dist_edgeMap_eq_abs_sub_of_isRealTree 2 ⟨by norm_num, by rw [hlen2]; norm_num⟩
        ⟨by norm_num, by rw [hlen2]; norm_num⟩]
    norm_num
  have hsd_XW : fig1Tree.lengthMeasure.real ((fig1Subtree : Set fig1Tree.Point) ∆ W) = 8 := by
    have hXm := fig1Subtree.measurableSet_carrier
    have hWm := W.measurableSet_carrier
    have hmX : fig1Subtree.len =
        fig1Tree.lengthMeasure.real ((fig1Subtree : Set fig1Tree.Point) \ W) +
          (fig1Subtree.inter W hne).len := by
      rw [Subtree.len_def, Subtree.len_def, Subtree.coe_inter]
      conv_lhs => rw [← Set.sdiff_union_inter (fig1Subtree : Set fig1Tree.Point) W]
      exact lengthMeasure_real_disjoint_union _ _ (hXm.inter hWm)
        (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2)
    have hmW : W.len =
        fig1Tree.lengthMeasure.real ((W : Set fig1Tree.Point) \ fig1Subtree) +
          (fig1Subtree.inter W hne).len := by
      rw [Subtree.len_def, Subtree.len_def, Subtree.coe_inter, Set.inter_comm]
      conv_lhs => rw [← Set.sdiff_union_inter (W : Set fig1Tree.Point) fig1Subtree]
      exact lengthMeasure_real_disjoint_union _ _ (hWm.inter hXm)
        (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2)
    have hsd_split : fig1Tree.lengthMeasure.real ((fig1Subtree : Set fig1Tree.Point) ∆ W) =
        fig1Tree.lengthMeasure.real ((fig1Subtree : Set fig1Tree.Point) \ W) +
          fig1Tree.lengthMeasure.real ((W : Set fig1Tree.Point) \ fig1Subtree) := by
      change fig1Tree.lengthMeasure.real
        (((fig1Subtree : Set fig1Tree.Point) \ W) ∪ ((W : Set fig1Tree.Point) \ fig1Subtree)) = _
      exact lengthMeasure_real_disjoint_union _ _ (hWm.diff hXm) disjoint_sdiff_sdiff
    linarith [fig1Subtree_len, hW_len, hinter_len]
  have hdist_XW : dist fig1Subtree W = 4 := by
    rw [Subtree.dist_eq_crawlingDist,
      crawlingDist_eq_of_not_disjoint (Set.not_disjoint_iff_nonempty_inter.mpr hne), hsd_XW]
    norm_num
  have hsup_XW : (fig1Subtree ⊔ W).len = 9 := by
    have hd := dist_eq_sup_len_sub_half_add fig1Subtree W
    rw [hdist_XW, fig1Subtree_len, hW_len] at hd
    linarith
  refine ⟨hne, γDetour, hsup_XZ, ?_, ?_, hDetour_cost, ?_, hnot_XW, hnot_WX, hinter_len, hsup_XW,
    hdist_XW, ?_, ?_, ?_⟩
  · rw [cost_inflateDeflateCrawl, hdist_XZ]
  · rw [sInf_range_crawl_cost_eq, hdist_XZ]
  · rw [hdist_XZ, hDetour_cost]; norm_num
  · rw [cost_inflateDeflateCrawl, hdist_XW]
  · rw [cost_deflateInflateCrawl, hdist_XW]
  · rw [sInf_range_crawl_cost_eq, hdist_XW]

end Fig1Witness

end Papers.arxiv_2610_24448
