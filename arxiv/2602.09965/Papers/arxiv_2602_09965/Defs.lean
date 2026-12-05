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

public import PaperLib.Combinatorics.Domination.PerfectCode
public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Efficient Dominating $\ell$-Sets and Efficient Total Colorings

Formalizes the foundational definitions, structural properties, and benchmark examples from the
introduction and efficient-coloring sections of Italo J. Dejter, *"List and total colorings of
multiset permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`).

## Main declarations

- **Girth-4 triangle-freeness**: `three_lt_egirth_iff_forall_adj`, `isBipartite_three_lt_egirth`.
- **$D^\ell$-sets and $E^\ell$-sets (perfect${}^\ell$ codes)**: `domEllSet`, `domEllSet_def`,
  `mem_domEllSet_iff`, `iso_image_domEllSet`, `IsEllPerfectCode`, `isEllPerfectCode_def`,
  `isEllPerfectCode_iff`, `IsEllPerfectCode.finite`, `IsEllPerfectCode.three_lt_egirth`,
  `IsEllPerfectCode.ncard_domEllSet_eq`, `IsEllPerfectCode.unique_common_neighbor`,
  `IsEllPerfectCode.eq_of_forall_adj_domEllSet`, `IsEllPerfectCode.isIndepSet_domEllSet`,
  `IsEllPerfectCode.biUnion_domEllSet_eq`, `iso_isEllPerfectCode_image_iff`,
  `iso_isEllPerfectCode_preimage_iff`, `isEllPerfectCode_one_iff_isPerfectCode_of_isIndepSet`,
  `IsEllPerfectCode.isPerfectCode_of_isIndepSet`.
- **Non-vacuity and sharpness for $E^\ell$-sets**: `completeBipartiteTwoThree`,
  `completeBipartiteTwoThree_def`, `completeBipartiteTwoThree_adj`,
  `three_lt_egirth_completeBipartiteTwoThree`,
  `isIndepSet_range_inl_completeBipartiteTwoThree`,
  `ncard_domEllSet_completeBipartiteTwoThree`,
  `not_isEllPerfectCode_completeBipartiteTwoThree`,
  `three_lt_egirth_cycleGraph_six`, `isEllPerfectCode_cycleGraph_six_two`,
  `isEllPerfectCode_cycleGraph_six_one`.
- **Efficient total colorings and distance-3 color classes**: `totalColoringOfVertexAndEdge`,
  `totalColoringOfVertexAndEdge_def`, `totalColoringOfVertexAndEdge_inl`,
  `totalColoringOfVertexAndEdge_inr`, `IsEfficientTotalColoring`, `isEfficientTotalColoring_def`,
  `isEfficientTotalColoring_iff`, `IsEfficientTotalColoring.card_eq_degree_add_one`,
  `IsEfficientTotalColoring.isRegularOfDegree`, `IsEfficientTotalColoring.isPerfectCode_preimage`,
  `IsEfficientTotalColoring.ne_of_common_adj`, `IsEfficientTotalColoring.three_le_edist_of_eq`,
  `cycleGraphSixEfficientTotalColoring`,
  `isEfficientTotalColoring_cycleGraphSixEfficientTotalColoring`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Introduction (`\label{s1}`, lines 78–100): `domEllSet`, `IsEllPerfectCode`, the `ℓ = 1`
  equivalence with `SimpleGraph.IsPerfectCode`, the negative `K_{2,3}` example
  (`completeBipartiteTwoThree`), and total/efficient colorings.
- Efficient colorings (`\label{s1}`, `\label{prelim}`, lines 97–99, 302–306):
  `IsEfficientTotalColoring`, partitioning vertices into perfect codes at distance at least `3`,
  and `cycleGraph 6` witnesses.

-/

@[expose] public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. Girth-4 Triangle-Freeness -/

section Girth

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph has extended girth strictly greater than `3` if and only if it is
triangle-free. -/
theorem three_lt_egirth_iff_forall_adj :
    (3 : ℕ∞) < G.egirth ↔ ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
  have hlt_iff : (3 : ℕ∞) < G.egirth ↔ (4 : ℕ∞) ≤ G.egirth := by
    cases h : G.egirth with
    | top => decide
    | coe n => exact_mod_cast (by omega : 3 < n ↔ 4 ≤ n)
  rw [hlt_iff, le_egirth]
  constructor
  · intro h a b c hab hbc hca
    let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
    have hw : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [w, Walk.isPath_def, hab.ne', hbc.ne, hca.ne], by simp [w]⟩
    have h4 : (4 : ℕ∞) ≤ (3 : ℕ) := h a w hw
    exact absurd (Nat.cast_le.mp h4) (by decide)
  · intro htri a w hw
    have hlen : 3 ≤ w.length := hw.three_le_length
    cases w with
    | nil => simp at hlen
    | @cons _ b _ hab w₁ =>
      cases w₁ with
      | nil => exact False.elim (G.loopless.irrefl a hab)
      | @cons _ c _ hbc w₂ =>
        cases w₂ with
        | nil => simp at hlen
        | @cons _ d _ hcd w₃ =>
          cases w₃ with
          | nil => exact False.elim (htri a b c hab hbc hcd)
          | cons _ _ =>
            simp only [Walk.length_cons]
            norm_cast
            omega

/-- Every bipartite simple graph has extended girth strictly greater than `3`. -/
theorem isBipartite_three_lt_egirth (h : G.IsBipartite) : (3 : ℕ∞) < G.egirth := by
  rw [three_lt_egirth_iff_forall_adj]
  obtain ⟨col⟩ := h
  intro a b c hab hbc hca
  have h1 : col a ≠ col b := col.valid hab
  have h2 : col b ≠ col c := col.valid hbc
  have h3 : col c ≠ col a := col.valid hca
  omega

end Girth

/-! ### 2. $D^\ell$-Sets and $E^\ell$-Sets -/

section EllPerfectCode

variable {V W : Type*}

/-- The $D^\ell$-set $S(v) = S \cap N(v)$ of a vertex `v` with respect to a vertex subset `S`. -/
def domEllSet (G : SimpleGraph V) (S : Set V) (v : V) : Set V :=
  {u ∈ S | G.Adj v u}

/-- Definitional unfolding of `domEllSet`. -/
theorem domEllSet_def (G : SimpleGraph V) (S : Set V) (v : V) :
    domEllSet G S v = {u ∈ S | G.Adj v u} := rfl

@[simp, grind =]
theorem mem_domEllSet_iff {G : SimpleGraph V} {S : Set V} {v u : V} :
    u ∈ domEllSet G S v ↔ u ∈ S ∧ G.Adj v u := Iff.rfl

/-- Graph isomorphisms preserve $D^\ell$-sets under direct image. -/
theorem iso_image_domEllSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (v : V) : e '' domEllSet G S v = domEllSet H (e '' S) (e v) := by
  ext w
  simp only [Set.mem_image, mem_domEllSet_iff]
  constructor
  · rintro ⟨u, ⟨hu, hadj⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, e.map_adj_iff.mpr hadj⟩
  · rintro ⟨⟨u, hu, rfl⟩, hadj⟩
    exact ⟨u, ⟨hu, e.map_adj_iff.mp hadj⟩, rfl⟩

/-- A subset `S ⊆ V` is an **efficient dominating $\ell$-set** ($E^\ell$-set, or **perfect
$\ell$-code**) of a simple graph `G` if `V` is finite, `3 < G.egirth`, every vertex `v ∉ S` has
exactly `ℓ` neighbors in `S` (its $D^\ell$-set `domEllSet G S v`), and when `1 < ℓ`, `v` is the
sole common neighbor of `domEllSet G S v`. -/
def IsEllPerfectCode (G : SimpleGraph V) (ℓ : ℕ) (S : Set V) : Prop :=
  Finite V ∧ (3 : ℕ∞) < G.egirth ∧
    ∀ v ∉ S, (domEllSet G S v).ncard = ℓ ∧
      (1 < ℓ → {w : V | ∀ u ∈ domEllSet G S v, G.Adj u w} = {v})

/-- Definitional unfolding of `IsEllPerfectCode`. -/
theorem isEllPerfectCode_def (G : SimpleGraph V) (ℓ : ℕ) (S : Set V) :
    IsEllPerfectCode G ℓ S =
      (Finite V ∧ (3 : ℕ∞) < G.egirth ∧
        ∀ v ∉ S, (domEllSet G S v).ncard = ℓ ∧
          (1 < ℓ → {w : V | ∀ u ∈ domEllSet G S v, G.Adj u w} = {v})) := rfl

@[simp, grind =]
theorem isEllPerfectCode_iff {G : SimpleGraph V} {ℓ : ℕ} {S : Set V} :
    IsEllPerfectCode G ℓ S ↔
      Finite V ∧ (3 : ℕ∞) < G.egirth ∧
        ∀ v ∉ S, (domEllSet G S v).ncard = ℓ ∧
          (1 < ℓ → {w : V | ∀ u ∈ domEllSet G S v, G.Adj u w} = {v}) := Iff.rfl

/-- Every graph admitting an $E^\ell$-set has a finite vertex type. -/
theorem IsEllPerfectCode.finite {G : SimpleGraph V} {ℓ : ℕ} {S : Set V}
    (h : IsEllPerfectCode G ℓ S) : Finite V := h.1

/-- Every graph admitting an $E^\ell$-set has extended girth greater than `3`. -/
theorem IsEllPerfectCode.three_lt_egirth {G : SimpleGraph V} {ℓ : ℕ} {S : Set V}
    (h : IsEllPerfectCode G ℓ S) : (3 : ℕ∞) < G.egirth := h.2.1

/-- For every `v ∉ S`, the $D^\ell$-set `domEllSet G S v` has cardinality `ℓ`. -/
theorem IsEllPerfectCode.ncard_domEllSet_eq {G : SimpleGraph V} {ℓ : ℕ} {S : Set V}
    (h : IsEllPerfectCode G ℓ S) {v : V} (hv : v ∉ S) :
    (domEllSet G S v).ncard = ℓ := (h.2.2 v hv).1

/-- When `1 < ℓ`, every vertex `v ∉ S` is the unique common neighbor of its $D^\ell$-set
`domEllSet G S v`. -/
theorem IsEllPerfectCode.unique_common_neighbor {G : SimpleGraph V} {ℓ : ℕ} {S : Set V}
    (h : IsEllPerfectCode G ℓ S) (hℓ : 1 < ℓ) {v : V} (hv : v ∉ S) :
    {w : V | ∀ u ∈ domEllSet G S v, G.Adj u w} = {v} :=
  (h.2.2 v hv).2 hℓ

/-- Pointwise form of `IsEllPerfectCode.unique_common_neighbor`: when `1 < ℓ`, any common neighbor
of `domEllSet G S v` (`v ∉ S`) equals `v`. -/
theorem IsEllPerfectCode.eq_of_forall_adj_domEllSet {G : SimpleGraph V} {ℓ : ℕ} {S : Set V}
    (h : IsEllPerfectCode G ℓ S) (hℓ : 1 < ℓ) {v w : V} (hv : v ∉ S)
    (hw : ∀ u ∈ domEllSet G S v, G.Adj u w) : w = v := by
  have hmem : w ∈ {w : V | ∀ u ∈ domEllSet G S v, G.Adj u w} := hw
  rw [h.unique_common_neighbor hℓ hv] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-- Because `3 < G.egirth` rules out triangles, every $D^\ell$-set `domEllSet G S v` of an
$E^\ell$-set `S` is an independent set of `G`. -/
theorem IsEllPerfectCode.isIndepSet_domEllSet {G : SimpleGraph V} {ℓ : ℕ} {S : Set V}
    (h : IsEllPerfectCode G ℓ S) (v : V) : G.IsIndepSet (domEllSet G S v) := by
  have htri := three_lt_egirth_iff_forall_adj.mp h.three_lt_egirth
  intro u₁ hu₁ u₂ hu₂ _ hadj
  rw [mem_domEllSet_iff] at hu₁ hu₂
  exact htri v u₁ u₂ hu₁.2 hadj hu₂.2.symm

/-- Whenever every vertex of `S` has a neighbor outside `S`, `S` equals the union of the
$D^\ell$-sets `domEllSet G S v` over `v ∉ S`. -/
theorem IsEllPerfectCode.biUnion_domEllSet_eq {G : SimpleGraph V} {S : Set V}
    (hcov : ∀ u ∈ S, ∃ v ∉ S, G.Adj u v) :
    (⋃ v ∈ Sᶜ, domEllSet G S v) = S := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_compl_iff, mem_domEllSet_iff]
  refine ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦ ?_⟩
  obtain ⟨v, hv, hadj⟩ := hcov u hu
  exact ⟨v, hv, hu, hadj.symm⟩

/-- Graph isomorphisms preserve and reflect $E^\ell$-sets under direct image. -/
theorem iso_isEllPerfectCode_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {ℓ : ℕ} {S : Set V} : IsEllPerfectCode H ℓ (e '' S) ↔ IsEllPerfectCode G ℓ S := by
  simp only [isEllPerfectCode_iff]
  have hfin : Finite W ↔ Finite V := e.toEquiv.symm.finite_iff
  have heg : H.egirth = G.egirth := e.egirth_eq.symm
  rw [hfin, heg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hev : e v ∉ e '' S := fun ⟨u, hu, heq⟩ ↦ hv (e.injective heq ▸ hu)
    obtain ⟨hcard, huniq⟩ := h (e v) hev
    refine ⟨?_, fun hℓ ↦ ?_⟩
    · rwa [← iso_image_domEllSet e S v, Set.ncard_image_of_injective _ e.injective] at hcard
    · ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hx
        have hmem : e x ∈ {y : W | ∀ u ∈ domEllSet H (e '' S) (e v), H.Adj u y} := by
          intro u hu
          rw [← iso_image_domEllSet e S v] at hu
          obtain ⟨u', hu', rfl⟩ := hu
          exact e.map_adj_iff.mpr (hx u' hu')
        rw [huniq hℓ] at hmem
        exact e.injective (Set.mem_singleton_iff.mp hmem)
      · rintro rfl u hu
        rw [mem_domEllSet_iff] at hu
        exact hu.2.symm
  · have hsv : e.symm w ∉ S := fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩
    obtain ⟨hcard, huniq⟩ := h (e.symm w) hsv
    refine ⟨?_, fun hℓ ↦ ?_⟩
    · have himg : domEllSet H (e '' S) w = e '' domEllSet G S (e.symm w) := by
        simpa [e.apply_symm_apply] using (iso_image_domEllSet e S (e.symm w)).symm
      rwa [himg, Set.ncard_image_of_injective _ e.injective]
    · ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hy
        have hmem : e.symm y ∈
            {x : V | ∀ u ∈ domEllSet G S (e.symm w), G.Adj u x} := by
          intro u hu
          have hue : e u ∈ domEllSet H (e '' S) w := by
            rw [← e.apply_symm_apply w, ← iso_image_domEllSet e S (e.symm w)]
            exact ⟨u, hu, rfl⟩
          simpa using e.symm.map_adj_iff.mpr (hy (e u) hue)
        rw [huniq hℓ] at hmem
        exact e.symm.injective (Set.mem_singleton_iff.mp hmem)
      · rintro rfl u hu
        rw [mem_domEllSet_iff] at hu
        exact hu.2.symm

/-- Graph isomorphisms preserve and reflect $E^\ell$-sets under preimage. -/
theorem iso_isEllPerfectCode_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {ℓ : ℕ} {T : Set W} : IsEllPerfectCode G ℓ (e ⁻¹' T) ↔ IsEllPerfectCode H ℓ T := by
  have hpre : e ⁻¹' T = e.symm '' T := Set.ext fun v ↦
    ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  rw [hpre, iso_isEllPerfectCode_image_iff e.symm]

/-- On a finite graph with extended girth greater than `3`, an independent set `S` is a
`1`-efficient dominating set if and only if `S` is a `SimpleGraph.IsPerfectCode`. -/
theorem isEllPerfectCode_one_iff_isPerfectCode_of_isIndepSet [Finite V] {G : SimpleGraph V}
    (hg : (3 : ℕ∞) < G.egirth) {S : Set V} (hS : G.IsIndepSet S) :
    IsEllPerfectCode G 1 S ↔ G.IsPerfectCode S := by
  rw [isEllPerfectCode_iff, isPerfectCode_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ⟨hS, fun v hv ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨inferInstance, hg, fun v hv ↦ ?_⟩⟩
  · obtain ⟨c, hsingleton⟩ := Set.ncard_eq_one.mp (h v hv).1
    refine ⟨c, ?_, fun c' hc' ↦ ?_⟩
    · have hmem : c ∈ domEllSet G S v := hsingleton ▸ Set.mem_singleton c
      exact mem_domEllSet_iff.mp hmem
    · have hmem : c' ∈ domEllSet G S v := mem_domEllSet_iff.mpr hc'
      rw [hsingleton] at hmem
      exact Set.mem_singleton_iff.mp hmem
  · refine ⟨?_, fun hlt ↦ absurd hlt (by decide)⟩
    obtain ⟨c, hc, hcuniq⟩ := h v hv
    have hsingleton : domEllSet G S v = {c} := by
      ext u
      rw [mem_domEllSet_iff, Set.mem_singleton_iff]
      exact ⟨fun hu ↦ hcuniq u hu, fun hu ↦ hu ▸ hc⟩
    rw [hsingleton, Set.ncard_singleton]

/-- Every independent $E^1$-set is a `SimpleGraph.IsPerfectCode`. -/
theorem IsEllPerfectCode.isPerfectCode_of_isIndepSet {G : SimpleGraph V} {S : Set V}
    (h : IsEllPerfectCode G 1 S) (hS : G.IsIndepSet S) : G.IsPerfectCode S := by
  have _ : Finite V := h.finite
  exact (isEllPerfectCode_one_iff_isPerfectCode_of_isIndepSet h.three_lt_egirth hS).mp h

end EllPerfectCode

/-! ### 3. Non-Vacuity and Sharpness Witnesses for $E^\ell$-Sets -/

section EllWitnesses

/-- The complete bipartite graph $K_{2, 3}$ on `Fin 2 ⊕ Fin 3`. -/
def completeBipartiteTwoThree : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  completeBipartiteGraph (Fin 2) (Fin 3)

/-- Definitional unfolding of `completeBipartiteTwoThree`. -/
theorem completeBipartiteTwoThree_def :
    completeBipartiteTwoThree = completeBipartiteGraph (Fin 2) (Fin 3) := rfl

@[simp, grind =]
theorem completeBipartiteTwoThree_adj {u v : Fin 2 ⊕ Fin 3} :
    completeBipartiteTwoThree.Adj u v ↔ u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft :=
  Iff.rfl

/-- $K_{2, 3}$ is bipartite and therefore has extended girth strictly greater than `3`. -/
theorem three_lt_egirth_completeBipartiteTwoThree :
    (3 : ℕ∞) < completeBipartiteTwoThree.egirth :=
  isBipartite_three_lt_egirth (IsBipartite.completeBipartiteGraph (Fin 2) (Fin 3))

/-- The `Fin 2` part `Set.range Sum.inl` is an independent set in $K_{2, 3}$. -/
theorem isIndepSet_range_inl_completeBipartiteTwoThree :
    completeBipartiteTwoThree.IsIndepSet (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ hadj
  simp at hadj

/-- Every vertex `y` in the `Fin 3` part of $K_{2, 3}$ has exactly `2` neighbors in the `Fin 2`
part. -/
theorem ncard_domEllSet_completeBipartiteTwoThree :
    ∀ y ∈ Set.range (Sum.inr : Fin 3 → Fin 2 ⊕ Fin 3),
      (domEllSet completeBipartiteTwoThree (Set.range Sum.inl) y).ncard = 2 := by
  rintro y ⟨j, rfl⟩
  have hdom :
      domEllSet completeBipartiteTwoThree (Set.range Sum.inl) (Sum.inr j) =
        {Sum.inl 0, Sum.inl 1} := by
    ext x
    simp only [mem_domEllSet_iff, Set.mem_range, completeBipartiteTwoThree_adj, Sum.isLeft_inr,
      Sum.isRight_inr, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases x with
    | inl i =>
      fin_cases i <;> simp
    | inr k => simp
  rw [hdom, Set.ncard_pair (by decide)]

/-- Sharpness counterexample for `IsEllPerfectCode` (`ℓ = 2`): in $K_{2, 3}$, `Set.range Sum.inl`
is an independent set whose vertices dominate every vertex of `Set.range Sum.inr` with multiplicity
`2`, yet it fails the unique-common-neighbor condition because all three vertices of
`Set.range Sum.inr` share the same two neighbors. -/
theorem not_isEllPerfectCode_completeBipartiteTwoThree :
    ¬ IsEllPerfectCode completeBipartiteTwoThree 2
        (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3)) := by
  intro h
  have hv0 : (Sum.inr 0 : Fin 2 ⊕ Fin 3) ∉ Set.range Sum.inl := by simp
  have hcommon :
      ∀ u ∈ domEllSet completeBipartiteTwoThree (Set.range Sum.inl) (Sum.inr 0),
        completeBipartiteTwoThree.Adj u (Sum.inr 1) := by
    intro u hu
    rw [mem_domEllSet_iff] at hu
    rcases hu.1 with ⟨i, rfl⟩
    simp
  have heq := h.eq_of_forall_adj_domEllSet (by decide) hv0 hcommon
  exact absurd heq (by decide)

/-- The `6`-cycle `cycleGraph 6` has extended girth strictly greater than `3`. -/
theorem three_lt_egirth_cycleGraph_six : (3 : ℕ∞) < (cycleGraph 6).egirth :=
  three_lt_egirth_iff_forall_adj.mpr (by decide)

/-- Non-vacuity witness for `IsEllPerfectCode` at `ℓ = 2`: `{0, 2, 4}` is a `2`-efficient
dominating set of `cycleGraph 6`. -/
theorem isEllPerfectCode_cycleGraph_six_two :
    IsEllPerfectCode (cycleGraph 6) 2 ({0, 2, 4} : Set (Fin 6)) := by
  let sFin : Finset (Fin 6) := {0, 2, 4}
  have hsEq : ({0, 2, 4} : Set (Fin 6)) = (sFin : Set (Fin 6)) := by simp [sFin]
  have hcardDec :
      ∀ v : Fin 6, v ∉ sFin → (sFin.filter fun u ↦ (cycleGraph 6).Adj v u).card = 2 := by
    decide
  have huniqDec :
      ∀ v w : Fin 6, v ∉ sFin →
        ((∀ u ∈ sFin, (cycleGraph 6).Adj v u → (cycleGraph 6).Adj u w) ↔ w = v) := by
    decide
  rw [hsEq, isEllPerfectCode_iff]
  refine ⟨inferInstance, three_lt_egirth_cycleGraph_six, fun v hv ↦ ⟨?_, fun _ ↦ ?_⟩⟩
  · have hdom :
        domEllSet (cycleGraph 6) (sFin : Set (Fin 6)) v =
          ((sFin.filter fun u ↦ (cycleGraph 6).Adj v u) : Set (Fin 6)) := by
      ext u
      simp [mem_domEllSet_iff]
    rw [hdom, Set.ncard_coe_finset]
    exact hcardDec v (by simpa using hv)
  · ext w
    simp only [Set.mem_ofPred_eq, mem_domEllSet_iff, Finset.mem_coe, Set.mem_singleton_iff,
      and_imp]
    exact huniqDec v w (by simpa using hv)

/-- Non-vacuity witness for `IsEllPerfectCode` at `ℓ = 1`: `{0, 3}` is a `1`-efficient
dominating set of `cycleGraph 6`. -/
theorem isEllPerfectCode_cycleGraph_six_one :
    IsEllPerfectCode (cycleGraph 6) 1 ({0, 3} : Set (Fin 6)) :=
  (isEllPerfectCode_one_iff_isPerfectCode_of_isIndepSet three_lt_egirth_cycleGraph_six
    isPerfectCode_cycleGraph_six_pair.isIndepSet).mpr isPerfectCode_cycleGraph_six_pair

end EllWitnesses

/-! ### 4. Efficient Total Colorings and Distance-3 Color Classes -/

section EfficientTotalColoring

variable {V α : Type*}

/-- Combine a proper vertex coloring `cV : G.Coloring α` and a proper edge coloring
`cE : G.EdgeLabeling α` on the same color palette `α` into a total coloring
`G.totalGraph.Coloring α`, provided every vertex receives a color distinct from all incident edges.
-/
def totalColoringOfVertexAndEdge (G : SimpleGraph V) (cV : G.Coloring α)
    (cE : G.EdgeLabeling α) (hcE : G.IsProperEdgeColoring cE)
    (hVE : ∀ v (e : G.edgeSet), v ∈ (e : Sym2 V) → cV v ≠ cE e) :
    G.totalGraph.Coloring α :=
  Coloring.mk
    (fun
      | Sum.inl v => cV v
      | Sum.inr e => cE e)
    (by
      rintro (u | e₁) (v | e₂) hadj
      · rw [totalGraph_adj_inl_inl] at hadj
        exact cV.valid hadj
      · rw [totalGraph_adj_inl_inr] at hadj
        exact hVE u e₂ hadj
      · rw [totalGraph_adj_inr_inl] at hadj
        exact (hVE v e₁ hadj).symm
      · rw [totalGraph_adj_inr_inr_iff_lineGraph] at hadj
        exact (isProperEdgeColoring_iff.mp hcE) hadj)

/-- Definitional expansion of `totalColoringOfVertexAndEdge`. -/
theorem totalColoringOfVertexAndEdge_def {G : SimpleGraph V} (cV : G.Coloring α)
    (cE : G.EdgeLabeling α) (hcE : G.IsProperEdgeColoring cE)
    (hVE : ∀ v (e : G.edgeSet), v ∈ (e : Sym2 V) → cV v ≠ cE e) (x : V ⊕ G.edgeSet) :
    totalColoringOfVertexAndEdge G cV cE hcE hVE x =
      match x with
      | Sum.inl v => cV v
      | Sum.inr e => cE e := rfl

@[simp, grind =]
theorem totalColoringOfVertexAndEdge_inl {G : SimpleGraph V} (cV : G.Coloring α)
    (cE : G.EdgeLabeling α) (hcE : G.IsProperEdgeColoring cE)
    (hVE : ∀ v (e : G.edgeSet), v ∈ (e : Sym2 V) → cV v ≠ cE e) (v : V) :
    totalColoringOfVertexAndEdge G cV cE hcE hVE (Sum.inl v) = cV v := rfl

@[simp, grind =]
theorem totalColoringOfVertexAndEdge_inr {G : SimpleGraph V} (cV : G.Coloring α)
    (cE : G.EdgeLabeling α) (hcE : G.IsProperEdgeColoring cE)
    (hVE : ∀ v (e : G.edgeSet), v ∈ (e : Sym2 V) → cV v ≠ cE e) (e : G.edgeSet) :
    totalColoringOfVertexAndEdge G cV cE hcE hVE (Sum.inr e) = cE e := rfl

/-- A total coloring `c : G.totalGraph.Coloring α` is **efficient** if for every vertex `v`, the
vertex-color map `w ↦ c (Sum.inl w)` maps the closed neighborhood `G.closedNeighborSet v`
bijectively onto `Set.univ` (so every vertex and its neighbors exhaust all colors of `α`). -/
def IsEfficientTotalColoring (G : SimpleGraph V) (c : G.totalGraph.Coloring α) : Prop :=
  ∀ v : V, Set.BijOn (fun w ↦ c (Sum.inl w)) (G.closedNeighborSet v) Set.univ

/-- Definitional unfolding of `IsEfficientTotalColoring`. -/
theorem isEfficientTotalColoring_def (G : SimpleGraph V) (c : G.totalGraph.Coloring α) :
    IsEfficientTotalColoring G c =
      ∀ v : V, Set.BijOn (fun w ↦ c (Sum.inl w)) (G.closedNeighborSet v) Set.univ := rfl

@[simp, grind =]
theorem isEfficientTotalColoring_iff {G : SimpleGraph V} {c : G.totalGraph.Coloring α} :
    IsEfficientTotalColoring G c ↔
      ∀ v : V, Set.BijOn (fun w ↦ c (Sum.inl w)) (G.closedNeighborSet v) Set.univ := Iff.rfl

/-- An efficient total coloring on a finite palette `α` forces `Fintype.card α = G.degree v + 1`
at every locally finite vertex `v`. -/
theorem IsEfficientTotalColoring.card_eq_degree_add_one [Fintype α] {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsEfficientTotalColoring G c) (v : V)
    [Fintype (G.neighborSet v)] : Fintype.card α = G.degree v + 1 := by
  have hequiv : G.closedNeighborSet v ≃ (Set.univ : Set α) := (hc v).equiv _
  have hcard : Nat.card (G.closedNeighborSet v) = Fintype.card α := by
    rw [Nat.card_congr hequiv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hfin : (G.neighborSet v).Finite := Set.toFinite _
  rw [closedNeighborSet_def, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem G.notMem_neighborSet_self hfin, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hcard
  exact hcard.symm

/-- Every graph admitting an efficient total coloring on a finite palette `α` is regular of degree
`Fintype.card α - 1`. -/
theorem IsEfficientTotalColoring.isRegularOfDegree [Fintype α] {G : SimpleGraph V}
    [G.LocallyFinite] {c : G.totalGraph.Coloring α} (hc : IsEfficientTotalColoring G c) :
    G.IsRegularOfDegree (Fintype.card α - 1) := by
  intro v
  have h := hc.card_eq_degree_add_one v
  omega

/-- Every vertex color class `{v : V | c (Sum.inl v) = a}` of an efficient total coloring is a
perfect code of `G`. -/
theorem IsEfficientTotalColoring.isPerfectCode_preimage {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsEfficientTotalColoring G c) (a : α) :
    G.IsPerfectCode {v : V | c (Sum.inl v) = a} := by
  rw [isPerfectCode_iff_existsUnique_closedNeighborSet]
  intro v
  obtain ⟨u, hu_mem, hu_col⟩ := (hc v).surjOn (Set.mem_univ a)
  refine ⟨u, ⟨hu_col, ?_⟩, fun u' ⟨hu'_col, hvu'⟩ ↦ ?_⟩
  · rcases (G.mem_closedNeighborSet v u).mp hu_mem with rfl | hadj
    · exact G.self_mem_closedNeighborSet _
    · exact (G.mem_closedNeighborSet u v).mpr (Or.inr hadj.symm)
  · refine (hc v).injOn ?_ hu_mem (hu'_col.trans hu_col.symm)
    rcases (G.mem_closedNeighborSet u' v).mp hvu' with rfl | hadj
    · exact G.self_mem_closedNeighborSet _
    · exact (G.mem_closedNeighborSet v u').mpr (Or.inr hadj.symm)

/-- In an efficient total coloring, any two distinct vertices with a common neighbor receive
distinct vertex colors. -/
theorem IsEfficientTotalColoring.ne_of_common_adj {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsEfficientTotalColoring G c) {u v w : V}
    (hne : u ≠ v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    c (Sum.inl u) ≠ c (Sum.inl v) := by
  intro heq
  have hu_mem : u ∈ G.closedNeighborSet w := (G.mem_closedNeighborSet w u).mpr (Or.inr huw.symm)
  have hv_mem : v ∈ G.closedNeighborSet w := (G.mem_closedNeighborSet w v).mpr (Or.inr hvw.symm)
  exact hne ((hc w).injOn hu_mem hv_mem heq)

/-- Distinct vertices receiving the same color under an efficient total coloring lie at graph
distance at least `3`. -/
theorem IsEfficientTotalColoring.three_le_edist_of_eq {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsEfficientTotalColoring G c) {u v : V}
    (hne : u ≠ v) (heq : c (Sum.inl u) = c (Sum.inl v)) : (3 : ℕ∞) ≤ G.edist u v := by
  have hnadj : ¬ G.Adj u v := fun hadj ↦
    c.valid (totalGraph_adj_inl_inl.mpr hadj) heq
  have hcn : G.commonNeighbors u v = ∅ := by
    ext w
    simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
    intro huw hvw
    exact hc.ne_of_common_adj hne huw hvw heq
  have h2 : (2 : ℕ∞) < G.edist u v := two_lt_edist_iff.mpr ⟨hne, hnadj, hcn⟩
  exact Order.add_one_le_of_lt h2

/-- Explicit `3`-color efficient total coloring of `cycleGraph 6`: vertex `v` gets `v % 3` and
edge `s(u, v)` gets `-(u % 3 + v % 3)`. -/
def cycleGraphSixEfficientTotalColoring : (cycleGraph 6).totalGraph.Coloring (Fin 3) :=
  let cV : (cycleGraph 6).Coloring (Fin 3) :=
    Coloring.mk (fun v ↦ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩) (by decide)
  let cE : (cycleGraph 6).EdgeLabeling (Fin 3) :=
    EdgeLabeling.mk (fun u v _ ↦ -(cV u + cV v)) (fun _ _ _ ↦ by rw [add_comm])
  have hcE : (cycleGraph 6).IsProperEdgeColoring cE := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    change cE.get v w₁ h₁ = cE.get v w₂ h₂ at hcol
    rw [EdgeLabeling.get_mk, EdgeLabeling.get_mk] at hcol
    revert v w₁ w₂ h₁ h₂ hcol
    decide
  have hVE : ∀ v (e : (cycleGraph 6).edgeSet), v ∈ (e : Sym2 (Fin 6)) → cV v ≠ cE e := by
    rintro v ⟨e, he⟩ hv
    induction e using Sym2.ind with | _ a b =>
    have he' : (cycleGraph 6).Adj a b := (mem_edgeSet (cycleGraph 6)).mp he
    change cV v ≠ cE.get a b he'
    rw [EdgeLabeling.get_mk]
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · revert v b he'; decide
    · revert a v he'; decide
  totalColoringOfVertexAndEdge (cycleGraph 6) cV cE hcE hVE

/-- `cycleGraphSixEfficientTotalColoring` is an efficient total coloring of `cycleGraph 6`. -/
theorem isEfficientTotalColoring_cycleGraphSixEfficientTotalColoring :
    IsEfficientTotalColoring (cycleGraph 6) cycleGraphSixEfficientTotalColoring := by
  intro v
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun a _ ↦ ?_⟩
  · simp only [cycleGraphSixEfficientTotalColoring, totalColoringOfVertexAndEdge_inl] at heq
    rw [mem_closedNeighborSet, cycleGraph_adj] at hw₁ hw₂
    revert v w₁ w₂ hw₁ hw₂ heq
    decide
  · simp only [Set.mem_image, mem_closedNeighborSet, cycleGraph_adj,
      cycleGraphSixEfficientTotalColoring, totalColoringOfVertexAndEdge_inl]
    revert v a
    decide

end EfficientTotalColoring

end Papers.arxiv_2602_09965
