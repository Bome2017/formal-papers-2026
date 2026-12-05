module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Pragya Verma, "Bounds on Linear
   Turán Number for Trees", arXiv:2601.17325 (arXiv:2601.17325v4),
   https://arxiv.org/abs/2601.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2601_17325.CrownConfig

/-!
# Crown Degree Criterion, Capped Edge Sums, and Degree Transfer (`arXiv:2601.17325v4`)

This module formalizes the crown embedding degree criterion, capped hyperedge degree sums, large
vertex isolation, and the degree transfer process from Section 5 of Rajat Adak and Pragya Verma,
*Bounds on Linear Turán Number for Trees* (`arXiv:2601.17325v4`), proved under standard Lean
axioms:

1. **Crown embedding degree criterion**: `exists_isEmbed_crownHypergraph_with_base_of_degrees` and
   `embeds_crownHypergraph_of_degrees` show that if an edge `e` of a linear `r`-uniform hypergraph
   (`3 ≤ r`) contains three distinct vertices `a, b, c` with `d(a) ≥ 2r`, `d(b) ≥ r + 1`, and
   `d(c) ≥ 2`, then `H` contains an embedded copy of $E_4^r$ with base `e`.
2. **Edge degree sums, large vertices, and capped weights**: `crownEdgeDegSum` (`s(e)`),
   `sum_crownEdgeDegSum_eq_sum_degree_sq`, `crownLargeVerts` (`L(H)`), `crownCappedEdgeSum`
   (`s^*(e)`), and `crownCappedTotal` (`T^*(H)`).
3. **Large-vertex isolation and capping difference**:
   `degree_lt_add_one_of_mem_crownLargeVerts`, `card_inter_crownLargeVerts_le_one`, and
   `sum_crownEdgeDegSum_sub_crownCappedEdgeSum_le`.
4. **Degree transfer sequence and quadratic variation lower bound**:
   `exists_degreeTransferSequence`, `crownTransferSqSum`, `crownTransferDelta`,
   `crownTransferIncIndices`, `crownTransferVertDelta`, `crownTransferSqSum_last_eq`,
   `crownTransferVertDelta_nonneg_of_mem_I`, `mem_I_of_large`, `crownLargeVerts_subset_I`,
   `crownTransferVertDelta_ge`, and `crownTransferVertDelta_ge_of_mem_crownLargeVerts`.

## Main declarations

- `Papers.arxiv_2601_17325.exists_isEmbed_crownHypergraph_with_base_of_degrees`,
  `Papers.arxiv_2601_17325.embeds_crownHypergraph_of_degrees`
- `Papers.arxiv_2601_17325.crownEdgeDegSum`,
  `Papers.arxiv_2601_17325.sum_crownEdgeDegSum_eq_sum_degree_sq`,
  `Papers.arxiv_2601_17325.crownLargeVerts`,
  `Papers.arxiv_2601_17325.crownCappedEdgeSum`,
  `Papers.arxiv_2601_17325.crownCappedTotal`
- `Papers.arxiv_2601_17325.degree_lt_add_one_of_mem_crownLargeVerts`,
  `Papers.arxiv_2601_17325.card_inter_crownLargeVerts_le_one`,
  `Papers.arxiv_2601_17325.sum_crownEdgeDegSum_sub_crownCappedEdgeSum_le`
- `Papers.arxiv_2601_17325.exists_degreeTransferSequence`,
  `Papers.arxiv_2601_17325.crownTransferSqSum`,
  `Papers.arxiv_2601_17325.crownTransferDelta`,
  `Papers.arxiv_2601_17325.crownTransferIncIndices`,
  `Papers.arxiv_2601_17325.crownTransferVertDelta`,
  `Papers.arxiv_2601_17325.crownTransferSqSum_last_eq`,
  `Papers.arxiv_2601_17325.crownTransferVertDelta_nonneg_of_mem_I`,
  `Papers.arxiv_2601_17325.mem_I_of_large`,
  `Papers.arxiv_2601_17325.crownLargeVerts_subset_I`,
  `Papers.arxiv_2601_17325.crownTransferVertDelta_ge`,
  `Papers.arxiv_2601_17325.crownTransferVertDelta_ge_of_mem_crownLargeVerts`

## Source correspondence

- `main.tex` (`arXiv:2601.17325v4`):
  - Section 5, Lemma `\label{crownlem}` (lines 420–432):
    `exists_isEmbed_crownHypergraph_with_base_of_degrees`, `embeds_crownHypergraph_of_degrees`.
  - Section 5 definitions (lines 439–460, 528–536, 565):
    `crownEdgeDegSum`, `sum_crownEdgeDegSum_eq_sum_degree_sq`, `crownLargeVerts`,
    `crownCappedEdgeSum`, `crownCappedTotal`, `crownTransferSqSum`, `crownTransferDelta`,
    `crownTransferIncIndices`, `crownTransferVertDelta`.
  - Section 5, Lemma `\label{onelarge}` (lines 466–473):
    `degree_lt_add_one_of_mem_crownLargeVerts`, `card_inter_crownLargeVerts_le_one`.
  - Section 5, Lemma `\label{lem:diff}` (lines 477–487):
    `sum_crownEdgeDegSum_sub_crownCappedEdgeSum_le`.
  - Section 5, Lemma `\label{lem:transfer}` (lines 495–526):
    `exists_degreeTransferSequence`.
  - Section 5, Lemma `\label{lem:delta}` and telescoping identity (lines 542–562, 583):
    `mem_I_of_large`, `crownLargeVerts_subset_I`, `crownTransferVertDelta_ge`,
    `crownTransferVertDelta_ge_of_mem_crownLargeVerts`, `crownTransferSqSum_last_eq`,
    `crownTransferVertDelta_nonneg_of_mem_I`.
-/

public section

namespace Papers.arxiv_2601_17325

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Crown Embedding Criterion and Capped Edge Sums -/

section CrownLemmaAndWeights

private lemma card_incEdges_erase_filter_not_disjoint_le {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hlin : H.IsLinear) {x : V} {e T S : Finset V}
    (hxS : x ∉ S) (hAvoid : ∀ g ∈ ((H.incEdges x).erase e).filter (fun g ↦ ¬ Disjoint g T),
      ∃ u ∈ S, u ∈ g) :
    #(((H.incEdges x).erase e).filter (fun g ↦ ¬ Disjoint g T)) ≤ #S := by
  classical
  let Bad := ((H.incEdges x).erase e).filter (fun g ↦ ¬ Disjoint g T)
  choose pick hpickS hpickG using fun (g : Bad) ↦ hAvoid g.1 g.2
  have hpick_inj : Function.Injective pick := fun g₁ g₂ hEq ↦ by
    apply Subtype.ext
    rcases mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp g₁.2).1).2 with ⟨hg₁, hxg₁⟩
    rcases mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp g₂.2).1).2 with ⟨hg₂, hxg₂⟩
    have hne_x : pick g₁ ≠ x := fun h ↦ hxS (h ▸ hpickS g₁)
    exact hlin.eq_of_pair_subset hg₁ hg₂ hne_x (hpickG g₁) hxg₁ (hEq ▸ hpickG g₂) hxg₂
  have himg : (univ.map ⟨pick, hpick_inj⟩) ⊆ S := fun u hu ↦ by
    rcases mem_map.mp hu with ⟨g, _, rfl⟩
    exact hpickS g
  simpa [card_univ, Fintype.card_coe] using card_le_card himg

/-- In a linear `r`-uniform hypergraph `H` (`3 ≤ r`), if an edge `e ∈ H.edges` contains three
distinct vertices `a, b, c` satisfying `2 * r ≤ H.degree a`, `r + 1 ≤ H.degree b`, and
`2 ≤ H.degree c`, then `crownHypergraph r hr` embeds into `H` with base hyperedge `e`. -/
theorem exists_isEmbed_crownHypergraph_with_base_of_degrees {r : ℕ} (hr : 3 ≤ r) {V : Type*}
    [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear) {e : Finset V}
    (he : e ∈ H.edges) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e)
    (hda : 2 * r ≤ H.degree a) (hdb : r + 1 ≤ H.degree b) (hdc : 2 ≤ H.degree c) :
    ∃ φ : (Fin 3 × Fin r ⊕ Fin (r - 3)) → V,
      (crownHypergraph r hr).IsEmbed H φ ∧ (crownBase r hr).image φ = e := by
  have hcf_pos : 0 < #((H.incEdges c).erase e) := by
    rw [card_erase_of_mem (mem_incEdges_iff.mpr ⟨he, hc⟩), ← degree_def]
    omega
  obtain ⟨f, hf_er⟩ := card_pos.mp hcf_pos
  have hfe : f ≠ e := (mem_erase.mp hf_er).1
  rcases mem_incEdges_iff.mp (mem_erase.mp hf_er).2 with ⟨hf, hcf⟩
  have hbf : b ∉ f := fun hbf ↦ hfe (hlin.eq_of_pair_subset hf he hbc hbf hcf hb hc)
  have haf : a ∉ f := fun haf ↦ hfe (hlin.eq_of_pair_subset hf he hac haf hcf ha hc)
  let BadB := ((H.incEdges b).erase e).filter (fun g ↦ ¬ Disjoint g f)
  let GoodB := ((H.incEdges b).erase e).filter (fun g ↦ Disjoint g f)
  have hbf_er : b ∉ f.erase c := fun h ↦ hbf (mem_erase.mp h).2
  have hbadB_le : #BadB ≤ #(f.erase c) := by
    refine card_incEdges_erase_filter_not_disjoint_le hlin hbf_er fun g hg ↦ ?_
    rcases not_disjoint_iff.mp (mem_filter.mp hg).2 with ⟨u, hug, huf⟩
    have huc : u ≠ c := by
      rintro rfl
      have hge := (mem_erase.mp (mem_filter.mp hg).1).1
      rcases mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hg).1).2 with ⟨hgH, hbg⟩
      exact hge (hlin.eq_of_pair_subset hgH he hbc hbg hug hb hc)
    exact ⟨u, mem_erase.mpr ⟨huc, huf⟩, hug⟩
  have hfc_card : #(f.erase c) = r - 1 := by rw [card_erase_of_mem hcf, H.edge_card f hf]
  have hpartB : #GoodB + #BadB = #((H.incEdges b).erase e) :=
    card_filter_add_card_filter_not (fun g ↦ Disjoint g f)
  have hgoodB_pos : 0 < #GoodB := by
    rw [card_erase_of_mem (mem_incEdges_iff.mpr ⟨he, hb⟩), ← degree_def] at hpartB
    omega
  obtain ⟨g, hg_mem⟩ := card_pos.mp hgoodB_pos
  rcases mem_filter.mp hg_mem with ⟨hg_er, hdgf⟩
  have hge : g ≠ e := (mem_erase.mp hg_er).1
  rcases mem_incEdges_iff.mp (mem_erase.mp hg_er).2 with ⟨hg, hbg⟩
  have hag : a ∉ g := fun hag ↦ hge (hlin.eq_of_pair_subset hg he hab hag hbg ha hb)
  let Ufg := f.erase c ∪ g.erase b
  let BadA := ((H.incEdges a).erase e).filter (fun h ↦ ¬ Disjoint h (f ∪ g))
  let GoodA := ((H.incEdges a).erase e).filter (fun h ↦ Disjoint h (f ∪ g))
  have haUfg : a ∉ Ufg := fun h ↦ by
    rcases mem_union.mp h with h1 | h2
    · exact haf (mem_erase.mp h1).2
    · exact hag (mem_erase.mp h2).2
  have hbadA_le : #BadA ≤ #Ufg := by
    refine card_incEdges_erase_filter_not_disjoint_le hlin haUfg fun h hh ↦ ?_
    rcases not_disjoint_iff.mp (mem_filter.mp hh).2 with ⟨u, huh, hu_fg⟩
    have hha := (mem_erase.mp (mem_filter.mp hh).1).1
    rcases mem_incEdges_iff.mp (mem_erase.mp (mem_filter.mp hh).1).2 with ⟨hhH, hah⟩
    have huc : u ≠ c := by
      rintro rfl
      exact hha (hlin.eq_of_pair_subset hhH he hac hah huh ha hc)
    have hub : u ≠ b := by
      rintro rfl
      exact hha (hlin.eq_of_pair_subset hhH he hab hah huh ha hb)
    rcases mem_union.mp hu_fg with huf | hug
    · exact ⟨u, mem_union_left _ (mem_erase.mpr ⟨huc, huf⟩), huh⟩
    · exact ⟨u, mem_union_right _ (mem_erase.mpr ⟨hub, hug⟩), huh⟩
  have hUfg_le : #Ufg ≤ 2 * (r - 1) := by
    have hgb_card : #(g.erase b) = r - 1 := by rw [card_erase_of_mem hbg, H.edge_card g hg]
    calc #Ufg ≤ #(f.erase c) + #(g.erase b) := card_union_le _ _
      _ = (r - 1) + (r - 1) := by rw [hfc_card, hgb_card]
      _ = 2 * (r - 1) := by ring
  have hpartA : #GoodA + #BadA = #((H.incEdges a).erase e) :=
    card_filter_add_card_filter_not (fun h ↦ Disjoint h (f ∪ g))
  have hgoodA_pos : 0 < #GoodA := by
    rw [card_erase_of_mem (mem_incEdges_iff.mpr ⟨he, ha⟩), ← degree_def] at hpartA
    omega
  obtain ⟨h, hh_mem⟩ := card_pos.mp hgoodA_pos
  rcases mem_filter.mp hh_mem with ⟨hh_er, hd_hfg⟩
  rcases mem_incEdges_iff.mp (mem_erase.mp hh_er).2 with ⟨hh, hah⟩
  have hdhf : Disjoint h f := hd_hfg.mono_right subset_union_left
  have hdhg : Disjoint h g := hd_hfg.mono_right subset_union_right
  exact (exists_isEmbed_crownHypergraph_with_base_iff hr hlin e).mpr
    ⟨he, f, hf, g, hg, h, hh, hdgf.symm, hdhf.symm, hdhg.symm,
      ⟨c, mem_inter.mpr ⟨hc, hcf⟩⟩, ⟨b, mem_inter.mpr ⟨hb, hbg⟩⟩, ⟨a, mem_inter.mpr ⟨ha, hah⟩⟩⟩

/-- In a linear `r`-uniform hypergraph `H` (`3 ≤ r`), if an edge `e ∈ H.edges` contains three
distinct vertices `a, b, c` with `2 * r ≤ H.degree a`, `r + 1 ≤ H.degree b`, and
`2 ≤ H.degree c`, then `crownHypergraph r hr` embeds into `H`. -/
theorem embeds_crownHypergraph_of_degrees {r : ℕ} (hr : 3 ≤ r) {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hlin : H.IsLinear) {e : Finset V} (he : e ∈ H.edges)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e)
    (hda : 2 * r ≤ H.degree a) (hdb : r + 1 ≤ H.degree b) (hdc : 2 ≤ H.degree c) :
    (crownHypergraph r hr).Embeds H := by
  obtain ⟨φ, hφ, _⟩ := exists_isEmbed_crownHypergraph_with_base_of_degrees hr hlin he
    hab hac hbc ha hb hc hda hdb hdc
  exact embeds_iff.mpr ⟨φ, hφ⟩

/-- Sum of vertex degrees along a hyperedge `e`: `s(e) = ∑ v ∈ e, H.degree v`. -/
def crownEdgeDegSum {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (e : Finset V) : ℕ :=
  ∑ v ∈ e, H.degree v

lemma crownEdgeDegSum_def {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (e : Finset V) : crownEdgeDegSum H e = ∑ v ∈ e, H.degree v := by
  rfl

/-- Double counting edge degree sums recovers the sum of squared vertex degrees:
`∑ e ∈ H.edges, crownEdgeDegSum H e = ∑ v : V, H.degree v ^ 2`. -/
theorem sum_crownEdgeDegSum_eq_sum_degree_sq {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    ∑ e ∈ H.edges, crownEdgeDegSum H e = ∑ v : V, H.degree v ^ 2 := by
  have heq : ∀ e ∈ H.edges, crownEdgeDegSum H e = ∑ v : V, if v ∈ e then H.degree v else 0 :=
    fun e _ ↦ by
      rw [crownEdgeDegSum_def, ← sum_filter]
      congr 1
      ext v
      simp
  rw [sum_congr rfl heq, sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  have hin : (∑ e ∈ H.edges, if v ∈ e then H.degree v else 0) =
      ∑ _e ∈ H.incEdges v, H.degree v := by
    rw [← sum_filter, incEdges_def]
  rw [hin, sum_const, smul_eq_mul, ← degree_def, sq]

/-- Set `L(H)` of large vertices in an `r`-uniform hypergraph `H`, consisting of those vertices
with degree at least `4 * r - 3`. -/
def crownLargeVerts {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) : Finset V :=
  univ.filter (fun v ↦ 4 * r - 3 ≤ H.degree v)

lemma crownLargeVerts_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    crownLargeVerts H = univ.filter (fun v ↦ 4 * r - 3 ≤ H.degree v) := by
  rfl

@[simp, grind =]
lemma mem_crownLargeVerts_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {v : V} :
    v ∈ crownLargeVerts H ↔ 4 * r - 3 ≤ H.degree v := by
  simp [crownLargeVerts_def]

/-- Capped edge degree sum `s^*(e)`, capping `crownEdgeDegSum H e` at `r ^ 2 + 3 * r - 3` whenever
`e` contains a vertex of degree at least `4 * r - 3`. -/
def crownCappedEdgeSum {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (e : Finset V) : ℕ :=
  if ∃ v ∈ e, 4 * r - 3 ≤ H.degree v then min (crownEdgeDegSum H e) (r ^ 2 + 3 * r - 3)
  else crownEdgeDegSum H e

lemma crownCappedEdgeSum_def {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (e : Finset V) :
    crownCappedEdgeSum H e =
      if ∃ v ∈ e, 4 * r - 3 ≤ H.degree v then min (crownEdgeDegSum H e) (r ^ 2 + 3 * r - 3)
      else crownEdgeDegSum H e := by
  rfl

/-- Every capped edge degree sum is at most the uncapped edge degree sum. -/
lemma crownCappedEdgeSum_le {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (e : Finset V) : crownCappedEdgeSum H e ≤ crownEdgeDegSum H e := by
  rw [crownCappedEdgeSum_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Total capped edge weight `T^*(H) = ∑ e ∈ H.edges, crownCappedEdgeSum H e`. -/
def crownCappedTotal {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) : ℕ :=
  ∑ e ∈ H.edges, crownCappedEdgeSum H e

lemma crownCappedTotal_def {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    crownCappedTotal H = ∑ e ∈ H.edges, crownCappedEdgeSum H e := by
  rfl

end CrownLemmaAndWeights

/-! ### 2. Large-Vertex Isolation and Capping Difference -/

section LargeVerticesAndDiff

/-- In a linear crown-free `r`-uniform hypergraph `H` (`3 ≤ r`) with minimum degree at least `2`,
if `v ∈ crownLargeVerts H` lies in `e ∈ H.edges`, then every other vertex `u ∈ e.erase v` has
degree strictly less than `r + 1`. -/
theorem degree_lt_add_one_of_mem_crownLargeVerts {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (crownHypergraph r hr).Embeds H) (hδ : ∀ w : V, 2 ≤ H.degree w)
    {v : V} (hvL : v ∈ crownLargeVerts H) {e : Finset V} (he : e ∈ H.edges) (hve : v ∈ e)
    {u : V} (hu : u ∈ e.erase v) : H.degree u < r + 1 := by
  by_contra hge
  push Not at hge
  have huv : u ≠ v := (mem_erase.mp hu).1
  have hue : u ∈ e := (mem_erase.mp hu).2
  have hrem : 0 < #((e.erase v).erase u) := by
    rw [card_erase_of_mem hu, card_erase_of_mem hve, H.edge_card e he]
    omega
  obtain ⟨c, hc_mem⟩ := card_pos.mp hrem
  have hcu : c ≠ u := (mem_erase.mp hc_mem).1
  have hcv : c ≠ v := (mem_erase.mp (mem_erase.mp hc_mem).2).1
  have hce : c ∈ e := (mem_erase.mp (mem_erase.mp hc_mem).2).2
  have hv_deg : 2 * r ≤ H.degree v := by
    have hv' := mem_crownLargeVerts_iff.mp hvL
    omega
  exact hfree (embeds_crownHypergraph_of_degrees hr hlin he huv.symm hcv.symm hcu.symm
    hve hue hce hv_deg hge (hδ c))

/-- Every hyperedge of a linear crown-free `r`-uniform hypergraph (`3 ≤ r`) with minimum degree
at least `2` contains at most one large vertex. -/
theorem card_inter_crownLargeVerts_le_one {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (crownHypergraph r hr).Embeds H) (hδ : ∀ w : V, 2 ≤ H.degree w)
    {e : Finset V} (he : e ∈ H.edges) : #(e ∩ crownLargeVerts H) ≤ 1 := by
  refine card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  by_contra hne
  rcases mem_inter.mp hv₁ with ⟨hv₁e, hv₁L⟩
  rcases mem_inter.mp hv₂ with ⟨hv₂e, hv₂L⟩
  have hlt := degree_lt_add_one_of_mem_crownLargeVerts hr hlin hfree hδ hv₁L he hv₁e
    (mem_erase.mpr ⟨Ne.symm hne, hv₂e⟩)
  have hge := mem_crownLargeVerts_iff.mp hv₂L
  omega

/-- In a linear crown-free `r`-uniform hypergraph `H` (`3 ≤ r`) with minimum degree at least `2`,
every large vertex `v ∈ crownLargeVerts H` satisfies
`∑ e ∈ H.incEdges v, (crownEdgeDegSum H e - crownCappedEdgeSum H e) ≤ d(v)^2 - (4r - 3) d(v)`. -/
theorem sum_crownEdgeDegSum_sub_crownCappedEdgeSum_le {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (crownHypergraph r hr).Embeds H) (hδ : ∀ w : V, 2 ≤ H.degree w)
    {v : V} (hvL : v ∈ crownLargeVerts H) :
    ∑ e ∈ H.incEdges v, (crownEdgeDegSum H e - crownCappedEdgeSum H e) ≤
      H.degree v ^ 2 - (4 * r - 3) * H.degree v := by
  have hv_ge : 4 * r - 3 ≤ H.degree v := mem_crownLargeVerts_iff.mp hvL
  have hterm : ∀ e ∈ H.incEdges v,
      crownEdgeDegSum H e - crownCappedEdgeSum H e ≤ H.degree v - (4 * r - 3) := by
    intro e he_inc
    rcases mem_incEdges_iff.mp he_inc with ⟨he, hve⟩
    have hs_le : crownEdgeDegSum H e ≤ H.degree v + r * (r - 1) := by
      rw [crownEdgeDegSum_def, ← insert_erase hve, sum_insert (notMem_erase v e)]
      have hrest : ∑ u ∈ e.erase v, H.degree u ≤ ∑ _u ∈ e.erase v, r := by
        refine sum_le_sum fun u hu ↦ ?_
        have hlt := degree_lt_add_one_of_mem_crownLargeVerts hr hlin hfree hδ hvL he hve hu
        omega
      rw [sum_const, card_erase_of_mem hve, H.edge_card e he, smul_eq_mul, mul_comm] at hrest
      omega
    have hcap : crownCappedEdgeSum H e = min (crownEdgeDegSum H e) (r ^ 2 + 3 * r - 3) := by
      rw [crownCappedEdgeSum_def]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨v, hve, hv_ge⟩)
    rw [hcap]
    have hB : r ^ 2 + 3 * r - 3 = (4 * r - 3) + r * (r - 1) := by
      zify [show 3 ≤ r ^ 2 + 3 * r by nlinarith, show 3 ≤ 4 * r by omega,
        show 1 ≤ r by omega]
      ring
    omega
  calc ∑ e ∈ H.incEdges v, (crownEdgeDegSum H e - crownCappedEdgeSum H e)
      ≤ ∑ _e ∈ H.incEdges v, (H.degree v - (4 * r - 3)) := sum_le_sum hterm
    _ = H.degree v * (H.degree v - (4 * r - 3)) := by
          rw [sum_const, smul_eq_mul, ← degree_def]
    _ = H.degree v ^ 2 - (4 * r - 3) * H.degree v := by
          zify [hv_ge, show (4 * r - 3) * H.degree v ≤ H.degree v ^ 2 by
            rw [sq]; exact Nat.mul_le_mul_right _ hv_ge]
          ring

end LargeVerticesAndDiff

/-! ### 3. Degree Transfer Sequence and Quadratic Variation Bounds -/

section DegreeTransfer

private lemma exists_extra_func {r l : ℕ} {V : Type*} [Fintype V]
    (d : V → ℕ) (hd_sum : ∑ v : V, d v = Fintype.card V * (2 * r - 1) + l) :
    ∃ extra : V → ℕ,
      (∀ v : V, extra v ≤ max (2 * r - 1) (d v) - (2 * r - 1)) ∧ ∑ v : V, extra v = l := by
  classical
  let cap : V → ℕ := fun v ↦ max (2 * r - 1) (d v) - (2 * r - 1)
  have hl_le : l ≤ ∑ v : V, cap v := by
    have hZ : (l : ℤ) ≤ ∑ v : V, (cap v : ℤ) := by
      have hterm : ∀ v : V, (d v : ℤ) - ((2 * r - 1 : ℕ) : ℤ) ≤ (cap v : ℤ) := fun v ↦ by
        dsimp [cap]
        rw [Nat.cast_sub (le_max_left _ _), Nat.cast_max]
        linarith [le_max_right ((2 * r - 1 : ℕ) : ℤ) (d v : ℤ)]
      have hcast : (∑ v : V, (d v : ℤ)) =
          (Fintype.card V : ℤ) * ((2 * r - 1 : ℕ) : ℤ) + (l : ℤ) := by exact_mod_cast hd_sum
      have hsub : (l : ℤ) = ∑ v : V, ((d v : ℤ) - ((2 * r - 1 : ℕ) : ℤ)) := by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; linarith
      exact hsub.trans_le (sum_le_sum fun v _ ↦ hterm v)
    exact_mod_cast hZ
  have hex : ∀ (S : Finset V) (m : ℕ), m ≤ ∑ v ∈ S, cap v →
      ∃ g : V → ℕ, (∀ v ∈ S, g v ≤ cap v) ∧ ∑ v ∈ S, g v = m := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro m hm
      obtain rfl : m = 0 := by simpa using hm
      exact ⟨fun _ ↦ 0, fun _ h ↦ (notMem_empty _ h).elim, by simp⟩
    | @insert a S ha ih =>
      intro m hm
      rw [sum_insert ha] at hm
      let rem := min m (cap a)
      obtain ⟨g₀, hg₀_le, hg₀_sum⟩ := ih (m - rem) (by omega)
      refine ⟨fun v ↦ if v = a then rem else g₀ v, fun v hv ↦ ?_, ?_⟩
      · rcases mem_insert.mp hv with rfl | hvS
        · simp [rem]
        · simp [show v ≠ a from fun h ↦ ha (h ▸ hvS), hg₀_le v hvS]
      · rw [sum_insert ha]
        simp only [↓reduceIte]
        have hcongr : ∑ v ∈ S, (if v = a then rem else g₀ v) = ∑ v ∈ S, g₀ v :=
          sum_congr rfl fun v hv ↦ by
            split_ifs with h
            · exact (ha (h ▸ hv)).elim
            · rfl
        rw [hcongr, hg₀_sum]; omega
  obtain ⟨g, hg_le, hg_sum⟩ := hex univ l hl_le
  exact ⟨g, fun v ↦ hg_le v (mem_univ v), hg_sum⟩

/-- Given `d : V → ℕ` summing to `|V| * (2 * r - 1) + l` with `l ≤ r`, there exist `k : ℕ`, a
sequence `f : Fin (k + 1) → V → ℕ`, and a partition `I ⊔ D = univ` such that:
1. `2 * r - 1 ≤ f 0 v ≤ 3 * r - 1` for all `v` and `∑ v, f 0 v = |V| * (2 * r - 1) + l`;
2. `f (Fin.last k) v = d v` for all `v`;
3. each step `i : Fin k` increments one vertex in `I`, decrements one vertex in `D`, and leaves
   all other vertices unchanged;
4. `f 0 v = 2 * r - 1` for all `v ∈ D`. -/
theorem exists_degreeTransferSequence {r l : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (hl : l ≤ r) (hd_sum : ∑ v : V, d v = Fintype.card V * (2 * r - 1) + l) :
    ∃ (k : ℕ) (f : Fin (k + 1) → V → ℕ) (I D : Finset V),
      Disjoint I D ∧ I ∪ D = univ ∧
      (∀ v : V, 2 * r - 1 ≤ f 0 v ∧ f 0 v ≤ 3 * r - 1) ∧
      (∑ v : V, f 0 v = Fintype.card V * (2 * r - 1) + l) ∧
      (∀ v : V, f (Fin.last k) v = d v) ∧
      (∀ i : Fin k, ∃ x ∈ I, ∃ y ∈ D,
        f i.succ x = f i.castSucc x + 1 ∧
        f i.succ y + 1 = f i.castSucc y ∧
        ∀ v : V, v ≠ x → v ≠ y → f i.succ v = f i.castSucc v) ∧
      (∀ v ∈ D, f 0 v = 2 * r - 1) := by
  obtain ⟨extra, hextra_le, hextra_sum⟩ := exists_extra_func d hd_sum
  let f₀ : V → ℕ := fun v ↦ (2 * r - 1) + extra v
  have hf₀_bounds : ∀ v : V, 2 * r - 1 ≤ f₀ v ∧ f₀ v ≤ 3 * r - 1 := fun v ↦ by
    have hex_le_r : extra v ≤ r :=
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)).trans (hextra_sum.le.trans hl)
    rcases Nat.eq_zero_or_pos r with rfl | hr1 <;> dsimp [f₀] <;> omega
  have hf₀_sum : ∑ v : V, f₀ v = Fintype.card V * (2 * r - 1) + l := by
    simp only [f₀, sum_add_distrib, sum_const, card_univ, smul_eq_mul, hextra_sum]
  let I : Finset V := univ.filter (fun v ↦ f₀ v ≤ d v)
  let D : Finset V := univ.filter (fun v ↦ d v < f₀ v)
  have hID_disj : Disjoint I D := Finset.disjoint_left.mpr fun v hvI hvD ↦ by
    have := (mem_filter.mp hvI).2; have := (mem_filter.mp hvD).2; omega
  have hID_union : I ∪ D = univ := by
    ext v; simp only [I, D, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact le_or_gt (f₀ v) (d v)
  have hD_init : ∀ v ∈ D, f₀ v = 2 * r - 1 := fun v hvD ↦ by
    have hlt : d v < f₀ v := (mem_filter.mp hvD).2
    have hle := hextra_le v
    rcases le_or_gt (d v) (2 * r - 1) with h1 | h1
    · rw [max_eq_left h1] at hle; dsimp [f₀]; omega
    · rw [max_eq_right h1.le] at hle; dsimp [f₀] at hlt; omega
  have hstep_build : ∀ (m : ℕ) (g : V → ℕ),
      (∀ v ∈ I, g v ≤ d v) → (∀ v ∈ D, d v ≤ g v) →
      ∑ v ∈ D, (g v - d v) = m → ∑ v ∈ I, (d v - g v) = m →
      ∃ seq : Fin (m + 1) → V → ℕ,
        seq 0 = g ∧ seq (Fin.last m) = d ∧
        ∀ i : Fin m, ∃ x ∈ I, ∃ y ∈ D,
          seq i.succ x = seq i.castSucc x + 1 ∧
          seq i.succ y + 1 = seq i.castSucc y ∧
          ∀ v : V, v ≠ x → v ≠ y → seq i.succ v = seq i.castSucc v := by
    intro m
    induction m with
    | zero =>
      intro g hI hD hmD hmI
      refine ⟨fun _ ↦ g, rfl, funext fun v ↦ ?_, fun i ↦ Fin.elim0 i⟩
      dsimp
      by_cases hvI : v ∈ I
      · have := (Finset.sum_eq_zero_iff.mp hmI) v hvI; have := hI v hvI; omega
      · have hvD : v ∈ D := (mem_union.mp (hID_union ▸ mem_univ v)).resolve_left hvI
        have := (Finset.sum_eq_zero_iff.mp hmD) v hvD; have := hD v hvD; omega
    | succ m ih =>
      intro g hI hD hmD hmI
      have hx_ex : ∃ x ∈ I, 0 < d x - g x := by
        by_contra! hnone
        have : ∑ v ∈ I, (d v - g v) = 0 :=
          sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hnone v hv)
        omega
      have hy_ex : ∃ y ∈ D, 0 < g y - d y := by
        by_contra! hnone
        have : ∑ v ∈ D, (g v - d v) = 0 :=
          sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hnone v hv)
        omega
      rcases hx_ex with ⟨x, hxI, hxd⟩
      rcases hy_ex with ⟨y, hyD, hyd⟩
      have hxy : x ≠ y := fun hEq ↦ Finset.disjoint_left.mp hID_disj hxI (hEq ▸ hyD)
      let g' : V → ℕ := fun v ↦ if v = x then g x + 1 else if v = y then g y - 1 else g v
      have hg'I : ∀ v ∈ I, g' v ≤ d v := fun v hv ↦ by
        dsimp [g']; split_ifs with hvx hvy
        · subst hvx; omega
        · exact (Finset.disjoint_left.mp hID_disj hv (hvy ▸ hyD)).elim
        · exact hI v hv
      have hg'D : ∀ v ∈ D, d v ≤ g' v := fun v hv ↦ by
        dsimp [g']; split_ifs with hvx hvy
        · exact (Finset.disjoint_left.mp hID_disj (hvx ▸ hxI) hv).elim
        · subst hvy; omega
        · exact hD v hv
      have hg'mD : ∑ v ∈ D, (g' v - d v) = m := by
        have hstep : ∑ v ∈ D, (g' v - d v) + 1 = ∑ v ∈ D, (g v - d v) := by
          rw [← Finset.sum_erase_add _ _ hyD, ← Finset.sum_erase_add _ _ hyD]
          have hrest : ∑ v ∈ D.erase y, (g' v - d v) = ∑ v ∈ D.erase y, (g v - d v) :=
            sum_congr rfl fun v hv ↦ by
              simp [g', show v ≠ x from fun h ↦
                Finset.disjoint_left.mp hID_disj (h ▸ hxI) (mem_erase.mp hv).2,
                (mem_erase.mp hv).1]
          have hgy : g' y = g y - 1 := by simp [g', hxy.symm]
          rw [hrest, hgy]; omega
        omega
      have hg'mI : ∑ v ∈ I, (d v - g' v) = m := by
        have hstep : ∑ v ∈ I, (d v - g' v) + 1 = ∑ v ∈ I, (d v - g v) := by
          rw [← Finset.sum_erase_add _ _ hxI, ← Finset.sum_erase_add _ _ hxI]
          have hrest : ∑ v ∈ I.erase x, (d v - g' v) = ∑ v ∈ I.erase x, (d v - g v) :=
            sum_congr rfl fun v hv ↦ by
              simp [g', (mem_erase.mp hv).1, show v ≠ y from fun h ↦
                Finset.disjoint_left.mp hID_disj (mem_erase.mp hv).2 (h ▸ hyD)]
          have hgx : g' x = g x + 1 := by simp [g']
          rw [hrest, hgx]; omega
        omega
      obtain ⟨seq', hseq0, hseq_last, hseq_step⟩ := ih g' hg'I hg'D hg'mD hg'mI
      let seq : Fin (m + 2) → V → ℕ := Fin.cases g seq'
      have hseq_one : seq 1 = g' := (Fin.cases_succ (0 : Fin (m + 1))).trans hseq0
      have hseq_zero : seq 0 = g := Fin.cases_zero
      refine ⟨seq, hseq_zero, hseq_last, Fin.cases ?_ (fun j ↦ by simpa [seq] using hseq_step j)⟩
      refine ⟨x, hxI, y, hyD, ?_, ?_, fun v hvx hvy ↦ ?_⟩
      · change seq 1 x = seq 0 x + 1; rw [hseq_one, hseq_zero]; simp [g']
      · change seq 1 y + 1 = seq 0 y
        rw [hseq_one, hseq_zero]; dsimp [g']; split_ifs with hyx hyy
        · exact (hxy hyx.symm).elim
        · omega
        · exact (hyy rfl).elim
      · change seq 1 v = seq 0 v; rw [hseq_one, hseq_zero]; simp [g', hvx, hvy]
  let k := ∑ v ∈ I, (d v - f₀ v)
  have hsum_eq : ∑ v ∈ D, (f₀ v - d v) = k := by
    have hbal : ∑ v : V, ((d v : ℤ) - f₀ v) = 0 := by
      have h1 : ∑ v : V, (d v : ℤ) = ∑ v : V, (f₀ v : ℤ) := by
        exact_mod_cast hd_sum.trans hf₀_sum.symm
      rw [sum_sub_distrib]; linarith
    rw [← hID_union, sum_union hID_disj] at hbal
    have hZ : ∑ v ∈ D, ((f₀ v : ℤ) - d v) = ∑ v ∈ I, ((d v : ℤ) - f₀ v) := by
      have hneg : ∑ v ∈ D, ((f₀ v : ℤ) - d v) = - ∑ v ∈ D, ((d v : ℤ) - f₀ v) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hD_cast : ((∑ v ∈ D, (f₀ v - d v) : ℕ) : ℤ) = ∑ v ∈ D, ((f₀ v : ℤ) - d v) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun v hv ↦ Nat.cast_sub (by have := (mem_filter.mp hv).2; omega)
    have hI_cast : ((∑ v ∈ I, (d v - f₀ v) : ℕ) : ℤ) = ∑ v ∈ I, ((d v : ℤ) - f₀ v) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun v hv ↦ Nat.cast_sub (mem_filter.mp hv).2
    exact Int.ofNat.inj (hD_cast.trans (hZ.trans hI_cast.symm))
  obtain ⟨seq, hseq0, hseq_last, hseq_steps⟩ := hstep_build k f₀
    (fun v hv ↦ (mem_filter.mp hv).2) (fun v hv ↦ by have := (mem_filter.mp hv).2; omega)
    hsum_eq rfl
  exact ⟨k, seq, I, D, hID_disj, hID_union, by simpa [hseq0] using hf₀_bounds,
    by simpa [hseq0] using hf₀_sum, fun v ↦ by rw [hseq_last], hseq_steps,
    by simpa [hseq0] using hD_init⟩

/-- Sum of squared function values `T_i = ∑ v, f_i(v)^2` at step `i`. -/
def crownTransferSqSum {k : ℕ} {V : Type*} [Fintype V] (f : Fin (k + 1) → V → ℕ)
    (i : Fin (k + 1)) : ℕ :=
  ∑ v : V, (f i v) ^ 2

lemma crownTransferSqSum_def {k : ℕ} {V : Type*} [Fintype V] (f : Fin (k + 1) → V → ℕ)
    (i : Fin (k + 1)) : crownTransferSqSum f i = ∑ v : V, (f i v) ^ 2 := by rfl

/-- Single-step quadratic variation `Δ_{i+1} = T_{i+1} - T_i` in integer arithmetic. -/
def crownTransferDelta {k : ℕ} {V : Type*} [Fintype V] (f : Fin (k + 1) → V → ℕ)
    (i : Fin k) : ℤ :=
  (crownTransferSqSum f i.succ : ℤ) - (crownTransferSqSum f i.castSucc : ℤ)

lemma crownTransferDelta_def {k : ℕ} {V : Type*} [Fintype V] (f : Fin (k + 1) → V → ℕ)
    (i : Fin k) :
    crownTransferDelta f i =
      (crownTransferSqSum f i.succ : ℤ) - (crownTransferSqSum f i.castSucc : ℤ) := by rfl

/-- Set `I_v` of transfer step indices `i : Fin k` at which `f` changes value at vertex `v`. -/
def crownTransferIncIndices {k : ℕ} {V : Type*} (f : Fin (k + 1) → V → ℕ) (v : V) :
    Finset (Fin k) :=
  univ.filter (fun i : Fin k ↦ f i.succ v ≠ f i.castSucc v)

lemma crownTransferIncIndices_def {k : ℕ} {V : Type*} (f : Fin (k + 1) → V → ℕ) (v : V) :
    crownTransferIncIndices f v = univ.filter (fun i : Fin k ↦ f i.succ v ≠ f i.castSucc v) := by
  rfl

@[simp, grind =]
lemma mem_crownTransferIncIndices_iff {k : ℕ} {V : Type*} {f : Fin (k + 1) → V → ℕ} {v : V}
    {i : Fin k} :
    i ∈ crownTransferIncIndices f v ↔ f i.succ v ≠ f i.castSucc v := by
  simp [crownTransferIncIndices_def]

/-- Total squared-sum variation `Δ_v = ∑ i ∈ I_v, Δ_i` associated to vertex `v`. -/
def crownTransferVertDelta {k : ℕ} {V : Type*} [Fintype V] (f : Fin (k + 1) → V → ℕ)
    (v : V) : ℤ :=
  ∑ i ∈ crownTransferIncIndices f v, crownTransferDelta f i

lemma crownTransferVertDelta_def {k : ℕ} {V : Type*} [Fintype V] (f : Fin (k + 1) → V → ℕ)
    (v : V) :
    crownTransferVertDelta f v =
      ∑ i ∈ crownTransferIncIndices f v, crownTransferDelta f i := by rfl

private lemma sum_fin_sub_eq_last_sub_zero (m : ℕ) (g : Fin (m + 1) → ℤ) :
    ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ ↦ Fin.ext rfl
    simp_rw [hcast]
    rw [ihm (fun j ↦ g j.castSucc), Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma apply_le_of_mem_D {r k : ℕ} {V : Type*} {f : Fin (k + 1) → V → ℕ}
    {I D : Finset V} (hID_disj : Disjoint I D)
    (hsteps : ∀ i : Fin k, ∃ x ∈ I, ∃ y ∈ D,
      f i.succ x = f i.castSucc x + 1 ∧
      f i.succ y + 1 = f i.castSucc y ∧
      ∀ w : V, w ≠ x → w ≠ y → f i.succ w = f i.castSucc w)
    (hD_init : ∀ w ∈ D, f 0 w = 2 * r - 1)
    (j : Fin (k + 1)) {w : V} (hwD : w ∈ D) : f j w ≤ 2 * r - 1 := by
  induction j using Fin.induction with
  | zero => exact (hD_init w hwD).le
  | succ i ih =>
    rcases hsteps i with ⟨x, hxI, y, _, _, hy_dec, hother⟩
    have hwx : w ≠ x := fun hEq ↦ Finset.disjoint_left.mp hID_disj (hEq ▸ hxI) hwD
    by_cases hwy : w = y
    · subst hwy; omega
    · rw [hother w hwx hwy]; exact ih

private lemma crownTransferDelta_eq_of_step {k : ℕ} {V : Type*} [Fintype V]
    {f : Fin (k + 1) → V → ℕ} {i : Fin k} {v y : V} (hvy : v ≠ y)
    (hother : ∀ w : V, w ≠ v → w ≠ y → f i.succ w = f i.castSucc w) :
    crownTransferDelta f i =
      ((f i.succ v : ℤ) ^ 2 - (f i.castSucc v : ℤ) ^ 2) +
        ((f i.succ y : ℤ) ^ 2 - (f i.castSucc y : ℤ) ^ 2) := by
  classical
  rw [crownTransferDelta_def, crownTransferSqSum_def, crownTransferSqSum_def]
  have hterm : ∀ w : V, w ∉ ({v, y} : Finset V) →
      ((f i.succ w : ℤ) ^ 2 - (f i.castSucc w : ℤ) ^ 2) = 0 := fun w hw ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hw
    rw [hother w hw.1 hw.2, sub_self]
  have hcast1 : ((∑ w : V, (f i.succ w) ^ 2 : ℕ) : ℤ) = ∑ w : V, (f i.succ w : ℤ) ^ 2 := by
    rw [Nat.cast_sum]; exact sum_congr rfl fun _ _ ↦ by simp
  have hcast2 : ((∑ w : V, (f i.castSucc w) ^ 2 : ℕ) : ℤ) =
      ∑ w : V, (f i.castSucc w : ℤ) ^ 2 := by
    rw [Nat.cast_sum]; exact sum_congr rfl fun _ _ ↦ by simp
  rw [hcast1, hcast2, ← sum_sub_distrib,
    ← sum_subset (subset_univ ({v, y} : Finset V)) (fun w _ hw ↦ hterm w hw), sum_pair hvy]

/-- Telescoping identity decomposing `T_k = T_0 + ∑ v ∈ I, Δ_v` along the unique incremented
vertex in `I` at each step. -/
theorem crownTransferSqSum_last_eq {k : ℕ} {V : Type*} [Fintype V]
    {f : Fin (k + 1) → V → ℕ} {I D : Finset V} (hID_disj : Disjoint I D)
    (hsteps : ∀ i : Fin k, ∃ x ∈ I, ∃ y ∈ D,
      f i.succ x = f i.castSucc x + 1 ∧
      f i.succ y + 1 = f i.castSucc y ∧
      ∀ w : V, w ≠ x → w ≠ y → f i.succ w = f i.castSucc w) :
    (crownTransferSqSum f (Fin.last k) : ℤ) =
      (crownTransferSqSum f 0 : ℤ) + ∑ v ∈ I, crownTransferVertDelta f v := by
  classical
  have htele : (crownTransferSqSum f (Fin.last k) : ℤ) - (crownTransferSqSum f 0 : ℤ) =
      ∑ i : Fin k, crownTransferDelta f i :=
    (sum_fin_sub_eq_last_sub_zero k (fun j ↦ (crownTransferSqSum f j : ℤ))).symm
  have hpart_i : ∀ i : Fin k, ∃! v ∈ I, i ∈ crownTransferIncIndices f v := fun i ↦ by
    rcases hsteps i with ⟨x, hxI, y, hyD, hx_inc, _, hother⟩
    refine ⟨x, ⟨hxI, mem_crownTransferIncIndices_iff.mpr (by omega)⟩, fun w ⟨hwI, hw_inc⟩ ↦ ?_⟩
    rw [mem_crownTransferIncIndices_iff] at hw_inc
    by_contra hwx
    exact hw_inc (hother w hwx fun hEq ↦ Finset.disjoint_left.mp hID_disj hwI (hEq ▸ hyD))
  have hsum_swap : ∑ v ∈ I, crownTransferVertDelta f v = ∑ i : Fin k, crownTransferDelta f i := by
    simp_rw [crownTransferVertDelta_def]
    have h1 : ∀ v ∈ I, ∑ i ∈ crownTransferIncIndices f v, crownTransferDelta f i =
        ∑ i : Fin k, if i ∈ crownTransferIncIndices f v then crownTransferDelta f i else 0 :=
      fun _ _ ↦ by rw [← sum_filter]; congr 1; ext i; simp
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    obtain ⟨x, ⟨hxI, hxi⟩, hxuniq⟩ := hpart_i i
    have hfilt : I.filter (fun v ↦ i ∈ crownTransferIncIndices f v) = {x} := by
      ext w; simp only [mem_filter, mem_singleton]
      exact ⟨fun h ↦ hxuniq w h, fun hEq ↦ hEq ▸ ⟨hxI, hxi⟩⟩
    rw [← sum_filter, hfilt, sum_singleton]
  linarith

/-- For every `v ∈ I` starting at `f 0 v ≥ 2 * r - 1`, the attributed variation `Δ_v` is
nonnegative. -/
theorem crownTransferVertDelta_nonneg_of_mem_I {r k : ℕ} {V : Type*} [Fintype V]
    {f : Fin (k + 1) → V → ℕ} {I D : Finset V} (hID_disj : Disjoint I D)
    (hsteps : ∀ i : Fin k, ∃ x ∈ I, ∃ y ∈ D,
      f i.succ x = f i.castSucc x + 1 ∧
      f i.succ y + 1 = f i.castSucc y ∧
      ∀ w : V, w ≠ x → w ≠ y → f i.succ w = f i.castSucc w)
    (hD_init : ∀ w ∈ D, f 0 w = 2 * r - 1)
    {v : V} (hvI : v ∈ I) (hv_min : 2 * r - 1 ≤ f 0 v) :
    0 ≤ crownTransferVertDelta f v := by
  have hI_ge : ∀ j : Fin (k + 1), 2 * r - 1 ≤ f j v := fun j ↦ by
    induction j using Fin.induction with
    | zero => exact hv_min
    | succ i ih =>
      rcases hsteps i with ⟨x, _, y, hyD, hx_inc, _, hother⟩
      have hvy : v ≠ y := fun hEq ↦ Finset.disjoint_left.mp hID_disj hvI (hEq ▸ hyD)
      by_cases hvx : v = x
      · subst hvx; omega
      · rw [hother v hvx hvy]; exact ih
  rw [crownTransferVertDelta_def]
  refine sum_nonneg fun i hi ↦ ?_
  rw [mem_crownTransferIncIndices_iff] at hi
  rcases hsteps i with ⟨x, _, y, hyD, hx_inc, hy_dec, hother⟩
  have hvy : v ≠ y := fun hEq ↦ Finset.disjoint_left.mp hID_disj hvI (hEq ▸ hyD)
  obtain rfl : v = x := by by_contra hne; exact hi (hother v hne hvy)
  rw [crownTransferDelta_eq_of_step hvy hother]
  have hy_bound := apply_le_of_mem_D hID_disj hsteps hD_init i.castSucc hyD
  have hxZ : (f i.succ v : ℤ) = (f i.castSucc v : ℤ) + 1 := by exact_mod_cast hx_inc
  have hyZ : (f i.succ y : ℤ) + 1 = (f i.castSucc y : ℤ) := by exact_mod_cast hy_dec
  have hxyZ : (f i.castSucc y : ℤ) ≤ (f i.castSucc v : ℤ) :=
    by exact_mod_cast hy_bound.trans (hI_ge i.castSucc)
  have hy1 : (1 : ℤ) ≤ (f i.castSucc y : ℤ) := by exact_mod_cast (by omega : 1 ≤ f i.castSucc y)
  nlinarith

/-- Any vertex `v` with final value `4 * r - 3 ≤ d v` (`3 ≤ r`) belongs to the non-decreasing part
`I` of any degree transfer sequence `(f, I, D)` for `d`. -/
theorem mem_I_of_large {r k : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    {f : Fin (k + 1) → V → ℕ} {I D : Finset V} {d : V → ℕ}
    (hID_disj : Disjoint I D) (hID_union : I ∪ D = univ)
    (hfk : ∀ w : V, f (Fin.last k) w = d w)
    (hsteps : ∀ i : Fin k, ∃ x ∈ I, ∃ y ∈ D,
      f i.succ x = f i.castSucc x + 1 ∧
      f i.succ y + 1 = f i.castSucc y ∧
      ∀ w : V, w ≠ x → w ≠ y → f i.succ w = f i.castSucc w)
    (hD_init : ∀ w ∈ D, f 0 w = 2 * r - 1)
    {v : V} (hv_large : 4 * r - 3 ≤ d v) : v ∈ I := by
  by_contra hv_not_I
  have hvD : v ∈ D := (mem_union.mp (hID_union ▸ mem_univ v)).resolve_left hv_not_I
  have hv_le := apply_le_of_mem_D hID_disj hsteps hD_init (Fin.last k) hvD
  rw [hfk v] at hv_le
  omega

/-- Every large vertex of `H` (`3 ≤ r`) belongs to the non-decreasing part `I` of any degree
transfer sequence for `H.degree`. -/
theorem crownLargeVerts_subset_I {r k : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {f : Fin (k + 1) → V → ℕ} {I D : Finset V}
    (hID_disj : Disjoint I D) (hID_union : I ∪ D = univ)
    (hfk : ∀ w : V, f (Fin.last k) w = H.degree w)
    (hsteps : ∀ i : Fin k, ∃ x ∈ I, ∃ y ∈ D,
      f i.succ x = f i.castSucc x + 1 ∧
      f i.succ y + 1 = f i.castSucc y ∧
      ∀ w : V, w ≠ x → w ≠ y → f i.succ w = f i.castSucc w)
    (hD_init : ∀ w ∈ D, f 0 w = 2 * r - 1) :
    crownLargeVerts H ⊆ I :=
  fun _ hvL ↦ mem_I_of_large hr hID_disj hID_union hfk hsteps hD_init
    (mem_crownLargeVerts_iff.mp hvL)

/-- For `3 ≤ r`, any degree transfer sequence `(f, I, D)` terminating at `d`, and any vertex `v`
with `4 * r - 3 ≤ d v`, the quadratic variation attributed to `v` satisfies
`Δ_v ≥ d(v)^2 - (4r - 3) d(v) + (r - 2)(3r - 1)`. -/
theorem crownTransferVertDelta_ge {r k : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    {f : Fin (k + 1) → V → ℕ} {I D : Finset V} {d : V → ℕ}
    (hID_disj : Disjoint I D) (hID_union : I ∪ D = univ)
    (hf₀ : ∀ w : V, 2 * r - 1 ≤ f 0 w ∧ f 0 w ≤ 3 * r - 1)
    (hfk : ∀ w : V, f (Fin.last k) w = d w)
    (hsteps : ∀ i : Fin k, ∃ x ∈ I, ∃ y ∈ D,
      f i.succ x = f i.castSucc x + 1 ∧
      f i.succ y + 1 = f i.castSucc y ∧
      ∀ w : V, w ≠ x → w ≠ y → f i.succ w = f i.castSucc w)
    (hD_init : ∀ w ∈ D, f 0 w = 2 * r - 1)
    {v : V} (hv_large : 4 * r - 3 ≤ d v) :
    (d v : ℤ) ^ 2 - (4 * (r : ℤ) - 3) * d v + ((r : ℤ) - 2) * (3 * (r : ℤ) - 1) ≤
      crownTransferVertDelta f v := by
  have hvI : v ∈ I := mem_I_of_large hr hID_disj hID_union hfk hsteps hD_init hv_large
  have h_step_v : ∀ i : Fin k, i ∈ crownTransferIncIndices f v →
      ((f i.succ v : ℤ) ^ 2 - (f i.castSucc v : ℤ) ^ 2) - (4 * (r : ℤ) - 3) ≤
        crownTransferDelta f i ∧ f i.succ v = f i.castSucc v + 1 := by
    intro i hi
    rw [mem_crownTransferIncIndices_iff] at hi
    rcases hsteps i with ⟨x, _, y, hyD, hx_inc, hy_dec, hother⟩
    have hvy : v ≠ y := fun hEq ↦ Finset.disjoint_left.mp hID_disj hvI (hEq ▸ hyD)
    obtain rfl : v = x := by by_contra hne; exact hi (hother v hne hvy)
    refine ⟨?_, hx_inc⟩
    rw [crownTransferDelta_eq_of_step hvy hother]
    have hy_bound := apply_le_of_mem_D hID_disj hsteps hD_init i.castSucc hyD
    have hyZ : (f i.succ y : ℤ) + 1 = (f i.castSucc y : ℤ) := by exact_mod_cast hy_dec
    have hy_ub : (f i.castSucc y : ℤ) ≤ 2 * (r : ℤ) - 1 := by
      have h2r : (f i.castSucc y : ℤ) ≤ ((2 * r - 1 : ℕ) : ℤ) := by exact_mod_cast hy_bound
      rwa [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h2r
    have hy_lb : (1 : ℤ) ≤ (f i.castSucc y : ℤ) := by exact_mod_cast (by omega : 1 ≤ f i.castSucc y)
    nlinarith
  have htele : ∑ i ∈ crownTransferIncIndices f v,
      ((f i.succ v : ℤ) ^ 2 - (f i.castSucc v : ℤ) ^ 2) =
      (d v : ℤ) ^ 2 - (f 0 v : ℤ) ^ 2 := by
    have hzero : ∀ i : Fin k, i ∉ crownTransferIncIndices f v →
        (f i.succ v : ℤ) ^ 2 - (f i.castSucc v : ℤ) ^ 2 = 0 := fun i hi ↦ by
      rw [mem_crownTransferIncIndices_iff, not_not] at hi; rw [hi, sub_self]
    rw [sum_subset (subset_univ _) (fun i _ hi ↦ hzero i hi)]
    simpa [hfk v] using sum_fin_sub_eq_last_sub_zero k (fun j ↦ (f j v : ℤ) ^ 2)
  have hcount : (#(crownTransferIncIndices f v) : ℤ) = (d v : ℤ) - (f 0 v : ℤ) := by
    have hstep_lin : ∀ i : Fin k,
        (f i.succ v : ℤ) - (f i.castSucc v : ℤ) =
          if i ∈ crownTransferIncIndices f v then 1 else 0 := fun i ↦ by
      split_ifs with hi
      · have hincZ : (f i.succ v : ℤ) = (f i.castSucc v : ℤ) + 1 :=
          by exact_mod_cast (h_step_v i hi).2
        linarith
      · rw [mem_crownTransferIncIndices_iff, not_not] at hi; rw [hi, sub_self]
    have hsum_step : ∑ i : Fin k, ((f i.succ v : ℤ) - (f i.castSucc v : ℤ)) =
        (#(crownTransferIncIndices f v) : ℤ) := by
      simp_rw [hstep_lin]; rw [← sum_filter, crownTransferIncIndices_def]; simp
    have hlin := sum_fin_sub_eq_last_sub_zero k (fun j ↦ (f j v : ℤ))
    rw [hfk v] at hlin
    linarith
  have hsum_delta : (d v : ℤ) ^ 2 - (f 0 v : ℤ) ^ 2 -
      (4 * (r : ℤ) - 3) * ((d v : ℤ) - (f 0 v : ℤ)) ≤ crownTransferVertDelta f v := by
    calc (d v : ℤ) ^ 2 - (f 0 v : ℤ) ^ 2 - (4 * (r : ℤ) - 3) * ((d v : ℤ) - (f 0 v : ℤ))
        = ∑ i ∈ crownTransferIncIndices f v,
            (((f i.succ v : ℤ) ^ 2 - (f i.castSucc v : ℤ) ^ 2) - (4 * (r : ℤ) - 3)) := by
            rw [sum_sub_distrib, htele, sum_const, nsmul_eq_mul, hcount, mul_comm]
      _ ≤ ∑ i ∈ crownTransferIncIndices f v, crownTransferDelta f i :=
            sum_le_sum fun i hi ↦ (h_step_v i hi).1
      _ = crownTransferVertDelta f v := (crownTransferVertDelta_def f v).symm
  have hx_lb : 2 * (r : ℤ) - 1 ≤ (f 0 v : ℤ) := by
    have hZ : ((2 * r - 1 : ℕ) : ℤ) ≤ (f 0 v : ℤ) := by exact_mod_cast (hf₀ v).1
    rwa [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hZ
  have hx_ub : (f 0 v : ℤ) ≤ 3 * (r : ℤ) - 1 := by
    have hZ : (f 0 v : ℤ) ≤ ((3 * r - 1 : ℕ) : ℤ) := by exact_mod_cast (hf₀ v).2
    rwa [Nat.cast_sub (by omega : 1 ≤ 3 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hZ
  have hrZ : (3 : ℤ) ≤ r := by exact_mod_cast hr
  have hquad :
      ((r : ℤ) - 2) * (3 * (r : ℤ) - 1) ≤
        (4 * (r : ℤ) - 3) * (f 0 v : ℤ) - (f 0 v : ℤ) ^ 2 := by nlinarith
  linarith

/-- Specialization of `crownTransferVertDelta_ge` to a large vertex `v ∈ crownLargeVerts H` of an
`r`-uniform hypergraph `H` (`3 ≤ r`). -/
theorem crownTransferVertDelta_ge_of_mem_crownLargeVerts {r k : ℕ} (hr : 3 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} {f : Fin (k + 1) → V → ℕ}
    {I D : Finset V} (hID_disj : Disjoint I D) (hID_union : I ∪ D = univ)
    (hf₀ : ∀ w : V, 2 * r - 1 ≤ f 0 w ∧ f 0 w ≤ 3 * r - 1)
    (hfk : ∀ w : V, f (Fin.last k) w = H.degree w)
    (hsteps : ∀ i : Fin k, ∃ x ∈ I, ∃ y ∈ D,
      f i.succ x = f i.castSucc x + 1 ∧
      f i.succ y + 1 = f i.castSucc y ∧
      ∀ w : V, w ≠ x → w ≠ y → f i.succ w = f i.castSucc w)
    (hD_init : ∀ w ∈ D, f 0 w = 2 * r - 1)
    {v : V} (hvL : v ∈ crownLargeVerts H) :
    (H.degree v : ℤ) ^ 2 - (4 * (r : ℤ) - 3) * H.degree v +
        ((r : ℤ) - 2) * (3 * (r : ℤ) - 1) ≤
      crownTransferVertDelta f v :=
  crownTransferVertDelta_ge hr hID_disj hID_union hf₀ hfk hsteps hD_init
    (mem_crownLargeVerts_iff.mp hvL)

end DegreeTransfer

end Papers.arxiv_2601_17325
