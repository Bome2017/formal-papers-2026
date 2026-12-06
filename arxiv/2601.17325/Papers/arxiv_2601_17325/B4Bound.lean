module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Pragya Verma, "Bounds on Linear
   Turán Number for Trees", arXiv:2601.17325 (arXiv:2601.17325v4),
   https://arxiv.org/abs/2601.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.LinearTuran
public import Papers.arxiv_2601_17325.BFourConfig
import Papers.arxiv_2601_17325.Defs

/-!
# Linear Turán Upper Bound for `B_4^r` and Affine Steiner Properties (`arXiv:2601.17325v4`)

This module formalizes the linear Turán upper bound for the four-edge hypertree configuration
$B_4^r$ and the affine-order Steiner system properties (`S(2, r, r^2)`) from Rajat Adak and Pragya
Verma, *Bounds on Linear Turán Number for Trees* (`arXiv:2601.17325v4`), proved under standard Lean
axioms:

1. **Minimal-counterexample structural claims and star-extension step**:
   - `minDeg_ge_two_of_minimal_bFour_counterexample` and
     `connected_of_minimal_bFour_counterexample`: minimum degree at least `2` and connectivity
     (`#H.components = 1`) for any vertex-minimal `r`-uniform hypergraph exceeding the `(r + 1) / r`
     edge-to-vertex ratio.
   - `exists_degree_ge_add_two_of_mul_card_edges_gt`: maximum degree at least `r + 2` whenever
     `(r + 1) * Fintype.card V < r * #H.edges`.
   - `embeds_bFourHypergraph_of_minDeg_two_of_degree_ge_add_two`: finding an embedded copy of
     `bFourHypergraph r hr` in any linear `r`-uniform hypergraph of minimum degree at least `2`
     with a vertex of degree at least `r + 2`.
2. **Upper bound for `B_4^r`**:
   - `mul_card_edges_le_of_not_embeds_bFourHypergraph`,
     `linearExtremalNumber_bFourHypergraph_le`, and
     `linearExtremalNumber_bFourHypergraph_real_le`.
3. **Affine-order Steiner system properties (`S(2, r, r^2)`)**:
   - `card_edges_isBIBD_sq` and `degree_isBIBD_sq`: edge count `r * (r + 1)` and
     `(r + 1)`-regularity derived from Steiner `2`-design counting.
   - `steiner_sq_existsUnique_disjoint_edge`: direct proof of unique disjoint block existence
     through `v ∉ e` via injection of `{u, v}`-blocks on `u ∈ e` into `H.incEdges v`.
   - `not_embeds_bFourHypergraph_of_isBIBD_sq`: every `S(2, r, r^2)` (`2 ≤ r`) is `B_4^r`-free.

## Main declarations

- `Papers.arxiv_2601_17325.minDeg_ge_two_of_minimal_bFour_counterexample`,
  `Papers.arxiv_2601_17325.connected_of_minimal_bFour_counterexample`,
  `Papers.arxiv_2601_17325.exists_degree_ge_add_two_of_mul_card_edges_gt`,
  `Papers.arxiv_2601_17325.embeds_bFourHypergraph_of_minDeg_two_of_degree_ge_add_two`
- `Papers.arxiv_2601_17325.mul_card_edges_le_of_not_embeds_bFourHypergraph`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_bFourHypergraph_le`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_bFourHypergraph_real_le`
- `Papers.arxiv_2601_17325.card_edges_isBIBD_sq`,
  `Papers.arxiv_2601_17325.degree_isBIBD_sq`,
  `Papers.arxiv_2601_17325.steiner_sq_existsUnique_disjoint_edge`,
  `Papers.arxiv_2601_17325.not_embeds_bFourHypergraph_of_isBIBD_sq`

## Source correspondence

- `main.tex` (`arXiv:2601.17325v4`):
  - Subsection 4.1 (lines 282–304):
    - Claim on lines 286–291 ($\delta(H) \ge 2$) and connectivity on line 293:
      `minDeg_ge_two_of_minimal_bFour_counterexample`,
      `connected_of_minimal_bFour_counterexample`.
    - Claim on lines 294–301 ($\Delta(H) \ge r + 2$):
      `exists_degree_ge_add_two_of_mul_card_edges_gt`.
    - Star-extension contradiction on lines 302–304 and inequality conclusion:
      `embeds_bFourHypergraph_of_minDeg_two_of_degree_ge_add_two`,
      `mul_card_edges_le_of_not_embeds_bFourHypergraph`,
      `linearExtremalNumber_bFourHypergraph_le`,
      `linearExtremalNumber_bFourHypergraph_real_le`.
  - Section 4.2, If-part (`lines 307–336`):
    - Claim on lines 311–316 ($|E(C)| = r(r + 1)$) and degree identity on line 323:
      `card_edges_isBIBD_sq`, `degree_isBIBD_sq`.
    - Lemma 2 (`lines 319–328`):
      `steiner_sq_existsUnique_disjoint_edge`.
    - Claim on lines 330–335 ($C$ is $B_4^r$-free):
      `not_embeds_bFourHypergraph_of_isBIBD_sq`.
-/

public section

namespace Papers.arxiv_2601_17325

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Upper Bound for `B_4^r` -/

section InequalityB4

/-- Deleting a single vertex `v` partitions the hyperedges of `H` into those induced on
`univ.erase v` and those incident to `v`. -/
theorem card_edges_restrict_erase {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (v : V) :
    #(H.restrict (univ.erase v)).edges + H.degree v = #H.edges := by
  rw [card_edges_restrict, edges_induce, degree_def, incEdges_def]
  have hsub : H.edges.filter (· ⊆ univ.erase v) = H.edges.filter (fun e ↦ ¬ (v ∈ e)) := by
    ext e
    simp only [mem_filter, subset_iff, mem_erase, mem_univ, and_true]
    exact and_congr_right fun _ ↦ ⟨fun h hv ↦ h hv rfl, fun hv _ hx hEq ↦ hv (hEq ▸ hx)⟩
  rw [hsub, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := H.edges) (p := (v ∈ ·))

/-- Any vertex-minimal `r`-uniform hypergraph `H` satisfying
`(r + 1) * Fintype.card V < r * #H.edges` (so every proper vertex subset `S ⊂ univ` satisfies
`r * #(H.restrict S).edges ≤ (r + 1) * #S`) has minimum vertex degree at least `2`. -/
theorem minDeg_ge_two_of_minimal_bFour_counterexample {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {H : UniformHypergraph r V}
    (hgt : (r + 1) * Fintype.card V < r * #H.edges)
    (hmin : ∀ S : Finset V, S ⊂ univ → r * #(H.restrict S).edges ≤ (r + 1) * #S) :
    ∀ v : V, 2 ≤ H.degree v := by
  intro v
  by_contra hlt
  have hv_deg : H.degree v ≤ 1 := by omega
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let S : Finset V := univ.erase v
  have hS_ssub : S ⊂ univ := erase_ssubset (mem_univ v)
  have hS_card : #S = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ]
  have hbound : r * #(H.restrict S).edges ≤ (r + 1) * (Fintype.card V - 1) := by
    simpa [hS_card] using hmin S hS_ssub
  have hsum : #(H.restrict S).edges + H.degree v = #H.edges := card_edges_restrict_erase H v
  have hle_edges : #H.edges ≤ #(H.restrict S).edges + 1 := by omega
  have hmul_le : r * #H.edges ≤ r * #(H.restrict S).edges + r := by
    calc r * #H.edges ≤ r * (#(H.restrict S).edges + 1) := Nat.mul_le_mul_left r hle_edges
      _ = r * #(H.restrict S).edges + r := by ring
  have hmul_sub : (r + 1) * Fintype.card V = (r + 1) * (Fintype.card V - 1) + (r + 1) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpos
    rw [hd]
    simp [mul_add, add_comm]
  omega

/-- For `1 ≤ r`, any vertex-minimal `r`-uniform hypergraph `H` satisfying
`(r + 1) * Fintype.card V < r * #H.edges` (with `r * #(H.restrict S).edges ≤ (r + 1) * #S` on every
proper subset `S ⊂ univ`) has exactly one connected component (`#H.components = 1`). -/
theorem connected_of_minimal_bFour_counterexample {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 1 ≤ r) {H : UniformHypergraph r V}
    (hgt : (r + 1) * Fintype.card V < r * #H.edges)
    (hmin : ∀ S : Finset V, S ⊂ univ → r * #(H.restrict S).edges ≤ (r + 1) * #S) :
    #H.components = 1 := by
  have hedges_pos : 0 < #H.edges := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hgt
  obtain ⟨e₀, he₀⟩ := card_pos.mp hedges_pos
  obtain ⟨v₀, _⟩ := card_pos.mp (by rw [H.edge_card e₀ he₀]; omega : 0 < #e₀)
  have hcomp_ne : H.components.Nonempty := ⟨H.componentOf v₀, H.componentOf_mem_components v₀⟩
  have hcomp_pos : 1 ≤ #H.components := card_pos.mpr hcomp_ne
  by_contra hne1
  obtain ⟨C₁, hC₁, C₂, hC₂, hC₁₂⟩ := one_lt_card.mp (by omega : 1 < #H.components)
  have hcomp_le : ∀ C ∈ H.components, r * #(H.compEdges C) ≤ (r + 1) * #C := fun C hC ↦ by
    have hexD : ∃ D ∈ H.components, D ≠ C := by
      by_cases hCC₁ : C = C₁
      · exact ⟨C₂, hC₂, fun hEq ↦ hC₁₂ (hCC₁.symm.trans hEq.symm)⟩
      · exact ⟨C₁, hC₁, Ne.symm hCC₁⟩
    obtain ⟨D, hD, hDC⟩ := hexD
    obtain ⟨x, hxD⟩ := H.nonempty_of_mem_components hD
    have hx_not_C : x ∉ C :=
      Finset.disjoint_left.mp (H.components_pairwiseDisjoint hD hC hDC) hxD
    have hC_ssub : C ⊂ univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ C, fun hEq ↦ hx_not_C (hEq ▸ mem_univ x)⟩
    have hb := hmin C hC_ssub
    rwa [card_edges_restrict, ← compEdges_eq_edges_induce] at hb
  have hsum_le : r * #H.edges ≤ (r + 1) * Fintype.card V := by
    rw [← H.sum_card_compEdges_eq_card_edges hr, ← H.sum_card_components, mul_sum, mul_sum]
    exact sum_le_sum hcomp_le
  omega

/-- Every `r`-uniform hypergraph `H` on a finite vertex type `V` satisfying
`(r + 1) * Fintype.card V < r * #H.edges` has a vertex of degree at least `r + 2`. -/
theorem exists_degree_ge_add_two_of_mul_card_edges_gt {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {H : UniformHypergraph r V}
    (hgt : (r + 1) * Fintype.card V < r * #H.edges) :
    ∃ v : V, r + 2 ≤ H.degree v := by
  have hsum_gt : ∑ _v : V, (r + 1) < ∑ v : V, H.degree v := by
    rw [sum_const, card_univ, smul_eq_mul, mul_comm, H.sum_degree_eq_mul_card_edges]
    exact hgt
  obtain ⟨v, _, hv⟩ := exists_lt_of_sum_lt hsum_gt
  exact ⟨v, hv⟩

/-- In a linear `r`-uniform hypergraph `H`, if `v ∉ S` and every hyperedge in `H.incEdges v`
intersecting `f` contains a vertex of `S`, then at most `#S` hyperedges in `H.incEdges v`
intersect `f`. -/
theorem card_incEdges_filter_not_disjoint_le {V : Type*} [DecidableEq V] {r : ℕ}
    {H : UniformHypergraph r V} (hlin : H.IsLinear) {v : V} (f S : Finset V)
    (hS : ∀ e ∈ (H.incEdges v).filter (fun e ↦ ¬ Disjoint e f), ∃ x ∈ S, x ∈ e)
    (hSv : v ∉ S) :
    #((H.incEdges v).filter (fun e ↦ ¬ Disjoint e f)) ≤ #S := by
  classical
  let Meet := (H.incEdges v).filter (fun e ↦ ¬ Disjoint e f)
  choose pick hpick_S hpick_e using fun (e : Meet) ↦ hS e.1 e.2
  have hpick_inj : Function.Injective pick := fun a b hEq ↦ by
    apply Subtype.ext
    rcases mem_incEdges_iff.mp (mem_filter.mp a.2).1 with ⟨haH, hva⟩
    rcases mem_incEdges_iff.mp (mem_filter.mp b.2).1 with ⟨hbH, hvb⟩
    have hne_v : pick a ≠ v := fun hEqv ↦ hSv (hEqv ▸ hpick_S a)
    exact hlin.eq_of_pair_subset haH hbH hne_v (hpick_e a) hva (hEq ▸ hpick_e b) hvb
  have himg : (univ.map ⟨pick, hpick_inj⟩) ⊆ S := fun x hx ↦ by
    rcases mem_map.mp hx with ⟨a, _, rfl⟩
    exact hpick_S a
  simpa [card_univ, Fintype.card_coe] using card_le_card himg

/-- For `2 ≤ r`, if `H` is a linear `r`-uniform hypergraph in which every vertex has degree at
least `2` and some vertex `v` has degree at least `r + 2`, then `bFourHypergraph r hr` embeds into
`H`. -/
theorem embeds_bFourHypergraph_of_minDeg_two_of_degree_ge_add_two {V : Type*} [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hmin : ∀ w : V, 2 ≤ H.degree w) {v : V} (hv : r + 2 ≤ H.degree v) :
    (bFourHypergraph r hr).Embeds H := by
  have hv_pos : 0 < #(H.incEdges v) := by
    rw [← degree_def]
    omega
  obtain ⟨e₁, he₁_inc⟩ := card_pos.mp hv_pos
  rcases mem_incEdges_iff.mp he₁_inc with ⟨he₁, hve₁⟩
  have hcard_er : 0 < #(e₁.erase v) := by
    rw [card_erase_of_mem hve₁, H.edge_card e₁ he₁]
    omega
  obtain ⟨u, hu_er⟩ := card_pos.mp hcard_er
  have huv : u ≠ v := (mem_erase.mp hu_er).1
  have hue₁ : u ∈ e₁ := (mem_erase.mp hu_er).2
  have hu_er_pos : 0 < #((H.incEdges u).erase e₁) := by
    rw [card_erase_of_mem (mem_incEdges_iff.mpr ⟨he₁, hue₁⟩), ← degree_def]
    have hmu := hmin u
    omega
  obtain ⟨f, hf_er⟩ := card_pos.mp hu_er_pos
  have hf_ne : f ≠ e₁ := (mem_erase.mp hf_er).1
  rcases mem_incEdges_iff.mp (mem_erase.mp hf_er).2 with ⟨hf, huf⟩
  have hvf : v ∉ f := fun hvf ↦ hf_ne (hlin.eq_of_pair_subset hf he₁ huv huf hvf hue₁ hve₁)
  let Meet := (H.incEdges v).filter (fun e ↦ ¬ Disjoint e f)
  let Disj := (H.incEdges v).filter (fun e ↦ Disjoint e f)
  have hmeet_le : #Meet ≤ #f := by
    refine card_incEdges_filter_not_disjoint_le hlin f f (fun e he ↦ ?_) hvf
    rcases not_disjoint_iff.mp (mem_filter.mp he).2 with ⟨x, hxe, hxf⟩
    exact ⟨x, hxf, hxe⟩
  have hcard_f : #f = r := H.edge_card f hf
  have hpart : #Disj + #Meet = #(H.incEdges v) :=
    card_filter_add_card_filter_not (fun e ↦ Disjoint e f)
  have hdisj_ge : 2 ≤ #Disj := by
    rw [← degree_def] at hpart
    omega
  obtain ⟨e₂, he₂_mem, e₃, he₃_mem, he₂₃⟩ := one_lt_card.mp (by omega : 1 < #Disj)
  rcases mem_filter.mp he₂_mem with ⟨he₂_inc, hd₂⟩
  rcases mem_filter.mp he₃_mem with ⟨he₃_inc, hd₃⟩
  rcases mem_incEdges_iff.mp he₂_inc with ⟨he₂, hve₂⟩
  rcases mem_incEdges_iff.mp he₃_inc with ⟨he₃, hve₃⟩
  have he₁_not_disj : ¬ Disjoint e₁ f := not_disjoint_iff.mpr ⟨u, hue₁, huf⟩
  have he₁₂ : e₁ ≠ e₂ := fun hEq ↦ he₁_not_disj (hEq ▸ hd₂)
  have he₁₃ : e₁ ≠ e₃ := fun hEq ↦ he₁_not_disj (hEq ▸ hd₃)
  exact (embeds_bFourHypergraph_iff hr hlin).mpr
    ⟨e₂, he₂, e₃, he₃, e₁, he₁, f, hf, he₂₃, he₁₂.symm, he₁₃.symm,
      ⟨v, hve₂, hve₃, hve₁⟩, hd₂, hd₃, ⟨u, mem_inter.mpr ⟨hue₁, huf⟩⟩⟩

/-- For `2 ≤ r`, every linear `B_4^r`-free `r`-uniform hypergraph `H` on a finite vertex type `V`
satisfies `r * #H.edges ≤ (r + 1) * Fintype.card V`. -/
theorem mul_card_edges_le_of_not_embeds_bFourHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (bFourHypergraph r hr).Embeds H) :
    r * #H.edges ≤ (r + 1) * Fintype.card V := by
  suffices key : ∀ n : ℕ, ∀ {W : Type 0} [Fintype W] [DecidableEq W] (G : UniformHypergraph r W),
      Fintype.card W = n → G.IsLinear → ¬ (bFourHypergraph r hr).Embeds G →
      r * #G.edges ≤ (r + 1) * n by
    let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let H0 : UniformHypergraph r (Fin (Fintype.card V)) := H.mapEquiv φ
    have hH0_lin : H0.IsLinear := (isLinear_mapEquiv φ H).mpr hlin
    have hH0_free : ¬ (bFourHypergraph r hr).Embeds H0 := fun h ↦ by
      rcases embeds_iff.mp h with ⟨f, hf⟩
      exact hfree (((H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed).comp hf).embeds
    have hres := key (Fintype.card V) H0 (Fintype.card_fin _) hH0_lin hH0_free
    simpa [H0, card_edges_mapEquiv] using hres
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ G hWn hGlin hGfree
    by_contra hlt
    push Not at hlt
    have hgt : (r + 1) * Fintype.card W < r * #G.edges := hWn ▸ hlt
    have hmin : ∀ S : Finset W, S ⊂ univ → r * #(G.restrict S).edges ≤ (r + 1) * #S := by
      intro S hS
      have hS_lt : #S < n := by
        simpa [card_univ, hWn] using card_lt_card hS
      have hGS_free : ¬ (bFourHypergraph r hr).Embeds (G.restrict S) := fun h ↦ by
        rcases embeds_iff.mp h with ⟨f, hf⟩
        rcases embeds_iff.mp (G.restrict_embeds S) with ⟨g, hg⟩
        exact hGfree (hg.comp hf).embeds
      exact ih #S hS_lt (G.restrict S) (Fintype.card_coe S) (hGlin.restrict S) hGS_free
    have hδ : ∀ w : W, 2 ≤ G.degree w :=
      minDeg_ge_two_of_minimal_bFour_counterexample hgt hmin
    obtain ⟨v, hv⟩ := exists_degree_ge_add_two_of_mul_card_edges_gt hgt
    exact hGfree (embeds_bFourHypergraph_of_minDeg_two_of_degree_ge_add_two hr hGlin hδ hv)

/-- For `2 ≤ r` and every `n : ℕ`, the linear Turán number of `bFourHypergraph r hr` satisfies
`r * linearExtremalNumber (bFourHypergraph r hr) n ≤ (r + 1) * n` and
`linearExtremalNumber (bFourHypergraph r hr) n ≤ (r + 1) * n / r`. -/
theorem linearExtremalNumber_bFourHypergraph_le {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    r * linearExtremalNumber (bFourHypergraph r hr) n ≤ (r + 1) * n ∧
      linearExtremalNumber (bFourHypergraph r hr) n ≤ (r + 1) * n / r := by
  have hnot_empty : ¬ (bFourHypergraph r hr).Embeds (empty r (Fin n)) := by
    rw [embeds_bFourHypergraph_iff hr isLinear_empty]
    simp
  rcases exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty with
    ⟨H, hlin, hfree, hEq⟩
  have hmul : r * linearExtremalNumber (bFourHypergraph r hr) n ≤ (r + 1) * n := by
    rw [← hEq]
    simpa [Fintype.card_fin] using mul_card_edges_le_of_not_embeds_bFourHypergraph hr hlin hfree
  exact ⟨hmul, (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa [mul_comm] using hmul)⟩

/-- Real-valued linear Turán upper bound for `bFourHypergraph r hr` (`2 ≤ r`):
`(linearExtremalNumber (bFourHypergraph r hr) n : ℝ) ≤ ((r : ℝ) + 1) * n / r`. -/
theorem linearExtremalNumber_bFourHypergraph_real_le {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    (linearExtremalNumber (bFourHypergraph r hr) n : ℝ) ≤ ((r : ℝ) + 1) * n / r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [le_div_iff₀ hrpos]
  have hmul : (r : ℝ) * linearExtremalNumber (bFourHypergraph r hr) n ≤
      ((r : ℝ) + 1) * (n : ℝ) := by
    exact_mod_cast (linearExtremalNumber_bFourHypergraph_le hr n).1
  linarith

end InequalityB4

/-! ### 2. Affine-Order Steiner System Properties (`S(2, r, r^2)`) -/

section SteinerSquare

/-- Every `r`-uniform hypergraph (`2 ≤ r`) whose hyperedge family forms a Steiner `2`-design
`S(2, r, r ^ 2)` (`H.edges.IsBIBD (r ^ 2) r 1`) has `r * (r + 1)` hyperedges. -/
theorem card_edges_isBIBD_sq {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hB : H.edges.IsBIBD (r ^ 2) r 1) :
    #H.edges = r * (r + 1) := by
  rw [(steiner_card_edges_eq hr hB).2]
  have hsq : r ^ 2 * (r ^ 2 - 1) = (r * (r + 1)) * (r * (r - 1)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    have h1 : (2 + d) ^ 2 - 1 = (2 + d - 1) * (2 + d + 1) := by
      zify [show 1 ≤ (2 + d) ^ 2 by nlinarith, show 1 ≤ 2 + d by omega]
      ring
    rw [h1]
    ring
  rw [hsq, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]

/-- Every vertex in an `r`-uniform hypergraph (`2 ≤ r`) whose hyperedges form a Steiner `2`-design
`S(2, r, r ^ 2)` has degree `r + 1`. -/
theorem degree_isBIBD_sq {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hB : H.edges.IsBIBD (r ^ 2) r 1) (v : V) :
    H.degree v = r + 1 := by
  rw [steiner_degree_eq hr hB v]
  have hsq : r ^ 2 - 1 = (r + 1) * (r - 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    zify [show 1 ≤ (2 + d) ^ 2 by nlinarith, show 1 ≤ 2 + d by omega]
    ring
  rw [hsq, Nat.mul_div_cancel _ (by omega : 0 < r - 1)]

/-- In an `r`-uniform hypergraph `H` (`2 ≤ r`) whose hyperedges form a Steiner `2`-design
`S(2, r, r ^ 2)`, for any hyperedge `e ∈ H.edges` and any vertex `v ∉ e`, there exists a unique
hyperedge `f ∈ H.edges` containing `v` and disjoint from `e`. -/
theorem steiner_sq_existsUnique_disjoint_edge {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hB : H.edges.IsBIBD (r ^ 2) r 1)
    {e : Finset V} (he : e ∈ H.edges) {v : V} (hv : v ∉ e) :
    ∃! f ∈ H.edges, v ∈ f ∧ Disjoint f e := by
  classical
  have hlin : H.IsLinear := by
    have hEq : H = ofBIBD hB := by ext g; rw [edges_ofBIBD]
    exact hEq ▸ isLinear_ofBIBD hB
  have hdeg : #(H.incEdges v) = r + 1 := by
    rw [← degree_def]
    exact degree_isBIBD_sq hr hB v
  have hex_eu : ∀ u : ↥e, ∃ f ∈ H.incEdges v, u.1 ∈ f := fun u ↦ by
    have huv : u.1 ≠ v := fun hEq ↦ hv (hEq ▸ u.2)
    have hcard1 : #(H.edges.filter ({u.1, v} ⊆ ·)) = 1 :=
      hB.card_filter_subset_eq (card_pair huv)
    obtain ⟨f, hf⟩ := card_pos.mp (by omega : 0 < #(H.edges.filter ({u.1, v} ⊆ ·)))
    rcases mem_filter.mp hf with ⟨hfH, hsub⟩
    exact ⟨f, mem_incEdges_iff.mpr ⟨hfH, hsub (by simp)⟩, hsub (by simp)⟩
  choose eu heu_inc heu_mem using hex_eu
  have heu_inj : Function.Injective eu := fun u₁ u₂ hEq ↦ by
    by_contra hne
    have hne_val : u₁.1 ≠ u₂.1 := Subtype.coe_ne_coe.mpr hne
    rcases mem_incEdges_iff.mp (heu_inc u₁) with ⟨heu₁, hveu₁⟩
    have hu₂_eu₁ : u₂.1 ∈ eu u₁ := hEq ▸ heu_mem u₂
    have heu_eq_e : eu u₁ = e :=
      hlin.eq_of_pair_subset heu₁ he hne_val (heu_mem u₁) hu₂_eu₁ u₁.2 u₂.2
    exact hv (heu_eq_e ▸ hveu₁)
  let Meet : Finset (Finset V) := (H.incEdges v).filter (fun f ↦ ¬ Disjoint f e)
  let Par : Finset (Finset V) := (H.incEdges v).filter (fun f ↦ Disjoint f e)
  have hmap_eq_meet : (univ : Finset ↥e).map ⟨eu, heu_inj⟩ = Meet := by
    ext f
    simp only [Meet, mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_filter]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨heu_inc u, not_disjoint_iff.mpr ⟨u.1, heu_mem u, u.2⟩⟩
    · rintro ⟨hf_inc, hnd⟩
      rcases mem_incEdges_iff.mp hf_inc with ⟨hfH, hvf⟩
      rcases not_disjoint_iff.mp hnd with ⟨u, huf, hue⟩
      have huv : u ≠ v := fun hEq ↦ hv (hEq ▸ hue)
      rcases mem_incEdges_iff.mp (heu_inc ⟨u, hue⟩) with ⟨heuH, hveu⟩
      refine ⟨⟨u, hue⟩,
        hlin.eq_of_pair_subset heuH hfH huv (heu_mem ⟨u, hue⟩) hveu huf hvf⟩
  have hcard_meet : #Meet = r := by
    rw [← hmap_eq_meet, card_map, card_univ, Fintype.card_coe, H.edge_card e he]
  have hpart : #Par + #Meet = #(H.incEdges v) := card_filter_add_card_filter_not _
  obtain ⟨f₀, hf₀⟩ := card_eq_one.mp (by omega : #Par = 1)
  have hmem_iff : ∀ f : Finset V, (f ∈ H.edges ∧ v ∈ f ∧ Disjoint f e) ↔ f = f₀ := fun f ↦ by
    rw [← mem_singleton, ← hf₀]
    simp only [Par, mem_filter, mem_incEdges_iff, and_assoc]
  exact ⟨f₀, (hmem_iff f₀).mpr rfl, fun f hf ↦ (hmem_iff f).mp hf⟩

/-- Every `r`-uniform hypergraph (`2 ≤ r`) whose hyperedge family forms a Steiner `2`-design
`S(2, r, r ^ 2)` is `B_4^r`-free. -/
theorem not_embeds_bFourHypergraph_of_isBIBD_sq {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hB : H.edges.IsBIBD (r ^ 2) r 1) :
    ¬ (bFourHypergraph r hr).Embeds H := by
  have hlin : H.IsLinear := by
    have hEq : H = ofBIBD hB := by ext e; rw [edges_ofBIBD]
    exact hEq ▸ isLinear_ofBIBD hB
  rw [embeds_bFourHypergraph_iff hr hlin]
  rintro ⟨e₁, he₁, e₂, he₂, _, _, f, hf, h12, -, -, ⟨v, hv1, hv2, _⟩, hd1, hd2, -⟩
  have hvf : v ∉ f := Finset.disjoint_left.mp hd1 hv1
  obtain ⟨g, -, huniq⟩ := steiner_sq_existsUnique_disjoint_edge hr hB hf hvf
  have hg1 : e₁ = g := huniq e₁ ⟨he₁, hv1, hd1⟩
  have hg2 : e₂ = g := huniq e₂ ⟨he₂, hv2, hd2⟩
  exact h12 (hg1.trans hg2.symm)

end SteinerSquare

end Papers.arxiv_2601_17325
