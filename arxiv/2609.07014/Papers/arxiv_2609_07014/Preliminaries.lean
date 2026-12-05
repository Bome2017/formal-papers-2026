module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari and Arash Beikmohammadi,
   "Bounds for the Vertex Chromatic Number of Connected Triangle-Free Graphs",
   arXiv:2609.07014 (2026-09-07), https://arxiv.org/abs/2609.07014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticCritical
public import PaperLib.Combinatorics.SimpleGraph.TriangleFreeOrder

/-!
# Preliminaries for Bounds on Connected Triangle-Free Graphs (`arXiv:2609.07014`)

Paper-level preliminary results corresponding to Section 1 (`f(k)` exact and lower-bound values)
and Section 2 ( and ) of Saieed Akbari and
Arash Beikmohammadi, *Bounds for the Vertex Chromatic Number of Connected Triangle-Free Graphs*
(`main.tex`, `arXiv:2609.07014`, 2026-09-07).

## Main declarations

- `Papers.arxiv_2609_07014.exists_subgraph_isChromaticCritical_of_chromaticNumber_eq`:
  critical-subgraph existence for finite graphs with `G.chromaticNumber = k`.
- `Papers.arxiv_2609_07014.two_mul_card_edgeFinset_ge_of_connected_of_isChromaticCritical`,
  `Papers.arxiv_2609_07014.card_edgeFinset_ge_of_connected_of_isChromaticCritical`: integral
  and real-valued critical-subgraph density bounds (generalizing  by
  omitting the unneeded hypothesis `G.chromaticNumber = k`).
- `Papers.arxiv_2609_07014.exists_subgraph_isChromaticCritical_card_edgeFinset_ge`: existential
  form of the density lemma for connected finite graphs with `G.chromaticNumber = k`.
- `Papers.arxiv_2609_07014.minTriangleFreeOrder_rec`: recursion `f(k - 1) + k - 1 ≤ f(k)`
  for `k ≥ 4`.
- `Papers.arxiv_2609_07014.minTriangleFreeOrder_quadratic_nat`,
  `Papers.arxiv_2609_07014.minTriangleFreeOrder_quadratic_alt_nat`,
  `Papers.arxiv_2609_07014.minTriangleFreeOrder_quadratic`,
  `Papers.arxiv_2609_07014.minTriangleFreeOrder_quadratic_alt`: quadratic lower bounds
  `k * (k - 1) / 2 + 2 ≤ f(k)` and `(k ^ 2 - k + 4) / 2 ≤ f(k)` for `k ≥ 3`.
- `Papers.arxiv_2609_07014.minTriangleFreeOrder_three_eq_five`,
  `Papers.arxiv_2609_07014.minTriangleFreeOrder_four_eq_eleven`,
  `Papers.arxiv_2609_07014.fifteen_le_minTriangleFreeOrder_five`: Section 1 and Section 4 values
  `f(3) = 5`, `f(4) = 11`, and `15 ≤ f(5)`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.07014`):
- Section 1 (line 71): `minTriangleFreeOrder_three_eq_five`,
  `minTriangleFreeOrder_four_eq_eleven`, `fifteen_le_minTriangleFreeOrder_five`.
- Section 2 (, lines 80–89):
  `two_mul_card_edgeFinset_ge_of_connected_of_isChromaticCritical`,
  `card_edgeFinset_ge_of_connected_of_isChromaticCritical`,
  `exists_subgraph_isChromaticCritical_card_edgeFinset_ge`,
  `exists_subgraph_isChromaticCritical_of_chromaticNumber_eq`.
- Section 2 (, lines 93–104): `minTriangleFreeOrder_rec`,
  `minTriangleFreeOrder_quadratic_nat`, `minTriangleFreeOrder_quadratic_alt_nat`,
  `minTriangleFreeOrder_quadratic`, `minTriangleFreeOrder_quadratic_alt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07014

open SimpleGraph

/-! ### 1. Critical-Subgraph Density Bound -/

/-- Every finite simple graph `G` with `G.chromaticNumber = k` contains a `k`-chromatic-critical
subgraph `H`. -/
theorem exists_subgraph_isChromaticCritical_of_chromaticNumber_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hchi : G.chromaticNumber = k) :
    ∃ H : G.Subgraph, H.coe.IsChromaticCritical k :=
  exists_subgraph_isChromaticCritical (le_of_eq hchi.symm)

/-- Integral critical-subgraph density bound for a connected finite graph `G` containing a
`k`-chromatic-critical subgraph `H` (`3 ≤ k`):
`2 * Fintype.card V + (k - 3) * Fintype.card H.verts ≤ 2 * G.edgeFinset.card`. -/
theorem two_mul_card_edgeFinset_ge_of_connected_of_isChromaticCritical {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ} (hk : 3 ≤ k)
    {H : G.Subgraph} [Fintype H.verts] (hH : H.coe.IsChromaticCritical k) :
    2 * Fintype.card V + (k - 3) * Fintype.card H.verts ≤ 2 * G.edgeFinset.card := by
  classical
  have hcard_ge : k ≤ Fintype.card H.verts := hH.le_card
  have hne : H.verts.Nonempty := Set.nonempty_coe_sort.mp (Fintype.card_pos_iff.mp (by omega))
  have hconn_bd := hconn.card_verts_add_card_edgeFinset_subgraph_le H hne
  have hcrit_bd := hH.two_mul_card_edgeFinset_ge
  have hk_split : k - 1 = (k - 3) + 2 := by omega
  rw [hk_split, Nat.add_mul] at hcrit_bd
  omega

/-- Real-valued density bound for a connected finite graph `G` containing a
`k`-chromatic-critical subgraph `H` with `3 ≤ k`:
`Fintype.card V + (k - 3) * Fintype.card H.verts / 2 ≤ G.edgeFinset.card`. This strictly
generalizes the paper's density lemma by omitting the unnecessary assumption
`G.chromaticNumber = k`. -/
theorem card_edgeFinset_ge_of_connected_of_isChromaticCritical {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ} (hk : 3 ≤ k)
    {H : G.Subgraph} [Fintype H.verts] (hH : H.coe.IsChromaticCritical k) :
    (Fintype.card V : ℝ) + ((k : ℝ) - 3) * (Fintype.card H.verts : ℝ) / 2 ≤
      (G.edgeFinset.card : ℝ) := by
  have hnat := two_mul_card_edgeFinset_ge_of_connected_of_isChromaticCritical hconn hk hH
  have hreal : (2 : ℝ) * (Fintype.card V : ℝ) +
      ((k - 3 : ℕ) : ℝ) * (Fintype.card H.verts : ℝ) ≤
      (2 : ℝ) * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hnat
  have hk3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
    rw [Nat.cast_sub hk]
    norm_num
  rw [hk3] at hreal
  linarith

/-- Existential density bound combining critical-subgraph existence with the density inequality:
every connected finite graph `G` with `G.chromaticNumber = k` (`3 ≤ k`) contains a
`k`-chromatic-critical subgraph `H` satisfying
`Fintype.card V + (k - 3) * Fintype.card H.verts / 2 ≤ G.edgeFinset.card`. -/
theorem exists_subgraph_isChromaticCritical_card_edgeFinset_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ} (hk : 3 ≤ k)
    (hchi : G.chromaticNumber = k) :
    ∃ H : G.Subgraph, H.coe.IsChromaticCritical k ∧
      ∀ [Fintype H.verts],
        (Fintype.card V : ℝ) + ((k : ℝ) - 3) * (Fintype.card H.verts : ℝ) / 2 ≤
          (G.edgeFinset.card : ℝ) := by
  obtain ⟨H, hH⟩ := exists_subgraph_isChromaticCritical_of_chromaticNumber_eq hchi
  exact ⟨H, hH, fun [Fintype H.verts] ↦
    card_edgeFinset_ge_of_connected_of_isChromaticCritical hconn hk hH⟩

/-! ### 2. Triangle-Free Chromatic Order Recursion and Quadratic Bound -/

/-- Recursion lower bound for the minimum order of triangle-free graphs of chromatic number at
least `k`: for every `k ≥ 4`, `f(k - 1) + k - 1 ≤ f(k)`. -/
theorem minTriangleFreeOrder_rec {k : ℕ} (hk : 4 ≤ k) :
    minTriangleFreeOrder (k - 1) + k - 1 ≤ minTriangleFreeOrder k := by
  classical
  obtain ⟨G, hG_cf, hG_chi⟩ := exists_cliqueFree_three_chromaticNumber_ge_of_minTriangleFreeOrder k
  obtain ⟨H, hH⟩ := exists_subgraph_isChromaticCritical hG_chi
  have : Fintype H.verts := Fintype.ofFinite H.verts
  have hH_cf : H.coe.CliqueFree 3 := hG_cf.comap H.coe_isContained
  have hcard_le : Fintype.card H.verts ≤ minTriangleFreeOrder k := by
    simpa using Fintype.card_subtype_le (· ∈ H.verts)
  have hne : Nonempty H.verts := Fintype.card_pos_iff.mp (by have := hH.le_card; omega)
  obtain ⟨v⟩ := hne
  have hN_ind : H.coe.IsIndepSet (H.coe.neighborSet v) :=
    H.coe.isIndepSet_neighborSet_of_triangleFree hH_cf v
  have hR_cf : (H.coe.induce (H.coe.neighborSet v)ᶜ).CliqueFree 3 :=
    hH_cf.comap (Embedding.induce _).isContained
  have hR_chi : ((k - 1 : ℕ) : ℕ∞) ≤ (H.coe.induce (H.coe.neighborSet v)ᶜ).chromaticNumber :=
    hN_ind.sub_one_le_chromaticNumber_induce_compl (le_of_eq hH.chromaticNumber_eq.symm) (by omega)
  have hf_le :
      minTriangleFreeOrder (k - 1) ≤ Fintype.card ((H.coe.neighborSet v)ᶜ : Set H.verts) :=
    minTriangleFreeOrder_le_card hR_cf hR_chi
  have hcard_N : Fintype.card (H.coe.neighborSet v) = H.coe.degree v :=
    H.coe.card_neighborSet_eq_degree (v := v)
  have hcard_sum : Fintype.card (H.coe.neighborSet v) +
      Fintype.card ((H.coe.neighborSet v)ᶜ : Set H.verts) = Fintype.card H.verts := by
    rw [← Set.toFinset_card, ← Set.toFinset_card, Set.toFinset_compl, Finset.card_add_card_compl]
  have hdeg : k - 1 ≤ H.coe.degree v := by convert hH.sub_one_le_degree v
  omega

/-- Natural-number quadratic lower bound `k * (k - 1) / 2 + 2 ≤ f(k)` for `k ≥ 3`. -/
theorem minTriangleFreeOrder_quadratic_nat {k : ℕ} (hk : 3 ≤ k) :
    k * (k - 1) / 2 + 2 ≤ minTriangleFreeOrder k := by
  induction k, hk using Nat.le_induction with
  | base => simp [minTriangleFreeOrder_three]
  | succ m hm ih =>
    have hrec := minTriangleFreeOrder_rec (k := m + 1) (by omega)
    have hid : (m + 1) * m = m * (m - 1) + 2 * m := by
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have hdiv : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      rw [hid, Nat.add_mul_div_left _ _ (by omega)]
    simp only [Nat.add_sub_cancel] at hrec ⊢
    omega

/-- Expanded natural-number quadratic lower bound `(k ^ 2 - k + 4) / 2 ≤ f(k)` for `k ≥ 3`. -/
theorem minTriangleFreeOrder_quadratic_alt_nat {k : ℕ} (hk : 3 ≤ k) :
    (k ^ 2 - k + 4) / 2 ≤ minTriangleFreeOrder k := by
  have hmul : k ^ 2 - k = k * (k - 1) := by
    rw [sq, ← Nat.mul_sub_one]
  rw [hmul, Nat.add_div_of_dvd_left (by decide : 2 ∣ 4)]
  simpa using minTriangleFreeOrder_quadratic_nat hk

/-- Real-valued quadratic lower bound on the minimum order of triangle-free `k`-chromatic graphs:
for every `k ≥ 3`, `k * (k - 1) / 2 + 2 ≤ f(k)`. -/
theorem minTriangleFreeOrder_quadratic {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) * ((k : ℝ) - 1) / 2 + 2 : ℝ) ≤ (minTriangleFreeOrder k : ℝ) := by
  have hdvd : 2 ∣ k * (k - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self k)
  have hnat := minTriangleFreeOrder_quadratic_nat hk
  have hreal : ((k * (k - 1) / 2 + 2 : ℕ) : ℝ) ≤ (minTriangleFreeOrder k : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_add, Nat.cast_div hdvd (by norm_num)] at hreal
  push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at hreal
  exact hreal

/-- Expanded real-valued quadratic lower bound for `k ≥ 3`: `(k ^ 2 - k + 4) / 2 ≤ f(k)`. -/
theorem minTriangleFreeOrder_quadratic_alt {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) ^ 2 - (k : ℝ) + 4) / 2 ≤ (minTriangleFreeOrder k : ℝ) := by
  have h := minTriangleFreeOrder_quadratic hk
  linarith [show ((k : ℝ) ^ 2 - (k : ℝ) + 4) / 2 = (k : ℝ) * ((k : ℝ) - 1) / 2 + 2 by ring]

/-! ### 3. Small Exact Values and Lower Bound for `f(5)` -/

/-- The minimum order of a triangle-free graph with chromatic number at least `3` is `5`,
witnessed by `C₅`. -/
theorem minTriangleFreeOrder_three_eq_five : minTriangleFreeOrder 3 = 5 :=
  minTriangleFreeOrder_three

/-- Chvátal's exact value: the minimum order of a triangle-free graph with chromatic number at
least `4` is `11`, witnessed by the Grötzsch graph. -/
theorem minTriangleFreeOrder_four_eq_eleven : minTriangleFreeOrder 4 = 11 :=
  minTriangleFreeOrder_four

/-- Lower bound `15 ≤ minTriangleFreeOrder 5`, following directly from `f(4) = 11` and the
recursion `f(5) ≥ f(4) + 4`, sufficient for the `k = 5` case of the main triangle-free bound. -/
theorem fifteen_le_minTriangleFreeOrder_five : 15 ≤ minTriangleFreeOrder 5 := by
  have hrec := minTriangleFreeOrder_rec (k := 5) (by decide)
  rw [minTriangleFreeOrder_four_eq_eleven] at hrec
  omega

end Papers.arxiv_2609_07014
