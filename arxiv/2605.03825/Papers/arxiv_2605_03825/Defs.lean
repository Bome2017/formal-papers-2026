module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.EqualDegreePaths
public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import PaperLib.Combinatorics.SimpleGraph.KCore
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Structural Helpers for `arXiv:2605.03825`

This module sets up the polynomial threshold `thresholdPoly`, fractional power helpers,
missing-edge and bipartite-edge counting bounds, largest repeated degree `maxDupDegree`, and
complete bipartite graph characterizations for the formalization of Zhao, Wang, and Lu,
*A generalization of Erdős-Hajnal problem on paths with equal-degree endpoints*
(`arXiv:2605.03825`), building on `SimpleGraph.IsEqualDegreePathFree` from
`PaperLib.Combinatorics.ExtremalGraphTheory.EqualDegreePaths`.

## Main declarations

* `Papers.arxiv_2605_03825.thresholdPoly`, `Papers.arxiv_2605_03825.nat_le_rpow_inv_twenty`,
  `Papers.arxiv_2605_03825.pow_le_rpow_div_twenty`,
  `Papers.arxiv_2605_03825.rpow_div_twenty_mul`,
  `Papers.arxiv_2605_03825.sqrt_eq_rpow_ten_div_twenty`,
  `Papers.arxiv_2605_03825.rpow_div_twenty_le_of_le`: explicit polynomial bound
  `(500 * ℓ) ^ 20` on `n` and fractional real-power conversion helpers.
* `Papers.arxiv_2605_03825.missingOn`, `Papers.arxiv_2605_03825.missingBetween`,
  `Papers.arxiv_2605_03825.inducedEdgeFinset`, `Papers.arxiv_2605_03825.bipartiteEdgeFinset`:
  missing and present edge sets inside a subset and across two disjoint subsets.
* `Papers.arxiv_2605_03825.two_mul_card_inducedEdgeFinset_le_of_isPathGraphFree`,
  `Papers.arxiv_2605_03825.two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree`:
  Erdős–Gallai upper bounds for path-free induced and bipartite subgraphs.
* `Papers.arxiv_2605_03825.maxDupDegree`, `Papers.arxiv_2605_03825.exists_two_eq_maxDupDegree`:
  the largest integer appearing as the degree of at least two distinct vertices in a finite
  graph on `2n + 1` vertices.
* `Papers.arxiv_2605_03825.iso_completeBipartite_of_partition`: isomorphism characterization of
  `completeBipartiteGraph (Fin n) (Fin (n + 1))` from a complete bipartite partition.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`):
* Section 1 (`thm: main 2n+1`, L165–169): `thresholdPoly` (with
  `SimpleGraph.IsEqualDegreePathFree` and `SimpleGraph.isEqualDegreePathFree_completeBipartite`).
* Section 2 (`sec: preliminaries`, L177–209): `missingOn`, `missingBetween`,
  `maxDupDegree`, `eq: missing edges`, `eq: sum of degrees lower bound`.
* Section 3 (`thm: Erdős and Gallai`, L214–243, L651–652):
  `two_mul_card_inducedEdgeFinset_le_of_isPathGraphFree`,
  `two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree`, `iso_completeBipartite_of_partition`.

## Formalization notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2605_03825

open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def isEqualDegreePathFree_iff)

/-! ### 1. Polynomial threshold -/

section CorePredicates

/-- An explicit polynomial threshold `(500 * ℓ) ^ 20` on `n`, sufficient so that
`(n : ℝ) ^ (1 / 20 : ℝ) ≥ 500 * ℓ` whenever `n ≥ thresholdPoly ℓ`. -/
def thresholdPoly (ℓ : ℕ) : ℕ :=
  (500 * ℓ) ^ 20

/-- Evaluation formula for `thresholdPoly`. -/
@[simp]
theorem thresholdPoly_eq (ℓ : ℕ) : thresholdPoly ℓ = (500 * ℓ) ^ 20 := by
  dsimp [thresholdPoly]

end CorePredicates

/-! ### 2. Real-power threshold helpers -/

section PowerBounds

/-- If `(M : ℕ) ^ 20 ≤ n`, then `(M : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ)`. -/
theorem nat_le_rpow_inv_twenty {M n : ℕ} (h : M ^ 20 ≤ n) :
    (M : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : (M : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) := by exact_mod_cast h
  have h20 : (0 : ℝ) < (20 : ℝ) := by norm_num
  rw [← Real.rpow_le_rpow_iff hM0 (Real.rpow_nonneg hn0 _) h20, ← Real.rpow_mul hn0]
  norm_num
  exact hpow

/-- Scaling rule `(n : ℝ) ^ (a / 20 : ℝ) = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ a`. -/
theorem rpow_div_twenty_eq {n : ℕ} (a : ℕ) :
    (n : ℝ) ^ ((a : ℝ) / 20) = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ a := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [show (a : ℝ) / 20 = (1 / 20 : ℝ) * a by ring, Real.rpow_mul_natCast hn0]

/-- Lower bound on `(n : ℝ) ^ (a / 20 : ℝ)` from `M ^ 20 ≤ n`. -/
theorem pow_le_rpow_div_twenty {M n : ℕ} (a : ℕ) (h : M ^ 20 ≤ n) :
    (M : ℝ) ^ a ≤ (n : ℝ) ^ ((a : ℝ) / 20) := by
  rw [rpow_div_twenty_eq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg M) (nat_le_rpow_inv_twenty h) a

/-- Product identity `(n : ℝ) ^ (a / 20) * (n : ℝ) ^ (b / 20) = (n : ℝ) ^ ((a + b : ℕ) / 20)`. -/
theorem rpow_div_twenty_mul {n : ℕ} (a b : ℕ) :
    (n : ℝ) ^ ((a : ℝ) / 20) * (n : ℝ) ^ ((b : ℝ) / 20) =
      (n : ℝ) ^ (((a + b : ℕ) : ℝ) / 20) := by
  rw [rpow_div_twenty_eq a, rpow_div_twenty_eq b, rpow_div_twenty_eq (a + b), ← pow_add]

/-- `(n : ℝ) ^ (20 / 20 : ℝ) = n`. -/
theorem rpow_twenty_div_twenty (n : ℕ) : (n : ℝ) ^ ((20 : ℝ) / 20) = (n : ℝ) := by
  norm_num

/-- Square root expressed via `(10 : ℝ) / 20`. -/
theorem sqrt_eq_rpow_ten_div_twenty (n : ℕ) :
    Real.sqrt (n : ℝ) = (n : ℝ) ^ ((10 : ℝ) / 20) := by
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Monotonicity of `(n : ℝ) ^ (a / 20)` in `a` when `1 ≤ n`. -/
theorem rpow_div_twenty_le_of_le {n : ℕ} (hn : 1 ≤ n) {a b : ℕ} (hab : a ≤ b) :
    (n : ℝ) ^ ((a : ℝ) / 20) ≤ (n : ℝ) ^ ((b : ℝ) / 20) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    simpa using nat_le_rpow_inv_twenty (M := 1) (n := n) (by simpa using hn)
  rw [rpow_div_twenty_eq a, rpow_div_twenty_eq b]
  exact pow_le_pow_right₀ h1 hab

end PowerBounds

/-! ### 3. Missing edges, induced edges, and bipartite edges -/

section MissingEdgesBasic

variable {V : Type*} [Fintype V]

/-- The set of missing edges (`Gᶜ.edgeFinset`) with both endpoints in `S`. -/
noncomputable def missingOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (Sym2 V) :=
  by classical exact Gᶜ.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S

/-- Membership in `missingOn`. -/
@[simp]
theorem mem_missingOn_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {e : Sym2 V} :
    e ∈ missingOn G S ↔ e ∈ Gᶜ.edgeSet ∧ ∀ v ∈ e, v ∈ S := by
  classical
  simp [missingOn, SimpleGraph.mem_edgeFinset]

/-- The set of missing edges (`Gᶜ.edgeFinset`) joining a vertex in `S` to a vertex in `T`. -/
noncomputable def missingBetween (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    Finset (Sym2 V) :=
  by classical exact Gᶜ.edgeFinset.filter fun e ↦ ∃ s ∈ S, ∃ t ∈ T, e = s(s, t)

/-- Membership in `missingBetween`. -/
@[simp]
theorem mem_missingBetween_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    {e : Sym2 V} :
    e ∈ missingBetween G S T ↔ e ∈ Gᶜ.edgeSet ∧ ∃ s ∈ S, ∃ t ∈ T, e = s(s, t) := by
  classical
  simp [missingBetween, SimpleGraph.mem_edgeFinset]

/-- Sum of edges in `G` and `Gᶜ` equals `(Fintype.card V).choose 2`. -/
theorem card_edgeFinset_add_card_compl_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsumc := Gᶜ.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, G.degree v + Gᶜ.degree v = Fintype.card V - 1 := fun v ↦ by
    have hlt := G.degree_lt_card_verts v
    rw [SimpleGraph.degree_compl]
    omega
  have htot : 2 * (#G.edgeFinset + #Gᶜ.edgeFinset) = Fintype.card V * (Fintype.card V - 1) := by
    calc 2 * (#G.edgeFinset + #Gᶜ.edgeFinset)
        = 2 * #G.edgeFinset + 2 * #Gᶜ.edgeFinset := by ring
      _ = ∑ v : V, G.degree v + ∑ v : V, Gᶜ.degree v := by rw [← hsum, ← hsumc]
      _ = ∑ v : V, (G.degree v + Gᶜ.degree v) := (Finset.sum_add_distrib).symm
      _ = ∑ _ : V, (Fintype.card V - 1) := Finset.sum_congr rfl fun v _ ↦ hdeg v
      _ = Fintype.card V * (Fintype.card V - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.choose_two_right]
  exact Nat.eq_div_of_mul_eq_left (by decide) (by rw [mul_comm, htot])

/-- Cardinality of `Gᶜ.edgeFinset` equals `Nat.choose |V| 2 - #G.edgeFinset`. -/
theorem card_compl_edgeFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] :
    #Gᶜ.edgeFinset = (Fintype.card V).choose 2 - #G.edgeFinset := by
  have h := card_edgeFinset_add_card_compl_edgeFinset G
  omega

/-- For a graph on `2n + 1` vertices with at least `n^2 + n` edges, `|M| ≤ n^2`. -/
theorem card_compl_edgeFinset_le_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {n : ℕ} (hV : Fintype.card V = 2 * n + 1)
    (hE : n ^ 2 + n ≤ #G.edgeFinset) :
    #Gᶜ.edgeFinset ≤ n ^ 2 := by
  rw [card_compl_edgeFinset_eq, hV]
  have hch : (2 * n + 1).choose 2 = n * (2 * n + 1) := by
    rw [Nat.choose_two_right, show (2 * n + 1 - 1) = 2 * n by omega,
      show (2 * n + 1) * (2 * n) = (n * (2 * n + 1)) * 2 by ring, Nat.mul_div_cancel _ (by decide)]
  rw [hch]
  have hid : n * (2 * n + 1) = n ^ 2 + (n ^ 2 + n) := by ring
  omega

/-- Every `missingOn G S` is a subset of `Gᶜ.edgeFinset`. -/
theorem missingOn_subset_compl_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (S : Finset V) :
    missingOn G S ⊆ Gᶜ.edgeFinset := by
  intro e he
  rw [mem_missingOn_iff] at he
  exact SimpleGraph.mem_edgeFinset.mpr he.1

/-- Every `missingBetween G S T` is a subset of `Gᶜ.edgeFinset`. -/
theorem missingBetween_subset_compl_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (S T : Finset V) :
    missingBetween G S T ⊆ Gᶜ.edgeFinset := by
  intro e he
  rw [mem_missingBetween_iff] at he
  exact SimpleGraph.mem_edgeFinset.mpr he.1

end MissingEdgesBasic

section MissingEdgesDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Induced edge finset of `G` on `S`: pairs in `G.edgeFinset` with both endpoints in `S`. -/
def inducedEdgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S

/-- Definitional expansion of `inducedEdgeFinset`. -/
theorem inducedEdgeFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeFinset G S = G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S := by
  dsimp [inducedEdgeFinset]

/-- Membership in `inducedEdgeFinset`. -/
@[simp]
theorem mem_inducedEdgeFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {e : Sym2 V} :
    e ∈ inducedEdgeFinset G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  simp [inducedEdgeFinset]

/-- Bipartite edge finset between disjoint `S` and `T` in `G`. -/
def bipartiteEdgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ s ∈ S, ∃ t ∈ T, e = s(s, t)

/-- Definitional expansion of `bipartiteEdgeFinset`. -/
theorem bipartiteEdgeFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    bipartiteEdgeFinset G S T = G.edgeFinset.filter fun e ↦ ∃ s ∈ S, ∃ t ∈ T, e = s(s, t) := by
  dsimp [bipartiteEdgeFinset]

/-- Membership in `bipartiteEdgeFinset`. -/
@[simp]
theorem mem_bipartiteEdgeFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    {e : Sym2 V} :
    e ∈ bipartiteEdgeFinset G S T ↔
      e ∈ G.edgeFinset ∧ ∃ s ∈ S, ∃ t ∈ T, e = s(s, t) := by
  simp [bipartiteEdgeFinset]

/-- Exact bijection between `inducedEdgeFinset G S` and `(G.induce (S : Set V)).edgeFinset`. -/
theorem card_inducedEdgeFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(inducedEdgeFinset G S) = #(G.induce (S : Set V)).edgeFinset := by
  classical
  let f : S ↪ V := Function.Embedding.subtype _
  have him : (inducedEdgeFinset G S) =
      (G.induce (S : Set V)).edgeFinset.map f.sym2Map := by
    ext e
    simp only [mem_inducedEdgeFinset_iff, SimpleGraph.mem_edgeFinset,
      Finset.mem_map, Function.Embedding.sym2Map_apply]
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · rintro ⟨hab, hmem⟩
        have ha : a ∈ S := hmem a (Sym2.mem_mk_left a b)
        have hb : b ∈ S := hmem b (Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        exact hab
      · rintro ⟨e', he', he⟩
        induction e' using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk] at he
          rw [← he]
          refine ⟨he', fun v hv ↦ ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.prop _
  rw [him, Finset.card_map]

/-- Exact sum identity inside `S`: `#(inducedEdgeFinset G S) + #(missingOn G S) = (#S).choose 2`. -/
theorem card_inducedEdgeFinset_add_card_missingOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    #(inducedEdgeFinset G S) + #(missingOn G S) = (#S).choose 2 := by
  classical
  have h1 := card_inducedEdgeFinset_eq G S
  have h2 : #(missingOn G S) = #((G.induce (S : Set V))ᶜ).edgeFinset := by
    let f : S ↪ V := Function.Embedding.subtype _
    have him : missingOn G S = ((G.induce (S : Set V))ᶜ).edgeFinset.map f.sym2Map := by
      ext e
      simp only [mem_missingOn_iff, SimpleGraph.mem_edgeFinset,
        Finset.mem_map, Function.Embedding.sym2Map_apply]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨⟨hne, hnadj⟩, hmem⟩
          have ha : a ∈ S := hmem a (Sym2.mem_mk_left a b)
          have hb : b ∈ S := hmem b (Sym2.mem_mk_right a b)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨fun h ↦ hne (congrArg Subtype.val h), hnadj⟩, rfl⟩
        · rintro ⟨e', he', he⟩
          induction e' using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk] at he
            rw [← he]
            refine ⟨⟨fun h ↦ he'.1 (Subtype.ext h), he'.2⟩, fun v hv ↦ ?_⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.prop _
    rw [him, Finset.card_map]
  rw [h1, h2, card_edgeFinset_add_card_compl_edgeFinset]
  simp

/-- Upper bound `#(inducedEdgeFinset G S) ≤ (#S).choose 2`. -/
theorem card_inducedEdgeFinset_le_choose_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    #(inducedEdgeFinset G S) ≤ (#S).choose 2 := by
  have h := card_inducedEdgeFinset_add_card_missingOn G S
  omega

/-- Exact bipartite identity between disjoint `S` and `T`:
`#(bipartiteEdgeFinset G S T) + #(missingBetween G S T) = #S * #T`. -/
theorem card_bipartiteEdgeFinset_add_card_missingBetween (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hdisj : Disjoint S T) :
    #(bipartiteEdgeFinset G S T) + #(missingBetween G S T) = #S * #T := by
  classical
  let f : S × T → Sym2 V := fun p ↦ s(p.1.1, p.2.1)
  have hf_inj : Function.Injective f := by
    intro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    simp only [f, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · exfalso
      exact Finset.disjoint_left.mp hdisj ha₁ (ha ▸ hb₂)
  have hpart :
      (Finset.univ.image f : Finset (Sym2 V)).filter (fun e ↦ e ∈ G.edgeFinset) =
        bipartiteEdgeFinset G S T ∧
      (Finset.univ.image f : Finset (Sym2 V)).filter (fun e ↦ e ∉ G.edgeFinset) =
        missingBetween G S T := by
    constructor
    · ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
        Subtype.exists, mem_bipartiteEdgeFinset_iff, f]
      constructor
      · rintro ⟨⟨a, ha, b, hb, rfl⟩, he⟩
        exact ⟨he, a, ha, b, hb, rfl⟩
      · rintro ⟨he, a, ha, b, hb, rfl⟩
        exact ⟨⟨a, ha, b, hb, rfl⟩, he⟩
    · ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
        Subtype.exists, mem_missingBetween_iff, SimpleGraph.mem_edgeFinset, f]
      constructor
      · rintro ⟨⟨a, ha, b, hb, rfl⟩, hn⟩
        have hne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
        refine ⟨?_, a, ha, b, hb, rfl⟩
        change Gᶜ.Adj a b
        exact ⟨hne, fun h ↦ hn h⟩
      · rintro ⟨he, a, ha, b, hb, rfl⟩
        exact ⟨⟨a, ha, b, hb, rfl⟩, fun h ↦ (he.2 h)⟩
  have huniv := Finset.card_filter_add_card_filter_not (s := Finset.univ.image f)
    (p := fun e ↦ e ∈ G.edgeFinset)
  rw [hpart.1, hpart.2, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at huniv
  exact huniv

/-- Upper bound `#(bipartiteEdgeFinset G S T) ≤ #S * #T` for disjoint `S, T`. -/
theorem card_bipartiteEdgeFinset_le_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hdisj : Disjoint S T) :
    #(bipartiteEdgeFinset G S T) ≤ #S * #T := by
  have h := card_bipartiteEdgeFinset_add_card_missingBetween G hdisj
  omega

/-- Erdős–Gallai bound on `inducedEdgeFinset G S`: if `G.induce (S : Set V)` has no path of
length `k` (`1 ≤ k`), then `2 * #(inducedEdgeFinset G S) ≤ (k - 1) * #S`. -/
theorem two_mul_card_inducedEdgeFinset_le_of_isPathGraphFree (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {k : ℕ} (hk : 1 ≤ k)
    (hfree : (G.induce (S : Set V)).IsPathGraphFree k) :
    2 * #(inducedEdgeFinset G S) ≤ (k - 1) * #S := by
  classical
  rw [card_inducedEdgeFinset_eq]
  simpa [Fintype.card_coe] using hfree.two_mul_card_edgeFinset_le hk

end MissingEdgesDecidable

section BipartiteGraphHelpers

variable {V : Type*}

/-- Bipartite simple graph induced between disjoint finsets `S` and `T`. -/
def bipartiteGraph [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) :
    SimpleGraph ↥(S ∪ T) where
  Adj x y := G.Adj x.1 y.1 ∧ ((x.1 ∈ S ∧ y.1 ∈ T) ∨ (x.1 ∈ T ∧ y.1 ∈ S))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Adjacency characterization for `bipartiteGraph`. -/
@[simp]
theorem bipartiteGraph_adj [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {x y : ↥(S ∪ T)} :
    (bipartiteGraph G S T).Adj x y ↔
      G.Adj x.1 y.1 ∧ ((x.1 ∈ S ∧ y.1 ∈ T) ∨ (x.1 ∈ T ∧ y.1 ∈ S)) := by
  dsimp [bipartiteGraph]
  rfl

/-- Exact edge-count match between `bipartiteEdgeFinset G S T` and
`(bipartiteGraph G S T).edgeFinset` for disjoint `S` and `T`. -/
theorem card_bipartiteEdgeFinset_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} [Fintype (bipartiteGraph G S T).edgeSet] :
    #(bipartiteEdgeFinset G S T) = #(bipartiteGraph G S T).edgeFinset := by
  classical
  let f : ↥(S ∪ T) ↪ V := Function.Embedding.subtype _
  have him : bipartiteEdgeFinset G S T = (bipartiteGraph G S T).edgeFinset.map f.sym2Map := by
    ext e
    simp only [mem_bipartiteEdgeFinset_iff, SimpleGraph.mem_edgeFinset,
      Finset.mem_map, Function.Embedding.sym2Map_apply]
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · rintro ⟨hab, s, hs, t, ht, heq⟩
        have hmemA : a ∈ S ∪ T := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_union_left _ hs
          · exact Finset.mem_union_right _ ht
        have hmemB : b ∈ S ∪ T := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_union_right _ ht
          · exact Finset.mem_union_left _ hs
        refine ⟨s(⟨a, hmemA⟩, ⟨b, hmemB⟩), ⟨hab, ?_⟩, rfl⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hs, ht⟩
        · exact Or.inr ⟨ht, hs⟩
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk] at heq
          rw [← heq]
          change (bipartiteGraph G S T).Adj x y at he'
          rw [bipartiteGraph_adj] at he'
          rcases he'.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact ⟨he'.1, x.1, hx, y.1, hy, rfl⟩
          · exact ⟨he'.1, y.1, hy, x.1, hx, Sym2.eq_swap⟩
  rw [him, Finset.card_map]

/-- Erdős–Gallai bound on `bipartiteEdgeFinset G S T` when `bipartiteGraph G S T` is
`IsPathGraphFree k` (`1 ≤ k`). -/
theorem two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T)
    {k : ℕ} (hk : 1 ≤ k) (hfree : (bipartiteGraph G S T).IsPathGraphFree k) :
    2 * #(bipartiteEdgeFinset G S T) ≤ (k - 1) * (#S + #T) := by
  classical
  rw [card_bipartiteEdgeFinset_eq]
  have h := hfree.two_mul_card_edgeFinset_le hk
  rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj] at h
  exact h

/-- A walk in `G.induce S` maps injectively into `G` preserving `IsPath` and endpoints in `S`. -/
theorem exists_walk_in_graph_of_induce_walk {G : SimpleGraph V} {S : Set V}
    {x y : S} (p : (G.induce S).Walk x y) (hp : p.IsPath) :
    ∃ q : G.Walk x.1 y.1, q.IsPath ∧ q.length = p.length ∧ ∀ z ∈ q.support, z ∈ S := by
  refine ⟨p.map (SimpleGraph.Embedding.induce S).toHom, hp.map Subtype.val_injective,
    SimpleGraph.Walk.length_map _ _, fun z hz ↦ ?_⟩
  change z ∈ (p.map (SimpleGraph.Embedding.induce S).toHom).support at hz
  rw [SimpleGraph.Walk.support_map] at hz
  rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
  exact w.2

/-- A walk in `bipartiteGraph G S T` maps to a path in `G` whose alternating parity places one
endpoint in `S` and the other in `T` whenever its length is odd. -/
theorem exists_walk_in_graph_of_bipartite_walk [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {x y : ↥(S ∪ T)} (p : (bipartiteGraph G S T).Walk x y) (hp : p.IsPath)
    (hdisj : Disjoint S T) (hodd : Odd p.length) :
    ∃ q : G.Walk x.1 y.1, q.IsPath ∧ q.length = p.length ∧
      (∀ z ∈ q.support, z ∈ S ∪ T) ∧
      ((x.1 ∈ S ∧ y.1 ∈ T) ∨ (x.1 ∈ T ∧ y.1 ∈ S)) := by
  let hom : bipartiteGraph G S T →g G :=
    { toFun := Subtype.val
      map_rel' := fun h ↦ h.1 }
  have hp' : (p.map hom).IsPath := hp.map Subtype.val_injective
  have hpart : ∀ {u v : ↥(S ∪ T)} (w : (bipartiteGraph G S T).Walk u v),
      (Odd w.length → (u.1 ∈ S ∧ v.1 ∈ T) ∨ (u.1 ∈ T ∧ v.1 ∈ S)) ∧
      (Even w.length → (u.1 ∈ S ∧ v.1 ∈ S) ∨ (u.1 ∈ T ∧ v.1 ∈ T)) := by
    intro u v w
    induction w with
    | nil =>
      refine ⟨fun ho ↦ by simp at ho, fun _ ↦ ?_⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ‹↥(S ∪ T)›.2) with hu | hu
      · exact Or.inl ⟨hu, hu⟩
      · exact Or.inr ⟨hu, hu⟩
    | @cons a b c hab w ih =>
      have hab_st := (bipartiteGraph_adj.mp hab).2
      rcases ih with ⟨ih_odd, ih_even⟩
      constructor
      · intro ho
        have hev : Even w.length := by
          rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one] at ho
          exact Nat.not_odd_iff_even.mp ho
        rcases ih_even hev with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · rcases hab_st with ⟨haS, hbT⟩ | ⟨haT, hbS⟩
          · exact absurd hbT (Finset.disjoint_left.mp hdisj hb)
          · exact Or.inr ⟨haT, hc⟩
        · rcases hab_st with ⟨haS, hbT⟩ | ⟨haT, hbS⟩
          · exact Or.inl ⟨haS, hc⟩
          · exact absurd hb (Finset.disjoint_left.mp hdisj hbS)
      · intro hev
        have ho : Odd w.length := by
          rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, Nat.not_even_iff_odd] at hev
          exact hev
        rcases ih_odd ho with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · rcases hab_st with ⟨haS, hbT⟩ | ⟨haT, hbS⟩
          · exact absurd hbT (Finset.disjoint_left.mp hdisj hb)
          · exact Or.inr ⟨haT, hc⟩
        · rcases hab_st with ⟨haS, hbT⟩ | ⟨haT, hbS⟩
          · exact Or.inl ⟨haS, hc⟩
          · exact absurd hb (Finset.disjoint_left.mp hdisj hbS)
  refine ⟨p.map hom, hp', SimpleGraph.Walk.length_map _ _, fun z hz ↦ ?_, (hpart p).1 hodd⟩
  rw [SimpleGraph.Walk.support_map] at hz
  rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
  exact Finset.mem_coe.mp w.2

end BipartiteGraphHelpers

/-! ### 4. Largest repeated degree, degree-sum pigeonhole, and `K_{n,n+1}` characterization -/

section DegreePigeonhole

variable {V : Type*} [Fintype V]

/-- The set of degrees appearing at least twice in `G`. -/
def dupDegrees (G : SimpleGraph V) [DecidableRel G.Adj] : Finset ℕ :=
  (Finset.range (Fintype.card V)).filter fun d ↦
    2 ≤ (Finset.univ.filter fun v : V ↦ G.degree v = d).card

/-- Definitional expansion of `dupDegrees`. -/
theorem dupDegrees_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    dupDegrees G = (Finset.range (Fintype.card V)).filter fun d ↦
      2 ≤ (Finset.univ.filter fun v : V ↦ G.degree v = d).card := by
  dsimp [dupDegrees]

/-- Membership in `dupDegrees`. -/
@[simp]
theorem mem_dupDegrees_iff {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} :
    d ∈ dupDegrees G ↔ d < Fintype.card V ∧
      2 ≤ (Finset.univ.filter fun v : V ↦ G.degree v = d).card := by
  simp [dupDegrees]

/-- On `2n + 1` vertices (`1 ≤ n`), `dupDegrees G` is nonempty because degree `0` and degree `2n`
cannot coexist in a simple graph. -/
theorem dupDegrees_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 1 ≤ n) (hV : Fintype.card V = 2 * n + 1) :
    (dupDegrees G).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hle1 : ∀ d < Fintype.card V, (Finset.univ.filter fun v : V ↦ G.degree v = d).card ≤ 1 := by
    intro d hd
    by_contra h2
    have hmem : d ∈ dupDegrees G := mem_dupDegrees_iff.mpr ⟨hd, by omega⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty d hmem
  let degFn : V → ℕ := fun v ↦ G.degree v
  have hbij : (Finset.univ.image degFn).card = Fintype.card V := by
    have hinj : ∀ u v : V, degFn u = degFn v → u = v := by
      intro u v huv
      by_contra hne
      have hsub : {u, v} ⊆ Finset.univ.filter fun w : V ↦ G.degree w = degFn u := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · simp [degFn]
        · rw [Finset.mem_singleton] at hw
          subst hw
          simp [degFn, huv]
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at h2
      have h1 := hle1 (G.degree u) (G.degree_lt_card_verts u)
      dsimp only [degFn] at h2
      omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have him_sub : Finset.univ.image degFn ⊆ Finset.range (Fintype.card V) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨v, _, rfl⟩
    exact Finset.mem_range.mpr (G.degree_lt_card_verts v)
  have him_eq : Finset.univ.image degFn = Finset.range (Fintype.card V) :=
    Finset.eq_of_subset_of_card_le him_sub (by rw [hbij, Finset.card_range])
  have h0_mem : 0 ∈ Finset.univ.image degFn := by
    rw [him_eq, Finset.mem_range, hV]
    omega
  have htop_mem : 2 * n ∈ Finset.univ.image degFn := by
    rw [him_eq, Finset.mem_range, hV]
    omega
  rcases Finset.mem_image.mp h0_mem with ⟨v₀, _, hv₀⟩
  rcases Finset.mem_image.mp htop_mem with ⟨v₁, _, hv₁⟩
  have hv₀' : G.degree v₀ = 0 := hv₀
  have hv₁' : G.degree v₁ = 2 * n := hv₁
  have hadj : G.Adj v₁ v₀ := by
    have hsub : G.neighborFinset v₁ = Finset.univ.erase v₁ :=
      Finset.eq_of_subset_of_card_le (fun w hw ↦ Finset.mem_erase.mpr
        ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp hw).ne', Finset.mem_univ _⟩)
        (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV,
            SimpleGraph.card_neighborFinset_eq_degree, hv₁']
          omega)
    have hv₀_ne : v₀ ≠ v₁ := by
      intro h
      subst h
      omega
    have hv₀_mem : v₀ ∈ G.neighborFinset v₁ := by
      rw [hsub]
      exact Finset.mem_erase.mpr ⟨hv₀_ne, Finset.mem_univ _⟩
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp hv₀_mem
  have hv₀_pos : 0 < G.degree v₀ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v₁, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm⟩
  omega

/-- Largest degree appearing at least twice in `G`. -/
def maxDupDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  if h : (dupDegrees G).Nonempty then (dupDegrees G).max' h else 0

/-- Definitional expansion of `maxDupDegree`. -/
theorem maxDupDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDupDegree G = if h : (dupDegrees G).Nonempty then (dupDegrees G).max' h else 0 := by
  dsimp [maxDupDegree]

/-- On `2n + 1` vertices (`1 ≤ n`), there exist two distinct vertices of degree `maxDupDegree G`,
and every degree strictly greater than `maxDupDegree G` occurs at most once. -/
theorem exists_two_eq_maxDupDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 1 ≤ n) (hV : Fintype.card V = 2 * n + 1) :
    (∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.degree u₁ = maxDupDegree G ∧ G.degree u₂ = maxDupDegree G) ∧
      ∀ d : ℕ, maxDupDegree G < d →
        (Finset.univ.filter fun v : V ↦ G.degree v = d).card ≤ 1 := by
  have hne : (dupDegrees G).Nonempty := dupDegrees_nonempty hn hV
  have hmax_mem : maxDupDegree G ∈ dupDegrees G := by
    rw [maxDupDegree_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.max'_mem _ hne
  have h2 := (mem_dupDegrees_iff.mp hmax_mem).2
  have h1lt : 1 < (Finset.univ.filter fun v : V ↦ G.degree v = maxDupDegree G).card := by
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp h1lt
  refine ⟨⟨u₁, u₂, hne12, (Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2⟩, ?_⟩
  intro d hd
  by_contra hnot
  by_cases hdlt : d < Fintype.card V
  · have hmem : d ∈ dupDegrees G := mem_dupDegrees_iff.mpr ⟨hdlt, by omega⟩
    have hle : d ≤ (dupDegrees G).max' hne := Finset.le_max' _ d hmem
    rw [maxDupDegree_def, dite_eq_left_of_eq_true (eq_true hne)] at hd
    omega
  · have hemp : (Finset.univ.filter fun v : V ↦ G.degree v = d).card = 0 := by
      rw [Finset.card_filter_eq_zero_iff]
      intro v _ hdeg
      exact hdlt (hdeg ▸ G.degree_lt_card_verts v)
    omega

end DegreePigeonhole

section SumAndBipartite

/-- Upper bound on the sum of `f v` over a finset `S` when `f v ≤ M` on `S` and every value
strictly greater than `t` occurs at most `m` times in `S`. -/
theorem sum_le_of_card_fiber_le {V : Type*} (S : Finset V) (f : V → ℕ) {t M m : ℕ}
    (hM : ∀ v ∈ S, f v ≤ M)
    (hm : ∀ k : ℕ, t < k → k ≤ M → (S.filter fun v ↦ f v = k).card ≤ m) :
    ∑ v ∈ S, f v ≤ t * S.card + m * ∑ k ∈ Finset.Ioc t M, (k - t) := by
  classical
  have hdecomp : ∀ v ∈ S, f v ≤ t + (f v - t) := fun v _ ↦ by omega
  calc ∑ v ∈ S, f v
      ≤ ∑ v ∈ S, (t + (f v - t)) := Finset.sum_le_sum hdecomp
    _ = t * S.card + ∑ v ∈ S, (f v - t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = t * S.card + ∑ v ∈ S.filter (fun v ↦ t < f v), (f v - t) := by
        congr 1
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro v hv hnot
        simp only [Finset.mem_filter, not_and, not_lt] at hnot
        have hle := hnot hv
        omega
    _ = t * S.card + ∑ k ∈ Finset.Ioc t M,
          ∑ _ ∈ (S.filter fun v ↦ f v = k), (k - t) := by
        congr 1
        have hfib := Finset.sum_fiberwise_of_maps_to (s := S.filter fun v ↦ t < f v)
          (g := f) (t := Finset.Ioc t M) (f := fun v ↦ f v - t) (fun v hv ↦ by
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hv ⊢
            exact ⟨hv.2, hM v hv.1⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hfil : (S.filter fun v ↦ t < f v).filter (fun v ↦ f v = k) =
            S.filter (fun v ↦ f v = k) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
          exact ⟨fun ⟨⟨hvS, _⟩, hfv⟩ ↦ ⟨hvS, hfv⟩, fun ⟨hvS, hfv⟩ ↦ ⟨⟨hvS, hfv ▸ hk.1⟩, hfv⟩⟩
        rw [hfil]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        exact congrArg (· - t) (Finset.mem_filter.mp hv).2
    _ ≤ t * S.card + m * ∑ k ∈ Finset.Ioc t M, (k - t) := by
        refine Nat.add_le_add_left ?_ _
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.sum_const, smul_eq_mul]
        rw [Finset.mem_Ioc] at hk
        exact Nat.mul_le_mul_right _ (hm k hk.1 hk.2)

/-- Arithmetic sum over `Finset.Ioc t M` of `k - t`: equals `(M - t) * (M - t + 1) / 2`. -/
theorem two_mul_sum_Ioc_sub (t M : ℕ) :
    2 * ∑ k ∈ Finset.Ioc t M, (k - t) = (M - t) * (M - t + 1) := by
  by_cases h : t ≤ M
  · have hbij : ∑ k ∈ Finset.Ioc t M, (k - t) = ∑ j ∈ Finset.range (M - t + 1), j := by
      have hsub : Finset.Ico (t + 1) (M + 1) = Finset.Ioc t M := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_Ioc]
        omega
      rw [← hsub]
      calc ∑ k ∈ Finset.Ico (t + 1) (M + 1), (k - t)
          = ∑ j ∈ Finset.Ico 1 (M - t + 1), j := by
              refine Finset.sum_bij (fun k _ ↦ k - t) (fun k hk ↦ ?_)
                (fun a ha b hb hab ↦ ?_) (fun j hj ↦ ?_) (fun k _ ↦ rfl)
              · rw [Finset.mem_Ico] at hk ⊢
                omega
              · rw [Finset.mem_Ico] at ha hb
                omega
              · rw [Finset.mem_Ico] at hj
                exact ⟨t + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        _ = 0 + ∑ j ∈ Finset.Ico 1 (M - t + 1), j := by ring
        _ = ∑ j ∈ Finset.range (M - t + 1), j := by
              have hrange : Finset.range (M - t + 1) = insert 0 (Finset.Ico 1 (M - t + 1)) := by
                ext j
                simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
                omega
              rw [hrange, Finset.sum_insert (by simp)]
    rw [hbij, mul_comm, Finset.sum_range_id_mul_two]
    have hid : M - t + 1 - 1 = M - t := by omega
    rw [hid, mul_comm]
  · have hI : Finset.Ioc t M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hI, Finset.sum_empty]
    have hmt : M - t = 0 := by omega
    simp [hmt]

/-- Isomorphism characterization of `completeBipartiteGraph (Fin n) (Fin (n + 1))` from a
complete bipartite partition `(X, Y)` of `V` with `#X = n` and `#Y = n + 1`. -/
theorem iso_completeBipartite_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} {n : ℕ}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ)
    (hX : #X = n) (hY : #Y = n + 1)
    (hXX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ G.Adj x₁ x₂)
    (hYY : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ G.Adj y₁ y₂)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1))) := by
  have eX : X ≃ Fin n := (Fintype.equivFinOfCardEq (by simp [hX]))
  have eY : Y ≃ Fin (n + 1) := (Fintype.equivFinOfCardEq (by simp [hY]))
  let toFun : V → Fin n ⊕ Fin (n + 1) := fun v ↦
    if hv : v ∈ X then Sum.inl (eX ⟨v, hv⟩)
    else Sum.inr (eY ⟨v, (Finset.mem_union.mp (huniv ▸ Finset.mem_univ v)).resolve_left hv⟩)
  let invFun : Fin n ⊕ Fin (n + 1) → V := fun s ↦
    match s with
    | Sum.inl i => (eX.symm i).1
    | Sum.inr j => (eY.symm j).1
  refine ⟨⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩⟩
  · intro v
    by_cases hv : v ∈ X
    · simp [toFun, invFun, hv]
    · simp [toFun, invFun, hv]
  · rintro (i | j)
    · simp [toFun, invFun]
    · have hjY : (eY.symm j).1 ∈ Y := (eY.symm j).2
      have hjX : (eY.symm j).1 ∉ X := fun h ↦ Finset.disjoint_left.mp hdisj h hjY
      simp [toFun, invFun, hjX]
  · intro u v
    dsimp only [Equiv.coe_fn_mk]
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · simp [toFun, hu, hv, hXX u hu v hv]
    · have hvY : v ∈ Y := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ v)).resolve_left hv
      simp [toFun, hu, hv, hXY u hu v hvY]
    · have huY : u ∈ Y := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_left hu
      simp [toFun, hu, hv, (hXY v hv u huY).symm]
    · have huY : u ∈ Y := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_left hu
      have hvY : v ∈ Y := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ v)).resolve_left hv
      simp [toFun, hu, hv, hYY u huY v hvY]

end SumAndBipartite

end Papers.arxiv_2605_03825
