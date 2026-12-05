module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Xiangxiang Nie, Simón Piga,
   Bjarne Schülke, "Upper bounds on the running time of bootstrap percolation",
   arXiv:2604.22630v1, https://arxiv.org/abs/2604.22630. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStoneSimonovits
public import Papers.arxiv_2604_22630.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph Bootstrap Percolation Corollaries (Theorems 1.1 and 1.2)

This module deduces the simple-graph consequences of Theorem 1.3 (`thm:main`) in
*Upper bounds on the running time of bootstrap percolation* (`arXiv:2604.22630v1`):

1. **Theorem 1.2 (`thm:graphs`, `maxBootstrapTime_graph_le_chromaticNumber_add_eps`)**:
   for every finite simple graph `F`, every edge `e ∈ F.edgeSet` with `2 ≤ χ(F - e)` (so the
   denominator `χ(F - e) - 1` is nonzero), and every `ε > 0`,
   `M_F(n) ≤ ((χ(F - e) - 2) / (χ(F - e) - 1) + ε) * n.choose 2` for all sufficiently large `n`.
2. **One-edge complement** (`maxBootstrapTime_graph_le_one_of_deleteEdges_eq_bot`,
   `maxBootstrapTime_graph_le_eps_of_chromaticNumber_le_one`): when `F - e` is edgeless
   (`χ(F - e) ≤ 1`), `M_F(n) ≤ 1` for every `n`, hence `M_F(n) ≤ ε * n.choose 2` for large `n`.
3. **Theorem 1.1 (`cor:graphcliques`, `maxBootstrapTime_completeGraph_le`)**:
   deduced directly from Theorem 1.2 — for every `t ≥ 3` and `ε > 0`,
   `M_{K_t}(n) ≤ ((t - 3) / (t - 2) + ε) * n.choose 2` for all sufficiently large `n`.
4. **Non-vacuity and sharpness witnesses**: concrete evaluations on `K_5`, `K_4`, and `K_4^{(3)}`,
   plus a `7`-vertex, `4`-step `K_4^{(3)}` process (`exists_stepFiber_typeOne_gt_pow`) with
   `#ℱ_1^4 = 2 > 1 = 7 ^ (4 - (3 + 1))`.

All declarations in this file rely only on standard Lean axioms.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2604_22630

/-! ### 1. Theorem 1.2: Chromatic-Number Upper Bound for Graphs -/

/-- **Theorem 1.2 (`arXiv:2604.22630v1`, Introduction)**:
for every finite simple graph `F`, every edge `e ∈ F.edgeSet` with
`2 ≤ (F.deleteEdges {e}).chromaticNumber` (ensuring the denominator `χ(F - e) - 1` is nonzero),
and every `ε > 0`, there exists `n₀ : ℕ` such that
`M_F(n) ≤ (((χ(F - e) - 2) / (χ(F - e) - 1)) + ε) * n.choose 2` for all `n ≥ n₀`. -/
theorem maxBootstrapTime_graph_le_chromaticNumber_add_eps {W : Type*} [Finite W]
    (F : SimpleGraph W) {e : Sym2 W} (he : e ∈ F.edgeSet)
    (hχ : 2 ≤ (F.deleteEdges {e}).chromaticNumber)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (SimpleGraph.maxBootstrapTime F n : ℝ) ≤
        ((((F.deleteEdges {e}).chromaticNumber.toNat : ℝ) - 2) /
          (((F.deleteEdges {e}).chromaticNumber.toNat : ℝ) - 1) + ε) *
          (n.choose 2 : ℝ) := by
  classical
  have := Fintype.ofFinite W
  have := Classical.decRel F.Adj
  induction e using Sym2.ind with
  | _ u v =>
    have huv : F.Adj u v := he
    have he_hg : ({u, v} : Finset W) ∈ F.toUniformHypergraph.edges :=
      SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr huv
    obtain ⟨n₀, hn₀⟩ := maxBootstrapTime_le_turanDensity_eraseEdge_add_eps
      (k := 2) le_rfl F.toUniformHypergraph he_hg hε
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hbound := hn₀ n hn
    rw [← SimpleGraph.maxBootstrapTime_toUniformHypergraph F n,
      ← SimpleGraph.toUniformHypergraph_deleteEdges_singleton F u v,
      SimpleGraph.singleTuranDensity_toUniformHypergraph,
      SimpleGraph.turanDensity_eq_chromaticNumber_sub_div hχ] at hbound
    exact hbound

/-- Companion one-edge bound: if `e ∈ F.edgeSet` is the unique edge of `F` (so
`F.deleteEdges {e} = ⊥`), then `SimpleGraph.maxBootstrapTime F n ≤ 1` for every `n : ℕ`. -/
theorem maxBootstrapTime_graph_le_one_of_deleteEdges_eq_bot {W : Type*} [Finite W]
    (F : SimpleGraph W) {e : Sym2 W} (he : e ∈ F.edgeSet)
    (hbot : F.deleteEdges {e} = ⊥) (n : ℕ) :
    SimpleGraph.maxBootstrapTime F n ≤ 1 := by
  classical
  have := Fintype.ofFinite W
  have := Classical.decRel F.Adj
  induction e using Sym2.ind with
  | _ u v =>
    have huv : F.Adj u v := he
    have he_hg : ({u, v} : Finset W) ∈ F.toUniformHypergraph.edges :=
      SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr huv
    have hcard_er : #(F.toUniformHypergraph.eraseEdge {u, v}).edges = 0 := by
      rw [← SimpleGraph.toUniformHypergraph_deleteEdges_singleton F u v,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      rcases Finset.card_eq_two.mp
        ((F.deleteEdges {s(u, v)}).toUniformHypergraph.edge_card d hd) with ⟨x, y, -, rfl⟩
      have hadj : (F.deleteEdges {s(u, v)}).Adj x y :=
        SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hd
      rw [hbot] at hadj
      exact hadj
    have hcard_F : #F.toUniformHypergraph.edges ≤ 1 := by
      have hcard_sub := UniformHypergraph.card_edges_eraseEdge_of_mem he_hg
      omega
    rw [SimpleGraph.maxBootstrapTime_toUniformHypergraph F n]
    exact maxBootstrapTime_le_one_of_card_edges_le_one F.toUniformHypergraph hcard_F n

/-- Companion bound when `(F.deleteEdges {e}).chromaticNumber ≤ 1` (i.e., `F` has only the single
edge `e`): for every `ε > 0`, `M_F(n) ≤ ε * n.choose 2` for all sufficiently large `n`. -/
theorem maxBootstrapTime_graph_le_eps_of_chromaticNumber_le_one {W : Type*} [Finite W]
    (F : SimpleGraph W) {e : Sym2 W} (he : e ∈ F.edgeSet)
    (hχ : (F.deleteEdges {e}).chromaticNumber ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (SimpleGraph.maxBootstrapTime F n : ℝ) ≤ ε * (n.choose 2 : ℝ) := by
  have hbot : F.deleteEdges {e} = ⊥ := by
    ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ
    exact C.valid hadj (Subsingleton.elim (C x) (C y))
  refine ⟨max 3 (Nat.ceil (1 / ε) + 1), fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_eps : 1 / ε ≤ (n : ℝ) := by
    have hle : Nat.ceil (1 / ε) ≤ n := by
      have := le_trans (le_max_right _ _) hn
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have h1_le : (1 : ℝ) ≤ ε * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hn_eps (le_of_lt hε)
    rwa [mul_one_div_cancel (ne_of_gt hε)] at this
  have hch : (n : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast choose_ge_self (by omega : 1 ≤ 2) hn3
  have hbt : (SimpleGraph.maxBootstrapTime F n : ℝ) ≤ 1 := by
    exact_mod_cast maxBootstrapTime_graph_le_one_of_deleteEdges_eq_bot F he hbot n
  nlinarith

/-! ### 2. Theorem 1.1: Complete Graph Upper Bound -/

/-- **Theorem 1.1 (`arXiv:2604.22630v1`, Introduction)**:
for every integer `t ≥ 3` and every `ε > 0`, there exists `n₀ : ℕ` such that
`M_{K_t}(n) ≤ ((t - 3) / (t - 2) + ε) * n.choose 2` for all `n ≥ n₀`.

Deduced directly from Theorem 1.2 (`maxBootstrapTime_graph_le_chromaticNumber_add_eps`)
by deleting one edge from `K_t`. -/
theorem maxBootstrapTime_completeGraph_le {t : ℕ} (ht : 3 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (SimpleGraph.maxBootstrapTime (⊤ : SimpleGraph (Fin t)) n : ℝ) ≤
        (((t : ℝ) - 3) / ((t : ℝ) - 2) + ε) * (n.choose 2 : ℝ) := by
  let u : Fin t := ⟨0, by omega⟩
  let v : Fin t := ⟨1, by omega⟩
  have he : s(u, v) ∈ (⊤ : SimpleGraph (Fin t)).edgeSet := by
    change (⊤ : SimpleGraph (Fin t)).Adj u v
    simp [u, v]
  have hχ_eq : ((⊤ : SimpleGraph (Fin t)).deleteEdges {s(u, v)}).chromaticNumber = (t - 1 : ℕ) :=
    SimpleGraph.chromaticNumber_top_deleteEdges_singleton he
  have hχ2 : 2 ≤ ((⊤ : SimpleGraph (Fin t)).deleteEdges {s(u, v)}).chromaticNumber := by
    rw [hχ_eq]
    exact_mod_cast (by omega : 2 ≤ t - 1)
  obtain ⟨n₀, hn₀⟩ := maxBootstrapTime_graph_le_chromaticNumber_add_eps
    (⊤ : SimpleGraph (Fin t)) he hχ2 hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hbound := hn₀ n hn
  rw [hχ_eq, ENat.toNat_natCast, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hbound
  have hrat : ((t : ℝ) - 1 - 2) / ((t : ℝ) - 1 - 1) = ((t : ℝ) - 3) / ((t : ℝ) - 2) := by ring
  rwa [hrat] at hbound

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Theorem 1.1 at `t = 5`:
`M_{K_5}(n) ≤ (2 / 3 + 1 / 10) * n.choose 2` for all sufficiently large `n`. -/
theorem maxBootstrapTime_completeGraph_five_witness :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (SimpleGraph.maxBootstrapTime (⊤ : SimpleGraph (Fin 5)) n : ℝ) ≤
        ((2 : ℝ) / 3 + 1 / 10) * (n.choose 2 : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := maxBootstrapTime_completeGraph_le (t := 5) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h := hn₀ n hn
  norm_num at h ⊢
  exact h

/-- Non-vacuity witness for the Fabian–Morris–Szabó bound (Proposition 1.6 of [FMS:2508], cited in
Section 1) on `K_4`. -/
theorem maxBootstrapTime_completeGraph_four_two_mul_extremalNumber (n : ℕ) :
    SimpleGraph.maxBootstrapTime (⊤ : SimpleGraph (Fin 4)) n ≤
      2 * SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin 4)) := by
  refine maxBootstrapTime_le_two_mul_extremalNumber (⊤ : SimpleGraph (Fin 4)) ?_ n
  have hsub : ({s((0 : Fin 4), 1), s((0 : Fin 4), 2)} : Set (Sym2 (Fin 4))) ⊆
      (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    intro e he
    rcases he with rfl | rfl <;> decide
  have hcard : ({s((0 : Fin 4), 1), s((0 : Fin 4), 2)} : Set (Sym2 (Fin 4))).ncard = 2 := by
    rw [Set.ncard_pair (by decide)]
  exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Non-vacuity witness for Theorem 1.3 on the `3`-uniform complete hypergraph `K_4^{(3)}`. -/
theorem maxBootstrapTime_complete_three_fin4_witness :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ((UniformHypergraph.complete 3 (Fin 4)).maxBootstrapTime n : ℝ) ≤
        (((UniformHypergraph.complete 3 (Fin 4)).eraseEdge {0, 1, 2}).singleTuranDensity +
          1 / 10) * (n.choose 3 : ℝ) := by
  have he : ({0, 1, 2} : Finset (Fin 4)) ∈ (UniformHypergraph.complete 3 (Fin 4)).edges := by
    rw [UniformHypergraph.mem_edges_complete]
    decide
  exact maxBootstrapTime_le_turanDensity_eraseEdge_add_eps (k := 3) (by omega)
    (UniformHypergraph.complete 3 (Fin 4)) he (by norm_num)

/-! ### 4. Step-Fiber Sharpness Witness for the Copy-Counting Multiplicity Factor -/

private def sort3 (x y z : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  let (a, b) := if x ≤ y then (x, y) else (y, x)
  if z ≤ a then (z, a, b)
  else if z ≤ b then (a, z, b)
  else (a, b, z)

private def sym3 (P : Fin 7 → Fin 7 → Fin 7 → Bool) (x y z : Fin 7) : Bool :=
  let (a, b, c) := sort3 x y z
  P a b c

private def step3 (P : Fin 7 → Fin 7 → Fin 7 → Bool) (a b c : Fin 7) : Bool :=
  sym3 P a b c ||
    (a ≠ b && a ≠ c && b ≠ c &&
      (List.finRange 7).any fun d ↦
        d ≠ a && d ≠ b && d ≠ c && sym3 P d a b && sym3 P d a c && sym3 P d b c)

private def p0 : Fin 7 → Fin 7 → Fin 7 → Bool
  | 0, 1, 4 | 0, 2, 4 | 1, 2, 4 | 0, 4, 5 | 1, 4, 5
  | 0, 3, 5 | 1, 3, 5 | 0, 1, 6 | 1, 2, 6 | 0, 3, 6 | 2, 3, 6 => true
  | _, _, _ => false

private def p1 (a b c : Fin 7) : Bool :=
  p0 a b c || (a == 0 && b == 1 && c == 2) || (a == 0 && b == 1 && c == 5)

private def p2 (a b c : Fin 7) : Bool :=
  p1 a b c || (a == 0 && b == 1 && c == 3) || (a == 0 && b == 2 && c == 6)

private def p3 (a b c : Fin 7) : Bool :=
  p2 a b c || (a == 0 && b == 2 && c == 3) || (a == 1 && b == 3 && c == 6)

private def p4 (a b c : Fin 7) : Bool :=
  p3 a b c || (a == 1 && b == 2 && c == 3)

private lemma step3_p0 : ∀ a b c : Fin 7, a < b → b < c → step3 p0 a b c = p1 a b c := by decide
private lemma step3_p1 : ∀ a b c : Fin 7, a < b → b < c → step3 p1 a b c = p2 a b c := by decide
private lemma step3_p2 : ∀ a b c : Fin 7, a < b → b < c → step3 p2 a b c = p3 a b c := by decide
private lemma step3_p3 : ∀ a b c : Fin 7, a < b → b < c → step3 p3 a b c = p4 a b c := by decide
private lemma step3_p4 : ∀ a b c : Fin 7, a < b → b < c → step3 p4 a b c = p4 a b c := by decide

private lemma sort3_of_lt {a b c : Fin 7} (hab : a < b) (hbc : b < c) :
    sort3 a b c = (a, b, c) := by
  have h1 : a ≤ b := le_of_lt hab
  have h2 : ¬ c ≤ a := not_le.mpr (lt_trans hab hbc)
  have h3 : ¬ c ≤ b := not_le.mpr hbc
  simp [sort3, h1, h2, h3]

private lemma sort3_triple_eq : ∀ x y z : Fin 7,
    x ≠ y → x ≠ z → y ≠ z →
    let (a, b, c) := sort3 x y z
    a < b ∧ b < c ∧ ({a, b, c} : Finset (Fin 7)) = {x, y, z} := by
  decide

private lemma eq_triple_of_card_three {e : Finset (Fin 7)} (he : #e = 3) :
    ∃ a b c : Fin 7, a < b ∧ b < c ∧ e = {a, b, c} := by
  rcases Finset.card_eq_three.mp he with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h := sort3_triple_eq x y z hxy hxz hyz
  rcases hEq : sort3 x y z with ⟨a, b, c⟩
  rw [hEq] at h
  exact ⟨a, b, c, h.1, h.2.1, h.2.2.symm⟩

private lemma triple_eq_of_lt {a b c a' b' c' : Fin 7}
    (hab : a < b) (hbc : b < c) (hab' : a' < b') (hbc' : b' < c')
    (hEq : ({a, b, c} : Finset (Fin 7)) = {a', b', c'}) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hmem : ∀ x, x ∈ ({a, b, c} : Finset (Fin 7)) ↔ x ∈ ({a', b', c'} : Finset (Fin 7)) :=
    fun x ↦ by rw [hEq]
  have ha : a = a' ∨ a = b' ∨ a = c' := by simpa using (hmem a).mp (by simp)
  have ha' : a' = a ∨ a' = b ∨ a' = c := by simpa using (hmem a').mpr (by simp)
  have hc : c = a' ∨ c = b' ∨ c = c' := by simpa using (hmem c).mp (by simp)
  have hc' : c' = a ∨ c' = b ∨ c' = c := by simpa using (hmem c').mpr (by simp)
  have hb : b = a' ∨ b = b' ∨ b = c' := by simpa using (hmem b).mp (by simp)
  have ha_eq : a = a' := by omega
  have hc_eq : c = c' := by omega
  have hb_eq : b = b' := by omega
  exact ⟨ha_eq, hb_eq, hc_eq⟩

private noncomputable def mkH (P : Fin 7 → Fin 7 → Fin 7 → Bool) : UniformHypergraph 3 (Fin 7) where
  edges := by
    classical
    exact ((univ : Finset (Fin 7)).powersetCard 3).filter fun e ↦
      ∃ a b c : Fin 7, a < b ∧ b < c ∧ e = {a, b, c} ∧ P a b c = true
  edge_card _ he := by
    classical
    exact (mem_powersetCard.mp (mem_filter.mp he).1).2

private lemma mem_mkH_triple {P : Fin 7 → Fin 7 → Fin 7 → Bool} {a b c : Fin 7}
    (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset (Fin 7)) ∈ (mkH P).edges ↔ P a b c = true := by
  have hcard : #({a, b, c} : Finset (Fin 7)) = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [ne_of_lt hbc]
    · simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc)]
  simp only [mkH, mem_filter, mem_powersetCard, subset_univ, true_and, hcard]
  refine ⟨?_, fun hP ↦ ⟨a, b, c, hab, hbc, rfl, hP⟩⟩
  rintro ⟨a', b', c', hab', hbc', hEq, hP⟩
  obtain ⟨rfl, rfl, rfl⟩ := triple_eq_of_lt hab hbc hab' hbc' hEq
  exact hP

private lemma mem_mkH_sym3 {P : Fin 7 → Fin 7 → Fin 7 → Bool} {x y z : Fin 7}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset (Fin 7)) ∈ (mkH P).edges ↔ sym3 P x y z = true := by
  have h := sort3_triple_eq x y z hxy hxz hyz
  dsimp only [sym3]
  rcases hEq : sort3 x y z with ⟨a, b, c⟩
  rw [hEq] at h
  rw [← h.2.2, mem_mkH_triple h.1 h.2.1]

private lemma bootstrapStep_mkH_eq {P Q : Fin 7 → Fin 7 → Fin 7 → Bool}
    (hPQ : ∀ a b c : Fin 7, a < b → b < c → step3 P a b c = Q a b c) :
    (mkH P).bootstrapStep (UniformHypergraph.complete 3 (Fin 4)) = mkH Q := by
  classical
  apply UniformHypergraph.ext
  ext e
  by_cases he3 : #e = 3
  · obtain ⟨a, b, c, hab, hbc, rfl⟩ := eq_triple_of_card_three he3
    have hab_ne : a ≠ b := ne_of_lt hab
    have hac_ne : a ≠ c := ne_of_lt (lt_trans hab hbc)
    have hbc_ne : b ≠ c := ne_of_lt hbc
    rw [UniformHypergraph.mem_bootstrapStep_edges_iff, mem_mkH_triple hab hbc,
      mem_mkH_triple hab hbc, ← hPQ a b c hab hbc]
    simp only [step3, sym3, sort3_of_lt hab hbc, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨f, hf, φ, hfe, hother⟩
      have hf3 : #f = 3 := UniformHypergraph.mem_edges_complete.mp hf
      have hssub : f ⊂ (univ : Finset (Fin 4)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨subset_univ _, fun hEq ↦ ?_⟩
        have : #(univ : Finset (Fin 4)) = 3 := hEq ▸ hf3
        simp at this
      obtain ⟨u, -, hu⟩ := Finset.exists_of_ssubset hssub
      have hda : φ u ≠ a := fun hEq ↦ by
        have hm : φ u ∈ f.map φ := by rw [hfe, hEq]; simp
        rcases mem_map.mp hm with ⟨u', hu', h⟩
        exact hu (φ.injective h ▸ hu')
      have hdb : φ u ≠ b := fun hEq ↦ by
        have hm : φ u ∈ f.map φ := by rw [hfe, hEq]; simp
        rcases mem_map.mp hm with ⟨u', hu', h⟩
        exact hu (φ.injective h ▸ hu')
      have hdc : φ u ≠ c := fun hEq ↦ by
        have hm : φ u ∈ f.map φ := by rw [hfe, hEq]; simp
        rcases mem_map.mp hm with ⟨u', hu', h⟩
        exact hu (φ.injective h ▸ hu')
      have hsub_mem : ∀ x y : Fin 7, x ∈ ({a, b, c} : Finset (Fin 7)) →
          y ∈ ({a, b, c} : Finset (Fin 7)) → x ≠ y →
          ({φ u, x, y} : Finset (Fin 7)) ∈ (mkH P).edges := by
        intro x y hx hy hxy
        have huniv : insert u f = (univ : Finset (Fin 4)) :=
          Finset.eq_of_subset_of_card_le (subset_univ _)
            (by rw [card_insert_of_notMem hu, hf3]; decide)
        have himg : ({φ u, a, b, c} : Finset (Fin 7)) = (univ : Finset (Fin 4)).map φ := by
          rw [← huniv, map_insert, hfe]
        let t : Finset (Fin 7) := {φ u, x, y}
        have ht_sub : t ⊆ (univ : Finset (Fin 4)).map φ := by
          rw [← himg]
          intro z hz
          simp only [t, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem hx
          · exact mem_insert_of_mem hy
        have hux : φ u ≠ x := by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have huy : φ u ≠ y := by
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        have ht3 : #t = 3 := by
          dsimp only [t]
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hxy]
          · simp [hux, huy]
        let f' : Finset (Fin 4) := (univ : Finset (Fin 4)).filter fun w ↦ φ w ∈ t
        have hf'_map : f'.map φ = t := by
          ext z
          simp only [f', mem_map, mem_filter, mem_univ, true_and]
          refine ⟨fun ⟨w, hw, hEq⟩ ↦ hEq ▸ hw, fun hz ↦ ?_⟩
          rcases mem_map.mp (ht_sub hz) with ⟨w, -, rfl⟩
          exact ⟨w, hz, rfl⟩
        have hf'3 : #f' = 3 := by
          have := card_map φ (s := f')
          rw [hf'_map, ht3] at this
          exact this.symm
        have hf'_ne : f' ≠ f := fun hEq ↦ by
          have hm : φ u ∈ ({a, b, c} : Finset (Fin 7)) := by
            rw [← hfe, ← hEq, hf'_map]
            simp [t]
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact hda h
          · exact hdb h
          · exact hdc h
        change t ∈ (mkH P).edges
        rw [← hf'_map]
        exact hother f' (UniformHypergraph.mem_edges_complete.mpr hf'3) hf'_ne
      refine ⟨⟨⟨hab_ne, hac_ne⟩, hbc_ne⟩, φ u, ⟨⟨⟨⟨⟨hda, hdb⟩, hdc⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · exact (mem_mkH_sym3 hda hdb hab_ne).mp (hsub_mem a b (by simp) (by simp) hab_ne)
      · exact (mem_mkH_sym3 hda hdc hac_ne).mp (hsub_mem a c (by simp) (by simp) hac_ne)
      · exact (mem_mkH_sym3 hdb hdc hbc_ne).mp (hsub_mem b c (by simp) (by simp) hbc_ne)
    · rintro ⟨-, d, ⟨⟨⟨⟨⟨hda, hdb⟩, hdc⟩, hdab⟩, hdac⟩, hdbc⟩⟩
      let φ_fn : Fin 4 → Fin 7
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => b
        | ⟨2, _⟩ => c
        | ⟨3, _⟩ => d
      have hφ_inj : Function.Injective φ_fn := by
        intro i j hEq
        by_contra hne
        fin_cases i <;> fin_cases j <;>
          simp only [φ_fn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hEq hne
        all_goals first | contradiction | exact hda hEq.symm | exact hdb hEq.symm |
          exact hdc hEq.symm | exact hab_ne hEq.symm | exact hac_ne hEq.symm | exact hbc_ne hEq.symm
      let φ : Fin 4 ↪ Fin 7 := ⟨φ_fn, hφ_inj⟩
      have h012 : ({0, 1, 2} : Finset (Fin 4)).map φ = {a, b, c} := by
        ext x
        simp only [mem_map, mem_insert, mem_singleton, φ, Function.Embedding.coeFn_mk]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp [φ_fn]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, Or.inl rfl, rfl⟩
          · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨2, Or.inr (Or.inr rfl), rfl⟩
      refine ⟨{0, 1, 2}, UniformHypergraph.mem_edges_complete.mpr (by decide), φ, h012, ?_⟩
      intro f' hf' hne
      have hf'3 : #f' = 3 := UniformHypergraph.mem_edges_complete.mp hf'
      have hcases : f' = {0, 1, 3} ∨ f' = {0, 2, 3} ∨ f' = {1, 2, 3} := by
        have hall : f' ∈ (univ : Finset (Fin 4)).powersetCard 3 :=
          mem_powersetCard.mpr ⟨subset_univ _, hf'3⟩
        have hpow : (univ : Finset (Fin 4)).powersetCard 3 =
            {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
        rw [hpow] at hall
        simp only [mem_insert, mem_singleton] at hall
        rcases hall with h | h | h | h
        · exact (hne h).elim
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rcases hcases with rfl | rfl | rfl
      · have hmap : ({0, 1, 3} : Finset (Fin 4)).map φ = {d, a, b} := by
          ext x
          simp only [mem_map, mem_insert, mem_singleton, φ, Function.Embedding.coeFn_mk]
          refine ⟨?_, ?_⟩
          · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp [φ_fn]
          · rintro (rfl | rfl | rfl)
            · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩
            · exact ⟨0, Or.inl rfl, rfl⟩
            · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
        rw [hmap]
        exact (mem_mkH_sym3 hda hdb hab_ne).mpr hdab
      · have hmap : ({0, 2, 3} : Finset (Fin 4)).map φ = {d, a, c} := by
          ext x
          simp only [mem_map, mem_insert, mem_singleton, φ, Function.Embedding.coeFn_mk]
          refine ⟨?_, ?_⟩
          · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp [φ_fn]
          · rintro (rfl | rfl | rfl)
            · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩
            · exact ⟨0, Or.inl rfl, rfl⟩
            · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
        rw [hmap]
        exact (mem_mkH_sym3 hda hdc hac_ne).mpr hdac
      · have hmap : ({1, 2, 3} : Finset (Fin 4)).map φ = {d, b, c} := by
          ext x
          simp only [mem_map, mem_insert, mem_singleton, φ, Function.Embedding.coeFn_mk]
          refine ⟨?_, ?_⟩
          · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp [φ_fn]
          · rintro (rfl | rfl | rfl)
            · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩
            · exact ⟨1, Or.inl rfl, rfl⟩
            · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
        rw [hmap]
        exact (mem_mkH_sym3 hdb hdc hbc_ne).mpr hdbc
  · refine ⟨fun he ↦ (he3 (((mkH P).bootstrapStep _).edge_card e he)).elim,
      fun he ↦ (he3 ((mkH Q).edge_card e he)).elim⟩

private lemma sharpness_iters :
    let K43 := UniformHypergraph.complete 3 (Fin 4)
    (mkH p0).bootstrapIter K43 0 = mkH p0 ∧
    (mkH p0).bootstrapIter K43 1 = mkH p1 ∧
    (mkH p0).bootstrapIter K43 2 = mkH p2 ∧
    (mkH p0).bootstrapIter K43 3 = mkH p3 ∧
    (mkH p0).bootstrapIter K43 4 = mkH p4 ∧
    (mkH p0).bootstrapIter K43 5 = mkH p4 := by
  have h0 : (mkH p0).bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) 0 = mkH p0 :=
    UniformHypergraph.bootstrapIter_zero _ _
  have h1 : (mkH p0).bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) 1 = mkH p1 := by
    rw [UniformHypergraph.bootstrapIter_succ, h0, bootstrapStep_mkH_eq step3_p0]
  have h2 : (mkH p0).bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) 2 = mkH p2 := by
    rw [UniformHypergraph.bootstrapIter_succ, h1, bootstrapStep_mkH_eq step3_p1]
  have h3 : (mkH p0).bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) 3 = mkH p3 := by
    rw [UniformHypergraph.bootstrapIter_succ, h2, bootstrapStep_mkH_eq step3_p2]
  have h4 : (mkH p0).bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) 4 = mkH p4 := by
    rw [UniformHypergraph.bootstrapIter_succ, h3, bootstrapStep_mkH_eq step3_p3]
  have h5 : (mkH p0).bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) 5 = mkH p4 := by
    rw [UniformHypergraph.bootstrapIter_succ, h4, bootstrapStep_mkH_eq step3_p4]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private lemma sharpness_bootstrapTime :
    (mkH p0).bootstrapTime (UniformHypergraph.complete 3 (Fin 4)) = 4 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := sharpness_iters
  have hle : (mkH p0).bootstrapTime (UniformHypergraph.complete 3 (Fin 4)) ≤ 4 := by
    rw [UniformHypergraph.bootstrapTime_le_iff, h4, h5]
  have hge : 4 ≤ (mkH p0).bootstrapTime (UniformHypergraph.complete 3 (Fin 4)) := by
    rw [UniformHypergraph.le_bootstrapTime_iff]
    intro s hs hEq
    interval_cases s
    · rw [h0, h1] at hEq
      have hm := congrArg (fun K ↦ ({0, 1, 2} : Finset (Fin 7)) ∈ K.edges) hEq
      simp only [mem_mkH_triple (by decide : (0 : Fin 7) < 1) (by decide : (1 : Fin 7) < 2)] at hm
      exact absurd (hm.mpr (by decide)) (by decide)
    · rw [h1, h2] at hEq
      have hm := congrArg (fun K ↦ ({0, 1, 3} : Finset (Fin 7)) ∈ K.edges) hEq
      simp only [mem_mkH_triple (by decide : (0 : Fin 7) < 1) (by decide : (1 : Fin 7) < 3)] at hm
      exact absurd (hm.mpr (by decide)) (by decide)
    · rw [h2, h3] at hEq
      have hm := congrArg (fun K ↦ ({0, 2, 3} : Finset (Fin 7)) ∈ K.edges) hEq
      simp only [mem_mkH_triple (by decide : (0 : Fin 7) < 2) (by decide : (2 : Fin 7) < 3)] at hm
      exact absurd (hm.mpr (by decide)) (by decide)
    · rw [h3, h4] at hEq
      have hm := congrArg (fun K ↦ ({1, 2, 3} : Finset (Fin 7)) ∈ K.edges) hEq
      simp only [mem_mkH_triple (by decide : (1 : Fin 7) < 2) (by decide : (2 : Fin 7) < 3)] at hm
      exact absurd (hm.mpr (by decide)) (by decide)
  omega

private def sharpnessRawEdge : ℕ → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {0, 1, 3}
  | 2 => {0, 2, 3}
  | _ => {1, 2, 3}

private def sharpnessStep :
    Fin ((mkH p0).bootstrapTime (UniformHypergraph.complete 3 (Fin 4))) → Finset (Fin 7) :=
  fun i ↦ sharpnessRawEdge i.1

private lemma sharpnessStep_spec :
    ∀ i, sharpnessStep i ∈
        ((mkH p0).bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) (i.1 + 1)).edges ∧
      sharpnessStep i ∉
        ((mkH p0).bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) i.1).edges := by
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := sharpness_iters
  intro i
  have hi : i.1 < 4 := lt_of_lt_of_eq i.2 sharpness_bootstrapTime
  rcases i with ⟨val, _⟩
  dsimp only [sharpnessStep] at hi ⊢
  interval_cases val
  · rw [h1, h0]
    change ({0, 1, 2} : Finset (Fin 7)) ∈ (mkH p1).edges ∧
      ({0, 1, 2} : Finset (Fin 7)) ∉ (mkH p0).edges
    rw [mem_mkH_triple (by decide) (by decide), mem_mkH_triple (by decide) (by decide)]
    decide
  · rw [h2, h1]
    change ({0, 1, 3} : Finset (Fin 7)) ∈ (mkH p2).edges ∧
      ({0, 1, 3} : Finset (Fin 7)) ∉ (mkH p1).edges
    rw [mem_mkH_triple (by decide) (by decide), mem_mkH_triple (by decide) (by decide)]
    decide
  · rw [h3, h2]
    change ({0, 2, 3} : Finset (Fin 7)) ∈ (mkH p3).edges ∧
      ({0, 2, 3} : Finset (Fin 7)) ∉ (mkH p2).edges
    rw [mem_mkH_triple (by decide) (by decide), mem_mkH_triple (by decide) (by decide)]
    decide
  · rw [h4, h3]
    change ({1, 2, 3} : Finset (Fin 7)) ∈ (mkH p4).edges ∧
      ({1, 2, 3} : Finset (Fin 7)) ∉ (mkH p3).edges
    rw [mem_mkH_triple (by decide) (by decide), mem_mkH_triple (by decide) (by decide)]
    decide

private noncomputable def sharpnessStepGraph : UniformHypergraph 3 (Fin 7) :=
  stepGraph sharpnessStep (stepEdges_card sharpnessStep_spec)

private lemma sharpnessStepGraph_edges :
    sharpnessStepGraph.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
  ext d
  rw [sharpnessStepGraph, mem_stepGraph_edges_iff (stepEdges_card sharpnessStep_spec)]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hd ↦ ?_⟩
  · have hlt : i.1 < 4 := lt_of_lt_of_eq i.2 sharpness_bootstrapTime
    rw [← hi]
    rcases i with ⟨val, _⟩
    dsimp only [sharpnessStep] at hlt ⊢
    interval_cases val <;> simp [sharpnessRawEdge]
  · simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by rw [sharpness_bootstrapTime]; omega⟩, rfl⟩
    · exact ⟨⟨1, by rw [sharpness_bootstrapTime]; omega⟩, rfl⟩
    · exact ⟨⟨2, by rw [sharpness_bootstrapTime]; omega⟩, rfl⟩
    · exact ⟨⟨3, by rw [sharpness_bootstrapTime]; omega⟩, rfl⟩

private lemma sharpness_addStep_edges :
    (mkH p0).bootstrapAddStep (UniformHypergraph.complete 3 (Fin 4)) {0, 1, 2} = 1 ∧
    (mkH p0).bootstrapAddStep (UniformHypergraph.complete 3 (Fin 4)) {0, 1, 3} = 2 ∧
    (mkH p0).bootstrapAddStep (UniformHypergraph.complete 3 (Fin 4)) {0, 2, 3} = 3 ∧
    (mkH p0).bootstrapAddStep (UniformHypergraph.complete 3 (Fin 4)) {1, 2, 3} = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sharpnessStep, sharpnessRawEdge] using
      bootstrapAddStep_stepEdge sharpnessStep_spec ⟨0, by rw [sharpness_bootstrapTime]; omega⟩
  · simpa [sharpnessStep, sharpnessRawEdge] using
      bootstrapAddStep_stepEdge sharpnessStep_spec ⟨1, by rw [sharpness_bootstrapTime]; omega⟩
  · simpa [sharpnessStep, sharpnessRawEdge] using
      bootstrapAddStep_stepEdge sharpnessStep_spec ⟨2, by rw [sharpness_bootstrapTime]; omega⟩
  · simpa [sharpnessStep, sharpnessRawEdge] using
      bootstrapAddStep_stepEdge sharpnessStep_spec ⟨3, by rw [sharpness_bootstrapTime]; omega⟩

private lemma fin4_triples_cases (f : Finset (Fin 4)) (hf3 : #f = 3) :
    f = {0, 1, 2} ∨ f = {0, 1, 3} ∨ f = {0, 2, 3} ∨ f = {1, 2, 3} := by
  have hssub : f ⊂ (univ : Finset (Fin 4)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨subset_univ _, fun hEq ↦ ?_⟩
    have : #(univ : Finset (Fin 4)) = 3 := hEq ▸ hf3
    simp at this
  obtain ⟨u, -, hu⟩ := Finset.exists_of_ssubset hssub
  have hfeq : f = (univ : Finset (Fin 4)).erase u :=
    Finset.eq_of_subset_of_card_le (subset_erase.mpr ⟨subset_univ _, hu⟩)
      (by rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, hf3])
  rw [hfeq]
  fin_cases u
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · exact Or.inr (Or.inr (Or.inl (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (by decide)

private lemma fin7_0123_triples_cases (t : Finset (Fin 7))
    (htS : t ⊆ ({0, 1, 2, 3} : Finset (Fin 7))) (ht3 : #t = 3) :
    t = {0, 1, 2} ∨ t = {0, 1, 3} ∨ t = {0, 2, 3} ∨ t = {1, 2, 3} := by
  have hcardS : #({0, 1, 2, 3} : Finset (Fin 7)) = 4 := by
    rw [card_insert_of_notMem (by decide), card_insert_of_notMem (by decide),
      card_insert_of_notMem (by decide), card_singleton]
  have hssub : t ⊂ ({0, 1, 2, 3} : Finset (Fin 7)) := by
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨htS, fun hEq ↦ by rw [hEq, hcardS] at ht3; omega⟩
  obtain ⟨v, hvS, hvt⟩ := Finset.exists_of_ssubset hssub
  have hteq : t = ({0, 1, 2, 3} : Finset (Fin 7)).erase v :=
    Finset.eq_of_subset_of_card_le (subset_erase.mpr ⟨htS, hvt⟩)
      (by rw [card_erase_of_mem hvS, hcardS, ht3])
  rw [hteq]
  simp only [mem_insert, mem_singleton] at hvS
  rcases hvS with rfl | rfl | rfl | rfl
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    refine ⟨fun ⟨h0, hx⟩ ↦ hx.resolve_left h0, ?_⟩
    rintro (rfl | rfl | rfl) <;> decide
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact (h1 rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> decide
  · refine Or.inr (Or.inl ?_)
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨h2, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (h2 rfl).elim
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> decide
  · refine Or.inl ?_
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨h3, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (h3 rfl).elim
    · rintro (rfl | rfl | rfl) <;> decide

private lemma sharpness_mk_copy (D : Finset (Fin 7) × Finset (Finset (Fin 7)))
    (ψ : Fin 4 ≃ ↥({0, 1, 2, 3} : Finset (Fin 7)))
    (hD1 : D.1 = {0, 1, 2, 3})
    (hD2_sub : D.2 ⊆ sharpnessStepGraph.edges)
    (hD2_S : ∀ d ∈ D.2, d ⊆ ({0, 1, 2, 3} : Finset (Fin 7)))
    (hmap : ∀ f : Finset (Fin 4), #f = 3 →
      (f ≠ ({0, 1, 2} : Finset (Fin 4)) ↔ (f.map ψ.toEmbedding).image Subtype.val ∈ D.2)) :
    D ∈ ((UniformHypergraph.complete 3 (Fin 4)).eraseEdge {0, 1, 2}).copiesIn
      sharpnessStepGraph := by
  rcases D with ⟨S', E'⟩
  dsimp only at hD1 hD2_sub hD2_S hmap
  subst hD1
  rw [UniformHypergraph.mem_copiesIn_iff]
  refine ⟨by rw [card_insert_of_notMem (by decide), card_insert_of_notMem (by decide),
      card_insert_of_notMem (by decide), card_singleton]; rfl,
    fun d hd ↦ UniformHypergraph.mem_induce_edges_iff.mpr ⟨hD2_sub hd, hD2_S d hd⟩, ?_⟩
  rw [UniformHypergraph.isIso_iff]
  refine ⟨⟨ψ, fun f hf3 ↦ ?_⟩⟩
  rw [UniformHypergraph.mem_edges_restrictSubhypergraph_iff,
    UniformHypergraph.mem_eraseEdge_edges_iff, UniformHypergraph.mem_edges_complete]
  simp only [hf3, and_true]
  exact hmap f hf3

private def sharpnessD1 : Finset (Fin 7) × Finset (Finset (Fin 7)) :=
  ({0, 1, 2, 3}, {{0, 1, 2}, {0, 2, 3}, {1, 2, 3}})

private def sharpnessD2 : Finset (Fin 7) × Finset (Finset (Fin 7)) :=
  ({0, 1, 2, 3}, {{0, 1, 3}, {0, 2, 3}, {1, 2, 3}})

private lemma notMem_sharpnessD1_013 :
    ({0, 1, 3} : Finset (Fin 7)) ∉ sharpnessD1.2 := by
  simp only [sharpnessD1, mem_insert, mem_singleton, not_or]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (3 : Fin 7) ∈ ({0, 1, 2} : Finset (Fin 7)) := h ▸ by simp
    simp at this
  · have : (1 : Fin 7) ∈ ({0, 2, 3} : Finset (Fin 7)) := h ▸ by simp
    simp at this
  · have : (0 : Fin 7) ∈ ({1, 2, 3} : Finset (Fin 7)) := h ▸ by simp
    simp at this

private lemma notMem_sharpnessD2_012 :
    ({0, 1, 2} : Finset (Fin 7)) ∉ sharpnessD2.2 := by
  simp only [sharpnessD2, mem_insert, mem_singleton, not_or]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (2 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) := h ▸ by simp
    simp at this
  · have : (1 : Fin 7) ∈ ({0, 2, 3} : Finset (Fin 7)) := h ▸ by simp
    simp at this
  · have : (0 : Fin 7) ∈ ({1, 2, 3} : Finset (Fin 7)) := h ▸ by simp
    simp at this

private lemma sharpnessD1_mem_copiesIn :
    sharpnessD1 ∈ ((UniformHypergraph.complete 3 (Fin 4)).eraseEdge {0, 1, 2}).copiesIn
      sharpnessStepGraph := by
  let S : Finset (Fin 7) := {0, 1, 2, 3}
  let f₁ : Fin 4 → ↥S := fun
    | ⟨0, _⟩ => ⟨0, by simp [S]⟩
    | ⟨1, _⟩ => ⟨1, by simp [S]⟩
    | ⟨2, _⟩ => ⟨3, by simp [S]⟩
    | ⟨3, _⟩ => ⟨2, by simp [S]⟩
  let g₁ : ↥S → Fin 4 := fun x ↦
    match x.1 with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 3
    | _ => 2
  let ψ₁ : Fin 4 ≃ ↥S := ⟨f₁, g₁, fun i ↦ by fin_cases i <;> rfl, fun ⟨x, hx⟩ ↦ by
    simp only [S, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl⟩
  refine sharpness_mk_copy sharpnessD1 ψ₁ rfl ?_ ?_ fun f hf3 ↦ ?_
  · rw [sharpnessStepGraph_edges]
    intro d hd
    simp only [sharpnessD1, mem_insert, mem_singleton] at hd ⊢
    rcases hd with rfl | rfl | rfl <;> simp only [true_or, or_true]
  · intro d hd x hx
    simp only [sharpnessD1, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;>
      simp only [mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton, true_or, or_true]
  · rcases fin4_triples_cases f hf3 with rfl | rfl | rfl | rfl
    · simp only [map_insert, map_singleton, image_insert, image_singleton,
        Equiv.coe_toEmbedding, ψ₁, f₁, ne_eq, not_true_eq_false, false_iff]
      exact notMem_sharpnessD1_013
    · simp only [map_insert, map_singleton, image_insert, image_singleton,
        Equiv.coe_toEmbedding, ψ₁, f₁, sharpnessD1, mem_insert, mem_singleton]
      decide
    · simp only [map_insert, map_singleton, image_insert, image_singleton,
        Equiv.coe_toEmbedding, ψ₁, f₁, sharpnessD1, mem_insert, mem_singleton]
      decide
    · simp only [map_insert, map_singleton, image_insert, image_singleton,
        Equiv.coe_toEmbedding, ψ₁, f₁, sharpnessD1, mem_insert, mem_singleton]
      decide

private lemma sharpnessD2_mem_copiesIn :
    sharpnessD2 ∈ ((UniformHypergraph.complete 3 (Fin 4)).eraseEdge {0, 1, 2}).copiesIn
      sharpnessStepGraph := by
  let S : Finset (Fin 7) := {0, 1, 2, 3}
  let f₂ : Fin 4 → ↥S := fun
    | ⟨0, _⟩ => ⟨0, by simp [S]⟩
    | ⟨1, _⟩ => ⟨1, by simp [S]⟩
    | ⟨2, _⟩ => ⟨2, by simp [S]⟩
    | ⟨3, _⟩ => ⟨3, by simp [S]⟩
  let g₂ : ↥S → Fin 4 := fun x ↦
    match x.1 with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | _ => 3
  let ψ₂ : Fin 4 ≃ ↥S := ⟨f₂, g₂, fun i ↦ by fin_cases i <;> rfl, fun ⟨x, hx⟩ ↦ by
    simp only [S, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl⟩
  refine sharpness_mk_copy sharpnessD2 ψ₂ rfl ?_ ?_ fun f hf3 ↦ ?_
  · rw [sharpnessStepGraph_edges]
    intro d hd
    simp only [sharpnessD2, mem_insert, mem_singleton] at hd ⊢
    rcases hd with rfl | rfl | rfl <;> simp only [true_or, or_true]
  · intro d hd x hx
    simp only [sharpnessD2, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;>
      simp only [mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton, true_or, or_true]
  · rcases fin4_triples_cases f hf3 with rfl | rfl | rfl | rfl
    · simp only [map_insert, map_singleton, image_insert, image_singleton,
        Equiv.coe_toEmbedding, ψ₂, f₂, ne_eq, not_true_eq_false, false_iff]
      exact notMem_sharpnessD2_012
    · simp only [map_insert, map_singleton, image_insert, image_singleton,
        Equiv.coe_toEmbedding, ψ₂, f₂, sharpnessD2, mem_insert, mem_singleton]
      decide
    · simp only [map_insert, map_singleton, image_insert, image_singleton,
        Equiv.coe_toEmbedding, ψ₂, f₂, sharpnessD2, mem_insert, mem_singleton]
      decide
    · simp only [map_insert, map_singleton, image_insert, image_singleton,
        Equiv.coe_toEmbedding, ψ₂, f₂, sharpnessD2, mem_insert, mem_singleton]
      decide

private lemma sharpnessD1_mem_stepFiber :
    sharpnessD1 ∈ stepFiber (mkH p0) (UniformHypergraph.complete 3 (Fin 4))
      (typeOneCopies (mkH p0) (UniformHypergraph.complete 3 (Fin 4))
        ({0, 1, 2} : Finset (Fin 4)) sharpnessStepGraph) 4 := by
  obtain ⟨hadd_012, hadd_013, hadd_023, hadd_123⟩ := sharpness_addStep_edges
  have himg₁ : sharpnessD1.2.image
      ((mkH p0).bootstrapAddStep (UniformHypergraph.complete 3 (Fin 4))) = {1, 3, 4} := by
    simp only [sharpnessD1, image_insert, image_singleton, hadd_012, hadd_023, hadd_123]
  have hmax₁ : copyMaxStep (mkH p0) (UniformHypergraph.complete 3 (Fin 4)) sharpnessD1 = 4 := by
    rw [copyMaxStep_def, himg₁, dite_eq_left_of_eq_true (eq_true ⟨1, by simp⟩)]
    exact le_antisymm (max'_le _ _ _ (by simp)) (le_max' _ _ (by simp))
  have hsec₁ : copySecondStep (mkH p0) (UniformHypergraph.complete 3 (Fin 4)) sharpnessD1 = 3 := by
    rw [copySecondStep_def, hmax₁, himg₁, dite_eq_left_of_eq_true (eq_true ⟨1, by simp⟩)]
    exact le_antisymm (max'_le _ _ _ (by simp; omega)) (le_max' _ _ (by simp))
  have hcomp₁ : copyCompletionEdge (UniformHypergraph.complete 3 (Fin 4))
      ({0, 1, 2} : Finset (Fin 4)) sharpnessStepGraph sharpnessD1 = {0, 1, 3} := by
    set φ := Classical.choose (exists_emb_of_mem_copiesIn sharpnessD1_mem_copiesIn)
    have hφ := Classical.choose_spec (exists_emb_of_mem_copiesIn sharpnessD1_mem_copiesIn)
    have hEq : copyCompletionEdge (UniformHypergraph.complete 3 (Fin 4))
        ({0, 1, 2} : Finset (Fin 4)) sharpnessStepGraph sharpnessD1 =
        ({0, 1, 2} : Finset (Fin 4)).map φ := by
      rw [copyCompletionEdge_def]
      exact dite_eq_left_of_eq_true (eq_true sharpnessD1_mem_copiesIn)
    rw [hEq]
    have hsub : ({0, 1, 2} : Finset (Fin 4)).map φ ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := by
      change ({0, 1, 2} : Finset (Fin 4)).map φ ⊆ sharpnessD1.1
      rw [hφ.1]
      exact map_subset_map.mpr (subset_univ _)
    have hcard : #(Finset.map φ ({0, 1, 2} : Finset (Fin 4))) = 3 := by
      rw [card_map]
      decide
    have hnot : ({0, 1, 2} : Finset (Fin 4)).map φ ∉ sharpnessD1.2 := by
      rw [hφ.2]
      intro hm
      rcases mem_image.mp hm with ⟨f, hf, hfe⟩
      exact (UniformHypergraph.mem_eraseEdge_edges_iff.mp hf).1 (Finset.map_injective φ hfe)
    rcases fin7_0123_triples_cases (({0, 1, 2} : Finset (Fin 4)).map φ) hsub hcard with
        h | h | h | h
    · exact (hnot (h ▸ by simp only [sharpnessD1, mem_insert, mem_singleton, true_or])).elim
    · exact h
    · exact (hnot (h ▸ by simp only [sharpnessD1, mem_insert, mem_singleton, true_or,
        or_true])).elim
    · exact (hnot (h ▸ by simp only [sharpnessD1, mem_insert, mem_singleton, or_true])).elim
  rw [mem_stepFiber_iff, mem_typeOneCopies_iff]
  refine ⟨⟨sharpnessD1_mem_copiesIn, ?_⟩, hmax₁⟩
  rw [hcomp₁, hadd_013, hsec₁]
  omega

private lemma sharpnessD2_mem_stepFiber :
    sharpnessD2 ∈ stepFiber (mkH p0) (UniformHypergraph.complete 3 (Fin 4))
      (typeOneCopies (mkH p0) (UniformHypergraph.complete 3 (Fin 4))
        ({0, 1, 2} : Finset (Fin 4)) sharpnessStepGraph) 4 := by
  obtain ⟨hadd_012, hadd_013, hadd_023, hadd_123⟩ := sharpness_addStep_edges
  have himg₂ : sharpnessD2.2.image
      ((mkH p0).bootstrapAddStep (UniformHypergraph.complete 3 (Fin 4))) = {2, 3, 4} := by
    simp only [sharpnessD2, image_insert, image_singleton, hadd_013, hadd_023, hadd_123]
  have hmax₂ : copyMaxStep (mkH p0) (UniformHypergraph.complete 3 (Fin 4)) sharpnessD2 = 4 := by
    rw [copyMaxStep_def, himg₂, dite_eq_left_of_eq_true (eq_true ⟨2, by simp⟩)]
    exact le_antisymm (max'_le _ _ _ (by simp)) (le_max' _ _ (by simp))
  have hsec₂ : copySecondStep (mkH p0) (UniformHypergraph.complete 3 (Fin 4)) sharpnessD2 = 3 := by
    rw [copySecondStep_def, hmax₂, himg₂, dite_eq_left_of_eq_true (eq_true ⟨2, by simp⟩)]
    exact le_antisymm (max'_le _ _ _ (by simp; omega)) (le_max' _ _ (by simp))
  have hcomp₂ : copyCompletionEdge (UniformHypergraph.complete 3 (Fin 4))
      ({0, 1, 2} : Finset (Fin 4)) sharpnessStepGraph sharpnessD2 = {0, 1, 2} := by
    set φ := Classical.choose (exists_emb_of_mem_copiesIn sharpnessD2_mem_copiesIn)
    have hφ := Classical.choose_spec (exists_emb_of_mem_copiesIn sharpnessD2_mem_copiesIn)
    have hEq : copyCompletionEdge (UniformHypergraph.complete 3 (Fin 4))
        ({0, 1, 2} : Finset (Fin 4)) sharpnessStepGraph sharpnessD2 =
        ({0, 1, 2} : Finset (Fin 4)).map φ := by
      rw [copyCompletionEdge_def]
      exact dite_eq_left_of_eq_true (eq_true sharpnessD2_mem_copiesIn)
    rw [hEq]
    have hsub : ({0, 1, 2} : Finset (Fin 4)).map φ ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := by
      change ({0, 1, 2} : Finset (Fin 4)).map φ ⊆ sharpnessD2.1
      rw [hφ.1]
      exact map_subset_map.mpr (subset_univ _)
    have hcard : #(Finset.map φ ({0, 1, 2} : Finset (Fin 4))) = 3 := by
      rw [card_map]
      decide
    have hnot : ({0, 1, 2} : Finset (Fin 4)).map φ ∉ sharpnessD2.2 := by
      rw [hφ.2]
      intro hm
      rcases mem_image.mp hm with ⟨f, hf, hfe⟩
      exact (UniformHypergraph.mem_eraseEdge_edges_iff.mp hf).1 (Finset.map_injective φ hfe)
    rcases fin7_0123_triples_cases (({0, 1, 2} : Finset (Fin 4)).map φ) hsub hcard with
        h | h | h | h
    · exact h
    · exact (hnot (h ▸ by simp only [sharpnessD2, mem_insert, mem_singleton, true_or])).elim
    · exact (hnot (h ▸ by simp only [sharpnessD2, mem_insert, mem_singleton, true_or,
        or_true])).elim
    · exact (hnot (h ▸ by simp only [sharpnessD2, mem_insert, mem_singleton, or_true])).elim
  rw [mem_stepFiber_iff, mem_typeOneCopies_iff]
  refine ⟨⟨sharpnessD2_mem_copiesIn, ?_⟩, hmax₂⟩
  rw [hcomp₂, hadd_012, hsec₂]
  omega

/-- Concrete step-fiber sharpness witness for the counting step in the proof of Claim 3.2:
on `Fin 7` with `F = K_4^{(3)}` (`k = 3`, `v(F) = 4`), there is a `4`-step bootstrap process
`H` and step-edge selection `e_step` whose Type 1 fiber at step `4` has cardinality at least `2`,
strictly exceeding `7 ^ (4 - (3 + 1)) = 1`. This demonstrates why the unlabelled copy-counting
step requires an `F`-dependent multiplicity factor. -/
theorem exists_stepFiber_typeOne_gt_pow :
    ∃ (H : UniformHypergraph 3 (Fin 7))
      (e_step : Fin (H.bootstrapTime (UniformHypergraph.complete 3 (Fin 4))) → Finset (Fin 7))
      (hcard : ∀ i, #(e_step i) = 3)
      (r : ℕ),
      (∀ i,
        e_step i ∈ (H.bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) (i.1 + 1)).edges ∧
        e_step i ∉ (H.bootstrapIter (UniformHypergraph.complete 3 (Fin 4)) i.1).edges) ∧
      (Fintype.card (Fin 7)) ^ (Fintype.card (Fin 4) - (3 + 1)) <
        #(stepFiber H (UniformHypergraph.complete 3 (Fin 4))
          (typeOneCopies H (UniformHypergraph.complete 3 (Fin 4)) ({0, 1, 2} : Finset (Fin 4))
            (stepGraph e_step hcard)) r) := by
  have hne : sharpnessD1 ≠ sharpnessD2 := fun h ↦
    notMem_sharpnessD2_012 ((congrArg Prod.snd h) ▸
      (by simp only [sharpnessD1, mem_insert, mem_singleton, true_or] :
        ({0, 1, 2} : Finset (Fin 7)) ∈ sharpnessD1.2))
  refine ⟨mkH p0, sharpnessStep, stepEdges_card sharpnessStep_spec, 4, sharpnessStep_spec, ?_⟩
  have hpow : (Fintype.card (Fin 7)) ^ (Fintype.card (Fin 4) - (3 + 1)) = 1 := by simp
  rw [hpow]
  exact Finset.one_lt_card.mpr ⟨sharpnessD1, sharpnessD1_mem_stepFiber,
    sharpnessD2, sharpnessD2_mem_stepFiber, hne⟩

end Papers.arxiv_2604_22630
