module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiang Guo, Baoyindureng Wu,
   "Counterexamples to two conjectures on modular edge colorings of graphs", arXiv:2608.10687,
   https://arxiv.org/abs/2608.10687. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10687.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Lower Bound, Optimal Part Size, and Asymptotic Theorem

This module formalizes Section 2's vertex-color degree lemma
and Section 3 of *Counterexamples to two conjectures on modular edge
colorings of graphs* (`arXiv:2608.10687`).

## Main declarations

- `colorDegree_eq_of_lt_two_mul`, `degree_labelGraph_eq_one_of_degree_eq`,
  `existsUnique_heavyColor_of_degree_eq_two_mul`, `heavyColor`:
  when a `$0_k$-graph` without isolated vertices is `k`-modularly edge-colored with fewer than
  `2k` colors, every vertex sees exactly `k` colors, `k`-vertices have all positive color degrees
  equal to `1`, and `2k`-vertices have a unique heavy color of color degree `k + 1`.
- `general_lower_bound`: the general lower bound
  `χ_k'(G) ≥ k + max 0 ⌈(t(k - t) - 2 e(G[X])) / (2k - t)⌉`.
- `card_edgeFinset_induce_eq`: the remark `e(G[X]) = e(G[Y])` for the partition.
- `tSeq_bounds`, `gFun_le_gFun_tSeq`, `tendsto_tSeq_div`, `tendsto_gFun_tSeq_div`:
  bounds, optimality, and asymptotic limits `t_k / k → 2 - √2` and `g_k(t_k) / k → 3 - 2√2`.
- `lower_bound_asymptotic`: Theorem 1.3, proving
  `χ_k'(G_k) ≥ (4 - 2√2 + o(1)) k` whenever `e(G_k[X_k]) = o(k²)`.

## Source correspondence

- : `colorDegree_eq_of_lt_two_mul`,
  `degree_labelGraph_eq_one_of_degree_eq`, `existsUnique_heavyColor_of_degree_eq_two_mul`,
  `heavyColor`.
- , : `general_lower_bound`.
-  (degree-sum remark): `card_edgeFinset_induce_eq`.
- : `tSeq_bounds`, `gFun_le_gFun_tSeq`, `tendsto_tSeq_div`,
  `tendsto_gFun_tSeq_div`.
- : `lower_bound_asymptotic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_10687

open Asymptotics Filter Finset SimpleGraph Topology

/-! ### 1. Color Degrees in a `k`-Modular Coloring with `< 2k` Colors -/

section VertexColorDegrees

variable {V K : Type*}

private lemma degree_labelGraph_pos_iff_mem_incidentColorSet {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [DecidableEq K] (C : G.EdgeLabeling K)
    (c : K) (v : V) :
    0 < (C.labelGraph c).degree v ↔ c ∈ C.incidentColorSet v := by
  rw [SimpleGraph.degree_pos_iff_exists_adj, EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj]

private lemma degree_labelGraph_eq_zero_of_notMem_incidentColorSet {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [DecidableEq K] (C : G.EdgeLabeling K)
    {c : K} {v : V} (hc : c ∉ C.incidentColorSet v) :
    (C.labelGraph c).degree v = 0 := by
  by_contra hne
  exact hc ((degree_labelGraph_pos_iff_mem_incidentColorSet C c v).mp (Nat.pos_of_ne_zero hne))

private lemma one_le_degree_labelGraph_of_mem_incidentColorSet {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [DecidableEq K] (C : G.EdgeLabeling K)
    {c : K} {v : V} (hc : c ∈ C.incidentColorSet v) :
    1 ≤ (C.labelGraph c).degree v :=
  (degree_labelGraph_pos_iff_mem_incidentColorSet C c v).mpr hc

private lemma degree_labelGraph_le_degree {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [DecidableEq K] (C : G.EdgeLabeling K) (c : K) (v : V) :
    (C.labelGraph c).degree v ≤ G.degree v := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact C.labelGraph_le hw

private lemma incidentColorFinset_card_eq {G : SimpleGraph V}
    [Finite V] (C : G.EdgeLabeling K) (v : V) :
    (C.finite_incidentColorSet_of_finite v).toFinset.card = C.colorDegree v := by
  rw [EdgeLabeling.colorDegree_def, ← Set.ncard_coe_finset,
    (C.finite_incidentColorSet_of_finite v).coe_toFinset]

private lemma sum_incidentColorSet_degree_labelGraph {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [Finite K] [DecidableEq K]
    (C : G.EdgeLabeling K) (v : V) :
    ∑ c ∈ (C.finite_incidentColorSet v).toFinset, (C.labelGraph c).degree v = G.degree v := by
  let _inst : Fintype K := Fintype.ofFinite K
  rw [← C.sum_degree_labelGraph_eq_degree v]
  refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
  rw [Set.Finite.mem_toFinset] at hc
  exact degree_labelGraph_eq_zero_of_notMem_incidentColorSet C hc

/-- In a `k`-modular edge coloring of a finite `$0_k$-graph` without isolated vertices using fewer
than `2k` colors, exactly `k` colors appear at every vertex `v`. -/
theorem colorDegree_eq_of_lt_two_mul {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [Fintype K] {k : ℕ} (hG : G.IsZeroModGraph k)
    (hnoiso : ∀ v : V, 0 < G.degree v) {C : G.EdgeLabeling K} (hC : C.IsModularEdgeColoring k)
    (hlt : Fintype.card K < 2 * k) (v : V) :
    C.colorDegree v = k := by
  have hge : k ≤ C.colorDegree v := hC.le_colorDegree_of_isZeroModGraph hG (hnoiso v)
  have hdvd : k ∣ C.colorDegree v := hC.dvd_colorDegree_of_isZeroModGraph hG v
  have hle : C.colorDegree v ≤ Fintype.card K := C.colorDegree_le_card v
  rcases hdvd with ⟨m, hm⟩
  have hm_lt : m < 2 := by nlinarith
  have hm_ge : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  have : m = 1 := by omega
  rw [hm, this, mul_one]

/-- Under the hypotheses of `colorDegree_eq_of_lt_two_mul`, at any `k`-vertex `v` every color
appearing at `v` has color degree `1`. -/
theorem degree_labelGraph_eq_one_of_degree_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [Fintype K] [DecidableEq K] {k : ℕ} (hG : G.IsZeroModGraph k)
    (hnoiso : ∀ v : V, 0 < G.degree v) {C : G.EdgeLabeling K} (hC : C.IsModularEdgeColoring k)
    (hlt : Fintype.card K < 2 * k) {v : V} (hv : G.degree v = k)
    {c : K} (hc : c ∈ C.incidentColorSet v) :
    (C.labelGraph c).degree v = 1 := by
  let S : Finset K := (C.finite_incidentColorSet v).toFinset
  have hS_card : S.card = k := by
    have heq : S = (C.finite_incidentColorSet_of_finite v).toFinset := by
      ext x
      simp [S]
    rw [heq, incidentColorFinset_card_eq, colorDegree_eq_of_lt_two_mul hG hnoiso hC hlt v]
  have hge1 : ∀ x ∈ S, 1 ≤ (C.labelGraph x).degree v := fun x hx ↦
    one_le_degree_labelGraph_of_mem_incidentColorSet C
      ((C.finite_incidentColorSet v).mem_toFinset.mp hx)
  have hsum : ∑ x ∈ S, (C.labelGraph x).degree v = k := by
    rw [sum_incidentColorSet_degree_labelGraph C v, hv]
  have hsum1 : ∑ _x ∈ S, 1 = k := by simp [hS_card]
  have hdiff : ∑ x ∈ S, ((C.labelGraph x).degree v - 1) = 0 := by
    have hadd : ∑ x ∈ S, ((C.labelGraph x).degree v - 1 + 1) =
        ∑ x ∈ S, (C.labelGraph x).degree v :=
      Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hge1 x hx)
    rw [Finset.sum_add_distrib, hsum, hsum1] at hadd
    omega
  have hcS : c ∈ S := (C.finite_incidentColorSet v).mem_toFinset.mpr hc
  have hzero := Finset.sum_eq_zero_iff.mp hdiff c hcS
  have hc1 := hge1 c hcS
  omega

/-- Under the hypotheses of `colorDegree_eq_of_lt_two_mul`, at any `2k`-vertex `v` there is a
unique heavy color `c` with `(C.labelGraph c).degree v = k + 1`, and every other color appearing at
`v` has color degree `1`. -/
theorem existsUnique_heavyColor_of_degree_eq_two_mul {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [Fintype K] [DecidableEq K] {k : ℕ} (hk : 2 ≤ k)
    (hG : G.IsZeroModGraph k) (hnoiso : ∀ v : V, 0 < G.degree v) {C : G.EdgeLabeling K}
    (hC : C.IsModularEdgeColoring k) (hlt : Fintype.card K < 2 * k) {v : V}
    (hv : G.degree v = 2 * k) :
    ∃! c : K, (C.labelGraph c).degree v = k + 1 ∧
      ∀ c' ∈ C.incidentColorSet v, c' ≠ c → (C.labelGraph c').degree v = 1 := by
  let S : Finset K := (C.finite_incidentColorSet v).toFinset
  have hS_card : S.card = k := by
    have heq : S = (C.finite_incidentColorSet_of_finite v).toFinset := by
      ext x
      simp [S]
    rw [heq, incidentColorFinset_card_eq, colorDegree_eq_of_lt_two_mul hG hnoiso hC hlt v]
  have hmemS : ∀ x : K, x ∈ S ↔ x ∈ C.incidentColorSet v := fun x ↦
    (C.finite_incidentColorSet v).mem_toFinset
  have hcases : ∀ x ∈ S, (C.labelGraph x).degree v = 1 ∨ (C.labelGraph x).degree v = k + 1 := by
    intro x hx
    have hpos := (degree_labelGraph_pos_iff_mem_incidentColorSet C x v).mpr ((hmemS x).mp hx)
    have hmod : (C.labelGraph x).degree v ≡ 1 [MOD k] := hC.degree_modEq_one x v hpos
    have hle : (C.labelGraph x).degree v ≤ 2 * k := hv ▸ degree_labelGraph_le_degree C x v
    rw [Nat.ModEq] at hmod
    have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1] at hmod
    have hdiv := Nat.div_add_mod ((C.labelGraph x).degree v) k
    rw [hmod] at hdiv
    set q := (C.labelGraph x).degree v / k
    have hq_lt : q < 2 := by
      by_contra hge2
      have hge2' : 2 ≤ q := by omega
      have hmul : 2 * k ≤ k * q := by simpa [mul_comm] using Nat.mul_le_mul_left k hge2'
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq_lt with hq0 | hq1
    · left
      have : q = 0 := Nat.lt_one_iff.mp hq0
      rw [this, mul_zero, zero_add] at hdiv
      exact hdiv.symm
    · right; rw [hq1, mul_one] at hdiv; omega
  let H : Finset K := S.filter fun x ↦ (C.labelGraph x).degree v = k + 1
  have hsum : ∑ x ∈ S, (C.labelGraph x).degree v = 2 * k := by
    rw [sum_incidentColorSet_degree_labelGraph C v, hv]
  have hsum_split : ∑ x ∈ S, (C.labelGraph x).degree v = S.card + H.card * k := by
    have hterm : ∀ x ∈ S,
        (C.labelGraph x).degree v = 1 + if (C.labelGraph x).degree v = k + 1 then k else 0 := by
      intro x hx
      rcases hcases x hx with h1 | hk1
      · simp [h1]
      · simp [hk1, Nat.add_comm]
    calc ∑ x ∈ S, (C.labelGraph x).degree v
        = ∑ x ∈ S, (1 + if (C.labelGraph x).degree v = k + 1 then k else 0) :=
          Finset.sum_congr rfl hterm
      _ = ∑ _x ∈ S, 1 + ∑ x ∈ S, (if (C.labelGraph x).degree v = k + 1 then k else 0) :=
          Finset.sum_add_distrib
      _ = S.card + H.card * k := by
          simp [H, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
  have hH_card : H.card = 1 := by
    rw [hsum, hS_card] at hsum_split
    have hmul : H.card * k = 1 * k := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hH_card
  have hcH : c ∈ H := hc ▸ Finset.mem_singleton_self c
  have hcS : c ∈ S := (Finset.mem_filter.mp hcH).1
  have hc_deg : (C.labelGraph c).degree v = k + 1 := (Finset.mem_filter.mp hcH).2
  refine ⟨c, ⟨hc_deg, fun c' hc' hne ↦ ?_⟩, fun d ⟨hd_deg, _⟩ ↦ ?_⟩
  · have hc'S : c' ∈ S := (hmemS c').mpr hc'
    rcases hcases c' hc'S with h1 | hk1
    · exact h1
    · have hc'H : c' ∈ H := Finset.mem_filter.mpr ⟨hc'S, hk1⟩
      rw [hc, Finset.mem_singleton] at hc'H
      exact absurd hc'H hne
  · have hd_inc : d ∈ C.incidentColorSet v :=
      (degree_labelGraph_pos_iff_mem_incidentColorSet C d v).mp (by omega)
    have hdS : d ∈ S := (hmemS d).mpr hd_inc
    have hdH : d ∈ H := Finset.mem_filter.mpr ⟨hdS, hd_deg⟩
    rw [hc, Finset.mem_singleton] at hdH
    exact hdH

/-- The unique heavy color at a `2k`-vertex `v` in a `k`-modular edge coloring using fewer than
`2k` colors. -/
noncomputable def heavyColor {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [Fintype K] [DecidableEq K] {k : ℕ} (hk : 2 ≤ k) (hG : G.IsZeroModGraph k)
    (hnoiso : ∀ v : V, 0 < G.degree v) {C : G.EdgeLabeling K} (hC : C.IsModularEdgeColoring k)
    (hlt : Fintype.card K < 2 * k) {v : V} (hv : G.degree v = 2 * k) : K :=
  (existsUnique_heavyColor_of_degree_eq_two_mul hk hG hnoiso hC hlt hv).choose

/-- Specification of `heavyColor`: it has color degree `k + 1` at `v` and every other color
appearing at `v` has color degree `1`. -/
theorem heavyColor_spec {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [Fintype K] [DecidableEq K] {k : ℕ} (hk : 2 ≤ k) (hG : G.IsZeroModGraph k)
    (hnoiso : ∀ v : V, 0 < G.degree v) {C : G.EdgeLabeling K} (hC : C.IsModularEdgeColoring k)
    (hlt : Fintype.card K < 2 * k) {v : V} (hv : G.degree v = 2 * k) :
    (C.labelGraph (heavyColor hk hG hnoiso hC hlt hv)).degree v = k + 1 ∧
      ∀ c' ∈ C.incidentColorSet v, c' ≠ heavyColor hk hG hnoiso hC hlt hv →
        (C.labelGraph c').degree v = 1 :=
  (existsUnique_heavyColor_of_degree_eq_two_mul hk hG hnoiso hC hlt hv).choose_spec.1

/-- Uniqueness of `heavyColor`: any color of degree `k + 1` at `v` equals `heavyColor`. -/
theorem eq_heavyColor_of_degree_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [Fintype K] [DecidableEq K] {k : ℕ} (hk : 2 ≤ k) (hG : G.IsZeroModGraph k)
    (hnoiso : ∀ v : V, 0 < G.degree v) {C : G.EdgeLabeling K} (hC : C.IsModularEdgeColoring k)
    (hlt : Fintype.card K < 2 * k) {v : V} (hv : G.degree v = 2 * k) {c : K}
    (hc : (C.labelGraph c).degree v = k + 1) :
    c = heavyColor hk hG hnoiso hC hlt hv := by
  have huniq := (existsUnique_heavyColor_of_degree_eq_two_mul hk hG hnoiso hC hlt hv).choose_spec.2
  refine huniq c ⟨hc, fun c' hc' hne ↦ ?_⟩
  by_contra hnot
  have hc'S : c' ∈ (C.finite_incidentColorSet v).toFinset :=
    (C.finite_incidentColorSet v).mem_toFinset.mpr hc'
  have hsum_ge : (C.labelGraph c).degree v + (C.labelGraph c').degree v ≤ G.degree v := by
    have hc_inc : c ∈ C.incidentColorSet v :=
      (degree_labelGraph_pos_iff_mem_incidentColorSet C c v).mp (by omega)
    have hcS : c ∈ (C.finite_incidentColorSet v).toFinset :=
      (C.finite_incidentColorSet v).mem_toFinset.mpr hc_inc
    have hsub : {c, c'} ⊆ (C.finite_incidentColorSet v).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← sum_incidentColorSet_degree_labelGraph C v]
    have hsum_pair := Finset.sum_le_sum_of_subset (f := fun x ↦ (C.labelGraph x).degree v) hsub
    simpa [Finset.sum_pair hne.symm] using hsum_pair
  have hpos' := (degree_labelGraph_pos_iff_mem_incidentColorSet C c' v).mpr hc'
  have hmod' : (C.labelGraph c').degree v ≡ 1 [MOD k] := hC.degree_modEq_one c' v hpos'
  rw [Nat.ModEq] at hmod'
  have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1] at hmod'
  have hdiv' := Nat.div_add_mod ((C.labelGraph c').degree v) k
  rw [hmod'] at hdiv'
  have hq : 1 ≤ (C.labelGraph c').degree v / k := by
    by_contra hq0
    have h0 : (C.labelGraph c').degree v / k = 0 := Nat.eq_zero_of_not_pos fun hp ↦ hq0 hp
    rw [h0, mul_zero, zero_add] at hdiv'
    omega
  have hmul : k ≤ k * ((C.labelGraph c').degree v / k) := Nat.le_mul_of_pos_right k hq
  have hk1 : k + 1 ≤ (C.labelGraph c').degree v := by omega
  omega

end VertexColorDegrees

/-! ### 2. General Lower Bound (`lem:general-lower-bound`) -/

section GeneralLowerBound

private lemma degree_labelGraph_eq_sum_color_deg_case {V K : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype K] [DecidableEq K]
    {k : ℕ} (hk : 2 ≤ k) (hG : G.IsZeroModGraph k) (hnoiso : ∀ v : V, 0 < G.degree v)
    {C : G.EdgeLabeling K} (hC : C.IsModularEdgeColoring k) (hlt : Fintype.card K < 2 * k)
    (A : Finset V) (hA : ∀ v : V, v ∈ A → G.degree v = 2 * k)
    (hnotA : ∀ v : V, v ∉ A → G.degree v = k)
    (heavy : ∀ v, v ∈ A → K)
    (hheavy : ∀ (v : V) (hv : v ∈ A), (C.labelGraph (heavy v hv)).degree v = k + 1)
    [∀ v c, Decidable (c ∈ C.incidentColorSet v)] [∀ v, Decidable (v ∈ A)]
    (c : K) (v : V) :
    ((C.labelGraph c).degree v : ℤ) =
      (if c ∈ C.incidentColorSet v then (1 : ℤ) else 0) +
        (if hv : v ∈ A then if heavy v hv = c then (k : ℤ) else 0 else 0) := by
  split_ifs with hc hvA hceq
  · have hdeg : (C.labelGraph c).degree v = k + 1 := by
      rw [← hceq]
      exact hheavy v hvA
    rw [hdeg]
    push_cast
    ring
  · have hvdeg : G.degree v = 2 * k := hA v hvA
    have hspec := heavyColor_spec hk hG hnoiso hC hlt hvdeg
    have hheq : heavy v hvA = heavyColor hk hG hnoiso hC hlt hvdeg :=
      eq_heavyColor_of_degree_eq hk hG hnoiso hC hlt hvdeg (hheavy v hvA)
    have hc_ne : c ≠ heavyColor hk hG hnoiso hC hlt hvdeg := fun h ↦ hceq (hheq.trans h.symm)
    rw [hspec.2 c hc hc_ne]
    simp
  · have hvdeg : G.degree v = k := hnotA v hvA
    rw [degree_labelGraph_eq_one_of_degree_eq hG hnoiso hC hlt hvdeg hc]
    simp
  · have hdeg0 := degree_labelGraph_eq_zero_of_notMem_incidentColorSet C hc
    rename_i hvA' hceq'
    have hhpos := hheavy v hvA'
    rw [hceq', hdeg0] at hhpos
    omega
  · rw [degree_labelGraph_eq_zero_of_notMem_incidentColorSet C hc]
    simp
  · rw [degree_labelGraph_eq_zero_of_notMem_incidentColorSet C hc]
    simp

private lemma card_induce_mono_sum_le {V K : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq K]
    (C : G.EdgeLabeling K) (X : Finset V) (S : Finset K) :
    ∑ c ∈ S, #((C.labelGraph c).induce (X : Set V)).edgeFinset ≤
      #(G.induce (X : Set V)).edgeFinset := by
  classical
  let edgeColor : G.edgeSet → K := C
  let lift : X → V := Subtype.val
  have hpart : ∀ c ∈ S,
      #((C.labelGraph c).induce (X : Set V)).edgeFinset =
        #{e ∈ (G.induce (X : Set V)).edgeFinset |
          ∃ he : e.map lift ∈ G.edgeSet, edgeColor ⟨e.map lift, he⟩ = c} := by
    intro c _
    refine Finset.card_bij (fun e _ ↦ e) ?_ ?_ ?_
    · rintro ⟨x, y⟩ he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
        EdgeLabeling.labelGraph_adj] at he
      obtain ⟨hx, hcol⟩ := he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj]
      refine ⟨hx, ?_⟩
      have hmem : s(x.1, y.1) ∈ G.edgeSet := hx
      refine ⟨by simpa [lift] using hmem, ?_⟩
      simpa [lift, edgeColor] using hcol
    · intro e₁ _ e₂ _ h
      exact h
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨x, y⟩
      obtain ⟨hadj, _, hcol⟩ := he
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at hadj
      refine ⟨s(x, y), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
        EdgeLabeling.labelGraph_adj]
      exact ⟨hadj, by simpa [lift, edgeColor] using hcol⟩
  have hsum :
      ∑ c ∈ S, #{e ∈ (G.induce (X : Set V)).edgeFinset |
          ∃ he : e.map lift ∈ G.edgeSet, edgeColor ⟨e.map lift, he⟩ = c} ≤
        #(G.induce (X : Set V)).edgeFinset := by
    have hdisj : (S : Set K).PairwiseDisjoint fun c ↦
        {e ∈ (G.induce (X : Set V)).edgeFinset |
          ∃ he : e.map lift ∈ G.edgeSet, edgeColor ⟨e.map lift, he⟩ = c} := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro e h₁ h₂
      obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp h₁
      obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h₂
      exact hne (hc1.symm.trans hc2)
    have hsub : S.biUnion (fun c ↦
        {e ∈ (G.induce (X : Set V)).edgeFinset |
          ∃ he : e.map lift ∈ G.edgeSet, edgeColor ⟨e.map lift, he⟩ = c}) ⊆
        (G.induce (X : Set V)).edgeFinset := by
      intro e he
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hc).1
    calc ∑ c ∈ S, #{e ∈ (G.induce (X : Set V)).edgeFinset |
            ∃ he : e.map lift ∈ G.edgeSet, edgeColor ⟨e.map lift, he⟩ = c}
        = (S.biUnion fun c ↦
            {e ∈ (G.induce (X : Set V)).edgeFinset |
              ∃ he : e.map lift ∈ G.edgeSet, edgeColor ⟨e.map lift, he⟩ = c}).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ #(G.induce (X : Set V)).edgeFinset := Finset.card_le_card hsub
  exact (Finset.sum_congr rfl hpart).le.trans hsum

private lemma labelGraph_partition_diff {V K : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype K] [DecidableEq K]
    {k : ℕ} (hk : 2 ≤ k) (hG : G.IsZeroModGraph k) (hnoiso : ∀ v : V, 0 < G.degree v)
    {C : G.EdgeLabeling K} (hC : C.IsModularEdgeColoring k) (hlt : Fintype.card K < 2 * k)
    (X Y A : Finset V) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ)
    (hAX : A ⊆ X) (hA : ∀ v ∈ A, G.degree v = 2 * k) (hnotA : ∀ v ∉ A, G.degree v = k)
    (heavy : ∀ v, v ∈ A → K)
    (hheavy : ∀ (v : V) (hv : v ∈ A), (C.labelGraph (heavy v hv)).degree v = k + 1)
    [∀ v c, Decidable (c ∈ C.incidentColorSet v)] (c : K) :
    (#{v ∈ X | c ∈ C.incidentColorSet v} : ℤ) +
        (k : ℤ) * (#{v ∈ A.attach | heavy v.1 v.2 = c} : ℤ) -
        (#{v ∈ Y | c ∈ C.incidentColorSet v} : ℤ) =
      2 * ((#((C.labelGraph c).induce (X : Set V)).edgeFinset : ℤ) -
        (#((C.labelGraph c).induce (Y : Set V)).edgeFinset : ℤ)) := by
  classical
  have hpart_diff := SimpleGraph.sum_degree_sub_sum_degree_eq_two_mul_induce
    (C.labelGraph c) X Y hdisj huniv
  have hsumX :
      ∑ v ∈ X, ((C.labelGraph c).degree v : ℤ) =
        (#{v ∈ X | c ∈ C.incidentColorSet v} : ℤ) +
          (k : ℤ) * (#{v ∈ A.attach | heavy v.1 v.2 = c} : ℤ) := by
    have hstep : ∑ v ∈ X, ((C.labelGraph c).degree v : ℤ) =
        ∑ v ∈ X, ((if c ∈ C.incidentColorSet v then (1 : ℤ) else 0) +
          (if hv : v ∈ A then if heavy v hv = c then (k : ℤ) else 0 else 0)) :=
      Finset.sum_congr rfl fun v _ ↦
        degree_labelGraph_eq_sum_color_deg_case hk hG hnoiso hC hlt
          A hA hnotA heavy hheavy c v
    rw [hstep, Finset.sum_add_distrib]
    have h1 : ∑ v ∈ X, (if c ∈ C.incidentColorSet v then (1 : ℤ) else 0) =
        (#{v ∈ X | c ∈ C.incidentColorSet v} : ℤ) := by
      simp
    have h2 : ∑ v ∈ X, (if hv : v ∈ A then if heavy v hv = c then (k : ℤ) else 0 else 0) =
        (k : ℤ) * (#{v ∈ A.attach | heavy v.1 v.2 = c} : ℤ) := by
      rw [← Finset.sum_subset hAX]
      · have hattach :
            ∑ v ∈ A.attach, (if heavy v.1 v.2 = c then (k : ℤ) else 0) =
              ∑ v ∈ A, (if hv : v ∈ A then if heavy v hv = c then (k : ℤ) else 0 else 0) := by
          refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_attach A _, rfl⟩)
            (fun v _ ↦ by simp [v.2])
        rw [← hattach]
        simp only [Finset.sum_ite, Finset.sum_const]
        ring
      · intro v _ hvnotA
        simp [hvnotA]
    rw [h1, h2]
  have hsumY : ∑ v ∈ Y, ((C.labelGraph c).degree v : ℤ) =
      (#{v ∈ Y | c ∈ C.incidentColorSet v} : ℤ) := by
    have hstep : ∑ v ∈ Y, ((C.labelGraph c).degree v : ℤ) =
        ∑ v ∈ Y, (if c ∈ C.incidentColorSet v then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun v hvY ↦ ?_
      have hvnotA : v ∉ A := fun hvA ↦ Finset.disjoint_left.mp hdisj (hAX hvA) hvY
      have h := degree_labelGraph_eq_sum_color_deg_case hk hG hnoiso hC hlt
        A hA hnotA heavy hheavy c v
      simpa [hvnotA] using h
    rw [hstep]
    simp
  rw [hsumX, hsumY] at hpart_diff
  exact hpart_diff

private lemma sum_incident_count_X_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q k t : ℕ}
    (hG : G.IsZeroModGraph k) (hnoiso : ∀ v : V, 0 < G.degree v)
    {C : G.EdgeLabeling (Fin q)} (hC : C.IsModularEdgeColoring k) (hlt : q < 2 * k)
    (X : Finset V) (hX : #X = 2 * k - t) (ht_le : t ≤ 2 * k)
    [∀ v (c : Fin q), Decidable (c ∈ C.incidentColorSet v)] :
    ∑ c : Fin q, (#{v ∈ X | c ∈ C.incidentColorSet v} : ℤ) =
      (k : ℤ) * (2 * (k : ℤ) - t) := by
  have hlt_card : Fintype.card (Fin q) < 2 * k := by simpa using hlt
  have hnat : ∑ c : Fin q, #{v ∈ X | c ∈ C.incidentColorSet v} = ∑ v ∈ X, C.colorDegree v := by
    have heq : ∀ v ∈ X,
        ∑ c : Fin q, (if c ∈ C.incidentColorSet v then 1 else 0) = C.colorDegree v := by
      intro v _
      let S : Finset (Fin q) := (C.finite_incidentColorSet_of_finite v).toFinset
      have hfin : ∑ c : Fin q, (if c ∈ C.incidentColorSet v then 1 else 0) = S.card := by
        have h1 : ∑ c : Fin q, (if c ∈ C.incidentColorSet v then 1 else 0) =
            ∑ c : Fin q, (if c ∈ S then 1 else 0) :=
          Finset.sum_congr rfl fun c _ ↦ by simp [S]
        rw [h1, Finset.sum_boole]
        simp
      rw [hfin, incidentColorFinset_card_eq]
    have hstep : ∀ c : Fin q,
        #{v ∈ X | c ∈ C.incidentColorSet v} =
          ∑ v ∈ X, (if c ∈ C.incidentColorSet v then 1 else 0) :=
      fun c ↦ by simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl heq
  have hdeg_sum : ∑ v ∈ X, C.colorDegree v = k * (2 * k - t) := by
    have : ∑ v ∈ X, C.colorDegree v = ∑ _v ∈ X, k :=
      Finset.sum_congr rfl fun v _ ↦ colorDegree_eq_of_lt_two_mul hG hnoiso hC hlt_card v
    rw [this, Finset.sum_const, hX, smul_eq_mul, mul_comm]
  have hnat_z :
      ∑ c : Fin q, (#{v ∈ X | c ∈ C.incidentColorSet v} : ℤ) =
        ((∑ c : Fin q, #{v ∈ X | c ∈ C.incidentColorSet v} : ℕ) : ℤ) := by
    simp [Nat.cast_sum]
  rw [hnat_z, hnat, hdeg_sum]
  push_cast [ht_le]
  ring

private lemma ceil_term_le_k {k t pX : ℕ} (ht_pos : 1 ≤ t) (ht_lt : t ≤ k - 1) :
    ⌈((t : ℤ) * ((k : ℤ) - t) - 2 * (pX : ℤ) : ℝ) / (2 * (k : ℝ) - t)⌉ ≤ (k : ℤ) := by
  have hk2 : 2 ≤ k := by omega
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) - t := by
    have : (t : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ k)
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  rw [Int.ceil_le, div_le_iff₀ hden_pos]
  have hp_nonneg : (0 : ℝ) ≤ (pX : ℝ) := Nat.cast_nonneg _
  have ht_le_k : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : t ≤ k)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  push_cast
  nlinarith

/-- For `1 ≤ t ≤ k - 1`, if a finite graph `G` has vertex partition `V = X ⊔ Y` with
`#X = 2k - t` and `#Y = 2k`, and `A ⊆ X` has `#A = t` such that every vertex in `A` has degree
`2k` and every vertex outside `A` has degree `k`, then `G.modChromaticIndex k` is at least
`k + max 0 ⌈(t(k - t) - 2 e(G[X])) / (2k - t)⌉`. -/
theorem general_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ} (ht_pos : 1 ≤ t) (ht_lt : t ≤ k - 1)
    (X Y A : Finset V) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ)
    (hX : #X = 2 * k - t) (hY : #Y = 2 * k) (hAX : A ⊆ X) (hA_card : #A = t)
    (hA_deg : ∀ v ∈ A, G.degree v = 2 * k) (hnotA_deg : ∀ v ∉ A, G.degree v = k) :
    (k : ℤ) + max 0
        ⌈((t : ℤ) * ((k : ℤ) - t) - 2 * (#(G.induce (X : Set V)).edgeFinset : ℤ) : ℝ) /
          (2 * (k : ℝ) - t)⌉ ≤
      ((G.modChromaticIndex k).toNat : ℤ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) - t := by
    have : (t : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ k)
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  set q : ℕ := (G.modChromaticIndex k).toNat
  by_cases hq2k : 2 * k ≤ q
  · have hq_int : (2 : ℤ) * k ≤ (q : ℤ) := by exact_mod_cast hq2k
    have hmax_le := max_le (Nat.cast_nonneg (α := ℤ) k)
      (ceil_term_le_k (pX := #(G.induce (X : Set V)).edgeFinset) ht_pos ht_lt)
    linarith
  · have hlt : q < 2 * k := by omega
    obtain ⟨C, hC⟩ := G.exists_isModularEdgeColoring_toNat k
    have hG_zero : G.IsZeroModGraph k := by
      rw [SimpleGraph.isZeroModGraph_iff_forall_degree]
      intro v
      by_cases hv : v ∈ A
      · rw [hA_deg v hv]; exact dvd_mul_left k 2
      · rw [hnotA_deg v hv]
    have hnoiso : ∀ v : V, 0 < G.degree v := by
      intro v
      by_cases hv : v ∈ A
      · rw [hA_deg v hv]; omega
      · rw [hnotA_deg v hv]; omega
    have hlt_card : Fintype.card (Fin q) < 2 * k := by simpa using hlt
    let heavy : ∀ v, v ∈ A → Fin q := fun v hv ↦
      heavyColor hk2 hG_zero hnoiso hC hlt_card (hA_deg v hv)
    have hheavy_spec : ∀ (v : V) (hv : v ∈ A), (C.labelGraph (heavy v hv)).degree v = k + 1 :=
      fun v hv ↦ (heavyColor_spec hk2 hG_zero hnoiso hC hlt_card (hA_deg v hv)).1
    let NX : Fin q → ℕ := fun c ↦ #{v ∈ X | c ∈ C.incidentColorSet v}
    let NY : Fin q → ℕ := fun c ↦ #{v ∈ Y | c ∈ C.incidentColorSet v}
    let mu : Fin q → ℕ := fun c ↦ #{v ∈ A.attach | heavy v.1 v.2 = c}
    let eX : Fin q → ℕ := fun c ↦ #((C.labelGraph c).induce (X : Set V)).edgeFinset
    let eY : Fin q → ℕ := fun c ↦ #((C.labelGraph c).induce (Y : Set V)).edgeFinset
    have hdeg_diff_c : ∀ c : Fin q,
        (NX c : ℤ) + (k : ℤ) * (mu c : ℤ) - (NY c : ℤ) =
          2 * ((eX c : ℤ) - (eY c : ℤ)) :=
      labelGraph_partition_diff hk2 hG_zero hnoiso hC hlt_card X Y A hdisj huniv hAX hA_deg
        hnotA_deg heavy hheavy_spec
    let Ch : Finset (Fin q) := Finset.univ.filter fun c ↦ 0 < mu c
    have hmu_sum : ∑ c ∈ Ch, mu c = t := by
      have htot : ∑ c : Fin q, mu c = t := by
        rw [← hA_card, ← Finset.card_attach (s := A)]
        symm
        exact Finset.card_eq_sum_card_fiberwise (f := fun v : A ↦ heavy v.1 v.2)
          (fun _ _ ↦ Finset.mem_univ _)
      rw [← htot]
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
      simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
      exact hc
    have hCh_card : Ch.card ≤ t := by
      have hle : ∑ _c ∈ Ch, 1 ≤ ∑ c ∈ Ch, mu c := Finset.sum_le_sum fun c hc ↦
        (Finset.mem_filter.mp hc).2
      simpa [hmu_sum] using hle
    have hNX_non_heavy : ∀ c ∉ Ch, (NX c : ℤ) ≤ 2 * (k : ℤ) - t := by
      intro c _
      have hle : NX c ≤ #X := Finset.card_le_card (Finset.filter_subset _ X)
      rw [hX] at hle
      have hle_z : (NX c : ℤ) ≤ ((2 * k - t : ℕ) : ℤ) := by exact_mod_cast hle
      have : ((2 * k - t : ℕ) : ℤ) = 2 * (k : ℤ) - t := by omega
      rwa [this] at hle_z
    have hNX_heavy :
        ∀ c ∈ Ch, (NX c : ℤ) ≤ 2 * (k : ℤ) - (k : ℤ) * (mu c : ℤ) + 2 * (eX c : ℤ) := by
      intro c _
      have hNY_le : NY c ≤ 2 * k := by
        rw [← hY]
        exact Finset.card_le_card (Finset.filter_subset _ Y)
      have hNY_z : (NY c : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast hNY_le
      have heY_nonneg : (0 : ℤ) ≤ (eY c : ℤ) := Nat.cast_nonneg _
      have hdiff := hdeg_diff_c c
      linarith
    have hcountX : ∑ c : Fin q, (NX c : ℤ) = (k : ℤ) * (2 * (k : ℤ) - t) :=
      sum_incident_count_X_eq hG_zero hnoiso hC hlt X hX (by omega)
    have hsplit_sum :
        ∑ c : Fin q, (NX c : ℤ) =
          ∑ c ∈ Finset.univ \ Ch, (NX c : ℤ) + ∑ c ∈ Ch, (NX c : ℤ) :=
      (Finset.sum_sdiff (Finset.subset_univ Ch)).symm
    have hbound1 :
        ∑ c ∈ Finset.univ \ Ch, (NX c : ℤ) ≤
          ((q : ℤ) - (Ch.card : ℤ)) * (2 * (k : ℤ) - t) := by
      have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)) \ Ch) fun c hc ↦
        hNX_non_heavy c (Finset.mem_sdiff.mp hc).2
      have hcard_sdiff : ((Finset.univ \ Ch : Finset (Fin q)).card : ℤ) = (q : ℤ) - Ch.card := by
        have hle' : Ch.card ≤ (Finset.univ : Finset (Fin q)).card :=
          Finset.card_le_card (Finset.subset_univ Ch)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Ch), Nat.cast_sub hle',
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff] at hle
      exact hle
    have hbound2 :
        ∑ c ∈ Ch, (NX c : ℤ) ≤
          (Ch.card : ℤ) * (2 * (k : ℤ)) - (k : ℤ) * (t : ℤ) +
            2 * (#(G.induce (X : Set V)).edgeFinset : ℤ) := by
      have hle := Finset.sum_le_sum fun c hc ↦ hNX_heavy c hc
      have hsum_rhs :
          ∑ c ∈ Ch, (2 * (k : ℤ) - (k : ℤ) * (mu c : ℤ) + 2 * (eX c : ℤ)) =
            (Ch.card : ℤ) * (2 * (k : ℤ)) - (k : ℤ) * (∑ c ∈ Ch, (mu c : ℤ)) +
              2 * ∑ c ∈ Ch, (eX c : ℤ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      have heX_le : ∑ c ∈ Ch, (eX c : ℤ) ≤ (#(G.induce (X : Set V)).edgeFinset : ℤ) := by
        exact_mod_cast card_induce_mono_sum_le C X Ch
      have hmu_z : ∑ c ∈ Ch, (mu c : ℤ) = (t : ℤ) := by exact_mod_cast hmu_sum
      rw [hsum_rhs, hmu_z] at hle
      linarith
    have hmaster :
        (k : ℤ) * (2 * (k : ℤ) - t) ≤
          (q : ℤ) * (2 * (k : ℤ) - t) + (Ch.card : ℤ) * (t : ℤ) - (k : ℤ) * (t : ℤ) +
            2 * (#(G.induce (X : Set V)).edgeFinset : ℤ) := by
      rw [hcountX] at hsplit_sum
      linarith
    have hCh_t : (Ch.card : ℤ) * (t : ℤ) ≤ (t : ℤ) * (t : ℤ) := by
      have h1 : (Ch.card : ℤ) ≤ (t : ℤ) := by exact_mod_cast hCh_card
      have h2 : (0 : ℤ) ≤ (t : ℤ) := Nat.cast_nonneg t
      nlinarith
    have hmaster2 :
        ((q : ℤ) - k) * (2 * (k : ℤ) - t) ≥
          (t : ℤ) * ((k : ℤ) - t) - 2 * (#(G.induce (X : Set V)).edgeFinset : ℤ) := by
      linarith
    have hkq : k ≤ q := by
      obtain ⟨a, _⟩ := Finset.card_pos.mp (by rw [hA_card]; omega)
      refine SimpleGraph.le_toNat_modChromaticIndex_of_isZeroModGraph hG_zero fun hbot ↦ ?_
      have h0 : G.degree a = 0 := by simp [hbot]
      have hpos := hnoiso a
      omega
    have hceil_le :
        ⌈((t : ℤ) * ((k : ℤ) - t) - 2 * (#(G.induce (X : Set V)).edgeFinset : ℤ) : ℝ) /
            (2 * (k : ℝ) - t)⌉ ≤ (q : ℤ) - k := by
      rw [Int.ceil_le, div_le_iff₀ hden_pos]
      exact_mod_cast hmaster2
    have hmax : max 0
        ⌈((t : ℤ) * ((k : ℤ) - t) - 2 * (#(G.induce (X : Set V)).edgeFinset : ℤ) : ℝ) /
            (2 * (k : ℝ) - t)⌉ ≤ (q : ℤ) - k :=
      max_le (by omega) hceil_le
    dsimp only [q] at hmax
    omega

/-- In the setup of `general_lower_bound`, the two induced subgraphs `G[X]` and `G[Y]` contain the
same number of edges (`e(G[X]) = e(G[Y])`). -/
theorem card_edgeFinset_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ}
    (X Y A : Finset V) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ)
    (hX : #X = 2 * k - t) (hY : #Y = 2 * k) (hAX : A ⊆ X) (hA_card : #A = t)
    (hA_deg : ∀ v ∈ A, G.degree v = 2 * k) (hnotA_deg : ∀ v ∉ A, G.degree v = k)
    (ht_le : t ≤ 2 * k) :
    #(G.induce (X : Set V)).edgeFinset = #(G.induce (Y : Set V)).edgeFinset := by
  classical
  have hdiff := SimpleGraph.sum_degree_sub_sum_degree_eq_two_mul_induce G X Y hdisj huniv
  have hsumX : ∑ v ∈ X, (G.degree v : ℤ) = 2 * (k : ℤ) ^ 2 := by
    have hsplit : ∑ v ∈ X, (G.degree v : ℤ) =
        ∑ v ∈ X \ A, (G.degree v : ℤ) + ∑ v ∈ A, (G.degree v : ℤ) :=
      (Finset.sum_sdiff (f := fun v ↦ (G.degree v : ℤ)) hAX).symm
    have h1 : ∑ v ∈ X \ A, (G.degree v : ℤ) = ((X \ A).card : ℤ) * k := by
      have heq : ∀ v ∈ X \ A, (G.degree v : ℤ) = k := fun v hv ↦ by
        exact_mod_cast hnotA_deg v (Finset.mem_sdiff.mp hv).2
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ v ∈ A, (G.degree v : ℤ) = (t : ℤ) * (2 * k) := by
      have heq : ∀ v ∈ A, (G.degree v : ℤ) = 2 * k := fun v hv ↦ by
        exact_mod_cast hA_deg v hv
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hA_card]
    have ht_le_X : t ≤ 2 * k - t := by
      have := Finset.card_le_card hAX
      omega
    have hcard_sdiff : ((X \ A).card : ℤ) = 2 * (k : ℤ) - 2 * t := by
      rw [Finset.card_sdiff_of_subset hAX, hX, hA_card]
      omega
    rw [hsplit, h1, h2, hcard_sdiff]
    ring
  have hsumY : ∑ v ∈ Y, (G.degree v : ℤ) = 2 * (k : ℤ) ^ 2 := by
    have heq : ∀ v ∈ Y, (G.degree v : ℤ) = k := fun v hv ↦
      mod_cast hnotA_deg v fun hvA ↦ Finset.disjoint_left.mp hdisj (hAX hvA) hv
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hY]
    push_cast
    ring
  rw [hsumX, hsumY] at hdiff
  omega

end GeneralLowerBound

/-! ### 3. Optimal Part Size `t_k` and Asymptotic Main Theorem (`lem:choice-t`, `thm1`) -/

section ChoiceTAndMainTheorem

private lemma theta_pos_and_lt {k : ℕ} (hk : 2 ≤ k) :
    0 < theta k ∧ theta k < (k : ℝ) - 1 := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hupper : Real.sqrt (8 * (k : ℝ) ^ 2 + 1) < 4 * (k : ℝ) - 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hlower : 2 * (k : ℝ) + 1 < Real.sqrt (8 * (k : ℝ) ^ 2 + 1) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * (k : ℝ) + 1)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith
  rw [theta_apply]
  constructor <;> linarith

/-- Bounds `1 ≤ tSeq k` and `tSeq k ≤ k - 1` for all `k ≥ 2`. -/
theorem tSeq_bounds {k : ℕ} (hk : 2 ≤ k) : 1 ≤ tSeq k ∧ tSeq k ≤ k - 1 := by
  obtain ⟨hpos, hlt⟩ := theta_pos_and_lt hk
  have hceil_pos : (0 : ℤ) < ⌈theta k⌉ := Int.ceil_pos.mpr hpos
  have hceil_le : ⌈theta k⌉ ≤ ((k - 1 : ℕ) : ℤ) := by
    rw [Int.ceil_le]
    have hk1 : (1 : ℕ) ≤ k := by omega
    have hcast : (((k - 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) - 1 := by
      push_cast [hk1]
      ring
    rw [hcast]
    exact hlt.le
  have ht_eq : (tSeq k : ℤ) = ⌈theta k⌉ := by
    rw [tSeq_apply, Int.toNat_of_nonneg hceil_pos.le]
  omega

private lemma gFun_step_identity {k t : ℕ} (hk3 : 3 ≤ k) (h2 : t ≤ k - 2) :
    gFun k (t + 1) - gFun k t =
      ((t : ℝ) ^ 2 + (1 - 4 * (k : ℝ)) * t + 2 * (k : ℝ) ^ 2 - 2 * k) /
        ((2 * (k : ℝ) - t) * (2 * (k : ℝ) - t - 1)) := by
  have ht_le : (t : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : t + 2 ≤ k)
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hden1 : (2 * (k : ℝ) - t) ≠ 0 := by linarith
  have hden2 : (2 * (k : ℝ) - (t : ℝ) - 1) ≠ 0 := by linarith
  rw [gFun_apply, gFun_apply]
  have hcast_t1 : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  rw [hcast_t1]
  have hden3 : 2 * (k : ℝ) - ((t : ℝ) + 1) = 2 * (k : ℝ) - t - 1 := by ring
  rw [hden3, div_sub_div _ _ hden2 hden1,
    div_eq_div_iff (mul_ne_zero hden2 hden1) (mul_ne_zero hden1 hden2)]
  ring

private lemma step_num_pos_of_lt_theta {k t : ℕ} (hk : 3 ≤ k) (hlt : (t : ℝ) < theta k) :
    0 < (t : ℝ) ^ 2 + (1 - 4 * (k : ℝ)) * t + 2 * (k : ℝ) ^ 2 - 2 * k := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_nonneg : 0 ≤ 8 * (k : ℝ) ^ 2 + 1 := by positivity
  have hsqrt : Real.sqrt (8 * (k : ℝ) ^ 2 + 1) ^ 2 = 8 * (k : ℝ) ^ 2 + 1 :=
    Real.sq_sqrt hr_nonneg
  have htheta2 : theta k < (4 * (k : ℝ) - 1 + Real.sqrt (8 * (k : ℝ) ^ 2 + 1)) / 2 := by
    rw [theta_apply]
    have hsp : 0 < Real.sqrt (8 * (k : ℝ) ^ 2 + 1) := Real.sqrt_pos_of_pos (by positivity)
    linarith
  have hfac :
      (t : ℝ) ^ 2 + (1 - 4 * (k : ℝ)) * t + 2 * (k : ℝ) ^ 2 - 2 * k =
        (theta k - t) * ((4 * (k : ℝ) - 1 + Real.sqrt (8 * (k : ℝ) ^ 2 + 1)) / 2 - t) := by
    rw [theta_apply]
    linear_combination hsqrt / 4
  rw [hfac]
  exact mul_pos (by linarith) (by linarith)

private lemma step_num_le_zero_of_theta_le {k t : ℕ} (hk : 3 ≤ k) (ht : t ≤ k - 2)
    (hle : theta k ≤ (t : ℝ)) :
    (t : ℝ) ^ 2 + (1 - 4 * (k : ℝ)) * t + 2 * (k : ℝ) ^ 2 - 2 * k ≤ 0 := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_nonneg : 0 ≤ 8 * (k : ℝ) ^ 2 + 1 := by positivity
  have hsqrt : Real.sqrt (8 * (k : ℝ) ^ 2 + 1) ^ 2 = 8 * (k : ℝ) ^ 2 + 1 :=
    Real.sq_sqrt hr_nonneg
  have hother : (t : ℝ) < (4 * (k : ℝ) - 1 + Real.sqrt (8 * (k : ℝ) ^ 2 + 1)) / 2 := by
    have htk : (t : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : t + 2 ≤ k)
    have hsp : 0 ≤ Real.sqrt (8 * (k : ℝ) ^ 2 + 1) := Real.sqrt_nonneg _
    linarith
  have hfac :
      (t : ℝ) ^ 2 + (1 - 4 * (k : ℝ)) * t + 2 * (k : ℝ) ^ 2 - 2 * k =
        (theta k - t) * ((4 * (k : ℝ) - 1 + Real.sqrt (8 * (k : ℝ) ^ 2 + 1)) / 2 - t) := by
    rw [theta_apply]
    linear_combination hsqrt / 4
  rw [hfac]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Optimality of `tSeq k`: `g_k(t) ≤ g_k(t_k)` for every integer `1 ≤ t ≤ k - 1`. -/
theorem gFun_le_gFun_tSeq {k t : ℕ} (hk : 2 ≤ k) (ht1 : 1 ≤ t) (ht2 : t ≤ k - 1) :
    gFun k t ≤ gFun k (tSeq k) := by
  by_cases hk2 : k = 2
  · subst hk2
    have ht_eq : t = 1 := by omega
    have htseq : tSeq 2 = 1 := by
      have h := tSeq_bounds (k := 2) (by omega)
      omega
    rw [ht_eq, htseq]
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨htk1, htk2⟩ := tSeq_bounds hk
    have hstep_pos : ∀ s : ℕ, 1 ≤ s → s + 1 ≤ tSeq k → gFun k s ≤ gFun k (s + 1) := by
      intro s _ hs2
      have hs_lt_k1 : s ≤ k - 2 := by omega
      have hs_lt_theta : (s : ℝ) < theta k := by
        have hs_lt_int : (s : ℤ) < ⌈theta k⌉ := by
          have : (tSeq k : ℤ) = ⌈theta k⌉ := by
            rw [tSeq_apply, Int.toNat_of_nonneg (Int.ceil_pos.mpr (theta_pos_and_lt hk).1).le]
          omega
        exact Int.lt_ceil.mp hs_lt_int
      have hdiff := gFun_step_identity hk3 hs_lt_k1
      have hnum := step_num_pos_of_lt_theta hk3 hs_lt_theta
      have hden : 0 < (2 * (k : ℝ) - s) * (2 * (k : ℝ) - s - 1) := by
        have hsk : (s : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : s + 2 ≤ k)
        have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        exact mul_pos (by linarith) (by linarith)
      have : 0 < gFun k (s + 1) - gFun k s := by rw [hdiff]; exact div_pos hnum hden
      linarith
    have hstep_neg : ∀ s : ℕ, tSeq k ≤ s → s ≤ k - 2 → gFun k (s + 1) ≤ gFun k s := by
      intro s hs1 hs2
      have htheta_le : theta k ≤ (s : ℝ) := by
        have : (tSeq k : ℤ) = ⌈theta k⌉ := by
          rw [tSeq_apply, Int.toNat_of_nonneg (Int.ceil_pos.mpr (theta_pos_and_lt hk).1).le]
        have hceil_le_s : ⌈theta k⌉ ≤ (s : ℤ) := by omega
        exact Int.ceil_le.mp hceil_le_s
      have hdiff := gFun_step_identity hk3 hs2
      have hnum := step_num_le_zero_of_theta_le hk3 hs2 htheta_le
      have hden : 0 < (2 * (k : ℝ) - s) * (2 * (k : ℝ) - s - 1) := by
        have hsk : (s : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : s + 2 ≤ k)
        have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        exact mul_pos (by linarith) (by linarith)
      have : gFun k (s + 1) - gFun k s ≤ 0 := by
        rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
      linarith
    rcases le_or_gt t (tSeq k) with hle | hlt
    · have hup : ∀ d : ℕ, t + d ≤ tSeq k → gFun k t ≤ gFun k (t + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 : gFun k (t + d) ≤ gFun k (t + d + 1) :=
            hstep_pos (t + d) (by omega) (by omega)
          exact (ih (by omega)).trans h1
      have hsub := hup (tSeq k - t) (by omega)
      have heq : t + (tSeq k - t) = tSeq k := by omega
      rwa [heq] at hsub
    · have hdown : ∀ d : ℕ, tSeq k + d ≤ k - 1 → gFun k (tSeq k + d) ≤ gFun k (tSeq k) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 : gFun k (tSeq k + d + 1) ≤ gFun k (tSeq k + d) :=
            hstep_neg (tSeq k + d) (Nat.le_add_right _ _) (by omega)
          exact h1.trans (ih (by omega))
      have hsub := hdown (t - tSeq k) (by omega)
      have heq : tSeq k + (t - tSeq k) = t := by omega
      rwa [heq] at hsub

private lemma tendsto_theta_div :
    Tendsto (fun k : ℕ ↦ theta k / (k : ℝ)) atTop (𝓝 (2 - Real.sqrt 2)) := by
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (8 + 1 / (k : ℝ) ^ 2)) atTop (𝓝 (Real.sqrt 8)) := by
    have h8 : Tendsto (fun k : ℕ ↦ (8 : ℝ) + 1 / (k : ℝ) ^ 2) atTop (𝓝 (8 + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hsq : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsq
      simpa [one_div] using hinv
    have hcont : Tendsto (fun k : ℕ ↦ Real.sqrt ((8 : ℝ) + 1 / (k : ℝ) ^ 2)) atTop
        (𝓝 (Real.sqrt (8 + 0))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp h8
    simpa using hcont
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hkinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hmain : Tendsto (fun k : ℕ ↦ (4 - (1 : ℝ) / k - Real.sqrt (8 + 1 / (k : ℝ) ^ 2)) / 2)
      atTop (𝓝 ((4 - 0 - 2 * Real.sqrt 2) / 2)) :=
    ((tendsto_const_nhds.sub hkinv).sub (hsqrt8 ▸ hsqrt)).div_const 2
  have hlim : (4 - 0 - 2 * Real.sqrt 2) / 2 = 2 - Real.sqrt 2 := by ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [theta_apply]
  have hsq : Real.sqrt (8 * (k : ℝ) ^ 2 + 1) = (k : ℝ) * Real.sqrt (8 + 1 / (k : ℝ) ^ 2) := by
    have heq : 8 * (k : ℝ) ^ 2 + 1 = (k : ℝ) ^ 2 * (8 + 1 / (k : ℝ) ^ 2) := by
      field_simp
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq hk_pos.le]
  rw [hsq]
  field_simp

/-- Asymptotic limit `t_k / k → 2 - √2` as `k → ∞`. -/
theorem tendsto_tSeq_div :
    Tendsto (fun k : ℕ ↦ (tSeq k : ℝ) / (k : ℝ)) atTop (𝓝 (2 - Real.sqrt 2)) := by
  have hdiff : Tendsto (fun k : ℕ ↦ ((tSeq k : ℝ) - theta k) / (k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hceil_pos := Int.ceil_pos.mpr (theta_pos_and_lt hk).1
      have ht_eq : (tSeq k : ℤ) = ⌈theta k⌉ := by
        rw [tSeq_apply, Int.toNat_of_nonneg hceil_pos.le]
      have hle : theta k ≤ (tSeq k : ℝ) := by
        exact_mod_cast (Int.le_ceil (theta k) : theta k ≤ (⌈theta k⌉ : ℝ)).trans_eq
          (congrArg Int.cast ht_eq.symm)
      exact div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg k)
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hceil_pos := Int.ceil_pos.mpr (theta_pos_and_lt hk).1
      have ht_eq : (tSeq k : ℤ) = ⌈theta k⌉ := by
        rw [tSeq_apply, Int.toNat_of_nonneg hceil_pos.le]
      have hlt : (tSeq k : ℝ) < theta k + 1 := by
        have h := Int.ceil_lt_add_one (theta k)
        exact_mod_cast ht_eq.symm ▸ h
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
  have hsum : Tendsto (fun k : ℕ ↦ theta k / (k : ℝ) + ((tSeq k : ℝ) - theta k) / (k : ℝ))
      atTop (𝓝 ((2 - Real.sqrt 2) + 0)) :=
    tendsto_theta_div.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k _
  ring

/-- Asymptotic limit `g_k(t_k) / k → 3 - 2√2` as `k → ∞`. -/
theorem tendsto_gFun_tSeq_div :
    Tendsto (fun k : ℕ ↦ gFun k (tSeq k) / (k : ℝ)) atTop (𝓝 (3 - 2 * Real.sqrt 2)) := by
  have hdiv :
      Tendsto (fun k : ℕ ↦
        ((tSeq k : ℝ) / k) * (1 - (tSeq k : ℝ) / k) / (2 - (tSeq k : ℝ) / k))
        atTop (𝓝 ((2 - Real.sqrt 2) * (1 - (2 - Real.sqrt 2)) / (2 - (2 - Real.sqrt 2)))) := by
    have hnum : Tendsto (fun k : ℕ ↦ ((tSeq k : ℝ) / k) * (1 - (tSeq k : ℝ) / k)) atTop
        (𝓝 ((2 - Real.sqrt 2) * (1 - (2 - Real.sqrt 2)))) :=
      tendsto_tSeq_div.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_tSeq_div)
    have hden : Tendsto (fun k : ℕ ↦ (2 : ℝ) - (tSeq k : ℝ) / k) atTop
        (𝓝 (2 - (2 - Real.sqrt 2))) :=
      (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_tSeq_div
    exact hnum.div hden (by
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
      linarith)
  have hval : (2 - Real.sqrt 2) * (1 - (2 - Real.sqrt 2)) / (2 - (2 - Real.sqrt 2)) =
      3 - 2 * Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos_of_pos (by norm_num)).ne'
    have hden : (2 : ℝ) - (2 - Real.sqrt 2) = Real.sqrt 2 := by ring
    rw [hden, div_eq_iff hsne]
    nlinarith [hs2]
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  obtain ⟨_, htk2⟩ := tSeq_bounds hk
  have hden_ne : (2 : ℝ) - (tSeq k : ℝ) / k ≠ 0 := by
    have hle : (tSeq k : ℝ) / k ≤ 1 := by
      rw [div_le_one hk_pos]
      exact_mod_cast (by omega : tSeq k ≤ k)
    linarith
  have h2kt_ne : 2 * (k : ℝ) - tSeq k ≠ 0 := by
    have hle : (tSeq k : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : tSeq k ≤ k)
    linarith
  rw [gFun_apply]
  field_simp

/-- Asymptotic lower bound: there exists an integer sequence `t_k` with `1 ≤ t_k ≤ k - 1`
(specifically `tSeq k`) such that for any family of finite graphs `{G_k}` with partitions
`V(G_k) = X_k ⊔ Y_k` (`|X_k| = 2k - t_k`, `|Y_k| = 2k`), sets `A_k ⊆ X_k` of size `t_k` of degree
`2k` with all remaining vertices of degree `k`, and `e(G_k[X_k]) = o(k²)`, we have
`χ_k'(G_k) ≥ (4 - 2√2 + o(1)) k`. -/
theorem lower_bound_asymptotic :
    ∃ t : ℕ → ℕ, (∀ k : ℕ, 2 ≤ k → 1 ≤ t k ∧ t k ≤ k - 1) ∧
      ∀ (V : ℕ → Type*) [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
        (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj]
        (X Y A : ∀ k, Finset (V k)),
        (∀ k, 2 ≤ k → Disjoint (X k) (Y k)) →
        (∀ k, 2 ≤ k → X k ∪ Y k = Finset.univ) →
        (∀ k, 2 ≤ k → #(X k) = 2 * k - t k) →
        (∀ k, 2 ≤ k → #(Y k) = 2 * k) →
        (∀ k, 2 ≤ k → A k ⊆ X k) →
        (∀ k, 2 ≤ k → #(A k) = t k) →
        (∀ k, 2 ≤ k → ∀ v ∈ A k, (G k).degree v = 2 * k) →
        (∀ k, 2 ≤ k → ∀ v ∉ A k, (G k).degree v = k) →
        ((fun k : ℕ ↦ (#((G k).induce (X k : Set (V k))).edgeFinset : ℝ)) =o[atTop]
          fun k : ℕ ↦ (k : ℝ) ^ 2) →
        ∃ r : ℕ → ℝ, r =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
          ∀ᶠ k in atTop,
            (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) ≤ (((G k).modChromaticIndex k).toNat : ℝ) := by
  refine ⟨tSeq, fun _ hk ↦ tSeq_bounds hk,
    fun V _ _ G _ X Y A hdisj huniv hX hY hAX hA_card hA_deg hnotA_deg hpX ↦ ?_⟩
  let r : ℕ → ℝ := fun k ↦
    (gFun k (tSeq k) / (k : ℝ) - (3 - 2 * Real.sqrt 2)) -
      2 * (#((G k).induce (X k : Set (V k))).edgeFinset : ℝ) / ((k : ℝ) * (2 * (k : ℝ) - tSeq k))
  have hpX_tendsto :
      Tendsto (fun k : ℕ ↦
        2 * (#((G k).induce (X k : Set (V k))).edgeFinset : ℝ) /
          ((k : ℝ) * (2 * (k : ℝ) - tSeq k))) atTop (𝓝 0) := by
    have hpx_div_k2 :
        Tendsto (fun k : ℕ ↦
          (#((G k).induce (X k : Set (V k))).edgeFinset : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0) :=
      hpX.tendsto_div_nhds_zero
    have hden :
        Tendsto (fun k : ℕ ↦ (2 : ℝ) / (2 - (tSeq k : ℝ) / (k : ℝ)))
          atTop (𝓝 (2 / (2 - (2 - Real.sqrt 2)))) := by
      refine tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_tSeq_div) ?_
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
      linarith
    have hprod := hden.mul hpx_div_k2
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have ht_le := (tSeq_bounds hk).2
    have h2kt_ne : (2 : ℝ) - (tSeq k : ℝ) / k ≠ 0 := by
      have : (tSeq k : ℝ) / k ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]
        exact_mod_cast (by omega : tSeq k ≤ k)
      linarith
    field_simp
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ gFun k (tSeq k) / (k : ℝ) - (3 - 2 * Real.sqrt 2))
        atTop (𝓝 ((3 - 2 * Real.sqrt 2) - (3 - 2 * Real.sqrt 2))) :=
      tendsto_gFun_tSeq_div.sub tendsto_const_nhds
    rw [sub_self] at h1
    simpa [r, sub_self] using h1.sub hpX_tendsto
  refine ⟨r, (Asymptotics.isLittleO_one_iff (F := ℝ)).mpr hr_tendsto, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  obtain ⟨ht_pos, ht_lt⟩ := tSeq_bounds hk
  have hlb := general_lower_bound (G k) ht_pos ht_lt (X k) (Y k) (A k)
    (hdisj k hk) (huniv k hk) (hX k hk) (hY k hk) (hAX k hk) (hA_card k hk)
    (hA_deg k hk) (hnotA_deg k hk)
  have hlb_r :
      (k : ℝ) + ((tSeq k : ℤ) * ((k : ℤ) - tSeq k) -
        2 * (#((G k).induce (X k : Set (V k))).edgeFinset : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k) ≤ (((G k).modChromaticIndex k).toNat : ℝ) := by
    have hlb_z : (k : ℤ) + ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) -
        2 * (#((G k).induce (X k : Set (V k))).edgeFinset : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k)⌉ ≤ ((G k).modChromaticIndex k).toNat := by
      linarith [le_max_right (0 : ℤ) ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) -
        2 * (#((G k).induce (X k : Set (V k))).edgeFinset : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k)⌉]
    have hcast :
        (((k : ℤ) + ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) -
          2 * (#((G k).induce (X k : Set (V k))).edgeFinset : ℤ) : ℝ) /
            (2 * (k : ℝ) - tSeq k)⌉ : ℤ) : ℝ) ≤ (((G k).modChromaticIndex k).toNat : ℝ) := by
      exact_mod_cast hlb_z
    have hle1 : ((tSeq k : ℤ) * ((k : ℤ) - tSeq k) -
        2 * (#((G k).induce (X k : Set (V k))).edgeFinset : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k) ≤
        (⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) -
          2 * (#((G k).induce (X k : Set (V k))).edgeFinset : ℤ) : ℝ) /
            (2 * (k : ℝ) - tSeq k)⌉ : ℝ) := Int.le_ceil _
    push_cast at hcast hle1 ⊢
    linarith
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h2kt_ne : 2 * (k : ℝ) - tSeq k ≠ 0 := by
    have : (tSeq k : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : tSeq k ≤ k)
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have heq_lhs :
      (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) =
        (k : ℝ) + ((tSeq k : ℤ) * ((k : ℤ) - tSeq k) -
          2 * (#((G k).induce (X k : Set (V k))).edgeFinset : ℤ) : ℝ) /
            (2 * (k : ℝ) - tSeq k) := by
    dsimp only [r]
    rw [gFun_apply]
    push_cast
    field_simp
    ring
  rwa [heq_lhs]

end ChoiceTAndMainTheorem

end Papers.arxiv_2608_10687
