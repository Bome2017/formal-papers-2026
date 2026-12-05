module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Václav Blažej, Jadwiga
   Czyżewska, Michał Pilipczuk, Evangelos Protopapas, "A coarse block-cut tree theorem",
   arXiv:2607.07111v1, https://arxiv.org/abs/2607.07111. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.Basic
public import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.TightTwoPaths
public import Papers.arxiv_2607_07111.Prelim

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.FinCases

/-!
# Dual Cut–Flow Formulation for Coarse 2-Connectivity

This module formalizes Section 4 of *A coarse block-cut tree theorem* (`arXiv:2607.07111v1`),
establishing the two-path coarse Menger theorem and approximate duality between `(d, ℓ)`-cuts and
`(d, ℓ)`-flows in connected graphs under standard Lean axioms:

1. **Two-path coarse Menger theorem (`thm_Menger`)**: if `G` admits no two `S`–`T` paths at
   pairwise distance at least `d`, then some single closed ball of radius `129 * d` separates `S`
   from `T` (`thm_Menger`, `thm_Menger_edistToSet`, `thm_Menger_distinct_paths`).
2. **The `(d, ℓ)`-cut and `(d, ℓ)`-flow conditions**: `IsCutCondition` and `IsFlowCondition`,
   together with definitional, `@[simp, grind =]`, and connected-graph `ℕ`-metric bridge lemmas
   (`isCutCondition_connected_iff`, `isFlowCondition_connected_iff`).
3. **Approximate cut–flow duality (`cut_flow_duality`)**: the `(d, ℓ)`-cut condition precludes the
   `(d, ℓ)`-flow condition (`cut_flow_duality_forward`), and whenever `2 * 129 * d < ℓ`, failure of
   the `(d, ℓ)`-flow condition implies the `(2 * 129 * d, ℓ - (2 * 129 * d + 1))`-cut condition
   (`cut_flow_duality_backward`).
4. **Concrete witnesses**: positive and negative witnesses for `IsCutCondition`, `IsFlowCondition`,
   and `cut_flow_duality` on `pathGraph 6` and `completeBipartiteGraph (Fin 3) (Fin 3)` (plus a
   scattered-path flow witness on `cycleGraph 6`).

## Main declarations

* `Papers.arxiv_2607_07111.coarseMengerDualConst`: the constant `129`.
* `Papers.arxiv_2607_07111.thm_Menger`, `Papers.arxiv_2607_07111.thm_Menger_edistToSet`,
  `Papers.arxiv_2607_07111.thm_Menger_distinct_paths`.
* `Papers.arxiv_2607_07111.IsCutCondition`, `Papers.arxiv_2607_07111.isCutCondition_def`,
  `Papers.arxiv_2607_07111.isCutCondition_iff`,
  `Papers.arxiv_2607_07111.isCutCondition_connected_iff`.
* `Papers.arxiv_2607_07111.IsFlowCondition`, `Papers.arxiv_2607_07111.isFlowCondition_def`,
  `Papers.arxiv_2607_07111.isFlowCondition_iff`,
  `Papers.arxiv_2607_07111.isFlowCondition_connected_iff`.
* `Papers.arxiv_2607_07111.cut_flow_duality_forward`,
  `Papers.arxiv_2607_07111.cut_flow_duality_backward`,
  `Papers.arxiv_2607_07111.cut_flow_duality`.
* Concrete witnesses: `isCutCondition_pathGraph_six_witness`,
  `not_isFlowCondition_pathGraph_six_witness`, `not_isCutCondition_pathGraph_six_witness`,
  `not_isFlowCondition_pathGraph_six_two_witness`, `isFlowCondition_pathGraph_six_witness`,
  `cut_flow_duality_pathGraph_six_witness`, `isCutCondition_completeBipartite_witness`,
  `not_isCutCondition_completeBipartite_witness`,
  `not_isFlowCondition_completeBipartite_witness`, `isFlowCondition_completeBipartite_witness`,
  `cut_flow_duality_completeBipartite_witness`, `isFlowCondition_cycleGraph_six_witness`.

## Source correspondence

Corresponds to `dual.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

/-! ### 1. Two-Path Coarse Menger Theorem -/

section CoarseMengerDual

/-- The multiplicative constant `c = 129` in the two-path coarse Menger theorem and cut–flow
duality. -/
def coarseMengerDualConst : ℕ := 129

/-- **Two-path coarse Menger theorem**: if `G` contains no two `S`–`T` paths at pairwise distance
at least `d`, then some single closed ball of radius `129 * d` separates `S` from `T`. -/
theorem thm_Menger {V : Type*} [Nonempty V] (G : SimpleGraph V) (S T : Set V) (d : ℕ)
    (hno : ¬ G.HasDistSeparatedPaths S T 2 d) :
    ∃ w : V, G.IsCoarseSeparator S T (129 * d) {w} :=
  (G.exists_distSeparatedPaths_two_or_singleton_129_mul S T d).resolve_left hno

/-- Set-distance formulation of the two-path coarse Menger theorem: if `G` contains no two `S`–`T`
paths at pairwise distance at least `d`, then some vertex `w` lies within distance `129 * d` of
every `S`–`T` path in `G`. -/
theorem thm_Menger_edistToSet {V : Type*} [Nonempty V] (G : SimpleGraph V) (S T : Set V)
    (d : ℕ) (hno : ¬ G.HasDistSeparatedPaths S T 2 d) :
    ∃ w : V, ∀ u ∈ S, ∀ v ∈ T, ∀ P : G.Walk u v, P.IsPath →
      G.edistToSet w {x | x ∈ P.support} ≤ 129 * d := by
  obtain ⟨w, hw⟩ := thm_Menger G S T d hno
  refine ⟨w, fun u hu v hv P hP ↦ ?_⟩
  obtain ⟨x, hx, z, hz, hdist⟩ := hw u hu v hv P hP
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact (edistToSet_le_of_mem (G := G) (x := x) hz).trans hdist

private lemma walk_support_eq_of_sigma_eq {V : Type*} {G : SimpleGraph V}
    {s₁ s₂ : Σ u v, G.Walk u v} (h : s₁ = s₂) :
    s₁.2.2.support = s₂.2.2.support := by
  subst h
  rfl

/-- Distinct-paths formulation of the two-path coarse Menger theorem: if there do not exist two
distinct `S`–`T` paths `P₁` and `P₂` with `(d : ℕ∞) ≤ G.edistSets P₁ P₂`, then some single closed
ball of radius `129 * d` separates `S` from `T`. -/
theorem thm_Menger_distinct_paths {V : Type*} [Nonempty V] (G : SimpleGraph V) (S T : Set V)
    (d : ℕ)
    (hno : ¬ ∃ (u₁ v₁ u₂ v₂ : V) (P₁ : G.Walk u₁ v₁) (P₂ : G.Walk u₂ v₂),
      u₁ ∈ S ∧ v₁ ∈ T ∧ u₂ ∈ S ∧ v₂ ∈ T ∧ P₁.IsPath ∧ P₂.IsPath ∧
      (⟨u₁, v₁, P₁⟩ : Σ u v, G.Walk u v) ≠ ⟨u₂, v₂, P₂⟩ ∧
      (d : ℕ∞) ≤ G.edistSets {x | x ∈ P₁.support} {x | x ∈ P₂.support}) :
    ∃ w : V, G.IsCoarseSeparator S T (129 * d) {w} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [mul_zero]
    by_cases hex : ∃ (u v : V) (P : G.Walk u v), u ∈ S ∧ v ∈ T ∧ P.IsPath
    · obtain ⟨u₀, v₀, P₀, hu₀, hv₀, hP₀⟩ := hex
      refine ⟨u₀, isCoarseSeparator_zero_iff.mpr fun u hu v hv P hP ↦ ?_⟩
      have heq : (⟨u₀, v₀, P₀⟩ : Σ a b, G.Walk a b) = ⟨u, v, P⟩ := by
        by_contra hne
        exact hno ⟨u₀, v₀, u, v, P₀, P, hu₀, hv₀, hu, hv, hP₀, hP, hne,
          (by simp : (0 : ℕ∞) ≤ _)⟩
      have hsup : P₀.support = P.support := walk_support_eq_of_sigma_eq heq
      exact ⟨u₀, hsup ▸ P₀.start_mem_support, Set.mem_singleton u₀⟩
    · obtain ⟨w⟩ := ‹Nonempty V›
      exact ⟨w, isCoarseSeparator_zero_iff.mpr fun u hu v hv P hP ↦
        False.elim (hex ⟨u, v, P, hu, hv, hP⟩)⟩
  · refine thm_Menger G S T d fun hpaths ↦ ?_
    obtain ⟨a, b, P, ha, hb, hP, hpair⟩ := hasDistSeparatedPaths_iff.mp hpaths
    have hdist := hpair (by decide : (0 : Fin 2) ≠ 1)
    dsimp only at hdist
    have hne : (⟨a 0, b 0, P 0⟩ : Σ u v, G.Walk u v) ≠ ⟨a 1, b 1, P 1⟩ := by
      intro heq
      have hsup : (P 0).support = (P 1).support := walk_support_eq_of_sigma_eq heq
      have h0 : a 0 ∈ (P 0).support := (P 0).start_mem_support
      have h1 : a 0 ∈ (P 1).support := hsup ▸ h0
      have hle0 := (le_edistSets_iff.mp hdist) (a 0) h0 (a 0) h1
      rw [G.edist_self] at hle0
      have hd0 : d ≤ 0 := Nat.cast_le.mp hle0
      omega
    exact hno ⟨a 0, b 0, a 1, b 1, P 0, P 1, ha 0, hb 0, ha 1, hb 1, hP 0, hP 1, hne, hdist⟩

end CoarseMengerDual

/-! ### 2. Cut and Flow Conditions -/

section CutAndFlowConditions

variable {V : Type*}

/-- Vertices `u, v` satisfy the `(d, ℓ)`-cut condition in `G` if there is a subset `F ⊆ V(G)`
of weak diameter at most `d` at distance strictly greater than `ℓ` from `{u, v}` that intersects
every `u`–`v` path in `G`. -/
def IsCutCondition (G : SimpleGraph V) (u v : V) (d ℓ : ℕ) : Prop :=
  ∃ F : Set V, weakEdiam G F ≤ d ∧ (ℓ : ℕ∞) < G.edistSets F {u, v} ∧
    ∀ p : G.Walk u v, p.IsPath → ∃ z ∈ p.support, z ∈ F

/-- Definitional expansion of `IsCutCondition`. -/
lemma isCutCondition_def (G : SimpleGraph V) (u v : V) (d ℓ : ℕ) :
    IsCutCondition G u v d ℓ =
      (∃ F : Set V, weakEdiam G F ≤ d ∧ (ℓ : ℕ∞) < G.edistSets F {u, v} ∧
        ∀ p : G.Walk u v, p.IsPath → ∃ z ∈ p.support, z ∈ F) := rfl

/-- Characterization of `IsCutCondition`. -/
@[simp, grind =]
lemma isCutCondition_iff {G : SimpleGraph V} {u v : V} {d ℓ : ℕ} :
    IsCutCondition G u v d ℓ ↔
      ∃ F : Set V, weakEdiam G F ≤ d ∧ (ℓ : ℕ∞) < G.edistSets F {u, v} ∧
        ∀ p : G.Walk u v, p.IsPath → ∃ z ∈ p.support, z ∈ F := Iff.rfl

/-- Bridge characterization of `IsCutCondition` in terms of `ℕ`-valued `weakDiam` and `distSets`
on finite connected graphs. -/
theorem isCutCondition_connected_iff [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {d ℓ : ℕ} :
    IsCutCondition G u v d ℓ ↔
      ∃ F : Set V, F.Nonempty ∧ weakDiam G F ≤ d ∧ ℓ < distSets G F {u, v} ∧
        ∀ p : G.Walk u v, p.IsPath → ∃ z ∈ p.support, z ∈ F := by
  classical
  constructor
  · rintro ⟨F, hdiam, hdist, hcut⟩
    obtain ⟨p₀⟩ := hconn u v
    obtain ⟨z₀, _, hz₀F⟩ := hcut p₀.toPath p₀.toPath.isPath
    have hFne : F.Nonempty := ⟨z₀, hz₀F⟩
    exact ⟨F, hFne, (weakDiam_le_iff_weakEdiam hconn (Set.toFinite F)).mpr hdiam,
      (lt_distSets_iff_edistSets hconn hFne ⟨u, Or.inl rfl⟩).mpr hdist, hcut⟩
  · rintro ⟨F, hFne, hdiam, hdist, hcut⟩
    exact ⟨F, (weakDiam_le_iff_weakEdiam hconn (Set.toFinite F)).mp hdiam,
      (lt_distSets_iff_edistSets hconn hFne ⟨u, Or.inl rfl⟩).mp hdist, hcut⟩

/-- Vertices `u, v` satisfy the `(d, ℓ)`-flow condition in `G` if either `G.edist u v ≤ 2 * ℓ` or
there exist two paths `P₁, P₂` at pairwise distance strictly greater than `d` whose endpoints lie
within distance `ℓ` of `u` and `v`. -/
def IsFlowCondition (G : SimpleGraph V) (u v : V) (d ℓ : ℕ) : Prop :=
  G.edist u v ≤ (2 * ℓ : ℕ) ∨
    ∃ (u₁ v₁ u₂ v₂ : V) (P₁ : G.Walk u₁ v₁) (P₂ : G.Walk u₂ v₂),
      P₁.IsPath ∧ P₂.IsPath ∧
      (d : ℕ∞) < G.edistSets {x | x ∈ P₁.support} {x | x ∈ P₂.support} ∧
      G.edist u₁ u ≤ ℓ ∧ G.edist v₁ v ≤ ℓ ∧ G.edist u₂ u ≤ ℓ ∧ G.edist v₂ v ≤ ℓ

/-- Definitional expansion of `IsFlowCondition`. -/
lemma isFlowCondition_def (G : SimpleGraph V) (u v : V) (d ℓ : ℕ) :
    IsFlowCondition G u v d ℓ =
      (G.edist u v ≤ (2 * ℓ : ℕ) ∨
        ∃ (u₁ v₁ u₂ v₂ : V) (P₁ : G.Walk u₁ v₁) (P₂ : G.Walk u₂ v₂),
          P₁.IsPath ∧ P₂.IsPath ∧
          (d : ℕ∞) < G.edistSets {x | x ∈ P₁.support} {x | x ∈ P₂.support} ∧
          G.edist u₁ u ≤ ℓ ∧ G.edist v₁ v ≤ ℓ ∧ G.edist u₂ u ≤ ℓ ∧ G.edist v₂ v ≤ ℓ) := rfl

/-- Characterization of `IsFlowCondition`. -/
@[simp, grind =]
lemma isFlowCondition_iff {G : SimpleGraph V} {u v : V} {d ℓ : ℕ} :
    IsFlowCondition G u v d ℓ ↔
      G.edist u v ≤ (2 * ℓ : ℕ) ∨
        ∃ (u₁ v₁ u₂ v₂ : V) (P₁ : G.Walk u₁ v₁) (P₂ : G.Walk u₂ v₂),
          P₁.IsPath ∧ P₂.IsPath ∧
          (d : ℕ∞) < G.edistSets {x | x ∈ P₁.support} {x | x ∈ P₂.support} ∧
          G.edist u₁ u ≤ ℓ ∧ G.edist v₁ v ≤ ℓ ∧ G.edist u₂ u ≤ ℓ ∧ G.edist v₂ v ≤ ℓ := Iff.rfl

private lemma edist_le_coe_iff_dist_le {G : SimpleGraph V} (hconn : G.Connected)
    (x y : V) (k : ℕ) : G.edist x y ≤ k ↔ G.dist x y ≤ k := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist x y
  have hne : G.edist x y ≠ ⊤ := hp ▸ ENat.natCast_ne_top p.length
  rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.dist, ENat.natCast_toNat hne]

/-- Bridge characterization of `IsFlowCondition` in terms of `ℕ`-valued `G.dist` and `distSets` on
connected graphs. -/
theorem isFlowCondition_connected_iff {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {d ℓ : ℕ} :
    IsFlowCondition G u v d ℓ ↔
      G.dist u v ≤ 2 * ℓ ∨
        ∃ (u₁ v₁ u₂ v₂ : V) (P₁ : G.Walk u₁ v₁) (P₂ : G.Walk u₂ v₂),
          P₁.IsPath ∧ P₂.IsPath ∧
          d < distSets G {x | x ∈ P₁.support} {x | x ∈ P₂.support} ∧
          G.dist u₁ u ≤ ℓ ∧ G.dist v₁ v ≤ ℓ ∧ G.dist u₂ u ≤ ℓ ∧ G.dist v₂ v ≤ ℓ := by
  rw [isFlowCondition_iff, edist_le_coe_iff_dist_le hconn u v (2 * ℓ)]
  refine or_congr_right ?_
  refine exists_congr fun u₁ ↦ exists_congr fun v₁ ↦ exists_congr fun u₂ ↦
    exists_congr fun v₂ ↦ exists_congr fun P₁ ↦ exists_congr fun P₂ ↦ ?_
  have hP₁ : ({x | x ∈ P₁.support} : Set V).Nonempty := ⟨u₁, P₁.start_mem_support⟩
  have hP₂ : ({x | x ∈ P₂.support} : Set V).Nonempty := ⟨u₂, P₂.start_mem_support⟩
  rw [(lt_distSets_iff_edistSets hconn hP₁ hP₂).symm,
    edist_le_coe_iff_dist_le hconn u₁ u ℓ, edist_le_coe_iff_dist_le hconn v₁ v ℓ,
    edist_le_coe_iff_dist_le hconn u₂ u ℓ, edist_le_coe_iff_dist_le hconn v₂ v ℓ]

end CutAndFlowConditions

/-! ### 3. Approximate Cut–Flow Duality -/

section CutFlowDuality

private lemma exists_mem_support_and_mem_of_cut {V : Type*} {G : SimpleGraph V}
    {F : Set V} {u v : V} {ℓ : ℕ} (hF_dist : (ℓ : ℕ∞) < G.edistSets F {u, v})
    (hF_cut : ∀ p : G.Walk u v, p.IsPath → ∃ z ∈ p.support, z ∈ F)
    {a b : V} (P : G.Walk a b) (ha : G.edist a u ≤ ℓ) (hb : G.edist b v ≤ ℓ) :
    ∃ z ∈ P.support, z ∈ F := by
  classical
  obtain ⟨hFu, hFv⟩ := lt_edistSets_pair_iff.mp hF_dist
  rw [lt_edistToSet_iff_forall] at hFu hFv
  obtain ⟨Q, hQ⟩ := mem_metricBall_iff_exists_walk.mp
    (mem_metricBall_iff.mpr (edist_comm (u := u) (v := a) ▸ ha))
  obtain ⟨R, hR⟩ := mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr hb)
  let W : G.Walk u v := (Q.append P).append R
  obtain ⟨z, hzW, hzF⟩ := hF_cut W.toPath W.toPath.isPath
  have hz_sup : z ∈ ((Q.append P).append R).support := W.support_toPath_subset_support hzW
  rw [Walk.mem_support_append_iff] at hz_sup
  rcases hz_sup with hzQP | hzR
  · rw [Walk.mem_support_append_iff] at hzQP
    rcases hzQP with hzQ | hzP
    · have huz : G.edist u z ≤ ℓ := by
        calc G.edist u z ≤ ((Q.takeUntil z hzQ).length : ℕ∞) := (Q.takeUntil z hzQ).edist_le
          _ ≤ (Q.length : ℕ∞) := Nat.cast_le.mpr (Q.length_takeUntil_le_length hzQ)
          _ ≤ ℓ := Nat.cast_le.mpr hQ
      exact False.elim (not_lt_of_ge huz (hFu z hzF))
    · exact ⟨z, hzP, hzF⟩
  · have hvz : G.edist v z ≤ ℓ := by
      rw [edist_comm]
      calc G.edist z v ≤ ((R.dropUntil z hzR).length : ℕ∞) := (R.dropUntil z hzR).edist_le
        _ ≤ (R.length : ℕ∞) := Nat.cast_le.mpr (R.length_dropUntil_le_length hzR)
        _ ≤ ℓ := Nat.cast_le.mpr hR
    exact False.elim (not_lt_of_ge hvz (hFv z hzF))

/-- **Forward direction of cut–flow duality**: in a connected graph `G`, if `u` and `v` satisfy the
`(d, ℓ)`-cut condition, then they do not satisfy the `(d, ℓ)`-flow condition. -/
theorem cut_flow_duality_forward {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (u v : V) (d ℓ : ℕ) (hcut : IsCutCondition G u v d ℓ) :
    ¬ IsFlowCondition G u v d ℓ := by
  classical
  obtain ⟨F, hF_diam, hF_dist, hF_cut⟩ := hcut
  obtain ⟨hFu, hFv⟩ := lt_edistSets_pair_iff.mp hF_dist
  rw [lt_edistToSet_iff_forall] at hFu hFv
  rintro (huv | ⟨u₁, v₁, u₂, v₂, P₁, P₂, _, _, hdist12, hu₁, hv₁, hu₂, hv₂⟩)
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist u v
    let q := p.bypass
    obtain ⟨z, hz, hzF⟩ := hF_cut q p.bypass_isPath
    have hq_split : (q.takeUntil z hz).length + (q.dropUntil z hz).length = q.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have huz : (ℓ : ℕ∞) < ((q.takeUntil z hz).length : ℕ∞) :=
      lt_of_lt_of_le (hFu z hzF) (q.takeUntil z hz).edist_le
    have hzv : (ℓ : ℕ∞) < ((q.dropUntil z hz).length : ℕ∞) := by
      have hlt : (ℓ : ℕ∞) < G.edist z v := edist_comm (u := v) (v := z) ▸ hFv z hzF
      exact lt_of_lt_of_le hlt (q.dropUntil z hz).edist_le
    have hlen1 : ℓ + 1 ≤ (q.takeUntil z hz).length := Nat.cast_lt.mp huz
    have hlen2 : ℓ + 1 ≤ (q.dropUntil z hz).length := Nat.cast_lt.mp hzv
    have hqp : q.length ≤ p.length := p.length_bypass_le_length
    have hp_le : p.length ≤ 2 * ℓ := by
      have hcast : ((p.length : ℕ) : ℕ∞) ≤ ((2 * ℓ : ℕ) : ℕ∞) := hp.symm ▸ huv
      exact Nat.cast_le.mp hcast
    omega
  · obtain ⟨z₁, hz₁P₁, hz₁F⟩ := exists_mem_support_and_mem_of_cut hF_dist hF_cut P₁ hu₁ hv₁
    obtain ⟨z₂, hz₂P₂, hz₂F⟩ := exists_mem_support_and_mem_of_cut hF_dist hF_cut P₂ hu₂ hv₂
    have hle : G.edist z₁ z₂ ≤ d := weakEdiam_le_iff.mp hF_diam z₁ hz₁F z₂ hz₂F
    have hgt : (d : ℕ∞) < G.edist z₁ z₂ :=
      lt_edistSets_iff_forall.mp hdist12 z₁ hz₁P₁ z₂ hz₂P₂
    exact not_lt_of_ge hle hgt

private lemma le_edist_of_mem_shortest_walk {V : Type*} {G : SimpleGraph V}
    {T : Set V} {u : V} {ℓ : ℕ} (hdisj : Disjoint (G.metricBall u ℓ) T)
    {s₀ t₀ : V} (R : G.Walk s₀ t₀) (hs₀ : s₀ ∈ G.metricBall u ℓ) (ht₀ : t₀ ∈ T)
    (hR_min : ∀ s ∈ G.metricBall u ℓ, ∀ t ∈ T, ∀ Q : G.Walk s t, R.length ≤ Q.length)
    {z : V} (hz : z ∈ R.support) :
    (ℓ : ℕ∞) ≤ G.edist u z := by
  classical
  by_contra hlt
  push Not at hlt
  have hzS : z ∈ G.metricBall u ℓ := hlt.le
  by_cases hzs₀ : z = s₀
  · rcases hzs₀ with rfl
    have hℓ_pos : 0 < ℓ := by
      by_contra h0
      have hℓ0 : ℓ = 0 := by omega
      rw [hℓ0, Nat.cast_zero] at hlt
      exact not_lt_zero hlt
    let ℓ' := ℓ - 1
    have hℓ_eq : ℓ = ℓ' + 1 := by omega
    have hz_ball : z ∈ G.metricBall u ℓ' := by
      rw [mem_metricBall_iff]
      have hne : G.edist u z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top ℓ) hlt.le
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hm, Nat.cast_le]
      have hm_lt : m < ℓ := Nat.cast_lt.mp (hm.symm ▸ hlt)
      omega
    cases R with
    | nil => exact Set.disjoint_left.mp hdisj hs₀ ht₀
    | @cons _ y _ hadj q =>
      have hyS : y ∈ G.metricBall u ℓ := hℓ_eq ▸ G.adj_mem_metricBall_succ hz_ball hadj
      have hmin := hR_min y hyS t₀ ht₀ q
      rw [Walk.length_cons] at hmin
      omega
  · have hmin := hR_min z hzS t₀ ht₀ (R.dropUntil z hz)
    have hlt_len := Walk.length_dropUntil_lt_length hz hzs₀
    omega

/-- **Backward direction of cut–flow duality**: in a connected graph `G`, if `2 * 129 * d < ℓ` and
`u, v` do not satisfy the `(d, ℓ)`-flow condition, then `u, v` satisfy the
`(2 * 129 * d, ℓ - (2 * 129 * d + 1))`-cut condition. -/
theorem cut_flow_duality_backward {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (u v : V) (d ℓ : ℕ) (hℓ : 2 * 129 * d < ℓ)
    (hnflow : ¬ IsFlowCondition G u v d ℓ) :
    IsCutCondition G u v (2 * 129 * d) (ℓ - (2 * 129 * d + 1)) := by
  classical
  have hne : Nonempty V := hconn.nonempty
  rw [isFlowCondition_iff, not_or] at hnflow
  obtain ⟨huv_not_le, hno_paths⟩ := hnflow
  have huv_gt : ((2 * ℓ : ℕ) : ℕ∞) < G.edist u v := lt_of_not_ge huv_not_le
  let S : Set V := G.metricBall u ℓ
  let T : Set V := G.metricBall v ℓ
  have hno_sep_d1 : ¬ G.HasDistSeparatedPaths S T 2 (d + 1) := by
    intro hpaths
    obtain ⟨a, b, P, ha, hb, hP, hpair⟩ := hasDistSeparatedPaths_iff.mp hpaths
    have hdist := hpair (by decide : (0 : Fin 2) ≠ 1)
    dsimp only at hdist
    have hgt : (d : ℕ∞) < G.edistSets {x | x ∈ (P 0).support} {x | x ∈ (P 1).support} :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self d)) hdist
    have ha0 : G.edist (a 0) u ≤ ℓ := edist_comm (u := u) (v := a 0) ▸ ha 0
    have hb0 : G.edist (b 0) v ≤ ℓ := edist_comm (u := v) (v := b 0) ▸ hb 0
    have ha1 : G.edist (a 1) u ≤ ℓ := edist_comm (u := u) (v := a 1) ▸ ha 1
    have hb1 : G.edist (b 1) v ≤ ℓ := edist_comm (u := v) (v := b 1) ▸ hb 1
    exact hno_paths ⟨a 0, b 0, a 1, b 1, P 0, P 1, hP 0, hP 1, hgt, ha0, hb0, ha1, hb1⟩
  have hex_w : ∃ w : V, G.IsCoarseSeparator S T (129 * d) {w} := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [mul_zero]
      obtain ⟨X, hXcard, hXsep⟩ :=
        (G.hasCoarseMengerProp_one_dist_zero S T 2).resolve_left hno_sep_d1
      rcases X.eq_empty_or_nonempty with rfl | ⟨w, hwX⟩
      · exact ⟨u, hXsep.mono_set (Set.empty_subset {u})⟩
      · have hsub : X ⊆ {w} := fun x hx ↦
          Set.mem_singleton_iff.mpr (Set.encard_le_one_iff.mp hXcard x w hx hwX)
        exact ⟨w, hXsep.mono_set hsub⟩
    · obtain ⟨w, hw⟩ :=
        (G.exists_distSeparatedPaths_two_add_one_or_singleton_128_mul S T hd).resolve_left
          hno_sep_d1
      exact ⟨w, hw.mono_radius (Nat.mul_le_mul_right d (by decide))⟩
  obtain ⟨w, hw_sep⟩ := hex_w
  let F : Set V := G.metricBall w (129 * d)
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [weakEdiam_le_iff]
    intro x hx y hy
    calc G.edist x y ≤ G.edist x w + G.edist w y := G.edist_triangle
      _ = G.edist w x + G.edist w y := by rw [G.edist_comm (u := x) (v := w)]
      _ ≤ ((129 * d : ℕ) : ℕ∞) + ((129 * d : ℕ) : ℕ∞) := add_le_add hx hy
      _ = ((2 * 129 * d : ℕ) : ℕ∞) := by push_cast; ring
  · have hdisj : Disjoint S T := by
      rw [Set.disjoint_left]
      intro x hxS hxT
      have hle : G.edist u v ≤ ((2 * ℓ : ℕ) : ℕ∞) := by
        calc G.edist u v ≤ G.edist u x + G.edist x v := G.edist_triangle
          _ = G.edist u x + G.edist v x := by rw [G.edist_comm (u := x) (v := v)]
          _ ≤ (ℓ : ℕ∞) + (ℓ : ℕ∞) := add_le_add hxS hxT
          _ = ((2 * ℓ : ℕ) : ℕ∞) := by push_cast; ring
      exact not_lt_of_ge hle huv_gt
    have hex_walk : ∃ n : ℕ, ∃ s ∈ S, ∃ t ∈ T, ∃ P : G.Walk s t, P.length = n := by
      obtain ⟨p₀⟩ := hconn u v
      exact ⟨p₀.length, u, G.self_mem_metricBall u ℓ, v, G.self_mem_metricBall v ℓ, p₀, rfl⟩
    let m := Nat.find hex_walk
    obtain ⟨s₀, hs₀, t₀, ht₀, P, hPlen⟩ := Nat.find_spec hex_walk
    let R := P.bypass
    have hR_min : ∀ s ∈ S, ∀ t ∈ T, ∀ Q : G.Walk s t, R.length ≤ Q.length := by
      intro s hs t ht Q
      have hle : m ≤ Q.length := Nat.find_min' hex_walk ⟨s, hs, t, ht, Q, rfl⟩
      exact P.length_bypass_le_length.trans (hPlen.symm ▸ hle)
    obtain ⟨x, hx, z, hzR, hwz⟩ := hw_sep s₀ hs₀ t₀ ht₀ R P.bypass_isPath
    rcases Set.mem_singleton_iff.mp hx with rfl
    have huz : (ℓ : ℕ∞) ≤ G.edist u z :=
      le_edist_of_mem_shortest_walk hdisj R hs₀ ht₀ hR_min hzR
    have hvz : (ℓ : ℕ∞) ≤ G.edist v z :=
      le_edist_of_mem_shortest_walk hdisj.symm R.reverse ht₀ hs₀
        (fun t ht s hs Q ↦ by simpa using hR_min s hs t ht Q.reverse)
        (by rw [Walk.support_reverse, List.mem_reverse]; exact hzR)
    let k := ℓ - (2 * 129 * d + 1)
    have hfar_of_ge : ∀ {a : V}, (ℓ : ℕ∞) ≤ G.edist a z →
        ∀ y ∈ F, (k : ℕ∞) < G.edist a y := by
      intro a haz y hyF
      by_contra hnot
      push Not at hnot
      have hyz : G.edist y z ≤ ((2 * 129 * d : ℕ) : ℕ∞) := by
        calc G.edist y z ≤ G.edist y x + G.edist x z := G.edist_triangle
          _ = G.edist x y + G.edist x z := by rw [G.edist_comm (u := y) (v := x)]
          _ ≤ ((129 * d : ℕ) : ℕ∞) + ((129 * d : ℕ) : ℕ∞) := add_le_add hyF hwz
          _ = ((2 * 129 * d : ℕ) : ℕ∞) := by push_cast; ring
      have haz_le : (ℓ : ℕ∞) ≤ ((k + 2 * 129 * d : ℕ) : ℕ∞) := by
        calc (ℓ : ℕ∞) ≤ G.edist a z := haz
          _ ≤ G.edist a y + G.edist y z := G.edist_triangle
          _ ≤ (k : ℕ∞) + ((2 * 129 * d : ℕ) : ℕ∞) := add_le_add hnot hyz
          _ = ((k + 2 * 129 * d : ℕ) : ℕ∞) := by push_cast; ring
      have hnat : ℓ ≤ k + 2 * 129 * d := Nat.cast_le.mp haz_le
      omega
    rw [lt_edistSets_pair_iff, lt_edistToSet_iff_forall, lt_edistToSet_iff_forall]
    exact ⟨fun y hyF ↦ hfar_of_ge huz y hyF, fun y hyF ↦ hfar_of_ge hvz y hyF⟩
  · intro q hq
    obtain ⟨x, hx, z, hzq, hwz⟩ :=
      hw_sep u (G.self_mem_metricBall u ℓ) v (G.self_mem_metricBall v ℓ) q hq
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨z, hzq, hwz⟩

/-- **Approximate cut–flow duality**: in a connected graph `G`, the `(d, ℓ)`-cut condition
precludes the `(d, ℓ)`-flow condition, and whenever `2 * 129 * d < ℓ`, failure of the `(d, ℓ)`-flow
condition implies the `(2 * 129 * d, ℓ - (2 * 129 * d + 1))`-cut condition. -/
theorem cut_flow_duality {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (u v : V) (d ℓ : ℕ) :
    (IsCutCondition G u v d ℓ → ¬ IsFlowCondition G u v d ℓ) ∧
      (2 * 129 * d < ℓ → ¬ IsFlowCondition G u v d ℓ →
        IsCutCondition G u v (2 * 129 * d) (ℓ - (2 * 129 * d + 1))) :=
  ⟨cut_flow_duality_forward G hconn u v d ℓ, cut_flow_duality_backward G hconn u v d ℓ⟩

end CutFlowDuality

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section Witnesses

private lemma pathGraph_six_connected : (pathGraph 6).Connected :=
  connected_pathGraph_add_one 5

private lemma walk_val_diff_le_length_pathGraph_six {u v : Fin 6}
    (p : (pathGraph 6).Walk u v) : (u : ℕ) ≤ (v : ℕ) + p.length ∧ (v : ℕ) ≤ (u : ℕ) + p.length := by
  induction p with
  | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | @cons _ _ _ hadj _ _ => rw [pathGraph_adj] at hadj; rw [Walk.length_cons]; omega

private lemma pathGraph_six_edist_ge (u v : Fin 6) :
    (((u : ℕ) - (v : ℕ) : ℕ) : ℕ∞) ≤ (pathGraph 6).edist u v ∧
      (((v : ℕ) - (u : ℕ) : ℕ) : ℕ∞) ≤ (pathGraph 6).edist u v := by
  obtain ⟨p, hp⟩ := pathGraph_six_connected.exists_walk_length_eq_edist u v
  have hdiff := walk_val_diff_le_length_pathGraph_six p
  rw [← hp]
  exact ⟨Nat.cast_le.mpr (by omega), Nat.cast_le.mpr (by omega)⟩

private lemma pathGraph_six_edist_le_of_le {u v : Fin 6} (huv : (u : ℕ) ≤ (v : ℕ)) :
    (pathGraph 6).edist u v ≤ (((v : ℕ) - (u : ℕ) : ℕ) : ℕ∞) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le huv
  induction k generalizing u with
  | zero =>
    have heq : u = v := Fin.ext (by omega)
    subst heq
    simp
  | succ k ih =>
    have hlt : (u : ℕ) + 1 < 6 := by omega
    let u' : Fin 6 := ⟨(u : ℕ) + 1, hlt⟩
    have hadj : (pathGraph 6).Adj u u' := by simp [pathGraph_adj, u']
    have h1 : (pathGraph 6).edist u u' = 1 := edist_eq_one_iff_adj.mpr hadj
    have h2 : (pathGraph 6).edist u' v ≤ (((v : ℕ) - (u' : ℕ) : ℕ) : ℕ∞) :=
      ih (by simp [u']; omega) (by simp [u']; omega)
    calc (pathGraph 6).edist u v
        ≤ (pathGraph 6).edist u u' + (pathGraph 6).edist u' v := (pathGraph 6).edist_triangle
      _ ≤ 1 + (((v : ℕ) - (u' : ℕ) : ℕ) : ℕ∞) := add_le_add (le_of_eq h1) h2
      _ = (((v : ℕ) - (u : ℕ) : ℕ) : ℕ∞) := by
        have hnat : 1 + ((v : ℕ) - (u' : ℕ)) = (v : ℕ) - (u : ℕ) := by simp [u']; omega
        rw [← Nat.cast_one, ← Nat.cast_add, hnat]

private lemma pathGraph_six_edist_le (u v : Fin 6) :
    (pathGraph 6).edist u v ≤ (((u : ℕ) - (v : ℕ) + ((v : ℕ) - (u : ℕ)) : ℕ) : ℕ∞) := by
  rcases le_total (u : ℕ) (v : ℕ) with huv | hvu
  · have hnat : (v : ℕ) - (u : ℕ) = (u : ℕ) - (v : ℕ) + ((v : ℕ) - (u : ℕ)) := by omega
    exact hnat ▸ pathGraph_six_edist_le_of_le huv
  · rw [edist_comm]
    have hnat : (u : ℕ) - (v : ℕ) = (u : ℕ) - (v : ℕ) + ((v : ℕ) - (u : ℕ)) := by omega
    exact hnat ▸ pathGraph_six_edist_le_of_le hvu

private lemma mem_support_pathGraph_six_of_le {a b c : Fin 6} (p : (pathGraph 6).Walk a b)
    (hac : (a : ℕ) ≤ (c : ℕ)) (hcb : (c : ℕ) ≤ (b : ℕ)) : c ∈ p.support := by
  induction p with
  | nil => exact Fin.ext (Nat.le_antisymm hac hcb) ▸ Walk.start_mem_support _
  | @cons a y b hadj q ih =>
    by_cases hac_eq : a = c
    · subst hac_eq
      exact Walk.start_mem_support _
    · have hne : (a : ℕ) ≠ (c : ℕ) := fun h ↦ hac_eq (Fin.ext h)
      rw [pathGraph_adj] at hadj
      have hyc : (y : ℕ) ≤ (c : ℕ) := by omega
      exact List.mem_cons_of_mem _ (ih hyc hcb)

/-- Positive non-singleton witness for `IsCutCondition` on `pathGraph 6`: `{2, 3}` has weak
diameter `1`, lies at distance `2 > 1` from `{0, 5}`, and meets every `0`–`5` path. -/
theorem isCutCondition_pathGraph_six_witness :
    IsCutCondition (pathGraph 6) 0 5 1 1 := by
  refine ⟨({2, 3} : Set (Fin 6)), ?_, ?_, ?_⟩
  · rw [weakEdiam_le_iff]
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact (pathGraph_six_edist_le _ _).trans (by decide)
  · rw [lt_edistSets_iff_forall]
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact lt_of_lt_of_le (by decide) (pathGraph_six_edist_ge 2 0).1
    · exact lt_of_lt_of_le (by decide) (pathGraph_six_edist_ge 2 5).2
    · exact lt_of_lt_of_le (by decide) (pathGraph_six_edist_ge 3 0).1
    · exact lt_of_lt_of_le (by decide) (pathGraph_six_edist_ge 3 5).2
  · intro p _
    exact ⟨2, mem_support_pathGraph_six_of_le p (by decide) (by decide), Or.inl rfl⟩

/-- Negative witness for `IsFlowCondition` on `pathGraph 6` at `(0, 5, 1, 1)` via
`cut_flow_duality_forward`. -/
theorem not_isFlowCondition_pathGraph_six_witness :
    ¬ IsFlowCondition (pathGraph 6) 0 5 1 1 :=
  cut_flow_duality_forward (pathGraph 6) pathGraph_six_connected 0 5 1 1
    isCutCondition_pathGraph_six_witness

/-- Negative witness for `IsCutCondition` on `pathGraph 6` at `(0, 5, 0, 2)`: no singleton in
`pathGraph 6` lies at distance strictly greater than `2` from both `0` and `5`. -/
theorem not_isCutCondition_pathGraph_six_witness :
    ¬ IsCutCondition (pathGraph 6) 0 5 0 2 := by
  classical
  rintro ⟨F, _, hdist, hcut⟩
  obtain ⟨p₀⟩ := pathGraph_six_connected 0 5
  obtain ⟨z, _, hzF⟩ := hcut p₀.toPath p₀.toPath.isPath
  have h0z : (2 : ℕ∞) < (pathGraph 6).edist 0 z :=
    (lt_edistToSet_iff_forall.mp (lt_edistSets_pair_iff.mp hdist).1) z hzF
  have h5z : (2 : ℕ∞) < (pathGraph 6).edist 5 z :=
    (lt_edistToSet_iff_forall.mp (lt_edistSets_pair_iff.mp hdist).2) z hzF
  have h0z_le := lt_of_lt_of_le h0z (pathGraph_six_edist_le 0 z)
  have h5z_le := lt_of_lt_of_le h5z (pathGraph_six_edist_le 5 z)
  have h0_nat : 2 < ((0 : Fin 6) : ℕ) - (z : ℕ) + ((z : ℕ) - ((0 : Fin 6) : ℕ)) :=
    Nat.cast_lt.mp h0z_le
  have h5_nat : 2 < ((5 : Fin 6) : ℕ) - (z : ℕ) + ((z : ℕ) - ((5 : Fin 6) : ℕ)) :=
    Nat.cast_lt.mp h5z_le
  have hz_lt : (z : ℕ) < 6 := z.isLt
  omega

/-- Negative witness for `IsFlowCondition` on `pathGraph 6` at `(0, 5, 0, 2)`: `edist 0 5 = 5 > 4`
and every path from `N^2[0]` to `N^2[5]` passes through vertex `2`. -/
theorem not_isFlowCondition_pathGraph_six_two_witness :
    ¬ IsFlowCondition (pathGraph 6) 0 5 0 2 := by
  rintro (huv | ⟨u₁, v₁, u₂, v₂, P₁, P₂, _, _, hdist, hu₁, hv₁, hu₂, hv₂⟩)
  · have h5 : ((5 : ℕ) : ℕ∞) ≤ (pathGraph 6).edist 0 5 := (pathGraph_six_edist_ge 0 5).2
    have h4 : (5 : ℕ∞) ≤ ((2 * 2 : ℕ) : ℕ∞) := h5.trans huv
    exact absurd (Nat.cast_le.mp h4) (by decide)
  · have hcoord : ∀ {a b : Fin 6}, (pathGraph 6).edist a 0 ≤ 2 → (pathGraph 6).edist b 5 ≤ 2 →
        (a : ℕ) ≤ 2 ∧ 2 ≤ (b : ℕ) := fun {a b} ha hb ↦ by
      have ha' : (a : ℕ) - ((0 : Fin 6) : ℕ) ≤ 2 :=
        Nat.cast_le.mp ((pathGraph_six_edist_ge a 0).1.trans ha)
      have hb' : ((5 : Fin 6) : ℕ) - (b : ℕ) ≤ 2 :=
        Nat.cast_le.mp ((pathGraph_six_edist_ge b 5).2.trans hb)
      have hb_lt : (b : ℕ) < 6 := b.isLt
      omega
    obtain ⟨hu₁', hv₁'⟩ := hcoord hu₁ hv₁
    obtain ⟨hu₂', hv₂'⟩ := hcoord hu₂ hv₂
    have h2_P₁ : (2 : Fin 6) ∈ P₁.support :=
      mem_support_pathGraph_six_of_le P₁ hu₁' hv₁'
    have h2_P₂ : (2 : Fin 6) ∈ P₂.support :=
      mem_support_pathGraph_six_of_le P₂ hu₂' hv₂'
    have hgt := lt_edistSets_iff_forall.mp hdist 2 h2_P₁ 2 h2_P₂
    rw [(pathGraph 6).edist_self, Nat.cast_zero] at hgt
    exact not_lt_zero hgt

/-- Positive witness for `IsFlowCondition` on `pathGraph 6` at `(0, 4, 0, 2)` via the distance
bound `edist 0 4 ≤ 4`. -/
theorem isFlowCondition_pathGraph_six_witness :
    IsFlowCondition (pathGraph 6) 0 4 0 2 :=
  Or.inl ((pathGraph_six_edist_le 0 4).trans (by decide))

/-- Witness exercising both the forward and backward directions of `cut_flow_duality` on
`pathGraph 6`. -/
theorem cut_flow_duality_pathGraph_six_witness :
    (IsCutCondition (pathGraph 6) 0 5 1 1 ∧ ¬ IsFlowCondition (pathGraph 6) 0 5 1 1) ∧
      (¬ IsFlowCondition (pathGraph 6) 0 5 0 2 ∧
        IsCutCondition (pathGraph 6) 0 5 (2 * 129 * 0) (2 - (2 * 129 * 0 + 1))) := by
  have hdual1 := (cut_flow_duality (pathGraph 6) pathGraph_six_connected 0 5 1 1).1
  have hdual2 := (cut_flow_duality (pathGraph 6) pathGraph_six_connected 0 5 0 2).2 (by decide)
  exact ⟨⟨isCutCondition_pathGraph_six_witness, hdual1 isCutCondition_pathGraph_six_witness⟩,
    ⟨not_isFlowCondition_pathGraph_six_two_witness,
      hdual2 not_isFlowCondition_pathGraph_six_two_witness⟩⟩

private lemma completeBipartite_adj_inl_inr (i j : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) := by
  simp [completeBipartiteGraph]

private lemma completeBipartite_adj_inr_inl (j i : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr j) (Sum.inl i) := by
  simp [completeBipartiteGraph]

private lemma completeBipartite_connected :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl 0, fun x ↦ ?_⟩
  rcases x with i | j
  · exact (completeBipartite_adj_inl_inr 0 0).reachable.trans
      (completeBipartite_adj_inr_inl 0 i).reachable
  · exact (completeBipartite_adj_inl_inr 0 j).reachable

private lemma completeBipartite_edist_le_two (x y : Fin 3 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edist x y ≤ 2 := by
  rcases x with i | j <;> rcases y with i' | j'
  · calc (completeBipartiteGraph (Fin 3) (Fin 3)).edist (Sum.inl i) (Sum.inl i')
        ≤ (completeBipartiteGraph (Fin 3) (Fin 3)).edist (Sum.inl i) (Sum.inr 0) +
            (completeBipartiteGraph (Fin 3) (Fin 3)).edist (Sum.inr 0) (Sum.inl i') :=
          (completeBipartiteGraph (Fin 3) (Fin 3)).edist_triangle
      _ = 1 + 1 := by
          rw [edist_eq_one_iff_adj.mpr (completeBipartite_adj_inl_inr i 0),
            edist_eq_one_iff_adj.mpr (completeBipartite_adj_inr_inl 0 i')]
      _ = 2 := by norm_num
  · exact (edist_eq_one_iff_adj.mpr (completeBipartite_adj_inl_inr i j')).trans_le (by decide)
  · exact (edist_eq_one_iff_adj.mpr (completeBipartite_adj_inr_inl j i')).trans_le (by decide)
  · calc (completeBipartiteGraph (Fin 3) (Fin 3)).edist (Sum.inr j) (Sum.inr j')
        ≤ (completeBipartiteGraph (Fin 3) (Fin 3)).edist (Sum.inr j) (Sum.inl 0) +
            (completeBipartiteGraph (Fin 3) (Fin 3)).edist (Sum.inl 0) (Sum.inr j') :=
          (completeBipartiteGraph (Fin 3) (Fin 3)).edist_triangle
      _ = 1 + 1 := by
          rw [edist_eq_one_iff_adj.mpr (completeBipartite_adj_inr_inl j 0),
            edist_eq_one_iff_adj.mpr (completeBipartite_adj_inl_inr 0 j')]
      _ = 2 := by norm_num

private lemma completeBipartite_edist_inr_eq_two {j j' : Fin 3} (h : j ≠ j') :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edist (Sum.inr j) (Sum.inr j') = 2 := by
  refine le_antisymm (completeBipartite_edist_le_two _ _) ?_
  by_contra hlt
  push Not at hlt
  have hle1 : (completeBipartiteGraph (Fin 3) (Fin 3)).edist (Sum.inr j) (Sum.inr j') ≤ 1 :=
    Order.le_of_lt_succ hlt
  rcases le_iff_lt_or_eq.mp hle1 with hlt1 | heq1
  · have heq : (Sum.inr j : Fin 3 ⊕ Fin 3) = Sum.inr j' :=
      edist_eq_zero_iff.mp (Order.lt_one_iff.mp hlt1)
    exact h (Sum.inr.inj heq)
  · have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr j) (Sum.inr j') :=
      edist_eq_one_iff_adj.mp heq1
    rcases hadj with ⟨hL, _⟩ | ⟨_, hL⟩ <;> simp at hL

/-- Positive witness for `IsCutCondition` on `completeBipartiteGraph (Fin 3) (Fin 3)`: the right
part `Set.range Sum.inr` has weak diameter `2`, lies at distance `1 > 0` from
`{Sum.inl 0, Sum.inl 1}`, and intersects every path between `Sum.inl 0` and `Sum.inl 1`. -/
theorem isCutCondition_completeBipartite_witness :
    IsCutCondition (completeBipartiteGraph (Fin 3) (Fin 3)) (Sum.inl 0) (Sum.inl 1) 2 0 := by
  refine ⟨Set.range Sum.inr, ?_, ?_, ?_⟩
  · rw [weakEdiam_le_iff]
    intro x _ y _
    exact completeBipartite_edist_le_two x y
  · rw [lt_edistSets_iff_forall]
    rintro x ⟨j, rfl⟩ y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [edist_eq_one_iff_adj.mpr (completeBipartite_adj_inr_inl j 0)]; exact zero_lt_one
    · rw [edist_eq_one_iff_adj.mpr (completeBipartite_adj_inr_inl j 1)]; exact zero_lt_one
  · intro p _
    cases p with
    | @cons _ y _ hadj _ =>
      have hy : ∃ j : Fin 3, y = Sum.inr j := by
        rcases y with i | j
        · rcases hadj with ⟨_, hR⟩ | ⟨hR, _⟩ <;> simp at hR
        · exact ⟨j, rfl⟩
      obtain ⟨j, rfl⟩ := hy
      exact ⟨Sum.inr j, List.mem_cons_of_mem _ (Walk.start_mem_support _), ⟨j, rfl⟩⟩

/-- Negative witness for `IsCutCondition` on `completeBipartiteGraph (Fin 3) (Fin 3)` at
`(Sum.inl 0, Sum.inl 1, 1, 0)`: any separator disjoint from `{Sum.inl 0, Sum.inl 1}` must
contain all three right-part vertices `Sum.inr j`, giving weak diameter `2 > 1`. -/
theorem not_isCutCondition_completeBipartite_witness :
    ¬ IsCutCondition (completeBipartiteGraph (Fin 3) (Fin 3)) (Sum.inl 0) (Sum.inl 1) 1 0 := by
  classical
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  rintro ⟨F, hdiam, hdist, hcut⟩
  have hn0 : Sum.inl 0 ∉ F := fun h0 ↦ by
    have hgt := (lt_edistToSet_iff_forall.mp (lt_edistSets_pair_iff.mp hdist).1) (Sum.inl 0) h0
    rw [K33.edist_self, Nat.cast_zero] at hgt
    exact not_lt_zero hgt
  have hn1 : Sum.inl 1 ∉ F := fun h1 ↦ by
    have hgt := (lt_edistToSet_iff_forall.mp (lt_edistSets_pair_iff.mp hdist).2) (Sum.inl 1) h1
    rw [K33.edist_self, Nat.cast_zero] at hgt
    exact not_lt_zero hgt
  have hmem_inr : ∀ j : Fin 3, Sum.inr j ∈ F := fun j ↦ by
    let w : K33.Walk (Sum.inl 0) (Sum.inl 1) :=
      Walk.cons (completeBipartite_adj_inl_inr 0 j)
        (Walk.cons (completeBipartite_adj_inr_inl j 1) Walk.nil)
    obtain ⟨z, hzw, hzF⟩ := hcut w.toPath w.toPath.isPath
    have hz_sup : z ∈ w.support := w.support_toPath_subset_support hzw
    simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz_sup
    rcases hz_sup with rfl | rfl | rfl
    · exact False.elim (hn0 hzF)
    · exact hzF
    · exact False.elim (hn1 hzF)
  have hle1 : K33.edist (Sum.inr 0) (Sum.inr 1) ≤ 1 :=
    weakEdiam_le_iff.mp hdiam (Sum.inr 0) (hmem_inr 0) (Sum.inr 1) (hmem_inr 1)
  have heq2 : K33.edist (Sum.inr 0) (Sum.inr 1) = 2 :=
    completeBipartite_edist_inr_eq_two (by decide)
  rw [heq2] at hle1
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) hle1

/-- Negative witness for `IsFlowCondition` on `completeBipartiteGraph (Fin 3) (Fin 3)` at
`(Sum.inl 0, Sum.inl 1, 2, 0)` via `cut_flow_duality_forward`. -/
theorem not_isFlowCondition_completeBipartite_witness :
    ¬ IsFlowCondition (completeBipartiteGraph (Fin 3) (Fin 3)) (Sum.inl 0) (Sum.inl 1) 2 0 :=
  cut_flow_duality_forward (completeBipartiteGraph (Fin 3) (Fin 3)) completeBipartite_connected
    (Sum.inl 0) (Sum.inl 1) 2 0 isCutCondition_completeBipartite_witness

/-- Positive witness for `IsFlowCondition` on `completeBipartiteGraph (Fin 3) (Fin 3)` at
`(Sum.inl 0, Sum.inl 1, 0, 1)`. -/
theorem isFlowCondition_completeBipartite_witness :
    IsFlowCondition (completeBipartiteGraph (Fin 3) (Fin 3)) (Sum.inl 0) (Sum.inl 1) 0 1 :=
  Or.inl ((completeBipartite_edist_le_two (Sum.inl 0) (Sum.inl 1)).trans (by decide))

/-- Witness exercising `cut_flow_duality` on `completeBipartiteGraph (Fin 3) (Fin 3)` at
`(Sum.inl 0, Sum.inl 1, 2, 0)`. -/
theorem cut_flow_duality_completeBipartite_witness :
    IsCutCondition (completeBipartiteGraph (Fin 3) (Fin 3)) (Sum.inl 0) (Sum.inl 1) 2 0 ∧
      ¬ IsFlowCondition (completeBipartiteGraph (Fin 3) (Fin 3)) (Sum.inl 0) (Sum.inl 1) 2 0 :=
  ⟨isCutCondition_completeBipartite_witness,
    (cut_flow_duality (completeBipartiteGraph (Fin 3) (Fin 3)) completeBipartite_connected
      (Sum.inl 0) (Sum.inl 1) 2 0).1 isCutCondition_completeBipartite_witness⟩

/-- Positive scattered-paths witness for `IsFlowCondition` on `cycleGraph 6` at `(0, 3, 0, 1)`:
`edist 0 3 = 3 > 2`, while the paths `1 — 2` and `5 — 4` are disjoint and have endpoints within
distance `1` of `0` and `3`. -/
theorem isFlowCondition_cycleGraph_six_witness :
    IsFlowCondition (cycleGraph 6) 0 3 0 1 := by
  have h12 : (cycleGraph 6).Adj 1 2 := by decide
  have h54 : (cycleGraph 6).Adj 5 4 := by decide
  have h01 : (cycleGraph 6).Adj 0 1 := by decide
  have h23 : (cycleGraph 6).Adj 2 3 := by decide
  have h05 : (cycleGraph 6).Adj 0 5 := by decide
  have h43 : (cycleGraph 6).Adj 4 3 := by decide
  refine Or.inr ⟨1, 2, 5, 4, h12.toWalk, h54.toWalk, h12.isPath_toWalk, h54.isPath_toWalk, ?_,
    le_of_eq (edist_eq_one_iff_adj.mpr h01.symm),
    le_of_eq (edist_eq_one_iff_adj.mpr h23),
    le_of_eq (edist_eq_one_iff_adj.mpr h05.symm),
    le_of_eq (edist_eq_one_iff_adj.mpr h43)⟩
  refine lt_of_eq_of_lt (Nat.cast_zero (R := ℕ∞)).symm (lt_edistSets_iff_forall.mpr ?_)
  intro x hx y hy
  have hx' : x = 1 ∨ x = 2 := by simpa using hx
  have hy' : y = 5 ∨ y = 4 := by simpa using hy
  have hpos : ∀ a b : Fin 6, a ≠ b → ((0 : ℕ) : ℕ∞) < (cycleGraph 6).edist a b :=
    fun a b hab ↦ (Nat.cast_zero (R := ℕ∞)).symm ▸ (cycleGraph 6).edist_pos_of_ne hab
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> exact hpos _ _ (by decide)

end Witnesses

end Papers.arxiv_2607_07111
