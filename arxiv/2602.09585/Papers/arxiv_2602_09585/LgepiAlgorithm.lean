module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.ConcreteGraphs
public import Papers.arxiv_2602_09585.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2602_09585.EulerPath
import Papers.arxiv_2602_09585.Preliminaries
import Papers.arxiv_2602_09585.TrailingPath

/-!
# Computable `LGEPI` Algorithm, Complexity Analysis, and Cutoff Corollary

This module formalizes the algorithmic results of Section 2.1 of Aryan Sanghi, Anubhav Dhar, and
Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), under standard Lean axioms.

## Main declarations

- **Computable `LGEPI` procedure**: `lgepiAlgRun`, `lgepiAlg`, `lgepiSteps` (repaired with the
  initial path-graph branch), returning the exact set of indices `k` for which `L^k(G)` has an
  Euler path together with a tracked operation count.
- **Exactness and complexity bounds**: `card_iterVerts_two_le`,
  `card_edgeFinset_iterLineGraph_two_le`, `theorem_alg_lgepi_correct`, `theorem_alg_lgepi_steps`,
  `theorem_alg_lgepi`, and `corollary_eulerPath_eventually_false`.
- **Source erratum counterexample**: `lgepiLiteralOutput` and
  `counterexample_alg_lgepi_pathGraph_six` (witnessing the missing path-graph branch in
  `alg:LGEPI`).

## Source correspondence

- `Euler_trail.tex`: `thm:alg-LGEPD`, `alg:LGEPI`, and the polynomial cutoff corollary.

## Formalization Notes

In `arXiv:2602.09585v1`, Algorithm 1 (`alg:LGEPI`, `Euler_trail.tex:330-358`) omits the branch for
path graphs `P_n` (`n ≥ 6`), returning a set missing `k ∈ {4, ..., n - 2}`. `P_6` refutes the
literal algorithm via `counterexample_alg_lgepi_pathGraph_six`, and `lgepiAlgRun` adds the
`isPathBool` branch returning `Finset.range (n - 1)`.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph
open scoped Papers.arxiv_2602_09585

section LGEPI

universe u v

variable {V : Type u} {W : Type v}

/-! ### 1. Connected Size Bounds and Computable Primitives -/

private lemma connected_card_le_edgeFinset_add_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  have h := hconn.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at h

private lemma connected_card_sq_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V * Fintype.card V ≤ Fintype.card V ^ 2 * G.edgeFinset.card + 1 := by
  by_cases hm : G.edgeFinset.card = 0
  · have hle := connected_card_le_edgeFinset_add_one hconn
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    have h1 : Fintype.card V = 1 := by omega
    rw [h1]; norm_num
  · have : 1 ≤ G.edgeFinset.card := Nat.pos_of_ne_zero hm
    nlinarith

private lemma iso_card_edgeFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have h1 := Fintype.card_congr (Equiv.ofBijective
    (fun e : G.edgeSet ↦ (⟨Sym2.map φ e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b => exact φ.map_adj_iff.mpr he⟩ : H.edgeSet))
    ⟨fun a b h ↦ Subtype.ext ((Sym2.map.injective φ.injective) (congrArg Subtype.val h)),
     fun ⟨e, he⟩ ↦ by
       induction e using Sym2.ind with | _ a b =>
         refine ⟨⟨s(φ.symm a, φ.symm b), φ.symm.map_adj_iff.mpr he⟩, Subtype.ext ?_⟩
         simp⟩)
  rwa [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet] at h1

private def singletonListOption {α : Type*} : List α → Option α
  | [a] => some a
  | _ => none

private lemma singletonListOption_perm {α : Type*} {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    singletonListOption l₁ = singletonListOption l₂ := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁'⟩⟩
  · obtain rfl := List.perm_nil.mp h.symm; rfl
  · obtain rfl := List.perm_singleton.mp h.symm; rfl
  · have hlen := h.length_eq
    rcases l₂ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all [singletonListOption]

private def singletonOption {α : Type*} (s : Finset α) : Option α :=
  Quot.lift singletonListOption (fun _ _ h ↦ singletonListOption_perm h) s.1

private lemma singletonOption_eq_some_iff {α : Type*} {s : Finset α} {a : α} :
    singletonOption s = some a ↔ s = {a} := by
  rcases s with ⟨m, hm⟩
  induction m using Quot.ind with | _ l =>
  change singletonListOption l = some a ↔ (⟨⟦l⟧, hm⟩ : Finset α) = {a}
  rcases l with _ | ⟨x, _ | ⟨y, l'⟩⟩
  · simp [singletonListOption, Finset.ext_iff]
  · simp only [singletonListOption, Option.some.injEq, Finset.ext_iff, Finset.mem_singleton]
    refine ⟨fun h z ↦ ?_, fun h ↦ ?_⟩
    · subst h
      change z ∈ Multiset.ofList [x] ↔ z = x
      simp
    · simpa [Finset.mem_mk, Multiset.mem_coe] using (h x).mp (by simp [Finset.mem_mk])
  · constructor
    · intro h; simp [singletonListOption] at h
    · intro h
      have hc := congrArg Finset.card h
      simp only [Finset.card_mk, Multiset.quot_mk_to_coe, Multiset.coe_card, List.length_cons,
        Finset.card_singleton] at hc
      omega

private def isPathBool [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Bool :=
  (1 ≤ Fintype.card V) && (G.edgeFinset.card + 1 == Fintype.card V) &&
    ((Finset.univ.filter fun v ↦ 2 < G.degree v).card == 0)

private lemma isPathBool_eq_true_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) : isPathBool G = true ↔ IsPathGraph G := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  simp only [isPathBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, not_lt, true_imp_iff, hpos, true_and]
  rw [isPathGraph_iff_isTree_and_degree_le_two, SimpleGraph.isTree_iff_connected_and_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  exact ⟨fun ⟨hc, hdeg⟩ ↦ ⟨⟨hconn, hc⟩, hdeg⟩, fun ⟨⟨_, hc⟩, hdeg⟩ ↦ ⟨hc, hdeg⟩⟩

private def isEg0Check [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Bool × ℕ :=
  if (Fintype.card V == 6) && (G.edgeFinset.card == 5) then
    (decide (∃ v₀ : V, ∃ v₁ ∈ G.neighborFinset v₀, ∃ v₂ ∈ G.neighborFinset v₀,
      ∃ v₃ ∈ G.neighborFinset v₀, ∃ v₄ ∈ G.neighborFinset v₁, ∃ v₅ ∈ G.neighborFinset v₄,
        [v₀, v₁, v₂, v₃, v₄, v₅].Nodup), 46656)
  else
    (false, 2)

private lemma isEg0Check_eq_true_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    (isEg0Check G).1 = true ↔ Nonempty (G ≃g eg0Graph) := by
  unfold isEg0Check
  split_ifs with hnm
  · simp only [Bool.and_eq_true, beq_iff_eq] at hnm
    rcases hnm with ⟨hcard, hedges⟩
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨v₀, v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, v₅, hv₅, hnod⟩
      rw [mem_neighborFinset] at hv₁ hv₂ hv₃ hv₄ hv₅
      let f : Fin 6 → V
        | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅
      have hfnod : Function.Injective f := fun i j hij ↦ by
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true] at hnod
        fin_cases i <;> fin_cases j <;> simp only [f] at hij <;> first | rfl | exact (by tauto)
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfnod, by simpa using hcard.symm⟩
      let emb : Sym2 (Fin 6) ↪ Sym2 V := ⟨Sym2.map f, Sym2.map.injective hfnod⟩
      let E₀ : Finset (Sym2 V) := eg0Graph.edgeFinset.map emb
      have hE₀_card : E₀.card = 5 := by rw [Finset.card_map]; decide
      have hE₀_sub : E₀ ⊆ G.edgeFinset := fun e he ↦ by
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
        induction e₀ using Sym2.ind with | _ a b =>
          rw [mem_edgeFinset, mem_edgeSet, eg0Graph_adj] at he₀
          have hadj : G.Adj (f a) (f b) := by
            rcases he₀ with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [f, hv₁, hv₁.symm, hv₂, hv₂.symm, hv₃, hv₃.symm,
                hv₄, hv₄.symm, hv₅, hv₅.symm]
          exact (mem_edgeFinset).mpr ((mem_edgeSet G).mpr hadj)
      have hE₀_eq : E₀ = G.edgeFinset := Finset.eq_of_subset_of_card_le hE₀_sub (by omega)
      refine ⟨Iso.symm ⟨Equiv.ofBijective f hbij, fun {i j} ↦ ?_⟩⟩
      change G.Adj (f i) (f j) ↔ eg0Graph.Adj i j
      have hsym : emb s(i, j) = s(f i, f j) := rfl
      rw [← mem_edgeSet, ← mem_edgeFinset, ← hE₀_eq, ← hsym, Finset.mem_map' emb,
        mem_edgeFinset, mem_edgeSet]
    · rintro ⟨φ⟩
      refine ⟨φ.symm 0, φ.symm 1, ?_, φ.symm 2, ?_, φ.symm 3, ?_, φ.symm 4, ?_,
        φ.symm 5, ?_, ?_⟩
      all_goals try
        exact (mem_neighborFinset _ _ _).mpr (φ.symm.map_adj_iff.mpr (by decide))
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true, φ.symm.injective.eq_iff]
      decide
  · simp only [false_iff, not_nonempty_iff]
    refine ⟨fun φ ↦ hnm ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨by simpa using Fintype.card_congr φ.toEquiv,
      (iso_card_edgeFinset_eq φ).trans (by decide)⟩

/-! ### 2. `O(n^2 m)` Neighborhoods, Degrees, and Odd-Vertex Sets on `L(G)` and `L^2(G)` -/

private def edgeSetFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset G.edgeSet :=
  G.edgeFinset.attach.map
    ⟨fun (e : ↥G.edgeFinset) ↦ ⟨e.1, (mem_edgeFinset).mp e.2⟩,
     fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

private lemma edgeSetFinset_eq_univ [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : edgeSetFinset G = Finset.univ := by
  ext ⟨e, he⟩
  simp only [edgeSetFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_univ, iff_true]
  exact ⟨e, (mem_edgeFinset).mpr he, rfl⟩

private lemma card_edgeSetFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (edgeSetFinset G).card = G.edgeFinset.card := by
  rw [edgeSetFinset_eq_univ, Finset.card_univ, SimpleGraph.card_edgeSet]

private def deg1Alg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) : ℕ :=
  Sym2.lift ⟨fun u v ↦ G.degree u + G.degree v - 2, fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e.1

private lemma deg1Alg_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet) : deg1Alg G e = G.lineGraph.degree e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    simp only [deg1Alg, Sym2.lift_mk]
    exact (proposition_degree_lineGraph_edge G he).symm

private def halfL1Nbrs [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Finset G.edgeSet :=
  ((G.neighborFinset u).erase v).attach.map
    ⟨fun w ↦ ⟨s(u, w.1), (mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase w.2)⟩,
     fun _ w₂ h ↦ by
       have hv := congrArg Subtype.val h
       rcases Sym2.eq_iff.mp hv with ⟨_, h2⟩ | ⟨h1, _⟩
       · exact Subtype.ext h2
       · have ha := (mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase w₂.2)
         exact (ha.ne h1).elim⟩

private lemma mem_halfL1Nbrs_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} {e₂ : G.edgeSet} :
    e₂ ∈ halfL1Nbrs G u v ↔ ∃ w, G.Adj u w ∧ w ≠ v ∧ e₂.1 = s(u, w) := by
  simp only [halfL1Nbrs, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨w, hw, heq⟩
    rw [Finset.mem_erase, mem_neighborFinset] at hw
    exact ⟨w, hw.2, hw.1, congrArg Subtype.val heq.symm⟩
  · rintro ⟨w, hadj, hne, heq⟩
    exact ⟨w, Finset.mem_erase.mpr ⟨hne, (mem_neighborFinset _ _ _).mpr hadj⟩,
      Subtype.ext heq.symm⟩

private lemma halfL1Nbrs_disjoint [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    Disjoint (halfL1Nbrs G u v) (halfL1Nbrs G v u) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨w₁, _, hw1v, he1⟩ := (mem_halfL1Nbrs_iff G).mp h1
  obtain ⟨w₂, _, _, he2⟩ := (mem_halfL1Nbrs_iff G).mp h2
  rcases Sym2.eq_iff.mp (he1.symm.trans he2) with ⟨h, _⟩ | ⟨_, h⟩
  · exact huv h
  · exact hw1v h

private def l1Nbrs [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet) : Finset G.edgeSet :=
  Sym2.lift ⟨fun u v ↦ if h : u = v then ∅ else
    (halfL1Nbrs G u v).disjUnion (halfL1Nbrs G v u) (halfL1Nbrs_disjoint G h),
    fun u v ↦ by
      by_cases h : u = v
      · simp [h]
      · have h' : ¬ v = u := Ne.symm h
        simp only [h, h', ↓reduceDIte]
        exact Finset.disjUnion_comm _ _ _⟩ e.1

private lemma mem_l1Nbrs_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e₁ e₂ : G.edgeSet} :
    e₂ ∈ l1Nbrs G e₁ ↔ G.lineGraph.Adj e₁ e₂ := by
  rcases e₁ with ⟨e₁, he₁⟩
  induction e₁ using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he₁
    have huv : u ≠ v := he₁.ne
    have hdef : l1Nbrs G ⟨s(u, v), he₁⟩ =
        (halfL1Nbrs G u v).disjUnion (halfL1Nbrs G v u) (halfL1Nbrs_disjoint G huv) := by
      simp only [l1Nbrs, Sym2.lift_mk, huv, ↓reduceDIte]
    rw [hdef, Finset.mem_disjUnion, mem_halfL1Nbrs_iff, mem_halfL1Nbrs_iff,
      lineGraph_adj_iff_exists]
    constructor
    · rintro (⟨w, _, hne, he2⟩ | ⟨w, _, hne, he2⟩)
      · refine ⟨fun heq ↦ ?_, u, Sym2.mem_mk_left _ _, he2 ▸ Sym2.mem_mk_left _ _⟩
        rcases Sym2.eq_iff.mp (he2 ▸ congrArg Subtype.val heq) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hne h2.symm
        · exact huv h2.symm
      · refine ⟨fun heq ↦ ?_, v, Sym2.mem_mk_right _ _, he2 ▸ Sym2.mem_mk_left _ _⟩
        rcases Sym2.eq_iff.mp (he2 ▸ congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact hne h1.symm
    · rintro ⟨hne, z, hz1, hz2⟩
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₂ using Sym2.ind with | _ a b =>
        rw [mem_edgeSet] at he₂
        simp only [Sym2.mem_iff] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
        · exact .inl ⟨b, he₂, fun h ↦ hne (Subtype.ext (by simp [h])), rfl⟩
        · exact .inl ⟨a, he₂.symm, fun h ↦ hne (Subtype.ext (by simp [h, Sym2.eq_swap])),
            Sym2.eq_swap⟩
        · exact .inr ⟨b, he₂, fun h ↦ hne (Subtype.ext (by simp [h, Sym2.eq_swap])), rfl⟩
        · exact .inr ⟨a, he₂.symm, fun h ↦ hne (Subtype.ext (by simp [h])), Sym2.eq_swap⟩

private lemma l1Nbrs_eq_neighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : G.edgeSet) : l1Nbrs G e = G.lineGraph.neighborFinset e := by
  ext e'; rw [mem_l1Nbrs_iff, mem_neighborFinset]

private lemma card_l1Nbrs_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : G.edgeSet) : (l1Nbrs G e).card ≤ 2 * Fintype.card V := by
  rw [l1Nbrs_eq_neighborFinset, card_neighborFinset_eq_degree, ← deg1Alg_eq]
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
    simp only [deg1Alg, Sym2.lift_mk]
    have hdu := G.degree_lt_card_verts u; have hdv := G.degree_lt_card_verts v; omega

private def deg2Alg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e' : ↥G.lineGraph.edgeSet) : ℕ :=
  Sym2.lift ⟨fun e₁ e₂ ↦ deg1Alg G e₁ + deg1Alg G e₂ - 2,
    fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e'.1

private lemma deg2Alg_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e' : ↥G.lineGraph.edgeSet) : deg2Alg G e' = G.lineGraph.lineGraph.degree e' := by
  rcases e' with ⟨e', he'⟩
  induction e' using Sym2.ind with | _ e₁ e₂ =>
    rw [mem_edgeSet] at he'
    simp only [deg2Alg, Sym2.lift_mk]
    rw [deg1Alg_eq, deg1Alg_eq]
    exact (proposition_degree_lineGraph_edge G.lineGraph he').symm

private def halfL2Nbrs [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e₁ e₂ : G.edgeSet) : Finset ↥G.lineGraph.edgeSet :=
  ((l1Nbrs G e₁).erase e₂).attach.map
    ⟨fun a ↦ ⟨s(e₁, a.1), (mem_l1Nbrs_iff G).mp (Finset.mem_of_mem_erase a.2)⟩,
     fun _ a₂ h ↦ by
       have hv := congrArg Subtype.val h
       rcases Sym2.eq_iff.mp hv with ⟨_, h2⟩ | ⟨h1, _⟩
       · exact Subtype.ext h2
       · have ha := (mem_l1Nbrs_iff G).mp (Finset.mem_of_mem_erase a₂.2)
         exact (ha.ne h1).elim⟩

private lemma mem_halfL2Nbrs_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e₁ e₂ : G.edgeSet} {e' : ↥G.lineGraph.edgeSet} :
    e' ∈ halfL2Nbrs G e₁ e₂ ↔
      ∃ a : G.edgeSet, G.lineGraph.Adj e₁ a ∧ a ≠ e₂ ∧ e'.1 = s(e₁, a) := by
  simp only [halfL2Nbrs, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨a, ha⟩, heq⟩
    rw [Finset.mem_erase, mem_l1Nbrs_iff] at ha
    exact ⟨a, ha.2, ha.1, congrArg Subtype.val heq.symm⟩
  · rintro ⟨a, hadj, hne, heq⟩
    exact ⟨⟨a, Finset.mem_erase.mpr ⟨hne, (mem_l1Nbrs_iff G).mpr hadj⟩⟩, Subtype.ext heq.symm⟩

private lemma halfL2Nbrs_disjoint [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e₁ e₂ : G.edgeSet} (h12 : e₁ ≠ e₂) :
    Disjoint (halfL2Nbrs G e₁ e₂) (halfL2Nbrs G e₂ e₁) := by
  rw [Finset.disjoint_left]
  intro e' h1 h2
  obtain ⟨a₁, _, ha1, he1⟩ := (mem_halfL2Nbrs_iff G).mp h1
  obtain ⟨a₂, _, _, he2⟩ := (mem_halfL2Nbrs_iff G).mp h2
  rcases Sym2.eq_iff.mp (he1.symm.trans he2) with ⟨h, _⟩ | ⟨_, h⟩
  · exact h12 h
  · exact ha1 h

private def l2Nbrs [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e' : ↥G.lineGraph.edgeSet) : Finset ↥G.lineGraph.edgeSet :=
  Sym2.lift ⟨fun e₁ e₂ ↦ if h : e₁ = e₂ then ∅ else
    (halfL2Nbrs G e₁ e₂).disjUnion (halfL2Nbrs G e₂ e₁) (halfL2Nbrs_disjoint G h),
    fun e₁ e₂ ↦ by
      by_cases h : e₁ = e₂
      · simp [h]
      · have h' : ¬ e₂ = e₁ := Ne.symm h
        simp only [h, h', ↓reduceDIte]
        exact Finset.disjUnion_comm _ _ _⟩ e'.1

private lemma mem_l2Nbrs_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e'₁ e'₂ : ↥G.lineGraph.edgeSet} :
    e'₂ ∈ l2Nbrs G e'₁ ↔ G.lineGraph.lineGraph.Adj e'₁ e'₂ := by
  rcases e'₁ with ⟨e'₁, he'₁⟩
  induction e'₁ using Sym2.ind with | _ e₁ e₂ =>
    rw [mem_edgeSet] at he'₁
    have h12 : e₁ ≠ e₂ := he'₁.ne
    have hdef : l2Nbrs G ⟨s(e₁, e₂), he'₁⟩ =
        (halfL2Nbrs G e₁ e₂).disjUnion (halfL2Nbrs G e₂ e₁) (halfL2Nbrs_disjoint G h12) := by
      simp only [l2Nbrs, Sym2.lift_mk, h12, ↓reduceDIte]
    rw [hdef, Finset.mem_disjUnion, mem_halfL2Nbrs_iff, mem_halfL2Nbrs_iff,
      lineGraph_adj_iff_exists]
    constructor
    · rintro (⟨a, _, hne, he2⟩ | ⟨a, _, hne, he2⟩)
      · refine ⟨fun heq ↦ ?_, e₁, Sym2.mem_mk_left _ _, he2 ▸ Sym2.mem_mk_left _ _⟩
        rcases Sym2.eq_iff.mp (he2 ▸ congrArg Subtype.val heq) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hne h2.symm
        · exact h12 h2.symm
      · refine ⟨fun heq ↦ ?_, e₂, Sym2.mem_mk_right _ _, he2 ▸ Sym2.mem_mk_left _ _⟩
        rcases Sym2.eq_iff.mp (he2 ▸ congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h12 h1
        · exact hne h1.symm
    · rintro ⟨hne, z, hz1, hz2⟩
      rcases e'₂ with ⟨e'₂, he'₂⟩
      induction e'₂ using Sym2.ind with | _ a b =>
        rw [mem_edgeSet] at he'₂
        simp only [Sym2.mem_iff] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
        · exact .inl ⟨b, he'₂, fun h ↦ hne (Subtype.ext (by simp [h])), rfl⟩
        · exact .inl ⟨a, he'₂.symm, fun h ↦ hne (Subtype.ext (by simp [h, Sym2.eq_swap])),
            Sym2.eq_swap⟩
        · exact .inr ⟨b, he'₂, fun h ↦ hne (Subtype.ext (by simp [h, Sym2.eq_swap])), rfl⟩
        · exact .inr ⟨a, he'₂.symm, fun h ↦ hne (Subtype.ext (by simp [h])), Sym2.eq_swap⟩

private lemma l2Nbrs_eq_neighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e' : ↥G.lineGraph.edgeSet) :
    l2Nbrs G e' = G.lineGraph.lineGraph.neighborFinset e' := by
  ext e''; rw [mem_l2Nbrs_iff, mem_neighborFinset]

private def ov0CountWithCost [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ × ℕ :=
  ((Finset.univ.filter fun v ↦ G.degree v % 2 == 1).card,
    Fintype.card V * Fintype.card V + Fintype.card V)

private lemma ov0CountWithCost_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ov0CountWithCost G).1 = (oddVertices G).card :=
  congrArg Finset.card (Finset.ext fun _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, mem_oddVertices_iff,
      Nat.odd_iff])

private def ov1CountWithCost [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ × ℕ :=
  let v1 := edgeSetFinset G
  ((v1.filter fun e₁ ↦ deg1Alg G e₁ % 2 == 1).card, v1.sum fun _ ↦ 2 * Fintype.card V + 2)

private lemma ov1CountWithCost_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (ov1CountWithCost G).1 = (oddVertices G.lineGraph).card := by
  simp only [ov1CountWithCost, edgeSetFinset_eq_univ]
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, deg1Alg_eq,
    mem_oddVertices_iff, Nat.odd_iff]

private lemma ov1CountWithCost_steps [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (ov1CountWithCost G).2 ≤ 4 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  simp only [ov1CountWithCost, Finset.sum_const, smul_eq_mul, card_edgeSetFinset]
  have hm : G.edgeFinset.card * (2 * Fintype.card V + 2) ≤
      G.edgeFinset.card * (4 * Fintype.card V ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
  have hr : G.edgeFinset.card * (4 * Fintype.card V ^ 2) =
      4 * (Fintype.card V ^ 2 * G.edgeFinset.card) := by ring
  omega

private def ov2VertsWithCost [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset ↥G.lineGraph.edgeSet × ℕ :=
  let n := Fintype.card V
  let v1 := edgeSetFinset G
  let odd1 := v1.filter fun e₁ ↦ deg1Alg G e₁ % 2 == 1
  let evenNbrs : G.edgeSet → Finset G.edgeSet := fun e₁ ↦
    (l1Nbrs G e₁).filter fun e₂ ↦ deg1Alg G e₂ % 2 == 0
  let verts : Finset ↥G.lineGraph.edgeSet := (odd1.sigma evenNbrs).attach.map
    ⟨fun ⟨⟨e₁, e₂⟩, hp⟩ ↦ ⟨s(e₁, e₂),
        (mem_l1Nbrs_iff G).mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1⟩,
     fun ⟨⟨e₁, e₂⟩, hp₁⟩ ⟨⟨e'₁, e'₂⟩, hp₂⟩ h ↦ by
       have ho₁ : deg1Alg G e₁ % 2 = 1 := by
         simpa using (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2
       have he'₂ : deg1Alg G e'₂ % 2 = 0 := by
         simpa using (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
       rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, _⟩
       · subst h1 h2; rfl
       · rw [h1] at ho₁; omega⟩
  let steps := v1.sum fun e₁ ↦ (5 * n + 4) + (l1Nbrs G e₁).sum fun _ ↦ 2 * n + 2
  (verts, steps)

private lemma ov2VertsWithCost_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (ov2VertsWithCost G).1 = oddVertices G.lineGraph.lineGraph := by
  ext ⟨e', he'⟩
  constructor
  · intro hm
    simp only [ov2VertsWithCost, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists] at hm
    obtain ⟨⟨e₁, e₂⟩, hp, hval⟩ := hm
    have hv : e' = s(e₁, e₂) := (congrArg Subtype.val hval).symm
    have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
    have h2 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
    have ho₁ : Odd (G.lineGraph.degree e₁) := by rw [← deg1Alg_eq, Nat.odd_iff]; simpa using h1
    have he₂ : Even (G.lineGraph.degree e₂) := by rw [← deg1Alg_eq, Nat.even_iff]; simpa using h2.2
    have hcrit : IsCriticalEdge G.lineGraph e' :=
      hv ▸ isCriticalEdge_mk_iff.mpr ⟨(mem_l1Nbrs_iff G).mp h2.1, ⟨fun _ ↦ he₂, fun _ ↦ ho₁⟩⟩
    exact (observation_odd_degree_lineGraph_iff_critical ⟨e', he'⟩).mpr hcrit
  · intro ho
    have hcrit := (observation_odd_degree_lineGraph_iff_critical ⟨e', he'⟩).mp ho
    induction e' using Sym2.ind with | _ a b =>
      obtain ⟨hadj, hpar⟩ := isCriticalEdge_mk_iff.mp hcrit
      simp only [ov2VertsWithCost, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_sigma, Finset.mem_filter, edgeSetFinset_eq_univ, Finset.mem_univ, beq_iff_eq,
        mem_l1Nbrs_iff, deg1Alg_eq]
      by_cases ha : Odd (G.lineGraph.degree a)
      · exact ⟨⟨a, b⟩, ⟨Nat.odd_iff.mp ha, hadj, Nat.even_iff.mp (hpar.mp ha)⟩, rfl⟩
      · have hb : Odd (G.lineGraph.degree b) := by
          by_contra hnb; exact ha (hpar.mpr (Nat.not_odd_iff_even.mp hnb))
        exact ⟨⟨b, a⟩, ⟨Nat.odd_iff.mp hb, hadj.symm, Nat.even_iff.mp (Nat.not_odd_iff_even.mp ha)⟩,
          Subtype.ext Sym2.eq_swap⟩

private lemma ov2VertsWithCost_steps [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (ov2VertsWithCost G).2 ≤ 17 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  simp only [ov2VertsWithCost, Finset.sum_const, smul_eq_mul]
  have hterm : ∀ e₁ ∈ edgeSetFinset G,
      (5 * Fintype.card V + 4) + (l1Nbrs G e₁).card * (2 * Fintype.card V + 2) ≤
        17 * Fintype.card V ^ 2 := fun e₁ _ ↦ by
    have hcard := card_l1Nbrs_le G e₁
    have hm := Nat.mul_le_mul_right (2 * Fintype.card V + 2) hcard
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, smul_eq_mul, card_edgeSetFinset] at hsum
  have hr : G.edgeFinset.card * (17 * Fintype.card V ^ 2) =
      17 * (Fintype.card V ^ 2 * G.edgeFinset.card) := by ring
  rw [hr] at hsum
  omega

private def ov3CountWithCost [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ × ℕ :=
  let n := Fintype.card V
  let v1 := edgeSetFinset G
  let c := v1.sum fun e₁ ↦
    let d₁ := deg1Alg G e₁
    let nbrs := l1Nbrs G e₁
    let o := (nbrs.filter fun e₂ ↦ (d₁ + deg1Alg G e₂ - 2) % 2 == 1).card
    let ev := (nbrs.filter fun e₂ ↦ (d₁ + deg1Alg G e₂ - 2) % 2 == 0).card
    o * ev
  let steps := v1.sum fun e₁ ↦ (5 * n + 4) + (l1Nbrs G e₁).sum fun _ ↦ 4 * n + 4
  (c, steps)

private lemma ov3CountWithCost_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (ov3CountWithCost G).1 = (oddVertices (iterLineGraph G 3)).card := by
  change (ov3CountWithCost G).1 = (oddVertices (iterLineGraph G 2).lineGraph).card
  rw [card_oddVertices_lineGraph_eq_card_criticalEdges (iterLineGraph G 2)]
  change (ov3CountWithCost G).1 = (criticalEdges G.lineGraph.lineGraph).card
  simp only [ov3CountWithCost, edgeSetFinset_eq_univ]
  let oddN : G.edgeSet → Finset G.edgeSet := fun e₁ ↦
    (l1Nbrs G e₁).filter fun e₂ ↦ (deg1Alg G e₁ + deg1Alg G e₂ - 2) % 2 == 1
  let evN : G.edgeSet → Finset G.edgeSet := fun e₁ ↦
    (l1Nbrs G e₁).filter fun e₂ ↦ (deg1Alg G e₁ + deg1Alg G e₂ - 2) % 2 == 0
  let S : Finset (Σ _ : G.edgeSet, G.edgeSet × G.edgeSet) :=
    Finset.univ.sigma fun e₁ ↦ oddN e₁ ×ˢ evN e₁
  have hcard_sigma :
      (∑ e₁ : G.edgeSet, (oddN e₁).card * (evN e₁).card) = S.card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun e₁ _ ↦ (Finset.card_product _ _).symm
  change (∑ e₁ : G.edgeSet, (oddN e₁).card * (evN e₁).card) = _
  rw [hcard_sigma]
  have mem_S_iff : ∀ {e₁ a b : G.edgeSet},
      (⟨e₁, (a, b)⟩ : Σ _ : G.edgeSet, G.edgeSet × G.edgeSet) ∈ S ↔
        G.lineGraph.Adj e₁ a ∧ G.lineGraph.Adj e₁ b ∧
        (deg1Alg G e₁ + deg1Alg G a - 2) % 2 = 1 ∧
        (deg1Alg G e₁ + deg1Alg G b - 2) % 2 = 0 := fun {e₁ a b} ↦ by
    simp only [S, oddN, evN, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_filter, mem_l1Nbrs_iff, beq_iff_eq]
    tauto
  let mkEdge : (p : Σ _ : G.edgeSet, G.edgeSet × G.edgeSet) → p ∈ S →
      Sym2 ↥G.lineGraph.edgeSet := fun p hp ↦
    have hm := mem_S_iff.mp hp
    s(⟨s(p.1, p.2.1), hm.1⟩, ⟨s(p.1, p.2.2), hm.2.1⟩)
  refine Finset.card_bij mkEdge ?_ ?_ ?_
  · rintro ⟨e₁, ⟨e_o, e_e⟩⟩ hp
    obtain ⟨hao, hae, ho_mod, he_mod⟩ := mem_S_iff.mp hp
    let x : ↥G.lineGraph.edgeSet := ⟨s(e₁, e_o), hao⟩
    let y : ↥G.lineGraph.edgeSet := ⟨s(e₁, e_e), hae⟩
    have hdx : Odd (G.lineGraph.lineGraph.degree x) := by
      rw [← deg2Alg_eq]; simp only [deg2Alg, x, Sym2.lift_mk, Nat.odd_iff]; exact ho_mod
    have hdy : Even (G.lineGraph.lineGraph.degree y) := by
      rw [← deg2Alg_eq]; simp only [deg2Alg, y, Sym2.lift_mk, Nat.even_iff]; exact he_mod
    have hxy : x ≠ y := fun h ↦ (Nat.not_odd_iff_even.mpr hdy) (h ▸ hdx)
    have hadj2 : G.lineGraph.lineGraph.Adj x y :=
      lineGraph_adj_iff_exists.mpr ⟨hxy, e₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    exact mem_criticalEdges_iff.mpr
      (isCriticalEdge_mk_iff.mpr ⟨hadj2, ⟨fun _ ↦ hdy, fun _ ↦ hdx⟩⟩)
  · rintro ⟨e₁, ⟨e_o, e_e⟩⟩ hp₁ ⟨e'₁, ⟨e'_o, e'_e⟩⟩ hp₂ hmk
    obtain ⟨hao1, hae1, ho1, he1⟩ := mem_S_iff.mp hp₁
    obtain ⟨hao2, hae2, _, he2⟩ := mem_S_iff.mp hp₂
    have hdx1 : Odd (G.lineGraph.lineGraph.degree ⟨s(e₁, e_o), hao1⟩) := by
      rw [← deg2Alg_eq]; simp only [deg2Alg, Sym2.lift_mk, Nat.odd_iff]; exact ho1
    have hdy1 : Even (G.lineGraph.lineGraph.degree ⟨s(e₁, e_e), hae1⟩) := by
      rw [← deg2Alg_eq]; simp only [deg2Alg, Sym2.lift_mk, Nat.even_iff]; exact he1
    have hdy2 : Even (G.lineGraph.lineGraph.degree ⟨s(e'₁, e'_e), hae2⟩) := by
      rw [← deg2Alg_eq]; simp only [deg2Alg, Sym2.lift_mk, Nat.even_iff]; exact he2
    rcases Sym2.eq_iff.mp hmk with ⟨hx, hy⟩ | ⟨hx, _⟩
    · have hxv : (s(e₁, e_o) : Sym2 G.edgeSet) = s(e'₁, e'_o) := congrArg Subtype.val hx
      have hyv : (s(e₁, e_e) : Sym2 G.edgeSet) = s(e'₁, e'_e) := congrArg Subtype.val hy
      have hne_oe : e_o ≠ e_e := fun h ↦ by
        have h' : (⟨s(e₁, e_o), hao1⟩ : ↥G.lineGraph.edgeSet) = ⟨s(e₁, e_e), hae1⟩ :=
          Subtype.ext (congrArg (fun z ↦ s(e₁, z)) h)
        rw [h'] at hdx1; exact (Nat.not_odd_iff_even.mpr hdy1) hdx1
      have he1_eq : e₁ = e'₁ := by
        rcases Sym2.eq_iff.mp hxv with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · rcases Sym2.eq_iff.mp hyv with ⟨k1, _⟩ | ⟨_, k2⟩
          · exact k1
          · exact (hne_oe (h2.trans k2.symm)).elim
      have ho_eq : e_o = e'_o := by
        rcases Sym2.eq_iff.mp hxv with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact (hao1.ne (he1_eq.trans h2.symm)).elim
      have he_eq : e_e = e'_e := by
        rcases Sym2.eq_iff.mp hyv with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact (hae1.ne (he1_eq.trans h2.symm)).elim
      exact Sigma.ext he1_eq (heq_of_eq (Prod.ext ho_eq he_eq))
    · rw [hx] at hdx1; exact (Nat.not_odd_iff_even.mpr hdy2 hdx1).elim
  · intro c hc
    have hc' := mem_criticalEdges_iff.mp hc
    induction c using Sym2.ind with | _ x y =>
      obtain ⟨hadj, hpar⟩ := isCriticalEdge_mk_iff.mp hc'
      obtain ⟨_, z, hzx, hzy⟩ := lineGraph_adj_iff_exists.mp hadj
      have hop : ∀ (p : ↥G.lineGraph.edgeSet), z ∈ p.1 →
          ∃ w, G.lineGraph.Adj z w ∧ p.1 = s(z, w) := fun ⟨ep, hep⟩ hz ↦ by
        induction ep using Sym2.ind with | _ a b =>
          rw [mem_edgeSet] at hep
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact ⟨b, hep, rfl⟩
          · exact ⟨a, hep.symm, Sym2.eq_swap⟩
      have makeEdge : ∀ {p₁ p₂ : ↥G.lineGraph.edgeSet},
          Odd (G.lineGraph.lineGraph.degree p₁) →
          Even (G.lineGraph.lineGraph.degree p₂) →
          z ∈ p₁.1 → z ∈ p₂.1 →
          ∃ a, ∃ ha : a ∈ S, mkEdge a ha = s(p₁, p₂) := by
        intro p₁ p₂ ho₁ he₂ hz1 hz2
        obtain ⟨w₁, hw1_adj, hw1⟩ := hop p₁ hz1
        obtain ⟨w₂, hw2_adj, hw2⟩ := hop p₂ hz2
        have hpx : p₁ = ⟨s(z, w₁), hw1_adj⟩ := Subtype.ext hw1
        have hpy : p₂ = ⟨s(z, w₂), hw2_adj⟩ := Subtype.ext hw2
        have ho_w₁ : (deg1Alg G z + deg1Alg G w₁ - 2) % 2 = 1 := by
          rw [hpx, ← deg2Alg_eq] at ho₁
          simpa only [deg2Alg, Sym2.lift_mk, Nat.odd_iff] using ho₁
        have he_w₂ : (deg1Alg G z + deg1Alg G w₂ - 2) % 2 = 0 := by
          rw [hpy, ← deg2Alg_eq] at he₂
          simpa only [deg2Alg, Sym2.lift_mk, Nat.even_iff] using he₂
        have hpS : ⟨z, (w₁, w₂)⟩ ∈ S := mem_S_iff.mpr ⟨hw1_adj, hw2_adj, ho_w₁, he_w₂⟩
        refine ⟨⟨z, (w₁, w₂)⟩, hpS, ?_⟩
        simp only [mkEdge, ← hpx, ← hpy]
      by_cases hx_odd : Odd (G.lineGraph.lineGraph.degree x)
      · exact makeEdge hx_odd (hpar.mp hx_odd) hzx hzy
      · have hy_odd : Odd (G.lineGraph.lineGraph.degree y) := by
          by_contra hny; exact hx_odd (hpar.mpr (Nat.not_odd_iff_even.mp hny))
        obtain ⟨a', ha', hmk⟩ := makeEdge hy_odd (Nat.not_odd_iff_even.mp hx_odd) hzy hzx
        exact ⟨a', ha', hmk.trans Sym2.eq_swap⟩

private lemma ov3CountWithCost_steps [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (ov3CountWithCost G).2 ≤ 25 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  simp only [ov3CountWithCost, Finset.sum_const, smul_eq_mul]
  have hterm : ∀ e₁ ∈ edgeSetFinset G,
      (5 * Fintype.card V + 4) + (l1Nbrs G e₁).card * (4 * Fintype.card V + 4) ≤
        25 * Fintype.card V ^ 2 := fun e₁ _ ↦ by
    have hcard := card_l1Nbrs_le G e₁
    have hm := Nat.mul_le_mul_right (4 * Fintype.card V + 4) hcard
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, smul_eq_mul, card_edgeSetFinset] at hsum
  have hr : G.edgeFinset.card * (25 * Fintype.card V ^ 2) =
      25 * (Fintype.card V ^ 2 * G.edgeFinset.card) := by ring
  rw [hr] at hsum
  omega

/-! ### 3. Static Degree/Size Bounds on `L^2(G)` and `L^3(G)` -/

/-- For any finite simple graph `G` with `n` vertices and `m` edges, `|V(L^2(G))| ≤ n * m`. -/
theorem card_iterVerts_two_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (iterVerts G 2) ≤ Fintype.card V * G.edgeFinset.card := by
  change Fintype.card G.lineGraph.edgeSet ≤ Fintype.card V * G.edgeFinset.card
  rw [SimpleGraph.card_edgeSet]
  have hhand := G.lineGraph.sum_degrees_eq_twice_card_edges
  have hle : ∑ e : G.edgeSet, G.lineGraph.degree e ≤
      ∑ _e : G.edgeSet, 2 * Fintype.card V := by
    refine Finset.sum_le_sum fun ⟨e, he⟩ _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      rw [proposition_degree_lineGraph_edge G he]
      have hdu := G.degree_lt_card_verts u
      have hdv := G.degree_lt_card_verts v
      omega
  rw [Finset.sum_const, Finset.card_univ, SimpleGraph.card_edgeSet, smul_eq_mul] at hle
  have hrew : G.edgeFinset.card * (2 * Fintype.card V) =
      2 * (Fintype.card V * G.edgeFinset.card) := by ring
  rw [hrew] at hle
  omega

/-- For any finite simple graph `G` with `n` vertices and `m` edges,
`|E(L^2(G))| = |V(L^3(G))| ≤ 2 * n^2 * m`. -/
theorem card_edgeFinset_iterLineGraph_two_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (iterLineGraph G 2).edgeFinset.card ≤ 2 * Fintype.card V ^ 2 * G.edgeFinset.card ∧
      Fintype.card (iterVerts G 3) ≤ 2 * Fintype.card V ^ 2 * G.edgeFinset.card := by
  change G.lineGraph.lineGraph.edgeFinset.card ≤ 2 * Fintype.card V ^ 2 * G.edgeFinset.card ∧
    Fintype.card G.lineGraph.lineGraph.edgeSet ≤ 2 * Fintype.card V ^ 2 * G.edgeFinset.card
  have hhand := G.lineGraph.lineGraph.sum_degrees_eq_twice_card_edges
  have hle : ∑ e' : ↥G.lineGraph.edgeSet, G.lineGraph.lineGraph.degree e' ≤
      ∑ _e' : ↥G.lineGraph.edgeSet, 4 * Fintype.card V := by
    refine Finset.sum_le_sum fun ⟨e', he'⟩ _ ↦ ?_
    induction e' using Sym2.ind with | _ e₁ e₂ =>
      rw [mem_edgeSet] at he'
      rw [proposition_degree_lineGraph_edge G.lineGraph he']
      have h1 : G.lineGraph.degree e₁ ≤ 2 * Fintype.card V := by
        rw [← card_neighborFinset_eq_degree, ← l1Nbrs_eq_neighborFinset]
        exact card_l1Nbrs_le G e₁
      have h2 : G.lineGraph.degree e₂ ≤ 2 * Fintype.card V := by
        rw [← card_neighborFinset_eq_degree, ← l1Nbrs_eq_neighborFinset]
        exact card_l1Nbrs_le G e₂
      omega
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  have h2 : Fintype.card ↥G.lineGraph.edgeSet ≤ Fintype.card V * G.edgeFinset.card :=
    card_iterVerts_two_le G
  have he2 : G.lineGraph.lineGraph.edgeFinset.card ≤
      2 * Fintype.card V ^ 2 * G.edgeFinset.card := by
    have hmul : Fintype.card ↥G.lineGraph.edgeSet * (4 * Fintype.card V) ≤
        (Fintype.card V * G.edgeFinset.card) * (4 * Fintype.card V) :=
      Nat.mul_le_mul_right _ h2
    have hre : (Fintype.card V * G.edgeFinset.card) * (4 * Fintype.card V) =
        2 * (2 * Fintype.card V ^ 2 * G.edgeFinset.card) := by ring
    omega
  exact ⟨he2, by rwa [SimpleGraph.card_edgeSet]⟩

/-! ### 4. Computable Non-Backtracking Trailing-Path Walk on `L^2(G)` -/

private def trailingWalkAux [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (prev curr : ↥G.lineGraph.edgeSet) (len fuel : ℕ) : Option ℕ × ℕ :=
  let n := Fintype.card V
  let d := deg2Alg G curr
  let stepDeg := 4 * n + 3
  if (4 ≤ d) && (d % 2 == 0) then
    (some len, stepDeg)
  else if d == 2 then
    match fuel with
    | 0 => (none, stepDeg)
    | fuel' + 1 =>
      let stepNbr := stepDeg + (14 * n + 6)
      match singletonOption ((l2Nbrs G curr).erase prev) with
      | none => (none, stepNbr)
      | some next =>
        let res := trailingWalkAux G curr next (len + 1) fuel'
        (res.1, stepNbr + res.2)
  else
    (none, stepDeg)

private def trailingWalkAlg [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (fuel : ℕ) (u₀ : ↥G.lineGraph.edgeSet) : Option ℕ × ℕ :=
  let n := Fintype.card V
  let stepDeg := 4 * n + 3
  if deg2Alg G u₀ == 1 then
    let stepNbr := stepDeg + (14 * n + 6)
    match singletonOption (l2Nbrs G u₀) with
    | none => (none, stepNbr)
    | some u₁ =>
      let res := trailingWalkAux G u₀ u₁ 1 fuel
      (res.1, stepNbr + res.2)
  else
    (none, stepDeg)

private lemma trailingWalkAux_steps_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (prev curr : ↥G.lineGraph.edgeSet) (len fuel : ℕ) :
    (trailingWalkAux G prev curr len fuel).2 ≤ (fuel + 1) * (18 * Fintype.card V + 9) := by
  induction fuel generalizing prev curr len with
  | zero =>
    unfold trailingWalkAux; dsimp only
    split_ifs <;> simp only [Nat.zero_add, Nat.one_mul] <;> omega
  | succ fuel' ih =>
    unfold trailingWalkAux; dsimp only
    split_ifs with h4 h2
    · nlinarith
    · cases hopt : singletonOption ((l2Nbrs G curr).erase prev) with
      | none => nlinarith
      | some next =>
        dsimp only
        have hih := ih curr next (len + 1)
        nlinarith
    · nlinarith

private lemma trailingWalkAlg_steps_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (u₀ : ↥G.lineGraph.edgeSet) :
    (trailingWalkAlg G (Fintype.card V * G.edgeFinset.card) u₀).2 ≤
      54 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hsq := connected_card_sq_le hconn
  have hlin : Fintype.card V ≤ Fintype.card V ^ 2 * G.edgeFinset.card + 1 := by nlinarith
  unfold trailingWalkAlg; dsimp only
  split_ifs with hd
  · cases hopt : singletonOption (l2Nbrs G u₀) with
    | none => nlinarith
    | some u₁ =>
      dsimp only
      have haux := trailingWalkAux_steps_le G u₀ u₁ 1 (Fintype.card V * G.edgeFinset.card)
      have h18 : Fintype.card V * G.edgeFinset.card * (18 * Fintype.card V + 9) ≤
          27 * (Fintype.card V ^ 2 * G.edgeFinset.card) := by nlinarith
      nlinarith
  · nlinarith

private structure TrailPrefix [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u₀ prev curr : ↥G.lineGraph.edgeSet) (p : G.lineGraph.lineGraph.Walk u₀ curr) : Prop where
  isPath : p.IsPath
  one_le_length : 1 ≤ p.length
  deg_start : G.lineGraph.lineGraph.degree u₀ = 1
  deg_internal : ∀ i, 0 < i → i < p.length → G.lineGraph.lineGraph.degree (p.getVert i) = 2
  prev_eq : prev = p.getVert (p.length - 1)

private lemma trailPrefix_agree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u₀ prev curr v : ↥G.lineGraph.edgeSet}
    {p : G.lineGraph.lineGraph.Walk u₀ curr} (hp : TrailPrefix G u₀ prev curr p)
    {q : G.lineGraph.lineGraph.Walk u₀ v} (hq : IsTrailingPath G.lineGraph.lineGraph q) :
    p.length ≤ q.length ∧ ∀ i ≤ p.length, q.getVert i = p.getVert i := by
  let H := G.lineGraph.lineGraph
  have hstep : ∀ i ≤ p.length, i ≤ q.length ∧ q.getVert i = p.getVert i := fun i ↦ by
    induction i using Nat.strong_induction_on with | ind i ih =>
      intro hip
      rcases i with _ | _ | k
      · exact ⟨Nat.zero_le _, by simp⟩
      · have hp1 := hp.one_le_length
        have hq1 := hq.2.1
        have hadj_p := p.adj_getVert_succ hp1
        have hadj_q := q.adj_getVert_succ hq1
        simp only [Walk.getVert_zero] at hadj_p hadj_q
        obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hp.deg_start
        exact ⟨hq1, (huniq _ hadj_q).trans (huniq _ hadj_p).symm⟩
      · obtain ⟨_, hqk⟩ := ih k (by omega) (by omega)
        obtain ⟨hk1_le_q, hqk1⟩ := ih (k + 1) (by omega) (by omega)
        have hk1_lt_q : k + 1 < q.length := by
          rcases Nat.eq_or_lt_of_le hk1_le_q with heq | hlt
          · have hv_eq : v = p.getVert (k + 1) := by rw [← hqk1, heq, Walk.getVert_length]
            have h4 := hq.2.2.2.2.1
            have h2 := hp.deg_internal (k + 1) (by omega) (by omega)
            rw [← hv_eq] at h2; omega
          · exact hlt
        refine ⟨hk1_lt_q, ?_⟩
        have hdeg2 : H.degree (p.getVert (k + 1)) = 2 :=
          hp.deg_internal (k + 1) (by omega) (by omega)
        have hadj_prev : H.Adj (p.getVert (k + 1)) (p.getVert k) :=
          (p.adj_getVert_succ (by omega : k < p.length)).symm
        have hadj_next : H.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) :=
          p.adj_getVert_succ (by omega : k + 1 < p.length)
        have hadj_q : H.Adj (p.getVert (k + 1)) (q.getVert (k + 2)) :=
          hqk1 ▸ q.adj_getVert_succ hk1_lt_q
        have hne_p : p.getVert k ≠ p.getVert (k + 2) := fun h ↦ by
          have := hp.isPath.getVert_injOn (by omega : k ≤ p.length) hip h; omega
        have hne_q : p.getVert k ≠ q.getVert (k + 2) := fun h ↦ by
          have := hq.1.getVert_injOn (by omega : k ≤ q.length) hk1_lt_q (hqk.trans h); omega
        have hpair : H.neighborFinset (p.getVert (k + 1)) =
            {p.getVert k, p.getVert (k + 2)} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj_prev,
              Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hadj_next)⟩)
            (by rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hne_p])).symm
        have hmem : q.getVert (k + 2) ∈ H.neighborFinset (p.getVert (k + 1)) :=
          (mem_neighborFinset _ _ _).mpr hadj_q
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hne_q.symm
  exact ⟨(hstep p.length le_rfl).1, fun i hi ↦ (hstep i hi).2⟩

private lemma trailingWalkAux_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    ∀ (fuel : ℕ) {u₀ prev curr : ↥G.lineGraph.edgeSet} {p : G.lineGraph.lineGraph.Walk u₀ curr},
      TrailPrefix G u₀ prev curr p →
      Fintype.card ↥G.lineGraph.edgeSet < p.length + fuel →
      ((∀ l, (trailingWalkAux G prev curr p.length fuel).1 = some l →
          HasTrailingPathAt G.lineGraph.lineGraph u₀ ∧
            trailingPathLength G.lineGraph.lineGraph u₀ = l) ∧
        ((trailingWalkAux G prev curr p.length fuel).1 = none →
          ¬ HasTrailingPathAt G.lineGraph.lineGraph u₀))
  | fuel, u₀, prev, curr, p, hp, hfuel => by
    let H := G.lineGraph.lineGraph
    unfold trailingWalkAux; dsimp only
    have hdeg_eq : deg2Alg G curr = H.degree curr := deg2Alg_eq G curr
    have hp1 := hp.one_le_length
    split_ifs with h4 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4
      have h4' : 4 ≤ H.degree curr ∧ Even (H.degree curr) := by
        rw [← hdeg_eq]; exact ⟨h4.1, Nat.even_iff.mpr h4.2⟩
      have htrail : IsTrailingPath H p :=
        ⟨hp.isPath, hp1, hp.deg_start, hp.deg_internal, h4'.1, h4'.2⟩
      refine ⟨fun l hl ↦ ?_, fun h ↦ by simp at h⟩
      simp only [Option.some.injEq] at hl; subst hl
      exact ⟨⟨curr, p, htrail⟩, trailingPathLength_of_isTrailingPath htrail⟩
    · simp only [beq_iff_eq] at h2
      have hdeg2 : H.degree curr = 2 := hdeg_eq ▸ h2
      have hsup_le : p.length + 1 ≤ Fintype.card ↥G.lineGraph.edgeSet := by
        rw [← Walk.length_support p]; exact hp.isPath.support_nodup.length_le_card
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := by
        rcases fuel with _ | fuel'
        · omega
        · exact ⟨fuel', rfl⟩
      have hadj_prev : H.Adj curr prev := by
        rw [hp.prev_eq]
        have h := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
        have hsub : p.length - 1 + 1 = p.length := by omega
        rw [hsub, Walk.getVert_length] at h; exact h.symm
      have hprev_mem : prev ∈ l2Nbrs G curr := by
        rw [l2Nbrs_eq_neighborFinset, mem_neighborFinset]; exact hadj_prev
      have hcard_erase : ((l2Nbrs G curr).erase prev).card = 1 := by
        rw [Finset.card_erase_of_mem hprev_mem, l2Nbrs_eq_neighborFinset,
          card_neighborFinset_eq_degree, hdeg2]
      obtain ⟨next, hnext_eq⟩ := Finset.card_eq_one.mp hcard_erase
      have hopt : singletonOption ((l2Nbrs G curr).erase prev) = some next :=
        singletonOption_eq_some_iff.mpr hnext_eq
      rw [hopt]; dsimp only
      have hnext_mem : next ∈ (l2Nbrs G curr).erase prev := by rw [hnext_eq]; simp
      have hadj_next : H.Adj curr next :=
        (mem_l2Nbrs_iff G).mp (Finset.mem_of_mem_erase hnext_mem)
      have hnext_ne_prev : next ≠ prev := Finset.ne_of_mem_erase hnext_mem
      have hnot_mem : next ∉ p.support := fun hmem ↦ by
        obtain ⟨j, hj_eq, hj_len⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
        rcases Nat.eq_or_lt_of_le hj_len with rfl | hj_lt
        · rw [Walk.getVert_length] at hj_eq; exact hadj_next.ne hj_eq
        · rcases Nat.eq_or_lt_of_le (by omega : j ≤ p.length - 1) with hj_prev | hj_lt_prev
          · have hj_eq' : j = p.length - 1 := by omega
            rw [hj_eq', ← hp.prev_eq] at hj_eq; exact hnext_ne_prev hj_eq.symm
          · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · rw [Walk.getVert_zero] at hj_eq
              have hadj1 : H.Adj u₀ (p.getVert 1) := by simpa using p.adj_getVert_succ hp1
              have hadj2 : H.Adj u₀ curr := hj_eq ▸ hadj_next.symm
              have hne_1c : p.getVert 1 ≠ curr := fun h ↦ by
                have hc' : curr = p.getVert p.length := (Walk.getVert_length p).symm
                have := hp.isPath.getVert_injOn (by omega : 1 ≤ p.length)
                  (le_refl p.length) (h.trans hc')
                omega
              obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hp.deg_start
              exact hne_1c ((huniq _ hadj1).trans (huniq _ hadj2).symm)
            · have hdj2 : H.degree (p.getVert j) = 2 := hp.deg_internal j hj_pos hj_lt
              have hadj_a : H.Adj (p.getVert j) (p.getVert (j - 1)) := by
                have h := p.adj_getVert_succ (by omega : j - 1 < p.length)
                have hsub : j - 1 + 1 = j := by omega
                rw [hsub] at h; exact h.symm
              have hadj_b : H.Adj (p.getVert j) (p.getVert (j + 1)) :=
                p.adj_getVert_succ hj_lt
              have hne_ab : p.getVert (j - 1) ≠ p.getVert (j + 1) := fun h ↦ by
                have := hp.isPath.getVert_injOn (by omega : j - 1 ≤ p.length)
                  (by omega : j + 1 ≤ p.length) h; omega
              have hpair : H.neighborFinset (p.getVert j) =
                  {p.getVert (j - 1), p.getVert (j + 1)} :=
                (Finset.eq_of_subset_of_card_le
                  (Finset.insert_subset_iff.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj_a,
                    Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hadj_b)⟩)
                  (by rw [card_neighborFinset_eq_degree, hdj2, Finset.card_pair hne_ab])).symm
              have hmem_c : curr ∈ H.neighborFinset (p.getVert j) :=
                (mem_neighborFinset _ _ _).mpr (hj_eq ▸ hadj_next.symm)
              rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem_c
              have hc' : curr = p.getVert p.length := (Walk.getVert_length p).symm
              rcases hmem_c with h | h
              · have := hp.isPath.getVert_injOn (le_refl p.length)
                  (by omega : j - 1 ≤ p.length) (hc'.symm.trans h); omega
              · have := hp.isPath.getVert_injOn (le_refl p.length)
                  (by omega : j + 1 ≤ p.length) (hc'.symm.trans h); omega
      let p' : H.Walk u₀ next := p.concat hadj_next
      have hp'_len : p'.length = p.length + 1 := Walk.length_concat p hadj_next
      have hp'_get : ∀ i ≤ p.length, p'.getVert i = p.getVert i := fun i hi ↦ by
        simp only [p', Walk.concat_eq_append, Walk.getVert_append]
        split_ifs with h
        · rfl
        · obtain rfl : i = p.length := by omega
          simp [Walk.getVert_zero, Walk.getVert_length]
      have hp'_pref : TrailPrefix G u₀ curr next p' :=
        { isPath := hp.isPath.concat hnot_mem hadj_next
          one_le_length := by omega
          deg_start := hp.deg_start
          deg_internal := fun i hi0 hip' ↦ by
            rw [hp'_len] at hip'
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hip') with hlt | heq
            · rw [hp'_get i hlt.le]; exact hp.deg_internal i hi0 hlt
            · rw [heq, hp'_get p.length le_rfl, Walk.getVert_length]; exact hdeg2
          prev_eq := by
            rw [hp'_len]
            exact (Walk.getVert_length p).symm.trans (hp'_get p.length le_rfl).symm }
      have hfuel' : Fintype.card ↥G.lineGraph.edgeSet < p'.length + fuel' := by
        rw [hp'_len]; omega
      have hih := trailingWalkAux_spec fuel' hp'_pref hfuel'
      rwa [← hp'_len]
    · refine ⟨fun l h ↦ by simp at h, fun _ ⟨v, q, hq⟩ ↦ ?_⟩
      obtain ⟨hle, heq⟩ := trailPrefix_agree hp hq
      have hcurr_eq : q.getVert p.length = curr := by
        rw [heq p.length (le_refl p.length), Walk.getVert_length]
      rcases Nat.eq_or_lt_of_le hle with hlen_eq | hlen_lt
      · have hv_eq : curr = v := by rw [← hcurr_eq, hlen_eq, Walk.getVert_length]
        have h4q := hv_eq ▸ hq.2.2.2.2.1
        have heq_ev := hv_eq ▸ hq.2.2.2.2.2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] at h4
        rw [← hdeg_eq] at h4q heq_ev
        exact absurd (Nat.even_iff.mp heq_ev) (h4 h4q)
      · have hd2 : H.degree curr = 2 := by
          rw [← hcurr_eq]; exact hq.2.2.2.1 p.length hp1 hlen_lt
        simp only [beq_iff_eq] at h2
        rw [hdeg_eq] at h2
        exact h2 hd2

private lemma trailingWalkAlg_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u₀ : ↥G.lineGraph.edgeSet) :
    (∀ l, (trailingWalkAlg G (Fintype.card V * G.edgeFinset.card) u₀).1 = some l →
      HasTrailingPathAt G.lineGraph.lineGraph u₀ ∧
        trailingPathLength G.lineGraph.lineGraph u₀ = l) ∧
    ((trailingWalkAlg G (Fintype.card V * G.edgeFinset.card) u₀).1 = none →
      ¬ HasTrailingPathAt G.lineGraph.lineGraph u₀) := by
  let H := G.lineGraph.lineGraph
  unfold trailingWalkAlg; dsimp only
  have hdeg_eq : deg2Alg G u₀ = H.degree u₀ := deg2Alg_eq G u₀
  split_ifs with h1
  · simp only [beq_iff_eq] at h1
    have hdeg1 : H.degree u₀ = 1 := hdeg_eq ▸ h1
    have hcard1 : (l2Nbrs G u₀).card = 1 := by
      rw [l2Nbrs_eq_neighborFinset, card_neighborFinset_eq_degree, hdeg1]
    obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hcard1
    have hopt : singletonOption (l2Nbrs G u₀) = some u₁ := singletonOption_eq_some_iff.mpr hu₁_eq
    rw [hopt]; dsimp only
    have hadj01 : H.Adj u₀ u₁ := (mem_l2Nbrs_iff G).mp (by rw [hu₁_eq]; simp)
    let p₀ : H.Walk u₀ u₁ := Walk.cons hadj01 Walk.nil
    have hp₀_pref : TrailPrefix G u₀ u₀ u₁ p₀ :=
      { isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj01.ne])
        one_le_length := le_rfl
        deg_start := hdeg1
        deg_internal := fun i _ hi1 ↦ by change i < 1 at hi1; omega
        prev_eq := rfl }
    have hcard2 : Fintype.card ↥G.lineGraph.edgeSet ≤ Fintype.card V * G.edgeFinset.card :=
      card_iterVerts_two_le G
    exact trailingWalkAux_spec (Fintype.card V * G.edgeFinset.card) hp₀_pref (by
      change Fintype.card ↥G.lineGraph.edgeSet < 1 + Fintype.card V * G.edgeFinset.card; omega)
  · refine ⟨fun l h ↦ by simp at h, fun _ ⟨_, _, hq⟩ ↦ ?_⟩
    simp only [beq_iff_eq] at h1; rw [hdeg_eq] at h1; exact h1 hq.2.2.1

/-! ### 5. Exact `LGEPI` Algorithm, Literal Algorithm, and Main Theorems -/

private def s3Set (c0 c1 c2 c3 : ℕ) : Finset ℕ :=
  let s0 : Finset ℕ := if c0 == 2 then {0} else ∅
  let s1 : Finset ℕ := if c1 == 2 then insert 1 s0 else s0
  let s2 : Finset ℕ := if c2 == 2 then insert 2 s1 else s1
  if c3 == 2 then insert 3 s2 else s2

private def lgepiNonPathRun [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset ℕ × ℕ :=
  let eg0 := isEg0Check G
  if eg0.1 then
    ({1, 3}, eg0.2)
  else
    let r0 := ov0CountWithCost G
    let r1 := ov1CountWithCost G
    let r2 := ov2VertsWithCost G
    let r3 := ov3CountWithCost G
    let ov2 := r2.1
    let c2 := ov2.card
    let baseCost := eg0.2 + r0.2 + r1.2 + r2.2 + r3.2
    let s3 := s3Set r0.1 r1.1 c2 r3.1
    if c2 != 2 then
      (s3, baseCost)
    else if r3.1 != 2 then
      (s3, baseCost)
    else
      let fuel := Fintype.card V * G.edgeFinset.card
      let bothOk := (ov2.filter fun u₀ ↦ (trailingWalkAlg G fuel u₀).1.isSome).card == 2
      let walkCost := ov2.sum fun u₀ ↦ (trailingWalkAlg G fuel u₀).2 + 1
      if hne : ov2.Nonempty then
        if bothOk then
          let l := ov2.inf' hne fun u₀ ↦ (trailingWalkAlg G fuel u₀).1.getD 0
          (s3 ∪ ((Finset.range (l + 3)).filter fun k ↦ 4 ≤ k), baseCost + walkCost)
        else (s3, baseCost + walkCost)
      else (s3, baseCost + walkCost)

/-- Runs the repaired `LGEPI` algorithm on a finite graph `G`, returning `(outputSet, stepCount)`
where `outputSet` equals `{k | HasEulerPath (iterLineGraph G k)}` for connected `G` and
`stepCount` tracks elementary graph, neighborhood, degree, and walk operations. -/
def lgepiAlgRun [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset ℕ × ℕ :=
  let n := Fintype.card V
  let pathCost := 2 * n * n + 1
  if isPathBool G then
    (Finset.range (n - 1), pathCost)
  else
    let r := lgepiNonPathRun G
    (r.1, pathCost + r.2)

/-- The set of indices `k` computed by `lgepiAlgRun G`. -/
def lgepiAlg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset ℕ :=
  (lgepiAlgRun G).1

/-- The operation step count recorded by `lgepiAlgRun G`. -/
def lgepiSteps [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (lgepiAlgRun G).2

/-- Literal transcription of Algorithm 1 (`alg:LGEPI`, `Euler_trail.tex:330-358`), omitting the
initial path-graph branch. -/
def lgepiLiteralOutput [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset ℕ :=
  (lgepiNonPathRun G).1

private lemma mem_if_insert_iff (b : Bool) (a x : ℕ) (s : Finset ℕ) :
    x ∈ (if b then insert a s else s) ↔ (x = a ∧ b = true) ∨ x ∈ s := by
  by_cases hb : b = true
  · simp [hb, Finset.mem_insert]
  · simp [Bool.eq_false_iff.mpr hb]

private lemma mem_s3Set_iff (c0 c1 c2 c3 x : ℕ) :
    x ∈ s3Set c0 c1 c2 c3 ↔
      (x = 3 ∧ c3 = 2) ∨ (x = 2 ∧ c2 = 2) ∨ (x = 1 ∧ c1 = 2) ∨ (x = 0 ∧ c0 = 2) := by
  dsimp only [s3Set]
  rw [mem_if_insert_iff, mem_if_insert_iff, mem_if_insert_iff]
  have h0 : x ∈ (if c0 == 2 then ({0} : Finset ℕ) else ∅) ↔ x = 0 ∧ c0 = 2 := by
    by_cases hc : c0 = 2 <;> simp [hc]
  rw [h0]; simp only [beq_iff_eq]

private lemma mem_s3Set_0123 (c0 c1 c2 c3 : ℕ) :
    (0 ∈ s3Set c0 c1 c2 c3 ↔ c0 = 2) ∧ (1 ∈ s3Set c0 c1 c2 c3 ↔ c1 = 2) ∧
      (2 ∈ s3Set c0 c1 c2 c3 ↔ c2 = 2) ∧ (3 ∈ s3Set c0 c1 c2 c3 ↔ c3 = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mem_s3Set_iff]

/-- **Erratum counterexample for `alg:LGEPI`** (`P_6`): `L^4(P_6) ≃ P_2` has an Euler path, yet
the literal Algorithm 1 output omits `4`. -/
theorem counterexample_alg_lgepi_pathGraph_six :
    HasEulerPath (iterLineGraph (SimpleGraph.pathGraph 6) 4) ∧
      4 ∉ lgepiLiteralOutput (SimpleGraph.pathGraph 6) := by
  refine ⟨(hasEulerPath_iterLineGraph_pathGraph_iff 6 4).mpr (by omega), ?_⟩
  unfold lgepiLiteralOutput lgepiNonPathRun; dsimp only
  have hneg0 : (isEg0Check (SimpleGraph.pathGraph 6)).1 = false := by
    rw [Bool.eq_false_iff, ne_eq, isEg0Check_eq_true_iff]
    rintro ⟨φ⟩
    have hdeg := φ.symm.degree_eq 0
    have hle2 : (SimpleGraph.pathGraph 6).degree (φ.symm 0) ≤ 2 :=
      (isPathGraph_iff_isTree_and_degree_le_two.mp
        (⟨6, by omega, ⟨Iso.refl⟩⟩ : IsPathGraph (SimpleGraph.pathGraph 6))).2 _
    have h3 : eg0Graph.degree 0 = 3 := by decide
    omega
  simp only [hneg0, Bool.false_eq_true, ↓reduceIte]
  have h2_iso : iterLineGraph (SimpleGraph.pathGraph 6) 2 ≃g SimpleGraph.pathGraph 4 :=
    (iterLineGraph_pathGraph_iso_of_le 2 6 (by omega)).some
  have hov2_card : (ov2VertsWithCost (SimpleGraph.pathGraph 6)).1.card = 2 := by
    rw [ov2VertsWithCost_eq]
    have he := (iso_hasEulerPath_iff h2_iso).mpr (hasEulerPath_pathGraph_iff.mpr (by omega))
    exact (hasEulerPath_iff_card_oddVertices_eq_two.mp he).2
  have hov3_card : (ov3CountWithCost (SimpleGraph.pathGraph 6)).1 = 2 := by
    rw [ov3CountWithCost_eq]
    have h3_iso : iterLineGraph (SimpleGraph.pathGraph 6) 3 ≃g SimpleGraph.pathGraph 3 :=
      (iterLineGraph_pathGraph_iso_of_le 3 6 (by omega)).some
    have he := (iso_hasEulerPath_iff h3_iso).mpr (hasEulerPath_pathGraph_iff.mpr (by omega))
    exact (hasEulerPath_iff_card_oddVertices_eq_two.mp he).2
  have hc2_false : ((ov2VertsWithCost (SimpleGraph.pathGraph 6)).1.card != 2) = false := by
    simp [hov2_card]
  have hc3_false : ((ov3CountWithCost (SimpleGraph.pathGraph 6)).1 != 2) = false := by
    simp [hov3_card]
  simp only [hc2_false, hc3_false, Bool.false_eq_true, ↓reduceIte]
  have hnone : ∀ u₀, (trailingWalkAlg (SimpleGraph.pathGraph 6)
      (Fintype.card (Fin 6) * (SimpleGraph.pathGraph 6).edgeFinset.card) u₀).1 = none := by
    intro u₀
    by_contra hne
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨⟨v, q, hq⟩, _⟩ := (trailingWalkAlg_spec u₀).1 l hl
    have hpath2 : IsPathGraph (SimpleGraph.pathGraph 6).lineGraph.lineGraph :=
      ⟨4, by omega, ⟨h2_iso⟩⟩
    have hdeg_le2 : (SimpleGraph.pathGraph 6).lineGraph.lineGraph.degree v ≤ 2 :=
      (isPathGraph_iff_isTree_and_degree_le_two.mp hpath2).2 v
    have h4 := hq.2.2.2.2.1; omega
  have hfilt : ((ov2VertsWithCost (SimpleGraph.pathGraph 6)).1.filter fun u₀ ↦
      (trailingWalkAlg (SimpleGraph.pathGraph 6)
        (Fintype.card (Fin 6) * (SimpleGraph.pathGraph 6).edgeFinset.card) u₀).1.isSome) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u₀ hm
    rw [Finset.mem_filter, hnone u₀] at hm
    simp at hm
  have hne_ov2 : (ov2VertsWithCost (SimpleGraph.pathGraph 6)).1.Nonempty :=
    Finset.card_pos.mp (by omega)
  have h02 : ((0 : ℕ) == 2) = false := rfl
  simp only [hne_ov2, ↓reduceDIte, hfilt, Finset.card_empty, h02, Bool.false_eq_true, ↓reduceIte]
  rw [mem_s3Set_iff]; omega

private lemma trailing_branch_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hnpath : ¬ IsPathGraph G)
    (hc2 : (oddVertices (iterLineGraph G 2)).card = 2)
    (hc3 : (oddVertices (iterLineGraph G 3)).card = 2) :
    let ov2 := (ov2VertsWithCost G).1
    let fuel := Fintype.card V * G.edgeFinset.card
    let bothOk := (ov2.filter fun u₀ ↦ (trailingWalkAlg G fuel u₀).1.isSome).card == 2
    ((bothOk = true →
        ∀ k, 4 ≤ k →
          (k ∈ (Finset.range ((ov2.inf' (Finset.card_pos.mp (by
              change 0 < (ov2VertsWithCost G).1.card
              rw [ov2VertsWithCost_eq]; exact hc2 ▸ by omega))
              fun u₀ ↦ (trailingWalkAlg G fuel u₀).1.getD 0) + 3)).filter
              (fun j ↦ 4 ≤ j) ↔
            HasEulerPath (iterLineGraph G k))) ∧
      (bothOk = false → ∀ k, 4 ≤ k → ¬ HasEulerPath (iterLineGraph G k))) := by
  intro ov2 fuel bothOk
  have hov2_eq : ov2 = oddVertices G.lineGraph.lineGraph := ov2VertsWithCost_eq G
  have hc2' : (oddVertices G.lineGraph.lineGraph).card = 2 := hc2
  have hne2 : Nonempty (iterVerts G 2) := by
    obtain ⟨x, _⟩ := Finset.card_pos.mp (by omega : 0 < (oddVertices (iterLineGraph G 2)).card)
    exact ⟨x⟩
  have hne1 : Nonempty (iterVerts G 1) := nonempty_iterVerts_of_le G (by omega : 1 ≤ 2) hne2
  have hconn1 : (iterLineGraph G 1).Connected := connected_iterLineGraph hconn 1
  have hnpath1 : ¬ IsPathGraph (iterLineGraph G 1) := fun hp1 ↦
    hnpath (isPathGraph_of_isPathGraph_lineGraph hconn hp1)
  have hnpath2 : ¬ IsPathGraph G.lineGraph.lineGraph := by
    change ¬ IsPathGraph (iterLineGraph G 2)
    exact fun hp2 ↦ hnpath1 (isPathGraph_of_isPathGraph_lineGraph hconn1 hp2)
  have hE2 : HasEulerPath G.lineGraph.lineGraph := by
    change HasEulerPath (iterLineGraph G 2)
    exact (hasEulerPath_iterLineGraph_iff_card hconn 2).mpr hc2
  have hE3 : HasEulerPath G.lineGraph.lineGraph.lineGraph := by
    change HasEulerPath (iterLineGraph G 3)
    exact (hasEulerPath_iterLineGraph_iff_card hconn 3).mpr hc3
  have htrail_all : ∀ u₀ ∈ ov2,
      ((trailingWalkAlg G fuel u₀).1.isSome = true ↔
        u₀ ∈ trailingPathStarts G.lineGraph.lineGraph) ∧
      (∀ l, (trailingWalkAlg G fuel u₀).1 = some l →
        trailingPathLength G.lineGraph.lineGraph u₀ = l) := fun u₀ _ ↦ by
    refine ⟨⟨fun hs ↦ ?_, fun ht ↦ ?_⟩, fun l hl ↦ ((trailingWalkAlg_spec u₀).1 l hl).2⟩
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hs
      exact mem_trailingPathStarts_iff.mpr ((trailingWalkAlg_spec u₀).1 l hl).1
    · by_contra hns
      have hnone : (trailingWalkAlg G fuel u₀).1 = none := by
        cases hopt : (trailingWalkAlg G fuel u₀).1 with
        | none => rfl
        | some l => simp [hopt] at hns
      exact (trailingWalkAlg_spec u₀).2 hnone (mem_trailingPathStarts_iff.mp ht)
  have hsub_ov : trailingPathStarts G.lineGraph.lineGraph ⊆ ov2 := fun u₀ hu₀ ↦ by
    rw [hov2_eq, mem_oddVertices_iff]
    obtain ⟨_, _, hp⟩ := mem_trailingPathStarts_iff.mp hu₀
    rw [hp.2.2.1]; decide
  have hboth_iff : bothOk = true ↔ (trailingPathStarts G.lineGraph.lineGraph).card = 2 := by
    simp only [bothOk, beq_iff_eq]
    have hfilt_eq : ov2.filter (fun u₀ ↦ (trailingWalkAlg G fuel u₀).1.isSome) =
        trailingPathStarts G.lineGraph.lineGraph := by
      ext u₀; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hm, hs⟩ ↦ (htrail_all u₀ hm).1.mp hs,
        fun ht ↦ ⟨hsub_ov ht, (htrail_all u₀ (hsub_ov ht)).1.mpr ht⟩⟩
    rw [hfilt_eq]
  have hthm := theorem_trail_path G.lineGraph.lineGraph hE2 hnpath2
  refine ⟨fun hok k hk4 ↦ ?_, fun hnok k hk4 ↦ ?_⟩
  · have hts_card : (trailingPathStarts G.lineGraph.lineGraph).card = 2 := hboth_iff.mp hok
    have hts_eq : ov2 = trailingPathStarts G.lineGraph.lineGraph :=
      (Finset.eq_of_subset_of_card_le hsub_ov (by rw [hov2_eq, hc2', hts_card])).symm
    have hinf_eq : ov2.inf' (Finset.card_pos.mp (by rw [hov2_eq, hc2']; omega))
          (fun u₀ ↦ (trailingWalkAlg G fuel u₀).1.getD 0) =
        (trailingPathStarts G.lineGraph.lineGraph).inf'
          (Finset.card_pos.mp (by omega)) (trailingPathLength G.lineGraph.lineGraph) := by
      have hcongr : ∀ u₀ ∈ ov2,
          (trailingWalkAlg G fuel u₀).1.getD 0 = trailingPathLength G.lineGraph.lineGraph u₀ := by
        intro u₀ hu₀
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
          ((htrail_all u₀ hu₀).1.mpr (hts_eq ▸ hu₀))
        rw [hl, Option.getD_some, (htrail_all u₀ hu₀).2 l hl]
      exact le_antisymm
        (Finset.le_inf' _ _ fun u₀ hu₀ ↦ by
          rw [← hcongr u₀ (hts_eq.symm ▸ hu₀)]; exact Finset.inf'_le _ (hts_eq.symm ▸ hu₀))
        (Finset.le_inf' _ _ fun u₀ hu₀ ↦ by
          rw [hcongr u₀ hu₀]; exact Finset.inf'_le _ (hts_eq ▸ hu₀))
    rw [hinf_eq]
    obtain ⟨_, hiff⟩ := hthm.2.1 hts_card
    obtain ⟨r, _⟩ := Nat.exists_eq_add_of_le' hk4
    have hadd : k = 2 + (r + 2) := by omega
    rw [hadd, iso_hasEulerPath_iff (iterLineGraphAddIso G 2 (r + 2))]
    change _ ↔ HasEulerPath (iterLineGraph G.lineGraph.lineGraph (r + 2))
    rw [hiff (r + 2)]; simp only [Finset.mem_filter, Finset.mem_range]; omega
  · have hnts : (trailingPathStarts G.lineGraph.lineGraph).card ≠ 2 :=
      fun hc ↦ Bool.false_ne_true (hnok.symm.trans (hboth_iff.mpr hc))
    rcases hthm.1.mp hE3 with hts | hdeg13
    · exact (hnts hts).elim
    · obtain ⟨r, _⟩ := Nat.exists_eq_add_of_le' hk4
      have hadd : k = 2 + (r + 2) := by omega
      rw [hadd, iso_hasEulerPath_iff (iterLineGraphAddIso G 2 (r + 2))]
      exact (hthm.2.2 hdeg13).2 (r + 2) (by omega)

/-- **Exactness of `lgepiAlg`** (`thm:alg-LGEPD`): for every finite connected graph `G`,
`k ∈ lgepiAlg G` if and only if `L^k(G)` has an Euler path. -/
theorem theorem_alg_lgepi_correct [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ∀ k : ℕ, k ∈ lgepiAlg G ↔ HasEulerPath (iterLineGraph G k) := by
  intro k
  unfold lgepiAlg lgepiAlgRun lgepiNonPathRun; dsimp only
  by_cases hpath : isPathBool G = true
  · simp only [hpath, ↓reduceIte]
    obtain ⟨n, _, ⟨φ⟩⟩ := (isPathBool_eq_true_iff hconn).mp hpath
    have hcard : Fintype.card V = n := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin n)
    rw [hcard, Finset.mem_range, iso_hasEulerPath_iff (isoIterLineGraph φ k),
      hasEulerPath_iterLineGraph_pathGraph_iff]; omega
  · have hbpath : isPathBool G = false := Bool.eq_false_iff.mpr hpath
    have hnpath : ¬ IsPathGraph G := mt (isPathBool_eq_true_iff hconn).mpr hpath
    simp only [hbpath, Bool.false_eq_true, ↓reduceIte]
    by_cases heg0 : (isEg0Check G).1 = true
    · simp only [heg0, ↓reduceIte]
      obtain ⟨φ⟩ := isEg0Check_eq_true_iff.mp heg0
      rw [iso_hasEulerPath_iff (isoIterLineGraph φ k), observation_eg0_eulerPath_iff]
      simp [Finset.mem_insert, Finset.mem_singleton]
    · have hbeg0 : (isEg0Check G).1 = false := Bool.eq_false_iff.mpr heg0
      have hneg0 : ¬ Nonempty (G ≃g eg0Graph) := mt isEg0Check_eq_true_iff.mpr heg0
      simp only [hbeg0, Bool.false_eq_true, ↓reduceIte]
      have hc0 : (ov0CountWithCost G).1 = (oddVertices (iterLineGraph G 0)).card :=
        ov0CountWithCost_eq G
      have hc1 : (ov1CountWithCost G).1 = (oddVertices (iterLineGraph G 1)).card :=
        ov1CountWithCost_eq G
      have hc2 : (ov2VertsWithCost G).1.card = (oddVertices (iterLineGraph G 2)).card := by
        rw [ov2VertsWithCost_eq]; rfl
      have hc3 : (ov3CountWithCost G).1 = (oddVertices (iterLineGraph G 3)).card :=
        ov3CountWithCost_eq G
      have hs3_mem := mem_s3Set_0123 (ov0CountWithCost G).1 (ov1CountWithCost G).1
        (ov2VertsWithCost G).1.card (ov3CountWithCost G).1
      have hs3_ge4 : ∀ j, 4 ≤ j → j ∉ s3Set (ov0CountWithCost G).1 (ov1CountWithCost G).1
          (ov2VertsWithCost G).1.card (ov3CountWithCost G).1 := fun j hj h ↦ by
        rw [mem_s3Set_iff] at h; omega
      have hs3_small : ∀ i ≤ 3,
          (i ∈ s3Set (ov0CountWithCost G).1 (ov1CountWithCost G).1
            (ov2VertsWithCost G).1.card (ov3CountWithCost G).1 ↔
            HasEulerPath (iterLineGraph G i)) := fun i hi ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · rw [hs3_mem.1, hc0, hasEulerPath_iterLineGraph_iff_card hconn 0]
        · rw [hs3_mem.2.1, hc1, hasEulerPath_iterLineGraph_iff_card hconn 1]
        · rw [hs3_mem.2.2.1, hc2, hasEulerPath_iterLineGraph_iff_card hconn 2]
        · rw [hs3_mem.2.2.2, hc3, hasEulerPath_iterLineGraph_iff_card hconn 3]
      by_cases hne2 : ((ov2VertsWithCost G).1.card != 2) = true
      · simp only [hne2, ↓reduceIte]
        have hn2 : ¬ HasEulerPath (iterLineGraph G 2) := by
          rw [hasEulerPath_iterLineGraph_iff_card hconn 2, ← hc2]; simpa using hne2
        rcases lt_or_ge k 4 with hk4 | hk4
        · exact hs3_small k (by omega)
        · exact ⟨fun h ↦ (hs3_ge4 k hk4 h).elim,
            fun h ↦ (not_hasEulerPath_iter_of_not_eg0 hconn hneg0 hn2 k (by omega) h).elim⟩
      · have hbne2 : ((ov2VertsWithCost G).1.card != 2) = false := Bool.eq_false_iff.mpr hne2
        have hc2_eq : (oddVertices (iterLineGraph G 2)).card = 2 := by
          rw [← hc2]; simpa using hbne2
        simp only [hbne2, Bool.false_eq_true, ↓reduceIte]
        by_cases hne3 : ((ov3CountWithCost G).1 != 2) = true
        · simp only [hne3, ↓reduceIte]
          have hn3 : ¬ HasEulerPath (iterLineGraph G 3) := by
            rw [hasEulerPath_iterLineGraph_iff_card hconn 3, ← hc3]; simpa using hne3
          rcases lt_or_ge k 4 with hk4 | hk4
          · exact hs3_small k (by omega)
          · exact ⟨fun h ↦ (hs3_ge4 k hk4 h).elim,
              fun h ↦ (not_hasEulerPath_iter_of_three_le hconn (le_refl 3) hn3 k
                (by omega : 3 ≤ k) h).elim⟩
        · have hbne3 : ((ov3CountWithCost G).1 != 2) = false := Bool.eq_false_iff.mpr hne3
          have hc3_eq : (oddVertices (iterLineGraph G 3)).card = 2 := by
            rw [← hc3]; simpa using hbne3
          have hne_ov2 : (ov2VertsWithCost G).1.Nonempty :=
            Finset.card_pos.mp (by rw [ov2VertsWithCost_eq]; exact hc2_eq ▸ by omega)
          simp only [hbne3, Bool.false_eq_true, ↓reduceIte, hne_ov2, ↓reduceDIte]
          have htr := trailing_branch_iff G hconn hnpath hc2_eq hc3_eq
          by_cases hok : ((ov2VertsWithCost G).1.filter fun u₀ ↦
              (trailingWalkAlg G (Fintype.card V * G.edgeFinset.card) u₀).1.isSome).card == 2
          · simp only [hok, ↓reduceIte]
            rcases lt_or_ge k 4 with hk4 | hk4
            · rw [Finset.mem_union, hs3_small k (by omega)]
              refine ⟨fun hor ↦ hor.elim id fun hmem ↦ ?_, fun h ↦ .inl h⟩
              simp only [Finset.mem_filter] at hmem; omega
            · rw [Finset.mem_union]
              exact ⟨fun hor ↦ hor.elim (fun h ↦ (hs3_ge4 k hk4 h).elim)
                fun hmem ↦ (htr.1 hok k hk4).mp hmem,
                fun h ↦ .inr ((htr.1 hok k hk4).mpr h)⟩
          · have hnok : (((ov2VertsWithCost G).1.filter fun u₀ ↦
                (trailingWalkAlg G (Fintype.card V * G.edgeFinset.card) u₀).1.isSome).card == 2) =
                false := Bool.eq_false_iff.mpr hok
            simp only [hnok, Bool.false_eq_true, ↓reduceIte]
            rcases lt_or_ge k 4 with hk4 | hk4
            · exact hs3_small k (by omega)
            · exact ⟨fun h ↦ (hs3_ge4 k hk4 h).elim, fun h ↦ (htr.2 hnok k hk4 h).elim⟩

/-- **Runtime `O(n^2 m)` step bound for `lgepiAlgRun`** (`thm:alg-LGEPD`): on any connected
graph `G` with `n` vertices and `m` edges, `lgepiSteps G ≤ 500 * (n^2 * m + 1)`. -/
theorem theorem_alg_lgepi_steps [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    lgepiSteps G ≤ 500 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hsq := connected_card_sq_le hconn
  have hpath_le : 2 * Fintype.card V * Fintype.card V + 1 ≤
      3 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := by nlinarith
  have heg0_le : (isEg0Check G).2 ≤
      260 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := by
    unfold isEg0Check
    split_ifs with hnm
    · simp only [Bool.and_eq_true, beq_iff_eq] at hnm; rw [hnm.1, hnm.2]; norm_num
    · omega
  have h0 : (ov0CountWithCost G).2 ≤ 2 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := by
    simp only [ov0CountWithCost]; nlinarith
  have h1s := ov1CountWithCost_steps G hconn
  have h2s := ov2VertsWithCost_steps G hconn
  have h3s := ov3CountWithCost_steps G hconn
  have hwalk_of : (ov2VertsWithCost G).1.card = 2 →
      ((ov2VertsWithCost G).1.sum fun u₀ ↦
        (trailingWalkAlg G (Fintype.card V * G.edgeFinset.card) u₀).2 + 1) ≤
        110 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := fun hc2 ↦ by
    have hterm : ∀ u₀ ∈ (ov2VertsWithCost G).1,
        (trailingWalkAlg G (Fintype.card V * G.edgeFinset.card) u₀).2 + 1 ≤
          55 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) := fun u₀ _ ↦ by
      have := trailingWalkAlg_steps_le G hconn u₀; omega
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, hc2, smul_eq_mul] at hsum; omega
  unfold lgepiSteps lgepiAlgRun lgepiNonPathRun; dsimp only
  split_ifs with hpath heg0 hc2 hc3 hne_ov2 hok
  all_goals try omega
  · have hwalk := hwalk_of (by simpa using hc2); omega
  · have hwalk := hwalk_of (by simpa using hc2); omega
  · have hc2_eq : (ov2VertsWithCost G).1.card = 2 := by simpa using hc2
    exact absurd (Finset.card_pos.mp (by omega)) hne_ov2

/-- **Complete algorithmic theorem for `LGEPI`** (`thm:alg-LGEPD`): on any finite connected graph
`G` with `n` vertices and `m` edges, the computable algorithm `lgepiAlgRun G` produces the exact set
`lgepiAlg G` of indices `k` for which `L^k(G)` has an Euler path in `lgepiSteps G ≤ 500(n^2 m + 1)`
elementary operations, with `|V(L^2(G))| ≤ nm` and `|E(L^2(G))| = |V(L^3(G))| ≤ 2 n^2 m`. -/
theorem theorem_alg_lgepi [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ k : ℕ, k ∈ lgepiAlg G ↔ HasEulerPath (iterLineGraph G k)) ∧
      lgepiSteps G ≤ 500 * (Fintype.card V ^ 2 * G.edgeFinset.card + 1) ∧
      Fintype.card (iterVerts G 2) ≤ Fintype.card V * G.edgeFinset.card ∧
      (iterLineGraph G 2).edgeFinset.card ≤ 2 * Fintype.card V ^ 2 * G.edgeFinset.card ∧
      Fintype.card (iterVerts G 3) ≤ 2 * Fintype.card V ^ 2 * G.edgeFinset.card :=
  ⟨theorem_alg_lgepi_correct G hconn, theorem_alg_lgepi_steps G hconn, card_iterVerts_two_le G,
    card_edgeFinset_iterLineGraph_two_le G⟩

/-- **Polynomial cutoff corollary** (`Euler_trail.tex:364-366`): for every finite connected graph
`G` with `n` vertices and `m` edges, there exists `k₀ ≤ nm + 4` such that `L^k(G)` has no Euler
path for all `k ≥ k₀`. -/
theorem corollary_eulerPath_eventually_false [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ k₀ ≤ Fintype.card V * G.edgeFinset.card + 4,
      ∀ k ≥ k₀, ¬ HasEulerPath (iterLineGraph G k) := by
  classical
  refine ⟨Fintype.card V * G.edgeFinset.card + 4, le_rfl, fun k hk hEk ↦ ?_⟩
  by_cases hpath : IsPathGraph G
  · obtain ⟨n, _, ⟨φ⟩⟩ := hpath
    have hcard : Fintype.card V = n := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin n)
    have hk_lt : k + 2 ≤ n := (hasEulerPath_iterLineGraph_pathGraph_iff n k).mp
      ((iso_hasEulerPath_iff (isoIterLineGraph φ k)).mp hEk)
    have hn_le : Fintype.card V ≤ Fintype.card V * G.edgeFinset.card + 1 := by
      have hle := connected_card_le_edgeFinset_add_one hconn
      by_cases hm : G.edgeFinset.card = 0
      · rw [hm] at hle; omega
      · have := Nat.pos_of_ne_zero hm; nlinarith
    omega
  · by_cases heg0 : Nonempty (G ≃g eg0Graph)
    · obtain ⟨φ⟩ := heg0
      have hcard : Fintype.card V = 6 := by
        simpa using (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 6)
      have hedges : G.edgeFinset.card = 5 := (iso_card_edgeFinset_eq φ).trans (by decide)
      have hor := (observation_eg0_eulerPath_iff k).mp
        ((iso_hasEulerPath_iff (isoIterLineGraph φ k)).mp hEk)
      rw [hcard, hedges] at hk; omega
    · have h2 : HasEulerPath (iterLineGraph G 2) := by
        by_contra hn2; exact not_hasEulerPath_iter_of_not_eg0 hconn heg0 hn2 k (by omega) hEk
      have h3 : HasEulerPath (iterLineGraph G 3) := by
        by_contra hn3
        exact not_hasEulerPath_iter_of_three_le hconn (le_refl 3) hn3 k (by omega) hEk
      have hne2 : Nonempty (iterVerts G 2) := h2.1.nonempty
      have hne1 : Nonempty (iterVerts G 1) := nonempty_iterVerts_of_le G (by omega : 1 ≤ 2) hne2
      have hconn1 : (iterLineGraph G 1).Connected := connected_iterLineGraph hconn 1
      have hnpath1 : ¬ IsPathGraph (iterLineGraph G 1) := fun hp1 ↦
        hpath (isPathGraph_of_isPathGraph_lineGraph hconn hp1)
      have hnpath2 : ¬ IsPathGraph (iterLineGraph G 2) := fun hp2 ↦
        hnpath1 (isPathGraph_of_isPathGraph_lineGraph hconn1 hp2)
      have hthm := theorem_trail_path (iterLineGraph G 2) h2 hnpath2
      have hor := hthm.1.mp (by change HasEulerPath (iterLineGraph G 3); exact h3)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
      have hadd : 2 + r = r + 2 := by omega
      have hEr : HasEulerPath (iterLineGraph (iterLineGraph G 2) r) :=
        (iso_hasEulerPath_iff (iterLineGraphAddIso G 2 r)).mp (hadd ▸ hEk)
      rcases hor with hts | hdeg13
      · obtain ⟨_, hiff⟩ := hthm.2.1 hts
        have hr_le := (hiff r).mp hEr
        obtain ⟨z, hz_mem, hz_eq⟩ := Finset.exists_mem_eq_inf'
          (Finset.card_pos.mp (by omega : 0 < (trailingPathStarts (iterLineGraph G 2)).card))
          (trailingPathLength (iterLineGraph G 2))
        obtain ⟨_, q, hq⟩ := mem_trailingPathStarts_iff.mp hz_mem
        have hlen_le : q.length ≤ Fintype.card (iterVerts G 2) := by
          have := hq.1.support_nodup.length_le_card
          rw [Walk.length_support] at this; omega
        have hq_len := hz_eq.trans (trailingPathLength_of_isTrailingPath hq)
        have hcard2 := card_iterVerts_two_le G
        omega
      · exact (hthm.2.2 hdeg13).2 r (by omega) hEr

end LGEPI

end Papers.arxiv_2602_09585
