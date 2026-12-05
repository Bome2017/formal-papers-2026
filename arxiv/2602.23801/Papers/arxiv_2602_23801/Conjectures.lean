module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2602_23801.ColoringDefs
public import Papers.arxiv_2602_23801.ForestDefs

import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Open Conjectures and Definition Benchmarks

Open conjectures stated in Sections 1 and 5 of `arXiv:2602.23801v1` (*Colour diversity in
spanning structures under Dirac-type conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang,
and Zhifei Yan), together with their universe-polymorphic `Fintype` equivalences and positive and
negative benchmark witnesses for linear forests and balanced bipartite graphs.

## Main declarations

- **Open conjectures**: `Papers.arxiv_2602_23801.PengYanConjecture`,
  `Papers.arxiv_2602_23801.ManyColorfulHamiltonCyclesConjecture`,
  `Papers.arxiv_2602_23801.ColorfulBoundedDegreeTreeConjecture`, and their universe-polymorphic
  `*_iff_forall_fintype` equivalences.
- **Benchmark checks**: positive and negative witnesses on `pathGraph 4`, `cycleGraph 4`,
  `completeBipartiteGraph (Fin 1) (Fin 3)`, `completeBipartiteGraph (Fin 3) (Fin 3)`, and
  `completeBipartiteGraph (Fin 2) (Fin 4)`.

## Source correspondence

- Section 1: `PengYanConjecture`, `pengYanConjecture_iff_forall_fintype`.
- Section 5 (`\label{sec:conclusion}`, open problems):
  `ManyColorfulHamiltonCyclesConjecture`, `manyColorfulHamiltonCyclesConjecture_iff_forall_fintype`,
  `ColorfulBoundedDegreeTreeConjecture`, `colorfulBoundedDegreeTreeConjecture_iff_forall_fintype`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Open Conjectures -/

section OpenConjectures

private lemma walk_map_isHamiltonianCycle {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {u : V₁} {p : G₁.Walk u u}
    (hp : p.IsHamiltonianCycle) : (p.map e.toHom).IsHamiltonianCycle := by
  have hc : (p.map e.toHom).IsCycle := hp.isCycle.map e.injective
  refine ⟨hc, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons hadj q =>
    simpa [Walk.map_cons, Walk.tail_cons, Walk.support_map,
      List.count_map_of_injective q.support e e.injective x] using hp.isHamiltonian_tail x

private lemma walk_map_disjoint_edgeSet {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) {u₁ u₂ : V₁} {p₁ : G₁.Walk u₁ u₁} {p₂ : G₁.Walk u₂ u₂}
    (hDisj : Disjoint p₁.edgeSet p₂.edgeSet) :
    Disjoint (p₁.map φ.toHom).edgeSet (p₂.map φ.toHom).edgeSet := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  rw [Walk.mem_edgeSet, Walk.edges_map, List.mem_map] at he₁ he₂
  obtain ⟨e₁, he₁', rfl⟩ := he₁; obtain ⟨e₂, he₂', heEq⟩ := he₂
  exact Set.disjoint_left.mp hDisj he₁' ((Sym2.map.injective φ.injective heEq) ▸ he₂')

private lemma walkColorCount_map_congr {V₁ V₂ α β : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {u : V₁} (p : G₁.Walk u u)
    {χ₁ : G₁.EdgeLabeling α} {χ₂ : G₂.EdgeLabeling β}
    (hBij : ∀ a b : G₁.edgeSet,
      χ₁ a = χ₁ b ↔ χ₂ (e.toHom.mapEdgeSet a) = χ₂ (e.toHom.mapEdgeSet b)) :
    walkColorCount (p.map e.toHom) χ₂ = walkColorCount p χ₁ := by
  classical
  have h1 : ∀ c ∈ walkColorSet p χ₁, ∃ a ∈ p.edgeList, χ₁ a = c := fun c hc ↦
    mem_walkColorSet_iff.mp hc
  have h2 : ∀ d ∈ walkColorSet (p.map e.toHom) χ₂,
      ∃ a ∈ p.edgeList, χ₂ (e.toHom.mapEdgeSet a) = d := by
    intro d hd
    obtain ⟨b, hb, hdb⟩ := mem_walkColorSet_iff.mp hd
    rw [Walk.edgeList_map, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, ha, hdb⟩
  let toFun : walkColorSet p χ₁ → walkColorSet (p.map e.toHom) χ₂ := fun c ↦
    ⟨χ₂ (e.toHom.mapEdgeSet (h1 c.1 c.2).choose), mem_walkColorSet_iff.mpr
      ⟨e.toHom.mapEdgeSet (h1 c.1 c.2).choose,
        by rw [Walk.edgeList_map]; exact List.mem_map_of_mem (h1 c.1 c.2).choose_spec.1, rfl⟩⟩
  let invFun : walkColorSet (p.map e.toHom) χ₂ → walkColorSet p χ₁ := fun d ↦
    ⟨χ₁ (h2 d.1 d.2).choose, mem_walkColorSet_iff.mpr
      ⟨(h2 d.1 d.2).choose, (h2 d.1 d.2).choose_spec.1, rfl⟩⟩
  rw [walkColorCount_def, walkColorCount_def]
  refine (Set.ncard_congr' ⟨toFun, invFun, ?_, ?_⟩).symm
  · intro c
    apply Subtype.ext
    have hEq := (h2 (toFun c).1 (toFun c).2).choose_spec.2
    exact ((hBij _ _).mpr hEq).trans (h1 c.1 c.2).choose_spec.2
  · intro d
    apply Subtype.ext
    have hEq := (h1 (invFun d).1 (invFun d).2).choose_spec.2
    exact ((hBij _ _).mp hEq).trans (h2 d.1 d.2).choose_spec.2

private lemma mapEdgeSet_mem_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ →g G₂) {H : G₁.Subgraph} {a : G₁.edgeSet} (ha : (a : Sym2 V₁) ∈ H.edgeSet) :
    (f.mapEdgeSet a : Sym2 V₂) ∈ (H.map f).edgeSet := by
  rcases a with ⟨sa, hsa⟩; induction sa using Sym2.ind with | h x y =>
  change (H.map f).Adj (f x) (f y)
  rw [Subgraph.map_adj]; exact ⟨x, y, Subgraph.mem_edgeSet.mp ha, rfl, rfl⟩

private lemma subgraphColorCount_map_congr {V₁ V₂ α β : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (H : G₁.Subgraph)
    {χ₁ : G₁.EdgeLabeling α} {χ₂ : G₂.EdgeLabeling β}
    (hBij : ∀ a b : G₁.edgeSet,
      χ₁ a = χ₁ b ↔ χ₂ (e.toHom.mapEdgeSet a) = χ₂ (e.toHom.mapEdgeSet b)) :
    subgraphColorCount (H.map e.toHom) χ₂ = subgraphColorCount H χ₁ := by
  classical
  have h1 : ∀ c ∈ subgraphColorSet H χ₁,
      ∃ a : G₁.edgeSet, (a : Sym2 V₁) ∈ H.edgeSet ∧ χ₁ a = c := fun c hc ↦
    mem_subgraphColorSet_iff.mp hc
  have h2 : ∀ d ∈ subgraphColorSet (H.map e.toHom) χ₂,
      ∃ a : G₁.edgeSet, (a : Sym2 V₁) ∈ H.edgeSet ∧ χ₂ (e.toHom.mapEdgeSet a) = d := by
    intro d hd
    obtain ⟨b, hb, hdb⟩ := mem_subgraphColorSet_iff.mp hd
    rcases b with ⟨sb, hsb⟩; induction sb using Sym2.ind with | h x y =>
    rw [Subgraph.mem_edgeSet, Subgraph.map_adj] at hb
    obtain ⟨x', y', hxy', rfl, rfl⟩ := hb
    have hadj : G₁.Adj x' y' := H.adj_sub hxy'
    exact ⟨⟨s(x', y'), hadj⟩, hxy', hdb⟩
  let toFun : subgraphColorSet H χ₁ → subgraphColorSet (H.map e.toHom) χ₂ := fun c ↦
    let a := (h1 c.1 c.2).choose
    ⟨χ₂ (e.toHom.mapEdgeSet a), mem_subgraphColorSet_iff.mpr
      ⟨e.toHom.mapEdgeSet a, mapEdgeSet_mem_map e.toHom (h1 c.1 c.2).choose_spec.1, rfl⟩⟩
  let invFun : subgraphColorSet (H.map e.toHom) χ₂ → subgraphColorSet H χ₁ := fun d ↦
    let a := (h2 d.1 d.2).choose
    ⟨χ₁ a, mem_subgraphColorSet_iff.mpr ⟨a, (h2 d.1 d.2).choose_spec.1, rfl⟩⟩
  rw [subgraphColorCount_def, subgraphColorCount_def]
  refine (Set.ncard_congr' ⟨toFun, invFun, ?_, ?_⟩).symm
  · intro c
    apply Subtype.ext
    exact ((hBij _ _).mpr (h2 (toFun c).1 (toFun c).2).choose_spec.2).trans
      (h1 c.1 c.2).choose_spec.2
  · intro d
    apply Subtype.ext
    exact ((hBij _ _).mp (h1 (invFun d).1 (invFun d).2).choose_spec.2).trans
      (h2 d.1 d.2).choose_spec.2

private lemma exists_fin_coloring_iso {V₁ V₂ α : Type*} [Finite V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    (χ : G₂.EdgeLabeling α) (hχ : G₂.IsProperEdgeColoring χ) :
    ∃ (k : ℕ) (χ' : G₁.EdgeLabeling (Fin k)),
      G₁.IsProperEdgeColoring χ' ∧
      ∀ a b : G₁.edgeSet, χ' a = χ' b ↔ χ (φ.toHom.mapEdgeSet a) = χ (φ.toHom.mapEdgeSet b) := by
  classical
  have hFinE : Finite G₁.edgeSet := inferInstance
  let R := Set.range (fun a : G₁.edgeSet ↦ χ (φ.toHom.mapEdgeSet a))
  have hFinR : Finite R := Set.finite_range _
  let _ : Fintype R := Fintype.ofFinite R
  let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let χ' : G₁.EdgeLabeling (Fin (Fintype.card R)) :=
    fun a ↦ eR ⟨χ (φ.toHom.mapEdgeSet a), Set.mem_range_self a⟩
  have hEq : ∀ a b : G₁.edgeSet,
      χ' a = χ' b ↔ χ (φ.toHom.mapEdgeSet a) = χ (φ.toHom.mapEdgeSet b) := fun a b ↦ by
    simp only [χ', Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
  refine ⟨Fintype.card R, χ', ?_, hEq⟩
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v u₁ u₂ h₁ h₂ hc
  rw [hEq] at hc
  have hχ₁ := (isProperEdgeColoring_iff_forall_adj.mp hχ) (φ v) (φ u₁) (φ u₂)
    (φ.map_rel_iff.mpr h₁) (φ.map_rel_iff.mpr h₂) hc
  exact φ.injective hχ₁

/-- **Peng–Yan Conjecture** (Peng and Yan, `arXiv:2411.18743`, 2024; `conj:PY`): every proper
edge-coloring of an `n`-vertex graph with `δ(G) ≥ n / 2` contains a Hamilton cycle with at least
`n / 2 - o(n)` distinct colors. -/
def PengYanConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    n₀ ≤ n → (∀ v : Fin n, (n : ℝ) / 2 ≤ G.degree v) →
      ∀ (k : ℕ) (χ : G.EdgeLabeling (Fin k)), G.IsProperEdgeColoring χ →
        ∃ (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle ∧
          (1 / 2 - ε) * (n : ℝ) ≤ (walkColorCount p χ : ℝ)

lemma pengYanConjecture_def : PengYanConjecture =
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n₀ ≤ n → (∀ v : Fin n, (n : ℝ) / 2 ≤ G.degree v) →
        ∀ (k : ℕ) (χ : G.EdgeLabeling (Fin k)), G.IsProperEdgeColoring χ →
          ∃ (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle ∧
            (1 / 2 - ε) * (n : ℝ) ≤ (walkColorCount p χ : ℝ)) := (rfl)

/-- Universe-polymorphic equivalence of `PengYanConjecture` over arbitrary finite vertex and color
types. -/
theorem pengYanConjecture_iff_forall_fintype.{u, v} :
    PengYanConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
          (∀ v : V, (Fintype.card V : ℝ) / 2 ≤ G.degree v) →
          ∀ {α : Type v} (χ : G.EdgeLabeling α), G.IsProperEdgeColoring χ →
            ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧
              (1 / 2 - ε) * (Fintype.card V : ℝ) ≤ (walkColorCount p χ : ℝ) := by
  constructor
  · intro hPY ε hε
    obtain ⟨n₀, hn₀⟩ := hPY ε hε
    refine ⟨n₀, fun {V} _ _ G _ hn hdeg {α} χ hχ ↦ ?_⟩
    classical
    let n := Fintype.card V
    let eV : Fin n ≃ V := (Fintype.equivFin V).symm
    let G' : SimpleGraph (Fin n) := G.comap eV
    let φ : G' ≃g G := { toEquiv := eV, map_rel_iff' := Iff.rfl }
    have hdeg' : ∀ v : Fin n, (n : ℝ) / 2 ≤ G'.degree v := fun v ↦ by
      rw [← φ.degree_eq v]; exact hdeg (eV v)
    obtain ⟨k, χ', hχ', hBij⟩ := exists_fin_coloring_iso φ χ hχ
    obtain ⟨u₀, p', hp', hCol'⟩ := hn₀ n G' hn hdeg' k χ' hχ'
    refine ⟨φ u₀, p'.map φ.toHom, walk_map_isHamiltonianCycle φ hp', ?_⟩
    rwa [walkColorCount_map_congr φ p' hBij]
  · intro hGen ε hε
    obtain ⟨n₀, hn₀⟩ := hGen ε hε
    refine ⟨n₀, fun n G _ hn hdeg k χ hχ ↦ ?_⟩
    classical
    let V := ULift.{u} (Fin n)
    let α' := ULift.{v} (Fin k)
    let eV : V ≃ Fin n := Equiv.ulift
    let G' : SimpleGraph V := G.comap eV
    let φ : G' ≃g G := { toEquiv := eV, map_rel_iff' := Iff.rfl }
    have hCard : Fintype.card V = n := by simp [V]
    have hdeg' : ∀ v : V, (Fintype.card V : ℝ) / 2 ≤ G'.degree v := fun v ↦ by
      rw [hCard, ← φ.degree_eq v]; exact hdeg (eV v)
    let χ' : G'.EdgeLabeling α' := fun a ↦ ULift.up (χ (φ.toHom.mapEdgeSet a))
    have hχ' : G'.IsProperEdgeColoring χ' := by
      rw [isProperEdgeColoring_iff_forall_adj]
      intro w u₁ u₂ h₁ h₂ hc
      have hc' : χ ⟨s(φ w, φ u₁), φ.map_rel_iff.mpr h₁⟩ =
          χ ⟨s(φ w, φ u₂), φ.map_rel_iff.mpr h₂⟩ := congrArg ULift.down hc
      exact φ.injective ((isProperEdgeColoring_iff_forall_adj.mp hχ)
        (φ w) (φ u₁) (φ u₂) _ _ hc')
    obtain ⟨u₀, p', hp', hCol'⟩ := hn₀ G' (hCard.symm ▸ hn) hdeg' χ' hχ'
    have hBij : ∀ a b : G'.edgeSet,
        χ' a = χ' b ↔ χ (φ.toHom.mapEdgeSet a) = χ (φ.toHom.mapEdgeSet b) := fun _ _ ↦
      ULift.up_injective.eq_iff
    refine ⟨φ u₀, p'.map φ.toHom, walk_map_isHamiltonianCycle φ hp', ?_⟩
    rw [walkColorCount_map_congr φ p' hBij]
    simpa [hCard] using hCol'

/-- **Many Colourful Hamilton Cycles Conjecture** (Cheng, Huang, Liu, Wang, and Yan,
`arXiv:2602.23801v1`, Section 5): for `1 / 2 < c ≤ 1`, every proper edge-coloring of an `n`-vertex
graph with `δ(G) ≥ c n` contains at least `n / 8` pairwise edge-disjoint Hamilton cycles, each
using at least `c n - o(n)` distinct colors. -/
def ManyColorfulHamiltonCyclesConjecture : Prop :=
  ∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n₀ ≤ n → (∀ v : Fin n, c * (n : ℝ) ≤ G.degree v) →
      ∀ (k : ℕ) (χ : G.EdgeLabeling (Fin k)), G.IsProperEdgeColoring χ →
        ∃ (m : ℕ) (u : Fin m → Fin n) (C : ∀ i : Fin m, G.Walk (u i) (u i)),
          (n : ℝ) / 8 ≤ (m : ℝ) ∧ (∀ i : Fin m, (C i).IsHamiltonianCycle) ∧
          (Pairwise fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet) ∧
          ∀ i : Fin m, (c - ε) * (n : ℝ) ≤ (walkColorCount (C i) χ : ℝ)

lemma manyColorfulHamiltonCyclesConjecture_def : ManyColorfulHamiltonCyclesConjecture =
    (∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        n₀ ≤ n → (∀ v : Fin n, c * (n : ℝ) ≤ G.degree v) →
        ∀ (k : ℕ) (χ : G.EdgeLabeling (Fin k)), G.IsProperEdgeColoring χ →
          ∃ (m : ℕ) (u : Fin m → Fin n) (C : ∀ i : Fin m, G.Walk (u i) (u i)),
            (n : ℝ) / 8 ≤ (m : ℝ) ∧ (∀ i : Fin m, (C i).IsHamiltonianCycle) ∧
            (Pairwise fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet) ∧
            ∀ i : Fin m, (c - ε) * (n : ℝ) ≤ (walkColorCount (C i) χ : ℝ)) := (rfl)

/-- Universe-polymorphic equivalence of `ManyColorfulHamiltonCyclesConjecture` over arbitrary finite
vertex and color types. -/
theorem manyColorfulHamiltonCyclesConjecture_iff_forall_fintype.{u, v} :
    ManyColorfulHamiltonCyclesConjecture ↔
      ∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          n₀ ≤ Fintype.card V → (∀ v : V, c * (Fintype.card V : ℝ) ≤ G.degree v) →
          ∀ {α : Type v} (χ : G.EdgeLabeling α), G.IsProperEdgeColoring χ →
            ∃ (m : ℕ) (u : Fin m → V) (C : ∀ i : Fin m, G.Walk (u i) (u i)),
              (Fintype.card V : ℝ) / 8 ≤ (m : ℝ) ∧ (∀ i : Fin m, (C i).IsHamiltonianCycle) ∧
              (Pairwise fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet) ∧
              ∀ i : Fin m, (c - ε) * (Fintype.card V : ℝ) ≤ (walkColorCount (C i) χ : ℝ) := by
  constructor
  · intro hMany c hc1 hc2 ε hε
    obtain ⟨n₀, hn₀⟩ := hMany c hc1 hc2 ε hε
    refine ⟨n₀, fun {V} _ _ G _ hn hdeg {α} χ hχ ↦ ?_⟩
    classical
    let n := Fintype.card V
    let eV : Fin n ≃ V := (Fintype.equivFin V).symm
    let G' : SimpleGraph (Fin n) := G.comap eV
    let φ : G' ≃g G := { toEquiv := eV, map_rel_iff' := Iff.rfl }
    have hdeg' : ∀ v : Fin n, c * (n : ℝ) ≤ G'.degree v := fun v ↦ by
      rw [← φ.degree_eq v]; exact hdeg (eV v)
    obtain ⟨k, χ', hχ', hBij⟩ := exists_fin_coloring_iso φ χ hχ
    obtain ⟨m, u, C, hm, hHC, hDisj, hCol⟩ := hn₀ n G' hn hdeg' k χ' hχ'
    refine ⟨m, fun i ↦ φ (u i), fun i ↦ (C i).map φ.toHom, hm,
      fun i ↦ walk_map_isHamiltonianCycle φ (hHC i),
      fun i j hij ↦ walk_map_disjoint_edgeSet φ (hDisj hij), fun i ↦ ?_⟩
    rw [walkColorCount_map_congr φ (C i) hBij]; exact hCol i
  · intro hGen c hc1 hc2 ε hε
    obtain ⟨n₀, hn₀⟩ := hGen c hc1 hc2 ε hε
    refine ⟨n₀, fun n G _ hn hdeg k χ hχ ↦ ?_⟩
    classical
    let V := ULift.{u} (Fin n)
    let α' := ULift.{v} (Fin k)
    let eV : V ≃ Fin n := Equiv.ulift
    let G' : SimpleGraph V := G.comap eV
    let φ : G' ≃g G := { toEquiv := eV, map_rel_iff' := Iff.rfl }
    have hCard : Fintype.card V = n := by simp [V]
    have hdeg' : ∀ v : V, c * (Fintype.card V : ℝ) ≤ G'.degree v := fun v ↦ by
      rw [hCard, ← φ.degree_eq v]; exact hdeg (eV v)
    let χ' : G'.EdgeLabeling α' := fun a ↦ ULift.up (χ (φ.toHom.mapEdgeSet a))
    have hχ' : G'.IsProperEdgeColoring χ' := by
      rw [isProperEdgeColoring_iff_forall_adj]
      intro w u₁ u₂ h₁ h₂ hc
      have hc' : χ ⟨s(φ w, φ u₁), φ.map_rel_iff.mpr h₁⟩ =
          χ ⟨s(φ w, φ u₂), φ.map_rel_iff.mpr h₂⟩ := congrArg ULift.down hc
      exact φ.injective ((isProperEdgeColoring_iff_forall_adj.mp hχ)
        (φ w) (φ u₁) (φ u₂) _ _ hc')
    obtain ⟨m, u, C, hm, hHC, hDisj, hCol⟩ := hn₀ G' (hCard.symm ▸ hn) hdeg' χ' hχ'
    have hBij : ∀ a b : G'.edgeSet,
        χ' a = χ' b ↔ χ (φ.toHom.mapEdgeSet a) = χ (φ.toHom.mapEdgeSet b) := fun _ _ ↦
      ULift.up_injective.eq_iff
    refine ⟨m, fun i ↦ φ (u i), fun i ↦ (C i).map φ.toHom, by simpa [hCard] using hm,
      fun i ↦ walk_map_isHamiltonianCycle φ (hHC i),
      fun i j hij ↦ walk_map_disjoint_edgeSet φ (hDisj hij), fun i ↦ ?_⟩
    rw [walkColorCount_map_congr φ (C i) hBij]; simpa [hCard] using hCol i

/-- **Colourful Bounded-Degree Spanning Tree Conjecture** (Cheng, Huang, Liu, Wang, and Yan,
`arXiv:2602.23801v1`, Section 5): for `1 / 2 < c ≤ 1`, there exists `d > 0` such that any
sufficiently large `n`-vertex graph with `δ(G) ≥ c n` and any proper edge-coloring contain a copy
of every `n`-vertex tree `T` with `Δ(T) ≤ d n / \log n` using at least `c n - o(n)` colors. -/
def ColorfulBoundedDegreeTreeConjecture : Prop :=
  ∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n₀ ≤ n → (∀ v : Fin n, c * (n : ℝ) ≤ G.degree v) →
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → (T.maxDegree : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ) →
        ∀ (k : ℕ) (χ : G.EdgeLabeling (Fin k)), G.IsProperEdgeColoring χ →
          ∃ φ : SimpleGraph.Copy T G,
            (c - ε) * (n : ℝ) ≤ (subgraphColorCount φ.toSubgraph χ : ℝ)

lemma colorfulBoundedDegreeTreeConjecture_def : ColorfulBoundedDegreeTreeConjecture =
    (∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        n₀ ≤ n → (∀ v : Fin n, c * (n : ℝ) ≤ G.degree v) →
        ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
          T.IsTree → (T.maxDegree : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ) →
          ∀ (k : ℕ) (χ : G.EdgeLabeling (Fin k)), G.IsProperEdgeColoring χ →
            ∃ φ : SimpleGraph.Copy T G,
              (c - ε) * (n : ℝ) ≤ (subgraphColorCount φ.toSubgraph χ : ℝ)) := (rfl)

private lemma map_top_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : (⊤ : G₁.Subgraph).map e.toHom = ⊤ := by
  ext u v
  · simp
  · simp only [Subgraph.map_adj, Subgraph.top_adj]
    refine ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ hx ▸ hy ▸ e.map_rel_iff.mpr hxy, fun huv ↦ ?_⟩
    exact ⟨e.symm u, e.symm v, e.symm.map_rel_iff.mpr huv, e.apply_symm_apply u,
      e.apply_symm_apply v⟩

private lemma maxDegree_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : G₁.maxDegree = G₂.maxDegree := by
  apply le_antisymm
  · refine G₁.maxDegree_le_of_forall_degree_le _ fun v ↦ ?_
    rw [← e.degree_eq v]; exact G₂.degree_le_maxDegree (e v)
  · refine G₂.maxDegree_le_of_forall_degree_le _ fun w ↦ ?_
    rw [← e.symm.degree_eq w]; exact G₁.degree_le_maxDegree (e.symm w)

private lemma copy_comp_toSubgraph {V₁ V₂ W₁ W₂ : Type*} {T₁ : SimpleGraph W₁}
    {T₂ : SimpleGraph W₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φG : G₁ ≃g G₂) (φT : T₁ ≃g T₂) (ψ : SimpleGraph.Copy T₁ G₁) :
    (φG.toCopy.comp (ψ.comp φT.symm.toCopy)).toSubgraph = ψ.toSubgraph.map φG.toHom := by
  change ((⊤ : T₂.Subgraph).map (φG.toHom.comp (ψ.toHom.comp φT.symm.toHom))) =
    ((⊤ : T₁.Subgraph).map ψ.toHom).map φG.toHom
  rw [Subgraph.map_comp, Subgraph.map_comp, map_top_of_iso φT.symm]

/-- Universe-polymorphic equivalence of `ColorfulBoundedDegreeTreeConjecture` over arbitrary finite
vertex, tree, and color types. -/
theorem colorfulBoundedDegreeTreeConjecture_iff_forall_fintype.{u, v, w} :
    ColorfulBoundedDegreeTreeConjecture ↔
      ∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          n₀ ≤ Fintype.card V → (∀ v : V, c * (Fintype.card V : ℝ) ≤ G.degree v) →
          ∀ {W : Type w} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
            Fintype.card W = Fintype.card V → T.IsTree →
            (T.maxDegree : ℝ) ≤ d * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) →
            ∀ {α : Type v} (χ : G.EdgeLabeling α), G.IsProperEdgeColoring χ →
              ∃ φ : SimpleGraph.Copy T G,
                (c - ε) * (Fintype.card V : ℝ) ≤ (subgraphColorCount φ.toSubgraph χ : ℝ) := by
  constructor
  · intro hTree c hc1 hc2
    obtain ⟨d, hd, hBody⟩ := hTree c hc1 hc2
    refine ⟨d, hd, fun ε hε ↦ ?_⟩
    obtain ⟨n₀, hn₀2, hn₀⟩ := hBody ε hε
    refine ⟨n₀, hn₀2, fun {V} _ G _ hn hdeg {W} _ T _ hcard hT hmax {α} χ hχ ↦ ?_⟩
    classical
    let n := Fintype.card V
    let eV : Fin n ≃ V := (Fintype.equivFin V).symm
    let eW : Fin n ≃ W := (Fintype.equivFinOfCardEq hcard).symm
    let G' : SimpleGraph (Fin n) := G.comap eV
    let T' : SimpleGraph (Fin n) := T.comap eW
    let φG : G' ≃g G := { toEquiv := eV, map_rel_iff' := Iff.rfl }
    let φT : T' ≃g T := { toEquiv := eW, map_rel_iff' := Iff.rfl }
    have hdeg' : ∀ v : Fin n, c * (n : ℝ) ≤ G'.degree v := fun v ↦ by
      rw [← φG.degree_eq v]; exact hdeg (eV v)
    have hT' : T'.IsTree := φT.isTree_iff.mpr hT
    have hmax' : (T'.maxDegree : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ) := by
      rw [maxDegree_eq_of_iso φT]; exact hmax
    obtain ⟨k, χ', hχ', hBij⟩ := exists_fin_coloring_iso φG χ hχ
    obtain ⟨ψ, hCol⟩ := hn₀ n G' hn hdeg' T' hT' hmax' k χ' hχ'
    refine ⟨φG.toCopy.comp (ψ.comp φT.symm.toCopy), ?_⟩
    rwa [copy_comp_toSubgraph φG φT ψ, subgraphColorCount_map_congr φG ψ.toSubgraph hBij]
  · intro hGen c hc1 hc2
    obtain ⟨d, hd, hBody⟩ := hGen c hc1 hc2
    refine ⟨d, hd, fun ε hε ↦ ?_⟩
    obtain ⟨n₀, hn₀2, hn₀⟩ := hBody ε hε
    refine ⟨n₀, hn₀2, fun n G _ hn hdeg T _ hT hmax k χ hχ ↦ ?_⟩
    classical
    let V := ULift.{u} (Fin n)
    let W := ULift.{w} (Fin n)
    let α' := ULift.{v} (Fin k)
    let eV : V ≃ Fin n := Equiv.ulift
    let eW : W ≃ Fin n := Equiv.ulift
    let G' : SimpleGraph V := G.comap eV
    let T' : SimpleGraph W := T.comap eW
    let φG : G' ≃g G := { toEquiv := eV, map_rel_iff' := Iff.rfl }
    let φT : T' ≃g T := { toEquiv := eW, map_rel_iff' := Iff.rfl }
    have hCardV : Fintype.card V = n := by simp [V]
    have hCardW : Fintype.card W = Fintype.card V := by simp [V, W]
    have hdeg' : ∀ v : V, c * (Fintype.card V : ℝ) ≤ G'.degree v := fun v ↦ by
      rw [hCardV, ← φG.degree_eq v]; exact hdeg (eV v)
    have hT' : T'.IsTree := φT.isTree_iff.mpr hT
    have hmax' : (T'.maxDegree : ℝ) ≤
        d * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) := by
      rw [hCardV, maxDegree_eq_of_iso φT]; exact hmax
    let χ' : G'.EdgeLabeling α' := fun a ↦ ULift.up (χ (φG.toHom.mapEdgeSet a))
    have hχ' : G'.IsProperEdgeColoring χ' := by
      rw [isProperEdgeColoring_iff_forall_adj]
      intro q u₁ u₂ h₁ h₂ hc
      have hc' : χ ⟨s(φG q, φG u₁), φG.map_rel_iff.mpr h₁⟩ =
          χ ⟨s(φG q, φG u₂), φG.map_rel_iff.mpr h₂⟩ := congrArg ULift.down hc
      exact φG.injective ((isProperEdgeColoring_iff_forall_adj.mp hχ)
        (φG q) (φG u₁) (φG u₂) _ _ hc')
    obtain ⟨ψ, hCol⟩ := hn₀ G' (hCardV.symm ▸ hn) hdeg' T' hCardW hT' hmax' χ' hχ'
    have hBij : ∀ a b : G'.edgeSet,
        χ' a = χ' b ↔ χ (φG.toHom.mapEdgeSet a) = χ (φG.toHom.mapEdgeSet b) := fun _ _ ↦
      ULift.up_injective.eq_iff
    refine ⟨φG.toCopy.comp (ψ.comp φT.symm.toCopy), ?_⟩
    rw [copy_comp_toSubgraph φG φT ψ, subgraphColorCount_map_congr φG ψ.toSubgraph hBij]
    simpa [hCardV] using hCol

end OpenConjectures

/-! ### 2. Definition Benchmarks -/

section Benchmarks

/-- Positive benchmark: `pathGraph 4` is a linear forest. -/
theorem isLinearForest_pathGraph_four : IsLinearForest (pathGraph 4) := isLinearForest_pathGraph 4

/-- Negative benchmark (acyclicity): `cycleGraph 4` is not a linear forest. -/
theorem not_isLinearForest_cycleGraph_four : ¬ IsLinearForest (cycleGraph 4) :=
  fun h ↦ h.isAcyclic (cycleGraph.cycle 1) cycleGraph.isCycle_cycle

/-- Negative benchmark (degree): `K_{1,3}` is not a linear forest. -/
theorem not_isLinearForest_k13 : ¬ IsLinearForest (completeBipartiteGraph (Fin 1) (Fin 3)) := by
  intro h
  have hSub : Set.range Sum.inr ⊆
      (completeBipartiteGraph (Fin 1) (Fin 3)).neighborSet (Sum.inl 0) := by
    rintro _ ⟨_, rfl⟩; simp
  have hle := Set.ncard_le_ncard hSub (Set.toFinite _)
  rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hle
  have hdeg := h.ncard_neighborSet_le_two (Sum.inl 0); omega

/-- Positive benchmark: `K_{3,3}` satisfies `IsBalancedBipartite _ 3`. -/
theorem isBalancedBipartite_k33 :
    IsBalancedBipartite (completeBipartiteGraph (Fin 3) (Fin 3)) 3 :=
  isBalancedBipartite_completeBipartiteGraph 3

/-- Negative benchmark: `K_{2,4}` is bipartite on `6` vertices, yet not balanced of size `3`. -/
theorem not_isBalancedBipartite_k24 :
    ¬ IsBalancedBipartite (completeBipartiteGraph (Fin 2) (Fin 4)) 3 := by
  intro h
  obtain ⟨X, Y, hUnion, hBip, hX, hY⟩ := isBalancedBipartite_iff.mp h
  rcases (hUnion ▸ Set.mem_univ (Sum.inl (0 : Fin 2))) with hx | hy
  · have hSub : Set.range (Sum.inr : Fin 4 → Fin 2 ⊕ Fin 4) ⊆ Y := by
      rintro _ ⟨_, rfl⟩; exact hBip.mem_of_mem_adj hx (by simp)
    have hle := Set.ncard_le_ncard hSub (Set.toFinite Y)
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin, hY] at hle; omega
  · have hSub : Set.range (Sum.inr : Fin 4 → Fin 2 ⊕ Fin 4) ⊆ X := by
      rintro _ ⟨_, rfl⟩; exact hBip.mem_of_mem_adj' hy (by simp)
    have hle := Set.ncard_le_ncard hSub (Set.toFinite X)
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin, hX] at hle; omega

end Benchmarks

end Papers.arxiv_2602_23801
