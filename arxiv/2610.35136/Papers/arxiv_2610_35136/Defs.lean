module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sharp Bounds for
   Graph-Codes Avoiding Complete Bipartite Differences", arXiv:2610.35136 (v1),
   https://arxiv.org/abs/2610.35136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.SymmDiff
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Complete Bipartite Graph-Codes

This module defines finite simple graphs on `Fin n` avoiding complete bipartite symmetric
differences (`K_{s,t}`-codes), graph-code densities `d_{K_{s,t}}(n)` and
`d^{lin}_{K_{s,t}}(n)`, the minimum linear codimension `r_{s,t}(n)`, and the binary linear space
equivalence identifying `SimpleGraph (Fin n)` with `NonDiagEdge n → ZMod 2` and binary linear
codes `TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)`.

## Main declarations

* `NonDiagEdge`: off-diagonal unordered pairs of vertices in `Fin n` (the `n.choose 2` potential
  edges of `SimpleGraph (Fin n)`).
* `completeBipartiteFinsetGraph`: the complete bipartite graph `K_{A,B}` on `Fin n` between
  disjoint vertex subsets `A` and `B`, shown isomorphic on `A ∪ B` to Mathlib's
  `completeBipartiteGraph`.
* `IsCompleteBipartiteCode`: predicate asserting `G ∆ G' ≠ K_{A,B}` for all distinct
  `G, G' ∈ 𝒞` and disjoint `A, B` of sizes `s` and `t`.
* `edgeVecEquiv`, `codeGraphs`, `IsLinearGraphCode`, `linearCodeCodim`: identification between
  binary linear graph-codes and `TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)`.
* `graphCodeDensity`, `linearGraphCodeDensity`, `minLinearCodimension`: maximum arbitrary and
  linear graph-code densities and minimum linear codimension.

## Source correspondence

`paper.tex` (`arXiv:2610.35136v1`, Section 1 & Section 2.1):
* Section 1 (`𝒢_n`, `K_{A,B}`, `K_{s,t}`-codes, `d_{K_{s,t}}(n)`, `d^{lin}_{K_{s,t}}(n)`,
  `r_{s,t}(n)`).
* Section 2.1 (translation invariance `(G ∆ X) ∆ (G' ∆ X) = G ∆ G'`).
-/

public section

namespace Papers.arxiv_2610_35136

open scoped symmDiff SimpleGraph

/-! ### 1. Off-Diagonal Vertex Pairs and Complete Bipartite Subgraphs on `Fin n` -/

/-- Off-diagonal unordered pairs of vertices in `Fin n`, representing the `n.choose 2` possible
edges of a simple graph on `Fin n`. -/
abbrev NonDiagEdge (n : ℕ) : Type :=
  {e : Sym2 (Fin n) // ¬ e.IsDiag}

theorem card_nonDiagEdge (n : ℕ) : Fintype.card (NonDiagEdge n) = n.choose 2 := by
  simpa [NonDiagEdge, Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin n)

/-- The simple graph `K_{A,B}` on `Fin n` whose edges join vertices in `A` to vertices in `B`,
leaving all vertices outside `A ∪ B` isolated. When `Disjoint A B`, this is a copy of the complete
bipartite graph on `A.card` and `B.card` vertices. -/
noncomputable def completeBipartiteFinsetGraph {n : ℕ}
    (A B : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
    (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem completeBipartiteFinsetGraph_adj_iff {n : ℕ} (A B : Finset (Fin n)) (u v : Fin n) :
    (completeBipartiteFinsetGraph A B).Adj u v ↔
      u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :=
  Iff.rfl

@[simp]
theorem completeBipartiteFinsetGraph_adj_of_disjoint {n : ℕ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (u v : Fin n) :
    (completeBipartiteFinsetGraph A B).Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  rw [completeBipartiteFinsetGraph_adj_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨huA, huB⟩ | ⟨huB, huA⟩
  · exact Finset.disjoint_left.mp hAB huA huB
  · exact Finset.disjoint_left.mp hAB huA huB

theorem completeBipartiteFinsetGraph_comm {n : ℕ} (A B : Finset (Fin n)) :
    completeBipartiteFinsetGraph A B = completeBipartiteFinsetGraph B A := by
  ext u v
  simp only [completeBipartiteFinsetGraph_adj_iff]
  tauto

/-- When `A` and `B` are disjoint, `K_{A,B}` induced on `A ∪ B` is isomorphic as a simple graph to
Mathlib's canonical `completeBipartiteGraph (Fin A.card) (Fin B.card)`. -/
noncomputable def completeBipartiteFinsetGraphIso {n : ℕ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) :
    completeBipartiteGraph (Fin A.card) (Fin B.card) ≃g
      (completeBipartiteFinsetGraph A B).induce (A ∪ B : Finset (Fin n)) := by
  classical
  let f : Fin A.card ⊕ Fin B.card → ↥(A ∪ B : Finset (Fin n)) :=
    Sum.elim
      (fun i ↦ ⟨((A.equivFin).symm i).1,
        Finset.mem_coe.mpr (Finset.mem_union_left B ((A.equivFin).symm i).2)⟩)
      (fun j ↦ ⟨((B.equivFin).symm j).1,
        Finset.mem_coe.mpr (Finset.mem_union_right A ((B.equivFin).symm j).2)⟩)
  let g : ↥(A ∪ B : Finset (Fin n)) → Fin A.card ⊕ Fin B.card := fun x ↦
    if hx : x.1 ∈ A then Sum.inl (A.equivFin ⟨x.1, hx⟩)
    else Sum.inr (B.equivFin ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
  have hleft : Function.LeftInverse g f := by
    rintro (i | j)
    · have hiA : ((A.equivFin).symm i).1 ∈ A := ((A.equivFin).symm i).2
      simp [f, g, hiA]
    · have hjB : ((B.equivFin).symm j).1 ∈ B := ((B.equivFin).symm j).2
      have hjNotA : ((B.equivFin).symm j).1 ∉ A := Finset.disjoint_right.mp hAB hjB
      simp [f, g, hjNotA]
  have hright : Function.RightInverse g f := by
    intro ⟨x, hx⟩
    by_cases hxA : x ∈ A
    · simp [f, g, hxA]
    · simp [f, g, hxA]
  refine ⟨⟨f, g, hleft, hright⟩, ?_⟩
  intro x y
  rcases x with i | j <;> rcases y with i' | j'
  · have hiA : ((A.equivFin).symm i).1 ∈ A := ((A.equivFin).symm i).2
    have hi'A : ((A.equivFin).symm i').1 ∈ A := ((A.equivFin).symm i').2
    have hiNotB : ((A.equivFin).symm i).1 ∉ B := Finset.disjoint_left.mp hAB hiA
    have hi'NotB : ((A.equivFin).symm i').1 ∉ B := Finset.disjoint_left.mp hAB hi'A
    simp [f, completeBipartiteGraph, completeBipartiteFinsetGraph_adj_of_disjoint hAB,
      hiNotB, hi'NotB]
  · have hiA : ((A.equivFin).symm i).1 ∈ A := ((A.equivFin).symm i).2
    have hj'B : ((B.equivFin).symm j').1 ∈ B := ((B.equivFin).symm j').2
    simp [f, completeBipartiteGraph, completeBipartiteFinsetGraph_adj_of_disjoint hAB, hiA, hj'B]
  · have hjB : ((B.equivFin).symm j).1 ∈ B := ((B.equivFin).symm j).2
    have hi'A : ((A.equivFin).symm i').1 ∈ A := ((A.equivFin).symm i').2
    simp [f, completeBipartiteGraph, completeBipartiteFinsetGraph_adj_of_disjoint hAB, hjB, hi'A]
  · have hjB : ((B.equivFin).symm j).1 ∈ B := ((B.equivFin).symm j).2
    have hj'B : ((B.equivFin).symm j').1 ∈ B := ((B.equivFin).symm j').2
    have hjNotA : ((B.equivFin).symm j).1 ∉ A := Finset.disjoint_right.mp hAB hjB
    have hj'NotA : ((B.equivFin).symm j').1 ∉ A := Finset.disjoint_right.mp hAB hj'B
    simp [f, completeBipartiteGraph, completeBipartiteFinsetGraph_adj_of_disjoint hAB,
      hjNotA, hj'NotA]

theorem completeBipartiteFinsetGraph_isContained {n : ℕ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) :
    completeBipartiteGraph (Fin A.card) (Fin B.card) ⊑ completeBipartiteFinsetGraph A B :=
  ((SimpleGraph.Embedding.induce _).comp
    (completeBipartiteFinsetGraphIso hAB).toEmbedding).isContained

theorem completeBipartiteFinsetGraph_symmDiff_right {n : ℕ} {R A B : Finset (Fin n)}
    (hRA : Disjoint R A) (hRB : Disjoint R B) :
    completeBipartiteFinsetGraph R A ∆ completeBipartiteFinsetGraph R B =
      completeBipartiteFinsetGraph R (A ∆ B) := by
  have hRAB : Disjoint R (A ∆ B) := hRA.symmDiff_right hRB
  ext u v
  rw [symmDiff_def]
  simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
    completeBipartiteFinsetGraph_adj_of_disjoint hRA,
    completeBipartiteFinsetGraph_adj_of_disjoint hRB,
    completeBipartiteFinsetGraph_adj_of_disjoint hRAB, Finset.mem_symmDiff]
  by_cases huR : u ∈ R <;> by_cases hvR : v ∈ R <;>
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
  all_goals
    try (exfalso; exact Finset.disjoint_left.mp hRA huR huA)
  all_goals
    try (exfalso; exact Finset.disjoint_left.mp hRA hvR hvA)
  all_goals
    try (exfalso; exact Finset.disjoint_left.mp hRB huR huB)
  all_goals
    try (exfalso; exact Finset.disjoint_left.mp hRB hvR hvB)
  all_goals simp [huR, hvR, huA, hvA, huB, hvB]

theorem completeBipartiteFinsetGraph_injective_right {n : ℕ} {R A B : Finset (Fin n)}
    (hR : R.Nonempty) (hRA : Disjoint R A) (hRB : Disjoint R B)
    (heq : completeBipartiteFinsetGraph R A = completeBipartiteFinsetGraph R B) :
    A = B := by
  obtain ⟨r, hr⟩ := hR
  ext x
  have hadj := congrArg (fun G : SimpleGraph (Fin n) ↦ G.Adj r x) heq
  rw [completeBipartiteFinsetGraph_adj_of_disjoint hRA,
    completeBipartiteFinsetGraph_adj_of_disjoint hRB] at hadj
  have hrA : r ∉ A := Finset.disjoint_left.mp hRA hr
  have hrB : r ∉ B := Finset.disjoint_left.mp hRB hr
  simpa [hr, hrA, hrB] using hadj

theorem mem_edgeSet_completeBipartiteFinsetGraph_iff {n : ℕ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (e : Sym2 (Fin n)) :
    e ∈ (completeBipartiteFinsetGraph A B).edgeSet ↔ ∃ i ∈ A, ∃ j ∈ B, e = s(i, j) := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [SimpleGraph.mem_edgeSet, completeBipartiteFinsetGraph_adj_of_disjoint hAB]
    constructor
    · rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
      · exact ⟨u, huA, v, hvB, rfl⟩
      · exact ⟨v, hvA, u, huB, Sym2.eq_swap⟩
    · rintro ⟨i, hiA, j, hjB, hij⟩
      rcases Sym2.eq_iff.mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hiA, hjB⟩
      · exact Or.inr ⟨hjB, hiA⟩

theorem card_edgeFinset_completeBipartiteFinsetGraph {n : ℕ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) [DecidableRel (completeBipartiteFinsetGraph A B).Adj] :
    (completeBipartiteFinsetGraph A B).edgeFinset.card = A.card * B.card := by
  classical
  have himg : (completeBipartiteFinsetGraph A B).edgeFinset =
      (A ×ˢ B).image (fun p : Fin n × Fin n ↦ s(p.1, p.2)) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, mem_edgeSet_completeBipartiteFinsetGraph_iff hAB,
      Finset.mem_image]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      rw [Finset.mem_product] at hij
      exact ⟨i, hij.1, j, hij.2, rfl⟩
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
      (↑(A ×ˢ B) : Set (Fin n × Fin n)) := by
    rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1.2 (Finset.disjoint_left.mp hAB h2.1)
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product]

theorem completeBipartiteFinsetGraph_ne_bot {n : ℕ} {A B : Finset (Fin n)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    completeBipartiteFinsetGraph A B ≠ ⊥ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  intro hbot
  have hadj : (completeBipartiteFinsetGraph A B).Adj a b :=
    (completeBipartiteFinsetGraph_adj_of_disjoint hAB a b).mpr (Or.inl ⟨ha, hb⟩)
  rw [hbot] at hadj
  exact hadj

/-! ### 2. `K_{s,t}`-Codes and Translation Invariance -/

/-- A family `𝒞` of simple graphs on `Fin n` is a `K_{s,t}`-code if no two distinct members
`G, G' ∈ 𝒞` have symmetric difference equal to `K_{A,B}` for disjoint `A, B` of sizes `s, t`. -/
def IsCompleteBipartiteCode (s t n : ℕ) (𝒞 : Finset (SimpleGraph (Fin n))) : Prop :=
  ∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, G ≠ G' →
    ∀ A B : Finset (Fin n), Disjoint A B → A.card = s → B.card = t →
      G ∆ G' ≠ completeBipartiteFinsetGraph A B

@[simp]
theorem isCompleteBipartiteCode_iff (s t n : ℕ) (𝒞 : Finset (SimpleGraph (Fin n))) :
    IsCompleteBipartiteCode s t n 𝒞 ↔
      ∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, G ≠ G' →
        ∀ A B : Finset (Fin n), Disjoint A B → A.card = s → B.card = t →
          G ∆ G' ≠ completeBipartiteFinsetGraph A B :=
  Iff.rfl

theorem isCompleteBipartiteCode_comm (s t n : ℕ) (𝒞 : Finset (SimpleGraph (Fin n))) :
    IsCompleteBipartiteCode s t n 𝒞 ↔ IsCompleteBipartiteCode t s n 𝒞 := by
  simp only [isCompleteBipartiteCode_iff]
  constructor
  · intro h G hG G' hG' hne A B hAB hA hB
    rw [completeBipartiteFinsetGraph_comm]
    exact h G hG G' hG' hne B A hAB.symm hB hA
  · intro h G hG G' hG' hne A B hAB hA hB
    rw [completeBipartiteFinsetGraph_comm]
    exact h G hG G' hG' hne B A hAB.symm hB hA

theorem IsCompleteBipartiteCode.mono {s t n : ℕ} {𝒞₁ 𝒞₂ : Finset (SimpleGraph (Fin n))}
    (hsub : 𝒞₁ ⊆ 𝒞₂) (h : IsCompleteBipartiteCode s t n 𝒞₂) :
    IsCompleteBipartiteCode s t n 𝒞₁ :=
  fun G hG G' hG' ↦ h G (hsub hG) G' (hsub hG')

theorem isCompleteBipartiteCode_empty (s t n : ℕ) :
    IsCompleteBipartiteCode s t n ∅ :=
  fun _ hG ↦ absurd hG (Finset.notMem_empty _)

theorem isCompleteBipartiteCode_singleton (s t n : ℕ) (G : SimpleGraph (Fin n)) :
    IsCompleteBipartiteCode s t n {G} := by
  intro G₁ h1 G₂ h2 hne
  rw [Finset.mem_singleton] at h1 h2
  exact absurd (h1.trans h2.symm) hne

theorem isCompleteBipartiteCode_of_lt {s t n : ℕ} (hlt : n < s + t)
    (𝒞 : Finset (SimpleGraph (Fin n))) :
    IsCompleteBipartiteCode s t n 𝒞 := by
  intro _ _ _ _ _ A B hAB hA hB
  have hcard : (A ∪ B).card ≤ n := by
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Finset.card_fin n
  rw [Finset.card_union_of_disjoint hAB, hA, hB] at hcard
  omega

/-- Taking symmetric difference with a fixed graph `X` preserves the `K_{s,t}`-code property
since `(G ∆ X) ∆ (G' ∆ X) = G ∆ G'`. -/
theorem IsCompleteBipartiteCode.translate {s t n : ℕ} {𝒞 : Finset (SimpleGraph (Fin n))}
    (h𝒞 : IsCompleteBipartiteCode s t n 𝒞) (X : SimpleGraph (Fin n))
    [DecidableEq (SimpleGraph (Fin n))] :
    IsCompleteBipartiteCode s t n (𝒞.image (· ∆ X)) := by
  intro G₁ hG₁ G₂ hG₂ hne A B hAB hA hB
  obtain ⟨H₁, hH₁, rfl⟩ := Finset.mem_image.mp hG₁
  obtain ⟨H₂, hH₂, rfl⟩ := Finset.mem_image.mp hG₂
  have hHne : H₁ ≠ H₂ := fun h ↦ hne (congrArg (· ∆ X) h)
  have hdiff : (H₁ ∆ X) ∆ (H₂ ∆ X) = H₁ ∆ H₂ := by
    rw [symmDiff_assoc, symmDiff_left_comm X H₂ X, symmDiff_self, symmDiff_bot]
  rw [hdiff]
  exact h𝒞 H₁ hH₁ H₂ hH₂ hHne A B hAB hA hB

/-! ### 3. Binary Vector-Space Identification via `TauCeti.LinearCode` -/

private noncomputable def edgeVecToFun (n : ℕ) (G : SimpleGraph (Fin n))
    (e : NonDiagEdge n) : ZMod 2 :=
  by classical exact if e.1 ∈ G.edgeSet then 1 else 0

private noncomputable def edgeVecInvFun (n : ℕ) (v : NonDiagEdge n → ZMod 2) :
    SimpleGraph (Fin n) where
  Adj x y := ∃ h : x ≠ y, v ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ = 1
  symm := ⟨fun x y ⟨hne, hv⟩ ↦ ⟨hne.symm, by
    have hswap : (⟨s(y, x), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ : NonDiagEdge n) =
        ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ := Subtype.ext Sym2.eq_swap
    simpa [hswap] using hv⟩⟩
  loopless := ⟨fun x ⟨hne, _⟩ ↦ hne rfl⟩

/-- The edge-indicator equivalence between simple graphs on `Fin n` and binary vectors indexed
by `NonDiagEdge n`. Addition in `NonDiagEdge n → ZMod 2` corresponds to graph symmetric
difference. -/
noncomputable def edgeVecEquiv (n : ℕ) :
    SimpleGraph (Fin n) ≃ (NonDiagEdge n → ZMod 2) where
  toFun := edgeVecToFun n
  invFun := edgeVecInvFun n
  left_inv G := by
    classical
    ext x y
    constructor
    · rintro ⟨hne, hv⟩
      by_cases hadj : G.Adj x y
      · exact hadj
      · have hzero : edgeVecToFun n G ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ = 0 := by
          simp [edgeVecToFun, SimpleGraph.mem_edgeSet, hadj]
        rw [hzero] at hv
        exact absurd hv (by decide)
    · intro hadj
      refine ⟨G.ne_of_adj hadj, ?_⟩
      simp [edgeVecToFun, SimpleGraph.mem_edgeSet, hadj]
  right_inv v := by
    classical
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
      change edgeVecToFun n (edgeVecInvFun n v) ⟨s(x, y), he⟩ = v ⟨s(x, y), he⟩
      dsimp [edgeVecToFun]
      split_ifs with hadj
      · exact ((SimpleGraph.mem_edgeSet _).mp hadj).2.symm
      · have hv0 : v ⟨s(x, y), he⟩ ≠ 1 :=
          fun h ↦ hadj ((SimpleGraph.mem_edgeSet _).mpr ⟨hxy, h⟩)
        have hz : ∀ c : ZMod 2, c ≠ 1 → c = 0 := by decide
        exact (hz _ hv0).symm

@[simp]
theorem edgeVecEquiv_apply {n : ℕ} (G : SimpleGraph (Fin n)) (e : NonDiagEdge n)
    [Decidable (e.1 ∈ G.edgeSet)] :
    edgeVecEquiv n G e = if e.1 ∈ G.edgeSet then 1 else 0 := by
  classical
  change edgeVecToFun n G e = _
  dsimp [edgeVecToFun]
  split_ifs <;> rfl

theorem edgeVecEquiv_symm_adj_iff {n : ℕ} (v : NonDiagEdge n → ZMod 2) (x y : Fin n) :
    ((edgeVecEquiv n).symm v).Adj x y ↔
      ∃ h : x ≠ y, v ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ = 1 :=
  Iff.rfl

@[simp]
theorem edgeVecEquiv_bot (n : ℕ) : edgeVecEquiv n ⊥ = 0 := by
  classical
  ext e
  simp

@[simp]
theorem edgeVecEquiv_symm_zero (n : ℕ) : (edgeVecEquiv n).symm 0 = ⊥ := by
  rw [← edgeVecEquiv_bot n, Equiv.symm_apply_apply]

theorem edgeVecEquiv_symmDiff {n : ℕ} (G G' : SimpleGraph (Fin n)) :
    edgeVecEquiv n (G ∆ G') = edgeVecEquiv n G + edgeVecEquiv n G' := by
  classical
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Pi.add_apply, edgeVecEquiv_apply, SimpleGraph.mem_edgeSet]
    have hdiff : (G ∆ G').Adj x y ↔ (G.Adj x y ∧ ¬G'.Adj x y) ∨ (G'.Adj x y ∧ ¬G.Adj x y) := by
      rw [symmDiff_def]
      simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    by_cases h1 : G.Adj x y <;> by_cases h2 : G'.Adj x y
    · simp only [hdiff, h1, h2, not_true_eq_false, or_self, ite_true]
      decide
    · simp [hdiff, h1, h2]
    · simp [hdiff, h1, h2]
    · simp [hdiff, h1, h2]

theorem edgeVecEquiv_symm_add {n : ℕ} (u v : NonDiagEdge n → ZMod 2) :
    (edgeVecEquiv n).symm (u + v) = (edgeVecEquiv n).symm u ∆ (edgeVecEquiv n).symm v := by
  apply (edgeVecEquiv n).injective
  rw [edgeVecEquiv_symmDiff, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

theorem card_simpleGraph_fin (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ (n.choose 2) := by
  calc Fintype.card (SimpleGraph (Fin n))
      = Fintype.card (NonDiagEdge n → ZMod 2) := Fintype.card_congr (edgeVecEquiv n)
    _ = (Fintype.card (ZMod 2)) ^ (Fintype.card (NonDiagEdge n)) := Fintype.card_fun
    _ = 2 ^ (n.choose 2) := by rw [ZMod.card, card_nonDiagEdge]

theorem finrank_edgeSpace (n : ℕ) :
    Module.finrank (ZMod 2) (NonDiagEdge n → ZMod 2) = n.choose 2 := by
  rw [Module.finrank_fintype_fun_eq_card, card_nonDiagEdge]

/-- The finite set of simple graphs on `Fin n` corresponding to a binary linear code
`C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)`. -/
noncomputable def codeGraphs {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter (fun G ↦ edgeVecEquiv n G ∈ C)

@[simp]
theorem mem_codeGraphs_iff {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n))
    (G : SimpleGraph (Fin n)) :
    G ∈ codeGraphs C ↔ edgeVecEquiv n G ∈ C := by
  classical
  simp [codeGraphs]

theorem card_codeGraphs {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    (codeGraphs C).card = Nat.card C := by
  classical
  have hbij : ↥(codeGraphs C) ≃ C :=
    { toFun := fun ⟨G, hG⟩ ↦ ⟨edgeVecEquiv n G, (mem_codeGraphs_iff C G).mp hG⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨(edgeVecEquiv n).symm v,
        (mem_codeGraphs_iff C ((edgeVecEquiv n).symm v)).mpr (by simpa using hv)⟩
      left_inv := fun ⟨G, _⟩ ↦ Subtype.ext ((edgeVecEquiv n).symm_apply_apply G)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext ((edgeVecEquiv n).apply_symm_apply v) }
  calc (codeGraphs C).card = Fintype.card ↥(codeGraphs C) := (Fintype.card_coe (codeGraphs C)).symm
    _ = Nat.card ↥(codeGraphs C) := (Nat.card_eq_fintype_card).symm
    _ = Nat.card C := Nat.card_congr hbij

theorem natCard_linearCode_eq_pow_finrank {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    Nat.card C = 2 ^ Module.finrank (ZMod 2) C := by
  let k : ℕ := Module.finrank (ZMod 2) C
  let e : C ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearEquiv.ofFinrankEq C (Fin k → ZMod 2) (by rw [Module.finrank_fin_fun])
  calc Nat.card C = Nat.card (Fin k → ZMod 2) := Nat.card_congr e.toEquiv
    _ = Fintype.card (Fin k → ZMod 2) := Nat.card_eq_fintype_card
    _ = 2 ^ k := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_codeGraphs_eq_pow_finrank {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    (codeGraphs C).card = 2 ^ Module.finrank (ZMod 2) C := by
  rw [card_codeGraphs, natCard_linearCode_eq_pow_finrank]

/-- The codimension `n.choose 2 - dim_{F_2}(C)` of a binary linear edge code. -/
noncomputable def linearCodeCodim {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) : ℕ :=
  n.choose 2 - Module.finrank (ZMod 2) C

theorem linearCodeCodim_def {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    linearCodeCodim C = n.choose 2 - Module.finrank (ZMod 2) C := by
  dsimp [linearCodeCodim]

theorem linearCodeCodim_le {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    linearCodeCodim C ≤ n.choose 2 :=
  Nat.sub_le _ _

theorem finrank_le_edgeSpace {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    Module.finrank (ZMod 2) C ≤ n.choose 2 := by
  calc Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) (NonDiagEdge n → ZMod 2) :=
        Submodule.finrank_le C
    _ = n.choose 2 := finrank_edgeSpace n

theorem card_codeGraphs_eq_pow_sub_codim {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    (codeGraphs C).card = 2 ^ (n.choose 2 - linearCodeCodim C) := by
  rw [card_codeGraphs_eq_pow_finrank, linearCodeCodim_def,
    Nat.sub_sub_self (finrank_le_edgeSpace C)]

theorem codeGraphs_density_eq {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    ((codeGraphs C).card : ℝ) / (Fintype.card (SimpleGraph (Fin n)) : ℝ) =
      (2⁻¹ : ℝ) ^ linearCodeCodim C := by
  rw [card_codeGraphs_eq_pow_finrank, card_simpleGraph_fin]
  have hle := finrank_le_edgeSpace C
  have hpow : (2 : ℝ) ^ (n.choose 2) =
      (2 : ℝ) ^ Module.finrank (ZMod 2) C * (2 : ℝ) ^ linearCodeCodim C := by
    rw [← pow_add, linearCodeCodim_def, Nat.add_sub_of_le hle]
  push_cast
  rw [hpow, inv_pow]
  have hpos : (2 : ℝ) ^ linearCodeCodim C ≠ 0 := by positivity
  field_simp [hpos]

/-- A graph family on `Fin n` is a binary linear graph-code if it arises from a binary linear
code `TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)` via `edgeVecEquiv`. -/
def IsLinearGraphCode (n : ℕ) (𝒞 : Finset (SimpleGraph (Fin n))) : Prop :=
  ∃ C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n), 𝒞 = codeGraphs C

theorem isLinearGraphCode_codeGraphs {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    IsLinearGraphCode n (codeGraphs C) :=
  ⟨C, rfl⟩

theorem isLinearGraphCode_iff_symmDiff {n : ℕ} (𝒞 : Finset (SimpleGraph (Fin n))) :
    IsLinearGraphCode n 𝒞 ↔ ⊥ ∈ 𝒞 ∧ ∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, G ∆ G' ∈ 𝒞 := by
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨(mem_codeGraphs_iff C ⊥).mpr (by rw [edgeVecEquiv_bot]; exact C.zero_mem), ?_⟩
    intro G hG G' hG'
    rw [mem_codeGraphs_iff, edgeVecEquiv_symmDiff]
    exact C.add_mem ((mem_codeGraphs_iff C G).mp hG) ((mem_codeGraphs_iff C G').mp hG')
  · rintro ⟨hbot, hclosed⟩
    let S : AddSubgroup (NonDiagEdge n → ZMod 2) :=
      { carrier := {v | (edgeVecEquiv n).symm v ∈ 𝒞}
        zero_mem' := by simpa using hbot
        add_mem' := fun {u v} hu hv ↦ by
          change (edgeVecEquiv n).symm (u + v) ∈ 𝒞
          rw [edgeVecEquiv_symm_add]
          exact hclosed _ hu _ hv
        neg_mem' := fun {u} hu ↦ by
          have hneg : -u = u := by
            ext e
            have hue := u e
            fin_cases hue <;> simp
          change (edgeVecEquiv n).symm (-u) ∈ 𝒞
          rwa [hneg] }
    let C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n) :=
      { toAddSubmonoid := S.toAddSubmonoid
        smul_mem' := fun c {v} hv ↦ by
          fin_cases c
          · change (edgeVecEquiv n).symm (0 • v) ∈ 𝒞
            rw [zero_smul]
            exact S.zero_mem'
          · change (edgeVecEquiv n).symm (1 • v) ∈ 𝒞
            rw [one_smul]
            exact hv }
    refine ⟨C, ?_⟩
    ext G
    rw [mem_codeGraphs_iff]
    change G ∈ 𝒞 ↔ (edgeVecEquiv n).symm (edgeVecEquiv n G) ∈ 𝒞
    rw [Equiv.symm_apply_apply]

theorem isCompleteBipartiteCode_codeGraphs_iff {s t n : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) :
    IsCompleteBipartiteCode s t n (codeGraphs C) ↔
      ∀ A B : Finset (Fin n), Disjoint A B → A.card = s → B.card = t →
        completeBipartiteFinsetGraph A B ∉ codeGraphs C := by
  constructor
  · intro h A B hAB hA hB hmem
    have hbot : ⊥ ∈ codeGraphs C :=
      (mem_codeGraphs_iff C ⊥).mpr (by rw [edgeVecEquiv_bot]; exact C.zero_mem)
    have hne : completeBipartiteFinsetGraph A B ≠ ⊥ :=
      completeBipartiteFinsetGraph_ne_bot (Finset.card_pos.mp (by omega))
        (Finset.card_pos.mp (by omega)) hAB
    have hdiff := h (completeBipartiteFinsetGraph A B) hmem ⊥ hbot hne A B hAB hA hB
    rw [symmDiff_bot] at hdiff
    exact hdiff rfl
  · intro h G hG G' hG' hne A B hAB hA hB heq
    have hdiff_mem : G ∆ G' ∈ codeGraphs C := by
      rw [mem_codeGraphs_iff, edgeVecEquiv_symmDiff]
      exact C.add_mem ((mem_codeGraphs_iff C G).mp hG) ((mem_codeGraphs_iff C G').mp hG')
    rw [heq] at hdiff_mem
    exact h A B hAB hA hB hdiff_mem

/-! ### 4. Maximum Sizes, Densities, and Minimum Linear Codimension -/

/-- The finite collection of all `K_{s,t}`-codes on `Fin n`. Always nonempty (`{⊥}` belongs). -/
private noncomputable def allCompleteBipartiteCodes (s t n : ℕ) :
    Finset (Finset (SimpleGraph (Fin n))) := by
  classical
  exact Finset.univ.filter (IsCompleteBipartiteCode s t n)

private lemma singleton_bot_mem_allCompleteBipartiteCodes (s t n : ℕ) :
    ({⊥} : Finset (SimpleGraph (Fin n))) ∈ allCompleteBipartiteCodes s t n := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCompleteBipartiteCode_singleton s t n ⊥⟩

/-- The finite collection of all binary linear `K_{s,t}`-codes on `Fin n`. Always nonempty
(`{⊥}` belongs). -/
private noncomputable def allLinearGraphCodes (s t n : ℕ) :
    Finset (Finset (SimpleGraph (Fin n))) := by
  classical
  exact Finset.univ.filter (fun 𝒞 ↦ IsLinearGraphCode n 𝒞 ∧ IsCompleteBipartiteCode s t n 𝒞)

private lemma singleton_bot_mem_allLinearGraphCodes (s t n : ℕ) :
    ({⊥} : Finset (SimpleGraph (Fin n))) ∈ allLinearGraphCodes s t n := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, isCompleteBipartiteCode_singleton s t n ⊥⟩
  refine ⟨⊥, ?_⟩
  ext G
  rw [Finset.mem_singleton, mem_codeGraphs_iff, Submodule.mem_bot]
  exact ⟨fun h ↦ h ▸ edgeVecEquiv_bot n,
    fun h ↦ (edgeVecEquiv n).injective (h.trans (edgeVecEquiv_bot n).symm)⟩

/-- Maximum cardinality of a `K_{s,t}`-code on `Fin n`. -/
noncomputable def maxGraphCodeSize (s t n : ℕ) : ℕ :=
  (allCompleteBipartiteCodes s t n).sup Finset.card

/-- Maximum cardinality of a binary linear `K_{s,t}`-code on `Fin n`. -/
noncomputable def maxLinearGraphCodeSize (s t n : ℕ) : ℕ :=
  (allLinearGraphCodes s t n).sup Finset.card

/-- Maximum density `d_{K_{s,t}}(n)` of a `K_{s,t}`-code on `Fin n`. -/
noncomputable def graphCodeDensity (s t n : ℕ) : ℝ :=
  (maxGraphCodeSize s t n : ℝ) / (2 ^ (n.choose 2) : ℝ)

/-- Maximum density `d^{lin}_{K_{s,t}}(n)` of a binary linear `K_{s,t}`-code on `Fin n`. -/
noncomputable def linearGraphCodeDensity (s t n : ℕ) : ℝ :=
  (maxLinearGraphCodeSize s t n : ℝ) / (2 ^ (n.choose 2) : ℝ)

/-- Minimum codimension `r_{s,t}(n)` of a binary linear `K_{s,t}`-code on `Fin n`. -/
noncomputable def minLinearCodimension (s t n : ℕ) : ℕ :=
  n.choose 2 - Nat.log 2 (maxLinearGraphCodeSize s t n)

theorem exists_maxGraphCode (s t n : ℕ) :
    ∃ 𝒞 : Finset (SimpleGraph (Fin n)),
      IsCompleteBipartiteCode s t n 𝒞 ∧ 𝒞.card = maxGraphCodeSize s t n := by
  classical
  have hne : (allCompleteBipartiteCodes s t n).Nonempty :=
    ⟨{⊥}, singleton_bot_mem_allCompleteBipartiteCodes s t n⟩
  obtain ⟨𝒞, hmem, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨𝒞, (Finset.mem_filter.mp hmem).2, hmax.symm⟩

theorem exists_maxLinearGraphCode (s t n : ℕ) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n),
      IsCompleteBipartiteCode s t n (codeGraphs C) ∧
        (codeGraphs C).card = maxLinearGraphCodeSize s t n := by
  classical
  have hne : (allLinearGraphCodes s t n).Nonempty :=
    ⟨{⊥}, singleton_bot_mem_allLinearGraphCodes s t n⟩
  obtain ⟨𝒞, hmem, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨⟨C, rfl⟩, hcode⟩ := (Finset.mem_filter.mp hmem).2
  exact ⟨C, hcode, hmax.symm⟩

theorem card_le_maxGraphCodeSize {s t n : ℕ} {𝒞 : Finset (SimpleGraph (Fin n))}
    (h𝒞 : IsCompleteBipartiteCode s t n 𝒞) :
    𝒞.card ≤ maxGraphCodeSize s t n := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ 𝒞, h𝒞⟩)

theorem card_le_maxLinearGraphCodeSize {s t n : ℕ} {𝒞 : Finset (SimpleGraph (Fin n))}
    (hlin : IsLinearGraphCode n 𝒞) (h𝒞 : IsCompleteBipartiteCode s t n 𝒞) :
    𝒞.card ≤ maxLinearGraphCodeSize s t n := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ 𝒞, hlin, h𝒞⟩)

theorem density_le_graphCodeDensity {s t n : ℕ} {𝒞 : Finset (SimpleGraph (Fin n))}
    (h𝒞 : IsCompleteBipartiteCode s t n 𝒞) :
    (𝒞.card : ℝ) / (2 ^ (n.choose 2) : ℝ) ≤ graphCodeDensity s t n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_maxGraphCodeSize h𝒞)) (by positivity)

theorem graphCodeDensity_le_of_forall {s t n : ℕ} {M : ℝ}
    (hM : ∀ 𝒞 : Finset (SimpleGraph (Fin n)), IsCompleteBipartiteCode s t n 𝒞 →
      (𝒞.card : ℝ) ≤ M) :
    graphCodeDensity s t n ≤ M / (2 ^ (n.choose 2) : ℝ) := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_maxGraphCode s t n
  rw [graphCodeDensity, ← hcard]
  exact div_le_div_of_nonneg_right (hM 𝒞 h𝒞) (by positivity)

theorem graphCodeDensity_nonneg (s t n : ℕ) : 0 ≤ graphCodeDensity s t n := by
  rw [graphCodeDensity]
  positivity

theorem linearGraphCodeDensity_nonneg (s t n : ℕ) : 0 ≤ linearGraphCodeDensity s t n := by
  rw [linearGraphCodeDensity]
  positivity

theorem linearGraphCodeDensity_le_graphCodeDensity (s t n : ℕ) :
    linearGraphCodeDensity s t n ≤ graphCodeDensity s t n := by
  obtain ⟨C, h𝒞, hcard⟩ := exists_maxLinearGraphCode s t n
  rw [linearGraphCodeDensity, ← hcard]
  exact density_le_graphCodeDensity h𝒞

theorem graphCodeDensity_le_one (s t n : ℕ) : graphCodeDensity s t n ≤ 1 := by
  apply (graphCodeDensity_le_of_forall (M := (2 ^ (n.choose 2) : ℝ)) fun 𝒞 _ ↦ ?_).trans
  · rw [div_self (by positivity)]
  · have hle : 𝒞.card ≤ 2 ^ (n.choose 2) :=
      (Finset.card_le_univ 𝒞).trans_eq (card_simpleGraph_fin n)
    exact_mod_cast hle

theorem graphCodeDensity_comm (s t n : ℕ) :
    graphCodeDensity s t n = graphCodeDensity t s n := by
  classical
  have hall : allCompleteBipartiteCodes s t n = allCompleteBipartiteCodes t s n := by
    ext 𝒞
    simp only [allCompleteBipartiteCodes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact isCompleteBipartiteCode_comm s t n 𝒞
  simp only [graphCodeDensity, maxGraphCodeSize, hall]

theorem linearGraphCodeDensity_comm (s t n : ℕ) :
    linearGraphCodeDensity s t n = linearGraphCodeDensity t s n := by
  classical
  have hall : allLinearGraphCodes s t n = allLinearGraphCodes t s n := by
    ext 𝒞
    simp only [allLinearGraphCodes, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isCompleteBipartiteCode_comm]
  simp only [linearGraphCodeDensity, maxLinearGraphCodeSize, hall]

theorem minLinearCodimension_comm (s t n : ℕ) :
    minLinearCodimension s t n = minLinearCodimension t s n := by
  classical
  have hall : allLinearGraphCodes s t n = allLinearGraphCodes t s n := by
    ext 𝒞
    simp only [allLinearGraphCodes, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isCompleteBipartiteCode_comm]
  simp only [minLinearCodimension, maxLinearGraphCodeSize, hall]

theorem linearGraphCodeDensity_eq_inv_two_pow_minLinearCodimension (s t n : ℕ) :
    linearGraphCodeDensity s t n = (2⁻¹ : ℝ) ^ minLinearCodimension s t n := by
  obtain ⟨C, _, hcard⟩ := exists_maxLinearGraphCode s t n
  have hlog : Nat.log 2 (maxLinearGraphCodeSize s t n) = Module.finrank (ZMod 2) C := by
    rw [← hcard, card_codeGraphs_eq_pow_finrank, Nat.log_pow (by decide)]
  have hcodim : minLinearCodimension s t n = linearCodeCodim C := by
    rw [minLinearCodimension, hlog, linearCodeCodim_def]
  rw [linearGraphCodeDensity, ← hcard]
  have hcard' : (Fintype.card (SimpleGraph (Fin n)) : ℝ) = (2 ^ (n.choose 2) : ℝ) := by
    exact_mod_cast card_simpleGraph_fin n
  rw [← hcard', codeGraphs_density_eq, hcodim]

theorem exists_linearCode_minLinearCodimension (s t n : ℕ) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n),
      IsCompleteBipartiteCode s t n (codeGraphs C) ∧
        linearCodeCodim C = minLinearCodimension s t n := by
  obtain ⟨C, hC, hcard⟩ := exists_maxLinearGraphCode s t n
  refine ⟨C, hC, ?_⟩
  rw [minLinearCodimension, ← hcard, card_codeGraphs_eq_pow_finrank, Nat.log_pow (by decide),
    linearCodeCodim_def]

theorem minLinearCodimension_le_of_linearCode {s t n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)}
    (hC : IsCompleteBipartiteCode s t n (codeGraphs C)) :
    minLinearCodimension s t n ≤ linearCodeCodim C := by
  have hle : (codeGraphs C).card ≤ maxLinearGraphCodeSize s t n :=
    card_le_maxLinearGraphCodeSize (isLinearGraphCode_codeGraphs C) hC
  obtain ⟨C₀, _, hcard₀⟩ := exists_maxLinearGraphCode s t n
  rw [card_codeGraphs_eq_pow_finrank] at hle
  rw [← hcard₀, card_codeGraphs_eq_pow_finrank] at hle
  have hdim : Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) C₀ :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hmin : minLinearCodimension s t n = linearCodeCodim C₀ := by
    rw [minLinearCodimension, ← hcard₀, card_codeGraphs_eq_pow_finrank, Nat.log_pow (by decide),
      linearCodeCodim_def]
  rw [hmin, linearCodeCodim_def, linearCodeCodim_def]
  exact Nat.sub_le_sub_left hdim _

theorem minLinearCodimension_le_iff_inv_pow_le {s t n r : ℕ} :
    minLinearCodimension s t n ≤ r ↔ (2⁻¹ : ℝ) ^ r ≤ linearGraphCodeDensity s t n := by
  rw [linearGraphCodeDensity_eq_inv_two_pow_minLinearCodimension, inv_pow, inv_pow]
  have hpow : ∀ a b : ℕ, ((2 : ℝ) ^ b)⁻¹ ≤ ((2 : ℝ) ^ a)⁻¹ ↔ a ≤ b := fun a b ↦ by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.pow_le_pow_iff_right (by decide : 1 < 2))
  exact (hpow (minLinearCodimension s t n) r).symm

theorem linearGraphCodeDensity_le_inv_pow_iff {s t n r : ℕ} :
    linearGraphCodeDensity s t n ≤ (2⁻¹ : ℝ) ^ r ↔ r ≤ minLinearCodimension s t n := by
  rw [linearGraphCodeDensity_eq_inv_two_pow_minLinearCodimension, inv_pow, inv_pow,
    inv_le_inv₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.pow_le_pow_iff_right (by decide : 1 < 2))

theorem density_lt_cases {s t n : ℕ} (hlt : n < s + t) :
    graphCodeDensity s t n = 1 ∧ linearGraphCodeDensity s t n = 1 ∧
      minLinearCodimension s t n = 0 := by
  have htop : codeGraphs (⊤ : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) = Finset.univ := by
    ext G
    simp
  have hcode : IsCompleteBipartiteCode s t n
      (codeGraphs (⊤ : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n))) :=
    isCompleteBipartiteCode_of_lt hlt _
  have hcodim0 : linearCodeCodim (⊤ : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)) = 0 := by
    rw [linearCodeCodim_def, finrank_top, finrank_edgeSpace, Nat.sub_self]
  have hr : minLinearCodimension s t n = 0 :=
    Nat.eq_zero_of_le_zero ((minLinearCodimension_le_of_linearCode hcode).trans_eq hcodim0)
  have hlin1 : linearGraphCodeDensity s t n = 1 := by
    rw [linearGraphCodeDensity_eq_inv_two_pow_minLinearCodimension, hr, pow_zero]
  have hg1 : graphCodeDensity s t n = 1 :=
    le_antisymm (graphCodeDensity_le_one s t n)
      (hlin1 ▸ linearGraphCodeDensity_le_graphCodeDensity s t n)
  exact ⟨hg1, hlin1, hr⟩

end Papers.arxiv_2610_35136
