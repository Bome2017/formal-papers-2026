module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.AppendixBFacts
public import Papers.arxiv_2602_11975.MixedBounds
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Tensors and Structural Properties

Undirected loopless finite multigraphs (`FinMultigraph`), graph tensors `T_{G, n}`
(`eq:graph-tensor`), conciseness, the `k`-matching tensor (`ex:matching`, including a
counterexample at `k = 1, n = 2` to `2kn` and the sharp `3kn + k` bound plus `R(T_{H_k, n}) = n^k`),
and the graph-sum / length / sum rules (`lem:decomp`, `rem:flip`).
-/

public section

namespace Papers.arxiv_2602_11975

open Finset

/-! ### Finite loopless multigraphs -/

/-- An undirected loopless multigraph with vertex type `V` and edge type `E`. Each edge `e`
has two distinct endpoints `u e ≠ v e`; undirected isomorphism compares unordered endpoint pairs
`s(u e, v e) : Sym2 V`. -/
structure FinMultigraph (V E : Type*) where
  /-- First endpoint of each edge. -/
  u : E → V
  /-- Second endpoint of each edge. -/
  v : E → V
  /-- The graph is loopless. -/
  loopless : ∀ e : E, u e ≠ v e

/-- The unordered endpoint pair `{u e, v e}` of edge `e`. -/
@[expose] def FinMultigraph.ends {V E : Type*} (G : FinMultigraph V E) (e : E) : Sym2 V :=
  s(G.u e, G.v e)

/-- The set (as a subtype) of edges incident to vertex `x`. -/
abbrev FinMultigraph.Incident {V E : Type*} (G : FinMultigraph V E) (x : V) : Type _ :=
  {e : E // G.u e = x ∨ G.v e = x}

/-- An edge `e` is incident to its first endpoint `G.u e`. -/
@[expose] def FinMultigraph.incU {V E : Type*} (G : FinMultigraph V E) (e : E) :
    G.Incident (G.u e) :=
  ⟨e, Or.inl rfl⟩

/-- An edge `e` is incident to its second endpoint `G.v e`. -/
@[expose] def FinMultigraph.incV {V E : Type*} (G : FinMultigraph V E) (e : E) :
    G.Incident (G.v e) :=
  ⟨e, Or.inr rfl⟩

theorem FinMultigraph.incU_eq {V E : Type*} (G : FinMultigraph V E) (e : E) :
    G.incU e = ⟨e, Or.inl rfl⟩ := rfl

theorem FinMultigraph.incV_eq {V E : Type*} (G : FinMultigraph V E) (e : E) :
    G.incV e = ⟨e, Or.inr rfl⟩ := rfl

@[simp] theorem FinMultigraph.incU_val {V E : Type*} (G : FinMultigraph V E) (e : E) :
    (G.incU e).1 = e := rfl

@[simp] theorem FinMultigraph.incV_val {V E : Type*} (G : FinMultigraph V E) (e : E) :
    (G.incV e).1 = e := rfl

/-- The opposite endpoint of an edge `e` incident to `x`. -/
@[expose] def FinMultigraph.otherEnd {V E : Type*} [DecidableEq V] (G : FinMultigraph V E)
    (x : V) (e : G.Incident x) : V :=
  if G.u e.1 = x then G.v e.1 else G.u e.1

theorem FinMultigraph.otherEnd_ne {V E : Type*} [DecidableEq V] (G : FinMultigraph V E)
    (x : V) (e : G.Incident x) : G.otherEnd x e ≠ x := by
  rcases e with ⟨e, he⟩
  unfold FinMultigraph.otherEnd
  dsimp only
  split_ifs with h
  · intro hv; exact G.loopless e (h.trans hv.symm)
  · rcases he with h1 | h2
    · exact absurd h1 h
    · intro hu; exact G.loopless e (hu.trans h2.symm)

/-- The incidence proof for the opposite endpoint of `e`. -/
@[expose] def FinMultigraph.incOther {V E : Type*} [DecidableEq V] (G : FinMultigraph V E)
    (x : V) (e : G.Incident x) : G.Incident (G.otherEnd x e) :=
  ⟨e.1, by
    unfold FinMultigraph.otherEnd
    split_ifs <;> simp⟩

/-- Degree of a vertex `x` in `G`. -/
@[expose] def FinMultigraph.deg {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (x : V) : ℕ :=
  Fintype.card (G.Incident x)

theorem FinMultigraph.deg_eq_card {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (x : V) : G.deg x = Fintype.card (G.Incident x) := rfl

/-- Maximum degree `Δ(G)`. -/
@[expose] def FinMultigraph.maxDeg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) : ℕ :=
  Finset.univ.sup fun x : V => G.deg x

theorem FinMultigraph.maxDeg_eq_sup {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) : G.maxDeg = Finset.univ.sup fun x : V => G.deg x := rfl

/-- Graph sum `G + H` on a shared vertex set `V`: disjoint union of edge sets. -/
@[expose, simps u v] def FinMultigraph.add {V E₁ E₂ : Type*}
    (G : FinMultigraph V E₁) (H : FinMultigraph V E₂) : FinMultigraph V (E₁ ⊕ E₂) where
  u := Sum.elim G.u H.u
  v := Sum.elim G.v H.v
  loopless e := by cases e with | inl e => exact G.loopless e | inr e => exact H.loopless e

/-- Scalar multiple `k • G`: `k` parallel copies of every edge of `G`. -/
@[expose, simps u v] def FinMultigraph.smul {V E : Type*} (k : ℕ) (G : FinMultigraph V E) :
    FinMultigraph V (Fin k × E) where
  u p := G.u p.2
  v p := G.v p.2
  loopless p := G.loopless p.2

/-- Indexed sum `∑ i, G i` of multigraphs on a shared vertex set `V`. -/
@[expose, simps u v] def FinMultigraph.sum {V ι : Type*} {E : ι → Type*}
    (G : ∀ i : ι, FinMultigraph V (E i)) : FinMultigraph V (Σ i, E i) where
  u p := (G p.1).u p.2
  v p := (G p.1).v p.2
  loopless p := (G p.1).loopless p.2

/-- Embed a multigraph on vertex set `V₁` into a larger vertex set `V₂` via `f : V₁ ↪ V₂`,
adding isolated vertices outside the range of `f`. -/
@[expose, simps u v] def FinMultigraph.embed {V₁ V₂ E : Type*} (f : V₁ ↪ V₂)
  (G : FinMultigraph V₁ E) :
    FinMultigraph V₂ E where
  u e := f (G.u e)
  v e := f (G.v e)
  loopless e h := G.loopless e (f.injective h)

/-- Complete graph `K_d` on `Fin d`. -/
@[expose, simps u v] def FinMultigraph.completeGraph (d : ℕ) :
    FinMultigraph (Fin d) {p : Fin d × Fin d // p.1 < p.2} where
  u e := e.1.1
  v e := e.1.2
  loopless e := ne_of_lt e.2

/-- Star graph `S_d(c)` on `Fin d` with unique center `c` of degree `d - 1`. -/
@[expose, simps u v] def FinMultigraph.starGraph (d : ℕ) (c : Fin d) :
    FinMultigraph (Fin d) {x : Fin d // x ≠ c} where
  u _ := c
  v e := e.1
  loopless e := e.2.symm

/-- `k`-matching graph `H_k` on `Fin k × Bool` with `k` disjoint edges `((i, false), (i, true))`. -/
@[expose, simps u v] def FinMultigraph.matchingGraph (k : ℕ) : FinMultigraph (Fin k × Bool)
  (Fin k) where
  u i := (i, false)
  v i := (i, true)
  loopless i := by simp

/-- Path graph `P_k` on `Fin (k + 1)` with `k` edges `(i, i + 1)`. -/
@[expose] def FinMultigraph.pathGraph (k : ℕ) : FinMultigraph (Fin (k + 1)) (Fin k) where
  u i := i.castSucc
  v i := i.succ
  loopless _ := ne_of_lt Fin.castSucc_lt_succ

/-- Undirected multigraph isomorphism `G ≅ H`. -/
@[expose] def FinMultigraph.IsIso {V₁ E₁ V₂ E₂ : Type*}
    (G : FinMultigraph V₁ E₁) (H : FinMultigraph V₂ E₂) : Prop :=
  ∃ (φ : V₁ ≃ V₂) (ψ : E₁ ≃ E₂), ∀ e : E₁, s(φ (G.u e), φ (G.v e)) = s(H.u (ψ e), H.v (ψ e))

theorem FinMultigraph.IsIso.refl {V E : Type*} (G : FinMultigraph V E) : G.IsIso G :=
  ⟨Equiv.refl V, Equiv.refl E, fun _ => rfl⟩

theorem FinMultigraph.IsIso.symm {V₁ E₁ V₂ E₂ : Type*}
    {G : FinMultigraph V₁ E₁} {H : FinMultigraph V₂ E₂} (h : G.IsIso H) : H.IsIso G := by
  rcases h with ⟨φ, ψ, hE⟩
  refine ⟨φ.symm, ψ.symm, fun e => ?_⟩
  have h1 := hE (ψ.symm e)
  rw [Equiv.apply_symm_apply] at h1
  rcases Sym2.eq_iff.mp h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [← hu, ← hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rw [← hu, ← hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Sym2.eq_swap]

theorem FinMultigraph.IsIso.trans {V₁ E₁ V₂ E₂ V₃ E₃ : Type*}
    {G₁ : FinMultigraph V₁ E₁} {G₂ : FinMultigraph V₂ E₂} {G₃ : FinMultigraph V₃ E₃}
    (h12 : G₁.IsIso G₂) (h23 : G₂.IsIso G₃) : G₁.IsIso G₃ := by
  rcases h12 with ⟨φ₁, ψ₁, hE₁⟩
  rcases h23 with ⟨φ₂, ψ₂, hE₂⟩
  refine ⟨φ₁.trans φ₂, ψ₁.trans ψ₂, fun e => ?_⟩
  simp only [Equiv.trans_apply]
  rcases Sym2.eq_iff.mp (hE₁ e) with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv]; exact hE₂ (ψ₁ e)
  · rw [hu, hv, Sym2.eq_swap]; exact hE₂ (ψ₁ e)

/-- `H` embeds as a subgraph of `G`: injective maps on vertices and edges preserving unordered
endpoints. -/
@[expose] def FinMultigraph.IsSubgraph {V₁ E₁ V₂ E₂ : Type*}
    (H : FinMultigraph V₁ E₁) (G : FinMultigraph V₂ E₂) : Prop :=
  ∃ (φ : V₁ ↪ V₂) (ψ : E₁ ↪ E₂), ∀ e : E₁, s(φ (H.u e), φ (H.v e)) = s(G.u (ψ e), G.v (ψ e))

/-- One-step subdivision of edge `e₀` in `G`: replaces `e₀` between `u e₀` and `v e₀` by a new
vertex `none` and two new edges `(u e₀, none)` and `(v e₀, none)`. -/
@[expose, simps u v] def FinMultigraph.subdivideOne {V E : Type*} (G : FinMultigraph V E) (e₀ : E) :
    FinMultigraph (Option V) ({e : E // e ≠ e₀} ⊕ Bool) where
  u e := match e with
    | .inl e' => some (G.u e'.1)
    | .inr false => some (G.u e₀)
    | .inr true => some (G.v e₀)
  v e := match e with
    | .inl e' => some (G.v e'.1)
    | .inr _ => none
  loopless e := by
    cases e with
    | inl e' => exact fun h => G.loopless e'.1 (Option.some.inj h)
    | inr b => cases b <;> simp

/-- `G` is a subdivision of `H` (`H` can be transformed into a graph isomorphic to `G` by
repeatedly subdividing edges zero or more times). -/
inductive FinMultigraph.IsSubdivision :
    ∀ {V₁ E₁ V₂ E₂ : Type} (_H : FinMultigraph V₁ E₁) (_G : FinMultigraph V₂ E₂), Prop
  | of_iso {V₁ E₁ V₂ E₂ : Type} {H : FinMultigraph V₁ E₁} {G : FinMultigraph V₂ E₂} :
      H.IsIso G → FinMultigraph.IsSubdivision H G
  | step {V₁ E₁ V₂ E₂ V₃ E₃ : Type} {H : FinMultigraph V₁ E₁} {K : FinMultigraph V₂ E₂}
      {G : FinMultigraph V₃ E₃} (e₀ : E₂) :
      FinMultigraph.IsSubdivision H K → (K.subdivideOne e₀).IsIso G →
        FinMultigraph.IsSubdivision H G

/-- `H` is a topological subgraph of `G` if some subdivision of `H` is a subgraph of `G`. -/
@[expose] def FinMultigraph.IsTopSubgraph {V₁ E₁ V₂ E₂ : Type}
    (H : FinMultigraph V₁ E₁) (G : FinMultigraph V₂ E₂) : Prop :=
  ∃ (V' E' : Type) (K : FinMultigraph V' E'), H.IsSubdivision K ∧ K.IsSubgraph G

/-- Edges of `G` with at least one endpoint in `U`. -/
@[expose] def FinMultigraph.incEdges {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (U : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.u e ∈ U ∨ G.v e ∈ U

theorem FinMultigraph.incEdges_eq_filter {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (U : Finset V) :
    G.incEdges U = Finset.univ.filter fun e => G.u e ∈ U ∨ G.v e ∈ U := rfl

/-- Edges of `G` with both endpoints in `U` (edges of `G[U]`). -/
@[expose] def FinMultigraph.innerEdges {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (U : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.u e ∈ U ∧ G.v e ∈ U

theorem FinMultigraph.innerEdges_eq_filter {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (U : Finset V) :
    G.innerEdges U = Finset.univ.filter fun e => G.u e ∈ U ∧ G.v e ∈ U := rfl

/-- Edges of `G` with exactly one endpoint in `U` (leaving `U`). -/
@[expose] def FinMultigraph.cutEdges {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (U : Finset V) : Finset E :=
  Finset.univ.filter fun e => (G.u e ∈ U ∧ G.v e ∉ U) ∨ (G.u e ∉ U ∧ G.v e ∈ U)

theorem FinMultigraph.cutEdges_eq_filter {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (U : Finset V) :
    G.cutEdges U =
      Finset.univ.filter fun e => (G.u e ∈ U ∧ G.v e ∉ U) ∨ (G.u e ∉ U ∧ G.v e ∈ U) := rfl

/-- Number of edges incident to `U`: `a(U) = ∑_{u ∈ U} deg_G(u) - |E(G[U])| = |incEdges G U|`. -/
theorem FinMultigraph.card_incEdges_eq_sum_deg_sub {V E : Type*} [DecidableEq V]
    [Fintype E] (G : FinMultigraph V E) (U : Finset V) :
    (G.incEdges U).card = (∑ u ∈ U, G.deg u) - (G.innerEdges U).card := by
  have hsum : ∑ u ∈ U, G.deg u = (G.incEdges U).card + (G.innerEdges U).card := by
    have hdeg : ∀ u : V, G.deg u =
        ∑ e : E, if G.u e = u ∨ G.v e = u then 1 else 0 := fun u => by
      simp only [FinMultigraph.deg, Fintype.card_subtype, Finset.card_filter]
    have hinc : (G.incEdges U).card =
        ∑ e : E, if G.u e ∈ U ∨ G.v e ∈ U then 1 else 0 := by
      simp only [FinMultigraph.incEdges, Finset.card_filter]
    have hinner : (G.innerEdges U).card =
        ∑ e : E, if G.u e ∈ U ∧ G.v e ∈ U then 1 else 0 := by
      simp only [FinMultigraph.innerEdges, Finset.card_filter]
    simp_rw [hdeg]
    rw [Finset.sum_comm, hinc, hinner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne : G.u e ≠ G.v e := G.loopless e
    by_cases hu : G.u e ∈ U <;> by_cases hv : G.v e ∈ U
    · have hfilt : (U.filter fun u => G.u e = u ∨ G.v e = u) = {G.u e, G.v e} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨hu, Or.inl rfl⟩
          · exact ⟨hv, Or.inr rfl⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
      simp [hu, hv]
    · have hfilt : (U.filter fun u => G.u e = u ∨ G.v e = u) = {G.u e} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨huU, rfl | rfl⟩
          · rfl
          · exact absurd huU hv
        · rintro rfl; exact ⟨hu, Or.inl rfl⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
      simp [hu, hv]
    · have hfilt : (U.filter fun u => G.u e = u ∨ G.v e = u) = {G.v e} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨huU, rfl | rfl⟩
          · exact absurd huU hu
          · rfl
        · rintro rfl; exact ⟨hv, Or.inr rfl⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
      simp [hu, hv]
    · have hfilt : (U.filter fun u => G.u e = u ∨ G.v e = u) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_or]
        intro huU; constructor <;> rintro rfl
        · exact hu huU
        · exact hv huU
      rw [← Finset.sum_filter, hfilt, Finset.sum_empty]
      simp [hu, hv]
  omega

/-- Contraction `G / U`: replaces `U` by a single vertex `none`, retaining all vertices outside `U`
as `some ⟨x, hx⟩` and all edges not wholly inside `U`. -/
@[expose, simps u v] def FinMultigraph.contract {V E : Type*} [DecidableEq V]
    (G : FinMultigraph V E) (U : Finset V) :
    FinMultigraph (Option {x : V // x ∉ U}) {e : E // ¬ (G.u e ∈ U ∧ G.v e ∈ U)} where
  u e := if h : G.u e.1 ∈ U then none else some ⟨G.u e.1, h⟩
  v e := if h : G.v e.1 ∈ U then none else some ⟨G.v e.1, h⟩
  loopless e := by
    split_ifs with hu hv
    · exact absurd ⟨hu, hv⟩ e.2
    · simp
    · simp
    · intro h
      have h' := congrArg Subtype.val (Option.some.inj h)
      exact G.loopless e.1 h'

/-! ### Graph tensors and polynomial identity (`eq:graph-tensor`) -/

/-- The graph tensor `T_{G, n}` (`eq:graph-tensor`): mode `x : V` has basis `G.Incident x → Fin n`,
and entry `1` at `a` iff every edge `e` receives equal colors at its two endpoints `u e` and `v e`,
and `0` otherwise. -/
@[expose] def graphTensor (F : Type*) [Semiring F] {V E : Type*} [Fintype E]
    (G : FinMultigraph V E) (n : ℕ) : Tensor F (fun x : V => G.Incident x → Fin n) :=
  fun a => if ∀ e : E, a (G.u e) (G.incU e) = a (G.v e) (G.incV e) then 1 else 0

theorem graphTensor_apply (F : Type*) [Semiring F] {V E : Type*} [Fintype E]
    (G : FinMultigraph V E) (n : ℕ) (a : ∀ x : V, G.Incident x → Fin n) :
    graphTensor F G n a =
      if ∀ e : E, a (G.u e) (G.incU e) = a (G.v e) (G.incV e) then 1 else 0 := rfl

/-- Polynomial identity `eq:graph-tensor`:
`T_{G, n} = ∑_{f : E → Fin n} ∏_{v : V} x^{(v)}_{f|_{I(v)}}`. -/
theorem toMvPolynomial_graphTensor (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : FinMultigraph V E) (n : ℕ) :
    (graphTensor F G n).toMvPolynomial =
      ∑ f : E → Fin n, ∏ x : V, MvPolynomial.X (⟨x, fun e : G.Incident x => f e.1⟩ :
        Σ x : V, G.Incident x → Fin n) := by
  simp only [Tensor.toMvPolynomial_eq_sum, graphTensor_apply]
  let valid : Finset (∀ x : V, G.Incident x → Fin n) :=
    Finset.univ.filter fun a => ∀ e : E, a (G.u e) (G.incU e) = a (G.v e) (G.incV e)
  have hfilter :
      (∑ a : (∀ x : V, G.Incident x → Fin n),
        MvPolynomial.C
            (if ∀ e : E, a (G.u e) (G.incU e) = a (G.v e) (G.incV e) then (1 : F) else 0) *
          ∏ x : V, MvPolynomial.X (⟨x, a x⟩ : Σ x : V, G.Incident x → Fin n)) =
      ∑ a ∈ valid, ∏ x : V, MvPolynomial.X (⟨x, a x⟩ : Σ x : V, G.Incident x → Fin n) := by
    rw [← Finset.sum_subset (Finset.subset_univ valid)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have h := (Finset.mem_filter.mp ha).2
      simp [h]
    · intro a _ ha
      have h : ¬ ∀ e : E, a (G.u e) (G.incU e) = a (G.v e) (G.incV e) := fun h' =>
        ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h'⟩)
      simp [h]
  rw [hfilter]
  refine (Finset.sum_bij (fun (f : E → Fin n) _ => fun x (e : G.Incident x) => f e.1)
    (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩)
    (fun f₁ _ f₂ _ h => by
      funext e
      exact congrFun (congrFun h (G.u e)) (G.incU e))
    (fun a ha => ?_)
    (fun _ _ => rfl)).symm
  have hvalid := (Finset.mem_filter.mp ha).2
  refine ⟨fun e => a (G.u e) (G.incU e), Finset.mem_univ _, ?_⟩
  funext x e
  rcases e with ⟨e, rfl | rfl⟩
  · rfl
  · exact hvalid e

/-- Every graph tensor `T_{G, n}` with `1 ≤ n` over a field is concise (`main.tex:571`). -/
theorem graphTensor_isConcise {F : Type*} [Field F] {V E : Type*}
    [DecidableEq V] [Fintype E] (G : FinMultigraph V E) {n : ℕ} (hn : 1 ≤ n) :
    (graphTensor F G n).IsConcise := by
  classical
  intro x
  rw [linearIndependent_iff']
  intro s c hsum g hg
  let d0 : Fin n := ⟨0, hn⟩
  let f : E → Fin n := fun e =>
    if h : G.u e = x ∨ G.v e = x then g ⟨e, h⟩ else d0
  let rest : ∀ y : {y : V // y ≠ x}, G.Incident y.1 → Fin n :=
    fun _ e => f e.1
  have hval := congrFun hsum rest
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have heval : ∀ g' : G.Incident x → Fin n,
      (graphTensor F G n).flattening x g' rest = if g' = g then 1 else 0 := by
    intro g'
    simp only [Tensor.flattening_apply, graphTensor_apply]
    have hiff :
        (∀ e : E,
          (if h : G.u e = x then h ▸ g' else rest ⟨G.u e, h⟩) (G.incU e) =
          (if h : G.v e = x then h ▸ g' else rest ⟨G.v e, h⟩) (G.incV e)) ↔ g' = g := by
      constructor
      · intro hall
        funext e
        have he := hall e.1
        rcases e with ⟨e, hu | hv⟩
        · have hv_ne : G.v e ≠ x := by rw [← hu]; exact (G.loopless e).symm
          simp only [hu, hv_ne, ↓reduceDIte, rest, FinMultigraph.incV, f] at he
          have hlhs : ((hu ▸ g' : G.Incident (G.u e) → Fin n) (G.incU e)) = g' ⟨e, Or.inl hu⟩ := by
            subst hu; rfl
          rw [hlhs] at he
          exact he
        · have hu_ne : G.u e ≠ x := by rw [← hv]; exact G.loopless e
          simp only [hv, hu_ne, ↓reduceDIte, rest, FinMultigraph.incU, f] at he
          have hrhs : ((hv ▸ g' : G.Incident (G.v e) → Fin n) (G.incV e)) = g' ⟨e, Or.inr hv⟩ := by
            subst hv; rfl
          rw [hrhs] at he
          exact he.symm
      · rintro rfl e
        by_cases hu : G.u e = x
        · have hv_ne : G.v e ≠ x := by rw [← hu]; exact (G.loopless e).symm
          simp only [hu, hv_ne, ↓reduceDIte, rest, FinMultigraph.incV, f]
          subst hu; rfl
        · by_cases hv : G.v e = x
          · simp only [hu, hv, ↓reduceDIte, rest, FinMultigraph.incU, f]
            subst hv; rfl
          · simp only [hu, hv, ↓reduceDIte, rest, FinMultigraph.incU, FinMultigraph.incV]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  simp_rw [heval] at hval
  rw [Finset.sum_eq_single g] at hval
  · simpa using hval
  · intro g' _ hne; simp [hne]
  · intro hnot; exact absurd hg hnot

/-! ### Example 3.3 (`ex:matching`): The `k`-matching tensor `T_{H_k, n}` -/

/-- Counterexample to the literal bound `C(T_{H_k, n}) ≤ 2kn` in Example 3.3 (`ex:matching`,
`main.tex:588`): for `k = 1, n = 2`, `T_{H_1, 2} = x_0 y_0 + x_1 y_1` has `4` essential variables
and total degree `2`, hence `C(T_{H_1, 2}) ≥ 5 > 4 = 2 · 1 · 2`. -/
theorem ex_matching_counterexample :
    2 * 1 * 2 < circuitComplexity (graphTensor ℚ (FinMultigraph.matchingGraph 1) 2) := by
  let H := FinMultigraph.matchingGraph 1
  let T := graphTensor ℚ H 2
  have hcard : Fintype.card (Σ x : Fin 1 × Bool, H.Incident x → Fin 2) = 4 := by
    have hdeg : ∀ x : Fin 1 × Bool, Fintype.card (H.Incident x) = 1 := by
      intro ⟨i, b⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      refine Fintype.card_eq_one_iff.mpr ⟨⟨0, by cases b <;> simp [H, FinMultigraph.matchingGraph]⟩,
        fun ⟨e, _⟩ => Subtype.ext (Subsingleton.elim e 0)⟩
    simp [Fintype.card_sigma, hdeg]
  have hconc : T.IsConcise := graphTensor_isConcise H (by omega)
  have hall_ess : ∀ v ∈ (Finset.univ : Finset (Σ x : Fin 1 × Bool, H.Incident x → Fin 2)),
      IsEssentialVar T.toMvPolynomial v := fun v _ =>
    isEssentialVar_of_isConcise hconc v.1 v.2
  have hdeg2 : ¬ T.toMvPolynomial.totalDegree ≤ 1 := by
    let a : ∀ x : Fin 1 × Bool, H.Incident x → Fin 2 := fun _ _ => 0
    have ha_ne : T a ≠ 0 := by simp [T, graphTensor, a]
    have hcoeff : T.toMvPolynomial.coeff (setMultilinearMonomial a) ≠ 0 := by
      rw [Tensor.coeff_toMvPolynomial]; exact ha_ne
    have hle : (setMultilinearMonomial a).sum (fun _ k => k) ≤ T.toMvPolynomial.totalDegree :=
      Finset.le_sup (f := fun s => s.sum fun _ k => k) (MvPolynomial.mem_support_iff.mpr hcoeff)
    have hsum : (setMultilinearMonomial a).sum (fun _ k => k) = 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma]
      simp [setMultilinearMonomial_apply]
    omega
  have hNotMono : ∀ (m : (Σ x : Fin 1 × Bool, H.Incident x → Fin 2) →₀ ℕ) (c : ℚ),
      T.toMvPolynomial ≠ MvPolynomial.monomial m c := by
    intro m c hEq
    let a0 : ∀ x : Fin 1 × Bool, H.Incident x → Fin 2 := fun _ _ => 0
    let a1 : ∀ x : Fin 1 × Bool, H.Incident x → Fin 2 := fun _ _ => 1
    have h0 : T.toMvPolynomial.coeff (setMultilinearMonomial a0) = 1 := by
      rw [Tensor.coeff_toMvPolynomial]; simp [T, graphTensor, a0]
    have h1 : T.toMvPolynomial.coeff (setMultilinearMonomial a1) = 1 := by
      rw [Tensor.coeff_toMvPolynomial]; simp [T, graphTensor, a1]
    have hne : setMultilinearMonomial a0 ≠ setMultilinearMonomial a1 := fun h => by
      have ha := setMultilinearMonomial_injective h
      have h01 := congrFun (congrFun ha (0, false)) ⟨0, Or.inl rfl⟩
      simp [a0, a1] at h01
    rw [hEq, MvPolynomial.coeff_monomial] at h0 h1
    by_cases hm : m = setMultilinearMonomial a0
    · subst hm; simp [hne] at h1
    · simp [hm] at h0
  have h5 := card_add_one_le_polyCircuitComplexity (P := T.toMvPolynomial)
    Finset.univ hall_ess hdeg2 hNotMono
  simp only [Finset.card_univ, hcard] at h5
  change 4 < polyCircuitComplexity T.toMvPolynomial
  omega

/-- Sharp circuit upper bound for the `k`-matching tensor (`ex:matching`):
`C(T_{H_k, n}) ≤ 3kn + k` (and `≤ 4kn` for `n ≥ 1`, since `H_k` has `2k` vertices). -/
theorem ex_matching_circuit_bound (F : Type*) [CommSemiring F] (k n : ℕ) :
    circuitComplexity (graphTensor F (FinMultigraph.matchingGraph k) n) ≤ 3 * k * n + k := by
  let H := FinMultigraph.matchingGraph k
  let σ := Σ x : Fin k × Bool, H.Incident x → Fin n
  -- Build a DAG computing `S_i = ∑_{j : Fin n} X (i, false, j) * X (i, true, j)` for each `i`.
  have hpair : ∀ i : Fin k,
      ∃ (Di : ArithDAG F σ) (oi : Fin Di.numGates),
        Di.size ≤ 3 * n ∧
        Di.evalGate oi =
          ∑ j : Fin n,
            MvPolynomial.X (⟨(i, false), fun _ => j⟩ : σ) *
              MvPolynomial.X (⟨(i, true), fun _ => j⟩ : σ) := by
    intro i
    let D : ArithDAG F σ :=
      { numGates := 3 * n + 1
        gates := fun g =>
          if h1 : g.1 < n then
            .input ⟨(i, false), fun _ => ⟨g.1, h1⟩⟩
          else if h2 : g.1 < 2 * n then
            .input ⟨(i, true), fun _ => ⟨g.1 - n, by omega⟩⟩
          else if h3 : g.1 < 3 * n then
            .mul [(⟨g.1 - 2 * n, by omega⟩, (1 : F)), (⟨g.1 - n, by omega⟩, (1 : F))]
          else
            .add ((Finset.univ : Finset (Fin n)).toList.map fun j =>
              (⟨2 * n + j.1, by have := j.2; have := g.2; omega⟩, (1 : F))) }
    have hDng : D.numGates = 3 * n + 1 := rfl
    refine ⟨D, ⟨3 * n, by omega⟩, ?_, ?_⟩
    · have hsz : D.size = 3 * n := by
        simp only [ArithDAG.size_eq_sum]
        have hpart : ∀ g : Fin (3 * n + 1), (D.gates g).wireCount =
            if g.1 < 2 * n then 0 else if g.1 < 3 * n then 2 else n := by
          intro g
          dsimp only [D]
          split_ifs <;> simp <;> omega
        simp_rw [hpart]
        rw [Fin.sum_univ_castSucc]
        have hlast : (if (Fin.last (3 * n)).1 < 2 * n then 0
            else if (Fin.last (3 * n)).1 < 3 * n then 2 else n) = n := by
          have ha : ¬ 3 * n < 2 * n := by omega
          simp [ha]
        rw [hlast]
        have hhead : (∑ x : Fin (3 * n),
            if x.castSucc.1 < 2 * n then 0 else if x.castSucc.1 < 3 * n then 2 else n) =
            2 * n := by
          have h1 : (∑ x : Fin (3 * n),
              if x.1 < 2 * n then 0 else 2) = 2 * n := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
            have hcard : (Finset.univ.filter fun x : Fin (3 * n) => ¬ x.1 < 2 * n).card = n := by
              have hbij : (Finset.univ.filter fun x : Fin (3 * n) => ¬ x.1 < 2 * n) =
                  Finset.univ.image (fun j : Fin n =>
                    (⟨2 * n + j.1, by have := j.2; omega⟩ : Fin (3 * n))) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro h
                  refine ⟨⟨x.1 - 2 * n, by have := x.2; omega⟩, ?_⟩
                  exact Fin.ext (by dsimp; omega)
                · rintro ⟨j, rfl⟩; dsimp; omega
              rw [hbij, Finset.card_image_of_injective]
              · simp
              · intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            rw [hcard]; ring
          simpa [Fin.val_castSucc] using h1
        rw [hhead]; ring
      exact hsz.le
    · have h1 : ∀ j : Fin n, D.evalGate ⟨j.1, by rw [hDng]; have := j.2; omega⟩ =
          MvPolynomial.X (⟨(i, false), fun _ => j⟩ : σ) := fun j =>
        ArithDAG.evalGate_input D _ (by simp [D, j.2])
      have h2 : ∀ j : Fin n, D.evalGate ⟨n + j.1, by rw [hDng]; have := j.2; omega⟩ =
          MvPolynomial.X (⟨(i, true), fun _ => j⟩ : σ) := fun j =>
        ArithDAG.evalGate_input D _ (by
          have ha : ¬ n + j.1 < n := by omega
          have hb : n + j.1 < 2 * n := by have := j.2; omega
          simp [D, ha, hb])
      have h3 : ∀ j : Fin n, D.evalGate ⟨2 * n + j.1, by rw [hDng]; have := j.2; omega⟩ =
          MvPolynomial.X (⟨(i, false), fun _ => j⟩ : σ) *
            MvPolynomial.X (⟨(i, true), fun _ => j⟩ : σ) := by
        intro j
        have ha : ¬ 2 * n + j.1 < n := by omega
        have hb : ¬ 2 * n + j.1 < 2 * n := by omega
        have hc : 2 * n + j.1 < 3 * n := by have := j.2; omega
        have hgj : D.gates ⟨2 * n + j.1, by rw [hDng]; omega⟩ =
            .mul [(⟨j.1, by dsimp; have := j.2; omega⟩, (1 : F)),
              (⟨n + j.1, by dsimp; have := j.2; omega⟩, (1 : F))] := by
          simp only [D, ha, hb, hc, ↓reduceDIte]
          congr 1; simp [show 2 * n + j.1 - 2 * n = j.1 by omega,
            show 2 * n + j.1 - n = n + j.1 by omega]
        rw [ArithDAG.evalGate_mul D _ hgj]
        simp only [List.map_cons, List.map_nil, map_one, one_mul, List.prod_cons, List.prod_nil,
          mul_one]
        exact congrArg₂ (· * ·) (h1 j) (h2 j)
      have hgLast : D.gates ⟨3 * n, by rw [hDng]; omega⟩ =
          .add ((Finset.univ : Finset (Fin n)).toList.map fun j =>
            (⟨2 * n + j.1, by dsimp; have := j.2; omega⟩, (1 : F))) := by
        have ha : ¬ 3 * n < n := by omega
        have hb : ¬ 3 * n < 2 * n := by omega
        simp [D, ha, hb]
      rw [ArithDAG.evalGate_add D _ hgLast, List.map_map]
      have hsumToList : ∀ g : Fin n → MvPolynomial σ F,
          ((Finset.univ : Finset (Fin n)).toList.map g).sum = ∑ j : Fin n, g j := fun g => by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      dsimp only [Function.comp_def]
      rw [hsumToList]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_one, one_mul]
      exact h3 j
  -- Combine the `k` pair DAGs by induction on `S : Finset (Fin k)`.
  have hall : ∀ S : Finset (Fin k),
      ∃ (DS : ArithDAG F σ) (outS : ∀ i ∈ S, Fin DS.numGates),
        DS.size ≤ S.card * (3 * n) ∧
        ∀ i (hi : i ∈ S), DS.evalGate (outS i hi) =
          ∑ j : Fin n,
            MvPolynomial.X (⟨(i, false), fun _ => j⟩ : σ) *
              MvPolynomial.X (⟨(i, true), fun _ => j⟩ : σ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨{ numGates := 0, gates := fun g => Fin.elim0 g },
        fun _ hi => False.elim (Finset.notMem_empty _ hi), by simp [ArithDAG.size_eq_sum],
        fun _ hi => False.elim (Finset.notMem_empty _ hi)⟩
    | @insert a S ha ih =>
      rcases ih with ⟨DS, outS, hszS, hevS⟩
      rcases hpair a with ⟨Da, oa, hsza, heva⟩
      refine ⟨DS.append Da, fun i hi =>
        if hia : i = a then
          ⟨DS.numGates + oa.1, Nat.add_lt_add_left oa.2 DS.numGates⟩
        else
          ⟨(outS i ((Finset.mem_insert.mp hi).resolve_left hia)).1,
            Nat.lt_add_right Da.numGates (outS i _).2⟩, ?_, ?_⟩
      · rw [ArithDAG.size_append, Finset.card_insert_of_notMem ha]
        calc DS.size + Da.size ≤ S.card * (3 * n) + 3 * n := Nat.add_le_add hszS hsza
          _ = (S.card + 1) * (3 * n) := by ring
      · intro i hi
        by_cases hia : i = a
        · subst hia
          simp only [↓reduceDIte]
          exact (ArithDAG.evalGate_append_right DS Da oa).trans heva
        · simp only [hia, ↓reduceDIte]
          exact (ArithDAG.evalGate_append_left DS Da _).trans (hevS i _)
  rcases hall Finset.univ with ⟨D, outD, hDsz, hDev⟩
  -- Append one product gate multiplying `outD i` over `i : Fin k`.
  let ws : List (Fin D.numGates × F) :=
    (Finset.univ : Finset (Fin k)).toList.map fun i => (outD i (Finset.mem_univ i), (1 : F))
  let C : ArithCircuit F σ :=
    { numGates := D.numGates + 1
      gates := fun g =>
        if hg : g.1 < D.numGates then D.gates ⟨g.1, hg⟩
        else ArithGate.cast (by have := g.2; omega) (.mul ws)
      output := ⟨D.numGates, Nat.lt_succ_self _⟩ }
  have hC_eval : C.eval = (graphTensor F H n).toMvPolynomial := by
    have hD_eval : ∀ g : Fin D.numGates,
        C.evalGate ⟨g.1, Nat.lt_succ_of_lt g.2⟩ = D.evalGate g := by
      intro g
      have haux : ∀ m (hm : m < D.numGates),
          C.evalGate ⟨m, Nat.lt_succ_of_lt hm⟩ = D.evalGate ⟨m, hm⟩ := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro hm
          have hgm : C.gates ⟨m, Nat.lt_succ_of_lt hm⟩ = D.gates ⟨m, hm⟩ := by
            simp [C, hm]
          cases hd : D.gates ⟨m, hm⟩ with
          | input x =>
            rw [ArithCircuit.evalGate_input C _ (hgm.trans hd), ArithDAG.evalGate_input D _ hd]
          | const c =>
            rw [ArithCircuit.evalGate_const C _ (hgm.trans hd), ArithDAG.evalGate_const D _ hd]
          | add ws' =>
            rw [ArithCircuit.evalGate_add C _ (hgm.trans hd), ArithDAG.evalGate_add D _ hd]
            congr 1; refine List.map_congr_left fun p _ => ?_
            rw [ihm p.1.1 p.1.2 (Nat.lt_trans p.1.2 hm)]
          | mul ws' =>
            rw [ArithCircuit.evalGate_mul C _ (hgm.trans hd), ArithDAG.evalGate_mul D _ hd]
            congr 1; refine List.map_congr_left fun p _ => ?_
            rw [ihm p.1.1 p.1.2 (Nat.lt_trans p.1.2 hm)]
      exact haux g.1 g.2
    have hlast : C.gates ⟨D.numGates, Nat.lt_succ_self _⟩ = .mul ws := by
      simp only [C, Nat.lt_irrefl, ↓reduceDIte]
      rfl
    change C.evalGate ⟨D.numGates, Nat.lt_succ_self _⟩ = _
    rw [ArithCircuit.evalGate_mul C _ hlast]
    have hprodToList : ∀ g : Fin k → MvPolynomial σ F,
        ((Finset.univ : Finset (Fin k)).toList.map g).prod = ∏ i : Fin k, g i := fun g => by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [ws]
    rw [List.map_map]
    dsimp only [Function.comp_def]
    rw [hprodToList]
    have hstep :
        (∏ i : Fin k, MvPolynomial.C (1 : F) *
          C.evalGate ⟨(outD i (Finset.mem_univ i)).1,
            Nat.lt_succ_of_lt (outD i (Finset.mem_univ i)).2⟩) =
        ∏ i : Fin k, ∑ j : Fin n,
          MvPolynomial.X (⟨(i, false), fun _ => j⟩ : σ) *
            MvPolynomial.X (⟨(i, true), fun _ => j⟩ : σ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_one, one_mul, hD_eval, hDev i (Finset.mem_univ i)]
    rw [hstep, Fintype.prod_sum, toMvPolynomial_graphTensor]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool, mul_comm]
    congr 1
    · congr 1
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext ⟨e, he⟩
      have hei : e = i := by simpa [H, FinMultigraph.matchingGraph] using he
      subst hei; rfl
    · congr 1
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext ⟨e, he⟩
      have hei : e = i := by simpa [H, FinMultigraph.matchingGraph] using he
      subst hei; rfl
  have hC_sz : C.size = D.size + k := by
    simp only [ArithCircuit.size_eq_sum, ArithDAG.size_eq_sum]
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ x : Fin D.numGates, (C.gates x.castSucc).wireCount) =
        ∑ x : Fin D.numGates, (D.gates x).wireCount :=
      Finset.sum_congr rfl fun x _ => by simp [C, x.2]
    have h2 : (C.gates (Fin.last D.numGates)).wireCount = k := by
      have hgate : C.gates (Fin.last D.numGates) = ArithGate.cast rfl (.mul ws) := by
        simp only [C, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
      rw [hgate, ArithGate.wireCount_cast]
      simp [ws]
    rw [h1, h2]
  calc circuitComplexity (graphTensor F H n)
      ≤ C.size := circuitComplexity_le_of_circuit C hC_eval
    _ = D.size + k := hC_sz
    _ ≤ Finset.univ.card * (3 * n) + k := Nat.add_le_add_right hDsz k
    _ = 3 * k * n + k := by simp; ring

/-- Example 3.3 (`ex:matching`): the tensor rank of the `k`-matching tensor `T_{H_k, n}` over any
field `F` is `R(T_{H_k, n}) = n^k`, and its asymptotic rank is `R̃(T_{H_k, n}) = n^k`. -/
theorem ex_matching_rank {F : Type*} [Field F] (k n : ℕ) :
    tensorRank (graphTensor F (FinMultigraph.matchingGraph k) n) = n ^ k := by
  let H := FinMultigraph.matchingGraph k
  let T := graphTensor F H n
  apply le_antisymm
  · -- Upper bound `≤ n^k` directly from `eq:graph-tensor` (`|E| = k`).
    let eF : (Fin k → Fin n) ≃ Fin (n ^ k) :=
      (Fintype.equivFin (Fin k → Fin n)).trans (finCongr (by simp))
    refine tensorRank_le_of_hasRankLe ⟨fun _ => 1,
      fun a x g => if g = (fun e => eF.symm a e.1) then 1 else 0, ?_⟩
    funext idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Tensor.rankOne_apply,
      graphTensor]
    split_ifs with hvalid
    · let f : Fin k → Fin n := fun e => idx (H.u e) (H.incU e)
      symm
      rw [Finset.sum_eq_single (eF f)]
      · refine Finset.prod_eq_one fun x _ => ?_
        have hEq : idx x = (fun e : H.Incident x => eF.symm (eF f) e.1) := by
          funext ⟨e, he⟩
          rw [Equiv.symm_apply_apply]
          rcases he with rfl | rfl
          · rfl
          · exact (hvalid e).symm
        exact ite_eq_left_iff.mpr fun h => absurd hEq h
      · intro a _ hne
        have hfne : eF.symm a ≠ f := fun h => hne ((Equiv.symm_apply_eq eF).mp h)
        have ⟨e, he⟩ : ∃ e : Fin k, eF.symm a e ≠ f e := Function.ne_iff.mp hfne
        refine Finset.prod_eq_zero (Finset.mem_univ (H.u e)) ?_
        have hNe : idx (H.u e) ≠ (fun e' : H.Incident (H.u e) => eF.symm a e'.1) := fun hEq =>
          he (congrFun hEq (H.incU e)).symm
        exact ite_eq_right_iff.mpr fun h => absurd h hNe
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · symm
      refine Finset.sum_eq_zero fun a _ => ?_
      push Not at hvalid
      rcases hvalid with ⟨e, he⟩
      by_cases h1 : idx (H.u e) (H.incU e) = eF.symm a e
      · refine Finset.prod_eq_zero (Finset.mem_univ (H.v e)) ?_
        have hNe : idx (H.v e) ≠ (fun e' : H.Incident (H.v e) => eF.symm a e'.1) := fun hEq =>
          he (h1.trans (congrFun hEq (H.incV e)).symm)
        exact ite_eq_right_iff.mpr fun h => absurd h hNe
      · refine Finset.prod_eq_zero (Finset.mem_univ (H.u e)) ?_
        have hNe : idx (H.u e) ≠ (fun e' : H.Incident (H.u e) => eF.symm a e'.1) := fun hEq =>
          h1 (congrFun hEq (H.incU e))
        exact ite_eq_right_iff.mpr fun h => absurd h hNe
  · -- Lower bound `≥ n^k` by flattening `(u_1, …, u_k)` vs `(v_1, …, v_k)` (identity matrix).
    classical
    obtain ⟨c, v, hEq⟩ := hasRankLe_tensorRank T
    let rowIdx := Fin k → Fin n
    let A : rowIdx → (rowIdx → F) := fun f g => if f = g then 1 else 0
    let factor : Fin (tensorRank T) → rowIdx → F :=
      fun a g => ∏ i : Fin k, v a (i, true) (fun _ => g i)
    let S : Submodule F (rowIdx → F) := Submodule.span F (Set.range factor)
    have hmem : ∀ f : rowIdx, A f ∈ S := by
      intro f
      have hA : A f = ∑ a : Fin (tensorRank T),
          (c a * ∏ i : Fin k, v a (i, false) (fun _ => f i)) • factor a := by
        funext g
        let idx : ∀ x : Fin k × Bool, H.Incident x → Fin n := fun x _ =>
          match x.2 with | false => f x.1 | true => g x.1
        have hTidx := congrFun hEq idx
        have hfg : (∀ e : Fin k, idx (H.u e) (H.incU e) = idx (H.v e) (H.incV e)) ↔ f = g := by
          simp only [H, FinMultigraph.matchingGraph, idx]
          exact ⟨fun h => funext h, fun h e => congrFun h e⟩
        have hA_eq : A f g = T idx := by
          simp only [A, T, graphTensor]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hfg.mpr h1) h2
          · exact absurd (hfg.mp h2) h1
          · rfl
        rw [hA_eq, hTidx]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne_apply, factor]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_assoc]
        congr 1
        rw [Fintype.prod_prod_type]
        simp_rw [Fintype.prod_bool]
        rw [Finset.prod_mul_distrib, mul_comm]
      rw [hA]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hli : LinearIndependent F A := by
      rw [linearIndependent_iff']
      intro s w hw f hf
      have h := congrFun hw f
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A] at h
      rw [Finset.sum_eq_single f] at h
      · simpa using h
      · intro g _ hne; simp [hne]
      · intro hnot; exact absurd hf hnot
    let fS : rowIdx → S := fun f => ⟨A f, hmem f⟩
    have hliS : LinearIndependent F fS := LinearIndependent.of_comp S.subtype hli
    have hfin : Module.Finite F S := Module.Finite.span_of_finite F (Set.finite_range factor)
    have h1 : Fintype.card rowIdx ≤ Module.finrank F S := hliS.fintype_card_le_finrank
    have h2 : Module.finrank F S ≤ tensorRank T := by
      have hsp := finrank_span_le_card (R := F) (s := Set.range factor)
      have hcard : (Set.range factor).toFinset.card ≤ tensorRank T := by
        simpa [Fintype.card_fin] using Finset.card_image_le (s := Finset.univ) (f := factor)
      exact (by simpa [Set.toFinset_card] using hsp : Module.finrank F S ≤ _).trans hcard
    have hcard_row : Fintype.card rowIdx = n ^ k := by simp [rowIdx]
    exact hcard_row ▸ h1.trans h2

/-! ### Graph-sum, length, and sum rules (`lem:decomp`, `rem:flip`) -/

/-- Lemma 3.4 (`lem:decomp`): `T_{G, n} ⊗ T_{H, n} ≅ T_{G + H, n}` for graphs `G, H` on the same
vertex set `V`. -/
theorem lem_decomp (F : Type*) [CommSemiring F] {V E₁ E₂ : Type*}
    [Fintype E₁] [Fintype E₂]
    (G : FinMultigraph V E₁) (H : FinMultigraph V E₂) (n : ℕ) :
    IsEquiv ((graphTensor F G n).kron (graphTensor F H n)) (graphTensor F (G.add H) n) := by
  let eX : ∀ x : V, ((G.add H).Incident x → Fin n) ≃
      ((G.Incident x → Fin n) × (H.Incident x → Fin n)) := fun x =>
    { toFun := fun f => (fun e₁ => f ⟨.inl e₁.1, e₁.2⟩, fun e₂ => f ⟨.inr e₂.1, e₂.2⟩)
      invFun := fun p e => match e with
        | ⟨.inl e₁, h⟩ => p.1 ⟨e₁, h⟩
        | ⟨.inr e₂, h⟩ => p.2 ⟨e₂, h⟩
      left_inv := fun f => by funext e; rcases e with ⟨e₁ | e₂, h⟩ <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine ⟨Equiv.refl V, eX, fun idx => ?_⟩
  simp only [Tensor.kron_apply, graphTensor]
  split_ifs with h1 h2 h3 h3 h2 h3 h3
  · exact mul_one 1
  · exfalso; apply h3; rintro (e₁ | e₂)
    · exact h1 e₁
    · exact h2 e₂
  · exfalso; exact h2 (fun e₂ => h3 (.inr e₂))
  · exact mul_zero 1
  · exfalso; exact h1 (fun e₁ => h3 (.inl e₁))
  · exact zero_mul 1
  · exfalso; exact h1 (fun e₁ => h3 (.inl e₁))
  · exact zero_mul 0

/-- Remark 3.6 (`rem:flip`, length rule): `T_{G, n₁} ⊗ T_{G, n₂} ≅ T_{G, n₁ * n₂}`. -/
theorem rem_length_rule (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype E]
    (G : FinMultigraph V E) (n₁ n₂ : ℕ) :
    IsEquiv ((graphTensor F G n₁).kron (graphTensor F G n₂)) (graphTensor F G (n₁ * n₂)) := by
  let eFin : (Fin n₁ × Fin n₂) ≃ Fin (n₁ * n₂) := finProdFinEquiv
  let eX : ∀ x : V, (G.Incident x → Fin (n₁ * n₂)) ≃
      ((G.Incident x → Fin n₁) × (G.Incident x → Fin n₂)) := fun x =>
    { toFun := fun f => (fun e => (eFin.symm (f e)).1, fun e => (eFin.symm (f e)).2)
      invFun := fun p e => eFin (p.1 e, p.2 e)
      left_inv := fun f => by funext e; simp
      right_inv := fun ⟨_, _⟩ => by ext e <;> simp }
  refine ⟨Equiv.refl V, eX, fun idx => ?_⟩
  simp only [Tensor.kron_apply, graphTensor]
  split_ifs with h1 h2 h3 h3 h2 h3 h3
  · exact mul_one 1
  · exfalso; apply h3; intro e
    change eFin ((idx (G.u e)).1 (G.incU e), (idx (G.u e)).2 (G.incU e)) =
      eFin ((idx (G.v e)).1 (G.incV e), (idx (G.v e)).2 (G.incV e))
    rw [h1 e, h2 e]
  · exfalso; apply h2; intro e
    exact (Prod.mk.inj (eFin.injective (h3 e))).2
  · exact mul_zero 1
  · exfalso; apply h1; intro e
    exact (Prod.mk.inj (eFin.injective (h3 e))).1
  · exact zero_mul 1
  · exfalso; apply h1; intro e
    exact (Prod.mk.inj (eFin.injective (h3 e))).1
  · exact zero_mul 0

/-- Kronecker power of a graph tensor is equivalent to scaling the length:
`T_{G, n}^{⊗ k} ≅ T_{G, n^k}`. -/
theorem graphTensor_kronPow_isEquiv (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype E] (G : FinMultigraph V E) (n k : ℕ) :
    IsEquiv ((graphTensor F G n).kronPow k) (graphTensor F G (n ^ k)) := by
  let eFin : (Fin k → Fin n) ≃ Fin (n ^ k) :=
    (Fintype.equivFin (Fin k → Fin n)).trans (finCongr (by simp))
  let eX : ∀ x : V, (G.Incident x → Fin (n ^ k)) ≃ (Fin k → G.Incident x → Fin n) := fun x =>
    { toFun := fun f t e => eFin.symm (f e) t
      invFun := fun p e => eFin fun t => p t e
      left_inv := fun f => by funext e; simp
      right_inv := fun p => by funext t e; simp }
  refine ⟨Equiv.refl V, eX, fun idx => ?_⟩
  simp only [Tensor.kronPow_apply, graphTensor]
  split_ifs with h
  · refine Finset.prod_eq_one fun t _ => ?_
    have ht : ∀ e : E, idx (G.u e) t (G.incU e) = idx (G.v e) t (G.incV e) := fun e =>
      congrFun (eFin.injective (h e)) t
    simp [ht]
  · have hex : ∃ (t : Fin k) (e : E), idx (G.u e) t (G.incU e) ≠ idx (G.v e) t (G.incV e) := by
      by_contra hall
      push Not at hall
      exact h fun e => congrArg eFin (funext fun t => hall t e)
    rcases hex with ⟨t, e, he⟩
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    have ht : ¬ ∀ e' : E, idx (G.u e') t (G.incU e') = idx (G.v e') t (G.incV e') := fun h' =>
      he (h' e)
    simp [ht]

/-- Remark 3.6 (`rem:flip`, sum rule): `T_{k • G, n} ≅ T_{G, n^k}`. -/
theorem rem_sum_rule (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype E] (G : FinMultigraph V E) (k n : ℕ) :
    IsEquiv (graphTensor F (G.smul k) n) (graphTensor F G (n ^ k)) := by
  let eFin : (Fin k → Fin n) ≃ Fin (n ^ k) :=
    (Fintype.equivFin (Fin k → Fin n)).trans (finCongr (by simp))
  let eX : ∀ x : V, (G.Incident x → Fin (n ^ k)) ≃ ((G.smul k).Incident x → Fin n) := fun x =>
    { toFun := fun f ⟨(t, e), h⟩ => eFin.symm (f ⟨e, h⟩) t
      invFun := fun p ⟨e, h⟩ => eFin fun t => p ⟨(t, e), h⟩
      left_inv := fun f => by funext ⟨e, h⟩; simp
      right_inv := fun p => by funext ⟨⟨t, e⟩, h⟩; simp }
  refine ⟨Equiv.refl V, eX, fun idx => ?_⟩
  simp only [graphTensor]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; intro e
    exact congrArg eFin (funext fun t => h1 (t, e))
  · exfalso; apply h1; rintro ⟨t, e⟩
    exact congrFun (eFin.injective (h2 e)) t
  · rfl

/-- `asympRank` of the `k`-matching tensor equals `n^k`
(used in `rem:strassen` to show `τ(d) ≥ 1/2`). -/
theorem ex_matching_asympRank {F : Type*} [Field F] (k n : ℕ) :
    asympRank (graphTensor F (FinMultigraph.matchingGraph k) n) = (n : ℝ) ^ k := by
  have hseq : ∀ m : ℕ, 1 ≤ m →
      (tensorRank ((graphTensor F (FinMultigraph.matchingGraph k) n).kronPow m) : ℝ) ^ (m : ℝ)⁻¹ =
        (n : ℝ) ^ k := by
    intro m hm
    have heq := tensorRank_eq_of_isEquiv
      (graphTensor_kronPow_isEquiv F (FinMultigraph.matchingGraph k) n m)
    rw [heq, ex_matching_rank k (n ^ m)]
    have hpow : ((n ^ m) ^ k : ℕ) = (n ^ k) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
    rw [hpow, Nat.cast_pow, Nat.cast_pow]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [← Real.rpow_natCast ((n : ℝ) ^ k) m, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hmpos.ne', Real.rpow_one]
  have htend : Filter.Tendsto
      (fun m : ℕ =>
        (tensorRank ((graphTensor F (FinMultigraph.matchingGraph k) n).kronPow m) : ℝ) ^ (m : ℝ)⁻¹)
      Filter.atTop (nhds ((n : ℝ) ^ k)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => (hseq m hm).symm⟩)
  exact tendsto_nhds_unique (tendsto_asympRank _) htend


end Papers.arxiv_2602_11975
