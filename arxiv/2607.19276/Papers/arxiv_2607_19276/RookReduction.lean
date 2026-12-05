module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hehui Wu, Ningyuan Yang, "A Chain-Level
   Borsuk--Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture", arXiv:2607.19276v1
   (arXiv:2607.19276, https://arxiv.org/abs/2607.19276). Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Antipodal Hypercube Colorings and Reduction to Rook Labelings

This module formalizes the antipodal edge-coloring problem on binary hypercubes and its reduction
to diagonal rook labelings (`arXiv:2607.19276v1`), building directly on
`SimpleGraph.hypercubeGraph` and `SimpleGraph.cubeAntipode` under standard Lean axioms.

1. **Antipodal edges and colorings**: `antipodalEdge` via `Sym2.map cubeAntipode`,
   the antipodal edge-coloring predicate `IsAntipodalEdgeColoring`, and
   monochromatic antipodal paths `HasMonochromaticAntipodalPath` with walk-to-path
   conversion via `SimpleGraph.Walk.toPath`.
2. **Red spanning subgraph**: `redSubgraph` and its component count `redComponentCount`.
3. **Off-diagonal pairs and rook labelings**: `Omega` with coordinate swap `Omega.swap`, and
   `RookLabeling` equipped with `FunLike` and `@[ext]`.
4. **Reduction to rook labelings**:
   `exists_rookLabeling_of_not_hasMonochromaticAntipodalPath`, converting any
   counterexample coloring on $Q_n$ with $r$ red components into a rook labeling
   $Q_K \to \Omega_K$ for every $K \ge \max\{n, r\}$.
5. **Non-vacuity and sharpness witnesses**: concrete antipodal edge colorings on $Q_2$ and $Q_n$
   for all $n \ge 2$, together with impossibility of antipodal colorings on $Q_1$.

## Main declarations

* `Papers.arxiv_2607_19276.antipodalEdge`,
  `Papers.arxiv_2607_19276.antipodalEdge_antipodalEdge`
* `Papers.arxiv_2607_19276.IsAntipodalEdgeColoring`,
  `Papers.arxiv_2607_19276.isAntipodalEdgeColoring_def`,
  `Papers.arxiv_2607_19276.isAntipodalEdgeColoring_iff`
* `Papers.arxiv_2607_19276.HasMonochromaticAntipodalPath`,
  `Papers.arxiv_2607_19276.hasMonochromaticAntipodalPath_def`,
  `Papers.arxiv_2607_19276.hasMonochromaticAntipodalPath_iff`,
  `Papers.arxiv_2607_19276.hasMonochromaticAntipodalPath_of_walk`
* `Papers.arxiv_2607_19276.redSubgraph`, `Papers.arxiv_2607_19276.redSubgraph_def`,
  `Papers.arxiv_2607_19276.redSubgraph_adj`, `Papers.arxiv_2607_19276.redComponentCount`
* `Papers.arxiv_2607_19276.Omega`, `Papers.arxiv_2607_19276.Omega.swap`,
  `Papers.arxiv_2607_19276.Omega.swap_swap`, `Papers.arxiv_2607_19276.Omega.swap_ne`
* `Papers.arxiv_2607_19276.RookLabeling`, `Papers.arxiv_2607_19276.RookLabeling.antipode`,
  `Papers.arxiv_2607_19276.RookLabeling.rook_adj`
* `Papers.arxiv_2607_19276.exists_rookLabeling_of_not_hasMonochromaticAntipodalPath`
* `Papers.arxiv_2607_19276.exists_isAntipodalEdgeColoring_fin_two`,
  `Papers.arxiv_2607_19276.exists_isAntipodalEdgeColoring_of_two_le`,
  `Papers.arxiv_2607_19276.not_exists_isAntipodalEdgeColoring_one`

## Source correspondence

* `hypercube_coloring_topological.tex` (`arXiv:2607.19276v1`),
  Sections 1–2:
  * Rook labeling definition (L220–228): `Papers.arxiv_2607_19276.RookLabeling`.
  * :
    `Papers.arxiv_2607_19276.exists_rookLabeling_of_not_hasMonochromaticAntipodalPath`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19276

open SimpleGraph

/-! ### 1. Antipodal Edges, Edge Colorings, and Monochromatic Paths -/

section AntipodalColoring

/-- Antipodal image of a hypercube edge preserves adjacency in `hypercubeGraph n`. -/
theorem hypercubeGraph_adj_cubeAntipode_iff {n : ℕ} (u v : Fin n → Bool) :
    (hypercubeGraph n).Adj (cubeAntipode u) (cubeAntipode v) ↔ (hypercubeGraph n).Adj u v := by
  simp [hypercubeGraph_adj, cubeAntipode_apply]

/-- The antipodal edge of an edge `e` in `hypercubeGraph n`, obtained by applying
`SimpleGraph.cubeAntipode` to both endpoints. -/
def antipodalEdge {n : ℕ} (e : (hypercubeGraph n).edgeSet) : (hypercubeGraph n).edgeSet :=
  ⟨Sym2.map cubeAntipode e.1, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simpa [mem_edgeSet, hypercubeGraph_adj, cubeAntipode_apply] using hs⟩

/-- Definitional expansion of `antipodalEdge` on the underlying unordered pair. -/
theorem antipodalEdge_def {n : ℕ} (e : (hypercubeGraph n).edgeSet) :
    (antipodalEdge e : Sym2 (Fin n → Bool)) = Sym2.map cubeAntipode e.1 := rfl

@[simp, grind =]
theorem coe_antipodalEdge {n : ℕ} (e : (hypercubeGraph n).edgeSet) :
    (antipodalEdge e : Sym2 (Fin n → Bool)) = Sym2.map cubeAntipode e.1 := rfl

@[simp]
theorem antipodalEdge_mk {n : ℕ} {u v : Fin n → Bool} (h : (hypercubeGraph n).Adj u v) :
    antipodalEdge ⟨s(u, v), h⟩ =
      ⟨s(cubeAntipode u, cubeAntipode v), (hypercubeGraph_adj_cubeAntipode_iff u v).mpr h⟩ :=
  rfl

/-- Applying `antipodalEdge` twice returns the original edge. -/
@[simp]
theorem antipodalEdge_antipodalEdge {n : ℕ} (e : (hypercubeGraph n).edgeSet) :
    antipodalEdge (antipodalEdge e) = e := by
  apply Subtype.ext
  rw [coe_antipodalEdge, coe_antipodalEdge, Sym2.map_map]
  have hcomp : cubeAntipode ∘ cubeAntipode = (id : (Fin n → Bool) → (Fin n → Bool)) :=
    funext (cubeAntipode_cubeAntipode (n := n))
  rw [hcomp, Sym2.map_id]
  rfl

/-- A 2-coloring `c : (hypercubeGraph n).edgeSet → Bool` is **antipodal** if every pair of
antipodal edges receives opposite colors. -/
def IsAntipodalEdgeColoring {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) : Prop :=
  ∀ e, c (antipodalEdge e) = !(c e)

/-- Definitional unfolding of `IsAntipodalEdgeColoring`. -/
theorem isAntipodalEdgeColoring_def {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) :
    IsAntipodalEdgeColoring c ↔ ∀ e, c (antipodalEdge e) = !(c e) := Iff.rfl

@[simp, grind =]
theorem isAntipodalEdgeColoring_iff {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) :
    IsAntipodalEdgeColoring c ↔ ∀ e, c (antipodalEdge e) = !(c e) := Iff.rfl

/-- In an antipodal edge coloring, antipodal edges receive opposite Boolean colors. -/
theorem IsAntipodalEdgeColoring.apply_antipodalEdge {n : ℕ}
    {c : (hypercubeGraph n).edgeSet → Bool} (hc : IsAntipodalEdgeColoring c)
    (e : (hypercubeGraph n).edgeSet) : c (antipodalEdge e) = !(c e) := hc e

/-- A coloring `c` of `hypercubeGraph n` has a **monochromatic antipodal path** if some color `col`
and vertex `u` admit a simple path from `u` to `cubeAntipode u` whose edges all have color `col`.
-/
def HasMonochromaticAntipodalPath {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) : Prop :=
  ∃ (col : Bool) (u : Fin n → Bool) (p : (hypercubeGraph n).Path u (cubeAntipode u)),
    ∀ e ∈ p.1.edges, ∀ (he : e ∈ (hypercubeGraph n).edgeSet), c ⟨e, he⟩ = col

/-- Definitional unfolding of `HasMonochromaticAntipodalPath`. -/
theorem hasMonochromaticAntipodalPath_def {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) :
    HasMonochromaticAntipodalPath c ↔
      ∃ (col : Bool) (u : Fin n → Bool) (p : (hypercubeGraph n).Path u (cubeAntipode u)),
        ∀ e ∈ p.1.edges, ∀ (he : e ∈ (hypercubeGraph n).edgeSet), c ⟨e, he⟩ = col := Iff.rfl

@[simp, grind =]
theorem hasMonochromaticAntipodalPath_iff {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) :
    HasMonochromaticAntipodalPath c ↔
      ∃ (col : Bool) (u : Fin n → Bool) (p : (hypercubeGraph n).Path u (cubeAntipode u)),
        ∀ e ∈ p.1.edges, ∀ (he : e ∈ (hypercubeGraph n).edgeSet), c ⟨e, he⟩ = col := Iff.rfl

/-- Any monochromatic walk between a vertex and its antipode yields a monochromatic antipodal
path via `SimpleGraph.Walk.toPath`. -/
theorem hasMonochromaticAntipodalPath_of_walk {n : ℕ} {c : (hypercubeGraph n).edgeSet → Bool}
    {col : Bool} {u : Fin n → Bool} (w : (hypercubeGraph n).Walk u (cubeAntipode u))
    (hw : ∀ e ∈ w.edges, ∀ (he : e ∈ (hypercubeGraph n).edgeSet), c ⟨e, he⟩ = col) :
    HasMonochromaticAntipodalPath c :=
  ⟨col, u, w.toPath, fun e he hed ↦ hw e (Walk.edges_toPath_subset_edges w he) hed⟩

/-- The red spanning subgraph of `hypercubeGraph n` induced by a Boolean edge coloring `c`,
retaining the edges assigned `true`. -/
def redSubgraph {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) :
    SimpleGraph (Fin n → Bool) where
  Adj u v := ∃ h : (hypercubeGraph n).Adj u v, c ⟨s(u, v), h⟩ = true
  symm := ⟨fun u v ⟨h, hc⟩ ↦ ⟨h.symm, by
    have hs : (⟨s(v, u), h.symm⟩ : (hypercubeGraph n).edgeSet) = ⟨s(u, v), h⟩ :=
      Subtype.ext Sym2.eq_swap
    rwa [hs]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ (hypercubeGraph n).loopless.irrefl _ h⟩

/-- Definitional unfolding of `redSubgraph`. -/
theorem redSubgraph_def {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) :
    (redSubgraph c).Adj =
      fun u v ↦ ∃ h : (hypercubeGraph n).Adj u v, c ⟨s(u, v), h⟩ = true := rfl

@[simp, grind =]
theorem redSubgraph_adj {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) {u v : Fin n → Bool} :
    (redSubgraph c).Adj u v ↔ ∃ h : (hypercubeGraph n).Adj u v, c ⟨s(u, v), h⟩ = true :=
  Iff.rfl

/-- Decidable adjacency instance for `redSubgraph`. -/
instance instDecidableRelRedSubgraphAdj {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) :
    DecidableRel (redSubgraph c).Adj := fun u v ↦
  if h : (hypercubeGraph n).Adj u v then
    if hc : c ⟨s(u, v), h⟩ = true then isTrue ⟨h, hc⟩ else isFalse fun ⟨_, hc'⟩ ↦ hc hc'
  else isFalse fun ⟨h', _⟩ ↦ h h'

/-- `redSubgraph c` is a spanning subgraph of `hypercubeGraph n`. -/
theorem redSubgraph_le {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) :
    redSubgraph c ≤ hypercubeGraph n :=
  fun _ _ ⟨h, _⟩ ↦ h

/-- The number of connected components of the red spanning subgraph `redSubgraph c`. -/
def redComponentCount {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) : ℕ :=
  Fintype.card (redSubgraph c).ConnectedComponent

/-- Definitional unfolding of `redComponentCount`. -/
theorem redComponentCount_def {n : ℕ} (c : (hypercubeGraph n).edgeSet → Bool) :
    redComponentCount c = Fintype.card (redSubgraph c).ConnectedComponent := rfl

end AntipodalColoring

/-! ### 2. Off-Diagonal Label Pairs and Rook Labelings -/

section RookLabeling

/-- The set `Ω_r` of ordered pairs `(a, b)` of distinct elements of `Fin r`. -/
def Omega (r : ℕ) : Type := {p : Fin r × Fin r // p.1 ≠ p.2}

/-- Definitional expansion of `Omega`. -/
theorem omega_def (r : ℕ) : Omega r = {p : Fin r × Fin r // p.1 ≠ p.2} := rfl

/-- Decidable equality instance for `Omega r`. -/
instance instDecidableEqOmega (r : ℕ) : DecidableEq (Omega r) :=
  inferInstanceAs (DecidableEq {p : Fin r × Fin r // p.1 ≠ p.2})

/-- `Fintype` instance for `Omega r`. -/
instance instFintypeOmega (r : ℕ) : Fintype (Omega r) :=
  inferInstanceAs (Fintype {p : Fin r × Fin r // p.1 ≠ p.2})

namespace Omega

/-- Construct an element of `Omega r` from two distinct indices `a, b : Fin r`. -/
def mk {r : ℕ} (a b : Fin r) (hab : a ≠ b) : Omega r := ⟨(a, b), hab⟩

@[simp, grind =]
theorem val_mk {r : ℕ} (a b : Fin r) (hab : a ≠ b) : (mk a b hab).1 = (a, b) := rfl

/-- Extensionality for `Omega r`. -/
@[ext]
theorem ext {r : ℕ} {p q : Omega r} (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Coordinate swap involution `τ(a, b) = (b, a)` on `Omega r`. -/
def swap {r : ℕ} (p : Omega r) : Omega r :=
  ⟨(p.1.2, p.1.1), p.2.symm⟩

/-- Definitional expansion of `Omega.swap`. -/
theorem swap_def {r : ℕ} (p : Omega r) : p.swap = ⟨(p.1.2, p.1.1), p.2.symm⟩ := rfl

@[simp, grind =]
theorem val_swap {r : ℕ} (p : Omega r) : p.swap.1 = (p.1.2, p.1.1) := rfl

/-- Swapping twice is the identity on `Omega r`. -/
@[simp]
theorem swap_swap {r : ℕ} (p : Omega r) : p.swap.swap = p :=
  Subtype.ext (Prod.ext rfl rfl)

/-- Every element of `Omega r` is distinct from its swap. -/
theorem swap_ne {r : ℕ} (p : Omega r) : p.swap ≠ p := fun h ↦
  p.2 (congrArg (fun q : Omega r ↦ q.1.1) h).symm

end Omega

/-- A **rook labeling** of the $N$-cube `hypercubeGraph N` with label set `Fin r` is a map
`q : (Fin N → Bool) → Omega r` satisfying antipodal equivariance `q (cubeAntipode x) = (q x).swap`
and the rook adjacency condition: adjacent vertices share their first or second coordinate. -/
structure RookLabeling (N r : ℕ) where
  /-- Underlying assignment of off-diagonal label pairs to vertices of `hypercubeGraph N`. -/
  toFun : (Fin N → Bool) → Omega r
  /-- Antipodal vertices receive swapped label pairs. -/
  antipode' : ∀ x, toFun (cubeAntipode x) = (toFun x).swap
  /-- Adjacent hypercube vertices share either their first or second coordinate. -/
  rook_adj' : ∀ {x y}, (hypercubeGraph N).Adj x y →
    (toFun x).1.1 = (toFun y).1.1 ∨ (toFun x).1.2 = (toFun y).1.2

namespace RookLabeling

/-- `FunLike` instance viewing a `RookLabeling N r` as a map `(Fin N → Bool) → Omega r`. -/
instance instFunLike (N r : ℕ) : FunLike (RookLabeling N r) (Fin N → Bool) (Omega r) where
  coe := RookLabeling.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem toFun_eq_coe {N r : ℕ} (q : RookLabeling N r) : q.toFun = q := rfl

/-- Two rook labelings are equal if and only if they agree on every vertex. -/
@[ext]
theorem ext {N r : ℕ} {f g : RookLabeling N r} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk {N r : ℕ} (f : (Fin N → Bool) → Omega r) (ha hr) :
    ((⟨f, ha, hr⟩ : RookLabeling N r) : (Fin N → Bool) → Omega r) = f := rfl

/-- Antipodal vertices under a rook labeling receive swapped labels. -/
@[simp, grind =]
theorem antipode {N r : ℕ} (q : RookLabeling N r) (x : Fin N → Bool) :
    q (cubeAntipode x) = (q x).swap := q.antipode' x

/-- Adjacent vertices in `hypercubeGraph N` share either their first or second label coordinate. -/
theorem rook_adj {N r : ℕ} (q : RookLabeling N r) {x y : Fin N → Bool}
    (hxy : (hypercubeGraph N).Adj x y) :
    (q x).1.1 = (q y).1.1 ∨ (q x).1.2 = (q y).1.2 := q.rook_adj' hxy

end RookLabeling

end RookLabeling

/-! ### 3. Reduction from Antipodal Edge Colorings to Rook Labelings -/

section Reduction

private lemma redSubgraph_not_reachable_cubeAntipode {n : ℕ}
    {c : (hypercubeGraph n).edgeSet → Bool} (hno : ¬ HasMonochromaticAntipodalPath c)
    (u : Fin n → Bool) : ¬ (redSubgraph c).Reachable u (cubeAntipode u) := by
  rintro ⟨w⟩
  refine hno (hasMonochromaticAntipodalPath_of_walk (col := true) (w.mapLe (redSubgraph_le c))
    fun e he _ ↦ ?_)
  rw [Walk.edges_mapLe_eq_edges] at he
  have hmem : e ∈ (redSubgraph c).edgeSet := Walk.edges_subset_edgeSet w he
  induction e using Sym2.ind with
  | _ x y =>
    have hadj_red : (redSubgraph c).Adj x y := hmem
    obtain ⟨_, htrue⟩ := (redSubgraph_adj c).mp hadj_red
    exact htrue

/-- If an antipodal edge coloring of `hypercubeGraph n` has no monochromatic antipodal path,
then its red spanning subgraph has at least `2` connected components. -/
theorem two_le_redComponentCount_of_not_hasMonochromaticAntipodalPath {n : ℕ}
    {c : (hypercubeGraph n).edgeSet → Bool} (hno : ¬ HasMonochromaticAntipodalPath c) :
    2 ≤ redComponentCount c := by
  classical
  let x₀ : Fin n → Bool := fun _ ↦ false
  let c₀ : (redSubgraph c).ConnectedComponent := (redSubgraph c).connectedComponentMk x₀
  let c₁ : (redSubgraph c).ConnectedComponent :=
    (redSubgraph c).connectedComponentMk (cubeAntipode x₀)
  have hne : c₀ ≠ c₁ := fun h ↦
    redSubgraph_not_reachable_cubeAntipode hno x₀ (ConnectedComponent.exact h)
  have hsub : ({c₀, c₁} : Finset (redSubgraph c).ConnectedComponent) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hcard : ({c₀, c₁} : Finset (redSubgraph c).ConnectedComponent).card = 2 :=
    Finset.card_pair hne
  rw [redComponentCount_def]
  exact hcard ▸ Finset.card_le_card hsub

/-- **Reduction to a rook labeling.** Given an antipodal 2-coloring `c`
of `hypercubeGraph n` with no monochromatic antipodal path and $r = \mathrm{redComponentCount}(c)$
red connected components, for every $K \ge \max\{n, r\}$ there exists a rook labeling
`RookLabeling K K`. -/
theorem exists_rookLabeling_of_not_hasMonochromaticAntipodalPath {n : ℕ}
    {c : (hypercubeGraph n).edgeSet → Bool} (hc : IsAntipodalEdgeColoring c)
    (hno : ¬ HasMonochromaticAntipodalPath c) {K : ℕ} (hK : max n (redComponentCount c) ≤ K) :
    Nonempty (RookLabeling K K) := by
  have hnK : n ≤ K := (le_max_left n (redComponentCount c)).trans hK
  have hrK : redComponentCount c ≤ K := (le_max_right n (redComponentCount c)).trans hK
  let r := redComponentCount c
  let eComp : (redSubgraph c).ConnectedComponent ≃ Fin r :=
    Fintype.equivFin (redSubgraph c).ConnectedComponent
  let p : (Fin n → Bool) → Fin r := fun x ↦ eComp ((redSubgraph c).connectedComponentMk x)
  have hp_ant_ne (x : Fin n → Bool) : p x ≠ p (cubeAntipode x) := by
    intro h
    have hcomp : (redSubgraph c).connectedComponentMk x =
        (redSubgraph c).connectedComponentMk (cubeAntipode x) := eComp.injective h
    exact redSubgraph_not_reachable_cubeAntipode hno x (ConnectedComponent.exact hcomp)
  have hp_adj {x y : Fin n → Bool} (hxy : (hypercubeGraph n).Adj x y) :
      p x = p y ∨ p (cubeAntipode x) = p (cubeAntipode y) := by
    cases hcol : c ⟨s(x, y), hxy⟩
    · right
      have hadj_ant : (hypercubeGraph n).Adj (cubeAntipode x) (cubeAntipode y) :=
        (hypercubeGraph_adj_cubeAntipode_iff x y).mpr hxy
      have hred : (redSubgraph c).Adj (cubeAntipode x) (cubeAntipode y) := by
        refine ⟨hadj_ant, ?_⟩
        have heq : (⟨s(cubeAntipode x, cubeAntipode y), hadj_ant⟩ :
            (hypercubeGraph n).edgeSet) = antipodalEdge ⟨s(x, y), hxy⟩ := rfl
        rw [heq, hc.apply_antipodalEdge, hcol]
        rfl
      exact congrArg eComp (ConnectedComponent.sound hred.reachable)
    · left
      have hred : (redSubgraph c).Adj x y := ⟨hxy, hcol⟩
      exact congrArg eComp (ConnectedComponent.sound hred.reachable)
  let proj : (Fin K → Bool) → (Fin n → Bool) := fun z i ↦ z (Fin.castLE hnK i)
  have hproj_ant (z : Fin K → Bool) : proj (cubeAntipode z) = cubeAntipode (proj z) :=
    funext fun i ↦ by simp [proj, cubeAntipode_apply]
  have hproj_adj {z w : Fin K → Bool} (hzw : (hypercubeGraph K).Adj z w) :
      proj z = proj w ∨ (hypercubeGraph n).Adj (proj z) (proj w) := by
    rw [hypercubeGraph_adj] at hzw
    obtain ⟨k, hne, heq⟩ := hzw
    by_cases hk : k.val < n
    · right
      rw [hypercubeGraph_adj]
      refine ⟨⟨k.val, hk⟩, hne, fun j hj ↦ ?_⟩
      apply heq (Fin.castLE hnK j)
      intro hkj
      have hval : (Fin.castLE hnK j).val = k.val := congrArg Fin.val hkj
      exact hj (Fin.ext hval)
    · left
      funext i
      apply heq (Fin.castLE hnK i)
      intro hik
      have hval : (Fin.castLE hnK i).val = k.val := congrArg Fin.val hik
      dsimp at hval
      omega
  let qFun : (Fin K → Bool) → Omega K := fun z ↦
    Omega.mk (Fin.castLE hrK (p (proj z))) (Fin.castLE hrK (p (cubeAntipode (proj z))))
      fun h ↦ hp_ant_ne (proj z) (Fin.castLE_injective hrK h)
  refine ⟨{
    toFun := qFun
    antipode' := fun z ↦ by
      apply Omega.ext
      · simp only [qFun, Omega.val_mk, Omega.val_swap, hproj_ant]
      · simp only [qFun, Omega.val_mk, Omega.val_swap, hproj_ant, cubeAntipode_cubeAntipode]
    rook_adj' := fun {z w} hzw ↦ by
      rcases hproj_adj hzw with heq | hadj
      · left; dsimp [qFun]; rw [heq]
      · rcases hp_adj hadj with h₁ | h₂
        · left; dsimp [qFun]; rw [h₁]
        · right; dsimp [qFun]; rw [h₂]
  }⟩

end Reduction

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit antipodal edge coloring of `hypercubeGraph n` for all `2 ≤ n`, coloring an edge
`{u, v}` by `u 0` when coordinate `0` is unchanged along the edge and by `u 1` otherwise. -/
def antipodalColoringOfTwoLe (n : ℕ) (hn : 2 ≤ n) (e : (hypercubeGraph n).edgeSet) : Bool :=
  Sym2.lift
    ⟨fun u v ↦ bif u ⟨0, by omega⟩ == v ⟨0, by omega⟩ then u ⟨0, by omega⟩
      else (u ⟨1, by omega⟩ && v ⟨1, by omega⟩),
     fun u v ↦ by
       dsimp only
       cases u ⟨0, by omega⟩ <;> cases v ⟨0, by omega⟩ <;> simp [Bool.and_comm]⟩
    e.1

/-- `antipodalColoringOfTwoLe n hn` is an antipodal edge coloring of `hypercubeGraph n`. -/
theorem isAntipodalEdgeColoring_antipodalColoringOfTwoLe (n : ℕ) (hn : 2 ≤ n) :
    IsAntipodalEdgeColoring (antipodalColoringOfTwoLe n hn) := by
  intro e
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hadj : (hypercubeGraph n).Adj u v := hs
    rw [antipodalEdge_mk hadj]
    simp only [antipodalColoringOfTwoLe, Sym2.lift_mk, cubeAntipode_apply]
    by_cases h0 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩
    · cases hu0 : u ⟨0, by omega⟩ <;> cases hv0 : v ⟨0, by omega⟩ <;> simp_all
    · rw [hypercubeGraph_adj] at hadj
      obtain ⟨k, -, hk⟩ := hadj
      have hk0 : k = ⟨0, by omega⟩ := by
        by_contra hne
        exact h0 (hk ⟨0, by omega⟩ (fun h ↦ hne h.symm))
      have h1ne : (⟨1, by omega⟩ : Fin n) ≠ k := by
        rw [hk0]
        intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        omega
      have h1 : u ⟨1, by omega⟩ = v ⟨1, by omega⟩ := hk ⟨1, by omega⟩ h1ne
      cases hu0 : u ⟨0, by omega⟩ <;> cases hv0 : v ⟨0, by omega⟩ <;>
        cases hv1 : v ⟨1, by omega⟩ <;> simp_all

/-- Non-vacuity witness: `hypercubeGraph 2` admits an antipodal edge coloring. -/
theorem exists_isAntipodalEdgeColoring_fin_two :
    ∃ c : (hypercubeGraph 2).edgeSet → Bool, IsAntipodalEdgeColoring c :=
  ⟨antipodalColoringOfTwoLe 2 (le_refl 2),
    isAntipodalEdgeColoring_antipodalColoringOfTwoLe 2 (le_refl 2)⟩

/-- Non-vacuity witness: for every `2 ≤ n`, `hypercubeGraph n` admits an antipodal edge coloring.
-/
theorem exists_isAntipodalEdgeColoring_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : (hypercubeGraph n).edgeSet → Bool, IsAntipodalEdgeColoring c :=
  ⟨antipodalColoringOfTwoLe n hn, isAntipodalEdgeColoring_antipodalColoringOfTwoLe n hn⟩

/-- Sharpness witness: `hypercubeGraph 1` admits no antipodal edge coloring because its unique
edge is fixed by `antipodalEdge`. -/
theorem not_exists_isAntipodalEdgeColoring_one :
    ¬ ∃ c : (hypercubeGraph 1).edgeSet → Bool, IsAntipodalEdgeColoring c := by
  rintro ⟨c, hc⟩
  let u : Fin 1 → Bool := fun _ ↦ false
  let v : Fin 1 → Bool := fun _ ↦ true
  have hadj : (hypercubeGraph 1).Adj u v := by
    rw [hypercubeGraph_adj]
    refine ⟨0, by decide, fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩
  let e : (hypercubeGraph 1).edgeSet := ⟨s(u, v), hadj⟩
  have he_fix : antipodalEdge e = e := by
    apply Subtype.ext
    rw [coe_antipodalEdge]
    have hu : cubeAntipode u = v := funext fun i ↦ by fin_cases i; rfl
    have hv : cubeAntipode v = u := funext fun i ↦ by fin_cases i; rfl
    change Sym2.map cubeAntipode s(u, v) = s(u, v)
    rw [Sym2.map_mk, hu, hv, Sym2.eq_swap]
  have hcontra := hc e
  rw [he_fix] at hcontra
  cases hce : c e <;> simp_all

end Witnesses

end Papers.arxiv_2607_19276
