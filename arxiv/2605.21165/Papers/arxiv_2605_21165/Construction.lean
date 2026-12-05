module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu and Bo Zhou, "On k-connected
   vertex-pancyclic graphs without pancyclic edges", arXiv:2605.21165,
   https://arxiv.org/abs/2605.21165. Original paper copyright (c) 2026 Leyou Xu and Bo Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation

/-!
# Construction of the Graphs $G_k$ and Sum-Free Port Sets

Formalization of the port partition $P_0, P_1, P_2$ of $(\mathbb{Z}/2\mathbb{Z})^3 \setminus \{0\}$
and the graphs $G_k$ from Section 2 (plus the layer sets $L_r$ from Section 3) of Leyou Xu and
Bo Zhou, *On $k$-connected vertex-pancyclic graphs without pancyclic edges* (`arXiv:2605.21165`):

1. **Port partition and sum-freeness**: On `Fin 3 → ZMod 2`, we define `SimpleGraph.portFinset`
   (`P₀`, `P₁`, `P₂`), establish exact cardinalities (`2`, `3`, `2`), nonemptiness, zero-avoidance,
   pairwise disjointness, unique covering of nonzero vectors, the coloring function
   `SimpleGraph.portColor`, and prove that each `portFinset i` is sum-free
   (`SimpleGraph.isSumFree_portFinset`).
2. **The graph family $G_k$ and layers $L_r$**: On `(Fin 3 → ZMod 2) × Fin 3 × Fin k`, we define
   `SimpleGraph.portTriangleGraph k` with internal triangle edges and external port-matched edges,
   prove its vertex count `24 * k`, compute exact vertex degrees (`2 + k * (portFinset i).card`),
   define the layers `SimpleGraph.layerSet k r`, prove `SimpleGraph.induceLayerIsoOne` identifying
   each induced layer with `portTriangleGraph 1` of order `24`, and verify edge-set nonemptiness for
   `0 < k`.

## Main declarations

- `SimpleGraph.add_self_eq_zero_binary`, `SimpleGraph.sub_eq_add_binary`: characteristic-two
  arithmetic identities on `Fin 3 → ZMod 2`.
- `SimpleGraph.portFinset`, `SimpleGraph.portFinset_def`, `SimpleGraph.portFinset_zero`,
  `SimpleGraph.portFinset_one`, `SimpleGraph.portFinset_two`, `SimpleGraph.card_portFinset_zero`,
  `SimpleGraph.card_portFinset_one`, `SimpleGraph.card_portFinset_two`,
  `SimpleGraph.two_le_card_portFinset`, `SimpleGraph.portFinset_nonempty`,
  `SimpleGraph.zero_notMem_portFinset`, `SimpleGraph.ne_zero_of_mem_portFinset`,
  `SimpleGraph.disjoint_portFinset`, `SimpleGraph.existsUnique_mem_portFinset`: the port partition
  `P₀`, `P₁`, `P₂` and its partition properties.
- `SimpleGraph.portColor`, `SimpleGraph.portColor_def`,
  `SimpleGraph.mem_portFinset_portColor_of_ne_zero`, `SimpleGraph.portColor_eq_iff`: unique port
  coloring map on nonzero binary triples.
- `SimpleGraph.isSumFree_portFinset`: sum-freeness of each `portFinset i`.
- `SimpleGraph.portTriangleGraph`, `SimpleGraph.portTriangleGraph_def`,
  `SimpleGraph.portTriangleGraph_adj`, `SimpleGraph.instDecidableRelPortTriangleGraph`,
  `SimpleGraph.portTriangleGraph_adj_internal`, `SimpleGraph.portTriangleGraph_adj_external`,
  `SimpleGraph.portTriangleGraph_adj_ne_label`, `SimpleGraph.portTriangleGraph_adj_eq_label`: the
  graph `G_k` and its adjacency API.
- `SimpleGraph.card_portTriangleVertex`, `SimpleGraph.degree_portTriangleGraph`,
  `SimpleGraph.degree_portTriangleGraph_zero`, `SimpleGraph.degree_portTriangleGraph_one`,
  `SimpleGraph.degree_portTriangleGraph_two`, `SimpleGraph.edgeSet_nonempty_portTriangleGraph`:
  order, exact degrees, and edge nonemptiness of `G_k`.
- `SimpleGraph.layerSet`, `SimpleGraph.layerSet_def`, `SimpleGraph.mem_layerSet`,
  `SimpleGraph.card_layerSet`, `SimpleGraph.induceLayerIsoOne`: layers `L_r` and isomorphism with
  `G_1`.

## Source correspondence

`pancyclic0518.tex`:
- Section 2 (`\label{sec:construction}`, lines 116–172):
  - Port partition $P_0, P_1, P_2$ (lines 127–134): `SimpleGraph.portFinset`,
    `SimpleGraph.disjoint_portFinset`, `SimpleGraph.existsUnique_mem_portFinset`,
    `SimpleGraph.portColor`.
  - Lemma 1 (`\label{lem:sumfree}`, lines 136–147): `SimpleGraph.isSumFree_portFinset`.
  - Graph $G_k$ (lines 149–167): `SimpleGraph.portTriangleGraph`,
    `SimpleGraph.card_portTriangleVertex`, `SimpleGraph.portTriangleGraph_adj_internal`,
    `SimpleGraph.portTriangleGraph_adj_external`, `SimpleGraph.degree_portTriangleGraph`,
    `SimpleGraph.edgeSet_nonempty_portTriangleGraph`.
- Section 3 (`\label{sec:proof-main}`, lines 494–499):
  - Layers $L_r$: `SimpleGraph.layerSet`, `SimpleGraph.card_layerSet`,
    `SimpleGraph.induceLayerIsoOne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Port partition `P₀, P₁, P₂` on `Fin 3 → ZMod 2` -/

/-- In `Fin 3 → ZMod 2`, adding any vector to itself yields `0`. -/
theorem add_self_eq_zero_binary (x : Fin 3 → ZMod 2) : x + x = 0 := by
  have h : ∀ y : Fin 3 → ZMod 2, y + y = 0 := by decide
  exact h x

/-- In `Fin 3 → ZMod 2`, subtraction coincides with addition. -/
theorem sub_eq_add_binary (x y : Fin 3 → ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg]
  congr 1
  exact neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero_binary y)

/-- The port partition sets `P₀`, `P₁`, `P₂` on `Fin 3 → ZMod 2`. -/
def portFinset : Fin 3 → Finset (Fin 3 → ZMod 2)
  | 0 => {![1, 0, 0], ![0, 1, 0]}
  | 1 => {![0, 0, 1], ![1, 1, 0], ![1, 0, 1]}
  | 2 => {![0, 1, 1], ![1, 1, 1]}

/-- Definitional unfolding of `SimpleGraph.portFinset`. -/
theorem portFinset_def (i : Fin 3) :
    portFinset i =
      match i with
      | 0 => {![1, 0, 0], ![0, 1, 0]}
      | 1 => {![0, 0, 1], ![1, 1, 0], ![1, 0, 1]}
      | 2 => {![0, 1, 1], ![1, 1, 1]} := by
  fin_cases i <;> rfl

/-- Explicit elements of the port-`0` vector set `portFinset 0`. -/
@[simp]
theorem portFinset_zero : portFinset 0 = {![1, 0, 0], ![0, 1, 0]} := rfl

/-- Explicit elements of the port-`1` vector set `portFinset 1`. -/
@[simp]
theorem portFinset_one : portFinset 1 = {![0, 0, 1], ![1, 1, 0], ![1, 0, 1]} := rfl

/-- Explicit elements of the port-`2` vector set `portFinset 2`. -/
@[simp]
theorem portFinset_two : portFinset 2 = {![0, 1, 1], ![1, 1, 1]} := rfl

/-- The port set `portFinset 0` has cardinality `2`. -/
theorem card_portFinset_zero : (portFinset 0).card = 2 := by decide

/-- The port set `portFinset 1` has cardinality `3`. -/
theorem card_portFinset_one : (portFinset 1).card = 3 := by decide

/-- The port set `portFinset 2` has cardinality `2`. -/
theorem card_portFinset_two : (portFinset 2).card = 2 := by decide

/-- Every port set `portFinset i` has cardinality at least `2`. -/
theorem two_le_card_portFinset (i : Fin 3) : 2 ≤ (portFinset i).card := by
  fin_cases i <;> decide

/-- Every port set `portFinset i` is nonempty. -/
theorem portFinset_nonempty (i : Fin 3) : (portFinset i).Nonempty := by
  fin_cases i <;> decide

/-- The zero vector `0 : Fin 3 → ZMod 2` does not belong to any port set `portFinset i`. -/
theorem zero_notMem_portFinset (i : Fin 3) : (0 : Fin 3 → ZMod 2) ∉ portFinset i := by
  fin_cases i <;> decide

/-- Every vector belonging to a port set `portFinset i` is nonzero. -/
theorem ne_zero_of_mem_portFinset {i : Fin 3} {x : Fin 3 → ZMod 2} (hx : x ∈ portFinset i) :
    x ≠ 0 := by
  rintro rfl
  exact zero_notMem_portFinset i hx

/-- Distinct port indices `i ≠ j` correspond to disjoint port sets. -/
theorem disjoint_portFinset {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (portFinset i) (portFinset j) := by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma mem_portFinset_or_of_eq_zero :
    ∀ x : Fin 3 → ZMod 2,
      x = 0 ∨ x ∈ portFinset 0 ∨ x ∈ portFinset 1 ∨ x ∈ portFinset 2 := by
  decide

/-- Every nonzero vector `x : Fin 3 → ZMod 2` lies in a unique port set `portFinset i`. -/
theorem existsUnique_mem_portFinset {x : Fin 3 → ZMod 2} (hx : x ≠ 0) :
    ∃! i : Fin 3, x ∈ portFinset i := by
  have hor : x ∈ portFinset 0 ∨ x ∈ portFinset 1 ∨ x ∈ portFinset 2 :=
    (mem_portFinset_or_of_eq_zero x).resolve_left hx
  have hex : ∃ i : Fin 3, x ∈ portFinset i := by
    rcases hor with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Finset.disjoint_left.mp (disjoint_portFinset hji) hj hi

/-- The unique port color `i : Fin 3` with `x ∈ portFinset i` for nonzero `x : Fin 3 → ZMod 2`
(defaulting to `2` at `0`). -/
def portColor (x : Fin 3 → ZMod 2) : Fin 3 :=
  if x ∈ portFinset 0 then 0 else if x ∈ portFinset 1 then 1 else 2

/-- Definitional unfolding of `SimpleGraph.portColor`. -/
theorem portColor_def (x : Fin 3 → ZMod 2) :
    portColor x = if x ∈ portFinset 0 then 0 else if x ∈ portFinset 1 then 1 else 2 := rfl

/-- For every nonzero `x : Fin 3 → ZMod 2`, `x` belongs to `portFinset (portColor x)`. -/
theorem mem_portFinset_portColor_of_ne_zero {x : Fin 3 → ZMod 2} (hx : x ≠ 0) :
    x ∈ portFinset (portColor x) := by
  have hor := (mem_portFinset_or_of_eq_zero x).resolve_left hx
  rw [portColor_def]
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · exact (hor.resolve_left h0).resolve_left h1

/-- For nonzero `x : Fin 3 → ZMod 2`, `portColor x = i` if and only if `x ∈ portFinset i`. -/
theorem portColor_eq_iff {x : Fin 3 → ZMod 2} (hx : x ≠ 0) {i : Fin 3} :
    portColor x = i ↔ x ∈ portFinset i := by
  constructor
  · rintro rfl
    exact mem_portFinset_portColor_of_ne_zero hx
  · intro hi
    obtain ⟨j, _, hj⟩ := existsUnique_mem_portFinset hx
    exact (hj (portColor x) (mem_portFinset_portColor_of_ne_zero hx)).trans (hj i hi).symm

/-- Each port set `portFinset i` (`i : Fin 3`) is sum-free in `Fin 3 → ZMod 2`. -/
theorem isSumFree_portFinset (i : Fin 3) :
    Set.IsSumFree (portFinset i : Set (Fin 3 → ZMod 2)) := by
  fin_cases i <;> decide

/-! ### 2. The graph family `G_k` and layer subgraphs `L_r` -/

/-- The graph `G_k` on `(Fin 3 → ZMod 2) × Fin 3 × Fin k`, whose edges are internal triangle
edges `(x, i, r) ~ (x, j, r)` (`i ≠ j`) and external edges `(x, i, r) ~ (y, i, s)`
(`x ≠ y` and `x + y ∈ portFinset i`). -/
def portTriangleGraph (k : ℕ) : SimpleGraph ((Fin 3 → ZMod 2) × Fin 3 × Fin k) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ u.2.1 ≠ v.2.1) ∨
      (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.1 + v.1 ∈ portFinset u.2.1)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · refine Or.inr ⟨h1.symm, h2.symm, ?_⟩
      simpa [add_comm, h2] using h3⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨hne, _, _⟩ <;> exact hne rfl⟩

/-- Definitional expansion of `SimpleGraph.portTriangleGraph`. -/
theorem portTriangleGraph_def (k : ℕ) :
    portTriangleGraph k =
      { Adj := fun u v ↦
          (u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ u.2.1 ≠ v.2.1) ∨
            (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.1 + v.1 ∈ portFinset u.2.1)
        symm := ⟨fun u v h ↦ by
          rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
          · refine Or.inr ⟨h1.symm, h2.symm, ?_⟩
            simpa [add_comm, h2] using h3⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨_, _, hne⟩ | ⟨hne, _, _⟩ <;> exact hne rfl⟩ } :=
  rfl

/-- Adjacency characterization in `SimpleGraph.portTriangleGraph`. -/
@[simp, grind =]
theorem portTriangleGraph_adj {k : ℕ} {u v : (Fin 3 → ZMod 2) × Fin 3 × Fin k} :
    (portTriangleGraph k).Adj u v ↔
      (u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ u.2.1 ≠ v.2.1) ∨
        (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.1 + v.1 ∈ portFinset u.2.1) :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.portTriangleGraph`. -/
instance instDecidableRelPortTriangleGraph (k : ℕ) :
    DecidableRel (portTriangleGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ u.2.1 ≠ v.2.1) ∨
      (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.1 + v.1 ∈ portFinset u.2.1)))

/-- Distinct ports in the same label `x` and layer `r` are joined by an internal edge. -/
theorem portTriangleGraph_adj_internal {k : ℕ} {x : Fin 3 → ZMod 2} {i j : Fin 3} {r : Fin k}
    (hij : i ≠ j) : (portTriangleGraph k).Adj (x, i, r) (x, j, r) :=
  Or.inl ⟨rfl, rfl, hij⟩

/-- Vertices `(x, i, r)` and `(y, i, s)` with `x + y ∈ portFinset i` are joined by an external
edge. -/
theorem portTriangleGraph_adj_external {k : ℕ} {x y : Fin 3 → ZMod 2} {i : Fin 3} {r s : Fin k}
    (hsum : x + y ∈ portFinset i) : (portTriangleGraph k).Adj (x, i, r) (y, i, s) := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [add_self_eq_zero_binary] at hsum
    exact zero_notMem_portFinset i hsum
  exact Or.inr ⟨hxy, rfl, hsum⟩

/-- Adjacency between vertices with distinct `Q`-labels `u.1 ≠ v.1` reduces to an external edge
condition. -/
theorem portTriangleGraph_adj_ne_label {k : ℕ} {u v : (Fin 3 → ZMod 2) × Fin 3 × Fin k}
    (h : u.1 ≠ v.1) :
    (portTriangleGraph k).Adj u v ↔ u.2.1 = v.2.1 ∧ u.1 + v.1 ∈ portFinset u.2.1 := by
  simp [h]

/-- Adjacency between vertices with equal `Q`-labels `u.1 = v.1` reduces to an internal edge
condition. -/
theorem portTriangleGraph_adj_eq_label {k : ℕ} {u v : (Fin 3 → ZMod 2) × Fin 3 × Fin k}
    (h : u.1 = v.1) :
    (portTriangleGraph k).Adj u v ↔ u.2.2 = v.2.2 ∧ u.2.1 ≠ v.2.1 := by
  simp [h]

/-- The graph `portTriangleGraph k` has `24 * k` vertices. -/
theorem card_portTriangleVertex (k : ℕ) :
    Fintype.card ((Fin 3 → ZMod 2) × Fin 3 × Fin k) = 24 * k := by
  simp [Fintype.card_prod, ZMod.card]
  omega

/-- Every vertex `(x, i, r)` in `portTriangleGraph k` has degree `2 + k * (portFinset i).card`. -/
theorem degree_portTriangleGraph (k : ℕ) (x : Fin 3 → ZMod 2) (i : Fin 3) (r : Fin k) :
    (portTriangleGraph k).degree (x, i, r) = 2 + k * (portFinset i).card := by
  let fInt : Fin 3 ↪ (Fin 3 → ZMod 2) × Fin 3 × Fin k :=
    { toFun := fun j ↦ (x, j, r)
      inj' := fun j₁ j₂ h ↦ by simpa using h }
  let fExt : (Fin 3 → ZMod 2) × Fin k ↪ (Fin 3 → ZMod 2) × Fin 3 × Fin k :=
    { toFun := fun p ↦ (x + p.1, i, p.2)
      inj' := fun p₁ p₂ h ↦ by
        rcases p₁ with ⟨a₁, s₁⟩
        rcases p₂ with ⟨a₂, s₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (add_left_cancel h.1) h.2.2 }
  let sInt : Finset ((Fin 3 → ZMod 2) × Fin 3 × Fin k) :=
    ((Finset.univ : Finset (Fin 3)).erase i).map fInt
  let sExt : Finset ((Fin 3 → ZMod 2) × Fin 3 × Fin k) :=
    ((portFinset i) ×ˢ (Finset.univ : Finset (Fin k))).map fExt
  have hdisj : Disjoint sInt sExt := by
    rw [Finset.disjoint_left]
    intro v hvInt hvExt
    rcases Finset.mem_map.mp hvInt with ⟨j, _, rfl⟩
    rcases Finset.mem_map.mp hvExt with ⟨⟨a, s⟩, ha, heq⟩
    have ha_mem : a ∈ portFinset i := (Finset.mem_product.mp ha).1
    have hx_eq : x + a = x := congrArg Prod.fst heq
    have ha0 : a = 0 := by
      have h := congrArg (x + ·) hx_eq
      simpa [← add_assoc, add_self_eq_zero_binary] using h
    exact ne_zero_of_mem_portFinset ha_mem ha0
  have hneigh : (portTriangleGraph k).neighborFinset (x, i, r) = sInt ∪ sExt := by
    ext ⟨y, j, s⟩
    constructor
    · intro hadj
      rw [mem_neighborFinset] at hadj
      rcases portTriangleGraph_adj.mp hadj with ⟨h1, h2, h3⟩ | ⟨_, h2, h3⟩
      · refine Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨j, Finset.mem_erase.mpr ⟨h3.symm, Finset.mem_univ j⟩, ?_⟩)
        change (x, j, r) = (y, j, s)
        exact Prod.ext h1 (Prod.ext rfl h2)
      · refine Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨(x + y, s), Finset.mem_product.mpr ⟨?_, Finset.mem_univ s⟩, ?_⟩)
        · simpa using h3
        · change (x + (x + y), i, s) = (y, j, s)
          rw [← add_assoc, add_self_eq_zero_binary, zero_add]
          exact Prod.ext rfl (Prod.ext h2 rfl)
    · intro hv
      rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hv with hvInt | hvExt
      · rcases Finset.mem_map.mp hvInt with ⟨j', hj', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        exact portTriangleGraph_adj_internal (Finset.mem_erase.mp hj').1.symm
      · rcases Finset.mem_map.mp hvExt with ⟨⟨a, s'⟩, ha, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        refine portTriangleGraph_adj_external ?_
        simpa [← add_assoc, add_self_eq_zero_binary] using (Finset.mem_product.mp ha).1
  have hcardInt : sInt.card = 2 := by
    simp [sInt, Finset.card_erase_of_mem]
  have hcardExt : sExt.card = k * (portFinset i).card := by
    simp [sExt, Finset.card_product, mul_comm]
  rw [← card_neighborFinset_eq_degree, hneigh, Finset.card_union_of_disjoint hdisj,
    hcardInt, hcardExt]

/-- Every port-`0` vertex `(x, 0, r)` in `portTriangleGraph k` has degree `2 + 2 * k`. -/
theorem degree_portTriangleGraph_zero (k : ℕ) (x : Fin 3 → ZMod 2) (r : Fin k) :
    (portTriangleGraph k).degree (x, 0, r) = 2 + 2 * k := by
  rw [degree_portTriangleGraph, card_portFinset_zero, mul_comm]

/-- Every port-`1` vertex `(x, 1, r)` in `portTriangleGraph k` has degree `2 + 3 * k`. -/
theorem degree_portTriangleGraph_one (k : ℕ) (x : Fin 3 → ZMod 2) (r : Fin k) :
    (portTriangleGraph k).degree (x, 1, r) = 2 + 3 * k := by
  rw [degree_portTriangleGraph, card_portFinset_one, mul_comm]

/-- Every port-`2` vertex `(x, 2, r)` in `portTriangleGraph k` has degree `2 + 2 * k`. -/
theorem degree_portTriangleGraph_two (k : ℕ) (x : Fin 3 → ZMod 2) (r : Fin k) :
    (portTriangleGraph k).degree (x, 2, r) = 2 + 2 * k := by
  rw [degree_portTriangleGraph, card_portFinset_two, mul_comm]

/-- The `r`-th layer `L_r` of `portTriangleGraph k`, consisting of all vertices with layer
coordinate `r`. -/
def layerSet (k : ℕ) (r : Fin k) : Set ((Fin 3 → ZMod 2) × Fin 3 × Fin k) :=
  {v | v.2.2 = r}

/-- Definitional unfolding of `SimpleGraph.layerSet`. -/
theorem layerSet_def (k : ℕ) (r : Fin k) :
    layerSet k r = {v : (Fin 3 → ZMod 2) × Fin 3 × Fin k | v.2.2 = r} := rfl

/-- Decidability of membership in `SimpleGraph.layerSet`. -/
instance instDecidablePredMemLayerSet (k : ℕ) (r : Fin k) :
    DecidablePred (· ∈ layerSet k r) :=
  fun v ↦ inferInstanceAs (Decidable (v.2.2 = r))

@[simp]
theorem mem_layerSet {k : ℕ} {r : Fin k} {v : (Fin 3 → ZMod 2) × Fin 3 × Fin k} :
    v ∈ layerSet k r ↔ v.2.2 = r :=
  Iff.rfl

/-- Graph isomorphism between the subgraph of `portTriangleGraph k` induced by `layerSet k r`
and `portTriangleGraph 1`. -/
def induceLayerIsoOne (k : ℕ) (r : Fin k) :
    (portTriangleGraph k).induce (layerSet k r) ≃g portTriangleGraph 1 where
  toFun v := (v.1.1, v.1.2.1, 0)
  invFun w := ⟨(w.1, w.2.1, r), rfl⟩
  left_inv v := Subtype.ext (Prod.ext rfl (Prod.ext rfl v.2.symm))
  right_inv w := Prod.ext rfl (Prod.ext rfl (Fin.eq_zero w.2.2).symm)
  map_rel_iff' {u v} := by
    have hu : u.1.2.2 = r := u.2
    have hv : v.1.2.2 = r := v.2
    change (portTriangleGraph 1).Adj (u.1.1, u.1.2.1, 0) (v.1.1, v.1.2.1, 0) ↔
      (portTriangleGraph k).Adj u.1 v.1
    simp [hu, hv]

@[simp]
theorem induceLayerIsoOne_apply (k : ℕ) (r : Fin k) (v : layerSet k r) :
    induceLayerIsoOne k r v = (v.1.1, v.1.2.1, 0) := rfl

@[simp]
theorem induceLayerIsoOne_symm_apply (k : ℕ) (r : Fin k)
    (w : (Fin 3 → ZMod 2) × Fin 3 × Fin 1) :
    (induceLayerIsoOne k r).symm w = ⟨(w.1, w.2.1, r), rfl⟩ := rfl

/-- Every layer `layerSet k r` has cardinality `24`. -/
theorem card_layerSet (k : ℕ) (r : Fin k) : Fintype.card (layerSet k r) = 24 := by
  rw [(induceLayerIsoOne k r).card_eq, card_portTriangleVertex 1, mul_one]

/-- For every `0 < k`, `portTriangleGraph k` has a nonempty edge set. -/
theorem edgeSet_nonempty_portTriangleGraph {k : ℕ} (hk : 0 < k) :
    (portTriangleGraph k).edgeSet.Nonempty :=
  ⟨s((0, 0, ⟨0, hk⟩), (0, 1, ⟨0, hk⟩)), portTriangleGraph_adj_internal (by decide)⟩

end SimpleGraph
