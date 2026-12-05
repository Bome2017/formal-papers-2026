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

public import PaperLib.Combinatorics.EdgeColoring.ProperWalk
public import PaperLib.Combinatorics.ExtremalGraphTheory.LocalPancyclicity
public import Papers.arxiv_2605_21165.Construction

/-!
# Vertex-Pancyclicity of the Graphs $G_k$

Formalization of Subsection 3.3 of Leyou Xu and Bo Zhou, *On $k$-connected
vertex-pancyclic graphs without pancyclic edges* (`arXiv:2605.21165`), proving that
`SimpleGraph.portTriangleGraph k` ($G_k$) is vertex-pancyclic for every positive integer $k$:

1. **Short cycles ($3 \le m \le 6$)**: Every vertex of $G_k$ lies in cycles of lengths
   $3, 4, 5, 6$ (`SimpleGraph.exists_isCycle_short_portTriangleGraph`).
2. **Auxiliary edge-colored graph $R_k$**: On `(Fin 3 → ZMod 2) × Fin k`, we define
   `SimpleGraph.auxColorGraph k` ($R_k$) and its $3$-edge coloring
   `SimpleGraph.auxEdgeColoring k`, and construct a properly colored $q$-cycle through every
   vertex for all $3 \le q \le 8 k$ by gluing translated layer-copies of six base paths
   $L_3, \dots, L_8$ (`SimpleGraph.exists_isProperlyColoredCycle_auxColorGraph`).
3. **Lifting and global vertex-pancyclicity**: Every properly colored $q$-cycle in $R_k$ lifts to
   $m$-cycles in $G_k$ for all $2 q < m \le 3 q$ through any prescribed port
   (`SimpleGraph.exists_isCycle_of_isProperlyColoredCycle_auxColorGraph`), yielding
   `SimpleGraph.isVertexPancyclic_portTriangleGraph`.

## Main declarations

- `SimpleGraph.exists_isCycle_short_portTriangleGraph`: short cycles of lengths `3..6` at any
  vertex of `portTriangleGraph k`.
- `SimpleGraph.auxColorGraph`, `SimpleGraph.auxColorGraph_def`, `SimpleGraph.auxColorGraph_adj`,
  `SimpleGraph.instDecidableRelAuxColorGraph`: the auxiliary graph `R_k` and its adjacency API.
- `SimpleGraph.auxEdgeColoring`, `SimpleGraph.auxEdgeColoring_def`,
  `SimpleGraph.auxEdgeColoring_get`: the `Fin 3`-edge coloring of `R_k`.
- `SimpleGraph.exists_isProperlyColoredCycle_auxColorGraph`: properly colored `q`-cycles in `R_k`
  for all `3 ≤ q ≤ 8 * k`.
- `SimpleGraph.exists_isCycle_of_isProperlyColoredCycle_auxColorGraph`,
  `SimpleGraph.exists_isCycle_of_isProperlyColoredCycle_auxColorGraph_mem_support`: lifting properly
  colored `q`-cycles in `R_k` to `m`-cycles in `G_k` for `2 * q < m ≤ 3 * q`.
- `SimpleGraph.isVertexPancyclic_portTriangleGraph`: `(portTriangleGraph k).IsVertexPancyclic`
  for `0 < k`.

## Source correspondence

`pancyclic0518.tex`, Subsection 3.3 (`\label{sec:vertex}`,
lines 603–765):
- Lemma 5 (`\label{lem:short-cycles}`, lines 607–657):
  `SimpleGraph.exists_isCycle_short_portTriangleGraph`.
- Auxiliary graph $R_k$ and coloring (lines 661–671): `SimpleGraph.auxColorGraph`,
  `SimpleGraph.auxEdgeColoring`.
- Lemma 6 (`\label{lem:proper-cycles}`, lines 674–726):
  `SimpleGraph.exists_isProperlyColoredCycle_auxColorGraph`.
- Lemma 7 (`\label{lem:lift}`, lines 728–750):
  `SimpleGraph.exists_isCycle_of_isProperlyColoredCycle_auxColorGraph`,
  `SimpleGraph.exists_isCycle_of_isProperlyColoredCycle_auxColorGraph_mem_support`.
- Proposition 2 (`\label{prop:vertex-pancyclic}`, lines 752–764):
  `SimpleGraph.isVertexPancyclic_portTriangleGraph`.

## Formalization Notes

No mathematical errata. Minor typographical slips in the source prose—such as writing $x^r$ for
$x^{(r)}$, "$c_{j-1}$-extremal" for "$c_{j-1}$-external", $R_t$ and $G_t$ for $R_k$ and $G_k$,
and reusing $k$ as the third port index in the $6$-cycle proof—do not affect the statements or
proofs.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Characteristic-two and walk helper lemmas -/

private lemma add_eq_zero_iff_binary {a b : Fin 3 → ZMod 2} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (a + ·) h
    simpa [← add_assoc, add_self_eq_zero_binary] using h'.symm
  · rintro rfl
    exact add_self_eq_zero_binary a

private lemma add_left_add_eq_binary (x a : Fin 3 → ZMod 2) : x + (x + a) = a := by
  rw [← add_assoc, add_self_eq_zero_binary, zero_add]

private lemma add_add_left_eq_binary (x a : Fin 3 → ZMod 2) : (x + a) + x = a := by
  rw [add_comm (x + a) x, add_left_add_eq_binary]

private lemma add_add_add_eq_binary (x a b : Fin 3 → ZMod 2) : (x + a) + (x + b) = a + b := by
  rw [add_add_add_comm, add_self_eq_zero_binary, zero_add]

private lemma add_add_right_eq_binary (a b : Fin 3 → ZMod 2) : a + (a + b) = b :=
  add_left_add_eq_binary a b

private lemma add_right_add_eq_binary (a b : Fin 3 → ZMod 2) : (a + b) + b = a := by
  rw [add_assoc, add_self_eq_zero_binary, add_zero]

private lemma isCycle_cons_of_support_nodup {V : Type*} {G : SimpleGraph V} {u v : V}
    {h : G.Adj u v} {p : G.Walk v u} (hp : p.support.Nodup) (hlen : 2 ≤ p.length) :
    (Walk.cons h p).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp only [Walk.length_cons]; omega⟩
  simpa [Walk.isPath_def] using hp

private lemma isCycle_of_support_dropLast_nodup {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc3 : 3 ≤ c.length) (hnd : c.support.dropLast.Nodup) : c.IsCycle := by
  have hnil : ¬ c.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  rw [Walk.isCycle_iff_isPath_dropLast_and_le_length, Walk.isPath_def, Walk.support_dropLast hnil]
  exact ⟨hnd, hc3⟩

private lemma support_dropLast_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  rw [Walk.support_append_eq_support_dropLast_append,
    List.dropLast_append_of_ne_nil (Walk.support_ne_nil q)]

private lemma sum_add_ite_lt {s a m : ℕ} (hm : m ≤ s) :
    ∑ j ∈ Finset.range s, (a + if j < m then 1 else 0) = s * a + m := by
  rw [Finset.sum_add_distrib]
  have hflt : Finset.filter (· < m) (Finset.range s) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hflt]

/-! ### 2. Short cycles in `G_k` (Lemma 5) -/

private lemma exists_isCycle_three_portTriangleGraph {k : ℕ} (x : Fin 3 → ZMod 2) (i : Fin 3)
    (r : Fin k) :
    ∃ c : (portTriangleGraph k).Walk (x, i, r) (x, i, r), c.IsCycle ∧ c.length = 3 := by
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have hjl : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hli : i + 2 ≠ i := by fin_cases i <;> decide
  let p : (portTriangleGraph k).Walk (x, i + 1, r) (x, i, r) :=
    Walk.cons (portTriangleGraph_adj_internal hjl)
      (Walk.cons (portTriangleGraph_adj_internal hli) .nil)
  refine ⟨Walk.cons (portTriangleGraph_adj_internal hij) p,
    isCycle_cons_of_support_nodup ?_ (by simp [p]), rfl⟩
  simp [p, hjl, hli, hij.symm]

private lemma exists_isCycle_four_portTriangleGraph {k : ℕ} (x : Fin 3 → ZMod 2) {i : Fin 3}
    (r : Fin k) {a b : Fin 3 → ZMod 2} (ha : a ∈ portFinset i) (hb : b ∈ portFinset i)
    (hab : a ≠ b) :
    ∃ c : (portTriangleGraph k).Walk (x, i, r) (x, i, r), c.IsCycle ∧ c.length = 4 := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_portFinset ha
  have hb0 : b ≠ 0 := ne_zero_of_mem_portFinset hb
  have hab0 : a + b ≠ 0 := mt add_eq_zero_iff_binary.mp hab
  have h01 : (portTriangleGraph k).Adj (x, i, r) (x + a, i, r) :=
    portTriangleGraph_adj_external (by simpa [add_left_add_eq_binary] using ha)
  have h12 : (portTriangleGraph k).Adj (x + a, i, r) (x + (a + b), i, r) :=
    portTriangleGraph_adj_external (by
      simpa [add_add_add_eq_binary, add_add_right_eq_binary] using hb)
  have h23 : (portTriangleGraph k).Adj (x + (a + b), i, r) (x + b, i, r) :=
    portTriangleGraph_adj_external (by
      simpa [add_add_add_eq_binary, add_right_add_eq_binary] using ha)
  have h30 : (portTriangleGraph k).Adj (x + b, i, r) (x, i, r) :=
    portTriangleGraph_adj_external (by simpa [add_add_left_eq_binary] using hb)
  let p : (portTriangleGraph k).Walk (x + a, i, r) (x, i, r) :=
    Walk.cons h12 (Walk.cons h23 (Walk.cons h30 .nil))
  refine ⟨Walk.cons h01 p, isCycle_cons_of_support_nodup ?_ (by simp [p]), rfl⟩
  have h12' : x + a ≠ x + (a + b) := by
    intro h; exact hb0 (by simpa using add_left_cancel h)
  have h13' : x + a ≠ x + b := fun h ↦ hab (add_left_cancel h)
  have h10' : x + a ≠ x := by simpa using ha0
  have h23' : x + (a + b) ≠ x + b := by
    intro h; exact ha0 (by simpa [add_comm] using add_left_cancel h)
  have h20' : x + (a + b) ≠ x := by simpa using hab0
  have h30' : x + b ≠ x := by simpa using hb0
  simp [p, h12', h13', h10', h23', h20', h30']

private lemma exists_isCycle_five_portTriangleGraph {k : ℕ} (x : Fin 3 → ZMod 2) {i : Fin 3}
    (r : Fin k) {a b : Fin 3 → ZMod 2} (ha : a ∈ portFinset i) (hb : b ∈ portFinset i)
    (hab : a ≠ b) :
    ∃ c : (portTriangleGraph k).Walk (x, i, r) (x, i, r), c.IsCycle ∧ c.length = 5 := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_portFinset ha
  have hb0 : b ≠ 0 := ne_zero_of_mem_portFinset hb
  have hab0 : a + b ≠ 0 := mt add_eq_zero_iff_binary.mp hab
  let j : Fin 3 := portColor (a + b)
  have hab_mem : a + b ∈ portFinset j := mem_portFinset_portColor_of_ne_zero hab0
  have hij : i ≠ j := by
    intro heq
    exact Set.isSumFree_iff.mp (isSumFree_portFinset i) ha hb (heq ▸ hab_mem)
  have h01 : (portTriangleGraph k).Adj (x, i, r) (x + a, i, r) :=
    portTriangleGraph_adj_external (by simpa [add_left_add_eq_binary] using ha)
  have h12 : (portTriangleGraph k).Adj (x + a, i, r) (x + a, j, r) :=
    portTriangleGraph_adj_internal hij
  have h23 : (portTriangleGraph k).Adj (x + a, j, r) (x + b, j, r) :=
    portTriangleGraph_adj_external (by simpa [add_add_add_eq_binary] using hab_mem)
  have h34 : (portTriangleGraph k).Adj (x + b, j, r) (x + b, i, r) :=
    portTriangleGraph_adj_internal hij.symm
  have h40 : (portTriangleGraph k).Adj (x + b, i, r) (x, i, r) :=
    portTriangleGraph_adj_external (by simpa [add_add_left_eq_binary] using hb)
  let p : (portTriangleGraph k).Walk (x + a, i, r) (x, i, r) :=
    Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h40 .nil)))
  refine ⟨Walk.cons h01 p, isCycle_cons_of_support_nodup ?_ (by simp [p]), rfl⟩
  have hax : x + a ≠ x := by simpa using ha0
  have hbx : x + b ≠ x := by simpa using hb0
  have hab' : x + a ≠ x + b := fun h ↦ hab (add_left_cancel h)
  simp [p, hij, hij.symm, hax, hbx, hab']

private lemma exists_isCycle_six_portTriangleGraph_aux {k : ℕ} (x : Fin 3 → ZMod 2)
    {i j l : Fin 3} (r : Fin k) {a b : Fin 3 → ZMod 2}
    (ha : a ∈ portFinset i) (hb : b ∈ portFinset j) (hab : a + b ∈ portFinset l)
    (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) :
    ∃ c : (portTriangleGraph k).Walk (x, i, r) (x, i, r), c.IsCycle ∧ c.length = 6 := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_portFinset ha
  have hb0 : b ≠ 0 := ne_zero_of_mem_portFinset hb
  have hab_ne : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp (disjoint_portFinset hij) ha hb
  have h01 : (portTriangleGraph k).Adj (x, i, r) (x, j, r) :=
    portTriangleGraph_adj_internal hij
  have h12 : (portTriangleGraph k).Adj (x, j, r) (x + b, j, r) :=
    portTriangleGraph_adj_external (by simpa [add_left_add_eq_binary] using hb)
  have h23 : (portTriangleGraph k).Adj (x + b, j, r) (x + b, l, r) :=
    portTriangleGraph_adj_internal hjl
  have h34 : (portTriangleGraph k).Adj (x + b, l, r) (x + a, l, r) :=
    portTriangleGraph_adj_external (by
      simpa [add_add_add_eq_binary, add_comm b a] using hab)
  have h45 : (portTriangleGraph k).Adj (x + a, l, r) (x + a, i, r) :=
    portTriangleGraph_adj_internal hli
  have h50 : (portTriangleGraph k).Adj (x + a, i, r) (x, i, r) :=
    portTriangleGraph_adj_external (by simpa [add_add_left_eq_binary] using ha)
  let p : (portTriangleGraph k).Walk (x, j, r) (x, i, r) :=
    Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 (Walk.cons h50 .nil))))
  refine ⟨Walk.cons h01 p, isCycle_cons_of_support_nodup ?_ (by simp [p]), rfl⟩
  have hax : x + a ≠ x := by simpa using ha0
  have hbx : x + b ≠ x := by simpa using hb0
  have hxb : x ≠ x + b := hbx.symm
  have hxa : x ≠ x + a := hax.symm
  have hba : x + b ≠ x + a := fun h ↦ hab_ne (add_left_cancel h).symm
  simp [p, hij.symm, hjl, hli, hax, hbx, hxb, hxa, hba]

private lemma exists_isCycle_six_portTriangleGraph {k : ℕ} (x : Fin 3 → ZMod 2) (i : Fin 3)
    (r : Fin k) :
    ∃ c : (portTriangleGraph k).Walk (x, i, r) (x, i, r), c.IsCycle ∧ c.length = 6 := by
  fin_cases i
  · exact exists_isCycle_six_portTriangleGraph_aux x r (j := 1) (l := 2)
      (a := ![0, 1, 0]) (b := ![0, 0, 1]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact exists_isCycle_six_portTriangleGraph_aux x r (j := 0) (l := 2)
      (a := ![0, 0, 1]) (b := ![0, 1, 0]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact exists_isCycle_six_portTriangleGraph_aux x r (j := 1) (l := 0)
      (a := ![0, 1, 1]) (b := ![0, 0, 1]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- Every vertex of `portTriangleGraph k` lies in a cycle of every length `m` with `3 ≤ m ≤ 6`. -/
theorem exists_isCycle_short_portTriangleGraph {k : ℕ}
    (v : (Fin 3 → ZMod 2) × Fin 3 × Fin k) {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    ∃ c : (portTriangleGraph k).Walk v v, c.IsCycle ∧ c.length = m := by
  rcases v with ⟨x, i, r⟩
  have hcard : 1 < (portFinset i).card := by
    have := two_le_card_portFinset i
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with rfl | rfl | rfl | rfl
  · exact exists_isCycle_three_portTriangleGraph x i r
  · exact exists_isCycle_four_portTriangleGraph x r ha hb hab
  · exact exists_isCycle_five_portTriangleGraph x r ha hb hab
  · exact exists_isCycle_six_portTriangleGraph x i r

/-! ### 3. Auxiliary edge-colored graph `R_k` -/

/-- The auxiliary graph `R_k` on `(Fin 3 → ZMod 2) × Fin k`, where two vertices `(x, r)` and
`(y, s)` are adjacent if and only if `x ≠ y`. -/
def auxColorGraph (k : ℕ) : SimpleGraph ((Fin 3 → ZMod 2) × Fin k) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional expansion of `SimpleGraph.auxColorGraph`. -/
theorem auxColorGraph_def (k : ℕ) :
    auxColorGraph k =
      { Adj := fun u v ↦ u.1 ≠ v.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ } :=
  rfl

/-- Adjacency characterization in `SimpleGraph.auxColorGraph`. -/
@[simp, grind =]
theorem auxColorGraph_adj {k : ℕ} {u v : (Fin 3 → ZMod 2) × Fin k} :
    (auxColorGraph k).Adj u v ↔ u.1 ≠ v.1 :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.auxColorGraph`. -/
instance instDecidableRelAuxColorGraph (k : ℕ) : DecidableRel (auxColorGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

/-- The canonical `Fin 3`-edge labeling of `auxColorGraph k`, assigning to each edge
`(x, r) ~ (y, s)` the unique port color `portColor (x + y)`. -/
def auxEdgeColoring (k : ℕ) : (auxColorGraph k).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦ portColor (u.1 + v.1)) (fun u v _ ↦ by rw [add_comm])

/-- Definitional expansion of `SimpleGraph.auxEdgeColoring`. -/
theorem auxEdgeColoring_def (k : ℕ) :
    auxEdgeColoring k =
      EdgeLabeling.mk (fun u v _ ↦ portColor (u.1 + v.1))
        (fun u v _ ↦ by rw [add_comm]) :=
  rfl

/-- Evaluation of `SimpleGraph.auxEdgeColoring` on an adjacent pair `(u, v)`. -/
@[simp]
theorem auxEdgeColoring_get {k : ℕ} {u v : (Fin 3 → ZMod 2) × Fin k}
    (h : (auxColorGraph k).Adj u v) :
    (auxEdgeColoring k).get u v h = portColor (u.1 + v.1) :=
  rfl

private lemma add_mem_portFinset_auxEdgeColoring_get {k : ℕ} {u v : (Fin 3 → ZMod 2) × Fin k}
    (h : (auxColorGraph k).Adj u v) :
    u.1 + v.1 ∈ portFinset ((auxEdgeColoring k).get u v h) := by
  have hne : u.1 + v.1 ≠ 0 := mt add_eq_zero_iff_binary.mp (auxColorGraph_adj.mp h)
  rw [auxEdgeColoring_get]
  exact mem_portFinset_portColor_of_ne_zero hne

/-! ### 4. Properly colored cycles in `R_k` (Lemma 6) -/

private def auxBaseEnd : Fin 6 → (Fin 3 → ZMod 2)
  | 0 | 1 => ![0, 1, 1]
  | 2 | 3 | 4 | 5 => ![1, 1, 1]

private def auxBaseWalk0 : (auxColorGraph 1).Walk (0, 0) (![0, 1, 1], 0) :=
  Walk.cons (v := (![0, 0, 1], 0)) (by decide) (Walk.cons (by decide) .nil)

private def auxBaseWalk1 : (auxColorGraph 1).Walk (0, 0) (![0, 1, 1], 0) :=
  Walk.cons (v := (![0, 0, 1], 0)) (by decide)
    (Walk.cons (v := (![0, 1, 0], 0)) (by decide) (Walk.cons (by decide) .nil))

private def auxBaseWalk2 : (auxColorGraph 1).Walk (0, 0) (![1, 1, 1], 0) :=
  Walk.cons (v := (![0, 0, 1], 0)) (by decide)
    (Walk.cons (v := (![0, 1, 0], 0)) (by decide)
      (Walk.cons (v := (![0, 1, 1], 0)) (by decide) (Walk.cons (by decide) .nil)))

private def auxBaseWalk3 : (auxColorGraph 1).Walk (0, 0) (![1, 1, 1], 0) :=
  Walk.cons (v := (![0, 0, 1], 0)) (by decide)
    (Walk.cons (v := (![0, 1, 0], 0)) (by decide)
      (Walk.cons (v := (![1, 0, 0], 0)) (by decide)
        (Walk.cons (v := (![0, 1, 1], 0)) (by decide) (Walk.cons (by decide) .nil))))

private def auxBaseWalk4 : (auxColorGraph 1).Walk (0, 0) (![1, 1, 1], 0) :=
  Walk.cons (v := (![0, 0, 1], 0)) (by decide)
    (Walk.cons (v := (![0, 1, 0], 0)) (by decide)
      (Walk.cons (v := (![0, 1, 1], 0)) (by decide)
        (Walk.cons (v := (![1, 0, 0], 0)) (by decide)
          (Walk.cons (v := (![1, 0, 1], 0)) (by decide) (Walk.cons (by decide) .nil)))))

private def auxBaseWalk5 : (auxColorGraph 1).Walk (0, 0) (![1, 1, 1], 0) :=
  Walk.cons (v := (![0, 0, 1], 0)) (by decide)
    (Walk.cons (v := (![0, 1, 0], 0)) (by decide)
      (Walk.cons (v := (![0, 1, 1], 0)) (by decide)
        (Walk.cons (v := (![1, 0, 0], 0)) (by decide)
          (Walk.cons (v := (![1, 0, 1], 0)) (by decide)
            (Walk.cons (v := (![1, 1, 0], 0)) (by decide) (Walk.cons (by decide) .nil))))))

private def auxBaseWalk : ∀ j : Fin 6, (auxColorGraph 1).Walk (0, 0) (auxBaseEnd j, 0)
  | 0 => auxBaseWalk0
  | 1 => auxBaseWalk1
  | 2 => auxBaseWalk2
  | 3 => auxBaseWalk3
  | 4 => auxBaseWalk4
  | 5 => auxBaseWalk5

private lemma auxBaseWalk_isPath (j : Fin 6) : (auxBaseWalk j).IsPath := by
  rw [Walk.isPath_def]
  fin_cases j <;> dsimp only <;>
    simp only [auxBaseWalk, auxBaseWalk0, auxBaseWalk1, auxBaseWalk2, auxBaseWalk3, auxBaseWalk4,
      auxBaseWalk5, auxBaseEnd, Walk.support_cons, Walk.support_nil] <;>
    decide

private lemma auxBaseWalk_length (j : Fin 6) : (auxBaseWalk j).length = j.val + 2 := by
  fin_cases j <;> dsimp only <;> rfl

private lemma auxBaseEnd_mem_portFinset_two (j : Fin 6) : auxBaseEnd j ∈ portFinset 2 := by
  fin_cases j <;> dsimp only [auxBaseEnd] <;> decide

private lemma auxBaseWalk_isProperlyColored (j : Fin 6) :
    (auxBaseWalk j).IsProperlyColored (auxEdgeColoring 1) := by
  fin_cases j <;> dsimp only <;>
    simp only [auxBaseWalk, auxBaseWalk0, auxBaseWalk1, auxBaseWalk2, auxBaseWalk3, auxBaseWalk4,
      auxBaseWalk5, auxBaseEnd, Walk.isProperlyColored_cons, Walk.isProperlyColored_nil,
      Walk.firstEdgeColor?_cons, Walk.firstEdgeColor?_nil, Option.mem_def, Option.some.injEq,
      and_true, ← EdgeLabeling.get_eq, auxEdgeColoring_get] <;>
    decide

private lemma auxBaseWalk_firstEdgeColor (j : Fin 6) :
    (auxBaseWalk j).firstEdgeColor? (auxEdgeColoring 1) = some 1 := by
  fin_cases j <;> dsimp only <;>
    simp only [auxBaseWalk, auxBaseWalk0, auxBaseWalk1, auxBaseWalk2, auxBaseWalk3, auxBaseWalk4,
      auxBaseWalk5, auxBaseEnd, Walk.firstEdgeColor?_cons, ← EdgeLabeling.get_eq,
      auxEdgeColoring_get] <;>
    decide

private lemma auxBaseWalk_lastEdgeColor_ne_two (j : Fin 6) :
    ∀ a ∈ (auxBaseWalk j).lastEdgeColor? (auxEdgeColoring 1), a ≠ 2 := by
  intro a ha
  fin_cases j <;> dsimp only at ha ⊢ <;>
    · simp only [auxBaseWalk, auxBaseWalk0, auxBaseWalk1, auxBaseWalk2, auxBaseWalk3,
        auxBaseWalk4, auxBaseWalk5, auxBaseEnd, Walk.lastEdgeColor?_cons,
        Walk.lastEdgeColor?_nil, Option.mem_def, ← EdgeLabeling.get_eq,
        auxEdgeColoring_get] at ha
      revert a ha
      decide

private def auxTranslateLayerHom (k : ℕ) (x : Fin 3 → ZMod 2) (r : Fin k) :
    auxColorGraph 1 →g auxColorGraph k where
  toFun u := (x + u.1, r)
  map_rel' {u v} huv := by
    simp only [auxColorGraph_adj] at huv ⊢
    exact fun h ↦ huv (add_left_cancel h)

private lemma auxTranslateLayerHom_apply (k : ℕ) (x : Fin 3 → ZMod 2) (r : Fin k)
    (u : (Fin 3 → ZMod 2) × Fin 1) :
    auxTranslateLayerHom k x r u = (x + u.1, r) :=
  rfl

private lemma auxTranslateLayerHom_injective (k : ℕ) (x : Fin 3 → ZMod 2) (r : Fin k) :
    Function.Injective (auxTranslateLayerHom k x r) := by
  intro u v h
  have hfst : x + u.1 = x + v.1 := congrArg Prod.fst h
  exact Prod.ext (add_left_cancel hfst) (Subsingleton.elim u.2 v.2)

private lemma pullback_auxEdgeColoring (k : ℕ) (x : Fin 3 → ZMod 2) (r : Fin k) :
    (auxEdgeColoring k).pullback (auxTranslateLayerHom k x r) = auxEdgeColoring 1 := by
  refine EdgeLabeling.ext_get fun u v huv ↦ ?_
  rw [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
  change (auxEdgeColoring k).get ((auxTranslateLayerHom k x r) u)
    ((auxTranslateLayerHom k x r) v) ((auxTranslateLayerHom k x r).map_adj huv) =
    (auxEdgeColoring 1).get u v huv
  rw [auxEdgeColoring_get, auxEdgeColoring_get, auxTranslateLayerHom_apply,
    auxTranslateLayerHom_apply, add_add_add_eq_binary]

private def auxChunkPath {k : ℕ} (x : Fin 3 → ZMod 2) (r : Fin k) (j : Fin 6) :
    (auxColorGraph k).Walk (x, r) (x + auxBaseEnd j, r) :=
  ((auxBaseWalk j).map (auxTranslateLayerHom k x r)).copy
    (by rw [auxTranslateLayerHom_apply, add_zero])
    (auxTranslateLayerHom_apply k x r (auxBaseEnd j, 0))

private lemma auxChunkPath_length {k : ℕ} (x : Fin 3 → ZMod 2) (r : Fin k) (j : Fin 6) :
    (auxChunkPath x r j).length = j.val + 2 := by
  rw [auxChunkPath, Walk.length_copy, Walk.length_map, auxBaseWalk_length]

private lemma auxChunkPath_not_nil {k : ℕ} (x : Fin 3 → ZMod 2) (r : Fin k) (j : Fin 6) :
    ¬ (auxChunkPath x r j).Nil :=
  Walk.not_nil_iff_lt_length.mpr (by rw [auxChunkPath_length]; omega)

private lemma auxChunkPath_support_nodup {k : ℕ} (x : Fin 3 → ZMod 2) (r : Fin k) (j : Fin 6) :
    (auxChunkPath x r j).support.Nodup := by
  rw [auxChunkPath, Walk.support_copy, ← Walk.isPath_def]
  exact (auxBaseWalk_isPath j).map (auxTranslateLayerHom_injective k x r)

private lemma auxChunkPath_snd_eq {k : ℕ} (x : Fin 3 → ZMod 2) (r : Fin k) (j : Fin 6)
    {w : (Fin 3 → ZMod 2) × Fin k} (hw : w ∈ (auxChunkPath x r j).support) : w.2 = r := by
  rw [auxChunkPath, Walk.support_copy, Walk.support_map, List.mem_map] at hw
  rcases hw with ⟨u, _, rfl⟩
  rfl

private lemma auxChunkPath_isProperlyColored {k : ℕ} (x : Fin 3 → ZMod 2) (r : Fin k) (j : Fin 6) :
    (auxChunkPath x r j).IsProperlyColored (auxEdgeColoring k) := by
  rw [auxChunkPath, Walk.isProperlyColored_copy]
  refine Walk.IsProperlyColored.map ?_
  rw [pullback_auxEdgeColoring]
  exact auxBaseWalk_isProperlyColored j

private lemma auxChunkPath_firstEdgeColor {k : ℕ} (x : Fin 3 → ZMod 2) (r : Fin k) (j : Fin 6) :
    (auxChunkPath x r j).firstEdgeColor? (auxEdgeColoring k) = some 1 := by
  rw [auxChunkPath, Walk.firstEdgeColor?_copy, Walk.firstEdgeColor?_map,
    pullback_auxEdgeColoring, auxBaseWalk_firstEdgeColor]

private lemma auxChunkPath_lastEdgeColor_ne_two {k : ℕ} (x : Fin 3 → ZMod 2) (r : Fin k)
    (j : Fin 6) :
    ∀ a ∈ (auxChunkPath x r j).lastEdgeColor? (auxEdgeColoring k), a ≠ 2 := by
  rw [auxChunkPath, Walk.lastEdgeColor?_copy, Walk.lastEdgeColor?_map, pullback_auxEdgeColoring]
  exact auxBaseWalk_lastEdgeColor_ne_two j

private lemma auxChunkPath_end_adj {k : ℕ} (x : Fin 3 → ZMod 2) (r r' : Fin k) (j : Fin 6) :
    (auxColorGraph k).Adj (x + auxBaseEnd j, r) (x, r') := by
  rw [auxColorGraph_adj]
  intro heq
  have h0 : auxBaseEnd j = 0 := by simpa using heq
  exact zero_notMem_portFinset 2 (h0 ▸ auxBaseEnd_mem_portFinset_two j)

private def auxChunkWalk {k : ℕ} (x : Fin 3 → ZMod 2) (r r' : Fin k) (j : Fin 6) :
    (auxColorGraph k).Walk (x, r) (x, r') :=
  (auxChunkPath x r j).concat (auxChunkPath_end_adj x r r' j)

private lemma auxChunkWalk_length {k : ℕ} (x : Fin 3 → ZMod 2) (r r' : Fin k) (j : Fin 6) :
    (auxChunkWalk x r r' j).length = j.val + 3 := by
  simp [auxChunkWalk, auxChunkPath_length]

private lemma auxChunkWalk_not_nil {k : ℕ} (x : Fin 3 → ZMod 2) (r r' : Fin k) (j : Fin 6) :
    ¬ (auxChunkWalk x r r' j).Nil :=
  Walk.not_nil_iff_lt_length.mpr (by rw [auxChunkWalk_length]; omega)

private lemma auxChunkWalk_support_dropLast {k : ℕ} (x : Fin 3 → ZMod 2) (r r' : Fin k)
    (j : Fin 6) :
    (auxChunkWalk x r r' j).support.dropLast = (auxChunkPath x r j).support := by
  rw [auxChunkWalk, Walk.support_concat, List.dropLast_concat]

private lemma auxChunkWalk_isProperlyColored {k : ℕ} (x : Fin 3 → ZMod 2) (r r' : Fin k)
    (j : Fin 6) :
    (auxChunkWalk x r r' j).IsProperlyColored (auxEdgeColoring k) := by
  rw [auxChunkWalk, Walk.isProperlyColored_concat]
  refine ⟨auxChunkPath_isProperlyColored x r j, fun a ha ↦ ?_⟩
  rw [← (auxEdgeColoring k).get_eq (x + auxBaseEnd j, r) (x, r')
    (auxChunkPath_end_adj x r r' j), auxEdgeColoring_get, add_add_left_eq_binary]
  have hcol : portColor (auxBaseEnd j) = 2 :=
    (portColor_eq_iff (ne_zero_of_mem_portFinset (auxBaseEnd_mem_portFinset_two j))).mpr
      (auxBaseEnd_mem_portFinset_two j)
  rw [hcol]
  exact auxChunkPath_lastEdgeColor_ne_two x r j a ha

private lemma auxChunkWalk_firstEdgeColor {k : ℕ} (x : Fin 3 → ZMod 2) (r r' : Fin k)
    (j : Fin 6) :
    (auxChunkWalk x r r' j).firstEdgeColor? (auxEdgeColoring k) = some 1 := by
  rw [auxChunkWalk, Walk.firstEdgeColor?_concat_of_not_nil (auxChunkPath_not_nil x r j),
    auxChunkPath_firstEdgeColor]

private lemma auxChunkWalk_lastEdgeColor {k : ℕ} (x : Fin 3 → ZMod 2) (r r' : Fin k)
    (j : Fin 6) :
    (auxChunkWalk x r r' j).lastEdgeColor? (auxEdgeColoring k) = some 2 := by
  rw [auxChunkWalk, Walk.lastEdgeColor?_concat,
    ← (auxEdgeColoring k).get_eq (x + auxBaseEnd j, r) (x, r') (auxChunkPath_end_adj x r r' j),
    auxEdgeColoring_get, add_add_left_eq_binary]
  congr 1
  exact (portColor_eq_iff (ne_zero_of_mem_portFinset (auxBaseEnd_mem_portFinset_two j))).mpr
    (auxBaseEnd_mem_portFinset_two j)

private lemma sum_balanced_chunks {s q : ℕ} (hs : 0 < s) (h3s : 3 * s ≤ q) :
    ∑ j ∈ Finset.range s, (3 + (q - 3 * s) / s + if j < (q - 3 * s) % s then 1 else 0) = q := by
  have hm : (q - 3 * s) % s ≤ s := (Nat.mod_lt _ hs).le
  rw [sum_add_ite_lt hm, mul_add, add_assoc, Nat.div_add_mod]
  omega

private lemma balanced_chunk_le_eight {s q j : ℕ} (hs : 0 < s) (hq8s : q ≤ 8 * s) :
    3 + (q - 3 * s) / s + (if j < (q - 3 * s) % s then 1 else 0) ≤ 8 := by
  have hR : q - 3 * s ≤ 5 * s := by omega
  by_cases hfull : q - 3 * s = 5 * s
  · have hdiv : (q - 3 * s) / s = 5 := by rw [hfull, Nat.mul_div_cancel _ hs]
    have hmod : (q - 3 * s) % s = 0 := by rw [hfull, Nat.mul_mod_left]
    simp [hdiv, hmod]
  · have hlt : q - 3 * s < 5 * s := Nat.lt_of_le_of_ne hR hfull
    have hdiv : (q - 3 * s) / s ≤ 4 := by
      have := (Nat.div_lt_iff_lt_mul hs).mpr hlt
      omega
    split_ifs <;> omega

private lemma sub_three_lt_six {a : ℕ} (ha : a ≤ 8) : a - 3 < 6 := by omega

/-- For every `q` with `3 ≤ q ≤ 8 * k` and every vertex `v` of `auxColorGraph k`, there exists a
properly colored cycle of length `q` based at `v`. -/
theorem exists_isProperlyColoredCycle_auxColorGraph {k : ℕ} {q : ℕ} (hq3 : 3 ≤ q)
    (hqk : q ≤ 8 * k) (v : (Fin 3 → ZMod 2) × Fin k) :
    ∃ c : (auxColorGraph k).Walk v v,
      c.IsProperlyColoredCycle (auxEdgeColoring k) ∧ c.length = q := by
  rcases v with ⟨x, r⟩
  have hk : 0 < k := by omega
  let s : ℕ := (q + 7) / 8
  have hs_pos : 0 < s := by omega
  have hs_le : s ≤ k := by omega
  have h3s : 3 * s ≤ q := by omega
  have hq8s : q ≤ 8 * s := by omega
  let chunkSize : ℕ → ℕ :=
    fun j ↦ 3 + (q - 3 * s) / s + if j < (q - 3 * s) % s then 1 else 0
  let layer : ℕ → Fin k := fun j ↦ r + ⟨j % k, Nat.mod_lt j hk⟩
  have hlayer0 : layer 0 = r := by
    dsimp only [layer]
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt r.isLt]
  have hlayer_inj : ∀ {j₁ j₂ : ℕ}, j₁ < s → j₂ < s → layer j₁ = layer j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    have hfin : (⟨j₁ % k, Nat.mod_lt j₁ hk⟩ : Fin k) = ⟨j₂ % k, Nat.mod_lt j₂ hk⟩ :=
      add_left_cancel heq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hj₁ hs_le),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hj₂ hs_le)] at hval
  let idx6 : ∀ j : ℕ, Fin 6 := fun j ↦
    if h : chunkSize j ≤ 8 then ⟨chunkSize j - 3, sub_three_lt_six h⟩ else 0
  have hidx6 : ∀ j, (idx6 j).val + 3 = chunkSize j := by
    intro j
    have hle : chunkSize j ≤ 8 := balanced_chunk_le_eight hs_pos hq8s
    have hge : 3 ≤ chunkSize j :=
      le_trans (Nat.le_add_right 3 ((q - 3 * s) / s)) (Nat.le_add_right _ _)
    simp only [idx6, hle, ↓reduceDIte]
    omega
  have hind : ∀ n ≤ s, ∃ p : (auxColorGraph k).Walk (x, layer 0) (x, layer (n % s)),
      p.length = (∑ j ∈ Finset.range n, chunkSize j) ∧
      p.support.dropLast.Nodup ∧
      (∀ w ∈ p.support.dropLast, ∃ j < n, w.2 = layer j) ∧
      p.IsProperlyColored (auxEdgeColoring k) ∧
      (0 < n → ¬ p.Nil ∧
        p.firstEdgeColor? (auxEdgeColoring k) = some 1 ∧
        p.lastEdgeColor? (auxEdgeColoring k) = some 2) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.zero_mod]
      refine ⟨Walk.nil, by simp, by simp, by simp, Walk.isProperlyColored_nil _, ?_⟩
      intro h0
      exact absurd h0 (by omega)
    | succ n ih =>
      intro hn
      have hn_lt : n < s := by omega
      obtain ⟨p, hplen, hpnd, hplayer, hpprop, hpne⟩ := ih (by omega)
      have hnmod : n % s = n := Nat.mod_eq_of_lt hn_lt
      let p' : (auxColorGraph k).Walk (x, layer 0) (x, layer n) :=
        p.copy rfl (congrArg (fun t ↦ (x, layer t)) hnmod)
      let step : (auxColorGraph k).Walk (x, layer n) (x, layer ((n + 1) % s)) :=
        auxChunkWalk x (layer n) (layer ((n + 1) % s)) (idx6 n)
      refine ⟨p'.append step, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Walk.length_append, Walk.length_copy, hplen, Finset.sum_range_succ,
          auxChunkWalk_length, hidx6]
      · rw [support_dropLast_append p' step,
          List.nodup_append, Walk.support_copy, auxChunkWalk_support_dropLast]
        refine ⟨hpnd, auxChunkPath_support_nodup _ _ _, fun w hwp w' hwstep heq ↦ ?_⟩
        obtain ⟨j, hj, hwj⟩ := hplayer w hwp
        have hwn := auxChunkPath_snd_eq x (layer n) (idx6 n) hwstep
        have hlt : j < s := lt_trans hj hn_lt
        exact absurd (hlayer_inj hlt hn_lt (hwj.symm.trans (heq ▸ hwn))) (by omega)
      · intro w hw
        rw [support_dropLast_append p' step,
          List.mem_append, Walk.support_copy, auxChunkWalk_support_dropLast] at hw
        rcases hw with hwp | hwstep
        · obtain ⟨j, hj, hwj⟩ := hplayer w hwp
          exact ⟨j, Nat.lt_succ_of_lt hj, hwj⟩
        · exact ⟨n, Nat.lt_succ_self n, auxChunkPath_snd_eq x (layer n) (idx6 n) hwstep⟩
      · refine Walk.IsProperlyColored.append ?_ (auxChunkWalk_isProperlyColored _ _ _ _) ?_
        · rwa [Walk.isProperlyColored_copy]
        · intro a ha b hb
          rcases Nat.eq_zero_or_pos n with rfl | hn0
          · have hnil : p'.Nil := Walk.length_eq_zero_iff.mp
              (by rw [Walk.length_copy, hplen, Finset.range_zero, Finset.sum_empty])
            rw [(Walk.lastEdgeColor?_eq_none_iff p' (auxEdgeColoring k)).mpr hnil] at ha
            simp at ha
          · obtain ⟨_, _, hplast⟩ := hpne hn0
            have hlast' : p'.lastEdgeColor? (auxEdgeColoring k) = some 2 := by
              simpa [p'] using hplast
            rw [hlast', Option.mem_def, Option.some.injEq] at ha
            rw [auxChunkWalk_firstEdgeColor, Option.mem_def, Option.some.injEq] at hb
            subst ha hb
            decide
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · refine Walk.not_nil_iff_lt_length.mpr ?_
          rw [Walk.length_append, auxChunkWalk_length]
          omega
        · rcases Nat.eq_zero_or_pos n with rfl | hn0
          · have hnil : p'.Nil := Walk.length_eq_zero_iff.mp
              (by rw [Walk.length_copy, hplen, Finset.range_zero, Finset.sum_empty])
            rw [Walk.firstEdgeColor?_append,
              (Walk.firstEdgeColor?_eq_none_iff p' (auxEdgeColoring k)).mpr hnil,
              Option.none_or, auxChunkWalk_firstEdgeColor]
          · obtain ⟨hpnotnil, hpfirst, _⟩ := hpne hn0
            have hp'notnil : ¬ p'.Nil := by simpa [p'] using hpnotnil
            rw [Walk.firstEdgeColor?_append_of_not_nil hp'notnil]
            simpa [p'] using hpfirst
        · rw [Walk.lastEdgeColor?_append_of_not_nil p' (auxChunkWalk_not_nil _ _ _ _),
            auxChunkWalk_lastEdgeColor]
  obtain ⟨p, hplen, hpnd, _, hpprop, hpne⟩ := hind s le_rfl
  obtain ⟨_, hpfirst, hplast⟩ := hpne hs_pos
  have hsum : (∑ j ∈ Finset.range s, chunkSize j) = q := sum_balanced_chunks hs_pos h3s
  let c : (auxColorGraph k).Walk (x, r) (x, r) :=
    p.copy (by rw [hlayer0]) (by rw [Nat.mod_self, hlayer0])
  have hclen : c.length = q := by simpa [c, hsum] using hplen
  have hcyc : c.IsCycle := isCycle_of_support_dropLast_nodup (hclen ▸ hq3) (by simpa [c] using hpnd)
  refine ⟨c, ⟨hcyc, ?_, ?_⟩, hclen⟩
  · simpa [c] using hpprop
  · intro a ha b hb
    rw [show c.firstEdgeColor? (auxEdgeColoring k) = some 1 by simpa [c] using hpfirst,
      Option.mem_def, Option.some.injEq] at ha
    rw [show c.lastEdgeColor? (auxEdgeColoring k) = some 2 by simpa [c] using hplast,
      Option.mem_def, Option.some.injEq] at hb
    subst ha hb
    decide

/-! ### 5. Lifting properly colored cycles from `R_k` to `G_k` (Lemma 7) -/

private lemma ne_neg_add_fin3 {a b : Fin 3} (hab : a ≠ b) : a ≠ -(a + b) ∧ -(a + b) ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma eq_or_eq_neg_add_or_eq_fin3 {a b i : Fin 3} (hab : a ≠ b) :
    i = a ∨ i = -(a + b) ∨ i = b := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> first | exact absurd rfl hab | decide

private lemma add_one_mod_eq (j n : ℕ) : (j + 1) % n = (j % n + 1) % n := by
  rw [Nat.add_mod j 1 n, Nat.add_mod (j % n) 1 n, Nat.mod_mod]

private lemma pred_succ_mod_eq {j n : ℕ} (hn : 0 < n) :
    ((j + 1) % n + n - 1) % n = j % n := by
  rw [add_one_mod_eq]
  by_cases h : j % n + 1 < n
  · have hmod : (j % n + 1) % n = j % n + 1 := Nat.mod_eq_of_lt h
    rw [hmod, show j % n + 1 + n - 1 = j % n + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.mod_lt j hn)]
  · have hlt : j % n < n := Nat.mod_lt j hn
    have heq : j % n + 1 = n := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma getVert_mod_length_aux {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    {i : ℕ} (hi : i < p.length) :
    p.getVert ((i + 1) % p.length) = p.getVert (i + 1) := by
  by_cases hlt : i + 1 < p.length
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = p.length := by omega
    rw [heq, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

private abbrev liftVert {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    (c : (auxColorGraph k).Walk (x, r) (x, r)) (j : ℕ) :
    (Fin 3 → ZMod 2) × Fin 3 × Fin k :=
  let u := c.getVert (j % c.length)
  let prev := c.getVert ((j % c.length + c.length - 1) % c.length)
  (u.1, portColor (prev.1 + u.1), u.2)

private lemma liftVert_wrap {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    (c : (auxColorGraph k).Walk (x, r) (x, r)) :
    liftVert c c.length = liftVert c 0 := by
  simp [liftVert]

private lemma lift_cVert_adj {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    (c : (auxColorGraph k).Walk (x, r) (x, r)) (hpos : 0 < c.length) (j : ℕ) :
    (auxColorGraph k).Adj (c.getVert (j % c.length)) (c.getVert ((j + 1) % c.length)) := by
  have hj : j % c.length < c.length := Nat.mod_lt j hpos
  rw [add_one_mod_eq, getVert_mod_length_aux c hj]
  exact c.adj_getVert_succ hj

private lemma lift_in_ne_out {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (j : ℕ) :
    portColor ((c.getVert ((j % c.length + c.length - 1) % c.length)).1 +
        (c.getVert (j % c.length)).1) ≠
      portColor ((c.getVert (j % c.length)).1 + (c.getVert ((j + 1) % c.length)).1) := by
  have hpos : 0 < c.length := Nat.lt_of_lt_of_le (by omega) hc.isCycle.three_le_length
  let j₀ : Fin c.length := ⟨j % c.length, Nat.mod_lt j hpos⟩
  have hmod1 : (j + 1) % c.length = (j₀.val + 1) % c.length := add_one_mod_eq j c.length
  have h₁ : (auxColorGraph k).Adj (c.getVert ((j₀.val + c.length - 1) % c.length))
      (c.getVert j₀.val) := by
    have hi : (j₀.val + c.length - 1) % c.length < c.length := Nat.mod_lt _ hpos
    have hsucc : ((j₀.val + c.length - 1) % c.length + 1) % c.length = j₀.val := by
      rw [← add_one_mod_eq, show j₀.val + c.length - 1 + 1 = j₀.val + c.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
    conv_rhs => rw [← hsucc, getVert_mod_length_aux c hi]
    exact c.adj_getVert_succ hi
  have h₂ : (auxColorGraph k).Adj (c.getVert j₀.val)
      (c.getVert ((j₀.val + 1) % c.length)) := by
    rw [← hmod1]
    exact lift_cVert_adj c hpos j
  have hne := hc.adj_getVert_edge_colors_ne j₀ h₁ h₂
  rw [auxEdgeColoring_get, auxEdgeColoring_get] at hne
  change portColor ((c.getVert ((j % c.length + c.length - 1) % c.length)).1 +
      (c.getVert (j % c.length)).1) ≠
    portColor ((c.getVert (j % c.length)).1 + (c.getVert ((j % c.length + 1) % c.length)).1) at hne
  rwa [← hmod1] at hne

private lemma lift_inColor_succ {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    (c : (auxColorGraph k).Walk (x, r) (x, r)) (hpos : 0 < c.length) (j : ℕ) :
    portColor ((c.getVert (((j + 1) % c.length + c.length - 1) % c.length)).1 +
        (c.getVert ((j + 1) % c.length)).1) =
      portColor ((c.getVert (j % c.length)).1 + (c.getVert ((j + 1) % c.length)).1) := by
  rw [pred_succ_mod_eq hpos]

private def liftInternalWalk {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    (c : (auxColorGraph k).Walk (x, r) (x, r)) (hc : c.IsProperlyColoredCycle (auxEdgeColoring k))
    (d j : ℕ) :
    (portTriangleGraph k).Walk (liftVert c j)
      ((c.getVert (j % c.length)).1,
        portColor ((c.getVert (j % c.length)).1 + (c.getVert ((j + 1) % c.length)).1),
        (c.getVert (j % c.length)).2) :=
  let u := c.getVert (j % c.length)
  let a := portColor ((c.getVert ((j % c.length + c.length - 1) % c.length)).1 + u.1)
  let b := portColor (u.1 + (c.getVert ((j + 1) % c.length)).1)
  have hab : a ≠ b := lift_in_ne_out hc j
  if j < d then
    Walk.cons (portTriangleGraph_adj_internal (ne_neg_add_fin3 hab).1)
      (Walk.cons (portTriangleGraph_adj_internal (ne_neg_add_fin3 hab).2) .nil)
  else
    Walk.cons (portTriangleGraph_adj_internal hab) .nil

private lemma liftInternalWalk_length {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (d j : ℕ) :
    (liftInternalWalk c hc d j).length = if j < d then 2 else 1 := by
  dsimp only [liftInternalWalk]
  split_ifs <;> rfl

private lemma liftInternalWalk_support_nodup {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (d j : ℕ) :
    (liftInternalWalk c hc d j).support.Nodup := by
  dsimp only [liftInternalWalk]
  have hab := lift_in_ne_out hc j
  split_ifs
  · have h1 := (ne_neg_add_fin3 hab).1
    have h2 := (ne_neg_add_fin3 hab).2
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, true_and, and_true, not_or,
      not_false_eq_true, List.nodup_nil]
    exact ⟨⟨h1, hab⟩, h2⟩
  · simp [hab]

private lemma liftInternalWalk_coord {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (d j : ℕ)
    {w : (Fin 3 → ZMod 2) × Fin 3 × Fin k} (hw : w ∈ (liftInternalWalk c hc d j).support) :
    (w.1, w.2.2) = c.getVert (j % c.length) := by
  dsimp only [liftInternalWalk] at hw
  split_ifs at hw <;>
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw <;>
    rcases hw with rfl | rfl | rfl <;> rfl

private def liftStep {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    (c : (auxColorGraph k).Walk (x, r) (x, r)) (hc : c.IsProperlyColoredCycle (auxEdgeColoring k))
    (d j : ℕ) :
    (portTriangleGraph k).Walk (liftVert c j) (liftVert c (j + 1)) :=
  have hpos : 0 < c.length := Nat.lt_of_lt_of_le (by omega) hc.isCycle.three_le_length
  let u := c.getVert (j % c.length)
  let v := c.getVert ((j + 1) % c.length)
  let b := portColor (u.1 + v.1)
  have hadj_aux : (auxColorGraph k).Adj u v := lift_cVert_adj c hpos j
  have hsum : u.1 + v.1 ∈ portFinset b := by
    change u.1 + v.1 ∈ portFinset (portColor (u.1 + v.1))
    rw [← auxEdgeColoring_get hadj_aux]
    exact add_mem_portFinset_auxEdgeColoring_get hadj_aux
  have hext : (portTriangleGraph k).Adj (u.1, b, u.2) (liftVert c (j + 1)) := by
    change (portTriangleGraph k).Adj (u.1, b, u.2) (v.1, _, v.2)
    rw [lift_inColor_succ c hpos j]
    exact portTriangleGraph_adj_external hsum
  (liftInternalWalk c hc d j).concat hext

private lemma liftStep_length {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (d j : ℕ) :
    (liftStep c hc d j).length = if j < d then 3 else 2 := by
  rw [liftStep, Walk.length_concat, liftInternalWalk_length]
  split_ifs <;> rfl

private lemma liftStep_support_dropLast {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (d j : ℕ) :
    (liftStep c hc d j).support.dropLast = (liftInternalWalk c hc d j).support := by
  rw [liftStep, Walk.support_concat, List.dropLast_concat]

private lemma liftStep_zero_mem_support {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) {d : ℕ} (hd : 0 < d) (i : Fin 3) :
    (x, i, r) ∈ (liftStep c hc d 0).support := by
  have hx0 : c.getVert (0 % c.length) = (x, r) := by simp
  have hab : portColor ((c.getVert ((0 % c.length + c.length - 1) % c.length)).1 +
        (c.getVert (0 % c.length)).1) ≠
      portColor ((c.getVert (0 % c.length)).1 + (c.getVert ((0 + 1) % c.length)).1) :=
    lift_in_ne_out hc 0
  have hmem : (x, i, r) ∈ (liftInternalWalk c hc d 0).support := by
    dsimp only [liftInternalWalk]
    simp only [hd, ↓reduceIte]
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases eq_or_eq_neg_add_or_eq_fin3 hab (i := i) with hi | hi | hi
    · left
      simp only [hi, hx0, liftVert]
    · right; left
      simp only [hi, hx0]
    · right; right
      simp only [hi, hx0]
  rw [liftStep, Walk.support_concat]
  exact List.mem_append_left _ hmem

private def liftPrefix {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    (c : (auxColorGraph k).Walk (x, r) (x, r)) (hc : c.IsProperlyColoredCycle (auxEdgeColoring k))
    (d : ℕ) : ∀ n : ℕ, (portTriangleGraph k).Walk (liftVert c 0) (liftVert c n)
  | 0 => Walk.nil
  | n + 1 => (liftPrefix c hc d n).append (liftStep c hc d n)

private lemma liftPrefix_length {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (d n : ℕ) :
    (liftPrefix c hc d n).length = ∑ j ∈ Finset.range n, (if j < d then 3 else 2) := by
  induction n with
  | zero => simp [liftPrefix]
  | succ n ih =>
    rw [liftPrefix, Walk.length_append, ih, liftStep_length, Finset.sum_range_succ]

private lemma liftPrefix_zero_subset_support {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    (liftStep c hc d 0).support ⊆ (liftPrefix c hc d n).support := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [liftPrefix]
    · exact List.Subset.trans (ih hn0) (Walk.support_subset_support_append_left _ _)

private lemma liftPrefix_support_dropLast_nodup {k : ℕ} {x : Fin 3 → ZMod 2} {r : Fin k}
    {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (d : ℕ) :
    ∀ n ≤ c.length,
      (liftPrefix c hc d n).support.dropLast.Nodup ∧
        ∀ w ∈ (liftPrefix c hc d n).support.dropLast, ∃ j < n, (w.1, w.2.2) = c.getVert j := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [liftPrefix]
  | succ n ih =>
    intro hn
    obtain ⟨hnd, hcoord⟩ := ih (by omega)
    rw [liftPrefix, support_dropLast_append, liftStep_support_dropLast]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd, liftInternalWalk_support_nodup hc d n, fun w hwp w' hwint heq ↦ ?_⟩
      obtain ⟨j, hj, hwj⟩ := hcoord w hwp
      have hwn := liftInternalWalk_coord hc d n hwint
      rw [Nat.mod_eq_of_lt (by omega : n < c.length)] at hwn
      have heqc := hc.isCycle.getVert_injOn' (by simp; omega) (by simp; omega)
        (hwj.symm.trans (heq ▸ hwn))
      omega
    · intro w hw
      rw [List.mem_append] at hw
      rcases hw with hwp | hwint
      · obtain ⟨j, hj, hwj⟩ := hcoord w hwp
        exact ⟨j, Nat.lt_succ_of_lt hj, hwj⟩
      · have hwn := liftInternalWalk_coord hc d n hwint
        rw [Nat.mod_eq_of_lt (by omega : n < c.length)] at hwn
        exact ⟨n, Nat.lt_succ_self n, hwn⟩

private lemma sum_lift_lengths {q d : ℕ} (hd_le : d ≤ q) :
    ∑ j ∈ Finset.range q, (if j < d then 3 else 2) = 2 * q + d := by
  have h1 : (∑ j ∈ Finset.range q, if j < d then 3 else 2) =
      ∑ j ∈ Finset.range q, (2 + if j < d then 1 else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> omega
  rw [h1, sum_add_ite_lt hd_le, mul_comm q 2]

/-- Lifting lemma: a properly colored `q`-cycle in `auxColorGraph k` passing through `(x, r)`
lifts to a cycle of length `m` in `portTriangleGraph k` passing through `(x, i, r)` for every
`2 * q < m ≤ 3 * q` and every port `i : Fin 3`. -/
theorem exists_isCycle_of_isProperlyColoredCycle_auxColorGraph {k : ℕ} {x : Fin 3 → ZMod 2}
    {r : Fin k} {q : ℕ} {c : (auxColorGraph k).Walk (x, r) (x, r)}
    (hc : c.IsProperlyColoredCycle (auxEdgeColoring k)) (hq : c.length = q) {m : ℕ}
    (hm_lo : 2 * q < m) (hm_hi : m ≤ 3 * q) (i : Fin 3) :
    ∃ C : (portTriangleGraph k).Walk (x, i, r) (x, i, r), C.IsCycle ∧ C.length = m := by
  classical
  have hq3 : 3 ≤ q := hq ▸ hc.isCycle.three_le_length
  have hpos : 0 < c.length := by omega
  let d : ℕ := m - 2 * q
  have hd_pos : 0 < d := by omega
  let C₀ : (portTriangleGraph k).Walk (liftVert c 0) (liftVert c 0) :=
    (liftPrefix c hc d c.length).copy rfl (liftVert_wrap c)
  have hC₀_len : C₀.length = m := by
    rw [Walk.length_copy, liftPrefix_length, hq, sum_lift_lengths (by omega : d ≤ q)]
    omega
  have hC₀_cyc : C₀.IsCycle := by
    refine isCycle_of_support_dropLast_nodup (by omega) ?_
    rw [Walk.support_copy]
    exact (liftPrefix_support_dropLast_nodup hc d c.length le_rfl).1
  have hv_supp : (x, i, r) ∈ C₀.support := by
    rw [Walk.support_copy]
    exact liftPrefix_zero_subset_support hc d hpos (liftStep_zero_mem_support hc hd_pos i)
  exact ⟨C₀.rotate (x, i, r) hv_supp, (C₀.isCycle_rotate hv_supp).mpr hC₀_cyc,
    (C₀.length_rotate (x, i, r) hv_supp).trans hC₀_len⟩

/-- Lifting lemma (arbitrary basepoint): any properly colored `q`-cycle in `auxColorGraph k`
containing `(x, r)` in its vertex support lifts to a cycle of length `m` in `portTriangleGraph k`
passing through `(x, i, r)` for every `2 * q < m ≤ 3 * q` and every port `i : Fin 3`. -/
theorem exists_isCycle_of_isProperlyColoredCycle_auxColorGraph_mem_support {k : ℕ}
    {u : (Fin 3 → ZMod 2) × Fin k} {x : Fin 3 → ZMod 2} {r : Fin k} {q : ℕ}
    {c : (auxColorGraph k).Walk u u} (hc : c.IsProperlyColoredCycle (auxEdgeColoring k))
    (hq : c.length = q) (hx : (x, r) ∈ c.support) {m : ℕ} (hm_lo : 2 * q < m)
    (hm_hi : m ≤ 3 * q) (i : Fin 3) :
    ∃ C : (portTriangleGraph k).Walk (x, i, r) (x, i, r), C.IsCycle ∧ C.length = m := by
  classical
  exact exists_isCycle_of_isProperlyColoredCycle_auxColorGraph (hc.rotate hx)
    ((c.length_rotate (x, r) hx).trans hq) hm_lo hm_hi i

/-! ### 6. Vertex-pancyclicity of `G_k` (Proposition 2) -/

/-- For every positive integer `k`, the graph `portTriangleGraph k` is vertex-pancyclic. -/
theorem isVertexPancyclic_portTriangleGraph {k : ℕ} (hk : 0 < k) :
    (portTriangleGraph k).IsVertexPancyclic := by
  refine isVertexPancyclic_iff.mpr ⟨?_, fun v m hm3 hm_le ↦ ?_⟩
  · rw [card_portTriangleVertex]
    omega
  · rw [card_portTriangleVertex] at hm_le
    rcases le_or_gt m 6 with hm6 | hm7
    · exact exists_isCycle_short_portTriangleGraph v hm3 hm6
    · rcases v with ⟨x, i, r⟩
      let q : ℕ := (m + 2) / 3
      have hq3 : 3 ≤ q := by omega
      have hqk : q ≤ 8 * k := by omega
      have hm_lo : 2 * q < m := by omega
      have hm_hi : m ≤ 3 * q := by omega
      obtain ⟨c, hc, hc_len⟩ := exists_isProperlyColoredCycle_auxColorGraph hq3 hqk (x, r)
      exact exists_isCycle_of_isProperlyColoredCycle_auxColorGraph hc hc_len hm_lo hm_hi i

end SimpleGraph
