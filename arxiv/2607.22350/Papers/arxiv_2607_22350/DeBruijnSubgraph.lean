module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.Words.DeBruijn
public import PaperLib.Combinatorics.Digraph.Subgraph
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# De Bruijn Digraphs, Edge-Induced Weight Subgraphs, and Cut-Down Sequences

This module sets up the foundational carriers and graph-theoretic correspondence from Section 1
of Chris J Mitchell and Peter R Wild, *Weight-constrained universal sequences* (arXiv:2607.22350v4):

1. **Alphabet tuples `KTuple k n`**: $n$-tuples over $\mathbb{Z}_k$ realized directly on
   `DeBruijnVertex (ZMod k) n` (canonically equivalent to `Fin n → ZMod k`), together with
   coordinate access `coord`, tuple construction `tupleOfFn`, and cyclic shift `cyclicShift`.
2. **Edge-to-tuple bijection on $B_k(n-1)$**: for $n \ge 2$, the mutually inverse maps
   `edgeTuple`, `tupleSrc`, and `tupleDst` identifying directed arcs of
   `deBruijnDigraph (ZMod k) (n - 1)` with $n$-tuples in `KTuple k n`.
3. **Edge-induced weight subdigraphs and Eulerian property**: `edgeInducedSubgraph`,
   `weightSubgraph` ($W_k^{r,s}(n-1)$), `IsEulerianSubgraph` (balanced and strongly connected),
   and `EdgeReachable` for chaining directed paths of $n$-tuples.
4. **Cut-down de Bruijn sequences**: `windowTuple`, `IsCutDownDeBruijnSeq` (periodic $k$-ary
   $n$-window sequences), and `exists_cutDownDeBruijnSeq_of_isEulerian` extracting a periodic
   $n$-window sequence from any closed Eulerian trail in an edge-induced subgraph.

## Main declarations

- `KTuple`, `tupleOfFn`, `coord`, `ext_coord`, `cyclicShift`
- `edgeTuple`, `tupleSrc`, `tupleDst`, `deBruijnAdj_tupleSrc_tupleDst`,
  `edgeTuple_tupleSrc_tupleDst`, `tupleSrc_edgeTuple`, `tupleDst_edgeTuple`
- `edgeInducedSubgraph`, `weightSubgraph`, `IsEulerianSubgraph`,
  `isEulerianSubgraph_iff_exists_closed_isEulerianTrail`, `EdgeReachable`
- `windowTuple`, `IsCutDownDeBruijnSeq`, `IsCutDownDeBruijnSeq.modEq_of_windowTuple_eq`,
  `exists_cutDownDeBruijnSeq_of_isEulerian`

## Source correspondence

Corresponds to Section 1 of `arXiv:2607.22350v4`:
- Definition 1.1 (`$n$-window sequence` / `cut-down de Bruijn sequence`) —
  `windowTuple`, `IsCutDownDeBruijnSeq`, `exists_cutDownDeBruijnSeq_of_isEulerian`.
- Order-$(n-1)$ de Bruijn digraph $B_k(n-1)$ and edge-tuple correspondence —
  `KTuple`, `edgeTuple`, `tupleSrc`, `tupleDst`.
- Definition 1.2 — `IsEulerianSubgraph`,
  `isEulerianSubgraph_iff_exists_closed_isEulerianTrail`.
- Section 2 (`W_k^{r,s}(n-1)`) — `weightSubgraph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section Tuples

/-- The type of $k$-ary $n$-tuples over $\mathbb{Z}_k$, realized as vertices of the
$n$-dimensional de Bruijn digraph `DeBruijnVertex (ZMod k) n`. -/
abbrev KTuple (k n : ℕ) : Type :=
  DeBruijnVertex (ZMod k) n

/-- Construct a $k$-ary $n$-tuple from a coordinate function `Fin n → ZMod k`. -/
@[expose]
def tupleOfFn {k n : ℕ} (f : Fin n → ZMod k) : KTuple k n :=
  (DeBruijnVertex.equivTuple (ZMod k) n).symm f

/-- Access the `i`-th coordinate of a $k$-ary $n$-tuple `a : KTuple k n`. -/
@[expose]
def coord {k n : ℕ} (a : KTuple k n) (i : Fin n) : ZMod k :=
  DeBruijnVertex.equivTuple (ZMod k) n a i

/-- Definitional unfolding of `tupleOfFn`. -/
lemma tupleOfFn_def {k n : ℕ} (f : Fin n → ZMod k) :
    tupleOfFn f = (DeBruijnVertex.equivTuple (ZMod k) n).symm f :=
  rfl

/-- Definitional unfolding of `coord`. -/
lemma coord_def {k n : ℕ} (a : KTuple k n) (i : Fin n) :
    coord a i = DeBruijnVertex.equivTuple (ZMod k) n a i :=
  rfl

@[simp, grind =]
lemma coord_tupleOfFn {k n : ℕ} (f : Fin n → ZMod k) (i : Fin n) :
    coord (tupleOfFn f) i = f i := by
  simp [coord, tupleOfFn]

@[simp, grind =]
lemma tupleOfFn_coord {k n : ℕ} (a : KTuple k n) :
    tupleOfFn (coord a) = a :=
  (DeBruijnVertex.equivTuple (ZMod k) n).symm_apply_apply a

/-- Two $k$-ary $n$-tuples are equal if and only if they agree at every coordinate. -/
@[ext]
theorem ext_coord {k n : ℕ} {a b : KTuple k n} (h : ∀ i : Fin n, coord a i = coord b i) :
    a = b :=
  (DeBruijnVertex.equivTuple (ZMod k) n).injective (funext h)

@[simp]
lemma val_getElem_eq_coord {k n : ℕ} (a : KTuple k n) (i : ℕ) (hi : i < a.val.length) :
    a.val[i]'hi = coord a ⟨i, a.length_val ▸ hi⟩ :=
  rfl

/-- One-step left cyclic shift of a $k$-ary $n$-tuple:
$(a_0, a_1, \dots, a_{n-1}) \mapsto (a_1, \dots, a_{n-1}, a_0)$. -/
@[expose]
def cyclicShift {k n : ℕ} (a : KTuple k n) : KTuple k n :=
  tupleOfFn fun i : Fin n ↦
    if hn : 0 < n then coord a ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ else 0

/-- Coordinate formula for `cyclicShift` when `1 ≤ n`. -/
@[simp, grind =]
lemma coord_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) (i : Fin n) :
    coord (cyclicShift a) i = coord a ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  simp [cyclicShift, show 0 < n by omega]

/-- Iterated `m`-step left cyclic shift coordinate formula for `1 ≤ n`. -/
lemma coord_iterate_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (m : ℕ) (a : KTuple k n) (i : Fin n) :
    coord (cyclicShift^[m] a) i = coord a ⟨(i.1 + m) % n, Nat.mod_lt _ (by omega)⟩ := by
  induction m generalizing a with
  | zero =>
    simp [Nat.mod_eq_of_lt i.2]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, coord_cyclicShift hn]
    congr 1
    ext
    dsimp
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Rotating a $k$-ary $n$-tuple by `n` steps returns the original tuple. -/
@[simp]
lemma iterate_cyclicShift_self {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    cyclicShift^[n] a = a := by
  ext i
  rw [coord_iterate_cyclicShift hn]
  congr 1
  ext
  dsimp
  simp [Nat.mod_eq_of_lt i.2]

end Tuples

section EdgeTupleBijection

/-- The $n$-tuple labeling an arc `(u, v)` in $B_k(n-1)$ ($n \ge 2$), obtained by concatenating
`u` with the final symbol of `v`. -/
@[expose]
def edgeTuple {k n : ℕ} (hn : 2 ≤ n) (u v : KTuple k (n - 1)) : KTuple k n :=
  tupleOfFn fun i : Fin n ↦
    if hi : i.1 < n - 1 then coord u ⟨i.1, hi⟩ else coord v ⟨n - 2, by omega⟩

/-- The source $(n-1)$-tuple $(a_0, \dots, a_{n-2})$ of an $n$-tuple `a` ($n \ge 2$). -/
@[expose]
def tupleSrc {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) : KTuple k (n - 1) :=
  tupleOfFn fun i : Fin (n - 1) ↦ coord a ⟨i.1, by have := i.2; omega⟩

/-- The target $(n-1)$-tuple $(a_1, \dots, a_{n-1})$ of an $n$-tuple `a` ($n \ge 2$). -/
@[expose]
def tupleDst {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) : KTuple k (n - 1) :=
  tupleOfFn fun i : Fin (n - 1) ↦ coord a ⟨i.1 + 1, by have := i.2; omega⟩

lemma edgeTuple_def {k n : ℕ} (hn : 2 ≤ n) (u v : KTuple k (n - 1)) :
    edgeTuple hn u v =
      tupleOfFn fun i : Fin n ↦
        if hi : i.1 < n - 1 then coord u ⟨i.1, hi⟩ else coord v ⟨n - 2, by omega⟩ :=
  rfl

lemma tupleSrc_def {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) :
    tupleSrc hn a = tupleOfFn fun i : Fin (n - 1) ↦ coord a ⟨i.1, by have := i.2; omega⟩ :=
  rfl

lemma tupleDst_def {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) :
    tupleDst hn a = tupleOfFn fun i : Fin (n - 1) ↦ coord a ⟨i.1 + 1, by have := i.2; omega⟩ :=
  rfl

@[simp]
lemma coord_tupleSrc {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) (i : Fin (n - 1)) :
    coord (tupleSrc hn a) i = coord a ⟨i.1, by have := i.2; omega⟩ := by
  simp [tupleSrc]

@[simp]
lemma coord_tupleDst {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) (i : Fin (n - 1)) :
    coord (tupleDst hn a) i = coord a ⟨i.1 + 1, by have := i.2; omega⟩ := by
  simp [tupleDst]

@[simp]
lemma coord_edgeTuple_castSucc {k n : ℕ} (hn : 2 ≤ n) (u v : KTuple k (n - 1))
    (i : Fin (n - 1)) :
    coord (edgeTuple hn u v) ⟨i.1, by have := i.2; omega⟩ = coord u i := by
  simp [edgeTuple, i.2]

@[simp]
lemma coord_edgeTuple_last {k n : ℕ} (hn : 2 ≤ n) (u v : KTuple k (n - 1)) :
    coord (edgeTuple hn u v) ⟨n - 1, by omega⟩ = coord v ⟨n - 2, by omega⟩ := by
  simp [edgeTuple]

/-- Every $n$-tuple `a` ($n \ge 2$) defines a directed arc `tupleSrc hn a → tupleDst hn a` in
$B_k(n-1)$. -/
theorem deBruijnAdj_tupleSrc_tupleDst {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) :
    DeBruijnAdj (tupleSrc hn a) (tupleDst hn a) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega)]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n - 1 - 1
  · simp [hi, tupleSrc, tupleDst, val_getElem_eq_coord]
  · simp [hi, tupleSrc, tupleDst]

/-- Reconstructing an edge from `tupleSrc hn a` and `tupleDst hn a` recovers `a`. -/
@[simp]
theorem edgeTuple_tupleSrc_tupleDst {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) :
    edgeTuple hn (tupleSrc hn a) (tupleDst hn a) = a := by
  ext i
  by_cases hi : i.1 < n - 1
  · have h := coord_edgeTuple_castSucc hn (tupleSrc hn a) (tupleDst hn a) ⟨i.1, hi⟩
    simpa [coord_tupleSrc] using h
  · have hi_eq : i = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [hi_eq, coord_edgeTuple_last, coord_tupleDst]
    congr 1
    ext
    dsimp
    omega

/-- Taking the source vertex of `edgeTuple hn u v` recovers `u`. -/
@[simp]
theorem tupleSrc_edgeTuple {k n : ℕ} (hn : 2 ≤ n) (u v : KTuple k (n - 1)) :
    tupleSrc hn (edgeTuple hn u v) = u := by
  ext i
  rw [coord_tupleSrc, coord_edgeTuple_castSucc]

/-- Taking the target vertex of `edgeTuple hn u v` recovers `v` whenever `DeBruijnAdj u v`. -/
theorem tupleDst_edgeTuple {k n : ℕ} (hn : 2 ≤ n) {u v : KTuple k (n - 1)}
    (huv : DeBruijnAdj u v) :
    tupleDst hn (edgeTuple hn u v) = v := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega)] at huv
  ext i
  by_cases hi : i.1 < n - 2
  · rw [coord_tupleDst, coord_edgeTuple_castSucc hn u v ⟨i.1 + 1, by omega⟩]
    have hq := congrArg (fun l ↦ l[i.1]?) huv
    simp only [List.getElem?_drop, List.getElem?_take,
      show i.1 < n - 1 - 1 by omega, ↓reduceIte,
      List.getElem?_eq_getElem (show 1 + i.1 < u.val.length by rw [u.length_val]; omega),
      List.getElem?_eq_getElem (show i.1 < v.val.length by rw [v.length_val]; omega),
      Option.some.injEq, val_getElem_eq_coord] at hq
    have hidx : (⟨1 + i.1, by omega⟩ : Fin (n - 1)) = ⟨i.1 + 1, by omega⟩ := by ext; dsimp; omega
    rw [← hidx]
    exact hq
  · have hi_eq : i = ⟨n - 2, by omega⟩ := by ext; have := i.2; dsimp; omega
    rw [hi_eq, coord_tupleDst]
    have hidx : (⟨(⟨n - 2, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [hidx, coord_edgeTuple_last]

/-- Left cyclic shift moves `tupleDst hn a` to `tupleSrc hn (cyclicShift a)`. -/
lemma tupleSrc_cyclicShift {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) :
    tupleSrc hn (cyclicShift a) = tupleDst hn a := by
  ext i
  rw [coord_tupleSrc, coord_cyclicShift (by omega), coord_tupleDst]
  congr 1
  ext
  dsimp
  simp [Nat.mod_eq_of_lt (show i.1 + 1 < n by omega)]

/-- After `n - 1` left cyclic shifts, the target vertex equals the original source vertex. -/
lemma tupleDst_iterate_cyclicShift_sub_one {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) :
    tupleDst hn (cyclicShift^[n - 1] a) = tupleSrc hn a := by
  ext i
  rw [coord_tupleDst, coord_iterate_cyclicShift (by omega), coord_tupleSrc]
  congr 1
  ext
  dsimp
  have hmod : (i.1 + 1 + (n - 1)) % n = (i.1 + n) % n := by congr 1; omega
  rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Prepending symbol `x` to vertex `v : KTuple k (n - 1)`. -/
@[expose]
def prependVertex {k n : ℕ} (x : ZMod k) (v : KTuple k (n - 1)) : KTuple k (n - 1) :=
  tupleOfFn fun i : Fin (n - 1) ↦
    if h0 : i.1 = 0 then x else coord v ⟨i.1 - 1, by omega⟩

/-- Appending symbol `y` to vertex `v : KTuple k (n - 1)`. -/
@[expose]
def appendVertex {k n : ℕ} (v : KTuple k (n - 1)) (y : ZMod k) : KTuple k (n - 1) :=
  tupleOfFn fun i : Fin (n - 1) ↦
    if hlast : i.1 + 1 < n - 1 then coord v ⟨i.1 + 1, hlast⟩ else y

lemma deBruijnAdj_prependVertex {k n : ℕ} (hn : 2 ≤ n) (x : ZMod k) (v : KTuple k (n - 1)) :
    DeBruijnAdj (prependVertex x v) v := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega)]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n - 1 - 1
  · simp [hi, prependVertex, v.length_val, val_getElem_eq_coord]
  · simp [hi, prependVertex, v.length_val]

lemma deBruijnAdj_appendVertex {k n : ℕ} (hn : 2 ≤ n) (v : KTuple k (n - 1)) (y : ZMod k) :
    DeBruijnAdj v (appendVertex v y) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega)]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n - 1 - 1
  · simp [hi, appendVertex, v.length_val, val_getElem_eq_coord, show i + 1 < n - 1 by omega]
  · simp [hi, appendVertex, v.length_val]

@[simp]
lemma coord_edgeTuple_prependVertex_zero {k n : ℕ} (hn : 2 ≤ n) (x : ZMod k)
    (v : KTuple k (n - 1)) :
    coord (edgeTuple hn (prependVertex x v) v) ⟨0, by omega⟩ = x := by
  have h := coord_edgeTuple_castSucc hn (prependVertex x v) v ⟨0, by omega⟩
  simpa [prependVertex] using h

@[simp]
lemma coord_edgeTuple_prependVertex_succ {k n : ℕ} (hn : 2 ≤ n) (x : ZMod k)
    (v : KTuple k (n - 1)) (i : Fin (n - 1)) :
    coord (edgeTuple hn (prependVertex x v) v) ⟨i.1 + 1, by have := i.2; omega⟩ = coord v i := by
  by_cases hi : i.1 + 1 < n - 1
  · have h := coord_edgeTuple_castSucc hn (prependVertex x v) v ⟨i.1 + 1, hi⟩
    simpa [prependVertex] using h
  · have hi_eq : i = ⟨n - 2, by omega⟩ := by ext; have := i.2; dsimp; omega
    have hidx : (⟨i.1 + 1, by have := i.2; omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; have := i.2; dsimp; omega
    rw [hidx, coord_edgeTuple_last, hi_eq]

lemma coord_edgeTuple_appendVertex_castSucc {k n : ℕ} (hn : 2 ≤ n) (v : KTuple k (n - 1))
    (y : ZMod k) (i : Fin (n - 1)) :
    coord (edgeTuple hn v (appendVertex v y)) ⟨i.1, by omega⟩ = coord v i :=
  coord_edgeTuple_castSucc hn v (appendVertex v y) i

lemma coord_edgeTuple_appendVertex_last {k n : ℕ} (hn : 2 ≤ n) (v : KTuple k (n - 1))
    (y : ZMod k) :
    coord (edgeTuple hn v (appendVertex v y)) ⟨n - 1, by omega⟩ = y := by
  rw [coord_edgeTuple_last]
  simp [appendVertex, show ¬(n - 2 + 1 < n - 1) by omega]

lemma edgeTuple_appendVertex_eq_cyclicShift {k n : ℕ} (hn : 2 ≤ n) (x : ZMod k)
    (v : KTuple k (n - 1)) :
    edgeTuple hn v (appendVertex v x) = cyclicShift (edgeTuple hn (prependVertex x v) v) := by
  ext i
  rw [coord_cyclicShift (by omega)]
  by_cases hi : i.1 < n - 1
  · rw [coord_edgeTuple_appendVertex_castSucc hn v x ⟨i.1, hi⟩]
    have hmod : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hidx : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.1 + 1, by omega⟩ := by
      ext; exact hmod
    rw [hidx, coord_edgeTuple_prependVertex_succ hn x v ⟨i.1, hi⟩]
  · have hi_eq : i = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [hi_eq, coord_edgeTuple_appendVertex_last]
    have hmod : (n - 1 + 1) % n = 0 := by
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    have hidx : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
      ext; exact hmod
    rw [hidx, coord_edgeTuple_prependVertex_zero]

lemma prependVertex_injective {k n : ℕ} (hn : 2 ≤ n) (v : KTuple k (n - 1)) :
    Injective (prependVertex · v) := by
  intro x₁ x₂ h
  have hc := congrArg (fun u ↦ coord u ⟨0, by omega⟩) h
  simpa [prependVertex] using hc

lemma appendVertex_injective {k n : ℕ} (hn : 2 ≤ n) (v : KTuple k (n - 1)) :
    Injective (appendVertex v) := by
  intro y₁ y₂ h
  have hc := congrArg (fun u ↦ coord u ⟨n - 2, by omega⟩) h
  simpa [appendVertex, show ¬(n - 2 + 1 < n - 1) by omega] using hc

lemma eq_prependVertex_of_deBruijnAdj {k n : ℕ} (hn : 2 ≤ n) {u v : KTuple k (n - 1)}
    (huv : DeBruijnAdj u v) :
    u = prependVertex (coord u ⟨0, by omega⟩) v := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega)] at huv
  ext i
  simp only [prependVertex, coord_tupleOfFn]
  split_ifs with h0
  · congr 1; ext; dsimp; omega
  · have hq := congrArg (fun l ↦ l[i.1 - 1]?) huv
    simp only [List.getElem?_drop, List.getElem?_take,
      show i.1 - 1 < n - 1 - 1 by omega, ↓reduceIte,
      List.getElem?_eq_getElem (show 1 + (i.1 - 1) < u.val.length by rw [u.length_val]; omega),
      List.getElem?_eq_getElem (show i.1 - 1 < v.val.length by rw [v.length_val]; omega),
      Option.some.injEq, val_getElem_eq_coord] at hq
    have hidx : (⟨1 + (i.1 - 1), by omega⟩ : Fin (n - 1)) = i := by ext; dsimp; omega
    have hidx2 : (⟨(⟨1 + (i.1 - 1), by omega⟩ : Fin (n - 1)).1 - 1, by omega⟩ : Fin (n - 1)) =
        ⟨i.1 - 1, by omega⟩ := by ext; dsimp; omega
    rw [← hidx, hidx2]
    exact hq

lemma eq_appendVertex_of_deBruijnAdj {k n : ℕ} (hn : 2 ≤ n) {v w : KTuple k (n - 1)}
    (hvw : DeBruijnAdj v w) :
    w = appendVertex v (coord w ⟨n - 2, by omega⟩) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega)] at hvw
  ext i
  simp only [appendVertex, coord_tupleOfFn]
  split_ifs with hlt
  · have hq := congrArg (fun l ↦ l[i.1]?) hvw
    simp only [List.getElem?_drop, List.getElem?_take,
      show i.1 < n - 1 - 1 by omega, ↓reduceIte,
      List.getElem?_eq_getElem (show 1 + i.1 < v.val.length by rw [v.length_val]; omega),
      List.getElem?_eq_getElem (show i.1 < w.val.length by rw [w.length_val]; omega),
      Option.some.injEq, val_getElem_eq_coord] at hq
    have hidx : (⟨1 + i.1, by omega⟩ : Fin (n - 1)) = ⟨i.1 + 1, hlt⟩ := by ext; dsimp; omega
    rw [← hidx]
    exact hq.symm
  · congr 1; ext; dsimp; omega

end EdgeTupleBijection

section SubgraphsAndReachability

/-- The edge-induced subdigraph of `D : Digraph V` determined by an arc predicate
`E : V → V → Prop`, retaining precisely those vertices incident to at least one selected arc. -/
@[expose]
def edgeInducedSubgraph {V : Type*} (D : Digraph V) (E : V → V → Prop) : D.Subgraph where
  Adj u v := D.Adj u v ∧ E u v
  verts := { v | ∃ u, (D.Adj v u ∧ E v u) ∨ (D.Adj u v ∧ E u v) }
  adj_sub h := h.1
  head_vert h := ⟨_, .inl h⟩
  tail_vert h := ⟨_, .inr h⟩

@[simp]
lemma edgeInducedSubgraph_adj {V : Type*} (D : Digraph V) (E : V → V → Prop) (u v : V) :
    (edgeInducedSubgraph D E).Adj u v ↔ D.Adj u v ∧ E u v :=
  .rfl

@[simp]
lemma edgeInducedSubgraph_mem_verts {V : Type*} (D : Digraph V) (E : V → V → Prop) (v : V) :
    v ∈ (edgeInducedSubgraph D E).verts ↔
      ∃ u, (edgeInducedSubgraph D E).Adj v u ∨ (edgeInducedSubgraph D E).Adj u v :=
  .rfl

/-- Constructive decidability of vertex membership in `edgeInducedSubgraph D E`. -/
scoped instance instDecidableMemEdgeInducedSubgraphVerts {V : Type*} [Fintype V]
    {D : Digraph V} [DecidableRel D.Adj] (E : V → V → Prop) [DecidableRel E] :
    DecidablePred (· ∈ (edgeInducedSubgraph D E).verts) :=
  fun _ ↦ Fintype.decidableExistsFintype

/-- Constructive `Fintype` instance on the vertex subtype of `edgeInducedSubgraph D E`. -/
scoped instance instFintypeEdgeInducedSubgraphVerts {V : Type*} [Fintype V]
    {D : Digraph V} [DecidableRel D.Adj] (E : V → V → Prop) [DecidableRel E] :
    Fintype (edgeInducedSubgraph D E).verts :=
  Subtype.fintype _

/-- The weight-restricted subdigraph $W_k^{r,s}(n-1)$ of $B_k(n-1)$ ($n \ge 2$) consisting of all
arcs corresponding to $k$-ary $n$-tuples $\mathbf{a}$ with $r \le w(\mathbf{a}) \le s$. -/
@[expose]
def weightSubgraph {k n : ℕ} (hn : 2 ≤ n) (w : KTuple k n → ℚ) (r s : ℚ) :
    (deBruijnDigraph (ZMod k) (n - 1)).Subgraph :=
  edgeInducedSubgraph (deBruijnDigraph (ZMod k) (n - 1)) fun u v ↦
    r ≤ w (edgeTuple hn u v) ∧ w (edgeTuple hn u v) ≤ s

/-- Constructive `Fintype` instance on the vertex subtype of `weightSubgraph hn w r s`. -/
scoped instance instFintypeWeightSubgraphVerts {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (w : KTuple k n → ℚ) (r s : ℚ) :
    Fintype (weightSubgraph (k := k) hn w r s).verts :=
  @instFintypeEdgeInducedSubgraphVerts _ _ _ instDecidableRelDeBruijnAdj _ inferInstance

lemma weightSubgraph_def {k n : ℕ} (hn : 2 ≤ n) (w : KTuple k n → ℚ) (r s : ℚ) :
    weightSubgraph hn w r s =
      edgeInducedSubgraph (deBruijnDigraph (ZMod k) (n - 1)) fun u v ↦
        r ≤ w (edgeTuple hn u v) ∧ w (edgeTuple hn u v) ≤ s :=
  rfl

@[simp]
lemma weightSubgraph_adj {k n : ℕ} (hn : 2 ≤ n) (w : KTuple k n → ℚ) (r s : ℚ)
    (u v : KTuple k (n - 1)) :
    (weightSubgraph hn w r s).Adj u v ↔
      DeBruijnAdj u v ∧ r ≤ w (edgeTuple hn u v) ∧ w (edgeTuple hn u v) ≤ s :=
  .rfl

lemma weightSubgraph_adj_tupleSrc_tupleDst_iff {k n : ℕ} (hn : 2 ≤ n) (w : KTuple k n → ℚ)
    (r s : ℚ) (a : KTuple k n) :
    (weightSubgraph hn w r s).Adj (tupleSrc hn a) (tupleDst hn a) ↔ r ≤ w a ∧ w a ≤ s := by
  rw [weightSubgraph_adj, edgeTuple_tupleSrc_tupleDst]
  exact and_iff_right (deBruijnAdj_tupleSrc_tupleDst hn a)

/-- Every cyclic-shift-invariant weight subgraph `weightSubgraph hn w r s` has balanced intrinsic
digraph (`inDegree = outDegree` at every active vertex). -/
theorem isBalanced_weightSubgraph_of_cyclicShift {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (w : KTuple k n → ℚ) (hshift : ∀ a : KTuple k n, w (cyclicShift a) = w a) (r s : ℚ) :
    (weightSubgraph hn w r s).coe.IsBalanced := by
  classical
  let H := weightSubgraph hn w r s
  intro v
  let inSet : Finset (ZMod k) := Finset.univ.filter fun x : ZMod k ↦
    r ≤ w (edgeTuple hn (prependVertex x v.1) v.1) ∧
      w (edgeTuple hn (prependVertex x v.1) v.1) ≤ s
  let outSet : Finset (ZMod k) := Finset.univ.filter fun x : ZMod k ↦
    r ≤ w (edgeTuple hn v.1 (appendVertex v.1 x)) ∧
      w (edgeTuple hn v.1 (appendVertex v.1 x)) ≤ s
  have hsets : inSet = outSet := by
    ext x
    simp only [inSet, outSet, Finset.mem_filter, Finset.mem_univ, true_and,
      edgeTuple_appendVertex_eq_cyclicShift hn x v.1, hshift]
  have hin : H.coe.inDegree v = inSet.card := by
    rw [Digraph.inDegree_eq_card_filter]
    refine Finset.card_bij (fun u _ ↦ coord u.1 ⟨0, by omega⟩) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj] at hu
      rw [weightSubgraph_adj] at hu
      have heq := eq_prependVertex_of_deBruijnAdj hn hu.1
      simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← heq]
      exact hu.2
    · intro u₁ hu₁ u₂ hu₂ hcoord
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj] at hu₁ hu₂
      rw [weightSubgraph_adj] at hu₁ hu₂
      ext1
      rw [eq_prependVertex_of_deBruijnAdj hn hu₁.1,
        eq_prependVertex_of_deBruijnAdj hn hu₂.1, hcoord]
    · intro x hx
      simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hadj : H.Adj (prependVertex x v.1) v.1 := ⟨deBruijnAdj_prependVertex hn x v.1, hx⟩
      refine ⟨⟨prependVertex x v.1, H.head_vert hadj⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hadj
      · simp [prependVertex]
  have hout : H.coe.outDegree v = outSet.card := by
    rw [Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun u _ ↦ coord u.1 ⟨n - 2, by omega⟩) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj] at hu
      rw [weightSubgraph_adj] at hu
      have heq := eq_appendVertex_of_deBruijnAdj hn hu.1
      simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← heq]
      exact hu.2
    · intro u₁ hu₁ u₂ hu₂ hcoord
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj] at hu₁ hu₂
      rw [weightSubgraph_adj] at hu₁ hu₂
      ext1
      rw [eq_appendVertex_of_deBruijnAdj hn hu₁.1,
        eq_appendVertex_of_deBruijnAdj hn hu₂.1, hcoord]
    · intro x hx
      simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hadj : H.Adj v.1 (appendVertex v.1 x) := ⟨deBruijnAdj_appendVertex hn v.1 x, hx⟩
      refine ⟨⟨appendVertex v.1 x, H.tail_vert hadj⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hadj
      · simp [appendVertex, show ¬(n - 2 + 1 < n - 1) by omega]
  change H.coe.inDegree v = H.coe.outDegree v
  rw [hin, hout, hsets]

/-- Definition 1.2: a finite subdigraph `H` is *Eulerian* if it is
nonempty and its intrinsic digraph `H.coe` is balanced (`inDegree = outDegree` at every vertex) and
strongly connected. -/
@[expose]
def IsEulerianSubgraph {V : Type*} [Fintype V] {D : Digraph V} (H : D.Subgraph) : Prop := by
  classical exact Nonempty H.verts ∧ H.coe.IsBalanced ∧ H.coe.IsStronglyConnected

lemma isEulerianSubgraph_iff {V : Type*} [Fintype V] {D : Digraph V} (H : D.Subgraph)
    [Fintype H.verts] :
    IsEulerianSubgraph H ↔ Nonempty H.verts ∧ H.coe.IsBalanced ∧ H.coe.IsStronglyConnected := by
  dsimp [IsEulerianSubgraph]
  congr!

/-- Characterization of `IsEulerianSubgraph H` via existence of a closed Eulerian circuit based at
every vertex of a nonempty subdigraph `H` (Corollary 6.1 of Gibbons / Theorem G of Knuth). -/
theorem isEulerianSubgraph_iff_exists_closed_isEulerianTrail {V : Type*} [Fintype V]
    {D : Digraph V} (H : D.Subgraph) (hne : Nonempty H.verts)
    (hact : ∀ v : H.verts, H.coe.IsActive v) :
    IsEulerianSubgraph H ↔
      ∀ v : H.verts, ∃ p : TauCeti.ArrowWalk H.coe.AdjHom v v, H.coe.IsEulerianTrail p := by
  classical
  rw [isEulerianSubgraph_iff]
  constructor
  · rintro ⟨_, hbal, hsc⟩ v
    rw [Digraph.exists_closed_isEulerianTrail_iff]
    exact ⟨hbal, fun u _ ↦ hsc.preconnected v u⟩
  · intro hall
    refine ⟨hne, ?_, ?_⟩
    · obtain ⟨v₀⟩ := hne
      exact ((Digraph.exists_closed_isEulerianTrail_iff H.coe v₀).mp (hall v₀)).1
    · intro u w
      obtain ⟨p, hp⟩ := hall u
      exact hp.reflTransGen_of_isActive (hact w)

/-- Directed reachability between $n$-tuples (arcs) in a subdigraph `H` of $B_k(n-1)$: either
`a = b` or there is a directed walk in `H` from `tupleDst hn a` to `tupleSrc hn b`. -/
@[expose]
def EdgeReachable {k n : ℕ} (H : (deBruijnDigraph (ZMod k) (n - 1)).Subgraph) (hn : 2 ≤ n)
    (a b : KTuple k n) : Prop :=
  a = b ∨ Relation.ReflTransGen H.Adj (tupleDst hn a) (tupleSrc hn b)

lemma EdgeReachable.refl {k n : ℕ} (H : (deBruijnDigraph (ZMod k) (n - 1)).Subgraph) (hn : 2 ≤ n)
    (a : KTuple k n) : EdgeReachable H hn a a :=
  .inl rfl

lemma EdgeReachable.of_tupleDst_eq_tupleSrc {k n : ℕ}
    {H : (deBruijnDigraph (ZMod k) (n - 1)).Subgraph} {hn : 2 ≤ n} {a b : KTuple k n}
    (h : tupleDst hn a = tupleSrc hn b) : EdgeReachable H hn a b :=
  .inr (h ▸ .refl)

lemma EdgeReachable.trans {k n : ℕ} {H : (deBruijnDigraph (ZMod k) (n - 1)).Subgraph}
    {hn : 2 ≤ n} {a b c : KTuple k n}
    (hb : H.Adj (tupleSrc hn b) (tupleDst hn b))
    (hab : EdgeReachable H hn a b) (hbc : EdgeReachable H hn b c) :
    EdgeReachable H hn a c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact .inr hab
    · exact .inr ((hab.tail hb).trans hbc)

lemma EdgeReachable.mono {k n : ℕ} {H₁ H₂ : (deBruijnDigraph (ZMod k) (n - 1)).Subgraph}
    (hle : H₁ ≤ H₂) {hn : 2 ≤ n} {a b : KTuple k n}
    (hab : EdgeReachable H₁ hn a b) : EdgeReachable H₂ hn a b := by
  rcases hab with rfl | hab
  · exact .inl rfl
  · exact .inr (ReflTransGen.mono (fun _ _ h ↦ hle.2 h) _ _ hab)

/-- If `w` is invariant under `cyclicShift`, then every tuple `a` in `weightSubgraph hn w r s`
reaches `cyclicShift^[m] a` for every `m : ℕ`. -/
theorem edgeReachable_iterate_cyclicShift {k n : ℕ} (hn : 2 ≤ n) (w : KTuple k n → ℚ)
    (hshift : ∀ a : KTuple k n, w (cyclicShift a) = w a) (r s : ℚ)
    {a : KTuple k n} (ha_lo : r ≤ w a) (ha_hi : w a ≤ s) (m : ℕ) :
    EdgeReachable (weightSubgraph hn w r s) hn a (cyclicShift^[m] a) := by
  induction m with
  | zero => exact .refl _ _ a
  | succ m ih =>
    have hw_m : w (cyclicShift^[m] a) = w a := by
      clear ih
      induction m with
      | zero => rfl
      | succ m ih' => rw [Function.iterate_succ_apply', hshift, ih']
    have ha_m : (weightSubgraph hn w r s).Adj
        (tupleSrc hn (cyclicShift^[m] a)) (tupleDst hn (cyclicShift^[m] a)) := by
      rw [weightSubgraph_adj_tupleSrc_tupleDst_iff, hw_m]
      exact ⟨ha_lo, ha_hi⟩
    rw [Function.iterate_succ_apply']
    exact ih.trans ha_m (.of_tupleDst_eq_tupleSrc (tupleSrc_cyclicShift hn _).symm)

/-- In any cyclic-shift-closed weight subgraph, every arc `a` has a non-trivial closed walk back
to `tupleSrc hn a`, upgrading `EdgeReachable` to `Relation.ReflTransGen H.Adj (tupleDst hn a)
(tupleSrc hn b)`. -/
lemma EdgeReachable.reflTransGen_of_cyclicShift {k n : ℕ} (hn : 2 ≤ n) (w : KTuple k n → ℚ)
    (hshift : ∀ a : KTuple k n, w (cyclicShift a) = w a) (r s : ℚ)
    {a b : KTuple k n} (ha_lo : r ≤ w a) (ha_hi : w a ≤ s)
    (hab : EdgeReachable (weightSubgraph hn w r s) hn a b) :
    Relation.ReflTransGen (weightSubgraph hn w r s).Adj (tupleDst hn a) (tupleSrc hn b) := by
  rcases hab with rfl | hab
  · have hcyc := edgeReachable_iterate_cyclicShift hn w hshift r s ha_lo ha_hi (n - 1)
    have hdst := tupleDst_iterate_cyclicShift_sub_one hn a
    have hw_last : w (cyclicShift^[n - 1] a) = w a := by
      induction (n - 1) with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', hshift, ih]
    have hadj_last : (weightSubgraph hn w r s).Adj
        (tupleSrc hn (cyclicShift^[n - 1] a)) (tupleDst hn (cyclicShift^[n - 1] a)) := by
      rw [weightSubgraph_adj_tupleSrc_tupleDst_iff, hw_last]
      exact ⟨ha_lo, ha_hi⟩
    rcases hcyc with heq | hr
    · have hdst' : tupleDst hn a = tupleSrc hn a := by
        calc tupleDst hn a = tupleDst hn (cyclicShift^[n - 1] a) := congrArg (tupleDst hn) heq
          _ = tupleSrc hn a := hdst
      rw [hdst']
    · exact hdst ▸ hr.tail hadj_last
  · exact hab

/-- If every two arcs of `weightSubgraph hn w r s` (with `w` cyclic-shift invariant) are
`EdgeReachable`, then `(weightSubgraph hn w r s).coe` is strongly connected. -/
theorem isStronglyConnected_weightSubgraph_of_edgeReachable {k n : ℕ} (hn : 2 ≤ n)
    (w : KTuple k n → ℚ) (hshift : ∀ a : KTuple k n, w (cyclicShift a) = w a) (r s : ℚ)
    (hreach : ∀ a b : KTuple k n,
      r ≤ w a → w a ≤ s → r ≤ w b → w b ≤ s →
      EdgeReachable (weightSubgraph hn w r s) hn a b) :
    (weightSubgraph hn w r s).coe.IsStronglyConnected := by
  let H := weightSubgraph hn w r s
  have hlift : ∀ {x y : KTuple k (n - 1)} (hx : x ∈ H.verts) (hy : y ∈ H.verts),
      Relation.ReflTransGen H.Adj x y →
      Relation.ReflTransGen H.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hxy
    induction hxy with
    | refl => exact .refl
    | @tail u z _ huz ih =>
      exact (ih (H.head_vert huz)).tail huz
  have hrt : ∀ a b : KTuple k n,
      H.Adj (tupleSrc hn a) (tupleDst hn a) →
      H.Adj (tupleSrc hn b) (tupleDst hn b) →
      Relation.ReflTransGen H.Adj (tupleDst hn a) (tupleSrc hn b) := by
    intro a b ha hb
    rw [weightSubgraph_adj_tupleSrc_tupleDst_iff] at ha hb
    exact (hreach a b ha.1 ha.2 hb.1 hb.2).reflTransGen_of_cyclicShift hn w hshift r s ha.1 ha.2
  intro ⟨x, hx⟩ ⟨y, hy⟩
  apply hlift hx hy
  have hx' : ∃ u, H.Adj x u ∨ H.Adj u x := hx
  have hy' : ∃ u, H.Adj y u ∨ H.Adj u y := hy
  obtain ⟨u₁, hu₁ | hu₁⟩ := hx'
  · obtain ⟨u₂, hu₂ | hu₂⟩ := hy'
    · let a := edgeTuple hn x u₁
      let b := edgeTuple hn y u₂
      have ha : H.Adj (tupleSrc hn a) (tupleDst hn a) := by
        simpa [a, tupleSrc_edgeTuple, tupleDst_edgeTuple hn (H.adj_sub hu₁)] using hu₁
      have hb : H.Adj (tupleSrc hn b) (tupleDst hn b) := by
        simpa [b, tupleSrc_edgeTuple, tupleDst_edgeTuple hn (H.adj_sub hu₂)] using hu₂
      have hr := hrt a b ha hb
      rw [tupleDst_edgeTuple hn (H.adj_sub hu₁), tupleSrc_edgeTuple] at hr
      exact (ReflTransGen.single hu₁).trans hr
    · let a := edgeTuple hn x u₁
      let b := edgeTuple hn u₂ y
      have ha : H.Adj (tupleSrc hn a) (tupleDst hn a) := by
        simpa [a, tupleSrc_edgeTuple, tupleDst_edgeTuple hn (H.adj_sub hu₁)] using hu₁
      have hb : H.Adj (tupleSrc hn b) (tupleDst hn b) := by
        simpa [b, tupleSrc_edgeTuple, tupleDst_edgeTuple hn (H.adj_sub hu₂)] using hu₂
      have hr := hrt a b ha hb
      rw [tupleDst_edgeTuple hn (H.adj_sub hu₁), tupleSrc_edgeTuple] at hr
      exact (ReflTransGen.single hu₁).trans (hr.tail hu₂)
  · obtain ⟨u₂, hu₂ | hu₂⟩ := hy'
    · let a := edgeTuple hn u₁ x
      let b := edgeTuple hn y u₂
      have ha : H.Adj (tupleSrc hn a) (tupleDst hn a) := by
        simpa [a, tupleSrc_edgeTuple, tupleDst_edgeTuple hn (H.adj_sub hu₁)] using hu₁
      have hb : H.Adj (tupleSrc hn b) (tupleDst hn b) := by
        simpa [b, tupleSrc_edgeTuple, tupleDst_edgeTuple hn (H.adj_sub hu₂)] using hu₂
      have hr := hrt a b ha hb
      rw [tupleDst_edgeTuple hn (H.adj_sub hu₁), tupleSrc_edgeTuple] at hr
      exact hr
    · let a := edgeTuple hn u₁ x
      let b := edgeTuple hn u₂ y
      have ha : H.Adj (tupleSrc hn a) (tupleDst hn a) := by
        simpa [a, tupleSrc_edgeTuple, tupleDst_edgeTuple hn (H.adj_sub hu₁)] using hu₁
      have hb : H.Adj (tupleSrc hn b) (tupleDst hn b) := by
        simpa [b, tupleSrc_edgeTuple, tupleDst_edgeTuple hn (H.adj_sub hu₂)] using hu₂
      have hr := hrt a b ha hb
      rw [tupleDst_edgeTuple hn (H.adj_sub hu₁), tupleSrc_edgeTuple] at hr
      exact hr.tail hu₂

end SubgraphsAndReachability

section CutDownDeBruijn

/-- The length-`n` sliding window $(s_i, s_{i+1}, \dots, s_{i+n-1})$ of a sequence
`s : ℕ → ZMod k` starting at position `i`. -/
@[expose]
def windowTuple {k : ℕ} (n : ℕ) (s : ℕ → ZMod k) (i : ℕ) : KTuple k n :=
  tupleOfFn fun j : Fin n ↦ s (i + j.1)

/-- Definition 1.1: a $k$-ary *$n$-window sequence* (or *cut-down de Bruijn sequence*) of period `m`
is a periodic sequence `s : ℕ → ZMod k` (`1 ≤ m`) in which no $n$-tuple occurs more than once
within a period. -/
@[expose]
def IsCutDownDeBruijnSeq (k n m : ℕ) (s : ℕ → ZMod k) : Prop :=
  1 ≤ m ∧ (∀ i : ℕ, s (i + m) = s i) ∧
    ∀ i j : ℕ, i < m → j < m → windowTuple n s i = windowTuple n s j → i = j

/-- In any periodic cut-down de Bruijn sequence of period `m`, two positions having the same
`n`-window are congruent modulo `m` (Definition 1.1). -/
theorem IsCutDownDeBruijnSeq.modEq_of_windowTuple_eq {k n m : ℕ} {s : ℕ → ZMod k}
    (hs : IsCutDownDeBruijnSeq k n m s) {i j : ℕ}
    (h : windowTuple n s i = windowTuple n s j) :
    i ≡ j [MOD m] := by
  have hper_mul : ∀ (r q : ℕ), s (r + q * m) = s r := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hs.2.1, ih]
  have hwin_mod : ∀ x : ℕ, windowTuple n s x = windowTuple n s (x % m) := by
    intro x
    ext t
    simp only [windowTuple, coord_tupleOfFn]
    calc s (x + t.1)
        = s (x % m + m * (x / m) + t.1) := by rw [Nat.mod_add_div]
      _ = s ((x % m + t.1) + (x / m) * m) := by
          rw [Nat.mul_comm m (x / m), Nat.add_right_comm]
      _ = s (x % m + t.1) := hper_mul (x % m + t.1) (x / m)
  have hmod_eq : windowTuple n s (i % m) = windowTuple n s (j % m) := by
    rw [← hwin_mod i, ← hwin_mod j, h]
  change i % m = j % m
  exact hs.2.2 (i % m) (j % m) (Nat.mod_lt i hs.1) (Nat.mod_lt j hs.1) hmod_eq

private lemma arrowWalk_length_pos_of_ne_nil {U : Type*} {Q : U → U → Type*} {v : U}
    (p : TauCeti.ArrowWalk Q v v) (hne : p.arrows ≠ []) : 0 < p.length := by
  rw [← TauCeti.ArrowWalk.length_arrows]
  exact List.length_pos_iff.mpr hne

private lemma getElem_arrows_cons {U : Type*} {Q : U → U → Type*} {s y z : U}
    (q : TauCeti.ArrowWalk Q s y) (e : Q y z) (i : ℕ)
    (hi : i < (TauCeti.ArrowWalk.arrows (@Quiver.Path.cons U ⟨Q⟩ s y z q e)).length) :
    (TauCeti.ArrowWalk.arrows (@Quiver.Path.cons U ⟨Q⟩ s y z q e))[i] =
      (TauCeti.ArrowWalk.arrows q ++ [⟨y, z, e⟩])[i]'(by
        rwa [← TauCeti.ArrowWalk.arrows_cons]) := by
  simp only [TauCeti.ArrowWalk.arrows_cons]

private lemma arrowWalk_arrows_props {U : Type*} {Q : U → U → Type*} :
    ∀ {s t : U} (p : TauCeti.ArrowWalk Q s t),
      (∀ i (hi : i + 1 < p.arrows.length), (p.arrows[i + 1]).1 = (p.arrows[i]).2.1) ∧
      (∀ (h : 0 < p.arrows.length),
        (p.arrows[0]).1 = s ∧ (p.arrows[p.arrows.length - 1]).2.1 = t)
  | s, _, .nil _ => ⟨fun _ hi ↦ by simp at hi, fun h ↦ by simp at h⟩
  | s, z, @Quiver.Path.cons U ⟨Q⟩ _ y _ q e => by
    obtain ⟨ih_chain, ih_ends⟩ := arrowWalk_arrows_props q
    have hlen : (TauCeti.ArrowWalk.arrows (@Quiver.Path.cons U ⟨Q⟩ s y z q e)).length =
        (TauCeti.ArrowWalk.arrows q).length + 1 := by
      simp [TauCeti.ArrowWalk.arrows_cons]
    refine ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩
    · rw [getElem_arrows_cons q e (i + 1) hi, getElem_arrows_cons q e i (by omega)]
      by_cases hiq : i + 1 < (TauCeti.ArrowWalk.arrows q).length
      · rw [List.getElem_append_left hiq, List.getElem_append_left (by omega)]
        exact ih_chain i hiq
      · have hieq : i = (TauCeti.ArrowWalk.arrows q).length - 1 := by omega
        have hq_pos : 0 < (TauCeti.ArrowWalk.arrows q).length := by omega
        have hq_len : (TauCeti.ArrowWalk.arrows q).length - 1 <
            (TauCeti.ArrowWalk.arrows q).length := Nat.sub_lt hq_pos Nat.one_pos
        subst hieq
        simp only [Nat.sub_add_cancel hq_pos]
        rw [List.getElem_append_left hq_len, List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        exact (ih_ends hq_pos).2.symm
    · rw [getElem_arrows_cons q e 0 h,
        getElem_arrows_cons q e
          ((TauCeti.ArrowWalk.arrows (@Quiver.Path.cons U ⟨Q⟩ s y z q e)).length - 1)
          (by omega)]
      have hlast :
          (TauCeti.ArrowWalk.arrows q ++ [⟨y, z, e⟩])[(TauCeti.ArrowWalk.arrows
            (@Quiver.Path.cons U ⟨Q⟩ s y z q e)).length - 1] = ⟨y, z, e⟩ := by
        rw [List.getElem_append_right (by omega)]
        simp
      refine ⟨?_, by rw [hlast]⟩
      by_cases hq_pos : 0 < (TauCeti.ArrowWalk.arrows q).length
      · rw [List.getElem_append_left hq_pos]
        exact (ih_ends hq_pos).1
      · have hq_nil : TauCeti.ArrowWalk.arrows q = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hq_nil, List.nil_append, List.getElem_singleton]
        cases q with
        | nil => rfl
        | cons _ _ => simp [TauCeti.ArrowWalk.arrows_cons] at hq_nil

/-- Any nonempty closed Eulerian circuit in an edge-induced subgraph `H` of $B_k(n-1)$ ($n \ge 2$)
yields a periodic cut-down de Bruijn sequence of period `m = H.coe.arcCount` whose $n$-tuples
are precisely the arcs of `H`. -/
theorem exists_cutDownDeBruijnSeq_of_isEulerian {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (H : (deBruijnDigraph (ZMod k) (n - 1)).Subgraph)
    (hverts : H.verts = { v | ∃ u, H.Adj v u ∨ H.Adj u v })
    (heul : IsEulerianSubgraph H)
    (hne : ∃ a : KTuple k n, H.Adj (tupleSrc hn a) (tupleDst hn a)) :
    ∃ (m : ℕ) (s : ℕ → ZMod k),
      1 ≤ m ∧ IsCutDownDeBruijnSeq k n m s ∧
      ∀ a : KTuple k n,
        (∃ i < m, windowTuple n s i = a) ↔ H.Adj (tupleSrc hn a) (tupleDst hn a) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  have hv₀ : tupleSrc hn a₀ ∈ H.verts := by
    rw [hverts]
    exact ⟨tupleDst hn a₀, .inl ha₀⟩
  have hact : ∀ v : H.verts, H.coe.IsActive v := by
    intro ⟨v, hv⟩
    rw [hverts] at hv
    obtain ⟨u, hvu | huv⟩ := hv
    · exact Digraph.IsActive.of_adj_left (D := H.coe)
        (u := ⟨v, hv⟩) (w := ⟨u, H.tail_vert hvu⟩) hvu
    · exact Digraph.IsActive.of_adj_right (D := H.coe)
        (u := ⟨v, hv⟩) (w := ⟨u, H.head_vert huv⟩) huv
  obtain ⟨p, hp⟩ :=
    (isEulerianSubgraph_iff_exists_closed_isEulerianTrail H ⟨⟨tupleSrc hn a₀, hv₀⟩⟩ hact).mp
      heul ⟨tupleSrc hn a₀, hv₀⟩
  let m := H.coe.arcCount
  have hm_eq : p.length = m := hp.length_eq_arcCount
  have hlen_arrows : p.arrows.length = m := by rw [TauCeti.ArrowWalk.length_arrows, hm_eq]
  have hm_pos : 1 ≤ m := by
    have hmem : (⟨⟨tupleSrc hn a₀, hv₀⟩, ⟨tupleDst hn a₀, H.tail_vert ha₀⟩, ⟨ha₀⟩⟩ :
        Σ x y, H.coe.AdjHom x y) ∈ p.arrows := hp.mem_arrows _
    rw [← hm_eq]
    exact arrowWalk_length_pos_of_ne_nil p (List.ne_nil_of_mem hmem)
  let arr (i : ℕ) (hi : i < m) : Σ x y, H.coe.AdjHom x y :=
    p.arrows[i]'(by rw [hlen_arrows]; exact hi)
  let s : ℕ → ZMod k := fun i ↦
    have hi : i % m < m := Nat.mod_lt i (by omega)
    coord (arr (i % m) hi).1.1 ⟨0, by omega⟩
  have hs_per : ∀ i : ℕ, s (i + m) = s i := by
    intro i
    simp [s, Nat.add_mod_right]
  obtain ⟨hchain_arrows, hends_arrows⟩ := arrowWalk_arrows_props p
  have harr_step : ∀ (t : ℕ) (ht : t + 1 < m),
      (arr (t + 1) ht).1 = (arr t (by omega)).2.1 := by
    intro t ht
    exact hchain_arrows t (by rw [hlen_arrows]; exact ht)
  have harr_wrap : ∀ (hm1 : 0 < m),
      (arr 0 hm1).1 = (arr (m - 1) (by omega)).2.1 := by
    intro hm1
    have h0 := (hends_arrows (by rw [hlen_arrows]; exact hm1)).1
    have hlast := (hends_arrows (by rw [hlen_arrows]; exact hm1)).2
    have hlast' : (arr (m - 1) (by omega)).2.1 = ⟨tupleSrc hn a₀, hv₀⟩ := by
      have hp_eq : p.arrows[m - 1]'(by rw [hlen_arrows]; omega) =
          p.arrows[p.arrows.length - 1]'(by rw [hlen_arrows]; omega) := by
        congr 1
        omega
      dsimp [arr]
      rw [hp_eq]
      exact hlast
    exact h0.trans hlast'.symm
  have hs_arr : ∀ (r : ℕ) (hr : r < m) (j : Fin (n - 1)),
      s (r + j.1) = coord (arr r hr).1.1 j := by
    intro r hr j
    obtain ⟨jval, hjlt⟩ := j
    induction jval generalizing r with
    | zero =>
      simp [s, Nat.mod_eq_of_lt hr]
    | succ jval ih =>
      let u_src : KTuple k (n - 1) := (arr r hr).1.1
      let u_dst : KTuple k (n - 1) := (arr r hr).2.1
      have hadj : DeBruijnAdj u_src u_dst := H.adj_sub (arr r hr).2.2.down
      rw [deBruijnAdj_iff_drop_eq_take (by omega)] at hadj
      have hget : (u_src.val.drop 1)[jval]'(by simp [u_src.length_val]; omega) =
          (u_dst.val.take (n - 1 - 1))[jval]'(by simp [u_dst.length_val]; omega) := by
        simp [hadj]
      simp only [List.getElem_drop, List.getElem_take, val_getElem_eq_coord] at hget
      have hidx : (⟨1 + jval, by omega⟩ : Fin (n - 1)) = ⟨jval + 1, hjlt⟩ := by ext; dsimp; omega
      rw [← hidx, hget]
      by_cases hr1 : r + 1 < m
      · have hstep := harr_step r hr1
        have hih := ih (r + 1) hr1 (by omega)
        have hadd : r + (⟨1 + jval, by omega⟩ : Fin (n - 1)).1 = r + 1 + jval := by dsimp; omega
        rw [hadd, hih]
        exact congrArg (fun v : H.verts ↦ coord v.1 ⟨jval, by omega⟩) hstep
      · have hrm : r = m - 1 := by omega
        subst hrm
        have hwrap := harr_wrap (by omega)
        have hih := ih 0 (by omega) (by omega)
        have hper : s (m - 1 + (⟨1 + jval, by omega⟩ : Fin (n - 1)).1) = s (0 + jval) := by
          dsimp
          have heq : m - 1 + (1 + jval) = jval + m := by omega
          rw [heq, hs_per, Nat.zero_add]
        rw [hper, hih]
        exact congrArg (fun v : H.verts ↦ coord v.1 ⟨jval, by omega⟩) hwrap
  have hwin_eq : ∀ (r : ℕ) (hr : r < m),
      windowTuple n s r = edgeTuple hn (arr r hr).1.1 (arr r hr).2.1 := by
    intro r hr
    ext j
    by_cases hj : j.1 < n - 1
    · have hc := coord_edgeTuple_castSucc hn (arr r hr).1.1 (arr r hr).2.1 ⟨j.1, hj⟩
      rw [hc, ← hs_arr r hr ⟨j.1, hj⟩]
      simp [windowTuple]
    · have hj_eq : j = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
      rw [hj_eq, coord_edgeTuple_last]
      by_cases hr1 : r + 1 < m
      · have hstep := harr_step r hr1
        have hih := hs_arr (r + 1) hr1 ⟨n - 2, by omega⟩
        have hadd : r + (n - 1) = r + 1 + (n - 2) := by omega
        simp only [windowTuple, coord_tupleOfFn, hadd, hih]
        exact congrArg (fun v : H.verts ↦ coord v.1 ⟨n - 2, by omega⟩) hstep
      · have hrm : r = m - 1 := by omega
        subst hrm
        have hwrap := harr_wrap (by omega)
        have hih := hs_arr 0 (by omega) ⟨n - 2, by omega⟩
        have hper : s (m - 1 + (n - 1)) = s (0 + (n - 2)) := by
          have heq : m - 1 + (n - 1) = (n - 2) + m := by omega
          rw [heq, hs_per, Nat.zero_add]
        simp only [windowTuple, coord_tupleOfFn, hper, hih]
        exact congrArg (fun v : H.verts ↦ coord v.1 ⟨n - 2, by omega⟩) hwrap
  refine ⟨m, s, hm_pos, ⟨hm_pos, hs_per, ?_⟩, ?_⟩
  · intro i j hi hj hwin
    rw [hwin_eq i hi, hwin_eq j hj] at hwin
    have hadj_i : DeBruijnAdj (arr i hi).1.1 (arr i hi).2.1 := H.adj_sub (arr i hi).2.2.down
    have hadj_j : DeBruijnAdj (arr j hj).1.1 (arr j hj).2.1 := H.adj_sub (arr j hj).2.2.down
    have hsrc : (arr i hi).1.1 = (arr j hj).1.1 := by
      have hc := congrArg (tupleSrc hn) hwin
      rwa [tupleSrc_edgeTuple, tupleSrc_edgeTuple] at hc
    have hdst : (arr i hi).2.1.1 = (arr j hj).2.1.1 := by
      have hc := congrArg (tupleDst hn) hwin
      rwa [tupleDst_edgeTuple hn hadj_i, tupleDst_edgeTuple hn hadj_j] at hc
    have harr_eq : arr i hi = arr j hj := by
      have hx : (arr i hi).1 = (arr j hj).1 := Subtype.ext hsrc
      have hy : (arr i hi).2.1 = (arr j hj).2.1 := Subtype.ext hdst
      rcases h1 : arr i hi with ⟨x₁, y₁, e₁⟩
      rcases h2 : arr j hj with ⟨x₂, y₂, e₂⟩
      rw [h1, h2] at hx hy
      dsimp at hx hy
      subst hx hy
      simp [Subsingleton.elim e₁ e₂]
    exact (List.nodup_iff_injective_getElem.mp hp.nodup_arrows)
      (a₁ := ⟨i, by rw [hlen_arrows]; exact hi⟩)
      (a₂ := ⟨j, by rw [hlen_arrows]; exact hj⟩) harr_eq
      |> congrArg Fin.val
  · intro a
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hwin_eq i hi]
      have hadj_i : DeBruijnAdj (arr i hi).1.1 (arr i hi).2.1 := H.adj_sub (arr i hi).2.2.down
      rw [tupleSrc_edgeTuple, tupleDst_edgeTuple hn hadj_i]
      exact (arr i hi).2.2.down
    · intro ha
      let e : Σ x y, H.coe.AdjHom x y :=
        ⟨⟨tupleSrc hn a, H.head_vert ha⟩, ⟨tupleDst hn a, H.tail_vert ha⟩, ⟨ha⟩⟩
      obtain ⟨i, hi_len, hget⟩ := List.getElem_of_mem (hp.mem_arrows e)
      have hi : i < m := by rw [hlen_arrows] at hi_len; exact hi_len
      refine ⟨i, hi, ?_⟩
      rw [hwin_eq i hi]
      have harr_i : arr i hi = e := hget
      rw [harr_i]
      dsimp [e]
      exact edgeTuple_tupleSrc_tupleDst hn a

end CutDownDeBruijn

end Papers.arxiv_2607_22350
