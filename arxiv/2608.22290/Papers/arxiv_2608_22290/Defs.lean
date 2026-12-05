module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Guo, Mark Jerrum, "Approximate
   counting of vertices of 0/1 polytopes: a stronger hardness result", arXiv:2608.22290,
   https://arxiv.org/abs/2608.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph
public import PaperLib.Geometry.Convex.ZeroOnePolytope

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.Linarith

/-!
# Definitions for `arXiv:2608.22290`: `#Vertices of a 0/1 Polytope`, Graph $H_4$, and Polytopes $Q$

Formalizes the core objects of Guo and Jerrum (`arXiv:2608.22290`):

1. **Problem `#Vertices of a 0/1 Polytope` (Section 1)**:
   * `ZeroOnePolytopeInput`: rational inequality system $(m, n, A \in \mathbb{Q}^{m \times n},
     b \in \mathbb{Q}^m)$ with injective binary encoding `encZeroOnePolytopeInput`.
   * `ZeroOnePolytopePromise`: promise that $P = \{x \in \mathbb{R}^n \mid A x \le b\}$ is a
     bounded 0/1 polytope (`IsZeroOnePolytope S.polyhedron`, equivalent to `Bornology.IsBounded
     S.polyhedron` together with all extreme points lying in $\{0, 1\}^n$).
   * `polytopeVertexCount`: vertex count
     $v(P) = \mathrm{Nat.card}(P.\mathrm{extremePoints}\ \mathbb{R})$ of $P$ ($0$ when $P =
     \emptyset$).
2. **Four-Vertex Target Graph $H_4$ (Section 2, Equation (1) & Figure 1)**:
   * `h4Graph : LoopedGraph (Fin 2 → Bool)` on $V(H_4) = \{0, 1\}^2$, with $\{c, d\} \in E(H_4)$
     (including self-loops $c = d$) iff $|c|_1 + |d|_1 \ge 2$.
3. **Reduction Polytopes $Q(G)$ and $Q(G, \mathbf{S})$ (Section 2, Equations (2)–(3) & Lemma 3)**:
   * `homPolytopeInput G` and `retPolytopeInput I` in $\mathbb{R}^{2|V(G)|}$, together with their
     polynomial-time computability certificates (`computableInPolyTime_homPolytopeInput` and
     `computableInPolyTime_retPolytopeInput`).
-/

public section

namespace Papers.arxiv_2608_22290

open Cslib.Complexity PaperLib Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Target Graph $H_4$ (Section 2, Equation (1) & Figure 1) -/

/-- Vertex type $\{0, 1\}^2$ (`Fin 2 → Bool`) of the four-vertex graph $H_4$. -/
abbrev H4Vertex := Fin 2 → Bool

/-- Hamming weight $|c|_1 \in \{0, 1, 2\}$ of a vertex $c \in \{0, 1\}^2$ of $H_4$. -/
@[expose] def h4Weight (c : H4Vertex) : ℕ :=
  c 0 |>.toNat.add (c 1).toNat

theorem h4Weight_eq (c : H4Vertex) :
    h4Weight c = (if c 0 then 1 else 0) + (if c 1 then 1 else 0) := by
  unfold h4Weight
  cases c 0 <;> cases c 1 <;> rfl

/-- Binary encoding of `H4Vertex = (Fin 2 → Bool)` as `encPair encBool encBool`. -/
@[expose] def encH4Vertex : H4Vertex ↪ List Bool where
  toFun c := encPair encBool encBool (c 0, c 1)
  inj' c₁ c₂ h := by
    have hp := (encPair encBool encBool).injective h
    funext i
    fin_cases i
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp

@[simp]
theorem encH4Vertex_apply (c : H4Vertex) :
    encH4Vertex c = encPair encBool encBool (c 0, c 1) := rfl

theorem computableInPolyTime_h4Coord0 :
    ComputableInPolyTime (fun c : H4Vertex => c 0) encH4Vertex encBool :=
  ComputableInPolyTime.of_finite _

theorem computableInPolyTime_h4Coord1 :
    ComputableInPolyTime (fun c : H4Vertex => c 1) encH4Vertex encBool :=
  ComputableInPolyTime.of_finite _

/-- **The graph $H_4$** (`arXiv:2608.22290`, Section 2, Equation `(1)` and Figure 1):
vertices are pairs in $\{0, 1\}^2$, and $\{c, d\} \in E(H_4)$ (including $c = d$) iff
$|c|_1 + |d|_1 \ge 2$. Thus `10`, `01`, and `11` form a reflexive triangle while `00` is an
unlooped leaf adjacent only to `11`. -/
@[expose] def h4Graph : LoopedGraph H4Vertex where
  edgePairs := {p | 2 ≤ h4Weight p.1 + h4Weight p.2}
  symm c d h := by
    simp only [Set.mem_ofPred_eq] at h ⊢
    omega

instance instDecidableRelH4Adj : DecidableRel h4Graph.Adj :=
  fun c d => Nat.decLe 2 (h4Weight c + h4Weight d)

theorem h4Graph_adj_iff (c d : H4Vertex) :
    h4Graph.Adj c d ↔ 2 ≤ h4Weight c + h4Weight d := Iff.rfl

/-! ### 2. Problem `#Vertices of a 0/1 Polytope` (Section 1) -/

/-- Instance $(m, n, A \in \mathbb{Q}^{m \times n}, b \in \mathbb{Q}^m)$ of the promise counting
problem `#Vertices of a 0/1 Polytope`. -/
@[ext]
structure ZeroOnePolytopeInput where
  /-- Number of defining linear inequalities $m$. -/
  m : ℕ
  /-- Ambient space dimension $n$. -/
  n : ℕ
  /-- Rational constraint matrix $A \in \mathbb{Q}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℚ
  /-- Rational right-hand side vector $b \in \mathbb{Q}^m$. -/
  b : Fin m → ℚ

/-- Binary encoding of `ZeroOnePolytopeInput` as `(m, n)` in binary followed by the row-major
framed list of rows of $A$ and the framed list of entries of $b$ under `encRat`. -/
def encZeroOnePolytopeInput : ZeroOnePolytopeInput ↪ List Bool where
  toFun S :=
    encPair (encPair encNat encNat)
      (encPair (encList (encList encRat)) (encList encRat))
      ((S.m, S.n),
        (List.ofFn fun i : Fin S.m => List.ofFn fun j : Fin S.n => S.A i j,
          List.ofFn S.b))
  inj' S₁ S₂ h := by
    have hpair := (encPair (encPair encNat encNat)
      (encPair (encList (encList encRat)) (encList encRat))).injective h
    obtain ⟨hmn, hAb⟩ := Prod.mk.inj hpair
    obtain ⟨hm, hn⟩ := Prod.mk.inj hmn
    obtain ⟨hA_list, hb_list⟩ := Prod.mk.inj hAb
    rcases S₁ with ⟨m₁, n₁, A₁, b₁⟩
    rcases S₂ with ⟨m₂, n₂, A₂, b₂⟩
    dsimp only at hm hn hA_list hb_list
    subst hm hn
    have hb : b₁ = b₂ := List.ofFn_injective hb_list
    have hrows := List.ofFn_injective hA_list
    have hA : A₁ = A₂ := by
      ext i j
      have hi := congrFun hrows i
      exact congrFun (List.ofFn_injective hi) j
    subst hb hA
    rfl

/-- The polyhedron $P = \{x \in \mathbb{R}^n \mid A x \le b\}$ defined by an instance `S`. -/
@[expose] def ZeroOnePolytopeInput.polyhedron (S : ZeroOnePolytopeInput) : Set (Fin S.n → ℝ) :=
  linearPolyhedron S.A S.b

/-- **Promise of `#Vertices of a 0/1 Polytope`**: the inequalities $A x \le b$ define a bounded
0/1 polytope $P \subseteq \mathbb{R}^n$. -/
@[expose] def ZeroOnePolytopePromise : Set ZeroOnePolytopeInput :=
  {S | IsZeroOnePolytope S.polyhedron}

/-- Equivalence between `S ∈ ZeroOnePolytopePromise` and boundedness of $\{x \mid A x \le b\}$
together with all vertices belonging to $\{0, 1\}^n$. -/
theorem mem_zeroOnePolytopePromise_iff (S : ZeroOnePolytopeInput) :
    S ∈ ZeroOnePolytopePromise ↔
      Bornology.IsBounded S.polyhedron ∧
        ∀ x ∈ S.polyhedron.extremePoints ℝ, ∀ j : Fin S.n, x j = 0 ∨ x j = 1 :=
  isZeroOnePolytope_linearPolyhedron_iff S.A S.b

/-- **Output $v(P)$ of `#Vertices of a 0/1 Polytope`**: the number of extreme points (vertices)
of $P = \{x \in \mathbb{R}^n \mid A x \le b\}$. -/
@[expose] noncomputable def polytopeVertexCount (S : ZeroOnePolytopeInput) : ℕ :=
  Nat.card (S.polyhedron.extremePoints ℝ)

/-- An empty polytope has $v(P) = 0$ vertices (`arXiv:2608.22290`, Section 1, p. 1). -/
theorem polytopeVertexCount_of_empty {S : ZeroOnePolytopeInput} (h : S.polyhedron = ∅) :
    polytopeVertexCount S = 0 := by
  simp [polytopeVertexCount, h]

/-- Explicit Boolean-vector filter formula for `polytopeVertexCount S` when
`S ∈ ZeroOnePolytopePromise`. -/
theorem polytopeVertexCount_eq_card_filter {S : ZeroOnePolytopeInput}
    (hS : S ∈ ZeroOnePolytopePromise)
    [DecidablePred fun b : Fin S.n → Bool => zeroOnePoint b ∈ S.polyhedron] :
    polytopeVertexCount S =
      (Finset.univ.filter fun b : Fin S.n → Bool => zeroOnePoint b ∈ S.polyhedron).card :=
  IsZeroOnePolytope.ncard_extremePoints_eq_card_filter hS

/-! ### 3. Row-List Builder and Reduction Polytopes $Q(G)$ and $Q(G, \mathbf{S})$ -/

/-- Build a `ZeroOnePolytopeInput` in dimension `n` from an explicit list of `(row, rhs)` pairs. -/
@[expose] def ofInequalityRows (n : ℕ) (rows : List (List ℚ × ℚ)) : ZeroOnePolytopeInput where
  m := rows.length
  n := n
  A := Matrix.of fun (i : Fin rows.length) (j : Fin n) => rows[i.1].1.getD j.1 0
  b := fun i : Fin rows.length => rows[i.1].2

theorem encZeroOnePolytopeInput_ofInequalityRows (n : ℕ) (rows : List (List ℚ × ℚ))
    (hw : ∀ r ∈ rows, r.1.length = n) :
    encZeroOnePolytopeInput (ofInequalityRows n rows) =
      encPair (encPair encNat encNat)
        (encPair (encList (encList encRat)) (encList encRat))
        ((rows.length, n), (rows.map Prod.fst, rows.map Prod.snd)) := by
  unfold encZeroOnePolytopeInput ofInequalityRows
  change encPair (encPair encNat encNat) (encPair (encList (encList encRat)) (encList encRat))
      ((rows.length, n), _) =
    encPair (encPair encNat encNat) (encPair (encList (encList encRat)) (encList encRat))
      ((rows.length, n), _)
  congr 1
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi_rows : i < rows.length := by
        dsimp only at hi2
        simpa only [List.length_map] using hi2
      simp only [List.getElem_ofFn, List.getElem_map]
      have hlen : rows[i].1.length = n := hw rows[i] (List.getElem_mem hi_rows)
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj1 hj2
        have hj_lt : j < rows[i].1.length := by simp only [List.length_ofFn] at hj1; omega
        simp [Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
  · apply List.ext_getElem <;> simp

theorem mem_polyhedron_ofInequalityRows_iff (n : ℕ) (rows : List (List ℚ × ℚ))
    (x : Fin n → ℝ) :
    x ∈ (ofInequalityRows n rows).polyhedron ↔
      ∀ r ∈ rows, (∑ j : Fin n, (r.1.getD j.1 0 : ℝ) * x j) ≤ (r.2 : ℝ) := by
  unfold ZeroOnePolytopeInput.polyhedron ofInequalityRows
  rw [mem_linearPolyhedron_iff]
  simp only [Matrix.of_apply]
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact h ⟨i, hi⟩
  · intro h i
    exact h rows[i.1] (List.getElem_mem i.2)

/-- Single-coordinate row $(\delta_{col, j} \cdot s)_{col < n}$ with right-hand side `rhs`. -/
@[expose] def unitCoordRow (n col : ℕ) (s rhs : ℚ) : List ℚ × ℚ :=
  ((List.range n).map fun j => if j = col then s else 0, rhs)

/-- Box constraints $0 \le y_j \le 1$ (`-y_j ≤ 0` and `y_j ≤ 1`) for $j < n$. -/
@[expose] def boxRows (n : ℕ) : List (List ℚ × ℚ) :=
  (List.range n).flatMap fun j => [unitCoordRow n j (-1) 0, unitCoordRow n j 1 1]

/-- Edge inequality row $-(y_{2u} + y_{2u+1} + y_{2v} + y_{2v+1}) \le -2$ in dimension $2k$. -/
@[expose] def edgeRow (k u v : ℕ) : List ℚ × ℚ :=
  ((List.range (2 * k)).map fun j =>
    if j = 2 * u ∨ j = 2 * u + 1 ∨ j = 2 * v ∨ j = 2 * v + 1 then (-1 : ℚ) else 0,
    -2)

/-- Ordered undirected edge rows ($u < v < k$ with `G.adjBool V[u] V[v] = true`). -/
@[expose] def graphEdgeRows (G : Graph) : List (List ℚ × ℚ) :=
  let V := G.distinctVertices
  let k := V.length
  (List.range k).flatMap fun u =>
    (List.range k).flatMap fun v =>
      if decide (u < v) && G.adjBool (V.getD u 0) (V.getD v 0) then
        [edgeRow k u v]
      else []

/-- Equality rows coding a singleton pin $S_u = \{c\}$ (`y_{2u} = c_0` and `y_{2u+1} = c_1`). -/
@[expose] def pinVertexRows (k u : ℕ) (opt : Option H4Vertex) : List (List ℚ × ℚ) :=
  match opt with
  | none => []
  | some c =>
    let b0 : ℚ := if c 0 then 1 else 0
    let b1 : ℚ := if c 1 then 1 else 0
    [unitCoordRow (2 * k) (2 * u) 1 b0,
     unitCoordRow (2 * k) (2 * u) (-1) (-b0),
     unitCoordRow (2 * k) (2 * u + 1) 1 b1,
     unitCoordRow (2 * k) (2 * u + 1) (-1) (-b1)]

/-- All pin rows of a `PinnedGraph H4Vertex`. -/
@[expose] def graphPinRows (I : PinnedGraph H4Vertex) : List (List ℚ × ℚ) :=
  let k := I.graph.distinctVertices.length
  (List.range k).flatMap fun u =>
    pinVertexRows k u ((I.pins.drop u).headD none)

/-- All inequality rows of $Q(G, \mathbf{S})$. -/
@[expose] def retPolytopeRows (I : PinnedGraph H4Vertex) : List (List ℚ × ℚ) :=
  let k := I.graph.distinctVertices.length
  boxRows (2 * k) ++ graphEdgeRows I.graph ++ graphPinRows I

/-- **Polytope $Q(G, \mathbf{S})$** of Lemma 3 (`arXiv:2608.22290`, Section 2): linear inequality
system in $\mathbb{R}^{2 |V(G)|}$ with box, edge, and singleton-pin constraints. -/
@[expose] def retPolytopeInput (I : PinnedGraph H4Vertex) : ZeroOnePolytopeInput :=
  ofInequalityRows (2 * I.graph.distinctVertices.length) (retPolytopeRows I)

/-- **Polytope $Q(G)$** of Lemma 2 (`arXiv:2608.22290`, Section 2, Equations `(2)`–`(3)`):
unpinned specialization `retPolytopeInput ⟨G, []⟩` containing the box and edge inequalities. -/
@[expose] def homPolytopeInput (G : Graph) : ZeroOnePolytopeInput :=
  retPolytopeInput ⟨G, []⟩

theorem graphPinRows_nil (G : Graph) : graphPinRows ⟨G, []⟩ = [] := by
  simp [graphPinRows, pinVertexRows]

theorem retPolytopeRows_nil (G : Graph) :
    retPolytopeRows ⟨G, []⟩ = boxRows (2 * G.distinctVertices.length) ++ graphEdgeRows G := by
  simp [retPolytopeRows, graphPinRows_nil]

theorem length_fst_mem_retPolytopeRows (I : PinnedGraph H4Vertex) :
    ∀ r ∈ retPolytopeRows I, r.1.length = 2 * I.graph.distinctVertices.length := by
  intro r hr
  simp only [retPolytopeRows, List.mem_append] at hr
  rcases hr with (hbox | hedge) | hpin
  · simp only [boxRows, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hbox
    rcases hbox with ⟨_, _, rfl | rfl⟩ <;> simp [unitCoordRow]
  · simp only [graphEdgeRows, List.mem_flatMap, List.mem_range] at hedge
    rcases hedge with ⟨u, _, v, _, hif⟩
    split_ifs at hif
    · simp only [List.mem_singleton] at hif
      subst hif
      simp [edgeRow]
    · simp at hif
  · simp only [graphPinRows, List.mem_flatMap, List.mem_range] at hpin
    rcases hpin with ⟨u, _, hp⟩
    unfold pinVertexRows at hp
    split at hp
    · simp at hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [unitCoordRow]

/-! ### 4. Polynomial-Time Computability of `retPolytopeInput` and `homPolytopeInput` -/

private lemma computableInPolyTime_of_enc_eq {α β γ : Type*}
    {f : α → β} {g : α → γ}
    {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    (hf : ComputableInPolyTime f encIn encMid) (h : ∀ a, encOut (g a) = encMid (f a)) :
    ComputableInPolyTime g encIn encOut := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hf
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun a => ?_⟩
  rw [h a]
  exact htm a

private lemma computableInPolyTime_unitCoordRow :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℚ) × ℚ => unitCoordRow p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encRat) encRat)
      (encPair (encList encRat) encRat) := by
  unfold unitCoordRow
  fun_prop

private lemma computableInPolyTime_boxRows :
    ComputableInPolyTime boxRows encUnary (encList (encPair (encList encRat) encRat)) := by
  unfold boxRows
  refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hj := ComputableInPolyTime.snd encUnary encUnary
  have hr1 := computableInPolyTime_unitCoordRow.comp
    (((hn.prod hj).prod (ComputableInPolyTime.const (-1 : ℚ))).prod
      (ComputableInPolyTime.const (0 : ℚ)))
  have hr2 := computableInPolyTime_unitCoordRow.comp
    (((hn.prod hj).prod (ComputableInPolyTime.const (1 : ℚ))).prod
      (ComputableInPolyTime.const (1 : ℚ)))
  exact ComputableInPolyTime.cons' hr1
    (ComputableInPolyTime.cons' hr2 (ComputableInPolyTime.const []))

private lemma computableInPolyTime_edgeRow :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => edgeRow p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encList encRat) encRat) := by
  unfold edgeRow
  fun_prop

private lemma computableInPolyTime_graphEdgeRows :
    ComputableInPolyTime graphEdgeRows encGraph (encList (encPair (encList encRat) encRat)) := by
  unfold graphEdgeRows
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hk : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_
  have hk1 := hk.comp (ComputableInPolyTime.fst encGraph encUnary)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk1) ?_
  have hG2 := (ComputableInPolyTime.fst encGraph encUnary).comp
    (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
  have hu2 := (ComputableInPolyTime.snd encGraph encUnary).comp
    (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
  have hv2 := ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary
  have hk2 := hk.comp hG2
  have hget_u : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => ((q.1.1.distinctVertices.drop q.1.2).headD 0))
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.listDropWithInput (hV.comp hG2) hu2)
      (ComputableInPolyTime.const 0)
  have hget_v : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => ((q.1.1.distinctVertices.drop q.2).headD 0))
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.listDropWithInput (hV.comp hG2) hv2)
      (ComputableInPolyTime.const 0)
  have hcond : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        decide (q.1.2 < q.2) && q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
          (q.1.1.distinctVertices.getD q.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool := by
    have hlt : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by
      fun_prop
    have hadj := Graph.computableInPolyTime_adjBool_comp hG2 hget_u hget_v
    have hcond_eq :
        (fun q : (Graph × ℕ) × ℕ =>
          decide (q.1.2 < q.2) && q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0)) =
        (fun q : (Graph × ℕ) × ℕ =>
          decide (q.1.2 < q.2) && q.1.1.adjBool ((q.1.1.distinctVertices.drop q.1.2).headD 0)
            ((q.1.1.distinctVertices.drop q.2).headD 0)) := by
      funext q
      simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
    rw [hcond_eq]
    exact ComputableInPolyTime.bool_and' hlt hadj
  have hrow := computableInPolyTime_edgeRow.comp ((hk2.prod hu2).prod hv2)
  exact ComputableInPolyTime.ite' hcond
    (ComputableInPolyTime.cons' hrow (ComputableInPolyTime.const []))
    (ComputableInPolyTime.const [])

private lemma computableInPolyTime_graphPinRows :
    ComputableInPolyTime graphPinRows (encPinnedGraph encH4Vertex)
      (encList (encPair (encList encRat) encRat)) := by
  unfold graphPinRows
  have hG := computableInPolyTime_pinnedGraph_graph encH4Vertex
  have hpins := computableInPolyTime_pinnedGraph_pins encH4Vertex
  have hk : ComputableInPolyTime
      (fun I : PinnedGraph H4Vertex => I.graph.distinctVertices.length)
      (encPinnedGraph encH4Vertex) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_
  let In := encPair (encPinnedGraph encH4Vertex) encUnary
  have hI : ComputableInPolyTime Prod.fst In (encPinnedGraph encH4Vertex) :=
    ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime Prod.snd In encUnary := ComputableInPolyTime.snd _ _
  have hk_in : ComputableInPolyTime (fun q => q.1.graph.distinctVertices.length) In encUnary :=
    hk.comp hI
  have h2k : ComputableInPolyTime (fun q => 2 * q.1.graph.distinctVertices.length) In encUnary := by
    fun_prop
  have h2u : ComputableInPolyTime (fun q : PinnedGraph H4Vertex × ℕ => 2 * q.2) In encUnary := by
    fun_prop
  have h2u1 : ComputableInPolyTime
      (fun q : PinnedGraph H4Vertex × ℕ => 2 * q.2 + 1) In encUnary := by
    fun_prop
  have hopt : ComputableInPolyTime
      (fun q : PinnedGraph H4Vertex × ℕ => (q.1.pins.drop q.2).headD none)
      In (encOption encH4Vertex) :=
    ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.listDropWithInput (hpins.comp hI) hu)
      (ComputableInPolyTime.const none)
  have hsome : ComputableInPolyTime
      (fun q : PinnedGraph H4Vertex × ℕ => ((q.1.pins.drop q.2).headD none).isSome)
      In encBool := ComputableInPolyTime.optionIsSome hopt
  let defC : H4Vertex := fun _ => false
  have hc : ComputableInPolyTime
      (fun q : PinnedGraph H4Vertex × ℕ => ((q.1.pins.drop q.2).headD none).getD defC)
      In encH4Vertex :=
    ComputableInPolyTime.optionGetDWithInput hopt (ComputableInPolyTime.const defC)
  have hb0 : ComputableInPolyTime
      (fun q : PinnedGraph H4Vertex × ℕ =>
        if (((q.1.pins.drop q.2).headD none).getD defC) 0 then (1 : ℚ) else 0)
      In encRat :=
    ComputableInPolyTime.ite' (computableInPolyTime_h4Coord0.comp hc)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  have hb1 : ComputableInPolyTime
      (fun q : PinnedGraph H4Vertex × ℕ =>
        if (((q.1.pins.drop q.2).headD none).getD defC) 1 then (1 : ℚ) else 0)
      In encRat :=
    ComputableInPolyTime.ite' (computableInPolyTime_h4Coord1.comp hc)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  have hr1 := computableInPolyTime_unitCoordRow.comp
    (((h2k.prod h2u).prod (ComputableInPolyTime.const 1)).prod hb0)
  have hr2 := computableInPolyTime_unitCoordRow.comp
    (((h2k.prod h2u).prod (ComputableInPolyTime.const (-1))).prod
      (ComputableInPolyTime.rat_neg' hb0))
  have hr3 := computableInPolyTime_unitCoordRow.comp
    (((h2k.prod h2u1).prod (ComputableInPolyTime.const 1)).prod hb1)
  have hr4 := computableInPolyTime_unitCoordRow.comp
    (((h2k.prod h2u1).prod (ComputableInPolyTime.const (-1))).prod
      (ComputableInPolyTime.rat_neg' hb1))
  have hfour := ComputableInPolyTime.cons' hr1
    (ComputableInPolyTime.cons' hr2
      (ComputableInPolyTime.cons' hr3
        (ComputableInPolyTime.cons' hr4 (ComputableInPolyTime.const []))))
  have hfn_eq :
      (fun q : PinnedGraph H4Vertex × ℕ =>
        pinVertexRows q.1.graph.distinctVertices.length q.2 ((q.1.pins.drop q.2).headD none)) =
      (fun q : PinnedGraph H4Vertex × ℕ =>
        if ((q.1.pins.drop q.2).headD none).isSome then
          [unitCoordRow (2 * q.1.graph.distinctVertices.length) (2 * q.2) 1
             (if (((q.1.pins.drop q.2).headD none).getD defC) 0 then 1 else 0),
           unitCoordRow (2 * q.1.graph.distinctVertices.length) (2 * q.2) (-1)
             (-(if (((q.1.pins.drop q.2).headD none).getD defC) 0 then (1 : ℚ) else 0)),
           unitCoordRow (2 * q.1.graph.distinctVertices.length) (2 * q.2 + 1) 1
             (if (((q.1.pins.drop q.2).headD none).getD defC) 1 then 1 else 0),
           unitCoordRow (2 * q.1.graph.distinctVertices.length) (2 * q.2 + 1) (-1)
             (-(if (((q.1.pins.drop q.2).headD none).getD defC) 1 then (1 : ℚ) else 0))]
        else []) := by
    funext q
    cases (q.1.pins.drop q.2).headD none <;> simp [pinVertexRows]
  rw [hfn_eq]
  exact ComputableInPolyTime.ite' hsome hfour (ComputableInPolyTime.const [])

/-- Constructing $Q(G, \mathbf{S})$ from $(G, \mathbf{S})$ is computable in deterministic
polynomial time. -/
theorem computableInPolyTime_retPolytopeInput :
    ComputableInPolyTime retPolytopeInput
      (encPinnedGraph encH4Vertex) encZeroOnePolytopeInput := by
  have hG := computableInPolyTime_pinnedGraph_graph encH4Vertex
  have hk : ComputableInPolyTime
      (fun I : PinnedGraph H4Vertex => I.graph.distinctVertices.length)
      (encPinnedGraph encH4Vertex) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have h2k_unary : ComputableInPolyTime
      (fun I : PinnedGraph H4Vertex => 2 * I.graph.distinctVertices.length)
      (encPinnedGraph encH4Vertex) encUnary := by
    fun_prop
  have hrows : ComputableInPolyTime retPolytopeRows
      (encPinnedGraph encH4Vertex) (encList (encPair (encList encRat) encRat)) := by
    unfold retPolytopeRows
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (computableInPolyTime_boxRows.comp h2k_unary)
        (computableInPolyTime_graphEdgeRows.comp hG))
      computableInPolyTime_graphPinRows
  have hm_nat : ComputableInPolyTime
      (fun I : PinnedGraph H4Vertex => (retPolytopeRows I).length)
      (encPinnedGraph encH4Vertex) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list (encPair (encList encRat) encRat)).comp hrows)
  have hn_nat : ComputableInPolyTime
      (fun I : PinnedGraph H4Vertex => 2 * I.graph.distinctVertices.length)
      (encPinnedGraph encH4Vertex) encNat :=
    ComputableInPolyTime.unary_to_binary.comp h2k_unary
  have hA_rows : ComputableInPolyTime
      (fun I : PinnedGraph H4Vertex => (retPolytopeRows I).map Prod.fst)
      (encPinnedGraph encH4Vertex) (encList (encList encRat)) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst (encList encRat) encRat)).comp hrows
  have hb_rows : ComputableInPolyTime
      (fun I : PinnedGraph H4Vertex => (retPolytopeRows I).map Prod.snd)
      (encPinnedGraph encH4Vertex) (encList encRat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.snd (encList encRat) encRat)).comp hrows
  refine computableInPolyTime_of_enc_eq
    (f := fun I : PinnedGraph H4Vertex =>
      (((retPolytopeRows I).length, 2 * I.graph.distinctVertices.length),
        ((retPolytopeRows I).map Prod.fst, (retPolytopeRows I).map Prod.snd)))
    (g := retPolytopeInput)
    ((hm_nat.prod hn_nat).prod (hA_rows.prod hb_rows)) fun I => ?_
  exact encZeroOnePolytopeInput_ofInequalityRows _ _ (length_fst_mem_retPolytopeRows I)

/-- Constructing $Q(G)$ from $G$ is computable in deterministic polynomial time. -/
theorem computableInPolyTime_homPolytopeInput :
    ComputableInPolyTime homPolytopeInput encGraph encZeroOnePolytopeInput := by
  have hid : ComputableInPolyTime (fun G : Graph => G) encGraph encGraph :=
    ComputableInPolyTime.id'
  have hnil : ComputableInPolyTime (fun _ : Graph => ([] : List (Option H4Vertex)))
      encGraph (encList (encOption encH4Vertex)) :=
    ComputableInPolyTime.const []
  have hmk : ComputableInPolyTime (fun G : Graph => (⟨G, []⟩ : PinnedGraph H4Vertex))
      encGraph (encPinnedGraph encH4Vertex) :=
    computableInPolyTime_of_enc_eq
      (f := fun G : Graph => (G, ([] : List (Option H4Vertex))))
      (g := fun G : Graph => (⟨G, []⟩ : PinnedGraph H4Vertex))
      (hid.prod hnil) (fun _ => rfl)
  exact computableInPolyTime_of_enc_eq
    (f := retPolytopeInput ∘ fun G : Graph => (⟨G, []⟩ : PinnedGraph H4Vertex))
    (g := homPolytopeInput)
    (computableInPolyTime_retPolytopeInput.comp hmk) (fun _ => rfl)

/-- The vertex count of `homPolytopeInput G` coincides with that of the unpinned instance
`retPolytopeInput ⟨G, []⟩`. -/
theorem polytopeVertexCount_homPolytopeInput_eq (G : Graph) :
    polytopeVertexCount (homPolytopeInput G) =
      polytopeVertexCount (retPolytopeInput ⟨G, []⟩) :=
  rfl

/-! ### 5. Semantic Membership Characterization of `(retPolytopeInput I).polyhedron` -/

private lemma sum_unitCoordRow {n col : ℕ} (hcol : col < n) (s rhs : ℚ) (y : Fin n → ℝ) :
    (∑ j : Fin n, ((unitCoordRow n col s rhs).1.getD j.1 0 : ℝ) * y j) =
      (s : ℝ) * y ⟨col, hcol⟩ := by
  have hterm : ∀ j : Fin n,
      ((unitCoordRow n col s rhs).1.getD j.1 0 : ℝ) * y j =
        if j = ⟨col, hcol⟩ then (s : ℝ) * y ⟨col, hcol⟩ else 0 := by
    intro j
    have hj : j.1 < ((List.range n).map fun i => if i = col then s else 0).length := by simp [j.2]
    simp only [unitCoordRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some, List.getElem_map, List.getElem_range]
    by_cases heq : j.1 = col
    · have hj_eq : j = ⟨col, hcol⟩ := Fin.ext heq
      subst hj_eq
      simp
    · have hj_ne : j ≠ ⟨col, hcol⟩ := fun h => heq (congrArg Fin.val h)
      simp [heq, hj_ne]
  simp_rw [hterm]
  simp

private lemma sum_edgeRow {k u v : ℕ} (hu : u < k) (hv : v < k) (huv : u < v)
    (y : Fin (2 * k) → ℝ) :
    (∑ j : Fin (2 * k), ((edgeRow k u v).1.getD j.1 0 : ℝ) * y j) =
      -((y ⟨2 * u, by omega⟩ + y ⟨2 * u + 1, by omega⟩) +
        (y ⟨2 * v, by omega⟩ + y ⟨2 * v + 1, by omega⟩)) := by
  let u0 : Fin (2 * k) := ⟨2 * u, by omega⟩
  let u1 : Fin (2 * k) := ⟨2 * u + 1, by omega⟩
  let v0 : Fin (2 * k) := ⟨2 * v, by omega⟩
  let v1 : Fin (2 * k) := ⟨2 * v + 1, by omega⟩
  let S : Finset (Fin (2 * k)) := {u0, u1, v0, v1}
  have hterm : ∀ j : Fin (2 * k),
      ((edgeRow k u v).1.getD j.1 0 : ℝ) * y j =
        if j ∈ S then -y j else 0 := by
    intro j
    have hj : j.1 < ((List.range (2 * k)).map fun i =>
        if i = 2 * u ∨ i = 2 * u + 1 ∨ i = 2 * v ∨ i = 2 * v + 1 then (-1 : ℚ) else 0).length := by
      simp [j.2]
    unfold edgeRow
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    have hmem : (j.1 = 2 * u ∨ j.1 = 2 * u + 1 ∨ j.1 = 2 * v ∨ j.1 = 2 * v + 1) ↔ j ∈ S := by
      simp [S, u0, u1, v0, v1, Fin.ext_iff]
    by_cases hm : j ∈ S
    · have hm' : j.1 = 2 * u ∨ j.1 = 2 * u + 1 ∨ j.1 = 2 * v ∨ j.1 = 2 * v + 1 := hmem.2 hm
      simp only [hm', hm, ↓reduceIte]
      norm_num
    · have hm' : ¬ (j.1 = 2 * u ∨ j.1 = 2 * u + 1 ∨ j.1 = 2 * v ∨ j.1 = 2 * v + 1) :=
        mt hmem.1 hm
      simp only [hm', hm, ↓reduceIte]
      norm_num
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_univ_mem]
  have h01 : u0 ∉ ({u1, v0, v1} : Finset (Fin (2 * k))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, u0, u1, v0, v1, Fin.ext_iff]
    omega
  have h12 : u1 ∉ ({v0, v1} : Finset (Fin (2 * k))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, u1, v0, v1, Fin.ext_iff]
    omega
  have h23 : v0 ≠ v1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [v0, v1] at this
    omega
  dsimp only [S]
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_pair h23]
  dsimp only [u0, u1, v0, v1]
  ring

/-- Raw coordinate characterization of membership in `(retPolytopeInput I).polyhedron`. -/
theorem mem_retPolytopeInput_polyhedron_iff (I : PinnedGraph H4Vertex)
    (y : Fin (2 * I.graph.distinctVertices.length) → ℝ) :
    y ∈ (retPolytopeInput I).polyhedron ↔
      (∀ j : Fin (2 * I.graph.distinctVertices.length), 0 ≤ y j ∧ y j ≤ 1) ∧
      (∀ u v : Fin I.graph.distinctVertices.length,
        I.graph.induced.Adj (I.graph.vertexEquiv u) (I.graph.vertexEquiv v) →
          2 ≤ (y ⟨2 * u.1, by omega⟩ + y ⟨2 * u.1 + 1, by omega⟩) +
              (y ⟨2 * v.1, by omega⟩ + y ⟨2 * v.1 + 1, by omega⟩)) ∧
      (∀ (u : Fin I.graph.distinctVertices.length) (c : H4Vertex),
        I.pinAt u = some c →
          y ⟨2 * u.1, by omega⟩ = (if c 0 then 1 else 0) ∧
          y ⟨2 * u.1 + 1, by omega⟩ = (if c 1 then 1 else 0)) := by
  let k := I.graph.distinctVertices.length
  change y ∈ (ofInequalityRows (2 * k) (retPolytopeRows I)).polyhedron ↔ _
  rw [mem_polyhedron_ofInequalityRows_iff]
  refine ⟨fun h => ?_, fun ⟨hbox, hedge, hpin⟩ r hr => ?_⟩
  · have hbox : ∀ r ∈ boxRows (2 * k), (∑ j : Fin (2 * k), (r.1.getD j.1 0 : ℝ) * y j) ≤ r.2 :=
      fun r hr => h r (by
        simp only [retPolytopeRows, List.mem_append]
        exact Or.inl (Or.inl hr))
    have hedge : ∀ r ∈ graphEdgeRows I.graph,
        (∑ j : Fin (2 * k), (r.1.getD j.1 0 : ℝ) * y j) ≤ r.2 :=
      fun r hr => h r (by
        simp only [retPolytopeRows, List.mem_append]
        exact Or.inl (Or.inr hr))
    have hpin : ∀ r ∈ graphPinRows I, (∑ j : Fin (2 * k), (r.1.getD j.1 0 : ℝ) * y j) ≤ r.2 :=
      fun r hr => h r (by
        simp only [retPolytopeRows, List.mem_append]
        exact Or.inr hr)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hr1 : unitCoordRow (2 * k) j.1 (-1) 0 ∈ boxRows (2 * k) := by
        simp only [boxRows, List.mem_flatMap, List.mem_range]
        exact ⟨j.1, j.2, by simp⟩
      have hr2 : unitCoordRow (2 * k) j.1 1 1 ∈ boxRows (2 * k) := by
        simp only [boxRows, List.mem_flatMap, List.mem_range]
        exact ⟨j.1, j.2, by simp⟩
      have h1 := hbox _ hr1
      have h2 := hbox _ hr2
      rw [sum_unitCoordRow j.2 (-1) 0 y] at h1
      rw [sum_unitCoordRow j.2 1 1 y] at h2
      simp only [Rat.cast_neg, Rat.cast_one, Rat.cast_zero, unitCoordRow] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · intro u v hadj
      have hne : u ≠ v := fun heq => by
        subst heq
        exact I.graph.induced.loopless.irrefl _ hadj
      have hwlog : ∀ a b : Fin k, a.1 < b.1 →
          I.graph.induced.Adj (I.graph.vertexEquiv a) (I.graph.vertexEquiv b) →
            2 ≤ (y ⟨2 * a.1, by omega⟩ + y ⟨2 * a.1 + 1, by omega⟩) +
                (y ⟨2 * b.1, by omega⟩ + y ⟨2 * b.1 + 1, by omega⟩) := by
        intro a b hab hadj_ab
        have hadj_bool : I.graph.adjBool (I.graph.distinctVertices.getD a.1 0)
            (I.graph.distinctVertices.getD b.1 0) = true := by
          rw [Graph.adjBool_eq_true_iff, ← Graph.vertexEquiv_apply, ← Graph.vertexEquiv_apply]
          exact hadj_ab
        have hmem : edgeRow k a.1 b.1 ∈ graphEdgeRows I.graph := by
          dsimp only [graphEdgeRows]
          rw [List.mem_flatMap]
          refine ⟨a.1, List.mem_range.2 a.2, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨b.1, List.mem_range.2 b.2, ?_⟩
          simp only [hab, hadj_bool, decide_true, Bool.true_and, ↓reduceIte, List.mem_singleton]
          rfl
        have hle := hedge _ hmem
        rw [sum_edgeRow a.2 b.2 hab y] at hle
        simp only [edgeRow, Rat.cast_neg, Rat.cast_ofNat] at hle
        linarith
      rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
      · exact hwlog u v hlt hadj
      · exact False.elim (hne (Fin.ext heq))
      · have h := hwlog v u hgt hadj.symm
        linarith
    · intro u c hpu
      have hopt : (I.pins.drop u.1).headD none = some c :=
        (PinnedGraph.pinAt_eq_headD_drop I u).symm.trans hpu
      let b0 : ℚ := if c 0 then 1 else 0
      let b1 : ℚ := if c 1 then 1 else 0
      have hm1 : unitCoordRow (2 * k) (2 * u.1) 1 b0 ∈ graphPinRows I := by
        dsimp only [graphPinRows]
        rw [List.mem_flatMap]
        refine ⟨u.1, List.mem_range.2 u.2, ?_⟩
        rw [hopt]
        dsimp only [pinVertexRows, b0, k]
        simp
      have hm2 : unitCoordRow (2 * k) (2 * u.1) (-1) (-b0) ∈ graphPinRows I := by
        dsimp only [graphPinRows]
        rw [List.mem_flatMap]
        refine ⟨u.1, List.mem_range.2 u.2, ?_⟩
        rw [hopt]
        dsimp only [pinVertexRows, b0, k]
        simp
      have hm3 : unitCoordRow (2 * k) (2 * u.1 + 1) 1 b1 ∈ graphPinRows I := by
        dsimp only [graphPinRows]
        rw [List.mem_flatMap]
        refine ⟨u.1, List.mem_range.2 u.2, ?_⟩
        rw [hopt]
        dsimp only [pinVertexRows, b1, k]
        simp
      have hm4 : unitCoordRow (2 * k) (2 * u.1 + 1) (-1) (-b1) ∈ graphPinRows I := by
        dsimp only [graphPinRows]
        rw [List.mem_flatMap]
        refine ⟨u.1, List.mem_range.2 u.2, ?_⟩
        rw [hopt]
        dsimp only [pinVertexRows, b1, k]
        simp
      have h1 := hpin _ hm1
      have h2 := hpin _ hm2
      have h3 := hpin _ hm3
      have h4 := hpin _ hm4
      rw [sum_unitCoordRow (by omega : 2 * u.1 < 2 * k) 1 b0 y] at h1
      rw [sum_unitCoordRow (by omega : 2 * u.1 < 2 * k) (-1) (-b0) y] at h2
      rw [sum_unitCoordRow (by omega : 2 * u.1 + 1 < 2 * k) 1 b1 y] at h3
      rw [sum_unitCoordRow (by omega : 2 * u.1 + 1 < 2 * k) (-1) (-b1) y] at h4
      simp only [unitCoordRow, Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at h1 h2 h3 h4
      have hc0_eq : (b0 : ℝ) = if c 0 then 1 else 0 := by rcases hc : c 0 <;> simp [b0, hc]
      have hc1_eq : (b1 : ℝ) = if c 1 then 1 else 0 := by rcases hc : c 1 <;> simp [b1, hc]
      exact ⟨by linarith, by linarith⟩
  · simp only [retPolytopeRows, List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · simp only [boxRows, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with ⟨j, hj, rfl | rfl⟩
      · rw [sum_unitCoordRow hj (-1) 0 y]
        simp only [unitCoordRow, Rat.cast_neg, Rat.cast_one, Rat.cast_zero]
        linarith [(hbox ⟨j, hj⟩).1]
      · rw [sum_unitCoordRow hj 1 1 y]
        simp only [unitCoordRow, Rat.cast_one]
        linarith [(hbox ⟨j, hj⟩).2]
    · dsimp only [graphEdgeRows] at hr
      rw [List.mem_flatMap] at hr
      rcases hr with ⟨u, hu_mem, hr⟩
      have hu : u < k := List.mem_range.1 hu_mem
      rw [List.mem_flatMap] at hr
      rcases hr with ⟨v, hv_mem, hif⟩
      have hv : v < k := List.mem_range.1 hv_mem
      split_ifs at hif with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [List.mem_singleton] at hif
        subst hif
        rw [sum_edgeRow hu hv hcond.1 y]
        have hadj : I.graph.induced.Adj (I.graph.vertexEquiv ⟨u, hu⟩)
            (I.graph.vertexEquiv ⟨v, hv⟩) := by
          have hb := hcond.2
          rw [Graph.adjBool_eq_true_iff] at hb
          simpa [Graph.induced_adj, Graph.vertexEquiv_apply] using hb
        have hge2 := hedge ⟨u, hu⟩ ⟨v, hv⟩ hadj
        simp only [edgeRow, Rat.cast_neg, Rat.cast_ofNat]
        linarith
      · simp at hif
    · dsimp only [graphPinRows] at hr
      rw [List.mem_flatMap] at hr
      rcases hr with ⟨u, hu_mem, hp⟩
      have hu : u < k := List.mem_range.1 hu_mem
      dsimp only [pinVertexRows] at hp
      cases hopt : (I.pins.drop u).headD none with
      | none =>
        rw [hopt] at hp
        simp at hp
      | some c =>
        rw [hopt] at hp
        have hpin_u : I.pinAt ⟨u, hu⟩ = some c :=
          (PinnedGraph.pinAt_eq_headD_drop I ⟨u, hu⟩).trans hopt
        obtain ⟨hy0, hy1⟩ := hpin ⟨u, hu⟩ c hpin_u
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · rw [sum_unitCoordRow (by omega : 2 * u < 2 * k) 1 _ y]
          dsimp only [unitCoordRow]
          rcases hc0 : c 0 <;> simp [hc0, hy0]
        · rw [sum_unitCoordRow (by omega : 2 * u < 2 * k) (-1) _ y]
          dsimp only [unitCoordRow]
          rcases hc0 : c 0 <;> simp [hc0, hy0]
        · rw [sum_unitCoordRow (by omega : 2 * u + 1 < 2 * k) 1 _ y]
          dsimp only [unitCoordRow]
          rcases hc1 : c 1 <;> simp [hc1, hy1]
        · rw [sum_unitCoordRow (by omega : 2 * u + 1 < 2 * k) (-1) _ y]
          dsimp only [unitCoordRow]
          rcases hc1 : c 1 <;> simp [hc1, hy1]

end Papers.arxiv_2608_22290
