module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.Defs
public import Papers.arxiv_2605_13074.MemUtils
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Graph Doubling on the Word-RAM (`obs:doubling`)

Formalizes Observation `obs:doubling` (`main.tex:322-325`): given a finite bidirected graph
`G = (V, E)` on `V = Fin n` represented as an edge list of signed endpoints (`BidirectedInstance`),
its doubled directed graph `G'` (`BidirectedGraph.double`) in CSR format
(`Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR`) can be constructed in `O(n + m)` instructions by
a single uniform, width-blind, rand-free `Program .standard r`.

Also provides the linear-time `filterTranslateProg` routine used in the final ultrabubble
enumeration theorem (`main.tex:709-719`) to filter weak superbubbles `(uα, vβ̂)` by `u < v` and
translate them to ultrabubble pairs `(uα, vβ)`.

## Main definitions

* `Papers.«arxiv-2605.13074».encodeSignedNode`, `decodeSignedNode`: bijection between
  `SignedNode (Fin n)` and `Fin (2 * n)` (`v+ ↦ 2v`, `v- ↦ 2v + 1`).
* `Papers.«arxiv-2605.13074».BidirectedInstance`: concrete finite bidirected graph `(n, edges)`,
  with `toBidirectedGraph`, `encode`, `doublePairs`, and `doubleGraph`.
* `Papers.«arxiv-2605.13074».toDigraph`: bridge from `Cslib.Algorithms.WordRAM.DFS.Graph` to
  `Papers.«arxiv-2605.13074».Digraph (Fin G.n)`.
* `Papers.«arxiv-2605.13074».doubleProg`, `filterTranslateProg`: `Memory.Prog` routines.

## Main results

* `Papers.«arxiv-2605.13074».BidirectedInstance.doubleGraph_adj_iff`: exact isomorphism between
  `toDigraph G.doubleGraph` and `G.toBidirectedGraph.double`.
* `Papers.«arxiv-2605.13074».exists_double_program` (**Observation `obs:doubling`**): uniform
  width-blind standard-basis Word-RAM program constructing `G.doubleGraph.encodeCSR` in
  `O(G.n + G.m)` instructions.
* `Papers.«arxiv-2605.13074».filterTranslateProg_realizes`, `filterTranslateProg_spec`:
  linear-time filtering (`x / 2 < y / 2`) and sign-flip translation (`(x, y ^^^ 1)`).
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Bridge from `Cslib.Algorithms.WordRAM.DFS.Graph` to `Digraph` -/

/-- The `Digraph (Fin G.n)` induced by a CSR adjacency-list graph `G`. -/
@[expose] def toDigraph (G : Cslib.Algorithms.WordRAM.DFS.Graph) : Digraph (Fin G.n) where
  Adj u v := v ∈ G.adj u

/-! ### Signed-node integer encoding and `xor 1` sign flip -/

/-- Encode a signed vertex `(v, α)` as `2 * v + α.toNat : Fin (2 * n)`. -/
@[expose] def encodeSignedNode {n : ℕ} (x : SignedNode (Fin n)) : Fin (2 * n) :=
  ⟨x.1.val + x.1.val + x.2.toNat, by have := x.2.toNat_lt; omega⟩

/-- Decode `c : Fin (2 * n)` back to a `SignedNode (Fin n)`. -/
@[expose] def decodeSignedNode {n : ℕ} (c : Fin (2 * n)) : SignedNode (Fin n) :=
  (⟨c.val / 2, by omega⟩, Sign.ofBit c.val)

theorem decodeSignedNode_fst {n : ℕ} (c : Fin (2 * n)) :
    (decodeSignedNode c).1 = ⟨c.val / 2, by omega⟩ := rfl

theorem decodeSignedNode_snd {n : ℕ} (c : Fin (2 * n)) :
    (decodeSignedNode c).2 = Sign.ofBit c.val := rfl

theorem decode_encodeSignedNode {n : ℕ} (x : SignedNode (Fin n)) :
    decodeSignedNode (encodeSignedNode x) = x := by
  rcases x with ⟨⟨v, hv⟩, s⟩
  apply Prod.ext
  · apply Fin.ext
    dsimp only [decodeSignedNode, encodeSignedNode]
    cases s <;> simp <;> omega
  · dsimp only [decodeSignedNode, encodeSignedNode]
    cases s with
    | pos =>
      have h0 : (v + v + Sign.pos.toNat) % 2 = 0 := by simp; omega
      exact Sign.ofBit_of_even h0
    | neg =>
      have h1 : (v + v + Sign.neg.toNat) % 2 ≠ 0 := by simp; omega
      exact Sign.ofBit_of_odd h1

theorem encode_decodeSignedNode {n : ℕ} (c : Fin (2 * n)) :
    encodeSignedNode (decodeSignedNode c) = c := by
  rcases c with ⟨v, hv⟩
  apply Fin.ext
  dsimp only [encodeSignedNode, decodeSignedNode]
  by_cases h : v % 2 = 0
  · rw [Sign.ofBit_of_even h]; simp; omega
  · rw [Sign.ofBit_of_odd h]; simp; omega

theorem encodeSignedNode_injective {n : ℕ} :
    Function.Injective (encodeSignedNode (n := n)) := fun x y h => by
  have := congrArg decodeSignedNode h
  rwa [decode_encodeSignedNode, decode_encodeSignedNode] at this

theorem xor_one_even (k : ℕ) : (k + k) ^^^ 1 = k + k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    have h1 : (k + k) % 2 = 0 := by omega
    have h2 : (k + k + 1) % 2 = 1 := by omega
    simp [Nat.testBit_zero, h1, h2]
  | succ i =>
    have hdiv : (k + k) / 2 = k := by omega
    have hdiv2 : (k + k + 1) / 2 = k := by omega
    simp [Nat.testBit_succ, hdiv, hdiv2]

private theorem xor_one_odd (k : ℕ) : (k + k + 1) ^^^ 1 = k + k := by
  rw [← xor_one_even k, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_one_lt_two_mul {n c : ℕ} (hc : c < 2 * n) : c ^^^ 1 < 2 * n := by
  rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk; rw [xor_one_even]; omega
  · have : c = k + k + 1 := by omega
    rw [this, xor_one_odd]; omega

theorem encodeSignedNode_flip {n : ℕ} (x : SignedNode (Fin n)) :
    (encodeSignedNode x.flip).val = (encodeSignedNode x).val ^^^ 1 := by
  rcases x with ⟨⟨v, hv⟩, s⟩
  cases s with
  | pos =>
    change v + v + 1 = (v + v + 0) ^^^ 1
    rw [show v + v + 0 = v + v from Nat.add_zero _, xor_one_even]
  | neg =>
    change v + v + 0 = (v + v + 1) ^^^ 1
    rw [show v + v + 0 = v + v from Nat.add_zero _, xor_one_odd]

theorem encodeSignedNode_div_two {n : ℕ} (x : SignedNode (Fin n)) :
    (encodeSignedNode x).val / 2 = x.1.val := by
  rcases x with ⟨⟨v, hv⟩, s⟩
  cases s <;> simp [encodeSignedNode] <;> omega

/-! ### Finite bidirected graph instances and their doubled CSR graph -/

/-- A finite bidirected graph on `Fin n` given by an edge list of signed-node pairs. -/
structure BidirectedInstance where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Undirected edges `{uα, vβ}` listed as pairs of signed nodes. -/
  edges : List (SignedNode (Fin n) × SignedNode (Fin n))

namespace BidirectedInstance

/-- Number of bidirected edges `m`. -/
@[expose] def m (G : BidirectedInstance) : ℕ := G.edges.length

/-- The mathematical `BidirectedGraph (Fin G.n)` represented by `G`. -/
@[expose] def toBidirectedGraph (G : BidirectedInstance) : BidirectedGraph (Fin G.n) where
  Edge e := ∃ p ∈ G.edges, s(p.1, p.2) = e

/-- Word-RAM flat encoding `[n, m, a₀, b₀, …, a_{m-1}, b_{m-1}]` where each endpoint is encoded via
`encodeSignedNode`. -/
@[expose] def encode (G : BidirectedInstance) : List ℕ :=
  G.n :: G.m :: G.edges.flatMap fun e =>
    [(encodeSignedNode e.1).val, (encodeSignedNode e.2).val]

/-- The `2 * m` directed arcs of the doubled graph `G'`: each bidirected edge `{uα, vβ}` emits
`(uα, vβ̂)` and `(vβ, uα̂)`. -/
@[expose] def doublePairs (G : BidirectedInstance) : List (Fin (2 * G.n) × Fin (2 * G.n)) :=
  G.edges.flatMap fun e =>
    [(encodeSignedNode e.1, encodeSignedNode e.2.flip),
     (encodeSignedNode e.2, encodeSignedNode e.1.flip)]

/-- The doubled directed graph `G'` as a CSR-ready `Cslib.Algorithms.WordRAM.DFS.Graph`. -/
@[expose] def doubleGraph (G : BidirectedInstance) : Cslib.Algorithms.WordRAM.DFS.Graph where
  n := 2 * G.n
  adj := adjFromPairs (2 * G.n) G.doublePairs

/-- Linear word-size bound covering input, scratch, and doubled CSR output. -/
@[expose] def doubleWordBound (G : BidirectedInstance) : ℕ := 24 * (G.n + G.m + 1)

theorem doubleWordBound_eq (G : BidirectedInstance) :
    G.doubleWordBound = 24 * (G.n + G.m + 1) := rfl

private theorem length_flatMap_two {α β : Type*} (f : α → β × β) (l : List α) :
    (l.flatMap fun e => [(f e).1, (f e).2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

theorem length_encode (G : BidirectedInstance) : G.encode.length = 2 + 2 * G.m := by
  dsimp only [encode, m]
  simp only [List.length_cons]
  have h := length_flatMap_two (fun e : SignedNode (Fin G.n) × SignedNode (Fin G.n) =>
    ((encodeSignedNode e.1).val, (encodeSignedNode e.2).val)) G.edges
  dsimp only at h
  omega

theorem length_doublePairs (G : BidirectedInstance) : G.doublePairs.length = 2 * G.m := by
  simpa [doublePairs, m] using
    length_flatMap_two
      (fun e : SignedNode (Fin G.n) × SignedNode (Fin G.n) =>
        ((encodeSignedNode e.1, encodeSignedNode e.2.flip),
         (encodeSignedNode e.2, encodeSignedNode e.1.flip))) G.edges

theorem doubleGraph_n (G : BidirectedInstance) : G.doubleGraph.n = 2 * G.n := rfl

theorem doubleGraph_m (G : BidirectedInstance) : G.doubleGraph.m = 2 * G.m := by
  change csrOffset (adjFromPairs (2 * G.n) G.doublePairs) (2 * G.n) = 2 * G.m
  rw [csrOffset_adjFromPairs_full, length_doublePairs]

/-- Exact graph isomorphism between `toDigraph G.doubleGraph` and `G.toBidirectedGraph.double`
via `encodeSignedNode`. -/
theorem doubleGraph_adj_iff (G : BidirectedInstance) (x y : SignedNode (Fin G.n)) :
    (toDigraph G.doubleGraph).Adj (encodeSignedNode x) (encodeSignedNode y) ↔
      G.toBidirectedGraph.double.Adj x y := by
  rw [BidirectedGraph.double_adj]
  dsimp only [toDigraph, doubleGraph, toBidirectedGraph]
  rw [mem_adjFromPairs_iff]
  simp only [doublePairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨a, b⟩, he, hpair | hpair⟩
    · have hx : a = x := encodeSignedNode_injective (congrArg Prod.fst hpair).symm
      have hy : b.flip = y := encodeSignedNode_injective (congrArg Prod.snd hpair).symm
      subst hx; have hbf : b = y.flip := by rw [← hy, SignedNode.flip_flip]
      subst hbf; exact ⟨(a, y.flip), he, rfl⟩
    · have hx : b = x := encodeSignedNode_injective (congrArg Prod.fst hpair).symm
      have hy : a.flip = y := encodeSignedNode_injective (congrArg Prod.snd hpair).symm
      subst hx; have haf : a = y.flip := by rw [← hy, SignedNode.flip_flip]
      subst haf; exact ⟨(y.flip, b), he, Sym2.eq_swap⟩
  · rintro ⟨⟨a, b⟩, he, hsym⟩
    rcases Sym2.eq_iff.mp hsym with ⟨hax, hby⟩ | ⟨hay, hbx⟩
    · subst hax; subst hby
      refine ⟨(a, y.flip), he, Or.inl ?_⟩
      simp [SignedNode.flip_flip]
    · subst hay; subst hbx
      refine ⟨(y.flip, b), he, Or.inr ?_⟩
      simp [SignedNode.flip_flip]

theorem inputFits_encode (G : BidirectedInstance) {w : ℕ} (hfit : Fits w G.doubleWordBound) :
    InputFits w G.encode := by
  refine ⟨hfit.of_le (by rw [length_encode]; unfold doubleWordBound; omega), fun v hv => ?_⟩
  simp only [encode, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | ⟨e, -, rfl | rfl⟩
  · exact hfit.of_le (by unfold doubleWordBound; omega)
  · exact hfit.of_le (by unfold doubleWordBound; omega)
  · exact hfit.of_le (by have := (encodeSignedNode e.1).isLt; unfold doubleWordBound; omega)
  · exact hfit.of_le (by have := (encodeSignedNode e.2).isLt; unfold doubleWordBound; omega)

private theorem getElem_flatMap_pair {α β : Type*} (f : α → β × β) (l : List α) (k : ℕ)
    (hk : k < l.length) :
    (l.flatMap fun e => [(f e).1, (f e).2])[2 * k]'(by rw [length_flatMap_two]; omega) =
      (f l[k]).1 ∧
    (l.flatMap fun e => [(f e).1, (f e).2])[2 * k + 1]'(by rw [length_flatMap_two]; omega) =
      (f l[k]).2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < tl.length := by simpa using hk
      obtain ⟨h1, h2⟩ := ih k hk'
      constructor
      · simpa [Nat.mul_succ, Nat.add_assoc] using h1
      · simpa [Nat.mul_succ, Nat.add_assoc] using h2

/-- Initial memory reads the `k`-th bidirected edge `(e.1, e.2)` at `3 + k + k` and
`3 + k + k + 1`. -/
theorem init_mem_edge (G : BidirectedInstance) (k : ℕ) (hk : k < G.m) :
    (Memory.State.init G.encode).mem (3 + k + k) = (encodeSignedNode (G.edges[k]).1).val ∧
    (Memory.State.init G.encode).mem (3 + k + k + 1) = (encodeSignedNode (G.edges[k]).2).val := by
  have hf := getElem_flatMap_pair
    (fun e : SignedNode (Fin G.n) × SignedNode (Fin G.n) =>
      ((encodeSignedNode e.1).val, (encodeSignedNode e.2).val)) G.edges k hk
  have hlen : (G.edges.flatMap fun e =>
      [(encodeSignedNode e.1).val, (encodeSignedNode e.2).val]).length = 2 * G.m :=
    length_flatMap_two (fun e : SignedNode (Fin G.n) × SignedNode (Fin G.n) =>
      ((encodeSignedNode e.1).val, (encodeSignedNode e.2).val)) G.edges
  constructor
  · rw [show 3 + k + k = (2 * k + 1 + 1) + 1 by omega]
    change G.encode.getD (2 * k + 1 + 1) 0 = _
    rw [List.getD_eq_getElem?_getD]
    simp only [encode, List.getElem?_cons_succ]
    rw [List.getElem?_eq_getElem (by omega)]
    exact hf.1
  · rw [show 3 + k + k + 1 = ((2 * k + 1) + 1 + 1) + 1 by omega]
    change G.encode.getD ((2 * k + 1) + 1 + 1) 0 = _
    rw [List.getD_eq_getElem?_getD]
    simp only [encode, List.getElem?_cons_succ]
    rw [List.getElem?_eq_getElem (by omega)]
    exact hf.2

theorem getElem_doublePairs (G : BidirectedInstance) (k : ℕ) (hk : k < G.m) :
    G.doublePairs[2 * k]'(by rw [length_doublePairs]; omega) =
      (encodeSignedNode (G.edges[k]).1, encodeSignedNode (G.edges[k]).2.flip) ∧
    G.doublePairs[2 * k + 1]'(by rw [length_doublePairs]; omega) =
      (encodeSignedNode (G.edges[k]).2, encodeSignedNode (G.edges[k]).1.flip) := by
  simpa [doublePairs] using
    getElem_flatMap_pair
      (fun e : SignedNode (Fin G.n) × SignedNode (Fin G.n) =>
        ((encodeSignedNode e.1, encodeSignedNode e.2.flip),
         (encodeSignedNode e.2, encodeSignedNode e.1.flip))) G.edges k hk

end BidirectedInstance

/-! ### `doubleProg`: linear-time `Memory.Prog` doubling construction -/

private def expandDoubleStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((srcBase, pairBase), k) => do
    let a ← Memory.read (srcBase + k + k)
    let b ← Memory.read (srcBase + k + k + 1)
    let fb := b ^^^ 1
    let fa := a ^^^ 1
    let dst := pairBase + k + k + k + k
    Memory.write dst a
    Memory.write (dst + 1) fb
    Memory.write (dst + 2) b
    Memory.write (dst + 3) fa
    pure (k + 1)

private theorem expandDoubleStep_realizes :
    Realizes .exact expandDoubleStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let ((srcBase, pairBase), k) := d
        let a := s.mem (srcBase + k + k)
        let b := s.mem (srcBase + k + k + 1)
        Fits w 1 ∧
        Fits w (srcBase + k + k + 1) ∧
        Fits w (a ^^^ 1) ∧ Fits w (b ^^^ 1) ∧
        Fits w (pairBase + k + k + k + k + 3) ∧
        Fits w (k + 1))
      (fun _ _ => 0) := by
  unfold expandDoubleStep
  realize
  · rcases d with ⟨⟨sB, pB⟩, k⟩; dsimp only at h ⊢; exact h.2.1.of_le (by omega)
  · exact h.2.1
  · rcases d with ⟨⟨sB, pB⟩, k⟩; dsimp only at h ⊢; exact h.2.2.2.2.1.of_le (by omega)
  · rcases d with ⟨⟨sB, pB⟩, k⟩; dsimp only at h ⊢; exact h.2.2.2.2.1.of_le (by omega)
  · exact h.2.2.2.1
  · exact h.1
  · rcases d with ⟨⟨sB, pB⟩, k⟩; dsimp only at h ⊢; exact h.2.2.2.2.1.of_le (by omega)
  · exact h.2.2.2.2.1
  · exact h.2.2.1
  · exact h.2.2.2.2.2

/-- Core linear-time doubling routine: reads `n` and `m` from `mem 1` and `mem 2` (with edges at
`3 .. 3 + 2m - 1`), allocates workspace, expands the `m` bidirected edges into `2m` directed arcs,
builds the CSR graph via `buildCSRFromPairs`, and returns the output header address holding
`G.doubleGraph.encodeCSR`. -/
def doubleProg : Unit → Memory.Prog ℕ
  | () => do
    let n ← Memory.read 1
    let m ← Memory.read 2
    let n2 := n + n
    let m2 := m + m
    let wsSize := m2 + m2 + n2 + n2 + m2 + 4
    let ws ← Memory.allocDirty wsSize
    let pairBase := ws
    let cntBase := pairBase + m2 + m2
    let outBase := cntBase + n2
    let offBase := outBase + 3
    let edgeBase := offBase + n2 + 1
    let _ ← iterate expandDoubleStep (3, pairBase) m 0
    buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)), (n2, m2))
    Memory.write outBase (n2 + m2 + 3)
    Memory.write (outBase + 1) n2
    Memory.write (outBase + 2) m2
    pure outBase

private theorem expandDoubleStep_exec (srcBase pairBase k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (expandDoubleStep ((srcBase, pairBase), k)) = k + 1 ∧
    (Memory.spec 0).clientState t (expandDoubleStep ((srcBase, pairBase), k)) =
      let a := t.mem (srcBase + k + k)
      let b := t.mem (srcBase + k + k + 1)
      let dst := pairBase + k + k + k + k
      ⟨Function.update (Function.update (Function.update (Function.update t.mem
        dst a) (dst + 1) (b ^^^ 1)) (dst + 2) b) (dst + 3) (a ^^^ 1), t.frontier⟩ := by
  unfold expandDoubleStep
  constructor
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_pure]
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_pure]

private theorem expandDouble_spec (G : BidirectedInstance) {pairBase : ℕ}
    (hdisj : 3 + 2 * G.m ≤ pairBase) {s : Memory.State}
    (hsrc : ∀ k (hk : k < G.m),
      s.mem (3 + k + k) = (encodeSignedNode (G.edges[k]).1).val ∧
      s.mem (3 + k + k + 1) = (encodeSignedNode (G.edges[k]).2).val) :
    let t := (Memory.spec 0).clientState s (iterate expandDoubleStep (3, pairBase) G.m 0)
    t.frontier = s.frontier ∧
    PairsAt G.doublePairs pairBase t.mem ∧
    (∀ a, a < pairBase ∨ pairBase + 4 * G.m ≤ a → t.mem a = s.mem a) := by
  have hinv := iterate_invariant_of expandDoubleStep (3, pairBase)
    (fun rem (k : ℕ) t =>
      k + rem = G.m ∧ t.frontier = s.frontier ∧
      (∀ j (hj : j < 2 * k) (hj' : j < G.doublePairs.length),
        t.mem (pairBase + j + j) = (G.doublePairs[j]'hj').1.val ∧
        t.mem (pairBase + j + j + 1) = (G.doublePairs[j]'hj').2.val) ∧
      (∀ a, a < pairBase ∨ pairBase + 4 * k ≤ a → t.mem a = s.mem a))
    (fun rem k t ⟨hsum, hfr, hp, hout⟩ => by
      obtain ⟨hr_e, hs_e⟩ := expandDoubleStep_exec 3 pairBase k t
      rw [hr_e, hs_e]
      dsimp only
      have hk : k < G.m := by omega
      have ha : t.mem (3 + k + k) = (encodeSignedNode (G.edges[k]).1).val :=
        (hout _ (Or.inl (by omega))).trans (hsrc k hk).1
      have hb : t.mem (3 + k + k + 1) = (encodeSignedNode (G.edges[k]).2).val :=
        (hout _ (Or.inl (by omega))).trans (hsrc k hk).2
      have hdp := G.getElem_doublePairs k hk
      refine ⟨by omega, hfr, fun j hj hj' => ?_, fun a hrange => ?_⟩
      · by_cases hj0 : j < 2 * k
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hp j hj0 hj'
        · by_cases hjeq : j = 2 * k
          · subst hjeq
            have had0 : pairBase + 2 * k + 2 * k = pairBase + k + k + k + k := by omega
            rw [had0, hdp.1, ha, hb, ← encodeSignedNode_flip, ← encodeSignedNode_flip]
            refine ⟨?_, ?_⟩
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_self]
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_self]
          · have hj1 : j = 2 * k + 1 := by omega
            subst hj1
            have had2 : pairBase + (2 * k + 1) + (2 * k + 1) =
                pairBase + k + k + k + k + 2 := by omega
            have had3 : pairBase + k + k + k + k + 2 + 1 =
                pairBase + k + k + k + k + 3 := by omega
            rw [had2, had3, hdp.2, ha, hb, ← encodeSignedNode_flip, ← encodeSignedNode_flip]
            refine ⟨?_, ?_⟩
            · rw [Function.update_of_ne (by omega), Function.update_self]
            · rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hout a (by omega))
    (n := G.m) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ hj _ => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  have hlen := G.length_doublePairs
  have hmend : ((Memory.spec 0).clientResult s (iterate expandDoubleStep (3, pairBase) G.m 0)) =
      G.m := by omega
  refine ⟨hinv.2.1, fun j hj => hinv.2.2.1 j (by omega) hj, fun a ha => hinv.2.2.2 a (by omega)⟩

/-- Exact-basis realization certificate for `doubleProg`. -/
theorem doubleProg_realizes :
    Realizes .exact doubleProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s => ∃ G : BidirectedInstance,
        s = Memory.State.init G.encode ∧ Fits w G.doubleWordBound)
      (fun _ _ => 0) := by
  unfold doubleProg
  realize [expandDoubleStep_realizes, buildCSRFromPairs_realizes]
  all_goals try (
    obtain ⟨G, rfl, hfit⟩ := h
    have hfr : (Memory.State.init G.encode).frontier = 3 + 2 * G.m := by
      simp only [Memory.State.init, G.length_encode]; omega
    have hm1 : (Memory.State.init G.encode).mem 1 = G.n := rfl
    have hm2 : (Memory.State.init G.encode).mem 2 = G.m := rfl
    try rw [hm1]
    try rw [hm2]
    try rw [hfr]
    exact hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega))
  · obtain ⟨G, rfl, hfit⟩ := h
    have hm1 : (Memory.State.init G.encode).mem 1 = G.n := rfl
    have hm2 : (Memory.State.init G.encode).mem 2 = G.m := rfl
    have hfr : (Memory.State.init G.encode).frontier = 3 + 2 * G.m := by
      simp only [Memory.State.init, G.length_encode]; omega
    rw [hm1, hm2]
    set s0 := Memory.State.init G.encode
    set s1 : Memory.State := ⟨s0.mem, s0.frontier + (G.m + G.m + (G.m + G.m) + (G.n + G.n) +
      (G.n + G.n) + (G.m + G.m) + 4)⟩
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (k : ℕ) t =>
        k + rem = G.m ∧
        (∀ a, a < s0.frontier → t.mem a = s0.mem a))
      ?_ (n := G.m) (a := 0) (s := s1) ⟨Nat.zero_add _, fun _ _ => rfl⟩
    intro rem k t ⟨hsum, hlow⟩
    dsimp only
    obtain ⟨hr_e, hs_e⟩ := expandDoubleStep_exec 3 s0.frontier k t
    rw [hr_e, hs_e]
    dsimp only
    have hk : k < G.m := by omega
    have ha : t.mem (3 + k + k) = (encodeSignedNode (G.edges[k]).1).val :=
      (hlow _ (by omega)).trans (G.init_mem_edge k hk).1
    have hb : t.mem (3 + k + k + 1) = (encodeSignedNode (G.edges[k]).2).val :=
      (hlow _ (by omega)).trans (G.init_mem_edge k hk).2
    refine ⟨⟨hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega),
        hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega),
        hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega),
        hfit.of_le (by
          rw [ha]; have := xor_one_lt_two_mul (encodeSignedNode (G.edges[k]).1).isLt
          unfold BidirectedInstance.doubleWordBound; omega),
        hfit.of_le (by
          rw [hb]; have := xor_one_lt_two_mul (encodeSignedNode (G.edges[k]).2).isLt
          unfold BidirectedInstance.doubleWordBound; omega),
        hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega),
        hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega)⟩,
      by omega, fun a ha_lt => ?_⟩
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hlow a ha_lt
  · obtain ⟨G, rfl, hfit⟩ := h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · obtain ⟨G, rfl, hfit⟩ := h
    have hfr : (Memory.State.init G.encode).frontier = 3 + 2 * G.m := by
      simp only [Memory.State.init, G.length_encode]; omega
    have hm1 : (Memory.State.init G.encode).mem 1 = G.n := rfl
    have hm2 : (Memory.State.init G.encode).mem 2 = G.m := rfl
    rw [hm1, hm2]
    have h2n : G.n + G.n = 2 * G.n := by omega
    refine ⟨G.doublePairs.map (fun e => (e.1.cast h2n.symm, e.2.cast h2n.symm)), by
      simp [G.length_doublePairs]; omega, ?_⟩
    have hexp := expandDouble_spec G (pairBase := (Memory.State.init G.encode).frontier)
      (by omega)
      (s := ⟨(Memory.State.init G.encode).mem,
        (Memory.State.init G.encode).frontier + (G.m + G.m + (G.m + G.m) + (G.n + G.n) +
          (G.n + G.n) + (G.m + G.m) + 4)⟩)
      (G.init_mem_edge)
    intro k hk
    have hk' : k < G.doublePairs.length := by simpa using hk
    obtain ⟨h1, h2⟩ := hexp.2.1 k hk'
    exact ⟨by simpa using h1, by simpa using h2⟩

private theorem length_encodeCSR (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    G.encodeCSR.length = G.n + G.m + 3 := by
  simp only [Graph.encodeCSR, List.length_cons, List.length_append, List.length_map,
    List.length_range, List.length_flatMap]
  have hsum : ((List.finRange G.n).map fun u => (G.adj u).length).sum = G.m := by
    have ht : (List.finRange G.n).take G.n = List.finRange G.n :=
      List.take_of_length_le (by simp)
    change ((List.finRange G.n).map fun u => (G.adj u).length).sum = csrOffset G.adj G.n
    simp only [csrOffset, ht]
  rw [hsum]; omega

private theorem outputList_csr (G : Cslib.Algorithms.WordRAM.DFS.Graph) {outBase : ℕ}
    {mem : ℕ → ℕ}
    (hlen : mem outBase = G.n + G.m + 3)
    (hn : mem (outBase + 1) = G.n) (hm : mem (outBase + 2) = G.m)
    (hcsr : CSRAt G.adj (outBase + 3) (outBase + 3 + G.n + 1) mem) :
    outputList mem outBase = G.encodeCSR := by
  have hlen_enc := length_encodeCSR G
  rw [outputList_eq_iff]
  refine ⟨by rw [hlen, hlen_enc], fun i => ?_⟩
  change mem (outBase + 1 + i.val) = G.encodeCSR[i.val]
  rcases i with ⟨idx, hidx⟩
  dsimp only
  match idx with
  | 0 => simpa [Graph.encodeCSR] using hn
  | 1 => simpa [Graph.encodeCSR, Nat.add_assoc] using hm
  | j + 2 =>
    simp only [Graph.encodeCSR, List.getElem_cons_succ]
    have hoffs : ((List.range (G.n + 1)).map (csrOffset G.adj)).length = G.n + 1 := by simp
    by_cases hj : j < G.n + 1
    · rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_map, List.getElem_range]
      have had : outBase + 1 + (j + 2) = outBase + 3 + j := by omega
      rw [had]
      exact hcsr.1 j (by omega)
    · rw [List.getElem_append_right (by omega)]
      set k := j - (G.n + 1)
      have hk : k < G.m := by
        have hidx' : j + 2 < G.n + G.m + 3 := by simpa [hlen_enc] using hidx
        omega
      have hex : ∃ u : Fin G.n, csrOffset G.adj u.val ≤ k ∧
          k < csrOffset G.adj u.val + (G.adj u).length := by
        have hgo : ∀ m ≤ G.n, k < csrOffset G.adj m →
            ∃ u : Fin G.n, u.val < m ∧ csrOffset G.adj u.val ≤ k ∧
              k < csrOffset G.adj u.val + (G.adj u).length := by
          intro m hm_le hlt
          induction m with
          | zero => simp [csrOffset] at hlt
          | succ m ih =>
            have hstep : csrOffset G.adj (m + 1) =
                csrOffset G.adj m + (G.adj ⟨m, by omega⟩).length := by
              have hlt' : m < (List.finRange G.n).length := by simp; omega
              simp only [csrOffset, List.take_succ_eq_append_getElem hlt', List.map_append,
                List.sum_append, List.map_singleton, List.sum_singleton, List.getElem_finRange]
              rfl
            by_cases hkm : k < csrOffset G.adj m
            · obtain ⟨u, hu1, hu2, hu3⟩ := ih (by omega) hkm
              exact ⟨u, by omega, hu2, hu3⟩
            · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, by dsimp only; omega, by dsimp only; omega⟩
        obtain ⟨u, -, h1, h2⟩ := hgo G.n le_rfl hk
        exact ⟨u, h1, h2⟩
      obtain ⟨u, hu1, hu2⟩ := hex
      set r := k - csrOffset G.adj u.val
      have hr : r < (G.adj u).length := by omega
      have had : outBase + 1 + (j + 2) = outBase + 3 + G.n + 1 + csrOffset G.adj u.val + r := by
        omega
      rw [had, hcsr.2 u r hr]
      have hsplit : List.finRange G.n =
          (List.finRange G.n).take u.val ++ u :: (List.finRange G.n).drop (u.val + 1) := by
        conv_lhs => rw [← List.take_append_drop u.val (List.finRange G.n)]
        rw [List.drop_eq_getElem_cons (by simp)]
        simp
      have hlen_pre : (((List.finRange G.n).take u.val).flatMap fun v =>
          (G.adj v).map Fin.val).length = csrOffset G.adj u.val := by
        simp [csrOffset, List.length_flatMap]
      have hflat_len : ((List.finRange G.n).flatMap fun v => (G.adj v).map Fin.val).length =
          G.m := by
        simp only [Graph.encodeCSR, List.length_cons, List.length_append, List.length_map,
          List.length_range] at hlen_enc
        omega
      have hget : ((List.finRange G.n).flatMap fun v => (G.adj v).map Fin.val)[
          csrOffset G.adj u.val + r]'(by omega) = ((G.adj u)[r]).val := by
        have heq : ((List.finRange G.n).flatMap fun v => (G.adj v).map Fin.val)[
            csrOffset G.adj u.val + r]? = some ((G.adj u)[r]).val := by
          conv_lhs => rw [hsplit]
          rw [List.flatMap_append, List.flatMap_cons,
            List.getElem?_append_right (by rw [hlen_pre]; omega), hlen_pre,
            Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hr)]
          simp [hr]
        exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans heq)
      convert hget.symm using 2
      rw [hoffs]; omega

/-- Functional correctness, admissibility, and linear `memoryCost` of `doubleProg`. -/
theorem doubleProg_spec (G : BidirectedInstance) {w : ℕ} (hfit : Fits w G.doubleWordBound) :
    let s0 := Memory.State.init G.encode
    let res := (Memory.spec 0).clientResult s0 (doubleProg ())
    let st := (Memory.spec 0).clientState s0 (doubleProg ())
    (Memory.spec w).ValidHistory s0 ((Memory.spec w).clientHistory s0 (doubleProg ())) ∧
    outputList st.mem res = G.doubleGraph.encodeCSR ∧
    Fits w (res + G.doubleGraph.encodeCSR.length) ∧
    memoryCost (doubleProg ()) s0 ≤ 16 * G.n + 40 * G.m + 20 := by
  dsimp only
  set s0 := Memory.State.init G.encode
  have hm1 : s0.mem 1 = G.n := rfl
  have hm2 : s0.mem 2 = G.m := rfl
  have hfr0 : s0.frontier = 3 + 2 * G.m := by
    simp only [s0, Memory.State.init, G.length_encode]; omega
  have h2n : G.n + G.n = 2 * G.n := by omega
  have h2m : G.m + G.m = 2 * G.m := by omega
  set wsSize := (G.m + G.m) + (G.m + G.m) + (G.n + G.n) + (G.n + G.n) + (G.m + G.m) + 4
  set pairBase := s0.frontier
  set cntBase := pairBase + (G.m + G.m) + (G.m + G.m)
  set outBase := cntBase + (G.n + G.n)
  set offBase := outBase + 3
  set edgeBase := offBase + (G.n + G.n) + 1
  set s1 : Memory.State := ⟨s0.mem, s0.frontier + wsSize⟩
  have hexp := expandDouble_spec G (pairBase := pairBase) (by omega) (s := s1) (G.init_mem_edge)
  set s2 := (Memory.spec 0).clientState s1 (iterate expandDoubleStep (3, pairBase) G.m 0)
  have hlay : BuildCSRLayout pairBase cntBase offBase edgeBase (2 * G.n) G.doublePairs.length := by
    rw [G.length_doublePairs]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hcsr := buildCSRFromPairs_spec G.doublePairs hlay hexp.2.1
  set s3 := (Memory.spec 0).clientState s2
    (buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)),
      (2 * G.n, G.doublePairs.length)))
  have hlen_dp : G.m + G.m = G.doublePairs.length := by rw [G.length_doublePairs]; omega
  have hs3_eq : (Memory.spec 0).clientState s2
      (buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)), (G.n + G.n, G.m + G.m))) =
      s3 := by
    congr 2; exact Prod.ext rfl (Prod.ext h2n hlen_dp)
  have hres_eq : (Memory.spec 0).clientResult s0 (doubleProg ()) = outBase := by
    unfold doubleProg
    rw [clientResult_bind_read, clientResult_bind_read, hm1, hm2]
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty]
    rw [clientResult_bind, clientResult_bind, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_pure]
  have hst_eq : (Memory.spec 0).clientState s0 (doubleProg ()) =
      ⟨Function.update (Function.update (Function.update s3.mem outBase (2 * G.n + 2 * G.m + 3))
        (outBase + 1) (2 * G.n)) (outBase + 2) (2 * G.m), s3.frontier⟩ := by
    unfold doubleProg
    rw [clientState_bind_read, clientState_bind_read, hm1, hm2]
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty]
    rw [clientState_bind, clientState_bind, hs3_eq, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_pure]
    dsimp only [outBase, cntBase, pairBase]
    rw [h2n, h2m]
  have hwf0 : Memory.WellFormed w s0 :=
    Memory.wellFormed_init (G.inputFits_encode hfit)
      (hfit.of_le (by rw [G.length_encode]; unfold BidirectedInstance.doubleWordBound; omega))
  have hwf1 : Memory.WellFormed w s1 :=
    ⟨hfit.of_le (by dsimp only [s1]; unfold BidirectedInstance.doubleWordBound; omega),
      hwf0.mem_fits⟩
  have hv_exp : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (iterate expandDoubleStep (3, pairBase) G.m 0)) := by
    have hgo : ∀ (rem k : ℕ) (t : Memory.State),
        k + rem = G.m → t.frontier = s1.frontier →
        (∀ a, a < pairBase → t.mem a = s0.mem a) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate expandDoubleStep (3, pairBase) rem k)) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
      | succ rem ih =>
        intro k t hsum hfr hlow
        have hk : k < G.m := by omega
        have ha : t.mem (3 + k + k) = (encodeSignedNode (G.edges[k]).1).val :=
          (hlow _ (by omega)).trans (G.init_mem_edge k hk).1
        have hb : t.mem (3 + k + k + 1) = (encodeSignedNode (G.edges[k]).2).val :=
          (hlow _ (by omega)).trans (G.init_mem_edge k hk).2
        refine validHistory_bind_step ?_ ?_
        · exact validHistory_read_bind (by dsimp only [s1] at hfr; omega)
            (validHistory_read_bind (by dsimp only [s1] at hfr; omega)
              (validHistory_write_bind (by dsimp only [s1] at hfr; omega)
                (hfit.of_le (by
                  rw [ha]; have := (encodeSignedNode (G.edges[k]).1).isLt
                  unfold BidirectedInstance.doubleWordBound; omega))
                (validHistory_write_bind (by dsimp only [s1] at hfr ⊢; omega)
                  (hfit.of_le (by
                    rw [hb]; have := xor_one_lt_two_mul (encodeSignedNode (G.edges[k]).2).isLt
                    unfold BidirectedInstance.doubleWordBound; omega))
                  (validHistory_write_bind (by dsimp only [s1] at hfr ⊢; omega)
                    (hfit.of_le (by
                      rw [hb]; have := (encodeSignedNode (G.edges[k]).2).isLt
                      unfold BidirectedInstance.doubleWordBound; omega))
                    (validHistory_write_bind (by dsimp only [s1] at hfr ⊢; omega)
                      (hfit.of_le (by
                        rw [ha]; have := xor_one_lt_two_mul (encodeSignedNode (G.edges[k]).1).isLt
                        unfold BidirectedInstance.doubleWordBound; omega))
                      (validHistory_pure _ _ _))))))
        · obtain ⟨hr_e, hs_e⟩ := expandDoubleStep_exec 3 pairBase k t
          rw [hr_e, hs_e]
          refine ih (k + 1) _ (by omega) hfr fun a ha_lt => ?_
          dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hlow a ha_lt
    exact hgo G.m 0 s1 (Nat.zero_add _) rfl (fun _ _ => rfl)
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 hv_exp
  have hv_csr : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2
        (buildCSRFromPairs
          (((pairBase, cntBase), (offBase, edgeBase)), (G.n + G.n, G.m + G.m)))) := by
    rw [h2n, hlen_dp]
    exact validHistory_buildCSRFromPairs G.doublePairs hwf2 hlay hexp.2.1
      (by rw [hexp.1, G.length_doublePairs]; dsimp only [s1]; omega)
      (by rw [hexp.1]; dsimp only [s1]; omega)
      (by rw [hexp.1]; dsimp only [s1]; omega)
      (by rw [hexp.1, G.length_doublePairs]; dsimp only [s1]; omega)
      (hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega))
      (hfit.of_le (by rw [G.length_doublePairs]; unfold BidirectedInstance.doubleWordBound; omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doubleProg
    refine validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega) ?_)
    rw [hm1, hm2]
    dsimp only
    refine validHistory_allocDirty_bind
      (hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega)) ?_
    refine validHistory_bind_step hv_exp (validHistory_bind_step hv_csr ?_)
    rw [hs3_eq]
    have hfr3 : s3.frontier = s0.frontier + wsSize := hcsr.1.trans hexp.1
    exact validHistory_write_bind (by omega)
      (hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega))
      (validHistory_write_bind (by dsimp only; omega)
        (hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega))
        (validHistory_write_bind (by dsimp only; omega)
          (hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega))
          (validHistory_pure _ _ _)))
  · rw [hres_eq, hst_eq]
    refine outputList_csr G.doubleGraph ?_ ?_ ?_ ?_
    · dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self, G.doubleGraph_n, G.doubleGraph_m]
    · dsimp only
      rw [Function.update_of_ne (by omega), Function.update_self, G.doubleGraph_n]
    · dsimp only
      rw [Function.update_self, G.doubleGraph_m]
    · refine ⟨fun u hu => ?_, fun u j hj => ?_⟩
      · dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hcsr.2.1.1 u hu
      · dsimp only
        have haddr : outBase + 3 + G.doubleGraph.n + 1 + csrOffset G.doubleGraph.adj u.val + j =
            edgeBase + csrOffset (adjFromPairs (2 * G.n) G.doublePairs) u.val + j := by
          dsimp only [edgeBase, offBase, BidirectedInstance.doubleGraph]; omega
        rw [haddr, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hcsr.2.1.2 u j hj
  · rw [hres_eq, length_encodeCSR, G.doubleGraph_n, G.doubleGraph_m]
    exact hfit.of_le (by unfold BidirectedInstance.doubleWordBound; omega)
  · unfold doubleProg
    rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
    have hm1' : ((Memory.spec 0).clientResult s0 (Memory.read 1)) = G.n := rfl
    have hm2' : ((Memory.spec 0).clientResult ((Memory.spec 0).clientState s0 (Memory.read 1))
        (Memory.read 2)) = G.m := rfl
    rw [hm1', hm2']
    dsimp only
    rw [memoryCost_bind', memoryCost_allocDirty, memoryCost_bind', memoryCost_bind']
    have h1 := memoryCost_iterate_le_of expandDoubleStep 6 (3, pairBase)
      (fun _ _ => by
        unfold expandDoubleStep
        exact le_trans (memoryCost_read_bind_le fun _ _ =>
          memoryCost_read_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ =>
              memoryCost_write_bind_le fun _ _ =>
                memoryCost_write_bind_le fun _ _ =>
                  memoryCost_write_bind_le fun _ t => (memoryCost_pure _ t).le) (by omega))
      G.m 0 s1
    have h2 := memoryCost_buildCSRFromPairs pairBase cntBase offBase edgeBase (G.n + G.n)
      (G.m + G.m) s2
    have h3 : ∀ t : Memory.State, memoryCost (do
        Memory.write outBase (G.n + G.n + (G.m + G.m) + 3)
        Memory.write (outBase + 1) (G.n + G.n)
        Memory.write (outBase + 2) (G.m + G.m)
        pure outBase) t ≤ 3 := fun _ =>
      le_trans (memoryCost_write_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ t' => (memoryCost_pure _ t').le) (by omega)
    have h3' := h3 s3
    have hs1_eq : (Memory.spec 0).clientState
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s0 (Memory.read 1))
          (Memory.read 2)) (Memory.allocDirty wsSize) = s1 := rfl
    have hfr_eq : (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s0 (Memory.read 1))
          (Memory.read 2)) (Memory.allocDirty wsSize) = pairBase := rfl
    rw [hs1_eq, hfr_eq, hs3_eq]
    dsimp only [cntBase, outBase, offBase, edgeBase, s2] at h2 h3'
    omega

/-- **Observation `obs:doubling` (`main.tex:322-325`):**
There exists a single uniform, width-blind, rand-free standard-basis Word-RAM program that,
given any finite bidirected graph `G` encoded as `G.encode`, constructs the CSR representation
`G.doubleGraph.encodeCSR` of its doubled directed graph `G'` (isomorphic to
`G.toBidirectedGraph.double` via `encodeSignedNode`) in `O(G.n + G.m)` instructions. -/
theorem exists_double_program :
    ∃ r C : ℕ, 0 < C ∧ ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ (G : BidirectedInstance) => G.encode)
        (fun G _ => C * (G.n + G.m + 1))
        (fun G w => Fits w G.doubleWordBound)
        (fun G => G.doubleGraph.encodeCSR) := by
  obtain ⟨r, C₀, hC₀, prog, hnw, hrf, hprog⟩ := exists_standard_list_program doubleProg_realizes
  refine ⟨r, 41 * C₀, by omega, prog, hnw, hrf, ?_⟩
  intro G w hfit hin
  obtain ⟨hv, hout, hfit_out, hcost⟩ := doubleProg_spec G hfit
  have hlen_fit : Fits w (G.encode.length + 1) :=
    hfit.of_le (by rw [G.length_encode]; unfold BidirectedInstance.doubleWordBound; omega)
  obtain ⟨steps, hexec, hbound⟩ :=
    hprog w G.encode G.doubleGraph.encodeCSR hlen_fit hin ⟨G, rfl, hfit⟩ hv hout hfit_out
  refine ⟨steps, hexec, ?_⟩
  calc steps
      ≤ C₀ * (memoryCost (doubleProg ()) (Memory.State.init G.encode) + 1) := hbound
    _ ≤ C₀ * (16 * G.n + 40 * G.m + 21) := Nat.mul_le_mul_left C₀ (by omega)
    _ ≤ 41 * C₀ * (G.n + G.m + 1) := by nlinarith

/-! ### Linear-time filtering & sign-flip translation (`main.tex:715-718`) -/

/-- Pure specification of filtering weak-superbubble pairs `(x, y)` in `Fin (2 * n)` by
`x.val / 2 < y.val / 2` and translating to ultrabubble pairs `(x, y.flip)`. -/
@[expose] def filterTranslateList {n : ℕ} (pairs : List (Fin (2 * n) × Fin (2 * n))) : List ℕ :=
  (pairs.filter fun p => decide (p.1.val / 2 < p.2.val / 2)).flatMap fun p =>
    [p.1.val, p.2.val ^^^ 1]

theorem filterTranslateList_eq {n : ℕ} (pairs : List (Fin (2 * n) × Fin (2 * n))) :
    filterTranslateList pairs =
      (pairs.filter fun p => decide (p.1.val / 2 < p.2.val / 2)).flatMap fun p =>
        [p.1.val, p.2.val ^^^ 1] := rfl

private def filterTranslateStep : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((inBase, outBase), (k, cnt)) => do
    let x ← Memory.read (inBase + k + k)
    let y ← Memory.read (inBase + k + k + 1)
    let ux := x / 2
    let vy := y / 2
    if ux < vy then do
      let fy := y ^^^ 1
      Memory.write (outBase + 1 + cnt + cnt) x
      Memory.write (outBase + 1 + cnt + cnt + 1) fy
      pure (k + 1, cnt + 1)
    else
      pure (k + 1, cnt)

/-- Filter `len` pairs at `inBase` keeping those with `x / 2 < y / 2`, write `(x, y ^^^ 1)`
starting at `outBase + 1`, write `2 * cnt` at `outBase`, and return `outBase`. -/
def filterTranslateProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((inBase, outBase), len) := d
  let res ← iterate filterTranslateStep (inBase, outBase) len (0, 0)
  Memory.write outBase (res.2 + res.2)
  pure outBase

private theorem filterTranslateStep_realizes :
    Realizes .exact filterTranslateStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        let ((inBase, outBase), (k, cnt)) := d
        let y := s.mem (inBase + k + k + 1)
        Fits w 2 ∧
        Fits w (inBase + k + k + 1) ∧
        Fits w (y ^^^ 1) ∧
        Fits w (outBase + 1 + cnt + cnt + 1) ∧
        Fits w (k + 1) ∧ Fits w (cnt + 1))
      (fun _ _ => 0) := by
  unfold filterTranslateStep
  realize
  all_goals (
    rcases d with ⟨⟨iB, oB⟩, ⟨k, cnt⟩⟩
    dsimp only at h ⊢
    first
    | omega
    | exact h.1.of_le (by omega)
    | exact h.2.1.of_le (by omega)
    | exact h.2.2.1
    | exact h.2.2.2.1.of_le (by omega))

theorem filterTranslateProg_realizes :
    Realizes .exact filterTranslateProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let ((inBase, outBase), len) := d
        (inBase + 2 * len ≤ outBase ∨ outBase + 2 * len + 1 ≤ inBase) ∧
        Fits w 2 ∧ Fits w (inBase + 2 * len + 1) ∧ Fits w (outBase + 2 * len + 1) ∧
        (∀ k, k < len → Fits w (s.mem (inBase + k + k + 1) ^^^ 1)))
      (fun _ _ => 0) := by
  unfold filterTranslateProg
  realize [filterTranslateStep_realizes]
  · rcases d with ⟨⟨inBase, outBase⟩, len⟩
    dsimp only at h ⊢
    obtain ⟨hdisj, hf2, hfi, hfo, hfy⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ) t =>
        st.1 + rem = len ∧ st.2 ≤ st.1 ∧
        (∀ a, a < outBase ∨ outBase + 2 * len + 1 ≤ a → t.mem a = s.mem a))
      ?_ (n := len) (a := (0, 0)) (s := s) ⟨Nat.zero_add _, le_rfl, fun _ _ => rfl⟩
    intro rem ⟨k, cnt⟩ t ⟨hsum, hle, hout⟩
    dsimp only at hsum hle ⊢
    unfold filterTranslateStep
    have hy_eq : t.mem (inBase + k + k + 1) = s.mem (inBase + k + k + 1) := hout _ (by omega)
    refine ⟨⟨hf2, hfi.of_le (by omega), hy_eq ▸ hfy k (by omega), hfo.of_le (by omega),
        hfi.of_le (by omega), hfo.of_le (by omega)⟩, ?_⟩
    rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
      clientState_bind_read]
    dsimp only
    by_cases hlt : t.mem (inBase + k + k) / 2 < t.mem (inBase + k + k + 1) / 2
    · rw [ite_eq_left hlt, clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      refine ⟨by omega, by omega, fun a ha => ?_⟩
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hout a ha
    · rw [ite_eq_right hlt, clientResult_pure, clientState_pure]
      exact ⟨by omega, by omega, hout⟩
  · rcases d with ⟨⟨inBase, outBase⟩, len⟩
    dsimp only at h ⊢
    obtain ⟨hdisj, hf2, hfi, hfo, hfy⟩ := h
    have hinv := iterate_invariant_of filterTranslateStep (inBase, outBase)
      (fun rem (st : ℕ × ℕ) _ => st.1 + rem = len ∧ st.2 ≤ st.1)
      (fun rem ⟨k, cnt⟩ t ⟨hsum, hle⟩ => by
        dsimp only at hsum hle ⊢
        unfold filterTranslateStep
        rw [clientResult_bind_read, clientResult_bind_read]
        dsimp only
        by_cases hlt : t.mem (inBase + k + k) / 2 < t.mem (inBase + k + k + 1) / 2
        · rw [ite_eq_left hlt, clientResult_bind_write, clientResult_bind_write,
            clientResult_pure]; exact ⟨by omega, by omega⟩
        · rw [ite_eq_right hlt, clientResult_pure]; exact ⟨by omega, by omega⟩)
      (n := len) (a := (0, 0)) (s := s) ⟨Nat.zero_add _, le_rfl⟩
    exact hfo.of_le (by omega)

theorem filterTranslateProg_spec {n : ℕ} (pairs : List (Fin (2 * n) × Fin (2 * n)))
    {inBase outBase : ℕ}
    (hdisj : inBase + 2 * pairs.length ≤ outBase ∨ outBase + 2 * pairs.length + 1 ≤ inBase)
    {s : Memory.State} (hpairs : PairsAt pairs inBase s.mem) :
    let st :=
      (Memory.spec 0).clientState s (filterTranslateProg ((inBase, outBase), pairs.length))
    let res :=
      (Memory.spec 0).clientResult s (filterTranslateProg ((inBase, outBase), pairs.length))
    res = outBase ∧ st.frontier = s.frontier ∧
    outputList st.mem outBase = filterTranslateList pairs ∧
    (∀ a, a < outBase ∨ outBase + 2 * pairs.length + 1 ≤ a → st.mem a = s.mem a) := by
  dsimp only
  unfold filterTranslateProg
  dsimp only
  have hinv := iterate_invariant_of filterTranslateStep (inBase, outBase)
    (fun rem (st : ℕ × ℕ) t =>
      st.1 + rem = pairs.length ∧ t.frontier = s.frontier ∧
      2 * st.2 = (filterTranslateList (pairs.take st.1)).length ∧
      (∀ i (hi : i < (filterTranslateList (pairs.take st.1)).length),
        t.mem (outBase + 1 + i) = (filterTranslateList (pairs.take st.1))[i]) ∧
      (∀ a, a < outBase ∨ outBase + 2 * pairs.length + 1 ≤ a → t.mem a = s.mem a))
    (fun rem ⟨k, cnt⟩ t ⟨hsum, hfr, hlen, hmem, hout⟩ => by
      dsimp only at hsum hlen hmem ⊢
      unfold filterTranslateStep
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read]
      dsimp only
      have hk : k < pairs.length := by omega
      have hx : t.mem (inBase + k + k) = (pairs[k]).1.val :=
        (hout _ (by omega)).trans (hpairs k hk).1
      have hy : t.mem (inBase + k + k + 1) = (pairs[k]).2.val :=
        (hout _ (by omega)).trans (hpairs k hk).2
      have htake : pairs.take (k + 1) = pairs.take k ++ [pairs[k]] :=
        List.take_succ_eq_append_getElem hk
      have hcnt_le : cnt ≤ k := by
        have hlen_le : (filterTranslateList (pairs.take k)).length ≤ 2 * (pairs.take k).length := by
          unfold filterTranslateList
          have hflat : ∀ l : List (Fin (2 * n) × Fin (2 * n)),
              (l.flatMap fun p => [p.1.val, p.2.val ^^^ 1]).length = 2 * l.length := by
            intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
          rw [hflat]
          have := List.length_filter_le (fun p : Fin (2 * n) × Fin (2 * n) =>
            decide (p.1.val / 2 < p.2.val / 2)) (pairs.take k)
          omega
        simp [List.length_take] at hlen_le; omega
      by_cases hlt : (pairs[k]).1.val / 2 < (pairs[k]).2.val / 2
      · have hlt' : t.mem (inBase + k + k) / 2 < t.mem (inBase + k + k + 1) / 2 := by
          rw [hx, hy]; exact hlt
        rw [ite_eq_left hlt', clientResult_bind_write, clientState_bind_write,
          clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
        have hfl : filterTranslateList (pairs.take (k + 1)) =
            filterTranslateList (pairs.take k) ++ [(pairs[k]).1.val, (pairs[k]).2.val ^^^ 1] := by
          unfold filterTranslateList
          rw [htake, List.filter_append, List.flatMap_append, List.filter_cons, List.filter_nil]
          simp [hlt]
        refine ⟨by omega, hfr, by rw [hfl, List.length_append]; simp; omega, fun i hi => ?_,
          fun a ha => ?_⟩
        · dsimp only
          by_cases hi_old : i < 2 * cnt
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              hmem i (by omega)]
            simp only [hfl]
            rw [List.getElem_append_left (by omega)]
          · by_cases hi0 : i = 2 * cnt
            · subst hi0
              have had : outBase + 1 + 2 * cnt = outBase + 1 + cnt + cnt := by omega
              rw [had, Function.update_of_ne (by omega), Function.update_self, hx]
              simp only [hfl]
              rw [List.getElem_append_right (by omega)]
              have hsub : 2 * cnt - (filterTranslateList (pairs.take k)).length = 0 := by omega
              simp [hsub]
            · have hi1 : i = 2 * cnt + 1 := by
                rw [hfl, List.length_append] at hi; simp at hi; omega
              subst hi1
              have had : outBase + 1 + (2 * cnt + 1) = outBase + 1 + cnt + cnt + 1 := by omega
              rw [had, Function.update_self, hy]
              simp only [hfl]
              rw [List.getElem_append_right (by omega)]
              have hsub : 2 * cnt + 1 - (filterTranslateList (pairs.take k)).length = 1 := by omega
              simp [hsub]
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hout a ha
      · have hlt' : ¬(t.mem (inBase + k + k) / 2 < t.mem (inBase + k + k + 1) / 2) := by
          rw [hx, hy]; exact hlt
        rw [ite_eq_right hlt', clientResult_pure, clientState_pure]
        have hfl : filterTranslateList (pairs.take (k + 1)) =
            filterTranslateList (pairs.take k) := by
          unfold filterTranslateList
          rw [htake, List.filter_append, List.flatMap_append, List.filter_cons, List.filter_nil]
          simp [hlt]
        refine ⟨by omega, hfr, by rw [hfl]; exact hlen, fun i hi => ?_, hout⟩
        simp only [hfl]; exact hmem i (by rwa [hfl] at hi))
    (n := pairs.length) (a := (0, 0)) (s := s)
    ⟨Nat.zero_add _, rfl, by simp [filterTranslateList],
      fun _ hi => by simp [filterTranslateList] at hi, fun _ _ => rfl⟩
  rw [clientState_bind, clientResult_bind, clientState_bind_write, clientResult_bind_write,
    clientState_pure, clientResult_pure]
  set r := (Memory.spec 0).clientResult s
    (iterate filterTranslateStep (inBase, outBase) pairs.length (0, 0))
  set t1 := (Memory.spec 0).clientState s
    (iterate filterTranslateStep (inBase, outBase) pairs.length (0, 0))
  have hr1 : r.1 = pairs.length := by omega
  have hlen_end : r.2 + r.2 = (filterTranslateList pairs).length := by
    have h := hinv.2.2.1; rw [hr1, List.take_length] at h; omega
  refine ⟨rfl, hinv.2.1, ?_, fun a ha => ?_⟩
  · rw [outputList_eq_iff]
    refine ⟨by dsimp only; rw [Function.update_self, hlen_end], fun i => ?_⟩
    change (Function.update t1.mem outBase (r.2 + r.2)) (outBase + 1 + i.val) =
      (filterTranslateList pairs)[i.val]
    rw [Function.update_of_ne (by omega)]
    have hi_lt : i.val < (filterTranslateList pairs).length := i.isLt
    have h := hinv.2.2.2.1 i.val (by rwa [hr1, List.take_length])
    simpa [hr1, List.take_length] using h
  · dsimp only
    rw [Function.update_of_ne (by omega)]
    exact hinv.2.2.2.2 a ha

theorem validHistory_filterTranslateProg {w n : ℕ} (pairs : List (Fin (2 * n) × Fin (2 * n)))
    {inBase outBase : ℕ} {s : Memory.State}
    (hdisj : inBase + 2 * pairs.length ≤ outBase ∨ outBase + 2 * pairs.length + 1 ≤ inBase)
    (hpairs : PairsAt pairs inBase s.mem)
    (hfri : inBase + 2 * pairs.length ≤ s.frontier)
    (hfro : outBase + 2 * pairs.length + 1 ≤ s.frontier)
    (hfn : Fits w (2 * n)) (hflen : Fits w (2 * pairs.length)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (filterTranslateProg ((inBase, outBase), pairs.length))) := by
  unfold filterTranslateProg
  dsimp only
  have hgo : ∀ (rem k cnt : ℕ) (t : Memory.State),
      k + rem = pairs.length → cnt ≤ k → t.frontier = s.frontier →
      (∀ a, a < outBase ∨ outBase + 2 * pairs.length + 1 ≤ a → t.mem a = s.mem a) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate filterTranslateStep (inBase, outBase) rem (k, cnt))) ∧
      ((Memory.spec 0).clientResult t
        (iterate filterTranslateStep (inBase, outBase) rem (k, cnt))).2 ≤ pairs.length ∧
      ((Memory.spec 0).clientState t
        (iterate filterTranslateStep (inBase, outBase) rem (k, cnt))).frontier = s.frontier := by
    intro rem
    induction rem with
    | zero =>
      intro k cnt t hsum hle hfr _
      refine ⟨validHistory_pure _ _ _, ?_, ?_⟩
      · change ((Memory.spec 0).clientResult t (Pure.pure (k, cnt))).2 ≤ pairs.length
        rw [clientResult_pure]; omega
      · change ((Memory.spec 0).clientState t (Pure.pure (k, cnt))).frontier = s.frontier
        rw [clientState_pure]; exact hfr
    | succ rem ih =>
      intro k cnt t hsum hle hfr hout
      have hk : k < pairs.length := by omega
      have hx : t.mem (inBase + k + k) = (pairs[k]).1.val :=
        (hout _ (by omega)).trans (hpairs k hk).1
      have hy : t.mem (inBase + k + k + 1) = (pairs[k]).2.val :=
        (hout _ (by omega)).trans (hpairs k hk).2
      have hstep_v : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (filterTranslateStep ((inBase, outBase), (k, cnt)))) := by
        unfold filterTranslateStep
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
        exact validHistory_write_bind (by omega)
          (hfn.of_le (by rw [hx]; exact le_of_lt (pairs[k]).1.isLt))
          (validHistory_write_bind (by dsimp only; omega)
            (hfn.of_le (by rw [hy]; exact le_of_lt (xor_one_lt_two_mul (pairs[k]).2.isLt)))
            (validHistory_pure _ _ _))
      by_cases hlt : t.mem (inBase + k + k) / 2 < t.mem (inBase + k + k + 1) / 2
      · obtain ⟨hv_rest, hcnt_rest, hfr_rest⟩ := ih (k + 1) (cnt + 1)
          ⟨Function.update (Function.update t.mem (outBase + 1 + cnt + cnt)
              (t.mem (inBase + k + k)))
            (outBase + 1 + cnt + cnt + 1) (t.mem (inBase + k + k + 1) ^^^ 1), t.frontier⟩
          (by omega) (by omega) hfr (fun a ha => by
            dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hout a ha)
        have hstep_eq :
            (Memory.spec 0).clientResult t
                (filterTranslateStep ((inBase, outBase), (k, cnt))) =
              (k + 1, cnt + 1) ∧
            (Memory.spec 0).clientState t
                (filterTranslateStep ((inBase, outBase), (k, cnt))) =
              ⟨Function.update (Function.update t.mem (outBase + 1 + cnt + cnt)
                  (t.mem (inBase + k + k)))
                (outBase + 1 + cnt + cnt + 1) (t.mem (inBase + k + k + 1) ^^^ 1),
                t.frontier⟩ := by
          unfold filterTranslateStep
          rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
            clientState_bind_read, ite_eq_left hlt, clientResult_bind_write,
            clientState_bind_write, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          exact ⟨rfl, rfl⟩
        refine ⟨validHistory_bind_step hstep_v (by rw [hstep_eq.1, hstep_eq.2]; exact hv_rest),
          ?_, ?_⟩
        · change ((Memory.spec 0).clientResult t
            (filterTranslateStep ((inBase, outBase), (k, cnt)) >>=
              iterate filterTranslateStep (inBase, outBase) rem)).2 ≤ pairs.length
          rw [clientResult_bind, hstep_eq.1, hstep_eq.2]; exact hcnt_rest
        · change ((Memory.spec 0).clientState t
            (filterTranslateStep ((inBase, outBase), (k, cnt)) >>=
              iterate filterTranslateStep (inBase, outBase) rem)).frontier = s.frontier
          rw [clientState_bind, hstep_eq.1, hstep_eq.2]; exact hfr_rest
      · obtain ⟨hv_rest, hcnt_rest, hfr_rest⟩ := ih (k + 1) cnt t (by omega) (by omega) hfr hout
        have hstep_eq :
            (Memory.spec 0).clientResult t
                (filterTranslateStep ((inBase, outBase), (k, cnt))) =
              (k + 1, cnt) ∧
            (Memory.spec 0).clientState t
                (filterTranslateStep ((inBase, outBase), (k, cnt))) = t := by
          unfold filterTranslateStep
          rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
            clientState_bind_read, ite_eq_right hlt, clientResult_pure, clientState_pure]
          exact ⟨rfl, rfl⟩
        refine ⟨validHistory_bind_step hstep_v (by rw [hstep_eq.1, hstep_eq.2]; exact hv_rest),
          ?_, ?_⟩
        · change ((Memory.spec 0).clientResult t
            (filterTranslateStep ((inBase, outBase), (k, cnt)) >>=
              iterate filterTranslateStep (inBase, outBase) rem)).2 ≤ pairs.length
          rw [clientResult_bind, hstep_eq.1, hstep_eq.2]; exact hcnt_rest
        · change ((Memory.spec 0).clientState t
            (filterTranslateStep ((inBase, outBase), (k, cnt)) >>=
              iterate filterTranslateStep (inBase, outBase) rem)).frontier = s.frontier
          rw [clientState_bind, hstep_eq.1, hstep_eq.2]; exact hfr_rest
  obtain ⟨hv1, hcnt1, hfr1⟩ := hgo pairs.length 0 0 s (Nat.zero_add _) le_rfl rfl (fun _ _ => rfl)
  refine validHistory_bind_step hv1 ?_
  exact validHistory_write_bind (by omega) (hflen.of_le (by omega)) (validHistory_pure _ _ _)

theorem memoryCost_filterTranslateProg (inBase outBase len : ℕ) (s : Memory.State) :
    memoryCost (filterTranslateProg ((inBase, outBase), len)) s ≤ 4 * len + 1 := by
  unfold filterTranslateProg
  dsimp only
  have hit := memoryCost_iterate_le_of filterTranslateStep 4 (inBase, outBase)
    (fun ⟨k, cnt⟩ _ => by
      unfold filterTranslateStep
      refine le_trans (memoryCost_read_bind_le (k := 3) fun _ _ =>
        memoryCost_read_bind_le (k := 2) fun _ _ =>
          memoryCost_ite_le (k := 2)
            (le_trans (memoryCost_write_bind_le (k := 1) fun _ _ =>
              le_trans (memoryCost_write_bind_le (k := 0) fun _ t => (memoryCost_pure _ t).le)
                (by omega)) (by omega))
            (by rw [memoryCost_pure]; omega)) (by omega))
    len (0, 0) s
  exact le_trans (memoryCost_bind_le hit (k₂ := 1) fun _ _ =>
    le_trans (memoryCost_write_bind_le (k := 0) fun _ t => (memoryCost_pure _ t).le) (by omega))
    (by omega)

end Papers.arxiv_2605_13074
