module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Karpov, Klas Markstrom, Soren
   Riis, Bei Zhou, "Improved lower bounds for the maximum size of Condorcet domains",
   arXiv:2601.07336, https://arxiv.org/abs/2601.07336. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07336.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Kernel-verified prefix-DAG lower-bound engine for peak-pit Condorcet domains

A peak-pit never condition (`iN1` or `iN3`) on a triple `(a < b < c)` is a pure prohibition on the
unordered prefix sets `P ⊆ Fin n` appearing along linear orders in the domain:
* `a` never top (`1N1`) forbids `P ∩ {a, b, c} = {a}`;
* `a` never bottom (`1N3`) forbids `P ∩ {a, b, c} = {b, c}`;
* `b` never top (`2N1`) forbids `P ∩ {a, b, c} = {b}`;
* `b` never bottom (`2N3`) forbids `P ∩ {a, b, c} = {a, c}`;
* `c` never top (`3N1`) forbids `P ∩ {a, b, c} = {c}`;
* `c` never bottom (`3N3`) forbids `P ∩ {a, b, c} = {a, b}`.

Because peak-pit prefix sets have VC-dimension at most `2`, even a `3,168,833`-order peak-pit
domain on `n = 20` alternatives has only `V = 211` prefix-set vertices and `400` edges. Storing the
vertex-membership matrix column-major as `n` integers (`colMask[x]` has bit `u` set iff
`x ∈ S_u`) lets Lean's kernel check all `C(n, 3)` triples across all `V` vertices via primitive
bitwise operations in milliseconds, with zero `native_decide` and only standard Lean axioms.

## Main definitions

* `PeakPitDAGCert`: compact prefix-DAG certificate (`n`, `V`, `colMask`, `edges`, `ways`).
* `PeakPitDAGCert.isValid`: computable kernel-reducible validator for peak-pit domains.
* `PeakPitDAGCert.isMaxWidthValid`: stricter validator restricting triples to `{2N1, 2N3}`
  (guaranteeing maximum width).
* `PeakPitDAGCert.pathCount`: certified lower bound `ways.getD 0 0`.

## Main results

* `PeakPitDAGCert.pathCount_le_maxPeakPitCDSize`: `cert.isValid = true → cert.pathCount ≤ h(n)`.
* `PeakPitDAGCert.pathCount_le_maxCDSize`: `cert.isValid = true → cert.pathCount ≤ f(n)`.
* `PeakPitDAGCert.pathCount_le_maxPeakPitMaxWidthCDSize`:
  `cert.isMaxWidthValid = true → cert.pathCount ≤ g(n)`.
-/

public section

namespace Papers.arxiv_2601_07336

open Cslib.GameTheory.SocialChoice

/-! ### Binary-split range quantification (logarithmic kernel stack depth) -/

section RangeCheck

/-- Check `p i = true` for all `lo ≤ i < lo + len` using binary midpoint splitting so that kernel
recursion depth is `O(log len)` (depth `≤ 16` suffices for `len ≤ 65536`). -/
@[expose] def allRangeAux : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, len, p =>
    if len == 0 then true
    else if len == 1 then p lo
    else false
  | f + 1, lo, len, p =>
    if len == 0 then true
    else if len == 1 then p lo
    else
      let half := len / 2
      allRangeAux f lo half p && allRangeAux f (lo + half) (len - half) p

/-- Check `p i = true` for all `lo ≤ i < hi`. -/
@[expose] def allRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  allRangeAux 16 lo (hi - lo) p

/-- Check `p i = true` for all `0 ≤ i < m`. -/
@[expose] def allLt (m : ℕ) (p : ℕ → Bool) : Bool :=
  allRangeAux 16 0 m p

private theorem allRangeAux_eq_true {fuel lo len : ℕ} {p : ℕ → Bool}
    (h : allRangeAux fuel lo len p = true) :
    ∀ i, lo ≤ i → i < lo + len → p i = true := by
  induction fuel generalizing lo len with
  | zero =>
    unfold allRangeAux at h
    by_cases h0 : len = 0
    · intro i hi1 hi2; omega
    · by_cases h1 : len = 1
      · simp only [h1, beq_iff_eq, ↓reduceIte] at h
        intro i hi1 hi2
        have : i = lo := by omega
        subst this
        exact h
      · simp only [h0, h1, beq_iff_eq, ↓reduceIte, Bool.false_eq_true] at h
  | succ f ih =>
    unfold allRangeAux at h
    by_cases h0 : len = 0
    · intro i hi1 hi2; omega
    · by_cases h1 : len = 1
      · simp only [h1, beq_iff_eq, ↓reduceIte] at h
        intro i hi1 hi2
        have : i = lo := by omega
        subst this
        exact h
      · simp only [h0, h1, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at h
        intro i hi1 hi2
        by_cases hlt : i < lo + len / 2
        · exact ih h.1 i hi1 hlt
        · exact ih h.2 i (by omega) (by omega)

private theorem allRange_eq_true {lo hi : ℕ} {p : ℕ → Bool}
    (h : allRange lo hi p = true) :
    ∀ i, lo ≤ i → i < hi → p i = true := by
  intro i h1 h2
  exact allRangeAux_eq_true h i h1 (by omega)

private theorem allLt_eq_true {m : ℕ} {p : ℕ → Bool} (h : allLt m p = true) :
    ∀ i, i < m → p i = true := by
  intro i hi
  exact allRangeAux_eq_true h i (Nat.zero_le i) (by omega)

end RangeCheck

/-! ### Prefix-DAG certificate and computable validator -/

section CertDef

/-- A compact prefix-DAG certificate for a peak-pit Condorcet domain on `n` alternatives.
Vertices `0, …, V - 1` represent prefix sets `S_u ⊆ Fin n` in topological order (`S_0 = ∅`,
`S_{V - 1} = univ`), encoded column-major in `colMask` (`(colMask.getD x 0).testBit u` iff
`x ∈ S_u`), together with outgoing edges `edges[u]` (pairs `(x, v)` with `u < v` and
`S_v = S_u ∪ {x}`) and DP lower-bound counts `ways[u]`. -/
@[ext] structure PeakPitDAGCert : Type where
  /-- Number of alternatives. -/
  n : ℕ
  /-- Number of prefix-set vertices (`0 < V`). -/
  V : ℕ
  /-- Column-major membership bitmasks: bit `u` of `colMask[x]` is `1` iff `x ∈ S_u`. -/
  colMask : List ℕ
  /-- Outgoing edge lists: `(x, v) ∈ edges[u]` transitions `S_u ↦ S_u ∪ {x} = S_v`. -/
  edges : List (List (ℕ × ℕ))
  /-- Certified lower bound on the number of paths from each vertex `u` to `V - 1`. -/
  ways : List ℕ

namespace PeakPitDAGCert

/-- Test whether alternative `x` belongs to the prefix set of vertex `u`. -/
@[expose] def inPrefix (cert : PeakPitDAGCert) (u x : ℕ) : Bool :=
  (cert.colMask.getD x 0).testBit u

/-- Check that edge labels `(x, v)` in an outgoing list have strictly increasing first
coordinates (ensuring pairwise distinct outgoing alternatives). -/
@[expose] def edgesSorted : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (x₁, _) :: (x₂, v₂) :: rest => decide (x₁ < x₂) && edgesSorted ((x₂, v₂) :: rest)

/-- Check that a single outgoing edge `(x, v)` from `u` advances to `u < v < V` and flips only
alternative `x` from `false` to `true`. -/
@[expose] def checkEdge (cert : PeakPitDAGCert) (u : ℕ) (e : ℕ × ℕ) : Bool :=
  let x := e.1
  let v := e.2
  decide (x < cert.n) && decide (u < v) && decide (v < cert.V) &&
    allLt cert.n fun y =>
      let m := cert.colMask.getD y 0
      if y == x then !(m.testBit u) && m.testBit v
      else m.testBit u == m.testBit v

/-- Sum of `ways[v]` over all outgoing edges `(x, v)` in `es`. -/
@[expose] def sumEdgeWays (cert : PeakPitDAGCert) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, v) :: rest => cert.ways.getD v 0 + sumEdgeWays cert rest

/-- Check all vertices `u < V`: sorted distinct edge labels, valid transitions, and DP inequality
`ways[u] ≤ ∑_{(x, v) ∈ edges[u]} ways[v]` for `u < V - 1`. -/
@[expose] def checkVertices (cert : PeakPitDAGCert) : Bool :=
  allLt cert.V fun u =>
    let es := cert.edges.getD u []
    edgesSorted es &&
      es.all (checkEdge cert u) &&
      if u + 1 < cert.V then decide (cert.ways.getD u 0 ≤ sumEdgeWays cert es) else true

/-- Check that every ordered triple `0 ≤ a < b < c < n` satisfies at least one peak-pit rule
(or at least one of `{2N1, 2N3}` when `maxWidthOnly = true`) across all `V` prefix sets. -/
@[expose] def checkTriples (cert : PeakPitDAGCert) (maxWidthOnly : Bool) : Bool :=
  let allV := (1 <<< cert.V) - 1
  allLt cert.n fun a =>
    let ma := cert.colMask.getD a 0
    let ca := allV ^^^ ma
    allRange (a + 1) cert.n fun b =>
      let mb := cert.colMask.getD b 0
      let cb := allV ^^^ mb
      allRange (b + 1) cert.n fun c =>
        let mc := cert.colMask.getD c 0
        let cc := allV ^^^ mc
        if maxWidthOnly then
          (ca &&& mb &&& cc == 0) || (ma &&& cb &&& mc == 0)
        else
          (ma &&& cb &&& cc == 0) || (ca &&& mb &&& mc == 0) ||
          (ca &&& mb &&& cc == 0) || (ma &&& cb &&& mc == 0) ||
          (ca &&& cb &&& mc == 0) || (ma &&& mb &&& cc == 0)

/-- Core computable validator shared by peak-pit and peak-pit max-width certificates. -/
@[expose] def isValidCore (cert : PeakPitDAGCert) (maxWidthOnly : Bool) : Bool :=
  decide (0 < cert.V) &&
    (cert.ways.getD (cert.V - 1) 0 == 1) &&
    allLt cert.n (fun x => !(cert.inPrefix 0 x) && cert.inPrefix (cert.V - 1) x) &&
    cert.checkVertices &&
    cert.checkTriples maxWidthOnly

/-- Computable kernel-reducible validator for peak-pit Condorcet domain lower bounds. -/
@[expose] def isValid (cert : PeakPitDAGCert) : Bool :=
  cert.isValidCore false

/-- Computable kernel-reducible validator for peak-pit maximum-width (`{2N1, 2N3}`) lower bounds. -/
@[expose] def isMaxWidthValid (cert : PeakPitDAGCert) : Bool :=
  cert.isValidCore true

/-- Certified lower bound on the number of linear orders in the domain. -/
@[expose] def pathCount (cert : PeakPitDAGCert) : ℕ :=
  cert.ways.getD 0 0

end PeakPitDAGCert

end CertDef

/-! ### Soundness proofs (standard Lean axioms) -/

section Soundness

private theorem edgesSorted_tail {e : ℕ × ℕ} {es : List (ℕ × ℕ)}
    (h : PeakPitDAGCert.edgesSorted (e :: es) = true) :
    PeakPitDAGCert.edgesSorted es = true := by
  cases es with
  | nil => rfl
  | cons e₂ rest =>
    unfold PeakPitDAGCert.edgesSorted at h
    simp only [Bool.and_eq_true] at h
    exact h.2

private theorem edgesSorted_lt_of_mem {x v : ℕ} {es : List (ℕ × ℕ)}
    (h : PeakPitDAGCert.edgesSorted ((x, v) :: es) = true) :
    ∀ e ∈ es, x < e.1 := by
  induction es generalizing x v with
  | nil => intro e he; cases he
  | cons e₂ rest ih =>
    rcases e₂ with ⟨x₂, v₂⟩
    unfold PeakPitDAGCert.edgesSorted at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hxlt, hrest⟩ := h
    intro e he
    rcases List.mem_cons.1 he with rfl | hmem
    · exact hxlt
    · exact lt_trans hxlt (ih hrest e hmem)

private theorem testBit_compl_of_lt {V m u : ℕ} (hu : u < V) :
    (((1 <<< V) - 1) ^^^ m).testBit u = !(m.testBit u) := by
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hu, Bool.true_xor]

private theorem triple_bit_forbid {x y z u : ℕ} (h : (x &&& y &&& z) = 0) :
    ¬ (x.testBit u = true ∧ y.testBit u = true ∧ z.testBit u = true) := by
  rintro ⟨hx, hy, hz⟩
  have h0 : (x &&& y &&& z).testBit u = false := by rw [h, Nat.zero_testBit]
  rw [Nat.testBit_and, Nat.testBit_and, hx, hy, hz] at h0
  cases h0

/-- Complete lists of `Fin n` induce rankings via `List.idxOf`. -/
private def rankingOfList {n : ℕ} (l : List (Fin n))
    (hmem : ∀ x : Fin n, x ∈ l) : Ranking (Fin n) where
  Prefers x y := l.idxOf x < l.idxOf y
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans
  total x y hxy := lt_or_gt_of_ne fun heq ↦ by
    have hx : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 (hmem x)
    have hy : l.idxOf y < l.length := List.idxOf_lt_length_iff.2 (hmem y)
    have hgx := List.getElem_idxOf hx
    have hgy := List.getElem_idxOf hy
    have hget : l[l.idxOf x] = l[l.idxOf y] := by simp only [heq]
    rw [hgx, hgy] at hget
    exact hxy hget

private theorem mem_take_iff_idxOf_lt {n : ℕ} {l : List (Fin n)} (hnodup : l.Nodup)
    (hmem : ∀ x : Fin n, x ∈ l) {k : ℕ} (hk : k ≤ l.length) (x : Fin n) :
    x ∈ l.take k ↔ l.idxOf x < k := by
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, hget⟩ := hx
    have hik : i < k := by
      have := List.length_take (i := k) (l := l)
      omega
    have hil : i < l.length := lt_of_lt_of_le hik hk
    rw [List.getElem_take] at hget
    have hidx : l.idxOf x = i := by
      rw [← hget]
      exact hnodup.idxOf_getElem i hil
    omega
  · intro hlt
    have hxlen : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 (hmem x)
    rw [List.mem_iff_getElem]
    refine ⟨l.idxOf x, ?_, ?_⟩
    · rw [List.length_take]; omega
    · rw [List.getElem_take]
      exact List.getElem_idxOf hxlen

private theorem rankingOfList_injective {n : ℕ} {l₁ l₂ : List (Fin n)}
    (hn₁ : l₁.Nodup) (hm₁ : ∀ x : Fin n, x ∈ l₁)
    (hn₂ : l₂.Nodup) (hm₂ : ∀ x : Fin n, x ∈ l₂)
    (heq : rankingOfList l₁ hm₁ = rankingOfList l₂ hm₂) :
    l₁ = l₂ := by
  -- Both lists have length `n` and the same `idxOf` ordering, so `l₁.idxOf x = l₂.idxOf x` for all
  -- `x` (by counting elements strictly preceding `x`).
  have hpref : ∀ x y : Fin n, l₁.idxOf x < l₁.idxOf y ↔ l₂.idxOf x < l₂.idxOf y := by
    intro x y
    exact congrArg (fun r : Ranking (Fin n) ↦ r.Prefers x y) heq |>.to_iff
  have hlen₁ : l₁.length = n := by
    have h1 : l₁.toFinset = Finset.univ := by
      ext x; simp [hm₁ x]
    have h2 := List.toFinset_card_of_nodup hn₁
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  have hlen₂ : l₂.length = n := by
    have h1 : l₂.toFinset = Finset.univ := by
      ext x; simp [hm₂ x]
    have h2 := List.toFinset_card_of_nodup hn₂
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  have hidx_eq : ∀ x : Fin n, l₁.idxOf x = l₂.idxOf x := by
    intro x
    have hcard_lt : ∀ (l : List (Fin n)) (hn : l.Nodup) (hm : ∀ y, y ∈ l),
        (Finset.univ.filter fun y : Fin n ↦ l.idxOf y < l.idxOf x).card = l.idxOf x := by
      intro l hn hm
      have hxlen : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 (hm x)
      have htake : (l.take (l.idxOf x)).toFinset =
          Finset.univ.filter fun y : Fin n ↦ l.idxOf y < l.idxOf x := by
        ext y
        simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact mem_take_iff_idxOf_lt hn hm (le_of_lt hxlen) y
      rw [← htake, List.toFinset_card_of_nodup (hn.take), List.length_take]
      omega
    have hfilt : (Finset.univ.filter fun y : Fin n ↦ l₁.idxOf y < l₁.idxOf x) =
        (Finset.univ.filter fun y : Fin n ↦ l₂.idxOf y < l₂.idxOf x) := by
      ext y; simp [hpref y x]
    rw [← hcard_lt l₁ hn₁ hm₁, ← hcard_lt l₂ hn₂ hm₂, hfilt]
  refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ ↦ ?_
  have h1 : l₁.idxOf l₁[i] = i := hn₁.idxOf_getElem i hi₁
  have h2 : l₂.idxOf l₁[i] = i := (hidx_eq l₁[i]).symm.trans h1
  have hget := List.getElem_idxOf (x := l₁[i]) (xs := l₂) (List.idxOf_lt_length_iff.2 (hm₂ _))
  simpa [h2] using hget.symm

/-- Set of all valid outgoing label lists from vertex `u` to sink `V - 1`, computed with recursion
depth `fuel`. -/
private noncomputable def pathLabelSetAux (cert : PeakPitDAGCert) :
    ℕ → ℕ → Finset (List (Fin cert.n))
  | 0, _ => ∅
  | f + 1, u =>
    if u = cert.V - 1 then {[]}
    else
      (cert.edges.getD u []).foldr
        (fun e acc ↦
          if hx : e.1 < cert.n then
            ((pathLabelSetAux cert f e.2).image (fun l ↦ (⟨e.1, hx⟩ : Fin cert.n) :: l)) ∪ acc
          else acc)
        ∅

/-- Helper lemma on `List.foldr` union of branch images: membership, invariant preservation, and
exact cardinality when branch labels are strictly increasing. -/
private theorem foldr_branch_props {n : ℕ}
    (f : ℕ → Finset (List (Fin n))) (w : ℕ → ℕ)
    (es : List (ℕ × ℕ))
    (hsorted : PeakPitDAGCert.edgesSorted es = true)
    (hbound : ∀ e ∈ es, e.1 < n ∧ w e.2 ≤ (f e.2).card) :
    let U := es.foldr
      (fun e acc ↦
        if hx : e.1 < n then ((f e.2).image (fun l ↦ (⟨e.1, hx⟩ : Fin n) :: l)) ∪ acc
        else acc)
      ∅
    (∀ l ∈ U, ∃ (e : ℕ × ℕ) (hx : e.1 < n), e ∈ es ∧
      ∃ l' ∈ f e.2, l = (⟨e.1, hx⟩ : Fin n) :: l') ∧
    (es.foldr (fun e acc ↦ w e.2 + acc) 0 ≤ U.card) := by
  classical
  induction es with
  | nil =>
    exact ⟨fun l hl ↦ by simp at hl, by simp⟩
  | cons e rest ih =>
    rcases e with ⟨x, v⟩
    have hx : x < n := (hbound (x, v) (List.mem_cons_self ..)).1
    have hwv : w v ≤ (f v).card := (hbound (x, v) (List.mem_cons_self ..)).2
    have hrest := ih (edgesSorted_tail hsorted)
      (fun e' he' ↦ hbound e' (List.mem_cons_of_mem _ he'))
    have hlt_rest := edgesSorted_lt_of_mem hsorted
    dsimp only [List.foldr]
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    set R := rest.foldr
      (fun e acc ↦
        if hx' : e.1 < n then ((f e.2).image (fun l ↦ (⟨e.1, hx'⟩ : Fin n) :: l)) ∪ acc
        else acc)
      ∅
    constructor
    · intro l hl
      rcases Finset.mem_union.1 hl with hl1 | hl2
      · rcases Finset.mem_image.1 hl1 with ⟨l', hl', rfl⟩
        exact ⟨(x, v), hx, List.mem_cons_self .., l', hl', rfl⟩
      · obtain ⟨e', hx', he', l', hl', rfl⟩ := hrest.1 l hl2
        exact ⟨e', hx', List.mem_cons_of_mem _ he', l', hl', rfl⟩
    · have hdisj : Disjoint ((f v).image (fun l ↦ (⟨x, hx⟩ : Fin n) :: l)) R := by
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        rcases Finset.mem_image.1 hl1 with ⟨l₁, -, rfl⟩
        obtain ⟨e', hx', he', l₂, -, heq⟩ := hrest.1 _ hl2
        have hhead : (⟨x, hx⟩ : Fin n) = ⟨e'.1, hx'⟩ := List.cons.inj heq |>.1
        have hxeq : x = e'.1 := congrArg Fin.val hhead
        exact ne_of_lt (hlt_rest e' he') hxeq
      have hinj : Function.Injective (fun l : List (Fin n) ↦ (⟨x, hx⟩ : Fin n) :: l) :=
        fun _ _ h ↦ (List.cons.inj h).2
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
      exact Nat.add_le_add hwv hrest.2

private theorem sumEdgeWays_eq_foldr (cert : PeakPitDAGCert) (es : List (ℕ × ℕ)) :
    cert.sumEdgeWays es = es.foldr (fun e acc ↦ cert.ways.getD e.2 0 + acc) 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨x, v⟩
    simp only [PeakPitDAGCert.sumEdgeWays, List.foldr, ih]

/-- Core inductive invariant of `pathLabelSetAux`: for every `u < V` with `V - 1 - u < fuel`,
`ways[u] ≤ |pathLabelSetAux cert fuel u|`, every list `l` in the set is a duplicate-free ordering
of `{y | y ∉ S_u}`, and every prefix `l.take k` extends `S_u` to a valid DAG vertex `S_w`. -/
private theorem pathLabelSetAux_sound {cert : PeakPitDAGCert} {mw : Bool}
    (hvalid : cert.isValidCore mw = true) :
    ∀ fuel u, u < cert.V → cert.V - 1 - u < fuel →
      cert.ways.getD u 0 ≤ (pathLabelSetAux cert fuel u).card ∧
      ∀ l ∈ pathLabelSetAux cert fuel u,
        l.Nodup ∧
        (∀ y : Fin cert.n, y ∈ l ↔ cert.inPrefix u y.val = false) ∧
        (∀ k ≤ l.length, ∃ w < cert.V, ∀ y : Fin cert.n,
          cert.inPrefix w y.val = true ↔ (cert.inPrefix u y.val = true ∨ y ∈ l.take k)) := by
  -- Unpack `isValidCore`.
  unfold PeakPitDAGCert.isValidCore at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
  obtain ⟨⟨⟨⟨hVpos, hwaySink⟩, hEnds⟩, hVerts⟩, _⟩ := hvalid
  have hEndsAll := allLt_eq_true hEnds
  have hVertsAll := allLt_eq_true hVerts
  intro fuel
  induction fuel with
  | zero => intro u _ hlt; omega
  | succ f ih =>
    intro u hu hfuel
    unfold pathLabelSetAux
    by_cases hsink : u = cert.V - 1
    · subst hsink
      simp only [↓reduceIte]
      refine ⟨by rw [hwaySink]; simp, ?_⟩
      intro l hl
      rw [Finset.mem_singleton] at hl
      subst hl
      refine ⟨List.nodup_nil, ?_, ?_⟩
      · intro y
        have hy := hEndsAll y.val y.isLt
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
        simp [hy.2]
      · intro k hk
        refine ⟨cert.V - 1, hu, fun y ↦ ?_⟩
        simp
    · simp only [hsink, ↓reduceIte]
      have hult : u + 1 < cert.V := by omega
      have hvu := hVertsAll u hu
      simp only [Bool.and_eq_true, hult, ↓reduceIte, decide_eq_true_eq, List.all_eq_true] at hvu
      obtain ⟨⟨hsorted, hedges⟩, hdp⟩ := hvu
      have hedge_prop : ∀ e ∈ cert.edges.getD u [],
          e.1 < cert.n ∧ u < e.2 ∧ e.2 < cert.V ∧
          (∀ y : Fin cert.n,
            if y.val = e.1 then
              cert.inPrefix u y.val = false ∧ cert.inPrefix e.2 y.val = true
            else
              cert.inPrefix u y.val = cert.inPrefix e.2 y.val) := by
        intro e he
        have hce := hedges e he
        unfold PeakPitDAGCert.checkEdge at hce
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hce
        obtain ⟨⟨⟨hxlt, huv⟩, hvV⟩, hallY⟩ := hce
        refine ⟨hxlt, huv, hvV, fun y ↦ ?_⟩
        have hy := allLt_eq_true hallY y.val y.isLt
        by_cases hyx : y.val = e.1
        · simp only [hyx, ↓reduceIte]
          simp only [hyx, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hy
          simpa [hyx, PeakPitDAGCert.inPrefix] using hy
        · simp only [hyx, ↓reduceIte]
          have hbeq : (y.val == e.1) = false := beq_false_of_ne hyx
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hy
          exact hy
      have hbranch := foldr_branch_props (pathLabelSetAux cert f) (fun v ↦ cert.ways.getD v 0)
        (cert.edges.getD u []) hsorted (fun e he ↦ by
          have hep := hedge_prop e he
          exact ⟨hep.1, (ih e.2 hep.2.2.1 (by omega)).1⟩)
      constructor
      · rw [sumEdgeWays_eq_foldr] at hdp
        exact hdp.trans hbranch.2
      · intro l hl
        obtain ⟨e, hx, he, l', hl', rfl⟩ := hbranch.1 l hl
        have hep := hedge_prop e he
        have ⟨hnodup', hmem', hpre'⟩ := (ih e.2 hep.2.2.1 (by omega)).2 l' hl'
        have hx_flip : cert.inPrefix u e.1 = false ∧ cert.inPrefix e.2 e.1 = true := by
          simpa using hep.2.2.2 ⟨e.1, hx⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hxin ↦ ?_, hnodup'⟩
          have hfalse := (hmem' ⟨e.1, hx⟩).1 hxin
          rw [hx_flip.2] at hfalse
          cases hfalse
        · intro y
          rw [List.mem_cons, hmem' y]
          by_cases hyx : y.val = e.1
          · have hyeq : y = ⟨e.1, hx⟩ := Fin.ext hyx
            subst hyeq
            simp [hx_flip.1]
          · have hne : y ≠ ⟨e.1, hx⟩ := fun h ↦ hyx (congrArg Fin.val h)
            have hsame : cert.inPrefix u y.val = cert.inPrefix e.2 y.val := by
              simpa [hyx] using hep.2.2.2 y
            simp [hne, hsame]
        · intro k hk
          cases k with
          | zero =>
            refine ⟨u, hu, fun y ↦ ?_⟩
            simp
          | succ k' =>
            have hk' : k' ≤ l'.length := by simp at hk; omega
            obtain ⟨w, hwV, hw⟩ := hpre' k' hk'
            refine ⟨w, hwV, fun y ↦ ?_⟩
            rw [hw y, List.take_succ_cons, List.mem_cons]
            by_cases hyx : y.val = e.1
            · have hyeq : y = ⟨e.1, hx⟩ := Fin.ext hyx
              subst hyeq
              simp [hx_flip.2]
            · have hne : y ≠ ⟨e.1, hx⟩ := fun h ↦ hyx (congrArg Fin.val h)
              have hsame : cert.inPrefix u y.val = cert.inPrefix e.2 y.val := by
                simpa [hyx] using hep.2.2.2 y
              simp [hne, hsame]

/-- Extract the peak-pit `TripleAssignment (Fin cert.n)` certified by `cert.checkTriples mw = true`,
proving that every rule is peak-pit (and in `{2N1, 2N3}` when `mw = true`) and every prefix set
`S_w` (`w < V`) avoids the forbidden pattern of that rule. -/
private theorem exists_certified_assignment {cert : PeakPitDAGCert} {mw : Bool}
    (hvalid : cert.isValidCore mw = true) :
    ∃ N : TripleAssignment (Fin cert.n),
      (∀ t, (N t).IsPeakPit) ∧
      (mw = true → ∀ t, N t = AxisNeverRule.twoNOne ∨ N t = AxisNeverRule.twoNBot) ∧
      ∀ (l : List (Fin cert.n)) (_ : l.Nodup) (hm : ∀ x : Fin cert.n, x ∈ l),
        (∀ k ≤ l.length, ∃ w < cert.V, ∀ y : Fin cert.n,
          cert.inPrefix w y.val = true ↔ y ∈ l.take k) →
        rankingOfList l hm ∈ domainOfAssignment N := by
  classical
  unfold PeakPitDAGCert.isValidCore at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
  have hTriples := hvalid.2
  unfold PeakPitDAGCert.checkTriples at hTriples
  have hrule_for : ∀ t : OrderedTriple (Fin cert.n),
      ∃ rule : AxisNeverRule,
        rule.IsPeakPit ∧
        (mw = true → rule = AxisNeverRule.twoNOne ∨ rule = AxisNeverRule.twoNBot) ∧
        ∀ (l : List (Fin cert.n)) (_ : l.Nodup) (hm : ∀ x : Fin cert.n, x ∈ l),
          (∀ k ≤ l.length, ∃ w < cert.V, ∀ y : Fin cert.n,
            cert.inPrefix w y.val = true ↔ y ∈ l.take k) →
          SatisfiesAxisRule (rankingOfList l hm) t.fst t.snd t.thd rule := by
    intro t
    have ha := allLt_eq_true hTriples t.fst.val t.fst.isLt
    have hb := allRange_eq_true ha t.snd.val (Nat.succ_le_of_lt t.fst_lt_snd) t.snd.isLt
    have hc := allRange_eq_true hb t.thd.val (Nat.succ_le_of_lt t.snd_lt_thd) t.thd.isLt
    set ma := cert.colMask.getD t.fst.val 0
    set mb := cert.colMask.getD t.snd.val 0
    set mc := cert.colMask.getD t.thd.val 0
    set allV := (1 <<< cert.V) - 1
    set ca := allV ^^^ ma
    set cb := allV ^^^ mb
    set cc := allV ^^^ mc
    -- Helper: turning a prefix-set prohibition at all `w < V` into a never-top / never-bot rule.
    have hnot_top : ∀ (x y z : Fin cert.n)
        (hforb : ∀ w < cert.V, ¬ (cert.inPrefix w x.val = true ∧
          cert.inPrefix w y.val = false ∧ cert.inPrefix w z.val = false))
        (l : List (Fin cert.n)) (hn : l.Nodup) (hm : ∀ u, u ∈ l)
        (hpre : ∀ k ≤ l.length, ∃ w < cert.V, ∀ u, cert.inPrefix w u.val = true ↔ u ∈ l.take k),
        ¬ HasTriplePos (rankingOfList l hm) x y z .top := by
      intro x y z hforb l hn hm hpre htop
      rw [hasTriplePos_top_iff] at htop
      obtain ⟨hxy, hxz⟩ := htop
      have hkx : l.idxOf x + 1 ≤ l.length := Nat.succ_le_of_lt (List.idxOf_lt_length_iff.2 (hm x))
      obtain ⟨w, hwV, hw⟩ := hpre (l.idxOf x + 1) hkx
      have hwx : cert.inPrefix w x.val = true :=
        (hw x).2 ((mem_take_iff_idxOf_lt hn hm hkx x).2 (Nat.lt_succ_self _))
      have hwy : cert.inPrefix w y.val = false := by
        cases hby : cert.inPrefix w y.val with
        | false => rfl
        | true =>
          have := (mem_take_iff_idxOf_lt hn hm hkx y).1 ((hw y).1 hby)
          have : l.idxOf x < l.idxOf y := hxy
          omega
      have hwz : cert.inPrefix w z.val = false := by
        cases hbz : cert.inPrefix w z.val with
        | false => rfl
        | true =>
          have := (mem_take_iff_idxOf_lt hn hm hkx z).1 ((hw z).1 hbz)
          have : l.idxOf x < l.idxOf z := hxz
          omega
      exact hforb w hwV ⟨hwx, hwy, hwz⟩
    have hnot_bot : ∀ (x y z : Fin cert.n)
        (hforb : ∀ w < cert.V, ¬ (cert.inPrefix w x.val = false ∧
          cert.inPrefix w y.val = true ∧ cert.inPrefix w z.val = true))
        (l : List (Fin cert.n)) (hn : l.Nodup) (hm : ∀ u, u ∈ l)
        (hpre : ∀ k ≤ l.length, ∃ w < cert.V, ∀ u, cert.inPrefix w u.val = true ↔ u ∈ l.take k),
        ¬ HasTriplePos (rankingOfList l hm) x y z .bot := by
      intro x y z hforb l hn hm hpre hbot
      rw [hasTriplePos_bot_iff] at hbot
      obtain ⟨hyx, hzx⟩ := hbot
      have hkx : l.idxOf x ≤ l.length := le_of_lt (List.idxOf_lt_length_iff.2 (hm x))
      obtain ⟨w, hwV, hw⟩ := hpre (l.idxOf x) hkx
      have hwx : cert.inPrefix w x.val = false := by
        cases hbx : cert.inPrefix w x.val with
        | false => rfl
        | true =>
          have := (mem_take_iff_idxOf_lt hn hm hkx x).1 ((hw x).1 hbx)
          omega
      have hwy : cert.inPrefix w y.val = true :=
        (hw y).2 ((mem_take_iff_idxOf_lt hn hm hkx y).2 hyx)
      have hwz : cert.inPrefix w z.val = true :=
        (hw z).2 ((mem_take_iff_idxOf_lt hn hm hkx z).2 hzx)
      exact hforb w hwV ⟨hwx, hwy, hwz⟩
    have hcompl_true : ∀ (x : Fin cert.n) {w : ℕ}, w < cert.V → cert.inPrefix w x.val = false →
        (allV ^^^ cert.colMask.getD x.val 0).testBit w = true := by
      intro x w hwV hx
      rw [show allV = (1 <<< cert.V) - 1 from rfl, testBit_compl_of_lt hwV]
      simpa [PeakPitDAGCert.inPrefix] using hx
    cases mw with
    | true =>
      simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with h2n1 | h2n3
      · refine ⟨AxisNeverRule.twoNOne, AxisNeverRule.isPeakPit_twoNOne,
          fun _ ↦ Or.inl rfl, fun l hn hm hpre ↦ ?_⟩
        rw [satisfiesAxisRule_twoNOne_iff]
        refine hnot_top t.snd t.fst t.thd (fun w hwV ⟨hb, ha, hc⟩ ↦ ?_) l hn hm hpre
        exact triple_bit_forbid (u := w) h2n1
          ⟨hcompl_true t.fst hwV ha, hb, hcompl_true t.thd hwV hc⟩
      · refine ⟨AxisNeverRule.twoNBot, AxisNeverRule.isPeakPit_twoNBot,
          fun _ ↦ Or.inr rfl, fun l hn hm hpre ↦ ?_⟩
        rw [satisfiesAxisRule_twoNBot_iff]
        refine hnot_bot t.snd t.fst t.thd (fun w hwV ⟨hb, ha, hc⟩ ↦ ?_) l hn hm hpre
        exact triple_bit_forbid (u := w) h2n3
          ⟨ha, hcompl_true t.snd hwV hb, hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with (((((h1n1 | h1n3) | h2n1) | h2n3) | h3n1) | h3n3)
      · refine ⟨AxisNeverRule.oneNOne, AxisNeverRule.isPeakPit_oneNOne,
          (fun h ↦ by cases h), fun l hn hm hpre ↦ ?_⟩
        rw [satisfiesAxisRule_oneNOne_iff]
        refine hnot_top t.fst t.snd t.thd (fun w hwV ⟨ha, hb, hc⟩ ↦ ?_) l hn hm hpre
        exact triple_bit_forbid (u := w) h1n1
          ⟨ha, hcompl_true t.snd hwV hb, hcompl_true t.thd hwV hc⟩
      · refine ⟨AxisNeverRule.oneNBot, AxisNeverRule.isPeakPit_oneNBot,
          (fun h ↦ by cases h), fun l hn hm hpre ↦ ?_⟩
        rw [satisfiesAxisRule_oneNBot_iff]
        refine hnot_bot t.fst t.snd t.thd (fun w hwV ⟨ha, hb, hc⟩ ↦ ?_) l hn hm hpre
        exact triple_bit_forbid (u := w) h1n3
          ⟨hcompl_true t.fst hwV ha, hb, hc⟩
      · refine ⟨AxisNeverRule.twoNOne, AxisNeverRule.isPeakPit_twoNOne,
          (fun h ↦ by cases h), fun l hn hm hpre ↦ ?_⟩
        rw [satisfiesAxisRule_twoNOne_iff]
        refine hnot_top t.snd t.fst t.thd (fun w hwV ⟨hb, ha, hc⟩ ↦ ?_) l hn hm hpre
        exact triple_bit_forbid (u := w) h2n1
          ⟨hcompl_true t.fst hwV ha, hb, hcompl_true t.thd hwV hc⟩
      · refine ⟨AxisNeverRule.twoNBot, AxisNeverRule.isPeakPit_twoNBot,
          (fun h ↦ by cases h), fun l hn hm hpre ↦ ?_⟩
        rw [satisfiesAxisRule_twoNBot_iff]
        refine hnot_bot t.snd t.fst t.thd (fun w hwV ⟨hb, ha, hc⟩ ↦ ?_) l hn hm hpre
        exact triple_bit_forbid (u := w) h2n3
          ⟨ha, hcompl_true t.snd hwV hb, hc⟩
      · refine ⟨AxisNeverRule.threeNOne, AxisNeverRule.isPeakPit_threeNOne,
          (fun h ↦ by cases h), fun l hn hm hpre ↦ ?_⟩
        rw [satisfiesAxisRule_threeNOne_iff]
        refine hnot_top t.thd t.fst t.snd (fun w hwV ⟨hc, ha, hb⟩ ↦ ?_) l hn hm hpre
        exact triple_bit_forbid (u := w) h3n1
          ⟨hcompl_true t.fst hwV ha, hcompl_true t.snd hwV hb, hc⟩
      · refine ⟨AxisNeverRule.threeNBot, AxisNeverRule.isPeakPit_threeNBot,
          (fun h ↦ by cases h), fun l hn hm hpre ↦ ?_⟩
        rw [satisfiesAxisRule_threeNBot_iff]
        refine hnot_bot t.thd t.fst t.snd (fun w hwV ⟨hc, ha, hb⟩ ↦ ?_) l hn hm hpre
        exact triple_bit_forbid (u := w) h3n3
          ⟨ha, hb, hcompl_true t.thd hwV hc⟩
  choose N hpp hmw hsat using hrule_for
  exact ⟨N, hpp, fun h t ↦ hmw t h,
    fun l hn hm hpre ↦ mem_domainOfAssignment_iff.2 fun t ↦ hsat t l hn hm hpre⟩

private theorem pathCount_le_domain_of_isValidCore {cert : PeakPitDAGCert} {mw : Bool}
    (hvalid : cert.isValidCore mw = true) :
    ∃ D : Set (Ranking (Fin cert.n)),
      IsPeakPitDomain D ∧
      (mw = true → HasMaxWidth D) ∧
      cert.pathCount ≤ D.ncard := by
  classical
  have hvalid' := hvalid
  unfold PeakPitDAGCert.isValidCore at hvalid'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid'
  have hVpos : 0 < cert.V := hvalid'.1.1.1.1
  have hEndsAll := allLt_eq_true hvalid'.1.1.2
  have hstart_false : ∀ y : Fin cert.n, cert.inPrefix 0 y.val = false := fun y ↦ by
    have hy := hEndsAll y.val y.isLt
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
    exact hy.1
  obtain ⟨N, hpp, hmw_rules, hsat⟩ := exists_certified_assignment hvalid
  have ⟨hcard_le, hprops⟩ := pathLabelSetAux_sound hvalid cert.V 0 hVpos (by omega)
  let L := pathLabelSetAux cert cert.V 0
  let φ : {l // l ∈ L} → Ranking (Fin cert.n) := fun ⟨l, hl⟩ ↦
    let hp := hprops l hl
    rankingOfList l (fun y ↦ (hp.2.1 y).2 (hstart_false y))
  have hφ_inj : Function.Injective φ := by
    intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
    exact Subtype.ext (rankingOfList_injective (hprops l₁ hl₁).1 _ (hprops l₂ hl₂).1 _ heq)
  have hφ_mem : Set.range φ ⊆ domainOfAssignment N := by
    rintro _ ⟨⟨l, hl⟩, rfl⟩
    have hp := hprops l hl
    refine hsat l hp.1 (fun y ↦ (hp.2.1 y).2 (hstart_false y)) (fun k hk ↦ ?_)
    obtain ⟨w, hwV, hw⟩ := hp.2.2 k hk
    refine ⟨w, hwV, fun y ↦ ?_⟩
    simpa [hstart_false y] using hw y
  have : Finite (Ranking (Fin cert.n)) := finite_ranking
  have hcard_dom : cert.pathCount ≤ (domainOfAssignment N).ncard := by
    calc cert.pathCount
        ≤ L.card := hcard_le
      _ = Nat.card {l // l ∈ L} := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = (Set.range φ).ncard := (Set.ncard_range_of_injective hφ_inj).symm
      _ ≤ (domainOfAssignment N).ncard := Set.ncard_le_ncard hφ_mem (Set.toFinite _)
  refine ⟨domainOfAssignment N, isPeakPitDomain_iff.2 ⟨N, hpp, rfl⟩, ?_, hcard_dom⟩
  intro hmw
  rw [hasMaxWidth_iff]
  refine ⟨standardRanking (Fin cert.n), ?_, ?_⟩
  · rw [mem_domainOfAssignment_iff]
    intro t
    rcases hmw_rules hmw t with h | h
    · rw [h, satisfiesAxisRule_twoNOne_iff, hasTriplePos_top_iff]
      rintro ⟨hba, _⟩
      exact lt_asymm t.fst_lt_snd (standardRanking_prefers.1 hba)
    · rw [h, satisfiesAxisRule_twoNBot_iff, hasTriplePos_bot_iff]
      rintro ⟨_, hcb⟩
      exact lt_asymm t.snd_lt_thd (standardRanking_prefers.1 hcb)
  · rw [mem_domainOfAssignment_iff]
    intro t
    rcases hmw_rules hmw t with h | h
    · rw [h, satisfiesAxisRule_twoNOne_iff, hasTriplePos_top_iff]
      rintro ⟨_, hbc⟩
      exact lt_asymm t.snd_lt_thd (standardRanking_prefers.1
        ((standardRanking (Fin cert.n)).reverse_prefers.1 hbc))
    · rw [h, satisfiesAxisRule_twoNBot_iff, hasTriplePos_bot_iff]
      rintro ⟨hab, _⟩
      exact lt_asymm t.fst_lt_snd (standardRanking_prefers.1
        ((standardRanking (Fin cert.n)).reverse_prefers.1 hab))

/-- **Soundness for `h(n)`**: Any kernel-validated peak-pit prefix-DAG certificate yields a lower
bound `cert.pathCount ≤ maxPeakPitCDSize cert.n`. -/
theorem PeakPitDAGCert.pathCount_le_maxPeakPitCDSize {cert : PeakPitDAGCert}
    (hvalid : cert.isValid = true) :
    cert.pathCount ≤ maxPeakPitCDSize cert.n := by
  obtain ⟨D, hpp, -, hcard⟩ := pathCount_le_domain_of_isValidCore hvalid
  exact hcard.trans (ncard_le_maxPeakPitCDSize hpp)

/-- **Soundness for `f(n)`**: Any kernel-validated peak-pit prefix-DAG certificate yields a lower
bound `cert.pathCount ≤ maxCDSize cert.n`. -/
theorem PeakPitDAGCert.pathCount_le_maxCDSize {cert : PeakPitDAGCert}
    (hvalid : cert.isValid = true) :
    cert.pathCount ≤ maxCDSize cert.n :=
  (cert.pathCount_le_maxPeakPitCDSize hvalid).trans (maxPeakPitCDSize_le_maxCDSize cert.n)

/-- **Soundness for `g(n)`**: Any kernel-validated `{2N1, 2N3}` prefix-DAG certificate yields a
lower bound `cert.pathCount ≤ maxPeakPitMaxWidthCDSize cert.n`. -/
theorem PeakPitDAGCert.pathCount_le_maxPeakPitMaxWidthCDSize {cert : PeakPitDAGCert}
    (hvalid : cert.isMaxWidthValid = true) :
    cert.pathCount ≤ maxPeakPitMaxWidthCDSize cert.n := by
  obtain ⟨D, hpp, hmw, hcard⟩ := pathCount_le_domain_of_isValidCore hvalid
  exact hcard.trans (ncard_le_maxPeakPitMaxWidthCDSize hpp (hmw rfl))

end Soundness

end Papers.arxiv_2601_07336
