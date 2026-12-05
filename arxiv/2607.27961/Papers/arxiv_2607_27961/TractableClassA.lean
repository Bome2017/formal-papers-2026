module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Guan, Shuai Shao, Ke Shi, "An LP
   Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism",
   arXiv:2607.27961, https://arxiv.org/abs/2607.27961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27961.ClassABasis
public import Papers.arxiv_2607_27961.ClassPComponent
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Evaluation of `#EO(𝒜)` Grids (Theorem 2.12 for `𝒜`)

This module implements and verifies an exact polynomial-time algorithm `evalClassA` computing
`#EO_Ω` on any discrete `#EO` signature grid `G : EncodedEOGrid` whose vertex signatures lie in
the affine tractable class `𝒜` (Theorem 2.12 of Guan–Shao–Shi, `arXiv:2607.27961`).

At each vertex `v`, `evalClassA` shifts the vertex support by its head point `α₀`, extracts an `𝔽₂`
RREF basis via `rrefBasis`, emits the non-pivot defining parity equations over the global edge
variables `σ : Fin m → Bool`, reads the linear and pairwise mod-4 phase coefficients directly from
the vertex truth table via `gaussRatToZ4` and `isNegOneGaussRat`, sums all per-vertex quadratic
forms into a global `QuadForm` of width `m`, and invokes the exact polynomial-time quadratic Gauss
sum evaluator `qgsEval`.

## Main definitions

- `Papers.arxiv_2607_27961.vertexAffineRows`: global `XORSAT.Dense.System` parity equations from
  a vertex's `𝔽₂` RREF basis.
- `Papers.arxiv_2607_27961.vertexLinQuads`, `vertexCrossQuads`, `quadSum`: global mod-4 quadratic
  form assembled from vertex phase ratios.
- `Papers.arxiv_2607_27961.evalClassA`: exact polynomial-time evaluator for `#EO(𝒜)` grids.

## Main results

- `Papers.arxiv_2607_27961.grToComplex_evalClassA`: exactness `grToComplex (evalClassA G) =
  Ω.ceoEval` whenever `G.Represents Ω` and every `Ω.sig v` satisfies `IsClassA (Ω.sig v)`.
- `Papers.arxiv_2607_27961.computableInPolyTime_evalClassA`: plain multi-tape Turing machine
  polynomial-time computability of `evalClassA`.
-/

public section

namespace Papers.arxiv_2607_27961

open Finset Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.Complexity.XORSAT.Dense

/-! ### Part 1: Edge-variable affine rows, mod-4 quadratic forms, and `evalClassA` -/

/-- XOR fold of a list of Booleans. -/
def boolXorList (l : List Bool) : Bool :=
  l.foldl Bool.xor false

/-- Unit bit vector of length `m` with `true` at coordinate `e`. -/
def unitVec (m e : ℕ) : List Bool :=
  (List.range m).map fun j ↦ decide (j = e)

/-- Mod-4 quadratic form representing `a * boolToZMod4 (r ^^ σ e)` on `m` Boolean variables. -/
def edgeLiteralQuadForm (m : ℕ) (a : ZMod4Bit) (r : Bool) (e : ℕ) : QuadForm :=
  affineQuadForm a r (unitVec m e)

/-- Mod-4 quadratic form representing `2 * boolToZMod4 ((r₁ ^^ σ e₁) && (r₂ ^^ σ e₂))`. -/
def edgeCrossQuadForm (m : ℕ) (r₁ : Bool) (e₁ : ℕ) (r₂ : Bool) (e₂ : ℕ) : QuadForm :=
  quadAdd (crossQuadForm r₁ (unitVec m e₁) (unitVec m e₂))
    (affineQuadForm (z4TwoOfBool r₂) r₁ (unitVec m e₁))

/-- Sum of a list of `QuadForm`s of width `m`. -/
def quadSum (m : ℕ) (qs : List QuadForm) : QuadForm :=
  qs.foldl quadAdd (zeroQuadForm m)

/-- Lookup the Gaussian-rational weight of a bit vector `β` in an encoded support `S`. -/
def lookupSupportWeight (S : EncodedSupport) (β : List Bool) : GaussRat :=
  ((S.find? fun p ↦ p.1 == β).getD ([], (0, 0))).2

/-- RREF pivot basis of the shifted support `{α ⊕ α₀ | α ∈ S_v}` at vertex `v`. -/
def vertexPivotBasis (G : EncodedEOGrid) (v : ℕ) : List (ℕ × List Bool) :=
  let r := 2 * G.1.2.getD v 0
  let S := G.2.2.getD v []
  let α₀ := (S.headD ([], (0, 0))).1
  rrefBasis r (S.map fun p ↦ xorBits p.1 α₀)

/-- Single `XORSAT.Dense.Row` encoding `⊕_{i ∈ ports} (x_v(i) ⊕ α₀(i)) = 0` on edge variables. -/
def portParityRow (G : EncodedEOGrid) (v : ℕ) (α₀ : List Bool) (ports : List ℕ) :
    XORSAT.Dense.Row :=
  let m := G.2.1.length
  let coeffs := (List.range m).map fun e ↦
    boolXorList (ports.map fun i ↦ decide ((portEdge G v i).1 = e))
  let rhs := boolXorList (ports.map fun i ↦ α₀.getD i false ^^ (portEdge G v i).2)
  ⟨coeffs, rhs⟩

/-- All defining parity equations over global edge variables for vertex `v`. -/
def vertexAffineRows (G : EncodedEOGrid) (v : ℕ) : XORSAT.Dense.System :=
  let r := 2 * G.1.2.getD v 0
  let S := G.2.2.getD v []
  let α₀ := (S.headD ([], (0, 0))).1
  let pivots := vertexPivotBasis G v
  let nonPivots := (List.range r).filter fun q ↦ pivots.all fun pb ↦ !decide (pb.1 = q)
  nonPivots.map fun q ↦
    portParityRow G v α₀ (q :: (pivots.filter fun pb ↦ pb.2.getD q false).map Prod.fst)

/-- Linear mod-4 quadratic terms extracted from the pivot basis at vertex `v`. -/
def vertexLinQuads (G : EncodedEOGrid) (v : ℕ) : List QuadForm :=
  let m := G.2.1.length
  let S := G.2.2.getD v []
  let head := S.headD ([], (0, 0))
  let α₀ := head.1
  let w₀ := head.2
  let pivots := vertexPivotBasis G v
  pivots.map fun pb ↦
    let ef := portEdge G v pb.1
    let a := gaussRatToZ4 (grDiv (lookupSupportWeight S (xorBits α₀ pb.2)) w₀)
    edgeLiteralQuadForm m a (α₀.getD pb.1 false ^^ ef.2) ef.1

/-- Cross mod-4 quadratic terms extracted from ordered pivot pairs `t < s` at vertex `v`. -/
def vertexCrossQuads (G : EncodedEOGrid) (v : ℕ) : List QuadForm :=
  let m := G.2.1.length
  let S := G.2.2.getD v []
  let head := S.headD ([], (0, 0))
  let α₀ := head.1
  let w₀ := head.2
  let pivots := vertexPivotBasis G v
  let k := pivots.length
  (List.range k).flatMap fun t ↦
    let pbt := pivots.getD t (0, [])
    let eft := portEdge G v pbt.1
    let wt := lookupSupportWeight S (xorBits α₀ pbt.2)
    ((List.range k).filter fun s ↦ decide (t < s)).map fun s ↦
      let pbs := pivots.getD s (0, [])
      let efs := portEdge G v pbs.1
      let ws := lookupSupportWeight S (xorBits α₀ pbs.2)
      let wts := lookupSupportWeight S (xorBits (xorBits α₀ pbt.2) pbs.2)
      if isNegOneGaussRat (grDiv (grMul wts w₀) (grMul wt ws)) then
        edgeCrossQuadForm m (α₀.getD pbt.1 false ^^ eft.2) eft.1
          (α₀.getD pbs.1 false ^^ efs.2) efs.1
      else
        zeroQuadForm m

/-- Exact polynomial-time evaluator for `#EO(𝒜)` signature grids. -/
def evalClassA (G : EncodedEOGrid) : GaussRat :=
  if (List.range G.1.1).all fun v ↦ !(G.2.2.getD v []).isEmpty then
    let m := G.2.1.length
    let base :=
      grProd ((List.range G.1.1).map fun v ↦ ((G.2.2.getD v []).headD ([], (0, 0))).2)
    let rows := (List.range G.1.1).flatMap (vertexAffineRows G)
    let linQs := (List.range G.1.1).flatMap (vertexLinQuads G)
    let crossQs := (List.range G.1.1).flatMap (vertexCrossQuads G)
    let q := quadSum m (linQs ++ crossQs)
    grMul base (grOfInt (qgsEval m rows q))
  else
    (0, 0)

/-! ### Part 2: Algebraic lemmas for `boolXorList`, `unitVec`, `portParityRow`, and `quadSum` -/

section ClassAAlgebra

private lemma boolXorList_nil : boolXorList [] = false := rfl

private lemma boolXorList_cons (b : Bool) (l : List Bool) :
    boolXorList (b :: l) = (b ^^ boolXorList l) := by
  have hgen : ∀ (init : Bool) (xs : List Bool),
      xs.foldl Bool.xor init = (init ^^ xs.foldl Bool.xor false) := fun init xs ↦ by
    induction xs generalizing init with
    | nil => cases init <;> rfl
    | cons a as ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (init ^^ a), ih a]
      cases init <;> cases a <;> cases as.foldl Bool.xor false <;> rfl
  simp only [boolXorList, List.foldl_cons, Bool.false_xor]
  exact hgen b l

private lemma unitVec_length (m e : ℕ) : (unitVec m e).length = m := by
  simp [unitVec]

private lemma dot_eq_boolXorList_zipWith (a b : List Bool) (h : a.length = b.length) :
    XORSAT.Dense.dot a b = boolXorList (a.zipWith Bool.and b) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [XORSAT.Dense.dot, List.zipWith_cons_cons, boolXorList_cons, ih ys h]
      cases x <;> cases y <;> cases boolXorList (xs.zipWith Bool.and ys) <;> rfl

private lemma dot_unitVec_ofFn {m : ℕ} (e : Fin m) (σ : Fin m → Bool) :
    XORSAT.Dense.dot (unitVec m e.1) (List.ofFn σ) = σ e := by
  have hlen : (unitVec m e.1).length = (List.ofFn σ).length := by simp [unitVec]
  rw [dot_eq_boolXorList_zipWith _ _ hlen]
  have hfold : ∀ (k : ℕ) (hk : k ≤ m),
      boolXorList (((List.range k).map fun j ↦ decide (j = e.1)).zipWith Bool.and
        ((List.range k).map fun j ↦ if h : j < m then σ ⟨j, h⟩ else false)) =
        if e.1 < k then σ e else false := by
    intro k hk
    induction k with
    | zero => simp [boolXorList_nil]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        List.zipWith_append (by simp)]
      have hzip_sing : [decide (k = e.1)].zipWith Bool.and
          [if h : k < m then σ ⟨k, h⟩ else false] =
          [decide (k = e.1) && (if h : k < m then σ ⟨k, h⟩ else false)] := rfl
      rw [hzip_sing]
      have happ : ∀ (l : List Bool) (b : Bool), boolXorList (l ++ [b]) = (boolXorList l ^^ b) := by
        intro l b
        induction l with
        | nil => simp [boolXorList_nil, boolXorList_cons]
        | cons a as ihl =>
          simp only [List.cons_append, boolXorList_cons, ihl]
          cases a <;> cases boolXorList as <;> cases b <;> rfl
      rw [happ, ih (by omega)]
      by_cases hke : k = e.1
      · subst hke
        have hlt1 : ¬ e.1 < e.1 := Nat.lt_irrefl _
        have hlt2 : e.1 < e.1 + 1 := Nat.lt_succ_self _
        simp only [hlt1, hlt2, ↓reduceIte, decide_true, Bool.true_and, Bool.false_xor, e.2,
          ↓reduceDIte]
      · have hlt_iff : e.1 < k + 1 ↔ e.1 < k := by omega
        simp only [hke, decide_false, Bool.false_and, Bool.xor_false, hlt_iff]
  have hzip_eq : (unitVec m e.1).zipWith Bool.and (List.ofFn σ) =
      ((List.range m).map fun j ↦ decide (j = e.1)).zipWith Bool.and
        ((List.range m).map fun j ↦ if h : j < m then σ ⟨j, h⟩ else false) := by
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < m := by simpa using h1
    simp [hi]
  rw [hzip_eq, hfold m le_rfl, ite_eq_left e.2]

private lemma dot_xorBits_eq {a b x : List Bool} (ha : a.length = b.length) :
    XORSAT.Dense.dot (xorBits a b) x = (XORSAT.Dense.dot a x ^^ XORSAT.Dense.dot b x) := by
  induction a generalizing b x with
  | nil => cases b <;> simp_all [xorBits_nil_left, XORSAT.Dense.dot]
  | cons u us ih =>
    cases b with
    | nil => simp at ha
    | cons v vs =>
      cases x with
      | nil => simp [xorBits_cons_cons, XORSAT.Dense.dot]
      | cons c cs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha
        simp only [xorBits_cons_cons, XORSAT.Dense.dot, ih ha]
        cases u <;> cases v <;> cases c <;>
          cases XORSAT.Dense.dot us cs <;> cases XORSAT.Dense.dot vs cs <;> rfl

private lemma dot_replicate_false_eq (m : ℕ) (x : List Bool) :
    XORSAT.Dense.dot (List.replicate m false) x = false := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    cases x with
    | nil => rfl
    | cons b xs => simp only [List.replicate_succ, XORSAT.Dense.dot, ih]; rfl

private lemma dot_portParityRow {G : EncodedEOGrid} {v m : ℕ} {α₀ : List Bool}
    (hm : G.2.1.length = m) (ports : List ℕ)
    (hports : ∀ i ∈ ports, (portEdge G v i).1 < m) (σ : Fin m → Bool) :
    XORSAT.Dense.dot (portParityRow G v α₀ ports).coeffs (List.ofFn σ) =
      boolXorList (ports.map fun i ↦ (List.ofFn σ).getD (portEdge G v i).1 false) := by
  induction ports with
  | nil =>
    have hrep : (portParityRow G v α₀ []).coeffs = List.replicate m false := by
      apply List.ext_getElem (by simp [portParityRow, hm])
      intro i h1 h2
      simp [portParityRow, boolXorList_nil]
    rw [hrep, dot_replicate_false_eq]; rfl
  | cons i rest ih =>
    have hi_lt : (portEdge G v i).1 < m := hports i List.mem_cons_self
    have hrest_lt : ∀ j ∈ rest, (portEdge G v j).1 < m :=
      fun j hj ↦ hports j (List.mem_cons_of_mem _ hj)
    have hcoeff : (portParityRow G v α₀ (i :: rest)).coeffs =
        xorBits (unitVec m (portEdge G v i).1) (portParityRow G v α₀ rest).coeffs := by
      apply List.ext_getElem
      · simp [portParityRow, xorBits_length, unitVec, hm]
      · intro e h1 h2
        have he : e < m := by simpa [portParityRow, hm] using h1
        simp only [portParityRow, xorBits_getElem, unitVec, List.getElem_map, List.getElem_range,
          List.map_cons, boolXorList_cons]
        by_cases heq : e = (portEdge G v i).1
        · subst heq; simp
        · simp [heq, Ne.symm heq]
    rw [hcoeff, dot_xorBits_eq (by simp [unitVec, portParityRow, hm]),
      dot_unitVec_ofFn ⟨(portEdge G v i).1, hi_lt⟩ σ, ih hrest_lt]
    simp only [List.map_cons, boolXorList_cons]
    rw [list_getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_ofFn]

private lemma edgeLiteralQuadForm_width (m : ℕ) (a : ZMod4Bit) (r : Bool) (e : ℕ) :
    QuadFormWidth m (edgeLiteralQuadForm m a r e) := by
  simpa [edgeLiteralQuadForm, unitVec_length] using affineQuadForm_width a r (unitVec m e)

private lemma evalQuad_edgeLiteralQuadForm {m : ℕ} (a : ZMod4Bit) (r : Bool) (e : Fin m)
    (σ : Fin m → Bool) :
    evalQuad (edgeLiteralQuadForm m a r e.1) (List.ofFn σ) =
      z4ToZMod4 a * boolToZMod4 (r ^^ σ e) := by
  unfold edgeLiteralQuadForm
  rw [evalQuad_affineQuadForm a r (unitVec m e.1) (List.ofFn σ) (by simp [unitVec_length]),
    dot_unitVec_ofFn e σ]

private lemma edgeCrossQuadForm_width (m : ℕ) (r₁ : Bool) (e₁ : ℕ) (r₂ : Bool) (e₂ : ℕ) :
    QuadFormWidth m (edgeCrossQuadForm m r₁ e₁ r₂ e₂) := by
  unfold edgeCrossQuadForm
  refine quadAdd_width ?_ ?_
  · simpa [unitVec_length] using
      crossQuadForm_width r₁ (v := unitVec m e₁) (w := unitVec m e₂) (by simp [unitVec_length])
  · simpa [unitVec_length] using affineQuadForm_width (z4TwoOfBool r₂) r₁ (unitVec m e₁)

private lemma evalQuad_edgeCrossQuadForm {m : ℕ} (r₁ : Bool) (e₁ : Fin m) (r₂ : Bool) (e₂ : Fin m)
    (σ : Fin m → Bool) :
    evalQuad (edgeCrossQuadForm m r₁ e₁.1 r₂ e₂.1) (List.ofFn σ) =
      2 * boolToZMod4 ((r₁ ^^ σ e₁) && (r₂ ^^ σ e₂)) := by
  unfold edgeCrossQuadForm
  have h1 : QuadFormWidth m (crossQuadForm r₁ (unitVec m e₁.1) (unitVec m e₂.1)) := by
    simpa [unitVec_length] using
      crossQuadForm_width r₁ (v := unitVec m e₁.1) (w := unitVec m e₂.1) (by simp [unitVec_length])
  have h2 : QuadFormWidth m (affineQuadForm (z4TwoOfBool r₂) r₁ (unitVec m e₁.1)) := by
    simpa [unitVec_length] using affineQuadForm_width (z4TwoOfBool r₂) r₁ (unitVec m e₁.1)
  rw [evalQuad_quadAdd h1 h2 (by simp),
    evalQuad_crossQuadForm r₁ (by simp [unitVec_length]) (by simp [unitVec_length]),
    evalQuad_affineQuadForm (z4TwoOfBool r₂) r₁ (unitVec m e₁.1) (List.ofFn σ)
      (by simp [unitVec_length]),
    dot_unitVec_ofFn e₁ σ, dot_unitVec_ofFn e₂ σ, z4TwoOfBool_spec]
  cases r₁ <;> cases r₂ <;> cases σ e₁ <;> cases σ e₂ <;> decide

private lemma quadSum_width_and_eval {m : ℕ} (qs : List QuadForm)
    (hw : ∀ q ∈ qs, QuadFormWidth m q) :
    QuadFormWidth m (quadSum m qs) ∧
      ∀ x : List Bool, x.length = m →
        evalQuad (quadSum m qs) x = (qs.map fun q ↦ evalQuad q x).sum := by
  have hgen : ∀ (acc : QuadForm) (l : List QuadForm),
      QuadFormWidth m acc → (∀ q ∈ l, QuadFormWidth m q) →
      QuadFormWidth m (l.foldl quadAdd acc) ∧
        ∀ x : List Bool, x.length = m →
          evalQuad (l.foldl quadAdd acc) x = evalQuad acc x + (l.map fun q ↦ evalQuad q x).sum := by
    intro acc l
    induction l generalizing acc with
    | nil => intro ha _; exact ⟨ha, fun _ _ ↦ by simp⟩
    | cons q rest ih =>
      intro ha hl
      have hq : QuadFormWidth m q := hl q List.mem_cons_self
      have hrest : ∀ u ∈ rest, QuadFormWidth m u := fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)
      obtain ⟨hw', heval'⟩ := ih (quadAdd acc q) (quadAdd_width ha hq) hrest
      refine ⟨hw', fun x hx ↦ ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, heval' x hx,
        evalQuad_quadAdd ha hq hx, add_assoc]
  obtain ⟨hw', heval'⟩ := hgen (zeroQuadForm m) qs (zeroQuadForm_width m) hw
  exact ⟨hw', fun x hx ↦ by rw [quadSum, heval' x hx, evalQuad_zeroQuadForm m x hx, zero_add]⟩

private lemma lookupSupportWeight_eq {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω) (v : Fin n)
    {α : Fin (2 * Ω.halfArity v) → ZMod 2} (hα : α ∈ Function.support (Ω.sig v)) :
    grToComplex (lookupSupportWeight (G.2.2.getD v.1 []) (bitsOfFin α)) = Ω.sig v α ∧
      lookupSupportWeight (G.2.2.getD v.1 []) (bitsOfFin α) ≠ (0, 0) := by
  obtain ⟨w, hw⟩ := ((hG.support_spec v α).1).mp hα
  have hfind : ((G.2.2.getD v.1 []).find? fun p ↦ p.1 == bitsOfFin α) =
      some (bitsOfFin α, w) := by
    cases hf : (G.2.2.getD v.1 []).find? fun p ↦ p.1 == bitsOfFin α with
    | none =>
      have hnone := List.find?_eq_none.mp hf (bitsOfFin α, w) hw
      simp at hnone
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_b : (p.1 == bitsOfFin α) = true :=
        List.find?_some (p := fun q : List Bool × GaussRat ↦ q.1 == bitsOfFin α) hf
      have hp_eq : p.1 = bitsOfFin α := beq_iff_eq.mp hp_b
      have hnodup := hG.support_nodup v
      have huniq : ∀ (l : EncodedSupport), (l.map Prod.fst).Nodup →
          ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
        intro l hnd a ha b hb hab
        induction l with
        | nil => cases ha
        | cons x xs ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp ha with rfl | ha' <;>
            rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact absurd (hab ▸ List.mem_map.mpr ⟨b, hb', rfl⟩) hnd.1
          · exact absurd (hab.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩) hnd.1
          · exact ih hnd.2 ha' hb'
      rw [huniq _ hnodup p hp_mem (bitsOfFin α, w) hw hp_eq]
  unfold lookupSupportWeight
  rw [hfind, Option.getD_some]
  exact ⟨((hG.support_spec v α).2 w hw).symm, (hG.support_wf v (bitsOfFin α, w) hw).2⟩

end ClassAAlgebra

/-! ### Part 3: Exactness of `evalClassA` (Theorem 2.12 for `𝒜`) -/

section EvalClassACorrectness

private lemma boolXorList_map_xor (l : List ℕ) (f g : ℕ → Bool) :
    boolXorList (l.map fun i ↦ f i ^^ g i) =
      (boolXorList (l.map f) ^^ boolXorList (l.map g)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, boolXorList_cons, ih]
    cases f a <;> cases g a <;> cases boolXorList (as.map f) <;>
      cases boolXorList (as.map g) <;> rfl

private lemma boolXorList_zmod2_sum (l : List ℕ) (f : ℕ → ZMod 2) :
    decide ((l.map f).sum = 1) = boolXorList (l.map fun i ↦ decide (f i = 1)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, boolXorList_cons, ← ih]
    rcases zmod2_eq_zero_or_one (f a) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (as.map f).sum with h2 | h2 <;>
      simp [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide]

/-- **Theorem 2.12 (exactness for `𝒜`)**: whenever `G` represents `Ω` and every vertex signature
`Ω.sig v` belongs to `𝒜`, `evalClassA G` evaluates `Ω.ceoEval` exactly. -/
theorem grToComplex_evalClassA {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω)
    (hA : ∀ v : Fin n, IsClassA (Ω.sig v)) :
    grToComplex (evalClassA G) = Ω.ceoEval := by
  unfold evalClassA
  by_cases hne_all : ((List.range G.1.1).all fun v ↦ !(G.2.2.getD v []).isEmpty) = true
  · rw [ite_eq_left hne_all]
    dsimp only
    rw [grToComplex_grMul, grToComplex_grProd, grToComplex_grOfInt]
    have hS_ne : ∀ v : Fin n, G.2.2.getD v.1 [] ≠ [] := fun v ↦ by
      have h := List.all_eq_true.mp hne_all v.1 (by rw [List.mem_range, hG.numVertices]; exact v.2)
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      exact h
    let headOf (v : Fin n) := (G.2.2.getD v.1 []).headD ([], (0, 0))
    have hhead_mem : ∀ v : Fin n, headOf v ∈ G.2.2.getD v.1 [] := fun v ↦ by
      cases h : G.2.2.getD v.1 [] with
      | nil => exact absurd h (hS_ne v)
      | cons p ps => dsimp only [headOf]; rw [h]; simp
    let α0 (v : Fin n) : Fin (2 * Ω.halfArity v) → ZMod 2 :=
      finOfBits (2 * Ω.halfArity v) (headOf v).1
    have hbits_α0 : ∀ v : Fin n, bitsOfFin (α0 v) = (headOf v).1 := fun v ↦
      bitsOfFin_finOfBits (hG.support_wf v (headOf v) (hhead_mem v)).1
    have hα0_supp : ∀ v : Fin n, α0 v ∈ Function.support (Ω.sig v) := fun v ↦
      ((hG.support_spec v (α0 v)).1).mpr ⟨(headOf v).2, by rw [hbits_α0 v]; exact hhead_mem v⟩
    have hα0_val : ∀ v : Fin n, Ω.sig v (α0 v) = grToComplex (headOf v).2 := fun v ↦
      (hG.support_spec v (α0 v)).2 (headOf v).2 (by rw [hbits_α0 v]; exact hhead_mem v)
    -- Construct the shifted subspace `W v ≤ (Fin (2 * Ω.halfArity v) → ZMod 2)` at each vertex.
    let W (v : Fin n) : Submodule (ZMod 2) (Fin (2 * Ω.halfArity v) → ZMod 2) :=
      { carrier := {w | α0 v + w ∈ Function.support (Ω.sig v)}
        zero_mem' := by simpa using hα0_supp v
        add_mem' := fun {u w} hu hw ↦ by
          have hxor := isAffineSet_iff_xor3_closed.mp (isAffineSet_support_of_isClassA (hA v))
            (α0 v + u) hu (α0 v) (hα0_supp v) (α0 v + w) hw
          have heq : (α0 v + u) + α0 v + (α0 v + w) = α0 v + (u + w) := by
            funext i; simp only [Pi.add_apply]
            calc α0 v i + u i + α0 v i + (α0 v i + w i)
                = α0 v i + (u i + w i) + (α0 v i + α0 v i) := by ring
              _ = α0 v i + (u i + w i) := by rw [zmod2_add_self, add_zero]
          change α0 v + (u + w) ∈ Function.support (Ω.sig v)
          rwa [← heq]
        smul_mem' := fun c w hw ↦ by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simpa using hα0_supp v
          · simpa using hw }
    have hW : ∀ (v : Fin n) (w : Fin (2 * Ω.halfArity v) → ZMod 2),
        w ∈ W v ↔ α0 v + w ∈ Function.support (Ω.sig v) := fun _ _ ↦ Iff.rfl
    -- Verify `rrefBasis_spec` applies to `vertexPivotBasis G v.1` for every vertex `v`.
    have hV_spec : ∀ v : Fin n,
        let V := (G.2.2.getD v.1 []).map fun p ↦ xorBits p.1 (headOf v).1
        (∀ row ∈ V, row.length = 2 * Ω.halfArity v) ∧
        (∀ w : Fin (2 * Ω.halfArity v) → ZMod 2, w ∈ W v ↔ bitsOfFin w ∈ V) := by
      intro v V
      have hlen0 : (headOf v).1.length = 2 * Ω.halfArity v :=
        (hG.support_wf v (headOf v) (hhead_mem v)).1
      refine ⟨fun row hrow ↦ ?_, fun w ↦ ?_⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hrow
        rw [xorBits_length, (hG.support_wf v p hp).1, hlen0, min_self]
      · rw [hW v, (hG.support_spec v (α0 v + w)).1]
        constructor
        · rintro ⟨w', hw'⟩
          refine List.mem_map.mpr ⟨(bitsOfFin (α0 v + w), w'), hw', ?_⟩
          rw [← hbits_α0 v, bitsOfFin_add]
          apply List.ext_getElem
          · simp [xorBits_length, bitsOfFin_length]
          · intro i h1 h2
            have hi : i < 2 * Ω.halfArity v := by simpa [xorBits_length, bitsOfFin_length] using h1
            simp only [xorBits_getElem, bitsOfFin_getElem]
            cases decide (α0 v ⟨i, hi⟩ = 1) <;> cases decide (w ⟨i, hi⟩ = 1) <;> rfl
        · intro hmem
          obtain ⟨p, hp, hpxor⟩ := List.mem_map.mp hmem
          have hplen : p.1.length = 2 * Ω.halfArity v := (hG.support_wf v p hp).1
          have hp_eq : p.1 = bitsOfFin (α0 v + w) := by
            apply List.ext_getElem (by simp [hplen, bitsOfFin_length])
            intro i h1 h2
            have hi : i < 2 * Ω.halfArity v := by omega
            have hi_xor : (xorBits p.1 (headOf v).1)[i]'(by
                rw [xorBits_length, hplen, hlen0, min_self]; exact hi) =
                (bitsOfFin w)[i]'(by rw [bitsOfFin_length]; exact hi) := by
              simp only [hpxor]
            simp only [xorBits_getElem, bitsOfFin_getElem, Pi.add_apply] at hi_xor ⊢
            have h0i : (headOf v).1[i]'(by omega) = decide (α0 v ⟨i, hi⟩ = 1) := by
              have hget := list_getD_eq_getElem (headOf v).1 false
                (by omega : i < (headOf v).1.length)
              rw [← hget, ← hbits_α0 v, bitsOfFin_getD (α0 v) ⟨i, hi⟩]
            rw [h0i] at hi_xor
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rcases zmod2_eq_zero_or_one (α0 v ⟨i, hi⟩) with ha | ha <;>
              rcases zmod2_eq_zero_or_one (w ⟨i, hi⟩) with hw' | hw' <;>
              cases hpi : p.1[i]
            all_goals simp only [ha, hw', hpi, h11, zero_add, add_zero] at hi_xor ⊢
            all_goals first | decide | exact absurd hi_xor (by decide)
          exact ⟨p.2, by rw [← hp_eq]; exact hp⟩
    have hpiv_spec : ∀ v : Fin n,
        let pivots := vertexPivotBasis G v.1
        (∀ pb ∈ pivots, pb.1 < 2 * Ω.halfArity v ∧ pb.2.length = 2 * Ω.halfArity v ∧
          finOfBits (2 * Ω.halfArity v) pb.2 ∈ W v) ∧
        (pivots.map Prod.fst).Nodup ∧
        (∀ pb₁ ∈ pivots, ∀ pb₂ ∈ pivots, pb₁.2.getD pb₂.1 false = decide (pb₁.1 = pb₂.1)) ∧
        (∀ w ∈ W v, w = pivotLinComb (2 * Ω.halfArity v) pivots w) ∧
        (∀ x : Fin (2 * Ω.halfArity v) → ZMod 2, x ∈ W v ↔
          ∀ q : Fin (2 * Ω.halfArity v), (pivots.all fun pb ↦ !decide (pb.1 = q.1)) = true →
            x q = pivotLinComb (2 * Ω.halfArity v) pivots x q) := fun v ↦ by
      have hspec := rrefBasis_spec (hV_spec v).1 (hV_spec v).2
      simpa only [vertexPivotBasis, hG.halfArity_eq v, headOf] using hspec
    -- Widths of `rows` and `linQs ++ crossQs`.
    set rows := (List.range G.1.1).flatMap (vertexAffineRows G)
    set linQs := (List.range G.1.1).flatMap (vertexLinQuads G)
    set crossQs := (List.range G.1.1).flatMap (vertexCrossQuads G)
    have hrows_w : XORSAT.Dense.Width m rows := by
      intro row hrow
      simp only [rows, List.mem_flatMap, List.mem_range, vertexAffineRows, List.mem_map] at hrow
      obtain ⟨v, -, q, -, rfl⟩ := hrow
      simp [portParityRow, hG.edgePorts_length]
    have hqs_w : ∀ q ∈ linQs ++ crossQs, QuadFormWidth m q := by
      intro q hq
      rw [List.mem_append] at hq
      rcases hq with hq | hq
      · simp only [linQs, List.mem_flatMap, List.mem_range, vertexLinQuads, List.mem_map] at hq
        obtain ⟨v, -, pb, -, rfl⟩ := hq
        rw [hG.edgePorts_length]; exact edgeLiteralQuadForm_width m _ _ _
      · simp only [crossQs, List.mem_flatMap, List.mem_range, vertexCrossQuads, List.mem_map] at hq
        obtain ⟨v, -, t, -, s, -, rfl⟩ := hq
        rw [hG.edgePorts_length]
        split_ifs
        · exact edgeCrossQuadForm_width m _ _ _ _
        · exact zeroQuadForm_width m
    obtain ⟨hq_w, hq_eval⟩ := quadSum_width_and_eval (linQs ++ crossQs) hqs_w
    -- Apply `giToComplex_qgsEval` and rewrite `Ω.ceoEval` as a sum over `σ : Fin m → Bool`.
    change _ * giToComplex (qgsEval G.2.1.length rows (quadSum G.2.1.length (linQs ++ crossQs))) = _
    rw [hG.edgePorts_length, giToComplex_qgsEval hrows_w hq_w, Ω.ceoEval_eq_sum_all]
    let eBool : (Fin m → Bool) ≃ (Fin m → ZMod 2) :=
      Equiv.piCongrRight fun _ ↦
        { toFun := fun b ↦ if b then 1 else 0
          invFun := fun z ↦ decide (z = 1)
          left_inv := fun b ↦ by cases b <;> decide
          right_inv := fun z ↦ by rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide }
    rw [← Fintype.sum_equiv eBool _ _ (fun _ ↦ rfl), Finset.mul_sum]
    have hbase_eq :
        (((List.range G.1.1).map fun v ↦
            ((G.2.2.getD v []).headD ([], (0, 0))).2).map grToComplex).prod =
          ∏ v : Fin n, Ω.sig v (α0 v) := by
      rw [← List.prod_ofFn]
      congr 1
      refine List.ext_getElem (by simp [hG.numVertices]) fun k h1 h2 ↦ ?_
      have hk : k < n := by rw [List.length_map, List.length_map, List.length_range,
        hG.numVertices] at h1; exact h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact (hα0_val ⟨k, hk⟩).symm
    rw [hbase_eq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hrestr_bit : ∀ (v : Fin n) (i : Fin (2 * Ω.halfArity v)),
        decide (Ω.restrictAt (eBool σ) v i = 1) =
          ((List.ofFn σ).getD (portEdge G v.1 i.1).1 false ^^ (portEdge G v.1 i.1).2) := by
      intro v i
      rw [portEdge_spec hG v i]
      set eb := Ω.halfEdgeEquiv.symm ⟨v, i⟩
      have hhe : Ω.halfEdgeEquiv eb = ⟨v, i⟩ := Ω.halfEdgeEquiv.apply_symm_apply ⟨v, i⟩
      rw [list_getD_eq_getElem _ _ (by simp [eb.1.2]), List.getElem_ofFn]
      have hval : Ω.restrictAt (eBool σ) v i =
          Ω.restrictAt (eBool σ) (Ω.halfEdgeEquiv eb).1 (Ω.halfEdgeEquiv eb).2 := by
        generalize hx : Ω.halfEdgeEquiv eb = x at hhe ⊢
        cases hhe; rfl
      rw [hval]
      rcases eb with ⟨e, b⟩
      have hb : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases hb b with rfl | rfl
      · rw [SignatureGrid.restrictAt_halfEdgeEquiv_zero]
        change decide ((if σ e then (1 : ZMod 2) else 0) = 1) = (σ e ^^ decide ((0 : Fin 2) = 1))
        cases σ e <;> decide
      · rw [SignatureGrid.restrictAt_halfEdgeEquiv_one]
        change decide ((if σ e then (1 : ZMod 2) else 0) + 1 = 1) =
          (σ e ^^ decide ((1 : Fin 2) = 1))
        cases σ e <;> decide
    have hshift_bit : ∀ (v : Fin n) (i : Fin (2 * Ω.halfArity v)),
        decide ((Ω.restrictAt (eBool σ) v + α0 v) i = 1) =
          (((headOf v).1.getD i.1 false ^^ (portEdge G v.1 i.1).2) ^^
            (List.ofFn σ).getD (portEdge G v.1 i.1).1 false) := fun v i ↦ by
      have h1 := hrestr_bit v i
      have h0 : (headOf v).1.getD i.1 false = decide (α0 v i = 1) := by
        rw [← hbits_α0 v, bitsOfFin_getD]
      rw [h0]
      simp only [Pi.add_apply]
      have h2 : decide (Ω.restrictAt (eBool σ) v i + α0 v i = 1) =
          (decide (Ω.restrictAt (eBool σ) v i = 1) ^^ decide (α0 v i = 1)) := by
        rcases zmod2_eq_zero_or_one (Ω.restrictAt (eBool σ) v i) with hx | hx <;>
          rcases zmod2_eq_zero_or_one (α0 v i) with ha | ha <;>
          simp [hx, ha, show (1 : ZMod 2) + 1 = 0 by decide]
      rw [h2, h1]
      cases (List.ofFn σ).getD (portEdge G v.1 i.1).1 false <;>
        cases (portEdge G v.1 i.1).2 <;> cases decide (α0 v i = 1) <;> rfl
    -- Equivalence between `holdsBool rows (List.ofFn σ)` and support membership at every vertex.
    have hholds_iff :
        holdsBool rows (List.ofFn σ) = true ↔
          ∀ v : Fin n, Ω.restrictAt (eBool σ) v ∈ Function.support (Ω.sig v) := by
      rw [holdsBool_eq_true_iff]
      simp only [XORSAT.Dense.Holds, rows, List.mem_flatMap, List.mem_range]
      have hpiv_gen : ∀ (v : Fin n) (q : Fin (2 * Ω.halfArity v)) (ps : List (ℕ × List Bool)),
          (∀ pb ∈ ps, pb.1 < 2 * Ω.halfArity v) →
          decide (pivotLinComb (2 * Ω.halfArity v) ps (Ω.restrictAt (eBool σ) v + α0 v) q = 1) =
          boolXorList (((ps.filter fun pb ↦ pb.2.getD q.1 false).map Prod.fst).map fun i ↦
            ((headOf v).1.getD i false ^^ (portEdge G v.1 i).2) ^^
              (List.ofFn σ).getD (portEdge G v.1 i).1 false) := by
        intro v q ps
        induction ps with
        | nil => intro _; simp [pivotLinComb_nil, boolXorList_nil]
        | cons pb rest ih =>
          intro hps
          have hpb_lt := hps pb List.mem_cons_self
          have hrest_lt : ∀ u ∈ rest, u.1 < 2 * Ω.halfArity v :=
            fun u hu ↦ hps u (List.mem_cons_of_mem _ hu)
          have hcons : pivotLinComb (2 * Ω.halfArity v) (pb :: rest)
                (Ω.restrictAt (eBool σ) v + α0 v) q =
              ((Ω.restrictAt (eBool σ) v + α0 v) ⟨pb.1, hpb_lt⟩ *
                (if pb.2.getD q.1 false then 1 else 0)) +
              pivotLinComb (2 * Ω.halfArity v) rest (Ω.restrictAt (eBool σ) v + α0 v) q := by
            simp [pivotLinComb_cons, hpb_lt, finOfBits_apply]
          rw [hcons, List.filter_cons]
          cases hbit : pb.2.getD q.1 false
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
            exact ih hrest_lt
          · simp only [↓reduceIte, mul_one, List.map_cons, boolXorList_cons, ← ih hrest_lt,
              ← hshift_bit v ⟨pb.1, hpb_lt⟩]
            rcases zmod2_eq_zero_or_one ((Ω.restrictAt (eBool σ) v + α0 v) ⟨pb.1, hpb_lt⟩) with
              h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (pivotLinComb (2 * Ω.halfArity v) rest
              (Ω.restrictAt (eBool σ) v + α0 v) q) with h2 | h2 <;>
            simp [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide]
      constructor
      · intro h v
        rw [← show α0 v + (Ω.restrictAt (eBool σ) v + α0 v) = Ω.restrictAt (eBool σ) v by
          funext i; simp only [Pi.add_apply]
          calc α0 v i + (Ω.restrictAt (eBool σ) v i + α0 v i)
              = Ω.restrictAt (eBool σ) v i + (α0 v i + α0 v i) := by ring
            _ = Ω.restrictAt (eBool σ) v i := by rw [zmod2_add_self, add_zero]]
        rw [← hW v, (hpiv_spec v).2.2.2.2]
        intro q hq_nonpiv
        set pivots := vertexPivotBasis G v.1
        set ports := q.1 :: (pivots.filter fun pb ↦ pb.2.getD q.1 false).map Prod.fst
        have hrow_mem : portParityRow G v.1 (headOf v).1 ports ∈ vertexAffineRows G v.1 := by
          simp only [vertexAffineRows, List.mem_map, List.mem_filter, List.mem_range]
          refine ⟨q.1, ⟨by rw [hG.halfArity_eq v]; exact q.2, hq_nonpiv⟩, rfl⟩
        have hrow_holds := h _ ⟨v.1, by rw [hG.numVertices]; exact v.2, hrow_mem⟩
        have hports_lt : ∀ i ∈ ports, (portEdge G v.1 i).1 < m := by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi'
          · rw [portEdge_spec hG v q]; exact (Ω.halfEdgeEquiv.symm _).1.2
          · obtain ⟨pb, hpb_filt, rfl⟩ := List.mem_map.mp hi'
            have hpb_lt := ((hpiv_spec v).1 pb (List.mem_filter.mp hpb_filt).1).1
            rw [portEdge_spec hG v ⟨pb.1, hpb_lt⟩]; exact (Ω.halfEdgeEquiv.symm _).1.2
        rw [dot_portParityRow hG.edgePorts_length ports hports_lt σ] at hrow_holds
        have hxor0 : boolXorList (ports.map fun i ↦
            ((headOf v).1.getD i false ^^ (portEdge G v.1 i).2) ^^
              (List.ofFn σ).getD (portEdge G v.1 i).1 false) = false := by
          rw [boolXorList_map_xor]
          change ((portParityRow G v.1 (headOf v).1 ports).rhs ^^ _) = false
          rw [← hrow_holds]; simp
        simp only [ports, List.map_cons, boolXorList_cons] at hxor0
        have hq_bit : decide ((Ω.restrictAt (eBool σ) v + α0 v) q = 1) =
            boolXorList (((pivots.filter fun pb ↦ pb.2.getD q.1 false).map Prod.fst).map fun i ↦
              ((headOf v).1.getD i false ^^ (portEdge G v.1 i).2) ^^
                (List.ofFn σ).getD (portEdge G v.1 i).1 false) := by
          rw [hshift_bit v q]
          generalize (((headOf v).1.getD q.1 false ^^ (portEdge G v.1 q.1).2) ^^
              (List.ofFn σ).getD (portEdge G v.1 q.1).1 false) = a at hxor0 ⊢
          generalize boolXorList (((pivots.filter fun pb ↦ pb.2.getD q.1 false).map Prod.fst).map
              fun i ↦ ((headOf v).1.getD i false ^^ (portEdge G v.1 i).2) ^^
                (List.ofFn σ).getD (portEdge G v.1 i).1 false) = b at hxor0 ⊢
          cases a <;> cases b <;> first | rfl | exact absurd hxor0 (by decide)
        have hpiv_bit := hpiv_gen v q pivots fun pb hpb ↦ ((hpiv_spec v).1 pb hpb).1
        have hdec : decide ((Ω.restrictAt (eBool σ) v + α0 v) q = 1) =
            decide (pivotLinComb (2 * Ω.halfArity v) pivots
              (Ω.restrictAt (eBool σ) v + α0 v) q = 1) := hq_bit.trans hpiv_bit.symm
        rcases zmod2_eq_zero_or_one ((Ω.restrictAt (eBool σ) v + α0 v) q) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (pivotLinComb (2 * Ω.halfArity v) pivots
            (Ω.restrictAt (eBool σ) v + α0 v) q) with h2 | h2
        all_goals rw [h1, h2] at hdec ⊢
        all_goals exact absurd hdec (by decide)
      · intro hsupp e ⟨v, hv, he⟩
        have hv' : v < n := by rwa [← hG.numVertices]
        simp only [vertexAffineRows, List.mem_map, List.mem_filter, List.mem_range] at he
        obtain ⟨q, ⟨hq_lt, hq_nonpiv⟩, rfl⟩ := he
        have hq' : q < 2 * Ω.halfArity ⟨v, hv'⟩ := by rwa [← hG.halfArity_eq ⟨v, hv'⟩]
        set vF : Fin n := ⟨v, hv'⟩
        set qF : Fin (2 * Ω.halfArity vF) := ⟨q, hq'⟩
        set pivots := vertexPivotBasis G v
        set ports := q :: (pivots.filter fun pb ↦ pb.2.getD q false).map Prod.fst
        have hw_mem : Ω.restrictAt (eBool σ) vF + α0 vF ∈ W vF := by
          rw [hW vF]
          have : α0 vF + (Ω.restrictAt (eBool σ) vF + α0 vF) = Ω.restrictAt (eBool σ) vF := by
            funext i; simp only [Pi.add_apply]
            calc α0 vF i + (Ω.restrictAt (eBool σ) vF i + α0 vF i)
                = Ω.restrictAt (eBool σ) vF i + (α0 vF i + α0 vF i) := by ring
              _ = Ω.restrictAt (eBool σ) vF i := by rw [zmod2_add_self, add_zero]
          rw [this]; exact hsupp vF
        have hrec := congrFun ((hpiv_spec vF).2.2.2.1 _ hw_mem) qF
        have hports_lt : ∀ i ∈ ports, (portEdge G v i).1 < m := by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi'
          · rw [portEdge_spec hG vF qF]; exact (Ω.halfEdgeEquiv.symm _).1.2
          · obtain ⟨pb, hpb_filt, rfl⟩ := List.mem_map.mp hi'
            have hpb_lt := ((hpiv_spec vF).1 pb (List.mem_filter.mp hpb_filt).1).1
            rw [portEdge_spec hG vF ⟨pb.1, hpb_lt⟩]; exact (Ω.halfEdgeEquiv.symm _).1.2
        rw [dot_portParityRow hG.edgePorts_length ports hports_lt σ]
        have hxor_eq :
            boolXorList (ports.map fun i ↦
              ((headOf vF).1.getD i false ^^ (portEdge G v i).2) ^^
                (List.ofFn σ).getD (portEdge G v i).1 false) = false := by
          have hp := hpiv_gen vF qF pivots (fun pb hpb ↦ ((hpiv_spec vF).1 pb hpb).1)
          have hs := hshift_bit vF qF
          dsimp only [vF, qF] at hp hs hrec
          simp only [ports, List.map_cons, boolXorList_cons]
          rw [← hp, ← hs]
          rw [show (Ω.restrictAt (eBool σ) ⟨v, hv'⟩ + α0 ⟨v, hv'⟩) ⟨q, hq'⟩ =
              pivotLinComb (2 * Ω.halfArity ⟨v, hv'⟩) pivots
                (Ω.restrictAt (eBool σ) ⟨v, hv'⟩ + α0 ⟨v, hv'⟩) ⟨q, hq'⟩ from hrec]
          simp
        rw [boolXorList_map_xor] at hxor_eq
        change boolXorList (ports.map fun i ↦ (List.ofFn σ).getD (portEdge G v i).1 false) =
          boolXorList (ports.map fun i ↦ (headOf vF).1.getD i false ^^ (portEdge G v i).2)
        generalize boolXorList (ports.map fun i ↦
            (headOf vF).1.getD i false ^^ (portEdge G v i).2) = a at hxor_eq ⊢
        generalize boolXorList (ports.map fun i ↦
            (List.ofFn σ).getD (portEdge G v i).1 false) = b at hxor_eq ⊢
        cases a <;> cases b <;> first | rfl | exact absurd hxor_eq (by decide)
    by_cases hv : ∀ v : Fin n, Ω.restrictAt (eBool σ) v ∈ Function.support (Ω.sig v)
    · rw [ite_eq_left (hholds_iff.mpr hv), hq_eval (List.ofFn σ) (by simp)]
      -- Evaluate each vertex `v`'s linear + cross quadratic forms against `isClassA_quad_decomp`.
      have hvertex_phase : ∀ v : Fin n,
          Ω.sig v (Ω.restrictAt (eBool σ) v) =
            Ω.sig v (α0 v) *
              Complex.I ^ (((vertexLinQuads G v.1).map fun q ↦ evalQuad q (List.ofFn σ)).sum +
                ((vertexCrossQuads G v.1).map fun q ↦ evalQuad q (List.ofFn σ)).sum).val := by
        intro v
        set pivots := vertexPivotBasis G v.1
        set k := pivots.length
        have hpb_lt : ∀ t : Fin k, pivots[t.1].1 < 2 * Ω.halfArity v := fun t ↦
          ((hpiv_spec v).1 pivots[t.1] (List.getElem_mem t.2)).1
        have hpb_len : ∀ t : Fin k, pivots[t.1].2.length = 2 * Ω.halfArity v := fun t ↦
          ((hpiv_spec v).1 pivots[t.1] (List.getElem_mem t.2)).2.1
        let B : Fin k → (Fin (2 * Ω.halfArity v) → ZMod 2) := fun t ↦
          finOfBits (2 * Ω.halfArity v) pivots[t.1].2
        have hB_supp : ∀ t : Fin k, α0 v + B t ∈ Function.support (Ω.sig v) := fun t ↦
          (hW v _).mp ((hpiv_spec v).1 pivots[t.1] (List.getElem_mem t.2)).2.2
        obtain ⟨a, q, ha_rat, hq_rat, hdecomp⟩ :=
          isClassA_quad_decomp (hA v) (hα0_supp v) B hB_supp
        let c : Fin k → Bool := fun t ↦
          decide ((Ω.restrictAt (eBool σ) v + α0 v) ⟨pivots[t.1].1, hpb_lt t⟩ = 1)
        have hσ_eq : Ω.restrictAt (eBool σ) v = α0 v + ∑ t : Fin k, if c t then B t else 0 := by
          have hw_mem : Ω.restrictAt (eBool σ) v + α0 v ∈ W v := by
            rw [hW v]
            have : α0 v + (Ω.restrictAt (eBool σ) v + α0 v) = Ω.restrictAt (eBool σ) v := by
              funext i; simp only [Pi.add_apply]
              calc α0 v i + (Ω.restrictAt (eBool σ) v i + α0 v i)
                  = Ω.restrictAt (eBool σ) v i + (α0 v i + α0 v i) := by ring
                _ = Ω.restrictAt (eBool σ) v i := by rw [zmod2_add_self, add_zero]
            rw [this]; exact hv v
          have hrec := (hpiv_spec v).2.2.2.1 _ hw_mem
          have hsum_eq : pivotLinComb (2 * Ω.halfArity v) pivots (Ω.restrictAt (eBool σ) v + α0 v) =
              ∑ t : Fin k, if c t then B t else 0 := by
            rw [pivotLinComb_eq_sum_ofFn]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [hpb_lt t, ↓reduceDIte, c, B]
            rcases zmod2_eq_zero_or_one ((Ω.restrictAt (eBool σ) v + α0 v)
              ⟨pivots[t.1].1, hpb_lt t⟩) with hz | hz <;> simp [hz]
          rw [hsum_eq] at hrec
          funext i
          have hi := congrFun hrec i
          simp only [Pi.add_apply] at hi ⊢
          calc Ω.restrictAt (eBool σ) v i
              = α0 v i + (Ω.restrictAt (eBool σ) v i + α0 v i) := by
                calc Ω.restrictAt (eBool σ) v i = Ω.restrictAt (eBool σ) v i + (α0 v i + α0 v i) :=
                      by rw [zmod2_add_self, add_zero]
                  _ = α0 v i + (Ω.restrictAt (eBool σ) v i + α0 v i) := by ring
            _ = α0 v i + (∑ t : Fin k, if c t then B t else 0) i := by rw [hi]
        rw [hσ_eq, (hdecomp c).2]
        congr 2
        have hc_edge : ∀ t : Fin k,
            let ef := portEdge G v.1 pivots[t.1].1
            ∃ (he : ef.1 < m),
              (((headOf v).1.getD pivots[t.1].1 false ^^ ef.2) ^^ σ ⟨ef.1, he⟩) = c t := fun t ↦ by
          have hpe := portEdge_spec hG v ⟨pivots[t.1].1, hpb_lt t⟩
          have he : (portEdge G v.1 pivots[t.1].1).1 < m := by
            rw [hpe]; exact (Ω.halfEdgeEquiv.symm _).1.2
          refine ⟨he, ?_⟩
          have hs := hshift_bit v ⟨pivots[t.1].1, hpb_lt t⟩
          rw [list_getD_eq_getElem (List.ofFn σ) false (by rw [List.length_ofFn]; exact he),
            List.getElem_ofFn] at hs
          exact hs.symm
        have hxor_bits_t : ∀ t : Fin k,
            xorBits (headOf v).1 pivots[t.1].2 = bitsOfFin (α0 v + B t) := fun t ↦ by
          rw [bitsOfFin_add, hbits_α0 v, bitsOfFin_finOfBits (hpb_len t)]
        have hxor_bits_ts : ∀ t s : Fin k,
            xorBits (xorBits (headOf v).1 pivots[t.1].2) pivots[s.1].2 =
              bitsOfFin (α0 v + B t + B s) := fun t s ↦ by
          rw [bitsOfFin_add, hxor_bits_t t, bitsOfFin_finOfBits (hpb_len s)]
        have hw0_ne : (headOf v).2 ≠ (0, 0) := (hG.support_wf v (headOf v) (hhead_mem v)).2
        -- Match linear sum.
        have hlin_eq : ((vertexLinQuads G v.1).map fun q ↦ evalQuad q (List.ofFn σ)).sum =
            ∑ t : Fin k, a t * boolToZMod4 (c t) := by
          unfold vertexLinQuads
          dsimp only
          rw [← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp [pivots, k]) fun idx h1 h2 ↦ ?_
          have hidx : idx < k := by simpa [pivots, k] using h1
          let t : Fin k := ⟨idx, hidx⟩
          simp only [List.getElem_map, List.getElem_ofFn]
          obtain ⟨he, hce⟩ := hc_edge t
          change evalQuad (edgeLiteralQuadForm G.2.1.length
            (gaussRatToZ4 (grDiv (lookupSupportWeight (G.2.2.getD v.1 [])
              (xorBits (headOf v).1 pivots[idx].2)) (headOf v).2))
            ((headOf v).1.getD pivots[idx].1 false ^^ (portEdge G v.1 pivots[idx].1).2)
            (portEdge G v.1 pivots[idx].1).1) (List.ofFn σ) = a t * boolToZMod4 (c t)
          rw [hG.edgePorts_length,
            evalQuad_edgeLiteralQuadForm _ _ ⟨(portEdge G v.1 pivots[idx].1).1, he⟩ σ, hce]
          have hwt := lookupSupportWeight_eq hG v (hB_supp t)
          have ha_eq : z4ToZMod4 (gaussRatToZ4 (grDiv (lookupSupportWeight (G.2.2.getD v.1 [])
              (xorBits (headOf v).1 pivots[idx].2)) (headOf v).2)) = a t := by
            apply gaussRatToZ4_spec
            rw [grToComplex_grDiv _ _ hw0_ne, hxor_bits_t t, hwt.1, ← hα0_val v]
            exact ha_rat t
          rw [ha_eq]
        -- Match cross sum.
        have hcross_eq : ((vertexCrossQuads G v.1).map fun q ↦ evalQuad q (List.ofFn σ)).sum =
            ∑ t : Fin k, ∑ s : Fin k,
              if t.1 < s.1 then 2 * boolToZMod4 (q t s && c t && c s) else 0 := by
          have hflat_sum : ∀ (l : List ℕ) (g : ℕ → List QuadForm),
              ((l.flatMap g).map fun q ↦ evalQuad q (List.ofFn σ)).sum =
              (l.map fun x ↦ ((g x).map fun q ↦ evalQuad q (List.ofFn σ)).sum).sum := by
            intro l g; induction l with
            | nil => simp
            | cons a as ih => simp [List.flatMap_cons, ih]
          unfold vertexCrossQuads
          dsimp only
          rw [hflat_sum, ← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp [pivots, k]) fun ti h1 h2 ↦ ?_
          have hti : ti < k := by simpa [pivots, k] using h1
          let t : Fin k := ⟨ti, hti⟩
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
          have hfilt_sum : ∀ (l : List ℕ) (p : ℕ → Bool) (g : ℕ → ZMod 4),
              ((l.filter p).map g).sum = (l.map fun s ↦ if p s then g s else 0).sum := by
            intro l p g; induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.filter_cons, List.map_cons, List.sum_cons]
              cases p a <;> simp [ih]
          rw [List.map_map, hfilt_sum, ← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp [pivots, k]) fun si hs1 hs2 ↦ ?_
          have hsi : si < k := by simpa [pivots, k] using hs1
          let s : Fin k := ⟨si, hsi⟩
          simp only [Function.comp_apply, List.getElem_map, List.getElem_range, List.getElem_ofFn]
          by_cases hlt : ti < si
          · rw [ite_eq_left (decide_eq_true hlt), ite_eq_left hlt]
            have hpt : pivots.getD ti (0, []) = pivots[ti] := list_getD_eq_getElem _ _ hti
            have hps : pivots.getD si (0, []) = pivots[si] := list_getD_eq_getElem _ _ hsi
            rw [hpt, hps, hG.edgePorts_length]
            have hwt := lookupSupportWeight_eq hG v (hB_supp t)
            have hws := lookupSupportWeight_eq hG v (hB_supp s)
            have hwts := lookupSupportWeight_eq hG v (hq_rat t s).1
            have hden_ne : grMul (lookupSupportWeight (G.2.2.getD v.1 [])
                (xorBits (headOf v).1 pivots[ti].2))
                (lookupSupportWeight (G.2.2.getD v.1 [])
                  (xorBits (headOf v).1 pivots[si].2)) ≠ (0, 0) := by
              intro h0
              have hc0 := congrArg grToComplex h0
              rw [grToComplex_grMul, grToComplex_zero, hxor_bits_t t, hxor_bits_t s, hwt.1, hws.1]
                at hc0
              exact mul_ne_zero (hB_supp t) (hB_supp s) hc0
            have hq_bool :
                isNegOneGaussRat (grDiv
                  (grMul (lookupSupportWeight (G.2.2.getD v.1 [])
                    (xorBits (xorBits (headOf v).1 pivots[ti].2) pivots[si].2)) (headOf v).2)
                  (grMul (lookupSupportWeight (G.2.2.getD v.1 [])
                    (xorBits (headOf v).1 pivots[ti].2))
                    (lookupSupportWeight (G.2.2.getD v.1 [])
                      (xorBits (headOf v).1 pivots[si].2)))) = q t s := by
              apply isNegOneGaussRat_spec
              rw [grToComplex_grDiv _ _ hden_ne, grToComplex_grMul, grToComplex_grMul,
                hxor_bits_ts t s, hxor_bits_t t, hxor_bits_t s, hwts.1, hwt.1, hws.1, ← hα0_val v]
              exact (hq_rat t s).2
            rw [hq_bool]
            obtain ⟨het, hcet⟩ := hc_edge t
            obtain ⟨hes, hces⟩ := hc_edge s
            cases hqts : q t s
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
              rw [evalQuad_zeroQuadForm m (List.ofFn σ) (by simp)]; decide
            · simp only [↓reduceIte, Bool.true_and]
              rw [evalQuad_edgeCrossQuadForm _ ⟨(portEdge G v.1 pivots[ti].1).1, het⟩ _
                ⟨(portEdge G v.1 pivots[si].1).1, hes⟩ σ, hcet, hces]
          · rw [ite_eq_right (by simpa using hlt), ite_eq_right hlt]
        rw [hlin_eq, hcross_eq]
      -- Multiply `hvertex_phase` across all vertices `v : Fin n`.
      simp_rw [hvertex_phase, Finset.prod_mul_distrib]
      congr 1
      have hprod_I : ∀ (s : Finset (Fin n)) (g : Fin n → ZMod 4),
          ∏ v ∈ s, Complex.I ^ (g v).val = Complex.I ^ (∑ v ∈ s, g v).val := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, complex_I_pow_zmod4_add]
      rw [hprod_I]
      congr 2
      have hsum_flat : ∀ (f : ℕ → List QuadForm),
          (((List.range G.1.1).flatMap f).map fun q ↦ evalQuad q (List.ofFn σ)).sum =
            ∑ v : Fin n, ((f v.1).map fun q ↦ evalQuad q (List.ofFn σ)).sum := by
        intro f
        have h1 : ∀ (l : List ℕ),
            ((l.flatMap f).map fun q ↦ evalQuad q (List.ofFn σ)).sum =
            (l.map fun x ↦ ((f x).map fun q ↦ evalQuad q (List.ofFn σ)).sum).sum := by
          intro l; induction l with
          | nil => simp
          | cons a as ih => simp [List.flatMap_cons, ih]
        rw [h1, ← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp [hG.numVertices]) fun idx h1 h2 ↦ by simp
      rw [List.map_append, List.sum_append, hsum_flat (vertexLinQuads G),
        hsum_flat (vertexCrossQuads G), ← Finset.sum_add_distrib]
    · rw [ite_eq_right (fun h ↦ hv (hholds_iff.mp h)), mul_zero]
      push Not at hv
      obtain ⟨v, hv0⟩ := hv
      rw [Function.mem_support, not_not] at hv0
      exact (Finset.prod_eq_zero (Finset.mem_univ v) hv0).symm
  · rw [ite_eq_right hne_all, grToComplex_zero, Ω.ceoEval_eq_sum_all]
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, not_forall, not_not] at hne_all
    obtain ⟨v, hv, hempty⟩ := hne_all
    have hv' : v < n := by rwa [← hG.numVertices]
    symm
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨v, hv'⟩) ?_
    by_contra hne0
    obtain ⟨w, hw⟩ := ((hG.support_spec ⟨v, hv'⟩ _).1).mp hne0
    rw [hempty] at hw
    cases hw

end EvalClassACorrectness

/-! ### Part 4: Polynomial-time computability of `evalClassA` -/

section PolyTimeEvalClassA

private lemma computableInPolyTime_boolXorList :
    ComputableInPolyTime boolXorList (encList encBool) encBool := by
  have hbx : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 ^^ p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hfold := (foldlWith_spec
    (par := fun _ : List Bool ↦ false) (list := fun l : List Bool ↦ l)
    (init := fun _ : List Bool ↦ false) (step := fun (_ : Bool) (acc b : Bool) ↦ acc ^^ b)
    (const (encOut := encBool) false) (id' (encIn := encList encBool))
    (const (encOut := encBool) false)
    (hbx.comp (((fst (encPair encBool encBool) encBool).snd').prod
      (snd (encPair encBool encBool) encBool)))
    (fun _ _ _ ↦ True) (fun _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
    (size := fun _ ↦ 1) (const 1).polyBounded
    (fun _ _ acc _ _ ↦ by cases acc <;> decide)).1
  exact hfold.of_enc_eq fun l ↦ congrArg encBool (by unfold boolXorList; rfl)

private lemma computableInPolyTime_unitVec :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ unitVec p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (List.range p.1).map fun j ↦ decide (j = p.2))
      (encPair encUnary encUnary) encBits := by
    apply mapToBitsWithInput (range.comp (fst encUnary encUnary))
    exact unary_decEq' (snd (encPair encUnary encUnary) encUnary)
      ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))
  exact h.of_enc_eq fun p ↦ congrArg encBits (by unfold unitVec; rfl)

private lemma computableInPolyTime_edgeLiteralQuadForm :
    ComputableInPolyTime (fun p : ((ℕ × ZMod4Bit) × Bool) × ℕ ↦
      edgeLiteralQuadForm p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encZ4) encBool) encUnary) encQuadForm := by
  have hp1 := fst (encPair (encPair encUnary encZ4) encBool) encUnary
  have he := snd (encPair (encPair encUnary encZ4) encBool) encUnary
  have hu := computableInPolyTime_unitVec.comp (hp1.fst'.fst'.prod he)
  exact (computableInPolyTime_affineQuadForm.comp
    ((hp1.fst'.snd'.prod hp1.snd').prod hu)).of_enc_eq fun _ ↦
      congrArg encQuadForm (by unfold edgeLiteralQuadForm; rfl)

private lemma computableInPolyTime_edgeCrossQuadForm :
    ComputableInPolyTime (fun p : (((ℕ × Bool) × ℕ) × (Bool × ℕ)) ↦
      edgeCrossQuadForm p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encBool) encUnary) (encPair encBool encUnary))
      encQuadForm := by
  have hp1 := fst (encPair (encPair encUnary encBool) encUnary) (encPair encBool encUnary)
  have hp2 := snd (encPair (encPair encUnary encBool) encUnary) (encPair encBool encUnary)
  have hm := hp1.fst'.fst'; have hr1 := hp1.fst'.snd'
  have hu1 := computableInPolyTime_unitVec.comp (hm.prod hp1.snd')
  have hu2 := computableInPolyTime_unitVec.comp (hm.prod hp2.snd')
  have h1 := computableInPolyTime_crossQuadForm.comp (hr1.prod (hu1.prod hu2))
  have h2 := computableInPolyTime_affineQuadForm.comp
    (((computableInPolyTime_z4TwoOfBool.comp hp2.fst').prod hr1).prod hu1)
  exact (computableInPolyTime_quadAdd.comp (h1.prod h2)).of_enc_eq fun _ ↦
    congrArg encQuadForm (by unfold edgeCrossQuadForm; rfl)

private lemma computableInPolyTime_quadFormSize :
    ComputableInPolyTime (fun p : ℕ × List QuadForm ↦
      let L := (encPair encUnary (encList encQuadForm) p).length
      10 + 18 * L + L * (2 * L + 1)) (encPair encUnary (encList encQuadForm)) encUnary := by
  have hlen := encoding_length (encPair encUnary (encList encQuadForm))
  have h2L1 := unary_add' (unary_mul' (const 2) hlen) (const 1)
  have h18L := unary_mul' (const 18) hlen
  exact unary_add' (unary_add' (const 10) h18L) (unary_mul' hlen h2L1)

private lemma computableInPolyTime_quadAddStep :
    ComputableInPolyTime (fun r : (Bool × QuadForm) × QuadForm ↦ quadAdd r.1.2 r.2)
      (encPair (encPair encBool encQuadForm) encQuadForm) encQuadForm := by
  exact (computableInPolyTime_quadAdd.comp
    (((fst (encPair encBool encQuadForm) encQuadForm).snd').prod
      (snd (encPair encBool encQuadForm) encQuadForm))).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_quadSum :
    ComputableInPolyTime (fun p : ℕ × List QuadForm ↦ quadSum p.1 p.2)
      (encPair encUnary (encList encQuadForm)) encQuadForm := by
  have hfold := (foldlWith_spec
    (par := fun _ : ℕ × List QuadForm ↦ false) (list := fun p : ℕ × List QuadForm ↦ p.2)
    (init := fun p : ℕ × List QuadForm ↦ zeroQuadForm p.1)
    (step := fun (_ : Bool) (acc q : QuadForm) ↦ quadAdd acc q)
    (const (encOut := encBool) false) (snd encUnary (encList encQuadForm))
    (computableInPolyTime_zeroQuadForm.comp (fst encUnary (encList encQuadForm)))
    computableInPolyTime_quadAddStep
    (fun p _ acc ↦
      acc.2.1.length ≤ p.1 ∧ acc.2.2.length ≤ p.1 ∧ ∀ r ∈ acc.2.2, r.length ≤ p.1)
    (fun p ↦ zeroQuadForm_lengths p.1)
    (fun _ _ _ _ _ hinv ↦ quadAdd_lengths hinv)
    (size := fun p ↦
      let L := (encPair encUnary (encList encQuadForm) p).length
      10 + 18 * L + L * (2 * L + 1))
    computableInPolyTime_quadFormSize.polyBounded
    (fun p _ acc _ hinv ↦ by
      obtain ⟨h1, h2, h3⟩ := hinv
      have hm_le : p.1 ≤ (encPair encUnary (encList encQuadForm) p).length := by
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      exact length_encQuadForm_le (h1.trans hm_le) (h2.trans hm_le)
        (fun r hr ↦ (h3 r hr).trans hm_le))).1
  exact hfold.of_enc_eq fun p ↦ congrArg encQuadForm (by unfold quadSum; rfl)

private lemma computableInPolyTime_lookupSupportWeight :
    ComputableInPolyTime (fun p : EncodedSupport × List Bool ↦ lookupSupportWeight p.1 p.2)
      (encPair encEncodedSupport encBits) encGaussRat := by
  let encIn := encPair encEncodedSupport encBits
  have hS := fst encEncodedSupport encBits
  have hβ := snd encEncodedSupport encBits
  have hfind : ComputableInPolyTime (fun p : EncodedSupport × List Bool ↦
      p.1.find? fun q ↦ q.1 == p.2) encIn (encOption (encPair encBits encGaussRat)) := by
    apply findWithInput hS
    have hbeq : ComputableInPolyTime (fun r : List Bool × List Bool ↦ r.1 == r.2)
        (encPair encBits encBits) encBool := by fun_prop
    exact hbeq.comp ((snd encIn (encPair encBits encGaussRat)).fst'.prod
      (hβ.comp (fst encIn (encPair encBits encGaussRat))))
  exact (optionGetDWithInput hfind (const ([], (0, 0)))).snd'.of_enc_eq fun p ↦
    congrArg encGaussRat (by unfold lookupSupportWeight; rfl)

private lemma computableInPolyTime_vertexPivotBasis :
    ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦ vertexPivotBasis p.1 p.2)
      (encPair encEncodedEOGrid encUnary) (encList (encPair encUnary encBits)) := by
  let encIn := encPair encEncodedEOGrid encUnary
  have hG := fst encEncodedEOGrid encUnary
  have hv := snd encEncodedEOGrid encUnary
  have hr := unary_mul' (const 2) (listGetDWithInput hG.fst'.snd' hv 0)
  have hS := listGetDWithInput hG.snd'.snd' hv []
  have hα := (listHeadDWithInput hS (const ([], (0, 0)))).fst'
  have hV : ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦
      (p.1.2.2.getD p.2 []).map fun q ↦
        xorBits q.1 ((p.1.2.2.getD p.2 []).headD ([], (0, 0))).1)
      encIn (encList encBits) := by
    apply mapWithInput hS
    exact computableInPolyTime_xorBits.comp
      ((snd encIn (encPair encBits encGaussRat)).fst'.prod
        (hα.comp (fst encIn (encPair encBits encGaussRat))))
  exact (computableInPolyTime_rrefBasis.comp (hr.prod hV)).of_enc_eq fun p ↦
    congrArg (encList (encPair encUnary encBits)) (by unfold vertexPivotBasis; rfl)

private lemma computableInPolyTime_portParityRow :
    ComputableInPolyTime (fun p : ((EncodedEOGrid × ℕ) × List Bool) × List ℕ ↦
      portParityRow p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encEncodedEOGrid encUnary) encBits) (encList encUnary))
      XORSAT.Dense.encRow := by
  let encIn := encPair (encPair (encPair encEncodedEOGrid encUnary) encBits) (encList encUnary)
  have hp1 := fst (encPair (encPair encEncodedEOGrid encUnary) encBits) (encList encUnary)
  have hGv := hp1.fst'
  have hα := hp1.snd'
  have hports := snd (encPair (encPair encEncodedEOGrid encUnary) encBits) (encList encUnary)
  have hm := (length_list encEdgePort).comp hGv.fst'.snd'.fst'
  have hcoeffs : ComputableInPolyTime (fun p : ((EncodedEOGrid × ℕ) × List Bool) × List ℕ ↦
      (List.range p.1.1.1.2.1.length).map fun e ↦
        boolXorList (p.2.map fun i ↦ decide ((portEdge p.1.1.1 p.1.1.2 i).1 = e)))
      encIn encBits := by
    apply mapToBitsWithInput (range.comp hm)
    have hpe := fst encIn encUnary
    have he := snd encIn encUnary
    have hinner : ComputableInPolyTime (fun q : (((EncodedEOGrid × ℕ) × List Bool) × List ℕ) × ℕ ↦
        q.1.2.map fun i ↦ decide ((portEdge q.1.1.1.1 q.1.1.1.2 i).1 = q.2))
        (encPair encIn encUnary) (encList encBool) := by
      apply mapWithInput (hports.comp hpe)
      have hq := fst (encPair encIn encUnary) encUnary
      have hi := snd (encPair encIn encUnary) encUnary
      have hef := computableInPolyTime_portEdge.comp (((hGv.comp hpe).comp hq).prod hi)
      exact unary_decEq' hef.fst' (he.comp hq)
    exact computableInPolyTime_boolXorList.comp hinner
  have hrhs_list : ComputableInPolyTime (fun p : ((EncodedEOGrid × ℕ) × List Bool) × List ℕ ↦
      p.2.map fun i ↦ p.1.2.getD i false ^^ (portEdge p.1.1.1 p.1.1.2 i).2)
      encIn (encList encBool) := by
    apply mapWithInput hports
    have hp := fst encIn encUnary
    have hi := snd encIn encUnary
    have hbx : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 ^^ q.2)
        (encPair encBool encBool) encBool := by fun_prop
    have hef := computableInPolyTime_portEdge.comp ((hGv.comp hp).prod hi)
    exact hbx.comp ((bitsGetDWithInput (hα.comp hp) hi false).prod hef.snd')
  have hrhs := computableInPolyTime_boolXorList.comp hrhs_list
  have hmk : ComputableInPolyTime (fun p : List Bool × Bool ↦ (⟨p.1, p.2⟩ : XORSAT.Dense.Row))
      (encPair encBits encBool) XORSAT.Dense.encRow :=
    of_eq fun p ↦ (XORSAT.Dense.encRow_apply ⟨p.1, p.2⟩).symm
  exact (hmk.comp (hcoeffs.prod hrhs)).of_enc_eq fun p ↦
    congrArg XORSAT.Dense.encRow (by unfold portParityRow; rfl)

private lemma computableInPolyTime_vertexAffineRows :
    ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦ vertexAffineRows p.1 p.2)
      (encPair encEncodedEOGrid encUnary) XORSAT.Dense.encSystem := by
  let encV := encPair encEncodedEOGrid encUnary
  have hG := fst encEncodedEOGrid encUnary
  have hv := snd encEncodedEOGrid encUnary
  have hr := unary_mul' (const 2) (listGetDWithInput hG.fst'.snd' hv 0)
  have hS := listGetDWithInput hG.snd'.snd' hv []
  have hα := (listHeadDWithInput hS (const ([], (0, 0)))).fst'
  have hpivs := computableInPolyTime_vertexPivotBasis
  have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := by fun_prop
  have hnonPivs : ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦
      (List.range (2 * p.1.1.2.getD p.2 0)).filter fun q ↦
        (vertexPivotBasis p.1 p.2).all fun pb ↦ !decide (pb.1 = q))
      encV (encList encUnary) := by
    apply filterWithInput (range.comp hr)
    apply allWithInput (hpivs.comp (fst encV encUnary))
    have hq := (snd encV encUnary).comp (fst (encPair encV encUnary) (encPair encUnary encBits))
    have hpb := snd (encPair encV encUnary) (encPair encUnary encBits)
    exact hnot.comp (unary_decEq' hpb.fst' hq)
  have hmap : ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦
      ((List.range (2 * p.1.1.2.getD p.2 0)).filter fun q ↦
        (vertexPivotBasis p.1 p.2).all fun pb ↦ !decide (pb.1 = q)).map fun q ↦
        portParityRow p.1 p.2 ((p.1.2.2.getD p.2 []).headD ([], (0, 0))).1
          (q :: ((vertexPivotBasis p.1 p.2).filter fun pb ↦ pb.2.getD q false).map Prod.fst))
      encV XORSAT.Dense.encSystem := by
    apply mapWithInput hnonPivs
    have hp := fst encV encUnary
    have hq := snd encV encUnary
    have hfiltPiv : ComputableInPolyTime (fun r : (EncodedEOGrid × ℕ) × ℕ ↦
        (vertexPivotBasis r.1.1 r.1.2).filter fun pb ↦ pb.2.getD r.2 false)
        (encPair encV encUnary) (encList (encPair encUnary encBits)) := by
      apply filterWithInput (hpivs.comp hp)
      exact bitsGetDWithInput (snd (encPair encV encUnary) (encPair encUnary encBits)).snd'
        (hq.comp (fst (encPair encV encUnary) (encPair encUnary encBits))) false
    have hcols : ComputableInPolyTime (fun r : (EncodedEOGrid × ℕ) × ℕ ↦
        ((vertexPivotBasis r.1.1 r.1.2).filter fun pb ↦ pb.2.getD r.2 false).map Prod.fst)
        (encPair encV encUnary) (encList encUnary) := by
      apply mapWithInput hfiltPiv
      exact (snd (encPair encV encUnary) (encPair encUnary encBits)).fst'
    have hports := (ComputableInPolyTime.cons encUnary).comp (hq.prod hcols)
    exact computableInPolyTime_portParityRow.comp ((hp.prod (hα.comp hp)).prod hports)
  exact hmap.of_enc_eq fun p ↦ congrArg XORSAT.Dense.encSystem (by unfold vertexAffineRows; rfl)

private def vertexLinEntry (r : (EncodedEOGrid × ℕ) × (ℕ × List Bool)) : QuadForm :=
  let S := r.1.1.2.2.getD r.1.2 []
  let head := S.headD ([], (0, 0))
  let ef := portEdge r.1.1 r.1.2 r.2.1
  let a := gaussRatToZ4 (grDiv (lookupSupportWeight S (xorBits head.1 r.2.2)) head.2)
  edgeLiteralQuadForm r.1.1.2.1.length a (head.1.getD r.2.1 false ^^ ef.2) ef.1

private lemma computableInPolyTime_vertexLinEntry :
    ComputableInPolyTime vertexLinEntry
      (encPair (encPair encEncodedEOGrid encUnary) (encPair encUnary encBits)) encQuadForm := by
  let encV := encPair encEncodedEOGrid encUnary
  have hp := fst encV (encPair encUnary encBits)
  have hpb := snd encV (encPair encUnary encBits)
  have hm := (length_list encEdgePort).comp hp.fst'.snd'.fst'
  have hS := listGetDWithInput hp.fst'.snd'.snd' hp.snd' []
  have hhead := listHeadDWithInput hS (const ([], (0, 0)))
  have hef := computableInPolyTime_portEdge.comp (hp.prod hpb.fst')
  have hwt := computableInPolyTime_lookupSupportWeight.comp
    (hS.prod (computableInPolyTime_xorBits.comp (hhead.fst'.prod hpb.snd')))
  have ha := computableInPolyTime_gaussRatToZ4.comp
    (computableInPolyTime_grDiv.comp (hwt.prod hhead.snd'))
  have hbx : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 ^^ q.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hr := hbx.comp ((bitsGetDWithInput hhead.fst' hpb.fst' false).prod hef.snd')
  exact (computableInPolyTime_edgeLiteralQuadForm.comp
    (((hm.prod ha).prod hr).prod hef.fst')).of_enc_eq fun _ ↦
      congrArg encQuadForm (by unfold vertexLinEntry; rfl)

private lemma computableInPolyTime_vertexLinQuads :
    ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦ vertexLinQuads p.1 p.2)
      (encPair encEncodedEOGrid encUnary) (encList encQuadForm) := by
  have h : ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦
      (vertexPivotBasis p.1 p.2).map fun pb ↦ vertexLinEntry (p, pb))
      (encPair encEncodedEOGrid encUnary) (encList encQuadForm) :=
    mapWithInput computableInPolyTime_vertexPivotBasis computableInPolyTime_vertexLinEntry
  exact h.of_enc_eq fun _ ↦
    congrArg (encList encQuadForm) (by unfold vertexLinQuads vertexLinEntry; rfl)

private def vertexCrossEntry (r : ((EncodedEOGrid × ℕ) × ℕ) × ℕ) : QuadForm :=
  let G := r.1.1.1; let v := r.1.1.2; let S := G.2.2.getD v []; let head := S.headD ([], (0, 0))
  let pivots := vertexPivotBasis G v; let pbt := pivots.getD r.1.2 (0, [])
  let pbs := pivots.getD r.2 (0, [])
  let eft := portEdge G v pbt.1; let efs := portEdge G v pbs.1
  let wt := lookupSupportWeight S (xorBits head.1 pbt.2)
  let ws := lookupSupportWeight S (xorBits head.1 pbs.2)
  let wts := lookupSupportWeight S (xorBits (xorBits head.1 pbt.2) pbs.2)
  if isNegOneGaussRat (grDiv (grMul wts head.2) (grMul wt ws)) then
    edgeCrossQuadForm G.2.1.length (head.1.getD pbt.1 false ^^ eft.2) eft.1
      (head.1.getD pbs.1 false ^^ efs.2) efs.1
  else zeroQuadForm G.2.1.length

private lemma computableInPolyTime_vertexCrossEntry :
    ComputableInPolyTime vertexCrossEntry
      (encPair (encPair (encPair encEncodedEOGrid encUnary) encUnary) encUnary) encQuadForm := by
  let encVt := encPair (encPair encEncodedEOGrid encUnary) encUnary
  have hVt := fst encVt encUnary; have hs := snd encVt encUnary
  have hp := hVt.fst'; have ht := hVt.snd'
  have hm := (length_list encEdgePort).comp hp.fst'.snd'.fst'
  have hS := listGetDWithInput hp.fst'.snd'.snd' hp.snd' []
  have hhead := listHeadDWithInput hS (const ([], (0, 0)))
  have hα := hhead.fst'; have hw0 := hhead.snd'
  have hpivs := computableInPolyTime_vertexPivotBasis.comp hp
  have hpbt := listGetDWithInput hpivs ht (0, []); have hpbs := listGetDWithInput hpivs hs (0, [])
  have heft := computableInPolyTime_portEdge.comp (hp.prod hpbt.fst')
  have hefs := computableInPolyTime_portEdge.comp (hp.prod hpbs.fst')
  have hxort := computableInPolyTime_xorBits.comp (hα.prod hpbt.snd')
  have hwt := computableInPolyTime_lookupSupportWeight.comp (hS.prod hxort)
  have hws := computableInPolyTime_lookupSupportWeight.comp
    (hS.prod (computableInPolyTime_xorBits.comp (hα.prod hpbs.snd')))
  have hwts := computableInPolyTime_lookupSupportWeight.comp
    (hS.prod (computableInPolyTime_xorBits.comp (hxort.prod hpbs.snd')))
  have hcond := computableInPolyTime_isNegOneGaussRat.comp (computableInPolyTime_grDiv.comp
    ((computableInPolyTime_grMul.comp (hwts.prod hw0)).prod
      (computableInPolyTime_grMul.comp (hwt.prod hws))))
  have hbx : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 ^^ q.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hrt := hbx.comp ((bitsGetDWithInput hα hpbt.fst' false).prod heft.snd')
  have hrs := hbx.comp ((bitsGetDWithInput hα hpbs.fst' false).prod hefs.snd')
  have hcross := computableInPolyTime_edgeCrossQuadForm.comp
    (((hm.prod hrt).prod heft.fst').prod (hrs.prod hefs.fst'))
  exact (hcond.ite' hcross (computableInPolyTime_zeroQuadForm.comp hm)).of_enc_eq fun _ ↦
    congrArg encQuadForm (by unfold vertexCrossEntry; rfl)

private lemma computableInPolyTime_vertexCrossQuads :
    ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦ vertexCrossQuads p.1 p.2)
      (encPair encEncodedEOGrid encUnary) (encList encQuadForm) := by
  let encV := encPair encEncodedEOGrid encUnary
  have hk := (length_list (encPair encUnary encBits)).comp computableInPolyTime_vertexPivotBasis
  have hflat : ComputableInPolyTime (fun p : EncodedEOGrid × ℕ ↦
      (List.range (vertexPivotBasis p.1 p.2).length).flatMap fun t ↦
        ((List.range (vertexPivotBasis p.1 p.2).length).filter fun s ↦ decide (t < s)).map fun s ↦
          vertexCrossEntry ((p, t), s)) encV (encList encQuadForm) := by
    apply flatMapWithInput (range.comp hk)
    have hfilt : ComputableInPolyTime (fun q : (EncodedEOGrid × ℕ) × ℕ ↦
        (List.range (vertexPivotBasis q.1.1 q.1.2).length).filter fun s ↦ decide (q.2 < s))
        (encPair encV encUnary) (encList encUnary) := by
      apply filterWithInput (range.comp (hk.comp (fst encV encUnary)))
      exact unary_lt.comp (((snd encV encUnary).comp (fst (encPair encV encUnary) encUnary)).prod
        (snd (encPair encV encUnary) encUnary))
    exact mapWithInput hfilt computableInPolyTime_vertexCrossEntry
  exact hflat.of_enc_eq fun _ ↦
    congrArg (encList encQuadForm) (by unfold vertexCrossQuads vertexCrossEntry; rfl)

/-- **Theorem 2.12 (polynomial-time computability for `𝒜`)**: `evalClassA` runs in polynomial time
on plain multi-tape Turing machines. -/
theorem computableInPolyTime_evalClassA :
    ComputableInPolyTime evalClassA encEncodedEOGrid encGaussRat := by
  have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := by fun_prop
  have hne : ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range G.1.1).all fun v ↦ !(G.2.2.getD v []).isEmpty) encEncodedEOGrid encBool := by
    apply allWithInput (range.comp (fst _ _).fst')
    exact hnot.comp ((listIsEmpty' (encPair encBits encGaussRat)).comp
      (listGetDWithInput (fst encEncodedEOGrid encUnary).snd'.snd' (snd _ _) []))
  have hm := (length_list encEdgePort).comp
    (snd (encPair encUnary (encList encUnary))
      (encPair (encList encEdgePort) (encList encEncodedSupport))).fst'
  have hbaseList : ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range G.1.1).map fun v ↦ ((G.2.2.getD v []).headD ([], (0, 0))).2)
      encEncodedEOGrid (encList encGaussRat) := by
    apply mapWithInput (range.comp (fst _ _).fst')
    exact (listHeadDWithInput
      (listGetDWithInput (fst encEncodedEOGrid encUnary).snd'.snd' (snd _ _) [])
      (const ([], (0, 0)))).snd'
  have hrows := flatMapWithInput (range.comp (fst _ _).fst') computableInPolyTime_vertexAffineRows
  have hlin := flatMapWithInput (range.comp (fst _ _).fst') computableInPolyTime_vertexLinQuads
  have hcross := flatMapWithInput (range.comp (fst _ _).fst') computableInPolyTime_vertexCrossQuads
  have hq := computableInPolyTime_quadSum.comp
    (hm.prod ((listAppend encQuadForm).comp (hlin.prod hcross)))
  have hprod := computableInPolyTime_grMul.comp
    ((computableInPolyTime_grProd.comp hbaseList).prod
      (computableInPolyTime_grOfInt.comp
        (computableInPolyTime_qgsEval.comp (hm.prod (hrows.prod hq)))))
  exact (hne.ite' hprod (const (encOut := encGaussRat) (0, 0))).of_enc_eq fun _ ↦
    congrArg encGaussRat (by unfold evalClassA; rfl)

end PolyTimeEvalClassA

end Papers.arxiv_2607_27961
