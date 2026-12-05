module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.EncodedInstances
public import Papers.arxiv_2603_24492.PolyArithmetic
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
public import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit-stack recursion scheme for Algorithm 1 (`ComputeP`)

This file implements Algorithm 1 (`ComputeP`, `main.tex:568-594`) as an explicit-stack recursion
scheme (`Cslib.Algorithms.StackRecursion.Scheme`) over truncated 4-variate integer polynomials
(`PolyArithmetic.lean`), compiles it to a native multi-tape Turing machine certificate via
`Cslib.Algorithms.StackRecursion.Scheme.certificate`, multiplies across roots of the elimination
forest via `Cslib.GenericRAM.IndexFold.certificate_factorTimePolySpace_of_polyBounded`, and proves
**Theorem `theorem:algorithm:wdpm`** (`main.tex:601-604`):

* Given a graph `G = (V, E)`, polynomially bounded edge weights `w : E → {0, ..., N}`, values
  `W, ℓ ∈ ℕ`, and an elimination forest `T` of depth `τ`, the count `|ℳ_{W, ℓ}|` of ordered pairs
  of consistent matchings of cardinality `ℓ / 2` each and total edge weight `W` can be computed
  deterministically in time `4 ^ τ · poly(|input|)` and polynomial space `poly(|input|)`.

## Main definitions

* `Papers.arxiv_2603_24492.ComputePCtx`, `NodeX`, `ComputePAcc`, `initBranchPoly`,
  `computePScheme`: explicit-stack recursion scheme for Algorithm 1 (`ComputeP`).
* `Papers.arxiv_2603_24492.wdpmAlgo`, `wdpmCertificate`: deterministic forest-level algorithm
  and native Turing-machine certificate for `|ℳ_{W, ℓ}|`.

## Main results

* `Papers.arxiv_2603_24492.eval_computePScheme`: exact `Scheme.Eval` derivation proving
  semantic agreement with `polyP`, node count `∑_{w ∈ tree[v]} 4 ^ (dist(w) - dist(v))`, and
  stack depth at most `τ`.
* `Papers.arxiv_2603_24492.wdpmCertificate_factorTimePolySpace`: factored `4 ^ τ` time and
  polynomial space certificate for `wdpmAlgo`, reused in `MonteCarlo.lean`.
* `Papers.arxiv_2603_24492.theorem_algorithm_wdpm`: **Theorem `theorem:algorithm:wdpm`**
  (`main.tex:601-604`).
-/

public section

namespace Papers.arxiv_2603_24492

open Cslib.Algorithms.StackRecursion Cslib.Complexity Cslib.GenericRAM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- File-local decidable adjacency instance for `UGraphInstance.graph`. -/
local instance instDecidableRelUGraph (G : UGraphInstance) : DecidableRel G.graph.Adj :=
  ugraphDecidableAdj G

/-! ### Bitmask representation of subsets `J ⊆ V⁺` -/

/-- Update a length-`2 * n` Boolean mask `Jbits` by inserting the `jIdx`-th subset of
`{Sum.inl v, Sum.inr v}` (`0 ↦ ∅`, `1 ↦ {inl v}`, `2 ↦ {inr v}`, `3 ↦ {inl v, inr v}`). -/
@[expose]
def maskSet (n : ℕ) (Jbits : List Bool) (v jIdx : ℕ) : List Bool :=
  let addL := (jIdx == 1) || (jIdx == 3)
  let addR := (jIdx == 2) || (jIdx == 3)
  (List.range (2 * n)).map fun i =>
    if i == 2 * v then Jbits.getD i false || addL
    else if i == 2 * v + 1 then Jbits.getD i false || addR
    else Jbits.getD i false

/-- Boolean membership test for `maskToFinset`. -/
@[expose]
def maskMemBool {n : ℕ} (Jbits : List Bool) : Fin n ⊕ Fin n → Bool
  | Sum.inl u => Jbits.getD (2 * u.1) false
  | Sum.inr u => Jbits.getD (2 * u.1 + 1) false

/-- Interpret a Boolean mask `Jbits` as a subset of `Fin n ⊕ Fin n`. -/
def maskToFinset (n : ℕ) (Jbits : List Bool) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.filter fun x => maskMemBool Jbits x = true

/-- The `jIdx`-th subset of `{Sum.inl v, Sum.inr v}` (`0..3`). -/
def branchFinset {n : ℕ} (v : Fin n) : ℕ → Finset (Fin n ⊕ Fin n)
  | 0 => ∅
  | 1 => {Sum.inl v}
  | 2 => {Sum.inr v}
  | _ => {Sum.inl v, Sum.inr v}

theorem maskSet_length (n : ℕ) (Jbits : List Bool) (v jIdx : ℕ) :
    (maskSet n Jbits v jIdx).length = 2 * n := by
  simp [maskSet]

theorem mem_maskToFinset_inl {n : ℕ} {Jbits : List Bool} {u : Fin n} :
    Sum.inl u ∈ maskToFinset n Jbits ↔ Jbits.getD (2 * u.1) false = true := by
  simp [maskToFinset, maskMemBool]

theorem mem_maskToFinset_inr {n : ℕ} {Jbits : List Bool} {u : Fin n} :
    Sum.inr u ∈ maskToFinset n Jbits ↔ Jbits.getD (2 * u.1 + 1) false = true := by
  simp [maskToFinset, maskMemBool]

theorem maskToFinset_replicate_false (n : ℕ) :
    maskToFinset n (List.replicate (2 * n) false) = ∅ := by
  ext x
  cases x with
  | inl u =>
    rw [mem_maskToFinset_inl, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)]
    simp
  | inr u =>
    rw [mem_maskToFinset_inr, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)]
    simp

theorem maskToFinset_maskSet {n : ℕ} (Jbits : List Bool) (v : Fin n) {jIdx : ℕ} (hj : jIdx < 4) :
    maskToFinset n (maskSet n Jbits v.1 jIdx) = maskToFinset n Jbits ∪ branchFinset v jIdx := by
  ext x
  cases x with
  | inl u =>
    rw [mem_maskToFinset_inl, Finset.mem_union, mem_maskToFinset_inl]
    dsimp only [maskSet]
    have hlt : 2 * u.1 < (List.map (fun i =>
        if (i == 2 * v.1) then Jbits.getD i false || ((jIdx == 1) || (jIdx == 3))
        else if (i == 2 * v.1 + 1) then Jbits.getD i false || ((jIdx == 2) || (jIdx == 3))
        else Jbits.getD i false) (List.range (2 * n))).length := by
      rw [List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_map, List.getElem_range]
    have hne : (2 * u.1 == 2 * v.1 + 1) = false := by simp; omega
    by_cases huv : u = v
    · subst huv
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true]
      interval_cases jIdx <;> simp [branchFinset]
    · have hne2 : (2 * u.1 == 2 * v.1) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; exact huv (Fin.ext (by omega))
      simp only [hne2, hne, Bool.false_eq_true, ↓reduceIte]
      interval_cases jIdx <;> simp [branchFinset, huv]
  | inr u =>
    rw [mem_maskToFinset_inr, Finset.mem_union, mem_maskToFinset_inr]
    dsimp only [maskSet]
    have hlt : 2 * u.1 + 1 < (List.map (fun i =>
        if (i == 2 * v.1) then Jbits.getD i false || ((jIdx == 1) || (jIdx == 3))
        else if (i == 2 * v.1 + 1) then Jbits.getD i false || ((jIdx == 2) || (jIdx == 3))
        else Jbits.getD i false) (List.range (2 * n))).length := by
      rw [List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_map, List.getElem_range]
    have hne : (2 * u.1 + 1 == 2 * v.1) = false := by simp; omega
    by_cases huv : u = v
    · subst huv
      simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
      interval_cases jIdx <;> simp [branchFinset]
    · have hne2 : (2 * u.1 + 1 == 2 * v.1 + 1) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; exact huv (Fin.ext (by omega))
      simp only [hne, hne2, Bool.false_eq_true, ↓reduceIte]
      interval_cases jIdx <;> simp [branchFinset, huv]

theorem branchFinset_subset_doubleVerts {n : ℕ} (v : Fin n) (jIdx : ℕ) :
    branchFinset v jIdx ⊆ doubleVerts {v} := by
  rw [doubleVerts_singleton]
  rcases jIdx with _ | _ | _ | _ <;> simp [branchFinset]

theorem powerset_doubleVerts_singleton_sum {n : ℕ} {α : Type*} [AddCommMonoid α]
    (v : Fin n) (F : Finset (Fin n ⊕ Fin n) → α) :
    ∑ Jv ∈ (doubleVerts {v}).powerset, F Jv =
      F (branchFinset v 0) + F (branchFinset v 1) + F (branchFinset v 2) +
        F (branchFinset v 3) := by
  rw [doubleVerts_singleton]
  have hps : ({Sum.inr v} : Finset (Fin n ⊕ Fin n)).powerset = {∅, {Sum.inr v}} := by
    ext s; simp [Finset.subset_singleton_iff]
  rw [Finset.powerset_insert, hps]
  simp only [Finset.image_insert, Finset.image_singleton]
  have hsing : insert (Sum.inl v) (∅ : Finset (Fin n ⊕ Fin n)) = {Sum.inl v} := rfl
  rw [hsing, Finset.sum_union]
  · rw [Finset.sum_pair (by simp : (∅ : Finset (Fin n ⊕ Fin n)) ≠ {Sum.inr v}),
      Finset.sum_pair (by
        intro h
        have hm := Finset.ext_iff.mp h (Sum.inr v)
        simp at hm)]
    simp only [branchFinset]
    abel_nf
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
    rcases hs1 with rfl | rfl <;> rcases hs2 with h | h <;>
      · have hm := Finset.ext_iff.mp h (Sum.inl v)
        simp at hm

theorem maskSet_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × ℕ) => maskSet q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary (encList encBool)) (encPair encUnary encUnary))
      (encList encBool) := by
  unfold maskSet
  let enc := encPair (encPair encUnary (encList encBool)) (encPair encUnary encUnary)
  have h2n : ComputableInPolyTime (fun q : (ℕ × List Bool) × (ℕ × ℕ) => 2 * q.1.1) enc encUnary :=
    unary_mul.comp ((const 2).prod (fst _ _).fst')
  apply mapWithInput (range.comp h2n)
  let enc2 := encPair enc encUnary
  have hq : ComputableInPolyTime (fun r : ((ℕ × List Bool) × (ℕ × ℕ)) × ℕ => r.1) enc2 enc :=
    fst _ _
  have hi : ComputableInPolyTime (fun r : ((ℕ × List Bool) × (ℕ × ℕ)) × ℕ => r.2) enc2 encUnary :=
    snd _ _
  have hJ := hq.fst'.snd'
  have hv := hq.snd'.fst'
  have hj := hq.snd'.snd'
  have haddL := bool_or' (unary_beq hj (const 1)) (unary_beq hj (const 3))
  have haddR := bool_or' (unary_beq hj (const 2)) (unary_beq hj (const 3))
  have h2v := unary_mul.comp ((const 2).prod hv)
  have h2v1 := unary_add.comp (h2v.prod (const 1))
  have hget := listGetDWithInput hJ hi false
  exact (unary_beq hi h2v).ite' (bool_or' hget haddL)
    ((unary_beq hi h2v1).ite' (bool_or' hget haddR) hget)

/-! ### Algorithm 1 (`ComputeP`) context, branch initialization, and recursion scheme -/

/-- Read-only instance context carried inside each `ComputeP` recursion node:
`((ef, weights), D)`. -/
abbrev ComputePCtx := (ElimForestInput × List ℕ) × PolyDims

/-- Encoding of `ComputePCtx`. -/
abbrev encComputePCtx : ComputePCtx ↪ List Bool :=
  encPair (encPair encElimForestInput (encList encNat)) encPolyDims

/-- Recursion node `(ctx, (v, Jbits))` of Algorithm 1 (`ComputeP`). -/
abbrev NodeX := ComputePCtx × (ℕ × List Bool)

/-- Encoding of `NodeX`. -/
abbrev encNodeX : NodeX ↪ List Bool :=
  encPair encComputePCtx (encPair encUnary (encList encBool))

/-- Explicit-stack call accumulator `((jIdx, cIdx), (sumPoly, prodPoly))`. -/
abbrev ComputePAcc := (ℕ × ℕ) × (List ℤ × List ℤ)

/-- Encoding of `ComputePAcc`. -/
abbrev encComputePAcc : ComputePAcc ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair (encList encIntBin) (encList encIntBin))

/-- The encoded elimination forest fits inside the encoded `ComputePCtx`. -/
theorem length_encElimForestInput_le_encComputePCtx (ctx : ComputePCtx) :
    (encElimForestInput ctx.1.1).length ≤ (encComputePCtx ctx).length := by
  simp only [encComputePCtx, length_encPair]
  omega

/-- The encoded degree bounds fit inside the encoded `ComputePCtx`. -/
theorem length_encPolyDims_le_encComputePCtx (ctx : ComputePCtx) :
    (encPolyDims ctx.2).length ≤ (encComputePCtx ctx).length := by
  simp only [encComputePCtx, length_encPair]
  omega

/-- Exact bit-length of `encNodeX x`. -/
theorem length_encNodeX (x : NodeX) :
    (encNodeX x).length =
      2 * (encComputePCtx x.1).length + 1 + (2 * x.2.1 + 1 + (encList encBool x.2.2).length) := by
  rw [encNodeX, length_encPair x, length_encPair x.2, encUnary_apply, List.length_replicate]

/-- Exact bit-length of `encComputePAcc a`. -/
theorem length_encComputePAcc (a : ComputePAcc) :
    (encComputePAcc a).length =
      2 * (2 * a.1.1 + 1 + a.1.2) + 1 +
        (2 * (encList encIntBin a.2.1).length + 1 + (encList encIntBin a.2.2).length) := by
  rw [encComputePAcc, length_encPair a, length_encPair a.1, length_encPair a.2, encUnary_apply,
    encUnary_apply, List.length_replicate, List.length_replicate]

/-- One back-edge factor multiplication step inside `initBranchPoly`. -/
@[expose]
def backEdgeStep (ctx : ComputePCtx) (v : ℕ) (J'bits : List Bool) (p : List ℤ) (u : ℕ) :
    List ℤ :=
  let ef := ctx.1.1
  let weights := ctx.1.2
  let D := ctx.2
  let cX := !(J'bits.getD (2 * u) false || J'bits.getD (2 * v) false)
  let cY := !(J'bits.getD (2 * u + 1) false || J'bits.getD (2 * v + 1) false)
  let weCap := min (D.2.2 + 1) (rawEdgeWeight ef.graph.n weights u v)
  polyMulBackEdge D cX cY weCap p

/-- Initialize `summand` for branch `jIdx ∈ {0, 1, 2, 3}` in Algorithm 1 (`main.tex:574-582`):
computes `(-1)^|Jv| · vertexFactor Jv · ∏_{e ∈ backEdges(v)} backEdgeFactor w (J ∪ Jv) e`. -/
@[expose]
def initBranchPoly (x : NodeX) (jIdx : ℕ) : List ℤ :=
  let ctx := x.1
  let ef := ctx.1.1
  let D := ctx.2
  let v := x.2.1
  let J'bits := maskSet ef.graph.n x.2.2 v jIdx
  let p0 := polyOne D
  let p1 := if (jIdx == 1) || (jIdx == 2) then polyNeg D p0 else p0
  let p2 := if jIdx == 0 then polyMulOneAddZ D p1 else p1
  (backNeighbors ef v).foldl (backEdgeStep ctx v J'bits) p2

theorem initBranchPoly_length (x : NodeX) (jIdx : ℕ) :
    (initBranchPoly x jIdx).length = dimsSize x.1.2 := by
  have hfold : ∀ (l : List ℕ) (p : List ℤ), p.length = dimsSize x.1.2 →
      (l.foldl (backEdgeStep x.1 x.2.1 (maskSet x.1.1.1.graph.n x.2.2 x.2.1 jIdx)) p).length =
        dimsSize x.1.2 := by
    intro l
    induction l with
    | nil => intro p hp; exact hp
    | cons u l ih =>
      intro p _
      exact ih _ (length_polyOfFn _ _)
  unfold initBranchPoly
  apply hfold
  split_ifs <;> exact length_polyOfFn _ _

theorem initBranchPoly_polyBoundedBits (x : NodeX) (jIdx : ℕ) :
    PolyBoundedBits (initBranchPoly x jIdx) (2 + 2 * x.1.1.1.graph.n) := by
  have hfold : ∀ (l : List ℕ) (p : List ℤ) (B : ℕ), PolyBoundedBits p B →
      PolyBoundedBits
        (l.foldl (backEdgeStep x.1 x.2.1 (maskSet x.1.1.1.graph.n x.2.2 x.2.1 jIdx)) p)
        (B + 2 * l.length) := by
    intro l
    induction l with
    | nil => intro p B hp; simpa using hp
    | cons u l ih =>
      intro p B hp
      simp only [List.foldl_cons, List.length_cons]
      have h1 : PolyBoundedBits
          (backEdgeStep x.1 x.2.1 (maskSet x.1.1.1.graph.n x.2.2 x.2.1 jIdx) p u) (B + 2) :=
        polyBoundedBits_mulBackEdge _ _ _ hp
      exact polyBoundedBits_mono (ih _ (B + 2) h1) (by omega)
  have hp2 : PolyBoundedBits
      (let p0 := polyOne x.1.2
       let p1 := if (jIdx == 1) || (jIdx == 2) then polyNeg x.1.2 p0 else p0
       if jIdx == 0 then polyMulOneAddZ x.1.2 p1 else p1) 2 := by
    have h0 : PolyBoundedBits (polyOne x.1.2) 1 := polyBoundedBits_one _
    have h1 : PolyBoundedBits
        (if (jIdx == 1) || (jIdx == 2) then
          polyNeg x.1.2 (polyOne x.1.2)
        else polyOne x.1.2) 1 := by
      split_ifs
      · exact polyBoundedBits_neg h0
      · exact h0
    dsimp only
    by_cases hj0 : (jIdx == 0) = true
    · rw [ite_eq_left hj0]
      exact polyBoundedBits_mulOneAddZ h1
    · rw [ite_eq_right hj0]
      exact polyBoundedBits_mono h1 (by omega)
  exact polyBoundedBits_mono (hfold _ _ 2 hp2)
    (by have := backNeighbors_length_le x.1.1.1 x.2.1; omega)

/-- Exact semantic agreement of `initBranchPoly` with the `jIdx`-th branch factor of
Lemma `lemma:pfromq`. -/
theorem initBranchPoly_polyAgrees {ctx : ComputePCtx} (hef : ctx.1.1.IsValid)
    (v : Fin ctx.1.1.graph.n) (Jbits : List Bool) {jIdx : ℕ} (hj : jIdx < 4) :
    let ef := ctx.1.1
    let T := ef.elimForest hef
    let w : Sym2 (Fin ef.graph.n) → ℕ :=
      Sym2.lift ⟨fun a b => rawEdgeWeight ef.graph.n ctx.1.2 a.1 b.1,
        fun a b => rawEdgeWeight_comm ef.graph.n ctx.1.2 a.1 b.1⟩
    let J := maskToFinset ef.graph.n Jbits
    let Jv := branchFinset v jIdx
    PolyAgrees ctx.2 (initBranchPoly (ctx, (v.1, Jbits)) jIdx)
      (MvPolynomial.C ((-1 : ℤ) ^ Jv.card) * vertexFactor Jv *
        ∏ e ∈ T.backEdges v, backEdgeFactor w (J ∪ Jv) e) := by
  intro ef T w J Jv
  set J'bits := maskSet ef.graph.n Jbits v.1 jIdx
  have hJ' : maskToFinset ef.graph.n J'bits = J ∪ Jv :=
    maskToFinset_maskSet Jbits v hj
  have hp2 : PolyAgrees ctx.2
      (let p0 := polyOne ctx.2
       let p1 := if (jIdx == 1) || (jIdx == 2) then polyNeg ctx.2 p0 else p0
       if jIdx == 0 then polyMulOneAddZ ctx.2 p1 else p1)
      (MvPolynomial.C ((-1 : ℤ) ^ Jv.card) * vertexFactor Jv) := by
    have h0 := polyAgrees_one ctx.2
    dsimp only [Jv]
    interval_cases jIdx
    · have hJv : branchFinset v 0 = ∅ := rfl
      simpa [hJv, vertexFactor_empty, one_mul] using polyAgrees_mulOneAddZ h0
    · have hJv : branchFinset v 1 = {Sum.inl v} := rfl
      simpa [hJv, vertexFactor_of_ne_empty (Finset.singleton_ne_empty _)] using polyAgrees_neg h0
    · have hJv : branchFinset v 2 = {Sum.inr v} := rfl
      simpa [hJv, vertexFactor_of_ne_empty (Finset.singleton_ne_empty _)] using polyAgrees_neg h0
    · have hJv : branchFinset v 3 = {Sum.inl v, Sum.inr v} := rfl
      have hcard : (branchFinset v 3).card = 2 := by simp [hJv]
      have hne : branchFinset v 3 ≠ ∅ := by simp [hJv]
      simpa [hcard, vertexFactor_of_ne_empty hne] using h0
  have hfold : ∀ (l : List ℕ) (hl : ∀ u ∈ l, u < ef.graph.n)
      (p : List ℤ) (P : MvPolynomial (Fin 4) ℤ), PolyAgrees ctx.2 p P →
      PolyAgrees ctx.2 (l.foldl (backEdgeStep ctx v.1 J'bits) p)
        (P * (l.map fun u =>
          if hu : u < ef.graph.n then backEdgeFactor w (J ∪ Jv) s(⟨u, hu⟩, v) else 1).prod) := by
    intro l
    induction l with
    | nil => intro _ p P hp; simpa using hp
    | cons u l ih =>
      intro hl p P hp
      have hu : u < ef.graph.n := hl u (List.mem_cons_self ..)
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, hu, ↓reduceDIte]
      have hstep : PolyAgrees ctx.2 (backEdgeStep ctx v.1 J'bits p u)
          (P * backEdgeFactor w (J ∪ Jv) s(⟨u, hu⟩, v)) := by
        unfold backEdgeStep
        dsimp only
        rw [backEdgeFactor_mk w (J ∪ Jv) ⟨u, hu⟩ v]
        have hX : (!(J'bits.getD (2 * u) false || J'bits.getD (2 * v.1) false)) =
            (decide (Sum.inl ⟨u, hu⟩ ∉ J ∪ Jv) && decide (Sum.inl v ∉ J ∪ Jv)) := by
          rw [← hJ']
          simp only [mem_maskToFinset_inl]
          cases J'bits.getD (2 * u) false <;> cases J'bits.getD (2 * v.1) false <;> rfl
        have hY : (!(J'bits.getD (2 * u + 1) false || J'bits.getD (2 * v.1 + 1) false)) =
            (decide (Sum.inr ⟨u, hu⟩ ∉ J ∪ Jv) && decide (Sum.inr v ∉ J ∪ Jv)) := by
          rw [← hJ']
          simp only [mem_maskToFinset_inr]
          cases J'bits.getD (2 * u + 1) false <;> cases J'bits.getD (2 * v.1 + 1) false <;> rfl
        have hwe : w s(⟨u, hu⟩, v) = rawEdgeWeight ef.graph.n ctx.1.2 u v.1 := rfl
        rw [hX, hY, hwe, Nat.min_comm]
        exact polyAgrees_mulBackEdge_of_cap _ _ _ hp
      have hrec := ih (fun u' hu' => hl u' (List.mem_cons_of_mem _ hu')) _ _ hstep
      simpa only [mul_assoc] using hrec
  have hbn_lt : ∀ u ∈ backNeighbors ef v.1, u < ef.graph.n := fun u hu =>
    ((mem_backNeighbors_iff hef v u).mp hu).1
  have hprod_eq :
      ((backNeighbors ef v.1).map fun u =>
        if hu : u < ef.graph.n then backEdgeFactor w (J ∪ Jv) s(⟨u, hu⟩, v) else 1).prod =
        ∏ e ∈ T.backEdges v, backEdgeFactor w (J ∪ Jv) e := by
    rw [← List.prod_toFinset _ (backNeighbors_nodup ef v.1)]
    refine Finset.prod_bij
      (fun u hu => s(⟨u, hbn_lt u (List.mem_toFinset.mp hu)⟩, v))
      ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨hult, hadj, htail⟩ := (mem_backNeighbors_iff hef v u).mp (List.mem_toFinset.mp hu)
      rw [EliminationForest.mem_backEdges]
      exact ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_right _ _,
        ⟨⟨u, hult⟩, htail, rfl⟩⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (mem_backNeighbors_iff hef v u₁).mp (List.mem_toFinset.mp hu₁)
      have h2 := (mem_backNeighbors_iff hef v u₂).mp (List.mem_toFinset.mp hu₂)
      rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩
      · exact congrArg Fin.val hl
      · exfalso
        exact (T.mem_tailOpen.mp h1.2.2).1 hl
    · intro e he
      rw [EliminationForest.mem_backEdges] at he
      obtain ⟨heG, _, ⟨u, huTail, rfl⟩⟩ := he
      have hadj : ef.graph.graph.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      refine ⟨u.1, List.mem_toFinset.mpr ((mem_backNeighbors_iff hef v u.1).mpr
        ⟨u.isLt, hadj, huTail⟩), rfl⟩
    · intro u hu
      have hult := hbn_lt u (List.mem_toFinset.mp hu)
      simp [hult]
  unfold initBranchPoly
  rw [← hprod_eq]
  exact hfold (backNeighbors ef v.1) hbn_lt _ _ hp2

theorem backEdgeStep_polyTime :
    ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ =>
        backEdgeStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encComputePCtx encUnary) (encList encBool))
        (encList encIntBin)) encUnary)
      (encList encIntBin) := by
  let encP := encPair (encPair encComputePCtx encUnary) (encList encBool)
  let enc := encPair (encPair encP (encList encIntBin)) encUnary
  have h1 : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.1) enc encP :=
    (fst (encPair encP (encList encIntBin)) encUnary).fst'
  have hp : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.2) enc (encList encIntBin) :=
    (fst (encPair encP (encList encIntBin)) encUnary).snd'
  have hu : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.2) enc encUnary :=
    snd (encPair encP (encList encIntBin)) encUnary
  have hctx : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.1.1.1) enc encComputePCtx :=
    h1.fst'.fst'
  have hv : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.1.1.2) enc encUnary :=
    h1.fst'.snd'
  have hJ' : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.1.2) enc (encList encBool) :=
    h1.snd'
  have hef : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.1.1.1.1.1)
      enc encElimForestInput :=
    hctx.fst'.fst'
  have hw : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.1.1.1.1.2)
      enc (encList encNat) :=
    hctx.fst'.snd'
  have hD : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.1.1.1.2) enc encPolyDims :=
    hctx.snd'
  have hn : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.1.1.1.1.1.graph.n)
      enc encUnary :=
    ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
  have h2u : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => 2 * q.2) enc encUnary :=
    unary_mul.comp ((const 2).prod hu)
  have h2v : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => 2 * q.1.1.1.2) enc encUnary :=
    unary_mul.comp ((const 2).prod hv)
  have h2u1 : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => 2 * q.2 + 1) enc encUnary :=
    unary_add.comp (h2u.prod (const 1))
  have h2v1 : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => 2 * q.1.1.1.2 + 1) enc encUnary :=
    unary_add.comp (h2v.prod (const 1))
  have hcX : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ =>
        !(q.1.1.2.getD (2 * q.2) false || q.1.1.2.getD (2 * q.1.1.1.2) false)) enc encBool :=
    bool_not.comp (bool_or' (listGetDWithInput hJ' h2u false) (listGetDWithInput hJ' h2v false))
  have hcY : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ =>
        !(q.1.1.2.getD (2 * q.2 + 1) false || q.1.1.2.getD (2 * q.1.1.1.2 + 1) false))
      enc encBool :=
    bool_not.comp (bool_or' (listGetDWithInput hJ' h2u1 false) (listGetDWithInput hJ' h2v1 false))
  have hweRaw : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ =>
        rawEdgeWeight q.1.1.1.1.1.1.graph.n q.1.1.1.1.1.2 q.2 q.1.1.1.2) enc encNat :=
    rawEdgeWeight_polyTime.comp ((hn.prod hw).prod (hu.prod hv))
  have hdW1 : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ => q.1.1.1.1.2.2.2 + 1)
      enc encUnary :=
    unary_add.comp (hD.snd'.snd'.prod (const 1))
  have hweCap : ComputableInPolyTime
      (fun q : (((ComputePCtx × ℕ) × List Bool) × List ℤ) × ℕ =>
        min (q.1.1.1.1.2.2.2 + 1)
          (rawEdgeWeight q.1.1.1.1.1.1.graph.n q.1.1.1.1.1.2 q.2 q.1.1.1.2)) enc encUnary :=
    binary_min_unary' hdW1 hweRaw
  exact (polyMulBackEdge_polyTime.comp (((hD.prod (hcX.prod hcY)).prod hweCap).prod hp)).of_enc_eq
    fun _ => rfl

theorem initBranchPoly_polyTime :
    ComputableInPolyTime (fun q : NodeX × ℕ => initBranchPoly q.1 q.2)
      (encPair encNodeX encUnary) (encList encIntBin) := by
  let enc := encPair encNodeX encUnary
  have hx : ComputableInPolyTime (fun q : NodeX × ℕ => q.1) enc encNodeX := fst _ _
  have hj : ComputableInPolyTime (fun q : NodeX × ℕ => q.2) enc encUnary := snd _ _
  have hctx := hx.fst'
  have hef := hctx.fst'.fst'
  have hD := hctx.snd'
  have hv := hx.snd'.fst'
  have hJ := hx.snd'.snd'
  have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
  have hJ' := maskSet_polyTime.comp ((hn.prod hJ).prod (hv.prod hj))
  have hp0 := polyOne_polyTime.comp hD
  have hnegCond := bool_or' (unary_beq hj (const 1)) (unary_beq hj (const 2))
  have hp1 := hnegCond.ite' (polyNeg_polyTime.comp (hD.prod hp0)) hp0
  have hp2 := (unary_beq hj (const 0)).ite' (polyMulOneAddZ_polyTime.comp (hD.prod hp1)) hp1
  have hpar := (hctx.prod hv).prod hJ'
  have hlist := backNeighbors_polyTime.comp (hef.prod hv)
  have hdimsSize : ComputableInPolyTime (fun q : NodeX × ℕ => dimsSize q.1.1.2) enc encUnary := by
    have hd1 := unary_add.comp (hD.fst'.fst'.prod (const 1))
    have hd2 := unary_add.comp (hD.fst'.snd'.prod (const 1))
    have hd3 := unary_add.comp (hD.snd'.fst'.prod (const 1))
    have hd4 := unary_add.comp (hD.snd'.snd'.prod (const 1))
    exact unary_mul.comp ((unary_mul.comp ((unary_mul.comp (hd1.prod hd2)).prod hd3)).prod hd4)
  have hB : PolyBounded (fun q : NodeX × ℕ => (enc q).length)
      (fun q => dimsSize q.1.1.2 * (4 * q.1.1.1.1.graph.n + 7)) := by
    have hds : PolyBounded (fun q : NodeX × ℕ => (enc q).length)
        (fun q => dimsSize q.1.1.2) := by
      simpa [encUnary_apply] using hdimsSize.polyBounded_length
    have hnb : PolyBounded (fun q : NodeX × ℕ => (enc q).length)
        (fun q => q.1.1.1.1.graph.n) := by
      simpa [encUnary_apply] using hn.polyBounded_length
    exact hds.mul (((PolyBounded.const 4).mul hnb).add (.const 7))
  have hfold := foldlWith (encA := encUnary) (encL := encList encUnary)
    (encB := encList encIntBin)
    (encP := encPair (encPair encComputePCtx encUnary) (encList encBool))
    (encIn := enc)
    (par := fun q => ((q.1.1, q.1.2.1), maskSet q.1.1.1.1.graph.n q.1.2.2 q.1.2.1 q.2))
    (list := fun q => backNeighbors q.1.1.1.1 q.1.2.1)
    (init := fun q =>
      let p0 := polyOne q.1.1.2
      let p1 := if (q.2 == 1) || (q.2 == 2) then polyNeg q.1.1.2 p0 else p0
      if q.2 == 0 then polyMulOneAddZ q.1.1.2 p1 else p1)
    (step := fun par p u => backEdgeStep par.1.1 par.1.2 par.2 p u)
    hpar hlist hp2 backEdgeStep_polyTime hB
    (fun q i hi => by
      have htake_len : ((backNeighbors q.1.1.1.1 q.1.2.1).take i).length ≤ q.1.1.1.1.graph.n := by
        rw [List.length_take]
        exact (Nat.min_le_right _ _).trans (backNeighbors_length_le _ _)
      have hstep_len : ∀ (l : List ℕ) (p : List ℤ), p.length = dimsSize q.1.1.2 →
          (l.foldl (backEdgeStep q.1.1 q.1.2.1
            (maskSet q.1.1.1.1.graph.n q.1.2.2 q.1.2.1 q.2)) p).length = dimsSize q.1.1.2 := by
        intro l
        induction l with
        | nil => intro p hp; exact hp
        | cons _ l ih => intro p _; exact ih _ (length_polyOfFn _ _)
      have hstep_bits : ∀ (l : List ℕ) (p : List ℤ) (B : ℕ), PolyBoundedBits p B →
          PolyBoundedBits (l.foldl (backEdgeStep q.1.1 q.1.2.1
            (maskSet q.1.1.1.1.graph.n q.1.2.2 q.1.2.1 q.2)) p) (B + 2 * l.length) := by
        intro l
        induction l with
        | nil => intro p B hp; simpa using hp
        | cons u l ih =>
          intro p B hp
          simp only [List.foldl_cons, List.length_cons]
          exact polyBoundedBits_mono (ih _ (B + 2) (polyBoundedBits_mulBackEdge _ _ _ hp))
            (by omega)
      have hp2_len :
          (let p0 := polyOne q.1.1.2
           let p1 := if (q.2 == 1) || (q.2 == 2) then polyNeg q.1.1.2 p0 else p0
           if q.2 == 0 then polyMulOneAddZ q.1.1.2 p1 else p1).length = dimsSize q.1.1.2 := by
        dsimp only; split_ifs <;> exact length_polyOfFn _ _
      have hp2_bits : PolyBoundedBits
          (let p0 := polyOne q.1.1.2
           let p1 := if (q.2 == 1) || (q.2 == 2) then polyNeg q.1.1.2 p0 else p0
           if q.2 == 0 then polyMulOneAddZ q.1.1.2 p1 else p1) 2 := by
        have h0 := polyBoundedBits_one q.1.1.2
        have h1 : PolyBoundedBits
            (if (q.2 == 1) || (q.2 == 2) then polyNeg q.1.1.2 (polyOne q.1.1.2)
             else polyOne q.1.1.2) 1 := by
          split_ifs
          · exact polyBoundedBits_neg h0
          · exact h0
        dsimp only
        by_cases hj0 : (q.2 == 0) = true
        · rw [ite_eq_left hj0]
          exact polyBoundedBits_mulOneAddZ h1
        · rw [ite_eq_right hj0]
          exact polyBoundedBits_mono h1 (by omega)
      have hlen := hstep_len ((backNeighbors q.1.1.1.1 q.1.2.1).take i) _ hp2_len
      have hbits := polyBoundedBits_mono
        (hstep_bits ((backNeighbors q.1.1.1.1 q.1.2.1).take i) _ 2 hp2_bits)
        (by omega : 2 + 2 * ((backNeighbors q.1.1.1.1 q.1.2.1).take i).length ≤
          2 + 2 * q.1.1.1.1.graph.n)
      exact (length_encList_of_polyBoundedBits hlen hbits).trans (by
        have : 2 * (2 + 2 * q.1.1.1.1.graph.n) + 3 = 4 * q.1.1.1.1.graph.n + 7 := by ring
        rw [this]))
  exact hfold.of_enc_eq fun _ => rfl

/-- Explicit-stack recursion scheme implementing Algorithm 1 (`ComputeP`, `main.tex:568-594`). -/
@[expose]
def computePScheme : Scheme NodeX ComputePAcc (List ℤ) where
  isLeaf x := (childrenList x.1.1.1 x.2.1).isEmpty
  leaf x :=
    let D := x.1.2
    polyAdd D (polyAdd D (polyAdd D (initBranchPoly x 0) (initBranchPoly x 1))
      (initBranchPoly x 2)) (initBranchPoly x 3)
  start x := ((0, 0), (polyZero x.1.2, initBranchPoly x 0))
  next x a :=
    if decide (a.1.1 < 4) then
      let ch := childrenList x.1.1.1 x.2.1
      some (x.1, (ch.getD a.1.2 0, maskSet x.1.1.1.graph.n x.2.2 x.2.1 a.1.1))
    else none
  absorb x a y :=
    let D := x.1.2
    let ch := childrenList x.1.1.1 x.2.1
    let prod' := polyMul D a.2.2 y
    if decide (a.1.2 + 1 < ch.length) then
      ((a.1.1, a.1.2 + 1), (a.2.1, prod'))
    else
      let sum' := polyAdd D a.2.1 prod'
      if decide (a.1.1 + 1 < 4) then
        ((a.1.1 + 1, 0), (sum', initBranchPoly x (a.1.1 + 1)))
      else
        ((4, 0), (sum', polyZero D))
  finish _ a := a.2.1

/-- Any recursion node on a 0-vertex graph is a leaf of `computePScheme`. -/
theorem computePScheme_isLeaf_of_n_eq_zero {x : NodeX} (hn : x.1.1.1.graph.n = 0) :
    computePScheme.isLeaf x = true := by
  simp [computePScheme, childrenList_eq_nil_of_n_eq_zero hn]

/-- Coefficient bit-length bound for the leaf output `computePScheme.leaf x`. -/
theorem computePScheme_leaf_polyBoundedBits (x : NodeX) :
    PolyBoundedBits (computePScheme.leaf x) (5 + 2 * x.1.1.1.graph.n) := by
  unfold computePScheme
  have h01 := polyBoundedBits_add (D := x.1.2)
    (initBranchPoly_polyBoundedBits x 0) (initBranchPoly_polyBoundedBits x 1)
  have h012 := polyBoundedBits_add (D := x.1.2) h01 (initBranchPoly_polyBoundedBits x 2)
  have h0123 := polyBoundedBits_add (D := x.1.2) h012 (initBranchPoly_polyBoundedBits x 3)
  exact polyBoundedBits_mono h0123 (by omega)

private theorem initBranchPoly_const_polyTime (j : ℕ) :
    ComputableInPolyTime (fun x : NodeX => initBranchPoly x j) encNodeX (encList encIntBin) :=
  (initBranchPoly_polyTime.comp
    ((id' (encIn := encNodeX)).prod (const (encIn := encNodeX) (encOut := encUnary) j))).of_enc_eq
      fun _ => by simp only [Function.comp_apply]

private theorem polyAdd_comp_polyTime {α : Type} {enc : α ↪ List Bool}
    {d : α → PolyDims} {f g : α → List ℤ}
    (hd : ComputableInPolyTime d enc encPolyDims)
    (hf : ComputableInPolyTime f enc (encList encIntBin))
    (hg : ComputableInPolyTime g enc (encList encIntBin)) :
    ComputableInPolyTime (fun a => polyAdd (d a) (f a) (g a)) enc (encList encIntBin) :=
  (polyAdd_polyTime.comp (hd.prod (hf.prod hg))).of_enc_eq fun _ =>
    congrArg (encList encIntBin) rfl

theorem computePScheme_leaf_polyTime :
    ComputableInPolyTime computePScheme.leaf encNodeX (encList encIntBin) := by
  have hD : ComputableInPolyTime (fun x : NodeX => x.1.2) encNodeX encPolyDims :=
    ((fst encComputePCtx (encPair encUnary (encList encBool))).snd').of_enc_eq fun _ =>
      congrArg encPolyDims rfl
  exact (polyAdd_comp_polyTime hD
    (polyAdd_comp_polyTime hD
      (polyAdd_comp_polyTime hD (initBranchPoly_const_polyTime 0)
        (initBranchPoly_const_polyTime 1))
      (initBranchPoly_const_polyTime 2))
    (initBranchPoly_const_polyTime 3)).of_enc_eq fun _ => congrArg (encList encIntBin) rfl

theorem computePScheme_polyTime :
    computePScheme.PolyTime encNodeX encComputePAcc (encList encIntBin) where
  isLeaf := by
    have hctx : ComputableInPolyTime (fun x : NodeX => x.1) encNodeX encComputePCtx :=
      fst encComputePCtx (encPair encUnary (encList encBool))
    have hv : ComputableInPolyTime (fun x : NodeX => x.2.1) encNodeX encUnary :=
      (snd encComputePCtx (encPair encUnary (encList encBool))).fst'
    have hch := childrenList_polyTime.comp (hctx.fst'.fst'.prod hv)
    exact ((listIsEmpty' encUnary).comp hch).of_enc_eq fun _ => rfl
  start := by
    have hD : ComputableInPolyTime (fun x : NodeX => x.1.2) encNodeX encPolyDims :=
      (fst encComputePCtx (encPair encUnary (encList encBool))).snd'
    exact (((const 0).prod (const 0)).prod
      ((polyZero_polyTime.comp hD).prod
        (initBranchPoly_polyTime.comp (id'.prod (const 0))))).of_enc_eq fun _ => rfl
  next := by
    let enc := encPair encNodeX encComputePAcc
    have hx : ComputableInPolyTime (fun p : NodeX × ComputePAcc => p.1) enc encNodeX :=
      fst encNodeX encComputePAcc
    have ha : ComputableInPolyTime (fun p : NodeX × ComputePAcc => p.2) enc encComputePAcc :=
      snd encNodeX encComputePAcc
    have hctx := hx.fst'
    have hef := hctx.fst'.fst'
    have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
    have hv := hx.snd'.fst'
    have hJ := hx.snd'.snd'
    have hj := ha.fst'.fst'
    have hc := ha.fst'.snd'
    have hcond := unary_lt' hj (const 4)
    have hch := childrenList_polyTime.comp (hef.prod hv)
    have hu := listGetDWithInput hch hc 0
    have hJ' := maskSet_polyTime.comp ((hn.prod hJ).prod (hv.prod hj))
    have hchild : ComputableInPolyTime
        (fun p : NodeX × ComputePAcc =>
          some (p.1.1, ((childrenList p.1.1.1.1 p.1.2.1).getD p.2.1.2 0,
            maskSet p.1.1.1.1.graph.n p.1.2.2 p.1.2.1 p.2.1.1)))
        enc (encOption encNodeX) :=
      (optionSome encNodeX).comp (hctx.prod (hu.prod hJ'))
    exact (hcond.ite' hchild (const none)).of_enc_eq fun _ => rfl
  absorb := by
    let enc := encPair (encPair encNodeX encComputePAcc) (encList encIntBin)
    have hxa : ComputableInPolyTime (fun p : (NodeX × ComputePAcc) × List ℤ => p.1)
        enc (encPair encNodeX encComputePAcc) :=
      fst (encPair encNodeX encComputePAcc) (encList encIntBin)
    have hy : ComputableInPolyTime (fun p : (NodeX × ComputePAcc) × List ℤ => p.2)
        enc (encList encIntBin) :=
      snd (encPair encNodeX encComputePAcc) (encList encIntBin)
    have hx := hxa.fst'
    have ha := hxa.snd'
    have hctx := hx.fst'
    have hef := hctx.fst'.fst'
    have hD := hctx.snd'
    have hv := hx.snd'.fst'
    have hj := ha.fst'.fst'
    have hc := ha.fst'.snd'
    have hsum := ha.snd'.fst'
    have hprod := ha.snd'.snd'
    have hch := childrenList_polyTime.comp (hef.prod hv)
    have hchLen := (length_list encUnary).comp hch
    have hprod' := polyMul_polyTime.comp (hD.prod (hprod.prod hy))
    have hc1 := unary_add.comp (hc.prod (const 1))
    have hj1 := unary_add.comp (hj.prod (const 1))
    have hcondC := unary_lt' hc1 hchLen
    have hbranchC := (hj.prod hc1).prod (hsum.prod hprod')
    have hsum' := polyAdd_polyTime.comp (hD.prod (hsum.prod hprod'))
    have hcondJ := unary_lt' hj1 (const 4)
    have hinitNext := initBranchPoly_polyTime.comp (hx.prod hj1)
    have hbranchJ1 := (hj1.prod (const (encOut := encUnary) 0)).prod (hsum'.prod hinitNext)
    have hbranchJ2 := ((const (encOut := encUnary) 4).prod (const (encOut := encUnary) 0)).prod
      (hsum'.prod (polyZero_polyTime.comp hD))
    exact (hcondC.ite' hbranchC (hcondJ.ite' hbranchJ1 hbranchJ2)).of_enc_eq fun _ => rfl
  finish :=
    ((snd encNodeX encComputePAcc).snd'.fst').of_enc_eq fun _ => rfl

/-! ### Invariant, exact `Scheme.Eval` derivation, and node/depth bounds -/

/-- Bit-length bound on returned `P_{(v)}(J)` coefficients (`2 * n^2 + 3 * n + 1`). -/
@[expose]
def valBitBound (n : ℕ) : ℕ := 2 * n * n + 3 * n + 1

/-- Bit-length bound on `prodPoly` after absorbing `cIdx` children. -/
@[expose]
def prodBitBound (n s cIdx : ℕ) : ℕ := 2 + 2 * n + cIdx * (valBitBound n + s)

/-- Bit-length bound on `sumPoly` after summing `jIdx` completed branches. -/
@[expose]
def sumBitBound (n s jIdx : ℕ) : ℕ := jIdx + prodBitBound n s n

/-- Quadratic bound on `valBitBound n` for `n ≤ L` and `1 ≤ L`. -/
theorem valBitBound_le_sq {n L : ℕ} (hn : n ≤ L) (hL : 1 ≤ L) :
    valBitBound n ≤ 5 * L ^ 2 + 1 := by
  unfold valBitBound
  nlinarith

/-- Quartic bound on `valBitBound n` for `n ≤ L` and `1 ≤ L`. -/
theorem valBitBound_le_pow_four {n L : ℕ} (hn : n ≤ L) (hL : 1 ≤ L) :
    valBitBound n ≤ 6 * L ^ 4 := by
  have h12 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL (by omega : 1 ≤ 2)
  have h24 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hL (by omega : 2 ≤ 4)
  have h04 : 1 ≤ L ^ 4 := by simpa using Nat.pow_le_pow_right hL (by omega : 0 ≤ 4)
  have hsq := valBitBound_le_sq hn hL
  omega

/-- Quartic bound on `valBitBound n + s` when `n ≤ L`, `s ≤ L ^ 4`, and `1 ≤ L`. -/
theorem valBitBound_add_le {n s L : ℕ} (hn : n ≤ L) (hs : s ≤ L ^ 4) (hL : 1 ≤ L) :
    valBitBound n + s ≤ 7 * L ^ 4 := by
  have hvb := valBitBound_le_pow_four hn hL
  omega

/-- Quintic bound on `prodBitBound n s cIdx` when `n ≤ L`, `cIdx ≤ L`, `s ≤ L ^ 4`, `1 ≤ L`. -/
theorem prodBitBound_le {n s cIdx L : ℕ} (hn : n ≤ L) (hc : cIdx ≤ L) (hs : s ≤ L ^ 4)
    (hL : 1 ≤ L) :
    prodBitBound n s cIdx ≤ 11 * L ^ 5 := by
  unfold prodBitBound
  have hmul : cIdx * (valBitBound n + s) ≤ L * (7 * L ^ 4) :=
    Nat.mul_le_mul hc (valBitBound_add_le hn hs hL)
  have h15 : L ≤ L ^ 5 := by simpa using Nat.pow_le_pow_right hL (by omega : 1 ≤ 5)
  have h05 : 1 ≤ L ^ 5 := by simpa using Nat.pow_le_pow_right hL (by omega : 0 ≤ 5)
  have hring : L * (7 * L ^ 4) = 7 * L ^ 5 := by ring
  omega

/-- Quintic bound on `sumBitBound n s jIdx` when `n ≤ L`, `jIdx ≤ 4`, `s ≤ L ^ 4`, `1 ≤ L`. -/
theorem sumBitBound_le {n s jIdx L : ℕ} (hn : n ≤ L) (hj : jIdx ≤ 4) (hs : s ≤ L ^ 4)
    (hL : 1 ≤ L) :
    sumBitBound n s jIdx ≤ 15 * L ^ 5 := by
  unfold sumBitBound
  have hpb := prodBitBound_le hn hn hs hL
  have h05 : 1 ≤ L ^ 5 := by simpa using Nat.pow_le_pow_right hL (by omega : 0 ≤ 5)
  omega

/-- State invariant for `computePScheme` on a fixed context `ctx`. -/
@[expose]
def computePInv (ctx : ComputePCtx) : Invariant NodeX ComputePAcc (List ℤ) where
  node x :=
    x.1 = ctx ∧ x.2.1 < ctx.1.1.graph.n ∧ x.2.2.length = 2 * ctx.1.1.graph.n
  frame x a :=
    x.1 = ctx ∧ x.2.1 < ctx.1.1.graph.n ∧ x.2.2.length = 2 * ctx.1.1.graph.n ∧
      a.1.1 ≤ 4 ∧ a.1.2 ≤ ctx.1.1.graph.n ∧
      a.2.1.length = dimsSize ctx.2 ∧ a.2.2.length = dimsSize ctx.2 ∧
      PolyBoundedBits a.2.2 (prodBitBound ctx.1.1.graph.n (dimsSize ctx.2).size a.1.2) ∧
      PolyBoundedBits a.2.1 (sumBitBound ctx.1.1.graph.n (dimsSize ctx.2).size a.1.1)
  value y :=
    y.length = dimsSize ctx.2 ∧ PolyBoundedBits y (valBitBound ctx.1.1.graph.n)

/-- Returned polynomials agreeing with `polyP` satisfy `computePInv.value`. -/
private theorem polyP_satisfies_valBound {ctx : ComputePCtx} (hef : ctx.1.1.IsValid)
    (v : Fin ctx.1.1.graph.n) (J : Finset (Fin ctx.1.1.graph.n ⊕ Fin ctx.1.1.graph.n))
    {y : List ℤ}
    (hy : PolyAgrees ctx.2 y
      (polyP (ctx.1.1.elimForest hef)
        (Sym2.lift ⟨fun a b => rawEdgeWeight ctx.1.1.graph.n ctx.1.2 a.1 b.1,
          fun a b => rawEdgeWeight_comm ctx.1.1.graph.n ctx.1.2 a.1 b.1⟩) v J)) :
    (computePInv ctx).value y := by
  refine ⟨hy.1, polyBoundedBits_of_polyAgrees hy fun a _ b _ c _ d _ => ?_⟩
  have h1 := natAbs_coeff_polyP_le (ctx.1.1.elimForest hef)
    (Sym2.lift ⟨fun a b => rawEdgeWeight ctx.1.1.graph.n ctx.1.2 a.1 b.1,
      fun a b => rawEdgeWeight_comm ctx.1.1.graph.n ctx.1.2 a.1 b.1⟩) v J (monomialExp a b c d)
  have hE : ctx.1.1.graph.graph.edgeFinset.card ≤ ctx.1.1.graph.n * ctx.1.1.graph.n := by
    have hle : ctx.1.1.graph.graph.edgeFinset.card ≤ Fintype.card (Sym2 (Fin ctx.1.1.graph.n)) :=
      Finset.card_le_univ _
    have hsym2 : Fintype.card (Sym2 (Fin ctx.1.1.graph.n)) ≤
        ctx.1.1.graph.n * ctx.1.1.graph.n := by
      rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
      have hmul : ctx.1.1.graph.n * (ctx.1.1.graph.n + 1) ≤
          2 * (ctx.1.1.graph.n * ctx.1.1.graph.n) := by
        rcases ctx.1.1.graph.n with _ | k
        · simp
        · nlinarith
      omega
    exact hle.trans hsym2
  rw [Fintype.card_fin] at h1
  have hpow : 2 ^ (2 * ctx.1.1.graph.graph.edgeFinset.card + 3 * ctx.1.1.graph.n) ≤
      2 ^ (2 * ctx.1.1.graph.n * ctx.1.1.graph.n + 3 * ctx.1.1.graph.n) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hle2 := h1.trans hpow
  refine (Nat.size_le_size hle2).trans ?_
  rw [Nat.size_le]
  have : 2 ^ (2 * ctx.1.1.graph.n * ctx.1.1.graph.n + 3 * ctx.1.1.graph.n) <
      2 ^ valBitBound ctx.1.1.graph.n := by
    apply Nat.pow_lt_pow_right (by omega)
    unfold valBitBound
    omega
  exact this

/-- Node-count function `∑_{w ∈ tree[v]} 4 ^ (distToRoot w - distToRoot v)`. -/
noncomputable def subtreeNodeCount {V : Type*} [Fintype V]
    (T : RootedForest V) (v : V) : ℕ :=
  ∑ w ∈ T.subtreeClosed v, 4 ^ (T.distToRoot w - T.distToRoot v)

theorem subtreeNodeCount_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedForest V) {v : V} (hv : T.children v = ∅) :
    subtreeNodeCount T v = 1 := by
  have hopen : T.subtreeOpen v = ∅ := (T.subtreeOpen_eq_empty_iff v).mpr hv
  have hcl : T.subtreeClosed v = {v} := by
    rw [← T.insert_subtreeOpen v, hopen]
    rfl
  simp [subtreeNodeCount, hcl]

theorem subtreeNodeCount_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedForest V) (v : V) :
    subtreeNodeCount T v = 1 + 4 * ∑ u ∈ T.children v, subtreeNodeCount T u := by
  unfold subtreeNodeCount
  rw [← T.insert_subtreeOpen v, Finset.sum_insert (T.notMem_subtreeOpen_self v), Nat.sub_self,
    pow_zero, ← T.biUnion_children_subtreeClosed v,
    Finset.sum_biUnion (T.children_disjoint_subtreeClosed v), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have huv := T.mem_children.mp hu
  have hu_notroot : ¬T.IsRoot u := fun hr => huv.1 (hr.symm.trans huv.2)
  have hdu : T.distToRoot u = T.distToRoot v + 1 := by
    rw [T.distToRoot_eq_add_one hu_notroot, huv.2]
  have hle : T.distToRoot u ≤ T.distToRoot w := (T.mem_subtreeClosed.mp hw).distToRoot_le
  have hexp : T.distToRoot w - T.distToRoot v = (T.distToRoot w - T.distToRoot u) + 1 := by omega
  rw [hexp, pow_succ, Nat.mul_comm]

theorem subtreeNodeCount_le {V : Type*} [Fintype V]
    (T : RootedForest V) (v : V) :
    subtreeNodeCount T v ≤ Fintype.card V * 4 ^ T.depth := by
  unfold subtreeNodeCount
  calc ∑ w ∈ T.subtreeClosed v, 4 ^ (T.distToRoot w - T.distToRoot v)
      ≤ ∑ _w ∈ T.subtreeClosed v, 4 ^ T.depth := by
        refine Finset.sum_le_sum fun w _ => Nat.pow_le_pow_right (by omega) ?_
        have hd := T.depthOf_le_depth w
        rw [RootedForest.depthOf_eq] at hd
        omega
    _ = (T.subtreeClosed v).card * 4 ^ T.depth := by simp
    _ ≤ Fintype.card V * 4 ^ T.depth := Nat.mul_le_mul_right _ (Finset.card_le_univ _)

/-- **Exact `Scheme.Eval` derivation for Algorithm 1 (`ComputeP`)**: for every valid elimination
forest node `v` and mask `Jbits` representing `J ⊆ tail⁺(v)`, `computePScheme` evaluates to a
dense table agreeing with `polyP T w v J`, visiting `subtreeNodeCount T v` nodes and using stack
depth at most `T.depth - 1 - T.distToRoot v`. -/
theorem eval_computePScheme {ctx : ComputePCtx} (hef : ctx.1.1.IsValid) :
    let ef := ctx.1.1
    let T := ef.elimForest hef
    let w : Sym2 (Fin ef.graph.n) → ℕ :=
      Sym2.lift ⟨fun a b => rawEdgeWeight ef.graph.n ctx.1.2 a.1 b.1,
        fun a b => rawEdgeWeight_comm ef.graph.n ctx.1.2 a.1 b.1⟩
    ∀ (k : ℕ) (v : Fin ef.graph.n) (Jbits : List Bool),
      T.depth - T.distToRoot v ≤ k →
      Jbits.length = 2 * ef.graph.n →
      maskToFinset ef.graph.n Jbits ⊆ doubleVerts (T.tailOpen v) →
      ∃ (y : List ℤ) (h : ℕ),
        computePScheme.Eval (computePInv ctx) (ctx, (v.1, Jbits)) y
          (subtreeNodeCount T.toRootedForest v) h ∧
        PolyAgrees ctx.2 y (polyP T w v (maskToFinset ef.graph.n Jbits)) ∧
        h ≤ T.depth - 1 - T.distToRoot v := by
  intro ef T w k
  induction k with
  | zero =>
    intro v _ hk _ _
    have hd := T.depthOf_le_depth v
    rw [RootedForest.depthOf_eq] at hd
    omega
  | succ k ih =>
    intro v Jbits hk hJlen hJsub
    set x : NodeX := (ctx, (v.1, Jbits))
    set ch := childrenList ef v.1
    have hxnode : (computePInv ctx).node x := ⟨rfl, v.isLt, hJlen⟩
    by_cases hch_empty : ch.isEmpty = true
    · -- Leaf case: `children v = ∅`
      have hch_fin : T.children v = ∅ := by
        ext u
        simp only [Finset.notMem_empty, iff_false]
        intro hu
        have hmem : u.1 ∈ ch := (mem_childrenList_iff hef v u.1).mpr ⟨u.isLt, hu⟩
        have hnil : ch = [] := List.isEmpty_iff.mp hch_empty
        rw [hnil] at hmem
        cases hmem
      have hy_agrees : PolyAgrees ctx.2 (computePScheme.leaf x)
          (polyP T w v (maskToFinset ef.graph.n Jbits)) := by
        rw [polyP_eq_sum_polyQ T w v hJsub]
        simp_rw [polyQ_eq_one_of_isLeaf T w hch_fin, mul_one]
        rw [powerset_doubleVerts_singleton_sum v]
        have hb0 := initBranchPoly_polyAgrees hef v Jbits (jIdx := 0) (by omega)
        have hb1 := initBranchPoly_polyAgrees hef v Jbits (jIdx := 1) (by omega)
        have hb2 := initBranchPoly_polyAgrees hef v Jbits (jIdx := 2) (by omega)
        have hb3 := initBranchPoly_polyAgrees hef v Jbits (jIdx := 3) (by omega)
        exact polyAgrees_add (polyAgrees_add (polyAgrees_add hb0 hb1) hb2) hb3
      have hy_val : (computePInv ctx).value (computePScheme.leaf x) :=
        polyP_satisfies_valBound hef v _ hy_agrees
      refine ⟨computePScheme.leaf x, 0, ?_, hy_agrees, Nat.zero_le _⟩
      rw [subtreeNodeCount_leaf T.toRootedForest hch_fin]
      exact Scheme.Eval.leaf hxnode hch_empty hy_val
    · -- Internal node case: `ch ≠ []`
      have hch_ne : ch ≠ [] := by
        intro hnil; rw [hnil] at hch_empty; simp at hch_empty
      have hch_pos : 0 < ch.length := List.length_pos_of_ne_nil hch_ne
      have hch_lt : ∀ u ∈ ch, u < ef.graph.n := fun u hu =>
        ((mem_childrenList_iff hef v u).mp hu).1
      -- Child evaluations for each branch `jIdx < 4` and each child `u ∈ ch`.
      have hchild_eval : ∀ (jIdx : ℕ) (hj : jIdx < 4) (u : ℕ) (hu : u ∈ ch),
          let hu_lt := hch_lt u hu
          let uFin : Fin ef.graph.n := ⟨u, hu_lt⟩
          let J'bits := maskSet ef.graph.n Jbits v.1 jIdx
          ∃ (y : List ℤ) (hc : ℕ),
            computePScheme.Eval (computePInv ctx) (ctx, (u, J'bits)) y
              (subtreeNodeCount T.toRootedForest uFin) hc ∧
            PolyAgrees ctx.2 y
              (polyP T w uFin (maskToFinset ef.graph.n Jbits ∪ branchFinset v jIdx)) ∧
            hc ≤ T.depth - 1 - T.distToRoot uFin := by
        intro jIdx hj u hu
        have hmem := (mem_childrenList_iff hef v u).mp hu
        obtain ⟨hu_lt, hu_ch⟩ := hmem
        set uFin : Fin ef.graph.n := ⟨u, hu_lt⟩
        have huv := T.mem_children.mp hu_ch
        have hu_notroot : ¬T.IsRoot uFin := fun hr => huv.1 (hr.symm.trans huv.2)
        have hdu : T.distToRoot uFin = T.distToRoot v + 1 := by
          rw [T.distToRoot_eq_add_one hu_notroot, huv.2]
        have hk' : T.depth - T.distToRoot uFin ≤ k := by omega
        have hJ'len : (maskSet ef.graph.n Jbits v.1 jIdx).length = 2 * ef.graph.n :=
          maskSet_length ef.graph.n Jbits v.1 jIdx
        have hJ'sub : maskToFinset ef.graph.n (maskSet ef.graph.n Jbits v.1 jIdx) ⊆
            doubleVerts (T.tailOpen uFin) := by
          rw [maskToFinset_maskSet Jbits v hj, T.tailOpen_of_child hu_ch,
            ← T.insert_tailOpen v, Finset.insert_eq, doubleVerts_union]
          exact Finset.union_subset (hJsub.trans Finset.subset_union_right)
            ((branchFinset_subset_doubleVerts v jIdx).trans Finset.subset_union_left)
        obtain ⟨y, hc, heval, hagr, hcle⟩ := ih uFin _ hk' hJ'len hJ'sub
        rw [maskToFinset_maskSet Jbits v hj] at hagr
        exact ⟨y, hc, heval, hagr, hcle⟩
      -- Sum of `subtreeNodeCount` over `ch` equals sum over `T.children v`.
      have hsum_ch : (ch.map fun u =>
          if hu : u < ef.graph.n then subtreeNodeCount T.toRootedForest ⟨u, hu⟩ else 0).sum =
          ∑ u ∈ T.children v, subtreeNodeCount T.toRootedForest u := by
        rw [← List.sum_toFinset _ (childrenList_nodup ef v.1)]
        refine Finset.sum_bij
          (fun u hu => (⟨u, hch_lt u (List.mem_toFinset.mp hu)⟩ : Fin ef.graph.n))
          (fun u hu => ((mem_childrenList_iff hef v u).mp (List.mem_toFinset.mp hu)).2)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun u hu => ⟨u.1, List.mem_toFinset.mpr
            ((mem_childrenList_iff hef v u.1).mpr ⟨u.isLt, hu⟩), rfl⟩)
          (fun u hu => by simp [hch_lt u (List.mem_toFinset.mp hu)])
      -- Product of `polyP` over `ch` equals `polyQ`.
      have hprod_ch : ∀ (J' : Finset (Fin ef.graph.n ⊕ Fin ef.graph.n)),
          (ch.map fun u =>
            if hu : u < ef.graph.n then polyP T w ⟨u, hu⟩ J' else 1).prod =
            polyQ T w v J' := by
        intro J'
        rw [polyQ_eq_prod_children T w v J', ← List.prod_toFinset _ (childrenList_nodup ef v.1)]
        refine Finset.prod_bij
          (fun u hu => (⟨u, hch_lt u (List.mem_toFinset.mp hu)⟩ : Fin ef.graph.n))
          (fun u hu => ((mem_childrenList_iff hef v u).mp (List.mem_toFinset.mp hu)).2)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun u hu => ⟨u.1, List.mem_toFinset.mpr
            ((mem_childrenList_iff hef v u.1).mpr ⟨u.isLt, hu⟩), rfl⟩)
          (fun u hu => by simp [hch_lt u (List.mem_toFinset.mp hu)])
      let branchPoly (jIdx : ℕ) : MvPolynomial (Fin 4) ℤ :=
        let Jv := branchFinset v jIdx
        MvPolynomial.C ((-1 : ℤ) ^ Jv.card) * vertexFactor Jv *
          (∏ e ∈ T.backEdges v, backEdgeFactor w (maskToFinset ef.graph.n Jbits ∪ Jv) e) *
          polyQ T w v (maskToFinset ef.graph.n Jbits ∪ Jv)
      let childN : ℕ := ∑ u ∈ T.children v, subtreeNodeCount T.toRootedForest u
      -- General loop lemma from state `((jIdx, cIdx), (sumP, prodP))` to completion.
      have hloop : ∀ (remJ : ℕ) (jIdx : ℕ) (remC : ℕ) (cIdx : ℕ)
          (sumP prodP : List ℤ) (SumM ProdM : MvPolynomial (Fin 4) ℤ),
          jIdx + remJ = 4 →
          (jIdx < 4 → cIdx + remC = ch.length ∧ 0 < remC) →
          sumP.length = dimsSize ctx.2 →
          prodP.length = dimsSize ctx.2 →
          PolyBoundedBits sumP (sumBitBound ef.graph.n (dimsSize ctx.2).size jIdx) →
          PolyBoundedBits prodP (prodBitBound ef.graph.n (dimsSize ctx.2).size cIdx) →
          PolyAgrees ctx.2 sumP SumM →
          PolyAgrees ctx.2 prodP ProdM →
          ∃ (a' : ComputePAcc) (nL hL : ℕ),
            computePScheme.Loop (computePInv ctx) x ((jIdx, cIdx), (sumP, prodP)) a' nL hL ∧
            nL = (if jIdx < 4 then
                ((ch.drop cIdx).map fun u =>
                  if hu : u < ef.graph.n then
                    subtreeNodeCount T.toRootedForest ⟨u, hu⟩
                  else 0).sum +
                  (3 - jIdx) * childN
              else 0) ∧
            hL ≤ T.depth - 2 - T.distToRoot v ∧
            PolyAgrees ctx.2 a'.2.1
              (if jIdx < 4 then
                SumM + ProdM * ((ch.drop cIdx).map fun u =>
                  if hu : u < ef.graph.n then
                    polyP T w ⟨u, hu⟩ (maskToFinset ef.graph.n Jbits ∪ branchFinset v jIdx)
                  else 1).prod +
                  ∑ j ∈ Finset.Ico (jIdx + 1) 4, branchPoly j
              else SumM) := by
        intro remJ
        induction remJ with
        | zero =>
          intro jIdx remC cIdx sumP prodP SumM ProdM hjrem _ _ _ _ _ hsumAg _
          have hj4 : jIdx = 4 := by omega
          subst hj4
          have hnext : computePScheme.next x ((4, cIdx), (sumP, prodP)) = none := by
            simp [computePScheme]
          refine ⟨((4, cIdx), (sumP, prodP)), 0, 0, Scheme.Loop.done hnext, by simp,
            Nat.zero_le _, by simpa using hsumAg⟩
        | succ remJ ihJ =>
          intro jIdx remC
          induction remC with
          | zero =>
            intro cIdx _ _ _ _ hjrem hcrem
            exfalso
            have := (hcrem (by omega)).2
            omega
          | succ remC ihC =>
            intro cIdx sumP prodP SumM ProdM hjrem hcrem hsumL hprodL hsumB hprodB hsumAg hprodAg
            have hjlt : jIdx < 4 := by omega
            have hclt : cIdx < ch.length := by have := (hcrem hjlt).1; omega
            have hframe : (computePInv ctx).frame x ((jIdx, cIdx), (sumP, prodP)) :=
              ⟨rfl, v.isLt, hJlen, show jIdx ≤ 4 by omega,
                (Nat.le_of_lt hclt).trans (childrenList_length_le ef v.1),
                hsumL, hprodL, hprodB, hsumB⟩
            set u := ch[cIdx]'hclt
            have hu_mem : u ∈ ch := List.getElem_mem hclt
            have hu_lt : u < ef.graph.n := hch_lt u hu_mem
            have hu_ch : (⟨u, hu_lt⟩ : Fin ef.graph.n) ∈ T.children v :=
              ((mem_childrenList_iff hef v u).mp hu_mem).2
            have huv := T.mem_children.mp hu_ch
            have hu_notroot : ¬T.IsRoot ⟨u, hu_lt⟩ := fun hr => huv.1 (hr.symm.trans huv.2)
            have hdu : T.distToRoot ⟨u, hu_lt⟩ = T.distToRoot v + 1 := by
              rw [T.distToRoot_eq_add_one hu_notroot, huv.2]
            have hnext : computePScheme.next x ((jIdx, cIdx), (sumP, prodP)) =
                some (ctx, (u, maskSet ef.graph.n Jbits v.1 jIdx)) := by
              have hget : ch.getD cIdx 0 = u := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt]; rfl
              change (if decide (jIdx < 4) then
                some (ctx, (ch.getD cIdx 0, maskSet ef.graph.n Jbits v.1 jIdx)) else none) = _
              rw [hget]
              simp [hjlt]
            obtain ⟨y, hc, hyEval, hyAg, hcle⟩ := hchild_eval jIdx hjlt u hu_mem
            have hcle' : hc ≤ T.depth - 2 - T.distToRoot v := by omega
            have hyVal : (computePInv ctx).value y := hyEval.2.1
            have hdrop : ch.drop cIdx = u :: ch.drop (cIdx + 1) :=
              List.drop_eq_getElem_cons hclt
            set prod' := polyMul ctx.2 prodP y
            have hprod'L : prod'.length = dimsSize ctx.2 := length_polyOfFn _ _
            have hprod'Ag : PolyAgrees ctx.2 prod'
                (ProdM * polyP T w ⟨u, hu_lt⟩
                  (maskToFinset ef.graph.n Jbits ∪ branchFinset v jIdx)) :=
              polyAgrees_mul hprodAg hyAg
            have hprod'B : PolyBoundedBits prod'
                (prodBitBound ef.graph.n (dimsSize ctx.2).size (cIdx + 1)) := by
              refine polyBoundedBits_mono (polyBoundedBits_mul hprodB hyVal.2) ?_
              change prodBitBound ef.graph.n (dimsSize ctx.2).size cIdx +
                valBitBound ef.graph.n + (dimsSize ctx.2).size ≤ _
              unfold prodBitBound
              ring_nf
              exact le_rfl
            by_cases hcnext : cIdx + 1 < ch.length
            · -- More children remain in branch `jIdx`
              have habs : computePScheme.absorb x ((jIdx, cIdx), (sumP, prodP)) y =
                  ((jIdx, cIdx + 1), (sumP, prod')) := by
                change (if decide (cIdx + 1 < ch.length) then ((jIdx, cIdx + 1), (sumP, prod'))
                  else _) = _
                simp [hcnext]
              obtain ⟨a', n₂, h₂, hloop₂, hn₂, hh₂, hag₂⟩ :=
                ihC (cIdx + 1) sumP prod' SumM
                  (ProdM * polyP T w ⟨u, hu_lt⟩
                    (maskToFinset ef.graph.n Jbits ∪ branchFinset v jIdx))
                  hjrem (fun _ => ⟨by omega, by omega⟩)
                  hsumL hprod'L hsumB hprod'B hsumAg hprod'Ag
              refine ⟨a', subtreeNodeCount T.toRootedForest ⟨u, hu_lt⟩ + n₂, max hc h₂,
                ?_, ?_, ?_, ?_⟩
              · rw [← habs] at hloop₂
                exact Scheme.Loop.child hframe hnext hyEval hloop₂
              · rw [hn₂, hdrop]
                simp only [hjlt, ↓reduceIte, List.map_cons, List.sum_cons, hu_lt, ↓reduceDIte]
                omega
              · exact max_le hcle' hh₂
              · simp only [hjlt, ↓reduceIte] at hag₂ ⊢
                rw [hdrop]
                simp only [List.map_cons, List.prod_cons, hu_lt, ↓reduceDIte]
                simpa only [mul_assoc] using hag₂
            · -- Last child in branch `jIdx`!
              have hclast : cIdx + 1 = ch.length := by omega
              have hdrop_nil : ch.drop (cIdx + 1) = [] := List.drop_eq_nil_of_le (by omega)
              set sum' := polyAdd ctx.2 sumP prod'
              have hsum'L : sum'.length = dimsSize ctx.2 := length_polyOfFn _ _
              have hsum'Ag : PolyAgrees ctx.2 sum'
                  (SumM + ProdM * polyP T w ⟨u, hu_lt⟩
                    (maskToFinset ef.graph.n Jbits ∪ branchFinset v jIdx)) :=
                polyAgrees_add hsumAg hprod'Ag
              have hsum'B : PolyBoundedBits sum'
                  (sumBitBound ef.graph.n (dimsSize ctx.2).size (jIdx + 1)) := by
                refine polyBoundedBits_mono (polyBoundedBits_add hsumB hprod'B) ?_
                have hcle_n : cIdx + 1 ≤ ef.graph.n := hclast ▸ childrenList_length_le ef v.1
                unfold sumBitBound prodBitBound
                have hmul : (cIdx + 1) * (valBitBound ef.graph.n + (dimsSize ctx.2).size) ≤
                    ef.graph.n * (valBitBound ef.graph.n + (dimsSize ctx.2).size) :=
                  Nat.mul_le_mul_right _ hcle_n
                omega
              by_cases hjnext : jIdx + 1 < 4
              · -- Advance to branch `jIdx + 1`
                set initN := initBranchPoly x (jIdx + 1)
                have habs : computePScheme.absorb x ((jIdx, cIdx), (sumP, prodP)) y =
                    ((jIdx + 1, 0), (sum', initN)) := by
                  change (if decide (cIdx + 1 < ch.length) then _
                    else if decide (jIdx + 1 < 4) then ((jIdx + 1, 0), (sum', initN))
                    else _) = _
                  simp [hcnext, hjnext]
                have hinitL : initN.length = dimsSize ctx.2 := initBranchPoly_length x (jIdx + 1)
                have hinitB : PolyBoundedBits initN
                    (prodBitBound ef.graph.n (dimsSize ctx.2).size 0) := by
                  simpa [prodBitBound] using initBranchPoly_polyBoundedBits x (jIdx + 1)
                have hinitAg := initBranchPoly_polyAgrees hef v Jbits hjnext
                obtain ⟨a', n₂, h₂, hloop₂, hn₂, hh₂, hag₂⟩ :=
                  ihJ (jIdx + 1) ch.length 0 sum' initN
                    (SumM + ProdM * polyP T w ⟨u, hu_lt⟩
                      (maskToFinset ef.graph.n Jbits ∪ branchFinset v jIdx))
                    (MvPolynomial.C ((-1 : ℤ) ^ (branchFinset v (jIdx + 1)).card) *
                      vertexFactor (branchFinset v (jIdx + 1)) *
                      ∏ e ∈ T.backEdges v,
                        backEdgeFactor w
                          (maskToFinset ef.graph.n Jbits ∪ branchFinset v (jIdx + 1)) e)
                    (by omega) (fun _ => ⟨by omega, hch_pos⟩)
                    hsum'L hinitL hsum'B hinitB hsum'Ag hinitAg
                refine ⟨a', subtreeNodeCount T.toRootedForest ⟨u, hu_lt⟩ + n₂, max hc h₂,
                  ?_, ?_, ?_, ?_⟩
                · rw [← habs] at hloop₂
                  exact Scheme.Loop.child hframe hnext hyEval hloop₂
                · rw [hn₂, hdrop, hdrop_nil]
                  simp only [hjnext, hjlt, ↓reduceIte, List.drop_zero, hsum_ch,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                    hu_lt, ↓reduceDIte]
                  change subtreeNodeCount T.toRootedForest ⟨u, hu_lt⟩ +
                      (childN + (3 - (jIdx + 1)) * childN) =
                    subtreeNodeCount T.toRootedForest ⟨u, hu_lt⟩ + (3 - jIdx) * childN
                  have h3 : 3 - jIdx = (3 - (jIdx + 1)) + 1 := by omega
                  rw [h3, Nat.add_mul, one_mul]
                  omega
                · exact max_le hcle' hh₂
                · simp only [hjnext, hjlt, ↓reduceIte, hdrop, hdrop_nil, List.drop_zero,
                    hprod_ch] at hag₂ ⊢
                  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                    hu_lt, ↓reduceDIte]
                  have hIco : Finset.Ico (jIdx + 1) 4 =
                      insert (jIdx + 1) (Finset.Ico (jIdx + 1 + 1) 4) := by
                    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                  rw [hIco, Finset.sum_insert (by simp)]
                  simpa only [branchPoly, add_assoc] using hag₂
              · -- Finished branch `jIdx = 3`!
                have hj3 : jIdx = 3 := by omega
                have habs : computePScheme.absorb x ((jIdx, cIdx), (sumP, prodP)) y =
                    ((4, 0), (sum', polyZero ctx.2)) := by
                  change (if decide (cIdx + 1 < ch.length) then _
                    else if decide (jIdx + 1 < 4) then _
                    else ((4, 0), (sum', polyZero ctx.2))) = _
                  simp [hcnext, hjnext]
                obtain ⟨a', n₂, h₂, hloop₂, hn₂, hh₂, hag₂⟩ :=
                  ihJ 4 0 0 sum' (polyZero ctx.2)
                    (SumM + ProdM * polyP T w ⟨u, hu_lt⟩
                      (maskToFinset ef.graph.n Jbits ∪ branchFinset v jIdx))
                    0 (by omega) (fun h => absurd h (by omega))
                    hsum'L (length_polyOfFn _ _) (by rw [hj3] at hsum'B; exact hsum'B)
                    (polyBoundedBits_mono (polyBoundedBits_zero _) (Nat.zero_le _))
                    hsum'Ag (polyAgrees_zero _)
                refine ⟨a', subtreeNodeCount T.toRootedForest ⟨u, hu_lt⟩ + n₂, max hc h₂,
                  ?_, ?_, ?_, ?_⟩
                · rw [← habs] at hloop₂
                  exact Scheme.Loop.child hframe hnext hyEval hloop₂
                · rw [hn₂, hdrop, hdrop_nil]
                  simp [hu_lt, hj3]
                · exact max_le hcle' hh₂
                · simp only [show ¬(4 < 4) by omega, ↓reduceIte] at hag₂
                  simp only [hjlt, ↓reduceIte, hdrop, hdrop_nil]
                  have hIco : Finset.Ico (jIdx + 1) 4 = ∅ := by
                    ext m; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
                  rw [hIco, Finset.sum_empty, add_zero]
                  simpa [hu_lt] using hag₂
      -- Invoke `hloop` from `computePScheme.start x = ((0, 0), (polyZero, initBranchPoly x 0))`.
      have hstart_init := initBranchPoly_polyAgrees hef v Jbits (jIdx := 0) (by omega)
      obtain ⟨a', nL, hL, hloop0, hnL, hhL, hagL⟩ :=
        hloop 4 0 ch.length 0 (polyZero ctx.2) (initBranchPoly x 0) 0
          (MvPolynomial.C ((-1 : ℤ) ^ (branchFinset v 0).card) * vertexFactor (branchFinset v 0) *
            ∏ e ∈ T.backEdges v,
              backEdgeFactor w (maskToFinset ef.graph.n Jbits ∪ branchFinset v 0) e)
          rfl (fun _ => ⟨by omega, hch_pos⟩)
          (length_polyOfFn _ _) (initBranchPoly_length x 0)
          (polyBoundedBits_mono (polyBoundedBits_zero _) (Nat.zero_le _))
          (by simpa [prodBitBound] using initBranchPoly_polyBoundedBits x 0)
          (polyAgrees_zero _) hstart_init
      have hn_eq : nL + 1 = subtreeNodeCount T.toRootedForest v := by
        rw [hnL]
        simp only [show 0 < 4 by omega, ↓reduceIte, List.drop_zero, hsum_ch,
          subtreeNodeCount_recurrence T.toRootedForest v]
        change childN + 3 * childN + 1 = 1 + 4 * childN
        omega
      have hy_agrees : PolyAgrees ctx.2 (computePScheme.finish x a')
          (polyP T w v (maskToFinset ef.graph.n Jbits)) := by
        simp only [show 0 < 4 by omega, ↓reduceIte, List.drop_zero, hprod_ch, zero_add] at hagL
        have hIco14 : Finset.Ico 1 4 = ({1, 2, 3} : Finset ℕ) := by decide
        rw [hIco14, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton] at hagL
        rw [polyP_eq_sum_polyQ T w v hJsub, powerset_doubleVerts_singleton_sum v]
        have hmul_comm : ∀ jIdx : ℕ,
            MvPolynomial.C ((-1 : ℤ) ^ (branchFinset v jIdx).card) *
              polyQ T w v (maskToFinset ef.graph.n Jbits ∪ branchFinset v jIdx) *
              vertexFactor (branchFinset v jIdx) *
              ∏ e ∈ T.backEdges v,
                backEdgeFactor w (maskToFinset ef.graph.n Jbits ∪ branchFinset v jIdx) e =
            branchPoly jIdx := fun jIdx => by
          dsimp only [branchPoly]; ring
        simp_rw [hmul_comm]
        change PolyAgrees ctx.2 a'.2.1 _
        simpa only [branchPoly, add_assoc] using hagL
      have hy_val : (computePInv ctx).value (computePScheme.finish x a') :=
        polyP_satisfies_valBound hef v _ hy_agrees
      have hleaf_false : computePScheme.isLeaf x = false := Bool.eq_false_iff.mpr hch_empty
      have hEval := Scheme.Eval.call hxnode hleaf_false hloop0 hy_val
      rw [hn_eq] at hEval
      have hdepth_ge : T.distToRoot v + 2 ≤ T.depth := by
        obtain ⟨u, hu_mem⟩ := List.exists_mem_of_ne_nil ch hch_ne
        obtain ⟨hu_lt, hu_ch⟩ := (mem_childrenList_iff hef v u).mp hu_mem
        have huv := T.mem_children.mp hu_ch
        have hu_notroot : ¬T.IsRoot ⟨u, hu_lt⟩ := fun hr => huv.1 (hr.symm.trans huv.2)
        have hdu : T.distToRoot ⟨u, hu_lt⟩ = T.distToRoot v + 1 := by
          rw [T.distToRoot_eq_add_one hu_notroot, huv.2]
        have hd := T.depthOf_le_depth ⟨u, hu_lt⟩
        rw [RootedForest.depthOf_eq] at hd
        omega
      refine ⟨computePScheme.finish x a', hL + 1, hEval, hy_agrees, by omega⟩

end Papers.arxiv_2603_24492
