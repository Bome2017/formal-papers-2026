module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Papers.arxiv_2606_10152.TriangleDefs
public import Papers.arxiv_2606_10152.DominoCertificateCore
/-!
# Verified Cover-Metagraph Certificate Engine for Triangular Domino Tilings

This module formalizes the finite cover-metagraph search methodology of Section 2.3 of
`arXiv:2606.10152` as a sound, kernel-decidable certificate
verifier in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `native_decide` and zero external axioms:

1. **Indexed graph and bitmask encoding**: Given an ordered duplicate-free vertex list
   `verts : List (ℤ × ℤ)` representing an outer cover `A` (whose first `fCount` vertices form the
   mandatory red subset `F ⊆ A`) and `16`-element chunks `edgeChunks : List (List (ℕ × ℕ))` listing
   every `triangularLatticeGraph` edge inside `A` (`numE` edges in total), each domino `{p, q}` on
   `A` corresponds to an edge index `ei < numE` with bit weight `2 ^ (numE - 1 - ei)`.
2. **Symmetric-difference lexicographic descent**: When a partial matching `eMask` on `A` admits a
   valid sequence of `2`-domino flips producing `m'` that either contains `goalMask` or satisfies
   `eMask < m'`, every disjoint completion `eMask ||| remMask` of `eMask` to a full domino tiling of
   any cover `C` (`F ⊆ C ⊆ A`) inherits the exact same sequence of ReCom moves to `m' ||| remMask`,
   either containing `goalMask` or strictly increasing the finite bit-code (`m + r < m' + r`), hence
   strictly decreasing the bounded natural measure `2 ^ numE - code P`.
3. **Modular kernel-decidable tree verifier (`SubCert`, `verifySubCert`)**: Certificates decompose
   into packed byte-code leaves (`.l len packed`), branching nodes (`.s children`), and modular
   sub-certificate references (`.r idx`) so large `36,216`-node cover trees split cleanly across
   fast kernel-decidable lemmas.

## Main declarations

- `Papers.arxiv_2606_10152.ArrTree`, `Papers.arxiv_2606_10152.Table256`,
  `Papers.arxiv_2606_10152.SubCert`
- `Papers.arxiv_2606_10152.verifyPacked`, `Papers.arxiv_2606_10152.verifySubCert`
- `Papers.arxiv_2606_10152.checkCoverGraph`, `Papers.arxiv_2606_10152.dominoSetOfMask`
- `Papers.arxiv_2606_10152.reachable_goal_of_verifySubCert`,
  `Papers.arxiv_2606_10152.connected_of_verifySubCert_unique`

## Source correspondence

- `main.tex` (`arXiv:2606.10152`):
  - Section 2.3 (`\label{sec:computer-search}`, `main.tex:477-521`): cover-metagraph reachability
    reduction and certificate soundness (`reachable_goal_of_verifySubCert`,
    `connected_of_verifySubCert_unique`).

## Formalization Notes

None.
-/


@[expose] public section

namespace Papers.arxiv_2606_10152

open Combinatorics.Grid SimpleGraph

/-- Bitwise submask test `(sub &&& sup) == sub`. -/
@[inline] def natSubmask (sub sup : Nat) : Bool :=
  Nat.beq (Nat.land sub sup) sub

/-- Check that a `4`-tuple of edge indices `(e1, e2, e3, e4)` represents a valid `2`-domino flip:
`{e1, e2}` and `{e3, e4}` are distinct pairs of vertex-disjoint edges spanning the exact same
`4`-vertex set. -/
def checkOneSwap (edgeTree : Table256 (Nat × Nat)) : Nat × Nat × Nat × Nat → Bool
  | (e1, e2, e3, e4) =>
    match edgeTree.get? e1, edgeTree.get? e2, edgeTree.get? e3, edgeTree.get? e4 with
    | some (a, b), some (c, d), some (p, q), some (r, t) =>
      let vm1 := Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)
      let vm2 := Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 d)
      let vm3 := Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q)
      let vm4 := Nat.lor (Nat.shiftLeft 1 r) (Nat.shiftLeft 1 t)
      !(Nat.beq e1 e2) && !(Nat.beq e3 e4) &&
        !((Nat.beq e1 e3 && Nat.beq e2 e4) || (Nat.beq e1 e4 && Nat.beq e2 e3)) &&
        Nat.beq (Nat.land vm1 vm2) 0 && Nat.beq (Nat.land vm3 vm4) 0 &&
        Nat.beq (Nat.lor vm1 vm2) (Nat.lor vm3 vm4)
    | _, _, _, _ => false

/-- Extract incident `(neighborBit, edgeBit)` pairs for vertex `u` from a single chunk starting at
edge index `base`. -/
def filterChunkEdges (numE u base : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (a, b) :: rest =>
    let tail := filterChunkEdges numE u (Nat.succ base) rest
    match Nat.beq a u with
    | true => (Nat.shiftLeft 1 b, Nat.shiftLeft 1 (Nat.sub (Nat.sub numE 1) base)) :: tail
    | false =>
      match Nat.beq b u with
      | true => (Nat.shiftLeft 1 a, Nat.shiftLeft 1 (Nat.sub (Nat.sub numE 1) base)) :: tail
      | false => tail

/-- Extract incident `(neighborBit, edgeBit)` pairs for vertex `u` across all edge chunks. -/
def filterAllEdgeChunks (numE u : Nat) : Nat → List (List (Nat × Nat)) → List (Nat × Nat)
  | _, [] => []
  | base, ch :: rest =>
    filterChunkEdges numE u base ch ++ filterAllEdgeChunks numE u (Nat.add base 16) rest

/-- Build ordered adjacency list `[(2^u, nbrs_u) | u ∈ 0 .. fCount - 1]` for red vertices. -/
def buildAdjList (fCount numE : Nat) (edgeChunks : List (List (Nat × Nat))) :
    List (Nat × List (Nat × Nat)) :=
  (List.range fCount).map fun u ↦ (Nat.shiftLeft 1 u, filterAllEdgeChunks numE u 0 edgeChunks)

/-- Find the first uncovered red vertex in `remAdj` under `vMask`, returning its bit `uBit`, its
incident list `nbrs`, and the remaining suffix `rest` of `remAdj`. -/
def findUncoveredRest (vMask : Nat) :
    List (Nat × List (Nat × Nat)) →
      Option (Nat × List (Nat × Nat) × List (Nat × List (Nat × Nat)))
  | [] => none
  | (uBit, nbrs) :: rest =>
    match Nat.beq (Nat.land vMask uBit) 0 with
    | true => some (uBit, nbrs, rest)
    | false => findUncoveredRest vMask rest

/-- Apply `k` packed `1`-byte swap indices from `(remLen, packed)` to edge bitmask `m`. -/
def applyKSwaps (swapTree : Table256 (Nat × Nat)) :
    Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, remLen, packed, m => some (remLen, packed, m)
  | _ + 1, 0, _, _ => none
  | k + 1, remLen + 1, packed, m =>
    match swapTree.get? (Nat.land packed 255) with
    | none => none
    | some (rem, add) =>
      match natSubmask rem m with
      | true =>
        applyKSwaps swapTree k remLen (Nat.shiftRight packed 8) (Nat.lor (Nat.xor m rem) add)
      | false => none

/-- Step sequentially through all uncovered neighbors in `nbrs` for a packed byte stream. -/
def stepNbrs (step : List (Nat × List (Nat × Nat)) → Nat → Nat → Nat → Nat → Option (Nat × Nat))
    (remAdj : List (Nat × List (Nat × Nat))) (vMask uBit eMask : Nat) :
    Nat → Nat → List (Nat × Nat) → Option (Nat × Nat)
  | remLen, packed, [] => some (remLen, packed)
  | remLen, packed, (vBit, eb) :: nbrs =>
    match Nat.beq (Nat.land vMask vBit) 0 with
    | true =>
      match step remAdj remLen packed (Nat.lor (Nat.lor vMask uBit) vBit) (Nat.lor eMask eb) with
      | none => none
      | some (remLen', packed') => stepNbrs step remAdj vMask uBit eMask remLen' packed' nbrs
    | false =>
      stepNbrs step remAdj vMask uBit eMask remLen packed nbrs

/-- Verify a packed little-endian byte stream `(remLen, packed)` against `(remAdj, vMask, eMask)`.
Opcodes:
- `0`: branch on the first uncovered red vertex in `remAdj`.
- `1`: goal leaf (`goalMask != 0` and `goalMask ⊆ eMask`).
- `2`: unique-terminal leaf (`remAdj` has no uncovered red vertices and `eMask == termMask`).
- `3 .. 15`: apply `op - 2` swaps (`1 .. 13` swaps) and check goal or `eMask < m'`.
- `16 .. 255`: apply single swap `op - 16` and check goal or `eMask < m'`. -/
def verifyPacked (swapTree : Table256 (Nat × Nat)) (goalMask termMask : Nat) :
    Nat → List (Nat × List (Nat × Nat)) → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _, _ => none
  | _, _, 0, _, _, _ => none
  | fuel + 1, remAdj, remLen + 1, packed, vMask, eMask =>
    let op := Nat.land packed 255
    let rest := Nat.shiftRight packed 8
    match Nat.beq op 0 with
    | true =>
      match findUncoveredRest vMask remAdj with
      | none => none
      | some (uBit, nbrs, remAdj') =>
        stepNbrs (verifyPacked swapTree goalMask termMask fuel) remAdj' vMask uBit eMask
          remLen rest nbrs
    | false =>
      match Nat.ble 16 op with
      | true =>
        match swapTree.get? (Nat.sub op 16) with
        | none => none
        | some (rem, add) =>
          match natSubmask rem eMask with
          | false => none
          | true =>
            let m' := Nat.lor (Nat.xor eMask rem) add
            match (!(Nat.beq goalMask 0) && natSubmask goalMask m') || Nat.blt eMask m' with
            | true => some (remLen, rest)
            | false => none
      | false =>
        match Nat.ble 3 op && Nat.ble op 15 with
        | true =>
          match applyKSwaps swapTree (Nat.sub op 2) remLen rest eMask with
          | none => none
          | some (remLen', rest', m') =>
            match (!(Nat.beq goalMask 0) && natSubmask goalMask m') || Nat.blt eMask m' with
            | true => some (remLen', rest')
            | false => none
        | false =>
          match Nat.beq op 1 with
          | true =>
            match !(Nat.beq goalMask 0) && natSubmask goalMask eMask with
            | true => some (remLen, rest)
            | false => none
          | false =>
            match Nat.beq op 2 with
            | true =>
              match findUncoveredRest vMask remAdj with
              | none =>
                match !(Nat.beq termMask 0) && Nat.beq eMask termMask with
                | true => some (remLen, rest)
                | false => none
              | some _ => none
            | false => none

/-- Modular certificate tree with packed-byte leaves `.l`, external lemma references `.r`, and
explicit branching `.s`. -/
inductive SubCert : Type
  | l : Nat → Nat → SubCert
  | r : Nat → SubCert
  | s : List SubCert → SubCert

/-- Step across `nbrs` matching uncovered neighbors 1-to-1 against `SubCert` children. -/
def stepSplitNbrs (stepChild : List (Nat × List (Nat × Nat)) → SubCert → Nat → Nat → Bool)
    (remAdj : List (Nat × List (Nat × Nat))) (vMask uBit eMask : Nat) :
    List (Nat × Nat) → List SubCert → Bool
  | [], [] => true
  | [], _ :: _ => false
  | (vBit, eb) :: nbrs, cs =>
    match Nat.beq (Nat.land vMask vBit) 0 with
    | true =>
      match cs with
      | [] => false
      | c :: rest =>
        stepChild remAdj c (Nat.lor (Nat.lor vMask uBit) vBit) (Nat.lor eMask eb) &&
          stepSplitNbrs stepChild remAdj vMask uBit eMask nbrs rest
    | false =>
      stepSplitNbrs stepChild remAdj vMask uBit eMask nbrs cs

/-- Verify a modular `SubCert` tree against `(remAdj, vMask, eMask)`. -/
def verifySubCert (swapTree : Table256 (Nat × Nat)) (goalMask termMask leafFuel : Nat)
    (checkRef : Nat → List (Nat × List (Nat × Nat)) → Nat → Nat → Bool) :
    Nat → List (Nat × List (Nat × Nat)) → SubCert → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | _ + 1, remAdj, .l len packed, vMask, eMask =>
    match verifyPacked swapTree goalMask termMask leafFuel remAdj len packed vMask eMask with
    | some (0, _) => true
    | _ => false
  | _ + 1, remAdj, .r idx, vMask, eMask =>
    checkRef idx remAdj vMask eMask
  | fuel + 1, remAdj, .s children, vMask, eMask =>
    match findUncoveredRest vMask remAdj with
    | none => false
    | some (uBit, nbrs, remAdj') =>
      stepSplitNbrs (verifySubCert swapTree goalMask termMask leafFuel checkRef fuel)
        remAdj' vMask uBit eMask nbrs children

/-! ### 2. Indexed Graph Well-Formedness Checkers -/

/-- Boolean adjacency test on `ℤ × ℤ` in `SimpleGraph.triangularLatticeGraph`. -/
def isTriAdjBool (p q : ℤ × ℤ) : Bool :=
  let dx := p.1 - q.1
  let dy := p.2 - q.2
  (dx == 1 && dy == 0) || (dx == -1 && dy == 0) ||
  (dx == 0 && dy == 1) || (dx == 0 && dy == -1) ||
  (dx == 1 && dy == 1) || (dx == -1 && dy == -1)

theorem isTriAdjBool_eq_true_iff {p q : ℤ × ℤ} :
    isTriAdjBool p q = true ↔ triangularLatticeGraph.Adj p q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  unfold isTriAdjBool
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, triangularLatticeGraph_adj,
    triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
  omega

/-- Structural boolean duplicate-freeness test avoiding deep `List.Nodup` decidability terms. -/
def listNoDupBool {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNoDupBool xs

/-- Check that `verts` is duplicate-free (`Nodup`), `fCount ≤ verts.length`, `edgeChunks` has valid
`16`-chunk shape with `edgeChunks.length ≤ 16` and `1 ≤ numE ≤ 256`, every edge `(u, v)` has
`u < v < verts.length` and connects adjacent lattice points in `triangularLatticeGraph`, and every
adjacent pair `{verts[u], verts[v]}` in `verts` with `u < v` appears in `edgeChunks.flatten`. -/
def checkCoverGraph (verts : List (ℤ × ℤ)) (fCount : Nat)
    (edgeChunks : List (List (Nat × Nat))) : Bool :=
  let flat := edgeChunks.flatten
  let numE := chunksLen edgeChunks
  listNoDupBool verts &&
  Nat.ble fCount verts.length &&
  checkChunksShape edgeChunks &&
  Nat.ble edgeChunks.length 16 &&
  Nat.ble 1 numE && Nat.ble numE 256 &&
  listNoDupBool flat &&
  flat.all (fun (u, v) ↦
    match verts[u]?, verts[v]? with
    | some p, some q => Nat.blt u v && isTriAdjBool p q
    | _, _ => false) &&
  (List.range verts.length).all fun u ↦
    (List.range verts.length).all fun v ↦
      match verts[u]?, verts[v]? with
      | some p, some q =>
        if Nat.blt u v && isTriAdjBool p q then
          flat.contains (u, v)
        else true
      | _, _ => true

/-- Build the swap bitmask lookup table from `rawSwapChunks` and `numE`. -/
def buildSwapMaskTable (numE : Nat)
    (rawSwapChunks : List (List (Nat × Nat × Nat × Nat))) : Table256 (Nat × Nat) :=
  (Table256.ofChunks16 rawSwapChunks).map fun (e1, e2, e3, e4) ↦
    (Nat.lor (Nat.shiftLeft 1 (Nat.sub (Nat.sub numE 1) e1))
             (Nat.shiftLeft 1 (Nat.sub (Nat.sub numE 1) e2)),
     Nat.lor (Nat.shiftLeft 1 (Nat.sub (Nat.sub numE 1) e3))
             (Nat.shiftLeft 1 (Nat.sub (Nat.sub numE 1) e4)))

/-- Convert an edge bitmask `mask` into the `Finset` of `2`-element domino `Finset`s on `ℤ × ℤ`
corresponding to set bits `numE - 1 - ei` for `ei < flat.length`. -/
def dominoSetOfMask (verts : List (ℤ × ℤ)) (flat : List (Nat × Nat)) (mask : Nat) :
    Finset (Finset (ℤ × ℤ)) :=
  let numE := flat.length
  ((Finset.range numE).filter fun ei ↦ mask.testBit (numE - 1 - ei)).biUnion fun ei ↦
    match flat[ei]? with
    | some (u, v) =>
      match verts[u]?, verts[v]? with
      | some p, some q => {{p, q}}
      | _, _ => ∅
    | none => ∅

/-- Membership witness for a single edge index `ei` in `dominoSetOfMask`, avoiding full-range
`Finset` decidability reduction. -/
theorem mem_dominoSetOfMask_of_edge {verts : List (ℤ × ℤ)} {flat : List (Nat × Nat)} {mask : Nat}
    {ei u v : Nat} {p q : ℤ × ℤ}
    (hei : ei < flat.length) (hbit : mask.testBit (flat.length - 1 - ei) = true)
    (he : flat[ei]? = some (u, v)) (hp : verts[u]? = some p) (hq : verts[v]? = some q) :
    ({p, q} : Finset (ℤ × ℤ)) ∈ dominoSetOfMask verts flat mask := by
  unfold dominoSetOfMask
  exact Finset.mem_biUnion.mpr
    ⟨ei, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hei, hbit⟩, by simp [he, hp, hq]⟩




private abbrev Dist2 (C : Finset (ℤ × ℤ)) :=
  {P : Finpartition C // triangularLatticeGraph.IsDistricting C 2 P}

private structure CoverGraphProps (verts : List (ℤ × ℤ)) (fCount : Nat)
    (edgeChunks : List (List (Nat × Nat))) : Prop where
  nodup_verts : verts.Nodup
  fCount_le : fCount ≤ verts.length
  shape : checkChunksShape edgeChunks = true
  chunks_le : edgeChunks.length ≤ 16
  nodup_flat : edgeChunks.flatten.Nodup
  edge_valid : ∀ {ei u v : Nat}, edgeChunks.flatten[ei]? = some (u, v) →
    u < v ∧ v < verts.length ∧
      ∃ p q, verts[u]? = some p ∧ verts[v]? = some q ∧ triangularLatticeGraph.Adj p q
  adj_complete : ∀ {u v : Nat} {p q : ℤ × ℤ}, u < v → verts[u]? = some p →
    verts[v]? = some q → triangularLatticeGraph.Adj p q → (u, v) ∈ edgeChunks.flatten

private lemma nodup_of_listNoDupBool {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, listNoDupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    simp only [listNoDupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr
      ⟨fun hm ↦ Bool.false_ne_true (h.1.symm.trans (List.contains_iff_mem.mpr hm)),
        nodup_of_listNoDupBool h.2⟩

private lemma checkCoverGraph_props {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : checkCoverGraph verts fCount edgeChunks = true) :
    CoverGraphProps verts fCount edgeChunks := by
  unfold checkCoverGraph at hg
  simp only [Bool.and_eq_true, Nat.ble_eq, chunksLen_eq,
    List.all_eq_true, List.mem_range] at hg
  rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨hnv, hfl⟩, hsh⟩, hcl⟩, _⟩, _⟩, hnf⟩, hall_e⟩, hall_uv⟩
  refine ⟨nodup_of_listNoDupBool hnv, hfl, hsh, hcl, nodup_of_listNoDupBool hnf,
    fun {ei u v} hget ↦ ?_, fun {u v p q} huv hpu hpv hadj ↦ ?_⟩
  · have he := hall_e (u, v) (List.mem_of_getElem? hget)
    cases hpu : verts[u]? with | none => simp [hpu] at he | some p =>
    cases hpv : verts[v]? with | none => simp [hpu, hpv] at he | some q =>
    rw [hpu, hpv] at he; simp only [Bool.and_eq_true, Nat.blt_eq, isTriAdjBool_eq_true_iff] at he
    exact ⟨he.1, (List.getElem?_eq_some_iff.mp hpv).1, p, q, rfl, rfl, he.2⟩
  · have hcond : u.blt v = true ∧ isTriAdjBool p q = true :=
      ⟨Nat.blt_eq.mpr huv, isTriAdjBool_eq_true_iff.mpr hadj⟩
    simpa [hpu, hpv, hcond, List.contains_iff_mem] using
      hall_uv u (List.getElem?_eq_some_iff.mp hpu).1 v (List.getElem?_eq_some_iff.mp hpv).1

private lemma land_two_pow_eq_zero_iff (m k : Nat) :
    Nat.beq (Nat.land m (Nat.shiftLeft 1 k)) 0 = true ↔ m.testBit k = false := by
  rw [Nat.beq_eq]; change m &&& (1 <<< k) = 0 ↔ _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow]; cases m.testBit k <;> simp

private lemma natSubmask_eq_true_iff {sub sup : Nat} :
    natSubmask sub sup = true ↔ ∀ i, sub.testBit i = true → sup.testBit i = true := by
  simp only [natSubmask, Nat.beq_eq]; change sub &&& sup = sub ↔ _
  exact ⟨fun h i hi ↦ by simpa [Nat.testBit_and, hi] using congrArg (·.testBit i) h,
    fun h ↦ Nat.eq_of_testBit_eq fun i ↦ by
      simp only [Nat.testBit_and]; cases hs : sub.testBit i <;> simp [hs, h i]⟩

private lemma two_pow_or_testBit (a b k : Nat) :
    (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)).testBit k = decide (k = a ∨ k = b) := by
  change ((1 <<< a) ||| (1 <<< b)).testBit k = _
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
    Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases ha : k = a <;> by_cases hb : k = b <;> simp [ha, hb, Ne.symm]

private lemma testBit_and_zero_iff (x y i : Nat) (h : Nat.land x y = 0) :
    ¬ (x.testBit i = true ∧ y.testBit i = true) := fun ⟨hx, hy⟩ ↦ by
  have hi := congrArg (·.testBit i) h
  change (x &&& y).testBit i = (0 : Nat).testBit i at hi; simp [Nat.testBit_and, hx, hy] at hi

private lemma filterChunkEdges_complete (numE u : Nat) :
    ∀ (b : Nat) (c : List (Nat × Nat)) (k v : Nat),
      (c[k]? = some (u, v) ∨ c[k]? = some (v, u)) →
      (Nat.shiftLeft 1 v, Nat.shiftLeft 1 (numE - 1 - (b + k))) ∈ filterChunkEdges numE u b c
  | _, [], _, _, h => by simp at h
  | b, (x, y) :: _, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rw [filterChunkEdges.eq_2]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [Nat.beq_refl]
    · cases hvu : Nat.beq x y <;> [simp [Nat.beq_refl]; (rw [Nat.beq_eq.mp hvu]; simp)]
  | b, (x, y) :: r, k + 1, v, h => by
    have ih := filterChunkEdges_complete numE u (b + 1) r k v (by simpa using h)
    rw [show b + 1 + k = b + (k + 1) by omega] at ih
    rw [filterChunkEdges.eq_2, show Nat.succ b = b + 1 from rfl]
    cases Nat.beq x u <;> dsimp only <;>
      [cases Nat.beq y u <;> [exact ih; exact List.mem_cons_of_mem _ ih];
       exact List.mem_cons_of_mem _ ih]

private lemma filterAllEdgeChunks_complete (numE u : Nat) :
    ∀ (base : Nat) (chunks : List (List (Nat × Nat))) (ei v : Nat),
      checkChunksShape chunks = true →
      (chunks.flatten[ei]? = some (u, v) ∨ chunks.flatten[ei]? = some (v, u)) →
      (Nat.shiftLeft 1 v, Nat.shiftLeft 1 (numE - 1 - (base + ei))) ∈
        filterAllEdgeChunks numE u base chunks
  | _, [], _, _, _, h => by simp at h
  | base, [ch], ei, v, _, h => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
    exact List.mem_append_left _ (filterChunkEdges_complete numE u base ch ei v h)
  | base, ch :: c2 :: r, ei, v, hsh, h => by
    simp only [checkChunksShape, Bool.and_eq_true, Nat.beq_eq] at hsh
    rw [List.flatten_cons] at h; rw [filterAllEdgeChunks.eq_2]; by_cases hlt : ei < 16
    · rw [List.getElem?_append_left (by omega)] at h
      exact List.mem_append_left _ (filterChunkEdges_complete numE u base ch ei v h)
    · rw [List.getElem?_append_right (by omega), hsh.1] at h
      have hr := filterAllEdgeChunks_complete numE u (base + 16) (c2 :: r) (ei - 16) v hsh.2 h
      rw [show base + 16 + (ei - 16) = base + ei by omega] at hr
      exact List.mem_append_right _ hr

private def dominoOfEdge (verts : List (ℤ × ℤ)) (flat : List (Nat × Nat)) (ei : Nat) :
    Finset (ℤ × ℤ) :=
  match flat[ei]? with
  | some (u, v) => match verts[u]?, verts[v]? with | some p, some q => {p, q} | _, _ => ∅
  | none => ∅

private lemma edge_valid_of_lt {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {ei : Nat} (hlt : ei < edgeChunks.flatten.length) :
    ∃ u v p q, edgeChunks.flatten[ei]? = some (u, v) ∧ u < v ∧ v < verts.length ∧
      verts[u]? = some p ∧ verts[v]? = some q ∧ triangularLatticeGraph.Adj p q ∧
      dominoOfEdge verts edgeChunks.flatten ei = {p, q} := by
  have hget : edgeChunks.flatten[ei]? = some (edgeChunks.flatten[ei].1, edgeChunks.flatten[ei].2) :=
    List.getElem?_eq_some_iff.mpr ⟨hlt, Prod.mk.eta.symm⟩
  obtain ⟨huv, hv, p, q, hpu, hpv, hadj⟩ := hg.edge_valid hget
  refine ⟨_, _, p, q, hget, huv, hv, hpu, hpv, hadj, ?_⟩
  dsimp [dominoOfEdge]; rw [hget]; dsimp; rw [hpu, hpv]

private lemma mem_dominoSetOfMask_iff {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {mask : Nat} {D : Finset (ℤ × ℤ)} :
    D ∈ dominoSetOfMask verts edgeChunks.flatten mask ↔ ∃ ei < edgeChunks.flatten.length,
      mask.testBit (edgeChunks.flatten.length - 1 - ei) = true ∧
      D = dominoOfEdge verts edgeChunks.flatten ei := by
  unfold dominoSetOfMask; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨ei, ⟨hlt, hbit⟩, hm⟩ ↦ ⟨ei, hlt, hbit, ?_⟩,
    fun ⟨ei, hlt, hbit, hD⟩ ↦ ⟨ei, ⟨hlt, hbit⟩, ?_⟩⟩ <;>
    obtain ⟨_, _, _, _, hget, _, _, hpu, hpv, _, hdom⟩ := edge_valid_of_lt hg hlt
  · rw [hget] at hm; dsimp only at hm; rw [hpu, hpv] at hm
    exact (Finset.mem_singleton.mp hm).trans hdom.symm
  · rw [hD, hdom, hget]; dsimp only; rw [hpu, hpv]; exact Finset.mem_singleton_self _

private lemma verts_idx_inj {verts : List (ℤ × ℤ)} (hn : verts.Nodup) {i j : Nat}
    {z : ℤ × ℤ} (hi : verts[i]? = some z) (hj : verts[j]? = some z) : i = j :=
  have ⟨hi', h1⟩ := List.getElem?_eq_some_iff.mp hi
  have ⟨hj', h2⟩ := List.getElem?_eq_some_iff.mp hj
  (hn.getElem_inj_iff (hi := hi') (hj := hj')).mp (h1.trans h2.symm)

private lemma verts_pair_mem_iff {verts : List (ℤ × ℤ)} {x y : Nat} {px py z : ℤ × ℤ}
    (hx : verts[x]? = some px) (hy : verts[y]? = some py) :
    z ∈ ({px, py} : Finset (ℤ × ℤ)) ↔ ∃ k, verts[k]? = some z ∧ (k = x ∨ k = y) :=
  ⟨fun hz ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ ⟨_, h ▸ hx, .inl rfl⟩)
    (fun h ↦ ⟨_, Finset.mem_singleton.mp h ▸ hy, .inr rfl⟩),
   fun ⟨_, hk, h⟩ ↦ h.elim (fun e ↦ by subst e; simp [Option.some.inj (hx.symm.trans hk)])
    (fun e ↦ by subst e; simp [Option.some.inj (hy.symm.trans hk)])⟩

private lemma dominoOfEdge_inj {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {e1 e2 : Nat} (h1 : e1 < edgeChunks.flatten.length) (h2 : e2 < edgeChunks.flatten.length)
    (heq : dominoOfEdge verts edgeChunks.flatten e1 = dominoOfEdge verts edgeChunks.flatten e2) :
    e1 = e2 := by
  obtain ⟨u1, v1, x1, y1, hg1, hu1, _, hx1, hy1, _, hd1⟩ := edge_valid_of_lt hg h1
  obtain ⟨u2, v2, x2, y2, hg2, hu2, _, hx2, hy2, _, hd2⟩ := edge_valid_of_lt hg h2
  rw [hd1, hd2] at heq
  obtain ⟨k1, hk1, h12⟩ := (verts_pair_mem_iff hx2 hy2).mp (heq ▸ Finset.mem_insert_self x1 {y1})
  obtain ⟨k2, hk2, h22⟩ :=
    (verts_pair_mem_iff hx2 hy2).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y1))
  have hk1_eq := verts_idx_inj hg.nodup_verts hx1 hk1
  have hk2_eq := verts_idx_inj hg.nodup_verts hy1 hk2
  have huv : (u1, v1) = (u2, v2) := by
    rcases h12 with rfl | rfl <;> rcases h22 with rfl | rfl <;>
      first | exact Prod.ext hk1_eq hk2_eq | omega
  exact (hg.nodup_flat.getElem_inj_iff (hi := h1) (hj := h2)).mp
    (Option.some.inj ((List.getElem?_eq_some_iff.mpr ⟨h1, rfl⟩).symm.trans
      (hg1.trans (congrArg some huv) |>.trans hg2.symm) |>.trans
      (List.getElem?_eq_some_iff.mpr ⟨h2, rfl⟩)))

private lemma exists_edge_of_part {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {C : Finset (ℤ × ℤ)} (hCA : C ⊆ verts.toFinset) {P : Dist2 C}
    {D : Finset (ℤ × ℤ)} (hD : D ∈ P.1.parts) :
    ∃ ei < edgeChunks.flatten.length, D = dominoOfEdge verts edgeChunks.flatten ei ∧
      ∃ u v p q, edgeChunks.flatten[ei]? = some (u, v) ∧
        verts[u]? = some p ∧ verts[v]? = some q ∧ D = {p, q} := by
  obtain ⟨p, q, hadj, rfl⟩ := isDistricting_two_iff.mp P.2 D hD
  obtain ⟨u, hu, hpu⟩ := List.mem_iff_getElem.mp
    (List.mem_toFinset.mp (hCA (P.1.le hD (Finset.mem_insert_self p {q}))))
  obtain ⟨v, hv, hqv⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp
    (hCA (P.1.le hD (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))))
  have hpu' := List.getElem?_eq_some_iff.mpr ⟨hu, hpu⟩
  have hqv' := List.getElem?_eq_some_iff.mpr ⟨hv, hqv⟩
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hadj.ne (Option.some.inj (by
      rw [← hpu', ← hqv', congrArg (fun x ↦ verts[x]?) h]))) with huv | hvu
  · obtain ⟨ei, hei, hg0⟩ := List.mem_iff_getElem.mp (hg.adj_complete huv hpu' hqv' hadj)
    have hg' := List.getElem?_eq_some_iff.mpr ⟨hei, hg0⟩
    exact ⟨ei, hei, by simp [dominoOfEdge, hg', hpu', hqv'], u, v, p, q, hg', hpu', hqv', rfl⟩
  · obtain ⟨ei, hei, hg0⟩ := List.mem_iff_getElem.mp (hg.adj_complete hvu hqv' hpu' hadj.symm)
    have hg' := List.getElem?_eq_some_iff.mpr ⟨hei, hg0⟩
    exact ⟨ei, hei, by simp [dominoOfEdge, hg', hpu', hqv', Finset.pair_comm],
      v, u, q, p, hg', hqv', hpu', Finset.pair_comm p q⟩

private def tilingMask (verts : List (ℤ × ℤ)) (flat : List (Nat × Nat)) {C : Finset (ℤ × ℤ)}
    (P : Dist2 C) : Nat :=
  ∑ b ∈ (Finset.range flat.length).filter
    (fun b ↦ dominoOfEdge verts flat (flat.length - 1 - b) ∈ P.1.parts), 2 ^ b

private lemma testBit_tilingMask (verts : List (ℤ × ℤ)) (flat : List (Nat × Nat))
    {C : Finset (ℤ × ℤ)} (P : Dist2 C) (b : Nat) : (tilingMask verts flat P).testBit b =
      decide (b < flat.length ∧ dominoOfEdge verts flat (flat.length - 1 - b) ∈ P.1.parts) := by
  unfold tilingMask; simp [Nat.testBit_sum_two_pow]

private lemma dominoSetOfMask_tilingMask {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {C : Finset (ℤ × ℤ)} (hCA : C ⊆ verts.toFinset) (P : Dist2 C) :
    dominoSetOfMask verts edgeChunks.flatten (tilingMask verts edgeChunks.flatten P) =
      P.1.parts := by
  ext D; rw [mem_dominoSetOfMask_iff hg]
  refine ⟨fun ⟨ei, hlt, hbit, hD⟩ ↦ ?_, fun hD ↦ ?_⟩
  · subst hD; rw [testBit_tilingMask, decide_eq_true_eq] at hbit; have h2 := hbit.2
    rwa [show edgeChunks.flatten.length - 1 - (edgeChunks.flatten.length - 1 - ei) = ei by omega]
      at h2
  · obtain ⟨ei, hlt, hD_eq, _⟩ := exists_edge_of_part hg hCA hD
    refine ⟨ei, hlt, (testBit_tilingMask _ _ _ _).trans (decide_eq_true ⟨by omega, ?_⟩), hD_eq⟩
    rwa [show edgeChunks.flatten.length - 1 - (edgeChunks.flatten.length - 1 - ei) = ei by omega,
      ← hD_eq]

private lemma dominoSetOfMask_subset_of_natSubmask {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {C : Finset (ℤ × ℤ)} (hCA : C ⊆ verts.toFinset) {P : Dist2 C}
    {sub : Nat} (hsub : natSubmask sub (tilingMask verts edgeChunks.flatten P) = true) :
    dominoSetOfMask verts edgeChunks.flatten sub ⊆ P.1.parts := by
  rw [← dominoSetOfMask_tilingMask hg hCA P]; intro D hD
  rw [mem_dominoSetOfMask_iff hg] at hD ⊢; obtain ⟨ei, hlt, hbit, rfl⟩ := hD
  exact ⟨ei, hlt, natSubmask_eq_true_iff.mp hsub _ hbit, rfl⟩

private def EdgeVertSet (flat : List (Nat × Nat)) (m k : Nat) : Prop :=
  ∃ ei < flat.length, m.testBit (flat.length - 1 - ei) = true ∧
    ∃ u v, flat[ei]? = some (u, v) ∧ (k = u ∨ k = v)

private lemma edgeVertSet_or {flat : List (Nat × Nat)} {m₁ m₂ k : Nat} :
    EdgeVertSet flat (Nat.lor m₁ m₂) k ↔ EdgeVertSet flat m₁ k ∨ EdgeVertSet flat m₂ k := by
  refine ⟨fun ⟨ei, hlt, htb, u, v, hg, hk⟩ ↦ ?_, fun h ↦ h.elim
    (fun ⟨ei, hlt, htb, u, v, hg, hk⟩ ↦ ⟨ei, hlt, by change (m₁ ||| m₂).testBit _ = _; simp [htb],
      u, v, hg, hk⟩)
    (fun ⟨ei, hlt, htb, u, v, hg, hk⟩ ↦ ⟨ei, hlt, by change (m₁ ||| m₂).testBit _ = _; simp [htb],
      u, v, hg, hk⟩)⟩
  change (m₁ ||| m₂).testBit _ = true at htb; rw [Nat.testBit_or, Bool.or_eq_true] at htb
  exact htb.elim (fun h ↦ .inl ⟨ei, hlt, h, u, v, hg, hk⟩) (fun h ↦ .inr ⟨ei, hlt, h, u, v, hg, hk⟩)

private lemma edgeVertSet_two_pow {flat : List (Nat × Nat)} {ei a b k : Nat}
    (hei : ei < flat.length) (hget : flat[ei]? = some (a, b)) :
    EdgeVertSet flat (Nat.shiftLeft 1 (flat.length - 1 - ei)) k ↔ k = a ∨ k = b := by
  refine ⟨fun ⟨e', _, htb, _, _, hg, hk⟩ ↦ ?_, fun hk ↦ ⟨ei, hei, ?_, a, b, hget, hk⟩⟩
  · change (1 <<< (flat.length - 1 - ei)).testBit (flat.length - 1 - e') = true at htb
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
    obtain rfl : e' = ei := by omega
    rcases Option.some.inj (hget.symm.trans hg) with ⟨rfl, rfl⟩; exact hk
  · change (1 <<< (flat.length - 1 - ei)).testBit (flat.length - 1 - ei) = true
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp

private lemma single_swap_reCom {C : Finset (ℤ × ℤ)} (P : Dist2 C) {p q r t a b c d : ℤ × ℤ}
    (hD₁ : ({a, b} : Finset (ℤ × ℤ)) ∈ P.1.parts) (hD₂ : ({c, d} : Finset (ℤ × ℤ)) ∈ P.1.parts)
    (hne : ({a, b} : Finset (ℤ × ℤ)) ≠ {c, d}) (hpq : triangularLatticeGraph.Adj p q)
    (hrt : triangularLatticeGraph.Adj r t) (hdisj' : Disjoint ({p, q} : Finset (ℤ × ℤ)) {r, t})
    (hunion' : ({p, q} : Finset (ℤ × ℤ)) ∪ {r, t} = {a, b} ∪ {c, d})
    (hdiff : ({p, q} : Finset (ℤ × ℤ)) ≠ {a, b} ∧ ({p, q} : Finset (ℤ × ℤ)) ≠ {c, d}) :
    ∃ Q : Dist2 C, (triangularLatticeGraph.reComMetagraph C 2).Adj P Q ∧
      Q.1.parts = insert {p, q} (insert {r, t} ((P.1.parts.erase {a, b}).erase {c, d})) := by
  let D₁ : Finset (ℤ × ℤ) := {a, b}; let D₂ : Finset (ℤ × ℤ) := {c, d}
  let D₁' : Finset (ℤ × ℤ) := {p, q}; let D₂' : Finset (ℤ × ℤ) := {r, t}
  have hrest : ∀ Z ∈ (P.1.parts.erase D₁).erase D₂, Disjoint Z D₁' ∧ Disjoint Z D₂' := fun Z hZ ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hZ
    have hsub : Disjoint Z (D₁ ∪ D₂) :=
      Finset.disjoint_union_right.mpr ⟨P.1.disjoint hZ.2.2 hD₁ hZ.2.1, P.1.disjoint hZ.2.2 hD₂ hZ.1⟩
    rwa [← hunion', Finset.disjoint_union_right] at hsub
  let Q : Finpartition C :=
    { parts := insert D₁' (insert D₂' ((P.1.parts.erase D₁).erase D₂))
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun X hX Y hY hXY ↦ by
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hX hY
        rcases hX with rfl | rfl | hX <;> rcases hY with rfl | rfl | hY <;> first
          | exact (hXY rfl).elim | exact hdisj' | exact hdisj'.symm
          | exact (hrest _ ‹_›).1 | exact (hrest _ ‹_›).2
          | exact (hrest _ ‹_›).1.symm | exact (hrest _ ‹_›).2.symm
          | exact P.1.disjoint (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX))
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY)) hXY
      sup_parts := by
        have hsup : ∀ X Y (S : Finset (Finset (ℤ × ℤ))),
            (insert X (insert Y S)).sup id = (X ∪ Y) ⊔ S.sup id := fun X Y S ↦ by
          rw [Finset.sup_insert, Finset.sup_insert, id_eq, id_eq, ← sup_assoc]
        rw [hsup, hunion', ← hsup, Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hD₂⟩),
          Finset.insert_erase hD₁, P.1.sup_parts]
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨(Finset.insert_nonempty p {q}).ne_empty.symm,
          (Finset.insert_nonempty r {t}).ne_empty.symm, fun h ↦ P.1.empty_notMem_parts h.2.2⟩ }
  have hQdist : triangularLatticeGraph.IsDistricting C 2 Q :=
    isDistricting_two_iff.mpr fun D hD ↦ by
    rcases Finset.mem_insert.mp hD with rfl | hD; · exact ⟨p, q, hpq, rfl⟩
    rcases Finset.mem_insert.mp hD with rfl | hD; · exact ⟨r, t, hrt, rfl⟩
    exact isDistricting_two_iff.mp P.2 D (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD))
  have hPQ_ne : P ≠ ⟨Q, hQdist⟩ := fun heq ↦ by
    have hm : D₁' ∈ P.1.parts := congrArg (·.1.parts) heq ▸ Finset.mem_insert_self D₁' _
    have hp_in : p ∈ D₁' := Finset.mem_insert_self p _
    exact (Finset.mem_union.mp (hunion' ▸ Finset.mem_union_left _ hp_in)).elim
      (Finset.disjoint_left.mp (P.1.disjoint hm hD₁ hdiff.1) hp_in)
      (Finset.disjoint_left.mp (P.1.disjoint hm hD₂ hdiff.2) hp_in)
  have hcross : ∃ u ∈ D₁, ∃ v ∈ D₂, triangularLatticeGraph.Adj u v := by
    have hmem : ∀ z ∈ D₁', z ∈ D₁ ∪ D₂ := fun z hz ↦ hunion' ▸ Finset.mem_union_left _ hz
    rcases Finset.mem_union.mp (hmem p (Finset.mem_insert_self p _)) with hp1 | hp2 <;>
      rcases Finset.mem_union.mp (hmem q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
        with hq1 | hq2
    · exact (hdiff.1 (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hp1 (Finset.singleton_subset_iff.mpr hq1))
        (by rw [P.2.card_part hD₁, Finset.card_pair hpq.ne]))).elim
    · exact ⟨p, hp1, q, hq2, hpq⟩
    · exact ⟨q, hq1, p, hp2, hpq.symm⟩
    · exact (hdiff.2 (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hp2 (Finset.singleton_subset_iff.mpr hq2))
        (by rw [P.2.card_part hD₂, Finset.card_pair hpq.ne]))).elim
  refine ⟨⟨Q, hQdist⟩, reComMetagraph_adj_iff.mpr ⟨hPQ_ne, D₁, hD₁, D₂, hD₂, hne, hcross,
    D₁', D₂', hdisj', hunion', ?_, ?_, Finset.card_pair hpq.ne,
    Finset.card_pair hrt.ne, rfl⟩, rfl⟩ <;>
    (rw [Finset.coe_insert, Finset.coe_singleton]; exact induce_pair_connected_of_adj ‹_›)

private def PartialMatchingState (verts : List (ℤ × ℤ)) (flat : List (Nat × Nat))
    {C : Finset (ℤ × ℤ)} (P : Dist2 C) (vMask eMask remMask : Nat) : Prop :=
  tilingMask verts flat P = Nat.lor eMask remMask ∧ Nat.land eMask remMask = 0 ∧
  (∀ k, vMask.testBit k = true ↔ EdgeVertSet flat eMask k) ∧
  (∀ k, EdgeVertSet flat eMask k → ¬ EdgeVertSet flat remMask k)

private lemma testBit_tiling_of_or {verts : List (ℤ × ℤ)} {flat : List (Nat × Nat)}
    {C : Finset (ℤ × ℤ)} {P : Dist2 C} {m r : Nat}
    (hM : tilingMask verts flat P = Nat.lor m r) {e0 u0 v0 : Nat}
    {px py : ℤ × ℤ} (he0 : flat[e0]? = some (u0, v0))
    (hx : verts[u0]? = some px) (hy : verts[v0]? = some py)
    (hb : m.testBit (flat.length - 1 - e0) = true ∨ r.testBit (flat.length - 1 - e0) = true) :
    ({px, py} : Finset (ℤ × ℤ)) ∈ P.1.parts := by
  have hlt := (List.getElem?_eq_some_iff.mp he0).1
  have hbit : (tilingMask verts flat P).testBit (flat.length - 1 - e0) = true := by
    rw [hM]; change (m ||| r).testBit _ = true
    rcases hb with h | h <;> simp [h]
  rw [testBit_tilingMask, decide_eq_true_eq] at hbit; have h2 := hbit.2
  rw [show flat.length - 1 - (flat.length - 1 - e0) = e0 by omega] at h2
  have hdom : dominoOfEdge verts flat e0 = {px, py} := by
    dsimp [dominoOfEdge]; rw [he0]; dsimp; rw [hx, hy]
  rwa [hdom] at h2

private lemma checkOneSwap_spec {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {rawSwapChunks : List (List (Nat × Nat × Nat × Nat))}
    (hSwaps : (Table256.ofChunks16 rawSwapChunks).all
      (checkOneSwap (Table256.ofChunks16 edgeChunks)) = true)
    {sIdx rem add : Nat}
    (hget : (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks).get? sIdx = some (rem, add)) :
    ∃ e1 e2 e3 e4 a b c d u3 v3 u4 v4 : Nat,
      rem = Nat.lor (Nat.shiftLeft 1 (edgeChunks.flatten.length - 1 - e1))
                    (Nat.shiftLeft 1 (edgeChunks.flatten.length - 1 - e2)) ∧
      add = Nat.lor (Nat.shiftLeft 1 (edgeChunks.flatten.length - 1 - e3))
                    (Nat.shiftLeft 1 (edgeChunks.flatten.length - 1 - e4)) ∧
      edgeChunks.flatten[e1]? = some (a, b) ∧ edgeChunks.flatten[e2]? = some (c, d) ∧
      edgeChunks.flatten[e3]? = some (u3, v3) ∧ edgeChunks.flatten[e4]? = some (u4, v4) ∧
      e1 ≠ e2 ∧ (e1 ≠ e3 ∨ e2 ≠ e4) ∧ (e1 ≠ e4 ∨ e2 ≠ e3) ∧
      (∀ k, ¬ ((k = u3 ∨ k = v3) ∧ (k = u4 ∨ k = v4))) ∧
      (∀ k, (k = a ∨ k = b) ∨ (k = c ∨ k = d) ↔ (k = u3 ∨ k = v3) ∨ (k = u4 ∨ k = v4)) := by
  unfold buildSwapMaskTable at hget; rw [Table256.get?_map, chunksLen_eq] at hget
  obtain ⟨⟨e1, e2, e3, e4⟩, hraw, hget_eq⟩ := Option.map_eq_some_iff.mp hget
  rcases Prod.mk.inj hget_eq with ⟨hrem_eq, hadd_eq⟩
  have hchk := Table256.all_get? hSwaps hraw; dsimp only [checkOneSwap] at hchk
  simp only [Table256.get?_ofChunks16 hg.shape hg.chunks_le] at hchk
  cases he1 : edgeChunks.flatten[e1]? with | none => simp [he1] at hchk | some uv1 =>
  cases he2 : edgeChunks.flatten[e2]? with | none => simp [he1, he2] at hchk | some uv2 =>
  cases he3 : edgeChunks.flatten[e3]? with | none => simp [he1, he2, he3] at hchk | some uv3 =>
  cases he4 : edgeChunks.flatten[e4]? with | none => simp [he1, he2, he3, he4] at hchk | some uv4 =>
  rcases uv1 with ⟨a, b⟩; rcases uv2 with ⟨c, d⟩; rcases uv3 with ⟨u3, v3⟩; rcases uv4 with ⟨u4, v4⟩
  rw [he1, he2, he3, he4] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hne12, _⟩, hdiff_b⟩, _⟩, hd34_b⟩, hunion_b⟩
  refine ⟨e1, e2, e3, e4, a, b, c, d, u3, v3, u4, v4, hrem_eq.symm, hadd_eq.symm,
    he1, he2, he3, he4, fun h ↦ by simp [h] at hne12,
    hdiff_b.1.imp (fun h e ↦ by simp [e] at h) (fun h e ↦ by simp [e] at h),
    hdiff_b.2.imp (fun h e ↦ by simp [e] at h) (fun h e ↦ by simp [e] at h), fun k hk ↦ ?_,
    fun k ↦ ?_⟩
  · have h1 := congrArg (·.testBit k) (Nat.beq_eq.mp hd34_b)
    change ((Nat.lor (Nat.shiftLeft 1 u3) (Nat.shiftLeft 1 v3)) &&&
      (Nat.lor (Nat.shiftLeft 1 u4) (Nat.shiftLeft 1 v4))).testBit k = (0 : Nat).testBit k at h1
    simp only [Nat.testBit_and, two_pow_or_testBit, Nat.zero_testBit, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at h1; exact h1.elim (· hk.1) (· hk.2)
  · have h1 := congrArg (·.testBit k) (Nat.beq_eq.mp hunion_b)
    change ((Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) |||
      (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 d))).testBit k =
      ((Nat.lor (Nat.shiftLeft 1 u3) (Nat.shiftLeft 1 v3)) |||
      (Nat.lor (Nat.shiftLeft 1 u4) (Nat.shiftLeft 1 v4))).testBit k at h1
    simp only [Nat.testBit_or, two_pow_or_testBit] at h1
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using Bool.eq_iff_iff.mp h1

private lemma single_swap_sound {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {rawSwapChunks : List (List (Nat × Nat × Nat × Nat))}
    (hSwaps : (Table256.ofChunks16 rawSwapChunks).all
      (checkOneSwap (Table256.ofChunks16 edgeChunks)) = true)
    {C : Finset (ℤ × ℤ)} {P : Dist2 C} {vMask m remMask sIdx rem add : Nat}
    (hst : PartialMatchingState verts edgeChunks.flatten P vMask m remMask)
    (hget : (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks).get? sIdx = some (rem, add))
    (hsub : natSubmask rem m = true) :
    ∃ Q : Dist2 C, (triangularLatticeGraph.reComMetagraph C 2).Adj P Q ∧
      PartialMatchingState verts edgeChunks.flatten Q vMask
        (Nat.lor (Nat.xor m rem) add) remMask := by
  obtain ⟨e1, e2, e3, e4, a, b, c, d, u3, v3, u4, v4, hrem_eq, hadd_eq,
    he1, he2, he3, he4, hne12, hdiff1, hdiff2, hd34_idx, hvm_iff⟩ :=
    checkOneSwap_spec hg hSwaps hget
  have he1_lt := (List.getElem?_eq_some_iff.mp he1).1
  have he2_lt := (List.getElem?_eq_some_iff.mp he2).1
  have he3_lt := (List.getElem?_eq_some_iff.mp he3).1
  have he4_lt := (List.getElem?_eq_some_iff.mp he4).1
  obtain ⟨_, _, pa, pb, hpa, hpb, _⟩ := hg.edge_valid he1
  obtain ⟨_, _, pc, pd, hpc, hpd, _⟩ := hg.edge_valid he2
  obtain ⟨_, _, p3, q3, hp3, hq3, hadj3⟩ := hg.edge_valid he3
  obtain ⟨_, _, p4, q4, hp4, hq4, hadj4⟩ := hg.edge_valid he4
  let numE := edgeChunks.flatten.length
  let b1 := numE - 1 - e1; let b2 := numE - 1 - e2; let b3 := numE - 1 - e3; let b4 := numE - 1 - e4
  have hrem_tb : ∀ i, rem.testBit i = decide (i = b1 ∨ i = b2) :=
    fun i ↦ hrem_eq ▸ two_pow_or_testBit b1 b2 i
  have hadd_tb : ∀ i, add.testBit i = decide (i = b3 ∨ i = b4) :=
    fun i ↦ hadd_eq ▸ two_pow_or_testBit b3 b4 i
  have hm_b1 : m.testBit b1 = true := natSubmask_eq_true_iff.mp hsub b1 (by simp [hrem_tb])
  have hm_b2 : m.testBit b2 = true := natSubmask_eq_true_iff.mp hsub b2 (by simp [hrem_tb])
  have hD1_mem := testBit_tiling_of_or hst.1 he1 hpa hpb (.inl hm_b1)
  have hD2_mem := testBit_tiling_of_or hst.1 he2 hpc hpd (.inl hm_b2)
  have hdom_inj : ∀ {e0 e0' u0 v0 u0' v0' : Nat} {px py px' py' : ℤ × ℤ},
      edgeChunks.flatten[e0]? = some (u0, v0) → edgeChunks.flatten[e0']? = some (u0', v0') →
      verts[u0]? = some px → verts[v0]? = some py →
      verts[u0']? = some px' → verts[v0']? = some py' →
      ({px, py} : Finset (ℤ × ℤ)) = {px', py'} → e0 = e0' := fun hA hB hx hy hx' hy' heq ↦
    dominoOfEdge_inj hg (List.getElem?_eq_some_iff.mp hA).1 (List.getElem?_eq_some_iff.mp hB).1
      (by dsimp [dominoOfEdge]; rw [hA, hB]; dsimp; rw [hx, hy, hx', hy']; exact heq)
  have hD12_ne : ({pa, pb} : Finset (ℤ × ℤ)) ≠ {pc, pd} :=
    fun h ↦ hne12 (hdom_inj he1 he2 hpa hpb hpc hpd h)
  have hdisj12 : Disjoint ({pa, pb} : Finset (ℤ × ℤ)) {pc, pd} :=
    P.1.disjoint hD1_mem hD2_mem hD12_ne
  have hdisj34 : Disjoint ({p3, q3} : Finset (ℤ × ℤ)) {p4, q4} := Finset.disjoint_left.mpr
    fun z hz1 hz2 ↦ by
      obtain ⟨k1, hk1, h13⟩ := (verts_pair_mem_iff hp3 hq3).mp hz1
      obtain ⟨k2, hk2, h24⟩ := (verts_pair_mem_iff hp4 hq4).mp hz2
      obtain rfl := verts_idx_inj hg.nodup_verts hk1 hk2; exact hd34_idx k1 ⟨h13, h24⟩
  have hunion_dom : ({p3, q3} : Finset (ℤ × ℤ)) ∪ {p4, q4} = {pa, pb} ∪ {pc, pd} := by
    ext z; simp only [Finset.mem_union, verts_pair_mem_iff hp3 hq3,
      verts_pair_mem_iff hp4 hq4, verts_pair_mem_iff hpa hpb, verts_pair_mem_iff hpc hpd]
    constructor
    · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
      · exact ((hvm_iff k).mpr (.inl h)).elim (fun s ↦ .inl ⟨k, hk, s⟩) (fun s ↦ .inr ⟨k, hk, s⟩)
      · exact ((hvm_iff k).mpr (.inr h)).elim (fun s ↦ .inl ⟨k, hk, s⟩) (fun s ↦ .inr ⟨k, hk, s⟩)
    · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
      · exact ((hvm_iff k).mp (.inl h)).elim (fun s ↦ .inl ⟨k, hk, s⟩) (fun s ↦ .inr ⟨k, hk, s⟩)
      · exact ((hvm_iff k).mp (.inr h)).elim (fun s ↦ .inl ⟨k, hk, s⟩) (fun s ↦ .inr ⟨k, hk, s⟩)
  have hdiff_dom :
      ({p3, q3} : Finset (ℤ × ℤ)) ≠ {pa, pb} ∧ ({p3, q3} : Finset (ℤ × ℤ)) ≠ {pc, pd} := by
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have heq24 : ({p4, q4} : Finset (ℤ × ℤ)) = {pc, pd} := by
        rw [← Finset.union_sdiff_cancel_left hdisj34, hunion_dom, heq,
          Finset.union_sdiff_cancel_left hdisj12]
      exact hdiff1.elim (· (hdom_inj he1 he3 hpa hpb hp3 hq3 heq.symm))
        (· (hdom_inj he2 he4 hpc hpd hp4 hq4 heq24.symm))
    · have heq14 : ({p4, q4} : Finset (ℤ × ℤ)) = {pa, pb} := by
        rw [← Finset.union_sdiff_cancel_left hdisj34, hunion_dom, heq,
          Finset.union_sdiff_cancel_right hdisj12]
      exact hdiff2.elim (· (hdom_inj he1 he4 hpa hpb hp4 hq4 heq14.symm))
        (· (hdom_inj he2 he3 hpc hpd hp3 hq3 heq.symm))
  obtain ⟨Q, hadj_PQ, hQparts⟩ := single_swap_reCom P hD1_mem hD2_mem hD12_ne
    hadj3 hadj4 hdisj34 hunion_dom hdiff_dom
  have hm_of_12 : ∀ {k}, ((k = a ∨ k = b) ∨ (k = c ∨ k = d)) → EdgeVertSet edgeChunks.flatten m k :=
    fun h ↦ h.elim (fun hk ↦ ⟨e1, he1_lt, hm_b1, a, b, he1, hk⟩)
      (fun hk ↦ ⟨e2, he2_lt, hm_b2, c, d, he2, hk⟩)
  have hm'_verts : ∀ k, EdgeVertSet edgeChunks.flatten (Nat.lor (Nat.xor m rem) add) k ↔
      EdgeVertSet edgeChunks.flatten m k := fun k ↦ ⟨fun ⟨ei, hei_lt, htb, u, v, hget_ei, hkuv⟩ ↦ by
    change ((m ^^^ rem) ||| add).testBit (numE - 1 - ei) = true at htb
    rw [Nat.testBit_or, Nat.testBit_xor, hrem_tb, hadd_tb, Bool.or_eq_true] at htb
    rcases htb with hxor | hadd_b
    · refine ⟨ei, hei_lt, ?_, u, v, hget_ei, hkuv⟩
      cases hm_b : m.testBit (numE - 1 - ei); swap; · rfl
      simp only [hm_b, Bool.false_xor, decide_eq_true_eq] at hxor
      exact absurd (natSubmask_eq_true_iff.mp hsub _ (by rw [hrem_tb]; exact decide_eq_true hxor))
        (by simp [hm_b])
    · refine hm_of_12 ((hvm_iff k).mpr ?_)
      rcases of_decide_eq_true hadd_b with hb3 | hb4
      · obtain rfl : ei = e3 := by omega
        rcases Option.some.inj (he3.symm.trans hget_ei) with ⟨rfl, rfl⟩; exact .inl hkuv
      · obtain rfl : ei = e4 := by omega
        rcases Option.some.inj (he4.symm.trans hget_ei) with ⟨rfl, rfl⟩; exact .inr hkuv,
    fun ⟨ei, hei_lt, hm_ei, u, v, hget_ei, hkuv⟩ ↦ by
    by_cases hrem_b : ei = e1 ∨ ei = e2
    · have hk34 := (hvm_iff k).mp (by
        rcases hrem_b with rfl | rfl
        · rcases Option.some.inj (he1.symm.trans hget_ei) with ⟨rfl, rfl⟩; exact .inl hkuv
        · rcases Option.some.inj (he2.symm.trans hget_ei) with ⟨rfl, rfl⟩; exact .inr hkuv)
      rw [edgeVertSet_or]; refine .inr (hk34.elim
        (fun hk ↦ ⟨e3, he3_lt, by rw [hadd_tb]; exact decide_eq_true (.inl rfl), u3, v3, he3, hk⟩)
        (fun hk ↦ ⟨e4, he4_lt, by rw [hadd_tb]; exact decide_eq_true (.inr rfl), u4, v4, he4, hk⟩))
    · refine ⟨ei, hei_lt, ?_, u, v, hget_ei, hkuv⟩
      change ((m ^^^ rem) ||| add).testBit (numE - 1 - ei) = true
      rw [Nat.testBit_or, Nat.testBit_xor, hm_ei, hrem_tb]
      simp [show ¬ (numE - 1 - ei = b1 ∨ numE - 1 - ei = b2) by omega]⟩
  refine ⟨Q, hadj_PQ, Nat.eq_of_testBit_eq fun i ↦ ?_, Nat.eq_of_testBit_eq fun i ↦ ?_,
    fun k ↦ (hst.2.2.1 k).trans (hm'_verts k).symm,
    fun k hk ↦ hst.2.2.2 k ((hm'_verts k).mp hk)⟩
  · change (tilingMask verts edgeChunks.flatten Q).testBit i =
      (((m ^^^ rem) ||| add) ||| remMask).testBit i
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor, hrem_tb, hadd_tb]
    have hM_i := congrArg (·.testBit i) hst.1
    change (tilingMask verts edgeChunks.flatten P).testBit i = (m ||| remMask).testBit i at hM_i
    rw [Nat.testBit_or] at hM_i
    by_cases hi_lt : i < numE
    · let ei := numE - 1 - i; have hei_lt : ei < numE := by omega
      rw [testBit_tilingMask, hQparts]; rw [testBit_tilingMask] at hM_i
      change decide (i < numE ∧ dominoOfEdge verts edgeChunks.flatten ei ∈ _) = _
      change decide (i < numE ∧ dominoOfEdge verts edgeChunks.flatten ei ∈ _) = _ at hM_i
      obtain ⟨_, _, _, _, hg_i, _, _, hpi, hqi, _, hdom_i⟩ := edge_valid_of_lt hg hei_lt
      have pair_iff : ∀ {e0 u0 v0 : Nat} {px py : ℤ × ℤ}, edgeChunks.flatten[e0]? = some (u0, v0) →
          verts[u0]? = some px → verts[v0]? = some py →
          (dominoOfEdge verts edgeChunks.flatten ei = {px, py} ↔ i = numE - 1 - e0) :=
        fun {e0 _ _ _ _} he0 hx hy ↦ ⟨fun h ↦ by
          have := hdom_inj hg_i he0 hpi hqi hx hy (hdom_i.symm.trans h)
          have := (List.getElem?_eq_some_iff.mp he0).1; omega,
        fun h ↦ by
          have := (List.getElem?_eq_some_iff.mp he0).1
          rw [show ei = e0 by omega]; dsimp [dominoOfEdge]; rw [he0]; dsimp; rw [hx, hy]⟩
      simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, pair_iff he1 hpa hpb,
        pair_iff he2 hpc hpd, pair_iff he3 hp3 hq3, pair_iff he4 hp4 hq4, hi_lt, true_and] at hM_i ⊢
      change decide (_ = b3 ∨ _ = b4 ∨ ¬ _ = b2 ∧ ¬ _ = b1 ∧ _) = _
      have hb12 : b1 ≠ b2 := by dsimp [b1, b2, numE]; omega
      by_cases h3 : i = b3; · subst h3; simp
      by_cases h4 : i = b4; · subst h4; simp
      by_cases h1 : i = b1
      · subst h1
        have hnr1 : remMask.testBit b1 = false := by
          cases hr : remMask.testBit b1
          · rfl
          · exact (testBit_and_zero_iff _ _ _ hst.2.1 ⟨hm_b1, hr⟩).elim
        simp [h3, h4, hb12, hm_b1, hnr1]
      by_cases h2 : i = b2
      · subst h2
        have hnr2 : remMask.testBit b2 = false := by
          cases hr : remMask.testBit b2
          · rfl
          · exact (testBit_and_zero_iff _ _ _ hst.2.1 ⟨hm_b2, hr⟩).elim
        simp [h3, h4, h1, hm_b2, hnr2]
      simp [h3, h4, h1, h2, hM_i]
    · rw [testBit_tilingMask, decide_eq_false (fun h ↦ hi_lt h.1)] at hM_i ⊢
      symm at hM_i; rw [Bool.or_eq_false_iff] at hM_i
      simp [hM_i.1, hM_i.2, show i ≠ b1 by omega, show i ≠ b2 by omega,
        show i ≠ b3 by omega, show i ≠ b4 by omega]
  · change (((m ^^^ rem) ||| add) &&& remMask).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
    cases hr_i : remMask.testBit i; · simp
    have hm_i : m.testBit i = false := by
      cases hm : m.testBit i
      · rfl
      · exact (testBit_and_zero_iff _ _ _ hst.2.1 ⟨hm, hr_i⟩).elim
    have hrem_i : rem.testBit i = false := by
      cases hb : rem.testBit i; · rfl
      · exact absurd (natSubmask_eq_true_iff.mp hsub i hb) (by simp [hm_i])
    simp only [Bool.and_true, Bool.or_eq_false_iff, hm_i, hrem_i, Bool.xor_self, true_and,
      hadd_tb, decide_eq_false_iff_not]
    rintro (rfl | rfl)
    · exact hst.2.2.2 u3 (hm_of_12 ((hvm_iff u3).mpr (.inl (.inl rfl))))
        ⟨e3, he3_lt, hr_i, u3, v3, he3, .inl rfl⟩
    · exact hst.2.2.2 u4 (hm_of_12 ((hvm_iff u4).mpr (.inr (.inl rfl))))
        ⟨e4, he4_lt, hr_i, u4, v4, he4, .inl rfl⟩

private lemma applyKSwaps_sound {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {rawSwapChunks : List (List (Nat × Nat × Nat × Nat))}
    (hSwaps : (Table256.ofChunks16 rawSwapChunks).all
      (checkOneSwap (Table256.ofChunks16 edgeChunks)) = true)
    {C : Finset (ℤ × ℤ)} {vMask remMask : Nat} :
    ∀ (k remLen packed m rl' pk' m' : Nat) (P : Dist2 C),
      PartialMatchingState verts edgeChunks.flatten P vMask m remMask →
      applyKSwaps (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks)
        k remLen packed m = some (rl', pk', m') →
      ∃ Q : Dist2 C, (triangularLatticeGraph.reComMetagraph C 2).Reachable P Q ∧
        PartialMatchingState verts edgeChunks.flatten Q vMask m' remMask
  | 0, _, _, _, _, _, _, P, hst, happ => by
    simp only [applyKSwaps, Option.some.injEq, Prod.mk.injEq] at happ
    exact ⟨P, .rfl, happ.2.2 ▸ hst⟩
  | _ + 1, 0, _, _, _, _, _, _, _, happ => by cases happ
  | k + 1, remLen + 1, packed, m, rl', pk', m', P, hst, happ => by
    simp only [applyKSwaps] at happ
    cases hget : (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks).get?
        (Nat.land packed 255) with
    | none => rw [hget] at happ; cases happ
    | some ra =>
      rcases ra with ⟨rem, add⟩; rw [hget] at happ; dsimp only at happ
      cases hsub : natSubmask rem m <;> rw [hsub] at happ; · cases happ
      obtain ⟨P₁, hadj, hst₁⟩ := single_swap_sound hg hSwaps hst hget hsub
      obtain ⟨Q, hr, hstQ⟩ := applyKSwaps_sound hg hSwaps k remLen _ _ rl' pk' m' P₁ hst₁ happ
      exact ⟨Q, hadj.reachable.trans hr, hstQ⟩

private def PartialMatchingAdjInv (verts : List (ℤ × ℤ)) (fCount : Nat)
    (edgeChunks : List (List (Nat × Nat))) {C : Finset (ℤ × ℤ)} (P : Dist2 C)
    (remAdj : List (Nat × List (Nat × Nat))) (vMask eMask remMask : Nat) : Prop :=
  PartialMatchingState verts edgeChunks.flatten P vMask eMask remMask ∧
  ∃ idx ≤ fCount, remAdj = (buildAdjList fCount (chunksLen edgeChunks) edgeChunks).drop idx ∧
    ∀ u < idx, vMask.testBit u = true

private def CertStepOutcome (verts : List (ℤ × ℤ)) (flat : List (Nat × Nat))
    (goalMask termMask : Nat) {C : Finset (ℤ × ℤ)} (P : Dist2 C) : Prop :=
  ∃ Q : Dist2 C, (triangularLatticeGraph.reComMetagraph C 2).Reachable P Q ∧
    ((goalMask ≠ 0 ∧ natSubmask goalMask (tilingMask verts flat Q) = true) ∨
      (termMask ≠ 0 ∧ tilingMask verts flat Q = termMask) ∨
      tilingMask verts flat P < tilingMask verts flat Q)

private lemma findUncoveredRest_drop_spec {fCount numE : Nat}
    {edgeChunks : List (List (Nat × Nat))} {vMask idx : Nat} (hle : idx ≤ fCount)
    (hcov : ∀ u < idx, vMask.testBit u = true) :
    (∀ uBit nbrs remAdj',
      findUncoveredRest vMask ((buildAdjList fCount numE edgeChunks).drop idx) =
        some (uBit, nbrs, remAdj') →
      ∃ u, idx ≤ u ∧ u < fCount ∧ vMask.testBit u = false ∧ uBit = Nat.shiftLeft 1 u ∧
        nbrs = filterAllEdgeChunks numE u 0 edgeChunks ∧
        remAdj' = (buildAdjList fCount numE edgeChunks).drop (u + 1) ∧
        ∀ w < u, vMask.testBit w = true) ∧
    (findUncoveredRest vMask ((buildAdjList fCount numE edgeChunks).drop idx) = none →
      ∀ u < fCount, vMask.testBit u = true) := by
  obtain ⟨k, hfk⟩ : ∃ k, fCount = idx + k := Nat.exists_eq_add_of_le hle
  induction k generalizing idx with
  | zero =>
    rw [show (buildAdjList fCount numE edgeChunks).drop idx = [] by simp [buildAdjList, hfk]]
    exact ⟨fun _ _ _ h ↦ by simp [findUncoveredRest] at h, fun _ u hu ↦ hcov u (by omega)⟩
  | succ k ih =>
    have hcons : (buildAdjList fCount numE edgeChunks).drop idx =
        (Nat.shiftLeft 1 idx, filterAllEdgeChunks numE idx 0 edgeChunks) ::
          (buildAdjList fCount numE edgeChunks).drop (idx + 1) := by
      unfold buildAdjList; rw [← List.map_drop, List.drop_eq_getElem_cons (by simp; omega)]
      simp [List.getElem_range]
    rw [hcons]; simp only [findUncoveredRest]
    cases hbit : Nat.beq (Nat.land vMask (Nat.shiftLeft 1 idx)) 0
    · have htb : vMask.testBit idx = true := by
        cases h : vMask.testBit idx
        · rw [(land_two_pow_eq_zero_iff vMask idx).mpr h] at hbit; cases hbit
        · rfl
      obtain ⟨ih1, ih2⟩ := ih (idx := idx + 1) (by omega)
        (fun u hu ↦ (Nat.lt_succ_iff_lt_or_eq.mp hu).elim (hcov u) (· ▸ htb)) (by omega)
      exact ⟨fun _ _ _ h ↦ let ⟨u, h1, h2⟩ := ih1 _ _ _ h; ⟨u, by omega, h2⟩, ih2⟩
    · refine ⟨fun _ _ _ h ↦ ?_, fun h ↦ by cases h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨idx, le_rfl, by omega, (land_two_pow_eq_zero_iff vMask idx).mp hbit,
        rfl, rfl, rfl, hcov⟩

private lemma branch_step_inv {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {C : Finset (ℤ × ℤ)} (hFC : (verts.take fCount).toFinset ⊆ C) (hCA : C ⊆ verts.toFinset)
    {P : Dist2 C} {remAdj : List (Nat × List (Nat × Nat))} {vMask eMask remMask uBit : Nat}
    {nbrs : List (Nat × Nat)} {remAdj' : List (Nat × List (Nat × Nat))}
    (hinv : PartialMatchingAdjInv verts fCount edgeChunks P remAdj vMask eMask remMask)
    (hfu : findUncoveredRest vMask remAdj = some (uBit, nbrs, remAdj')) :
    ∃ v ei, vMask.testBit v = false ∧
      (Nat.shiftLeft 1 v, Nat.shiftLeft 1 (edgeChunks.flatten.length - 1 - ei)) ∈ nbrs ∧
      PartialMatchingAdjInv verts fCount edgeChunks P remAdj'
        (Nat.lor (Nat.lor vMask uBit) (Nat.shiftLeft 1 v))
        (Nat.lor eMask (Nat.shiftLeft 1 (edgeChunks.flatten.length - 1 - ei)))
        (Nat.xor remMask (Nat.shiftLeft 1 (edgeChunks.flatten.length - 1 - ei))) := by
  obtain ⟨hst, idx, hidx_le, rfl, hcov⟩ := hinv
  obtain ⟨u, _, hu_lt, hu_uncov, rfl, rfl, rfl, hcov_u⟩ :=
    (findUncoveredRest_drop_spec hidx_le hcov).1 uBit nbrs remAdj' hfu
  have hu_v : u < verts.length := Nat.lt_of_lt_of_le hu_lt hg.fCount_le
  have hpu_C : verts[u] ∈ C := hFC (List.mem_toFinset.mpr
    (List.mem_take_iff_getElem.mpr ⟨u, by simp [hu_lt, hg.fCount_le], rfl⟩))
  obtain ⟨D, hD_mem, hpu_D⟩ := P.1.exists_mem hpu_C
  obtain ⟨ei, hei_lt, hD_eq, a, b, pa, pb, hget_ei, hpa, hpb, rfl⟩ :=
    exists_edge_of_part hg hCA hD_mem
  have hpu_some : verts[u]? = some verts[u] := List.getElem?_eq_some_iff.mpr ⟨hu_v, rfl⟩
  have hu_ab : u = a ∨ u = b := by
    obtain ⟨k, hk, h⟩ := (verts_pair_mem_iff hpa hpb).mp hpu_D
    rwa [verts_idx_inj hg.nodup_verts hpu_some hk]
  obtain ⟨v, huv_cases⟩ : ∃ v, (u = a ∧ v = b) ∨ (u = b ∧ v = a) :=
    hu_ab.elim (fun h ↦ ⟨b, .inl ⟨h, rfl⟩⟩) (fun h ↦ ⟨a, .inr ⟨h, rfl⟩⟩)
  let b0 := edgeChunks.flatten.length - 1 - ei
  have hM_b0 : (tilingMask verts edgeChunks.flatten P).testBit b0 = true :=
    (testBit_tilingMask _ _ _ _).trans (decide_eq_true ⟨by omega, by
      rwa [show edgeChunks.flatten.length - 1 - b0 = ei by omega, ← hD_eq]⟩)
  have he_b0 : eMask.testBit b0 = false := by
    cases hb : eMask.testBit b0; · rfl
    exact absurd ((hst.2.2.1 u).mpr ⟨ei, hei_lt, hb, a, b, hget_ei, hu_ab⟩) (by simp [hu_uncov])
  have hr_b0 : remMask.testBit b0 = true := by
    have h1 := congrArg (·.testBit b0) hst.1
    change (tilingMask verts edgeChunks.flatten P).testBit b0 = (eMask ||| remMask).testBit b0 at h1
    simpa [hM_b0, he_b0] using h1.symm
  have hv_ab : v = a ∨ v = b := huv_cases.elim (fun h ↦ .inr h.2) (fun h ↦ .inl h.2)
  have hv_uncov : vMask.testBit v = false := by
    cases hvb : vMask.testBit v; · rfl
    exact (hst.2.2.2 v ((hst.2.2.1 v).mp hvb) ⟨ei, hei_lt, hr_b0, a, b, hget_ei, hv_ab⟩).elim
  have hmem_filt : (Nat.shiftLeft 1 v, Nat.shiftLeft 1 b0) ∈
      filterAllEdgeChunks (chunksLen edgeChunks) u 0 edgeChunks := by
    have hget_uv : edgeChunks.flatten[ei]? = some (u, v) ∨ edgeChunks.flatten[ei]? = some (v, u) :=
      huv_cases.elim (fun ⟨hu, hv⟩ ↦ .inl (hu ▸ hv ▸ hget_ei))
        (fun ⟨hu, hv⟩ ↦ .inr (hu ▸ hv ▸ hget_ei))
    simpa [b0, chunksLen_eq] using
      filterAllEdgeChunks_complete (chunksLen edgeChunks) u 0 edgeChunks ei v hg.shape hget_uv
  refine ⟨v, ei, hv_uncov, hmem_filt, ⟨?_, ?_, fun k ↦ ?_, ?_⟩, u + 1, by omega, rfl,
    fun w hw ↦ ?_⟩
  · refine Nat.eq_of_testBit_eq fun i ↦ ?_
    have h1 := congrArg (·.testBit i) hst.1
    change (tilingMask verts edgeChunks.flatten P).testBit i = (eMask ||| remMask).testBit i at h1
    change (tilingMask verts edgeChunks.flatten P).testBit i =
      ((eMask ||| (1 <<< b0)) ||| (remMask ^^^ (1 <<< b0))).testBit i
    rw [h1, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor,
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hib : b0 = i
    · subst hib; simp [hr_b0]
    · simp [hib]
  · refine Nat.eq_of_testBit_eq fun i ↦ ?_
    have h0 := congrArg (·.testBit i) hst.2.1
    change (eMask &&& remMask).testBit i = (0 : Nat).testBit i at h0
    change ((eMask ||| (1 <<< b0)) &&& (remMask ^^^ (1 <<< b0))).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, Nat.zero_testBit]; rw [Nat.testBit_and, Nat.zero_testBit] at h0
    by_cases hib : b0 = i
    · subst hib; simp [hr_b0]
    · simp [hib, h0]
  · change ((vMask ||| (1 <<< u)) ||| (1 <<< v)).testBit k = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_or, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
      Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, hst.2.2.1 k, edgeVertSet_or,
      edgeVertSet_two_pow hei_lt hget_ei]
    rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · rintro k hk_m ⟨e_r, her_lt, htb_r, ur, vr, hgr, hkur⟩
    change (remMask ^^^ (1 <<< b0)).testBit (edgeChunks.flatten.length - 1 - e_r) = true at htb_r
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at htb_r
    have hb_ne : b0 ≠ edgeChunks.flatten.length - 1 - e_r := fun h ↦ by
      rw [← h, hr_b0] at htb_r; simp at htb_r
    have hr_er : remMask.testBit (edgeChunks.flatten.length - 1 - e_r) = true := by
      rwa [decide_eq_false hb_ne, Bool.xor_false] at htb_r
    rw [edgeVertSet_or, edgeVertSet_two_pow hei_lt hget_ei] at hk_m
    rcases hk_m with hm_k | hk_ab
    · exact hst.2.2.2 k hm_k ⟨e_r, her_lt, hr_er, ur, vr, hgr, hkur⟩
    · obtain ⟨_, hv_r, pr, qr, hpr, hqr, _⟩ := hg.edge_valid hgr
      have hDr_mem := testBit_tiling_of_or hst.1 hgr hpr hqr (.inr hr_er)
      have hD_ne : ({pr, qr} : Finset (ℤ × ℤ)) ≠ {pa, pb} := fun h ↦ (by omega : e_r ≠ ei)
        (dominoOfEdge_inj hg her_lt hei_lt
          (by dsimp [dominoOfEdge]; rw [hgr, hget_ei]; dsimp; rw [hpr, hqr, hpa, hpb]; exact h))
      have hk_len : k < verts.length := by rcases hkur with rfl | rfl <;> omega
      have hzk : verts[k]? = some verts[k] := List.getElem?_eq_some_iff.mpr ⟨hk_len, rfl⟩
      exact Finset.disjoint_left.mp (P.1.disjoint hDr_mem hD_mem hD_ne)
        ((verts_pair_mem_iff hpr hqr).mpr ⟨k, hzk, hkur⟩)
        ((verts_pair_mem_iff hpa hpb).mpr ⟨k, hzk, hk_ab⟩)
  · change ((vMask ||| (1 <<< u)) ||| (1 <<< v)).testBit w = true
    rw [Nat.testBit_or, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hlt | rfl <;> [simp [hcov_u w hlt]; simp]

private lemma stepNbrs_extract {step : List (Nat × List (Nat × Nat)) → Nat → Nat → Nat → Nat →
    Option (Nat × Nat)} {remAdj : List (Nat × List (Nat × Nat))} {vMask uBit eMask v b0 : Nat}
    (hv_uncov : vMask.testBit v = false) :
    ∀ {nbrs : List (Nat × Nat)} {remLen packed rl'' pk'' : Nat},
      (Nat.shiftLeft 1 v, Nat.shiftLeft 1 b0) ∈ nbrs →
      stepNbrs step remAdj vMask uBit eMask remLen packed nbrs = some (rl'', pk'') →
      ∃ rl pk rl' pk', step remAdj rl pk (Nat.lor (Nat.lor vMask uBit) (Nat.shiftLeft 1 v))
        (Nat.lor eMask (Nat.shiftLeft 1 b0)) = some (rl', pk')
  | [], _, _, _, _, hmem, _ => by cases hmem
  | (vBit, eb) :: _, rl, pk, _, _, hmem, hstep => by
    simp only [stepNbrs] at hstep
    rcases List.mem_cons.mp hmem with heq | hmem'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [(land_two_pow_eq_zero_iff vMask v).mpr hv_uncov] at hstep; dsimp only at hstep
      cases hs : step remAdj rl pk (Nat.lor (Nat.lor vMask uBit) (Nat.shiftLeft 1 v))
          (Nat.lor eMask (Nat.shiftLeft 1 b0)) with
      | none => rw [hs] at hstep; cases hstep | some rp => exact ⟨rl, pk, rp.1, rp.2, hs⟩
    · cases hland : Nat.beq (Nat.land vMask vBit) 0 <;> rw [hland] at hstep
      · exact stepNbrs_extract hv_uncov hmem' hstep
      · dsimp only at hstep
        cases hs : step remAdj rl pk (Nat.lor (Nat.lor vMask uBit) vBit) (Nat.lor eMask eb) <;>
          rw [hs] at hstep <;> [cases hstep; exact stepNbrs_extract hv_uncov hmem' hstep]

private lemma stepSplitNbrs_extract {stepChild : List (Nat × List (Nat × Nat)) → SubCert →
    Nat → Nat → Bool} {remAdj : List (Nat × List (Nat × Nat))} {vMask uBit eMask v b0 : Nat}
    (hv_uncov : vMask.testBit v = false) :
    ∀ {nbrs : List (Nat × Nat)} {cs : List SubCert},
      (Nat.shiftLeft 1 v, Nat.shiftLeft 1 b0) ∈ nbrs →
      stepSplitNbrs stepChild remAdj vMask uBit eMask nbrs cs = true →
      ∃ c, stepChild remAdj c (Nat.lor (Nat.lor vMask uBit) (Nat.shiftLeft 1 v))
        (Nat.lor eMask (Nat.shiftLeft 1 b0)) = true
  | [], _, hmem, _ => by cases hmem
  | (vBit, eb) :: _, cs, hmem, hstep => by
    simp only [stepSplitNbrs] at hstep
    rcases List.mem_cons.mp hmem with heq | hmem'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [(land_two_pow_eq_zero_iff vMask v).mpr hv_uncov] at hstep; dsimp only at hstep
      cases cs with | nil => cases hstep | cons c _ =>
        simp only [Bool.and_eq_true] at hstep; exact ⟨c, hstep.1⟩
    · cases hland : Nat.beq (Nat.land vMask vBit) 0 <;> rw [hland] at hstep
      · exact stepSplitNbrs_extract hv_uncov hmem' hstep
      · dsimp only at hstep
        cases cs with | nil => cases hstep | cons _ _ =>
          simp only [Bool.and_eq_true] at hstep; exact stepSplitNbrs_extract hv_uncov hmem' hstep.2

private lemma verifyPacked_sound {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {rawSwapChunks : List (List (Nat × Nat × Nat × Nat))}
    (hSwaps : (Table256.ofChunks16 rawSwapChunks).all
      (checkOneSwap (Table256.ofChunks16 edgeChunks)) = true)
    {goalMask termMask : Nat} {C : Finset (ℤ × ℤ)} (hFC : (verts.take fCount).toFinset ⊆ C)
    (hCA : C ⊆ verts.toFinset) (hTermF : termMask ≠ 0 → fCount = verts.length ∧ C = verts.toFinset)
    {P : Dist2 C} :
    ∀ (fuel : Nat) {remAdj : List (Nat × List (Nat × Nat))}
      {remLen packed vMask eMask remMask rl' pk' : Nat},
      PartialMatchingAdjInv verts fCount edgeChunks P remAdj vMask eMask remMask →
      verifyPacked (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks)
        goalMask termMask fuel remAdj remLen packed vMask eMask = some (rl', pk') →
      CertStepOutcome verts edgeChunks.flatten goalMask termMask P
  | 0, _, _, _, _, _, _, _, _, _, hvp => by cases hvp
  | _ + 1, _, 0, _, _, _, _, _, _, _, hvp => by cases hvp
  | fuel + 1, remAdj, remLen + 1, packed, vMask, eMask, remMask, rl', pk', hinv, hvp => by
    have of_leaf : ∀ {Q : Dist2 C} {m' : Nat},
        (triangularLatticeGraph.reComMetagraph C 2).Reachable P Q →
        PartialMatchingState verts edgeChunks.flatten Q vMask m' remMask →
        ((!(Nat.beq goalMask 0) && natSubmask goalMask m') || Nat.blt eMask m') = true →
        CertStepOutcome verts edgeChunks.flatten goalMask termMask P := by
      intro Q m' hreach hstQ hcond
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hcond
      refine ⟨Q, hreach, ?_⟩
      rcases hcond with ⟨hg_ne, hsub_g⟩ | hlt
      · refine .inl ⟨fun h ↦ by simp [h] at hg_ne, natSubmask_eq_true_iff.mpr fun i hi ↦ ?_⟩
        rw [hstQ.1]; change (m' ||| remMask).testBit i = true
        simp [natSubmask_eq_true_iff.mp hsub_g i hi]
      · have hP := (Nat.add_eq_lor_iff.mpr hinv.1.2.1).trans hinv.1.1.symm
        have hQ := (Nat.add_eq_lor_iff.mpr hstQ.2.1).trans hstQ.1.symm
        exact .inr (.inr (by omega))
    simp only [verifyPacked] at hvp
    cases hop0 : Nat.beq (Nat.land packed 255) 0 <;> rw [hop0] at hvp <;> dsimp only at hvp
    · cases hop16 : Nat.ble 16 (Nat.land packed 255) <;> rw [hop16] at hvp <;> dsimp only at hvp
      · cases hop3 : (Nat.ble 3 (Nat.land packed 255) && Nat.ble (Nat.land packed 255) 15) <;>
            rw [hop3] at hvp <;> dsimp only at hvp
        · cases hop1 : Nat.beq (Nat.land packed 255) 1 <;> rw [hop1] at hvp <;> dsimp only at hvp
          · cases hop2 : Nat.beq (Nat.land packed 255) 2 <;> rw [hop2] at hvp <;> dsimp only at hvp
            · cases hvp
            · cases hfu : findUncoveredRest vMask remAdj with
              | some _ => rw [hfu] at hvp; cases hvp
              | none =>
                rw [hfu] at hvp; dsimp only at hvp
                cases htm : (!(Nat.beq termMask 0) && Nat.beq eMask termMask) <;>
                  rw [htm] at hvp; · cases hvp
                simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at htm
                have hne0 : termMask ≠ 0 := fun h ↦ by simp [h] at htm
                obtain ⟨_, hC_eq⟩ := hTermF hne0; subst hC_eq
                obtain ⟨hst, idx, hidx_le, hremAdj_eq, hcov⟩ := hinv
                have hall := (findUncoveredRest_drop_spec hidx_le hcov).2 (hremAdj_eq ▸ hfu)
                have hrem0 : remMask = 0 := Nat.eq_of_testBit_eq fun i ↦ by
                  rw [Nat.zero_testBit]; cases hr : remMask.testBit i; · rfl
                  have hMi := congrArg (·.testBit i) hst.1
                  change (tilingMask verts edgeChunks.flatten P).testBit i =
                    (eMask ||| remMask).testBit i at hMi
                  rw [Nat.testBit_or, hr, Bool.or_true, testBit_tilingMask, decide_eq_true_eq]
                    at hMi
                  have hi_lt := hMi.1; let ei := edgeChunks.flatten.length - 1 - i
                  have hei_lt : ei < edgeChunks.flatten.length := by omega
                  obtain ⟨u, v, _, _, hgi, _, _, _, _, _, _⟩ := edge_valid_of_lt hg hei_lt
                  exact (hst.2.2.2 u ((hst.2.2.1 u).mp (hall u (by omega)))
                    ⟨ei, hei_lt, by rwa [show edgeChunks.flatten.length - 1 - ei = i by omega],
                      u, v, hgi, .inl rfl⟩).elim
                exact ⟨P, .rfl, .inr (.inl ⟨hne0, by
                  have h1 := hst.1; rw [hrem0] at h1
                  change _ = eMask ||| 0 at h1; rw [Nat.or_zero] at h1; exact h1.trans htm.2⟩)⟩
          · cases hgm : (!(Nat.beq goalMask 0) && natSubmask goalMask eMask) <;>
              rw [hgm] at hvp; · cases hvp
            exact of_leaf .rfl hinv.1 (by simp [hgm])
        · cases happ : applyKSwaps (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks)
              (Nat.sub (Nat.land packed 255) 2) remLen (Nat.shiftRight packed 8) eMask with
          | none => rw [happ] at hvp; cases hvp
          | some rpm =>
            rcases rpm with ⟨remLen₁, rest₁, m'⟩; rw [happ] at hvp; dsimp only at hvp
            cases hcond : ((!(Nat.beq goalMask 0) && natSubmask goalMask m') ||
                Nat.blt eMask m') <;> rw [hcond] at hvp; · cases hvp
            obtain ⟨Q, hreach, hstQ⟩ := applyKSwaps_sound hg hSwaps
              (Nat.sub (Nat.land packed 255) 2) remLen (Nat.shiftRight packed 8)
              eMask remLen₁ rest₁ m' P hinv.1 happ
            exact of_leaf hreach hstQ hcond
      · cases hget : (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks).get?
            (Nat.sub (Nat.land packed 255) 16) with
        | none => rw [hget] at hvp; cases hvp
        | some ra =>
          rcases ra with ⟨rem, add⟩; rw [hget] at hvp; dsimp only at hvp
          cases hsub : natSubmask rem eMask <;> rw [hsub] at hvp; · cases hvp
          dsimp only at hvp
          cases hcond : ((!(Nat.beq goalMask 0) &&
                natSubmask goalMask (Nat.lor (Nat.xor eMask rem) add)) ||
              Nat.blt eMask (Nat.lor (Nat.xor eMask rem) add)) <;> rw [hcond] at hvp; · cases hvp
          obtain ⟨Q, hadj, hstQ⟩ := single_swap_sound hg hSwaps hinv.1 hget hsub
          exact of_leaf hadj.reachable hstQ hcond
    · cases hfu : findUncoveredRest vMask remAdj with
      | none => rw [hfu] at hvp; cases hvp
      | some unr =>
        rcases unr with ⟨uBit, nbrs, remAdj'⟩; rw [hfu] at hvp; dsimp only at hvp
        obtain ⟨v, _, hv_uncov, hmem_filt, hinv_next⟩ := branch_step_inv hg hFC hCA hinv hfu
        obtain ⟨_, _, _, _, hchild⟩ := stepNbrs_extract hv_uncov hmem_filt hvp
        exact verifyPacked_sound hg hSwaps hFC hCA hTermF fuel hinv_next hchild

private lemma verifySubCert_sound_aux {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} (hg : CoverGraphProps verts fCount edgeChunks)
    {rawSwapChunks : List (List (Nat × Nat × Nat × Nat))}
    (hSwaps : (Table256.ofChunks16 rawSwapChunks).all
      (checkOneSwap (Table256.ofChunks16 edgeChunks)) = true)
    {goalMask termMask leafFuel : Nat}
    {checkRef : Nat → List (Nat × List (Nat × Nat)) → Nat → Nat → Bool}
    (hRef : ∀ idx remAdj vMask eMask, checkRef idx remAdj vMask eMask = true →
      ∀ {C : Finset (ℤ × ℤ)} (_ : (verts.take fCount).toFinset ⊆ C) (_ : C ⊆ verts.toFinset)
        (_ : termMask ≠ 0 → fCount = verts.length ∧ C = verts.toFinset)
        {P : Dist2 C} {remMask : Nat},
        PartialMatchingAdjInv verts fCount edgeChunks P remAdj vMask eMask remMask →
        CertStepOutcome verts edgeChunks.flatten goalMask termMask P)
    {C : Finset (ℤ × ℤ)} (hFC : (verts.take fCount).toFinset ⊆ C) (hCA : C ⊆ verts.toFinset)
    (hTermF : termMask ≠ 0 → fCount = verts.length ∧ C = verts.toFinset) {P : Dist2 C} :
    ∀ (fuel : Nat) (cert : SubCert) {remAdj : List (Nat × List (Nat × Nat))}
      {vMask eMask remMask : Nat},
      PartialMatchingAdjInv verts fCount edgeChunks P remAdj vMask eMask remMask →
      verifySubCert (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks)
        goalMask termMask leafFuel checkRef fuel remAdj cert vMask eMask = true →
      CertStepOutcome verts edgeChunks.flatten goalMask termMask P
  | 0, _, _, _, _, _, _, hvc => by cases hvc
  | _ + 1, .l len packed, remAdj, vMask, eMask, _, hinv, hvc => by
    simp only [verifySubCert] at hvc
    cases hvp : verifyPacked (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks)
        goalMask termMask leafFuel remAdj len packed vMask eMask with
    | none => rw [hvp] at hvc; cases hvc
    | some _ => exact verifyPacked_sound hg hSwaps hFC hCA hTermF leafFuel hinv hvp
  | _ + 1, .r idx, remAdj, vMask, eMask, _, hinv, hvc => by
    simp only [verifySubCert] at hvc; exact hRef idx remAdj vMask eMask hvc hFC hCA hTermF hinv
  | fuel + 1, .s children, remAdj, vMask, eMask, _, hinv, hvc => by
    simp only [verifySubCert] at hvc
    cases hfu : findUncoveredRest vMask remAdj with
    | none => rw [hfu] at hvc; cases hvc
    | some unr =>
      rcases unr with ⟨uBit, nbrs, remAdj'⟩; rw [hfu] at hvc; dsimp only at hvc
      obtain ⟨v, _, hv_uncov, hmem_filt, hinv_next⟩ := branch_step_inv hg hFC hCA hinv hfu
      obtain ⟨c, hchild⟩ := stepSplitNbrs_extract hv_uncov hmem_filt hvc
      exact verifySubCert_sound_aux hg hSwaps hRef hFC hCA hTermF fuel c hinv_next hchild

private lemma reach_of_cert_outcome {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))} {C : Finset (ℤ × ℤ)} (Pred : Dist2 C → Prop)
    (hstep : ∀ X : Dist2 C, ¬ Pred X →
      PartialMatchingAdjInv verts fCount edgeChunks X
        (buildAdjList fCount (chunksLen edgeChunks) edgeChunks) 0 0
        (tilingMask verts edgeChunks.flatten X) →
      ∃ Y, (triangularLatticeGraph.reComMetagraph C 2).Reachable X Y ∧
        (Pred Y ∨ tilingMask verts edgeChunks.flatten X < tilingMask verts edgeChunks.flatten Y))
    (P : Dist2 C) :
    ∃ Q, (triangularLatticeGraph.reComMetagraph C 2).Reachable P Q ∧ Pred Q := by
  have key : ∀ n X, 2 ^ edgeChunks.flatten.length - tilingMask verts edgeChunks.flatten X = n →
      ∃ Q, (triangularLatticeGraph.reComMetagraph C 2).Reachable X Q ∧ Pred Q := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
      intro X hn; by_cases hX : Pred X; · exact ⟨X, .rfl, hX⟩
      have hroot : PartialMatchingAdjInv verts fCount edgeChunks X
          (buildAdjList fCount (chunksLen edgeChunks) edgeChunks) 0 0
          (tilingMask verts edgeChunks.flatten X) :=
        ⟨⟨(Nat.zero_or _).symm, Nat.zero_and _, fun _ ↦ by simp [EdgeVertSet],
          fun _ ⟨_, _, h0, _⟩ ↦ by simp at h0⟩, 0, Nat.zero_le _, rfl, fun _ h ↦ by omega⟩
      obtain ⟨Y, hXY, hY | hlt⟩ := hstep X hX hroot; · exact ⟨Y, hXY, hY⟩
      have hY_lt : tilingMask verts edgeChunks.flatten Y < 2 ^ edgeChunks.flatten.length :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_lt
          (Nat.geomSum_lt (by decide) fun _ h ↦ Finset.mem_range.mp h)
      obtain ⟨Q, hYQ, hQ⟩ :=
        ih (2 ^ edgeChunks.flatten.length - tilingMask verts edgeChunks.flatten Y) (by omega) Y rfl
      exact ⟨Q, hXY.trans hYQ, hQ⟩
  exact key _ P rfl

/-- **Cover-metagraph goal reachability theorem** (`main.tex` Section 2.3): if `checkCoverGraph`
and the swap table succeed on `(verts, fCount, edgeChunks, rawSwapChunks)` and `verifySubCert`
certifies `rootCert` with nonzero `goalMask`, then for *every* cover `C` (`F ⊆ C ⊆ A`) and *every*
`2`-districting `P` of `C`, `P` reaches a `2`-districting `Q` in `reComMetagraph C 2` containing
every domino of `dominoSetOfMask verts edgeChunks.flatten goalMask`. -/
theorem reachable_goal_of_verifySubCert {verts : List (ℤ × ℤ)} {fCount : Nat}
    {edgeChunks : List (List (Nat × Nat))}
    {rawSwapChunks : List (List (Nat × Nat × Nat × Nat))}
    {goalMask leafFuel treeFuel : Nat}
    {checkRef : Nat → List (Nat × List (Nat × Nat)) → Nat → Nat → Bool}
    {rootCert : SubCert}
    (hGraph : checkCoverGraph verts fCount edgeChunks = true)
    (hSwaps : (Table256.ofChunks16 rawSwapChunks).all
      (checkOneSwap (Table256.ofChunks16 edgeChunks)) = true)
    (hRef : ∀ idx remAdj vMask eMask, checkRef idx remAdj vMask eMask = true →
      ∃ sub fuel', verifySubCert (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks)
        goalMask 0 leafFuel (fun _ _ _ _ ↦ false) fuel' remAdj sub vMask eMask = true)
    (hCert : verifySubCert (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks)
      goalMask 0 leafFuel checkRef treeFuel
      (buildAdjList fCount (chunksLen edgeChunks) edgeChunks) rootCert 0 0 = true)
    {C : Finset (ℤ × ℤ)} (hFC : (verts.take fCount).toFinset ⊆ C) (hCA : C ⊆ verts.toFinset)
    (P : {P : Finpartition C // triangularLatticeGraph.IsDistricting C 2 P}) :
    ∃ Q : {Q : Finpartition C // triangularLatticeGraph.IsDistricting C 2 Q},
      (triangularLatticeGraph.reComMetagraph C 2).Reachable P Q ∧
      dominoSetOfMask verts edgeChunks.flatten goalMask ⊆ Q.1.parts := by
  have hg := checkCoverGraph_props hGraph
  obtain ⟨Q, hreach, hQ⟩ := reach_of_cert_outcome (fCount := fCount)
    (fun Q : Dist2 C ↦ natSubmask goalMask (tilingMask verts edgeChunks.flatten Q) = true)
    (fun X _ hroot ↦ by
      have hout := verifySubCert_sound_aux hg hSwaps
        (fun idx remAdj vMask eMask href _ hFC' hCA' hTerm' _ _ hinv ↦ by
          obtain ⟨sub, fuel', hsub_ok⟩ := hRef idx remAdj vMask eMask href
          exact verifySubCert_sound_aux hg hSwaps (fun _ _ _ _ hf ↦ Bool.noConfusion hf)
            hFC' hCA' hTerm' fuel' sub hinv hsub_ok)
        hFC hCA (fun h0 ↦ (h0 rfl).elim) treeFuel rootCert hroot hCert
      rcases hout with ⟨Y, hXY, ⟨_, hsubY⟩ | ⟨h0, _⟩ | hlt⟩
      · exact ⟨Y, hXY, .inl hsubY⟩
      · exact (h0 rfl).elim
      · exact ⟨Y, hXY, .inr hlt⟩)
    P
  exact ⟨Q, hreach, dominoSetOfMask_subset_of_natSubmask hg hCA hQ⟩

/-- **Unique-terminal metagraph connectivity theorem** (`main.tex` Section 2.3 and Section 2.4):
when `fCount = verts.length` (`F = C = A`) and `verifySubCert` certifies `rootCert` with
`goalMask = 0` and `termMask`, every `2`-districting of `verts.toFinset` reaches the unique
districting encoded by `termMask`, so `reComMetagraph verts.toFinset 2` is connected whenever
nonempty. -/
theorem connected_of_verifySubCert_unique {verts : List (ℤ × ℤ)}
    {edgeChunks : List (List (Nat × Nat))}
    {rawSwapChunks : List (List (Nat × Nat × Nat × Nat))}
    {termMask leafFuel treeFuel : Nat}
    {rootCert : SubCert}
    (hGraph : checkCoverGraph verts verts.length edgeChunks = true)
    (hSwaps : (Table256.ofChunks16 rawSwapChunks).all
      (checkOneSwap (Table256.ofChunks16 edgeChunks)) = true)
    (hCert : verifySubCert (buildSwapMaskTable (chunksLen edgeChunks) rawSwapChunks)
      0 termMask leafFuel (fun _ _ _ _ ↦ false) treeFuel
      (buildAdjList verts.length (chunksLen edgeChunks) edgeChunks) rootCert 0 0 = true)
    [Nonempty {P : Finpartition verts.toFinset //
      triangularLatticeGraph.IsDistricting verts.toFinset 2 P}] :
    (triangularLatticeGraph.reComMetagraph verts.toFinset 2).Connected := by
  have hg := checkCoverGraph_props hGraph; let R := verts.toFinset
  have hreach_term : ∀ P : Dist2 R, ∃ Q : Dist2 R,
      (triangularLatticeGraph.reComMetagraph R 2).Reachable P Q ∧
      tilingMask verts edgeChunks.flatten Q = termMask := fun P ↦
    reach_of_cert_outcome (fCount := verts.length)
      (fun Q : Dist2 R ↦ tilingMask verts edgeChunks.flatten Q = termMask)
      (fun X _ hroot ↦ by
        have hout := verifySubCert_sound_aux hg hSwaps (fun _ _ _ _ hf ↦ Bool.noConfusion hf)
          (by simp [R] : (verts.take verts.length).toFinset ⊆ R) (Finset.Subset.refl R)
          (fun _ ↦ ⟨rfl, rfl⟩) treeFuel rootCert hroot hCert
        rcases hout with ⟨Y, hXY, ⟨h0, _⟩ | ⟨_, heqY⟩ | hlt⟩
        · exact (h0 rfl).elim
        · exact ⟨Y, hXY, .inl heqY⟩
        · exact ⟨Y, hXY, .inr hlt⟩)
      P
  refine ⟨fun P₁ P₂ ↦ ?_⟩
  obtain ⟨Q₁, hr₁, hq₁⟩ := hreach_term P₁; obtain ⟨Q₂, hr₂, hq₂⟩ := hreach_term P₂
  have hQ_eq : Q₁ = Q₂ := Subtype.ext (Finpartition.ext (by
    rw [← dominoSetOfMask_tilingMask hg (Finset.Subset.refl R) Q₁,
      ← dominoSetOfMask_tilingMask hg (Finset.Subset.refl R) Q₂, hq₁, hq₂]))
  exact hr₁.trans (hQ_eq ▸ hr₂.symm)

end Papers.arxiv_2606_10152
