module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.ShallowCuttings
public import Papers.arxiv_2603_11898.TradeoffStructure

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 2a): Leaf-Bucketed `s`-ary Strip Tree for `lem:shallow_data_structure`

Formalizes the second half of Section 5 of Glazenburg & Staals (`main.tex:864-907`) unconditionally
under standard Lean axioms:

* **Leaf-bucketed `s`-ary strip tree (`ShallowNode`, `ShallowDom2DDS`)**: recursively partitions `P`
  into `t ≤ 2s - 1` vertical strips via `StripPartition.partitionRuns`, placing a `PrefixQueryDS`
  (`lem:prefix_queries` with threshold `r = 2sφ`) at every internal node of size `> 8sφ`, a 1D
  hive-graph structure (`OneDimDominanceDS`) at every single-`x` leaf, and greedy `≤ 8sφ`-sized 3D
  oracle buckets across all small multi-`x` leaves (`≤ 8sφ` points), encoding leaf `a` at
  `z = -a` so each bucket serves all its leaves with zero superlinearity hypothesis on `S`.
* **Lemma `lem:shallow_data_structure`** (`lemma_shallow_data_structure`, `main.tex:883-892`):
  achieves `O(S(8sφ) * n * log_s n / (sφ) + n log_s n)` space and
  `O(log n + log_s n * (k + log(n / (sφ) + 2) + Q(8sφ)))` query time for every monotone 3D weighted
  dominance oracle `(S, Q, C_k)`.
* **3D Tradeoff Oracle & Corollary `col:shallow_datastruct_specific_case`**
  (`tradeoffDom3DOracle`, `lemma_shallow_tradeoff_eps`, `col_shallow_datastruct_specific_case`,
  `main.tex:894-907`): instantiating the black-box oracle with `DominanceDS 1` at branching
  parameter `s_3 = max 2 ⌈m^{ε/4}⌉₊` yields `O_ε(n (sφ)^ε log_s n)` space and
  `O_ε(log_s n (log n + k))` query time for all `2 ≤ s ≤ n`, and when `φ ≤ C_φ log_2 n` with
  `s = ⌊log_2 n⌋₊`, yields `O_{ε, C_φ}(n (log_2 n)^{2ε} log_2 n / log_2 (log_2 n))` space and
  `O_{ε, C_φ}((log_2 n)^2 / log_2 (log_2 n))` query time.

## Main definitions

* `encodeLeafPoint`, `encodeLeafQuery`, `packLeaves`, `bucketIndicesAux`.
* `ShallowNode`, `ShallowDom2DDS`, `tradeoffDom3DOracle`.

## Main results

* `lemma_shallow_data_structure`.
* `lemma_shallow_tradeoff_eps`, `col_shallow_datastruct_specific_case`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### 3D Leaf-Bucket Encoding and Greedy Packing -/

/-- Encode a 2D weighted colored point `p` belonging to leaf `leafId` as a 3D `LiftCoord` point
`(p.x, p.y, -leafId)`. -/
@[expose] public def encodeLeafPoint {φ : ℕ} (leafId : ℕ)
    (p : ColoredPoint 2 φ ℝ ℕ) : ColoredPoint 3 φ LiftCoord ℕ :=
  ⟨fun
    | ⟨0, _⟩ => toLex (liftY (p.coord 0), false)
    | ⟨1, _⟩ => toLex (liftY (p.coord 1), false)
    | ⟨2, _⟩ => toLex (liftY (-(leafId : ℝ)), false),
   p.color, p.weight⟩

/-- Encode a 2D dominance query `q` targeted at leaf `leafId` as a 3D `LiftCoord` dominance query
`(q.x, q.y, -leafId)`. -/
@[expose] public def encodeLeafQuery (leafId : ℕ) (q : DominanceQuery 2 ℝ) :
    DominanceQuery 3 LiftCoord :=
  ⟨fun
    | ⟨0, _⟩ => toLex (liftY (q.corner 0), false)
    | ⟨1, _⟩ => toLex (liftY (q.corner 1), false)
    | ⟨2, _⟩ => toLex (liftY (-(leafId : ℝ)), false)⟩

/-- Exact dominance equivalence for leaf-bucket encoding: `encodeLeafQuery a q` dominates
`encodeLeafPoint b p` iff `q` dominates `p` and `a ≤ b`. -/
public theorem encodeLeafPoint_le_iff {φ : ℕ} (a b : ℕ)
    (p : ColoredPoint 2 φ ℝ ℕ) (q : DominanceQuery 2 ℝ) :
    (encodeLeafQuery a q).contains (encodeLeafPoint b p).coord ↔
      q.contains p.coord ∧ a ≤ b := by
  have hcoord : ∀ x y : ℝ,
      (toLex (liftY x, false) : LiftCoord) ≤ toLex (liftY y, false) ↔ x ≤ y := fun x y ↦ by
    simp only [Prod.Lex.le_iff, ofLex_toLex, liftY_lt_liftY_iff, liftY_inj, le_refl, and_true,
      ← le_iff_lt_or_eq]
  have h0 : (encodeLeafPoint b p).coord 0 ≤ (encodeLeafQuery a q).corner 0 ↔
      p.coord 0 ≤ q.corner 0 := hcoord _ _
  have h1 : (encodeLeafPoint b p).coord 1 ≤ (encodeLeafQuery a q).corner 1 ↔
      p.coord 1 ≤ q.corner 1 := hcoord _ _
  have h2 : (encodeLeafPoint b p).coord 2 ≤ (encodeLeafQuery a q).corner 2 ↔ a ≤ b := by
    dsimp only [encodeLeafPoint, encodeLeafQuery]
    simpa [neg_le_neg_iff, Nat.cast_le] using hcoord (-(b : ℝ)) (-(a : ℝ))
  constructor
  · intro hall
    refine ⟨fun ax ↦ ?_, h2.mp (hall 2)⟩
    rcases (show ax = 0 ∨ ax = 1 by fin_cases ax <;> decide) with rfl | rfl
    · exact h0.mp (hall 0)
    · exact h1.mp (hall 1)
  · rintro ⟨hq, hab⟩ ax
    rcases (show ax = 0 ∨ ax = 1 ∨ ax = 2 by fin_cases ax <;> decide) with rfl | rfl | rfl
    · exact h0.mpr (hq 0)
    · exact h1.mpr (hq 1)
    · exact h2.mpr hab

/-- Greedy sequential bucket packing loop with capacity `limit`. -/
public def packLeavesAux {γ : Type*} (limit : ℕ) (weight : γ → ℕ) :
    List γ → ℕ → List γ → List (List γ)
  | [], _, cur => if cur.isEmpty then [] else [cur.reverse]
  | x :: xs, curW, cur =>
    if curW + weight x ≤ limit then
      packLeavesAux limit weight xs (curW + weight x) (x :: cur)
    else
      cur.reverse :: packLeavesAux limit weight xs (weight x) [x]

/-- Greedily partition `xs` into contiguous buckets each of total `weight` at most `limit`. -/
@[expose] public def packLeaves {γ : Type*} (limit : ℕ) (weight : γ → ℕ) (xs : List γ) :
    List (List γ) :=
  packLeavesAux limit weight xs 0 []

/-- Adjacent-pair heaviness invariant for bucketed lists: every adjacent pair has total weight
strictly exceeding `limit`. -/
private def PairOver {γ : Type*} (limit : ℕ) (weight : γ → ℕ) : List (List γ) → Prop
  | [] => True
  | [_] => True
  | b₁ :: b₂ :: rest =>
    limit < (b₁.map weight).sum + (b₂.map weight).sum ∧ PairOver limit weight (b₂ :: rest)

private lemma PairOver.length_bound {γ : Type*} {limit : ℕ} {weight : γ → ℕ} :
    ∀ {bs : List (List γ)}, PairOver limit weight bs →
      (bs.length / 2) * (limit + 1) ≤ (bs.map fun b ↦ (b.map weight).sum).sum
  | [], _ => by simp
  | [_], _ => by simp
  | b₁ :: b₂ :: rest, ⟨hpair, hrest⟩ => by
    have ih : (rest.length / 2) * (limit + 1) ≤ (rest.map fun b ↦ (b.map weight).sum).sum := by
      cases rest with
      | nil => simp
      | cons b₃ tl => exact PairOver.length_bound hrest.2
    have hdiv : (b₁ :: b₂ :: rest).length / 2 = rest.length / 2 + 1 := by
      simp only [List.length_cons]; omega
    rw [hdiv, Nat.add_mul, one_mul]
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma packLeavesAux_spec {γ : Type*} (limit : ℕ) (weight : γ → ℕ) :
    ∀ (xs : List γ) (curW : ℕ) (cur : List γ),
      (∀ x ∈ xs, weight x ≤ limit) →
      curW = (cur.map weight).sum →
      curW ≤ limit →
      (cur = [] → curW = 0) →
      let out := packLeavesAux limit weight xs curW cur
      out.flatten = cur.reverse ++ xs ∧
        (∀ b ∈ out, (b.map weight).sum ≤ limit) ∧
        PairOver limit weight out ∧
        (cur ≠ [] → ∀ b₀ rest, out = b₀ :: rest → curW ≤ (b₀.map weight).sum) := by
  intro xs
  induction xs with
  | nil =>
    intro curW cur _ hcurW hle _
    cases cur with
    | nil => simp [packLeavesAux, PairOver]
    | cons c cs =>
      simp only [packLeavesAux, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton, PairOver]
      refine ⟨trivial, ?_, trivial, ?_⟩
      · intro b hb; subst hb; rw [List.map_reverse, List.sum_reverse]; omega
      · intro _ b₀ rest h
        injection h with hb₀ _
        subst hb₀; rw [List.map_reverse, List.sum_reverse]; omega
  | cons x xs ih =>
    intro curW cur hxs hcurW hle hnil0
    have hx_le : weight x ≤ limit := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, weight y ≤ limit := fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    unfold packLeavesAux
    split_ifs with hfit
    · have hcurW' : curW + weight x = ((x :: cur).map weight).sum := by
        simp only [List.map_cons, List.sum_cons]; omega
      obtain ⟨hflat, hbd, hpo, hhead⟩ :=
        ih (curW + weight x) (x :: cur) hxs' hcurW' hfit (fun h ↦ by cases h)
      refine ⟨?_, hbd, hpo, ?_⟩
      · rw [hflat, List.reverse_cons, List.append_assoc]; rfl
      · intro _ b₀ rest h
        have := hhead (List.cons_ne_nil x cur) b₀ rest h
        omega
    · have hcur_ne : cur ≠ [] := by
        intro hc; have := hnil0 hc; omega
      obtain ⟨hflat, hbd, hpo, hhead⟩ :=
        ih (weight x) [x] hxs' (by simp) hx_le (fun h ↦ by cases h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.flatten_cons, hflat, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | htl
        · rw [List.map_reverse, List.sum_reverse]; omega
        · exact hbd b htl
      · cases hrec : packLeavesAux limit weight xs (weight x) [x] with
        | nil => simp [PairOver]
        | cons b₂ rest =>
          rw [hrec] at hpo
          have hb₂ := hhead (List.cons_ne_nil x []) b₂ rest hrec
          refine ⟨?_, hpo⟩
          rw [List.map_reverse, List.sum_reverse]; omega
      · intro _ b₀ rest h
        injection h with hb₀ _
        subst hb₀; rw [List.map_reverse, List.sum_reverse]; omega

/-- Full specification of `packLeaves`: partitions `xs` into contiguous buckets of weight `≤ limit`
whose count satisfies `(out.length / 2) * (limit + 1) ≤ (xs.map weight).sum`. -/
public theorem packLeaves_spec {γ : Type*} (limit : ℕ) (weight : γ → ℕ) (xs : List γ)
    (hxs : ∀ x ∈ xs, weight x ≤ limit) :
    let out := packLeaves limit weight xs
    out.flatten = xs ∧
      (∀ b ∈ out, (b.map weight).sum ≤ limit) ∧
      (out.length / 2) * (limit + 1) ≤ (xs.map weight).sum := by
  obtain ⟨hflat, hbd, hpo, _⟩ := packLeavesAux_spec limit weight xs 0 [] hxs rfl (Nat.zero_le _)
    (fun _ ↦ rfl)
  simp only [List.reverse_nil, List.nil_append] at hflat
  have hsum_eq : ((packLeaves limit weight xs).map fun b ↦ (b.map weight).sum).sum =
      (xs.map weight).sum := by
    conv_rhs => rw [← hflat, List.map_flatten, List.sum_flatten, List.map_map]
    rfl
  exact ⟨hflat, hbd, hsum_eq ▸ hpo.length_bound⟩

/-- Map each flattened position in `bs` to its bucket index (starting from `bIdx`). -/
public def bucketIndicesAux {γ : Type*} (bIdx : ℕ) : List (List γ) → List ℕ
  | [] => []
  | b :: bs => List.replicate b.length bIdx ++ bucketIndicesAux (bIdx + 1) bs

/-- `bucketIndicesAux` has the same length as the flattened bucket list. -/
public theorem bucketIndicesAux_length {γ : Type*} :
    ∀ (bIdx : ℕ) (bs : List (List γ)), (bucketIndicesAux bIdx bs).length = bs.flatten.length
  | _, [] => rfl
  | bIdx, b :: bs => by
    simp only [bucketIndicesAux, List.length_append, List.length_replicate, List.flatten_cons,
      bucketIndicesAux_length (bIdx + 1) bs]

/-- Every flattened position `k` maps to an in-range bucket index `j` whose bucket contains
`bs.flatten[k]`. -/
public theorem bucketIndicesAux_getElem {γ : Type*} :
    ∀ (bIdx : ℕ) (bs : List (List γ)) (k : ℕ) (hk : k < bs.flatten.length),
      ∃ j : Fin bs.length,
        (bucketIndicesAux bIdx bs)[k]'(by rw [bucketIndicesAux_length]; exact hk) = bIdx + j.val ∧
        bs.flatten[k] ∈ bs[j]
  | _, [], k, hk => by simp at hk
  | bIdx, b :: bs, k, hk => by
    by_cases hkb : k < b.length
    · refine ⟨⟨0, Nat.succ_pos _⟩, ?_, ?_⟩
      · simp only [bucketIndicesAux, add_zero]
        rw [List.getElem_append_left (by simp [hkb]), List.getElem_replicate]
      · simp only [List.flatten_cons, List.getElem_append_left hkb]
        exact List.getElem_mem hkb
    · have hge : b.length ≤ k := le_of_not_gt hkb
      have hk' : k - b.length < bs.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hk; omega
      obtain ⟨j, hj_eq, hj_mem⟩ := bucketIndicesAux_getElem (bIdx + 1) bs (k - b.length) hk'
      refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_, ?_⟩
      · have hrep : (List.replicate b.length bIdx).length = b.length := List.length_replicate
        have hnot : ¬ k < (List.replicate b.length bIdx).length := by omega
        simp only [bucketIndicesAux, List.getElem_append_right (le_of_not_gt hnot), hrep]
        rw [hj_eq]; omega
      · simp only [List.flatten_cons, List.getElem_append_right hge]
        exact hj_mem

/-! ### Non-Nested `ShallowNode` and `ShallowDom2DDS` -/

/-- Non-nested binary-expanded `s`-ary strip tree for 2D dominance queries using `PrefixQueryDS` at
large internal nodes, `OneDimDominanceDS` at single-`x` leaves, and bucketed 3D oracles at small
multi-`x` leaves (`lem:shallow_data_structure`, `main.tex:864-892`). -/
public inductive ShallowNode (φ : ℕ) (S Q : ℕ → ℕ) (C_k : ℕ)
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k) where
  /-- Empty tree (no points). -/
  | empty
  /-- Single `x`-coordinate leaf holding all points with `coord 0 = x0` in a 1D structure. -/
  | xLeaf (x0 : ℝ) (dsY : OneDimDominanceDS φ ℝ ℕ)
  /-- Small multi-`x` leaf (`≤ 8 * s * φ` points) served by a shared 3D leaf bucket. -/
  | smallLeaf (leafId : ℕ)
  /-- Large internal node storing `PrefixQueryDS` over its `t` strips and a binary router tree. -/
  | level (t : ℕ) (prefDS : PrefixQueryDS φ S Q C_k oracle)
      (routerRoot : ShallowNode φ S Q C_k oracle)
  /-- Internal binary router node expanding an `s`-ary level to constant degree `2`. -/
  | router (splitX : ℝ) (left right : ShallowNode φ S Q C_k oracle)
  /-- Strip entry recording its minimum `x`-key, `0`-based strip index, and recursive child. -/
  | strip (minX : ℝ) (stripIdx : ℕ) (child : ShallowNode φ S Q C_k oracle)

/-- Structural size of a `ShallowNode`. -/
@[expose] public def ShallowNode.size {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k} :
    ShallowNode φ S Q C_k oracle → ℕ
  | .empty => 1
  | .xLeaf _ dsY => dsY.size + 1
  | .smallLeaf _ => 1
  | .level _ prefDS routerRoot => prefDS.size + routerRoot.size + 1
  | .router _ l r => l.size + r.size + 1
  | .strip _ _ child => child.size + 1

/-- Convert a `RouterTree` whose leaves are `ShallowNode`s into a single `ShallowNode`. -/
@[expose] public def ShallowNode.ofRouter {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k} :
    RouterTree ℝ (ShallowNode φ S Q C_k oracle) → ShallowNode φ S Q C_k oracle
  | .leaf _ nd => nd
  | .branch sp l r => .router sp (ofRouter l) (ofRouter r)

/-- Helper to query a `PrefixQueryDS` for strip prefix `0 .. idx - 1` and accumulate into `acc`. -/
@[expose] public noncomputable def queryLevelPrefix {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k}
    (curLvl : Option (ℕ × PrefixQueryDS φ S Q C_k oracle)) (qy : ℝ) (idx : ℕ)
    (acc : ColorAcc φ ℕ) : Timed (ColorAcc φ ℕ) :=
  if 0 < idx then
    match curLvl with
    | some (t, prefDS) =>
      if hlt : idx - 1 < t then
        let rp := prefDS.query qy ⟨idx - 1, hlt⟩
        let rAcc := acc.addList rp.val
        ⟨rAcc.val, rp.steps + rAcc.steps + 1⟩
      else ⟨acc, 1⟩
    | none => ⟨acc, 1⟩
  else ⟨acc, 1⟩

/-- Helper to query a bucketed leaf oracle and accumulate into `acc`. -/
@[expose] public noncomputable def queryBucketLeaf {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k}
    (bucketOfLeaf : Array ℕ) (buckets : Array oracle.Carrier)
    (leafId : ℕ) (q : DominanceQuery 2 ℝ) (acc : ColorAcc φ ℕ) : Timed (ColorAcc φ ℕ) :=
  match bucketOfLeaf[leafId]? with
  | none => ⟨acc, 1⟩
  | some bIdx =>
    match buckets[bIdx]? with
    | none => ⟨acc, 1⟩
    | some ds3 =>
      let r3 := oracle.query ds3 (encodeLeafQuery leafId q)
      let rAcc := acc.addList r3.val
      ⟨rAcc.val, r3.steps + rAcc.steps + 1⟩

/-- Structurally recursive root-to-leaf dominance query on a `ShallowNode`, accumulating color
frequencies into `acc`. -/
@[expose] public noncomputable def ShallowNode.queryNode {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k}
    (bucketOfLeaf : Array ℕ) (buckets : Array oracle.Carrier) (q : DominanceQuery 2 ℝ) :
    Option (ℕ × PrefixQueryDS φ S Q C_k oracle) →
    ShallowNode φ S Q C_k oracle → ColorAcc φ ℕ → Timed (ColorAcc φ ℕ)
  | _, .empty, acc => ⟨acc, 1⟩
  | _, .xLeaf x0 dsY, acc =>
    if x0 ≤ q.corner 0 then
      let r1 := dsY.query ⟨fun _ ↦ q.corner 1⟩
      let rAcc := acc.addList r1.val
      ⟨rAcc.val, r1.steps + rAcc.steps + 1⟩
    else ⟨acc, 1⟩
  | _, .smallLeaf leafId, acc => queryBucketLeaf bucketOfLeaf buckets leafId q acc
  | _, .level t prefDS routerRoot, acc =>
    let r := queryNode bucketOfLeaf buckets q (some (t, prefDS)) routerRoot acc
    ⟨r.val, r.steps + 1⟩
  | curLvl, .router sp l r, acc =>
    let res :=
      if sp ≤ q.corner 0 then
        queryNode bucketOfLeaf buckets q curLvl r acc
      else
        queryNode bucketOfLeaf buckets q curLvl l acc
    ⟨res.val, res.steps + 1⟩
  | curLvl, .strip minX idx child, acc =>
    if minX ≤ q.corner 0 then
      let rPref := queryLevelPrefix curLvl (q.corner 1) idx acc
      let rChild := queryNode bucketOfLeaf buckets q none child rPref.val
      ⟨rChild.val, rPref.steps + rChild.steps + 1⟩
    else ⟨acc, 1⟩

/-- Complete 2D shallow-cutting dominance data structure (`lem:shallow_data_structure`,
`main.tex:883-892`). -/
public structure ShallowDom2DDS (φ : ℕ) (S Q : ℕ → ℕ) (C_k : ℕ)
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k) where
  /-- Root of the strip tree. -/
  root : ShallowNode φ S Q C_k oracle
  /-- Mapping from `leafId` to leaf-bucket index. -/
  bucketOfLeaf : Array ℕ
  /-- Shared 3D weighted dominance oracles, one per leaf bucket (each of size `≤ 8 * s * φ`). -/
  buckets : Array oracle.Carrier

/-- Total space usage of a `ShallowDom2DDS`. -/
@[expose] public def ShallowDom2DDS.size {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k}
    (ds : ShallowDom2DDS φ S Q C_k oracle) : ℕ :=
  ds.root.size + ds.bucketOfLeaf.size + (ds.buckets.toList.map oracle.size).sum + 1

/-- Space expansion for `ShallowDom2DDS.mk`. -/
@[simp] public theorem ShallowDom2DDS.size_mk {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k}
    (root : ShallowNode φ S Q C_k oracle) (bOf : Array ℕ) (bks : Array oracle.Carrier) :
    (ShallowDom2DDS.mk root bOf bks).size =
      root.size + bOf.size + (bks.toList.map oracle.size).sum + 1 := rfl

/-- Size of a `.smallLeaf` node is `1`. -/
@[simp] public theorem ShallowNode.size_smallLeaf {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k} (leafId : ℕ) :
    (ShallowNode.smallLeaf leafId : ShallowNode φ S Q C_k oracle).size = 1 := rfl

/-- Answer a 2D dominance query on a `ShallowDom2DDS`. -/
@[expose] public noncomputable def ShallowDom2DDS.query {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k}
    (ds : ShallowDom2DDS φ S Q C_k oracle) (q : DominanceQuery 2 ℝ) : Timed (List (Fin φ × ℕ)) :=
  let rWalk := ds.root.queryNode ds.bucketOfLeaf ds.buckets q none (ColorAcc.empty φ ℕ)
  let rRep := rWalk.val.report
  ⟨rRep.val, rWalk.steps + rRep.steps⟩

/-- Query formula for a singleton `smallLeaf 0` shallow structure holding one 3D oracle `ds3`. -/
public theorem ShallowDom2DDS.query_singleton_smallLeaf {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k} (ds3 : oracle.Carrier)
    (q : DominanceQuery 2 ℝ) :
    (ShallowDom2DDS.mk (.smallLeaf 0) #[0] #[ds3]).query q =
      let r3 := oracle.query ds3 (encodeLeafQuery 0 q)
      let rAcc := (ColorAcc.empty φ ℕ).addList r3.val
      let rRep := rAcc.val.report
      ⟨rRep.val, (r3.steps + rAcc.steps + 1) + rRep.steps⟩ := rfl

/-! ### Helper Lemmas for `ShallowNode.ofRouter` and Leaf Buckets -/

private lemma shallow_ofRouter_size {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k} :
    ∀ (rt : RouterTree ℝ (ShallowNode φ S Q C_k oracle)),
      (ShallowNode.ofRouter rt).size =
        (rt.leaves.map fun p ↦ p.2.size).sum + (rt.numNodes - rt.leaves.length) ∧
      rt.leaves.length ≤ rt.numNodes
  | .leaf _ _ => by simp [ShallowNode.ofRouter]
  | .branch _ l r => by
    obtain ⟨hsL, hleL⟩ := shallow_ofRouter_size l
    obtain ⟨hsR, hleR⟩ := shallow_ofRouter_size r
    refine ⟨?_, ?_⟩
    · simp only [ShallowNode.ofRouter, ShallowNode.size, RouterTree.leaves_branch,
        RouterTree.numNodes_branch,
        List.map_append, List.sum_append, List.length_append]
      omega
    · simp only [RouterTree.leaves_branch, RouterTree.numNodes_branch, List.length_append]
      omega

private lemma shallow_queryNode_ofRouter {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k}
    (bucketOfLeaf : Array ℕ) (buckets : Array oracle.Carrier) (q : DominanceQuery 2 ℝ)
    (curLvl : Option (ℕ × PrefixQueryDS φ S Q C_k oracle)) :
    ∀ (rt : RouterTree ℝ (ShallowNode φ S Q C_k oracle)) (acc : ColorAcc φ ℕ),
      ((ShallowNode.ofRouter rt).queryNode bucketOfLeaf buckets q curLvl acc).val =
        ((rt.route (q.corner 0)).val.2.queryNode bucketOfLeaf buckets q curLvl acc).val ∧
      ((ShallowNode.ofRouter rt).queryNode bucketOfLeaf buckets q curLvl acc).steps ≤
        rt.height +
          ((rt.route (q.corner 0)).val.2.queryNode bucketOfLeaf buckets q curLvl acc).steps
  | .leaf _ _, _ => by
    simp [ShallowNode.ofRouter, RouterTree.route, RouterTree.height]
  | .branch sp l r, acc => by
    have ihL := shallow_queryNode_ofRouter bucketOfLeaf buckets q curLvl l acc
    have ihR := shallow_queryNode_ofRouter bucketOfLeaf buckets q curLvl r acc
    by_cases hsp : sp ≤ q.corner 0
    · simp only [ShallowNode.ofRouter, ShallowNode.queryNode, RouterTree.route_branch,
        RouterTree.height_branch, hsp, ↓reduceIte]
      exact ⟨ihR.1, by omega⟩
    · simp only [ShallowNode.ofRouter, ShallowNode.queryNode, RouterTree.route_branch,
        RouterTree.height_branch, hsp, ↓reduceIte]
      exact ⟨ihL.1, by omega⟩

/-- Exact predicate for a bucketed leaf store `(bucketOfLeaf, buckets)` accurately serving a
global list `globalLeaves` of strictly `x`-increasing small leaves. -/
@[expose] public def ValidLeafStore {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k)
    (r : ℕ) (globalLeaves : List (PointSet 2 φ ℝ ℕ))
    (bucketOfLeaf : Array ℕ) (buckets : Array oracle.Carrier) : Prop :=
  ∀ (leafId : ℕ) (hId : leafId < globalLeaves.length) (q : DominanceQuery 2 ℝ),
    (∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length, leafId < id' →
      ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0) →
    ∃ bIdx ds3,
      bucketOfLeaf[leafId]? = some bIdx ∧
      buckets[bIdx]? = some ds3 ∧
      CorrectReport globalLeaves[leafId] q.contains
        (oracle.query ds3 (encodeLeafQuery leafId q)).val ∧
      (oracle.query ds3 (encodeLeafQuery leafId q)).steps ≤
        Q (4 * r) + C_k * outputComplexity globalLeaves[leafId] q.contains

private lemma nat_div_add_le (a b r : ℕ) : a / r + b / r ≤ (a + b) / r := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hrp : 0 < r := Nat.pos_of_ne_zero hr
    have h1 : (a / r) * r ≤ a := Nat.div_mul_le_self a r
    have h2 : (b / r) * r ≤ b := Nat.div_mul_le_self b r
    have h3 : (a / r + b / r) * r ≤ a + b := by rw [Nat.add_mul]; omega
    exact (Nat.le_div_iff_mul_le hrp).mpr h3

private lemma finRange_filter_lt_eq :
    ∀ (t m : ℕ) (hm : m ≤ t),
      ((List.finRange t).filter fun u ↦ decide (u.val < m)) =
        (List.finRange m).map fun j ↦ ⟨j.val, by have := j.isLt; omega⟩
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | t + 1, m, hm => by
    by_cases hmt : m = t + 1
    · subst hmt
      have h1 : ((List.finRange (t + 1)).filter fun u ↦ decide (u.val < t + 1)) =
          List.finRange (t + 1) := by
        rw [List.filter_eq_self]
        intro u _; exact decide_eq_true u.isLt
      rw [h1]
      symm
      exact List.map_id _
    · have hle : m ≤ t := by omega
      rw [List.finRange_succ_last, List.filter_append, List.filter_map, List.filter_singleton]
      have hnot : ¬ (Fin.last t).val < m := by simp; omega
      simp only [decide_eq_false hnot, Bool.cond_false, List.append_nil]
      rw [show (fun x ↦ decide (x.val < m)) ∘ Fin.castSucc = fun a : Fin t ↦ decide (a.val < m)
          from rfl, finRange_filter_lt_eq t m hle, List.map_map]
      apply List.map_congr_left
      intro j _; ext; rfl

private lemma finRange_filter_le_sub_one (t idx : ℕ) (h0 : 0 < idx) (hidx : idx < t) :
    ((List.finRange t).filter fun u ↦ decide (u.val ≤ idx - 1)) =
      (List.finRange idx).map fun j ↦ ⟨j.val, by have := j.isLt; omega⟩ := by
  have hfeq : ((List.finRange t).filter fun u ↦ decide (u.val ≤ idx - 1)) =
      ((List.finRange t).filter fun u ↦ decide (u.val < idx)) := by
    apply List.filter_congr; intro u _; simp only [decide_eq_decide]; omega
  rw [hfeq]
  exact finRange_filter_lt_eq t idx (le_of_lt hidx)

private lemma shallow_build_children {φ : ℕ} (s : ℕ) {S Q : ℕ → ℕ} {C_k : ℕ}
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k)
    (r d cap : ℕ) (runs : List (KeyRun ℝ (ColoredPoint 2 φ ℝ ℕ)))
    (ss : List (Strip ℝ (ColoredPoint 2 φ ℝ ℕ)))
    (hruns : ∀ run ∈ runs, run.items ≠ [] ∧ ∀ p ∈ run.items, p.coord 0 = run.key)
    (hss_flat : flattenStripsRuns ss = runs)
    (hss_val : ∀ st ∈ ss, StripValid cap st)
    (hcap_le : cap ≤ s ^ d * (4 * r))
    (ih : ∀ (runs' : List (KeyRun ℝ (ColoredPoint 2 φ ℝ ℕ))) (nextId' : ℕ),
      runs' ≠ [] →
      runs'.Pairwise (fun a b ↦ a.key < b.key) →
      (∀ run ∈ runs', run.items ≠ [] ∧ ∀ p ∈ run.items, p.coord 0 = run.key) →
      (runs'.length = 1 ∨ (flattenRuns runs').length ≤ s ^ d * (4 * r)) →
      ∃ (nd : ShallowNode φ S Q C_k oracle) (leaves : List (PointSet 2 φ ℝ ℕ)),
        let N' := (flattenRuns runs').length
        nd.size ≤
          d * (2 * 10 ^ 14 + 1) * (N' / r) * (S (4 * r) + 10) + (d + 1) * 10 * N' ∧
        (∀ L ∈ leaves, 1 ≤ L.length ∧ L.length ≤ 4 * r ∧
          ∀ p ∈ L, ∃ run ∈ runs', p ∈ run.items) ∧
        (leaves.map List.length).sum ≤ N' ∧
        ∀ (globalLeaves : List (PointSet 2 φ ℝ ℕ))
          (bucketOfLeaf : Array ℕ) (buckets : Array oracle.Carrier),
          ValidLeafStore oracle r globalLeaves bucketOfLeaf buckets →
          (hlen_g : nextId' + leaves.length ≤ globalLeaves.length) →
          (∀ i : Fin leaves.length,
            globalLeaves[nextId' + i.val]'(by have := i.isLt; omega) = leaves[i]) →
          ∀ (q : DominanceQuery 2 ℝ),
            (∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length, nextId' + leaves.length ≤ id' →
              ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0) →
            ∀ (acc : ColorAcc φ ℕ), acc.Valid →
              let res := nd.queryNode bucketOfLeaf buckets q none acc
              let k := outputComplexity (flattenRuns runs') q.contains
              res.val.Valid ∧
              (∀ c : Fin φ, res.val.totals c =
                acc.totals c + colorWeight (flattenRuns runs') q.contains c) ∧
              res.steps ≤
                d * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N' / r + 2) + 158 +
                  Q (4 * r) + (C_k + 1) * k) +
                (Nat.clog 2 (2 * N' + 1) + Q (4 * r) + (C_k + 2) * k + 5)) :
    ∀ (sub : List (Strip ℝ (ColoredPoint 2 φ ℝ ℕ))) (idx0 id0 : ℕ),
      (∀ st ∈ sub, st ∈ ss) →
      sub.Pairwise (fun a b ↦ a.maxKey < b.minKey) →
      ∃ (entries : List (ℝ × ShallowNode φ S Q C_k oracle))
        (subLeaves : List (PointSet 2 φ ℝ ℕ)),
        entries.length = sub.length ∧
        (∀ j : Fin sub.length,
          ∃ child, entries[j.val]? =
            some (sub[j].minKey, ShallowNode.strip sub[j].minKey (idx0 + j.val) child)) ∧
        (entries.map fun e ↦ e.2.size).sum ≤
          d * (2 * 10 ^ 14 + 1) * ((flattenStrips sub).length / r) * (S (4 * r) + 10) +
          (d + 1) * 10 * (flattenStrips sub).length + sub.length ∧
        (∀ L ∈ subLeaves, 1 ≤ L.length ∧ L.length ≤ 4 * r ∧
          ∀ p ∈ L, ∃ st ∈ sub, ∃ run ∈ st.runs, p ∈ run.items) ∧
        (subLeaves.map List.length).sum ≤ (flattenStrips sub).length ∧
        (∀ (j : Fin sub.length) (child : ShallowNode φ S Q C_k oracle),
          entries[j.val]? =
            some (sub[j].minKey, ShallowNode.strip sub[j].minKey (idx0 + j.val) child) →
          ∀ (globalLeaves : List (PointSet 2 φ ℝ ℕ))
            (bucketOfLeaf : Array ℕ) (buckets : Array oracle.Carrier),
            ValidLeafStore oracle r globalLeaves bucketOfLeaf buckets →
            (hlen_s : id0 + subLeaves.length ≤ globalLeaves.length) →
            (∀ u : Fin subLeaves.length,
              globalLeaves[id0 + u.val]'(by have := u.isLt; omega) = subLeaves[u]) →
            ∀ (q : DominanceQuery 2 ℝ),
              (∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length,
                id0 + subLeaves.length ≤ id' →
                ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0) →
              (∀ j' : Fin sub.length, j.val < j'.val → q.corner 0 < sub[j'].minKey) →
              ∀ (acc : ColorAcc φ ℕ), acc.Valid →
                let res := child.queryNode bucketOfLeaf buckets q none acc
                let k := outputComplexity (flattenRuns sub[j].runs) q.contains
                res.val.Valid ∧
                (∀ c : Fin φ, res.val.totals c =
                  acc.totals c + colorWeight (flattenRuns sub[j].runs) q.contains c) ∧
                res.steps ≤
                  d * (Nat.clog 2 (2 * s) +
                    3 * Nat.clog 2 ((flattenRuns sub[j].runs).length / r + 2) +
                    158 + Q (4 * r) + (C_k + 1) * k) +
                  (Nat.clog 2 (2 * (flattenRuns sub[j].runs).length + 1) +
                    Q (4 * r) + (C_k + 2) * k + 5)) := by
  intro sub
  induction sub with
  | nil =>
    intro idx0 id0 _ _
    exact ⟨[], [], rfl, fun j ↦ j.elim0,
      by simp,
      by simp, by simp, fun j ↦ j.elim0⟩
  | cons st rest ihs =>
    intro idx0 id0 hsub_ss hsub_pw
    have hst_ss : st ∈ ss := hsub_ss st List.mem_cons_self
    have hst_val := hss_val st hst_ss
    have hst_runs_sub : ∀ u ∈ st.runs, u ∈ runs := fun u hu ↦ by
      rw [← hss_flat]
      simp only [flattenStripsRuns_eq_flatten, List.mem_flatten, List.mem_map]
      exact ⟨st.runs, ⟨st, hst_ss, rfl⟩, hu⟩
    have hst_bound : st.runs.length = 1 ∨ (flattenRuns st.runs).length ≤ s ^ d * (4 * r) := by
      by_cases h1 : st.runs.length = 1
      · exact Or.inl h1
      · have hgt : 1 < st.runs.length := by
          have := List.length_pos_of_ne_nil hst_val.1; omega
        exact Or.inr (le_trans (hst_val.2.1 ▸ hst_val.2.2.2.2.2.2 hgt) hcap_le)
    obtain ⟨ch, chLeaves, hch_sz, hch_lf, hch_sum, hch_q⟩ :=
      ih st.runs id0 hst_val.1 hst_val.2.2.1
        (fun u hu ↦ hruns u (hst_runs_sub u hu)) hst_bound
    obtain ⟨restEntries, restLeaves, hre_len, hre_form, hre_sz, hre_lf, hre_sum, hre_q⟩ :=
      ihs (idx0 + 1) (id0 + chLeaves.length)
        (fun u hu ↦ hsub_ss u (List.mem_cons_of_mem st hu))
        (List.pairwise_cons.mp hsub_pw).2
    refine ⟨(st.minKey, ShallowNode.strip st.minKey idx0 ch) :: restEntries,
      chLeaves ++ restLeaves, by simp [hre_len], ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rcases j with ⟨jv, hjv⟩
      cases jv with
      | zero => exact ⟨ch, by simp⟩
      | succ jv' =>
        obtain ⟨c', hc'⟩ := hre_form ⟨jv', by simpa using hjv⟩
        exact ⟨c', by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc'⟩
    · have hflat_len : (flattenStrips (st :: rest)).length =
          (flattenRuns st.runs).length + (flattenStrips rest).length := by
        simp
      have hdiv := nat_div_add_le (flattenRuns st.runs).length (flattenStrips rest).length r
      have hmul_div :
          d * (2 * 10 ^ 14 + 1) * ((flattenRuns st.runs).length / r) * (S (4 * r) + 10) +
          d * (2 * 10 ^ 14 + 1) * ((flattenStrips rest).length / r) * (S (4 * r) + 10) ≤
          d * (2 * 10 ^ 14 + 1) * ((flattenStrips (st :: rest)).length / r) *
            (S (4 * r) + 10) := by
        rw [hflat_len]
        have hEq :
            d * (2 * 10 ^ 14 + 1) * ((flattenRuns st.runs).length / r) * (S (4 * r) + 10) +
            d * (2 * 10 ^ 14 + 1) * ((flattenStrips rest).length / r) * (S (4 * r) + 10) =
            d * (2 * 10 ^ 14 + 1) *
              ((flattenRuns st.runs).length / r + (flattenStrips rest).length / r) *
              (S (4 * r) + 10) := by ring
        rw [hEq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdiv)
      have hlin : (d + 1) * 10 * (flattenRuns st.runs).length +
          (d + 1) * 10 * (flattenStrips rest).length =
          (d + 1) * 10 * (flattenStrips (st :: rest)).length := by
        rw [hflat_len]; ring
      simp only [List.map_cons, List.sum_cons, ShallowNode.size, List.length_cons]
      omega
    · intro L hL
      rcases List.mem_append.mp hL with hL1 | hL2
      · obtain ⟨h1, h2, h3⟩ := hch_lf L hL1
        exact ⟨h1, h2, fun p hp ↦
          let ⟨run, hrun, hpi⟩ := h3 p hp; ⟨st, List.mem_cons_self, run, hrun, hpi⟩⟩
      · obtain ⟨h1, h2, h3⟩ := hre_lf L hL2
        exact ⟨h1, h2, fun p hp ↦
          let ⟨st', hst', run, hrun, hpi⟩ := h3 p hp
          ⟨st', List.mem_cons_of_mem st hst', run, hrun, hpi⟩⟩
    · simp only [List.map_append, List.sum_append]
      have hflat_len : (flattenStrips (st :: rest)).length =
          (flattenRuns st.runs).length + (flattenStrips rest).length := by
        simp
      omega
    · intro j child hchild globalLeaves bucketOfLeaf buckets hstore hlen_g hmatch q hright
        hright_strip acc hacc
      rcases j with ⟨jv, hjv⟩
      cases jv with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hchild
        injection hchild with _ hnd
        injection hnd with _ _ hch_eq
        subst hch_eq
        have hlen_c : id0 + chLeaves.length ≤ globalLeaves.length := by
          simp only [List.length_append] at hlen_g; omega
        have hmatch_c : ∀ i : Fin chLeaves.length,
            globalLeaves[id0 + i.val]'(by omega) = chLeaves[i] := fun i ↦ by
          have hm := hmatch ⟨i.val, by simp; omega⟩
          simpa [List.getElem_append_left i.isLt] using hm
        have hright_c : ∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length,
            id0 + chLeaves.length ≤ id' →
            ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0 := by
          intro id' hId' hge p hp
          by_cases hlt_all : id' < id0 + (chLeaves ++ restLeaves).length
          · have hsub_lt : id' - id0 - chLeaves.length < restLeaves.length := by
              simp only [List.length_append] at hlt_all; omega
            have hm := hmatch ⟨id' - id0, by omega⟩
            simp only [Fin.getElem_fin] at hm
            have hidx_eq : id0 + (id' - id0) = id' := by omega
            have hget_r : (chLeaves ++ restLeaves)[id' - id0]'(by omega) =
                restLeaves[id' - id0 - chLeaves.length]'hsub_lt := by
              rw [List.getElem_append_right (by omega)]
            have hp_rest : p ∈ restLeaves[id' - id0 - chLeaves.length]'hsub_lt := by
              rw [← hget_r, ← hm]; simpa [hidx_eq] using hp
            obtain ⟨_, _, hmem_r⟩ := hre_lf _ (List.getElem_mem hsub_lt)
            obtain ⟨st', hst'_rest, run, hrun, hpi⟩ := hmem_r p hp_rest
            obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hst'_rest
            have hq_lt_min : q.corner 0 < st'.minKey := by
              have := hright_strip ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ (Nat.succ_pos k)
              simpa [hk_eq] using this
            have hst'_val := hss_val st' (hsub_ss st' (List.mem_cons_of_mem st hst'_rest))
            have hrun_in : run ∈ runs := by
              rw [← hss_flat]
              simp only [flattenStripsRuns_eq_flatten, List.mem_flatten, List.mem_map]
              exact ⟨st'.runs, ⟨st', hsub_ss st' (List.mem_cons_of_mem st hst'_rest), rfl⟩,
                hrun⟩
            have hp_x : p.coord 0 = run.key := (hruns run hrun_in).2 p hpi
            have hmin_le : st'.minKey ≤ run.key := (hst'_val.2.2.2.1 run hrun).1
            exact lt_of_lt_of_le hq_lt_min (hp_x.symm ▸ hmin_le)
          · exact hright id' hId' (le_of_not_gt hlt_all) p hp
        exact hch_q globalLeaves bucketOfLeaf buckets hstore hlen_c hmatch_c
          q hright_c acc hacc
      | succ jv' =>
        have hjv'_lt : jv' < rest.length := by simpa using hjv
        simp only [List.getElem?_cons_succ] at hchild
        have hlen_r : (id0 + chLeaves.length) + restLeaves.length ≤ globalLeaves.length := by
          simp only [List.length_append] at hlen_g; omega
        have hmatch_r : ∀ u : Fin restLeaves.length,
            globalLeaves[(id0 + chLeaves.length) + u.val]'(by omega) = restLeaves[u] := by
          intro u
          have hm := hmatch ⟨chLeaves.length + u.val, by simp⟩
          have hidx_eq : id0 + (chLeaves.length + u.val) = (id0 + chLeaves.length) + u.val :=
            by omega
          have h1 : (chLeaves ++ restLeaves)[chLeaves.length + u.val]'(by simp) =
              restLeaves[u] := by
            simp [List.getElem_append_right (Nat.le_add_right chLeaves.length u.val)]
          simpa [hidx_eq, h1] using hm
        have hright_r : ∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length,
            (id0 + chLeaves.length) + restLeaves.length ≤ id' →
            ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0 := fun id' hId' hge ↦
          hright id' hId' (by simp only [List.length_append]; omega)
        have hright_st : ∀ j' : Fin rest.length, jv' < j'.val →
            q.corner 0 < rest[j'].minKey := fun j' hj' ↦ by
          have := hright_strip ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (Nat.succ_lt_succ hj')
          simpa using this
        have hchild' : restEntries[jv']? =
            some (rest[jv'].minKey,
              ShallowNode.strip rest[jv'].minKey ((idx0 + 1) + jv') child) := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hchild
        exact hre_q ⟨jv', hjv'_lt⟩ child hchild' globalLeaves bucketOfLeaf buckets hstore
          hlen_r hmatch_r q hright_r hright_st acc hacc

private lemma shallow_level_query {φ : ℕ} (s : ℕ) {S Q : ℕ → ℕ} {C_k : ℕ}
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k)
    (r d nextId : ℕ)
    (runs : List (KeyRun ℝ (ColoredPoint 2 φ ℝ ℕ)))
    (ss : List (Strip ℝ (ColoredPoint 2 φ ℝ ℕ)))
    (prefDS : PrefixQueryDS φ S Q C_k oracle)
    (entries : List (ℝ × ShallowNode φ S Q C_k oracle))
    (subLeaves : List (PointSet 2 φ ℝ ℕ))
    (rt : RouterTree ℝ (ShallowNode φ S Q C_k oracle))
    (hruns : ∀ run ∈ runs, run.items ≠ [] ∧ ∀ p ∈ run.items, p.coord 0 = run.key)
    (hss_flat : flattenStripsRuns ss = runs)
    (hss_val : ∀ st ∈ ss, StripValid (((flattenRuns runs).length + s - 1) / s) st)
    (hss_pw : ss.Pairwise (fun a b ↦ a.maxKey < b.minKey))
    (hss_len2s : ss.length ≤ 2 * s - 1)
    (ht_pos : 1 ≤ ss.length)
    (hpref_q : ∀ (q : ℝ) (j : Fin ss.length),
      let Ps : Fin ss.length → PointSet 1 φ ℝ ℕ :=
        fun u ↦ (flattenRuns ss[u].runs).map ColoredPoint.dropHead
      let res := prefDS.query q j
      let k := outputComplexity (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q)
      CorrectReport (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q) res.val ∧
        res.steps ≤ 3 * Nat.clog 2 ((flattenRuns runs).length / r + 2) + 150 + Q (4 * r) + C_k * k)
    (hent_len : entries.length = ss.length)
    (hent_form : ∀ j : Fin ss.length, ∃ child,
      entries[j.val]? = some (ss[j].minKey, ShallowNode.strip ss[j].minKey (0 + j.val) child))
    (hent_pw : entries.Pairwise (fun a b ↦ a.1 < b.1))
    (hrt_lv : rt.leaves = entries)
    (hrt_val : rt.Valid)
    (hrt_ht : rt.height ≤ Nat.clog 2 entries.length)
    (hch_q : ∀ (j : Fin ss.length) (child : ShallowNode φ S Q C_k oracle),
      entries[j.val]? = some (ss[j].minKey, ShallowNode.strip ss[j].minKey (0 + j.val) child) →
      ∀ (globalLeaves : List (PointSet 2 φ ℝ ℕ))
        (bucketOfLeaf : Array ℕ) (buckets : Array oracle.Carrier),
        ValidLeafStore oracle r globalLeaves bucketOfLeaf buckets →
        ∀ (hlen_s : nextId + subLeaves.length ≤ globalLeaves.length),
        (∀ u : Fin subLeaves.length,
          globalLeaves[nextId + u.val]'(by have := u.isLt; omega) = subLeaves[u]) →
        ∀ (q : DominanceQuery 2 ℝ),
          (∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length,
            nextId + subLeaves.length ≤ id' → ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0) →
          (∀ j' : Fin ss.length, j.val < j'.val → q.corner 0 < ss[j'].minKey) →
          ∀ (acc : ColorAcc φ ℕ), acc.Valid →
            let res := child.queryNode bucketOfLeaf buckets q none acc
            let k := outputComplexity (flattenRuns ss[j].runs) q.contains
            res.val.Valid ∧
            (∀ c : Fin φ,
              res.val.totals c = acc.totals c + colorWeight (flattenRuns ss[j].runs) q.contains c) ∧
            res.steps ≤
              d * (Nat.clog 2 (2 * s) +
                3 * Nat.clog 2 ((flattenRuns ss[j].runs).length / r + 2) + 158 + Q (4 * r) +
                (C_k + 1) * k) +
              (Nat.clog 2 (2 * (flattenRuns ss[j].runs).length + 1) + Q (4 * r) +
                (C_k + 2) * k + 5)) :
    let N := (flattenRuns runs).length
    let nd := ShallowNode.level ss.length prefDS (ShallowNode.ofRouter rt)
    ∀ (globalLeaves : List (PointSet 2 φ ℝ ℕ))
      (bucketOfLeaf : Array ℕ) (buckets : Array oracle.Carrier),
      ValidLeafStore oracle r globalLeaves bucketOfLeaf buckets →
      ∀ (hlen_g : nextId + subLeaves.length ≤ globalLeaves.length),
      (∀ i : Fin subLeaves.length,
        globalLeaves[nextId + i.val]'(by have := i.isLt; omega) = subLeaves[i]) →
      ∀ (q : DominanceQuery 2 ℝ),
        (∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length,
          nextId + subLeaves.length ≤ id' → ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0) →
        ∀ (acc : ColorAcc φ ℕ), acc.Valid →
          let res := nd.queryNode bucketOfLeaf buckets q none acc
          let k := outputComplexity (flattenRuns runs) q.contains
          res.val.Valid ∧
          (∀ c : Fin φ,
            res.val.totals c = acc.totals c + colorWeight (flattenRuns runs) q.contains c) ∧
          res.steps ≤
            (d + 1) * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N / r + 2) + 158 + Q (4 * r) +
              (C_k + 1) * k) +
            (Nat.clog 2 (2 * N + 1) + Q (4 * r) + (C_k + 2) * k + 5) := by
  intro N nd globalLeaves bucketOfLeaf buckets hstore hlen_g hmatch q hright acc hacc
  set t := ss.length
  let Ps : Fin t → PointSet 1 φ ℝ ℕ := fun u ↦ (flattenRuns ss[u].runs).map ColoredPoint.dropHead
  have hzeroNat : ∀ a b : ℕ, a + b = 0 → a = 0 ∧ b = 0 := fun _ _ h ↦ Nat.add_eq_zero_iff.mp h
  have hflat_ss : flattenStrips ss = flattenRuns runs := by
        rw [flattenStrips_eq_flattenRuns, hss_flat]
  have hwalk_rt := shallow_queryNode_ofRouter bucketOfLeaf buckets q (some (t, prefDS)) rt acc
  by_cases hex : ∃ p ∈ rt.leaves, p.1 ≤ q.corner 0
  · obtain ⟨hlast, hmem, hle, _⟩ := RouterTree.route_spec (q.corner 0) rt hrt_val hex
    have hmem_e : (rt.route (q.corner 0)).val ∈ entries := hrt_lv ▸ hmem
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_e
    have hidx_t : idx < t := by omega
    obtain ⟨child, hch_entry?⟩ := hent_form ⟨idx, hidx_t⟩
    have hch_entry : entries[idx]'(by omega) =
        (ss[idx].minKey, ShallowNode.strip ss[idx].minKey idx child) := by
      rw [List.getElem?_eq_getElem hidx_lt, Option.some.injEq] at hch_entry?
      simpa only [zero_add, Fin.getElem_fin] using hch_entry?
    have hroute_eq : (rt.route (q.corner 0)).val =
        (ss[idx].minKey, ShallowNode.strip ss[idx].minKey idx child) :=
      hidx_eq.symm.trans hch_entry
    have hmin_le : ss[idx].minKey ≤ q.corner 0 := by
      rw [hroute_eq] at hle; exact hle
    have hright_strip : ∀ j' : Fin ss.length, idx < j'.val → q.corner 0 < ss[j'].minKey := by
      intro j' hj'
      by_contra hge; push Not at hge
      obtain ⟨c', hc'?⟩ := hent_form j'
      have hj'_e : j'.val < entries.length := by have := j'.isLt; omega
      have hc' : entries[j'.val]'hj'_e =
          (ss[j'].minKey, ShallowNode.strip ss[j'].minKey (0 + j'.val) c') := by
        rwa [List.getElem?_eq_getElem hj'_e, Option.some.injEq] at hc'?
      have hj'_mem : entries[j'.val]'hj'_e ∈
          entries.filter (fun p ↦ decide (p.1 ≤ q.corner 0)) := by
        refine List.mem_filter.mpr ⟨List.getElem_mem _, ?_⟩
        have : (entries[j'.val]'hj'_e).1 = ss[j'].minKey := congrArg Prod.fst hc'
        exact decide_eq_true (this.symm ▸ hge)
      rw [hrt_lv] at hlast
      have hle_last := pairwise_le_of_getLast _ _ (hent_pw.filter _) hlast _ hj'_mem
      have h1 : (entries[j'.val]'hj'_e).1 = ss[j'].minKey := congrArg Prod.fst hc'
      have h2 : (rt.route (q.corner 0)).val.1 = ss[idx].minKey := congrArg Prod.fst hroute_eq
      rw [h1, h2] at hle_last
      have hlt_ij := (List.pairwise_iff_getElem.mp hent_pw) idx j'.val hidx_lt hj'_e hj'
      have h1i : (entries[idx]'hidx_lt).1 = ss[idx].minKey := congrArg Prod.fst hch_entry
      rw [h1i, h1] at hlt_ij
      exact not_lt_of_ge hle_last hlt_ij
    have hsplit := flattenStrips_split_at (List.getElem?_eq_getElem hidx_t)
    rw [hflat_ss] at hsplit
    have hdrop_zero : ∀ c : Fin φ,
        colorWeight (flattenStrips (ss.drop (idx + 1))) q.contains c = 0 := fun c ↦ by
      apply colorWeight_eq_zero_of_forall_not
      intro p hp hqp
      simp only [flattenStrips_eq_flattenRuns, flattenStripsRuns_eq_flatten,
          flattenRuns_eq_flatten, List.mem_flatten,
        List.mem_map] at hp
      obtain ⟨its, ⟨run, hrun_all, rfl⟩, hpi⟩ := hp
      obtain ⟨rs, ⟨st', hst'_drop, rfl⟩, hrun_st'⟩ := hrun_all
      obtain ⟨k', hk'_lt, hk'_eq⟩ := List.mem_iff_getElem.mp hst'_drop
      have hj'_lt : idx + 1 + k' < ss.length := by
        simp only [List.length_drop] at hk'_lt; omega
      have hst'_eq : ss[idx + 1 + k'] = st' := by simpa [List.getElem_drop] using hk'_eq
      have hq_lt : q.corner 0 < st'.minKey :=
        hst'_eq ▸ hright_strip ⟨idx + 1 + k', hj'_lt⟩ (by dsimp only; omega)
      have hst'_ss : st' ∈ ss := hst'_eq ▸ List.getElem_mem hj'_lt
      have hrun_runs : run ∈ runs := by
        rw [← hss_flat]
        simp only [flattenStripsRuns_eq_flatten, List.mem_flatten, List.mem_map]
        exact ⟨st'.runs, ⟨st', hst'_ss, rfl⟩, hrun_st'⟩
      have hpx : p.coord 0 = run.key := (hruns run hrun_runs).2 p hpi
      have hmin : st'.minKey ≤ run.key := (hss_val st' hst'_ss).2.2.2.1 run hrun_st' |>.1
      have hrun_le : run.key ≤ q.corner 0 := hpx ▸ hqp 0
      linarith only [hq_lt, hmin, hrun_le]
    have htake_eq : ∀ (h0 : 0 < idx) (c : Fin φ),
        colorWeight (prefixPointSet Ps ⟨idx - 1, by omega⟩) (fun p ↦ p 0 ≤ q.corner 1) c =
          colorWeight (flattenStrips (ss.take idx)) q.contains c := by
      intro h0 c
      have hpref_list : prefixPointSet Ps ⟨idx - 1, by omega⟩ =
          (flattenStrips (ss.take idx)).map ColoredPoint.dropHead := by
        rw [prefixPointSet_eq_flatMap, flattenStrips_eq_flattenRuns, flattenStripsRuns_eq_flatten,
          flattenRuns_eq_flatten]
        rw [List.map_flatten, List.map_map, List.map_flatten, List.map_map]
        have hfilt := finRange_filter_le_sub_one t idx h0 hidx_t
        rw [hfilt, List.flatMap_map, List.flatMap_def]
        have hmaps : ((List.finRange idx).map fun x : Fin idx ↦ Ps ⟨x.val, by omega⟩) =
            (ss.take idx).map fun st ↦ (flattenRuns st.runs).map ColoredPoint.dropHead := by
          apply List.ext_getElem
          · simp only [List.length_map, List.length_finRange, List.length_take]; omega
          · intro k hk1 hk2
            simp [Ps, List.getElem_finRange, List.getElem_take]
        rw [hmaps]
        simp only [flattenRuns_eq_flatten, List.map_flatten, List.map_map, Function.comp_def]
        have hfl : ∀ l : List (Strip ℝ (ColoredPoint 2 φ ℝ ℕ)),
            (l.map fun st ↦
              (st.runs.map fun x ↦ x.items.map ColoredPoint.dropHead).flatten).flatten =
            (l.map fun x ↦
              x.runs.map fun x ↦ x.items.map ColoredPoint.dropHead).flatten.flatten := by
          intro l
          induction l with
          | nil => rfl
          | cons a tl iht => simp [iht]
        exact hfl (ss.take idx)
      rw [hpref_list]
      apply colorWeight_map_dropHead_2d
      intro p hp
      simp only [flattenStrips_eq_flattenRuns, flattenStripsRuns_eq_flatten,
          flattenRuns_eq_flatten, List.mem_flatten,
        List.mem_map] at hp
      obtain ⟨its, ⟨run, hrun_all, rfl⟩, hpi⟩ := hp
      obtain ⟨rs, ⟨st', hst'_take, rfl⟩, hrun_st'⟩ := hrun_all
      obtain ⟨k', hk'_lt, hk'_eq⟩ := List.mem_iff_getElem.mp hst'_take
      have hk'_idx : k' < idx := by simp only [List.length_take] at hk'_lt; omega
      have hst'_eq : ss[k']'(by omega) = st' := by simpa [List.getElem_take] using hk'_eq
      have hst'_ss : st' ∈ ss := hst'_eq ▸ List.getElem_mem (by omega)
      have hrun_runs : run ∈ runs := by
        rw [← hss_flat]
        simp only [flattenStripsRuns_eq_flatten, List.mem_flatten, List.mem_map]
        exact ⟨st'.runs, ⟨st', hst'_ss, rfl⟩, hrun_st'⟩
      have hpx : p.coord 0 = run.key := (hruns run hrun_runs).2 p hpi
      have hmax_le : run.key ≤ st'.maxKey := (hss_val st' hst'_ss).2.2.2.1 run hrun_st' |>.2
      have hlt_idx := (List.pairwise_iff_getElem.mp hss_pw) k' idx (by omega) hidx_t hk'_idx
      rw [hst'_eq] at hlt_idx
      exact le_trans (le_trans (hpx.symm ▸ hmax_le) (le_of_lt hlt_idx)) hmin_le
    have hrPref_spec :
        let rPref := queryLevelPrefix (some (t, prefDS)) (q.corner 1) idx acc
        rPref.val.Valid ∧
        (∀ c : Fin φ, rPref.val.totals c =
          acc.totals c + colorWeight (flattenStrips (ss.take idx)) q.contains c) ∧
        rPref.steps ≤
          3 * Nat.clog 2 (N / r + 2) + 151 + Q (4 * r) +
            (C_k + 1) * outputComplexity (flattenRuns runs) q.contains := by
      by_cases h0 : 0 < idx
      · have hlt_t : idx - 1 < t := by omega
        simp only [queryLevelPrefix, h0, hlt_t, ↓reduceIte, ↓reduceDIte]
        obtain ⟨hp_corr, hp_st⟩ := hpref_q (q.corner 1) ⟨idx - 1, hlt_t⟩
        obtain ⟨hv1, htot1, hadd_st⟩ := ColorAcc.addList_spec hzeroNat hacc
          (prefDS.query (q.corner 1) ⟨idx - 1, hlt_t⟩).val
        have hk_pref_le :
            outputComplexity (prefixPointSet Ps ⟨idx - 1, hlt_t⟩) (fun p ↦ p 0 ≤ q.corner 1) ≤
              outputComplexity (flattenRuns runs) q.contains := by
          apply outputComplexity_le_of_colorWeight_imp
          intro c hc
          rw [htake_eq h0 c] at hc
          rw [hsplit, colorWeight_append, colorWeight_append]
          intro hzero_all
          exact hc (hzeroNat _ _ (hzeroNat _ _ hzero_all).1).1
        refine ⟨hv1, fun c ↦ ?_, ?_⟩
        · rw [htot1 c, hp_corr.sum_filter_eq c, htake_eq h0 c]
        · rw [hadd_st, hp_corr.length_eq]
          have hmul := Nat.mul_le_mul_left C_k hk_pref_le
          have hmul2 : C_k * outputComplexity (flattenRuns runs) q.contains +
              outputComplexity (flattenRuns runs) q.contains =
              (C_k + 1) * outputComplexity (flattenRuns runs) q.contains := by ring
          linarith only [hp_st, hmul, hmul2, hk_pref_le]
      · have hidx0 : idx = 0 := by omega
        subst hidx0
        simp only [queryLevelPrefix, lt_irrefl, ↓reduceIte, List.take_zero,
          flattenStrips_nil,
          colorWeight_nil, add_zero]
        exact ⟨hacc, fun _ ↦ trivial, by omega⟩
    obtain ⟨hv1, htot1, hrPref_st⟩ := hrPref_spec
    have hchild_spec := hch_q ⟨idx, hidx_t⟩ child
      hch_entry? globalLeaves bucketOfLeaf buckets hstore hlen_g hmatch q
      hright hright_strip (queryLevelPrefix (some (t, prefDS)) (q.corner 1) idx acc).val hv1
    obtain ⟨hv2, htot2, hch_st⟩ := hchild_spec
    simp only [Fin.getElem_fin] at htot2 hch_st
    have hN_ch_le : (flattenRuns ss[idx].runs).length ≤ N := by
      have h1 : (flattenRuns ss[idx].runs).length ≤ (flattenStrips ss).length := by
        rw [flattenStrips_split_at (List.getElem?_eq_getElem hidx_t)]
        simp only [List.length_append]; omega
      rwa [hflat_ss] at h1
    have hk_ch_le : outputComplexity (flattenRuns ss[idx].runs) q.contains ≤
        outputComplexity (flattenRuns runs) q.contains := by
      apply outputComplexity_le_of_colorWeight_imp
      intro c hc
      rw [hsplit, colorWeight_append, colorWeight_append]
      intro hzero_all
      exact hc (hzeroNat _ _ (hzeroNat _ _ hzero_all).1).2
    have hrt_ht_le : rt.height ≤ Nat.clog 2 (2 * s) :=
      le_trans hrt_ht (Nat.clog_mono_right 2 (by omega))
    have hclog_ch1 : Nat.clog 2 ((flattenRuns ss[idx].runs).length / r + 2) ≤
        Nat.clog 2 (N / r + 2) :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.div_le_div_right hN_ch_le) 2)
    have hclog_ch2 : Nat.clog 2 (2 * (flattenRuns ss[idx].runs).length + 1) ≤
        Nat.clog 2 (2 * N + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hval_eq :
        (nd.queryNode bucketOfLeaf buckets q none acc).val =
          (child.queryNode bucketOfLeaf buckets q none
            (queryLevelPrefix (some (t, prefDS)) (q.corner 1) idx acc).val).val := by
      change ((ShallowNode.ofRouter rt).queryNode bucketOfLeaf buckets q (some (t, prefDS))
        acc).val = _
      rw [hwalk_rt.1, hroute_eq]
      simp only [ShallowNode.queryNode, hmin_le, ↓reduceIte]
    have hst_eq :
        (nd.queryNode bucketOfLeaf buckets q none acc).steps ≤
          rt.height + (queryLevelPrefix (some (t, prefDS)) (q.corner 1) idx acc).steps +
          (child.queryNode bucketOfLeaf buckets q none
            (queryLevelPrefix (some (t, prefDS)) (q.corner 1) idx acc).val).steps + 2 := by
      have h1 := hwalk_rt.2
      simp only [hroute_eq, ShallowNode.queryNode, hmin_le, ↓reduceIte] at h1
      have h2 : (nd.queryNode bucketOfLeaf buckets q none acc).steps =
          ((ShallowNode.ofRouter rt).queryNode bucketOfLeaf buckets q (some (t, prefDS))
            acc).steps + 1 := rfl
      linarith only [h1, h2]
    refine ⟨hval_eq.symm ▸ hv2, fun c ↦ ?_, ?_⟩
    · rw [hval_eq, htot2 c, htot1 c, hsplit, colorWeight_append, colorWeight_append,
        hdrop_zero c, add_zero, add_assoc]
    · have hch_st' :
          (child.queryNode bucketOfLeaf buckets q none
            (queryLevelPrefix (some (t, prefDS)) (q.corner 1) idx acc).val).steps ≤
          d * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N / r + 2) + 158 +
            Q (4 * r) + (C_k + 1) * outputComplexity (flattenRuns runs) q.contains) +
          (Nat.clog 2 (2 * N + 1) + Q (4 * r) +
            (C_k + 2) * outputComplexity (flattenRuns runs) q.contains + 5) := by
        have h1 := Nat.mul_le_mul_left (C_k + 1) hk_ch_le
        have h2 := Nat.mul_le_mul_left (C_k + 2) hk_ch_le
        have h3 : d * (Nat.clog 2 (2 * s) +
            3 * Nat.clog 2 ((flattenRuns ss[idx].runs).length / r + 2) + 158 +
            Q (4 * r) + (C_k + 1) * outputComplexity (flattenRuns ss[idx].runs) q.contains) ≤
          d * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N / r + 2) + 158 +
            Q (4 * r) + (C_k + 1) * outputComplexity (flattenRuns runs) q.contains) :=
          Nat.mul_le_mul_left d (by linarith only [hclog_ch1, h1])
        linarith only [hch_st, h3, hclog_ch2, h2]
      have hstep_comb :
          (d + 1) * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N / r + 2) + 158 +
            Q (4 * r) + (C_k + 1) * outputComplexity (flattenRuns runs) q.contains) =
          d * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N / r + 2) + 158 +
            Q (4 * r) + (C_k + 1) * outputComplexity (flattenRuns runs) q.contains) +
          (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N / r + 2) + 158 +
            Q (4 * r) + (C_k + 1) * outputComplexity (flattenRuns runs) q.contains) := by ring
      linarith only [hst_eq, hrt_ht_le, hrPref_st, hch_st', hstep_comb]
  · push Not at hex
    obtain ⟨hhead, _, _⟩ := RouterTree.route_lt_all (q.corner 0) rt hrt_val hex
    rw [hrt_lv] at hhead
    have h0_eq : entries[0]'(by omega) = (rt.route (q.corner 0)).val := by
      have := List.head?_eq_getElem? (l := entries)
      rw [List.getElem?_eq_getElem (by omega)] at this
      rw [this] at hhead
      exact Option.some.inj hhead
    obtain ⟨child0, hch0?⟩ := hent_form ⟨0, ht_pos⟩
    have hch0 : entries[0]'(by omega) =
        (ss[0].minKey, ShallowNode.strip ss[0].minKey 0 child0) := by
      rwa [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hch0?
    have hroute0 : (rt.route (q.corner 0)).val =
        (ss[0].minKey, ShallowNode.strip ss[0].minKey 0 child0) := by
      simpa using h0_eq.symm.trans hch0
    have hq_lt0 : q.corner 0 < ss[0].minKey := by
      have hmem0 : (rt.route (q.corner 0)).val ∈ rt.leaves := by
        rw [hrt_lv, ← h0_eq]; exact List.getElem_mem _
      simpa [hroute0] using hex _ hmem0
    have hnot_le0 : ¬ ss[0].minKey ≤ q.corner 0 := not_le.mpr hq_lt0
    have hcw0 : ∀ c : Fin φ, colorWeight (flattenRuns runs) q.contains c = 0 := fun c ↦ by
      rw [← hflat_ss]
      apply colorWeight_eq_zero_of_forall_not
      intro p hp hqp
      simp only [flattenStrips_eq_flattenRuns, flattenStripsRuns_eq_flatten,
          flattenRuns_eq_flatten, List.mem_flatten,
        List.mem_map] at hp
      obtain ⟨its, ⟨run, hrun_all, rfl⟩, hpi⟩ := hp
      obtain ⟨rs, ⟨st', hst'_ss, rfl⟩, hrun_st'⟩ := hrun_all
      obtain ⟨k', hk'_lt, hk'_eq⟩ := List.mem_iff_getElem.mp hst'_ss
      have hq_lt_st' : q.corner 0 < st'.minKey := by
        obtain ⟨ck', hck'?⟩ := hent_form ⟨k', hk'_lt⟩
        have hk'_e : k' < entries.length := by omega
        have hck' : entries[k']'hk'_e =
            (ss[k'].minKey, ShallowNode.strip ss[k'].minKey (0 + k') ck') := by
          rw [List.getElem?_eq_getElem hk'_e, Option.some.injEq] at hck'?
          simpa only [Fin.getElem_fin] using hck'?
        have hmemk' : entries[k']'hk'_e ∈ rt.leaves := by
          rw [hrt_lv]; exact List.getElem_mem _
        have := hex _ hmemk'
        rw [congrArg Prod.fst hck', hk'_eq] at this
        exact this
      have hrun_runs : run ∈ runs := by
        rw [← hss_flat]
        simp only [flattenStripsRuns_eq_flatten, List.mem_flatten, List.mem_map]
        exact ⟨st'.runs, ⟨st', hst'_ss, rfl⟩, hrun_st'⟩
      have hpx : p.coord 0 = run.key := (hruns run hrun_runs).2 p hpi
      have hmin : st'.minKey ≤ run.key := (hss_val st' hst'_ss).2.2.2.1 run hrun_st' |>.1
      have hrun_le : run.key ≤ q.corner 0 := hpx ▸ hqp 0
      linarith only [hq_lt_st', hmin, hrun_le]
    have hrt_ht_le : rt.height ≤ Nat.clog 2 (2 * s) :=
      le_trans hrt_ht (Nat.clog_mono_right 2 (by omega))
    have hval_eq : (nd.queryNode bucketOfLeaf buckets q none acc).val = acc := by
      change ((ShallowNode.ofRouter rt).queryNode bucketOfLeaf buckets q (some (t, prefDS))
        acc).val = acc
      rw [hwalk_rt.1, hroute0]
      simp only [ShallowNode.queryNode, hnot_le0, ↓reduceIte]
    have hst_le : (nd.queryNode bucketOfLeaf buckets q none acc).steps ≤ rt.height + 2 := by
      have h1 := hwalk_rt.2
      simp only [hroute0, ShallowNode.queryNode, hnot_le0, ↓reduceIte] at h1
      have h2 : (nd.queryNode bucketOfLeaf buckets q none acc).steps =
          ((ShallowNode.ofRouter rt).queryNode bucketOfLeaf buckets q (some (t, prefDS))
            acc).steps + 1 := rfl
      linarith only [h1, h2]
    refine ⟨hval_eq.symm ▸ hacc, fun c ↦ by rw [hval_eq, hcw0 c, add_zero], ?_⟩
    have hbig : Nat.clog 2 (2 * s) + 2 ≤
        (d + 1) * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N / r + 2) + 158 +
          Q (4 * r) + (C_k + 1) * outputComplexity (flattenRuns runs) q.contains) := by
      have h1 : 1 ≤ d + 1 := Nat.succ_pos d
      have h2 := Nat.le_mul_of_pos_left
        (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N / r + 2) + 158 +
          Q (4 * r) + (C_k + 1) * outputComplexity (flattenRuns runs) q.contains) h1
      omega
    exact le_trans (le_trans hst_le (Nat.add_le_add_right hrt_ht_le 2))
      (le_trans hbig (Nat.le_add_right _ _))

/-- Inductive construction of a `ShallowNode` subtree on nonempty `x`-sorted runs `runs` of total
size `N` with threshold `r = 2 * s * φ` (`1 ≤ s`, `2 ≤ s`, `1 ≤ φ`). -/
public theorem exists_shallowNode_spec {φ : ℕ} (hφ : 1 ≤ φ) (s : ℕ) (hs : 2 ≤ s)
    {S Q : ℕ → ℕ} {C_k : ℕ} (hS_mono : Monotone S) (hQ_mono : Monotone Q)
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k) :
    let r := 2 * s * φ
    ∀ (depth : ℕ) (runs : List (KeyRun ℝ (ColoredPoint 2 φ ℝ ℕ))) (nextId : ℕ),
      runs ≠ [] →
      runs.Pairwise (fun a b ↦ a.key < b.key) →
      (∀ run ∈ runs, run.items ≠ [] ∧ ∀ p ∈ run.items, p.coord 0 = run.key) →
      (runs.length = 1 ∨ (flattenRuns runs).length ≤ s ^ depth * (4 * r)) →
      ∃ (nd : ShallowNode φ S Q C_k oracle) (leaves : List (PointSet 2 φ ℝ ℕ)),
        let N := (flattenRuns runs).length
        -- 1. Size bound:
        nd.size ≤
          depth * (2 * 10 ^ 14 + 1) * (N / r) * (S (4 * r) + 10) + (depth + 1) * 10 * N ∧
        -- 2. Leaf properties:
        (∀ L ∈ leaves, 1 ≤ L.length ∧ L.length ≤ 4 * r ∧
          ∀ p ∈ L, ∃ run ∈ runs, p ∈ run.items) ∧
        (leaves.map List.length).sum ≤ N ∧
        -- 3. Query correctness and step bound for any compatible global leaf store:
        ∀ (globalLeaves : List (PointSet 2 φ ℝ ℕ))
          (bucketOfLeaf : Array ℕ) (buckets : Array oracle.Carrier),
          ValidLeafStore oracle r globalLeaves bucketOfLeaf buckets →
          (hlen_g : nextId + leaves.length ≤ globalLeaves.length) →
          (∀ i : Fin leaves.length,
            globalLeaves[nextId + i.val]'(by have := i.isLt; omega) = leaves[i]) →
          ∀ (q : DominanceQuery 2 ℝ),
            (∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length, nextId + leaves.length ≤ id' →
              ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0) →
            ∀ (acc : ColorAcc φ ℕ), acc.Valid →
              let res := nd.queryNode bucketOfLeaf buckets q none acc
              let k := outputComplexity (flattenRuns runs) q.contains
              res.val.Valid ∧
              (∀ c : Fin φ, res.val.totals c =
                acc.totals c + colorWeight (flattenRuns runs) q.contains c) ∧
              res.steps ≤
                depth * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (N / r + 2) + 158 +
                  Q (4 * r) + (C_k + 1) * k) +
                (Nat.clog 2 (2 * N + 1) + Q (4 * r) + (C_k + 2) * k + 5) := by
  intro r depth
  have hr_pos : 1 ≤ r := by dsimp only [r]; nlinarith
  have hzeroNat : ∀ a b : ℕ, a + b = 0 → a = 0 ∧ b = 0 := fun _ _ h ↦ Nat.add_eq_zero_iff.mp h
  induction depth with
  | zero =>
    intro runs nextId hne hpw hruns hbound
    set N := (flattenRuns runs).length
    have hN_pos : 1 ≤ N := by
      rcases List.exists_cons_of_ne_nil hne with ⟨r0, rest, hEq⟩
      have hr0 := List.length_pos_of_ne_nil (hruns r0 (by rw [hEq]; exact List.mem_cons_self)).1
      simp only [N, hEq, flattenRuns_cons, List.length_append]
      omega
    cases runs with
    | nil => exact absurd rfl hne
    | cons r0 rest =>
      cases rest with
      | nil =>
        -- Single `x`-coordinate leaf: build `OneDimDominanceDS`.
        obtain ⟨h1d_sz, _, h1d_q⟩ := lemma_1d_dominance_fc (r0.items.map ColoredPoint.dropHead)
        set dsY := (OneDimDominanceDS.buildTimed (r0.items.map ColoredPoint.dropHead)).val
        have hN_eq : N = r0.items.length := by simp [N]
        refine ⟨.xLeaf r0.key dsY, [], ?_, by simp, by simp, ?_⟩
        · simp only [ShallowNode.size, List.length_map, zero_mul, zero_add, one_mul] at h1d_sz ⊢
          omega
        · intro globalLeaves bucketOfLeaf buckets _ _ _ q _ acc hacc
          simp only [ShallowNode.queryNode]
          by_cases hle : r0.key ≤ q.corner 0
          · simp only [hle, ↓reduceIte]
            obtain ⟨hcorr, hq_st⟩ := h1d_q ⟨fun _ ↦ q.corner 1⟩
            have hcw_eq : ∀ c : Fin φ,
                colorWeight (r0.items.map ColoredPoint.dropHead)
                  (DominanceQuery.mk (fun _ ↦ q.corner 1)).contains c =
                colorWeight (flattenRuns [r0]) q.contains c := fun c ↦ by
              have hflat : flattenRuns [r0] = r0.items := by simp
              rw [hflat]
              have hpred : colorWeight (r0.items.map ColoredPoint.dropHead)
                  (DominanceQuery.mk (fun _ ↦ q.corner 1)).contains c =
                colorWeight (r0.items.map ColoredPoint.dropHead) (fun y ↦ y 0 ≤ q.corner 1) c := by
                apply colorWeight_congr_pred
                intro p _; simp [DominanceQuery.contains_iff, Fin.forall_fin_one]
              rw [hpred]
              exact colorWeight_map_dropHead_2d r0.items q
                (fun p hp ↦ (hruns r0 List.mem_cons_self).2 p hp ▸ hle) c
            have hk_eq : outputComplexity (r0.items.map ColoredPoint.dropHead)
                (DominanceQuery.mk (fun _ ↦ q.corner 1)).contains =
                outputComplexity (flattenRuns [r0]) q.contains := by
              exact outputComplexity_congr_colorWeight hcw_eq
            obtain ⟨hv', htot', hadd_st⟩ := ColorAcc.addList_spec hzeroNat hacc
              (dsY.query ⟨fun _ ↦ q.corner 1⟩).val
            refine ⟨hv', fun c ↦ ?_, ?_⟩
            · rw [htot' c, hcorr.sum_filter_eq c, hcw_eq c]
            · rw [hadd_st, hcorr.length_eq, hk_eq]
              rw [List.length_map, hk_eq] at hq_st
              change (dsY.query ⟨fun _ ↦ q.corner 1⟩).steps +
                outputComplexity (flattenRuns [r0]) q.contains + 1 ≤ _
              have h2k : 2 * outputComplexity (flattenRuns [r0]) q.contains ≤
                  (C_k + 2) * outputComplexity (flattenRuns [r0]) q.contains :=
                Nat.mul_le_mul_right _ (by omega)
              rw [hN_eq]
              omega
          · simp only [hle, ↓reduceIte]
            have hcw0 : ∀ c : Fin φ, colorWeight (flattenRuns [r0]) q.contains c = 0 := fun c ↦ by
              apply colorWeight_eq_zero_of_forall_not
              intro p hp hq
              have hflat : flattenRuns [r0] = r0.items := by simp
              rw [hflat] at hp
              have hpx := (hruns r0 List.mem_cons_self).2 p hp
              exact hle (hpx ▸ hq 0)
            exact ⟨hacc, fun c ↦ by rw [hcw0 c, add_zero], by omega⟩
      | cons r1 rest2 =>
        -- Multi-run leaf with `depth = 0`, hence `N ≤ 4 * r`!
        have hN_le : N ≤ 4 * r := by
          rcases hbound with hlen1 | hpow
          · simp at hlen1
          · simpa using hpow
        refine ⟨.smallLeaf nextId, [flattenRuns (r0 :: r1 :: rest2)], ?_, ?_, ?_, ?_⟩
        · simp only [ShallowNode.size]; omega
        · intro L hL
          simp only [List.mem_singleton] at hL; subst hL
          refine ⟨hN_pos, hN_le, fun p hp ↦ ?_⟩
          simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map] at hp
          obtain ⟨its, ⟨run, hrun, rfl⟩, hpi⟩ := hp
          exact ⟨run, hrun, hpi⟩
        · simp [N]
        · intro globalLeaves bucketOfLeaf buckets hstore hlen_g hmatch q hright acc hacc
          have hid_lt : nextId < globalLeaves.length := by simp at hlen_g; omega
          have hget_eq : globalLeaves[nextId] = flattenRuns (r0 :: r1 :: rest2) := by
            have := hmatch ⟨0, by simp⟩
            simpa using this
          have hright' : ∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length, nextId < id' →
              ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0 := fun id' hId' hlt ↦
            hright id' hId' (by simp; omega)
          obtain ⟨bIdx, ds3, hb_eq, hds_eq, hcorr, hq_st⟩ := hstore nextId hid_lt q hright'
          rw [hget_eq] at hcorr hq_st
          simp only [ShallowNode.queryNode, queryBucketLeaf, hb_eq, hds_eq]
          obtain ⟨hv', htot', hadd_st⟩ := ColorAcc.addList_spec hzeroNat hacc
            (oracle.query ds3 (encodeLeafQuery nextId q)).val
          refine ⟨hv', fun c ↦ ?_, ?_⟩
          · rw [htot' c, hcorr.sum_filter_eq c]
          · rw [hadd_st, hcorr.length_eq]
            have hmul : C_k * outputComplexity (flattenRuns (r0 :: r1 :: rest2)) q.contains +
                outputComplexity (flattenRuns (r0 :: r1 :: rest2)) q.contains =
                (C_k + 1) * outputComplexity (flattenRuns (r0 :: r1 :: rest2)) q.contains := by ring
            have hmul2 : (C_k + 1) * outputComplexity (flattenRuns (r0 :: r1 :: rest2)) q.contains ≤
                (C_k + 2) * outputComplexity (flattenRuns (r0 :: r1 :: rest2)) q.contains :=
              Nat.mul_le_mul_right _ (by omega)
            omega
  | succ d ih =>
    intro runs nextId hne hpw hruns hbound
    set N := (flattenRuns runs).length
    have hN_pos : 1 ≤ N := by
      rcases List.exists_cons_of_ne_nil hne with ⟨r0, rest, hEq⟩
      have hr0 := List.length_pos_of_ne_nil (hruns r0 (by rw [hEq]; exact List.mem_cons_self)).1
      simp only [N, hEq, flattenRuns_cons, List.length_append]
      omega
    -- Handle single-run leaf or small (`N ≤ 4 * r`) leaf immediately via base case `d = 0` style!
    by_cases hsmall : runs.length = 1 ∨ N ≤ 4 * r
    · cases runs with
      | nil => exact absurd rfl hne
      | cons r0 rest =>
        cases rest with
        | nil =>
          obtain ⟨h1d_sz, _, h1d_q⟩ := lemma_1d_dominance_fc (r0.items.map ColoredPoint.dropHead)
          set dsY := (OneDimDominanceDS.buildTimed (r0.items.map ColoredPoint.dropHead)).val
          have hN_eq : N = r0.items.length := by simp [N]
          refine ⟨.xLeaf r0.key dsY, [], ?_, by simp, by simp, ?_⟩
          · simp only [ShallowNode.size, List.length_map] at h1d_sz ⊢
            have : 10 * N ≤ (d + 1 + 1) * 10 * N := by nlinarith
            have hds : dsY.size + 1 ≤ 10 * N := by omega
            omega
          · intro globalLeaves bucketOfLeaf buckets _ _ _ q _ acc hacc
            simp only [ShallowNode.queryNode]
            by_cases hle : r0.key ≤ q.corner 0
            · simp only [hle, ↓reduceIte]
              obtain ⟨hcorr, hq_st⟩ := h1d_q ⟨fun _ ↦ q.corner 1⟩
              have hcw_eq : ∀ c : Fin φ,
                  colorWeight (r0.items.map ColoredPoint.dropHead)
                    (DominanceQuery.mk (fun _ ↦ q.corner 1)).contains c =
                  colorWeight (flattenRuns [r0]) q.contains c := fun c ↦ by
                have hflat : flattenRuns [r0] = r0.items := by simp
                rw [hflat]
                have hpred : colorWeight (r0.items.map ColoredPoint.dropHead)
                    (DominanceQuery.mk (fun _ ↦ q.corner 1)).contains c =
                  colorWeight (r0.items.map ColoredPoint.dropHead)
                    (fun y ↦ y 0 ≤ q.corner 1) c := by
                  apply colorWeight_congr_pred
                  intro p _; simp [DominanceQuery.contains_iff, Fin.forall_fin_one]
                rw [hpred]
                exact colorWeight_map_dropHead_2d r0.items q
                  (fun p hp ↦ (hruns r0 List.mem_cons_self).2 p hp ▸ hle) c
              have hk_eq : outputComplexity (r0.items.map ColoredPoint.dropHead)
                  (DominanceQuery.mk (fun _ ↦ q.corner 1)).contains =
                  outputComplexity (flattenRuns [r0]) q.contains := by
                exact outputComplexity_congr_colorWeight hcw_eq
              obtain ⟨hv', htot', hadd_st⟩ := ColorAcc.addList_spec hzeroNat hacc
                (dsY.query ⟨fun _ ↦ q.corner 1⟩).val
              refine ⟨hv', fun c ↦ ?_, ?_⟩
              · rw [htot' c, hcorr.sum_filter_eq c, hcw_eq c]
              · rw [hadd_st, hcorr.length_eq, hk_eq]
                rw [List.length_map, hk_eq] at hq_st
                change (dsY.query ⟨fun _ ↦ q.corner 1⟩).steps +
                  outputComplexity (flattenRuns [r0]) q.contains + 1 ≤ _
                have h2k : 2 * outputComplexity (flattenRuns [r0]) q.contains ≤
                    (C_k + 2) * outputComplexity (flattenRuns [r0]) q.contains :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [hN_eq]
                omega
            · simp only [hle, ↓reduceIte]
              have hcw0 : ∀ c : Fin φ, colorWeight (flattenRuns [r0]) q.contains c = 0 := fun c ↦ by
                apply colorWeight_eq_zero_of_forall_not
                intro p hp hq
                have hflat : flattenRuns [r0] = r0.items := by simp
                rw [hflat] at hp
                have hpx := (hruns r0 List.mem_cons_self).2 p hp
                exact hle (hpx ▸ hq 0)
              exact ⟨hacc, fun c ↦ by rw [hcw0 c, add_zero], by omega⟩
        | cons r1 rest2 =>
          have hN_le : N ≤ 4 * r := by
            rcases hsmall with h1 | h2
            · simp at h1
            · exact h2
          refine ⟨.smallLeaf nextId, [flattenRuns (r0 :: r1 :: rest2)], ?_, ?_, ?_, ?_⟩
          · simp only [ShallowNode.size]
            have : 1 ≤ (d + 1 + 1) * 10 * N := by nlinarith
            omega
          · intro L hL
            simp only [List.mem_singleton] at hL; subst hL
            refine ⟨hN_pos, hN_le, fun p hp ↦ ?_⟩
            simp only [flattenRuns_eq_flatten, List.mem_flatten, List.mem_map] at hp
            obtain ⟨its, ⟨run, hrun, rfl⟩, hpi⟩ := hp
            exact ⟨run, hrun, hpi⟩
          · simp [N]
          · intro globalLeaves bucketOfLeaf buckets hstore hlen_g hmatch q hright acc hacc
            have hid_lt : nextId < globalLeaves.length := by simp at hlen_g; omega
            have hget_eq : globalLeaves[nextId] = flattenRuns (r0 :: r1 :: rest2) := by
              have := hmatch ⟨0, by simp⟩
              simpa using this
            have hright' : ∀ id' : ℕ, ∀ hId' : id' < globalLeaves.length, nextId < id' →
                ∀ p ∈ globalLeaves[id'], q.corner 0 < p.coord 0 := fun id' hId' hlt ↦
              hright id' hId' (by simp; omega)
            obtain ⟨bIdx, ds3, hb_eq, hds_eq, hcorr, hq_st⟩ := hstore nextId hid_lt q hright'
            rw [hget_eq] at hcorr hq_st
            simp only [ShallowNode.queryNode, queryBucketLeaf, hb_eq, hds_eq]
            obtain ⟨hv', htot', hadd_st⟩ := ColorAcc.addList_spec hzeroNat hacc
              (oracle.query ds3 (encodeLeafQuery nextId q)).val
            refine ⟨hv', fun c ↦ ?_, ?_⟩
            · rw [htot' c, hcorr.sum_filter_eq c]
            · rw [hadd_st, hcorr.length_eq]
              set k := outputComplexity (flattenRuns (r0 :: r1 :: rest2)) q.contains
              have hmul : C_k * k + k = (C_k + 1) * k := by ring
              have hmul2 : (C_k + 1) * k ≤ (C_k + 2) * k := Nat.mul_le_mul_right _ (by omega)
              omega
    · -- Large multi-run internal node: `2 ≤ runs.length` and `4 * r < N`!
      push Not at hsmall
      obtain ⟨hruns_ne1, h4r_lt⟩ := hsmall
      have hN_pow : N ≤ s ^ (d + 1) * (4 * r) := hbound.resolve_left hruns_ne1
      let cap := (N + s - 1) / s
      have hcap_le : cap ≤ s ^ d * (4 * r) := by
        have h1 : N + s - 1 ≤ s * (s ^ d * (4 * r)) + (s - 1) := by
          have : s ^ (d + 1) * (4 * r) = s * (s ^ d * (4 * r)) := by rw [pow_succ']; ring
          omega
        have h2 := Nat.div_le_div_right (c := s) h1
        have h3 : (s * (s ^ d * (4 * r)) + (s - 1)) / s = s ^ d * (4 * r) := by
          rw [Nat.mul_add_div (by omega : 0 < s),
            Nat.div_eq_of_lt (by omega : s - 1 < s), add_zero]
        omega
      obtain ⟨hss_flat, hss_val, hss_pw, hss_tot, hss_len2s, hss_lenr, _⟩ :=
        partitionRuns_spec s hs runs hpw (fun u hu ↦ (hruns u hu).1)
      set ss := (partitionRuns cap runs).val
      have hss_ne : ss ≠ [] := fun hnil ↦ hne (by rw [← hss_flat, hnil]; rfl)
      let t := ss.length
      have ht_pos : 1 ≤ t := List.length_pos_of_ne_nil hss_ne
      have ht_le_2s : t ≤ 2 * s - 1 := hss_len2s
      have htr_le : t * φ ≤ r := by dsimp only [r]; exact Nat.mul_le_mul_right φ (by omega)
      let Ps : Fin t → PointSet 1 φ ℝ ℕ := fun j ↦
        (flattenRuns ss[j].runs).map ColoredPoint.dropHead
      have hPs_tot : totalPrefixSize Ps = N := by
        rw [totalPrefixSize_eq_sum]
        have h1 : ((List.finRange t).map fun j ↦ (Ps j).length) =
            ss.map fun st ↦ (flattenRuns st.runs).length := by
          apply List.ext_getElem (by simp [t])
          intro i hi _; simp [Ps, List.getElem_finRange]
        rw [h1, sum_strip_flatten_length]; dsimp only [N]; rw [flattenStrips_eq_flattenRuns,
          hss_flat]
      obtain ⟨prefDS, _, hpref_sz, _, hpref_q⟩ :=
        lemma_prefix_queries_with_threshold ht_pos hφ hS_mono hQ_mono oracle Ps r htr_le
      rw [hPs_tot] at hpref_sz hpref_q
      have hpref_sz_clean : prefDS.size ≤ (2 * 10 ^ 14 + 1) * (N / r) * (S (4 * r) + 10) := by
        have h1 := hpref_sz h4r_lt
        have hnr4 : 4 ≤ N / r := by
          simpa [Nat.mul_div_cancel _ hr_pos] using
            Nat.div_le_div_right (c := r) (show 4 * r ≤ N by omega)
        have h7 : 7 ≤ (N / r) * (S (4 * r) + 10) := by nlinarith
        have hEq : (2 * 10 ^ 14 + 1) * (N / r) * (S (4 * r) + 10) =
            2 * 10 ^ 14 * (N / r) * (S (4 * r) + 10) + (N / r) * (S (4 * r) + 10) := by ring
        omega
      obtain ⟨entries, subLeaves, hent_len, hent_form, hent_sz, hlf_sub, hlf_sum, hch_q⟩ :=
        shallow_build_children s oracle r d cap runs ss hruns hss_flat hss_val hcap_le ih
          ss 0 nextId (fun _ h ↦ h) hss_pw
      have hent_ne : entries ≠ [] := fun hnil ↦
        hss_ne (List.eq_nil_of_length_eq_zero (hnil ▸ hent_len).symm)
      have hent_pw : entries.Pairwise (fun a b ↦ a.1 < b.1) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hi_s : i < ss.length := by omega
        have hj_s : j < ss.length := by omega
        obtain ⟨ci, hci⟩ := hent_form ⟨i, hi_s⟩
        obtain ⟨cj, hcj⟩ := hent_form ⟨j, hj_s⟩
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hci
        rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hcj
        rw [congrArg Prod.fst hci, congrArg Prod.fst hcj]
        have hss_ij := (List.pairwise_iff_getElem.mp hss_pw) i j hi_s hj_s hij
        obtain ⟨u, hu, humin⟩ := (hss_val ss[i] (List.getElem_mem hi_s)).2.2.2.2.1
        exact lt_of_le_of_lt (humin ▸ (hss_val ss[i] (List.getElem_mem hi_s)).2.2.2.1 u hu |>.2)
          hss_ij
      obtain ⟨hrt_lv, _, hrt_val, hrt_ht, hrt_nd, _⟩ :=
        RouterTree.ofNonempty_spec entries hent_ne hent_pw
      set rt := (RouterTree.ofNonempty entries hent_ne).val.1
      let nd : ShallowNode φ S Q C_k oracle := .level t prefDS (ShallowNode.ofRouter rt)
      have hflat_ss : flattenStrips ss = flattenRuns runs := by
        rw [flattenStrips_eq_flattenRuns]; exact congrArg flattenRuns hss_flat
      refine ⟨nd, subLeaves, ?_, ?_, ?_, ?_⟩
      · obtain ⟨hof_sz, hle_nd⟩ := shallow_ofRouter_size rt
        have hnd_sz : nd.size = prefDS.size +
            (entries.map fun e ↦ e.2.size).sum + (rt.numNodes - entries.length) + 1 := by
          simp only [nd, ShallowNode.size, hof_sz, hrt_lv]
          have h1 : entries.length ≤ rt.numNodes := hrt_lv ▸ hle_nd
          omega
        rw [hflat_ss] at hent_sz
        have hoverhead : (rt.numNodes - entries.length) + ss.length + 1 ≤ 10 * N := by
          have ht2s : t ≤ 2 * s := by omega
          have h8s : 8 * s ≤ N := by dsimp only [r] at h4r_lt; nlinarith
          have hnd_eq : rt.numNodes - entries.length ≤ ss.length := by omega
          omega
        have hcut_sum : (2 * 10 ^ 14 + 1) * (N / r) * (S (4 * r) + 10) +
            d * (2 * 10 ^ 14 + 1) * (N / r) * (S (4 * r) + 10) =
            (d + 1) * (2 * 10 ^ 14 + 1) * (N / r) * (S (4 * r) + 10) := by ring
        have hlin_sum : (d + 1) * 10 * N + 10 * N = (d + 1 + 1) * 10 * N := by ring
        change nd.size ≤ _
        linarith only [hnd_sz, hpref_sz_clean, hent_sz, hoverhead, hcut_sum, hlin_sum]
      · intro L hL
        obtain ⟨h1, h2, h3⟩ := hlf_sub L hL
        refine ⟨h1, h2, fun p hp ↦ ?_⟩
        obtain ⟨st, hst_ss, run, hrun, hpi⟩ := h3 p hp
        refine ⟨run, ?_, hpi⟩
        rw [← hss_flat]; simp only [flattenStripsRuns_eq_flatten, List.mem_flatten, List.mem_map]
        exact ⟨st.runs, ⟨st, hst_ss, rfl⟩, hrun⟩
      · rw [hflat_ss] at hlf_sum; exact hlf_sum
      · exact shallow_level_query s oracle r d nextId runs ss prefDS entries subLeaves rt
          hruns hss_flat hss_val hss_pw hss_len2s ht_pos hpref_q hent_len hent_form
          hent_pw hrt_lv hrt_val hrt_ht hch_q

end Papers.arxiv_2603_11898
