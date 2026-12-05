module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


/-!
# $\mathbb{F}_{241}$ Jacobian Certificates for Even $\mathsf{K} \in \{6, 8, 10, 12, 14\}$

Provides balanced binary-tree containers, base-$2^{24}$ matrix-packing helpers, exact certificate
verification routines, and verified $\mathbb{F}_{241}$ Schur-complement invertibility certificates
for even dimensions $\mathsf{K} \in \{6, 8, 10, 12, 14\}$.
-/

public section

namespace Papers.arxiv_2601_11844

/-! ### 1. Balanced Binary Trees, Canonical Pair Builder, and Packing Helpers -/

/-- Balanced binary tree indexed by subtree size for $O(\log N)$ kernel reduction depth. -/
inductive BTree (α : Type) : Type where
  | leaf (val : α) | node (leftSize : Nat) (left right : BTree α)

/-- Number of leaves stored in a `BTree`. -/
@[expose] def BTree.size {α : Type} : BTree α → Nat
  | .leaf _ => 1 | .node _ l r => l.size + r.size
/-- Well-formedness predicate asserting every `leftSize` tag equals `left.size`. -/
@[expose] def BTree.wf {α : Type} : BTree α → Bool
  | .leaf _ => true | .node ls l r => (ls == l.size) && l.wf && r.wf
/-- Flatten a `BTree` left-to-right into a list. -/
@[expose] def BTree.toList {α : Type} : BTree α → List α
  | .leaf v => [v] | .node _ l r => l.toList ++ r.toList
/-- $O(\log N)$ indexed lookup in a `BTree` with default fallback `d`. -/
@[expose] def BTree.get {α : Type} (d : α) : BTree α → Nat → α
  | .leaf v, _ => v | .node ls l r, i => if i < ls then l.get d i else r.get d (i - ls)
/-- Map a function across all leaves of a `BTree`, preserving structure and `leftSize`. -/
@[expose] def BTree.map {α β : Type} (f : α → β) : BTree α → BTree β
  | .leaf v => .leaf (f v) | .node ls l r => .node ls (l.map f) (r.map f)
/-- Universal boolean predicate check over all leaves of a `BTree`. -/
@[expose] def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | .leaf v => p v | .node _ l r => l.all p && r.all p
/-- Check strict sortedness of a `BTree` under `lt`, returning `(min, max)` on success. -/
@[expose] def BTree.boundsSorted {α : Type} (lt : α → α → Bool) : BTree α → Option (α × α)
  | .leaf v => some (v, v)
  | .node _ l r => match l.boundsSorted lt, r.boundsSorted lt with
    | some (lo1, hi1), some (lo2, hi2) => if lt hi1 lo2 then some (lo1, hi2) else none
    | _, _ => none
/-- Pair adjacent sized subtrees during bottom-up `BTree.ofList` construction. -/
@[expose] def BTree.mergePairs {α : Type} : List (Nat × BTree α) → List (Nat × BTree α)
  | (s1, t1) :: (s2, t2) :: rest => (s1 + s2, .node s1 t1 t2) :: BTree.mergePairs rest
  | xs => xs
/-- Repeatedly pair sized subtrees up to a bounded pass count. -/
@[expose] def BTree.mergeLoop {α : Type} (d : α) : Nat → List (Nat × BTree α) → BTree α
  | _, [(_, t)] => t | 0, (_, t) :: _ => t
  | k + 1, ts => BTree.mergeLoop d k (BTree.mergePairs ts) | _, [] => .leaf d
/-- Build a balanced `BTree` from a list using structural recursion. -/
@[expose] def BTree.ofList {α : Type} (d : α) (xs : List α) : BTree α :=
  BTree.mergeLoop d xs.length (xs.map fun x => (1, .leaf x))
/-- Flatten a two-level `BTree (BTree α)` into a single `BTree α`. -/
@[expose] def BTree.flatten {α : Type} : BTree (BTree α) → BTree α
  | .leaf t => t | .node _ l r => let l' := l.flatten; .node l'.size l' r.flatten
/-- Split a list into chunks of at most `16` items using bounded depth `n`. -/
@[expose] def splitBy16 {α : Type} : Nat → List α → List (List α)
  | _, [] => [] | 0, xs => [xs] | n + 1, xs => xs.take 16 :: splitBy16 n (xs.drop 16)
/-- Build a balanced `BTree` from a possibly long list via 16-item blocks. -/
@[expose] def BTree.ofBlocks {α : Type} (d : α) (xs : List α) : BTree α :=
  (BTree.ofList (.leaf d) ((splitBy16 16 xs).map (BTree.ofList d))).flatten

/-- Unpack `k ≤ 2^d` low bytes of `w` into base-$2^{24}$ via binary divide-and-conquer. -/
@[expose] def unpackBytes24 (d k w : Nat) : Nat :=
  match d with
  | 0 => if k == 0 then 0 else w % 256
  | d' + 1 => if k ≤ 1 then (if k == 0 then 0 else w % 256) else
      let lo := k / 2
      unpackBytes24 d' lo (w % (1 <<< (8 * lo))) +
        (unpackBytes24 d' (k - lo) (w >>> (8 * lo))) <<< (24 * lo)
/-- Pair adjacent `(byteLen, packedVal)` chunks during tree-shaped concatenation. -/
@[expose] def mergeChunkPairs : List (Nat × Nat) → List (Nat × Nat)
  | (l1, v1) :: (l2, v2) :: rest => (l1 + l2, v1 + (v2 <<< (24 * l1))) :: mergeChunkPairs rest
  | xs => xs
/-- Repeatedly merge `(byteLen, packedVal)` chunk pairs up to `d` passes. -/
@[expose] def mergeChunksLoop : Nat → List (Nat × Nat) → Nat
  | _, [(_, v)] => v | 0, (_, v) :: _ => v
  | d + 1, ps => mergeChunksLoop d (mergeChunkPairs ps) | _, [] => 0
/-- Unpack a sequence of byte-packed chunks with given byte lengths into base-$2^{24}$. -/
@[expose] def unpackColChunks (ls ws : List Nat) : Nat :=
  mergeChunksLoop 6 ((ls.zip ws).map fun (len, w) => (len, unpackBytes24 6 len w))
/-- Split a packed multi-column integer `v` recursively into a balanced column `BTree`. -/
@[expose] def splitGroupLeafBal (N d cnt v : Nat) : BTree Nat :=
  match d with
  | 0 => .leaf v
  | d' + 1 => if cnt ≤ 1 then .leaf v else
      let ls := cnt / 2; let sh := 24 * N * ls
      .node ls (splitGroupLeafBal N d' ls (v % (1 <<< sh)))
        (splitGroupLeafBal N d' (cnt - ls) (v >>> sh))
/-- Split each leaf holding `groupSz` packed columns into `groupSz` column leaves. -/
@[expose] def splitGroupTree (groupSz N : Nat) : BTree Nat → BTree Nat
  | .leaf v => splitGroupLeafBal N groupSz groupSz v
  | .node ls l r => .node (groupSz * ls) (splitGroupTree groupSz N l) (splitGroupTree groupSz N r)

/-- Lexicographic strict order on `List Nat`. -/
@[expose] def ltListNat : List Nat → List Nat → Bool
  | [], [] => false | [], _ :: _ => true | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then ltListNat as bs else a < b
/-- Lexicographic strict order on `(Nat × List Nat)` pairs. -/
@[expose] def ltPair (p q : Nat × List Nat) : Bool :=
  if p.1 == q.1 then ltListNat p.2 q.2 else p.1 < q.1
/-- Check whether a list is strictly sorted under predicate `lt`. -/
@[expose] def listSorted {α : Type} (lt : α → α → Bool) : List α → Bool
  | [] => true | [_] => true | a :: b :: rest => lt a b && listSorted lt (b :: rest)
/-- Check whether `T` contains the `r - 1` cyclic predecessors of `idx` modulo `m`. -/
@[expose] def hasPreds (m r idx : Nat) (T : List Nat) : Bool :=
  (List.range (r - 1)).all fun d => T.contains ((idx + m - (d + 1)) % m)
/-- Boolean membership test for canonical precoding pairs `(k, T)`. -/
@[expose] def isCanonPair (K : Nat) (p : Nat × List Nat) : Bool :=
  let r := (K - 1) / 2; let m := 2 * r; let (k, T) := p
  T.length == r && listSorted (· < ·) T && T.all (· < m) && k < m && !(T.contains k) &&
    (hasPreds m r k T || (K % 2 == 1 && let idx := (k + m - 1) % m
      !(T.contains idx) && hasPreds m r idx T))
/-- Insert a natural number into a sorted deduplicated list. -/
@[expose] def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSortedNat x ys
/-- Insert a `(Nat × List Nat)` pair into a strictly sorted deduplicated list. -/
@[expose] def insertSortedPair (p : Nat × List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => [p]
  | q :: qs => if ltPair p q then p :: q :: qs else if p == q then q :: qs
      else q :: insertSortedPair p qs
/-- Build sorted canonical precoding pairs with first component `k`. -/
@[expose] def pairsForK (K k : Nat) : List (Nat × List Nat) :=
  let r := (K - 1) / 2; let m := 2 * r
  let P_k := (List.range (r - 1)).map fun d => (k + m - (d + 1)) % m
  let raw0 := ((List.range m).filter fun t => t != k && !(P_k.contains t)).map fun t =>
    (k, P_k.foldl (fun acc x => insertSortedNat x acc) [t])
  let raw1 := if K % 2 == 1 then
    let idx := (k + m - 1) % m
    let P_i := (List.range (r - 1)).map fun d => (idx + m - (d + 1)) % m
    ((List.range m).filter fun t => t != idx && t != k && !(P_i.contains t)).map fun t =>
      (k, P_i.foldl (fun acc x => insertSortedNat x acc) [t])
    else []
  (raw0 ++ raw1).foldl (fun acc p => insertSortedPair p acc) []
/-- Build the balanced `BTree` of sorted canonical precoding pairs for dimension `K`. -/
@[expose] def buildCanonPairsTree (K : Nat) : BTree (Nat × List Nat) :=
  let m := 2 * ((K - 1) / 2)
  (BTree.ofList (.leaf (0, [])) ((List.range m).map fun k =>
    BTree.ofList (0, []) (pairsForK K k))).flatten
/-- Unpack `k` low bytes of `w` into a list of bytes. -/
@[expose] def unpackBytesN (w : Nat) : Nat → List Nat
  | 0 => [] | k + 1 => (w % 256) :: unpackBytesN (w / 256) k
/-- Build the balanced 2D `HTree` from row-packed channel integers. -/
@[expose] def buildHTree (K : Nat) (hRows : List Nat) : BTree (BTree Nat) :=
  BTree.ofList (.leaf 0) (hRows.map fun w => BTree.ofList 0 (unpackBytesN w K))
/-- Lookup channel matrix entry $H_{a, c}$ from `HTree`. -/
@[expose] def getH (H : BTree (BTree Nat)) (a c : Nat) : Nat := (H.get (.leaf 0) a).get 0 c
/-- Closed-form pivot column index for edge `(u, v)` (`u < K`, `v < 2*r`, `u ≠ v`). -/
@[expose] def edgeIdxOf (K r N u v : Nat) : Option Nat :=
  let m := 2 * r
  if u < K && v < m && u != v then
    let idx := if u < m then u * (m - 1) + (if v < u then v else v - 1)
      else m * (m - 1) + (u - m) * m + v
    if idx < N then some idx else none
  else none

/-! ### 2. $\mathbb{F}_{241}$ Gauss-Jordan Oracle and GMP Verification Routines -/

/-- Compute $a^{239} \bmod 241$, the inverse of $a \not\equiv 0 \pmod{241}$. -/
@[expose] def modInv241 (a : Nat) : Nat :=
  let p1 := a % 241; let p2 := (p1 * p1) % 241; let p4 := (p2 * p2) % 241
  let p8 := (p4 * p4) % 241; let p16 := (p8 * p8) % 241; let p32 := (p16 * p16) % 241
  let p64 := (p32 * p32) % 241; let p128 := (p64 * p64) % 241
  let x15 := (((p1 * p2) % 241 * p4) % 241 * p8) % 241
  ((x15 * ((p32 * p64) % 241 * p128) % 241)) % 241
/-- Subtract `f * pivRow` from `row` modulo `241`. -/
@[expose] def elimRowTail (f : Nat) (pivRow row : List Nat) : List Nat :=
  match pivRow, row with
  | p :: ps, r :: rs => ((r + 241 - (f * p) % 241) % 241) :: elimRowTail f ps rs | _, _ => []
/-- Find the first row with nonzero head modulo `241` and split off the pivot row. -/
@[expose] def findPivHead : List (List Nat) → Option (Nat × List Nat × List (List Nat))
  | (h :: t) :: rs =>
    let hm := h % 241
    if hm != 0 then some (hm, t, rs)
    else match findPivHead rs with
      | none => none | some (pv, pt, rest) => some (pv, pt, (h :: t) :: rest)
  | _ => none
/-- Run `rem` Gauss-Jordan elimination steps on augmented rows `top` and `bot`. -/
@[expose] def invMatAux (rem : Nat) (top bot : List (List Nat)) : Option (List (List Nat)) :=
  match rem with
  | 0 => some top.reverse
  | rem' + 1 =>
    match findPivHead bot with
    | none => none
    | some (pv, pt, restBot) =>
      let invV := modInv241 pv; let pt' := pt.map fun v => (v * invV) % 241
      let step (r : List Nat) := match r with
        | [] => [] | f :: rt => let fm := f % 241; if fm == 0 then rt else elimRowTail fm pt' rt
      invMatAux rem' (pt' :: top.map step) (restBot.map step)
/-- Compute candidate matrix inverse over $\mathbb{F}_{241}$ via Gauss-Jordan elimination. -/
@[expose] def invMatList (M : List (List Nat)) : Option (List (List Nat)) :=
  let n := M.length
  let aug := (List.range n).zip M |>.map fun (i, r) =>
    r ++ (List.range n).map fun j => if i == j then 1 else 0
  invMatAux n [] aug

/-- Check that `B` is an `r × r` matrix with all entries `< 241`. -/
@[expose] def isValidB (r : Nat) (B : List (List Nat)) : Bool :=
  B.length == r && B.all fun row => row.length == r && row.all (· < 241)
/-- Pack row `m` of `B` into a single column-interleaved base-$2^{24}$ `Nat`. -/
@[expose] def packBListRow (r m j : Nat) : List Nat → Nat
  | [] => 0 | b :: bs => (b <<< (24 * (2 * r * j + (r - 1 - m)))) + packBListRow r m (j + 1) bs
/-- Pack an `r × r` matrix `B` for single-multiplication verification of `M * B = 1`. -/
@[expose] def packBList (r m : Nat) : List (List Nat) → Nat
  | [] => 0 | row :: rest => packBListRow r m 0 row + packBList r (m + 1) rest
/-- Pack row `a` of minor matrix `M` over column nodes `T` in base $2^{24}$. -/
@[expose] def packMRow (H : BTree (BTree Nat)) (a : Nat) : List Nat → Nat
  | [] => 0 | c :: cs => getH H a c + (packMRow H a cs) <<< 24
/-- Verify one row of `M * B = I` over $\mathbb{F}_{241}$ from the shifted GMP product. -/
@[expose] def checkProdRowFast (r i j remJ shiftedProd : Nat) : Bool :=
  match remJ with
  | 0 => true
  | remJ' + 1 =>
    (((shiftedProd % 16777216) % 241) == (if i == j then 1 else 0)) &&
      checkProdRowFast r i (j + 1) remJ' (shiftedProd >>> (24 * 2 * r))
/-- Verify all rows of `M * B = I` over $\mathbb{F}_{241}$ via `r` GMP multiplications. -/
@[expose] def checkMRowsFast (H : BTree (BTree Nat)) (T : List Nat) (r Bp i : Nat) :
    List Nat → Bool
  | [] => true
  | a :: rest =>
    checkProdRowFast r i 0 r ((packMRow H a T * Bp) >>> (24 * (r - 1))) &&
      checkMRowsFast H T r Bp (i + 1) rest
/-- Compute candidate minor inverse `B` and certify `isValidB` and `M * B = I` mod `241`. -/
@[expose] def computeAndCheckB (H : BTree (BTree Nat)) (rn T : List Nat) (r : Nat) :
    Option (List (List Nat)) :=
  let M := rn.map fun a => T.map fun c => getH H a c
  match invMatList M with
  | none => none
  | some B => if isValidB r B then
      if checkMRowsFast H T r (packBList r 0 B) 0 rn then some B else none else none
/-- Accumulate sparse Schur-complement row entries for a single column node `v ∈ T`. -/
@[expose] def listZipAdd (K r N v p' p_piv : Nat) (b1Row b0Row rnS : List Nat) : Nat :=
  match rnS, b1Row, b0Row with
  | u :: us, b1 :: b1s, b0 :: b0s =>
    let t := match edgeIdxOf K r N u v with
      | some e => ((b1 + 241 - b0) % 241) <<< (24 * e) | none => 0
    t + listZipAdd K r N v p' p_piv b1s b0s us
  | [], [b1], [b0] =>
    let t1 := match edgeIdxOf K r N p' v with | some e => b1 <<< (24 * e) | none => 0
    let t0 := match edgeIdxOf K r N p_piv v with
      | some e => ((241 - b0) % 241) <<< (24 * e) | none => 0
    t1 + t0
  | _, _, _ => 0
/-- Build base-$2^{24}$ packed Schur-complement row for `(S, p')` against pivot `p_piv`. -/
@[expose] def buildRowCols (K r N : Nat) (S : List Nat) (p_piv p' : Nat)
    (T : List Nat) (B1 B0 : List (List Nat)) : Nat :=
  match T, B1, B0 with
  | v :: vs, b1c :: b1cs, b0c :: b0cs =>
    listZipAdd K r N v p' p_piv b1c b0c S + buildRowCols K r N S p_piv p' vs b1cs b0cs
  | _, _, _ => 0
/-- Check packed row `r` against all packed inverse columns in `colTree`. -/
@[expose] def checkOneCol (r shift i0 : Nat) (tc : BTree Nat) (j : Nat) : Bool :=
  match tc with
  | .leaf c => (((r * c) >>> shift) % 16777216) % 241 == (if i0 == j then 1 else 0)
  | .node ls l r_ => checkOneCol r shift i0 l j && checkOneCol r shift i0 r_ (j + ls)

/-- Bundled $\mathbb{F}_{241}$ Jacobian certificate data for a single dimension `K`. -/
structure CertData : Type where
  /-- Number of workers/nodes `K`. -/ K : Nat
  /-- Half computation load `r = (K - 1) / 2`. -/ r : Nat
  /-- Schur-complement square dimension `N`. -/ N : Nat
  /-- Number of columns packed per leaf of `MChunks`. -/ groupSz : Nat
  /-- Byte lengths of chunks per leaf of `MChunks`. -/ chunkLens : List Nat
  /-- `K × K` channel realization modulo `241`. -/ HTree : BTree (BTree Nat)
  /-- Sorted canonical precoding pairs `(k, T)`. -/ PTree : BTree (Nat × List Nat)
  /-- Reversed byte-packed chunks of `M_inv`. -/ MChunks : BTree (List Nat)

/-- Compute byte chunk lengths of `48` bytes (plus remainder) for total `n` bytes. -/
@[expose] def chunkLens48 (n : Nat) : List Nat :=
  if n == 0 then [] else let q := n / 48; let rem := n % 48
  if rem == 0 then List.replicate q 48 else List.replicate q 48 ++ [rem]
/-- Construct a `CertData` record from compact row-packed `H` and leaf-packed `M_inv`. -/
@[expose] def mkCertData (K r N groupSz : Nat) (hRows : List Nat)
    (mLeaves : List (List Nat)) : CertData where
  K := K; r := r; N := N; groupSz := groupSz; chunkLens := chunkLens48 (groupSz * N)
  HTree := buildHTree K hRows; PTree := buildCanonPairsTree K; MChunks := BTree.ofBlocks [] mLeaves
/-- Unpack `MChunks` into a `BTree Nat` of `N` base-$2^{24}$ column integers. -/
@[expose] def buildColTree (c : CertData) : BTree Nat :=
  splitGroupTree c.groupSz c.N (c.MChunks.map (unpackColChunks c.chunkLens))
/-- Verify structural metadata and consistency of a `CertData` record for dimension `K`. -/
@[expose] def checkCertMeta (K : Nat) (c : CertData) : Bool :=
  let r := (K - 1) / 2; let colCnt := if K % 2 == 0 then r else K - 2
  let stride := if K % 2 == 0 then 2 else 1
  6 ≤ K && K ≤ 15 && c.K == K && c.r == r && c.N == 2 * r * colCnt * stride && 0 < c.N &&
  0 < c.groupSz && c.HTree.wf && c.HTree.size == K &&
  c.HTree.all (fun row => row.wf && row.size == K && row.all (· < 241)) &&
  c.PTree.wf && c.PTree.size == 2 * r * colCnt &&
  (c.PTree.boundsSorted ltPair).isSome && c.PTree.all (isCanonPair K) &&
  c.MChunks.wf && c.groupSz * c.MChunks.size == c.N &&
  c.chunkLens.sum == c.groupSz * c.N && c.chunkLens.all (· ≤ 48) && c.chunkLens.length ≤ 64 &&
  c.MChunks.all (fun ws => ws.length == c.chunkLens.length)
/-- Verify minor invertibility and Schur-complement rows for a subtree `pt` starting at `i0`. -/
@[expose] def verifyCertRows (c : CertData) (colTree : BTree Nat) (pt : BTree (Nat × List Nat))
    (i0 : Nat) : Bool :=
  match pt with
  | .leaf (k, T) =>
    let S := (List.range (2 * c.r)).filter fun i => i != k && !(T.contains i)
    match computeAndCheckB c.HTree (S ++ [c.K - 1]) T c.r with
    | none => false
    | some B_piv =>
      let okK := match computeAndCheckB c.HTree (S ++ [k]) T c.r with
        | none => false
        | some B_k => checkOneCol (buildRowCols c.K c.r c.N S (c.K - 1) k T B_k B_piv)
            (24 * (c.N - 1)) (if c.K % 2 == 0 then 2 * i0 else i0) colTree 0
      let ok2 := if c.K % 2 == 0 then
          match computeAndCheckB c.HTree (S ++ [c.K - 2]) T c.r with
          | none => false
          | some B_i => checkOneCol (buildRowCols c.K c.r c.N S (c.K - 1) (c.K - 2) T B_i B_piv)
              (24 * (c.N - 1)) (2 * i0 + 1) colTree 0
        else true
      okK && ok2
  | .node ls l r => verifyCertRows c colTree l i0 && verifyCertRows c colTree r (i0 + ls)
/-- Top-level slice verifier unpacking `colTree` once per slice theorem. -/
@[expose] def verifyCertSlice (c : CertData) (pt : BTree (Nat × List Nat)) (i0 : Nat) : Bool :=
  verifyCertRows c (buildColTree c) pt i0
/-- Left subtree of a `BTree`. -/
@[expose] def bLeft {α : Type} (d : α) : BTree α → BTree α
  | .node _ l _ => l | .leaf _ => .leaf d
/-- Right subtree and starting index offset of a `BTree`. -/
@[expose] def bRight {α : Type} (d : α) : BTree α → BTree α × Nat
  | .node ls _ r => (r, ls) | .leaf _ => (.leaf d, 0)

/-! ### 3. API Theorems for Cross-Module Reasoning -/

theorem BTree.size_def {α : Type} (t : BTree α) :
    t.size = match t with | .leaf _ => 1 | .node _ l r => l.size + r.size := by
  cases t <;> rfl
theorem BTree.wf_def {α : Type} (t : BTree α) :
    t.wf = match t with | .leaf _ => true | .node ls l r => (ls == l.size) && l.wf && r.wf := by
  cases t <;> rfl
theorem BTree.toList_def {α : Type} (t : BTree α) :
    t.toList = match t with | .leaf v => [v] | .node _ l r => l.toList ++ r.toList := by
  cases t <;> rfl
theorem BTree.get_def {α : Type} (d : α) (t : BTree α) (i : Nat) :
    t.get d i = match t with
      | .leaf v => v | .node ls l r => if i < ls then l.get d i else r.get d (i - ls) := by
  cases t <;> rfl
theorem BTree.map_def {α β : Type} (f : α → β) (t : BTree α) :
    t.map f = match t with
      | .leaf v => .leaf (f v) | .node ls l r => .node ls (l.map f) (r.map f) := by
  cases t <;> rfl
theorem BTree.all_def {α : Type} (p : α → Bool) (t : BTree α) :
    t.all p = match t with | .leaf v => p v | .node _ l r => l.all p && r.all p := by
  cases t <;> rfl
theorem BTree.boundsSorted_def {α : Type} (lt : α → α → Bool) (t : BTree α) :
    t.boundsSorted lt = match t with
      | .leaf v => some (v, v)
      | .node _ l r => match l.boundsSorted lt, r.boundsSorted lt with
        | some (lo1, hi1), some (lo2, hi2) => if lt hi1 lo2 then some (lo1, hi2) else none
        | _, _ => none := by
  cases t <;> rfl
theorem unpackBytes24_def (d k w : Nat) :
    unpackBytes24 d k w = match d with
      | 0 => if k == 0 then 0 else w % 256
      | d' + 1 => if k ≤ 1 then (if k == 0 then 0 else w % 256) else
          let lo := k / 2
          unpackBytes24 d' lo (w % (1 <<< (8 * lo))) +
            (unpackBytes24 d' (k - lo) (w >>> (8 * lo))) <<< (24 * lo) := by
  cases d <;> rfl
theorem mergeChunkPairs_def (ps : List (Nat × Nat)) :
    mergeChunkPairs ps = match ps with
      | (l1, v1) :: (l2, v2) :: rest =>
        (l1 + l2, v1 + (v2 <<< (24 * l1))) :: mergeChunkPairs rest
      | xs => xs := by
  rcases ps with _ | ⟨⟨l1, v1⟩, _ | ⟨⟨l2, v2⟩, rest⟩⟩ <;> rfl
theorem mergeChunksLoop_def (d : Nat) (ps : List (Nat × Nat)) :
    mergeChunksLoop d ps = match d, ps with
      | _, [(_, v)] => v | 0, (_, v) :: _ => v
      | d' + 1, ps => mergeChunksLoop d' (mergeChunkPairs ps) | _, [] => 0 := by
  cases d <;> rcases ps with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩ <;> rfl
theorem unpackColChunks_def (ls ws : List Nat) :
    unpackColChunks ls ws =
      mergeChunksLoop 6 ((ls.zip ws).map fun (len, w) => (len, unpackBytes24 6 len w)) := by rfl
theorem splitGroupLeafBal_def (N d cnt v : Nat) :
    splitGroupLeafBal N d cnt v = match d with
      | 0 => .leaf v
      | d' + 1 => if cnt ≤ 1 then .leaf v else
        let ls := cnt / 2; let sh := 24 * N * ls
        .node ls (splitGroupLeafBal N d' ls (v % (1 <<< sh)))
          (splitGroupLeafBal N d' (cnt - ls) (v >>> sh)) := by
  cases d <;> rfl
theorem splitGroupTree_def (g N : Nat) (t : BTree Nat) :
    splitGroupTree g N t = match t with
      | .leaf v => splitGroupLeafBal N g g v
      | .node ls l r => .node (g * ls) (splitGroupTree g N l) (splitGroupTree g N r) := by
  cases t <;> rfl
theorem ltListNat_def (a b : List Nat) :
    ltListNat a b = match a, b with
      | [], [] => false | [], _ :: _ => true | _ :: _, [] => false
      | x :: xs, y :: ys => if x == y then ltListNat xs ys else x < y := by
  cases a <;> cases b <;> rfl
theorem ltPair_def (p q : Nat × List Nat) :
    ltPair p q = if p.1 == q.1 then ltListNat p.2 q.2 else p.1 < q.1 := by rfl
theorem listSorted_def {α : Type} (lt : α → α → Bool) (xs : List α) :
    listSorted lt xs = match xs with
      | [] => true | [_] => true | a :: b :: rest => lt a b && listSorted lt (b :: rest) := by
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
theorem hasPreds_def (m r idx : Nat) (T : List Nat) :
    hasPreds m r idx T =
      (List.range (r - 1)).all fun d => T.contains ((idx + m - (d + 1)) % m) := by rfl
theorem isCanonPair_def (K : Nat) (p : Nat × List Nat) :
    isCanonPair K p =
      let r := (K - 1) / 2; let m := 2 * r; let (k, T) := p
      T.length == r && listSorted (· < ·) T && T.all (· < m) && k < m && !(T.contains k) &&
        (hasPreds m r k T || (K % 2 == 1 && let idx := (k + m - 1) % m
          !(T.contains idx) && hasPreds m r idx T)) := by rfl
theorem getH_def (H : BTree (BTree Nat)) (a c : Nat) :
    getH H a c = (H.get (.leaf 0) a).get 0 c := by rfl
theorem edgeIdxOf_def (K r N u v : Nat) :
    edgeIdxOf K r N u v =
      let m := 2 * r
      if u < K && v < m && u != v then
        let idx := if u < m then u * (m - 1) + (if v < u then v else v - 1)
          else m * (m - 1) + (u - m) * m + v
        if idx < N then some idx else none
      else none := by rfl
theorem isValidB_def (r : Nat) (B : List (List Nat)) :
    isValidB r B = (B.length == r && B.all fun row => row.length == r && row.all (· < 241)) := by
  rfl
theorem packBListRow_def (r m j : Nat) (xs : List Nat) :
    packBListRow r m j xs = match xs with
      | [] => 0
      | b :: bs => (b <<< (24 * (2 * r * j + (r - 1 - m)))) + packBListRow r m (j + 1) bs := by
  cases xs <;> rfl
theorem packBList_def (r m : Nat) (B : List (List Nat)) :
    packBList r m B = match B with
      | [] => 0 | row :: rest => packBListRow r m 0 row + packBList r (m + 1) rest := by
  cases B <;> rfl
theorem packMRow_def (H : BTree (BTree Nat)) (a : Nat) (cs : List Nat) :
    packMRow H a cs = match cs with
      | [] => 0 | c :: cs' => getH H a c + (packMRow H a cs') <<< 24 := by
  cases cs <;> rfl
theorem checkProdRowFast_def (r i j remJ shiftedProd : Nat) :
    checkProdRowFast r i j remJ shiftedProd = match remJ with
      | 0 => true
      | remJ' + 1 => (((shiftedProd % 16777216) % 241) == (if i == j then 1 else 0)) &&
          checkProdRowFast r i (j + 1) remJ' (shiftedProd >>> (24 * 2 * r)) := by
  cases remJ <;> rfl
theorem checkMRowsFast_def (H : BTree (BTree Nat)) (T : List Nat) (r Bp i : Nat) (rn : List Nat) :
    checkMRowsFast H T r Bp i rn = match rn with
      | [] => true
      | a :: rest => checkProdRowFast r i 0 r ((packMRow H a T * Bp) >>> (24 * (r - 1))) &&
          checkMRowsFast H T r Bp (i + 1) rest := by
  cases rn <;> rfl
theorem computeAndCheckB_def (H : BTree (BTree Nat)) (rn T : List Nat) (r : Nat) :
    computeAndCheckB H rn T r =
      let M := rn.map fun a => T.map fun c => getH H a c
      match invMatList M with
      | none => none
      | some B => if isValidB r B then
          if checkMRowsFast H T r (packBList r 0 B) 0 rn then some B else none else none := by rfl
theorem listZipAdd_def (K r N v p' p_piv : Nat) (b1Row b0Row rnS : List Nat) :
    listZipAdd K r N v p' p_piv b1Row b0Row rnS = match rnS, b1Row, b0Row with
      | u :: us, b1 :: b1s, b0 :: b0s =>
        let t := match edgeIdxOf K r N u v with
          | some e => ((b1 + 241 - b0) % 241) <<< (24 * e) | none => 0
        t + listZipAdd K r N v p' p_piv b1s b0s us
      | [], [b1], [b0] =>
        let t1 := match edgeIdxOf K r N p' v with | some e => b1 <<< (24 * e) | none => 0
        let t0 := match edgeIdxOf K r N p_piv v with
          | some e => ((241 - b0) % 241) <<< (24 * e) | none => 0
        t1 + t0
      | _, _, _ => 0 := by
  rcases rnS with _ | ⟨u, us⟩ <;> rcases b1Row with _ | ⟨b1, _ | ⟨_, _⟩⟩ <;>
    rcases b0Row with _ | ⟨b0, _ | ⟨_, _⟩⟩ <;> rfl
theorem buildRowCols_def (K r N : Nat) (S : List Nat) (p_piv p' : Nat)
    (T : List Nat) (B1 B0 : List (List Nat)) :
    buildRowCols K r N S p_piv p' T B1 B0 = match T, B1, B0 with
      | v :: vs, b1c :: b1cs, b0c :: b0cs =>
        listZipAdd K r N v p' p_piv b1c b0c S + buildRowCols K r N S p_piv p' vs b1cs b0cs
      | _, _, _ => 0 := by
  cases T <;> cases B1 <;> cases B0 <;> rfl
theorem checkOneCol_def (r shift i0 : Nat) (tc : BTree Nat) (j : Nat) :
    checkOneCol r shift i0 tc j = match tc with
      | .leaf c => (((r * c) >>> shift) % 16777216) % 241 == (if i0 == j then 1 else 0)
      | .node ls l r_ => checkOneCol r shift i0 l j && checkOneCol r shift i0 r_ (j + ls) := by
  cases tc <;> rfl
theorem buildColTree_def (c : CertData) :
    buildColTree c =
      splitGroupTree c.groupSz c.N (c.MChunks.map (unpackColChunks c.chunkLens)) := by rfl
theorem checkCertMeta_def (K : Nat) (c : CertData) :
    checkCertMeta K c =
      let r := (K - 1) / 2; let colCnt := if K % 2 == 0 then r else K - 2
      let stride := if K % 2 == 0 then 2 else 1
      6 ≤ K && K ≤ 15 && c.K == K && c.r == r && c.N == 2 * r * colCnt * stride && 0 < c.N &&
      0 < c.groupSz && c.HTree.wf && c.HTree.size == K &&
      c.HTree.all (fun row => row.wf && row.size == K && row.all (· < 241)) &&
      c.PTree.wf && c.PTree.size == 2 * r * colCnt &&
      (c.PTree.boundsSorted ltPair).isSome && c.PTree.all (isCanonPair K) &&
      c.MChunks.wf && c.groupSz * c.MChunks.size == c.N &&
      c.chunkLens.sum == c.groupSz * c.N && c.chunkLens.all (· ≤ 48) && c.chunkLens.length ≤ 64 &&
      c.MChunks.all (fun ws => ws.length == c.chunkLens.length) := by rfl
theorem verifyCertRows_def (c : CertData) (colTree : BTree Nat) (pt : BTree (Nat × List Nat))
    (i0 : Nat) :
    verifyCertRows c colTree pt i0 = match pt with
      | .leaf (k, T) =>
        let S := (List.range (2 * c.r)).filter fun i => i != k && !(T.contains i)
        match computeAndCheckB c.HTree (S ++ [c.K - 1]) T c.r with
        | none => false
        | some B_piv =>
          let okK := match computeAndCheckB c.HTree (S ++ [k]) T c.r with
            | none => false
            | some B_k => checkOneCol (buildRowCols c.K c.r c.N S (c.K - 1) k T B_k B_piv)
                (24 * (c.N - 1)) (if c.K % 2 == 0 then 2 * i0 else i0) colTree 0
          let ok2 := if c.K % 2 == 0 then
              match computeAndCheckB c.HTree (S ++ [c.K - 2]) T c.r with
              | none => false
              | some B_i => checkOneCol (buildRowCols c.K c.r c.N S (c.K - 1) (c.K - 2) T B_i B_piv)
                  (24 * (c.N - 1)) (2 * i0 + 1) colTree 0
            else true
          okK && ok2
      | .node ls l r => verifyCertRows c colTree l i0 && verifyCertRows c colTree r (i0 + ls) :=
  by cases pt <;> rfl
theorem verifyCertSlice_def (c : CertData) (pt : BTree (Nat × List Nat)) (i0 : Nat) :
    verifyCertSlice c pt i0 = verifyCertRows c (buildColTree c) pt i0 := by rfl
theorem bLeft_def {α : Type} (d : α) (t : BTree α) :
    bLeft d t = match t with | .node _ l _ => l | .leaf _ => .leaf d := by
  cases t <;> rfl
theorem bRight_def {α : Type} (d : α) (t : BTree α) :
    bRight d t = match t with | .node ls _ r => (r, ls) | .leaf _ => (.leaf d, 0) := by
  cases t <;> rfl

/-- Combine left and right subtree verifications into a full-tree verification. -/
theorem verifyCertSlice_split2 (c : CertData) (hsz : 1 < c.PTree.size)
    (hL : verifyCertSlice c (bLeft (0, []) c.PTree) 0 = true)
    (hR : let r := bRight (0, []) c.PTree; verifyCertSlice c r.1 r.2 = true) :
    verifyCertSlice c c.PTree 0 = true := by
  cases hpt : c.PTree with
  | leaf _ =>
    have h1 : c.PTree.size = 1 := by rw [hpt]; rfl
    omega
  | node ls l r =>
    have hL' : verifyCertRows c (buildColTree c) l 0 = true := by
      simpa only [verifyCertSlice, bLeft, hpt] using hL
    have hR' : verifyCertRows c (buildColTree c) r ls = true := by
      simpa only [verifyCertSlice, bRight, hpt] using hR
    change verifyCertRows c (buildColTree c) l 0 &&
      verifyCertRows c (buildColTree c) r (0 + ls) = true
    rw [Nat.zero_add, hL', hR']
    rfl

/-- Combine four quarter-subtree verifications into a full-tree verification. -/
theorem verifyCertSlice_split4 (c : CertData) (hsz : 1 < c.PTree.size)
    (hszL : 1 < (bLeft (0, []) c.PTree).size) (hszR : 1 < (bRight (0, []) c.PTree).1.size)
    (hLL : verifyCertSlice c (bLeft (0, []) (bLeft (0, []) c.PTree)) 0 = true)
    (hLR : let q := bRight (0, []) (bLeft (0, []) c.PTree); verifyCertSlice c q.1 q.2 = true)
    (hRL : let r := bRight (0, []) c.PTree; verifyCertSlice c (bLeft (0, []) r.1) r.2 = true)
    (hRR : let r := bRight (0, []) c.PTree; let q := bRight (0, []) r.1
      verifyCertSlice c q.1 (r.2 + q.2) = true) :
    verifyCertSlice c c.PTree 0 = true := by
  cases hpt : c.PTree with
  | leaf _ =>
    have h1 : c.PTree.size = 1 := by rw [hpt]; rfl
    omega
  | node ls l r =>
    cases hl : l with
    | leaf _ =>
      have h1 : (bLeft (0, []) c.PTree).size = 1 := by rw [hpt, bLeft, hl]; rfl
      omega
    | node lls ll lr =>
      cases hr : r with
      | leaf _ =>
        have h1 : (bRight (0, []) c.PTree).1.size = 1 := by rw [hpt, bRight, hr]; rfl
        omega
      | node rls rl rr =>
        have hLL' : verifyCertRows c (buildColTree c) ll 0 = true := by
          simpa only [verifyCertSlice, bLeft, hpt, hl] using hLL
        have hLR' : verifyCertRows c (buildColTree c) lr lls = true := by
          simpa only [verifyCertSlice, bLeft, bRight, hpt, hl] using hLR
        have hRL' : verifyCertRows c (buildColTree c) rl ls = true := by
          simpa only [verifyCertSlice, bLeft, bRight, hpt, hr] using hRL
        have hRR' : verifyCertRows c (buildColTree c) rr (ls + rls) = true := by
          simpa only [verifyCertSlice, bRight, hpt, hr] using hRR
        change (verifyCertRows c (buildColTree c) ll 0 &&
          verifyCertRows c (buildColTree c) lr (0 + lls)) &&
          (verifyCertRows c (buildColTree c) rl (0 + ls) &&
          verifyCertRows c (buildColTree c) rr (0 + ls + rls)) = true
        rw [Nat.zero_add lls, Nat.zero_add ls, hLL', hLR', hRL', hRR']
        rfl

/-! ### 4. Certificates for Even $\mathsf{K} \in \{6, 8, 10, 12, 14\}$ -/

/-- Verification certificate data for $\mathsf{K} = 6$ over $\mathbb{F}_{241}$. -/
@[expose] def cert6 : CertData :=
  mkCertData 6 2 16 16
    [0x963d305f2a00, 0xe75219dc006b, 0x44330e001528, 0xad70008f3ac1, 0x0200591cebc6,
    0x00931e25b857]
  [
[0xed765f8c00a52c98058c95005035007fd08ca83c623c30317b3cb762ac1238762edac265004cc559ec655c00a1bc0072,
0x5365c49a0de03adc179a1a0d8b2dd536d1c900455e31120b00cb647374b7a9007879673661dc7b13b7364261cb611515,
0x60941400d91766d0cc0048d900ae7cd9ca7e6313898ae2245e13d289b75fd84a202800267ed9dfe600268d7e7d3a4800,
0x54059c9e7c0a1eb6619e897ce4cc0210915ddd0018dab3363300a91800437518b69f6aa71a7e984945a7ea1a3d77bba2,
0x002f44601f52d2004360761fe300793f931adfabc8ba9bc6caaba8c86ba1287600c2ad91d29f1f00ae61b5700e0078b2,
0xb32d9ab51c00acbbadb5b51c45db1008],
  ]

/-- Verification certificate data for $\mathsf{K} = 8$ over $\mathbb{F}_{241}$. -/
@[expose] def cert8 : CertData :=
  mkCertData 8 3 36 12
    [0x26adb01fbad15400, 0x0558774289ac000b, 0xa03f8a01140023de, 0x272259ec006bd6ad,
    0x1a315400632e2598, 0x090c005bd6bd802f, 0xd400237e35d81772, 0x009b16bd701f0a81]
  [
[0x45059d1183749617791fcc87d99791349240d6d7a1bac0a5a6d4c5a44f1727ed2f7dda64bb397eb8862a777e3f349924,
0x5b2315b5ea4f08b32a7f38bde2808d36b1ed0b94c06656c53d961d6146c76a476157568460675ac48d086a20efde5317,
0x7c312c6feecab1104392e74c6a092e3d6f41c52964bbc8a1827bd04311b7f050d147824f7173b66ee7ba8ec3e4648beb,
0x263f7869da060ac6b33cb6dfecb8646e28e87e485dc49752e1eb1789a98bc24298e6d0c14538d703abcb6fd0e3570208,
0x4d580238dbe77f6b54e2afa3cd193d9ac74f2a52cc4e36327d0949a7b9f0c732ec3887c95be2e220084c7a0aa9dbf08d,
0x1a5bceec6c999d4cd0beb9056e425edbca1a40006976e5500aa6cb92adb6cb70cc54e066481fe684344e81e8a54f7101,
0x0f67422286e9bd858c3b5235db6c62994bd8634879089329937fa0c646077de0c03e3897d1e452a2007b122ebf792e59,
0x111a4fe4c103e697cec20aa844e562a62a27b571572a8d665565c47a365cc23babe5c19382b5e9ea72a0c8eb84706405,
0x5f906c8559eb15af2d35994caec563aa1bef5575ef23eb712a24da9194ee6035cd97ac4cbf669ac572c7b94a1520dec7],
[0x2cd2954ccc90e7e44c94100a22bbad2c8f72199d1978bdee92c0d7219390bd75e0380059d80ecb75e0169bc30977012b,
0x10769e789775d0b4d6bc8d702fc928b9bfba919c6ed2d52b02a5646b8f37d88fbf351dd6945b38c280e18cc7d611aea5,
0x5d04182eb4b7d7d72c4f3166b9934fbd74711bb3dc6dec61292f4be548712a02cc02399846c5665489eb28d1bd7123d1,
0x369d72a2915b341bf04ee50a8962cf71ca85b0741b08ef4663ad0658b8dd55b92cee6428db1aefb44321b6837a991b9b,
0x76193128c2a4a673560b29e6c554e5380f8548f0c0b59ead2aaa23dad9ee240daa3d3db6d912b00d9d8f909ed2a96183,
0x14d8a881dc9e7d2b520319f06cdca8bbe688145cdcc9b56fd1774056b5982c7cba6c1bc7c773d14e0eb1225e03ef7414,
0xcda63a8ae362300ebda74b4819355714a732cfa8ceb45dee59530544e690162900e6702bcc715860ac8fc129bf4716de,
0x2285bb411f2830ae9b0058d1512ca55936ced9c963e63d57a0ce7b6bd4046839ad00bcdabfd883273ce60e476609a579,
0x45a5da14bc8c224bdfd0044fe4e90e7b45714f1271d73b2eacdb8b46d5b1e87c2194eb581149ba8f3c0e00dc203f20e0],
[0xe5831ad457a1d9355318b99545952ecb959861cc912c40923074e009d4ca07a3d25de95f769cee8c80d529f01d2306eb,
0x9031b68d97acd1f046660e1e4ebebbdf2486b386c50b63bc89de6b6a13b5d25a7ba7a1e49a40a6913f85993d28ed9522,
0x52dee9ddd754ec33c6588ee366cd7b1ddea0edcd23a1b5634388be3105dec446d79573b686a168a1db516c4276be57e9,
0xb54c3e4439cd74a3d721a63c26ac5b76720824d4db075a67314c4c5b776c194f715328d7818839774d87156c0fc3883b,
0x5270098fefbf091123e7a20fa2d97187d6cac10e2042204d49df93757f366fd6ec0ba49fdc33c5ba0cefce653c8675b1,
0x807c4b5bd9a6c072ae5c0abb180e30d3486acad2036ed21a7091a5e0cfa6d0c0abc893ed141c343069889e8879221460,
0x110cb740822d17a6d7dfb573b4a0a3a5c64074ba5e3d66dcea003a6b2d33c3835caee5b97e53314e399c9e776dd500d8,
0xa681aee8c6f0255d724d5b29c2e5cfd9b8d7836c64cbd1bd08141807356b0e98cad0720751cbc58293a0272a9165ae06,
0x7481128674a03f490bc5efab2da61a34314e869d40363e97340ed5243d77e3bddf046d1529351a1cb329d0a01a9277a6],
  ]

/-- Verification certificate data for $\mathsf{K} = 10$ over $\mathbb{F}_{241}$. -/
@[expose] def cert10 : CertData :=
  mkCertData 10 4 64 16
    [0x16ed607f5a7154d37e00, 0x63de7588c73259dc00ab, 0x0c5b767d306f7a0051a4,
    0x6124233e658800a7a2a9, 0x6299dc9b56009d207f5a, 0x0fbae14400b36e45b857,
    0x9847d200d92c8b16cda0, 0xad50003f6a71a4331e35, 0xee0085c8c7a2e92ccbd6,
    0x007b562d504fea818423]
  [
[0xb86171753666b7031e6de5b1a3e8dbce46891d673ad1415ad4a3b73c3fb042d186b01c517896099b0e3ce9e998a0dc51,
0x7f4a43312fb7b354dbcbc46606512bef15c819722671537de4dc8b6488b82463ad2c1425ec6d7a36858612a86238ca9b,
0x09a01dbd6fc08892af6c5a7905858087a0901bcb612ebb90d63680c737bd8434dd738808c59c72eb846eedaac15eb854,
0x480f08172c71ede77a32c5e0736821c13f21108334b51aaa0f6b1402681782c1bc7ce962850b487102510a54c44d911b,
0x8890b41aa027d6354aab6609b00a74a44701969aeac6376fe1036cb07e15582bec8bab50b7b122af3eeaaabe1d79d289,
0xd78ea366a92cb51e9693506b3378208c48440051e1ca5f25e25b857d86705c8c8c4da8d7e38800de5b65e4281649c70a,
0x389d322096ddb0dc31305ba826ae4a188b5b89c48ab59bc620c3da4d93973fca1918a400014cb8cd8463aee20be8b2e9,
0x18560d78d57e789965433f68ac7f38decc90a4a19fa5c1163a6a53101751a38c12c31d051858490a83a123afba9a7566,
0xd257bdea867b596840a73b4dccecc45b094f39b37adaa408765bd1e7ac6def6a1a4eb8831ab3019043df1a03bf4d2a7e,
0x410f7f713d9b9751a4677e3b5e62b42360e9249d57097a54a32c7048cba40f60e03da0629ace40f0c367310d7aabb8ad,
0xab92a0d575af5dbb6dd2b3780ea365159eb77e00e1d6eed71837cfcf5428dad5ba04dd97a013926a49868ebc2f2d474b,
0xc8c220a67239a8aa5a1ace7385a8e3eda4a7a6edbad16cab3ba954e76dd4b85b41a4e636ed0eb9868833c80ddc29c338,
0x794e615b86b16e9b982d1c2c0f6e30134e65a2a71dacb2d62b1feb6309d0a857c97b4a4571870a0b370150810ca4cad5,
0xf048cc7c8f31a0282801b7721c9776a614ceed3cb73d2ddca2515502c873036a1e8915d84fce6e2febd27c2692c2aadf,
0xdd5e10b30e2bc5a87ec98972671c43c623b9dc6e8ee134dde06989c100cd04e28277e2c89f0ca2209486a21372bc572b,
0xdf5162d6d6a65a1a85e9188bb8158347161b604a8861ab56cad943828c365b174340982ed0a25d84391cd02c727cf043,
0x8b6d6408d8a5a1484544d903d27ec2332d155cdbce57bda0c47dada37d79a1a8ebd28394d83c2d9ab6cbd60da8317cea,
0x601b69b8e1608d73ad9b6f4832d9ca093a16183102325088c066bbc0d90225bbd893db2d0a87e2cbad533c6fdc9910e8,
0x38a1c33dcfba3aa21de5046a649b0d79a5a78b26065d774174ccacb35fa56d464c17a6909e22454ac31bd63fd5df30b3,
0x1fc50ba1d841243bd77481151849eb1c3157e725a26033cfce6f13e531c5113884e1c555895bbd946e40a7c06da9085c,
0xdaaedabf5f00cd05784e07cd1815690056c955114f9228bf9d46ba74866448c67b00a43dca6502ed095e4ae9b790d513,
0x41bd5f06b183cc25dd9bc8397b56db02],
[0x504e10c412bb45556937294878895ccaea41de2384e251c21445a8c79b28336f6b7251e2264fe626346518d974552c0c,
0x664f850848c5a18c26522d79652e25ac0edfed6f5f6d8ade85025ee6dc49656d8caf83d7883ba70295d80a3a0413cb06,
0xb221753a8bc83e52b45f274da8903735bc169fa8a8d771c0c51f9e04c139057686cd8e600f4e13bf010baa5a76d0d846,
0xa9c942116bb073dc9a2fb9bc618e266567bac6d26f0e0fd38358aebd37e6136c9d184d7e1ae6ea6185498dd93de40458,
0x1abad53cdaed1d52aedcd6cee7bae593e2c01a61ead01d3cbebe5405d1381b9d99d639538e943f5c44a4e37d91166a06,
0x7b8cba2c63e00f2d53a0adc15e1f8b38959ce0be08947d9830644434bd8a98d53be5cb39916005786378d06c6752aeef,
0xd825d189787b31862bd5731bd069530b65af513b9bc82b7c4c123518c2833362bf40d28ab7c957da50e03e17e6cf0e11,
0x4f212f0111e26fadef09c4ce94ac43106d7009997f79c95321dc86df9e8ad2dc27e09084210133955fef45e1bd11bb55,
0xe6186a3f2f5046d1a673cdc64d95749bd10cee24e12b989205b40072acb72fe330b33c08383741d2caba6e880973e7cc,
0xbc581d80305ea48806e02713c9a405b26f6ff0d70c2ea48b974fead10229d92348acccbf542f9d8867c9ead4bbbe7175,
0x65a7de02b62a5e560e5db3266fc74f19a20c85af9dd723e6b7e52a36c02ec15e5bc8791def8c08b18a53db1925c85753,
0x366b8e3bbaae91c9176f3e37a06c665c404190a5ef2654626a7c42639d0eac3d9c60bbbf2525af508eb94619e5031b07,
0xc76e76c6019e932a9279e651cae162d795bce994d59aba411654bbd0725756e829e2d18aa1b9475f209a754905c56073,
0xa81ced0029ec23db48c023dd159496dd3ed72a7fa3edb539933486852b3e10c45a3ae164af22aeee34083493ea390861,
0x2ba2eaea6db2c298d62296ba5d94135d55e8396bd5ad85a316d9da27791ac84bcaa14b6d041468585822de20737163b5,
0x82eb3f0a445d71b9d6ec0b7c3e238878ce9c1a0a05bd51ea682bd253828b309e285e269b37c8b5a7279561ccde105720,
0x2f7420e2393f8d60ae46346b1ea61881c9d82f683723eccd5ce642d6a9da22da27787e59084c8e9784dd64e46f8d55db,
0xca33bf4f2047e9d17764731349145e73612ec50d554fe358a6d67dd20782573d618c9a7d1db499b64372acdeb2c7825e,
0x27dd5c17817f41bcbd744553d9503d2a9ac604e74495e3b097ca597b1f1a450bf0de31528b5a229b47d0009b29ee83ef,
0x050381bf36c433b181281ea6179532dda98ce7dfb6304a7e0972cc26b4bdbb6fc68e0bbb6cae24dbb07446163f711e24,
0xc4d09f1ca2992860df3c9513ef48e9c64589cd888cd8cea0795ca34b0cac659942e1799671d7c6e60fd8be6ea61649d6,
0xbdbbeb82c65e77b495462175697e027c],
[0x472b9734341c918abb68b29dab68468c05563110af9839d52394bc7950eb63599f8718b951061c891f77b643ee746c6c,
0x3920ea60ba8f2727806690b19cbd899a9cdc0b3ab8c7a2059f304d20badfec3d1ea75045783e458289248a405e8f83da,
0xd8ce086131904dea8bdedb7a6788d8585e769938e0b84146242f8965a984acc57cba10963695ae7647b5a4796b41c6a2,
0xd39aed10e552cfd578971d012bc81fed93b0a1cf7b93f06bae70a1646317e528eed17c0b811dde2ab7a3ddec2ca8b778,
0xc30b860b59e6bf57b801ac7075df8834a5a9ae49a933b58ddeba7f38830714d3837a18465440ab9178db5e56d525502a,
0x1a7f847ddeed797a23e6722e9291b07933604829e4312508acedb77b59a211cd959f2cae82513c687046e27ee9004b8c,
0x693c101db277a91d7187b5b34f7f85031994951667601b8dd77ac157cd402bd6b0949a57c43f82abb937c7accbe8d87e,
0x80949c01eb6986ad1cea84ce0d811b5b15345f383c414a1171a231493c674514e33e2d24b188894a7c3e3ed480bec051,
0x587310886f03d042b1d3b9356309f05c3ad79c59c5405269e5b6c84fd4af1898382d899f7c2a63678c918baa34448d51,
0x291e28c64ad487365d6c28dd238b2a3fb350b4e671a15146847c97b96b5039cad80d10861e01b3ef0aad7a598c4b2436,
0xe57fe998eb2b2a10d58d0a8372c9afa283cc09973097bccbeb326cdc9e773cc483368a36507ca6c51b6719227048506f,
0xd0c9b012ce8deae10cb9b896bb00770e240e12a378e71fd7da9e047eeb1211cca5c53d3618e0e3457ac50a1a82793614,
0xe8cfc7abb077be1eef030b4c3d663bd0d6be9d4cb1d13b5a0f178b279ad1b33b6104c567182a5371e02e971ec58ce9c8,
0x30a7a99379b3869ebc9fb7642066db0bd2147f3788563745e9441eed40d922b7a751510623e7d3e49abe60bacc1b6f08,
0x6d97677bdbe3588a91a049e5b489989e414ecdd69005dd39b1e32ac83f709373ea900468181bdc4919bc160a64051978,
0x3f12b17438f0de8e6d933f54d9cfe3b0073fba2555521c26155c9aec5e0db94f82ad11af4999351e2b05d2083291a620,
0x686e8d4225d4441e080b3338192101e08dc9e464a4846d5604e1ca123f235f28841fe3245f49b3ef65366085cd619160,
0x6bed67dc5b0148ec3bce54be9034917ad46276ec2c9599acac350d325f3de3eb834f0051362c90aa589ee4cbede47d31,
0x983f88ef1027ce9eb0db69de63d080295be9b7442b98b2462a3c373d542b2fe47ea41ec7065d89a9c9d4e0ead6b9a8d0,
0x4e7c65a94e337c1ecd991caaec8e5b3f6cd64e953c0ca3a4e77da4317ab9c6af809e181b74107a6bec7e576110e072aa,
0xc5ba13539715c78159d32282e67899323444a63998c201c749e7b10c1b843e358a2c3fd2a1636a1e531fdab05f750dac,
0x1124cf28da987b70f08784549fae730b],
[0x83390853209f0fcac7d9d43b24911f49e15756d9a136a15c0e8643c36f627267b90d6271baeb49b85a2cee9bcd67e5df,
0xb189b4e36f0c9a84d8192838e3a2ea87d5e92f9e49ddb3014f8c208bc2649a893e9d47b4d3bfcd567fd803424b636f2d,
0x858150b2dc0d360a81bf5f8b6b6f74dcad9a9c04e96baee3bae9de5b797d29281c9b158e656ae10f3b715fe323f02f30,
0xd9862496473d26a280cf1c5d055558969ee2bbd2343b942b02ad4f6d784e8401ddbf772a203a2e9d92aa719352dcc262,
0x4eef654686d12b395f9590671d756be46f66e2089c6a979490b78dc1d4caae0f8c32b941a294d5c86127dad1a51dcb5c,
0xdb7c29bfb554b8e48c9917ea9a59db7ab04d279d442f505b872cc125e841e07632e99fb9ade008ec2f1b1d1c07a77923,
0xb927182f0765d90a0e804ca75e009c0c25e6cf3d30578dc3cc7e1d1806631a742795177e7bb4de668994ec2c2097ea8b,
0xed315c316e524be58b802bb26fab607422cb7c123630980e06e9cf68b5a621ec35dfbe1692868493dae8a9ce1601d3a2,
0x9a32173f2254618790b9c41d356c551c3a50ec206c2d5b05b619c66f9dd6f087c616182208bb22c580cbc597b3cb9aa2,
0xef72366963c2377a3e4bc230c6db255a44089fb14651c809ac1a4dc323006a02a6caa85b988f622717aeb53a9bc710ab,
0x4d1e2fef9b09d5881333c5be0f6d9026431c85cf702685e2c97dadad8a5c83e68cc80cad6d4b24bdebcc09cfde433446,
0x7c9215288930ea0fafb45aabed3c6a91102de9b13f6d43529ee613d957bce5efb8da368a8f70675213da299a61c3d906,
0xc94017598d85d5510f8ca432219075e8e47729448e363d6fe82b139d9ac28f77b13a11a65baa90c7ad1edad4e93dc25f,
0x66e4c9894298341a15d8dcd226d7b5dc362cab6b87486068d41e3ddd331727b1774e6788be248da34184425c9c46ba89,
0x17aec3d95bde4db6b7630ad5eb4fd01585d015e2334f9a4b7fc46d609e13d67be436496050258f8286a15980646fbc6d,
0x103db2d9b50fd3559188b1765fe8ecd893d5ef2b9128aaf09eca20e1b04930b5dc3064de504e20c7635997737631924f,
0xf044c59d542522be24760239eee4e1e93b13a2ebb7ef31ec0403e6b21d41d7954bddce66282a4c07ddacae25d6cde7b3,
0xa8cc19387057c76fc576bfbb2c6e718f52c1920379ee2213be9d7ca9d76701812bc39756ea4f9159db38d03148797a81,
0x23f058554be7cb391ee53222ca9144584903e3d80c167b81ce54d712b4b77888c6d6a7c0177199ea0843cd67a9e07ae7,
0xb6ae30823c23be3eca324ba60f292855ef4adc340e3aee509ad6835039c4518e891141d55adc258ac52de8b54d076e6b,
0x5e13ed8f669ba5ccc6aaca721d8bccd02cd9e475b1e921f0840dcd13d82279c1586e428e7ea5d4e2437abaada94e1a58,
0x18d72a6968255614d74a2f036707cbd9],
  ]

/-- Verification certificate data for $\mathsf{K} = 12$ over $\mathbb{F}_{241}$. -/
@[expose] def cert12 : CertData :=
  mkCertData 12 5 100 20
    [0x8b368d206f1a51a4339e9500, 0xdaa124c38e5568c7421900dc, 0x2558a752494ccb063d0010ef,
    0x9cdb162dd07f9a6100b4832e, 0x0f4a4124b3be35000817e209, 0x5e85881762e9009ccb560d90,
    0x298c0ba6dd00e0afaa416453, 0x904f6a310024e36e15983792, 0x737ee500088772090c6b96dd,
    0x62c9001cbb066d602fca1154, 0xbd00702f6ae144830e157877, 0x0014735ee5286792691c9bc6]
  [
[0x1195c66a0b6e3487dc74c7793064824a8c60cab54c8ace9ccbb3d70bdc0913ae09ab1f924cb9e0ad51cd014933e2382e,
0x88c83eda2c473300d8006f0cc47622e746a9aa7f1e1cb1a569742fb977704dcf931f5d952298eb3253b9a58227996d58,
0x03a255b25f22b037ac41c3cdd20c466b027d9ddd9fd74d54d6eab821d9a1cbe65e318a60d64396e359bb27c62a2b1322,
0xb88c40d0c6c3286a8fc3934dccef443f9f3add4c8d49ac512d7680b29a42041003a90706653fdd9c021859c163e72a27,
0x13519d472e92e254de03e616d53a663eb51f02a94a836e836a06a274b18ebedd3458cd442fe1482231188337166a2854,
0x303d61de613506c10adab605c361d78726ed65315cb5548727e0e4da950384127623c14bbb946fcf74023a681338224e,
0xe11b7896ec65de67e684e3d60315c8530c0bda07793d40179608b73a1f3e1370eb3695833742f0db083117120003b29f,
0x31a4af2aee858ca1eddb826db211c5d64f5d9bdacaa7e0c4479855ad0ab1bfdf5f8822e372a934c91f24bb7f242943af,
0x331113cd370fac2a3f450e87965ccae8525666013172c89abe2a6552155ec174b9d37082eab70c69f0704084e7384dbd,
0xb50a27d7ba17853844597308bd5cde91a6b07830680ead34959f332fe566177b3b589d2f96bf30af3a0709cc0780049d,
0xe46c26899ad3df4dd07c8722320de37a57cb2536e2ac0c26e48941eee09192e1ed2967bc0554bc6b23b3e32ecdbfbb7d,
0x727bdb3a4a8b05d3e64a7ed09c4c063b99dfcd9693460f9b283f423d22bd995fc4793e2fc2434179e5e6b9165f9f0347,
0x9f31a77f13d3535c13621a4a681376dc9922ec9d5f89387f49670fc57963cfb71c11d8c4e6e28ec4849bed1b70c891d4,
0x2338d57c6326751badd5148223dc9e023fb7df7e9393c23ddebe6171b6bca2520a8a0666ddc9df35318f76e5dcddddee,
0xc2afd2dfb340aa0858d7eaa953b76bc86d1334c303ad0b871f3b57a4eb90074a767c285e344523493d85c65141adaca3,
0x535fdeaa95ce50db8858d1455ce76bbb51598a5969af6474300dc81d95c570ac33adb31594932e66aa2a5263a695ab40,
0x1979a1914c16e8c40671b4661b29699f0894ee467e6e6d24a07734bcb58b106c99d1cabda849d40a114a2a4d47e6675e,
0xc64f15b2a05d197745a15b6879ad2d034435d57078b2ba0caf8c6fe1a0948c7214df9a569f3216e1759a54281327445e,
0x1fbd41486c6b4fc27351878b42d57521979f4da762b43a8e4176076cad33dc65a0c1863606a11accece10674e03bdfd1,
0x5bc4dbac9e358db13d5476dda5e7a813186eecdfbbc1238c32449516ec437060bcd0cf5cb2dbc963b564cd76a60c8624,
0xeb989586eb1903ca81bcd54e90d912ea5310b0459bb40e5a8875d2984564d4ae5190aa1446245d4687397d8853cb3c24,
0x114aa796d20501e5e7b0bb58bad9c5b2ce2ccf410c62140ece0fcfbf5758a66d63e1bb45c35f8a9aaa3e98dcb16816d0,
0xb9a4945a09999023d305c1d003954ba7b598e3465b8ec85c58e02eb39f9bcc752a5b09e91f642f21685e133bc51fdc7d,
0x61a9bd8299678d251788a7ce61c19089dd39da885e999de44df079bf201281b30618147d7c98a885cd26ba3d26577995,
0xdad005a6e13341480f68404e1445b5b286904338f0cfe183001bca6c636b03e169c076259ad552b6acb4a1d38c300c2b,
0x3bed58ea77d402a9928d0f042dbaca59c9941a7ea0649c7554e05cf02598220355aeeb3b70d898a18d45a08b910387df,
0xd4d1b9c2330aeb428cd03f52ed51e1b178942ba49d792b27033b2f4aa8dcb38fbbaa8b7b44a1160b536e566f3a0ed66e,
0x9aaeef359fed2d37290acce4aba9e3e05ea8ad9d9a5b862adcbb9dcce5c26c254d6856ac585e6952b450844e6c0f5d47,
0x3e89712db2025e7bb72e9e78de4cb3d80d132d9c1a431a0765be991cd058a9893a53c00887318155b5a6a3ee946d8109,
0x36696635912702c67305859ea2ad3ce2e04346769751cbcc4f378c331a3a51bf1f280b54df56bd82c8387597dc3ec7a1,
0x2b23bc17c9b5ccdd63995b1666d0d5af87760316e2c12101c26c798d035d725f8fdb5e2478e211ac70a57489a58edd4f,
0x727f1c0a5671c721d23320a653359f49175ea573ac70c0809f9880a5da65cd65c67184a93cc456aec13aad6ae8be4699,
0x8f7619f07e8edee95b13c4764a1c1f178c938a714024efc26ea589c7741b442c743c3cafde6ac0074f7775be4debc45c,
0x79c0a44630cabc1dd8edac5275caae38e72b04c07c50251ee10ddc01c318355a16666a797217761a84a6e4ca79ab7ea0,
0xe95b860f96309b45c870e264eb0ec3e52085c671c9706acaba8de19d9f29cfd088de3ca767572f9c8bb37eb746489ecc,
0x24927c4668da67600c273b20dc0f580647000b7d7dd50c0a170596899a2c51e865a13d6a009d7eb6ba2796ab26aadd97,
0x615d1f034da6aa5f3c24b39cec0ca0e060c1bc52bd17d1c22fba03ab480d98efa3a0ed625789e4388fa0e61878e2de94,
0x64d3cad6dfc1ae419e94c0c92b18be855bd0b77ca667664e64aaef93cf00a2a4556cd39f3e75c1db0f4d340344c0ad02,
0x6666c5353fc41c4cceda052e0d55143135b3971cb0c42b04b9a41f6196410f8db20d20b1d25764da507ac1b219a09901,
0x638f5c781f790635a45150a1622137ef032144dd974a4ed306316f6dc4c401dd8398b4256eb97252b76ba8669bbf6c52,
0xb248e0c683019f69b9af17426cedc3362e9db48218efc9221800cae6bf5cd541c8d765dfe9c80ae4acd5056be21e65c5,
0x391c4f0175c9aeef68dc034c2a12c73f2a6ae173e1ac5f2539d01a84ac0f029d],
[0x2a1759e088a7468670ce9c4a03774f3e0d8a3f64690bead8f034a7a03052b61ec4bd7413d45d1d45739babc536bdd815,
0xf08411c365aa661c9ad281d6a96b4be24a973e4e0e27d237393967683bb62018ea57284b1f9e4a985e003493c27b877b,
0x9a9ee7aaa48a94c50fdbe84010041a3b4003b0c0c1992b5272ed4fb8b5ca9f171b425013817ba2c3564c644981d44cca,
0x62bde528363dea029ff08c10daef3fb23a963b0b415ce2d29b45af6a519b4457213e660e682ae8c6bbb95e6fb9c8b068,
0xa1eab37f7067ded761df40b47ad142b5bbd621edc95019dbe51f3acdd0e4866a51a8aca30a2e620f8ed7efdc414b7331,
0x179a6e37629b33d6749ecf77c58915c432dae10cd2229dd20763ca72cba184626dd43c7f623da26708df5e704aa15069,
0x72871db5d3c4b612a7a7699a8a378ce25a931db4d7aa0ccde649068b946248df9ec54282371394ad2766273000a4693f,
0x14742e65e8e7c97eb08303017558d5a74ae1125e6927959357ce16e3c1bbbf0d06e6647c5771db601f24961feb76447a,
0xa7a8ca1d3b38b857052e45d35310c9175f1d46805b029babd28dee2144a0db6867c93c1edd702300ec5a8ae70eaeb2d7,
0x02a3bc1ace7f072d8fd5afc591e0086b04503d8258147b045cef482e51c69a88e9252dbcbb43b98dd84e6548107e9ca6,
0x4e71e043363b4c75583ceec70cb18fad01b2bb4686589d6ee6676ae2848138cd5b2bf07f2c82b4a098da84525a068421,
0x5e356a9b263645bbeff060430800566cb1d8f0eb6272d60331d3639b26f02181175dd92a9822424a7315b0c22f5637e6,
0xb98b3173185d8f89d94e5eb8946424a4ab878691a21c81686c96e6756480b06be92be04e5044c7166472edda67979782,
0x9aaf7d1c52d1317fc73416875eef7185dc8f47849b51899c49b45a43704b4d176e2ba2883651a4cf9ea244be59d49814,
0x9836c8010c509fe1cb4a89b3960d2724ebceb3c9126815ce99ddc19828db67197b7628ebd87444664422990a0d1d0420,
0x79ea083d77cfa43230032f1497cd8dc71ad90752e1c26f366d3de0094004c7487fb4a6431f963de5de467ebb965e0de4,
0xe39b90bb403b80d5927c08b9bc3b3deebc4c03db3f92a967f0e939711910c5c037ec437a4b3354aae9d5ee930e7ad5e7,
0x26a49d1c4291285fd081e31ec31387cd7e13a484d60c464f7ca27d49383566492f2055e06beb57db6a1fa4007ed3ac49,
0x2505699b3503a370066691d79412b5b2c8e1eac93828e9ce1e17478996629aa42adf4b547de8a69a4e3c5f8de34aec0e,
0x254e2b4d6bc5186b0d1cd80e3e14d5a757230ca0837720af357fa4ab05cb510e357f3b4b48b5a26e41b1a1d0476950b5,
0x01240e9a4025e4d464949cce601eed3e0ae1db719a49c38ba709dc0688e8d39ad5199bc6c1ea0dad8b0977003c5a0967,
0x239e394b924ad042d91ec2589b519da32d00227e1cc1dfbc3db69f09ccbc3c96d9a4c00bab3c99013e34c610bce79934,
0xd24cbb70c3bb47421e4730a9a17c9e8f57e38f9234a2bdcba50b04bed2d1ed89d68ba18411ced51fa239b13d7c24580a,
0xc66f211ea56ce5a3f02f9a2e6e66520a9a44771796a8877c52e1df212507ca1de73c2145ad5b147decdc050dafd25a99,
0x9d6caddfc4c44123dd7809d0e58c7baa91106734d2094abeee71d79781599f2fc852730c008b2d4d59b31f5d02a53e44,
0x5f8555473412c86610666da7df643179e8a3ca8e7e90bb7a9127c4a0c910b2e5cbe9a1aab6a30b4cb9ef5b12d7cb73d1,
0x13ad1833182c9073a3a223b87e0e13635289680c34450cdb1c7a579289a47a543ab519594b245cbb40b1ad222ecfe08f,
0xcb4bc6e2c6505f3a3d31751882284db4cfc91c3c00722716e2713a9c7cdb39e410aa00e3949b56499910141b178c8453,
0x952746aeb291c0a8265097a313e9d326d909836c827bc526b0142c4a0c7d2a4cdd8695f0a898bb38eb5d282206534d20,
0x18846fc4c1912b98d269c035dbd6a669d082cd8b7f44a40f292828de527b099482661e234d1e55e55c9152560b321b30,
0x6cc9a026668fbb0508bae9a5081e4de1315332d39946d2b12b990fc2623847078ce10eea842d4858bae0b25d811fe1dc,
0x9e791619dc810b67bba0527d9b0721882a5b32a0d1332d8c211d54ba8f6edfd3e2851e8e2c07408c6701361bd367b475,
0xca0bcda6b10b4a33a8b2ebe6c03d71b9e13fc658c12f1f1c8784eb24c947d63f71c8341f7aeec901cba81aa6dc4397a7,
0xe553d2bb62b83304219ee3927c34a59a7c833c5a8fe623c94139647aa7bbed0a03507c22d05a8f299da202220050efbd,
0xbbbc82626b765848227a4943b6e1105f7a8110dd876bb1d364d3891a368faa7b4e88bf38713cc5c56eb2c939b904466f,
0xe5794792edec4dd2c51b26210b7433a5df63253487873d0a822fe1756c3d1321cb45ec4b57adca58492dd81baaa137d8,
0x1413b747af402de0d436b07a79a8c2e4735f6e4f4e180b2134207578d3aa1c90822e4b90a5b5e072ad232abc3f023578,
0x78e8901a642d3f53341a17e180d9210565300699c8193a3f874db0e3ed3990d554addc080534d46cef21a98e34763297,
0x2fc4d0507819cf7561cb089e320636438fc16571680d313e93c84bae2133b9292e461bb15e286197e8bec95b4cea1265,
0x8797e035bdca59c94668aeb0117056666f63e68f7057c4a07fa878a0f02627133358a957200220c828c90b1169384474,
0x506313b72c5b2fe2939faabd210b8217a8b714cbaab8e8de69990b1cbf61a8b25eba127b5dd1e1238b2e36ba1fc0810e,
0x768d4c80cc4746063e62ee0a843fe51a218776078d3be5bceca1065eef441240],
[0x75c93f03ef016d77dba96c10d713227ab44ace9eb8b12f4650ea5e2a9fcf2527c25c1a4aa7df52804749510835003e1a,
0x320ebea6e21c8ad375e7e7c6b553a0e961c3027b097fde0abb21c17197e3869940673437d49fe304b31628d74fe0cc33,
0x9a143e83cb41ecd90d55716ed16db9289bc62f757a85420ce00854471a7fe6a10a2f5e0fa83ce94c228a27d6cad851a6,
0x94740251debf55602b57750d838bb03619a17e449daa3d16d33e168e160ec5dfe4169ba406ac0f167422bbb9bfefd6b4,
0x8f29b9b31d4dcdf0dfe7d3ad7fd988146e78d4443a0d6f495e88dc86902eb5aaacdad98b532de5726ba7d4a094359e8d,
0xd2c9c52f956494c134a99d0523efa32a283c5d37ac46a113333613317190b740269cb53705ab643959c1cf97569ee660,
0x9bde3cc9708e19efb3b980cc78b1b42fedd05ac47280c7cad0a4a5eca9469a1652377a6d1bdb020e793366c6b7e9e39f,
0x27f07ee5ec93a52412a2078827b7e9b370883b142cc99c457193ed921c56a864c78c0247636f9d77b60506c970bb2e5b,
0x98a7b20dcd298f1d5aa4acc31d86245e4b951c7f29cd68acd072509e0c78a46e7a68e0e36f7d705a69d181010e0a31e6,
0xbf16ebdd8269519060cb05864b611707dee1de43a16932930abdd25fe5918155ae58a18a70b55357e8de0e388f3317a6,
0x2a35d5af07b4518a93691c12827aab68aaae2e7193ec7998d7ce9038b14bc2ea84803841d90fd8798ed8c4b836e743e9,
0xc5a4ad377031d32f0440018c402c7dd14b10212fb5018f2f7151a93ad180be653a34dae47547ba48e3326f83210cbacc,
0x8726966a9ad6edc32202cb5c1fc10927e9b9b798b80b7d4f137b58c14897167499bf18d7a615594834dd066fc9595483,
0x68332497b091b5cfef4351aa0427258619813f4ea1504ae169325e82c75731be96c7d82c5cb1c4224ecfd790cd1c160c,
0xa08bbc3a40c3ee783db14499294b92502e795c9f95d5666d0b350d61d492aed89e8651ae90e013423bc32cb10c3b1159,
0x556a415cbc625aad2c7428c997e2da2f6fc64c2596e86f0435592412c1771680c097aa5f3f827142974bdf2913a4611c,
0x5567053763386ad62785a21996418f991f1c269ab2302e5259646a2439aceb520c25bbd5b31188cd14cd1d7bae5ea19a,
0x9c1283952de1a4a936e3e5270867d840eebfc63c57370be7dc5cc8bb039e18a15a2c9aeb0213866e43a75f47529b3d51,
0xb5b0a0e19ba199a71204acdea80067c8a8ec79c57e3cd11060b61278c35558ef538e2cc537c1f0c537879b1d95b8e060,
0x4eb5077bd1cb36ace7e91a12de06997e5bce87b7911d4bb949ed7f9949734c1b7aa23e1a9f6347beb02792434abb137a,
0x5f82280e885eb029de64019e639e3c8715d2ad627c7a033998aeeb3fe99347827a2157db35735e7543209d48abe631cb,
0xe948a64e87a578cb62176094962608eda42391c4493ec84306e33fa0d3089fe694a33aea1fa64873590718b2593aa227,
0x382b34138e5f2e173b8732042ce9b946965fca1d7e1a91b3deeb925700396931ca65b1e33347d8ae51298eced3d7d0d7,
0x21414a01a2c672eb580a159621599da546980a5f576eb7a72599b4b1725dc54dec183a52c085636313a2d301df31e3e8,
0xa98a3c4c964a6b9f8080f03fd35ed4188b68611d2faf28121e5ade9574a48f61ec160294b9a75b6f1bf047016d586b31,
0x80e45d6712a75cb4dca4b98320393f06569ad1017a21a6d4bce57a66828dbaaa2a9204c39653a0406f15de9d2c53d118,
0xdd02d18da5b0bed542687bc7379f4599670fce4ce6e46fb6c959b2aadfabcd614d65077ae5741b1eeb2c35196f474eb1,
0x9e043367eb2c68e0be1e8c30c0336c9017a775be020897404105c856323e2b34bfd3bbde64b8398063ab4f0bc38e3d9b,
0x0fdc84607e76c98c9e016d582b228f565287367275aec7c45ded5a02a4c940ed4d06c991529e5959d7d1eb1e9cd018b5,
0x0e4bdba44eac6b7aeb3f583e2c84a66498226445bc68c7e2709412d5359d94b4de22795ab0dd3fc7ce4bc4a385aa6999,
0x6396018aaa2fb479a13a7b1a5aa92b7d51b9193aa0bd8d2c7b4c20096792ccbabde96cf0d9a53b368c14254c79a2786a,
0xbbbd510f9e68cee83ed94eccc3dc31a908617eb77adb87882f06c92c832daa4d56dd6f71c768c7bac71603062072c596,
0x3d7e75b2d6eb054a16572c6416d80812812b6f072c5de2059993a881f023c03bc246afaf557296ee363fa7196c22ed90,
0x66ae13997280c799a1cf17b7dbe13673430c6047954f9ae60e2c717700187c35c3400cd1c44d6b1da5282ede19623477,
0x864c486b906126874eef5f96d08766e1caaa2eb085d280465695787db1b7ee638006997c749f9fd18e16b7833b4da1e1,
0x86dcbe7cbcec63cc6d2b4b9fe1abb379e31dbad248a490476a2b33791a21546fca7a227dd84b174d8da578b632aa4424,
0xb5cac259e6acb1286acf707c9aa164cd4bca27110149b69f9d8dbf1a347339352e7c4c175082e69227c9a3bd3b576e4e,
0x4a5ab3879b57d461aca96342296963d2280ce3667e3c97a5de33593ad340ad82500fe1c29e89dad03bbd55c8d7057f85,
0xa16d0776519d3bb7f05e0ed22f249cdedd8030642d36dc2f0b64671f4dc567e8b7bae865f072c03e3569676ae8b5211c,
0xa614d3682c31af33cab66fbf22ad7352383f6cdda16c5c072ac9bace197d80d51ad124af515014ea6762b0ba12acb9e8,
0xdd17223277d32f1e8b3aa371116e422d7533c011dc8f2d95a2ccd3c1e056dd927a957f5437ecbab6905460bb8e7923d8,
0x42399ba9b8c93da47840d01a09eb6631edb313c6535a34156bf010bc0ac102aa],
[0x8f632126a2989b03a456ad07287397807b9e1e0939de6d0e8903e43f12469c32a72750ba3167273d3ed7b8a0c9e2a45f,
0x9d3a9f70ddc7e9d2be7c77994f47b3a331af0e5f3834d35616e2333dc5cbc7a68ca958e48e6f9eb6736a79e823b4203d,
0x232630b03001ee5886e1b3722cd5668616d31de1593e03119b5db067848b5f510c5659a15b2112aeb471bb190457de88,
0x51338745399bcc1fc5bbed4eeb7f0bdf1ba1ab63cbe81d94a80b755e3b8645e931d66acf1abdb7460a68e5d1d6a51c51,
0x4bbaca8561a44e1bab60ac398be380489713ac186078159f21b6530e27b9bc51e65cead8b8dfbb6037a3d71a859fc130,
0xc30d256078a26eaeba90cee4e5a77c8851c511028c3177431fa12eea06b240b385ca8fd190b3bc825996848b3682ed49,
0x5aa9b834b5479803050c61a7a1a7180b0a6ddb83cf205da8329651737b523c16492f5e09c2c9830037472ca560dfec05,
0x87b7116d346849a8c2bf8f8b436941936d8fc9918b19bf8199dbe26f0fad4f9b699eaccca2935aa68d32052ea01ca69c,
0x2a269bcbd74a8b306589c5354763cf781f1ba619b15163851e1adade8ed7588696ddc233d4588d0d5985d097b02d1631,
0x1ae438821c583b4e396f081909e646157bcf1043bd56840db1aa8336e8991d17559572639332e55dbf138e78ef5d6277,
0x239088c672234275a146a574a3b370b53da763a479a313250ee6c0beea351f5d74a868bf528c4f149c4d85674272766a,
0x878ed1e11c2b824c51a98c496f236dc36a8a7d1f7a544843289fcd34db1a7cdcd9906eb0ad50601237a9677275ba09b3,
0xa94bce3d0ae8221d5d40dcd8809a923221879f6e685d97dd5a623b5cc3bb4310d50eb0d7ef47bf6d59c8138c0aaad2a6,
0xad069fef6c1a5593750ade1388b0b9cf8a7d1803ba4ede65a4d88d78c5c50a680897b3cde612b166bb4e367b6033d637,
0xe1a0890daf46b0c39b686b4be2a33e5b4f919c105caae987cce0a6682ee3c1a47706b3a4ec7fc7aae923d41682eba9dd,
0x586e464c33ea556f358e45270a63ba8922725737c10cad0aed7069b6d341abcb0772e211a81262e37c33cbaac41707bf,
0x9eaaae2959c80a9d7f0ea90f5ccf85b13100ee16bd07528cbb92917706219a0f6c87e2ab15f0b94f7ddba886bdebe0d0,
0x47b06eaf09acb88ea0783fe17e850ba7016d91bae47b1ac018ce2611755cdb6ac870475ad8958534a507a1282eca407c,
0x583d16391293e7977ee1a346c7d46a76bfca099725afdf533f150ecfde08756ee58deb0727b5a0ca95b7069b1cd70951,
0x9363346e14085e56673ba32ae132af3600e07f1f3f9284726c742f0354e2be54ae3e35bb361c87a8d0ced4a65c01e0d7,
0x95689f6f86596da68b085bd60e254dd52b721f9743dd84bb00bb008c3d079f826553c99407a59da5a5b0a81d49cce45a,
0xaa39a392ebd3b293c08868b1bb6e31dca10f6d13302cca2ca17170a9b99cbbba4b56da73ca4914537caa67704a8bc794,
0xb41797ca1e04a6dd9f427d51b7dec6e7e6c01669920e36d8559b6287d18ee6deb91c358695db2e562e21a7d6c7b3b702,
0xa42c8a78c4de3ce87a86106ab2878647bf09382fe13031b35b082d9d5e25d74b1f39595f634db625be49785dec158bc8,
0x117a0d6b96101840c732069a2794ec4f2ccb7b91379673eb408fa64624369b5ef0cb442cdee8b70a6c8ab176a6198de9,
0xc50b2f453cbd762aa05349a133e6345ae8041840b428d85e36b72d96ae3291a2341c3d0e9f8675c12ee85915646166c7,
0x38907848d5992d3f7dac45d7479f330368c78a92c4c03a766feb6b983b4b4d2eee4b3af0d21b5db3bc8b1577292e5882,
0xc638626e347b742519c14c417dc31529bd789bc495d99fae5aa5463be3100594886b1229e6bb1ab1c3d3303447dae153,
0xc815cc9fae618b53b391aa0f8d29ac4c75ddaa5b52d604ec32e1e54e2b216e97e57909cba3b2429d523c81173411d66a,
0x406a664dd82b2f860cefaa914ae309c0848241b8c7ad5c08372fdb78be4a979b16b96fb98cec690687bd7feb8b07e4a9,
0x9427e5b78ed5522b247b12c2a9e9088a6e82baa8c6467b45d1921202075e01a685cb5b6e726a0dbfadab5eba3fa8a059,
0xe609de6fca5c668866a46d8316e336c997a101939db0758c4ea2c503d87c0ea3a3abb91db43b4607486d8026331d8100,
0x8623bc6b83a60ad158423b71092a0d3fb83aa6e39b308267e2b49b236d24260b213fb141cfe28262ae5d4bd9ae65ad59,
0xb2916ab65751e49ecceb6dee8c4682c25c3e75472ed5a6c8c5782d478a4b07850c2c327b3fb9487ce08067e9cb6de799,
0x3a6f2f80106f485e612261129f20777e6f47ae63677bd9a90228d6a857bca75410c26f6fef8b80c4782c9c9e585ee73d,
0xf0409ba28c3f659da39451e8ee5b3c932371a1676a0835e03428b8e9ebc07d1ac2b2c798cc18518cce704fb68d3e9f88,
0x4c949da6f0e3cc3f74e1db6ba67d6431cf5508101c0d2b719881efef6bbb8d7862b745e9af413eb58fd9271b986b4a7b,
0x11592d2408745f239fafdfa50da35a1b44524e5ed3e29fdb51afcaed6cc21d34052f9277cd6152abc79a36a760cd0570,
0xdc37270a9e56759b779d41a8cc3be5cfe62beab405ac24ab91d37eb4ae751bb0daea2ad586dfd4167e11771cc5db535d,
0xb68b6fcf15543311dace9e2ba720b6d7888618ebcf09899101e2978b48361d300ed05326df228854c787b578852d7297,
0xbdcc933f206ebe5b849b8655baa60d99bac4b1833585d5ae23707534e3ebba639ba65d2d792ea8dfa14833bdda8fe81e,
0x670e6c0bd203a2219b939f77ecc7b8ad0d103450d6290d13585e6f9493f0c4d7],
[0x11ae494a6e4fda0ca1ae4a02a16b97cc7436567b85e8196d7ed5d719ef6b96b06ee83c8dc46ebd9e625ca43c2f291f3d,
0x5d8037ce9ce9942cc6407ad70cdf26740c3b29af30af6d20c082a83d07c835564f3a61df4bae0f63274a439870cdcd79,
0xe9908db95ded5c4985593f861711473655a33f8d413f45c122ddc44fdebadb7a03982a82a2c851b5a46bf0be4189296f,
0x857fe00bb9aa3211b4eba8dd132ed977ac11acd3c36a29ccace525dadc2055d476365dd3e2557b6423839d21571b8748,
0x035d65abaaefdb5489d9a126037f50eda84eb85823c0db9335bfb6837f0032b8b1076a88537b1bb270ab18c24ec78871,
0x293f2b0de62489538a8b860abe6e3601534d621c6979de7e8ec7a78bb0b3eed4e798b176b4a6cd7c8a118884ae554d7b,
0xac02737a3ca996410b9f01718d8ccd8c417f6e31153fae10aeb6d5da435a767f21e997a96731cdad938274b73849abb7,
0x300a6d3a58a0d15fb2920d2cc64b8e616b1ecdcdd5afbad89c892805ae415daf69b828ee6711a9a16c69319b3c864f59,
0x1be780d6ad6bddd545220b4c5c13dd4447d2c1ab56bb4b9d57afc9c615f069b5d22b810ab275376c4c949f6a7d1c5cc9,
0x257a3f500b4097ac3dafee37c5c271920fb23616573f824b8253194d3c049290cb23e7827b0aa83e653a68128378e62f,
0x56e193443b789e443c9248d81e4d3213b859be1bb42f3c8066da62b9169254aaa5a0663cea3995b86d98057d1fad4404,
0xa869a1a3a0f04de250bca3c4bfd2d6511d762f042ab810112d03b4048605c3becf0f7ca039630694ad9bed868c6f70ba,
0x36e36eaea17298a82e71df788d46537d2e27401fc44605cdbe77052b31bbef65638dac0d10e3231f9eae9fecc530ed4e,
0x56201b8776b037ebd5561035a3776891b4b62b9b796d96883b9f1b6ab899bcb54ca12453b51a90996a35bcd4dc50a83f,
0x1ab81fd5bb820b32da7ddfda6c7252b9b42d631052f0cc29ab30d24d0cb0c3554f944450a67cb37a3b059fe9ed1c5f5a,
0xba748fd7c29be46d9f659e1c1be6e892002d856ce3547722d0e54a31c847904bef0b813d8e82b34e17ab2e144a2db883,
0xcada41a0ad7355634aa9bc398708496227cd53125d557cdd3c71a77ce1bf4326022ca8cd859746bb3741115a815c9b02,
0x21ca942ddebcecc08fe8aadd09ef11c641610f28849b48688deda7d050e7dceb60a8a088ae565f714a2c617fb832dea4,
0x9f341ce324131214c0a1167ed297bde49310f0c518b83ce3373703312ba73c9dec9d55e1ed6949bb3c44c0cb37202782,
0x020f3ef0ddd4be1253ceb9b8b6edc8e414938031ba0812b1a281ddaa498b11aa310122b23663425fca64a304631d2c0e,
0x0f8c63ea91b66f52676bbdb8c3d1456da5a3cfc3b5d2653b350d44df8854bf5b4aecedf0008b21232fcf925945bf2955,
0x284bb8985f5e52ca41e16040b14f81038cd711d58b9129219a69d60c43879ad5bfaa1632d06110eac9a2b63f7c4c3abe,
0x7bc5a2ab3052173178747039d605663c958383ea627b215ec6d6ec13acec697e87286f1538a15ab047bc382d745b4270,
0x8553949eef00243f6764d9e0d18baddd4c0dea2d02b1846fbc5c9a80b8b5786a869328ec6022bc99b84609e8ce122004,
0x8caee86eb5c5b76a455b2232529485153cac8f553679341d32df5a43dfa6079a574519c1c8efd4176d25a6bb2000b482,
0x6687ee50d03307b486d0757380691fd5701818ed3ca17033aa612abc5f511bc986880e9142c5ab4f08a55b1601b3db6f,
0x0d0808d65f7d6d08a20d9ac3327dea89057637785b0593726abbe8cc4749b729774cdd6d3b86b76c512f7ae8ae758295,
0xd2cd49ca9da22c1a4c261f4966434e785b628f6a656504c09f045cdbe801e7e667c43a63d2692dcc0405e98c74c99a70,
0xac1157aab0c702c0b084a878839641bcb978d539e43036be998d45561aa47c38172a75b6ad2c3dd67f94262e54dc2413,
0x5bef1827261b93291de7a17746450fa275cb388b8495c95064de96d8e2a0b57fccb7298c9d0c0fd35aed433aef193e31,
0x3b7147a6e17288ee22a763e8a6689c38734719c3725e15aa5c7d8320ad7573e0c7a569da222bcf59c5b100599c4c25dd,
0xcb594e14ae11e74b0439977ba71141c98feb19011c7e5c69aacad0ad088746c615da2cbf5d699724b70678829104249a,
0xbac284e8ec77b366878e8306c89403751f5ef07a9539e5b708cb473bc8ba94bc9c37820a4548b76a32165ae8a6d3a528,
0x8becdf8760216b4f45c546657f0722b7c6bfcc1229d92fb5be1560b317a0ae9b80a1cd1eeeb23da17fda316aa5bc57c3,
0xc92caa66e02f58e2945be0ec592331d9696d19cccf0eabeb59c9122095cb5eca2f50c120cd06acc996e01eb492df8ab4,
0x9d8981d9b36948a9d290d0457994e78c75539000cbe374aa395bda93399cbb50998eb03689648d1d2a97eaa6848e66ce,
0x656c951249c4cd553c24c289e54d1bdf8748d501e1a5d1da6415c2d011599befdf5389eca9dc5fbb58246559305842a1,
0xb0383304a1e8dde3896c292ed465199241d69b949cbecca451dfbdab90456c26a4385eafef9769e22150089b6c93db1a,
0xdb5d834398778b775fe1315ca87ebc2c49eb35591e19d251476ac4d9da1d8976d04e35b01fdf7d0f307f65dcbd545eda,
0x3de84297d5ad07edac1367cf711201f0e32a5deda8b3d0cd0dd2421b84075ee7464a85cbdadbda302cb4a309465ae3c9,
0x9931596430ed79c2ddd643ef1767ab2c45d9c81019cb6c7559b9d11c783fbdb41c60249bce25e7563f4bebe6819da623,
0x4941c59d0919c310c63777c0455faf0e445805020d2b61be5779cc32426033ef],
  ]

/-- Full $\mathbb{F}_{241}$ Jacobian verification for $\mathsf{K} = 12$. -/
theorem cert12_ok : verifyCertSlice cert12 cert12.PTree 0 = true := by decide

/-- Verification certificate data for $\mathsf{K} = 14$ over $\mathbb{F}_{241}$. -/
@[expose] def cert14 : CertData :=
  mkCertData 14 6 144 1
    [0x63be35c8e712a9dceb86bd20bf00, 0x08b722491c7b36ddf02fba710014,
    0xb95c3be68d200f5a11d4c3004e35, 0xe6ed80bfaad114832e5500a877a2,
    0x8f3a21b4a35ed5c88700c2998c8b, 0xb4b33ed528d79229004cdbd6cd80,
    0x45c8d752995c0b0086cd602f1aa1, 0xe2792c3ba67d0080ef5ac184634e,
    0xdb562d903f00ea214423ce2598d7, 0x605fca21007403ae45788712793c,
    0x1134b3005ee508d762796c4b966d, 0x3e150058e72209bccba67db0df8a,
    0xa700e2895c7b06cd806f0a517463, 0x00dccb464d801fca010443aee508]
  [
[0x9905e027729acfaba9dfc41bd79aad10dc7b87a1ecaf2052eb11a111510fef6fe1e5e76a6c44aa92cd0583df8f63c926,
0x989e1ad1ec0677a8b259d084ab40c7dca8742b0c1eab117213a7bad5bee69a58064e0abfd931d67ac6c6db95d660dac5,
0xa8c198a73c23b6cd7e9a544324e8628a8c0e27aeba13b1c5914c5d8bc5a21089c4185ca38d6974910dc61bcee096b7b3],
[0x79d25cd69f309d2c306652d380d248a7c70fa172545c5f4b94ee5f3fb2637a6c68eeba82a6a620cf007166bb7fc5ba47,
0x04252ea6a29cbb668f471d9d0e33ec6335698ce0c6efe72f9768da2daabd0f1360a4537725dad91856a9779729e96e44,
0x76054d4133c0ae5bce8e05367b8d0fb250bd11b54c5e7d7b1e2a383bcf128701bcbd4837b53dbe6465b7327a6fbd3637],
[0x9d05b3326b1471f0bcd43859d470cfee65979d6ac35f311f75990ea3c68c78930011df0b647f187189757a617fd6abc3,
0x8d928bd6bdeb94e0b4e8267b4078dbec9635b4dd8241f02b2263ac25353a64a5afdc56b35411561f861e001e7c47b168,
0x3e991fdbe68965ac6aab675bac14e6aa5304c5cc8e9dc2a91aec510c6190e6a5369d4cdba08011212e7bd1915dad3329],
[0x9344948d19d6aaad4fa4be20d9b97cec8f04be784d9cd14fb2ac997dddcb989e368dc85b42c5be81659da362406b7292,
0xe87f1fdac2ec14b2c741303729653ea252e71ed30a5cf030500f1de85aa0550312a216372c40b5411174aeebbf0acb33,
0xeed801e962d298468fae9745ab35af5edbc661473eb3cd53219a33124f8fbd1fc141460cee34a940bfba89336310a197],
[0x212226225325ac4bd8eb0e3db3e0459a82904493b827aedceb1c9f4f9d1620a78905276a8389eab4536d53e0c51e7ae6,
0xa8b22ea508e3ebe651c0460a0e323740425e05eaea8c4ba4434fa16fb61ad90565b73cba8bdd5ce558da948dd8b71636,
0x532e6d81deb2354c5fa798423877a4a48a4850750ebe352830667b36b2488646ac153fbe086103ef7b0dba4925dc4a2e],
[0xbc5043e23be77dde9b4a4233e40b75915eae2a987192a486bea1e080e527c5aac21dbc38ee3fe02ca7ab248826c24738,
0x834e2fe3afb8b4be1b6e2d8c56b4475d4ddf6cea6457e9ba143488cb1d7653c28fc942de454554e894b5bb3fa7632299,
0x1fce6fe520bca2c181bbecd1686fb92c99cf0f3a827a26bf725aa88d0ddc00616f147e73d9c087e55014a226c0779f5c],
[0x2f6a10cda269563ebe666a7e0314312f4f38018e851bcf19dcd2d50161a47c896c6ec495b114edbce4c7e53eea7f1609,
0xb887ef45062c20d935838a5115ac0cdb5845c78b08d62ae98a0a015122e25d982241d5de3344ef22a5899638d1763e0b,
0x0d8fa340dc66b0b8220d5e43315402ab65daaa14380bb2d02a2e89b7795e316a9d4aeab665a40e72625c7f57a28bca9a],
[0x8eb4ac8bab0f2766a07a570269bf5a124f77d3d21b7432099ebf5e8d0e0034a2d2aa03a07c6b16e397b7e781d1258598,
0x47c545ec39a486bd7e05e76f00d98abe3e86c8350181bb20377ed0badb5b756e0b1d95140bace2bdef831af015600bd0,
0xcc9f6147854d497935019be34c7180a8bc87c7bc391a3bad6b6407b42d13c68c50de08197d6d683149cd77b5b182b74d],
[0x606a7872cf61e24a17147057c12f5c528ccaa163130b83038fc59859e9835b99ef603ad47e7fba22c038795c4d52b99c,
0xf0326556051f520b1458ca4e1be4abed5a351da7498c2359011ae5a43d83b14b87be812e2209010fb15d36e930e4aa19,
0x1e93cc333c78c6b633928e390180c5e676bd348189b8b919edb3a2898375aa23dbbf7f6ac38c126913e92b4233ec7e0e],
[0x257919b4b4642d61cf0d379ced3bc364e160870814ec8c376db517325d42ebde7d3b2742235f20803b10bf0b637a5311,
0x4d36d3b10b3f34583921d12b34b4e4d3e0a3478836cf2cef83b99060666617219a6e5b467da62a040ab8e0a7a3c36583,
0xe8684654bfe6313b451004ae4b8988b9ed9a80ee04ca32048cc3cab4670ca8241928ee1eee2ee36deb53ca70c294c0b8],
[0xede292283245a065b2acef5ca2a685ba352fc944c58782790e761885c60a75080e19d98b5103713e77ed2519baab165f,
0x4f38acdd26b46b72d3e8433ab95943e5a1611abf07ea4950df65d775cb34dfee1fe4e18cc6765b33ca2f9872991b4a5b,
0x4c490ce3a682b6a33c1fc986a88c205b8fe2b94fbca2b154e1547fc6f0867cd2a60f836876594957b74083929c2e5730],
[0x2b6115a497a21cc721e9be27a9253fe5112c97805863cd26aeac866eba2f1fc69a6362cace1aa545556e4f172f39ccca,
0x9aa840bda7105f19a3c96f284f90b2d8aa90853769191e83b333b872dc634d3c1ee0c242d843203895361b2aa3c31b7e,
0xb560e36b9a8f1ce474c297964b18330d0c9a43860cb776e5a18f9c4f357d15a121ec1718337234ecc629462db7948e58],
[0x912db4db319d1dead8176bc539c0166ce507a566a01557d3d0098d22aa0ad0aab01a7996af7038091e68670553b46733,
0x90da7203dfaee835ee126a89432b44a950e8ce3ca809d6e2648b90378b6d977e377a2ab67d388403384c963143d16221,
0xbcdd98940a7d7da2978f00b1d39bc8166fd6a593c2baad704d12337e5f8ea676e0327e9971c7101865d90888909d3345],
[0xce108e0693a2bf4cafa2aca01e356a9b969fe9167f67c0d08e0f85daed62407e2eb7e0653863efbedbb1ec014bbfefea,
0xe10c9d1053796c86861b471fb3f0a1616e9de8076dae31b6e2ac6e2a6dd22ed9521b64e3b82c02e954952e2e0124cab4,
0xc9d69d597a24a4e679dd3d03e5e6d76b43747200d4da1c39deb0a157d1ae091ff03a024952e82764ee74949dcdca285c],
[0x90cd5a4171e482e8b38acc41b5c3edd8a6781c62324c5863666e38c1e83738bfcf754fdb0ea30eb7b42d2907b4a40e46,
0x395577b74106a88a9bc378d1d1f001bf992c946111d8bba99ab4a5ac2f50442e62dcde3ec4de64ac3d4cdd99bbd0021a,
0x7bee2b13be804f51bd8b3459e9b23ed050c414a77c61a042ab45ee2903616b411a34381f478131af557763b417b7e91e],
[0xa0a832a13d504a793f4409e052cea8e07c47ef93de21520a4b26dd08a52814555aef043325accdabe2aa0033bd242567,
0x932738757ceea784cc1eb4750a4b223c911b4e44d96287890311062b2b31db61b4c0e08b5029d56e74e521658a6557ec,
0x27191c046edea272beb4036972c30fa9ca94d46a2bb87b9fa352201618184c41831e49809b492094ad25221233642ac6],
[0x07efc952c667606837475eaad26c7211df1b06e97f85e9c80180dc281e998b6801dfce5f9bd159cac214c7ac62178d76,
0x7f44c87d19bf156411be8e11158da06d4a31386b8a4da09ad33bbbc66b0ba2199dc636af009c7ad81fe4bf05bc4ac713,
0xc7123a10a8b02139b7ce501b70cb9843136719ac4c3a3fb36a7998db878ba66e72255d5ebf93a99da736dbde36ef6da7],
[0xe1d0e984da0998780f83805339b92080bb1a474c41b88c1356ea9344a2532c4cc8c25a68bab0e4a32c0aa4510c84b0b3,
0xb08931786bd4382178a178571878bdead35d49b4bed6bd954301562600729a99d50322e90ab51f644c12dc915fa240d3,
0x54985933b927dfd7774f4fe1e68d8fd1ab043205365236eb0e16120fdb4717c838a453ded787b816b608da1ca173dd41],
[0xee371ce13d464aa9d06136b0a7634c6f2f81102b7f02320a928aadb22910a23455e1916c28cb91d9d1d5a95283c3c264,
0x0f01c25c6d215ebe657f84255f797567696c96682f12c23e3b90171d50dfbae9ad6d63b22b458fc571d6832d75d769de,
0x8188376521d7eeab503092948625dd5d96a9c9a17a59a350954e1acef05ba81a26756bb2035104a70667cce38c60ba4e],
[0x258adf4512068256cb58ac95804880be4bede82c4e0ba54cd25d723b713634a0eef0478112797c4cc0a0287e9b61ecbf,
0x7e9268960441c524972fe42b688c8627c84d57e3aa4e3dca3b7799a978d2857d1a251640059f1b3b878d276bea44d040,
0x3bef86898db5278b75a9bc6b9c6306d31acc0b6a222459e51743ae74efd175217068ccb1a676394db454300a897bb470],
[0xdca17c4e82d36ed953e4d2c5bb8c520a5d144b3744677328456084e30f13051bbde22a0ac8d1e19f13475824ae6b8c47,
0x2295281fbf4e6be68610a50d84913d439cc9705e21c02124a3915f6ed1c39aa269a6b8dc914b065786e46b2e93203ee7,
0x7918499ce48938054b3c69071050c9d97b3b441ae5917d96a8a27568a33b7a458b227e2482794b8b248f210657ebce8b],
[0x1a1e344581a5cf703e8cade810d4bedb80562dad33c70f177feca25943bbc94c8a5739405801d917c2a3129809b2131b,
0x8c24af56a5ca0f2a8895e4103d4574a22fd6877f063a03634e710c0cb11fec94df0d738ea206a76e5daa0f5811b37819,
0xb224a7d32e95e7af09ee090499af031f28563e06aed02e0d54755d56648119a7b0d07157bd582f74d83eec02024f5314],
[0xd2126436acc32b08dfa6369fa2e6c014ceb3c0c0bf9396a3c5010133ebe599b34193828d8b44c2c25b1d7bb439368348,
0x69ca38306e00650c4eb13a45c7214b549b5933144fd3b04c24386d9f8d69028387957a93d691dc30578ea4b811e210c0,
0xcc56652a5eb7c0062d7f6336820faf73dc247e4e33b6278834228b1b57c3eb5eb6c0d7e7d72ea93d5757a0c12236b3f0],
[0xe706330d79127b3d0084ccc000ebd951166a5b9ca64c9e86370d4bd45ca75f294d5813e61814cb3b678180adad830aa6,
0xed1f72bb017e55243477d6b6a6c36bc00c5f3eb8db48324401cd1f2347d9bacb37e22d5b379f3158b9f0b1c24977d219,
0xa061d7709f757e3774a04f4c6d00a32516b67a343d889c94ae1b61cd7cafee4c7d40a50f87691b46dc2751b3c3419a94],
[0x2f12d948ac5ccf721071e176cfcba817b8d84691d1714d3c4020efb9392fa4132e584ea86f0420eca55164b71b9379e5,
0xbf0b9f73ac2a64e7017e16ef771a3274371d929341b09b661e0e0b7541c574376ead16018174449f00c6c245016e0b0c,
0x6d8b45670733ec01e5670fbe4a1e61bbaa1781ae15e7875a2dd9c0ab98df516c459fe1c618d14a6108d60a06e1758f31],
[0xdd384f3f539c2e3f4ee48499b862ecb8a90fa37334c6cb715f71351222658d57806401ac8310541b57893b9c445c5078,
0x2abb3d10b28c8291572964dfa77d52165150b917df9d83755a380696887068811ce14a126c4d24e92747cbc30bd9dbe5,
0x1435738e7103c4108460eba1a362c866893b6c5fced1547c4230a119c99866d80425da324c62918e15dda105b1486202],
[0x6f8b27c2e3ab296aba3f449d0848e932eddb3f953bc9ee653b3c1f297ceeb8a2a4b22f60363f79e30f704e5f2c4a8e0e,
0xd66c4e88ad72ac408fc47b49375f683c8bb8d3c4bae1ce3a00ee37478ee0399b7f8d5daa3cae373c8937905de5647b3e,
0xcca961a1be630d716e133eea84d31048957cab899aef1e8102e09a637fcd227e01355b86ced2e1f0e457ec190da2c98e],
[0x1e6b78cee710c7b34f8f754e40df51690aa9149fd64a7cec704570bf54dc76641ddf08a401618dda2a96df76d4caeec1,
0x340c569a9304eb0dd5dfca2a448a710f4480028285bc7346218a9e77567c0b5529833322420b731bb8578cae3f248f93,
0xa52d9c3e821ac86d6630bb27d6cebe853ba488a58b4ff029d8b5557e7375533d48d7df238a6a90517eb8634518d1ae9f],
[0x086b7cd7a4b67e1d1bc5dd8fcec393733c2e779be796ac4ea44d5c449768dbe1d3e81b8d66a343d2c8c000084a3deecc,
0x94df4fb018909c2762d2703f7b376b66a5555a3a49555e741e23cf3dc6a24b1f8e1f9eddb7db20a830295c2211dfe3b9,
0x2f74d34997b77daf7589116e79a89b03f025273b8c7bccd921d49c876daa27bef0d522f00369c04be1383827aed7092a],
[0x36c0856fab1d45a394cc6fa13b10791ea1a4cd2e4a460d6bc8cd9d759694139765cf001c11884f4432497a8890766e2d,
0x45ac3f9ea561422e1008ab91a450e69792e1c6675fe2d55b0d403a9133a421c97613326759c13b307dca0b7f4457b510,
0x3f120918f04713e01f1d35c53665248751312000e85ec95c1b8776969e93ce111e172d18d7a132a6b9094eb966a089bd],
[0x7a321023525ed09042840599746b33552eea505ae240c48709c2842a4136c29c080fb118b963d0ce667cd2bfb82b3067,
0x6b0a4f5c0e8977d4ad66722faf365b4784cf3574262a2f2ac805247daf9b139314448c296d5cd76b14309a0b19d49d63,
0xaab34d4118cd8a98925e91511d8359b1e32c0591260ad4bbbee33b33df6ce3734f4c958400bb472233e60f148b8b013b],
[0x612487ac93c18c9158792c0a71b49c7d05e961796756bc7faa002a7dca826f6503e565bf44aba331a388b04208bd0648,
0xe23ca5e00a13872fb15dbe2c8427081c2315e55cad8d273067452b52e89dc43cb62cd1462b442ad3351919a983a4ef9d,
0x79de3c926a633b9a81d756c23b3ecd7ad4848585548b560fe2e129ae037ee3b82f66d2bfba318953c3b78153b5ea4422],
[0x3caf0a223eae0a1bcde5d8bb620f1708e01215d2c76759894b8770471b5be9c7b106ca69128bd729719cc44b054d0191,
0xe4dc2284b72ba3de40704e97a6aa520ca3a347220e17ae117e3ad4950dce8adf19bb0a4fe186c4908038663e46bcb7b4,
0xeb5dd51aea7588aa56828c6233b4d0745402c3e8e36d7e4f7798d761770a98053a9cbedd982ae2c18e8bbd6f0f3b9f9e],
[0x307f9e759014d2ef1e6471de546ae54018a2d9a0f07a9fa211709c98afa18b5515b4c96cde48e29c815f4a4a7ec63acd,
0x2a15099b1be37c36b07a422a2a09919b003a32c4346773dd88bf1d734de3616a837d544f3b68236899a02805cf108018,
0x6b3fad227a56d037b104dfcf6a66db3ad611d588abe6381ea092687212d60e532db83d4a56a2a79e20ddae78847faa7d],
[0x86ea4cad100a833edfe6e5ce588365c9d5e781d7285cc0d46fe1754b3abdd3cb75ccc0bd0c0e502c803a8bab9450ad1c,
0x4c9735489d020dc403da219655523079453798ac6aac2f936084cac882144d703a7b3bd311e59d55955425d58c8316b9,
0xc71b383675444b7023f0670a4b039ea85e0bb8d98f0b45632f90cd1308275aa85e42222761d3b05445eed9289d1fd220],
[0x2b3c31ec611f2c250fa1510c46e3e0bb1a4116b604e41c1ad0536ca226098db0060882ee0dac47aa617c193614657d05,
0xef4d59d7d4aa48695b025144905b156aec1fe842490d6179b8ddbae97537edec3f869f57da26a77523cca29123b5800c,
0xd7b523da7f763ecc7c3c558022b333370394dededc83a8cf6eca8ed34e75327354ee8f0b30890bb42dd60d1034d3e7c2],
[0x5556e2aebd5a17991da863206833da1649685fd4284e94deef692cc352e811606e132a88e19ca4182863376ebd405ca9,
0x6858b0e362ee5f195f57e90c20a166802a6a6cc97b5c0719c5cf4fb0b25580746e255eee4c6195124b31df736d5a697d,
0x335979550a8a77cf113688da980258cd991e1dd754e25446b19a985f41100ec9b3dc51817d208e19e1c0319f57c3d2c1],
[0xb0acc340ad96d9d62938931c2b64cde0e776919303722cafd56da2144fb77658263b5c3a531bec730968d0764a2d2223,
0xc81bb8194ea5a636937237e84bbbb97ecc9cc833953127496554ea6eca358fbf3663c1981976847d4d9636349c77d3b7,
0xa066e7eb505332e607cdbd75313184b5274c9463df31793d5d32a8852058c1b7696b5789d1784a8ed14288199ec0808b],
[0xdde365cb1d5bb46fc25092e10617d3099d5724065a4943d04c55cfa6ec87803de392336ea43d242f1dda4f53a8e5964e,
0xb58952087f59ad728831ba9dad4d4624037fd3e03d218326947d4b03db1a6b1fe3ed80b9bc077876d84d56c84c0f604a,
0x5913b1ecbf0705b25b6e6e8c8add837e93ef31070a9e0ebcdf6e7e8a344a0ee6b23c199f6227487d5294202c60acbbb2],
[0x5063b8453c3eec86e10fdf26299a2ce4c93e94843773696438bf32b7a9719f5a23a8ced34586bd006446c7461f8cb9eb,
0x97a92ce3187f938d85ad88cad58c9c48efc9c4e0a26d666a3d9964d09c78de154b2e65db38d975ed51a6d150c02ddede,
0x6b1077cc87e7deaa994d33278e86af74a46dece2c78e67141e2e5c38c3879e7d506527bd750a6dcac3706fd6bc9d04b6],
[0x38967a24c2caefe1eee15d5a064e7e0545827061d09f9b4fbc0d5b52807fbd32a0bf686d5150adbd2c435d3d5609a71a,
0xd46c5c1b412f168b46ceb0892076169d52df5952cc0118e2039d21b0d8a7790a0bb15722dc7d00135dbab7027fe5b360,
0x7f72dd3a0e0fa52a9f2a35c3ec56ef889e1664d1210547e3e1111b27522b7ebd640d05d25b8adf987cba6d2a8c63b1b4],
[0x9d025283d9c04312521924419e2d77a13cc6c670c673de1899142dc94a4fb432a54636156566b2baddef29ce973f996a,
0x5a1c664981e01587908718437c807775d214e98fa10952a51a6250e76f87d646019bba7d2dc06ee07c56433f47060367,
0x44ac6f5e0ec55bc3248c45c60da59a85acf09e05c7a738d5cd407c7a4cd9a12e53a46d0e107652c74008031767b64997],
[0x2b4498c46268e468ef95990aef9744336fec125a9d3d766dc5ce3a49534ae41e1fdb520a2f220d01082bddb2dc60efcb,
0x527c120e0702bfde2c6de1b1e06b6ead2f61c0d29e30135d0fab1146c9d05938c73194e9e176af821e96d7ac8ecad7c5,
0x5293a74b48a3aa0a980114e6dba504a3c2ef356bc70cd55bd7e03a5619d881cfa55bd2bee629a46a00b905bb37b8dd91],
[0xa5074068a9ae6c5258deea654d1e5592d2ec058f473ee3e6e513df4c56800ce9bc08c5c6557d60506d59acf047cdb9d2,
0xe681916257071326c2d8c28e2b5d984d9511e0bbc66b8a2464afe36db18c7fa049484b2e5f9f7f3c7e319aece9d849e2,
0x5c97e28d7919724872915583df78567fbc996c7da79c61dd936fccbcd626075b93eae41b56ee4f1465571dcc521b0273],
[0xd94c21cf3369da4f2bc8ec1733ea63c1e5c47ecc1b6e465acf459a68bd04e476491da456eaef4c66d280a09a97335a31,
0xca7d2cbe33871ae578814e7636a1038747bd74164d6686c80faa4409c40264d889b5650d4cc05a755c273178ca3b260b,
0xda8bb094b5c02e8996987711b6b62f502045b49c3409646f732ae217339ae283056b72e5ccd8381080659c37b45080ad],
[0x238a9a9ca0c364444bd296402354d22d270776df1cb0c62650e0b4e1e92ae28e9c6d46715839b0342d9827e366503f8b,
0x7fc76c0d056d70962c505921d103dd7c426a79c3e141c7db98842c851441dd54c8de5f737960340183c0ab59c94964de,
0x691d6f690f11ed638fd676b35bd706d9961049ba46bf7c2295cc9c19a6895d1b939665d829db31125ab00d6751d3d755],
[0x65745994a2834c33dd8eed664cba01ca54d35f72c901a50f3904a9670597ae7f7a77271fd599147797a873899621e2c6,
0xb78d461086d4d8eb118f427ad063af5eedde07e164cea78d6886d230c3ebb235272aa514b3b8bd50d9ded07243805adc,
0x9cd766790ed0da959a7b2ca42543d60d277c471d6848002409b08665cfdcd6066099a6d73c3ec54e8451517ba5ea295f],
[0x7ac7975a3ce663bec0b40da839241727dace3d5663a68c284e13ed0d4c5101bb301c0e390d6776919ab5be86c723668b,
0x337b6c46cb9be30c833aa6d237a1eeb788aee29f63a3b9cda4ef69304d3c033776c6505a0bbca4d7534cb37daa53dc8d,
0x99df0d86d087b10bd6568e04477a9c101c22c4b9a89e0821eaeb54172febd44cc3665c0e512872cd2a6ba5b8301c7894],
[0x4715b323b6d4968e04654827edbd84f030706bc6c6b843ba27963c8fb35f87b4489d5e55b8e1762e131d5fdf0ec977c1,
0x3827bfc66cd72d757dc9daa9ba17e55135748436519b9e1682cb2b9396a6200e4468217c08c083b7d7cce46f68df269a,
0x8399640b49c54d6712cf8cee25b8490918631fdb428272eed7c62581d0ab518a85d46f752be612c24d4b1673c49a0169],
[0x418993c92d9e79bc2a3626ec5d285ba69c5b11eabd33c278418e7a88a0947d50b60093e5c29b5431e870cad894ca7658,
0x809bab532e5444e08618a41c9bc96429a7a925ed15f086502a830859547e648467dc7f105b8b03198e1e115e9dd67eb8,
0x240d8802e4ca885d32b0df0062206583cc95d1d0697a921eeae6676d49356559eb1a336cc62337bccd9e44216e30c136],
[0x285e9ab1d5578a37363f3743deedc3232164a4da1f5da838d314dede952b45ac4e02e332bf34a09d056fa30c86a4f0c6,
0x9635b62d27a974d40e042dee21280ee2b1dc0317724697e2a8b77bdc4731b95dae347f9ab158a036dcef80ab361b2ab9,
0x67b3208b4e23602e7f7d42aec94f3d9f6653b707842d186e4ebd349d089f0635678d007279c955eab1e7290c69accd6c],
[0xa2ea9c5a4d3eca0fc085097d66617bd56b96920708979e1e5b02eab22c7123c2d71c67344e590d6bc631acf0082eb45b,
0x501f8b9acea3442d08d851920507d66397637d339fed230b59efb719c9c1ef29450b8152a43289d5905610eeab5af002,
0x385dc93d1f870edfa3d3de4a2771dc03918e9a969278debc85c719b4d1a973940d1935b1a134cdeb905f65615aeab00d],
[0x429cb6614ae6bbaf496b8686dcb7ba11071a536038760c89e3aa11ed1d64307cd9dedf5922d25836cbb62b2d6cc47302,
0x3a08ef8b8a057b41ca1d2410de10d36e581219a926867c8c2469ccbe376f7a4e5b93924ba1d77c921c098112d4e921b8,
0xb8122da9b5a3071581bf95b192b87b29b798c4a0c0a6c0927762da99277f5a9e878ccfab989fb74a02663c053f98a232],
[0xbc1c80b1e1b0705e5fa8aa8a13de784239aacc9e6a92067671a586025ecba2139b66686a4f93bb7392a138663637e8a3,
0x2a88c840b47732291988839621b90cda1bd5ebabbb473f9861066686308c30c85429c5508044a34972e02ada35c38a83,
0xac7ece395873d7ac59b7287bbaaf572dc8c50939a31b99c242b3ed1f5c8142991ecd837c8758d30ddd18274a95d3ccd7],
[0xa1454b23bae1edc4e9b8d47382b0b10103de67e2a40184e09d1ec19cde27620707860e42b6bc5c8570ecd3477abe2ac6,
0x415554c6af4506e0ede253997c7b3df065bc2fc731b907730de6472537c879bc2fa99d75ac90732572080e4f9a42d9aa,
0x4bc14cc5616064860323cbd543dcd35618150feb004990896b04187bac3955d5e37325722ef01a4dd379c8457420ed2c],
[0x183034912e4228645a7b537a48537bab1d97740e9b025ee983438028c03990bdee1ddc41b131dfa06fe8856853689f66,
0xd13b6a9783e644810f7b9556c58b929a51ed39a0bf94824016015db8df3c4824d6ce4041c47a24c59b94e91e9154b50b,
0xd0be6ee3aa2304414cd8a7e352c5beaecc97e3d347809db48b0f0a4dd877eb66bd07d81de8b0696e5f8ccc4915073414],
[0x7a2fca9b33320ae6d0cb80c10e1f048759611bd7d5df43369d782348e4e7e48d7232493ad92b36df19b26fef915eee8a,
0x4501c0009fce4def6ce0cf9b26102bbb19be43e4ae092813202c5e06316eaedf725a360882c4b32e220e5f1b0145eb68,
0xdf048c23568e4b3a318fc47a7a9e504ba0882e595cade7becd30736ae71645f086c916a1e891b435a4debb764e6a8ce9],
[0xdfeada8f3ebc37cb6133dc61ef18accfadb8c4014f3ac1d81242d5c3c3792869bf8b0f98755bd7752e84c24737c97dd2,
0x9f2f1bd493ad39065c39a9258e8fcf6f22ed4fead32f8b1b0ceb6e79b1afc26fb7b71dc8169bdde3b08d453d3f9a670b,
0xc608451dbca8603fbd3e108294a74bf091151cb44d2939e5932673ec4a4646a6a6d10fd8cf0f970f98ca15b80339da0a],
[0x165face011a001a697417aaf8d941d363da6ef0b3d682442ade9c4869dd79163eb9e5c869c05d36e76e46485c877d2eb,
0xdb0e30ed1aef946b252786e97817a57826e8d0321aaa02c967c7bc7b6657597fe5a1ce044b810e107008814cc6699ea7,
0x07b059acd05a7f789c16d228968baf70e6e80b0d0088128ff0ba243741bb97a2e89b692e81e6e75b5cd5d5a33f068388],
[0x2feba40c9bb8e9a2634d041275ce019cced176bf370a12aaacbeb6c4726e154fd9e5e74a9bb10de209d7134e7b0b2f04,
0xd689b71482487726c2b746508233ed08e675d61648ac075d1e1b6bd65db05cc563bd2b0ab48d322aa525084ad88d655b,
0xe41a7ebb9fb8269842a57d9a24c61b0d373dbd7da0d397ca4e4754573232334ddcba7aa9ce60ba124ad2e3c1e21e0374],
[0xd6566711a236d5ce05db051dd66417a106756169543d641ad6e66ebb2c3a97d2a23b77728cc0e27f25775a27e4cfaf01,
0xce85e322e1bbe34ec9ba8ea29f515f5a69c6af201406dde3b8dfc957743f978d56c9397a906725544961deb87ba9a734,
0x7036eddbdc75be436d85025100a52d89db8cbd2d354a76bd502ebd3c4bba979c8a343c13c260b17a441696dad20e6731],
[0x89e083eb5d6eeb6bdb2286c59f5965136fca52b6267b2dd511b9bf10af4abf6e526a1141eb4c90306b4737571094b790,
0x1a3e6188360d7acf08c62095d3de3ac68c059edfeb224167b250ee5f15391870568aadde4c608c4a6c15d0357d81b0c4,
0x8eadb99d699a890d03e2e06de8bb21490747e7e23b3b65e585959cbdbdcd3dd60254a14e7e9fd9ea0c1e797212ab4d52],
[0xe96c709bebcf45cc791b9037b890ecd640c4350d625389124b0ab6da83789aa4a94ad04a781d707fd0d74e341c002567,
0x45219b374a6b7a55dd53e200a5df754273e8bde808b92644e7be729ac1403583485d49569a941b22d981e92ddc52b29d,
0x5fbc51355e5a040ae8e81035893072e5c8c636bb298fbcaae2d15e83acb40d1b833e6e8017b7c68629a9679960188c23],
[0xa74874301b0424659852c229cb4bb6a4d7371d2a6abe6ad215d1babc5739ba2da4a2908316095c2809659d843f13188e,
0x950fd0a79c26889064336db99c0a8669e0ed75a68a202e32bfb9712e55dbf007b25175ac37ec2fcf8604940ae8dbaa0e,
0xe5e4d8d7a9c3c9a9e5063fa46b43850a0e6cc1025571c96aa07a1a030121d41f97ecc27f959d6056731e020f09499b35],
[0xc91e11c39a3789971e9add348d55ed903e16c3e28c306a736630cb2670652568c6ca2b2118ae89e485d8a8bb8a545640,
0x6a55b0724438f0090de58ec827094ca3ee31cea46facde8dca0c55c9933c5e627c4b455e7bbece2a138a34eda6ce6b8e,
0x2b5ae5e5258b6d1adf59c247296c6a95330bba401db34f6e9e9e802116580b9268ac5a554c4f59ef049dbc044d912e36],
[0xd32a89328019aee7c359145136b46512c2e2cb6261e3da2e28c1468c25916c0fdbc86fe44e643db92fa566ac64c2da70,
0x777e04893ec2d7572e52170c2db2b2db130f136a3265308ed87744b2967372244fd4c01daf1215e98069634d558e3bc6,
0xa0989fdb6e6e4f55cf14c5b3436f5830726e5e81994aa4b4b25ca1767fe75c5c2d5ac43e32331a331bef7605bc6872f0],
[0x15d2c5e30aeb799491c6248b96d0ce5e703ab76825a48056d379d91a839d0674452fe6646dc8a2a9628f9f9dd07f8044,
0x7959b076ebba25e3e71439579620434b29e04cb4dce3c073900d7e733c8118dd63b89d0245adc95d3c9d47425b29247b,
0x215f4c3d1ad92e90d3e5f0af2f03cc2c58638c4a329b151f1318e02474c1bf59da540d5bed919d61d2b3d818b034802e],
[0x91548a81444b3c773b8fe3aecfa272bbc01eb653ca825e19bc28b16e559fb2052092e77c7c39cf1e7165c3106f2b1e54,
0x0f9b9db275a574ad7a31019a0b2da9efa4c345632e9646aaa010e550b43bb24f83bf9f7672756707a1e95e94604db7d9,
0xd71e2f03b23f13934fa1ea1c37d7473f9c3fe9ee02f08f041d5a1b7272922e58d1de75ebedb89f3fbb21685ca0b58882],
[0xebb10b2c1910467cc092b30f93d75545d34b0e625fbe9a9beca88b191a35918b617f100c362211d038a2bd666d24292d,
0x60c63e0ecaa1365be0ade476e530844c2fd75083a809eac5411b3d1b55ba5b03c07d10c69e0b076d00ec173c18b3e7f0,
0x7a0396e0878c475fdb0d88573af027766f1133489293ea1fe21342e97e2610113e7940d795eac3078394df782677d021],
[0xbd0b76c9224526cd27eac947564962210e4b51ac52178277de37d8aa44d78c5a77ce0feb70454568d2954a78531f9cd8,
0x33997a8dbc3cb8222713ba43cab090e53bcb3d8e6c3be7247a5879de3400289859999bb16475d1a789068d40c9b9d94a,
0x211785e503e6540d6a8b0de96d98b47371170757aa23358c01521d718080aec9cf9421c3534dac92ae712f2f5fa67f4e],
[0x3c702a55899c7183e6dc8ac080d4b1291b0eb5b11cb162527e9271e526eae6e71cd66b95235e4569bf6d27ba0c1c0fc9,
0x7db9a893a01a2b78260593e816ebd234956ceee1c47c39d88a11888b7add4581962d6edd4b62047871cf7a83632e0409,
0x4d34bfb2d3143e8cd31b870fc79fd72e36116728a31953c00e1a16e6d426642f46e891b92ce3947c1c3054cc7e806218],
[0x9c545b237626304a3eaeca263844df04828e999b42057b1a064a8aa7351570b4bd09bfd707180113331d562d322c2b95,
0x992b1582012be43b8cd5b050a8c23a4a2468de5558b3ac58a50e52c4d51d393211cc5b1024c1ba6c4c81d6c29b966f31,
0x836d270c729ae08272b7c84b8aa753c1e251a651818d108b4e13e64c5c72abea4cdf002a57092f4ba977d205626c3e41],
[0x977dca5110b45e3c9d4b303b3c9eb7399930a4d41309466dadc15ebc28acc66c0819a035aadaa7111b2d018c4800c2c7,
0xa46d6e8571c8c33fe6d2eb306cd3cd59899c81368f854471eb837536189e681aab2b57cc7b1f298a9a388f529f2dde03,
0xf076ad4b7de3bde6de69727cafaac4e2c774411ce4605beee17b1d8551655b448d47ddcc82c285527a3a2fe2e5b11bd6],
[0xe0ae5068ebb09c18828a7358ef8c9c531b517f107e00b405a4cb252e06b5d92a967f3931a858606d42637dac8bcf5338,
0x9777c89cbdc03b2c235f707e6fce71d68ac9cd6e354850687b7327134e04bc9ceb6abc67081b8c5d3b1046aee3b61164,
0x82e571ea3a0c19649720de8597e78272889a3754c99eedd5523e94921a19b3bee7c7c866e9b482ad0e2555c2209e8a99],
[0x01236c7c05bf7147ee9101932b6661b1b6c2073024906cc0821b5a72aa7f5c3e7fee6cd6eadbab7c12383e725536a99b,
0x1b9a60393ded94977f687a147303a2df91543e299674ba16e8b778646d65761d5ee2a5a960eae96e9011170cb76cb13d,
0xdfdb269b469786c01a280c0940a5d879679f21ec190393dcae11ac26deb77e5f3dc08bdd563557c15bb047cc17e326bb],
[0x2dc218b3303923264422584a72b7d6a9e8e33560a3dfbeabaf675dd9db0a9a36208d6cb23f1d826233a8049adb3167ed,
0xb7594195ab3fd75cdfc940dd84e7982c47756590d64f0033c4211cdf5996a7c200cfb1ae3ebc2c97598559c397723c72,
0xaa4fd66843d2862fc685851b7b4e8ab0d54494943e1a4aeebba3d2c6c554893c356108d747eb589a1918c408235bcbb8],
[0x0a8d1fe1c934017e5f6129bf39bb986da86a9976ce290b7d4c41dbcbdb5d6092e19ac9876032bd47d46453a066348823,
0xb9e9873298cf90c31e8f9b0353775b961b4f3f9e0e4dc8d0377a1d171d36742467a39f8b6a5b5b8f879a07da2ba3d023,
0x96a7a6c11639b64425df572b0f530bf0e0c26926616edfbfead98481443d85d23483e768807880382180d18c285dbab7],
[0x2bc5b6d69ad4d77c8278ba2c55b1bac933cfbf6ab57926d16a3f49ae22a6cab5280ed1e24bbd05ed6dd761564066a033,
0xb5c45b994181027b0d5dc12f83b6808c9b31483273bb43422a827377c211eb98241e035fdb8cc6d1482d6d59746ea854,
0xb31078d008d52addd111585b970c0c689883dd24bcc808cc7ec5b1671a6887a5ef50748281b1ed0036140bba851b4425],
[0x80d99dc1c31158dd6e82010a7f1526399b3584490b8eba6a18ef04c66fa87a8971b70069a90d9eec8475ced4759c4405,
0xdd1f026a28f0e60137c2c60b5f490c105e081fb730d6ec474852481f387048579c3ec56c40ebb1a1a9deebd838082584,
0xe4804e7e2ee6e6bf3bf00fe89d093755824fbfa6164c9dc628a3c1597a4f32c8187dd0999bc9c5251bc0a009e15aac58],
[0x742e458398bbbbaa30b47387be1aa5b97d551f9a893cb589db39e6a4d5a94e77c00690242e05e8d0b49178d47542c9e8,
0x95902acdcdd50db12def28b4ede297875e15683864517684cce78b28818b56855f40b7ba40c765b1b0650be662959323,
0x077f402571cacc1c8404c7c0cf740a494e29ce4b4902a735b08890d09d0b39405224bd3a8056edb40a75714c448aa486],
[0x5e63ccd18bc277e83e0cbe3cc8a90b08e5118bd2ca96137e125186e40bc37aacc2d21a8c0b8568e2ac2c1564d639ec4e,
0x8b54084b6aa661311dee3881e5365a4d64c09a58578c7126361ea8a00215d4bacda4842a1a5fc1a55e2f5f5204d36b1e,
0xb35df024d97e18b6624529d93f07d0198654b47220abb08e4ceecd6f0534c73485bc7a6d49f0aba0dba8691edfd6e293],
[0x1a161b7aa0a3ca28e5354f40c753133c74906a652abe34998fdab2aa8c1d69e492e302e28abecaec8c65693443de816e,
0xd303b5304dc9e029b90e47cbd54942e9dab47350d1168ee33452723964cb96bfe61c04ed898872b820223450945904ba,
0xd8e788bed7378d42ef699d1e345f8d5905652c40e5a28c59e85e10c1944e04cc81c630aa6336718f74f07d942642bb8c],
[0x626a1584a759430d3d17c90fec56014a4d40803e08ed58413d76b621acd15d62389ae44c2b5aaf31a2786dee85a3a10a,
0xe470833d0a9b96170b4bc61e5d16a3a8dccccce1578b7da4561a81c4ec246576eb41e03d4325e5061be3dc7125bcd5dd,
0xb9ef1c8a02adcd65282ed5620830251aae5b958d4e1aaad8d7cee9dfe1067c6247102bad979c07c3e7018372e0a34a91],
[0x5fe17b5b6cb4099337185fa30b5b7bc68aa60e395726dc7dafd843377234ac796d2ecd456f0c22e92e0650e4095eccda,
0xdd744bd7ed0551ac3ca23651d9b0784b9bcf7624042482b8224daed1ae4ad220806438d94a3b96ef97822e8092dd1812,
0xb4cfe0bc78173215366548e47d50cd93c4a1e35a9486030b98e94681cd7a2f565d112dbb91dda67849b3cd960dd1e277],
[0x571d1c01ae75582b82ddd24ad7579fefb5cc9db055c597e33934b74491bd314910d83395660aa0291681babf87114e2a,
0x67a96c79c918b22c4b5f1f6913cbec9615c7dc9ad1806d439dcde32a2c161e3a9f895564c4316b1129ac551153ddb496,
0x967acddad302b50ab91cb013aa7537bae82caf02834a1c0f9036314fda3caaa8c3c4c8147c7ee8ddd7565e9120294c13],
[0x2a332ea9b12e9baeeae383a913749e49eae45328cdcfafaf4d3b786f51b2e10c3c4bd82d6b342724cc835b5f4ee71bbb,
0xd578d8266aab644601532b4c855f56b8c615e945c245a4520d7e03379667b9a5ab249395458b2f013c7bea524c977f31,
0x106588c3645d032254d60bddb969adc229db84aeb5d6c1122ae87b7caa009f29d5425ac675aea87ec7c46ab95d696694],
[0xdf50b9ee1003c498c664c871a6823f75b9c1e6c84d637508767a4b75711d5676b94d71aeef0839bd9741cf3b127bbfe8,
0x4a0eb0ab703adf72d7d0980f5bbac4ebcd88c896f0730c9ec09e25176eb516ee8855647c772b7f72128de7904116c4b3,
0x85d85771addd7036529b5b4a2644a90ca4451e6522607b111f6e7e4b236ae0383924419d6c5a7fdb69620815c80eb956],
[0x8418b6874dd995dfbe465e303cdcdaeec9eb2c22eaef90a4e4aea02c5582997c6193379387b36b68c48b07b9626433a4,
0x5a55da3d763f55c3889b4a4f6d4caee968ecb99a3385c7dd2decce6383d72308a94258ba8fc44a7e1aaf85809ca76d26,
0xc3cd211d893a180e40066f5bcbc381cc1422846fa9ccc77e3e474e938f0719ba4a223fecee79b6af320ae21adc1eb18a],
[0x89098e439f5bdb7426657f6d8377000a573eae4f1db730c7e8978bb789e8afe4be064cb2585a4a6650aa3bc2779092b3,
0x0502f094a3932fad858702b1cbf097198b5f5d2a5c28a97754b3e85fdbc3a688eebbb794556931dc23244918354acf95,
0x1b2ba90a4c9a49379b1458e9f0c5893cc0bfb8e3405f7c78281cce53404b535c08d3b02dbdd9618d448fdeb7484fee71],
[0x6985ae5a0408efd04eada654efb7b0b786a4345f86afb159962880c44aca3c92acafef545634508116951d2c8296ced3,
0x762e468d888f31e8507f683f9791af8e1ba2ea4526a5004557a6ae683f2e5b6e2d496dcddca471ee9648056390967916,
0xa002d0e213cfdddbd201abc9412c210e33edb637e5e845a64c8576710a382703341eabddeb1bb7b4a1e58c926aab0617],
[0x0c2ecf67ec8adc7acc721b7219923b62e7548d85665d25a17f3732bda31ccfd15c400b9f4282dd3f4479382bc4570f41,
0xe1a5783c2c3ed555036676af719dd9382a900ce5421459d61cb9b636c80f90c01e81b6a927aa091004655e242a9c1d91,
0xd576aae40ca100b1e8012385e3b99aec5c56aea433627ea659e33f83e04e9694b279b7d043218369ab10e35a3ea99da7],
[0xcc9470223db129261925c231df958e7e29cae860e2eea4b91848a9d7c76576dd7c9a33360929704a4f9424c3efda8cda,
0x262497cb10acdc9b522ad98e57449572b91d6846971cb0023e349ab4cf86bbe1e920a0291c85b1eca9a5986890ec1042,
0x2707b88f6d9401727c444e567ea7781bb5b9807b1dbdacb9d6ac0160632dd6ae889c4f049334af8d8d185fd2b069ea0f],
[0xb289cfc89f2a23bc70c2b571a61b9826cf1b502bcb09a7a8dc083f445990162e2842d817e0ee59eb0db83b545d04826a,
0xe133d7e1152147b4ba824d99ca1a0be5739ec6340e3ae7930d8024c51dc1580f4ead272bde9e938a76b04ef01aaf1d25,
0x5252ca46c5414c71a8e49d053ce0d4253a8a83d73521bce5cdf0a830461ed9ebaf2a744da7d5d52aee717befaf89d97b],
[0x6b76ef3f64bd7696daece7a21d699a40063fa93842ba637fb4414a8f250d5b275b7808cb7538eb44b56b414434aceeb9,
0x8f906a49f032aeca122ecea0d3350966e576b59d8b4ab8a1344b66409876d825376f9d9d140c1f1c7b33380e59ab9310,
0x22e60576ad946d1f0d85a582d5d28a3c5d1e784413e1332514931a0fcec140512e1a2f7772631214a1cb23181e6ca939],
[0x56b5c372dc5bce6629eadbc814d631dd4999b65ce38ecbc9d25ed5624c65b831c8350f2804067a5d94369c98a26ba363,
0x5b5169efb69ee87f6f3566625f98991cc9e8006066797112086d094779c383d82266841abb7b66151961a215d54b523f,
0x768e8354367828498e32b012e5adedc0e2c31d0e955686b0d6406f42708578186e75e0d8442ca4eca71a312db62a5bd7],
[0x0713da0b8388dea676d2ad0b7f0606df8660146d02dc8a11810309ec0c7436cc0e9d7d081edac05b28c6bb9d75625eef,
0x59a4dfa83aa8efe4d6e4d7e86fc3dbede5ccc92f0734325142e1a79e0152b46960e69a70e5c0d6a73511b4b117f0bcc2,
0xb3e73c376740e899292b4ed1c6d5397c3c98d251dacb402725a64b37a0c9d8a43b7e50a4b5ec40ade58290cceca82681],
[0x6457e43d159a72047d47017a7eadb43f56ca92c4e106648567902b21247567d5ad7f004b6dca9ae8695931502955759e,
0xdb164bd329122145089eb709cdc80f278da667db1629b0110ae30fe79d233b40d445d632aaa4dc6d5ddf536763a27e87,
0xea0bb61689ca41ddbc39ef10850e3b828bec073692e6d2d7cb25801fc1dfe0dd0fe39c3f45619bb6c44049c8df3063c3],
[0x9dbd1b50cb6791c9d2a1a9aac0587148999216073b0961d0d8da5107890ea3785b9ec8a21491e9af19d30fa5987d0504,
0x8f55dcb82de102d4af4cca6a5b7e871dcd337dbb8bcbd42a8b5cad86764d67eb051b7670b5c597585cb705ceb328a99a,
0x87c9b3660fe0b0228e0bb2deb31f2d2ede2feb1505204015ee7d37abbd9aec99de4b3363939bd17f67686ade011ebc62],
[0xae4b9450b02bdf187302a865dea75d2c98ec092a8cbe69140625762b674ab16a6e2e2c58817bc33c8b7c2e052b9636ec,
0x30e53000b97270592b3c243f0bb2020f893128aec79307ac0ce9e5e886bc2a4de58ecca4c83beb018bb480cf90e7488f,
0x234128d103130913657566c425c0434e11dc17d5ce97ed7187a33b8d2721bf7c07c7a610824eea73b5780f651f6d319b],
[0x0048c4174bda1cc713b9d3e2d3686dd96734ca733a35920747502d4e62831c22c64c60cb0dbca9ae8f1c73c39cae3d65,
0xd9d933daaebf7ce8e74c4579e4948e567d4a94b1e2de204bc4a427ebe9245904a98bc499a969c7470a645bbed8dfb1d7,
0xce75025774430135c375ac24e445295a8119429408bf9d4836174566c5ac0f3f64a929d9663094a928d3ad8f7e88417e],
[0x71b57132d59c49450831541b47d8ea66594eb5c46d841acc22414d76eb89e8e19521a6e638044fc779314fb6bfe3ca9c,
0xafb2a76560132bdec022de9e5b9f411e46499280c16a34b233de92a1c99e3d495ba2ac4022e2efbb540575784ee4e0b4,
0x7158759f90b55f1c7f64707f8e5a75c6e61e170b6eccbac18608a6d2c237cea8e51d56913c2361de8ab15446b75f3ae6],
[0xd3509c3c76580306ab817f071e8558b93b0f0deebe8102ea957f2498c9a67a26972aed036a1fe58d0ba6b87c4c3e57be,
0x21d7db7c7093b328d84bbc382a897b21db77ac0019a60adfb3470acb2f99297234d50a7d43bb93476d7e66214f808e6f,
0x60863b52d24b953fb2136ebe91a70c3fa60c10b4653e86602d6356c2737ae68e527971e6765b50c9c20a5855d1c00155],
[0x9e8ac55867dda613586e4fd47a32300ee87d43baa6ee7b5915197330979c4e6a170e91e0a8ebbb95680e3791824c1c1b,
0x7c7f02b957391cc729c19264200c604dd63706ca51219f606fa3cabd53517d85dd8818de130fd28bb40bea16c6d9afed,
0x10a0c63cd5d8807a1e1be1989368b7510f50208540d6d19f976546d8bb7f4429dc6020cf60919c5d47a8b497906d7395],
[0x2ed0a8642b52e6bd329637945b4c4ed5b33b00cdda0969d740cf02b7b9500dc786aee52e7888ed4246d47248e2e36322,
0x24e6eb1d9e25dd3a15cd05e9b66967467079165fc1970fc90117a9b52d36315e4d9b79e1a3ab40998047c33b45c2b81c,
0xb90bd803886b88e3933b3100cb607c4701b40121ec193568636973897e926cb622af638bc7581445013018731fd7cb20],
[0x58126448ae87201099c8acb9e804a05f15938a096cc2b98b4eed6c22a194272ecb058b0c5ed78e8a936de70e58eb6e1b,
0x86aa7529729da2900214af8433d29702c3a821291c2324414301d74503cbb207d9be9516b25312ed0e776dce7e34c26a,
0x3e96a983b12f511904cc83b359dda7d83552d67e33526639e4bfde4fdec2aa121112b2197394eeb28f3fa5310015a401],
[0x23d7c7ac8b7d2c05c77198880b7a9caadacbb530e9878d15ea76ee7c56d909853dd41c213188b9a495d67bc6854f6700,
0xa5ca941d35681f4b3268eb7a25c441ebb59e3904a83984090b0e00744ad44ce6548a21ac1570a71f1d4a882d37ed2c5a,
0x22ba5c80b7bbbe8b62628d7564a24364417bbc73972aec5d722d256f05de5b661c9b7d74aeca2c44898e566c41193da1],
[0x997fdf83240e736dea32db4cbf7108a48fb0b65ed8ccb88af0d715ce255b5e1b4110e55ea7b9cfba6b611638e6bfd477,
0x17ee49b9c8756800c411ca145ccd994ecfd49ac8c87834c3e7769d52913a1180eb18c9c97ab02a32bb60591e718ece9c,
0x1608118e313a684320da9b35af6682141c4bb7ba925314e371df4e2e815b6997eb9a691a0cdc54aeeb83ce988e64eeea],
[0x89d518c6d79d1e8a5a51b809e16485a194694acb151066b73996310021e490ab375adb71b74d6064ce3745d11951e2e6,
0x0f8d243d8e0a3d5d806e3240bfcbde50be5670dd1b4c6d64ef68d38353a3d9c6524d3fa6b66357c7678fa6ac35dd3159,
0x68922b6dd5a247eae7d1e810d3382112ce556e7083949c892e66d3812dc579415db9462d8a6035b408243697cbbac788],
[0xa2b8b001ea8d565a139e2d9adac150ac6a73d2d7a279924a6f6c7a1763689f6a13e335ad7e4370322a370de14bb7ab3b,
0x79687bbba1dd0711949832cb50363332da0a23b8346d95096b16709c28de259b2bbdede66a146f3b30d1e3c1d529749d,
0x8033c5ce409a991a0036dc996c0a8b063e92cc3befb54cccd13825ae92a2117fec64904ce90d34117d9e3503c50734b5],
[0xe8dcb95c27118b13cc56ddb0bc3ec093aab64bb3a769e312c7614c281b3c9d67580627ad2804967fb0d4d49d5d20aa24,
0x7d745f73852c97897c0e296a26bda2eca0c2049a3706a98041e86a4b90242fd268e3dd7f3a019f225111025111901eac,
0x5d44c1d21d4d6d6626a385115d57736336a905697c298d6905e2e38ca5dae510bb0752027ec9138bc5849a1e6ad59520],
[0xbfead7b7c42c71bc391f747670bdd5120225ae013fe7c458124aa61aeb74039a0ed47ecc61083dd7a92d53a8e48cacbe,
0xa6cda035697addbd4fe49b5d160caa630de85d178284053bd0bc3cec541d847267211023a3127f35d042dba136082ff0,
0x0d43a4725151e45807ae349f9a7591b8023969a39e27a6aec635410634a7e98919048ddbc04649158d896ab832044646],
[0x4688bde33a7949372ab26b06ca05d11ddc0d692b8b1ab02d08472a74e6aaec5d0817bc07c36841005e858a0a548c5de3,
0xce0f07e0264268ab7c59d1ad16cd4a958d914f20786040049b8a884774d530ef5b1d83d48a6ebdccbfed6929d6b32bc5,
0x50a6d45b7133ae19638d25272a23c76c3f006c881d15d4c4e07d6975519c2583e495ba081d34eae45c10c3b67139e5bc],
[0xceafa5bcd6a34de899c05c0e0dac95b093a6bed3832fc38dc22548737cbab097b4bac1bbd574d63b0b3be9ac9148e312,
0xe5778cc24ce87098bf673229d6786b81d0244cb6e172518d1ed28a7c1a9046db6b4715d6333f7a3f25ee90505074dbe1,
0x03aab1cf26e51bb1650fd4a6ed9e67141ed6841fd3232886b43db8cf87c89539974ed73a5c99ac6e5d2d8f8cc8c2cd08],
[0x51011a811ed7537178318d0a997242340d4272cdc47f86dda78c1e9126bd286a910a82cc87546cd021acc37a9e8000aa,
0xe32d21103987dca9e3dcc720b980c950cd9a2e00d070ae0418d2da5b898c54eb6b9847c838202cd3766416213712a5d2,
0x4633739558eca9844798cdd05d121280b158d2a2395485bf029304c1d73a464b1fd796709cadbf66a97d510bc646e2e9],
[0xc79d084db51111c8556b4c185582b7de97baede35b3f0797985b2243263ae6d388c2adb26feb30870accc3e7a42f8069,
0x1c8e3ec9ead7d16d4993776be20e109ead09b47436c3eeb80eec38a0d1dd387090ce6bda722b4ee57067a0e2d89cdd74,
0x9e5644237a75c76c4b2750a5c942bb932a55c70a113945e10b2be7c3380a1dd345cddf3f039209a82a1f4ee7bf7178d9],
[0x6643d63a49eb92b7427e285da3e1a4099600009e3392bcb153bc69aa04a5478b81db3f61e32c3703972eece68cb809e8,
0x74482ead08b5bbc8d9e75eb3832b32a87871afae902e2622119b753bd54c3a1b3ceada1165883e0b391be90913de651a,
0x93e12aa56f2cc1248eaf2c5688e8c4bc748a8c4f44213e328924c7800fb85fc01167d4360300bd94b61e829527f06a05],
[0x158b8cce704a3f5800958338cf965a0fadb4aad2c1124daa1c2814e87163742cd05e1fb8de7f7da40068a3cbc770ea5b,
0x6482dea52eb6137358772f14808ca4a9b7a019e79e976d3ee8ca789f5b729ead6e42c1e381d7383d5eb9c6873bb9194c,
0xa67e0c1913bf444d907f859db4b45f11ad01aa60b0670d682d426508064d092bb19387a3a0d18e5fb82d28d7df8a0e99],
[0xd2783b1d386377208b22e4b12758cad196d498168d54bf3a2d2298150a5d8f2a893e63947c2c3f4a08af20a84333e98d,
0x8715c4e61906864f229b2edc916e1d68e90275b1333be71ab45bc282b3e1d3879ceaaadca9e9e0555ed964cfab9aa87c,
0x456bdcd155e62dd7e05b832abd7e3b94d3c42cb7a879d7a39c323e3ad92ed18fafac419de24944c1be1f66393b88918a],
[0xb94b1380943d142ded1319e8795b08789027e06453026663dc84441372a02739a6339326c3aaa364090f24ce99a92013,
0x4f1710a465e99b8d90d73d12358ed776a92349e468168d1b846aed8120ea1dbfd89e9528a07be511e0a310a965d95f96,
0x0edf69889ec030069b491aa454c0366caddc9a7ba343767b50cb6985576b2d9441bd6a902b8422478a423ebf671a155e],
[0xe9774878acc9602dec4a1ede58cb80ca3fece3b4ac4327498de1070b598f26e869630abcc9a80487d56281496dcc553e,
0x19ae1c04f0aed3ed641e6be440e85c6567717f3c8a18551c4b69333f423e448067d953572a28d5864fcd120214848aa8,
0x64862322812b35803a33c1c4cde4a5815b4ee1705bd9e49fc4691449268fca78c08c56492606c1697d33bf4cd8329fb0],
[0xad39ca37c4631559172970d2384bf0474dea8ce00e4d398f2ddd90ee1ed46febd8becfda704bb005704ed9b17ea296eb,
0xa5ebb2438194b65cb931c032c577ea0a03dce91630996e6bb557199937bc7d1f396a80df142c912a0e3a157e76cbaa1e,
0x1e9d9d2d8b0e39bbb49a42bfdfa6634f0ac952299f0a29923cc74327a0765a118c11749814da80713100911115dbed06],
[0x73b07a78dab6dc429c59d600ede8abc58843a8840f97ea2835ca73b7847b34d20756ec95813ebc041ea52f918e1de94a,
0x5709910d1b1d738663a0424feeee71a317b235a5b6ababc0c6e8ab1f194e563a2081cc432a2d9848ec9046db3fd4ac6f,
0x54e0bf90b121a6d378667bed0b02596340ba247b1c6bc1e81bac87d59ec8b4275654317cd9ec4877733d57cd4f12eba6],
[0x711c5489ca25de3429ed48446b490cd3ec8b164cbc0f702c008207d8879651c136692660ea4be4b28b683695da184a03,
0x4a96278945c092b863329fb0108457d70b154240f0c258df17a57fd0e54d5de55932d90ad3aa1fea1367cf22efc3b92e,
0x45ad315413e8c48d9ecda11eba516aa4684252eaeddb822f0b4f801e03064a8e4d17e3eed38cd220ebbed8e86a6160a1],
[0x8d1370df5b6157527dd21a7d83cb9e29990d0e34c412c536645584eeb456e3d58201b140e59f90265d5fd87d1b526988,
0xd01773e8df4131157164d6aba0d67ca6bc0365563c1b7f3a7953d9edec215240d5d0ce0eed1fb7e57a82e28adf902b16,
0xc77d86e8a6ee348c34409910ddd4443596f08fbb55bbe24d65717243e63d5cc325d24a0beb408d384c75ac0febdbdd23],
[0x1eeabd0e0e76cde7465085639bb91e8a5bcb1fe6b7e61a1a48bf1041ab293a387fcd0160e3a1b683e5bead562a18b555,
0xe3b99c11214950eb894c8aa9bfa0757f10553d33cca03895bf01a5ceaa0585991c63779219e2a74d2ee265e6a01e0d78,
0x88e0df29b08f819339ee968634cee2b8708626d07117d09db5d98fd8baca5388a44279ee95777b444d5b92ebc8450523],
[0xe03ac2c389299c1cc295b7b5e4c6534c49809926cfec517938332deea4c6237baaa31c3d9354e49b487a9a6b98a7040c,
0x4f6c0e324eb90bea2d89a9abd79e5674176a7321259baadf8eda3a5d10144b861d0e896515d4e9160aaa8b65a272b778,
0x3e415ea940eb5a88b689ebb5a5df34c350d41fb330063a364de801100f9cc896b8b6bd2baee7287f13efbfd6a4bc369f],
[0x770a9ebd4de0173c49c0a7be1e2e5830b20ea246b11d16d753c5b3ec2faf69a83f5c68ce56d5d7c56ba2d005d427ce51,
0x0207be5fb610b6d384b126e152358c15eb7a39bfa53b105ed232018786597ba8968e51c13b7ec842a82b53d826b54eae,
0x2a91d47d6bb13edc894a2d0de0c4664764259c6e9906a4209c20b60312579c5a295c120e63a13651ecb945a7874bb9c2],
[0x2780095aa0cac8ca46241cad01655b11667d3186d67b6ac39c1d10e36c7b2d361d2b69948bc7635a61bc347cb3416b11,
0x8aad0501b77d25520c95d5034e0db5d75d9165c3313ab2a5512b2a184bafa68b95e6b12b14b6e3d918a204b909051537,
0xa98b1e1d9e131e9731c947470450723301965ebba6287f3212284e45d12a0d2ba0019469c5148f5e52dad2b7ad91b956],
[0xcf84e89523ca67547f3bd22499016692a1828d25dc40db7493888caabe8a376daea9394a031474c5e0d784500a2359e1,
0xba7f8ad5708823974a2ca07ac23b8f864e9bcf3e30292c9f63e678c3415e38a07c016ac7c56bdba72d0f7f4c882503e9,
0x4419db1f4da154c30bd3e9481961a6142c28ab3305296be3258e69c75f7982a28687c8d99382d3e312ebce8f343d1f79],
[0x23182a837a2a3886660112b60a42b354e47b61bd363e32a5ab5d17e3aeef56ba7f62ac36d77f54e5b7a5115fe26e9180,
0x11444fc920ddb344c7c549b772716e8c7b85b70821365b10527601c4873f897cd901946cbf67bdacb8e7ed6531868aa2,
0xb105b59662287f09a92a5e365673043aa817798949c04306d5b5b9bcba9417177678647a9b06231c0ca34e45565c6ddb],
[0x511563b3c72b95cf94721d78de667712376f6bb89c4b22204959ed27960748cb59cb4b213db32f0f99d7b4e273c6175e,
0x451316c2c69e625b605624de2bc802d88b78635c1274a8e813be2c43461dc1df225448c1d332ca89be25b829204d2178,
0x89f0689ccdedc34ab452442a0dda18cd7004c24f38b74972253662ec14bdbeb0a795296961c4eeca6c16b6aad1caa9ce],
[0x74eac8f04c5ae2b5cd3d7a136a1421d4bbafc41383752853a93778bd655a108ba366054f5a5d7d118d476e650b07cc9f,
0xafcccd994e7595493548c462aaa60ac6949f966e58694f8bb0497d84c95b1bdadb38d51dceb13e9fe29d2cee9a9b8545,
0xa02bdf84796f97e0dc9dc5d9434fc8f05ea33c702d275f6ce533c77258b598294bcb09b22a8e6e5b8bd911e46bb6370a],
[0xeca3b13e005424107a8d64bc8b7b101dc858be014fd6e2659a2837735d5a7f19e921ed20b21e7ed193d0d43e68e26762,
0x4dccc0c522d0e684cfc57850bb50cbb76e48dba1a56083bc37ca8fcbe7cd4de43bd16c36d623652eea296962951ca587,
0xb6b47dc8af273988036b606f1d43433ccf880a5122ecbf7cbf51901e00c1dc8a77c837268ea53c627811aa4955072741],
[0x70a5b380952857bd70589eb9f070db60498449243edab2cf2be027d6bebe2f6ad6072b77e21820970c2ea7c8d14b8c6b,
0x9406a9595ab574602fa9e6302ccc6e4fd5847587e90e2e8b8f4f45e0a51b94e6b515eebf885ac2c7d4cdce3e144a6e0c,
0xc2e90acfa9e771d2d45116e9124683ce282a2de90789ab3939447a314f95ed9651d8c8cfdcebbda053b43e566102581a],
[0xcfbdbe8316da2f3a5f90011be57e5651b407c94833040a3f75215e6ce615e374efef083eb3c4e6266e924e51d781059e,
0x1d4785e09b78d4151369c9c9d3ca0eac46b653408c58a648baed984d08d4e84c261627e5656108a9b087b36e125c4568,
0x7ad3544f9bb857521a700f3a0ab721e64f5287de6c59398879ae8db0ea8ce75f203e1c3441178a801c1e938f3f5410cc],
[0x7c69e453eec1cea9e1d205ceb3c878a5c4620d2937beca05ca1e316f9b45d6658872ba74c064098216643a526f50a00a,
0x0b6d74020649977dc452870339408f8cc3edc6cc4cea6f53e919ccab9718cc352dd2d255c71fea9ab7552e43019930a9,
0x3b0e63adcba1c30a85c03d479d8ebebdafa526d295914851382db3ba4f3239776c9f4776ed7e6ed840486100ef5d0a4a],
[0x4bdac8067f5c0ae117c68a5486d1171f77381de0d502bdb8893f53259aab93d80103bf88cc0e1dbf03176ed7786cdb68,
0xac197b658fe249e9b4015d05595fd9a04404c597690789647c7d9e054d7102d35268ae2c930407618a25dabe743939d0,
0xc67c1a1c4da064010c1e93101f78600c07e48bae026f92626fe5e7bd4a07b8e55bcacc77a0534dafa07f9f2b38637761],
[0x82b5981a384d8f0d26be4de527d4807bf04274b6d0b4d43f4549192b984d2209dd60b64f72dedfb10da740cb2f3b1208,
0x94808e827b3962615a86a14d773e0606074021cb4c58185b6402977452cd516131c97671c3e43685479f291f532f73a7,
0xb8b4dcd5b556c806c48187366eef57c03d0e9da5bad6d40b4d224297634a39c4e5c761e95a06cc1e3e46c4aea8142d28],
[0x3d632855c98a2e9b5ab9e2e49d28bd33ecd368b15bb0e2667a1dcd58642f80bbc1c9dbdb75a84352c71705bfe7ea5fa5,
0x274b3d14326304b1e14d8a80ccacd0571f2fab4f133b326542128b350a0a389cc3888595ea17a32627b5566c8ba1903e,
0x692623c8385c1042ee3c056db19fd773028b2c702a85aa2ba16adb312f09d9e062782ca7a5005458e469d3b5f0045b8c],
[0x0857dee768385556a720abc2aadc341a8b474a19386cdd47b98da54a0d826442ae65148be00fde63dcce221fed270902,
0x693615706a12933e9b10f007b6ca9b58538b9e30db19b727b19f8165c8b25db3d471b0caaa5cacc56addec175ace1cbd,
0xec095707542ec64b0fdcc0238766bd80adcd1974db3a2b16337728845c86c230a14800ea36186cb0efcdcf8f79da42a6],
[0x44522b52504dcb02b3a18c3d2bb215e83ee25a82c5451b015d0684ca6ddd6d2d0b93381329009dbf2703ee524fb3a973,
0xbfa5a33220bd27ce50dd06a5b6e5dd66a2bd9a1062d91954441c2b4b26ac9d5725b890b446e49102291b53b8ad315da2,
0x7422490d8cc3e7ea4413bc60153117891ad33652639fa9c1e0a537e84fc37c157d39cb602f3754d808ed2e41b24da174],
[0x672acc2b430632b8dc557521eba253c5c8899d1257827eb413ee57928a2205e68a4fc0c1bb03a96fc037eddddecf22a9,
0xd6984945180d38e29ce00d71a5d60bccef52b61a69d408b0e7c2bc7b435a2fc3d6c88964dbe6e18ccef082a6444f976f,
0x7b02cfa671c4e3aae4d1c69d2a483c9e682642d2dc765da60aa867996c8d7a5ceccd918168d81ac582edad51212c7fc2],
[0x4cd5497434728c1ad6877687152f933aa7876d775c112d1f64d0886ca262bc5137860266044a720ce14f505cd7588453,
0xd7b73383447aa5c30c7aa5905bba651329e58c0bc40fd6b2e0715845760bc7ce47447d43c65f3a825f3d3421805fc334,
0x00888bcb7835e8cc879a1f5cd69130a9a1a86434c5ece7819cd1ae2f30b3e5101152bd0a909c2712b3cfe7da65d33865],
[0x7b227f24a0bbcf6f46c923e3b7762b67e28a46d3db062ae58fe7569e73ace39b57e86d9a9506c13d81c185d1e37d03e9,
0x0e10c3c706793ce63d098368e4e4bc22d5c285a979508981ea64c8ab517f819ca3a372acb9e58c77ae251ee242aabca3,
0x13beb16e74ce0a674eabc73193d823a297c06e93dadf98080b46d995366b5ac6703ac07fb79feb9f1119ca51b988d5d2],
  ]

/-- Left half $\mathbb{F}_{241}$ Jacobian verification for $\mathsf{K} = 14$. -/
theorem cert14_ok_L : verifyCertSlice cert14 (bLeft (0, []) cert14.PTree) 0 = true := by decide

/-- Right half $\mathbb{F}_{241}$ Jacobian verification for $\mathsf{K} = 14$. -/
theorem cert14_ok_R :
    let r := bRight (0, []) cert14.PTree; verifyCertSlice cert14 r.1 r.2 = true := by decide

/-- `PTree` size for $\mathsf{K} = 14$. -/
theorem cert14_ptree_size : 1 < cert14.PTree.size := by decide

/-- Full $\mathbb{F}_{241}$ Jacobian verification for $\mathsf{K} = 14$. -/
theorem cert14_ok : verifyCertSlice cert14 cert14.PTree 0 = true :=
  verifyCertSlice_split2 cert14 cert14_ptree_size cert14_ok_L cert14_ok_R

/-- Structural metadata verification for even dimensions `6, 8, 10, 12, 14`. -/
theorem certs_even_meta :
    [(6, cert6), (8, cert8), (10, cert10), (12, cert12), (14, cert14)].all
      (fun (K, c) => checkCertMeta K c) = true := by decide

/-- Full $\mathbb{F}_{241}$ Jacobian verification for $\mathsf{K} \in \{6, 8, 10\}$. -/
theorem certs_even_small_ok :
    [cert6, cert8, cert10].all (fun c => verifyCertSlice c c.PTree 0) = true := by decide

/-- Full $\mathbb{F}_{241}$ Jacobian verification for $\mathsf{K} = 6$. -/
theorem cert6_ok : verifyCertSlice cert6 cert6.PTree 0 = true := by
  have h := certs_even_small_ok; simp_all

/-- Full $\mathbb{F}_{241}$ Jacobian verification for $\mathsf{K} = 8$. -/
theorem cert8_ok : verifyCertSlice cert8 cert8.PTree 0 = true := by
  have h := certs_even_small_ok; simp_all

/-- Full $\mathbb{F}_{241}$ Jacobian verification for $\mathsf{K} = 10$. -/
theorem cert10_ok : verifyCertSlice cert10 cert10.PTree 0 = true := by
  have h := certs_even_small_ok; simp_all

end Papers.arxiv_2601_11844
