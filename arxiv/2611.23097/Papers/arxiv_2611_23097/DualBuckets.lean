module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domonkos Czifra, Ákos Dúcz, Péter Madarasi,
   Dániel Varga, Pál Zsámboki, "New bounds on simplex-avoiding sets in two dimensions",
   arXiv:2611.23097, https://arxiv.org/abs/2611.23097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_23097.CompactProbes

/-!
# Bucketed Prefix-Split Dual LP Certificate Verifier

This module provides a structural, kernel-reducible dual LP verifier based on ordered variable
buckets (`BucketState`) and balanced binary trees (`Bag`) for large finite probes such as the
15-point projective probe $X_{15}$ (`247` congruence rows) and the 14-point planar probe $X_{14}$
(`697` congruence rows) of `arXiv:2611.23097v1`.

Because naive flattened decision trees blow up exponentially on unreferenced variables and
well-founded recursion blocks kernel reduction (`rfl`), `BucketState` groups monomials by their
smallest remaining variable index and steps through variables `0, 1, ..., m - 1` using structural
recursion (`Nat` fuel), with prefix-bit splitting (`checkBucketPrefix`) to keep each kernel
evaluation bounded.

## Main declarations

- **Balanced term bags and ordered variable buckets**: `MeasureTheory.Bag`,
  `MeasureTheory.Bag.append`, `MeasureTheory.Bag.sumWith`, `MeasureTheory.BucketState`,
  `MeasureTheory.BucketState.empty`, `MeasureTheory.BucketState.add`,
  `MeasureTheory.BucketState.ofTerm`, `MeasureTheory.BucketState.eval`,
  `MeasureTheory.bucketStateOfChunks`.
- **Dual verifier & prefix splitting**: `MeasureTheory.stepBucket`,
  `MeasureTheory.checkBucketsFuel`, `MeasureTheory.checkBucketPrefix`,
  `MeasureTheory.checkBucketPrefix_all3`, `MeasureTheory.checkBucketPrefix_all4`.
- **Soundness for finite and compact probe LPs**:
  `MeasureTheory.BucketState.eval_le_of_checkBucketPrefix`,
  `MeasureTheory.finiteProbeLPVal_le_of_dualBuckets`,
  `MeasureTheory.probeLPVal_le_of_dualBuckets`,
  `MeasureTheory.probeLPVal_le_of_dualBuckets3`,
  `MeasureTheory.finiteProbeLPVal_le_of_dualBuckets4`,
  `MeasureTheory.probeLPVal_le_of_dualBuckets4`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23097

namespace MeasureTheory

section DualBuckets

/-- Balanced binary tree of terms, avoiding deep linear `List` nesting in the kernel. -/
inductive Bag (α : Type*) where
  /-- Empty bag. -/
  | empty : Bag α
  | /-- Singleton leaf. -/
    leaf (x : α) : Bag α
  | /-- Binary combination of two sub-bags. -/
    node (l r : Bag α) : Bag α
  deriving Repr, DecidableEq, Inhabited

/-- Append two `Bag`s while collapsing `.empty` branches. -/
def Bag.append {α : Type*} : Bag α → Bag α → Bag α
  | .empty, b => b
  | a, .empty => a
  | a, b => .node a b

/-- Sum a function `f : α → Int` over all leaves of a `Bag`. -/
def Bag.sumWith {α : Type*} (f : α → Int) : Bag α → Int
  | .empty => 0
  | .leaf x => f x
  | .node l r => l.sumWith f + r.sumWith f

/-- Universal leaf predicate for `Bag`. -/
def Bag.All {α : Type*} (P : α → Prop) : Bag α → Prop
  | .empty => True
  | .leaf x => P x
  | .node l r => l.All P ∧ r.All P

@[simp]
theorem Bag.sumWith_append {α : Type*} (f : α → Int) (a b : Bag α) :
    (a.append b).sumWith f = a.sumWith f + b.sumWith f := by
  cases a <;> cases b <;> simp [Bag.append, Bag.sumWith]

theorem Bag.all_append {α : Type*} {P : α → Prop} {a b : Bag α}
    (ha : a.All P) (hb : b.All P) : (a.append b).All P := by
  cases a <;> cases b <;> simp_all [Bag.append, Bag.All]

theorem Bag.All.mono {α : Type*} {P Q : α → Prop} {b : Bag α}
    (hPQ : ∀ x, P x → Q x) (hb : b.All P) : b.All Q := by
  induction b with
  | empty => trivial
  | leaf x => exact hPQ x hb
  | node l r ihl ihr => exact ⟨ihl hb.1, ihr hb.2⟩

/-- Insert `x` into a sorted deduplicated `List Nat` in strictly ascending order. -/
def sortInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if y < x then y :: sortInsert x ys
    else y :: ys

/-- Sort and deduplicate a `List Nat` into strictly ascending order. -/
def sortUnique (L : List Nat) : List Nat :=
  L.foldl (fun acc x ↦ sortInsert x acc) []

theorem mem_sortInsert {x a : Nat} {L : List Nat} :
    a ∈ sortInsert x L ↔ a = x ∨ a ∈ L := by
  induction L with
  | nil => simp [sortInsert]
  | cons y ys ih =>
    simp only [sortInsert]
    split_ifs with h1 h2
    · simp
    · simp only [List.mem_cons, ih]
      tauto
    · have hyx : y = x := by omega
      subst hyx
      simp

theorem pairwise_sortInsert {x : Nat} {L : List Nat} (hL : L.Pairwise (· < ·)) :
    (sortInsert x L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [sortInsert]
  | cons y ys ih =>
    simp only [List.pairwise_cons] at hL
    simp only [sortInsert]
    split_ifs with h1 h2
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact h1
        · exact lt_trans h1 (hL.1 z hz), List.pairwise_cons.mpr hL⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih hL.2⟩
      rw [mem_sortInsert] at hz
      rcases hz with rfl | hz
      · exact h2
      · exact hL.1 z hz
    · exact List.pairwise_cons.mpr hL

theorem mem_sortUnique {a : Nat} {L : List Nat} : a ∈ sortUnique L ↔ a ∈ L := by
  have hfold : ∀ (init : List Nat) (xs : List Nat),
      a ∈ xs.foldl (fun acc x ↦ sortInsert x acc) init ↔ a ∈ init ∨ a ∈ xs := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, ih, mem_sortInsert, List.mem_cons]
      tauto
  simpa [sortUnique] using hfold [] L

theorem pairwise_sortUnique (L : List Nat) : (sortUnique L).Pairwise (· < ·) := by
  have hfold : ∀ (init : List Nat) (xs : List Nat),
      init.Pairwise (· < ·) →
      (xs.foldl (fun acc x ↦ sortInsert x acc) init).Pairwise (· < ·) := by
    intro init xs hinit
    induction xs generalizing init with
    | nil => exact hinit
    | cons x xs ih => exact ih _ (pairwise_sortInsert hinit)
  exact hfold [] L List.Pairwise.nil

/-- Insert a bucket `(k1, l1, h1)` into an ordered list of buckets. -/
def insertBucket (k1 : Nat) (l1 : Int) (h1 : Bag (Int × List Nat)) :
    List (Nat × Int × Bag (Int × List Nat)) → List (Nat × Int × Bag (Int × List Nat))
  | [] => [(k1, l1, h1)]
  | (k2, l2, h2) :: r2 =>
    if k1 < k2 then (k1, l1, h1) :: (k2, l2, h2) :: r2
    else if k2 < k1 then (k2, l2, h2) :: insertBucket k1 l1 h1 r2
    else (k1, l1 + l2, Bag.append h1 h2) :: r2

/-- Merge two bucket lists. -/
def mergeBuckets (b1 b2 : List (Nat × Int × Bag (Int × List Nat))) :
    List (Nat × Int × Bag (Int × List Nat)) :=
  b1.foldl (fun acc b ↦ insertBucket b.1 b.2.1 b.2.2 acc) b2

/-- Bucketed polynomial state grouping remaining monomials by smallest variable index. -/
structure BucketState where
  /-- Constant term. -/
  const : Int
  /-- Ordered list of variable buckets `(k, linCoeff, higherOrderTerms)`. -/
  buckets : List (Nat × Int × Bag (Int × List Nat))
  deriving Repr

/-- Empty `BucketState` representing `0`. -/
def BucketState.empty : BucketState := ⟨0, []⟩

/-- Pointwise sum of two `BucketState`s. -/
def BucketState.add (a b : BucketState) : BucketState :=
  ⟨a.const + b.const, mergeBuckets a.buckets b.buckets⟩

/-- Construct a `BucketState` for a single monomial `c * ∏_{i ∈ L} x_i`. -/
def BucketState.ofTerm (c : Int) (L : List Nat) : BucketState :=
  if c = 0 then .empty
  else match L with
    | [] => ⟨c, []⟩
    | [k] => ⟨0, [(k, c, .empty)]⟩
    | k :: t => ⟨0, [(k, 0, .leaf (c, t))]⟩

/-- Pair adjacent `BucketState`s in a list for balanced binary reduction. -/
def pairBuckets : List BucketState → List BucketState
  | a :: b :: rest => a.add b :: pairBuckets rest
  | rest => rest

/-- Balanced binary sum of a `List BucketState` using structural `fuel`. -/
def combineListFuel : Nat → List BucketState → BucketState
  | _, [] => .empty
  | _, [x] => x
  | 0, xs => xs.foldl BucketState.add .empty
  | fuel + 1, xs => combineListFuel fuel (pairBuckets xs)

/-- Build the initial `BucketState` for an objective `D * x_{i₀}` and chunked dual rows. -/
def bucketStateOfChunks {m : Nat} (i₀ : Fin m) (D : Int)
    (chunks : List (List (DualCongruenceRow m))) : BucketState :=
  let rowState (r : DualCongruenceRow m) : BucketState :=
    (BucketState.ofTerm r.coeff (sortUnique (r.lhs.map Fin.val))).add
      (BucketState.ofTerm (-r.coeff) (sortUnique (r.rhs.map Fin.val)))
  let chunkStates := chunks.map fun ch ↦ combineListFuel 8 (ch.map rowState)
  (BucketState.ofTerm D [i₀.val]).add (combineListFuel 12 chunkStates)

/-- Reduce a `Bag` of remaining tails `(c, L)` into a `BucketState`. -/
def reduceBag : Bag (Int × List Nat) → BucketState
  | .empty => .empty
  | .leaf (c, L) => BucketState.ofTerm c L
  | .node l r => (reduceBag l).add (reduceBag r)

/-- Step a `BucketState` by fixing variable `k` to `inSet : Bool`. -/
def stepBucket (k : Nat) (inSet : Bool) (s : BucketState) : BucketState :=
  match s.buckets with
  | (k', lin, hi) :: rest =>
    if k' = k then
      if inSet then
        BucketState.add ⟨s.const + lin, rest⟩ (reduceBag hi)
      else
        ⟨s.const, rest⟩
    else s
  | [] => s

/-- Structurally recursive dual-bucket branch-and-bound checker starting at index `k`. -/
def checkBucketsFuel (rhs : Int) :
    Nat → Nat → Nat → BucketState → List (List Nat) → Bool
  | 0, _, _, s, tris =>
    if tris.any List.isEmpty then true
    else s.buckets.isEmpty && decide (s.const ≤ rhs)
  | fuel + 1, k, m, s, tris =>
    if tris.any List.isEmpty then true
    else if s.buckets.isEmpty then decide (s.const ≤ rhs)
    else if k < m then
      (match stepTrisAt k false tris with
       | none => true
       | some trisLo => checkBucketsFuel rhs fuel (k + 1) m (stepBucket k false s) trisLo) &&
      (match stepTrisAt k true tris with
       | none => true
       | some trisHi => checkBucketsFuel rhs fuel (k + 1) m (stepBucket k true s) trisHi)
    else false

/-- Prefix-stepping helper for `checkBucketPrefix`. -/
def checkBucketPrefixGo (rhs : Int) (m k : Nat) (s : BucketState) (tris : List (List Nat)) :
    List Bool → Bool
  | [] => checkBucketsFuel rhs (m - k) k m s tris
  | b :: rest =>
    match stepTrisAt k b tris with
    | none => true
    | some tris' => checkBucketPrefixGo rhs m (k + 1) (stepBucket k b s) tris' rest

/-- Dual-bucket checker starting from a fixed prefix of boolean assignments `bits`. -/
def checkBucketPrefix (rhs : Int) (m : Nat) (bits : List Bool) (s : BucketState)
    (tris : List (List Nat)) : Bool :=
  checkBucketPrefixGo rhs m 0 s tris bits

/-- Evaluate a single term `(c, tail)` under boolean assignment `Y : Nat → Bool`. -/
def termEval (Y : Nat → Bool) (t : Int × List Nat) : Int :=
  if t.2.all Y then t.1 else 0

/-- Evaluate a bucket list under boolean assignment `Y : Nat → Bool`. -/
def evalBuckets (Y : Nat → Bool) (bs : List (Nat × Int × Bag (Int × List Nat))) : Int :=
  (bs.map fun b ↦ if Y b.1 then b.2.1 + b.2.2.sumWith (termEval Y) else 0).sum

/-- Evaluate a `BucketState` under boolean assignment `Y : Nat → Bool`. -/
def BucketState.eval (Y : Nat → Bool) (s : BucketState) : Int :=
  s.const + evalBuckets Y s.buckets

private theorem evalBuckets_insertBucket (Y : Nat → Bool) (k : Nat) (l : Int)
    (h : Bag (Int × List Nat)) (bs : List (Nat × Int × Bag (Int × List Nat))) :
    evalBuckets Y (insertBucket k l h bs) =
      (if Y k then l + h.sumWith (termEval Y) else 0) + evalBuckets Y bs := by
  induction bs with
  | nil => simp [insertBucket, evalBuckets]
  | cons b r2 ih =>
    rcases b with ⟨k2, l2, h2⟩
    simp only [insertBucket]
    by_cases h1 : k < k2
    · simp only [h1, ↓reduceIte, evalBuckets, List.map_cons, List.sum_cons]
    · simp only [h1, ↓reduceIte]
      by_cases h2_lt : k2 < k
      · simp only [h2_lt, ↓reduceIte]
        have hcons : evalBuckets Y ((k2, l2, h2) :: insertBucket k l h r2) =
            (if Y k2 then l2 + h2.sumWith (termEval Y) else 0) +
              evalBuckets Y (insertBucket k l h r2) := rfl
        have hcons2 : evalBuckets Y ((k2, l2, h2) :: r2) =
            (if Y k2 then l2 + h2.sumWith (termEval Y) else 0) + evalBuckets Y r2 := rfl
        rw [hcons, ih, hcons2]
        ring
      · have heq : k = k2 := by omega
        subst heq
        simp only [h2_lt, ↓reduceIte, evalBuckets, List.map_cons, List.sum_cons, Bag.sumWith_append]
        by_cases hYk : Y k = true
        · simp only [hYk, ↓reduceIte]
          ring
        · simp only [hYk, Bool.false_eq_true, ↓reduceIte]
          ring

private theorem evalBuckets_mergeBuckets (Y : Nat → Bool)
    (b1 b2 : List (Nat × Int × Bag (Int × List Nat))) :
    evalBuckets Y (mergeBuckets b1 b2) = evalBuckets Y b1 + evalBuckets Y b2 := by
  have hfold : ∀ acc : List (Nat × Int × Bag (Int × List Nat)),
      evalBuckets Y (b1.foldl (fun a b ↦ insertBucket b.1 b.2.1 b.2.2 a) acc) =
        evalBuckets Y b1 + evalBuckets Y acc := by
    induction b1 with
    | nil => intro acc; simp [evalBuckets]
    | cons b r1 ih =>
      intro acc
      rw [List.foldl_cons, ih, evalBuckets_insertBucket]
      simp only [evalBuckets, List.map_cons, List.sum_cons]
      ring
  exact hfold b2

@[simp]
theorem BucketState.eval_empty (Y : Nat → Bool) : BucketState.empty.eval Y = 0 := by
  simp [BucketState.eval, BucketState.empty, evalBuckets]

@[simp]
theorem BucketState.eval_add (Y : Nat → Bool) (a b : BucketState) :
    (a.add b).eval Y = a.eval Y + b.eval Y := by
  simp only [BucketState.eval, BucketState.add, evalBuckets_mergeBuckets]
  ring

theorem BucketState.eval_ofTerm (Y : Nat → Bool) (c : Int) (L : List Nat) :
    (BucketState.ofTerm c L).eval Y = if L.all Y then c else 0 := by
  unfold BucketState.ofTerm
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    match L with
    | [] => simp [BucketState.eval, evalBuckets]
    | [k] =>
      simp only [BucketState.eval, evalBuckets, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Bag.sumWith, add_zero, zero_add, List.all_cons, List.all_nil, Bool.and_true]
    | k :: j :: t =>
      simp only [BucketState.eval, evalBuckets, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Bag.sumWith, termEval, zero_add, add_zero, List.all_cons]
      by_cases hYk : Y k = true
      · by_cases hYj : Y j = true
        · by_cases hYt : t.all Y = true
          · simp [hYk, hYj, hYt]
          · simp [hYk, hYj, hYt]
        · simp [hYk, hYj]
      · simp [hYk]

theorem BucketState.eval_reduceBag (Y : Nat → Bool) (b : Bag (Int × List Nat)) :
    (reduceBag b).eval Y = b.sumWith (termEval Y) := by
  induction b with
  | empty => simp [reduceBag, Bag.sumWith]
  | leaf x =>
    rcases x with ⟨c, L⟩
    simpa [reduceBag, Bag.sumWith, termEval] using BucketState.eval_ofTerm Y c L
  | node l r ihl ihr =>
    simp [reduceBag, Bag.sumWith, ihl, ihr]

theorem BucketState.eval_stepBucket (Y : Nat → Bool) (k : Nat) (s : BucketState) :
    (stepBucket k (Y k) s).eval Y = s.eval Y := by
  unfold stepBucket
  cases hs : s.buckets with
  | nil => simp [BucketState.eval, hs]
  | cons b rest =>
    rcases b with ⟨k', lin, hi⟩
    by_cases hk : k' = k
    · subst hk
      cases hY : Y k'
      · simp [BucketState.eval, evalBuckets, hs, hY]
      · simp only [↓reduceIte, BucketState.eval_add, BucketState.eval_reduceBag]
        simp only [BucketState.eval, evalBuckets, hs, List.map_cons, List.sum_cons, hY, ↓reduceIte]
        ring
    · simp [hk, BucketState.eval, hs]

private theorem all_sortInsert (Y : Nat → Bool) (x : Nat) (L : List Nat) :
    (sortInsert x L).all Y = (Y x && L.all Y) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.and_eq_true, mem_sortInsert]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl), fun z hz ↦ h z (Or.inr hz)⟩
  · rintro ⟨hx, hL⟩ z (rfl | hz)
    · exact hx
    · exact hL z hz

private theorem all_sortUnique (Y : Nat → Bool) (L : List Nat) :
    (sortUnique L).all Y = L.all Y := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, mem_sortUnique]

private theorem eval_pairBuckets (Y : Nat → Bool) (xs : List BucketState) :
    ((pairBuckets xs).map (BucketState.eval Y)).sum = (xs.map (BucketState.eval Y)).sum := by
  match xs with
  | [] => rfl
  | [x] => rfl
  | a :: b :: rest =>
    simp only [pairBuckets, List.map_cons, List.sum_cons, BucketState.eval_add,
      eval_pairBuckets Y rest]
    ring

private theorem eval_combineListFuel (Y : Nat → Bool) (fuel : Nat) (xs : List BucketState) :
    (combineListFuel fuel xs).eval Y = (xs.map (BucketState.eval Y)).sum := by
  induction fuel generalizing xs with
  | zero =>
    match xs with
    | [] => simp [combineListFuel]
    | [x] => simp [combineListFuel]
    | a :: b :: rest =>
      have hfold : ∀ (init : BucketState) (ys : List BucketState),
          (ys.foldl BucketState.add init).eval Y =
            init.eval Y + (ys.map (BucketState.eval Y)).sum := by
        intro init ys
        induction ys generalizing init with
        | nil => simp
        | cons y ys ih => simp [List.foldl_cons, ih, add_assoc]
      simpa [combineListFuel] using hfold BucketState.empty (a :: b :: rest)
  | succ fuel ih =>
    match xs with
    | [] => simp [combineListFuel]
    | [x] => simp [combineListFuel]
    | a :: b :: rest =>
      simpa [combineListFuel, eval_pairBuckets] using ih (pairBuckets (a :: b :: rest))

/-- Boolean indicator function on `Nat` corresponding to a finite subset `Y' : Finset (Fin m)`. -/
def finsetToBool {m : Nat} (Y' : Finset (Fin m)) (k : Nat) : Bool :=
  if h : k < m then decide ((⟨k, h⟩ : Fin m) ∈ Y') else false

private theorem finMap_all_finsetToBool {m : Nat} (Y' : Finset (Fin m)) (L : List (Fin m)) :
    (L.map Fin.val).all (finsetToBool Y') = true ↔ ∀ i ∈ L, i ∈ Y' := by
  simp only [List.all_eq_true, List.mem_map]
  constructor
  · intro h i hi
    have hi' := h i.val ⟨i, hi, rfl⟩
    simpa [finsetToBool, i.isLt] using hi'
  · rintro h k ⟨i, hi, rfl⟩
    simpa [finsetToBool, i.isLt] using h i hi

/-- Evaluation identity for `bucketStateOfChunks` on any `Y' : Finset (Fin m)`. -/
theorem BucketState.eval_bucketStateOfChunks {m : Nat} (i₀ : Fin m) (D : Int)
    (chunks : List (List (DualCongruenceRow m))) (Y' : Finset (Fin m)) :
    (bucketStateOfChunks i₀ D chunks).eval (finsetToBool Y') =
      (if i₀ ∈ Y' then D else 0) +
        (chunks.flatten.map fun r ↦
          r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y' then (1 : Int) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ Y' then (1 : Int) else 0))).sum := by
  let Y := finsetToBool Y'
  have hobj : (BucketState.ofTerm D [i₀.val]).eval Y = if i₀ ∈ Y' then D else 0 := by
    rw [BucketState.eval_ofTerm]
    have hY : ([i₀.val].all Y = true) ↔ i₀ ∈ Y' := by simp [Y, finsetToBool, i₀.isLt]
    simp only [hY]
  have hrow : ∀ r : DualCongruenceRow m,
      ((BucketState.ofTerm r.coeff (sortUnique (r.lhs.map Fin.val))).add
        (BucketState.ofTerm (-r.coeff) (sortUnique (r.rhs.map Fin.val)))).eval Y =
      r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y' then (1 : Int) else 0) -
        (if ∀ i ∈ r.rhs, i ∈ Y' then (1 : Int) else 0)) := by
    intro r
    rw [BucketState.eval_add, BucketState.eval_ofTerm, BucketState.eval_ofTerm,
      all_sortUnique, all_sortUnique]
    have hlhs : ((r.lhs.map Fin.val).all Y = true) ↔ ∀ i ∈ r.lhs, i ∈ Y' :=
      finMap_all_finsetToBool Y' r.lhs
    have hrhs : ((r.rhs.map Fin.val).all Y = true) ↔ ∀ i ∈ r.rhs, i ∈ Y' :=
      finMap_all_finsetToBool Y' r.rhs
    simp only [hlhs, hrhs]
    split_ifs <;> ring
  unfold bucketStateOfChunks
  rw [BucketState.eval_add, hobj, eval_combineListFuel]
  congr 1
  rw [List.map_map]
  simp only [Function.comp_def, eval_combineListFuel, List.map_map]
  induction chunks with
  | nil => simp
  | cons ch cs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append,
      ih]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun r _ ↦ hrow r)

/-- Key-ordering and index-range invariant for `BucketState` starting at depth `k`. -/
def BucketInv (k m : Nat) (s : BucketState) : Prop :=
  (s.buckets.map Prod.fst).Pairwise (· < ·) ∧
  ∀ b ∈ s.buckets, k ≤ b.1 ∧ b.1 < m ∧
    b.2.2.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, b.1 < j ∧ j < m)

private theorem bucketInv_empty (k m : Nat) : BucketInv k m BucketState.empty := by
  simp [BucketInv, BucketState.empty]

private theorem fst_mem_insertBucket (k1 : Nat) (l1 : Int) (h1 : Bag (Int × List Nat))
    (bs : List (Nat × Int × Bag (Int × List Nat))) (z : Nat) :
    z ∈ (insertBucket k1 l1 h1 bs).map Prod.fst ↔ z = k1 ∨ z ∈ bs.map Prod.fst := by
  induction bs with
  | nil => simp [insertBucket]
  | cons b2 r2 ih =>
    rcases b2 with ⟨k2, l2, h2⟩
    simp only [insertBucket]
    split_ifs with hlt1 hlt2
    · simp
    · simp only [List.map_cons, List.mem_cons, ih]
      tauto
    · have heq : k1 = k2 := by omega
      subst heq
      simp

private theorem bucketInv_insertBucket {k m k1 : Nat} {l1 : Int} {h1 : Bag (Int × List Nat)}
    (hk1 : k ≤ k1 ∧ k1 < m)
    (hh1 : h1.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, k1 < j ∧ j < m))
    {bs : List (Nat × Int × Bag (Int × List Nat))}
    (hbs_pw : (bs.map Prod.fst).Pairwise (· < ·))
    (hbs_mem : ∀ b ∈ bs, k ≤ b.1 ∧ b.1 < m ∧
      b.2.2.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, b.1 < j ∧ j < m)) :
    (insertBucket k1 l1 h1 bs |>.map Prod.fst).Pairwise (· < ·) ∧
    ∀ b ∈ insertBucket k1 l1 h1 bs, k ≤ b.1 ∧ b.1 < m ∧
      b.2.2.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, b.1 < j ∧ j < m) := by
  induction bs with
  | nil =>
    simp [insertBucket, hk1, hh1]
  | cons b2 r2 ih =>
    rcases b2 with ⟨k2, l2, h2⟩
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at hbs_pw hbs_mem
    have hb2 := hbs_mem (k2, l2, h2) (Or.inl rfl)
    have hr2_mem : ∀ b ∈ r2, k ≤ b.1 ∧ b.1 < m ∧
        b.2.2.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, b.1 < j ∧ j < m) :=
      fun b hb ↦ hbs_mem b (Or.inr hb)
    have ih' := ih hbs_pw.2 hr2_mem
    simp only [insertBucket]
    split_ifs with hlt1 hlt2
    · refine ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hbs_pw⟩, ?_⟩
      · rcases hz with _ | ⟨_, hz⟩
        · exact hlt1
        · exact lt_trans hlt1 (hbs_pw.1 z hz)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨hk1.1, hk1.2, hh1⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact hb2
          · exact hr2_mem b hb
    · refine ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih'.1⟩, ?_⟩
      · rw [fst_mem_insertBucket] at hz
        rcases hz with rfl | hz
        · exact hlt2
        · exact hbs_pw.1 z hz
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hb2
        · exact ih'.2 b hb
    · have heq : k1 = k2 := by omega
      subst heq
      refine ⟨List.pairwise_cons.mpr hbs_pw, fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hk1.1, hk1.2, Bag.all_append hh1 hb2.2.2⟩
      · exact hr2_mem b hb

private theorem bucketInv_add {k m : Nat} {a b : BucketState}
    (ha : BucketInv k m a) (hb : BucketInv k m b) : BucketInv k m (a.add b) := by
  have hfold : ∀ (bs1 bs2 : List (Nat × Int × Bag (Int × List Nat))),
      (bs1.map Prod.fst).Pairwise (· < ·) →
      (∀ x ∈ bs1, k ≤ x.1 ∧ x.1 < m ∧
        x.2.2.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, x.1 < j ∧ j < m)) →
      (bs2.map Prod.fst).Pairwise (· < ·) →
      (∀ x ∈ bs2, k ≤ x.1 ∧ x.1 < m ∧
        x.2.2.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, x.1 < j ∧ j < m)) →
      ((bs1.foldl (fun acc x ↦ insertBucket x.1 x.2.1 x.2.2 acc) bs2).map Prod.fst).Pairwise
        (· < ·) ∧
      ∀ x ∈ bs1.foldl (fun acc x ↦ insertBucket x.1 x.2.1 x.2.2 acc) bs2,
        k ≤ x.1 ∧ x.1 < m ∧
          x.2.2.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, x.1 < j ∧ j < m) := by
    intro bs1 bs2 hpw1 hmem1 hpw2 hmem2
    induction bs1 generalizing bs2 with
    | nil => exact ⟨hpw2, hmem2⟩
    | cons x xs ih =>
      simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at hpw1 hmem1
      have hx := hmem1 x (Or.inl rfl)
      have hres := bucketInv_insertBucket (l1 := x.2.1) ⟨hx.1, hx.2.1⟩ hx.2.2 hpw2 hmem2
      exact ih _ hpw1.2 (fun y hy ↦ hmem1 y (Or.inr hy)) hres.1 hres.2
  exact hfold a.buckets b.buckets ha.1 ha.2 hb.1 hb.2

private theorem bucketInv_ofTerm {k m : Nat} (c : Int) (L : List Nat)
    (hL_pw : L.Pairwise (· < ·)) (hL_rng : ∀ j ∈ L, k ≤ j ∧ j < m) :
    BucketInv k m (BucketState.ofTerm c L) := by
  unfold BucketState.ofTerm
  by_cases hc : c = 0
  · simp [hc, bucketInv_empty]
  · simp only [hc, ↓reduceIte]
    match L with
    | [] => simp [BucketInv]
    | [x] =>
      have hx := hL_rng x (by simp)
      simp [BucketInv, Bag.All, hx]
    | x :: y :: t =>
      simp only [List.pairwise_cons] at hL_pw
      have hx := hL_rng x (by simp)
      refine ⟨by simp, fun b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      refine ⟨hx.1, hx.2, ?_⟩
      refine ⟨List.pairwise_cons.mpr hL_pw.2, fun j hj ↦ ⟨hL_pw.1 j hj, (hL_rng j ?_).2⟩⟩
      simp [hj]

private theorem bucketInv_pairBuckets {k m : Nat} {xs : List BucketState}
    (hxs : ∀ s ∈ xs, BucketInv k m s) :
    ∀ s ∈ pairBuckets xs, BucketInv k m s := by
  match xs with
  | [] => intro s hs; cases hs
  | [x] => intro s hs; exact hxs s hs
  | a :: b :: rest =>
    intro s hs
    simp only [pairBuckets, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact bucketInv_add (hxs a (by simp)) (hxs b (by simp))
    · exact bucketInv_pairBuckets (fun y hy ↦ hxs y (by simp [hy])) s hs

private theorem bucketInv_combineListFuel {k m : Nat} (fuel : Nat) (xs : List BucketState)
    (hxs : ∀ s ∈ xs, BucketInv k m s) :
    BucketInv k m (combineListFuel fuel xs) := by
  induction fuel generalizing xs with
  | zero =>
    match xs with
    | [] => exact bucketInv_empty k m
    | [x] => exact hxs x (by simp)
    | a :: b :: rest =>
      have hfold : ∀ (init : BucketState) (ys : List BucketState),
          BucketInv k m init → (∀ s ∈ ys, BucketInv k m s) →
          BucketInv k m (ys.foldl BucketState.add init) := by
        intro init ys hinit hys
        induction ys generalizing init with
        | nil => exact hinit
        | cons y ys ih =>
          exact ih _ (bucketInv_add hinit (hys y (by simp))) (fun s hs ↦ hys s (by simp [hs]))
      exact hfold BucketState.empty (a :: b :: rest) (bucketInv_empty k m) hxs
  | succ fuel ih =>
    match xs with
    | [] => exact bucketInv_empty k m
    | [x] => exact hxs x (by simp)
    | a :: b :: rest =>
      exact ih (pairBuckets (a :: b :: rest)) (bucketInv_pairBuckets hxs)

private theorem bucketInv_bucketStateOfChunks {m : Nat} (i₀ : Fin m) (D : Int)
    (chunks : List (List (DualCongruenceRow m))) :
    BucketInv 0 m (bucketStateOfChunks i₀ D chunks) := by
  unfold bucketStateOfChunks
  refine bucketInv_add (bucketInv_ofTerm D [i₀.val] (by simp) (fun j hj ↦ by simp_all [i₀.isLt]))
    (bucketInv_combineListFuel 12 _ fun s hs ↦ ?_)
  simp only [List.mem_map] at hs
  obtain ⟨ch, _, rfl⟩ := hs
  refine bucketInv_combineListFuel 8 _ fun t ht ↦ ?_
  simp only [List.mem_map] at ht
  obtain ⟨r, _, rfl⟩ := ht
  refine bucketInv_add
    (bucketInv_ofTerm r.coeff _ (pairwise_sortUnique _) fun j hj ↦ by
      rw [mem_sortUnique, List.mem_map] at hj
      obtain ⟨i, _, rfl⟩ := hj
      exact ⟨Nat.zero_le _, i.isLt⟩)
    (bucketInv_ofTerm (-r.coeff) _ (pairwise_sortUnique _) fun j hj ↦ by
      rw [mem_sortUnique, List.mem_map] at hj
      obtain ⟨i, _, rfl⟩ := hj
      exact ⟨Nat.zero_le _, i.isLt⟩)

private theorem bucketInv_reduceBag {k m : Nat} (b : Bag (Int × List Nat))
    (hb : b.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, k ≤ j ∧ j < m)) :
    BucketInv k m (reduceBag b) := by
  induction b with
  | empty => exact bucketInv_empty k m
  | leaf x => exact bucketInv_ofTerm x.1 x.2 hb.1 hb.2
  | node l r ihl ihr => exact bucketInv_add (ihl hb.1) (ihr hb.2)

private theorem bucketInv_stepBucket {k m : Nat} (inSet : Bool) {s : BucketState}
    (hs : BucketInv k m s) : BucketInv (k + 1) m (stepBucket k inSet s) := by
  unfold stepBucket
  cases hsb : s.buckets with
  | nil =>
    refine ⟨by simp [hsb], fun b hb ↦ ?_⟩
    rw [hsb] at hb
    cases hb
  | cons b rest =>
    rcases b with ⟨k', lin, hi⟩
    have hpw : (k' < ·) |> fun P ↦ ∀ z ∈ rest.map Prod.fst, P z := by
      have hpw0 := hs.1
      rw [hsb, List.map_cons, List.pairwise_cons] at hpw0
      exact hpw0.1
    have hpw_rest : (rest.map Prod.fst).Pairwise (· < ·) := by
      have hpw0 := hs.1
      rw [hsb, List.map_cons, List.pairwise_cons] at hpw0
      exact hpw0.2
    have hb_mem : k ≤ k' ∧ k' < m ∧
        hi.All (fun t ↦ t.2.Pairwise (· < ·) ∧ ∀ j ∈ t.2, k' < j ∧ j < m) :=
      hs.2 (k', lin, hi) (by simp [hsb])
    have hrest_inv : BucketInv (k + 1) m ⟨s.const, rest⟩ := by
      refine ⟨hpw_rest, fun x hx ↦ ?_⟩
      have hx0 := hs.2 x (by simp [hsb, hx])
      have hk'_lt : k' < x.1 := hpw x.1 (List.mem_map_of_mem hx)
      exact ⟨by omega, hx0.2⟩
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte]
      cases inSet
      · exact hrest_inv
      · refine bucketInv_add hrest_inv (bucketInv_reduceBag hi ?_)
        exact hb_mem.2.2.mono fun t ht ↦
          ⟨ht.1, fun j hj ↦ ⟨Nat.succ_le_of_lt (ht.2 j hj).1, (ht.2 j hj).2⟩⟩
    · simp only [hk, ↓reduceIte]
      refine ⟨hs.1, fun x hx ↦ ?_⟩
      have hx0 := hs.2 x hx
      rw [hsb, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨by omega, hx0.2⟩
      · have hk'_lt : k' < x.1 := hpw x.1 (List.mem_map_of_mem hx)
        exact ⟨by omega, hx0.2⟩

/-- Forbidden-configuration avoidance predicate on boolean maps `Nat → Bool`. -/
def AvoidsListConfigsNat (tris : List (List Nat)) (Y : Nat → Bool) : Prop :=
  ∀ T ∈ tris, ∃ i ∈ T, Y i = false

theorem avoidsListConfigsNat_finsetToBool {m : Nat} (tris : List (List Nat))
    (Y' : Finset (Fin m)) :
    AvoidsListConfigs tris Y' ↔ AvoidsListConfigsNat tris (finsetToBool Y') := by
  constructor
  · intro h T hT
    obtain ⟨i, hiT, hiY⟩ := h T hT
    refine ⟨i, hiT, ?_⟩
    by_cases him : i < m
    · simp [finsetToBool, him, hiY him]
    · simp [finsetToBool, him]
  · intro h T hT
    obtain ⟨i, hiT, hiY⟩ := h T hT
    refine ⟨i, hiT, fun him ↦ ?_⟩
    simp only [finsetToBool, him, ↓reduceDIte, decide_eq_false_iff_not] at hiY
    exact hiY

private theorem false_of_tris_any_isEmpty {tris : List (List Nat)} {Y : Nat → Bool}
    (hY : AvoidsListConfigsNat tris Y) (h_empty : tris.any List.isEmpty = true) : False := by
  rw [List.any_eq_true] at h_empty
  obtain ⟨T, hT, hT_empty⟩ := h_empty
  obtain ⟨i, hiT, _⟩ := hY T hT
  rw [List.isEmpty_iff] at hT_empty
  subst hT_empty
  cases hiT

private theorem false_of_stepTrisAt_none_nat {k : Nat} (inSet : Bool)
    {tris : List (List Nat)} {Y : Nat → Bool} (hY : AvoidsListConfigsNat tris Y)
    (hin : inSet = true → Y k = true) (hstep : stepTrisAt k inSet tris = none) : False := by
  rw [stepTrisAt_def] at hstep
  by_cases h_empty : tris.any List.isEmpty = true
  · exact false_of_tris_any_isEmpty hY h_empty
  · simp only [h_empty, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases h_in : inSet = true
    · simp only [h_in, ↓reduceIte] at hstep
      split_ifs at hstep with h_empty'
      rw [List.any_eq_true] at h_empty'
      obtain ⟨T', hT', hT'_empty⟩ := h_empty'
      rw [List.mem_map] at hT'
      obtain ⟨T, hT, rfl⟩ := hT'
      obtain ⟨i, hiT, hiY⟩ := hY T hT
      rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hT'_empty
      have h_eq : i = k := by simpa using hT'_empty i hiT
      subst h_eq
      have htrue := hin h_in
      simp_all
    · simp [h_in] at hstep

private theorem avoidsListConfigsNat_of_stepTrisAt_false {k : Nat}
    {tris trisLo : List (List Nat)} {Y : Nat → Bool} (hY : AvoidsListConfigsNat tris Y)
    (hstep : stepTrisAt k false tris = some trisLo) : AvoidsListConfigsNat trisLo Y := by
  rw [stepTrisAt_def] at hstep
  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
  split_ifs at hstep
  cases hstep
  intro T hT
  rw [List.mem_filter] at hT
  exact hY T hT.1

private theorem avoidsListConfigsNat_of_stepTrisAt_true {k : Nat}
    {tris trisHi : List (List Nat)} {Y : Nat → Bool} (hY : AvoidsListConfigsNat tris Y)
    (hkY : Y k = true) (hstep : stepTrisAt k true tris = some trisHi) :
    AvoidsListConfigsNat trisHi Y := by
  rw [stepTrisAt_def] at hstep
  simp only [↓reduceIte] at hstep
  split_ifs at hstep
  cases hstep
  intro T hT
  rw [List.mem_map] at hT
  obtain ⟨T₀, hT₀, rfl⟩ := hT
  obtain ⟨i, hiT₀, hiY⟩ := hY T₀ hT₀
  refine ⟨i, List.mem_filter.mpr ⟨hiT₀, ?_⟩, hiY⟩
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  simp_all

private theorem eval_le_of_checkBucketsFuel {rhs : Int} {fuel k m : Nat} {s : BucketState}
    {tris : List (List Nat)} {Y : Nat → Bool}
    (hs : BucketInv k m s) (hcheck : checkBucketsFuel rhs fuel k m s tris = true)
    (hY : AvoidsListConfigsNat tris Y) :
    s.eval Y ≤ rhs := by
  induction fuel generalizing k s tris with
  | zero =>
    unfold checkBucketsFuel at hcheck
    split_ifs at hcheck with h_empty
    · exact absurd h_empty (fun h ↦ false_of_tris_any_isEmpty hY h)
    · rw [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hcheck
      simpa [BucketState.eval, evalBuckets, hcheck.1] using hcheck.2
  | succ fuel ih =>
    unfold checkBucketsFuel at hcheck
    split_ifs at hcheck with h_empty h_buckets hk
    · exact absurd h_empty (fun h ↦ false_of_tris_any_isEmpty hY h)
    · rw [List.isEmpty_iff] at h_buckets
      rw [decide_eq_true_eq] at hcheck
      simpa [BucketState.eval, evalBuckets, h_buckets] using hcheck
    · rw [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hlo, hhi⟩
      rw [← BucketState.eval_stepBucket Y k s]
      cases hYk : Y k
      · cases hstep : stepTrisAt k false tris with
        | none => exact absurd hstep (fun h ↦ false_of_stepTrisAt_none_nat false hY (by simp) h)
        | some trisLo =>
          rw [hstep] at hlo
          exact ih (bucketInv_stepBucket false hs) hlo
            (avoidsListConfigsNat_of_stepTrisAt_false hY hstep)
      · cases hstep : stepTrisAt k true tris with
        | none =>
          exact absurd hstep (fun h ↦ false_of_stepTrisAt_none_nat true hY (fun _ ↦ hYk) h)
        | some trisHi =>
          rw [hstep] at hhi
          exact ih (bucketInv_stepBucket true hs) hhi
            (avoidsListConfigsNat_of_stepTrisAt_true hY hYk hstep)

/-- Soundness of `checkBucketPrefix`: if `checkBucketPrefix rhs m bits s tris = true` and `Y`
agrees with `bits` on indices `< bits.length`, obeys `AvoidsListConfigsNat tris Y`, and
`BucketInv 0 m s` holds, then `s.eval Y ≤ rhs`. -/
theorem BucketState.eval_le_of_checkBucketPrefix {rhs : Int} {m : Nat} {bits : List Bool}
    {s : BucketState} {tris : List (List Nat)} {Y : Nat → Bool}
    (hs : BucketInv 0 m s)
    (hcheck : checkBucketPrefix rhs m bits s tris = true)
    (hY : AvoidsListConfigsNat tris Y)
    (hbits : ∀ j : Fin bits.length, Y j.val = bits[j]) :
    s.eval Y ≤ rhs := by
  have hgo : ∀ (k : Nat) (s' : BucketState) (tris' : List (List Nat)) (bs : List Bool),
      BucketInv k m s' →
      checkBucketPrefixGo rhs m k s' tris' bs = true →
      AvoidsListConfigsNat tris' Y →
      (∀ j : Fin bs.length, Y (k + j.val) = bs[j]) →
      s'.eval Y ≤ rhs := by
    intro k s' tris' bs
    induction bs generalizing k s' tris' with
    | nil =>
      intro hs' hchk hY' _
      exact eval_le_of_checkBucketsFuel hs' hchk hY'
    | cons b rest ih =>
      intro hs' hchk hY' h_agree
      have hYk : Y k = b := by simpa using h_agree ⟨0, by simp⟩
      simp only [checkBucketPrefixGo] at hchk
      cases hstep : stepTrisAt k b tris' with
      | none =>
        exact absurd hstep
          (fun h ↦ false_of_stepTrisAt_none_nat b hY' (fun hb ↦ hYk.trans hb) h)
      | some trisNext =>
        rw [hstep] at hchk
        have hYnext : AvoidsListConfigsNat trisNext Y := by
          cases b
          · exact avoidsListConfigsNat_of_stepTrisAt_false hY' hstep
          · exact avoidsListConfigsNat_of_stepTrisAt_true hY' hYk hstep
        have h_agree_rest : ∀ j : Fin rest.length, Y ((k + 1) + j.val) = rest[j] := by
          intro j
          have := h_agree ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          simpa [Nat.add_assoc, Nat.add_comm 1 j.val] using this
        have h_le := ih (k + 1) (stepBucket k b s') trisNext (bucketInv_stepBucket b hs')
          hchk hYnext h_agree_rest
        rwa [← hYk, BucketState.eval_stepBucket] at h_le
  exact hgo 0 s tris bits hs hcheck hY (fun j ↦ by simpa using hbits j)

/-- Combine 8 depth-3 prefix-split checks (`bits.length = 3`) into a universal score bound. -/
theorem checkBucketPrefix_all3 {rhs : Int} {m : Nat} {s : BucketState} {tris : List (List Nat)}
    (hs : BucketInv 0 m s)
    (h000 : checkBucketPrefix rhs m [false, false, false] s tris = true)
    (h001 : checkBucketPrefix rhs m [false, false, true] s tris = true)
    (h010 : checkBucketPrefix rhs m [false, true, false] s tris = true)
    (h011 : checkBucketPrefix rhs m [false, true, true] s tris = true)
    (h100 : checkBucketPrefix rhs m [true, false, false] s tris = true)
    (h101 : checkBucketPrefix rhs m [true, false, true] s tris = true)
    (h110 : checkBucketPrefix rhs m [true, true, false] s tris = true)
    (h111 : checkBucketPrefix rhs m [true, true, true] s tris = true)
    {Y : Nat → Bool} (hY : AvoidsListConfigsNat tris Y) :
    s.eval Y ≤ rhs := by
  have hbits : ∃ bits : List Bool,
      checkBucketPrefix rhs m bits s tris = true ∧ ∀ j : Fin bits.length, Y j.val = bits[j] := by
    cases h0 : Y 0 <;> cases h1 : Y 1 <;> cases h2 : Y 2
    · exact ⟨[false, false, false], h000, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨[false, false, true], h001, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨[false, true, false], h010, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨[false, true, true], h011, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨[true, false, false], h100, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨[true, false, true], h101, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨[true, true, false], h110, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨[true, true, true], h111, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
  obtain ⟨bits, hchk, hagree⟩ := hbits
  exact BucketState.eval_le_of_checkBucketPrefix hs hchk hY hagree

/-- Combine 16 depth-4 prefix-split checks (`bits.length = 4`) into a universal score bound. -/
theorem checkBucketPrefix_all4 {rhs : Int} {m : Nat} {s : BucketState} {tris : List (List Nat)}
    (hs : BucketInv 0 m s)
    (h0000 : checkBucketPrefix rhs m [false, false, false, false] s tris = true)
    (h0001 : checkBucketPrefix rhs m [false, false, false, true] s tris = true)
    (h0010 : checkBucketPrefix rhs m [false, false, true, false] s tris = true)
    (h0011 : checkBucketPrefix rhs m [false, false, true, true] s tris = true)
    (h0100 : checkBucketPrefix rhs m [false, true, false, false] s tris = true)
    (h0101 : checkBucketPrefix rhs m [false, true, false, true] s tris = true)
    (h0110 : checkBucketPrefix rhs m [false, true, true, false] s tris = true)
    (h0111 : checkBucketPrefix rhs m [false, true, true, true] s tris = true)
    (h1000 : checkBucketPrefix rhs m [true, false, false, false] s tris = true)
    (h1001 : checkBucketPrefix rhs m [true, false, false, true] s tris = true)
    (h1010 : checkBucketPrefix rhs m [true, false, true, false] s tris = true)
    (h1011 : checkBucketPrefix rhs m [true, false, true, true] s tris = true)
    (h1100 : checkBucketPrefix rhs m [true, true, false, false] s tris = true)
    (h1101 : checkBucketPrefix rhs m [true, true, false, true] s tris = true)
    (h1110 : checkBucketPrefix rhs m [true, true, true, false] s tris = true)
    (h1111 : checkBucketPrefix rhs m [true, true, true, true] s tris = true)
    {Y : Nat → Bool} (hY : AvoidsListConfigsNat tris Y) :
    s.eval Y ≤ rhs := by
  have hbits : ∃ bits : List Bool,
      checkBucketPrefix rhs m bits s tris = true ∧ ∀ j : Fin bits.length, Y j.val = bits[j] := by
    cases h0 : Y 0 <;> cases h1 : Y 1 <;> cases h2 : Y 2 <;> cases h3 : Y 3
    · exact ⟨[false, false, false, false], h0000,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[false, false, false, true], h0001,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[false, false, true, false], h0010,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[false, false, true, true], h0011,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[false, true, false, false], h0100,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[false, true, false, true], h0101,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[false, true, true, false], h0110,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[false, true, true, true], h0111,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[true, false, false, false], h1000,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[true, false, false, true], h1001,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[true, false, true, false], h1010,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[true, false, true, true], h1011,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[true, true, false, false], h1100,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[true, true, false, true], h1101,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[true, true, true, false], h1110,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨[true, true, true, true], h1111,
        fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩
  obtain ⟨bits, hchk, hagree⟩ := hbits
  exact BucketState.eval_le_of_checkBucketPrefix hs hchk hY hagree

/-- Upper bound on `finiteProbeLPVal` from a `BucketState` dual score bound on
`AvoidsListConfigsNat` functions `Y : Nat → Bool`. -/
theorem finiteProbeLPVal_le_of_dualBuckets {α : Type*}
    {Congr : Finset α → Finset α → Prop} {F : Set (Finset α)} {X : Finset α} {x₀ : α}
    {m : Nat} (pts : Fin m → α) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (hrhs : 0 ≤ rhs)
    (chunks : List (List (DualCongruenceRow m)))
    (hrows_mem : ∀ r ∈ chunks.flatten,
      (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ chunks.flatten, ∀ U V : Finset α,
      (U : Set α) = pts '' (r.lhs.toFinset : Set (Fin m)) →
      (V : Set α) = pts '' (r.rhs.toFinset : Set (Fin m)) → Congr U V)
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (hscore : ∀ Y : Nat → Bool, AvoidsListConfigsNat tris Y →
      (bucketStateOfChunks i₀ D chunks).eval Y ≤ rhs) :
    finiteProbeLPVal Congr F X x₀ ≤ (rhs : ℝ) / D := by
  refine Real.sSup_le ?_ (div_nonneg (by exact_mod_cast hrhs) (Int.cast_pos.mpr hD).le)
  rintro _ ⟨γ, hγ, rfl⟩
  refine hγ.gammaAgg_le_of_scoreBound pts i₀ hi₀ hD chunks.flatten hrows_mem hrows_congr tris htris
    fun Y' hY' ↦ ?_
  rw [← BucketState.eval_bucketStateOfChunks i₀ D chunks Y']
  exact hscore (finsetToBool Y') ((avoidsListConfigsNat_finsetToBool tris Y').mp hY')

/-- Upper bound on `probeLPVal` from a `BucketState` dual score bound on `AvoidsListConfigsNat`
functions `Y : Nat → Bool`. -/
theorem probeLPVal_le_of_dualBuckets {G S : Type*} [SMul G S]
    {F : Set (Finset S)} {X : Finset S} {x₀ : S}
    {m : Nat} (pts : Fin m → S) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (hrhs : 0 ≤ rhs)
    (chunks : List (List (DualCongruenceRow m)))
    (hrows_mem : ∀ r ∈ chunks.flatten,
      (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ chunks.flatten,
      ∃ h : G, (pts '' (r.rhs.toFinset : Set (Fin m))) =
        (h • ·) '' (pts '' (r.lhs.toFinset : Set (Fin m))))
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (hscore : ∀ Y : Nat → Bool, AvoidsListConfigsNat tris Y →
      (bucketStateOfChunks i₀ D chunks).eval Y ≤ rhs) :
    probeLPVal G F X x₀ ≤ (rhs : ℝ) / D := by
  rw [probeLPVal_eq_finiteProbeLPVal]
  exact finiteProbeLPVal_le_of_dualBuckets pts i₀ hi₀ hD hrhs chunks hrows_mem
    (fun r hr U V hU hV ↦ hU ▸ hV ▸ hrows_congr r hr) tris htris hscore

/-- Upper bound on `probeLPVal` certified by 8 depth-3 prefix-split `checkBucketPrefix`
checks on `init = bucketStateOfChunks i₀ D chunks`. -/
theorem probeLPVal_le_of_dualBuckets3 {G S : Type*} [SMul G S]
    {F : Set (Finset S)} {X : Finset S} {x₀ : S}
    {m : Nat} (pts : Fin m → S) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (hrhs : 0 ≤ rhs)
    (chunks : List (List (DualCongruenceRow m))) (init : BucketState)
    (hinit : init = bucketStateOfChunks i₀ D chunks)
    (hrows_mem : ∀ r ∈ chunks.flatten,
      (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ chunks.flatten,
      ∃ h : G, (pts '' (r.rhs.toFinset : Set (Fin m))) =
        (h • ·) '' (pts '' (r.lhs.toFinset : Set (Fin m))))
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (h000 : checkBucketPrefix rhs m [false, false, false] init tris = true)
    (h001 : checkBucketPrefix rhs m [false, false, true] init tris = true)
    (h010 : checkBucketPrefix rhs m [false, true, false] init tris = true)
    (h011 : checkBucketPrefix rhs m [false, true, true] init tris = true)
    (h100 : checkBucketPrefix rhs m [true, false, false] init tris = true)
    (h101 : checkBucketPrefix rhs m [true, false, true] init tris = true)
    (h110 : checkBucketPrefix rhs m [true, true, false] init tris = true)
    (h111 : checkBucketPrefix rhs m [true, true, true] init tris = true) :
    probeLPVal G F X x₀ ≤ (rhs : ℝ) / D := by
  subst hinit
  refine probeLPVal_le_of_dualBuckets pts i₀ hi₀ hD hrhs chunks hrows_mem hrows_congr tris htris
    fun Y hY ↦ checkBucketPrefix_all3 (bucketInv_bucketStateOfChunks i₀ D chunks)
      h000 h001 h010 h011 h100 h101 h110 h111 hY

/-- Upper bound on `finiteProbeLPVal` certified by 16 depth-4 prefix-split `checkBucketPrefix`
checks on `init = bucketStateOfChunks i₀ D chunks`. -/
theorem finiteProbeLPVal_le_of_dualBuckets4 {α : Type*}
    {Congr : Finset α → Finset α → Prop} {F : Set (Finset α)} {X : Finset α} {x₀ : α}
    {m : Nat} (pts : Fin m → α) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (hrhs : 0 ≤ rhs)
    (chunks : List (List (DualCongruenceRow m))) (init : BucketState)
    (hinit : init = bucketStateOfChunks i₀ D chunks)
    (hrows_mem : ∀ r ∈ chunks.flatten,
      (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ chunks.flatten, ∀ U V : Finset α,
      (U : Set α) = pts '' (r.lhs.toFinset : Set (Fin m)) →
      (V : Set α) = pts '' (r.rhs.toFinset : Set (Fin m)) → Congr U V)
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (h0000 : checkBucketPrefix rhs m [false, false, false, false] init tris = true)
    (h0001 : checkBucketPrefix rhs m [false, false, false, true] init tris = true)
    (h0010 : checkBucketPrefix rhs m [false, false, true, false] init tris = true)
    (h0011 : checkBucketPrefix rhs m [false, false, true, true] init tris = true)
    (h0100 : checkBucketPrefix rhs m [false, true, false, false] init tris = true)
    (h0101 : checkBucketPrefix rhs m [false, true, false, true] init tris = true)
    (h0110 : checkBucketPrefix rhs m [false, true, true, false] init tris = true)
    (h0111 : checkBucketPrefix rhs m [false, true, true, true] init tris = true)
    (h1000 : checkBucketPrefix rhs m [true, false, false, false] init tris = true)
    (h1001 : checkBucketPrefix rhs m [true, false, false, true] init tris = true)
    (h1010 : checkBucketPrefix rhs m [true, false, true, false] init tris = true)
    (h1011 : checkBucketPrefix rhs m [true, false, true, true] init tris = true)
    (h1100 : checkBucketPrefix rhs m [true, true, false, false] init tris = true)
    (h1101 : checkBucketPrefix rhs m [true, true, false, true] init tris = true)
    (h1110 : checkBucketPrefix rhs m [true, true, true, false] init tris = true)
    (h1111 : checkBucketPrefix rhs m [true, true, true, true] init tris = true) :
    finiteProbeLPVal Congr F X x₀ ≤ (rhs : ℝ) / D := by
  subst hinit
  refine finiteProbeLPVal_le_of_dualBuckets pts i₀ hi₀ hD hrhs chunks hrows_mem hrows_congr
    tris htris fun Y hY ↦ checkBucketPrefix_all4 (bucketInv_bucketStateOfChunks i₀ D chunks)
      h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111
      h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111 hY

/-- Upper bound on `probeLPVal` certified by 16 depth-4 prefix-split `checkBucketPrefix`
checks on `init = bucketStateOfChunks i₀ D chunks`. -/
theorem probeLPVal_le_of_dualBuckets4 {G S : Type*} [SMul G S]
    {F : Set (Finset S)} {X : Finset S} {x₀ : S}
    {m : Nat} (pts : Fin m → S) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (hrhs : 0 ≤ rhs)
    (chunks : List (List (DualCongruenceRow m))) (init : BucketState)
    (hinit : init = bucketStateOfChunks i₀ D chunks)
    (hrows_mem : ∀ r ∈ chunks.flatten,
      (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ chunks.flatten,
      ∃ h : G, (pts '' (r.rhs.toFinset : Set (Fin m))) =
        (h • ·) '' (pts '' (r.lhs.toFinset : Set (Fin m))))
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (h0000 : checkBucketPrefix rhs m [false, false, false, false] init tris = true)
    (h0001 : checkBucketPrefix rhs m [false, false, false, true] init tris = true)
    (h0010 : checkBucketPrefix rhs m [false, false, true, false] init tris = true)
    (h0011 : checkBucketPrefix rhs m [false, false, true, true] init tris = true)
    (h0100 : checkBucketPrefix rhs m [false, true, false, false] init tris = true)
    (h0101 : checkBucketPrefix rhs m [false, true, false, true] init tris = true)
    (h0110 : checkBucketPrefix rhs m [false, true, true, false] init tris = true)
    (h0111 : checkBucketPrefix rhs m [false, true, true, true] init tris = true)
    (h1000 : checkBucketPrefix rhs m [true, false, false, false] init tris = true)
    (h1001 : checkBucketPrefix rhs m [true, false, false, true] init tris = true)
    (h1010 : checkBucketPrefix rhs m [true, false, true, false] init tris = true)
    (h1011 : checkBucketPrefix rhs m [true, false, true, true] init tris = true)
    (h1100 : checkBucketPrefix rhs m [true, true, false, false] init tris = true)
    (h1101 : checkBucketPrefix rhs m [true, true, false, true] init tris = true)
    (h1110 : checkBucketPrefix rhs m [true, true, true, false] init tris = true)
    (h1111 : checkBucketPrefix rhs m [true, true, true, true] init tris = true) :
    probeLPVal G F X x₀ ≤ (rhs : ℝ) / D := by
  rw [probeLPVal_eq_finiteProbeLPVal]
  exact finiteProbeLPVal_le_of_dualBuckets4 pts i₀ hi₀ hD hrhs chunks init hinit hrows_mem
    (fun r hr U V hU hV ↦ hU ▸ hV ▸ hrows_congr r hr) tris htris
    h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111
    h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111

end DualBuckets

end MeasureTheory

end Papers.arxiv_2611_23097

