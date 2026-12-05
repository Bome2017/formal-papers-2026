module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Work-Depth Model, Parallel Primitives, and Semisort Correctness

This module formalizes the fork-join work-depth cost model and standard parallel array
primitives from Section 2.1 of Hutton and Melrod, *High Probability Work Efficient Parallel
Algorithms* (`arXiv:2603.00898`, `main.tex:213-248`), together with the semisort
contiguity predicate and deterministic correctness lemmas for radix sort and segment packing.

## Main definitions

* `Papers.arxiv_2603_00898.WorkDepth`: work and depth (span) pair for parallel computations,
  with sequential (`WorkDepth.seq`) and fork-join parallel (`WorkDepth.par`) combinators.
* `Papers.arxiv_2603_00898.ParResult` / `RandParAlg`: deterministic and randomized parallel
  algorithms carrying both output values and realized `WorkDepth` costs.
* `Papers.arxiv_2603_00898.parScan`, `parReduce`, `parPartition`, `parFilter`,
  `parMergeSort`, `parCountingSort`, `parRadixSort`: parallel array primitives with verified
  functional semantics and work-depth bounds.
* `Papers.arxiv_2603_00898.IsSemisorted`: contiguity specification for semisorted arrays.

## Main results

* `Papers.arxiv_2603_00898.isSemisorted_of_pairwise_le`: any list sorted by key is semisorted.
* `Papers.arxiv_2603_00898.isSemisorted_of_injOn_hash_sorted`: sorting a list by a
  collision-free hash of its keys yields a valid semisort.
* `Papers.arxiv_2603_00898.isSemisorted_flatten_of_disjoint`: concatenating key-disjoint
  semisorted segments yields a semisorted array.
* `Papers.arxiv_2603_00898.parRadixSort_perm` / `parRadixSort_sorted`: correctness and
  work-depth bounds for base-`b` `K`-pass radix sort.
-/

public section

namespace Papers.arxiv_2603_00898

/-! ### Work-Depth Cost Model -/

/-- Work (total operations) and depth (longest chain of dependent operations) in the
fork-join work-depth model (`main.tex:213-219`). -/
@[ext]
structure WorkDepth where
  /-- Total number of elementary operations executed. -/
  work : ℕ
  /-- Length of the longest chain of dependent operations (span). -/
  depth : ℕ
  deriving DecidableEq, Repr

namespace WorkDepth

/-- Zero-cost computation. -/
def zero : WorkDepth := ⟨0, 0⟩

/-- Single unit operation. -/
def unit : WorkDepth := ⟨1, 1⟩

/-- Sequential composition adds both work and depth. -/
def seq (c₁ c₂ : WorkDepth) : WorkDepth :=
  ⟨c₁.work + c₂.work, c₁.depth + c₂.depth⟩

/-- Parallel binary-fork synchronization depth for `k` branches: `⌈log₂(max k 1)⌉`. -/
def forkDepth (k : ℕ) : ℕ :=
  Nat.clog 2 (max k 1)

/-- Parallel fork-join composition over a finite family of tasks: work sums across tasks,
while depth is the maximum branch depth plus binary-fork synchronization depth. -/
def par {ι : Type*} [Fintype ι] (f : ι → WorkDepth) : WorkDepth :=
  ⟨∑ i, (f i).work, Finset.univ.sup (fun i => (f i).depth) + forkDepth (Fintype.card ι)⟩

/-- Componentwise order on work-depth pairs. -/
def le (c₁ c₂ : WorkDepth) : Prop :=
  c₁.work ≤ c₂.work ∧ c₁.depth ≤ c₂.depth

instance : Inhabited WorkDepth := ⟨zero⟩

@[simp] theorem zero_work : zero.work = 0 := by rfl
@[simp] theorem zero_depth : zero.depth = 0 := by rfl
@[simp] theorem unit_work : unit.work = 1 := by rfl
@[simp] theorem unit_depth : unit.depth = 1 := by rfl
@[simp] theorem seq_work (c₁ c₂ : WorkDepth) : (seq c₁ c₂).work = c₁.work + c₂.work := by rfl
@[simp] theorem seq_depth (c₁ c₂ : WorkDepth) : (seq c₁ c₂).depth = c₁.depth + c₂.depth := by rfl

@[simp]
theorem par_work {ι : Type*} [Fintype ι] (f : ι → WorkDepth) :
    (par f).work = ∑ i, (f i).work := by rfl

@[simp]
theorem par_depth {ι : Type*} [Fintype ι] (f : ι → WorkDepth) :
    (par f).depth = Finset.univ.sup (fun i => (f i).depth) + forkDepth (Fintype.card ι) := by rfl

/-- If every branch has depth at most `D`, then the parallel composition has depth at most
`D + forkDepth (Fintype.card ι)`. -/
theorem par_depth_le {ι : Type*} [Fintype ι] (f : ι → WorkDepth) {D : ℕ}
    (hD : ∀ i, (f i).depth ≤ D) :
    (par f).depth ≤ D + forkDepth (Fintype.card ι) := by
  have hsup : Finset.univ.sup (fun i => (f i).depth) ≤ D :=
    Finset.sup_le fun i _ => hD i
  exact Nat.add_le_add_right hsup _

/-- Sequential composition is monotone in both arguments. -/
theorem seq_le_seq {a₁ a₂ b₁ b₂ : WorkDepth} (ha : a₁.le a₂) (hb : b₁.le b₂) :
    (seq a₁ b₁).le (seq a₂ b₂) :=
  ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2 hb.2⟩

/-- Fork depth for at most `1` branch is `0`. -/
theorem forkDepth_le_one {k : ℕ} (hk : k ≤ 1) : forkDepth k = 0 := by
  unfold forkDepth
  have : max k 1 = 1 := max_eq_right hk
  rw [this, Nat.clog_one_right]

/-- Fork depth is monotone in the number of branches. -/
theorem forkDepth_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : forkDepth k₁ ≤ forkDepth k₂ :=
  Nat.clog_mono_right 2 (max_le_max_right 1 h)

/-- Explicit formula for `forkDepth`. -/
theorem forkDepth_eq (k : ℕ) : forkDepth k = Nat.clog 2 (max k 1) := by rfl

end WorkDepth

/-- Result of a deterministic parallel computation: an output value paired with its cost. -/
@[ext]
structure ParResult (α : Type*) where
  /-- Output value of the computation. -/
  val : α
  /-- Realized work and depth of the computation. -/
  cost : WorkDepth

namespace ParResult

/-- Pure value with zero cost. -/
def pure {α : Type*} (a : α) : ParResult α := ⟨a, WorkDepth.zero⟩

/-- Sequential composition of two deterministic parallel computations. -/
def bind {α β : Type*} (r : ParResult α) (f : α → ParResult β) : ParResult β :=
  let r' := f r.val
  ⟨r'.val, WorkDepth.seq r.cost r'.cost⟩

@[simp] theorem pure_val {α : Type*} (a : α) : (pure a).val = a := by rfl
@[simp] theorem pure_cost {α : Type*} (a : α) : (pure a).cost = WorkDepth.zero := by rfl
@[simp] theorem bind_val {α β : Type*} (r : ParResult α) (f : α → ParResult β) :
    (r.bind f).val = (f r.val).val := by rfl
@[simp] theorem bind_cost {α β : Type*} (r : ParResult α) (f : α → ParResult β) :
    (r.bind f).cost = WorkDepth.seq r.cost (f r.val).cost := by rfl

end ParResult

/-- A randomized parallel algorithm returning a `PMF` over output-cost pairs. -/
abbrev RandParAlg (α : Type*) := _root_.PMF (ParResult α)

namespace RandParAlg

/-- Lift a deterministic parallel result to a randomized parallel algorithm. -/
noncomputable def ofParResult {α : Type*} (r : ParResult α) : RandParAlg α := _root_.PMF.pure r

/-- Sequential composition of randomized parallel algorithms, summing costs via
`WorkDepth.seq`. -/
noncomputable def seq {α β : Type*} (A : RandParAlg α) (B : α → RandParAlg β) : RandParAlg β :=
  A.bind fun r₁ => (B r₁.val).bind fun r₂ =>
    _root_.PMF.pure ⟨r₂.val, WorkDepth.seq r₁.cost r₂.cost⟩

/-- Independent parallel composition of two randomized parallel algorithms, summing work
and taking maximum depth plus one fork step. -/
noncomputable def parTwo {α β : Type*} (A : RandParAlg α) (B : RandParAlg β) :
    RandParAlg (α × β) :=
  A.bind fun r₁ => B.bind fun r₂ =>
    _root_.PMF.pure ⟨(r₁.val, r₂.val),
      ⟨r₁.cost.work + r₂.cost.work, max r₁.cost.depth r₂.cost.depth + 1⟩⟩

/-- Independent parallel product of a `Fin k`-indexed family of `PMF`s (without finiteness
restrictions on the value types). -/
noncomputable def piFin : ∀ {k : ℕ} {α : Fin k → Type*},
    (∀ i, _root_.PMF (α i)) → _root_.PMF (∀ i, α i)
  | 0, _, _ => _root_.PMF.pure (fun i => Fin.elim0 i)
  | _ + 1, _, p =>
    (p 0).bind fun x₀ => (piFin (fun i => p i.succ)).bind fun xs =>
      _root_.PMF.pure (Fin.cons x₀ xs)

/-- Base case of `RandParAlg.piFin` for `k = 0`. -/
theorem piFin_zero {α : Fin 0 → Type*} (p : ∀ i, _root_.PMF (α i)) :
    piFin p = _root_.PMF.pure (fun i => Fin.elim0 i) := by rfl

/-- Inductive step of `RandParAlg.piFin` for `k + 1`. -/
theorem piFin_succ {k : ℕ} {α : Fin (k + 1) → Type*} (p : ∀ i, _root_.PMF (α i)) :
    piFin p = (p 0).bind fun x₀ => (piFin (fun i => p i.succ)).bind fun xs =>
      _root_.PMF.pure (Fin.cons x₀ xs) := by rfl

/-- Independent parallel execution of a `Fin k`-indexed family of randomized parallel
algorithms, combining costs via `WorkDepth.par`. -/
noncomputable def parFin {k : ℕ} {α : Fin k → Type*}
    (A : ∀ i, RandParAlg (α i)) : RandParAlg (∀ i, α i) :=
  (piFin A).bind fun f =>
    _root_.PMF.pure ⟨fun i => (f i).val, WorkDepth.par (fun i => (f i).cost)⟩

end RandParAlg

/-! ### Standard Parallel Array Primitives (`main.tex:221-248`) -/

/-- Logarithmic depth helper `⌈log₂ (n + 1)⌉ + 1` matching `O(log |A|)` span. -/
def logDepth (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 1) + 1

/-- Explicit formula for `logDepth`. -/
theorem logDepth_eq (n : ℕ) : logDepth n = Nat.clog 2 (n + 1) + 1 := by rfl

/-- Inclusive prefix scan of `A` under binary operator `op` with identity `init`, taking
`O(|A|)` work and `O(log |A|)` depth (`main.tex:224-227`). -/
def parScan {α : Type*} (op : α → α → α) (init : α) (A : List α) : ParResult (List α) :=
  ⟨A.scanl op init, ⟨2 * A.length + 1, 2 * logDepth A.length⟩⟩

/-- Reduction of `A` under binary operator `op` with identity `init`, taking `O(|A|)` work
and `O(log |A|)` depth (`main.tex:229-232`). -/
def parReduce {α : Type*} (op : α → α → α) (init : α) (A : List α) : ParResult α :=
  ⟨A.foldl op init, ⟨A.length + 1, logDepth A.length⟩⟩

/-- Parallel filter of `A` by decidable predicate `P`, preserving order in `O(|A|)` work
and `O(log |A|)` depth (`main.tex:239-242`). -/
def parFilter {α : Type*} (P : α → Bool) (A : List α) : ParResult (List α) :=
  ⟨A.filter P, ⟨4 * A.length + 1, 4 * logDepth A.length⟩⟩

/-- Parallel partition of `A` placing elements satisfying `P` before those that do not, in
`O(|A|)` work and `O(log |A|)` depth (`main.tex:234-237`). -/
def parPartition {α : Type*} (P : α → Bool) (A : List α) : ParResult (List α) :=
  ⟨A.filter P ++ A.filter (fun x => !P x), ⟨4 * A.length + 1, 4 * logDepth A.length⟩⟩

/-- Parallel comparison sort (merge sort) of `A` by total preorder `le`, taking
`O(|A| log |A|)` work and `O(log |A|)` depth (`main.tex:244-247`). -/
def parMergeSort {α : Type*} (le : α → α → Bool) (A : List α) : ParResult (List α) :=
  ⟨A.mergeSort le, ⟨2 * A.length * logDepth A.length + 1, 2 * logDepth A.length⟩⟩

/-- Functional specification of `parScan`: returns `A.scanl op init`. -/
@[simp]
theorem parScan_val {α : Type*} (op : α → α → α) (init : α) (A : List α) :
    (parScan op init A).val = A.scanl op init := by rfl

/-- Work bound for `parScan`: `2 |A| + 1`. -/
theorem parScan_work {α : Type*} (op : α → α → α) (init : α) (A : List α) :
    (parScan op init A).cost.work = 2 * A.length + 1 := by rfl

/-- Depth bound for `parScan`: `2 (⌈log₂(|A| + 1)⌉ + 1)`. -/
theorem parScan_depth {α : Type*} (op : α → α → α) (init : α) (A : List α) :
    (parScan op init A).cost.depth = 2 * logDepth A.length := by rfl

/-- Functional specification of `parReduce`. -/
@[simp]
theorem parReduce_val {α : Type*} (op : α → α → α) (init : α) (A : List α) :
    (parReduce op init A).val = A.foldl op init := by rfl

/-- Functional specification of `parFilter`. -/
@[simp]
theorem parFilter_val {α : Type*} (P : α → Bool) (A : List α) :
    (parFilter P A).val = A.filter P := by rfl

/-- Functional specification of `parPartition`. -/
theorem parPartition_val {α : Type*} (P : α → Bool) (A : List α) :
    (parPartition P A).val = A.filter P ++ A.filter (fun x => !P x) := by rfl

/-- `parPartition` returns a permutation of its input array. -/
theorem parPartition_perm {α : Type*} (P : α → Bool) (A : List α) :
    (parPartition P A).val.Perm A := by
  change (A.filter P ++ A.filter (fun x => !P x)).Perm A
  induction A with
  | nil => simp
  | cons a t ih =>
    cases hPa : P a
    · simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (List.Perm.cons a ih)
    · simp only [List.filter_cons, hPa, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons a ih

/-- In `parPartition P A`, every element satisfying `P` precedes every element failing `P`. -/
theorem parPartition_order {α : Type*} (P : α → Bool) (A : List α)
    {i j : ℕ} (hi : i < (parPartition P A).val.length)
    (hj : j < (parPartition P A).val.length) (hij : i < j)
    (hPj : P ((parPartition P A).val[j]'hj) = true) :
    P ((parPartition P A).val[i]'hi) = true := by
  simp only [parPartition] at hi hj hPj ⊢
  by_cases hlt : i < (A.filter P).length
  · rw [List.getElem_append_left hlt]
    exact (List.mem_filter.mp (List.getElem_mem hlt)).2
  · have hjge : (A.filter P).length ≤ j := by omega
    have hj2 : j - (A.filter P).length < (A.filter (fun x => !P x)).length := by
      rw [List.length_append] at hj
      omega
    rw [List.getElem_append_right hjge] at hPj
    have hfalse := (List.mem_filter.mp (List.getElem_mem hj2)).2
    simp [hPj] at hfalse

/-- `parMergeSort` returns a permutation of its input array. -/
theorem parMergeSort_perm {α : Type*} (le : α → α → Bool) (A : List α) :
    (parMergeSort le A).val.Perm A :=
  List.mergeSort_perm A le

/-- `parMergeSort` produces a sorted list whenever `le` is total and transitive. -/
theorem parMergeSort_pairwise {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true) (A : List α) :
    (parMergeSort le A).val.Pairwise (fun a b => le a b = true) :=
  List.pairwise_mergeSort htrans (fun a b => Bool.or_eq_true _ _ |>.mpr (htotal a b)) A

/-! ### Deterministic Counting Sort & Base-`b` Radix Sort -/

/-- Stable counting sort by integer keys in `Fin m`, grouping records in ascending key order
with `O(|A| + m)` work and `O(log(|A| + m))` depth (used inside Algorithm 1 Step 6(b) and
Corollary `cor:counting-sort`). -/
def parCountingSort {α : Type*} {m : ℕ} (key : α → Fin m) (A : List α) : ParResult (List α) :=
  let buckets : List (List α) := (List.finRange m).map fun k => A.filter (fun x => key x == k)
  ⟨buckets.flatten, ⟨4 * (A.length + m) + 1, 4 * logDepth (A.length + m)⟩⟩

private theorem perm_flatten_map_filter_finRange {α : Type*} {m : ℕ}
    (key : α → Fin m) (A : List α) :
    ((List.finRange m).map fun k => A.filter (fun x => key x == k)).flatten.Perm A := by
  induction A with
  | nil =>
    simp [List.filter_nil]
  | cons a t ih =>
    have hsplit : ∀ k : Fin m,
        (a :: t).filter (fun x => key x == k) =
          (if key a == k then [a] else []) ++ t.filter (fun x => key x == k) := by
      intro k
      by_cases h : (key a == k) = true <;> simp [h]
    have hperm_step :
        ((List.finRange m).map fun k => (a :: t).filter (fun x => key x == k)).flatten.Perm
          (((List.finRange m).map fun k => if key a == k then [a] else []).flatten ++
            ((List.finRange m).map fun k => t.filter (fun x => key x == k)).flatten) := by
      have hgen : ∀ (L : List (Fin m)),
          (L.map fun k => (if key a == k then [a] else []) ++
              t.filter (fun x => key x == k)).flatten.Perm
            ((L.map fun k => if key a == k then [a] else []).flatten ++
              (L.map fun k => t.filter (fun x => key x == k)).flatten) := by
        intro L
        induction L with
        | nil => simp
        | cons k ks ihL =>
          simp only [List.map_cons, List.flatten_cons, List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.append_left _ ihL).trans
              (by
                rw [← List.append_assoc, ← List.append_assoc]
                exact List.Perm.append_right _ List.perm_append_comm))
      simpa only [hsplit] using hgen (List.finRange m)
    have hsingle :
        ((List.finRange m).map fun k => if key a == k then [a] else []).flatten = [a] := by
      have hcount : ∀ (L : List (Fin m)), L.Nodup → key a ∈ L →
          (L.map fun k => if key a == k then [a] else []).flatten = [a] := by
        intro L hnd hmem
        induction L with
        | nil => simp at hmem
        | cons k ks ihL =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.flatten_cons]
          by_cases hka : key a = k
          · subst hka
            have hrest : (ks.map fun j => if key a == j then [a] else []).flatten = [] := by
              rw [List.flatten_eq_nil_iff]
              intro l hl
              rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
              have hne : key a ≠ j := fun heq => hnd.1 (heq ▸ hj)
              simp [hne]
            rw [hrest, beq_self_eq_true, ite_eq_left rfl, List.append_nil]
          · have hmem' : key a ∈ ks := by
              rcases List.mem_cons.mp hmem with rfl | h'
              · exact (hka rfl).elim
              · exact h'
            have hbeq : (key a == k) = false := beq_false_of_ne hka
            rw [hbeq, ite_eq_right (by decide), List.nil_append]
            exact ihL hnd.2 hmem'
      exact hcount (List.finRange m) (List.nodup_finRange m) (List.mem_finRange (key a))
    rw [hsingle] at hperm_step
    exact hperm_step.trans (List.Perm.cons a ih)

/-- `parCountingSort` value equals concatenated per-key filters. -/
theorem parCountingSort_val {α : Type*} {m : ℕ} (key : α → Fin m) (A : List α) :
    (parCountingSort key A).val =
      ((List.finRange m).map fun k => A.filter (fun x => key x == k)).flatten := by rfl

/-- `parCountingSort` returns a permutation of its input array. -/
theorem parCountingSort_perm {α : Type*} {m : ℕ} (key : α → Fin m) (A : List α) :
    (parCountingSort key A).val.Perm A :=
  perm_flatten_map_filter_finRange key A

/-- `parCountingSort` outputs records in non-decreasing order of `key`. -/
theorem parCountingSort_sorted {α : Type*} {m : ℕ} (key : α → Fin m) (A : List α) :
    (parCountingSort key A).val.Pairwise (fun x y => key x ≤ key y) := by
  have haux : ∀ (L : List (Fin m)), L.Pairwise (· ≤ ·) →
      ((L.map fun k => A.filter (fun x => key x == k)).flatten).Pairwise
        (fun x y => key x ≤ key y) := by
    intro L hL
    induction L with
    | nil => simp
    | cons k ks ih =>
      rw [List.pairwise_cons] at hL
      simp only [List.map_cons, List.flatten_cons, List.pairwise_append]
      refine ⟨?_, ih hL.2, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj _
        have hki : key ((A.filter (fun x => key x == k))[i]'hi) = k := by
          simpa using (List.mem_filter.mp (List.getElem_mem hi)).2
        have hkj : key ((A.filter (fun x => key x == k))[j]'hj) = k := by
          simpa using (List.mem_filter.mp (List.getElem_mem hj)).2
        rw [hki, hkj]
      · intro x hx y hy
        have hkx : key x = k := by simpa using (List.mem_filter.mp hx).2
        rcases List.mem_flatten.mp hy with ⟨l, hl, hyl⟩
        rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
        have hky : key y = j := by simpa using (List.mem_filter.mp hyl).2
        rw [hkx, hky]
        exact hL.1 j hj
  refine haux (List.finRange m) ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using Nat.le_of_lt hij

/-- Stability of `parCountingSort`: if `A` is pairwise ordered by `R`, then in the sorted
output every pair of records either has strictly increasing key or satisfies `R`. -/
theorem parCountingSort_stable {α : Type*} {m : ℕ} (key : α → Fin m) (R : α → α → Prop)
    {A : List α} (hA : A.Pairwise R) :
    (parCountingSort key A).val.Pairwise (fun x y => key x < key y ∨ (key x = key y ∧ R x y)) := by
  have haux : ∀ (L : List (Fin m)), L.Pairwise (· < ·) →
      ((L.map fun k => A.filter (fun x => key x == k)).flatten).Pairwise
        (fun x y => key x < key y ∨ (key x = key y ∧ R x y)) := by
    intro L hL
    induction L with
    | nil => simp
    | cons k ks ih =>
      rw [List.pairwise_cons] at hL
      simp only [List.map_cons, List.flatten_cons, List.pairwise_append]
      refine ⟨?_, ih hL.2, ?_⟩
      · refine (hA.filter (fun x => key x == k)).imp_of_mem ?_
        intro x y hx hy hxy
        have hkx : key x = k := by simpa using (List.mem_filter.mp hx).2
        have hky : key y = k := by simpa using (List.mem_filter.mp hy).2
        exact Or.inr ⟨hkx.trans hky.symm, hxy⟩
      · intro x hx y hy
        have hkx : key x = k := by simpa using (List.mem_filter.mp hx).2
        rcases List.mem_flatten.mp hy with ⟨l, hl, hyl⟩
        rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
        have hky : key y = j := by simpa using (List.mem_filter.mp hyl).2
        exact Or.inl (hkx.symm ▸ hky.symm ▸ hL.1 j hj)
  refine haux (List.finRange m) ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

/-- Base-`b` `K`-pass LSD radix sort for keys in `Fin (b ^ K)`, iterating `parCountingSort`
from least significant digit to most significant digit (`main.tex:623, 807-809`). -/
def parRadixSortAux {α : Type*} (b : ℕ) (hb : 0 < b) (key : α → ℕ) :
    ℕ → List α → ParResult (List α)
  | 0, A => ParResult.pure A
  | d + 1, A =>
    let digit : α → Fin b := fun x => ⟨(key x / b ^ d) % b, Nat.mod_lt _ hb⟩
    (parRadixSortAux b hb key d A).bind fun A' =>
      let res := parCountingSort digit A'
      ⟨res.val, ⟨res.cost.work, A'.length + b + 1⟩⟩

/-- Base-`b` `K`-pass radix sort for keys `< b ^ K`, taking `O(K (|A| + b))` work and
`O(K (|A| + b))` depth (matching `main.tex:807-809`). -/
def parRadixSort {α : Type*} (b K : ℕ) (hb : 0 < b) (key : α → Fin (b ^ K))
    (A : List α) : ParResult (List α) :=
  parRadixSortAux b hb (fun x => (key x).val) K A

private theorem parRadixSortAux_perm {α : Type*} (b : ℕ) (hb : 0 < b) (key : α → ℕ)
    (d : ℕ) (A : List α) :
    (parRadixSortAux b hb key d A).val.Perm A := by
  induction d with
  | zero => exact List.Perm.refl A
  | succ d ih =>
    simpa [parRadixSortAux] using (parCountingSort_perm _ _).trans ih

private theorem nat_mod_pow_succ_eq (x b d : ℕ) (hb : 0 < b) :
    x % b ^ (d + 1) = b ^ d * ((x / b ^ d) % b) + x % b ^ d := by
  have hdiv : x = b ^ (d + 1) * (x / b ^ d / b) + (b ^ d * ((x / b ^ d) % b) + x % b ^ d) := by
    have h1 := (Nat.div_add_mod x (b ^ d)).symm
    have h2 := (Nat.div_add_mod (x / b ^ d) b).symm
    calc x = b ^ d * (x / b ^ d) + x % b ^ d := h1
      _ = b ^ d * (b * (x / b ^ d / b) + (x / b ^ d) % b) + x % b ^ d := by rw [← h2]
      _ = b ^ (d + 1) * (x / b ^ d / b) + (b ^ d * ((x / b ^ d) % b) + x % b ^ d) := by
        rw [pow_succ]; ring
  have hlt : b ^ d * ((x / b ^ d) % b) + x % b ^ d < b ^ (d + 1) := by
    have h1 : (x / b ^ d) % b + 1 ≤ b := Nat.succ_le_of_lt (Nat.mod_lt _ hb)
    have h2 : x % b ^ d < b ^ d := Nat.mod_lt _ (pow_pos hb d)
    have h3 : b ^ d * ((x / b ^ d) % b) + b ^ d ≤ b ^ (d + 1) := by
      rw [pow_succ]
      calc b ^ d * ((x / b ^ d) % b) + b ^ d = b ^ d * ((x / b ^ d) % b + 1) := by ring
        _ ≤ b ^ d * b := Nat.mul_le_mul_left _ h1
    omega
  conv_lhs => rw [hdiv]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem parRadixSortAux_sorted {α : Type*} (b : ℕ) (hb : 0 < b) (key : α → ℕ)
    (d : ℕ) (A : List α) :
    (parRadixSortAux b hb key d A).val.Pairwise (fun x y => key x % b ^ d ≤ key y % b ^ d) := by
  induction d with
  | zero =>
    refine List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => ?_
    simp only [pow_zero, Nat.mod_one, le_rfl]
  | succ d ih =>
    let digit : α → Fin b := fun x => ⟨(key x / b ^ d) % b, Nat.mod_lt _ hb⟩
    have hst := parCountingSort_stable digit (fun x y => key x % b ^ d ≤ key y % b ^ d) ih
    refine hst.imp fun {x y} hxy => ?_
    rw [nat_mod_pow_succ_eq (key x) b d hb, nat_mod_pow_succ_eq (key y) b d hb]
    rcases hxy with hlt | ⟨heq, hle⟩
    · have hdx : (key x / b ^ d) % b + 1 ≤ (key y / b ^ d) % b := Nat.succ_le_of_lt hlt
      have hrem : key x % b ^ d < b ^ d := Nat.mod_lt _ (pow_pos hb d)
      have hmul : b ^ d * ((key x / b ^ d) % b + 1) ≤ b ^ d * ((key y / b ^ d) % b) :=
        Nat.mul_le_mul_left (b ^ d) hdx
      have hadd : b ^ d * ((key x / b ^ d) % b) + key x % b ^ d ≤
          b ^ d * ((key x / b ^ d) % b + 1) := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_left (Nat.le_of_lt hrem) _
      exact (hadd.trans hmul).trans (Nat.le_add_right _ _)
    · have hval : (key x / b ^ d) % b = (key y / b ^ d) % b := congrArg Fin.val heq
      rw [hval]
      exact Nat.add_le_add_left hle _

/-- `parRadixSort` returns a permutation of its input array. -/
theorem parRadixSort_perm {α : Type*} (b K : ℕ) (hb : 0 < b) (key : α → Fin (b ^ K))
    (A : List α) :
    (parRadixSort b K hb key A).val.Perm A :=
  parRadixSortAux_perm b hb (fun x => (key x).val) K A

/-- `parRadixSort` outputs records sorted in non-decreasing order of `key`. -/
theorem parRadixSort_sorted {α : Type*} (b K : ℕ) (hb : 0 < b) (key : α → Fin (b ^ K))
    (A : List α) :
    (parRadixSort b K hb key A).val.Pairwise (fun x y => key x ≤ key y) := by
  refine (parRadixSortAux_sorted b hb (fun x => (key x).val) K A).imp fun {x y} hxy => ?_
  rw [Nat.mod_eq_of_lt (key x).isLt, Nat.mod_eq_of_lt (key y).isLt] at hxy
  exact hxy

/-- Exact work of `parRadixSort`: `K * (4 * (|A| + b) + 1)`. -/
theorem parRadixSort_work {α : Type*} (b K : ℕ) (hb : 0 < b) (key : α → Fin (b ^ K))
    (A : List α) :
    (parRadixSort b K hb key A).cost.work = K * (4 * (A.length + b) + 1) := by
  have haux : ∀ d, (parRadixSortAux b hb (fun x => (key x).val) d A).cost.work =
      d * (4 * (A.length + b) + 1) := by
    intro d
    induction d with
    | zero => simp [parRadixSortAux]
    | succ d ih =>
      have hlen : (parRadixSortAux b hb (fun x => (key x).val) d A).val.length = A.length :=
        (parRadixSortAux_perm b hb _ d A).length_eq
      change (parRadixSortAux b hb (fun x => (key x).val) d A).cost.work +
          (4 * ((parRadixSortAux b hb (fun x => (key x).val) d A).val.length + b) + 1) =
        (d + 1) * (4 * (A.length + b) + 1)
      rw [ih, hlen]
      ring
  exact haux K

/-- Exact depth of `parRadixSort`: `K * (|A| + b + 1)`. -/
theorem parRadixSort_depth {α : Type*} (b K : ℕ) (hb : 0 < b) (key : α → Fin (b ^ K))
    (A : List α) :
    (parRadixSort b K hb key A).cost.depth = K * (A.length + b + 1) := by
  have haux : ∀ d, (parRadixSortAux b hb (fun x => (key x).val) d A).cost.depth =
      d * (A.length + b + 1) := by
    intro d
    induction d with
    | zero => simp [parRadixSortAux]
    | succ d ih =>
      have hlen : (parRadixSortAux b hb (fun x => (key x).val) d A).val.length = A.length :=
        (parRadixSortAux_perm b hb _ d A).length_eq
      change (parRadixSortAux b hb (fun x => (key x).val) d A).cost.depth +
          ((parRadixSortAux b hb (fun x => (key x).val) d A).val.length + b + 1) =
        (d + 1) * (A.length + b + 1)
      rw [ih, hlen]
      ring
  exact haux K

/-! ### Semisorted Array Predicate & Correctness Lemmas -/

/-- An array `L` is *semisorted* with respect to `key` if records with equal keys appear
contiguously (`main.tex:194, 441-442`). -/
@[expose] def IsSemisorted {α U : Type*} (key : α → U) (L : List α) : Prop :=
  ∀ {i j k : ℕ} (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i ≤ j → j ≤ k → key (L[i]'hi) = key (L[k]'hk) → key (L[j]'hj) = key (L[i]'hi)

/-- Any list sorted in non-decreasing order by a linearly ordered key is semisorted. -/
theorem isSemisorted_of_pairwise_le {α U : Type*} [LinearOrder U]
    (key : α → U) {L : List α} (h : L.Pairwise (fun x y => key x ≤ key y)) :
    IsSemisorted key L := by
  intro i j k hi hj hk hij hjk hik
  have h1 : key (L[i]'hi) ≤ key (L[j]'hj) := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp h i j hi hj hlt
  have h2 : key (L[j]'hj) ≤ key (L[k]'hk) := by
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp h j k hj hk hlt
  rw [← hik] at h2
  exact le_antisymm h2 h1

/-- Sorting a list by a hash function `g` that is collision-free (`Set.InjOn`) on the keys
present in `L` produces a valid semisort (`main.tex:484-485, 622-625`). -/
theorem isSemisorted_of_injOn_hash_sorted {α U V : Type*} [LinearOrder V]
    (key : α → U) (g : U → V) {L : List α}
    (hinj : Set.InjOn g {u | ∃ x ∈ L, key x = u})
    (hsorted : L.Pairwise (fun x y => g (key x) ≤ g (key y))) :
    IsSemisorted key L := by
  intro i j k hi hj hk hij hjk hik
  have hgh : g (key (L[j]'hj)) = g (key (L[i]'hi)) :=
    isSemisorted_of_pairwise_le (g ∘ key) hsorted hi hj hk hij hjk (congrArg g hik)
  exact hinj ⟨L[j]'hj, List.getElem_mem hj, rfl⟩ ⟨L[i]'hi, List.getElem_mem hi, rfl⟩ hgh

/-- Appending two semisorted lists with disjoint key sets yields a semisorted list. -/
theorem isSemisorted_append {α U : Type*} (key : α → U) {L₁ L₂ : List α}
    (h₁ : IsSemisorted key L₁) (h₂ : IsSemisorted key L₂)
    (hdisj : ∀ x ∈ L₁, ∀ y ∈ L₂, key x ≠ key y) :
    IsSemisorted key (L₁ ++ L₂) := by
  intro i j k hi hj hk hij hjk hik
  by_cases hk1 : k < L₁.length
  · have hi1 : i < L₁.length := lt_of_le_of_lt (hij.trans hjk) hk1
    have hj1 : j < L₁.length := lt_of_le_of_lt hjk hk1
    simp only [List.getElem_append_left hi1, List.getElem_append_left hj1,
      List.getElem_append_left hk1] at hik ⊢
    exact h₁ hi1 hj1 hk1 hij hjk hik
  · by_cases hi1 : i < L₁.length
    · have hk2 : k - L₁.length < L₂.length := by simp at hk; omega
      simp only [List.getElem_append_left hi1, List.getElem_append_right (Nat.not_lt.mp hk1)] at hik
      exact (hdisj _ (List.getElem_mem hi1) _ (List.getElem_mem hk2) hik).elim
    · have hi' : L₁.length ≤ i := Nat.not_lt.mp hi1
      have hj' : L₁.length ≤ j := hi'.trans hij
      have hk' : L₁.length ≤ k := hj'.trans hjk
      have hi2 : i - L₁.length < L₂.length := by simp at hi; omega
      have hj2 : j - L₁.length < L₂.length := by simp at hj; omega
      have hk2 : k - L₁.length < L₂.length := by simp at hk; omega
      simp only [List.getElem_append_right hi', List.getElem_append_right hj',
        List.getElem_append_right hk'] at hik ⊢
      exact h₂ hi2 hj2 hk2 (Nat.sub_le_sub_right hij _) (Nat.sub_le_sub_right hjk _) hik

/-- Flattening a list of pairwise key-disjoint semisorted segments yields a semisorted array
(`main.tex:628-630`). -/
theorem isSemisorted_flatten_of_disjoint {α U : Type*} (key : α → U)
    {segs : List (List α)}
    (hseg : ∀ s ∈ segs, IsSemisorted key s)
    (hdisj : segs.Pairwise fun s₁ s₂ => ∀ x ∈ s₁, ∀ y ∈ s₂, key x ≠ key y) :
    IsSemisorted key segs.flatten := by
  induction segs with
  | nil =>
    intro i _ _ hi
    simp at hi
  | cons s ss ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.flatten_cons]
    refine isSemisorted_append key (hseg s (by simp))
      (ih (fun t ht => hseg t (List.mem_cons_of_mem s ht)) hdisj.2) ?_
    intro x hx y hy
    rcases List.mem_flatten.mp hy with ⟨t, ht, hyt⟩
    exact hdisj.1 t ht x hx y hyt

end Papers.arxiv_2603_00898
