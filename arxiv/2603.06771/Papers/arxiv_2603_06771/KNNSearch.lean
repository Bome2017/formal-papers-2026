module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo D. Viñambres, Miguel Yermo, Silvia R.
   Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro, "Efficient Neighbourhood
   Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees", arXiv:2603.06771,
   https://arxiv.org/abs/2603.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06771.LinearOctree
import Mathlib.Tactic.Linarith

/-!
# Best-First Priority-Queue kNN Search on Linear Octrees

This module formalizes the octree kNN search algorithm of Section 3.3 (`main.tex:379-401`,
referred to as `knnLinOct` / `linOctKNN` in Table 1 and Section 7.3) of `arXiv:2603.06771`:

- **Priority-queue entries (`KNNEntry`, `main.tex:381`)**: Elements representing either a single
  point `(idx, 0, false, ‖p - c‖₂²)` or an octree node `(oct, depth, true, boxSqDist oct.box c)`.
- **Best-first extraction loop (`knnLoop`, `linOctKNN`, `main.tex:383-389`)**: Repeatedly
  extracts the minimum-squared-distance element from the priority queue:
  - if it is a point, appends it to the result list;
  - if it is a leaf node, inserts all of its points into the queue;
  - if it is an internal branch, inserts all eight child octants into the queue;
  terminating as soon as `k` neighbours have been found or the queue is empty.
- **Exact kNN correctness (`linOctKNN_correct`)**: Proves termination, exact cardinality
  `min k n`, duplicate-freedom (`Nodup`), non-decreasing Euclidean distance ordering, and global
  kNN optimality (`∀ a ∈ res, ∀ b ∉ res, ‖pts a - c‖ ≤ ‖pts b - c‖`) directly from the octant
  clamping distance theorems (`boxSqDist_le_dist_sq_of_mem_closedBox`, `boxSqDist_le_subOctant`)
  of `GeometryKernels.lean`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_06771

/-! ### 1. Priority-Queue Entries and Minimum Extraction (Section 3.3, `main.tex:381-389`) -/

/-- Element of the kNN priority queue `Q` (`main.tex:381`), representing either a single point
(`depth = 0`, `isOctant = false`) or a linear octree node (`isOctant = true`) keyed by squared
Euclidean distance `sqDist` to the query centre. -/
inductive KNNEntry (n : ℕ) : Type
  | point (idx : Fin n) (sqDist : ℝ)
  | node (oct : LinearOctree) (depth : ℕ) (sqDist : ℝ)

/-- Squared distance key `d` of a priority-queue element (`main.tex:381`). -/
def KNNEntry.sqDist {n : ℕ} : KNNEntry n → ℝ
  | .point _ d => d
  | .node _ _ d => d

/-- Boolean flag `o` indicating whether a queue entry is an octant (`true`) or a point
(`false`) (`main.tex:381`). -/
def KNNEntry.isOctant {n : ℕ} : KNNEntry n → Bool
  | .point _ _ => false
  | .node _ _ _ => true

/-- Octree depth `δ` of a queue entry (`0` for a point) (`main.tex:381`). -/
def KNNEntry.depth {n : ℕ} : KNNEntry n → ℕ
  | .point _ _ => 0
  | .node _ d _ => d

/-- Point indices represented by a queue entry (singleton `[idx]` for a point, `rangeIndices`
for an octree node). -/
def KNNEntry.indices {n : ℕ} : KNNEntry n → List (Fin n)
  | .point j _ => [j]
  | .node t _ _ => rangeIndices n t.range

/-- Termination weight of an octree node: strictly exceeds the combined weight of its expanded
points (for a leaf) or its 8 child nodes (for a branch). -/
def nodeWeight (n : ℕ) : LinearOctree → ℕ
  | .leaf _ rg => (rangeIndices n rg).length + 2
  | .branch _ _ children => 1 + ∑ oct : Fin 8, nodeWeight n (children oct)

/-- Termination weight of a single queue entry. -/
def entryWeight (n : ℕ) : KNNEntry n → ℕ
  | .point _ _ => 1
  | .node t _ _ => nodeWeight n t

/-- Total termination weight of a priority queue. -/
def queueWeight (n : ℕ) (q : List (KNNEntry n)) : ℕ :=
  (q.map (entryWeight n)).sum

private theorem queueWeight_perm {n : ℕ} {q₁ q₂ : List (KNNEntry n)} (h : q₁.Perm q₂) :
    queueWeight n q₁ = queueWeight n q₂ :=
  (h.map (entryWeight n)).sum_eq

private theorem queueWeight_append {n : ℕ} (q₁ q₂ : List (KNNEntry n)) :
    queueWeight n (q₁ ++ q₂) = queueWeight n q₁ + queueWeight n q₂ := by
  simp [queueWeight, List.map_append, List.sum_append]

private theorem queueWeight_cons {n : ℕ} (e : KNNEntry n) (q : List (KNNEntry n)) :
    queueWeight n (e :: q) = entryWeight n e + queueWeight n q := by
  simp [queueWeight]

/-- Extract an entry with minimum `sqDist` from a non-empty queue (`main.tex:384`). -/
noncomputable def extractMinEntry {n : ℕ} :
    List (KNNEntry n) → Option (KNNEntry n × List (KNNEntry n))
  | [] => none
  | [e] => some (e, [])
  | e :: a :: tl =>
      match extractMinEntry (a :: tl) with
      | none => some (e, [])
      | some (m, rest) =>
          let _ := Classical.propDecidable (e.sqDist ≤ m.sqDist)
          if e.sqDist ≤ m.sqDist then some (e, m :: rest) else some (m, e :: rest)

/-- `extractMinEntry q` returns `none` iff `q` is empty. -/
theorem extractMinEntry_eq_none_iff {n : ℕ} (q : List (KNNEntry n)) :
    extractMinEntry q = none ↔ q = [] := by
  cases q with
  | nil => simp [extractMinEntry]
  | cons e tl =>
    cases tl with
    | nil => simp [extractMinEntry]
    | cons a tl' =>
      classical
      simp only [extractMinEntry, reduceCtorEq, iff_false]
      cases h : extractMinEntry (a :: tl') with
      | none => simp
      | some p => dsimp only; split_ifs <;> simp

/-- Extracting the minimum element partitions `q` into `e :: rest` (up to permutation) with
`e.sqDist ≤ x.sqDist` for every `x ∈ rest`. -/
theorem extractMinEntry_spec {n : ℕ} :
    ∀ {q : List (KNNEntry n)} {e : KNNEntry n} {rest : List (KNNEntry n)},
      extractMinEntry q = some (e, rest) →
      q.Perm (e :: rest) ∧ ∀ x ∈ rest, e.sqDist ≤ x.sqDist
  | [], _, _, h => by simp [extractMinEntry] at h
  | [a], e, rest, h => by
    simp only [extractMinEntry, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨List.Perm.refl _, fun _ hx ↦ by simp at hx⟩
  | a :: b :: tl, e, rest, h => by
    classical
    simp only [extractMinEntry] at h
    cases hrec : extractMinEntry (b :: tl) with
    | none =>
      exact False.elim (by simpa using (extractMinEntry_eq_none_iff (b :: tl)).mp hrec)
    | some p =>
      rcases p with ⟨m, r⟩
      rw [hrec] at h
      obtain ⟨hperm, hmin⟩ := extractMinEntry_spec hrec
      dsimp only at h
      split_ifs at h with hle
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨hperm.cons a, fun x hx ↦ ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact hle
        · exact le_trans hle (hmin x hxr)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨(hperm.cons a).trans (List.Perm.swap m a r), fun x hx ↦ ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact le_of_not_ge hle
        · exact hmin x hxr

/-! ### 2. Best-First Octree kNN Search Algorithm (`linOctKNN`, Section 3.3) -/

/-- Best-first priority-queue kNN traversal loop (`main.tex:383-389`). -/
noncomputable def knnLoop {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ)
    (q : List (KNNEntry n)) (acc : List (Fin n)) : List (Fin n) :=
  if acc.length = k then acc
  else
    match h : extractMinEntry q with
    | none => acc
    | some (.point j _, rest) =>
        have _hdec : queueWeight n rest < queueWeight n q := by
          have hp := (extractMinEntry_spec h).1
          rw [queueWeight_perm hp, queueWeight_cons, entryWeight]
          omega
        knnLoop pts c k rest (acc ++ [j])
    | some (.node (.leaf _ rg) _ _, rest) =>
        let pushed := (rangeIndices n rg).map fun j ↦ KNNEntry.point j (‖pts j - c‖ ^ 2)
        have _hdec : queueWeight n (rest ++ pushed) < queueWeight n q := by
          have hp := (extractMinEntry_spec h).1
          rw [queueWeight_perm hp, queueWeight_cons, queueWeight_append, entryWeight, nodeWeight]
          have hpw : queueWeight n pushed = (rangeIndices n rg).length := by
            simp only [pushed, queueWeight, List.map_map]
            have h1 : (entryWeight n ∘ fun j : Fin n ↦ KNNEntry.point j (‖pts j - c‖ ^ 2)) =
                fun _ ↦ 1 := by funext _; rfl
            rw [h1, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
          omega
        knnLoop pts c k (rest ++ pushed) acc
    | some (.node (.branch _ _ children) d _, rest) =>
        let pushed := (List.finRange 8).map fun oct ↦
          KNNEntry.node (children oct) (d + 1) (boxSqDist (children oct).box c)
        have _hdec : queueWeight n (rest ++ pushed) < queueWeight n q := by
          have hp := (extractMinEntry_spec h).1
          rw [queueWeight_perm hp, queueWeight_cons, queueWeight_append, entryWeight, nodeWeight]
          have hpw : queueWeight n pushed = ∑ oct : Fin 8, nodeWeight n (children oct) := by
            simp only [pushed, queueWeight, List.map_map]
            rw [← Fin.sum_univ_def]
            rfl
          omega
        knnLoop pts c k (rest ++ pushed) acc
termination_by queueWeight n q

/-- Top-level best-first linear-octree kNN search `linOctKNN` (`main.tex:379-401`): initializes
the priority queue with the root octant at depth `0` and runs `knnLoop`. -/
noncomputable def linOctKNN {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (root : LinearOctree) (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) : List (Fin n) :=
  knnLoop pts c k [.node root 0 (boxSqDist root.box c)] []

/-! ### 3. Loop Invariant and Exact kNN Correctness Theorem -/

/-- Well-formedness of a single priority-queue entry relative to `pts` and query centre `c`. -/
private def ValidEntry {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) : KNNEntry n → Prop
  | .point j d => d = ‖pts j - c‖ ^ 2
  | .node t _ d => ValidLinearOctree pts t ∧ d = boxSqDist t.box c

/-- Every point index represented by a valid queue entry has squared distance to `c` at least
the entry's `sqDist` key (`main.tex:381-400`). -/
private theorem validEntry_sqDist_le {n : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} {e : KNNEntry n} (he : ValidEntry pts c e)
    {j : Fin n} (hj : j ∈ e.indices) :
    e.sqDist ≤ ‖pts j - c‖ ^ 2 := by
  cases e with
  | point i d =>
    simp only [KNNEntry.indices, List.mem_singleton] at hj
    subst hj
    simp only [KNNEntry.sqDist]
    exact le_of_eq he
  | node t dep d =>
    obtain ⟨ht, hd⟩ := he
    simp only [KNNEntry.indices, mem_rangeIndices_iff] at hj
    simp only [KNNEntry.sqDist, hd]
    have hmem := ht.mem_closedBox_of_mem_range hj.1 hj.2
    have hle := boxSqDist_le_dist_sq_of_mem_closedBox (B := t.box) (p := c) hmem
    rwa [norm_sub_rev] at hle

/-- Four-part best-first kNN loop invariant over priority queue `q` and output prefix `acc`. -/
private structure KNNInv {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (root : LinearOctree)
    (q : List (KNNEntry n)) (acc : List (Fin n)) : Prop where
  acc_le : acc.length ≤ k
  entries_valid : ∀ e ∈ q, ValidEntry pts c e
  partition : (acc ++ q.flatMap KNNEntry.indices).Perm (rangeIndices n root.range)
  sorted : acc.Pairwise fun a b ↦ ‖pts a - c‖ ^ 2 ≤ ‖pts b - c‖ ^ 2
  frontier : ∀ a ∈ acc, ∀ e ∈ q, ‖pts a - c‖ ^ 2 ≤ e.sqDist

private theorem knnLoop_of_length_eq {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (q : List (KNNEntry n)) (acc : List (Fin n))
    (hk : acc.length = k) : knnLoop pts c k q acc = acc := by
  rw [knnLoop]
  simp only [hk, ↓reduceIte]

private theorem knnLoop_of_ne {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (q : List (KNNEntry n)) (acc : List (Fin n))
    (hk : acc.length ≠ k) :
    knnLoop pts c k q acc =
      match extractMinEntry q with
      | none => acc
      | some (.point j _, rest) => knnLoop pts c k rest (acc ++ [j])
      | some (.node (.leaf _ rg) _ _, rest) =>
          knnLoop pts c k
            (rest ++ (rangeIndices n rg).map fun j ↦ .point j (‖pts j - c‖ ^ 2)) acc
      | some (.node (.branch _ _ children) d _, rest) =>
          knnLoop pts c k
            (rest ++ (List.finRange 8).map fun oct ↦
              .node (children oct) (d + 1) (boxSqDist (children oct).box c)) acc := by
  rw [knnLoop]
  simp only [hk, ↓reduceIte]
  split <;> rename_i heq <;> simp only [heq]

private theorem knnLoop_of_none {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (q : List (KNNEntry n)) (acc : List (Fin n))
    (hk : acc.length ≠ k) (hmin : extractMinEntry q = none) :
    knnLoop pts c k q acc = acc := by
  rw [knnLoop_of_ne pts c k q acc hk, hmin]

private theorem knnLoop_of_point {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (q : List (KNNEntry n)) (acc : List (Fin n))
    (hk : acc.length ≠ k) {j : Fin n} {d : ℝ} {rest : List (KNNEntry n)}
    (hmin : extractMinEntry q = some (.point j d, rest)) :
    knnLoop pts c k q acc = knnLoop pts c k rest (acc ++ [j]) := by
  rw [knnLoop_of_ne pts c k q acc hk, hmin]

private theorem knnLoop_of_leaf {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (q : List (KNNEntry n)) (acc : List (Fin n))
    (hk : acc.length ≠ k) {box : BoxIntegral.Box (Fin 3)} {rg : IndexRange} {dep : ℕ} {d : ℝ}
    {rest : List (KNNEntry n)}
    (hmin : extractMinEntry q = some (.node (.leaf box rg) dep d, rest)) :
    knnLoop pts c k q acc =
      knnLoop pts c k (rest ++ (rangeIndices n rg).map fun j ↦ .point j (‖pts j - c‖ ^ 2)) acc := by
  rw [knnLoop_of_ne pts c k q acc hk, hmin]

private theorem knnLoop_of_branch {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (q : List (KNNEntry n)) (acc : List (Fin n))
    (hk : acc.length ≠ k) {box : BoxIntegral.Box (Fin 3)} {rg : IndexRange}
    {children : Fin 8 → LinearOctree} {dep : ℕ} {d : ℝ} {rest : List (KNNEntry n)}
    (hmin : extractMinEntry q = some (.node (.branch box rg children) dep d, rest)) :
    knnLoop pts c k q acc =
      knnLoop pts c k
        (rest ++ (List.finRange 8).map fun oct ↦
          .node (children oct) (dep + 1) (boxSqDist (children oct).box c)) acc := by
  rw [knnLoop_of_ne pts c k q acc hk, hmin]

private theorem list_perm_flatMap {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem knnLoop_inv {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (root : LinearOctree)
    (q : List (KNNEntry n)) (acc : List (Fin n))
    (hinv : KNNInv pts c k root q acc) :
    let res := knnLoop pts c k q acc
    res.length = min k (rangeIndices n root.range).length ∧
    res.Nodup ∧
    res.Pairwise (fun a b ↦ ‖pts a - c‖ ^ 2 ≤ ‖pts b - c‖ ^ 2) ∧
    (∀ a ∈ res, a ∈ rangeIndices n root.range) ∧
    (∀ a ∈ res, ∀ b ∈ rangeIndices n root.range, b ∉ res → ‖pts a - c‖ ^ 2 ≤ ‖pts b - c‖ ^ 2) := by
  suffices ∀ W : ℕ, ∀ (q : List (KNNEntry n)) (acc : List (Fin n)),
      queueWeight n q = W → KNNInv pts c k root q acc →
      let res := knnLoop pts c k q acc
      res.length = min k (rangeIndices n root.range).length ∧
      res.Nodup ∧
      res.Pairwise (fun a b ↦ ‖pts a - c‖ ^ 2 ≤ ‖pts b - c‖ ^ 2) ∧
      (∀ a ∈ res, a ∈ rangeIndices n root.range) ∧
      (∀ a ∈ res, ∀ b ∈ rangeIndices n root.range, b ∉ res → ‖pts a - c‖ ^ 2 ≤ ‖pts b - c‖ ^ 2) from
    this (queueWeight n q) q acc rfl hinv
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro q acc hW hinv
    have hnodup_all : (acc ++ q.flatMap KNNEntry.indices).Nodup :=
      (hinv.partition.nodup_iff).mpr (nodup_rangeIndices n root.range)
    have hlen_all : acc.length + (q.flatMap KNNEntry.indices).length =
        (rangeIndices n root.range).length := by
      rw [← List.length_append]
      exact hinv.partition.length_eq
    by_cases hk : acc.length = k
    · dsimp only
      rw [knnLoop_of_length_eq pts c k q acc hk]
      refine ⟨by omega, (List.nodup_append.mp hnodup_all).1, hinv.sorted,
        fun a ha ↦ hinv.partition.subset (List.mem_append_left _ ha), fun a ha b hb hbn ↦ ?_⟩
      have hb_mem : b ∈ acc ++ q.flatMap KNNEntry.indices := hinv.partition.symm.subset hb
      rw [List.mem_append] at hb_mem
      have hbq : b ∈ q.flatMap KNNEntry.indices := hb_mem.resolve_left hbn
      rw [List.mem_flatMap] at hbq
      obtain ⟨e, heq, hbe⟩ := hbq
      exact le_trans (hinv.frontier a ha e heq)
        (validEntry_sqDist_le (hinv.entries_valid e heq) hbe)
    · cases hmin : extractMinEntry q with
      | none =>
        dsimp only
        rw [knnLoop_of_none pts c k q acc hk hmin]
        have hqnil : q = [] := (extractMinEntry_eq_none_iff q).mp hmin
        subst hqnil
        have hperm : acc.Perm (rangeIndices n root.range) := by simpa using hinv.partition
        have hacc_le : acc.length ≤ k := hinv.acc_le
        refine ⟨by rw [hperm.length_eq] at hacc_le ⊢; omega,
          (hperm.nodup_iff).mpr (nodup_rangeIndices n root.range), hinv.sorted,
          fun a ha ↦ hperm.subset ha, fun _ _ b hb hbn ↦ False.elim (hbn (hperm.symm.subset hb))⟩
      | some er =>
        rcases er with ⟨e, rest⟩
        obtain ⟨hperm_q, hle_rest⟩ := extractMinEntry_spec hmin
        have he_valid : ValidEntry pts c e :=
          hinv.entries_valid e (hperm_q.symm.subset (List.mem_cons_self ..))
        have hrest_valid : ∀ x ∈ rest, ValidEntry pts c x := fun x hx ↦
          hinv.entries_valid x (hperm_q.symm.subset (List.mem_cons_of_mem e hx))
        have hflat_perm : (q.flatMap KNNEntry.indices).Perm
            (e.indices ++ rest.flatMap KNNEntry.indices) := by
          simpa only [List.flatMap_cons] using list_perm_flatMap KNNEntry.indices hperm_q
        cases e with
        | point j d =>
          dsimp only
          rw [knnLoop_of_point pts c k q acc hk hmin]
          have hd : d = ‖pts j - c‖ ^ 2 := he_valid
          have hdec : queueWeight n rest < W := by
            rw [← hW, queueWeight_perm hperm_q, queueWeight_cons, entryWeight]; omega
          have hinv' : KNNInv pts c k root rest (acc ++ [j]) := by
            have hacc_le : acc.length ≤ k := hinv.acc_le
            refine ⟨by simp; omega, hrest_valid, ?_, ?_, ?_⟩
            · have h1 : ((acc ++ [j]) ++ rest.flatMap KNNEntry.indices).Perm
                  (acc ++ ((KNNEntry.point j d).indices ++ rest.flatMap KNNEntry.indices)) := by
                simp [KNNEntry.indices, List.append_assoc]
              have h2 : (acc ++ ((KNNEntry.point j d).indices ++
                  rest.flatMap KNNEntry.indices)).Perm
                  (acc ++ q.flatMap KNNEntry.indices) :=
                List.Perm.append_left acc hflat_perm.symm
              exact (h1.trans h2).trans hinv.partition
            · rw [List.pairwise_append]
              refine ⟨hinv.sorted, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
              simp only [List.mem_singleton] at hb
              rw [hb]
              have hf := hinv.frontier a ha (.point j d)
                (hperm_q.symm.subset (List.mem_cons_self ..))
              simpa [KNNEntry.sqDist, hd] using hf
            · intro a ha x hx
              simp only [List.mem_append, List.mem_singleton] at ha
              rcases ha with ha | rfl
              · exact hinv.frontier a ha x (hperm_q.symm.subset (List.mem_cons_of_mem _ hx))
              · have := hle_rest x hx
                simpa [KNNEntry.sqDist, hd] using this
          exact ih (queueWeight n rest) hdec rest (acc ++ [j]) rfl hinv'
        | node t dep d =>
          cases t with
          | leaf box rg =>
            dsimp only
            rw [knnLoop_of_leaf pts c k q acc hk hmin]
            obtain ⟨ht, hd⟩ := he_valid
            let pushed := (rangeIndices n rg).map fun j ↦ KNNEntry.point j (‖pts j - c‖ ^ 2)
            have hdec : queueWeight n (rest ++ pushed) < W := by
              rw [← hW, queueWeight_perm hperm_q, queueWeight_cons, queueWeight_append,
                entryWeight, nodeWeight]
              have hpw : queueWeight n pushed = (rangeIndices n rg).length := by
                simp only [pushed, queueWeight, List.map_map]
                have h1 : (entryWeight n ∘ fun j : Fin n ↦ KNNEntry.point j (‖pts j - c‖ ^ 2)) =
                    fun _ ↦ 1 := by funext _; rfl
                rw [h1, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
              omega
            have hinv' : KNNInv pts c k root (rest ++ pushed) acc := by
              refine ⟨hinv.acc_le, ?_, ?_, hinv.sorted, ?_⟩
              · intro x hx
                rw [List.mem_append] at hx
                rcases hx with hx | hx
                · exact hrest_valid x hx
                · simp only [pushed, List.mem_map] at hx
                  obtain ⟨j, _, rfl⟩ := hx
                  rfl
              · have hpflat : pushed.flatMap KNNEntry.indices = rangeIndices n rg := by
                  simp only [pushed, List.flatMap_map, KNNEntry.indices]
                  rw [List.flatMap_singleton']
                have h1 : ((rest ++ pushed).flatMap KNNEntry.indices).Perm
                    ((KNNEntry.node (.leaf box rg) dep d).indices ++
                      rest.flatMap KNNEntry.indices) := by
                  simp only [List.flatMap_append, hpflat, KNNEntry.indices, LinearOctree.range_leaf]
                  exact List.perm_append_comm
                exact (List.Perm.append_left acc (h1.trans hflat_perm.symm)).trans hinv.partition
              · intro a ha x hx
                rw [List.mem_append] at hx
                rcases hx with hx | hx
                · exact hinv.frontier a ha x (hperm_q.symm.subset (List.mem_cons_of_mem _ hx))
                · simp only [pushed, List.mem_map] at hx
                  obtain ⟨j, hj, rfl⟩ := hx
                  have hf := hinv.frontier a ha (.node (.leaf box rg) dep d)
                    (hperm_q.symm.subset (List.mem_cons_self ..))
                  have hle := validEntry_sqDist_le (e := .node (.leaf box rg) dep d)
                    ⟨ht, hd⟩ (by simpa [KNNEntry.indices] using hj)
                  exact le_trans hf hle
            exact ih (queueWeight n (rest ++ pushed)) hdec (rest ++ pushed) acc rfl hinv'
          | branch box rg children =>
            dsimp only
            rw [knnLoop_of_branch pts c k q acc hk hmin]
            obtain ⟨ht, hd⟩ := he_valid
            let pushed : List (KNNEntry n) := (List.finRange 8).map fun oct ↦
              KNNEntry.node (children oct) (dep + 1) (boxSqDist (children oct).box c)
            have hdec : queueWeight n (rest ++ pushed) < W := by
              rw [← hW, queueWeight_perm hperm_q, queueWeight_cons, queueWeight_append,
                entryWeight, nodeWeight]
              have hpw : queueWeight n pushed = ∑ oct : Fin 8, nodeWeight n (children oct) := by
                simp only [pushed, queueWeight, List.map_map]
                rw [← Fin.sum_univ_def]
                rfl
              omega
            have hinv' : KNNInv pts c k root (rest ++ pushed) acc := by
              refine ⟨hinv.acc_le, ?_, ?_, hinv.sorted, ?_⟩
              · intro x hx
                rw [List.mem_append] at hx
                rcases hx with hx | hx
                · exact hrest_valid x hx
                · simp only [pushed, List.mem_map] at hx
                  obtain ⟨oct, _, rfl⟩ := hx
                  exact ⟨ht.branch_child_valid oct, rfl⟩
              · have hpflat : (pushed.flatMap KNNEntry.indices).Perm (rangeIndices n rg) := by
                  simp only [pushed, List.flatMap_map, KNNEntry.indices]
                  exact ht.branch_flatMap_rangeIndices_perm.2
                have h1 : ((rest ++ pushed).flatMap KNNEntry.indices).Perm
                    ((KNNEntry.node (.branch box rg children) dep d).indices ++
                      rest.flatMap KNNEntry.indices) := by
                  simp only [List.flatMap_append, KNNEntry.indices, LinearOctree.range_branch]
                  exact (List.Perm.append_left _ hpflat).trans List.perm_append_comm
                exact (List.Perm.append_left acc (h1.trans hflat_perm.symm)).trans hinv.partition
              · intro a ha x hx
                rw [List.mem_append] at hx
                rcases hx with hx | hx
                · exact hinv.frontier a ha x (hperm_q.symm.subset (List.mem_cons_of_mem _ hx))
                · simp only [pushed, List.mem_map] at hx
                  obtain ⟨oct, _, rfl⟩ := hx
                  have hf := hinv.frontier a ha (.node (.branch box rg children) dep d)
                    (hperm_q.symm.subset (List.mem_cons_self ..))
                  simp only [KNNEntry.sqDist, hd, LinearOctree.box_branch] at hf ⊢
                  rw [ht.branch_child_box oct]
                  exact le_trans hf (boxSqDist_le_subOctant box oct c)
            exact ih (queueWeight n (rest ++ pushed)) hdec (rest ++ pushed) acc rfl hinv'

/-- Exact kNN correctness theorem for `linOctKNN` (`main.tex:379-401`): on any valid linear
octree covering all `n` points, `linOctKNN pts root c k` terminates and returns exactly
`min k n` distinct point indices, sorted non-decreasingly by Euclidean distance to `c`, such
that every returned point is at least as close to `c` as every unreturned point. -/
theorem linOctKNN_correct {n : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin 3)}
    {root : LinearOctree} (hroot : ValidLinearOctree pts root)
    (hfull : root.range = ⟨0, n, Nat.zero_le n⟩)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    let res := linOctKNN pts root c k
    res.length = min k n ∧
    res.Nodup ∧
    res.Pairwise (fun a b ↦ ‖pts a - c‖ ≤ ‖pts b - c‖) ∧
    (∀ a ∈ res, ∀ b : Fin n, b ∉ res → ‖pts a - c‖ ≤ ‖pts b - c‖) := by
  have hinit : KNNInv pts c k root [.node root 0 (boxSqDist root.box c)] [] := by
    refine ⟨Nat.zero_le k, ?_, ?_, List.Pairwise.nil, fun _ ha ↦ by simp at ha⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨hroot, rfl⟩
    · simp [KNNEntry.indices]
  obtain ⟨hlen, hnodup, hsq_sorted, _, hsq_opt⟩ :=
    knnLoop_inv pts c k root [.node root 0 (boxSqDist root.box c)] [] hinit
  have hfull_len : (rangeIndices n root.range).length = n := by
    rw [hfull, rangeIndices_full, List.length_finRange]
  have hsq_to_norm : ∀ a b : Fin n, ‖pts a - c‖ ^ 2 ≤ ‖pts b - c‖ ^ 2 →
      ‖pts a - c‖ ≤ ‖pts b - c‖ := fun a b h ↦ by
    nlinarith [norm_nonneg (pts a - c), norm_nonneg (pts b - c)]
  refine ⟨by simpa [linOctKNN, hfull_len] using hlen, hnodup,
    hsq_sorted.imp (fun {a b} h ↦ hsq_to_norm a b h), fun a ha b hbn ↦ ?_⟩
  have hb : b ∈ rangeIndices n root.range := by
    rw [hfull, rangeIndices_full]
    exact List.mem_finRange b
  exact hsq_to_norm a b (hsq_opt a ha b hb hbn)

end Papers.arxiv_2603_06771

end
