module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Chubet, Niyathi Kukkapalli, Anvi
   Kudaraya, Donald R. Sheehy, "Product Range Search Problem", arXiv:2603.22500,
   https://arxiv.org/abs/2603.22500. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22500.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-!
# Greedy Permutations and Binary Ball Trees

Greedy permutations (`main.tex:239-250`) and the binary ball tree carrier (`BallTree`) from
Sections 2.4–2.5 of Chubet, Kukkapalli, Kudaraya, and Sheehy, *Product Range Search Problem*
(`arXiv:2603.22500`).

## Main definitions

- `prefixDist`, `IsGreedyPermutation`: greedy permutations (`main.tex:239-248`).
- `BallTree`: binary ball tree storing center, covering radius, split scale, and left/right
  children, with `pt`, `rad`, `ptList`, `pts`, `nodeCount`, `leafCount`, `height`,
  `sumLeafCounts`, `subtrees`, and `IsGreedyBallTree`.
- `uniformMetric`: discrete uniform metric on `Fin n`.

## Main results

- `exists_greedyPermutation`: every finite metric space admits a greedy permutation from any
  starting point `p₀`.
- `IsGreedyPermutation.insertionDist_anti`, `prefix_isRPacked`, `prefix_covering`:
  monotonicity, packing, and covering guarantees of greedy permutation prefixes.
- `BallTree.nodeCount_eq_two_mul_leafCount_sub_one`: exact `2 * leafCount - 1` node count.
- `BallTree.sumLeafCounts_le`: `sumLeafCounts T ≤ T.leafCount * (T.height + 1)`.
- `BallTree.leafCount_le_two_pow_height`: any binary tree on `n` leaves has height `≥ log₂ n`.
-/

public section

namespace Papers.arxiv_2603_22500

/-! ### Section 2.4: Greedy Permutations -/

/-- Distance from a point `x` to the prefix `{p 0, ..., p (i - 1)}` of an indexed family
`p : Fin n → P` (`main.tex:243-245`). -/
public noncomputable def prefixDist {P : Type*} [MetricSpace P] {n : ℕ}
    (p : Fin n → P) (i : ℕ) (hi : 0 < i) (hin : i ≤ n) (x : P) : ℝ :=
  (Finset.univ.filter (fun j : Fin n ↦ j.val < i)).inf'
    ⟨⟨0, Nat.lt_of_lt_of_le hi hin⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, show (⟨0, Nat.lt_of_lt_of_le hi hin⟩ : Fin n).val < i
        from hi⟩⟩
    (fun j ↦ dist x (p j))

/-- `prefixDist` is at most the distance to any point in the prefix. -/
public theorem prefixDist_le {P : Type*} [MetricSpace P] {n : ℕ}
    (p : Fin n → P) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) (x : P)
    {j : Fin n} (hj : j.val < i) :
    prefixDist p i hi hin x ≤ dist x (p j) :=
  Finset.inf'_le (f := fun k : Fin n ↦ dist x (p k))
    (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)

/-- `prefixDist` is achieved by some point in the prefix. -/
public theorem exists_prefixDist_eq {P : Type*} [MetricSpace P] {n : ℕ}
    (p : Fin n → P) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) (x : P) :
    ∃ j : Fin n, j.val < i ∧ dist x (p j) = prefixDist p i hi hin x := by
  have hne : (Finset.univ.filter (fun j : Fin n ↦ j.val < i)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le hi hin⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, show (⟨0, Nat.lt_of_lt_of_le hi hin⟩ : Fin n).val < i
        from hi⟩⟩
  obtain ⟨j, hj, hEq⟩ := Finset.exists_mem_eq_inf' hne (fun k : Fin n ↦ dist x (p k))
  exact ⟨j, (Finset.mem_filter.1 hj).2, hEq.symm⟩

/-- `prefixDist` is antitone as the prefix grows. -/
public theorem prefixDist_anti {P : Type*} [MetricSpace P] {n : ℕ}
    (p : Fin n → P) {i₁ i₂ : ℕ} (hi₁ : 0 < i₁) (hle : i₁ ≤ i₂) (hi₂n : i₂ ≤ n) (x : P) :
    prefixDist p i₂ (Nat.lt_of_lt_of_le hi₁ hle) hi₂n x ≤
      prefixDist p i₁ hi₁ (hle.trans hi₂n) x := by
  obtain ⟨j, hj, hEq⟩ := exists_prefixDist_eq p hi₁ (hle.trans hi₂n) x
  rw [← hEq]
  exact prefixDist_le p (Nat.lt_of_lt_of_le hi₁ hle) hi₂n x (Nat.lt_of_lt_of_le hj hle)

/-- A bijection `p : Fin n ≃ P` is a *greedy permutation* if for every `i > 0`, `p i` maximizes
the distance to the prefix `P_i = {p 0, ..., p (i - 1)}` among all remaining points
(`main.tex:241-246`). -/
public def IsGreedyPermutation {P : Type*} [MetricSpace P] {n : ℕ} (p : Fin n ≃ P) : Prop :=
  ∀ (i : Fin n) (hi : 0 < i.val) (j : Fin n), i.val ≤ j.val →
    prefixDist p i.val hi i.isLt.le (p j) ≤ prefixDist p i.val hi i.isLt.le (p i)

/-- Insertion distances of a greedy permutation are non-increasing. -/
public theorem IsGreedyPermutation.insertionDist_anti {P : Type*} [MetricSpace P] {n : ℕ}
    {p : Fin n ≃ P} (hp : IsGreedyPermutation p)
    {i k : Fin n} (hi : 0 < i.val) (hik : i.val ≤ k.val) :
    prefixDist p k.val (Nat.lt_of_lt_of_le hi hik) k.isLt.le (p k) ≤
      prefixDist p i.val hi i.isLt.le (p i) :=
  (prefixDist_anti p hi hik k.isLt.le (p k)).trans (hp i hi k hik)

/-- Every prefix `{p 0, ..., p k}` (`k > 0`) of a greedy permutation is
`d(p k, P_k)`-packed. -/
public theorem IsGreedyPermutation.prefix_isRPacked {P : Type*} [MetricSpace P] {n : ℕ}
    {p : Fin n ≃ P} (hp : IsGreedyPermutation p)
    (k : Fin n) (hk : 0 < k.val) :
    IsRPacked (prefixDist p k.val hk k.isLt.le (p k))
      ((Finset.univ.filter (fun j : Fin n ↦ j.val ≤ k.val)).map p.toEmbedding) := by
  rw [isRPacked_iff]
  intro a ha b hb hab
  rw [Finset.mem_map] at ha hb
  obtain ⟨ia, hia, rfl⟩ := ha
  obtain ⟨ib, hib, rfl⟩ := hb
  have hia_le : ia.val ≤ k.val := (Finset.mem_filter.1 hia).2
  have hib_le : ib.val ≤ k.val := (Finset.mem_filter.1 hib).2
  have hne : ia ≠ ib := fun h ↦ hab (congrArg p h)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hib_pos : 0 < ib.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    calc prefixDist p k.val hk k.isLt.le (p k)
        ≤ prefixDist p ib.val hib_pos ib.isLt.le (p ib) :=
          hp.insertionDist_anti hib_pos hib_le
      _ ≤ dist (p ib) (p ia) := prefixDist_le p hib_pos ib.isLt.le (p ib) hlt
      _ = dist (p ia) (p ib) := dist_comm _ _
  · have hia_pos : 0 < ia.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
    calc prefixDist p k.val hk k.isLt.le (p k)
        ≤ prefixDist p ia.val hia_pos ia.isLt.le (p ia) :=
          hp.insertionDist_anti hia_pos hia_le
      _ ≤ dist (p ia) (p ib) := prefixDist_le p hia_pos ia.isLt.le (p ia) hgt

/-- Every point of `P` is within distance `prefixDist p k (p k)` of the prefix `P_k`. -/
public theorem IsGreedyPermutation.prefix_covering {P : Type*} [MetricSpace P] {n : ℕ}
    {p : Fin n ≃ P} (hp : IsGreedyPermutation p)
    (k : Fin n) (hk : 0 < k.val) (x : P) :
    prefixDist p k.val hk k.isLt.le x ≤ prefixDist p k.val hk k.isLt.le (p k) := by
  let j : Fin n := p.symm x
  have hxj : p j = x := p.apply_symm_apply x
  rw [← hxj]
  by_cases hjk : k.val ≤ j.val
  · exact hp k hk j hjk
  · push Not at hjk
    have h0 : prefixDist p k.val hk k.isLt.le (p j) ≤ 0 := by
      calc prefixDist p k.val hk k.isLt.le (p j)
          ≤ dist (p j) (p j) := prefixDist_le p hk k.isLt.le (p j) hjk
        _ = 0 := dist_self _
    obtain ⟨m, _, hm⟩ := exists_prefixDist_eq p hk k.isLt.le (p k)
    exact h0.trans (hm ▸ dist_nonneg)

private lemma exists_greedy_seq {P : Type*} [MetricSpace P] [Fintype P]
    (p₀ : P) :
    ∀ (m : ℕ) (hm1 : 1 ≤ m), m ≤ Fintype.card P →
      ∃ (f : Fin m → P),
        f ⟨0, hm1⟩ = p₀ ∧
        Function.Injective f ∧
        ∀ (i : Fin m) (hi : 0 < i.val) (x : P),
          (∀ j : Fin m, j.val < i.val → x ≠ f j) →
          prefixDist f i.val hi i.isLt.le x ≤ prefixDist f i.val hi i.isLt.le (f i) := by
  classical
  intro m hm1 hm_le
  induction m with
  | zero => exact absurd hm1 (by omega)
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun _ ↦ p₀, rfl, fun a b _ ↦ Fin.ext (by omega), ?_⟩
      intro i hi
      exact absurd hi (by omega)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      obtain ⟨f, hf0, hfinj, hfmax⟩ := ih hk1 (Nat.le_of_succ_le hm_le)
      let pref : Finset P := Finset.univ.image f
      let rem : Finset P := Finset.univ \ pref
      have hrem_ne : rem.Nonempty := by
        have hcard : pref.card = k := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        have := Finset.card_le_card h
        simp only [Finset.card_univ] at this
        omega
      let distToPref (x : P) : ℝ := prefixDist f k hk1 le_rfl x
      obtain ⟨q, hq_rem, hq_max⟩ := Finset.exists_max_image rem distToPref hrem_ne
      let f' : Fin (k + 1) → P := Fin.snoc f q
      have hq_not_mem : ∀ j : Fin k, q ≠ f j := by
        intro j hEq
        have hmem : q ∈ pref := Finset.mem_image.2 ⟨j, Finset.mem_univ j, hEq.symm⟩
        exact (Finset.mem_sdiff.1 hq_rem).2 hmem
      have hpref_eq : ∀ (i : ℕ) (hi : 0 < i) (hik : i ≤ k) (x : P),
          prefixDist f' i hi (Nat.le_succ_of_le hik) x = prefixDist f i hi hik x := by
        intro i hi hik x
        apply le_antisymm
        · obtain ⟨j, hj, hEq⟩ := exists_prefixDist_eq f hi hik x
          rw [← hEq]
          have h1 := prefixDist_le f' hi (Nat.le_succ_of_le hik) x (j := j.castSucc) hj
          simpa [f', Fin.snoc_castSucc] using h1
        · obtain ⟨j, hj, hEq⟩ := exists_prefixDist_eq f' hi (Nat.le_succ_of_le hik) x
          rw [← hEq]
          have hj_lt : j.val < k := Nat.lt_of_lt_of_le hj hik
          have h1 := prefixDist_le f hi hik x (j := ⟨j.val, hj_lt⟩) hj
          have hfeq : f' j = f ⟨j.val, hj_lt⟩ := by
            have hj_eq : j = (⟨j.val, hj_lt⟩ : Fin k).castSucc := Fin.ext rfl
            calc f' j = f' (⟨j.val, hj_lt⟩ : Fin k).castSucc := congrArg f' hj_eq
              _ = f ⟨j.val, hj_lt⟩ := Fin.snoc_castSucc (α := fun _ ↦ P) q f ⟨j.val, hj_lt⟩
          rwa [← hfeq] at h1
      refine ⟨f', ?_, ?_, ?_⟩
      · have h0 : (⟨0, hm1⟩ : Fin (k + 1)) = (⟨0, hk1⟩ : Fin k).castSucc := rfl
        rw [h0]
        exact (Fin.snoc_castSucc (α := fun _ ↦ P) q f ⟨0, hk1⟩).trans hf0
      · intro a b hab
        cases a using Fin.lastCases with
        | last =>
          cases b using Fin.lastCases with
          | last => rfl
          | cast j =>
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact absurd hab (hq_not_mem j)
        | cast i =>
          cases b using Fin.lastCases with
          | last =>
            simp only [f', Fin.snoc_castSucc, Fin.snoc_last] at hab
            exact absurd hab.symm (hq_not_mem i)
          | cast j =>
            simp only [f', Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (hfinj hab)
      · intro i hi x hx
        cases i using Fin.lastCases with
        | last =>
          have hx_rem : x ∈ rem := by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ x, ?_⟩
            rw [Finset.mem_image]
            rintro ⟨j, _, rfl⟩
            exact hx j.castSucc j.isLt (by simp [f', Fin.snoc_castSucc])
          have h1 := hq_max x hx_rem
          have h2 := hpref_eq k hk1 le_rfl x
          have h3 := hpref_eq k hk1 le_rfl q
          simpa [f', Fin.snoc_last, distToPref, h2, h3] using h1
        | cast j =>
          have hj_eq : f' j.castSucc = f j := by simp [f', Fin.snoc_castSucc]
          have hval : j.castSucc.val = j.val := Fin.val_castSucc j
          have h2 := hpref_eq j.val (hval ▸ hi) j.isLt.le x
          have h3 := hpref_eq j.val (hval ▸ hi) j.isLt.le (f j)
          rw [hj_eq]
          have hl : prefixDist f' j.castSucc.val hi j.castSucc.isLt.le x =
              prefixDist f j.val (hval ▸ hi) j.isLt.le x := h2
          have hr : prefixDist f' j.castSucc.val hi j.castSucc.isLt.le (f j) =
              prefixDist f j.val (hval ▸ hi) j.isLt.le (f j) := h3
          rw [hl, hr]
          apply hfmax j (hval ▸ hi) x
          intro t ht
          have := hx t.castSucc (by simpa [Fin.val_castSucc] using ht)
          simpa [f', Fin.snoc_castSucc] using this

/-- Every nonempty finite metric space admits a greedy permutation starting at any given
point `p₀` (`main.tex:241-247`). -/
public theorem exists_greedyPermutation {P : Type*} [MetricSpace P] [Fintype P] (p₀ : P) :
    ∃ p : Fin (Fintype.card P) ≃ P,
      p ⟨0, Fintype.card_pos_iff.2 ⟨p₀⟩⟩ = p₀ ∧ IsGreedyPermutation p := by
  classical
  have hpos : 1 ≤ Fintype.card P := Fintype.card_pos_iff.2 ⟨p₀⟩
  obtain ⟨f, hf0, hfinj, hfmax⟩ := exists_greedy_seq p₀ (Fintype.card P) hpos le_rfl
  let e : Fin (Fintype.card P) ≃ P :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, Fintype.card_fin _⟩)
  refine ⟨e, hf0, ?_⟩
  intro i hi j hij
  apply hfmax i hi (f j)
  intro t ht hEq
  have := hfinj hEq
  have : j.val = t.val := congrArg Fin.val this
  omega

/-! ### Binary Ball Tree Carrier -/

/-- A binary ball tree (`main.tex:152-157, 333, 454`) storing a center point `pt`, covering
radius `rad`, split scale `splitLvl`, and left/right children at each internal node. -/
public inductive BallTree (P : Type*) : Type _
  | leaf (pt : P) : BallTree P
  | node (pt : P) (rad : ℝ) (splitLvl : ℤ) (left right : BallTree P) : BallTree P

namespace BallTree

/-- Center point stored at the root of a ball tree node. -/
public def pt {P : Type*} : BallTree P → P
  | .leaf p => p
  | .node p _ _ _ _ => p

/-- Covering radius stored at the root of a ball tree node (`0` for leaves). -/
public def rad {P : Type*} : BallTree P → ℝ
  | .leaf _ => 0
  | .node _ r _ _ _ => r

/-- Whether a ball tree node is a leaf. -/
public def isLeaf {P : Type*} : BallTree P → Bool
  | .leaf _ => true
  | .node _ _ _ _ _ => false

/-- Ordered list of all points stored at leaves of a ball tree. -/
public def ptList {P : Type*} : BallTree P → List P
  | .leaf p => [p]
  | .node _ _ _ l r => l.ptList ++ r.ptList

/-- Finite set of points stored in a ball tree (`\pts(u)` in `main.tex:39, 333`). -/
public def pts {P : Type*} [DecidableEq P] (T : BallTree P) : Finset P :=
  T.ptList.toFinset

/-- Total number of nodes (leaves + internal nodes) in a ball tree. -/
public def nodeCount {P : Type*} : BallTree P → ℕ
  | .leaf _ => 1
  | .node _ _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- Total number of leaves in a ball tree. -/
public def leafCount {P : Type*} : BallTree P → ℕ
  | .leaf _ => 1
  | .node _ _ _ l r => l.leafCount + r.leafCount

/-- Height (maximum root-to-leaf edge count) of a ball tree. -/
public def height {P : Type*} : BallTree P → ℕ
  | .leaf _ => 0
  | .node _ _ _ l r => 1 + max l.height r.height

/-- Sum of `u.leafCount` over all nodes `u` in the tree. -/
public def sumLeafCounts {P : Type*} : BallTree P → ℕ
  | .leaf _ => 1
  | .node _ _ _ l r => (l.leafCount + r.leafCount) + l.sumLeafCounts + r.sumLeafCounts

/-- Pre-order list of all subtrees of a ball tree. -/
public def subtrees {P : Type*} : BallTree P → List (BallTree P)
  | t@(.leaf _) => [t]
  | t@(.node _ _ _ l r) => t :: (l.subtrees ++ r.subtrees)

/-- Every ball tree has at least one leaf. -/
public theorem one_le_leafCount {P : Type*} (T : BallTree P) : 1 ≤ T.leafCount := by
  induction T with
  | leaf _ => exact le_rfl
  | node _ _ _ _ _ ihl _ => simp only [leafCount]; omega

/-- `ptList.length` equals `leafCount`. -/
public theorem ptList_length {P : Type*} (T : BallTree P) : T.ptList.length = T.leafCount := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ _ _ ihl ihr => simp [ptList, leafCount, ihl, ihr]

/-- **Exact space complexity of a full binary ball tree (`lem:construction`, bullet 3)**:
`nodeCount = 2 * leafCount - 1`. -/
public theorem nodeCount_eq_two_mul_leafCount_sub_one {P : Type*} (T : BallTree P) :
    T.nodeCount = 2 * T.leafCount - 1 := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ l r ihl ihr =>
    have hl := l.one_le_leafCount
    have hr := r.one_le_leafCount
    simp only [nodeCount, leafCount] at ihl ihr ⊢
    omega

/-- `subtrees.length` equals `nodeCount`. -/
public theorem subtrees_length {P : Type*} (T : BallTree P) : T.subtrees.length = T.nodeCount := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ _ _ ihl ihr => simp [subtrees, nodeCount, ihl, ihr]; omega

/-- Every leaf contributes to at most `height + 1` nodes, so
`sumLeafCounts T ≤ T.leafCount * (T.height + 1)`. -/
public theorem sumLeafCounts_le {P : Type*} (T : BallTree P) :
    T.sumLeafCounts ≤ T.leafCount * (T.height + 1) := by
  induction T with
  | leaf _ => simp [sumLeafCounts, leafCount, height]
  | node _ _ _ l r ihl ihr =>
    simp only [sumLeafCounts, leafCount, height]
    have h1 : l.leafCount * (l.height + 1) ≤ l.leafCount * (max l.height r.height + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_left _ _))
    have h2 : r.leafCount * (r.height + 1) ≤ r.leafCount * (max l.height r.height + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right _ _))
    have hsum : l.sumLeafCounts + r.sumLeafCounts ≤
        (l.leafCount + r.leafCount) * (max l.height r.height + 1) := by
      calc l.sumLeafCounts + r.sumLeafCounts
          ≤ l.leafCount * (l.height + 1) + r.leafCount * (r.height + 1) := Nat.add_le_add ihl ihr
        _ ≤ l.leafCount * (max l.height r.height + 1) +
            r.leafCount * (max l.height r.height + 1) := Nat.add_le_add h1 h2
        _ = (l.leafCount + r.leafCount) * (max l.height r.height + 1) := by rw [Nat.add_mul]
    calc (l.leafCount + r.leafCount) + l.sumLeafCounts + r.sumLeafCounts
        = (l.leafCount + r.leafCount) + (l.sumLeafCounts + r.sumLeafCounts) := by omega
      _ ≤ (l.leafCount + r.leafCount) +
          (l.leafCount + r.leafCount) * (max l.height r.height + 1) := Nat.add_le_add_left hsum _
      _ = (l.leafCount + r.leafCount) * (1 + max l.height r.height + 1) := by ring

/-- Every subtree of `T` has `ptList` contained in `T.ptList`. -/
public theorem mem_ptList_of_mem_subtrees {P : Type*} {T u : BallTree P}
    (hu : u ∈ T.subtrees) {x : P} (hx : x ∈ u.ptList) : x ∈ T.ptList := by
  induction T with
  | leaf p =>
    simp only [subtrees, List.mem_singleton] at hu
    rwa [← hu]
  | node p r s l rt ihl ihr =>
    simp only [subtrees, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hl | hr
    · exact hx
    · exact List.mem_append_left _ (ihl hl)
    · exact List.mem_append_right _ (ihr hr)

/-- Any binary tree on `n` leaves has height at least `log₂ n` (`leafCount ≤ 2 ^ height`). -/
public theorem leafCount_le_two_pow_height {P : Type*} (T : BallTree P) :
    T.leafCount ≤ 2 ^ T.height := by
  induction T with
  | leaf _ => simp [leafCount, height]
  | node _ _ _ l r ihl ihr =>
    simp only [leafCount, height]
    have hl : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    calc l.leafCount + r.leafCount
        ≤ 2 ^ l.height + 2 ^ r.height := Nat.add_le_add ihl ihr
      _ ≤ 2 ^ max l.height r.height + 2 ^ max l.height r.height := Nat.add_le_add hl hr
      _ = 2 ^ (1 + max l.height r.height) := by rw [Nat.add_comm 1, pow_succ]; omega

/-- For `node`, `pts` is the union of left and right `pts` (`main.tex:333`). -/
public theorem pts_node {P : Type*} [DecidableEq P] (p : P) (r : ℝ) (s : ℤ)
    (l rt : BallTree P) :
    (BallTree.node p r s l rt).pts = l.pts ∪ rt.pts := by
  simp [pts, ptList, List.toFinset_append]

/-- For `leaf`, `pts` is `{p}`. -/
public theorem pts_leaf {P : Type*} [DecidableEq P] (p : P) :
    (BallTree.leaf p).pts = {p} := by
  simp [pts, ptList]

/-- When `ptList.Nodup` holds, `pts.card = leafCount`. -/
public theorem card_pts_eq_leafCount {P : Type*} [DecidableEq P] {T : BallTree P}
    (hnd : T.ptList.Nodup) : T.pts.card = T.leafCount := by
  rw [pts, List.toFinset_card_of_nodup hnd, ptList_length]

/-- When `ptList.Nodup` holds on an internal node, left and right point sets are disjoint. -/
public theorem disjoint_pts_of_nodup {P : Type*} [DecidableEq P] {p : P} {r : ℝ} {s : ℤ}
    {l rt : BallTree P} (hnd : (BallTree.node p r s l rt).ptList.Nodup) :
    Disjoint l.pts rt.pts := by
  rw [ptList, List.nodup_append] at hnd
  rw [Finset.disjoint_left]
  intro x hxl hxr
  rw [pts, List.mem_toFinset] at hxl hxr
  exact hnd.2.2 x hxl x hxr rfl

/-- `T` is always in `T.subtrees`. -/
public theorem self_mem_subtrees {P : Type*} (T : BallTree P) : T ∈ T.subtrees := by
  cases T <;> simp [subtrees]

/-- Transitivity of subtree membership: `v ∈ u.subtrees → u ∈ T.subtrees → v ∈ T.subtrees`. -/
public theorem subtrees_trans {P : Type*} {T u v : BallTree P}
    (hvu : v ∈ u.subtrees) (huT : u ∈ T.subtrees) : v ∈ T.subtrees := by
  induction T with
  | leaf p =>
    simp only [subtrees, List.mem_singleton] at huT
    rwa [← huT]
  | node p r s l rt ihl ihr =>
    simp only [subtrees, List.mem_cons, List.mem_append] at huT ⊢
    rcases huT with rfl | hl | hr
    · simp only [subtrees, List.mem_cons, List.mem_append] at hvu
      exact hvu
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

/-- Every subtree of a `Nodup` ball tree has a `Nodup` point list. -/
public theorem nodup_of_mem_subtrees {P : Type*} {T u : BallTree P}
    (hnd : T.ptList.Nodup) (hu : u ∈ T.subtrees) : u.ptList.Nodup := by
  induction T with
  | leaf p =>
    simp only [subtrees, List.mem_singleton] at hu
    rwa [hu]
  | node p r s l rt ihl ihr =>
    simp only [subtrees, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hl | hr
    · exact hnd
    · rw [ptList, List.nodup_append] at hnd
      exact ihl hnd.1 hl
    · rw [ptList, List.nodup_append] at hnd
      exact ihr hnd.2.1 hr

/-- Sum of `u.leafCount` over `T.subtrees` equals `T.sumLeafCounts`. -/
public theorem sum_subtrees_leafCount {P : Type*} (T : BallTree P) :
    (T.subtrees.map BallTree.leafCount).sum = T.sumLeafCounts := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ l r ihl ihr =>
    simp [subtrees, sumLeafCounts, leafCount, ihl, ihr, Nat.add_assoc]

/-- Equation lemma for `BallTree.pt` on `leaf`. -/
@[simp] public theorem pt_leaf {P : Type*} (p : P) : (BallTree.leaf p).pt = p := by rfl

/-- Equation lemma for `BallTree.pt` on `node`. -/
@[simp] public theorem pt_node {P : Type*} (p : P) (r : ℝ) (s : ℤ) (l rt : BallTree P) :
    (BallTree.node p r s l rt).pt = p := by rfl

/-- Equation lemma for `BallTree.rad` on `leaf`. -/
@[simp] public theorem rad_leaf {P : Type*} (p : P) : (BallTree.leaf p).rad = 0 := by rfl

/-- Equation lemma for `BallTree.rad` on `node`. -/
@[simp] public theorem rad_node {P : Type*} (p : P) (r : ℝ) (s : ℤ) (l rt : BallTree P) :
    (BallTree.node p r s l rt).rad = r := by rfl

/-- Equation lemma for `BallTree.isLeaf` on `leaf`. -/
@[simp] public theorem isLeaf_leaf {P : Type*} (p : P) : (BallTree.leaf p).isLeaf = true := by rfl

/-- Equation lemma for `BallTree.isLeaf` on `node`. -/
@[simp] public theorem isLeaf_node {P : Type*} (p : P) (r : ℝ) (s : ℤ) (l rt : BallTree P) :
    (BallTree.node p r s l rt).isLeaf = false := by rfl

/-- Equation lemma for `BallTree.ptList` on `leaf`. -/
@[simp] public theorem ptList_leaf {P : Type*} (p : P) : (BallTree.leaf p).ptList = [p] := by rfl

/-- Equation lemma for `BallTree.ptList` on `node`. -/
@[simp] public theorem ptList_node {P : Type*} (p : P) (r : ℝ) (s : ℤ) (l rt : BallTree P) :
    (BallTree.node p r s l rt).ptList = l.ptList ++ rt.ptList := by rfl

/-- Membership characterization for `BallTree.pts`. -/
@[simp] public theorem mem_pts {P : Type*} [DecidableEq P] (T : BallTree P) (x : P) :
    x ∈ T.pts ↔ x ∈ T.ptList := by
  exact List.mem_toFinset

/-- Equation lemma for `BallTree.height` on `leaf`. -/
@[simp] public theorem height_leaf {P : Type*} (p : P) : (BallTree.leaf p).height = 0 := by rfl

/-- Equation lemma for `BallTree.height` on `node`. -/
@[simp] public theorem height_node {P : Type*} (p : P) (r : ℝ) (s : ℤ) (l rt : BallTree P) :
    (BallTree.node p r s l rt).height = 1 + max l.height rt.height := by rfl

/-- Equation lemma for `BallTree.subtrees` on `leaf`. -/
@[simp] public theorem subtrees_leaf {P : Type*} (p : P) :
    (BallTree.leaf p).subtrees = [BallTree.leaf p] := by rfl

/-- Equation lemma for `BallTree.subtrees` on `node`. -/
@[simp] public theorem subtrees_node {P : Type*} (p : P) (r : ℝ) (s : ℤ) (l rt : BallTree P) :
    (BallTree.node p r s l rt).subtrees =
      BallTree.node p r s l rt :: (l.subtrees ++ rt.subtrees) := by rfl

/-- Equation lemma for `BallTree.nodeCount` on `leaf`. -/
@[simp] public theorem nodeCount_leaf {P : Type*} (p : P) : (BallTree.leaf p).nodeCount = 1 := by
  rfl

/-- Equation lemma for `BallTree.nodeCount` on `node`. -/
@[simp] public theorem nodeCount_node {P : Type*} (p : P) (r : ℝ) (s : ℤ) (l rt : BallTree P) :
    (BallTree.node p r s l rt).nodeCount = 1 + l.nodeCount + rt.nodeCount := by rfl

/-- Equation lemma for `BallTree.leafCount` on `leaf`. -/
@[simp] public theorem leafCount_leaf {P : Type*} (p : P) : (BallTree.leaf p).leafCount = 1 := by
  rfl

/-- Equation lemma for `BallTree.leafCount` on `node`. -/
@[simp] public theorem leafCount_node {P : Type*} (p : P) (r : ℝ) (s : ℤ) (l rt : BallTree P) :
    (BallTree.node p r s l rt).leafCount = l.leafCount + rt.leafCount := by rfl

/-- `T` satisfies the structural covering and radius invariants of a greedy ball tree with
scale factor `32` (`r = 32 · 2^s`). -/
public def IsGreedyBallTree {P : Type*} [MetricSpace P] (T : BallTree P) : Prop :=
  T.ptList.Nodup ∧
  ∀ u ∈ T.subtrees,
    u.pt ∈ u.ptList ∧
    0 ≤ u.rad ∧
    (∀ x ∈ u.ptList, dist u.pt x ≤ u.rad) ∧
    match u with
    | .leaf _ => True
    | .node p r s l rt =>
      r = 32 * (2 : ℝ) ^ s ∧
      l.pt = p ∧
      l.rad ≤ r ∧
      rt.rad ≤ r / 2 ∧
      dist p rt.pt < 4 * (2 : ℝ) ^ s ∧
      (∀ x ∈ u.ptList, dist p x < 8 * (2 : ℝ) ^ s)

/-- Characterization of `IsGreedyBallTree`. -/
public theorem isGreedyBallTree_iff {P : Type*} [MetricSpace P] {T : BallTree P} :
    T.IsGreedyBallTree ↔
      T.ptList.Nodup ∧
      ∀ u ∈ T.subtrees,
        u.pt ∈ u.ptList ∧
        0 ≤ u.rad ∧
        (∀ x ∈ u.ptList, dist u.pt x ≤ u.rad) ∧
        match u with
        | .leaf _ => True
        | .node p r s l rt =>
          r = 32 * (2 : ℝ) ^ s ∧
          l.pt = p ∧
          l.rad ≤ r ∧
          rt.rad ≤ r / 2 ∧
          dist p rt.pt < 4 * (2 : ℝ) ^ s ∧
          (∀ x ∈ u.ptList, dist p x < 8 * (2 : ℝ) ^ s) := by
  exact Iff.rfl

end BallTree

/-- The discrete uniform metric (`dist x y = 1` for `x ≠ y`) on `Fin n`. -/
@[instance_reducible]
public noncomputable def uniformMetric (n : ℕ) : MetricSpace (Fin n) :=
  { dist := fun a b ↦ if a = b then 0 else 1
    dist_self := fun a ↦ by simp
    dist_comm := fun a b ↦ by by_cases h : a = b <;> simp [h, eq_comm]
    dist_triangle := fun a b c ↦ by
      by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;>
        simp_all
    eq_of_dist_eq_zero := fun {a b} h ↦ by
      by_contra hne
      simp [hne] at h }

/-- Distance formula for `uniformMetric`. -/
public theorem dist_uniformMetric {n : ℕ} (a b : Fin n) :
    @dist (Fin n) (uniformMetric n).toDist a b = if a = b then 0 else 1 := by
  rfl

end Papers.arxiv_2603_22500
