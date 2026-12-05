module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Box-Delaunay graphs of
   large chromatic number", arXiv:2609.01439 (v1), https://arxiv.org/abs/2609.01439v1. Original
   paper copyright (c) 2026 István Tomon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01439.BoxDelaunay

/-!
# Multi-Level Interval Partitions, Recursive Permutations, and Slice Hasse Isomorphisms

Recursive multi-level permutation construction and Hasse-diagram slice preservation for
István Tomon, *Box-Delaunay graphs of large chromatic number* (`arXiv:2609.01439v1`):

1. **Level intervals `J_{j, a}`**:
   - `levelInterval` and `levelIntervalFinset`: intervals `{x : Fin (m ^ k) | x.val / m ^ j = a}`,
     half-open interval characterization `levelInterval_eq_Ico`, order-convexity
     `levelInterval_convex`, pairwise disjointness `pairwiseDisjoint_levelIntervalFinset`,
     cover `biUnion_levelIntervalFinset`, cardinality `card_levelIntervalFinset`, and sub-level
     splitting `levelInterval_sub_partition`.
2. **Recursive construction `π_0, ..., π_k` and invariants (a) and (b)**:
   - `GadgetTable`, `multiLevelStage`, `multiLevelFun`, and `finalMultiLevelPerm`: recursive
     base-`m` construction of `π_0, ..., π_k : Fin (m ^ k) → Fin (m ^ k)` from a family of gadget
     permutations `β^{(j)}_{a, s} ∈ S_m`.
   - Quotient-prefix identities `multiLevelFun_succ_div_eq` and `multiLevelFun_div_pow_eq`,
     level-interval bijectivity `multiLevelFun_bijOn_levelInterval` (invariant (a)), and
     cross-level order-isomorphism `multiLevelFun_isOrderIsomorphic_levelInterval` (invariant (b)).
3. **Level slices `K^{(j)}_{a, s}` and slice Hasse induced-subgraph isomorphism**:
   - `levelSlice` and `levelSliceFinset`: level-`j` slices `{x ∈ J_{j, a} | π_{j-1}(x) = s}`,
     partition properties `pairwiseDisjoint_levelSliceFinset` and `biUnion_levelSliceFinset`,
     cardinality `card_levelSliceFinset`, and canonical increasing equivalence
     `levelSliceOrderIso`.
   - `finalMultiLevelPermSliceHasseIso` and `finalMultiLevelPerm_slice_hasse_iso`: induced-subgraph
     isomorphism between `permHasseGraph (finalMultiLevelPerm k m hm β)` restricted to a slice
     `K^{(j)}_{a, s}` and `permHasseGraph (β j a s)`, together with `slicePullback` and
     independence preservation `isIndepSet_slicePullback`.
4. **Figure 2 benchmark**:
   - `fig2GadgetTable` and `fig2_finalMultiLevelPerm_toList`: exact kernel evaluation for `m = 4`,
     `k = 2` (`n = 16`).

## Main declarations

- `levelInterval`, `levelIntervalFinset`, `mem_levelInterval`, `levelInterval_eq_Ico`,
  `levelInterval_convex`, `pairwiseDisjoint_levelIntervalFinset`, `biUnion_levelIntervalFinset`,
  `card_levelIntervalFinset`, `levelInterval_sub_partition`.
- `GadgetTable`, `multiLevelStage`, `multiLevelFun`, `multiLevelFun_lt_pow`,
  `multiLevelFun_succ_div_eq`, `multiLevelFun_div_pow_eq`, `multiLevelFun_bijOn_levelInterval`,
  `multiLevelFun_isOrderIsomorphic_levelInterval`, `finalMultiLevelPerm`.
- `levelSlice`, `levelSliceFinset`, `pairwiseDisjoint_levelSliceFinset`,
  `biUnion_levelSliceFinset`, `card_levelSliceFinset`, `levelSliceOrderIso`,
  `finalMultiLevelPermSliceHasseIso`, `finalMultiLevelPerm_slice_hasse_iso`,
  `slicePullback`, `card_slicePullback`, `isIndepSet_slicePullback`.
- `fig2GadgetTable`, `fig2_stage1_toList`, `fig2_finalMultiLevelPerm_toList`.

## Source correspondence

Corresponds to `delaunay.tex`, Section 2 (lines 147–233):
- Lines 147–149: `levelInterval`, `levelIntervalFinset`, `levelInterval_eq_Ico`,
  `levelInterval_convex`, `pairwiseDisjoint_levelIntervalFinset`, `biUnion_levelIntervalFinset`,
  `levelInterval_sub_partition`.
- Lines 149–160: `GadgetTable`, `multiLevelStage`, `multiLevelFun`, `multiLevelFun_succ_div_eq`,
  `multiLevelFun_div_pow_eq`, `multiLevelFun_bijOn_levelInterval`,
  `multiLevelFun_isOrderIsomorphic_levelInterval`, `finalMultiLevelPerm`.
- Lines 155–162: `levelSlice`, `levelSliceFinset`, `levelSliceOrderIso`,
  `finalMultiLevelPermSliceHasseIso`, `finalMultiLevelPerm_slice_hasse_iso`, `slicePullback`,
  `isIndepSet_slicePullback`.
- Lines 163–233: `fig2GadgetTable`, `fig2_stage1_toList`, `fig2_finalMultiLevelPerm_toList`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01439

/-! ### 1. Multi-Level Interval Partitions -/

/-- Level-`j` base-`m` block `J_{j, a} = {x : Fin (m ^ k) | x.val / m ^ j = a}`. -/
def levelInterval (k m j a : ℕ) : Set (Fin (m ^ k)) :=
  {x : Fin (m ^ k) | x.val / m ^ j = a}

theorem levelInterval_def (k m j a : ℕ) :
    levelInterval k m j a = {x : Fin (m ^ k) | x.val / m ^ j = a} :=
  rfl

@[simp, grind =] theorem mem_levelInterval {k m j a : ℕ} {x : Fin (m ^ k)} :
    x ∈ levelInterval k m j a ↔ x.val / m ^ j = a :=
  Iff.rfl

/-- Finset version of the level-`j` base-`m` block `J_{j, a}`. -/
def levelIntervalFinset (k m j a : ℕ) : Finset (Fin (m ^ k)) :=
  Finset.univ.filter fun x ↦ x.val / m ^ j = a

theorem levelIntervalFinset_def (k m j a : ℕ) :
    levelIntervalFinset k m j a = Finset.univ.filter fun x ↦ x.val / m ^ j = a :=
  rfl

@[simp, grind =] theorem mem_levelIntervalFinset {k m j a : ℕ} {x : Fin (m ^ k)} :
    x ∈ levelIntervalFinset k m j a ↔ x.val / m ^ j = a := by
  simp [levelIntervalFinset]

@[simp, grind =] theorem coe_levelIntervalFinset (k m j a : ℕ) :
    (levelIntervalFinset k m j a : Set (Fin (m ^ k))) = levelInterval k m j a := by
  ext x
  simp

/-- When `0 < m`, `levelInterval k m j a` consists of those `x : Fin (m ^ k)` satisfying
`a * m ^ j ≤ x.val < (a + 1) * m ^ j`. -/
theorem levelInterval_eq_Ico {k m j a : ℕ} (hm : 0 < m) :
    levelInterval k m j a = {x : Fin (m ^ k) | a * m ^ j ≤ x.val ∧ x.val < (a + 1) * m ^ j} := by
  ext x
  have hd : 0 < m ^ j := pow_pos hm j
  simp only [mem_levelInterval, Set.mem_ofPred_eq]
  rw [Nat.div_eq_iff hd]
  have hmul : a * m ^ j + m ^ j = (a + 1) * m ^ j := by ring
  constructor <;> intro h <;> obtain ⟨h1, h2⟩ := h <;> refine ⟨h1, by omega⟩

/-- Every level interval `levelInterval k m j a` is order-convex in `Fin (m ^ k)`. -/
theorem levelInterval_convex {k m j a : ℕ} {x y z : Fin (m ^ k)}
    (hx : x ∈ levelInterval k m j a) (hz : z ∈ levelInterval k m j a)
    (hxy : x < y) (hyz : y < z) : y ∈ levelInterval k m j a := by
  rw [mem_levelInterval] at hx hz ⊢
  have h1 : a ≤ y.val / m ^ j := hx ▸ Nat.div_le_div_right (le_of_lt hxy)
  have h2 : y.val / m ^ j ≤ a := hz ▸ Nat.div_le_div_right (le_of_lt hyz)
  exact le_antisymm h2 h1

/-- Distinct block indices `a ≠ b` yield disjoint level-`j` finsets `levelIntervalFinset k m j a`
and `levelIntervalFinset k m j b`. -/
theorem pairwiseDisjoint_levelIntervalFinset (k m j : ℕ) :
    (Set.univ : Set (Fin (m ^ (k - j)))).PairwiseDisjoint
      (fun a ↦ levelIntervalFinset k m j a.val) := by
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun x hxa hxb ↦ hab (Fin.ext ?_)
  rw [mem_levelIntervalFinset] at hxa hxb
  exact hxa.symm.trans hxb

/-- For `j ≤ k` and `0 < m`, the level-`j` intervals indexed by `Fin (m ^ (k - j))` cover all
of `Fin (m ^ k)`. -/
theorem biUnion_levelIntervalFinset {k m j : ℕ} (_hm : 0 < m) (hj : j ≤ k) :
    Finset.univ.biUnion (fun a : Fin (m ^ (k - j)) ↦ levelIntervalFinset k m j a.val) =
      Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_levelIntervalFinset, iff_true]
  have hpow : m ^ k = m ^ j * m ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  have hlt : x.val / m ^ j < m ^ (k - j) :=
    Nat.div_lt_of_lt_mul (hpow ▸ x.isLt)
  exact ⟨⟨x.val / m ^ j, hlt⟩, rfl⟩

/-- Explicit index bijection between `Fin (m ^ j)` and `levelInterval k m j a` for `j ≤ k`,
`0 < m`, and `a < m ^ (k - j)`, sending `b` to `a * m ^ j + b`. -/
def levelIntervalEquiv {k m j a : ℕ} (hm : 0 < m) (hj : j ≤ k) (ha : a < m ^ (k - j)) :
    Fin (m ^ j) ≃ levelInterval k m j a where
  toFun b := ⟨⟨a * m ^ j + b.val, by
    have hpow : m ^ k = m ^ (k - j) * m ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    calc a * m ^ j + b.val < a * m ^ j + m ^ j := Nat.add_lt_add_left b.isLt _
      _ = (a + 1) * m ^ j := by ring
      _ ≤ m ^ (k - j) * m ^ j := Nat.mul_le_mul_right _ ha
      _ = m ^ k := hpow.symm⟩, by
    rw [mem_levelInterval]
    change (a * m ^ j + b.val) / m ^ j = a
    have hd : 0 < m ^ j := pow_pos hm j
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b.isLt, Nat.zero_add]⟩
  invFun x := ⟨x.1.val % m ^ j, Nat.mod_lt _ (pow_pos hm j)⟩
  left_inv b := Fin.ext <| by
    change (a * m ^ j + b.val) % m ^ j = b.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  right_inv x := Subtype.ext <| Fin.ext <| by
    have hx : x.1.val / m ^ j = a := mem_levelInterval.mp x.2
    change a * m ^ j + x.1.val % m ^ j = x.1.val
    generalize x.1.val = v at hx ⊢
    rw [← hx, Nat.mul_comm (v / m ^ j), Nat.div_add_mod]

/-- Each level-`j` interval `levelIntervalFinset k m j a` (`j ≤ k`, `0 < m`, `a < m ^ (k - j)`)
has cardinality `m ^ j`. -/
theorem card_levelIntervalFinset {k m j a : ℕ} (hm : 0 < m) (hj : j ≤ k) (ha : a < m ^ (k - j)) :
    (levelIntervalFinset k m j a).card = m ^ j := by
  have heq : levelIntervalFinset k m j a ≃ Fin (m ^ j) :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_levelIntervalFinset).trans
      (levelIntervalEquiv hm hj ha).symm
  rw [← Fintype.card_coe, Fintype.card_congr heq, Fintype.card_fin]

/-- Membership in `levelInterval k m (j + 1) a` decomposes into membership in
`levelInterval k m j (m * a + t.val)` for a unique `t : Fin m`, namely
`t.val = (x.val / m ^ j) % m`. -/
theorem mem_levelInterval_succ_iff {k m j a : ℕ} (hm : 0 < m) {x : Fin (m ^ k)} :
    x ∈ levelInterval k m (j + 1) a ↔
      ∃ t : Fin m, x ∈ levelInterval k m j (m * a + t.val) := by
  simp only [mem_levelInterval, pow_succ, ← Nat.div_div_eq_div_mul]
  refine ⟨fun h ↦ ⟨⟨(x.val / m ^ j) % m, Nat.mod_lt _ hm⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [← h, Nat.div_add_mod]
  · rintro ⟨t, ht⟩
    rw [ht, Nat.mul_add_div hm, Nat.div_eq_of_lt t.isLt, Nat.add_zero]

/-- For `0 < m`, each level-`(j + 1)` interval `levelInterval k m (j + 1) a` is partitioned
into the `m` level-`j` intervals `levelInterval k m j (m * a + t.val)` (`t : Fin m`). -/
theorem levelInterval_sub_partition {k m j a : ℕ} (hm : 0 < m) (_hj : j + 1 ≤ k) :
    levelInterval k m (j + 1) a = ⋃ t : Fin m, levelInterval k m j (m * a + t.val) := by
  ext x
  simp only [Set.mem_iUnion]
  exact mem_levelInterval_succ_iff hm

/-- Finset version of `levelInterval_sub_partition`. -/
theorem levelIntervalFinset_sub_partition {k m j a : ℕ} (hm : 0 < m) (_hj : j + 1 ≤ k) :
    levelIntervalFinset k m (j + 1) a =
      Finset.univ.biUnion (fun t : Fin m ↦ levelIntervalFinset k m j (m * a + t.val)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_levelIntervalFinset]
  exact mem_levelInterval_succ_iff hm

/-! ### 2. Recursive Multi-Level Permutation Construction and Invariants (a) and (b) -/

/-- Table of gadget permutations `β^{(j + 1)}_{a, s} ∈ S_m` indexed by level `j : Fin k`,
parent block index `a : Fin (m ^ (k - (j + 1)))`, and slice height `s : Fin (m ^ j)`. -/
def GadgetTable (k m : ℕ) : Type :=
  (j : Fin k) → Fin (m ^ (k - (j.val + 1))) → Fin (m ^ j.val) → Equiv.Perm (Fin m)

/-- Inductive construction of the stage-`j` function `π_j : Fin (m ^ k) → Fin (m ^ k)` bundled
with the range bound `(π_j x).val < m ^ j`. -/
def multiLevelStage (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) :
    (j : ℕ) → (hj : j ≤ k) → {f : Fin (m ^ k) → Fin (m ^ k) // ∀ x, (f x).val < m ^ j}
  | 0, _ => ⟨fun _ ↦ ⟨0, pow_pos hm k⟩, fun _ ↦ Nat.zero_lt_one⟩
  | j + 1, hj =>
    let f := (multiLevelStage k m hm β j (Nat.le_of_lt hj)).1
    have hf := (multiLevelStage k m hm β j (Nat.le_of_lt hj)).2
    have hlt : ∀ x : Fin (m ^ k),
        m * (f x).val +
          (β ⟨j, hj⟩
            ⟨x.val / m ^ (j + 1), by
              have hpow : m ^ k = m ^ (j + 1) * m ^ (k - (j + 1)) := by
                rw [← pow_add, Nat.add_sub_cancel' hj]
              exact Nat.div_lt_of_lt_mul (hpow ▸ x.isLt)⟩
            ⟨(f x).val, hf x⟩
            ⟨(x.val / m ^ j) % m, Nat.mod_lt _ hm⟩).val < m ^ (j + 1) := fun x ↦ by
      let a : Fin (m ^ (k - (j + 1))) := ⟨x.val / m ^ (j + 1), by
        have hpow : m ^ k = m ^ (j + 1) * m ^ (k - (j + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' hj]
        exact Nat.div_lt_of_lt_mul (hpow ▸ x.isLt)⟩
      let t : Fin m := ⟨(x.val / m ^ j) % m, Nat.mod_lt _ hm⟩
      let s : Fin (m ^ j) := ⟨(f x).val, hf x⟩
      calc m * s.val + (β ⟨j, hj⟩ a s t).val
          < m * s.val + m := Nat.add_lt_add_left (β ⟨j, hj⟩ a s t).isLt _
        _ = m * (s.val + 1) := by ring
        _ ≤ m * m ^ j := Nat.mul_le_mul_left m s.isLt
        _ = m ^ (j + 1) := (pow_succ' m j).symm
    ⟨fun x ↦
      ⟨m * (f x).val +
        (β ⟨j, hj⟩
          ⟨x.val / m ^ (j + 1), by
            have hpow : m ^ k = m ^ (j + 1) * m ^ (k - (j + 1)) := by
              rw [← pow_add, Nat.add_sub_cancel' hj]
            exact Nat.div_lt_of_lt_mul (hpow ▸ x.isLt)⟩
          ⟨(f x).val, hf x⟩
          ⟨(x.val / m ^ j) % m, Nat.mod_lt _ hm⟩).val,
        (hlt x).trans_le (Nat.pow_le_pow_right hm hj)⟩,
     hlt⟩

/-- The stage-`j` function `π_j : Fin (m ^ k) → Fin (m ^ k)` (`j ≤ k`) built recursively from
the gadget table `β`. -/
def multiLevelFun (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : ℕ) (hj : j ≤ k) :
    Fin (m ^ k) → Fin (m ^ k) :=
  (multiLevelStage k m hm β j hj).1

theorem multiLevelFun_def (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : ℕ) (hj : j ≤ k) :
    multiLevelFun k m hm β j hj = (multiLevelStage k m hm β j hj).1 :=
  rfl

@[simp, grind =] theorem multiLevelFun_zero_val (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (hj : 0 ≤ k) (x : Fin (m ^ k)) :
    (multiLevelFun k m hm β 0 hj x).val = 0 :=
  rfl

/-- Every output of `multiLevelFun k m hm β j hj` has natural-number value strictly below
`m ^ j`. -/
theorem multiLevelFun_lt_pow (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : ℕ) (hj : j ≤ k)
    (x : Fin (m ^ k)) :
    (multiLevelFun k m hm β j hj x).val < m ^ j :=
  (multiLevelStage k m hm β j hj).2 x

/-- Helper bound `x.val / m ^ (j + 1) < m ^ (k - (j + 1))` for `j + 1 ≤ k`. -/
theorem div_pow_succ_lt {k m j : ℕ} (hj : j + 1 ≤ k) (x : Fin (m ^ k)) :
    x.val / m ^ (j + 1) < m ^ (k - (j + 1)) := by
  have hpow : m ^ k = m ^ (j + 1) * m ^ (k - (j + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  exact Nat.div_lt_of_lt_mul (hpow ▸ x.isLt)

/-- Pointwise base-`m` step formula for `(multiLevelFun k m hm β (j + 1) hj x).val`. -/
theorem multiLevelFun_succ_val (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : ℕ)
    (hj : j + 1 ≤ k) (x : Fin (m ^ k)) :
    (multiLevelFun k m hm β (j + 1) hj x).val =
      m * (multiLevelFun k m hm β j (Nat.le_of_lt hj) x).val +
        (β ⟨j, hj⟩
          ⟨x.val / m ^ (j + 1), div_pow_succ_lt hj x⟩
          ⟨(multiLevelFun k m hm β j (Nat.le_of_lt hj) x).val,
            multiLevelFun_lt_pow k m hm β j (Nat.le_of_lt hj) x⟩
          ⟨(x.val / m ^ j) % m, Nat.mod_lt _ hm⟩).val :=
  rfl

/-- Dividing `π_{j + 1}(x)` by `m` recovers `π_j(x)`. -/
@[simp, grind =] theorem multiLevelFun_succ_div_eq (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : ℕ) (hj : j + 1 ≤ k) (x : Fin (m ^ k)) :
    (multiLevelFun k m hm β (j + 1) hj x).val / m =
      (multiLevelFun k m hm β j (Nat.le_of_lt hj) x).val := by
  rw [multiLevelFun_succ_val, Nat.mul_add_div hm, Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero]

/-- Remainder of `π_{j + 1}(x)` modulo `m` equals the gadget permutation output. -/
@[simp, grind =] theorem multiLevelFun_succ_mod_eq (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : ℕ) (hj : j + 1 ≤ k) (x : Fin (m ^ k)) :
    (multiLevelFun k m hm β (j + 1) hj x).val % m =
      (β ⟨j, hj⟩
        ⟨x.val / m ^ (j + 1), div_pow_succ_lt hj x⟩
        ⟨(multiLevelFun k m hm β j (Nat.le_of_lt hj) x).val,
          multiLevelFun_lt_pow k m hm β j (Nat.le_of_lt hj) x⟩
        ⟨(x.val / m ^ j) % m, Nat.mod_lt _ hm⟩).val := by
  rw [multiLevelFun_succ_val, Nat.mul_add_mod, Nat.mod_eq_of_lt (Fin.isLt _)]

/-- For every `i ≤ j ≤ k` and `x : Fin (m ^ k)`, `⌊π_j(x) / m ^ (j - i)⌋ = π_i(x)`. -/
theorem multiLevelFun_div_pow_eq (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ k) (x : Fin (m ^ k)) :
    (multiLevelFun k m hm β j hj x).val / m ^ (j - i) =
      (multiLevelFun k m hm β i (hij.trans hj) x).val := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    simp
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hid : i ≤ d := Nat.lt_succ_iff.mp hlt
      have hd_sub : d + 1 - i = (d - i) + 1 := Nat.succ_sub hid
      rw [hd_sub, pow_succ', ← Nat.div_div_eq_div_mul, multiLevelFun_succ_div_eq]
      exact ih hid (Nat.le_of_lt hj)

private theorem mul_add_lt_pow_sub {k m j a t : ℕ} (hj : j + 1 ≤ k)
    (ha : a < m ^ (k - (j + 1))) (ht : t < m) :
    m * a + t < m ^ (k - j) := by
  have hsub : k - j = (k - (j + 1)) + 1 := by omega
  calc m * a + t < m * a + m := Nat.add_lt_add_left ht _
    _ = m * (a + 1) := by ring
    _ ≤ m * m ^ (k - (j + 1)) := Nat.mul_le_mul_left m ha
    _ = m ^ (k - j) := by rw [hsub, pow_succ']

/-- **Invariant (a)**: for every `j ≤ k` and `a < m ^ (k - j)`, `multiLevelFun k m hm β j hj`
maps `levelInterval k m j a` bijectively onto `{y : Fin (m ^ k) | y.val < m ^ j}`. -/
theorem multiLevelFun_bijOn_levelInterval (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : ℕ) (hj : j ≤ k) {a : ℕ} (ha : a < m ^ (k - j)) :
    Set.BijOn (multiLevelFun k m hm β j hj) (levelInterval k m j a)
      {y : Fin (m ^ k) | y.val < m ^ j} := by
  induction j generalizing a with
  | zero =>
    have ha_lt : a < m ^ k := by simpa only [Nat.sub_zero] using ha
    refine ⟨fun x _ ↦ Nat.zero_lt_one, fun x hx y hy _ ↦ ?_, fun y hy ↦ ?_⟩
    · rw [mem_levelInterval, pow_zero, Nat.div_one] at hx hy
      exact Fin.ext (hx.trans hy.symm)
    · refine ⟨⟨a, ha_lt⟩, ?_, Fin.ext ?_⟩
      · rw [mem_levelInterval, pow_zero, Nat.div_one]
      · simp only [Set.mem_ofPred_eq, pow_zero, Nat.lt_one_iff] at hy
        exact hy.symm
  | succ d ih =>
    have hd : d ≤ k := Nat.le_of_lt hj
    refine ⟨fun x _ ↦ multiLevelFun_lt_pow k m hm β (d + 1) hj x, ?_, ?_⟩
    · intro x hx y hy hxy
      have hxy_val : (multiLevelFun k m hm β (d + 1) hj x).val =
          (multiLevelFun k m hm β (d + 1) hj y).val := congrArg Fin.val hxy
      have hdiv_eq : (multiLevelFun k m hm β d hd x).val =
          (multiLevelFun k m hm β d hd y).val := by
        rw [← multiLevelFun_succ_div_eq k m hm β d hj x,
          ← multiLevelFun_succ_div_eq k m hm β d hj y, hxy_val]
      have hmod_eq := congrArg (· % m) hxy_val
      rw [multiLevelFun_succ_mod_eq, multiLevelFun_succ_mod_eq] at hmod_eq
      have hax : x.val / m ^ (d + 1) = a := mem_levelInterval.mp hx
      have hay : y.val / m ^ (d + 1) = a := mem_levelInterval.mp hy
      have ha_fin : (⟨x.val / m ^ (d + 1), div_pow_succ_lt hj x⟩ : Fin (m ^ (k - (d + 1)))) =
          ⟨y.val / m ^ (d + 1), div_pow_succ_lt hj y⟩ :=
        Fin.ext (hax.trans hay.symm)
      have hs_fin : (⟨(multiLevelFun k m hm β d hd x).val,
            multiLevelFun_lt_pow k m hm β d hd x⟩ : Fin (m ^ d)) =
          ⟨(multiLevelFun k m hm β d hd y).val, multiLevelFun_lt_pow k m hm β d hd y⟩ :=
        Fin.ext hdiv_eq
      rw [ha_fin, hs_fin] at hmod_eq
      have ht_eq : (x.val / m ^ d) % m = (y.val / m ^ d) % m :=
        congrArg Fin.val ((β ⟨d, hj⟩ _ _).injective (Fin.ext hmod_eq))
      have hxd : x ∈ levelInterval k m d (m * a + (x.val / m ^ d) % m) := by
        rw [mem_levelInterval]
        have hquot : (x.val / m ^ d) / m = a := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
          exact hax
        rw [← hquot, Nat.div_add_mod]
      have hyd : y ∈ levelInterval k m d (m * a + (x.val / m ^ d) % m) := by
        rw [mem_levelInterval, ht_eq]
        have hquot : (y.val / m ^ d) / m = a := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
          exact hay
        rw [← hquot, Nat.div_add_mod]
      have ha' : m * a + (x.val / m ^ d) % m < m ^ (k - d) :=
        mul_add_lt_pow_sub hj ha (Nat.mod_lt _ hm)
      exact (ih hd ha').injOn hxd hyd (Fin.ext hdiv_eq)
    · intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      have hs_lt : y.val / m < m ^ d := by
        rw [pow_succ'] at hy
        exact Nat.div_lt_of_lt_mul hy
      have hr_lt : y.val % m < m := Nat.mod_lt _ hm
      let a_fin : Fin (m ^ (k - (d + 1))) := ⟨a, ha⟩
      let s_fin : Fin (m ^ d) := ⟨y.val / m, hs_lt⟩
      let r_fin : Fin m := ⟨y.val % m, hr_lt⟩
      let t_fin : Fin m := (β ⟨d, hj⟩ a_fin s_fin).symm r_fin
      have ha' : m * a + t_fin.val < m ^ (k - d) := mul_add_lt_pow_sub hj ha t_fin.isLt
      have hy_d : (⟨y.val / m, hs_lt.trans_le (Nat.pow_le_pow_right hm hd)⟩ : Fin (m ^ k)) ∈
          {z : Fin (m ^ k) | z.val < m ^ d} := hs_lt
      obtain ⟨x, hx_d, hπx⟩ := (ih hd ha').surjOn hy_d
      have hπx_val : (multiLevelFun k m hm β d hd x).val = y.val / m := congrArg Fin.val hπx
      have hx_succ : x ∈ levelInterval k m (d + 1) a :=
        (mem_levelInterval_succ_iff hm).mpr ⟨t_fin, hx_d⟩
      have hx_mod : (x.val / m ^ d) % m = t_fin.val := by
        have h1 : x.val / m ^ d = m * a + t_fin.val := mem_levelInterval.mp hx_d
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt t_fin.isLt]
      refine ⟨x, hx_succ, Fin.ext ?_⟩
      rw [multiLevelFun_succ_val]
      have ha_eq : (⟨x.val / m ^ (d + 1), div_pow_succ_lt hj x⟩ : Fin (m ^ (k - (d + 1)))) =
          a_fin := Fin.ext (mem_levelInterval.mp hx_succ)
      have hs_eq : (⟨(multiLevelFun k m hm β d hd x).val,
            multiLevelFun_lt_pow k m hm β d hd x⟩ : Fin (m ^ d)) = s_fin := Fin.ext hπx_val
      have ht_eq : (⟨(x.val / m ^ d) % m, Nat.mod_lt _ hm⟩ : Fin m) = t_fin := Fin.ext hx_mod
      rw [ha_eq, hs_eq, ht_eq, hπx_val]
      have hβ_eq : (β ⟨d, hj⟩ a_fin s_fin t_fin).val = y.val % m :=
        congrArg Fin.val ((β ⟨d, hj⟩ a_fin s_fin).apply_symm_apply r_fin)
      rw [hβ_eq, Nat.div_add_mod]

/-- **Invariant (b)**: for every `i ≤ j ≤ k` and `a < m ^ (k - i)`, the restrictions of `π_i` and
`π_j` to `levelInterval k m i a` are order-isomorphic. -/
theorem multiLevelFun_isOrderIsomorphic_levelInterval (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) {a : ℕ} (ha : a < m ^ (k - i)) :
    IsOrderIsomorphic
      (fun x : levelInterval k m i a ↦ multiLevelFun k m hm β i (hij.trans hj) x.1)
      (fun x : levelInterval k m i a ↦ multiLevelFun k m hm β j hj x.1) := by
  intro x y
  let d := m ^ (j - i)
  have hdiv_x : (multiLevelFun k m hm β j hj x.1).val / d =
      (multiLevelFun k m hm β i (hij.trans hj) x.1).val :=
    multiLevelFun_div_pow_eq k m hm β hij hj x.1
  have hdiv_y : (multiLevelFun k m hm β j hj y.1).val / d =
      (multiLevelFun k m hm β i (hij.trans hj) y.1).val :=
    multiLevelFun_div_pow_eq k m hm β hij hj y.1
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · change (multiLevelFun k m hm β i (hij.trans hj) x.1).val <
        (multiLevelFun k m hm β i (hij.trans hj) y.1).val at hlt
    rw [← hdiv_x, ← hdiv_y] at hlt
    by_contra hge
    have hle : (multiLevelFun k m hm β j hj y.1).val ≤ (multiLevelFun k m hm β j hj x.1).val :=
      Nat.le_of_not_lt hge
    exact not_lt_of_ge (Nat.div_le_div_right hle) hlt
  · change (multiLevelFun k m hm β j hj x.1).val < (multiLevelFun k m hm β j hj y.1).val at hlt
    have hle : (multiLevelFun k m hm β i (hij.trans hj) x.1).val ≤
        (multiLevelFun k m hm β i (hij.trans hj) y.1).val := by
      rw [← hdiv_x, ← hdiv_y]
      exact Nat.div_le_div_right (le_of_lt hlt)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hxy : x.1 = y.1 :=
      (multiLevelFun_bijOn_levelInterval k m hm β i (hij.trans hj) ha).injOn x.2 y.2 heq
    rw [hxy] at hlt
    exact lt_irrefl _ hlt

/-- Bijectivity of the stage-`k` function `multiLevelFun k m hm β k le_rfl` on `Fin (m ^ k)`. -/
theorem multiLevelFun_k_bijective (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) :
    Function.Bijective (multiLevelFun k m hm β k le_rfl) := by
  rw [← Set.bijOn_univ]
  have hbij := multiLevelFun_bijOn_levelInterval k m hm β k le_rfl (a := 0) (by simp)
  have hdom : levelInterval k m k 0 = Set.univ := by
    ext x
    simp [Nat.div_eq_of_lt x.isLt]
  have hcod : {y : Fin (m ^ k) | y.val < m ^ k} = Set.univ := by
    ext y
    simp
  rwa [hdom, hcod] at hbij

/-- The final permutation `π = π_k : Equiv.Perm (Fin (m ^ k))` obtained at level `k` of the
multi-level construction. -/
noncomputable def finalMultiLevelPerm (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) :
    Equiv.Perm (Fin (m ^ k)) :=
  Equiv.ofBijective (multiLevelFun k m hm β k le_rfl) (multiLevelFun_k_bijective k m hm β)

theorem finalMultiLevelPerm_def (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) :
    finalMultiLevelPerm k m hm β =
      Equiv.ofBijective (multiLevelFun k m hm β k le_rfl) (multiLevelFun_k_bijective k m hm β) :=
  rfl

@[simp, grind =] theorem finalMultiLevelPerm_apply (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (x : Fin (m ^ k)) :
    finalMultiLevelPerm k m hm β x = multiLevelFun k m hm β k le_rfl x := by
  simp [finalMultiLevelPerm]

/-! ### 3. Level Slices and Slice Hasse Induced-Subgraph Isomorphism -/

/-- Level-`(j + 1)` slice `K^{(j + 1)}_{a, s} = {x ∈ J_{j + 1, a} | π_j(x) = s}`. -/
def levelSlice (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) : Set (Fin (m ^ k)) :=
  {x ∈ levelInterval k m (j.val + 1) a.val |
    (multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x).val = s.val}

theorem levelSlice_def (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    levelSlice k m hm β j a s =
      {x ∈ levelInterval k m (j.val + 1) a.val |
        (multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x).val = s.val} :=
  rfl

@[simp, grind =] theorem mem_levelSlice {k m : ℕ} {hm : 0 < m} {β : GadgetTable k m} {j : Fin k}
    {a : Fin (m ^ (k - (j.val + 1)))} {s : Fin (m ^ j.val)} {x : Fin (m ^ k)} :
    x ∈ levelSlice k m hm β j a s ↔
      x.val / m ^ (j.val + 1) = a.val ∧
        (multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x).val = s.val :=
  Iff.rfl

theorem levelSlice_subset_levelInterval (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    levelSlice k m hm β j a s ⊆ levelInterval k m (j.val + 1) a.val :=
  fun _ hx ↦ hx.1

/-- Finset version of the level slice `K^{(j + 1)}_{a, s}`. -/
def levelSliceFinset (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) : Finset (Fin (m ^ k)) :=
  (levelIntervalFinset k m (j.val + 1) a.val).filter fun x ↦
    (multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x).val = s.val

theorem levelSliceFinset_def (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    levelSliceFinset k m hm β j a s =
      (levelIntervalFinset k m (j.val + 1) a.val).filter fun x ↦
        (multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x).val = s.val :=
  rfl

@[simp, grind =] theorem mem_levelSliceFinset {k m : ℕ} {hm : 0 < m} {β : GadgetTable k m}
    {j : Fin k} {a : Fin (m ^ (k - (j.val + 1)))} {s : Fin (m ^ j.val)} {x : Fin (m ^ k)} :
    x ∈ levelSliceFinset k m hm β j a s ↔
      x.val / m ^ (j.val + 1) = a.val ∧
        (multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x).val = s.val := by
  simp [levelSliceFinset]

@[simp, grind =] theorem coe_levelSliceFinset (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    (levelSliceFinset k m hm β j a s : Set (Fin (m ^ k))) = levelSlice k m hm β j a s := by
  ext x
  simp

/-- For fixed `j : Fin k`, the slices `levelSliceFinset k m hm β j a s` indexed by `(a, s)` are
pairwise disjoint. -/
theorem pairwiseDisjoint_levelSliceFinset (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k) :
    (Set.univ : Set (Fin (m ^ (k - (j.val + 1))) × Fin (m ^ j.val))).PairwiseDisjoint
      (fun p ↦ levelSliceFinset k m hm β j p.1 p.2) := by
  intro p _ q _ hpq
  refine Finset.disjoint_left.mpr fun x hxp hxq ↦ hpq (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · rw [mem_levelSliceFinset] at hxp hxq
    exact hxp.1.symm.trans hxq.1
  · rw [mem_levelSliceFinset] at hxp hxq
    exact hxp.2.symm.trans hxq.2

/-- For fixed `j : Fin k`, the slices `levelSliceFinset k m hm β j a s` partition `Fin (m ^ k)`. -/
theorem biUnion_levelSliceFinset (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k) :
    Finset.univ.biUnion
      (fun p : Fin (m ^ (k - (j.val + 1))) × Fin (m ^ j.val) ↦
        levelSliceFinset k m hm β j p.1 p.2) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_levelSliceFinset, iff_true]
  refine ⟨(⟨x.val / m ^ (j.val + 1), div_pow_succ_lt j.isLt x⟩,
    ⟨(multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x).val,
      multiLevelFun_lt_pow k m hm β j.val (Nat.le_of_lt j.isLt) x⟩), rfl, rfl⟩

/-- Characterizes membership in `levelSlice k m hm β j a s` with `(x.val / m ^ j.val) % m = t`
as membership in `levelInterval k m j.val (m * a.val + t.val)` with `π_j(x) = s`. -/
private theorem mem_levelSlice_and_mod_iff {k m : ℕ} (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) (x : Fin (m ^ k)) (t : Fin m) :
    (x ∈ levelSlice k m hm β j a s ∧ (x.val / m ^ j.val) % m = t.val) ↔
      (x ∈ levelInterval k m j.val (m * a.val + t.val) ∧
        (multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x).val = s.val) := by
  simp only [mem_levelSlice, mem_levelInterval]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨?_, h2⟩, ?_⟩⟩
  · have hquot : (x.val / m ^ j.val) / m = a.val := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      exact h1
    rw [← hquot, ← h3, Nat.div_add_mod]
  · rw [pow_succ, ← Nat.div_div_eq_div_mul, h1, Nat.mul_add_div hm, Nat.div_eq_of_lt t.isLt,
      Nat.add_zero]
  · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]

/-- Canonical increasing order isomorphism `levelSlice k m hm β j a s ≃o Fin m`, mapping each
slice element `x` to `(x.val / m ^ j.val) % m`. -/
noncomputable def levelSliceOrderIso (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    levelSlice k m hm β j a s ≃o Fin m :=
  let toF : levelSlice k m hm β j a s → Fin m :=
    fun x ↦ ⟨(x.1.val / m ^ j.val) % m, Nat.mod_lt _ hm⟩
  have hstrict : StrictMono toF := fun x y hxy ↦ by
    change (x.1.val / m ^ j.val) % m < (y.1.val / m ^ j.val) % m
    have hx_sub : x.1 ∈ levelInterval k m j.val (m * a.val + (x.1.val / m ^ j.val) % m) :=
      ((mem_levelSlice_and_mod_iff hm β j a s x.1 ⟨_, Nat.mod_lt _ hm⟩).mp ⟨x.2, rfl⟩).1
    have hy_sub : y.1 ∈ levelInterval k m j.val (m * a.val + (y.1.val / m ^ j.val) % m) :=
      ((mem_levelSlice_and_mod_iff hm β j a s y.1 ⟨_, Nat.mod_lt _ hm⟩).mp ⟨y.2, rfl⟩).1
    have hdiv_le : m * a.val + (x.1.val / m ^ j.val) % m ≤
        m * a.val + (y.1.val / m ^ j.val) % m := by
      rw [← mem_levelInterval.mp hx_sub, ← mem_levelInterval.mp hy_sub]
      exact Nat.div_le_div_right (le_of_lt hxy)
    have hmod_le : (x.1.val / m ^ j.val) % m ≤ (y.1.val / m ^ j.val) % m := by omega
    refine lt_of_le_of_ne hmod_le fun heq ↦ ?_
    have hy_same : y.1 ∈ levelInterval k m j.val (m * a.val + (x.1.val / m ^ j.val) % m) := by
      rw [heq]
      exact hy_sub
    have ha' : m * a.val + (x.1.val / m ^ j.val) % m < m ^ (k - j.val) :=
      mul_add_lt_pow_sub j.isLt a.isLt (Nat.mod_lt _ hm)
    have hπ_eq : multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x.1 =
        multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) y.1 :=
      Fin.ext (x.2.2.trans y.2.2.symm)
    have hxy_eq : x.1 = y.1 :=
      (multiLevelFun_bijOn_levelInterval k m hm β j.val (Nat.le_of_lt j.isLt) ha').injOn
        hx_sub hy_same hπ_eq
    exact lt_irrefl _ (Subtype.ext hxy_eq ▸ hxy)
  have hsurj : Function.Surjective toF := fun t ↦ by
    have ha' : m * a.val + t.val < m ^ (k - j.val) := mul_add_lt_pow_sub j.isLt a.isLt t.isLt
    have hs_mem : (⟨s.val, s.isLt.trans_le (Nat.pow_le_pow_right hm (Nat.le_of_lt j.isLt))⟩ :
        Fin (m ^ k)) ∈ {y : Fin (m ^ k) | y.val < m ^ j.val} := s.isLt
    obtain ⟨x, hx_sub, hπx⟩ :=
      (multiLevelFun_bijOn_levelInterval k m hm β j.val (Nat.le_of_lt j.isLt) ha').surjOn hs_mem
    obtain ⟨hx_slice, hx_mod⟩ :=
      (mem_levelSlice_and_mod_iff hm β j a s x t).mpr ⟨hx_sub, congrArg Fin.val hπx⟩
    exact ⟨⟨x, hx_slice⟩, Fin.ext hx_mod⟩
  { toEquiv := Equiv.ofBijective toF ⟨hstrict.injective, hsurj⟩
    map_rel_iff' := hstrict.le_iff_le }

@[simp, grind =] theorem levelSliceOrderIso_apply (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val))
    (x : levelSlice k m hm β j a s) :
    levelSliceOrderIso k m hm β j a s x = ⟨(x.1.val / m ^ j.val) % m, Nat.mod_lt _ hm⟩ :=
  rfl

/-- Every level slice `levelSliceFinset k m hm β j a s` has cardinality `m`. -/
theorem card_levelSliceFinset (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    (levelSliceFinset k m hm β j a s).card = m := by
  have heq : levelSliceFinset k m hm β j a s ≃ Fin m :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_levelSliceFinset).trans
      (levelSliceOrderIso k m hm β j a s).toEquiv
  rw [← Fintype.card_coe, Fintype.card_congr heq, Fintype.card_fin]

theorem mem_levelInterval_levelSliceOrderIso_symm (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) (t : Fin m) :
    ((levelSliceOrderIso k m hm β j a s).symm t).1 ∈
      levelInterval k m j.val (m * a.val + t.val) := by
  let x := (levelSliceOrderIso k m hm β j a s).symm t
  have hmod : (x.1.val / m ^ j.val) % m = t.val :=
    congrArg Fin.val ((levelSliceOrderIso k m hm β j a s).apply_symm_apply t)
  exact ((mem_levelSlice_and_mod_iff hm β j a s x.1 t).mp ⟨x.2, hmod⟩).1

@[simp, grind =] theorem multiLevelFun_levelSliceOrderIso_symm (k m : ℕ) (hm : 0 < m)
    (β : GadgetTable k m) (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val))
    (t : Fin m) :
    (multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt)
      ((levelSliceOrderIso k m hm β j a s).symm t).1).val = s.val :=
  ((levelSliceOrderIso k m hm β j a s).symm t).2.2

@[simp, grind =] theorem multiLevelFun_succ_levelSliceOrderIso_symm (k m : ℕ) (hm : 0 < m)
    (β : GadgetTable k m) (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val))
    (t : Fin m) :
    (multiLevelFun k m hm β (j.val + 1) j.isLt
      ((levelSliceOrderIso k m hm β j a s).symm t).1).val = m * s.val + (β j a s t).val := by
  let x := (levelSliceOrderIso k m hm β j a s).symm t
  rw [multiLevelFun_succ_val]
  have ha_eq : (⟨x.1.val / m ^ (j.val + 1), div_pow_succ_lt j.isLt x.1⟩ :
      Fin (m ^ (k - (j.val + 1)))) = a := Fin.ext x.2.1
  have hs_eq : (⟨(multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) x.1).val,
        multiLevelFun_lt_pow k m hm β j.val (Nat.le_of_lt j.isLt) x.1⟩ : Fin (m ^ j.val)) = s :=
    Fin.ext x.2.2
  have ht_eq : (⟨(x.1.val / m ^ j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = t :=
    (levelSliceOrderIso k m hm β j a s).apply_symm_apply t
  rw [ha_eq, hs_eq, ht_eq, x.2.2]

/-- Order-isolation of the level slice `levelSlice k m hm β j a s` inside
`levelInterval k m (j.val + 1) a.val` under `finalMultiLevelPerm k m hm β`. -/
theorem levelSlice_order_isolated (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    ∀ ⦃x y z : Fin (m ^ k)⦄,
      x ∈ levelSlice k m hm β j a s → z ∈ levelSlice k m hm β j a s →
      y ∈ levelInterval k m (j.val + 1) a.val →
      finalMultiLevelPerm k m hm β x < finalMultiLevelPerm k m hm β y →
      finalMultiLevelPerm k m hm β y < finalMultiLevelPerm k m hm β z →
      y ∈ levelSlice k m hm β j a s := by
  intro x y z hx hz hy hxy hyz
  refine ⟨hy, ?_⟩
  let d := m ^ (k - j.val)
  have hdiv_x : (finalMultiLevelPerm k m hm β x).val / d = s.val := by
    rw [finalMultiLevelPerm_apply, multiLevelFun_div_pow_eq k m hm β (Nat.le_of_lt j.isLt) le_rfl]
    exact hx.2
  have hdiv_z : (finalMultiLevelPerm k m hm β z).val / d = s.val := by
    rw [finalMultiLevelPerm_apply, multiLevelFun_div_pow_eq k m hm β (Nat.le_of_lt j.isLt) le_rfl]
    exact hz.2
  have hdiv_y : (finalMultiLevelPerm k m hm β y).val / d =
      (multiLevelFun k m hm β j.val (Nat.le_of_lt j.isLt) y).val := by
    rw [finalMultiLevelPerm_apply, multiLevelFun_div_pow_eq k m hm β (Nat.le_of_lt j.isLt) le_rfl]
  rw [← hdiv_y]
  have h1 : s.val ≤ (finalMultiLevelPerm k m hm β y).val / d :=
    hdiv_x ▸ Nat.div_le_div_right (le_of_lt hxy)
  have h2 : (finalMultiLevelPerm k m hm β y).val / d ≤ s.val :=
    hdiv_z ▸ Nat.div_le_div_right (le_of_lt hyz)
  exact le_antisymm h2 h1

/-- Order-isomorphism between `finalMultiLevelPerm k m hm β` restricted to
`levelSlice k m hm β j a s` and the gadget permutation `β j a s`. -/
theorem finalMultiLevelPerm_slice_isOrderIsomorphic (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    IsOrderIsomorphic
      (fun t : Fin m ↦
        finalMultiLevelPerm k m hm β ((levelSliceOrderIso k m hm β j a s).symm t).1)
      (β j a s) := by
  intro t₁ t₂
  let u₁ : levelInterval k m (j.val + 1) a.val :=
    ⟨((levelSliceOrderIso k m hm β j a s).symm t₁).1,
      ((levelSliceOrderIso k m hm β j a s).symm t₁).2.1⟩
  let u₂ : levelInterval k m (j.val + 1) a.val :=
    ⟨((levelSliceOrderIso k m hm β j a s).symm t₂).1,
      ((levelSliceOrderIso k m hm β j a s).symm t₂).2.1⟩
  have hiso := multiLevelFun_isOrderIsomorphic_levelInterval k m hm β j.isLt le_rfl a.isLt u₁ u₂
  change multiLevelFun k m hm β k le_rfl u₁.1 < multiLevelFun k m hm β k le_rfl u₂.1 ↔
    (β j a s t₁).val < (β j a s t₂).val
  refine hiso.symm.trans ?_
  change (multiLevelFun k m hm β (j.val + 1) j.isLt
      ((levelSliceOrderIso k m hm β j a s).symm t₁).1).val <
    (multiLevelFun k m hm β (j.val + 1) j.isLt
      ((levelSliceOrderIso k m hm β j a s).symm t₂).1).val ↔
    (β j a s t₁).val < (β j a s t₂).val
  rw [multiLevelFun_succ_levelSliceOrderIso_symm, multiLevelFun_succ_levelSliceOrderIso_symm]
  omega

/-- Canonical graph isomorphism between the subgraph of
`permHasseGraph (finalMultiLevelPerm k m hm β)` induced on `levelSlice k m hm β j a s` and
`permHasseGraph (β j a s)`. -/
noncomputable def finalMultiLevelPermSliceHasseIso (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    (permHasseGraph (finalMultiLevelPerm k m hm β)).induce (levelSlice k m hm β j a s) ≃g
      permHasseGraph (β j a s) :=
  permHasseGraphInduceSliceIso
    (levelSlice_subset_levelInterval k m hm β j a s)
    (fun _ _ _ hx hz hxy hyz ↦ levelInterval_convex hx hz hxy hyz)
    (levelSlice_order_isolated k m hm β j a s)
    (levelSliceOrderIso k m hm β j a s)
    (finalMultiLevelPerm_slice_isOrderIsomorphic k m hm β j a s)

@[simp, grind =] theorem finalMultiLevelPermSliceHasseIso_toEquiv (k m : ℕ) (hm : 0 < m)
    (β : GadgetTable k m) (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    (finalMultiLevelPermSliceHasseIso k m hm β j a s).toEquiv =
      (levelSliceOrderIso k m hm β j a s).toEquiv :=
  rfl

/-- **Slice Hasse Isomorphism**: for every slice `K^{(j + 1)}_{a, s}`, the induced subgraph of
`permHasseGraph (finalMultiLevelPerm k m hm β)` on `levelSlice k m hm β j a s` is isomorphic via
`(levelSliceOrderIso k m hm β j a s).toEquiv` to `permHasseGraph (β j a s)`. -/
theorem finalMultiLevelPerm_slice_hasse_iso (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) :
    ∃ φ : (permHasseGraph (finalMultiLevelPerm k m hm β)).induce
      (levelSlice k m hm β j a s) ≃g permHasseGraph (β j a s),
      φ.toEquiv = (levelSliceOrderIso k m hm β j a s).toEquiv :=
  ⟨finalMultiLevelPermSliceHasseIso k m hm β j a s,
    finalMultiLevelPermSliceHasseIso_toEquiv k m hm β j a s⟩

/-- Pullback of `I ∩ levelSliceFinset k m hm β j a s` along
`(levelSliceOrderIso k m hm β j a s).symm` into `Finset (Fin m)`. -/
noncomputable def slicePullback (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val))
    (I : Finset (Fin (m ^ k))) : Finset (Fin m) :=
  Finset.univ.filter fun t : Fin m ↦
    ((levelSliceOrderIso k m hm β j a s).symm t).1 ∈ I ∩ levelSliceFinset k m hm β j a s

theorem slicePullback_def (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val))
    (I : Finset (Fin (m ^ k))) :
    slicePullback k m hm β j a s I =
      Finset.univ.filter fun t : Fin m ↦
        ((levelSliceOrderIso k m hm β j a s).symm t).1 ∈
          I ∩ levelSliceFinset k m hm β j a s :=
  rfl

@[simp, grind =] theorem mem_slicePullback {k m : ℕ} {hm : 0 < m} {β : GadgetTable k m} {j : Fin k}
    {a : Fin (m ^ (k - (j.val + 1)))} {s : Fin (m ^ j.val)} {I : Finset (Fin (m ^ k))}
    {t : Fin m} :
    t ∈ slicePullback k m hm β j a s I ↔
      ((levelSliceOrderIso k m hm β j a s).symm t).1 ∈ I := by
  simp only [slicePullback, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    mem_levelSliceFinset, and_iff_left_iff_imp]
  intro _
  exact ((levelSliceOrderIso k m hm β j a s).symm t).2

/-- Pulling back `I` along `levelSliceOrderIso` preserves the cardinality of the slice intersection
`I ∩ levelSliceFinset k m hm β j a s`. -/
theorem card_slicePullback (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) (I : Finset (Fin (m ^ k))) :
    (slicePullback k m hm β j a s I).card = (I ∩ levelSliceFinset k m hm β j a s).card := by
  let f : Fin m → Fin (m ^ k) := fun t ↦ ((levelSliceOrderIso k m hm β j a s).symm t).1
  have hinj : Set.InjOn f (slicePullback k m hm β j a s I : Set (Fin m)) := fun t₁ _ t₂ _ heq ↦
    (levelSliceOrderIso k m hm β j a s).symm.injective (Subtype.ext heq)
  have himg : (slicePullback k m hm β j a s I).image f =
      I ∩ levelSliceFinset k m hm β j a s := by
    ext x
    simp only [Finset.mem_image, mem_slicePullback, Finset.mem_inter, mem_levelSliceFinset, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, ((levelSliceOrderIso k m hm β j a s).symm t).2⟩
    · rintro ⟨hxI, hxS⟩
      refine ⟨levelSliceOrderIso k m hm β j a s ⟨x, hxS⟩, ?_, ?_⟩
      · have hsymm := congrArg Subtype.val
          ((levelSliceOrderIso k m hm β j a s).symm_apply_apply ⟨x, hxS⟩)
        rw [hsymm]
        exact hxI
      · exact congrArg Subtype.val
          ((levelSliceOrderIso k m hm β j a s).symm_apply_apply ⟨x, hxS⟩)
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- Any independent set `I` in `permHasseGraph (finalMultiLevelPerm k m hm β)` pulls back to an
independent set `slicePullback k m hm β j a s I` in `permHasseGraph (β j a s)`. -/
theorem isIndepSet_slicePullback (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m) (j : Fin k)
    (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val)) {I : Finset (Fin (m ^ k))}
    (hI : (permHasseGraph (finalMultiLevelPerm k m hm β)).IsIndepSet (I : Set (Fin (m ^ k)))) :
    (permHasseGraph (β j a s)).IsIndepSet (slicePullback k m hm β j a s I : Set (Fin m)) := by
  intro t₁ ht₁ t₂ ht₂ hne hadj
  rw [Finset.mem_coe, mem_slicePullback] at ht₁ ht₂
  let u₁ : levelSlice k m hm β j a s := (levelSliceOrderIso k m hm β j a s).symm t₁
  let u₂ : levelSlice k m hm β j a s := (levelSliceOrderIso k m hm β j a s).symm t₂
  have hune : u₁.1 ≠ u₂.1 := fun heq ↦
    hne ((levelSliceOrderIso k m hm β j a s).symm.injective (Subtype.ext heq))
  have hφu₁ : finalMultiLevelPermSliceHasseIso k m hm β j a s u₁ = t₁ :=
    (levelSliceOrderIso k m hm β j a s).apply_symm_apply t₁
  have hφu₂ : finalMultiLevelPermSliceHasseIso k m hm β j a s u₂ = t₂ :=
    (levelSliceOrderIso k m hm β j a s).apply_symm_apply t₂
  have hadj_u : (permHasseGraph (finalMultiLevelPerm k m hm β)).Adj u₁.1 u₂.1 := by
    change ((permHasseGraph (finalMultiLevelPerm k m hm β)).induce
      (levelSlice k m hm β j a s)).Adj u₁ u₂
    rw [← (finalMultiLevelPermSliceHasseIso k m hm β j a s).map_rel_iff, hφu₁, hφu₂]
    exact hadj
  exact hI ht₁ ht₂ hune hadj_u

/-- For any independent set `I` in `permHasseGraph (finalMultiLevelPerm k m hm β)`, its
intersection with each slice `levelSliceFinset k m hm β j a s` has size at most
`(permHasseGraph (β j a s)).indepNum`. -/
theorem card_inter_levelSliceFinset_le_indepNum (k m : ℕ) (hm : 0 < m) (β : GadgetTable k m)
    (j : Fin k) (a : Fin (m ^ (k - (j.val + 1)))) (s : Fin (m ^ j.val))
    {I : Finset (Fin (m ^ k))}
    (hI : (permHasseGraph (finalMultiLevelPerm k m hm β)).IsIndepSet (I : Set (Fin (m ^ k)))) :
    (I ∩ levelSliceFinset k m hm β j a s).card ≤ (permHasseGraph (β j a s)).indepNum := by
  rw [← card_slicePullback k m hm β j a s I]
  exact (isIndepSet_slicePullback k m hm β j a s hI).card_le_indepNum

/-! ### 4. Two-Level Benchmark (`m = 4`, `k = 2`, `n = 16`) -/

/-- Construct a concrete permutation in `Equiv.Perm (Fin 4)` from four target values. -/
def perm4OfVals (a b c d : Fin 4)
    (hleft : ∀ x : Fin 4,
      (fun y : Fin 4 ↦
        if y = a then (0 : Fin 4) else if y = b then 1 else if y = c then 2 else 3)
        (match x with | 0 => a | 1 => b | 2 => c | 3 => d) = x)
    (hright : ∀ x : Fin 4,
      (match (if x = a then (0 : Fin 4) else if x = b then 1 else if x = c then 2 else 3) with
        | 0 => a | 1 => b | 2 => c | 3 => d) = x) :
    Equiv.Perm (Fin 4) where
  toFun
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
  invFun y := if y = a then (0 : Fin 4) else if y = b then 1 else if y = c then 2 else 3
  left_inv := hleft
  right_inv := hright

/-- Concrete gadget permutation `[1, 0, 3, 2]` on `Fin 4`. -/
def fig2Perm1032 : Equiv.Perm (Fin 4) :=
  perm4OfVals 1 0 3 2 (by decide) (by decide)

/-- Concrete gadget permutation `[3, 1, 0, 2]` on `Fin 4`. -/
def fig2Perm3102 : Equiv.Perm (Fin 4) :=
  perm4OfVals 3 1 0 2 (by decide) (by decide)

/-- Concrete gadget permutation `[1, 3, 0, 2]` on `Fin 4`. -/
def fig2Perm1302 : Equiv.Perm (Fin 4) :=
  perm4OfVals 1 3 0 2 (by decide) (by decide)

/-- Concrete gadget permutation `[3, 1, 2, 0]` on `Fin 4`. -/
def fig2Perm3120 : Equiv.Perm (Fin 4) :=
  perm4OfVals 3 1 2 0 (by decide) (by decide)

/-- Concrete gadget table for `m = 4`, `k = 2` (`n = 16`) producing the two-stage example with
first-stage sequence `[1, 0, 3, 2, 3, 1, 0, 2, 1, 3, 0, 2, 3, 1, 0, 2]` and final permutation
`[7, 1, 13, 11, 15, 5, 0, 9, 4, 12, 3, 10, 14, 6, 2, 8]`. -/
def fig2GadgetTable : GadgetTable 2 4
  | ⟨0, _⟩, ⟨0, _⟩, _ => fig2Perm1032
  | ⟨0, _⟩, ⟨1, _⟩, _ => fig2Perm3102
  | ⟨0, _⟩, ⟨2, _⟩, _ => fig2Perm1302
  | ⟨0, _⟩, ⟨3, _⟩, _ => fig2Perm3102
  | ⟨1, _⟩, _, ⟨0, _⟩ => fig2Perm1032
  | ⟨1, _⟩, _, ⟨1, _⟩ => fig2Perm3102
  | ⟨1, _⟩, _, ⟨2, _⟩ => fig2Perm3120
  | ⟨1, _⟩, _, ⟨3, _⟩ => fig2Perm1302

/-- Stage-1 evaluation of `fig2GadgetTable` on `Fin 16`. -/
theorem fig2_stage1_toList :
    List.ofFn
      (fun x : Fin 16 ↦ (multiLevelFun 2 4 (by decide) fig2GadgetTable 1 (by decide) x).val) =
      [1, 0, 3, 2, 3, 1, 0, 2, 1, 3, 0, 2, 3, 1, 0, 2] := by
  decide

/-- Final permutation evaluation of `fig2GadgetTable` on `Fin 16`. -/
theorem fig2_finalMultiLevelPerm_toList :
    List.ofFn (fun x : Fin 16 ↦ (finalMultiLevelPerm 2 4 (by decide) fig2GadgetTable x).val) =
      [7, 1, 13, 11, 15, 5, 0, 9, 4, 12, 3, 10, 14, 6, 2, 8] := by
  simp only [finalMultiLevelPerm_apply]
  decide

end Papers.arxiv_2609_01439
