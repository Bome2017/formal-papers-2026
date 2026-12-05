module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "On the Number of
   Distinct Topological Bases of a Finite Set of Size $N$", arXiv:2609.14102,
   https://arxiv.org/abs/2609.14102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14102.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Exact Small-$N$ Evaluation of Topological Bases

Formalizes the exact small-$N$ enumeration of topologies and valid topological bases for
$N \in \{0, 1, 2, 3\}$ from Lars Warren Ericson, *On the Number of Distinct Topological Bases of a
Finite Set of Size $N$* (`arXiv:2609.14102`).

Every topology on `Fin n` is transported across `topologicalSpaceEquivPreorder` to a preorder,
encoded as an `n * (n - 1)`-bit off-diagonal mask. Open sets and minimal neighborhoods are encoded
as `n`-bit masks, reducing `card_valid_bases` to finite sums evaluated by `decide` on domains of
size at most `64` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14102.offDiagEquivFin`: bijection between off-diagonal pairs in
  `Fin n × Fin n` and `Fin (n * (n - 1))`.
- `Papers.arxiv_2609_14102.preorderEquivMask`: bijection between preorders on `Fin n` and
  transitive bitmasks of width `n * (n - 1)`.
- `Papers.arxiv_2609_14102.card_topologicalSpace_fin_eq_mask_sum` and
  `Papers.arxiv_2609_14102.card_valid_bases_fin_eq_mask_sum`: bitmask sum identities for
  topologies and valid bases on `Fin n`.
- `Papers.arxiv_2609_14102.card_topologicalSpace_fin_zero`,
  `Papers.arxiv_2609_14102.card_topologicalSpace_fin_one`,
  `Papers.arxiv_2609_14102.card_topologicalSpace_fin_two`, and
  `Papers.arxiv_2609_14102.card_topologicalSpace_fin_three`: exact topology counts
  `1`, `1`, `4`, and `29` for `N = 0, 1, 2, 3`.
- `Papers.arxiv_2609_14102.card_valid_bases_small`: exact values `#(0) = 2`, `#(1) = 2`,
  `#(2) = 10`, and `#(3) = 142`.
- `Papers.arxiv_2609_14102.card_validBasisWithoutEmpty_small`: empty-excluding counts
  `1`, `1`, `5`, and `71`.
- `Papers.arxiv_2609_14102.card_valid_bases_fin_two_fiber_breakdown` and
  `Papers.arxiv_2609_14102.card_valid_bases_fin_three_fiber_breakdown`: exact fiber breakdowns
  for `N = 2` and `N = 3`.

## Source correspondence

-  (Section 4 table and `card_valid_bases_small`):
  `card_topologicalSpace_fin_zero`–`card_topologicalSpace_fin_three`,
  `card_valid_bases_zero`–`card_valid_bases_three`, `card_valid_bases_small`,
  `card_validBasisWithoutEmpty_small`, `card_fiber_top`,
  `card_valid_bases_fin_two_fiber_breakdown`, `card_valid_bases_fin_three_fiber_breakdown`,
  `card_valid_bases_of_card_eq_zero`–`card_valid_bases_of_card_eq_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14102

open Set TopologicalSpace
open scoped BigOperators Papers.arxiv_2609_14102

section BitmaskEncoding

/-- Bit index in `0, ..., n * (n - 1) - 1` associated to an ordered pair `(i, j)` in `Fin n`. -/
def offDiagIndex (n : ℕ) (i j : Fin n) : ℕ :=
  i.1 * (n - 1) + if j.1 < i.1 then j.1 else j.1 - 1

private theorem offDiagIndex_lt {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    offDiagIndex n i j < n * (n - 1) := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hi : i.1 < n := i.2; have hj : j.1 < n := j.2
  have hr : (if j.1 < i.1 then j.1 else j.1 - 1) < n - 1 := by split_ifs <;> omega
  dsimp [offDiagIndex]
  have h1 : i.1 * (n - 1) + (if j.1 < i.1 then j.1 else j.1 - 1) < (i.1 + 1) * (n - 1) := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hr _
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)

/-- Bijection between off-diagonal pairs on `Fin n` and `Fin (n * (n - 1))`. -/
def offDiagEquivFin (n : ℕ) : { p : Fin n × Fin n // p.1 ≠ p.2 } ≃ Fin (n * (n - 1)) where
  toFun p := ⟨offDiagIndex n p.1.1 p.1.2, offDiagIndex_lt p.2⟩
  invFun k :=
    have hk : k.1 < n * (n - 1) := k.2
    have hn1 : 0 < n - 1 := by rcases n with _ | _ | m <;> simp at hk ⊢
    let q := k.1 / (n - 1); let r := k.1 % (n - 1)
    have hq : q < n := (Nat.div_lt_iff_lt_mul hn1).mpr hk
    have hr : r < n - 1 := Nat.mod_lt _ hn1
    let jval := if r < q then r else r + 1
    have hj : jval < n := by dsimp [jval]; split_ifs <;> omega
    have hne : q ≠ jval := by dsimp [jval]; split_ifs <;> omega
    ⟨(⟨q, hq⟩, ⟨jval, hj⟩), fun h => hne (congrArg Fin.val h)⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    have hi : i.1 < n := i.2; have hj : j.1 < n := j.2; have hn1 : 0 < n - 1 := by omega
    let r := if j.1 < i.1 then j.1 else j.1 - 1
    have hr : r < n - 1 := by dsimp [r]; split_ifs <;> omega
    have hdiv : (offDiagIndex n i j) / (n - 1) = i.1 := by
      dsimp [offDiagIndex]
      rw [Nat.mul_comm, Nat.mul_add_div hn1, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod : (offDiagIndex n i j) % (n - 1) = r := by
      dsimp [offDiagIndex]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    refine Subtype.ext (Prod.ext (Fin.ext hdiv) (Fin.ext ?_))
    change (if (offDiagIndex n i j) % (n - 1) < (offDiagIndex n i j) / (n - 1) then
        (offDiagIndex n i j) % (n - 1) else (offDiagIndex n i j) % (n - 1) + 1) = j.1
    generalize (offDiagIndex n i j) / (n - 1) = q at hdiv ⊢
    generalize (offDiagIndex n i j) % (n - 1) = r' at hmod ⊢
    subst hdiv; subst hmod; dsimp [r]; split_ifs <;> omega
  right_inv k := by
    let q := k.1 / (n - 1); let r := k.1 % (n - 1); let jval := if r < q then r else r + 1
    have hj : (if jval < q then jval else jval - 1) = r := by dsimp [jval]; split_ifs <;> omega
    refine Fin.ext ?_
    change q * (n - 1) + (if jval < q then jval else jval - 1) = k.1
    rw [hj, Nat.mul_comm]; exact Nat.div_add_mod k.1 (n - 1)

/-- The underlying index of `offDiagEquivFin n p` is `offDiagIndex n p.1.1 p.1.2`. -/
@[simp]
theorem offDiagEquivFin_apply_val (n : ℕ) (p : { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    (offDiagEquivFin n p).1 = offDiagIndex n p.1.1 p.1.2 := by
  simp [offDiagEquivFin]

private def boolFunToMask : ∀ n : ℕ, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => (if f 0 then 1 else 0) + 2 * boolFunToMask n (fun i => f i.succ)

private theorem boolFunToMask_lt (n : ℕ) (f : Fin n → Bool) :
    boolFunToMask n f < 2 ^ n := by
  induction n with
  | zero => simp [boolFunToMask]
  | succ n ih =>
    dsimp [boolFunToMask]; have h := ih (fun i => f i.succ)
    rw [Nat.pow_succ']; split_ifs <;> omega

private theorem testBit_boolFunToMask (n : ℕ) (f : Fin n → Bool) (i : Fin n) :
    (boolFunToMask n f).testBit i.1 = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp [boolFunToMask]; cases h0 : f 0 <;> simp [Nat.testBit_zero]
    · dsimp [boolFunToMask]
      have hdiv : ((if f 0 then 1 else 0) + 2 * boolFunToMask n (fun k => f k.succ)) / 2 =
          boolFunToMask n (fun k => f k.succ) := by split_ifs <;> omega
      rw [← Nat.testBit_div_two, hdiv]; exact ih (fun k => f k.succ) j

private theorem fin_testBit_eq_false {w idx : ℕ} (x : Fin (2 ^ w)) (h : w ≤ idx) :
    x.1.testBit idx = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by omega) h))

/-- Reflexive binary relation on `Fin n` decoded from an `n * (n - 1)`-bit off-diagonal mask. -/
def maskRel (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) (i j : Fin n) : Bool :=
  decide (i = j) || m.val.testBit (offDiagIndex n i j)

/-- Diagonal entries of `maskRel n m` are always `true`. -/
@[simp]
theorem maskRel_self (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) (i : Fin n) :
    maskRel n m i i = true := by
  simp [maskRel]

/-- Off-diagonal entries of `maskRel n m` read bit `offDiagIndex n i j` of `m`. -/
theorem maskRel_of_ne (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) {i j : Fin n} (hij : i ≠ j) :
    maskRel n m i j = m.val.testBit (offDiagIndex n i j) := by
  simp [maskRel, hij]

/-- Boolean check that `maskRel n m` is transitive (and hence a preorder on `Fin n`). -/
def isPreorderMask (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      (List.finRange n).all fun k =>
        !(maskRel n m i j && maskRel n m j k) || maskRel n m i k

/-- `isPreorderMask n m = true` holds iff `maskRel n m` is transitive. -/
theorem isPreorderMask_eq_true_iff (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) :
    isPreorderMask n m = true ↔
      ∀ i j k : Fin n,
        maskRel n m i j = true → maskRel n m j k = true → maskRel n m i k = true := by
  simp only [isPreorderMask, List.all_eq_true, List.mem_finRange, true_implies]
  refine ⟨fun h i j k hij hjk => by simpa [hij, hjk] using h i j k, fun h i j k => ?_⟩
  cases hij : maskRel n m i j <;> cases hjk : maskRel n m j k
  exacts [by simp, by simp, by simp, by simpa [hij, hjk] using h i j k hij hjk]

private noncomputable def preorderToMask (n : ℕ) (p : Preorder (Fin n)) :
    Fin (2 ^ (n * (n - 1))) :=
  let _ := Classical.decRel p.le
  ⟨boolFunToMask (n * (n - 1)) fun k =>
    let pair := (offDiagEquivFin n).symm k; decide (p.le pair.1.1 pair.1.2),
    boolFunToMask_lt _ _⟩

private theorem maskRel_preorderToMask_iff (n : ℕ) (p : Preorder (Fin n)) (i j : Fin n) :
    maskRel n (preorderToMask n p) i j = true ↔ p.le i j := by
  let _ := Classical.decRel p.le
  by_cases hij : i = j
  · subst hij; exact iff_of_true (maskRel_self n _ i) (p.le_refl i)
  · rw [maskRel_of_ne n _ hij]
    let k := offDiagEquivFin n ⟨(i, j), hij⟩
    change (boolFunToMask (n * (n - 1)) _).testBit k.1 = true ↔ p.le i j
    rw [testBit_boolFunToMask, Equiv.symm_apply_apply]; simp

/-- Bijection between preorders on `Fin n` and transitive off-diagonal bitmasks. -/
noncomputable def preorderEquivMask (n : ℕ) :
    Preorder (Fin n) ≃ { m : Fin (2 ^ (n * (n - 1))) // isPreorderMask n m = true } where
  toFun p := ⟨preorderToMask n p, (isPreorderMask_eq_true_iff n _).mpr fun i j k hij hjk =>
    (maskRel_preorderToMask_iff n p i k).mpr
      (p.le_trans i j k ((maskRel_preorderToMask_iff n p i j).mp hij)
        ((maskRel_preorderToMask_iff n p j k).mp hjk))⟩
  invFun m :=
    { le := fun i j => maskRel n m.1 i j = true
      lt := fun i j => maskRel n m.1 i j = true ∧ ¬ maskRel n m.1 j i = true
      le_refl := fun i => maskRel_self n m.1 i
      le_trans := (isPreorderMask_eq_true_iff n m.1).mp m.2
      lt_iff_le_not_ge := fun _ _ => Iff.rfl }
  left_inv p := preorder_ext fun i j => maskRel_preorderToMask_iff n p i j
  right_inv m := by
    refine Subtype.ext (Fin.ext (Nat.eq_of_testBit_eq fun idx => ?_))
    by_cases hidx : idx < n * (n - 1)
    · let k : Fin (n * (n - 1)) := ⟨idx, hidx⟩
      change (boolFunToMask (n * (n - 1)) _).testBit k.1 = m.1.val.testBit idx
      rw [testBit_boolFunToMask]
      rcases hpair : (offDiagEquivFin n).symm k with ⟨⟨i, j⟩, hij⟩
      have hk : offDiagIndex n i j = idx := by
        simpa [hpair] using congrArg Fin.val ((offDiagEquivFin n).apply_symm_apply k)
      rw [← hk, ← maskRel_of_ne n m.1 hij]
      cases hb : maskRel n m.1 i j
      · simp only [decide_eq_false_iff_not]; change ¬ maskRel n m.1 i j = true; simp [hb]
      · simp only [decide_eq_true_eq]; change maskRel n m.1 i j = true; exact hb
    · have hle : n * (n - 1) ≤ idx := Nat.le_of_not_lt hidx
      rw [fin_testBit_eq_false (preorderToMask n _) hle, fin_testBit_eq_false m.1 hle]

/-- The preorder order relation coincides with `maskRel` on its encoded mask. -/
theorem preorderEquivMask_le_iff (n : ℕ) (p : Preorder (Fin n)) (i j : Fin n) :
    maskRel n (preorderEquivMask n p).1 i j = true ↔ p.le i j :=
  maskRel_preorderToMask_iff n p i j

end BitmaskEncoding

section SubsetMasks

private def maskToSet (n : ℕ) (u : Fin (2 ^ n)) : Set (Fin n) :=
  { y | u.val.testBit y.1 = true }

private noncomputable def maskToSetEquiv (n : ℕ) : Fin (2 ^ n) ≃ Set (Fin n) where
  toFun := maskToSet n
  invFun S :=
    let _ := Classical.decPred (· ∈ S)
    ⟨boolFunToMask n (fun y => decide (y ∈ S)), boolFunToMask_lt n _⟩
  left_inv u := by
    refine Fin.ext (Nat.eq_of_testBit_eq fun idx => ?_)
    by_cases hidx : idx < n
    · let y : Fin n := ⟨idx, hidx⟩
      change (boolFunToMask n _).testBit y.1 = u.val.testBit idx
      rw [testBit_boolFunToMask]
      cases h : u.val.testBit idx <;> simp [maskToSet, y, h]
    · have hle : n ≤ idx := Nat.le_of_not_lt hidx
      rw [fin_testBit_eq_false ⟨boolFunToMask n _, boolFunToMask_lt _ _⟩ hle,
        fin_testBit_eq_false u hle]
  right_inv S := by
    ext y; let _ := Classical.decPred (· ∈ S); simp [maskToSet, testBit_boolFunToMask]

/-- Boolean check that `u` represents an upper set for the preorder `maskRel n m`. -/
def isUpperMask (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) (u : Fin (2 ^ n)) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      !(u.val.testBit i.1 && maskRel n m i j) || u.val.testBit j.1

/-- `isUpperMask n m u = true` holds iff `u` is upward closed under `maskRel n m`. -/
theorem isUpperMask_eq_true_iff (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) (u : Fin (2 ^ n)) :
    isUpperMask n m u = true ↔
      ∀ i j : Fin n, maskRel n m i j = true →
        u.val.testBit i.1 = true → u.val.testBit j.1 = true := by
  simp only [isUpperMask, List.all_eq_true, List.mem_finRange, true_implies]
  refine ⟨fun h i j hij hi => by simpa [hi, hij] using h i j, fun h i j => ?_⟩
  cases hi : u.val.testBit i.1 <;> cases hij : maskRel n m i j
  exacts [by simp, by simp, by simp, by simpa [hi, hij] using h i j hij hi]

/-- Bitmask of the minimal open neighborhood `{ y | maskRel n m x y }` of `x`. -/
def principalMask (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) (x : Fin n) : Fin (2 ^ n) :=
  ⟨boolFunToMask n (maskRel n m x), boolFunToMask_lt n _⟩

@[simp]
theorem testBit_principalMask (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) (x y : Fin n) :
    (principalMask n m x).val.testBit y.1 = maskRel n m x y := by
  dsimp [principalMask]
  exact testBit_boolFunToMask n (maskRel n m x) y

/-- Boolean check that `u` is one of the principal open masks `principalMask n m x`. -/
def isPrincipalMask (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) (u : Fin (2 ^ n)) : Bool :=
  (List.finRange n).any fun x => decide (principalMask n m x = u)

/-- `isPrincipalMask n m u = true` holds iff `u` equals `principalMask n m x` for some `x`. -/
theorem isPrincipalMask_eq_true_iff (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) (u : Fin (2 ^ n)) :
    isPrincipalMask n m u = true ↔ ∃ x : Fin n, principalMask n m x = u := by
  simp [isPrincipalMask]

/-- Number of open sets in the topology encoded by `m`. -/
def opensCountMask (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) : ℕ :=
  (List.finRange (2 ^ n)).countP (isUpperMask n m)

theorem opensCountMask_def (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) :
    opensCountMask n m = (List.finRange (2 ^ n)).countP (isUpperMask n m) := by
  simp [opensCountMask]

/-- Number of distinct minimal open neighborhoods in the topology encoded by `m`. -/
def minBasisCountMask (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) : ℕ :=
  (List.finRange (2 ^ n)).countP (isPrincipalMask n m)

theorem minBasisCountMask_def (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) :
    minBasisCountMask n m = (List.finRange (2 ^ n)).countP (isPrincipalMask n m) := by
  simp [minBasisCountMask]

private theorem countP_finRange_eq_card_filter {N : ℕ} (p : Fin N → Bool) :
    (List.finRange N).countP p = (Finset.univ.filter fun u : Fin N => p u = true).card := by
  have hu : (Finset.univ : Finset (Fin N)) = ⟨(List.finRange N : Multiset (Fin N)),
      Multiset.coe_nodup.mpr (List.nodup_finRange N)⟩ := by ext u; simp
  rw [Finset.card_filter, hu]
  simp only [Finset.sum_mk, Multiset.map_coe, Multiset.sum_coe]
  induction List.finRange N with
  | nil => simp
  | cons a l ih => cases ha : p a <;> simp [ha, ih, Nat.add_comm]

private theorem ncard_eq_countP_of_iff {n : ℕ} (F : Set (Set (Fin n))) (p : Fin (2 ^ n) → Bool)
    (hp : ∀ u : Fin (2 ^ n), maskToSet n u ∈ F ↔ p u = true) :
    F.ncard = (List.finRange (2 ^ n)).countP p := by
  classical
  have hcard : F.ncard = Fintype.card { U : Set (Fin n) // U ∈ F } :=
    Nat.card_eq_fintype_card (α := { U : Set (Fin n) // U ∈ F }) ▸ (Nat.card_coe_set_eq F).symm
  have heq : { u : Fin (2 ^ n) // p u = true } ≃ { U : Set (Fin n) // U ∈ F } :=
    { toFun := fun u => ⟨maskToSet n u.1, (hp u.1).mpr u.2⟩
      invFun := fun U => ⟨(maskToSetEquiv n).symm U.1, (hp _).mp <| by
        change (maskToSetEquiv n) ((maskToSetEquiv n).symm U.1) ∈ F
        rw [(maskToSetEquiv n).apply_symm_apply]; exact U.2⟩
      left_inv := fun u => Subtype.ext ((maskToSetEquiv n).symm_apply_apply u.1)
      right_inv := fun U => Subtype.ext ((maskToSetEquiv n).apply_symm_apply U.1) }
  rw [hcard, ← Fintype.card_congr heq, Fintype.card_subtype, countP_finRange_eq_card_filter]

private theorem minimalOpen_topologicalSpaceEquivPreorder_symm (n : ℕ) (p : Preorder (Fin n))
    (x : Fin n) :
    minimalOpen (topologicalSpaceEquivPreorder.symm p) x =
      maskToSet n (principalMask n (preorderEquivMask n p).1 x) := by
  ext y
  rw [mem_minimalOpen_iff_specializes, ← topologicalSpaceEquivPreorder_le_iff,
    Equiv.apply_symm_apply]
  change _ ↔ (principalMask n (preorderEquivMask n p).1 x).1.testBit y.1 = true
  dsimp [principalMask]; rw [testBit_boolFunToMask, preorderEquivMask_le_iff]

/-- The number of open sets of `topologicalSpaceEquivPreorder.symm p` equals `opensCountMask`
of its preorder bitmask. -/
theorem ncard_opensOf_preorder (n : ℕ) (p : Preorder (Fin n)) :
    (opensOf (topologicalSpaceEquivPreorder.symm p)).ncard =
      opensCountMask n (preorderEquivMask n p).1 := by
  refine ncard_eq_countP_of_iff _ _ fun u => ?_
  rw [mem_opensOf_iff, isOpen_topologicalSpaceEquivPreorder_symm, isUpperMask_eq_true_iff]
  change (∀ ⦃a b : Fin n⦄, p.le a b → u.val.testBit a.1 = true → u.val.testBit b.1 = true) ↔ _
  exact ⟨fun h i j hij hi => h ((preorderEquivMask_le_iff n p i j).mp hij) hi,
    fun h i j hij hi => h i j ((preorderEquivMask_le_iff n p i j).mpr hij) hi⟩

/-- The cardinality of the minimal basis of `topologicalSpaceEquivPreorder.symm p` equals
`minBasisCountMask` of its preorder bitmask. -/
theorem ncard_minimalBasis_preorder (n : ℕ) (p : Preorder (Fin n)) :
    (minimalBasis (topologicalSpaceEquivPreorder.symm p)).ncard =
      minBasisCountMask n (preorderEquivMask n p).1 := by
  refine ncard_eq_countP_of_iff _ _ fun u => ?_
  rw [mem_minimalBasis_iff, isPrincipalMask_eq_true_iff]
  refine ⟨?_, fun ⟨x, hx⟩ => ⟨x, hx ▸ minimalOpen_topologicalSpaceEquivPreorder_symm n p x⟩⟩
  rintro ⟨x, hx⟩
  exact ⟨x, (maskToSetEquiv n).injective <| by
    simpa [maskToSetEquiv, minimalOpen_topologicalSpaceEquivPreorder_symm] using hx⟩

/-- Open-set count of the topology decoded from a transitive preorder mask `m`. -/
theorem ncard_opensOf_mask (n : ℕ) (m : Fin (2 ^ (n * (n - 1)))) (hm : isPreorderMask n m = true) :
    (opensOf (topologicalSpaceEquivPreorder.symm ((preorderEquivMask n).symm ⟨m, hm⟩))).ncard =
      opensCountMask n m := by
  rw [ncard_opensOf_preorder, Equiv.apply_symm_apply]

/-- Minimal-basis count of the topology decoded from a transitive preorder mask `m`. -/
theorem ncard_minimalBasis_mask (n : ℕ) (m : Fin (2 ^ (n * (n - 1))))
    (hm : isPreorderMask n m = true) :
    (minimalBasis (topologicalSpaceEquivPreorder.symm ((preorderEquivMask n).symm ⟨m, hm⟩))).ncard =
      minBasisCountMask n m := by
  rw [ncard_minimalBasis_preorder, Equiv.apply_symm_apply]

end SubsetMasks

section MaskSums

private theorem sum_topologicalSpace_fin_eq_mask_sum {n : ℕ}
    (g : TopologicalSpace (Fin n) → ℕ) (h : Fin (2 ^ (n * (n - 1))) → ℕ)
    (hg : ∀ p : Preorder (Fin n),
      g (topologicalSpaceEquivPreorder.symm p) = h (preorderEquivMask n p).1) :
    (∑ τ : TopologicalSpace (Fin n), g τ) =
      ∑ m : Fin (2 ^ (n * (n - 1))), if isPreorderMask n m then h m else 0 := by
  rw [Fintype.sum_equiv topologicalSpaceEquivPreorder _
    (fun p => g (topologicalSpaceEquivPreorder.symm p)) fun τ => by simp]
  simp_rw [hg]
  rw [Fintype.sum_equiv (preorderEquivMask n) _ (fun m => h m.1) fun _ => rfl,
    ← Finset.sum_subtype (Finset.univ.filter fun m => isPreorderMask n m = true)
      (by simp) h, Finset.sum_filter]

/-- On `Fin n`, the number of topologies equals the sum of `isPreorderMask` indicators. -/
theorem card_topologicalSpace_fin_eq_mask_sum (n : ℕ) :
    Fintype.card (TopologicalSpace (Fin n)) =
      ∑ m : Fin (2 ^ (n * (n - 1))), if isPreorderMask n m then 1 else 0 := by
  rw [card_topologicalSpace_eq_card_preorder, Fintype.card_congr (preorderEquivMask n),
    Fintype.card_subtype, Finset.card_filter]

/-- On `Fin n`, the number of valid bases equals the bitmask fiber sum over preorder masks. -/
theorem card_valid_bases_fin_eq_mask_sum (n : ℕ) :
    Fintype.card (ValidBasis (Fin n)) =
      ∑ m : Fin (2 ^ (n * (n - 1))),
        if isPreorderMask n m then 2 ^ (opensCountMask n m - minBasisCountMask n m) else 0 := by
  rw [card_valid_bases]
  exact sum_topologicalSpace_fin_eq_mask_sum
    (fun τ => 2 ^ ((opensOf τ).ncard - (minimalBasis τ).ncard))
    (fun m => 2 ^ (opensCountMask n m - minBasisCountMask n m))
    (fun p => by rw [ncard_opensOf_preorder, ncard_minimalBasis_preorder])

/-- On `Fin n`, the sum of fiber cardinalities over topologies with `k` open sets equals the
restricted bitmask sum. -/
theorem sum_card_fiber_filter_ncard_eq_mask_sum (n k : ℕ) :
    (∑ τ ∈ Finset.univ.filter (fun τ : TopologicalSpace (Fin n) => (opensOf τ).ncard = k),
        Fintype.card (Fiber τ)) =
      ∑ m : Fin (2 ^ (n * (n - 1))),
        if isPreorderMask n m && decide (opensCountMask n m = k) then
          2 ^ (opensCountMask n m - minBasisCountMask n m)
        else 0 := by
  have hfib :
      (∑ τ ∈ Finset.univ.filter (fun τ : TopologicalSpace (Fin n) => (opensOf τ).ncard = k),
        Fintype.card (Fiber τ)) =
      ∑ τ : TopologicalSpace (Fin n),
        if (opensOf τ).ncard = k then
          2 ^ ((opensOf τ).ncard - (minimalBasis τ).ncard) else 0 := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun τ _ => card_fiber τ
  rw [hfib, sum_topologicalSpace_fin_eq_mask_sum
    (fun τ => if (opensOf τ).ncard = k then
      2 ^ ((opensOf τ).ncard - (minimalBasis τ).ncard) else 0)
    (fun m => if opensCountMask n m = k then
      2 ^ (opensCountMask n m - minBasisCountMask n m) else 0)
    (fun p => by rw [ncard_opensOf_preorder, ncard_minimalBasis_preorder])]
  refine Finset.sum_congr rfl fun m _ => ?_; cases isPreorderMask n m <;> simp

private theorem card_filter_ncard_eq_mask_sum (n k : ℕ) :
    (Finset.univ.filter (fun τ : TopologicalSpace (Fin n) => (opensOf τ).ncard = k)).card =
      ∑ m : Fin (2 ^ (n * (n - 1))),
        if isPreorderMask n m && decide (opensCountMask n m = k) then 1 else 0 := by
  rw [Finset.card_filter, sum_topologicalSpace_fin_eq_mask_sum
    (fun τ => if (opensOf τ).ncard = k then 1 else 0)
    (fun m => if opensCountMask n m = k then 1 else 0)
    (fun p => by rw [ncard_opensOf_preorder])]
  refine Finset.sum_congr rfl fun m _ => ?_; cases isPreorderMask n m <;> simp

end MaskSums

section SmallNValues

/-- Number of topologies on `Fin 0` is `1`. -/
theorem card_topologicalSpace_fin_zero : Fintype.card (TopologicalSpace (Fin 0)) = 1 := by
  rw [card_topologicalSpace_fin_eq_mask_sum]; decide

/-- Number of topologies on `Fin 1` is `1`. -/
theorem card_topologicalSpace_fin_one : Fintype.card (TopologicalSpace (Fin 1)) = 1 := by
  rw [card_topologicalSpace_fin_eq_mask_sum]; decide

/-- Number of topologies on `Fin 2` is `4`. -/
theorem card_topologicalSpace_fin_two : Fintype.card (TopologicalSpace (Fin 2)) = 4 := by
  rw [card_topologicalSpace_fin_eq_mask_sum]; decide

/-- Number of topologies on `Fin 3` is `29`. -/
theorem card_topologicalSpace_fin_three : Fintype.card (TopologicalSpace (Fin 3)) = 29 := by
  rw [card_topologicalSpace_fin_eq_mask_sum]; decide

/-- Number of valid bases on `Fin 0` is `2`. -/
theorem card_valid_bases_zero : Fintype.card (ValidBasis (Fin 0)) = 2 := by
  rw [card_valid_bases_fin_eq_mask_sum]; decide

/-- Number of valid bases on `Fin 1` is `2`. -/
theorem card_valid_bases_one : Fintype.card (ValidBasis (Fin 1)) = 2 := by
  rw [card_valid_bases_fin_eq_mask_sum]; decide

/-- Number of valid bases on `Fin 2` is `10`. -/
theorem card_valid_bases_two : Fintype.card (ValidBasis (Fin 2)) = 10 := by
  rw [card_valid_bases_fin_eq_mask_sum]; decide

/-- Number of valid bases on `Fin 3` is `142`. -/
theorem card_valid_bases_three : Fintype.card (ValidBasis (Fin 3)) = 142 := by
  rw [card_valid_bases_fin_eq_mask_sum]; decide

/-- Exact counts of valid topological bases for `N = 0, 1, 2, 3`. -/
theorem card_valid_bases_small :
    Fintype.card (ValidBasis (Fin 0)) = 2 ∧
    Fintype.card (ValidBasis (Fin 1)) = 2 ∧
    Fintype.card (ValidBasis (Fin 2)) = 10 ∧
    Fintype.card (ValidBasis (Fin 3)) = 142 :=
  ⟨card_valid_bases_zero, card_valid_bases_one, card_valid_bases_two, card_valid_bases_three⟩

/-- Exact counts of valid topological bases excluding `∅` for `N = 0, 1, 2, 3`. -/
theorem card_validBasisWithoutEmpty_small :
    Fintype.card (ValidBasisWithoutEmpty (Fin 0)) = 1 ∧
    Fintype.card (ValidBasisWithoutEmpty (Fin 1)) = 1 ∧
    Fintype.card (ValidBasisWithoutEmpty (Fin 2)) = 5 ∧
    Fintype.card (ValidBasisWithoutEmpty (Fin 3)) = 71 := by
  have h0 := card_valid_bases_zero ▸ two_mul_card_validBasisWithoutEmpty (α := Fin 0)
  have h1 := card_valid_bases_one ▸ two_mul_card_validBasisWithoutEmpty (α := Fin 1)
  have h2 := card_valid_bases_two ▸ two_mul_card_validBasisWithoutEmpty (α := Fin 2)
  have h3 := card_valid_bases_three ▸ two_mul_card_validBasisWithoutEmpty (α := Fin 3)
  omega

private theorem card_fiber_bot_aux {α : Type*} [Fintype α] :
    Fintype.card (Fiber (⊥ : TopologicalSpace α)) =
      2 ^ (2 ^ Fintype.card α - Fintype.card α) := by
  have hop : opensOf (⊥ : TopologicalSpace α) = univ := by
    ext U; rw [mem_opensOf_iff]; exact iff_true_intro trivial
  have hmin : minimalBasis (⊥ : TopologicalSpace α) = range (fun x : α => ({x} : Set α)) := by
    have hmo : ∀ x : α, minimalOpen (⊥ : TopologicalSpace α) x = {x} := fun x =>
      Subset.antisymm (minimalOpen_subset_of_isOpen ⊥ trivial (mem_singleton x))
        (singleton_subset_iff.mpr (mem_minimalOpen_self ⊥ x))
    ext U; simp [hmo]
  rw [card_fiber, hop, hmin, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set,
    ncard_range_of_injective singleton_injective, Nat.card_eq_fintype_card]

/-- Fiber cardinality of the indiscrete topology `⊤` on any nonempty finite type `α`. -/
theorem card_fiber_top {α : Type*} [Fintype α] [Nonempty α] :
    Fintype.card (Fiber (⊤ : TopologicalSpace α)) = 2 := by
  rw [card_fiber]
  have hop : opensOf (⊤ : TopologicalSpace α) = {∅, univ} := by
    ext U; rw [mem_opensOf_iff]; exact @TopologicalSpace.isOpen_top_iff α U
  have hmin : minimalBasis (⊤ : TopologicalSpace α) = {univ} := by
    have hmo : ∀ x : α, minimalOpen (⊤ : TopologicalSpace α) x = univ := fun x =>
      Subset.antisymm (subset_univ _) <| by
        have ho : @IsOpen α ⊤ (minimalOpen (⊤ : TopologicalSpace α) x) := isOpen_minimalOpen ⊤ x
        rw [@TopologicalSpace.isOpen_top_iff α] at ho
        exact ho.elim (fun h0 => False.elim (notMem_empty x (h0 ▸ mem_minimalOpen_self ⊤ x)))
          fun hu => hu.symm.subset
    ext U; simp [hmo, eq_comm]
  rw [hop, ncard_pair empty_ne_univ, hmin, ncard_singleton]; rfl

private theorem fin_two_non_bot_top_iff_ncard (τ : TopologicalSpace (Fin 2)) :
    (τ ≠ ⊥ ∧ τ ≠ ⊤) ↔ (opensOf τ).ncard = 3 := by
  have hbot : opensOf (⊥ : TopologicalSpace (Fin 2)) = univ := by
    ext U; rw [mem_opensOf_iff]; exact iff_true_intro trivial
  have htop : opensOf (⊤ : TopologicalSpace (Fin 2)) = {∅, univ} := by
    ext U; rw [mem_opensOf_iff]; exact @TopologicalSpace.isOpen_top_iff (Fin 2) U
  have huniv : (univ : Set (Set (Fin 2))).ncard = 4 := by
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]; decide
  have hpair : ({∅, univ} : Set (Set (Fin 2))).ncard = 2 := ncard_pair empty_ne_univ
  have hsub_top : ({∅, univ} : Set (Set (Fin 2))) ⊆ opensOf τ := by
    rintro U (rfl | rfl) <;> rw [mem_opensOf_iff]
    exacts [@isOpen_empty _ τ, @isOpen_univ _ τ]
  have hle : (opensOf τ).ncard ≤ 4 :=
    (ncard_le_ncard (subset_univ _) (toFinite univ)).trans huniv.le
  have hge : 2 ≤ (opensOf τ).ncard := hpair.symm.le.trans (ncard_le_ncard hsub_top (toFinite _))
  constructor
  · rintro ⟨hnb, hnt⟩
    have hne4 : (opensOf τ).ncard ≠ 4 := fun h4 => hnb <| opensOf_injective <|
      hbot ▸ eq_of_subset_of_ncard_le (subset_univ _) (huniv.trans h4.symm).le (toFinite _)
    have hne2 : (opensOf τ).ncard ≠ 2 := fun h2 => hnt <| opensOf_injective <|
      (eq_of_subset_of_ncard_le hsub_top (h2.trans hpair.symm).le (toFinite _)).symm.trans
        htop.symm
    omega
  · exact fun h3 => ⟨fun h => by subst h; rw [hbot, huniv] at h3; omega,
      fun h => by subst h; rw [htop, hpair] at h3; omega⟩

/-- Fiber breakdown on `Fin 2`: discrete `4`, indiscrete `2`, and two Sierpiński topologies
summing to `4`. -/
theorem card_valid_bases_fin_two_fiber_breakdown :
    Fintype.card (Fiber (⊥ : TopologicalSpace (Fin 2))) = 4 ∧
    Fintype.card (Fiber (⊤ : TopologicalSpace (Fin 2))) = 2 ∧
    (Finset.univ.filter fun τ : TopologicalSpace (Fin 2) => τ ≠ ⊥ ∧ τ ≠ ⊤).card = 2 ∧
    (∑ τ ∈ Finset.univ.filter (fun τ : TopologicalSpace (Fin 2) => τ ≠ ⊥ ∧ τ ≠ ⊤),
      Fintype.card (Fiber τ)) = 4 := by
  have hf : Finset.univ.filter (fun τ : TopologicalSpace (Fin 2) => τ ≠ ⊥ ∧ τ ≠ ⊤) =
      Finset.univ.filter (fun τ : TopologicalSpace (Fin 2) => (opensOf τ).ncard = 3) := by
    ext τ; simp [fin_two_non_bot_top_iff_ncard]
  refine ⟨by simp [card_fiber_bot_aux], card_fiber_top, ?_, ?_⟩
  · rw [hf, card_filter_ncard_eq_mask_sum]; decide
  · rw [hf, sum_card_fiber_filter_ncard_eq_mask_sum]; decide

/-- Fiber breakdown on `Fin 3` by open-set count (`2 + 12 + 24 + 24 + 48 + 32`), with discrete
fiber `32`. -/
theorem card_valid_bases_fin_three_fiber_breakdown :
    (∑ τ ∈ Finset.univ.filter (fun τ : TopologicalSpace (Fin 3) => (opensOf τ).ncard = 2),
      Fintype.card (Fiber τ)) = 2 ∧
    (∑ τ ∈ Finset.univ.filter (fun τ : TopologicalSpace (Fin 3) => (opensOf τ).ncard = 3),
      Fintype.card (Fiber τ)) = 12 ∧
    (∑ τ ∈ Finset.univ.filter (fun τ : TopologicalSpace (Fin 3) => (opensOf τ).ncard = 4),
      Fintype.card (Fiber τ)) = 24 ∧
    (∑ τ ∈ Finset.univ.filter (fun τ : TopologicalSpace (Fin 3) => (opensOf τ).ncard = 5),
      Fintype.card (Fiber τ)) = 24 ∧
    (∑ τ ∈ Finset.univ.filter (fun τ : TopologicalSpace (Fin 3) => (opensOf τ).ncard = 6),
      Fintype.card (Fiber τ)) = 48 ∧
    (∑ τ ∈ Finset.univ.filter (fun τ : TopologicalSpace (Fin 3) => (opensOf τ).ncard = 8),
      Fintype.card (Fiber τ)) = 32 ∧
    Fintype.card (Fiber (⊥ : TopologicalSpace (Fin 3))) = 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp [card_fiber_bot_aux]⟩ <;>
    · rw [sum_card_fiber_filter_ncard_eq_mask_sum]; decide

/-- Any empty finite type has `2` valid topological bases. -/
theorem card_valid_bases_of_card_eq_zero {α : Type*} [Fintype α] (h : Fintype.card α = 0) :
    Fintype.card (ValidBasis α) = 2 := by
  rw [card_valid_bases_eq_of_equiv (Fintype.equivFinOfCardEq h), card_valid_bases_zero]

/-- Any `1`-element finite type has `2` valid topological bases. -/
theorem card_valid_bases_of_card_eq_one {α : Type*} [Fintype α] (h : Fintype.card α = 1) :
    Fintype.card (ValidBasis α) = 2 := by
  rw [card_valid_bases_eq_of_equiv (Fintype.equivFinOfCardEq h), card_valid_bases_one]

/-- Any `2`-element finite type has `10` valid topological bases. -/
theorem card_valid_bases_of_card_eq_two {α : Type*} [Fintype α] (h : Fintype.card α = 2) :
    Fintype.card (ValidBasis α) = 10 := by
  rw [card_valid_bases_eq_of_equiv (Fintype.equivFinOfCardEq h), card_valid_bases_two]

/-- Any `3`-element finite type has `142` valid topological bases. -/
theorem card_valid_bases_of_card_eq_three {α : Type*} [Fintype α] (h : Fintype.card α = 3) :
    Fintype.card (ValidBasis α) = 142 := by
  rw [card_valid_bases_eq_of_equiv (Fintype.equivFinOfCardEq h), card_valid_bases_three]

end SmallNValues

end Papers.arxiv_2609_14102
