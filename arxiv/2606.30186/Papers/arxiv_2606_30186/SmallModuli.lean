module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Csajbók, Zoltán Lóránt Nagy,
   "Small complete 3-term progression free sets in cyclic groups and vector spaces",
   arXiv:2606.30186, https://arxiv.org/abs/2606.30186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_30186.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Modulus Certificates and Exact Values for Cyclic Groups (`m ≤ 80`)

This module formalizes the finite computational table (`1 ≤ m ≤ 80`) of complete `3`-AP-free and
complete `(2, -1)`-avoiding subsets of cyclic groups `ZMod m`, verifies all `80` explicit
complete `3`-AP-free certificates (including `< 2 * √m`) and all `72` complete `(2, -1)`-avoiding
certificates via sound `Nat`-bitmask checkers, proves exhaustive non-existence of complete
`(2, -1)`-avoiding sets for `m ∈ {2, 5, 6, 8, 17, 18, 19, 20}`, and establishes exactness of
`minCompleteThreeAPFreeCard` for `1 ≤ m ≤ 20` and of `minCompleteTwoMinusOneCard` for
`1 ≤ m ≤ 20`, all `8` impossible moduli, and all `30` counting-bound tight moduli
`{1, 3, 4, 7, 10..16, 21, 26, 28, 50..64, 73}`, proved under standard Lean axioms. For
`21 ≤ m ≤ 80`, exact minimality of `f(m)` and of `g(m)` at the remaining `41` non-tight moduli
(`{22..25, 27, 29..49, 65..72, 74..80}`) is not formalized here, while all upper-bound
certificates required for the `< 2 * √m` cyclic-group theorem are verified for every `1 ≤ m ≤ 80`.

## Main declarations

* `Papers.arxiv_2606_30186.tableThreeAPList` and
  `Papers.arxiv_2606_30186.tableTwoMinusOneList`: explicit residue lists (`0 ≤ x < m`) for all
  `1 ≤ m ≤ 80`.
* `Papers.arxiv_2606_30186.smallModuliThreeAPSet`,
  `Papers.arxiv_2606_30186.smallModuliTwoMinusOneSet`,
  `Papers.arxiv_2606_30186.smallModuliThreeAPCard`, and
  `Papers.arxiv_2606_30186.smallModuliTwoMinusOneCard`: certified `Finset (ZMod m)` subsets and
  their cardinalities `f(m)` and `g(m)`.
* `Papers.arxiv_2606_30186.exists_completeThreeAPFree_zmod_lt_two_sqrt_of_le_80` and
  `Papers.arxiv_2606_30186.minCompleteThreeAPFreeCard_zmod_lt_two_sqrt_of_le_80`: strict
  `< 2 * √m` upper bounds for all `1 ≤ m ≤ 80`.
* `Papers.arxiv_2606_30186.minCompleteTwoMinusOneCard_zmod_eq_top_of_mem_impossible`: exhaustive
  non-existence `minCompleteTwoMinusOneCard (ZMod m) = ⊤` for
  `m ∈ {2, 5, 6, 8, 17, 18, 19, 20}`.
* `Papers.arxiv_2606_30186.minCompleteTwoMinusOneCard_zmod_eq_of_sq_lt`,
  `Papers.arxiv_2606_30186.tightTwoMinusOneModuli`,
  `Papers.arxiv_2606_30186.minCompleteTwoMinusOneCard_zmod_eq_of_mem_tight`,
  `Papers.arxiv_2606_30186.minCompleteTwoMinusOneCard_zmod_eq_of_le_20`, and
  `Papers.arxiv_2606_30186.minCompleteThreeAPFreeCard_zmod_eq_of_le_20`: exactness of the
  tabulated minimum cardinalities on the tight moduli and for `1 ≤ m ≤ 20`.

## Source correspondence

`june_29.tex` (`arXiv:2606.30186`):
* Section `\label{sec:small-moduli}` (`june_29.tex:174-404`): small-modulus table of `f(m)` and
  `g(m)` for `1 ≤ m ≤ 80`, non-existence for `m ∈ {2, 5, 6, 8, 17, 18, 19, 20}`, and `< 2 * √m`
  bound for `m < 81`.
* Appendix `\label{app:small-table}` (`june_29.tex:1253-1358`): explicit attaining sets `A_m`
  (`1 ≤ m ≤ 80`) and `B_m` (`1 ≤ m ≤ 80`, `m ∉ {2, 5, 6, 8, 17, 18, 19, 20}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_30186

/-! ### Translation invariance in additive commutative groups -/

private theorem twoSubSet_image_add_right {G : Type*} [AddCommGroup G] (c : G) (A : Set G) :
    twoSubSet ((fun x ↦ x + c) '' A) = (fun x ↦ x + c) '' twoSubSet A := by
  ext y
  simp only [mem_twoSubSet_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab', rfl⟩
    refine ⟨2 • a - b, ⟨a, ha, b, hb, fun h ↦ hab' (congrArg (· + c) h), rfl⟩, ?_⟩
    rw [two_nsmul, two_nsmul]; abel
  · rintro ⟨x, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    refine ⟨a + c, ⟨a, ha, rfl⟩, b + c, ⟨b, hb, rfl⟩, fun h ↦ hab (add_right_cancel h), ?_⟩
    rw [two_nsmul, two_nsmul]; abel

/-- `DistinctThreeAPFree` is invariant under translation `x ↦ x + c`. -/
theorem DistinctThreeAPFree.image_add_right {G : Type*} [AddCommGroup G] (c : G) {A : Set G} :
    DistinctThreeAPFree ((fun x ↦ x + c) '' A) ↔ DistinctThreeAPFree A := by
  rw [distinctThreeAPFree_iff, distinctThreeAPFree_iff]
  constructor
  · intro h a ha b hb d hd habd
    have heq : (a + c) + (d + c) = (b + c) + (b + c) := by
      calc
        (a + c) + (d + c) = (a + d) + (c + c) := by abel
        _ = (b + b) + (c + c) := by rw [habd]
        _ = (b + c) + (b + c) := by abel
    rcases h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨d, hd, rfl⟩ heq with h1 | h2 | h3
    · exact Or.inl (add_right_cancel h1)
    · exact Or.inr (Or.inl (add_right_cancel h2))
    · exact Or.inr (Or.inr (add_right_cancel h3))
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ habd
    have heq : a + d = b + b := by
      have h1 : (a + d) + (c + c) = (b + b) + (c + c) := by
        calc
          (a + d) + (c + c) = (a + c) + (d + c) := by abel
          _ = (b + c) + (b + c) := habd
          _ = (b + b) + (c + c) := by abel
      exact add_right_cancel h1
    rcases h ha hb hd heq with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- `CompleteThreeAPFree` is invariant under translation `x ↦ x + c`. -/
theorem CompleteThreeAPFree.image_add_right {G : Type*} [AddCommGroup G] (c : G) {A : Set G} :
    CompleteThreeAPFree ((fun x ↦ x + c) '' A) ↔ CompleteThreeAPFree A := by
  rw [completeThreeAPFree_iff, completeThreeAPFree_iff, DistinctThreeAPFree.image_add_right]
  refine and_congr_right fun _ ↦ ⟨fun h x hx hins ↦ ?_, fun h y hy hins ↦ ?_⟩
  · refine h (x + c) (fun ⟨y, hy, hyx⟩ ↦ hx (add_right_cancel hyx ▸ hy)) ?_
    have himg : insert (x + c) ((fun z ↦ z + c) '' A) = (fun z ↦ z + c) '' insert x A := by
      rw [Set.image_insert_eq]
    rwa [himg, DistinctThreeAPFree.image_add_right]
  · refine h (y - c) (fun hmem ↦ hy ⟨y - c, hmem, sub_add_cancel y c⟩) ?_
    have himg : (fun z ↦ z + c) '' insert (y - c) A = insert y ((fun z ↦ z + c) '' A) := by
      rw [Set.image_insert_eq, sub_add_cancel]
    exact (DistinctThreeAPFree.image_add_right c).mp (himg ▸ hins)

/-- `CompleteTwoMinusOneAvoiding` is invariant under translation `x ↦ x + c`. -/
theorem CompleteTwoMinusOneAvoiding.image_add_right {G : Type*} [AddCommGroup G] (c : G)
    {A : Set G} :
    CompleteTwoMinusOneAvoiding ((fun x ↦ x + c) '' A) ↔ CompleteTwoMinusOneAvoiding A := by
  rw [completeTwoMinusOneAvoiding_iff, completeTwoMinusOneAvoiding_iff,
    twoSubSet_image_add_right, Set.disjoint_image_iff (add_left_injective c), ← Set.image_union]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    simp only [Set.mem_univ, iff_true]
    rcases h.symm ▸ Set.mem_univ (x + c) with ⟨z, hz, hzx⟩
    exact add_right_cancel hzx ▸ hz
  · rw [h]
    exact Set.image_univ_of_surjective (Equiv.addRight c).surjective

private theorem exists_zero_mem_of_completeTwoMinusOneAvoiding {G : Type*} [AddCommGroup G]
    {B : Finset G} (hB : CompleteTwoMinusOneAvoiding (B : Set G)) :
    ∃ B' : Finset G,
      (0 : G) ∈ B' ∧ B'.card = B.card ∧ CompleteTwoMinusOneAvoiding (B' : Set G) := by
  classical
  have hne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : G) ∈ (B : Set G) ∪ twoSubSet (B : Set G) :=
      hB.union_eq_univ.symm ▸ Set.mem_univ 0
    simp [hemp, mem_twoSubSet_iff] at h0
  obtain ⟨a, ha⟩ := hne
  let B' : Finset G := B.image (fun x ↦ x + (-a))
  refine ⟨B', Finset.mem_image.mpr ⟨a, ha, add_neg_cancel a⟩,
    Finset.card_image_of_injective B (add_left_injective (-a)), ?_⟩
  have hcoe : (B' : Set G) = (fun x ↦ x + (-a)) '' (B : Set G) := by ext x; simp [B']
  rwa [hcoe, CompleteTwoMinusOneAvoiding.image_add_right]

private theorem exists_zero_mem_of_completeThreeAPFree {G : Type*} [AddCommGroup G]
    {A : Finset G} (hA : CompleteThreeAPFree (A : Set G)) :
    ∃ A' : Finset G, (0 : G) ∈ A' ∧ A'.card = A.card ∧ CompleteThreeAPFree (A' : Set G) := by
  classical
  have hne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnot := hA.not_distinctThreeAPFree_insert (x := (0 : G)) (by simp [hemp])
    simp [hemp] at hnot
  obtain ⟨a, ha⟩ := hne
  let A' : Finset G := A.image (fun x ↦ x + (-a))
  refine ⟨A', Finset.mem_image.mpr ⟨a, ha, add_neg_cancel a⟩,
    Finset.card_image_of_injective A (add_left_injective (-a)), ?_⟩
  have hcoe : (A' : Set G) = (fun x ↦ x + (-a)) '' (A : Set G) := by ext x; simp [A']
  rwa [hcoe, CompleteThreeAPFree.image_add_right]

/-! ### `Nat` bitmask primitives and `ZMod m` arithmetic bridges -/

private theorem testBit_one_shiftLeft (a k : ℕ) :
    (1 <<< a).testBit k = decide (a = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem testBit_two_pow_sub_one_iff (m k : ℕ) :
    ((1 <<< m) - 1).testBit k = decide (k < m) := by
  rw [Nat.shiftLeft_eq, one_mul]; exact Nat.testBit_two_pow_sub_one m k

private def maskOfList : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| maskOfList xs

private theorem testBit_maskOfList (xs : List ℕ) (k : ℕ) :
    (maskOfList xs).testBit k = true ↔ k ∈ xs := by
  induction xs with
  | nil => simp [maskOfList]
  | cons x xs ih =>
    simp only [maskOfList, Nat.testBit_lor, testBit_one_shiftLeft, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons, ih]
    exact ⟨fun h ↦ h.imp Eq.symm id, fun h ↦ h.imp Eq.symm id⟩

private def maskPairRow (f : ℕ → ℕ → ℕ) (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs =>
    let rest := maskPairRow f a bs
    if a == b then rest else (1 <<< f a b) ||| rest

private theorem testBit_maskPairRow (f : ℕ → ℕ → ℕ) (a : ℕ) (bs : List ℕ) (k : ℕ) :
    (maskPairRow f a bs).testBit k = true ↔ ∃ b ∈ bs, a ≠ b ∧ f a b = k := by
  induction bs with
  | nil => simp [maskPairRow]
  | cons b bs ih =>
    simp only [maskPairRow, List.mem_cons]
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte, ih]
      exact ⟨fun ⟨c, hc, hne, heq⟩ ↦ ⟨c, Or.inr hc, hne, heq⟩,
        fun ⟨c, hc, hne, heq⟩ ↦ ⟨c, hc.resolve_left (fun h ↦ hne h.symm), hne, heq⟩⟩
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.testBit_lor, testBit_one_shiftLeft,
        Bool.or_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro (heq | ⟨c, hc, hne, heq⟩)
        · exact ⟨b, Or.inl rfl, hab, heq⟩
        · exact ⟨c, Or.inr hc, hne, heq⟩
      · rintro ⟨c, rfl | hc, hne, heq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨c, hc, hne, heq⟩

private def maskPairsAux (f : ℕ → ℕ → ℕ) (all : List ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => maskPairRow f a all ||| maskPairsAux f all as

private theorem testBit_maskPairsAux (f : ℕ → ℕ → ℕ) (all xs : List ℕ) (k : ℕ) :
    (maskPairsAux f all xs).testBit k = true ↔ ∃ a ∈ xs, ∃ b ∈ all, a ≠ b ∧ f a b = k := by
  induction xs with
  | nil => simp [maskPairsAux]
  | cons a xs ih =>
    simp only [maskPairsAux, Nat.testBit_lor, Bool.or_eq_true, testBit_maskPairRow, ih,
      List.mem_cons]
    constructor
    · rintro (⟨b, hb, hab, heq⟩ | ⟨c, hc, b, hb, hcb, heq⟩)
      · exact ⟨a, Or.inl rfl, b, hb, hab, heq⟩
      · exact ⟨c, Or.inr hc, b, hb, hcb, heq⟩
    · rintro ⟨c, rfl | hc, b, hb, hcb, heq⟩
      · exact Or.inl ⟨b, hb, hcb, heq⟩
      · exact Or.inr ⟨c, hc, b, hb, hcb, heq⟩

private def allRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allRange k p

private theorem allRange_eq_true (m : ℕ) (p : ℕ → Bool) :
    allRange m p = true ↔ ∀ x < m, p x = true := by
  induction m with
  | zero => simp [allRange]
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    refine ⟨fun ⟨hk, hlt⟩ x hx ↦ ?_,
      fun h ↦ ⟨h k (Nat.lt_succ_self k), fun x hx ↦ h x (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl
    · exact hlt x h
    · exact hk

private def toZModFinset (m : ℕ) (xs : List ℕ) : Finset (ZMod m) :=
  (xs.map (Nat.cast : ℕ → ZMod m)).toFinset

private theorem natCast_inj_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

private theorem mem_toZModFinset_iff {m : ℕ} {xs : List ℕ} (hxs : ∀ y ∈ xs, y < m)
    {a : ℕ} (ha : a < m) : (a : ZMod m) ∈ toZModFinset m xs ↔ a ∈ xs := by
  simp only [toZModFinset, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ natCast_inj_of_lt (hxs b hb) ha hba ▸ hb, fun h ↦ ⟨a, h, rfl⟩⟩

private theorem card_toZModFinset {m : ℕ} {xs : List ℕ} (hnodup : xs.Nodup)
    (hxs : ∀ y ∈ xs, y < m) : (toZModFinset m xs).card = xs.length := by
  have hmap : (xs.map (Nat.cast : ℕ → ZMod m)).Nodup :=
    hnodup.map_on fun a ha b hb h ↦ natCast_inj_of_lt (hxs a ha) (hxs b hb) h
  rw [toZModFinset, List.toFinset_card_of_nodup hmap, List.length_map]

private theorem zmod_two_nsmul_sub_eq_iff {m a b x : ℕ} (hb : b < m) (hx : x < m) :
    (x : ZMod m) = 2 • (a : ZMod m) - (b : ZMod m) ↔ (2 * a + m - b) % m = x := by
  have hsub : ((2 * a + m - b : ℕ) : ZMod m) = 2 • (a : ZMod m) - (b : ZMod m) := by
    have hle : b ≤ 2 * a + m := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self,
      add_zero, two_nsmul, two_mul]
  rw [← hsub, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx]
  exact eq_comm

private theorem zmod_two_nsmul_eq_add_iff {m a b x : ℕ} :
    2 • (x : ZMod m) = (a : ZMod m) + (b : ZMod m) ↔ (a + b) % m = (2 * x) % m := by
  have hlhs : ((2 * x : ℕ) : ZMod m) = 2 • (x : ZMod m) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, two_nsmul, two_mul]
  have hrhs : ((a + b : ℕ) : ZMod m) = (a : ZMod m) + (b : ZMod m) := by rw [Nat.cast_add]
  rw [← hlhs, ← hrhs, ZMod.natCast_eq_natCast_iff']
  exact eq_comm

private theorem zmod_add_eq_two_nsmul_iff {m a b c : ℕ} (ha : a < m) (hc : c < m) :
    (a : ZMod m) + (c : ZMod m) = (b : ZMod m) + (b : ZMod m) ↔ (2 * b + m - a) % m = c := by
  rw [← two_nsmul]
  have heq : (a : ZMod m) + (c : ZMod m) = 2 • (b : ZMod m) ↔
      (c : ZMod m) = 2 • (b : ZMod m) - (a : ZMod m) :=
    ⟨eq_sub_of_add_eq', add_eq_of_eq_sub'⟩
  rw [heq, zmod_two_nsmul_sub_eq_iff ha hc]

/-! ### Explicit small-modulus tables (`1 ≤ m ≤ 80`) -/

/-- Explicit list of residues `0 ≤ x < m` forming a complete `3`-AP-free subset of `ZMod m` for
every `1 ≤ m ≤ 80` (empty outside `[1, 80]`). -/
def tableThreeAPList (m : ℕ) : List ℕ :=
  if m = 0 then []
  else ([
    [0], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1, 3, 4], [0, 1, 3], [0, 1, 3, 4], [0, 1, 3, 4],
    [0, 1, 3, 4], [0, 1, 3, 4], [0, 1, 3, 4], [0, 1, 3, 4], [0, 1, 3, 4], [0, 1, 3, 4],
    [0, 1, 3, 14], [0, 1, 3, 4], [0, 1, 4, 5], [0, 1, 3, 4, 9], [0, 1, 5, 16], [0, 1, 3, 8, 9],
    [0, 1, 3, 4, 9, 10], [0, 1, 3, 4, 9, 10], [0, 1, 3, 4, 10, 11], [0, 1, 3, 4, 9, 20],
    [0, 1, 3, 7, 8, 10], [0, 1, 3, 4, 11, 20], [0, 1, 3, 7, 8, 10], [0, 1, 3, 4, 9, 24],
    [0, 1, 5, 7, 24, 26], [0, 1, 3, 7, 20, 22], [0, 1, 3, 8, 10, 11], [0, 1, 3, 7, 8, 10],
    [0, 1, 3, 4, 9, 10, 21], [0, 1, 3, 7, 8, 10], [0, 1, 3, 4, 11, 13, 28],
    [0, 1, 3, 4, 9, 10, 26], [0, 1, 3, 7, 27, 28, 32], [0, 1, 6, 9, 14, 15],
    [0, 1, 3, 4, 9, 10, 12, 13], [0, 1, 3, 4, 12, 13, 32], [0, 1, 3, 7, 32, 33, 36],
    [0, 1, 3, 7, 15, 16, 35], [0, 1, 3, 7, 15, 32, 36], [0, 1, 3, 4, 11, 12, 14, 15],
    [0, 1, 3, 4, 11, 12, 14, 15], [0, 1, 3, 4, 12, 13, 15, 16], [0, 1, 3, 4, 12, 13, 15, 16],
    [0, 1, 3, 4, 12, 13, 15, 16], [0, 1, 3, 4, 13, 14, 16, 17], [0, 1, 3, 4, 13, 14, 16, 17],
    [0, 1, 3, 4, 13, 14, 16, 17], [0, 1, 4, 5, 13, 14, 17, 18], [0, 1, 4, 5, 13, 14, 17, 18],
    [0, 1, 4, 5, 13, 14, 17, 18], [0, 1, 4, 5, 14, 15, 18, 19], [0, 1, 4, 5, 14, 15, 18, 19],
    [0, 1, 4, 5, 14, 15, 18, 19], [0, 1, 4, 5, 15, 16, 19, 20], [0, 1, 4, 5, 15, 16, 19, 20],
    [0, 1, 4, 5, 15, 16, 19, 20], [0, 1, 4, 5, 16, 17, 20, 21], [0, 1, 4, 5, 16, 17, 20, 21],
    [0, 1, 4, 5, 16, 17, 20, 21], [0, 1, 3, 25, 28, 38, 41, 63], [0, 1, 8, 21, 28, 29, 46, 49],
    [0, 1, 13, 14, 17, 18, 30, 31], [0, 5, 14, 19, 31, 36, 51, 56],
    [0, 1, 3, 4, 10, 26, 28, 44, 54], [0, 1, 6, 19, 25, 46, 52, 65],
    [0, 1, 7, 15, 21, 25, 33, 34, 44, 62], [0, 2, 23, 25, 41, 43, 54, 56],
    [0, 1, 3, 7, 15, 31, 36, 54, 63], [0, 1, 3, 4, 9, 10, 22, 30, 45, 55],
    [0, 1, 17, 18, 27, 28, 30, 31, 63, 64], [0, 1, 36, 37, 44, 45, 62, 63, 66, 67],
    [0, 1, 3, 4, 14, 17, 19, 22, 23, 53], [0, 4, 10, 15, 22, 47, 54, 59, 65, 69],
    [0, 1, 5, 13, 16, 35, 56, 59, 60, 75],
    [0, 1, 4, 5, 23, 24, 31, 32, 69, 70]] : List (List ℕ)).getD (m - 1) []

/-- Explicit option list of residues `0 ≤ x < m` forming a complete `(2, -1)`-avoiding subset of
`ZMod m` for `1 ≤ m ≤ 80`, returning `none` for `m ∈ {2, 5, 6, 8, 17, 18, 19, 20}` (and outside
`[1, 80]`). -/
def tableTwoMinusOneList (m : ℕ) : Option (List ℕ) :=
  if m = 0 then none
  else ([
    some [0], none, some [0, 1], some [0, 1], none, none, some [0, 1, 3], none,
    some [0, 1, 3, 4], some [0, 1, 3, 4], some [0, 1, 3, 4], some [0, 1, 3, 4],
    some [0, 1, 3, 4], some [0, 1, 3, 12], some [0, 1, 4, 5], some [0, 1, 4, 5], none, none,
    none, none, some [0, 1, 4, 14, 16], some [0, 1, 3, 4, 9, 10], some [0, 1, 3, 4, 10, 11],
    some [0, 1, 3, 4, 10, 11], some [0, 1, 3, 7, 8, 10], some [0, 1, 3, 7, 8, 10],
    some [0, 1, 3, 4, 9, 11, 12], some [0, 1, 3, 7, 8, 10], some [0, 1, 3, 4, 9, 10, 23],
    some [0, 1, 3, 7, 8, 12, 26], some [0, 1, 3, 4, 9, 10, 26],
    some [0, 1, 3, 4, 9, 10, 12, 13], some [0, 1, 3, 4, 9, 10, 12, 13],
    some [0, 1, 3, 7, 8, 12, 30], some [0, 1, 3, 4, 9, 10, 12, 13],
    some [0, 1, 3, 4, 9, 10, 12, 13], some [0, 1, 3, 4, 9, 10, 12, 13],
    some [0, 1, 3, 4, 9, 10, 12, 13], some [0, 1, 3, 4, 9, 10, 12, 13],
    some [0, 1, 3, 4, 9, 10, 12, 13], some [0, 1, 3, 4, 10, 11, 13, 14],
    some [0, 1, 3, 4, 10, 11, 13, 14], some [0, 1, 3, 4, 10, 11, 13, 14],
    some [0, 1, 4, 5, 15, 16, 19, 20], some [0, 1, 4, 5, 15, 16, 19, 20],
    some [0, 1, 4, 5, 15, 16, 19, 20], some [0, 1, 4, 5, 15, 16, 19, 20],
    some [0, 1, 4, 5, 15, 16, 19, 20], some [0, 1, 4, 5, 15, 16, 19, 20],
    some [0, 1, 4, 5, 15, 16, 19, 20], some [0, 1, 4, 5, 15, 16, 19, 20],
    some [0, 1, 4, 5, 15, 16, 19, 20], some [0, 1, 4, 5, 15, 16, 19, 20],
    some [0, 1, 4, 5, 15, 16, 19, 20], some [0, 1, 4, 5, 15, 16, 19, 20],
    some [0, 1, 4, 5, 15, 16, 19, 20], some [0, 1, 4, 5, 15, 16, 19, 20],
    some [0, 1, 4, 5, 15, 16, 19, 20], some [0, 1, 4, 5, 15, 16, 19, 20],
    some [0, 1, 4, 5, 15, 16, 19, 20], some [0, 1, 4, 5, 15, 16, 19, 20],
    some [0, 1, 4, 5, 16, 17, 20, 21], some [0, 1, 4, 5, 16, 17, 20, 21],
    some [0, 1, 4, 5, 16, 17, 20, 21], some [0, 1, 6, 10, 24, 26, 40, 44, 49, 50],
    some [0, 1, 5, 12, 27, 30, 32, 40, 51, 57], some [0, 1, 3, 4, 9, 12, 19, 22, 39, 42],
    some [0, 1, 4, 9, 11, 20, 33, 42, 60, 63], some [0, 1, 17, 22, 30, 37, 40, 56, 61, 67],
    some [0, 1, 3, 4, 13, 14, 46, 47, 53, 54], some [0, 1, 11, 12, 20, 26, 31, 33, 37, 44],
    some [0, 1, 3, 7, 8, 10, 23, 30, 47, 54], some [0, 1, 3, 7, 15, 31, 36, 54, 63],
    some [0, 2, 5, 13, 32, 43, 45, 48, 56, 60, 63],
    some [0, 1, 3, 4, 14, 15, 18, 23, 37, 55, 64], some [0, 1, 3, 4, 12, 15, 22, 25, 45, 48],
    some [0, 1, 3, 7, 8, 10, 18, 27, 34, 55, 62],
    some [0, 1, 4, 5, 16, 17, 57, 59, 60, 66, 67],
    some [0, 1, 3, 4, 9, 10, 22, 23, 25, 26, 31, 32],
    some [0, 1, 3, 20, 22, 45, 48, 53, 57, 65, 78]] : List (Option (List ℕ))).getD (m - 1) none

/-- The tabulated complete `3`-AP-free subset of `ZMod m` for `1 ≤ m ≤ 80`. -/
def smallModuliThreeAPSet (m : ℕ) : Finset (ZMod m) :=
  ((tableThreeAPList m).map (Nat.cast : ℕ → ZMod m)).toFinset

/-- Unfolding lemma for `smallModuliThreeAPSet`. -/
theorem smallModuliThreeAPSet_def (m : ℕ) :
    smallModuliThreeAPSet m = ((tableThreeAPList m).map (Nat.cast : ℕ → ZMod m)).toFinset := by
  rfl

/-- The tabulated complete `(2, -1)`-avoiding subset of `ZMod m` (when it exists) for
`1 ≤ m ≤ 80`. -/
def smallModuliTwoMinusOneSet (m : ℕ) : Option (Finset (ZMod m)) :=
  (tableTwoMinusOneList m).map fun xs ↦ (xs.map (Nat.cast : ℕ → ZMod m)).toFinset

/-- Unfolding lemma for `smallModuliTwoMinusOneSet`. -/
theorem smallModuliTwoMinusOneSet_def (m : ℕ) :
    smallModuliTwoMinusOneSet m =
      (tableTwoMinusOneList m).map fun xs ↦ (xs.map (Nat.cast : ℕ → ZMod m)).toFinset := by
  rfl

/-- Tabulated size `f(m)` of the complete `3`-AP-free certificate in `ZMod m` for `1 ≤ m ≤ 80`. -/
def smallModuliThreeAPCard (m : ℕ) : ℕ :=
  (tableThreeAPList m).length

/-- Unfolding lemma for `smallModuliThreeAPCard`. -/
theorem smallModuliThreeAPCard_def (m : ℕ) :
    smallModuliThreeAPCard m = (tableThreeAPList m).length := by
  rfl

/-- Tabulated size `g(m)` in `ℕ∞` of the complete `(2, -1)`-avoiding certificate in `ZMod m` for
`1 ≤ m ≤ 80`. -/
def smallModuliTwoMinusOneCard (m : ℕ) : ℕ∞ :=
  match tableTwoMinusOneList m with
  | none => ⊤
  | some xs => xs.length

/-- Unfolding lemma for `smallModuliTwoMinusOneCard`. -/
theorem smallModuliTwoMinusOneCard_def (m : ℕ) :
    smallModuliTwoMinusOneCard m =
      match tableTwoMinusOneList m with
      | none => ⊤
      | some xs => xs.length := by
  rfl

/-! ### Decidable `Nat` bitmask checkers and soundness -/

/-- Decidable `Nat`-bitmask verifier for `CompleteThreeAPFree` and exact cardinality on a residue
list `xs : List ℕ` modulo `m`. -/
def isCompleteThreeAPFreeNatList (m : ℕ) (xs : List ℕ) : Bool :=
  let maskA := maskOfList xs
  let mask2 := maskPairsAux (fun a b ↦ (2 * a + m - b) % m) xs xs
  let maskS := maskPairsAux (fun a b ↦ (a + b) % m) xs xs
  0 < m && xs.Nodup && xs.all (· < m) &&
    (xs.all fun a ↦ xs.all fun b ↦
      a == b ||
        let c := (2 * b + m - a) % m
        c == a || c == b || !maskA.testBit c) &&
    allRange m fun x ↦ maskA.testBit x || mask2.testBit x || maskS.testBit ((2 * x) % m)

/-- Decidable `Nat`-bitmask verifier for `CompleteTwoMinusOneAvoiding` and exact cardinality on a
residue list `xs : List ℕ` modulo `m`. -/
def isCompleteTwoMinusOneNatList (m : ℕ) (xs : List ℕ) : Bool :=
  let maskA := maskOfList xs
  let mask2 := maskPairsAux (fun a b ↦ (2 * a + m - b) % m) xs xs
  0 < m && xs.Nodup && xs.all (· < m) &&
    (maskA &&& mask2) == 0 && (maskA ||| mask2) == (1 <<< m) - 1

/-- Soundness of `isCompleteThreeAPFreeNatList`: passing the checker yields `CompleteThreeAPFree`
for `((xs.map Nat.cast).toFinset : Set (ZMod m))` and exact cardinality `xs.length`. -/
theorem isCompleteThreeAPFreeNatList_sound {m : ℕ} {xs : List ℕ}
    (hok : isCompleteThreeAPFreeNatList m xs = true) :
    0 < m ∧
      CompleteThreeAPFree (((xs.map (Nat.cast : ℕ → ZMod m)).toFinset : Finset (ZMod m)) :
        Set (ZMod m)) ∧
      ((xs.map (Nat.cast : ℕ → ZMod m)).toFinset : Finset (ZMod m)).card = xs.length := by
  dsimp only [isCompleteThreeAPFreeNatList] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨⟨hm, hnodup⟩, hlt⟩, hap⟩, hcov⟩
  have hmem_iff : ∀ a < m,
      (a : ZMod m) ∈ toZModFinset m xs ↔ a ∈ xs := fun a ha ↦ mem_toZModFinset_iff hlt ha
  change 0 < m ∧ CompleteThreeAPFree (toZModFinset m xs : Set (ZMod m)) ∧
    (toZModFinset m xs).card = xs.length
  refine ⟨hm, ?_, card_toZModFinset hnodup hlt⟩
  rw [completeThreeAPFree_iff_coverage, distinctThreeAPFree_iff]
  refine ⟨?_, ?_⟩
  · intro za hza zb hzb zc hzc habc
    simp only [Finset.mem_coe, toZModFinset, List.mem_toFinset, List.mem_map] at hza hzb hzc
    rcases hza with ⟨a, ha, rfl⟩
    rcases hzb with ⟨b, hb, rfl⟩
    rcases hzc with ⟨c, hc, rfl⟩
    by_contra hne
    push Not at hne
    rcases hne with ⟨hab, hbc, hac⟩
    have hmod := (zmod_add_eq_two_nsmul_iff (hlt a ha) (hlt c hc)).mp habc
    rcases hap a ha b hb with h | ((h | h) | hnot)
    · exact hab (congrArg Nat.cast h)
    · exact hac (congrArg Nat.cast (h.symm.trans hmod))
    · exact hbc (congrArg Nat.cast (h.symm.trans hmod))
    · have htrue : (maskOfList xs).testBit ((2 * b + m - a) % m) = true :=
        (testBit_maskOfList xs _).mpr (hmod ▸ hc)
      rw [hnot] at htrue
      contradiction
  · intro z hz
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    let x : ℕ := z.val
    have hx_lt : x < m := ZMod.val_lt z
    have hx_cast : (x : ZMod m) = z := ZMod.natCast_zmod_val z
    have hx_not_mem : x ∉ xs := by
      intro hmem; apply hz
      rw [Finset.mem_coe, ← hx_cast, hmem_iff x hx_lt]; exact hmem
    have hcov_x := (allRange_eq_true m _).mp hcov x hx_lt
    simp only [Bool.or_eq_true] at hcov_x
    rcases hcov_x with (h1 | h2) | h3
    · exact False.elim (hx_not_mem ((testBit_maskOfList xs x).mp h1))
    · left
      rcases (testBit_maskPairsAux _ xs xs x).mp h2 with ⟨a, ha, b, hb, hab, heq⟩
      refine ⟨(a : ZMod m), Finset.mem_coe.mpr ((hmem_iff a (hlt a ha)).mpr ha),
        (b : ZMod m), Finset.mem_coe.mpr ((hmem_iff b (hlt b hb)).mpr hb),
        fun h ↦ hab (natCast_inj_of_lt (hlt a ha) (hlt b hb) h), ?_⟩
      rw [← hx_cast]
      exact (zmod_two_nsmul_sub_eq_iff (hlt b hb) hx_lt).mpr heq
    · right
      rcases (testBit_maskPairsAux _ xs xs ((2 * x) % m)).mp h3 with ⟨a, ha, b, hb, hab, heq⟩
      refine ⟨(a : ZMod m), Finset.mem_coe.mpr ((hmem_iff a (hlt a ha)).mpr ha),
        (b : ZMod m), Finset.mem_coe.mpr ((hmem_iff b (hlt b hb)).mpr hb),
        fun h ↦ hab (natCast_inj_of_lt (hlt a ha) (hlt b hb) h), ?_⟩
      rw [← hx_cast]
      exact zmod_two_nsmul_eq_add_iff.mpr heq

/-- Soundness of `isCompleteTwoMinusOneNatList`: passing the checker yields
`CompleteTwoMinusOneAvoiding` for `((xs.map Nat.cast).toFinset : Set (ZMod m))` and exact
cardinality `xs.length`. -/
theorem isCompleteTwoMinusOneNatList_sound {m : ℕ} {xs : List ℕ}
    (hok : isCompleteTwoMinusOneNatList m xs = true) :
    0 < m ∧
      CompleteTwoMinusOneAvoiding
        (((xs.map (Nat.cast : ℕ → ZMod m)).toFinset : Finset (ZMod m)) : Set (ZMod m)) ∧
      ((xs.map (Nat.cast : ℕ → ZMod m)).toFinset : Finset (ZMod m)).card = xs.length := by
  dsimp only [isCompleteTwoMinusOneNatList] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨hm, hnodup⟩, hlt⟩, hdisj⟩, huniv⟩
  have hmem_iff : ∀ a < m,
      (a : ZMod m) ∈ toZModFinset m xs ↔ a ∈ xs := fun a ha ↦ mem_toZModFinset_iff hlt ha
  change 0 < m ∧ CompleteTwoMinusOneAvoiding (toZModFinset m xs : Set (ZMod m)) ∧
    (toZModFinset m xs).card = xs.length
  refine ⟨hm, ?_, card_toZModFinset hnodup hlt⟩
  rw [completeTwoMinusOneAvoiding_def, isTwoMinusOneAvoiding_iff_forall]
  refine ⟨?_, ?_⟩
  · intro za hza zb hzb hab hmem
    simp only [Finset.mem_coe, toZModFinset, List.mem_toFinset, List.mem_map] at hza hzb hmem
    rcases hza with ⟨a, ha, rfl⟩
    rcases hzb with ⟨b, hb, rfl⟩
    rcases hmem with ⟨c, hc, hcab⟩
    have hmod : (2 * a + m - b) % m = c :=
      (zmod_two_nsmul_sub_eq_iff (hlt b hb) (hlt c hc)).mp hcab
    have hand :
        ((maskOfList xs &&&
          maskPairsAux (fun a b ↦ (2 * a + m - b) % m) xs xs).testBit c) = true := by
      rw [Nat.testBit_land, (testBit_maskOfList xs c).mpr hc,
        (testBit_maskPairsAux _ xs xs c).mpr
          ⟨a, ha, b, hb, fun h ↦ hab (congrArg Nat.cast h), hmod⟩]
      rfl
    rw [hdisj, Nat.zero_testBit] at hand
    contradiction
  · ext z
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    let x : ℕ := z.val
    have hx_lt : x < m := ZMod.val_lt z
    have hx_cast : (x : ZMod m) = z := ZMod.natCast_zmod_val z
    have hor :
        (maskOfList xs ||| maskPairsAux (fun a b ↦ (2 * a + m - b) % m) xs xs).testBit x =
          true := by
      rw [huniv, testBit_two_pow_sub_one_iff]
      exact decide_eq_true hx_lt
    rw [Nat.testBit_lor, Bool.or_eq_true] at hor
    rcases hor with h1 | h2
    · left
      rw [Finset.mem_coe, ← hx_cast, hmem_iff x hx_lt]
      exact (testBit_maskOfList xs x).mp h1
    · right
      rcases (testBit_maskPairsAux _ xs xs x).mp h2 with ⟨a, ha, b, hb, hab, heq⟩
      refine mem_twoSubSet_iff.mpr ⟨(a : ZMod m),
        Finset.mem_coe.mpr ((hmem_iff a (hlt a ha)).mpr ha),
        (b : ZMod m), Finset.mem_coe.mpr ((hmem_iff b (hlt b hb)).mpr hb),
        fun h ↦ hab (natCast_inj_of_lt (hlt a ha) (hlt b hb) h), ?_⟩
      rw [← hx_cast]
      exact (zmod_two_nsmul_sub_eq_iff (hlt b hb) hx_lt).mpr heq

private def impossibleModuliList : List ℕ :=
  [2, 5, 6, 8, 17, 18, 19, 20]

/-- The set `{2, 5, 6, 8, 17, 18, 19, 20}` of moduli `m ≤ 80` admitting no complete
`(2, -1)`-avoiding subset. -/
def impossibleTwoMinusOneModuli : Finset ℕ :=
  {2, 5, 6, 8, 17, 18, 19, 20}

/-- Unfolding lemma for `impossibleTwoMinusOneModuli`. -/
theorem impossibleTwoMinusOneModuli_def :
    impossibleTwoMinusOneModuli = ({2, 5, 6, 8, 17, 18, 19, 20} : Finset ℕ) := by
  rfl

private def tableFValues : List ℕ :=
  [1, 2, 2, 2, 2, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4,
   5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 6, 7, 7, 7, 6, 8,
   7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
   8, 8, 8, 8, 8, 8, 8, 8, 9, 8, 10, 8, 9, 10, 10, 10, 10, 10, 10, 10]

private def tableGValues : List (Option ℕ) :=
  [some 1, none, some 2, some 2, none, none, some 3, none, some 4, some 4,
   some 4, some 4, some 4, some 4, some 4, some 4, none, none, none, none,
   some 5, some 6, some 6, some 6, some 6, some 6, some 7, some 6, some 7, some 7,
   some 7, some 8, some 8, some 7, some 8, some 8, some 8, some 8, some 8, some 8,
   some 8, some 8, some 8, some 8, some 8, some 8, some 8, some 8, some 8, some 8,
   some 8, some 8, some 8, some 8, some 8, some 8, some 8, some 8, some 8, some 8,
   some 8, some 8, some 8, some 8, some 10, some 10, some 10, some 10, some 10, some 10,
   some 10, some 10, some 9, some 11, some 11, some 10, some 11, some 11, some 12, some 11]

private def checkRow80 (m : ℕ) : Bool :=
  let xs := tableThreeAPList m
  isCompleteThreeAPFreeNatList m xs &&
    decide (xs.length ^ 2 < 4 * m) &&
    decide (xs.length = tableFValues.getD (m - 1) 0) &&
    match tableTwoMinusOneList m with
    | none => impossibleModuliList.contains m &&
        decide (tableGValues.getD (m - 1) (some 0) = none)
    | some ys => !impossibleModuliList.contains m &&
        isCompleteTwoMinusOneNatList m ys &&
        decide (tableGValues.getD (m - 1) none = some ys.length)

private theorem checkRow80_all :
    (List.range' 1 80).all checkRow80 = true := by
  decide

private theorem mem_range'_one_80 {m : ℕ} (hm1 : 1 ≤ m) (hm80 : m ≤ 80) :
    m ∈ List.range' 1 80 := by
  rw [List.mem_range']; exact ⟨m - 1, by omega, by omega⟩

/-- For every `1 ≤ m ≤ 80`, `smallModuliThreeAPSet m` is complete `3`-AP-free in `ZMod m`. -/
theorem smallModuliThreeAPSet_completeThreeAPFree {m : ℕ} (hm1 : 1 ≤ m) (hm80 : m ≤ 80) :
    CompleteThreeAPFree (smallModuliThreeAPSet m : Set (ZMod m)) := by
  have hrow := (List.all_eq_true.mp checkRow80_all) m (mem_range'_one_80 hm1 hm80)
  simp only [checkRow80, Bool.and_eq_true] at hrow
  rw [smallModuliThreeAPSet_def]
  exact (isCompleteThreeAPFreeNatList_sound hrow.1.1.1).2.1

/-- For every `1 ≤ m ≤ 80`, `(smallModuliThreeAPSet m).card = smallModuliThreeAPCard m`. -/
theorem smallModuliThreeAPSet_card {m : ℕ} (hm1 : 1 ≤ m) (hm80 : m ≤ 80) :
    (smallModuliThreeAPSet m).card = smallModuliThreeAPCard m := by
  have hrow := (List.all_eq_true.mp checkRow80_all) m (mem_range'_one_80 hm1 hm80)
  simp only [checkRow80, Bool.and_eq_true] at hrow
  rw [smallModuliThreeAPSet_def, smallModuliThreeAPCard_def]
  exact (isCompleteThreeAPFreeNatList_sound hrow.1.1.1).2.2

/-- For every `1 ≤ m ≤ 80`, `(smallModuliThreeAPCard m) ^ 2 < 4 * m`. -/
theorem smallModuliThreeAPCard_sq_lt_four_mul {m : ℕ} (hm1 : 1 ≤ m) (hm80 : m ≤ 80) :
    smallModuliThreeAPCard m ^ 2 < 4 * m := by
  have hrow := (List.all_eq_true.mp checkRow80_all) m (mem_range'_one_80 hm1 hm80)
  simp only [checkRow80, Bool.and_eq_true, decide_eq_true_eq] at hrow
  rw [smallModuliThreeAPCard_def]
  exact hrow.1.1.2

/-- For every modulus `1 ≤ m ≤ 80`, `ZMod m` contains a complete `3`-AP-free subset of cardinality
strictly less than `2 * √m`. -/
theorem exists_completeThreeAPFree_zmod_lt_two_sqrt_of_le_80 {m : ℕ} (hm1 : 1 ≤ m)
    (hm80 : m ≤ 80) :
    ∃ A : Finset (ZMod m),
      CompleteThreeAPFree (A : Set (ZMod m)) ∧ (A.card : ℝ) < 2 * Real.sqrt m := by
  refine ⟨smallModuliThreeAPSet m, smallModuliThreeAPSet_completeThreeAPFree hm1 hm80, ?_⟩
  rw [smallModuliThreeAPSet_card hm1 hm80]
  have hsq_nat := smallModuliThreeAPCard_sq_lt_four_mul hm1 hm80
  have hsq_real : ((smallModuliThreeAPCard m : ℝ)) ^ 2 < (2 * Real.sqrt m) ^ 2 := by
    calc
      ((smallModuliThreeAPCard m : ℝ)) ^ 2 = ((smallModuliThreeAPCard m ^ 2 : ℕ) : ℝ) := by
        norm_cast
      _ < ((4 * m : ℕ) : ℝ) := Nat.cast_lt.mpr hsq_nat
      _ = 4 * (m : ℝ) := by push_cast; ring
      _ = 4 * (Real.sqrt m) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
      _ = (2 * Real.sqrt m) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_real

/-- For every modulus `1 ≤ m ≤ 80`, the minimum complete `3`-AP-free cardinality of `ZMod m` is
strictly less than `2 * √m`. -/
theorem minCompleteThreeAPFreeCard_zmod_lt_two_sqrt_of_le_80 {m : ℕ} (hm1 : 1 ≤ m)
    (hm80 : m ≤ 80) :
    (minCompleteThreeAPFreeCard (ZMod m) : ℝ) < 2 * Real.sqrt m := by
  obtain ⟨A, hA, hlt⟩ := exists_completeThreeAPFree_zmod_lt_two_sqrt_of_le_80 hm1 hm80
  exact lt_of_le_of_lt
    (Nat.cast_le.mpr (minCompleteThreeAPFreeCard_le_of_completeThreeAPFree hA)) hlt

/-- For every `1 ≤ m ≤ 80` outside `{2, 5, 6, 8, 17, 18, 19, 20}`, `smallModuliTwoMinusOneSet m`
gives a complete `(2, -1)`-avoiding subset of `ZMod m` realizing `smallModuliTwoMinusOneCard m`,
so `minCompleteTwoMinusOneCard (ZMod m) ≤ smallModuliTwoMinusOneCard m`. -/
theorem smallModuli_twoMinusOne_upper_of_mem {m : ℕ} (hm1 : 1 ≤ m) (hm80 : m ≤ 80)
    (hmem : m ∉ impossibleTwoMinusOneModuli) :
    ∃ B : Finset (ZMod m),
      CompleteTwoMinusOneAvoiding (B : Set (ZMod m)) ∧
        smallModuliTwoMinusOneSet m = some B ∧
        (B.card : ℕ∞) = smallModuliTwoMinusOneCard m ∧
        minCompleteTwoMinusOneCard (ZMod m) ≤ smallModuliTwoMinusOneCard m := by
  have hrow := (List.all_eq_true.mp checkRow80_all) m (mem_range'_one_80 hm1 hm80)
  simp only [checkRow80, Bool.and_eq_true] at hrow
  have hm_not_list : impossibleModuliList.contains m = false := by
    rw [impossibleTwoMinusOneModuli_def] at hmem
    simpa [impossibleModuliList, List.contains_iff_mem] using hmem
  cases htab : tableTwoMinusOneList m with
  | none =>
    have h2 := hrow.2
    rw [htab, hm_not_list] at h2
    simp at h2
  | some ys =>
    have h2 := hrow.2
    rw [htab] at h2
    simp only [Bool.and_eq_true] at h2
    have hsound := isCompleteTwoMinusOneNatList_sound h2.1.2
    refine ⟨toZModFinset m ys, hsound.2.1, ?_, ?_, ?_⟩
    · rw [smallModuliTwoMinusOneSet_def, htab]; rfl
    · rw [smallModuliTwoMinusOneCard_def, htab]; dsimp only [toZModFinset]; rw [hsound.2.2]
    · rw [smallModuliTwoMinusOneCard_def, htab]; dsimp only [toZModFinset]; rw [← hsound.2.2]
      exact minCompleteTwoMinusOneCard_le_of_complete hsound.2.1

/-! ### Shared DFS invariant helpers and exhaustive search for `(2, -1)`-avoidance -/

private theorem cast_mem_of_mem_image_val {m : ℕ} (hm : 0 < m) {S : Finset (ZMod m)} {y : ℕ}
    (hy : y ∈ S.image ZMod.val) : (y : ZMod m) ∈ S := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
  simpa using hz

private theorem lt_of_mem_image_val {m : ℕ} (hm : 0 < m) {S : Finset (ZMod m)} {y : ℕ}
    (hy : y ∈ S.image ZMod.val) : y < m := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
  exact ZMod.val_lt z

private theorem xs_eq_of_sub_card_le {m : ℕ} (hm : 0 < m) {S : Finset (ZMod m)}
    {xs : List ℕ} (hnodup : xs.Nodup) (hsub : ∀ y ∈ xs, y ∈ S.image ZMod.val)
    (hcard : S.card ≤ xs.length) : ∀ y, y ∈ xs ↔ (y < m ∧ (y : ZMod m) ∈ S) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hsub_fin : xs.toFinset ⊆ S.image ZMod.val := fun y hy ↦ hsub y (List.mem_toFinset.mp hy)
  have hinj : Set.InjOn ZMod.val (S : Set (ZMod m)) := fun u _ v _ h ↦ by
    rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, h]
  have heq_card : (S.image ZMod.val).card ≤ xs.toFinset.card := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup]
    exact hcard
  have heq_fin : xs.toFinset = S.image ZMod.val :=
    Finset.eq_of_subset_of_card_le hsub_fin heq_card
  intro y
  rw [← List.mem_toFinset, heq_fin, Finset.mem_image]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨hzy ▸ ZMod.val_lt z, by rw [← hzy, ZMod.natCast_zmod_val]; exact hz⟩,
    fun ⟨hy_lt, hyS⟩ ↦ ⟨(y : ZMod m), hyS, ZMod.val_natCast_of_lt hy_lt⟩⟩

private theorem xs_card_le_of_sub {m : ℕ} {S : Finset (ZMod m)} {xs : List ℕ}
    (hnodup : xs.Nodup) (hsub : ∀ y ∈ xs, y ∈ S.image ZMod.val) : xs.length ≤ S.card := by
  have h1 : xs.toFinset.card ≤ (S.image ZMod.val).card :=
    Finset.card_le_card (fun y hy ↦ hsub y (List.mem_toFinset.mp hy))
  rw [List.toFinset_card_of_nodup hnodup] at h1
  exact h1.trans Finset.card_image_le

private theorem testBit_lor_one_shiftLeft_iff (mask nxt : ℕ) (xs : List ℕ)
    (hmask : ∀ k, mask.testBit k = true ↔ k ∈ xs) (k : ℕ) :
    (mask ||| (1 <<< nxt)).testBit k = true ↔ k ∈ nxt :: xs := by
  simp only [Nat.testBit_lor, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq,
    hmask, List.mem_cons]
  exact ⟨fun h ↦ h.elim Or.inr (fun he ↦ Or.inl he.symm),
    fun h ↦ h.elim (fun he ↦ Or.inr he.symm) Or.inl⟩

private def tryAdd2m1 (m mask cov : ℕ) (xs : List ℕ) (x : ℕ) : Option ℕ :=
  if cov.testBit x then none else go xs cov
where
  go : List ℕ → ℕ → Option ℕ
    | [], c => some c
    | a :: rest, c =>
      let v1 := (2 * a + m - x) % m
      let v2 := (2 * x + m - a) % m
      if mask.testBit v1 || mask.testBit v2 then none
      else go rest (c ||| (1 <<< v1) ||| (1 <<< v2))

private theorem tryAdd2m1_go_eq_some {m mask : ℕ} {x : ℕ} (xs : List ℕ) (cov : ℕ) :
    (∃ c, tryAdd2m1.go m mask x xs cov = some c) ↔
      ∀ a ∈ xs,
        mask.testBit ((2 * a + m - x) % m) = false ∧
          mask.testBit ((2 * x + m - a) % m) = false := by
  induction xs generalizing cov with
  | nil => simp [tryAdd2m1.go]
  | cons a rest ih =>
    simp only [tryAdd2m1.go, List.mem_cons]
    by_cases hbad :
        mask.testBit ((2 * a + m - x) % m) || mask.testBit ((2 * x + m - a) % m)
    · simp only [hbad, ↓reduceIte]
      constructor
      · rintro ⟨c, hc⟩; contradiction
      · intro h
        rcases h a (Or.inl rfl) with ⟨h1, h2⟩
        simp [h1, h2] at hbad
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hbad' : mask.testBit ((2 * a + m - x) % m) = false ∧
          mask.testBit ((2 * x + m - a) % m) = false := by
        simpa [Bool.or_eq_false_iff] using hbad
      rw [ih]
      exact ⟨fun h c hc ↦ hc.elim (fun heq ↦ heq ▸ hbad') (h c), fun h c hc ↦ h c (Or.inr hc)⟩

private theorem testBit_tryAdd2m1_go {m mask : ℕ} {x : ℕ} (xs : List ℕ) (cov c : ℕ)
    (hc : tryAdd2m1.go m mask x xs cov = some c) (k : ℕ) :
    c.testBit k = true ↔
      cov.testBit k = true ∨
        ∃ a ∈ xs, (2 * a + m - x) % m = k ∨ (2 * x + m - a) % m = k := by
  induction xs generalizing cov with
  | nil =>
    simp only [tryAdd2m1.go, Option.some.injEq] at hc
    subst hc; simp
  | cons a rest ih =>
    simp only [tryAdd2m1.go] at hc
    split_ifs at hc
    · rw [ih _ hc]
      simp only [Nat.testBit_lor, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_cons]
      constructor
      · rintro (((hcov | h1) | h2) | ⟨b, hb, h⟩)
        · exact Or.inl hcov
        · exact Or.inr ⟨a, Or.inl rfl, Or.inl h1⟩
        · exact Or.inr ⟨a, Or.inl rfl, Or.inr h2⟩
        · exact Or.inr ⟨b, Or.inr hb, h⟩
      · rintro (hcov | ⟨b, rfl | hb, h1 | h2⟩)
        · exact Or.inl (Or.inl (Or.inl hcov))
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨b, hb, Or.inl h1⟩
        · exact Or.inr ⟨b, hb, Or.inr h2⟩

private def dfs2m1 (m maxSz full mask cov : ℕ) (xs : List ℕ) (sz nxt : ℕ) : ℕ → Bool
  | 0 => (mask ||| cov) == full
  | rem + 1 =>
    if (mask ||| cov) == full then true
    else if maxSz ≤ sz then false
    else
      let inc := match tryAdd2m1 m mask cov xs nxt with
        | some cov' =>
          dfs2m1 m maxSz full (mask ||| (1 <<< nxt)) cov' (nxt :: xs) (sz + 1) (nxt + 1) rem
        | none => false
      inc || dfs2m1 m maxSz full mask cov xs sz (nxt + 1) rem

/-- Exhaustive bitmask DFS checking whether `ZMod m` contains a complete `(2, -1)`-avoiding
subset of cardinality at most `maxSz`. -/
def existsCompleteTwoMinusOneBounded (m maxSz : ℕ) : Bool :=
  if m == 0 || maxSz == 0 then false
  else dfs2m1 m maxSz ((1 <<< m) - 1) 1 0 [0] 1 1 (m - 1)

private structure SearchInv2m1 (m : ℕ) (target : Finset ℕ) (mask cov : ℕ) (xs : List ℕ)
    (sz nxt rem : ℕ) : Prop where
  hm : 0 < m
  hadd : nxt + rem = m
  hnodup : xs.Nodup
  hlen : xs.length = sz
  hlt : ∀ y ∈ xs, y < nxt
  hsub : ∀ y ∈ xs, y ∈ target
  hcov_below : ∀ y ∈ target, y < nxt → y ∈ xs
  hmask : ∀ k, mask.testBit k = true ↔ k ∈ xs
  hcov : ∀ k, cov.testBit k = true ↔
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ (2 * a + m - b) % m = k

private theorem target_complete_mask_eq {m : ℕ} {B : Finset (ZMod m)}
    (hB : CompleteTwoMinusOneAvoiding (B : Set (ZMod m)))
    (hm : 0 < m) {mask cov : ℕ} {xs : List ℕ}
    (hxs_lt : ∀ y ∈ xs, y < m)
    (hxs_eq : ∀ y, y ∈ xs ↔ (y < m ∧ (y : ZMod m) ∈ B))
    (hmask : ∀ k, mask.testBit k = true ↔ k ∈ xs)
    (hcov : ∀ k, cov.testBit k = true ↔
      ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ (2 * a + m - b) % m = k) :
    (mask ||| cov) = (1 <<< m) - 1 := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  rw [Nat.testBit_lor, testBit_two_pow_sub_one_iff]
  by_cases hk : k < m
  · simp only [decide_eq_true hk, Bool.or_eq_true]
    by_cases hkB : (k : ZMod m) ∈ B
    · exact Or.inl ((hmask k).mpr ((hxs_eq k).mpr ⟨hk, hkB⟩))
    · right
      have hnotB : (k : ZMod m) ∉ (B : Set (ZMod m)) := by simpa using hkB
      obtain ⟨za, hza, zb, hzb, hab, hzab⟩ :=
        mem_twoSubSet_iff.mp (hB.mem_twoSubSet_of_notMem hnotB)
      have : NeZero m := ⟨Nat.ne_of_gt hm⟩
      have ha_xs : za.val ∈ xs := (hxs_eq za.val).mpr ⟨ZMod.val_lt za, by simpa using hza⟩
      have hb_xs : zb.val ∈ xs := (hxs_eq zb.val).mpr ⟨ZMod.val_lt zb, by simpa using hzb⟩
      have hab_nat : za.val ≠ zb.val := fun h ↦ hab (by
        rw [← ZMod.natCast_zmod_val za, ← ZMod.natCast_zmod_val zb, h])
      have hmod : (2 * za.val + m - zb.val) % m = k :=
        (zmod_two_nsmul_sub_eq_iff (ZMod.val_lt zb) hk).mp
          (by simpa [ZMod.natCast_zmod_val] using hzab)
      exact (hcov k).mpr ⟨za.val, ha_xs, zb.val, hb_xs, hab_nat, hmod⟩
  · simp only [decide_eq_false hk, Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      exact hk (hxs_lt k ((hmask k).mp htrue))
    · by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      rcases (hcov k).mp htrue with ⟨a, _, b, _, _, heq⟩
      exact hk (heq ▸ Nat.mod_lt _ hm)

private theorem dfs2m1_complete {m maxSz : ℕ} {B : Finset (ZMod m)}
    (hB : CompleteTwoMinusOneAvoiding (B : Set (ZMod m))) (hcard : B.card ≤ maxSz)
    (hm : 0 < m) :
    ∀ (rem : ℕ) (mask cov : ℕ) (xs : List ℕ) (sz nxt : ℕ),
      SearchInv2m1 m (B.image ZMod.val) mask cov xs sz nxt rem →
      dfs2m1 m maxSz ((1 <<< m) - 1) mask cov xs sz nxt rem = true
  | 0, mask, cov, xs, sz, nxt, inv => by
    have hnxt : nxt = m := by linarith [inv.hadd]
    have hxs_lt : ∀ y ∈ xs, y < m := fun y hy ↦ hnxt ▸ inv.hlt y hy
    have hxs_eq : ∀ y, y ∈ xs ↔ (y < m ∧ (y : ZMod m) ∈ B) := by
      have : NeZero m := ⟨Nat.ne_of_gt hm⟩
      intro y
      refine ⟨fun hy ↦ ⟨hxs_lt y hy, cast_mem_of_mem_image_val hm (inv.hsub y hy)⟩,
        fun ⟨hy_lt, hyB⟩ ↦ inv.hcov_below y
          (Finset.mem_image.mpr ⟨(y : ZMod m), hyB, ZMod.val_natCast_of_lt hy_lt⟩)
          (hnxt ▸ hy_lt)⟩
    simp only [dfs2m1, beq_iff_eq]
    exact target_complete_mask_eq hB hm hxs_lt hxs_eq inv.hmask inv.hcov
  | rem + 1, mask, cov, xs, sz, nxt, inv => by
    simp only [dfs2m1]
    by_cases hfull : (mask ||| cov) = (1 <<< m) - 1
    · simp [hfull]
    · have hfull_b : ((mask ||| cov) == (1 <<< m) - 1) = false := beq_false_of_ne hfull
      simp only [hfull_b, Bool.false_eq_true, ↓reduceIte]
      have hcard_le : sz ≤ B.card := inv.hlen ▸ xs_card_le_of_sub inv.hnodup inv.hsub
      have hlt_max : ¬ maxSz ≤ sz := by
        intro hge
        have hxs_lt : ∀ y ∈ xs, y < m := fun y hy ↦ lt_of_mem_image_val hm (inv.hsub y hy)
        have hxs_eq := xs_eq_of_sub_card_le hm inv.hnodup inv.hsub
          (by have := inv.hlen; omega : B.card ≤ xs.length)
        exact hfull (target_complete_mask_eq hB hm hxs_lt hxs_eq inv.hmask inv.hcov)
      simp only [hlt_max, ↓reduceIte, Bool.or_eq_true]
      have hnxt_lt : nxt < m := by have := inv.hadd; omega
      by_cases hmem : nxt ∈ B.image ZMod.val
      · left
        have hnxt_B : (nxt : ZMod m) ∈ B := cast_mem_of_mem_image_val hm hmem
        have hnxt_not_xs : nxt ∉ xs := fun h ↦ absurd (inv.hlt nxt h) (lt_irrefl nxt)
        have havoid := isTwoMinusOneAvoiding_iff_forall.mp hB.isTwoMinusOneAvoiding
        have hcov_nxt : cov.testBit nxt = false := by
          by_contra htrue
          simp only [Bool.not_eq_false] at htrue
          rcases (inv.hcov nxt).mp htrue with ⟨a, ha, b, hb, hab, heq⟩
          have ha_lt := lt_of_mem_image_val hm (inv.hsub a ha)
          have hb_lt := lt_of_mem_image_val hm (inv.hsub b hb)
          exact havoid (a : ZMod m) (cast_mem_of_mem_image_val hm (inv.hsub a ha))
            (b : ZMod m) (cast_mem_of_mem_image_val hm (inv.hsub b hb))
            (fun h ↦ hab (natCast_inj_of_lt ha_lt hb_lt h))
            ((zmod_two_nsmul_sub_eq_iff hb_lt hnxt_lt).mpr heq ▸ hnxt_B)
        have hgo_ok : ∀ a ∈ xs,
            mask.testBit ((2 * a + m - nxt) % m) = false ∧
              mask.testBit ((2 * nxt + m - a) % m) = false := by
          intro a ha
          have ha_lt := lt_of_mem_image_val hm (inv.hsub a ha)
          have ha_ne : a ≠ nxt := ne_of_lt (inv.hlt a ha)
          have haB := cast_mem_of_mem_image_val hm (inv.hsub a ha)
          have hax_z : (a : ZMod m) ≠ (nxt : ZMod m) :=
            fun h ↦ ha_ne (natCast_inj_of_lt ha_lt hnxt_lt h)
          constructor <;> by_contra htrue <;> simp only [Bool.not_eq_false] at htrue
          · have hcB := cast_mem_of_mem_image_val hm (inv.hsub _ ((inv.hmask _).mp htrue))
            have hsub := (zmod_two_nsmul_sub_eq_iff (a := a) hnxt_lt
              (Nat.mod_lt (2 * a + m - nxt) hm)).mpr rfl
            exact havoid (a : ZMod m) haB (nxt : ZMod m) hnxt_B hax_z (hsub ▸ hcB)
          · have hcB := cast_mem_of_mem_image_val hm (inv.hsub _ ((inv.hmask _).mp htrue))
            have hsub := (zmod_two_nsmul_sub_eq_iff (a := nxt) ha_lt
              (Nat.mod_lt (2 * nxt + m - a) hm)).mpr rfl
            exact havoid (nxt : ZMod m) hnxt_B (a : ZMod m) haB (Ne.symm hax_z) (hsub ▸ hcB)
        obtain ⟨cov', hcov'⟩ := (tryAdd2m1_go_eq_some xs cov).mpr hgo_ok
        have htry : tryAdd2m1 m mask cov xs nxt = some cov' := by
          simp [tryAdd2m1, hcov_nxt, hcov']
        rw [htry]
        refine dfs2m1_complete hB hcard hm rem (mask ||| (1 <<< nxt)) cov' (nxt :: xs)
          (sz + 1) (nxt + 1) ?_
        refine ⟨hm, by have := inv.hadd; omega, List.nodup_cons.mpr ⟨hnxt_not_xs, inv.hnodup⟩,
          by simp [inv.hlen], ?_, ?_, ?_, testBit_lor_one_shiftLeft_iff mask nxt xs inv.hmask, ?_⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy <;>
            [exact Nat.lt_succ_self y; exact Nat.lt_succ_of_lt (inv.hlt y hy)]
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy <;>
            [exact hmem; exact inv.hsub y hy]
        · intro y hy hlt; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl <;>
            [exact List.mem_cons_of_mem nxt (inv.hcov_below y hy h); exact List.mem_cons_self]
        · intro k
          rw [testBit_tryAdd2m1_go xs cov cov' hcov' k, inv.hcov k]
          simp only [List.mem_cons]
          constructor
          · rintro (⟨a, ha, b, hb, hab, heq⟩ | ⟨a, ha, heq | heq⟩)
            · exact ⟨a, Or.inr ha, b, Or.inr hb, hab, heq⟩
            · exact ⟨a, Or.inr ha, nxt, Or.inl rfl, ne_of_lt (inv.hlt a ha), heq⟩
            · exact ⟨nxt, Or.inl rfl, a, Or.inr ha, Ne.symm (ne_of_lt (inv.hlt a ha)), heq⟩
          · rintro ⟨a, rfl | ha, b, rfl | hb, hab, heq⟩
            · exact False.elim (hab rfl)
            · exact Or.inr ⟨b, hb, Or.inr heq⟩
            · exact Or.inr ⟨a, ha, Or.inl heq⟩
            · exact Or.inl ⟨a, ha, b, hb, hab, heq⟩
      · right
        refine dfs2m1_complete hB hcard hm rem mask cov xs sz (nxt + 1) ?_
        refine ⟨hm, by have := inv.hadd; omega, inv.hnodup, inv.hlen,
          fun y hy ↦ Nat.lt_succ_of_lt (inv.hlt y hy), inv.hsub, ?_, inv.hmask, inv.hcov⟩
        intro y hy hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
        · exact inv.hcov_below y hy h
        · exact False.elim (hmem hy)

/-- Completeness of `existsCompleteTwoMinusOneBounded`: any complete `(2, -1)`-avoiding subset of
`ZMod m` of size `≤ maxSz` is detected. -/
theorem existsCompleteTwoMinusOneBounded_of_exists {m maxSz : ℕ} (hm : 0 < m)
    {B : Finset (ZMod m)} (hB : CompleteTwoMinusOneAvoiding (B : Set (ZMod m)))
    (hcard : B.card ≤ maxSz) :
    existsCompleteTwoMinusOneBounded m maxSz = true := by
  obtain ⟨B', h0, hBcard, hB'⟩ := exists_zero_mem_of_completeTwoMinusOneAvoiding hB
  have hmax : maxSz ≠ 0 := by have := Finset.card_pos.mpr ⟨0, h0⟩; omega
  have hm0 : (m == 0 || maxSz == 0) = false := by simp [Nat.ne_of_gt hm, hmax]
  rw [existsCompleteTwoMinusOneBounded, hm0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine dfs2m1_complete hB' (hBcard ▸ hcard) hm (m - 1) 1 0 [0] 1 1 ?_
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  refine ⟨hm, by omega, by simp, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact Nat.zero_lt_one
  · intro y hy; simp only [List.mem_singleton] at hy; subst hy
    exact Finset.mem_image.mpr ⟨0, h0, ZMod.val_zero⟩
  · intro y _ hlt; simp [Nat.lt_one_iff.mp hlt]
  · intro k; simp only [List.mem_singleton]
    have h1 : (1 : ℕ) = 1 <<< 0 := rfl
    rw [h1, testBit_one_shiftLeft, decide_eq_true_eq]
    exact ⟨Eq.symm, Eq.symm⟩
  · intro k; simp only [Nat.zero_testBit, Bool.false_eq_true, List.mem_singleton, false_iff,
      not_exists, not_and]; rintro a rfl b rfl hab; exact False.elim (hab rfl)

private theorem impossibleTwoMinusOne_check :
    impossibleModuliList.all (fun m ↦ !existsCompleteTwoMinusOneBounded m m) = true := by
  decide

/-- For every `m ∈ {2, 5, 6, 8, 17, 18, 19, 20}`, no finite complete `(2, -1)`-avoiding subset of
`ZMod m` exists, so `minCompleteTwoMinusOneCard (ZMod m) = ⊤`. -/
theorem minCompleteTwoMinusOneCard_zmod_eq_top_of_mem_impossible {m : ℕ}
    (hm : m ∈ impossibleTwoMinusOneModuli) :
    minCompleteTwoMinusOneCard (ZMod m) = ⊤ := by
  rw [minCompleteTwoMinusOneCard_eq_top_iff]
  intro B hB
  have hm_list : m ∈ impossibleModuliList := by
    rw [impossibleTwoMinusOneModuli_def] at hm; simpa [impossibleModuliList] using hm
  have hm_pos : 0 < m := by
    simp only [impossibleModuliList, List.mem_cons, List.not_mem_nil, or_false] at hm_list; omega
  have hfalse : existsCompleteTwoMinusOneBounded m m = false := by
    simpa using (List.all_eq_true.mp impossibleTwoMinusOne_check) m hm_list
  have hle : B.card ≤ m := by
    have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
    simpa [ZMod.card] using Finset.card_le_univ B
  have htrue := existsCompleteTwoMinusOneBounded_of_exists hm_pos hB hle
  rw [hfalse] at htrue
  contradiction

/-- Counting-bound exactness: whenever `1 ≤ m ≤ 80`, `tableTwoMinusOneList m = some xs`, and
`(xs.length - 1) ^ 2 < m`, the tabulated set is minimum-size, so
`minCompleteTwoMinusOneCard (ZMod m) = xs.length`. -/
theorem minCompleteTwoMinusOneCard_zmod_eq_of_sq_lt {m : ℕ} (hm1 : 1 ≤ m) (hm80 : m ≤ 80)
    {xs : List ℕ} (hxs : tableTwoMinusOneList m = some xs)
    (htight : (xs.length - 1) ^ 2 < m) :
    minCompleteTwoMinusOneCard (ZMod m) = (xs.length : ℕ∞) := by
  have hm_not : m ∉ impossibleTwoMinusOneModuli := by
    intro hmem
    have hrow := (List.all_eq_true.mp checkRow80_all) m (mem_range'_one_80 hm1 hm80)
    simp only [checkRow80, Bool.and_eq_true] at hrow
    have hm_list : m ∈ impossibleModuliList := by
      rw [impossibleTwoMinusOneModuli_def] at hmem; simpa [impossibleModuliList] using hmem
    have hcon : impossibleModuliList.contains m = true := List.contains_iff_mem.mpr hm_list
    have h2 := hrow.2
    rw [hxs, hcon] at h2
    simp at h2
  obtain ⟨_, _, _, _, hupper⟩ := smallModuli_twoMinusOne_upper_of_mem hm1 hm80 hm_not
  have hgcard : smallModuliTwoMinusOneCard m = (xs.length : ℕ∞) := by
    rw [smallModuliTwoMinusOneCard_def, hxs]
  rw [hgcard] at hupper
  refine le_antisymm hupper (le_minCompleteTwoMinusOneCard_of_forall fun A hA ↦ ?_)
  have : NeZero m := ⟨by omega⟩
  have hle_sq : m ≤ A.card ^ 2 := by
    simpa [Nat.card_zmod] using natCard_le_sq_of_completeTwoMinusOneAvoiding hA
  have hlt_sq : (xs.length - 1) ^ 2 < A.card ^ 2 := lt_of_lt_of_le htight hle_sq
  have hlt : xs.length - 1 < A.card := by
    by_contra hge
    exact absurd (Nat.pow_le_pow_left (Nat.not_lt.mp hge) 2) (Nat.not_le_of_gt hlt_sq)
  exact Nat.cast_le.mpr (by omega)

/-! ### Exhaustive bitmask DFS for `3`-AP-freeness and exactness for `m ≤ 20` -/

private def add3apRow (m x : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], c2, cs => (c2, cs)
  | a :: rest, c2, cs =>
    let v1 := (2 * a + m - x) % m
    let v2 := (2 * x + m - a) % m
    let s := (a + x) % m
    add3apRow m x rest (c2 ||| (1 <<< v1) ||| (1 <<< v2)) (cs ||| (1 <<< s))

private theorem testBit_add3apRow_fst {m x : ℕ} (xs : List ℕ) (c2 cs k : ℕ) :
    (add3apRow m x xs c2 cs).1.testBit k = true ↔
      c2.testBit k = true ∨
        ∃ a ∈ xs, (2 * a + m - x) % m = k ∨ (2 * x + m - a) % m = k := by
  induction xs generalizing c2 cs with
  | nil => simp [add3apRow]
  | cons a rest ih =>
    simp only [add3apRow, ih, Nat.testBit_lor, testBit_one_shiftLeft, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (((hc | h1) | h2) | ⟨b, hb, h⟩)
      · exact Or.inl hc
      · exact Or.inr ⟨a, Or.inl rfl, Or.inl h1⟩
      · exact Or.inr ⟨a, Or.inl rfl, Or.inr h2⟩
      · exact Or.inr ⟨b, Or.inr hb, h⟩
    · rintro (hc | ⟨b, rfl | hb, h1 | h2⟩)
      · exact Or.inl (Or.inl (Or.inl hc))
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨b, hb, Or.inl h1⟩
      · exact Or.inr ⟨b, hb, Or.inr h2⟩

private theorem testBit_add3apRow_snd {m x : ℕ} (xs : List ℕ) (c2 cs k : ℕ) :
    (add3apRow m x xs c2 cs).2.testBit k = true ↔
      cs.testBit k = true ∨ ∃ a ∈ xs, (a + x) % m = k := by
  induction xs generalizing c2 cs with
  | nil => simp [add3apRow]
  | cons a rest ih =>
    simp only [add3apRow, ih, Nat.testBit_lor, testBit_one_shiftLeft, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((hs | h1) | ⟨b, hb, h⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨a, Or.inl rfl, h1⟩
      · exact Or.inr ⟨b, Or.inr hb, h⟩
    · rintro (hs | ⟨b, rfl | hb, h1⟩)
      · exact Or.inl (Or.inl hs)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨b, hb, h1⟩

private def isComplete3APMask (m mask cov2 psum : ℕ) : Bool :=
  allRange m fun x ↦ mask.testBit x || cov2.testBit x || psum.testBit ((2 * x) % m)

private def dfs3ap (m maxSz mask cov2 psum : ℕ) (xs : List ℕ) (sz nxt : ℕ) : ℕ → Bool
  | 0 => isComplete3APMask m mask cov2 psum
  | rem + 1 =>
    if isComplete3APMask m mask cov2 psum then true
    else if maxSz ≤ sz then false
    else
      let inc :=
        if cov2.testBit nxt || psum.testBit ((2 * nxt) % m) then false
        else
          let res := add3apRow m nxt xs cov2 psum
          dfs3ap m maxSz (mask ||| (1 <<< nxt)) res.1 res.2 (nxt :: xs) (sz + 1) (nxt + 1) rem
      inc || dfs3ap m maxSz mask cov2 psum xs sz (nxt + 1) rem

/-- Exhaustive bitmask DFS checking whether `ZMod m` contains a complete `3`-AP-free subset of
cardinality at most `maxSz`. -/
def existsCompleteThreeAPFreeBounded (m maxSz : ℕ) : Bool :=
  if m == 0 || maxSz == 0 then false
  else dfs3ap m maxSz 1 0 0 [0] 1 1 (m - 1)

private structure SearchInv3AP (m : ℕ) (target : Finset ℕ) (mask cov2 psum : ℕ)
    (xs : List ℕ) (sz nxt rem : ℕ) : Prop where
  hm : 0 < m
  hadd : nxt + rem = m
  hnodup : xs.Nodup
  hlen : xs.length = sz
  hlt : ∀ y ∈ xs, y < nxt
  hsub : ∀ y ∈ xs, y ∈ target
  hcov_below : ∀ y ∈ target, y < nxt → y ∈ xs
  hmask : ∀ k, mask.testBit k = true ↔ k ∈ xs
  hcov2 : ∀ k, cov2.testBit k = true ↔
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ (2 * a + m - b) % m = k
  hpsum : ∀ k, psum.testBit k = true ↔
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ (a + b) % m = k

private theorem target_complete3AP_eq_true {m : ℕ} {A : Finset (ZMod m)}
    (hA : CompleteThreeAPFree (A : Set (ZMod m))) (hm : 0 < m)
    {mask cov2 psum : ℕ} {xs : List ℕ}
    (hxs_eq : ∀ y, y ∈ xs ↔ (y < m ∧ (y : ZMod m) ∈ A))
    (hmask : ∀ k, mask.testBit k = true ↔ k ∈ xs)
    (hcov2 : ∀ k, cov2.testBit k = true ↔
      ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ (2 * a + m - b) % m = k)
    (hpsum : ∀ k, psum.testBit k = true ↔
      ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ (a + b) % m = k) :
    isComplete3APMask m mask cov2 psum = true := by
  rw [isComplete3APMask, allRange_eq_true]
  intro x hx
  simp only [Bool.or_eq_true]
  by_cases hxA : (x : ZMod m) ∈ A
  · exact Or.inl (Or.inl ((hmask x).mpr ((hxs_eq x).mpr ⟨hx, hxA⟩)))
  · have hnotA : (x : ZMod m) ∉ (A : Set (ZMod m)) := by simpa using hxA
    have hcov := (completeThreeAPFree_iff_coverage.mp hA).2 (x : ZMod m) hnotA
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    rcases hcov with ⟨za, hza, zb, hzb, hab, hxz⟩ | ⟨za, hza, zb, hzb, hab, hxz⟩
    · left; right
      have ha_xs := (hxs_eq za.val).mpr ⟨ZMod.val_lt za, by simpa using hza⟩
      have hb_xs := (hxs_eq zb.val).mpr ⟨ZMod.val_lt zb, by simpa using hzb⟩
      have hab_nat : za.val ≠ zb.val := fun h ↦ hab (by
        rw [← ZMod.natCast_zmod_val za, ← ZMod.natCast_zmod_val zb, h])
      have hmod : (2 * za.val + m - zb.val) % m = x :=
        (zmod_two_nsmul_sub_eq_iff (ZMod.val_lt zb) hx).mp
          (by simpa [ZMod.natCast_zmod_val] using hxz)
      exact (hcov2 x).mpr ⟨za.val, ha_xs, zb.val, hb_xs, hab_nat, hmod⟩
    · right
      have ha_xs := (hxs_eq za.val).mpr ⟨ZMod.val_lt za, by simpa using hza⟩
      have hb_xs := (hxs_eq zb.val).mpr ⟨ZMod.val_lt zb, by simpa using hzb⟩
      have hab_nat : za.val ≠ zb.val := fun h ↦ hab (by
        rw [← ZMod.natCast_zmod_val za, ← ZMod.natCast_zmod_val zb, h])
      have hmod : (za.val + zb.val) % m = (2 * x) % m :=
        zmod_two_nsmul_eq_add_iff.mp (by simpa [ZMod.natCast_zmod_val] using hxz)
      exact (hpsum ((2 * x) % m)).mpr ⟨za.val, ha_xs, zb.val, hb_xs, hab_nat, hmod⟩

private theorem dfs3ap_complete {m maxSz : ℕ} {A : Finset (ZMod m)}
    (hA : CompleteThreeAPFree (A : Set (ZMod m))) (hcard : A.card ≤ maxSz)
    (hm : 0 < m) :
    ∀ (rem : ℕ) (mask cov2 psum : ℕ) (xs : List ℕ) (sz nxt : ℕ),
      SearchInv3AP m (A.image ZMod.val) mask cov2 psum xs sz nxt rem →
      dfs3ap m maxSz mask cov2 psum xs sz nxt rem = true
  | 0, mask, cov2, psum, xs, sz, nxt, inv => by
    have hnxt : nxt = m := by linarith [inv.hadd]
    have hxs_eq : ∀ y, y ∈ xs ↔ (y < m ∧ (y : ZMod m) ∈ A) := by
      have : NeZero m := ⟨Nat.ne_of_gt hm⟩
      intro y
      refine ⟨fun hy ↦ ⟨hnxt ▸ inv.hlt y hy, cast_mem_of_mem_image_val hm (inv.hsub y hy)⟩,
        fun ⟨hy_lt, hyA⟩ ↦ inv.hcov_below y
          (Finset.mem_image.mpr ⟨(y : ZMod m), hyA, ZMod.val_natCast_of_lt hy_lt⟩)
          (hnxt ▸ hy_lt)⟩
    exact target_complete3AP_eq_true hA hm hxs_eq inv.hmask inv.hcov2 inv.hpsum
  | rem + 1, mask, cov2, psum, xs, sz, nxt, inv => by
    simp only [dfs3ap]
    by_cases hcomp : isComplete3APMask m mask cov2 psum = true
    · simp [hcomp]
    · have hcomp_f : isComplete3APMask m mask cov2 psum = false := Bool.eq_false_iff.mpr hcomp
      simp only [hcomp_f, Bool.false_eq_true, ↓reduceIte]
      have hcard_le : sz ≤ A.card := inv.hlen ▸ xs_card_le_of_sub inv.hnodup inv.hsub
      have hlt_max : ¬ maxSz ≤ sz := by
        intro hge
        have hxs_eq := xs_eq_of_sub_card_le hm inv.hnodup inv.hsub
          (by have := inv.hlen; omega : A.card ≤ xs.length)
        exact hcomp (target_complete3AP_eq_true hA hm hxs_eq inv.hmask inv.hcov2 inv.hpsum)
      simp only [hlt_max, ↓reduceIte, Bool.or_eq_true]
      have hnxt_lt : nxt < m := by have := inv.hadd; omega
      by_cases hmem : nxt ∈ A.image ZMod.val
      · left
        have hnxt_A : (nxt : ZMod m) ∈ A := cast_mem_of_mem_image_val hm hmem
        let Sxs : Set (ZMod m) := (toZModFinset m xs : Set (ZMod m))
        have hxs_lt : ∀ y ∈ xs, y < m := fun y hy ↦ lt_of_mem_image_val hm (inv.hsub y hy)
        have hxs_sub_A : Sxs ⊆ (A : Set (ZMod m)) := by
          intro z hz
          simp only [Sxs, Finset.mem_coe, toZModFinset, List.mem_toFinset, List.mem_map] at hz
          rcases hz with ⟨y, hy, rfl⟩
          exact cast_mem_of_mem_image_val hm (inv.hsub y hy)
        have hnxt_not_Sxs : (nxt : ZMod m) ∉ Sxs := fun h ↦
          absurd (inv.hlt nxt ((mem_toZModFinset_iff hxs_lt hnxt_lt).mp (Finset.mem_coe.mp h)))
            (lt_irrefl nxt)
        have hins := (distinctThreeAPFree_insert hnxt_not_Sxs).mp (hA.distinctThreeAPFree.mono
          (Set.insert_subset_iff.mpr ⟨Finset.mem_coe.mpr hnxt_A, hxs_sub_A⟩))
        have hcov2_f : cov2.testBit nxt = false := by
          by_contra htrue
          simp only [Bool.not_eq_false] at htrue
          rcases (inv.hcov2 nxt).mp htrue with ⟨a, ha, b, hb, hab, heq⟩
          exact hins.2.1 (a : ZMod m)
            (Finset.mem_coe.mpr ((mem_toZModFinset_iff hxs_lt (hxs_lt a ha)).mpr ha))
            (b : ZMod m) (Finset.mem_coe.mpr ((mem_toZModFinset_iff hxs_lt (hxs_lt b hb)).mpr hb))
            (fun h ↦ hab (natCast_inj_of_lt (hxs_lt a ha) (hxs_lt b hb) h))
            ((zmod_two_nsmul_sub_eq_iff (hxs_lt b hb) hnxt_lt).mpr heq)
        have hpsum_f : psum.testBit ((2 * nxt) % m) = false := by
          by_contra htrue
          simp only [Bool.not_eq_false] at htrue
          rcases (inv.hpsum ((2 * nxt) % m)).mp htrue with ⟨a, ha, b, hb, hab, heq⟩
          exact hins.2.2 (a : ZMod m)
            (Finset.mem_coe.mpr ((mem_toZModFinset_iff hxs_lt (hxs_lt a ha)).mpr ha))
            (b : ZMod m) (Finset.mem_coe.mpr ((mem_toZModFinset_iff hxs_lt (hxs_lt b hb)).mpr hb))
            (fun h ↦ hab (natCast_inj_of_lt (hxs_lt a ha) (hxs_lt b hb) h))
            (zmod_two_nsmul_eq_add_iff.mpr heq)
        simp only [hcov2_f, hpsum_f, Bool.false_eq_true, or_self, ↓reduceIte]
        have hnxt_not_xs : nxt ∉ xs := fun h ↦ absurd (inv.hlt nxt h) (lt_irrefl nxt)
        refine dfs3ap_complete hA hcard hm rem (mask ||| (1 <<< nxt))
          (add3apRow m nxt xs cov2 psum).1 (add3apRow m nxt xs cov2 psum).2
          (nxt :: xs) (sz + 1) (nxt + 1) ?_
        refine ⟨hm, by have := inv.hadd; omega, List.nodup_cons.mpr ⟨hnxt_not_xs, inv.hnodup⟩,
          by simp [inv.hlen], ?_, ?_, ?_, testBit_lor_one_shiftLeft_iff mask nxt xs inv.hmask,
          ?_, ?_⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy <;>
            [exact Nat.lt_succ_self y; exact Nat.lt_succ_of_lt (inv.hlt y hy)]
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy <;>
            [exact hmem; exact inv.hsub y hy]
        · intro y hy hlt; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl <;>
            [exact List.mem_cons_of_mem nxt (inv.hcov_below y hy h); exact List.mem_cons_self]
        · intro k
          rw [testBit_add3apRow_fst xs cov2 psum k, inv.hcov2 k]
          simp only [List.mem_cons]
          constructor
          · rintro (⟨a, ha, b, hb, hab, heq⟩ | ⟨a, ha, heq | heq⟩)
            · exact ⟨a, Or.inr ha, b, Or.inr hb, hab, heq⟩
            · exact ⟨a, Or.inr ha, nxt, Or.inl rfl, ne_of_lt (inv.hlt a ha), heq⟩
            · exact ⟨nxt, Or.inl rfl, a, Or.inr ha, Ne.symm (ne_of_lt (inv.hlt a ha)), heq⟩
          · rintro ⟨a, rfl | ha, b, rfl | hb, hab, heq⟩
            · exact False.elim (hab rfl)
            · exact Or.inr ⟨b, hb, Or.inr heq⟩
            · exact Or.inr ⟨a, ha, Or.inl heq⟩
            · exact Or.inl ⟨a, ha, b, hb, hab, heq⟩
        · intro k
          rw [testBit_add3apRow_snd xs cov2 psum k, inv.hpsum k]
          simp only [List.mem_cons]
          constructor
          · rintro (⟨a, ha, b, hb, hab, heq⟩ | ⟨a, ha, heq⟩)
            · exact ⟨a, Or.inr ha, b, Or.inr hb, hab, heq⟩
            · exact ⟨a, Or.inr ha, nxt, Or.inl rfl, ne_of_lt (inv.hlt a ha), heq⟩
          · rintro ⟨a, rfl | ha, b, rfl | hb, hab, heq⟩
            · exact False.elim (hab rfl)
            · exact Or.inr ⟨b, hb, by rw [Nat.add_comm]; exact heq⟩
            · exact Or.inr ⟨a, ha, heq⟩
            · exact Or.inl ⟨a, ha, b, hb, hab, heq⟩
      · right
        refine dfs3ap_complete hA hcard hm rem mask cov2 psum xs sz (nxt + 1) ?_
        refine ⟨hm, by have := inv.hadd; omega, inv.hnodup, inv.hlen,
          fun y hy ↦ Nat.lt_succ_of_lt (inv.hlt y hy), inv.hsub, ?_, inv.hmask, inv.hcov2,
          inv.hpsum⟩
        intro y hy hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
        · exact inv.hcov_below y hy h
        · exact False.elim (hmem hy)

/-- Completeness of `existsCompleteThreeAPFreeBounded`: any complete `3`-AP-free subset of
`ZMod m` of size `≤ maxSz` is detected. -/
theorem existsCompleteThreeAPFreeBounded_of_exists {m maxSz : ℕ} (hm : 0 < m)
    {A : Finset (ZMod m)} (hA : CompleteThreeAPFree (A : Set (ZMod m)))
    (hcard : A.card ≤ maxSz) :
    existsCompleteThreeAPFreeBounded m maxSz = true := by
  obtain ⟨A', h0, hAcard, hA'⟩ := exists_zero_mem_of_completeThreeAPFree hA
  have hmax : maxSz ≠ 0 := by have := Finset.card_pos.mpr ⟨0, h0⟩; omega
  have hm0 : (m == 0 || maxSz == 0) = false := by simp [Nat.ne_of_gt hm, hmax]
  rw [existsCompleteThreeAPFreeBounded, hm0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine dfs3ap_complete hA' (hAcard ▸ hcard) hm (m - 1) 1 0 0 [0] 1 1 ?_
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  refine ⟨hm, by omega, by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact Nat.zero_lt_one
  · intro y hy; simp only [List.mem_singleton] at hy; subst hy
    exact Finset.mem_image.mpr ⟨0, h0, ZMod.val_zero⟩
  · intro y _ hlt; simp [Nat.lt_one_iff.mp hlt]
  · intro k; simp only [List.mem_singleton]
    have h1 : (1 : ℕ) = 1 <<< 0 := rfl
    rw [h1, testBit_one_shiftLeft, decide_eq_true_eq]
    exact ⟨Eq.symm, Eq.symm⟩
  · intro k; simp only [Nat.zero_testBit, Bool.false_eq_true, List.mem_singleton, false_iff,
      not_exists, not_and]; rintro a rfl b rfl hab; exact False.elim (hab rfl)
  · intro k; simp only [Nat.zero_testBit, Bool.false_eq_true, List.mem_singleton, false_iff,
      not_exists, not_and]; rintro a rfl b rfl hab; exact False.elim (hab rfl)

private theorem exact_le_20_check :
    (List.range' 1 20).all (fun m ↦
      !existsCompleteThreeAPFreeBounded m (smallModuliThreeAPCard m - 1)) = true := by
  decide

private theorem exact_2m1_9_check :
    !existsCompleteTwoMinusOneBounded 9 3 = true := by
  decide

private theorem tight_le_20_check :
    ([1, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16] : List ℕ).all (fun m ↦
      match tableTwoMinusOneList m with
      | none => false
      | some xs => decide ((xs.length - 1) ^ 2 < m)) = true := by
  decide

/-- For every `1 ≤ m ≤ 20`, the tabulated value `smallModuliThreeAPCard m` equals the exact
minimum complete `3`-AP-free cardinality `minCompleteThreeAPFreeCard (ZMod m)`. -/
theorem minCompleteThreeAPFreeCard_zmod_eq_of_le_20 {m : ℕ} (hm1 : 1 ≤ m) (hm20 : m ≤ 20) :
    minCompleteThreeAPFreeCard (ZMod m) = smallModuliThreeAPCard m := by
  have hm80 : m ≤ 80 := by omega
  have hupper : minCompleteThreeAPFreeCard (ZMod m) ≤ smallModuliThreeAPCard m := by
    rw [← smallModuliThreeAPSet_card hm1 hm80]
    exact minCompleteThreeAPFreeCard_le_of_completeThreeAPFree
      (smallModuliThreeAPSet_completeThreeAPFree hm1 hm80)
  have hlower : smallModuliThreeAPCard m ≤ minCompleteThreeAPFreeCard (ZMod m) := by
    have : NeZero m := ⟨by omega⟩
    refine le_minCompleteThreeAPFreeCard_of_forall fun A hA ↦ ?_
    by_contra hlt
    have hle : A.card ≤ smallModuliThreeAPCard m - 1 := by omega
    have hmem : m ∈ List.range' 1 20 := by rw [List.mem_range']; exact ⟨m - 1, by omega, by omega⟩
    have hfalse : existsCompleteThreeAPFreeBounded m (smallModuliThreeAPCard m - 1) = false := by
      simpa using (List.all_eq_true.mp exact_le_20_check) m hmem
    have htrue := existsCompleteThreeAPFreeBounded_of_exists (by omega) hA hle
    rw [hfalse] at htrue
    contradiction
  exact le_antisymm hupper hlower

/-- For every `1 ≤ m ≤ 20`, the tabulated value `smallModuliTwoMinusOneCard m` equals the exact
minimum complete `(2, -1)`-avoiding cardinality `minCompleteTwoMinusOneCard (ZMod m)`. -/
theorem minCompleteTwoMinusOneCard_zmod_eq_of_le_20 {m : ℕ} (hm1 : 1 ≤ m) (hm20 : m ≤ 20) :
    minCompleteTwoMinusOneCard (ZMod m) = smallModuliTwoMinusOneCard m := by
  have hm80 : m ≤ 80 := by omega
  by_cases himp : m ∈ impossibleTwoMinusOneModuli
  · have htop := minCompleteTwoMinusOneCard_zmod_eq_top_of_mem_impossible himp
    have hrow := (List.all_eq_true.mp checkRow80_all) m (mem_range'_one_80 hm1 hm80)
    simp only [checkRow80, Bool.and_eq_true] at hrow
    cases htab : tableTwoMinusOneList m with
    | none => rw [htop, smallModuliTwoMinusOneCard_def, htab]
    | some ys =>
      have hm_list : m ∈ impossibleModuliList := by
        rw [impossibleTwoMinusOneModuli_def] at himp; simpa [impossibleModuliList] using himp
      have hcon : impossibleModuliList.contains m = true := List.contains_iff_mem.mpr hm_list
      have h2 := hrow.2
      rw [htab, hcon] at h2
      simp at h2
  · obtain ⟨_, _, _, _, hupper⟩ := smallModuli_twoMinusOne_upper_of_mem hm1 hm80 himp
    by_cases hm9 : m = 9
    · subst hm9
      have hg9 : smallModuliTwoMinusOneCard 9 = (4 : ℕ∞) := by decide
      rw [hg9] at hupper ⊢
      refine le_antisymm hupper (le_minCompleteTwoMinusOneCard_of_forall fun A hA ↦ ?_)
      by_contra hlt
      have hle : A.card ≤ 3 := by
        have hlt' : A.card < 4 := Nat.cast_lt.mp (lt_of_not_ge hlt); omega
      have htrue := existsCompleteTwoMinusOneBounded_of_exists (by decide) hA hle
      have hfalse : existsCompleteTwoMinusOneBounded 9 3 = false := by
        simpa using exact_2m1_9_check
      rw [hfalse] at htrue
      contradiction
    · have hmem_list : m ∈ ([1, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16] : List ℕ) := by
        rw [impossibleTwoMinusOneModuli_def] at himp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at himp
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      cases htab : tableTwoMinusOneList m with
      | none =>
        have hrow := (List.all_eq_true.mp checkRow80_all) m (mem_range'_one_80 hm1 hm80)
        simp only [checkRow80, Bool.and_eq_true] at hrow
        have h2 := hrow.2
        rw [htab] at h2
        simp only [Bool.and_eq_true] at h2
        rw [impossibleTwoMinusOneModuli_def] at himp
        have : m ∈ impossibleModuliList := by simpa [impossibleModuliList] using h2.1
        exact absurd (by simpa [impossibleModuliList] using this) himp
      | some xs =>
        have htight : (xs.length - 1) ^ 2 < m := by
          have hall := (List.all_eq_true.mp tight_le_20_check) m hmem_list
          simpa [htab] using hall
        rw [smallModuliTwoMinusOneCard_def, htab]
        exact minCompleteTwoMinusOneCard_zmod_eq_of_sq_lt hm1 hm80 htab htight

/-- All `30` moduli `1 ≤ m ≤ 80` attaining `(g(m) - 1) ^ 2 < m`. -/
def tightTwoMinusOneModuli : Finset ℕ :=
  ([1, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 21, 26, 28, 50, 51, 52, 53, 54,
    55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 73] : List ℕ).toFinset

/-- Unfolding lemma for `tightTwoMinusOneModuli`. -/
theorem tightTwoMinusOneModuli_def :
    tightTwoMinusOneModuli = ([1, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 21, 26,
      28, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 73] :
        List ℕ).toFinset := by
  rfl

private theorem tight_all_check :
    ([1, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 21, 26, 28, 50, 51, 52, 53, 54,
      55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 73] : List ℕ).all (fun m ↦
        (1 ≤ m && m ≤ 80) && match tableTwoMinusOneList m with
        | none => false
        | some xs => decide ((xs.length - 1) ^ 2 < m)) = true := by
  decide

/-- For every counting-bound tight modulus `m ∈ tightTwoMinusOneModuli`, the tabulated
cardinality `smallModuliTwoMinusOneCard m` equals `minCompleteTwoMinusOneCard (ZMod m)`. -/
theorem minCompleteTwoMinusOneCard_zmod_eq_of_mem_tight {m : ℕ}
    (hm : m ∈ tightTwoMinusOneModuli) :
    minCompleteTwoMinusOneCard (ZMod m) = smallModuliTwoMinusOneCard m := by
  have hm_list : m ∈ ([1, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 21, 26, 28, 50,
      51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 73] : List ℕ) := by
    rw [tightTwoMinusOneModuli_def] at hm; simpa using hm
  have hchk := (List.all_eq_true.mp tight_all_check) m hm_list
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hm1, hm80⟩, htight⟩
  cases htab : tableTwoMinusOneList m with
  | none => rw [htab] at htight; simp at htight
  | some xs =>
    rw [htab] at htight; simp only [decide_eq_true_eq] at htight
    rw [smallModuliTwoMinusOneCard_def, htab]
    exact minCompleteTwoMinusOneCard_zmod_eq_of_sq_lt hm1 hm80 htab htight

/-! ### Non-vacuity and concrete small-modulus sanity checks -/

/-- Sanity check at `m = 7`: `a(3-AP, ZMod 7) = 3` and `a_{(2,-1)}(ZMod 7) = 3`. -/
theorem sanity_zmod7 :
    minCompleteThreeAPFreeCard (ZMod 7) = 3 ∧
      minCompleteTwoMinusOneCard (ZMod 7) = (3 : ℕ∞) := by
  refine ⟨?_, ?_⟩
  · have h : smallModuliThreeAPCard 7 = 3 := by decide
    exact h ▸ minCompleteThreeAPFreeCard_zmod_eq_of_le_20 (by decide) (by decide)
  · have h : smallModuliTwoMinusOneCard 7 = (3 : ℕ∞) := by decide
    exact h ▸ minCompleteTwoMinusOneCard_zmod_eq_of_le_20 (by decide) (by decide)

/-- Separation sanity check at `m = 6`: `a(3-AP, ZMod 6) = 4` while
`a_{(2,-1)}(ZMod 6) = ⊤`. -/
theorem sanity_zmod6 :
    minCompleteThreeAPFreeCard (ZMod 6) = 4 ∧
      minCompleteTwoMinusOneCard (ZMod 6) = ⊤ := by
  refine ⟨?_, minCompleteTwoMinusOneCard_zmod_eq_top_of_mem_impossible (by decide)⟩
  have h : smallModuliThreeAPCard 6 = 4 := by decide
  exact h ▸ minCompleteThreeAPFreeCard_zmod_eq_of_le_20 (by decide) (by decide)

/-- Tight counting-bound sanity check at `m = 73`: `a_{(2,-1)}(ZMod 73) = 9`. -/
theorem sanity_zmod73 : minCompleteTwoMinusOneCard (ZMod 73) = (9 : ℕ∞) := by
  have h73 : (73 : ℕ) ∈ tightTwoMinusOneModuli := by decide
  have hg73 : smallModuliTwoMinusOneCard 73 = (9 : ℕ∞) := by decide
  exact (minCompleteTwoMinusOneCard_zmod_eq_of_mem_tight h73).trans hg73

end Papers.arxiv_2606_30186
