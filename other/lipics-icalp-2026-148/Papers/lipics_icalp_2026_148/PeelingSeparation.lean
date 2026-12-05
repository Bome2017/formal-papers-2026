module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_148.ThresholdReductions
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peeling Lower Bounds and `ELDL_{1,1} \ (LDL ∪ Rect-DL)` Separation (Section 3, Lemma 27)

This module proves:

* **Peeling lower bounds** (`peeling_lower_bound_rectDL`, `peeling_lower_bound_ldl`): if every
  monochromatic rectangle of `f` has uniform measure at most `w > 0`, then every `Rect-DL` and
  every `LDL` computing `f` satisfies `1 ≤ (2 * L.size + 1) * √w`;
* **Lemma 27** (`blockEq_mem_eldl_one`, `blockEq_rectDL_lower_bound`, `blockEq_ldl_lower_bound`):
  the block-equality function `OR_m ∘ EQ_m` lies in `ELDL_{1,1}` of size `m`, while every
  `Rect-DL` or `LDL` computing it satisfies `2 ^ m ≤ m * (2 * L.size + 1) ^ 2`.
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Finset

section Lemma27

/-- Flattened form of `blockEqFn m b` on `(Fin m × Fin b → Bool) × (Fin m × Fin b → Bool)` so that
`IsLTF₂` and `IsELTF₂` apply directly. -/
@[expose] def blockEqFnFlat (m b : ℕ)
    (p : (Fin m × Fin b → Bool) × (Fin m × Fin b → Bool)) : Bool :=
  blockEqFn m b (Function.curry p.1, Function.curry p.2)

/-- Binary weighted sum of a `BitString n` lies in `[0, 2 ^ n)`. -/
private theorem bitVal_bounds (n : ℕ) (z : BitString n) :
    0 ≤ ∑ j : Fin n, (2 ^ j.1 : ℤ) * bitInt (z j) ∧
    ∑ j : Fin n, (2 ^ j.1 : ℤ) * bitInt (z j) < (2 ^ n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [Fin.sum_univ_castSucc]
    have hsub := ihk (fun j : Fin k => z j.castSucc)
    have hlast : (0 : ℤ) ≤ bitInt (z (Fin.last k)) ∧ bitInt (z (Fin.last k)) ≤ 1 :=
      ⟨bitInt_nonneg _, bitInt_le_one _⟩
    have h2k : (0 : ℤ) < 2 ^ k := by positivity
    rw [pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    constructor <;> nlinarith

/-- Binary weighted sum of a `BitString b` is injective. -/
theorem bitVal_inj {b : ℕ} :
    Function.Injective (fun x : BitString b => ∑ j : Fin b, (2 ^ j.1 : ℤ) * bitInt (x j)) := by
  induction b with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ b ih =>
    intro x y heq
    dsimp only at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_castSucc, Fin.val_last] at heq
    have hx := bitVal_bounds b (fun j : Fin b => x j.castSucc)
    have hy := bitVal_bounds b (fun j : Fin b => y j.castSucc)
    have hlast_eq : x (Fin.last b) = y (Fin.last b) := by
      cases hxl : x (Fin.last b) <;> cases hyl : y (Fin.last b)
      · rfl
      · simp only [hxl, hyl, bitInt_false, bitInt_true, mul_zero, mul_one, add_zero] at heq
        linarith
      · simp only [hxl, hyl, bitInt_false, bitInt_true, mul_zero, mul_one, add_zero] at heq
        linarith
      · rfl
    have hinit_sum : ∑ j : Fin b, (2 ^ j.1 : ℤ) * bitInt (x j.castSucc) =
        ∑ j : Fin b, (2 ^ j.1 : ℤ) * bitInt (y j.castSucc) := by
      rw [hlast_eq] at heq
      linarith
    have hinit := ih hinit_sum
    funext i
    refine Fin.lastCases hlast_eq (fun j => congrFun hinit j) i

/-- **Lemma 27 (upper bound)**: `OR_m ∘ EQ_b` (`blockEqFnFlat m b`) is computable by an
all-true-trigger `ELDL` of size `m`, alternation depth at most `1` (and exact depth `1`, first
output `true` whenever `m ≥ 1`). -/
theorem blockEq_mem_eldl_one (m b : ℕ) :
    ∃ L : DecisionList ((Fin m × Fin b → Bool) × (Fin m × Fin b → Bool)),
      L.UsesClass IsELTF₂ ∧ L.AllTriggersTrue ∧ L.Computes (blockEqFnFlat m b) ∧
      L.size = m ∧ L.altDepth ≤ 1 ∧ (1 ≤ m → L.altDepth = 1 ∧ L.firstOutput = true) := by
  let q (i : Fin m) (p : (Fin m × Fin b → Bool) × (Fin m × Fin b → Bool)) : Bool :=
    decide (Function.curry p.1 i = Function.curry p.2 i)
  let L : DecisionList ((Fin m × Fin b → Bool) × (Fin m × Fin b → Bool)) :=
    ⟨(List.finRange m).map fun i => ⟨q i, true, true⟩, false⟩
  have hout : ∀ e ∈ L.entries, e.output = true := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    rfl
  refine ⟨L, ?_, ?_, ?_, by simp [L, DecisionList.size_eq_length], ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    refine ⟨0,
      fun k => if k.1 = i then (2 ^ k.2.1 : ℤ) else 0,
      fun k => if k.1 = i then -(2 ^ k.2.1 : ℤ) else 0,
      fun p => ?_⟩
    have hsum1 : ∑ k : Fin m × Fin b,
        (if k.1 = i then (2 ^ k.2.1 : ℤ) else 0) * bitInt (p.1 k) =
        ∑ j : Fin b, (2 ^ j.1 : ℤ) * bitInt (p.1 (i, j)) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsum2 : ∑ k : Fin m × Fin b,
        (if k.1 = i then -(2 ^ k.2.1 : ℤ) else 0) * bitInt (p.2 k) =
        -∑ j : Fin b, (2 ^ j.1 : ℤ) * bitInt (p.2 (i, j)) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp [Finset.sum_neg_distrib]
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [zero_add, hsum1, hsum2]
    dsimp only [q]
    by_cases h : Function.curry p.1 i = Function.curry p.2 i
    · have h0 : ∑ j : Fin b, (2 ^ j.1 : ℤ) * bitInt (p.1 (i, j)) +
          -∑ j : Fin b, (2 ^ j.1 : ℤ) * bitInt (p.2 (i, j)) = 0 := by
        have hfun : ∀ j : Fin b, p.1 (i, j) = p.2 (i, j) := fun j => congrFun h j
        simp [hfun]
      rw [decide_eq_true h, decide_eq_true h0]
    · have hne : ∑ j : Fin b, (2 ^ j.1 : ℤ) * bitInt (p.1 (i, j)) +
          -∑ j : Fin b, (2 ^ j.1 : ℤ) * bitInt (p.2 (i, j)) ≠ 0 := by
        intro h0
        apply h
        have heq1 : (fun j : Fin b => p.1 (i, j)) = (fun j : Fin b => p.2 (i, j)) := by
          apply bitVal_inj
          dsimp only
          linarith
        exact heq1
      rw [decide_eq_false h, decide_eq_false hne]
  · intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    rfl
  · intro p
    dsimp only [blockEqFnFlat]
    rw [blockEqFn_eq]
    by_cases h : ∃ i : Fin m, Function.curry p.1 i = Function.curry p.2 i
    · obtain ⟨i, hi⟩ := h
      have hfire : ∃ e ∈ L.entries, e.query p = e.trigger :=
        ⟨⟨q i, true, true⟩, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
          by simp [q, hi]⟩
      rw [DecisionList.eval_eq_evalList, DecisionList.evalList_eq_of_const_output hout hfire,
        decide_eq_true ⟨i, hi⟩]
    · have hnone : ∀ e ∈ L.entries, e.query p ≠ e.trigger := by
        intro e he
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        simp only [q, ne_eq, decide_eq_true_eq]
        exact fun hi => h ⟨i, hi⟩
      rw [DecisionList.eval_eq_evalList, DecisionList.evalList_eq_default_of_not_firesAny hnone,
        decide_eq_false h]
  · have hmap : L.entries.map (·.output) = List.replicate m true := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp [L], fun c hc => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact hout e he
    rw [DecisionList.altDepth_eq, DecisionList.outputs_eq, hmap]
    cases m with
    | zero => simp [L, DecisionList.countAlternations_singleton]
    | succ m' =>
      rw [DecisionList.countAlternations_replicate_cons]
      simp [L, DecisionList.countAlternations_singleton]
  · intro hm
    obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hmap : L.entries.map (·.output) = List.replicate (m' + 1) true := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp [L, hm_eq], fun c hc => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact hout e he
    constructor
    · rw [DecisionList.altDepth_eq, DecisionList.outputs_eq, hmap,
        DecisionList.countAlternations_replicate_cons]
      simp [L, DecisionList.countAlternations_singleton]
    · let mkE (i : Fin m) : DecisionListEntry ((Fin m × Fin b → Bool) × (Fin m × Fin b → Bool)) :=
        ⟨q i, true, true⟩
      have hhd : (List.finRange m).map mkE =
          mkE ⟨0, hm⟩ :: ((List.finRange m').map fun j => mkE ⟨j.1 + 1, by omega⟩) := by
        apply List.ext_getElem
        · simp [hm_eq]
        · intro i hi1 hi2
          cases i with
          | zero => simp [mkE]
          | succ i => simp [mkE]
      change DecisionList.firstOutput ⟨(List.finRange m).map mkE, false⟩ = true
      rw [hhd, DecisionList.firstOutput_cons]

/-- 0-monochromatic rectangles of `OR_k ∘ EQ_b` have measure at most `4 ^ (-k)`. -/
theorem blockEq_zero_mono_rect_bound (k b : ℕ)
    (A B : Finset (Fin k → BitString b))
    (hmono : ∀ x ∈ A, ∀ y ∈ B, blockEqFn k b (x, y) = false) :
    4 ^ k * (A.card * B.card) ≤ (2 ^ (2 * b)) ^ k := by
  classical
  induction k with
  | zero =>
    have hA : A.card ≤ 1 := by
      calc A.card ≤ Fintype.card (Fin 0 → BitString b) := Finset.card_le_univ _
        _ = 1 := by simp
    have hB : B.card ≤ 1 := by
      calc B.card ≤ Fintype.card (Fin 0 → BitString b) := Finset.card_le_univ _
        _ = 1 := by simp
    simp only [pow_zero, one_mul]
    nlinarith
  | succ k ih =>
    let S : Finset (BitString b) := A.image (fun x => x 0)
    let T : Finset (BitString b) := B.image (fun y => y 0)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro a haS haT
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp haS
      obtain ⟨y, hyB, hy0⟩ := Finset.mem_image.mp haT
      have h0 := hmono x hxA y hyB
      rw [blockEqFn_eq, decide_eq_false_iff_not] at h0
      exact h0 ⟨0, hy0.symm⟩
    have hST_sum : S.card + T.card ≤ 2 ^ b := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (S ∪ T).card ≤ Fintype.card (BitString b) := Finset.card_le_univ _
        _ = 2 ^ b := by simp [Fintype.card_bool]
    have hST_prod : 4 * (S.card * T.card) ≤ 2 ^ (2 * b) := by
      have hsq : 4 * (S.card * T.card) ≤ (S.card + T.card) ^ 2 := by
        have : (S.card : ℤ) ^ 2 + (T.card : ℤ) ^ 2 - 2 * (S.card : ℤ) * (T.card : ℤ) =
            ((S.card : ℤ) - (T.card : ℤ)) ^ 2 := by ring
        have hnonneg : (0 : ℤ) ≤ ((S.card : ℤ) - (T.card : ℤ)) ^ 2 := sq_nonneg _
        zify
        linarith
      calc 4 * (S.card * T.card)
          ≤ (S.card + T.card) ^ 2 := hsq
        _ ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left hST_sum 2
        _ = 2 ^ (2 * b) := by rw [← pow_mul, mul_comm]
    let tailA (a : BitString b) : Finset (Fin k → BitString b) :=
      (A.filter fun x => x 0 = a).image (fun x => fun i : Fin k => x i.succ)
    let tailB (a : BitString b) : Finset (Fin k → BitString b) :=
      (B.filter fun y => y 0 = a).image (fun y => fun i : Fin k => y i.succ)
    have hcard_tailA : ∀ a, (tailA a).card = (A.filter fun x => x 0 = a).card := by
      intro a
      apply Finset.card_image_of_injOn
      intro x₁ hx₁ x₂ hx₂ heq
      funext i
      refine Fin.cases ?_ (fun j => congrFun heq j) i
      exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
    have hcard_tailB : ∀ a, (tailB a).card = (B.filter fun y => y 0 = a).card := by
      intro a
      apply Finset.card_image_of_injOn
      intro y₁ hy₁ y₂ hy₂ heq
      funext i
      refine Fin.cases ?_ (fun j => congrFun heq j) i
      exact (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
    have hsumA : A.card = ∑ a ∈ S, (tailA a).card := by
      simp_rw [hcard_tailA]
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_image]
        exact ⟨fun hx => ⟨x 0, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsumB : B.card = ∑ a ∈ T, (tailB a).card := by
      simp_rw [hcard_tailB]
      rw [← Finset.card_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_image]
        exact ⟨fun hy => ⟨y 0, ⟨y, hy, rfl⟩, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpair : ∀ a ∈ S, ∀ c ∈ T,
        4 ^ k * ((tailA a).card * (tailB c).card) ≤ (2 ^ (2 * b)) ^ k := by
      intro a _ c _
      apply ih
      intro x' hx' y' hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      have h0 := hmono x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      rw [blockEqFn_eq, decide_eq_false_iff_not] at h0
      rw [blockEqFn_eq, decide_eq_false_iff_not]
      rintro ⟨i, hi⟩
      exact h0 ⟨i.succ, hi⟩
    calc 4 ^ (k + 1) * (A.card * B.card)
        = 4 * (∑ a ∈ S, ∑ c ∈ T, 4 ^ k * ((tailA a).card * (tailB c).card)) := by
          rw [hsumA, hsumB]
          simp_rw [Finset.sum_mul, Finset.mul_sum, pow_succ]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
      _ ≤ 4 * (∑ _a ∈ S, ∑ _c ∈ T, (2 ^ (2 * b)) ^ k) :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun a ha =>
            Finset.sum_le_sum fun c hc => hpair a ha c hc)
      _ = (4 * (S.card * T.card)) * (2 ^ (2 * b)) ^ k := by
          simp [Finset.sum_const]; ring
      _ ≤ 2 ^ (2 * b) * (2 ^ (2 * b)) ^ k := Nat.mul_le_mul_right _ hST_prod
      _ = (2 ^ (2 * b)) ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- 1-monochromatic rectangles of `OR_m ∘ EQ_b` have measure at most `m / 2 ^ b`. -/
theorem blockEq_one_mono_rect_bound (m b : ℕ)
    (A B : Finset (Fin m → BitString b))
    (hmono : ∀ x ∈ A, ∀ y ∈ B, blockEqFn m b (x, y) = true) :
    2 ^ b * (A.card * B.card) ≤ m * (2 ^ (m * b)) ^ 2 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hB_sub : B ⊆ Finset.univ.biUnion fun i : Fin m =>
        Finset.univ.filter fun y : Fin m → BitString b => y i = x₀ i := by
      intro y hy
      have h1 := hmono x₀ hx₀ y hy
      rw [blockEqFn_eq, decide_eq_true_eq] at h1
      obtain ⟨i, hi⟩ := h1
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hi.symm⟩⟩
    have hslice : ∀ i : Fin m,
        2 ^ b * (Finset.univ.filter fun y : Fin m → BitString b => y i = x₀ i).card =
          2 ^ (m * b) := by
      intro i
      let slice := Finset.univ.filter fun y : Fin m → BitString b => y i = x₀ i
      let φ : BitString b × slice → (Fin m → BitString b) :=
        fun ⟨z, y⟩ => Function.update y.1 i z
      have hbij : Function.Bijective φ := by
        constructor
        · rintro ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ heq
          have hz : z₁ = z₂ := by
            have := congrFun heq i
            simpa [φ] using this
          subst hz
          have hy : y₁ = y₂ := by
            apply Subtype.ext
            funext j
            by_cases hj : j = i
            · subst hj
              exact (Finset.mem_filter.mp y₁.2).2.trans (Finset.mem_filter.mp y₂.2).2.symm
            · have := congrFun heq j
              simpa [φ, Function.update_of_ne hj] using this
          rw [hy]
        · intro y
          refine ⟨⟨y i, ⟨Function.update y i (x₀ i),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩⟩, ?_⟩
          funext j
          by_cases hj : j = i
          · subst hj; simp [φ]
          · simp [φ, Function.update_of_ne hj]
      have hcard := Fintype.card_of_bijective hbij
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at hcard
      rw [← pow_mul, mul_comm b m] at hcard
      exact hcard
    have hB_le : 2 ^ b * B.card ≤ m * 2 ^ (m * b) := by
      calc 2 ^ b * B.card
          ≤ 2 ^ b * (Finset.univ.biUnion fun i : Fin m =>
              Finset.univ.filter fun y : Fin m → BitString b => y i = x₀ i).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hB_sub)
        _ ≤ 2 ^ b * ∑ i : Fin m,
              (Finset.univ.filter fun y : Fin m → BitString b => y i = x₀ i).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ i : Fin m,
              2 ^ b * (Finset.univ.filter fun y : Fin m → BitString b => y i = x₀ i).card :=
            Finset.mul_sum ..
        _ = ∑ _i : Fin m, 2 ^ (m * b) := Finset.sum_congr rfl fun i _ => hslice i
        _ = m * 2 ^ (m * b) := by simp
    have hA_le : A.card ≤ 2 ^ (m * b) := by
      calc A.card ≤ Fintype.card (Fin m → BitString b) := Finset.card_le_univ _
        _ = 2 ^ (m * b) := by
          simp [Fintype.card_bool, ← pow_mul, mul_comm]
    calc 2 ^ b * (A.card * B.card)
        = A.card * (2 ^ b * B.card) := by ring
      _ ≤ 2 ^ (m * b) * (m * 2 ^ (m * b)) := Nat.mul_le_mul hA_le hB_le
      _ = m * (2 ^ (m * b)) ^ 2 := by ring

/-- Unified monochromatic rectangle bound for `OR_m ∘ EQ_m` (`m ≥ 1`): every monochromatic
rectangle has uniform measure at most `m / 2 ^ m`. -/
theorem blockEq_mono_rect_bound {m : ℕ} (hm : 1 ≤ m)
    (A B : Finset (Fin m → BitString m)) (c : Bool)
    (hmono : ∀ x ∈ A, ∀ y ∈ B, blockEqFn m m (x, y) = c) :
    2 ^ m * (A.card * B.card) ≤ m * (2 ^ (m * m)) ^ 2 := by
  cases c
  · have h0 := blockEq_zero_mono_rect_bound m m A B hmono
    have hpow : (2 ^ (2 * m)) ^ m = (2 ^ (m * m)) ^ 2 := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hle : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
    calc 2 ^ m * (A.card * B.card)
        ≤ 4 ^ m * (A.card * B.card) := Nat.mul_le_mul_right _ hle
      _ ≤ (2 ^ (2 * m)) ^ m := h0
      _ = (2 ^ (m * m)) ^ 2 := hpow
      _ ≤ m * (2 ^ (m * m)) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  · exact blockEq_one_mono_rect_bound m m A B hmono

/-- Peeling lower bound for `Rect-DL` [3]: if every monochromatic rectangle of `f : X × Y → Bool`
has uniform measure at most `w > 0`, then every `Rect-DL` computing `f` satisfies
`1 ≤ (2 * L.size + 1) * √w`. -/
theorem peeling_lower_bound_rectDL {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    {f : X × Y → Bool} {w : ℝ} (hw : 0 < w)
    (hmono : ∀ (A : Finset X) (B : Finset Y) (c : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f (x, y) = c) →
      (A.card : ℝ) * (B.card : ℝ) ≤ w * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
    (L : DecisionList (X × Y)) (hRect : L.UsesClass IsRect) (hcomp : L.Computes f) :
    1 ≤ ((2 * L.size + 1 : ℕ) : ℝ) * Real.sqrt w := by
  classical
  obtain ⟨L', hL'R, hL'tr, hL'comp, hL'sz, _, _⟩ := normalize_triggers_rect L hRect
  have hcomp' : L'.Computes f := fun p => (hL'comp p).trans (hcomp p)
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := by positivity
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by positivity
  -- Inductively peel off each entry of `L'`, losing at most `√w` from `|X'|/|X| + |Y'|/|Y|`.
  have hpeel : ∀ (k : ℕ), k ≤ L'.entries.length →
      ∃ (X' : Finset X) (Y' : Finset Y),
        (∀ i : Fin L'.entries.length, i.1 < k →
          ∀ x ∈ X', ∀ y ∈ Y', (L'.entries.get i).query (x, y) ≠ (L'.entries.get i).trigger) ∧
        (2 : ℝ) - (k : ℝ) * Real.sqrt w ≤
          (X'.card : ℝ) / (Fintype.card X : ℝ) + (Y'.card : ℝ) / (Fintype.card Y : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Finset.univ, Finset.univ, fun _ hi => absurd hi (Nat.not_lt_zero _), ?_⟩
      rw [Finset.card_univ, Finset.card_univ, div_self (ne_of_gt hXpos), div_self (ne_of_gt hYpos)]
      norm_num
    | succ k ih =>
      intro hk
      obtain ⟨X', Y', hprev, hpot⟩ := ih (Nat.le_of_succ_le hk)
      let e := L'.entries.get ⟨k, hk⟩
      obtain ⟨Aset, Bset, hAB⟩ := hL'R e (List.get_mem _ ⟨k, hk⟩)
      have hetr : e.trigger = true := hL'tr e (List.get_mem _ ⟨k, hk⟩)
      let A' : Finset X := X'.filter fun x => x ∈ Aset
      let B' : Finset Y := Y'.filter fun y => y ∈ Bset
      have hAB_mono : ∀ x ∈ A', ∀ y ∈ B', f (x, y) = e.output := by
        intro x hx y hy
        have hxX := (Finset.mem_filter.mp hx).1
        have hxA := (Finset.mem_filter.mp hx).2
        have hyY := (Finset.mem_filter.mp hy).1
        have hyB := (Finset.mem_filter.mp hy).2
        have hcov : L'.CoversAt ⟨k, hk⟩ (x, y) := by
          refine ⟨?_, fun j hj => hprev j hj x hxX y hyY⟩
          change e.query (x, y) = e.trigger
          rw [hetr]
          exact (hAB (x, y)).mpr ⟨hxA, hyB⟩
        rw [← hcomp' (x, y), L'.eval_eq_output_of_coversAt hcov]
      have hprod := hmono A' B' e.output hAB_mono
      have hside : (A'.card : ℝ) / (Fintype.card X : ℝ) ≤ Real.sqrt w ∨
          (B'.card : ℝ) / (Fintype.card Y : ℝ) ≤ Real.sqrt w := by
        by_contra hnot
        push Not at hnot
        have hmul : Real.sqrt w * Real.sqrt w <
            ((A'.card : ℝ) / (Fintype.card X : ℝ)) * ((B'.card : ℝ) / (Fintype.card Y : ℝ)) :=
          mul_lt_mul'' hnot.1 hnot.2 (Real.sqrt_nonneg w) (Real.sqrt_nonneg w)
        rw [Real.mul_self_sqrt (le_of_lt hw)] at hmul
        have hle : ((A'.card : ℝ) / (Fintype.card X : ℝ)) *
            ((B'.card : ℝ) / (Fintype.card Y : ℝ)) ≤ w := by
          rw [div_mul_div_comm, div_le_iff₀ (mul_pos hXpos hYpos)]
          linarith
        linarith
      rcases hside with hA_le | hB_le
      · refine ⟨X' \ A', Y', ?_, ?_⟩
        · intro i hi x hx y hy
          have hxX := (Finset.mem_sdiff.mp hx).1
          have hxA := (Finset.mem_sdiff.mp hx).2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hprev i hlt x hxX y hy
          · change e.query (x, y) ≠ e.trigger
            rw [hetr, ne_eq, hAB (x, y)]
            intro hmem
            exact hxA (Finset.mem_filter.mpr ⟨hxX, hmem.1⟩)
        · have hsub : A' ⊆ X' := Finset.filter_subset _ _
          have hcard_sdiff : ((X' \ A').card : ℝ) = (X'.card : ℝ) - (A'.card : ℝ) := by
            have := Finset.card_sdiff_add_card_eq_card hsub
            have hcast : ((X' \ A').card : ℝ) + (A'.card : ℝ) = (X'.card : ℝ) := by
              exact_mod_cast this
            linarith
          rw [hcard_sdiff, sub_div, Nat.cast_succ]
          linarith
      · refine ⟨X', Y' \ B', ?_, ?_⟩
        · intro i hi x hx y hy
          have hyY := (Finset.mem_sdiff.mp hy).1
          have hyB := (Finset.mem_sdiff.mp hy).2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hprev i hlt x hx y hyY
          · change e.query (x, y) ≠ e.trigger
            rw [hetr, ne_eq, hAB (x, y)]
            intro hmem
            exact hyB (Finset.mem_filter.mpr ⟨hyY, hmem.2⟩)
        · have hsub : B' ⊆ Y' := Finset.filter_subset _ _
          have hcard_sdiff : ((Y' \ B').card : ℝ) = (Y'.card : ℝ) - (B'.card : ℝ) := by
            have := Finset.card_sdiff_add_card_eq_card hsub
            have hcast : ((Y' \ B').card : ℝ) + (B'.card : ℝ) = (Y'.card : ℝ) := by
              exact_mod_cast this
            linarith
          rw [hcard_sdiff, sub_div, Nat.cast_succ]
          linarith
  obtain ⟨Xf, Yf, hnone, hpot⟩ := hpeel L'.entries.length (le_refl _)
  have hf_mono : ∀ x ∈ Xf, ∀ y ∈ Yf, f (x, y) = L'.default := by
    intro x hx y hy
    rw [← hcomp' (x, y), DecisionList.eval_eq_evalList]
    apply DecisionList.evalList_eq_default_of_not_firesAny
    intro e he
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
    rw [← hi]
    exact hnone i i.2 x hx y hy
  have hprod := hmono Xf Yf L'.default hf_mono
  have hXle1 : (Xf.card : ℝ) / (Fintype.card X : ℝ) ≤ 1 := by
    rw [div_le_one hXpos]
    exact_mod_cast Finset.card_le_univ Xf
  have hYle1 : (Yf.card : ℝ) / (Fintype.card Y : ℝ) ≤ 1 := by
    rw [div_le_one hYpos]
    exact_mod_cast Finset.card_le_univ Yf
  have hsum_le : (Xf.card : ℝ) / (Fintype.card X : ℝ) + (Yf.card : ℝ) / (Fintype.card Y : ℝ) ≤
      1 + Real.sqrt w := by
    by_cases hX : (Xf.card : ℝ) / (Fintype.card X : ℝ) ≤ Real.sqrt w
    · linarith
    · push Not at hX
      have hY : (Yf.card : ℝ) / (Fintype.card Y : ℝ) ≤ Real.sqrt w := by
        by_contra hYn
        push Not at hYn
        have hmul : Real.sqrt w * Real.sqrt w <
            ((Xf.card : ℝ) / (Fintype.card X : ℝ)) * ((Yf.card : ℝ) / (Fintype.card Y : ℝ)) :=
          mul_lt_mul'' hX hYn (Real.sqrt_nonneg w) (Real.sqrt_nonneg w)
        rw [Real.mul_self_sqrt (le_of_lt hw)] at hmul
        have hle : ((Xf.card : ℝ) / (Fintype.card X : ℝ)) *
            ((Yf.card : ℝ) / (Fintype.card Y : ℝ)) ≤ w := by
          rw [div_mul_div_comm, div_le_iff₀ (mul_pos hXpos hYpos)]
          linarith
        linarith
      linarith
  have hsz_cast : (L'.entries.length : ℝ) ≤ (2 * L.size : ℝ) := by exact_mod_cast hL'sz
  have hsqrt_nonneg : 0 ≤ Real.sqrt w := Real.sqrt_nonneg w
  have hmul_le : (L'.entries.length : ℝ) * Real.sqrt w ≤ (2 * L.size : ℝ) * Real.sqrt w :=
    mul_le_mul_of_nonneg_right hsz_cast hsqrt_nonneg
  push_cast
  linarith

/-- Peeling lower bound for `LDL` [3]: if every monochromatic rectangle of
`f : (ι₁ → Bool) × (ι₂ → Bool) → Bool` has uniform measure at most `w > 0`, then every `LDL`
computing `f` satisfies `1 ≤ (2 * L.size + 1) * √w`. -/
theorem peeling_lower_bound_ldl {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : (ι₁ → Bool) × (ι₂ → Bool) → Bool} {w : ℝ} (hw : 0 < w)
    (hmono : ∀ (A : Finset (ι₁ → Bool)) (B : Finset (ι₂ → Bool)) (c : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f (x, y) = c) →
      (A.card : ℝ) * (B.card : ℝ) ≤
        w * (2 ^ Fintype.card ι₁ : ℝ) * (2 ^ Fintype.card ι₂ : ℝ))
    (L : DecisionList ((ι₁ → Bool) × (ι₂ → Bool))) (hLTF : L.UsesClass IsLTF₂)
    (hcomp : L.Computes f) :
    1 ≤ ((2 * L.size + 1 : ℕ) : ℝ) * Real.sqrt w := by
  classical
  obtain ⟨L', hL'C, hL'tr, hL'comp, hL'sz, _, _⟩ := normalize_triggers_ltf₂ L hLTF
  have hcomp' : L'.Computes f := fun p => (hL'comp p).trans (hcomp p)
  let N₁ : ℝ := (2 ^ Fintype.card ι₁ : ℝ)
  let N₂ : ℝ := (2 ^ Fintype.card ι₂ : ℝ)
  have hN1eq : (Fintype.card (ι₁ → Bool) : ℝ) = N₁ := by
    simp [N₁, Fintype.card_bool]
  have hN2eq : (Fintype.card (ι₂ → Bool) : ℝ) = N₂ := by
    simp [N₂, Fintype.card_bool]
  have hN1pos : 0 < N₁ := by dsimp [N₁]; positivity
  have hN2pos : 0 < N₂ := by dsimp [N₂]; positivity
  -- Peel each `LTF₂` query losing at most `2 * √w` from `|X'|/N₁ + |Y'|/N₂`.
  have hpeel : ∀ (k : ℕ), k ≤ L'.entries.length →
      ∃ (X' : Finset (ι₁ → Bool)) (Y' : Finset (ι₂ → Bool)),
        (∀ i : Fin L'.entries.length, i.1 < k →
          ∀ x ∈ X', ∀ y ∈ Y', (L'.entries.get i).query (x, y) ≠ (L'.entries.get i).trigger) ∧
        (2 : ℝ) - (2 * k : ℝ) * Real.sqrt w ≤ (X'.card : ℝ) / N₁ + (Y'.card : ℝ) / N₂ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Finset.univ, Finset.univ, fun _ hi => absurd hi (Nat.not_lt_zero _), ?_⟩
      rw [Finset.card_univ, Finset.card_univ, hN1eq, hN2eq,
        div_self (ne_of_gt hN1pos), div_self (ne_of_gt hN2pos)]
      norm_num
    | succ k ih =>
      intro hk
      obtain ⟨X', Y', hprev, hpot⟩ := ih (Nat.le_of_succ_le hk)
      let e := L'.entries.get ⟨k, hk⟩
      obtain ⟨w₀, u, v, hqe⟩ := hL'C e (List.get_mem _ ⟨k, hk⟩)
      have hetr : e.trigger = true := hL'tr e (List.get_mem _ ⟨k, hk⟩)
      let U (x : ι₁ → Bool) : ℤ := ∑ i : ι₁, u i * bitInt (x i)
      let V (y : ι₂ → Bool) : ℤ := ∑ j : ι₂, v j * bitInt (y j)
      by_cases hXsmall : (X'.card : ℝ) / N₁ ≤ Real.sqrt w
      · -- Drop all of `X'`, losing at most `√w ≤ 2 * √w`.
        refine ⟨∅, Y', ?_, ?_⟩
        · intro _ _ x hx; exact absurd hx (Finset.notMem_empty x)
        · simp only [Finset.card_empty, Nat.cast_zero, zero_div, zero_add, Nat.cast_succ]
          have hsq := Real.sqrt_nonneg w
          linarith
      · push Not at hXsmall
        have hXne : X'.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty] at hXsmall
          simp only [Finset.card_empty, Nat.cast_zero, zero_div] at hXsmall
          linarith [Real.sqrt_nonneg w]
        let Uvals : Finset ℤ := X'.image U
        let heavy : Finset ℤ :=
          Uvals.filter fun t => Real.sqrt w < ((X'.filter fun x => t ≤ U x).card : ℝ) / N₁
        have hheavy_ne : heavy.Nonempty := by
          obtain ⟨tMin, htMin_mem, htMin_le⟩ := Finset.exists_min_image X' U hXne
          refine ⟨U tMin, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem U htMin_mem, ?_⟩⟩
          have hall : X'.filter (fun x => U tMin ≤ U x) = X' := by
            ext x
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            exact fun hx => htMin_le x hx
          rwa [hall]
        let tStar : ℤ := heavy.max' hheavy_ne
        have htStar_mem : tStar ∈ heavy := Finset.max'_mem heavy hheavy_ne
        have htStar_heavy :
            Real.sqrt w < ((X'.filter fun x => tStar ≤ U x).card : ℝ) / N₁ :=
          (Finset.mem_filter.mp htStar_mem).2
        let Xgt : Finset (ι₁ → Bool) := X'.filter fun x => tStar < U x
        let Xge : Finset (ι₁ → Bool) := X'.filter fun x => tStar ≤ U x
        let Bbad : Finset (ι₂ → Bool) := Y'.filter fun y => 0 < w₀ + tStar + V y
        have hXgt_le : (Xgt.card : ℝ) / N₁ ≤ Real.sqrt w := by
          rcases Xgt.eq_empty_or_nonempty with hE | hNE
          · rw [hE]; simp [Real.sqrt_nonneg w]
          · obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := Finset.exists_min_image Xgt U hNE
            have hx₁_X' : x₁ ∈ X' := (Finset.mem_filter.mp hx₁_mem).1
            have hx₁_gt : tStar < U x₁ := (Finset.mem_filter.mp hx₁_mem).2
            have hEq : X'.filter (fun x => U x₁ ≤ U x) = Xgt := by
              ext x
              simp only [Xgt, Finset.mem_filter]
              constructor
              · rintro ⟨hx, hle⟩; exact ⟨hx, lt_of_lt_of_le hx₁_gt hle⟩
              · rintro ⟨hx, hgt⟩; exact ⟨hx, hx₁_min x (Finset.mem_filter.mpr ⟨hx, hgt⟩)⟩
            by_contra hgt_w
            push Not at hgt_w
            have hmem_h : U x₁ ∈ heavy := Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem U hx₁_X', by rwa [hEq]⟩
            have hle_max : U x₁ ≤ tStar := Finset.le_max' heavy (U x₁) hmem_h
            omega
        have hBbad_le : (Bbad.card : ℝ) / N₂ ≤ Real.sqrt w := by
          have hAB_mono : ∀ x ∈ Xge, ∀ y ∈ Bbad, f (x, y) = e.output := by
            intro x hx y hy
            have hxX := (Finset.mem_filter.mp hx).1
            have hxt := (Finset.mem_filter.mp hx).2
            have hyY := (Finset.mem_filter.mp hy).1
            have hyV := (Finset.mem_filter.mp hy).2
            have hcov : L'.CoversAt ⟨k, hk⟩ (x, y) := by
              refine ⟨?_, fun j hj => hprev j hj x hxX y hyY⟩
              change e.query (x, y) = e.trigger
              rw [hetr, hqe (x, y), sgnInt_def, decide_eq_true_eq]
              dsimp only [U, V] at hxt hyV ⊢
              omega
            rw [← hcomp' (x, y), L'.eval_eq_output_of_coversAt hcov]
          have hprod := hmono Xge Bbad e.output hAB_mono
          by_contra hgt_w
          push Not at hgt_w
          have hmul : Real.sqrt w * Real.sqrt w <
              ((Xge.card : ℝ) / N₁) * ((Bbad.card : ℝ) / N₂) :=
            mul_lt_mul'' htStar_heavy hgt_w (Real.sqrt_nonneg w) (Real.sqrt_nonneg w)
          rw [Real.mul_self_sqrt (le_of_lt hw)] at hmul
          have hle : ((Xge.card : ℝ) / N₁) * ((Bbad.card : ℝ) / N₂) ≤ w := by
            rw [div_mul_div_comm, div_le_iff₀ (mul_pos hN1pos hN2pos)]
            dsimp only [N₁, N₂] at hprod ⊢
            linarith
          linarith
        refine ⟨X' \ Xgt, Y' \ Bbad, ?_, ?_⟩
        · intro i hi x hx y hy
          have hxX := (Finset.mem_sdiff.mp hx).1
          have hxNot := (Finset.mem_sdiff.mp hx).2
          have hyY := (Finset.mem_sdiff.mp hy).1
          have hyNot := (Finset.mem_sdiff.mp hy).2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hprev i hlt x hxX y hyY
          · change e.query (x, y) ≠ e.trigger
            rw [hetr, hqe (x, y), sgnInt_def, ne_eq, decide_eq_true_eq]
            have hUx : U x ≤ tStar := by
              by_contra hgt
              exact hxNot (Finset.mem_filter.mpr ⟨hxX, not_le.mp hgt⟩)
            have hVy : w₀ + tStar + V y ≤ 0 := by
              by_contra hpos
              exact hyNot (Finset.mem_filter.mpr ⟨hyY, not_le.mp hpos⟩)
            dsimp only [U, V] at hUx hVy ⊢
            omega
        · have hXdiff : ((X' \ Xgt).card : ℝ) = (X'.card : ℝ) - (Xgt.card : ℝ) := by
            have := Finset.card_sdiff_add_card_eq_card
              (Finset.filter_subset (fun x => tStar < U x) X')
            have hc : ((X' \ Xgt).card : ℝ) + (Xgt.card : ℝ) = (X'.card : ℝ) := by
              exact_mod_cast this
            linarith
          have hYdiff : ((Y' \ Bbad).card : ℝ) = (Y'.card : ℝ) - (Bbad.card : ℝ) := by
            have := Finset.card_sdiff_add_card_eq_card
              (Finset.filter_subset (fun y => 0 < w₀ + tStar + V y) Y')
            have hc : ((Y' \ Bbad).card : ℝ) + (Bbad.card : ℝ) = (Y'.card : ℝ) := by
              exact_mod_cast this
            linarith
          rw [hXdiff, hYdiff, sub_div, sub_div, Nat.cast_succ]
          linarith
  obtain ⟨Xf, Yf, hnone, hpot⟩ := hpeel L'.entries.length (le_refl _)
  have hf_mono : ∀ x ∈ Xf, ∀ y ∈ Yf, f (x, y) = L'.default := by
    intro x hx y hy
    rw [← hcomp' (x, y), DecisionList.eval_eq_evalList]
    apply DecisionList.evalList_eq_default_of_not_firesAny
    intro e he
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
    rw [← hi]
    exact hnone i i.2 x hx y hy
  have hprod := hmono Xf Yf L'.default hf_mono
  have hXle1 : (Xf.card : ℝ) / N₁ ≤ 1 := by
    rw [div_le_one hN1pos, ← hN1eq]
    exact_mod_cast Finset.card_le_univ Xf
  have hYle1 : (Yf.card : ℝ) / N₂ ≤ 1 := by
    rw [div_le_one hN2pos, ← hN2eq]
    exact_mod_cast Finset.card_le_univ Yf
  have hsum_le : (Xf.card : ℝ) / N₁ + (Yf.card : ℝ) / N₂ ≤ 1 + Real.sqrt w := by
    by_cases hX : (Xf.card : ℝ) / N₁ ≤ Real.sqrt w
    · linarith
    · push Not at hX
      have hY : (Yf.card : ℝ) / N₂ ≤ Real.sqrt w := by
        by_contra hYn
        push Not at hYn
        have hmul : Real.sqrt w * Real.sqrt w < ((Xf.card : ℝ) / N₁) * ((Yf.card : ℝ) / N₂) :=
          mul_lt_mul'' hX hYn (Real.sqrt_nonneg w) (Real.sqrt_nonneg w)
        rw [Real.mul_self_sqrt (le_of_lt hw)] at hmul
        have hle : ((Xf.card : ℝ) / N₁) * ((Yf.card : ℝ) / N₂) ≤ w := by
          rw [div_mul_div_comm, div_le_iff₀ (mul_pos hN1pos hN2pos)]
          dsimp only [N₁, N₂] at hprod ⊢
          linarith
        linarith
      linarith
  have hsz_eq : (L'.entries.length : ℝ) = (L.size : ℝ) := by exact_mod_cast hL'sz
  rw [hsz_eq] at hpot
  push_cast
  linarith

/-- **Lemma 27 (`Rect-DL` lower bound)**: Every `Rect-DL` computing `OR_m ∘ EQ_m` (`m ≥ 1`)
satisfies `2 ^ m ≤ m * (2 * L.size + 1) ^ 2` (i.e., size `Ω(√(2^m / m))`). -/
theorem blockEq_rectDL_lower_bound {m : ℕ} (hm : 1 ≤ m)
    (L : DecisionList ((Fin m → BitString m) × (Fin m → BitString m)))
    (hRect : L.UsesClass IsRect) (hcomp : L.Computes (blockEqFn m m)) :
    2 ^ m ≤ m * (2 * L.size + 1) ^ 2 := by
  have hw : (0 : ℝ) < (m : ℝ) / (2 ^ m : ℝ) := by positivity
  have hcard : Fintype.card (Fin m → BitString m) = 2 ^ (m * m) := by
    simp [Fintype.card_bool, ← pow_mul]
  have hpeel := peeling_lower_bound_rectDL hw (fun A B c hmono => ?_) L hRect hcomp
  · have hsq : (1 : ℝ) ≤
        (((2 * L.size + 1 : ℕ) : ℝ) * Real.sqrt ((m : ℝ) / (2 ^ m : ℝ))) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt (le_of_lt hw)] at hsq
    have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    rw [mul_div_assoc', le_div_iff₀ h2pos] at hsq
    have hcast : ((2 ^ m : ℕ) : ℝ) ≤ ((m * (2 * L.size + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast at hsq ⊢; linarith
    exact_mod_cast hcast
  · have hnat := blockEq_mono_rect_bound hm A B c hmono
    have hR : (2 ^ m : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) ≤
        (m : ℝ) * ((2 ^ (m * m) : ℝ) * (2 ^ (m * m) : ℝ)) := by
      have : ((2 ^ m * (A.card * B.card) : ℕ) : ℝ) ≤ ((m * (2 ^ (m * m)) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this
      linarith
    have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    rw [hcard]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h2pos]
    linarith

/-- **Lemma 27 (`LDL` lower bound)**: Every `LDL` computing `OR_m ∘ EQ_m` (`blockEqFnFlat m m`,
`m ≥ 1`) satisfies `2 ^ m ≤ m * (2 * L.size + 1) ^ 2` (i.e., size `Ω(√(2^m / m))`). -/
theorem blockEq_ldl_lower_bound {m : ℕ} (hm : 1 ≤ m)
    (L : DecisionList ((Fin m × Fin m → Bool) × (Fin m × Fin m → Bool)))
    (hLTF : L.UsesClass IsLTF₂) (hcomp : L.Computes (blockEqFnFlat m m)) :
    2 ^ m ≤ m * (2 * L.size + 1) ^ 2 := by
  classical
  have hw : (0 : ℝ) < (m : ℝ) / (2 ^ m : ℝ) := by positivity
  have hcard : Fintype.card (Fin m × Fin m) = m * m := by
    simp [Fintype.card_prod]
  have hpeel := peeling_lower_bound_ldl hw (fun A B c hmono => ?_) L hLTF hcomp
  · have hsq : (1 : ℝ) ≤
        (((2 * L.size + 1 : ℕ) : ℝ) * Real.sqrt ((m : ℝ) / (2 ^ m : ℝ))) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt (le_of_lt hw)] at hsq
    have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    rw [mul_div_assoc', le_div_iff₀ h2pos] at hsq
    have hcast : ((2 ^ m : ℕ) : ℝ) ≤ ((m * (2 * L.size + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast at hsq ⊢; linarith
    exact_mod_cast hcast
  · let A' : Finset (Fin m → BitString m) := A.image Function.curry
    let B' : Finset (Fin m → BitString m) := B.image Function.curry
    have hAcard : A'.card = A.card := Finset.card_image_of_injective A Function.curry_injective
    have hBcard : B'.card = B.card := Finset.card_image_of_injective B Function.curry_injective
    have hmono' : ∀ x ∈ A', ∀ y ∈ B', blockEqFn m m (x, y) = c := by
      intro x hx y hy
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
      exact hmono x₀ hx₀ y₀ hy₀
    have hnat := blockEq_mono_rect_bound hm A' B' c hmono'
    rw [hAcard, hBcard] at hnat
    have hR : (2 ^ m : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) ≤
        (m : ℝ) * ((2 ^ (m * m) : ℝ) * (2 ^ (m * m) : ℝ)) := by
      have : ((2 ^ m * (A.card * B.card) : ℕ) : ℝ) ≤ ((m * (2 ^ (m * m)) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this
      linarith
    have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    rw [hcard]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h2pos]
    linarith

end Lemma27

end Papers.lipics_icalp_2026_148
