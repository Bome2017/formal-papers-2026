module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty and Anna Gal, "Nearly
   Tight Bounds on the Block Number of Boolean Functions in Terms of Sensitivity",
   lipics-mfcs-2026-61, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2026.61. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2026_61.RandomizedSize
public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Randomized
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Example Boolean functions: AND–OR tree, addressing, and composition (Section 8)

This file formalizes Definitions 28, 30, and 31 and Observation 29 from `lipics-mfcs-2026-61`,
along with the exact sensitivity of `ADDRESS_k` and the sub-multiplicativity of sensitivity under
block composition.

## Main definitions

- `andOrTreeFun`: the alternating AND–OR tree Boolean function `T_h` on `2 ^ h` bits
  (Definition 28).
- `addressFun`: the addressing function `ADDRESS_k` on `k + 2 ^ k` bits (Definition 30).
- `composeFun`: block composition `f ∘ g` of Boolean functions (Definition 31).

## Main results

- `sensitivity_andOrTreeFun`, `sensitivity_andOrTreeFun_even`, `sensitivity_andOrTreeFun_odd`:
  `s(T_{2m}) = 2 ^ m` and `s(T_{2m+1}) = 2 ^ (m + 1)` (Observation 29).
- `sensitivity_addressFun`: `s(ADDRESS_k) = k + 1`.
- `sensitivity_composeFun_le`: `s(f ∘ g) ≤ s(f) * s(g)`.
-/

public section

namespace Papers.lipics_mfcs_2026_61

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

/-! ## Definition 28 and Observation 29: AND–OR tree function and its sensitivity -/

/-- Left-half coordinate embedding `Fin (2 ^ h) → Fin (2 ^ (h + 1))`. -/
private def leftIdx (h : ℕ) (i : Fin (2 ^ h)) : Fin (2 ^ (h + 1)) :=
  ⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ h))⟩

/-- Right-half coordinate embedding `Fin (2 ^ h) → Fin (2 ^ (h + 1))`. -/
private def rightIdx (h : ℕ) (i : Fin (2 ^ h)) : Fin (2 ^ (h + 1)) :=
  ⟨2 ^ h + i.1, by have := i.2; rw [pow_succ, mul_two]; omega⟩

/-- Left half of a `2 ^ (h + 1)`-bit string. -/
private def splitLeft (h : ℕ) (x : BitString (2 ^ (h + 1))) : BitString (2 ^ h) :=
  fun i => x (leftIdx h i)

/-- Right half of a `2 ^ (h + 1)`-bit string. -/
private def splitRight (h : ℕ) (x : BitString (2 ^ (h + 1))) : BitString (2 ^ h) :=
  fun i => x (rightIdx h i)

/-- Combine two `2 ^ h`-bit strings into a `2 ^ (h + 1)`-bit string. -/
private def joinHalves (h : ℕ) (u v : BitString (2 ^ h)) : BitString (2 ^ (h + 1)) :=
  fun i =>
    if hi : i.1 < 2 ^ h then u ⟨i.1, hi⟩
    else v ⟨i.1 - 2 ^ h, by
      have hlt : i.1 < 2 ^ h * 2 := by simpa [pow_succ] using i.2
      omega⟩

private theorem splitLeft_joinHalves (h : ℕ) (u v : BitString (2 ^ h)) :
    splitLeft h (joinHalves h u v) = u := by
  funext i
  simp [splitLeft, leftIdx, joinHalves, i.2]

private theorem splitRight_joinHalves (h : ℕ) (u v : BitString (2 ^ h)) :
    splitRight h (joinHalves h u v) = v := by
  funext i
  have hnot : ¬ (2 ^ h + i.1 < 2 ^ h) := by omega
  simp [splitRight, rightIdx, joinHalves, hnot]

/-- **Definition 28**: The complete binary alternating AND–OR tree `T_h` on `2 ^ h` variables:
`T_0(x) = x_0`, `T_h = T_{h-1}(L) ∧ T_{h-1}(R)` for even `h > 0`, and
`T_h = T_{h-1}(L) ∨ T_{h-1}(R)` for odd `h`. -/
def andOrTreeFun : (h : ℕ) → BooleanFunction (2 ^ h)
  | 0, x => x ⟨0, Nat.one_pos⟩
  | h + 1, x =>
    if Even (h + 1) then
      andOrTreeFun h (splitLeft h x) && andOrTreeFun h (splitRight h x)
    else
      andOrTreeFun h (splitLeft h x) || andOrTreeFun h (splitRight h x)

theorem andOrTreeFun_zero (x : BitString (2 ^ 0)) :
    andOrTreeFun 0 x = x ⟨0, Nat.one_pos⟩ := by rfl

private theorem andOrTreeFun_succ_even (h : ℕ) (he : Even (h + 1))
    (x : BitString (2 ^ (h + 1))) :
    andOrTreeFun (h + 1) x =
      (andOrTreeFun h (splitLeft h x) && andOrTreeFun h (splitRight h x)) := by
  simp [andOrTreeFun, he]

private theorem andOrTreeFun_succ_odd (h : ℕ) (ho : ¬ Even (h + 1))
    (x : BitString (2 ^ (h + 1))) :
    andOrTreeFun (h + 1) x =
      (andOrTreeFun h (splitLeft h x) || andOrTreeFun h (splitRight h x)) := by
  simp [andOrTreeFun, ho]

/-- Equivalence between `Fin (2 ^ h)` and root-to-leaf binary paths `Fin h → Bool`. -/
def finTwoPowEquiv : (h : ℕ) → Fin (2 ^ h) ≃ (Fin h → Bool)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ⟨0, Nat.one_pos⟩
      left_inv := fun i => Fin.ext (by have := i.2; simp at this; omega)
      right_inv := fun p => funext fun j => j.elim0 }
  | h + 1 =>
    { toFun := fun i =>
        if hi : i.1 < 2 ^ h then Fin.cons false (finTwoPowEquiv h ⟨i.1, hi⟩)
        else Fin.cons true (finTwoPowEquiv h ⟨i.1 - 2 ^ h, by
          have hlt : i.1 < 2 ^ h * 2 := by simpa [pow_succ] using i.2
          omega⟩)
      invFun := fun p =>
        let j := (finTwoPowEquiv h).symm (Fin.tail p)
        if p 0 then rightIdx h j else leftIdx h j
      left_inv := fun i => by
        dsimp only
        by_cases hi : i.1 < 2 ^ h
        · rw [dite_eq_left hi]
          simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.tail_cons,
            Equiv.symm_apply_apply]
          rfl
        · rw [dite_eq_right hi]
          simp only [Fin.cons_zero, ↓reduceIte, Fin.tail_cons, Equiv.symm_apply_apply]
          apply Fin.ext; dsimp only [rightIdx]; omega
      right_inv := fun p => by
        dsimp only
        cases hp : p 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt : (leftIdx h ((finTwoPowEquiv h).symm (Fin.tail p))).1 < 2 ^ h :=
            ((finTwoPowEquiv h).symm (Fin.tail p)).2
          rw [dite_eq_left hlt]
          simp only [leftIdx, Fin.eta, Equiv.apply_symm_apply]
          funext j
          refine Fin.cases ?_ (fun j' => by simp [Fin.tail]) j
          simp [hp]
        · simp only [↓reduceIte]
          have hnot : ¬ (rightIdx h ((finTwoPowEquiv h).symm (Fin.tail p))).1 < 2 ^ h := by
            dsimp only [rightIdx]; omega
          rw [dite_eq_right hnot]
          have hsub :
              (⟨(rightIdx h ((finTwoPowEquiv h).symm (Fin.tail p))).1 - 2 ^ h, by
                have := ((finTwoPowEquiv h).symm (Fin.tail p)).2
                dsimp only [rightIdx]; omega⟩ : Fin (2 ^ h)) =
              (finTwoPowEquiv h).symm (Fin.tail p) := by
            apply Fin.ext; dsimp only [rightIdx]; omega
          rw [hsub, Equiv.apply_symm_apply]
          funext j
          refine Fin.cases ?_ (fun j' => by simp [Fin.tail]) j
          simp [hp] }

/-- `andOrTreeFun (2 * m)` agrees with `Cslib.QueryComplexity.andOrTree m` along
`finTwoPowEquiv (2 * m)`. -/
theorem andOrTreeFun_even_eq_andOrTree (m : ℕ) (x : BitString (2 ^ (2 * m))) :
    andOrTreeFun (2 * m) x =
      QueryComplexity.andOrTree m (fun p => x ((finTwoPowEquiv (2 * m)).symm p)) := by
  induction m with
  | zero =>
    simp [andOrTreeFun, QueryComplexity.andOrTree, finTwoPowEquiv]
  | succ m ih =>
    have he2 : Even (2 * (m + 1)) := ⟨m + 1, by omega⟩
    have ho1 : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
    rw [show andOrTreeFun (2 * (m + 1)) x =
        (andOrTreeFun (2 * m + 1) (splitLeft (2 * m + 1) x) &&
          andOrTreeFun (2 * m + 1) (splitRight (2 * m + 1) x)) from
        andOrTreeFun_succ_even (2 * m + 1) he2 x]
    rw [andOrTreeFun_succ_odd (2 * m) ho1, andOrTreeFun_succ_odd (2 * m) ho1]
    rw [ih, ih, ih, ih]
    simp only [QueryComplexity.andOrTree]
    rfl

/-- `b`-sensitivity `s_b(f) = max_{x : f(x) = b} s(f, x)`. -/
def sensitivityFor {n : ℕ} (f : BooleanFunction n) (b : Bool) : ℕ :=
  Finset.univ.sup fun x : BitString n => if f x = b then sensitivityAt f x else 0

/-- If `f x = b`, then `s(f, x) ≤ s_b(f)`. -/
theorem sensitivityAt_le_sensitivityFor {n : ℕ} (f : BooleanFunction n) {x : BitString n}
    {b : Bool} (h : f x = b) : sensitivityAt f x ≤ sensitivityFor f b := by
  unfold sensitivityFor
  have hle : (if f x = b then sensitivityAt f x else 0) ≤
      Finset.univ.sup fun y : BitString n => if f y = b then sensitivityAt f y else 0 :=
    Finset.le_sup (f := fun y : BitString n => if f y = b then sensitivityAt f y else 0)
      (Finset.mem_univ x)
  rwa [ite_eq_left h] at hle

theorem sensitivity_eq_max_sensitivityFor {n : ℕ} (f : BooleanFunction n) :
    sensitivity f = max (sensitivityFor f false) (sensitivityFor f true) := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    cases h : f x
    · exact (sensitivityAt_le_sensitivityFor f h).trans (le_max_left _ _)
    · exact (sensitivityAt_le_sensitivityFor f h).trans (le_max_right _ _)
  · refine max_le ?_ ?_ <;> refine Finset.sup_le fun x _ => ?_ <;> split_ifs
    · exact sensitivityAt_le_sensitivity f x
    · exact Nat.zero_le _
    · exact sensitivityAt_le_sensitivity f x
    · exact Nat.zero_le _

private theorem splitLeft_update_left {h : ℕ} (x : BitString (2 ^ (h + 1))) (i : Fin (2 ^ h)) :
    splitLeft h (Function.update x (leftIdx h i) (!x (leftIdx h i))) =
      Function.update (splitLeft h x) i (!(splitLeft h x i)) := by
  funext j
  dsimp only [splitLeft]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : leftIdx h j ≠ leftIdx h i := fun he =>
      hji (Fin.ext (by simpa [leftIdx] using congrArg Fin.val he))
    rw [Function.update_of_ne hne, Function.update_of_ne hji]; rfl

private theorem splitRight_update_left {h : ℕ} (x : BitString (2 ^ (h + 1))) (i : Fin (2 ^ h)) :
    splitRight h (Function.update x (leftIdx h i) (!x (leftIdx h i))) = splitRight h x := by
  funext j
  dsimp only [splitRight]
  have hne : rightIdx h j ≠ leftIdx h i := fun he => by
    have := congrArg Fin.val he; dsimp only [leftIdx, rightIdx] at this; have := i.2; omega
  rw [Function.update_of_ne hne]

private theorem splitLeft_update_right {h : ℕ} (x : BitString (2 ^ (h + 1))) (i : Fin (2 ^ h)) :
    splitLeft h (Function.update x (rightIdx h i) (!x (rightIdx h i))) = splitLeft h x := by
  funext j
  dsimp only [splitLeft]
  have hne : leftIdx h j ≠ rightIdx h i := fun he => by
    have := congrArg Fin.val he; dsimp only [leftIdx, rightIdx] at this; have := j.2; omega
  rw [Function.update_of_ne hne]

private theorem splitRight_update_right {h : ℕ} (x : BitString (2 ^ (h + 1))) (i : Fin (2 ^ h)) :
    splitRight h (Function.update x (rightIdx h i) (!x (rightIdx h i))) =
      Function.update (splitRight h x) i (!(splitRight h x i)) := by
  funext j
  dsimp only [splitRight]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : rightIdx h j ≠ rightIdx h i := fun he => hji (Fin.ext (by
      have := congrArg Fin.val he; dsimp only [rightIdx] at this; omega))
    rw [Function.update_of_ne hne, Function.update_of_ne hji]; rfl

private theorem sensitivityAt_split_halves {h : ℕ} (f : BooleanFunction (2 ^ (h + 1)))
    (x : BitString (2 ^ (h + 1))) :
    sensitivityAt f x =
      (Finset.univ.filter fun i : Fin (2 ^ h) => IsSensitiveCoord f x (leftIdx h i)).card +
      (Finset.univ.filter fun i : Fin (2 ^ h) => IsSensitiveCoord f x (rightIdx h i)).card := by
  classical
  set L := (Finset.univ.filter fun i : Fin (2 ^ h) =>
    IsSensitiveCoord f x (leftIdx h i)).image (leftIdx h)
  set R := (Finset.univ.filter fun i : Fin (2 ^ h) =>
    IsSensitiveCoord f x (rightIdx h i)).image (rightIdx h)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro k hkL hkR
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkL
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hkR
    have := congrArg Fin.val hj; dsimp only [leftIdx, rightIdx] at this; have := i.2; omega
  have hunion : sensitiveCoords f x = L ∪ R := by
    ext k
    rw [mem_sensitiveCoords, Finset.mem_union]
    by_cases hk : k.1 < 2 ^ h
    · constructor
      · intro hsens; left
        exact Finset.mem_image.mpr ⟨⟨k.1, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsens⟩,
          Fin.ext rfl⟩
      · rintro (hL | hR)
        · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hL
          have := (Finset.mem_filter.mp hi).2; rwa [← he]
        · obtain ⟨j, _, he⟩ := Finset.mem_image.mp hR
          have := congrArg Fin.val he; dsimp only [rightIdx] at this; omega
    · constructor
      · intro hsens; right
        have hlt : k.1 - 2 ^ h < 2 ^ h := by
          have h2 : k.1 < 2 ^ h * 2 := by simpa [pow_succ] using k.2
          omega
        refine Finset.mem_image.mpr ⟨⟨k.1 - 2 ^ h, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp only [rightIdx]; omega)⟩
        convert hsens using 1; apply Fin.ext; dsimp only [rightIdx]; omega
      · rintro (hL | hR)
        · obtain ⟨i, _, he⟩ := Finset.mem_image.mp hL
          have := congrArg Fin.val he; dsimp only [leftIdx] at this; have := i.2; omega
        · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hR
          have := (Finset.mem_filter.mp hj).2; rwa [← he]
  have hLcard : L.card =
      (Finset.univ.filter fun i : Fin (2 ^ h) => IsSensitiveCoord f x (leftIdx h i)).card :=
    Finset.card_image_of_injective _ fun i j he =>
      Fin.ext (by simpa [leftIdx] using congrArg Fin.val he)
  have hRcard : R.card =
      (Finset.univ.filter fun i : Fin (2 ^ h) => IsSensitiveCoord f x (rightIdx h i)).card :=
    Finset.card_image_of_injective _ fun i j he =>
      Fin.ext (by have := congrArg Fin.val he; dsimp only [rightIdx] at this; omega)
  change (sensitiveCoords f x).card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj, hLcard, hRcard]

/-- Exact `s₀` and `s₁` of `andOrTreeFun h` (Observation 29 recurrence):
`s₀(T_h) = 2 ^ ((h + 1) / 2)` and `s₁(T_h) = 2 ^ (h / 2)`. -/
private theorem andOrTreeFun_sens_spec (h : ℕ) :
    (∃ x, andOrTreeFun h x = false) ∧ (∃ x, andOrTreeFun h x = true) ∧
    sensitivityFor (andOrTreeFun h) false = 2 ^ ((h + 1) / 2) ∧
    sensitivityFor (andOrTreeFun h) true = 2 ^ (h / 2) := by
  classical
  induction h with
  | zero =>
    refine ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => true, rfl⟩, ?_, ?_⟩
    · apply le_antisymm
      · refine Finset.sup_le fun x _ => ?_
        split_ifs
        · exact (Finset.card_le_univ _).trans (by simp)
        · exact Nat.zero_le _
      · let x₀ : BitString (2 ^ 0) := fun _ => false
        have hmem : (⟨0, Nat.one_pos⟩ : Fin (2 ^ 0)) ∈ sensitiveCoords (andOrTreeFun 0) x₀ := by
          rw [mem_sensitiveCoords, isSensitiveCoord_iff]; simp [andOrTreeFun, x₀]
        exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hmem⟩)).trans
          (sensitivityAt_le_sensitivityFor _ rfl)
    · apply le_antisymm
      · refine Finset.sup_le fun x _ => ?_
        split_ifs
        · exact (Finset.card_le_univ _).trans (by simp)
        · exact Nat.zero_le _
      · let x₁ : BitString (2 ^ 0) := fun _ => true
        have hmem : (⟨0, Nat.one_pos⟩ : Fin (2 ^ 0)) ∈ sensitiveCoords (andOrTreeFun 0) x₁ := by
          rw [mem_sensitiveCoords, isSensitiveCoord_iff]; simp [andOrTreeFun, x₁]
        exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hmem⟩)).trans
          (sensitivityAt_le_sensitivityFor _ rfl)
  | succ h ih =>
    obtain ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩, hs₀, hs₁⟩ := ih
    by_cases he : Even (h + 1)
    · -- Even height `h + 1`: root is AND (`&&`).
      have hdiv0 : (h + 1 + 1) / 2 = (h + 1) / 2 := by obtain ⟨k, hk⟩ := he; omega
      have hdiv1 : (h + 1) / 2 = h / 2 + 1 := by obtain ⟨k, hk⟩ := he; omega
      refine ⟨⟨joinHalves h u₀ u₀, by
          rw [andOrTreeFun_succ_even h he, splitLeft_joinHalves, splitRight_joinHalves, hu₀]; rfl⟩,
        ⟨joinHalves h u₁ u₁, by
          rw [andOrTreeFun_succ_even h he, splitLeft_joinHalves, splitRight_joinHalves, hu₁]; rfl⟩,
        ?_, ?_⟩
      · -- `s₀(T_{h+1}) = s₀(T_h)`
        rw [hdiv0, ← hs₀]
        apply le_antisymm
        · refine Finset.sup_le fun x _ => ?_
          split_ifs with hfx
          · rw [sensitivityAt_split_halves]
            rw [andOrTreeFun_succ_even h he] at hfx
            cases hL : andOrTreeFun h (splitLeft h x) <;>
              cases hR : andOrTreeFun h (splitRight h x)
            · have h0L : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _ hsens
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
                  splitRight_update_left, hR] at hsens; simp at hsens
              have h0R : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _ hsens
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
                  splitLeft_update_right, hL] at hsens; simp at hsens
              rw [h0L, h0R]; simp
            · have h0R : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _ hsens
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
                  splitLeft_update_right, hL] at hsens; simp at hsens
              have hsubL : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i)) ⊆
                  sensitiveCoords (andOrTreeFun h) (splitLeft h x) := by
                intro i hi
                have hsens := (Finset.mem_filter.mp hi).2
                rw [mem_sensitiveCoords, isSensitiveCoord_iff]
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
                  splitLeft_update_left, splitRight_update_left, hR, hL] at hsens
                simpa [hL] using hsens
              rw [h0R, Finset.card_empty, add_zero]
              exact (Finset.card_le_card hsubL).trans (sensitivityAt_le_sensitivityFor _ hL)
            · have h0L : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _ hsens
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
                  splitRight_update_left, hR] at hsens; simp at hsens
              have hsubR : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i)) ⊆
                  sensitiveCoords (andOrTreeFun h) (splitRight h x) := by
                intro i hi
                have hsens := (Finset.mem_filter.mp hi).2
                rw [mem_sensitiveCoords, isSensitiveCoord_iff]
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
                  splitLeft_update_right, splitRight_update_right, hL, hR] at hsens
                simpa [hR] using hsens
              rw [h0L, Finset.card_empty, zero_add]
              exact (Finset.card_le_card hsubR).trans (sensitivityAt_le_sensitivityFor _ hR)
            · simp [hL, hR] at hfx
          · exact Nat.zero_le _
        · refine Finset.sup_le fun u _ => ?_
          split_ifs with hu
          · let x := joinHalves h u u₁
            have hfx : andOrTreeFun (h + 1) x = false := by
              rw [andOrTreeFun_succ_even h he, splitLeft_joinHalves, splitRight_joinHalves, hu, hu₁]
              rfl
            have hsub : sensitiveCoords (andOrTreeFun h) u ⊆
                Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i) := by
              intro i hi
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
              have hsens := mem_sensitiveCoords.mp hi
              rw [isSensitiveCoord_iff] at hsens
              rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
                splitLeft_update_left, splitRight_update_left, splitLeft_joinHalves,
                splitRight_joinHalves, hu₁]
              simpa using hsens
            have hle : sensitivityAt (andOrTreeFun h) u ≤
                sensitivityAt (andOrTreeFun (h + 1)) x := by
              rw [sensitivityAt_split_halves]
              exact (Finset.card_le_card hsub).trans (Nat.le_add_right _ _)
            exact hle.trans (sensitivityAt_le_sensitivityFor _ hfx)
          · exact Nat.zero_le _
      · -- `s₁(T_{h+1}) = 2 * s₁(T_h)`
        rw [hdiv1, show 2 ^ (h / 2 + 1) = 2 ^ (h / 2) + 2 ^ (h / 2) by rw [pow_succ, mul_two],
          ← hs₁]
        apply le_antisymm
        · refine Finset.sup_le fun x _ => ?_
          split_ifs with hfx
          · rw [sensitivityAt_split_halves]
            rw [andOrTreeFun_succ_even h he, Bool.and_eq_true] at hfx
            obtain ⟨hL, hR⟩ := hfx
            have hsubL : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i)) ⊆
                sensitiveCoords (andOrTreeFun h) (splitLeft h x) := by
              intro i hi
              have hsens := (Finset.mem_filter.mp hi).2
              rw [mem_sensitiveCoords, isSensitiveCoord_iff]
              rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
                splitLeft_update_left, splitRight_update_left, hR, hL] at hsens
              simpa [hL] using hsens
            have hsubR : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i)) ⊆
                sensitiveCoords (andOrTreeFun h) (splitRight h x) := by
              intro i hi
              have hsens := (Finset.mem_filter.mp hi).2
              rw [mem_sensitiveCoords, isSensitiveCoord_iff]
              rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
                splitLeft_update_right, splitRight_update_right, hL, hR] at hsens
              simpa [hR] using hsens
            exact Nat.add_le_add
              ((Finset.card_le_card hsubL).trans (sensitivityAt_le_sensitivityFor _ hL))
              ((Finset.card_le_card hsubR).trans (sensitivityAt_le_sensitivityFor _ hR))
          · exact Nat.zero_le _
        · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
            Finset.univ_nonempty (fun y : BitString (2 ^ h) =>
              if andOrTreeFun h y = true then sensitivityAt (andOrTreeFun h) y else 0)
          have hpos : 0 < sensitivityFor (andOrTreeFun h) true := by
            rw [hs₁]; exact Nat.pow_pos (by omega)
          have hv1 : andOrTreeFun h v = true := by
            by_contra hne
            have : sensitivityFor (andOrTreeFun h) true = 0 := by
              change Finset.univ.sup _ = 0; rw [hv, ite_eq_right hne]
            omega
          have hvs : sensitivityAt (andOrTreeFun h) v = sensitivityFor (andOrTreeFun h) true := by
            change _ = Finset.univ.sup _; rw [hv, ite_eq_left hv1]
          let x := joinHalves h v v
          have hfx : andOrTreeFun (h + 1) x = true := by
            rw [andOrTreeFun_succ_even h he, splitLeft_joinHalves, splitRight_joinHalves, hv1]
            rfl
          have hsubL : sensitiveCoords (andOrTreeFun h) v ⊆
              Finset.univ.filter fun i : Fin (2 ^ h) =>
                IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i) := by
            intro i hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            have hsens := mem_sensitiveCoords.mp hi
            rw [isSensitiveCoord_iff] at hsens
            rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
              splitLeft_update_left, splitRight_update_left, splitLeft_joinHalves,
              splitRight_joinHalves, hv1]
            simpa [hv1] using hsens
          have hsubR : sensitiveCoords (andOrTreeFun h) v ⊆
              Finset.univ.filter fun i : Fin (2 ^ h) =>
                IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i) := by
            intro i hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            have hsens := mem_sensitiveCoords.mp hi
            rw [isSensitiveCoord_iff] at hsens
            rw [isSensitiveCoord_iff, andOrTreeFun_succ_even h he, andOrTreeFun_succ_even h he,
              splitLeft_update_right, splitRight_update_right, splitLeft_joinHalves,
              splitRight_joinHalves, hv1]
            simpa [hv1] using hsens
          have hle : sensitivityFor (andOrTreeFun h) true + sensitivityFor (andOrTreeFun h) true ≤
              sensitivityAt (andOrTreeFun (h + 1)) x := by
            rw [sensitivityAt_split_halves, ← hvs]
            exact Nat.add_le_add (Finset.card_le_card hsubL) (Finset.card_le_card hsubR)
          exact hle.trans (sensitivityAt_le_sensitivityFor _ hfx)
    · -- Odd height `h + 1`: root is OR (`||`).
      have hodd : (h + 1) % 2 = 1 := by
        rcases Nat.even_or_odd (h + 1) with he' | ⟨k, hk⟩
        · exact absurd he' he
        · omega
      have hdiv0 : (h + 1 + 1) / 2 = (h + 1) / 2 + 1 := by omega
      have hdiv1 : (h + 1) / 2 = h / 2 := by omega
      refine ⟨⟨joinHalves h u₀ u₀, by
          rw [andOrTreeFun_succ_odd h he, splitLeft_joinHalves, splitRight_joinHalves, hu₀]; rfl⟩,
        ⟨joinHalves h u₁ u₁, by
          rw [andOrTreeFun_succ_odd h he, splitLeft_joinHalves, splitRight_joinHalves, hu₁]; rfl⟩,
        ?_, ?_⟩
      · -- `s₀(T_{h+1}) = 2 * s₀(T_h)`
        rw [hdiv0, show 2 ^ ((h + 1) / 2 + 1) = 2 ^ ((h + 1) / 2) + 2 ^ ((h + 1) / 2) by
          rw [pow_succ, mul_two], ← hs₀]
        apply le_antisymm
        · refine Finset.sup_le fun x _ => ?_
          split_ifs with hfx
          · rw [sensitivityAt_split_halves]
            rw [andOrTreeFun_succ_odd h he, Bool.or_eq_false_iff] at hfx
            obtain ⟨hL, hR⟩ := hfx
            have hsubL : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i)) ⊆
                sensitiveCoords (andOrTreeFun h) (splitLeft h x) := by
              intro i hi
              have hsens := (Finset.mem_filter.mp hi).2
              rw [mem_sensitiveCoords, isSensitiveCoord_iff]
              rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
                splitLeft_update_left, splitRight_update_left, hR, hL] at hsens
              simpa [hL] using hsens
            have hsubR : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i)) ⊆
                sensitiveCoords (andOrTreeFun h) (splitRight h x) := by
              intro i hi
              have hsens := (Finset.mem_filter.mp hi).2
              rw [mem_sensitiveCoords, isSensitiveCoord_iff]
              rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
                splitLeft_update_right, splitRight_update_right, hL, hR] at hsens
              simpa [hR] using hsens
            exact Nat.add_le_add
              ((Finset.card_le_card hsubL).trans (sensitivityAt_le_sensitivityFor _ hL))
              ((Finset.card_le_card hsubR).trans (sensitivityAt_le_sensitivityFor _ hR))
          · exact Nat.zero_le _
        · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
            Finset.univ_nonempty (fun y : BitString (2 ^ h) =>
              if andOrTreeFun h y = false then sensitivityAt (andOrTreeFun h) y else 0)
          have hpos : 0 < sensitivityFor (andOrTreeFun h) false := by
            rw [hs₀]; exact Nat.pow_pos (by omega)
          have hv0 : andOrTreeFun h v = false := by
            by_contra hne
            have : sensitivityFor (andOrTreeFun h) false = 0 := by
              change Finset.univ.sup _ = 0; rw [hv, ite_eq_right hne]
            omega
          have hvs : sensitivityAt (andOrTreeFun h) v = sensitivityFor (andOrTreeFun h) false := by
            change _ = Finset.univ.sup _; rw [hv, ite_eq_left hv0]
          let x := joinHalves h v v
          have hfx : andOrTreeFun (h + 1) x = false := by
            rw [andOrTreeFun_succ_odd h he, splitLeft_joinHalves, splitRight_joinHalves, hv0]; rfl
          have hsubL : sensitiveCoords (andOrTreeFun h) v ⊆
              Finset.univ.filter fun i : Fin (2 ^ h) =>
                IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i) := by
            intro i hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            have hsens := mem_sensitiveCoords.mp hi
            rw [isSensitiveCoord_iff] at hsens
            rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
              splitLeft_update_left, splitRight_update_left, splitLeft_joinHalves,
              splitRight_joinHalves, hv0]
            simpa [hv0] using hsens
          have hsubR : sensitiveCoords (andOrTreeFun h) v ⊆
              Finset.univ.filter fun i : Fin (2 ^ h) =>
                IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i) := by
            intro i hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            have hsens := mem_sensitiveCoords.mp hi
            rw [isSensitiveCoord_iff] at hsens
            rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
              splitLeft_update_right, splitRight_update_right, splitLeft_joinHalves,
              splitRight_joinHalves, hv0]
            simpa [hv0] using hsens
          have hle : sensitivityFor (andOrTreeFun h) false + sensitivityFor (andOrTreeFun h) false ≤
              sensitivityAt (andOrTreeFun (h + 1)) x := by
            rw [sensitivityAt_split_halves, ← hvs]
            exact Nat.add_le_add (Finset.card_le_card hsubL) (Finset.card_le_card hsubR)
          exact hle.trans (sensitivityAt_le_sensitivityFor _ hfx)
      · -- `s₁(T_{h+1}) = s₁(T_h)`
        rw [hdiv1, ← hs₁]
        apply le_antisymm
        · refine Finset.sup_le fun x _ => ?_
          split_ifs with hfx
          · rw [sensitivityAt_split_halves]
            rw [andOrTreeFun_succ_odd h he] at hfx
            cases hL : andOrTreeFun h (splitLeft h x) <;>
              cases hR : andOrTreeFun h (splitRight h x)
            · simp [hL, hR] at hfx
            · have h0L : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _ hsens
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
                  splitRight_update_left, hR] at hsens; simp at hsens
              have hsubR : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i)) ⊆
                  sensitiveCoords (andOrTreeFun h) (splitRight h x) := by
                intro i hi
                have hsens := (Finset.mem_filter.mp hi).2
                rw [mem_sensitiveCoords, isSensitiveCoord_iff]
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
                  splitLeft_update_right, splitRight_update_right, hL, hR] at hsens
                simpa [hR] using hsens
              rw [h0L, Finset.card_empty, zero_add]
              exact (Finset.card_le_card hsubR).trans (sensitivityAt_le_sensitivityFor _ hR)
            · have h0R : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _ hsens
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
                  splitLeft_update_right, hL] at hsens; simp at hsens
              have hsubL : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i)) ⊆
                  sensitiveCoords (andOrTreeFun h) (splitLeft h x) := by
                intro i hi
                have hsens := (Finset.mem_filter.mp hi).2
                rw [mem_sensitiveCoords, isSensitiveCoord_iff]
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
                  splitLeft_update_left, splitRight_update_left, hR, hL] at hsens
                simpa [hL] using hsens
              rw [h0R, Finset.card_empty, add_zero]
              exact (Finset.card_le_card hsubL).trans (sensitivityAt_le_sensitivityFor _ hL)
            · have h0L : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _ hsens
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
                  splitRight_update_left, hR] at hsens; simp at hsens
              have h0R : (Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (rightIdx h i)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro i _ hsens
                rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
                  splitLeft_update_right, hL] at hsens; simp at hsens
              rw [h0L, h0R]; simp
          · exact Nat.zero_le _
        · refine Finset.sup_le fun u _ => ?_
          split_ifs with hu
          · let x := joinHalves h u u₀
            have hfx : andOrTreeFun (h + 1) x = true := by
              rw [andOrTreeFun_succ_odd h he, splitLeft_joinHalves, splitRight_joinHalves, hu, hu₀]
              rfl
            have hsub : sensitiveCoords (andOrTreeFun h) u ⊆
                Finset.univ.filter fun i : Fin (2 ^ h) =>
                  IsSensitiveCoord (andOrTreeFun (h + 1)) x (leftIdx h i) := by
              intro i hi
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
              have hsens := mem_sensitiveCoords.mp hi
              rw [isSensitiveCoord_iff] at hsens
              rw [isSensitiveCoord_iff, andOrTreeFun_succ_odd h he, andOrTreeFun_succ_odd h he,
                splitLeft_update_left, splitRight_update_left, splitLeft_joinHalves,
                splitRight_joinHalves, hu₀]
              simpa using hsens
            have hle : sensitivityAt (andOrTreeFun h) u ≤
                sensitivityAt (andOrTreeFun (h + 1)) x := by
              rw [sensitivityAt_split_halves]
              exact (Finset.card_le_card hsub).trans (Nat.le_add_right _ _)
            exact hle.trans (sensitivityAt_le_sensitivityFor _ hfx)
          · exact Nat.zero_le _

/-- **Observation 29 (general height)**: `s(T_h) = 2 ^ ((h + 1) / 2)`. -/
theorem sensitivity_andOrTreeFun (h : ℕ) :
    sensitivity (andOrTreeFun h) = 2 ^ ((h + 1) / 2) := by
  obtain ⟨_, _, hs₀, hs₁⟩ := andOrTreeFun_sens_spec h
  rw [sensitivity_eq_max_sensitivityFor, hs₀, hs₁]
  exact max_eq_left (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Observation 29 (even height)**: `s(T_{2m}) = 2 ^ m = √(2 ^ (2m))`. -/
theorem sensitivity_andOrTreeFun_even (m : ℕ) :
    sensitivity (andOrTreeFun (2 * m)) = 2 ^ m := by
  rw [sensitivity_andOrTreeFun]
  congr 1; omega

/-- **Observation 29 (odd height)**: `s(T_{2m+1}) = 2 ^ (m + 1)`. -/
theorem sensitivity_andOrTreeFun_odd (m : ℕ) :
    sensitivity (andOrTreeFun (2 * m + 1)) = 2 ^ (m + 1) := by
  rw [sensitivity_andOrTreeFun]
  congr 1; omega

/-! ## Definition 30: Addressing function `ADDRESS_k` -/

/-- Little-endian binary decoding of a `k`-bit string into `{0, ..., 2 ^ k - 1}`. -/
def bitsToNat {k : ℕ} (a : BitString k) : ℕ :=
  ∑ i : Fin k, if a i then 2 ^ i.1 else 0

theorem bitsToNat_lt {k : ℕ} (a : BitString k) : bitsToNat a < 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hlt : ∑ i : Fin k, (if a i.castSucc then 2 ^ i.1 else 0) < 2 ^ k :=
      ih (fun i => a i.castSucc)
    have hlast : (if a (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
    rw [pow_succ, mul_two]
    simp only [Fin.val_castSucc, Fin.val_last] at hlt hlast ⊢
    omega

/-- Binary encoding of `m < 2 ^ k` as a `k`-bit string. -/
def natToBits (k m : ℕ) : BitString k :=
  fun i => m.testBit i.1

theorem bitsToNat_natToBits (k m : ℕ) (hm : m < 2 ^ k) :
    bitsToNat (natToBits k m) = m := by
  induction k generalizing m with
  | zero => simp [bitsToNat]; omega
  | succ k ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Nat.testBit_zero, Nat.testBit_succ]
    have hdiv : m / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
    have hih := ih (m / 2) hdiv
    unfold bitsToNat natToBits at hih
    have hsum : (∑ x : Fin k, if (m / 2).testBit x.1 = true then 2 * 2 ^ x.1 else 0) =
        2 * ∑ x : Fin k, if (m / 2).testBit x.1 = true then 2 ^ x.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hsum, hih]
    have hmod := Nat.div_add_mod m 2
    by_cases h1 : m % 2 = 1
    · simp [h1]; omega
    · have h0 : m % 2 = 0 := by omega
      simp [h0]; omega

/-- Address-bit coordinate embedding `Fin k → Fin (k + 2 ^ k)`. -/
def addrIdx (k : ℕ) (i : Fin k) : Fin (k + 2 ^ k) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k (2 ^ k))⟩

theorem addrIdx_val (k : ℕ) (i : Fin k) : (addrIdx k i).1 = i.1 := by rfl

/-- Data-bit coordinate embedding `Fin (2 ^ k) → Fin (k + 2 ^ k)`. -/
def dataIdx (k : ℕ) (j : Fin (2 ^ k)) : Fin (k + 2 ^ k) :=
  ⟨k + j.1, by have := j.2; omega⟩

theorem dataIdx_val (k : ℕ) (j : Fin (2 ^ k)) : (dataIdx k j).1 = k + j.1 := by rfl

/-- **Definition 30**: The addressing function `ADDRESS_k : {0, 1}^{k + 2^k} → {0, 1}`. -/
def addressFun (k : ℕ) : BooleanFunction (k + 2 ^ k) :=
  fun x =>
    let addr := bitsToNat fun i : Fin k => x (addrIdx k i)
    x (dataIdx k ⟨addr, bitsToNat_lt _⟩)

theorem addressFun_apply (k : ℕ) (x : BitString (k + 2 ^ k)) :
    addressFun k x =
      x (dataIdx k ⟨bitsToNat fun i : Fin k => x (addrIdx k i), bitsToNat_lt _⟩) := by rfl

/-- `s(ADDRESS_k) = k + 1`. -/
theorem sensitivity_addressFun (k : ℕ) : sensitivity (addressFun k) = k + 1 := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    set addr := bitsToNat fun i : Fin k => x (addrIdx k i)
    have haddr_lt : addr < 2 ^ k := bitsToNat_lt _
    let S : Finset (Fin (k + 2 ^ k)) :=
      insert (dataIdx k ⟨addr, haddr_lt⟩) ((Finset.univ : Finset (Fin k)).image (addrIdx k))
    have hsub : sensitiveCoords (addressFun k) x ⊆ S := by
      intro j hj
      have hsens := mem_sensitiveCoords.mp hj
      by_cases hjk : j.1 < k
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨j.1, hjk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      · have haddr_eq : bitsToNat (fun i : Fin k => Function.update x j (!x j) (addrIdx k i)) =
            addr := by
          unfold addr bitsToNat
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne : addrIdx k i ≠ j := fun he => by
            have := congrArg Fin.val he; dsimp only [addrIdx] at this; have := i.2; omega
          simp [Function.update_of_ne hne]
        by_contra hnot
        have hne : dataIdx k ⟨addr, haddr_lt⟩ ≠ j := fun he =>
          hnot (he ▸ Finset.mem_insert_self _ _)
        rw [isSensitiveCoord_iff, addressFun, addressFun] at hsens
        simp_rw [haddr_eq] at hsens
        rw [Function.update_of_ne hne] at hsens
        exact hsens rfl
    calc sensitivityAt (addressFun k) x
        ≤ S.card := Finset.card_le_card hsub
      _ ≤ 1 + ((Finset.univ : Finset (Fin k)).image (addrIdx k)).card :=
          (Finset.card_insert_le _ _).trans (by omega)
      _ ≤ 1 + (Finset.univ : Finset (Fin k)).card := Nat.add_le_add_left Finset.card_image_le 1
      _ = k + 1 := by simp [add_comm]
  · -- Lower bound: `x` with address = `0`, `y_0 = true`, all other `y_m = false`.
    let x : BitString (k + 2 ^ k) := fun j => decide (j.1 = k)
    have haddr0 : bitsToNat (fun i : Fin k => x (addrIdx k i)) = 0 := by
      unfold bitsToNat
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (addrIdx k i).1 ≠ k := by dsimp only [addrIdx]; have := i.2; omega
      simp [x, hne]
    have hfx : addressFun k x = true := by
      unfold addressFun
      simp_rw [haddr0]
      simp [x, dataIdx]
    let d0 : Fin (k + 2 ^ k) := dataIdx k ⟨0, Nat.pow_pos (by omega)⟩
    let S : Finset (Fin (k + 2 ^ k)) :=
      insert d0 ((Finset.univ : Finset (Fin k)).image (addrIdx k))
    have hsub : S ⊆ sensitiveCoords (addressFun k) x := by
      intro j hj
      rw [mem_sensitiveCoords, isSensitiveCoord_iff, hfx]
      rcases Finset.mem_insert.mp hj with rfl | himg
      · unfold addressFun
        have haddr' : bitsToNat (fun i : Fin k =>
            Function.update x d0 (!x d0) (addrIdx k i)) = 0 := by
          unfold bitsToNat
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : addrIdx k i ≠ d0 := fun he => by
            have := congrArg Fin.val he; dsimp only [addrIdx, d0, dataIdx] at this
            have := i.2; omega
          have hval : (addrIdx k i).1 ≠ k := by dsimp only [addrIdx]; have := i.2; omega
          simp [Function.update_of_ne hne, x, hval]
        simp_rw [haddr']
        simp [x, d0, dataIdx]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
        unfold addressFun
        have haddr' : bitsToNat (fun l : Fin k =>
            Function.update x (addrIdx k i) (!x (addrIdx k i)) (addrIdx k l)) = 2 ^ i.1 := by
          unfold bitsToNat
          rw [Finset.sum_eq_single i]
          · have hne : (addrIdx k i).1 ≠ k := by dsimp only [addrIdx]; have := i.2; omega
            simp [x, hne]
          · intro l _ hli
            have hne : addrIdx k l ≠ addrIdx k i := fun he =>
              hli (Fin.ext (by simpa [addrIdx] using congrArg Fin.val he))
            have hval : (addrIdx k l).1 ≠ k := by dsimp only [addrIdx]; have := l.2; omega
            simp [Function.update_of_ne hne, x, hval]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp_rw [haddr']
        have hlt : 2 ^ i.1 < 2 ^ k := Nat.pow_lt_pow_right (by omega) i.2
        have hne : dataIdx k ⟨2 ^ i.1, hlt⟩ ≠ addrIdx k i := fun he => by
          have := congrArg Fin.val he; dsimp only [dataIdx, addrIdx] at this; have := i.2; omega
        rw [Function.update_of_ne hne]
        simp [x, dataIdx]
    have hnotmem : d0 ∉ (Finset.univ : Finset (Fin k)).image (addrIdx k) := by
      intro h
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      have := congrArg Fin.val he; dsimp only [addrIdx, d0, dataIdx] at this; have := i.2; omega
    have hScard : S.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _
        fun i j he => Fin.ext (by simpa [addrIdx] using congrArg Fin.val he)]
      simp
    calc k + 1 = S.card := hScard.symm
      _ ≤ sensitivityAt (addressFun k) x := Finset.card_le_card hsub
      _ ≤ sensitivity (addressFun k) := sensitivityAt_le_sensitivity _ _

/-! ## Definition 31: Function composition `f ∘ g` -/

/-- **Definition 31**: Composition `f ∘ g : {0, 1}^{m * r} → {0, 1}` of `f : {0, 1}^m → {0, 1}`
and `g : {0, 1}^r → {0, 1}`, partitioning the `m * r` inputs into `m` consecutive blocks of
length `r`. -/
def composeFun {m r : ℕ} (f : BooleanFunction m) (g : BooleanFunction r) :
    BooleanFunction (m * r) :=
  fun x => f fun i => g fun j => x (finProdFinEquiv (i, j))

/-- Block extraction helper for `composeFun`. -/
def getBlock {m r : ℕ} (x : BitString (m * r)) (i : Fin m) : BitString r :=
  fun j => x (finProdFinEquiv (i, j))

theorem getBlock_apply {m r : ℕ} (x : BitString (m * r)) (i : Fin m) (j : Fin r) :
    getBlock x i j = x (finProdFinEquiv (i, j)) := by rfl

theorem composeFun_apply {m r : ℕ} (f : BooleanFunction m) (g : BooleanFunction r)
    (x : BitString (m * r)) : composeFun f g x = f fun i => g (getBlock x i) := by rfl

/-- `s(f ∘ g) ≤ s(f) * s(g)`. -/
theorem sensitivity_composeFun_le {m r : ℕ} (f : BooleanFunction m) (g : BooleanFunction r) :
    sensitivity (composeFun f g) ≤ sensitivity f * sensitivity g := by
  classical
  refine Finset.sup_le fun x _ => ?_
  let y : BitString m := fun i => g (getBlock x i)
  let T : Finset (Fin m × Fin r) :=
    (sensitiveCoords f y).biUnion fun i =>
      (sensitiveCoords g (getBlock x i)).image fun j => (i, j)
  have hsub : sensitiveCoords (composeFun f g) x ⊆ T.image finProdFinEquiv := by
    intro k hk
    have hsens := mem_sensitiveCoords.mp hk
    obtain ⟨⟨i, j⟩, hij⟩ := finProdFinEquiv.surjective k
    subst hij
    have hupd_same : ∀ i' : Fin m, i' ≠ i →
        getBlock (Function.update x (finProdFinEquiv (i, j)) (!x (finProdFinEquiv (i, j)))) i' =
        getBlock x i' := fun i' hne => by
      funext j'
      dsimp only [getBlock]
      have hne' : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i, j) := fun he =>
        hne (congrArg Prod.fst (finProdFinEquiv.injective he))
      rw [Function.update_of_ne hne']
    have hupd_i :
        getBlock (Function.update x (finProdFinEquiv (i, j)) (!x (finProdFinEquiv (i, j)))) i =
        Function.update (getBlock x i) j (!(getBlock x i j)) := by
      funext j'
      dsimp only [getBlock]
      by_cases hjj : j' = j
      · subst hjj; simp
      · have hne' : finProdFinEquiv (i, j') ≠ finProdFinEquiv (i, j) := fun he =>
          hjj (congrArg Prod.snd (finProdFinEquiv.injective he))
        rw [Function.update_of_ne hne', Function.update_of_ne hjj]; rfl
    have hj_sens : IsSensitiveCoord g (getBlock x i) j := by
      by_contra hnot
      have hgeq : g (Function.update (getBlock x i) j (!(getBlock x i j))) = g (getBlock x i) :=
        not_ne_iff.mp hnot
      rw [isSensitiveCoord_iff, composeFun_apply, composeFun_apply] at hsens
      apply hsens
      congr 1; funext i'
      by_cases hi' : i' = i
      · subst hi'; rw [hupd_i, hgeq]
      · rw [hupd_same i' hi']
    have hi_sens : IsSensitiveCoord f y i := by
      have hg_flip : g (Function.update (getBlock x i) j (!(getBlock x i j))) = !y i := by
        cases h1 : g (Function.update (getBlock x i) j (!(getBlock x i j))) <;>
          cases h2 : y i <;> simp_all [y, isSensitiveCoord_iff]
      rw [isSensitiveCoord_iff, composeFun_apply, composeFun_apply] at hsens
      rw [isSensitiveCoord_iff]
      have heq_vec : (fun i' => g (getBlock (Function.update x (finProdFinEquiv (i, j))
          (!x (finProdFinEquiv (i, j)))) i')) = Function.update y i (!y i) := by
        funext i'
        by_cases hi' : i' = i
        · subst hi'; rw [hupd_i, hg_flip, Function.update_self]
        · rw [hupd_same i' hi', Function.update_of_ne hi']
      rw [heq_vec] at hsens
      exact hsens
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_biUnion.mpr ⟨i, mem_sensitiveCoords.mpr hi_sens,
      Finset.mem_image.mpr ⟨j, mem_sensitiveCoords.mpr hj_sens, rfl⟩⟩, rfl⟩
  calc sensitivityAt (composeFun f g) x
      ≤ (T.image finProdFinEquiv).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ ≤ ∑ i ∈ sensitiveCoords f y,
          ((sensitiveCoords g (getBlock x i)).image fun j => (i, j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ sensitiveCoords f y, sensitivity g :=
        Finset.sum_le_sum fun i _ =>
          Finset.card_image_le.trans (sensitivityAt_le_sensitivity g (getBlock x i))
    _ = sensitivityAt f y * sensitivity g := by rw [Finset.sum_const, Nat.nsmul_eq_mul]; rfl
    _ ≤ sensitivity f * sensitivity g :=
        Nat.mul_le_mul_right _ (sensitivityAt_le_sensitivity f y)

end Papers.lipics_mfcs_2026_61
