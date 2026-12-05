module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, "A $G$-Invariant
   Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes",
   arXiv:2610.10973, https://arxiv.org/abs/2610.10973. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10973.AMOPPOOC
public import Papers.arxiv_2610_10973.MainTheorems

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Nested-Floor Johnson Bounds, Group OOCs, and Orbit-Packing Equivalence

Formalizes the nested-floor Johnson upper bounds, general `G`-optical orthogonal codes, binary
one-dimensional optical orthogonal codes, and the orbit-packing equivalence for `arXiv:2610.10973`
under standard Lean axioms:

1. **Nested-Floor Johnson Bounds**: `johnsonPackingBound`, `johnsonPackingBound_zero`,
   `johnsonPackingBound_one`, `johnsonPackingBound_succ_of_one_le`, `johnsonOOCBound`,
   `johnsonOOCBound_def`, `johnsonOOCBound_zero`, `johnsonOOCBound_of_one_le`,
   `johnsonPackingBound_le_choose_div`, `natCast_choose_succ_div_mul_choose_succ`,
   `johnsonOOCBound_le_choose_div`, `johnsonOOCBound_le_prod`, and
   `packingNum_le_johnsonPackingBound`.
2. **General Group OOCs & Binary 1-D OOCs**: `IsGroupOOC`, `groupOOCMaxCard`, `isGroupOOC_map_iff`,
   `groupOOCMaxCard_congr`, `isGroupOOC_secondCoordShiftGroup_iff_isSecondCoordOOCSupport`,
   `isSecondCoordOOC_iff_isGroupOOC`, `IsOOC`, `oocMaxCard`, `isOOC_iff_isGroupOOC`,
   `isOOC_image_binarySupportEquiv_symm_iff`, and `oocMaxCard_eq_groupOOCMaxCard`.
3. **Orbit-Packing Correspondence**: `isGroupOOC_iff_isFreeInvariantTPacking_biUnion`,
   `biUnion_orbitReps_of_isFreeInvariantTPacking`, `exists_orbitReps_of_isFreeInvariantTPacking`,
   `groupOOCMaxCard_mul_card_eq_freeInvariantPackingNum`,
   `groupOOCMaxCard_mul_eq_freeInvariantPackingNum`,
   `isGroupOOC_zmod_iff_isFreeInvariantTPacking_biUnion`, and
   `isOOC_iff_isFreeInvariantTPacking_biUnion`.

## Source correspondence

- `G-invariant.tex` (`arXiv:2610.10973`), Section 1
  (`\eqref{eq:auto}`, `\eqref{eq:cross}`, `\eqref{eq:johnson}`, `\eqref{eq:ooc-upper}`) and
  Section 5.1 (`lem:ooc-packing`, `\eqref{eq:johnson-nd}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10973

open Finset MulAction Coding TauCeti
open scoped Finset Nat Pointwise Multiplicative

/-! ### 1. Nested-Floor Johnson Packing and OOC Bounds -/

/-- Nested-floor Johnson upper bound on the size of a `t`-`(v, k, 1)` packing. -/
def johnsonPackingBound (v k : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => v / k
  | t + 1 => (v * johnsonPackingBound (v - 1) (k - 1) t) / k

@[simp] lemma johnsonPackingBound_zero (v k : ℕ) : johnsonPackingBound v k 0 = 1 := by rfl
@[simp] lemma johnsonPackingBound_one (v k : ℕ) : johnsonPackingBound v k 1 = v / k := by rfl

lemma johnsonPackingBound_succ_of_one_le {v k t : ℕ} (ht : 1 ≤ t) :
    johnsonPackingBound v k (t + 1) = (v * johnsonPackingBound (v - 1) (k - 1) t) / k := by
  cases t with
  | zero => omega
  | succ t => rfl

/-- Nested-floor Johnson upper bound for 1-D (`Λ = 1`) and multidimensional (`Λ = ∏ Λᵢ`)
OOCs of ambient size `v` (`Λ * T`), weight `w`, and maximum correlation `lam`. -/
def johnsonOOCBound (Λ v w lam : ℕ) : ℕ :=
  if lam = 0 then Λ / w else (Λ * johnsonPackingBound (v - 1) (w - 1) lam) / w

lemma johnsonOOCBound_def (Λ v w lam : ℕ) :
    johnsonOOCBound Λ v w lam =
      if lam = 0 then Λ / w else (Λ * johnsonPackingBound (v - 1) (w - 1) lam) / w := by rfl

@[simp] lemma johnsonOOCBound_zero (Λ v w : ℕ) : johnsonOOCBound Λ v w 0 = Λ / w := by rfl

lemma johnsonOOCBound_of_one_le {Λ v w lam : ℕ} (hlam : 1 ≤ lam) :
    johnsonOOCBound Λ v w lam = (Λ * johnsonPackingBound (v - 1) (w - 1) lam) / w := by
  rw [johnsonOOCBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma cast_nat_div_le_div {a b : ℕ} (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)

private lemma mul_choose_sub_cast {n t : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((n - 1).choose t : ℝ) = ((t + 1 : ℕ) : ℝ) * (n.choose (t + 1) : ℝ) := by
  exact_mod_cast (by
    simpa [Nat.sub_add_cancel hn, mul_comm] using Nat.add_one_mul_choose_eq (n - 1) t)

/-- Real binomial relaxation of `johnsonPackingBound` for `1 ≤ t ≤ k`. -/
theorem johnsonPackingBound_le_choose_div {v k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    (johnsonPackingBound v k t : ℝ) ≤ (v.choose t : ℝ) / (k.choose t : ℝ) := by
  induction t generalizing v k with
  | zero => omega
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simpa [johnsonPackingBound_one] using cast_nat_div_le_div (by omega : 0 < k)
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have hk1 : 1 ≤ k := by omega
      rw [johnsonPackingBound_succ_of_one_le ht1]
      rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · have hih := ih ht1 (by omega : t ≤ k - 1) (v := v - 1) (k := k - 1)
        have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
        have h1 : ((v * johnsonPackingBound (v - 1) (k - 1) t / k : ℕ) : ℝ) ≤
            (v : ℝ) * (johnsonPackingBound (v - 1) (k - 1) t : ℝ) / (k : ℝ) := by
          calc ((v * johnsonPackingBound (v - 1) (k - 1) t / k : ℕ) : ℝ)
              ≤ ((v * johnsonPackingBound (v - 1) (k - 1) t : ℕ) : ℝ) / (k : ℝ) :=
                cast_nat_div_le_div hk1
            _ = (v : ℝ) * (johnsonPackingBound (v - 1) (k - 1) t : ℝ) / (k : ℝ) := by push_cast; rfl
        calc ((v * johnsonPackingBound (v - 1) (k - 1) t / k : ℕ) : ℝ)
            ≤ (v : ℝ) * (johnsonPackingBound (v - 1) (k - 1) t : ℝ) / (k : ℝ) := h1
          _ ≤ (v : ℝ) * (((v - 1).choose t : ℝ) / ((k - 1).choose t : ℝ)) / (k : ℝ) := by gcongr
          _ = ((v : ℝ) * ((v - 1).choose t : ℝ)) / ((k : ℝ) * ((k - 1).choose t : ℝ)) := by ring
          _ = (((t + 1 : ℕ) : ℝ) * (v.choose (t + 1) : ℝ)) /
                (((t + 1 : ℕ) : ℝ) * (k.choose (t + 1) : ℝ)) := by
              rw [mul_choose_sub_cast (Nat.pos_of_ne_zero hv0), mul_choose_sub_cast hk1]
          _ = (v.choose (t + 1) : ℝ) / (k.choose (t + 1) : ℝ) := by
              field_simp [ht1_pos.ne']

/-- Exact product identity for `(Λ * T).choose (lam + 1) / (T * w.choose (lam + 1))`
when `[NeZero Λ]`, `[NeZero T]`, and `lam < w`. -/
theorem natCast_choose_succ_div_mul_choose_succ (Λ T : ℕ) [NeZero Λ] [NeZero T] {w lam : ℕ}
    (hlw : lam < w) :
    ((Λ * T).choose (lam + 1) : ℝ) / ((T : ℝ) * (w.choose (lam + 1) : ℝ)) =
      ((Λ : ℝ) * ∏ i ∈ Finset.range lam, (((Λ * T : ℕ) : ℝ) - ((i : ℝ) + 1))) /
        (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ))) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hcw_pos : (0 : ℝ) < (w.choose (lam + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hlw)
  have hdesc_cast : ∀ {n m : ℕ}, m ≤ n →
      (∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ))) = (n.choose m : ℝ) * (m ! : ℝ) := by
    intro n m hmn
    have h1 : (∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ))) = ((n.descFactorial m : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Nat.cast_sub (by rw [Finset.mem_range] at hi; omega)]
    have h2 : (n.descFactorial m : ℝ) = (n.choose m : ℝ) * (m ! : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n m).trans (mul_comm _ _)
    exact h1.trans h2
  have hdw := hdesc_cast (Nat.succ_le_of_lt hlw)
  have hprod_ne : (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ))) ≠ 0 := by
    rw [hdw]; positivity
  by_cases hlamT : lam + 1 ≤ Λ * T
  · have hdv := hdesc_cast hlamT
    have hsplit : (∏ i ∈ Finset.range (lam + 1), (((Λ * T : ℕ) : ℝ) - (i : ℝ))) =
        ((Λ * T : ℕ) : ℝ) * ∏ i ∈ Finset.range lam, (((Λ * T : ℕ) : ℝ) - ((i : ℝ) + 1)) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
      exact congrArg (((Λ * T : ℕ) : ℝ) * ·)
        (Finset.prod_congr rfl fun i _ ↦ by push_cast; ring)
    rw [div_eq_div_iff (mul_pos hTpos hcw_pos).ne' hprod_ne, hdw]
    have hnum : ((Λ * T).choose (lam + 1) : ℝ) * ((lam + 1)! : ℝ) =
        ((Λ : ℝ) * (T : ℝ)) * ∏ i ∈ Finset.range lam, (((Λ * T : ℕ) : ℝ) - ((i : ℝ) + 1)) := by
      rw [← hdv, hsplit, Nat.cast_mul]
    calc ((Λ * T).choose (lam + 1) : ℝ) * ((w.choose (lam + 1) : ℝ) * ((lam + 1)! : ℝ))
        = (((Λ * T).choose (lam + 1) : ℝ) * ((lam + 1)! : ℝ)) * (w.choose (lam + 1) : ℝ) := by
          ring
      _ = ((Λ : ℝ) * ∏ i ∈ Finset.range lam, (((Λ * T : ℕ) : ℝ) - ((i : ℝ) + 1))) *
            ((T : ℝ) * (w.choose (lam + 1) : ℝ)) := by rw [hnum]; ring
  · have hzero_c : (Λ * T).choose (lam + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hpos_v : 1 ≤ Λ * T := Nat.mul_pos (NeZero.pos Λ) (NeZero.pos T)
    have hmem : Λ * T - 1 ∈ Finset.range lam := Finset.mem_range.mpr (by omega)
    have hzero_p : (∏ i ∈ Finset.range lam, (((Λ * T : ℕ) : ℝ) - ((i : ℝ) + 1))) = 0 :=
      Finset.prod_eq_zero hmem (by
        have hsub : (((Λ * T - 1 : ℕ) : ℝ) + 1) = ((Λ * T : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hpos_v
        rw [hsub, sub_self])
    rw [hzero_c, hzero_p]; simp

/-- Real binomial relaxation of `johnsonOOCBound` (`[NeZero Λ]`, `[NeZero T]`, `lam < w`). -/
theorem johnsonOOCBound_le_choose_div (Λ T : ℕ) [NeZero Λ] [NeZero T] {w lam : ℕ}
    (hlw : lam < w) :
    (johnsonOOCBound Λ (Λ * T) w lam : ℝ) ≤
      ((Λ * T).choose (lam + 1) : ℝ) / ((T : ℝ) * (w.choose (lam + 1) : ℝ)) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hwpos : 0 < w := by omega
  rcases eq_or_ne lam 0 with rfl | hlam0
  · rw [johnsonOOCBound_zero, Nat.choose_one_right, Nat.choose_one_right, Nat.cast_mul]
    calc ((Λ / w : ℕ) : ℝ) ≤ (Λ : ℝ) / (w : ℝ) := cast_nat_div_le_div hwpos
      _ = ((Λ : ℝ) * (T : ℝ)) / ((T : ℝ) * (w : ℝ)) := by field_simp [hTpos.ne']
  · have hlam1 : 1 ≤ lam := Nat.pos_of_ne_zero hlam0
    have hv1 : 1 ≤ Λ * T := Nat.mul_pos (NeZero.pos Λ) (NeZero.pos T)
    rw [johnsonOOCBound_of_one_le hlam1]
    have hjb := johnsonPackingBound_le_choose_div (v := Λ * T - 1) hlam1 (by omega : lam ≤ w - 1)
    have hcw_pos : (0 : ℝ) < (w.choose (lam + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hlw)
    have hl1_pos : (0 : ℝ) < ((lam + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos lam)
    calc (((Λ * johnsonPackingBound (Λ * T - 1) (w - 1) lam / w : ℕ) : ℝ))
        ≤ ((Λ * johnsonPackingBound (Λ * T - 1) (w - 1) lam : ℕ) : ℝ) / (w : ℝ) :=
          cast_nat_div_le_div hwpos
      _ = (Λ : ℝ) * (johnsonPackingBound (Λ * T - 1) (w - 1) lam : ℝ) / (w : ℝ) := by
          push_cast; rfl
      _ ≤ (Λ : ℝ) * (((Λ * T - 1).choose lam : ℝ) / ((w - 1).choose lam : ℝ)) / (w : ℝ) := by
          gcongr
      _ = (((Λ * T : ℕ) : ℝ) * ((Λ * T - 1).choose lam : ℝ)) /
            ((T : ℝ) * ((w : ℝ) * ((w - 1).choose lam : ℝ))) := by
          rw [Nat.cast_mul]; field_simp [hTpos.ne']
      _ = (((lam + 1 : ℕ) : ℝ) * ((Λ * T).choose (lam + 1) : ℝ)) /
            ((T : ℝ) * (((lam + 1 : ℕ) : ℝ) * (w.choose (lam + 1) : ℝ))) := by
          rw [mul_choose_sub_cast hv1, mul_choose_sub_cast hwpos]
      _ = ((Λ * T).choose (lam + 1) : ℝ) / ((T : ℝ) * (w.choose (lam + 1) : ℝ)) := by
          field_simp [hl1_pos.ne', hTpos.ne', hcw_pos.ne']

/-- Real product relaxation of `johnsonOOCBound`. -/
theorem johnsonOOCBound_le_prod (Λ T : ℕ) [NeZero Λ] [NeZero T] {w lam : ℕ} (hlw : lam < w) :
    (johnsonOOCBound Λ (Λ * T) w lam : ℝ) ≤
      ((Λ : ℝ) * ∏ i ∈ Finset.range lam, (((Λ * T : ℕ) : ℝ) - ((i : ℝ) + 1))) /
        (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ))) :=
  (johnsonOOCBound_le_choose_div Λ T hlw).trans_eq
    (natCast_choose_succ_div_mul_choose_succ Λ T hlw)

/-- Nested-floor Johnson bound for `t`-packings: for `1 ≤ t ≤ k`,
`Finset.packingNum V k t ≤ johnsonPackingBound (Fintype.card V) k t`. -/
theorem packingNum_le_johnsonPackingBound (V : Type*) [Fintype V] {k t : ℕ} (ht : 1 ≤ t)
    (htk : t ≤ k) : packingNum V k t ≤ johnsonPackingBound (Fintype.card V) k t := by
  induction t generalizing V k with
  | zero => omega
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [johnsonPackingBound_one]
      have hmul := packingNum_mul_choose_le V k 1
      rw [Nat.choose_one_right, Nat.choose_one_right] at hmul
      exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr hmul
    · classical
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      obtain ⟨B, hB, hcard⟩ := exists_isTPacking_card_eq_packingNum V k (t + 1)
      rw [← hcard, johnsonPackingBound_succ_of_one_le ht1]
      refine (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr ?_
      have hdouble : #B * k = ∑ x : V, #(B.filter (x ∈ ·)) := by
        calc #B * k = ∑ β ∈ B, #β := by
              rw [sum_congr rfl fun β hβ ↦ hB.card_block hβ, sum_const, smul_eq_mul]
          _ = ∑ β ∈ B, ∑ x : V, if x ∈ β then 1 else 0 := sum_congr rfl fun _ _ ↦ by simp
          _ = ∑ x : V, ∑ β ∈ B, if x ∈ β then 1 else 0 := sum_comm
          _ = ∑ x : V, #(B.filter (x ∈ ·)) := sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
      have hlink : ∀ x : V,
          #(B.filter (x ∈ ·)) ≤ johnsonPackingBound (Fintype.card V - 1) (k - 1) t := by
        intro x
        let Vx := {y : V // y ≠ x}
        let f : Finset V → Finset Vx := fun β ↦ (β.erase x).subtype (· ≠ x)
        have hcard_Vx : Fintype.card Vx = Fintype.card V - 1 := by simp [Vx]
        have hf_sub : ∀ β : Finset V, (f β).map ⟨Subtype.val, Subtype.val_injective⟩ =
            β.erase x := fun β ↦ by
          ext y
          simp only [f, mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
            exists_and_right, exists_eq_right, mem_erase, ne_eq]
          tauto
        have hf_inj : Set.InjOn f (B.filter (x ∈ ·)) := fun β₁ h₁ β₂ h₂ heq ↦ by
          have herase : β₁.erase x = β₂.erase x := by rw [← hf_sub β₁, ← hf_sub β₂, heq]
          rw [← insert_erase (mem_filter.mp h₁).2, ← insert_erase (mem_filter.mp h₂).2, herase]
        have hBx : ((B.filter (x ∈ ·)).image f).IsTPacking t (Fintype.card Vx) (k - 1) := by
          rw [isTPacking_iff_pairwise_inter_card_lt]
          refine ⟨rfl, fun γ hγ ↦ ?_, fun γ₁ h₁ γ₂ h₂ hne ↦ ?_⟩
          · rcases mem_image.mp hγ with ⟨β, hβ, rfl⟩
            rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hf_sub,
              card_erase_of_mem (mem_filter.mp hβ).2, hB.card_block (mem_filter.mp hβ).1]
          · rcases mem_image.mp h₁ with ⟨β₁, hβ₁, rfl⟩
            rcases mem_image.mp h₂ with ⟨β₂, hβ₂, rfl⟩
            rw [mem_filter] at hβ₁ hβ₂
            have him : (f β₁ ∩ f β₂).map ⟨Subtype.val, Subtype.val_injective⟩ =
                (β₁ ∩ β₂).erase x := by
              ext y
              simp only [mem_map, mem_inter, f, mem_subtype, Function.Embedding.coeFn_mk,
                Subtype.exists, exists_and_right, exists_eq_right, mem_erase, ne_eq]
              tauto
            have hlt := hB.card_inter_lt_of_ne hβ₁.1 hβ₂.1 fun h ↦ hne (congrArg f h)
            have hc : #(f β₁ ∩ f β₂) = #(β₁ ∩ β₂) - 1 := by
              rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, him,
                card_erase_of_mem (mem_inter.mpr ⟨hβ₁.2, hβ₂.2⟩)]
            omega
        calc #(B.filter (x ∈ ·)) = #((B.filter (x ∈ ·)).image f) :=
              (card_image_of_injOn hf_inj).symm
          _ ≤ packingNum Vx (k - 1) t := hBx.card_le_packingNum
          _ ≤ johnsonPackingBound (Fintype.card Vx) (k - 1) t :=
              ih (V := Vx) (k := k - 1) ht1 (by omega)
          _ = johnsonPackingBound (Fintype.card V - 1) (k - 1) t := by rw [hcard_Vx]
      calc #B * k = ∑ x : V, #(B.filter (x ∈ ·)) := hdouble
        _ ≤ ∑ _x : V, johnsonPackingBound (Fintype.card V - 1) (k - 1) t :=
            sum_le_sum fun x _ ↦ hlink x
        _ = Fintype.card V * johnsonPackingBound (Fintype.card V - 1) (k - 1) t := by simp

/-! ### 2. General Group OOCs, Second-Coordinate OOCs, and Binary 1-D OOCs -/

section GroupOOCDefs

/-- A family `C : Finset (Finset V)` of `w`-subsets of `V` is a *`G`-optical orthogonal code*
if every `c ∈ C` has cardinality `w`, every nontrivial translate overlap `#(c ∩ g • c)`
(`g ≠ 1`) is `≤ lam`, and every cross-translate overlap `#(c ∩ g • c')` (`c ≠ c'`) is `≤ lam`. -/
def IsGroupOOC (G : Type*) [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    (w lam : ℕ) (C : Finset (Finset V)) : Prop :=
  (∀ c ∈ C, #c = w) ∧
    (∀ c ∈ C, ∀ g : G, g ≠ 1 → #(c ∩ g • c) ≤ lam) ∧
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ g : G, #(c ∩ g • c') ≤ lam)

lemma isGroupOOC_def (G : Type*) [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    (w lam : ℕ) (C : Finset (Finset V)) :
    IsGroupOOC G w lam C =
      ((∀ c ∈ C, #c = w) ∧ (∀ c ∈ C, ∀ g : G, g ≠ 1 → #(c ∩ g • c) ≤ lam) ∧
        (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ g : G, #(c ∩ g • c') ≤ lam)) := by rfl

@[simp, grind =]
lemma isGroupOOC_iff {G : Type*} [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    {w lam : ℕ} {C : Finset (Finset V)} :
    IsGroupOOC G w lam C ↔
      (∀ c ∈ C, #c = w) ∧ (∀ c ∈ C, ∀ g : G, g ≠ 1 → #(c ∩ g • c) ≤ lam) ∧
        (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ g : G, #(c ∩ g • c') ≤ lam) := by rfl

lemma isGroupOOC_empty (G : Type*) [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    (w lam : ℕ) : IsGroupOOC G w lam (∅ : Finset (Finset V)) := by
  rw [isGroupOOC_iff]
  exact ⟨fun _ h ↦ False.elim (notMem_empty _ h), fun _ h ↦ False.elim (notMem_empty _ h),
    fun _ h ↦ False.elim (notMem_empty _ h)⟩

lemma IsGroupOOC.subset {G : Type*} [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    {w lam : ℕ} {C₁ C₂ : Finset (Finset V)} (hC₂ : IsGroupOOC G w lam C₂) (hsub : C₁ ⊆ C₂) :
    IsGroupOOC G w lam C₁ := by
  rw [isGroupOOC_iff] at hC₂ ⊢
  exact ⟨fun c hc ↦ hC₂.1 c (hsub hc), fun c hc g hg ↦ hC₂.2.1 c (hsub hc) g hg,
    fun c hc c' hc' hne g ↦ hC₂.2.2 c (hsub hc) c' (hsub hc') hne g⟩

lemma IsGroupOOC.card_block {G : Type*} [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    {w lam : ℕ} {C : Finset (Finset V)} (hC : IsGroupOOC G w lam C) {c : Finset V} (hc : c ∈ C) :
    #c = w := (isGroupOOC_iff.mp hC).1 c hc

lemma IsGroupOOC.isTSeparated {G : Type*} [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    {w lam : ℕ} {C : Finset (Finset V)} (hC : IsGroupOOC G w lam C) {c : Finset V} (hc : c ∈ C) :
    IsTSeparated G (lam + 1) c :=
  fun g hg ↦ Nat.lt_succ_of_le ((isGroupOOC_iff.mp hC).2.1 c hc g hg)

private lemma map_smul_finset_of_equiv {G G' V W : Type*} [Group G] [Group G']
    [DecidableEq V] [DecidableEq W] [MulAction G V] [MulAction G' W]
    (eG : G ≃* G') (eV : V ≃ W) (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x)
    (g : G) (β : Finset V) :
    (g • β).map eV.toEmbedding = eG g • β.map eV.toEmbedding := by
  ext y; simp only [mem_map, Equiv.coe_toEmbedding, mem_smul_finset]
  exact ⟨fun ⟨_, ⟨x, hx, hax⟩, hay⟩ ↦ ⟨eV x, ⟨x, hx, rfl⟩, by rw [← he, hax, hay]⟩,
    fun ⟨_, ⟨x, hx, hbx⟩, hby⟩ ↦ ⟨g • x, ⟨x, hx, rfl⟩, by rw [he, hbx, hby]⟩⟩

/-- Transporting a block family along an equivariant bijection preserves `IsGroupOOC`. -/
theorem isGroupOOC_map_iff {G G' V W : Type*} [Group G] [Group G']
    [DecidableEq V] [DecidableEq W] [MulAction G V] [MulAction G' W]
    (eG : G ≃* G') (eV : V ≃ W) (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x)
    {w lam : ℕ} {C : Finset (Finset V)} :
    IsGroupOOC G' w lam (C.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding) ↔
      IsGroupOOC G w lam C := by
  rw [isGroupOOC_iff, isGroupOOC_iff]
  simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  have hinter : ∀ (c₁ c₂ : Finset V) (g : G),
      #(c₁.map eV.toEmbedding ∩ eG g • c₂.map eV.toEmbedding) = #(c₁ ∩ g • c₂) := fun c₁ c₂ g ↦ by
    rw [← map_smul_finset_of_equiv eG eV he, ← map_inter, card_map]
  have hinter' : ∀ (c₁ c₂ : Finset V) (g' : G'),
      #(c₁.map eV.toEmbedding ∩ g' • c₂.map eV.toEmbedding) = #(c₁ ∩ eG.symm g' • c₂) :=
    fun c₁ c₂ g' ↦ by
      simpa only [eG.apply_symm_apply] using hinter c₁ c₂ (eG.symm g')
  refine and_congr (forall₂_congr fun _ _ ↦ by rw [card_map]) (and_congr ?_ ?_)
  · refine forall₂_congr fun c _ ↦ ⟨fun h g hg ↦ ?_, fun h g' hg' ↦ ?_⟩
    · simpa [hinter] using h (eG g) fun h1 ↦ hg (eG.injective (h1.trans (map_one eG).symm))
    · rw [hinter']
      exact h (eG.symm g') fun h0 ↦ hg' (eG.symm.injective (h0.trans (map_one eG.symm).symm))
  · refine forall₂_congr fun c₁ _ ↦ forall₂_congr fun c₂ _ ↦ ⟨fun h hne g ↦ ?_, fun h hne g' ↦ ?_⟩
    · simpa [hinter] using h (fun heq ↦ hne ((map_injective eV.toEmbedding) heq)) (eG g)
    · rw [hinter']; exact h (fun heq ↦ hne (congrArg _ heq)) (eG.symm g')

/-- Maximum cardinality of a `G`-OOC of `w`-subsets of `V` with correlation bound `lam`. -/
noncomputable def groupOOCMaxCard (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (w lam : ℕ) : ℕ :=
  by classical
  exact (((univ : Finset V).powersetCard w).powerset.filter
    (fun C ↦ IsGroupOOC G w lam C)).sup card

lemma groupOOCMaxCard_def (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (w lam : ℕ) :
    groupOOCMaxCard G V w lam =
      by classical
      exact (((univ : Finset V).powersetCard w).powerset.filter
        (fun C ↦ IsGroupOOC G w lam C)).sup card := by rfl

theorem exists_isGroupOOC_card_eq (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (w lam : ℕ) :
    ∃ C : Finset (Finset V), IsGroupOOC G w lam C ∧ #C = groupOOCMaxCard G V w lam := by
  classical
  let S := ((univ : Finset V).powersetCard w).powerset.filter (fun C ↦ IsGroupOOC G w lam C)
  obtain ⟨C, hC, hsup⟩ := exists_mem_eq_sup S
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), isGroupOOC_empty G w lam⟩⟩ card
  exact ⟨C, (mem_filter.mp hC).2, hsup.symm.trans (groupOOCMaxCard_def G V w lam).symm⟩

theorem IsGroupOOC.card_le_groupOOCMaxCard {G V : Type*} [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] {w lam : ℕ} {C : Finset (Finset V)} (hC : IsGroupOOC G w lam C) :
    #C ≤ groupOOCMaxCard G V w lam := by
  classical
  rw [groupOOCMaxCard_def]
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr fun c hc ↦
    mem_powersetCard.mpr ⟨subset_univ c, hC.card_block hc⟩, hC⟩)

theorem groupOOCMaxCard_eq_iff (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (w lam M : ℕ) :
    groupOOCMaxCard G V w lam = M ↔
      (∃ C : Finset (Finset V), IsGroupOOC G w lam C ∧ #C = M) ∧
      (∀ C : Finset (Finset V), IsGroupOOC G w lam C → #C ≤ M) := by
  refine ⟨?_, fun ⟨⟨_, hC, hcard⟩, hub⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨exists_isGroupOOC_card_eq G V w lam, fun _ hC ↦ hC.card_le_groupOOCMaxCard⟩
  · obtain ⟨C₀, hC₀, hcard₀⟩ := exists_isGroupOOC_card_eq G V w lam
    exact le_antisymm (hcard₀ ▸ hub C₀ hC₀) (hcard ▸ hC.card_le_groupOOCMaxCard)

/-- `groupOOCMaxCard` is invariant under equivariant bijections. -/
theorem groupOOCMaxCard_congr {G G' V W : Type*} [Group G] [Group G'] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [MulAction G V] [MulAction G' W]
    (eG : G ≃* G') (eV : V ≃ W) (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x)
    (w lam : ℕ) :
    groupOOCMaxCard G' W w lam = groupOOCMaxCard G V w lam := by
  have he' : ∀ (g' : G') (y : W), eV.symm (g' • y) = eG.symm g' • eV.symm y := fun g' y ↦
    eV.injective (by rw [eV.apply_symm_apply, he, eG.apply_symm_apply, eV.apply_symm_apply])
  refine le_antisymm ?_ ?_
  · obtain ⟨C', hC', hcard⟩ := exists_isGroupOOC_card_eq G' W w lam
    simpa [hcard] using ((isGroupOOC_map_iff eG.symm eV.symm he').mpr hC').card_le_groupOOCMaxCard
  · obtain ⟨C, hC, hcard⟩ := exists_isGroupOOC_card_eq G V w lam
    simpa [hcard] using ((isGroupOOC_map_iff eG eV he).mpr hC).card_le_groupOOCMaxCard

/-- Equivalence between `IsGroupOOC (secondCoordShiftGroup I T)` and `IsSecondCoordOOCSupport T`. -/
theorem isGroupOOC_secondCoordShiftGroup_iff_isSecondCoordOOCSupport {I : Type*} [DecidableEq I]
    {T w lam : ℕ} {C : Finset (Finset (I × ZMod T))} :
    IsGroupOOC (secondCoordShiftGroup I T) w lam C ↔ IsSecondCoordOOCSupport T w lam C := by
  classical
  rw [isGroupOOC_iff, isSecondCoordOOCSupport_iff]
  refine and_congr_right fun _ ↦ ?_
  rcases isEmpty_or_nonempty I with hI | hI
  · have hzero : ∀ c : Finset (I × ZMod T), c = ∅ := fun c ↦
      eq_empty_iff_forall_notMem.mpr fun p _ ↦ IsEmpty.false p.1
    simp [hzero]
  · let e := secondCoordShiftGroupMulEquiv I T
    have hsmul : ∀ (a : ZMod T) (c : Finset (I × ZMod T)),
        (secondCoordShiftHom I T (Multiplicative.ofAdd a)) • c =
          e (Multiplicative.ofAdd a) • c := fun a c ↦ by
      ext p; simp only [mem_smul_finset]
      exact ⟨fun ⟨q, hq, hqp⟩ ↦ ⟨q, hq, by
          simpa [e, secondCoordShiftGroupMulEquiv_smul] using hqp⟩,
        fun ⟨q, hq, hqp⟩ ↦ ⟨q, hq, by
          simpa [e, secondCoordShiftGroupMulEquiv_smul] using hqp⟩⟩
    refine and_congr ⟨fun h c hc a ha ↦ ?_, fun h c hc g hg ↦ ?_⟩
      ⟨fun h c hc c' hc' hne a ↦ ?_, fun h c hc c' hc' hne g ↦ ?_⟩
    · rw [hsmul]; exact h c hc (e (Multiplicative.ofAdd a)) fun h1 ↦
        ha (Multiplicative.ofAdd.injective (e.injective (h1.trans (map_one e).symm)))
    · obtain ⟨x, rfl⟩ := e.surjective g
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
      rw [← hsmul]
      exact h c hc a fun h0 ↦ hg (by rw [h0, ofAdd_zero, map_one])
    · rw [hsmul]; exact h c hc c' hc' hne (e (Multiplicative.ofAdd a))
    · obtain ⟨x, rfl⟩ := e.surjective g
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
      rw [← hsmul]; exact h c hc c' hc' hne a

end GroupOOCDefs

private lemma sum_val_mul_add_eq_card_inter {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (x y : A → ZMod 2) (a : A) :
    ∑ p : A, (x p).val * (y (p + a)).val =
      #(binarySupportEquiv A x ∩ (Multiplicative.ofAdd (-a)) • binarySupportEquiv A y) := by
  have himg : (Finset.univ : Finset A).filter (fun p ↦ x p ≠ 0 ∧ y (p + a) ≠ 0) =
      binarySupportEquiv A x ∩ (Multiplicative.ofAdd (-a)) • binarySupportEquiv A y := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_inter, mem_binarySupportEquiv, mem_smul_finset]
    refine ⟨fun ⟨hxp, hyp⟩ ↦ ⟨hxp, p + a, hyp, by change -a + (p + a) = p; abel⟩,
      fun ⟨hxp, q, hqy, hqp⟩ ↦ ?_⟩
    have hq' : -a + q = p := hqp
    exact ⟨hxp, (by calc q = (-a + q) + a := by abel
      _ = p + a := by rw [hq'] : q = p + a) ▸ hqy⟩
  rw [← himg, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hz : ∀ u v : ZMod 2, u.val * v.val = if u ≠ 0 ∧ v ≠ 0 then 1 else 0 := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> decide
  exact hz (x p) (y (p + a))

lemma isGroupOOC_multiplicative_iff_add {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] {w lam : ℕ} {C : Finset (A → ZMod 2)} :
    IsGroupOOC (Multiplicative A) w lam (C.image (binarySupportEquiv A)) ↔
      (∀ x ∈ C, hammingNorm x = w) ∧
        (∀ x ∈ C, ∀ a : A, a ≠ 0 → ∑ i : A, (x i).val * (x (i + a)).val ≤ lam) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : A, ∑ i : A, (x i).val * (y (i + a)).val ≤ lam) := by
  rw [isGroupOOC_iff]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    card_binarySupportEquiv]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro h x hx a ha
      rw [sum_val_mul_add_eq_card_inter]
      exact h x hx (Multiplicative.ofAdd (-a)) fun h1 ↦
        ha (neg_eq_zero.mp (Multiplicative.ofAdd.injective h1))
    · intro h x hx g hg
      simpa [sum_val_mul_add_eq_card_inter] using h x hx (-g.toAdd) fun h0 ↦
        hg (Multiplicative.toAdd.injective (neg_eq_zero.mp h0))
  · constructor
    · intro h x hx y hy hxy a
      rw [sum_val_mul_add_eq_card_inter]
      exact h x hx y hy ((binarySupportEquiv A).injective.ne hxy) (Multiplicative.ofAdd (-a))
    · intro h x hx y hy hne g
      simpa [sum_val_mul_add_eq_card_inter] using
        h x hx y hy (fun heq ↦ hne (congrArg _ heq)) (-g.toAdd)

/-- Binary-word equivalence between `IsSecondCoordOOC` and
`IsGroupOOC (secondCoordShiftGroup I T)`. -/
theorem isSecondCoordOOC_iff_isGroupOOC {I : Type*} [Fintype I] [DecidableEq I] {T w lam : ℕ}
    [NeZero T] {C : Finset ((I × ZMod T) → ZMod 2)} :
    IsSecondCoordOOC T w lam C ↔
      IsGroupOOC (secondCoordShiftGroup I T) w lam (C.image (binarySupportEquiv (I × ZMod T))) :=
  isSecondCoordOOC_iff_isSecondCoordOOCSupport.trans
    isGroupOOC_secondCoordShiftGroup_iff_isSecondCoordOOCSupport.symm

section OneDimOOC

/-- A binary code `C ⊆ ZMod v → ZMod 2` (`[NeZero v]`) is a *`(v, w, lam)` optical orthogonal code*
if every codeword has Hamming weight `w`, every cyclic autocorrelation (`a ≠ 0`) is `≤ lam`, and
every cyclic cross-correlation (`x ≠ y`) is `≤ lam`. -/
def IsOOC (v w lam : ℕ) [NeZero v] (C : Finset (ZMod v → ZMod 2)) : Prop :=
  (∀ x ∈ C, hammingNorm x = w) ∧
    (∀ x ∈ C, ∀ a : ZMod v, a ≠ 0 → ∑ i : ZMod v, (x i).val * (x (i + a)).val ≤ lam) ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : ZMod v, ∑ i : ZMod v, (x i).val * (y (i + a)).val ≤ lam)

lemma isOOC_def (v w lam : ℕ) [NeZero v] (C : Finset (ZMod v → ZMod 2)) :
    IsOOC v w lam C =
      ((∀ x ∈ C, hammingNorm x = w) ∧
        (∀ x ∈ C, ∀ a : ZMod v, a ≠ 0 → ∑ i : ZMod v, (x i).val * (x (i + a)).val ≤ lam) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : ZMod v,
          ∑ i : ZMod v, (x i).val * (y (i + a)).val ≤ lam)) := by rfl

@[simp, grind =]
lemma isOOC_iff {v w lam : ℕ} [NeZero v] {C : Finset (ZMod v → ZMod 2)} :
    IsOOC v w lam C ↔
      (∀ x ∈ C, hammingNorm x = w) ∧
        (∀ x ∈ C, ∀ a : ZMod v, a ≠ 0 → ∑ i : ZMod v, (x i).val * (x (i + a)).val ≤ lam) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : ZMod v,
          ∑ i : ZMod v, (x i).val * (y (i + a)).val ≤ lam) := by rfl

lemma isOOC_empty (v w lam : ℕ) [NeZero v] : IsOOC v w lam (∅ : Finset (ZMod v → ZMod 2)) := by
  rw [isOOC_iff]
  exact ⟨fun _ h ↦ False.elim (notMem_empty _ h), fun _ h ↦ False.elim (notMem_empty _ h),
    fun _ h ↦ False.elim (notMem_empty _ h)⟩

lemma IsOOC.subset {v w lam : ℕ} [NeZero v] {C₁ C₂ : Finset (ZMod v → ZMod 2)}
    (hC₂ : IsOOC v w lam C₂) (hsub : C₁ ⊆ C₂) : IsOOC v w lam C₁ := by
  rw [isOOC_iff] at hC₂ ⊢
  exact ⟨fun x hx ↦ hC₂.1 x (hsub hx), fun x hx a ha ↦ hC₂.2.1 x (hsub hx) a ha,
    fun x hx y hy hxy a ↦ hC₂.2.2 x (hsub hx) y (hsub hy) hxy a⟩

/-- Equivalence between 1-D binary OOCs and `Multiplicative (ZMod v)`-OOC support families via
`Coding.binarySupportEquiv`. -/
theorem isOOC_iff_isGroupOOC {v w lam : ℕ} [NeZero v] {C : Finset (ZMod v → ZMod 2)} :
    IsOOC v w lam C ↔
      IsGroupOOC (Multiplicative (ZMod v)) w lam (C.image (binarySupportEquiv (ZMod v))) :=
  isOOC_iff.trans isGroupOOC_multiplicative_iff_add.symm

/-- Inverse-support equivalence for 1-D binary OOCs. -/
theorem isOOC_image_binarySupportEquiv_symm_iff {v w lam : ℕ} [NeZero v]
    {C : Finset (Finset (ZMod v))} :
    IsOOC v w lam (C.image (binarySupportEquiv (ZMod v)).symm) ↔
      IsGroupOOC (Multiplicative (ZMod v)) w lam C := by
  have himg : (C.image (binarySupportEquiv (ZMod v)).symm).image (binarySupportEquiv (ZMod v)) =
      C := by ext S; simp
  rw [isOOC_iff_isGroupOOC, himg]

/-- Maximum cardinality $\Phi(v, w, \lambda)$ of a `(v, w, lam)` OOC (`0` at `v = 0`). -/
noncomputable def oocMaxCard (v w lam : ℕ) : ℕ :=
  if hv : v = 0 then 0 else
    let _ : NeZero v := ⟨hv⟩
    by
      classical
      exact (Finset.univ.filter fun C : Finset (ZMod v → ZMod 2) ↦ IsOOC v w lam C).sup card

@[simp] lemma oocMaxCard_zero (w lam : ℕ) : oocMaxCard 0 w lam = 0 := by rfl

lemma oocMaxCard_def (v w lam : ℕ) [NeZero v] :
    oocMaxCard v w lam =
      by
        classical
        exact (Finset.univ.filter fun C : Finset (ZMod v → ZMod 2) ↦ IsOOC v w lam C).sup
          card := by
  rw [oocMaxCard, dite_eq_right_of_eq_false (eq_false (NeZero.ne v))]

theorem exists_isOOC_card_eq (v w lam : ℕ) [NeZero v] :
    ∃ C : Finset (ZMod v → ZMod 2), IsOOC v w lam C ∧ #C = oocMaxCard v w lam := by
  classical
  let S := Finset.univ.filter fun C : Finset (ZMod v → ZMod 2) ↦ IsOOC v w lam C
  obtain ⟨C, hC, hsup⟩ := exists_mem_eq_sup S
    ⟨∅, mem_filter.mpr ⟨mem_univ _, isOOC_empty v w lam⟩⟩ card
  exact ⟨C, (mem_filter.mp hC).2, hsup.symm.trans (oocMaxCard_def v w lam).symm⟩

theorem IsOOC.card_le_oocMaxCard {v w lam : ℕ} [NeZero v] {C : Finset (ZMod v → ZMod 2)}
    (hC : IsOOC v w lam C) : #C ≤ oocMaxCard v w lam := by
  classical
  rw [oocMaxCard_def]; exact le_sup (mem_filter.mpr ⟨mem_univ _, hC⟩)

/-- Equality `oocMaxCard v w lam = groupOOCMaxCard (Multiplicative (ZMod v)) (ZMod v) w lam` for
`[NeZero v]`. -/
theorem oocMaxCard_eq_groupOOCMaxCard (v w lam : ℕ) [NeZero v] :
    oocMaxCard v w lam = groupOOCMaxCard (Multiplicative (ZMod v)) (ZMod v) w lam := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isOOC_card_eq v w lam
    calc oocMaxCard v w lam = #C := hcard.symm
      _ = #(C.image (binarySupportEquiv (ZMod v))) :=
          (card_image_of_injective C (binarySupportEquiv (ZMod v)).injective).symm
      _ ≤ _ := (isOOC_iff_isGroupOOC.mp hC).card_le_groupOOCMaxCard
  · obtain ⟨C, hC, hcard⟩ :=
      exists_isGroupOOC_card_eq (Multiplicative (ZMod v)) (ZMod v) w lam
    calc groupOOCMaxCard (Multiplicative (ZMod v)) (ZMod v) w lam = #C := hcard.symm
      _ = #(C.image (binarySupportEquiv (ZMod v)).symm) :=
          (card_image_of_injective C (binarySupportEquiv (ZMod v)).symm.injective).symm
      _ ≤ oocMaxCard v w lam := (isOOC_image_binarySupportEquiv_symm_iff.mpr hC).card_le_oocMaxCard

end OneDimOOC

/-! ### 3. Orbit-Packing Correspondence and Packing Identities -/

section OrbitPackingEquivalence

/-- General orbit-packing correspondence: for `lam < w`, `C` is a `G`-OOC iff its `G`-orbit
union `C.biUnion fun c ↦ univ.image (· • c)` is a free `G`-invariant
`(lam + 1)`-`(card V, w, 1)`-packing with `card G * #C` blocks. -/
theorem isGroupOOC_iff_isFreeInvariantTPacking_biUnion {G V : Type*} [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] [MulAction G V] {w lam : ℕ} (hlw : lam < w)
    {C : Finset (Finset V)} :
    IsGroupOOC G w lam C ↔
      (C.biUnion fun c ↦ (univ : Finset G).image (· • c)).IsFreeInvariantTPacking
          G (lam + 1) (Fintype.card V) w ∧
        #(C.biUnion fun c ↦ (univ : Finset G).image (· • c)) = Fintype.card G * #C := by
  have hBeq : (C.biUnion fun c ↦ (univ : Finset G).image (· • c)) =
      (C ×ˢ (univ : Finset G)).image (fun p ↦ p.2 • p.1) := by
    ext β
    simp only [mem_biUnion, mem_image, mem_product, mem_univ, and_true, true_and, Prod.exists]
    tauto
  constructor
  · intro hC
    have hC' := isGroupOOC_iff.mp hC
    have hinter : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ g₁ g₂ : G, (c₁, g₁) ≠ (c₂, g₂) →
        #(g₁ • c₁ ∩ g₂ • c₂) ≤ lam := fun c₁ hc₁ c₂ hc₂ g₁ g₂ hne ↦ by
      rw [show g₁ • c₁ ∩ g₂ • c₂ = g₁ • (c₁ ∩ (g₁⁻¹ * g₂) • c₂) by
        rw [smul_finset_inter, ← mul_smul, mul_inv_cancel_left], card_smul_finset]
      rcases eq_or_ne c₁ c₂ with rfl | hcne
      · exact hC'.2.1 c₁ hc₁ (g₁⁻¹ * g₂) fun h1 ↦ hne (Prod.ext rfl (inv_mul_eq_one.mp h1))
      · exact hC'.2.2 c₁ hc₁ c₂ hc₂ hcne (g₁⁻¹ * g₂)
    have hinj : Set.InjOn (fun p : Finset V × G ↦ p.2 • p.1) ↑(C ×ˢ (univ : Finset G)) :=
      fun p₁ hp₁ p₂ hp₂ heq ↦ by
        rw [mem_coe, mem_product] at hp₁ hp₂; by_contra hne
        have hle := hinter p₁.1 hp₁.1 p₂.1 hp₂.1 p₁.2 p₂.2 hne
        dsimp only at heq
        rw [heq, inter_self, card_smul_finset, hC.card_block hp₂.1] at hle; omega
    refine ⟨isFreeInvariantTPacking_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [isTPacking_iff_pairwise_inter_card_lt]
      refine ⟨rfl, fun β hβ ↦ ?_, fun β₁ h₁ β₂ h₂ hne ↦ ?_⟩
      · rw [hBeq] at hβ; rcases mem_image.mp hβ with ⟨⟨c, g⟩, hcg, rfl⟩
        rw [card_smul_finset, hC.card_block (mem_product.mp hcg).1]
      · rw [hBeq] at h₁ h₂
        rcases mem_image.mp h₁ with ⟨⟨c₁, g₁⟩, hcg₁, rfl⟩
        rcases mem_image.mp h₂ with ⟨⟨c₂, g₂⟩, hcg₂, rfl⟩
        exact Nat.lt_succ_of_le (hinter c₁ (mem_product.mp hcg₁).1 c₂ (mem_product.mp hcg₂).1
          g₁ g₂ fun h ↦ hne (by rw [h]))
    · intro h β hβ; rw [hBeq] at hβ ⊢
      rcases mem_image.mp hβ with ⟨⟨c, g⟩, hcg, rfl⟩
      exact mem_image.mpr ⟨(c, h * g), mem_product.mpr ⟨(mem_product.mp hcg).1, mem_univ _⟩,
        by dsimp only; rw [mul_smul]⟩
    · intro β hβ; rw [hBeq] at hβ
      rcases mem_image.mp hβ with ⟨⟨c, g⟩, hcg, rfl⟩
      have hcC : c ∈ C := (mem_product.mp hcg).1
      exact (Subgroup.eq_bot_iff_forall _).mpr fun h hh ↦ by
        rw [MulAction.mem_stabilizer_iff, ← mul_smul] at hh
        have heq := hinj (mem_coe.mpr (mem_product.mpr ⟨hcC, mem_univ (h * g)⟩))
          (mem_coe.mpr hcg) (show (fun p : Finset V × G ↦ p.2 • p.1) (c, h * g) =
            (fun p : Finset V × G ↦ p.2 • p.1) (c, g) from hh)
        exact mul_right_cancel ((one_mul g).trans (congrArg Prod.snd heq).symm) |>.symm
    · rw [hBeq, card_image_of_injOn hinj, card_product, card_univ, mul_comm]
  · rintro ⟨hB, hBcard⟩
    have hinj : Set.InjOn (fun p : Finset V × G ↦ p.2 • p.1) ↑(C ×ˢ (univ : Finset G)) := by
      rw [← card_image_iff, ← hBeq, hBcard, card_product, card_univ, mul_comm]
    have hmemB : ∀ {c : Finset V} {g : G},
        c ∈ C → g • c ∈ C.biUnion fun c ↦ (univ : Finset G).image (· • c) := fun {c g} hc ↦
      mem_biUnion.mpr ⟨c, hc, mem_image.mpr ⟨g, mem_univ g, rfl⟩⟩
    have hmem₁ : ∀ {c : Finset V},
        c ∈ C → c ∈ C.biUnion fun c ↦ (univ : Finset G).image (· • c) := fun {c} hc ↦ by
      simpa using hmemB (g := (1 : G)) hc
    rw [isGroupOOC_iff]
    refine ⟨fun c hc ↦ hB.card_block (hmem₁ hc), fun c hc g hg ↦ ?_,
      fun c hc c' hc' hne g ↦ ?_⟩
    · have hne' : c ≠ g • c := fun heq ↦ hg (by
        have heq' : (fun p : Finset V × G ↦ p.2 • p.1) (c, 1) =
            (fun p : Finset V × G ↦ p.2 • p.1) (c, g) := (one_smul G c).trans heq
        have h1g := hinj (mem_coe.mpr (mem_product.mpr ⟨hc, mem_univ (1 : G)⟩))
          (mem_coe.mpr (mem_product.mpr ⟨hc, mem_univ g⟩)) heq'
        exact (congrArg Prod.snd h1g).symm)
      exact Nat.lt_succ_iff.mp (hB.isTPacking.card_inter_lt_of_ne (hmem₁ hc) (hmemB hc) hne')
    · have hne' : c ≠ g • c' := fun heq ↦ hne (by
        have heq' : (fun p : Finset V × G ↦ p.2 • p.1) (c, 1) =
            (fun p : Finset V × G ↦ p.2 • p.1) (c', g) := (one_smul G c).trans heq
        have hcc' := hinj (mem_coe.mpr (mem_product.mpr ⟨hc, mem_univ (1 : G)⟩))
          (mem_coe.mpr (mem_product.mpr ⟨hc', mem_univ g⟩)) heq'
        exact congrArg Prod.fst hcc')
      exact Nat.lt_succ_iff.mp (hB.isTPacking.card_inter_lt_of_ne (hmem₁ hc) (hmemB hc') hne')

/-- Orbit-representative decomposition: any orbit-representative set `C` of a free `G`-invariant
`(lam + 1)`-`(card V, w, 1)`-packing `B'` reconstructs `B'` as `C.biUnion ...`, has
`#B' = Fintype.card G * #C`, and satisfies `IsGroupOOC G w lam C`. -/
theorem biUnion_orbitReps_of_isFreeInvariantTPacking {G V : Type*} [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] [MulAction G V] {w lam : ℕ}
    {B' C : Finset (Finset V)} (hB' : B'.IsFreeInvariantTPacking G (lam + 1) (Fintype.card V) w)
    (hC_sub : C ⊆ B') (hC_pair : (C : Set (Finset V)).Pairwise fun c₁ c₂ ↦ ∀ g : G, g • c₁ ≠ c₂)
    (hC_cov : ∀ b ∈ B', ∃ c ∈ C, ∃ g : G, g • c = b) :
    B' = (C.biUnion fun c ↦ (univ : Finset G).image (· • c)) ∧
      #B' = Fintype.card G * #C ∧ IsGroupOOC G w lam C := by
  have hBeq : B' = C.biUnion fun c ↦ (univ : Finset G).image (· • c) := by
    ext b; simp only [mem_biUnion, mem_image, mem_univ, true_and]
    exact ⟨hC_cov b, fun ⟨c, hc, g, hg⟩ ↦ hg ▸ hB'.smul_mem g (hC_sub hc)⟩
  have hBprod : B' = (C ×ˢ (univ : Finset G)).image (fun p ↦ p.2 • p.1) := by
    rw [hBeq]; ext b
    simp only [mem_biUnion, mem_image, mem_product, mem_univ, and_true, true_and, Prod.exists]
    tauto
  have hinj : Set.InjOn (fun p : Finset V × G ↦ p.2 • p.1) ↑(C ×ˢ (univ : Finset G)) := by
    rintro ⟨c₁, g₁⟩ hp₁ ⟨c₂, g₂⟩ hp₂ heq
    rw [mem_coe, mem_product] at hp₁ hp₂; dsimp only at heq
    have hmove : (g₂⁻¹ * g₁) • c₁ = c₂ := by rw [mul_smul, heq, inv_smul_smul]
    obtain rfl : c₁ = c₂ := by
      by_contra hne; exact hC_pair hp₁.1 hp₂.1 hne (g₂⁻¹ * g₁) hmove
    have hmem : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G c₁ := MulAction.mem_stabilizer_iff.mpr hmove
    rw [hB'.stabilizer_eq_bot (hC_sub hp₁.1), Subgroup.mem_bot, inv_mul_eq_one] at hmem
    exact Prod.ext rfl hmem.symm
  refine ⟨hBeq, by rw [hBprod, card_image_of_injOn hinj, card_product, card_univ, mul_comm],
    isGroupOOC_iff.mpr ⟨fun c hc ↦ hB'.card_block (hC_sub hc), fun c hc g hg ↦ ?_,
      fun c₁ hc₁ c₂ hc₂ hne g ↦ ?_⟩⟩
  · have hne' : c ≠ g • c := fun heq ↦ hg (by
      rw [← Subgroup.mem_bot, ← hB'.stabilizer_eq_bot (hC_sub hc), MulAction.mem_stabilizer_iff]
      exact heq.symm)
    exact Nat.lt_succ_iff.mp
      (hB'.isTPacking.card_inter_lt_of_ne (hC_sub hc) (hB'.smul_mem g (hC_sub hc)) hne')
  · have hne' : c₁ ≠ g • c₂ := fun heq ↦ hC_pair hc₂ hc₁ hne.symm g heq.symm
    exact Nat.lt_succ_iff.mp
      (hB'.isTPacking.card_inter_lt_of_ne (hC_sub hc₁) (hB'.smul_mem g (hC_sub hc₂)) hne')

/-- Existence of an orbit-representative `G`-OOC `C` reconstructing any free `G`-invariant
`(lam + 1)`-`(card V, w, 1)`-packing `B'`. -/
theorem exists_orbitReps_of_isFreeInvariantTPacking {G V : Type*} [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] [MulAction G V] {w lam : ℕ} {B' : Finset (Finset V)}
    (hB' : B'.IsFreeInvariantTPacking G (lam + 1) (Fintype.card V) w) :
    ∃ C : Finset (Finset V), C ⊆ B' ∧
      ((C : Set (Finset V)).Pairwise fun c₁ c₂ ↦ ∀ g : G, g • c₁ ≠ c₂) ∧
      (∀ b ∈ B', ∃ c ∈ C, ∃ g : G, g • c = b) ∧
      B' = (C.biUnion fun c ↦ (univ : Finset G).image (· • c)) ∧
      #B' = Fintype.card G * #C ∧ IsGroupOOC G w lam C := by
  classical
  let Q := MulAction.orbitRel.Quotient G hB'.isInvariant.subMulAction
  let _ : Fintype Q := Quotient.fintype _
  let rep : Q → Finset V := fun q ↦ (Quotient.out q).1
  let C : Finset (Finset V) := (univ : Finset Q).image rep
  have hC_sub : C ⊆ B' := fun c hc ↦ by
    rcases mem_image.mp hc with ⟨q, -, rfl⟩; exact (Quotient.out q).2
  have hC_pair : (C : Set (Finset V)).Pairwise fun c₁ c₂ ↦ ∀ g : G, g • c₁ ≠ c₂ := by
    intro c₁ hc₁ c₂ hc₂ hne g heq
    rcases mem_image.mp (mem_coe.mp hc₁) with ⟨q₁, -, rfl⟩
    rcases mem_image.mp (mem_coe.mp hc₂) with ⟨q₂, -, rfl⟩
    exact hne (congrArg rep ((Quotient.out_eq' q₁).symm.trans
      ((Quotient.sound (⟨g, Subtype.ext heq⟩ :
        MulAction.orbitRel G hB'.isInvariant.subMulAction (Quotient.out q₂)
          (Quotient.out q₁))).symm.trans (Quotient.out_eq' q₂))))
  have hC_cov : ∀ b ∈ B', ∃ c ∈ C, ∃ g : G, g • c = b := fun b hb ↦ by
    let q : Q := Quotient.mk'' ⟨b, hb⟩
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq' q).symm
    exact ⟨rep q, mem_image_of_mem _ (mem_univ q), g, congrArg Subtype.val hg⟩
  obtain ⟨hBeq, hBcard, hC⟩ :=
    biUnion_orbitReps_of_isFreeInvariantTPacking hB' hC_sub hC_pair hC_cov
  exact ⟨C, hC_sub, hC_pair, hC_cov, hBeq, hBcard, hC⟩

/-- Exact packing-number relation for finite groups:
`groupOOCMaxCard G V w lam * Fintype.card G = freeInvariantPackingNum G V w (lam + 1)`. -/
theorem groupOOCMaxCard_mul_card_eq_freeInvariantPackingNum (G V : Type*) [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] [MulAction G V] {w lam : ℕ} (hlw : lam < w) :
    groupOOCMaxCard G V w lam * Fintype.card G = freeInvariantPackingNum G V w (lam + 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hCcard⟩ := exists_isGroupOOC_card_eq G V w lam
    obtain ⟨hB, hBcard⟩ := (isGroupOOC_iff_isFreeInvariantTPacking_biUnion hlw).mp hC
    calc groupOOCMaxCard G V w lam * Fintype.card G = Fintype.card G * #C := by
          rw [hCcard, mul_comm]
      _ = #(C.biUnion fun c ↦ (univ : Finset G).image (· • c)) := hBcard.symm
      _ ≤ freeInvariantPackingNum G V w (lam + 1) := hB.card_le_freeInvariantPackingNum
  · obtain ⟨B', hB', hBcard⟩ := exists_isFreeInvariantTPacking_card_eq G V w (lam + 1)
    obtain ⟨C, -, -, -, -, hB'card, hC⟩ := exists_orbitReps_of_isFreeInvariantTPacking hB'
    calc freeInvariantPackingNum G V w (lam + 1) = #B' := hBcard.symm
      _ = #C * Fintype.card G := hB'card.trans (mul_comm _ _)
      _ ≤ groupOOCMaxCard G V w lam * Fintype.card G :=
          Nat.mul_le_mul_right _ hC.card_le_groupOOCMaxCard

/-- Exact packing-number relation for semiregular (`IsCancelSMul`) actions on nonempty finite
point sets (without `[Fintype G]`):
`groupOOCMaxCard G V w lam * Nat.card G = freeInvariantPackingNum G V w (lam + 1)`. -/
theorem groupOOCMaxCard_mul_eq_freeInvariantPackingNum (G V : Type*) [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V] [IsCancelSMul G V] [Nonempty V] {w lam : ℕ} (hlw : lam < w) :
    groupOOCMaxCard G V w lam * Nat.card G = freeInvariantPackingNum G V w (lam + 1) := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hfin : Finite G :=
    Finite.of_injective (fun g : G ↦ g • x₀) fun _ _ h ↦ IsCancelSMul.right_cancel _ _ x₀ h
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact groupOOCMaxCard_mul_card_eq_freeInvariantPackingNum G V hlw

private lemma smul_zmod_eq_image_add {v : ℕ} (a : ZMod v) (c : Finset (ZMod v)) :
    (Multiplicative.ofAdd a) • c = c.image (· + a) := by
  ext y; simp only [mem_smul_finset, mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by change a + x = y at h; rw [← h, add_comm]⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by change a + x = y; rw [← h, add_comm]⟩⟩

/-- `ZMod v` support specialization of the orbit-packing correspondence (`lam < w`). -/
theorem isGroupOOC_zmod_iff_isFreeInvariantTPacking_biUnion {v w lam : ℕ} [NeZero v]
    (hlw : lam < w) {C : Finset (Finset (ZMod v))} :
    IsGroupOOC (Multiplicative (ZMod v)) w lam C ↔
      (C.biUnion fun c ↦
          (univ : Finset (ZMod v)).image fun a ↦ c.image (· + a)).IsFreeInvariantTPacking
          (Multiplicative (ZMod v)) (lam + 1) v w ∧
        #(C.biUnion fun c ↦ (univ : Finset (ZMod v)).image fun a ↦ c.image (· + a)) = v * #C := by
  have himg : (C.biUnion fun c ↦ (univ : Finset (ZMod v)).image fun a ↦ c.image (· + a)) =
      C.biUnion fun c ↦ (univ : Finset (Multiplicative (ZMod v))).image (· • c) := by
    refine biUnion_congr rfl fun c _ ↦ ?_; ext β
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨Multiplicative.ofAdd a, (smul_zmod_eq_image_add a c).trans ha⟩,
      fun ⟨g, hg⟩ ↦ ⟨g.toAdd, (smul_zmod_eq_image_add g.toAdd c).symm.trans (by simpa using hg)⟩⟩
  rw [himg]
  have hGcard : Fintype.card (Multiplicative (ZMod v)) = v := by
    rw [Fintype.card_multiplicative, ZMod.card]
  simpa [ZMod.card, hGcard] using
    (isGroupOOC_iff_isFreeInvariantTPacking_biUnion (G := Multiplicative (ZMod v)) (V := ZMod v)
      hlw (C := C))

/-- Binary codeword specialization of the `ZMod v` orbit-packing correspondence (`lam < w`). -/
theorem isOOC_iff_isFreeInvariantTPacking_biUnion {v w lam : ℕ} [NeZero v] (hlw : lam < w)
    {C : Finset (ZMod v → ZMod 2)} :
    IsOOC v w lam C ↔
      ((C.image (binarySupportEquiv (ZMod v))).biUnion fun c ↦
          (univ : Finset (ZMod v)).image fun a ↦ c.image (· + a)).IsFreeInvariantTPacking
          (Multiplicative (ZMod v)) (lam + 1) v w ∧
        #((C.image (binarySupportEquiv (ZMod v))).biUnion fun c ↦
          (univ : Finset (ZMod v)).image fun a ↦ c.image (· + a)) = v * #C := by
  rw [isOOC_iff_isGroupOOC, isGroupOOC_zmod_iff_isFreeInvariantTPacking_biUnion hlw,
    card_image_of_injective C (binarySupportEquiv (ZMod v)).injective]

end OrbitPackingEquivalence

end Papers.arxiv_2610_10973
