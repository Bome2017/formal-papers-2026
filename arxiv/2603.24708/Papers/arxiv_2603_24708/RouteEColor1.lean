module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.ReturnTools
public import Papers.arxiv_2603_24708.RouteEMaps

/-!
# Appendix C.3 Color-1 First-Return Maps and Return Times

This module formalizes Propositions `\label{prop:R1-caseI}` and `\label{prop:R1-caseII}` from
Appendix C.3 of SangHyun Park's paper *"Hamilton decompositions of
the directed 3-torus: a return-map and odometer view"* (`arXiv:2603.24708`), under standard Lean
axioms:

- **Case I (`m ≥ 6` even)**: `routeET1CaseI`, `routeERho1CaseI`, `routeER1CaseI_firstReturn`
  (proved uniformly for all even `m ≥ 6` so it also applies to the primary direction assignment),
  and `sum_routeERho1CaseI`.
- **Case II (`m ≥ 10` even, covering `m ≥ 6`, `Even m`, `m % 6 = 4`)**: `routeET1CaseII`,
  `routeERho1CaseII`, `routeER1CaseII_firstReturn`, and `sum_routeERho1CaseII`.

## Main declarations

- `Papers.arxiv_2603_24708.routeET1CaseI`, `routeERho1CaseI`, `routeER1CaseI_firstReturn`,
  `sum_routeERho1CaseI`
- `Papers.arxiv_2603_24708.routeET1CaseII`, `routeERho1CaseII`, `routeER1CaseII_firstReturn`,
  `sum_routeERho1CaseII`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Proposition `\label{prop:R1-caseI}`: `routeET1CaseI`, `routeERho1CaseI`,
    `routeER1CaseI_firstReturn`, `sum_routeERho1CaseI`.
  - Proposition `\label{prop:R1-caseII}`: `routeET1CaseII`, `routeERho1CaseII`,
    `routeER1CaseII_firstReturn`, `sum_routeERho1CaseII`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Private `ZMod`, Segment, and Bulk-Run Helpers -/

section Helpers

private lemma v1 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m).val = 1 := zmod_val_one (by omega)
private lemma v2 {m : ℕ} (hm : 6 ≤ m) : (2 : ZMod m).val = 2 := zmod_val_two (by omega)
private lemma vN1 {m : ℕ} (hm : 6 ≤ m) : (-1 : ZMod m).val = m - 1 := zmod_val_neg_one (by omega)
private lemma vN2 {m : ℕ} (hm : 6 ≤ m) : (-2 : ZMod m).val = m - 2 := zmod_val_neg_two (by omega)

private lemma zmod_natCast_sub_three {m : ℕ} (hm : 6 ≤ m) : ((m - 3 : ℕ) : ZMod m) = -3 := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [show (3 : ZMod m) = ((3 : ℕ) : ZMod m) from by norm_num, ← Nat.cast_add,
    show m - 3 + 3 = m by omega, ZMod.natCast_self]
private lemma vN3 {m : ℕ} (hm : 6 ≤ m) : (-3 : ZMod m).val = m - 3 := by
  rw [← zmod_natCast_sub_three hm, ZMod.val_natCast_of_lt (by omega)]
private lemma zne0 {m : ℕ} {x : ZMod m} {k : ℕ} (hx : x.val = k) (hk : 0 < k) : x ≠ 0 :=
  fun e ↦ by subst e; simp at hx; omega
private lemma zmod_natCast_ne_zero_of_pos_lt {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    ((k : ℕ) : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩; exact zne0 (ZMod.val_natCast_of_lt hkm) hk0
private lemma not_mem_L_lane_nat {m i k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∉ L_lane m := by
  rw [mem_L_lane_iff]; exact zmod_natCast_ne_zero_of_pos_lt hk0 hkm

private lemma zmod_add_eq_neg_one_iff_lt {m i k : ℕ} (hm : 6 ≤ m) (hi : i < m) (hk : k < m) :
    ((i : ZMod m) + (k : ZMod m) = -1) ↔ i + k = m - 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [← (ZMod.val_injective m).eq_iff, ZMod.val_add, ZMod.val_natCast_of_lt hi,
    ZMod.val_natCast_of_lt hk, vN1 hm]
  constructor
  · intro h; by_cases hlt : i + k < m
    · rwa [Nat.mod_eq_of_lt hlt] at h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro h; rw [h, Nat.mod_eq_of_lt (by omega)]

private lemma isFirstReturnTime_succ_iff {X : Type*} {F : X → X} {L : Set X} {z : X} {n : ℕ} :
    IsFirstReturnTime F L z (n + 1) ↔ (F^[n]) (F z) ∈ L ∧ ∀ j < n, (F^[j]) (F z) ∉ L := by
  simp only [isFirstReturnTime_iff, Nat.succ_pos, true_and, ← Function.iterate_succ_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun j _ hj ↦ ?_⟩⟩
  cases j with | zero => omega | succ j => exact h2 j (Nat.lt_of_succ_lt_succ hj)

private lemma seg_comp {X : Type*} {F : X → X} {L : Set X} {z w u : X} {n₁ n₂ : ℕ}
    (h1 : (F^[n₁]) z = w ∧ ∀ j < n₁, (F^[j]) z ∉ L)
    (h2 : (F^[n₂]) w = u ∧ ∀ j < n₂, (F^[j]) w ∉ L) :
    (F^[n₁ + n₂]) z = u ∧ ∀ j < n₁ + n₂, (F^[j]) z ∉ L := by
  refine ⟨by rw [add_comm n₁ n₂, Function.iterate_add_apply, h1.1, h2.1], fun j hj ↦ ?_⟩
  by_cases hlt : j < n₁
  · exact h1.2 j hlt
  · rw [show j = (j - n₁) + n₁ by omega, Function.iterate_add_apply, h1.1]
    exact h2.2 (j - n₁) (by omega)

private lemma seg_step_nat {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    (i k i' k' : ℕ) (hk0 : 0 < k) (hkm : k < m)
    (h : F (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) =
      (((i' : ℕ) : ZMod m), ((k' : ℕ) : ZMod m))) :
    (F^[1]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) =
      (((i' : ℕ) : ZMod m), ((k' : ℕ) : ZMod m)) ∧
      ∀ j < 1, (F^[j]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∉ L_lane m :=
  ⟨by simpa using h, fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [Function.iterate_zero_apply]; exact not_mem_L_lane_nat hk0 hkm⟩

private lemma seg_bulk {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    (i₀ k₀ n i₁ k₁ : ℕ) (hdom : 0 < k₀ ∧ k₀ + n ≤ m ∧ i₀ + n = i₁ ∧ k₀ + n = k₁)
    (hstep : ∀ s < n, F (((i₀ + s : ℕ) : ZMod m), ((k₀ + s : ℕ) : ZMod m)) =
      (((i₀ + s + 1 : ℕ) : ZMod m), ((k₀ + s + 1 : ℕ) : ZMod m))) :
    (F^[n]) (((i₀ : ℕ) : ZMod m), ((k₀ : ℕ) : ZMod m)) =
      (((i₁ : ℕ) : ZMod m), ((k₁ : ℕ) : ZMod m)) ∧
      ∀ j < n, (F^[j]) (((i₀ : ℕ) : ZMod m), ((k₀ : ℕ) : ZMod m)) ∉ L_lane m := by
  rcases hdom with ⟨hk0, hkm, hi_eq, hk_eq⟩
  have hrun : ∀ j ≤ n, (F^[j]) (((i₀ : ℕ) : ZMod m), ((k₀ : ℕ) : ZMod m)) =
      (((i₀ + j : ℕ) : ZMod m), ((k₀ + j : ℕ) : ZMod m)) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [Function.iterate_succ_apply', ih (by omega), hstep j (by omega)]
      simp only [add_assoc]
  refine ⟨hi_eq ▸ hk_eq ▸ hrun n le_rfl, fun j hj ↦ ?_⟩
  rw [hrun j hj.le]; exact not_mem_L_lane_nat (by omega) (by omega)

private lemma firstReturn_of_step_seg {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    {z₀ z₁ : ZMod m × ZMod m} {y : ZMod m} {n r : ℕ}
    (h0 : F z₀ = z₁) (hseg : (F^[n]) z₁ = (y, 0) ∧ ∀ j < n, (F^[j]) z₁ ∉ L_lane m)
    (hr : r = n + 1) :
    IsFirstReturnTime F (L_lane m) z₀ r ∧ (F^[r]) z₀ = (y, 0) := by
  subst hr
  have hret : (F^[n + 1]) z₀ = (y, 0) := by rw [Function.iterate_succ_apply, h0, hseg.1]
  refine ⟨isFirstReturnTime_succ_iff.mpr ⟨?_, fun j hj ↦ h0 ▸ hseg.2 j hj⟩, hret⟩
  rw [← Function.iterate_succ_apply, hret, mem_L_lane_iff]

private lemma firstReturn_one {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    {z₀ : ZMod m × ZMod m} {y : ZMod m} (h0 : F z₀ = (y, 0)) :
    IsFirstReturnTime F (L_lane m) z₀ 1 ∧ (F^[1]) z₀ = (y, 0) := by
  have hret : (F^[1]) z₀ = (y, 0) := by simpa using h0
  exact ⟨isFirstReturnTime_iff.mpr
    ⟨Nat.zero_lt_one, by rw [hret, mem_L_lane_iff], fun _ _ hk ↦ by omega⟩, hret⟩

private lemma sum_zmod_eq_range {m : ℕ} [NeZero m] (f : ZMod m → ℕ) :
    ∑ x : ZMod m, f x = ∑ i ∈ Finset.range m, f (i : ZMod m) := by
  let e : Fin m ≃ ZMod m :=
    ⟨fun i ↦ (i.val : ZMod m), fun x ↦ ⟨x.val, ZMod.val_lt x⟩,
      fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun x ↦ ZMod.natCast_zmod_val x⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f (i : ZMod m)) m]
  exact (Fintype.sum_equiv e (fun i : Fin m ↦ f (i.val : ZMod m)) f fun _ ↦ rfl).symm

private lemma sum_range_two_mul (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

end Helpers

/-! ### 2. Case I First-Return Map and Return Times -/

section CaseIDefs

/-- Closed-form first-return lane map $T_1$ on $L_1$ for Color 1 in Case I. -/
def routeET1CaseI (m : ℕ) (x : ZMod m) : ZMod m :=
  if x = 0 then 2 else if 1 ≤ x.val ∧ x.val ≤ m - 4 then x + 3
  else if x.val = m - 3 then 1 else if x.val = m - 2 then 0 else 3

/-- Definitional unfolding of `routeET1CaseI`. -/
lemma routeET1CaseI_def (m : ℕ) (x : ZMod m) : routeET1CaseI m x =
    if x = 0 then 2 else if 1 ≤ x.val ∧ x.val ≤ m - 4 then x + 3
    else if x.val = m - 3 then 1 else if x.val = m - 2 then 0 else 3 := by rfl
/-- Evaluation of `routeET1CaseI` at `0`. -/
@[simp] theorem routeET1CaseI_zero (m : ℕ) : routeET1CaseI m 0 = 2 := by
  rw [routeET1CaseI_def, ite_eq_left rfl]
/-- Evaluation of `routeET1CaseI` on the generic interval `1 ≤ x.val ≤ m - 4`. -/
theorem routeET1CaseI_generic {m : ℕ} {x : ZMod m} (h1 : 1 ≤ x.val) (h2 : x.val ≤ m - 4) :
    routeET1CaseI m x = x + 3 := by
  rw [routeET1CaseI_def, ite_eq_right (zne0 rfl (by omega)), ite_eq_left ⟨h1, h2⟩]
/-- Evaluation of `routeET1CaseI` at `-3` (`m ≥ 6`). -/
@[simp] theorem routeET1CaseI_neg_three {m : ℕ} (hm : 6 ≤ m) : routeET1CaseI m (-3) = 1 := by
  rw [routeET1CaseI_def, ite_eq_right (zne0 (vN3 hm) (by omega)), vN3 hm]
  split_ifs <;> first | rfl | omega
/-- Evaluation of `routeET1CaseI` at `-2` (`m ≥ 6`). -/
@[simp] theorem routeET1CaseI_neg_two {m : ℕ} (hm : 6 ≤ m) : routeET1CaseI m (-2) = 0 := by
  rw [routeET1CaseI_def, ite_eq_right (zne0 (vN2 hm) (by omega)), vN2 hm]
  split_ifs <;> first | rfl | omega
/-- Evaluation of `routeET1CaseI` at `-1` (`m ≥ 6`). -/
@[simp] theorem routeET1CaseI_neg_one {m : ℕ} (hm : 6 ≤ m) : routeET1CaseI m (-1) = 3 := by
  rw [routeET1CaseI_def, ite_eq_right (zne0 (vN1 hm) (by omega)), vN1 hm]
  split_ifs <;> first | rfl | omega

/-- Closed-form first-return time $\rho_1$ on $L_1$ for Color 1 in Case I. -/
def routeERho1CaseI (m : ℕ) (x : ZMod m) : ℕ :=
  if x.val = 0 ∨ x.val = m - 2 then 1 else if 1 ≤ x.val ∧ x.val ≤ m - 4 then m + 2 else m + 3

/-- Definitional unfolding of `routeERho1CaseI`. -/
lemma routeERho1CaseI_def (m : ℕ) (x : ZMod m) : routeERho1CaseI m x =
    if x.val = 0 ∨ x.val = m - 2 then 1
    else if 1 ≤ x.val ∧ x.val ≤ m - 4 then m + 2 else m + 3 := by rfl
/-- Evaluation of `routeERho1CaseI` at `0`. -/
@[simp] theorem routeERho1CaseI_zero (m : ℕ) : routeERho1CaseI m 0 = 1 := by
  rw [routeERho1CaseI_def, ite_eq_left (.inl ZMod.val_zero)]
/-- Evaluation of `routeERho1CaseI` on the generic interval `1 ≤ x.val ≤ m - 4`. -/
theorem routeERho1CaseI_generic {m : ℕ} {x : ZMod m} (h1 : 1 ≤ x.val) (h2 : x.val ≤ m - 4) :
    routeERho1CaseI m x = m + 2 := by
  rw [routeERho1CaseI_def, ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
/-- Evaluation of `routeERho1CaseI` at `-3` (`m ≥ 6`). -/
@[simp] theorem routeERho1CaseI_neg_three {m : ℕ} (hm : 6 ≤ m) :
    routeERho1CaseI m (-3) = m + 3 := by
  rw [routeERho1CaseI_def, vN3 hm]; split_ifs <;> first | rfl | omega
/-- Evaluation of `routeERho1CaseI` at `-2` (`m ≥ 6`). -/
@[simp] theorem routeERho1CaseI_neg_two {m : ℕ} (hm : 6 ≤ m) : routeERho1CaseI m (-2) = 1 := by
  rw [routeERho1CaseI_def, ite_eq_left (.inr (vN2 hm))]
/-- Evaluation of `routeERho1CaseI` at `-1` (`m ≥ 6`). -/
@[simp] theorem routeERho1CaseI_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeERho1CaseI m (-1) = m + 3 := by
  rw [routeERho1CaseI_def, vN1 hm]; split_ifs <;> first | rfl | omega

end CaseIDefs

/-! ### 3. Case I Proof and Return-Time Sum -/

section CaseIProof

private lemma routeER1CaseI_step_lt {m : ℕ} (hm : 6 ≤ m) (i k : ℕ) (hi : i < m) (hk : k < m)
    (hcond : (i + k = m - 1 → i = 0 ∨ m - 2 ≤ i) ∧ (i = 0 → k = m - 1) ∧
      ¬(i = 1 ∧ k = m - 1) ∧ ¬(i = m - 2 ∧ k ≤ 1) ∧ ¬(i = m - 1 ∧ k = m - 1)) :
    routeER1CaseI m (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) =
      (((i + 1 : ℕ) : ZMod m), ((k + 1 : ℕ) : ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  set z : ZMod m × ZMod m := (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m))
  have him : z.1.val = i := ZMod.val_natCast_of_lt hi
  have hkm : z.2.val = k := ZMod.val_natCast_of_lt hk
  obtain ⟨hdiag, hi0, h1n1, hn20, hn1n1⟩ := hcond
  have hz1 : ¬((z.1 + z.2 = -1 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 0) ∨ z = (-2, 0) ∨ z = (-1, -1)) := by
    rintro (⟨hs, _, _⟩ | h | h | h)
    · rw [zmod_add_eq_neg_one_iff_lt hm hi hk] at hs; rcases hdiag hs with h' | h' <;> omega
    all_goals (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, him, hkm,
      ZMod.val_zero, vN1 hm, vN2 hm] at h; omega)
  have hz2 : ¬((z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨ z = (1, -1) ∨ z = (-2, 1)) := by
    rintro (⟨hi', _, _⟩ | h | h)
    · simp only [← (ZMod.val_injective m).eq_iff, him, ZMod.val_zero] at hi'; omega
    all_goals (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, him, hkm,
      v1 hm, vN1 hm, vN2 hm] at h; omega)
  rw [routeER1CaseI_apply_generic hz1 hz2]; ext <;> simp [z]

private lemma step0_I {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} {a : ℕ}
    (hxa : ((a : ℕ) : ZMod m) = x) (ha : a < m ∧ a ≠ 0 ∧ a ≠ m - 2) :
    routeER1CaseI m (x, 0) = (((a + 1 : ℕ) : ZMod m), ((1 : ℕ) : ZMod m)) := by
  rw [← hxa, Nat.cast_zero.symm]; exact routeER1CaseI_step_lt hm a 0 ha.1 (by omega) (by omega)

private lemma seg_branch1_I {m : ℕ} (hm : 6 ≤ m) (i k i₁ : ℕ)
    (hcond : 1 ≤ i ∧ i ≤ m - 3 ∧ 0 < k ∧ k < m ∧ i + k = m - 1 ∧ i + 2 = i₁) :
    ((routeER1CaseI m)^[1]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) =
      (((i₁ : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∧
      ∀ j < 1, ((routeER1CaseI m)^[j]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∉ L_lane m := by
  rcases hcond with ⟨hi1, hi2, hk0, hkm, hsum, hi_eq⟩
  refine seg_step_nat i k i₁ k hk0 hkm ?_
  have : NeZero m := ⟨by omega⟩
  have h1 : (((i : ℕ) : ZMod m) + ((k : ℕ) : ZMod m) = -1) ∧
      1 ≤ ((i : ℕ) : ZMod m).val ∧ ((i : ℕ) : ZMod m).val ≤ m - 3 := by
    rw [ZMod.val_natCast_of_lt (by omega), zmod_add_eq_neg_one_iff_lt hm (by omega) hkm]
    exact ⟨hsum, hi1, hi2⟩
  rw [routeER1CaseI_apply_branch1 (.inl h1), ← hi_eq]; ext <;> simp

private lemma seg_branch2_I {m : ℕ} (hm : 6 ≤ m) (i k : ℕ) (hi : i = 0 ∨ i = m)
    (hk : 1 ≤ k ∧ k ≤ m - 2) :
    ((routeER1CaseI m)^[1]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) =
      (((1 : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∧
      ∀ j < 1, ((routeER1CaseI m)^[j]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∉ L_lane m := by
  refine seg_step_nat i k 1 k hk.1 (by omega) ?_
  have hi0 : ((i : ℕ) : ZMod m) = 0 := by rcases hi with rfl | rfl <;> simp
  rw [routeER1CaseI_apply_branch2 hm (.inl ⟨hi0, by rw [ZMod.val_natCast_of_lt (by omega)]; omega,
    by rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩), hi0]
  ext <;> simp

private lemma seg_bulk_I {m : ℕ} (hm : 6 ≤ m) (i₀ k₀ n i₁ k₁ : ℕ)
    (hdom : i₀ + n ≤ m ∧ 0 < k₀ ∧ k₀ + n ≤ m ∧ i₀ + n = i₁ ∧ k₀ + n = k₁)
    (hstep : ∀ s < n,
      (i₀ + s + (k₀ + s) = m - 1 → i₀ + s = 0 ∨ m - 2 ≤ i₀ + s) ∧
      (i₀ + s = 0 → k₀ + s = m - 1) ∧ ¬(i₀ + s = 1 ∧ k₀ + s = m - 1) ∧
      ¬(i₀ + s = m - 2 ∧ k₀ + s ≤ 1) ∧ ¬(i₀ + s = m - 1 ∧ k₀ + s = m - 1) := by
      intro _ _; omega) :
    ((routeER1CaseI m)^[n]) (((i₀ : ℕ) : ZMod m), ((k₀ : ℕ) : ZMod m)) =
      (((i₁ : ℕ) : ZMod m), ((k₁ : ℕ) : ZMod m)) ∧
      ∀ j < n, ((routeER1CaseI m)^[j]) (((i₀ : ℕ) : ZMod m), ((k₀ : ℕ) : ZMod m)) ∉ L_lane m :=
  seg_bulk i₀ k₀ n i₁ k₁ hdom.2 fun s hs ↦
    routeER1CaseI_step_lt hm (i₀ + s) (k₀ + s) (by omega) (by omega) (hstep s hs)

private lemma step_last_I {m i : ℕ} (hm : 6 ≤ m) (hi : (2 ≤ i ∧ i ≤ m - 2) ∨ i = m) :
    ((routeER1CaseI m)^[1]) (((i : ℕ) : ZMod m), ((m - 1 : ℕ) : ZMod m)) =
      (((i + 1 : ℕ) : ZMod m), 0) ∧
      ∀ j < 1, ((routeER1CaseI m)^[j]) (((i : ℕ) : ZMod m), ((m - 1 : ℕ) : ZMod m)) ∉ L_lane m := by
  have : NeZero m := ⟨by omega⟩
  refine seg_step_nat i (m - 1) (i + 1) m (by omega) (by omega) ?_ |>.imp
    (fun h ↦ by simpa [ZMod.natCast_self] using h) id
  rcases hi with ⟨_, _⟩ | him
  · have hs := routeER1CaseI_step_lt hm i (m - 1) (by omega) (by omega) (by omega)
    rwa [show m - 1 + 1 = m by omega] at hs
  · have hs := routeER1CaseI_step_lt hm 0 (m - 1) (by omega) (by omega) (by omega)
    rw [show m - 1 + 1 = m by omega, ZMod.natCast_self, Nat.cast_zero] at hs
    simpa [him, ZMod.natCast_self] using hs

private lemma routeER1CaseI_generic_odd {m q c : ℕ} (hq : 3 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = 2 * c + 1) (hx_le : x.val ≤ m - 4) :
    IsFirstReturnTime (routeER1CaseI m) (L_lane m) (x, 0) (routeERho1CaseI m x) ∧
      ((routeER1CaseI m)^[routeERho1CaseI m x]) (x, 0) = (routeET1CaseI m x, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have hnz : NeZero (2 * q) := ⟨by omega⟩; set a := 2 * c + 1
  have hxa : ((a : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  have hrho : routeERho1CaseI (2 * q) x = 2 * q + 2 := routeERho1CaseI_generic (by omega) hx_le
  have hT : routeET1CaseI (2 * q) x = ((a + 3 : ℕ) : ZMod (2 * q)) := by
    rw [routeET1CaseI_generic (by omega) hx_le, ← hxa]; push_cast; rfl
  let k₁ := q - 1 - c; let n₂ := q - c - 2
  have h0 := step0_I hm6 hxa (by omega)
  have hb1 := seg_bulk_I hm6 (a + 1) 1 (k₁ - 1) (a + k₁) k₁ (by omega)
  have hs1 := seg_branch1_I hm6 (a + k₁) k₁ (a + k₁ + 2) (by omega)
  have hb2 := seg_bulk_I hm6 (a + k₁ + 2) k₁ n₂ (2 * q) (2 * q - a - 2) (by omega)
  have hs2 := seg_branch2_I hm6 (2 * q) (2 * q - a - 2) (.inr rfl) (by omega)
  have hb3 := seg_bulk_I hm6 1 (2 * q - a - 2) (a + 2) (a + 3) (2 * q) (by omega)
  rw [ZMod.natCast_self] at hb3; rw [hT, hrho]
  exact firstReturn_of_step_seg h0
    (seg_comp hb1 (seg_comp hs1 (seg_comp hb2 (seg_comp hs2 hb3)))) (by omega)

private lemma routeER1CaseI_generic_even {m q c : ℕ} (hq : 3 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = 2 * c) (hx1 : 1 ≤ x.val) (hx_le : x.val ≤ m - 4) :
    IsFirstReturnTime (routeER1CaseI m) (L_lane m) (x, 0) (routeERho1CaseI m x) ∧
      ((routeER1CaseI m)^[routeERho1CaseI m x]) (x, 0) = (routeET1CaseI m x, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have hnz : NeZero (2 * q) := ⟨by omega⟩; set a := 2 * c
  have hxa : ((a : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  have hrho : routeERho1CaseI (2 * q) x = 2 * q + 2 := routeERho1CaseI_generic hx1 hx_le
  have hT : routeET1CaseI (2 * q) x = ((a + 3 : ℕ) : ZMod (2 * q)) := by
    rw [routeET1CaseI_generic hx1 hx_le, ← hxa]; push_cast; rfl
  have h0 := step0_I hm6 hxa (by omega)
  have hb1 := seg_bulk_I hm6 (a + 1) 1 (2 * q - a - 1) (2 * q) (2 * q - a) (by omega)
  have hs1 := seg_branch2_I hm6 (2 * q) (2 * q - a) (.inr rfl) (by omega)
  have hb2 := seg_bulk_I hm6 1 (2 * q - a) (c - 1) c (2 * q - c - 1) (by omega)
  have hs2 := seg_branch1_I hm6 c (2 * q - c - 1) (c + 2) (by omega)
  have hb3 := seg_bulk_I hm6 (c + 2) (2 * q - c - 1) (c + 1) (a + 3) (2 * q) (by omega)
  rw [ZMod.natCast_self] at hb3; rw [hT, hrho]
  exact firstReturn_of_step_seg h0
    (seg_comp hb1 (seg_comp hs1 (seg_comp hb2 (seg_comp hs2 hb3)))) (by omega)

private lemma routeER1CaseI_neg_three_ret {m q : ℕ} (hq : 3 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER1CaseI m) (L_lane m) (-3, 0) (routeERho1CaseI m (-3)) ∧
      ((routeER1CaseI m)^[routeERho1CaseI m (-3)]) (-3, 0) = (routeET1CaseI m (-3), 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have hnz : NeZero (2 * q) := ⟨by omega⟩
  rw [routeERho1CaseI_neg_three hm6, routeET1CaseI_neg_three hm6]
  have h0 := step0_I hm6 (zmod_natCast_sub_three hm6) (by omega)
  rw [show 2 * q - 3 + 1 = 2 * q - 2 by omega] at h0
  have hs1 := seg_step_nat (F := routeER1CaseI (2 * q)) (2 * q - 2) 1 (2 * q - 1) 1 (by omega)
    (by omega) (by rw [zmod_natCast_sub_two (by omega), Nat.cast_one,
      routeER1CaseI_apply_neg_two_one hm6, zmod_natCast_sub_one (by omega)])
  have hs2 := seg_bulk_I hm6 (2 * q - 1) 1 1 (2 * q) 2 (by omega)
  have hs3 := seg_branch2_I hm6 (2 * q) 2 (.inr rfl) (by omega)
  have hb1 := seg_bulk_I hm6 1 2 (q - 2) (q - 1) q (by omega)
  have hs4 := seg_branch1_I hm6 (q - 1) q (q + 1) (by omega)
  have hb2 := seg_bulk_I hm6 (q + 1) q (q - 1) (2 * q) (2 * q - 1) (by omega)
  have hs5 := step_last_I (i := 2 * q) hm6 (.inr rfl)
  rw [show ((2 * q + 1 : ℕ) : ZMod (2 * q)) = 1 from by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]] at hs5
  exact firstReturn_of_step_seg h0 (seg_comp hs1 (seg_comp hs2 (seg_comp hs3
    (seg_comp hb1 (seg_comp hs4 (seg_comp hb2 hs5)))))) (by omega)

private lemma routeER1CaseI_neg_one_ret {m q : ℕ} (hq : 3 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER1CaseI m) (L_lane m) (-1, 0) (routeERho1CaseI m (-1)) ∧
      ((routeER1CaseI m)^[routeERho1CaseI m (-1)]) (-1, 0) = (routeET1CaseI m (-1), 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have hnz : NeZero (2 * q) := ⟨by omega⟩
  rw [routeERho1CaseI_neg_one hm6, routeET1CaseI_neg_one hm6]
  have h0 := step0_I hm6 (zmod_natCast_sub_one (m := 2 * q) (by omega)) (by omega)
  rw [show 2 * q - 1 + 1 = 2 * q by omega] at h0
  have hs1 := seg_branch2_I hm6 (2 * q) 1 (.inr rfl) (by omega)
  have hb1 := seg_bulk_I hm6 1 1 (2 * q - 2) (2 * q - 1) (2 * q - 1) (by omega)
  have hs2 := seg_step_nat (F := routeER1CaseI (2 * q)) (2 * q - 1) (2 * q - 1) 1 (2 * q - 1)
    (by omega) (by omega) (by rw [zmod_natCast_sub_one (m := 2 * q) (by omega),
      routeER1CaseI_apply_neg_one_neg_one, Nat.cast_one])
  have hs3 := seg_step_nat (F := routeER1CaseI (2 * q)) 1 (2 * q - 1) 2 (2 * q - 1) (by omega)
    (by omega) (by rw [zmod_natCast_sub_one (m := 2 * q) (by omega), Nat.cast_one,
      routeER1CaseI_apply_one_neg_one hm6]; norm_num)
  have hs4 := step_last_I (i := 2) hm6 (.inl ⟨by omega, by omega⟩)
  rw [show ((3 : ℕ) : ZMod (2 * q)) = 3 from by norm_num] at hs4
  exact firstReturn_of_step_seg h0
    (seg_comp hs1 (seg_comp hb1 (seg_comp hs2 (seg_comp hs3 hs4)))) (by omega)

/-- First-return map `routeET1CaseI` and return times `routeERho1CaseI` on `L_lane m` for
`routeER1CaseI m`, valid for all even `m ≥ 6`. -/
theorem routeER1CaseI_firstReturn {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (x : ZMod m) :
    IsFirstReturnTime (routeER1CaseI m) (L_lane m) (x, 0) (routeERho1CaseI m x) ∧
      ((routeER1CaseI m)^[routeERho1CaseI m x]) (x, 0) = (routeET1CaseI m x, 0) := by
  have hnz : NeZero m := ⟨by omega⟩; have hxlt : x.val < m := ZMod.val_lt x
  obtain ⟨q, hq_eq⟩ := heven; have hqm : m = 2 * q := by omega
  by_cases hx0 : x.val = 0
  · obtain rfl : x = 0 := (ZMod.val_eq_zero x).mp hx0
    rw [routeERho1CaseI_zero, routeET1CaseI_zero]
    exact firstReturn_one (routeER1CaseI_apply_zero_zero m)
  · by_cases hxgen : x.val ≤ m - 4
    · rcases Nat.even_or_odd x.val with ⟨c, _⟩ | ⟨c, _⟩
      · exact routeER1CaseI_generic_even (by omega) hqm (c := c) (by omega) (by omega) hxgen
      · exact routeER1CaseI_generic_odd (by omega) hqm (c := c) (by omega) hxgen
    · rcases (by omega : x.val = m - 3 ∨ x.val = m - 2 ∨ x.val = m - 1) with h | h | h
      · obtain rfl : x = -3 := by rw [← ZMod.natCast_zmod_val x, h, zmod_natCast_sub_three hm]
        exact routeER1CaseI_neg_three_ret (by omega) hqm
      · obtain rfl : x = -2 := by rw [← ZMod.natCast_zmod_val x, h, zmod_natCast_sub_two (by omega)]
        rw [routeERho1CaseI_neg_two hm, routeET1CaseI_neg_two hm]
        exact firstReturn_one (routeER1CaseI_apply_neg_two_zero m)
      · obtain rfl : x = -1 := by rw [← ZMod.natCast_zmod_val x, h, zmod_natCast_sub_one (by omega)]
        exact routeER1CaseI_neg_one_ret (by omega) hqm

/-- Total return-time sum identity for Color 1, Case I:
`∑ x : ZMod m, routeERho1CaseI m x = m ^ 2` for `m ≥ 6`. -/
theorem sum_routeERho1CaseI {m : ℕ} [NeZero m] (hm : 6 ≤ m) :
    ∑ x : ZMod m, routeERho1CaseI m x = m ^ 2 := by
  rw [sum_zmod_eq_range, show Finset.range m = Finset.range ((m - 3) + 3) by congr 1; omega,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    show m - 3 + 2 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega,
    zmod_natCast_sub_one (by omega), zmod_natCast_sub_two (by omega), zmod_natCast_sub_three hm,
    routeERho1CaseI_neg_one hm, routeERho1CaseI_neg_two hm, routeERho1CaseI_neg_three hm,
    show m - 3 = 1 + (m - 4) by omega, Finset.sum_range_add, Finset.sum_range_one,
    Nat.cast_zero, routeERho1CaseI_zero]
  have hgen : ∑ x ∈ Finset.range (m - 4), routeERho1CaseI m ((1 + x : ℕ) : ZMod m) =
      ∑ _ ∈ Finset.range (m - 4), (m + 2) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have := Finset.mem_range.mp hx
    exact routeERho1CaseI_generic
      (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
      (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
  rw [hgen, Finset.sum_const, Finset.card_range, smul_eq_mul]; zify [show 4 ≤ m by omega]; ring

end CaseIProof

/-! ### 4. Case II First-Return Map and Return Times -/

section CaseIIDefs

/-- Closed-form first-return lane map $T_1$ on $L_1$ for Color 1 in Case II. -/
def routeET1CaseII (m : ℕ) (x : ZMod m) : ZMod m :=
  if x.val = 0 then 2 else if x.val = 1 then 3 else if x.val = 2 then 5
  else if x.val = m - 3 then 4 else if x.val = m - 2 then 0
  else if x.val = m - 1 then 7 else if Even x.val then x + 2 else x + 6

/-- Definitional unfolding of `routeET1CaseII`. -/
lemma routeET1CaseII_def (m : ℕ) (x : ZMod m) : routeET1CaseII m x =
    if x.val = 0 then 2 else if x.val = 1 then 3 else if x.val = 2 then 5
    else if x.val = m - 3 then 4 else if x.val = m - 2 then 0
    else if x.val = m - 1 then 7 else if Even x.val then x + 2 else x + 6 := by rfl
/-- Evaluation of `routeET1CaseII` at `0`. -/
@[simp] theorem routeET1CaseII_zero (m : ℕ) : routeET1CaseII m 0 = 2 := by
  rw [routeET1CaseII_def, ite_eq_left ZMod.val_zero]
/-- Evaluation of `routeET1CaseII` at `1` (`m ≥ 6`). -/
@[simp] theorem routeET1CaseII_one {m : ℕ} (hm : 6 ≤ m) : routeET1CaseII m 1 = 3 := by
  rw [routeET1CaseII_def, v1 hm]; simp
/-- Evaluation of `routeET1CaseII` at `2` (`m ≥ 6`). -/
@[simp] theorem routeET1CaseII_two {m : ℕ} (hm : 6 ≤ m) : routeET1CaseII m 2 = 5 := by
  rw [routeET1CaseII_def, v2 hm]; simp
/-- Evaluation of `routeET1CaseII` at `-3` (`m ≥ 6`). -/
@[simp] theorem routeET1CaseII_neg_three {m : ℕ} (hm : 6 ≤ m) : routeET1CaseII m (-3) = 4 := by
  rw [routeET1CaseII_def, vN3 hm]; split_ifs <;> first | rfl | omega
/-- Evaluation of `routeET1CaseII` at `-2` (`m ≥ 6`). -/
@[simp] theorem routeET1CaseII_neg_two {m : ℕ} (hm : 6 ≤ m) : routeET1CaseII m (-2) = 0 := by
  rw [routeET1CaseII_def, vN2 hm]; split_ifs <;> first | rfl | omega
/-- Evaluation of `routeET1CaseII` at `-1` (`m ≥ 6`). -/
@[simp] theorem routeET1CaseII_neg_one {m : ℕ} (hm : 6 ≤ m) : routeET1CaseII m (-1) = 7 := by
  rw [routeET1CaseII_def, vN1 hm]; split_ifs <;> first | rfl | omega
/-- Evaluation of `routeET1CaseII` on generic even lanes `4 ≤ x.val ≤ m - 4`. -/
theorem routeET1CaseII_even {m : ℕ} {x : ZMod m} (h4 : 4 ≤ x.val) (hm4 : x.val ≤ m - 4)
    (he : Even x.val) : routeET1CaseII m x = x + 2 := by
  rw [routeET1CaseII_def]; split_ifs <;> first | rfl | omega
/-- Evaluation of `routeET1CaseII` on generic odd lanes `3 ≤ x.val ≤ m - 4`. -/
theorem routeET1CaseII_odd {m : ℕ} {x : ZMod m} (h3 : 3 ≤ x.val) (hm4 : x.val ≤ m - 4)
    (ho : Odd x.val) : routeET1CaseII m x = x + 6 := by
  have hne := Nat.not_even_iff_odd.mpr ho
  rw [routeET1CaseII_def]; split_ifs <;> first | rfl | omega

/-- Closed-form first-return time $\rho_1$ on $L_1$ for Color 1 in Case II. -/
def routeERho1CaseII (m : ℕ) (x : ZMod m) : ℕ :=
  if x.val = 0 ∨ x.val = 1 ∨ x.val = m - 2 then 1 else if x.val = 2 then m + 3
  else if x.val = m - 3 ∨ x.val = m - 1 then m + 6 else if Even x.val then m + 2 else m + 4

/-- Definitional unfolding of `routeERho1CaseII`. -/
lemma routeERho1CaseII_def (m : ℕ) (x : ZMod m) : routeERho1CaseII m x =
    if x.val = 0 ∨ x.val = 1 ∨ x.val = m - 2 then 1 else if x.val = 2 then m + 3
    else if x.val = m - 3 ∨ x.val = m - 1 then m + 6
    else if Even x.val then m + 2 else m + 4 := by rfl
/-- Evaluation of `routeERho1CaseII` at `0`. -/
@[simp] theorem routeERho1CaseII_zero (m : ℕ) : routeERho1CaseII m 0 = 1 := by
  rw [routeERho1CaseII_def, ite_eq_left (.inl ZMod.val_zero)]
/-- Evaluation of `routeERho1CaseII` at `1` (`m ≥ 6`). -/
@[simp] theorem routeERho1CaseII_one {m : ℕ} (hm : 6 ≤ m) : routeERho1CaseII m 1 = 1 := by
  rw [routeERho1CaseII_def, ite_eq_left (.inr (.inl (v1 hm)))]
/-- Evaluation of `routeERho1CaseII` at `2` (`m ≥ 6`). -/
@[simp] theorem routeERho1CaseII_two {m : ℕ} (hm : 6 ≤ m) : routeERho1CaseII m 2 = m + 3 := by
  rw [routeERho1CaseII_def, ite_eq_right (by rw [v2 hm]; omega), ite_eq_left (v2 hm)]
/-- Evaluation of `routeERho1CaseII` at `-3` (`m ≥ 6`). -/
@[simp] theorem routeERho1CaseII_neg_three {m : ℕ} (hm : 6 ≤ m) :
    routeERho1CaseII m (-3) = m + 6 := by
  rw [routeERho1CaseII_def, vN3 hm]; split_ifs <;> first | rfl | omega
/-- Evaluation of `routeERho1CaseII` at `-2` (`m ≥ 6`). -/
@[simp] theorem routeERho1CaseII_neg_two {m : ℕ} (hm : 6 ≤ m) : routeERho1CaseII m (-2) = 1 := by
  rw [routeERho1CaseII_def, ite_eq_left (.inr (.inr (vN2 hm)))]
/-- Evaluation of `routeERho1CaseII` at `-1` (`m ≥ 6`). -/
@[simp] theorem routeERho1CaseII_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeERho1CaseII m (-1) = m + 6 := by
  rw [routeERho1CaseII_def, vN1 hm]; split_ifs <;> first | rfl | omega
/-- Evaluation of `routeERho1CaseII` on generic even lanes `4 ≤ x.val ≤ m - 4`. -/
theorem routeERho1CaseII_even {m : ℕ} {x : ZMod m} (h4 : 4 ≤ x.val) (hm4 : x.val ≤ m - 4)
    (he : Even x.val) : routeERho1CaseII m x = m + 2 := by
  rw [routeERho1CaseII_def]; split_ifs <;> first | rfl | omega
/-- Evaluation of `routeERho1CaseII` on generic odd lanes `3 ≤ x.val ≤ m - 4`. -/
theorem routeERho1CaseII_odd {m : ℕ} {x : ZMod m} (h3 : 3 ≤ x.val) (hm4 : x.val ≤ m - 4)
    (ho : Odd x.val) : routeERho1CaseII m x = m + 4 := by
  have hne := Nat.not_even_iff_odd.mpr ho
  rw [routeERho1CaseII_def]; split_ifs <;> first | rfl | omega

end CaseIIDefs

/-! ### 5. Case II Proof and Return-Time Sum -/

section CaseIIProof

private lemma routeER1CaseII_step_lt {m : ℕ} (hm : 6 ≤ m) (i k : ℕ) (hi : i < m) (hk : k < m)
    (hcond : (i + k = m - 1 → i ≤ 1 ∨ m - 2 ≤ i) ∧ (i = 0 → k = m - 1) ∧ i ≠ 1 ∧
      (i = 2 → k < m - 2) ∧ (i = m - 2 → 2 ≤ k) ∧ ¬(i = m - 1 ∧ k = m - 1)) :
    routeER1CaseII m (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) =
      (((i + 1 : ℕ) : ZMod m), ((k + 1 : ℕ) : ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  set z : ZMod m × ZMod m := (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m))
  have him : z.1.val = i := ZMod.val_natCast_of_lt hi
  have hkm : z.2.val = k := ZMod.val_natCast_of_lt hk
  obtain ⟨hdiag, hi0, hi1, h2, hn2, hn1n1⟩ := hcond
  have hz1 : ¬((z.1 + z.2 = -1 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 0) ∨ z = (1, 0) ∨ z = (-2, 0) ∨ z = (-1, -1)) := by
    rintro (⟨hs, _, _⟩ | h | h | h | h)
    · rw [zmod_add_eq_neg_one_iff_lt hm hi hk] at hs; rcases hdiag hs with h' | h' <;> omega
    all_goals (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, him, hkm,
      ZMod.val_zero, v1 hm, vN1 hm, vN2 hm] at h; omega)
  have hz2 : ¬((z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨
      (z.1 = 1 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 1) ∨
      z = (2, -2) ∨ z = (2, -1) ∨ z = (-2, 1)) := by
    rintro (⟨hi', _, _⟩ | ⟨hi', _, _⟩ | h | h | h)
    · simp only [← (ZMod.val_injective m).eq_iff, him, ZMod.val_zero] at hi'; omega
    · simp only [← (ZMod.val_injective m).eq_iff, him, v1 hm] at hi'; omega
    all_goals (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, him, hkm,
      v1 hm, v2 hm, vN1 hm, vN2 hm] at h; omega)
  rw [routeER1CaseII_apply_generic hz1 hz2]; ext <;> simp [z]

private lemma step0_II {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} {a : ℕ}
    (hxa : ((a : ℕ) : ZMod m) = x) (ha : a < m ∧ 2 ≤ a ∧ a ≠ m - 2) :
    routeER1CaseII m (x, 0) = (((a + 1 : ℕ) : ZMod m), ((1 : ℕ) : ZMod m)) := by
  rw [← hxa, Nat.cast_zero.symm]; exact routeER1CaseII_step_lt hm a 0 ha.1 (by omega) (by omega)

private lemma seg_branch1_II {m : ℕ} (hm : 6 ≤ m) (i k i₁ : ℕ)
    (hcond : 2 ≤ i ∧ i ≤ m - 3 ∧ 0 < k ∧ k < m ∧ i + k = m - 1 ∧ i + 2 = i₁) :
    ((routeER1CaseII m)^[1]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) =
      (((i₁ : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∧
      ∀ j < 1, ((routeER1CaseII m)^[j]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∉ L_lane m := by
  rcases hcond with ⟨hi1, hi2, hk0, hkm, hsum, hi_eq⟩
  refine seg_step_nat i k i₁ k hk0 hkm ?_
  have : NeZero m := ⟨by omega⟩
  have h1 : (((i : ℕ) : ZMod m) + ((k : ℕ) : ZMod m) = -1) ∧
      2 ≤ ((i : ℕ) : ZMod m).val ∧ ((i : ℕ) : ZMod m).val ≤ m - 3 := by
    rw [ZMod.val_natCast_of_lt (by omega), zmod_add_eq_neg_one_iff_lt hm (by omega) hkm]
    exact ⟨hsum, hi1, hi2⟩
  rw [routeER1CaseII_apply_branch1 (.inl h1), ← hi_eq]; ext <;> simp

private lemma seg_i0_i1_II {m : ℕ} (hm : 6 ≤ m) (i k : ℕ) (hi : i = 0 ∨ i = m)
    (hk : 1 ≤ k ∧ k ≤ m - 2) :
    ((routeER1CaseII m)^[2]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) =
      (((2 : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∧
      ∀ j < 2, ((routeER1CaseII m)^[j]) (((i : ℕ) : ZMod m), ((k : ℕ) : ZMod m)) ∉ L_lane m := by
  have hi0 : ((i : ℕ) : ZMod m) = 0 := by rcases hi with rfl | rfl <;> simp
  have h1 := seg_step_nat (F := routeER1CaseII m) i k 1 k hk.1 (by omega) (by
    rw [routeER1CaseII_apply_branch2 hm (.inl ⟨hi0,
      by rw [ZMod.val_natCast_of_lt (by omega)]; omega,
      by rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩), hi0]
    ext <;> simp)
  have h2 := seg_step_nat (F := routeER1CaseII m) 1 k 2 k hk.1 (by omega) (by
    rw [routeER1CaseII_apply_i_one hm (by simp) (zmod_natCast_ne_zero_of_pos_lt hk.1 (by omega))]
    ext <;> norm_num)
  exact seg_comp h1 h2

private lemma seg_bulk_II {m : ℕ} (hm : 6 ≤ m) (i₀ k₀ n i₁ k₁ : ℕ)
    (hdom : i₀ + n ≤ m ∧ 0 < k₀ ∧ k₀ + n ≤ m ∧ i₀ + n = i₁ ∧ k₀ + n = k₁)
    (hstep : ∀ s < n,
      (i₀ + s + (k₀ + s) = m - 1 → i₀ + s ≤ 1 ∨ m - 2 ≤ i₀ + s) ∧
      (i₀ + s = 0 → k₀ + s = m - 1) ∧ i₀ + s ≠ 1 ∧ (i₀ + s = 2 → k₀ + s < m - 2) ∧
      (i₀ + s = m - 2 → 2 ≤ k₀ + s) ∧ ¬(i₀ + s = m - 1 ∧ k₀ + s = m - 1) := by
      intro _ _; omega) :
    ((routeER1CaseII m)^[n]) (((i₀ : ℕ) : ZMod m), ((k₀ : ℕ) : ZMod m)) =
      (((i₁ : ℕ) : ZMod m), ((k₁ : ℕ) : ZMod m)) ∧
      ∀ j < n, ((routeER1CaseII m)^[j]) (((i₀ : ℕ) : ZMod m), ((k₀ : ℕ) : ZMod m)) ∉ L_lane m :=
  seg_bulk i₀ k₀ n i₁ k₁ hdom.2 fun s hs ↦
    routeER1CaseII_step_lt hm (i₀ + s) (k₀ + s) (by omega) (by omega) (hstep s hs)

private lemma step_last_II {m i : ℕ} (hm : 6 ≤ m) (hi : 3 ≤ i ∧ i ≤ m ∧ i ≠ m - 1) :
    ((routeER1CaseII m)^[1]) (((i : ℕ) : ZMod m), ((m - 1 : ℕ) : ZMod m)) =
      (((i + 1 : ℕ) : ZMod m), 0) ∧
      ∀ j < 1,
        ((routeER1CaseII m)^[j]) (((i : ℕ) : ZMod m), ((m - 1 : ℕ) : ZMod m)) ∉ L_lane m := by
  have : NeZero m := ⟨by omega⟩
  refine seg_step_nat i (m - 1) (i + 1) m (by omega) (by omega) ?_ |>.imp
    (fun h ↦ by simpa [ZMod.natCast_self] using h) id
  by_cases him : i = m
  · have hs := routeER1CaseII_step_lt hm 0 (m - 1) (by omega) (by omega) (by omega)
    rw [show m - 1 + 1 = m by omega, ZMod.natCast_self, Nat.cast_zero] at hs
    simpa [him, ZMod.natCast_self] using hs
  · have hs := routeER1CaseII_step_lt hm i (m - 1) (by omega) (by omega) (by omega)
    rwa [show m - 1 + 1 = m by omega] at hs

private lemma routeER1CaseII_two_ret {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER1CaseII m) (L_lane m) (2, 0) (routeERho1CaseII m 2) ∧
      ((routeER1CaseII m)^[routeERho1CaseII m 2]) (2, 0) = (routeET1CaseII m 2, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have hnz : NeZero (2 * q) := ⟨by omega⟩
  rw [routeERho1CaseII_two hm6, routeET1CaseII_two hm6]
  have h0 := step0_II hm6 (x := (2 : ZMod (2 * q))) (a := 2) rfl (by omega)
  have hb1 := seg_bulk_II hm6 3 1 (2 * q - 3) (2 * q) (2 * q - 2) (by omega)
  have hs12 := seg_i0_i1_II hm6 (2 * q) (2 * q - 2) (.inr rfl) (by omega)
  have hs3 := seg_step_nat (F := routeER1CaseII (2 * q)) 2 (2 * q - 2) 3 (2 * q - 2) (by omega)
    (by omega) (by rw [zmod_natCast_sub_two (by omega), show ((2 : ℕ) : ZMod (2 * q)) = 2 by
      norm_num, routeER1CaseII_apply_two_neg_two hm6]; norm_num)
  have hs4 := seg_bulk_II hm6 3 (2 * q - 2) 1 4 (2 * q - 1) (by omega)
  have hs5 := step_last_II (i := 4) hm6 (by omega)
  rw [show ((5 : ℕ) : ZMod (2 * q)) = 5 from by norm_num] at hs5
  exact firstReturn_of_step_seg h0
    (seg_comp hb1 (seg_comp hs12 (seg_comp hs3 (seg_comp hs4 hs5)))) (by omega)

private lemma routeER1CaseII_even_ret {m q c : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = 2 * c) (hx4 : 4 ≤ x.val) (hx_le : x.val ≤ m - 4) :
    IsFirstReturnTime (routeER1CaseII m) (L_lane m) (x, 0) (routeERho1CaseII m x) ∧
      ((routeER1CaseII m)^[routeERho1CaseII m x]) (x, 0) = (routeET1CaseII m x, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have hnz : NeZero (2 * q) := ⟨by omega⟩; set a := 2 * c
  have hxa : ((a : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  have hrho : routeERho1CaseII (2 * q) x = 2 * q + 2 :=
    routeERho1CaseII_even hx4 hx_le ⟨c, by omega⟩
  have hT : routeET1CaseII (2 * q) x = ((a + 2 : ℕ) : ZMod (2 * q)) := by
    rw [routeET1CaseII_even hx4 hx_le ⟨c, by omega⟩, ← hxa]; push_cast; rfl
  have h0 := step0_II hm6 hxa (by omega)
  have hb1 := seg_bulk_II hm6 (a + 1) 1 (2 * q - a - 1) (2 * q) (2 * q - a) (by omega)
  have hs12 := seg_i0_i1_II hm6 (2 * q) (2 * q - a) (.inr rfl) (by omega)
  have hb2 := seg_bulk_II hm6 2 (2 * q - a) a (a + 2) (2 * q) (by omega)
  rw [ZMod.natCast_self] at hb2; rw [hT, hrho]
  exact firstReturn_of_step_seg h0 (seg_comp hb1 (seg_comp hs12 hb2)) (by omega)

private lemma routeER1CaseII_odd_ret {m q c : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = 2 * c + 1) (hx3 : 3 ≤ x.val) (hx_le : x.val ≤ m - 4) :
    IsFirstReturnTime (routeER1CaseII m) (L_lane m) (x, 0) (routeERho1CaseII m x) ∧
      ((routeER1CaseII m)^[routeERho1CaseII m x]) (x, 0) = (routeET1CaseII m x, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have hnz : NeZero (2 * q) := ⟨by omega⟩; set a := 2 * c + 1
  have hxa : ((a : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  have hrho : routeERho1CaseII (2 * q) x = 2 * q + 4 := routeERho1CaseII_odd hx3 hx_le ⟨c, by omega⟩
  have hT : routeET1CaseII (2 * q) x = ((a + 6 : ℕ) : ZMod (2 * q)) := by
    rw [routeET1CaseII_odd hx3 hx_le ⟨c, by omega⟩, ← hxa]; push_cast; rfl
  let k₁ := q - 1 - c; let n₂ := q - c - 2
  have h0 := step0_II hm6 hxa (by omega)
  have hb1 := seg_bulk_II hm6 (a + 1) 1 (k₁ - 1) (a + k₁) k₁ (by omega)
  have hs1 := seg_branch1_II hm6 (a + k₁) k₁ (a + k₁ + 2) (by omega)
  have hb2 := seg_bulk_II hm6 (a + k₁ + 2) k₁ n₂ (2 * q) (2 * q - a - 2) (by omega)
  have hs23 := seg_i0_i1_II hm6 (2 * q) (2 * q - a - 2) (.inr rfl) (by omega)
  have hb3 := seg_bulk_II hm6 2 (2 * q - a - 2) c (c + 2) (2 * q - c - 3) (by omega)
  have hs4 := seg_branch1_II hm6 (c + 2) (2 * q - c - 3) (c + 4) (by omega)
  have hb4 := seg_bulk_II hm6 (c + 4) (2 * q - c - 3) (c + 2) (a + 5) (2 * q - 1) (by omega)
  have hs5 := step_last_II (i := a + 5) hm6 (by omega)
  rw [hT, hrho]
  exact firstReturn_of_step_seg h0 (seg_comp hb1 (seg_comp hs1 (seg_comp hb2
    (seg_comp hs23 (seg_comp hb3 (seg_comp hs4 (seg_comp hb4 hs5))))))) (by omega)

private lemma routeER1CaseII_neg_three_ret {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER1CaseII m) (L_lane m) (-3, 0) (routeERho1CaseII m (-3)) ∧
      ((routeER1CaseII m)^[routeERho1CaseII m (-3)]) (-3, 0) = (routeET1CaseII m (-3), 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have hnz : NeZero (2 * q) := ⟨by omega⟩
  rw [routeERho1CaseII_neg_three hm6, routeET1CaseII_neg_three hm6]
  have h0 := step0_II hm6 (zmod_natCast_sub_three hm6) (by omega)
  rw [show 2 * q - 3 + 1 = 2 * q - 2 by omega] at h0
  have hs1 := seg_step_nat (F := routeER1CaseII (2 * q)) (2 * q - 2) 1 (2 * q - 1) 1 (by omega)
    (by omega) (by rw [zmod_natCast_sub_two (by omega), Nat.cast_one,
      routeER1CaseII_apply_neg_two_one hm6, zmod_natCast_sub_one (by omega)])
  have hs2 := seg_bulk_II hm6 (2 * q - 1) 1 1 (2 * q) 2 (by omega)
  have hs34 := seg_i0_i1_II hm6 (2 * q) 2 (.inr rfl) (by omega)
  have hb1 := seg_bulk_II hm6 2 2 (2 * q - 3) (2 * q - 1) (2 * q - 1) (by omega)
  have hs5 := seg_step_nat (F := routeER1CaseII (2 * q)) (2 * q - 1) (2 * q - 1) 1 (2 * q - 1)
    (by omega) (by omega) (by rw [zmod_natCast_sub_one (m := 2 * q) (by omega),
      routeER1CaseII_apply_neg_one_neg_one, Nat.cast_one])
  have hs6 := seg_step_nat (F := routeER1CaseII (2 * q)) 1 (2 * q - 1) 2 (2 * q - 1) (by omega)
    (by omega) (by rw [routeER1CaseII_apply_i_one hm6 (by simp)
      (zmod_natCast_ne_zero_of_pos_lt (by omega) (by omega))]; norm_num)
  have hs7 := seg_step_nat (F := routeER1CaseII (2 * q)) 2 (2 * q - 1) 3 (2 * q - 1) (by omega)
    (by omega) (by rw [zmod_natCast_sub_one (m := 2 * q) (by omega), show ((2 : ℕ) : ZMod (2 * q))
      = 2 from by norm_num, routeER1CaseII_apply_two_neg_one hm6]; norm_num)
  have hs8 := step_last_II (i := 3) hm6 (by omega)
  rw [show ((4 : ℕ) : ZMod (2 * q)) = 4 from by norm_num] at hs8
  exact firstReturn_of_step_seg h0 (seg_comp hs1 (seg_comp hs2 (seg_comp hs34
    (seg_comp hb1 (seg_comp hs5 (seg_comp hs6 (seg_comp hs7 hs8))))))) (by omega)

private lemma routeER1CaseII_neg_one_ret {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER1CaseII m) (L_lane m) (-1, 0) (routeERho1CaseII m (-1)) ∧
      ((routeER1CaseII m)^[routeERho1CaseII m (-1)]) (-1, 0) = (routeET1CaseII m (-1), 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have hnz : NeZero (2 * q) := ⟨by omega⟩
  rw [routeERho1CaseII_neg_one hm6, routeET1CaseII_neg_one hm6]
  have h0 := step0_II hm6 (zmod_natCast_sub_one (m := 2 * q) (by omega)) (by omega)
  rw [show 2 * q - 1 + 1 = 2 * q by omega] at h0
  have hs12 := seg_i0_i1_II hm6 (2 * q) 1 (.inr rfl) (by omega)
  have hb1 := seg_bulk_II hm6 2 1 (q - 2) q (q - 1) (by omega)
  have hs3 := seg_branch1_II hm6 q (q - 1) (q + 2) (by omega)
  have hb2 := seg_bulk_II hm6 (q + 2) (q - 1) (q - 2) (2 * q) (2 * q - 3) (by omega)
  have hs45 := seg_i0_i1_II hm6 (2 * q) (2 * q - 3) (.inr rfl) (by omega)
  have hs6 := seg_branch1_II hm6 2 (2 * q - 3) 4 (by omega)
  have hb3 := seg_bulk_II hm6 4 (2 * q - 3) 3 7 (2 * q) (by omega)
  rw [show ((7 : ℕ) : ZMod (2 * q)) = 7 from by norm_num, ZMod.natCast_self] at hb3
  exact firstReturn_of_step_seg h0 (seg_comp hs12 (seg_comp hb1 (seg_comp hs3
    (seg_comp hb2 (seg_comp hs45 (seg_comp hs6 hb3)))))) (by omega)

/-- First-return map `routeET1CaseII` and return times `routeERho1CaseII` on `L_lane m` for
`routeER1CaseII m`, valid for all even `m ≥ 10` (in particular whenever `m ≥ 6`, `Even m`, and
`m % 6 = 4`). -/
theorem routeER1CaseII_firstReturn {m : ℕ} (hm : 10 ≤ m) (heven : Even m) (x : ZMod m) :
    IsFirstReturnTime (routeER1CaseII m) (L_lane m) (x, 0) (routeERho1CaseII m x) ∧
      ((routeER1CaseII m)^[routeERho1CaseII m x]) (x, 0) = (routeET1CaseII m x, 0) := by
  have hm6 : 6 ≤ m := by omega
  have hnz : NeZero m := ⟨by omega⟩
  have hxlt : x.val < m := ZMod.val_lt x
  obtain ⟨q, hq_eq⟩ := heven; have hqm : m = 2 * q := by omega
  by_cases hx0 : x.val = 0
  · obtain rfl : x = 0 := (ZMod.val_eq_zero x).mp hx0
    rw [routeERho1CaseII_zero, routeET1CaseII_zero]
    exact firstReturn_one (routeER1CaseII_apply_zero_zero m)
  · by_cases hx1 : x.val = 1
    · obtain rfl : x = 1 := (ZMod.val_injective m) (by rw [hx1, v1 hm6])
      rw [routeERho1CaseII_one hm6, routeET1CaseII_one hm6]
      exact firstReturn_one (routeER1CaseII_apply_one_zero m)
    · by_cases hx2 : x.val = 2
      · obtain rfl : x = 2 := (ZMod.val_injective m) (by rw [hx2, v2 hm6])
        exact routeER1CaseII_two_ret (by omega) hqm
      · by_cases hxgen : x.val ≤ m - 4
        · rcases Nat.even_or_odd x.val with ⟨c, _⟩ | ⟨c, _⟩
          · exact routeER1CaseII_even_ret (by omega) hqm (c := c) (by omega) (by omega) hxgen
          · exact routeER1CaseII_odd_ret (by omega) hqm (c := c) (by omega) (by omega) hxgen
        · rcases (by omega : x.val = m - 3 ∨ x.val = m - 2 ∨ x.val = m - 1) with h | h | h
          · obtain rfl : x = -3 := by rw [← ZMod.natCast_zmod_val x, h, zmod_natCast_sub_three hm6]
            exact routeER1CaseII_neg_three_ret (by omega) hqm
          · obtain rfl : x = -2 := by
              rw [← ZMod.natCast_zmod_val x, h, zmod_natCast_sub_two (by omega)]
            rw [routeERho1CaseII_neg_two hm6, routeET1CaseII_neg_two hm6]
            exact firstReturn_one (routeER1CaseII_apply_neg_two_zero m)
          · obtain rfl : x = -1 := by
              rw [← ZMod.natCast_zmod_val x, h, zmod_natCast_sub_one (by omega)]
            exact routeER1CaseII_neg_one_ret (by omega) hqm

/-- Total return-time sum identity for Color 1, Case II:
`∑ x : ZMod m, routeERho1CaseII m x = m ^ 2` for even `m ≥ 10`. -/
theorem sum_routeERho1CaseII {m : ℕ} [NeZero m] (hm : 10 ≤ m) (heven : Even m) :
    ∑ x : ZMod m, routeERho1CaseII m x = m ^ 2 := by
  obtain ⟨q, hqm⟩ := heven
  have hm2q : m = 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  rw [sum_zmod_eq_range, hm2q, show Finset.range (2 * q) = Finset.range ((2 * q - 3) + 3) by
    congr 1; omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    show 2 * q - 3 + 2 = 2 * q - 1 by omega, show 2 * q - 3 + 1 = 2 * q - 2 by omega,
    zmod_natCast_sub_one (by omega), zmod_natCast_sub_two (by omega), zmod_natCast_sub_three hm6,
    routeERho1CaseII_neg_one hm6, routeERho1CaseII_neg_two hm6, routeERho1CaseII_neg_three hm6,
    show 2 * q - 3 = 3 + 2 * (q - 3) by omega, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [routeERho1CaseII_zero, routeERho1CaseII_one hm6, routeERho1CaseII_two hm6, sum_range_two_mul]
  have hgen : ∑ k ∈ Finset.range (q - 3),
      (routeERho1CaseII (2 * q) ((3 + 2 * k : ℕ) : ZMod (2 * q)) +
        routeERho1CaseII (2 * q) ((3 + (2 * k + 1) : ℕ) : ZMod (2 * q))) =
      ∑ _ ∈ Finset.range (q - 3), (4 * q + 6) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    rw [routeERho1CaseII_odd (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
        (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
        (by rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨k + 1, by omega⟩),
      routeERho1CaseII_even (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
        (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
        (by rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨k + 2, by omega⟩)]
    ring
  rw [hgen, Finset.sum_const, Finset.card_range, smul_eq_mul]; zify [show 3 ≤ q by omega]; ring

end CaseIIProof

end Papers.arxiv_2603_24708
