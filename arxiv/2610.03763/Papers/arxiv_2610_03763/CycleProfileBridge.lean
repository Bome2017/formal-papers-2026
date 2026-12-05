module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03763.CycleProfileBridgeBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Profile Bridge and Cut-Spectrum Parametrization

This module completes the cycle-profile bridge from `CycleProfileBridgeBase` to `CutBasics`,
proving the one-crossing lemma (`local_crossing`) and the full piecewise excursion profile and
cut-spectrum parametrization (`cutProfile_eq_profile`, `cutSpectrum_image_sub_one_eq`,
`two_le_card_cutSpectrum_of_ne`, `cutProfile_eq_setDist`,
`card_sameCycle_cutClosure_of_internal`).

## Main declarations

* `Papers.arxiv_2610_03763.local_crossing`:
  the one-crossing determinant identity `det(U_-, U_+) = q` at a local minimum.
* `Papers.arxiv_2610_03763.cutProfile_eq_profile`,
  `Papers.arxiv_2610_03763.cutSpectrum_image_sub_one_eq`,
  `Papers.arxiv_2610_03763.two_le_card_cutSpectrum_of_ne`,
  `Papers.arxiv_2610_03763.cutProfile_eq_setDist`,
  `Papers.arxiv_2610_03763.card_sameCycle_cutClosure_of_internal`,
  `Papers.arxiv_2610_03763.displacement_sameCycle_cutClosure_of_internal`,
  `Papers.arxiv_2610_03763.cutClosure_9_2_7_example`:
  full piecewise excursion profile of `cutProfile q D s`, normalized cut spectrum description,
  distance formula `j_D(s) = dist(s, Z_q(D))`, closed-component lengths and primitive displacements
  in internal excursions, and the `(q, D, s) = (9, 2, 7)` peak example.

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{lem:local-crossing}`, `\label{fig:local-crossing}`: `local_crossing`.
* `\label{prop:profile}`, `\label{eq:profile-zeros}`:
  `cutProfile_eq_profile`, `cutSpectrum_image_sub_one_eq`, `two_le_card_cutSpectrum_of_ne`,
  `cutProfile_eq_setDist`, `card_sameCycle_cutClosure_of_internal`,
  `displacement_sameCycle_cutClosure_of_internal`, `cutClosure_9_2_7_example`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_03763

/-! ### Section 3: One Crossing at a Local Minimum -/

section LocalCrossing

/-- One crossing at a local minimum: if `1 ≤ d`, `d + 1 < q`, and
`fixedInitProfile q D (d - 1) = fixedInitProfile q D d + 1` and
`fixedInitProfile q D (d + 1) = fixedInitProfile q D d + 1`, then `fixedInitProfile q D d = 0`,
`v = (d : ZMod q) - D` lies in closed orbits of `P_{d-1}` and `P_{d+1}` with torus intersection
`1`, primitive classes `U_- = fixedInitClass q D (d - 1)` and `U_+ = fixedInitClass q D (d + 1)`
satisfying `det(U_-, U_+) = q` (hence `U_-.2 * U_+.1 < U_-.1 * U_+.2`), and both closed orbits have
multiplicity `1`. -/
theorem local_crossing {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ} (hd1 : 1 ≤ d) (hdq : d + 1 < q)
    (hleft : fixedInitProfile q D (d - 1) = fixedInitProfile q D d + 1)
    (hright : fixedInitProfile q D (d + 1) = fixedInitProfile q D d + 1) :
    let v : ZMod q := (d : ZMod q) - D
    let Uminus := fixedInitClass q D (d - 1)
    let Uplus := fixedInitClass q D (d + 1)
    fixedInitProfile q D d = 0 ∧
      ¬ (fixedInitPerm q D (d - 1)).SameCycle 0 v ∧
      ¬ (fixedInitPerm q D (d + 1)).SameCycle 0 v ∧
      torusIntersection q (orbitChain q D (d - 1) v).1 (orbitChain q D (d - 1) v).2
        (orbitChain q D (d + 1) v).1 (orbitChain q D (d + 1) v).2 = 1 ∧
      Uminus.1 * Uplus.2 - Uminus.2 * Uplus.1 = (q : ℤ) ∧
      Uminus.2 * Uplus.1 < Uminus.1 * Uplus.2 ∧
      chainDisp q (orbitChain q D (d - 1) v).1 (orbitChain q D (d - 1) v).2 = Uminus ∧
      chainDisp q (orbitChain q D (d + 1) v).1 (orbitChain q D (d + 1) v).2 = Uplus ∧
      ((Finset.univ : Finset (ZMod q)).filter
        fun u ↦ (fixedInitPerm q D (d - 1)).SameCycle v u).card = (vecLen Uminus).toNat ∧
      ((Finset.univ : Finset (ZMod q)).filter
        fun u ↦ (fixedInitPerm q D (d + 1)).SameCycle v u).card = (vecLen Uplus).toNat := by
  intro v Uminus Uplus
  have hdm1 : (d - 1) + 1 < q := by omega
  have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd1
  obtain ⟨_, hPa1, _⟩ := cut_move_step_aux D hdm1
  have hv_b1 : ((d - 1 : ℕ) : ZMod q) + 1 - D = v := by
    dsimp only [v]; rw [Nat.cast_sub hd1, Nat.cast_one]; ring
  have hnab1 : ¬ (fixedInitPerm q D (d - 1)).SameCycle (((d - 1 : ℕ) : ZMod q) - D) v := by
    have h := (cut_move_pred_aux D hdm1 (by rwa [hd_eq])).1; rwa [hv_b1] at h
  have hzv1 : ¬ (fixedInitPerm q D (d - 1)).SameCycle 0 v := fun h ↦ hnab1 (hPa1.symm.trans h)
  obtain ⟨_, _, hPb2⟩ := cut_move_step_aux D hdq
  have hzv2 : ¬ (fixedInitPerm q D (d + 1)).SameCycle 0 v := fun h ↦
    (cut_move_succ_aux D hdq hright).1 (h.symm.trans (by simpa using hPb2))
  have hinter : torusIntersection q (orbitChain q D (d - 1) v).1 (orbitChain q D (d - 1) v).2
      (orbitChain q D (d + 1) v).1 (orbitChain q D (d + 1) v).2 = 1 := by
    classical
    rw [torusIntersection_def]
    have hvD : (v + D).val = d := by
      simp only [v, sub_add_cancel, ZMod.val_natCast_of_lt (by omega : d < q)]
    have h1 : ∀ u : ZMod q, (orbitChain q D (d - 1) v).1 u *
        (orbitChain q D (d + 1) v).2 u = if u = v then 1 else 0 := fun u ↦ by
      rw [orbitChain_fst_apply, orbitChain_snd_apply]
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left ⟨.refl _ v, by rw [hvD]; omega⟩,
          ite_eq_left ⟨.refl _ v, by rw [hvD]; omega⟩, ite_eq_left rfl, mul_one]
      · have hne_d : (u + D).val ≠ d := fun h ↦ huv (by
          have hc : u + D = (d : ZMod q) := by rw [← h, ZMod.natCast_zmod_val]
          simp only [v, ← hc]; ring)
        rw [ite_eq_right huv]
        rcases lt_or_gt_of_ne hne_d with hlt | hgt
        · rw [ite_eq_right (fun h ↦ by omega), zero_mul]
        · rw [ite_eq_right (fun h : (fixedInitPerm q D (d + 1)).SameCycle v u ∧ (u + D).val < d + 1
            ↦ by omega), mul_zero]
    have h2 : ∀ u : ZMod q, (orbitChain q D (d - 1) v).2 u *
        (orbitChain q D (d + 1) v).1 (u + 1) = 0 := fun u ↦ by
      rw [orbitChain_snd_apply, orbitChain_fst_apply]
      by_cases hc : (fixedInitPerm q D (d - 1)).SameCycle v u ∧ (u + D).val < d - 1
      · have hval1 : (u + 1 + D).val = (u + D).val + 1 := by
          have hcast : (((u + D).val + 1 : ℕ) : ZMod q) = u + D + 1 := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [show u + 1 + D = u + D + 1 by ring, ← hcast, ZMod.val_natCast_of_lt (by omega)]
        rw [ite_eq_left hc, ite_eq_right (fun h ↦ by omega), mul_zero]
      · rw [ite_eq_right hc, zero_mul]
    simp [h1, h2]
  have hj1_pos : 0 < fixedInitProfile q D (d - 1) := by omega
  have hj2_pos : 0 < fixedInitProfile q D (d + 1) := by omega
  obtain ⟨m1, U1, hm1, hU1, heq1⟩ := exists_primitive_smul_orbitChain (by omega : d - 1 < q) hzv1
  obtain ⟨m2, U2, hm2, hU2, heq2⟩ := exists_primitive_smul_orbitChain hdq hzv2
  have hU1_eq : U1 = Uminus :=
    (fixedInitClass_spec (by omega : d - 1 < q) hj1_pos).2 hzv1 hm1 hU1 heq1
  have hU2_eq : U2 = Uplus := (fixedInitClass_spec hdq hj2_pos).2 hzv2 hm2 hU2 heq2
  subst hU1_eq hU2_eq
  have hdet := q_mul_torusIntersection_eq_det
    (isClosedOneChain_orbitChain (by omega : d - 1 < q) hzv1)
    (isClosedOneChain_orbitChain hdq hzv2)
  rw [hinter, mul_one, heq1, heq2] at hdet
  have hdet_mul : (m1 : ℤ) * m2 * (Uminus.1 * Uplus.2 - Uminus.2 * Uplus.1) = (q : ℤ) := by
    simp only [nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast,
      Prod.snd_natCast] at hdet; linarith
  have hU1_mem := isPrimitiveInStepLattice_of_mem_allPrimitiveRays hU1
  have hU2_mem := isPrimitiveInStepLattice_of_mem_allPrimitiveRays hU2
  obtain ⟨k, hk⟩ := dvd_det_of_mem_stepLattice hU1_mem.1.1 hU2_mem.1.1
  rw [hk] at hdet_mul
  have hmk : ((m1 : ℤ) * m2) * k = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q)) (by linarith)
  have hk1 : k = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmk with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · nlinarith [show (1 : ℤ) ≤ m1 by exact_mod_cast hm1,
        show (1 : ℤ) ≤ m2 by exact_mod_cast hm2]
  have hm12 : m1 * m2 = 1 := by
    exact_mod_cast (show ((m1 * m2 : ℕ) : ℤ) = 1 from by rw [hk1, mul_one] at hmk; simpa using hmk)
  have hm1_eq : m1 = 1 := by nlinarith
  have hm2_eq : m2 = 1 := by nlinarith
  have hdet_q : Uminus.1 * Uplus.2 - Uminus.2 * Uplus.1 = (q : ℤ) := by rw [hk, hk1, mul_one]
  have hdisp1 : chainDisp q (orbitChain q D (d - 1) v).1 (orbitChain q D (d - 1) v).2 = Uminus := by
    rw [heq1, hm1_eq, one_nsmul]
  have hdisp2 : chainDisp q (orbitChain q D (d + 1) v).1 (orbitChain q D (d + 1) v).2 = Uplus := by
    rw [heq2, hm2_eq, one_nsmul]
  have hcard1 : ((Finset.univ : Finset (ZMod q)).filter
      fun u ↦ (fixedInitPerm q D (d - 1)).SameCycle v u).card = (vecLen Uminus).toNat := by
    have hvlen := vecLen_chainDisp_orbitChain (by omega : d - 1 < q) hzv1
    rw [hdisp1] at hvlen
    have hnn : 0 ≤ vecLen Uminus := by rw [vecLen_def]; linarith [hU1_mem.2.1, hU1_mem.2.2]
    zify; rw [Int.toNat_of_nonneg hnn, ← hvlen]
  have hcard2 : ((Finset.univ : Finset (ZMod q)).filter
      fun u ↦ (fixedInitPerm q D (d + 1)).SameCycle v u).card = (vecLen Uplus).toNat := by
    have hvlen := vecLen_chainDisp_orbitChain hdq hzv2
    rw [hdisp2] at hvlen
    have hnn : 0 ≤ vecLen Uplus := by rw [vecLen_def]; linarith [hU2_mem.2.1, hU2_mem.2.2]
    zify; rw [Int.toNat_of_nonneg hnn, ← hvlen]
  have hjd0 : fixedInitProfile q D d = 0 := by
    by_contra hpos
    have hjd_pos : 0 < fixedInitProfile q D d := Nat.pos_of_ne_zero hpos
    have hc1 := (cut_move D hdm1).2 hj1_pos (by rwa [hd_eq])
    have hc2 := (cut_move D hdq).2 hjd_pos hj2_pos
    have hUeq : Uminus = Uplus := by
      dsimp only [Uminus, Uplus]; rw [← hc1, hd_eq, hc2]
    rw [hUeq] at hdet_q; linarith
  exact ⟨hjd0, hzv1, hzv2, hinter, hdet_q, by linarith, hdisp1, hdisp2, hcard1, hcard2⟩

end LocalCrossing

/-! ### Section 4: Piecewise Cycle Profile, Cut Spectrum, and Component Lengths -/

section CutProfileAndExcursions

private lemma eq_of_pairwise_of_mem_iff {α : Type*} {lt : α → α → Prop}
    (hirr : ∀ x, ¬ lt x x) (htri : ∀ x y, lt x y → ¬ lt y x)
    {l₁ l₂ : List α} (hp₁ : l₁.Pairwise lt) (hp₂ : l₂.Pairwise lt)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b t₂ =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := by
        by_contra hne
        have ha2 : a ∈ t₂ := by
          rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | h
          · exact absurd rfl hne
          · exact h
        have hb1 : b ∈ t₁ := by
          rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with h | h
          · exact absurd h.symm hne
          · exact h
        exact htri a b (hp₁.1 b hb1) (hp₂.1 a ha2)
      rw [hab]; congr 1
      refine ih hp₁.2 hp₂.2 fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with hxb | h
        · rw [← hab] at hxb; exact absurd (hxb ▸ hp₁.1 x hx) (hirr x)
        · exact h
      · rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem b hx)) with hxa | h
        · rw [hab] at hxa; exact absurd (hxa ▸ hp₂.1 x hx) (hirr x)
        · exact h

private lemma fixedInitProfile_left_descent {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    ∀ d ≤ Nat.gcd q D.val - 1, fixedInitProfile q D d = (Nat.gcd q D.val - 1) - d ∧
      (d < Nat.gcd q D.val - 1 →
        fixedInitClass q D d = (((q / Nat.gcd q D.val : ℕ) : ℤ), 0)) := by
  have hqpos : 0 < q := by omega
  have hgcd_lt := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
  have hd0_pos : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
  have hd1_pos : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
  have hR_lt : Nat.gcd q D.val - 1 < q - 1 := by omega
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    rcases d with _ | d
    · exact ⟨by simp [fixedInitProfile_zero],
        fun _ ↦ fixedInitClass_zero (by rwa [fixedInitProfile_zero])⟩
    · obtain ⟨ih_j, ih_c⟩ := ih d (Nat.lt_succ_self d) (by omega)
      have hjd : 0 < fixedInitProfile q D d := by omega
      have hcm := cut_move D (by omega : d + 1 < q)
      have hnot_inc : fixedInitProfile q D (d + 1) ≠ fixedInitProfile q D d + 1 := by
        intro hinc
        rcases eq_or_lt_of_le (Nat.zero_le d) with hd0 | hdpos
        · subst hd0
          have hj1 : 0 < fixedInitProfile q D 1 := by rw [hinc, ih_j]; omega
          have hc1 := hcm.2 hjd hj1; rw [ih_c (by omega)] at hc1
          have hle := (closed_orbit_card_bound (by omega : 1 < q) hj1).2.2.2.1
          rw [hc1, rayMultiplicity_xAxis, hinc, ih_j] at hle; omega
        · have hprev := (ih (d - 1) (by omega) (by omega)).1
          have hloc := local_crossing D hdpos (by omega : d + 1 < q)
            (by rw [hprev, ih_j]; omega) hinc
          omega
      have hdec : fixedInitProfile q D d = fixedInitProfile q D (d + 1) + 1 :=
        hcm.1.resolve_left hnot_inc
      refine ⟨by omega, fun hlt ↦ ?_⟩
      rw [hcm.2 hjd (by omega : 0 < fixedInitProfile q D (d + 1)), ih_c (by omega)]

private lemma fixedInitProfile_right_ascent {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    ∀ m ≤ Nat.gcd q (D + 1).val - 1,
      fixedInitProfile q D (q - 1 - m) = (Nat.gcd q (D + 1).val - 1) - m ∧
      (m < Nat.gcd q (D + 1).val - 1 →
        fixedInitClass q D (q - 1 - m) = (0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ))) := by
  have hqpos : 0 < q := by omega
  have hgcd_lt := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
  have hd0_pos : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
  have hd1_pos : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
  have hL_lt : Nat.gcd q (D + 1).val - 1 < q - 1 := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases m with _ | m
    · simp only [Nat.sub_zero]
      exact ⟨fixedInitProfile_pred q D,
        fun _ ↦ fixedInitClass_pred (by rwa [fixedInitProfile_pred])⟩
    · obtain ⟨ih_j, ih_c⟩ := ih m (Nat.lt_succ_self m) (by omega)
      set e := q - 1 - (m + 1)
      have he_succ : e + 1 = q - 1 - m := by omega
      have hje1 : 0 < fixedInitProfile q D (e + 1) := by rw [he_succ, ih_j]; omega
      have hcm := cut_move D (by omega : e + 1 < q)
      have hnot_dec : fixedInitProfile q D e ≠ fixedInitProfile q D (e + 1) + 1 := by
        intro hdec
        rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hmpos
        · subst hm0
          have hje : 0 < fixedInitProfile q D e := by omega
          have hc := hcm.2 hje hje1; rw [he_succ, ih_c (by omega)] at hc
          have hle := (closed_orbit_card_bound (by omega : e < q) hje).2.2.2.1
          rw [← hc, rayMultiplicity_yAxis, hdec, he_succ, ih_j] at hle; omega
        · have hprev := (ih (m - 1) (by omega) (by omega)).1
          have hloc := local_crossing D (by omega : 1 ≤ e + 1) (by omega : e + 1 + 1 < q)
            (by rw [Nat.add_sub_cancel]; exact hdec)
            (by rw [show (e + 1) + 1 = q - 1 - (m - 1) by omega, hprev, he_succ, ih_j]; omega)
          omega
      have hinc : fixedInitProfile q D (e + 1) = fixedInitProfile q D e + 1 :=
        hcm.1.resolve_right hnot_dec
      refine ⟨by rw [he_succ, ih_j] at hinc; omega, fun hlt ↦ ?_⟩
      have hje : 0 < fixedInitProfile q D e := by rw [he_succ, ih_j] at hinc; omega
      rw [← hcm.2 hje hje1, he_succ, ih_c (by omega)]

private lemma excursion_profile_eq {q : ℕ} [NeZero q] (D : ZMod q) {a b : ℕ}
    (hab : a < b) (hbq : b < q)
    (hja : fixedInitProfile q D a = 0) (hjb : fixedInitProfile q D b = 0)
    (hpos : ∀ d, a < d → d < b → 0 < fixedInitProfile q D d) :
    let W := fixedInitClass q D (a + 1)
    let h := (b - a) / 2
    1 ≤ h ∧ b - a = 2 * h ∧ W ∈ allPrimitiveRays q D ∧ h ≤ rayMultiplicity q W ∧
      (∀ d, a ≤ d → d ≤ b → fixedInitProfile q D d = min (d - a) (b - d)) ∧
      (∀ d, a < d → d < b → fixedInitClass q D d = W) ∧
      (h = rayMultiplicity q W → ∀ d, a < d → d < b →
        ∀ z : ZMod q, ¬ (fixedInitPerm q D d).SameCycle 0 z →
          ((Finset.univ : Finset (ZMod q)).filter
            fun u ↦ (fixedInitPerm q D d).SameCycle z u).card = (vecLen W).toNat) := by
  classical
  intro W h
  have ha1_eq : fixedInitProfile q D (a + 1) = 1 := by
    rcases (cut_move D (by omega : a + 1 < q)).1 with hinc | hdec <;> omega
  have hab2 : a + 1 < b := by
    by_contra! hle
    have : b = a + 1 := by omega
    subst this; omega
  have hb1_eq : fixedInitProfile q D (b - 1) = 1 := by
    rcases (cut_move D (by omega : (b - 1) + 1 < q)).1 with hinc | hdec <;>
      rw [Nat.sub_add_cancel (by omega)] at * <;> omega
  have hex : ∃ p, a + 1 ≤ p ∧ p < b ∧
      fixedInitProfile q D p = fixedInitProfile q D (p + 1) + 1 :=
    ⟨b - 1, by omega, by omega, by rw [Nat.sub_add_cancel (by omega)]; omega⟩
  set p := Nat.find hex
  have hp_spec := Nat.find_spec hex
  have hp_lo : a + 1 ≤ p := hp_spec.1
  have hp_hi : p < b := hp_spec.2.1
  have hp_dec : fixedInitProfile q D p = fixedInitProfile q D (p + 1) + 1 := hp_spec.2.2
  have hup_step : ∀ d, a ≤ d → d < p → fixedInitProfile q D (d + 1) = fixedInitProfile q D d + 1 :=
    fun d hda hdp ↦ by
      rcases eq_or_lt_of_le hda with rfl | hda_lt
      · omega
      · have hmin := Nat.find_min hex hdp; push Not at hmin
        exact (cut_move D (by omega : d + 1 < q)).1.resolve_right (hmin (by omega) (by omega))
  have hup : ∀ d, a ≤ d → d ≤ p → fixedInitProfile q D d = d - a := fun d hda hdp ↦ by
    obtain ⟨t, rfl⟩ : ∃ t, d = a + t := ⟨d - a, by omega⟩
    induction t with
    | zero => simpa using hja
    | succ t ih =>
      have h1 := ih (by omega) (by omega); have h2 := hup_step (a + t) (by omega) (by omega)
      rw [show a + (t + 1) = a + t + 1 by omega, h2, h1]; omega
  have hdown_step : ∀ d, p ≤ d → d < b →
      fixedInitProfile q D d = fixedInitProfile q D (d + 1) + 1 := fun d hpd hdb ↦ by
    obtain ⟨t, rfl⟩ : ∃ t, d = p + t := ⟨d - p, by omega⟩
    induction t with
    | zero => simpa using hp_dec
    | succ t ih =>
      have hprev := ih (by omega) (by omega)
      have hmid_pos : 0 < fixedInitProfile q D (p + t + 1) := hpos _ (by omega) (by omega)
      have hnot_inc : fixedInitProfile q D (p + t + 2) ≠ fixedInitProfile q D (p + t + 1) + 1 :=
        fun hinc ↦ by
          have := local_crossing D (by omega : 1 ≤ p + t + 1) (by omega : (p + t + 1) + 1 < q)
            (by simpa [Nat.add_sub_cancel] using hprev) hinc
          omega
      exact (cut_move D (by omega : (p + t + 1) + 1 < q)).1.resolve_left hnot_inc
  have hdown : ∀ d, p ≤ d → d ≤ b → fixedInitProfile q D d = b - d := fun d hpd hdb ↦ by
    obtain ⟨t, ht⟩ : ∃ t, d = b - t := ⟨b - d, by omega⟩
    subst ht
    induction t with
    | zero => simpa using hjb
    | succ t ih =>
      have h1 := ih (by omega) (by omega); have h2 := hdown_step (b - (t + 1)) (by omega) (by omega)
      rw [show b - (t + 1) + 1 = b - t by omega] at h2; omega
  have hp_eq : p - a = b - p := by rw [← hup p (by omega) le_rfl, hdown p le_rfl (by omega)]
  have hba_eq : b - a = 2 * (p - a) := by omega
  have hh_eq : h = p - a := by dsimp only [h]; omega
  have hj_min : ∀ d, a ≤ d → d ≤ b → fixedInitProfile q D d = min (d - a) (b - d) :=
    fun d hda hdb ↦ by
      rcases le_total d p with hdp | hpd
      · rw [hup d hda hdp]; omega
      · rw [hdown d hpd hdb]; omega
  have hW_const : ∀ d, a < d → d < b → fixedInitClass q D d = W := fun d hda hdb ↦ by
    obtain ⟨t, rfl⟩ : ∃ t, d = (a + 1) + t := ⟨d - (a + 1), by omega⟩
    induction t with
    | zero => simp [W]
    | succ t ih =>
      rw [← ih (by omega) (by omega)]
      exact (cut_move D (by omega : (a + 1 + t) + 1 < q)).2
        (hpos _ (by omega) (by omega)) (hpos _ (by omega) (by omega))
  have hbound := closed_orbit_card_bound (by omega : p < q) (hpos p (by omega) hp_hi)
  rw [hW_const p (by omega) hp_hi] at hbound
  refine ⟨by omega, by rw [hh_eq]; exact hba_eq,
    (fixedInitClass_spec (by omega : a + 1 < q) (by omega)).1,
    by rw [hh_eq, ← hup p (by omega) le_rfl]; exact hbound.2.2.2.1, hj_min, hW_const, ?_⟩
  intro hh_peak d hda hdb z hz
  have hcard_p := hbound.2.2.2.2.2 (by rw [hup p (by omega) le_rfl, ← hh_eq, hh_peak])
  rcases le_total d p with hdp | hpd
  · have htrans : ∀ k, d + k ≤ p → ¬ (fixedInitPerm q D (d + k)).SameCycle 0 z ∧
        ∀ u, (fixedInitPerm q D (d + k)).SameCycle z u ↔ (fixedInitPerm q D d).SameCycle z u := by
      intro k hdk
      induction k with
      | zero => simp [hz]
      | succ k ih =>
        obtain ⟨hzk, hiffk⟩ := ih (by omega)
        have hstep := sameCycle_succ_of_profile_succ (by omega : (d + k) + 1 < q)
          (hup_step (d + k) (by omega) (by omega)) hzk
        exact ⟨hstep.1, fun u ↦ (hstep.2 u).trans (hiffk u)⟩
    obtain ⟨hzp, hiff⟩ := htrans (p - d) (by omega)
    rw [Nat.add_sub_cancel' hdp] at hzp hiff
    rw [show (Finset.univ.filter fun u ↦ (fixedInitPerm q D d).SameCycle z u) =
      Finset.univ.filter fun u ↦ (fixedInitPerm q D p).SameCycle z u from by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hiff u).symm]
    exact hcard_p z hzp
  · have htrans : ∀ k, p + k ≤ d → ¬ (fixedInitPerm q D (d - k)).SameCycle 0 z ∧
        ∀ u, (fixedInitPerm q D d).SameCycle z u ↔ (fixedInitPerm q D (d - k)).SameCycle z u := by
      intro k hpk
      induction k with
      | zero => simp [hz]
      | succ k ih =>
        obtain ⟨hzk, hiffk⟩ := ih (by omega)
        have hsub1 : (d - (k + 1)) + 1 = d - k := by omega
        have hstep := sameCycle_pred_of_profile_pred (D := D)
          (by omega : (d - (k + 1)) + 1 < q)
          (by convert hdown_step (d - (k + 1)) (by omega) (by omega) using 2) (by rwa [hsub1])
        exact ⟨hstep.1, fun u ↦ (hiffk u).trans (by rw [← hsub1]; exact hstep.2 u)⟩
    obtain ⟨hzp, hiff⟩ := htrans (d - p) (by omega)
    rw [show d - (d - p) = p by omega] at hzp hiff
    rw [show (Finset.univ.filter fun u ↦ (fixedInitPerm q D d).SameCycle z u) =
      Finset.univ.filter fun u ↦ (fixedInitPerm q D p).SameCycle z u from by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff u]
    exact hcard_p z hzp

private lemma zero_excursion_rays {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) (zs : List ℕ) (hm1 : 1 ≤ zs.length - 1)
    (hzs0 : zs[0]'(by omega) = Nat.gcd q D.val - 1)
    (hzsm : zs[zs.length - 1]'(by omega) = (q - 1) - (Nat.gcd q (D + 1).val - 1))
    (hzs_lt : ∀ r : Fin (zs.length - 1), zs[r.1]'(by omega) < zs[r.1 + 1]'(by omega))
    (hzs_zero : ∀ i (hi : i < zs.length), fixedInitProfile q D zs[i] = 0)
    (hno_zero : ∀ r : Fin (zs.length - 1), ∀ d,
      zs[r.1]'(by omega) < d → d < zs[r.1 + 1]'(by omega) → 0 < fixedInitProfile q D d) :
    let N := q - 1
    let k := (internalPrimitiveRays q D).length
    ∀ i : Fin k,
      let a := N - cutZero q D (i + 1)
      let b := N - cutZero q D i
      let U := (internalPrimitiveRays q D)[i]
      let H := rayMultiplicity q U
      a < b ∧ b < q ∧ b - a = 2 * H ∧
      (∀ d, a ≤ d → d ≤ b → fixedInitProfile q D d = min (d - a) (b - d)) ∧
      (∀ d, a < d → d < b → fixedInitClass q D d = U) ∧
      (∀ d, a < d → d < b → ∀ z : ZMod q, ¬ (fixedInitPerm q D d).SameCycle 0 z →
        ((Finset.univ : Finset (ZMod q)).filter
          fun u ↦ (fixedInitPerm q D d).SameCycle z u).card = (vecLen U).toNat) := by
  intro N k
  set m := zs.length - 1
  set L := Nat.gcd q (D + 1).val - 1
  set R := Nat.gcd q D.val - 1
  have hqpos : 0 < q := by omega
  have hgcd_lt := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
  have hd0 : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
  have hd1 : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
  have hLR : L + R < N := by omega
  have hleft_desc := fixedInitProfile_left_descent hq hD0 hD1
  have hright_asc_raw := fixedInitProfile_right_ascent hq hD0 hD1
  have hright_asc : ∀ d, N - L ≤ d → d ≤ N → fixedInitProfile q D d = d - (N - L) := by
    intro d hd1' hd2'
    have h := (hright_asc_raw (N - d) (by omega)).1
    rwa [show N - (N - d) = d by omega, show L - (N - d) = d - (N - L) by omega] at h
  have hzs_mono : ∀ ⦃i j : ℕ⦄ (hi : i < zs.length) (hj : j < zs.length), i ≤ j →
      zs[i] ≤ zs[j] := by
    intro i j hi hj hij
    obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
    induction t with
    | zero => simp
    | succ t ih => exact (ih (by omega) (by omega)).trans (hzs_lt ⟨i + t, by omega⟩).le
  have hzm_get : zs[m]'(by omega) = N - L := by dsimp only [m]; exact hzsm
  have hzs_bound : ∀ i (hi : i < zs.length), R ≤ zs[i] ∧ zs[i] ≤ N - L := fun i hi ↦
    ⟨by simpa [hzs0] using hzs_mono (by omega : 0 < zs.length) hi (Nat.zero_le i),
     by rw [← hzm_get]; exact hzs_mono hi (by omega : m < zs.length) (by omega)⟩
  let z : ℕ → ℕ := fun i ↦ if hi : i < zs.length then zs[i] else 0
  have hz_eq : ∀ i (hi : i < zs.length), z i = zs[i] := fun i hi ↦ dite_eq_left hi
  have hz0 : z 0 = R := by rw [hz_eq 0 (by omega)]; exact hzs0
  have hzm : z m = N - L := by rw [hz_eq m (by omega)]; exact hzm_get
  have hz_lt : ∀ r < m, z r < z (r + 1) := fun r hr ↦ by
    rw [hz_eq r (by omega), hz_eq (r + 1) (by omega)]; exact hzs_lt ⟨r, hr⟩
  have hz_bound : ∀ i ≤ m, R ≤ z i ∧ z i ≤ N - L := fun i hi ↦ by
    rw [hz_eq i (by omega)]; exact hzs_bound i (by omega)
  let W : ℕ → ℤ × ℤ := fun r ↦ fixedInitClass q D (z r + 1)
  let h : ℕ → ℕ := fun r ↦ (z (r + 1) - z r) / 2
  have hex_r : ∀ r < m,
      1 ≤ h r ∧ z (r + 1) - z r = 2 * h r ∧ W r ∈ allPrimitiveRays q D ∧
      h r ≤ rayMultiplicity q (W r) ∧
      (∀ d, z r ≤ d → d ≤ z (r + 1) → fixedInitProfile q D d = min (d - z r) (z (r + 1) - d)) ∧
      (∀ d, z r < d → d < z (r + 1) → fixedInitClass q D d = W r) ∧
      (h r = rayMultiplicity q (W r) → ∀ d, z r < d → d < z (r + 1) →
        ∀ u : ZMod q, ¬ (fixedInitPerm q D d).SameCycle 0 u →
          ((Finset.univ : Finset (ZMod q)).filter
            fun v ↦ (fixedInitPerm q D d).SameCycle u v).card = (vecLen (W r)).toNat) := by
    intro r hr
    have hhi : z (r + 1) < q := by have := (hz_bound (r + 1) (by omega)).2; omega
    exact excursion_profile_eq D (hz_lt r hr) hhi
      (by rw [hz_eq r (by omega)]; exact hzs_zero r (by omega))
      (by rw [hz_eq (r + 1) (by omega)]; exact hzs_zero (r + 1) (by omega))
      (fun d hlo hhi' ↦ by
        rw [hz_eq r (by omega)] at hlo; rw [hz_eq (r + 1) (by omega)] at hhi'
        exact hno_zero ⟨r, hr⟩ d hlo hhi')
  have hdet_step : ∀ r, r + 1 < m →
      (W r).1 * (W (r + 1)).2 - (W r).2 * (W (r + 1)).1 = (q : ℤ) := fun r hr ↦ by
    have hE0 := hex_r r (by omega); have hE1 := hex_r (r + 1) hr
    have hzd : fixedInitProfile q D (z (r + 1)) = 0 := by
      rw [hz_eq (r + 1) (by omega)]; exact hzs_zero _ (by omega)
    have hloc := local_crossing D (by have := hE0.1; have := hE0.2.1; omega : 1 ≤ z (r + 1))
      (by have := (hz_bound (r + 1 + 1) (by omega)).2; have := hE1.1; have := hE1.2.1; omega :
        z (r + 1) + 1 < q)
      (by rw [hE0.2.2.2.2.1 (z (r + 1) - 1) (by have := hE0.1; have := hE0.2.1; omega) (by omega),
        hzd]; omega)
      (by rw [hE1.2.2.2.2.1 (z (r + 1) + 1) (by omega) (by have := hE1.1; have := hE1.2.1; omega),
        hzd]; omega)
    have hdet := hloc.2.2.2.2.1
    rwa [hE0.2.2.2.2.2.1 (z (r + 1) - 1) (by have := hE0.1; have := hE0.2.1; omega) (by omega),
      hE1.2.2.2.2.2.1 (z (r + 1) + 1) (by omega)
        (by have := hE1.1; have := hE1.2.1; omega)] at hdet
  have hW_mem : ∀ r < m, IsPrimitiveInStepLattice q D (W r) ∧ 0 ≤ (W r).1 ∧ 0 ≤ (W r).2 :=
    fun r hr ↦ isPrimitiveInStepLattice_of_mem_allPrimitiveRays (hex_r r hr).2.2.1
  have hqz : (0 : ℤ) < q := Nat.cast_pos.mpr hqpos
  have hW0_y : 0 < (W 0).2 := by
    by_cases hR0 : R = 0
    · have hle := (hex_r 0 hm1).2.2.2.1; have h1 := (hex_r 0 hm1).1
      rcases eq_or_lt_of_le (hW_mem 0 hm1).2.2 with hy0 | hypos
      · have hWm := (hex_r 0 hm1).2.2.1
        rw [allPrimitiveRays_def, List.mem_append, List.singleton_append, List.mem_cons,
          List.mem_singleton] at hWm
        rcases hWm with (h_y | h_i) | h_x
        · have hy_pos : (0 : ℤ) < ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ) := by
            exact_mod_cast Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_left _ _)) hd1
          rw [h_y] at hy0; simp at hy0; omega
        · obtain ⟨_, hy_pos, _⟩ := mem_internalPrimitiveRays_iff.mp h_i; omega
        · rw [h_x, rayMultiplicity_xAxis] at hle; omega
      · exact hypos
    · have hE0 := hex_r 0 hm1
      have hRp1_lt : R + 1 < z 1 := by
        have h1 := hE0.1; have h2 := hE0.2.1; rw [zero_add, hz0] at h2; omega
      have hjr : fixedInitProfile q D (R + 1) = fixedInitProfile q D R + 1 := by
        have h3 := hE0.2.2.2.2.1 (R + 1) (by rw [hz0]; omega) (by omega)
        rw [hz0] at h3; rw [h3, (hleft_desc R le_rfl).1]; omega
      have hdet := (local_crossing D (Nat.pos_of_ne_zero hR0)
        (by have := (hz_bound 1 (by omega)).2; omega)
        (by rw [(hleft_desc (R - 1) (by omega)).1, (hleft_desc R le_rfl).1]; omega) hjr).2.2.2.2.1
      rw [(hleft_desc (R - 1) (by omega)).2 (by omega),
        hE0.2.2.2.2.2.1 (R + 1) (by rw [hz0]; omega) hRp1_lt] at hdet
      have hx_pos : (0 : ℤ) < ((q / Nat.gcd q D.val : ℕ) : ℤ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_left _ _)) hd0
      simp only [zero_mul, sub_zero] at hdet
      exact (mul_pos_iff_of_pos_left hx_pos).mp (hdet.symm ▸ hqz)
  have hWm_x : 0 < (W (m - 1)).1 := by
    by_cases hL0 : L = 0
    · have hle := (hex_r (m - 1) (by omega)).2.2.2.1; have h1 := (hex_r (m - 1) (by omega)).1
      rcases eq_or_lt_of_le (hW_mem (m - 1) (by omega)).2.1 with hx0 | hxpos
      · have hWm := (hex_r (m - 1) (by omega)).2.2.1
        rw [allPrimitiveRays_def, List.mem_append, List.singleton_append, List.mem_cons,
          List.mem_singleton] at hWm
        rcases hWm with (h_y | h_i) | h_x
        · rw [h_y, rayMultiplicity_yAxis] at hle; omega
        · obtain ⟨hx_pos, _⟩ := mem_internalPrimitiveRays_iff.mp h_i; omega
        · have hx_pos : (0 : ℤ) < ((q / Nat.gcd q D.val : ℕ) : ℤ) := by
            exact_mod_cast Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_left _ _)) hd0
          rw [h_x] at hx0; simp at hx0; omega
      · exact hxpos
    · have hEm := hex_r (m - 1) (by omega)
      have hz_last : z (m - 1 + 1) = N - L := by rw [show m - 1 + 1 = m by omega, hzm]
      have hNL_m1 : z (m - 1) < (N - L) - 1 := by
        have h1 := hEm.1; have h2 := hEm.2.1; rw [hz_last] at h2; omega
      have hjl : fixedInitProfile q D ((N - L) - 1) = fixedInitProfile q D (N - L) + 1 := by
        have h1 := hEm.2.2.2.2.1 ((N - L) - 1) (by omega) (by rw [hz_last]; omega)
        rw [hz_last] at h1; rw [h1, hright_asc (N - L) le_rfl (by omega)]; omega
      have hdet := (local_crossing D (by omega : 1 ≤ N - L) (by omega : (N - L) + 1 < q) hjl
        (by rw [hright_asc ((N - L) + 1) (by omega) (by omega),
          hright_asc (N - L) le_rfl (by omega)]; omega)).2.2.2.2.1
      have hc2 : fixedInitClass q D ((N - L) + 1) =
          (0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ)) := by
        have h := (hright_asc_raw (L - 1) (by omega)).2 (by omega)
        rwa [show q - 1 - (L - 1) = (N - L) + 1 by omega] at h
      rw [hEm.2.2.2.2.2.1 ((N - L) - 1) hNL_m1 (by rw [hz_last]; omega), hc2] at hdet
      have hy_pos : (0 : ℤ) < ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_left _ _)) hd1
      simp only [mul_zero, sub_zero] at hdet
      exact (mul_pos_iff_of_pos_right hy_pos).mp (hdet.symm ▸ hqz)
  have hW_y_pos : ∀ r < m, 0 < (W r).2 := fun r hr ↦ by
    induction r with
    | zero => exact hW0_y
    | succ r ih =>
      have hdet := hdet_step r hr; have hprev := ih (by omega); have hx2 := (hW_mem (r + 1) hr).2.1
      by_contra! hy0
      have hy_eq : (W (r + 1)).2 = 0 := by have := (hW_mem (r + 1) hr).2.2; omega
      rw [hy_eq, mul_zero, zero_sub] at hdet
      exact absurd (hdet.symm ▸ hqz) (not_lt.mpr (neg_nonpos.mpr (mul_nonneg hprev.le hx2)))
  have hW_x_aux : ∀ t ≤ m - 1, 0 < (W ((m - 1) - t)).1 := fun t ht ↦ by
    induction t with
    | zero => simpa using hWm_x
    | succ t ih =>
      have hnext := ih (by omega); have hdet := hdet_step ((m - 1) - (t + 1)) (by omega)
      rw [show (m - 1) - (t + 1) + 1 = (m - 1) - t by omega] at hdet
      have hy1 := (hW_mem ((m - 1) - (t + 1)) (by omega)).2.2
      by_contra! hx0
      have hx_eq : (W ((m - 1) - (t + 1))).1 = 0 := by
        have := (hW_mem ((m - 1) - (t + 1)) (by omega)).2.1; omega
      rw [hx_eq, zero_mul, zero_sub] at hdet
      exact absurd (hdet.symm ▸ hqz) (not_lt.mpr (neg_nonpos.mpr (mul_nonneg hy1 hnext.le)))
  have hW_x_pos : ∀ r < m, 0 < (W r).1 := fun r hr ↦ by
    simpa [show (m - 1) - ((m - 1) - r) = r by omega] using hW_x_aux ((m - 1) - r) (by omega)
  have hW_internal : ∀ r < m, W r ∈ internalPrimitiveRays q D := fun r hr ↦ by
    have hmem := (hex_r r hr).2.2.1
    rw [allPrimitiveRays_def, List.mem_append, List.singleton_append, List.mem_cons,
      List.mem_singleton] at hmem
    rcases hmem with (hy | hi) | hx
    · have := hW_x_pos r hr; rw [hy] at this; simp at this
    · exact hi
    · have := hW_y_pos r hr; rw [hx] at this; simp at this
  have hW_slope : ∀ i j, i < j → j < m → (W j).1 * (W i).2 < (W i).1 * (W j).2 := by
    intro i j hij hj
    obtain ⟨t, rfl⟩ : ∃ t, j = i + 1 + t := ⟨j - (i + 1), by omega⟩
    induction t with
    | zero => have hdet := hdet_step i hj; linarith only [hdet, hqz]
    | succ t ih =>
      have h1 := ih (by omega) (by omega); have h2 := hdet_step (i + 1 + t) hj
      have h2_lt : (W (i + 1 + (t + 1))).1 * (W (i + 1 + t)).2 <
          (W (i + 1 + t)).1 * (W (i + 1 + (t + 1))).2 := by
        rw [show i + 1 + (t + 1) = i + 1 + t + 1 by omega]; linarith only [h2, hqz]
      have hmul : (W (i + 1 + t)).2 * ((W (i + 1 + (t + 1))).1 * (W i).2) <
          (W (i + 1 + t)).2 * ((W i).1 * (W (i + 1 + (t + 1))).2) := by
        nlinarith [hW_y_pos i (by omega), hW_y_pos (i + 1 + (t + 1)) hj]
      exact lt_of_mul_lt_mul_left hmul (hW_y_pos (i + 1 + t) (by omega)).le
  let Wrev : List (ℤ × ℤ) := ((List.range m).map W).reverse
  have hWrev_pw : Wrev.Pairwise (fun u v ↦ u.1 * v.2 < v.1 * u.2) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    dsimp only [Wrev] at hi hj ⊢
    simp only [List.length_reverse, List.length_map, List.length_range] at hi hj
    simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range]
    exact hW_slope (m - 1 - j) (m - 1 - i) (by omega) (by omega)
  have hWrev_nd : Wrev.Nodup :=
    (hWrev_pw.imp (fun {a b} (h : a.1 * b.2 < b.1 * a.2) ↦
      (fun (hEq : a = b) ↦ lt_irrefl _ (hEq ▸ h) : a ≠ b))).nodup
  have htele : ∀ n ≤ m, z 0 + ∑ r ∈ Finset.range n, (z (r + 1) - z r) = z n := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih (by omega)]; have := (hz_lt n (by omega)).le; omega
  have hsum_h : 2 * (∑ r ∈ Finset.range m, h r) = N - L - R := by
    have htele_m := htele m le_rfl; rw [hz0, hzm] at htele_m
    have hsum_eq : ∑ r ∈ Finset.range m, 2 * h r = ∑ r ∈ Finset.range m, (z (r + 1) - z r) :=
      Finset.sum_congr rfl fun r hr ↦ (hex_r r (Finset.mem_range.mp hr)).2.1.symm
    rw [Finset.mul_sum, hsum_eq]; omega
  have htot := total_multiplicity_eq q D
  have hsum_rays : ((internalPrimitiveRays q D).map (rayMultiplicity q)).sum =
      ∑ r ∈ Finset.range m, h r := by omega
  have hWrev_sum : (Wrev.map (rayMultiplicity q)).sum =
      ∑ r ∈ Finset.range m, rayMultiplicity q (W r) := by
    have hsr : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
    dsimp only [Wrev]; rw [List.map_reverse, List.sum_reverse, List.map_map]
    exact hsr m (fun r ↦ rayMultiplicity q (W r))
  let S₁ := Wrev.toFinset; let S₂ := (internalPrimitiveRays q D).toFinset
  have hS_sub : S₁ ⊆ S₂ := fun u hu ↦ by
    dsimp only [S₁, Wrev] at hu; rw [List.mem_toFinset, List.mem_reverse, List.mem_map] at hu
    rcases hu with ⟨r, hr, rfl⟩; exact List.mem_toFinset.mpr (hW_internal r (List.mem_range.mp hr))
  have hS1_sum : ∑ u ∈ S₁, rayMultiplicity q u =
      ∑ r ∈ Finset.range m, rayMultiplicity q (W r) := by
    rw [← hWrev_sum, List.sum_toFinset _ hWrev_nd]
  have hS2_sum : ∑ u ∈ S₂, rayMultiplicity q u =
      ((internalPrimitiveRays q D).map (rayMultiplicity q)).sum :=
    List.sum_toFinset _ (nodup_internalPrimitiveRays q D)
  have hsdiff := Finset.sum_sdiff hS_sub (f := rayMultiplicity q)
  have hle_sum : ∑ r ∈ Finset.range m, h r ≤ ∑ r ∈ Finset.range m, rayMultiplicity q (W r) :=
    Finset.sum_le_sum fun r hr ↦ (hex_r r (Finset.mem_range.mp hr)).2.2.2.1
  have hsdiff_zero : ∑ u ∈ S₂ \ S₁, rayMultiplicity q u = 0 := by omega
  have hS_eq : S₁ = S₂ := Finset.Subset.antisymm hS_sub fun u hu2 ↦ by
    by_contra hu1
    have := one_le_rayMultiplicity_of_mem (List.mem_toFinset.mp hu2)
    have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (rayMultiplicity q x))
      (Finset.mem_sdiff.mpr ⟨hu2, hu1⟩)
    omega
  have hWrev_eq : Wrev = internalPrimitiveRays q D :=
    eq_of_pairwise_of_mem_iff (lt := fun u v ↦ u.1 * v.2 < v.1 * u.2)
      (fun _ h ↦ lt_irrefl _ h) (fun _ _ h1 h2 ↦ lt_asymm h1 h2)
      hWrev_pw (pairwise_internalPrimitiveRays q D) fun u ↦ by
        rw [← List.mem_toFinset, ← List.mem_toFinset]; exact Finset.ext_iff.mp hS_eq u
  have hh_eq : ∀ r ∈ Finset.range m, h r = rayMultiplicity q (W r) :=
    (Finset.sum_eq_sum_iff_of_le fun s hs ↦ (hex_r s (Finset.mem_range.mp hs)).2.2.2.1).mp
      (by omega)
  have hm_eq : m = k := by
    have hlen := congrArg List.length hWrev_eq; dsimp only [Wrev, k] at hlen; simpa using hlen
  have hW_eq_int : ∀ i : Fin k, W (k - 1 - i.1) = (internalPrimitiveRays q D)[i] := fun i ↦ by
    have hget : Wrev[i.1]'(by rw [hWrev_eq]; exact i.2) = (internalPrimitiveRays q D)[i.1]'i.2 :=
      by congr 1
    dsimp only [Wrev] at hget; simpa [hm_eq] using hget
  have hzs_rev : ∀ t ≤ k, z (k - t) = N - cutZero q D t := fun t ht ↦ by
    induction t with
    | zero => rw [Nat.sub_zero, ← hm_eq, hzm, cutZero_zero]
    | succ t ih =>
      have hprev := ih (by omega); have hr_lt : k - (t + 1) < m := by omega
      have hEr := hex_r (k - (t + 1)) hr_lt
      have hdiff : z (k - t) - z (k - (t + 1)) =
          2 * rayMultiplicity q ((internalPrimitiveRays q D)[t]'(by omega)) := by
        have hd := hEr.2.1
        rw [show k - (t + 1) + 1 = k - t by omega, hh_eq _ (Finset.mem_range.mpr hr_lt),
          show W (k - (t + 1)) = (internalPrimitiveRays q D)[t]'(by omega) from by
            simpa [show k - 1 - t = k - (t + 1) by omega] using hW_eq_int ⟨t, by omega⟩] at hd
        exact hd
      have hcz_succ := cutZero_succ D (by omega : t < k)
      have hcz_le : cutZero q D (t + 1) ≤ N - R := by
        rw [← cutZero_length hq hD0 hD1]
        rcases eq_or_lt_of_le ht with hEq | hlt
        · rw [hEq]
        · exact (cutZero_strictMono D hlt le_rfl).le
      have hz_le := (hz_lt (k - (t + 1)) hr_lt).le
      rw [show k - (t + 1) + 1 = k - t by omega] at hz_le; omega
  intro i
  set r := k - 1 - i.1
  have hr_lt : r < m := by omega
  have hEr := hex_r r hr_lt
  have ha_eq : z r = N - cutZero q D (i.1 + 1) := by
    simpa [r, show k - 1 - i.1 = k - (i.1 + 1) by omega] using hzs_rev (i.1 + 1) (by omega)
  have hb_eq : z (r + 1) = N - cutZero q D i.1 := by
    simpa [r, show k - 1 - i.1 + 1 = k - i.1 by omega] using hzs_rev i.1 (by omega)
  have hWr : W r = (internalPrimitiveRays q D)[i] := hW_eq_int i
  have hhr : h r = rayMultiplicity q (internalPrimitiveRays q D)[i] := by
    rw [hh_eq r (Finset.mem_range.mpr hr_lt), hWr]
  have hhi_b : N - cutZero q D i.1 < q := by
    have := (hz_bound (r + 1) (by omega)).2; rw [hb_eq] at this; omega
  refine ⟨by rw [← ha_eq, ← hb_eq]; exact hz_lt r hr_lt, hhi_b,
    by rw [← ha_eq, ← hb_eq, ← hhr]; exact hEr.2.1,
    fun d hda hdb ↦ by
      have h1 := hEr.2.2.2.2.1 d (ha_eq ▸ hda) (hb_eq ▸ hdb); rwa [ha_eq, hb_eq] at h1,
    fun d hda hdb ↦ (hEr.2.2.2.2.2.1 d (ha_eq ▸ hda) (hb_eq ▸ hdb)).trans hWr,
    fun d hda hdb z0 hz0 ↦ by
      simpa [← hWr] using hEr.2.2.2.2.2.2 (hh_eq r (Finset.mem_range.mpr hr_lt)) d
        (ha_eq ▸ hda) (hb_eq ▸ hdb) z0 hz0⟩

private lemma excursion_classification {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    let N := q - 1
    let L := Nat.gcd q (D + 1).val - 1
    let R := Nat.gcd q D.val - 1
    let k := (internalPrimitiveRays q D).length
    (∀ d ≤ R, fixedInitProfile q D d = R - d) ∧
    (∀ d, N - L ≤ d → d ≤ N → fixedInitProfile q D d = d - (N - L)) ∧
    (∀ i : Fin k,
      let a := N - cutZero q D (i + 1)
      let b := N - cutZero q D i
      let U := (internalPrimitiveRays q D)[i]
      let H := rayMultiplicity q U
      a < b ∧ b < q ∧ b - a = 2 * H ∧
      (∀ d, a ≤ d → d ≤ b → fixedInitProfile q D d = min (d - a) (b - d)) ∧
      (∀ d, a < d → d < b → fixedInitClass q D d = U) ∧
      (∀ d, a < d → d < b → ∀ z : ZMod q, ¬ (fixedInitPerm q D d).SameCycle 0 z →
        ((Finset.univ : Finset (ZMod q)).filter
          fun u ↦ (fixedInitPerm q D d).SameCycle z u).card = (vecLen U).toNat)) := by
  classical
  intro N L R k
  have hqpos : 0 < q := by omega
  have hgcd_lt := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
  have hd0 : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
  have hd1 : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
  have hLR : L + R < N := by dsimp only [N, L, R]; omega
  have hleft_desc := fixedInitProfile_left_descent hq hD0 hD1
  have hright_asc_raw := fixedInitProfile_right_ascent hq hD0 hD1
  have hright_asc : ∀ d, N - L ≤ d → d ≤ N → fixedInitProfile q D d = d - (N - L) := by
    intro d hd1' hd2'
    have h := (hright_asc_raw (N - d) (by omega)).1
    rwa [show N - (N - d) = d by omega, show L - (N - d) = d - (N - L) by omega] at h
  refine ⟨fun d hd ↦ (hleft_desc d hd).1, hright_asc, ?_⟩
  let Z : Finset ℕ := (Finset.Icc R (N - L)).filter fun d ↦ fixedInitProfile q D d = 0
  let zs : List ℕ := Z.sort (· ≤ ·)
  have hZ_len : zs.length = Z.card := Z.length_sort (· ≤ ·)
  have hR_mem : R ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by
    have h0 := (hleft_desc R le_rfl).1
    rwa [show Nat.gcd q D.val - 1 - R = 0 by dsimp only [R]; omega] at h0⟩
  have hNL_mem : N - L ∈ Z := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using hright_asc (N - L) le_rfl (by omega)⟩
  have hZ_nonempty : Z.Nonempty := ⟨R, hR_mem⟩
  have hZ_card2 : 2 ≤ Z.card := by
    have : ({R, N - L} : Finset ℕ) ⊆ Z := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hR_mem
      · rw [Finset.mem_singleton.mp hx]; exact hNL_mem
    have h1 := Finset.card_le_card this
    rwa [Finset.card_pair (by omega : R ≠ N - L)] at h1
  have hzs0 : zs[0]'(by rw [hZ_len]; omega) = R := by
    rw [← Finset.min'_eq_sorted_zero (h := hZ_nonempty)]
    exact (Finset.min'_eq_iff Z hZ_nonempty R).mpr
      ⟨hR_mem, fun d hd ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1⟩
  have hzsm : zs[zs.length - 1]'(by omega) = N - L := by
    have hmax_eq : Z.max' hZ_nonempty = N - L :=
      (Finset.max'_eq_iff Z hZ_nonempty (N - L)).mpr
        ⟨hNL_mem, fun d hd ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2⟩
    have hlast := Finset.max'_eq_sorted_last (h := hZ_nonempty)
    rw [hmax_eq] at hlast
    change N - L = zs[zs.length - 1] at hlast
    exact hlast.symm
  have hzs_lt : ∀ r : Fin (zs.length - 1), zs[r.1]'(by omega) < zs[r.1 + 1]'(by omega) :=
    fun r ↦ Z.sortedLT_sort.getElem_lt_getElem_of_lt (Nat.lt_succ_self r.1)
  have hzs_zero : ∀ i (hi : i < zs.length), fixedInitProfile q D zs[i] = 0 := fun i hi ↦
    (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))).2
  have hsort_lt : ∀ {a b : ℕ} (ha : a < zs.length) (hb : b < zs.length),
      a < b → zs[a] < zs[b] := fun ha hb hab ↦ Z.sortedLT_sort.getElem_lt_getElem_of_lt hab
  have hno_zero : ∀ r : Fin (zs.length - 1), ∀ d,
      zs[r.1]'(by omega) < d → d < zs[r.1 + 1]'(by omega) → 0 < fixedInitProfile q D d := by
    intro r d hlo hhi
    by_contra! h0
    have hr_lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : r.1 < zs.length)))).1).1
    have hr_hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : r.1 + 1 < zs.length)))).1).2
    have hdZ : d ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hd_mem : d ∈ zs := (Finset.mem_sort (· ≤ ·)).mpr hdZ
    obtain ⟨t, ht, htd⟩ := List.mem_iff_getElem.mp hd_mem
    rcases lt_trichotomy t r.1 with hlt | rfl | hgt
    · have := hsort_lt ht (by omega) hlt; omega
    · omega
    · rcases eq_or_lt_of_le (show r.1 + 1 ≤ t by omega) with rfl | hgt2
      · omega
      · have := hsort_lt (by omega : r.1 + 1 < zs.length) ht hgt2; omega
  exact zero_excursion_rays hq hD0 hD1 zs (by omega) hzs0 hzsm hzs_lt hzs_zero hno_zero

/-- Proposition (`prop:profile`): full piecewise excursion profile of `cutProfile q D s` for
`3 ≤ q`, `D ≠ 0`, `D ≠ -1`, and `1 ≤ s ≤ q`. With `N = q - 1`, `x = s - 1`, `L = gcd q (D+1) - 1`,
`R = gcd q D - 1`, and `z_i = cutZero q D i`:
- if `x ≤ L`, `cutProfile q D s = L - x`;
- if `cutZero q D i ≤ x ≤ cutZero q D (i + 1)` (`i < k`),
  `cutProfile q D s = min (x - cutZero q D i) (cutZero q D (i + 1) - x)`;
- if `N - R ≤ x ≤ N`, `cutProfile q D s = x - (N - R)`. -/
theorem cutProfile_eq_profile {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    let N := q - 1
    let x := s - 1
    let L := Nat.gcd q (D + 1).val - 1
    let R := Nat.gcd q D.val - 1
    (x ≤ L → cutProfile q D s = L - x) ∧
    (∀ i : Fin (internalPrimitiveRays q D).length,
      cutZero q D i ≤ x → x ≤ cutZero q D (i + 1) →
      cutProfile q D s = min (x - cutZero q D i) (cutZero q D (i + 1) - x)) ∧
    (N - R ≤ x → x ≤ N → cutProfile q D s = x - (N - R)) := by
  intro N x L R
  have hcl := excursion_classification hq hD0 hD1
  have hgcd := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
  have hqpos : 0 < q := by omega
  have hd0 : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
  have hd1 : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
  have hbridge : cutProfile q D s = fixedInitProfile q D (N - x) := by
    rw [← fixedInitProfile_eq_cutProfile D hs1 hsq, show q - s = N - x by dsimp only [N, x]; omega]
  rw [hbridge]
  refine ⟨fun hxL ↦ ?_, fun i hlo hhi ↦ ?_, fun hxlo hxhi ↦ ?_⟩
  · have h := hcl.2.1 (N - x) (by dsimp only [N, L, x]; omega) (by dsimp only [N, x]; omega)
    rw [h]; dsimp only [N, L, x]; omega
  · have hE := hcl.2.2 i
    have hcz := cutZero_length hq hD0 hD1
    have hcz_hi : cutZero q D (i.1 + 1) ≤ N - R := by
      rw [← hcz]
      have hi_le : i.1 + 1 ≤ (internalPrimitiveRays q D).length := i.2
      rcases eq_or_lt_of_le hi_le with hEq | hlt
      · rw [hEq]
      · exact (cutZero_strictMono D hlt le_rfl).le
    have hN : cutZero q D (i.1 + 1) ≤ N := by omega
    have hmin := hE.2.2.2.1 (N - x) (by omega) (by omega)
    rw [hmin]
    have h1 : N - x - (N - cutZero q D (i.1 + 1)) = cutZero q D (i.1 + 1) - x := by omega
    have h2 : N - cutZero q D i.1 - (N - x) = x - cutZero q D i.1 := by omega
    rw [h1, h2, min_comm]
  · have h := hcl.1 (N - x) (by dsimp only [N, R, x]; omega)
    rw [h]; dsimp only [N, R, x]; omega

/-- The normalized cut spectrum `(cutSpectrum q D).image (· - 1)` coincides with
`{cutZero q D 0, ..., cutZero q D k}` for `3 ≤ q`, `D ≠ 0`, `D ≠ -1`. -/
theorem cutSpectrum_image_sub_one_eq {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    (cutSpectrum q D).image (· - 1) =
      (Finset.range ((internalPrimitiveRays q D).length + 1)).image (cutZero q D) := by
  have hcl := excursion_classification hq hD0 hD1
  have hcz_len := cutZero_length hq hD0 hD1
  have hgcd := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
  have hqpos : 0 < q := by omega
  have hd0 : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
  have hd1 : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
  set N := q - 1
  set L := Nat.gcd q (D + 1).val - 1
  set R := Nat.gcd q D.val - 1
  set k := (internalPrimitiveRays q D).length
  have hcutZero_le : ∀ i ≤ k, cutZero q D i ≤ N - R := fun i hi ↦ by
    rw [← hcz_len]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · exact (cutZero_strictMono D hlt le_rfl).le
  ext x
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs1, hsq, hprof0⟩ := mem_cutSpectrum_iff_cutProfile_eq_zero.mp hs
    have hprof := cutProfile_eq_profile hq hD0 hD1 hs1 hsq
    rcases le_or_gt (s - 1) L with hxL | hLx
    · exact ⟨0, Finset.mem_range.mpr (by omega), by
        have h0 := hprof.1 hxL; rw [hprof0] at h0; simp only [cutZero_zero]; omega⟩
    · rcases le_or_gt (N - R) (s - 1) with hxR | hxR
      · exact ⟨k, Finset.mem_range.mpr (by omega), by
          have hk := hprof.2.2 hxR (by omega); rw [hprof0] at hk; rw [hcz_len]; omega⟩
      · have hL0 : cutZero q D 0 < s - 1 := by simpa [cutZero_zero] using hLx
        have hRk : s - 1 < cutZero q D k := by simpa [hcz_len] using hxR
        have hex_gt : ∃ j, j ≤ k ∧ s - 1 ≤ cutZero q D j := ⟨k, le_rfl, hRk.le⟩
        set j := Nat.find hex_gt
        have hj_spec := Nat.find_spec hex_gt
        have hj_k : j ≤ k := hj_spec.1
        have hj_le : s - 1 ≤ cutZero q D j := hj_spec.2
        have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 ↦ by rw [hj0] at hj_le; omega
        have hj_m1 : cutZero q D (j - 1) < s - 1 := by
          by_contra! hle
          exact absurd (⟨by omega, hle⟩ : j - 1 ≤ k ∧ s - 1 ≤ cutZero q D (j - 1))
            (Nat.find_min hex_gt (by omega))
        have hm := hprof.2.1 ⟨j - 1, by omega⟩ hj_m1.le
          (by simpa [Nat.sub_add_cancel hj_pos] using hj_le)
        simp only at hm; rw [hprof0] at hm
        by_cases h0 : s - 1 - cutZero q D (j - 1) = 0
        · exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · have hm2 : cutZero q D (j - 1 + 1) - (s - 1) = 0 := by omega
          rw [Nat.sub_add_cancel hj_pos] at hm2
          exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    have hle : cutZero q D i ≤ N - R := hcutZero_le i (by omega)
    refine ⟨cutZero q D i + 1, mem_cutSpectrum_iff_cutProfile_eq_zero.mpr ⟨by omega, by omega, ?_⟩,
      by omega⟩
    have hprof := cutProfile_eq_profile hq hD0 hD1 (by omega : 1 ≤ cutZero q D i + 1)
      (by omega : cutZero q D i + 1 ≤ q)
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · simpa [cutZero_zero] using hprof.1 (by simp [cutZero_zero])
    · have hm := hprof.2.1 ⟨i - 1, by omega⟩ (by
        simp only [Nat.add_sub_cancel]; exact (cutZero_strictMono D (by omega) (by omega)).le)
        (by simp [Nat.sub_add_cancel hi_pos])
      rw [hm]; simp only [Nat.add_sub_cancel, Nat.sub_add_cancel hi_pos, Nat.sub_self, Nat.min_zero]

/-- For `3 ≤ q`, `D ≠ 0`, `D ≠ -1`, `cutSpectrum q D` has at least two elements. -/
theorem two_le_card_cutSpectrum_of_ne {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) : 2 ≤ (cutSpectrum q D).card := by
  have himg := cutSpectrum_image_sub_one_eq hq hD0 hD1
  have h1 : (Finset.range ((internalPrimitiveRays q D).length + 1)).image (cutZero q D) =
      (cutSpectrum q D).image (· - 1) := himg.symm
  have h0_mem : cutZero q D 0 ∈ (cutSpectrum q D).image (· - 1) := by
    rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have hk_mem :
      cutZero q D (internalPrimitiveRays q D).length ∈ (cutSpectrum q D).image (· - 1) := by
    rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have hne : cutZero q D 0 ≠ cutZero q D (internalPrimitiveRays q D).length := by
    have hgcd := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
    have hqpos : 0 < q := by omega
    have hd0 : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
    have hd1 : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
    rw [cutZero_zero, cutZero_length hq hD0 hD1]; omega
  have hcard2 : 2 ≤ ((cutSpectrum q D).image (· - 1)).card := by
    have hsub : ({cutZero q D 0, cutZero q D (internalPrimitiveRays q D).length} : Finset ℕ) ⊆
        (cutSpectrum q D).image (· - 1) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hx]; exact hk_mem
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hle
  exact hcard2.trans Finset.card_image_le

/-- Spectral distance formula (`eq:profile-zeros`): for all `1 ≤ s ≤ q`,
`cutProfile q D s = setDist (cutSpectrum q D) {s}`. -/
theorem cutProfile_eq_setDist {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    cutProfile q D s = setDist (cutSpectrum q D) {s} := by
  by_cases hD0 : D = 0
  · subst hD0; rw [cutSpectrum_zero, setDist_singleton_singleton,
      natDist_of_le hs1, cutProfile_zero_eq hs1 hsq]
  · by_cases hD1 : D = -1
    · subst hD1; rw [cutSpectrum_neg_one, setDist_singleton_singleton, natDist_of_ge hsq]
      have hsub := cutProfile_neg_sub_one (0 : ZMod q) (s := q + 1 - s) (by omega) (by omega)
      rw [show (-0 - 1 : ZMod q) = -1 by ring, show q + 1 - (q + 1 - s) = s by omega,
        cutProfile_zero_eq (by omega) (by omega)] at hsub
      rw [hsub]; omega
    · have hq3 : 3 ≤ q := by
        by_contra! hlt
        rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) with h1 | h2
        · have : q = 1 := h1.symm; subst this; exact hD0 (Subsingleton.elim D 0)
        · have : q = 2 := by omega
          subst this; fin_cases D <;> [exact hD0 rfl; exact hD1 rfl]
      have hprof := cutProfile_eq_profile hq3 hD0 hD1 hs1 hsq
      have himg := cutSpectrum_image_sub_one_eq hq3 hD0 hD1
      have hcz_len := cutZero_length hq3 hD0 hD1
      have hgcd := (gcd_add_gcd_lt_of_ne hq3 hD0 hD1).2
      have hqpos : 0 < q := by omega
      have hd0 : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
      have hd1 : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
      set N := q - 1; set L := Nat.gcd q (D + 1).val - 1; set R := Nat.gcd q D.val - 1
      set k := (internalPrimitiveRays q D).length
      have hne_s : ({s} : Finset ℕ).Nonempty := Finset.singleton_nonempty s
      have hspec_ne : (cutSpectrum q D).Nonempty := nonempty_cutSpectrum q D
      have hmem_of_cz : ∀ i ≤ k, cutZero q D i + 1 ∈ cutSpectrum q D := fun i hi ↦ by
        have hm : cutZero q D i ∈ (cutSpectrum q D).image (· - 1) := by
          rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
        obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hm
        have ht1 := (mem_cutSpectrum_iff.mp ht).1
        rwa [show cutZero q D i + 1 = t by omega]
      symm
      rcases le_or_gt (s - 1) L with hxL | hLx
      · rw [hprof.1 hxL]
        refine (setDist_eq_iff hspec_ne hne_s).mpr ⟨fun t ht _ hs' ↦ ?_,
          ⟨L + 1, by simpa [cutZero_zero, L] using hmem_of_cz 0 (Nat.zero_le k), s,
            Finset.mem_singleton_self s, by rw [natDist_of_ge (by omega)]; omega⟩⟩
        rw [Finset.mem_singleton.mp hs']
        have hmin := Finset.min'_le (cutSpectrum q D) t ht; rw [min_cutSpectrum] at hmin
        rw [natDist_of_ge (by omega)]; omega
      · rcases le_or_gt (N - R) (s - 1) with hxR | hxR
        · rw [hprof.2.2 hxR (by omega)]
          refine (setDist_eq_iff hspec_ne hne_s).mpr ⟨fun t ht _ hs' ↦ ?_,
            ⟨N - R + 1, by simpa [hcz_len, N, R] using hmem_of_cz k le_rfl, s,
              Finset.mem_singleton_self s, by rw [natDist_of_le (by omega)]; omega⟩⟩
          rw [Finset.mem_singleton.mp hs']
          have hmax := Finset.le_max' (cutSpectrum q D) t ht; rw [max_cutSpectrum] at hmax
          rw [natDist_of_le (by omega)]; omega
        · have hL0 : cutZero q D 0 < s - 1 := by simpa [cutZero_zero] using hLx
          have hRk : s - 1 < cutZero q D k := by simpa [hcz_len] using hxR
          have hex_gt : ∃ j, j ≤ k ∧ s - 1 ≤ cutZero q D j := ⟨k, le_rfl, hRk.le⟩
          set j := Nat.find hex_gt; have hj_spec := Nat.find_spec hex_gt
          have hj_k : j ≤ k := hj_spec.1; have hj_le : s - 1 ≤ cutZero q D j := hj_spec.2
          have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 ↦ by rw [hj0] at hj_le; omega
          have hj_m1 : cutZero q D (j - 1) < s - 1 := by
            by_contra! hle
            exact absurd (⟨by omega, hle⟩ : j - 1 ≤ k ∧ s - 1 ≤ cutZero q D (j - 1))
              (Nat.find_min hex_gt (by omega))
          let i : Fin k := ⟨j - 1, by omega⟩
          have hi_lo : cutZero q D i.1 ≤ s - 1 := hj_m1.le
          have hi_hi : s - 1 ≤ cutZero q D (i.1 + 1) := by
            simpa [i, Nat.sub_add_cancel hj_pos] using hj_le
          rw [hprof.2.1 i hi_lo hi_hi]
          refine (setDist_eq_iff hspec_ne hne_s).mpr ⟨fun t ht _ hs' ↦ ?_, ?_⟩
          · rw [Finset.mem_singleton.mp hs']
            have htm : t - 1 ∈ (cutSpectrum q D).image (· - 1) := Finset.mem_image_of_mem _ ht
            rw [himg, Finset.mem_image] at htm; rcases htm with ⟨r, hr, hrt⟩
            rw [Finset.mem_range] at hr; have ht1 := (mem_cutSpectrum_iff.mp ht).1
            rcases le_or_gt r i.1 with hle | hgt
            · have hcz_le : cutZero q D r ≤ cutZero q D i.1 := by
                rcases eq_or_lt_of_le hle with rfl | hlt
                · rfl
                · exact (cutZero_strictMono D hlt (by omega)).le
              rw [natDist_of_le (by omega)]; exact (min_le_left _ _).trans (by omega)
            · have hcz_le : cutZero q D (i.1 + 1) ≤ cutZero q D r := by
                rcases eq_or_lt_of_le (by omega : i.1 + 1 ≤ r) with hEq | hlt
                · rw [hEq]
                · exact (cutZero_strictMono D hlt (by omega)).le
              rw [natDist_of_ge (by omega)]; exact (min_le_right _ _).trans (by omega)
          · rcases le_total (s - 1 - cutZero q D i.1) (cutZero q D (i.1 + 1) - (s - 1)) with h | h
            · exact ⟨cutZero q D i.1 + 1, hmem_of_cz i.1 i.2.le, s, Finset.mem_singleton_self s,
                by rw [min_eq_left h, natDist_of_le (by omega)]; omega⟩
            · exact ⟨cutZero q D (i.1 + 1) + 1, hmem_of_cz (i.1 + 1) i.2, s,
                Finset.mem_singleton_self s,
                by rw [min_eq_right h, natDist_of_ge (by omega)]; omega⟩

private lemma internal_excursion_bounds_and_conj {q : ℕ} [NeZero q] {D : ZMod q}
    (hq : 3 ≤ q) (hD0 : D ≠ 0) (hD1 : D ≠ -1)
    (i : Fin (internalPrimitiveRays q D).length) {s : ℕ}
    (hlo : cutZero q D i < s - 1) (hhi : s - 1 < cutZero q D (i + 1)) :
    let d := q - s
    let g : Equiv.Perm (ZMod q) := transPerm q ((d : ZMod q) - D)
    1 ≤ s ∧ s ≤ q ∧ d < q ∧
    (q - 1) - cutZero q D (i.1 + 1) < d ∧ d < (q - 1) - cutZero q D i.1 ∧
    (∀ x y : ZMod q,
      (cutClosure q D s).SameCycle x y ↔ (fixedInitPerm q D d).SameCycle (g x) (g y)) ∧
    (∀ w : ZMod q,
      (cutClosure q D s).SameCycle 0 w ↔ (fixedInitPerm q D d).SameCycle 0 (g w)) := by
  intro d g
  have hcz_len := cutZero_length hq hD0 hD1
  have hgcd := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
  have hqpos : 0 < q := by omega
  have hd0 : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
  have hd1 : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
  have hcz_hi : cutZero q D (i.1 + 1) ≤ (q - 1) - (Nat.gcd q D.val - 1) := by
    rw [← hcz_len]
    have hi_le : i.1 + 1 ≤ (internalPrimitiveRays q D).length := i.2
    rcases eq_or_lt_of_le hi_le with hEq | hlt
    · rw [hEq]
    · exact (cutZero_strictMono D hlt le_rfl).le
  have hs1 : 1 ≤ s := by omega
  have hsq : s ≤ q := by omega
  have hd_lt : d < q := by omega
  have hda : (q - 1) - cutZero q D (i.1 + 1) < d := by omega
  have hdb : d < (q - 1) - cutZero q D i.1 := by omega
  have hconj : g * cutClosure q D s * g⁻¹ = fixedInitPerm q D d :=
    transPerm_mul_cutClosure_mul_inv D hs1 hsq
  have hconj_zpow : ∀ k : ℤ, (g * cutClosure q D s * g⁻¹) ^ k = g * (cutClosure q D s) ^ k * g⁻¹ :=
    fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih => rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, ih]; group
      | pred m ih => rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, ih]; group
  have hsame_iff : ∀ x y : ZMod q,
      (cutClosure q D s).SameCycle x y ↔ (fixedInitPerm q D d).SameCycle (g x) (g y) := by
    intro x y; rw [← hconj]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, hconj_zpow]; simp⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, g.injective (by rw [hconj_zpow] at hk; simpa using hk)⟩⟩
  have hg_zero : g (cutClosure q D s 0) = 0 := by
    rw [cutClosure_zero D hs1 hsq]
    change (D + (s : ZMod q)) + ((d : ZMod q) - D) = 0
    have hds : ((d + s : ℕ) : ZMod q) = 0 := by rw [show d + s = q by omega, ZMod.natCast_self]
    push_cast at hds
    calc (D + (s : ZMod q)) + ((d : ZMod q) - D) = (d : ZMod q) + s := by ring
      _ = 0 := hds
  have hsame0_iff : ∀ w : ZMod q,
      (cutClosure q D s).SameCycle 0 w ↔ (fixedInitPerm q D d).SameCycle 0 (g w) := by
    intro w; have h0step : (cutClosure q D s).SameCycle 0 (cutClosure q D s 0) := ⟨1, by simp⟩
    have h1 := hsame_iff (cutClosure q D s 0) w; rw [hg_zero] at h1; rw [← h1]
    exact ⟨fun h ↦ h0step.symm.trans h, fun h ↦ h0step.trans h⟩
  exact ⟨hs1, hsq, hd_lt, hda, hdb, hsame_iff, hsame0_iff⟩

/-- Closed-component and distinguished-cycle lengths in an internal excursion: for `3 ≤ q`,
`D ≠ 0, -1`, and `cutZero q D i < s - 1 < cutZero q D (i + 1)`, every closed component of
`cutClosure q D s` has length `(vecLen (internalPrimitiveRays q D)[i]).toNat`, and the
distinguished cycle containing `0` has length
`q - cutProfile q D s * (vecLen (internalPrimitiveRays q D)[i]).toNat`. -/
theorem card_sameCycle_cutClosure_of_internal {q : ℕ} [NeZero q] {D : ZMod q}
    (hq : 3 ≤ q) (hD0 : D ≠ 0) (hD1 : D ≠ -1)
    (i : Fin (internalPrimitiveRays q D).length) {s : ℕ}
    (hlo : cutZero q D i < s - 1) (hhi : s - 1 < cutZero q D (i + 1)) :
    let U := (internalPrimitiveRays q D)[i]
    (∀ z : ZMod q, ¬ (cutClosure q D s).SameCycle 0 z →
      ((Finset.univ : Finset (ZMod q)).filter
        fun u ↦ (cutClosure q D s).SameCycle z u).card = (vecLen U).toNat) ∧
    ((Finset.univ : Finset (ZMod q)).filter
        fun u ↦ (cutClosure q D s).SameCycle 0 u).card =
      q - cutProfile q D s * (vecLen U).toNat := by
  classical
  intro U
  have hE := (excursion_classification hq hD0 hD1).2.2 i
  set d := q - s
  let g : Equiv.Perm (ZMod q) := transPerm q ((d : ZMod q) - D)
  obtain ⟨_, _, _, hda, hdb, hsame_iff, hsame0_iff⟩ :=
    internal_excursion_bounds_and_conj hq hD0 hD1 i hlo hhi
  have hclosed : ∀ z : ZMod q, ¬ (cutClosure q D s).SameCycle 0 z →
      ((Finset.univ : Finset (ZMod q)).filter
        fun u ↦ (cutClosure q D s).SameCycle z u).card = (vecLen U).toNat := by
    intro z hz
    have hcard_bij : ((Finset.univ : Finset (ZMod q)).filter
        fun u ↦ (cutClosure q D s).SameCycle z u).card =
        ((Finset.univ : Finset (ZMod q)).filter
          fun u' ↦ (fixedInitPerm q D d).SameCycle (g z) u').card :=
      Finset.card_bij (fun u _ ↦ g u)
        (fun u hu ↦ by
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, (hsame_iff z u).mp hu.2⟩)
        (fun _ _ _ _ h ↦ g.injective h)
        (fun u' hu' ↦ ⟨g⁻¹ u', by
          rw [Finset.mem_filter] at hu' ⊢
          exact ⟨Finset.mem_univ _,
            (hsame_iff z (g⁻¹ u')).mpr (by simpa [g, d] using hu'.2)⟩, by simp⟩)
    rw [hcard_bij]; exact hE.2.2.2.2.2 d hda hdb (g z) (fun h ↦ hz ((hsame0_iff z).mpr h))
  refine ⟨hclosed, ?_⟩
  let cs := Equiv.Perm.SameCycle.setoid (cutClosure q D s)
  let fiber : Quotient cs → Finset (ZMod q) :=
    fun c ↦ Finset.univ.filter fun u ↦ Quotient.mk cs u = c
  have hfiber_z : ∀ z : ZMod q, fiber (Quotient.mk cs z) =
      Finset.univ.filter fun u ↦ (cutClosure q D s).SameCycle z u := fun z ↦ by
    ext u; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ (Quotient.eq.mp h).symm, fun h ↦ Quotient.sound h.symm⟩
  have hpart : (Finset.univ : Finset (ZMod q)).card = ∑ c : Quotient cs, (fiber c).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, ZMod.card] at hpart
  let c₀ : Quotient cs := Quotient.mk cs 0
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Quotient cs)) (fun c ↦ (fiber c).card)
    (Finset.mem_univ c₀)
  have hcard_erase : (Finset.univ.erase c₀).card = cutProfile q D s := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, cutProfile_def,
      TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  have hsum_closed : ∑ c ∈ Finset.univ.erase c₀, (fiber c).card =
      cutProfile q D s * (vecLen U).toNat := by
    have hconst : ∀ c ∈ Finset.univ.erase c₀, (fiber c).card = (vecLen U).toNat := fun c hc ↦ by
      rcases Quotient.exists_rep c with ⟨z, rfl⟩
      rw [hfiber_z z]
      exact hclosed z (fun h ↦ (Finset.mem_erase.mp hc).1 (Quotient.sound h.symm))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcard_erase]
  rw [← hfiber_z 0]
  have h_add : (fiber c₀).card + cutProfile q D s * (vecLen U).toNat = q := by
    change (fiber (Quotient.mk cs 0)).card + cutProfile q D s * (vecLen U).toNat = q
    linarith [hpart, hsplit, hsum_closed]
  exact Nat.eq_sub_of_add_eq h_add

/-- Primitive displacement of closed components in an internal excursion: for `3 ≤ q`, `D ≠ 0, -1`,
and `cutZero q D i < s - 1 < cutZero q D (i + 1)`, the common primitive cycle class
`fixedInitClass q D (q - s)` equals `U := (internalPrimitiveRays q D)[i]`, and for every closed
component (`z : ZMod q` with `¬ (cutClosure q D s).SameCycle 0 z`), its `(+D, +(D + 1))`
step-displacement vector equals `U`. -/
theorem displacement_sameCycle_cutClosure_of_internal {q : ℕ} [NeZero q] {D : ZMod q}
    (hq : 3 ≤ q) (hD0 : D ≠ 0) (hD1 : D ≠ -1)
    (i : Fin (internalPrimitiveRays q D).length) {s : ℕ}
    (hlo : cutZero q D i < s - 1) (hhi : s - 1 < cutZero q D (i + 1)) :
    let U := (internalPrimitiveRays q D)[i]
    fixedInitClass q D (q - s) = U ∧
    ∀ z : ZMod q, ¬ (cutClosure q D s).SameCycle 0 z →
      ((((Finset.univ : Finset (ZMod q)).filter
          fun u ↦ (cutClosure q D s).SameCycle z u ∧ u.val < s).card : ℤ),
        (((Finset.univ : Finset (ZMod q)).filter
          fun u ↦ (cutClosure q D s).SameCycle z u ∧ s ≤ u.val).card : ℤ)) = U := by
  classical
  intro U
  have hE := (excursion_classification hq hD0 hD1).2.2 i
  set d := q - s
  let g : Equiv.Perm (ZMod q) := transPerm q ((d : ZMod q) - D)
  obtain ⟨hs1, hsq, hd_lt, hda, hdb, hsame_iff, hsame0_iff⟩ :=
    internal_excursion_bounds_and_conj hq hD0 hD1 i hlo hhi
  have hclass : fixedInitClass q D d = U := hE.2.2.2.2.1 d hda hdb
  have hj_pos : 0 < fixedInitProfile q D d := by
    rw [hE.2.2.2.1 d hda.le hdb.le]
    omega
  refine ⟨hclass, fun z hz ↦ ?_⟩
  have hz_g : ¬ (fixedInitPerm q D d).SameCycle 0 (g z) := fun h ↦ hz ((hsame0_iff z).mpr h)
  obtain ⟨m, W, hm1, hW_mem, hdisp_eq⟩ := exists_primitive_smul_orbitChain hd_lt hz_g
  have hWU : W = U := ((fixedInitClass_spec hd_lt hj_pos).2 hz_g hm1 hW_mem hdisp_eq).trans hclass
  have hU_mem : U ∈ internalPrimitiveRays q D := List.getElem_mem i.2
  obtain ⟨hUx, hUy, _, _⟩ := mem_internalPrimitiveRays_iff.mp hU_mem
  have hlen_pos : 0 < vecLen U := by rw [vecLen_def]; omega
  have hv1 : vecLen (chainDisp q (orbitChain q D d (g z)).1 (orbitChain q D d (g z)).2) =
      (m : ℤ) * vecLen U := by
    rw [hdisp_eq, hWU, vecLen_nsmul]
  have hv2 : vecLen (chainDisp q (orbitChain q D d (g z)).1 (orbitChain q D d (g z)).2) =
      vecLen U := by
    rw [vecLen_chainDisp_orbitChain hd_lt hz_g, hE.2.2.2.2.2 d hda hdb (g z) hz_g,
      Int.toNat_of_nonneg hlen_pos.le]
  have hm_eq : m = 1 := by nlinarith
  have horb_eq : chainDisp q (orbitChain q D d (g z)).1 (orbitChain q D d (g z)).2 = U := by
    rw [hdisp_eq, hWU, hm_eq, one_nsmul]
  have hg_val : ∀ u : ZMod q, (cutClosure q D s).SameCycle z u →
      (u.val < s → (g u + D).val = u.val + d ∧ d < (g u + D).val) ∧
      (s ≤ u.val → (g u + D).val = u.val - s ∧ (g u + D).val < d) := by
    intro u hzu
    have hu0 : u ≠ 0 := fun h0 ↦ hz (h0 ▸ hzu.symm)
    have hu_pos : 1 ≤ u.val := Nat.pos_of_ne_zero fun h ↦ hu0 ((ZMod.val_eq_zero u).mp h)
    have hu_lt : u.val < q := ZMod.val_lt u
    have hgu : g u + D = u + (d : ZMod q) := by
      change (u + ((d : ZMod q) - D)) + D = u + (d : ZMod q); ring
    refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · have hcast : ((u.val + d : ℕ) : ZMod q) = g u + D := by
        rw [hgu, Nat.cast_add, ZMod.natCast_zmod_val]
      have hval : (g u + D).val = u.val + d := by
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      exact ⟨hval, by omega⟩
    · have hcast : ((u.val - s : ℕ) : ZMod q) = g u + D := by
        have hq0 : ((q + (u.val - s) : ℕ) : ZMod q) = ((u.val - s : ℕ) : ZMod q) := by
          rw [Nat.cast_add, ZMod.natCast_self, zero_add]
        have hsum_eq : q + (u.val - s) = u.val + d := by omega
        rw [← hq0, hsum_eq, hgu, Nat.cast_add, ZMod.natCast_zmod_val]
      have hval : (g u + D).val = u.val - s := by
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      exact ⟨hval, by omega⟩
  have hcard1 : ((Finset.univ : Finset (ZMod q)).filter
      fun u ↦ (cutClosure q D s).SameCycle z u ∧ u.val < s).card =
      ((Finset.univ : Finset (ZMod q)).filter
        fun u' ↦ (fixedInitPerm q D d).SameCycle (g z) u' ∧ d < (u' + D).val).card :=
    Finset.card_bij (fun u _ ↦ g u)
      (fun u hu ↦ by
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_univ _, (hsame_iff z u).mp hu.2.1, (hg_val u hu.2.1).1 hu.2.2 |>.2⟩)
      (fun _ _ _ _ h ↦ g.injective h)
      (fun u' hu' ↦ by
        rw [Finset.mem_filter] at hu'
        have hzu : (cutClosure q D s).SameCycle z (g⁻¹ u') :=
          (hsame_iff z (g⁻¹ u')).mpr (by simpa [g, d] using hu'.2.1)
        have hlt : (g⁻¹ u').val < s := by
          by_contra hge
          have hlt_d := ((hg_val (g⁻¹ u') hzu).2 (Nat.not_lt.mp hge)).2
          rw [show g (g⁻¹ u') = u' by simp] at hlt_d
          omega
        exact ⟨g⁻¹ u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hlt⟩, by simp⟩)
  have hcard2 : ((Finset.univ : Finset (ZMod q)).filter
      fun u ↦ (cutClosure q D s).SameCycle z u ∧ s ≤ u.val).card =
      ((Finset.univ : Finset (ZMod q)).filter
        fun u' ↦ (fixedInitPerm q D d).SameCycle (g z) u' ∧ (u' + D).val < d).card :=
    Finset.card_bij (fun u _ ↦ g u)
      (fun u hu ↦ by
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_univ _, (hsame_iff z u).mp hu.2.1, (hg_val u hu.2.1).2 hu.2.2 |>.2⟩)
      (fun _ _ _ _ h ↦ g.injective h)
      (fun u' hu' ↦ by
        rw [Finset.mem_filter] at hu'
        have hzu : (cutClosure q D s).SameCycle z (g⁻¹ u') :=
          (hsame_iff z (g⁻¹ u')).mpr (by simpa [g, d] using hu'.2.1)
        have hle : s ≤ (g⁻¹ u').val := by
          by_contra hlt
          have hgt_d := ((hg_val (g⁻¹ u') hzu).1 (Nat.not_le.mp hlt)).2
          rw [show g (g⁻¹ u') = u' by simp] at hgt_d
          omega
        exact ⟨g⁻¹ u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hle⟩, by simp⟩)
  rw [← horb_eq, chainDisp_def]
  ext
  · dsimp only
    simp_rw [orbitChain_fst_apply, Finset.sum_boole]
    exact_mod_cast hcard1
  · dsimp only
    simp_rw [orbitChain_snd_apply, Finset.sum_boole]
    exact_mod_cast hcard2

/-- Paper benchmark example (`q = 9`, `D = 2`, `s = 7`): `cutProfile 9 2 7 = 2`, `0` is a fixed
point of `cutClosure 9 2 7`, and the remaining two closed components have cardinality `4`
(`Q_{2,7} = (0)(1 3 5 7)(2 4 6 8)`). -/
theorem cutClosure_9_2_7_example :
    let Q := cutClosure 9 (2 : ZMod 9) 7
    cutProfile 9 (2 : ZMod 9) 7 = 2 ∧ Q 0 = 0 ∧
      ¬ Q.SameCycle 0 1 ∧ ¬ Q.SameCycle 0 2 ∧
      ((Finset.univ : Finset (ZMod 9)).filter fun u ↦ Q.SameCycle 0 u).card = 1 ∧
      ((Finset.univ : Finset (ZMod 9)).filter fun u ↦ Q.SameCycle 1 u).card = 4 ∧
      ((Finset.univ : Finset (ZMod 9)).filter fun u ↦ Q.SameCycle 2 u).card = 4 := by
  intro Q
  have hQ0 : Q 0 = 0 := by
    dsimp only [Q]; rw [cutClosure_zero (2 : ZMod 9) (by omega) (by omega)]; decide
  have hQ_step : ∀ u : ZMod 9, u ≠ 0 → (u.val < 7 → Q u = u + 2) ∧ (7 ≤ u.val → Q u = u + 3) :=
    fun u hu ↦ ⟨fun hlt ↦ Option.some.inj ((cutMap_of_ne_zero_of_val_lt hu hlt).symm.trans
      (cutMap_eq_some_cutClosure (2 : ZMod 9) (by omega) (by omega) hu)).symm, fun hle ↦ by
      have h := cutMap_eq_some_cutClosure (2 : ZMod 9) (by omega : 1 ≤ 7) (by omega : 7 ≤ 9) hu
      rw [cutMap_of_ne_zero_of_le_val hu hle] at h; rw [Option.some.inj h.symm]; ring⟩
  have hQv : Q 1 = 3 ∧ Q 3 = 5 ∧ Q 5 = 7 ∧ Q 7 = 1 ∧ Q 2 = 4 ∧ Q 4 = 6 ∧ Q 6 = 8 ∧ Q 8 = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hQ_step 1 (by decide)).1 (by decide)]; decide
    · rw [(hQ_step 3 (by decide)).1 (by decide)]; decide
    · rw [(hQ_step 5 (by decide)).1 (by decide)]; decide
    · rw [(hQ_step 7 (by decide)).2 (by decide)]; decide
    · rw [(hQ_step 2 (by decide)).1 (by decide)]; decide
    · rw [(hQ_step 4 (by decide)).1 (by decide)]; decide
    · rw [(hQ_step 6 (by decide)).1 (by decide)]; decide
    · rw [(hQ_step 8 (by decide)).2 (by decide)]; decide
  have hfix0 : ∀ k : ℤ, (Q ^ k) 0 = 0 := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih => rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hQ0]
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
      exact Q.symm_apply_eq.mpr hQ0.symm
  have h0_eq : ∀ y : ZMod 9, Q.SameCycle 0 y ↔ y = 0 :=
    fun y ↦ ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, hfix0 k], fun h ↦ h ▸ .refl Q 0⟩
  let c : ZMod 9 → Fin 3 := fun u ↦ ![0, 1, 2, 1, 2, 1, 2, 1, 2] ⟨u.val, ZMod.val_lt u⟩
  have hz9 : ∀ u : ZMod 9,
      u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 := fun u ↦ by
    obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n < 9 ∧ (n : ZMod 9) = u :=
      ⟨u.val, ZMod.val_lt u, ZMod.natCast_zmod_val u⟩
    interval_cases n <;> simp
  have hc_step : ∀ u : ZMod 9, c (Q u) = c u := fun u ↦ by
    rcases hz9 u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rw [hQ0] | (rw [hQv.1]; rfl) | (rw [hQv.2.2.2.2.1]; rfl) | (rw [hQv.2.1]; rfl) |
        (rw [hQv.2.2.2.2.2.1]; rfl) | (rw [hQv.2.2.1]; rfl) | (rw [hQv.2.2.2.2.2.2.1]; rfl) |
        (rw [hQv.2.2.2.1]; rfl) | (rw [hQv.2.2.2.2.2.2.2]; rfl)
  have hc_same : ∀ {u v : ZMod 9}, Q.SameCycle u v → c u = c v := by
    rintro u v ⟨k, rfl⟩; induction k using Int.induction_on with
    | zero => simp
    | succ m ih => rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hc_step, ih]
    | pred m ih =>
      have hinv : ∀ x, c (Q⁻¹ x) = c x := fun x ↦ by simpa using (hc_step (Q⁻¹ x)).symm
      rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        hinv, ih]
  have hsame_iff : ∀ u v : ZMod 9, Q.SameCycle u v ↔ c u = c v := by
    have h13 : Q.SameCycle 1 3 := ⟨1, by simpa using hQv.1⟩
    have h15 : Q.SameCycle 1 5 := ⟨2, by simp [pow_two, hQv.1, hQv.2.1]⟩
    have h17 : Q.SameCycle 1 7 := ⟨3, by simp [pow_succ, hQv.1, hQv.2.1, hQv.2.2.1]⟩
    have h24 : Q.SameCycle 2 4 := ⟨1, by simpa using hQv.2.2.2.2.1⟩
    have h26 : Q.SameCycle 2 6 := ⟨2, by simp [pow_two, hQv.2.2.2.2.1, hQv.2.2.2.2.2.1]⟩
    have h28 : Q.SameCycle 2 8 := ⟨3, by simp [pow_succ, hQv.2.2.2.2.1, hQv.2.2.2.2.2.1,
      hQv.2.2.2.2.2.2.1]⟩
    have hc_imp : ∀ x : ZMod 9, (c x = 0 → Q.SameCycle 0 x) ∧ (c x = 1 → Q.SameCycle 1 x) ∧
        (c x = 2 → Q.SameCycle 2 x) := fun x ↦ by
      rcases hz9 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        first | exact .refl Q _ | exact h13 | exact h15 | exact h17 | exact h24 | exact h26 |
          exact h28 | (exfalso; dsimp [c] at h; revert h; decide)
    intro u v; refine ⟨hc_same, fun h ↦ ?_⟩
    match hc : c u with
    | ⟨0, _⟩ => exact ((hc_imp u).1 hc).symm.trans ((hc_imp v).1 (h ▸ hc))
    | ⟨1, _⟩ => exact ((hc_imp u).2.1 hc).symm.trans ((hc_imp v).2.1 (h ▸ hc))
    | ⟨2, _⟩ => exact ((hc_imp u).2.2 hc).symm.trans ((hc_imp v).2.2 (h ▸ hc))
  let φ : Quotient (Equiv.Perm.SameCycle.setoid Q) → Fin 3 := Quotient.lift c (fun _ _ ↦ hc_same)
  have hbij : Function.Bijective φ :=
    ⟨Quotient.ind fun u ↦ Quotient.ind fun v hxy ↦ Quotient.sound ((hsame_iff u v).mpr hxy),
     fun k ↦ by fin_cases k <;> [exact ⟨Quotient.mk _ 0, rfl⟩; exact ⟨Quotient.mk _ 1, rfl⟩;
       exact ⟨Quotient.mk _ 2, rfl⟩]⟩
  have hprof : cutProfile 9 (2 : ZMod 9) 7 = 2 := by
    rw [cutProfile_def, TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ hbij),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsame1 : ∀ u : ZMod 9, Q.SameCycle 1 u ↔ u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 := fun u ↦ by
    rw [hsame_iff 1 u]
    rcases hz9 u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [c] <;> decide
  have hsame2 : ∀ u : ZMod 9, Q.SameCycle 2 u ↔ u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8 := fun u ↦ by
    rw [hsame_iff 2 u]
    rcases hz9 u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [c] <;> decide
  refine ⟨hprof, hQ0, fun h ↦ absurd ((h0_eq 1).mp h) (by decide),
    fun h ↦ absurd ((h0_eq 2).mp h) (by decide), ?_, ?_, ?_⟩
  · rw [show ((Finset.univ : Finset (ZMod 9)).filter fun u ↦ Q.SameCycle 0 u) = {0} from by
      ext u; simp [h0_eq u]]; simp
  · rw [show ((Finset.univ : Finset (ZMod 9)).filter fun u ↦ Q.SameCycle 1 u) =
      {1, 3, 5, 7} from by ext u; simp [hsame1 u]]; decide
  · rw [show ((Finset.univ : Finset (ZMod 9)).filter fun u ↦ Q.SameCycle 2 u) =
      {2, 4, 6, 8} from by ext u; simp [hsame2 u]]; decide

end CutProfileAndExcursions

end Papers.arxiv_2610_03763
