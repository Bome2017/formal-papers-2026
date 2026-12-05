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

public import Papers.arxiv_2610_03763.CycleProfileBridge
public import Papers.arxiv_2610_03763.ConfinementSeq

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sector Filling and the Length Inequality for Cut Spectra

This module connects the primitive-ray cycle profile of `CycleProfileBridge` to the abstract
even-gap sequence predicates in `ConfinementSeq`, proving the exact sector-filling pairing
(`exact_sector_pairing`, `isExactSectorFilled_cutSpectrum`, `isSectorFilled_cutSpectrum`) and the
length inequality (`mul_rayMultiplicity_le_pred`, `hasLengthBound_cutSpectrum`) for normalized
Hamiltonian cut spectra `(cutSpectrum q D).image (· - 1)`.

## Main declarations

* `Papers.arxiv_2610_03763.exact_sector_pairing`,
  `Papers.arxiv_2610_03763.rayWeights_cutSpectrum_eq`,
  `Papers.arxiv_2610_03763.isExactSectorFilled_cutSpectrum`,
  `Papers.arxiv_2610_03763.isSectorFilled_cutSpectrum`:
  exact lattice-triangle pairing and sector filling of normalized cut spectra.
* `Papers.arxiv_2610_03763.mul_rayMultiplicity_le_pred`,
  `Papers.arxiv_2610_03763.hasLengthBound_cutSpectrum`:
  primitive ray length bound `(L + R + 2) * H(U) ≤ q - 1` and `HasLengthBound` for normalized cut
  spectra.

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{lem:sector}`, `\label{eq:sector-exact}`: `exact_sector_pairing`,
  `rayWeights_cutSpectrum_eq`, `isExactSectorFilled_cutSpectrum`, `isSectorFilled_cutSpectrum`.
* `\label{lem:length}`, `\label{eq:length}`: `mul_rayMultiplicity_le_pred`,
  `hasLengthBound_cutSpectrum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_03763

section SectorAndLength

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

private lemma getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(hl ▸ hi) := by
  subst hl; rfl

private lemma card_diag_eq {p t g p' t' : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t) (hg : 0 < g)
    (hp_eq : g * p' = p) (ht_eq : g * t' = t) (hcop : Nat.Coprime p' t') :
    ((Finset.Ico 1 p ×ˢ Finset.Ico 1 t).filter
      fun x : ℕ × ℕ ↦ x.1 * t + x.2 * p = p * t).card = g - 1 := by
  have hp'_pos : 0 < p' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hp_eq; omega
  have ht'_pos : 0 < t' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht_eq; omega
  rw [← Nat.card_Ico 1 g]; symm
  refine Finset.card_bij (fun k _ ↦ (k * p', (g - k) * t')) (fun k hk ↦ ?_)
    (fun _ _ _ _ hEq ↦ Nat.eq_of_mul_eq_mul_right hp'_pos (congrArg Prod.fst hEq)) (fun x hx ↦ ?_)
  · rw [mem_Ico] at hk; simp only [mem_filter, mem_product, mem_Ico]
    refine ⟨⟨⟨Nat.mul_pos hk.1 hp'_pos, by
        rw [← hp_eq]; exact Nat.mul_lt_mul_of_pos_right hk.2 hp'_pos⟩,
      ⟨Nat.mul_pos (by omega) ht'_pos, by
        rw [← ht_eq]; exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hg hk.1) ht'_pos⟩⟩, ?_⟩
    calc (k * p') * t + ((g - k) * t') * p
        = (k + (g - k)) * (g * p' * t') := by rw [← hp_eq, ← ht_eq]; ring
      _ = p * t := by rw [Nat.add_sub_of_le hk.2.le, ← hp_eq, ← ht_eq]; ring
  · simp only [mem_filter, mem_product, mem_Ico] at hx; rcases hx with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, heq⟩
    have heq' : x.1 * t' + x.2 * p' = g * p' * t' := Nat.eq_of_mul_eq_mul_left hg (by
      calc g * (x.1 * t' + x.2 * p') = x.1 * (g * t') + x.2 * (g * p') := by ring
        _ = g * (g * p' * t') := by rw [hp_eq, ht_eq, heq, ← hp_eq, ← ht_eq]; ring)
    have hsum : x.1 * t' + p' * x.2 = p' * (g * t') := by
      calc x.1 * t' + p' * x.2 = x.1 * t' + x.2 * p' := by ring
        _ = g * p' * t' := heq'
        _ = p' * (g * t') := by ring
    obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right ⟨g * t' - x.2, by
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq hsum⟩
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega
    have hkg : k < g := Nat.lt_of_mul_lt_mul_left (show p' * k < p' * g by
      rw [← hk, mul_comm p' g, hp_eq]; exact h2)
    have hkt : k * t' + x.2 = g * t' := Nat.eq_of_mul_eq_mul_left hp'_pos (by
      calc p' * (k * t' + x.2) = (p' * k) * t' + x.2 * p' := by ring
        _ = p' * (g * t') := by rw [← hk, heq']; ring)
    have hx2 : x.2 = (g - k) * t' := by rw [Nat.sub_mul]; omega
    exact ⟨k, mem_Ico.mpr ⟨hk1, hkg⟩,
      by ext <;> dsimp only <;> [rw [hk, mul_comm]; exact hx2.symm]⟩

private lemma card_lattice_triangle_eq {p t : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t) :
    2 * ((Finset.Ico 1 p ×ˢ Finset.Ico 1 t).filter
      fun x : ℕ × ℕ ↦ x.1 * t + x.2 * p ≤ p * t).card =
      (p - 1) * (t - 1) + Nat.gcd p t - 1 := by
  let R := Finset.Ico 1 p ×ˢ Finset.Ico 1 t
  let Slt := R.filter fun x : ℕ × ℕ ↦ x.1 * t + x.2 * p < p * t
  let Seq := R.filter fun x : ℕ × ℕ ↦ x.1 * t + x.2 * p = p * t
  let Sgt := R.filter fun x : ℕ × ℕ ↦ p * t < x.1 * t + x.2 * p
  let Sle := R.filter fun x : ℕ × ℕ ↦ x.1 * t + x.2 * p ≤ p * t
  have hR_card : R.card = (p - 1) * (t - 1) := by simp [R, Finset.card_product, Nat.card_Ico]
  have hle_eq : Sle = Slt ∪ Seq := by
    ext x; simp only [Sle, Slt, Seq, mem_filter, mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_eq_of_le h2).elim (fun h ↦ .inl ⟨h1, h⟩) (fun h ↦ .inr ⟨h1, h⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩)⟩
  have hdisj1 : Disjoint Slt Seq :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Slt, Seq, mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint (Slt ∪ Seq) Sgt := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [Slt, Seq, Sgt, mem_union, mem_filter] at h1 h2; omega
  have hunion : Slt ∪ Seq ∪ Sgt = R := by
    ext x; simp only [Slt, Seq, Sgt, mem_union, mem_filter]
    refine ⟨fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h, fun hx ↦ ?_⟩
    rcases lt_trichotomy (x.1 * t + x.2 * p) (p * t) with h | h | h
    · exact .inl (.inl ⟨hx, h⟩)
    · exact .inl (.inr ⟨hx, h⟩)
    · exact .inr ⟨hx, h⟩
  have hpart : Slt.card + Seq.card + Sgt.card = (p - 1) * (t - 1) := by
    rw [← hR_card, ← hunion, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1]
  have hsymm : Slt.card = Sgt.card := Finset.card_bij (fun x _ ↦ (p - x.1, t - x.2))
    (fun x hx ↦ by
      simp only [Slt, Sgt, R, mem_filter, mem_product, mem_Ico] at hx ⊢
      rcases hx with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hlt⟩
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by zify [h2.le, h4.le]; nlinarith⟩)
    (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
      simp only [Slt, R, mem_filter, mem_product, mem_Ico] at hx₁ hx₂
      have := congrArg Prod.fst hEq; have := congrArg Prod.snd hEq
      ext <;> dsimp only at * <;> omega)
    (fun y hy ↦ by
      simp only [Slt, Sgt, R, mem_filter, mem_product, mem_Ico] at hy ⊢
      rcases hy with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hgt⟩
      exact ⟨(p - y.1, t - y.2),
        ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by zify [h2.le, h4.le]; nlinarith⟩,
        by ext <;> dsimp only <;> omega⟩)
  have hg_pos : 0 < Nat.gcd p t := Nat.gcd_pos_of_pos_left t hp
  have hdiag : Seq.card = Nat.gcd p t - 1 := card_diag_eq hp ht hg_pos
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left p t)) (Nat.mul_div_cancel' (Nat.gcd_dvd_right p t))
    (Nat.coprime_div_gcd_div_gcd hg_pos)
  change 2 * Sle.card = (p - 1) * (t - 1) + Nat.gcd p t - 1
  rw [hle_eq, Finset.card_union_of_disjoint hdisj1]; omega

/-- Exact sector-filling inequality: for `3 ≤ q` and two distinct rays `a < b` in
`allPrimitiveRays q D` carrying positive weights `p, t ≥ 1`, the intervening multiplicity satisfies
`(p - 1) * (t - 1) + gcd p t - 1 ≤ 2 * interveningWeight (rayWeights q D) a b`. -/
theorem exact_sector_pairing {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    {a b : ℕ} (hab : a < b)
    (hb : b < (allPrimitiveRays q D).length)
    (hp : 1 ≤ rayMultiplicity q (allPrimitiveRays q D)[a])
    (ht : 1 ≤ rayMultiplicity q (allPrimitiveRays q D)[b]) :
    let p := rayMultiplicity q (allPrimitiveRays q D)[a]
    let t := rayMultiplicity q (allPrimitiveRays q D)[b]
    (p - 1) * (t - 1) + Nat.gcd p t - 1 ≤ 2 * interveningWeight (rayWeights q D) a b := by
  classical
  intro p t
  set U := (allPrimitiveRays q D)[a]; set V := (allPrimitiveRays q D)[b]
  have ha_len : a < (allPrimitiveRays q D).length := Nat.lt_trans hab hb
  have hpw := List.pairwise_iff_getElem.mp (pairwise_allPrimitiveRays q D)
  have hUV : U.1 * V.2 < V.1 * U.2 := hpw a b ha_len hb hab
  have hUm := isPrimitiveInStepLattice_of_mem_allPrimitiveRays (List.getElem_mem ha_len)
  have hVm := isPrimitiveInStepLattice_of_mem_allPrimitiveRays (List.getElem_mem hb)
  have hU2 : 0 < U.2 := by nlinarith only [hUV, hUm.2.1, hUm.2.2, hVm.2.1, hVm.2.2]
  have hV1 : 0 < V.1 := by nlinarith only [hUV, hUm.2.1, hUm.2.2, hVm.2.1, hVm.2.2]
  have hp_mul : p * (U.1 + U.2).toNat ≤ q - 1 := by
    change rayMultiplicity q U * (U.1 + U.2).toNat ≤ q - 1
    rw [rayMultiplicity_def]; exact Nat.div_mul_le_self (q - 1) _
  have ht_mul : t * (V.1 + V.2).toNat ≤ q - 1 := by
    change rayMultiplicity q V * (V.1 + V.2).toNat ≤ q - 1
    rw [rayMultiplicity_def]; exact Nat.div_mul_le_self (q - 1) _
  have hsmul1 : ∀ (n : ℕ) (P : ℤ × ℤ), (n • P).1 = (n : ℤ) * P.1 := fun _ _ ↦ nsmul_eq_mul _ _
  have hsmul2 : ∀ (n : ℕ) (P : ℤ × ℤ), (n • P).2 = (n : ℤ) * P.2 := fun _ _ ↦ nsmul_eq_mul _ _
  let Sle := (Finset.Ico 1 p ×ˢ Finset.Ico 1 t).filter fun x : ℕ × ℕ ↦ x.1 * t + x.2 * p ≤ p * t
  let T := (Finset.Ioo a b).sigma fun c ↦
    Finset.Icc 1 (if h : c < (allPrimitiveRays q D).length then
      rayMultiplicity q (allPrimitiveRays q D)[c] else 0)
  have hmap : ∀ x ∈ Sle, ∃ cm ∈ T,
      x.1 • U + x.2 • V = cm.2 • ((allPrimitiveRays q D)[cm.1]?.getD 0) := by
    intro x hx; simp only [Sle, mem_filter, mem_product, mem_Ico] at hx
    rcases hx with ⟨⟨⟨hx1, hxp⟩, ⟨hx2, hxt⟩⟩, hxle⟩
    have hx1z : (1 : ℤ) ≤ x.1 := by exact_mod_cast hx1
    have hx2z : (1 : ℤ) ≤ x.2 := by exact_mod_cast hx2
    set W := x.1 • U + x.2 • V
    have hW_lat : W ∈ stepLattice q D := (stepLattice q D).add_mem
      ((stepLattice q D).nsmul_mem hUm.1.1 x.1) ((stepLattice q D).nsmul_mem hVm.1.1 x.2)
    have hW1 : 0 < W.1 := by
      simp only [W, Prod.fst_add, hsmul1]; nlinarith only [hV1, hUm.2.1, hx1z, hx2z]
    have hW2 : 0 < W.2 := by
      simp only [W, Prod.snd_add, hsmul2]; nlinarith only [hU2, hVm.2.2, hx1z, hx2z]
    have hW_len : W.1 + W.2 ≤ (q : ℤ) - 1 := by
      have hmul_nat : (p * t) * (x.1 * (U.1 + U.2).toNat + x.2 * (V.1 + V.2).toNat) ≤
          (p * t) * (q - 1) := by
        calc (p * t) * (x.1 * (U.1 + U.2).toNat + x.2 * (V.1 + V.2).toNat)
            = (x.1 * t) * (p * (U.1 + U.2).toNat) + (x.2 * p) * (t * (V.1 + V.2).toNat) := by ring
          _ ≤ (x.1 * t) * (q - 1) + (x.2 * p) * (q - 1) := by gcongr
          _ = (x.1 * t + x.2 * p) * (q - 1) := by ring
          _ ≤ (p * t) * (q - 1) := by gcongr
      have hnat := Nat.le_of_mul_le_mul_left hmul_nat (Nat.mul_pos hp ht)
      have hU_nn : 0 ≤ U.1 + U.2 := by linarith only [hUm.2.1, hUm.2.2]
      have hV_nn : 0 ≤ V.1 + V.2 := by linarith only [hVm.2.1, hVm.2.2]
      have hzn := Int.ofNat_le.mpr hnat
      push_cast at hzn
      rw [Int.toNat_of_nonneg hU_nn, Int.toNat_of_nonneg hV_nn,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hzn
      simp only [W, Prod.fst_add, Prod.snd_add, hsmul1, hsmul2]; linarith only [hzn]
    obtain ⟨m, Z, hm1, hprim, hZ1, hZ2, hW_eq⟩ := exists_primitive_smul hW_lat hW1.le hW2.le
      (fun h0 ↦ by have := congrArg Prod.fst h0; simp only [Prod.fst_zero] at this; omega)
    have hm1z : (1 : ℤ) ≤ m := by exact_mod_cast hm1
    have hWf := congrArg Prod.fst hW_eq; have hWs := congrArg Prod.snd hW_eq
    rw [hsmul1] at hWf; rw [hsmul2] at hWs
    have hZ1_pos : 0 < Z.1 := by nlinarith only [hW1, hWf, hm1z]
    have hZ2_pos : 0 < Z.2 := by nlinarith only [hW2, hWs, hm1z]
    have hZ_len : Z.1 + Z.2 ≤ (q : ℤ) - 1 := by nlinarith only [hW_len, hWf, hWs, hm1z, hZ1, hZ2]
    have hZ_all : Z ∈ allPrimitiveRays q D := by
      rw [allPrimitiveRays_def, List.mem_append, List.singleton_append, List.mem_cons]
      exact .inl (.inr (mem_internalPrimitiveRays_iff.mpr ⟨hZ1_pos, hZ2_pos, hZ_len, hprim⟩))
    obtain ⟨c, hc, hcZ⟩ := List.mem_iff_getElem.mp hZ_all
    have hUZ : U.1 * Z.2 < Z.1 * U.2 := by
      have hmul : (m : ℤ) * (U.1 * Z.2 - Z.1 * U.2) = (x.2 : ℤ) * (U.1 * V.2 - V.1 * U.2) := by
        calc (m : ℤ) * (U.1 * Z.2 - Z.1 * U.2)
            = U.1 * W.2 - W.1 * U.2 := by rw [hWf, hWs]; ring
          _ = (x.2 : ℤ) * (U.1 * V.2 - V.1 * U.2) := by
              simp only [W, Prod.fst_add, Prod.snd_add, hsmul1, hsmul2]; ring
      have hneg : (m : ℤ) * (U.1 * Z.2 - Z.1 * U.2) < 0 := by
        rw [hmul]; exact mul_neg_of_pos_of_neg (by omega) (sub_neg.mpr hUV)
      nlinarith only [hneg, hm1z]
    have hZV : Z.1 * V.2 < V.1 * Z.2 := by
      have hmul : (m : ℤ) * (Z.1 * V.2 - V.1 * Z.2) = (x.1 : ℤ) * (U.1 * V.2 - V.1 * U.2) := by
        calc (m : ℤ) * (Z.1 * V.2 - V.1 * Z.2)
            = W.1 * V.2 - V.1 * W.2 := by rw [hWf, hWs]; ring
          _ = (x.1 : ℤ) * (U.1 * V.2 - V.1 * U.2) := by
              simp only [W, Prod.fst_add, Prod.snd_add, hsmul1, hsmul2]; ring
      have hneg : (m : ℤ) * (Z.1 * V.2 - V.1 * Z.2) < 0 := by
        rw [hmul]; exact mul_neg_of_pos_of_neg (by omega) (sub_neg.mpr hUV)
      nlinarith only [hneg, hm1z]
    have hcU_ne : c ≠ a := fun hca ↦ by
      subst hca; dsimp only [U] at hUZ; rw [hcZ] at hUZ; exact lt_irrefl _ hUZ
    have hac : a < c := lt_of_le_of_ne (Nat.not_lt.mp fun hlt ↦
      lt_asymm (by have h := hpw c a hc ha_len hlt; dsimp only [U]; rw [hcZ] at h; exact h) hUZ)
      hcU_ne.symm
    have hcV_ne : c ≠ b := fun hcb ↦ by
      subst hcb; dsimp only [V] at hZV; rw [hcZ] at hZV; exact lt_irrefl _ hZV
    have hcb : c < b := lt_of_le_of_ne (Nat.not_lt.mp fun hlt ↦
      lt_asymm (by have h := hpw b c hb hc hlt; dsimp only [V]; rw [hcZ] at h; exact h) hZV)
      hcV_ne
    have hm_le : m ≤ rayMultiplicity q Z := by
      rw [rayMultiplicity_def, Nat.le_div_iff_mul_le (by omega)]
      have hq1 : 1 ≤ q := by omega
      zify [hq1]; rw [Int.toNat_of_nonneg (by omega)]; linarith only [hW_len, hWf, hWs]
    refine ⟨⟨c, m⟩, mem_sigma.mpr ⟨mem_Ioo.mpr ⟨hac, hcb⟩, mem_Icc.mpr ⟨hm1, by
      simp only [hc, ↓reduceDIte, hcZ]; exact hm_le⟩⟩, ?_⟩
    simp only [List.getElem?_eq_getElem hc, Option.getD_some, hcZ]; exact hW_eq
  let f : ℕ × ℕ → Σ c : ℕ, ℕ := fun x ↦ if hx : x ∈ Sle then (hmap x hx).choose else ⟨0, 0⟩
  have hcard_le : Sle.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_)
    · have hx' : x ∈ Sle := Finset.mem_coe.mp hx
      simp only [f, hx', ↓reduceDIte]
      exact Finset.mem_coe.mpr (hmap x hx').choose_spec.1
    · have hx₁' : x₁ ∈ Sle := Finset.mem_coe.mp hx₁
      have hx₂' : x₂ ∈ Sle := Finset.mem_coe.mp hx₂
      have h1 := (hmap x₁ hx₁').choose_spec.2; have h2 := (hmap x₂ hx₂').choose_spec.2
      simp only [f, hx₁', hx₂', ↓reduceDIte] at hEq
      have hc : (hmap x₁ hx₁').choose.1 = (hmap x₂ hx₂').choose.1 := congrArg Sigma.fst hEq
      have hm : (hmap x₁ hx₁').choose.2 = (hmap x₂ hx₂').choose.2 := congrArg Sigma.snd hEq
      have hW_eq : x₁.1 • U + x₁.2 • V = x₂.1 • U + x₂.2 • V := by rw [h1, h2, hc, hm]
      have hfst := congrArg Prod.fst hW_eq; have hsnd := congrArg Prod.snd hW_eq
      simp only [Prod.fst_add, Prod.snd_add, hsmul1, hsmul2] at hfst hsnd
      have hdet_ne : U.1 * V.2 - V.1 * U.2 ≠ 0 := by linarith only [hUV]
      have hd1 : ((x₁.1 : ℤ) - x₂.1) * (U.1 * V.2 - V.1 * U.2) = 0 := by
        calc ((x₁.1 : ℤ) - x₂.1) * (U.1 * V.2 - V.1 * U.2)
            = V.2 * ((x₁.1 : ℤ) * U.1 + x₁.2 * V.1 - (x₂.1 * U.1 + x₂.2 * V.1)) -
              V.1 * ((x₁.1 : ℤ) * U.2 + x₁.2 * V.2 - (x₂.1 * U.2 + x₂.2 * V.2)) := by ring
          _ = 0 := by rw [hfst, hsnd]; simp
      have hd2 : ((x₁.2 : ℤ) - x₂.2) * (U.1 * V.2 - V.1 * U.2) = 0 := by
        calc ((x₁.2 : ℤ) - x₂.2) * (U.1 * V.2 - V.1 * U.2)
            = U.1 * ((x₁.1 : ℤ) * U.2 + x₁.2 * V.2 - (x₂.1 * U.2 + x₂.2 * V.2)) -
              U.2 * ((x₁.1 : ℤ) * U.1 + x₁.2 * V.1 - (x₂.1 * U.1 + x₂.2 * V.1)) := by ring
          _ = 0 := by rw [hfst, hsnd]; simp
      have hx1_eq : (x₁.1 : ℤ) = x₂.1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hdet_ne)
      have hx2_eq : (x₁.2 : ℤ) = x₂.2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_right hdet_ne)
      exact Prod.ext (Int.ofNat.inj hx1_eq) (Int.ofNat.inj hx2_eq)
  have hT_card : T.card = interveningWeight (rayWeights q D) a b := by
    rw [Finset.card_sigma, interveningWeight_def]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc_lt : c < (allPrimitiveRays q D).length := (mem_Ioo.mp hc).2.trans hb
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    simp only [hc_lt, ↓reduceDIte, ← map_rayMultiplicity_allPrimitiveRays, List.length_map,
      List.getElem_map]
  have htri := card_lattice_triangle_eq hp ht
  have h_fin : 2 * Sle.card ≤ 2 * interveningWeight (rayWeights q D) a b :=
    Nat.mul_le_mul_left 2 (hcard_le.trans hT_card.le)
  change 2 * Sle.card = (p - 1) * (t - 1) + Nat.gcd p t - 1 at htri
  linarith only [htri, h_fin]

/-- Exact weight-list identity: for `3 ≤ q`, `D ≠ 0, -1`, `S = (cutSpectrum q D).image (· - 1)` is
an even-gap sequence in `Finset.Iic (q - 1)` whose `orderedWeights (q - 1) S` equals
`rayWeights q D`. -/
theorem rayWeights_cutSpectrum_eq {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    let S := (cutSpectrum q D).image (· - 1)
    IsEvenGapSeq (q - 1) S ∧
      S.sort (· ≤ ·) = (List.range ((internalPrimitiveRays q D).length + 1)).map (cutZero q D) ∧
      gapHalfLengths S = (internalPrimitiveRays q D).map (rayMultiplicity q) ∧
      leftWeight S = Nat.gcd q (D + 1).val - 1 ∧
      rightWeight (q - 1) S = Nat.gcd q D.val - 1 ∧
      orderedWeights (q - 1) S = rayWeights q D := by
  intro S; set k := (internalPrimitiveRays q D).length
  have himg := cutSpectrum_image_sub_one_eq hq hD0 hD1
  have hsort_eq : S.sort (· ≤ ·) = (List.range (k + 1)).map (cutZero q D) :=
    eq_of_pairwise_of_mem_iff (lt := (· < ·)) (fun _ h ↦ lt_irrefl _ h)
      (fun _ _ h1 h2 ↦ lt_asymm h1 h2)
      (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ S.sortedLT_sort.getElem_lt_getElem_of_lt h)
      (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range]
        exact cutZero_strictMono D hij (by omega))
      fun x ↦ by
        change x ∈ S.sort (· ≤ ·) ↔ x ∈ (List.range (k + 1)).map (cutZero q D)
        rw [Finset.mem_sort]; dsimp only [S]
        rw [himg, Finset.mem_image, List.mem_map]; dsimp only [k]
        simp [Finset.mem_range, List.mem_range]
  have hS_ne : S.Nonempty := (nonempty_cutSpectrum q D).image (· - 1)
  have hS_card : S.card = k + 1 := by
    have h1 := congrArg List.length hsort_eq; simpa [Finset.length_sort] using h1
  have hgap : gapHalfLengths S = (internalPrimitiveRays q D).map (rayMultiplicity q) := by
    refine List.ext_getElem (by simp [gapHalfLengths_length, hS_card, k]) fun i hi _ ↦ ?_
    rw [gapHalfLengths_getElem hi]
    have hi_k : i < (internalPrimitiveRays q D).length := by
      simp only [gapHalfLengths_length, hS_card, Nat.add_sub_cancel] at hi; exact hi
    simp only [hsort_eq, List.getElem_map, List.getElem_range, cutZero_succ D hi_k,
      Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left _ (by decide)
  have hL_eq : leftWeight S = Nat.gcd q (D + 1).val - 1 := by
    rw [leftWeight_of_nonempty hS_ne, Finset.min'_eq_sorted_zero (h := hS_ne)]; simp [hsort_eq]
  have hR_eq : rightWeight (q - 1) S = Nat.gcd q D.val - 1 := by
    have hcz := cutZero_length hq hD0 hD1; have hgcd := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
    have hqpos : 0 < q := by omega
    have := Nat.gcd_pos_of_pos_left D.val hqpos
    have := Nat.gcd_pos_of_pos_left (D + 1).val hqpos
    have hlen_sort : (S.sort (· ≤ ·)).length = k + 1 := by rw [Finset.length_sort, hS_card]
    rw [rightWeight_of_nonempty hS_ne, Finset.max'_eq_sorted_last (h := hS_ne)]
    have hlast : (S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(by omega) = cutZero q D k := by
      simp only [hsort_eq, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range, Nat.add_sub_cancel]
    rw [hlast, hcz]; omega
  have how : orderedWeights (q - 1) S = rayWeights q D := by
    rw [orderedWeights_of_nonempty hS_ne, hL_eq, hR_eq, hgap, rayWeights_def]; simp
  have hsub : S ⊆ Finset.Iic (q - 1) := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have := (mem_cutSpectrum_iff.mp hs).2.1; exact Finset.mem_Iic.mpr (by omega)
  have hcard2 : 2 ≤ S.card := by
    have h2 := two_le_card_cutSpectrum_of_ne hq hD0 hD1
    have hinj : (cutSpectrum q D : Set ℕ).InjOn (· - 1) := fun x hx y hy hxy ↦ by
      have := (mem_cutSpectrum_iff.mp hx).1; have := (mem_cutSpectrum_iff.mp hy).1
      dsimp only at hxy; omega
    rwa [Finset.card_image_of_injOn hinj]
  have heven : IsEvenGapSeq (q - 1) S :=
    isEvenGapSeq_iff_sorted_gaps.mpr ⟨hsub, hcard2, fun i hi ↦ by
      have hi_k : i < k := by rw [hsort_eq, List.length_map, List.length_range] at hi; omega
      refine ⟨rayMultiplicity q (internalPrimitiveRays q D)[i],
        one_le_rayMultiplicity_of_mem (List.getElem_mem hi_k), ?_⟩
      simp only [hsort_eq, List.getElem_map, List.getElem_range]; exact cutZero_succ D hi_k⟩
  exact ⟨heven, hsort_eq, hgap, hL_eq, hR_eq, how⟩

/-- Exact sector-filling property: for `3 ≤ q` and `D ≠ 0, -1`, the normalized cut spectrum
`(cutSpectrum q D).image (· - 1)` satisfies `IsExactSectorFilled (q - 1) S`. -/
theorem isExactSectorFilled_cutSpectrum {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    IsExactSectorFilled (q - 1) ((cutSpectrum q D).image (· - 1)) := by
  have hrw := rayWeights_cutSpectrum_eq hq hD0 hD1
  refine isExactSectorFilled_def.mpr ⟨hrw.1, fun a b hab ha hb ↦ ?_⟩
  have hmap_eq : orderedWeights (q - 1) ((cutSpectrum q D).image (· - 1)) =
      (allPrimitiveRays q D).map (rayMultiplicity q) :=
    hrw.2.2.2.2.2.trans (map_rayMultiplicity_allPrimitiveRays q D).symm
  have hlen : (orderedWeights (q - 1) ((cutSpectrum q D).image (· - 1))).length =
      (allPrimitiveRays q D).length := by
    rw [hmap_eq, List.length_map]
  have hget : ∀ (i : ℕ)
      (hi : i < (orderedWeights (q - 1) ((cutSpectrum q D).image (· - 1))).length),
      (orderedWeights (q - 1) ((cutSpectrum q D).image (· - 1)))[i]'hi =
        rayMultiplicity q ((allPrimitiveRays q D)[i]'(hlen ▸ hi)) := fun i hi ↦ by
    rw [getElem_eq_of_list_eq hmap_eq hi, List.getElem_map]
  have hiw : interveningWeight (orderedWeights (q - 1) ((cutSpectrum q D).image (· - 1))) a.1 b.1 =
      interveningWeight (rayWeights q D) a.1 b.1 :=
    congrArg (fun w ↦ interveningWeight w a.1 b.1) hrw.2.2.2.2.2
  simp only [Fin.getElem_fin] at ha hb ⊢; rw [hget a.1 a.2, hget b.1 b.2, hiw]
  exact exact_sector_pairing hq hab (hlen ▸ b.2) (by rw [hget a.1 a.2] at ha; omega)
    (by rw [hget b.1 b.2] at hb; omega)

/-- Weak sector-filling property for normalized cut spectra. -/
theorem isSectorFilled_cutSpectrum {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    IsSectorFilled (q - 1) ((cutSpectrum q D).image (· - 1)) :=
  (isExactSectorFilled_cutSpectrum hq hD0 hD1).isSectorFilled

/-- Length inequality: for `3 ≤ q`, `D ≠ 0, -1`, and any internal primitive ray
`U ∈ internalPrimitiveRays q D`, `(L + R + 2) * H(U) ≤ q - 1`. -/
theorem mul_rayMultiplicity_le_pred {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) {U : ℤ × ℤ} (hU : U ∈ internalPrimitiveRays q D) :
    ((Nat.gcd q (D + 1).val - 1) + (Nat.gcd q D.val - 1) + 2) * rayMultiplicity q U ≤ q - 1 := by
  obtain ⟨hx, hy, _, hprim⟩ := mem_internalPrimitiveRays_iff.mp hU; have hqpos : 0 < q := by omega
  set d₀ := Nat.gcd q D.val; set d₁ := Nat.gcd q (D + 1).val
  have hd₀_pos : 1 ≤ d₀ := Nat.gcd_pos_of_pos_left D.val hqpos
  have hd₁_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left (D + 1).val hqpos
  have hval1 := (gcd_add_gcd_lt_of_ne hq hD0 hD1).1
  have hlat : ((U.1.toNat * D.val + U.2.toNat * (D + 1).val : ℕ) : ZMod q) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Int.cast_natCast U.1.toNat,
      Int.toNat_of_nonneg hx.le, ← Int.cast_natCast U.2.toNat, Int.toNat_of_nonneg hy.le]
    exact mem_stepLattice_iff.mp hprim.1
  have hqdvd : q ∣ U.1.toNat * D.val + U.2.toNat * (D + 1).val :=
    (ZMod.natCast_eq_zero_iff _ q).mp hlat
  have hdvd1 : Nat.gcd d₁ D.val ∣ D.val + 1 := by
    rw [← hval1]; exact dvd_trans (Nat.gcd_dvd_left d₁ D.val) (Nat.gcd_dvd_right q (D + 1).val)
  have hcop : Nat.Coprime d₁ D.val :=
    Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_right d₁ D.val)).mp hdvd1)
  have hdvd0 : Nat.gcd d₀ (D + 1).val ∣ D.val :=
    dvd_trans (Nat.gcd_dvd_left d₀ (D + 1).val) (Nat.gcd_dvd_right q D.val)
  have hdvd1' : Nat.gcd d₀ (D + 1).val ∣ D.val + 1 := by rw [← hval1]; exact Nat.gcd_dvd_right _ _
  have hcop0 : Nat.Coprime d₀ (D + 1).val :=
    Nat.dvd_one.mp ((Nat.dvd_add_right hdvd0).mp hdvd1')
  have h1dvd : d₁ ∣ U.1.toNat * D.val := (Nat.dvd_add_left
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right q (D + 1).val) U.2.toNat)).mp
    (dvd_trans (Nat.gcd_dvd_left q (D + 1).val) hqdvd)
  have h0dvd : d₀ ∣ U.2.toNat * (D + 1).val := (Nat.dvd_add_right
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right q D.val) U.1.toNat)).mp
    (dvd_trans (Nat.gcd_dvd_left q D.val) hqdvd)
  have hd₁_x : d₁ ≤ U.1.toNat := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right h1dvd)
  have hd₀_y : d₀ ≤ U.2.toNat := Nat.le_of_dvd (by omega) (hcop0.dvd_of_dvd_mul_right h0dvd)
  calc (d₁ - 1 + (d₀ - 1) + 2) * rayMultiplicity q U
      ≤ (U.1 + U.2).toNat * ((q - 1) / (U.1 + U.2).toNat) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ q - 1 := Nat.mul_div_le (q - 1) (U.1 + U.2).toNat

/-- Normalized cut spectra satisfy `HasLengthBound (q - 1) ((cutSpectrum q D).image (· - 1))`. -/
theorem hasLengthBound_cutSpectrum {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    HasLengthBound (q - 1) ((cutSpectrum q D).image (· - 1)) := by
  have hrw := rayWeights_cutSpectrum_eq hq hD0 hD1
  refine hasLengthBound_iff_relaxed.mpr (hasRelaxedLengthBound_def.mpr ⟨hrw.1, fun h hh ↦ ?_⟩)
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp (hrw.2.2.1 ▸ hh)
  rw [hrw.2.2.2.1, hrw.2.2.2.2.1, Nat.add_zero]; exact mul_rayMultiplicity_le_pred hq hD0 hD1 hU

end SectorAndLength

end Papers.arxiv_2610_03763
