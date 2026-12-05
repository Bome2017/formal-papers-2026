module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.ClopenFiveRegSurgery

import Mathlib.Tactic.Linarith

/-!
# Cut Predicate and Five-Regulated Corner-Counting Preparation

This module formalizes the cut predicate `HasCutAt` and the local corner-counting bounds needed
for the $5$-regulation proof in Section 7 of Su Gao and Steve Jackson,
*On regulated partitions* (`arXiv:2603.04693v1`). All results hold under standard Lean axioms.

## Main declarations

- Cut predicate and corner-counting preparation:
  `Papers.arxiv_2603_04693.HasCutAt`,
  `Papers.arxiv_2603_04693.hasCutAt_iff`,
  `Papers.arxiv_2603_04693.not_hasCutAt_of_oldFace`,
  `Papers.arxiv_2603_04693.unique_partner_cutAt`,
  `Papers.arxiv_2603_04693.surgeryPiece_eq_of_not_hasCutAt`,
  `Papers.arxiv_2603_04693.surgeryPiece_eq_of_not_in_notch_sec`,
  `Papers.arxiv_2603_04693.card_image_fixed_z_le_three`,
  `Papers.arxiv_2603_04693.card_imOf_le_pow`,
  `Papers.arxiv_2603_04693.card_of_isTr`,
  `Papers.arxiv_2603_04693.unique_z_cut_box`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 7: cut-counting preparation for Theorem `\label{thm:3dim5reg}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)
open Descriptive (addFreePart intVecSupNorm intVecSupDist supBallFinset)

/-! ### 1. Five-Regulated Corner-Counting Preparation -/

section OrbitSurgeryCases

/-- Predicate asserting that coordinate `c` of corner `u` lies on an interior surgery cut plane
of partner box `R` induced by some troublesome vertex partnered with `R`. -/
def HasCutAt {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (R : GenIntRect 3)
    (u : Fin 3 → ℤ) (c : Fin 3) : Prop :=
  R.lower c < u c ∧ u c ≤ R.upper c ∧
  ∃ v ∈ partnersOf d R true ∪ partnersOf d R false, ∃ s : Bool,
    u c = v c + if s then (d.trDelta v : ℤ) else -(d.trDelta v : ℤ)

lemma hasCutAt_iff {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (R : GenIntRect 3)
    (u : Fin 3 → ℤ) (c : Fin 3) :
    HasCutAt d R u c ↔
      R.lower c < u c ∧ u c ≤ R.upper c ∧
      ∃ v ∈ partnersOf d R true ∪ partnersOf d R false, ∃ s : Bool,
        u c = v c + if s then (d.trDelta v : ℤ) else -(d.trDelta v : ℤ) :=
  Iff.rfl

private lemma intVecSupDist_cornerCell_le_one (u : Fin 3 → ℤ) (σ₁ σ₂ : Fin 3 → Bool) :
    intVecSupDist (cornerCell u σ₁) (cornerCell u σ₂) ≤ 1 := by
  rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupNorm_le_iff]
  intro c; change (cornerCell u σ₁ c - cornerCell u σ₂ c).natAbs ≤ 1
  simp only [cornerCell_apply]; cases σ₁ c <;> cases σ₂ c <;> simp

lemma not_hasCutAt_of_oldFace {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (u : Fin 3 → ℤ) (c : Fin 3) {σ₁ σ₂ : Fin 3 → Bool}
    (hface : d.piece (cornerCell u (Function.update σ₁ c true)) ≠
      d.piece (cornerCell u (Function.update σ₁ c false))) :
    ¬ HasCutAt d (d.piece (cornerCell u σ₂)) u c := by
  classical
  rintro ⟨_, _, v, hvP, s, huc⟩
  have hQlo : (d.piece (cornerCell u (Function.update σ₁ c true))).lower c = u c := by
    have hin := (d.hpiece (cornerCell u (Function.update σ₁ c true))).2 c
    simp only [cornerCell_apply, Function.update_self, ↓reduceIte] at hin
    by_contra hne
    have hmem : cornerCell u (Function.update σ₁ c false) ∈
        (d.piece (cornerCell u (Function.update σ₁ c true))).toSet := fun a ↦ by
      by_cases ha : a = c
      · rw [ha]; simp only [cornerCell_apply, Function.update_self, Bool.false_eq_true, ↓reduceIte]
        omega
      · simpa [cornerCell_apply, Function.update_of_ne ha] using
          (d.hpiece (cornerCell u (Function.update σ₁ c true))).2 a
    exact hface (d.piece_eq_of_mem (d.hpiece _).1 hmem).symm
  have htr : d.isTr v := (Finset.mem_union.mp hvP).elim
    (fun h ↦ ((mem_partnersOf_iff d).mp h).1) (fun h ↦ ((mem_partnersOf_iff d).mp h).1)
  have hd2 : intVecSupDist (cornerCell u σ₂) v ≤ D_max + 1 := (Finset.mem_union.mp hvP).elim
    (fun h ↦ mem_partnersOf_dist_le d (d.hpiece _).1 h (d.hpiece _).2)
    (fun h ↦ mem_partnersOf_dist_le d (d.hpiece _).1 h (d.hpiece _).2)
  have hd12 := intVecSupDist_cornerCell_le_one u (Function.update σ₁ c true) σ₂
  have htri := intVecSupDist_triangle (cornerCell u (Function.update σ₁ c true)) (cornerCell u σ₂) v
  have hsep := d.sep_old v htr _ (d.hpiece _).1
    ⟨cornerCell u (Function.update σ₁ c true), (d.hpiece _).2, by omega⟩ c s _ (Or.inl rfl)
  rw [hQlo, ← huc, sub_self, abs_zero] at hsep; omega

lemma unique_partner_cutAt {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (u : Fin 3 → ℤ) (c : Fin 3) {σ₁ σ₂ : Fin 3 → Bool} {sz₁ sz₂ s₁ s₂ : Bool}
    {v₁ v₂ : Fin 3 → ℤ}
    (hv₁ : v₁ ∈ partnersOf d (d.piece (cornerCell u σ₁)) sz₁)
    (hv₂ : v₂ ∈ partnersOf d (d.piece (cornerCell u σ₂)) sz₂)
    (h1 : u c = v₁ c + if s₁ then (d.trDelta v₁ : ℤ) else -(d.trDelta v₁ : ℤ))
    (h2 : u c = v₂ c + if s₂ then (d.trDelta v₂ : ℤ) else -(d.trDelta v₂ : ℤ)) :
    v₁ = v₂ := by
  by_contra hne
  have hd1 := mem_partnersOf_dist_le d (d.hpiece _).1 hv₁ (d.hpiece _).2
  rw [Descriptive.intVecSupDist_comm (cornerCell u σ₁) v₁] at hd1
  have hd2 := mem_partnersOf_dist_le d (d.hpiece _).1 hv₂ (d.hpiece _).2
  have hd12 := intVecSupDist_cornerCell_le_one u σ₁ σ₂
  have ht1 := intVecSupDist_triangle v₁ (cornerCell u σ₁) (cornerCell u σ₂)
  have ht2 := intVecSupDist_triangle v₁ (cornerCell u σ₂) v₂
  have hdist : intVecSupDist v₁ v₂ ≤ 4 * D_max + 8 := by omega
  have hsep := d.sep_new v₁ v₂ ((mem_partnersOf_iff d).mp hv₁).1 ((mem_partnersOf_iff d).mp hv₂).1
    hne hdist c s₁ s₂
  rw [← h1, ← h2, sub_self, abs_zero] at hsep; omega

lemma surgeryPiece_eq_of_not_hasCutAt {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {u : Fin 3 → ℤ} {c : Fin 3} {σ : Fin 3 → Bool}
    (hsame : d.piece (cornerCell u (Function.update σ c false)) =
      d.piece (cornerCell u (Function.update σ c true)))
    (hnc : ¬ HasCutAt d (d.piece (cornerCell u (Function.update σ c true))) u c) :
    surgeryPiece d (cornerCell u (Function.update σ c false)) =
      surgeryPiece d (cornerCell u (Function.update σ c true)) := by
  classical
  set w₁ := cornerCell u (Function.update σ c false)
  set w₂ := cornerCell u (Function.update σ c true)
  set R := d.piece w₂
  have hwf : w₁ ∈ R.toSet := hsame ▸ (d.hpiece w₁).2; have hwt : w₂ ∈ R.toSet := (d.hpiece w₂).2
  have hint : R.lower c < u c ∧ u c ≤ R.upper c := by
    have h1 := hwf c; have h2 := hwt c
    simp only [w₁, w₂, cornerCell_apply, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      at h1 h2; omega
  have hiff : ∀ v ∈ partnersOf d R true ∪ partnersOf d R false,
      w₁ ∈ (notchBox d v).toSet ↔ w₂ ∈ (notchBox d v).toSet := fun v hv ↦ by
    have hbd : ∀ t : ℤ,
        (t = (notchBox d v).lower c ∨ t = (notchBox d v).upper c + 1) → t ≠ u c := by
      intro t ht heq; subst heq
      obtain ⟨s, hs⟩ := (Finset.mem_union.mp hv).elim
        (fun h ↦ notchBox_interior_bd_eq d h c ht hint)
        (fun h ↦ notchBox_interior_bd_eq d h c ht hint)
      exact hnc ⟨hint.1, hint.2, v, hv, s, hs⟩
    have h1 := hbd _ (Or.inl rfl); have h2 := hbd _ (Or.inr rfl)
    refine forall_congr' fun a ↦ ?_
    by_cases hac : a = c
    · rw [hac]; simp only [w₁, w₂, cornerCell_apply, Function.update_self, Bool.false_eq_true,
        ↓reduceIte]; omega
    · simp only [w₁, w₂, cornerCell_apply, Function.update_of_ne hac]
  by_cases hex : ∃ v ∈ partnersOf d R true ∪ partnersOf d R false, w₂ ∈ (notchBox d v).toSet
  · rcases hex with ⟨v, hv, hw₂⟩
    have htr := (Finset.mem_union.mp hv).elim (fun h ↦ ((mem_partnersOf_iff d).mp h).1)
      (fun h ↦ ((mem_partnersOf_iff d).mp h).1)
    rw [surgeryPiece_eq_notchBox d htr ((hiff v hv).mpr hw₂), surgeryPiece_eq_notchBox d htr hw₂]
  · have hex1 : ¬ ∃ v ∈ partnersOf d (d.piece w₁) true ∪ partnersOf d (d.piece w₁) false,
        w₁ ∈ (notchBox d v).toSet := by
      rw [hsame]; rintro ⟨v, hv, hw₁⟩; exact hex ⟨v, hv, (hiff v hv).mp hw₁⟩
    have hsp1 : surgeryPiece d w₁ = nonNotchPiece d R w₁ hwf := by
      rw [surgeryPiece_of_not_exists_notchBox d hex1]
      ext a <;> simp only [nonNotchPiece_lower, nonNotchPiece_upper, hsame]
    have hsp2 : surgeryPiece d w₂ = nonNotchPiece d R w₂ hwt :=
      surgeryPiece_of_not_exists_notchBox d hex
    rw [hsp1, hsp2]
    have huc_not_axis : ∀ (A : Finset (Fin 3 → ℤ)),
        (∀ v ∈ A, v ∈ partnersOf d R true ∪ partnersOf d R false) → u c ∉ axisCutsOf d R A c := by
      intro A hA hu
      obtain ⟨⟨v, hvA, hvbd⟩, hrng⟩ := (mem_axisCutsOf_iff d).mp hu
      have hvP := hA v hvA
      obtain ⟨s, hs⟩ := (Finset.mem_union.mp hvP).elim
        (fun h ↦ notchBox_interior_bd_eq d h c hvbd hrng)
        (fun h ↦ notchBox_interior_bd_eq d h c hvbd hrng)
      exact hnc ⟨hint.1, hint.2, v, hvP, s, hs⟩
    have hz_eq : regimeAt d R (w₁ 2) = regimeAt d R (w₂ 2) ∧
        cutLo (R.lower 2) (zCutsOf d R) (w₁ 2) = cutLo (R.lower 2) (zCutsOf d R) (w₂ 2) ∧
        cutHi (R.upper 2) (zCutsOf d R) (w₁ 2) = cutHi (R.upper 2) (zCutsOf d R) (w₂ 2) := by
      by_cases hc2 : c = 2
      · subst hc2
        have hnz : u 2 ∉ zCutsOf d R := by
          rw [mem_zCutsOf_iff]; rintro (⟨v, hv, e⟩ | ⟨v, hv, e⟩)
          · exact hnc ⟨hint.1, hint.2, v, Finset.mem_union_left _ hv, true, by simp [e]⟩
          · exact hnc ⟨hint.1, hint.2, v, Finset.mem_union_right _ hv, false, by simp; omega⟩
        have h12 : w₁ 2 = u 2 - 1 := by simp [w₁]
        have h22 : w₂ 2 = u 2 := by simp [w₂]
        rw [h12, h22]
        have hab : actBotOf d R (u 2 - 1) = actBotOf d R (u 2) := by
          ext v; simp only [mem_actBotOf_iff]; refine and_congr_right fun hv ↦ ?_
          have : v 2 + (d.trDelta v : ℤ) ≠ u 2 := fun e ↦
            hnz ((mem_zCutsOf_iff d).mpr (Or.inl ⟨v, hv, e⟩))
          omega
        have hat : actTopOf d R (u 2 - 1) = actTopOf d R (u 2) := by
          ext v; simp only [mem_actTopOf_iff]; refine and_congr_right fun hv ↦ ?_
          have : v 2 - (d.trDelta v : ℤ) ≠ u 2 := fun e ↦
            hnz ((mem_zCutsOf_iff d).mpr (Or.inr ⟨v, hv, e⟩))
          omega
        exact ⟨regimeAt_congr d hab hat, cutLo_eq_of_not_mem hnz, cutHi_eq_of_not_mem hnz⟩
      · have hz : w₁ 2 = w₂ 2 := by simp [w₁, w₂, Function.update_of_ne (Ne.symm hc2)]
        rw [hz]; exact ⟨rfl, rfl, rfl⟩
    have hpair : ∀ a : Fin 3, slabPair d R w₁ a = slabPair d R w₂ a := fun a ↦ by
      by_cases ha2 : a = 2
      · subst ha2; rw [slabPair_two, slabPair_two]; exact Prod.ext hz_eq.2.1 hz_eq.2.2
      · rw [slabPair_of_ne_two d R w₁ ha2, slabPair_of_ne_two d R w₂ ha2, hz_eq.1]
        cases hreg : regimeAt d R (w₂ 2) with
        | none => rfl
        | some ap =>
          obtain ⟨_, sz, hAspec⟩ := regimeAt_spec d hreg
          have hA : ∀ v ∈ ap.1, v ∈ partnersOf d R true ∪ partnersOf d R false := fun v hv ↦ by
            cases sz <;> [exact Finset.mem_union_right _ (hAspec v hv).1;
                          exact Finset.mem_union_left _ (hAspec v hv).1]
          have hcut : ∀ (S : Finset (Fin 3 → ℤ)) (k : Fin 3),
              (∀ v ∈ S, v ∈ partnersOf d R true ∪ partnersOf d R false) →
              cutLo (R.lower k) (axisCutsOf d R S k) (w₁ k) =
                cutLo (R.lower k) (axisCutsOf d R S k) (w₂ k) ∧
              cutHi (R.upper k) (axisCutsOf d R S k) (w₁ k) =
                cutHi (R.upper k) (axisCutsOf d R S k) (w₂ k) := fun S k hS ↦ by
            by_cases hkc : k = c
            · rw [hkc]; have h1 : w₁ c = u c - 1 := by simp [w₁]
              have h2 : w₂ c = u c := by simp [w₂]
              rw [h1, h2]
              exact ⟨cutLo_eq_of_not_mem (huc_not_axis S hS),
                cutHi_eq_of_not_mem (huc_not_axis S hS)⟩
            · have : w₁ k = w₂ k := by simp [w₁, w₂, Function.update_of_ne hkc]
              rw [this]; exact ⟨rfl, rfl⟩
          have hstrip :
              (ap.1.filter fun v ↦ (notchBox d v).lower ap.2 ≤ w₁ ap.2 ∧
                w₁ ap.2 ≤ (notchBox d v).upper ap.2) =
              (ap.1.filter fun v ↦ (notchBox d v).lower ap.2 ≤ w₂ ap.2 ∧
                w₂ ap.2 ≤ (notchBox d v).upper ap.2) := by
            ext v; simp only [Finset.mem_filter]; refine and_congr_right fun hvA ↦ ?_
            by_cases hpc : ap.2 = c
            · rw [hpc]; have h1 : w₁ c = u c - 1 := by simp [w₁]
              have h2 : w₂ c = u c := by simp [w₂]
              rw [h1, h2]
              have hb1 : (notchBox d v).lower c ≠ u c := fun e ↦ huc_not_axis ap.1 hA
                ((mem_axisCutsOf_iff d).mpr ⟨⟨v, hvA, Or.inl e.symm⟩, hint⟩)
              have hb2 : (notchBox d v).upper c + 1 ≠ u c := fun e ↦ huc_not_axis ap.1 hA
                ((mem_axisCutsOf_iff d).mpr ⟨⟨v, hvA, Or.inr e.symm⟩, hint⟩)
              omega
            · have : w₁ ap.2 = w₂ ap.2 := by simp [w₁, w₂, Function.update_of_ne hpc]
              rw [this]
          dsimp only
          by_cases hap : a = ap.2
          · subst a; rw [cut2DCoord_self, cut2DCoord_self]
            exact Prod.ext (hcut ap.1 ap.2 hA).1 (hcut ap.1 ap.2 hA).2
          · rw [cut2DCoord_of_ne d R ap.1 hap, cut2DCoord_of_ne d R ap.1 hap]
            dsimp only
            refine Prod.ext ?_ ?_
            · convert (hcut _ a fun v hv ↦ hA v (Finset.mem_filter.mp hv).1).1 using 3
              ext v
              have hm := Finset.ext_iff.mp hstrip v
              simp only [Finset.mem_filter] at hm ⊢
              exact hm.symm
            · convert (hcut _ a fun v hv ↦ hA v (Finset.mem_filter.mp hv).1).2 using 3
              ext v
              have hm := Finset.ext_iff.mp hstrip v
              simp only [Finset.mem_filter] at hm ⊢
              exact hm.symm
    ext a
    · rw [nonNotchPiece_lower, nonNotchPiece_lower]; exact congr_arg Prod.fst (hpair a)
    · rw [nonNotchPiece_upper, nonNotchPiece_upper]; exact congr_arg Prod.snd (hpair a)

lemma surgeryPiece_eq_of_not_in_notch_sec {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {u : Fin 3 → ℤ} {sec : Fin 3} (hsec2 : sec ≠ 2) {σ : Fin 3 → Bool}
    (hsame : d.piece (cornerCell u (Function.update σ sec false)) =
      d.piece (cornerCell u (Function.update σ sec true)))
    (hno1 : ∀ v ∈ partnersOf d (d.piece (cornerCell u (Function.update σ sec true))) true ∪
        partnersOf d (d.piece (cornerCell u (Function.update σ sec true))) false,
      cornerCell u (Function.update σ sec false) ∉ (notchBox d v).toSet)
    (hno2 : ∀ v ∈ partnersOf d (d.piece (cornerCell u (Function.update σ sec true))) true ∪
        partnersOf d (d.piece (cornerCell u (Function.update σ sec true))) false,
      cornerCell u (Function.update σ sec true) ∉ (notchBox d v).toSet)
    (hreg_ne : ∀ A : Finset (Fin 3 → ℤ),
      regimeAt d (d.piece (cornerCell u (Function.update σ sec true)))
        (cornerCell u (Function.update σ sec true) 2) ≠ some (A, sec)) :
    surgeryPiece d (cornerCell u (Function.update σ sec false)) =
      surgeryPiece d (cornerCell u (Function.update σ sec true)) := by
  classical
  set w₁ := cornerCell u (Function.update σ sec false)
  set w₂ := cornerCell u (Function.update σ sec true)
  set R := d.piece w₂
  have hwf : w₁ ∈ R.toSet := hsame ▸ (d.hpiece w₁).2; have hwt : w₂ ∈ R.toSet := (d.hpiece w₂).2
  have hsp1 : surgeryPiece d w₁ = nonNotchPiece d R w₁ hwf := by
    have h1 : ¬ ∃ v ∈ partnersOf d (d.piece w₁) true ∪ partnersOf d (d.piece w₁) false,
        w₁ ∈ (notchBox d v).toSet := by rw [hsame]; rintro ⟨v, hv, hm⟩; exact hno1 v hv hm
    rw [surgeryPiece_of_not_exists_notchBox d h1]
    ext a <;> simp only [nonNotchPiece_lower, nonNotchPiece_upper, hsame]
  have hsp2 : surgeryPiece d w₂ = nonNotchPiece d R w₂ hwt := by
    have h2 : ¬ ∃ v ∈ partnersOf d R true ∪ partnersOf d R false,
        w₂ ∈ (notchBox d v).toSet := by rintro ⟨v, hv, hm⟩; exact hno2 v hv hm
    exact surgeryPiece_of_not_exists_notchBox d h2
  rw [hsp1, hsp2]
  have hz_eq : w₁ 2 = w₂ 2 := by simp [w₁, w₂, Function.update_of_ne hsec2.symm]
  have hpair : ∀ a : Fin 3, slabPair d R w₁ a = slabPair d R w₂ a := fun a ↦ by
    by_cases ha2 : a = 2
    · subst ha2; rw [slabPair_two, slabPair_two, hz_eq]
    · rw [slabPair_of_ne_two d R w₁ ha2, slabPair_of_ne_two d R w₂ ha2, hz_eq]
      cases hreg : regimeAt d R (w₂ 2) with
      | none => rfl
      | some ap =>
        obtain ⟨hp2, sz, hAspec⟩ := regimeAt_spec d hreg
        have hp_ne : ap.2 ≠ sec := fun e ↦ hreg_ne ap.1 (by rwa [← e])
        have hp_eq_oth : ap.2 = otherHoriz sec := by
          rcases fin3_cases_horiz hsec2 ap.2 with h | h | h
          · exact absurd h hp_ne
          · exact h
          · exact absurd h hp2
        have hwp : w₁ ap.2 = w₂ ap.2 := by simp [w₁, w₂, Function.update_of_ne hp_ne]
        dsimp only
        by_cases hap : a = ap.2
        · subst a; rw [cut2DCoord_self, cut2DCoord_self, hwp]
        · rw [cut2DCoord_of_ne d R ap.1 hap, cut2DCoord_of_ne d R ap.1 hap]
          dsimp only
          have ha_sec : a = sec := by
            rcases fin3_cases_horiz hsec2 a with h | h | h
            · exact h
            · exact absurd (h.trans hp_eq_oth.symm) hap
            · exact absurd h ha2
          rw [ha_sec]
          have h1 : w₁ sec = u sec - 1 := by simp [w₁]
          have h2 : w₂ sec = u sec := by simp [w₂]
          rw [h1, h2]
          have hncut : u sec ∉ axisCutsOf d R (ap.1.filter fun v ↦
              (notchBox d v).lower ap.2 ≤ w₂ ap.2 ∧ w₂ ap.2 ≤ (notchBox d v).upper ap.2) sec := by
            intro hu
            obtain ⟨⟨v, hvst, hbd⟩, _⟩ := (mem_axisCutsOf_iff d).mp hu
            obtain ⟨hvA, hvp⟩ := Finset.mem_filter.mp hvst
            have hvP : v ∈ partnersOf d R true ∪ partnersOf d R false := by
              cases sz <;> [exact Finset.mem_union_right _ (hAspec v hvA).1;
                            exact Finset.mem_union_left _ (hAspec v hvA).1]
            have hvz := (hAspec v hvA).2 (hwt 2).1 (hwt 2).2
            have hle := (notchBox d v).le sec
            rcases hbd with hlo | hhi
            · refine hno2 v hvP fun k ↦ ?_
              rcases fin3_cases_horiz hsec2 k with rfl | rfl | rfl
              · simp only [w₂, cornerCell_apply, Function.update_self, ↓reduceIte]; omega
              · exact hp_eq_oth ▸ hvp
              · exact hvz
            · refine hno1 v hvP fun k ↦ ?_
              rcases fin3_cases_horiz hsec2 k with rfl | rfl | rfl
              · simp only [w₁, cornerCell_apply, Function.update_self, Bool.false_eq_true,
                  ↓reduceIte]; omega
              · rw [← hp_eq_oth, hwp]; exact hvp
              · rw [hz_eq]; exact hvz
          refine Prod.ext ?_ ?_
          · convert cutLo_eq_of_not_mem hncut using 2
            ext v; simp only [hwp]
          · convert cutHi_eq_of_not_mem hncut using 2
            ext v; simp only [hwp]
  ext a
  · rw [nonNotchPiece_lower, nonNotchPiece_lower]; exact congr_arg Prod.fst (hpair a)
  · rw [nonNotchPiece_upper, nonNotchPiece_upper]; exact congr_arg Prod.snd (hpair a)

lemma card_image_fixed_z_le_three {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (u : Fin 3 → ℤ) (sz : Bool) {R : GenIntRect 3}
    (hall : ∀ σ : Fin 3 → Bool, σ 2 = sz → d.piece (cornerCell u σ) = R) :
    let S := (Finset.univ.filter fun σ : Fin 3 → Bool ↦ σ 2 = sz).image
      fun σ ↦ surgeryPiece d (cornerCell u σ)
    S.card ≤ 3 ∧
    (S.card = 3 → ∃ σ : Fin 3 → Bool, σ 2 = sz ∧
      ∃ v ∈ partnersOf d R true ∪ partnersOf d R false,
        cornerCell u σ ∈ (notchBox d v).toSet) := by
  classical
  let z : ℤ := if sz then u 2 else u 2 - 1
  have hz_eq : ∀ σ : Fin 3 → Bool, σ 2 = sz → cornerCell u σ 2 = z := fun σ hσ ↦ by
    simp [cornerCell_apply, hσ, z]
  let sec : Fin 3 := if (actBotOf d R z).Nonempty then 0 else 1
  have hsec2 : sec ≠ 2 := by dsimp only [sec]; split_ifs <;> decide
  let p : Fin 3 := otherHoriz sec
  have hp2 : p ≠ 2 := otherHoriz_ne_two sec; have hp_ne_sec : p ≠ sec := otherHoriz_ne_self hsec2
  have hreg_ne : ∀ σ : Fin 3 → Bool, σ 2 = sz → ∀ A : Finset (Fin 3 → ℤ),
      regimeAt d R (cornerCell u σ 2) ≠ some (A, sec) := fun σ hσ A h ↦ by
    rw [hz_eq σ hσ, regimeAt_eq_some_iff] at h
    rcases h with ⟨hB, _, hp⟩ | ⟨_, _, _, hp⟩ <;>
      dsimp only [sec] at hp <;> split_ifs at hp <;> cases hp
  let cell (b_p b_s : Bool) : Fin 3 → Bool := fun c ↦
    if c = p then b_p else if c = sec then b_s else sz
  have hcell2 : ∀ b_p b_s, cell b_p b_s 2 = sz := fun _ _ ↦ by simp [cell, hp2.symm, hsec2.symm]
  let Sf : Finset (GenIntRect 3) := {surgeryPiece d (cornerCell u (cell false false)),
    surgeryPiece d (cornerCell u (cell false true))}
  let St : Finset (GenIntRect 3) := {surgeryPiece d (cornerCell u (cell true false)),
    surgeryPiece d (cornerCell u (cell true true))}
  have hSunion : ((Finset.univ.filter fun σ : Fin 3 → Bool ↦ σ 2 = sz).image
      fun σ ↦ surgeryPiece d (cornerCell u σ)) = Sf ∪ St := by
    ext Q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Sf, St, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨σ, hσ2, rfl⟩
      have hce : σ = cell (σ p) (σ sec) := funext fun c ↦ by
        rcases fin3_cases_horiz hsec2 c with rfl | rfl | rfl
        · simp [cell, hp_ne_sec.symm]
        · simp [cell, p]
        · simp [cell, hp2.symm, hsec2.symm, hσ2]
      rw [hce]; cases σ p <;> cases σ sec <;> simp
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> exact ⟨_, hcell2 _ _, rfl⟩
  have hslice : ∀ b_p : Bool,
      surgeryPiece d (cornerCell u (cell b_p false)) ≠
        surgeryPiece d (cornerCell u (cell b_p true)) →
      ∃ v ∈ partnersOf d R true ∪ partnersOf d R false,
        (cornerCell u (cell b_p false) ∈ (notchBox d v).toSet ∨
          cornerCell u (cell b_p true) ∈ (notchBox d v).toSet) ∧
        (∃ s : Bool, u sec = v sec + if s then (d.trDelta v : ℤ) else -(d.trDelta v : ℤ)) ∧
        notchBox d v ∈ ({surgeryPiece d (cornerCell u (cell b_p false)),
          surgeryPiece d (cornerCell u (cell b_p true))} : Finset (GenIntRect 3)) := by
    intro b_p hne
    have hupd_f : Function.update (cell b_p true) sec false = cell b_p false := funext fun c ↦ by
      by_cases hc : c = sec
      · rw [hc]; simp [cell, hp_ne_sec.symm]
      · simp [cell, hc]
    have hupd_t : Function.update (cell b_p true) sec true = cell b_p true := by
      simp [cell, hp_ne_sec.symm]
    have hex : ∃ v ∈ partnersOf d R true ∪ partnersOf d R false,
        cornerCell u (cell b_p false) ∈ (notchBox d v).toSet ∨
          cornerCell u (cell b_p true) ∈ (notchBox d v).toSet := by
      by_contra hno; push Not at hno; apply hne
      have h1 := surgeryPiece_eq_of_not_in_notch_sec d hsec2 (σ := cell b_p true)
        (by rw [hupd_f, hupd_t, hall _ (hcell2 _ _), hall _ (hcell2 _ _)])
        (by rw [hupd_f, hupd_t, hall _ (hcell2 _ _)]; exact fun v hv ↦ (hno v hv).1)
        (by rw [hupd_t, hall _ (hcell2 _ _)]; exact fun v hv ↦ (hno v hv).2)
        (by rw [hupd_t, hall _ (hcell2 _ _)]; exact hreg_ne _ (hcell2 _ _))
      rwa [hupd_f, hupd_t] at h1
    obtain ⟨v, hv, hm⟩ := hex
    have htr : d.isTr v := (Finset.mem_union.mp hv).elim (fun h ↦ ((mem_partnersOf_iff d).mp h).1)
      (fun h ↦ ((mem_partnersOf_iff d).mp h).1)
    have hnot_both : ¬ (cornerCell u (cell b_p false) ∈ (notchBox d v).toSet ∧
        cornerCell u (cell b_p true) ∈ (notchBox d v).toSet) := fun ⟨h1, h2⟩ ↦
      hne ((surgeryPiece_eq_notchBox d htr h1).trans (surgeryPiece_eq_notchBox d htr h2).symm)
    have hint : R.lower sec < u sec ∧ u sec ≤ R.upper sec := by
      have h1 := (hall _ (hcell2 b_p false) ▸ (d.hpiece _).2) sec
      have h2 := (hall _ (hcell2 b_p true) ▸ (d.hpiece _).2) sec
      simp only [cornerCell_apply, cell, hp_ne_sec.symm, ↓reduceIte, Bool.false_eq_true] at h1 h2
      omega
    have hbd : u sec = (notchBox d v).lower sec ∨ u sec = (notchBox d v).upper sec + 1 := by
      have hsame_other : ∀ a : Fin 3, a ≠ sec →
          cornerCell u (cell b_p false) a = cornerCell u (cell b_p true) a := fun a ha ↦ by
        simp [cornerCell_apply, cell, ha]
      rcases hm with h1 | h2
      · have hnot2 : ¬ ((notchBox d v).lower sec ≤ u sec ∧ u sec ≤ (notchBox d v).upper sec) :=
          fun hc ↦ hnot_both ⟨h1, fun a ↦ by
            by_cases ha : a = sec
            · rw [ha]; simpa [cornerCell_apply, cell, hp_ne_sec.symm] using hc
            · rw [← hsame_other a ha]; exact h1 a⟩
        have hc1 := h1 sec
        simp only [cornerCell_apply, cell, hp_ne_sec.symm, Bool.false_eq_true, ↓reduceIte] at hc1
        right; omega
      · have hnot1 : ¬ ((notchBox d v).lower sec ≤ u sec - 1 ∧
            u sec - 1 ≤ (notchBox d v).upper sec) := fun hc ↦ hnot_both ⟨fun a ↦ by
            by_cases ha : a = sec
            · rw [ha]; simpa [cornerCell_apply, cell, hp_ne_sec.symm] using hc
            · rw [hsame_other a ha]; exact h2 a, h2⟩
        have hc2 := h2 sec; simp only [cornerCell_apply, cell, hp_ne_sec.symm, ↓reduceIte] at hc2
        left; omega
    obtain ⟨s, hs⟩ := (Finset.mem_union.mp hv).elim
      (fun h ↦ notchBox_interior_bd_eq d h sec hbd hint)
      (fun h ↦ notchBox_interior_bd_eq d h sec hbd hint)
    refine ⟨v, hv, hm, ⟨s, hs⟩, ?_⟩
    rcases hm with h1 | h2
    · rw [← surgeryPiece_eq_notchBox d htr h1]; exact Finset.mem_insert_self _ _
    · rw [← surgeryPiece_eq_notchBox d htr h2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [hSunion]
  by_cases hf : surgeryPiece d (cornerCell u (cell false false)) =
      surgeryPiece d (cornerCell u (cell false true))
  · have hSfc : Sf.card ≤ 1 := by simp [Sf, hf]
    have hStc : St.card ≤ 2 := Finset.card_le_two
    refine ⟨(Finset.card_union_le Sf St).trans (by omega), fun h3 ↦ ?_⟩
    have hne_t : surgeryPiece d (cornerCell u (cell true false)) ≠
        surgeryPiece d (cornerCell u (cell true true)) := by
      intro ht; have : St.card ≤ 1 := by simp [St, ht]
      have := (Finset.card_union_le Sf St).trans (by omega : Sf.card + St.card ≤ 2); omega
    obtain ⟨v, hv, hm, _, _⟩ := hslice true hne_t
    exact hm.elim (fun h1 ↦ ⟨cell true false, hcell2 _ _, v, hv, h1⟩)
      (fun h2 ↦ ⟨cell true true, hcell2 _ _, v, hv, h2⟩)
  · by_cases ht : surgeryPiece d (cornerCell u (cell true false)) =
        surgeryPiece d (cornerCell u (cell true true))
    · have hSfc : Sf.card ≤ 2 := Finset.card_le_two
      have hStc : St.card ≤ 1 := by simp [St, ht]
      refine ⟨(Finset.card_union_le Sf St).trans (by omega), fun _ ↦ ?_⟩
      obtain ⟨v, hv, hm, _, _⟩ := hslice false hf
      exact hm.elim (fun h1 ↦ ⟨cell false false, hcell2 _ _, v, hv, h1⟩)
        (fun h2 ↦ ⟨cell false true, hcell2 _ _, v, hv, h2⟩)
    · obtain ⟨v₁, hv₁, hm₁, ⟨s₁, hs₁⟩, hmem₁⟩ := hslice false hf
      obtain ⟨v₂, hv₂, _, ⟨s₂, hs₂⟩, hmem₂⟩ := hslice true ht
      have hv_eq : v₁ = v₂ := by
        rcases Finset.mem_union.mp hv₁ with h1 | h1 <;>
          rcases Finset.mem_union.mp hv₂ with h2 | h2 <;>
          exact unique_partner_cutAt d u sec (σ₁ := cell false false) (σ₂ := cell true false)
            (by rwa [hall _ (hcell2 _ _)]) (by rwa [hall _ (hcell2 _ _)]) hs₁ hs₂
      subst hv_eq
      have hinter : 1 ≤ (Sf ∩ St).card :=
        Finset.one_le_card.mpr ⟨notchBox d v₁, Finset.mem_inter.mpr ⟨hmem₁, hmem₂⟩⟩
      have hcard := Finset.card_union_add_card_inter Sf St
      have hSfc : Sf.card ≤ 2 := Finset.card_le_two
      have hStc : St.card ≤ 2 := Finset.card_le_two
      refine ⟨by omega, fun _ ↦ ?_⟩
      exact hm₁.elim (fun h1 ↦ ⟨cell false false, hcell2 _ _, v₁, hv₁, h1⟩)
        (fun h2 ↦ ⟨cell false true, hcell2 _ _, v₁, hv₁, h2⟩)

lemma card_imOf_le_pow {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (u : Fin 3 → ℤ) (R : GenIntRect 3) (S : Finset (Fin 3))
    (hnc : ∀ c : Fin 3, c ∉ S → ¬ HasCutAt d R u c) :
    (by classical exact ((Finset.univ.filter fun σ : Fin 3 → Bool ↦
      d.piece (cornerCell u σ) = R).image fun σ ↦ surgeryPiece d (cornerCell u σ)).card) ≤
      2 ^ S.card := by
  classical
  have hstep : ∀ (c : Fin 3), c ∉ S → ∀ σ₁ σ₂ : Fin 3 → Bool,
      d.piece (cornerCell u σ₁) = R → d.piece (cornerCell u σ₂) = R →
      (∀ a : Fin 3, a ≠ c → σ₁ a = σ₂ a) →
      surgeryPiece d (cornerCell u σ₁) = surgeryPiece d (cornerCell u σ₂) := by
    intro c hc σ₁ σ₂ h1 h2 hoth
    by_cases heq : σ₁ c = σ₂ c
    · rw [show σ₁ = σ₂ from funext fun a ↦ if ha : a = c then ha ▸ heq else hoth a ha]
    · have hf : Function.update σ₁ c false = if σ₁ c then σ₂ else σ₁ := funext fun a ↦ by
        by_cases ha : a = c
        · rw [ha]; cases h : σ₁ c <;> cases h' : σ₂ c <;> simp_all
        · simp only [Function.update_of_ne ha]; split_ifs <;> [exact hoth a ha; rfl]
      have ht : Function.update σ₁ c true = if σ₁ c then σ₁ else σ₂ := funext fun a ↦ by
        by_cases ha : a = c
        · rw [ha]; cases h : σ₁ c <;> cases h' : σ₂ c <;> simp_all
        · simp only [Function.update_of_ne ha]; split_ifs <;> [rfl; exact hoth a ha]
      have hsame : d.piece (cornerCell u (Function.update σ₁ c false)) =
          d.piece (cornerCell u (Function.update σ₁ c true)) := by
        rw [hf, ht]; split_ifs <;> simp [h1, h2]
      have hR' : d.piece (cornerCell u (Function.update σ₁ c true)) = R := by
        rw [ht]; split_ifs <;> assumption
      have hsp := surgeryPiece_eq_of_not_hasCutAt d hsame (hR'.symm ▸ hnc c hc)
      rw [hf, ht] at hsp; split_ifs at hsp <;> [exact hsp.symm; exact hsp]
  have heq_on : ∀ σ₁ σ₂ : Fin 3 → Bool, d.piece (cornerCell u σ₁) = R →
      d.piece (cornerCell u σ₂) = R → (∀ c ∈ S, σ₁ c = σ₂ c) →
      surgeryPiece d (cornerCell u σ₁) = surgeryPiece d (cornerCell u σ₂) := by
    intro σ₁ σ₂ h1 h2 hag
    have hR_in : R ∈ d.P := h1 ▸ (d.hpiece _).1
    have hmid : ∀ τ : Fin 3 → Bool, (∀ c, τ c = σ₁ c ∨ τ c = σ₂ c) →
        d.piece (cornerCell u τ) = R := fun τ hτ ↦ d.piece_eq_of_mem hR_in fun c ↦ by
      rcases hτ c with h | h
      · have h1c := (h1 ▸ (d.hpiece _).2) c; simpa only [cornerCell_apply, h] using h1c
      · have h2c := (h2 ▸ (d.hpiece _).2) c; simpa only [cornerCell_apply, h] using h2c
    let τ₁ : Fin 3 → Bool := fun c ↦ if c = 0 then σ₂ 0 else σ₁ c
    let τ₂ : Fin 3 → Bool := fun c ↦ if c = 2 then σ₁ 2 else σ₂ c
    have hτ₁ : d.piece (cornerCell u τ₁) = R :=
      hmid τ₁ fun c ↦ by
        dsimp only [τ₁]; split_ifs with hc <;> [exact Or.inr (hc ▸ rfl); exact Or.inl rfl]
    have hτ₂ : d.piece (cornerCell u τ₂) = R :=
      hmid τ₂ fun c ↦ by
        dsimp only [τ₂]; split_ifs with hc <;> [exact Or.inl (hc ▸ rfl); exact Or.inr rfl]
    have hs1 : surgeryPiece d (cornerCell u σ₁) = surgeryPiece d (cornerCell u τ₁) := by
      by_cases h0 : (0 : Fin 3) ∈ S
      · congr 2; ext c; dsimp [τ₁]; split_ifs with hc <;> [rw [hc, hag 0 h0]; rfl]
      · exact hstep 0 h0 σ₁ τ₁ h1 hτ₁ fun a ha ↦ by simp [τ₁, ha]
    have hs2 : surgeryPiece d (cornerCell u τ₁) = surgeryPiece d (cornerCell u τ₂) := by
      by_cases h1S : (1 : Fin 3) ∈ S
      · congr 2; ext c; fin_cases c
        · simp [τ₁, τ₂]
        · simp [τ₁, τ₂, hag 1 h1S]
        · simp [τ₁, τ₂]
      · exact hstep 1 h1S τ₁ τ₂ hτ₁ hτ₂ fun a ha ↦ by fin_cases a <;> simp_all [τ₁, τ₂]
    have hs3 : surgeryPiece d (cornerCell u τ₂) = surgeryPiece d (cornerCell u σ₂) := by
      by_cases h2S : (2 : Fin 3) ∈ S
      · congr 2; ext c; dsimp [τ₂]; split_ifs with hc <;> [rw [hc, hag 2 h2S]; rfl]
      · exact hstep 2 h2S τ₂ σ₂ hτ₂ h2 fun a ha ↦ by simp [τ₂, ha]
    exact (hs1.trans hs2).trans hs3
  let F := Finset.univ.filter fun σ : Fin 3 → Bool ↦ d.piece (cornerCell u σ) = R
  let proj : (Fin 3 → Bool) → (S → Bool) := fun σ c ↦ σ c.1
  calc (F.image fun σ ↦ surgeryPiece d (cornerCell u σ)).card
      ≤ (F.image proj).card := Finset.card_le_card_of_injOn
        (fun Q ↦ if h : ∃ σ ∈ F, surgeryPiece d (cornerCell u σ) = Q then proj h.choose else
          fun _ ↦ false)
        (fun Q hQ ↦ by
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hQ
          have hex : ∃ σ' ∈ F, surgeryPiece d (cornerCell u σ') = surgeryPiece d (cornerCell u σ) :=
            ⟨σ, hσ, rfl⟩
          simp only [Finset.mem_coe, hex, ↓reduceDIte]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hex.choose_spec.1))
        (fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ by
          obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
          obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
          have hex1 : ∃ σ' ∈ F, surgeryPiece d (cornerCell u σ') =
              surgeryPiece d (cornerCell u σ₁) := ⟨σ₁, hσ₁, rfl⟩
          have hex2 : ∃ σ' ∈ F, surgeryPiece d (cornerCell u σ') =
              surgeryPiece d (cornerCell u σ₂) := ⟨σ₂, hσ₂, rfl⟩
          simp only [hex1, hex2, ↓reduceDIte] at heq
          rw [← hex1.choose_spec.2, ← hex2.choose_spec.2]
          exact heq_on hex1.choose hex2.choose (Finset.mem_filter.mp hex1.choose_spec.1).2
            (Finset.mem_filter.mp hex2.choose_spec.1).2 fun c hc ↦ congr_fun heq ⟨c, hc⟩)
    _ ≤ (Finset.univ : Finset (S → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ S.card := by simp [Fintype.card_bool]

lemma card_of_isTr {B D_max : ℕ} (d : OrbitSurgeryData B D_max) {u : Fin 3 → ℤ}
    (htr : d.isTr u) :
    (by classical exact (Finset.univ.image fun σ : Fin 3 → Bool ↦
      surgeryPiece d (cornerCell u σ)).card) ≤ 5 := by
  classical
  have hc1 : d.trAxis u ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom u htr).1
  have h12 := (otherHoriz_ne_self hc1).symm; have h23 := otherHoriz_ne_two (d.trAxis u)
  have hδ := (d.delta_bounds u htr).1
  let A := Finset.univ.filter fun σ : Fin 3 → Bool ↦ σ (otherHoriz (d.trAxis u)) = d.trSide u
  let Bc := Finset.univ.filter fun σ : Fin 3 → Bool ↦ σ (otherHoriz (d.trAxis u)) ≠ d.trSide u
  have hsub : (Finset.univ.image fun σ : Fin 3 → Bool ↦ surgeryPiece d (cornerCell u σ)) ⊆
      insert (notchBox d u) (Bc.image fun σ ↦ surgeryPiece d (cornerCell u σ)) := by
    intro Q hQ; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hQ
    by_cases hσ : σ (otherHoriz (d.trAxis u)) = d.trSide u
    · have hmem : cornerCell u σ ∈ (notchBox d u).toSet := fun c ↦ by
        rw [notchBox_lower_of_isTr d htr, notchBox_upper_of_isTr d htr]
        rcases fin3_cases_horiz hc1 c with rfl | rfl | rfl
        · simp only [↓reduceIte, cornerCell_apply]; cases σ (d.trAxis u) <;> simp <;> omega
        · simp only [h12.symm, h23, ↓reduceIte, cornerCell_apply, hσ]
          cases d.trSide u <;> simp <;> omega
        · simp only [hc1.symm, ↓reduceIte, cornerCell_apply]; cases σ 2 <;> simp <;> omega
      rw [surgeryPiece_eq_notchBox d htr hmem]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, rfl⟩)
  have hBc : Bc.card ≤ 4 := by
    have hdisj : Disjoint A Bc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hA_eq : A.card = Bc.card := Finset.card_bij
      (fun σ _ ↦ Function.update σ (otherHoriz (d.trAxis u)) (!d.trSide u))
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ funext fun c ↦ by
        by_cases hc : c = otherHoriz (d.trAxis u)
        · rw [hc, (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
        · simpa [Function.update_of_ne hc] using congr_fun heq c)
      (fun τ hτ ↦ ⟨Function.update τ (otherHoriz (d.trAxis u)) (d.trSide u),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, funext fun c ↦ by
          by_cases hc : c = otherHoriz (d.trAxis u)
          · rw [hc]; have := (Finset.mem_filter.mp hτ).2
            cases h1 : τ (otherHoriz (d.trAxis u)) <;> cases h2 : d.trSide u <;> simp_all
          · simp [Function.update_of_ne hc]⟩)
    have hun : (A ∪ Bc).card ≤ 8 := (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
    rw [Finset.card_union_of_disjoint hdisj, hA_eq] at hun; omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by
    have := Finset.card_image_le (f := fun σ ↦ surgeryPiece d (cornerCell u σ)) (s := Bc)
    omega))

lemma unique_z_cut_box {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {u : Fin 3 → ℤ} {σ₁ σ₂ : Fin 3 → Bool}
    (hc1 : HasCutAt d (d.piece (cornerCell u σ₁)) u 2)
    (hc2 : HasCutAt d (d.piece (cornerCell u σ₂)) u 2) :
    d.piece (cornerCell u σ₁) = d.piece (cornerCell u σ₂) := by
  classical
  rw [hasCutAt_iff] at hc1 hc2
  rcases hc1 with ⟨_, _, v₁, hv₁, s₁, hu1⟩
  rcases hc2 with ⟨_, _, v₂, hv₂, s₂, hu2⟩
  obtain ⟨sz₁, hvp1⟩ : ∃ sz₁, v₁ ∈ partnersOf d (d.piece (cornerCell u σ₁)) sz₁ :=
    (Finset.mem_union.mp hv₁).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  obtain ⟨sz₂, hvp2⟩ : ∃ sz₂, v₂ ∈ partnersOf d (d.piece (cornerCell u σ₂)) sz₂ :=
    (Finset.mem_union.mp hv₂).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  have hveq := unique_partner_cutAt d u 2 hvp1 hvp2 hu1 hu2
  subst hveq
  obtain ⟨htr, hp1⟩ := (mem_partnersOf_iff d).mp hvp1
  obtain ⟨_, hp2⟩ := (mem_partnersOf_iff d).mp hvp2
  have hps1 := (partner_spec d htr sz₁).2.1; rw [hp1] at hps1
  have hps2 := (partner_spec d htr sz₂).2.1; rw [hp2] at hps2
  have hδ := (d.delta_bounds v₁ htr).1
  have hsz_eq : sz₁ = sz₂ := by
    cases s₁ <;> cases s₂ <;> cases sz₁ <;> cases sz₂ <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hu1 hu2 hps1 hps2 <;> first | rfl | omega
  rw [← hp1, ← hp2, hsz_eq]

end OrbitSurgeryCases

end Papers.arxiv_2603_04693
