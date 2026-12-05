module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Nordic32Cert2
public import Papers.arxiv_2601_19775.Nordic32Cert3
public import Papers.arxiv_2601_19775.Nordic32Cert4
public import Papers.arxiv_2601_19775.Nordic32Cert5

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Full Verification of Table 1 and Figure 2 for the Nordic32 Power Grid

Completes the exact verification of Table 1 and Figure 2 (`nordic32Graph` on `Fin 60`) from
Bjorkman–English–Koch (`arXiv:2601.19775v1`):

- `nordic32_powerDomMaxObs_one_le`: verified single-`.r1` certificate for `k = 1` (`≤ 10`).
- `nordic32_powerDomMaxObs_{six,seven,eight,nine,ten}_le`: elementary 11-disjoint-fort
  upper bounds for `k ∈ {6, 7, 8, 9, 10}` (`≤ 47, 50, 53, 56, 58`).
- `nordic32_powerDomMaxObs_eq`: exact `nordic32Graph.powerDomMaxObs k =
  nordic32TableObs k` for every `0 ≤ k ≤ 11`.
- `nordic32_isBetaBest_{zero,one,four,six,nine,eleven}` and
  `nordic32_minC_eq_{zero,one,four,six,nine,eleven}`: global `β`-best optimality of every
  tabulated representative set and the exact piecewise linear formula for `minC nordic32Graph β`
  across `[0, ∞)`.
- `nordic32_isUsefulSize_iff`: exact classification `IsUsefulSize nordic32Graph k ↔ k ∈ {0, 1, 4,
  6, 9, 11}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. Certified Upper Bound for `k = 1` -/

private def c_k1 : Cert :=
  .r1 [123, 447]
    [([387, 1035], 8388608), ([1026, 613], 16777216), ([1003, 712], 33554432),
      ([123, 479], 201326592), ([1003, 523], 268435456), ([316, 526], 17592722915328),
      ([468, 832], 1073741824), ([177, 926], 2147483648), ([468, 621], 4294967296),
      ([367, 34], 8589934592), ([367, 579], 17179869184), ([1003, 407], 34359738368),
      ([177, 703], 68719476736), ([316, 621], 137438953472), ([177, 479], 274877906944),
      ([382, 1073, 107], 549755813888), ([316, 537], 1099511627776), ([123, 488], 2199023255552),
      ([123, 584], 13194139533312), ([475, 543], 35184372088832), ([475, 700], 70368744177664),
      ([345, 645], 140737488355328), ([177, 1027], 281474976710656), ([468, 488], 562949953421312),
      ([123, 1048], 1125899906842624), ([123, 1039], 2251799813685248),
      ([1011, 712], 4503599627370496), ([468, 291], 9007199254740992),
      ([316, 619], 18014398509481984), ([177, 576], 36028797018963968),
      ([470, 713], 72057594037927936), ([479, 1088], 288230376151711744),
      ([479, 740], 576460752303423488)]

private lemma b_k1 : CoreObsBound 50 1 0 nordic32CoreMask :=
  coreObsBound_of_checkCert nordic32FortMap_valid (c := c_k1) (by decide) (by decide)

/-- Upper bound `nordic32Graph.powerDomMaxObs 1 ≤ 10`. -/
theorem nordic32_powerDomMaxObs_one_le :
    nordic32Graph.powerDomMaxObs 1 ≤ 10 :=
  maxObs_le_of_coreObsBound (by decide) b_k1

/-! ### 2. Elementary 11-Disjoint-Fort Upper Bounds for `6 ≤ k ≤ 10` -/

private def disjoint11Entry : Fin 11 → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (196608, 288230376151908352,
      0, 0, 0, 79228162514264337593543950336, 2)
  | 1 => (1572864, 8591507456,
      1, 68719476736, 0, 0, 2)
  | 2 => (34359738392, 562984313159704,
      0, 1152921504606846976, 324518553658426726783156020576256, 0, 3)
  | 3 => (274726912, 18014398784208896,
      79228162514264337593560731648, 0, 0, 281474976710656, 3)
  | 4 => (1099511636992, 1237487461376,
      324518553658426726783156020576256, 19342813113834066795298816, 1, 0, 3)
  | 5 => (281474976710914, 281543712964866,
      281474976710656, 4722366482869645213696, 79228162514264337593543950336, 0, 3)
  | 6 => (67111040, 2199224584320,
      19347535480316936440512512, 0, 4096, 0, 3)
  | 7 => (2147749888, 36028803461681152,
      0, 16781312, 0, 1152921504606846976, 3)
  | 8 => (8389125, 576460769491681797,
      68719476736, 281474976710656, 0, 324518553658426726783156020576256, 4)
  | 9 => (144115189149646848, 216172783187574784,
      0, 1, 0, 19347535480316936440512512, 4)
  | 10 => (3377699754082400, 16888498636193888,
      1152921504606846976, 0, 0, 68736258049, 5)

private lemma disjoint11_entry_check :
    (List.finRange 11).all (fun i ↦
      let (f, fc, p2, p3, p4, p5, sz) := disjoint11Entry i
      isFortEntry f fc p2 p3 p4 p5 && (pop60 f == sz)) = true := by
  decide

private lemma disjoint11_disj_check :
    ∀ i j : Fin 11, i ≠ j →
      Nat.land (disjoint11Entry i).2.1 (disjoint11Entry j).2.1 = 0 := by
  decide

private lemma disjoint11_mono :
    ∀ i j : Fin 11, i ≤ j →
      (disjoint11Entry i).2.2.2.2.2.2 ≤ (disjoint11Entry j).2.2.2.2.2.2 := by
  decide

private lemma coe_maskToFinset' (m : ℕ) :
    (maskToFinset m : Set (Fin 60)) = maskToSet m := by
  ext x; simp [maskToFinset, mem_maskToSet]

private lemma disjoint11_fort_spec (i : Fin 11) :
    nordic32Graph.IsFort (maskToSet (disjoint11Entry i).1) ∧
    nordic32Graph.fortClosure (maskToSet (disjoint11Entry i).1) =
      maskToSet (disjoint11Entry i).2.1 ∧
    (maskToFinset (disjoint11Entry i).1).card = (disjoint11Entry i).2.2.2.2.2.2 := by
  have hchk := List.all_eq_true.mp disjoint11_entry_check i (List.mem_finRange i)
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  have hs := isFortEntry_sound hchk.1
  have hcard : (maskToFinset (disjoint11Entry i).1).card = (disjoint11Entry i).2.2.2.2.2.2 := by
    rw [← Set.ncard_coe_finset, coe_maskToFinset', ncard_maskToSet_eq_pop60, hchk.2]
  exact ⟨hs.2.2.1, hs.2.2.2.1, hcard⟩

private lemma sum_prefix_le_of_mono {n : ℕ} {f : Fin n → ℕ}
    (hf : ∀ i j : Fin n, i ≤ j → f i ≤ f j) (s : Finset (Fin n)) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < s.card), f i ≤ ∑ i ∈ s, f i := by
  let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < s.card
  have hAcard : A.card = s.card := by
    have hlt : ∀ m ≤ n, (Finset.univ.filter fun j : Fin n ↦ j.val < m).card = m := by
      intro m hm
      have himg : Finset.univ.filter (fun j : Fin n ↦ j.val < m) =
          (Finset.range m).attach.map
            ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hm⟩,
             fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨a, ha, hae⟩ ↦ by cases hae; exact ha⟩
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact hlt s.card (by simpa using s.card_le_univ)
  by_cases hsn : s.card < n
  · let C := f ⟨s.card, hsn⟩
    have hdiff_card : (A \ s).card = (s \ A).card := by
      have h1 : (A \ s).card + (A ∩ s).card = A.card := Finset.card_sdiff_add_card_inter A s
      have h2 : (s \ A).card + (s ∩ A).card = s.card := Finset.card_sdiff_add_card_inter s A
      rw [Finset.inter_comm s A] at h2
      omega
    have hleft : ∑ a ∈ A \ s, f a ≤ (A \ s).card * C := by
      calc ∑ a ∈ A \ s, f a ≤ ∑ _ ∈ A \ s, C := by
            refine Finset.sum_le_sum fun a ha ↦ hf a ⟨s.card, hsn⟩ ?_
            have haA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
            exact Nat.le_of_lt haA
        _ = (A \ s).card * C := by rw [Finset.sum_const, smul_eq_mul]
    have hright : (s \ A).card * C ≤ ∑ b ∈ s \ A, f b := by
      calc (s \ A).card * C = ∑ _ ∈ s \ A, C := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ s \ A, f b := by
            refine Finset.sum_le_sum fun b hb ↦ hf ⟨s.card, hsn⟩ b ?_
            have hbA := (Finset.mem_sdiff.mp hb).2
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hbA
            exact hbA
    have hsplit : ∀ X Y : Finset (Fin n),
        ∑ i ∈ X, f i = (∑ i ∈ X \ Y, f i) + ∑ i ∈ X ∩ Y, f i := fun X Y ↦ by
      have h := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := X) (s₂ := Y))
      rw [Finset.sdiff_inter_self_left] at h
      exact h.symm
    have hs2 := hsplit s A
    rw [Finset.inter_comm s A] at hs2
    change ∑ i ∈ A, f i ≤ ∑ i ∈ s, f i
    calc ∑ i ∈ A, f i = (∑ i ∈ A \ s, f i) + ∑ i ∈ A ∩ s, f i := hsplit A s
      _ ≤ (A \ s).card * C + ∑ i ∈ A ∩ s, f i := Nat.add_le_add_right hleft _
      _ = (s \ A).card * C + ∑ i ∈ A ∩ s, f i := by rw [hdiff_card]
      _ ≤ (∑ i ∈ s \ A, f i) + ∑ i ∈ A ∩ s, f i := Nat.add_le_add_right hright _
      _ = ∑ i ∈ s, f i := hs2.symm
  · have hle_univ : s.card ≤ n := by simpa [Fintype.card_fin] using s.card_le_univ
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by
      rw [Fintype.card_fin]; omega)
    subst huniv
    have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hAcard)
    change ∑ i ∈ A, f i ≤ ∑ i ∈ Finset.univ, f i
    rw [hAuniv]

private lemma disjoint11_compl_bound (k : ℕ) (hk : k ≤ 11) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin 11 ↦ j.val < 11 - k),
        (disjoint11Entry i).2.2.2.2.2.2 ≤
      60 - nordic32Graph.powerDomMaxObs k := by
  set pref := ∑ i ∈ Finset.univ.filter (fun j : Fin 11 ↦ j.val < 11 - k),
    (disjoint11Entry i).2.2.2.2.2.2
  have hpref_le : pref ≤ 60 := by
    calc pref ≤ ∑ i : Fin 11, (disjoint11Entry i).2.2.2.2.2.2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ ≤ 60 := by decide
  have hobs := nordic32_maxObs_le_of_core (k := k) (need := pref) hpref_le fun S _ hScard ↦ ?_
  · have h60 : nordic32Graph.powerDomMaxObs k ≤ 60 := by
      simpa using nordic32Graph.powerDomMaxObs_le_natCard k
    omega
  · let F : Fin 11 → Finset (Fin 60) := fun i ↦ maskToFinset (disjoint11Entry i).1
    let FC : Fin 11 → Finset (Fin 60) := fun i ↦ maskToFinset (disjoint11Entry i).2.1
    have hF_sub_FC : ∀ i : Fin 11, (F i : Set (Fin 60)) ⊆ (FC i : Set (Fin 60)) := fun i ↦ by
      rw [coe_maskToFinset', coe_maskToFinset', ← (disjoint11_fort_spec i).2.1]
      exact nordic32Graph.subset_fortClosure _
    have hFC_disj : ∀ i j : Fin 11, i ≠ j → Disjoint (FC i) (FC j) := fun i j hij ↦ by
      rw [← Finset.disjoint_coe, coe_maskToFinset', coe_maskToFinset']
      exact disjoint_maskToSet_of_land_eq_zero (disjoint11_disj_check i j hij)
    have hF_disj : ∀ i j : Fin 11, i ≠ j → Disjoint (F i) (F j) := fun i j hij ↦ by
      rw [← Finset.disjoint_coe]
      exact (hFC_disj i j hij |> Finset.disjoint_coe.mpr).mono (hF_sub_FC i) (hF_sub_FC j)
    let hit : Finset (Fin 11) := Finset.univ.filter fun i ↦ ¬ Disjoint S (FC i)
    have hhit_card : hit.card ≤ k := by
      have hex : ∀ i : Fin 11, ∃ x : Fin 60, i ∈ hit → x ∈ S ∧ x ∈ FC i := fun i ↦ by
        by_cases hi : i ∈ hit
        · have hnd := (Finset.mem_filter.mp hi).2
          rw [Finset.not_disjoint_iff] at hnd
          exact hnd.imp fun _ hx _ ↦ hx
        · exact ⟨0, fun h ↦ absurd h hi⟩
      choose g hg using hex
      have hcard_map : hit.card ≤ S.card := by
        refine Finset.card_le_card_of_injOn g (fun i hi ↦ (hg i hi).1) ?_
        intro i hi j hj hij
        by_contra hne
        exact Finset.disjoint_left.mp (hFC_disj i j hne) (hg i hi).2 (hij ▸ (hg j hj).2)
      exact hcard_map.trans hScard
    let miss : Finset (Fin 11) := Finset.univ \ hit
    have hmiss_card : 11 - k ≤ miss.card := by
      have hsum : (Finset.univ \ hit).card + (Finset.univ ∩ hit).card = 11 := by
        simpa [Finset.card_fin] using
          Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 11)) hit
      have hmiss_eq : miss = Finset.univ \ hit := rfl
      rw [Finset.univ_inter, ← hmiss_eq] at hsum
      omega
    have hunion_sub : (miss.biUnion F : Set (Fin 60)) ⊆
        (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ := by
      intro v hv
      simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop] at hv
      obtain ⟨i, hi, hvi⟩ := hv
      have hi' : Disjoint S (FC i) := by
        by_contra hnd
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩)
      have hdisj_fc : Disjoint (S : Set (Fin 60))
          (nordic32Graph.fortClosure (maskToSet (disjoint11Entry i).1)) := by
        rw [(disjoint11_fort_spec i).2.1, ← coe_maskToFinset']
        exact Finset.disjoint_coe.mpr hi'
      have hsub := powerDomClosure_subset_compl_of_disjoint_fortClosure
        (disjoint11_fort_spec i).1 hdisj_fc
      have hvm : v ∈ maskToSet (disjoint11Entry i).1 := by
        rw [← coe_maskToFinset']; exact hvi
      exact fun hvobs ↦ hsub hvobs hvm
    have hbi_card : (miss.biUnion F).card = ∑ i ∈ miss, (disjoint11Entry i).2.2.2.2.2.2 := by
      rw [Finset.card_biUnion fun i _ j _ hij ↦ hF_disj i j hij]
      exact Finset.sum_congr rfl fun i _ ↦ (disjoint11_fort_spec i).2.2
    have hpref_sub : Finset.univ.filter (fun j : Fin 11 ↦ j.val < 11 - k) ⊆
        Finset.univ.filter (fun j : Fin 11 ↦ j.val < miss.card) := fun j hj ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hmiss_card⟩
    have hsum_le : pref ≤ ∑ i ∈ miss, (disjoint11Entry i).2.2.2.2.2.2 :=
      (Finset.sum_le_sum_of_subset hpref_sub).trans
        (sum_prefix_le_of_mono disjoint11_mono miss)
    calc pref ≤ (miss.biUnion F).card := by omega
      _ = (miss.biUnion F : Set (Fin 60)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard :=
          Set.ncard_le_ncard hunion_sub (Set.toFinite _)

/-- Upper bound `nordic32Graph.powerDomMaxObs 6 ≤ 47`. -/
theorem nordic32_powerDomMaxObs_six_le :
    nordic32Graph.powerDomMaxObs 6 ≤ 47 := by
  have h := disjoint11_compl_bound 6 (by decide)
  have hsum : ∑ i ∈ Finset.univ.filter (fun j : Fin 11 ↦ j.val < 11 - 6),
      (disjoint11Entry i).2.2.2.2.2.2 = 13 := by decide
  omega

/-- Upper bound `nordic32Graph.powerDomMaxObs 7 ≤ 50`. -/
theorem nordic32_powerDomMaxObs_seven_le :
    nordic32Graph.powerDomMaxObs 7 ≤ 50 := by
  have h := disjoint11_compl_bound 7 (by decide)
  have hsum : ∑ i ∈ Finset.univ.filter (fun j : Fin 11 ↦ j.val < 11 - 7),
      (disjoint11Entry i).2.2.2.2.2.2 = 10 := by decide
  omega

/-- Upper bound `nordic32Graph.powerDomMaxObs 8 ≤ 53`. -/
theorem nordic32_powerDomMaxObs_eight_le :
    nordic32Graph.powerDomMaxObs 8 ≤ 53 := by
  have h := disjoint11_compl_bound 8 (by decide)
  have hsum : ∑ i ∈ Finset.univ.filter (fun j : Fin 11 ↦ j.val < 11 - 8),
      (disjoint11Entry i).2.2.2.2.2.2 = 7 := by decide
  omega

/-- Upper bound `nordic32Graph.powerDomMaxObs 9 ≤ 56`. -/
theorem nordic32_powerDomMaxObs_nine_le :
    nordic32Graph.powerDomMaxObs 9 ≤ 56 := by
  have h := disjoint11_compl_bound 9 (by decide)
  have hsum : ∑ i ∈ Finset.univ.filter (fun j : Fin 11 ↦ j.val < 11 - 9),
      (disjoint11Entry i).2.2.2.2.2.2 = 4 := by decide
  omega

/-- Upper bound `nordic32Graph.powerDomMaxObs 10 ≤ 58`. -/
theorem nordic32_powerDomMaxObs_ten_le :
    nordic32Graph.powerDomMaxObs 10 ≤ 58 := by
  have h := disjoint11_compl_bound 10 (by decide)
  have hsum : ∑ i ∈ Finset.univ.filter (fun j : Fin 11 ↦ j.val < 11 - 10),
      (disjoint11Entry i).2.2.2.2.2.2 = 2 := by decide
  omega

/-! ### 3. Exact Maximum Observance, Global `β`-Best Sets, `minC`, and Useful Sizes -/

/-- Exact maximum observance of `nordic32Graph` for every size `0 ≤ k ≤ 11`, matching Table 1:
`(0, 10, 18, 26, 35, 41, 47, 50, 53, 56, 58, 60)`. -/
theorem nordic32_powerDomMaxObs_eq {k : ℕ} (hk : k ≤ 11) :
    nordic32Graph.powerDomMaxObs k = nordic32TableObs k := by
  refine le_antisymm ?_ (nordic32TableObs_le_powerDomMaxObs hk)
  interval_cases k
  · rw [nordic32_powerDomMaxObs_zero, show nordic32TableObs 0 = 0 from rfl]
  · exact nordic32_powerDomMaxObs_one_le
  · exact nordic32_powerDomMaxObs_two_le
  · exact nordic32_powerDomMaxObs_three_le
  · exact nordic32_powerDomMaxObs_four_le
  · exact nordic32_powerDomMaxObs_five_le
  · exact nordic32_powerDomMaxObs_six_le
  · exact nordic32_powerDomMaxObs_seven_le
  · exact nordic32_powerDomMaxObs_eight_le
  · exact nordic32_powerDomMaxObs_nine_le
  · exact nordic32_powerDomMaxObs_ten_le
  · rw [nordic32_powerDomMaxObs_eleven, show nordic32TableObs 11 = 60 from rfl]

private lemma nordic32_tableSet_max {k : ℕ} (hk : k ≤ 11) :
    (nordic32Graph.powerDomClosure (nordic32TableSet k : Set (Fin 60))).ncard =
      nordic32Graph.powerDomMaxObs (nordic32TableSet k).card := by
  rw [nordic32TableSet_ncard_observed hk, nordic32TableSet_card hk,
    nordic32_powerDomMaxObs_eq hk]

private lemma nordic32_table_cost_eq_pmuCostSize {k : ℕ} (hk : k ≤ 11) (β : ℝ) :
    pmuCostSize nordic32Graph k β = pmuCost nordic32Graph (nordic32TableSet k) β := by
  have h := pmuCost_eq_pmuCostSize (nordic32_tableSet_max hk) β
  rw [nordic32TableSet_card hk] at h
  exact h.symm

private lemma nordic32_isBetaBest_of_interval {k : ℕ} (hk : k ≤ 11) {β : ℝ} (hβ : 0 ≤ β)
    (hint : ∀ j : ℕ, j ≤ 11 → pmuCost nordic32Graph (nordic32TableSet k) β ≤
      pmuCost nordic32Graph (nordic32TableSet j) β) :
    IsBetaBest nordic32Graph β (nordic32TableSet k) := by
  rw [isBetaBest_iff_pmuCostSize_le hβ (nordic32_tableSet_max hk), nordic32TableSet_card hk,
    nordic32_powerDomNumber]
  intro j hj
  rw [nordic32_table_cost_eq_pmuCostSize hk β, nordic32_table_cost_eq_pmuCostSize hj β]
  exact hint j hj

/-- On `[0, 1/10]`, `nordic32TableSet 0 = ∅` is globally `β`-best for `nordic32Graph`. -/
theorem nordic32_isBetaBest_zero {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    IsBetaBest nordic32Graph β (nordic32TableSet 0) :=
  nordic32_isBetaBest_of_interval (by omega) hβ.1 (nordic32_table_interval_0 hβ)

/-- On `[1/10, 3/25]`, `nordic32TableSet 1 = {41}` is globally `β`-best for `nordic32Graph`. -/
theorem nordic32_isBetaBest_one {β : ℝ} (hβ : β ∈ Set.Icc ((1 : ℝ) / 10) (3 / 25)) :
    IsBetaBest nordic32Graph β (nordic32TableSet 1) :=
  nordic32_isBetaBest_of_interval (by omega) (by linarith [hβ.1]) (nordic32_table_interval_1 hβ)

/-- On `[3/25, 1/6]`, `nordic32TableSet 4 = {30, 36, 51, 55}` is globally `β`-best. -/
theorem nordic32_isBetaBest_four {β : ℝ} (hβ : β ∈ Set.Icc ((3 : ℝ) / 25) (1 / 6)) :
    IsBetaBest nordic32Graph β (nordic32TableSet 4) :=
  nordic32_isBetaBest_of_interval (by omega) (by linarith [hβ.1]) (nordic32_table_interval_4 hβ)

/-- On `[1/6, 1/3]`, `nordic32TableSet 6 = {0, 25, 30, 32, 36, 41}` is globally `β`-best. -/
theorem nordic32_isBetaBest_six {β : ℝ} (hβ : β ∈ Set.Icc ((1 : ℝ) / 6) (1 / 3)) :
    IsBetaBest nordic32Graph β (nordic32TableSet 6) :=
  nordic32_isBetaBest_of_interval (by omega) (by linarith [hβ.1]) (nordic32_table_interval_6 hβ)

/-- On `[1/3, 1/2]`, `nordic32TableSet 9` is globally `β`-best for `nordic32Graph`. -/
theorem nordic32_isBetaBest_nine {β : ℝ} (hβ : β ∈ Set.Icc ((1 : ℝ) / 3) (1 / 2)) :
    IsBetaBest nordic32Graph β (nordic32TableSet 9) :=
  nordic32_isBetaBest_of_interval (by omega) (by linarith [hβ.1]) (nordic32_table_interval_9 hβ)

/-- On `[1/2, ∞)`, `nordic32TableSet 11 = nordic32MinPDS` is globally `β`-best. -/
theorem nordic32_isBetaBest_eleven {β : ℝ} (hβ : β ∈ Set.Ici ((1 : ℝ) / 2)) :
    IsBetaBest nordic32Graph β (nordic32TableSet 11) :=
  nordic32_isBetaBest_of_interval (by omega) (by linarith [Set.mem_Ici.mp hβ])
    (nordic32_table_interval_11 hβ)

/-- On `[0, 1/10]`, `minC nordic32Graph β = 60 * β`. -/
theorem nordic32_minC_eq_zero {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    minC nordic32Graph β = 60 * β := by
  rw [← (isBetaBest_iff_pmuCost_eq_minC _ _ _).mp (nordic32_isBetaBest_zero hβ),
    nordic32_table_cost_eq (by omega) β, show nordic32TableObs 0 = 0 from rfl]
  norm_num
  ring

/-- On `[1/10, 3/25]`, `minC nordic32Graph β = 1 + 50 * β`. -/
theorem nordic32_minC_eq_one {β : ℝ} (hβ : β ∈ Set.Icc ((1 : ℝ) / 10) (3 / 25)) :
    minC nordic32Graph β = 1 + 50 * β := by
  rw [← (isBetaBest_iff_pmuCost_eq_minC _ _ _).mp (nordic32_isBetaBest_one hβ),
    nordic32_table_cost_eq (by omega) β, show nordic32TableObs 1 = 10 from rfl]
  norm_num
  ring

/-- On `[3/25, 1/6]`, `minC nordic32Graph β = 4 + 25 * β`. -/
theorem nordic32_minC_eq_four {β : ℝ} (hβ : β ∈ Set.Icc ((3 : ℝ) / 25) (1 / 6)) :
    minC nordic32Graph β = 4 + 25 * β := by
  rw [← (isBetaBest_iff_pmuCost_eq_minC _ _ _).mp (nordic32_isBetaBest_four hβ),
    nordic32_table_cost_eq (by omega) β, show nordic32TableObs 4 = 35 from rfl]
  norm_num
  ring

/-- On `[1/6, 1/3]`, `minC nordic32Graph β = 6 + 13 * β`. -/
theorem nordic32_minC_eq_six {β : ℝ} (hβ : β ∈ Set.Icc ((1 : ℝ) / 6) (1 / 3)) :
    minC nordic32Graph β = 6 + 13 * β := by
  rw [← (isBetaBest_iff_pmuCost_eq_minC _ _ _).mp (nordic32_isBetaBest_six hβ),
    nordic32_table_cost_eq (by omega) β, show nordic32TableObs 6 = 47 from rfl]
  norm_num
  ring

/-- On `[1/3, 1/2]`, `minC nordic32Graph β = 9 + 4 * β`. -/
theorem nordic32_minC_eq_nine {β : ℝ} (hβ : β ∈ Set.Icc ((1 : ℝ) / 3) (1 / 2)) :
    minC nordic32Graph β = 9 + 4 * β := by
  rw [← (isBetaBest_iff_pmuCost_eq_minC _ _ _).mp (nordic32_isBetaBest_nine hβ),
    nordic32_table_cost_eq (by omega) β, show nordic32TableObs 9 = 56 from rfl]
  norm_num
  ring

/-- On `[1/2, ∞)`, `minC nordic32Graph β = 11`. -/
theorem nordic32_minC_eq_eleven {β : ℝ} (hβ : β ∈ Set.Ici ((1 : ℝ) / 2)) :
    minC nordic32Graph β = 11 := by
  rw [← (isBetaBest_iff_pmuCost_eq_minC _ _ _).mp (nordic32_isBetaBest_eleven hβ),
    nordic32_table_cost_eq (by omega) β, show nordic32TableObs 11 = 60 from rfl]
  norm_num

/-- Exact classification of useful sizes for `nordic32Graph`:
`IsUsefulSize nordic32Graph k ↔ k ∈ {0, 1, 4, 6, 9, 11}`. -/
theorem nordic32_isUsefulSize_iff (k : ℕ) :
    IsUsefulSize nordic32Graph k ↔ k ∈ ({0, 1, 4, 6, 9, 11} : Finset ℕ) := by
  constructor
  · intro huse
    rw [isUsefulSize_iff_exists_forall_pmuCostSize_le, nordic32_powerDomNumber] at huse
    obtain ⟨hk, a, b, _, hab, hcost⟩ := huse
    by_contra hnot
    have hnon : k ∈ ({2, 3, 5, 7, 8, 10} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot ⊢
      omega
    obtain ⟨β, hβ, j, hj, hlt⟩ := nordic32_table_non_useful hnon hab
    rw [← nordic32_table_cost_eq_pmuCostSize hj β,
      ← nordic32_table_cost_eq_pmuCostSize hk β] at hlt
    exact (hcost β hβ j hj).not_gt hlt
  · intro hk
    rw [isUsefulSize_iff, nordic32_powerDomNumber]
    fin_cases hk
    · refine ⟨by omega, nordic32TableSet 0, nordic32TableSet_card (by omega), ?_⟩
      rw [isUsefulSet_iff]
      exact ⟨0, 1 / 10, le_rfl, by norm_num, fun β hβ ↦ nordic32_isBetaBest_zero hβ⟩
    · refine ⟨by omega, nordic32TableSet 1, nordic32TableSet_card (by omega), ?_⟩
      rw [isUsefulSet_iff]
      exact ⟨1 / 10, 3 / 25, by norm_num, by norm_num, fun β hβ ↦ nordic32_isBetaBest_one hβ⟩
    · refine ⟨by omega, nordic32TableSet 4, nordic32TableSet_card (by omega), ?_⟩
      rw [isUsefulSet_iff]
      exact ⟨3 / 25, 1 / 6, by norm_num, by norm_num, fun β hβ ↦ nordic32_isBetaBest_four hβ⟩
    · refine ⟨by omega, nordic32TableSet 6, nordic32TableSet_card (by omega), ?_⟩
      rw [isUsefulSet_iff]
      exact ⟨1 / 6, 1 / 3, by norm_num, by norm_num, fun β hβ ↦ nordic32_isBetaBest_six hβ⟩
    · refine ⟨by omega, nordic32TableSet 9, nordic32TableSet_card (by omega), ?_⟩
      rw [isUsefulSet_iff]
      exact ⟨1 / 3, 1 / 2, by norm_num, by norm_num, fun β hβ ↦ nordic32_isBetaBest_nine hβ⟩
    · refine ⟨by omega, nordic32TableSet 11, nordic32TableSet_card (by omega), ?_⟩
      rw [isUsefulSet_iff]
      exact ⟨1 / 2, 1, by norm_num, by norm_num, fun β hβ ↦ nordic32_isBetaBest_eleven hβ.1⟩

end Papers.arxiv_2601_19775
