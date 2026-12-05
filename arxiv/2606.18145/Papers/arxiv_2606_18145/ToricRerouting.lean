module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_18145.ToricPatching

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Toric Code Rerouting Property

This file proves the Rerouting Property (`main.tex:405-414`, `g' = 32`, `β' = 1`) for Kitaev's 2D
toric code on arbitrary syndromes.

## Main results

* `toric_rerouting_property`: toric code rerouting (`g' = 32`, `β' = 1`) for arbitrary syndromes.
-/

public section

namespace Papers.arxiv_2606_18145

private theorem toric_rerouting_gap_horiz (P : PortalSpec)
    (sh : Shift P.toGridSpec) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ P.i₀)
    (T : Segment P.toGridSpec i) (hHoriz : T.orient = .horiz)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ P.sideLen i - 2)
    (e : PauliError P.L 2)
    (hsupp : errorSupport e ⊆ siteQubits 2 ((Finset.Ioo a b).image (segPoint sh T))) :
    ∃ e' : PauliError P.L 2,
      errorSupport e' ⊆ siteQubits 2 (segBuffer1 sh T) ∧
      (toricCode2DTTI P.L (by have := P.six_le_L; omega)).syndrome e' =
        (toricCode2DTTI P.L (by have := P.six_le_L; omega)).syndrome e ∧
      errorSupport e' ∩ siteQubits 2 (segSites sh T) ⊆
        {(segPoint sh T a, 0), (segPoint sh T b, 1)} ∧
      (errorSupport e' ∩ siteQubits 2 (segSites sh T)).card ≤ errorWeight e ∧
      errorWeight e' ≤ 4 * (b - a) + 4 := by
  have hL2 : 2 ≤ P.L := by have := P.six_le_L; omega
  have hs_lt := P.sideLen_lt_L hi1 hi2
  let x₀ : ZMod P.L := ((sh.xOriginNat + T.segPos.val * P.sideLen i : ℕ) : ZMod P.L)
  let y₀ : ZMod P.L := ((sh.yOriginNat + T.linePos.val * P.sideLen i : ℕ) : ZMod P.L)
  have hpt : ∀ (t : ℕ) (d : ℤ),
      segOffsetPoint sh T t d = (x₀ + (t : ZMod P.L), y₀ + (d : ZMod P.L)) := by
    intro t d; rw [segOffsetPoint_of_horiz sh hHoriz]; simp only [x₀, y₀]; push_cast; rfl
  let topSites : Finset (Site P.L) :=
    (Finset.Ico a b).image fun u ↦ segOffsetPoint sh T u 1
  let botSites : Finset (Site P.L) :=
    (Finset.Icc (a + 1) b).image fun u ↦ segOffsetPoint sh T u (-1)
  let offAllow : Finset (Qubit P.L 2) := siteQubits 2 (topSites ∪ botSites)
  let hasX0 : Prop := ∃ t ∈ Finset.Ioo a b, (e (segPoint sh T t, 0)).1 = 1
  let hasZ1 : Prop := ∃ t ∈ Finset.Ioo a b, (e (segPoint sh T t, 1)).2 = 1
  classical
  let onAllow : Finset (Qubit P.L 2) :=
    (if hasX0 then {(segPoint sh T a, 0)} else ∅) ∪
    (if hasZ1 then {(segPoint sh T b, 1)} else ∅)
  let allow : Finset (Qubit P.L 2) := offAllow ∪ onAllow
  let A : Finset (Qubit P.L 2) := siteQubits 2 ((Finset.Ioo a b).image (segPoint sh T))
  have hterm : ∀ q ∈ A,
      ∃ r : PauliError P.L 2,
        errorSupport r ⊆ allow ∧
        (toricCode2DTTI P.L hL2).syndrome r =
          (toricCode2DTTI P.L hL2).syndrome
            ((if (e q).1 = 1 then singleXError q.1 q.2 else 0) +
             (if (e q).2 = 1 then singleZError q.1 q.2 else 0)) := by
    intro ⟨v, c⟩ hqMem
    simp only [A, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo] at hqMem
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hqMem
    have hpt0 : segPoint sh T t = (x₀ + (t : ZMod P.L), y₀) := by
      simpa [segPoint_eq_segOffsetPoint] using hpt t 0
    have hX : ∃ rX : PauliError P.L 2, errorSupport rX ⊆ allow ∧
        (toricCode2DTTI P.L hL2).syndrome rX =
          (toricCode2DTTI P.L hL2).syndrome
            (if (e (segPoint sh T t, c)).1 = 1 then singleXError (segPoint sh T t) c else 0) := by
      by_cases hx1 : (e (segPoint sh T t, c)).1 = 1
      · simp only [hx1, ↓reduceIte]
        match c with
        | ⟨0, _⟩ =>
          have hx0 : hasX0 := ⟨t, Finset.mem_Ioo.mpr ⟨ht1, ht2⟩, hx1⟩
          obtain ⟨rX, hsyn, hsuppX⟩ := toric_push_X_b0_left hL2 x₀ y₀ a t (by omega)
          refine ⟨rX, ?_, by simpa [hpt0] using hsyn⟩
          refine hsuppX.trans (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
          · rw [Finset.singleton_subset_iff]
            refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
            have : (x₀ + (a : ZMod P.L), y₀) = segPoint sh T a := by
              simpa [segPoint_eq_segOffsetPoint] using (hpt a 0).symm
            simp [hx0, this]
          · intro ⟨w, j⟩ hw
            simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hw
            obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hw
            refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.mpr
              ⟨u, Finset.mem_Ico.mpr ⟨hu1, by omega⟩, by simpa using hpt u 1⟩
          · intro ⟨w, j⟩ hw
            simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hw
            obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hw
            refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu1, by omega⟩,
              by simpa [sub_eq_add_neg] using hpt u (-1)⟩
        | ⟨1, _⟩ =>
          have hpush := toric_push_X_b1 hL2 (x₀ + (t : ZMod P.L)) y₀
          dsimp only at hpush
          refine ⟨singleXError (x₀ + (t : ZMod P.L), y₀) 1 +
              toricXStab (x₀ + (t : ZMod P.L) - 1, y₀), ?_, by rw [hpt0]; exact hpush.1⟩
          refine hpush.2.2.trans ?_
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          have htm1 : x₀ + (t : ZMod P.L) - 1 = x₀ + ((t - 1 : ℕ) : ZMod P.L) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rcases hq with rfl | rfl | rfl
          · refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨by omega, ht2⟩,
              by simpa using hpt t 1⟩
          · refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              by simpa [htm1] using hpt (t - 1) 1⟩
          · refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨by omega, ht2⟩,
              by simpa using hpt t 1⟩
      · exact ⟨0, by simp, by simp [hx1]⟩
    have hZ : ∃ rZ : PauliError P.L 2, errorSupport rZ ⊆ allow ∧
        (toricCode2DTTI P.L hL2).syndrome rZ =
          (toricCode2DTTI P.L hL2).syndrome
            (if (e (segPoint sh T t, c)).2 = 1 then singleZError (segPoint sh T t) c else 0) := by
      by_cases hz1 : (e (segPoint sh T t, c)).2 = 1
      · simp only [hz1, ↓reduceIte]
        match c with
        | ⟨0, _⟩ =>
          have hpush := toric_push_Z_b0 hL2 (x₀ + (t : ZMod P.L)) y₀
          dsimp only at hpush
          refine ⟨singleZError (x₀ + (t : ZMod P.L), y₀) 0 +
              toricZStab (x₀ + (t : ZMod P.L), y₀ - 1), ?_, by rw [hpt0]; exact hpush.1⟩
          refine hpush.2.2.trans ?_
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          have htp1 : x₀ + (t : ZMod P.L) + 1 = x₀ + ((t + 1 : ℕ) : ZMod P.L) := by
            push_cast; ring
          rcases hq with rfl | rfl | rfl
          · refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by simpa [sub_eq_add_neg] using hpt t (-1)⟩
          · refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by simpa [sub_eq_add_neg] using hpt t (-1)⟩
          · refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by simpa [htp1, sub_eq_add_neg] using hpt (t + 1) (-1)⟩
        | ⟨1, _⟩ =>
          have hz1' : hasZ1 := ⟨t, Finset.mem_Ioo.mpr ⟨ht1, ht2⟩, hz1⟩
          obtain ⟨rZ, hsyn, hsuppZ⟩ := toric_push_Z_b1_right hL2 x₀ y₀ t b (by omega)
          refine ⟨rZ, ?_, by simpa [hpt0] using hsyn⟩
          refine hsuppZ.trans (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
          · rw [Finset.singleton_subset_iff]
            refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
            have : (x₀ + (b : ZMod P.L), y₀) = segPoint sh T b := by
              simpa [segPoint_eq_segOffsetPoint] using (hpt b 0).symm
            simp [hz1', this]
          · intro ⟨w, j⟩ hw
            simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hw
            obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hw
            refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.mpr ⟨u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              by simpa using hpt u 1⟩
          · intro ⟨w, j⟩ hw
            simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hw
            obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hw
            refine Finset.mem_union_left _
              ((mem_siteQubits (q := 2)).mpr (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨by omega, hu2⟩,
              by simpa [sub_eq_add_neg] using hpt u (-1)⟩
      · exact ⟨0, by simp, by simp [hz1]⟩
    obtain ⟨rX, hXsupp, hXsyn⟩ := hX
    obtain ⟨rZ, hZsupp, hZsyn⟩ := hZ
    refine ⟨rX + rZ, (errorSupport_add_subset rX rZ).trans (Finset.union_subset hXsupp hZsupp), ?_⟩
    rw [(toricCode2DTTI P.L hL2).syndrome_add, (toricCode2DTTI P.L hL2).syndrome_add, hXsyn, hZsyn]
  let termFn : Qubit P.L 2 → PauliError P.L 2 := fun q ↦
    if hqMem : q ∈ A then (hterm q hqMem).choose else 0
  let e' := ∑ q ∈ A, termFn q
  have he'_allow : errorSupport e' ⊆ allow := by
    refine (errorSupport_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun q hqMem ↦ ?_)
    simp only [termFn, hqMem, ↓reduceDIte]
    exact (hterm q hqMem).choose_spec.1
  have hon_sub : onAllow ⊆ {(segPoint sh T a, 0), (segPoint sh T b, 1)} := by
    intro q hq
    simp only [onAllow, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · split_ifs at h1 <;> simp_all
    · split_ifs at h2 <;> simp_all
  have hallow_buf1 : allow ⊆ siteQubits 2 (segBuffer1 sh T) := by
    refine Finset.union_subset ?_ (hon_sub.trans ?_)
    · intro ⟨v, c⟩ hv
      simp only [offAllow, mem_siteQubits, Finset.mem_union, topSites, botSites, Finset.mem_image,
        Finset.mem_Ico, Finset.mem_Icc] at hv
      rw [mem_siteQubits, mem_segBuffer1]
      rcases hv with ⟨u, ⟨hu1, hu2⟩, rfl⟩ | ⟨u, ⟨hu1, hu2⟩, rfl⟩
      · exact ⟨u, 1, by omega, by omega, by omega, by omega, rfl⟩
      · exact ⟨u, -1, by omega, by omega, by omega, by omega, rfl⟩
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;>
        exact (mem_siteQubits (q := 2)).mpr
          ((mem_segBuffer1 sh T).mpr ⟨_, 0, by omega, by omega, by omega, by omega, rfl⟩)
  have he'_onT : errorSupport e' ∩ siteQubits 2 (segSites sh T) ⊆ onAllow := by
    intro ⟨v, c⟩ hv
    rw [Finset.mem_inter] at hv
    have hvA := he'_allow hv.1
    rw [Finset.mem_union] at hvA
    rcases hvA with hvOff | hvOn
    · exfalso
      obtain ⟨t', ht', heq⟩ := (mem_segSites sh T).mp ((mem_siteQubits (q := 2)).mp hv.2)
      simp only [offAllow, mem_siteQubits, Finset.mem_union, topSites, botSites, Finset.mem_image,
        Finset.mem_Ico, Finset.mem_Icc] at hvOff
      rcases hvOff with ⟨u, ⟨hu1, hu2⟩, rfl⟩ | ⟨u, ⟨hu1, hu2⟩, rfl⟩
      · have := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := 1)
          (by omega) (by omega) (by omega) (by omega) heq).2
        omega
      · have := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := -1)
          (by omega) (by omega) (by omega) (by omega) heq).2
        omega
    · exact hvOn
  have hon_card_le_wt : onAllow.card ≤ errorWeight e := by
    let S0 := (errorSupport e).filter fun q : Qubit P.L 2 ↦ q.2 = 0
    let S1 := (errorSupport e).filter fun q : Qubit P.L 2 ↦ q.2 = 1
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro q h0 h1
      have := (Finset.mem_filter.mp h0).2
      have := (Finset.mem_filter.mp h1).2
      omega
    have hc0 : (if hasX0 then ({(segPoint sh T a, 0)} : Finset (Qubit P.L 2))
        else ∅).card ≤ S0.card := by
      split_ifs with h
      · obtain ⟨t, ht, hx1⟩ := h
        rw [Finset.card_singleton, Finset.one_le_card]
        refine ⟨(segPoint sh T t, 0), Finset.mem_filter.mpr ⟨(mem_errorSupport).mpr ?_, rfl⟩⟩
        intro h0; rw [h0] at hx1; revert hx1; decide
      · simp
    have hc1 : (if hasZ1 then ({(segPoint sh T b, 1)} : Finset (Qubit P.L 2))
        else ∅).card ≤ S1.card := by
      split_ifs with h
      · obtain ⟨t, ht, hz1⟩ := h
        rw [Finset.card_singleton, Finset.one_le_card]
        refine ⟨(segPoint sh T t, 1), Finset.mem_filter.mpr ⟨(mem_errorSupport).mpr ?_, rfl⟩⟩
        intro h0; rw [h0] at hz1; revert hz1; decide
      · simp
    calc onAllow.card
        ≤ (if hasX0 then ({(segPoint sh T a, 0)} : Finset (Qubit P.L 2)) else ∅).card +
          (if hasZ1 then ({(segPoint sh T b, 1)} : Finset (Qubit P.L 2)) else ∅).card :=
          Finset.card_union_le _ _
      _ ≤ S0.card + S1.card := Nat.add_le_add hc0 hc1
      _ = (S0 ∪ S1).card := (Finset.card_union_of_disjoint hdisj01).symm
      _ ≤ (errorSupport e).card := Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ = errorWeight e := card_errorSupport e
  refine ⟨e', he'_allow.trans hallow_buf1, ?_, he'_onT.trans hon_sub,
    (Finset.card_le_card he'_onT).trans hon_card_le_wt, ?_⟩
  · rw [(toricCode2DTTI P.L hL2).syndrome_sum]
    have hcongr : (∑ q ∈ A, (toricCode2DTTI P.L hL2).syndrome (termFn q)) =
        ∑ q ∈ A, (toricCode2DTTI P.L hL2).syndrome
          ((if (e q).1 = 1 then singleXError q.1 q.2 else 0) +
           (if (e q).2 = 1 then singleZError q.1 q.2 else 0)) :=
      Finset.sum_congr rfl fun q hqMem ↦ by
        simp only [termFn, hqMem, ↓reduceDIte]
        exact (hterm q hqMem).choose_spec.2
    rw [hcongr, ← (toricCode2DTTI P.L hL2).syndrome_sum, ← pauliError_eq_sum_single hsupp]
  · have htop : topSites.card ≤ b - a := by
      refine Finset.card_image_le.trans ?_; simp
    have hbot : botSites.card ≤ b - a := by
      refine Finset.card_image_le.trans ?_; simp
    have hon : onAllow.card ≤ 2 := by
      refine (Finset.card_le_card hon_sub).trans ?_
      calc ({_, _} : Finset (Qubit P.L 2)).card
          ≤ ({_} : Finset (Qubit P.L 2)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    calc errorWeight e'
        = (errorSupport e').card := (card_errorSupport e').symm
      _ ≤ allow.card := Finset.card_le_card he'_allow
      _ ≤ offAllow.card + onAllow.card := Finset.card_union_le _ _
      _ ≤ (topSites.card + botSites.card) * 2 + 2 := by
          refine Nat.add_le_add ?_ hon
          rw [card_siteQubits]
          exact Nat.mul_le_mul_right 2 (Finset.card_union_le _ _)
      _ ≤ ((b - a) + (b - a)) * 2 + 2 := Nat.add_le_add_right (Nat.mul_le_mul_right 2 (by omega)) 2
      _ ≤ 4 * (b - a) + 4 := by omega

private theorem toric_rerouting_horiz (P : PortalSpec) (hq : P.q = 2)
    (sh : Shift P.toGridSpec) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ P.i₀)
    (T : Segment P.toGridSpec i) (hHoriz : T.orient = .horiz)
    (e : PauliError P.L 2) (hsupp : errorSupport e ⊆ siteQubits 2 (segInterior sh T)) :
    let nonPortalWt := (errorSupport e \ siteQubits 2 (P.segPortalSites sh T)).card
    let portalWt := (errorSupport e ∩ siteQubits 2 (P.segPortalSites sh T)).card
    ∃ e' : PauliError P.L 2,
      errorSupport e' ⊆ siteQubits 2 (segBuffer1 sh T) ∧
      (toricCode2DTTI P.L (by have := P.six_le_L; omega)).syndrome e' =
        (toricCode2DTTI P.L (by have := P.six_le_L; omega)).syndrome e ∧
      errorSupport e' ∩ siteQubits 2 (segSites sh T) ⊆ siteQubits 2 (P.segPortalSites sh T) ∧
      (errorSupport e' ∩ siteQubits 2 (segSites sh T)).card ≤ nonPortalWt + portalWt ∧
      (errorWeight e' : ℝ) ≤ (errorWeight e : ℝ) +
        ((32 * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) * (nonPortalWt : ℝ) := by
  dsimp only
  have hL2 : 2 ≤ P.L := by have := P.six_le_L; omega
  have hs_lt := P.sideLen_lt_L hi1 hi2
  let P2 : Finset (Qubit P.L 2) := siteQubits 2 (P.segPortalSites sh T)
  by_cases hsmall : P.sideLen i < 2 * P.mPrime
  · have hsubP : siteQubits 2 (segInterior sh T) ⊆ P2 := by
      intro ⟨v, b⟩ hv
      obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp ((mem_siteQubits (q := 2)).mp hv)
      exact (mem_siteQubits (q := 2)).mpr
        ((PortalSpec.mem_segPortalSites P sh T).mpr ⟨t, by omega, ⟨by omega, Or.inl hsmall⟩, rfl⟩)
    have heP : errorSupport e ⊆ P2 := hsupp.trans hsubP
    have hnonP : (errorSupport e \ P2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact heP
    refine ⟨e, ?_, rfl, Finset.inter_subset_left.trans heP, ?_, ?_⟩
    · exact hsupp.trans fun ⟨v, b⟩ hv ↦
        (mem_siteQubits (q := 2)).mpr ((mem_segBuffer1 sh T).mpr
          (let ⟨t, ht1, ht2, hpt⟩ := (mem_segInterior sh T).mp ((mem_siteQubits (q := 2)).mp hv)
           ⟨t, 0, ht1, ht2, by omega, by omega, hpt⟩))
    · rw [hnonP, zero_add]
      exact Finset.card_le_card fun q hq ↦
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq).1, heP (Finset.mem_inter.mp hq).1⟩
    · rw [hnonP]; norm_num
  · push Not at hsmall
    obtain ⟨hstep4, hmul⟩ := P.four_le_portalStep hi2 hsmall
    obtain ⟨hgap_rng, hgap_sep, hgap_cov, hgap_caps⟩ := P.portalGap_spec hi2 hsmall
    let Wk : ℕ → Finset (Qubit P.L 2) := fun k ↦
      siteQubits 2 ((Finset.Ioo (P.gapLeft i k) (P.gapRight i k)).image (segPoint sh T))
    let K : Finset ℕ :=
      (Finset.range (2 ^ P.portalExp)).filter fun k ↦ (errorSupport e ∩ Wk k).Nonempty
    have hWk_disj_P : ∀ k < 2 ^ P.portalExp, Disjoint (Wk k) P2 := by
      intro k hk
      rw [Finset.disjoint_left]
      intro ⟨v, b⟩ hvW hvP
      simp only [Wk, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo] at hvW
      obtain ⟨t, ⟨htl, htr⟩, rfl⟩ := hvW
      obtain ⟨t', ht'le, ht'port, heq⟩ :=
        (PortalSpec.mem_segPortalSites P sh T).mp ((mem_siteQubits (q := 2)).mp hvP)
      have hkr := hgap_rng k hk
      have htt' : t' = t := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := 0)
        (by omega) (by omega) (by omega) (by omega) heq).1
      subst htt'
      rcases ht'port.2 with hlt' | ht2 | hts2 | ⟨m, hm, htm⟩
      · omega
      · omega
      · omega
      · have hleft_ge : k * P.portalStep i + 1 ≤ P.gapLeft i k := by
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [P.gapLeft_of_ne_zero i hk0]
        have hright_le : P.gapRight i k ≤ (k + 1) * P.portalStep i - 1 := by
          by_cases hkl : k + 1 = 2 ^ P.portalExp
          · rw [P.gapRight_of_last i hkl]
            have : (k + 1) * P.portalStep i = P.sideLen i := by rw [hkl, mul_comm, hmul]
            omega
          · rw [P.gapRight_of_ne_last i hkl]
        by_cases hmk : m ≤ k
        · have : m * P.portalStep i ≤ k * P.portalStep i := Nat.mul_le_mul_right _ hmk
          rcases htm with h | h | h <;> omega
        · have : (k + 1) * P.portalStep i ≤ m * P.portalStep i :=
            Nat.mul_le_mul_right _ (by omega)
          rcases htm with h | h | h <;> omega
    have hWk_pw : ∀ k₁ ∈ Finset.range (2 ^ P.portalExp), ∀ k₂ ∈ Finset.range (2 ^ P.portalExp),
        k₁ ≠ k₂ → Disjoint (Wk k₁) (Wk k₂) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Finset.mem_range] at hk₁ hk₂
      rw [Finset.disjoint_left]
      intro ⟨v, b⟩ hv1 hv2
      simp only [Wk, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo] at hv1 hv2
      obtain ⟨t₁, ⟨h1l, h1r⟩, rfl⟩ := hv1
      obtain ⟨t₂, ⟨h2l, h2r⟩, heq⟩ := hv2
      have hr1 := hgap_rng k₁ hk₁
      have hr2 := hgap_rng k₂ hk₂
      have htt : t₂ = t₁ := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := 0)
        (by omega) (by omega) (by omega) (by omega) heq).1
      subst htt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hgap_sep k₁ k₂ hlt hk₂; omega
      · have := hgap_sep k₂ k₁ hgt hk₁; omega
    have hsum_ew_le : (∑ k ∈ K, errorWeight (restrictError (Wk k) e)) ≤
        (errorSupport e \ P2).card := by
      have hbi_sub : K.biUnion (fun k ↦ errorSupport e ∩ Wk k) ⊆ errorSupport e \ P2 := by
        refine Finset.biUnion_subset.mpr fun k hk ↦ ?_
        have hklt : k < 2 ^ P.portalExp := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        intro q hq
        rw [Finset.mem_inter] at hq
        exact Finset.mem_sdiff.mpr ⟨hq.1, Finset.disjoint_left.mp (hWk_disj_P k hklt) hq.2⟩
      have hdisj : (K : Set ℕ).PairwiseDisjoint (fun k ↦ errorSupport e ∩ Wk k) := by
        intro k₁ hk₁ k₂ hk₂ hne
        exact (hWk_pw k₁ (Finset.mem_filter.mp hk₁).1 k₂ (Finset.mem_filter.mp hk₂).1 hne).mono
          Finset.inter_subset_right Finset.inter_subset_right
      calc (∑ k ∈ K, errorWeight (restrictError (Wk k) e))
          = ∑ k ∈ K, (errorSupport e ∩ Wk k).card := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← card_errorSupport, errorSupport_restrictError]
        _ = (K.biUnion fun k ↦ errorSupport e ∩ Wk k).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (errorSupport e \ P2).card := Finset.card_le_card hbi_sub
    have hK_card : K.card ≤ (errorSupport e \ P2).card := by
      calc K.card
          = ∑ _k ∈ K, 1 := by simp
        _ ≤ ∑ k ∈ K, errorWeight (restrictError (Wk k) e) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [← card_errorSupport, errorSupport_restrictError]
            exact Finset.card_pos.mpr (Finset.mem_filter.mp hk).2
        _ ≤ (errorSupport e \ P2).card := hsum_ew_le
    have hrk_exists : ∀ k ∈ K,
        ∃ r : PauliError P.L 2,
          errorSupport r ⊆ siteQubits 2 (segBuffer1 sh T) ∧
          (toricCode2DTTI P.L hL2).syndrome r =
            (toricCode2DTTI P.L hL2).syndrome (restrictError (Wk k) e) ∧
          errorSupport r ∩ siteQubits 2 (segSites sh T) ⊆ P2 ∧
          (errorSupport r ∩ siteQubits 2 (segSites sh T)).card ≤
            errorWeight (restrictError (Wk k) e) ∧
          errorWeight r ≤ 4 * P.portalStep i := by
      intro k hk
      have hklt : k < 2 ^ P.portalExp := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      obtain ⟨h2, hle, hdiff⟩ := hgap_rng k hklt
      obtain ⟨⟨v, b⟩, hq⟩ := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_inter] at hq
      simp only [Wk, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo] at hq
      obtain ⟨t, ⟨htl, htr⟩, _⟩ := hq.2
      have hab : P.gapLeft i k ≤ P.gapRight i k := by omega
      obtain ⟨r, hbuf1, hsyn, honT, hcardT, hwt⟩ :=
        toric_rerouting_gap_horiz P sh hi1 hi2 T hHoriz h2 hab hle (restrictError (Wk k) e)
          (by rw [errorSupport_restrictError]; exact Finset.inter_subset_right)
      have hcaps := hgap_caps k hklt
      refine ⟨r, hbuf1, hsyn, honT.trans ?_, hcardT, hwt.trans (by omega)⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact (mem_siteQubits (q := 2)).mpr (P.segInteriorPortalSites_subset_segPortalSites sh T
          ((P.mem_segInteriorPortalSites sh T).mpr ⟨P.gapLeft i k, hcaps.2.1, rfl⟩))
      · exact (mem_siteQubits (q := 2)).mpr (P.segInteriorPortalSites_subset_segPortalSites sh T
          ((P.mem_segInteriorPortalSites sh T).mpr ⟨P.gapRight i k, hcaps.2.2.1, rfl⟩))
    classical
    let rkFn : ℕ → PauliError P.L 2 := fun k ↦
      if hk : k ∈ K then (hrk_exists k hk).choose else 0
    let ePort := restrictError P2 e
    let e' := ePort + ∑ k ∈ K, rkFn k
    have hePort_supp : errorSupport ePort ⊆ P2 := by
      rw [errorSupport_restrictError]; exact Finset.inter_subset_right
    have hePort_buf1 : errorSupport ePort ⊆ siteQubits 2 (segBuffer1 sh T) := by
      refine (errorSupport_restrictError P2 e).symm ▸
        (Finset.inter_subset_left.trans (hsupp.trans ?_))
      intro ⟨v, b⟩ hv
      obtain ⟨t, ht1, ht2, hpt⟩ := (mem_segInterior sh T).mp ((mem_siteQubits (q := 2)).mp hv)
      exact (mem_siteQubits (q := 2)).mpr
        ((mem_segBuffer1 sh T).mpr ⟨t, 0, ht1, ht2, by omega, by omega, hpt⟩)
    have he_decomp : ePort + ∑ k ∈ K, restrictError (Wk k) e = e := by
      funext ⟨v, b⟩
      simp only [Pi.add_apply, Finset.sum_apply, ePort]
      by_cases hP : (v, b) ∈ P2
      · have hzero : ∀ k ∈ K, (v, b) ∉ Wk k := fun k hk hW ↦
          Finset.disjoint_left.mp (hWk_disj_P k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
            hW hP
        have hsum0 : (∑ k ∈ K, restrictError (Wk k) e (v, b)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [hzero k hk]
        simp [hP, hsum0]
      · simp only [restrictError_apply_of_notMem hP, zero_add]
        by_cases hev : e (v, b) = 0
        · rw [hev]
          exact Finset.sum_eq_zero fun k _ ↦ by
            by_cases hW : (v, b) ∈ Wk k <;> simp [hW, hev]
        · have hvInt : v ∈ segInterior sh T :=
            (mem_siteQubits (q := 2)).mp (hsupp ((mem_errorSupport).mpr hev))
          obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hvInt
          have hnotP : ¬ P.IsPortalOffset i t := fun hpo ↦
            hP ((mem_siteQubits (q := 2)).mpr
              ((PortalSpec.mem_segPortalSites P sh T).mpr ⟨t, by omega, hpo, rfl⟩))
          obtain ⟨hklt, hkl, hkr⟩ := hgap_cov t ht1 ht2 hnotP
          let k₀ := t / P.portalStep i
          have hWk0 : (segPoint sh T t, b) ∈ Wk k₀ := by
            simp only [Wk, mem_siteQubits, Finset.mem_image, Finset.mem_Ioo]
            exact ⟨t, ⟨hkl, hkr⟩, rfl⟩
          have hk0K : k₀ ∈ K := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, ?_⟩
            exact ⟨(segPoint sh T t, b), Finset.mem_inter.mpr ⟨(mem_errorSupport).mpr hev, hWk0⟩⟩
          rw [Finset.sum_eq_single k₀]
          · simp [hWk0]
          · intro k hk hne
            have hnotW : (segPoint sh T t, b) ∉ Wk k :=
              Finset.disjoint_left.mp
                (hWk_pw k₀ (Finset.mem_range.mpr hklt) k (Finset.mem_filter.mp hk).1 hne.symm) hWk0
            simp [hnotW]
          · intro hnot; exact (hnot hk0K).elim
    refine ⟨e', ?_, ?_, ?_, ?_, ?_⟩
    · refine (errorSupport_add_subset ePort _).trans
        (Finset.union_subset hePort_buf1 ((errorSupport_sum_subset K rkFn).trans ?_))
      refine Finset.biUnion_subset.mpr fun k hk ↦ ?_
      simp only [rkFn, hk, ↓reduceDIte]
      exact (hrk_exists k hk).choose_spec.1
    · rw [(toricCode2DTTI P.L hL2).syndrome_add, (toricCode2DTTI P.L hL2).syndrome_sum]
      have hcongr : (∑ k ∈ K, (toricCode2DTTI P.L hL2).syndrome (rkFn k)) =
          ∑ k ∈ K, (toricCode2DTTI P.L hL2).syndrome (restrictError (Wk k) e) :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp only [rkFn, hk, ↓reduceDIte]
          exact (hrk_exists k hk).choose_spec.2.1
      rw [hcongr, ← (toricCode2DTTI P.L hL2).syndrome_sum, ← (toricCode2DTTI P.L hL2).syndrome_add,
        he_decomp]
    · intro q hq
      rw [Finset.mem_inter] at hq
      have hq' := errorSupport_add_subset ePort _ hq.1
      rw [Finset.mem_union] at hq'
      rcases hq' with hqP | hqSum
      · exact hePort_supp hqP
      · obtain ⟨k, hk, hqk⟩ := Finset.mem_biUnion.mp (errorSupport_sum_subset K rkFn hqSum)
        simp only [rkFn, hk, ↓reduceDIte] at hqk
        exact (hrk_exists k hk).choose_spec.2.2.1 (Finset.mem_inter.mpr ⟨hqk, hq.2⟩)
    · have hsub : errorSupport e' ∩ siteQubits 2 (segSites sh T) ⊆
          errorSupport ePort ∪
            K.biUnion (fun k ↦ errorSupport (rkFn k) ∩ siteQubits 2 (segSites sh T)) := by
        intro q hq
        rw [Finset.mem_inter] at hq
        have hq' := errorSupport_add_subset ePort _ hq.1
        rw [Finset.mem_union] at hq' ⊢
        rcases hq' with h1 | h2
        · exact Or.inl h1
        · right
          obtain ⟨k, hk, hqk⟩ := Finset.mem_biUnion.mp (errorSupport_sum_subset K rkFn h2)
          exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_inter.mpr ⟨hqk, hq.2⟩⟩
      have hcard_ePort : (errorSupport ePort).card = (errorSupport e ∩ P2).card := by
        rw [errorSupport_restrictError]
      calc (errorSupport e' ∩ siteQubits 2 (segSites sh T)).card
          ≤ (errorSupport ePort).card +
              ∑ k ∈ K, (errorSupport (rkFn k) ∩ siteQubits 2 (segSites sh T)).card :=
            (Finset.card_le_card hsub).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
        _ ≤ (errorSupport e ∩ P2).card + ∑ k ∈ K, errorWeight (restrictError (Wk k) e) := by
            rw [hcard_ePort]
            refine Nat.add_le_add_left (Finset.sum_le_sum fun k hk ↦ ?_) _
            simp only [rkFn, hk, ↓reduceDIte]
            exact (hrk_exists k hk).choose_spec.2.2.2.1
        _ ≤ (errorSupport e ∩ P2).card + (errorSupport e \ P2).card :=
            Nat.add_le_add_left hsum_ew_le _
        _ = (errorSupport e \ P2).card + (errorSupport e ∩ P2).card := add_comm _ _
    · have hwt_nat : errorWeight e' ≤ errorWeight e + K.card * (4 * P.portalStep i) := by
        have h1 : errorWeight ePort ≤ errorWeight e := by
          rw [← card_errorSupport, ← card_errorSupport, errorSupport_restrictError]
          exact Finset.card_le_card Finset.inter_subset_left
        have h2 : errorWeight (∑ k ∈ K, rkFn k) ≤ K.card * (4 * P.portalStep i) := by
          calc errorWeight (∑ k ∈ K, rkFn k)
              = (errorSupport (∑ k ∈ K, rkFn k)).card := (card_errorSupport _).symm
            _ ≤ (K.biUnion fun k ↦ errorSupport (rkFn k)).card :=
                Finset.card_le_card (errorSupport_sum_subset K rkFn)
            _ ≤ ∑ k ∈ K, (errorSupport (rkFn k)).card := Finset.card_biUnion_le
            _ = ∑ k ∈ K, errorWeight (rkFn k) :=
                Finset.sum_congr rfl fun k _ ↦ card_errorSupport _
            _ ≤ ∑ _k ∈ K, (4 * P.portalStep i) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                simp only [rkFn, hk, ↓reduceDIte]
                exact (hrk_exists k hk).choose_spec.2.2.2.2
            _ = K.card * (4 * P.portalStep i) := by simp
        exact (errorWeight_add_le ePort _).trans (Nat.add_le_add h1 h2)
      have hstep_le : ((4 * P.portalStep i : ℕ) : ℝ) ≤
          (32 * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ)) := by
        have h := portalStep_mul_bound P hi2 hsmall 2
        rw [hq] at h
        simpa [show 2 * P.portalStep i * 2 = 4 * P.portalStep i by ring,
          show 4 * 2 * 2 ^ 2 = 32 by norm_num] using h
      have hK_real : (K.card : ℝ) ≤ ((errorSupport e \ P2).card : ℝ) := by
        exact_mod_cast hK_card
      have hfrac_nonneg : (0 : ℝ) ≤ (32 * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ)) := by
        positivity
      calc (errorWeight e' : ℝ)
          ≤ (errorWeight e : ℝ) + (K.card : ℝ) * ((4 * P.portalStep i : ℕ) : ℝ) := by
            exact_mod_cast hwt_nat
        _ ≤ (errorWeight e : ℝ) + (K.card : ℝ) *
              ((32 * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) := by gcongr
        _ ≤ (errorWeight e : ℝ) + ((errorSupport e \ P2).card : ℝ) *
              ((32 * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) := by gcongr
        _ = (errorWeight e : ℝ) +
              ((32 * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) *
              ((errorSupport e \ P2).card : ℝ) := by ring

/-- **Toric Code Rerouting Property (`main.tex:405-414`)**: holds for EVERY syndrome `σ` of
`toricCode2DTTI` with `g' = 32` and `β' = 1` (supported on `segBuffer1 ⊆ segBuffer`). -/
theorem toric_rerouting_property (P : PortalSpec) (hq : P.q = 2)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L 2) :
    HasReroutingProperty P
      (hq ▸ toricCode2DTTI P.L (by have := P.six_le_L; omega)) sh σ 32 1 := by
  cases P with
  | mk G k₀ hk₀ hs₀ portalExp r =>
    cases G with
    | mk s₀ i₀ q hs₀_3 hi₀ hq1 =>
      dsimp only at hq
      subst hq
      let P0 : PortalSpec := ⟨⟨s₀, i₀, 2, hs₀_3, hi₀, hq1⟩, k₀, hk₀, hs₀, portalExp, r⟩
      intro i hi1 hi2 T e₀ _
      dsimp only
      let e := restrictError (siteQubits 2 (segInterior sh T)) e₀
      have hL2 : 2 ≤ P0.L := by have := P0.six_le_L; omega
      have he_supp : errorSupport e ⊆ siteQubits 2 (segInterior sh T) := by
        rw [errorSupport_restrictError]; exact Finset.inter_subset_right
      have hsegP : P0.segPortals sh T = siteQubits 2 (P0.segPortalSites sh T) := by
        ext q; simp [PortalSpec.mem_segPortals, mem_siteQubits]
      cases ho : T.orient with
      | horiz =>
        obtain ⟨e', hbuf1, hsyn, hP, hcard, hwt⟩ :=
          toric_rerouting_horiz P0 rfl sh hi1 hi2 T ho e he_supp
        have hbuf : errorSupport e' ⊆ siteQubits 2 (segBuffer sh T) :=
          hbuf1.trans fun ⟨v, b⟩ hv ↦
            (mem_siteQubits (q := 2)).mpr
              (segBuffer1_subset_segBuffer sh T ((mem_siteQubits (q := 2)).mp hv))
        refine ⟨e', hbuf, hsyn, ?_, ?_, ?_⟩
        · change errorSupport e' ∩ siteQubits 2 (segSites sh T) ⊆ P0.segPortals sh T
          rw [hsegP]; exact hP
        · change (errorSupport e' ∩ siteQubits 2 (segSites sh T)).card ≤
            1 * (errorSupport e \ P0.segPortals sh T).card +
            (errorSupport e ∩ P0.segPortals sh T).card
          rw [hsegP, one_mul]; exact hcard
        · change (errorWeight e' : ℝ) ≤ (errorWeight e : ℝ) +
            ((↑(32 : ℕ) * ↑P0.L : ℝ) / ((2 ^ i : ℝ) * (P0.portalBound : ℝ))) *
            ((errorSupport e \ P0.segPortals sh T).card : ℝ)
          rw [hsegP]; exact hwt
      | vert =>
        let shT := transposeShift sh
        let TT := transposeSeg T
        have hTT_horiz : TT.orient = .horiz := transposeSeg_orient_of_vert ho
        have heT_supp : errorSupport (toricTranspose e) ⊆ siteQubits 2 (segInterior shT TT) := by
          intro ⟨w, b⟩ hq
          have h1 := (toricTranspose_siteQubits e (segInterior sh T)).mp
            (fun _ hx ↦ he_supp hx) (w, b) hq
          rw [mem_siteQubits, Finset.mem_image] at h1
          obtain ⟨v, hv, heqv⟩ := h1
          subst heqv
          obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hv
          rw [mem_siteQubits, mem_segInterior]
          exact ⟨t, ht1, ht2,
            by simpa [segPoint_eq_segOffsetPoint] using segOffsetPoint_transpose sh T t 0⟩
        obtain ⟨eT', hbuf1, hsynT, hPT, hcardT, hwtT⟩ :=
          toric_rerouting_horiz P0 rfl shT hi1 hi2 TT hTT_horiz (toricTranspose e) heT_supp
        let e' := toricTranspose eT'
        have hbij_set : ∀ (f : PauliError P0.L 2) (S ST : Finset (Site P0.L)),
            (∀ v, v ∈ S ↔ v.swap ∈ ST) →
            ((errorSupport (toricTranspose f) ∩ siteQubits 2 S).card =
              (errorSupport f ∩ siteQubits 2 ST).card ∧
             (errorSupport (toricTranspose f) \ siteQubits 2 S).card =
              (errorSupport f \ siteQubits 2 ST).card) := by
          intro f S ST hiff
          have hsub : ∀ b : Fin 2, (1 : Fin 2) - (1 - b) = b := fun b ↦ by fin_cases b <;> rfl
          have hinj : ∀ (q₁ q₂ : Qubit P0.L 2),
              ((q₁.1.swap, (1 : Fin 2) - q₁.2) : Qubit P0.L 2) = (q₂.1.swap, 1 - q₂.2) →
                q₁ = q₂ := by
            rintro ⟨⟨x₁, y₁⟩, b₁⟩ ⟨⟨x₂, y₂⟩, b₂⟩ heq
            rcases Prod.mk.inj heq with ⟨hp, hb⟩
            rcases Prod.mk.inj hp with ⟨hy, hx⟩
            have hb' : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> simp_all
            subst hx; subst hy; subst hb'; rfl
          constructor
          · refine Finset.card_bij (fun q _ ↦ (q.1.swap, 1 - q.2))
              (fun ⟨⟨x, y⟩, b⟩ hq ↦ by
                rw [Finset.mem_inter, mem_errorSupport_toricTranspose, mem_siteQubits] at hq
                rw [Finset.mem_inter, mem_siteQubits]
                exact ⟨hq.1, (hiff (x, y)).mp hq.2⟩)
              (fun q₁ _ q₂ _ h ↦ hinj q₁ q₂ h)
              (fun ⟨⟨x, y⟩, b⟩ hq ↦ ⟨((y, x), 1 - b), by
                rw [Finset.mem_inter, mem_siteQubits] at hq
                rw [Finset.mem_inter, mem_errorSupport_toricTranspose, mem_siteQubits, hsub]
                exact ⟨hq.1, (hiff (y, x)).mpr (by simpa using hq.2)⟩,
                by simp [hsub]⟩)
          · refine Finset.card_bij (fun q _ ↦ (q.1.swap, 1 - q.2))
              (fun ⟨⟨x, y⟩, b⟩ hq ↦ by
                rw [Finset.mem_sdiff, mem_errorSupport_toricTranspose, mem_siteQubits] at hq
                rw [Finset.mem_sdiff, mem_siteQubits]
                exact ⟨hq.1, fun h ↦ hq.2 ((hiff (x, y)).mpr h)⟩)
              (fun q₁ _ q₂ _ h ↦ hinj q₁ q₂ h)
              (fun ⟨⟨x, y⟩, b⟩ hq ↦ ⟨((y, x), 1 - b), by
                rw [Finset.mem_sdiff, mem_siteQubits] at hq
                rw [Finset.mem_sdiff, mem_errorSupport_toricTranspose, mem_siteQubits, hsub]
                exact ⟨hq.1, fun h ↦ hq.2 (by simpa using (hiff (y, x)).mp h)⟩,
                by simp [hsub]⟩)
        have hport_iff : ∀ v, v ∈ P0.segPortalSites sh T ↔ v.swap ∈ P0.segPortalSites shT TT := by
          intro v
          simp only [PortalSpec.mem_segPortalSites]
          constructor
          · rintro ⟨t, ht, hpo, rfl⟩
            exact ⟨t, ht, hpo,
              by simpa [segPoint_eq_segOffsetPoint] using segOffsetPoint_transpose sh T t 0⟩
          · rintro ⟨t, ht, hpo, hpt⟩
            refine ⟨t, ht, hpo, ?_⟩
            have hsw := segOffsetPoint_transpose sh T t 0
            have hpt' : segOffsetPoint (transposeShift sh) (transposeSeg T) t 0 = v.swap := hpt
            have := congrArg Prod.swap (hsw.symm.trans hpt')
            simpa [segPoint_eq_segOffsetPoint] using this
        have hsite_iff : ∀ v, v ∈ segSites sh T ↔ v.swap ∈ segSites shT TT := by
          intro v
          simp only [mem_segSites]
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨t, ht,
              by simpa [segPoint_eq_segOffsetPoint] using segOffsetPoint_transpose sh T t 0⟩
          · rintro ⟨t, ht, hpt⟩
            refine ⟨t, ht, ?_⟩
            have hsw := segOffsetPoint_transpose sh T t 0
            have hpt' : segOffsetPoint (transposeShift sh) (transposeSeg T) t 0 = v.swap := hpt
            have := congrArg Prod.swap (hsw.symm.trans hpt')
            simpa [segPoint_eq_segOffsetPoint] using this
        have hbuf1' : errorSupport e' ⊆ siteQubits 2 (segBuffer1 sh T) := by
          intro ⟨w, b⟩ hq
          have h1 := (toricTranspose_siteQubits eT' (segBuffer1 shT TT)).mp
            (fun _ hx ↦ hbuf1 hx) (w, b) hq
          rw [mem_siteQubits, Finset.mem_image] at h1
          obtain ⟨v, hv, heqv⟩ := h1
          subst heqv
          obtain ⟨t, d, ht1, ht2, hd1, hd2, rfl⟩ := (mem_segBuffer1 shT TT).mp hv
          rw [mem_siteQubits, mem_segBuffer1]
          refine ⟨t, d, ht1, ht2, hd1, hd2, ?_⟩
          have hsw := segOffsetPoint_transpose sh T t d
          simpa [shT, TT] using (congrArg Prod.swap hsw).symm
        have hbuf : errorSupport e' ⊆ siteQubits 2 (segBuffer sh T) :=
          hbuf1'.trans fun ⟨v, b⟩ hv ↦
            (mem_siteQubits (q := 2)).mpr
              (segBuffer1_subset_segBuffer sh T ((mem_siteQubits (q := 2)).mp hv))
        have hcards_e := hbij_set (toricTranspose e) (P0.segPortalSites sh T)
          (P0.segPortalSites shT TT) hport_iff
        rw [toricTranspose_invol] at hcards_e
        have hcards_e' := hbij_set eT' (segSites sh T) (segSites shT TT) hsite_iff
        refine ⟨e', hbuf, ?_, ?_, ?_, ?_⟩
        · funext ⟨⟨fx, fy⟩, k⟩
          rw [toricCode2DTTI_syndrome_transpose hL2 eT' fx fy k]
          have h := congrFun hsynT ((fy, fx), k)
          rw [h, toricCode2DTTI_syndrome_transpose hL2 e fy fx k]
        · intro ⟨v, b⟩ hv
          rw [Finset.mem_inter, mem_errorSupport, mem_siteQubits] at hv
          have hv' : (v.swap, 1 - b) ∈ errorSupport eT' ∩ siteQubits 2 (segSites shT TT) := by
            rw [Finset.mem_inter, mem_errorSupport, mem_siteQubits]
            exact ⟨hv.1, (hsite_iff v).mp hv.2⟩
          exact (PortalSpec.mem_segPortals P0 sh T).mpr
            ((hport_iff v).mpr ((mem_siteQubits (q := 2)).mp (hPT hv')))
        · rw [hsegP, one_mul, hcards_e'.1, hcards_e.2, hcards_e.1]
          exact hcardT
        · rw [hsegP, errorWeight_toricTranspose, ← errorWeight_toricTranspose e, hcards_e.2]
          simpa using hwtT


end Papers.arxiv_2606_18145
