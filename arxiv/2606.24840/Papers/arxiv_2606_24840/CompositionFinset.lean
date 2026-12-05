module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.IntervalReduction

/-!
# Finset-Level Watanabe Composition Step (Watanabe Proposition 4.4.1)

This module proves the finset-level Watanabe composition identity `watanabePreStepFinset_eq`
(Watanabe Prop. 4.4.1) and its projected form `watanabeStepFinset_eq` on finite subsets
`s ⊆ Finset.range (2 * n)` of cardinality at least `2`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_24840

open Finset

/-- The pre-projection step of Watanabe's inductive composition on a nonempty finset
`s ⊆ Finset.range (2 * n)` (before applying `colPi`). -/
def watanabePreStepFinset (n : ℕ) (s : Finset ℕ) (hs : s.Nonempty) : ℕ × Finset ℕ :=
  let a := s.max' hs
  let s' := s.erase a
  let k0 := (range (2 * n)).erase (paritySwap0 a)
  let cd := columnRMatrixFinset k0 s'
  let kb := columnRMatrixFinset (redFinset cd.1) cd.2
  let miss := range (2 * n) \ kb.1
  if hne : miss.Nonempty then
    (paritySwap0 (miss.min' hne), kb.2)
  else
    (0, kb.2)

/-- Definitional formula for `watanabePreStepFinset`. -/
theorem watanabePreStepFinset_def (n : ℕ) (s : Finset ℕ) (hs : s.Nonempty) :
    watanabePreStepFinset n s hs =
      let a := s.max' hs
      let s' := s.erase a
      let k0 := (range (2 * n)).erase (paritySwap0 a)
      let cd := columnRMatrixFinset k0 s'
      let kb := columnRMatrixFinset (redFinset cd.1) cd.2
      let miss := range (2 * n) \ kb.1
      if hne : miss.Nonempty then (paritySwap0 (miss.min' hne), kb.2) else (0, kb.2) := by rfl

/-- The full Watanabe composition on finsets (including the terminal `{0, 1} ↦ ∅` projection). -/
def watanabeStepFinset (n : ℕ) (s : Finset ℕ) (hs : s.Nonempty) : Finset ℕ :=
  let res := watanabePreStepFinset n s hs
  let b := insert res.1 res.2
  if b.card = 2 ∧ b = {0, 1} then ∅ else b

/-- Definitional formula for `watanabeStepFinset`. -/
theorem watanabeStepFinset_def (n : ℕ) (s : Finset ℕ) (hs : s.Nonempty) :
    watanabeStepFinset n s hs =
      let res := watanabePreStepFinset n s hs
      let b := insert res.1 res.2
      if b.card = 2 ∧ b = {0, 1} then ∅ else b := by rfl

private theorem watanabePreStepFinset_eq_of_miss {n x : ℕ} {s b : Finset ℕ}
    (hs : s.Nonempty) (hx : x < 2 * n)
    (hkb : let a := s.max' hs
      let cd := columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) (s.erase a)
      columnRMatrixFinset (redFinset cd.1) cd.2 = ((range (2 * n)).erase x, b)) :
    watanabePreStepFinset n s hs = (paritySwap0 x, b) := by
  have hdiff : range (2 * n) \ ((range (2 * n)).erase x) = {x} := by
    ext z; simp only [mem_sdiff, mem_range, mem_erase, mem_singleton]
    constructor
    · rintro ⟨hz, hnot⟩; by_contra hne; exact hnot ⟨hne, hz⟩
    · rintro rfl; exact ⟨hx, fun h ↦ h.1 rfl⟩
  have hne : (range (2 * n) \ ((range (2 * n)).erase x)).Nonempty :=
    hdiff ▸ singleton_nonempty x
  have hmin : (range (2 * n) \ ((range (2 * n)).erase x)).min' hne = x := by
    simp_rw [hdiff]; exact min'_singleton x
  rw [watanabePreStepFinset_def]
  dsimp only at hkb ⊢
  rw [hkb]; dsimp only
  split_ifs
  rw [hmin]

private theorem max'_mem_filter_Icc_nonempty {s' : Finset ℕ} {a : ℕ} (ha_pos : 0 < a)
    (ha : a - 1 ∈ s') :
    ((range a).filter fun z ↦ Icc z (a - 1) ⊆ s').Nonempty :=
  ⟨a - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), fun z hz ↦ by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hz
    have hzeq : z = a - 1 := le_antisymm h2 h1
    rwa [hzeq]⟩⟩

private theorem watanabePreStep_r_zero {n a : ℕ} (ha_lt : a < 2 * n) (ha_odd : ¬ Even a)
    (ha_pos : 0 < a) :
    let k0 := (range (2 * n)).erase (paritySwap0 a)
    let cd := columnRMatrixFinset k0 (range a)
    columnRMatrixFinset (redFinset cd.1) cd.2 = ((range (2 * n)).erase 0, {0}) := by
  have hpa : paritySwap0 a = a - 1 := paritySwap0_of_odd ha_odd
  dsimp only
  rw [hpa, columnRMatrixFinset_complement_prefix ha_pos ha_lt]
  have hred : redFinset (insert (2 * n - 1) (range (a - 1))) = {2 * n - 1} := by
    have hlt : ∀ z ∈ range (a - 1), z < 2 * n - 1 := fun z hz ↦ by
      rw [mem_range] at hz; omega
    have hpre : 2 * n - 1 - 1 ∉ range (a - 1) := by rw [mem_range]; omega
    have hrem : remFinset (insert (2 * n - 1) (range (a - 1))) = range (a - 1) := by
      rw [remFinset_insert_gt_not_pred hlt hpre,
        remFinset_range_of_even (by rw [Nat.even_iff] at ha_odd ⊢; omega)]
    rw [redFinset_def, hrem]
    ext z; simp only [mem_sdiff, mem_insert, mem_range, mem_singleton]; omega
  rw [hred, columnRMatrixFinset_complement_max (by omega : 1 ≤ 2 * n)]

/-- Exact formula for `watanabePreStepFinset n s hs` (Watanabe Prop. 4.4.1):
it returns `(b_top, b')` with all elements of `b'` strictly below `b_top`, whose union
`insert b_top b'` equals `{0, 1}` when `s.card` is even and `s = Finset.range s.card`,
and equals `redFinset s` otherwise. -/
theorem watanabePreStepFinset_eq {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (hs_sub : s ⊆ range (2 * n)) (hs_card : 2 ≤ s.card) :
    (∀ z ∈ (watanabePreStepFinset n s hs).2, z < (watanabePreStepFinset n s hs).1) ∧
      insert (watanabePreStepFinset n s hs).1 (watanabePreStepFinset n s hs).2 =
        if Even s.card ∧ s = range s.card then {0, 1} else redFinset s := by
  let a := s.max' hs
  let s' := s.erase a
  have ha_mem : a ∈ s := max'_mem s hs
  have ha_lt : a < 2 * n := mem_range.mp (hs_sub ha_mem)
  have hs'_lt : ∀ z ∈ s', z < a := fun z hz ↦
    lt_of_le_of_ne (le_max' s z (mem_of_mem_erase hz)) (mem_erase.mp hz).1
  have hs'_sub : s' ⊆ range (2 * n) := (erase_subset _ _).trans hs_sub
  by_cases hpa : paritySwap0 a ∉ s'
  · have hpa_lt : paritySwap0 a < 2 * n := (paritySwap0_lt_two_mul_iff _ _).mpr ha_lt
    have hs'_k0 : s' ⊆ (range (2 * n)).erase (paritySwap0 a) :=
      subset_erase.mpr ⟨hs'_sub, hpa⟩
    have hred_k0 : redFinset s' ⊆ (range (2 * n)).erase (paritySwap0 a) :=
      (redFinset_subset s').trans hs'_k0
    have hrem_s : remFinset s = remFinset s' := by
      rw [← insert_erase ha_mem]
      change remFinset (insert a s') = remFinset s'
      by_cases ha_ev : Even a
      · exact remFinset_insert_gt_even hs'_lt ha_ev
      · exact remFinset_insert_gt_not_pred hs'_lt (paritySwap0_of_odd ha_ev ▸ hpa)
    have hred_s : redFinset s = insert a (redFinset s') := by
      rw [redFinset_def, hrem_s, redFinset_def]
      ext z; simp only [mem_insert, mem_sdiff]
      constructor
      · rintro ⟨hzs, hzr⟩
        by_cases hza : z = a
        · exact Or.inl hza
        · exact Or.inr ⟨mem_erase.mpr ⟨hza, hzs⟩, hzr⟩
      · rintro (rfl | ⟨hzs', hzr⟩)
        · exact ⟨ha_mem, fun h ↦ absurd rfl (mem_erase.mp (remFinset_subset s' h)).1⟩
        · exact ⟨mem_of_mem_erase hzs', hzr⟩
    have hnot_range : ¬ (Even s.card ∧ s = range s.card) := by
      rintro ⟨hev, hrg⟩
      have ha_eq : a = s.card - 1 := by
        have h1 : s.card - 1 ∈ range s.card := mem_range.mpr (by omega)
        rw [← hrg] at h1
        have hle := le_max' s (s.card - 1) h1
        have hlt : a < s.card := mem_range.mp (hrg ▸ ha_mem)
        omega
      have ha_odd : ¬ Even a := by rw [ha_eq, Nat.even_iff] at *; omega
      have hpa_eq : paritySwap0 a = a - 1 := paritySwap0_of_odd ha_odd
      apply hpa
      rw [mem_erase, hrg, mem_range]; exact ⟨by omega, by omega⟩
    have hkb_eq :
        columnRMatrixFinset
          (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').1)
          (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').2 =
          ((range (2 * n)).erase (paritySwap0 a), redFinset s') := by
      rw [(columnRMatrixFinset_eq_swap_of_subset hs'_k0).2]
      exact (columnRMatrixFinset_eq_swap_of_subset hred_k0).1
    rw [watanabePreStepFinset_eq_of_miss hs hpa_lt hkb_eq, paritySwap0_involutive, hred_s]
    split_ifs
    exact ⟨fun z hz ↦ hs'_lt z (redFinset_subset s' hz), rfl⟩
  · push Not at hpa
    have ha_odd : ¬ Even a := fun ha_ev ↦ by
      have hpa_eq : paritySwap0 a = a + 1 := paritySwap0_of_even ha_ev
      have := hs'_lt _ hpa; omega
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ ha_odd (h0 ▸ Even.zero)
    have hpa_eq : paritySwap0 a = a - 1 := paritySwap0_of_odd ha_odd
    have ha1_mem : a - 1 ∈ s' := hpa_eq ▸ hpa
    let S := (range a).filter fun z ↦ Icc z (a - 1) ⊆ s'
    have hS_ne : S.Nonempty := max'_mem_filter_Icc_nonempty ha_pos ha1_mem
    let r := S.min' hS_ne
    have hr_mem := mem_filter.mp (S.min'_mem hS_ne)
    have hr_lt : r < a := mem_range.mp hr_mem.1
    have hr_sub : Icc r (a - 1) ⊆ s' := hr_mem.2
    by_cases hr0 : r = 0
    · have hs'_eq : s' = range a := by
        ext z; constructor
        · intro hz; exact mem_range.mpr (hs'_lt z hz)
        · intro hz; exact hr_sub (mem_Icc.mpr ⟨by omega, by have := mem_range.mp hz; omega⟩)
      have hs_eq : s = range (a + 1) := by
        rw [← insert_erase ha_mem]
        change insert a s' = range (a + 1)
        rw [hs'_eq]; ext z; simp only [mem_insert, mem_range]; omega
      have hcard_eq : s.card = a + 1 := by rw [hs_eq, card_range]
      have hev_card : Even s.card := by rw [hcard_eq, Nat.even_iff] at *; omega
      have hrg_eq : s = range s.card := by rw [hcard_eq, hs_eq]
      have hboth : Even s.card ∧ s = range s.card := ⟨hev_card, hrg_eq⟩
      have hkb_eq' :
          columnRMatrixFinset
            (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').1)
            (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').2 =
            ((range (2 * n)).erase 0, {0}) := by
        simpa [s', hs'_eq] using watanabePreStep_r_zero ha_lt ha_odd ha_pos
      rw [watanabePreStepFinset_eq_of_miss hs (by omega : 0 < 2 * n) hkb_eq']
      have hp0 : paritySwap0 0 = 1 := paritySwap0_of_even Even.zero
      rw [hp0]; split_ifs
      refine ⟨fun z hz ↦ by simp at hz; omega, by ext z; simp; tauto⟩
    · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have ha_ge3 : 3 ≤ a := by rw [Nat.even_iff] at ha_odd; omega
      have hr1_not : r - 1 ∉ s' := fun hmem ↦ by
        have hI : Icc (r - 1) (a - 1) ⊆ s' := fun z hz ↦ by
          rcases eq_or_lt_of_le (mem_Icc.mp hz).1 with hzr | hzr
          · rwa [← hzr]
          · exact hr_sub (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hz).2⟩)
        have hle := S.min'_le (r - 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), hI⟩)
        omega
      let u := s'.filter (· < r - 1)
      have hu_sub : u ⊆ range (r - 1) := fun z hz ↦ mem_range.mpr (mem_filter.mp hz).2
      have hu_lt : ∀ x ∈ u, x + 1 < r := fun x hx ↦ by have := mem_range.mp (hu_sub hx); omega
      have hs'_eq : s' = u ∪ Icc r (a - 1) := by
        ext z; simp only [u, mem_union, mem_filter, mem_Icc]
        constructor
        · intro hz
          by_cases hzr : z < r - 1
          · exact Or.inl ⟨hz, hzr⟩
          · have hlt := hs'_lt z hz
            have hne : z ≠ r - 1 := fun heq ↦ hr1_not (heq ▸ hz)
            exact Or.inr ⟨by omega, by omega⟩
        · rintro (⟨hz, _⟩ | hzI)
          · exact hz
          · exact hr_sub (mem_Icc.mpr hzI)
      have hs_eq : s = u ∪ Icc r a := by
        rw [← insert_erase ha_mem]
        change insert a s' = u ∪ Icc r a
        rw [hs'_eq]; ext z
        by_cases hzu : z ∈ u
        · simp [mem_insert, mem_union, hzu]
        · simp only [mem_insert, mem_union, mem_Icc, hzu, false_or]; omega
      have hnot_range : ¬ (Even s.card ∧ s = range s.card) := by
        rintro ⟨_, hrg⟩
        have hr1_s : r - 1 ∈ s := by
          have : a ∈ s := ha_mem; rw [hrg, mem_range] at this ⊢; omega
        exact hr1_not (mem_erase.mpr ⟨by omega, hr1_s⟩)
      have hcamel : columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s' =
          (u ∪ Icc (r - 1) (a - 2), (range (2 * n)).erase (r - 1)) := by
        rw [hpa_eq, hs'_eq]
        exact columnRMatrixFinset_camel hr_pos (by omega) (by omega) hu_lt
      let c := u ∪ Icc (r - 1) (a - 2)
      let d := (redFinset u).card + u.card
      have hu_sub_r : u ⊆ range r := hu_sub.trans (range_mono (by omega))
      have ha2_odd : ¬ Even (a - 2) := by rw [Nat.even_iff] at ha_odd ⊢; omega
      have hrem_c : remFinset c = remFinset u ∪ Icc (2 * (r - 1) - d) (a - 2) :=
        remFinset_union_Icc hu_sub (by omega) ha2_odd
      have hrem_s : remFinset s = remFinset u ∪ Icc (2 * r - d) a := by
        rw [hs_eq]; exact remFinset_union_Icc hu_sub_r (by omega) ha_odd
      have hd_bound : (Even r → d ≤ r) ∧ (¬ Even r → d ≤ r - 1) :=
        ⟨fun hr ↦ redFinset_add_card_le_of_subset_range_even hu_sub_r hr,
          fun hr ↦ redFinset_add_card_le_of_subset_range_even hu_sub
            (by rw [Nat.even_iff] at hr ⊢; omega)⟩
      have hd_le_r : d ≤ r := by
        by_cases hr : Even r
        · exact hd_bound.1 hr
        · exact (hd_bound.2 hr).trans (by omega)
      have hd_even : Even d := even_card_redFinset_add_card u
      let K := 2 * r - d
      have hK_def : 2 * r - d = K := rfl
      have hK_ge2 : 2 ≤ K := by
        rcases eq_or_lt_of_le hr_pos with hr1 | hr2
        · have := hd_bound.2 (hr1 ▸ (by decide : ¬ Even 1)); omega
        · omega
      have hK_even : Even K := by rcases hd_even with ⟨m, hm⟩; exact ⟨r - m, by omega⟩
      rw [show 2 * (r - 1) - d = K - 2 by omega] at hrem_c
      have hrem_u_sub : remFinset u ⊆ u := remFinset_subset u
      have hu_red_sub : redFinset u ⊆ range (r - 1) := (redFinset_subset u).trans hu_sub
      have hu_red_lt : ∀ x ∈ redFinset u, x + 1 < r := fun x hx ↦ hu_lt x (redFinset_subset u hx)
      have hdisj_u_r1 : Disjoint u (Icc (r - 1) (a - 2)) := disjoint_left.mpr fun z hzu hzI ↦ by
        have := mem_range.mp (hu_sub hzu); have := (mem_Icc.mp hzI).1; omega
      have hdisj_u_r : Disjoint u (Icc r a) := disjoint_left.mpr fun z hzu hzI ↦ by
        have := mem_range.mp (hu_sub hzu); have := (mem_Icc.mp hzI).1; omega
      by_cases hKa : a < K
      · have hrem_c_eq : remFinset c = remFinset u := by
          rw [hrem_c, Icc_eq_empty_of_lt (by omega), union_empty]
        have hrem_s_eq : remFinset s = remFinset u := by
          rw [hrem_s, Icc_eq_empty_of_lt (by omega), union_empty]
        have hred_c_eq : redFinset c = redFinset u ∪ Icc (r - 1) (a - 2) := by
          rw [redFinset_def, hrem_c_eq, redFinset_def]
          ext z; simp only [c, mem_sdiff, mem_union]
          refine ⟨fun ⟨h1, hnr⟩ ↦ h1.elim (fun h ↦ Or.inl ⟨h, hnr⟩) Or.inr,
            fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩)
              (fun hzI ↦ ⟨Or.inr hzI, fun h ↦ disjoint_left.mp hdisj_u_r1 (hrem_u_sub h) hzI⟩)⟩
        have hred_s_eq : redFinset s = redFinset u ∪ Icc r a := by
          rw [redFinset_def, hrem_s_eq, hs_eq, redFinset_def]
          ext z; simp only [mem_sdiff, mem_union]
          refine ⟨fun ⟨h1, hnr⟩ ↦ h1.elim (fun h ↦ Or.inl ⟨h, hnr⟩) Or.inr,
            fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩)
              (fun hzI ↦ ⟨Or.inr hzI, fun h ↦ disjoint_left.mp hdisj_u_r (hrem_u_sub h) hzI⟩)⟩
        have hstep2 := columnRMatrixFinset_camel_inv (m := 2 * n) hr_pos (by omega : r ≤ a - 1)
          (by omega : a - 1 < 2 * n) hu_red_lt
        rw [show a - 1 - 1 = a - 2 by omega] at hstep2
        have hkb_eq :
            columnRMatrixFinset
              (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').1)
              (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').2 =
              ((range (2 * n)).erase (a - 1), redFinset u ∪ Icc r (a - 1)) := by
          rw [hcamel]; dsimp only
          change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
          rwa [hred_c_eq]
        rw [watanabePreStepFinset_eq_of_miss hs (by omega : a - 1 < 2 * n) hkb_eq]
        have ha1_even : Even (a - 1) := by rw [Nat.even_iff] at ha_odd ⊢; omega
        rw [paritySwap0_of_even ha1_even, show a - 1 + 1 = a by omega]
        split_ifs
        rw [hred_s_eq]
        refine ⟨fun z hz ↦ ?_, ?_⟩
        · rcases mem_union.mp hz with hzu | hzI
          · exact (mem_range.mp (hu_red_sub hzu)).trans (by omega)
          · have := mem_Icc.mp hzI; omega
        · ext z; by_cases hzu : z ∈ redFinset u
          · simp [mem_insert, mem_union, hzu]
          · simp only [mem_insert, mem_union, mem_Icc, hzu, false_or]; omega
      · have hKa_le : K ≤ a := not_lt.mp hKa
        have hKa_odd : K + 1 ≤ a := by rw [Nat.even_iff] at hK_even ha_odd; omega
        by_cases hKr : K = r
        · have hr_even : Even r := hKr ▸ hK_even
          have hr_ge2 : 2 ≤ r := by rw [Nat.even_iff] at hr_even; omega
          have hr2_mem : r - 2 ∈ redFinset u := by
            have hr2_even : Even (r - 2) := by rw [Nat.even_iff] at hr_even ⊢; omega
            have hr2_u : r - 2 ∈ u := by
              by_contra hnot
              have hus : u ⊆ range (r - 2) := fun z hz ↦ by
                have := mem_range.mp (hu_sub hz)
                have hne : z ≠ r - 2 := fun h ↦ hnot (h ▸ hz)
                exact mem_range.mpr (by omega)
              have := redFinset_add_card_le_of_subset_range_even hus hr2_even; omega
            have hr2_not_rem : r - 2 ∉ remFinset u := fun h ↦ by
              rw [← paritySwap0_mem_remFinset_iff, paritySwap0_of_even hr2_even,
                show r - 2 + 1 = r - 1 by omega] at h
              exact absurd (mem_range.mp (hu_sub (hrem_u_sub h))) (lt_irrefl _)
            rw [redFinset_def]; exact mem_sdiff.mpr ⟨hr2_u, hr2_not_rem⟩
          have hred_c_eq : redFinset c = (redFinset u).erase (r - 2) := by
            rw [redFinset_def, hrem_c, hKr, redFinset_def]
            ext z; simp only [c, mem_sdiff, mem_union, mem_Icc, mem_erase]
            constructor
            · rintro ⟨hzu | hzI, hnr⟩
              · exact ⟨fun h ↦ hnr (Or.inr ⟨by omega, by omega⟩), hzu, fun h ↦ hnr (Or.inl h)⟩
              · exact absurd (Or.inr ⟨by omega, hzI.2⟩) hnr
            · rintro ⟨hne, hzu, hnr⟩
              have := mem_range.mp (hu_sub hzu)
              exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ hne (by omega)⟩
          have hred_s_eq : redFinset s = redFinset u := by
            rw [redFinset_def, hrem_s, hK_def, hKr, hs_eq, redFinset_def]
            ext z; simp only [mem_sdiff, mem_union, mem_Icc]
            constructor
            · rintro ⟨hzu | hzI, hnr⟩
              · exact ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
              · exact absurd (Or.inr hzI) hnr
            · rintro ⟨hzu, hnr⟩
              have := mem_range.mp (hu_sub hzu)
              exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
          have hred_sub_k : redFinset c ⊆ (range (2 * n)).erase (r - 1) := by
            rw [hred_c_eq]; intro z hz
            have := mem_range.mp (hu_red_sub (mem_of_mem_erase hz))
            exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
          have hkb_eq :
              columnRMatrixFinset
                (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').1)
                (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').2 =
                ((range (2 * n)).erase (r - 1), (redFinset u).erase (r - 2)) := by
            rw [hcamel]; dsimp only
            change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
            rw [(columnRMatrixFinset_eq_swap_of_subset hred_sub_k).1, hred_c_eq]
          rw [watanabePreStepFinset_eq_of_miss hs (by omega : r - 1 < 2 * n) hkb_eq]
          have hr1_odd : ¬ Even (r - 1) := by rw [Nat.even_iff] at hr_even ⊢; omega
          rw [paritySwap0_of_odd hr1_odd, show r - 1 - 1 = r - 2 by omega]
          split_ifs
          rw [hred_s_eq]
          refine ⟨fun z hz ↦ ?_, insert_erase hr2_mem⟩
          have := mem_range.mp (hu_red_sub (mem_of_mem_erase hz))
          have := (mem_erase.mp hz).1; omega
        · by_cases hKr1 : K = r + 1
          · have hr_odd : ¬ Even r := by
              rw [hKr1] at hK_even; rw [Nat.even_iff] at hK_even ⊢; omega
            have hr1_even : Even (r - 1) := by rw [Nat.even_iff] at hr_odd ⊢; omega
            have hred_c_eq : redFinset c = redFinset u := by
              rw [redFinset_def, hrem_c, hKr1, show r + 1 - 2 = r - 1 by omega, redFinset_def]
              ext z; simp only [c, mem_sdiff, mem_union, mem_Icc]
              constructor
              · rintro ⟨hzu | hzI, hnr⟩
                · exact ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
                · exact absurd (Or.inr hzI) hnr
              · rintro ⟨hzu, hnr⟩
                have := mem_range.mp (hu_sub hzu)
                exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
            have hred_s_eq : redFinset s = insert r (redFinset u) := by
              rw [redFinset_def, hrem_s, hK_def, hKr1, hs_eq, redFinset_def]
              ext z; simp only [mem_insert, mem_sdiff, mem_union, mem_Icc]
              constructor
              · rintro ⟨hzu | hzI, hnr⟩
                · exact Or.inr ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
                · exact Or.inl (by omega)
              · rintro (rfl | ⟨hzu, hnr⟩)
                · refine ⟨Or.inr ⟨le_rfl, by omega⟩, fun h ↦ h.elim (fun hu_r ↦ ?_) (by omega)⟩
                  exact absurd (mem_range.mp (hu_sub (hrem_u_sub hu_r))) (by omega)
                · have := mem_range.mp (hu_sub hzu)
                  exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
            have hred_sub_k : redFinset c ⊆ (range (2 * n)).erase (r - 1) := by
              rw [hred_c_eq]; intro z hz
              have := mem_range.mp (hu_red_sub hz)
              exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
            have hkb_eq :
                columnRMatrixFinset
                  (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').1)
                  (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').2 =
                  ((range (2 * n)).erase (r - 1), redFinset u) := by
              rw [hcamel]; dsimp only
              change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
              rw [(columnRMatrixFinset_eq_swap_of_subset hred_sub_k).1, hred_c_eq]
            rw [watanabePreStepFinset_eq_of_miss hs (by omega : r - 1 < 2 * n) hkb_eq]
            rw [paritySwap0_of_even hr1_even, show r - 1 + 1 = r by omega]
            split_ifs
            rw [hred_s_eq]
            exact ⟨fun z hz ↦ (mem_range.mp (hu_red_sub hz)).trans (by omega), rfl⟩
          · have hred_c_eq : redFinset c = redFinset u ∪ Icc (r - 1) (K - 3) := by
              rw [redFinset_def, hrem_c, redFinset_def]
              ext z; simp only [c, mem_sdiff, mem_union, mem_Icc]
              constructor
              · rintro ⟨hzu | hzI, hnr⟩
                · exact Or.inl ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
                · exact Or.inr ⟨hzI.1, by omega⟩
              · rintro (⟨hzu, hnr⟩ | hzI)
                · have := mem_range.mp (hu_sub hzu)
                  exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
                · refine ⟨Or.inr ⟨hzI.1, by omega⟩, fun h ↦ h.elim (fun hu_r ↦ ?_) (by omega)⟩
                  have := mem_range.mp (hu_sub (hrem_u_sub hu_r)); omega
            have hred_s_eq : redFinset s = redFinset u ∪ Icc r (K - 1) := by
              rw [redFinset_def, hrem_s, hs_eq, redFinset_def]
              ext z; simp only [mem_sdiff, mem_union, mem_Icc]
              constructor
              · rintro ⟨hzu | hzI, hnr⟩
                · exact Or.inl ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
                · exact Or.inr ⟨hzI.1, by omega⟩
              · rintro (⟨hzu, hnr⟩ | hzI)
                · have := mem_range.mp (hu_sub hzu)
                  exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
                · refine ⟨Or.inr ⟨hzI.1, by omega⟩, fun h ↦ h.elim (fun hu_r ↦ ?_) (by omega)⟩
                  have := mem_range.mp (hu_sub (hrem_u_sub hu_r)); omega
            have hstep2 := columnRMatrixFinset_camel_inv (m := 2 * n) hr_pos (by omega : r ≤ K - 2)
              (by omega : K - 2 < 2 * n) hu_red_lt
            rw [show K - 2 - 1 = K - 3 by omega] at hstep2
            have hkb_eq :
                columnRMatrixFinset
                  (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').1)
                  (columnRMatrixFinset ((range (2 * n)).erase (paritySwap0 a)) s').2 =
                  ((range (2 * n)).erase (K - 2), redFinset u ∪ Icc r (K - 2)) := by
              rw [hcamel]; dsimp only
              change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
              rwa [hred_c_eq]
            rw [watanabePreStepFinset_eq_of_miss hs (by omega : K - 2 < 2 * n) hkb_eq]
            have hK2_even : Even (K - 2) := by rw [Nat.even_iff] at hK_even ⊢; omega
            rw [paritySwap0_of_even hK2_even, show K - 2 + 1 = K - 1 by omega]
            split_ifs
            rw [hred_s_eq]
            refine ⟨fun z hz ↦ ?_, ?_⟩
            · rcases mem_union.mp hz with hzu | hzI
              · exact (mem_range.mp (hu_red_sub hzu)).trans (by omega)
              · have := mem_Icc.mp hzI; omega
            · ext z; by_cases hzu : z ∈ redFinset u
              · simp [mem_insert, mem_union, hzu]
              · simp only [mem_insert, mem_union, mem_Icc, hzu, false_or]; omega

/-- Evaluation of `watanabeStepFinset n s hs`: it coincides with `redFinset s` for every
`s ⊆ Finset.range (2 * n)` with `2 ≤ s.card`. -/
theorem watanabeStepFinset_eq {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (hs_sub : s ⊆ range (2 * n)) (hs_card : 2 ≤ s.card) :
    watanabeStepFinset n s hs = redFinset s := by
  have ⟨_, hpre⟩ := watanabePreStepFinset_eq hs hs_sub hs_card
  rw [watanabeStepFinset_def]
  dsimp only
  rw [hpre]
  by_cases h1 : Even s.card ∧ s = range s.card
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    have hcard01 : ({0, 1} : Finset ℕ).card = 2 ∧ ({0, 1} : Finset ℕ) = {0, 1} := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcard01 h]
    exact ((redFinset_eq_empty_iff s).mpr h1).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    split_ifs with h2
    · exact absurd h2.2 (not_redFinset_eq_zero_one s)
    · rfl

end Papers.arxiv_2606_24840
