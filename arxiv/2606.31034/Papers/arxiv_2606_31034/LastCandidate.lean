module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Olivares, Gonzalo Navarro,
   "Practical Linear-Time Computation of Smallest Suffixient Sets", arXiv:2606.31034,
   https://arxiv.org/abs/2606.31034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31034.Defs
public import Mathlib.Data.Finset.Max

/-!
# Proposition 1: Rightmost Box Maxima and Last `c`-Candidates

This module proves Proposition 1 (`\label{prop:last-candidate}`, `main.tex:208-221`) of
Francisco Olivares and Gonzalo Navarro, *Practical Linear-Time Computation of Smallest Suffixient
Sets* (`arXiv:2606.31034`), showing that for any `c`-run break `i_h`, the Eq. (1) condition
$$i_h = \max\{i \in B_{i_h, c} \mid \mathrm{LCP}_r[i] = \max \mathrm{LCP}_r[B_{i_h, c}]\}$$
holds if and only if `i_h` is a *last `c`-candidate* (Definition 2).

## Main results

- `Papers.arxiv_2606_31034.isRightmostBoxMax_iff_eq_max'`: equivalence between
  `IsRightmostBoxMax` and the literal `Finset.max'` formulation of Eq. (1).
- `Papers.arxiv_2606_31034.isRightmostBoxMax_iff_isLastCCandidate`: Proposition 1 in full
  generality for any array `L : List ℕ` and strictly increasing list of run-break positions `bs`.
- `Papers.arxiv_2606_31034.isRightmostBoxMax_iff_isLastCCandidate_text`: Proposition 1
  specialized to the `c`-run breaks of `\mathrm{BWT}_r(T)` and `\mathrm{LCP}_r(T)`.
- `Papers.arxiv_2606_31034.lastCandidateSet_eq_rightmostBoxMaxSet`: equality of the text-position
  sets selected by last `c`-candidates and by Eq. (1).
-/

public section

namespace Papers.arxiv_2606_31034

/-! ## Structural lemmas on LCP boxes -/

/-- If `j ∈ box L i` and `L[j]! = L[i]!`, then `j` and `i` have the same left box endpoint. -/
theorem boxLeft_eq_of_mem_box_of_eq (L : List ℕ) {i j : ℕ}
    (hi : i < L.length) (hj : j ∈ box L i) (heq : L[j]! = L[i]!) :
    boxLeft L j = boxLeft L i := by
  obtain ⟨hl, hr⟩ := (mem_box_iff L hi j).mp hj
  refine (boxLeft_eq_iff L j (boxLeft L i)).mpr ⟨hl, ?_, ?_⟩
  · intro t hlt htj
    rw [heq]
    exact getElem!_le_of_mem_box L hi ((mem_box_iff L hi t).mpr ⟨hlt, lt_of_le_of_lt htj hr⟩)
  · intro hpos
    rw [heq]
    exact getElem!_boxLeft_sub_one_lt L hpos

/-- If `j ∈ box L i` and `L[j]! = L[i]!`, then `j` and `i` have the same `nsv`. -/
theorem nsv_eq_of_mem_box_of_eq (L : List ℕ) {i j : ℕ}
    (hi : i < L.length) (hj : j ∈ box L i) (heq : L[j]! = L[i]!) :
    nsv L j = nsv L i := by
  obtain ⟨hl, hr⟩ := (mem_box_iff L hi j).mp hj
  have hjn : j < L.length := lt_of_lt_of_le hr (nsv_le_length L i)
  refine (nsv_eq_iff L hjn (nsv L i)).mpr ⟨hr, nsv_le_length L i, ?_, ?_⟩
  · intro t hjt htr
    rw [heq]
    exact getElem!_le_of_mem_box L hi ((mem_box_iff L hi t).mpr ⟨le_trans hl hjt, htr⟩)
  · intro hlt
    rw [heq]
    exact getElem!_nsv_lt L hlt

/-- If `j ∈ box L i` and `L[j]! = L[i]!`, then `j` and `i` have the same right box endpoint. -/
theorem boxRight_eq_of_mem_box_of_eq (L : List ℕ) {i j : ℕ}
    (hi : i < L.length) (hj : j ∈ box L i) (heq : L[j]! = L[i]!) :
    boxRight L j = boxRight L i := by
  rw [boxRight_eq_nsv_sub_one, boxRight_eq_nsv_sub_one, nsv_eq_of_mem_box_of_eq L hi hj heq]

/-- If `j ∈ box L i` and `L[j]! = L[i]!`, then `box L j = box L i`. -/
theorem box_eq_of_mem_box_of_eq (L : List ℕ) {i j : ℕ}
    (hi : i < L.length) (hj : j ∈ box L i) (heq : L[j]! = L[i]!) :
    box L j = box L i := by
  rw [box_eq_Icc, box_eq_Icc, boxLeft_eq_of_mem_box_of_eq L hi hj heq,
    boxRight_eq_of_mem_box_of_eq L hi hj heq]

/-- If `p < q < L.length` and `L[q]! < L[p]!`, then `boxRight L p < q`. -/
theorem boxRight_lt_of_lt_of_gt (L : List ℕ) {p q : ℕ}
    (hp : p < L.length) (hpq : p < q) (hq : q < L.length) (hgt : L[q]! < L[p]!) :
    boxRight L p < q := by
  rw [boxRight_lt_iff_nsv_le L hp]
  exact (nsv_le_iff L hp (le_of_lt hq)).mpr (Or.inr ⟨q, hpq, le_rfl, hq, hgt⟩)

/-! ## Literal `Finset.max'` formulation of Equation (1) -/

/-- The literal Equation (1) characterization using `Finset.max'`:
for `i ∈ bs` with `i < L.length`, `IsRightmostBoxMax L bs i` holds iff `i` equals the maximum
index in `B_{i, c}` attaining `max L[B_{i, c}]`. -/
theorem isRightmostBoxMax_iff_eq_max' (L : List ℕ) (bs : List ℕ) {i : ℕ}
    (hi_mem : i ∈ bs) (hi_lt : i < L.length) :
    let B := boxCRunBreaks L bs i
    have hBne : B.Nonempty :=
      ⟨i, (mem_boxCRunBreaks_iff L bs i i).mpr ⟨hi_mem, self_mem_box L hi_lt⟩⟩
    let M := (B.image (fun j => L[j]!)).max' (hBne.image _)
    let MaxSet := B.filter (fun j => L[j]! = M)
    have hMaxNe : MaxSet.Nonempty := by
      have hMmem : M ∈ B.image (fun j => L[j]!) := Finset.max'_mem _ _
      obtain ⟨j, hjB, hjM⟩ := Finset.mem_image.mp hMmem
      exact ⟨j, Finset.mem_filter.mpr ⟨hjB, hjM⟩⟩
    IsRightmostBoxMax L bs i ↔ i = MaxSet.max' hMaxNe := by
  intro B hBne M MaxSet hMaxNe
  have hiB : i ∈ B := (mem_boxCRunBreaks_iff L bs i i).mpr ⟨hi_mem, self_mem_box L hi_lt⟩
  have hM_ge : ∀ j ∈ B, L[j]! ≤ M := fun j hj =>
    Finset.le_max' (B.image (fun t => L[t]!)) _ (Finset.mem_image_of_mem _ hj)
  have hM_mem : ∃ j ∈ B, L[j]! = M := by
    obtain ⟨j, hjB, hjM⟩ := Finset.mem_image.mp (Finset.max'_mem (B.image (fun t => L[t]!)) _)
    exact ⟨j, hjB, hjM⟩
  constructor
  · rintro ⟨_, hle, hright⟩
    have hLiM : L[i]! = M := by
      apply le_antisymm (hM_ge i hiB)
      obtain ⟨j, hjB, hjM⟩ := hM_mem
      rw [← hjM]
      exact hle j hjB
    apply le_antisymm
    · exact Finset.le_max' MaxSet i (Finset.mem_filter.mpr ⟨hiB, hLiM⟩)
    · refine Finset.max'_le MaxSet hMaxNe i fun j hj => ?_
      obtain ⟨hjB, hjM⟩ := Finset.mem_filter.mp hj
      exact hright j hjB (hjM.trans hLiM.symm)
  · intro heq
    have hiMax : i ∈ MaxSet := heq ▸ Finset.max'_mem MaxSet hMaxNe
    have hLiM : L[i]! = M := (Finset.mem_filter.mp hiMax).2
    refine ⟨hi_mem, fun j hjB => hLiM.symm ▸ hM_ge j hjB, fun j hjB hjEq => ?_⟩
    rw [heq]
    exact Finset.le_max' MaxSet j (Finset.mem_filter.mpr ⟨hjB, hjEq.trans hLiM⟩)

/-! ## Proposition 1 -/

private theorem pairwise_lt_getElem_lt {bs : List ℕ} (hsorted : bs.Pairwise (· < ·))
    {a b : ℕ} (hab : a < b) (hb : b < bs.length) :
    bs[a]'(Nat.lt_trans hab hb) < bs[b]'hb :=
  List.pairwise_iff_getElem.mp hsorted a b (Nat.lt_trans hab hb) hb hab

private theorem pairwise_lt_getElem_le {bs : List ℕ} (hsorted : bs.Pairwise (· < ·))
    {a b : ℕ} (hab : a ≤ b) (hb : b < bs.length) :
    bs[a]'(Nat.lt_of_le_of_lt hab hb) ≤ bs[b]'hb := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (pairwise_lt_getElem_lt hsorted hlt hb)

private theorem isCCandidateAt_succ_eq (L : List ℕ) (bs : List ℕ) {h : ℕ}
    (h1 : h + 1 < bs.length) :
    isCCandidateAt L bs (h + 1) =
      (decide (bs[h]'(by omega) < boxLeft L (bs[h + 1]'h1)) ||
        (decide (bs[h + 1]'h1 ≤ boxRight L (bs[h]'(by omega))) && isCCandidateAt L bs h)) :=
  isCCandidateAt_succ L bs h1

/-- **Proposition 1** (`\label{prop:last-candidate}`, `main.tex:208-221`), general array form:
for any array `L : List ℕ`, strictly increasing list `bs` of positions in `[0, L.length)`, and
index `h < bs.length`, `bs[h]` satisfies Equation (1) (`IsRightmostBoxMax L bs bs[h]`) if and
only if `bs[h]` is a *last `c`-candidate* (`IsLastCCandidate L bs h`). -/
theorem isRightmostBoxMax_iff_isLastCCandidate
    (L : List ℕ) (bs : List ℕ) (hsorted : bs.Pairwise (· < ·))
    (hlt : ∀ j ∈ bs, j < L.length) {h : ℕ} (hh : h < bs.length) :
    IsRightmostBoxMax L bs (bs[h]'hh) ↔ IsLastCCandidate L bs h := by
  classical
  have hih_lt : bs[h]'hh < L.length := hlt _ (List.getElem_mem hh)
  constructor
  · -- (⇒) Suppose `bs[h]` is the rightmost maximizer of `L` in `B_{bs[h], c}`.
    rintro ⟨_, hmax, hright⟩
    -- Step 1: No run break `bs[h + 1]` lies inside `box L bs[h]`, so `h` satisfies the last
    -- condition of Definition 2.
    have hlast : ∀ hnext : h + 1 < bs.length, boxRight L (bs[h]'hh) < bs[h + 1]'hnext := by
      intro hnext
      by_contra hle
      push Not at hle
      have hgt : bs[h]'hh < bs[h + 1]'hnext :=
        pairwise_lt_getElem_lt hsorted (Nat.lt_succ_self h) hnext
      have hmem_box : bs[h + 1]'hnext ∈ box L (bs[h]'hh) :=
        (mem_box_iff L hih_lt _).mpr
          ⟨le_trans (boxLeft_le L _) (le_of_lt hgt),
            (le_boxRight_iff_lt_nsv L hih_lt).mp hle⟩
      have hmem_B : bs[h + 1]'hnext ∈ boxCRunBreaks L bs (bs[h]'hh) :=
        (mem_boxCRunBreaks_iff L bs _ _).mpr ⟨List.getElem_mem hnext, hmem_box⟩
      have hge : L[bs[h]'hh]! ≤ L[bs[h + 1]'hnext]! := getElem!_le_of_mem_box L hih_lt hmem_box
      have hle_val : L[bs[h + 1]'hnext]! ≤ L[bs[h]'hh]! := hmax _ hmem_B
      have hpos_le : bs[h + 1]'hnext ≤ bs[h]'hh := hright _ hmem_B (le_antisymm hle_val hge)
      omega
    -- Step 2: Find the leftmost index `a ≤ h` with `bs[a] ∈ box L bs[h]`.
    have hex : ∃ a, ∃ ha : a < bs.length, bs[a]'ha ∈ box L (bs[h]'hh) :=
      ⟨h, hh, self_mem_box L hih_lt⟩
    let a := Nat.find hex
    have ha_spec : ∃ ha : a < bs.length, bs[a]'ha ∈ box L (bs[h]'hh) := Nat.find_spec hex
    obtain ⟨ha_lt, ha_box⟩ := ha_spec
    have ha_le_h : a ≤ h := Nat.find_min' hex ⟨hh, self_mem_box L hih_lt⟩
    -- Every `t ∈ [a, h]` lies in `box L bs[h]` and shares the exact same `L` value and box.
    have hbox_eq : ∀ t (ht : t < bs.length), a ≤ t → t ≤ h →
        boxLeft L (bs[t]'ht) = boxLeft L (bs[h]'hh) ∧
          boxRight L (bs[t]'ht) = boxRight L (bs[h]'hh) := by
      intro t ht hat hth
      have hal : boxLeft L (bs[h]'hh) ≤ bs[a]'ha_lt := ((mem_box_iff L hih_lt _).mp ha_box).1
      have hbst_ge : bs[a]'ha_lt ≤ bs[t]'ht := pairwise_lt_getElem_le hsorted hat ht
      have hbst_le : bs[t]'ht ≤ bs[h]'hh := pairwise_lt_getElem_le hsorted hth hh
      have ht_box : bs[t]'ht ∈ box L (bs[h]'hh) :=
        (mem_box_iff L hih_lt _).mpr
          ⟨le_trans hal hbst_ge, lt_of_le_of_lt hbst_le (lt_nsv L hih_lt)⟩
      have ht_B : bs[t]'ht ∈ boxCRunBreaks L bs (bs[h]'hh) :=
        (mem_boxCRunBreaks_iff L bs _ _).mpr ⟨List.getElem_mem ht, ht_box⟩
      have hEq : L[bs[t]'ht]! = L[bs[h]'hh]! :=
        le_antisymm (hmax _ ht_B) (getElem!_le_of_mem_box L hih_lt ht_box)
      exact ⟨boxLeft_eq_of_mem_box_of_eq L hih_lt ht_box hEq,
        boxRight_eq_of_mem_box_of_eq L hih_lt ht_box hEq⟩
    -- Step 3: `bs[a]` is a `c`-candidate.
    have ha_cand : isCCandidateAt L bs a = true := by
      cases ha_eq : a with
      | zero =>
        rw [isCCandidateAt_zero]
        exact decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le _) hh)
      | succ a' =>
        have ha'_lt : a' < a := by omega
        have hnot_box : ¬(bs[a']'(by omega) ∈ box L (bs[h]'hh)) := by
          intro hmem
          exact Nat.find_min hex ha'_lt ⟨by omega, hmem⟩
        have hlt_right : bs[a']'(by omega) < nsv L (bs[h]'hh) := by
          have h1 : bs[a']'(by omega) < bs[h]'hh := pairwise_lt_getElem_lt hsorted (by omega) hh
          exact lt_trans h1 (lt_nsv L hih_lt)
        have hlt_left : bs[a']'(by omega) < boxLeft L (bs[h]'hh) := by
          by_contra hge
          push Not at hge
          exact hnot_box ((mem_box_iff L hih_lt _).mpr ⟨hge, hlt_right⟩)
        have hbl : boxLeft L (bs[a' + 1]'(ha_eq ▸ ha_lt)) = boxLeft L (bs[h]'hh) :=
          (hbox_eq (a' + 1) (ha_eq ▸ ha_lt) (by omega) (by omega)).1
        rw [isCCandidateAt_succ_eq L bs (ha_eq ▸ ha_lt), hbl]
        simp [hlt_left]
    -- Step 4: Forward propagation from `a` to `h`.
    have hprop : ∀ d, a + d ≤ h → isCCandidateAt L bs (a + d) = true := by
      intro d
      induction d with
      | zero => intro _; simpa using ha_cand
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have h1 : a + d + 1 < bs.length := by omega
        have hbr : boxRight L (bs[a + d]'(by omega)) = boxRight L (bs[h]'hh) :=
          (hbox_eq (a + d) (by omega) (by omega) (by omega)).2
        have hle_br : bs[a + d + 1]'h1 ≤ boxRight L (bs[a + d]'(by omega)) := by
          rw [hbr]
          exact le_trans (pairwise_lt_getElem_le hsorted hd hh) (le_boxRight L hih_lt)
        rw [show a + (d + 1) = (a + d) + 1 by omega, isCCandidateAt_succ_eq L bs h1]
        simp [hle_br, hprev]
    have hh_cand : isCCandidateAt L bs h = true := by
      have := hprop (h - a) (by omega)
      rwa [Nat.add_sub_of_le ha_le_h] at this
    -- Assemble `IsLastCCandidate`.
    exact (isLastCCandidate_iff L bs h).mpr ⟨hh, hh_cand, hlast⟩
  · -- (⇐) Contrapositive: suppose `bs[h]` is a last `c`-candidate.
    intro hlc
    obtain ⟨_, hcand, hlast⟩ := (isLastCCandidate_iff L bs h).mp hlc
    -- Every element of `boxCRunBreaks L bs bs[h]` has index ≤ `h`, hence position ≤ `bs[h]`.
    have hle_all : ∀ j ∈ boxCRunBreaks L bs (bs[h]'hh), j ≤ bs[h]'hh := by
      intro j hj
      obtain ⟨hj_bs, hj_box⟩ := (mem_boxCRunBreaks_iff L bs _ j).mp hj
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj_bs
      rcases le_or_gt m h with hmh | hhm
      · exact pairwise_lt_getElem_le hsorted hmh hh
      · exfalso
        have hnext : h + 1 < bs.length := by omega
        have h1 : boxRight L (bs[h]'hh) < bs[h + 1]'hnext := hlast hnext
        have h2 : bs[h + 1]'hnext ≤ bs[m]'hm := pairwise_lt_getElem_le hsorted (by omega) hm
        have h3 : bs[m]'hm ≤ boxRight L (bs[h]'hh) :=
          (le_boxRight_iff_lt_nsv L hih_lt).mpr ((mem_box_iff L hih_lt _).mp hj_box).2
        omega
    refine ⟨List.getElem_mem hh, ?_, fun j hj _ => hle_all j hj⟩
    -- Prove `L[j]! ≤ L[bs[h]]!` for all `j ∈ B_{bs[h], c}` by contradiction.
    intro j hj
    by_contra hgt
    push Not at hgt
    obtain ⟨hj_bs, hj_box⟩ := (mem_boxCRunBreaks_iff L bs _ j).mp hj
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj_bs
    have hmh : m < h := by
      have hle_j : bs[m]'hm ≤ bs[h]'hh := hle_all (bs[m]'hm) hj
      rcases lt_trichotomy m h with hlt' | rfl | hgt'
      · exact hlt'
      · omega
      · have := pairwise_lt_getElem_lt hsorted hgt' hm
        omega
    -- Let `p` be the largest index `< h` with `bs[p] ∈ box L bs[h]` and `L[bs[h]]! < L[bs[p]]!`.
    let S := (Finset.range h).filter (fun r =>
      ∃ hr : r < bs.length, bs[r]'hr ∈ box L (bs[h]'hh) ∧ L[bs[h]'hh]! < L[bs[r]'hr]!)
    have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmh, hm, hj_box, hgt⟩⟩
    let p := S.max' hSne
    have hp_mem : p ∈ S := Finset.max'_mem S hSne
    obtain ⟨hp_range, hp_lt, hp_box, hp_gt⟩ := Finset.mem_filter.mp hp_mem
    have hph : p < h := Finset.mem_range.mp hp_range
    -- For every `t ∈ [p + 1, h]`, `bs[t] ∈ box L bs[h]` and `L[bs[t]]! = L[bs[h]]!`.
    have heq_right : ∀ t (ht : t < bs.length), p + 1 ≤ t → t ≤ h →
        L[bs[t]'ht]! = L[bs[h]'hh]! ∧ boxLeft L (bs[t]'ht) = boxLeft L (bs[h]'hh) := by
      intro t ht hpt hth
      have hpl : boxLeft L (bs[h]'hh) ≤ bs[p]'hp_lt := ((mem_box_iff L hih_lt _).mp hp_box).1
      have ht_box : bs[t]'ht ∈ box L (bs[h]'hh) :=
        (mem_box_iff L hih_lt _).mpr
          ⟨le_trans hpl (pairwise_lt_getElem_le hsorted (by omega) ht),
            lt_of_le_of_lt (pairwise_lt_getElem_le hsorted hth hh) (lt_nsv L hih_lt)⟩
      have hge_t : L[bs[h]'hh]! ≤ L[bs[t]'ht]! := getElem!_le_of_mem_box L hih_lt ht_box
      have hle_t : L[bs[t]'ht]! ≤ L[bs[h]'hh]! := by
        by_contra hgt_t
        push Not at hgt_t
        rcases eq_or_lt_of_le hth with rfl | hth_lt
        · omega
        · have ht_S : t ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hth_lt, ht, ht_box, hgt_t⟩
          have htp : t ≤ p := Finset.le_max' S t ht_S
          omega
      have hEq : L[bs[t]'ht]! = L[bs[h]'hh]! := le_antisymm hle_t hge_t
      exact ⟨hEq, boxLeft_eq_of_mem_box_of_eq L hih_lt ht_box hEq⟩
    -- Base: `bs[p + 1]` is NOT a `c`-candidate.
    have hp1_not : isCCandidateAt L bs (p + 1) = false := by
      have hp1_lt : p + 1 < bs.length := by omega
      obtain ⟨hp1_eq, hp1_bl⟩ := heq_right (p + 1) hp1_lt le_rfl (by omega)
      have hnot_left : ¬(bs[p]'hp_lt < boxLeft L (bs[p + 1]'hp1_lt)) := by
        rw [hp1_bl]
        have := ((mem_box_iff L hih_lt _).mp hp_box).1
        omega
      have hnot_right : ¬(bs[p + 1]'hp1_lt ≤ boxRight L (bs[p]'hp_lt)) := by
        have hbr_lt : boxRight L (bs[p]'hp_lt) < bs[p + 1]'hp1_lt :=
          boxRight_lt_of_lt_of_gt L (hlt _ (List.getElem_mem hp_lt))
            (pairwise_lt_getElem_lt hsorted (Nat.lt_succ_self p) hp1_lt)
            (hlt _ (List.getElem_mem hp1_lt))
            (hp1_eq ▸ hp_gt)
        omega
      rw [isCCandidateAt_succ_eq L bs hp1_lt]
      simp [hnot_left, hnot_right]
    -- Propagation: no `bs[p + 1 + d]` for `p + 1 + d ≤ h` is a `c`-candidate.
    have hnot_prop : ∀ d, p + 1 + d ≤ h → isCCandidateAt L bs (p + 1 + d) = false := by
      intro d
      induction d with
      | zero => intro _; simpa using hp1_not
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have h1 : p + 1 + d + 1 < bs.length := by omega
        have hbl : boxLeft L (bs[p + 1 + d + 1]'h1) = boxLeft L (bs[h]'hh) :=
          (heq_right (p + 1 + d + 1) h1 (by omega) (by omega)).2
        have hnot_left : ¬(bs[p + 1 + d]'(by omega) < boxLeft L (bs[p + 1 + d + 1]'h1)) := by
          rw [hbl]
          have h1' : boxLeft L (bs[h]'hh) ≤ bs[p]'hp_lt :=
            ((mem_box_iff L hih_lt _).mp hp_box).1
          have h2' : bs[p]'hp_lt < bs[p + 1 + d]'(by omega) :=
            pairwise_lt_getElem_lt hsorted (by omega) (by omega)
          omega
        rw [show p + 1 + (d + 1) = (p + 1 + d) + 1 by omega, isCCandidateAt_succ_eq L bs h1]
        simp [hnot_left, hprev]
    have hh_false : isCCandidateAt L bs h = false := by
      have := hnot_prop (h - (p + 1)) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at this
    rw [hh_false] at hcand
    exact Bool.false_ne_true hcand

/-- **Proposition 1** (`\label{prop:last-candidate}`, `main.tex:208-221`) specialized to the
`c`-run breaks of `\mathrm{BWT}_r(T)` and `\mathrm{LCP}_r(T)`. -/
theorem isRightmostBoxMax_iff_isLastCCandidate_text {α : Type*} [LinearOrder α]
    (T : List α) (c : α) {h : ℕ} (hh : h < (cRunBreaks (bwtR T) c).length) :
    IsRightmostBoxMax (lcpR T) (cRunBreaks (bwtR T) c) ((cRunBreaks (bwtR T) c)[h]'hh) ↔
      IsLastCCandidate (lcpR T) (cRunBreaks (bwtR T) c) h :=
  isRightmostBoxMax_iff_isLastCCandidate (lcpR T) (cRunBreaks (bwtR T) c)
    (pairwise_lt_cRunBreaks (bwtR T) c)
    (fun j hj => by
      have h1 := cRunBreaks_lt_length (bwtR T) c hj
      simpa only [length_bwtR, length_lcpR] using h1)
    hh

/-- The text-position set selected by last `c`-candidates equals the set selected by Equation (1).
-/
theorem lastCandidateSet_eq_rightmostBoxMaxSet {α : Type*} [LinearOrder α] (T : List α) :
    lastCandidateSet T = rightmostBoxMaxSet T := by
  ext x
  rw [mem_lastCandidateSet_iff, mem_rightmostBoxMaxSet_iff]
  constructor
  · rintro ⟨c, hc, h, hh, hlc, rfl⟩
    refine ⟨c, hc, (cRunBreaks (bwtR T) c)[h]'hh, List.getElem_mem hh, ?_, ?_⟩
    · exact (isRightmostBoxMax_iff_isLastCCandidate_text T c hh).mpr hlc
    · congr 2
      exact (getElem!_pos (cRunBreaks (bwtR T) c) h hh).symm
  · rintro ⟨c, hc, i, hi_mem, hrm, rfl⟩
    obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hi_mem
    refine ⟨c, hc, h, hh, ?_, ?_⟩
    · exact (isRightmostBoxMax_iff_isLastCCandidate_text T c hh).mp hrm
    · congr 2
      exact getElem!_pos (cRunBreaks (bwtR T) c) h hh

end Papers.arxiv_2606_31034
