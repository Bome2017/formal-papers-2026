module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_23330.AlgoGeneralRegion

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Setting 2D Cell and 1D Edge Emission (`O(n²)`)

Emits exact unbounded closed convex cells (2D faces) and 1D arrangement edges meeting arbitrary
bowtie/hourglass thresholds `(b, h)`, together with exact mixed (closed-bowtie, open-hourglass)
decidability indicators on 2D open cells and 1D open facets.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-- Exact closed and mixed double-wedge counts at the midpoint (or any open-facet point) of an
arrangement half-edge `h` on `Ls[i]` via `crossStepDeltaM`! -/
theorem crossStepDeltaM_exact_on_edge {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {f : ℕ} (hf : f < D.faces.size) {h : ℕ} (hh : h ∈ D.faces[f]!)
    {i : ℕ} (hi : i < Ls.length) (hsu : (D.hedges[h]!).supp = .arrLine i)
    {p : Pt} (hp_on : (getLine Ls i).toLine2D.eval p = 0)
    (hp_sat : ∀ j, j < Ls.length → j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D p) :
    let e := D.hedges[h]!
    let res := (crossStepDeltaM e.sign (e.midPt 0) (e.midPt 1) 0 0 0 0 users[i]!).eval
      realGeomOracle
    res.2.2.2 ≤ exactHourCount Dw D f ∧
    pointBowCountClosed Dw p = exactBowCount Dw D f + res.1 ∧
    pointHourCountClosed Dw p = exactHourCount Dw D f + res.2.2.1 ∧
    pointHourCountOpen Dw p = exactHourCount Dw D f - res.2.2.2 := by
  classical
  have hfv := hV.face_valid f hf
  set e := D.hedges[h]!
  obtain ⟨qF, hqF⟩ := hfv.open_nonempty
  have hmemL : ∀ d ∈ Dw, d.line₁ ∈ Ls ∧ d.line₂ ∈ Ls := fun d hd ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_iff_getElem.1 hd
    exact hD.lines_mem w hw hw
  have hcntF := exactCounts_eq_any_open hV rfl hmemL hf hqF
  have hsignF : e.sign = faceSign f i := by
    have := (hfv.supp_valid h hh).2; rw [hsu] at this; exact this
  have hacc := eval_crossStepDeltaM_acc e.sign (e.midPt 0) (e.midPt 1) 0 0 0 0 users[i]!
  have hmk : mkPt (e.midPt 0) (e.midPt 1) = e.midPt := by apply pt_ext <;> simp
  have hmem_idx : ∀ (w : ℕ) (hw : w < Dw.length), ∃ i₁ i₂, i₁ < Ls.length ∧ i₂ < Ls.length ∧
      i₁ ≠ i₂ ∧ (Dw[w]).line₁ = getLine Ls i₁ ∧ (Dw[w]).line₂ = getLine Ls i₂ := by
    intro w hw
    obtain ⟨hl1, hl2⟩ := hmemL Dw[w] (List.getElem_mem hw)
    obtain ⟨i₁, hi₁, he1⟩ := List.mem_iff_getElem.1 hl1
    obtain ⟨i₂, hi₂, he2⟩ := List.mem_iff_getElem.1 hl2
    have hne : i₁ ≠ i₂ := fun h1 ↦ by
      subst h1; exact (Dw[w]).hslope (congrArg NonVerticalLine.slope (he1.symm.trans he2))
    exact ⟨i₁, i₂, hi₁, hi₂, hne, by rw [getLine_eq_getElem hi₁, he1],
      by rw [getLine_eq_getElem hi₂, he2]⟩
  have hmid_sign : ∀ j, j < Ls.length → j ≠ i →
      decide (0 < (getLine Ls j).toLine2D.eval e.midPt) = faceSign f j := by
    intro j hj hjne
    have hsat := hfv.edge_facet h hh (.arrLine j) hj
      (by rw [hsu]; intro h1; cases h1; exact hjne rfl)
    simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
          lineSat_iff_eval] at hsat
    cases hb : faceSign f j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hsat ⊢
    · exact decide_eq_false (not_lt.2 hsat.le)
    · exact decide_eq_true hsat
  -- Non-incident wedges have identical closed & open membership at `p` and `qF`.
  have hnoninc : ∀ w (hw : w < Dw.length),
      (Dw[w]).line₁ ≠ getLine Ls i → (Dw[w]).line₂ ≠ getLine Ls i →
      (p ∈ (Dw[w]).toSet ↔ qF ∈ (Dw[w]).toSet) ∧
      (p ∈ (Dw[w]).toOpenSet ↔ qF ∈ (Dw[w]).toSet) := by
    intro w hw h1ne h2ne
    obtain ⟨i₁, i₂, hi₁, hi₂, _, hl1, hl2⟩ := hmem_idx w hw
    have hi1ne : i₁ ≠ i := fun h1 ↦ h1ne (hl1.trans (by rw [h1]))
    have hi2ne : i₂ ≠ i := fun h1 ↦ h2ne (hl2.trans (by rw [h1]))
    have hp1 := hp_sat i₁ hi₁ hi1ne; have hp2 := hp_sat i₂ hi₂ hi2ne
    have hq1 := hqF (.arrLine i₁) hi₁; have hq2 := hqF (.arrLine i₂) hi₂
    have hcl : p ∈ (Dw[w]).toSet ↔ qF ∈ (Dw[w]).toSet := by
      have hp1' : lineSat (faceSign f i₁) (Dw[w]).line₁.toLine2D p := by rwa [hl1]
      have hp2' : lineSat (faceSign f i₂) (Dw[w]).line₂.toLine2D p := by rwa [hl2]
      have hq1' : lineSat (faceSign f i₁) (Dw[w]).line₁.toLine2D qF := by rwa [hl1]
      have hq2' : lineSat (faceSign f i₂) (Dw[w]).line₂.toLine2D qF := by rwa [hl2]
      exact (mem_doubleWedge_of_lineSat hp1' hp2').trans (mem_doubleWedge_of_lineSat hq1' hq2').symm
    have hne1 : (Dw[w]).line₁.toLine2D.eval p ≠ 0 := by
      rw [hl1]; rw [lineSat_iff_eval] at hp1; split_ifs at hp1 <;> linarith
    have hne2 : (Dw[w]).line₂.toLine2D.eval p ≠ 0 := by
      rw [hl2]; rw [lineSat_iff_eval] at hp2; split_ifs at hp2 <;> linarith
    exact ⟨hcl, (mem_doubleWedge_open_iff_closed_of_ne hne1 hne2).trans hcl⟩
  -- Bridge `List.filter` to `Finset.range Dw.length`.
  have hfilter_card : ∀ (P : DoubleWedge → Prop) (hdec : ∀ d, Decidable (P d)),
      (Dw.filter fun d ↦ @decide (P d) (hdec d)).length =
        ((Finset.range Dw.length).filter fun w ↦ ∃ hw : w < Dw.length, P Dw[w]).card := by
    intro P hdec
    have hfin : (Finset.univ.filter fun w : Fin Dw.length ↦ P Dw[w.val]).card =
        ((Finset.range Dw.length).filter fun w ↦ ∃ hw : w < Dw.length, P Dw[w]).card := by
      refine Finset.card_bij (fun (w : Fin Dw.length) _ ↦ w.val)
        (fun w hw ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 w.isLt, w.isLt,
          (Finset.mem_filter.1 hw).2⟩)
        (fun _ _ _ _ h1 ↦ Fin.ext h1)
        (fun w hw ↦ ?_)
      obtain ⟨_, hwlt, hp'⟩ := Finset.mem_filter.1 hw
      exact ⟨⟨w, hwlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'⟩, rfl⟩
    rw [← hfin]
    suffices hL : ∀ L : List DoubleWedge,
        (L.filter fun d ↦ @decide (P d) (hdec d)).length =
          (Finset.univ.filter fun w : Fin L.length ↦ P L[w.val]).card from hL Dw
    intro L
    induction L with
    | nil => simp
    | cons x xs ihL =>
      simp only [List.length_cons, List.filter_cons, Fin.card_filter_univ_succ,
        Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      by_cases hx : P x <;> simp [hx, ihL]
  let inFOf : WedgeLineUser ℝ → Bool := fun u ↦
    wedgeSignSat u.kind e.sign (decide (0 < (NonVerticalLine.mk u.otherLine.slope
      u.otherLine.intercept).toLine2D.eval (mkPt (e.midPt 0) (e.midPt 1))))
  have hnd_u : (users[i]!.map WedgeLineUser.wedgeIdx).Nodup := hD.users_nodup i hi
  -- Image characterization of `users[i]!.filter (kind == kd && inFOf == flag)`.
  have himg : ∀ (kd : WedgeKind) (flag : Bool),
      ((users[i]!.filter fun u ↦ u.kind == kd && (inFOf u == flag)).map
        WedgeLineUser.wedgeIdx).toFinset =
      (Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧
          ((Dw[w]).line₁ = getLine Ls i ∨ (Dw[w]).line₂ = getLine Ls i) ∧
          decide (qF ∈ (Dw[w]).toSet) = flag := by
    intro kd flag
    ext w
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨u, ⟨hu, hk_eq, hinF⟩, rfl⟩
      obtain ⟨_, hw, huk, hline⟩ := (hD.users_iff i hi u).1 hu
      obtain ⟨i₁, i₂, hi₁, hi₂, hne12, hl1, hl2⟩ := hmem_idx u.wedgeIdx hw
      have hopenF := (faceOpen_mem_doubleWedge_iff hqF hi₁ hi₂ hl1.symm hl2.symm).1
      refine ⟨hw, hw, huk.symm.trans hk_eq,
        hline.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1), ?_⟩
      rw [← hinF]; dsimp only [inFOf]; rw [hmk, hsignF, huk]
      have hinF_eq : wedgeSignSat (Dw[u.wedgeIdx]).kind (faceSign f i)
            (decide (0 < (NonVerticalLine.mk u.otherLine.slope
              u.otherLine.intercept).toLine2D.eval e.midPt)) =
          wedgeSignSat (Dw[u.wedgeIdx]).kind (faceSign f i₁) (faceSign f i₂) := by
        rcases hline with ⟨h1, ho⟩ | ⟨h2, ho⟩
        · have hi1_eq : i₁ = i := by
            have := hl1.symm.trans h1; rw [getLine_eq_getElem hi₁, getLine_eq_getElem hi] at this
            exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
          subst hi1_eq
          have hln : NonVerticalLine.mk u.otherLine.slope u.otherLine.intercept =
              getLine Ls i₂ := by rw [← hl2, ho]; rfl
          rw [hln, hmid_sign i₂ hi₂ hne12.symm]
        · have hi2_eq : i₂ = i := by
            have := hl2.symm.trans h2; rw [getLine_eq_getElem hi₂, getLine_eq_getElem hi] at this
            exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
          subst hi2_eq
          have hln : NonVerticalLine.mk u.otherLine.slope u.otherLine.intercept =
              getLine Ls i₁ := by rw [← hl1, ho]; rfl
          rw [hln, hmid_sign i₁ hi₁ hne12]
          cases (Dw[u.wedgeIdx]).kind <;> cases faceSign f i₁ <;> cases faceSign f i₂ <;> rfl
      rw [hinF_eq]; apply Bool.eq_iff_iff.2; simpa using hopenF
    · rintro ⟨_, hw, hk_eq, hor, hdec⟩
      obtain ⟨i₁, i₂, hi₁, hi₂, hne12, hl1, hl2⟩ := hmem_idx w hw
      have hopenF := (faceOpen_mem_doubleWedge_iff hqF hi₁ hi₂ hl1.symm hl2.symm).1
      rcases hor with h1 | h2
      · let u : WedgeLineUser ℝ := ⟨w, kd, (Dw[w]).line₂.toData⟩
        have hu_mem : u ∈ users[i]! :=
          (hD.users_iff i hi u).2 ⟨hw, hw, hk_eq.symm, Or.inl ⟨h1, rfl⟩⟩
        refine ⟨u, ⟨hu_mem, rfl, ?_⟩, rfl⟩
        have hi1_eq : i₁ = i := by
          have := hl1.symm.trans h1; rw [getLine_eq_getElem hi₁, getLine_eq_getElem hi] at this
          exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
        subst hi1_eq
        have hln : NonVerticalLine.mk (Dw[w]).line₂.toData.slope
            (Dw[w]).line₂.toData.intercept = getLine Ls i₂ := by rw [← hl2]; rfl
        dsimp only [inFOf, u]; rw [hmk, hsignF, hln, hmid_sign i₂ hi₂ hne12.symm, ← hk_eq, ← hdec]
        apply Bool.eq_iff_iff.2; simpa using hopenF.symm
      · let u : WedgeLineUser ℝ := ⟨w, kd, (Dw[w]).line₁.toData⟩
        have hu_mem : u ∈ users[i]! :=
          (hD.users_iff i hi u).2 ⟨hw, hw, hk_eq.symm, Or.inr ⟨h2, rfl⟩⟩
        refine ⟨u, ⟨hu_mem, rfl, ?_⟩, rfl⟩
        have hi2_eq : i₂ = i := by
          have := hl2.symm.trans h2; rw [getLine_eq_getElem hi₂, getLine_eq_getElem hi] at this
          exact (List.Nodup.getElem_inj_iff hD.nodup).1 this
        subst hi2_eq
        have hln : NonVerticalLine.mk (Dw[w]).line₁.toData.slope
            (Dw[w]).line₁.toData.intercept = getLine Ls i₁ := by rw [← hl1]; rfl
        dsimp only [inFOf, u]; rw [hmk, hsignF, hln, hmid_sign i₁ hi₁ hne12, ← hk_eq]
        have hcomm : wedgeSignSat (Dw[w]).kind (faceSign f i₂) (faceSign f i₁) =
            wedgeSignSat (Dw[w]).kind (faceSign f i₁) (faceSign f i₂) := by
          cases (Dw[w]).kind <;> cases faceSign f i₁ <;> cases faceSign f i₂ <;> rfl
        rw [hcomm, ← hdec]; apply Bool.eq_iff_iff.2; simpa using hopenF.symm
  -- Closed count update for `kd ∈ {.bowtie, .hourglass}`: `SP_cl = SF ∪ Add` (disjoint!).
  have hcl_upd : ∀ kd : WedgeKind,
      let SF := (Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ qF ∈ (Dw[w]).toSet
      let SP := (Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = kd ∧ p ∈ (Dw[w]).toSet
      let nAdd := (users[i]!.filter fun u ↦ u.kind == kd && !inFOf u).length
      SP.card = SF.card + nAdd := by
    intro kd SF SP nAdd
    have hA : SP \ SF =
        ((users[i]!.filter fun u ↦ u.kind == kd && !inFOf u).map
          WedgeLineUser.wedgeIdx).toFinset := by
      have h1 := himg kd false
      have heq_f : (fun u : WedgeLineUser ℝ ↦ u.kind == kd && (inFOf u == false)) =
          (fun u : WedgeLineUser ℝ ↦ u.kind == kd && !inFOf u) := by
        funext u; cases inFOf u <;> rfl
      rw [heq_f] at h1; rw [h1]; ext w
      simp only [SP, SF, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
        decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨hw, _, hk, hpw⟩, hnot⟩
        have hnq : qF ∉ (Dw[w]).toSet := fun h1 ↦ hnot ⟨hw, hw, hk, h1⟩
        refine ⟨hw, hw, hk, ?_, hnq⟩
        by_contra hneither; push Not at hneither
        exact hnq ((hnoninc w hw hneither.1 hneither.2).1.1 hpw)
      · rintro ⟨hw, _, hk, hor, hnq⟩
        have hpw : p ∈ (Dw[w]).toSet := (mem_doubleWedge_on_line Dw[w] p
          (hor.elim (fun h1 ↦ Or.inl (by rw [h1]; exact hp_on))
            (fun h2 ↦ Or.inr (by rw [h2]; exact hp_on)))).1
        exact ⟨⟨hw, hw, hk, hpw⟩, fun ⟨_, _, _, h1⟩ ↦ hnq h1⟩
    have hsub : SF ⊆ SP := by
      intro w hw
      obtain ⟨hwr, hwlt, hk, hqw⟩ := Finset.mem_filter.1 hw
      refine Finset.mem_filter.2 ⟨hwr, hwlt, hk, ?_⟩
      by_cases hor : (Dw[w]).line₁ = getLine Ls i ∨ (Dw[w]).line₂ = getLine Ls i
      · exact (mem_doubleWedge_on_line Dw[w] p
          (hor.elim (fun h1 ↦ Or.inl (by rw [h1]; exact hp_on))
            (fun h2 ↦ Or.inr (by rw [h2]; exact hp_on)))).1
      · push Not at hor; exact (hnoninc w hwlt hor.1 hor.2).1.2 hqw
    have hnd : ((users[i]!.filter fun u ↦ u.kind == kd && !inFOf u).map
        WedgeLineUser.wedgeIdx).Nodup := hnd_u.sublist (List.filter_sublist.map _)
    have hcA : (SP \ SF).card = nAdd := by rw [hA, List.toFinset_card_of_nodup hnd, List.length_map]
    have := Finset.card_sdiff_add_card_eq_card hsub; omega
  -- Open hourglass count update: `SP_op = SF_h \ Sub` with `Sub ⊆ SF_h`!
  have hop_upd :
      let SF := (Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = .hourglass ∧ qF ∈ (Dw[w]).toSet
      let SP := (Finset.range Dw.length).filter fun w ↦
        ∃ hw : w < Dw.length, (Dw[w]).kind = .hourglass ∧ p ∈ (Dw[w]).toOpenSet
      let nSub := (users[i]!.filter fun u ↦ u.kind == .hourglass && inFOf u).length
      nSub ≤ SF.card ∧ SP.card = SF.card - nSub := by
    intro SF SP nSub
    have hS : SF \ SP =
        ((users[i]!.filter fun u ↦ u.kind == .hourglass && inFOf u).map
          WedgeLineUser.wedgeIdx).toFinset := by
      have h1 := himg .hourglass true; simp only [beq_true] at h1; rw [h1]; ext w
      simp only [SF, SP, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hw, _, hk, hqw⟩, hnot⟩
        have hnp : p ∉ (Dw[w]).toOpenSet := fun h1 ↦ hnot ⟨hw, hw, hk, h1⟩
        refine ⟨hw, hw, hk, ?_, hqw⟩
        by_contra hneither; push Not at hneither
        exact hnp ((hnoninc w hw hneither.1 hneither.2).2.2 hqw)
      · rintro ⟨hw, _, hk, hor, hqw⟩
        have hnp : p ∉ (Dw[w]).toOpenSet := (mem_doubleWedge_on_line Dw[w] p
          (hor.elim (fun h1 ↦ Or.inl (by rw [h1]; exact hp_on))
            (fun h2 ↦ Or.inr (by rw [h2]; exact hp_on)))).2
        exact ⟨⟨hw, hw, hk, hqw⟩, fun ⟨_, _, _, h1⟩ ↦ hnp h1⟩
    have hsub : SP ⊆ SF := by
      intro w hw
      obtain ⟨hwr, hwlt, hk, hpw⟩ := Finset.mem_filter.1 hw
      refine Finset.mem_filter.2 ⟨hwr, hwlt, hk, ?_⟩
      by_cases hor : (Dw[w]).line₁ = getLine Ls i ∨ (Dw[w]).line₂ = getLine Ls i
      · exact absurd hpw (mem_doubleWedge_on_line Dw[w] p
          (hor.elim (fun h1 ↦ Or.inl (by rw [h1]; exact hp_on))
            (fun h2 ↦ Or.inr (by rw [h2]; exact hp_on)))).2
      · push Not at hor; exact (hnoninc w hwlt hor.1 hor.2).2.1 hpw
    have hnd : ((users[i]!.filter fun u ↦ u.kind == .hourglass && inFOf u).map
        WedgeLineUser.wedgeIdx).Nodup := hnd_u.sublist (List.filter_sublist.map _)
    have hcS : (SF \ SP).card = nSub := by rw [hS, List.toFinset_card_of_nodup hnd, List.length_map]
    have := Finset.card_sdiff_add_card_eq_card hsub; omega
  dsimp only
  rw [pointBowCountClosed_eq_filter, pointHourCountClosed_eq_filter,
    pointHourCountOpen_eq_filter, hcntF.1, hcntF.2,
    hfilter_card (fun d ↦ d.kind = .bowtie ∧ qF ∈ d.toSet) (fun _ ↦ Classical.propDecidable _),
    hfilter_card (fun d ↦ d.kind = .hourglass ∧ qF ∈ d.toSet) (fun _ ↦ Classical.propDecidable _),
    hfilter_card (fun d ↦ d.kind = .bowtie ∧ p ∈ d.toSet) (fun _ ↦ Classical.propDecidable _),
    hfilter_card (fun d ↦ d.kind = .hourglass ∧ p ∈ d.toSet) (fun _ ↦ Classical.propDecidable _),
    hfilter_card (fun d ↦ d.kind = .hourglass ∧
      p ∈ d.toOpenSet) (fun _ ↦ Classical.propDecidable _),
    hacc.1, hacc.2.2.1, hacc.2.2.2]
  simp only [Nat.zero_add]
  refine ⟨by convert hop_upd.1, by convert hcl_upd .bowtie, by convert hcl_upd .hourglass,
    by convert hop_upd.2⟩

/-- Scan the boundary half-edges of face `f`, emitting 1D edge regions meeting closed `(b, h)` and
tracking whether any 1D open facet satisfies the mixed `(bMix, hMix)` threshold. -/
def emitFaceEdgesM {R : Type} [Inhabited R] (LsArr : Array (LineData R)) (D : LineArrDCEL R)
    (users : Array (List (WedgeLineUser R))) (b h bMix hMix bF hF : ℕ) :
    List ℕ → PlanarRegionData R → Bool → GeomM R (PlanarRegionData R × Bool)
  | [], acc, mixHit => pure (acc, mixHit)
  | he :: rest, acc, mixHit => do
    gTick
    let e := D.hedges[he]!
    match e.supp with
    | .arrLine i =>
      let half ← gConst (1 / 2)
      let sx ← gAdd e.origX e.dstX
      let mx ← gMul sx half
      let sy ← gAdd e.origY e.dstY
      let my ← gMul sy half
      let (bA, _, hA, hS) ← crossStepDeltaM e.sign mx my 0 0 0 0 users[i]!
      let mixHit' := mixHit || (decide (bF + bA ≥ bMix) && decide (hF - hS ≥ hMix))
      if bF + bA ≥ b && hF + hA ≥ h then
        let reg ← edgeToRegionM LsArr D i he
        emitFaceEdgesM LsArr D users b h bMix hMix bF hF rest (reg :: acc) mixHit'
      else
        emitFaceEdgesM LsArr D users b h bMix hMix bF hF rest acc mixHit'
    | _ => emitFaceEdgesM LsArr D users b h bMix hMix bF hF rest acc mixHit

/-- Loop over all faces `f < D.faces.size`, emitting all qualifying 2D closed cells and 1D edges
plus tracking whether any 2D open cell or 1D open facet meets the mixed `(bMix, hMix)` threshold. -/
def emitFacesAndEdgesLoopM {R : Type} [Inhabited R] (LsArr : Array (LineData R))
    (D : LineArrDCEL R) (users : Array (List (WedgeLineUser R))) (bowArr hourArr : Array ℕ)
    (b h bMix hMix : ℕ) :
    List ℕ → PlanarRegionData R → Bool → GeomM R (PlanarRegionData R × Bool)
  | [], acc, mixHit => pure (acc, mixHit)
  | f :: rest, acc, mixHit => do
    gTick
    let bF := bowArr[f]!
    let hF := hourArr[f]!
    let mix1 := mixHit || (decide (bF ≥ bMix) && decide (hF ≥ hMix))
    let acc1 ← if bF ≥ b && hF ≥ h then do
        let regF ← faceToRegionM LsArr D f
        pure (regF :: acc)
      else pure acc
    let (acc2, mix2) ← emitFaceEdgesM LsArr D users b h bMix hMix bF hF D.faces[f]! acc1 mix1
    emitFacesAndEdgesLoopM LsArr D users bowArr hourArr b h bMix hMix rest acc2 mix2

/-- Combined 2D + 1D emission pass over all faces of `D`. -/
def emitFacesAndEdgesM {R : Type} [Inhabited R] (LsArr : Array (LineData R)) (D : LineArrDCEL R)
    (users : Array (List (WedgeLineUser R))) (bowArr hourArr : Array ℕ) (b h bMix hMix : ℕ) :
    GeomM R (PlanarRegionData R × Bool) :=
  emitFacesAndEdgesLoopM LsArr D users bowArr hourArr b h bMix hMix
    (List.range D.faces.size) [] false

private theorem eval_emitFaceEdgesM {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {f b h bMix hMix bF hF : ℕ} (hf : f < D.faces.size)
    (hbF : bF = exactBowCount Dw D f) (hhF : hF = exactHourCount Dw D f) :
    ∀ (hs : List ℕ), (∀ he ∈ hs, he ∈ D.faces[f]!) →
    ∀ (acc : PlanarRegionData ℝ) (mixHit : Bool),
      let LsArr := (Ls.map NonVerticalLine.toData).toArray
      let res := (emitFaceEdgesM LsArr D users b h bMix hMix bF hF hs acc mixHit).eval
        realGeomOracle
      (∀ p ∈ acc.toSet, p ∈ res.1.toSet) ∧
      (∀ P ∈ res.1, P ∈ acc ∨ P.toSet.Nonempty) ∧
      (∀ p ∈ res.1.toSet, p ∈ acc.toSet ∨
        (pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h)) ∧
      (∀ he ∈ hs, ∀ i < Ls.length, (D.hedges[he]!).supp = .arrLine i →
        ∀ p : Pt, (getLine Ls i).toLine2D.eval p = 0 →
          (∀ j < Ls.length, j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D p) →
          (pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h → p ∈ res.1.toSet) ∧
          (pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix → res.2 = true)) ∧
      (res.2 = true → mixHit = true ∨
        ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix) ∧
      (emitFaceEdgesM LsArr D users b h bMix hMix bF hF hs acc mixHit).countQueries
        realGeomOracle ≤ 18 * hs.length + (hs.map (edgeScanCost D users)).sum := by
  intro hs
  induction hs with
  | nil =>
    intro _ acc mixHit
    simp only [emitFaceEdgesM, eval_pure, countQueries_pure, List.length_nil, List.map_nil,
      List.sum_nil]
    exact ⟨fun _ hp ↦ hp, fun _ hP ↦ Or.inl hP, fun _ hp ↦ Or.inl hp,
      (fun _ hm ↦ by cases hm), fun h1 ↦ Or.inl h1, by omega⟩
  | cons he rest ih =>
    intro hsub acc mixHit
    have hhe : he ∈ D.faces[f]! := hsub he List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ D.faces[f]! := fun x hx ↦ hsub x (List.mem_cons_of_mem he hx)
    simp only [emitFaceEdgesM, eval_bind, countQueries_bind, countQueries_gTick, List.length_cons,
      List.map_cons, List.sum_cons]
    cases hsu : (D.hedges[he]!).supp with
    | arrLine i =>
      dsimp only
      have hi : i < Ls.length := by
        have := ((hV.face_valid f hf).supp_valid he hhe).1; rw [hsu] at this; exact this
      simp only [eval_bind, countQueries_bind, eval_gConst, eval_gAdd, eval_gMul,
        countQueries_gConst, countQueries_gAdd, countQueries_gMul]
      have hmx : ((D.hedges[he]!).origX + (D.hedges[he]!).dstX) * ((1 / 2 : ℚ) : ℝ) =
          (D.hedges[he]!).midPt 0 := by simp [HalfEdge.midPt_eq]; ring
      have hmy : ((D.hedges[he]!).origY + (D.hedges[he]!).dstY) * ((1 / 2 : ℚ) : ℝ) =
          (D.hedges[he]!).midPt 1 := by simp [HalfEdge.midPt_eq]; ring
      rw [hmx, hmy]
      set cRes := (crossStepDeltaM (D.hedges[he]!).sign ((D.hedges[he]!).midPt 0)
        ((D.hedges[he]!).midPt 1) 0 0 0 0 users[i]!).eval realGeomOracle
      have hmid_on : (getLine Ls i).toLine2D.eval (D.hedges[he]!).midPt = 0 := by
        have hfv := hV.face_valid f hf
        have hmc : (D.hedges[he]!).midPt =
            (1 - (1 / 2 : ℝ)) • (D.hedges[he]!).origPt + (1 / 2 : ℝ) • (D.hedges[he]!).dstPt := by
          apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
        have hO : (getLine Ls i).toLine2D.eval (D.hedges[he]!).origPt = 0 := by
          have := (hfv.edge_geom he hhe).2.1; rw [hsu] at this; exact this
        have hD0 : (getLine Ls i).toLine2D.eval (D.hedges[he]!).dstPt = 0 := by
          have := (hfv.edge_geom he hhe).2.2.1; rw [hsu] at this; exact this
        rw [hmc, Line2D.eval_affine_comb, hO, hD0]; ring
      have hmid_sat : ∀ j, j < Ls.length → j ≠ i →
          lineSat (faceSign f j) (getLine Ls j).toLine2D (D.hedges[he]!).midPt := by
        intro j hj hjne
        exact (hV.face_valid f hf).edge_facet he hhe (.arrLine j) hj
          (by rw [hsu]; intro h1; cases h1; exact hjne rfl)
      have hmid_cnt := crossStepDeltaM_exact_on_edge hD hV hf hhe hi hsu hmid_on hmid_sat
      set mix1 := mixHit || (decide (bF + cRes.1 ≥ bMix) && decide (hF - cRes.2.2.2 ≥ hMix))
      have hmix1_ok : mix1 = true → mixHit = true ∨
          ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix := by
        intro hm1
        simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm1
        rcases hm1 with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · right; refine ⟨(D.hedges[he]!).midPt, ?_, ?_⟩
          · rw [hmid_cnt.2.1, ← hbF]; exact h1
          · rw [hmid_cnt.2.2.2, ← hhF]; exact h2
      have hqC := countQueries_crossStepDeltaM_le (D.hedges[he]!).sign ((D.hedges[he]!).midPt 0)
        ((D.hedges[he]!).midPt 1) 0 0 0 0 users[i]!
      have hec : edgeScanCost D users he = 7 * (users[i]!).length + 6 :=
        edgeScanCost_of_arrLine hsu
      by_cases hcond : (bF + cRes.1 ≥ b ∧ hF + cRes.2.2.1 ≥ h)
      · have hbc : (decide (bF + cRes.1 ≥ b) && decide (hF + cRes.2.2.1 ≥ h)) = true := by
          simp [hcond]
        simp only [hbc, ↓reduceIte, eval_bind, countQueries_bind]
        set reg := (edgeToRegionM (Ls.map NonVerticalLine.toData).toArray D i he).eval
          realGeomOracle
        obtain ⟨r1, r1ne, r2, r3, r4, rq⟩ := ih hrest (reg :: acc) mix1
        have hqE := countQueries_edgeToRegionM_le (Ls.map NonVerticalLine.toData).toArray D i he
        have hreg_ne : reg.toSet.Nonempty :=
          ⟨(D.hedges[he]!).midPt, eval_edgeToRegionM_complete hV hf hhe hi hsu hmid_on hmid_sat⟩
        have hreg_sound : ∀ p ∈ reg.toSet,
            pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h := by
          intro p hp
          obtain ⟨_, hp_cl⟩ := eval_edgeToRegionM_sound hV hf hhe hi hsu hp
          -- Monotonicity from `e.midPt` (or `cellOpen f` + `Ls[i]`!):
          have hmemL : ∀ d ∈ Dw, d.line₁ ∈ Ls ∧ d.line₂ ∈ Ls := fun d hd ↦ by
            obtain ⟨w, hw, rfl⟩ := List.mem_iff_getElem.1 hd
            exact hD.lines_mem w hw hw
          have himp : ∀ d ∈ Dw, (D.hedges[he]!).midPt ∈ d.toSet → p ∈ d.toSet := by
            intro d hd hmd
            obtain ⟨i₁, hi₁, hl1⟩ := List.mem_iff_getElem.1 (hmemL d hd).1
            obtain ⟨i₂, hi₂, hl2⟩ := List.mem_iff_getElem.1 (hmemL d hd).2
            by_cases h0 : d.line₁.toLine2D.eval p = 0 ∨ d.line₂.toLine2D.eval p = 0
            · exact (mem_doubleWedge_on_line d p h0).1
            · push Not at h0
              have hi1ne : i₁ ≠ i := by
                intro h1; subst h1
                have hp_on := (eval_edgeToRegionM_sound hV hf hhe hi hsu hp).1
                rw [getLine_eq_getElem hi₁, hl1] at hp_on; exact h0.1 hp_on
              have hi2ne : i₂ ≠ i := by
                intro h1; subst h1
                have hp_on := (eval_edgeToRegionM_sound hV hf hhe hi hsu hp).1
                rw [getLine_eq_getElem hi₂, hl2] at hp_on; exact h0.2 hp_on
              have hm1 := hmid_sat i₁ hi₁ hi1ne; have hm2 := hmid_sat i₂ hi₂ hi2ne
              have hp1 := hp_cl i₁ hi₁; have hp2 := hp_cl i₂ hi₂
              rw [getLine_eq_getElem hi₁, hl1] at hm1 hp1
              rw [getLine_eq_getElem hi₂, hl2] at hm2 hp2
              have hps1 : lineSat (faceSign f i₁) d.line₁.toLine2D p := by
                rw [lineSatClosed_iff_eval] at hp1; rw [lineSat_iff_eval]; split_ifs at hp1 ⊢
                · exact lt_of_le_of_ne hp1 (Ne.symm h0.1)
                · exact lt_of_le_of_ne hp1 h0.1
              have hps2 : lineSat (faceSign f i₂) d.line₂.toLine2D p := by
                rw [lineSatClosed_iff_eval] at hp2; rw [lineSat_iff_eval]; split_ifs at hp2 ⊢
                · exact lt_of_le_of_ne hp2 (Ne.symm h0.2)
                · exact lt_of_le_of_ne hp2 h0.2
              exact (mem_doubleWedge_of_lineSat hps1 hps2).2
                ((mem_doubleWedge_of_lineSat hm1 hm2).1 hmd)
          have hble : pointBowCountClosed Dw (D.hedges[he]!).midPt ≤ pointBowCountClosed Dw p := by
            classical
            exact list_filter_length_le_of_imp Dw _ _ fun d hd h1 ↦ by
              simp only [decide_eq_true_eq] at h1 ⊢; exact ⟨h1.1, himp d hd h1.2⟩
          have hhle : pointHourCountClosed Dw (D.hedges[he]!).midPt ≤
              pointHourCountClosed Dw p := by
            classical
            exact list_filter_length_le_of_imp Dw _ _ fun d hd h1 ↦ by
              simp only [decide_eq_true_eq] at h1 ⊢; exact ⟨h1.1, himp d hd h1.2⟩
          rw [hmid_cnt.2.1, ← hbF] at hble; rw [hmid_cnt.2.2.1, ← hhF] at hhle
          dsimp only [cRes] at hcond
          omega
        refine ⟨fun p hp ↦ r1 p (let ⟨P, hP, hpP⟩ := Set.mem_iUnion₂.1 hp;
              Set.mem_iUnion₂.2 ⟨P, List.mem_cons_of_mem reg hP, hpP⟩),
          fun P hP ↦ (r1ne P hP).elim (fun h1 ↦ (List.mem_cons.1 h1).elim
            (fun h2 ↦ Or.inr (h2 ▸ hreg_ne)) Or.inl) Or.inr,
          fun p hp ↦ ?_, fun x hx j hj hsx p hp_on hp_sat ↦ ?_,
          fun hm ↦ (r4 hm).elim hmix1_ok Or.inr, ?_⟩
        · rcases r2 p hp with h1 | h2
          · simp only [mem_planarRegionData_toSet, List.mem_cons] at h1
            obtain ⟨P, rfl | hP, hpP⟩ := h1
            · exact Or.inr (hreg_sound p hpP)
            · exact Or.inl (mem_planarRegionData_toSet.2 ⟨P, hP, hpP⟩)
          · exact Or.inr h2
        · rcases List.mem_cons.1 hx with rfl | hm
          · rw [hsu] at hsx; cases hsx
            have hpc := crossStepDeltaM_exact_on_edge hD hV hf hhe hj hsu hp_on hp_sat
            refine ⟨fun _ ↦ r1 p (Set.mem_iUnion₂.2 ⟨reg, List.mem_cons_self,
                eval_edgeToRegionM_complete hV hf hhe hj hsu hp_on hp_sat⟩), fun ⟨hbM, hhM⟩ ↦ ?_⟩
            -- `mixHit` is monotone along `emitFaceEdgesM`.
            have hm1 : mix1 = true := by
              simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              right; rw [hbF, ← hpc.2.1, hhF, ← hpc.2.2.2]; exact ⟨hbM, hhM⟩
            -- Notice `mixHit` is monotone in `emitFaceEdgesM`!
            have hmono : ∀ (L : List ℕ) (a : PlanarRegionData ℝ) (m : Bool), m = true →
                ((emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
                  bF hF L a m).eval realGeomOracle).2 = true := by
              intro L
              induction L with
              | nil => intro a m hm; simpa [emitFaceEdgesM] using hm
              | cons z zs ihM =>
                intro a m hm
                simp only [emitFaceEdgesM, eval_bind]
                cases (D.hedges[z]!).supp with
                | arrLine k =>
                  dsimp only; simp only [eval_bind]
                  split_ifs
                  · simp only [eval_bind]; apply ihM; rw [hm]; rfl
                  · apply ihM; rw [hm]; rfl
                | boxLeft | boxRight | boxBottom | boxTop =>
                  dsimp only; exact ihM a m hm
            exact hmono rest (reg :: acc) mix1 hm1
          · exact r3 x hm j hj hsx p hp_on hp_sat
        · change 1 + (1 + (1 + (1 + (1 + (1 +
            ((crossStepDeltaM (D.hedges[he]!).sign ((D.hedges[he]!).midPt 0)
                ((D.hedges[he]!).midPt 1) 0 0 0 0 users[i]!).countQueries realGeomOracle +
              ((edgeToRegionM (Ls.map NonVerticalLine.toData).toArray D i he).countQueries
                  realGeomOracle +
                (emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
                  bF hF rest (reg :: acc) mix1).countQueries realGeomOracle))))))) ≤ _
          omega
      · have hbf : (decide (bF + cRes.1 ≥ b) && decide (hF + cRes.2.2.1 ≥ h)) = false := by
          rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]
          by_cases h1 : bF + cRes.1 ≥ b
          · exact Or.inr fun h2 ↦ hcond ⟨h1, h2⟩
          · exact Or.inl h1
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨r1, r1ne, r2, r3, r4, rq⟩ := ih hrest acc mix1
        refine ⟨r1, r1ne, r2, fun x hx j hj hsx p hp_on hp_sat ↦ ?_,
          fun hm ↦ (r4 hm).elim hmix1_ok Or.inr, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hm
          · rw [hsu] at hsx; cases hsx
            have hpc := crossStepDeltaM_exact_on_edge hD hV hf hhe hj hsu hp_on hp_sat
            refine ⟨fun ⟨hbP, hhP⟩ ↦ absurd ⟨by rw [hbF, ← hpc.2.1]; exact hbP,
                by rw [hhF, ← hpc.2.2.1]; exact hhP⟩ hcond, fun ⟨hbM, hhM⟩ ↦ ?_⟩
            have hm1 : mix1 = true := by
              simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              right; rw [hbF, ← hpc.2.1, hhF, ← hpc.2.2.2]; exact ⟨hbM, hhM⟩
            have hmono : ∀ (L : List ℕ) (a : PlanarRegionData ℝ) (m : Bool), m = true →
                ((emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
                  bF hF L a m).eval realGeomOracle).2 = true := by
              intro L
              induction L with
              | nil => intro a m hm; simpa [emitFaceEdgesM] using hm
              | cons z zs ihM =>
                intro a m hm
                simp only [emitFaceEdgesM, eval_bind]
                cases (D.hedges[z]!).supp with
                | arrLine k =>
                  dsimp only; simp only [eval_bind]
                  split_ifs
                  · simp only [eval_bind]; apply ihM; rw [hm]; rfl
                  · apply ihM; rw [hm]; rfl
                | boxLeft | boxRight | boxBottom | boxTop =>
                  dsimp only; exact ihM a m hm
            exact hmono rest acc mix1 hm1
          · exact r3 x hm j hj hsx p hp_on hp_sat
        · change 1 + (1 + (1 + (1 + (1 + (1 +
            ((crossStepDeltaM (D.hedges[he]!).sign ((D.hedges[he]!).midPt 0)
                ((D.hedges[he]!).midPt 1) 0 0 0 0 users[i]!).countQueries realGeomOracle +
              (emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
                bF hF rest acc mix1).countQueries realGeomOracle)))))) ≤ _
          omega
    | boxLeft | boxRight | boxBottom | boxTop =>
      dsimp only
      obtain ⟨r1, r1ne, r2, r3, r4, rq⟩ := ih hrest acc mixHit
      refine ⟨r1, r1ne, r2, fun x hx j hj hsx p hp_on hp_sat ↦ ?_, r4, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hm
        · rw [hsu] at hsx; cases hsx
        · exact r3 x hm j hj hsx p hp_on hp_sat
      · have hec : edgeScanCost D users he = 1 :=
          edgeScanCost_of_box (by rw [hsu]; rfl)
        omega

/-- **Complete specification of `emitFacesAndEdgesM`**: in `O(n²)` geometric operations, emits
exact closed convex regions covering every 2D open cell and 1D open facet meeting `(b, h)` (all
emitted points satisfy `(b, h)` and every emitted convex region is nonempty), and sets the mixed
flag `true` iff some 2D open cell or 1D open facet meets `(bMix, hMix)`. -/
theorem eval_emitFacesAndEdgesM {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    {users : Array (List (WedgeLineUser ℝ))} (hD : DedupValid Dw Dw.length Ls users)
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {bowArr hourArr : Array ℕ}
    (hcnt : ∀ f, f < D.faces.size →
      bowArr[f]! = exactBowCount Dw D f ∧ hourArr[f]! = exactHourCount Dw D f)
    (b h bMix hMix : ℕ) :
    let LsArr := (Ls.map NonVerticalLine.toData).toArray
    let res := (emitFacesAndEdgesM LsArr D users bowArr hourArr b h bMix hMix).eval realGeomOracle
    (∀ P ∈ res.1, P.toSet.Nonempty) ∧
    (∀ p ∈ res.1.toSet, pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h) ∧
    (∀ p : Pt, (∀ i < Ls.length, (getLine Ls i).toLine2D.eval p ≠ 0) →
      (pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h → p ∈ res.1.toSet) ∧
      (pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix → res.2 = true)) ∧
    (∀ i < Ls.length, ∀ p : Pt, (getLine Ls i).toLine2D.eval p = 0 →
      (∀ j < Ls.length, j ≠ i → (getLine Ls j).toLine2D.eval p ≠ 0) →
      (pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h → p ∈ res.1.toSet) ∧
      (pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix → res.2 = true)) ∧
    (res.2 = true → ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix) ∧
    (emitFacesAndEdgesM LsArr D users bowArr hourArr b h bMix hMix).countQueries realGeomOracle ≤
      56 * (Ls.length + 4) ^ 2 + 28 * (Ls.length + 3) * Dw.length := by
  have hmemL : ∀ d ∈ Dw, d.line₁ ∈ Ls ∧ d.line₂ ∈ Ls := fun d hd ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_iff_getElem.1 hd
    exact hD.lines_mem w hw hw
  have hmono_loop : ∀ (fs : List ℕ) (acc : PlanarRegionData ℝ) (m : Bool), m = true →
      ((emitFacesAndEdgesLoopM (Ls.map NonVerticalLine.toData).toArray D users bowArr hourArr
        b h bMix hMix fs acc m).eval realGeomOracle).2 = true := by
    intro fs
    induction fs with
    | nil => intro _ m hm; simpa [emitFacesAndEdgesLoopM] using hm
    | cons f rest ihL =>
      intro acc m hm
      simp only [emitFacesAndEdgesLoopM, eval_bind]
      have hmono_e : ∀ (L : List ℕ) (a : PlanarRegionData ℝ) (m' : Bool), m' = true →
          ((emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
            bowArr[f]! hourArr[f]! L a m').eval realGeomOracle).2 = true := by
        intro L; induction L with
        | nil => intro _ m' hm'; simpa [emitFaceEdgesM] using hm'
        | cons z zs ihE =>
          intro a m' hm'; simp only [emitFaceEdgesM, eval_bind]
          cases (D.hedges[z]!).supp with
          | arrLine k =>
            dsimp only; simp only [eval_bind]
            split_ifs
            · simp only [eval_bind]; apply ihE; rw [hm']; rfl
            · apply ihE; rw [hm']; rfl
          | boxLeft | boxRight | boxBottom | boxTop => dsimp only; exact ihE a m' hm'
      split_ifs
      · simp only [eval_bind, eval_pure]; apply ihL; apply hmono_e; rw [hm]; rfl
      · simp only [eval_bind, eval_pure]; apply ihL; apply hmono_e; rw [hm]; rfl
  -- Induct over `fs : List ℕ` (with `∀ f ∈ fs, f < D.faces.size`).
  have hloop : ∀ (fs : List ℕ), (∀ f ∈ fs, f < D.faces.size) →
      ∀ (acc : PlanarRegionData ℝ) (mixHit : Bool),
        let LsArr := (Ls.map NonVerticalLine.toData).toArray
        let res := (emitFacesAndEdgesLoopM LsArr D users bowArr hourArr b h bMix hMix fs acc
          mixHit).eval realGeomOracle
        (∀ p ∈ acc.toSet, p ∈ res.1.toSet) ∧
        (∀ P ∈ res.1, P ∈ acc ∨ P.toSet.Nonempty) ∧
        (∀ p ∈ res.1.toSet, p ∈ acc.toSet ∨
          (pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h)) ∧
        (∀ f ∈ fs, ∀ hf : f < D.faces.size,
          (∀ p : Pt, (∀ i < Ls.length, lineSatClosed (faceSign f i) (getLine Ls i).toLine2D p) →
            exactBowCount Dw D f ≥ b ∧ exactHourCount Dw D f ≥ h → p ∈ res.1.toSet) ∧
          (exactBowCount Dw D f ≥ bMix ∧ exactHourCount Dw D f ≥ hMix → res.2 = true) ∧
          (∀ he ∈ D.faces[f]!, ∀ i < Ls.length, (D.hedges[he]!).supp = .arrLine i →
            ∀ p : Pt, (getLine Ls i).toLine2D.eval p = 0 →
              (∀ j < Ls.length, j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D p) →
              (pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h → p ∈ res.1.toSet) ∧
              (pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix → res.2 = true))) ∧
        (res.2 = true → mixHit = true ∨
          ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix) ∧
        (emitFacesAndEdgesLoopM LsArr D users bowArr hourArr b h bMix hMix fs acc
          mixHit).countQueries realGeomOracle ≤
          fs.length + 21 * (fs.map fun f ↦ (D.faces[f]!).length).sum +
          (fs.map fun f ↦ ((D.faces[f]!).map (edgeScanCost D users)).sum).sum := by
    intro fs
    induction fs with
    | nil =>
      intro _ acc mixHit
      simp only [emitFacesAndEdgesLoopM, eval_pure, countQueries_pure, List.length_nil,
        List.map_nil, List.sum_nil]
      exact ⟨fun _ hp ↦ hp, fun _ hP ↦ Or.inl hP, fun _ hp ↦ Or.inl hp,
        (fun _ hm ↦ by cases hm), fun h1 ↦ Or.inl h1, by omega⟩
    | cons f rest ih =>
      intro hsub acc mixHit
      have hf : f < D.faces.size := hsub f List.mem_cons_self
      have hrest : ∀ x ∈ rest, x < D.faces.size := fun x hx ↦ hsub x (List.mem_cons_of_mem f hx)
      have ⟨hbF, hhF⟩ := hcnt f hf
      obtain ⟨qF, hqF⟩ := (hV.face_valid f hf).open_nonempty
      have hcntF := exactCounts_eq_any_open hV rfl hmemL hf hqF
      have hqF_op : pointHourCountOpen Dw qF = exactHourCount Dw D f := by
        rw [pointHourCountOpen_eq_filter, hcntF.2]; congr 1
        refine List.filter_congr fun d hd ↦ ?_
        obtain ⟨i₁, hi₁, hl1⟩ := List.mem_iff_getElem.1 (hmemL d hd).1
        obtain ⟨i₂, hi₂, hl2⟩ := List.mem_iff_getElem.1 (hmemL d hd).2
        have h1 : d.line₁.toLine2D.eval qF ≠ 0 := by
          have := hqF (.arrLine i₁) hi₁
          rw [EdgeSupport.toLine_arrLine, getLine_eq_getElem hi₁, hl1, lineSat_iff_eval] at this
          split_ifs at this <;> linarith
        have h2 : d.line₂.toLine2D.eval qF ≠ 0 := by
          have := hqF (.arrLine i₂) hi₂
          rw [EdgeSupport.toLine_arrLine, getLine_eq_getElem hi₂, hl2, lineSat_iff_eval] at this
          split_ifs at this <;> linarith
        simp [mem_doubleWedge_open_iff_closed_of_ne h1 h2]
      set mix1 := mixHit || (decide (bowArr[f]! ≥ bMix) && decide (hourArr[f]! ≥ hMix))
      have hmix1_ok : mix1 = true → mixHit = true ∨
          ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix := by
        intro hm1
        simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm1
        rcases hm1 with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · right; refine ⟨qF, ?_, ?_⟩
          · rw [pointBowCountClosed_eq_filter, ← hcntF.1, ← hbF]; exact h1
          · rw [hqF_op, ← hhF]; exact h2
      simp only [emitFacesAndEdgesLoopM, eval_bind, countQueries_bind, countQueries_gTick,
        List.length_cons, List.map_cons, List.sum_cons]
      set acc1 : PlanarRegionData ℝ :=
        (if (decide (bowArr[f]! ≥ b) && decide (hourArr[f]! ≥ h)) = true then do
          let regF ← faceToRegionM (Ls.map NonVerticalLine.toData).toArray D f
          pure (regF :: acc)
        else pure acc).eval realGeomOracle
      have hq_acc1 : (if (decide (bowArr[f]! ≥ b) && decide (hourArr[f]! ≥ h)) = true then do
          let regF ← faceToRegionM (Ls.map NonVerticalLine.toData).toArray D f
          pure (regF :: acc)
        else pure acc).countQueries realGeomOracle ≤ 3 * (D.faces[f]!).length := by
        split_ifs
        · simp only [countQueries_bind, countQueries_pure]
          have := countQueries_faceToRegionM_le (Ls.map NonVerticalLine.toData).toArray D f
          omega
        · simp
      have hacc1_mono : ∀ p ∈ acc.toSet, p ∈ acc1.toSet := by
        intro p hp; dsimp only [acc1]; split_ifs
        · simp only [eval_bind, eval_pure, mem_planarRegionData_toSet, List.mem_cons]
          obtain ⟨P, hP, hpP⟩ := mem_planarRegionData_toSet.1 hp
          exact ⟨P, Or.inr hP, hpP⟩
        · exact hp
      have hacc1_sound : ∀ p ∈ acc1.toSet, p ∈ acc.toSet ∨
          (pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h) := by
        intro p hp; dsimp only [acc1] at hp; split_ifs at hp with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          simp only [eval_bind, eval_pure, mem_planarRegionData_toSet, List.mem_cons] at hp
          obtain ⟨P, rfl | hP, hpP⟩ := hp
          · right
            have hcl := (eval_faceToRegionM hV hf p).1 hpP
            have hmo := pointCountsClosed_mono_of_cellClosed hmemL
              (fun i hi ↦ hqF (.arrLine i) hi) hcl
            rw [pointBowCountClosed_eq_filter, ← hcntF.1, ← hbF] at hmo
            rw [pointHourCountClosed_eq_filter, ← hcntF.2, ← hhF] at hmo
            exact ⟨le_trans hcond.1 hmo.1, le_trans hcond.2 hmo.2⟩
          · exact Or.inl (mem_planarRegionData_toSet.2 ⟨P, hP, hpP⟩)
        · exact Or.inl hp
      have hacc1_ne : ∀ P ∈ acc1, P ∈ acc ∨ P.toSet.Nonempty := by
        intro P hP; dsimp only [acc1] at hP; split_ifs at hP
        · simp only [eval_bind, eval_pure, List.mem_cons] at hP
          rcases hP with rfl | hPa
          · right; refine ⟨qF, (eval_faceToRegionM hV hf qF).2 fun i hi ↦ ?_⟩
            have := hqF (.arrLine i) hi
            rw [suppSign_arrLine, EdgeSupport.toLine_arrLine, lineSat_iff_eval] at this
            rw [lineSatClosed_iff_eval]; split_ifs at this ⊢ <;> linarith
          · exact Or.inl hPa
        · exact Or.inl hP
      have hacc1_cov : ∀ p : Pt,
          (∀ i < Ls.length, lineSatClosed (faceSign f i) (getLine Ls i).toLine2D p) →
          exactBowCount Dw D f ≥ b ∧ exactHourCount Dw D f ≥ h → p ∈ acc1.toSet := by
        intro p hcl ⟨hb1, hh1⟩
        have hcond : bowArr[f]! ≥ b ∧ hourArr[f]! ≥ h := ⟨hbF ▸ hb1, hhF ▸ hh1⟩
        have hbc : (decide (bowArr[f]! ≥ b) && decide (hourArr[f]! ≥ h)) = true := by simp [hcond]
        dsimp only [acc1]; simp only [hbc, ↓reduceIte, eval_bind, eval_pure]
        exact Set.mem_iUnion₂.2 ⟨_, List.mem_cons_self, (eval_faceToRegionM hV hf p).2 hcl⟩
      obtain ⟨e1, e1ne, e2, e3, e4, eqQ⟩ :=
        eval_emitFaceEdgesM hD hV hf hbF hhF D.faces[f]! (fun _ h1 ↦ h1) acc1 mix1
      set eRes := (emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
        bowArr[f]! hourArr[f]! D.faces[f]! acc1 mix1).eval realGeomOracle
      obtain ⟨r1, r1ne, r2, r3, r4, rq⟩ := ih hrest eRes.1 eRes.2
      have hstep_eval :
          (if (decide (bowArr[f]! ≥ b) && decide (hourArr[f]! ≥ h)) = true then do
            let regF ← faceToRegionM (Ls.map NonVerticalLine.toData).toArray D f
            let a ← pure (regF :: acc)
            let p ← emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
              bowArr[f]! hourArr[f]! D.faces[f]! a mix1
            emitFacesAndEdgesLoopM (Ls.map NonVerticalLine.toData).toArray D users bowArr hourArr
              b h bMix hMix rest p.1 p.2
          else do
            let a ← pure acc
            let p ← emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
              bowArr[f]! hourArr[f]! D.faces[f]! a mix1
            emitFacesAndEdgesLoopM (Ls.map NonVerticalLine.toData).toArray D users bowArr hourArr
              b h bMix hMix rest p.1 p.2).eval realGeomOracle =
          (emitFacesAndEdgesLoopM (Ls.map NonVerticalLine.toData).toArray D users bowArr hourArr
            b h bMix hMix rest eRes.1 eRes.2).eval realGeomOracle := by
        split_ifs with hc <;> simp [hc, acc1, eRes, eval_bind, eval_pure]
      have hstep_q :
          (if (decide (bowArr[f]! ≥ b) && decide (hourArr[f]! ≥ h)) = true then do
            let regF ← faceToRegionM (Ls.map NonVerticalLine.toData).toArray D f
            let a ← pure (regF :: acc)
            let p ← emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
              bowArr[f]! hourArr[f]! D.faces[f]! a mix1
            emitFacesAndEdgesLoopM (Ls.map NonVerticalLine.toData).toArray D users bowArr hourArr
              b h bMix hMix rest p.1 p.2
          else do
            let a ← pure acc
            let p ← emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
              bowArr[f]! hourArr[f]! D.faces[f]! a mix1
            emitFacesAndEdgesLoopM (Ls.map NonVerticalLine.toData).toArray D users bowArr hourArr
              b h bMix hMix rest p.1 p.2).countQueries realGeomOracle =
          (if (decide (bowArr[f]! ≥ b) && decide (hourArr[f]! ≥ h)) = true then do
            let regF ← faceToRegionM (Ls.map NonVerticalLine.toData).toArray D f
            pure (regF :: acc)
          else pure acc).countQueries realGeomOracle +
          (emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
            bowArr[f]! hourArr[f]! D.faces[f]! acc1 mix1).countQueries realGeomOracle +
          (emitFacesAndEdgesLoopM (Ls.map NonVerticalLine.toData).toArray D users bowArr hourArr
            b h bMix hMix rest eRes.1 eRes.2).countQueries realGeomOracle := by
        split_ifs with hc <;>
          simp [hc, acc1, eRes, eval_pure, countQueries_bind, countQueries_pure,
            Nat.add_assoc]
      rw [hstep_eval, hstep_q]
      refine ⟨fun p hp ↦ r1 p (e1 p (hacc1_mono p hp)),
        fun P hP ↦ (r1ne P hP).elim (fun h1 ↦ (e1ne P h1).elim (hacc1_ne P) Or.inr) Or.inr,
        fun p hp ↦ (r2 p hp).elim (fun h1 ↦ (e2 p h1).elim (hacc1_sound p) Or.inr) Or.inr,
        fun g hg hg_lt ↦ ?_,
        fun hm ↦ (r4 hm).elim (fun h1 ↦ (e4 h1).elim hmix1_ok Or.inr) Or.inr, by omega⟩
      · rcases List.mem_cons.1 hg with rfl | hgm
        · refine ⟨fun p hcl hcond ↦ r1 p (e1 p (hacc1_cov p hcl hcond)),
            fun ⟨hbM, hhM⟩ ↦ ?_, fun he hhe j hj hsx p hp_on hp_sat ↦ ?_⟩
          · have hm1 : mix1 = true := by
              simp only [mix1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              right; rw [hbF, hhF]; exact ⟨hbM, hhM⟩
            have hmono_e : ∀ (L : List ℕ) (a : PlanarRegionData ℝ) (m' : Bool), m' = true →
                ((emitFaceEdgesM (Ls.map NonVerticalLine.toData).toArray D users b h bMix hMix
                  bowArr[g]! hourArr[g]! L a m').eval realGeomOracle).2 = true := by
              intro L; induction L with
              | nil => intro _ m' hm'; simpa [emitFaceEdgesM] using hm'
              | cons z zs ihE =>
                intro a m' hm'; simp only [emitFaceEdgesM, eval_bind]
                cases (D.hedges[z]!).supp with
                | arrLine k =>
                  dsimp only; simp only [eval_bind]
                  split_ifs
                  · simp only [eval_bind]; apply ihE; rw [hm']; rfl
                  · apply ihE; rw [hm']; rfl
                | boxLeft | boxRight | boxBottom | boxTop => dsimp only; exact ihE a m' hm'
            exact hmono_loop rest eRes.1 eRes.2 (hmono_e D.faces[g]! acc1 mix1 hm1)
          · have hpair := e3 he hhe j hj hsx p hp_on hp_sat
            exact ⟨fun h1 ↦ r1 p (hpair.1 h1), fun h2 ↦ hmono_loop rest eRes.1 eRes.2 (hpair.2 h2)⟩
        · exact r3 g hgm hg_lt
  obtain ⟨_, hne_all, hsound, hcov, hmix, hq⟩ :=
    hloop (List.range D.faces.size) (fun f hf ↦ List.mem_range.1 hf) [] false
  refine ⟨fun P hP ↦ (hne_all P hP).elim (by simp) id,
    fun p hp ↦ (hsound p hp).elim (by simp) id,
    fun p hp_off ↦ ?_, fun i hi p hp_on hp_other ↦ ?_,
    fun hm ↦ (hmix hm).elim (by simp) id, ?_⟩
  · -- Case 2D open cell (`p` off all lines in `Ls`)!
    have hp_offL : ∀ ℓ ∈ Ls, ℓ.toLine2D.eval p ≠ 0 := by
      intro ℓ hℓ; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hℓ
      rw [← getLine_eq_getElem hi]; exact hp_off i hi
    obtain ⟨q, hqx1, hqx2, hqy1, hqy2, hq_offL, hsame⟩ :=
      bbox_open_cell_witness_in_box hV.hbbox hp_offL
    have hq_off : ∀ i, i < Ls.length → (getLine Ls i).toLine2D.eval q ≠ 0 := by
      intro i hi
      exact hq_offL (getLine Ls i) (by rw [getLine_eq_getElem hi]; exact List.getElem_mem hi)
    obtain ⟨f, hf, hqF⟩ := hV.faces_cover q hqx1 hqx2 hqy1 hqy2 hq_off
    have hp_sat : ∀ i, i < Ls.length → lineSat (faceSign f i) (getLine Ls i).toLine2D p := by
      intro i hi
      have hqi := hqF (.arrLine i) hi
      have h1 := hsame (getLine Ls i) (by rw [getLine_eq_getElem hi]; exact List.getElem_mem hi)
      have hne := hp_off i hi
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
            lineSat_iff_eval] at hqi ⊢
      cases hb : faceSign f i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hqi ⊢
      · exact lt_of_le_of_ne (not_lt.1 (fun hgt ↦ by linarith [h1.2 hgt])) hne
      · exact h1.1 hqi
    have hp_cl : ∀ i, i < Ls.length → lineSatClosed (faceSign f i) (getLine Ls i).toLine2D p := by
      intro i hi; have h1 := hp_sat i hi; rw [lineSat_iff_eval] at h1; rw [lineSatClosed_iff_eval]
      split_ifs at h1 ⊢ <;> linarith
    have hq_eq := exactCounts_eq_any_open hV rfl hmemL hf hqF
    have hp_eq : pointBowCountClosed Dw p = exactBowCount Dw D f ∧
        pointHourCountClosed Dw p = exactHourCount Dw D f ∧
        pointHourCountOpen Dw p = exactHourCount Dw D f := by
      have hmo1 := pointCountsClosed_mono_of_cellClosed hmemL
        (fun i hi ↦ hqF (.arrLine i) hi) hp_cl
      have hmo2 := pointCountsClosed_mono_of_cellClosed hmemL hp_sat
        (fun i hi ↦ show lineSatClosed (faceSign f i) (getLine Ls i).toLine2D q from by
          have h1 := hqF (.arrLine i) hi
          simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
                lineSat_iff_eval] at h1
          rw [lineSatClosed_iff_eval]
          by_cases hfi : faceSign f i = true
          · simp only [hfi, ↓reduceIte] at h1 ⊢; linarith
          · have hfi' : faceSign f i = false := Bool.eq_false_iff.2 hfi
            simp only [hfi', Bool.false_eq_true, ↓reduceIte] at h1 ⊢; linarith)
      have hcb : pointBowCountClosed Dw p = exactBowCount Dw D f := by
        have hq1 : pointBowCountClosed Dw q = exactBowCount Dw D f := by
          rw [pointBowCountClosed_eq_filter, ← hq_eq.1]
        omega
      have hch : pointHourCountClosed Dw p = exactHourCount Dw D f := by
        have hq2 : pointHourCountClosed Dw q = exactHourCount Dw D f := by
          rw [pointHourCountClosed_eq_filter, ← hq_eq.2]
        omega
      have hop : pointHourCountOpen Dw p = pointHourCountClosed Dw p := by
        rw [pointHourCountOpen_eq_filter, pointHourCountClosed_eq_filter]; congr 1
        refine List.filter_congr fun d hd ↦ ?_
        have h1 : d.line₁.toLine2D.eval p ≠ 0 := hp_offL d.line₁ (hmemL d hd).1
        have h2 : d.line₂.toLine2D.eval p ≠ 0 := hp_offL d.line₂ (hmemL d hd).2
        simp [mem_doubleWedge_open_iff_closed_of_ne h1 h2]
      exact ⟨hcb, hch, by omega⟩
    have hf_cov := hcov f (List.mem_range.2 hf) hf
    exact ⟨fun ⟨hb1, hh1⟩ ↦ hf_cov.1 p hp_cl ⟨by omega, by omega⟩,
      fun ⟨hb1, hh1⟩ ↦ hf_cov.2.1 ⟨by omega, by omega⟩⟩
  · -- Case 1D open facet (`p` on `Ls[i]` and off all `j ≠ i`)!
    classical
    let σL : NonVerticalLine → Bool := fun ℓ ↦ decide (0 < ℓ.toLine2D.eval p)
    have hpy : p 1 = (getLine Ls i).eval (p 0) := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at hp_on
      simp only [NonVerticalLine.eval_coords]; linarith
    have hi_mem : getLine Ls i ∈ Ls := by
      rw [getLine_eq_getElem hi]; exact List.getElem_mem hi
    have hfac_p : ∀ ℓ' ∈ Ls, ℓ' ≠ getLine Ls i → lineSat (σL ℓ') ℓ'.toLine2D p := by
      intro ℓ' hℓ' hne'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hℓ'
      have hjne : j ≠ i := fun h1 ↦ hne' (by subst h1; exact (getLine_eq_getElem hi).symm)
      have hne0 := hp_other j hj hjne
      rw [getLine_eq_getElem hj] at hne0
      simp only [σL, lineSat_iff_eval]
      split_ifs with hpos
      · exact of_decide_eq_true hpos
      · exact lt_of_le_of_ne (not_lt.1 (of_decide_eq_false (Bool.eq_false_iff.2 hpos))) hne0
    obtain ⟨p', hp'x, hp'y, hp'eq, hp'sat⟩ :=
      bbox_facet_witness_in_box hV.hbbox hi_mem hpy hfac_p
    -- Perturb `p'` slightly vertically `(p' 0, p' 1 + ε)` into an open cell `f`!
    have hex_ε : ∃ ε : ℝ, 0 < ε ∧ -D.ym < p' 1 + ε ∧ p' 1 + ε < D.ym ∧
        ∀ j, j < Ls.length → j ≠ i →
          lineSat (σL (getLine Ls j)) (getLine Ls j).toLine2D (mkPt (p' 0) (p' 1 + ε)) := by
      have haux : ∀ L : List ℕ, (∀ j ∈ L, j < Ls.length ∧ j ≠ i) →
          ∃ ε : ℝ, 0 < ε ∧ -D.ym < p' 1 + ε ∧ p' 1 + ε < D.ym ∧
            ∀ j ∈ L, lineSat (σL (getLine Ls j)) (getLine Ls j).toLine2D
              (mkPt (p' 0) (p' 1 + ε)) := by
        intro L
        induction L with
        | nil =>
          intro _
          rcases abs_lt.1 hp'y with ⟨hl, hu⟩
          exact ⟨(D.ym - p' 1) / 2, by linarith, by linarith, by linarith, fun _ h1 ↦ by cases h1⟩
        | cons j js ihL =>
          intro hall
          obtain ⟨ε₁, hε1, hlo1, hhi1, hjs⟩ := ihL fun x hx ↦ hall x (List.mem_cons_of_mem j hx)
          obtain ⟨hj, hjne⟩ := hall j List.mem_cons_self
          have hj_mem : getLine Ls j ∈ Ls := by
            rw [getLine_eq_getElem hj]; exact List.getElem_mem hj
          have hj_neL : getLine Ls j ≠ getLine Ls i := fun h1 ↦ by
            rw [getLine_eq_getElem hj, getLine_eq_getElem hi] at h1
            exact hjne ((List.Nodup.getElem_inj_iff hV.hnodup).1 h1)
          have hsatj := hp'sat (getLine Ls j) hj_mem hj_neL
          have hval : ∀ e : ℝ, (getLine Ls j).toLine2D.eval (mkPt (p' 0) (p' 1 + e)) =
              (getLine Ls j).toLine2D.eval p' - e := by
            intro e; simp [Line2D.eval_coords]; ring
          set δ := |(getLine Ls j).toLine2D.eval p'| / 2
          have hδ : 0 < δ := by
            dsimp only [δ]; apply div_pos _ two_pos; rw [abs_pos]
            rw [lineSat_iff_eval] at hsatj; split_ifs at hsatj <;> linarith
          refine ⟨min ε₁ δ, lt_min hε1 hδ,
            by linarith [(abs_lt.1 hp'y).1, lt_min hε1 hδ],
            by linarith [min_le_left ε₁ δ], fun x hx ↦ ?_⟩
          rcases List.mem_cons.1 hx with rfl | hm
          · rw [lineSat_iff_eval, hval]; rw [lineSat_iff_eval] at hsatj
            have hle : min ε₁ δ ≤ δ := min_le_right _ _
            dsimp only [δ] at hle ⊢
            split_ifs at hsatj ⊢
            · rw [abs_of_pos hsatj] at hle ⊢; linarith
            · have hpos : 0 < min ε₁ δ := lt_min hε1 hδ
              dsimp only [δ] at hpos; rw [abs_of_neg hsatj] at hpos ⊢; linarith
          · have hjs' := hjs x hm
            have hle : min ε₁ δ ≤ ε₁ := min_le_left _ _
            have hx_ne : getLine Ls x ≠ getLine Ls i := fun h1 ↦ by
              obtain ⟨hx1, hx2⟩ := hall x (List.mem_cons_of_mem j hm)
              rw [getLine_eq_getElem hx1, getLine_eq_getElem hi] at h1
              exact hx2 ((List.Nodup.getElem_inj_iff hV.hnodup).1 h1)
            have hx_mem : getLine Ls x ∈ Ls := by
              obtain ⟨hx1, _⟩ := hall x (List.mem_cons_of_mem j hm)
              rw [getLine_eq_getElem hx1]; exact List.getElem_mem hx1
            have hsatx := hp'sat (getLine Ls x) hx_mem hx_ne
            have hvalx : ∀ e : ℝ, (getLine Ls x).toLine2D.eval (mkPt (p' 0) (p' 1 + e)) =
                (getLine Ls x).toLine2D.eval p' - e := by
              intro e; simp [Line2D.eval_coords]; ring
            rw [lineSat_iff_eval, hvalx] at hjs' ⊢; rw [lineSat_iff_eval] at hsatx
            have hpos : 0 < min ε₁ δ := lt_min hε1 hδ
            split_ifs at hsatx hjs' ⊢ <;> linarith
      obtain ⟨ε, hε, hlo, hhi, hall⟩ :=
        haux ((List.range Ls.length).filter (· ≠ i)) (fun j hj ↦ by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj; exact hj)
      exact ⟨ε, hε, hlo, hhi, fun j hj hjne ↦ hall j (by simp [hj, hjne])⟩
    obtain ⟨ε, hε, hlo, hhi, hq_other⟩ := hex_ε
    set q := mkPt (p' 0) (p' 1 + ε)
    have hq_off : ∀ j, j < Ls.length → (getLine Ls j).toLine2D.eval q ≠ 0 := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [q, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords, mkPt_zero, mkPt_one]
        simp only [NonVerticalLine.eval_coords] at hp'eq; linarith
      · have := hq_other j hj hji; rw [lineSat_iff_eval] at this; split_ifs at this <;> linarith
    obtain ⟨f, hf, hqF⟩ := hV.faces_cover q (abs_lt.1 hp'x).1 (abs_lt.1 hp'x).2 hlo hhi hq_off
    have hsign_eq : ∀ j, j < Ls.length → j ≠ i → faceSign f j = σL (getLine Ls j) := by
      intro j hj hjne
      have h1 := hqF (.arrLine j) hj
      have h2 := hq_other j hj hjne
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
            lineSat_iff_eval] at h1 h2
      cases hb1 : faceSign f j <;> cases hb2 : σL (getLine Ls j) <;>
        simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at h1 h2
      · rfl
      · linarith
      · linarith
      · rfl
    have hp'_on : ((EdgeSupport.arrLine i).toLine Ls D.xm D.ym).eval p' = 0 := by
      simp only [EdgeSupport.toLine_arrLine,
          NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
            Line2D.eval_coords]
      simp only [NonVerticalLine.eval_coords] at hp'eq; linarith
    have hp'_fac : ∀ s' : EdgeSupport, ValidSupport Ls.length s' → s' ≠ .arrLine i →
        lineSat (suppSign (faceSign f) s') (s'.toLine Ls D.xm D.ym) p' := by
      intro s' hs' hsne
      rcases abs_lt.1 hp'x with ⟨hxl, hxu⟩; rcases abs_lt.1 hp'y with ⟨hyl, hyu⟩
      cases s' with
      | boxLeft =>
        simp [lineSat_iff_eval, Line2D.eval_coords]; linarith
      | boxRight =>
        simp [lineSat_iff_eval, Line2D.eval_coords]; linarith
      | boxBottom =>
        simp [lineSat_iff_eval, Line2D.eval_coords]; linarith
      | boxTop =>
        simp [lineSat_iff_eval, Line2D.eval_coords]; linarith
      | arrLine j =>
        have hjne : j ≠ i := fun h1 ↦ hsne (by rw [h1])
        have hj_mem : getLine Ls j ∈ Ls := by
          rw [getLine_eq_getElem hs']; exact List.getElem_mem hs'
        have hj_neL : getLine Ls j ≠ getLine Ls i := fun h1 ↦ by
          rw [getLine_eq_getElem hs', getLine_eq_getElem hi] at h1
          exact hjne ((List.Nodup.getElem_inj_iff hV.hnodup).1 h1)
        simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine]
        rw [hsign_eq j hs' hjne]
        exact hp'sat (getLine Ls j) hj_mem hj_neL
    obtain ⟨he, hhe, hsu⟩ :=
      (hV.face_valid f hf).facet_covered (.arrLine i) hi ⟨p', hp'_on, hp'_fac⟩
    have hp_sat_f : ∀ j < Ls.length, j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D p := by
      intro j hj hjne
      rw [hsign_eq j hj hjne]
      have hj_mem : getLine Ls j ∈ Ls := by
        rw [getLine_eq_getElem hj]; exact List.getElem_mem hj
      have hj_neL : getLine Ls j ≠ getLine Ls i := fun h1 ↦ by
        rw [getLine_eq_getElem hj, getLine_eq_getElem hi] at h1
        exact hjne ((List.Nodup.getElem_inj_iff hV.hnodup).1 h1)
      exact hfac_p (getLine Ls j) hj_mem hj_neL
    exact (hcov f (List.mem_range.2 hf) hf).2.2 he hhe i hi hsu p hp_on hp_sat_f
  · have hdeg := sum_all_deg_le hV
    have hfsz := faces_size_le hV
    have hscan := sum_all_edgeScanCost_le hD hV (List.range D.faces.size) List.nodup_range
      fun f hf ↦ List.mem_range.1 hf
    rw [List.length_range] at hq
    simp only [emitFacesAndEdgesM]
    omega

end Papers.arxiv_2604_23330

end
