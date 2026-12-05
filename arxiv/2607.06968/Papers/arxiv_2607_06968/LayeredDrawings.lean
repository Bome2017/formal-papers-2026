module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06968.Drawings

import Mathlib.Tactic.Linarith

/-!
# Layered Drawings (Styles 1 and 3)

This module formalizes layered drawings (Styles 1 and 3) from Sections 2.3 and 3.2 of Chiu,
Eppstein, Goodrich, and Liu, *Layer-Respecting Linear Graph Layouts* (`arXiv:2607.06968`,
`main.tex`).

## Main definitions

- `Style3Drawing`: layered drawing with intralayer quarter-circle arcs drawn above or below their
  layer line and straight interlayer segments satisfying Constraints 1–3.
- `Style1Drawing`: layered drawing with all intralayer quarter-circle arcs drawn above their layer
  line.
- `mkStyle1Drawing`, `mkStyle3Drawing`: explicit geometric realizations from per-layer orderings.

## Main results

- `Style3Drawing.crossings_eq_comb_xCoord`, `Style3Drawing.crossings_eq_comb`,
  `Style1Drawing.crossings_eq_comb`: geometric crossing counts equal combinatorial crossing counts
  determined solely by per-layer vertex orderings and intralayer arc sides (via Lemmas 3, 4, 5).
- `mkStyle1Drawing_crossings`, `mkStyle3Drawing_crossings`: realizations achieve exact
  combinatorial crossing counts.
-/

public section

namespace Papers.arxiv_2607_06968

section LayeredDrawingDefs

variable {V : Type*} {G : SimpleGraph V}

/-- **Style 3 drawing** (layered drawing with intralayer quarter-circle arcs above or below their
layer line and straight interlayer segments satisfying Constraints 1–3, `main.tex:356-380`,
`460-483`). -/
@[ext]
structure Style3Drawing (G : SimpleGraph V) (L : Layering G) where
  /-- Horizontal `x`-coordinates of vertices (distinct within each layer). -/
  xCoord : V → ℝ
  /-- Distinct vertices in the same layer have distinct `x`-coordinates. -/
  xCoord_injOn_layer : ∀ u v : V, L.layer u = L.layer v → xCoord u = xCoord v → u = v
  /-- Vertical `y`-coordinates of the horizontal layer lines (strictly decreasing). -/
  yLayer : Fin L.height → ℝ
  /-- Earlier layers lie strictly above later layers. -/
  yLayer_strictAnti : StrictAnti yLayer
  /-- Constraint 2 (`main.tex:372,377`): interlayer segments have angle at least 45 degrees. -/
  constraint2_angle : ∀ (i : Fin L.height) (hi : 0 < i.val) (u v : V),
    L.layer u = ⟨i.val - 1, by omega⟩ → L.layer v = i →
    |xCoord u - xCoord v| ≤ yLayer ⟨i.val - 1, by omega⟩ - yLayer i
  /-- Constraint 3 (`main.tex:373,378`): layer spacing separates quarter-circle arcs of distinct
  layers. -/
  constraint3_clearance : ∀ (i : Fin L.height) (hi : 0 < i.val) (a₁ b₁ a₂ b₂ : V),
    L.layer a₁ = ⟨i.val - 1, by omega⟩ → L.layer b₁ = ⟨i.val - 1, by omega⟩ →
    L.layer a₂ = i → L.layer b₂ = i →
    (Real.sqrt 2 - 1) * max |xCoord b₁ - xCoord a₁| |xCoord b₂ - xCoord a₂| <
      yLayer ⟨i.val - 1, by omega⟩ - yLayer i
  /-- Side (`above` or `below`) for each intralayer edge. -/
  edgeSide : G.edgeSet → ArcSide

/-- Open plane curve in `ℝ × ℝ` representing an edge in a Style 3 layered drawing:
a quarter-circle arc on its layer line if intralayer, or a straight line segment between
consecutive layers if interlayer. -/
noncomputable def Style3Drawing.edgeCurve {L : Layering G} (D : Style3Drawing G L)
    (e : G.edgeSet) : Set (ℝ × ℝ) :=
  if L.edgeIsIntralayer e then
    openQuarterCircleArc (chordLo D.xCoord e.1) (chordHi D.xCoord e.1)
      (D.yLayer (L.edgeMaxLayer e)) (D.edgeSide e)
  else
    openSegment2D (L.edgeTopVal D.xCoord e, D.yLayer (L.edgeMinLayer e))
      (L.edgeBotVal D.xCoord e, D.yLayer (L.edgeMaxLayer e))

private lemma Style3Drawing.intra_height_lt_gap {L : Layering G} (D : Style3Drawing G L)
    {e : G.edgeSet} (hintra : L.edgeIsIntralayer e) {j : Fin L.height} (hj : 0 < j.val)
    (heq : L.edgeMaxLayer e = j ∨ L.edgeMaxLayer e = ⟨j.val - 1, by omega⟩) :
    (Real.sqrt 2 - 1) * (chordHi D.xCoord e.1 - chordLo D.xCoord e.1) <
      D.yLayer ⟨j.val - 1, by omega⟩ - D.yLayer j := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hsame : L.layer u = L.layer v := (L.edgeIsIntralayer_mk he).mp hintra
    have hmax : L.edgeMaxLayer ⟨s(u, v), he⟩ = L.layer u := by
      simp [Layering.edgeMaxLayer_mk, hsame]
    have hdiff : chordHi D.xCoord s(u, v) - chordLo D.xCoord s(u, v) =
        |D.xCoord v - D.xCoord u| := by
      simp only [chordHi_mk, chordLo_mk]
      rcases le_total (D.xCoord u) (D.xCoord v) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
    rw [hdiff]
    have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    rcases heq with hcur | hprev
    · obtain ⟨w, hw⟩ := L.surjective ⟨j.val - 1, by omega⟩
      have hc := D.constraint3_clearance j hj w w u v hw hw (hmax.symm.trans hcur)
        (hsame.symm.trans (hmax.symm.trans hcur))
      have hle : |D.xCoord v - D.xCoord u| ≤
          max |D.xCoord w - D.xCoord w| |D.xCoord v - D.xCoord u| :=
        le_max_right _ _
      nlinarith
    · obtain ⟨w, hw⟩ := L.surjective j
      have hc := D.constraint3_clearance j hj u v w w (hmax.symm.trans hprev)
        (hsame.symm.trans (hmax.symm.trans hprev)) hw hw
      have hle : |D.xCoord v - D.xCoord u| ≤
          max |D.xCoord v - D.xCoord u| |D.xCoord w - D.xCoord w| :=
        le_max_left _ _
      nlinarith

private lemma Style3Drawing.intra_endpoints_lt {L : Layering G} (D : Style3Drawing G L)
    {e : G.edgeSet} (hintra : L.edgeIsIntralayer e) :
    chordLo D.xCoord e.1 < chordHi D.xCoord e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hsame : L.layer u = L.layer v := (L.edgeIsIntralayer_mk he).mp hintra
    have hne : D.xCoord u ≠ D.xCoord v := fun h ↦ G.ne_of_adj he (D.xCoord_injOn_layer u v hsame h)
    simp only [chordLo_mk, chordHi_mk]
    exact min_lt_max.mpr hne

private lemma Style3Drawing.inter_angle {L : Layering G} (D : Style3Drawing G L)
    {e : G.edgeSet} (hinter : ¬ L.edgeIsIntralayer e) :
    |L.edgeTopVal D.xCoord e - L.edgeBotVal D.xCoord e| ≤
      D.yLayer (L.edgeMinLayer e) - D.yLayer (L.edgeMaxLayer e) := by
  have hsucc := L.edgeMaxLayer_eq_add_one_of_not_intralayer hinter
  have hi : 0 < (L.edgeMaxLayer e).val := by omega
  have hprev : L.edgeMinLayer e = ⟨(L.edgeMaxLayer e).val - 1, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : L.layer u ≠ L.layer v := (L.edgeIsIntralayer_mk he).not.mp hinter
    rcases lt_or_gt_of_ne hne with huv | hvu
    · have hmin : L.edgeMinLayer ⟨s(u, v), he⟩ = L.layer u := by
        simp [Layering.edgeMinLayer_mk, min_eq_left huv.le]
      have hmax : L.edgeMaxLayer ⟨s(u, v), he⟩ = L.layer v := by
        simp [Layering.edgeMaxLayer_mk, max_eq_right huv.le]
      have htop : L.edgeTopVal D.xCoord ⟨s(u, v), he⟩ = D.xCoord u := by
        simp [Layering.edgeTopVal_mk, huv]
      have hbot : L.edgeBotVal D.xCoord ⟨s(u, v), he⟩ = D.xCoord v := by
        simp [Layering.edgeBotVal_mk, huv]
      rw [htop, hbot, hprev]
      exact D.constraint2_angle (L.edgeMaxLayer ⟨s(u, v), he⟩) hi u v
        (hmin.symm.trans hprev) hmax.symm
    · have hmin : L.edgeMinLayer ⟨s(u, v), he⟩ = L.layer v := by
        simp [Layering.edgeMinLayer_mk, min_eq_right hvu.le]
      have hmax : L.edgeMaxLayer ⟨s(u, v), he⟩ = L.layer u := by
        simp [Layering.edgeMaxLayer_mk, max_eq_left hvu.le]
      have htop : L.edgeTopVal D.xCoord ⟨s(u, v), he⟩ = D.xCoord v := by
        simp [Layering.edgeTopVal_mk, lt_asymm hvu, hvu]
      have hbot : L.edgeBotVal D.xCoord ⟨s(u, v), he⟩ = D.xCoord u := by
        simp [Layering.edgeBotVal_mk, lt_asymm hvu, hvu]
      rw [htop, hbot, hprev]
      exact D.constraint2_angle (L.edgeMaxLayer ⟨s(u, v), he⟩) hi v u
        (hmin.symm.trans hprev) hmax.symm

private lemma Style3Drawing.edgeCurve_inter_mixed_iff {L : Layering G} (D : Style3Drawing G L)
    {e₁ e₂ : G.edgeSet} (h₁ : L.edgeIsIntralayer e₁) (h₂ : ¬ L.edgeIsIntralayer e₂) :
    ¬ Disjoint (D.edgeCurve e₁) (D.edgeCurve e₂) ↔
      (L.edgeMaxLayer e₁ = L.edgeMinLayer e₂ ∧ D.edgeSide e₁ = .below ∧
        chordLo D.xCoord e₁.1 < L.edgeTopVal D.xCoord e₂ ∧
        L.edgeTopVal D.xCoord e₂ < chordHi D.xCoord e₁.1) ∨
      (L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ ∧ D.edgeSide e₁ = .above ∧
        chordLo D.xCoord e₁.1 < L.edgeBotVal D.xCoord e₂ ∧
        L.edgeBotVal D.xCoord e₂ < chordHi D.xCoord e₁.1) := by
  unfold Style3Drawing.edgeCurve
  simp only [h₁, h₂, ↓reduceIte]
  rw [disjoint_comm]
  have hsucc := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₂
  have hj : 0 < (L.edgeMaxLayer e₂).val := by omega
  have hprev : L.edgeMinLayer e₂ = ⟨(L.edgeMaxLayer e₂).val - 1, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  have hne_ml : L.edgeMinLayer e₂ ≠ L.edgeMaxLayer e₂ := fun h ↦ by
    have := congrArg Fin.val h; omega
  have hlt_y : D.yLayer (L.edgeMaxLayer e₂) < D.yLayer (L.edgeMinLayer e₂) :=
    D.yLayer_strictAnti (by change (L.edgeMinLayer e₂).val < (L.edgeMaxLayer e₂).val; omega)
  have hab : chordLo D.xCoord e₁.1 < chordHi D.xCoord e₁.1 := D.intra_endpoints_lt h₁
  have hangle := D.inter_angle h₂
  by_cases htop : L.edgeMaxLayer e₁ = L.edgeMinLayer e₂
  · cases hs : D.edgeSide e₁
    · simp only [htop, hne_ml, reduceCtorEq, false_and, and_false, or_self, iff_false, not_not]
      rw [Set.disjoint_left]
      intro p hp_seg hp_arc
      rw [mem_openSegment2D_iff] at hp_seg
      rw [mem_openQuarterCircleArc_iff] at hp_arc
      rcases hp_seg with ⟨t, ht0, ht1, _, hy_seg⟩
      rcases hp_arc with ⟨ha, hb, hy_arc⟩
      have hq := quarterCircleHeight_pos ha hb
      simp only [ArcSide.sign_above, one_mul] at hy_arc
      nlinarith
    · simp only [htop, hne_ml, true_and, false_and, or_false]
      have hgap := D.intra_height_lt_gap h₁ hj (Or.inr (htop.trans hprev))
      rw [← hprev] at hgap
      have hclear : (Real.sqrt 2 - 1) / 2 * (chordHi D.xCoord e₁.1 - chordLo D.xCoord e₁.1) <
          D.yLayer (L.edgeMinLayer e₂) - D.yLayer (L.edgeMaxLayer e₂) := by
        have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
          have : (1 : ℝ) < Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
        nlinarith
      rw [lemma_mixed_belowTop_cross_iff hlt_y hab hangle hclear, not_not]
  · by_cases hbot : L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂
    · cases hs : D.edgeSide e₁
      · simp only [hbot, hne_ml.symm, false_and, true_and, false_or]
        have hgap := D.intra_height_lt_gap h₁ hj (Or.inl hbot)
        rw [← hprev] at hgap
        have hclear : (Real.sqrt 2 - 1) / 2 * (chordHi D.xCoord e₁.1 - chordLo D.xCoord e₁.1) <
            D.yLayer (L.edgeMinLayer e₂) - D.yLayer (L.edgeMaxLayer e₂) := by
          have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
            have : (1 : ℝ) < Real.sqrt 2 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
            linarith
          nlinarith
        rw [lemma_mixed_aboveBot_cross_iff hlt_y hab hangle hclear, not_not]
      · simp only [hbot, hne_ml.symm, reduceCtorEq, false_and, and_false, or_self, iff_false,
          not_not]
        rw [Set.disjoint_left]
        intro p hp_seg hp_arc
        rw [mem_openSegment2D_iff] at hp_seg
        rw [mem_openQuarterCircleArc_iff] at hp_arc
        rcases hp_seg with ⟨t, ht0, ht1, _, hy_seg⟩
        rcases hp_arc with ⟨ha, hb, hy_arc⟩
        have hq := quarterCircleHeight_pos ha hb
        simp only [ArcSide.sign_below, neg_mul, one_mul] at hy_arc
        nlinarith
    · simp only [htop, hbot, false_and, or_self, iff_false, not_not]
      rw [Set.disjoint_left]
      intro p hp_seg hp_arc
      rw [mem_openSegment2D_iff] at hp_seg
      rw [mem_openQuarterCircleArc_iff] at hp_arc
      rcases hp_seg with ⟨t, ht0, ht1, _, hy_seg⟩
      rcases hp_arc with ⟨ha, hb, hy_arc⟩
      have hseg_lo : D.yLayer (L.edgeMaxLayer e₂) < p.2 := by nlinarith
      have hseg_hi : p.2 < D.yLayer (L.edgeMinLayer e₂) := by nlinarith
      have hlt_or_gt : (L.edgeMaxLayer e₁).val < (L.edgeMinLayer e₂).val ∨
          (L.edgeMaxLayer e₂).val < (L.edgeMaxLayer e₁).val := by
        have h1 : (L.edgeMaxLayer e₁).val ≠ (L.edgeMinLayer e₂).val := fun h ↦ htop (Fin.ext h)
        have h2 : (L.edgeMaxLayer e₁).val ≠ (L.edgeMaxLayer e₂).val := fun h ↦ hbot (Fin.ext h)
        omega
      rcases hlt_or_gt with habove | hbelow
      · let nextI : Fin L.height := ⟨(L.edgeMaxLayer e₁).val + 1, by
          have := (L.edgeMinLayer e₂).isLt; omega⟩
        have hnext_le : nextI ≤ L.edgeMinLayer e₂ := by
          change (L.edgeMaxLayer e₁).val + 1 ≤ (L.edgeMinLayer e₂).val; omega
        have hy_le : D.yLayer (L.edgeMinLayer e₂) ≤ D.yLayer nextI :=
          D.yLayer_strictAnti.antitone hnext_le
        have hgap := D.intra_height_lt_gap h₁ (j := nextI) (by dsimp only [nextI]; omega)
          (Or.inr (Fin.ext (by dsimp only [nextI]; omega)))
        have hq := quarterCircleHeight_le_apex ha.le hb.le
        have hq_pos := quarterCircleHeight_pos ha hb
        have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
          have : (1 : ℝ) < Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
        have hprev_eq : (⟨nextI.val - 1, by omega⟩ : Fin L.height) = L.edgeMaxLayer e₁ :=
          Fin.ext (by dsimp only [nextI]; omega)
        rw [hprev_eq] at hgap
        cases hs : D.edgeSide e₁ with
        | above =>
          rw [hs] at hy_arc
          simp only [ArcSide.sign_above, one_mul] at hy_arc
          have h1 : D.yLayer (L.edgeMinLayer e₂) < D.yLayer (L.edgeMaxLayer e₁) :=
            D.yLayer_strictAnti habove
          linarith
        | below =>
          rw [hs] at hy_arc
          simp only [ArcSide.sign_below, neg_mul, one_mul] at hy_arc
          nlinarith
      · have hi1 : 0 < (L.edgeMaxLayer e₁).val := by omega
        let prevI : Fin L.height := ⟨(L.edgeMaxLayer e₁).val - 1, by omega⟩
        have hprev_ge : L.edgeMaxLayer e₂ ≤ prevI := by
          change (L.edgeMaxLayer e₂).val ≤ (L.edgeMaxLayer e₁).val - 1; omega
        have hy_ge : D.yLayer prevI ≤ D.yLayer (L.edgeMaxLayer e₂) :=
          D.yLayer_strictAnti.antitone hprev_ge
        have hgap := D.intra_height_lt_gap h₁ hi1 (Or.inl rfl)
        have hq := quarterCircleHeight_le_apex ha.le hb.le
        have hq_pos := quarterCircleHeight_pos ha hb
        have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
          have : (1 : ℝ) < Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
        cases hs : D.edgeSide e₁ with
        | above =>
          rw [hs] at hy_arc
          simp only [ArcSide.sign_above, one_mul] at hy_arc
          nlinarith
        | below =>
          rw [hs] at hy_arc
          simp only [ArcSide.sign_below, neg_mul, one_mul] at hy_arc
          have h1 : D.yLayer (L.edgeMaxLayer e₁) < D.yLayer (L.edgeMaxLayer e₂) :=
            D.yLayer_strictAnti hbelow
          linarith

private lemma Style3Drawing.intra_diff_layer_disjoint {L : Layering G} (D : Style3Drawing G L)
    {e₁ e₂ : G.edgeSet} (h₁ : L.edgeIsIntralayer e₁) (h₂ : L.edgeIsIntralayer e₂)
    (hlt : L.edgeMaxLayer e₁ < L.edgeMaxLayer e₂) :
    Disjoint (D.edgeCurve e₁) (D.edgeCurve e₂) := by
  unfold Style3Drawing.edgeCurve
  simp only [h₁, h₂, ↓reduceIte]
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_openQuarterCircleArc_iff] at hp₁ hp₂
  rcases hp₁ with ⟨ha₁, hb₁, hy₁⟩
  rcases hp₂ with ⟨ha₂, hb₂, hy₂⟩
  have hq₁ := quarterCircleHeight_le_apex ha₁.le hb₁.le
  have hq₂ := quarterCircleHeight_le_apex ha₂.le hb₂.le
  have hp₁' := quarterCircleHeight_pos ha₁ hb₁
  have hp₂' := quarterCircleHeight_pos ha₂ hb₂
  have hy_lt : D.yLayer (L.edgeMaxLayer e₂) < D.yLayer (L.edgeMaxLayer e₁) :=
    D.yLayer_strictAnti hlt
  have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  by_cases hadj : (L.edgeMaxLayer e₂).val = (L.edgeMaxLayer e₁).val + 1
  · have hj : 0 < (L.edgeMaxLayer e₂).val := by omega
    have hprev : (⟨(L.edgeMaxLayer e₂).val - 1, by omega⟩ : Fin L.height) = L.edgeMaxLayer e₁ :=
      Fin.ext (by dsimp only; omega)
    have hgap₁ := D.intra_height_lt_gap h₁ hj (Or.inr hprev.symm)
    have hgap₂ := D.intra_height_lt_gap h₂ hj (Or.inl rfl)
    rw [hprev] at hgap₁ hgap₂
    cases hs₁ : D.edgeSide e₁ <;> cases hs₂ : D.edgeSide e₂ <;>
      rw [hs₁] at hy₁ <;> rw [hs₂] at hy₂ <;>
      simp only [ArcSide.sign_above, ArcSide.sign_below, one_mul, neg_mul] at hy₁ hy₂ <;>
      nlinarith
  · have hlt_val : (L.edgeMaxLayer e₁).val < (L.edgeMaxLayer e₂).val := hlt
    let mid : Fin L.height := ⟨(L.edgeMaxLayer e₁).val + 1, by
      have := (L.edgeMaxLayer e₂).isLt; omega⟩
    have hj₂ : 0 < (L.edgeMaxLayer e₂).val := by omega
    let prev₂ : Fin L.height := ⟨(L.edgeMaxLayer e₂).val - 1, by omega⟩
    have hmid_le_prev : mid ≤ prev₂ := by
      change (L.edgeMaxLayer e₁).val + 1 ≤ (L.edgeMaxLayer e₂).val - 1; omega
    have hgap₁ := D.intra_height_lt_gap h₁ (j := mid) (by dsimp only [mid]; omega)
      (Or.inr (Fin.ext (by dsimp only [mid]; omega)))
    have hprev₁ : (⟨mid.val - 1, by omega⟩ : Fin L.height) = L.edgeMaxLayer e₁ :=
      Fin.ext (by dsimp only [mid]; omega)
    rw [hprev₁] at hgap₁
    have hgap₂ := D.intra_height_lt_gap h₂ hj₂ (Or.inl rfl)
    have hy_mid : D.yLayer prev₂ ≤ D.yLayer mid := D.yLayer_strictAnti.antitone hmid_le_prev
    have hy_m1 : D.yLayer mid < D.yLayer (L.edgeMaxLayer e₁) :=
      D.yLayer_strictAnti (by change (L.edgeMaxLayer e₁).val < (L.edgeMaxLayer e₁).val + 1; omega)
    have hy_2p : D.yLayer (L.edgeMaxLayer e₂) < D.yLayer prev₂ :=
      D.yLayer_strictAnti (by change (L.edgeMaxLayer e₂).val - 1 < (L.edgeMaxLayer e₂).val; omega)
    cases hs₁ : D.edgeSide e₁ <;> cases hs₂ : D.edgeSide e₂ <;>
      rw [hs₁] at hy₁ <;> rw [hs₂] at hy₂ <;>
      simp only [ArcSide.sign_above, ArcSide.sign_below, one_mul, neg_mul] at hy₁ hy₂ <;>
      nlinarith

/-- **Style 1 drawing** (layered drawing with all intralayer quarter-circle arcs drawn above their
layer line, `main.tex:234-248`, `460-483`). -/
@[ext]
structure Style1Drawing (G : SimpleGraph V) (L : Layering G) where
  /-- Horizontal `x`-coordinates of vertices (distinct within each layer). -/
  xCoord : V → ℝ
  /-- Distinct vertices in the same layer have distinct `x`-coordinates. -/
  xCoord_injOn_layer : ∀ u v : V, L.layer u = L.layer v → xCoord u = xCoord v → u = v
  /-- Vertical `y`-coordinates of the horizontal layer lines (strictly decreasing). -/
  yLayer : Fin L.height → ℝ
  /-- Earlier layers lie strictly above later layers. -/
  yLayer_strictAnti : StrictAnti yLayer
  /-- Constraint 2: interlayer segments have angle at least 45 degrees. -/
  constraint2_angle : ∀ (i : Fin L.height) (hi : 0 < i.val) (u v : V),
    L.layer u = ⟨i.val - 1, by omega⟩ → L.layer v = i →
    |xCoord u - xCoord v| ≤ yLayer ⟨i.val - 1, by omega⟩ - yLayer i
  /-- Constraint 3: layer spacing separates quarter-circle arcs of distinct layers. -/
  constraint3_clearance : ∀ (i : Fin L.height) (hi : 0 < i.val) (a₁ b₁ a₂ b₂ : V),
    L.layer a₁ = ⟨i.val - 1, by omega⟩ → L.layer b₁ = ⟨i.val - 1, by omega⟩ →
    L.layer a₂ = i → L.layer b₂ = i →
    (Real.sqrt 2 - 1) * max |xCoord b₁ - xCoord a₁| |xCoord b₂ - xCoord a₂| <
      yLayer ⟨i.val - 1, by omega⟩ - yLayer i

/-- Embed a Style 1 drawing into Style 3 with all intralayer arcs drawn above their layer line. -/
def Style1Drawing.toStyle3 {L : Layering G} (D : Style1Drawing G L) : Style3Drawing G L where
  xCoord := D.xCoord
  xCoord_injOn_layer := D.xCoord_injOn_layer
  yLayer := D.yLayer
  yLayer_strictAnti := D.yLayer_strictAnti
  constraint2_angle := D.constraint2_angle
  constraint3_clearance := D.constraint3_clearance
  edgeSide _ := .above

/-- Open plane curve representing an edge in a Style 1 drawing. -/
noncomputable def Style1Drawing.edgeCurve {L : Layering G} (D : Style1Drawing G L)
    (e : G.edgeSet) : Set (ℝ × ℝ) :=
  D.toStyle3.edgeCurve e

end LayeredDrawingDefs

section LayeredDrawingCrossings

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Geometric crossing count of a Style 3 drawing. -/
noncomputable def Style3Drawing.crossings {L : Layering G} (D : Style3Drawing G L) : ℕ :=
  geometricCrossingCount G D.edgeCurve

/-- Geometric crossing count of a Style 1 drawing. -/
noncomputable def Style1Drawing.crossings {L : Layering G} (D : Style1Drawing G L) : ℕ :=
  geometricCrossingCount G D.edgeCurve

/-- Exact geometric-to-combinatorial crossing equivalence for Style 3 (from Lemmas 3, 4, and 5):
the geometric crossing count equals the combinatorial crossing count under `D.xCoord`. -/
theorem Style3Drawing.crossings_eq_comb_xCoord {L : Layering G} (D : Style3Drawing G L) :
    D.crossings = layeredCombCrossings G L D.xCoord D.edgeSide := by
  classical
  unfold Style3Drawing.crossings
  rw [geometricCrossingCount_eq_unorderedPairCount, layeredCombCrossings_eq_unorderedPairCount]
  refine unorderedPairCount_congr _ _ (fun e₁ e₂ ↦ ?_)
  rw [geomEdgeCrosses_iff, layeredCombCrosses_iff]
  by_cases h₁ : L.edgeIsIntralayer e₁ <;> by_cases h₂ : L.edgeIsIntralayer e₂
  · simp only [h₁, h₂, ↓reduceIte]
    by_cases hlay : L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂
    · simp only [hlay, true_and]
      rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hsame₁ : L.layer u₁ = L.layer v₁ := (L.edgeIsIntralayer_mk he₁).mp h₁
          have hsame₂ : L.layer u₂ = L.layer v₂ := (L.edgeIsIntralayer_mk he₂).mp h₂
          have hlu₁ : L.layer u₁ = L.edgeMaxLayer ⟨s(u₁, v₁), he₁⟩ := by
            simp [Layering.edgeMaxLayer_mk, hsame₁]
          have hlu₂ : L.layer u₂ = L.edgeMaxLayer ⟨s(u₂, v₂), he₂⟩ := by
            simp [Layering.edgeMaxLayer_mk, hsame₂]
          by_cases hside : D.edgeSide ⟨s(u₁, v₁), he₁⟩ = D.edgeSide ⟨s(u₂, v₂), he₂⟩
          · simp only [hside, true_and]
            by_cases heq : s(u₁, v₁) = s(u₂, v₂)
            · have hsub : (⟨s(u₁, v₁), he₁⟩ : G.edgeSet) = ⟨s(u₂, v₂), he₂⟩ := Subtype.ext heq
              simp only [hsub, ne_eq, not_true_eq_false, false_and, false_iff]
              rw [heq]; exact isChordCrossing_irrefl D.xCoord _
            · have hsub : (⟨s(u₁, v₁), he₁⟩ : G.edgeSet) ≠ ⟨s(u₂, v₂), he₂⟩ :=
                fun h ↦ heq (congrArg Subtype.val h)
              simp only [hsub, ne_eq, not_false_eq_true, true_and]
              unfold Style3Drawing.edgeCurve
              simp only [h₁, h₂, ↓reduceIte, hlay, hside]
              let i := L.edgeMaxLayer ⟨s(u₂, v₂), he₂⟩
              let xLayer : {w : V // L.layer w = i} → ℝ := fun w ↦ D.xCoord w.1
              have hx_inj : Function.Injective xLayer :=
                fun a b h ↦ Subtype.ext (D.xCoord_injOn_layer a.1 b.1 (a.2.trans b.2.symm) h)
              let a₁ : {w : V // L.layer w = i} := ⟨u₁, hlu₁.trans hlay⟩
              let b₁ : {w : V // L.layer w = i} := ⟨v₁, hsame₁.symm.trans (hlu₁.trans hlay)⟩
              let a₂ : {w : V // L.layer w = i} := ⟨u₂, hlu₂⟩
              let b₂ : {w : V // L.layer w = i} := ⟨v₂, hsame₂.symm.trans hlu₂⟩
              have hab₁ : a₁ ≠ b₁ := fun h ↦ G.ne_of_adj he₁ (congrArg Subtype.val h)
              have hab₂ : a₂ ≠ b₂ := fun h ↦ G.ne_of_adj he₂ (congrArg Subtype.val h)
              have hne_sub : s(a₁, b₁) ≠ s(a₂, b₂) := by
                intro h
                apply heq
                simpa [a₁, b₁, a₂, b₂] using congrArg (Sym2.map Subtype.val) h
              have hlem := openQuarterCircleArc_disjoint_iff_not_isChordCrossing xLayer hx_inj
                hab₁ hab₂ hne_sub (D.yLayer i) (D.edgeSide ⟨s(u₂, v₂), he₂⟩)
              have hlo₁ : chordLo xLayer s(a₁, b₁) = chordLo D.xCoord s(u₁, v₁) := by
                simp [chordLo_mk, xLayer, a₁, b₁]
              have hhi₁ : chordHi xLayer s(a₁, b₁) = chordHi D.xCoord s(u₁, v₁) := by
                simp [chordHi_mk, xLayer, a₁, b₁]
              have hlo₂ : chordLo xLayer s(a₂, b₂) = chordLo D.xCoord s(u₂, v₂) := by
                simp [chordLo_mk, xLayer, a₂, b₂]
              have hhi₂ : chordHi xLayer s(a₂, b₂) = chordHi D.xCoord s(u₂, v₂) := by
                simp [chordHi_mk, xLayer, a₂, b₂]
              have hcc : IsChordCrossing xLayer s(a₁, b₁) s(a₂, b₂) ↔
                  IsChordCrossing D.xCoord s(u₁, v₁) s(u₂, v₂) := by
                simp only [isChordCrossing_iff, hlo₁, hhi₁, hlo₂, hhi₂]
              rw [hlo₁, hhi₁, hlo₂, hhi₂, hcc] at hlem
              rw [hlem, not_not]
          · simp only [hside, false_and, iff_false, not_and, not_not]
            intro _
            unfold Style3Drawing.edgeCurve
            simp only [h₁, h₂, ↓reduceIte, hlay]
            rw [Set.disjoint_left]
            intro p hp₁ hp₂
            rw [mem_openQuarterCircleArc_iff] at hp₁ hp₂
            rcases hp₁ with ⟨ha₁, hb₁, hy₁⟩
            rcases hp₂ with ⟨ha₂, hb₂, hy₂⟩
            have hp₁' := quarterCircleHeight_pos ha₁ hb₁
            have hp₂' := quarterCircleHeight_pos ha₂ hb₂
            cases hs₁ : D.edgeSide ⟨s(u₁, v₁), he₁⟩ <;> cases hs₂ : D.edgeSide ⟨s(u₂, v₂), he₂⟩
            · exact hside (hs₁.trans hs₂.symm)
            · rw [hs₁] at hy₁; rw [hs₂] at hy₂
              simp only [ArcSide.sign_above, ArcSide.sign_below, one_mul, neg_mul] at hy₁ hy₂
              linarith
            · rw [hs₁] at hy₁; rw [hs₂] at hy₂
              simp only [ArcSide.sign_above, ArcSide.sign_below, one_mul, neg_mul] at hy₁ hy₂
              linarith
            · exact hside (hs₁.trans hs₂.symm)
    · simp only [hlay, false_and, iff_false, not_and, not_not]
      intro _
      rcases lt_or_gt_of_ne hlay with hlt | hgt
      · exact D.intra_diff_layer_disjoint h₁ h₂ hlt
      · exact (D.intra_diff_layer_disjoint h₂ h₁ hgt).symm
  · simp only [h₁, h₂, ↓reduceIte]
    have hne : e₁ ≠ e₂ := fun h ↦ h₂ (h ▸ h₁)
    simp only [hne, ne_eq, not_false_eq_true, true_and]
    exact D.edgeCurve_inter_mixed_iff h₁ h₂
  · simp only [h₁, h₂, ↓reduceIte]
    have hne : e₁ ≠ e₂ := fun h ↦ h₁ (h ▸ h₂)
    simp only [hne, ne_eq, not_false_eq_true, true_and]
    rw [disjoint_comm]
    exact D.edgeCurve_inter_mixed_iff h₂ h₁
  · simp only [h₁, h₂, ↓reduceIte]
    by_cases hlay : L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂
    · have hmin_eq : L.edgeMinLayer e₁ = L.edgeMinLayer e₂ := by
        have s₁ := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₁
        have s₂ := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₂
        rw [hlay] at s₁
        apply Fin.ext; omega
      simp only [hlay, true_and]
      by_cases heq : e₁ = e₂
      · subst heq
        simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_or]
        exact ⟨fun ⟨h, _⟩ ↦ lt_irrefl _ h, fun ⟨h, _⟩ ↦ lt_irrefl _ h⟩
      · simp only [heq, ne_eq, not_false_eq_true, true_and]
        have hsucc := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₂
        have hy : D.yLayer (L.edgeMaxLayer e₂) < D.yLayer (L.edgeMinLayer e₂) :=
          D.yLayer_strictAnti (by change (L.edgeMinLayer e₂).val < (L.edgeMaxLayer e₂).val; omega)
        have hxy_ne : L.edgeTopVal D.xCoord e₁ ≠ L.edgeTopVal D.xCoord e₂ ∨
            L.edgeBotVal D.xCoord e₁ ≠ L.edgeBotVal D.xCoord e₂ := by
          rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              have hne1 : L.layer u₁ ≠ L.layer v₁ := (L.edgeIsIntralayer_mk he₁).not.mp h₁
              have hne2 : L.layer u₂ ≠ L.layer v₂ := (L.edgeIsIntralayer_mk he₂).not.mp h₂
              by_contra h
              push Not at h
              rcases h with ⟨ht, hb⟩
              apply heq
              apply Subtype.ext
              dsimp only
              simp only [Layering.edgeTopVal_mk] at ht
              simp only [Layering.edgeBotVal_mk] at hb
              simp only [Layering.edgeMaxLayer_mk] at hlay
              simp only [Layering.edgeMinLayer_mk] at hmin_eq
              rcases lt_or_gt_of_ne hne1 with h1' | h1' <;>
                rcases lt_or_gt_of_ne hne2 with h2' | h2'
              · simp only [h1', h2', ↓reduceIte] at ht hb
                rw [min_eq_left h1'.le, min_eq_left h2'.le] at hmin_eq
                rw [max_eq_right h1'.le, max_eq_right h2'.le] at hlay
                rw [D.xCoord_injOn_layer u₁ u₂ hmin_eq ht, D.xCoord_injOn_layer v₁ v₂ hlay hb]
              · simp only [h1', lt_asymm h2', h2', ↓reduceIte] at ht hb
                rw [min_eq_left h1'.le, min_eq_right h2'.le] at hmin_eq
                rw [max_eq_right h1'.le, max_eq_left h2'.le] at hlay
                rw [D.xCoord_injOn_layer u₁ v₂ hmin_eq ht, D.xCoord_injOn_layer v₁ u₂ hlay hb,
                  Sym2.eq_swap]
              · simp only [lt_asymm h1', h1', h2', ↓reduceIte] at ht hb
                rw [min_eq_right h1'.le, min_eq_left h2'.le] at hmin_eq
                rw [max_eq_left h1'.le, max_eq_right h2'.le] at hlay
                rw [D.xCoord_injOn_layer v₁ u₂ hmin_eq ht, D.xCoord_injOn_layer u₁ v₂ hlay hb,
                  Sym2.eq_swap]
              · simp only [lt_asymm h1', h1', lt_asymm h2', h2', ↓reduceIte] at ht hb
                rw [min_eq_right h1'.le, min_eq_right h2'.le] at hmin_eq
                rw [max_eq_left h1'.le, max_eq_left h2'.le] at hlay
                rw [D.xCoord_injOn_layer v₁ v₂ hmin_eq ht, D.xCoord_injOn_layer u₁ u₂ hlay hb]
        unfold Style3Drawing.edgeCurve
        simp only [h₁, h₂, ↓reduceIte, hlay, hmin_eq]
        have hlem := lemma_interlayer_cross_iff (V := Unit ⊕ Unit ⊕ Unit ⊕ Unit)
          (fun s ↦ match s with
            | .inl () => L.edgeTopVal D.xCoord e₁
            | .inr (.inl ()) => L.edgeBotVal D.xCoord e₁
            | .inr (.inr (.inl ())) => L.edgeTopVal D.xCoord e₂
            | .inr (.inr (.inr ())) => L.edgeBotVal D.xCoord e₂)
          hy (u := .inl ()) (v := .inr (.inl ()))
          (u' := .inr (.inr (.inl ()))) (v' := .inr (.inr (.inr ()))) hxy_ne
        dsimp only at hlem
        rw [hlem.not, not_le]
        constructor
        · intro hneg
          rcases lt_or_gt_of_ne (by intro h0; rw [h0, zero_mul] at hneg; linarith :
              L.edgeTopVal D.xCoord e₁ - L.edgeTopVal D.xCoord e₂ ≠ 0) with hlt | hgt
          · exact Or.inl ⟨by linarith, by nlinarith⟩
          · exact Or.inr ⟨by linarith, by nlinarith⟩
        · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩) <;> nlinarith
    · simp only [hlay, false_and, iff_false, not_and, not_not]
      intro _
      unfold Style3Drawing.edgeCurve
      simp only [h₁, h₂, ↓reduceIte]
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      rw [mem_openSegment2D_iff] at hp₁ hp₂
      rcases hp₁ with ⟨t₁, ht₁0, ht₁1, _, hy₁⟩
      rcases hp₂ with ⟨t₂, ht₂0, ht₂1, _, hy₂⟩
      have s₁ := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₁
      have s₂ := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₂
      have hy1_lt : D.yLayer (L.edgeMaxLayer e₁) < D.yLayer (L.edgeMinLayer e₁) :=
        D.yLayer_strictAnti (by change (L.edgeMinLayer e₁).val < (L.edgeMaxLayer e₁).val; omega)
      have hy2_lt : D.yLayer (L.edgeMaxLayer e₂) < D.yLayer (L.edgeMinLayer e₂) :=
        D.yLayer_strictAnti (by change (L.edgeMinLayer e₂).val < (L.edgeMaxLayer e₂).val; omega)
      rcases lt_or_gt_of_ne hlay with hlt | hgt
      · have hle : L.edgeMaxLayer e₁ ≤ L.edgeMinLayer e₂ := by
          change (L.edgeMaxLayer e₁).val ≤ (L.edgeMinLayer e₂).val
          have : (L.edgeMaxLayer e₁).val < (L.edgeMaxLayer e₂).val := hlt
          omega
        have := D.yLayer_strictAnti.antitone hle
        nlinarith
      · have hle : L.edgeMaxLayer e₂ ≤ L.edgeMinLayer e₁ := by
          change (L.edgeMaxLayer e₂).val ≤ (L.edgeMinLayer e₁).val
          have : (L.edgeMaxLayer e₂).val < (L.edgeMaxLayer e₁).val := hgt
          omega
        have := D.yLayer_strictAnti.antitone hle
        nlinarith

/-- Style 3 crossing counts depend only on the induced per-layer ordering `π` (and `D.edgeSide`),
confirming the reduction from continuous `x`-coordinates to layer permutations (`main.tex:609`). -/
theorem Style3Drawing.crossings_eq_comb {L : Layering G} (D : Style3Drawing G L) :
    D.crossings = layeredCombCrossings G L
      (fun v ↦ (linearLayoutOfLayerOrdering L
        (inducedLayerOrdering L D.xCoord D.xCoord_injOn_layer) v).val)
      D.edgeSide := by
  classical
  rw [D.crossings_eq_comb_xCoord, layeredCombCrossings_eq_unorderedPairCount,
    layeredCombCrossings_eq_unorderedPairCount]
  set π := inducedLayerOrdering L D.xCoord D.xCoord_injOn_layer
  set σ := linearLayoutOfLayerOrdering L π
  have hsame_lt : ∀ u v : V, L.layer u = L.layer v →
      ((σ u).val < (σ v).val ↔ D.xCoord u < D.xCoord v) := by
    intro u v huv
    have h1 := linearLayoutOfLayerOrdering_lt_iff_same_layer L π huv
    have hcast := layerOrdering_apply_val_eq π huv
    have h2 := inducedLayerOrdering_lt_iff L D.xCoord D.xCoord_injOn_layer
      (L.layer v) ⟨u, huv⟩ ⟨v, rfl⟩
    change (σ u < σ v) ↔ D.xCoord u < D.xCoord v
    rw [h1, hcast]
    exact h2
  have hchord : ∀ {e₁ e₂ : G.edgeSet}, L.edgeIsIntralayer e₁ → L.edgeIsIntralayer e₂ →
      L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ →
      (IsChordCrossing D.xCoord e₁.1 e₂.1 ↔ IsChordCrossing (fun v ↦ (σ v).val) e₁.1 e₂.1) := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h₁ h₂ hlay
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hs₁ : L.layer u₁ = L.layer v₁ := (L.edgeIsIntralayer_mk he₁).mp h₁
        have hs₂ : L.layer u₂ = L.layer v₂ := (L.edgeIsIntralayer_mk he₂).mp h₂
        have hl12 : L.layer u₁ = L.layer u₂ := by
          simp only [Layering.edgeMaxLayer_mk, hs₁, hs₂, max_self] at hlay
          exact hs₁.trans (hlay.trans hs₂.symm)
        have hlt_all : ∀ a b : V, L.layer a = L.layer u₁ → L.layer b = L.layer u₁ →
            (D.xCoord a < D.xCoord b ↔ (σ a).val < (σ b).val) :=
          fun a b ha hb ↦ (hsame_lt a b (ha.trans hb.symm)).symm
        have hle_all : ∀ a b : V, L.layer a = L.layer u₁ → L.layer b = L.layer u₁ →
            (D.xCoord a ≤ D.xCoord b ↔ (σ a).val ≤ (σ b).val) := by
          intro a b ha hb
          rw [← not_lt, ← not_lt, hlt_all b a hb ha]
        simp only [isChordCrossing_iff, chordLo_mk, chordHi_mk]
        rcases le_total (D.xCoord u₁) (D.xCoord v₁) with h1' | h1' <;>
          rcases le_total (D.xCoord u₂) (D.xCoord v₂) with h2' | h2'
        · have h1s := (hle_all u₁ v₁ rfl hs₁.symm).mp h1'
          have h2s := (hle_all u₂ v₂ hl12.symm (hs₂.symm.trans hl12.symm)).mp h2'
          simp only [min_eq_left h1', max_eq_right h1', min_eq_left h2', max_eq_right h2',
            min_eq_left h1s, max_eq_right h1s, min_eq_left h2s, max_eq_right h2s]
          rw [hlt_all u₁ u₂ rfl hl12.symm, hlt_all u₂ v₁ hl12.symm hs₁.symm,
            hlt_all v₁ v₂ hs₁.symm (hs₂.symm.trans hl12.symm),
            hlt_all u₂ u₁ hl12.symm rfl, hlt_all u₁ v₂ rfl (hs₂.symm.trans hl12.symm),
            hlt_all v₂ v₁ (hs₂.symm.trans hl12.symm) hs₁.symm]
        · have h1s := (hle_all u₁ v₁ rfl hs₁.symm).mp h1'
          have h2s := (hle_all v₂ u₂ (hs₂.symm.trans hl12.symm) hl12.symm).mp h2'
          simp only [min_eq_left h1', max_eq_right h1', min_eq_right h2', max_eq_left h2',
            min_eq_left h1s, max_eq_right h1s, min_eq_right h2s, max_eq_left h2s]
          rw [hlt_all u₁ v₂ rfl (hs₂.symm.trans hl12.symm),
            hlt_all v₂ v₁ (hs₂.symm.trans hl12.symm) hs₁.symm,
            hlt_all v₁ u₂ hs₁.symm hl12.symm,
            hlt_all v₂ u₁ (hs₂.symm.trans hl12.symm) rfl, hlt_all u₁ u₂ rfl hl12.symm,
            hlt_all u₂ v₁ hl12.symm hs₁.symm]
        · have h1s := (hle_all v₁ u₁ hs₁.symm rfl).mp h1'
          have h2s := (hle_all u₂ v₂ hl12.symm (hs₂.symm.trans hl12.symm)).mp h2'
          simp only [min_eq_right h1', max_eq_left h1', min_eq_left h2', max_eq_right h2',
            min_eq_right h1s, max_eq_left h1s, min_eq_left h2s, max_eq_right h2s]
          rw [hlt_all v₁ u₂ hs₁.symm hl12.symm, hlt_all u₂ u₁ hl12.symm rfl,
            hlt_all u₁ v₂ rfl (hs₂.symm.trans hl12.symm),
            hlt_all u₂ v₁ hl12.symm hs₁.symm, hlt_all v₁ v₂ hs₁.symm (hs₂.symm.trans hl12.symm),
            hlt_all v₂ u₁ (hs₂.symm.trans hl12.symm) rfl]
        · have h1s := (hle_all v₁ u₁ hs₁.symm rfl).mp h1'
          have h2s := (hle_all v₂ u₂ (hs₂.symm.trans hl12.symm) hl12.symm).mp h2'
          simp only [min_eq_right h1', max_eq_left h1', min_eq_right h2', max_eq_left h2',
            min_eq_right h1s, max_eq_left h1s, min_eq_right h2s, max_eq_left h2s]
          rw [hlt_all v₁ v₂ hs₁.symm (hs₂.symm.trans hl12.symm),
            hlt_all v₂ u₁ (hs₂.symm.trans hl12.symm) rfl, hlt_all u₁ u₂ rfl hl12.symm,
            hlt_all v₂ v₁ (hs₂.symm.trans hl12.symm) hs₁.symm,
            hlt_all v₁ u₂ hs₁.symm hl12.symm, hlt_all u₂ u₁ hl12.symm rfl]
  have hmixed : ∀ {e₁ e₂ : G.edgeSet}, L.edgeIsIntralayer e₁ → ¬ L.edgeIsIntralayer e₂ →
      (((L.edgeMaxLayer e₁ = L.edgeMinLayer e₂ ∧ D.edgeSide e₁ = .below ∧
          chordLo D.xCoord e₁.1 < L.edgeTopVal D.xCoord e₂ ∧
          L.edgeTopVal D.xCoord e₂ < chordHi D.xCoord e₁.1) ∨
        (L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ ∧ D.edgeSide e₁ = .above ∧
          chordLo D.xCoord e₁.1 < L.edgeBotVal D.xCoord e₂ ∧
          L.edgeBotVal D.xCoord e₂ < chordHi D.xCoord e₁.1)) ↔
       ((L.edgeMaxLayer e₁ = L.edgeMinLayer e₂ ∧ D.edgeSide e₁ = .below ∧
          chordLo (fun v ↦ (σ v).val) e₁.1 < L.edgeTopVal (fun v ↦ (σ v).val) e₂ ∧
          L.edgeTopVal (fun v ↦ (σ v).val) e₂ < chordHi (fun v ↦ (σ v).val) e₁.1) ∨
        (L.edgeMaxLayer e₁ = L.edgeMaxLayer e₂ ∧ D.edgeSide e₁ = .above ∧
          chordLo (fun v ↦ (σ v).val) e₁.1 < L.edgeBotVal (fun v ↦ (σ v).val) e₂ ∧
          L.edgeBotVal (fun v ↦ (σ v).val) e₂ < chordHi (fun v ↦ (σ v).val) e₁.1))) := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h₁ h₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hs₁ : L.layer u₁ = L.layer v₁ := (L.edgeIsIntralayer_mk he₁).mp h₁
        have hne₂ : L.layer u₂ ≠ L.layer v₂ := (L.edgeIsIntralayer_mk he₂).not.mp h₂
        have h_in_int : ∀ (w : V), L.layer w = L.layer u₁ →
            (chordLo D.xCoord s(u₁, v₁) < D.xCoord w ∧ D.xCoord w < chordHi D.xCoord s(u₁, v₁) ↔
             chordLo (fun v ↦ (σ v).val) s(u₁, v₁) < (σ w).val ∧
               (σ w).val < chordHi (fun v ↦ (σ v).val) s(u₁, v₁)) := by
          intro w hw
          simp only [chordLo_mk, chordHi_mk, min_lt_iff, lt_max_iff]
          rw [hsame_lt u₁ w hw.symm, hsame_lt v₁ w (hs₁.symm.trans hw.symm),
            hsame_lt w u₁ hw, hsame_lt w v₁ (hw.trans hs₁)]
        apply or_congr
        · apply and_congr_right; intro hlay
          apply and_congr_right; intro _
          simp only [Layering.edgeMinLayer_mk, Layering.edgeMaxLayer_mk, Layering.edgeTopVal_mk,
            hs₁, max_self] at hlay ⊢
          rcases lt_or_gt_of_ne hne₂ with h2' | h2'
          · simp only [h2', ↓reduceIte, min_eq_left h2'.le] at hlay ⊢
            exact h_in_int u₂ (hs₁.trans hlay).symm
          · simp only [lt_asymm h2', h2', ↓reduceIte, min_eq_right h2'.le] at hlay ⊢
            exact h_in_int v₂ (hs₁.trans hlay).symm
        · apply and_congr_right; intro hlay
          apply and_congr_right; intro _
          simp only [Layering.edgeMaxLayer_mk, Layering.edgeBotVal_mk, hs₁, max_self] at hlay ⊢
          rcases lt_or_gt_of_ne hne₂ with h2' | h2'
          · simp only [h2', ↓reduceIte, max_eq_right h2'.le] at hlay ⊢
            exact h_in_int v₂ (hs₁.trans hlay).symm
          · simp only [lt_asymm h2', h2', ↓reduceIte, max_eq_left h2'.le] at hlay ⊢
            exact h_in_int u₂ (hs₁.trans hlay).symm
  refine unorderedPairCount_congr _ _ (fun e₁ e₂ ↦ ?_)
  rw [layeredCombCrosses_iff, layeredCombCrosses_iff]
  by_cases h₁ : L.edgeIsIntralayer e₁ <;> by_cases h₂ : L.edgeIsIntralayer e₂
  · simp only [h₁, h₂, ↓reduceIte]
    apply and_congr_right; intro hlay
    apply and_congr_right; intro _
    exact hchord h₁ h₂ hlay
  · simp only [h₁, h₂, ↓reduceIte]
    exact hmixed h₁ h₂
  · simp only [h₁, h₂, ↓reduceIte]
    exact hmixed h₂ h₁
  · simp only [h₁, h₂, ↓reduceIte]
    apply and_congr_right; intro hlay
    have hmin_eq : L.edgeMinLayer e₁ = L.edgeMinLayer e₂ := by
      have s₁ := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₁
      have s₂ := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₂
      rw [hlay] at s₁; apply Fin.ext; omega
    rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hne1 : L.layer u₁ ≠ L.layer v₁ := (L.edgeIsIntralayer_mk he₁).not.mp h₁
        have hne2 : L.layer u₂ ≠ L.layer v₂ := (L.edgeIsIntralayer_mk he₂).not.mp h₂
        simp only [Layering.edgeMaxLayer_mk, Layering.edgeMinLayer_mk, Layering.edgeTopVal_mk,
          Layering.edgeBotVal_mk] at hlay hmin_eq ⊢
        rcases lt_or_gt_of_ne hne1 with h1' | h1' <;>
          rcases lt_or_gt_of_ne hne2 with h2' | h2'
        · simp only [h1', h2', ↓reduceIte, min_eq_left h1'.le, min_eq_left h2'.le,
            max_eq_right h1'.le, max_eq_right h2'.le] at hlay hmin_eq ⊢
          rw [hsame_lt u₁ u₂ hmin_eq, hsame_lt v₂ v₁ hlay.symm,
            hsame_lt u₂ u₁ hmin_eq.symm, hsame_lt v₁ v₂ hlay]
        · simp only [h1', lt_asymm h2', h2', ↓reduceIte, min_eq_left h1'.le, min_eq_right h2'.le,
            max_eq_right h1'.le, max_eq_left h2'.le] at hlay hmin_eq ⊢
          rw [hsame_lt u₁ v₂ hmin_eq, hsame_lt u₂ v₁ hlay.symm,
            hsame_lt v₂ u₁ hmin_eq.symm, hsame_lt v₁ u₂ hlay]
        · simp only [lt_asymm h1', h1', h2', ↓reduceIte, min_eq_right h1'.le, min_eq_left h2'.le,
            max_eq_left h1'.le, max_eq_right h2'.le] at hlay hmin_eq ⊢
          rw [hsame_lt v₁ u₂ hmin_eq, hsame_lt v₂ u₁ hlay.symm,
            hsame_lt u₂ v₁ hmin_eq.symm, hsame_lt u₁ v₂ hlay]
        · simp only [lt_asymm h1', h1', lt_asymm h2', h2', ↓reduceIte, min_eq_right h1'.le,
            min_eq_right h2'.le, max_eq_left h1'.le, max_eq_left h2'.le] at hlay hmin_eq ⊢
          rw [hsame_lt v₁ v₂ hmin_eq, hsame_lt u₂ u₁ hlay.symm,
            hsame_lt v₂ v₁ hmin_eq.symm, hsame_lt u₁ u₂ hlay]

/-- Exact geometric-to-combinatorial crossing equivalence for Style 1 (from Lemmas 3, 4, and 5). -/
theorem Style1Drawing.crossings_eq_comb {L : Layering G} (D : Style1Drawing G L) :
    D.crossings = layeredCombCrossings G L
      (fun v ↦ (linearLayoutOfLayerOrdering L
        (inducedLayerOrdering L D.xCoord D.xCoord_injOn_layer) v).val)
      (fun _ ↦ .above) :=
  D.toStyle3.crossings_eq_comb

/-- Construct a concrete Style 3 geometric drawing from any per-layer ordering `π` and side
assignment `edgeSide`, with integer `x`-coordinates and layer spacing `|V| + 1`. -/
noncomputable def mkStyle3Drawing {L : Layering G} (π : LayerOrdering L)
    (edgeSide : G.edgeSet → ArcSide) : Style3Drawing G L where
  xCoord v := ((linearLayoutOfLayerOrdering L π v).val : ℝ)
  xCoord_injOn_layer u v _ heq :=
    (linearLayoutOfLayerOrdering L π).injective (Fin.ext (Nat.cast_injective heq))
  yLayer i := -((i.val : ℝ) * ((Fintype.card V : ℝ) + 1))
  yLayer_strictAnti i j hij := by
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
    nlinarith
  constraint2_angle i hi u v _ _ := by
    have hu : (linearLayoutOfLayerOrdering L π u).val < Fintype.card V :=
      (linearLayoutOfLayerOrdering L π u).isLt
    have hv : (linearLayoutOfLayerOrdering L π v).val < Fintype.card V :=
      (linearLayoutOfLayerOrdering L π v).isLt
    have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hgap : -(((i.val - 1 : ℕ) : ℝ) * ((Fintype.card V : ℝ) + 1)) -
        -((i.val : ℝ) * ((Fintype.card V : ℝ) + 1)) = (Fintype.card V : ℝ) + 1 := by
      rw [hcast]; ring
    dsimp only
    rw [hgap, abs_le]
    have hu' : ((linearLayoutOfLayerOrdering L π u).val : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_lt.mpr hu
    have hv' : ((linearLayoutOfLayerOrdering L π v).val : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_lt.mpr hv
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (linearLayoutOfLayerOrdering L π u).val,
      Nat.cast_nonneg (α := ℝ) (linearLayoutOfLayerOrdering L π v).val]
  constraint3_clearance i hi a₁ b₁ a₂ b₂ _ _ _ _ := by
    have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hgap : -(((i.val - 1 : ℕ) : ℝ) * ((Fintype.card V : ℝ) + 1)) -
        -((i.val : ℝ) * ((Fintype.card V : ℝ) + 1)) = (Fintype.card V : ℝ) + 1 := by
      rw [hcast]; ring
    dsimp only
    rw [hgap]
    have hbound : ∀ x y : V, |((linearLayoutOfLayerOrdering L π x).val : ℝ) -
        ((linearLayoutOfLayerOrdering L π y).val : ℝ)| ≤ (Fintype.card V : ℝ) := by
      intro x y
      rw [abs_le]
      have hx : ((linearLayoutOfLayerOrdering L π x).val : ℝ) < Fintype.card V :=
        Nat.cast_lt.mpr (linearLayoutOfLayerOrdering L π x).isLt
      have hy : ((linearLayoutOfLayerOrdering L π y).val : ℝ) < Fintype.card V :=
        Nat.cast_lt.mpr (linearLayoutOfLayerOrdering L π y).isLt
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (linearLayoutOfLayerOrdering L π x).val,
        Nat.cast_nonneg (α := ℝ) (linearLayoutOfLayerOrdering L π y).val]
    have hmax : max |((linearLayoutOfLayerOrdering L π b₁).val : ℝ) -
        ((linearLayoutOfLayerOrdering L π a₁).val : ℝ)|
        |((linearLayoutOfLayerOrdering L π b₂).val : ℝ) -
        ((linearLayoutOfLayerOrdering L π a₂).val : ℝ)| ≤ (Fintype.card V : ℝ) :=
      max_le (hbound b₁ a₁) (hbound b₂ a₂)
    have hsqrt2 : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hcard_nn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    nlinarith
  edgeSide := edgeSide

theorem mkStyle3Drawing_crossings {L : Layering G} (π : LayerOrdering L)
    (edgeSide : G.edgeSet → ArcSide) :
    (mkStyle3Drawing π edgeSide).crossings =
      layeredCombCrossings G L (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) edgeSide := by
  rw [(mkStyle3Drawing π edgeSide).crossings_eq_comb]
  have heq : linearLayoutOfLayerOrdering L
      (inducedLayerOrdering L (mkStyle3Drawing π edgeSide).xCoord
        (mkStyle3Drawing π edgeSide).xCoord_injOn_layer) =
      linearLayoutOfLayerOrdering L π :=
    linearLayoutOfLayerOrdering_induced_eq L (linearLayoutOfLayerOrdering L π)
      (isLayerRespecting_linearLayoutOfLayerOrdering L π)
  rw [heq]
  rfl

/-- Construct a concrete Style 1 geometric drawing from any per-layer ordering `π`. -/
noncomputable def mkStyle1Drawing {L : Layering G} (π : LayerOrdering L) : Style1Drawing G L where
  xCoord := (mkStyle3Drawing π (fun _ ↦ .above)).xCoord
  xCoord_injOn_layer := (mkStyle3Drawing π (fun _ ↦ .above)).xCoord_injOn_layer
  yLayer := (mkStyle3Drawing π (fun _ ↦ .above)).yLayer
  yLayer_strictAnti := (mkStyle3Drawing π (fun _ ↦ .above)).yLayer_strictAnti
  constraint2_angle := (mkStyle3Drawing π (fun _ ↦ .above)).constraint2_angle
  constraint3_clearance := (mkStyle3Drawing π (fun _ ↦ .above)).constraint3_clearance

theorem mkStyle1Drawing_crossings {L : Layering G} (π : LayerOrdering L) :
    (mkStyle1Drawing π).crossings =
      layeredCombCrossings G L (fun v ↦ (linearLayoutOfLayerOrdering L π v).val)
        (fun _ ↦ .above) :=
  mkStyle3Drawing_crossings π (fun _ ↦ .above)

end LayeredDrawingCrossings

end Papers.arxiv_2607_06968
