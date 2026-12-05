module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.ExteriorCompletion
import Mathlib.Tactic.FinCases

/-!
# Theorem 2: The Felsner–Gärtner–Tschirschnitz Bijection

This module formalizes **Theorem 2** from
Section 2.2 (lines 184–195) of Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on
Grids* (`arXiv:2604.04097v1`):

* `felsnerGaertnerTschirschnitzSigmaEquiv`: explicit bijection between block-colored pseudoline
  arrangements modulo monochromatic triangle flips (`Quotient (monochromaticFlipSetoid r b)`) and
  the sigma type of canonical admissible $(b, r)$-grid orientations (`CanonicalAdmissibleGrid`)
  paired with linear extensions (`Equiv.IsLinearExtension`) of `BluePoset` and `RedPoset`.
* `canonicalAdmissibleGridEquivQuotient`: bijection between admissible $(b, r)$-grid orientations
  modulo color-preserving row/column relabeling (`Quotient (colorRelabelSetoid r b hr hb)`) and
  `CanonicalAdmissibleGrid r b hr hb`.
* `felsnerGaertnerTschirschnitzEquiv` and `validPlaGridEquivSigma`: labeled-grid equivalence via
  `ValidPlaGrid` and its explicit fiber factorization into `CanonicalAdmissibleGrid` plus pairs of
  linear extensions.

## Source correspondence

* Section 2.2, lines 184–195:
  `stdPlaSubgrid`, `monochromaticFlipSetoid`, `ValidPlaGrid`, `AdmissiblePlaGrid`,
  `colorRelabelSetoid`, `CanonicalAdmissibleGrid`, `canonicalAdmissibleGridEquivQuotient`,
  `validPlaGridEquivSigma`, `felsnerGaertnerTschirschnitzEquiv`,
  `felsnerGaertnerTschirschnitzSigmaEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-- File-local decidability instance for `AdjInDim`. -/
local instance instDecidableAdjInDimPseudolineBijection {r : ℕ} (i : Fin r) (u v : Fin r → ℕ) :
    Decidable (AdjInDim i u v) :=
  inferInstanceAs (Decidable (u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j))
/-- File-local decidability instance for `GridAdj`. -/
local instance instDecidableGridAdjPseudolineBijection {r : ℕ} (u v : Fin r → ℕ) :
    Decidable (GridAdj u v) := inferInstanceAs (Decidable (∃ i : Fin r, AdjInDim i u v))

/-- Standard $(b, r)$-grid `blueBlock r b × redBlock r` for $r, b \ge 1$. -/
def stdPlaSubgrid (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) : Subgrid 2 :=
  (plaBlockPartition r b hr hb).toSubgrid.swap
@[simp] theorem stdPlaSubgrid_blocks_zero (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    (stdPlaSubgrid r b hr hb).blocks 0 = blueBlock r b := rfl
@[simp] theorem stdPlaSubgrid_blocks_one (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    (stdPlaSubgrid r b hr hb).blocks 1 = redBlock r := rfl
theorem card_stdPlaSubgrid_zero (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    #((stdPlaSubgrid r b hr hb).blocks 0) = b := card_blueBlock r b
theorem card_stdPlaSubgrid_one (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    #((stdPlaSubgrid r b hr hb).blocks 1) = r := card_redBlock r
/-- Setoid of block-colored pseudoline arrangements modulo monochromatic triangle flips. -/
def monochromaticFlipSetoid (r b : ℕ) : Setoid (BlockColoredArrangement r b) where
  r A₁ A₂ := MonochromaticFlipEquiv A₁.toBlockSignotope A₂.toBlockSignotope
  iseqv := ⟨fun _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩,
    fun ⟨hP, hchi⟩ ↦ ⟨hP.symm, fun T hT ↦ (hchi T (hP ▸ hT)).symm⟩,
    fun ⟨hP₁, hchi₁⟩ ⟨hP₂, hchi₂⟩ ↦ ⟨hP₁.trans hP₂, fun T hT ↦
      (hchi₁ T hT).trans (hchi₂ T (hP₁ ▸ hT))⟩⟩
/-- An admissible $(b, r)$-grid orientation on `stdPlaSubgrid r b` whose row/column labels
`blueRowOf` and `redColOf` realize linear extensions of `bluePrec` and `redPrec` (Theorem 2,
lines 184–195). -/
structure ValidPlaGrid (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) where
  /-- Underlying 2D grid orientation normalized outside `stdPlaSubgrid r b`. -/
  O : GridOrientation 2
  hAdm : IsAdmissibleUSO O (stdPlaSubgrid r b hr hb)
  hLinB : IsLinearExtensionOf (bluePrec O (stdPlaSubgrid r b hr hb))
    (fun i : Fin b ↦ blueRowOf O (stdPlaSubgrid r b hr hb) i.1)
  hLinR : IsLinearExtensionOf (redPrec O (stdPlaSubgrid r b hr hb))
    (fun j : Fin r ↦ redColOf O (stdPlaSubgrid r b hr hb) j.1)
  hExt : ∀ u v, ¬(u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts) →
    (O.arc u v ↔ ∃ k : Fin 2, AdjInDim k u v ∧ u k < v k)
/-- Restrict a `GridOrientation 2` to `stdPlaSubgrid r b`, normalizing edges outside the subgrid. -/
def restrictToStdPla (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) (O : GridOrientation 2) :
    GridOrientation 2 where
  arc u v := if u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts then
    O.arc u v else ∃ k : Fin 2, AdjInDim k u v ∧ u k < v k
  arc_gridAdj h := by split_ifs at h with hm; exacts [O.arc_gridAdj h, ⟨h.choose, h.choose_spec.1⟩]
  arc_asymm {u v} huv hvu := by
    by_cases hm : u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts
    · simp only [hm] at huv; simp only [hm.symm] at hvu; exact O.arc_asymm huv hvu
    · have hm' : ¬(v ∈ (stdPlaSubgrid r b hr hb).verts ∧ u ∈ (stdPlaSubgrid r b hr hb).verts) :=
        fun h ↦ hm h.symm
      simp only [hm, ↓reduceIte] at huv; simp only [hm', ↓reduceIte] at hvu
      rcases huv with ⟨k, hk, hlt⟩; rcases hvu with ⟨j, hj, hgt⟩
      have := hk.eq_of_adjInDim hj.symm; subst this; exact lt_asymm hlt hgt
  arc_total {u v} hadj := by
    by_cases hm : u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_left_iff.mpr fun h ↦ absurd hm.symm h]
      exact O.arc_total hadj
    · have hm' : ¬(v ∈ (stdPlaSubgrid r b hr hb).verts ∧ u ∈ (stdPlaSubgrid r b hr hb).verts) :=
        fun h ↦ hm h.symm
      simp only [hm, ↓reduceIte]; simp only [hm', ↓reduceIte]; rcases hadj with ⟨k, hk⟩
      rcases lt_or_gt_of_ne hk.1 with hlt | hgt
      exacts [Or.inl ⟨k, hk, hlt⟩, Or.inr ⟨k, hk.symm, hgt⟩]
lemma restrictToStdPla_arc_iff {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b} (O : GridOrientation 2)
    {u v : Fin 2 → ℕ} (hu : u ∈ (stdPlaSubgrid r b hr hb).verts)
    (hv : v ∈ (stdPlaSubgrid r b hr hb).verts) :
    (restrictToStdPla r b hr hb O).arc u v ↔ O.arc u v := by
  change (if _ then _ else _) ↔ _; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu, hv⟩ h]
lemma restrictToStdPla_arc_ext_iff {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b} (O : GridOrientation 2)
    {u v : Fin 2 → ℕ}
    (h : ¬(u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts)) :
    (restrictToStdPla r b hr hb O).arc u v ↔ ∃ k : Fin 2, AdjInDim k u v ∧ u k < v k := by
  change (if _ then _ else _) ↔ _; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
private lemma set3_rev {a b c : ℕ} : ({a, b, c} : Finset ℕ) = {c, b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto
private lemma pla_blue_crossing_lt (B : BlockSignotope 2) {i₁ i₂ y : ℕ}
    (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < #(B.plaSubgrid.blocks 0)) (hy : y < #(B.plaSubgrid.blocks 1))
    (hlt : blueCurve B.plaInducedOrientation B.plaSubgrid i₂ y <
      blueCurve B.plaInducedOrientation B.plaSubgrid i₁ y)
    (hrow_lt : blueRowOf B.plaInducedOrientation B.plaSubgrid i₂ <
      blueRowOf B.plaInducedOrientation B.plaSubgrid i₁) : False := by
  have hUSO := B.isUSO_plaInducedOrientation; have hi₁ := hi₁₂.trans hi₂; have hne := ne_of_lt hi₁₂
  set q₁ := blueRowOf B.plaInducedOrientation B.plaSubgrid i₁
  set q₂ := blueRowOf B.plaInducedOrientation B.plaSubgrid i₂
  have hq₁ := hUSO.blueRowOf_mem hi₁; have hq₂ := hUSO.blueRowOf_mem hi₂
  have hq_ne := ne_of_gt hrow_lt
  rcases (hUSO.existsUnique_rf_blueRowOf_zero hi₁).2 with ⟨p₀, ⟨hp₀, hrf₀⟩, _⟩
  rcases blueCurve_eq_rf_zero hUSO hi₁ hy with ⟨p₁, ⟨hp₁, hy₁, _, _⟩, _⟩
  have harc₁ := (hUSO.blueCurve_lt_iff_arc_left hi₁ hi₂ hne hp₁).mp (hy₁.symm ▸ hlt)
  have harc₀ : B.plaInducedOrientation.arc ![q₂, p₀] ![q₁, p₀] := by
    have h0 : ¬blueCurve B.plaInducedOrientation B.plaSubgrid i₂ 0 <
        blueCurve B.plaInducedOrientation B.plaSubgrid i₁ 0 := by
      rw [hUSO.blueCurve_zero hi₁, hUSO.blueCurve_zero hi₂]; omega
    rw [← show rf B.plaInducedOrientation B.plaSubgrid ![q₁, p₀] 1 = 0 from congrFun hrf₀ 1,
      hUSO.blueCurve_lt_iff_arc_left hi₁ hi₂ hne hp₀] at h0
    exact (B.plaInducedOrientation.not_arc_iff_arc (adjInDim_zero_pair hq_ne p₀).gridAdj).mp h0
  have hp₀₁ : p₀ ≠ p₁ := fun e ↦ B.plaInducedOrientation.arc_asymm harc₁ (e ▸ harc₀)
  have hchi₁ : B.chi {p₁, q₂, q₁} = true := (plaArc_zero_iff_chi B hrow_lt).mp harc₁
  have hchi₀ : B.chi {p₀, q₂, q₁} = false := Bool.eq_false_iff.mpr fun ht ↦
    B.plaInducedOrientation.arc_asymm harc₀ ((plaArc_zero_iff_chi B hrow_lt).mpr ht)
  have hrow0 : B.plaInducedOrientation.arc ![q₁, p₁] ![q₁, p₀] :=
    (hUSO.arc_iff_rf_lt (mem_verts_pair hq₁ hp₁) (mem_verts_pair hq₁ hp₀)
      (adjInDim_one_pair q₁ hp₀₁.symm)).mpr <| by
      rw [hy₁, show rf B.plaInducedOrientation B.plaSubgrid ![q₁, p₀] 1 = 0 from congrFun hrf₀ 1]
      by_contra h0; rw [show y = 0 by omega, hUSO.blueCurve_zero hi₁, hUSO.blueCurve_zero hi₂]
        at hlt; omega
  have hrow2 := arc_row_of_arc_col_opp hUSO hq₁ hq₂ hp₁ hp₀ hp₀₁.symm harc₁ harc₀ hrow0
  have hchi_r {q : ℕ} (h : B.plaInducedOrientation.arc ![q, p₁] ![q, p₀]) :
      B.chi {q, p₀, p₁} = decide (p₀ < p₁) := by
    rcases lt_or_gt_of_ne hp₀₁ with hltp | hgtp
    · rw [decide_eq_true hltp, set3_rot]; exact (plaArc_one_iff_chi B hltp).mp h
    · rw [decide_eq_false (not_lt_of_gt hgtp), Bool.eq_false_iff]; intro ht
      exact B.plaInducedOrientation.arc_asymm h
        ((plaArc_one_iff_chi B hgtp).mpr (set3_rev (a := p₁) (b := p₀) (c := q) ▸ ht))
  have hne_chi : B.chi {q₂, q₁, p₀} ≠ B.chi {q₂, q₁, p₁} := by
    rw [← set3_rot (a := q₂), ← set3_rot (a := q₂), hchi₀, hchi₁]; decide
  have hcp := chi_pair_of_col_row B (i₀ := 1) (i₁ := 0) hq₂ hq₁ hp₀ hp₁ hq_ne.symm hp₀₁
    (hchi_r hrow2) (hchi_r hrow0) hne_chi
  simp only [show ¬((1 : Fin 2) < 0) by decide, ↓reduceIte] at hcp
  have hres := (hcp (by decide)).1; rw [← set3_rot (a := q₂), hchi₀] at hres
  exact Bool.false_ne_true hres
private lemma pla_red_crossing_lt (B : BlockSignotope 2) {j₁ j₂ x : ℕ}
    (hj₁₂ : j₁ < j₂) (hj₂ : j₂ < #(B.plaSubgrid.blocks 1)) (hx : x < #(B.plaSubgrid.blocks 0))
    (hlt : redCurve B.plaInducedOrientation B.plaSubgrid j₁ x <
      redCurve B.plaInducedOrientation B.plaSubgrid j₂ x)
    (hcol_lt : redColOf B.plaInducedOrientation B.plaSubgrid j₂ <
      redColOf B.plaInducedOrientation B.plaSubgrid j₁) : False := by
  have hS : B.plaSubgrid.swap = B.toSubgrid := by ext i z; fin_cases i <;> rfl
  have hO : B.plaInducedOrientation.swap = B.opposite.inducedOrientation := by
    ext u v; rw [GridOrientation.swap_arc, BlockSignotope.plaInducedOrientation_arc,
      swapVec_swapVec, swapVec_swapVec, BlockSignotope.opposite_inducedOrientation,
      GridOrientation.reverse_arc]
  have hUSO' : IsUSO B.opposite.inducedOrientation B.toSubgrid :=
    B.opposite.isUSO_inducedOrientation
  let k₁ := #(B.plaSubgrid.blocks 1) - 1 - j₁; let k₂ := #(B.plaSubgrid.blocks 1) - 1 - j₂
  have hk₂₁ : k₂ < k₁ := by omega
  have hk₁ : k₁ < #(B.toSubgrid.blocks 0) := by rw [← hS]; simp; omega
  have hk₂ := hk₂₁.trans hk₁
  have hx' : x < #(B.toSubgrid.blocks 1) := by rw [← hS]; simpa using hx
  have hlt' : blueCurve B.opposite.inducedOrientation B.toSubgrid k₁ x <
      blueCurve B.opposite.inducedOrientation B.toSubgrid k₂ x := by
    rw [← hS, ← hO, ← redCurve_eq_blueCurve_swap, ← redCurve_eq_blueCurve_swap]; exact hlt
  have hrow_lt : blueRowOf B.opposite.inducedOrientation B.toSubgrid k₂ <
      blueRowOf B.opposite.inducedOrientation B.toSubgrid k₁ := by
    rw [← hS, ← hO, ← redColOf_eq_blueRowOf_swap, ← redColOf_eq_blueRowOf_swap]; exact hcol_lt
  set p₂ := blueRowOf B.opposite.inducedOrientation B.toSubgrid k₂
  set p₁ := blueRowOf B.opposite.inducedOrientation B.toSubgrid k₁
  have hp₂ := hUSO'.blueRowOf_mem hk₂; have hp₁ := hUSO'.blueRowOf_mem hk₁
  have hp_ne : p₂ ≠ p₁ := ne_of_lt hrow_lt
  rcases (hUSO'.existsUnique_rf_blueRowOf_zero hk₂).2 with ⟨c₀, ⟨hc₀, hrf₀⟩, _⟩
  rcases blueCurve_eq_rf_zero hUSO' hk₂ hx' with ⟨c₁, ⟨hc₁, hx₁, _, _⟩, _⟩
  have hne := ne_of_lt hk₂₁
  have harc₁ := (hUSO'.blueCurve_lt_iff_arc_left hk₂ hk₁ hne hc₁).mp (hx₁.symm ▸ hlt')
  have harc₀ : B.opposite.inducedOrientation.arc ![p₁, c₀] ![p₂, c₀] := by
    have h0 : ¬blueCurve B.opposite.inducedOrientation B.toSubgrid k₁ 0 <
        blueCurve B.opposite.inducedOrientation B.toSubgrid k₂ 0 := by
      rw [hUSO'.blueCurve_zero hk₂, hUSO'.blueCurve_zero hk₁]; omega
    rw [← show rf B.opposite.inducedOrientation B.toSubgrid ![p₂, c₀] 1 = 0 from congrFun hrf₀ 1,
      hUSO'.blueCurve_lt_iff_arc_left hk₂ hk₁ hne hc₀] at h0
    exact (B.opposite.inducedOrientation.not_arc_iff_arc
      (adjInDim_zero_pair hp_ne c₀).gridAdj).mp h0
  have hc₀₁ : c₀ ≠ c₁ := fun e ↦ B.opposite.inducedOrientation.arc_asymm harc₁ (e ▸ harc₀)
  have hrow0 : B.opposite.inducedOrientation.arc ![p₂, c₁] ![p₂, c₀] :=
    (hUSO'.arc_iff_rf_lt (mem_verts_pair hp₂ hc₁) (mem_verts_pair hp₂ hc₀)
      (adjInDim_one_pair p₂ hc₀₁.symm)).mpr <| by
      rw [hx₁, show rf B.opposite.inducedOrientation B.toSubgrid ![p₂, c₀] 1 = 0 from
        congrFun hrf₀ 1]
      by_contra h0; rw [show x = 0 by omega, hUSO'.blueCurve_zero hk₂, hUSO'.blueCurve_zero hk₁]
        at hlt'; omega
  have hrow1 := arc_row_of_arc_col_opp hUSO' hp₂ hp₁ hc₁ hc₀ hc₀₁.symm harc₁ harc₀ hrow0
  have hrev {a b : Fin 2 → ℕ} (h : B.opposite.inducedOrientation.arc a b) :
      B.inducedOrientation.arc b a := by
    rwa [BlockSignotope.opposite_inducedOrientation, GridOrientation.reverse_arc] at h
  have hchi_r {p₂' p₁' c : ℕ} (hltp : p₂' < p₁')
      (ha : B.inducedOrientation.arc ![p₂', c] ![p₁', c]) :
      B.chi {p₂', p₁', c} = true := by
    have hset : insert (![p₁', c] 0) (vertexSet ![p₂', c]) = {p₂', p₁', c} := by
      rw [vertexSet_eq_pair_of_ne (by decide : (0 : Fin 2) ≠ 1) ![p₂', c]]; exact insert_comm _ _ _
    rwa [← hset, ← (adjInDim_zero_pair (ne_of_lt hltp) c).inducedOrientation_arc_iff_of_lt
      B.chi hltp, ← BlockSignotope.inducedOrientation_def]
  have hchi₀ : B.chi {p₂, p₁, c₀} = true := hchi_r hrow_lt (hrev harc₀)
  have hchi₁ : B.chi {p₂, p₁, c₁} = false := Bool.eq_false_iff.mpr fun ht ↦ by
    have hset : insert (![p₁, c₁] 0) (vertexSet ![p₂, c₁]) = {p₂, p₁, c₁} := by
      rw [vertexSet_eq_pair_of_ne (by decide : (0 : Fin 2) ≠ 1) ![p₂, c₁]]; exact insert_comm _ _ _
    have ha := ((adjInDim_zero_pair hp_ne c₁).inducedOrientation_arc_iff_of_lt B.chi hrow_lt).mpr
      (hset.symm ▸ ht)
    rw [← BlockSignotope.inducedOrientation_def] at ha
    exact B.inducedOrientation.arc_asymm (hrev harc₁) ha
  have hchi_c {p : ℕ} (hr : B.inducedOrientation.arc ![p, c₀] ![p, c₁]) :
      B.chi {p, c₀, c₁} = decide (c₀ < c₁) := by
    have hset {a b : ℕ} : insert (![p, b] 1) (vertexSet ![p, a]) = {p, a, b} := by
      rw [vertexSet_eq_pair_of_ne (by decide : (0 : Fin 2) ≠ 1) ![p, a]]; exact set3_rot
    rcases lt_or_gt_of_ne hc₀₁ with hltc | hgtc
    · rw [decide_eq_true hltc, ← hset, ← (adjInDim_one_pair p hc₀₁).inducedOrientation_arc_iff_of_lt
        B.chi hltc, ← BlockSignotope.inducedOrientation_def]; exact hr
    · rw [decide_eq_false (not_lt_of_gt hgtc), Bool.eq_false_iff]; intro ht
      have ht' : B.chi (insert (![p, c₀] 1) (vertexSet ![p, c₁])) = true := by
        rw [hset (a := c₁) (b := c₀), Finset.pair_comm c₁ c₀]; exact ht
      have ha :=
        ((adjInDim_one_pair p hc₀₁.symm).inducedOrientation_arc_iff_of_lt B.chi hgtc).mpr ht'
      rw [← BlockSignotope.inducedOrientation_def] at ha; exact B.inducedOrientation.arc_asymm hr ha
  have hne_chi : B.chi {p₂, p₁, c₀} ≠ B.chi {p₂, p₁, c₁} := by rw [hchi₀, hchi₁]; decide
  have hcp := chi_pair_of_col_row B (i₀ := 0) (i₁ := 1) hp₂ hp₁ hc₀ hc₁ hp_ne hc₀₁
    (hchi_c (hrev hrow0)) (hchi_c (hrev hrow1)) hne_chi
  simp only [show ((0 : Fin 2) < 1) by decide, ↓reduceIte] at hcp
  exact Bool.false_ne_true (hcp.1.symm.trans hchi₀)
theorem pla_blueRowOf_isLinExt {r b : ℕ} (A : BlockColoredArrangement r b) :
    IsLinearExtensionOf (bluePrec A.toBlockSignotope.plaInducedOrientation
      A.toBlockSignotope.plaSubgrid) (fun i : Fin b ↦
      blueRowOf A.toBlockSignotope.plaInducedOrientation A.toBlockSignotope.plaSubgrid i.1) := by
  have hUSO := A.toBlockSignotope.isUSO_plaInducedOrientation
  have hc0 : #(A.toBlockSignotope.plaSubgrid.blocks 0) = b := card_blueBlock r b
  refine ⟨fun i₁ i₂ hEq ↦ Fin.ext (hUSO.blueRowOf_inj (hc0.symm ▸ i₁.2) (hc0.symm ▸ i₂.2) hEq),
    fun i₁ i₂ ⟨hi₁₂, hi₂, y, hy, hlt⟩ ↦ by_contra fun hn ↦ ?_⟩
  have hne : blueRowOf _ _ i₁.1 ≠ blueRowOf _ _ i₂.1 :=
    fun e ↦ (ne_of_lt hi₁₂) (hUSO.blueRowOf_inj (hi₁₂.trans hi₂) hi₂ e)
  exact pla_blue_crossing_lt A.toBlockSignotope hi₁₂ hi₂ hy hlt
    (lt_of_le_of_ne (not_lt.mp hn) hne.symm)
theorem pla_redColOf_isLinExt {r b : ℕ} (A : BlockColoredArrangement r b) :
    IsLinearExtensionOf (redPrec A.toBlockSignotope.plaInducedOrientation
      A.toBlockSignotope.plaSubgrid) (fun j : Fin r ↦
      redColOf A.toBlockSignotope.plaInducedOrientation A.toBlockSignotope.plaSubgrid j.1) := by
  have hUSO := A.toBlockSignotope.isUSO_plaInducedOrientation
  have hc1 : #(A.toBlockSignotope.plaSubgrid.blocks 1) = r := card_redBlock r
  refine ⟨fun j₁ j₂ hEq ↦ Fin.ext (hUSO.redColOf_inj (hc1.symm ▸ j₁.2) (hc1.symm ▸ j₂.2) hEq),
    fun j₁ j₂ ⟨hj₁₂, hj₂, x, hx, hlt⟩ ↦ by_contra fun hn ↦ ?_⟩
  have hne : redColOf _ _ j₁.1 ≠ redColOf _ _ j₂.1 :=
    fun e ↦ (ne_of_lt hj₁₂) (hUSO.redColOf_inj (hj₁₂.trans hj₂) hj₂ e)
  exact pla_red_crossing_lt A.toBlockSignotope hj₁₂ hj₂ hx hlt
    (lt_of_le_of_ne (not_lt.mp hn) hne.symm)
lemma rf_eq_of_arc_iff {O₁ O₂ : GridOrientation 2} {S : Subgrid 2}
    (harc : ∀ u ∈ S.verts, ∀ v ∈ S.verts, O₁.arc u v ↔ O₂.arc u v) {v : Fin 2 → ℕ}
    (hv : v ∈ S.verts) : rf O₁ S v = rf O₂ S v := by
  classical
  ext k; change rfCoord O₁ S v k = rfCoord O₂ S v k; rw [rfCoord_def, rfCoord_def]
  congr 1; ext c; simp only [mem_filter]; refine and_congr_right fun hc ↦ harc v hv _ ?_
  exact Subgrid.mem_verts.mpr fun j ↦ by
    by_cases hjk : j = k; · subst hjk; simpa using hc
    · simpa [hjk] using Subgrid.mem_verts.mp hv j
lemma curve_congr_of_arc_iff {O₁ O₂ : GridOrientation 2} {S : Subgrid 2} (hUSO₂ : IsUSO O₂ S)
    (harc : ∀ u ∈ S.verts, ∀ v ∈ S.verts, O₁.arc u v ↔ O₂.arc u v) :
    (∀ i, blueRowOf O₁ S i = blueRowOf O₂ S i) ∧ (∀ j, redColOf O₁ S j = redColOf O₂ S j) ∧
    (∀ i < #(S.blocks 0), ∀ y, blueCurve O₁ S i y = blueCurve O₂ S i y) ∧
    (∀ j < #(S.blocks 1), ∀ x, redCurve O₁ S j x = redCurve O₂ S j x) := by
  classical
  have hbr (i : ℕ) : blueRowOf O₁ S i = blueRowOf O₂ S i := by
    change ({v ∈ S.verts | rf O₁ S v = ![i, 0]}.image (fun v ↦ v 0)).sum id =
      ({v ∈ S.verts | rf O₂ S v = ![i, 0]}.image (fun v ↦ v 0)).sum id
    congr 2; ext v; simp only [mem_filter]
    exact and_congr_right fun hv ↦ by rw [rf_eq_of_arc_iff harc hv]
  have hrc (j : ℕ) : redColOf O₁ S j = redColOf O₂ S j := by
    change ({v ∈ S.verts | rf O₁ S v = ![0, #(S.blocks 1) - 1 - j]}.image (fun v ↦ v 1)).sum id =
      ({v ∈ S.verts | rf O₂ S v = ![0, #(S.blocks 1) - 1 - j]}.image (fun v ↦ v 1)).sum id
    congr 2; ext v; simp only [mem_filter]
    exact and_congr_right fun hv ↦ by rw [rf_eq_of_arc_iff harc hv]
  refine ⟨hbr, hrc, fun i hi y ↦ ?_, fun j hj x ↦ ?_⟩
  · have hp := hUSO₂.blueRowOf_mem hi
    change ({c ∈ S.blocks 1 | rf O₁ S ![blueRowOf O₁ S i, c] 1 = y}.image (fun c ↦
      rf O₁ S ![blueRowOf O₁ S i, c] 0)).sum id = ({c ∈ S.blocks 1 |
        rf O₂ S ![blueRowOf O₂ S i, c] 1 = y}.image (fun c ↦
        rf O₂ S ![blueRowOf O₂ S i, c] 0)).sum id
    rw [hbr i]; congr 1; ext a; simp only [mem_image, mem_filter]
    exact exists_congr fun c ↦ by
      refine ⟨fun ⟨⟨hc, h1⟩, h0⟩ ↦ ?_, fun ⟨⟨hc, h1⟩, h0⟩ ↦ ?_⟩
      · have e := rf_eq_of_arc_iff harc (mem_verts_pair hp hc)
        exact ⟨⟨hc, e ▸ h1⟩, e ▸ h0⟩
      · have e := (rf_eq_of_arc_iff harc (mem_verts_pair hp hc)).symm
        exact ⟨⟨hc, e ▸ h1⟩, e ▸ h0⟩
  · have hq := hUSO₂.redColOf_mem hj
    change ({p ∈ S.blocks 0 | rf O₁ S ![p, redColOf O₁ S j] 0 = x}.image (fun p ↦
      rf O₁ S ![p, redColOf O₁ S j] 1)).sum id = ({p ∈ S.blocks 0 |
        rf O₂ S ![p, redColOf O₂ S j] 0 = x}.image (fun p ↦
        rf O₂ S ![p, redColOf O₂ S j] 1)).sum id
    rw [hrc j]; congr 1; ext a; simp only [mem_image, mem_filter]
    exact exists_congr fun p ↦ by
      refine ⟨fun ⟨⟨hp, h0⟩, h1⟩ ↦ ?_, fun ⟨⟨hp, h0⟩, h1⟩ ↦ ?_⟩
      · have e := rf_eq_of_arc_iff harc (mem_verts_pair hp hq)
        exact ⟨⟨hp, e ▸ h0⟩, e ▸ h1⟩
      · have e := (rf_eq_of_arc_iff harc (mem_verts_pair hp hq)).symm
        exact ⟨⟨hp, e ▸ h0⟩, e ▸ h1⟩
lemma blueLabelRow_self {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀) {r b : ℕ}
    (hr : #(S₀.blocks 1) = r) (hb : #(S₀.blocks 0) = b) (hB : S₀.blocks 0 = blueBlock r b)
    (hR : S₀.blocks 1 = redBlock r) :
    (∀ q ∈ blueBlock r b, blueLabelRow O S₀ (fun i : Fin b ↦ blueRowOf O S₀ i.1) q = q) ∧
    (∀ p ∈ redBlock r, redLabelCol O S₀ (fun j : Fin r ↦ redColOf O S₀ j.1) p = p) := by
  have hBijB : Set.BijOn (fun i : Fin b ↦ blueRowOf O S₀ i.1) Set.univ (blueBlock r b : Set ℕ) :=
    by subst hb; rw [← hB]; exact blueRowOf_bijOn hO
  have hBijR : Set.BijOn (fun j : Fin r ↦ redColOf O S₀ j.1) Set.univ (redBlock r : Set ℕ) := by
    subst hr; rw [← hR]; exact redColOf_bijOn hO
  refine ⟨fun q hq ↦ ?_, fun p hp ↦ ?_⟩
  · rcases exists_invLabel hBijB hq with ⟨i, hLi, hinv⟩
    rw [blueLabelRow_def, hinv]; exact hLi
  · rcases exists_invLabel hBijR hp with ⟨j, hLj, hinv⟩
    rw [redLabelCol_def, hinv]; exact hLj
theorem BlockColoredArrangement.toValidPlaGrid_hAdm {r b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (A : BlockColoredArrangement r b) :
    IsAdmissibleUSO (restrictToStdPla r b hr hb A.toBlockSignotope.plaInducedOrientation)
      (stdPlaSubgrid r b hr hb) :=
  (GridIso.mk (Equiv.refl _) (fun u v ↦ (restrictToStdPla_arc_iff _ u.2 v.2).symm)
    (fun _ _ _ _ ↦ Iff.rfl)).isAdmissibleUSO_iff.mp
    A.toBlockSignotope.isAdmissibleUSO_plaInducedOrientation
theorem BlockColoredArrangement.toValidPlaGrid_hLinB {r b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (A : BlockColoredArrangement r b) : IsLinearExtensionOf
      (bluePrec (restrictToStdPla r b hr hb A.toBlockSignotope.plaInducedOrientation)
        (stdPlaSubgrid r b hr hb))
      (fun i : Fin b ↦ blueRowOf (restrictToStdPla r b hr hb
        A.toBlockSignotope.plaInducedOrientation) (stdPlaSubgrid r b hr hb) i.1) := by
  have h := pla_blueRowOf_isLinExt A
  have hc := curve_congr_of_arc_iff (O₁ := restrictToStdPla r b hr hb
    A.toBlockSignotope.plaInducedOrientation) A.toBlockSignotope.isUSO_plaInducedOrientation
    (fun u hu v hv ↦ restrictToStdPla_arc_iff _ hu hv)
  rw [show A.toBlockSignotope.plaSubgrid = stdPlaSubgrid r b hr hb from rfl] at h hc
  refine ⟨fun i₁ i₂ e ↦ h.1 (by dsimp at e ⊢; rwa [← hc.1, ← hc.1]),
    fun i₁ i₂ ⟨h12, h2, y, hy, hlt⟩ ↦ ?_⟩
  dsimp; rw [hc.1, hc.1]; apply h.2 i₁ i₂
  rw [hc.2.2.1 i₂.1 h2, hc.2.2.1 i₁.1 (h12.trans h2)] at hlt; exact ⟨h12, h2, y, hy, hlt⟩
theorem BlockColoredArrangement.toValidPlaGrid_hLinR {r b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (A : BlockColoredArrangement r b) : IsLinearExtensionOf
      (redPrec (restrictToStdPla r b hr hb A.toBlockSignotope.plaInducedOrientation)
        (stdPlaSubgrid r b hr hb))
      (fun j : Fin r ↦ redColOf (restrictToStdPla r b hr hb
        A.toBlockSignotope.plaInducedOrientation) (stdPlaSubgrid r b hr hb) j.1) := by
  have h := pla_redColOf_isLinExt A
  have hc := curve_congr_of_arc_iff (O₁ := restrictToStdPla r b hr hb
    A.toBlockSignotope.plaInducedOrientation) A.toBlockSignotope.isUSO_plaInducedOrientation
    (fun u hu v hv ↦ restrictToStdPla_arc_iff _ hu hv)
  rw [show A.toBlockSignotope.plaSubgrid = stdPlaSubgrid r b hr hb from rfl] at h hc
  refine ⟨fun j₁ j₂ e ↦ h.1 (by dsimp at e ⊢; rwa [← hc.2.1, ← hc.2.1]),
    fun j₁ j₂ ⟨h12, h2, x, hx, hlt⟩ ↦ ?_⟩
  dsimp; rw [hc.2.1, hc.2.1]; apply h.2 j₁ j₂
  rw [hc.2.2.2 j₁.1 (h12.trans h2), hc.2.2.2 j₂.1 h2] at hlt; exact ⟨h12, h2, x, hx, hlt⟩
/-- Canonical `ValidPlaGrid` associated to a block-colored arrangement `A`. -/
def BlockColoredArrangement.toValidPlaGrid {r b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (A : BlockColoredArrangement r b) : ValidPlaGrid r b hr hb where
  O := restrictToStdPla r b hr hb A.toBlockSignotope.plaInducedOrientation
  hAdm := A.toValidPlaGrid_hAdm hr hb; hLinB := A.toValidPlaGrid_hLinB hr hb
  hLinR := A.toValidPlaGrid_hLinR hr hb; hExt _ _ h := restrictToStdPla_arc_ext_iff _ h
theorem stdPlaSubgrid_bijOn {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b} {O : GridOrientation 2}
    (hO : IsUSO O (stdPlaSubgrid r b hr hb)) :
    Set.BijOn (fun j : Fin r ↦ redColOf O (stdPlaSubgrid r b hr hb) j.1) Set.univ
        (redBlock r : Set ℕ) ∧
      Set.BijOn (fun i : Fin b ↦ blueRowOf O (stdPlaSubgrid r b hr hb) i.1) Set.univ
        (blueBlock r b : Set ℕ) := by
  have h1 := card_stdPlaSubgrid_one r b hr hb; have h0 := card_stdPlaSubgrid_zero r b hr hb
  refine ⟨⟨fun j _ ↦ hO.redColOf_mem (by omega),
    fun j₁ _ j₂ _ e ↦ Fin.ext (hO.redColOf_inj (by omega) (by omega) e), fun p hp ↦ ?_⟩,
    ⟨fun i _ ↦ hO.blueRowOf_mem (by omega),
    fun i₁ _ i₂ _ e ↦ Fin.ext (hO.blueRowOf_inj (by omega) (by omega) e), fun q hq ↦ ?_⟩⟩
  · rcases (redColOf_bijOn hO).2.2
        (show p ∈ ((stdPlaSubgrid r b hr hb).blocks 1 : Set ℕ) from hp) with ⟨j, _, hj⟩
    exact ⟨⟨j.1, by have := j.2; omega⟩, Set.mem_univ _, hj⟩
  · rcases (blueRowOf_bijOn hO).2.2
        (show q ∈ ((stdPlaSubgrid r b hr hb).blocks 0 : Set ℕ) from hq) with ⟨i, _, hi⟩
    exact ⟨⟨i.1, by have := i.2; omega⟩, Set.mem_univ _, hi⟩
/-- Exterior 3-signotope arrangement completing a `ValidPlaGrid` element. -/
noncomputable def ValidPlaGrid.toArrangement {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (x : ValidPlaGrid r b hr hb) : BlockColoredArrangement r b :=
  completeArrangement x.hAdm (card_stdPlaSubgrid_one r b hr hb) (card_stdPlaSubgrid_zero r b hr hb)
    (stdPlaSubgrid_bijOn x.hAdm.isUSO).1 x.hLinR (stdPlaSubgrid_bijOn x.hAdm.isUSO).2 x.hLinB
theorem ValidPlaGrid.ext_O {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    {x y : ValidPlaGrid r b hr hb} (h : x.O = y.O) : x = y := by cases x; cases y; cases h; rfl
private lemma toArrangement_plaArc_iff {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (x : ValidPlaGrid r b hr hb) {u v : Fin 2 → ℕ}
    (hu : u ∈ (stdPlaSubgrid r b hr hb).verts) (hv : v ∈ (stdPlaSubgrid r b hr hb).verts) :
    x.toArrangement.toBlockSignotope.plaInducedOrientation.arc u v ↔ x.O.arc u v := by
  rw [ValidPlaGrid.toArrangement, completeArrangement_arc_iff _ _ _ _ _ _ _ hu hv]
  have hid := blueLabelRow_self x.hAdm.isUSO (card_stdPlaSubgrid_one r b hr hb)
    (card_stdPlaSubgrid_zero r b hr hb) rfl rfl
  rw [hid.1 _ (Subgrid.mem_verts.mp hu 0), hid.2 _ (Subgrid.mem_verts.mp hu 1),
    hid.1 _ (Subgrid.mem_verts.mp hv 0), hid.2 _ (Subgrid.mem_verts.mp hv 1),
    ← vec2_eq_pair u, ← vec2_eq_pair v]
/-- **Theorem 2** (`\label{thm:felsner_gaertner_tschirschnitz_bij}`, lines 184–195):
Bijection between block-colored pseudoline arrangements of $r$ red and $b$ blue pseudolines modulo
monochromatic triangle flips and valid admissible $(b, r)$-grid orientations on `stdPlaSubgrid r b`
whose curve labelings `blueRowOf` and `redColOf` are linear extensions of `bluePrec` and
`redPrec`. -/
noncomputable def felsnerGaertnerTschirschnitzEquiv (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    Quotient (monochromaticFlipSetoid r b) ≃ ValidPlaGrid r b hr hb where
  toFun := Quotient.lift (BlockColoredArrangement.toValidPlaGrid hr hb)
    (fun A₁ A₂ heq ↦ ValidPlaGrid.ext_O <| by
      have harc := (monochromaticFlipEquiv_iff_inducedOrientation_arc_iff heq.1).mp heq
      ext u v; dsimp [BlockColoredArrangement.toValidPlaGrid, restrictToStdPla]; split_ifs with hm
      exacts [harc (swapVec v) (Subgrid.mem_swap_verts_iff.mp hm.2)
        (swapVec u) (Subgrid.mem_swap_verts_iff.mp hm.1), Iff.rfl])
  invFun x := Quotient.mk (monochromaticFlipSetoid r b) x.toArrangement
  left_inv q := Quotient.inductionOn q fun A ↦ Quotient.sound <| by
    let S := stdPlaSubgrid r b hr hb
    exact (monochromaticFlipEquiv_iff_inducedOrientation_arc_iff
      (A₁ := (A.toValidPlaGrid hr hb).toArrangement.toBlockSignotope)
      (A₂ := A.toBlockSignotope) rfl).mpr fun u hu v hv ↦ by
        have hu' : swapVec u ∈ S.verts :=
          Subgrid.mem_swap_verts_iff.mpr (by rw [swapVec_swapVec]; exact hu)
        have hv' : swapVec v ∈ S.verts :=
          Subgrid.mem_swap_verts_iff.mpr (by rw [swapVec_swapVec]; exact hv)
        have hpla (B : BlockSignotope 2) :
            B.inducedOrientation.arc u v ↔ B.plaInducedOrientation.arc (swapVec v) (swapVec u) :=
          by change B.inducedOrientation.arc u v ↔
              B.inducedOrientation.arc (swapVec (swapVec u)) (swapVec (swapVec v))
             rw [swapVec_swapVec, swapVec_swapVec]
        rw [hpla, hpla, toArrangement_plaArc_iff _ hv' hu']
        exact restrictToStdPla_arc_iff _ hv' hu'
  right_inv x := ValidPlaGrid.ext_O <| by
    let S := stdPlaSubgrid r b hr hb
    change (restrictToStdPla r b hr hb x.toArrangement.toBlockSignotope.plaInducedOrientation) = x.O
    ext u v; by_cases hm : u ∈ S.verts ∧ v ∈ S.verts
    · rw [restrictToStdPla_arc_iff _ hm.1 hm.2, toArrangement_plaArc_iff _ hm.1 hm.2]
    · exact (restrictToStdPla_arc_ext_iff _ hm).trans (x.hExt u v hm).symm

end Papers.arxiv_2604_04097
end

public section

namespace Papers.arxiv_2604_04097

open Finset

/-! ### Sigma-type factorization of Theorem 2 into canonical grids and linear extensions -/

/-- Lift a permutation `σ : Equiv.Perm (Fin n)` to a permutation of `ℕ` acting on
[k, k + n) and fixing all other natural numbers. -/
def permToNatEquiv (k n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ ≃ ℕ where
  toFun x := if h : k ≤ x ∧ x < k + n then k + (σ ⟨x - k, by omega⟩).1 else x
  invFun x := if h : k ≤ x ∧ x < k + n then k + (σ.symm ⟨x - k, by omega⟩).1 else x
  left_inv x := by
    dsimp only
    by_cases h : k ≤ x ∧ x < k + n
    · have h1 : k ≤ k + (σ ⟨x - k, by omega⟩).1 ∧ k + (σ ⟨x - k, by omega⟩).1 < k + n :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (σ ⟨x - k, by omega⟩).2 k⟩
      split_ifs
      have hfin : (⟨k + (σ ⟨x - k, by omega⟩).1 - k, by omega⟩ : Fin n) = σ ⟨x - k, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left k _)
      rw [hfin, Equiv.symm_apply_apply]; dsimp only; omega
    · split_ifs; rfl
  right_inv x := by
    dsimp only
    by_cases h : k ≤ x ∧ x < k + n
    · have h1 : k ≤ k + (σ.symm ⟨x - k, by omega⟩).1 ∧
          k + (σ.symm ⟨x - k, by omega⟩).1 < k + n :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (σ.symm ⟨x - k, by omega⟩).2 k⟩
      split_ifs
      have hfin : (⟨k + (σ.symm ⟨x - k, by omega⟩).1 - k, by omega⟩ : Fin n) =
          σ.symm ⟨x - k, by omega⟩ := Fin.ext (Nat.add_sub_cancel_left k _)
      rw [hfin, Equiv.apply_symm_apply]; dsimp only; omega
    · split_ifs; rfl

private lemma permToNatEquiv_apply_add (k n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permToNatEquiv k n σ (k + i.1) = k + (σ i).1 := by
  change (if h' : k ≤ k + i.1 ∧ k + i.1 < k + n then _ else _) = _
  split_ifs with h'
  · have hfin : (⟨k + i.1 - k, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel_left k i.1)
    rw [hfin]
  · have := i.2; omega

private lemma permToNatEquiv_symm_apply_add (k n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (permToNatEquiv k n σ).symm (k + i.1) = k + (σ.symm i).1 := by
  change (if h' : k ≤ k + i.1 ∧ k + i.1 < k + n then _ else _) = _
  split_ifs with h'
  · have hfin : (⟨k + i.1 - k, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel_left k i.1)
    rw [hfin]
  · have := i.2; omega

private lemma permToNatEquiv_mem_Icc_iff (k n : ℕ) (σ : Equiv.Perm (Fin n)) (x : ℕ) :
    permToNatEquiv k n σ x ∈ Finset.Icc k (k + n - 1) ↔ x ∈ Finset.Icc k (k + n - 1) := by
  by_cases hn : n = 0
  · subst hn
    have hx : permToNatEquiv k 0 σ x = x := by
      change (if h' : k ≤ x ∧ x < k + 0 then _ else x) = x
      split_ifs with h'; · omega
      · rfl
    rw [hx]
  · by_cases h : k ≤ x ∧ x < k + n
    · have hval : permToNatEquiv k n σ x = k + (σ ⟨x - k, by omega⟩).1 := by
        change (if h' : k ≤ x ∧ x < k + n then _ else _) = _
        split_ifs; rfl
      have hlt := (σ ⟨x - k, by omega⟩).2
      rw [hval, Finset.mem_Icc, Finset.mem_Icc]; omega
    · have hval : permToNatEquiv k n σ x = x := by
        change (if h' : k ≤ x ∧ x < k + n then _ else _) = _
        split_ifs; rfl
      rw [hval]

private lemma permToNatEquiv_refl (k n : ℕ) (x : ℕ) :
    permToNatEquiv k n (Equiv.refl (Fin n)) x = x := by
  change (if h : k ≤ x ∧ x < k + n then k + (x - k) else x) = x
  split_ifs <;> omega

private lemma permToNatEquiv_trans (k n : ℕ) (σ τ : Equiv.Perm (Fin n)) (x : ℕ) :
    permToNatEquiv k n σ (permToNatEquiv k n τ x) = permToNatEquiv k n (τ.trans σ) x := by
  by_cases h : k ≤ x ∧ x < k + n
  · have h1 : permToNatEquiv k n τ x = k + (τ ⟨x - k, by omega⟩).1 := by
      change (if h' : k ≤ x ∧ x < k + n then _ else _) = _; split_ifs; rfl
    have h2 : permToNatEquiv k n (τ.trans σ) x = k + (σ (τ ⟨x - k, by omega⟩)).1 := by
      change (if h' : k ≤ x ∧ x < k + n then _ else _) = _; split_ifs; rfl
    rw [h1, h2, permToNatEquiv_apply_add]
  · have h1 : permToNatEquiv k n τ x = x := by
      change (if h' : k ≤ x ∧ x < k + n then _ else _) = _; split_ifs; rfl
    have h2 : permToNatEquiv k n σ x = x := by
      change (if h' : k ≤ x ∧ x < k + n then _ else _) = _; split_ifs; rfl
    have h3 : permToNatEquiv k n (τ.trans σ) x = x := by
      change (if h' : k ≤ x ∧ x < k + n then _ else _) = _; split_ifs; rfl
    rw [h1, h2, h3]

private lemma permToNatEquiv_symm (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permToNatEquiv k n σ).symm = permToNatEquiv k n σ.symm := rfl

/-- Relabel the blue rows and red columns of a 2D grid orientation on `stdPlaSubgrid r b hr hb`
by color-preserving permutations `(σB, σR)`, normalizing arcs outside the subgrid. -/
def relabelPlaGrid (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r)) (O : GridOrientation 2) :
    GridOrientation 2 :=
  let φ : Fin 2 → (ℕ ≃ ℕ) := ![permToNatEquiv (r + 1) b σB, permToNatEquiv 1 r σR]
  let f := GridIso.coordPermEquiv (Equiv.refl (Fin 2)) φ
  restrictToStdPla r b hr hb
    { arc := fun u v ↦ O.arc (f u) (f v)
      arc_gridAdj := fun {u v} h ↦ by
        rcases O.arc_gridAdj h with ⟨i, hi⟩
        exact ⟨i, (GridIso.adjInDim_coordPermEquiv (Equiv.refl (Fin 2)) φ i u v).mp hi⟩
      arc_asymm := fun h1 h2 ↦ O.arc_asymm h1 h2
      arc_total := fun {u v} ⟨i, hi⟩ ↦
        O.arc_total ⟨i, (GridIso.adjInDim_coordPermEquiv (Equiv.refl (Fin 2)) φ i u v).mpr hi⟩ }

private lemma relabelPlaGrid_arc_iff {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r)) (O : GridOrientation 2)
    {u v : Fin 2 → ℕ}
    (hu : u ∈ (stdPlaSubgrid r b hr hb).verts) (hv : v ∈ (stdPlaSubgrid r b hr hb).verts) :
    (relabelPlaGrid r b hr hb σB σR O).arc u v ↔
      O.arc ![permToNatEquiv (r + 1) b σB (u 0), permToNatEquiv 1 r σR (u 1)]
        ![permToNatEquiv (r + 1) b σB (v 0), permToNatEquiv 1 r σR (v 1)] := by
  rw [relabelPlaGrid, restrictToStdPla_arc_iff _ hu hv]
  have hf (w : Fin 2 → ℕ) :
      GridIso.coordPermEquiv (Equiv.refl (Fin 2))
        ![permToNatEquiv (r + 1) b σB, permToNatEquiv 1 r σR] w =
        ![permToNatEquiv (r + 1) b σB (w 0), permToNatEquiv 1 r σR (w 1)] := by
    ext k; fin_cases k <;> rfl
  dsimp only
  rw [hf u, hf v]

private lemma relabelPlaGrid_mem_blocks_iff {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r)) (i : Fin 2) (c : ℕ) :
    c ∈ (stdPlaSubgrid r b hr hb).blocks i ↔
      (![permToNatEquiv (r + 1) b σB, permToNatEquiv 1 r σR] i) c ∈
        (stdPlaSubgrid r b hr hb).blocks i := by
  fin_cases i
  · change c ∈ Finset.Icc (r + 1) (r + b) ↔
      permToNatEquiv (r + 1) b σB c ∈ Finset.Icc (r + 1) (r + b)
    simpa [show r + 1 + b - 1 =
      r + b by omega] using (permToNatEquiv_mem_Icc_iff (r + 1) b σB c).symm
  · change c ∈ Finset.Icc 1 r ↔ permToNatEquiv 1 r σR c ∈ Finset.Icc 1 r
    simpa [show 1 + r - 1 = r by omega] using (permToNatEquiv_mem_Icc_iff 1 r σR c).symm

/-- Color-preserving grid isomorphism witnessing that `relabelPlaGrid r b hr hb σB σR O` is
isomorphic to `O` on `stdPlaSubgrid r b hr hb`. -/
def relabelPlaGridIso {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r)) (O : GridOrientation 2) :
    GridIso (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb)
      O (stdPlaSubgrid r b hr hb) :=
  GridIso.ofCoordPerm (Equiv.refl (Fin 2))
    ![permToNatEquiv (r + 1) b σB, permToNatEquiv 1 r σR]
    (relabelPlaGrid_mem_blocks_iff σB σR)
    (fun u hu v hv ↦ by
      rw [relabelPlaGrid_arc_iff σB σR O hu hv]
      have hf (w : Fin 2 → ℕ) :
          GridIso.coordPermEquiv (Equiv.refl (Fin 2))
            ![permToNatEquiv (r + 1) b σB, permToNatEquiv 1 r σR] w =
            ![permToNatEquiv (r + 1) b σB (w 0), permToNatEquiv 1 r σR (w 1)] := by
        ext k; fin_cases k <;> rfl
      rw [hf u, hf v])

private lemma relabelPlaGrid_refl {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b} (O : GridOrientation 2)
    (hExt : ∀ u v, ¬(u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts) →
      (O.arc u v ↔ ∃ k : Fin 2, AdjInDim k u v ∧ u k < v k)) :
    relabelPlaGrid r b hr hb (Equiv.refl (Fin b)) (Equiv.refl (Fin r)) O = O := by
  ext u v
  by_cases hm : u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts
  · rw [relabelPlaGrid_arc_iff _ _ O hm.1 hm.2, permToNatEquiv_refl, permToNatEquiv_refl,
      permToNatEquiv_refl, permToNatEquiv_refl, ← vec2_eq_pair u, ← vec2_eq_pair v]
  · exact (restrictToStdPla_arc_ext_iff _ hm).trans (hExt u v hm).symm

private lemma relabelPlaGrid_comp {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (σB τB : Equiv.Perm (Fin b)) (σR τR : Equiv.Perm (Fin r)) (O : GridOrientation 2) :
    relabelPlaGrid r b hr hb τB τR (relabelPlaGrid r b hr hb σB σR O) =
      relabelPlaGrid r b hr hb (τB.trans σB) (τR.trans σR) O := by
  ext u v
  by_cases hm : u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts
  · have hu' : (![permToNatEquiv (r + 1) b τB (u 0), permToNatEquiv 1 r τR (u 1)] : Fin 2 → ℕ) ∈
        (stdPlaSubgrid r b hr hb).verts :=
      mem_verts_pair
        ((relabelPlaGrid_mem_blocks_iff τB τR 0 (u 0)).mp (Subgrid.mem_verts.mp hm.1 0))
        ((relabelPlaGrid_mem_blocks_iff τB τR 1 (u 1)).mp (Subgrid.mem_verts.mp hm.1 1))
    have hv' : (![permToNatEquiv (r + 1) b τB (v 0), permToNatEquiv 1 r τR (v 1)] : Fin 2 → ℕ) ∈
        (stdPlaSubgrid r b hr hb).verts :=
      mem_verts_pair
        ((relabelPlaGrid_mem_blocks_iff τB τR 0 (v 0)).mp (Subgrid.mem_verts.mp hm.2 0))
        ((relabelPlaGrid_mem_blocks_iff τB τR 1 (v 1)).mp (Subgrid.mem_verts.mp hm.2 1))
    rw [relabelPlaGrid_arc_iff τB τR _ hm.1 hm.2, relabelPlaGrid_arc_iff σB σR O hu' hv',
      relabelPlaGrid_arc_iff (τB.trans σB) (τR.trans σR) O hm.1 hm.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, permToNatEquiv_trans]
  · exact (restrictToStdPla_arc_ext_iff _ hm).trans (restrictToStdPla_arc_ext_iff _ hm).symm

private lemma rf_relabelPlaGrid {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r)) (O : GridOrientation 2)
    {u : Fin 2 → ℕ} (hu : u ∈ (stdPlaSubgrid r b hr hb).verts) :
    rf (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb) u =
      rf O (stdPlaSubgrid r b hr hb)
        ![permToNatEquiv (r + 1) b σB (u 0), permToNatEquiv 1 r σR (u 1)] := by
  classical
  let φB := permToNatEquiv (r + 1) b σB
  let φR := permToNatEquiv 1 r σR
  let S := stdPlaSubgrid r b hr hb
  ext k; change rfCoord _ S u k = rfCoord O S ![φB (u 0), φR (u 1)] k
  rw [rfCoord_def, rfCoord_def]
  fin_cases k
  · refine Finset.card_bij (fun c _ ↦ φB c) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ φB.injective h)
      (fun d hd ↦ ?_)
    · simp only [Finset.mem_filter] at hc ⊢
      have hv : Function.update u 0 c ∈ S.verts :=
        Subgrid.mem_verts.mpr fun j ↦ by
          fin_cases j
          · exact hc.1
          · exact Subgrid.mem_verts.mp hu 1
      have harc := (relabelPlaGrid_arc_iff σB σR O hu hv).mp hc.2
      have hupd : (![φB (Function.update u 0 c 0), φR (Function.update u 0 c 1)] : Fin 2 → ℕ) =
          Function.update ![φB (u 0), φR (u 1)] 0 (φB c) := by
        ext j; fin_cases j <;> simp
      exact ⟨(relabelPlaGrid_mem_blocks_iff σB σR 0 c).mp hc.1, hupd ▸ harc⟩
    · simp only [Finset.mem_filter] at hd
      have hc : φB.symm d ∈ S.blocks 0 :=
        (relabelPlaGrid_mem_blocks_iff σB σR 0 (φB.symm d)).mpr
          (show φB (φB.symm d) ∈ S.blocks 0 by rw [Equiv.apply_symm_apply]; exact hd.1)
      refine ⟨φB.symm d, Finset.mem_filter.mpr ⟨hc, ?_⟩, φB.apply_symm_apply d⟩
      have hv : Function.update u 0 (φB.symm d) ∈ S.verts :=
        Subgrid.mem_verts.mpr fun j ↦ by
          fin_cases j
          · exact hc
          · exact Subgrid.mem_verts.mp hu 1
      change (relabelPlaGrid r b hr hb σB σR O).arc u (Function.update u 0 (φB.symm d))
      rw [relabelPlaGrid_arc_iff σB σR O hu hv]
      have hupd : (![φB (Function.update u 0 (φB.symm d) 0),
          φR (Function.update u 0 (φB.symm d) 1)] : Fin 2 → ℕ) =
          Function.update ![φB (u 0), φR (u 1)] 0 d := by
        ext j; fin_cases j <;> simp [φB]
      exact hupd.symm ▸ hd.2
  · refine Finset.card_bij (fun c _ ↦ φR c) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ φR.injective h)
      (fun d hd ↦ ?_)
    · simp only [Finset.mem_filter] at hc ⊢
      have hv : Function.update u 1 c ∈ S.verts :=
        Subgrid.mem_verts.mpr fun j ↦ by
          fin_cases j
          · exact Subgrid.mem_verts.mp hu 0
          · exact hc.1
      have harc := (relabelPlaGrid_arc_iff σB σR O hu hv).mp hc.2
      have hupd : (![φB (Function.update u 1 c 0), φR (Function.update u 1 c 1)] : Fin 2 → ℕ) =
          Function.update ![φB (u 0), φR (u 1)] 1 (φR c) := by
        ext j; fin_cases j <;> simp
      exact ⟨(relabelPlaGrid_mem_blocks_iff σB σR 1 c).mp hc.1, hupd ▸ harc⟩
    · simp only [Finset.mem_filter] at hd
      have hc : φR.symm d ∈ S.blocks 1 :=
        (relabelPlaGrid_mem_blocks_iff σB σR 1 (φR.symm d)).mpr
          (show φR (φR.symm d) ∈ S.blocks 1 by rw [Equiv.apply_symm_apply]; exact hd.1)
      refine ⟨φR.symm d, Finset.mem_filter.mpr ⟨hc, ?_⟩, φR.apply_symm_apply d⟩
      have hv : Function.update u 1 (φR.symm d) ∈ S.verts :=
        Subgrid.mem_verts.mpr fun j ↦ by
          fin_cases j
          · exact Subgrid.mem_verts.mp hu 0
          · exact hc
      change (relabelPlaGrid r b hr hb σB σR O).arc u (Function.update u 1 (φR.symm d))
      rw [relabelPlaGrid_arc_iff σB σR O hu hv]
      have hupd : (![φB (Function.update u 1 (φR.symm d) 0),
          φR (Function.update u 1 (φR.symm d) 1)] : Fin 2 → ℕ) =
          Function.update ![φB (u 0), φR (u 1)] 1 d := by
        ext j; fin_cases j <;> simp [φR]
      exact hupd.symm ▸ hd.2

private lemma blueRowOf_relabelPlaGrid {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r)) {O : GridOrientation 2}
    (hO : IsUSO O (stdPlaSubgrid r b hr hb)) {i : ℕ} (hi : i < b) :
    blueRowOf (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb) i =
      (permToNatEquiv (r + 1) b σB).symm (blueRowOf O (stdPlaSubgrid r b hr hb) i) := by
  let S := stdPlaSubgrid r b hr hb
  have hO' : IsUSO (relabelPlaGrid r b hr hb σB σR O) S :=
    (relabelPlaGridIso σB σR O).isUSO_iff.mpr hO
  have hi' : i < #(S.blocks 0) := by rw [card_stdPlaSubgrid_zero]; exact hi
  have hmem : (![i, 0] : Fin 2 → ℕ) ∈ rfTarget S := by
    rw [mem_rfTarget, Fin.forall_fin_two]; exact ⟨hi', S.card_blocks_pos 1⟩
  rcases (hO.bijOn_rf le_rfl).2.2 hmem with ⟨v, hv, hrfv⟩
  have hbr : blueRowOf O S i = v 0 := hO.blueRowOf_eq_of_rf_eq hv hrfv
  let φB := permToNatEquiv (r + 1) b σB
  let φR := permToNatEquiv 1 r σR
  let u : Fin 2 → ℕ := ![φB.symm (v 0), φR.symm (v 1)]
  have hu : u ∈ S.verts := mem_verts_pair
    ((relabelPlaGrid_mem_blocks_iff σB σR 0 (φB.symm (v 0))).mpr
      (show φB (φB.symm (v 0)) ∈ S.blocks 0 by
        rw [Equiv.apply_symm_apply]; exact Subgrid.mem_verts.mp hv 0))
    ((relabelPlaGrid_mem_blocks_iff σB σR 1 (φR.symm (v 1))).mpr
      (show φR (φR.symm (v 1)) ∈ S.blocks 1 by
        rw [Equiv.apply_symm_apply]; exact Subgrid.mem_verts.mp hv 1))
  have hrfu : rf (relabelPlaGrid r b hr hb σB σR O) S u = ![i, 0] := by
    rw [rf_relabelPlaGrid σB σR O hu]
    simpa [u, φB, φR, ← vec2_eq_pair v] using hrfv
  rw [hO'.blueRowOf_eq_of_rf_eq hu hrfu, hbr]; rfl

private lemma redColOf_relabelPlaGrid {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r)) {O : GridOrientation 2}
    (hO : IsUSO O (stdPlaSubgrid r b hr hb)) {j : ℕ} (hj : j < r) :
    redColOf (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb) j =
      (permToNatEquiv 1 r σR).symm (redColOf O (stdPlaSubgrid r b hr hb) j) := by
  let S := stdPlaSubgrid r b hr hb
  have hO' : IsUSO (relabelPlaGrid r b hr hb σB σR O) S :=
    (relabelPlaGridIso σB σR O).isUSO_iff.mpr hO
  have hj' : j < #(S.blocks 1) := by rw [card_stdPlaSubgrid_one]; exact hj
  have hmem : (![0, #(S.blocks 1) - 1 - j] : Fin 2 → ℕ) ∈ rfTarget S := by
    rw [mem_rfTarget, Fin.forall_fin_two]
    exact ⟨S.card_blocks_pos 0, by change #(S.blocks 1) - 1 - j < #(S.blocks 1); omega⟩
  rcases (hO.bijOn_rf le_rfl).2.2 hmem with ⟨v, hv, hrfv⟩
  have hrc : redColOf O S j = v 1 := hO.redColOf_eq_of_rf_eq hv hrfv
  let φB := permToNatEquiv (r + 1) b σB
  let φR := permToNatEquiv 1 r σR
  let u : Fin 2 → ℕ := ![φB.symm (v 0), φR.symm (v 1)]
  have hu : u ∈ S.verts := mem_verts_pair
    ((relabelPlaGrid_mem_blocks_iff σB σR 0 (φB.symm (v 0))).mpr
      (show φB (φB.symm (v 0)) ∈ S.blocks 0 by
        rw [Equiv.apply_symm_apply]; exact Subgrid.mem_verts.mp hv 0))
    ((relabelPlaGrid_mem_blocks_iff σB σR 1 (φR.symm (v 1))).mpr
      (show φR (φR.symm (v 1)) ∈ S.blocks 1 by
        rw [Equiv.apply_symm_apply]; exact Subgrid.mem_verts.mp hv 1))
  have hrfu : rf (relabelPlaGrid r b hr hb σB σR O) S u = ![0, #(S.blocks 1) - 1 - j] := by
    rw [rf_relabelPlaGrid σB σR O hu]
    simpa [u, φB, φR, ← vec2_eq_pair v] using hrfv
  rw [hO'.redColOf_eq_of_rf_eq hu hrfu, hrc]; rfl

private lemma prec_relabelPlaGrid {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r)) {O : GridOrientation 2}
    (hO : IsUSO O (stdPlaSubgrid r b hr hb)) :
    bluePrec (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb) =
      bluePrec O (stdPlaSubgrid r b hr hb) ∧
    redPrec (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb) =
      redPrec O (stdPlaSubgrid r b hr hb) := by
  classical
  let S := stdPlaSubgrid r b hr hb
  let O' := relabelPlaGrid r b hr hb σB σR O
  let φB := permToNatEquiv (r + 1) b σB
  let φR := permToNatEquiv 1 r σR
  have hO' : IsUSO O' S := (relabelPlaGridIso σB σR O).isUSO_iff.mpr hO
  have hblue (i : ℕ) (hi : i < b) (y : ℕ) : blueCurve O' S i y = blueCurve O S i y := by
    have hi' : i < #(S.blocks 0) := by rw [card_stdPlaSubgrid_zero]; exact hi
    have hbr := blueRowOf_relabelPlaGrid σB σR hO hi
    have hφB : permToNatEquiv (r + 1) b σB (blueRowOf O' S i) = blueRowOf O S i := by
      dsimp only [O', S]; rw [hbr, Equiv.apply_symm_apply]
    have hset :
        ({c ∈ S.blocks 1 | rf O' S ![blueRowOf O' S i, c] 1 = y}.image
          (fun c ↦ rf O' S ![blueRowOf O' S i, c] 0)) =
        ({c ∈ S.blocks 1 | rf O S ![blueRowOf O S i, c] 1 = y}.image
          (fun c ↦ rf O S ![blueRowOf O S i, c] 0)) := by
      ext z; simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨c, ⟨hc, h1⟩, h0⟩
        have hv : (![blueRowOf O' S i, c] : Fin 2 → ℕ) ∈ S.verts :=
          mem_verts_pair (hO'.blueRowOf_mem hi') hc
        have hrf : rf O' S ![blueRowOf O' S i, c] = rf O S ![blueRowOf O S i, φR c] := by
          change rf (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb) _ = _
          rw [rf_relabelPlaGrid σB σR O hv]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hφB]; rfl
        exact ⟨φR c, ⟨(relabelPlaGrid_mem_blocks_iff σB σR 1 c).mp hc, hrf ▸ h1⟩, hrf ▸ h0⟩
      · rintro ⟨c, ⟨hc, h1⟩, h0⟩
        have hc' : φR.symm c ∈ S.blocks 1 :=
          (relabelPlaGrid_mem_blocks_iff σB σR 1 (φR.symm c)).mpr
            (show φR (φR.symm c) ∈ S.blocks 1 by rw [Equiv.apply_symm_apply]; exact hc)
        have hv : (![blueRowOf O' S i, φR.symm c] : Fin 2 → ℕ) ∈ S.verts :=
          mem_verts_pair (hO'.blueRowOf_mem hi') hc'
        have hrf : rf O' S ![blueRowOf O' S i, φR.symm c] = rf O S ![blueRowOf O S i, c] := by
          change rf (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb) _ = _
          rw [rf_relabelPlaGrid σB σR O hv]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hφB, φR, Equiv.apply_symm_apply]
          rfl
        exact ⟨φR.symm c, ⟨hc', hrf.symm ▸ h1⟩, hrf.symm ▸ h0⟩
    rw [blueCurve_def, blueCurve_def]
    exact congrArg (fun s : Finset ℕ ↦ s.sum id) hset
  have hred (j : ℕ) (hj : j < r) (x : ℕ) : redCurve O' S j x = redCurve O S j x := by
    have hj' : j < #(S.blocks 1) := by rw [card_stdPlaSubgrid_one]; exact hj
    have hrc := redColOf_relabelPlaGrid σB σR hO hj
    have hφR : permToNatEquiv 1 r σR (redColOf O' S j) = redColOf O S j := by
      dsimp only [O', S]; rw [hrc, Equiv.apply_symm_apply]
    have hset :
        ({p ∈ S.blocks 0 | rf O' S ![p, redColOf O' S j] 0 = x}.image
          (fun p ↦ rf O' S ![p, redColOf O' S j] 1)) =
        ({p ∈ S.blocks 0 | rf O S ![p, redColOf O S j] 0 = x}.image
          (fun p ↦ rf O S ![p, redColOf O S j] 1)) := by
      ext z; simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hp, h0⟩, h1⟩
        have hv : (![p, redColOf O' S j] : Fin 2 → ℕ) ∈ S.verts :=
          mem_verts_pair hp (hO'.redColOf_mem hj')
        have hrf : rf O' S ![p, redColOf O' S j] = rf O S ![φB p, redColOf O S j] := by
          change rf (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb) _ = _
          rw [rf_relabelPlaGrid σB σR O hv]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hφR]; rfl
        exact ⟨φB p, ⟨(relabelPlaGrid_mem_blocks_iff σB σR 0 p).mp hp, hrf ▸ h0⟩, hrf ▸ h1⟩
      · rintro ⟨p, ⟨hp, h0⟩, h1⟩
        have hp' : φB.symm p ∈ S.blocks 0 :=
          (relabelPlaGrid_mem_blocks_iff σB σR 0 (φB.symm p)).mpr
            (show φB (φB.symm p) ∈ S.blocks 0 by rw [Equiv.apply_symm_apply]; exact hp)
        have hv : (![φB.symm p, redColOf O' S j] : Fin 2 → ℕ) ∈ S.verts :=
          mem_verts_pair hp' (hO'.redColOf_mem hj')
        have hrf : rf O' S ![φB.symm p, redColOf O' S j] = rf O S ![p, redColOf O S j] := by
          change rf (relabelPlaGrid r b hr hb σB σR O) (stdPlaSubgrid r b hr hb) _ = _
          rw [rf_relabelPlaGrid σB σR O hv]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hφR, φB, Equiv.apply_symm_apply]
          rfl
        exact ⟨φB.symm p, ⟨hp', hrf.symm ▸ h0⟩, hrf.symm ▸ h1⟩
    rw [redCurve_def, redCurve_def]
    exact congrArg (fun s : Finset ℕ ↦ s.sum id) hset
  refine ⟨funext fun i₁ ↦ funext fun i₂ ↦ propext ?_,
      funext fun j₁ ↦ funext fun j₂ ↦ propext ?_⟩
  · simp only [bluePrec_def]
    refine and_congr_right fun h12 ↦ and_congr_right fun h2 ↦ exists_congr fun y ↦
      and_congr_right fun _ ↦ ?_
    have h2' : i₂ < b := by rw [card_stdPlaSubgrid_zero] at h2; exact h2
    rw [hblue i₂ h2' y, hblue i₁ (h12.trans h2') y]
  · simp only [redPrec_def]
    refine and_congr_right fun h12 ↦ and_congr_right fun h2 ↦ exists_congr fun x ↦
      and_congr_right fun _ ↦ ?_
    have h2' : j₂ < r := by rw [card_stdPlaSubgrid_one] at h2; exact h2
    rw [hred j₁ (h12.trans h2') x, hred j₂ h2' x]

/-- Normalized admissible $(b, r)$-grid orientation on `stdPlaSubgrid r b hr hb`. -/
structure AdmissiblePlaGrid (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) where
  /-- Underlying 2D grid orientation normalized outside `stdPlaSubgrid r b hr hb`. -/
  O : GridOrientation 2
  /-- Admissibility on `stdPlaSubgrid r b hr hb`. -/
  hAdm : IsAdmissibleUSO O (stdPlaSubgrid r b hr hb)
  /-- Canonical edge normalization outside `stdPlaSubgrid r b hr hb`. -/
  hExt : ∀ u v, ¬(u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts) →
    (O.arc u v ↔ ∃ k : Fin 2, AdjInDim k u v ∧ u k < v k)

theorem AdmissiblePlaGrid.ext_O {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    {x y : AdmissiblePlaGrid r b hr hb} (h : x.O = y.O) : x = y := by
  cases x; cases y; cases h; rfl

/-- Color-preserving row/column relabeling equivalence on admissible $(b, r)$-grid orientations. -/
def colorRelabelSetoid (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    Setoid (AdmissiblePlaGrid r b hr hb) where
  r x y := ∃ (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r)),
    y.O = relabelPlaGrid r b hr hb σB σR x.O
  iseqv :=
    ⟨fun x ↦ ⟨Equiv.refl _, Equiv.refl _, (relabelPlaGrid_refl x.O x.hExt).symm⟩,
     fun {x y} ⟨σB, σR, h⟩ ↦ ⟨σB.symm, σR.symm, by
       rw [h, relabelPlaGrid_comp, Equiv.symm_trans_self, Equiv.symm_trans_self,
         relabelPlaGrid_refl x.O x.hExt]⟩,
     fun {x y z} ⟨σB, σR, h1⟩ ⟨τB, τR, h2⟩ ↦ ⟨τB.trans σB, τR.trans σR, by
       rw [h2, h1, relabelPlaGrid_comp]⟩⟩

/-- Canonical representative of an unlabeled admissible $(b, r)$-grid orientation on
`stdPlaSubgrid r b hr hb`, normalized so that the blue curve $B_{i+1}$ lies on row $r + 1 + i$
and the red curve $R_{j+1}$ lies on column $j + 1$. -/
structure CanonicalAdmissibleGrid (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) where
  /-- Underlying 2D grid orientation normalized outside `stdPlaSubgrid r b hr hb`. -/
  O : GridOrientation 2
  /-- Admissibility on `stdPlaSubgrid r b hr hb`. -/
  hAdm : IsAdmissibleUSO O (stdPlaSubgrid r b hr hb)
  /-- Blue curve $B_{i+1}$ is canonically placed at row $r + 1 + i$. -/
  hBlue : ∀ i < b, blueRowOf O (stdPlaSubgrid r b hr hb) i = r + 1 + i
  /-- Red curve $R_{j+1}$ is canonically placed at column $j + 1$. -/
  hRed : ∀ j < r, redColOf O (stdPlaSubgrid r b hr hb) j = j + 1
  /-- Canonical edge normalization outside `stdPlaSubgrid r b hr hb`. -/
  hExt : ∀ u v, ¬(u ∈ (stdPlaSubgrid r b hr hb).verts ∧ v ∈ (stdPlaSubgrid r b hr hb).verts) →
    (O.arc u v ↔ ∃ k : Fin 2, AdjInDim k u v ∧ u k < v k)

theorem CanonicalAdmissibleGrid.ext_O {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    {x y : CanonicalAdmissibleGrid r b hr hb} (h : x.O = y.O) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable def blueRowPerm {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    {O : GridOrientation 2} (hO : IsUSO O (stdPlaSubgrid r b hr hb)) : Equiv.Perm (Fin b) :=
  let hBij := (stdPlaSubgrid_bijOn hO).2
  Equiv.ofBijective
    (fun i : Fin b ↦ ⟨blueRowOf O (stdPlaSubgrid r b hr hb) i.1 - (r + 1), by
      have hm : blueRowOf O (stdPlaSubgrid r b hr hb) i.1 ∈ blueBlock r b :=
        hBij.1 (Set.mem_univ i)
      rw [blueBlock_def, Finset.mem_Icc] at hm; omega⟩)
    ⟨fun i₁ i₂ h ↦ hBij.2.1 (Set.mem_univ i₁) (Set.mem_univ i₂) (by
      have hm₁ : blueRowOf O (stdPlaSubgrid r b hr hb) i₁.1 ∈ blueBlock r b :=
        hBij.1 (Set.mem_univ i₁)
      have hm₂ : blueRowOf O (stdPlaSubgrid r b hr hb) i₂.1 ∈ blueBlock r b :=
        hBij.1 (Set.mem_univ i₂)
      rw [blueBlock_def, Finset.mem_Icc] at hm₁ hm₂
      have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega),
     fun k ↦ by
      have hk : r + 1 + k.1 ∈ (blueBlock r b : Set ℕ) :=
        Finset.mem_Icc.mpr ⟨by omega, by have := k.2; omega⟩
      rcases hBij.2.2 hk with ⟨i, _, hi⟩
      dsimp only at hi
      exact ⟨i, Fin.ext (by dsimp only; rw [hi]; omega)⟩⟩

private noncomputable def redColPerm {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    {O : GridOrientation 2} (hO : IsUSO O (stdPlaSubgrid r b hr hb)) : Equiv.Perm (Fin r) :=
  let hBij := (stdPlaSubgrid_bijOn hO).1
  Equiv.ofBijective
    (fun j : Fin r ↦ ⟨redColOf O (stdPlaSubgrid r b hr hb) j.1 - 1, by
      have hm : redColOf O (stdPlaSubgrid r b hr hb) j.1 ∈ redBlock r :=
        hBij.1 (Set.mem_univ j)
      rw [redBlock_def, Finset.mem_Icc] at hm; omega⟩)
    ⟨fun j₁ j₂ h ↦ hBij.2.1 (Set.mem_univ j₁) (Set.mem_univ j₂) (by
      have hm₁ : redColOf O (stdPlaSubgrid r b hr hb) j₁.1 ∈ redBlock r :=
        hBij.1 (Set.mem_univ j₁)
      have hm₂ : redColOf O (stdPlaSubgrid r b hr hb) j₂.1 ∈ redBlock r :=
        hBij.1 (Set.mem_univ j₂)
      rw [redBlock_def, Finset.mem_Icc] at hm₁ hm₂
      have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega),
     fun k ↦ by
      have hk : 1 + k.1 ∈ (redBlock r : Set ℕ) :=
        Finset.mem_Icc.mpr ⟨by omega, by have := k.2; omega⟩
      rcases hBij.2.2 hk with ⟨j, _, hj⟩
      dsimp only at hj
      exact ⟨j, Fin.ext (by dsimp only; rw [hj]; omega)⟩⟩

private lemma blueRowPerm_add {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    {O : GridOrientation 2} (hO : IsUSO O (stdPlaSubgrid r b hr hb)) (i : Fin b) :
    r + 1 + (blueRowPerm hO i).1 = blueRowOf O (stdPlaSubgrid r b hr hb) i.1 := by
  have hm : blueRowOf O (stdPlaSubgrid r b hr hb) i.1 ∈ blueBlock r b :=
    (stdPlaSubgrid_bijOn hO).2.1 (Set.mem_univ i)
  rw [blueBlock_def, Finset.mem_Icc] at hm
  change r + 1 + (blueRowOf O (stdPlaSubgrid r b hr hb) i.1 - (r + 1)) = _
  omega

private lemma redColPerm_add {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    {O : GridOrientation 2} (hO : IsUSO O (stdPlaSubgrid r b hr hb)) (j : Fin r) :
    1 + (redColPerm hO j).1 = redColOf O (stdPlaSubgrid r b hr hb) j.1 := by
  have hm : redColOf O (stdPlaSubgrid r b hr hb) j.1 ∈ redBlock r :=
    (stdPlaSubgrid_bijOn hO).1.1 (Set.mem_univ j)
  rw [redBlock_def, Finset.mem_Icc] at hm
  change 1 + (redColOf O (stdPlaSubgrid r b hr hb) j.1 - 1) = _
  omega

/-- Canonicalize an `AdmissiblePlaGrid` by relabeling rows and columns to place $B_{i+1}$ at
$r + 1 + i$ and $R_{j+1}$ at $j + 1$. -/
noncomputable def AdmissiblePlaGrid.toCanonical {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (x : AdmissiblePlaGrid r b hr hb) : CanonicalAdmissibleGrid r b hr hb where
  O := relabelPlaGrid r b hr hb (blueRowPerm x.hAdm.isUSO) (redColPerm x.hAdm.isUSO) x.O
  hAdm := (relabelPlaGridIso _ _ x.O).isAdmissibleUSO_iff.mpr x.hAdm
  hBlue i hi := by
    rw [blueRowOf_relabelPlaGrid _ _ x.hAdm.isUSO hi,
      ← blueRowPerm_add x.hAdm.isUSO ⟨i, hi⟩, permToNatEquiv_symm_apply_add,
      Equiv.symm_apply_apply]
  hRed j hj := by
    rw [redColOf_relabelPlaGrid _ _ x.hAdm.isUSO hj,
      ← redColPerm_add x.hAdm.isUSO ⟨j, hj⟩, permToNatEquiv_symm_apply_add,
      Equiv.symm_apply_apply]
    dsimp only; omega
  hExt _ _ h := restrictToStdPla_arc_ext_iff _ h

private lemma toCanonical_eq_of_relabel {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (σB : Equiv.Perm (Fin b)) (σR : Equiv.Perm (Fin r))
    (x y : AdmissiblePlaGrid r b hr hb) (h : y.O = relabelPlaGrid r b hr hb σB σR x.O) :
    x.toCanonical = y.toCanonical := by
  apply CanonicalAdmissibleGrid.ext_O
  have hB : blueRowPerm y.hAdm.isUSO = (blueRowPerm x.hAdm.isUSO).trans σB.symm := by
    ext i
    have hy : blueRowOf y.O (stdPlaSubgrid r b hr hb) i.1 =
        (permToNatEquiv (r + 1) b σB).symm (blueRowOf x.O (stdPlaSubgrid r b hr hb) i.1) := by
      rw [h]; exact blueRowOf_relabelPlaGrid σB σR x.hAdm.isUSO i.2
    have h1 := blueRowPerm_add y.hAdm.isUSO i
    have h2 := blueRowPerm_add x.hAdm.isUSO i
    rw [hy, ← h2, permToNatEquiv_symm_apply_add] at h1
    change (blueRowPerm y.hAdm.isUSO i).1 = (σB.symm (blueRowPerm x.hAdm.isUSO i)).1
    omega
  have hR : redColPerm y.hAdm.isUSO = (redColPerm x.hAdm.isUSO).trans σR.symm := by
    ext j
    have hy : redColOf y.O (stdPlaSubgrid r b hr hb) j.1 =
        (permToNatEquiv 1 r σR).symm (redColOf x.O (stdPlaSubgrid r b hr hb) j.1) := by
      rw [h]; exact redColOf_relabelPlaGrid σB σR x.hAdm.isUSO j.2
    have h1 := redColPerm_add y.hAdm.isUSO j
    have h2 := redColPerm_add x.hAdm.isUSO j
    rw [hy, ← h2, permToNatEquiv_symm_apply_add] at h1
    change (redColPerm y.hAdm.isUSO j).1 = (σR.symm (redColPerm x.hAdm.isUSO j)).1
    omega
  change relabelPlaGrid r b hr hb (blueRowPerm x.hAdm.isUSO) (redColPerm x.hAdm.isUSO) x.O =
    relabelPlaGrid r b hr hb (blueRowPerm y.hAdm.isUSO) (redColPerm y.hAdm.isUSO) y.O
  rw [hB, hR, h, relabelPlaGrid_comp]
  have hEB : ((blueRowPerm x.hAdm.isUSO).trans σB.symm).trans σB = blueRowPerm x.hAdm.isUSO :=
    Equiv.ext fun i ↦ by simp
  have hER : ((redColPerm x.hAdm.isUSO).trans σR.symm).trans σR = redColPerm x.hAdm.isUSO :=
    Equiv.ext fun j ↦ by simp
  rw [hEB, hER]

/-- `CanonicalAdmissibleGrid r b hr hb` is in bijection with admissible $(b, r)$-grid orientations
modulo color-preserving row/column relabeling (`Quotient (colorRelabelSetoid r b hr hb)`). -/
noncomputable def canonicalAdmissibleGridEquivQuotient (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    Quotient (colorRelabelSetoid r b hr hb) ≃ CanonicalAdmissibleGrid r b hr hb where
  toFun := Quotient.lift AdmissiblePlaGrid.toCanonical
    (fun x y ⟨σB, σR, h⟩ ↦ toCanonical_eq_of_relabel σB σR x y h)
  invFun g := Quotient.mk (colorRelabelSetoid r b hr hb) ⟨g.O, g.hAdm, g.hExt⟩
  left_inv q := Quotient.inductionOn q fun x ↦ Quotient.sound
    ⟨(blueRowPerm x.hAdm.isUSO).symm, (redColPerm x.hAdm.isUSO).symm, by
      change x.O = relabelPlaGrid r b hr hb (blueRowPerm x.hAdm.isUSO).symm
        (redColPerm x.hAdm.isUSO).symm
        (relabelPlaGrid r b hr hb (blueRowPerm x.hAdm.isUSO) (redColPerm x.hAdm.isUSO) x.O)
      rw [relabelPlaGrid_comp, Equiv.symm_trans_self, Equiv.symm_trans_self,
        relabelPlaGrid_refl x.O x.hExt]⟩
  right_inv g := CanonicalAdmissibleGrid.ext_O <| by
    have hB : blueRowPerm g.hAdm.isUSO = Equiv.refl (Fin b) := by
      ext i; have := g.hBlue i.1 i.2
      have h1 := blueRowPerm_add g.hAdm.isUSO i; dsimp; omega
    have hR : redColPerm g.hAdm.isUSO = Equiv.refl (Fin r) := by
      ext j; have := g.hRed j.1 j.2
      have h1 := redColPerm_add g.hAdm.isUSO j; dsimp; omega
    change relabelPlaGrid r b hr hb (blueRowPerm g.hAdm.isUSO) (redColPerm g.hAdm.isUSO) g.O = g.O
    rw [hB, hR, relabelPlaGrid_refl g.O g.hExt]

/-- A linear extension of the blue curve poset `BluePoset g.hAdm` via `Equiv.IsLinearExtension`. -/
abbrev BluePosetLinExt {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (g : CanonicalAdmissibleGrid r b hr hb) : Type :=
  {eB : Fin #((stdPlaSubgrid r b hr hb).blocks 0) ≃ Fin #((stdPlaSubgrid r b hr hb).blocks 0) //
    @Equiv.IsLinearExtension _ _ instLEFin (BluePoset g.hAdm).toLE eB}

/-- A linear extension of the red curve poset `RedPoset g.hAdm` via `Equiv.IsLinearExtension`. -/
abbrev RedPosetLinExt {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    (g : CanonicalAdmissibleGrid r b hr hb) : Type :=
  {eR : Fin #((stdPlaSubgrid r b hr hb).blocks 1) ≃ Fin #((stdPlaSubgrid r b hr hb).blocks 1) //
    @Equiv.IsLinearExtension _ _ instLEFin (RedPoset g.hAdm).toLE eR}

private lemma sigma_linExt_ext {r b : ℕ} {hr : 1 ≤ r} {hb : 1 ≤ b}
    {g₁ g₂ : CanonicalAdmissibleGrid r b hr hb}
    {p₁ : BluePosetLinExt g₁ × RedPosetLinExt g₁}
    {p₂ : BluePosetLinExt g₂ × RedPosetLinExt g₂}
    (hg : g₁ = g₂) (hB : p₁.1.1 = p₂.1.1) (hR : p₁.2.1 = p₂.2.1) :
    (⟨g₁, p₁⟩ : Σ g : CanonicalAdmissibleGrid r b hr hb,
      BluePosetLinExt g × RedPosetLinExt g) = ⟨g₂, p₂⟩ := by
  subst hg
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hB) (Subtype.ext hR)))

/-- Explicit fiber factorization of `ValidPlaGrid r b hr hb` into a canonical admissible
$(b, r)$-grid orientation paired with linear extensions of `BluePoset` and `RedPoset`
(Theorem 2, Section 2.2, lines 184–195). -/
noncomputable def validPlaGridEquivSigma (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    ValidPlaGrid r b hr hb ≃
      Σ g : CanonicalAdmissibleGrid r b hr hb, BluePosetLinExt g × RedPosetLinExt g :=
  let c0 : Fin #((stdPlaSubgrid r b hr hb).blocks 0) ≃ Fin b :=
    finCongr (card_stdPlaSubgrid_zero r b hr hb)
  let c1 : Fin #((stdPlaSubgrid r b hr hb).blocks 1) ≃ Fin r :=
    finCongr (card_stdPlaSubgrid_one r b hr hb)
  { toFun := fun x ↦
      let g := AdmissiblePlaGrid.toCanonical ⟨x.O, x.hAdm, x.hExt⟩
      let σB := blueRowPerm x.hAdm.isUSO
      let σR := redColPerm x.hAdm.isUSO
      let eB := (c0.trans σB.symm).trans c0.symm
      let eR := (c1.trans σR.symm).trans c1.symm
      have hprec := prec_relabelPlaGrid σB σR x.hAdm.isUSO
      have heB : @Equiv.IsLinearExtension _ _ instLEFin (BluePoset g.hAdm).toLE eB := by
        rw [← isLinearExtensionOf_bluePrec_iff g.hAdm (r + 1) eB]
        have hfun : (fun i : Fin #((stdPlaSubgrid r b hr hb).blocks 0) ↦ (eB.symm i).1 + (r + 1)) =
            fun i ↦ blueRowOf x.O (stdPlaSubgrid r b hr hb) (c0 i).1 := by
          ext i
          have h1 : (eB.symm i).1 = (σB (c0 i)).1 := by
            simp only [eB, Equiv.symm_trans_apply, Equiv.symm_symm]; rfl
          have h2 := blueRowPerm_add x.hAdm.isUSO (c0 i)
          rw [h1]; dsimp only [σB]; omega
        rw [hfun]
        change IsLinearExtensionOf (bluePrec (relabelPlaGrid r b hr hb σB σR x.O) _) _
        rw [hprec.1]
        exact ⟨fun i₁ i₂ h ↦ c0.injective (x.hLinB.1 h),
          fun i₁ i₂ h ↦ x.hLinB.2 (c0 i₁) (c0 i₂) h⟩
      have heR : @Equiv.IsLinearExtension _ _ instLEFin (RedPoset g.hAdm).toLE eR := by
        rw [← isLinearExtensionOf_redPrec_iff g.hAdm 1 eR]
        have hfun : (fun j : Fin #((stdPlaSubgrid r b hr hb).blocks 1) ↦ (eR.symm j).1 + 1) =
            fun j ↦ redColOf x.O (stdPlaSubgrid r b hr hb) (c1 j).1 := by
          ext j
          have h1 : (eR.symm j).1 = (σR (c1 j)).1 := by
            simp only [eR, Equiv.symm_trans_apply, Equiv.symm_symm]; rfl
          have h2 := redColPerm_add x.hAdm.isUSO (c1 j)
          rw [h1]; dsimp only [σR]; omega
        rw [hfun]
        change IsLinearExtensionOf (redPrec (relabelPlaGrid r b hr hb σB σR x.O) _) _
        rw [hprec.2]
        exact ⟨fun j₁ j₂ h ↦ c1.injective (x.hLinR.1 h),
          fun j₁ j₂ h ↦ x.hLinR.2 (c1 j₁) (c1 j₂) h⟩
      ⟨g, ⟨eB, heB⟩, ⟨eR, heR⟩⟩
    invFun := fun ⟨g, ⟨eB, heB⟩, ⟨eR, heR⟩⟩ ↦
      let τB : Equiv.Perm (Fin b) := (c0.symm.trans eB).trans c0
      let τR : Equiv.Perm (Fin r) := (c1.symm.trans eR).trans c1
      let O' := relabelPlaGrid r b hr hb τB τR g.O
      have hAdm' : IsAdmissibleUSO O' (stdPlaSubgrid r b hr hb) :=
        (relabelPlaGridIso τB τR g.O).isAdmissibleUSO_iff.mpr g.hAdm
      have hprec := prec_relabelPlaGrid τB τR g.hAdm.isUSO
      have hLinB' : IsLinearExtensionOf (bluePrec O' (stdPlaSubgrid r b hr hb))
          (fun i : Fin b ↦ blueRowOf O' (stdPlaSubgrid r b hr hb) i.1) := by
        have hlin := (isLinearExtensionOf_bluePrec_iff g.hAdm (r + 1) eB).mpr heB
        have hfun : (fun i : Fin b ↦ blueRowOf O' (stdPlaSubgrid r b hr hb) i.1) =
            fun i ↦ (eB.symm (c0.symm i)).1 + (r + 1) := by
          ext i
          rw [blueRowOf_relabelPlaGrid τB τR g.hAdm.isUSO i.2, g.hBlue i.1 i.2,
            permToNatEquiv_symm_apply_add (r + 1) b τB i]
          have h1 : (τB.symm i).1 = (eB.symm (c0.symm i)).1 := by
            simp only [τB, Equiv.symm_trans_apply, Equiv.symm_symm]; rfl
          rw [h1]; omega
        rw [hfun]; change IsLinearExtensionOf (bluePrec _ _) _
        rw [hprec.1]
        exact ⟨fun i₁ i₂ h ↦ c0.symm.injective (hlin.1 h),
          fun i₁ i₂ h ↦ hlin.2 (c0.symm i₁) (c0.symm i₂) h⟩
      have hLinR' : IsLinearExtensionOf (redPrec O' (stdPlaSubgrid r b hr hb))
          (fun j : Fin r ↦ redColOf O' (stdPlaSubgrid r b hr hb) j.1) := by
        have hlin := (isLinearExtensionOf_redPrec_iff g.hAdm 1 eR).mpr heR
        have hfun : (fun j : Fin r ↦ redColOf O' (stdPlaSubgrid r b hr hb) j.1) =
            fun j ↦ (eR.symm (c1.symm j)).1 + 1 := by
          ext j
          rw [redColOf_relabelPlaGrid τB τR g.hAdm.isUSO j.2, g.hRed j.1 j.2,
            show j.1 + 1 = 1 + j.1 by omega, permToNatEquiv_symm_apply_add 1 r τR j]
          have h1 : (τR.symm j).1 = (eR.symm (c1.symm j)).1 := by
            simp only [τR, Equiv.symm_trans_apply, Equiv.symm_symm]; rfl
          rw [h1]; omega
        rw [hfun]; change IsLinearExtensionOf (redPrec _ _) _
        rw [hprec.2]
        exact ⟨fun j₁ j₂ h ↦ c1.symm.injective (hlin.1 h),
          fun j₁ j₂ h ↦ hlin.2 (c1.symm j₁) (c1.symm j₂) h⟩
      ⟨O', hAdm', hLinB', hLinR', fun _ _ h ↦ restrictToStdPla_arc_ext_iff _ h⟩
    left_inv := fun x ↦ ValidPlaGrid.ext_O <| by
      have hτB :
          (c0.symm.trans ((c0.trans (blueRowPerm x.hAdm.isUSO).symm).trans c0.symm)).trans c0 =
            (blueRowPerm x.hAdm.isUSO).symm :=
        Equiv.ext fun i ↦ by simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      have hτR :
          (c1.symm.trans ((c1.trans (redColPerm x.hAdm.isUSO).symm).trans c1.symm)).trans c1 =
            (redColPerm x.hAdm.isUSO).symm :=
        Equiv.ext fun j ↦ by simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      change relabelPlaGrid r b hr hb _ _
        (relabelPlaGrid r b hr hb (blueRowPerm x.hAdm.isUSO) (redColPerm x.hAdm.isUSO) x.O) = x.O
      rw [hτB, hτR, relabelPlaGrid_comp, Equiv.symm_trans_self, Equiv.symm_trans_self,
        relabelPlaGrid_refl x.O x.hExt]
    right_inv := fun ⟨g, ⟨eB, heB⟩, ⟨eR, heR⟩⟩ ↦ by
      let τB : Equiv.Perm (Fin b) := (c0.symm.trans eB).trans c0
      let τR : Equiv.Perm (Fin r) := (c1.symm.trans eR).trans c1
      let O' := relabelPlaGrid r b hr hb τB τR g.O
      have hAdm' : IsAdmissibleUSO O' (stdPlaSubgrid r b hr hb) :=
        (relabelPlaGridIso τB τR g.O).isAdmissibleUSO_iff.mpr g.hAdm
      have hpermB : blueRowPerm hAdm'.isUSO = τB.symm := by
        ext i
        have h1 := blueRowPerm_add hAdm'.isUSO i
        rw [blueRowOf_relabelPlaGrid τB τR g.hAdm.isUSO i.2, g.hBlue i.1 i.2,
          permToNatEquiv_symm_apply_add (r + 1) b τB i] at h1
        omega
      have hpermR : redColPerm hAdm'.isUSO = τR.symm := by
        ext j
        have h1 := redColPerm_add hAdm'.isUSO j
        rw [redColOf_relabelPlaGrid τB τR g.hAdm.isUSO j.2, g.hRed j.1 j.2,
          show j.1 + 1 = 1 + j.1 by omega, permToNatEquiv_symm_apply_add 1 r τR j] at h1
        omega
      have hg_eq : AdmissiblePlaGrid.toCanonical ⟨O', hAdm', fun _ _ h ↦
          restrictToStdPla_arc_ext_iff _ h⟩ = g :=
        CanonicalAdmissibleGrid.ext_O <| by
          change relabelPlaGrid r b hr hb (blueRowPerm hAdm'.isUSO) (redColPerm hAdm'.isUSO) O' =
            g.O
          rw [hpermB, hpermR, relabelPlaGrid_comp, Equiv.symm_trans_self, Equiv.symm_trans_self,
            relabelPlaGrid_refl g.O g.hExt]
      have heB_eq : (c0.trans (blueRowPerm hAdm'.isUSO).symm).trans c0.symm = eB := by
        rw [hpermB]
        exact Equiv.ext fun i ↦ by
          simp only [τB, Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_apply_apply]
      have heR_eq : (c1.trans (redColPerm hAdm'.isUSO).symm).trans c1.symm = eR := by
        rw [hpermR]
        exact Equiv.ext fun j ↦ by
          simp only [τR, Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact sigma_linExt_ext hg_eq heB_eq heR_eq }

/-- **Theorem 2** (`\label{thm:felsner_gaertner_tschirschnitz_bij}`, Section 2.2, lines 184–195):
Explicit bijection between block-colored pseudoline arrangements of $r$ red and $b$ blue
pseudolines (modulo monochromatic triangle flips) and canonical admissible $(b, r)$-grid
orientations (`CanonicalAdmissibleGrid`, equivalent to admissible orientations modulo
color-preserving row/column relabeling via `canonicalAdmissibleGridEquivQuotient`) paired with
linear extensions (`Equiv.IsLinearExtension`) of $(\mathcal{B}, \prec_{\mathcal{B}})$ and
$(\mathcal{R}, \prec_{\mathcal{R}})$. -/
noncomputable def felsnerGaertnerTschirschnitzSigmaEquiv (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    Quotient (monochromaticFlipSetoid r b) ≃
      Σ g : CanonicalAdmissibleGrid r b hr hb, BluePosetLinExt g × RedPosetLinExt g :=
  (felsnerGaertnerTschirschnitzEquiv r b hr hb).trans (validPlaGridEquivSigma r b hr hb)

end Papers.arxiv_2604_04097
