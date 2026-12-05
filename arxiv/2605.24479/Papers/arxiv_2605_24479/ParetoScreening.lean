/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2605_24479.Defs
public import Papers.arxiv_2605_24479.RankOneSpectral
public import Papers.arxiv_2605_24479.ResistanceKirchhoff

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Two-Objective Pareto Fronts, Sorted Scan, RBAPS/AW-RBAPS Screening, and Pareto Metrics

Formalization of Sections 5 and 6 of Jiarong Deng, Liu Chang, and Quanshun Yang, *Single-Chord
Augmentation of Weighted Cycles for Algebraic Connectivity and Network Coherence* under standard
Lean axioms (`Manuscript_0521.tex` §5 L882--996 and §6
L1012--1137, L1328--1355):
- **§5 Pareto front & `Multiobjective` bridge**: `ParetoDominates`, `paretoEfficientChords`,
  `coe_paretoEfficientChords_eq_paretoSet`, `exists_paretoEfficient_ge`,
  `joint_chord_budget_saturation`, `normParetoFront`, `coe_normParetoFront_eq_neg_paretoFront`.
- **§5 Coherence scoring, sorted scan & knee chord**: `chordResScore`, `chordSqResScore`,
  `kirchhoffGain_eq_fast_score`, `kirchhoffGain_eq_fast_spectral`, `strictRecordScan`,
  `tieRecordScan`, `mem_tieRecordScan_iff`, `normParetoFront_eq_strictRecordScan`,
  `uniformCycle4_pareto_tie_witness`, `kneeDist`, `exists_pareto_knee_chord`.
- **§6 Screening objectives, RBAPS/AW-RBAPS, Fiedler baseline & metrics**: `lowFreqMatrix`,
  `lowFreqDeltaGain`, `normLowFreqGain`, `lowFreqDeltaGain_nonneg`, `firstHalfIndex`,
  `rbapsCandidates`, `awRbapsCandidates`, `card_rbapsCandidates_le`,
  `abs_cycleResDist_firstHalfIndex_sub_half_le`, `mem_awRbapsCandidates_of_nearAntipodal`,
  `fiedlerBaselineSet`, `paretoCoverage`, `paretoAdditiveEps`, `dominatedHypervolume`,
  `paretoHypervolumeRatio`.
-/

public section

open ElectricalNetwork
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2605_24479

/-! ### 1. Finite Two-Objective Pareto Formulation and `Multiobjective` Bridge -/

section ParetoFormulation
variable {n : ℕ}

/-- Strict Pareto dominance between candidate chords under `(ℐ_e, Δ_e)`. -/
def ParetoDominates (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  kirchhoffGainSym2 L wHat e₂ ≤ kirchhoffGainSym2 L wHat e₁ ∧
    deltaGainSym2 L wHat e₂ ≤ deltaGainSym2 L wHat e₁ ∧
    (kirchhoffGainSym2 L wHat e₂ < kirchhoffGainSym2 L wHat e₁ ∨
      deltaGainSym2 L wHat e₂ < deltaGainSym2 L wHat e₁)
theorem paretoDominates_def (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) (e₁ e₂ : Sym2 (Fin n)) :
    ParetoDominates L wHat e₁ e₂ = (kirchhoffGainSym2 L wHat e₂ ≤ kirchhoffGainSym2 L wHat e₁ ∧
      deltaGainSym2 L wHat e₂ ≤ deltaGainSym2 L wHat e₁ ∧
      (kirchhoffGainSym2 L wHat e₂ < kirchhoffGainSym2 L wHat e₁ ∨
        deltaGainSym2 L wHat e₂ < deltaGainSym2 L wHat e₁)) := by rfl
@[simp, grind =] theorem paretoDominates_iff {L : Matrix (Fin n) (Fin n) ℝ} {wHat : ℝ}
    {e₁ e₂ : Sym2 (Fin n)} : ParetoDominates L wHat e₁ e₂ ↔
      kirchhoffGainSym2 L wHat e₂ ≤ kirchhoffGainSym2 L wHat e₁ ∧
        deltaGainSym2 L wHat e₂ ≤ deltaGainSym2 L wHat e₁ ∧
        (kirchhoffGainSym2 L wHat e₂ < kirchhoffGainSym2 L wHat e₁ ∨
          deltaGainSym2 L wHat e₂ < deltaGainSym2 L wHat e₁) := by rfl
/-- Irreflexivity of `ParetoDominates`. -/
theorem paretoDominates_irrefl (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) (e : Sym2 (Fin n)) :
    ¬ ParetoDominates L wHat e e := by
  rw [paretoDominates_iff]; rintro ⟨_, _, h | h⟩ <;> exact lt_irrefl _ h
/-- Transitivity of `ParetoDominates`. -/
theorem ParetoDominates.trans {L : Matrix (Fin n) (Fin n) ℝ} {wHat : ℝ} {e₁ e₂ e₃ : Sym2 (Fin n)}
    (h₁₂ : ParetoDominates L wHat e₁ e₂) (h₂₃ : ParetoDominates L wHat e₂ e₃) :
    ParetoDominates L wHat e₁ e₃ := by
  rw [paretoDominates_iff] at h₁₂ h₂₃ ⊢
  exact ⟨h₂₃.1.trans h₁₂.1, h₂₃.2.1.trans h₁₂.2.1,
    h₁₂.2.2.imp (lt_of_le_of_lt h₂₃.1) (lt_of_le_of_lt h₂₃.2.1)⟩
/-- Equivalence between `ParetoDominates` and `<` on negated objectives `![-ℐ_e, -Δ_e]`. -/
theorem paretoDominates_iff_neg_lt (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (e₁ e₂ : Sym2 (Fin n)) : ParetoDominates L wHat e₁ e₂ ↔
      (![-kirchhoffGainSym2 L wHat e₁, -deltaGainSym2 L wHat e₁] : Fin 2 → ℝ) <
        ![-kirchhoffGainSym2 L wHat e₂, -deltaGainSym2 L wHat e₂] := by
  rw [paretoDominates_iff, Pi.lt_def, Pi.le_def, Fin.forall_fin_two, Fin.exists_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_le_neg_iff,
    neg_lt_neg_iff]; tauto

/-- Pareto-efficient chord set `ℰ_P(Q)` of a finite candidate set `Q`. -/
noncomputable def paretoEfficientChords (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  let _ := Classical.decPred fun e : Sym2 (Fin n) ↦ ¬ ∃ e' ∈ Q, ParetoDominates L wHat e' e
  Q.filter fun e ↦ ¬ ∃ e' ∈ Q, ParetoDominates L wHat e' e
theorem paretoEfficientChords_def (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : paretoEfficientChords L wHat Q =
      let _ := Classical.decPred fun e : Sym2 (Fin n) ↦ ¬ ∃ e' ∈ Q, ParetoDominates L wHat e' e
      Q.filter fun e ↦ ¬ ∃ e' ∈ Q, ParetoDominates L wHat e' e := by rfl
@[simp, grind =] theorem mem_paretoEfficientChords_iff {L : Matrix (Fin n) (Fin n) ℝ} {wHat : ℝ}
    {Q : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} :
    e ∈ paretoEfficientChords L wHat Q ↔ e ∈ Q ∧ ¬ ∃ e' ∈ Q, ParetoDominates L wHat e' e := by
  classical simp [paretoEfficientChords_def]
/-- Inclusion `paretoEfficientChords L wHat Q ⊆ Q`. -/
theorem paretoEfficientChords_subset (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : paretoEfficientChords L wHat Q ⊆ Q := fun _ h ↦
  (mem_paretoEfficientChords_iff.mp h).1
/-- Membership equivalence with `Multiobjective.IsEfficient` for `e ↦ ![-ℐ_e, -Δ_e]`. -/
theorem mem_paretoEfficientChords_iff_isEfficient (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : e ∈ paretoEfficientChords L wHat Q ↔
      Multiobjective.IsEfficient (Q : Set (Sym2 (Fin n)))
        (fun e' ↦ ![-kirchhoffGainSym2 L wHat e', -deltaGainSym2 L wHat e']) e := by
  rw [mem_paretoEfficientChords_iff, Multiobjective.isEfficient_iff]
  simp only [Finset.mem_coe, ← paretoDominates_iff_neg_lt, not_exists, not_and]
/-- Set-coercion bridge identifying `paretoEfficientChords` with `Multiobjective.paretoSet`. -/
theorem coe_paretoEfficientChords_eq_paretoSet (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : (paretoEfficientChords L wHat Q : Set (Sym2 (Fin n))) =
      Multiobjective.paretoSet (Q : Set (Sym2 (Fin n)))
        (fun e ↦ ![-kirchhoffGainSym2 L wHat e, -deltaGainSym2 L wHat e]) := by
  ext e
  rw [Finset.mem_coe, Multiobjective.mem_paretoSet_iff, mem_paretoEfficientChords_iff_isEfficient]

/-- Finite domination closure: every `e ∈ Q` is equal to or dominated by an efficient chord. -/
theorem exists_paretoEfficient_ge (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    {Q : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∈ Q) :
    ∃ eStar ∈ paretoEfficientChords L wHat Q, (eStar = e ∨ ParetoDominates L wHat eStar e) ∧
      kirchhoffGainSym2 L wHat e ≤ kirchhoffGainSym2 L wHat eStar ∧
      deltaGainSym2 L wHat e ≤ deltaGainSym2 L wHat eStar := by
  classical
  obtain ⟨eStar, heStarS, hmax⟩ := Finset.exists_max_image
    (Q.filter fun e' ↦ e' = e ∨ ParetoDominates L wHat e' e)
    (fun e' ↦ kirchhoffGainSym2 L wHat e' + deltaGainSym2 L wHat e')
    ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩⟩
  obtain ⟨heStarQ, hdom⟩ := Finset.mem_filter.mp heStarS
  refine ⟨eStar, mem_paretoEfficientChords_iff.mpr ⟨heStarQ, ?_⟩, hdom,
    hdom.elim (fun h ↦ ⟨h ▸ le_rfl, h ▸ le_rfl⟩) fun hd ↦ ⟨hd.1, hd.2.1⟩⟩
  rintro ⟨e', he'Q, hdom'⟩
  have hle := hmax e' (Finset.mem_filter.mpr ⟨he'Q, Or.inr <|
    hdom.elim (fun h ↦ h ▸ hdom') fun hd ↦ hdom'.trans hd⟩)
  rw [paretoDominates_iff] at hdom'
  rcases hdom'.2.2 with hlt | hlt <;> linarith [hdom'.1, hdom'.2.1]
/-- Nonemptiness of `paretoEfficientChords L wHat Q` for nonempty finite `Q`. -/
theorem paretoEfficientChords_nonempty (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    {Q : Finset (Sym2 (Fin n))} (hQ : Q.Nonempty) : (paretoEfficientChords L wHat Q).Nonempty := by
  obtain ⟨_, he⟩ := hQ; obtain ⟨eStar, heStar, -⟩ := exists_paretoEfficient_ge L wHat he
  exact ⟨eStar, heStar⟩
/-- Joint `(e, w)` budget saturation: `(e, wHat)` strictly dominates `(e, w)` for `0 ≤ w < wHat`. -/
theorem joint_chord_budget_saturation {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {e : Sym2 (Fin n)} (he : e ∈ admissibleChords n) {w wHat : ℝ} (hw : 0 ≤ w) (hw_lt : w < wHat) :
    kirchhoffGainSym2 N.laplacianMatrix w e < kirchhoffGainSym2 N.laplacianMatrix wHat e ∧
      deltaGainSym2 N.laplacianMatrix w e ≤ deltaGainSym2 N.laplacianMatrix wHat e := by
  induction e using Sym2.ind with | _ p q =>
  exact ⟨strictMonoOn_kirchhoffGain hconn (mem_admissibleChords_mk_iff.mp he).1 hw
    (hw.trans hw_lt.le) hw_lt, (chord_budget_saturation hconn p q hw hw_lt.le).2.1⟩

/-- Global algebraic-connectivity normalizer `Δ⋆ = max_{e ∈ ℰ_ch} Δ_e`. -/
noncomputable def globalMaxDelta (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) : ℝ :=
  (admissibleChords n).sup' (admissibleChords_nonempty hn) (deltaGainSym2 L wHat)
theorem globalMaxDelta_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    globalMaxDelta hn L wHat =
      (admissibleChords n).sup' (admissibleChords_nonempty hn) (deltaGainSym2 L wHat) := by rfl
/-- Nonnegativity `0 ≤ globalMaxDelta hn L wHat` for Hermitian `L` and `0 ≤ wHat`. -/
theorem globalMaxDelta_nonneg (hn : 4 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    {wHat : ℝ} (hw : 0 ≤ wHat) : 0 ≤ globalMaxDelta hn L wHat := by
  rw [globalMaxDelta_def]; obtain ⟨e, he⟩ := admissibleChords_nonempty hn
  refine le_trans ?_ (Finset.le_sup' (deltaGainSym2 L wHat) he)
  induction e using Sym2.ind with | _ p q =>
  simpa [deltaGain_def] using sub_nonneg.mpr (algConn_chordLaplacian_mono hL p q hw)
/-- Global Kirchhoff-gain normalizer `ℐ⋆ = max_{e ∈ ℰ_ch} ℐ_e`. -/
noncomputable def globalMaxKirchhoff (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) : ℝ :=
  (admissibleChords n).sup' (admissibleChords_nonempty hn) (kirchhoffGainSym2 L wHat)
theorem globalMaxKirchhoff_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    globalMaxKirchhoff hn L wHat =
      (admissibleChords n).sup' (admissibleChords_nonempty hn) (kirchhoffGainSym2 L wHat) := by rfl
/-- Nonnegativity `0 ≤ globalMaxKirchhoff` on a connected network with `0 ≤ wHat`. -/
theorem globalMaxKirchhoff_nonneg (hn : 4 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {wHat : ℝ} (hw : 0 ≤ wHat) : 0 ≤ globalMaxKirchhoff hn N.laplacianMatrix wHat := by
  rw [globalMaxKirchhoff_def]; obtain ⟨e, he⟩ := admissibleChords_nonempty hn
  refine le_trans ?_ (Finset.le_sup' (kirchhoffGainSym2 N.laplacianMatrix wHat) he)
  induction e using Sym2.ind with | _ p q =>
  simpa using kirchhoffGain_mono_weight hconn p q le_rfl hw

/-- Normalized algebraic-connectivity gain `Δ̄_e = Δ_e / Δ⋆`. -/
noncomputable def normDelta (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (e : Sym2 (Fin n)) : ℝ := deltaGainSym2 L wHat e / globalMaxDelta hn L wHat
theorem normDelta_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    normDelta hn L wHat = fun e ↦ deltaGainSym2 L wHat e / globalMaxDelta hn L wHat := by rfl
@[simp, grind =] theorem normDelta_apply (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (e : Sym2 (Fin n)) :
    normDelta hn L wHat e = deltaGainSym2 L wHat e / globalMaxDelta hn L wHat := by rfl
/-- Normalized Kirchhoff gain `ℐ̄_e = ℐ_e / ℐ⋆`. -/
noncomputable def normKirchhoff (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (e : Sym2 (Fin n)) : ℝ := kirchhoffGainSym2 L wHat e / globalMaxKirchhoff hn L wHat
theorem normKirchhoff_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    normKirchhoff hn L wHat =
      fun e ↦ kirchhoffGainSym2 L wHat e / globalMaxKirchhoff hn L wHat := by rfl
@[simp, grind =] theorem normKirchhoff_apply (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (e : Sym2 (Fin n)) :
    normKirchhoff hn L wHat e = kirchhoffGainSym2 L wHat e / globalMaxKirchhoff hn L wHat := by rfl
/-- Normalized Pareto front `ℱ_P(Q)` in the `(ℐ̄_e, Δ̄_e)` objective plane. -/
noncomputable def normParetoFront (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : Finset (ℝ × ℝ) :=
  let _ := Classical.decEq (ℝ × ℝ)
  (paretoEfficientChords L wHat Q).image fun e ↦ (normKirchhoff hn L wHat e, normDelta hn L wHat e)
theorem normParetoFront_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : normParetoFront hn L wHat Q =
      let _ := Classical.decEq (ℝ × ℝ)
      (paretoEfficientChords L wHat Q).image fun e ↦
        (normKirchhoff hn L wHat e, normDelta hn L wHat e) := by rfl
@[simp, grind =] theorem mem_normParetoFront_iff {hn : 4 ≤ n} {L : Matrix (Fin n) (Fin n) ℝ}
    {wHat : ℝ} {Q : Finset (Sym2 (Fin n))} {pt : ℝ × ℝ} : pt ∈ normParetoFront hn L wHat Q ↔
      ∃ e ∈ paretoEfficientChords L wHat Q,
        (normKirchhoff hn L wHat e, normDelta hn L wHat e) = pt := by
  classical simp [normParetoFront_def]
/-- Bridge identifying `normParetoFront` with the negated image of `Multiobjective.paretoFront`. -/
theorem coe_normParetoFront_eq_neg_paretoFront (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ)
    (wHat : ℝ) (Q : Finset (Sym2 (Fin n))) (hD : 0 < globalMaxDelta hn L wHat)
    (hK : 0 < globalMaxKirchhoff hn L wHat) : (normParetoFront hn L wHat Q : Set (ℝ × ℝ)) =
      (fun y : Fin 2 → ℝ ↦ (-y 0, -y 1)) '' Multiobjective.paretoFront (Q : Set (Sym2 (Fin n)))
        (fun e ↦ ![-normKirchhoff hn L wHat e, -normDelta hn L wHat e]) := by
  have hlt_eq : ∀ e₁ e₂ : Sym2 (Fin n),
      ((![-normKirchhoff hn L wHat e₁, -normDelta hn L wHat e₁] : Fin 2 → ℝ) <
          ![-normKirchhoff hn L wHat e₂, -normDelta hn L wHat e₂]) ↔
        ParetoDominates L wHat e₁ e₂ := fun e₁ e₂ ↦ by
    rw [paretoDominates_iff, Pi.lt_def, Pi.le_def, Fin.forall_fin_two, Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_le_neg_iff,
      neg_lt_neg_iff, normKirchhoff_apply, normDelta_apply, div_le_div_iff_of_pos_right hK,
      div_le_div_iff_of_pos_right hD, div_lt_div_iff_of_pos_right hK,
      div_lt_div_iff_of_pos_right hD]; tauto
  ext ⟨x, y⟩
  simp only [Finset.mem_coe, mem_normParetoFront_iff, Set.mem_image,
    Multiobjective.mem_paretoFront_iff, Multiobjective.isEfficient_iff, Finset.mem_coe, hlt_eq,
    mem_paretoEfficientChords_iff, not_exists, not_and]
  exact ⟨fun ⟨e, h, hxy⟩ ↦ ⟨![-normKirchhoff hn L wHat e, -normDelta hn L wHat e], ⟨e, h, rfl⟩,
      by simpa using hxy⟩, fun ⟨_, ⟨e, h, rfl⟩, hxy⟩ ↦ ⟨e, h, by simpa using hxy⟩⟩

end ParetoFormulation

/-! ### 2. Efficient Coherence Scoring -/

section CoherenceScoring
variable {n : ℕ}

/-- Endpoint resistance score `R_e = b_eᵀ L⁺ b_e`. -/
noncomputable def chordResScore (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) : ℝ :=
  unitDemand p q ⬝ᵥ (L.hermitianPseudoInverse *ᵥ unitDemand p q)
theorem chordResScore_def (L : Matrix (Fin n) (Fin n) ℝ) : chordResScore L =
    fun p q ↦ unitDemand p q ⬝ᵥ (L.hermitianPseudoInverse *ᵥ unitDemand p q) := by rfl
@[simp, grind =] theorem chordResScore_apply (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    chordResScore L p q = unitDemand p q ⬝ᵥ (L.hermitianPseudoInverse *ᵥ unitDemand p q) := by rfl
/-- `chordResScore` coincides with `effRes`. -/
theorem chordResScore_eq_effRes (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    chordResScore L p q = effRes L p q := by rw [chordResScore_apply, effRes_def]
/-- Squared-pseudoinverse endpoint score `Q_e = b_eᵀ (L⁺)² b_e`. -/
noncomputable def chordSqResScore (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) : ℝ :=
  unitDemand p q ⬝ᵥ ((L.hermitianPseudoInverse ^ 2) *ᵥ unitDemand p q)
theorem chordSqResScore_def (L : Matrix (Fin n) (Fin n) ℝ) : chordSqResScore L =
    fun p q ↦ unitDemand p q ⬝ᵥ ((L.hermitianPseudoInverse ^ 2) *ᵥ unitDemand p q) := by rfl
@[simp, grind =] theorem chordSqResScore_apply (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    chordSqResScore L p q =
      unitDemand p q ⬝ᵥ ((L.hermitianPseudoInverse ^ 2) *ᵥ unitDemand p q) := by rfl
/-- Fast coherence scoring identity `ℐ_e(wHat) = wHat * n * Q_e / (1 + wHat * R_e)`. -/
theorem kirchhoffGain_eq_fast_score {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {wHat : ℝ} (hw : 0 ≤ wHat) : kirchhoffGain N.laplacianMatrix p q wHat =
      wHat * (n : ℝ) * chordSqResScore N.laplacianMatrix p q /
        (1 + wHat * chordResScore N.laplacianMatrix p q) := by
  rw [chordSqResScore_apply, chordResScore_eq_effRes, kirchhoffGain_eq_fast hconn p q hw]

private lemma symm_dot_mulVec {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  have hT : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hT]

/-- Spectral expansion of `chordSqResScore N.laplacianMatrix p q` in `ascEigenvectorBasis`. -/
theorem chordSqResScore_eq_sum_eigenbasis (hn : 3 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) (p q : Fin n) :
    let u := fun k : Fin n ↦ (ascEigenvectorBasis N.isHermitian_laplacianMatrix k).ofLp
    chordSqResScore N.laplacianMatrix p q =
      ∑ k : Fin n with 1 ≤ k.val, (u k p - u k q) ^ 2 / (eigInc N.laplacianMatrix k.val) ^ 2 := by
  intro u
  set L := N.laplacianMatrix; set G := L.hermitianPseudoInverse
  set d := unitDemand p q; set φ := G *ᵥ d
  have hL := N.isHermitian_laplacianMatrix; have hG := Matrix.isHermitian_hermitianPseudoInverse L
  have hparseval : φ ⬝ᵥ φ = ∑ k : Fin n, (u k ⬝ᵥ φ) ^ 2 := by
    let b := ascEigenvectorBasis hL; let φLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 φ
    have hnrm : ‖φLp‖ ^ 2 = φ ⬝ᵥ φ := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [φLp, sq]
    rw [← hnrm, ← b.sum_sq_inner_right φLp]
    exact Finset.sum_congr rfl fun k _ ↦ by
      congr 1; rw [PiLp.inner_apply]; simp [b, u, φLp, dotProduct, mul_comm]
  have hLφ : L *ᵥ φ = d := by
    have hres := congrArg (· *ᵥ d) (N.hermitianRangeProj_laplacianMatrix_add_allOnes hconn)
    have hJd : allOnesMatrix (Fin n) *ᵥ d = 0 := funext fun i ↦ by
      rw [allOnesMatrix_mulVec, sum_unitDemand]; rfl
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, hJd, smul_zero, add_zero,
      Matrix.one_mulVec, Matrix.hermitianRangeProj_def, ← Matrix.mulVec_mulVec] using hres
  rw [chordSqResScore_apply, sq, ← Matrix.mulVec_mulVec, symm_dot_mulVec hG d φ, hparseval]
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert (⟨0, by omega⟩ : Fin n) (Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff]
    exact iff_of_true trivial (Nat.eq_zero_or_pos k.val)
  conv_lhs => rw [huniv, Finset.sum_insert (by simp)]
  have h0 : u ⟨0, by omega⟩ ⬝ᵥ φ = 0 := by
    have hLu0 : L *ᵥ u ⟨0, by omega⟩ = 0 := by
      rw [mulVec_ascEigenvectorBasis, eigInc_zero_of_mulVec_one (by omega)
        N.posSemidef_laplacianMatrix (N.laplacianMatrix_mulVec_const 1), zero_smul]
    have hcomm : L * G = G * L := (Matrix.isHermitian_mul_hermitianPseudoInverse L).eq.symm.trans <|
      by rw [Matrix.conjTranspose_mul, hG.eq, hL.eq]
    have hGLG : G * L * G = G := Matrix.hermitianPseudoInverse_mul_self_mul L
    have hGu0 : G *ᵥ u ⟨0, by omega⟩ = 0 := by
      rw [← hGLG, Matrix.mul_assoc, hcomm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLu0,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [symm_dot_mulVec hG _ d, hGu0, zero_dotProduct]
  rw [h0, sq (0 : ℝ), zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlam := eigInc_pos_of_connected hconn (Finset.mem_filter.mp hk).2 k.isLt
  have hpair : u k ⬝ᵥ d = eigInc L k.val * (u k ⬝ᵥ φ) := by
    rw [← hLφ, symm_dot_mulVec hL (u k) φ, mulVec_ascEigenvectorBasis hL k, smul_dotProduct,
      smul_eq_mul]
  rw [show u k ⬝ᵥ φ = (u k p - u k q) / eigInc L k.val by
    rw [← modalBeta_def u p q k, modalBeta_eq_dotProduct_unitDemand, hpair,
      mul_div_cancel_left₀ _ hlam.ne'], div_pow]
/-- Spectral fast Kirchhoff-gain formula on any connected resistor network (`3 ≤ n`, `0 ≤ wHat`). -/
theorem kirchhoffGain_eq_fast_spectral (hn : 3 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) (p q : Fin n) {wHat : ℝ} (hw : 0 ≤ wHat) :
    let L := N.laplacianMatrix
    let u := fun k : Fin n ↦ (ascEigenvectorBasis N.isHermitian_laplacianMatrix k).ofLp
    kirchhoffGain L p q wHat =
      (wHat * (n : ℝ) * ∑ k : Fin n with 1 ≤ k.val, (u k p - u k q) ^ 2 / (eigInc L k.val) ^ 2) /
        (1 + wHat * ∑ k : Fin n with 1 ≤ k.val, (u k p - u k q) ^ 2 / eigInc L k.val) := by
  intro L u
  have hR : chordResScore L p q =
      ∑ k : Fin n with 1 ≤ k.val, (u k p - u k q) ^ 2 / eigInc L k.val := by
    rw [chordResScore_eq_effRes, effRes_eq_sum_eigenbasis (by omega) hconn p q
      (dotProduct_ascEigenvectorBasis N.isHermitian_laplacianMatrix)
      (mulVec_ascEigenvectorBasis N.isHermitian_laplacianMatrix)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (u k ⬝ᵥ unitDemand p q) ^ 2 / eigInc L k.val = _
    rw [← modalBeta_eq_dotProduct_unitDemand u p q k, modalBeta_def]
  rw [kirchhoffGain_eq_fast_score hconn p q hw, chordSqResScore_eq_sum_eigenbasis hn hconn p q, hR]

end CoherenceScoring

/-! ### 3. Sorted Record-Scan Front Extraction, `C_4` Tie Witness, and Knee Chord -/

section SortedScanAndKnee
variable {n : ℕ}

/-- Lexicographic decreasing `(Δ_e, ℐ_e)` sort relation on candidate chords. -/
def ParetoSortRel (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) (a b : Sym2 (Fin n)) : Prop :=
  deltaGainSym2 L wHat b < deltaGainSym2 L wHat a ∨
    (deltaGainSym2 L wHat b = deltaGainSym2 L wHat a ∧
      kirchhoffGainSym2 L wHat b ≤ kirchhoffGainSym2 L wHat a)
theorem paretoSortRel_def (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) (a b : Sym2 (Fin n)) :
    ParetoSortRel L wHat a b = (deltaGainSym2 L wHat b < deltaGainSym2 L wHat a ∨
      (deltaGainSym2 L wHat b = deltaGainSym2 L wHat a ∧
        kirchhoffGainSym2 L wHat b ≤ kirchhoffGainSym2 L wHat a)) := by rfl
@[simp, grind =] theorem paretoSortRel_iff {L : Matrix (Fin n) (Fin n) ℝ} {wHat : ℝ}
    {a b : Sym2 (Fin n)} : ParetoSortRel L wHat a b ↔
      deltaGainSym2 L wHat b < deltaGainSym2 L wHat a ∨
        (deltaGainSym2 L wHat b = deltaGainSym2 L wHat a ∧
          kirchhoffGainSym2 L wHat b ≤ kirchhoffGainSym2 L wHat a) := by rfl

/-- Recursive worker for `strictRecordScan` tracking the active `ℐ_e` record. -/
noncomputable def strictRecordScanAux (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    Option ℝ → List (Sym2 (Fin n)) → List (Sym2 (Fin n))
  | _, [] => []
  | none, e :: es => e :: strictRecordScanAux L wHat (some (kirchhoffGainSym2 L wHat e)) es
  | some mI, e :: es =>
    let ie := kirchhoffGainSym2 L wHat e; let _ := Classical.dec (mI < ie)
    if mI < ie then e :: strictRecordScanAux L wHat (some ie) es
    else strictRecordScanAux L wHat (some mI) es
/-- Recursive worker for `tieRecordScan` tracking the active `(ℐ_e, Δ_e)` record. -/
noncomputable def tieRecordScanAux (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    Option (ℝ × ℝ) → List (Sym2 (Fin n)) → List (Sym2 (Fin n))
  | _, [] => []
  | none, e :: es =>
    e :: tieRecordScanAux L wHat (some (kirchhoffGainSym2 L wHat e, deltaGainSym2 L wHat e)) es
  | some (mI, mD), e :: es =>
    let ie := kirchhoffGainSym2 L wHat e; let de := deltaGainSym2 L wHat e
    let _ := Classical.dec (mI < ie); let _ := Classical.dec (ie = mI ∧ de = mD)
    if mI < ie then e :: tieRecordScanAux L wHat (some (ie, de)) es
    else if ie = mI ∧ de = mD then e :: tieRecordScanAux L wHat (some (mI, mD)) es
    else tieRecordScanAux L wHat (some (mI, mD)) es
/-- Decreasing-`(Δ_e, ℐ_e)` sorted scan retaining strict `ℐ_e` records. -/
noncomputable def strictRecordScan (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (l : List (Sym2 (Fin n))) : List (Sym2 (Fin n)) := strictRecordScanAux L wHat none l
theorem strictRecordScan_def (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) (l : List (Sym2 (Fin n))) :
    strictRecordScan L wHat l = strictRecordScanAux L wHat none l := by rfl
@[simp, grind =] theorem strictRecordScan_nil (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    strictRecordScan L wHat [] = [] := by rfl
/-- Decreasing-`(Δ_e, ℐ_e)` sorted scan retaining strict records and exact `(ℐ_e, Δ_e)` ties. -/
noncomputable def tieRecordScan (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (l : List (Sym2 (Fin n))) : List (Sym2 (Fin n)) := tieRecordScanAux L wHat none l
theorem tieRecordScan_def (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) (l : List (Sym2 (Fin n))) :
    tieRecordScan L wHat l = tieRecordScanAux L wHat none l := by rfl
@[simp, grind =] theorem tieRecordScan_nil (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    tieRecordScan L wHat [] = [] := by rfl

private lemma strictRecordScanAux_sublist (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (rec : Option (ℝ × ℝ)) (l : List (Sym2 (Fin n))) :
    List.Sublist (strictRecordScanAux L wHat (rec.map Prod.fst) l)
      (tieRecordScanAux L wHat rec l) := by
  induction l generalizing rec with
  | nil => exact List.Sublist.slnil
  | cons e es ih =>
    rcases rec with _ | ⟨mI, mD⟩
    · exact List.Sublist.cons_cons e (ih (some (_, _)))
    · simp only [Option.map_some, strictRecordScanAux, tieRecordScanAux]
      split_ifs <;> [exact List.Sublist.cons_cons e (ih (some (_, _)));
        exact List.Sublist.cons e (ih (some (mI, mD))); exact ih (some (mI, mD))]

private def ScanInvariant (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (pref strictPref : List (Sym2 (Fin n))) : Option (ℝ × ℝ) → Prop
  | none => pref = [] ∧ strictPref = []
  | some (mI, mD) =>
    (∃ r ∈ strictPref, r ∈ pref ∧ kirchhoffGainSym2 L wHat r = mI ∧
      deltaGainSym2 L wHat r = mD) ∧ (∀ a ∈ pref, kirchhoffGainSym2 L wHat a ≤ mI) ∧
      (∀ a ∈ pref, kirchhoffGainSym2 L wHat a = mI → deltaGainSym2 L wHat a ≤ mD)

private lemma mem_cons_iff_of_head {α : Type*} {e x : α} {out es : List α} (P : α → Prop)
    (he : P e) (hih : x ∈ out ↔ x ∈ es ∧ P x) : x ∈ e :: out ↔ x ∈ e :: es ∧ P x := by
  rw [List.mem_cons, List.mem_cons, hih]
  exact ⟨fun h ↦ h.elim (fun hxe ↦ ⟨Or.inl hxe, hxe ▸ he⟩) (fun ⟨hx, hp⟩ ↦ ⟨Or.inr hx, hp⟩),
    fun ⟨hx, hp⟩ ↦ hx.elim Or.inl fun hxe ↦ Or.inr ⟨hxe, hp⟩⟩

private lemma mem_skip_iff_of_head {α : Type*} {e x : α} {out es : List α} (P : α → Prop)
    (hne : ¬ P e) (hih : x ∈ out ↔ x ∈ es ∧ P x) : x ∈ out ↔ x ∈ e :: es ∧ P x := by
  rw [List.mem_cons, hih]
  exact ⟨fun ⟨hx, hp⟩ ↦ ⟨Or.inr hx, hp⟩,
    fun ⟨hx, hp⟩ ↦ hx.elim (fun hxe ↦ absurd (hxe ▸ hp) hne) fun hxe ↦ ⟨hxe, hp⟩⟩

private lemma scan_aux_correct (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (l pref strictPref : List (Sym2 (Fin n))) (rec : Option (ℝ × ℝ))
    (hinv : ScanInvariant L wHat pref strictPref rec)
    (hsort : (pref ++ l).Pairwise (ParetoSortRel L wHat)) :
    (∀ x, x ∈ tieRecordScanAux L wHat rec l ↔
      x ∈ l ∧ ∀ a ∈ pref ++ l, ¬ ParetoDominates L wHat a x) ∧
    (∀ x ∈ tieRecordScanAux L wHat rec l,
      ∃ r ∈ strictPref ++ strictRecordScanAux L wHat (rec.map Prod.fst) l,
        kirchhoffGainSym2 L wHat r = kirchhoffGainSym2 L wHat x ∧
          deltaGainSym2 L wHat r = deltaGainSym2 L wHat x) := by
  induction l generalizing pref strictPref rec with
  | nil => simp [tieRecordScanAux]
  | cons e es ih =>
    set ie := kirchhoffGainSym2 L wHat e; set de := deltaGainSym2 L wHat e
    have hsort' : ((pref ++ [e]) ++ es).Pairwise (ParetoSortRel L wHat) := by
      rwa [List.append_assoc, List.singleton_append]
    have ⟨_, hes_all, hcross⟩ := List.pairwise_append.mp hsort
    have ⟨he_es, _⟩ := List.pairwise_cons.mp hes_all
    have hno_after : ∀ a ∈ e :: es, ¬ ParetoDominates L wHat a e := fun a ha ↦ by
      rcases List.mem_cons.mp ha with hae | ha_es
      · exact hae ▸ paretoDominates_irrefl L wHat e
      · have hord := paretoSortRel_iff.mp (he_es a ha_es)
        rw [paretoDominates_iff]; rintro ⟨_, _, h1 | h2⟩ <;> rcases hord with hd | ⟨hd, hi⟩ <;>
          linarith
    rcases rec with _ | ⟨mI, mD⟩
    · rcases hinv with ⟨rfl, rfl⟩
      have hinv' : ScanInvariant L wHat [e] [e] (some (ie, de)) :=
        ⟨⟨e, List.mem_singleton_self e, List.mem_singleton_self e, rfl, rfl⟩,
          fun a ha ↦ by rcases List.mem_singleton.mp ha with rfl; exact le_rfl,
          fun a ha _ ↦ by rcases List.mem_singleton.mp ha with rfl; exact le_rfl⟩
      obtain ⟨ih1, ih2⟩ := ih [e] [e] (some (ie, de)) hinv' hsort
      simp only [tieRecordScanAux, strictRecordScanAux, Option.map_none, List.nil_append]
      exact ⟨fun x ↦ mem_cons_iff_of_head (fun y ↦ ∀ a ∈ e :: es, ¬ ParetoDominates L wHat a y)
          hno_after (ih1 x), fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun hxe ↦ ⟨e, List.mem_cons_self, hxe ▸ rfl, hxe ▸ rfl⟩) (ih2 x)⟩
    · obtain ⟨⟨r₀, hr₀_st, hr₀_pr, hr₀I, hr₀D⟩, hleI, heqD⟩ := hinv
      have hde_le_mD : de ≤ mD := by
        rcases paretoSortRel_iff.mp (hcross r₀ hr₀_pr e List.mem_cons_self) with
          hlt | ⟨heq, _⟩ <;> linarith [hr₀D]
      let P : Sym2 (Fin n) → Prop := fun y ↦ ∀ a ∈ pref ++ e :: es, ¬ ParetoDominates L wHat a y
      have hskip (hle : ie ≤ mI) : ScanInvariant L wHat (pref ++ [e]) strictPref (some (mI, mD)) :=
        ⟨⟨r₀, hr₀_st, List.mem_append_left _ hr₀_pr, hr₀I, hr₀D⟩,
          fun a ha ↦ (List.mem_append.mp ha).elim (hleI a)
            fun h ↦ by rcases List.mem_singleton.mp h with rfl; exact hle,
          fun a ha haI ↦ (List.mem_append.mp ha).elim (fun h ↦ heqD a h haI)
            fun h ↦ by rcases List.mem_singleton.mp h with rfl; exact hde_le_mD⟩
      dsimp only [Option.map_some, strictRecordScanAux, tieRecordScanAux]
      split_ifs with hlt htie
      · have he_eff : P e := fun a ha ↦ (List.mem_append.mp ha).elim
          (fun ha_pr hd ↦ by have := hleI a ha_pr; rw [paretoDominates_iff] at hd; linarith [hd.1])
          (hno_after a)
        have hinv' : ScanInvariant L wHat (pref ++ [e]) (strictPref ++ [e]) (some (ie, de)) :=
          ⟨⟨e, List.mem_append_right _ (List.mem_singleton_self e),
              List.mem_append_right _ (List.mem_singleton_self e), rfl, rfl⟩,
            fun a ha ↦ (List.mem_append.mp ha).elim (fun h ↦ (hleI a h).trans hlt.le)
              fun h ↦ by rcases List.mem_singleton.mp h with rfl; exact le_rfl,
            fun a ha haI ↦ (List.mem_append.mp ha).elim (fun h ↦ by linarith [hleI a h])
              fun h ↦ by rcases List.mem_singleton.mp h with rfl; exact le_rfl⟩
        obtain ⟨ih1, ih2⟩ := ih (pref ++ [e]) (strictPref ++ [e]) (some (ie, de)) hinv' hsort'
        refine ⟨fun x ↦ mem_cons_iff_of_head P he_eff ?_, fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun hxe ↦ ⟨e, List.mem_append_right _ List.mem_cons_self, hxe ▸ rfl, hxe ▸ rfl⟩)
          fun hxe ↦ ?_⟩
        · have h := ih1 x; rwa [List.append_assoc, List.singleton_append] at h
        · have h := ih2 x hxe; rwa [List.append_assoc, List.singleton_append] at h
      · obtain ⟨ih1, ih2⟩ := ih (pref ++ [e]) strictPref (some (mI, mD))
          (hskip (le_of_not_gt hlt)) hsort'
        have he_eff : P e := fun a ha ↦ (List.mem_append.mp ha).elim (fun ha_pr hd ↦ by
          rw [paretoDominates_iff] at hd
          rcases hd.2.2 with h1 | h2
          · linarith [hleI a ha_pr, htie.1]
          · linarith [heqD a ha_pr (le_antisymm (hleI a ha_pr) (by linarith [hd.1, htie.1])),
              htie.2]) (hno_after a)
        refine ⟨fun x ↦ mem_cons_iff_of_head P he_eff ?_, fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun hxe ↦ ⟨r₀, List.mem_append_left _ hr₀_st, hxe ▸ hr₀I.trans htie.1.symm,
            hxe ▸ hr₀D.trans htie.2.symm⟩) (ih2 x)⟩
        have h := ih1 x; rwa [List.append_assoc, List.singleton_append] at h
      · have hie_le : ie ≤ mI := le_of_not_gt hlt
        obtain ⟨ih1, ih2⟩ := ih (pref ++ [e]) strictPref (some (mI, mD)) (hskip hie_le) hsort'
        have hnot_eff : ¬ P e := fun hall ↦ hall r₀ (List.mem_append_left _ hr₀_pr) <| by
          rw [paretoDominates_iff, hr₀I, hr₀D]
          exact ⟨hie_le, hde_le_mD, (lt_or_eq_of_le hie_le).elim Or.inl fun hi_eq ↦
            Or.inr (lt_of_le_of_ne hde_le_mD fun hd_eq ↦ htie ⟨hi_eq, hd_eq⟩)⟩
        refine ⟨fun x ↦ mem_skip_iff_of_head P hnot_eff ?_, ih2⟩
        have h := ih1 x; rwa [List.append_assoc, List.singleton_append] at h

/-- `tieRecordScan` recovers `paretoEfficientChords L wHat Q` exactly on any sorted list of `Q`. -/
theorem mem_tieRecordScan_iff {L : Matrix (Fin n) (Fin n) ℝ} {wHat : ℝ}
    {Q : Finset (Sym2 (Fin n))} {l : List (Sym2 (Fin n))} (hlQ : ∀ x, x ∈ l ↔ x ∈ Q)
    (hsort : l.Pairwise (ParetoSortRel L wHat)) (e : Sym2 (Fin n)) :
    e ∈ tieRecordScan L wHat l ↔ e ∈ paretoEfficientChords L wHat Q := by
  have ⟨h1, _⟩ := scan_aux_correct L wHat l [] [] none ⟨rfl, rfl⟩ hsort
  rw [tieRecordScan_def, h1 e, mem_paretoEfficientChords_iff]
  simp only [List.nil_append, hlQ, not_exists, not_and]
/-- Every chord retained by `strictRecordScan` on a sorted list is Pareto-efficient. -/
theorem strictRecordScan_subset_paretoEfficientChords {L : Matrix (Fin n) (Fin n) ℝ} {wHat : ℝ}
    {Q : Finset (Sym2 (Fin n))} {l : List (Sym2 (Fin n))} (hlQ : ∀ x, x ∈ l ↔ x ∈ Q)
    (hsort : l.Pairwise (ParetoSortRel L wHat)) :
    (strictRecordScan L wHat l).toFinset ⊆ paretoEfficientChords L wHat Q := fun e he ↦ by
  rw [List.mem_toFinset, strictRecordScan_def] at he
  exact (mem_tieRecordScan_iff hlQ hsort e).mp <| by
    rw [tieRecordScan_def]; exact (strictRecordScanAux_sublist L wHat none l).subset he
/-- The normalized objective-plane image of `strictRecordScan` equals `normParetoFront`. -/
theorem normParetoFront_eq_strictRecordScan (hn : 4 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    {wHat : ℝ} {Q : Finset (Sym2 (Fin n))} {l : List (Sym2 (Fin n))} (hlQ : ∀ x, x ∈ l ↔ x ∈ Q)
    (hsort : l.Pairwise (ParetoSortRel L wHat)) :
    (let _ := Classical.decEq (ℝ × ℝ);
      (strictRecordScan L wHat l).toFinset.image fun e ↦
        (normKirchhoff hn L wHat e, normDelta hn L wHat e)) = normParetoFront hn L wHat Q := by
  classical
  ext pt; simp only [Finset.mem_image, List.mem_toFinset, mem_normParetoFront_iff]
  refine ⟨fun ⟨e, he, hpt⟩ ↦ ⟨e, strictRecordScan_subset_paretoEfficientChords hlQ hsort
      (List.mem_toFinset.mpr he), hpt⟩, fun ⟨e, he, hpt⟩ ↦ ?_⟩
  subst hpt
  have ⟨_, h2⟩ := scan_aux_correct L wHat l [] [] none ⟨rfl, rfl⟩ hsort
  obtain ⟨r, hr, hrI, hrD⟩ := h2 e (by
    rw [← tieRecordScan_def]; exact (mem_tieRecordScan_iff hlQ hsort e).mpr he)
  simp only [List.nil_append, Option.map_none] at hr; rw [← strictRecordScan_def] at hr
  exact ⟨r, hr, by simp [hrI, hrD]⟩
/-- When `(ℐ_e, Δ_e)` is injective on `Q`, `strictRecordScan` equals `paretoEfficientChords`. -/
theorem strictRecordScan_eq_paretoEfficientChords_of_injOn {L : Matrix (Fin n) (Fin n) ℝ}
    {wHat : ℝ} {Q : Finset (Sym2 (Fin n))} {l : List (Sym2 (Fin n))} (hlQ : ∀ x, x ∈ l ↔ x ∈ Q)
    (hsort : l.Pairwise (ParetoSortRel L wHat))
    (hinj : Set.InjOn (fun e ↦ (kirchhoffGainSym2 L wHat e, deltaGainSym2 L wHat e))
      (Q : Set (Sym2 (Fin n)))) :
    (strictRecordScan L wHat l).toFinset = paretoEfficientChords L wHat Q := by
  refine le_antisymm (strictRecordScan_subset_paretoEfficientChords hlQ hsort) fun e he ↦ ?_
  have ⟨_, h2⟩ := scan_aux_correct L wHat l [] [] none ⟨rfl, rfl⟩ hsort
  obtain ⟨r, hr, hrI, hrD⟩ := h2 e (by
    rw [← tieRecordScan_def]; exact (mem_tieRecordScan_iff hlQ hsort e).mpr he)
  simp only [List.nil_append, Option.map_none] at hr; rw [← strictRecordScan_def] at hr
  have hrQ := paretoEfficientChords_subset L wHat Q
    (strictRecordScan_subset_paretoEfficientChords hlQ hsort (List.mem_toFinset.mpr hr))
  exact List.mem_toFinset.mpr (hinj hrQ (paretoEfficientChords_subset L wHat Q he)
    (Prod.ext hrI hrD) ▸ hr)

private lemma algConn_chordLaplacian_uniform4 (p q : Fin 4) (w : ℝ) (hw : 0 ≤ w) (v : Fin 4 → ℝ)
    (hv_sum : ∑ i : Fin 4, v i = 0) (hv_norm : v ⬝ᵥ v = 1) (hv_even : v 0 + v 2 = 0)
    (hv_pq : v p - v q = 0) :
    algConn (chordLaplacian (weightedCycleNetwork (by decide : 3 ≤ 4) (fun _ : Fin 4 ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one)).laplacianMatrix p q w) = 2 := by
  set N4 := weightedCycleNetwork (by decide : 3 ≤ 4) (fun _ : Fin 4 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hquad : ∀ x : Fin 4 → ℝ, ∑ i : Fin 4, x i = 0 → x ⬝ᵥ x = 1 →
      x ⬝ᵥ (N4.laplacianMatrix *ᵥ x) = 2 + 2 * (x 0 + x 2) ^ 2 := fun x hx_s hx_n ↦ by
    rw [weightedCycleNetwork_dotProduct_laplacianMatrix (by decide) _ (fun _ ↦ zero_lt_one) x]
    rw [Fin.sum_univ_four] at hx_s ⊢; simp only [dotProduct, Fin.sum_univ_four] at hx_n
    change 1 * (x 0 - x 1) ^ 2 + 1 * (x 1 - x 2) ^ 2 + 1 * (x 2 - x 3) ^ 2 +
      1 * (x 3 - x 0) ^ 2 = _
    have hid : 1 * (x 0 - x 1) ^ 2 + 1 * (x 1 - x 2) ^ 2 + 1 * (x 2 - x 3) ^ 2 +
        1 * (x 3 - x 0) ^ 2 = 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) +
        2 * (x 0 + x 2) ^ 2 - 2 * (x 0 + x 2) * (x 0 + x 1 + x 2 + x 3) := by ring
    rw [hid, hx_n, hx_s]; ring
  rw [algConn_chordLaplacian_eq_sInf (by decide : 2 ≤ 4) N4.posSemidef_laplacianMatrix
    (N4.laplacianMatrix_mulVec_const 1) p q hw]
  have hv_mem : (2 : ℝ) ∈ {r : ℝ | ∃ x : Fin 4 → ℝ, (∑ i : Fin 4, x i = 0) ∧ x ⬝ᵥ x = 1 ∧
      r = x ⬝ᵥ (N4.laplacianMatrix *ᵥ x) + w * (x p - x q) ^ 2} :=
    ⟨v, hv_sum, hv_norm, by rw [hquad v hv_sum hv_norm, hv_even, hv_pq]; ring⟩
  refine le_antisymm (csInf_le ⟨0, ?_⟩ hv_mem) (le_csInf ⟨2, hv_mem⟩ ?_) <;>
    rintro _ ⟨x, hx_s, hx_n, rfl⟩ <;> rw [hquad x hx_s hx_n]
  · positivity
  · nlinarith [sq_nonneg (x 0 + x 2), mul_nonneg hw (sq_nonneg (x p - x q))]

/-- Uniform `C_4` tie witness distinguishing `tieRecordScan` (card 2) and `strictRecordScan` (1). -/
theorem uniformCycle4_pareto_tie_witness :
    let N4 := weightedCycleNetwork (by decide : 3 ≤ 4) (fun _ : Fin 4 ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one)
    let L4 := N4.laplacianMatrix; let e0 : Sym2 (Fin 4) := s(0, 2); let e1 : Sym2 (Fin 4) := s(1, 3)
    let l : List (Sym2 (Fin 4)) := [e0, e1]
    admissibleChords 4 = {e0, e1} ∧ e0 ≠ e1 ∧ kirchhoffGainSym2 L4 1 e0 = 1 ∧
      kirchhoffGainSym2 L4 1 e1 = 1 ∧ deltaGainSym2 L4 1 e0 = 0 ∧ deltaGainSym2 L4 1 e1 = 0 ∧
      (paretoEfficientChords L4 1 (admissibleChords 4)).card = 2 ∧
      tieRecordScan L4 1 l = [e0, e1] ∧ strictRecordScan L4 1 l = [e0] := by
  intro N4 L4 e0 e1 l
  have hadm : admissibleChords 4 = {e0, e1} := by
    ext e; induction e using Sym2.ind with | _ p q =>
    rw [mem_admissibleChords_dist_iff]; fin_cases p <;> fin_cases q <;> decide
  have hne : e0 ≠ e1 := by decide
  have hI0 : kirchhoffGainSym2 L4 1 e0 = 1 := by
    rw [kirchhoffGainSym2_mk, uniformCycle_kirchhoffGain_eq (by decide) zero_lt_one 0 2 zero_le_one,
      show cycleDist (0 : Fin 4) 2 = 2 by decide]; norm_num
  have hI1 : kirchhoffGainSym2 L4 1 e1 = 1 := by
    rw [kirchhoffGainSym2_mk, uniformCycle_kirchhoffGain_eq (by decide) zero_lt_one 1 3 zero_le_one,
      show cycleDist (1 : Fin 4) 3 = 2 by decide]; norm_num
  let s : ℝ := (Real.sqrt 2)⁻¹
  let v0 : Fin 4 → ℝ := ![0, s, 0, -s]; let v1 : Fin 4 → ℝ := ![s, 0, -s, 0]
  have hs2 : s * s = (1 / 2 : ℝ) := by
    dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hv0 : v0 ⬝ᵥ v0 = 1 := by simp [v0, dotProduct, Fin.sum_univ_four, hs2]; norm_num
  have hv1 : v1 ⬝ᵥ v1 = 1 := by simp [v1, dotProduct, Fin.sum_univ_four, hs2]; norm_num
  have hbase : algConn L4 = 2 := by
    simpa using algConn_chordLaplacian_uniform4 0 2 0 le_rfl v0
      (by simp [v0, Fin.sum_univ_four]) hv0 (by simp [v0]) (by simp [v0])
  have hD0 : deltaGainSym2 L4 1 e0 = 0 := by
    rw [deltaGainSym2_mk, deltaGain_def, hbase, algConn_chordLaplacian_uniform4 0 2 1 zero_le_one
      v0 (by simp [v0, Fin.sum_univ_four]) hv0 (by simp [v0]) (by simp [v0]), sub_self]
  have hD1 : deltaGainSym2 L4 1 e1 = 0 := by
    rw [deltaGainSym2_mk, deltaGain_def, hbase, algConn_chordLaplacian_uniform4 1 3 1 zero_le_one
      v1 (by simp [v1, Fin.sum_univ_four]) hv1 (by simp [v1]) (by simp [v1]), sub_self]
  have htie : tieRecordScan L4 1 l = [e0, e1] := by
    simp [tieRecordScan_def, tieRecordScanAux, l, hI0, hI1, hD0, hD1]
  have hstr : strictRecordScan L4 1 l = [e0] := by
    simp [strictRecordScan_def, strictRecordScanAux, l, hI0, hI1]
  have hpe : paretoEfficientChords L4 1 (admissibleChords 4) = {e0, e1} := by
    ext x; rw [← mem_tieRecordScan_iff (l := l) (by simp [hadm, l])
      (by simp [l, hI0, hI1, hD0, hD1]), htie]; simp
  exact ⟨hadm, hne, hI0, hI1, hD0, hD1, by rw [hpe, Finset.card_pair hne], htie, hstr⟩

/-- Euclidean distance from `(ℐ̄_e, Δ̄_e)` to the ideal point `(1, 1)`. -/
noncomputable def kneeDist (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (e : Sym2 (Fin n)) : ℝ :=
  Real.sqrt ((1 - normKirchhoff hn L wHat e) ^ 2 + (1 - normDelta hn L wHat e) ^ 2)
theorem kneeDist_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    kneeDist hn L wHat = fun e ↦
      Real.sqrt ((1 - normKirchhoff hn L wHat e) ^ 2 + (1 - normDelta hn L wHat e) ^ 2) := by rfl
@[simp, grind =] theorem kneeDist_apply (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (e : Sym2 (Fin n)) : kneeDist hn L wHat e =
      Real.sqrt ((1 - normKirchhoff hn L wHat e) ^ 2 + (1 - normDelta hn L wHat e) ^ 2) := by rfl
/-- Existence of a representative knee chord minimizing `kneeDist` on the exhaustive front. -/
theorem exists_pareto_knee_chord (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    ∃ eKnee ∈ paretoEfficientChords L wHat (admissibleChords n),
      ∀ e ∈ paretoEfficientChords L wHat (admissibleChords n),
        kneeDist hn L wHat eKnee ≤ kneeDist hn L wHat e :=
  Finset.exists_min_image _ (kneeDist hn L wHat)
    (paretoEfficientChords_nonempty L wHat (admissibleChords_nonempty hn))

end SortedScanAndKnee

/-! ### 4. Low-Frequency Screening Objective -/

section LowFrequencyScreening
variable {n : ℕ}

/-- `m`-mode eigenvector jump vector `a_{p, q}`. -/
def lowFreqVec (u : Fin n → Fin n → ℝ) (m : ℕ) (p q : Fin n) (k : Fin m) : ℝ :=
  if hk : k.val + 1 < n then u ⟨k.val + 1, hk⟩ p - u ⟨k.val + 1, hk⟩ q else 0
theorem lowFreqVec_def (u : Fin n → Fin n → ℝ) (m : ℕ) (p q : Fin n) : lowFreqVec u m p q =
    fun k ↦ if hk : k.val + 1 < n then u ⟨k.val + 1, hk⟩ p - u ⟨k.val + 1, hk⟩ q else 0 := by rfl
@[simp, grind =] theorem lowFreqVec_apply (u : Fin n → Fin n → ℝ) (m : ℕ) (p q : Fin n)
    (k : Fin m) : lowFreqVec u m p q k =
      if hk : k.val + 1 < n then u ⟨k.val + 1, hk⟩ p - u ⟨k.val + 1, hk⟩ q else 0 := by rfl
/-- Reduced `m × m` secular matrix `diag(λ₁, …, λ_m) + wHat • a_{p, q} a_{p, q}ᵀ`. -/
noncomputable def lowFreqMatrix (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (m : ℕ)
    (p q : Fin n) (wHat : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun k : Fin m ↦ eigInc L (k.val + 1)) +
    wHat • Matrix.vecMulVec (lowFreqVec u m p q) (lowFreqVec u m p q)
theorem lowFreqMatrix_def (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (m : ℕ)
    (p q : Fin n) (wHat : ℝ) : lowFreqMatrix L u m p q wHat =
      Matrix.diagonal (fun k : Fin m ↦ eigInc L (k.val + 1)) +
        wHat • Matrix.vecMulVec (lowFreqVec u m p q) (lowFreqVec u m p q) := by rfl
@[simp, grind =] theorem lowFreqMatrix_apply (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ)
    (m : ℕ) (p q : Fin n) (wHat : ℝ) (i j : Fin m) : lowFreqMatrix L u m p q wHat i j =
      (if i = j then eigInc L (i.val + 1) else 0) +
        wHat * (lowFreqVec u m p q i * lowFreqVec u m p q j) := by
  simp [lowFreqMatrix_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
/-- `lowFreqMatrix` is symmetric in `p` and `q`. -/
theorem lowFreqMatrix_symm (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (m : ℕ)
    (p q : Fin n) (wHat : ℝ) : lowFreqMatrix L u m p q wHat = lowFreqMatrix L u m q p wHat := by
  have hv : Matrix.vecMulVec (lowFreqVec u m q p) (lowFreqVec u m q p) =
      Matrix.vecMulVec (lowFreqVec u m p q) (lowFreqVec u m p q) := by
    ext i j; simp only [Matrix.vecMulVec_apply, lowFreqVec_apply]; split_ifs <;> ring
  rw [lowFreqMatrix_def, lowFreqMatrix_def, hv]
/-- Low-frequency algebraic-connectivity gain `Δ̂_m(p, q)`. -/
noncomputable def lowFreqDeltaGain (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (m : ℕ)
    (p q : Fin n) (wHat : ℝ) : ℝ := eigInc (lowFreqMatrix L u m p q wHat) 0 - algConn L
theorem lowFreqDeltaGain_def (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (m : ℕ)
    (p q : Fin n) (wHat : ℝ) :
    lowFreqDeltaGain L u m p q wHat = eigInc (lowFreqMatrix L u m p q wHat) 0 - algConn L := by rfl
/-- Endpoint symmetry of `lowFreqDeltaGain`. -/
theorem lowFreqDeltaGain_symm (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (m : ℕ)
    (p q : Fin n) (wHat : ℝ) :
    lowFreqDeltaGain L u m p q wHat = lowFreqDeltaGain L u m q p wHat := by
  rw [lowFreqDeltaGain_def, lowFreqDeltaGain_def, lowFreqMatrix_symm]
/-- Lift of `lowFreqDeltaGain` to `Sym2 (Fin n)`. -/
noncomputable def lowFreqDeltaGainSym2 (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ)
    (m : ℕ) (wHat : ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun p q ↦ lowFreqDeltaGain L u m p q wHat, fun p q ↦ lowFreqDeltaGain_symm L u m p q _⟩
theorem lowFreqDeltaGainSym2_def (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (m : ℕ)
    (wHat : ℝ) : lowFreqDeltaGainSym2 L u m wHat =
      Sym2.lift ⟨fun p q ↦ lowFreqDeltaGain L u m p q wHat,
        fun p q ↦ lowFreqDeltaGain_symm L u m p q wHat⟩ := by rfl
@[simp, grind =] theorem lowFreqDeltaGainSym2_mk (L : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → Fin n → ℝ) (m : ℕ) (wHat : ℝ) (p q : Fin n) :
    lowFreqDeltaGainSym2 L u m wHat s(p, q) = lowFreqDeltaGain L u m p q wHat := by rfl
/-- Normalized low-frequency gain `ϑ̂(e)`. -/
noncomputable def normLowFreqGain (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → Fin n → ℝ) (m : ℕ) (wHat : ℝ) (e : Sym2 (Fin n)) : ℝ :=
  lowFreqDeltaGainSym2 L u m wHat e /
    (admissibleChords n).sup' (admissibleChords_nonempty hn) (lowFreqDeltaGainSym2 L u m wHat)
theorem normLowFreqGain_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ)
    (m : ℕ) (wHat : ℝ) : normLowFreqGain hn L u m wHat = fun e ↦ lowFreqDeltaGainSym2 L u m wHat e /
      (admissibleChords n).sup' (admissibleChords_nonempty hn)
        (lowFreqDeltaGainSym2 L u m wHat) := by rfl
@[simp, grind =] theorem normLowFreqGain_apply (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → Fin n → ℝ) (m : ℕ) (wHat : ℝ) (e : Sym2 (Fin n)) :
    normLowFreqGain hn L u m wHat e = lowFreqDeltaGainSym2 L u m wHat e /
      (admissibleChords n).sup' (admissibleChords_nonempty hn)
        (lowFreqDeltaGainSym2 L u m wHat) := by rfl

/-- Nonnegativity of `lowFreqDeltaGain` for Hermitian `L`, `1 ≤ m < n`, and `0 ≤ wHat`. -/
theorem lowFreqDeltaGain_nonneg {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (u : Fin n → Fin n → ℝ) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (p q : Fin n) {wHat : ℝ}
    (hw : 0 ≤ wHat) : 0 ≤ lowFreqDeltaGain L u m p q wHat := by
  set C : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun _ : Fin m ↦ eigInc L 1
  set A := lowFreqMatrix L u m p q wHat
  have hC : C.IsHermitian := Matrix.isHermitian_diagonal _
  have hA : A.IsHermitian := by
    dsimp only [A]; rw [lowFreqMatrix_def]
    exact (Matrix.isHermitian_diagonal _).add (isHermitian_smul_vecMulVec _ _)
  have hCA : C ≤ A := by
    rw [Matrix.le_iff]
    set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun k : Fin m ↦ eigInc L (k.val + 1)
    have hDC : (D - C).PosSemidef := by
      have hsub : D - C = Matrix.diagonal fun k : Fin m ↦ eigInc L (k.val + 1) - eigInc L 1 := by
        ext i j; simp [D, C, Matrix.diagonal_apply]; split_ifs <;> ring
      rw [hsub, Matrix.posSemidef_diagonal_iff]
      exact fun k ↦ sub_nonneg.mpr (eigInc_mono hL (by omega) (by omega))
    have heq : A - C = (D - C) +
        wHat • Matrix.vecMulVec (lowFreqVec u m p q) (lowFreqVec u m p q) := by
      dsimp only [A, D, C]; rw [lowFreqMatrix_def]; abel
    rw [heq]; exact hDC.add ((Matrix.posSemidef_vecMulVec_self_star _).smul hw)
  have heigC : eigInc C 0 = eigInc L 1 := by
    let v : Fin m → ℝ := ⇑(ascEigenvectorBasis hC ⟨0, hm1⟩)
    have hv1 := mulVec_ascEigenvectorBasis hC ⟨0, hm1⟩
    have hv2 : C *ᵥ v = eigInc L 1 • v := by ext k; simp [C, v]
    have hv_norm : v ⬝ᵥ v = 1 := by
      simpa [v] using dotProduct_ascEigenvectorBasis hC ⟨0, hm1⟩ ⟨0, hm1⟩
    simpa only [v, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] using
      congrArg (v ⬝ᵥ ·) (hv1.symm.trans hv2)
  rw [lowFreqDeltaGain_def, algConn_def, sub_nonneg, ← heigC]
  exact eigInc_le_of_le hC hA hCA 0

end LowFrequencyScreening

/-! ### 5. Resistance-Balanced Screening (RBAPS / AW-RBAPS) and Fiedler Baseline -/

section ScreeningAlgorithms
variable {n : ℕ}

/-- First lifted index `j = min {k ∈ {i + 1, …, i + n} : s̃_k ≥ s̃_i + S / 2}`. -/
noncomputable def firstHalfIndex (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (i : Fin n) : ℕ :=
  let _ := Classical.decPred fun k : ℕ ↦ prefixRes c i.val + totalRes c / 2 ≤ prefixRes c k
  ((Finset.Icc (i.val + 1) (i.val + n)).filter fun k ↦
    prefixRes c i.val + totalRes c / 2 ≤ prefixRes c k).min' ⟨i.val + n, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have := i.pos; omega, le_rfl⟩,
        by rw [prefixRes_add_n]; linarith [totalRes_pos i.pos hc]⟩⟩
theorem firstHalfIndex_def (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (i : Fin n) :
    firstHalfIndex n c hc i =
      let _ := Classical.decPred fun k : ℕ ↦ prefixRes c i.val + totalRes c / 2 ≤ prefixRes c k
      ((Finset.Icc (i.val + 1) (i.val + n)).filter fun k ↦
        prefixRes c i.val + totalRes c / 2 ≤ prefixRes c k).min' ⟨i.val + n, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by have := i.pos; omega, le_rfl⟩,
            by rw [prefixRes_add_n]; linarith [totalRes_pos i.pos hc]⟩⟩ := by rfl
/-- Bounds and threshold attainment for `j = firstHalfIndex n c hc i`. -/
theorem firstHalfIndex_spec (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (i : Fin n) :
    i.val + 1 ≤ firstHalfIndex n c hc i ∧ firstHalfIndex n c hc i ≤ i.val + n ∧
      prefixRes c i.val + totalRes c / 2 ≤ prefixRes c (firstHalfIndex n c hc i) ∧
      prefixRes c (firstHalfIndex n c hc i - 1) < prefixRes c i.val + totalRes c / 2 := by
  let _ := Classical.decPred fun k : ℕ ↦ prefixRes c i.val + totalRes c / 2 ≤ prefixRes c k
  set cand := (Finset.Icc (i.val + 1) (i.val + n)).filter fun k ↦
    prefixRes c i.val + totalRes c / 2 ≤ prefixRes c k
  have hne : cand.Nonempty := ⟨i.val + n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨by have := i.pos; omega, le_rfl⟩, by rw [prefixRes_add_n]; linarith [totalRes_pos i.pos hc]⟩⟩
  have hj_eq : firstHalfIndex n c hc i = cand.min' hne := by rw [firstHalfIndex_def]
  obtain ⟨hIcc, hge⟩ := Finset.mem_filter.mp (hj_eq ▸ Finset.min'_mem cand hne)
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
  refine ⟨hlo, hhi, hge, ?_⟩
  rcases eq_or_lt_of_le hlo with hjeq | hjlt
  · rw [← hjeq, Nat.add_sub_cancel]; linarith [totalRes_pos i.pos hc]
  · by_contra hnot; push Not at hnot
    have hmin := Finset.min'_le cand (firstHalfIndex n c hc i - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot⟩)
    rw [← hj_eq] at hmin; omega

private lemma prefixRes_sub_eq_directedArcRes (c : Fin n → ℝ) (i : Fin n) {k : ℕ}
    (hk1 : i.val + 1 ≤ k) (hk2 : k ≤ i.val + n - 1) :
    prefixRes c k - prefixRes c i.val = directedArcRes c i ⟨k % n, Nat.mod_lt k i.pos⟩ := by
  set q : Fin n := ⟨k % n, Nat.mod_lt k i.pos⟩
  by_cases hkn : k < n
  · have hiq : i ≤ q := Fin.le_def.mpr (by change i.val ≤ k % n; rw [Nat.mod_eq_of_lt hkn]; omega)
    rw [directedArcRes_eq_sub_prefixRes c hiq, show q.val = k from Nat.mod_eq_of_lt hkn]
  · have hk_sub : k - n < i.val := by omega
    have hkn_eq : k = (k - n) + n := by omega
    have hq : q.val = k - n := by
      change k % n = k - n; conv_lhs => rw [hkn_eq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (lt_trans hk_sub i.isLt)]
    have hqi : q < i := Fin.lt_def.mpr (by omega)
    rw [hkn_eq, prefixRes_add_n, ← hq]
    linarith [directedArcRes_add_symm c (ne_of_gt hqi), directedArcRes_eq_sub_prefixRes c hqi.le]

private lemma abs_cycleResDist_sub_half_eq_directedArcRes {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    {p q : Fin n} (hpq : p ≠ q) :
    |cycleResDist c p q - totalRes c / 2| = |directedArcRes c p q - totalRes c / 2| := by
  rw [cycleResDist_eq_min_directedArcRes hc]
  have hsum := directedArcRes_add_symm c hpq
  by_cases hle : directedArcRes c p q ≤ directedArcRes c q p
  · rw [min_eq_left hle]
  · rw [min_eq_right (le_of_not_ge hle),
      show directedArcRes c q p - totalRes c / 2 = -(directedArcRes c p q - totalRes c / 2) by
        linarith, abs_neg]

/-- First-half overshoot bound within `maxEdgeRes c` of `totalRes c / 2`. -/
theorem abs_cycleResDist_firstHalfIndex_sub_half_le (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (i : Fin n) :
    |cycleResDist c i ⟨firstHalfIndex n c hc i % n, Nat.mod_lt _ i.pos⟩ - totalRes c / 2| ≤
      maxEdgeRes c := by
  obtain ⟨hlo, hhi, hge, hlt⟩ := firstHalfIndex_spec c hc i
  set j := firstHalfIndex n c hc i
  have hj_step : prefixRes c j =
      prefixRes c (j - 1) + edgeRes c ⟨(j - 1) % n, Nat.mod_lt _ i.pos⟩ := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    exact prefixRes_succ i.pos c (j - 1)
  have hedge_le := edgeRes_le_maxEdgeRes c ⟨(j - 1) % n, Nat.mod_lt _ i.pos⟩
  rcases eq_or_lt_of_le hhi with hjeq | hjlt
  · change j = i.val + n at hjeq
    have hpj : prefixRes c j = prefixRes c i.val + totalRes c := by rw [hjeq, prefixRes_add_n]
    have hmod : (⟨j % n, Nat.mod_lt _ i.pos⟩ : Fin n) = i := by
      ext; dsimp only; rw [hjeq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hmod, cycleResDist_self (fun m ↦ (hc m).le), zero_sub, abs_neg,
      abs_of_pos (half_pos (totalRes_pos i.pos hc))]; linarith
  · set q : Fin n := ⟨j % n, Nat.mod_lt _ i.pos⟩
    have hiq : i ≠ q := fun heq ↦ by
      have hval : j % n = i.val := (congrArg Fin.val heq).symm
      by_cases hjn : j < n
      · rw [Nat.mod_eq_of_lt hjn] at hval; omega
      · have hj_eq : j = (j - n) + n := by omega
        rw [hj_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
    rw [abs_cycleResDist_sub_half_eq_directedArcRes hc hiq,
      ← prefixRes_sub_eq_directedArcRes c i hlo (by omega), abs_le]
    constructor <;> linarith

/-- RBAPS candidate chord set `𝒫_0` at tolerance `τ = 0`. -/
noncomputable def rbapsCandidates (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    Finset (Sym2 (Fin n)) :=
  Finset.univ.biUnion fun i : Fin n ↦
    let j := firstHalfIndex n c hc i
    ((({j - 1, j, j + 1} : Finset ℕ) ∩ Finset.Icc (i.val + 1) (i.val + n - 1)).image fun k ↦
      s(i, ⟨k % n, Nat.mod_lt k i.pos⟩)).filter (· ∈ admissibleChords n)
theorem rbapsCandidates_def (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) : rbapsCandidates n c hc =
    Finset.univ.biUnion fun i : Fin n ↦
      let j := firstHalfIndex n c hc i
      ((({j - 1, j, j + 1} : Finset ℕ) ∩ Finset.Icc (i.val + 1) (i.val + n - 1)).image fun k ↦
        s(i, ⟨k % n, Nat.mod_lt k i.pos⟩)).filter (· ∈ admissibleChords n) := by rfl
@[simp, grind =] theorem mem_rbapsCandidates_iff {c : Fin n → ℝ} {hc : ∀ i, 0 < c i}
    {e : Sym2 (Fin n)} : e ∈ rbapsCandidates n c hc ↔ e ∈ admissibleChords n ∧ ∃ i : Fin n,
      ∃ k ∈ ({firstHalfIndex n c hc i - 1, firstHalfIndex n c hc i,
          firstHalfIndex n c hc i + 1} : Finset ℕ) ∩ Finset.Icc (i.val + 1) (i.val + n - 1),
        s(i, ⟨k % n, Nat.mod_lt k i.pos⟩) = e := by
  simp only [rbapsCandidates_def, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
    Finset.mem_image]; tauto
/-- Contiguous window-reachability predicate from seed `k₀` in AW-RBAPS. -/
def AwWindowReachable (c : Fin n → ℝ) (τ : ℝ) (i : Fin n) (k₀ k : ℕ) : Prop :=
  k = k₀ ∨ (0 < τ ∧ ∀ m ∈ Finset.Icc (min k₀ k) (max k₀ k), m ≠ k₀ →
    |2 * (prefixRes c m - prefixRes c i.val) - totalRes c| ≤ τ * totalRes c)
theorem awWindowReachable_def (c : Fin n → ℝ) (τ : ℝ) (i : Fin n) (k₀ k : ℕ) :
    AwWindowReachable c τ i k₀ k = (k = k₀ ∨ (0 < τ ∧ ∀ m ∈ Finset.Icc (min k₀ k) (max k₀ k),
      m ≠ k₀ → |2 * (prefixRes c m - prefixRes c i.val) - totalRes c| ≤ τ * totalRes c)) := by rfl
@[simp, grind =] theorem awWindowReachable_iff {c : Fin n → ℝ} {τ : ℝ} {i : Fin n} {k₀ k : ℕ} :
    AwWindowReachable c τ i k₀ k ↔ k = k₀ ∨ (0 < τ ∧ ∀ m ∈ Finset.Icc (min k₀ k) (max k₀ k),
      m ≠ k₀ → |2 * (prefixRes c m - prefixRes c i.val) - totalRes c| ≤ τ * totalRes c) := by rfl
/-- AW-RBAPS candidate chord set `𝒫_τ` at tolerance `τ`. -/
noncomputable def awRbapsCandidates (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (τ : ℝ) :
    Finset (Sym2 (Fin n)) :=
  Finset.univ.biUnion fun i : Fin n ↦
    let j := firstHalfIndex n c hc i; let rangeI := Finset.Icc (i.val + 1) (i.val + n - 1)
    let expanded := (({j - 1, j, j + 1} : Finset ℕ) ∩ rangeI).biUnion fun k₀ ↦
      let _ := Classical.decPred (AwWindowReachable c τ i k₀)
      rangeI.filter (AwWindowReachable c τ i k₀)
    (expanded.image fun k ↦ s(i, ⟨k % n, Nat.mod_lt k i.pos⟩)).filter (· ∈ admissibleChords n)
theorem awRbapsCandidates_def (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (τ : ℝ) :
    awRbapsCandidates n c hc τ = Finset.univ.biUnion fun i : Fin n ↦
      let j := firstHalfIndex n c hc i; let rangeI := Finset.Icc (i.val + 1) (i.val + n - 1)
      let expanded := (({j - 1, j, j + 1} : Finset ℕ) ∩ rangeI).biUnion fun k₀ ↦
        let _ := Classical.decPred (AwWindowReachable c τ i k₀)
        rangeI.filter (AwWindowReachable c τ i k₀)
      (expanded.image fun k ↦ s(i, ⟨k % n, Nat.mod_lt k i.pos⟩)).filter
        (· ∈ admissibleChords n) := by rfl
@[simp, grind =] theorem mem_awRbapsCandidates_iff {c : Fin n → ℝ} {hc : ∀ i, 0 < c i} {τ : ℝ}
    {e : Sym2 (Fin n)} : e ∈ awRbapsCandidates n c hc τ ↔ e ∈ admissibleChords n ∧ ∃ i : Fin n,
      ∃ k₀ ∈ ({firstHalfIndex n c hc i - 1, firstHalfIndex n c hc i,
          firstHalfIndex n c hc i + 1} : Finset ℕ) ∩ Finset.Icc (i.val + 1) (i.val + n - 1),
        ∃ k ∈ Finset.Icc (i.val + 1) (i.val + n - 1),
          AwWindowReachable c τ i k₀ k ∧ s(i, ⟨k % n, Nat.mod_lt k i.pos⟩) = e := by
  classical
  simp only [awRbapsCandidates_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨i, ⟨k, ⟨k₀, hk₀, hk_in, hk_r⟩, he⟩, hadm⟩ ↦ ⟨hadm, i, k₀, hk₀, k, hk_in, hk_r, he⟩,
    fun ⟨hadm, i, k₀, hk₀, k, hk_in, hk_r, he⟩ ↦ ⟨i, ⟨k, ⟨k₀, hk₀, hk_in, hk_r⟩, he⟩, hadm⟩⟩
/-- At tolerance `τ = 0`, `awRbapsCandidates` reduces to `rbapsCandidates`. -/
theorem awRbapsCandidates_zero_eq_rbapsCandidates (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    awRbapsCandidates n c hc 0 = rbapsCandidates n c hc := by
  ext e
  simp only [mem_awRbapsCandidates_iff, awWindowReachable_iff, lt_irrefl, false_and, or_false,
    mem_rbapsCandidates_iff]
  exact ⟨fun ⟨hadm, i, k₀, hk₀, _, _, rfl, he⟩ ↦ ⟨hadm, i, k₀, hk₀, he⟩,
    fun ⟨hadm, i, k₀, hk₀, he⟩ ↦ ⟨hadm, i, k₀, hk₀, k₀, (Finset.mem_inter.mp hk₀).2, rfl, he⟩⟩
/-- Every AW-RBAPS candidate set contains `rbapsCandidates`. -/
theorem rbapsCandidates_subset_awRbapsCandidates (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (τ : ℝ) : rbapsCandidates n c hc ⊆ awRbapsCandidates n c hc τ := fun _ he ↦ by
  obtain ⟨hadm, i, k₀, hk₀, rfl⟩ := mem_rbapsCandidates_iff.mp he
  exact mem_awRbapsCandidates_iff.mpr
    ⟨hadm, i, k₀, hk₀, k₀, (Finset.mem_inter.mp hk₀).2, awWindowReachable_iff.mpr (Or.inl rfl), rfl⟩
/-- Every AW-RBAPS candidate is an admissible chord (`𝒫_τ ⊆ ℰ_ch`). -/
theorem awRbapsCandidates_subset_admissibleChords (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (τ : ℝ) : awRbapsCandidates n c hc τ ⊆ admissibleChords n := fun _ he ↦
  (mem_awRbapsCandidates_iff.mp he).1
/-- Linear cardinality bound for RBAPS: `(rbapsCandidates n c hc).card ≤ 3 * n`. -/
theorem card_rbapsCandidates_le (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    (rbapsCandidates n c hc).card ≤ 3 * n := by
  rw [rbapsCandidates_def]
  refine Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum (g := fun _ ↦ 3) fun _ _ ↦ ?_).trans (by simp [Nat.mul_comm])
  exact (Finset.card_filter_le _ _).trans <| Finset.card_image_le.trans <|
    (Finset.card_le_card Finset.inter_subset_left).trans <| (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

/-- Exact near-antipodal window completeness for `0 < τ` and admissible `s(p, q)`. -/
theorem mem_awRbapsCandidates_of_nearAntipodal (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) {τ : ℝ}
    (hτ : 0 < τ) {p q : Fin n} (hnear : (p, q) ∈ nearAntipodalChords c (τ * totalRes c / 2))
    (hadm : s(p, q) ∈ admissibleChords n) : s(p, q) ∈ awRbapsCandidates n c hc τ := by
  obtain ⟨hpq, -⟩ := mem_admissibleChords_mk_iff.mp hadm
  rw [mem_nearAntipodalChords_iff, abs_cycleResDist_sub_half_eq_directedArcRes hc hpq] at hnear
  set k : ℕ := if p < q then q.val else q.val + n
  have hk_range : k ∈ Finset.Icc (p.val + 1) (p.val + n - 1) := by
    rw [Finset.mem_Icc]; rcases lt_or_gt_of_ne hpq with hlt | hgt
    · simp only [k, hlt, ↓reduceIte]; have : p.val < q.val := hlt; have := q.isLt; omega
    · simp only [k, asymm hgt, ↓reduceIte]; have : q.val < p.val := hgt; have := p.isLt; omega
  have hk_mod : (⟨k % n, Nat.mod_lt k p.pos⟩ : Fin n) = q := by
    ext; dsimp only [k]; split_ifs
    · exact Nat.mod_eq_of_lt q.isLt
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk_range
  have hk_arc : prefixRes c k - prefixRes c p.val = directedArcRes c p q := by
    rw [← hk_mod]; exact prefixRes_sub_eq_directedArcRes c p hk1 hk2
  have hk_win : |2 * (prefixRes c k - prefixRes c p.val) - totalRes c| ≤ τ * totalRes c := by
    rw [hk_arc, show 2 * directedArcRes c p q - totalRes c =
      2 * (directedArcRes c p q - totalRes c / 2) by ring, abs_mul, abs_of_pos zero_lt_two]
    linarith
  have hmono := prefixRes_mono (c := c) fun m ↦ (hc m).le
  rw [mem_awRbapsCandidates_iff]; refine ⟨hadm, p, ?_⟩
  obtain ⟨hj_lo, _, hj_ge, hj_lt⟩ := firstHalfIndex_spec c hc p
  set j := firstHalfIndex n c hc p
  by_cases hjk : j ≤ k
  · refine ⟨j, Finset.mem_inter.mpr ⟨by simp, Finset.mem_Icc.mpr ⟨hj_lo, hjk.trans hk2⟩⟩,
      k, hk_range, awWindowReachable_iff.mpr (Or.inr ⟨hτ, fun m hm _ ↦ ?_⟩), by rw [hk_mod]⟩
    rw [min_eq_left hjk, max_eq_right hjk, Finset.mem_Icc] at hm
    have := hmono hm.1; have := hmono hm.2; rw [abs_le] at hk_win ⊢; constructor <;> nlinarith
  · have hkj1 : k ≤ j - 1 := by omega
    refine ⟨j - 1, Finset.mem_inter.mpr ⟨by simp, Finset.mem_Icc.mpr ⟨hk1.trans hkj1, by omega⟩⟩,
      k, hk_range, awWindowReachable_iff.mpr (Or.inr ⟨hτ, fun m hm _ ↦ ?_⟩), by rw [hk_mod]⟩
    rw [min_eq_right hkj1, max_eq_left hkj1, Finset.mem_Icc] at hm
    have := hmono hm.1; have := hmono hm.2; rw [abs_le] at hk_win ⊢; constructor <;> nlinarith

/-- Squared Fiedler-vector endpoint gap `|u_{1, p} - u_{1, q}|²` on `Sym2 (Fin n)`. -/
def fiedlerGapSq (u₁ : Fin n → ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun p q ↦ (u₁ p - u₁ q) ^ 2, fun p q ↦ by ring⟩
theorem fiedlerGapSq_def (u₁ : Fin n → ℝ) :
    fiedlerGapSq u₁ = Sym2.lift ⟨fun p q ↦ (u₁ p - u₁ q) ^ 2, fun p q ↦ by ring⟩ := by rfl
@[simp, grind =] theorem fiedlerGapSq_mk (u₁ : Fin n → ℝ) (p q : Fin n) :
    fiedlerGapSq u₁ s(p, q) = (u₁ p - u₁ q) ^ 2 := by rfl
/-- Primary Fiedler max--min endpoint rule `e_F^0`. -/
def IsFiedlerMinMaxPair (u₁ : Fin n → ℝ) (e : Sym2 (Fin n)) : Prop :=
  ∃ p q : Fin n, IsMinOn u₁ Set.univ p ∧ IsMaxOn u₁ Set.univ q ∧ e = s(p, q)
theorem isFiedlerMinMaxPair_def (u₁ : Fin n → ℝ) (e : Sym2 (Fin n)) : IsFiedlerMinMaxPair u₁ e =
    (∃ p q : Fin n, IsMinOn u₁ Set.univ p ∧ IsMaxOn u₁ Set.univ q ∧ e = s(p, q)) := by rfl
@[simp, grind =] theorem isFiedlerMinMaxPair_iff {u₁ : Fin n → ℝ} {e : Sym2 (Fin n)} :
    IsFiedlerMinMaxPair u₁ e ↔
      ∃ p q : Fin n, IsMinOn u₁ Set.univ p ∧ IsMaxOn u₁ Set.univ q ∧ e = s(p, q) := by rfl
/-- Two-stage Fiedler baseline predicate with admissible maximum-gap fallback. -/
def IsFiedlerBaseline (n : ℕ) (u₁ : Fin n → ℝ) (e : Sym2 (Fin n)) : Prop :=
  e ∈ admissibleChords n ∧ (IsFiedlerMinMaxPair u₁ e ∨
    ((¬ ∃ e₀ ∈ admissibleChords n, IsFiedlerMinMaxPair u₁ e₀) ∧
      ∀ e' ∈ admissibleChords n, fiedlerGapSq u₁ e' ≤ fiedlerGapSq u₁ e))
theorem isFiedlerBaseline_def (n : ℕ) (u₁ : Fin n → ℝ) (e : Sym2 (Fin n)) :
    IsFiedlerBaseline n u₁ e = (e ∈ admissibleChords n ∧ (IsFiedlerMinMaxPair u₁ e ∨
      ((¬ ∃ e₀ ∈ admissibleChords n, IsFiedlerMinMaxPair u₁ e₀) ∧
        ∀ e' ∈ admissibleChords n, fiedlerGapSq u₁ e' ≤ fiedlerGapSq u₁ e))) := by rfl
@[simp, grind =] theorem isFiedlerBaseline_iff {u₁ : Fin n → ℝ} {e : Sym2 (Fin n)} :
    IsFiedlerBaseline n u₁ e ↔ e ∈ admissibleChords n ∧ (IsFiedlerMinMaxPair u₁ e ∨
      ((¬ ∃ e₀ ∈ admissibleChords n, IsFiedlerMinMaxPair u₁ e₀) ∧
        ∀ e' ∈ admissibleChords n, fiedlerGapSq u₁ e' ≤ fiedlerGapSq u₁ e)) := by rfl
/-- Admissible Fiedler baseline chord set. -/
noncomputable def fiedlerBaselineSet (n : ℕ) (u₁ : Fin n → ℝ) : Finset (Sym2 (Fin n)) :=
  let _ := Classical.decPred (IsFiedlerBaseline n u₁)
  (admissibleChords n).filter (IsFiedlerBaseline n u₁)
theorem fiedlerBaselineSet_def (n : ℕ) (u₁ : Fin n → ℝ) : fiedlerBaselineSet n u₁ =
    let _ := Classical.decPred (IsFiedlerBaseline n u₁)
    (admissibleChords n).filter (IsFiedlerBaseline n u₁) := by rfl
@[simp, grind =] theorem mem_fiedlerBaselineSet_iff {u₁ : Fin n → ℝ} {e : Sym2 (Fin n)} :
    e ∈ fiedlerBaselineSet n u₁ ↔ IsFiedlerBaseline n u₁ e := by
  classical rw [fiedlerBaselineSet_def, Finset.mem_filter, isFiedlerBaseline_iff]; tauto
/-- Every chord in `fiedlerBaselineSet n u₁` is admissible (`⊆ admissibleChords n`). -/
theorem fiedlerBaselineSet_subset_admissibleChords (n : ℕ) (u₁ : Fin n → ℝ) :
    fiedlerBaselineSet n u₁ ⊆ admissibleChords n := fun _ he ↦
  (isFiedlerBaseline_iff.mp (mem_fiedlerBaselineSet_iff.mp he)).1
/-- On `4 ≤ n`, `fiedlerBaselineSet n u₁` is nonempty and maximizes `fiedlerGapSq` on `ℰ_ch`. -/
theorem fiedlerBaselineSet_nonempty_and_optimal (hn : 4 ≤ n) (u₁ : Fin n → ℝ) :
    (fiedlerBaselineSet n u₁).Nonempty ∧ ∀ e ∈ fiedlerBaselineSet n u₁,
      ∀ e' ∈ admissibleChords n, fiedlerGapSq u₁ e' ≤ fiedlerGapSq u₁ e := by
  refine ⟨?_, fun e he e' he' ↦ ?_⟩
  · by_cases hex : ∃ e₀ ∈ admissibleChords n, IsFiedlerMinMaxPair u₁ e₀
    · obtain ⟨e₀, he₀, hpair⟩ := hex
      exact ⟨e₀, mem_fiedlerBaselineSet_iff.mpr (isFiedlerBaseline_iff.mpr ⟨he₀, Or.inl hpair⟩)⟩
    · obtain ⟨eMax, heMax, hmax⟩ := Finset.exists_max_image (admissibleChords n)
        (fiedlerGapSq u₁) (admissibleChords_nonempty hn)
      exact ⟨eMax, mem_fiedlerBaselineSet_iff.mpr
        (isFiedlerBaseline_iff.mpr ⟨heMax, Or.inr ⟨hex, hmax⟩⟩)⟩
  · obtain ⟨_, hcase⟩ := isFiedlerBaseline_iff.mp (mem_fiedlerBaselineSet_iff.mp he)
    rcases hcase with ⟨p, q, hp_min, hq_max, rfl⟩ | ⟨_, hmax⟩
    · induction e' using Sym2.ind with | _ a b =>
      simp only [fiedlerGapSq_mk]
      have ha1 : u₁ p ≤ u₁ a := hp_min (Set.mem_univ a)
      have ha2 : u₁ a ≤ u₁ q := hq_max (Set.mem_univ a)
      have hb1 : u₁ p ≤ u₁ b := hp_min (Set.mem_univ b)
      have hb2 : u₁ b ≤ u₁ q := hq_max (Set.mem_univ b)
      nlinarith [mul_nonneg (show 0 ≤ (u₁ q - u₁ p) - (u₁ a - u₁ b) by linarith)
        (show 0 ≤ (u₁ q - u₁ p) + (u₁ a - u₁ b) by linarith)]
    · exact hmax e' he'

end ScreeningAlgorithms

/-! ### 6. Screened Pareto-Front Diagnostics -/

section ParetoDiagnostics
variable {n : ℕ}

/-- Exact screened-front coverage `cov(Q)`. -/
noncomputable def paretoCoverage (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : ℝ :=
  ((paretoEfficientChords L wHat (admissibleChords n) ∩ Q).card : ℝ) /
    ((paretoEfficientChords L wHat (admissibleChords n)).card : ℝ)
theorem paretoCoverage_def (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) : paretoCoverage L wHat =
    fun Q ↦ ((paretoEfficientChords L wHat (admissibleChords n) ∩ Q).card : ℝ) /
      ((paretoEfficientChords L wHat (admissibleChords n)).card : ℝ) := by rfl
@[simp, grind =] theorem paretoCoverage_apply (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : paretoCoverage L wHat Q =
      ((paretoEfficientChords L wHat (admissibleChords n) ∩ Q).card : ℝ) /
        ((paretoEfficientChords L wHat (admissibleChords n)).card : ℝ) := by rfl
/-- Coverage lies in `[0, 1]` for every candidate set `Q`. -/
theorem paretoCoverage_mem_Icc (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : 0 ≤ paretoCoverage L wHat Q ∧ paretoCoverage L wHat Q ≤ 1 := by
  rw [paretoCoverage_apply]
  exact ⟨by positivity, div_le_one_of_le₀
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (Nat.cast_nonneg _)⟩
/-- Full exhaustive search achieves unit coverage `cov(ℰ_ch) = 1` (`4 ≤ n`). -/
theorem paretoCoverage_admissibleChords (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    paretoCoverage L wHat (admissibleChords n) = 1 := by
  rw [paretoCoverage_apply,
    Finset.inter_eq_left.mpr (paretoEfficientChords_subset L wHat (admissibleChords n))]
  exact div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
    (paretoEfficientChords_nonempty L wHat (admissibleChords_nonempty hn))).ne')

/-- Additive `ε`-dominance error `ε_+(Q)` relative to the exhaustive Pareto set. -/
noncomputable def paretoAdditiveEps (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : ℝ :=
  if hQ : Q.Nonempty then (paretoEfficientChords L wHat (admissibleChords n)).sup'
    (paretoEfficientChords_nonempty L wHat (admissibleChords_nonempty hn))
    fun e ↦ (paretoEfficientChords L wHat Q).inf' (paretoEfficientChords_nonempty L wHat hQ)
      fun e' ↦ max (max (normKirchhoff hn L wHat e - normKirchhoff hn L wHat e')
        (normDelta hn L wHat e - normDelta hn L wHat e')) 0 else 0
theorem paretoAdditiveEps_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    paretoAdditiveEps hn L wHat = fun Q ↦ if hQ : Q.Nonempty then
      (paretoEfficientChords L wHat (admissibleChords n)).sup'
        (paretoEfficientChords_nonempty L wHat (admissibleChords_nonempty hn))
        fun e ↦ (paretoEfficientChords L wHat Q).inf' (paretoEfficientChords_nonempty L wHat hQ)
          fun e' ↦ max (max (normKirchhoff hn L wHat e - normKirchhoff hn L wHat e')
            (normDelta hn L wHat e - normDelta hn L wHat e')) 0 else 0 := by rfl
@[simp, grind =] theorem paretoAdditiveEps_apply (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ)
    (wHat : ℝ) (Q : Finset (Sym2 (Fin n))) : paretoAdditiveEps hn L wHat Q = if hQ : Q.Nonempty then
      (paretoEfficientChords L wHat (admissibleChords n)).sup'
        (paretoEfficientChords_nonempty L wHat (admissibleChords_nonempty hn))
        fun e ↦ (paretoEfficientChords L wHat Q).inf' (paretoEfficientChords_nonempty L wHat hQ)
          fun e' ↦ max (max (normKirchhoff hn L wHat e - normKirchhoff hn L wHat e')
            (normDelta hn L wHat e - normDelta hn L wHat e')) 0 else 0 := by rfl
/-- `paretoAdditiveEps` is always nonnegative (`0 ≤ ε_+(Q)`). -/
theorem paretoAdditiveEps_nonneg (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : 0 ≤ paretoAdditiveEps hn L wHat Q := by
  rw [paretoAdditiveEps_apply]; split_ifs with hQ
  · obtain ⟨e₀, he₀⟩ := paretoEfficientChords_nonempty L wHat (admissibleChords_nonempty hn)
    exact (Finset.le_inf' _ _ fun _ _ ↦ le_max_right _ 0).trans (Finset.le_sup'
      (fun e ↦ (paretoEfficientChords L wHat Q).inf' (paretoEfficientChords_nonempty L wHat hQ)
        fun e' ↦ max (max (normKirchhoff hn L wHat e - normKirchhoff hn L wHat e')
          (normDelta hn L wHat e - normDelta hn L wHat e')) 0) he₀)
  · exact le_rfl
/-- Full exhaustive search has zero additive `ε`-dominance error: `ε_+(ℰ_ch) = 0`. -/
theorem paretoAdditiveEps_admissibleChords (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    paretoAdditiveEps hn L wHat (admissibleChords n) = 0 := by
  refine le_antisymm ?_ (paretoAdditiveEps_nonneg hn L wHat (admissibleChords n))
  simp only [paretoAdditiveEps_apply, admissibleChords_nonempty hn, ↓reduceDIte,
    Finset.sup'_le_iff]
  exact fun e he ↦ le_trans (Finset.inf'_le _ he) (by simp)

/-- Dominated planar region `⋃ pt ∈ ℱ_P(Q), [0, pt.1] × [0, pt.2]` with reference `(0, 0)`. -/
noncomputable def dominatedRegion (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : Set (ℝ × ℝ) :=
  ⋃ pt ∈ normParetoFront hn L wHat Q, Set.Icc 0 pt.1 ×ˢ Set.Icc 0 pt.2
theorem dominatedRegion_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : dominatedRegion hn L wHat Q =
      ⋃ pt ∈ normParetoFront hn L wHat Q, Set.Icc 0 pt.1 ×ˢ Set.Icc 0 pt.2 := by rfl
@[simp, grind =] theorem mem_dominatedRegion_iff {hn : 4 ≤ n} {L : Matrix (Fin n) (Fin n) ℝ}
    {wHat : ℝ} {Q : Finset (Sym2 (Fin n))} {z : ℝ × ℝ} : z ∈ dominatedRegion hn L wHat Q ↔
      ∃ pt ∈ normParetoFront hn L wHat Q, z ∈ Set.Icc 0 pt.1 ×ˢ Set.Icc 0 pt.2 := by
  simp only [dominatedRegion_def, Set.mem_iUnion, exists_prop]
/-- Dominated 2D Lebesgue hypervolume `HV(Q)`. -/
noncomputable def dominatedHypervolume (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : ℝ := MeasureTheory.volume.real (dominatedRegion hn L wHat Q)
theorem dominatedHypervolume_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    dominatedHypervolume hn L wHat = fun Q ↦
      MeasureTheory.volume.real (dominatedRegion hn L wHat Q) := by rfl
@[simp, grind =] theorem dominatedHypervolume_apply (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ)
    (wHat : ℝ) (Q : Finset (Sym2 (Fin n))) : dominatedHypervolume hn L wHat Q =
      MeasureTheory.volume.real (dominatedRegion hn L wHat Q) := by rfl
/-- Screened-to-exhaustive hypervolume ratio `h_HV(Q) = HV(Q) / HV(ℰ_ch)`. -/
noncomputable def paretoHypervolumeRatio (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : ℝ :=
  dominatedHypervolume hn L wHat Q / dominatedHypervolume hn L wHat (admissibleChords n)
theorem paretoHypervolumeRatio_def (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ) :
    paretoHypervolumeRatio hn L wHat =
      fun Q ↦ dominatedHypervolume hn L wHat Q /
        dominatedHypervolume hn L wHat (admissibleChords n) := by rfl
@[simp, grind =] theorem paretoHypervolumeRatio_apply (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ)
    (wHat : ℝ) (Q : Finset (Sym2 (Fin n))) : paretoHypervolumeRatio hn L wHat Q =
      dominatedHypervolume hn L wHat Q / dominatedHypervolume hn L wHat (admissibleChords n) := by
  rfl
/-- `dominatedHypervolume` is always nonnegative (`0 ≤ HV(Q)`). -/
theorem dominatedHypervolume_nonneg (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : 0 ≤ dominatedHypervolume hn L wHat Q := by
  rw [dominatedHypervolume_apply]; exact MeasureTheory.measureReal_nonneg

private lemma volume_dominatedRegion_ne_top (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (Q : Finset (Sym2 (Fin n))) : MeasureTheory.volume (dominatedRegion hn L wHat Q) ≠ ⊤ := by
  rw [dominatedRegion_def]
  refine (MeasureTheory.measure_biUnion_lt_top (Finset.finite_toSet _) fun pt _ ↦ ?_).ne
  change (MeasureTheory.volume.prod MeasureTheory.volume) (Set.Icc 0 pt.1 ×ˢ Set.Icc 0 pt.2) < ⊤
  rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Monotonicity of `dominatedHypervolume` under candidate-set inclusion `Q₁ ⊆ Q₂`. -/
theorem dominatedHypervolume_mono_subset (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (hD : 0 ≤ globalMaxDelta hn L wHat) (hK : 0 ≤ globalMaxKirchhoff hn L wHat)
    {Q₁ Q₂ : Finset (Sym2 (Fin n))} (hsub : Q₁ ⊆ Q₂) :
    dominatedHypervolume hn L wHat Q₁ ≤ dominatedHypervolume hn L wHat Q₂ := by
  rw [dominatedHypervolume_apply, dominatedHypervolume_apply]
  refine MeasureTheory.measureReal_mono ?_ (volume_dominatedRegion_ne_top hn L wHat Q₂)
  intro z hz
  obtain ⟨_, ⟨e, he₁, rfl⟩, hz1, hz2⟩ := by
    simpa only [mem_dominatedRegion_iff, mem_normParetoFront_iff] using hz
  obtain ⟨eStar, heStar, _, hI_le, hD_le⟩ :=
    exists_paretoEfficient_ge L wHat (hsub (paretoEfficientChords_subset L wHat Q₁ he₁))
  exact mem_dominatedRegion_iff.mpr ⟨(normKirchhoff hn L wHat eStar, normDelta hn L wHat eStar),
    mem_normParetoFront_iff.mpr ⟨eStar, heStar, rfl⟩,
    ⟨hz1.1, hz1.2.trans (div_le_div_of_nonneg_right hI_le hK)⟩,
    ⟨hz2.1, hz2.2.trans (div_le_div_of_nonneg_right hD_le hD)⟩⟩
/-- Specialization of `dominatedHypervolume_mono_subset` to `Q ⊆ admissibleChords n`. -/
theorem dominatedHypervolume_le_admissibleChords (hn : 4 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) {wHat : ℝ} (hw : 0 ≤ wHat) {Q : Finset (Sym2 (Fin n))}
    (hQ : Q ⊆ admissibleChords n) : dominatedHypervolume hn N.laplacianMatrix wHat Q ≤
      dominatedHypervolume hn N.laplacianMatrix wHat (admissibleChords n) :=
  dominatedHypervolume_mono_subset hn N.laplacianMatrix wHat
    (globalMaxDelta_nonneg hn N.isHermitian_laplacianMatrix hw)
    (globalMaxKirchhoff_nonneg hn hconn hw) hQ
/-- `[0, 1]` bounds for `paretoHypervolumeRatio` when `Q ⊆ admissibleChords n`. -/
theorem paretoHypervolumeRatio_mem_Icc (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ) (wHat : ℝ)
    (hD : 0 ≤ globalMaxDelta hn L wHat) (hK : 0 ≤ globalMaxKirchhoff hn L wHat)
    {Q : Finset (Sym2 (Fin n))} (hQ : Q ⊆ admissibleChords n) :
    0 ≤ paretoHypervolumeRatio hn L wHat Q ∧ paretoHypervolumeRatio hn L wHat Q ≤ 1 := by
  rw [paretoHypervolumeRatio_apply]
  exact ⟨div_nonneg (dominatedHypervolume_nonneg hn L wHat Q)
      (dominatedHypervolume_nonneg hn L wHat (admissibleChords n)),
    div_le_one_of_le₀ (dominatedHypervolume_mono_subset hn L wHat hD hK hQ)
      (dominatedHypervolume_nonneg hn L wHat (admissibleChords n))⟩
/-- When `0 < HV(ℰ_ch)`, the exhaustive set achieves unit hypervolume ratio `h_HV(ℰ_ch) = 1`. -/
theorem paretoHypervolumeRatio_admissibleChords (hn : 4 ≤ n) (L : Matrix (Fin n) (Fin n) ℝ)
    (wHat : ℝ) (hpos : 0 < dominatedHypervolume hn L wHat (admissibleChords n)) :
    paretoHypervolumeRatio hn L wHat (admissibleChords n) = 1 := by
  rw [paretoHypervolumeRatio_apply, div_self hpos.ne']

end ParetoDiagnostics

end Papers.arxiv_2605_24479

end
