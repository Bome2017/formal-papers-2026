module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.ContinuousTuring
public import Papers.arxiv_2606_23211.HomogeneousThresholds
public import Papers.arxiv_2606_23211.JuryCriteria
public import Papers.arxiv_2606_23211.SchemeAnalysis
public import Papers.arxiv_2606_23211.SplittingSchemes

import Papers.arxiv_2606_23211.JuryAsymptotics

/-!
# Exact Turing-Sign Preservation and Dominance Criterion for IMEX

Exact preservation of the continuous Turing polynomial sign in `J₁(G^{IMEX}(μ))`
(`prop:EE_J1_structure`), the sharp modal Turing-region preservation equivalence for IMEX
(`prop:imex_exact_preservation`, `\eqref{eq:imex_exact_condition}`), the affine polynomial
difference identity and strong diagonal dominance criterion (`\ref{subsec:dominance}`,
`\eqref{eq:dominance_strong}`–`\eqref{eq:imex_dominance}`), the dominance threshold
`h_t^{dom}` (`\eqref{eq:imex_dominance_threshold}`), and Theorem `\ref{thm:imex_sufficient}` with
concrete Gierer–Meinhardt applications (`arXiv:2606.23211`, Section `\ref{sec:discrete_turing}`).

## Main declarations

* `ieJuryPoly_ee_neg_one`, `juryOne_imex_eq`, `prop_EE_J1_structure`.
* `IsTuringPreservingOn`, `isTuringPreservingOn_def`, `isTuringPreservingOn_iff`,
  `prop_imex_exact_preservation`.
* `ieJuryPoly_diff_affine`, `diag_sum_eq_juryTwo_add_juryThree_sub_two`,
  `weighted_diag_eq_jury_split`, `ie_dominance_iff_strong`,
  `imex_dominance_eval`.
* `imexDomThreshold`, `imexDomThreshold_def`, `imexDomThreshold_pos`,
  `thm_imex_sufficient_turing_regime`, `thm_imex_sufficient_stable_regime`,
  `thm_imex_sufficient`.
* `exampleOne_imex_dominance_fail_witness`, `exampleTwo_imex_preserves_by_sufficient`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{prop:EE_J1_structure}` and `\label{subsec:dominance}`
  (`\label{prop:imex_exact_preservation}`, `\eqref{eq:imex_exact_condition}`,
  `\eqref{eq:dominance_strong}`–`\eqref{eq:imex_dominance_threshold}`).

## Formalization Notes

None (note that `imexDomThreshold` also cleanly handles the boundary case `m = 0` alongside
`0 < m < 2 √(Dᵤ Dᵥ δ*)`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix

/-! ### 1. Exact Preservation of the Continuous Turing Sign by IMEX (`prop:EE_J1_structure`) -/

/-- Exact identity `P_{-1}^{IMEX}(μ) = h_t^2 h(μ)` (`prop:EE_J1_structure`). -/
theorem ieJuryPoly_ee_neg_one (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    ieJuryPoly .ee (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      h_t ^ 2 * turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ := by
  rw [ieJuryPoly_def, iePolyA_def, iePolyB_ee_neg, iePolyC_ee_neg, turingPoly_def]
  ring

/-- Exact rational identity `J₁(G^{IMEX}(μ)) = h_t^2 h(μ) / ((1 + h_t Dᵤ μ)(1 + h_t Dᵥ μ))`
away from denominator zeros (`prop:EE_J1_structure`). -/
theorem juryOne_imex_eq (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ)
    (hu : 1 + h_t * Dᵤ * μ ≠ 0) (hv : 1 + h_t * Dᵥ * μ ≠ 0) :
    juryOne (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) =
      h_t ^ 2 * turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ /
        ((1 + h_t * Dᵤ * μ) * (1 + h_t * Dᵥ * μ)) := by
  rw [juryOne_ie_eq_ieJuryPoly_div .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ hu hv, ieJuryPoly_ee_neg_one]

/-- Exact sign agreement `sign(J₁(G^{IMEX}(μ))) = sign(h(μ))` for every `μ ≥ 0`, `Dᵤ, Dᵥ ≥ 0`,
and `h_t > 0` (`prop:EE_J1_structure`). -/
theorem prop_EE_J1_structure {h_t Dᵤ Dᵥ : ℝ} (hh : 0 < h_t) (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ)
    (fᵤ fᵥ gᵤ gᵥ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (0 < juryOne (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ↔
        0 < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ∧
      (juryOne (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) < 0 ↔
        turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) ∧
      (juryOne (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) = 0 ↔
        turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ = 0) := by
  have hu : 0 < 1 + h_t * Dᵤ * μ := by linarith [mul_nonneg (mul_nonneg hh.le hDu) hμ]
  have hv : 0 < 1 + h_t * Dᵥ * μ := by linarith [mul_nonneg (mul_nonneg hh.le hDv) hμ]
  have hden : 0 < (1 + h_t * Dᵤ * μ) * (1 + h_t * Dᵥ * μ) := mul_pos hu hv
  have hsq : 0 < h_t ^ 2 := sq_pos_of_pos hh
  rw [juryOne_imex_eq h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ hu.ne' hv.ne',
    div_pos_iff_of_pos_right hden, div_neg_iff, div_eq_zero_iff]
  refine ⟨mul_pos_iff_of_pos_left hsq, ?_, ?_⟩
  · constructor
    · rintro (⟨hpos, hneg⟩ | ⟨hneg, _⟩)
      · linarith
      · exact (mul_neg_iff.mp hneg).elim (fun ⟨_, hh⟩ ↦ hh) (fun ⟨h1, _⟩ ↦ absurd h1 (by linarith))
    · intro hhlt
      exact Or.inr ⟨mul_neg_of_pos_of_neg hsq hhlt, hden⟩
  · constructor
    · rintro (hmul | hdz)
      · exact (mul_eq_zero.mp hmul).resolve_left hsq.ne'
      · linarith
    · intro h0
      exact Or.inl (mul_eq_zero_of_right _ h0)

/-! ### 2. Exact Turing-Region Preservation for IMEX (`prop:imex_exact_preservation`) -/

/-- A one-step splitting scheme `(d, s)` is Turing-region preserving on a mode set `M : Set ℝ`
if the homogeneous mode is stable and, away from the neutral locus `h(μ) = 0`, discrete mode
stability and instability match the sign of the continuous Turing polynomial `h(μ)`. -/
def IsTuringPreservingOn (M : Set ℝ) (d : DiffusionScheme) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : Prop :=
  IsStableOnMode (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ 0) ∧
    ∀ μ ∈ M, turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ ≠ 0 →
      (IsStableOnMode (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ↔
        0 < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ∧
      (IsUnstableOnMode (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ↔
        turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0)

/-- Definitional unfolding of `IsTuringPreservingOn`. -/
theorem isTuringPreservingOn_def (M : Set ℝ) (d : DiffusionScheme) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    IsTuringPreservingOn M d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      (IsStableOnMode (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ 0) ∧
        ∀ μ ∈ M, turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ ≠ 0 →
          (IsStableOnMode (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ↔
            0 < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ∧
          (IsUnstableOnMode (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ↔
            turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0)) := rfl

@[simp, grind =] theorem isTuringPreservingOn_iff {M : Set ℝ} {d : DiffusionScheme}
    {s : ReactionScheme} {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} :
    IsTuringPreservingOn M d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      IsStableOnMode (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ 0) ∧
        ∀ μ ∈ M, turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ ≠ 0 →
          (IsStableOnMode (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ↔
            0 < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ∧
          (IsUnstableOnMode (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ↔
            turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) := Iff.rfl

/-- **Proposition (`prop:imex_exact_preservation`)**: Under kinetic stability and homogeneous-mode
admissibility `0 < h_t < homThresholdEE`, IMEX is Turing-region preserving on a nonnegative mode
set `M` if and only if `0 < J₁(G^{IMEX}(μ)) → 0 < J₂(G^{IMEX}(μ))` for all `μ ∈ M`. -/
theorem prop_imex_exact_preservation (M : Set ℝ) (hM : ∀ μ ∈ M, 0 ≤ μ)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ h_t : ℝ} (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ)
    (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) (hh : 0 < h_t)
    (hhom : h_t < homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ)) :
    IsTuringPreservingOn M .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      ∀ μ ∈ M, 0 < juryOne (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) →
        0 < juryTwo (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  have hstab0 : IsStableOnMode (reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ) :=
    (homThresholdEE_iff hkin hh).mpr hhom
  have hstabG0 : IsStableOnMode (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ 0) := by
    rwa [modalAmpMatrix_zero_eq_reactionJacobian]
  rw [isTuringPreservingOn_iff]
  constructor
  · rintro ⟨_, hpres⟩ μ hμ hJ1
    have hpos_h : 0 < turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ :=
      (prop_EE_J1_structure hh hDu hDv fᵤ fᵥ gᵤ gᵥ (hM μ hμ)).1.mp hJ1
    have hstabμ : IsStableOnMode (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) :=
      ((hpres μ hμ hpos_h.ne').1).mpr hpos_h
    exact ((isStableOnMode_iff_jury _).mp hstabμ).2.1
  · intro himp
    refine ⟨hstabG0, fun μ hμ hne ↦ ?_⟩
    have hsgn := prop_EE_J1_structure hh hDu hDv fᵤ fᵥ gᵤ gᵥ (hM μ hμ)
    have hJ3 : 0 < juryThree (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) :=
      prop_J3_monotonicity_of_stable .ie .ee hh.le hDu hDv (hM μ hμ) hstab0
    rw [isStableOnMode_iff_jury, isUnstableOnMode_iff_jury, hsgn.1, hsgn.2.1]
    constructor
    · constructor
      · rintro ⟨h1, _, _⟩; exact h1
      · intro hpos
        have hJ1 : 0 < juryOne (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) :=
          hsgn.1.mpr hpos
        exact ⟨hpos, himp μ hμ hJ1, hJ3⟩
    · constructor
      · rintro (h1 | h2 | h3)
        · exact h1
        · rcases lt_or_gt_of_ne hne with hn | hp
          · exact hn
          · exfalso
            have hJ2 := himp μ hμ (hsgn.1.mpr hp)
            linarith
        · exfalso; linarith
      · exact Or.inl

/-! ### 3. Affine Difference and Strong Dominance (`\ref{subsec:dominance}`) -/

/-- Affine difference identity between `P_{+1}^S(μ)` and `P_{-1}^S(μ)` (Section
`\ref{subsec:dominance}`). -/
theorem ieJuryPoly_diff_affine (s : ReactionScheme) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    let A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
    ieJuryPoly s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ - ieJuryPoly s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      2 * (A 0 0 + A 1 1) + 2 * h_t * μ * (Dᵥ * A 0 0 + Dᵤ * A 1 1) := by
  rw [ieJuryPoly_def, ieJuryPoly_def, iePolyB_def, iePolyB_def, iePolyC_def, iePolyC_def]
  ring

/-- Homogeneous trace decomposition `\eqref{eq:dominance_I_jury}`. -/
theorem diag_sum_eq_juryTwo_add_juryThree_sub_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A 0 0 + A 1 1 = juryTwo A + juryThree A - 2 := by
  rw [juryTwo_def, juryThree_def, Matrix.trace_fin_two]; ring

/-- Weighted diagonal decomposition `\eqref{eq:dominance_II_split}`. -/
theorem weighted_diag_eq_jury_split (Dᵤ Dᵥ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Dᵥ * A 0 0 + Dᵤ * A 1 1 =
      (Dᵤ + Dᵥ) / 2 * (juryTwo A + juryThree A - 2) + (Dᵥ - Dᵤ) / 2 * (A 0 0 - A 1 1) := by
  rw [juryTwo_def, juryThree_def, Matrix.trace_fin_two]; ring

/-- Equivalence between `J₁(G^{IE-S}(μ)) ≤ J₂(G^{IE-S}(μ))` for all `μ ≥ 0` and the strong
diagonal dominance inequalities `\eqref{eq:dominance_strong}`. -/
theorem ie_dominance_iff_strong (s : ReactionScheme) {h_t Dᵤ Dᵥ : ℝ}
    (hh : 0 < h_t) (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    let A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
    (∀ μ ≥ 0, juryOne (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ≤
        juryTwo (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)) ↔
      0 ≤ A 0 0 + A 1 1 ∧ 0 ≤ Dᵥ * A 0 0 + Dᵤ * A 1 1 := by
  dsimp only
  set A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
  have hle_iff : ∀ μ ≥ 0,
      juryOne (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ≤
        juryTwo (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ↔
      0 ≤ 2 * (A 0 0 + A 1 1) + 2 * h_t * μ * (Dᵥ * A 0 0 + Dᵤ * A 1 1) := by
    intro μ hμ
    have hu : 0 < 1 + h_t * Dᵤ * μ := by linarith [mul_nonneg (mul_nonneg hh.le hDu) hμ]
    have hv : 0 < 1 + h_t * Dᵥ * μ := by linarith [mul_nonneg (mul_nonneg hh.le hDv) hμ]
    have hden : 0 < (1 + h_t * Dᵤ * μ) * (1 + h_t * Dᵥ * μ) := mul_pos hu hv
    rw [juryOne_ie_eq_ieJuryPoly_div s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ hu.ne' hv.ne',
      juryTwo_ie_eq_ieJuryPoly_div s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ hu.ne' hv.ne',
      div_le_div_iff_of_pos_right hden, ← sub_nonneg, ieJuryPoly_diff_affine]
  have hall : (∀ μ ≥ 0, juryOne (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ≤
        juryTwo (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)) ↔
      (∀ μ ≥ 0, 0 ≤ 2 * (A 0 0 + A 1 1) + 2 * h_t * μ * (Dᵥ * A 0 0 + Dᵤ * A 1 1)) :=
    forall₂_congr fun μ hμ ↦ hle_iff μ hμ
  rw [hall]
  constructor
  · intro h
    have h0 : 0 ≤ A 0 0 + A 1 1 := by
      have h0' := h 0 le_rfl
      linarith
    refine ⟨h0, ?_⟩
    by_contra hneg
    push Not at hneg
    set S := -(Dᵥ * A 0 0 + Dᵤ * A 1 1)
    have hS : 0 < S := by dsimp [S]; linarith
    set μ := (2 * (A 0 0 + A 1 1) + 2) / (2 * h_t * S)
    have hμpos : 0 ≤ μ := div_nonneg (by linarith) (by positivity)
    have hm := h μ hμpos
    have hid : 2 * h_t * μ * (Dᵥ * A 0 0 + Dᵤ * A 1 1) = -(2 * (A 0 0 + A 1 1) + 2) := by
      rw [show Dᵥ * A 0 0 + Dᵤ * A 1 1 = -S by dsimp [S]; ring]
      dsimp [μ]; field_simp [hh.ne', hS.ne']
    linarith
  · rintro ⟨h1, h2⟩ μ hμ
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * h_t) hμ) h2]

/-- Evaluation of the dominance inequalities `\eqref{eq:imex_dominance}` for `EE` reaction. -/
theorem imex_dominance_eval (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    let A := reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ
    A 0 0 + A 1 1 = 2 + h_t * (fᵤ + gᵥ) ∧
      Dᵥ * A 0 0 + Dᵤ * A 1 1 = (Dᵤ + Dᵥ) + h_t * (Dᵤ * gᵥ + Dᵥ * fᵤ) := by
  dsimp only
  constructor <;> · simp; ring

/-! ### 4. IMEX Dominance Threshold and Theorem `thm:imex_sufficient` -/

/-- Explicit IMEX dominance time-step threshold `h_t^{dom}` (`\eqref{eq:imex_dominance_threshold}`).
-/
def imexDomThreshold (Dᵤ Dᵥ fᵤ gᵥ : ℝ) : ℝ :=
  let τ := fᵤ + gᵥ
  let m := Dᵤ * gᵥ + Dᵥ * fᵤ
  if m < 0 then min (2 / |τ|) ((Dᵤ + Dᵥ) / |m|) else 2 / |τ|

/-- Definitional unfolding of `imexDomThreshold`. -/
theorem imexDomThreshold_def (Dᵤ Dᵥ fᵤ gᵥ : ℝ) :
    imexDomThreshold Dᵤ Dᵥ fᵤ gᵥ =
      let τ := fᵤ + gᵥ
      let m := Dᵤ * gᵥ + Dᵥ * fᵤ
      if m < 0 then min (2 / |τ|) ((Dᵤ + Dᵥ) / |m|) else 2 / |τ| := rfl

/-- Strictly positive IMEX dominance threshold under `Dᵤ, Dᵥ > 0` and `fᵤ + gᵥ ≠ 0`. -/
theorem imexDomThreshold_pos {Dᵤ Dᵥ fᵤ gᵥ : ℝ} (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ)
    (hτ : fᵤ + gᵥ ≠ 0) : 0 < imexDomThreshold Dᵤ Dᵥ fᵤ gᵥ := by
  rw [imexDomThreshold_def]; dsimp only
  have ha : 0 < 2 / |fᵤ + gᵥ| := div_pos zero_lt_two (abs_pos.mpr hτ)
  split_ifs with hm
  · exact lt_min ha (div_pos (by linarith) (abs_pos.mpr hm.ne))
  · exact ha

/-- First branch of `thm:imex_sufficient`: in a continuous Turing regime
`m > 2 √(Dᵤ Dᵥ δ*)`, homogeneous admissibility `0 < h_t < homThresholdEE` already guarantees
`J₂(G^{IMEX}(μ)) > 0` for all `μ ≥ 0`, hence exact Turing-region preservation on any nonnegative
mode set `M`. -/
theorem thm_imex_sufficient_turing_regime (M : Set ℝ) (hM : ∀ μ ∈ M, 0 ≤ μ)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ h_t : ℝ} (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ)
    (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hm : 2 * Real.sqrt (Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ)) < Dᵤ * gᵥ + Dᵥ * fᵤ)
    (hh : 0 < h_t) (hhom : h_t < homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ)) :
    IsTuringPreservingOn M .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ∧
      ∀ μ ≥ 0, 0 < juryTwo (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  have hm_pos : 0 < Dᵤ * gᵥ + Dᵥ * fᵤ := by
    have hs : 0 ≤ Real.sqrt (Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ)) := Real.sqrt_nonneg _
    linarith
  have hstab0 : IsStableOnMode (reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ) :=
    (homThresholdEE_iff hkin hh).mpr hhom
  have hC2 : 0 < iePolyC .ee 1 h_t fᵤ fᵥ gᵤ gᵥ := by
    rw [iePolyC_pos_one_eq_juryTwo]
    exact ((isStableOnMode_iff_jury _).mp hstab0).2.1
  have hB2 : 0 < iePolyB .ee 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
    rw [iePolyB_ee_pos]; positivity
  have hA : 0 < iePolyA h_t Dᵤ Dᵥ := by rw [iePolyA_def]; positivity
  have hJ2 : ∀ μ ≥ 0, 0 < juryTwo (modalAmpMatrix .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
    intro μ hμ
    have hu : 0 < 1 + h_t * Dᵤ * μ := by positivity
    have hv : 0 < 1 + h_t * Dᵥ * μ := by positivity
    rw [juryTwo_ie_eq_ieJuryPoly_div .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ hu.ne' hv.ne']
    refine div_pos ?_ (mul_pos hu hv)
    rw [ieJuryPoly_def]
    nlinarith [sq_nonneg μ, mul_nonneg hB2.le hμ]
  refine ⟨?_, hJ2⟩
  exact (prop_imex_exact_preservation M hM hDu.le hDv.le hkin hh hhom).mpr
    fun μ hμ _ ↦ hJ2 μ (hM μ hμ)

/-- Second branch of `thm:imex_sufficient`: under `0 < h_t < min h_t^{dom} homThresholdEE`, both
strong dominance inequalities hold, so IMEX is Turing-region preserving on any nonnegative mode
set `M`. -/
theorem thm_imex_sufficient_stable_regime (M : Set ℝ) (hM : ∀ μ ∈ M, 0 ≤ μ)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ h_t : ℝ} (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ)
    (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) (hh : 0 < h_t)
    (hmin : h_t < min (imexDomThreshold Dᵤ Dᵥ fᵤ gᵥ)
      (homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ))) :
    IsTuringPreservingOn M .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  have hdom_lt : h_t < imexDomThreshold Dᵤ Dᵥ fᵤ gᵥ := lt_of_lt_of_le hmin (min_le_left _ _)
  have hhom_lt : h_t < homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ) :=
    lt_of_lt_of_le hmin (min_le_right _ _)
  rw [imexDomThreshold_def] at hdom_lt
  dsimp only at hdom_lt
  set τ := fᵤ + gᵥ
  set m := Dᵤ * gᵥ + Dᵥ * fᵤ
  have hτ : τ < 0 := hkin.1
  have habs_τ : |τ| = -τ := abs_of_neg hτ
  have hineq1 : 0 ≤ 2 + h_t * τ := by
    have hlt1 : h_t < 2 / (-τ) := by
      rw [← habs_τ]
      split_ifs at hdom_lt with hm
      · exact lt_of_lt_of_le hdom_lt (min_le_left _ _)
      · exact hdom_lt
    have hmul : h_t * (-τ) < 2 := (lt_div_iff₀ (by linarith)).mp hlt1
    linarith
  have hineq2 : 0 ≤ (Dᵤ + Dᵥ) + h_t * m := by
    by_cases hm : m < 0
    · simp only [hm, ↓reduceIte] at hdom_lt
      have hlt2 : h_t < (Dᵤ + Dᵥ) / (-m) := by
        have habs_m : |m| = -m := abs_of_neg hm
        rw [← habs_m]
        exact lt_of_lt_of_le hdom_lt (min_le_right _ _)
      have hmul : h_t * (-m) < Dᵤ + Dᵥ := (lt_div_iff₀ (by linarith)).mp hlt2
      linarith
    · push Not at hm
      nlinarith
  have hdom_str := imex_dominance_eval h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ
  have hle_all := (ie_dominance_iff_strong .ee hh hDu.le hDv.le fᵤ fᵥ gᵤ gᵥ).mpr
    ⟨by rw [hdom_str.1]; exact hineq1, by rw [hdom_str.2]; exact hineq2⟩
  exact (prop_imex_exact_preservation M hM hDu.le hDv.le hkin hh hhom_lt).mpr
    fun μ hμ hJ1 ↦ lt_of_lt_of_le hJ1 (hle_all μ (hM μ hμ))

/-- **Theorem (`thm:imex_sufficient`)**: Unified sufficient condition for Turing-region
preservation of IMEX across the continuous Turing regime (`m > 2 √(Dᵤ Dᵥ δ*)`) and the
Turing-stable regime (`m ≤ 2 √(Dᵤ Dᵥ δ*)`). -/
theorem thm_imex_sufficient (M : Set ℝ) (hM : ∀ μ ∈ M, 0 ≤ μ)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ h_t : ℝ} (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ)
    (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) (hh : 0 < h_t)
    (hcond : (2 * Real.sqrt (Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ)) < Dᵤ * gᵥ + Dᵥ * fᵤ ∧
        h_t < homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ)) ∨
      (Dᵤ * gᵥ + Dᵥ * fᵤ ≤ 2 * Real.sqrt (Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ)) ∧
        h_t < min (imexDomThreshold Dᵤ Dᵥ fᵤ gᵥ)
          (homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ)))) :
    IsTuringPreservingOn M .ie .ee h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  rcases hcond with ⟨hm, hhom⟩ | ⟨_, hmin⟩
  · exact (thm_imex_sufficient_turing_regime M hM hDu hDv hkin hm hh hhom).1
  · exact thm_imex_sufficient_stable_regime M hM hDu hDv hkin hh hmin

/-! ### 5. Motivating Gierer–Meinhardt Witnesses for Theorem `thm:imex_sufficient` -/

/-- In Example 2 (`exampleTwoGM`), the continuous Turing regime condition `m > 2 √(Dᵤ Dᵥ δ*)`
and `h_t = 0.05 < homThresholdEE` hold, so IMEX preserves the continuous Turing region on all
nonnegative modes `[0, ∞)`. -/
theorem exampleTwo_imex_preserves_by_sufficient :
    let J := gmReactionJacobian exampleTwoGM
    let fᵤ := J 0 0; let fᵥ := J 0 1; let gᵤ := J 1 0; let gᵥ := J 1 1
    let h_t : ℝ := 1 / 20
    2 * Real.sqrt (exampleTwoGM.Du * exampleTwoGM.Dv * (fᵤ * gᵥ - fᵥ * gᵤ)) <
        exampleTwoGM.Du * gᵥ + exampleTwoGM.Dv * fᵤ ∧
      h_t < homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ) ∧
      IsTuringPreservingOn (Set.Ici 0) .ie .ee h_t exampleTwoGM.Du exampleTwoGM.Dv fᵤ fᵥ gᵤ gᵥ := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleTwoGM_jacobian_entries
  rw [h00, h01, h10, h11, exampleTwoGM_Du, exampleTwoGM_Dv]
  have hkin : IsKineticStable (65335 / 26933) (-2000000000 / 725386489) (26933 / 1000) (-10) := by
    rw [isKineticStable_iff]; norm_num
  have hm : 2 * Real.sqrt ((1 : ℝ) * 160 *
      (65335 / 26933 * (-10) - -2000000000 / 725386489 * (26933 / 1000))) <
      1 * (-10) + 160 * (65335 / 26933) := by
    have hsq : Real.sqrt ((1 : ℝ) * 160 *
        (65335 / 26933 * (-10) - -2000000000 / 725386489 * (26933 / 1000))) < 90 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hhom : (1 / 20 : ℝ) < homThresholdEE ((65335 / 26933) + (-10))
      (65335 / 26933 * (-10) - -2000000000 / 725386489 * (26933 / 1000)) := by
    rw [homThresholdEE_def]
    simp only [show ¬ (4 * (65335 / 26933 * (-10) -
        -2000000000 / 725386489 * (26933 / 1000)) ≤
        ((65335 / 26933 : ℝ) + (-10)) ^ 2) by norm_num, ↓reduceIte]
    norm_num
  refine ⟨hm, hhom, (thm_imex_sufficient_turing_regime (Set.Ici 0) (fun _ h ↦ h)
    (by norm_num) (by norm_num) hkin hm (by norm_num) hhom).1⟩

/-- In Example 1 (`exampleOneGM`), `m < 0`, `h_t^{dom} = 1118/3681 ≈ 0.3037 < 0.67`, and at
`h_t = 0.67 < homThresholdEE` the second dominance inequality fails (`(Dᵤ + Dᵥ) + h_t m < 0`). -/
theorem exampleOne_imex_dominance_fail_witness :
    let J := gmReactionJacobian exampleOneGM
    let fᵤ := J 0 0; let fᵥ := J 0 1; let gᵤ := J 1 0; let gᵥ := J 1 1
    let h_t : ℝ := 67 / 100
    imexDomThreshold exampleOneGM.Du exampleOneGM.Dv fᵤ gᵥ = 1118 / 3681 ∧
      imexDomThreshold exampleOneGM.Du exampleOneGM.Dv fᵤ gᵥ < h_t ∧
      h_t < homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ) ∧
      (exampleOneGM.Du + exampleOneGM.Dv) + h_t * (exampleOneGM.Du * gᵥ + exampleOneGM.Dv * fᵤ) <
        0 := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleOneGM_jacobian_entries
  rw [h00, h01, h10, h11, exampleOneGM_Du, exampleOneGM_Dv]
  have hdom : imexDomThreshold 1 12 (-148 / 43) (-3 / 2) = 1118 / 3681 := by
    rw [imexDomThreshold_def]; dsimp only
    simp only [show ((1 : ℝ) * (-3 / 2) + 12 * (-148 / 43) : ℝ) < 0 by norm_num, ↓reduceIte]
    norm_num
  have hhom : (67 / 100 : ℝ) < homThresholdEE (-148 / 43 + -3 / 2)
      (-148 / 43 * (-3 / 2) - -72 / 9245 * (215 / 2)) := by
    rw [homThresholdEE_def]
    simp only [show 4 * (-148 / 43 * (-3 / 2) - -72 / 9245 * (215 / 2)) ≤
        (-148 / 43 + -3 / 2 : ℝ) ^ 2 by norm_num, ↓reduceIte]
    have hval : (-148 / 43 * (-3 / 2) - -72 / 9245 * (215 / 2) : ℝ) = 6 := by norm_num
    rw [hval]
    have hs : Real.sqrt ((-148 / 43 + -3 / 2 : ℝ) ^ 2 - 4 * 6) < 56 / 86 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  exact ⟨hdom, by rw [hdom]; norm_num, hhom, by norm_num⟩

end Papers.arxiv_2606_23211
