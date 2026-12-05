module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12271.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Signal-to-Noise Assumptions, SLLN Specializations, and Ridge Calibration

Asymptotic signal-to-noise assumptions `(A1)`–`(A5)`, `(PD)`, `(A3*)`, `(A4*)`, empirical block
operator-norm bounds, regimewise SLLN implications, and sharp ridge calibration under standard Lean
axioms, following Section 2 and Subsection 4.1 of Hubeyb Gurdogan and Georg Menz, *A Sharp
Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation* (`arXiv:2609.12271`).

## Main declarations

- `HasBoundedSecondMoment`, `HasRegimeSLLN`, `HasPosDefSecondMoment`, `HasWeakSignalSep`,
  `HasAposterioriSignalSep`, `HasAprioriSignalSep`, `HasOptWeakSignalSep`,
  `HasOptAposterioriSignalSep`
- `limsup_ereal_add_le_of_nonneg`, `limsup_ereal_coe_mul_le`,
  `limsup_spectralNorm_empSecondMoment_le`, `betweenSeparation_lt_top`,
  `withinSeparation_lt_top_of_hasWeakSignalSep`,
  `withinSeparation_lt_top_of_hasAposterioriSignalSep`
- `hasWeakSignalSep_iff`, `hasAposterioriSignalSep_iff`, `hasAprioriSignalSep_iff`
- `spectralCeiling_eq_of_hasRegimeSLLN`, `spectralFloor_eq_of_hasRegimeSLLN`,
  `withinSeparation_eq_zero_of_hasRegimeSLLN`, `betweenSeparation_eq_of_hasRegimeSLLN`,
  `hasBoundedSecondMoment_of_hasRegimeSLLN`, `hasAprioriSignalSep_of_hasRegimeSLLN`,
  `hasAposterioriSignalSep_of_hasRegimeSLLN`, `hasWeakSignalSep_of_hasRegimeSLLN`,
  `hasAposterioriSignalSep_of_hasAprioriSignalSep`, `hasWeakSignalSep_of_hasAposterioriSignalSep`
- `hasWeakSignalSep_of_hasOptWeakSignalSep_of_lt`,
  `hasWeakSignalSep_of_hasOptWeakSignalSep_of_neg`,
  `hasAposterioriSignalSep_of_hasOptAposterioriSignalSep_of_lt`,
  `hasAposterioriSignalSep_of_hasOptAposterioriSignalSep_of_neg`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`(A1)`–`(A5)`, `(PD)`, `(A3*)`, `(A4*)`, `rem:assumptions_as_signal_to_noise_ratios`,
`rem:ridge_regularization_and_SNR`, `lem:opnorm_Sigma_ab`.

## Formalization Notes

- Statement discrepancy in `rem:ridge_regularization_and_SNR` (`main.tex` L510 and L527): the
  displayed ridge bounds write weak inequalities `\varepsilon \ge \max\{0, \dots\}` for `(A3*)` to
  imply `(A3)` and `(A4*)` to imply `(A4)`. When the threshold fraction is positive, choosing
  `\varepsilon` equal to the threshold produces equality rather than the strict inequality required
  by `(A3)` and `(A4)` (see `README.md#formalization-notes` and the counterexample on
  `sharpSeries (1 / 5) 1 2` in `Papers/arxiv_2609_12271/Sharpness.lean`). Strict `>` above the
  threshold (or `0 ≤ ε` when the numerator is strictly negative) yields the valid implication.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_12271

section AssumptionsSection
variable {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)

/-! ### 1. Signal-to-Noise Assumptions and Empirical Block Norm Bounds -/

/-- Assumption `(A1)`: bounded break-anchored asymptotic spectral ceiling (`M < ∞`). -/
def HasBoundedSecondMoment (θ : ℝ) : Prop := spectralCeiling y θ < ⊤

/-- Assumption `(A2)`: regimewise strong law of large numbers with distinct PSD limits. -/
def HasRegimeSLLN (θ : ℝ) (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  SigmaLe.PosSemidef ∧ SigmaGt.PosSemidef ∧ SigmaLe ≠ SigmaGt ∧
    (∀ a b : ℝ, InLeftRegime θ a b →
      Filter.Tendsto (fun n ↦ empSecondMoment y n a b) Filter.atTop (nhds SigmaLe)) ∧
    (∀ a b : ℝ, InRightRegime θ a b →
      Filter.Tendsto (fun n ↦ empSecondMoment y n a b) Filter.atTop (nhds SigmaGt))

/-- Assumption `(PD)`: positive asymptotic minimum-eigenvalue floor (`0 < m`). -/
def HasPosDefSecondMoment [NeZero q] (θ : ℝ) : Prop := 0 < spectralFloor y θ

/-- Assumption `(A3)`: weak signal-separation condition relative to `(M + ε) / (m + ε)`. -/
def HasWeakSignalSep [NeZero q] (θ ε : ℝ) : Prop :=
  (spectralCeiling y θ + (ε : EReal)) * withinSeparation y θ <
    (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ

/-- Assumption `(A4)`: a posteriori strong signal-separation condition with factor
`2 √(θ (1 - θ))`. -/
def HasAposterioriSignalSep [NeZero q] (θ ε : ℝ) : Prop :=
  (spectralCeiling y θ + (ε : EReal)) * withinSeparation y θ <
    ((2 * Real.sqrt (θ * (1 - θ)) : ℝ) : EReal) *
      (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ

/-- Assumption `(A5)`: a priori strong signal-separation condition with factor
`2 √(δ (1 - δ))`. -/
def HasAprioriSignalSep [NeZero q] (θ δ ε : ℝ) : Prop :=
  (spectralCeiling y θ + (ε : EReal)) * withinSeparation y θ <
    ((2 * Real.sqrt (δ * (1 - δ)) : ℝ) : EReal) *
      (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ

/-- Assumption `(A3*)`: ridge-optimized weak signal separation (`Δ_within < Δ_between`). -/
def HasOptWeakSignalSep (θ : ℝ) : Prop := withinSeparation y θ < betweenSeparation y θ

/-- Assumption `(A4*)`: ridge-optimized global signal-separation condition. -/
def HasOptAposterioriSignalSep (θ : ℝ) : Prop :=
  withinSeparation y θ < ((2 * Real.sqrt (θ * (1 - θ)) : ℝ) : EReal) * betweenSeparation y θ

theorem hasBoundedSecondMoment_def (θ : ℝ) :
    HasBoundedSecondMoment y θ ↔ spectralCeiling y θ < ⊤ := Iff.rfl
@[simp, grind =] theorem hasBoundedSecondMoment_iff (θ : ℝ) :
    HasBoundedSecondMoment y θ ↔ spectralCeiling y θ < ⊤ := Iff.rfl

theorem hasRegimeSLLN_def (θ : ℝ) (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) :
    HasRegimeSLLN y θ SigmaLe SigmaGt ↔ SigmaLe.PosSemidef ∧ SigmaGt.PosSemidef ∧
      SigmaLe ≠ SigmaGt ∧ (∀ a b : ℝ, InLeftRegime θ a b →
        Filter.Tendsto (fun n ↦ empSecondMoment y n a b) Filter.atTop (nhds SigmaLe)) ∧
      (∀ a b : ℝ, InRightRegime θ a b →
        Filter.Tendsto (fun n ↦ empSecondMoment y n a b) Filter.atTop (nhds SigmaGt)) := Iff.rfl

theorem hasPosDefSecondMoment_def [NeZero q] (θ : ℝ) :
    HasPosDefSecondMoment y θ ↔ 0 < spectralFloor y θ := Iff.rfl
@[simp, grind =] theorem hasPosDefSecondMoment_iff [NeZero q] (θ : ℝ) :
    HasPosDefSecondMoment y θ ↔ 0 < spectralFloor y θ := Iff.rfl

theorem hasWeakSignalSep_def [NeZero q] (θ ε : ℝ) : HasWeakSignalSep y θ ε ↔
    (spectralCeiling y θ + (ε : EReal)) * withinSeparation y θ <
      (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ := Iff.rfl

theorem hasAposterioriSignalSep_def [NeZero q] (θ ε : ℝ) : HasAposterioriSignalSep y θ ε ↔
    (spectralCeiling y θ + (ε : EReal)) * withinSeparation y θ <
      ((2 * Real.sqrt (θ * (1 - θ)) : ℝ) : EReal) *
        (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ := Iff.rfl

theorem hasAprioriSignalSep_def [NeZero q] (θ δ ε : ℝ) : HasAprioriSignalSep y θ δ ε ↔
    (spectralCeiling y θ + (ε : EReal)) * withinSeparation y θ <
      ((2 * Real.sqrt (δ * (1 - δ)) : ℝ) : EReal) *
        (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ := Iff.rfl

theorem hasOptWeakSignalSep_def (θ : ℝ) :
    HasOptWeakSignalSep y θ ↔ withinSeparation y θ < betweenSeparation y θ := Iff.rfl
@[simp, grind =] theorem hasOptWeakSignalSep_iff_isDominantBreakpoint (θ : ℝ) :
    HasOptWeakSignalSep y θ ↔ IsDominantBreakpoint y θ := (isDominantBreakpoint_def y θ).symm

theorem hasOptAposterioriSignalSep_def (θ : ℝ) : HasOptAposterioriSignalSep y θ ↔
    withinSeparation y θ < ((2 * Real.sqrt (θ * (1 - θ)) : ℝ) : EReal) * betweenSeparation y θ :=
  Iff.rfl

/-- Subadditivity of `Filter.limsup` in `EReal` for nonnegative sequences. -/
theorem limsup_ereal_add_le_of_nonneg {f g : ℕ → EReal}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) : Filter.limsup (fun n ↦ f n + g n) Filter.atTop ≤
      Filter.limsup f Filter.atTop + Filter.limsup g Filter.atTop := by
  have h0 : ∀ {u : ℕ → EReal}, (∀ n, 0 ≤ u n) → 0 ≤ Filter.limsup u Filter.atTop :=
    fun hu ↦ (liminf_coe_nonneg fun _ ↦ le_rfl).trans <|
      (Filter.liminf_le_liminf (Filter.Eventually.of_forall hu)).trans Filter.liminf_le_limsup
  rcases eq_or_ne (Filter.limsup f Filter.atTop) ⊤ with hft | hft
  · rw [hft, EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (h0 hg)))]
    exact le_top
  rcases eq_or_ne (Filter.limsup g Filter.atTop) ⊤ with hgt | hgt
  · rw [hgt, EReal.add_top_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (h0 hf)))]
    exact le_top
  have haf := (EReal.coe_toReal hft (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (h0 hf)))).symm
  have hag := (EReal.coe_toReal hgt (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (h0 hg)))).symm
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rw [haf, hag, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz
  set δ := (z - ((Filter.limsup f Filter.atTop).toReal + (Filter.limsup g Filter.atTop).toReal)) / 2
  have ev1 := Filter.eventually_lt_of_limsup_lt (show Filter.limsup f Filter.atTop <
    (((Filter.limsup f Filter.atTop).toReal + δ : ℝ) : EReal) by
    rw [haf, EReal.coe_lt_coe_iff]; dsimp [δ]; linarith)
  have ev2 := Filter.eventually_lt_of_limsup_lt (show Filter.limsup g Filter.atTop <
    (((Filter.limsup g Filter.atTop).toReal + δ : ℝ) : EReal) by
    rw [hag, EReal.coe_lt_coe_iff]; dsimp [δ]; linarith)
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [ev1, ev2] with n hn1 hn2
  exact (add_le_add hn1.le hn2.le).trans_eq (by norm_cast; dsimp [δ]; ring)

/-- Multiplicative homogeneity upper bound for `Filter.limsup` in `EReal` with a positive limit. -/
theorem limsup_ereal_coe_mul_le {c : ℕ → ℝ} {c₀ : ℝ} {f : ℕ → EReal}
    (hc_nonneg : ∀ᶠ n in Filter.atTop, 0 ≤ c n) (hc0 : 0 < c₀)
    (htend : Filter.Tendsto c Filter.atTop (nhds c₀)) (hf : ∀ᶠ n in Filter.atTop, 0 ≤ f n) :
    Filter.limsup (fun n ↦ (c n : EReal) * f n) Filter.atTop ≤
      (c₀ : EReal) * Filter.limsup f Filter.atTop := by
  have hf0 : 0 ≤ Filter.limsup f Filter.atTop := (liminf_coe_nonneg fun _ ↦ le_rfl).trans <|
    (Filter.liminf_le_liminf hf).trans Filter.liminf_le_limsup
  rcases eq_or_ne (Filter.limsup f Filter.atTop) ⊤ with hft | hft
  · rw [hft, EReal.coe_mul_top_of_pos hc0]; exact le_top
  have hfb := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hf0)
  set L := (Filter.limsup f Filter.atTop).toReal
  have hL : Filter.limsup f Filter.atTop = (L : EReal) := (EReal.coe_toReal hft hfb).symm
  have hL0 : 0 ≤ L := EReal.toReal_nonneg hf0
  rw [hL, ← EReal.coe_mul]; by_contra! hgt
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hgt
  rw [EReal.coe_lt_coe_iff] at hr1
  set ε := min (1 / 2 : ℝ) ((r - c₀ * L) / (2 * (c₀ + L + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hr1) (by linarith))
  have hbound : (c₀ + ε) * (L + ε) < r := by
    have h1 : ε ≤ 1 / 2 := min_le_left _ _
    have h2 : ε * (2 * (c₀ + L + 1)) ≤ r - c₀ * L :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq
        (div_mul_cancel₀ _ (by linarith))
    nlinarith
  have evc : ∀ᶠ n in Filter.atTop, (c n : EReal) < ((c₀ + ε : ℝ) : EReal) :=
    (htend.eventually (gt_mem_nhds (by linarith : c₀ < c₀ + ε))).mono fun _ h ↦
      EReal.coe_lt_coe_iff.mpr h
  have evf := Filter.eventually_lt_of_limsup_lt (show Filter.limsup f Filter.atTop <
    ((L + ε : ℝ) : EReal) by rw [hL, EReal.coe_lt_coe_iff]; linarith)
  refine hr2.not_ge (Filter.limsup_le_of_le (by isBoundedDefault) ?_)
  filter_upwards [hc_nonneg, hf, evc, evf] with n hcn hfn hcn_lt hfn_lt
  exact (mul_le_mul hcn_lt.le hfn_lt.le hfn (EReal.coe_nonneg.mpr (by linarith))).trans
    (by rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact hbound.le)

private lemma limsup_spectralNorm_sameRegime_le {θ a b a₀ b₀ : ℝ}
    (hsr : SameRegimePairs θ a b a₀ b₀) (hba : IsBreakAnchored θ a₀ b₀) :
    Filter.limsup (fun n ↦ (Matrix.spectralNorm (empSecondMoment y n a b) : EReal))
      Filter.atTop ≤ withinSeparation y θ + spectralCeiling y θ := by
  open scoped Matrix.Norms.Frobenius in
  have hpt : ∀ n, (Matrix.spectralNorm (empSecondMoment y n a b) : EReal) ≤
      (‖empSecondMoment y n a b - empSecondMoment y n a₀ b₀‖ : EReal) +
        (Matrix.spectralNorm (empSecondMoment y n a₀ b₀) : EReal) := fun n ↦ by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hadd := Matrix.spectralNorm_add_le
      (empSecondMoment y n a b - empSecondMoment y n a₀ b₀) (empSecondMoment y n a₀ b₀)
    rw [sub_add_cancel] at hadd
    exact hadd.trans (add_le_add (Matrix.spectralNorm_le_frobenius_norm _) le_rfl)
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hpt)).trans
    ((limsup_ereal_add_le_of_nonneg (fun _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
      (fun _ ↦ EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg _))).trans
      (add_le_add (withinSeparation_ge y hsr) (spectralCeiling_ge y hba)))

/-- Asymptotic operator-norm bound `limsup ‖Σ̂_{a:b}‖ ≤ Δ_within + M` for every macroscopic block
`0 ≤ a < b ≤ 1`. -/
theorem limsup_spectralNorm_empSecondMoment_le {θ a b : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : Filter.limsup (fun n ↦
      (Matrix.spectralNorm (empSecondMoment y n a b) : EReal)) Filter.atTop ≤
      withinSeparation y θ + spectralCeiling y θ := by
  by_cases hbθ : b ≤ θ
  · exact limsup_spectralNorm_sameRegime_le y (sameRegimePairs_iff.mpr
      (.inl ⟨inLeftRegime_iff.mpr ⟨ha, hab, hbθ⟩, inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩⟩))
      (isBreakAnchored_zero_left hθ.1)
  · push Not at hbθ
    by_cases hθa : θ ≤ a
    · exact limsup_spectralNorm_sameRegime_le y (sameRegimePairs_iff.mpr
        (.inr ⟨inRightRegime_iff.mpr ⟨hθa, hab, hb⟩,
          inRightRegime_iff.mpr ⟨le_rfl, hθ.2, le_rfl⟩⟩))
        (isBreakAnchored_right_one hθ.2)
    · push Not at hθa
      have hev : ∀ᶠ n in Filter.atTop, (Matrix.spectralNorm (empSecondMoment y n a b) : EReal) ≤
          max (Matrix.spectralNorm (empSecondMoment y n a θ) : EReal)
            (Matrix.spectralNorm (empSecondMoment y n θ b) : EReal) := by
        filter_upwards [macroBlock_nonempty_eventually ha hθa hθ.2.le,
          macroBlock_nonempty_eventually hθ.1.le hbθ hb] with n hnL hnR
        rw [le_max_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, ← le_max_iff,
          empSecondMoment_union y n hθa.le hbθ.le hnL hnR]
        set cL := ((macroBlock n a θ).card : ℝ); set cR := ((macroBlock n θ b).card : ℝ)
        have hcL : 0 ≤ cL := Nat.cast_nonneg _; have hcR : 0 ≤ cR := Nat.cast_nonneg _
        have hc_pos : 0 < cL + cR :=
          add_pos (Nat.cast_pos.mpr hnL.card_pos) (Nat.cast_pos.mpr hnR.card_pos)
        calc Matrix.spectralNorm ((cL / (cL + cR)) • empSecondMoment y n a θ +
              (cR / (cL + cR)) • empSecondMoment y n θ b)
            ≤ (cL / (cL + cR)) * Matrix.spectralNorm (empSecondMoment y n a θ) +
                (cR / (cL + cR)) * Matrix.spectralNorm (empSecondMoment y n θ b) := by
              refine (Matrix.spectralNorm_add_le _ _).trans_eq ?_
              rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul,
                abs_of_nonneg (div_nonneg hcL hc_pos.le), abs_of_nonneg (div_nonneg hcR hc_pos.le)]
          _ ≤ (cL / (cL + cR) + cR / (cL + cR)) *
                max (Matrix.spectralNorm (empSecondMoment y n a θ))
                  (Matrix.spectralNorm (empSecondMoment y n θ b)) := by
              rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _)
                (div_nonneg hcL hc_pos.le)) (mul_le_mul_of_nonneg_left (le_max_right _ _)
                (div_nonneg hcR hc_pos.le))
          _ = _ := by rw [← add_div, div_self hc_pos.ne', one_mul]
      refine (Filter.limsup_le_limsup hev).trans ?_
      rw [_root_.limsup_max]
      exact max_le
        (limsup_spectralNorm_sameRegime_le y (sameRegimePairs_iff.mpr
          (.inl ⟨inLeftRegime_iff.mpr ⟨ha, hθa, le_rfl⟩,
            inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩⟩)) (isBreakAnchored_zero_left hθ.1))
        (limsup_spectralNorm_sameRegime_le y (sameRegimePairs_iff.mpr
          (.inr ⟨inRightRegime_iff.mpr ⟨le_rfl, hbθ, hb⟩,
            inRightRegime_iff.mpr ⟨le_rfl, hθ.2, le_rfl⟩⟩)) (isBreakAnchored_right_one hθ.2))

/-- Finiteness of `spectralCeiling` implies finiteness of `betweenSeparation`. -/
theorem betweenSeparation_lt_top {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : spectralCeiling y θ < ⊤) : betweenSeparation y θ < ⊤ := by
  have hpt : ∀ n : ℕ, (open scoped Matrix.Norms.Frobenius in
      (‖empSecondMoment y n 0 θ - empSecondMoment y n θ 1‖ : EReal)) ≤
      (Real.sqrt q : EReal) * ((Matrix.spectralNorm (empSecondMoment y n 0 θ) : EReal) +
        (Matrix.spectralNorm (empSecondMoment y n θ 1) : EReal)) := fun n ↦ by
    open scoped Matrix.Norms.Frobenius in
    rw [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have h1 := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm
      (empSecondMoment y n 0 θ - empSecondMoment y n θ 1)
    rw [Fintype.card_fin, ← Matrix.spectralNorm_eq_l2OpNorm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le _ _) (Real.sqrt_nonneg _))
  have hbound := (betweenSeparation_le y (crossRegimePairs_endpoints hθ)).trans
    (le_trans Filter.liminf_le_limsup (Filter.limsup_le_limsup (Filter.Eventually.of_forall hpt)))
  rcases eq_or_ne q 0 with rfl | hq
  · exact lt_of_le_of_lt hbound (by simp [Filter.limsup_const])
  · have hsum_lt : Filter.limsup (fun n ↦ (Matrix.spectralNorm (empSecondMoment y n 0 θ) : EReal) +
        (Matrix.spectralNorm (empSecondMoment y n θ 1) : EReal)) Filter.atTop < ⊤ :=
      lt_of_le_of_lt ((limsup_ereal_add_le_of_nonneg
        (fun n ↦ EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg (empSecondMoment y n 0 θ)))
        (fun n ↦ EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg (empSecondMoment y n θ 1)))).trans
        (add_le_add (spectralCeiling_ge y (isBreakAnchored_zero_left hθ.1))
          (spectralCeiling_ge y (isBreakAnchored_right_one hθ.2)))) (EReal.add_lt_top hM.ne hM.ne)
    have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq))
    have hmul := limsup_ereal_coe_mul_le (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      hsqrt tendsto_const_nhds (Filter.Eventually.of_forall fun n ↦ add_nonneg
        (EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg (empSecondMoment y n 0 θ)))
        (EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg (empSecondMoment y n θ 1))))
    exact lt_of_le_of_lt (hbound.trans hmul) ((EReal.mul_ne_top _ _).mpr
      ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.mpr hsqrt.le),
       .inl (EReal.coe_ne_top _), .inr hsum_lt.ne⟩).lt_top

/-- Coercion recovery `x = (x.toReal : EReal)` for `0 ≤ x < ⊤`. -/
theorem ereal_eq_toReal_of_nonneg_lt_top {x : EReal} (hx0 : 0 ≤ x) (hxt : x < ⊤) :
    x = (x.toReal : EReal) :=
  (EReal.coe_toReal hxt.ne (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hx0))).symm

theorem sqrt_theta_one_sub_theta_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    0 < 2 * Real.sqrt (θ * (1 - θ)) :=
  mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hθ.1 (sub_pos.mpr hθ.2)))

theorem sqrt_theta_one_sub_theta_le_one (θ : ℝ) : 2 * Real.sqrt (θ * (1 - θ)) ≤ 1 := by
  by_cases h : 0 ≤ θ * (1 - θ)
  · nlinarith [Real.sq_sqrt h, sq_nonneg (2 * θ - 1)]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), mul_zero]; norm_num

/-- Under `0 < ε ∨ (PD)`, Assumption `(A3)` forces `withinSeparation y θ < ⊤`. -/
theorem withinSeparation_lt_top_of_hasWeakSignalSep [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hA3 : HasWeakSignalSep y θ ε) : withinSeparation y θ < ⊤ := by
  have hmε_pos : (0 : EReal) < spectralFloor y θ + (ε : EReal) := by
    rcases hreg with hε_pos | hpd
    · exact Right.add_pos_of_nonneg_of_pos (spectralFloor_nonneg y θ) (EReal.coe_pos.mpr hε_pos)
    · exact Left.add_pos_of_pos_of_nonneg (hasPosDefSecondMoment_iff y θ |>.mp hpd)
        (EReal.coe_nonneg.mpr hε)
  have hMε_pos : (0 : EReal) < spectralCeiling y θ + (ε : EReal) :=
    lt_of_lt_of_le hmε_pos (add_le_add_left (spectralFloor_le_spectralCeiling y hθ) _)
  by_contra hW_not_lt
  have hW_top : withinSeparation y θ = ⊤ := top_unique (le_of_not_gt hW_not_lt)
  rw [hasWeakSignalSep_def, hW_top, EReal.mul_top_of_pos hMε_pos] at hA3
  exact not_top_lt hA3

private lemma real_sep_iff_aux [NeZero q] {θ c ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hc : 0 < c)
    (hM : spectralCeiling y θ < ⊤) (hW : withinSeparation y θ < ⊤)
    (hmε : 0 < (spectralFloor y θ).toReal + ε) :
    ((spectralCeiling y θ + (ε : EReal)) * withinSeparation y θ <
      (c : EReal) * (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ) ↔
      (1 / c) * (((spectralCeiling y θ).toReal + ε) / ((spectralFloor y θ).toReal + ε)) *
        (withinSeparation y θ).toReal < (betweenSeparation y θ).toReal := by
  have hm_lt := spectralFloor_lt_top y hθ hM; have hB_lt := betweenSeparation_lt_top y hθ hM
  conv_lhs => rw [ereal_eq_toReal_of_nonneg_lt_top (spectralCeiling_nonneg y hθ) hM,
    ereal_eq_toReal_of_nonneg_lt_top (spectralFloor_nonneg y θ) hm_lt,
    ereal_eq_toReal_of_nonneg_lt_top (withinSeparation_nonneg y hθ) hW,
    ereal_eq_toReal_of_nonneg_lt_top (betweenSeparation_nonneg y θ) hB_lt]
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
    EReal.coe_lt_coe_iff, ← div_lt_iff₀' (mul_pos hc hmε)]
  constructor <;> intro h <;> convert h using 1 <;> field_simp [hc.ne', hmε.ne']

/-- Real-valued ratio characterization of Assumption `(A3)` when `M, Δ_within < ∞` and
`0 < m + ε`. -/
theorem hasWeakSignalSep_iff [NeZero q] {θ ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : spectralCeiling y θ < ⊤) (hW : withinSeparation y θ < ⊤)
    (hmε : 0 < (spectralFloor y θ).toReal + ε) : HasWeakSignalSep y θ ε ↔
      ((spectralCeiling y θ).toReal + ε) / ((spectralFloor y θ).toReal + ε) *
        (withinSeparation y θ).toReal < (betweenSeparation y θ).toReal := by
  simpa only [HasWeakSignalSep, EReal.coe_one, one_mul, div_one] using
    real_sep_iff_aux y hθ one_pos hM hW hmε

/-- Real-valued ratio characterization of Assumption `(A4)` when `M, Δ_within < ∞` and
`0 < m + ε`. -/
theorem hasAposterioriSignalSep_iff [NeZero q] {θ ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : spectralCeiling y θ < ⊤) (hW : withinSeparation y θ < ⊤)
    (hmε : 0 < (spectralFloor y θ).toReal + ε) : HasAposterioriSignalSep y θ ε ↔
      (1 / (2 * Real.sqrt (θ * (1 - θ)))) * (((spectralCeiling y θ).toReal + ε) /
        ((spectralFloor y θ).toReal + ε)) * (withinSeparation y θ).toReal <
        (betweenSeparation y θ).toReal :=
  real_sep_iff_aux y hθ (sqrt_theta_one_sub_theta_pos hθ) hM hW hmε

/-- Real-valued ratio characterization of Assumption `(A5)` when `M, Δ_within < ∞` and
`0 < m + ε`. -/
theorem hasAprioriSignalSep_iff [NeZero q] {θ δ ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hM : spectralCeiling y θ < ⊤) (hW : withinSeparation y θ < ⊤)
    (hmε : 0 < (spectralFloor y θ).toReal + ε) : HasAprioriSignalSep y θ δ ε ↔
      (1 / (2 * Real.sqrt (δ * (1 - δ)))) * (((spectralCeiling y θ).toReal + ε) /
        ((spectralFloor y θ).toReal + ε)) * (withinSeparation y θ).toReal <
        (betweenSeparation y θ).toReal :=
  real_sep_iff_aux y hθ (sqrt_theta_one_sub_theta_pos ⟨hδ0, hδ1⟩) hM hW hmε

/-! ### 2. SLLN Implications and Sharp Ridge Calibration -/

private lemma tendsto_frobenius_norm_sub_zero_of_tendsto {A : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {B : Matrix (Fin q) (Fin q) ℝ} (hA : Filter.Tendsto A Filter.atTop (nhds B)) :
    open scoped Matrix.Norms.Frobenius in
    Filter.Tendsto (fun n ↦ ‖A n - B‖) Filter.atTop (nhds 0) := by
  have hcont : Continuous fun M : Matrix (Fin q) (Fin q) ℝ ↦
      Real.sqrt (∑ i, ∑ j, (M i j - B i j) ^ 2) := by fun_prop
  open scoped Matrix.Norms.Frobenius in
  have hnorm_eq : ∀ n, ‖A n - B‖ = Real.sqrt (∑ i, ∑ j, (A n i j - B i j) ^ 2) := fun n ↦ by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [Real.norm_eq_abs, sq_abs])
  have hB : Real.sqrt (∑ i : Fin q, ∑ j : Fin q, (B i j - B i j) ^ 2) = 0 := by simp
  have hcomp : Filter.Tendsto (fun n ↦ Real.sqrt (∑ i, ∑ j, (A n i j - B i j) ^ 2))
      Filter.atTop (nhds 0) := by
    rw [← hB]; exact hcont.continuousAt.tendsto.comp hA
  open scoped Matrix.Norms.Frobenius in exact hcomp.congr fun n ↦ (hnorm_eq n).symm

/-- Continuity of `Matrix.spectralNorm` along convergent sequences of `q × q` matrices. -/
theorem tendsto_spectralNorm_of_tendsto {A : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {B : Matrix (Fin q) (Fin q) ℝ} (hA : Filter.Tendsto A Filter.atTop (nhds B)) : Filter.Tendsto
      (fun n ↦ Matrix.spectralNorm (A n)) Filter.atTop (nhds (Matrix.spectralNorm B)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_frobenius_norm_sub_zero_of_tendsto hA)
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have h1 := Matrix.spectralNorm_le_frobenius_norm (A n - B)
  have h2 := Matrix.spectralNorm_add_le (A n - B) B
  have h3 := Matrix.spectralNorm_add_le (B - A n) (A n)
  rw [sub_add_cancel] at h2 h3; rw [Matrix.spectralNorm_sub_rev] at h3
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `minEigenvalue` along convergent sequences of Hermitian `q × q` matrices. -/
theorem tendsto_minEigenvalue_of_tendsto [NeZero q] {A : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hAherm : ∀ n, (A n).IsHermitian) {B : Matrix (Fin q) (Fin q) ℝ} (hBherm : B.IsHermitian)
    (hA : Filter.Tendsto A Filter.atTop (nhds B)) :
    Filter.Tendsto (fun n ↦ (hAherm n).minEigenvalue) Filter.atTop (nhds hBherm.minEigenvalue) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_frobenius_norm_sub_zero_of_tendsto hA)
  open scoped Matrix.Norms.L2Operator in
  calc ‖(hAherm n).minEigenvalue - hBherm.minEigenvalue‖
      = |(hAherm n).minEigenvalue - hBherm.minEigenvalue| := Real.norm_eq_abs _
    _ ≤ ‖A n - B‖ := (hAherm n).abs_minEigenvalue_sub_le_l2_opNorm hBherm
    _ = Matrix.spectralNorm (A n - B) := (Matrix.spectralNorm_eq_l2OpNorm _).symm
    _ ≤ _ := Matrix.spectralNorm_le_frobenius_norm _

/-- Exact spectral ceiling formula `M = max(‖Σ_≤‖, ‖Σ_>‖)` under `(A2)`. -/
theorem spectralCeiling_eq_of_hasRegimeSLLN {θ : ℝ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) : spectralCeiling y θ =
      ((max (Matrix.spectralNorm SigmaLe) (Matrix.spectralNorm SigmaGt) : ℝ) : EReal) := by
  rw [hasRegimeSLLN_def] at hA2
  refine le_antisymm (spectralCeiling_le y fun a b hab ↦ ?_) ?_
  · rcases hab.inLeft_or_inRight with hL | hR
    · rw [(EReal.tendsto_coe.mpr (tendsto_spectralNorm_of_tendsto (hA2.2.2.2.1 a b hL))).limsup_eq,
        EReal.coe_le_coe_iff]; exact le_max_left _ _
    · rw [(EReal.tendsto_coe.mpr (tendsto_spectralNorm_of_tendsto (hA2.2.2.2.2 a b hR))).limsup_eq,
        EReal.coe_le_coe_iff]; exact le_max_right _ _
  · have h0 := spectralCeiling_ge y (isBreakAnchored_zero_left hθ.1)
    have h1 := spectralCeiling_ge y (isBreakAnchored_right_one hθ.2)
    rw [(EReal.tendsto_coe.mpr (tendsto_spectralNorm_of_tendsto
      (hA2.2.2.2.1 0 θ (inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩)))).limsup_eq] at h0
    rw [(EReal.tendsto_coe.mpr (tendsto_spectralNorm_of_tendsto
      (hA2.2.2.2.2 θ 1 (inRightRegime_iff.mpr ⟨le_rfl, hθ.2, le_rfl⟩)))).limsup_eq] at h1
    rcases le_total (Matrix.spectralNorm SigmaLe) (Matrix.spectralNorm SigmaGt) with h | h
    · simpa [max_eq_right h] using h1
    · simpa [max_eq_left h] using h0

/-- Assumption `(A2)` implies Assumption `(A1)`. -/
theorem hasBoundedSecondMoment_of_hasRegimeSLLN {θ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) : HasBoundedSecondMoment y θ := by
  rw [hasBoundedSecondMoment_def, spectralCeiling_eq_of_hasRegimeSLLN y hθ hA2]
  exact EReal.coe_lt_top _

/-- Exact spectral floor formula `m = min(λ_min(Σ_≤), λ_min(Σ_>))` under `(A2)`. -/
theorem spectralFloor_eq_of_hasRegimeSLLN [NeZero q] {θ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) :
    have hL := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
    spectralFloor y θ =
      ((min hL.1.isHermitian.minEigenvalue hL.2.1.isHermitian.minEigenvalue : ℝ) : EReal) := by
  rw [hasRegimeSLLN_def] at hA2
  refine le_antisymm ?_ (spectralFloor_ge y fun a b hcut ↦ ?_)
  · have h0 := spectralFloor_le y (isBreakAnchored_zero_left hθ.1).isRegimeCut
    have h1 := spectralFloor_le y (isBreakAnchored_right_one hθ.2).isRegimeCut
    rw [(EReal.tendsto_coe.mpr (tendsto_minEigenvalue_of_tendsto
      (fun n ↦ isHermitian_empSecondMoment y n 0 θ) hA2.1.isHermitian
      (hA2.2.2.2.1 0 θ (inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩)))).liminf_eq] at h0
    rw [(EReal.tendsto_coe.mpr (tendsto_minEigenvalue_of_tendsto
      (fun n ↦ isHermitian_empSecondMoment y n θ 1) hA2.2.1.isHermitian
      (hA2.2.2.2.2 θ 1 (inRightRegime_iff.mpr ⟨le_rfl, hθ.2, le_rfl⟩)))).liminf_eq] at h1
    rcases le_total hA2.1.isHermitian.minEigenvalue hA2.2.1.isHermitian.minEigenvalue with h | h
    · simpa [min_eq_left h] using h0
    · simpa [min_eq_right h] using h1
  · rcases hcut.inLeft_or_inRight with hL | hR
    · rw [(EReal.tendsto_coe.mpr (tendsto_minEigenvalue_of_tendsto
        (fun n ↦ isHermitian_empSecondMoment y n a b) hA2.1.isHermitian
        (hA2.2.2.2.1 a b hL))).liminf_eq, EReal.coe_le_coe_iff]; exact min_le_left _ _
    · rw [(EReal.tendsto_coe.mpr (tendsto_minEigenvalue_of_tendsto
        (fun n ↦ isHermitian_empSecondMoment y n a b) hA2.2.1.isHermitian
        (hA2.2.2.2.2 a b hR))).liminf_eq, EReal.coe_le_coe_iff]; exact min_le_right _ _

/-- Under `(A2)`, the within-regime fluctuation vanishes (`Δ_within = 0`). -/
theorem withinSeparation_eq_zero_of_hasRegimeSLLN {θ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) : withinSeparation y θ = 0 := by
  rw [hasRegimeSLLN_def] at hA2
  refine le_antisymm (withinSeparation_le y fun a₁ b₁ a₂ b₂ hpair ↦ ?_)
    (withinSeparation_nonneg y hθ)
  have hzero : ∀ {S : Matrix (Fin q) (Fin q) ℝ},
      Filter.Tendsto (fun n ↦ empSecondMoment y n a₁ b₁) Filter.atTop (nhds S) →
      Filter.Tendsto (fun n ↦ empSecondMoment y n a₂ b₂) Filter.atTop (nhds S) →
      open scoped Matrix.Norms.Frobenius in
      Filter.limsup (fun n ↦ (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal))
        Filter.atTop ≤ 0 := fun {S} ht1 ht2 ↦ by
    have hnorm := tendsto_frobenius_norm_sub_zero_of_tendsto
      (by simpa only [sub_self] using ht1.sub ht2)
    simp only [sub_zero] at hnorm; rw [(EReal.tendsto_coe.mpr hnorm).limsup_eq]; rfl
  rcases sameRegimePairs_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hzero (hA2.2.2.2.1 a₁ b₁ h1) (hA2.2.2.2.1 a₂ b₂ h2)
  · exact hzero (hA2.2.2.2.2 a₁ b₁ h1) (hA2.2.2.2.2 a₂ b₂ h2)

/-- Under `(A2)`, `Δ_between = ‖Σ_> - Σ_≤‖_F`. -/
theorem betweenSeparation_eq_of_hasRegimeSLLN {θ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) : open scoped Matrix.Norms.Frobenius in
      betweenSeparation y θ = (‖SigmaGt - SigmaLe‖ : EReal) := by
  rw [hasRegimeSLLN_def] at hA2
  have hlim : ∀ a₁ b₁ a₂ b₂ : ℝ, CrossRegimePairs θ a₁ b₁ a₂ b₂ →
      open scoped Matrix.Norms.Frobenius in Filter.liminf (fun n ↦
        (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop =
        (‖SigmaGt - SigmaLe‖ : EReal) := fun a₁ b₁ a₂ b₂ hcr ↦ by
    obtain ⟨hc1, hc2⟩ := crossRegimePairs_iff.mp hcr
    have ht0 := tendsto_frobenius_norm_sub_zero_of_tendsto
      ((hA2.2.2.2.1 a₁ b₁ hc1).sub (hA2.2.2.2.2 a₂ b₂ hc2))
    open scoped Matrix.Norms.Frobenius in
    have hnorm : Filter.Tendsto (fun n ↦ ‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖)
        Filter.atTop (nhds ‖SigmaGt - SigmaLe‖) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht0
      rw [Real.norm_eq_abs, norm_sub_rev SigmaGt SigmaLe]; exact abs_norm_sub_norm_le _ _
    exact (EReal.tendsto_coe.mpr hnorm).liminf_eq
  exact le_antisymm ((betweenSeparation_le y (crossRegimePairs_endpoints hθ)).trans
    (hlim 0 θ θ 1 (crossRegimePairs_endpoints hθ)).le)
    (betweenSeparation_ge y fun a₁ b₁ a₂ b₂ hcr ↦ (hlim a₁ b₁ a₂ b₂ hcr).ge)

theorem betweenSeparation_pos_and_lt_top_of_hasRegimeSLLN {θ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) :
    0 < betweenSeparation y θ ∧ betweenSeparation y θ < ⊤ := by
  open scoped Matrix.Norms.Frobenius in
  rw [betweenSeparation_eq_of_hasRegimeSLLN y hθ hA2, EReal.coe_pos]
  rw [hasRegimeSLLN_def] at hA2
  exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hA2.2.2.1.symm), EReal.coe_lt_top _⟩

/-- Implication `(A2) → (A5)` for `0 < δ < 1` and `0 < ε` (or `0 ≤ ε` with `(PD)`). -/
theorem hasAprioriSignalSep_of_hasRegimeSLLN [NeZero q] {θ δ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) : HasAprioriSignalSep y θ δ ε := by
  rw [hasAprioriSignalSep_def, withinSeparation_eq_zero_of_hasRegimeSLLN y hθ hA2, mul_zero]
  have hmε : (0 : EReal) < spectralFloor y θ + (ε : EReal) := by
    rcases hreg with hε_pos | hpd
    · exact Right.add_pos_of_nonneg_of_pos (spectralFloor_nonneg y θ) (EReal.coe_pos.mpr hε_pos)
    · exact Left.add_pos_of_pos_of_nonneg (hasPosDefSecondMoment_iff y θ |>.mp hpd)
        (EReal.coe_nonneg.mpr hε)
  exact EReal.mul_pos (EReal.mul_pos
    (EReal.coe_pos.mpr (sqrt_theta_one_sub_theta_pos ⟨hδ0, hδ1⟩)) hmε)
    (betweenSeparation_pos_and_lt_top_of_hasRegimeSLLN y hθ hA2).1

/-- Implication `(A5) → (A4)` when `δ ≤ θ ≤ 1 - δ` and `0 ≤ ε`. -/
theorem hasAposterioriSignalSep_of_hasAprioriSignalSep [NeZero q] {θ δ ε : ℝ}
    (hθ₁ : δ ≤ θ) (hθ₂ : θ ≤ 1 - δ) (hε : 0 ≤ ε) (hA5 : HasAprioriSignalSep y θ δ ε) :
    HasAposterioriSignalSep y θ ε := by
  rw [hasAprioriSignalSep_def] at hA5; rw [hasAposterioriSignalSep_def]
  have hc_le : ((2 * Real.sqrt (δ * (1 - δ)) : ℝ) : EReal) ≤
      ((2 * Real.sqrt (θ * (1 - θ)) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) zero_le_two)
  exact lt_of_lt_of_le hA5 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le
    (add_nonneg (spectralFloor_nonneg y θ) (EReal.coe_nonneg.mpr hε)))
    (betweenSeparation_nonneg y θ))

/-- Implication `(A4) → (A3)` for `0 ≤ ε`. -/
theorem hasWeakSignalSep_of_hasAposterioriSignalSep [NeZero q] {θ ε : ℝ} (hε : 0 ≤ ε)
    (hA4 : HasAposterioriSignalSep y θ ε) : HasWeakSignalSep y θ ε := by
  rw [hasAposterioriSignalSep_def] at hA4; rw [hasWeakSignalSep_def]
  have hc_le : ((2 * Real.sqrt (θ * (1 - θ)) : ℝ) : EReal) ≤ 1 := by
    exact_mod_cast sqrt_theta_one_sub_theta_le_one θ
  refine lt_of_lt_of_le hA4 ?_
  calc ((2 * Real.sqrt (θ * (1 - θ)) : ℝ) : EReal) * (spectralFloor y θ + (ε : EReal)) *
        betweenSeparation y θ
      ≤ 1 * (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le
          (add_nonneg (spectralFloor_nonneg y θ) (EReal.coe_nonneg.mpr hε)))
          (betweenSeparation_nonneg y θ)
    _ = (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ := by rw [one_mul]

/-- Under `0 < ε ∨ (PD)`, Assumption `(A4)` forces `withinSeparation y θ < ⊤`. -/
theorem withinSeparation_lt_top_of_hasAposterioriSignalSep [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hA4 : HasAposterioriSignalSep y θ ε) : withinSeparation y θ < ⊤ :=
  withinSeparation_lt_top_of_hasWeakSignalSep y hθ hε hreg
    (hasWeakSignalSep_of_hasAposterioriSignalSep y hε hA4)

/-- Implication `(A2) → (A4)` for `θ ∈ (0, 1)` and `0 < ε` (or `0 ≤ ε` with `(PD)`). -/
theorem hasAposterioriSignalSep_of_hasRegimeSLLN [NeZero q] {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) :
    HasAposterioriSignalSep y θ ε := by
  set δ := min θ (1 - θ)
  have hδ0 : 0 < δ := lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hδ1 : δ < 1 := (min_le_left θ (1 - θ)).trans_lt hθ.2
  exact hasAposterioriSignalSep_of_hasAprioriSignalSep y (min_le_left _ _)
    (by linarith [min_le_right θ (1 - θ)]) hε
    (hasAprioriSignalSep_of_hasRegimeSLLN y hθ hδ0 hδ1 hε hreg hA2)

/-- Implication `(A2) → (A3)` for `θ ∈ (0, 1)` and `0 < ε` (or `0 ≤ ε` with `(PD)`). -/
theorem hasWeakSignalSep_of_hasRegimeSLLN [NeZero q] {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) :
    HasWeakSignalSep y θ ε :=
  hasWeakSignalSep_of_hasAposterioriSignalSep y hε
    (hasAposterioriSignalSep_of_hasRegimeSLLN y hθ hε hreg hA2)

private lemma ridge_of_opt_aux [NeZero q] {θ c ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hc : 0 < c)
    (hM : HasBoundedSecondMoment y θ)
    (hopt : withinSeparation y θ < (c : EReal) * betweenSeparation y θ)
    (hcond : max 0 (((spectralCeiling y θ).toReal * (withinSeparation y θ).toReal -
        c * (spectralFloor y θ).toReal * (betweenSeparation y θ).toReal) /
        (c * (betweenSeparation y θ).toReal - (withinSeparation y θ).toReal)) < ε ∨
      (0 ≤ ε ∧ (spectralCeiling y θ).toReal * (withinSeparation y θ).toReal -
        c * (spectralFloor y θ).toReal * (betweenSeparation y θ).toReal < 0)) :
    (spectralCeiling y θ + (ε : EReal)) * withinSeparation y θ <
      (c : EReal) * (spectralFloor y θ + (ε : EReal)) * betweenSeparation y θ := by
  have hm_lt := spectralFloor_lt_top y hθ hM; have hB_lt := betweenSeparation_lt_top y hθ hM
  have hW_lt : withinSeparation y θ < ⊤ := lt_of_lt_of_le hopt ((EReal.mul_ne_top _ _).mpr
    ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.mpr hc.le),
     .inl (EReal.coe_ne_top _), .inr hB_lt.ne⟩).lt_top.le
  rw [ereal_eq_toReal_of_nonneg_lt_top (withinSeparation_nonneg y hθ) hW_lt,
    ereal_eq_toReal_of_nonneg_lt_top (betweenSeparation_nonneg y θ) hB_lt,
    ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hopt
  rw [ereal_eq_toReal_of_nonneg_lt_top (spectralCeiling_nonneg y hθ) hM,
    ereal_eq_toReal_of_nonneg_lt_top (spectralFloor_nonneg y θ) hm_lt,
    ereal_eq_toReal_of_nonneg_lt_top (withinSeparation_nonneg y hθ) hW_lt,
    ereal_eq_toReal_of_nonneg_lt_top (betweenSeparation_nonneg y θ) hB_lt,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
    EReal.coe_lt_coe_iff]
  rcases hcond with hgt | ⟨hε, hnum⟩
  · have hfrac := (div_lt_iff₀ (sub_pos.mpr hopt)).mp ((le_max_right _ _).trans_lt hgt); linarith
  · nlinarith

/-- Sharp ridge calibration `(A3*) → (A3)` for `ε` strictly above the ridge threshold. -/
theorem hasWeakSignalSep_of_hasOptWeakSignalSep_of_lt [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hA3s : HasOptWeakSignalSep y θ)
    (hgt : max 0 (((spectralCeiling y θ).toReal * (withinSeparation y θ).toReal -
        (spectralFloor y θ).toReal * (betweenSeparation y θ).toReal) /
        ((betweenSeparation y θ).toReal - (withinSeparation y θ).toReal)) < ε) :
    HasWeakSignalSep y θ ε := by
  simpa only [HasWeakSignalSep, EReal.coe_one, one_mul] using
    ridge_of_opt_aux y hθ one_pos hM (by simpa using hA3s) (Or.inl (by simpa using hgt))

/-- Sharp ridge calibration `(A3*) → (A3)` for `0 ≤ ε` when `M Δ_within - m Δ_between < 0`. -/
theorem hasWeakSignalSep_of_hasOptWeakSignalSep_of_neg [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) (hM : HasBoundedSecondMoment y θ)
    (hA3s : HasOptWeakSignalSep y θ)
    (hnum : (spectralCeiling y θ).toReal * (withinSeparation y θ).toReal -
      (spectralFloor y θ).toReal * (betweenSeparation y θ).toReal < 0) :
    HasWeakSignalSep y θ ε := by
  simpa only [HasWeakSignalSep, EReal.coe_one, one_mul] using
    ridge_of_opt_aux y hθ one_pos hM (by simpa using hA3s) (Or.inr ⟨hε, by simpa using hnum⟩)

/-- Sharp ridge calibration `(A4*) → (A4)` for `ε` strictly above the ridge threshold. -/
theorem hasAposterioriSignalSep_of_hasOptAposterioriSignalSep_of_lt [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ)
    (hA4s : HasOptAposterioriSignalSep y θ)
    (hgt : max 0 (((spectralCeiling y θ).toReal * (withinSeparation y θ).toReal -
        (2 * Real.sqrt (θ * (1 - θ))) *
          (spectralFloor y θ).toReal * (betweenSeparation y θ).toReal) /
        ((2 * Real.sqrt (θ * (1 - θ))) *
          (betweenSeparation y θ).toReal - (withinSeparation y θ).toReal)) < ε) :
    HasAposterioriSignalSep y θ ε :=
  ridge_of_opt_aux y hθ (sqrt_theta_one_sub_theta_pos hθ) hM hA4s (Or.inl hgt)

/-- Sharp ridge calibration `(A4*) → (A4)` for `0 ≤ ε` when the numerator is strictly negative. -/
theorem hasAposterioriSignalSep_of_hasOptAposterioriSignalSep_of_neg [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) (hM : HasBoundedSecondMoment y θ)
    (hA4s : HasOptAposterioriSignalSep y θ)
    (hnum : (spectralCeiling y θ).toReal * (withinSeparation y θ).toReal -
      (2 * Real.sqrt (θ * (1 - θ))) *
        (spectralFloor y θ).toReal * (betweenSeparation y θ).toReal < 0) :
    HasAposterioriSignalSep y θ ε :=
  ridge_of_opt_aux y hθ (sqrt_theta_one_sub_theta_pos hθ) hM hA4s (Or.inr ⟨hε, hnum⟩)

end AssumptionsSection

end Papers.arxiv_2609_12271
