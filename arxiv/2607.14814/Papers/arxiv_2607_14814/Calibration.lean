module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin
   Bleakley, Patrick Pamphile, "Post Hoc Inference for Component Attribution in Multivariate
   Change-Point Detection", arXiv:2607.14814 (v1), https://arxiv.org/abs/2607.14814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14814.MMD
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef
public import TauCeti.LinearAlgebra.Matrix.PosSemidef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# KCP Calibration Constant, Plug-In Formulas, and Reproducing Kernel Families

This module formalizes Appendix C, Appendix C.4, and the Section 4.3 calibration and plug-in
formulas of Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin Bleakley, and
Patrick Pamphile, *"Post Hoc Inference for Component Attribution in Multivariate Change-Point
Detection"* (`arXiv:2607.14814v1`).

## Main declarations

- `Papers.arxiv_2607_14814.gt_imp_le_iff_min_le`,
  `Papers.arxiv_2607_14814.c0Sup`,
  `Papers.arxiv_2607_14814.c0Sup_eq_sSup_min`,
  `Papers.arxiv_2607_14814.c0Sup_imp_of_mem`,
  `Papers.arxiv_2607_14814.c0Sup_le_of_forall_imp`,
  `Papers.arxiv_2607_14814.c0SupENNReal`,
  `Papers.arxiv_2607_14814.c0SupENNReal_eq_sSup_min`: infimum-of-implications equals
  supremum-of-minima characterization of `C_{0,\mathrm{sup}}` on `\mathbb{R}` and
  `\mathbb{R}_{\ge 0}^\infty`.
- `Papers.arxiv_2607_14814.kcpPenalty`,
  `Papers.arxiv_2607_14814.garreauArlotCMin`,
  `Papers.arxiv_2607_14814.garreauArlotCMax`,
  `Papers.arxiv_2607_14814.garreauArlotLocRate`,
  `Papers.arxiv_2607_14814.garreauArlotSNR`,
  `Papers.arxiv_2607_14814.garreauArlotCMin_lt_CMax_iff`,
  `Papers.arxiv_2607_14814.probQuantile`,
  `Papers.arxiv_2607_14814.probQuantile_nonneg_of_nonneg`,
  `Papers.arxiv_2607_14814.probQuantile_le_of_prob_ge`,
  `Papers.arxiv_2607_14814.c0Sup_le_148_of_kcp_quantile_bound`,
  `Papers.arxiv_2607_14814.c0Sup_kcpConfigFamily_eq_sSup_min_and_le_148`,
  `Papers.arxiv_2607_14814.minSegMMD`,
  `Papers.arxiv_2607_14814.minSegMMD_pos_of_universal`: KCP penalty, Garreau--Arlot penalty
  window constants and localization rate, quantile upper bounds, `C_{0,\mathrm{sup}} \le 148`, and
  minimal adjacent-segment MMD separation `\underline{\Delta}`.
- `Papers.arxiv_2607_14814.plugInMinJumpSq`,
  `Papers.arxiv_2607_14814.theoSNRCondition`,
  `Papers.arxiv_2607_14814.theoLocRadius`,
  `Papers.arxiv_2607_14814.operationalSNRCondition`,
  `Papers.arxiv_2607_14814.operationalLocRadius`,
  `Papers.arxiv_2607_14814.operationalGridStep`,
  `Papers.arxiv_2607_14814.theoSNRCondition_iff_garreauArlotSNR`,
  `Papers.arxiv_2607_14814.theoLocRadius_eq_operationalLocRadius_148`,
  `Papers.arxiv_2607_14814.theoLocRadius_div_n_eq_garreauArlotLocRate`,
  `Papers.arxiv_2607_14814.one_le_operationalGridStep`,
  `Papers.arxiv_2607_14814.operationalGridStep_le_of_two_le`: empirical plug-in squared jump
  size `\widehat{\underline{\Delta}}^2`, theoretical and operational plug-in SNR conditions,
  localization radii, and grid step choice.
- `Papers.arxiv_2607_14814.gaussianKernel`, `Papers.arxiv_2607_14814.posSemidef_gaussianKernel`,
  `Papers.arxiv_2607_14814.laplaceKernel`, `Papers.arxiv_2607_14814.posSemidef_laplaceKernel`,
  `Papers.arxiv_2607_14814.linearKernel`, `Papers.arxiv_2607_14814.posSemidef_linearKernel`,
  `Papers.arxiv_2607_14814.poly2Kernel`, `Papers.arxiv_2607_14814.posSemidef_poly2Kernel`:
  explicit positive-semidefinite reproducing kernel families on real inner-product spaces.

## Source correspondence

- `C_0_complement.tex`: ,
  .
- `C_0_section_V4.tex`: ,
  , , KCP penalty, Garreau--Arlot constants,
  `C_{0,\mathrm{sup}} \le 148`, `\underline{\Delta}`, and the four simulation kernel families.
- `4_4_1_setup.tex`:
  (theoretical and operational SNR conditions, localization radii `\delta_n^{\mathrm{theo}}` and
  `\delta_n`, and grid step `\eta = \max(\lfloor \delta_n / 2 \rfloor, 1)`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2607_14814

/-! ### 1. Characterization of `C_{0,\mathrm{sup}}` as a Supremum of Minima -/

section C0SupCharacterization

/-- For any real numbers `R`, `Q`, and `C₀`, the implication `C₀ < R → Q ≤ C₀` is equivalent to
`min R Q ≤ C₀`. -/
theorem gt_imp_le_iff_min_le (R Q C₀ : ℝ) : (C₀ < R → Q ≤ C₀) ↔ min R Q ≤ C₀ := by
  rw [min_le_iff, imp_iff_not_or, not_lt]

/-- Order-theoretic helper: in any linear order, `(C₀ < R → Q ≤ C₀) ↔ min R Q ≤ C₀`. -/
private lemma gt_imp_le_iff_min_le_order {α : Type*} [LinearOrder α] (R Q C₀ : α) :
    (C₀ < R → Q ≤ C₀) ↔ min R Q ≤ C₀ := by
  rw [min_le_iff, imp_iff_not_or, not_lt]

/-- Calibration constant `C_{0,\mathrm{sup}}` given by
`\inf \{ C_0 > 0 \mid \forall (R, Q) \in \mathcal{C},\; R > C_0 \Rightarrow Q \le C_0 \}`
over a set `C` of admissible `(R, Q)` pairs in `ℝ × ℝ`. -/
noncomputable def c0Sup (C : Set (ℝ × ℝ)) : ℝ :=
  sInf {C₀ : ℝ | 0 < C₀ ∧ ∀ p ∈ C, C₀ < p.1 → p.2 ≤ C₀}

/-- Definitional unfolding of `c0Sup`. -/
theorem c0Sup_def (C : Set (ℝ × ℝ)) :
    c0Sup C = sInf {C₀ : ℝ | 0 < C₀ ∧ ∀ p ∈ C, C₀ < p.1 → p.2 ≤ C₀} :=
  rfl

/-- `c0Sup C` is always nonnegative. -/
theorem c0Sup_nonneg (C : Set (ℝ × ℝ)) : 0 ≤ c0Sup C :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Any positive threshold `B` satisfying `∀ p ∈ C, B < p.1 → p.2 ≤ B` upper-bounds `c0Sup C`. -/
theorem c0Sup_le_of_forall_imp {C : Set (ℝ × ℝ)} {B : ℝ} (hB : 0 < B)
    (himp : ∀ p ∈ C, B < p.1 → p.2 ≤ B) :
    c0Sup C ≤ B := by
  rw [c0Sup_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hB, himp⟩

/-- Supremum-of-minima characterization of `C_{0,\mathrm{sup}}` on `ℝ`: for a nonempty set
`C ⊆ [0, ∞)²` whose image under `(R, Q) ↦ min R Q` is bounded above,
`c0Sup C = sSup ((fun p ↦ min p.1 p.2) '' C)`. -/
theorem c0Sup_eq_sSup_min {C : Set (ℝ × ℝ)} (hC : C.Nonempty)
    (hnonneg : ∀ p ∈ C, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hbdd : BddAbove ((fun p : ℝ × ℝ ↦ min p.1 p.2) '' C)) :
    c0Sup C = sSup ((fun p : ℝ × ℝ ↦ min p.1 p.2) '' C) := by
  let S : Set ℝ := {C₀ : ℝ | 0 < C₀ ∧ ∀ p ∈ C, C₀ < p.1 → p.2 ≤ C₀}
  let T : Set ℝ := (fun p : ℝ × ℝ ↦ min p.1 p.2) '' C
  have hT_ne : T.Nonempty := hC.image _
  obtain ⟨p₀, hp₀⟩ := hC
  have hs_nonneg : 0 ≤ sSup T := by
    have hmin₀ : 0 ≤ min p₀.1 p₀.2 := le_min (hnonneg p₀ hp₀).1 (hnonneg p₀ hp₀).2
    exact hmin₀.trans (le_csSup hbdd ⟨p₀, hp₀, rfl⟩)
  have hS_add : ∀ ε : ℝ, 0 < ε → sSup T + ε ∈ S := by
    intro ε hε
    refine ⟨by linarith, fun p hp ↦ ?_⟩
    rw [gt_imp_le_iff_min_le]
    have hle : min p.1 p.2 ≤ sSup T := le_csSup hbdd ⟨p, hp, rfl⟩
    linarith
  have hS_ne : S.Nonempty := ⟨sSup T + 1, hS_add 1 one_pos⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  have hge : sSup T ≤ sInf S := by
    refine le_csInf hS_ne fun C₀ hC₀ ↦ ?_
    refine csSup_le hT_ne ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (gt_imp_le_iff_min_le p.1 p.2 C₀).mp (hC₀.2 p hp)
  have hle : sInf S ≤ sSup T := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact csInf_le hS_bdd (hS_add ε hε)
  exact le_antisymm hle hge

/-- On a nonempty bounded-above family of nonnegative pairs, `c0Sup C` itself satisfies the
calibrating implication `c0Sup C < p.1 → p.2 ≤ c0Sup C` for every `p ∈ C`. -/
theorem c0Sup_imp_of_mem {C : Set (ℝ × ℝ)} (hC : C.Nonempty)
    (hnonneg : ∀ p ∈ C, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hbdd : BddAbove ((fun p : ℝ × ℝ ↦ min p.1 p.2) '' C))
    {p : ℝ × ℝ} (hp : p ∈ C) (hgt : c0Sup C < p.1) :
    p.2 ≤ c0Sup C := by
  have hmin : min p.1 p.2 ≤ c0Sup C := by
    rw [c0Sup_eq_sSup_min hC hnonneg hbdd]
    exact le_csSup hbdd ⟨p, hp, rfl⟩
  exact (gt_imp_le_iff_min_le p.1 p.2 (c0Sup C)).mpr hmin hgt

/-- Extended nonnegative real calibration constant `C_{0,\mathrm{sup}}` given by
`\inf \{ C_0 > 0 \mid \forall (R, Q) \in \mathcal{C},\; R > C_0 \Rightarrow Q \le C_0 \}`
in `ℝ≥0∞`. -/
noncomputable def c0SupENNReal (C : Set (ℝ≥0∞ × ℝ≥0∞)) : ℝ≥0∞ :=
  sInf {C₀ : ℝ≥0∞ | 0 < C₀ ∧ ∀ p ∈ C, C₀ < p.1 → p.2 ≤ C₀}

/-- Definitional unfolding of `c0SupENNReal`. -/
theorem c0SupENNReal_def (C : Set (ℝ≥0∞ × ℝ≥0∞)) :
    c0SupENNReal C = sInf {C₀ : ℝ≥0∞ | 0 < C₀ ∧ ∀ p ∈ C, C₀ < p.1 → p.2 ≤ C₀} :=
  rfl

/-- Unconditional supremum-of-minima characterization of `C_{0,\mathrm{sup}}` in `ℝ≥0∞`: for every
set `C : Set (ℝ≥0∞ × ℝ≥0∞)`, `c0SupENNReal C = sSup ((fun p ↦ min p.1 p.2) '' C)`. -/
theorem c0SupENNReal_eq_sSup_min (C : Set (ℝ≥0∞ × ℝ≥0∞)) :
    c0SupENNReal C = sSup ((fun p : ℝ≥0∞ × ℝ≥0∞ ↦ min p.1 p.2) '' C) := by
  let S : Set ℝ≥0∞ := {C₀ : ℝ≥0∞ | 0 < C₀ ∧ ∀ p ∈ C, C₀ < p.1 → p.2 ≤ C₀}
  let T : Set ℝ≥0∞ := (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ min p.1 p.2) '' C
  have hge : sSup T ≤ sInf S := by
    refine le_sInf fun C₀ hC₀ ↦ ?_
    refine sSup_le ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (gt_imp_le_iff_min_le_order p.1 p.2 C₀).mp (hC₀.2 p hp)
  have hle : sInf S ≤ sSup T := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ sSup T) with hs0 | hspos
    · by_contra hlt
      push Not at hlt
      have hpos : 0 < sInf S := by simpa [← hs0] using hlt
      obtain ⟨ε, h0ε, hεlt⟩ := exists_between hpos
      have hεmem : ε ∈ S := by
        refine ⟨h0ε, fun p hp ↦ ?_⟩
        rw [gt_imp_le_iff_min_le_order]
        have hle0 : min p.1 p.2 ≤ 0 := by
          rw [hs0]
          exact le_sSup ⟨p, hp, rfl⟩
        exact hle0.trans h0ε.le
      exact not_le_of_gt hεlt (sInf_le hεmem)
    · refine sInf_le ⟨hspos, fun p hp ↦ ?_⟩
      rw [gt_imp_le_iff_min_le_order]
      exact le_sSup ⟨p, hp, rfl⟩
  exact le_antisymm hle hge

/-- Every positive `B : ℝ≥0∞` satisfying `∀ p ∈ C, B < p.1 → p.2 ≤ B` upper-bounds
`c0SupENNReal C`. -/
theorem c0SupENNReal_le_of_forall_imp {C : Set (ℝ≥0∞ × ℝ≥0∞)} {B : ℝ≥0∞} (hB : 0 < B)
    (himp : ∀ p ∈ C, B < p.1 → p.2 ≤ B) :
    c0SupENNReal C ≤ B :=
  sInf_le ⟨hB, himp⟩

/-- In `ℝ≥0∞`, `c0SupENNReal C` unconditionally satisfies the calibrating implication for every
`p ∈ C`. -/
theorem c0SupENNReal_imp_of_mem {C : Set (ℝ≥0∞ × ℝ≥0∞)} {p : ℝ≥0∞ × ℝ≥0∞} (hp : p ∈ C)
    (hgt : c0SupENNReal C < p.1) :
    p.2 ≤ c0SupENNReal C := by
  have hmin : min p.1 p.2 ≤ c0SupENNReal C := by
    rw [c0SupENNReal_eq_sSup_min]
    exact le_sSup ⟨p, hp, rfl⟩
  exact (gt_imp_le_iff_min_le_order p.1 p.2 (c0SupENNReal C)).mpr hmin hgt

end C0SupCharacterization

/-! ### 2. KCP Penalty, Garreau--Arlot Constants, Quantiles, and `C_{0,\mathrm{sup}} ≤ 148` -/

section KCPConstantsAndQuantiles

/-- Penalty term `\mathrm{pen}(\tau) := C M^2 \kappa_\tau / n` used by the kernel change-point
detection procedure. -/
noncomputable def kcpPenalty (C M : ℝ) (κ : ℕ) (n : ℝ) : ℝ :=
  C * M ^ 2 * (κ : ℝ) / n

/-- Definitional unfolding of `kcpPenalty`. -/
theorem kcpPenalty_def (C M : ℝ) (κ : ℕ) (n : ℝ) :
    kcpPenalty C M κ n = C * M ^ 2 * (κ : ℝ) / n :=
  rfl

/-- Nonnegativity of the KCP penalty for `C ≥ 0` and `n ≥ 0`. -/
theorem kcpPenalty_nonneg {C M : ℝ} (hC : 0 ≤ C) (κ : ℕ) {n : ℝ} (hn : 0 ≤ n) :
    0 ≤ kcpPenalty C M κ n := by
  rw [kcpPenalty_def]
  positivity

/-- Lower penalty threshold `C_{\min} := (74 / 3)(\kappa + 1)(y + \log n + 1)` in the KCP
localization bound. -/
noncomputable def garreauArlotCMin (κ : ℕ) (y n : ℝ) : ℝ :=
  (74 / 3 : ℝ) * ((κ : ℝ) + 1) * (y + Real.log n + 1)

/-- Definitional unfolding of `garreauArlotCMin`. -/
theorem garreauArlotCMin_def (κ : ℕ) (y n : ℝ) :
    garreauArlotCMin κ y n = (74 / 3 : ℝ) * ((κ : ℝ) + 1) * (y + Real.log n + 1) :=
  rfl

/-- Positivity of `garreauArlotCMin` whenever `y + \log n + 1 > 0`. -/
theorem garreauArlotCMin_pos (κ : ℕ) {y n : ℝ} (hy : 0 < y + Real.log n + 1) :
    0 < garreauArlotCMin κ y n := by
  rw [garreauArlotCMin_def]
  positivity

/-- Upper penalty threshold
`C_{\max} := (\underline{\Delta}^2 / M^2)(\underline{\Lambda} / (6\kappa)) n`
in the KCP localization bound. -/
noncomputable def garreauArlotCMax (ΔSq M Λ : ℝ) (κ : ℕ) (n : ℝ) : ℝ :=
  (ΔSq / M ^ 2) * (Λ / (6 * (κ : ℝ))) * n

/-- Definitional unfolding of `garreauArlotCMax`. -/
theorem garreauArlotCMax_def (ΔSq M Λ : ℝ) (κ : ℕ) (n : ℝ) :
    garreauArlotCMax ΔSq M Λ κ n = (ΔSq / M ^ 2) * (Λ / (6 * (κ : ℝ))) * n :=
  rfl

/-- Normalization scale `(\kappa M^2 / \underline{\Delta}^2)((y + \log n + 1) / n)` dividing the
relative localization error `d_\infty^{(1)}(\tau^\star, \hat\tau) / n`. -/
noncomputable def kcpNormScale (κ : ℕ) (M ΔSq y n : ℝ) : ℝ :=
  ((κ : ℝ) * M ^ 2 / ΔSq) * ((y + Real.log n + 1) / n)

/-- Definitional unfolding of `kcpNormScale`. -/
theorem kcpNormScale_def (κ : ℕ) (M ΔSq y n : ℝ) :
    kcpNormScale κ M ΔSq y n = ((κ : ℝ) * M ^ 2 / ΔSq) * ((y + Real.log n + 1) / n) :=
  rfl

/-- Positivity of `kcpNormScale` under positive parameters. -/
theorem kcpNormScale_pos {κ : ℕ} {M ΔSq y n : ℝ} (hκ : 0 < (κ : ℝ)) (hM : 0 < M)
    (hΔ : 0 < ΔSq) (hy : 0 < y + Real.log n + 1) (hn : 0 < n) :
    0 < kcpNormScale κ M ΔSq y n := by
  rw [kcpNormScale_def]
  positivity

/-- KCP relative localization rate
`v_1(y) := (148 \kappa M^2 / \underline{\Delta}^2)((y + \log n + 1) / n)`. -/
noncomputable def garreauArlotLocRate (κ : ℕ) (M ΔSq y n : ℝ) : ℝ :=
  (148 * (κ : ℝ) * M ^ 2 / ΔSq) * ((y + Real.log n + 1) / n)

/-- Definitional unfolding of `garreauArlotLocRate`. -/
theorem garreauArlotLocRate_def (κ : ℕ) (M ΔSq y n : ℝ) :
    garreauArlotLocRate κ M ΔSq y n =
      (148 * (κ : ℝ) * M ^ 2 / ΔSq) * ((y + Real.log n + 1) / n) :=
  rfl

/-- The localization rate `garreauArlotLocRate` is `148` times the normalization scale
`kcpNormScale`. -/
theorem garreauArlotLocRate_eq_mul_kcpNormScale (κ : ℕ) (M ΔSq y n : ℝ) :
    garreauArlotLocRate κ M ΔSq y n = 148 * kcpNormScale κ M ΔSq y n := by
  rw [garreauArlotLocRate_def, kcpNormScale_def]
  ring

/-- Effective KCP signal-to-noise ratio
`(\underline{\Delta}^2 / M^2)(\underline{\Lambda} / \kappa)(n / ((\kappa + 1)(y + \log n + 1)))`.
-/
noncomputable def garreauArlotSNR (ΔSq M Λ : ℝ) (κ : ℕ) (y n : ℝ) : ℝ :=
  (ΔSq / M ^ 2) * (Λ / (κ : ℝ)) * (n / (((κ : ℝ) + 1) * (y + Real.log n + 1)))

/-- Definitional unfolding of `garreauArlotSNR`. -/
theorem garreauArlotSNR_def (ΔSq M Λ : ℝ) (κ : ℕ) (y n : ℝ) :
    garreauArlotSNR ΔSq M Λ κ y n =
      (ΔSq / M ^ 2) * (Λ / (κ : ℝ)) * (n / (((κ : ℝ) + 1) * (y + Real.log n + 1))) :=
  rfl

/-- Nonnegativity of `garreauArlotSNR` under nonnegative signal, spacing, and sample size
parameters and positive `y + \log n + 1`. -/
theorem garreauArlotSNR_nonneg {ΔSq M Λ : ℝ} {κ : ℕ} {y n : ℝ}
    (hΔ : 0 ≤ ΔSq) (hΛ : 0 ≤ Λ) (hn : 0 ≤ n) (hy : 0 ≤ y + Real.log n + 1) :
    0 ≤ garreauArlotSNR ΔSq M Λ κ y n := by
  rw [garreauArlotSNR_def]
  positivity

/-- Equivalence between the non-empty penalty window `C_{\min} < C_{\max}` and the SNR threshold
`148 < \mathrm{SNR}`. -/
theorem garreauArlotCMin_lt_CMax_iff {ΔSq M Λ : ℝ} {κ : ℕ} {y n : ℝ}
    (hM : 0 < M) (hκ : 0 < (κ : ℝ)) (hy : 0 < y + Real.log n + 1) :
    garreauArlotCMin κ y n < garreauArlotCMax ΔSq M Λ κ n ↔
      148 < garreauArlotSNR ΔSq M Λ κ y n := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have hκ1 : 0 < (κ : ℝ) + 1 := by linarith
  have hden1 : 0 < 6 * (κ : ℝ) := by positivity
  have hden2 : 0 < ((κ : ℝ) + 1) * (y + Real.log n + 1) := mul_pos hκ1 hy
  rw [garreauArlotCMin_def, garreauArlotCMax_def, garreauArlotSNR_def]
  have hL : (74 / 3 : ℝ) * ((κ : ℝ) + 1) * (y + Real.log n + 1) <
      ΔSq / M ^ 2 * (Λ / (6 * (κ : ℝ))) * n ↔
      148 * M ^ 2 * (κ : ℝ) * ((κ : ℝ) + 1) * (y + Real.log n + 1) < ΔSq * Λ * n := by
    have hmul : 0 < 6 * M ^ 2 * (κ : ℝ) := by positivity
    rw [← mul_lt_mul_iff_left₀ hmul]
    have hl : (74 / 3 : ℝ) * ((κ : ℝ) + 1) * (y + Real.log n + 1) * (6 * M ^ 2 * (κ : ℝ)) =
        148 * M ^ 2 * (κ : ℝ) * ((κ : ℝ) + 1) * (y + Real.log n + 1) := by ring
    have hr : ΔSq / M ^ 2 * (Λ / (6 * (κ : ℝ))) * n * (6 * M ^ 2 * (κ : ℝ)) =
        ΔSq * Λ * n := by
      field_simp [hM2.ne', hden1.ne']
    rw [hl, hr]
  have hR : (148 : ℝ) <
      ΔSq / M ^ 2 * (Λ / (κ : ℝ)) * (n / (((κ : ℝ) + 1) * (y + Real.log n + 1))) ↔
      148 * M ^ 2 * (κ : ℝ) * ((κ : ℝ) + 1) * (y + Real.log n + 1) < ΔSq * Λ * n := by
    have hmul : 0 < M ^ 2 * (κ : ℝ) * (((κ : ℝ) + 1) * (y + Real.log n + 1)) := by positivity
    rw [← mul_lt_mul_iff_left₀ hmul]
    have hl : (148 : ℝ) * (M ^ 2 * (κ : ℝ) * (((κ : ℝ) + 1) * (y + Real.log n + 1))) =
        148 * M ^ 2 * (κ : ℝ) * ((κ : ℝ) + 1) * (y + Real.log n + 1) := by ring
    have hr : ΔSq / M ^ 2 * (Λ / (κ : ℝ)) * (n / (((κ : ℝ) + 1) * (y + Real.log n + 1))) *
        (M ^ 2 * (κ : ℝ) * (((κ : ℝ) + 1) * (y + Real.log n + 1))) = ΔSq * Λ * n := by
      field_simp [hM2.ne', hκ.ne', hden2.ne']
    rw [hl, hr]
  exact hL.trans hR.symm

/-- Existence of a strictly positive penalty constant `C ∈ (C_{\min}, C_{\max})` is equivalent to
`C_{\min} < C_{\max}` whenever `y + \log n + 1 > 0`. -/
theorem exists_pos_between_garreauArlotCMin_CMax_iff {ΔSq M Λ : ℝ} {κ : ℕ} {y n : ℝ}
    (hy : 0 < y + Real.log n + 1) :
    (∃ C : ℝ, 0 < C ∧ garreauArlotCMin κ y n < C ∧ C < garreauArlotCMax ΔSq M Λ κ n) ↔
      garreauArlotCMin κ y n < garreauArlotCMax ΔSq M Λ κ n := by
  constructor
  · rintro ⟨C, _, h1, h2⟩
    exact h1.trans h2
  · intro hlt
    have hcmin : 0 < garreauArlotCMin κ y n := garreauArlotCMin_pos κ hy
    refine ⟨(garreauArlotCMin κ y n + garreauArlotCMax ΔSq M Λ κ n) / 2,
      by linarith, by linarith, by linarith⟩

/-- Quantile of order `q` of a real-valued random variable `X` under a measure `μ`:
`Q_q(X) := \inf \{ t \in \mathbb{R} \mid \mu(\{X \le t\}) \ge q \}`. -/
noncomputable def probQuantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (q : ℝ) : ℝ :=
  sInf {t : ℝ | q ≤ μ.real {ω | X ω ≤ t}}

/-- Definitional unfolding of `probQuantile`. -/
theorem probQuantile_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (q : ℝ) :
    probQuantile μ X q = sInf {t : ℝ | q ≤ μ.real {ω | X ω ≤ t}} :=
  rfl

/-- Helper: every threshold `t` with `q ≤ μ.real {X ≤ t}` is nonnegative when `q > 0` and
`X ≥ 0` everywhere. -/
private lemma nonneg_of_le_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {q t : ℝ} (hq : 0 < q) (hX : ∀ ω, 0 ≤ X ω)
    (ht : q ≤ μ.real {ω | X ω ≤ t}) :
    0 ≤ t := by
  by_contra hlt
  push Not at hlt
  have hempty : {ω : Ω | X ω ≤ t} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hlt.trans_le (hX ω)
  rw [hempty, measureReal_empty] at ht
  linarith

/-- Nonnegativity of `probQuantile` for nonnegative random variables at strictly positive level
`q > 0`. -/
theorem probQuantile_nonneg_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ probQuantile μ X q := by
  rw [probQuantile_def]
  exact Real.sInf_nonneg fun _ ht ↦ nonneg_of_le_measureReal_le hq hX ht

/-- Upper bound on `probQuantile` from a probability lower bound `q ≤ μ.real {X ≤ B}` when
`q > 0` and `X ≥ 0`. -/
theorem probQuantile_le_of_prob_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {q B : ℝ} (hq : 0 < q) (hX : ∀ ω, 0 ≤ X ω)
    (hB : q ≤ μ.real {ω | X ω ≤ B}) :
    probQuantile μ X q ≤ B := by
  rw [probQuantile_def]
  exact csInf_le ⟨0, fun _ ht ↦ nonneg_of_le_measureReal_le hq hX ht⟩ hB

/-- Upper bound on `probQuantile` from a high-probability event `E` on which `X ω ≤ B`. -/
theorem probQuantile_le_of_event_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {q B : ℝ} {E : Set Ω}
    (hq : 0 < q) (hX : ∀ ω, 0 ≤ X ω) (hE : q ≤ μ.real E) (hbound : ∀ ω ∈ E, X ω ≤ B) :
    probQuantile μ X q ≤ B := by
  refine probQuantile_le_of_prob_ge hq hX ?_
  exact hE.trans (measureReal_mono (fun ω hω ↦ hbound ω hω))

/-- Nonnegativity of the one-sided segmentation distance `d_\infty^{(1)}(\tau_1, \tau_2)` when
both segmentations have at least one interior change-point (`κ₁, κ₂ ≥ 2`). -/
theorem oneSidedSegDist_nonneg {n : ℤ} {κ₁ κ₂ : ℕ}
    (τ₁ : Segmentation n κ₁) (τ₂ : Segmentation n κ₂)
    (hκ₁ : 2 ≤ κ₁) (hκ₂ : 2 ≤ κ₂) :
    0 ≤ oneSidedSegDist τ₁ τ₂ := by
  by_contra hlt
  push Not at hlt
  have hle : oneSidedSegDist τ₁ τ₂ ≤ -1 := by omega
  have hex := (oneSidedSegDist_le_iff τ₁ τ₂ hκ₁ hκ₂ (-1)).mp hle 1
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  obtain ⟨j, _, hj⟩ := hex
  have hnn : 0 ≤ |τ₁.pts 1 - τ₂.pts j| := abs_nonneg _
  omega

/-- Normalized one-sided localization error
`(d_\infty^{(1)}(\tau^\star, \hat\tau) / n) / kcpNormScale \kappa M \Delta^2 y n`. -/
noncomputable def kcpNormLocError {n : ℤ} {κ : ℕ}
    (τ_star τ_hat : Segmentation n κ) (M ΔSq y : ℝ) : ℝ :=
  ((oneSidedSegDist τ_star τ_hat : ℝ) / (n : ℝ)) / kcpNormScale κ M ΔSq y (n : ℝ)

/-- Definitional unfolding of `kcpNormLocError`. -/
theorem kcpNormLocError_def {n : ℤ} {κ : ℕ}
    (τ_star τ_hat : Segmentation n κ) (M ΔSq y : ℝ) :
    kcpNormLocError τ_star τ_hat M ΔSq y =
      ((oneSidedSegDist τ_star τ_hat : ℝ) / (n : ℝ)) / kcpNormScale κ M ΔSq y (n : ℝ) :=
  rfl

/-- Nonnegativity of `kcpNormLocError` under standard parameter positivity. -/
theorem kcpNormLocError_nonneg {n : ℤ} {κ : ℕ}
    (τ_star τ_hat : Segmentation n κ) (hκ : 2 ≤ κ) (hn : 1 ≤ n)
    {M ΔSq y : ℝ} (hΔ : 0 < ΔSq) (hy : 0 < y + Real.log (n : ℝ) + 1) :
    0 ≤ kcpNormLocError τ_star τ_hat M ΔSq y := by
  rw [kcpNormLocError_def, kcpNormScale_def]
  have hd : (0 : ℝ) ≤ (oneSidedSegDist τ_star τ_hat : ℝ) := by
    exact_mod_cast oneSidedSegDist_nonneg τ_star τ_hat hκ hκ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show (0 : ℤ) < n by omega)
  positivity

/-- Equivalence between `d_\infty^{(1)}(\tau^\star, \hat\tau) / n ≤ garreauArlotLocRate` and
`kcpNormLocError ≤ 148` when the normalization scale is positive. -/
theorem kcpNormLocError_le_148_iff {n : ℤ} {κ : ℕ}
    (τ_star τ_hat : Segmentation n κ) {M ΔSq y : ℝ}
    (hscale : 0 < kcpNormScale κ M ΔSq y (n : ℝ)) :
    kcpNormLocError τ_star τ_hat M ΔSq y ≤ 148 ↔
      (oneSidedSegDist τ_star τ_hat : ℝ) / (n : ℝ) ≤
        garreauArlotLocRate κ M ΔSq y (n : ℝ) := by
  rw [kcpNormLocError_def, garreauArlotLocRate_eq_mul_kcpNormScale, div_le_iff₀ hscale]

/-- Upper bound `C_{0,\mathrm{sup}} ≤ 148` for any family `C` of `(SNR, Q)` pairs satisfying the
Garreau--Arlot implication `148 < R → Q ≤ 148`. -/
theorem c0Sup_le_148_of_kcp_quantile_bound {C : Set (ℝ × ℝ)}
    (hbound : ∀ p ∈ C, (148 : ℝ) < p.1 → p.2 ≤ 148) :
    c0Sup C ≤ 148 :=
  c0Sup_le_of_forall_imp (by norm_num) hbound

/-- The `(SNR, Q_{1 - e^{-y}})` pair attached to a KCP configuration `i`, pairing
`garreauArlotSNR` with the `(1 - e^{-y})`-quantile of the normalized localization error
`kcpNormLocError`. -/
noncomputable def kcpConfigPair {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    {n : ι → ℤ} {κ : ι → ℕ}
    (τ_star : ∀ i, Segmentation (n i) (κ i))
    (τ_hat : ∀ i, Ω i → Segmentation (n i) (κ i))
    (ΔSq M y : ι → ℝ) (i : ι) : ℝ × ℝ :=
  (garreauArlotSNR (ΔSq i) (M i) (τ_star i).relMinSegLen (κ i) (y i) (n i : ℝ),
    probQuantile (μ i)
      (fun ω ↦ kcpNormLocError (τ_star i) (τ_hat i ω) (M i) (ΔSq i) (y i))
      (1 - Real.exp (-y i)))

/-- Definitional unfolding of `kcpConfigPair`. -/
theorem kcpConfigPair_def {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    {n : ι → ℤ} {κ : ι → ℕ}
    (τ_star : ∀ i, Segmentation (n i) (κ i))
    (τ_hat : ∀ i, Ω i → Segmentation (n i) (κ i))
    (ΔSq M y : ι → ℝ) (i : ι) :
    kcpConfigPair μ τ_star τ_hat ΔSq M y i =
      (garreauArlotSNR (ΔSq i) (M i) (τ_star i).relMinSegLen (κ i) (y i) (n i : ℝ),
        probQuantile (μ i)
          (fun ω ↦ kcpNormLocError (τ_star i) (τ_hat i ω) (M i) (ΔSq i) (y i))
          (1 - Real.exp (-y i))) :=
  rfl

/-- Full configuration-family bound: if a nonempty family of KCP configurations satisfies the
Garreau--Arlot high-probability localization guarantee whenever `C_{\min} < C_{\max}`, then the
associated calibration constant `C_{0,\mathrm{sup}}` equals the supremum of minima across all
configurations and is bounded above by `148`. -/
theorem c0Sup_kcpConfigFamily_eq_sSup_min_and_le_148 {ι : Type*} [Nonempty ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    {n : ι → ℤ} {κ : ι → ℕ}
    (τ_star : ∀ i, Segmentation (n i) (κ i))
    (τ_hat : ∀ i, Ω i → Segmentation (n i) (κ i))
    (ΔSq M y : ι → ℝ)
    (hκ : ∀ i, 2 ≤ κ i) (hn : ∀ i, 1 ≤ n i)
    (hΔ : ∀ i, 0 < ΔSq i) (hM : ∀ i, 0 < M i) (hy : ∀ i, 0 < y i)
    (hGA : ∀ i,
      garreauArlotCMin (κ i) (y i) (n i : ℝ) <
        garreauArlotCMax (ΔSq i) (M i) (τ_star i).relMinSegLen (κ i) (n i : ℝ) →
      ∃ E : Set (Ω i), 1 - Real.exp (-y i) ≤ (μ i).real E ∧
        ∀ ω ∈ E,
          (oneSidedSegDist (τ_star i) (τ_hat i ω) : ℝ) / (n i : ℝ) ≤
            garreauArlotLocRate (κ i) (M i) (ΔSq i) (y i) (n i : ℝ)) :
    c0Sup (Set.range (kcpConfigPair μ τ_star τ_hat ΔSq M y)) =
        sSup ((fun p : ℝ × ℝ ↦ min p.1 p.2) ''
          Set.range (kcpConfigPair μ τ_star τ_hat ΔSq M y)) ∧
      c0Sup (Set.range (kcpConfigPair μ τ_star τ_hat ΔSq M y)) ≤ 148 := by
  let C : Set (ℝ × ℝ) := Set.range (kcpConfigPair μ τ_star τ_hat ΔSq M y)
  have hlog : ∀ i, 0 < y i + Real.log (n i : ℝ) + 1 := by
    intro i
    have hn1 : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn i
    have hln : 0 ≤ Real.log (n i : ℝ) := Real.log_nonneg hn1
    linarith [hy i]
  have hq_pos : ∀ i, 0 < 1 - Real.exp (-y i) := by
    intro i
    have hexp : Real.exp (-y i) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hy i))
    linarith
  have hnonneg : ∀ p ∈ C, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    rintro _ ⟨i, rfl⟩
    rw [kcpConfigPair_def]
    have hΛ : 0 ≤ (τ_star i).relMinSegLen := by
      rw [Segmentation.relMinSegLen_def]
      have hmin : (0 : ℝ) ≤ ((τ_star i).minSegLen : ℝ) := by
        have h1 : 1 ≤ (τ_star i).minSegLen := (τ_star i).one_le_minSegLen (by have := hκ i; omega)
        exact_mod_cast (show (0 : ℤ) ≤ (τ_star i).minSegLen by omega)
      have hn0 : (0 : ℝ) ≤ (n i : ℝ) := by
        exact_mod_cast (show (0 : ℤ) ≤ n i by have := hn i; omega)
      exact div_nonneg hmin hn0
    have hn0 : (0 : ℝ) ≤ (n i : ℝ) := by
      exact_mod_cast (show (0 : ℤ) ≤ n i by have := hn i; omega)
    refine ⟨garreauArlotSNR_nonneg (hΔ i).le hΛ hn0 (hlog i).le, ?_⟩
    exact probQuantile_nonneg_of_nonneg (hq_pos i) fun ω ↦
      kcpNormLocError_nonneg (τ_star i) (τ_hat i ω) (hκ i) (hn i) (hΔ i) (hlog i)
  have himp : ∀ p ∈ C, (148 : ℝ) < p.1 → p.2 ≤ 148 := by
    rintro _ ⟨i, rfl⟩ hsnr
    rw [kcpConfigPair_def] at hsnr ⊢
    have hκ_pos : (0 : ℝ) < (κ i : ℝ) := by exact_mod_cast (show 0 < κ i by have := hκ i; omega)
    have hn_pos : (0 : ℝ) < (n i : ℝ) := by
      exact_mod_cast (show (0 : ℤ) < n i by have := hn i; omega)
    have hwin := (garreauArlotCMin_lt_CMax_iff (hM i) hκ_pos (hlog i)).mpr hsnr
    obtain ⟨E, hEprob, hEbound⟩ := hGA i hwin
    have hscale : 0 < kcpNormScale (κ i) (M i) (ΔSq i) (y i) (n i : ℝ) :=
      kcpNormScale_pos hκ_pos (hM i) (hΔ i) (hlog i) hn_pos
    refine probQuantile_le_of_event_ge (hq_pos i)
      (fun ω ↦ kcpNormLocError_nonneg (τ_star i) (τ_hat i ω) (hκ i) (hn i) (hΔ i) (hlog i))
      hEprob fun ω hω ↦ ?_
    exact (kcpNormLocError_le_148_iff (τ_star i) (τ_hat i ω) hscale).mpr (hEbound ω hω)
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ min p.1 p.2) '' C) := by
    refine ⟨148, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (gt_imp_le_iff_min_le p.1 p.2 148).mp (himp p hp)
  exact ⟨c0Sup_eq_sSup_min (Set.range_nonempty _) hnonneg hbdd,
    c0Sup_le_148_of_kcp_quantile_bound himp⟩

/-- Minimal distributional separation `\underline{\Delta}` given by
`\min_{1 \le j \le \kappa^\star - 1} \|\mu_{P_j} - \mu_{P_{j+1}}\|_{\mathcal H}`
between consecutive segment distributions of a segmented time series `M`, measured by the maximum
mean discrepancy of a positive-semidefinite kernel `k`. -/
noncomputable def minSegMMD {Ω XSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace XSpace] {n : ℤ} {κ : ℕ}
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {k : XSpace → XSpace → ℝ} (hk : Matrix.PosSemidef k) : ℝ :=
  (Finset.Icc 1 (κ - 1)).inf' (Finset.nonempty_Icc.mpr (by have := M.two_le_κ; omega)) fun j ↦
    ‖hk.kernelMeanEmbedding (M.segLaw j) - hk.kernelMeanEmbedding (M.segLaw (j + 1))‖

/-- Definitional unfolding of `minSegMMD`. -/
theorem minSegMMD_def {Ω XSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace XSpace] {n : ℤ} {κ : ℕ}
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {k : XSpace → XSpace → ℝ} (hk : Matrix.PosSemidef k) :
    minSegMMD M hk =
      (Finset.Icc 1 (κ - 1)).inf' (Finset.nonempty_Icc.mpr (by have := M.two_le_κ; omega)) fun j ↦
        ‖hk.kernelMeanEmbedding (M.segLaw j) - hk.kernelMeanEmbedding (M.segLaw (j + 1))‖ :=
  rfl

/-- Nonnegativity of `minSegMMD`. -/
theorem minSegMMD_nonneg {Ω XSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace XSpace] {n : ℤ} {κ : ℕ}
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {k : XSpace → XSpace → ℝ} (hk : Matrix.PosSemidef k) :
    0 ≤ minSegMMD M hk := by
  rw [minSegMMD_def, Finset.le_inf'_iff]
  intro j _
  exact norm_nonneg _

/-- Each adjacent segment MMD is at least `minSegMMD`. -/
theorem minSegMMD_le {Ω XSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace XSpace] {n : ℤ} {κ : ℕ}
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {k : XSpace → XSpace → ℝ} (hk : Matrix.PosSemidef k)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ κ - 1) :
    minSegMMD M hk ≤
      ‖hk.kernelMeanEmbedding (M.segLaw j) - hk.kernelMeanEmbedding (M.segLaw (j + 1))‖ := by
  rw [minSegMMD_def]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩)

/-- For a continuous universal positive-semidefinite kernel on a compact metrizable space, the
minimal adjacent-segment MMD separation `minSegMMD M hk` is strictly positive. -/
theorem minSegMMD_pos_of_universal {Ω XSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace XSpace] [CompactSpace XSpace] [MeasurableSpace XSpace] [BorelSpace XSpace]
    [HasOuterApproxClosed XSpace] {n : ℤ} {κ : ℕ}
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {k : XSpace → XSpace → ℝ} (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (hku : TauCeti.IsUniversalKernel k) :
    0 < minSegMMD M hk := by
  rw [minSegMMD_def, Finset.lt_inf'_iff]
  intro j hj
  have := M.isProb_segLaw j
  have := M.isProb_segLaw (j + 1)
  rw [norm_pos_iff, sub_ne_zero]
  intro heq
  exact M.segLaw_ne_succ j hj ((hk.kernelMeanEmbedding_inj hkc hku).mp heq)

/-- Squared minimal MMD bound in terms of double kernel integrals against consecutive segment
distributions. -/
theorem minSegMMD_sq_le_kernel_energy {Ω XSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace XSpace] {n : ℤ} {κ : ℕ}
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {k : XSpace → XSpace → ℝ} (hk : Matrix.PosSemidef k)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ κ - 1)
    (hint₁ : Integrable hk.kolmogorovFeature (M.segLaw j))
    (hint₂ : Integrable hk.kolmogorovFeature (M.segLaw (j + 1))) :
    minSegMMD M hk ^ 2 ≤
      ∫ y, ∫ x, k x y ∂(M.segLaw j) ∂(M.segLaw j) -
        2 * ∫ y, ∫ x, k x y ∂(M.segLaw j) ∂(M.segLaw (j + 1)) +
        ∫ y, ∫ x, k x y ∂(M.segLaw (j + 1)) ∂(M.segLaw (j + 1)) := by
  rw [← hk.norm_kernelMeanEmbedding_sub_sq hint₁ hint₂]
  have hle := minSegMMD_le M hk hj₁ hj₂
  have hnorm : 0 ≤
      ‖hk.kernelMeanEmbedding (M.segLaw j) - hk.kernelMeanEmbedding (M.segLaw (j + 1))‖ :=
    norm_nonneg _
  exact sq_le_sq' (by linarith [minSegMMD_nonneg M hk, hnorm]) hle

end KCPConstantsAndQuantiles

/-! ### 3. Theoretical and Operational Plug-In Calibration Formulas -/

section PlugInCalibration

/-- Theoretical KCP signal-to-noise ratio condition at confidence level `1 - α₀`:
`\underline{\Delta}^2 / M^2 >
148 \kappa (\kappa + 1) ((\log(1 / \alpha_0) + \log n + 1) / (n \underline{\Lambda}))`. -/
def theoSNRCondition (ΔSq M Λ : ℝ) (κ : ℕ) (α₀ n : ℝ) : Prop :=
  (ΔSq / M ^ 2) >
    148 * (κ : ℝ) * ((κ : ℝ) + 1) * ((Real.log (1 / α₀) + Real.log n + 1) / (n * Λ))

/-- Characterization of `theoSNRCondition`. -/
@[simp, grind =]
theorem theoSNRCondition_iff (ΔSq M Λ : ℝ) (κ : ℕ) (α₀ n : ℝ) :
    theoSNRCondition ΔSq M Λ κ α₀ n ↔
      (ΔSq / M ^ 2) >
        148 * (κ : ℝ) * ((κ : ℝ) + 1) * ((Real.log (1 / α₀) + Real.log n + 1) / (n * Λ)) :=
  Iff.rfl

/-- Theoretical KCP localization radius
`\delta_n^{\mathrm{theo}} :=
(148 \kappa M^2 / \underline{\Delta}^2) (\log(1 / \alpha_0) + \log n + 1)`. -/
noncomputable def theoLocRadius (κ : ℕ) (M ΔSq α₀ n : ℝ) : ℝ :=
  (148 * (κ : ℝ) * M ^ 2 / ΔSq) * (Real.log (1 / α₀) + Real.log n + 1)

/-- Definitional unfolding of `theoLocRadius`. -/
theorem theoLocRadius_def (κ : ℕ) (M ΔSq α₀ n : ℝ) :
    theoLocRadius κ M ΔSq α₀ n =
      (148 * (κ : ℝ) * M ^ 2 / ΔSq) * (Real.log (1 / α₀) + Real.log n + 1) :=
  rfl

/-- Operational plug-in signal-to-noise ratio condition with calibrated constant `C₀`:
`\widehat{\underline{\Delta}}^2 / M^2 >
C_0 \kappa (\kappa + 1) ((\log(1 / \alpha_0) + \log n + 1) / (n \widehat{\underline{\Lambda}}))`. -/
def operationalSNRCondition (C₀ hatΔSq M hatΛ : ℝ) (κ : ℕ) (α₀ n : ℝ) : Prop :=
  (hatΔSq / M ^ 2) >
    C₀ * (κ : ℝ) * ((κ : ℝ) + 1) * ((Real.log (1 / α₀) + Real.log n + 1) / (n * hatΛ))

/-- Characterization of `operationalSNRCondition`. -/
@[simp, grind =]
theorem operationalSNRCondition_iff (C₀ hatΔSq M hatΛ : ℝ) (κ : ℕ) (α₀ n : ℝ) :
    operationalSNRCondition C₀ hatΔSq M hatΛ κ α₀ n ↔
      (hatΔSq / M ^ 2) >
        C₀ * (κ : ℝ) * ((κ : ℝ) + 1) * ((Real.log (1 / α₀) + Real.log n + 1) / (n * hatΛ)) :=
  Iff.rfl

/-- The theoretical SNR condition is the operational SNR condition instantiated at `C₀ = 148`. -/
theorem theoSNRCondition_iff_operationalSNRCondition_148 (ΔSq M Λ : ℝ) (κ : ℕ) (α₀ n : ℝ) :
    theoSNRCondition ΔSq M Λ κ α₀ n ↔ operationalSNRCondition 148 ΔSq M Λ κ α₀ n :=
  Iff.rfl

/-- Operational plug-in localization radius
`\delta_n := C_0 (\kappa M^2 / \widehat{\underline{\Delta}}^2) (\log(1 / \alpha_0) + \log n + 1)`.
-/
noncomputable def operationalLocRadius (C₀ : ℝ) (κ : ℕ) (M hatΔSq α₀ n : ℝ) : ℝ :=
  C₀ * ((κ : ℝ) * M ^ 2 / hatΔSq) * (Real.log (1 / α₀) + Real.log n + 1)

/-- Definitional unfolding of `operationalLocRadius`. -/
theorem operationalLocRadius_def (C₀ : ℝ) (κ : ℕ) (M hatΔSq α₀ n : ℝ) :
    operationalLocRadius C₀ κ M hatΔSq α₀ n =
      C₀ * ((κ : ℝ) * M ^ 2 / hatΔSq) * (Real.log (1 / α₀) + Real.log n + 1) :=
  rfl

/-- Operational grid step `\eta := \max(\lfloor \delta_n / 2 \rfloor, 1)` used by the GTST
procedure. -/
noncomputable def operationalGridStep (δ_n : ℝ) : ℤ :=
  max ⌊δ_n / 2⌋ 1

/-- Definitional unfolding of `operationalGridStep`. -/
theorem operationalGridStep_def (δ_n : ℝ) :
    operationalGridStep δ_n = max ⌊δ_n / 2⌋ 1 :=
  rfl

/-- Substituting `y = \log(1 / \alpha_0)` aligns the Garreau--Arlot quantile level `1 - e^{-y}`
with `1 - \alpha_0` for `α₀ > 0`. -/
theorem probQuantile_one_sub_exp_neg_log_one_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    probQuantile μ X (1 - Real.exp (-Real.log (1 / α₀))) = probQuantile μ X (1 - α₀) := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα₀]

/-- Equivalence between `theoSNRCondition` and `148 < garreauArlotSNR` at `y = \log(1 / \alpha_0)`.
-/
theorem theoSNRCondition_iff_garreauArlotSNR {ΔSq M Λ : ℝ} {κ : ℕ} {α₀ n : ℝ}
    (hΛ : 0 < Λ) (hn : 0 < n) (hκ : 0 < (κ : ℝ))
    (hlog : 0 < Real.log (1 / α₀) + Real.log n + 1) :
    theoSNRCondition ΔSq M Λ κ α₀ n ↔
      148 < garreauArlotSNR ΔSq M Λ κ (Real.log (1 / α₀)) n := by
  have hκ1 : 0 < (κ : ℝ) + 1 := by linarith
  have hnΛ : 0 < n * Λ := mul_pos hn hΛ
  have hden : 0 < (κ : ℝ) * (((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1)) := by
    positivity
  rw [theoSNRCondition_iff, gt_iff_lt, garreauArlotSNR_def]
  have hL : 148 * (κ : ℝ) * ((κ : ℝ) + 1) * ((Real.log (1 / α₀) + Real.log n + 1) / (n * Λ)) <
      ΔSq / M ^ 2 ↔
      148 * (κ : ℝ) * ((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1) <
        (ΔSq / M ^ 2) * (n * Λ) := by
    rw [← mul_lt_mul_iff_left₀ hnΛ]
    have hl : 148 * (κ : ℝ) * ((κ : ℝ) + 1) *
        ((Real.log (1 / α₀) + Real.log n + 1) / (n * Λ)) * (n * Λ) =
        148 * (κ : ℝ) * ((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1) := by
      field_simp [hnΛ.ne']
    rw [hl]
  have hR : (148 : ℝ) <
      ΔSq / M ^ 2 * (Λ / (κ : ℝ)) *
        (n / (((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1))) ↔
      148 * (κ : ℝ) * ((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1) <
        (ΔSq / M ^ 2) * (n * Λ) := by
    rw [← mul_lt_mul_iff_left₀ hden]
    have hl : (148 : ℝ) * ((κ : ℝ) * (((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1))) =
        148 * (κ : ℝ) * ((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1) := by ring
    have hr : ΔSq / M ^ 2 * (Λ / (κ : ℝ)) *
        (n / (((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1))) *
        ((κ : ℝ) * (((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1))) =
        (ΔSq / M ^ 2) * (n * Λ) := by
      have hκ1log : ((κ : ℝ) + 1) * (Real.log (1 / α₀) + Real.log n + 1) ≠ 0 := by positivity
      field_simp [hκ.ne', hκ1log]
    rw [hl, hr]
  exact hL.trans hR.symm

/-- The theoretical localization radius equals the operational localization radius with `C₀ = 148`.
-/
theorem theoLocRadius_eq_operationalLocRadius_148 (κ : ℕ) (M ΔSq α₀ n : ℝ) :
    theoLocRadius κ M ΔSq α₀ n = operationalLocRadius 148 κ M ΔSq α₀ n := by
  rw [theoLocRadius_def, operationalLocRadius_def]
  ring

/-- Dividing the theoretical localization radius `\delta_n^{\mathrm{theo}}` by `n` recovers the
Garreau--Arlot relative localization rate `v_1(\log(1 / \alpha_0))`. -/
theorem theoLocRadius_div_n_eq_garreauArlotLocRate (κ : ℕ) (M ΔSq α₀ n : ℝ) :
    theoLocRadius κ M ΔSq α₀ n / n =
      garreauArlotLocRate κ M ΔSq (Real.log (1 / α₀)) n := by
  rw [theoLocRadius_def, garreauArlotLocRate_def]
  ring

/-- The operational grid step `\eta = \max(\lfloor \delta_n / 2 \rfloor, 1)` is always at least `1`.
-/
theorem one_le_operationalGridStep (δ_n : ℝ) : 1 ≤ operationalGridStep δ_n :=
  le_max_right _ _

/-- When `2 ≤ \delta_n`, the operational grid step satisfies `\eta ≤ \delta_n / 2`. -/
theorem operationalGridStep_le_of_two_le {δ_n : ℝ} (hδ : 2 ≤ δ_n) :
    (operationalGridStep δ_n : ℝ) ≤ δ_n / 2 := by
  rw [operationalGridStep_def, Int.cast_max, Int.cast_one]
  exact max_le (Int.floor_le (δ_n / 2)) (by linarith)

/-- When `2 ≤ \delta_n`, `operationalGridStep δ_n = ⌊δ_n / 2⌋`. -/
theorem operationalGridStep_eq_floor_of_two_le {δ_n : ℝ} (hδ : 2 ≤ δ_n) :
    operationalGridStep δ_n = ⌊δ_n / 2⌋ := by
  rw [operationalGridStep_def]
  exact max_eq_left (Int.le_floor.mpr (by norm_num; linarith))

/-- When `\delta_n < 2`, `operationalGridStep δ_n = 1`. -/
theorem operationalGridStep_eq_one_of_lt_two {δ_n : ℝ} (hδ : δ_n < 2) :
    operationalGridStep δ_n = 1 := by
  rw [operationalGridStep_def]
  have hfl : ⌊δ_n / 2⌋ ≤ 0 := by
    have hlt : ⌊δ_n / 2⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith)
    omega
  exact max_eq_right (by omega)

/-- Empirical plug-in squared jump size
`\widehat{\underline{\Delta}}^2 := \min_{1 \le i \le \kappa - 1}
\mathrm{MMD}_b^2(\{X_{\hat{\tau}_{i-1}+1}, \dots, X_{\hat{\tau}_i}\},
\{X_{\hat{\tau}_i+1}, \dots, X_{\hat{\tau}_{i+1}}\})` across adjacent detected segments. -/
noncomputable def plugInMinJumpSq {XSpace : Type*} {k : XSpace → XSpace → ℝ}
    (hk : Matrix.PosSemidef k) {n : ℤ} {κ : ℕ} (hat_τ : Segmentation n κ)
    (x : ℤ → XSpace) : ℝ :=
  if hκ : (Finset.Icc 1 (κ - 1)).Nonempty then
    (Finset.Icc 1 (κ - 1)).inf' hκ fun i ↦
      empMMDSq hk (hat_τ.oracleLeftSegment i) (hat_τ.oracleRightSegment i) x
  else 0

/-- Definitional unfolding of `plugInMinJumpSq`. -/
theorem plugInMinJumpSq_def {XSpace : Type*} {k : XSpace → XSpace → ℝ}
    (hk : Matrix.PosSemidef k) {n : ℤ} {κ : ℕ} (hat_τ : Segmentation n κ)
    (x : ℤ → XSpace) :
    plugInMinJumpSq hk hat_τ x =
      if hκ : (Finset.Icc 1 (κ - 1)).Nonempty then
        (Finset.Icc 1 (κ - 1)).inf' hκ fun i ↦
          empMMDSq hk (hat_τ.oracleLeftSegment i) (hat_τ.oracleRightSegment i) x
      else 0 :=
  rfl

/-- The empirical plug-in squared jump size `\widehat{\underline{\Delta}}^2` is nonnegative. -/
theorem plugInMinJumpSq_nonneg {XSpace : Type*} {k : XSpace → XSpace → ℝ}
    (hk : Matrix.PosSemidef k) {n : ℤ} {κ : ℕ} (hat_τ : Segmentation n κ)
    (x : ℤ → XSpace) :
    0 ≤ plugInMinJumpSq hk hat_τ x := by
  rw [plugInMinJumpSq_def]
  split_ifs with hκ
  · refine Finset.le_inf' hκ _ fun i _ ↦ ?_
    rw [← empMMD_sq_eq_empMMDSq]
    exact sq_nonneg _
  · exact le_rfl

/-- For every detected change-point index `1 \le i \le \kappa - 1`, `\widehat{\underline{\Delta}}^2`
is bounded above by the empirical squared MMD between the adjacent detected segments. -/
theorem plugInMinJumpSq_le {XSpace : Type*} {k : XSpace → XSpace → ℝ}
    (hk : Matrix.PosSemidef k) {n : ℤ} {κ : ℕ} (hat_τ : Segmentation n κ)
    (x : ℤ → XSpace) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ κ - 1) :
    plugInMinJumpSq hk hat_τ x ≤
      empMMDSq hk (hat_τ.oracleLeftSegment i) (hat_τ.oracleRightSegment i) x := by
  have hmem : i ∈ Finset.Icc 1 (κ - 1) := Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩
  have hne : (Finset.Icc 1 (κ - 1)).Nonempty := ⟨i, hmem⟩
  rw [plugInMinJumpSq_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le _ hmem

end PlugInCalibration

/-! ### 4. Explicit Positive-Semidefinite Reproducing Kernel Families -/

section KernelFamilies

variable {E : Type*} [SeminormedAddCommGroup E]

/-! #### 4.1. Gaussian kernel -/

/-- Gaussian (radial basis function) kernel `k(x, y) = \exp(-\|x - y\|^2 / (2\sigma^2))` with
bandwidth parameter `σ` on a seminormed space `E`. -/
noncomputable def gaussianKernel (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-(‖x - y‖ ^ 2 / (2 * σ ^ 2)))

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = Real.exp (-(‖x - y‖ ^ 2 / (2 * σ ^ 2))) :=
  rfl

/-- Symmetry of the Gaussian kernel. -/
theorem gaussianKernel_symm (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = gaussianKernel σ y x := by
  rw [gaussianKernel_def, gaussianKernel_def, norm_sub_rev]

/-- The Gaussian kernel is positive semidefinite on any real inner-product space `E`. -/
theorem posSemidef_gaussianKernel [InnerProductSpace ℝ E] (σ : ℝ) :
    Matrix.PosSemidef (gaussianKernel (E := E) σ) := by
  have hpsd := TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow (V := E)
    (β := 2) (t := (2 * σ ^ 2)⁻¹) (by norm_num) le_rfl (by positivity)
  have heq : (fun x y : E ↦ Real.exp (-((2 * σ ^ 2)⁻¹ * ‖x - y‖ ^ (2 : ℝ)))) =
      gaussianKernel (E := E) σ := by
    ext x y
    rw [gaussianKernel_def, Real.rpow_two, inv_mul_eq_div]
  exact heq ▸ hpsd

/-- Strict positivity of the Gaussian kernel. -/
theorem gaussianKernel_pos (σ : ℝ) (x y : E) : 0 < gaussianKernel σ x y :=
  Real.exp_pos _

/-- Nonnegativity of the Gaussian kernel. -/
theorem gaussianKernel_nonneg (σ : ℝ) (x y : E) : 0 ≤ gaussianKernel σ x y :=
  (gaussianKernel_pos σ x y).le

/-- Upper bound `gaussianKernel σ x y ≤ 1` (witnessing uniform boundedness with `M = 1`). -/
theorem gaussianKernel_le_one (σ : ℝ) (x y : E) : gaussianKernel σ x y ≤ 1 := by
  rw [gaussianKernel_def, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- Diagonal value `gaussianKernel σ x x = 1`. -/
@[simp, grind =]
theorem gaussianKernel_self (σ : ℝ) (x : E) : gaussianKernel σ x x = 1 := by
  simp [gaussianKernel_def]

/-- Joint continuity of the Gaussian kernel on `E × E`. -/
theorem continuous_gaussianKernel (σ : ℝ) :
    Continuous (Function.uncurry (gaussianKernel (E := E) σ)) := by
  change Continuous fun p : E × E ↦ Real.exp (-(‖p.1 - p.2‖ ^ 2 / (2 * σ ^ 2)))
  fun_prop

/-- Joint measurability of the Gaussian kernel on `E × E`. -/
theorem measurable_gaussianKernel [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (σ : ℝ) :
    Measurable (Function.uncurry (gaussianKernel (E := E) σ)) :=
  (continuous_gaussianKernel (E := E) σ).measurable

/-! #### 4.2. Laplace kernel -/

/-- Laplace (exponential) kernel `k(x, y) = \exp(-\|x - y\| / \sigma)` with bandwidth parameter `σ`
on a seminormed space `E`. -/
noncomputable def laplaceKernel (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-(‖x - y‖ / σ))

/-- Definitional unfolding of `laplaceKernel`. -/
theorem laplaceKernel_def (σ : ℝ) (x y : E) :
    laplaceKernel σ x y = Real.exp (-(‖x - y‖ / σ)) :=
  rfl

/-- Symmetry of the Laplace kernel. -/
theorem laplaceKernel_symm (σ : ℝ) (x y : E) :
    laplaceKernel σ x y = laplaceKernel σ y x := by
  rw [laplaceKernel_def, laplaceKernel_def, norm_sub_rev]

/-- The Laplace kernel is positive semidefinite for every `σ > 0` on any real inner-product space
`E`. -/
theorem posSemidef_laplaceKernel [InnerProductSpace ℝ E] {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (laplaceKernel (E := E) σ) := by
  have hpsd := TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow (V := E)
    (β := 1) (t := σ⁻¹) zero_lt_one (by norm_num) (inv_nonneg.mpr hσ.le)
  have heq : (fun x y : E ↦ Real.exp (-(σ⁻¹ * ‖x - y‖ ^ (1 : ℝ)))) =
      laplaceKernel (E := E) σ := by
    ext x y
    rw [laplaceKernel_def, Real.rpow_one, inv_mul_eq_div]
  exact heq ▸ hpsd

/-- Strict positivity of the Laplace kernel. -/
theorem laplaceKernel_pos (σ : ℝ) (x y : E) : 0 < laplaceKernel σ x y :=
  Real.exp_pos _

/-- Nonnegativity of the Laplace kernel. -/
theorem laplaceKernel_nonneg (σ : ℝ) (x y : E) : 0 ≤ laplaceKernel σ x y :=
  (laplaceKernel_pos σ x y).le

/-- Upper bound `laplaceKernel σ x y ≤ 1` for `σ > 0` (witnessing uniform boundedness with `M = 1`).
-/
theorem laplaceKernel_le_one {σ : ℝ} (hσ : 0 < σ) (x y : E) : laplaceKernel σ x y ≤ 1 := by
  rw [laplaceKernel_def, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (norm_nonneg _) hσ.le

/-- Diagonal value `laplaceKernel σ x x = 1`. -/
@[simp, grind =]
theorem laplaceKernel_self (σ : ℝ) (x : E) : laplaceKernel σ x x = 1 := by
  simp [laplaceKernel_def]

/-- Joint continuity of the Laplace kernel on `E × E`. -/
theorem continuous_laplaceKernel (σ : ℝ) :
    Continuous (Function.uncurry (laplaceKernel (E := E) σ)) := by
  change Continuous fun p : E × E ↦ Real.exp (-(‖p.1 - p.2‖ / σ))
  fun_prop

/-- Joint measurability of the Laplace kernel on `E × E`. -/
theorem measurable_laplaceKernel [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (σ : ℝ) :
    Measurable (Function.uncurry (laplaceKernel (E := E) σ)) :=
  (continuous_laplaceKernel (E := E) σ).measurable

section InnerProductKernels

variable [InnerProductSpace ℝ E]

/-! #### 4.3. Linear kernel -/

/-- Linear kernel `k(x, y) = \langle x, y \rangle` on a real inner-product space `E`. -/
def linearKernel (x y : E) : ℝ :=
  ⟪x, y⟫_ℝ

/-- Definitional unfolding of `linearKernel`. -/
theorem linearKernel_def (x y : E) : linearKernel x y = ⟪x, y⟫_ℝ :=
  rfl

/-- Symmetry of the linear kernel. -/
theorem linearKernel_symm (x y : E) : linearKernel x y = linearKernel y x :=
  real_inner_comm y x

/-- The linear kernel is positive semidefinite on any real inner-product space `E`. -/
theorem posSemidef_linearKernel : Matrix.PosSemidef (linearKernel (E := E)) := by
  have hgram := TauCeti.posSemidef_gram ℝ (id : E → E)
  have heq : Matrix.gram ℝ (id : E → E) = linearKernel (E := E) := by
    ext x y
    simp only [Matrix.gram_apply, id_eq, linearKernel_def]
  exact heq ▸ hgram

/-- Diagonal value `linearKernel x x = ‖x‖ ^ 2`. -/
@[simp, grind =]
theorem linearKernel_self (x : E) : linearKernel x x = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x

/-- Boundedness of the linear kernel on a norm-truncated ball `‖x‖ ≤ R`. -/
theorem linearKernel_self_le_of_norm_le {x : E} {R : ℝ} (hx : ‖x‖ ≤ R) :
    linearKernel x x ≤ R ^ 2 := by
  rw [linearKernel_self]
  exact sq_le_sq' (by linarith [norm_nonneg x]) hx

/-- Joint continuity of the linear kernel on `E × E`. -/
theorem continuous_linearKernel :
    Continuous (Function.uncurry (linearKernel (E := E))) :=
  continuous_inner

/-- Joint measurability of the linear kernel on `E × E`. -/
theorem measurable_linearKernel [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] :
    Measurable (Function.uncurry (linearKernel (E := E))) :=
  (continuous_linearKernel (E := E)).measurable

/-! #### 4.4. Degree-2 polynomial kernel -/

/-- Polynomial kernel of degree `2` with offset `1`: `k(x, y) = (\langle x, y \rangle + 1)^2` on a
real inner-product space `E`. -/
def poly2Kernel (x y : E) : ℝ :=
  (⟪x, y⟫_ℝ + 1) ^ 2

/-- Definitional unfolding of `poly2Kernel`. -/
theorem poly2Kernel_def (x y : E) : poly2Kernel x y = (⟪x, y⟫_ℝ + 1) ^ 2 :=
  rfl

/-- Symmetry of the degree-2 polynomial kernel. -/
theorem poly2Kernel_symm (x y : E) : poly2Kernel x y = poly2Kernel y x := by
  rw [poly2Kernel_def, poly2Kernel_def, real_inner_comm]

/-- The degree-2 polynomial kernel `(\langle x, y \rangle + 1)^2` is positive semidefinite on any
real inner-product space `E`. -/
theorem posSemidef_poly2Kernel : Matrix.PosSemidef (poly2Kernel (E := E)) := by
  have hsum : Matrix.PosSemidef (fun x y : E ↦ ⟪x, y⟫_ℝ + 1) :=
    (posSemidef_linearKernel (E := E)).add (TauCeti.posSemidef_const_one (R := ℝ) (α := E))
  exact hsum.hadamard_pow 2

/-- Nonnegativity of the degree-2 polynomial kernel. -/
theorem poly2Kernel_nonneg (x y : E) : 0 ≤ poly2Kernel x y :=
  sq_nonneg _

/-- Diagonal value `poly2Kernel x x = (‖x‖ ^ 2 + 1) ^ 2`. -/
@[simp, grind =]
theorem poly2Kernel_self (x : E) : poly2Kernel x x = (‖x‖ ^ 2 + 1) ^ 2 := by
  rw [poly2Kernel_def, real_inner_self_eq_norm_sq]

/-- Boundedness of the degree-2 polynomial kernel on a norm-truncated ball `‖x‖ ≤ R`. -/
theorem poly2Kernel_self_le_of_norm_le {x : E} {R : ℝ} (hx : ‖x‖ ≤ R) :
    poly2Kernel x x ≤ (R ^ 2 + 1) ^ 2 := by
  rw [poly2Kernel_self]
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
  exact sq_le_sq' (by nlinarith [sq_nonneg ‖x‖, sq_nonneg R]) (by linarith)

/-- Joint continuity of the degree-2 polynomial kernel on `E × E`. -/
theorem continuous_poly2Kernel :
    Continuous (Function.uncurry (poly2Kernel (E := E))) := by
  change Continuous fun p : E × E ↦ (⟪p.1, p.2⟫_ℝ + 1) ^ 2
  exact (continuous_inner.add continuous_const).pow 2

/-- Joint measurability of the degree-2 polynomial kernel on `E × E`. -/
theorem measurable_poly2Kernel [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] :
    Measurable (Function.uncurry (poly2Kernel (E := E))) :=
  (continuous_poly2Kernel (E := E)).measurable

end InnerProductKernels

end KernelFamilies

end Papers.arxiv_2607_14814
