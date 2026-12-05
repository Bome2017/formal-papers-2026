module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiao Liu, Lijian Lu, Mingzheng Wang, "The
   Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization",
   arXiv:2610.22864 (v1), https://arxiv.org/abs/2610.22864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22864.HotellingNDC

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voluntary Data Disclosure Regions, Anonymous Demand, and Equilibrium Primitives

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Voluntary Data Disclosure (VDD) service-provision parameter regions (`P₁`, `P₂`, `P₃`), radical
boundary thresholds, consumer opt-in and opt-out continuation utilities, Lebesgue anonymous demand
on `[0, 1] \ [d, 1 - d]`, and the symmetric rational-expectations Nash equilibrium predicate from
Hexiao Liu, Lijian Lu, and Mingzheng Wang, *The Source of Data Value: Consumer Disclosure, Access
Design, and Platform Monetization* (`arXiv:2610.22864v1`).

## Main declarations

- `Papers.arxiv_2610_22864.inRegionP1`, `Papers.arxiv_2610_22864.inRegionP2`,
  `Papers.arxiv_2610_22864.vddBarV1`, `Papers.arxiv_2610_22864.vddBarV2`,
  `Papers.arxiv_2610_22864.vddHPlus`, `Papers.arxiv_2610_22864.vddHMinus`,
  `Papers.arxiv_2610_22864.inRegionP3`, `Papers.arxiv_2610_22864.inVDDProvisionRegion`:
  disjoint VDD service-provision parameter regions and radical boundary thresholds.
- `Papers.arxiv_2610_22864.vddOptInUtil`, `Papers.arxiv_2610_22864.vddOptOutUtil`,
  `Papers.arxiv_2610_22864.vddXHat`, `Papers.arxiv_2610_22864.vddAnticipatedOptInSet`,
  `Papers.arxiv_2610_22864.vddAnonDemand`, `Papers.arxiv_2610_22864.vddAnonDemand_eq_volume`,
  `Papers.arxiv_2610_22864.vddStage3AnonRev1`, `Papers.arxiv_2610_22864.vddStage3AnonRev2`,
  `Papers.arxiv_2610_22864.IsVDDPPSymmetricREE`, `Papers.arxiv_2610_22864.inVDDPPRegionA`,
  `Papers.arxiv_2610_22864.inVDDPPRegionB`: consumer disclosure utilities, anticipated opt-in set,
  Lebesgue anonymous demand, Stage-3 anonymous revenues, and symmetric REE primitives.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 3.3 & Appendix EC.3 (`main.tex:1581-1591`):
  `inRegionP1`, `inRegionP2`, `vddBarV1`, `vddBarV2`, `vddHPlus`, `vddHMinus`, `inRegionP3`,
  `inVDDProvisionRegion`, `inRegionP3_bounds`.
- Appendix EC.1.2 & Appendix EC.4
  (`main.tex:1911-1931`): `vddOptInUtil`, `vddOptOutUtil`, `vddXHat`, `vddAnticipatedOptInSet`,
  `vddOptOutUtil_le_vddOptInUtil_iff`, `vddAnonDemand`, `vddAnonDemand_eq_volume`,
  `vddStage3AnonRev1`, `vddStage3AnonRev2`, `IsVDDPPSymmetricREE`, `inVDDPPRegionA`,
  `inVDDPPRegionB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

open MeasureTheory

section VDDProvisionRegions

/-- Low-to-moderate valuation VDD service-provision region `1/2 < v ≤ 1` and `0 < c ≤ v - 1/2`. -/
def inRegionP1 (v c : ℝ) : Prop := 1 / 2 < v ∧ v ≤ 1 ∧ 0 < c ∧ c ≤ v - 1 / 2

/-- Definitional characterization of `inRegionP1`. -/
theorem inRegionP1_iff (v c : ℝ) :
    inRegionP1 v c ↔ 1 / 2 < v ∧ v ≤ 1 ∧ 0 < c ∧ c ≤ v - 1 / 2 := by rfl

/-- Midpoint-indifference VDD service-provision boundary `1 < v` and `c = min (v - 1/2) 1`. -/
def inRegionP2 (v c : ℝ) : Prop := 1 < v ∧ c = min (v - 1 / 2) 1

/-- Definitional characterization of `inRegionP2`. -/
theorem inRegionP2_iff (v c : ℝ) :
    inRegionP2 v c ↔ 1 < v ∧ c = min (v - 1 / 2) 1 := by rfl

/-- First high-valuation regime threshold `(3 + √2) / 2`. -/
noncomputable def vddBarV1 : ℝ := (3 + Real.sqrt 2) / 2

/-- Definitional equality for `vddBarV1`. -/
theorem vddBarV1_def : vddBarV1 = (3 + Real.sqrt 2) / 2 := by rfl

/-- Upper high-valuation regime threshold `(5 + √17) / 4`. -/
noncomputable def vddBarV2 : ℝ := (5 + Real.sqrt 17) / 4

/-- Definitional equality for `vddBarV2`. -/
theorem vddBarV2_def : vddBarV2 = (5 + Real.sqrt 17) / 4 := by rfl

/-- Upper quadratic disclosure-threshold root `(v + 3 + √(-16v² + 40v - 8)) / 17`. -/
noncomputable def vddHPlus (v : ℝ) : ℝ :=
  (v + 3 + Real.sqrt (-16 * v ^ 2 + 40 * v - 8)) / 17

/-- Definitional equality for `vddHPlus`. -/
theorem vddHPlus_def (v : ℝ) :
    vddHPlus v = (v + 3 + Real.sqrt (-16 * v ^ 2 + 40 * v - 8)) / 17 := by rfl

/-- Lower quadratic disclosure-threshold root `(v + 3 - √(-16v² + 40v - 8)) / 17`. -/
noncomputable def vddHMinus (v : ℝ) : ℝ :=
  (v + 3 - Real.sqrt (-16 * v ^ 2 + 40 * v - 8)) / 17

/-- Definitional equality for `vddHMinus`. -/
theorem vddHMinus_def (v : ℝ) :
    vddHMinus v = (v + 3 - Real.sqrt (-16 * v ^ 2 + 40 * v - 8)) / 17 := by rfl

/-- High-valuation segmentation VDD service-provision region across `[3/2, vddBarV2]`. -/
def inRegionP3 (v c : ℝ) : Prop :=
  (3 / 2 < v ∧ v ≤ vddBarV1 ∧ v - 1 + 1 / (4 * (v - 1)) ≤ c ∧ c ≤ v - 1 + vddHPlus v) ∨
  (vddBarV1 < v ∧ v ≤ 9 / 4 ∧ 2 * v - 3 ≤ c ∧ c ≤ v - 1 + vddHPlus v) ∨
  (9 / 4 < v ∧ v ≤ vddBarV2 ∧ v - 1 + vddHMinus v ≤ c ∧ c ≤ v - 1 + vddHPlus v)

/-- Definitional characterization of `inRegionP3`. -/
theorem inRegionP3_iff (v c : ℝ) : inRegionP3 v c ↔
    (3 / 2 < v ∧ v ≤ vddBarV1 ∧ v - 1 + 1 / (4 * (v - 1)) ≤ c ∧ c ≤ v - 1 + vddHPlus v) ∨
    (vddBarV1 < v ∧ v ≤ 9 / 4 ∧ 2 * v - 3 ≤ c ∧ c ≤ v - 1 + vddHPlus v) ∨
    (9 / 4 < v ∧ v ≤ vddBarV2 ∧ v - 1 + vddHMinus v ≤ c ∧ c ≤ v - 1 + vddHPlus v) := by rfl

/-- Union of the three VDD service-provision regions. -/
def inVDDProvisionRegion (v c : ℝ) : Prop := inRegionP1 v c ∨ inRegionP2 v c ∨ inRegionP3 v c

/-- Definitional characterization of `inVDDProvisionRegion`. -/
theorem inVDDProvisionRegion_iff (v c : ℝ) :
    inVDDProvisionRegion v c ↔ inRegionP1 v c ∨ inRegionP2 v c ∨ inRegionP3 v c := by rfl

/-- Numerical enclosure `3/2 < vddBarV1 < 9/4`. -/
theorem vddBarV1_bounds : 3 / 2 < vddBarV1 ∧ vddBarV1 < 9 / 4 := by
  rw [vddBarV1_def]
  have h0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Numerical enclosure `9/4 < vddBarV2 < 5/2`. -/
theorem vddBarV2_bounds : 9 / 4 < vddBarV2 ∧ vddBarV2 < 5 / 2 := by
  rw [vddBarV2_def]
  have h1 : (4 : ℝ) < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Nonnegativity of the radical discriminant `-16v² + 40v - 8` on `[3/2, vddBarV2]`. -/
theorem vddDiscriminant_nonneg {v : ℝ} (hv1 : 3 / 2 ≤ v) (hv2 : v ≤ vddBarV2) :
    0 ≤ -16 * v ^ 2 + 40 * v - 8 := by
  rw [vddBarV2_def] at hv2
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hsq : (4 * v - 5) ^ 2 ≤ 17 := by
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 4 * v - 5)
      (by linarith : 4 * v - 5 ≤ Real.sqrt 17)]
  linarith

/-- Root characterization for the cross-interval deviation quadratic on `[3/2, vddBarV2]`. -/
theorem vddQuad_nonpos_iff {v x : ℝ} (hv1 : 3 / 2 ≤ v) (hv2 : v ≤ vddBarV2) :
    17 * x ^ 2 - 2 * (v + 3) * x + (v - 1) ^ 2 ≤ 0 ↔ vddHMinus v ≤ x ∧ x ≤ vddHPlus v := by
  have hsq : Real.sqrt (-16 * v ^ 2 + 40 * v - 8) ^ 2 = -16 * v ^ 2 + 40 * v - 8 :=
    Real.sq_sqrt (vddDiscriminant_nonneg hv1 hv2)
  have hsr : 0 ≤ Real.sqrt (-16 * v ^ 2 + 40 * v - 8) := Real.sqrt_nonneg _
  have hfac : 17 * x ^ 2 - 2 * (v + 3) * x + (v - 1) ^ 2 =
      17 * (x - vddHMinus v) * (x - vddHPlus v) := by
    rw [vddHMinus_def, vddHPlus_def]; linear_combination hsq / 17
  have hle_roots : vddHMinus v ≤ vddHPlus v := by rw [vddHMinus_def, vddHPlus_def]; linarith
  rw [hfac]
  constructor
  · intro h
    by_contra hnot
    rcases lt_or_ge x (vddHMinus v) with hlt | hge
    · linarith [mul_pos_of_neg_of_neg (by linarith : x - vddHMinus v < 0)
        (by linarith : x - vddHPlus v < 0)]
    · have hgt : vddHPlus v < x := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
      linarith [mul_pos (by linarith : 0 < x - vddHMinus v) (by linarith : 0 < x - vddHPlus v)]
  · rintro ⟨h1, h2⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)]

/-- Strict upper bound `vddHPlus v < 1/2` for `3/2 < v ≤ vddBarV2`. -/
theorem vddHPlus_lt_half {v : ℝ} (hv1 : 3 / 2 < v) (hv2 : v ≤ vddBarV2) :
    vddHPlus v < 1 / 2 := by
  have hv5 : v < 5 / 2 := lt_of_le_of_lt hv2 vddBarV2_bounds.2
  rw [vddHPlus_def]
  have hlt : Real.sqrt (-16 * v ^ 2 + 40 * v - 8) < 11 / 2 - v := by
    rw [Real.sqrt_lt' (by linarith)]
    have hpos : 0 < 17 * (v - 3 / 2) ^ 2 := by positivity
    linarith [show (11 / 2 - v) ^ 2 - (-16 * v ^ 2 + 40 * v - 8) = 17 * (v - 3 / 2) ^ 2 by ring]
  linarith

/-- Structural parameter bounds implied by `inRegionP3 v c`. -/
theorem inRegionP3_bounds {v c : ℝ} (h : inRegionP3 v c) :
    3 / 2 < v ∧ v ≤ vddBarV2 ∧ 1 < c ∧ v - 1 + 1 / (4 * (v - 1)) ≤ c ∧ c < v - 1 / 2 ∧
      ((1 - v + c ≤ 1 / 4 ∧ v - 2 ≤ 1 - v + c) ∨
        17 * (1 - v + c) ^ 2 - 2 * (v + 3) * (1 - v + c) + (v - 1) ^ 2 ≤ 0) := by
  have hb1 := vddBarV1_bounds
  have hb2 := vddBarV2_bounds
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt1_of_inv : ∀ u : ℝ, 3 / 2 < u → 1 < u - 1 + 1 / (4 * (u - 1)) := by
    intro u hu
    have hu1 : u - 1 ≠ 0 := by linarith
    have hnum : 0 < (2 * u - 3) ^ 2 / (4 * (u - 1)) :=
      div_pos (sq_pos_of_pos (by linarith)) (by linarith)
    have hid : u - 1 + 1 / (4 * (u - 1)) - 1 = (2 * u - 3) ^ 2 / (4 * (u - 1)) := by
      field_simp; ring
    linarith
  rcases h with ⟨hv1, hv2, hc1, hc2⟩ | ⟨hv1, hv2, hc1, hc2⟩ | ⟨hv1, hv2, hc1, hc2⟩
  · have hv_top : v ≤ vddBarV2 := by linarith
    have hh_half : vddHPlus v < 1 / 2 := vddHPlus_lt_half hv1 hv_top
    have hv_bar : 2 * v - 3 ≤ Real.sqrt 2 := by rw [vddBarV1_def] at hv2; linarith
    have hsq_le : (2 * v - 3) ^ 2 ≤ 2 := by
      nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 2 * v - 3) hv_bar]
    have hv2_le : v - 2 ≤ 1 / (4 * (v - 1)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [show 4 * (v - 1) * (v - 2) = (2 * v - 3) ^ 2 - 1 by ring]
    refine ⟨hv1, hv_top, lt_of_lt_of_le (hgt1_of_inv v hv1) hc1, hc1, by linarith, ?_⟩
    rcases le_or_gt (1 - v + c) (1 / 4) with hx4 | hx4
    · exact Or.inl ⟨hx4, by linarith⟩
    · have hq4 : 17 * (1 / 4 : ℝ) ^ 2 - 2 * (v + 3) * (1 / 4) + (v - 1) ^ 2 ≤ 0 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ v - 1 / 4)
          (by linarith : v - 9 / 4 ≤ 0)]
      have hm_le : vddHMinus v ≤ 1 / 4 := ((vddQuad_nonpos_iff hv1.le hv_top).1 hq4).1
      exact Or.inr ((vddQuad_nonpos_iff hv1.le hv_top).2 ⟨by linarith, by linarith⟩)
  · have hv_lo : 3 / 2 < v := by linarith
    have hv_top : v ≤ vddBarV2 := by linarith
    have hh_half : vddHPlus v < 1 / 2 := vddHPlus_lt_half hv_lo hv_top
    have hv_bar : Real.sqrt 2 < 2 * v - 3 := by rw [vddBarV1_def] at hv1; linarith
    have hsq_gt : 2 < (2 * v - 3) ^ 2 := by
      nlinarith [mul_self_lt_mul_self (Real.sqrt_nonneg 2) hv_bar]
    have hinv_le : 1 / (4 * (v - 1)) ≤ v - 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith [show 4 * (v - 1) * (v - 2) = (2 * v - 3) ^ 2 - 1 by ring]
    have hc_inv : v - 1 + 1 / (4 * (v - 1)) ≤ c := by linarith
    refine ⟨hv_lo, hv_top, lt_of_lt_of_le (hgt1_of_inv v hv_lo) hc_inv, hc_inv, by linarith, ?_⟩
    rcases le_or_gt (1 - v + c) (1 / 4) with hx4 | hx4
    · exact Or.inl ⟨hx4, by linarith⟩
    · have hq4 : 17 * (1 / 4 : ℝ) ^ 2 - 2 * (v + 3) * (1 / 4) + (v - 1) ^ 2 ≤ 0 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ v - 1 / 4)
          (by linarith : v - 9 / 4 ≤ 0)]
      have hm_le : vddHMinus v ≤ 1 / 4 := ((vddQuad_nonpos_iff hv_lo.le hv_top).1 hq4).1
      exact Or.inr ((vddQuad_nonpos_iff hv_lo.le hv_top).2 ⟨by linarith, by linarith⟩)
  · have hv_lo : 3 / 2 < v := by linarith
    have hh_half : vddHPlus v < 1 / 2 := vddHPlus_lt_half hv_lo hv2
    have hm_gt4 : 1 / 4 < vddHMinus v := by
      rw [vddHMinus_def]
      have hlt : Real.sqrt (-16 * v ^ 2 + 40 * v - 8) < v - 5 / 4 := by
        rw [Real.sqrt_lt' (by linarith)]
        have hp : 0 < 17 * (v - 1 / 4) * (v - 9 / 4) :=
          mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
        linarith [show (v - 5 / 4) ^ 2 - (-16 * v ^ 2 + 40 * v - 8) =
          17 * (v - 1 / 4) * (v - 9 / 4) by ring]
      linarith
    have hinv4 : 1 / (4 * (v - 1)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hc_inv : v - 1 + 1 / (4 * (v - 1)) ≤ c := by linarith
    exact ⟨hv_lo, hv2, lt_of_lt_of_le (hgt1_of_inv v hv_lo) hc_inv, hc_inv, by linarith,
      Or.inr ((vddQuad_nonpos_iff hv_lo.le hv2).2 ⟨by linarith, by linarith⟩)⟩

/-- Disjointness of `inRegionP1` and `inRegionP2`. -/
theorem not_inRegionP2_of_inRegionP1 {v c : ℝ} (h : inRegionP1 v c) : ¬ inRegionP2 v c := by
  intro h2; linarith [h.2.1, h2.1]

/-- Disjointness of `inRegionP1` and `inRegionP3`. -/
theorem not_inRegionP3_of_inRegionP1 {v c : ℝ} (h : inRegionP1 v c) : ¬ inRegionP3 v c := by
  intro h3; linarith [h.2.1, (inRegionP3_bounds h3).1]

/-- Disjointness of `inRegionP2` and `inRegionP3`. -/
theorem not_inRegionP3_of_inRegionP2 {v c : ℝ} (h : inRegionP2 v c) : ¬ inRegionP3 v c := by
  intro h3
  have hc_le : c ≤ 1 := h.2.trans_le (min_le_right _ _)
  linarith [(inRegionP3_bounds h3).2.2.1]

end VDDProvisionRegions

section VDDDemandAndREE

/-- Consumer `x`'s continuation utility `max 0 (v - max x (1 - x)) - c` from opting in under
bilateral VDD. -/
def vddOptInUtil (v c x : ℝ) : ℝ := max 0 (v - max x (1 - x)) - c

/-- Definitional equality for `vddOptInUtil`. -/
theorem vddOptInUtil_def (v c x : ℝ) :
    vddOptInUtil v c x = max 0 (v - max x (1 - x)) - c := by rfl

/-- Consumer `x`'s continuation utility from opting out under symmetric anticipated uniform price
`p`. -/
def vddOptOutUtil (v p x : ℝ) : ℝ := max 0 (max (purchaseUtil1 v x p) (purchaseUtil2 v x p))

/-- Definitional equality for `vddOptOutUtil`. -/
theorem vddOptOutUtil_def (v p x : ℝ) :
    vddOptOutUtil v p x = max 0 (max (purchaseUtil1 v x p) (purchaseUtil2 v x p)) := by rfl

/-- Nonnegativity of anonymous opt-out continuation utility. -/
theorem vddOptOutUtil_nonneg (v p x : ℝ) : 0 ≤ vddOptOutUtil v p x := by
  rw [vddOptOutUtil_def]; exact le_max_left 0 _

/-- Nonnegativity of consumer entry utility under bilateral VDD. -/
theorem vddPP_entry_nonneg (v c p x : ℝ) :
    0 ≤ max (vddOptInUtil v c x) (vddOptOutUtil v p x) :=
  (vddOptOutUtil_nonneg v p x).trans (le_max_right _ _)

/-- Symmetric anticipated disclosure boundary `max 0 (max (1 - v + c) ((1 + c - p) / 2))`. -/
noncomputable def vddXHat (v c p : ℝ) : ℝ := max 0 (max (1 - v + c) ((1 + c - p) / 2))

/-- Definitional equality for `vddXHat`. -/
theorem vddXHat_def (v c p : ℝ) :
    vddXHat v c p = max 0 (max (1 - v + c) ((1 + c - p) / 2)) := by rfl

/-- Nonnegativity of `vddXHat`. -/
theorem vddXHat_nonneg (v c p : ℝ) : 0 ≤ vddXHat v c p := by
  rw [vddXHat_def]; exact le_max_left 0 _

/-- Anticipated opt-in set under symmetric uniform price `p` in the bilateral VDD subgame. -/
noncomputable def vddAnticipatedOptInSet (v c p : ℝ) : Set ℝ :=
  if vddXHat v c p ≤ 1 / 2 then Set.Icc (vddXHat v c p) (1 - vddXHat v c p) else ∅

/-- Definitional equality for `vddAnticipatedOptInSet`. -/
theorem vddAnticipatedOptInSet_def (v c p : ℝ) : vddAnticipatedOptInSet v c p =
    if vddXHat v c p ≤ 1 / 2 then Set.Icc (vddXHat v c p) (1 - vddXHat v c p) else ∅ := by rfl

private lemma vddOptIn_iff_left {c : ℝ} (v p : ℝ) {x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x)
    (hx_half : x ≤ 1 / 2) :
    vddOptOutUtil v p x ≤ vddOptInUtil v c x ↔ vddXHat v c p ≤ x := by
  rw [vddOptOutUtil_def, vddOptInUtil_def, vddXHat_def, purchaseUtil1_def, purchaseUtil2_def,
    max_eq_right (by linarith : x ≤ 1 - x),
    max_eq_left (by linarith : v - p - (1 - x) ≤ v - p - x)]
  constructor
  · intro h
    have hpos : 0 < v - (1 - x) := by
      by_contra hle; rw [max_eq_left (not_lt.mp hle)] at h
      linarith [le_max_left 0 (v - p - x)]
    rw [max_eq_right hpos.le] at h
    exact max_le hx0 (max_le (by linarith [le_max_left 0 (v - p - x)])
      (by linarith [le_max_right 0 (v - p - x)]))
  · intro h
    have h1 : 1 - v + c ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans h)
    have h2 : (1 + c - p) / 2 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans h)
    rw [max_eq_right (by linarith : 0 ≤ v - (1 - x))]
    exact max_le (by linarith) (by linarith)

/-- For `0 < c` and `x ∈ [0, 1]`, consumer `x` opts in under symmetric anticipated uniform price
`p` if and only if `x ∈ vddAnticipatedOptInSet v c p`. -/
theorem vddOptOutUtil_le_vddOptInUtil_iff {c : ℝ} (v p : ℝ) {x : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    vddOptOutUtil v p x ≤ vddOptInUtil v c x ↔ x ∈ vddAnticipatedOptInSet v c p := by
  rcases hx with ⟨hx0, hx1⟩
  rw [vddAnticipatedOptInSet_def]
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · rw [vddOptIn_iff_left v p hc hx0 hxh]
    split_ifs with hh
    · simp only [Set.mem_Icc]; exact ⟨fun h ↦ ⟨h, by linarith⟩, fun h ↦ h.1⟩
    · simp only [Set.mem_empty_iff_false, iff_false]; linarith
  · have hsym_in : vddOptInUtil v c x = vddOptInUtil v c (1 - x) := by
      rw [vddOptInUtil_def, vddOptInUtil_def, sub_sub_cancel, max_comm x (1 - x)]
    have hsym_out : vddOptOutUtil v p x = vddOptOutUtil v p (1 - x) := by
      rw [vddOptOutUtil_def, vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def,
        purchaseUtil1_def, purchaseUtil2_def, sub_sub_cancel, max_comm (v - p - (1 - x))]
    rw [hsym_in, hsym_out, vddOptIn_iff_left v p hc (by linarith) (by linarith)]
    split_ifs with hh
    · simp only [Set.mem_Icc]; exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith⟩
    · simp only [Set.mem_empty_iff_false, iff_false]; linarith

/-- Seller 1's anonymous demand on `[0, 1] \ [d, 1 - d]` (`0 ≤ d ≤ 1/2`) when charging `z` against
seller 2's uniform price `p₂`. -/
noncomputable def vddAnonDemand (v d z p₂ : ℝ) : ℝ :=
  min (ndcDemand1 v z p₂) d + max 0 (ndcDemand1 v z p₂ - (1 - d))

/-- Definitional equality for `vddAnonDemand`. -/
theorem vddAnonDemand_def (v d z p₂ : ℝ) : vddAnonDemand v d z p₂ =
    min (ndcDemand1 v z p₂) d + max 0 (ndcDemand1 v z p₂ - (1 - d)) := by rfl

/-- At `d = 1/2` (empty or singleton opt-in set), `vddAnonDemand` coincides with `ndcDemand1`. -/
theorem vddAnonDemand_half (v z p₂ : ℝ) :
    vddAnonDemand v (1 / 2) z p₂ = ndcDemand1 v z p₂ := by
  rw [vddAnonDemand_def]
  rcases le_or_gt (ndcDemand1 v z p₂) (1 / 2) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), add_zero]
  · rw [min_eq_right h.le, max_eq_right (by linarith)]; ring

/-- At `d = 0` (full opt-in `[0, 1]`), `vddAnonDemand` vanishes identically. -/
@[simp] theorem vddAnonDemand_zero (v z p₂ : ℝ) : vddAnonDemand v 0 z p₂ = 0 := by
  rw [vddAnonDemand_def, min_eq_right (ndcDemand1_nonneg v z p₂),
    max_eq_left (by linarith [ndcDemand1_le_one v z p₂]), add_zero]

/-- Upper bound `vddAnonDemand v d z p₂ ≤ ndcDemand1 v z p₂` for `d ≤ 1/2`. -/
theorem vddAnonDemand_le_ndcDemand1 {d : ℝ} (v z p₂ : ℝ) (hd1 : d ≤ 1 / 2) :
    vddAnonDemand v d z p₂ ≤ ndcDemand1 v z p₂ := by
  rw [vddAnonDemand_def]
  rcases le_or_gt (ndcDemand1 v z p₂) d with h1 | h1
  · rw [min_eq_left h1, max_eq_left (by linarith), add_zero]
  · rw [min_eq_right h1.le]
    rcases le_or_gt (ndcDemand1 v z p₂) (1 - d) with h2 | h2
    · rw [max_eq_left (by linarith), add_zero]; exact h1.le
    · rw [max_eq_right (by linarith)]; linarith

/-- Lebesgue measure of seller 1's anonymous buyer set `ndcBuyerSet1 v z p₂ \ Ω` on `[0, 1]`
equals `vddAnonDemand v (min xHat (1 / 2)) z p₂` for `0 ≤ xHat`. -/
theorem vddAnonDemand_eq_volume {xHat : ℝ} (hx0 : 0 ≤ xHat) (v z p₂ : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)
      (ndcBuyerSet1 v z p₂ \
        (if xHat ≤ 1 / 2 then Set.Icc xHat (1 - xHat) else ∅))).toReal =
      vddAnonDemand v (min xHat (1 / 2)) z p₂ := by
  split_ifs with hh
  · rw [min_eq_left hh, vddAnonDemand_def]
    set y : ℝ := ndcDemand1 v z p₂ with hy_def
    have hy0 : 0 ≤ y := ndcDemand1_nonneg v z p₂
    have hy1 : y ≤ 1 := ndcDemand1_le_one v z p₂
    let S : Set ℝ := ndcBuyerSet1 v z p₂ \ Set.Icc xHat (1 - xHat)
    have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ ((mem_ndcBuyerSet1_iff v z p₂ x).1 hx.1).1
    have hS_inter : S ∩ Set.Icc (0 : ℝ) 1 = S := Set.inter_eq_left.mpr hS_sub
    have hbuy : ∀ t ∈ Set.Ico (0 : ℝ) y, t ∈ ndcBuyerSet1 v z p₂ := by
      intro t ⟨ht0, hty⟩
      have hty' : t < min 1 (min (v - z) ((1 + p₂ - z) / 2)) := by
        rw [hy_def, ndcDemand1_def] at hty
        rcases le_total (min 1 (min (v - z) ((1 + p₂ - z) / 2))) 0 with hm | hm
        · rw [max_eq_left hm] at hty; linarith
        · rwa [max_eq_right hm] at hty
      have ht_m := lt_of_lt_of_le hty' (min_le_right _ _)
      exact (mem_ndcBuyerSet1_iff v z p₂ t).2 ⟨⟨ht0, (lt_of_lt_of_le hty hy1).le⟩, by
        rw [purchaseUtil1_def]; linarith [min_le_left (v - z) ((1 + p₂ - z) / 2)], Or.inl (by
        rw [purchaseUtil1_def, purchaseUtil2_def]
        linarith [min_le_right (v - z) ((1 + p₂ - z) / 2)])⟩
    have hlo_sub : Set.Ico 0 (min y xHat) ∪ Set.Ioo (1 - xHat) (max (1 - xHat) y) ⊆ S := by
      rintro x (⟨h0, hlt⟩ | ⟨hgt, hlt⟩)
      · exact ⟨hbuy x ⟨h0, lt_of_lt_of_le hlt (min_le_left _ _)⟩,
          fun hmem ↦ by linarith [hmem.1, min_le_right y xHat]⟩
      · have hlty : x < y := by
          rcases le_or_gt y (1 - xHat) with hle | hlt'
          · rw [max_eq_left hle] at hlt; linarith
          · rwa [max_eq_right hlt'.le] at hlt
        exact ⟨hbuy x ⟨by linarith, hlty⟩, fun hmem ↦ by linarith [hmem.2]⟩
    have hhi_sub : S ⊆ Set.Icc 0 (min y xHat) ∪ Set.Icc (1 - xHat) (max (1 - xHat) y) := by
      intro x ⟨hbx, hnot⟩
      rcases (mem_ndcBuyerSet1_iff v z p₂ x).1 hbx with ⟨⟨h0, h1⟩, hpu1, htie⟩
      have hxy : x ≤ y := by
        rw [hy_def, ndcDemand1_def]
        refine le_trans (le_min h1 (le_min ?_ ?_)) (le_max_right 0 _)
        · rw [purchaseUtil1_def] at hpu1; linarith
        · rw [purchaseUtil1_def, purchaseUtil2_def] at htie
          rcases htie with hlt | ⟨heq, _⟩ <;> linarith
      rcases lt_or_ge x xHat with hlt | hge
      · exact Or.inl ⟨h0, le_min hxy hlt.le⟩
      · exact Or.inr ⟨(lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩).le, le_trans hxy (le_max_right _ _)⟩
    have hdisj_lo : Disjoint (Set.Ico 0 (min y xHat)) (Set.Ioo (1 - xHat) (max (1 - xHat) y)) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, min_le_right y xHat, ht2.1]
    have hmax_sub : max (1 - xHat) y - (1 - xHat) = max 0 (y - (1 - xHat)) := by
      rcases le_or_gt y (1 - xHat) with h | h
      · rw [max_eq_left h, max_eq_left (by linarith), sub_self]
      · rw [max_eq_right h.le, max_eq_right (by linarith)]
    have hv_lo : volume (Set.Ico 0 (min y xHat) ∪ Set.Ioo (1 - xHat) (max (1 - xHat) y)) =
        ENNReal.ofReal (min y xHat + max 0 (y - (1 - xHat))) := by
      rw [measure_union hdisj_lo measurableSet_Ioo, Real.volume_Ico, Real.volume_Ioo, sub_zero,
        hmax_sub, ENNReal.ofReal_add (le_min hy0 hx0) (le_max_left 0 _)]
    have hv_hi : volume (Set.Icc 0 (min y xHat) ∪ Set.Icc (1 - xHat) (max (1 - xHat) y)) ≤
        ENNReal.ofReal (min y xHat + max 0 (y - (1 - xHat))) := by
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Icc, Real.volume_Icc, sub_zero, hmax_sub,
        ENNReal.ofReal_add (le_min hy0 hx0) (le_max_left 0 _)]
    have hvol : volume.restrict (Set.Icc (0 : ℝ) 1) S =
        ENNReal.ofReal (min y xHat + max 0 (y - (1 - xHat))) := by
      rw [Measure.restrict_apply' measurableSet_Icc, hS_inter]
      exact le_antisymm ((measure_mono hhi_sub).trans hv_hi)
        (hv_lo.symm.trans_le (measure_mono hlo_sub))
    rw [hvol, ENNReal.toReal_ofReal (add_nonneg (le_min hy0 hx0) (le_max_left 0 _))]
  · rw [Set.sdiff_empty, min_eq_right (not_le.mp hh).le, vddAnonDemand_half, ndcDemand1_eq_volume]

/-- Seller 1's anonymous sales revenue holding opt-in boundary `d` fixed. -/
noncomputable def vddStage3AnonRev1 (v d z p₂ : ℝ) : ℝ := z * vddAnonDemand v d z p₂

/-- Definitional equality for `vddStage3AnonRev1`. -/
theorem vddStage3AnonRev1_def (v d z p₂ : ℝ) :
    vddStage3AnonRev1 v d z p₂ = z * vddAnonDemand v d z p₂ := by rfl

/-- Seller 2's symmetric anonymous sales revenue holding opt-in boundary `d` fixed. -/
noncomputable def vddStage3AnonRev2 (v d p₁ z : ℝ) : ℝ := z * vddAnonDemand v d z p₁

/-- Definitional equality for `vddStage3AnonRev2`. -/
theorem vddStage3AnonRev2_def (v d p₁ z : ℝ) :
    vddStage3AnonRev2 v d p₁ z = z * vddAnonDemand v d z p₁ := by rfl

/-- Symmetry between seller 2's and seller 1's Stage-3 anonymous revenue functions. -/
theorem vddStage3AnonRev2_eq_rev1 (v d p₁ z : ℝ) :
    vddStage3AnonRev2 v d p₁ z = vddStage3AnonRev1 v d z p₁ := by
  rw [vddStage3AnonRev2_def, vddStage3AnonRev1_def]

/-- Symmetric pure-strategy rational-expectations equilibrium predicate for the bilateral VDD
pricing subgame: rational-expectations consistency on `Ω` together with Nash optimality of `(p, p)`
in anonymous uniform prices holding `Ω` fixed. -/
def IsVDDPPSymmetricREE (v c : ℝ) (Ω : Set ℝ) (p : ℝ) : Prop :=
  Ω = vddAnticipatedOptInSet v c p ∧
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
      (fun i q ↦ if i = 0 then vddStage3AnonRev1 v (min (vddXHat v c p) (1 / 2)) (q 0) (q 1)
        else vddStage3AnonRev2 v (min (vddXHat v c p) (1 / 2)) (q 0) (q 1)) ![p, p]

/-- Definitional equality for `IsVDDPPSymmetricREE`. -/
theorem isVDDPPSymmetricREE_def (v c : ℝ) (Ω : Set ℝ) (p : ℝ) :
    IsVDDPPSymmetricREE v c Ω p = (Ω = vddAnticipatedOptInSet v c p ∧
      GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
        (fun i q ↦ if i = 0 then vddStage3AnonRev1 v (min (vddXHat v c p) (1 / 2)) (q 0) (q 1)
          else vddStage3AnonRev2 v (min (vddXHat v c p) (1 / 2)) (q 0) (q 1)) ![p, p]) := by rfl

/-- Best-response characterization of `IsVDDPPSymmetricREE`. -/
theorem isVDDPPSymmetricREE_iff (v c : ℝ) (Ω : Set ℝ) (p : ℝ) :
    IsVDDPPSymmetricREE v c Ω p ↔ Ω = vddAnticipatedOptInSet v c p ∧ 0 ≤ p ∧
      ∀ z : ℝ, 0 ≤ z → vddStage3AnonRev1 v (min (vddXHat v c p) (1 / 2)) z p ≤
        vddStage3AnonRev1 v (min (vddXHat v c p) (1 / 2)) p p := by
  rw [isVDDPPSymmetricREE_def, GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Set.mem_Ici, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ↓reduceIte, Fin.one_eq_zero_iff,
    Function.update_self, vddStage3AnonRev2_eq_rev1]
  constructor
  · rintro ⟨hΩ, ⟨hp0, _⟩, h1, _⟩
    exact ⟨hΩ, hp0, fun z hz ↦ by simpa using h1 z hz⟩
  · rintro ⟨hΩ, hp0, hbr⟩
    refine ⟨hΩ, ⟨hp0, hp0⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩ <;> simpa using hbr z hz

/-- Parameter region where the selected bilateral VDD equilibrium induces zero-measure (empty or
midpoint singleton) disclosure and NDC uniform prices. -/
def inVDDPPRegionA (v c : ℝ) : Prop :=
  v ≤ 1 / 2 ∨ (1 / 2 < v ∧ min (v - 1 / 2) 1 ≤ c ∧ ¬ inRegionP3 v c)

/-- Definitional characterization of `inVDDPPRegionA`. -/
theorem inVDDPPRegionA_iff (v c : ℝ) : inVDDPPRegionA v c ↔
    v ≤ 1 / 2 ∨ (1 / 2 < v ∧ min (v - 1 / 2) 1 ≤ c ∧ ¬ inRegionP3 v c) := by rfl

/-- Parameter region where the selected bilateral VDD equilibrium induces positive-measure interval
disclosure. -/
def inVDDPPRegionB (v c : ℝ) : Prop := (1 / 2 < v ∧ c < min (v - 1 / 2) 1) ∨ inRegionP3 v c

/-- Definitional characterization of `inVDDPPRegionB`. -/
theorem inVDDPPRegionB_iff (v c : ℝ) :
    inVDDPPRegionB v c ↔ (1 / 2 < v ∧ c < min (v - 1 / 2) 1) ∨ inRegionP3 v c := by rfl

/-- Region B is the exact complement of Region A. -/
theorem inVDDPPRegionB_iff_not_regionA (v c : ℝ) :
    inVDDPPRegionB v c ↔ ¬ inVDDPPRegionA v c := by
  rw [inVDDPPRegionB_iff, inVDDPPRegionA_iff]
  constructor
  · rintro (⟨hv, hc⟩ | hp3)
    · rintro (hvle | ⟨_, hcle, _⟩) <;> linarith
    · have hb := inRegionP3_bounds hp3
      rintro (hvle | ⟨_, _, hnp3⟩)
      · linarith [hb.1]
      · exact hnp3 hp3
  · intro hna
    rcases le_or_gt v (1 / 2) with hv | hv
    · exact False.elim (hna (Or.inl hv))
    · rcases lt_or_ge c (min (v - 1 / 2) 1) with hc | hc
      · exact Or.inl ⟨hv, hc⟩
      · by_cases hp3 : inRegionP3 v c
        · exact Or.inr hp3
        · exact False.elim (hna (Or.inr ⟨hv, hc, hp3⟩))

/-- Exhaustiveness of `inVDDPPRegionA` and `inVDDPPRegionB`. -/
theorem inVDDPPRegionA_or_regionB (v c : ℝ) : inVDDPPRegionA v c ∨ inVDDPPRegionB v c := by
  rw [inVDDPPRegionB_iff_not_regionA]; exact em _

/-- Mutual exclusivity of `inVDDPPRegionA` and `inVDDPPRegionB`. -/
theorem not_inVDDPPRegionA_and_regionB (v c : ℝ) :
    ¬ (inVDDPPRegionA v c ∧ inVDDPPRegionB v c) := by
  rw [inVDDPPRegionB_iff_not_regionA]; tauto

end VDDDemandAndREE

end Papers.arxiv_2610_22864

end
