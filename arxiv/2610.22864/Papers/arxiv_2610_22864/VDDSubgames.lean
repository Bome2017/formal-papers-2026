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

public import Papers.arxiv_2610_22864.VDDRegionsAndDemand

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voluntary Data Disclosure Pricing Subgame Equilibria

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
selected symmetric pure-strategy rational-expectations equilibrium in the bilateral (`PP`)
Voluntary Data Disclosure (VDD) pricing subgame, alternative `PP` equilibria and their revenue and
welfare bounds, and unilateral (`PN` and `NP`) pricing subgames from Hexiao Liu, Lijian Lu, and
Mingzheng Wang, *The Source of Data Value: Consumer Disclosure, Access Design, and Platform
Monetization* (`arXiv:2610.22864v1`).

## Main declarations

- `Papers.arxiv_2610_22864.omegaPPV`, `Papers.arxiv_2610_22864.pPPVUniform`,
  `Papers.arxiv_2610_22864.pPPV1`, `Papers.arxiv_2610_22864.pPPV2`,
  `Papers.arxiv_2610_22864.rPPV`, `Papers.arxiv_2610_22864.coveragePPV`,
  `Papers.arxiv_2610_22864.csPPV`, `Papers.arxiv_2610_22864.swPPV`,
  `Papers.arxiv_2610_22864.inVDDProvisionRegion_iff_nonempty_and_le`,
  `Papers.arxiv_2610_22864.lemma_vdd_pp_subgame`: selected bilateral `PP` equilibrium.
- `Papers.arxiv_2610_22864.remark_vdd_pp_alternatives`,
  `Papers.arxiv_2610_22864.lemma_vdd_pn_subgame`: alternative `PP` equilibria and unilateral
  `PN`/`NP` nondisclosure equilibria.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 3.3 & Appendix EC.3 (`main.tex:1593-1598`, `main.tex:2006-2019`):
  `inVDDProvisionRegion_iff_nonempty_and_le`, `swPPV_closed_forms`.
- Appendix EC.1.2 & Appendix EC.4 (`main.tex:1911-1931`):
  `omegaPPV`, `pPPVUniform`, `pPPV1`, `pPPV2`, `rPPV`, `coveragePPV`, `csPPV`, `swPPV`,
  `lemma_vdd_pp_subgame`.
- Appendix EC.1.2 & Appendix EC.4 (`main.tex:1934-1948`):
  `remark_vdd_pp_alternatives`.
- Appendix EC.1.2 & Appendix EC.4 (`main.tex:1950-1956`):
  `vddUnilateralOptOutUtil`, `vddPNOptInUtil`, `vddNPOptInUtil`, `omegaPNV`, `omegaNPV`, `rPNV1`,
  `rPNV2`, `rNPV1`, `rNPV2`, `lemma_vdd_pn_subgame`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

open MeasureTheory

section VDDPPSubgame

/-- Selected equilibrium opt-in set in the bilateral VDD subgame. -/
noncomputable def omegaPPV (v c : ℝ) : Set ℝ :=
  by classical exact
    if inVDDPPRegionA v c then
      if 1 / 2 < v ∧ c = min (v - 1 / 2) 1 then {1 / 2} else ∅
    else Set.Icc (max 0 (1 - v + c)) (min 1 (v - c))

/-- Selected `omegaPPV` in Region A. -/
theorem omegaPPV_of_regionA {v c : ℝ} (hA : inVDDPPRegionA v c) :
    omegaPPV v c = if 1 / 2 < v ∧ c = min (v - 1 / 2) 1 then {1 / 2} else ∅ := by
  classical simp only [omegaPPV, hA, ↓reduceIte]

/-- Selected `omegaPPV` outside Region A. -/
theorem omegaPPV_of_not_regionA {v c : ℝ} (hA : ¬ inVDDPPRegionA v c) :
    omegaPPV v c = Set.Icc (max 0 (1 - v + c)) (min 1 (v - c)) := by
  classical simp only [omegaPPV, hA, ↓reduceIte]

/-- Selected equilibrium uniform price in the bilateral VDD subgame (`1 + c` representative price
under full disclosure). -/
noncomputable def pPPVUniform (v c : ℝ) : ℝ :=
  by classical exact
    if inVDDPPRegionA v c then pNDC v
    else if v - c < 1 then max (v / 2) (2 * v - c - 1)
    else 1 + c

/-- Selected `pPPVUniform` in Region A. -/
theorem pPPVUniform_of_regionA {v c : ℝ} (hA : inVDDPPRegionA v c) :
    pPPVUniform v c = pNDC v := by
  classical simp only [pPPVUniform, hA, ↓reduceIte]

/-- Selected `pPPVUniform` outside Region A. -/
theorem pPPVUniform_of_not_regionA {v c : ℝ} (hA : ¬ inVDDPPRegionA v c) :
    pPPVUniform v c = if v - c < 1 then max (v / 2) (2 * v - c - 1) else 1 + c := by
  classical simp only [pPPVUniform, hA, ↓reduceIte]

/-- Seller 1's equilibrium personalized price `max (1 - 2x) 0` on opt-in consumers. -/
def pPPV1 (x : ℝ) : ℝ := max (1 - 2 * x) 0

/-- Definitional equality for `pPPV1`. -/
theorem pPPV1_def (x : ℝ) : pPPV1 x = max (1 - 2 * x) 0 := by rfl

/-- Midpoint personalized price `pPPV1 (1/2) = 0`. -/
theorem pPPV1_half : pPPV1 (1 / 2) = 0 := by rw [pPPV1_def]; norm_num

/-- Seller 2's equilibrium personalized price `max (2x - 1) 0` on opt-in consumers. -/
def pPPV2 (x : ℝ) : ℝ := max (2 * x - 1) 0

/-- Definitional equality for `pPPV2`. -/
theorem pPPV2_def (x : ℝ) : pPPV2 x = max (2 * x - 1) 0 := by rfl

/-- Midpoint personalized price `pPPV2 (1/2) = 0`. -/
theorem pPPV2_half : pPPV2 (1 / 2) = 0 := by rw [pPPV2_def]; norm_num

/-- Selected per-seller gross sales revenue in the bilateral VDD subgame. -/
noncomputable def rPPV (v c : ℝ) : ℝ :=
  by classical exact
    if inVDDPPRegionA v c then rNDC v
    else if 3 * v / 2 - 1 ≤ c then v ^ 2 / 4 + (v - c - 1 / 2) ^ 2
    else 1 / 4 + (v - 1) * max 0 (1 - v + c)

/-- Selected `rPPV` in Region A. -/
theorem rPPV_of_regionA {v c : ℝ} (hA : inVDDPPRegionA v c) :
    rPPV v c = rNDC v := by
  classical simp only [rPPV, hA, ↓reduceIte]

/-- Selected `rPPV` outside Region A. -/
theorem rPPV_of_not_regionA {v c : ℝ} (hA : ¬ inVDDPPRegionA v c) :
    rPPV v c = if 3 * v / 2 - 1 ≤ c then v ^ 2 / 4 + (v - c - 1 / 2) ^ 2
      else 1 / 4 + (v - 1) * max 0 (1 - v + c) := by
  classical simp only [rPPV, hA, ↓reduceIte]

/-- Selected total market coverage in the bilateral VDD subgame. -/
noncomputable def coveragePPV (v c : ℝ) : ℝ :=
  by classical exact
    if inVDDPPRegionA v c then coverageNDC v else min 1 (v + max 0 (2 * v - 2 * c - 1))

/-- Selected `coveragePPV` in Region A. -/
theorem coveragePPV_of_regionA {v c : ℝ} (hA : inVDDPPRegionA v c) :
    coveragePPV v c = coverageNDC v := by
  classical simp only [coveragePPV, hA, ↓reduceIte]

/-- Selected `coveragePPV` outside Region A. -/
theorem coveragePPV_of_not_regionA {v c : ℝ} (hA : ¬ inVDDPPRegionA v c) :
    coveragePPV v c = min 1 (v + max 0 (2 * v - 2 * c - 1)) := by
  classical simp only [coveragePPV, hA, ↓reduceIte]

/-- Selected aggregate consumer surplus in the bilateral VDD subgame. -/
noncomputable def csPPV (v c : ℝ) : ℝ :=
  by classical exact
    if inVDDPPRegionA v c then csNDC v
    else if 3 * v / 2 - 1 ≤ c then (v ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4
    else if v - c < 1 then (4 * (1 - v + c) ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4
    else v - c - 3 / 4

/-- Selected `csPPV` in Region A. -/
theorem csPPV_of_regionA {v c : ℝ} (hA : inVDDPPRegionA v c) :
    csPPV v c = csNDC v := by
  classical simp only [csPPV, hA, ↓reduceIte]

/-- Selected `csPPV` outside Region A. -/
theorem csPPV_of_not_regionA {v c : ℝ} (hA : ¬ inVDDPPRegionA v c) :
    csPPV v c = if 3 * v / 2 - 1 ≤ c then (v ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4
      else if v - c < 1 then (4 * (1 - v + c) ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4
      else v - c - 3 / 4 := by
  classical simp only [csPPV, hA, ↓reduceIte]

/-- Selected social welfare `csPPV v c + 2 * rPPV v c` in the bilateral VDD subgame. -/
noncomputable def swPPV (v c : ℝ) : ℝ := csPPV v c + 2 * rPPV v c

/-- Definitional equality for `swPPV`. -/
theorem swPPV_def (v c : ℝ) : swPPV v c = csPPV v c + 2 * rPPV v c := by rfl

/-- Pointwise equilibrium consumer utility in the selected bilateral VDD subgame. -/
noncomputable def consumerUtilPPV (v c x : ℝ) : ℝ :=
  by classical exact
    if x ∈ omegaPPV v c then vddOptInUtil v c x else vddOptOutUtil v (pPPVUniform v c) x

/-- Pointwise `consumerUtilPPV` on `omegaPPV`. -/
theorem consumerUtilPPV_of_mem {v c x : ℝ} (hx : x ∈ omegaPPV v c) :
    consumerUtilPPV v c x = vddOptInUtil v c x := by
  classical simp only [consumerUtilPPV, hx, ↓reduceIte]

/-- Pointwise `consumerUtilPPV` outside `omegaPPV`. -/
theorem consumerUtilPPV_of_not_mem {v c x : ℝ} (hx : x ∉ omegaPPV v c) :
    consumerUtilPPV v c x = vddOptOutUtil v (pPPVUniform v c) x := by
  classical simp only [consumerUtilPPV, hx, ↓reduceIte]

/-- Any symmetric uniform price `p ≥ 1 + c` supports a full-disclosure equilibrium when `0 < c` and
`c ≤ v - 1`. -/
theorem isVDDPPSymmetricREE_fullDisclosure {c p : ℝ} (v : ℝ) (hc : 0 < c) (hcv : c ≤ v - 1)
    (hp : 1 + c ≤ p) : IsVDDPPSymmetricREE v c (Set.Icc 0 1) p := by
  have hxhat : vddXHat v c p = 0 := by
    rw [vddXHat_def]; exact max_eq_left (max_le (by linarith) (by linarith))
  rw [isVDDPPSymmetricREE_iff, vddAnticipatedOptInSet_def, hxhat]
  refine ⟨by norm_num, by linarith, fun z _ ↦ ?_⟩
  rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), vddStage3AnonRev1_def, vddStage3AnonRev1_def,
    vddAnonDemand_zero, vddAnonDemand_zero, mul_zero, mul_zero]

private lemma ndcDemand1_self_eq {v p : ℝ} (hv0 : 0 ≤ v - p) (hvh : v - p ≤ 1 / 2) :
    ndcDemand1 v p p = v - p := by
  rw [ndcDemand1_def, show (1 + p - p) / 2 = (1 / 2 : ℝ) by ring]
  have h1 : min (v - p) (1 / 2) = v - p := min_eq_left hvh
  rw [h1, min_eq_right (by linarith), max_eq_right hv0]

private lemma isVDDPPSymmetricREE_interior {v c : ℝ} (hc : 0 < c)
    (hx0 : 0 < 1 - v + c) (hx1 : 1 - v + c < 1 / 2)
    (hcross : 1 < v - (1 - v + c) →
      (1 - v + c ≤ 1 / 4 ∧ v - 2 ≤ 1 - v + c) ∨
        17 * (1 - v + c) ^ 2 - 2 * (v + 3) * (1 - v + c) + (v - 1) ^ 2 ≤ 0) :
    IsVDDPPSymmetricREE v c (Set.Icc (1 - v + c) (v - c)) (max (v / 2) (2 * v - c - 1)) := by
  set a : ℝ := 1 - v + c with ha_def
  set p : ℝ := max (v / 2) (2 * v - c - 1) with hp_def
  have hv_pos : 0 < v := by linarith
  have hp_eq : p = max (v / 2) (v - a) := by rw [hp_def, ha_def]; congr 1; ring
  have hxhat : vddXHat v c p = a := by
    rw [vddXHat_def, ← ha_def]
    have hmid : (1 + c - p) / 2 ≤ a := by
      rcases le_or_gt (v / 2) (v - a) with hva | hva
      · have hpv : p = v - a := by rw [hp_eq, max_eq_right hva]
        rw [hpv, ha_def]; linarith
      · have hpv : p = v / 2 := by rw [hp_eq, max_eq_left hva.le]
        rw [hpv]; rw [ha_def] at hva ⊢; linarith
    rw [max_eq_left hmid, max_eq_right hx0.le]
  rw [isVDDPPSymmetricREE_iff]
  refine ⟨?_, le_trans (by linarith : 0 ≤ v / 2) (by rw [hp_def]; exact le_max_left _ _), ?_⟩
  · rw [vddAnticipatedOptInSet_def, hxhat, ite_eq_left_iff.mpr fun h ↦ absurd hx1.le h]
    congr 1; rw [ha_def]; ring
  · rw [hxhat, min_eq_left hx1.le]
    intro z hz
    rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def]
    rcases le_or_gt (v - a) (v / 2) with hva | hva
    · have hpv : p = v / 2 := by rw [hp_eq, max_eq_left hva]
      have hv_lt1 : v < 1 := by linarith
      have hd_eq : vddAnonDemand v a p p = v / 2 := by
        rw [vddAnonDemand_def, hpv, ndcDemand1_self_eq (by linarith) (by linarith),
          show v - v / 2 = v / 2 by ring, min_eq_left (by linarith),
          max_eq_left (by linarith), add_zero]
      rw [hd_eq, hpv]
      rcases le_or_gt (v - z) 0 with hvz | hvz
      · have hy0 : ndcDemand1 v z (v / 2) = 0 := by
          rw [ndcDemand1_def]
          exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hvz))
        rw [vddAnonDemand_def, hy0, min_eq_left hx0.le,
          max_eq_left (by linarith), add_zero, mul_zero]
        positivity
      · have hy_le : ndcDemand1 v z (v / 2) ≤ v - z := by
          rw [ndcDemand1_def]
          exact max_le hvz.le ((min_le_right _ _).trans (min_le_left _ _))
        have hA_le : vddAnonDemand v a z (v / 2) ≤ v - z :=
          (vddAnonDemand_le_ndcDemand1 v z (v / 2) hx1.le).trans hy_le
        nlinarith [mul_le_mul_of_nonneg_left hA_le hz, sq_nonneg (z - v / 2)]
    · have hpv : p = v - a := by rw [hp_eq, max_eq_right hva.le]
      have hd_eq : vddAnonDemand v a p p = a := by
        rw [vddAnonDemand_def, hpv, ndcDemand1_self_eq (by linarith) (by linarith),
          show v - (v - a) = a by ring, min_self, max_eq_left (by linarith), add_zero]
      rw [hd_eq, hpv]
      set y : ℝ := ndcDemand1 v z (v - a) with hy_def
      have hy0 : 0 ≤ y := ndcDemand1_nonneg v z (v - a)
      have hy1 : y ≤ 1 := ndcDemand1_le_one v z (v - a)
      rcases le_or_gt y (1 - a) with hya | hya
      · rcases le_or_gt (v - z) 0 with hvz | hvz
        · have hy_z : y = 0 := by
            rw [hy_def, ndcDemand1_def]
            exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hvz))
          rw [vddAnonDemand_def, ← hy_def, hy_z, min_eq_left hx0.le,
            max_eq_left (by linarith), add_zero, mul_zero]
          nlinarith
        · have hy_vz : y ≤ v - z := by
            rw [hy_def, ndcDemand1_def]
            exact max_le hvz.le ((min_le_right _ _).trans (min_le_left _ _))
          rw [vddAnonDemand_def, ← hy_def, max_eq_left (by linarith), add_zero]
          let q : ℝ := min y a
          have hq0 : 0 ≤ q := le_min hy0 hx0.le
          have hqa : q ≤ a := min_le_right y a
          have hqy : q ≤ y := min_le_left y a
          nlinarith [mul_le_mul_of_nonneg_right (by linarith : z ≤ v - q) hq0,
            mul_nonneg (sub_nonneg.mpr hqa) (by linarith : 0 ≤ v - a - q)]
      · have hy_pos : 0 < y := by linarith
        have hy_mid : y ≤ (1 + (v - a) - z) / 2 := by
          rw [hy_def, ndcDemand1_def] at hy_pos ⊢
          have hm : 0 < min 1 (min (v - z) ((1 + (v - a) - z) / 2)) := by
            by_contra hle; rw [max_eq_left (not_lt.mp hle)] at hy_pos; linarith
          rw [max_eq_right hm.le]
          exact (min_le_right _ _).trans (min_le_right _ _)
        rw [vddAnonDemand_def, ← hy_def, min_eq_right (by linarith), max_eq_right (by linarith)]
        let q : ℝ := a + (y - (1 - a))
        have hq_lo : a < q := by dsimp [q]; linarith
        have hq_hi : q ≤ 2 * a := by dsimp [q]; linarith
        have hz_ub : z ≤ (v - a) + 4 * a - 1 - 2 * q := by dsimp [q]; linarith
        have hmul : z * q ≤ ((v - a) + 4 * a - 1 - 2 * q) * q :=
          mul_le_mul_of_nonneg_right hz_ub (by linarith)
        rcases le_or_gt (v - a) 1 with hp1 | hp1
        · have hid : (v - a) * a - ((v - a) + 4 * a - 1 - 2 * q) * q =
              (1 - 2 * a) * a + (q - a) * (1 - (v - a) + 2 * (q - a)) := by ring
          nlinarith [mul_nonneg (by linarith : 0 ≤ q - a)
            (by linarith : 0 ≤ 1 - (v - a) + 2 * (q - a))]
        · rcases hcross hp1 with ⟨ha4, hv2⟩ | hquad
          · rcases le_or_gt (4 * a) ((v - a) - 1) with h4a | h4a
            · have hid : (v - a) * a - ((v - a) + 4 * a - 1 - 2 * q) * q =
                  (2 - (v - a)) * a + (2 * a - q) * ((v - a) - 1 - 2 * q) := by ring
              nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * a - q)
                (by linarith : 0 ≤ (v - a) - 1 - 2 * q)]
            · have hsq_lt : ((v - a) - 1) ^ 2 ≤ 8 * a * (1 - 2 * a) := by
                have h1 : ((v - a) - 1) ^ 2 ≤ (4 * a) ^ 2 :=
                  pow_le_pow_left₀ (by linarith) h4a.le 2
                nlinarith
              have hid : 8 * ((v - a) * a - ((v - a) + 4 * a - 1 - 2 * q) * q) =
                  (8 * a * (1 - 2 * a) - ((v - a) - 1) ^ 2) +
                    (4 * q - ((v - a) + 4 * a - 1)) ^ 2 := by ring
              nlinarith [sq_nonneg (4 * q - ((v - a) + 4 * a - 1))]
          · have hid : 8 * ((v - a) * a - ((v - a) + 4 * a - 1 - 2 * q) * q) =
                -(17 * a ^ 2 - 2 * (v + 3) * a + (v - 1) ^ 2) +
                  (4 * q - ((v - a) + 4 * a - 1)) ^ 2 := by ring
            nlinarith [sq_nonneg (4 * q - ((v - a) + 4 * a - 1))]

private lemma min_sub_half_pNDC {v : ℝ} (hv : 1 / 2 < v) :
    min (v - 1 / 2) (pNDC v) = min (v - 1 / 2) 1 := by
  rcases lt_or_ge v 1 with h1 | h1
  · rw [pNDC_lt_one h1, min_eq_left (by linarith), min_eq_left (by linarith)]
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [pNDC_Ico h1 h2, min_self, min_eq_left (by linarith)]
    · rw [pNDC_ge h2]

private lemma vddXHat_regionA_ge_half {v c : ℝ} (hc : 0 < c) (hA : inVDDPPRegionA v c) :
    1 / 2 ≤ vddXHat v c (pNDC v) := by
  rw [vddXHat_def]
  rcases (inVDDPPRegionA_iff v c).1 hA with hv_le | ⟨hv_gt, hc_ge, _⟩
  · exact le_trans (by linarith : 1 / 2 ≤ 1 - v + c) ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← min_sub_half_pNDC hv_gt] at hc_ge
    rcases le_total (v - 1 / 2) (pNDC v) with hm | hm
    · rw [min_eq_left hm] at hc_ge
      exact le_trans (by linarith : 1 / 2 ≤ 1 - v + c)
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [min_eq_right hm] at hc_ge
      exact le_trans (by linarith : 1 / 2 ≤ (1 + c - pNDC v) / 2)
        ((le_max_right _ _).trans (le_max_right _ _))

/-- The selected pair `(omegaPPV v c, pPPVUniform v c)` is a symmetric pure-strategy
rational-expectations equilibrium across all `0 < v` and `0 < c`. -/
theorem isVDDPPSymmetricREE_selected {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    IsVDDPPSymmetricREE v c (omegaPPV v c) (pPPVUniform v c) := by
  by_cases hA : inVDDPPRegionA v c
  · rw [omegaPPV_of_regionA hA, pPPVUniform_of_regionA hA]
    have hx_ge := vddXHat_regionA_ge_half hc hA
    have hset : (if 1 / 2 < v ∧ c = min (v - 1 / 2) 1 then ({1 / 2} : Set ℝ) else ∅) =
        vddAnticipatedOptInSet v c (pNDC v) := by
      rw [vddAnticipatedOptInSet_def]
      by_cases hsing : 1 / 2 < v ∧ c = min (v - 1 / 2) 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsing h]
        rcases hsing with ⟨hv_gt, hceq⟩
        have hxeq : vddXHat v c (pNDC v) = 1 / 2 := by
          apply le_antisymm _ hx_ge
          rw [vddXHat_def]
          have hc1 : c ≤ v - 1 / 2 := hceq.trans_le (min_le_left _ _)
          have hc2 : c ≤ pNDC v := by
            rw [hceq, ← min_sub_half_pNDC hv_gt]; exact min_le_right _ _
          exact max_le (by norm_num) (max_le (by linarith) (by linarith))
        rw [hxeq, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          show 1 - (1 / 2 : ℝ) = 1 / 2 by ring, Set.Icc_self]
      · have hxgt : 1 / 2 < vddXHat v c (pNDC v) := by
          refine lt_of_le_of_ne hx_ge fun heq ↦ hsing ?_
          rcases (inVDDPPRegionA_iff v c).1 hA with hv_le | ⟨hv_gt, hc_ge, _⟩
          · exfalso; rw [vddXHat_def] at heq
            have : 1 - v + c ≤ 1 / 2 :=
              (le_max_left _ _).trans ((le_max_right _ _).trans heq.symm.le)
            linarith
          · refine ⟨hv_gt, le_antisymm ?_ hc_ge⟩
            rw [← min_sub_half_pNDC hv_gt]; rw [vddXHat_def] at heq
            have h1 : 1 - v + c ≤ 1 / 2 :=
              (le_max_left _ _).trans ((le_max_right _ _).trans heq.symm.le)
            have h2 : (1 + c - pNDC v) / 2 ≤ 1 / 2 :=
              (le_max_right _ _).trans ((le_max_right _ _).trans heq.symm.le)
            exact le_min (by linarith) (by linarith)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsing,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hxgt)]
    rw [isVDDPPSymmetricREE_iff, min_eq_right hx_ge]
    rcases (isNDCEquilibrium_symm_iff v (pNDC v)).1 (isNDCEquilibrium_pNDC hv) with ⟨hp0, hbr⟩
    refine ⟨hset, hp0, fun z hz ↦ ?_⟩
    rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, vddAnonDemand_half, vddAnonDemand_half,
      ← ndcRevenue1_def, ← ndcRevenue1_def]
    exact hbr z hz
  · have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff_not_regionA v c).2 hA
    rw [omegaPPV_of_not_regionA hA, pPPVUniform_of_not_regionA hA]
    rcases lt_or_ge (v - c) 1 with hvc | hvc
    · simp only [hvc, ↓reduceIte]
      have hx0 : 0 < 1 - v + c := by linarith
      rw [max_eq_right hx0.le, min_eq_right hvc.le]
      rcases (inVDDPPRegionB_iff v c).1 hB with ⟨_, hc_lt⟩ | hp3
      · have hc_sub : c < v - 1 / 2 := lt_of_lt_of_le hc_lt (min_le_left _ _)
        have hc_one : c < 1 := lt_of_lt_of_le hc_lt (min_le_right _ _)
        refine isVDDPPSymmetricREE_interior hc hx0 (by linarith) fun _ ↦ ?_
        rcases le_or_gt (1 - v + c) (1 / 4) with hx4 | hx4
        · exact Or.inl ⟨hx4, by linarith⟩
        · refine Or.inr ?_
          set a : ℝ := 1 - v + c
          have hca_pos : 0 ≤ c - 2 * a := by linarith
          have hca_lt : c - 2 * a ≤ 1 - 2 * a := by linarith
          have hsq1 : (c - 2 * a) ^ 2 ≤ (1 - 2 * a) ^ 2 := pow_le_pow_left₀ hca_pos hca_lt 2
          have hsq2 : (1 - 2 * a) ^ 2 ≤ 8 * a * (1 - 2 * a) := by
            nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * a) (by linarith : 0 ≤ 10 * a - 1)]
          have hid : 17 * a ^ 2 - 2 * (v + 3) * a + (v - 1) ^ 2 =
              (c - 2 * a) ^ 2 - 8 * a * (1 - 2 * a) := by dsimp [a]; ring
          linarith
      · have hb := inRegionP3_bounds hp3
        exact isVDDPPSymmetricREE_interior hc hx0 (by linarith [hb.2.2.2.2.1]) fun _ ↦ hb.2.2.2.2.2
    · simp only [not_lt.mpr hvc, ↓reduceIte]
      rw [max_eq_left (by linarith), min_eq_left hvc]
      exact isVDDPPSymmetricREE_fullDisclosure v hc (by linarith) le_rfl

private lemma vddSelectedD_regionB {v c : ℝ} (hB : inVDDPPRegionB v c) :
    min (vddXHat v c (pPPVUniform v c)) (1 / 2) = max 0 (1 - v + c) ∧
      max 0 (1 - v + c) < 1 / 2 := by
  have hA : ¬ inVDDPPRegionA v c := (inVDDPPRegionB_iff_not_regionA v c).1 hB
  have h1 : 1 - v + c < 1 / 2 := by
    rcases (inVDDPPRegionB_iff v c).1 hB with ⟨_, hc_lt⟩ | hp3
    · linarith [lt_of_lt_of_le hc_lt (min_le_left _ _)]
    · linarith [(inRegionP3_bounds hp3).2.2.2.2.1]
  have hm_lt : max 0 (1 - v + c) < 1 / 2 := max_lt (by norm_num) h1
  refine ⟨?_, hm_lt⟩
  rw [pPPVUniform_of_not_regionA hA]
  rcases lt_or_ge (v - c) 1 with hvc | hvc
  · simp only [hvc, ↓reduceIte]
    have hmid : (1 + c - max (v / 2) (2 * v - c - 1)) / 2 ≤ 1 - v + c := by
      rcases le_or_gt (v / 2) (2 * v - c - 1) with hv2 | hv2
      · rw [max_eq_right hv2]; linarith
      · rw [max_eq_left hv2.le]; linarith
    rw [vddXHat_def, max_eq_left hmid, min_eq_left hm_lt.le]
  · simp only [not_lt.mpr hvc, ↓reduceIte]
    have hxhat : vddXHat v c (1 + c) = 0 := by
      rw [vddXHat_def]; exact max_eq_left (max_le (by linarith) (by linarith))
    rw [hxhat, max_eq_left (by linarith : 1 - v + c ≤ 0), min_eq_left (by norm_num)]

/-- Per-seller gross revenue `rPPV v c` equals anonymous Stage-3 revenue plus the integral of
personalized prices on `[d, 1/2]` for `0 < v` and `0 < c`. -/
theorem rPPV_eq_subgame_revenue {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    let d := min (vddXHat v c (pPPVUniform v c)) (1 / 2)
    vddStage3AnonRev1 v d (pPPVUniform v c) (pPPVUniform v c) +
      (∫ x in d..(1 / 2), pPPV1 x) = rPPV v c := by
  intro d
  by_cases hA : inVDDPPRegionA v c
  · have hd : d = 1 / 2 := by
      dsimp [d]; rw [pPPVUniform_of_regionA hA]
      exact min_eq_right (vddXHat_regionA_ge_half hc hA)
    rw [hd, intervalIntegral.integral_same, add_zero, rPPV_of_regionA hA, pPPVUniform_of_regionA hA,
      vddStage3AnonRev1_def, vddAnonDemand_half, ← ndcRevenue1_def, ← rNDC_eq_ndcRevenue1 hv]
  · have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff_not_regionA v c).2 hA
    rcases vddSelectedD_regionB hB with ⟨hd_eq, hd_lt⟩
    have hd : d = max 0 (1 - v + c) := hd_eq
    have hint : (∫ x in d..(1 / 2), pPPV1 x) = (1 / 2 - d) ^ 2 := by
      have h := intervalIntegral_eq_affine_of_eqOn (f := pPPV1) d (1 / 2) (-2) 1
        (by rw [hd]; exact hd_lt.le) fun x ⟨_, hxb⟩ ↦ by
          rw [pPPV1_def, max_eq_left (by linarith)]; ring
      linarith
    rw [hint, rPPV_of_not_regionA hA, pPPVUniform_of_not_regionA hA]
    rcases lt_or_ge (v - c) 1 with hvc | hvc
    · simp only [hvc, ↓reduceIte]
      have ha0 : 0 ≤ 1 - v + c := by linarith
      have hda : d = 1 - v + c := by rw [hd, max_eq_right ha0]
      rw [hda]
      rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
      · simp only [hc3, ↓reduceIte]
        have hpv : max (v / 2) (2 * v - c - 1) = v / 2 := max_eq_left (by linarith)
        rw [hpv, vddStage3AnonRev1_def, vddAnonDemand_def,
          ndcDemand1_self_eq (by linarith) (by linarith), show v - v / 2 = v / 2 by ring,
          min_eq_left (by linarith), max_eq_left (by linarith), add_zero]; ring
      · simp only [not_le.mpr hc3, ↓reduceIte, max_eq_right ha0]
        have hpv : max (v / 2) (2 * v - c - 1) = 2 * v - c - 1 := max_eq_right (by linarith)
        have ha_lt : 1 - v + c < 1 / 2 := by linarith [hd_lt, max_eq_right ha0]
        rw [hpv, vddStage3AnonRev1_def, vddAnonDemand_def,
          ndcDemand1_self_eq (by linarith) (by linarith),
          show v - (2 * v - c - 1) = 1 - v + c by ring,
          min_self, max_eq_left (by linarith), add_zero]; ring
    · simp only [not_lt.mpr hvc, ↓reduceIte]
      have hc3 : ¬ (3 * v / 2 - 1 ≤ c) := by linarith
      have hda : d = 0 := by rw [hd, max_eq_left (by linarith)]
      simp only [hc3, ↓reduceIte, hda, max_eq_left (by linarith : 1 - v + c ≤ 0),
        vddStage3AnonRev1_def, vddAnonDemand_zero, mul_zero]; ring

/-- Total equilibrium market coverage `coveragePPV v c` equals total anonymous plus opt-in demand
and simplifies to `min 1 (v + max 0 (2v - 2c - 1))` for `0 < v` and `0 < c`. -/
theorem coveragePPV_eq_subgame_demand {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    let d := min (vddXHat v c (pPPVUniform v c)) (1 / 2)
    2 * vddAnonDemand v d (pPPVUniform v c) (pPPVUniform v c) + (1 - 2 * d) = coveragePPV v c ∧
      coveragePPV v c = min 1 (v + max 0 (2 * v - 2 * c - 1)) := by
  intro d
  by_cases hA : inVDDPPRegionA v c
  · have hd : d = 1 / 2 := by
      dsimp [d]; rw [pPPVUniform_of_regionA hA]
      exact min_eq_right (vddXHat_regionA_ge_half hc hA)
    rw [hd, coveragePPV_of_regionA hA, pPPVUniform_of_regionA hA, vddAnonDemand_half]
    have hsum := coverageNDC_eq_demand_sum hv
    rw [ndcDemand2_def] at hsum
    refine ⟨by linarith, ?_⟩
    rw [coverageNDC_def]
    rcases le_or_gt v 1 with hv1 | hv1
    · have hc_ge : v - 1 / 2 ≤ c := by
        rcases (inVDDPPRegionA_iff v c).1 hA with hv_le | ⟨_, hcm, _⟩
        · linarith
        · rwa [min_eq_left (by linarith)] at hcm
      rw [max_eq_left (by linarith), add_zero, min_comm]
    · rw [min_eq_right hv1.le, min_eq_left (by linarith [le_max_left 0 (2 * v - 2 * c - 1)])]
  · have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff_not_regionA v c).2 hA
    rcases vddSelectedD_regionB hB with ⟨hd_eq, hd_lt⟩
    have hd : d = max 0 (1 - v + c) := hd_eq
    rw [coveragePPV_of_not_regionA hA, pPPVUniform_of_not_regionA hA]
    refine ⟨?_, rfl⟩
    rcases lt_or_ge (v - c) 1 with hvc | hvc
    · simp only [hvc, ↓reduceIte]
      have ha0 : 0 ≤ 1 - v + c := by linarith
      have hda : d = 1 - v + c := by rw [hd, max_eq_right ha0]
      have ha_lt : 1 - v + c < 1 / 2 := by linarith [hd_lt, max_eq_right ha0]
      have hpos_m : 0 ≤ 2 * v - 2 * c - 1 := by linarith
      rw [hda, max_eq_right hpos_m]
      rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
      · have hpv : max (v / 2) (2 * v - c - 1) = v / 2 := max_eq_left (by linarith)
        rw [hpv, vddAnonDemand_def, ndcDemand1_self_eq (by linarith) (by linarith),
          show v - v / 2 = v / 2 by ring, min_eq_left (by linarith),
          max_eq_left (by linarith), add_zero, min_eq_right (by linarith)]; ring
      · have hpv : max (v / 2) (2 * v - c - 1) = 2 * v - c - 1 := max_eq_right (by linarith)
        rw [hpv, vddAnonDemand_def, ndcDemand1_self_eq (by linarith) (by linarith),
          show v - (2 * v - c - 1) = 1 - v + c by ring, min_self,
          max_eq_left (by linarith), add_zero, min_eq_left (by linarith)]; ring
    · simp only [not_lt.mpr hvc, ↓reduceIte]
      have hda : d = 0 := by rw [hd, max_eq_left (by linarith)]
      rw [hda, vddAnonDemand_zero, min_eq_left (by linarith [le_max_right 0 (2 * v - 2 * c - 1)])]
      ring

/-- Aggregate consumer surplus `csPPV v c` equals `∫ x in 0..1, consumerUtilPPV v c x` for `0 < v`
and `0 < c`. -/
theorem csPPV_eq_integral {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    (∫ x in (0 : ℝ)..1, consumerUtilPPV v c x) = csPPV v c := by
  have hree := ((isVDDPPSymmetricREE_iff v c _ _).1 (isVDDPPSymmetricREE_selected hv hc)).1
  let f : ℝ → ℝ := fun x ↦ max (vddOptInUtil v c x) (vddOptOutUtil v (pPPVUniform v c) x)
  have h01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le (by norm_num)
  have hf_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, consumerUtilPPV v c x = f x := by
    intro x hx
    have hiff := vddOptOutUtil_le_vddOptInUtil_iff v (pPPVUniform v c) hc hx
    by_cases hmem : x ∈ omegaPPV v c
    · rw [consumerUtilPPV_of_mem hmem]
      exact (max_eq_left (hiff.2 (hree ▸ hmem))).symm
    · rw [consumerUtilPPV_of_not_mem hmem]
      exact (max_eq_right (not_le.mp (mt hiff.1 (hree ▸ hmem))).le).symm
  rw [intervalIntegral.integral_congr fun x hx ↦ hf_eq x (h01 ▸ hx)]
  by_cases hA : inVDDPPRegionA v c
  · have hf_ndc : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = consumerUtilNDC v x := by
      intro x hx
      dsimp [f]
      rw [pPPVUniform_of_regionA hA]
      have hx_ge := vddXHat_regionA_ge_half hc hA
      have hle : vddOptInUtil v c x ≤ vddOptOutUtil v (pNDC v) x := by
        by_contra hgt; push Not at hgt
        have hmem := (vddOptOutUtil_le_vddOptInUtil_iff v (pNDC v) hc hx).1 hgt.le
        rw [vddAnticipatedOptInSet_def] at hmem
        split_ifs at hmem with hh
        · have hxeq : x = 1 / 2 := by
            rcases hmem with ⟨h1, h2⟩; linarith
          subst hxeq
          have hveq : vddXHat v c (pNDC v) = 1 / 2 := le_antisymm hh hx_ge
          rw [vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def] at hgt
          norm_num at hgt
          rw [vddXHat_def] at hveq
          have h1 : 1 - v + c ≤ 1 / 2 :=
            (le_max_left _ _).trans ((le_max_right _ _).trans hveq.le)
          have h2 : (1 + c - pNDC v) / 2 ≤ 1 / 2 :=
            (le_max_right _ _).trans ((le_max_right _ _).trans hveq.le)
          rcases (inVDDPPRegionA_iff v c).1 hA with hv_le | ⟨hv_gt, hc_ge, _⟩
          · linarith
          · rw [← min_sub_half_pNDC hv_gt] at hc_ge
            rcases le_total (v - 1 / 2) (pNDC v) with hm | hm
            · rw [min_eq_left hm] at hc_ge
              have hceq : c = v - 1 / 2 := le_antisymm (by linarith) hc_ge
              rw [hceq] at hgt; rcases hgt.1 with h | h <;> linarith
            · rw [min_eq_right hm] at hc_ge
              have hceq : c = pNDC v := le_antisymm (by linarith) hc_ge
              rw [hceq, max_eq_right (by linarith : 0 ≤ v - 1 / 2)] at hgt; linarith [hgt.2]
        · exact hmem
      rw [max_eq_right hle, vddOptOutUtil_def, consumerUtilNDC_def]
    rw [intervalIntegral.integral_congr fun x hx ↦ hf_ndc x (h01 ▸ hx), csNDC_eq_integral hv,
      csPPV_of_regionA hA]
  · have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff_not_regionA v c).2 hA
    have hf_cont : Continuous f := by
      dsimp [f]; simp only [vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def,
        purchaseUtil2_def]; fun_prop
    have hf_symm : ∀ x : ℝ, f (1 - x) = f x := by
      intro x; dsimp [f]
      rw [vddOptInUtil_def, vddOptInUtil_def, vddOptOutUtil_def, vddOptOutUtil_def,
        purchaseUtil1_def, purchaseUtil2_def, purchaseUtil1_def, purchaseUtil2_def,
        sub_sub_cancel, max_comm (1 - x) x, max_comm (v - pPPVUniform v c - (1 - x))]
    have hs : ∀ p q r : ℝ, (∫ x in p..r, f x) = (∫ x in p..q, f x) + ∫ x in q..r, f x :=
      fun p q r ↦ (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable p q) (hf_cont.intervalIntegrable q r)).symm
    have hsplit : (∫ x in (0 : ℝ)..1, f x) = 2 * ∫ x in (0 : ℝ)..(1 / 2), f x := by
      have h1 := hs 0 (1 / 2) 1
      have h2 : (∫ x in (1 / 2 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..(1 / 2), f x := by
        have hc_sub := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := 0) (b := 1 / 2)
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, sub_zero] at hc_sub
        rw [← hc_sub]; exact intervalIntegral.integral_congr fun x _ ↦ hf_symm x
      linarith
    rw [hsplit, csPPV_of_not_regionA hA]
    rcases vddSelectedD_regionB hB with ⟨_, hd_lt⟩
    rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
    · simp only [hc3, ↓reduceIte]
      have hvc : v - c < 1 := by linarith
      have hp : pPPVUniform v c = v / 2 := by
        rw [pPPVUniform_of_not_regionA hA]; simp only [hvc, ↓reduceIte]
        exact max_eq_left (by linarith)
      set a : ℝ := 1 - v + c
      have hva : v / 2 ≤ a := by dsimp [a]; linarith
      have ha_half : a ≤ 1 / 2 := le_trans (le_max_right 0 (1 - v + c)) hd_lt.le
      have hs1 := hs 0 a (1 / 2)
      have hs2 := hs 0 (v / 2) a
      have hi1 : (∫ x in (0 : ℝ)..(v / 2), f x) = v ^ 2 / 8 := by
        have h := intervalIntegral_eq_affine_of_eqOn (f := f) 0 (v / 2) (-1) (v / 2) (by linarith)
          fun x ⟨_, hxb⟩ ↦ by
            dsimp [f]; rw [hp, vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def,
              purchaseUtil2_def, max_eq_right (by linarith : x ≤ 1 - x),
              max_eq_left (by linarith : v - v / 2 - (1 - x) ≤ v - v / 2 - x),
              max_eq_right (by linarith : 0 ≤ v - v / 2 - x)]
            have hle_in : max 0 (v - (1 - x)) - c ≤ v - v / 2 - x := by
              rcases le_total 0 (v - (1 - x)) with h0 | h0
              · rw [max_eq_right h0]; dsimp [a] at hva; linarith
              · rw [max_eq_left h0]; linarith
            rw [max_eq_right hle_in]; ring
        linarith
      have hi2 : (∫ x in (v / 2)..a, f x) = 0 := by
        have h := intervalIntegral_eq_affine_of_eqOn (f := f) (v / 2) a 0 0 hva
          fun x ⟨hxa, hxb⟩ ↦ by
            dsimp [f]; rw [hp, vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def,
              purchaseUtil2_def, max_eq_right (by linarith : x ≤ 1 - x),
              max_eq_left (by linarith : v - v / 2 - (1 - x) ≤ v - v / 2 - x),
              max_eq_left (by linarith : v - v / 2 - x ≤ 0)]
            have hle_in : max 0 (v - (1 - x)) - c ≤ 0 := by
              rcases le_total 0 (v - (1 - x)) with h0 | h0
              · rw [max_eq_right h0]; dsimp [a] at hxb; linarith
              · rw [max_eq_left h0]; linarith
            rw [max_eq_right hle_in]; ring
        linarith
      have hi3 : (∫ x in a..(1 / 2), f x) = (2 * v - 2 * c - 1) ^ 2 / 8 := by
        have h := intervalIntegral_eq_affine_of_eqOn (f := f) a (1 / 2) 1 (-a) ha_half
          fun x ⟨hxa, hxb⟩ ↦ by
            dsimp [f]; rw [hp, vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def,
              purchaseUtil2_def, max_eq_right (by linarith : x ≤ 1 - x),
              max_eq_left (by linarith : v - v / 2 - (1 - x) ≤ v - v / 2 - x),
              max_eq_left (by linarith : v - v / 2 - x ≤ 0),
              max_eq_right (by dsimp [a] at hxa; linarith : 0 ≤ v - (1 - x)),
              max_eq_left (by dsimp [a] at hxa; linarith : 0 ≤ v - (1 - x) - c)]
            dsimp [a]; ring
        dsimp [a] at h; linarith
      rw [hs1, hs2, hi1, hi2, hi3]; ring
    · simp only [not_le.mpr hc3, ↓reduceIte]
      rcases lt_or_ge (v - c) 1 with hvc | hvc
      · simp only [hvc, ↓reduceIte]
        set a : ℝ := 1 - v + c
        have ha0 : 0 ≤ a := by dsimp [a]; linarith
        have ha_half : a ≤ 1 / 2 := le_trans (le_max_right 0 (1 - v + c)) hd_lt.le
        have hp : pPPVUniform v c = v - a := by
          rw [pPPVUniform_of_not_regionA hA]; simp only [hvc, ↓reduceIte]
          rw [max_eq_right (by linarith)]; dsimp [a]; ring
        have hs1 := hs 0 a (1 / 2)
        have hi1 : (∫ x in (0 : ℝ)..a, f x) = a ^ 2 / 2 := by
          have h := intervalIntegral_eq_affine_of_eqOn (f := f) 0 a (-1) a ha0
            fun x ⟨_, hxb⟩ ↦ by
              dsimp [f]; rw [hp, vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def,
                purchaseUtil2_def, max_eq_right (by linarith : x ≤ 1 - x),
                max_eq_left (by linarith : v - (v - a) - (1 - x) ≤ v - (v - a) - x),
                max_eq_right (by linarith : 0 ≤ v - (v - a) - x)]
              have hle_in : max 0 (v - (1 - x)) - c ≤ v - (v - a) - x := by
                rcases le_total 0 (v - (1 - x)) with h0 | h0
                · rw [max_eq_right h0]; dsimp [a] at hxb ⊢; linarith
                · rw [max_eq_left h0]; linarith
              rw [max_eq_right hle_in]; ring
          linarith
        have hi2 : (∫ x in a..(1 / 2), f x) = (2 * v - 2 * c - 1) ^ 2 / 8 := by
          have h := intervalIntegral_eq_affine_of_eqOn (f := f) a (1 / 2) 1 (-a) ha_half
            fun x ⟨hxa, hxb⟩ ↦ by
              dsimp [f]; rw [hp, vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def,
                purchaseUtil2_def, max_eq_right (by linarith : x ≤ 1 - x),
                max_eq_left (by linarith : v - (v - a) - (1 - x) ≤ v - (v - a) - x),
                max_eq_left (by linarith : v - (v - a) - x ≤ 0),
                max_eq_right (by dsimp [a] at hxa; linarith : 0 ≤ v - (1 - x)),
                max_eq_left (by dsimp [a] at hxa; linarith : 0 ≤ v - (1 - x) - c)]
              dsimp [a]; ring
          dsimp [a] at h; linarith
        rw [hs1, hi1, hi2]; dsimp [a]; ring
      · simp only [not_lt.mpr hvc, ↓reduceIte]
        have hp : pPPVUniform v c = 1 + c := by
          rw [pPPVUniform_of_not_regionA hA]; simp [not_lt.mpr hvc]
        have hi : (∫ x in (0 : ℝ)..(1 / 2), f x) = (v - c - 3 / 4) / 2 := by
          have h := intervalIntegral_eq_affine_of_eqOn (f := f) 0 (1 / 2) 1 (v - 1 - c)
            (by norm_num) fun x ⟨_, hxb⟩ ↦ by
              dsimp [f]; rw [hp, vddOptInUtil_def, vddOptOutUtil_def, purchaseUtil1_def,
                purchaseUtil2_def, max_eq_right (by linarith : x ≤ 1 - x),
                max_eq_left (by linarith : v - (1 + c) - (1 - x) ≤ v - (1 + c) - x),
                max_eq_right (by linarith : 0 ≤ v - (1 - x)),
                max_eq_left (max_le (by linarith) (by linarith))]
              ring
          linarith
        rw [hi]; ring

/-- Closed-form expressions for `swPPV v c` across Region A and the three subregimes of Region B. -/
theorem swPPV_closed_forms (v c : ℝ) :
    (inVDDPPRegionA v c → swPPV v c = swNDC v) ∧
    (inVDDPPRegionB v c → 3 * v / 2 - 1 ≤ c →
      swPPV v c = (3 * v ^ 2 + 3 * (2 * v - 2 * c - 1) ^ 2) / 4) ∧
    (inVDDPPRegionB v c → c < 3 * v / 2 - 1 → v - c < 1 →
      swPPV v c = (4 * v ^ 2 + 12 * c ^ 2 - (2 * v - 1 + 2 * c) ^ 2) / 4) ∧
    (inVDDPPRegionB v c → c < 3 * v / 2 - 1 → 1 ≤ v - c → swPPV v c = v - c - 1 / 4) := by
  refine ⟨fun hA ↦ ?_, fun hB hc3 ↦ ?_, fun hB hc3 hvc ↦ ?_, fun hB hc3 hvc ↦ ?_⟩
  · rw [swPPV_def, csPPV_of_regionA hA, rPPV_of_regionA hA, swNDC_eq_cs_add_revenue]
  · have hA := (inVDDPPRegionB_iff_not_regionA v c).1 hB
    rw [swPPV_def, csPPV_of_not_regionA hA, rPPV_of_not_regionA hA]
    simp only [hc3, ↓reduceIte]; ring
  · have hA := (inVDDPPRegionB_iff_not_regionA v c).1 hB
    rw [swPPV_def, csPPV_of_not_regionA hA, rPPV_of_not_regionA hA]
    simp only [not_le.mpr hc3, hvc, ↓reduceIte, max_eq_right (by linarith : 0 ≤ 1 - v + c)]
    ring
  · have hA := (inVDDPPRegionB_iff_not_regionA v c).1 hB
    rw [swPPV_def, csPPV_of_not_regionA hA, rPPV_of_not_regionA hA]
    simp only [not_le.mpr hc3, not_lt.mpr hvc, ↓reduceIte,
      max_eq_left (by linarith : 1 - v + c ≤ 0)]
    ring

/-- The VDD service-provision condition `(omegaPPV v c).Nonempty ∧ rNDC v ≤ rPPV v c` holds for
`0 < v` and `0 < c` if and only if `inVDDProvisionRegion v c`. -/
theorem inVDDProvisionRegion_iff_nonempty_and_le {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    inVDDProvisionRegion v c ↔ (omegaPPV v c).Nonempty ∧ rNDC v ≤ rPPV v c := by
  by_cases hA : inVDDPPRegionA v c
  · rw [rPPV_of_regionA hA, omegaPPV_of_regionA hA]
    simp only [le_refl, and_true]
    rw [inVDDProvisionRegion_iff]
    constructor
    · rintro (hp1 | hp2 | hp3)
      · rcases (inRegionP1_iff v c).1 hp1 with ⟨hp1_1, hp1_2, _, hp1_4⟩
        have hc_ge : v - 1 / 2 ≤ c := by
          rcases (inVDDPPRegionA_iff v c).1 hA with hv_le | ⟨_, hcm, _⟩
          · linarith
          · rwa [min_eq_left (by linarith)] at hcm
        have hsing : 1 / 2 < v ∧ c = min (v - 1 / 2) 1 :=
          ⟨hp1_1, by rw [min_eq_left (by linarith)]; linarith⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsing h]; exact Set.singleton_nonempty _
      · rcases (inRegionP2_iff v c).1 hp2 with ⟨hp2_1, hp2_2⟩
        have hsing : 1 / 2 < v ∧ c = min (v - 1 / 2) 1 := ⟨by linarith, hp2_2⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsing h]; exact Set.singleton_nonempty _
      · exact absurd hA
          ((inVDDPPRegionB_iff_not_regionA v c).1 ((inVDDPPRegionB_iff v c).2 (Or.inr hp3)))
    · intro hne
      by_cases hsing : 1 / 2 < v ∧ c = min (v - 1 / 2) 1
      · rcases le_or_gt v 1 with hv1 | hv1
        · exact Or.inl ((inRegionP1_iff v c).2
            ⟨hsing.1, hv1, hc, hsing.2.trans_le (min_le_left _ _)⟩)
        · exact Or.inr (Or.inl ((inRegionP2_iff v c).2 ⟨hv1, hsing.2⟩))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsing] at hne
        exact False.elim (Set.not_nonempty_empty hne)
  · have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff_not_regionA v c).2 hA
    rcases vddSelectedD_regionB hB with ⟨_, hd_lt⟩
    have hne : (omegaPPV v c).Nonempty := by
      rw [omegaPPV_of_not_regionA hA]
      refine ⟨1 / 2, hd_lt.le, le_min (by norm_num) ?_⟩
      rcases (inVDDPPRegionB_iff v c).1 hB with ⟨_, hc_lt⟩ | hp3
      · linarith [lt_of_lt_of_le hc_lt (min_le_left _ _)]
      · linarith [(inRegionP3_bounds hp3).2.2.2.2.1]
    simp only [hne, true_and]
    rw [rPPV_of_not_regionA hA]
    rcases (inVDDPPRegionB_iff v c).1 hB with ⟨hv_gt, hc_lt⟩ | hp3
    · have hc_sub : c < v - 1 / 2 := lt_of_lt_of_le hc_lt (min_le_left _ _)
      have hc_one : c < 1 := lt_of_lt_of_le hc_lt (min_le_right _ _)
      rcases le_or_gt v 1 with hv1 | hv1
      · have hp1 : inRegionP1 v c := (inRegionP1_iff v c).2 ⟨hv_gt, hv1, hc, hc_sub.le⟩
        simp only [inVDDProvisionRegion_iff, hp1, true_or, true_iff]
        have hr : rNDC v = v ^ 2 / 4 := by
          rcases lt_or_eq_of_le hv1 with hlt | rfl
          · exact rNDC_lt_one hlt
          · rw [rNDC_Ico le_rfl (by norm_num)]; norm_num
        rw [hr]
        rcases le_or_gt (3 * v / 2 - 1) c with hc3 | hc3
        · simp only [hc3, ↓reduceIte]; linarith [sq_nonneg (v - c - 1 / 2)]
        · simp only [not_le.mpr hc3, ↓reduceIte]
          have ha0 : 0 ≤ 1 - v + c := by linarith
          rw [max_eq_right ha0]
          have hpos : 0 ≤ (5 * v - 4 * c - 3) * (1 - v) / 4 :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
          linarith [show 1 / 4 + (v - 1) * (1 - v + c) - v ^ 2 / 4 =
            (5 * v - 4 * c - 3) * (1 - v) / 4 by ring]
      · have hnp : ¬ inVDDProvisionRegion v c := by
          rw [inVDDProvisionRegion_iff]
          rintro (hp1 | hp2 | hp3)
          · linarith [((inRegionP1_iff v c).1 hp1).2.1]
          · linarith [((inRegionP2_iff v c).1 hp2).2]
          · linarith [(inRegionP3_bounds hp3).2.2.1]
        simp only [hnp, false_iff, not_le]
        have hc3 : ¬ (3 * v / 2 - 1 ≤ c) := by linarith
        simp only [hc3, ↓reduceIte]
        rcases lt_or_ge v (3 / 2) with hv3 | hv3
        · rw [rNDC_Ico hv1.le hv3]
          rcases le_or_gt c (v - 1) with hcv | hcv
          · rw [max_eq_left (by linarith)]; linarith
          · rw [max_eq_right (by linarith)]
            nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < v - 1)
              (by linarith : 1 - 2 * v + 2 * c < 0)]
        · rw [rNDC_ge hv3]
          rcases le_or_gt c (v - 1) with hcv | hcv
          · rw [max_eq_left (by linarith)]; norm_num
          · rw [max_eq_right (by linarith)]
            nlinarith [sq_nonneg (v - 3 / 2), mul_lt_mul_of_pos_left
              (by linarith : 1 - v + c < 2 - v) (by linarith : 0 < v - 1)]
    · have hb := inRegionP3_bounds hp3
      simp only [inVDDProvisionRegion_iff, hp3, or_true, true_iff]
      have hc3 : ¬ (3 * v / 2 - 1 ≤ c) := by linarith [hb.1, hb.2.2.2.2.1]
      have ha0 : 0 ≤ 1 - v + c := by
        have : 0 < 1 / (4 * (v - 1)) := div_pos (by norm_num) (by linarith [hb.1])
        linarith [hb.2.2.2.1]
      simp only [hc3, ↓reduceIte, max_eq_right ha0, rNDC_ge hb.1.le]
      have hmul : 1 / 4 ≤ (v - 1) * (1 - v + c) := by
        have h1 : 1 / (4 * (v - 1)) ≤ 1 - v + c := by linarith [hb.2.2.2.1]
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [hb.1] : 0 ≤ v - 1)
        have hne_v : v - 1 ≠ 0 := by linarith [hb.1]
        have heq : (v - 1) * (1 / (4 * (v - 1))) = 1 / 4 := by field_simp
        linarith
      linarith

/-- Complete characterization of the selected symmetric rational-expectations equilibrium in the
bilateral VDD pricing subgame (`PP`) for `0 < v` and `0 < c`. -/
theorem lemma_vdd_pp_subgame {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    (inVDDPPRegionA v c ∨ inVDDPPRegionB v c) ∧
    ¬ (inVDDPPRegionA v c ∧ inVDDPPRegionB v c) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ max (vddOptInUtil v c x) (vddOptOutUtil v (pPPVUniform v c) x)) ∧
    IsVDDPPSymmetricREE v c (omegaPPV v c) (pPPVUniform v c) ∧
    pPPV1 (1 / 2) = 0 ∧ pPPV2 (1 / 2) = 0 ∧
    (inVDDPPRegionA v c → pPPVUniform v c = pNDC v ∧
      omegaPPV v c = (if 1 / 2 < v ∧ c = min (v - 1 / 2) 1 then {1 / 2} else ∅) ∧
      rPPV v c = rNDC v ∧ csPPV v c = csNDC v ∧ swPPV v c = swNDC v) ∧
    (inVDDPPRegionB v c →
      omegaPPV v c = Set.Icc (max 0 (1 - v + c)) (min 1 (v - c)) ∧
      (v - c < 1 → pPPVUniform v c = max (v / 2) (2 * v - c - 1)) ∧
      (1 < v ∧ c ≤ v - 1 ∧ c < 1 → omegaPPV v c = Set.Icc 0 1 ∧ pPPVUniform v c = 1 + c ∧
        ∀ p : ℝ, 1 + c ≤ p → IsVDDPPSymmetricREE v c (Set.Icc 0 1) p)) ∧
    vddStage3AnonRev1 v (min (vddXHat v c (pPPVUniform v c)) (1 / 2))
      (pPPVUniform v c) (pPPVUniform v c) +
      (∫ x in min (vddXHat v c (pPPVUniform v c)) (1 / 2)..(1 / 2), pPPV1 x) = rPPV v c ∧
    (∫ x in (0 : ℝ)..1, consumerUtilPPV v c x) = csPPV v c ∧
    swPPV v c = csPPV v c + 2 * rPPV v c := by
  refine ⟨inVDDPPRegionA_or_regionB v c, not_inVDDPPRegionA_and_regionB v c,
    fun x _ ↦ vddPP_entry_nonneg v c (pPPVUniform v c) x,
    isVDDPPSymmetricREE_selected hv hc, pPPV1_half, pPPV2_half, ?_, ?_,
    rPPV_eq_subgame_revenue hv hc, csPPV_eq_integral hv hc, swPPV_def v c⟩
  · intro hA
    exact ⟨pPPVUniform_of_regionA hA, omegaPPV_of_regionA hA, rPPV_of_regionA hA,
      csPPV_of_regionA hA, (swPPV_closed_forms v c).1 hA⟩
  · intro hB
    have hA := (inVDDPPRegionB_iff_not_regionA v c).1 hB
    refine ⟨omegaPPV_of_not_regionA hA,
      fun hvc ↦ by rw [pPPVUniform_of_not_regionA hA]; simp [hvc], ?_⟩
    rintro ⟨_, hcv, _⟩
    have hge : ¬ (v - c < 1) := by linarith
    refine ⟨?_, by rw [pPPVUniform_of_not_regionA hA]; simp [hge],
      fun p hp ↦ isVDDPPSymmetricREE_fullDisclosure v hc hcv hp⟩
    rw [omegaPPV_of_not_regionA hA, max_eq_left (by linarith : 1 - v + c ≤ 0),
      min_eq_left (by linarith : 1 ≤ v - c)]

end VDDPPSubgame

section VDDPPAlternatives

/-- Complete characterization of the three alternative symmetric rational-expectations equilibria
`(i)`, `(ii)`, `(iii)` in the bilateral VDD pricing subgame, establishing non-provision, weakly
lower seller sales revenues relative to `rPPV v c`, and exact stakeholder comparison bounds on
`inRegionP3 v c`. -/
theorem remark_vdd_pp_alternatives (v c γ : ℝ) :
    (2 ≤ v → 1 ≤ c → c ≤ v - 1 → ∀ p : ℝ, 1 + c ≤ p →
      IsVDDPPSymmetricREE v c (Set.Icc 0 1) p ∧
        (∫ x in (0 : ℝ)..(1 / 2), pPPV1 x) = 1 / 4 ∧
        1 / 4 - rNDC v < 0 ∧ 1 / 4 ≤ rPPV v c) ∧
    (inRegionP3 v c →
      IsVDDPPSymmetricREE v c ∅ 1 ∧ ¬ (∅ : Set ℝ).Nonempty ∧
        vddStage3AnonRev1 v (1 / 2) 1 1 = rNDC v ∧ rNDC v ≤ rPPV v c ∧
        platformProfitNDC v γ ≤ platformProfitNDC v γ + 2 * (rPPV v c - rNDC v) ∧
        (1 - γ) * rPPV v c - (1 - γ) * (rPPV v c - rNDC v) = piNDC v γ ∧
        csPPV v c = csNDC v - 2 * (rPPV v c - rNDC v) - c * (2 * v - 2 * c - 1) ∧
        csPPV v c < csNDC v ∧
        swPPV v c = swNDC v - c * (2 * v - 2 * c - 1) ∧
        swPPV v c < swNDC v) ∧
    (3 / 2 < v → v < vddBarV1 → max 1 (2 * v - 3) ≤ c → v - 1 < c →
      c < v - 1 + 1 / (4 * (v - 1)) →
      IsVDDPPSymmetricREE v c (Set.Icc (1 - v + c) (v - c)) (2 * v - c - 1) ∧
        (1 / 4 + (v - 1) * (1 - v + c)) - rNDC v < 0 ∧
        1 / 4 + (v - 1) * (1 - v + c) ≤ rPPV v c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv hc1 hcv p hp
    have hint : (∫ x in (0 : ℝ)..(1 / 2), pPPV1 x) = 1 / 4 := by
      have h := intervalIntegral_eq_affine_of_eqOn (f := pPPV1) 0 (1 / 2) (-2) 1 (by norm_num)
        fun x ⟨_, hxb⟩ ↦ by rw [pPPV1_def, max_eq_left (by linarith)]; ring
      linarith
    have hnp3 : ¬ inRegionP3 v c := fun hp3 ↦ by
      have hb := inRegionP3_bounds hp3
      have hpos : 0 < 1 / (4 * (v - 1)) := div_pos (by norm_num) (by linarith)
      linarith [hb.2.2.2.1]
    have hA : inVDDPPRegionA v c := (inVDDPPRegionA_iff v c).2
      (Or.inr ⟨by linarith, by rw [min_eq_right (by linarith)]; exact hc1, hnp3⟩)
    have hr_ndc : rNDC v = 1 / 2 := rNDC_ge (by linarith)
    have hr_ppv : rPPV v c = 1 / 2 := by rw [rPPV_of_regionA hA, hr_ndc]
    exact ⟨isVDDPPSymmetricREE_fullDisclosure v (by linarith) hcv hp, hint,
      by linarith, by linarith⟩
  · intro hp3
    have hb := inRegionP3_bounds hp3
    have hv_pos : 0 < v := by linarith [hb.1]
    have hc_pos : 0 < c := by linarith [hb.2.2.1]
    have hx_gt : 1 / 2 < vddXHat v c 1 := by
      rw [vddXHat_def]
      exact lt_of_lt_of_le (by linarith [hb.2.2.1] : 1 / 2 < (1 + c - 1) / 2)
        ((le_max_right _ _).trans (le_max_right _ _))
    have hree_empty : IsVDDPPSymmetricREE v c ∅ 1 := by
      rw [isVDDPPSymmetricREE_iff, vddAnticipatedOptInSet_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx_gt), min_eq_right hx_gt.le]
      have hp_ndc : pNDC v = 1 := pNDC_ge hb.1.le
      rcases (isNDCEquilibrium_symm_iff v 1).1 (hp_ndc ▸ isNDCEquilibrium_pNDC hv_pos) with
        ⟨_, hbr⟩
      refine ⟨rfl, by norm_num, fun z hz ↦ ?_⟩
      rw [vddStage3AnonRev1_def, vddStage3AnonRev1_def, vddAnonDemand_half, vddAnonDemand_half,
        ← ndcRevenue1_def, ← ndcRevenue1_def]
      exact hbr z hz
    have hrev_alt : vddStage3AnonRev1 v (1 / 2) 1 1 = rNDC v := by
      rw [vddStage3AnonRev1_def, vddAnonDemand_half, ← ndcRevenue1_def,
        ← pNDC_ge hb.1.le, ← rNDC_eq_ndcRevenue1 hv_pos]
    have hg_nonneg : rNDC v ≤ rPPV v c :=
      ((inVDDProvisionRegion_iff_nonempty_and_le hv_pos hc_pos).1
        ((inVDDProvisionRegion_iff v c).2 (Or.inr (Or.inr hp3)))).2
    have hB : inVDDPPRegionB v c := (inVDDPPRegionB_iff v c).2 (Or.inr hp3)
    have hA : ¬ inVDDPPRegionA v c := (inVDDPPRegionB_iff_not_regionA v c).1 hB
    have hc3 : ¬ (3 * v / 2 - 1 ≤ c) := by linarith [hb.1, hb.2.2.2.2.1]
    have hvc : v - c < 1 := by
      have : 0 < 1 / (4 * (v - 1)) := div_pos (by norm_num) (by linarith [hb.1])
      linarith [hb.2.2.2.1]
    have hr_val : rPPV v c = 1 / 4 + (v - 1) * (1 - v + c) := by
      rw [rPPV_of_not_regionA hA]
      simp [hc3, max_eq_right (by linarith : 0 ≤ 1 - v + c)]
    have hcs_val : csPPV v c = (4 * (1 - v + c) ^ 2 + (2 * v - 2 * c - 1) ^ 2) / 4 := by
      rw [csPPV_of_not_regionA hA]; simp [hc3, hvc]
    have hr_ndc : rNDC v = 1 / 2 := rNDC_ge hb.1.le
    have hcs_ndc : csNDC v = v - 5 / 4 := csNDC_ge hb.1.le
    have hsw_ndc : swNDC v = v - 1 / 4 := swNDC_ge_one (by linarith [hb.1])
    have h2vc_pos : 0 < 2 * v - 2 * c - 1 := by linarith [hb.2.2.2.2.1]
    have hcs_id : csPPV v c = csNDC v - 2 * (rPPV v c - rNDC v) - c * (2 * v - 2 * c - 1) := by
      rw [hcs_val, hcs_ndc, hr_val, hr_ndc]; ring
    have hsw_id : swPPV v c = swNDC v - c * (2 * v - 2 * c - 1) := by
      rw [swPPV_def, hcs_id, swNDC_eq_cs_add_revenue]; ring
    exact ⟨hree_empty, Set.not_nonempty_empty, hrev_alt, hg_nonneg, by linarith,
      by rw [piNDC_def]; ring, hcs_id, by nlinarith [hb.2.2.1], hsw_id, by nlinarith [hb.2.2.1]⟩
  · intro hv1 hv2 hc_max hcv hc_inv
    have hc1 : 1 ≤ c := (le_max_left _ _).trans hc_max
    have hc2v : 2 * v - 3 ≤ c := (le_max_right _ _).trans hc_max
    have hx0 : 0 < 1 - v + c := by linarith
    have hx1 : 1 - v + c < 1 / 2 := by
      have hdiv : 1 / (4 * (v - 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hp_max : max (v / 2) (2 * v - c - 1) = 2 * v - c - 1 := max_eq_right (by linarith)
    have hree : IsVDDPPSymmetricREE v c (Set.Icc (1 - v + c) (v - c)) (2 * v - c - 1) := by
      rw [← hp_max]
      refine isVDDPPSymmetricREE_interior (by linarith) hx0 hx1 fun _ ↦ ?_
      rcases le_or_gt (1 - v + c) (1 / 4) with hx4 | hx4
      · exact Or.inl ⟨hx4, by linarith⟩
      · refine Or.inr ?_
        set a : ℝ := 1 - v + c
        let u : ℝ := v - 1
        let b : ℝ := 1 / (4 * u)
        have hu_half : 1 / 2 < u := by dsimp [u]; linarith
        have hab : a < b := by dsimp [a, b, u]; linarith
        have hu_lt1 : u < 1 := by
          have hlt : 1 / 4 < 1 / (4 * u) := lt_trans hx4 hab
          rw [div_lt_div_iff₀ (by norm_num) (by linarith)] at hlt; linarith
        have hb1 := vddBarV1_bounds
        have hq1 : 17 * (1 / 4 : ℝ) ^ 2 - 2 * (v + 3) * (1 / 4) + (v - 1) ^ 2 < 0 := by
          have h1 : 0 < v - 1 / 4 := by linarith
          have h2 : v - 9 / 4 < 0 := by linarith
          nlinarith [mul_neg_of_pos_of_neg h1 h2]
        have hqb : 17 * b ^ 2 - 2 * (v + 3) * b + (v - 1) ^ 2 < 0 := by
          have hu_ne : u ≠ 0 := by linarith
          have hv_u : v = u + 1 := by dsimp [u]; ring
          have hfac : 16 * u ^ 2 * (17 * b ^ 2 - 2 * (v + 3) * b + (v - 1) ^ 2) =
              (2 * u - 1) * (8 * u ^ 3 + 4 * u ^ 2 - 2 * u - 17) := by
            rw [hv_u]; dsimp only [b]; field_simp; ring
          have hcubic : 8 * u ^ 3 + 4 * u ^ 2 - 2 * u - 17 < 0 := by
            have hu2 : u ^ 2 < 1 := by nlinarith
            have hu3 : u ^ 3 < 1 := by nlinarith
            linarith
          have hprod : 16 * u ^ 2 * (17 * b ^ 2 - 2 * (v + 3) * b + (v - 1) ^ 2) < 0 := by
            rw [hfac]; exact mul_neg_of_pos_of_neg (by linarith) hcubic
          nlinarith [sq_pos_of_pos (by linarith : 0 < u)]
        have hconv : (b - 1 / 4) * (17 * a ^ 2 - 2 * (v + 3) * a + (v - 1) ^ 2) =
            (a - 1 / 4) * (17 * b ^ 2 - 2 * (v + 3) * b + (v - 1) ^ 2) +
              (b - a) * (17 * (1 / 4 : ℝ) ^ 2 - 2 * (v + 3) * (1 / 4) + (v - 1) ^ 2) -
              17 * (b - 1 / 4) * (a - 1 / 4) * (b - a) := by ring
        have hpos_prod : 0 < 17 * (b - 1 / 4) * (a - 1 / 4) * (b - a) :=
          mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
        have hneg_rhs : (b - 1 / 4) * (17 * a ^ 2 - 2 * (v + 3) * a + (v - 1) ^ 2) < 0 := by
          rw [hconv]
          linarith [mul_neg_of_pos_of_neg (by linarith : 0 < a - 1 / 4) hqb,
            mul_neg_of_pos_of_neg (by linarith : 0 < b - a) hq1]
        nlinarith [ (by linarith : 0 < b - 1 / 4) ]
    have hmul_lt : (v - 1) * (1 - v + c) < 1 / 4 := by
      have h1 : 1 - v + c < 1 / (4 * (v - 1)) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (by linarith : 0 < v - 1)
      have hv_ne : v - 1 ≠ 0 := by linarith
      have heq : (v - 1) * (1 / (4 * (v - 1))) = 1 / 4 := by field_simp
      linarith
    have hnp3 : ¬ inRegionP3 v c := by
      have hb1 := vddBarV1_bounds
      intro hp3
      rcases (inRegionP3_iff v c).1 hp3 with ⟨_, _, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hA : inVDDPPRegionA v c := (inVDDPPRegionA_iff v c).2
      (Or.inr ⟨by linarith, by rw [min_eq_right (by linarith)]; exact hc1, hnp3⟩)
    have hr_ndc : rNDC v = 1 / 2 := rNDC_ge hv1.le
    have hr_ppv : rPPV v c = 1 / 2 := by rw [rPPV_of_regionA hA, hr_ndc]
    exact ⟨hree, by linarith, by linarith⟩

end VDDPPAlternatives

section VDDUnilateralSubgames

/-- Consumer `x`'s anonymous opt-out continuation utility under general anticipated uniform prices
`(p₁, p₂)`. -/
def vddUnilateralOptOutUtil (v p₁ p₂ x : ℝ) : ℝ :=
  max 0 (max (purchaseUtil1 v x p₁) (purchaseUtil2 v x p₂))

/-- Definitional equality for `vddUnilateralOptOutUtil`. -/
theorem vddUnilateralOptOutUtil_def (v p₁ p₂ x : ℝ) : vddUnilateralOptOutUtil v p₁ p₂ x =
    max 0 (max (purchaseUtil1 v x p₁) (purchaseUtil2 v x p₂)) := by rfl

/-- Consumer `x`'s continuation utility from opting in when only seller 1 has data access (`PN`). -/
def vddPNOptInUtil (v c p₂ x : ℝ) : ℝ := max 0 (purchaseUtil2 v x p₂) - c

/-- Definitional equality for `vddPNOptInUtil`. -/
theorem vddPNOptInUtil_def (v c p₂ x : ℝ) :
    vddPNOptInUtil v c p₂ x = max 0 (purchaseUtil2 v x p₂) - c := by rfl

/-- Consumer `x`'s continuation utility from opting in when only seller 2 has data access (`NP`). -/
def vddNPOptInUtil (v c p₁ x : ℝ) : ℝ := max 0 (purchaseUtil1 v x p₁) - c

/-- Definitional equality for `vddNPOptInUtil`. -/
theorem vddNPOptInUtil_def (v c p₁ x : ℝ) :
    vddNPOptInUtil v c p₁ x = max 0 (purchaseUtil1 v x p₁) - c := by rfl

/-- Equilibrium opt-in set `∅` in the unilateral `PN` subgame under VDD. -/
def omegaPNV : Set ℝ := ∅

/-- Definitional equality for `omegaPNV`. -/
@[simp] theorem omegaPNV_def : omegaPNV = ∅ := by rfl

/-- Equilibrium opt-in set `∅` in the unilateral `NP` subgame under VDD. -/
def omegaNPV : Set ℝ := ∅

/-- Definitional equality for `omegaNPV`. -/
@[simp] theorem omegaNPV_def : omegaNPV = ∅ := by rfl

/-- Informed seller 1's equilibrium gross revenue in the unilateral `PN` subgame under VDD. -/
noncomputable def rPNV1 (v : ℝ) : ℝ := rNDC v

/-- Definitional equality for `rPNV1`. -/
@[simp] theorem rPNV1_def (v : ℝ) : rPNV1 v = rNDC v := by rfl

/-- Uninformed seller 2's equilibrium gross revenue in the unilateral `PN` subgame under VDD. -/
noncomputable def rPNV2 (v : ℝ) : ℝ := rNDC v

/-- Definitional equality for `rPNV2`. -/
@[simp] theorem rPNV2_def (v : ℝ) : rPNV2 v = rNDC v := by rfl

/-- Uninformed seller 1's equilibrium gross revenue in the unilateral `NP` subgame under VDD. -/
noncomputable def rNPV1 (v : ℝ) : ℝ := rNDC v

/-- Definitional equality for `rNPV1`. -/
@[simp] theorem rNPV1_def (v : ℝ) : rNPV1 v = rNDC v := by rfl

/-- Informed seller 2's equilibrium gross revenue in the unilateral `NP` subgame under VDD. -/
noncomputable def rNPV2 (v : ℝ) : ℝ := rNDC v

/-- Definitional equality for `rNPV2`. -/
@[simp] theorem rNPV2_def (v : ℝ) : rNPV2 v = rNDC v := by rfl

/-- Unilateral `PN` and `NP` pricing subgame characterization under VDD: for `0 < v` and `0 < c`,
anonymous opt-out strictly dominates unilateral disclosure by at least `c` for all anticipated
uniform prices `(p₁, p₂)` and all `x ∈ [0, 1]`, all consumers enter and opt out, and the unique
symmetric continuation equilibrium coincides with `(pNDC v, rNDC v)`. -/
theorem lemma_vdd_pn_subgame {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    (∀ p₁ p₂ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      vddPNOptInUtil v c p₂ x + c ≤ vddUnilateralOptOutUtil v p₁ p₂ x ∧
      vddPNOptInUtil v c p₂ x < vddUnilateralOptOutUtil v p₁ p₂ x ∧
      vddNPOptInUtil v c p₁ x + c ≤ vddUnilateralOptOutUtil v p₁ p₂ x ∧
      vddNPOptInUtil v c p₁ x < vddUnilateralOptOutUtil v p₁ p₂ x ∧
      0 ≤ max (vddPNOptInUtil v c p₂ x) (vddUnilateralOptOutUtil v p₁ p₂ x) ∧
      0 ≤ max (vddNPOptInUtil v c p₁ x) (vddUnilateralOptOutUtil v p₁ p₂ x)) ∧
    (∀ p₁ p₂ : ℝ,
      {x ∈ Set.Icc (0 : ℝ) 1 | vddUnilateralOptOutUtil v p₁ p₂ x ≤ vddPNOptInUtil v c p₂ x} =
        omegaPNV ∧
      {x ∈ Set.Icc (0 : ℝ) 1 | vddUnilateralOptOutUtil v p₁ p₂ x ≤ vddNPOptInUtil v c p₁ x} =
        omegaNPV) ∧
    IsNDCEquilibrium v (pNDC v) (pNDC v) ∧
    (∀ p : ℝ, IsNDCEquilibrium v p p → p = pNDC v) ∧
    ndcRevenue1 v (pNDC v) (pNDC v) = rPNV1 v ∧
    ndcRevenue2 v (pNDC v) (pNDC v) = rPNV2 v ∧
    ndcRevenue1 v (pNDC v) (pNDC v) = rNPV1 v ∧
    ndcRevenue2 v (pNDC v) (pNDC v) = rNPV2 v := by
  have hpn_le : ∀ p₁ p₂ x : ℝ, vddPNOptInUtil v c p₂ x + c ≤ vddUnilateralOptOutUtil v p₁ p₂ x := by
    intro p₁ p₂ x
    rw [vddPNOptInUtil_def, sub_add_cancel, vddUnilateralOptOutUtil_def]
    exact max_le_max le_rfl (le_max_right _ _)
  have hnp_le : ∀ p₁ p₂ x : ℝ, vddNPOptInUtil v c p₁ x + c ≤ vddUnilateralOptOutUtil v p₁ p₂ x := by
    intro p₁ p₂ x
    rw [vddNPOptInUtil_def, sub_add_cancel, vddUnilateralOptOutUtil_def]
    exact max_le_max le_rfl (le_max_left _ _)
  refine ⟨fun p₁ p₂ x _ ↦ ?_, fun p₁ p₂ ↦ ?_, isNDCEquilibrium_pNDC hv,
    fun _ hp ↦ eq_pNDC_of_isNDCEquilibrium_symm hv hp,
    (rNDC_eq_ndcRevenue1 hv).symm, (rNDC_eq_ndcRevenue2 hv).symm,
    (rNDC_eq_ndcRevenue1 hv).symm, (rNDC_eq_ndcRevenue2 hv).symm⟩
  · have h1 := hpn_le p₁ p₂ x
    have h2 := hnp_le p₁ p₂ x
    have hout0 : 0 ≤ vddUnilateralOptOutUtil v p₁ p₂ x := by
      rw [vddUnilateralOptOutUtil_def]; exact le_max_left 0 _
    exact ⟨h1, by linarith, h2, by linarith, hout0.trans (le_max_right _ _),
      hout0.trans (le_max_right _ _)⟩
  · rw [omegaPNV_def, omegaNPV_def]
    exact ⟨Set.eq_empty_iff_forall_notMem.mpr fun x ⟨_, hle⟩ ↦ by linarith [hpn_le p₁ p₂ x],
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨_, hle⟩ ↦ by linarith [hnp_le p₁ p₂ x]⟩

end VDDUnilateralSubgames

end Papers.arxiv_2610_22864

end
