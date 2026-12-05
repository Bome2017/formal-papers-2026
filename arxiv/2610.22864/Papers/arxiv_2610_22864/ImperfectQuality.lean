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

public import Papers.arxiv_2610_22864.ImperfectQualitySubgame

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imperfect Identification (`VDD-IQ` and `MDC-IQ`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
unilateral `VDD-IQ` strict nondisclosure result, endogenous bilateral outcomes at symmetric
equilibrium uniform price `p` (with exact consumer-surplus integral identity), `MDC-IQ`
exclusive-access informativeness, and the platform data-provision characterization
(`Proposition 14`) building on `ImperfectQualitySubgame`, from Hexiao Liu, Lijian Lu, and
Mingzheng Wang, *The Source of Data Value: Consumer Disclosure, Access Design, and Platform
Monetization* (`arXiv:2610.22864v1`).

## Main declarations

- **Unilateral `VDD-IQ` and endogenous outcomes**:
  `Papers.arxiv_2610_22864.vddIQUnilateralOptInUtil`,
  `Papers.arxiv_2610_22864.vddIQ_unilateral_strict_nondisclosure`,
  `Papers.arxiv_2610_22864.omegaPPVIQ`, `Papers.arxiv_2610_22864.rPPVIQ`,
  `Papers.arxiv_2610_22864.coveragePPVIQ`, `Papers.arxiv_2610_22864.csPPVIQ`,
  `Papers.arxiv_2610_22864.csPPVIQ_eq_integral`, `Papers.arxiv_2610_22864.swPPVIQ`,
  `Papers.arxiv_2610_22864.vddIQRevenues`, `Papers.arxiv_2610_22864.gVDDIQ`,
  `Papers.arxiv_2610_22864.tVDDIQ`, `Papers.arxiv_2610_22864.vddIQFees`,
  `Papers.arxiv_2610_22864.vddIQProvides`, `Papers.arxiv_2610_22864.omegaVDDIQ`,
  `Papers.arxiv_2610_22864.rVDDIQ`, `Papers.arxiv_2610_22864.piVDDIQ`,
  `Papers.arxiv_2610_22864.platformProfitVDDIQ`, `Papers.arxiv_2610_22864.coverageVDDIQ`,
  `Papers.arxiv_2610_22864.csVDDIQ`, `Papers.arxiv_2610_22864.swVDDIQ`.
- **`MDC-IQ` exclusive access and Proposition 14**:
  `Papers.arxiv_2610_22864.mdcIQUnilateralSeller2Rev`,
  `Papers.arxiv_2610_22864.mdcIQUnilateralSeller1Rev`,
  `Papers.arxiv_2610_22864.IsMDCIQUnilateralEq`,
  `Papers.arxiv_2610_22864.mdcIQ_exclusive_informative_witness`,
  `Papers.arxiv_2610_22864.prop_imperfect_quality`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 4.3 (`\label{sec:imp_quality}`, `main.tex:784-798`) and
  Appendix EC.3 (`main.tex:1860-1879`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

open MeasureTheory

section UnilateralAndEndogenousVDDIQ

/-- Consumer `x`'s expected continuation utility from opting into unilateral `VDD-IQ` (where only
seller 1 has data access with identification probability `q`) under anticipated uniform prices
`(p₁, p₂)`. -/
def vddIQUnilateralOptInUtil (v c q p₁ p₂ x : ℝ) : ℝ :=
  q * (max (v - p₂ - (1 - x)) 0 - c) + (1 - q) * vddUnilateralOptOutUtil v p₁ p₂ x

/-- Definitional equality for `vddIQUnilateralOptInUtil`. -/
theorem vddIQUnilateralOptInUtil_def (v c q p₁ p₂ x : ℝ) :
    vddIQUnilateralOptInUtil v c q p₁ p₂ x =
      q * (max (v - p₂ - (1 - x)) 0 - c) + (1 - q) * vddUnilateralOptOutUtil v p₁ p₂ x := by rfl

/-- Strict unilateral nondisclosure under `VDD-IQ`: for every `c > 0`, `q ∈ (0, 1]`, and anticipated
uniform prices `(p₁, p₂)`, every consumer `x` strictly prefers opting out over opting in. -/
theorem vddIQ_unilateral_strict_nondisclosure {v c q : ℝ} (hc : 0 < c) (hq0 : 0 < q)
    (p₁ p₂ x : ℝ) :
    vddIQUnilateralOptInUtil v c q p₁ p₂ x < vddUnilateralOptOutUtil v p₁ p₂ x := by
  rw [vddIQUnilateralOptInUtil_def]
  have hle : max (v - p₂ - (1 - x)) 0 ≤ vddUnilateralOptOutUtil v p₁ p₂ x := by
    rw [vddUnilateralOptOutUtil_def]
    rcases le_or_gt (v - p₂ - (1 - x)) 0 with h0 | h0
    · rw [max_eq_right h0]; exact le_max_left 0 _
    · rw [max_eq_left h0.le, ← purchaseUtil2_def]
      exact le_max_of_le_right (le_max_right _ _)
  have hqc : 0 < q * c := mul_pos hq0 hc
  nlinarith [mul_le_mul_of_nonneg_left hle hq0.le]

/-- Informed seller's revenue in the unilateral `VDD-IQ` subgame (`R_I^{VDD}(q) = r^{NDC}`). -/
noncomputable def rPNV1IQ (v _q : ℝ) : ℝ := rNDC v

/-- Uninformed seller's revenue in the unilateral `VDD-IQ` subgame (`R_U^{VDD}(q) = r^{NDC}`). -/
noncomputable def rPNV2IQ (v _q : ℝ) : ℝ := rNDC v

/-- Bilateral equilibrium opt-in set under `VDD-IQ` at anticipated uniform price `p`. -/
noncomputable def omegaPPVIQ (v c p : ℝ) : Set ℝ := vddAnticipatedOptInSet v c p

/-- Definitional equality for `omegaPPVIQ`. -/
theorem omegaPPVIQ_def (v c p : ℝ) : omegaPPVIQ v c p = vddAnticipatedOptInSet v c p := by rfl

theorem omegaPPVIQ_of_interior {v c q : ℝ} (hv1 : v < 1) (hc0 : 0 < c) (hc1 : c < v - 1 / 2)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    omegaPPVIQ v c (vddIQSelectedPrice v c q) =
      Set.Icc (vddIQSelectedD v c q) (1 - vddIQSelectedD v c q) := by
  rcases vddIQ_selected_props hv1 hc0 hc1 hq0 hq1 with ⟨_, hd_half, _, _, hxhat, _⟩
  rw [omegaPPVIQ_def, vddAnticipatedOptInSet_def, hxhat,
    ite_eq_left_iff.mpr fun h ↦ absurd hd_half.le h]

/-- Bilateral seller gross sales revenue `r^{PPV}(q)` under `VDD-IQ` at uniform price `p`. -/
noncomputable def rPPVIQ (v c q p : ℝ) : ℝ :=
  let d := min (vddXHat v c p) (1 / 2)
  q * (1 / 2 - d) ^ 2 + vddIQAnonRev v d q p p

/-- Definitional equality for `rPPVIQ`. -/
theorem rPPVIQ_def (v c q p : ℝ) :
    rPPVIQ v c q p =
      q * (1 / 2 - min (vddXHat v c p) (1 / 2)) ^ 2 +
        vddIQAnonRev v (min (vddXHat v c p) (1 / 2)) q p p := by rfl

theorem rPPVIQ_of_interior {v c q : ℝ} (hv1 : v < 1) (hc0 : 0 < c) (hc1 : c < v - 1 / 2)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    rPPVIQ v c q (vddIQSelectedPrice v c q) = q * (1 / 2 - vddIQSelectedD v c q) ^ 2 +
      vddIQAnonRev v (vddIQSelectedD v c q) q (vddIQSelectedPrice v c q)
        (vddIQSelectedPrice v c q) := by
  rcases vddIQ_selected_props hv1 hc0 hc1 hq0 hq1 with ⟨_, hd_half, _, _, hxhat, _⟩
  rw [rPPVIQ_def, hxhat, min_eq_left hd_half.le]

/-- Bilateral market coverage `D^{PPV}(q)` under `VDD-IQ` at uniform price `p`. -/
noncomputable def coveragePPVIQ (v c q p : ℝ) : ℝ :=
  let d := min (vddXHat v c p) (1 / 2)
  q * (1 - 2 * d) + 2 * vddIQAnonDemand v d q p p

/-- Definitional equality for `coveragePPVIQ`. -/
theorem coveragePPVIQ_def (v c q p : ℝ) :
    coveragePPVIQ v c q p =
      q * (1 - 2 * min (vddXHat v c p) (1 / 2)) +
        2 * vddIQAnonDemand v (min (vddXHat v c p) (1 / 2)) q p p := by rfl

theorem coveragePPVIQ_of_interior {v c q : ℝ} (hv1 : v < 1) (hc0 : 0 < c)
    (hc1 : c < v - 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    coveragePPVIQ v c q (vddIQSelectedPrice v c q) =
      q * (1 - 2 * vddIQSelectedD v c q) +
        2 * vddIQAnonDemand v (vddIQSelectedD v c q) q (vddIQSelectedPrice v c q)
          (vddIQSelectedPrice v c q) := by
  rcases vddIQ_selected_props hv1 hc0 hc1 hq0 hq1 with ⟨_, hd_half, _, _, hxhat, _⟩
  rw [coveragePPVIQ_def, hxhat, min_eq_left hd_half.le]

/-- Bilateral aggregate consumer surplus `CS^{PPV}(q)` under `VDD-IQ` at uniform price `p`. -/
noncomputable def csPPVIQ (v c q p : ℝ) : ℝ :=
  let d := min (vddXHat v c p) (1 / 2)
  let mA := min (1 / 2) (max 0 (v - p))
  q * (1 / 2 - d) * (2 * v - 2 * c - 3 / 2 + d) +
    (mA * (2 * (v - p) - mA) - q * max 0 (mA - d) * (2 * (v - p) - mA - d))

/-- Definitional equality for `csPPVIQ`. -/
theorem csPPVIQ_def (v c q p : ℝ) :
    csPPVIQ v c q p =
      let d := min (vddXHat v c p) (1 / 2)
      let mA := min (1 / 2) (max 0 (v - p))
      q * (1 / 2 - d) * (2 * v - 2 * c - 3 / 2 + d) +
        (mA * (2 * (v - p) - mA) - q * max 0 (mA - d) * (2 * (v - p) - mA - d)) := by rfl

/-- Bilateral social welfare `SW^{PPV}(q) = CS^{PPV}(q) + 2 r^{PPV}(q)` under `VDD-IQ`. -/
noncomputable def swPPVIQ (v c q p : ℝ) : ℝ := csPPVIQ v c q p + 2 * rPPVIQ v c q p

theorem swPPVIQ_def (v c q p : ℝ) :
    swPPVIQ v c q p = csPPVIQ v c q p + 2 * rPPVIQ v c q p := by rfl

/-- Piece-by-piece interval-integral expression for `csPPVIQ v c q p` at any `(v, c, q, p)`. -/
theorem csPPVIQ_eq_integral_pieces (v c q p : ℝ) :
    let d := min (vddXHat v c p) (1 / 2)
    let mA := min (1 / 2) (max 0 (v - p))
    csPPVIQ v c q p =
      2 * q * (∫ x in d..(1 / 2), (v - 1 + x - c)) +
        (2 * (∫ x in (0 : ℝ)..mA, (v - p - x)) -
          2 * q * (∫ x in d..(max mA d), (v - p - x))) := by
  dsimp only
  set d := min (vddXHat v c p) (1 / 2)
  set mA := min (1 / 2) (max 0 (v - p))
  have hd_half : d ≤ 1 / 2 := min_le_right _ _
  have hmA_nonneg : 0 ≤ mA := le_min (by norm_num) (le_max_left 0 _)
  have hint_opt : ∫ x in d..(1 / 2), (v - 1 + x - c) =
      ((1 / 2) * (1 / 2) ^ 2 + (v - 1 - c) * (1 / 2)) -
        ((1 / 2) * d ^ 2 + (v - 1 - c) * d) :=
    intervalIntegral_eq_affine_of_eqOn d (1 / 2) 1 (v - 1 - c) hd_half
      (fun x _ ↦ by ring)
  have hint_mA : ∫ x in (0 : ℝ)..mA, (v - p - x) =
      ((-1 / 2) * mA ^ 2 + (v - p) * mA) - ((-1 / 2) * 0 ^ 2 + (v - p) * 0) :=
    intervalIntegral_eq_affine_of_eqOn 0 mA (-1) (v - p) hmA_nonneg
      (fun x _ ↦ by ring)
  have hint_tail : ∫ x in d..(max mA d), (v - p - x) =
      ((-1 / 2) * (max mA d) ^ 2 + (v - p) * max mA d) -
        ((-1 / 2) * d ^ 2 + (v - p) * d) :=
    intervalIntegral_eq_affine_of_eqOn d (max mA d) (-1) (v - p) (le_max_right mA d)
      (fun x _ ↦ by ring)
  rw [csPPVIQ_def]; dsimp only; rw [hint_opt, hint_mA, hint_tail]
  rcases le_or_gt mA d with hmd | hmd
  · rw [max_eq_right hmd, max_eq_left (sub_nonpos.mpr hmd)]; ring
  · rw [max_eq_left hmd.le, max_eq_right (sub_nonneg.mpr hmd.le)]; ring

private lemma integral_max_zero_sub_of_le {v p a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / 2) :
    (∫ x in a..b, max 0 (v - p - x)) =
      ∫ x in a..(max a (min b (min (1 / 2) (max 0 (v - p))))), (v - p - x) := by
  set mA := min (1 / 2) (max 0 (v - p))
  set u := max a (min b mA)
  have hau : a ≤ u := le_max_left _ _
  have hub : u ≤ b := max_le hab (min_le_left _ _)
  have hcont : Continuous (fun x : ℝ ↦ max 0 (v - p - x)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a u) (hcont.intervalIntegrable u b)]
  have h1 : (∫ x in a..u, max 0 (v - p - x)) = ∫ x in a..u, (v - p - x) := by
    rcases eq_or_lt_of_le hau with h_eq | h_lt
    · rw [← h_eq, intervalIntegral.integral_same, intervalIntegral.integral_same]
    · have hu_min : u = min b mA := by
        rcases le_or_gt a (min b mA) with ham | ham
        · exact max_eq_right ham
        · exfalso; exact h_lt.ne (max_eq_left ham.le).symm
      have humA : u ≤ mA := hu_min ▸ min_le_right _ _
      have hmA_pos : 0 < mA := lt_of_le_of_lt ha (lt_of_lt_of_le h_lt humA)
      have hvp : 0 ≤ v - p := by
        by_contra hlt'; have h0 : v - p < 0 := not_le.mp hlt'
        have hm0 : mA ≤ 0 := (min_le_right _ _).trans (max_eq_left h0.le).le
        linarith
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hau] at hx
      have hxm : x ≤ v - p :=
        hx.2.trans (humA.trans ((min_le_right _ _).trans (max_eq_right hvp).le))
      exact max_eq_right (sub_nonneg.mpr hxm)
  have h2 : (∫ x in u..b, max 0 (v - p - x)) = 0 := by
    rcases eq_or_lt_of_le hub with h_eq | h_lt
    · rw [h_eq, intervalIntegral.integral_same]
    · have hu_ge_min : min b mA ≤ u := le_max_right _ _
      have hmA_lt_b : mA < b := by
        by_contra hge; exact h_lt.not_ge ((min_eq_left (not_lt.mp hge)).symm ▸ hu_ge_min)
      have hmA_half : max 0 (v - p) ≤ 1 / 2 := by
        by_contra hgt'; have hge : 1 / 2 ≤ max 0 (v - p) := (not_le.mp hgt').le
        have : mA = 1 / 2 := min_eq_left hge
        linarith
      have hmA_eq : mA = max 0 (v - p) := min_eq_right hmA_half
      have hum : mA ≤ u := (min_eq_right hmA_lt_b.le) ▸ hu_ge_min
      have hzero : ∀ x ∈ Set.Icc u b, max 0 (v - p - x) = 0 := fun x hx ↦
        max_eq_left (by linarith [hum.trans hx.1, le_max_right 0 (v - p), hmA_eq])
      rw [intervalIntegral.integral_congr fun x hx ↦ hzero x (Set.uIcc_of_le hub ▸ hx),
        intervalIntegral.integral_zero]
  rw [h1, h2, add_zero]

/-- Exact consumer-surplus integral identity for `csPPVIQ v c q p` holding for all `c > 0`,
`q > 0`, and `p : ℝ`. -/
theorem csPPVIQ_eq_integral {v c q : ℝ} (hc0 : 0 < c) (hq0 : 0 < q) (p : ℝ) :
    csPPVIQ v c q p =
      ∫ x in (0 : ℝ)..1, max (vddIQOptInExpectedUtil v c q p x) (vddOptOutUtil v p x) := by
  let f : ℝ → ℝ := fun x ↦ max (vddIQOptInExpectedUtil v c q p x) (vddOptOutUtil v p x)
  have hf_cont : Continuous f := by
    simp only [f, vddIQOptInExpectedUtil_def, vddOptInUtil_def, vddOptOutUtil_def,
      purchaseUtil1_def, purchaseUtil2_def]
    fun_prop
  have hsplit : (∫ x in (0 : ℝ)..1, f x) = 2 * ∫ x in (0 : ℝ)..(1 / 2), f x := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hf_cont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
    have h2 : (∫ x in (1 / 2 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..(1 / 2), f x := by
      have hc_sub := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := 0) (b := 1 / 2)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, sub_zero] at hc_sub
      rw [← hc_sub]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [f, vddIQOptInExpectedUtil_def, vddOptInUtil_def, vddOptOutUtil_def,
        purchaseUtil1_def, purchaseUtil2_def, sub_sub_cancel, max_comm (1 - x) x,
        max_comm (v - p - (1 - x))]
    linarith
  set d := min (vddXHat v c p) (1 / 2)
  have hd0 : 0 ≤ d := le_min (vddXHat_nonneg v c p) (by norm_num)
  have hd_half : d ≤ 1 / 2 := min_le_right _ _
  have hi_split : (∫ x in (0 : ℝ)..(1 / 2), f x) =
      (∫ x in (0 : ℝ)..d, f x) + ∫ x in d..(1 / 2), f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 d)
      (hf_cont.intervalIntegrable (μ := volume) d (1 / 2))).symm
  have hiff : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      vddOptOutUtil v p x ≤ vddIQOptInExpectedUtil v c q p x ↔
        x ∈ vddAnticipatedOptInSet v c p := by
    intro x hx
    rw [vddIQOptInExpectedUtil_def, ← vddOptOutUtil_le_vddOptInUtil_iff v p hc0 hx]
    constructor
    · intro h; exact le_of_mul_le_mul_left
        (by linarith : q * vddOptOutUtil v p x ≤ q * vddOptInUtil v c x) hq0
    · intro h; nlinarith [mul_le_mul_of_nonneg_left h hq0.le]
  have hf_left : (∫ x in (0 : ℝ)..d, f x) = ∫ x in (0 : ℝ)..d, max 0 (v - p - x) := by
    rcases eq_or_lt_of_le hd0 with hd_zero | hd_pos
    · rw [← hd_zero, intervalIntegral.integral_same, intervalIntegral.integral_same]
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) d)] with x hne hx
      rw [Set.uIoc_of_le hd0] at hx
      have hxd : x < d := lt_of_le_of_ne hx.2 hne
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hxd.le.trans (hd_half.trans (by norm_num))⟩
      have hnot : x ∉ vddAnticipatedOptInSet v c p := by
        rw [vddAnticipatedOptInSet_def]
        split_ifs
        · rintro ⟨hle, _⟩; exact (lt_of_lt_of_le hxd (min_le_left _ _)).not_ge hle
        · exact id
      have hlt : vddIQOptInExpectedUtil v c q p x < vddOptOutUtil v p x :=
        not_le.mp (mt (hiff x hx1).1 hnot)
      have hout : vddOptOutUtil v p x = max 0 (v - p - x) := by
        have hmax : max (v - p - x) (v - p - (1 - x)) = v - p - x :=
          max_eq_left (by linarith [hxd.le.trans hd_half])
        rw [vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def, hmax]
      rw [show f x = vddOptOutUtil v p x from max_eq_right hlt.le, hout]
  have hf_right : (∫ x in d..(1 / 2), f x) =
      q * (∫ x in d..(1 / 2), (v - 1 + x - c)) +
        (1 - q) * (∫ x in d..(1 / 2), max 0 (v - p - x)) := by
    rcases eq_or_lt_of_le hd_half with hd_eq | hd_lt
    · rw [hd_eq, intervalIntegral.integral_same, intervalIntegral.integral_same,
        intervalIntegral.integral_same]; ring
    · have hxhat_lt : vddXHat v c p < 1 / 2 := by
        by_contra hge; exact hd_lt.ne (min_eq_right (not_lt.mp hge))
      have hd_eq : d = vddXHat v c p := min_eq_left hxhat_lt.le
      have hc_opt : ∀ x ∈ Set.uIcc d (1 / 2),
          f x = q * (v - 1 + x - c) + (1 - q) * max 0 (v - p - x) := by
        intro x hx
        rw [Set.uIcc_of_le hd_half] at hx
        have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hd0.trans hx.1, hx.2.trans (by norm_num)⟩
        have hmem : x ∈ vddAnticipatedOptInSet v c p := by
          rw [vddAnticipatedOptInSet_def, ite_eq_left_iff.mpr (fun h ↦ absurd hxhat_lt.le h)]
          exact ⟨hd_eq ▸ hx.1, by linarith [hx.2]⟩
        have hle := (hiff x hx1).2 hmem
        have h1vc : 1 - v + c ≤ x := by
          have hxhat_ge : 1 - v + c ≤ vddXHat v c p := by
            rw [vddXHat_def]; exact (le_max_left _ _).trans (le_max_right _ _)
          exact hxhat_ge.trans (hd_eq ▸ hx.1)
        have hin : vddOptInUtil v c x = v - 1 + x - c := by
          rw [vddOptInUtil_def, max_eq_right (by linarith [hx.2] : x ≤ 1 - x),
            max_eq_right (by linarith : 0 ≤ v - (1 - x))]; ring
        have hout : vddOptOutUtil v p x = max 0 (v - p - x) := by
          have hmax : max (v - p - x) (v - p - (1 - x)) = v - p - x :=
            max_eq_left (by linarith [hx.2])
          rw [vddOptOutUtil_def, purchaseUtil1_def, purchaseUtil2_def, hmax]
        rw [show f x = vddIQOptInExpectedUtil v c q p x from max_eq_left hle,
          vddIQOptInExpectedUtil_def, hin, hout]
      rw [intervalIntegral.integral_congr hc_opt, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x ↦ q * (v - 1 + x - c)).intervalIntegrable
          (μ := volume) d (1 / 2))
        ((by fun_prop : Continuous fun x ↦ (1 - q) * max 0 (v - p - x)).intervalIntegrable
          (μ := volume) d (1 / 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hg_cont : Continuous (fun x : ℝ ↦ max 0 (v - p - x)) := by fun_prop
  have hg_split :
      (∫ x in (0 : ℝ)..(1 / 2), max 0 (v - p - x)) =
        (∫ x in (0 : ℝ)..d, max 0 (v - p - x)) +
          ∫ x in d..(1 / 2), max 0 (v - p - x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 d)
      (hg_cont.intervalIntegrable (μ := volume) d (1 / 2))).symm
  have hm1 := integral_max_zero_sub_of_le (v := v) (p := p) le_rfl (by norm_num) le_rfl
  have hm2 := integral_max_zero_sub_of_le (v := v) (p := p) hd0 hd_half le_rfl
  set mA := min (1 / 2) (max 0 (v - p))
  have hmax_0 : max (0 : ℝ) (min (1 / 2) mA) = mA := by
    rw [min_eq_right (min_le_left _ _), max_eq_right (le_min (by norm_num) (le_max_left 0 _))]
  have hmax_d : max d (min (1 / 2) mA) = max mA d := by
    rw [min_eq_right (min_le_left _ _), max_comm]
  rw [hmax_0] at hm1; rw [hmax_d] at hm2
  rw [csPPVIQ_eq_integral_pieces, ← hm1, ← hm2]
  change _ = ∫ x in (0 : ℝ)..1, f x
  rw [hsplit, hi_split, hf_left, hf_right]
  linarith [hg_split]

/-- Four-state seller gross revenues under `VDD-IQ` at symmetric uniform price `p`. -/
noncomputable def vddIQRevenues (v c q p : ℝ) : FourStateRevenues :=
  ⟨rNDC v, rPPVIQ v c q p, rPNV1IQ v q, rPNV2IQ v q⟩

/-- Bilateral sales-revenue effect `G^{VDD}(q) = r^{PPV}(q) - r^{NDC}` under `VDD-IQ`. -/
noncomputable def gVDDIQ (v c q p : ℝ) : ℝ := salesRevenueEffect (vddIQRevenues v c q p)

theorem gVDDIQ_def (v c q p : ℝ) : gVDDIQ v c q p = rPPVIQ v c q p - rNDC v := by
  simp [gVDDIQ, vddIQRevenues]

/-- Competition-threat effect `T^{VDD}(q) = r^{NDC} - r_2^{PNV}(q)` under `VDD-IQ`. -/
noncomputable def tVDDIQ (v c q p : ℝ) : ℝ := competitionThreatEffect (vddIQRevenues v c q p)

theorem tVDDIQ_def (v c q p : ℝ) : tVDDIQ v c q p = rNDC v - rPNV2IQ v q := by
  simp [tVDDIQ, vddIQRevenues]

/-- Threat elimination `T^{VDD}(q) = 0` under `VDD-IQ` for all `(v, c, q, p)`. -/
@[simp] theorem tVDDIQ_eq_zero (v c q p : ℝ) : tVDDIQ v c q p = 0 := by
  rw [tVDDIQ_def, rPNV2IQ, sub_self]

/-- Platform data value under `VDD-IQ` equals `2 * G^{VDD}(q)` independently of `γ`. -/
theorem platformDataValue_vddIQRevenues (v c q p γ : ℝ) :
    platformDataValue (vddIQRevenues v c q p) γ = 2 * gVDDIQ v c q p := by
  rw [platformDataValue_def, ← gVDDIQ, ← tVDDIQ, tVDDIQ_eq_zero, mul_zero, add_zero]

/-- Sequential full-implementation access-fee schedule `F^{VDD}(q)` under `VDD-IQ`. -/
noncomputable def vddIQFees (v c q p γ : ℝ) : FeeSchedule :=
  fullImplFees (vddIQRevenues v c q p) γ

@[simp] theorem vddIQFees_f1 (v c q p γ : ℝ) :
    (vddIQFees v c q p γ).f1 = (1 - γ) * gVDDIQ v c q p := by
  rw [vddIQFees, fullImplFees_f1, ← gVDDIQ, ← tVDDIQ, tVDDIQ_eq_zero, add_zero]

@[simp] theorem vddIQFees_f2AC (v c q p γ : ℝ) :
    (vddIQFees v c q p γ).f2AC = (1 - γ) * gVDDIQ v c q p := by
  rw [vddIQFees, fullImplFees_f2AC, ← gVDDIQ, ← tVDDIQ, tVDDIQ_eq_zero, add_zero]

@[simp] theorem vddIQFees_f2RE (v c q p γ : ℝ) : (vddIQFees v c q p γ).f2RE = 0 := by
  simp [vddIQFees, vddIQRevenues, rPNV1IQ]

/-- Platform data-service provision predicate under `VDD-IQ` at uniform price `p`. -/
def vddIQProvides (v c q p : ℝ) : Prop := (omegaPPVIQ v c p).Nonempty ∧ 0 ≤ gVDDIQ v c q p

theorem vddIQProvides_iff (v c q p : ℝ) :
    vddIQProvides v c q p ↔ (omegaPPVIQ v c p).Nonempty ∧ 0 ≤ gVDDIQ v c q p := by rfl

/-- Endogenous opt-in set under `VDD-IQ`. -/
noncomputable def omegaVDDIQ (v c q p : ℝ) : Set ℝ :=
  by classical exact if vddIQProvides v c q p then omegaPPVIQ v c p else ∅

/-- Endogenous per-seller gross sales revenue under `VDD-IQ`. -/
noncomputable def rVDDIQ (v c q p : ℝ) : ℝ :=
  by classical exact if vddIQProvides v c q p then rPPVIQ v c q p else rNDC v

theorem rVDDIQ_of_provides {v c q p : ℝ} (h : vddIQProvides v c q p) :
    rVDDIQ v c q p = rPPVIQ v c q p := by
  classical simp only [rVDDIQ, h, ↓reduceIte]

/-- Endogenous per-seller net profit under `VDD-IQ`. -/
noncomputable def piVDDIQ (v c q p γ : ℝ) : ℝ :=
  by classical exact if vddIQProvides v c q p then (1 - γ) * rPNV2IQ v q else piNDC v γ

@[simp] theorem piVDDIQ_eq_piNDC (v c q p γ : ℝ) : piVDDIQ v c q p γ = piNDC v γ := by
  classical simp only [piVDDIQ, rPNV2IQ, piNDC_def, ite_self]

/-- Endogenous total platform profit under `VDD-IQ`. -/
noncomputable def platformProfitVDDIQ (v c q p γ : ℝ) : ℝ :=
  by classical exact
    if vddIQProvides v c q p then
      2 * γ * rPPVIQ v c q p + ((vddIQFees v c q p γ).f1 + (vddIQFees v c q p γ).f2AC)
    else platformProfitNDC v γ

theorem platformProfitVDDIQ_of_provides {v c q p γ : ℝ} (h : vddIQProvides v c q p) :
    platformProfitVDDIQ v c q p γ = platformProfitNDC v γ + 2 * gVDDIQ v c q p := by
  classical
  simp only [platformProfitVDDIQ, h, ↓reduceIte, platformProfitNDC_def, vddIQFees_f1,
    vddIQFees_f2AC, gVDDIQ_def]
  ring

theorem platformProfitVDDIQ_of_not_provides {v c q p γ : ℝ} (h : ¬ vddIQProvides v c q p) :
    platformProfitVDDIQ v c q p γ = platformProfitNDC v γ := by
  classical simp only [platformProfitVDDIQ, h, ↓reduceIte]

/-- Endogenous market coverage under `VDD-IQ`. -/
noncomputable def coverageVDDIQ (v c q p : ℝ) : ℝ :=
  by classical exact if vddIQProvides v c q p then coveragePPVIQ v c q p else coverageNDC v

theorem coverageVDDIQ_of_provides {v c q p : ℝ} (h : vddIQProvides v c q p) :
    coverageVDDIQ v c q p = coveragePPVIQ v c q p := by
  classical simp only [coverageVDDIQ, h, ↓reduceIte]

/-- Endogenous aggregate consumer surplus under `VDD-IQ`. -/
noncomputable def csVDDIQ (v c q p : ℝ) : ℝ :=
  by classical exact if vddIQProvides v c q p then csPPVIQ v c q p else csNDC v

theorem csVDDIQ_of_provides {v c q p : ℝ} (h : vddIQProvides v c q p) :
    csVDDIQ v c q p = csPPVIQ v c q p := by
  classical simp only [csVDDIQ, h, ↓reduceIte]

/-- Endogenous social welfare under `VDD-IQ`. -/
noncomputable def swVDDIQ (v c q p : ℝ) : ℝ :=
  by classical exact if vddIQProvides v c q p then swPPVIQ v c q p else swNDC v

theorem swVDDIQ_of_provides {v c q p : ℝ} (h : vddIQProvides v c q p) :
    swVDDIQ v c q p = swPPVIQ v c q p := by
  classical simp only [swVDDIQ, h, ↓reduceIte]

end UnilateralAndEndogenousVDDIQ

section MDCIQAndProposition14

/-- Seller 2's expected sales revenue in the full-entry unilateral `MDC-IQ` continuation (`PN`)
when seller 1's unidentified uniform price is `p₁` and seller 2 charges `z ≥ 0`. -/
noncomputable def mdcIQUnilateralSeller2Rev (q p₁ z : ℝ) : ℝ :=
  z * (q * max 0 (min 1 ((1 - z) / 2)) + (1 - q) * max 0 (min 1 ((1 + p₁ - z) / 2)))

/-- Seller 1's unidentified expected sales revenue in the full-entry unilateral `MDC-IQ`
continuation (`PN`) when seller 2 charges `p₂` and seller 1 charges `z ≥ 0`. -/
noncomputable def mdcIQUnilateralSeller1Rev (p₂ z : ℝ) : ℝ :=
  z * max 0 (min 1 ((1 + p₂ - z) / 2))

/-- Full-entry pure-strategy rational-expectations equilibrium predicate for the unilateral
`MDC-IQ` subgame (`PN`) with identification probability `q`. -/
def IsMDCIQUnilateralEq (v c q p₁ p₂ : ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1,
    0 ≤ q * (max (v - p₂ - (1 - x)) 0 - c) +
      (1 - q) * max 0 (max (purchaseUtil1 v x p₁) (purchaseUtil2 v x p₂))) ∧
  0 ≤ p₁ ∧ 0 ≤ p₂ ∧
  (∀ z : ℝ, 0 ≤ z → mdcIQUnilateralSeller1Rev p₂ z ≤ mdcIQUnilateralSeller1Rev p₂ p₁) ∧
  (∀ z : ℝ, 0 ≤ z → mdcIQUnilateralSeller2Rev q p₁ z ≤ mdcIQUnilateralSeller2Rev q p₁ p₂)

/-- Constructive witness showing that for every `q ∈ (0, 1]`, unilateral access under `MDC-IQ`
remains informative and generates a strictly positive competition-threat effect
`T^{MDC}(q) = r^{NDC} - R_U^{MDC}(q) = 6q / (3 + q)^2 > 0` (at `v = 5/2`, `c = 1/4`). -/
theorem mdcIQ_exclusive_informative_witness {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let v : ℝ := 5 / 2
    let c : ℝ := 1 / 4
    let p₁ : ℝ := 3 / (3 + q)
    let p₂ : ℝ := (3 - q) / (3 + q)
    let rU : ℝ := mdcIQUnilateralSeller2Rev q p₁ p₂
    IsMDCIQUnilateralEq v c q p₁ p₂ ∧
      rU = (3 - q) ^ 2 / (2 * (3 + q) ^ 2) ∧
      0 < rNDC v - rU ∧
      rNDC v - rU = 6 * q / (3 + q) ^ 2 := by
  dsimp only
  have h3q : 0 < 3 + q := by linarith
  have hp1_pos : 0 < 3 / (3 + q) := div_pos (by norm_num) h3q
  have hp2_pos : 0 < (3 - q) / (3 + q) := div_pos (by linarith) h3q
  have hp1_le : 3 / (3 + q) ≤ 1 := (div_le_one h3q).2 (by linarith)
  have hp2_le : (3 - q) / (3 + q) ≤ 1 := (div_le_one h3q).2 (by linarith)
  have heq : IsMDCIQUnilateralEq (5 / 2) (1 / 4) q (3 / (3 + q)) ((3 - q) / (3 + q)) := by
    refine ⟨fun x hx ↦ ?_, hp1_pos.le, hp2_pos.le, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rcases hx with ⟨hx0, hx1⟩
      have h1 : 0 ≤ max ((5 : ℝ) / 2 - (3 - q) / (3 + q) - (1 - x)) 0 - 1 / 4 := by
        have hpos : 0 ≤ (5 : ℝ) / 2 - (3 - q) / (3 + q) - (1 - x) := by linarith
        rw [max_eq_left hpos]; linarith
      have h2 : 0 ≤ max 0 (max (purchaseUtil1 (5 / 2) x (3 / (3 + q)))
          (purchaseUtil2 (5 / 2) x ((3 - q) / (3 + q)))) := le_max_left 0 _
      exact add_nonneg (mul_nonneg hq0.le h1) (mul_nonneg (by linarith) h2)
    · rw [mdcIQUnilateralSeller1Rev, mdcIQUnilateralSeller1Rev]
      have hmin_p1 : min (1 : ℝ) ((1 + (3 - q) / (3 + q) - 3 / (3 + q)) / 2) =
          3 / (2 * (3 + q)) := by
        have hid : (1 + (3 - q) / (3 + q) - 3 / (3 + q)) / 2 = 3 / (2 * (3 + q)) := by
          field_simp [h3q.ne']; ring
        rw [hid, min_eq_right ((div_le_one (by linarith)).2 (by linarith))]
      rw [hmin_p1, max_eq_right (div_nonneg (by norm_num) (by linarith))]
      have hle_z : max (0 : ℝ) (min 1 ((1 + (3 - q) / (3 + q) - z) / 2)) ≤
          max 0 ((1 + (3 - q) / (3 + q) - z) / 2) :=
        max_le_max_left 0 (min_le_right _ _)
      rcases le_or_gt ((1 + (3 - q) / (3 + q) - z) / 2) 0 with hz0 | hz0
      · rw [max_eq_left hz0] at hle_z
        have h0 : max (0 : ℝ) (min 1 ((1 + (3 - q) / (3 + q) - z) / 2)) = 0 :=
          le_antisymm hle_z (le_max_left 0 _)
        rw [h0, mul_zero]; positivity
      · rw [max_eq_right hz0.le] at hle_z
        have hsq : 0 ≤ (3 - z * (3 + q)) ^ 2 / (2 * (3 + q) ^ 2) := by positivity
        have hid : 3 / (3 + q) * (3 / (2 * (3 + q))) - z * ((1 + (3 - q) / (3 + q) - z) / 2) =
            (3 - z * (3 + q)) ^ 2 / (2 * (3 + q) ^ 2) := by
          field_simp [h3q.ne']; ring
        calc z * max 0 (min 1 ((1 + (3 - q) / (3 + q) - z) / 2))
            ≤ z * ((1 + (3 - q) / (3 + q) - z) / 2) := mul_le_mul_of_nonneg_left hle_z hz
          _ ≤ 3 / (3 + q) * (3 / (2 * (3 + q))) := by linarith
    · rw [mdcIQUnilateralSeller2Rev, mdcIQUnilateralSeller2Rev]
      have hmin1 : min (1 : ℝ) ((1 - (3 - q) / (3 + q)) / 2) = q / (3 + q) := by
        have hid : (1 - (3 - q) / (3 + q)) / 2 = q / (3 + q) := by
          field_simp [h3q.ne']; ring
        rw [hid, min_eq_right ((div_le_one h3q).2 (by linarith))]
      have hmin2 : min (1 : ℝ) ((1 + 3 / (3 + q) - (3 - q) / (3 + q)) / 2) =
          (3 + 2 * q) / (2 * (3 + q)) := by
        have hid : (1 + 3 / (3 + q) - (3 - q) / (3 + q)) / 2 = (3 + 2 * q) / (2 * (3 + q)) := by
          field_simp [h3q.ne']; ring
        rw [hid, min_eq_right ((div_le_one (by linarith)).2 (by linarith))]
      have hcomb_p2 : q * (q / (3 + q)) + (1 - q) * ((3 + 2 * q) / (2 * (3 + q))) =
          (3 - q) / (2 * (3 + q)) := by
        field_simp [h3q.ne']; ring
      rw [hmin1, hmin2, max_eq_right (div_nonneg hq0.le h3q.le),
        max_eq_right (div_nonneg (by linarith) (by linarith)), hcomb_p2]
      have hle1 : max (0 : ℝ) (min 1 ((1 - z) / 2)) ≤ max 0 ((1 - z) / 2) :=
        max_le_max_left 0 (min_le_right _ _)
      have hle2 : max (0 : ℝ) (min 1 ((1 + 3 / (3 + q) - z) / 2)) ≤
          max 0 ((1 + 3 / (3 + q) - z) / 2) :=
        max_le_max_left 0 (min_le_right _ _)
      rcases le_or_gt ((1 - z) / 2) 0 with hz1 | hz1
      · rw [max_eq_left hz1] at hle1
        have h01 : max (0 : ℝ) (min 1 ((1 - z) / 2)) = 0 := le_antisymm hle1 (le_max_left 0 _)
        rw [h01, mul_zero, zero_add]
        rcases le_or_gt ((1 + 3 / (3 + q) - z) / 2) 0 with hz2 | hz2
        · rw [max_eq_left hz2] at hle2
          have h02 : max (0 : ℝ) (min 1 ((1 + 3 / (3 + q) - z) / 2)) = 0 :=
            le_antisymm hle2 (le_max_left 0 _)
          rw [h02, mul_zero, mul_zero]
          exact mul_nonneg hp2_pos.le (div_nonneg (by linarith) (by linarith))
        · rw [max_eq_right hz2.le] at hle2
          have hq_diff : (3 - q) / (3 + q) * ((3 - q) / (2 * (3 + q))) -
              z * ((1 - q) * ((1 + 3 / (3 + q) - z) / 2)) =
              ((3 - q) ^ 2 - (3 + q) * (1 - q) * z * (6 + q - z * (3 + q))) /
                (2 * (3 + q) ^ 2) := by
            field_simp [h3q.ne']; ring
          have hnum_nn : 0 ≤ (3 - q) ^ 2 - (3 + q) * (1 - q) * z * (6 + q - z * (3 + q)) := by
            have hquad : z * (6 + q - z * (3 + q)) ≤ (6 + q) ^ 2 / (4 * (3 + q)) := by
              have hid : (6 + q) ^ 2 / (4 * (3 + q)) - z * (6 + q - z * (3 + q)) =
                  (6 + q - 2 * z * (3 + q)) ^ 2 / (4 * (3 + q)) := by
                field_simp [h3q.ne']; ring
              have : 0 ≤ (6 + q - 2 * z * (3 + q)) ^ 2 / (4 * (3 + q)) := by positivity
              linarith
            have hbound : (3 + q) * (1 - q) * (z * (6 + q - z * (3 + q))) ≤
                (3 + q) * (1 - q) * ((6 + q) ^ 2 / (4 * (3 + q))) :=
              mul_le_mul_of_nonneg_left hquad (mul_nonneg h3q.le (by linarith))
            have hsimp : (3 + q) * (1 - q) * ((6 + q) ^ 2 / (4 * (3 + q))) =
                (1 - q) * (6 + q) ^ 2 / 4 := by
              field_simp [h3q.ne']
            have hdiff2 : (3 - q) ^ 2 - (1 - q) * (6 + q) ^ 2 / 4 =
                q ^ 2 * (15 + q) / 4 := by ring
            have hpos2 : 0 ≤ q ^ 2 * (15 + q) / 4 := by positivity
            linarith
          have hdiv_nn : 0 ≤ ((3 - q) ^ 2 - (3 + q) * (1 - q) * z * (6 + q - z * (3 + q))) /
              (2 * (3 + q) ^ 2) := div_nonneg hnum_nn (by positivity)
          calc z * ((1 - q) * max 0 (min 1 ((1 + 3 / (3 + q) - z) / 2)))
              ≤ z * ((1 - q) * ((1 + 3 / (3 + q) - z) / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle2 (by linarith)) hz
            _ ≤ (3 - q) / (3 + q) * ((3 - q) / (2 * (3 + q))) := by linarith
      · rw [max_eq_right hz1.le] at hle1
        have hz2 : 0 < (1 + 3 / (3 + q) - z) / 2 := by linarith [hp1_pos]
        rw [max_eq_right hz2.le] at hle2
        have hsq : 0 ≤ ((3 - q) - z * (3 + q)) ^ 2 / (2 * (3 + q) ^ 2) := by positivity
        have hid : (3 - q) / (3 + q) * ((3 - q) / (2 * (3 + q))) -
            z * (q * ((1 - z) / 2) + (1 - q) * ((1 + 3 / (3 + q) - z) / 2)) =
            ((3 - q) - z * (3 + q)) ^ 2 / (2 * (3 + q) ^ 2) := by
          field_simp [h3q.ne']; ring
        calc z * (q * max 0 (min 1 ((1 - z) / 2)) +
              (1 - q) * max 0 (min 1 ((1 + 3 / (3 + q) - z) / 2)))
            ≤ z * (q * ((1 - z) / 2) + (1 - q) * ((1 + 3 / (3 + q) - z) / 2)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left hle1 hq0.le)
                  (mul_le_mul_of_nonneg_left hle2 (by linarith))) hz
          _ ≤ (3 - q) / (3 + q) * ((3 - q) / (2 * (3 + q))) := by linarith
  have hrU : mdcIQUnilateralSeller2Rev q (3 / (3 + q)) ((3 - q) / (3 + q)) =
      (3 - q) ^ 2 / (2 * (3 + q) ^ 2) := by
    rw [mdcIQUnilateralSeller2Rev]
    have hmin1 : min (1 : ℝ) ((1 - (3 - q) / (3 + q)) / 2) = q / (3 + q) := by
      have hid : (1 - (3 - q) / (3 + q)) / 2 = q / (3 + q) := by
        field_simp [h3q.ne']; ring
      rw [hid, min_eq_right ((div_le_one h3q).2 (by linarith))]
    have hmin2 : min (1 : ℝ) ((1 + 3 / (3 + q) - (3 - q) / (3 + q)) / 2) =
        (3 + 2 * q) / (2 * (3 + q)) := by
      have hid : (1 + 3 / (3 + q) - (3 - q) / (3 + q)) / 2 = (3 + 2 * q) / (2 * (3 + q)) := by
        field_simp [h3q.ne']; ring
      rw [hid, min_eq_right ((div_le_one (by linarith)).2 (by linarith))]
    rw [hmin1, hmin2, max_eq_right (div_nonneg hq0.le h3q.le),
      max_eq_right (div_nonneg (by linarith) (by linarith))]
    field_simp [h3q.ne']; ring
  have hndc : rNDC (5 / 2) = 1 / 2 := rNDC_ge (by norm_num)
  have hdiff : rNDC (5 / 2) - mdcIQUnilateralSeller2Rev q (3 / (3 + q)) ((3 - q) / (3 + q)) =
      6 * q / (3 + q) ^ 2 := by
    rw [hndc, hrU]; field_simp [h3q.ne']; ring
  exact ⟨heq, hrU, by rw [hdiff]; positivity, hdiff⟩

/-- **Proposition 14**: Robustness to imperfect identification.
For any market parameters `v > 0`, `c > 0`, and identification probability `q ∈ (0, 1]`:
- **(A)** Under MDC, exclusive access can remain informative (`0 < T^{MDC}(q)`), and for any
  four-state revenue profile `R` of an MDC-IQ continuation, the platform provides the data service
  (`0 ≤ platformDataValue R γ`) if and only if `salesRevenueEffect R + (1 - γ) *
  competitionThreatEffect R ≥ 0`.
- **(B)** Under VDD, no consumer discloses under exclusive access, `R_I^{VDD}(q) = R_U^{VDD}(q) =
  r^{NDC}`, and `T^{VDD}(q) = 0`; hence for every symmetric bilateral rational-expectations
  equilibrium `(Ω, p)`, `platformDataValue (vddIQRevenues v c q p) γ = 2 * gVDDIQ v c q p` and
  `vddIQProvides v c q p ↔ 0 ≤ gVDDIQ v c q p ∧ Ω.Nonempty`; in the interior regime
  `1/2 < v < 1` and `c < v - 1/2`, the selected equilibrium satisfies these conditions. -/
theorem prop_imperfect_quality {v c q γ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ((∃ v₀ c₀ p₁ p₂ rU, 0 < v₀ ∧ 0 < c₀ ∧ IsMDCIQUnilateralEq v₀ c₀ q p₁ p₂ ∧
        rU = mdcIQUnilateralSeller2Rev q p₁ p₂ ∧ 0 < rNDC v₀ - rU) ∧
      (∀ R : FourStateRevenues,
        0 ≤ platformDataValue R γ ↔
          0 ≤ salesRevenueEffect R + (1 - γ) * competitionThreatEffect R)) ∧
    ((∀ p₁ p₂ x : ℝ,
        vddIQUnilateralOptInUtil v c q p₁ p₂ x < vddUnilateralOptOutUtil v p₁ p₂ x) ∧
      rPNV1IQ v q = ndcRevenue1 v (pNDC v) (pNDC v) ∧
      rPNV2IQ v q = ndcRevenue2 v (pNDC v) (pNDC v) ∧
      (∀ (Ω : Set ℝ) (p : ℝ), IsVDDIQPPSymmetricREE v c q Ω p →
        Ω = omegaPPVIQ v c p ∧
        tVDDIQ v c q p = 0 ∧
        platformDataValue (vddIQRevenues v c q p) γ = 2 * gVDDIQ v c q p ∧
        (vddIQProvides v c q p ↔ 0 ≤ gVDDIQ v c q p ∧ Ω.Nonempty)) ∧
      (1 / 2 < v → v < 1 → c < v - 1 / 2 →
        let p := vddIQSelectedPrice v c q
        let Ω := Set.Icc (vddIQSelectedD v c q) (1 - vddIQSelectedD v c q)
        IsVDDIQPPSymmetricREE v c q Ω p ∧
        Ω = omegaPPVIQ v c p ∧
        tVDDIQ v c q p = 0 ∧
        platformDataValue (vddIQRevenues v c q p) γ = 2 * gVDDIQ v c q p ∧
        (vddIQProvides v c q p ↔ 0 ≤ gVDDIQ v c q p ∧ Ω.Nonempty))) := by
  refine ⟨⟨?_, fun R ↦ (prop_platform_data_value R γ).2.2⟩,
    fun p₁ p₂ x ↦ vddIQ_unilateral_strict_nondisclosure hc hq0 p₁ p₂ x,
    (rNDC_eq_ndcRevenue1 hv), (rNDC_eq_ndcRevenue2 hv), ?_, ?_⟩
  · rcases mdcIQ_exclusive_informative_witness hq0 hq1 with ⟨heq, _, hpos, _⟩
    exact ⟨5 / 2, 1 / 4, 3 / (3 + q), (3 - q) / (3 + q),
      mdcIQUnilateralSeller2Rev q (3 / (3 + q)) ((3 - q) / (3 + q)),
      by norm_num, by norm_num, heq, rfl, hpos⟩
  · intro Ω p hree
    have hΩ : Ω = omegaPPVIQ v c p := ((isVDDIQPPSymmetricREE_iff v c q Ω p).1 hree).1
    refine ⟨hΩ, tVDDIQ_eq_zero v c q p, platformDataValue_vddIQRevenues v c q p γ, ?_⟩
    rw [vddIQProvides_iff, ← hΩ, and_comm]
  · intro hv0 hv1 hc1
    have hlem := (lemma_vdd_iq_pp_equilibrium hc hq0 hq1).2.2.2 hv0 hv1 hc1
    have hΩ : Set.Icc (vddIQSelectedD v c q) (1 - vddIQSelectedD v c q) =
        omegaPPVIQ v c (vddIQSelectedPrice v c q) :=
      (omegaPPVIQ_of_interior hv1 hc hc1 hq0 hq1).symm
    refine ⟨hlem.1, hΩ, tVDDIQ_eq_zero v c q _,
      platformDataValue_vddIQRevenues v c q _ γ, ?_⟩
    rw [vddIQProvides_iff, ← hΩ, and_comm]

end MDCIQAndProposition14

end Papers.arxiv_2610_22864

end
