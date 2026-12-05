module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.FinitePrevalenceRareMVT
import Mathlib.Analysis.Complex.Exponential

/-!
# Finite-Prevalence Interval Certificates (Appendix A.5 & Table 1)

Certified `Int` fixed-point interval arithmetic (`S = 10^16`) verifying all six finite-prevalence
rows of Table 1 (`0 < q ≤ Q`, `1 ≤ τ = M b ≤ 4`), the point bounds at `q = 1/50, M = 102`,
and the deterministic forms of Theorem 3.1 (`Q = 1/25`) and Corollary A.1 (`Q = 10^{-4}`).
Verified in Lean's kernel via `decide` with zero `native_decide` and standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16845.deltaRare_ge_one_thousandth` / `deltaCommon_ge_fiftieth` /
  `deltaRare_ge_seven_thousandths` / `deltaCommon_ge_nine_two_hundredths` /
  `deltaRare_ge_eleven_thousandths` / `deltaCommon_ge_eleven_two_hundredths`:
  certified interval lower bounds for all six rows of Table 1.
* `Papers.arxiv_2610_16845.deltaRare_point_gt` / `deltaCommon_point_gt`:
  certified point bounds at `q = 1/50, M = 102`.
* `Papers.arxiv_2610_16845.deterministicOracleRisk_gap_rare_thm31` /
  `deterministicOracleRisk_gap_common_thm31` / `deterministicOracleRisk_gap_rare_corA1` /
  `deterministicOracleRisk_gap_common_corA1`: deterministic Theorem 3.1 and Corollary A.1 gaps
  and their stable-rate counterparts.

## Source correspondence

* Section 3.1 (`thm:conference-predictive`, `main.tex:391-406`) and Appendix A.5
  (`sec:predictive-certification`, Table 1, `main.tex:1043-1126`) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

/-! ### Common-Signal Interval Certification (`Δ_C`) -/

private noncomputable def commonLowerBoxReal (b0 b1 w1 a0 a1 t1 : ℝ) : ℝ :=
  min (1 / 8 : ℝ) (w1 * a0 / (2 * (2 - b0 * a0))) +
    (1 / 8 - min (1 / 8 : ℝ) (w1 * a0 / (2 * (2 - b0 * a0)))) *
      Real.exp (-(2 * t1 * a1 / (1 - b1 * a1)))

private lemma commonLowerTerm_box_ge {q τ c0 c1 b0 b1 w1 a0 a1 t1 : ℝ}
    (hb0 : 0 ≤ b0) (hbb0 : b0 ≤ rareVar q) (hbb1 : rareVar q ≤ b1) (hb1 : b1 ≤ 1 / 16)
    (hw1 : 0 ≤ w1) (hww1 : w1 ≤ rareWeight q) (ha0 : 0 ≤ a0) (hac0 : a0 ≤ c0)
    (hcc1 : c0 ≤ c1) (hca1 : c1 ≤ a1) (ha1 : a1 ≤ 1) (hτ0 : 0 ≤ τ) (hτt1 : τ ≤ t1) :
    commonLowerBoxReal b0 b1 w1 a0 a1 t1 ≤ commonLowerTerm q τ c0 c1 := by
  rw [commonLowerBoxReal, commonLowerTerm_def]
  have hb_nn : 0 ≤ rareVar q := hb0.trans hbb0; have hw_nn : 0 ≤ rareWeight q := hw1.trans hww1
  have hc0_nn : 0 ≤ c0 := ha0.trans hac0; have hc1_1 : c1 ≤ 1 := hca1.trans ha1
  have hden_p0 : 0 < 2 * (2 - b0 * a0) := by nlinarith
  have hden_p : 0 < 2 * (2 - rareVar q * c0) := by nlinarith
  have hcap : min (1 / 8 : ℝ) (w1 * a0 / (2 * (2 - b0 * a0))) ≤ cappedCommonNoiseCoeff q c0 := by
    rw [cappedCommonNoiseCoeff_def, commonNoiseCoeff_def]
    refine min_le_min_left _ ((div_le_div_iff₀ hden_p0 hden_p).mpr ?_)
    exact mul_le_mul (mul_le_mul hww1 hac0 ha0 hw_nn)
      (by linarith [mul_le_mul hbb0 hac0 ha0 hb_nn]) hden_p.le (mul_nonneg hw_nn hc0_nn)
  have hden_z1 : 0 < 1 - b1 * a1 := by nlinarith
  have hden_z : 0 < 1 - rareVar q * c1 := by nlinarith
  have hc1_nn : 0 ≤ c1 := hc0_nn.trans hcc1
  have ht1_nn : 0 ≤ t1 := hτ0.trans hτt1
  have ha1_nn : 0 ≤ a1 := hc1_nn.trans hca1
  have hexp : Real.exp (-(2 * t1 * a1 / (1 - b1 * a1))) ≤ commonExpBound q τ c1 := by
    rw [commonExpBound_def, Real.exp_le_exp, neg_le_neg_iff, div_le_div_iff₀ hden_z hden_z1]
    have hnum : 2 * τ * c1 ≤ 2 * t1 * a1 := by
      linarith [mul_le_mul hτt1 hca1 (hc0_nn.trans hcc1) (hτ0.trans hτt1)]
    have hden : 1 - b1 * a1 ≤ 1 - rareVar q * c1 := by
      linarith [mul_le_mul hbb1 hca1 (hc0_nn.trans hcc1) (hb_nn.trans hbb1)]
    exact mul_le_mul hnum hden hden_z1.le (by positivity)
  have hexp1 : Real.exp (-(2 * t1 * a1 / (1 - b1 * a1))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by positivity) hden_z1.le))
  have hp1 : cappedCommonNoiseCoeff q c0 ≤ 1 / 8 :=
    cappedCommonNoiseCoeff_def q c0 ▸ min_le_left _ _
  have h1 : min (1 / 8 : ℝ) (w1 * a0 / (2 * (2 - b0 * a0))) +
      (1 / 8 - min (1 / 8 : ℝ) (w1 * a0 / (2 * (2 - b0 * a0)))) *
        Real.exp (-(2 * t1 * a1 / (1 - b1 * a1))) ≤
      cappedCommonNoiseCoeff q c0 + (1 / 8 - cappedCommonNoiseCoeff q c0) *
        Real.exp (-(2 * t1 * a1 / (1 - b1 * a1))) := by nlinarith
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hp1)))

private noncomputable def upperUBoundReal (b1 w0 t0 : ℝ) : ℝ :=
  let aU := 8 * b1 / t0; let G := aU / (2 - aU / 4); let fb := 16 * b1 ^ 3 * G / t0
  let hStar := (1 / 100 + b1 * G + (64 * b1 ^ 2 / t0) * (1 + G / 4)) / (1 - fb)
  Real.exp (-4) / 8 + G / 8 + (w0 / 2 + b1 * G / 8) * hStar

private lemma finiteUpperU_box_le {q τ b1 w0 t0 : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16) (hbb1 : rareVar q ≤ b1) (hb1 : b1 ≤ 1 / 16)
    (hww0 : rareWeight q ≤ w0) (ht01 : 1 ≤ t0) (ht0τ : t0 ≤ τ) :
    finiteUpperU q τ ≤ upperUBoundReal b1 w0 t0 := by
  dsimp only [upperUBoundReal]
  set aU := 8 * b1 / t0; set G := aU / (2 - aU / 4); set fb := 16 * b1 ^ 3 * G / t0
  set hStar := (1 / 100 + b1 * G + (64 * b1 ^ 2 / t0) * (1 + G / 4)) / (1 - fb)
  have hb_nn : 0 ≤ rareVar q := by rw [rareVar_def]; nlinarith
  have hb1_nn : 0 ≤ b1 := hb_nn.trans hbb1
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one (ht01.trans ht0τ)
  have ht0 : 0 < t0 := lt_of_lt_of_le zero_lt_one ht01
  have haU_le : alphaU q τ ≤ aU :=
    alphaU_def q τ ▸ div_le_div₀ (by positivity) (by linarith) ht0 ht0τ
  have haU_0 : 0 ≤ alphaU q τ := by rw [alphaU_def]; positivity
  have haU1_le : aU ≤ 1 / 2 := by dsimp only [aU]; rw [div_le_iff₀ ht0]; linarith
  have hden_pos : 0 < 2 - aU / 4 := by linarith
  have hG_le : gainG q τ ≤ G :=
    gainG_def q τ ▸ div_le_div₀ (haU_0.trans haU_le) haU_le hden_pos (by linarith)
  have hG_0 : 0 ≤ gainG q τ := by rw [gainG_def]; exact div_nonneg haU_0 (by linarith)
  have hG1_le : G ≤ 4 / 15 := by dsimp only [G]; rw [div_le_iff₀ hden_pos]; linarith
  have h_tau_aU2_le : τ * alphaU q τ ^ 2 ≤ 64 * b1 ^ 2 / t0 := by
    rw [show τ * alphaU q τ ^ 2 = 64 * rareVar q ^ 2 / τ by
      rw [alphaU_def]; field_simp [hτ0.ne']; ring]
    exact div_le_div₀ (by positivity) (by linarith [pow_le_pow_left₀ hb_nn hbb1 2]) ht0 ht0τ
  have h_fb_le : τ * rareVar q * alphaU q τ ^ 2 * gainG q τ / 4 ≤ fb := by
    rw [show τ * rareVar q * alphaU q τ ^ 2 * gainG q τ / 4 = 16 * rareVar q ^ 3 * gainG q τ / τ
      by rw [alphaU_def]; field_simp [hτ0.ne']; ring]
    have hnum : 16 * rareVar q ^ 3 * gainG q τ ≤ 16 * b1 ^ 3 * G := by
      have hm := mul_le_mul (pow_le_pow_left₀ hb_nn hbb1 3) hG_le hG_0 (pow_nonneg hb1_nn 3)
      linarith
    exact div_le_div₀ (by positivity) hnum ht0 ht0τ
  have hfb_le_960 : fb ≤ 1 / 960 := by
    have hb3 : b1 ^ 3 ≤ 1 / 4096 := by
      have h3 := pow_le_pow_left₀ hb1_nn hb1 3; norm_num at h3 ⊢; exact h3
    exact (div_le_iff₀ ht0).mpr
      (by nlinarith [mul_le_mul hb3 hG1_le (hG_0.trans hG_le) (by norm_num)])
  have hmax_le : rareMaxBound q τ ≤ hStar := by
    rw [rareMaxBound_def]
    have hbg : rareVar q * alphaU q τ / (2 - alphaU q τ / 4) ≤ b1 * G := by
      rw [mul_div_assoc, ← gainG_def]; exact mul_le_mul hbb1 hG_le hG_0 hb1_nn
    have := mul_le_mul h_tau_aU2_le (by linarith : 1 + gainG q τ / 4 ≤ 1 + G / 4)
      (by positivity) (by positivity)
    exact div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
  have hmax_nn : 0 ≤ rareMaxBound q τ := by
    rw [rareMaxBound_def]; have : 0 < 2 - alphaU q τ / 4 := by linarith
    exact div_nonneg (add_nonneg (add_nonneg (by norm_num)
      (div_nonneg (mul_nonneg hb_nn haU_0) this.le))
      (mul_nonneg (mul_nonneg hτ0.le (sq_nonneg _)) (by linarith))) (by linarith)
  have hprod : (rareWeight q / 2 + rareVar q * gainG q τ / 8) * rareMaxBound q τ ≤
      (w0 / 2 + b1 * G / 8) * hStar := by
    have hbg : rareVar q * gainG q τ ≤ b1 * G := mul_le_mul hbb1 hG_le hG_0 hb1_nn
    have hw0_nn : 0 ≤ w0 := (rareWeight_nonneg q).trans hww0
    have hG_nn : 0 ≤ G := hG_0.trans hG_le
    exact mul_le_mul (by linarith) hmax_le hmax_nn (by positivity)
  rw [finiteUpperU_def]; linarith [hq0, hq1]

private def evalUpperU? (b1 w0 t0 : ℤ) : Option IVal :=
  let b1I := some (IVal.pt b1); let t0I := some (IVal.pt t0)
  Option.bind (oDiv (oScale 8 b1I) t0I) fun aU ↦
    Option.bind (oDiv (some aU) (oSub (ip 2) (oDiv (some aU) (ip 4)))) fun G ↦
      let b1_sq := oMul b1I b1I; let t_aU2 := oDiv (oScale 64 b1_sq) t0I
      let fb := oDiv (oMul (oScale 16 (oMul b1_sq b1I)) (some G)) t0I
      let hStar := oDiv (oAdd (oAdd (some (IVal.pt (S / 100))) (oMul b1I (some G)))
        (oMul t_aU2 (oAdd (ip 1) (oDiv (some G) (ip 4))))) (oSub (ip 1) fb)
      let t1 := oDiv (oExp (ip 4)) (ip 8); let t2 := oDiv (some G) (ip 8)
      oAdd (oAdd t1 t2) (oMul (oAdd (oHalf (some (IVal.pt w0)))
        (oDiv (oMul b1I (some G)) (ip 8))) hStar)

private lemma evalUpperU?_mem (b1 w0 t0 : ℤ) :
    OMem (evalUpperU? b1 w0 t0)
      (upperUBoundReal ((b1 : ℝ) / Sr) ((w0 : ℝ) / Sr) ((t0 : ℝ) / Sr)) := by
  intro res h; rw [evalUpperU?] at h
  obtain ⟨aU, haU, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
  have mb1 := OMem.of_some (IVal.pt_mem b1); have mt0 := OMem.of_some (IVal.pt_mem t0)
  have maU := OMem.of_some (oDiv_mem (oScale_mem 8 mb1) mt0 aU haU)
  have mG := OMem.of_some (oDiv_mem maU (oSub_mem om2 (oDiv_mem maU om4)) G hG)
  have mbsq := oMul_mem mb1 mb1
  have mp100 : OMem (some (IVal.pt (S / 100))) (1 / 100) := OMem.of_some
    (by have hm := IVal.pt_mem (S / 100)
        rwa [show ((S / 100 : ℤ) : ℝ) / Sr = 1 / 100 by norm_num] at hm)
  have mhStar := oDiv_mem (oAdd_mem (oAdd_mem mp100 (oMul_mem mb1 mG))
    (oMul_mem (oDiv_mem (oScale_mem 64 mbsq) mt0) (oAdd_mem om1 (oDiv_mem mG om4))))
    (oSub_mem om1 (oDiv_mem (oMul_mem (oScale_mem 16 (oMul_mem mbsq mb1)) mG) mt0))
  have mfin := oAdd_mem (oAdd_mem (oDiv_mem (oExp_mem om4) om8) (oDiv_mem mG om8))
    (oMul_mem (oAdd_mem (oHalf_mem (OMem.of_some (IVal.pt_mem w0)))
      (oDiv_mem (oMul_mem mb1 mG) om8)) mhStar) res h
  simpa only [upperUBoundReal, sq, Int.cast_ofNat,
    show ∀ z : ℝ, z ^ 3 = z * z * z from fun z ↦ by ring] using mfin

private def evalCommonDiff? (j0 j1 : ℕ) (q0 q1 t0 t1 : ℤ) : Option IVal :=
  let a0 := some (IVal.rat (j0 : ℤ) 4096); let a1 := some (IVal.rat (j1 : ℤ) 4096)
  let bBox := rareVarBox ⟨q0, q1⟩; let wBox := rareWeightBox ⟨q0, q1⟩
  let p_box := oMinC (S / 8) (oDiv (oMul (some (IVal.pt wBox.lo)) a0)
    (oMul (ip 2) (oSub (ip 2) (oMul (some (IVal.pt bBox.lo)) a0))))
  let z_box := oExp (oDiv (oMul (oMul (ip 2) (some (IVal.pt t1))) a1)
    (oSub (ip 1) (oMul (some (IVal.pt bBox.hi)) a1)))
  oSub (oAdd p_box (oMul (oSub (some (IVal.pt (S / 8))) p_box) z_box))
    (evalUpperU? bBox.hi wBox.hi t0)

private def checkCommonLeaf (j0 j1 : ℕ) (q0 q1 t0 t1 gap : ℤ) : Bool :=
  checkOptLo (evalCommonDiff? j0 j1 q0 q1 t0 t1) gap

private lemma evalCommonDiff?_mem (j0 j1 : ℕ) (q0 q1 t0 t1 : ℤ) :
    OMem (evalCommonDiff? j0 j1 q0 q1 t0 t1)
      (commonLowerBoxReal (((rareVarBox ⟨q0, q1⟩).lo : ℝ) / Sr)
        (((rareVarBox ⟨q0, q1⟩).hi : ℝ) / Sr) (((rareWeightBox ⟨q0, q1⟩).lo : ℝ) / Sr)
        ((j0 : ℝ) / 4096) ((j1 : ℝ) / 4096) ((t1 : ℝ) / Sr) -
        upperUBoundReal (((rareVarBox ⟨q0, q1⟩).hi : ℝ) / Sr)
          (((rareWeightBox ⟨q0, q1⟩).hi : ℝ) / Sr) ((t0 : ℝ) / Sr)) := by
  have ha0 : OMem (some (IVal.rat (j0 : ℤ) 4096)) ((j0 : ℝ) / 4096) := by
    simpa using om_rat (num := (j0 : ℤ)) (by norm_num : (0 : ℤ) < 4096)
  have ha1 : OMem (some (IVal.rat (j1 : ℤ) 4096)) ((j1 : ℝ) / 4096) := by
    simpa using om_rat (num := (j1 : ℤ)) (by norm_num : (0 : ℤ) < 4096)
  have mp8th : OMem (some (IVal.pt (S / 8))) (1 / 8) := OMem.of_some
    (by have hm := IVal.pt_mem (S / 8)
        rwa [show ((S / 8 : ℤ) : ℝ) / Sr = 1 / 8 by norm_num] at hm)
  have mp_box := oMinC_mem (c := S / 8) (oDiv_mem (oMul_mem
    (OMem.of_some (IVal.pt_mem (rareWeightBox ⟨q0, q1⟩).lo)) ha0)
    (oMul_mem om2 (oSub_mem om2 (oMul_mem
      (OMem.of_some (IVal.pt_mem (rareVarBox ⟨q0, q1⟩).lo)) ha0))))
  rw [show ((S / 8 : ℤ) : ℝ) / Sr = 1 / 8 by norm_num] at mp_box
  have mz := oExp_mem (oDiv_mem (oMul_mem (oMul_mem om2 (OMem.of_some (IVal.pt_mem t1))) ha1)
    (oSub_mem om1 (oMul_mem (OMem.of_some (IVal.pt_mem (rareVarBox ⟨q0, q1⟩).hi)) ha1)))
  exact oSub_mem (oAdd_mem mp_box (oMul_mem (oSub_mem mp8th mp_box) mz)) (evalUpperU?_mem _ _ t0)

private lemma checkCommonLeaf_sound {j0 j1 : ℕ} {q0 q1 t0 t1 gap : ℤ}
    (_ : j0 + 1 ≤ j1) (hj1 : j1 ≤ 4096) (hq0 : 0 ≤ q0) (_ : q0 ≤ q1) (hq1 : q1 ≤ S / 16)
    (ht01 : S ≤ t0) (_ : t0 ≤ t1) (hchk : checkCommonLeaf j0 j1 q0 q1 t0 t1 gap = true) :
    ∀ {q τ : ℝ} {j : Fin 4096},
      (⟨q0, q1⟩ : IVal).mem q → (⟨t0, t1⟩ : IVal).mem τ → j0 ≤ j.1 → j.1 + 1 ≤ j1 →
      (gap : ℝ) / Sr ≤
        commonLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) - finiteUpperU q τ := by
  intro q τ j hq hτ hj_lo hj_hi
  have hgap_le := checkOptLo_sound (evalCommonDiff?_mem j0 j1 q0 q1 t0 t1) hchk
  have hb := rareVarBox_mem hq0 hq1 hq; have hw := rareWeightBox_mem hq1 hq
  have hq_nn : 0 ≤ q := (div_nonneg (by exact_mod_cast hq0) Sr_pos.le).trans hq.1
  have hq_16 : q ≤ 1 / 16 := hq.2.trans (div_Sr_le_sixteenth hq1)
  have ht0_ge1 : 1 ≤ (t0 : ℝ) / Sr := one_le_div_Sr ht01
  have ha1_1 : (j1 : ℝ) / 4096 ≤ 1 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hj1 : (j1 : ℝ) ≤ 4096) (by norm_num)).trans_eq
      (by norm_num)
  have hlc := commonLowerTerm_box_ge (div_nonneg (by exact_mod_cast hb.2.1) Sr_pos.le) hb.1.1
    hb.1.2 (div_Sr_le_sixteenth hb.2.2) (div_nonneg (by exact_mod_cast hw.2) Sr_pos.le) hw.1.1
    (div_nonneg (Nat.cast_nonneg j0) (by norm_num))
    (div_le_div_of_nonneg_right (by exact_mod_cast hj_lo : (j0 : ℝ) ≤ j.1) (by norm_num))
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one : (j.1 : ℝ) ≤ j.1 + 1)
      (by norm_num))
    (div_le_div_of_nonneg_right (by exact_mod_cast hj_hi : (j.1 : ℝ) + 1 ≤ j1) (by norm_num)) ha1_1
    (zero_le_one.trans (ht0_ge1.trans hτ.1)) hτ.2
  have hvu := finiteUpperU_box_le hq_nn hq_16 hb.1.2 (div_Sr_le_sixteenth hb.2.2) hw.1.2 ht0_ge1
    hτ.1
  exact hgap_le.trans (sub_le_sub hlc hvu)

private lemma verifyCommon_deltaCommon_box {q0 q1 t0 t1 gap : ℤ} (tree : CertTree)
    (hq0 : 0 ≤ q0) (hq01 : q0 ≤ q1) (hq1 : q1 ≤ S / 16) (ht0 : S ≤ t0) (ht01 : t0 ≤ t1)
    (hchk : verifyTree checkCommonLeaf 0 4096 q0 q1 t0 t1 gap tree = true) :
    ∀ {q τ : ℝ}, (⟨q0, q1⟩ : IVal).mem q → (⟨t0, t1⟩ : IVal).mem τ →
      (gap : ℝ) / Sr ≤ deltaCommon q τ := by
  intro q τ hq hτ; rw [deltaCommon_def, finiteLowerC_def]
  have hle : (gap : ℝ) / Sr + finiteUpperU q τ ≤ (Finset.univ : Finset (Fin 4096)).inf'
      Finset.univ_nonempty fun j ↦
        commonLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) :=
    Finset.le_inf' _ _ fun j _ ↦ by
      have hs := verifyTree_sound checkCommonLeaf (fun g q τ j ↦ (g : ℝ) / Sr ≤
          commonLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) - finiteUpperU q τ)
        (fun h1 h2 h3 h4 h5 h6 h7 h8 ↦ checkCommonLeaf_sound h1 h2 h3 h4 h5 h6 h7 h8)
        tree (by norm_num) le_rfl hq0 hq01 hq1 ht0 ht01 hchk hq hτ (Nat.zero_le j.1) j.isLt
      linarith only [hs]
  linarith only [hle]

/-! ### Verified Branch-and-Bound Certificates and Table 1 Bounds -/

private abbrev L := CertTree.l
private abbrev A := CertTree.a
private abbrev Q := CertTree.q
private abbrev T := CertTree.t
private abbrev a0 := A L L
private abbrev q0 := Q L L
private abbrev t0 := T L L

private def common25Tree : CertTree :=
  A (Q (T (A (Q L (T L a0)) L) (A (Q (T a0 a0) (T a0 a0)) L)) (T (A (Q (T (A L (Q L t0)) a0) (T
  (A (Q t0 (T (A L (Q L t0)) L)) (Q (T a0 L) (T (A (Q t0 (T (A (Q L t0) (Q L (T a0 L))) L)) (Q
  (T a0 L) (T (A (Q L (T (A L q0) L)) (Q t0 (T (A (Q L t0) (Q L t0)) L))) L))) a0))) (A L (Q t0
  (T a0 a0))))) (Q (T a0 L) (T (A (Q (T a0 L) (T (A (Q t0 (T (A (Q L (T a0 L)) (Q L (T a0 L)))
  L)) (Q L (T a0 L))) a0)) (Q L t0)) a0))) (A (Q (T a0 a0) (T (A L (Q t0 (T a0 a0))) (A (Q L t0)
  (Q t0 (T a0 a0))))) L))) L

private def common50Tree : CertTree :=
  A (T (A (Q (T a0 a0) (T (A L (Q L t0)) (A L (Q (T L a0) (T a0 a0))))) (Q L (T a0 L))) (A (Q (T
  (A (Q L t0) (Q (T a0 a0) (T a0 a0))) (A (Q (T a0 a0) (T a0 a0)) (Q (T a0 (A (Q (T L a0) (T L
  a0)) L)) (T a0 (A (Q (T a0 a0) (T a0 a0)) L))))) (T (A (Q (T L a0) (T a0 a0)) (Q (T a0 a0) (T
  a0 (A (Q (T L a0) (T L a0)) L)))) (A (Q (T a0 (A L (Q L (T L a0)))) (T a0 (A L (Q (T L a0) (T
  a0 a0))))) (Q (T (A (Q (T L a0) (T a0 a0)) L) (A (Q (T a0 a0) (T a0 a0)) (Q L t0))) (T (A (Q
  (T a0 a0) (T a0 a0)) (Q L (T L a0))) (A (Q (T a0 a0) (T a0 (A (Q (T L a0) (T a0 a0)) (Q (T L
  a0) (T a0 a0))))) (Q (T a0 a0) (T a0 a0)))))))) (Q L t0))) L

private def common1e4Tree : CertTree :=
  A (T (A (T a0 (A L (T L a0))) L) (A (T (A (T a0 a0) (T a0 (A (T a0 a0) (T L a0)))) (A (T (A L
  (T a0 a0)) (A L (T a0 (A L (T a0 a0))))) (T (A (T a0 (A (T L a0) (T a0 a0))) (T a0 a0)) (A (T
  (A (T a0 a0) (T a0 (A (T L a0) L))) (A (T (A L (T a0 a0)) (A (T a0 a0) (T a0 (A L (T L a0)))))
  (T (A (T a0 a0) (T a0 a0)) (A (T a0 (A (T L a0) (T L a0))) (T a0 a0))))) (T (A (T a0 a0) L) (A
  (T a0 (A (T L a0) L)) L)))))) L)) L

private def commonPtTree : CertTree :=
  A (A (A (A L a0) (A (A a0 (A (A L a0) (A (A L a0) (A a0 (A L a0))))) (A (A (A (A (A a0 a0) (A
  (A L a0) (A a0 a0))) (A (A (A a0 a0) (A (A a0 a0) (A a0 a0))) (A (A (A a0 a0) (A a0 a0)) (A (A
  a0 a0) (A a0 a0))))) (A (A (A (A (A a0 a0) (A a0 a0)) (A (A a0 a0) (A a0 a0))) (A (A (A a0 a0)
  (A a0 a0)) (A (A a0 a0) (A a0 a0)))) (A (A (A a0 a0) (A a0 a0)) (A (A a0 L) a0)))) (A (A (A (A
  a0 a0) a0) (A a0 L)) (A a0 L))))) (A (A (A (A a0 L) L) L) L)) L

private def r20_0 : CertTree :=
  T (A (T (A L t0) a0) (T (A t0 (T (A L t0) (A L q0))) (A (A L t0) (T (A L q0) (A L (Q L
  a0)))))) (A (A L (A L t0)) (A (T (A L t0) (A L t0)) (T (A (T a0 a0) (T (Q L a0) (Q a0 (A L
  t0)))) (A (T a0 (A L q0)) (T (Q a0 (A L t0)) (Q a0 (A L t0)))))))
private def r20_1 : CertTree :=
  A (T (A q0 (Q L a0)) (A q0 (Q L a0))) (T (Q (A q0 (Q L t0)) (A (Q t0 t0) (Q t0 (T (A L q0) (A
  L q0))))) (Q (A q0 (Q L t0)) (A (Q t0 t0) (Q t0 (T (A L q0) (A L q0))))))
private def r20_2 : CertTree :=
  A (A (Q t0 t0) (Q t0 (T a0 a0))) (Q (T (A q0 q0) (A q0 q0)) (T (A (Q t0 (T a0 a0)) (Q t0 (T (A
  L q0) (A L q0)))) (A (Q a0 (A L t0)) (Q t0 (T (Q L a0) (Q L a0))))))
private def r20_3 : CertTree :=
  T (A (Q t0 (T a0 a0)) (Q a0 (A t0 L))) (A (Q t0 (T a0 a0)) (Q a0 a0))
private def r20_4 : CertTree :=
  A (Q (T (A q0 q0) (A q0 q0)) (T (A (Q a0 (A t0 (T q0 L))) (Q t0 (T (Q a0 (A L t0)) (Q a0
  a0)))) (A (Q a0 (A t0 t0)) (Q t0 (T a0 a0))))) (Q (T (A q0 L) a0) (T (A (Q a0 (A (T q0 L) t0))
  (Q L a0)) (A (Q a0 (A t0 L)) q0)))
private def r20_5 : CertTree :=
  A (Q (T (A q0 q0) a0) (T (A (Q a0 (A t0 t0)) (Q a0 (T a0 a0))) (A (Q a0 (A t0 t0)) (Q a0 (A t0
  t0))))) (Q (A t0 t0) (A (T (Q L a0) (Q L a0)) t0))
private def r20_6 : CertTree :=
  Q (A (T (Q a0 a0) (Q a0 a0)) (T (A q0 L) a0)) (A (T (Q (A t0 t0) (A (T (Q L (A L t0)) (Q L
  t0)) (T (Q L (A t0 L)) (Q L a0)))) (Q (A t0 t0) (A (T (Q L a0) (Q L a0)) (T (Q L a0) a0)))) (T
  (A (Q t0 (T a0 a0)) (Q L t0)) (A (Q L t0) q0)))
private def r20_7 : CertTree :=
  T (A (Q t0 t0) (Q t0 (T (A L q0) (Q L a0)))) (A (Q t0 (T a0 a0)) (Q t0 (T (Q L a0) (Q L a0))))
private def r20_8 : CertTree :=
  T (Q (T (A q0 q0) (A q0 q0)) (T (A (Q a0 (A t0 t0)) (Q t0 (T (Q L a0) (Q L a0)))) (A (Q a0 (A
  t0 t0)) (Q t0 (T (Q L a0) q0))))) (Q (T (Q a0 a0) (Q L a0)) (T (A (Q a0 (A t0 q0)) (Q q0 (T q0
  q0))) (A (Q a0 (A q0 q0)) (Q L (Q t0 t0)))))
private def r20_9 : CertTree :=
  T (Q (A (T (Q a0 a0) (A q0 L)) (T a0 L)) (A (T (Q (A t0 L) (A (T (Q L a0) (Q L a0)) (T a0 L)))
  (A (Q t0 (T q0 a0)) (Q L a0))) (T (A q0 L) (A q0 L)))) (A (Q (T a0 a0) (T (A (Q L (A t0 L))
  q0) (A (Q L a0) q0))) (Q a0 (A t0 L)))
private def r20_10 : CertTree :=
  A (T (A (Q t0 (T a0 a0)) (Q t0 (T (Q a0 a0) (Q a0 a0)))) (A (Q t0 (T a0 a0)) (Q t0 (T (Q L a0)
  (Q L a0))))) (T (Q (T (Q L a0) a0) (T (Q a0 (A (Q L a0) a0)) (A (Q L (Q L t0)) (Q L a0)))) (Q
  (A (Q L t0) t0) (A (T (Q L a0) (Q L a0)) (T (Q L a0) q0))))
private def r20_11 : CertTree :=
  A (T (Q (A t0 (Q L t0)) (A (T (A L q0) (A L q0)) (Q t0 (T a0 a0)))) (Q (A (Q L t0) q0) (A (Q
  t0 (T a0 a0)) (Q t0 (T a0 a0))))) (T (Q (A q0 L) (A (Q t0 (T a0 a0)) t0)) (Q (A q0 L) (A (Q t0
  t0) a0)))
private def r20_12 : CertTree :=
  T (A (T (Q (A t0 L) (A (T q0 q0) t0)) (Q a0 (A t0 L))) (T (Q L a0) q0)) (A (T (Q L a0) q0) q0)
private def r20_13 : CertTree :=
  T (A (T (A (T (Q (A (T (A q0 L) a0) t0) (A (T (A (Q L t0) q0) (A q0 L)) (T a0 L))) (Q (A t0 L)
  (A (T a0 a0) t0))) (T (Q a0 (A t0 L)) (Q L a0))) (A (T (A (Q L t0) q0) (A q0 L)) (Q L t0))) (T
  (A (T q0 L) t0) a0)) (A (A (T (A t0 L) a0) t0) a0)
private def rare20Tree : CertTree :=
  A (A r20_0 (T (T (A (T r20_1 r20_2) (T (Q r20_3 (T r20_4 r20_5)) r20_6)) (A (A r20_7 r20_8)
  r20_9)) (A (T r20_10 r20_11) r20_12))) r20_13

private def r50_0 : CertTree :=
  T (A (T (A L t0) a0) (T (A t0 (T (A L t0) a0)) (A a0 (T a0 (A L a0))))) (A (A L (A L t0)) (A
  (T a0 (A L t0)) (T (A t0 (T a0 (A L t0))) (A (T a0 a0) (T (A L t0) (A t0 (T L q0)))))))
private def r50_1 : CertTree :=
  T (A (T (A L a0) (A L a0)) (T (A (T q0 q0) (T (Q a0 (A L (Q L t0))) (Q L (A L (Q L t0))))) (A
  (T (Q L a0) (Q L a0)) (Q t0 (T (A L (Q L t0)) (A L q0)))))) (A (A t0 (T a0 a0)) (T (A (Q t0 (T
  a0 a0)) (Q t0 (T (A L q0) (A L q0)))) (A (Q t0 (T a0 a0)) (Q t0 (T (Q L a0) (Q L a0))))))
private def r50_2 : CertTree :=
  A (T (Q (A (Q L t0) (Q L t0)) (A (Q (T a0 L) (T (A q0 (Q L t0)) (A q0 (Q L t0)))) (Q (T a0 a0)
  (T (A (Q L t0) (Q L t0)) (A (Q L t0) q0))))) (Q (A q0 q0) (A (Q t0 (T (A L q0) a0)) (Q t0 (T
  (A q0 L) a0))))) (A (T (Q q0 (Q a0 (A t0 t0))) (Q L (A (Q L t0) L))) (T (Q L a0) q0))
private def r50_3 : CertTree :=
  A (Q (T (A L q0) a0) (T (A (Q t0 (T a0 a0)) (Q a0 (A t0 t0))) (A (Q t0 (T a0 a0)) (Q a0 (A t0
  L))))) (A (Q t0 (T a0 a0)) (Q L t0))
private def r50_4 : CertTree :=
  A (T (Q (A t0 t0) (A (T (Q L (T a0 L)) (Q L a0)) (T (Q L a0) a0))) (A (Q t0 (T (Q L a0) (Q L
  a0))) (Q t0 (T a0 a0)))) (T (A (Q t0 t0) q0) (A (Q L t0) L))
private def r50_5 : CertTree :=
  T (A (A t0 (T (A L q0) (A L q0))) (T (A (Q t0 (T a0 a0)) (Q t0 (T (Q L a0) (Q L a0)))) (A (Q
  t0 (T a0 a0)) (Q t0 (T (Q L a0) (Q L a0)))))) (A (A (T a0 a0) (T (A L q0) (A q0 (Q L t0)))) (T
  (A (Q t0 (T a0 a0)) (Q t0 (T (Q L a0) (Q L a0)))) (A (Q t0 (T a0 a0)) (Q a0 (A t0 t0)))))
private def r50_6 : CertTree :=
  T (A (T (A (Q t0 (T (Q L a0) a0)) (Q L t0)) (A (Q t0 (T a0 a0)) (Q L a0))) (T (A q0 L) a0)) (A
  (T (A (Q L (A t0 L)) q0) (A (Q L a0) L)) (A t0 L))
private def r50_7 : CertTree :=
  A (T (A (T a0 a0) (T (Q a0 (A L t0)) (Q a0 (A t0 t0)))) (A (T (A L q0) (A L q0)) (T (Q a0 (A
  t0 (Q L t0))) (Q a0 (A (Q L t0) q0))))) (T (T (A (Q t0 (T (Q L a0) q0)) (Q L (A t0 L))) (A (Q
  q0 (Q a0 a0)) (Q L a0))) (A (T (Q a0 (A q0 q0)) (Q a0 (A q0 L))) (T (Q L a0) (Q L a0))))
private def r50_8 : CertTree :=
  A (T (A (T (A q0 (Q L t0)) (A q0 (Q L (Q L t0)))) (T (Q a0 (A (Q L t0) q0)) (Q a0 (A (Q L t0)
  q0)))) (A (T (A (Q L a0) (Q L (Q L t0))) (A (Q L a0) (Q L (Q L t0)))) (Q (T a0 a0) (T (A q0
  q0) (A q0 L))))) (T (A (T (Q L (A q0 L)) (Q L a0)) (T a0 L)) (A (T (A q0 L) a0) a0))
private def r50_9 : CertTree :=
  T (A (T (A (T q0 q0) t0) (A t0 L)) (T a0 L)) (A (T a0 L) L)
private def r50_10 : CertTree :=
  T (A (T (A (T (A (T (A t0 L) (A q0 L)) t0) (A (T a0 L) L)) (T a0 L)) (A (T (A t0 L) a0) L)) (T
  (A t0 L) a0)) (A (A (T a0 L) L) L)
private def rare50Tree : CertTree :=
  A (A r50_0 (T (T (A r50_1 (T (T r50_2 r50_3) r50_4)) (A r50_5 r50_6)) (A (T r50_7 r50_8)
  r50_9))) r50_10

private def r1e4_0 : CertTree :=
  T (A (T a0 a0) (T (A t0 (T a0 a0)) (A a0 (T a0 a0)))) (A (A L a0) (A (T a0 (A L t0)) (T (A t0
  (T a0 a0)) (A (T L a0) (T (A L t0) (A L t0))))))
private def r1e4_1 : CertTree :=
  A (T (A (T a0 a0) (T (A t0 (T (A L t0) a0)) (A t0 (T a0 a0)))) (A (A t0 t0) (T (A t0 (T a0 L))
  (A t0 t0)))) (T (T (A (T (A (T a0 a0) (T a0 a0)) (A (T a0 L) (T a0 L))) (A (T a0 L) t0)) (A (T
  (A t0 a0) (A t0 L)) (A t0 L))) (A (T (A (T a0 L) t0) (A t0 t0)) (T a0 a0)))
private def r1e4_2 : CertTree :=
  A (T (A (A t0 (T L a0)) (T (A t0 t0) (A t0 t0))) (A (A t0 (T a0 a0)) (T (A t0 t0) (A t0 a0))))
  (T (A (T (A t0 L) (A t0 L)) t0) (A (T a0 a0) L))
private def r1e4_3 : CertTree :=
  T (A (A (T (A (T L a0) (T a0 a0)) (A (T a0 a0) (T a0 (A t0 L)))) (T (T (A t0 a0) (A a0 a0)) (A
  (T a0 a0) t0))) (A (T (A t0 L) a0) t0)) (A (A (T (A (T (A L t0) (A L t0)) (T (A t0 L) (A t0
  t0))) (A (T (A a0 t0) (A a0 (T a0 a0))) (T (A t0 a0) (A t0 a0)))) (T (A (T a0 a0) t0) (A (T a0
  a0) L))) (A t0 L))
private def r1e4_4 : CertTree :=
  T (A (T (A (T (A (T a0 L) t0) (A t0 L)) t0) (A (T a0 L) L)) (T a0 L)) (A (A t0 L) L)
private def rare1e4Tree : CertTree :=
  A (A r1e4_0 (T (T r1e4_1 r1e4_2) r1e4_3)) r1e4_4

private def rp_0 : CertTree := A L a0
private def rp_1 : CertTree := a0
private def rp_2 : CertTree := A L a0
private def rp_3 : CertTree := A a0 (A (A L a0) (A (A a0 a0) a0))
private def rp_4 : CertTree := A (A a0 L) L
private def rp_5 : CertTree := A (A a0 L) L
private def rp_6 : CertTree := A a0 L
private def rarePtTree : CertTree :=
  A (A rp_0 (A (A rp_1 (A rp_2 (A rp_3 rp_4))) rp_5)) rp_6

private abbrev q20 : ℤ := S / 20
private abbrev q25 : ℤ := S / 25
private abbrev q40 : ℤ := S / 40
private abbrev q50 : ℤ := S / 50
private abbrev q1e4 : ℤ := S / 10000
private abbrev t19 : ℤ := 19 * S / 16
private abbrev t11 : ℤ := 11 * S / 8
private abbrev t7 : ℤ := 7 * S / 4
private abbrev t5 : ℤ := 5 * S / 2
private abbrev t13 : ℤ := 13 * S / 4
private abbrev t4 : ℤ := 4 * S
private abbrev tPt : ℤ := 102 * 49 * S / 2500
private abbrev gR20 : ℤ := S / 1000
private abbrev gR50 : ℤ := 7 * (S / 1000)
private abbrev gR1e4 : ℤ := 11 * (S / 1000)
private abbrev gC1e4 : ℤ := 11 * (S / 200)
private abbrev gPtR : ℤ := 924721 * (S / 100000000)
private abbrev gPtC : ℤ := 6413801 * (S / 100000000)
private abbrev chkC := verifyTree checkCommonLeaf
private abbrev chkR := verifyTree checkRareLeaf
private abbrev chkR20 (j0 j1 : ℕ) (x0 x1 y0 y1 : ℤ) := chkR j0 j1 x0 x1 y0 y1 gR20
private abbrev chkR50 (j0 j1 : ℕ) (y0 y1 : ℤ) := chkR j0 j1 0 q50 y0 y1 gR50
private abbrev chkR1e4 (j0 j1 : ℕ) (y0 y1 : ℤ) := chkR j0 j1 0 q1e4 y0 y1 gR1e4
private abbrev chkRPt (j0 j1 : ℕ) := chkR j0 j1 q50 q50 tPt tPt gPtR

private lemma cert_common25 : chkC 0 4096 0 q25 S t4 (S / 50) common25Tree = true := by decide
private lemma cert_common50 :
    chkC 0 4096 0 q50 S t4 (9 * (S / 200)) common50Tree = true := by decide
private lemma cert_common1e4 : chkC 0 4096 0 q1e4 S t4 gC1e4 common1e4Tree = true := by decide
private lemma cert_commonPt :
    chkC 0 4096 q50 q50 tPt tPt gPtC commonPtTree = true := by decide
private lemma cert_rare20_fl : checkRareFloorBox 0 q20 S gR20 = true := by decide
private lemma cert_r20_0 : chkR20 0 1024 0 q20 S t4 r20_0 = true := by decide
private lemma cert_r20_1 : chkR20 1024 1536 0 q20 S t11 r20_1 = true := by decide
private lemma cert_r20_2 : chkR20 1024 1536 0 q20 t11 t7 r20_2 = true := by decide
private lemma cert_r20_3 : chkR20 1536 2048 0 q40 S t11 r20_3 = true := by decide
private lemma cert_r20_4 : chkR20 1536 2048 q40 q20 S t19 r20_4 = true := by decide
private lemma cert_r20_5 : chkR20 1536 2048 q40 q20 t19 t11 r20_5 = true := by decide
private lemma cert_r20_6 : chkR20 1536 2048 0 q20 t11 t7 r20_6 = true := by decide
private lemma cert_r20_7 : chkR20 1024 1280 0 q20 t7 t5 r20_7 = true := by decide
private lemma cert_r20_8 : chkR20 1280 1536 0 q20 t7 t5 r20_8 = true := by decide
private lemma cert_r20_9 : chkR20 1536 2048 0 q20 t7 t5 r20_9 = true := by decide
private lemma cert_r20_10 : chkR20 1024 1536 0 q20 t5 t13 r20_10 = true := by decide
private lemma cert_r20_11 : chkR20 1024 1536 0 q20 t13 t4 r20_11 = true := by decide
private lemma cert_r20_12 : chkR20 1536 2048 0 q20 t5 t4 r20_12 = true := by decide
private lemma cert_r20_13 : chkR20 2048 4096 0 q20 S t4 r20_13 = true := by decide
private lemma cert_rare20 : chkR20 0 4096 0 q20 S t4 rare20Tree = true := by
  rw [rare20Tree]
  exact verifyTree_a (verifyTree_a cert_r20_0
    (verifyTree_t (verifyTree_t (verifyTree_a (verifyTree_t cert_r20_1 cert_r20_2)
      (verifyTree_t (verifyTree_q cert_r20_3 (verifyTree_t cert_r20_4 cert_r20_5)) cert_r20_6))
      (verifyTree_a (verifyTree_a cert_r20_7 cert_r20_8) cert_r20_9))
    (verifyTree_a (verifyTree_t cert_r20_10 cert_r20_11) cert_r20_12))) cert_r20_13
private lemma cert_rare50_fl : checkRareFloorBox 0 q50 S gR50 = true := by decide
private lemma cert_r50_0 : chkR50 0 1024 S t4 r50_0 = true := by decide
private lemma cert_r50_1 : chkR50 1024 1536 S t7 r50_1 = true := by decide
private lemma cert_r50_2 : chkR50 1536 2048 S t19 r50_2 = true := by decide
private lemma cert_r50_3 : chkR50 1536 2048 t19 t11 r50_3 = true := by decide
private lemma cert_r50_4 : chkR50 1536 2048 t11 t7 r50_4 = true := by decide
private lemma cert_r50_5 : chkR50 1024 1536 t7 t5 r50_5 = true := by decide
private lemma cert_r50_6 : chkR50 1536 2048 t7 t5 r50_6 = true := by decide
private lemma cert_r50_7 : chkR50 1024 1536 t5 t13 r50_7 = true := by decide
private lemma cert_r50_8 : chkR50 1024 1536 t13 t4 r50_8 = true := by decide
private lemma cert_r50_9 : chkR50 1536 2048 t5 t4 r50_9 = true := by decide
private lemma cert_r50_10 : chkR50 2048 4096 S t4 r50_10 = true := by decide
private lemma cert_rare50 : chkR50 0 4096 S t4 rare50Tree = true := by
  rw [rare50Tree]
  exact verifyTree_a (verifyTree_a cert_r50_0 (verifyTree_t (verifyTree_t (verifyTree_a cert_r50_1
    (verifyTree_t (verifyTree_t cert_r50_2 cert_r50_3) cert_r50_4)) (verifyTree_a cert_r50_5
    cert_r50_6)) (verifyTree_a (verifyTree_t cert_r50_7 cert_r50_8) cert_r50_9))) cert_r50_10
private lemma cert_rare1e4_fl : checkRareFloorBox 0 q1e4 S gR1e4 = true := by decide
private lemma cert_r1e4_0 : chkR1e4 0 1024 S t4 r1e4_0 = true := by decide
private lemma cert_r1e4_1 : chkR1e4 1024 2048 S t7 r1e4_1 = true := by decide
private lemma cert_r1e4_2 : chkR1e4 1024 2048 t7 t5 r1e4_2 = true := by decide
private lemma cert_r1e4_3 : chkR1e4 1024 2048 t5 t4 r1e4_3 = true := by decide
private lemma cert_r1e4_4 : chkR1e4 2048 4096 S t4 r1e4_4 = true := by decide
private lemma cert_rare1e4 : chkR1e4 0 4096 S t4 rare1e4Tree = true := by
  rw [rare1e4Tree]
  exact verifyTree_a (verifyTree_a cert_r1e4_0 (verifyTree_t (verifyTree_t cert_r1e4_1 cert_r1e4_2)
    cert_r1e4_3)) cert_r1e4_4
private lemma cert_rarePt_fl : checkRareFloorBox q50 q50 tPt gPtR = true := by decide
private lemma cert_rp0 : chkRPt 0 1024 rp_0 = true := by decide
private lemma cert_rp1 : chkRPt 1024 1280 rp_1 = true := by decide
private lemma cert_rp2 : chkRPt 1280 1408 rp_2 = true := by decide
private lemma cert_rp3 : chkRPt 1408 1472 rp_3 = true := by decide
private lemma cert_rp4 : chkRPt 1472 1536 rp_4 = true := by decide
private lemma cert_rp5 : chkRPt 1536 2048 rp_5 = true := by decide
private lemma cert_rp6 : chkRPt 2048 4096 rp_6 = true := by decide
private lemma cert_rarePt : chkRPt 0 4096 rarePtTree = true := by
  rw [rarePtTree]
  exact verifyTree_a (verifyTree_a cert_rp0 (verifyTree_a (verifyTree_a cert_rp1
    (verifyTree_a cert_rp2 (verifyTree_a cert_rp3 cert_rp4))) cert_rp5)) cert_rp6

private lemma mem_Icc_of_le {q τ Q : ℝ} {Qz : ℤ} (hQ : (Qz : ℝ) / Sr = Q)
    (hq0 : 0 < q) (hq1 : q ≤ Q) (hτ1 : 1 ≤ τ) (hτ4 : τ ≤ 4) :
    (⟨0, Qz⟩ : IVal).mem q ∧ (⟨S, 4 * S⟩ : IVal).mem τ :=
  ⟨⟨by norm_num; exact hq0.le, hq1.trans_eq hQ.symm⟩,
   ⟨by norm_num [div_self Sr_pos.ne']; exact hτ1, by norm_num; exact hτ4⟩⟩

private lemma rare_gap_of_delta {c q σSq s r : ℝ} {M : ℕ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 16)
    (hσ : 0 < σSq) (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hs0 : 0 ≤ s) (hs1 : s ≤ σSq / 100)
    (hr : r = σSq) (hc : c ≤ deltaRare q ((M : ℝ) * rareVar q)) :
    c * σSq ≤ deterministicOracleRisk .unscaled q σSq s r M -
      deterministicOracleRisk .standardized q σSq s r M ∧
    c * σSq ≤ deterministicStableOracleRisk .unscaled q σSq s r M -
      deterministicStableOracleRisk .standardized q σSq s r M :=
  have hmul : c * σSq ≤ σSq * deltaRare q ((M : ℝ) * rareVar q) := by
    nlinarith [mul_le_mul_of_nonneg_left hc hσ.le]
  ⟨hmul.trans (deterministicOracleRisk_gap_rare hq0 hq1 hσ hτ1 hs0 hs1 hr),
   hmul.trans (deterministicStableOracleRisk_gap_rare hq0 hq1 hσ hτ1 hs0 hs1 hr)⟩

private lemma common_gap_of_delta {c q σSq s r : ℝ} {M : ℕ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 16)
    (hσ : 0 < σSq) (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hs : s = σSq) (hr0 : 0 ≤ r)
    (hr1 : r ≤ σSq / 100) (hc : c ≤ deltaCommon q ((M : ℝ) * rareVar q)) :
    c * σSq ≤ deterministicOracleRisk .standardized q σSq s r M -
      deterministicOracleRisk .unscaled q σSq s r M ∧
    c * σSq ≤ deterministicStableOracleRisk .standardized q σSq s r M -
      deterministicStableOracleRisk .unscaled q σSq s r M :=
  have hmul : c * σSq ≤ σSq * deltaCommon q ((M : ℝ) * rareVar q) := by
    nlinarith [mul_le_mul_of_nonneg_left hc hσ.le]
  ⟨hmul.trans (deterministicOracleRisk_gap_common hq0 hq1 hσ hτ1 hs hr0 hr1),
   hmul.trans (deterministicStableOracleRisk_gap_common hq0 hq1 hσ hτ1 hs hr0 hr1)⟩

/-- Table 1, Row 1: `Δ_R(q, τ) ≥ 1/1000` for `0 < q ≤ 1/20` and `1 ≤ τ ≤ 4`. -/
theorem deltaRare_ge_one_thousandth {q τ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 20)
    (hτ1 : 1 ≤ τ) (hτ4 : τ ≤ 4) : 1 / 1000 ≤ deltaRare q τ := by
  have hm := mem_Icc_of_le (by norm_num : (q20 : ℝ) / Sr = 1 / 20) hq0 hq1 hτ1 hτ4
  exact (by norm_num : (1 : ℝ) / 1000 = (gR20 : ℝ) / Sr) ▸ verifyRare_deltaRare_box rare20Tree
    le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) cert_rare20_fl cert_rare20 hm.1 hm.2

/-- Table 1, Row 2: `Δ_C(q, τ) ≥ 1/50` for `0 < q ≤ 1/25` (`0.04`) and `1 ≤ τ ≤ 4`. -/
theorem deltaCommon_ge_fiftieth {q τ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 25)
    (hτ1 : 1 ≤ τ) (hτ4 : τ ≤ 4) : 1 / 50 ≤ deltaCommon q τ := by
  have hm := mem_Icc_of_le (by norm_num : (q25 : ℝ) / Sr = 1 / 25) hq0 hq1 hτ1 hτ4
  exact (by norm_num : (1 : ℝ) / 50 = ((S / 50 : ℤ) : ℝ) / Sr) ▸ verifyCommon_deltaCommon_box
    common25Tree le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) cert_common25 hm.1 hm.2

/-- Table 1, Row 3: `Δ_R(q, τ) ≥ 7/1000` for `0 < q ≤ 1/50` and `1 ≤ τ ≤ 4`. -/
theorem deltaRare_ge_seven_thousandths {q τ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 50)
    (hτ1 : 1 ≤ τ) (hτ4 : τ ≤ 4) : 7 / 1000 ≤ deltaRare q τ := by
  have hm := mem_Icc_of_le (by norm_num : (q50 : ℝ) / Sr = 1 / 50) hq0 hq1 hτ1 hτ4
  exact (by norm_num : (7 : ℝ) / 1000 = (gR50 : ℝ) / Sr) ▸ verifyRare_deltaRare_box rare50Tree
    le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) cert_rare50_fl cert_rare50 hm.1 hm.2

/-- Table 1, Row 4: `Δ_C(q, τ) ≥ 9/200` for `0 < q ≤ 1/50` and `1 ≤ τ ≤ 4`. -/
theorem deltaCommon_ge_nine_two_hundredths {q τ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 50)
    (hτ1 : 1 ≤ τ) (hτ4 : τ ≤ 4) : 9 / 200 ≤ deltaCommon q τ := by
  have hm := mem_Icc_of_le (by norm_num : (q50 : ℝ) / Sr = 1 / 50) hq0 hq1 hτ1 hτ4
  exact (by norm_num : (9 : ℝ) / 200 = ((9 * (S / 200) : ℤ) : ℝ) / Sr) ▸
    verifyCommon_deltaCommon_box common50Tree le_rfl (by norm_num) (by norm_num) le_rfl
      (by norm_num) cert_common50 hm.1 hm.2

/-- Table 1, Row 5 (Corollary A.1): `Δ_R(q, τ) ≥ 11/1000` for `0 < q ≤ 10^{-4}`, `1 ≤ τ ≤ 4`. -/
theorem deltaRare_ge_eleven_thousandths {q τ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (hτ1 : 1 ≤ τ) (hτ4 : τ ≤ 4) : 11 / 1000 ≤ deltaRare q τ := by
  have hm := mem_Icc_of_le (by norm_num : (q1e4 : ℝ) / Sr = 1 / 10000) hq0 hq1 hτ1 hτ4
  exact (by norm_num : (11 : ℝ) / 1000 = (gR1e4 : ℝ) / Sr) ▸ verifyRare_deltaRare_box rare1e4Tree
    le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) cert_rare1e4_fl cert_rare1e4 hm.1 hm.2

/-- Table 1, Row 6 (Corollary A.1): `Δ_C(q, τ) ≥ 11/200` for `0 < q ≤ 10^{-4}`, `1 ≤ τ ≤ 4`. -/
theorem deltaCommon_ge_eleven_two_hundredths {q τ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (hτ1 : 1 ≤ τ) (hτ4 : τ ≤ 4) : 11 / 200 ≤ deltaCommon q τ := by
  have hm := mem_Icc_of_le (by norm_num : (q1e4 : ℝ) / Sr = 1 / 10000) hq0 hq1 hτ1 hτ4
  exact (by norm_num : (11 : ℝ) / 200 = (gC1e4 : ℝ) / Sr) ▸ verifyCommon_deltaCommon_box
    common1e4Tree le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) cert_common1e4 hm.1 hm.2

/-- Point bound at `q = 1/50, M = 102`: `Δ_R(1/50, 102 b) > 0.0092472`. -/
theorem deltaRare_point_gt :
    (92472 : ℝ) / 10000000 < deltaRare (1 / 50) (102 * rareVar (1 / 50)) := by
  have hq : (⟨q50, q50⟩ : IVal).mem (1 / 50) := ⟨by norm_num, by norm_num⟩
  have hτ : (⟨tPt, tPt⟩ : IVal).mem (102 * rareVar (1 / 50)) := by
    rw [rareVar_def]; constructor <;> norm_num
  exact (by norm_num : (92472 : ℝ) / 10000000 < (gPtR : ℝ) / Sr).trans_le
    (verifyRare_deltaRare_box rarePtTree (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
      cert_rarePt_fl cert_rarePt hq hτ)

/-- Point bound at `q = 1/50, M = 102`: `Δ_C(1/50, 102 b) > 0.0641380`. -/
theorem deltaCommon_point_gt :
    (64138 : ℝ) / 1000000 < deltaCommon (1 / 50) (102 * rareVar (1 / 50)) := by
  have hq : (⟨q50, q50⟩ : IVal).mem (1 / 50) := ⟨by norm_num, by norm_num⟩
  have hτ : (⟨tPt, tPt⟩ : IVal).mem (102 * rareVar (1 / 50)) := by
    rw [rareVar_def]; constructor <;> norm_num
  exact (by norm_num : (64138 : ℝ) / 1000000 < (gPtC : ℝ) / Sr).trans_le
    (verifyCommon_deltaCommon_box commonPtTree (by norm_num) le_rfl (by norm_num) (by norm_num)
      le_rfl cert_commonPt hq hτ)

/-- Deterministic Theorem 3.1 (rare-dominant family): `R_U*(M) - R_S*(M) ≥ σ²/1000` for
`0 < q ≤ 0.04` and `1 ≤ M b ≤ 4`. -/
theorem deterministicOracleRisk_gap_rare_thm31 {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 25) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ σSq / 100) (hr : r = σSq) :
    σSq / 1000 ≤ deterministicOracleRisk .unscaled q σSq s r M -
      deterministicOracleRisk .standardized q σSq s r M :=
  (by ring : σSq / 1000 = 1 / 1000 * σSq) ▸ (rare_gap_of_delta hq0 (hq1.trans (by norm_num)) hσ
    hτ1 hs0 hs1 hr (deltaRare_ge_one_thousandth hq0 (hq1.trans (by norm_num)) hτ1 hτ4)).1

/-- Stable-rate deterministic Theorem 3.1 (rare-dominant family). -/
theorem deterministicStableOracleRisk_gap_rare_thm31 {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 25) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ σSq / 100) (hr : r = σSq) :
    σSq / 1000 ≤ deterministicStableOracleRisk .unscaled q σSq s r M -
      deterministicStableOracleRisk .standardized q σSq s r M :=
  (by ring : σSq / 1000 = 1 / 1000 * σSq) ▸ (rare_gap_of_delta hq0 (hq1.trans (by norm_num)) hσ
    hτ1 hs0 hs1 hr (deltaRare_ge_one_thousandth hq0 (hq1.trans (by norm_num)) hτ1 hτ4)).2

/-- Deterministic Theorem 3.1 (common-dominant family): `R_S*(M) - R_U*(M) ≥ σ²/50` for
`0 < q ≤ 0.04` and `1 ≤ M b ≤ 4`. -/
theorem deterministicOracleRisk_gap_common_thm31 {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 25) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (hs : s = σSq) (hr0 : 0 ≤ r) (hr1 : r ≤ σSq / 100) :
    σSq / 50 ≤ deterministicOracleRisk .standardized q σSq s r M -
      deterministicOracleRisk .unscaled q σSq s r M :=
  (by ring : σSq / 50 = 1 / 50 * σSq) ▸ (common_gap_of_delta hq0 (hq1.trans (by norm_num)) hσ
    hτ1 hs hr0 hr1 (deltaCommon_ge_fiftieth hq0 hq1 hτ1 hτ4)).1

/-- Stable-rate deterministic Theorem 3.1 (common-dominant family). -/
theorem deterministicStableOracleRisk_gap_common_thm31 {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 25) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (hs : s = σSq) (hr0 : 0 ≤ r) (hr1 : r ≤ σSq / 100) :
    σSq / 50 ≤ deterministicStableOracleRisk .standardized q σSq s r M -
      deterministicStableOracleRisk .unscaled q σSq s r M :=
  (by ring : σSq / 50 = 1 / 50 * σSq) ▸ (common_gap_of_delta hq0 (hq1.trans (by norm_num)) hσ
    hτ1 hs hr0 hr1 (deltaCommon_ge_fiftieth hq0 hq1 hτ1 hτ4)).2

/-- Deterministic Corollary A.1 (rare-dominant family): `R_U*(M) - R_S*(M) ≥ 11σ²/1000` for
`0 < q ≤ 10^{-4}` and `1 ≤ M b ≤ 4`. -/
theorem deterministicOracleRisk_gap_rare_corA1 {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ σSq / 100) (hr : r = σSq) :
    11 * σSq / 1000 ≤ deterministicOracleRisk .unscaled q σSq s r M -
      deterministicOracleRisk .standardized q σSq s r M :=
  (by ring : 11 * σSq / 1000 = 11 / 1000 * σSq) ▸ (rare_gap_of_delta hq0 (hq1.trans (by norm_num))
    hσ hτ1 hs0 hs1 hr (deltaRare_ge_eleven_thousandths hq0 hq1 hτ1 hτ4)).1

/-- Stable-rate deterministic Corollary A.1 (rare-dominant family). -/
theorem deterministicStableOracleRisk_gap_rare_corA1 {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ σSq / 100) (hr : r = σSq) :
    11 * σSq / 1000 ≤ deterministicStableOracleRisk .unscaled q σSq s r M -
      deterministicStableOracleRisk .standardized q σSq s r M :=
  (by ring : 11 * σSq / 1000 = 11 / 1000 * σSq) ▸ (rare_gap_of_delta hq0 (hq1.trans (by norm_num))
    hσ hτ1 hs0 hs1 hr (deltaRare_ge_eleven_thousandths hq0 hq1 hτ1 hτ4)).2

/-- Deterministic Corollary A.1 (common-dominant family): `R_S*(M) - R_U*(M) ≥ 11σ²/200` for
`0 < q ≤ 10^{-4}` and `1 ≤ M b ≤ 4`. -/
theorem deterministicOracleRisk_gap_common_corA1 {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (hs : s = σSq) (hr0 : 0 ≤ r) (hr1 : r ≤ σSq / 100) :
    11 * σSq / 200 ≤ deterministicOracleRisk .standardized q σSq s r M -
      deterministicOracleRisk .unscaled q σSq s r M :=
  (by ring : 11 * σSq / 200 = 11 / 200 * σSq) ▸ (common_gap_of_delta hq0 (hq1.trans (by norm_num))
    hσ hτ1 hs hr0 hr1 (deltaCommon_ge_eleven_two_hundredths hq0 hq1 hτ1 hτ4)).1

/-- Stable-rate deterministic Corollary A.1 (common-dominant family). -/
theorem deterministicStableOracleRisk_gap_common_corA1 {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hτ4 : (M : ℝ) * rareVar q ≤ 4)
    (hs : s = σSq) (hr0 : 0 ≤ r) (hr1 : r ≤ σSq / 100) :
    11 * σSq / 200 ≤ deterministicStableOracleRisk .standardized q σSq s r M -
      deterministicStableOracleRisk .unscaled q σSq s r M :=
  (by ring : 11 * σSq / 200 = 11 / 200 * σSq) ▸ (common_gap_of_delta hq0 (hq1.trans (by norm_num))
    hσ hτ1 hs hr0 hr1 (deltaCommon_ge_eleven_two_hundredths hq0 hq1 hτ1 hτ4)).2

end Papers.arxiv_2610_16845
