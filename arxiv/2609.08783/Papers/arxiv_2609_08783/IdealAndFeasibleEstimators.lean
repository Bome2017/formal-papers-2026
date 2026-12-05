module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.AvailabilityFixedSample
public import Papers.arxiv_2609_08783.AvailabilityPoisson
public import Papers.arxiv_2609_08783.BiasAndIdealExistence
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.ErrorMoments
public import Papers.arxiv_2609_08783.ModelAndDesign
public import Papers.arxiv_2609_08783.PolySpace
public import Papers.arxiv_2609_08783.ProjectedPairBias
public import Papers.arxiv_2609_08783.WitnessScreen
public import Papers.arxiv_2609_08783.CertificateBoxes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Ideal, Feasible Witness, and Piecewise Sharp Variance Estimators

Formalizes Sections 3.2--3.3 and Section 2 (`thm:main`) of Dobriban, Mukherjee, Robins, and Wang
(`arXiv:2609.08783v1`): optimal low-regularity bandwidth and rate exponents
(`eq:lr-optimal-bandwidth`), witness-to-ideal inclusion (`lem:enough_good_Q`), the ideal estimator
`idealVarEst` and its risk rate (`prop:ideal_est_lr`), the feasible witness estimator
`feasibleVarEst` and its risk rate (`prop:ideal_est_lr2`), and the main theorem `thm:main`
(`main_feasible_rate`, `sharpVarEst`, and `main_sharp_piecewise`, pairing with
`hoif_covariance_specialization` from `ModelAndDesign.lean`).

## Main declarations

* `Papers.«arxiv-2609.08783».lrOptExp`, `lrRateExp`, `hoifRateExp`, `lr_bandwidth_balance`:
  optimal bandwidth exponent `a_⋆`, low-regularity rate `4(β_b + 1)/(d + 4)`, HOIF rate
  `8β_b/(d + 4β_b)`, and balanced rate bounds.
* `Papers.«arxiv-2609.08783».goodWitnessCells_subset_idealGoodCells`, `enough_good_ideal_cells`:
  witness-to-ideal inclusion and exponential availability of ideal good cells (`lem:enough_good_Q`).
* `Papers.«arxiv-2609.08783».idealVarEst`, `idealVarEst_risk_before_balance`,
  `idealVarEst_risk_exponential`, `prop_ideal_est_lr`: ideal LR estimator and rate.
* `Papers.«arxiv-2609.08783».feasibleVarEst`, `feasibleVarEst_risk_before_balance`,
  `feasibleVarEst_risk_exponential`, `prop_ideal_est_lr2`: feasible witness estimator and rate.
* `Papers.«arxiv-2609.08783».main_feasible_rate`, `sharpVarEst`, `main_sharp_piecewise`:
  Part 1 (feasible rate for all `β_g > 0`) and Part 2 (piecewise sharp rate with HOIF) of
  `thm:main`.

## Source correspondence

* `m.tex`, Section 2 (`thm:main`, `eq:sharp-estimator-definition`, `eq:sharp-smooth-piecewise`,
  lines 242--274) and Appendix A.5 (`thm:main` proof, lines 1621--1661).
* `m.tex`, Sections 3.2--3.3 (`eq:lr-optimal-bandwidth`, `lem:enough_good_Q`,
  `eq:ideal-lr-estimator`, `prop:ideal_est_lr`, `eq:feasible-lr-estimator`, `prop:ideal_est_lr2`,
  lines 523--599, 631--653) and Appendix A.4 (lines 1488--1616).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Optimal bandwidth and rate exponents (`eq:lr-optimal-bandwidth`) -/

/-- Optimal low-regularity bandwidth exponent `a_⋆ = (d - 4 β_b) / (d (d + 4))`
(`eq:lr-optimal-bandwidth`, `m.tex:524`). -/
noncomputable def lrOptExp (β_b : ℝ) (d : ℕ) : ℝ :=
  ((d : ℝ) - 4 * β_b) / ((d : ℝ) * ((d : ℝ) + 4))

lemma lrOptExp_def (β_b : ℝ) (d : ℕ) :
    lrOptExp β_b d = ((d : ℝ) - 4 * β_b) / ((d : ℝ) * ((d : ℝ) + 4)) := by rfl

/-- Low-regularity MSE rate exponent `4 (β_b + 1) / (d + 4)` (`m.tex:259, 596, 651`). -/
noncomputable def lrRateExp (β_b : ℝ) (d : ℕ) : ℝ :=
  4 * (β_b + 1) / ((d : ℝ) + 4)

lemma lrRateExp_def (β_b : ℝ) (d : ℕ) :
    lrRateExp β_b d = 4 * (β_b + 1) / ((d : ℝ) + 4) := by rfl

/-- High-regularity HOIF MSE rate exponent `8 β_b / (d + 4 β_b)` (`m.tex:268`). -/
noncomputable def hoifRateExp (β_b : ℝ) (d : ℕ) : ℝ :=
  8 * β_b / ((d : ℝ) + 4 * β_b)

lemma hoifRateExp_def (β_b : ℝ) (d : ℕ) :
    hoifRateExp β_b d = 8 * β_b / ((d : ℝ) + 4 * β_b) := by rfl

lemma lrOptExp_pos {β_b : ℝ} {d : ℕ} (hd : 0 < d) (hbd : 4 * β_b < d) :
    0 < lrOptExp β_b d :=
  div_pos (sub_pos.mpr hbd) (by have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; positivity)

lemma lrOptExp_lt_inv_d {β_b : ℝ} {d : ℕ} (hd : 0 < d) (hβ : 0 < β_b) :
    lrOptExp β_b d < 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [lrOptExp_def, div_lt_div_iff₀ (by positivity) hd_pos]
  nlinarith

lemma lrRateExp_pos {β_b : ℝ} {d : ℕ} (hβ : 0 < β_b) : 0 < lrRateExp β_b d := by
  rw [lrRateExp_def]; positivity

lemma lrRateExp_gt_closePair {β_b : ℝ} {d : ℕ} (hβ : 1 < β_b) :
    8 / ((d : ℝ) + 4) < lrRateExp β_b d :=
  div_lt_div_of_pos_right (by linarith) (by positivity)

private lemma four_beta_div_add_four_lrOptExp {β_b : ℝ} {d : ℕ} (hd : 0 < d) :
    4 * β_b / (d : ℝ) + 4 * lrOptExp β_b d = lrRateExp β_b d := by
  rw [lrOptExp_def, lrRateExp_def]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd4_ne : (d : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hd_ne, hd4_ne]; ring

private lemma one_sub_d_mul_lrOptExp {β_b : ℝ} {d : ℕ} (hd : 0 < d) :
    1 - (d : ℝ) * lrOptExp β_b d = lrRateExp β_b d := by
  rw [lrOptExp_def, lrRateExp_def]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd4_ne : (d : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hd_ne, hd4_ne]; ring

private lemma cellScale_eq_two_pow (d : ℕ) (lam0 : ℝ) (n : ℕ) :
    cellScale d lam0 n = (2 ^ dyadicScaleExp lam0 n : ℝ) ^ (-(1 : ℝ) / d) := by
  rw [cellScale_def, cellCount_def]; push_cast; rfl

/-- Asymptotic bandwidth and rate balancing lemma for `ε_n ≍ n^{-a_⋆}`
(`eq:lr-optimal-bandwidth`, `m.tex:522--527, 1580--1587, 1616`). -/
theorem lr_bandwidth_balance (c : ModelConstants) {lam0 : ℝ} (hlam : 0 < lam0)
    (hbd : 4 * c.β_b < c.d) {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ}
    (hc_bw : 0 < c_bw) (hC_bw : 0 < C_bw)
    (heps : ∀ᶠ n : ℕ in atTop,
      c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
        eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) :
    Tendsto eps_n atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop ∧
      (∃ C1 > 0, ∀ᶠ n : ℕ in atTop,
        cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 ≤
          C1 * (n : ℝ) ^ (-lrRateExp c.β_b c.d)) ∧
      (∃ C2 > 0, ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * eps_n n ^ c.d)⁻¹ ≤ C2 * (n : ℝ) ^ (-lrRateExp c.β_b c.d)) ∧
      (∀ {c_exp : ℝ}, 0 < c_exp → ∃ C3 > 0, ∀ᶠ n : ℕ in atTop,
        Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d)) ≤
          C3 * (n : ℝ) ^ (-lrRateExp c.β_b c.d)) := by
  have hd : 0 < c.d := by
    exact_mod_cast lt_trans (mul_pos (by norm_num) (lt_trans zero_lt_one c.one_lt_βb)) hbd
  have ha_pos : 0 < lrOptExp c.β_b c.d := lrOptExp_pos hd hbd
  have hr_pos : 0 < lrRateExp c.β_b c.d := lrRateExp_pos (lt_trans zero_lt_one c.one_lt_βb)
  have ht_inv : Tendsto (fun n : ℕ => (n : ℝ) ^ (-lrOptExp c.β_b c.d)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_atTop ha_pos).comp tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ => (n : ℝ) ^ (-lrOptExp c.β_b c.d)) =
        fun n : ℕ => ((n : ℝ) ^ lrOptExp c.β_b c.d)⁻¹ :=
      funext fun n => Real.rpow_neg (Nat.cast_nonneg n) _
    rw [heq]; exact hpow.inv_tendsto_atTop
  have heps_zero : Tendsto eps_n atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht_inv.const_mul C_bw)
      (by filter_upwards [heps, eventually_ge_atTop 1] with n hn hn1
          exact le_trans (mul_nonneg hc_bw.le
            (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _).le) hn.1)
      (heps.mono fun _ hn => hn.2)
  have hlow_rate : ∀ᶠ n : ℕ in atTop,
      c_bw ^ c.d * (n : ℝ) ^ lrRateExp c.β_b c.d ≤ (n : ℝ) * eps_n n ^ c.d := by
    filter_upwards [heps, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hpow_le : (c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) ^ c.d ≤ eps_n n ^ c.d :=
      pow_le_pow_left₀ (mul_pos hc_bw (Real.rpow_pos_of_pos hn_pos _)).le hn.1 c.d
    have hexp_eq : (n : ℝ) * ((n : ℝ) ^ (-lrOptExp c.β_b c.d)) ^ c.d =
        (n : ℝ) ^ lrRateExp c.β_b c.d := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-lrOptExp c.β_b c.d)), ← Real.rpow_mul hn_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1; rw [← one_sub_d_mul_lrOptExp (β_b := c.β_b) hd]; ring
    calc c_bw ^ c.d * (n : ℝ) ^ lrRateExp c.β_b c.d
        = (n : ℝ) * (c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) ^ c.d := by
          rw [← hexp_eq, mul_pow]; ring
      _ ≤ (n : ℝ) * eps_n n ^ c.d := mul_le_mul_of_nonneg_left hpow_le hn_pos.le
  have hscale_top : Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop :=
    tendsto_atTop_mono' atTop hlow_rate
      (((tendsto_rpow_atTop hr_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (pow_pos hc_bw c.d))
  let C1 : ℝ := ((2 * lam0) ^ ((1 : ℝ) / c.d)) ^ (4 * c.β_b) * C_bw ^ 4
  have hterm1 : ∀ᶠ n : ℕ in atTop,
      cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 ≤
        C1 * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
    filter_upwards [heps, eventually_ge_atTop (max 1 (Nat.ceil lam0))] with n hn hnN
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hnN)
    have hlam_n : lam0 ≤ n :=
      (Nat.le_ceil lam0).trans (by exact_mod_cast le_trans (le_max_right _ _) hnN)
    have hβ_nn : 0 ≤ 4 * c.β_b := by linarith [c.one_lt_βb]
    have hH_pow : cellScale c.d lam0 n ^ (4 * c.β_b) ≤
        ((2 * lam0) ^ ((1 : ℝ) / c.d)) ^ (4 * c.β_b) * (n : ℝ) ^ (-(4 * c.β_b / c.d)) := by
      have h1 := Real.rpow_le_rpow (cellScale_pos c.d lam0 n).le
        (cellScale_asymp hd hlam hlam_n).2 hβ_nn
      rw [Real.mul_rpow (Real.rpow_pos_of_pos (by positivity) _).le
        (Real.rpow_pos_of_pos hn_pos _).le, ← Real.rpow_mul hn_pos.le] at h1
      simpa only [show (-(1 : ℝ) / c.d) * (4 * c.β_b) = -(4 * c.β_b / c.d) by ring] using h1
    have heps_nn : 0 ≤ eps_n n :=
      le_trans (mul_nonneg hc_bw.le (Real.rpow_pos_of_pos hn_pos _).le) hn.1
    have heps_pow : eps_n n ^ 4 ≤ C_bw ^ 4 * (n : ℝ) ^ (-(4 * lrOptExp c.β_b c.d)) := by
      have h1 := pow_le_pow_left₀ heps_nn hn.2 4
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-lrOptExp c.β_b c.d)) 4,
        ← Real.rpow_mul hn_pos.le] at h1
      simpa only [Nat.cast_ofNat,
        show -lrOptExp c.β_b c.d * 4 = -(4 * lrOptExp c.β_b c.d) by ring] using h1
    calc cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4
        ≤ (((2 * lam0) ^ ((1 : ℝ) / c.d)) ^ (4 * c.β_b) * (n : ℝ) ^ (-(4 * c.β_b / c.d))) *
            (C_bw ^ 4 * (n : ℝ) ^ (-(4 * lrOptExp c.β_b c.d))) :=
          mul_le_mul hH_pow heps_pow (pow_nonneg heps_nn 4) (by positivity)
      _ = C1 * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
          dsimp only [C1]
          rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos]
          congr 2; rw [← four_beta_div_add_four_lrOptExp (β_b := c.β_b) hd]; ring
  let C2 : ℝ := (c_bw ^ c.d)⁻¹
  have hterm2 : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * eps_n n ^ c.d)⁻¹ ≤ C2 * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
    filter_upwards [hlow_rate, eventually_ge_atTop 1] with n hn_low hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hinv := inv_anti₀ (mul_pos (pow_pos hc_bw c.d) (Real.rpow_pos_of_pos hn_pos _)) hn_low
    rwa [mul_inv (c_bw ^ c.d), ← Real.rpow_neg hn_pos.le] at hinv
  refine ⟨heps_zero, hscale_top, ⟨C1, by positivity, hterm1⟩, ⟨C2, by positivity, hterm2⟩, ?_⟩
  intro c_exp hc_exp
  refine ⟨c_exp⁻¹ * C2, by positivity, ?_⟩
  filter_upwards [hterm2, hscale_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hn2 hpos
  have hx_pos : 0 < c_exp * (n : ℝ) * eps_n n ^ c.d := by rw [mul_assoc]; exact mul_pos hc_exp hpos
  have hexp_le : Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d)) ≤
      (c_exp * (n : ℝ) * eps_n n ^ c.d)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hx_pos (by linarith [Real.add_one_le_exp (c_exp * (n : ℝ) * eps_n n ^ c.d)])
  calc Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d))
      ≤ (c_exp * ((n : ℝ) * eps_n n ^ c.d))⁻¹ := by simpa only [mul_assoc] using hexp_le
    _ = c_exp⁻¹ * ((n : ℝ) * eps_n n ^ c.d)⁻¹ := by rw [mul_inv]
    _ ≤ (c_exp⁻¹ * C2) * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn2 (inv_nonneg.mpr hc_exp.le)

/-! ### 2. Witness-to-ideal inclusion and `lem:enough_good_Q` (`m.tex:560--571, 1488--1504`) -/

/-- Every good `(h, certKappa)`-witness cell has optimal worst-case squared bias at most
`C * (2^r)^{-2 β_b / d} * h^2` (`m.tex:1489--1503`), hence lies in `idealGoodCells`. -/
theorem goodWitnessCells_subset_idealGoodCells (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ C > 0, ∀ (r n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin c.d)) {h : ℝ},
      0 ≤ h → h ≤ 1 →
      goodWitnessCells hd r ψ X (certKappa hd ψ) h certV0 ⊆
        idealGoodCells c hd r ψ X h C ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    feasibleContrastVec_worstCaseCellBias_le c hd ψ (certKappa_pos hd ψ) certV0_pos
  refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀_pos, fun r n X h hh0 hh1 Q hQ => ?_⟩
  have hq : 0 < q := by
    rw [← Fintype.card_fin q, ← Module.finrank_eq_card_basis ψ, finrank_polyDegLeSubmodule]
    exact polyDim_pos _ _
  rcases (isGoodWitnessCell_def hd r ψ Q X (certKappa hd ψ) h certV0).mp
      ((mem_goodWitnessCells_iff hd r ψ X (certKappa hd ψ) h certV0 Q).mp hQ) with
    ⟨hocc, hscr, hne⟩
  let S : Finset (Fin n) := cellIndices hd r Q X
  let X_sub : Fin S.card → EuclideanSpace ℝ (Fin c.d) := fun k => X ((S.orderIsoOfFin rfl k).1)
  have hcard : S.card = q + 2 := by rw [← cellOccupancy_def, hocc]
  have hm_pos : 0 < S.card := by omega
  have hX_cell : ∀ k : Fin S.card, X_sub k ∈ cellSet hd r Q := fun k =>
    (mem_cellIndices_iff hd r Q X _).mp (S.orderIsoOfFin rfl k).2
  have hscr' : certKappa hd ψ ≤ scaledGramMinEig ψ (finsetNormCoords Q S X) := by
    rwa [← finsetNormCoords_cellIndices_comp hd r Q X,
      scaledGramMinEig_comp_cast (cellOccupancy_def hd r Q X)] at hscr
  have hne' : (eligiblePairFinset ψ (finsetNormCoords Q S X) h certV0).Nonempty := by
    rwa [← finsetNormCoords_cellIndices_comp hd r Q X,
      eligiblePairFinset_nonempty_cast_iff (cellOccupancy_def hd r Q X)] at hne
  have hU_eq : finsetNormCoords Q S X = normCoord Q ∘ X_sub :=
    funext fun k => finsetNormCoords_apply Q S X k
  rw [hU_eq] at hscr' hne'
  have ha_mem :
      feasibleContrastVec ψ (normCoord Q ∘ X_sub) (certKappa hd ψ) h certV0 ∈
        idealCellFeasibleSet ψ Q X_sub :=
    (mem_idealCellFeasibleSet_iff ψ Q X_sub _).mpr
      ⟨feasibleContrastVec_unit ψ _ hq hm_pos (certKappa_pos hd ψ) certV0_pos hscr' hne',
       feasibleContrastVec_annihilates ψ _ hq hm_pos (certKappa_pos hd ψ) hscr' hne'⟩
  have hopt_le : idealCellOptVal c ψ Q X_sub ≤
      C₀ ^ 2 * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h ^ 2 :=
    (idealCellOptVal_le_of_mem c ψ Q X_sub ha_mem).trans
      (hC₀ r Q hm_pos X_sub hX_cell hscr' hh0 hh1 hne')
  exact (mem_idealGoodCells_iff c hd r ψ X h (C₀ ^ 2)
    ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) Q).mpr ⟨hocc, hopt_le⟩

private lemma idealGoodCells_fail_subset (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) {C : ℝ}
    (hsub_cells : ∀ (r n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin c.d)) {h : ℝ},
      0 ≤ h → h ≤ 1 →
      goodWitnessCells hd r ψ X (certKappa hd ψ) h certV0 ⊆
        idealGoodCells c hd r ψ X h C ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)))
    {n : ℕ} {eps c₀ c₀' : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1)
    (hc : c₀ * (n : ℝ) * eps ^ c.d ≤ c₀' * (n : ℝ) * eps ^ c.d) :
    {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
      ((idealGoodCells c hd (dyadicScaleExp lam0 n) ψ X eps C
        (cellScale c.d lam0 n)).card : ℝ) < c₀ * (n : ℝ) * eps ^ c.d} ⊆
      {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
        ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X (certKappa hd ψ) eps certV0).card : ℝ) <
          c₀' * (n : ℝ) * eps ^ c.d} := by
  intro X hX
  simp only [Set.mem_ofPred_eq] at hX ⊢
  have hcard :
      (goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X (certKappa hd ψ) eps certV0).card ≤
        (idealGoodCells c hd (dyadicScaleExp lam0 n) ψ X eps C
          (cellScale c.d lam0 n)).card :=
    Finset.card_le_card (by
      rw [cellScale_eq_two_pow]; exact hsub_cells (dyadicScaleExp lam0 n) n X h0 h1)
  exact ((Nat.cast_le (α := ℝ)).mpr hcard |>.trans_lt hX).trans_le hc

private lemma idealGoodCells_fail_le_of_witness (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) {C c₀ : ℝ}
    (hsub_cells : ∀ (r n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin c.d)) {h : ℝ},
      0 ≤ h → h ≤ 1 →
      goodWitnessCells hd r ψ X (certKappa hd ψ) h certV0 ⊆
        idealGoodCells c hd r ψ X h C ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)))
    {eps_n : ℕ → ℝ} (ht_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) (ht_zero : Tendsto eps_n atTop (𝓝 0))
    {bound : ℕ → ℝ}
    (hwit : ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
      (designPiMeasure θ.p n).real
        {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
          ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X
            (certKappa hd ψ) (eps_n n) certV0).card : ℝ) < c₀ * n * eps_n n ^ c.d} ≤
        bound n) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
      (designPiMeasure θ.p n).real
        {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
          ((idealGoodCells c hd (dyadicScaleExp lam0 n) ψ X (eps_n n) C
            (cellScale c.d lam0 n)).card : ℝ) < c₀ * n * eps_n n ^ c.d} ≤
        bound n := by
  have hle1 : ∀ᶠ n : ℕ in atTop, eps_n n ≤ 1 := ht_zero.eventually (eventually_le_nhds zero_lt_one)
  filter_upwards [hwit, ht_nn, hle1] with n hn hnn h1 θ hθ
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by rw [designPiMeasure_def]; infer_instance
  exact (measureReal_mono (idealGoodCells_fail_subset c hd lam0 ψ hsub_cells hnn h1 le_rfl)
    (measure_ne_top _ _)).trans (hn θ hθ)

/-- Exponential availability of ideal good cells `𝒮_n(ε_n, C)` (`lem:enough_good_Q`,
`eq:enough-ideal-good-cells`, `m.tex:560--571, 1488--1504`). -/
theorem enough_good_ideal_cells (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ C > 0, ∀ {eps_n : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) → Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ c₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        (designPiMeasure θ.p n).real
          {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
            ((idealGoodCells c hd (dyadicScaleExp lam0 n) ψ X (eps_n n) C
              (cellScale c.d lam0 n)).card : ℝ) < c₀ * n * eps_n n ^ c.d} ≤
          c₁ * Real.exp (-(c₂ * n * eps_n n ^ c.d)) := by
  obtain ⟨C, hC_pos, hsub_cells⟩ := goodWitnessCells_subset_idealGoodCells c hd ψ
  refine ⟨C, hC_pos, fun {eps_n} ht_nn ht_zero ht_scale => ?_⟩
  obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, hpo⟩ :=
    availability_poisson hd hlam ψ ht_nn ht_zero ht_scale
  exact ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂,
    idealGoodCells_fail_le_of_witness c hd ψ hsub_cells ht_nn ht_zero hpo⟩

/-- Chebyshev availability bound for ideal good cells `𝒮_n(ε_n, C)`
(`eq:ideal-good-event-chebyshev`, `m.tex:1545--1556`). -/
theorem idealGoodCells_availability_chebyshev (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ C > 0, ∀ {eps_n : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) → Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ c₀ > 0, ∃ C_avail > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        (designPiMeasure θ.p n).real
          {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
            ((idealGoodCells c hd (dyadicScaleExp lam0 n) ψ X (eps_n n) C
              (cellScale c.d lam0 n)).card : ℝ) < c₀ * n * eps_n n ^ c.d} ≤
          C_avail / (n * eps_n n ^ c.d) := by
  obtain ⟨C, hC_pos, hsub_cells⟩ := goodWitnessCells_subset_idealGoodCells c hd ψ
  refine ⟨C, hC_pos, fun {eps_n} ht_nn ht_zero ht_scale => ?_⟩
  obtain ⟨c₀, hc₀, C_avail, hC_avail, hcheb⟩ :=
    availability_chebyshev hd hlam ψ ht_nn ht_zero ht_scale
  exact ⟨c₀, hc₀, C_avail, hC_avail,
    idealGoodCells_fail_le_of_witness c hd ψ hsub_cells ht_nn ht_zero hcheb⟩

/-! ### 3. Shared measurability, integrability, and risk integration helpers -/

private lemma measurable_of_finset_partition {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {g : α → γ} (hg : Measurable g) (F : γ → α → β) (hF : ∀ S : γ, Measurable (F S)) :
    Measurable (fun x => F (g x) x) := by
  intro A hA
  have hpre : (fun x => F (g x) x) ⁻¹' A = ⋃ S : γ, (g ⁻¹' {S}) ∩ (F S ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨g x, rfl, h⟩, fun ⟨S, hS, hFA⟩ => hS ▸ hFA⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun S => (hg (measurableSet_singleton S)).inter ((hF S) hA)

private lemma measurable_goodWitnessCells {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (n : ℕ) (κ h v0 : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      goodWitnessCells hd r ψ X κ h v0) := by
  refine measurable_to_countable' fun S => ?_
  have hpre : (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      goodWitnessCells hd r ψ X κ h v0) ⁻¹' {S} =
      (⋂ Q ∈ S, {X | isGoodWitnessCell hd r ψ Q X κ h v0}) ∩
        (⋂ Q ∈ Sᶜ, {X | ¬ isGoodWitnessCell hd r ψ Q X κ h v0}) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_compl, Finset.ext_iff, mem_goodWitnessCells_iff]
    exact ⟨fun hX => ⟨fun Q hQ => (hX Q).mpr hQ, fun Q hQ hm => hQ ((hX Q).mp hm)⟩,
      fun ⟨h1, h2⟩ Q => ⟨fun hm => by_contra fun hn => h2 Q hn hm, fun hQ => h1 Q hQ⟩⟩
  rw [hpre]
  exact (MeasurableSet.biInter S.countable_toSet fun Q _ =>
    measurableSet_isGoodWitnessCell hd r ψ Q n κ h v0).inter
    (MeasurableSet.biInter Sᶜ.countable_toSet fun Q _ =>
      (measurableSet_isGoodWitnessCell hd r ψ Q n κ h v0).compl)

private lemma measurable_cellAvgEst {d n r : ℕ}
    (𝒟 : (Fin n → EuclideanSpace ℝ (Fin d)) → Finset (CellIndex d r)) (h𝒟 : Measurable 𝒟)
    (a_Q : CellIndex d r → (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → ℝ)
    (ha : ∀ Q, Measurable (a_Q Q)) (c₀ eps fallback : ℝ) :
    Measurable (fun ω : SampleSpace d n =>
      let S := 𝒟 ω.1
      if c₀ * (n : ℝ) * eps ^ d ≤ (S.card : ℝ) ∧ 0 < S.card then
        (S.card : ℝ)⁻¹ * ∑ Q ∈ S, (a_Q Q ω.1 ⬝ᵥ ω.2) ^ 2
      else fallback) := by
  refine measurable_of_finset_partition (h𝒟.comp measurable_fst) (fun S (ω : SampleSpace d n) =>
    if c₀ * (n : ℝ) * eps ^ d ≤ (S.card : ℝ) ∧ 0 < S.card then
      (S.card : ℝ)⁻¹ * ∑ Q ∈ S, (a_Q Q ω.1 ⬝ᵥ ω.2) ^ 2
    else fallback) fun S => ?_
  split_ifs
  · refine measurable_const.mul (Finset.measurable_sum S fun Q _ =>
      (Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp ((ha Q).comp measurable_fst)).mul
          ((measurable_pi_apply i).comp measurable_snd)).pow_const 2)
  · exact measurable_const

private lemma measurable_obsShift (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : Measurable f) :
    Measurable (fun ω : SampleSpace d n => (ω.1, fun i => f (ω.1 i) + ω.2 i)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (hf.comp ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd))

private lemma continuous_clipInterval (a b : ℝ) : Continuous (fun z : ℝ => clipInterval a b z) := by
  simp only [clipInterval_def]
  exact continuous_const.min (continuous_const.max continuous_id)

private lemma integrable_sum_pow_four_pi {n : ℕ} {Q : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (Q i)] (hint : ∀ i, Integrable (fun u : ℝ => u ^ 4) (Q i)) :
    Integrable (fun ε : Fin n → ℝ => ∑ i : Fin n, ε i ^ 4) (Measure.pi Q) :=
  integrable_finsetSum Finset.univ fun i _ =>
    (measurePreserving_eval Q i).integrable_comp_of_integrable (hint i)

private lemma integrable_cellAvgEst_sq_sub {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) {n r : ℕ}
    (𝒟 : (Fin n → EuclideanSpace ℝ (Fin c.d)) → Finset (CellIndex c.d r))
    (a_Q : CellIndex c.d r → (Fin n → EuclideanSpace ℝ (Fin c.d)) → Fin n → ℝ)
    (est : SampleSpace c.d n → ℝ) (hmeas : Measurable est)
    (hdom : ∀ x : Fin n → EuclideanSpace ℝ (Fin c.d), (∀ i : Fin n, x i ∈ unitCube c.d) →
      ∀ ε : Fin n → ℝ, est (x, ε) = (c.vMin + c.vMax) / 2 ∨
        (0 < (𝒟 x).card ∧ (∀ Q ∈ 𝒟 x, a_Q Q x ⬝ᵥ a_Q Q x = 1) ∧
          est (x, ε) = ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ ε) ^ 2)) :
    Integrable (fun ω : SampleSpace c.d n =>
      (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2) (jointSampleLaw θ n) := by
  have hθ' := (InTheta_def c θ).mp hθ
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by rw [designPiMeasure_def]; infer_instance
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  let g : SampleSpace c.d n → ℝ := fun ω =>
    (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
  have hg_meas : Measurable g :=
    ((hmeas.comp (measurable_obsShift c.d n θ.f θ.measurable_f)).sub_const θ.sigmaSq).pow_const 2
  let K : ℝ := 2 * (((c.vMax - c.vMin) / 2) ^ 2 +
    (n : ℝ) ^ 2 * (8 * c.L ^ 4) + 8 * (n : ℝ) + c.vMax ^ 2 + 1)
  have hK_pos : 0 < K := by positivity
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin c.d), (∀ i : Fin n, x i ∈ unitCube c.d) →
      ∀ ε : Fin n → ℝ, g (x, ε) ≤ K * (1 + ∑ i : Fin n, ε i ^ 4) := by
    intro x hx_cube ε
    dsimp only [g]
    have hsum_nn : 0 ≤ ∑ i : Fin n, ε i ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
    rcases hdom x hx_cube (fun i => θ.f (x i) + ε i) with hfb | ⟨hcard_pos, hunit, havg⟩
    · rw [hfb]
      have hsub : ((c.vMin + c.vMax) / 2 - θ.sigmaSq) ^ 2 ≤ ((c.vMax - c.vMin) / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
          ⟨by linarith [hθ'.2.2.1, hθ'.2.2.2.1], by linarith [hθ'.2.2.1, hθ'.2.2.2.1]⟩) 2
      have hK_ge : ((c.vMax - c.vMin) / 2) ^ 2 ≤ K := by
        dsimp only [K]
        have h1 : 0 ≤ (n : ℝ) ^ 2 * (8 * c.L ^ 4) + 8 * (n : ℝ) + c.vMax ^ 2 := by positivity
        nlinarith [sq_nonneg ((c.vMax - c.vMin) / 2)]
      nlinarith
    · rw [havg]
      have hcs_y : ∀ Q ∈ 𝒟 x,
          (a_Q Q x ⬝ᵥ (fun i => θ.f (x i) + ε i)) ^ 2 ≤ ∑ i : Fin n, (2 * c.L ^ 2 + 2 * ε i ^ 2) :=
        fun Q hQ => by
          have ha_sq : ∑ i : Fin n, a_Q Q x i ^ 2 = 1 := by simpa [dotProduct, sq] using hunit Q hQ
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a_Q Q x)
            (fun i => θ.f (x i) + ε i)
          rw [ha_sq, one_mul] at hcs
          exact hcs.trans (Finset.sum_le_sum fun i _ => by
            have hf_le : θ.f (x i) ^ 2 ≤ c.L ^ 2 := by
              rw [← sq_abs (θ.f (x i))]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_f_le_of_inTheta hθ (hx_cube i)) 2
            nlinarith [sq_nonneg (θ.f (x i) - ε i)])
      have hcard_ne : ((𝒟 x).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hcard_pos).ne'
      have hest_nn : 0 ≤ ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x,
          (a_Q Q x ⬝ᵥ (fun i => θ.f (x i) + ε i)) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hest_le : ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x,
          (a_Q Q x ⬝ᵥ (fun i => θ.f (x i) + ε i)) ^ 2 ≤
          ∑ i : Fin n, (2 * c.L ^ 2 + 2 * ε i ^ 2) :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcs_y)
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by simp [inv_mul_cancel_left₀ hcard_ne])
      have h2 : (∑ i : Fin n, (2 * c.L ^ 2 + 2 * ε i ^ 2)) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, (2 * c.L ^ 2 + 2 * ε i ^ 2) ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
          (fun i => 2 * c.L ^ 2 + 2 * ε i ^ 2)
      have h3 : ∑ i : Fin n, (2 * c.L ^ 2 + 2 * ε i ^ 2) ^ 2 ≤
          (n : ℝ) * (8 * c.L ^ 4) + 8 * ∑ i : Fin n, ε i ^ 4 := by
        calc ∑ i : Fin n, (2 * c.L ^ 2 + 2 * ε i ^ 2) ^ 2
            ≤ ∑ i : Fin n, (8 * c.L ^ 4 + 8 * ε i ^ 4) := Finset.sum_le_sum fun i _ => by
              nlinarith [sq_nonneg (c.L ^ 2 - ε i ^ 2), show ε i ^ 4 = (ε i ^ 2) ^ 2 by ring,
                show c.L ^ 4 = (c.L ^ 2) ^ 2 by ring]
          _ = (n : ℝ) * (8 * c.L ^ 4) + 8 * ∑ i : Fin n, ε i ^ 4 := by
              simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hL4 : 0 ≤ (n : ℝ) ^ 2 * (8 * c.L ^ 4) := by positivity
      have hest_sq : (((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x,
          (a_Q Q x ⬝ᵥ (fun i => θ.f (x i) + ε i)) ^ 2) ^ 2 ≤
          ((n : ℝ) ^ 2 * (8 * c.L ^ 4) + 8 * (n : ℝ)) * (1 + ∑ i : Fin n, ε i ^ 4) :=
        (pow_le_pow_left₀ hest_nn hest_le 2).trans (h2.trans
          ((mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)).trans (by nlinarith)))
      have hsig_sq : θ.sigmaSq ^ 2 ≤ c.vMax ^ 2 :=
        pow_le_pow_left₀ (c.zero_lt_vMin.le.trans hθ'.2.2.1) hθ'.2.2.2.1 2
      have hK_ge' : 2 * (((n : ℝ) ^ 2 * (8 * c.L ^ 4) + 8 * (n : ℝ)) + c.vMax ^ 2) ≤ K := by
        dsimp only [K]; linarith [sq_nonneg ((c.vMax - c.vMin) / 2)]
      nlinarith [sq_nonneg (((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x,
        (a_Q Q x ⬝ᵥ (fun i => θ.f (x i) + ε i)) ^ 2 + θ.sigmaSq), sq_nonneg c.vMax]
  rw [jointSampleLaw_def]
  refine (Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine (ae_mem_unitCube_and_errorMomentsAt_of_inTheta hθ n).mono fun x ⟨hx_cube, herr⟩ => ?_
    rw [errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
    have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
      θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
    have herr' := fun i => (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i)
    exact ((integrable_const (1 : ℝ)).add
      (integrable_sum_pow_four_pi fun i => (herr' i).2.2.1)).const_mul K |>.mono'
      (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ε => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x hx_cube ε)
  · have hsm : StronglyMeasurable (fun x => ∫ ε, ‖g (x, ε)‖ ∂(errorPiKernel θ.Q n x)) :=
      hg_meas.norm.stronglyMeasurable.integral_kernel_prod_right'
    refine (integrable_const (K * (1 + (n : ℝ) * c.M4))).mono' hsm.aestronglyMeasurable ?_
    refine (ae_mem_unitCube_and_errorMomentsAt_of_inTheta hθ n).mono fun x ⟨hx_cube, herr⟩ => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
    have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
      θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
    have herr' := fun i => (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i)
    have hsum_int := integrable_sum_pow_four_pi (Q := fun i => θ.Q (x i)) fun i => (herr' i).2.2.1
    have hdom_int : Integrable (fun ε : Fin n → ℝ => K * (1 + ∑ i : Fin n, ε i ^ 4))
        (Measure.pi fun i => θ.Q (x i)) :=
      ((integrable_const (1 : ℝ)).add hsum_int).const_mul K
    have hg_int : Integrable (fun ε : Fin n → ℝ => ‖g (x, ε)‖) (Measure.pi fun i => θ.Q (x i)) :=
      hdom_int.mono'
        (hg_meas.norm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ε => by
          rw [norm_norm, Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x hx_cube ε)
    have hmono := integral_mono hg_int hdom_int fun ε => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x hx_cube ε
    have hrhs_eq : ∫ ε, K * (1 + ∑ i : Fin n, ε i ^ 4) ∂(Measure.pi fun i => θ.Q (x i)) =
        K * (1 + ∑ i : Fin n, ∫ u, u ^ 4 ∂(θ.Q (x i))) := by
      have hi4 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun ε : Fin n → ℝ => ε i ^ 4) (Measure.pi fun j => θ.Q (x j)) :=
        fun i _ => (measurePreserving_eval (fun j => θ.Q (x j)) i).integrable_comp_of_integrable
          (herr' i).2.2.1
      rw [integral_const_mul, integral_add (integrable_const _) hsum_int, integral_const,
        probReal_univ, one_smul, integral_finsetSum Finset.univ hi4]
      congr 2; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (measurePreserving_eval (fun j => θ.Q (x j)) i).map_eq]
      have hi_eq : (∫ u : ℝ, u ^ 4 ∂Measure.map (Function.eval i)
          (Measure.pi fun j => θ.Q (x j))) =
          ∫ a : Fin n → ℝ, a i ^ 4 ∂(Measure.pi fun j => θ.Q (x j)) :=
        integral_map (measurable_pi_apply i).aemeasurable
          ((measurable_id' (α := ℝ)).pow_const 4).aestronglyMeasurable
      exact hi_eq.symm
    have hsum_m4 : ∑ i : Fin n, ∫ u, u ^ 4 ∂(θ.Q (x i)) ≤ (n : ℝ) * c.M4 :=
      (Finset.sum_le_sum fun i _ => (herr' i).2.2.2).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    rw [hrhs_eq] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) hK_pos.le)

private lemma quadCellAvg_uncond_mse_le {c : ModelConstants} (hd : 0 < c.d)
    {θ : RegressionParam c.d} (hθ : InTheta c θ) {n r q : ℕ}
    (𝒟 : (Fin n → EuclideanSpace ℝ (Fin c.d)) → Finset (CellIndex c.d r))
    (h𝒟_card : Measurable (fun x => (𝒟 x).card))
    (a_Q : CellIndex c.d r → (Fin n → EuclideanSpace ℝ (Fin c.d)) → Fin n → ℝ)
    (est : SampleSpace c.d n → ℝ) {B_n m_n p_fail : ℝ} (hBn : 0 ≤ B_n) (hm_pos : 0 < m_n)
    (hF_int : Integrable (fun ω : SampleSpace c.d n =>
      (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2) (jointSampleLaw θ n))
    (hfail : (designPiMeasure θ.p n).real {x | ((𝒟 x).card : ℝ) < m_n} ≤ p_fail)
    (hest_good : ∀ x, m_n ≤ ((𝒟 x).card : ℝ) → ∀ y,
      est (x, y) = ((𝒟 x).card : ℝ)⁻¹ * ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ y) ^ 2)
    (hest_fail : ∀ x, ((𝒟 x).card : ℝ) < m_n → ∀ y, est (x, y) = (c.vMin + c.vMax) / 2)
    (hcells : ∀ x, (∀ i : Fin n, x i ∈ unitCube c.d) → m_n ≤ ((𝒟 x).card : ℝ) → ∀ Q ∈ 𝒟 x,
      cellOccupancy hd r Q x = q + 2 ∧ (∀ i ∉ cellIndices hd r Q x, a_Q Q x i = 0) ∧
        a_Q Q x ⬝ᵥ a_Q Q x = 1 ∧ (a_Q Q x ⬝ᵥ (fun i => θ.f (x i))) ^ 2 ≤ B_n) :
    ∫ ω : SampleSpace c.d n,
        (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) ≤
      B_n ^ 2 + (8 * c.vMax * c.L ^ 2 * ((q : ℝ) + 2) + 4 * c.M4) / m_n +
        ((c.vMax - c.vMin) / 2) ^ 2 * p_fail := by
  have hθ' := (InTheta_def c θ).mp hθ
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by rw [designPiMeasure_def]; infer_instance
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  let P := designPiMeasure θ.p n
  let F : SampleSpace c.d n → ℝ := fun ω =>
    (est (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
  let S_fail : Set (Fin n → EuclideanSpace ℝ (Fin c.d)) := {x | ((𝒟 x).card : ℝ) < m_n}
  have hS_fail_meas : MeasurableSet S_fail :=
    measurableSet_lt (measurable_from_top.comp h𝒟_card) measurable_const
  let B_good : ℝ := B_n ^ 2 + (8 * c.vMax * c.L ^ 2 * ((q : ℝ) + 2) + 4 * c.M4) / m_n
  let B_fail : ℝ := ((c.vMax - c.vMin) / 2) ^ 2
  have hae_le : ∀ᵐ x ∂P, condExpGivenX θ F x ≤ B_good + S_fail.indicator (fun _ => B_fail) x := by
    refine (ae_mem_unitCube_and_errorMomentsAt_of_inTheta hθ n).mono fun x ⟨hx_cube, herr⟩ => ?_
    by_cases hx : x ∈ S_fail
    · rw [Set.indicator_of_mem hx]
      have hpt_fail : ∀ ε : Fin n → ℝ, F (x, ε) ≤ B_fail := fun ε => by
        dsimp only [F, B_fail]; rw [hest_fail x hx, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
          ⟨by linarith [hθ'.2.2.1, hθ'.2.2.2.1], by linarith [hθ'.2.2.1, hθ'.2.2.2.1]⟩) 2
      have : IsProbabilityMeasure (errorPiKernel θ.Q n x) := inferInstance
      have hint_fail : condExpGivenX θ F x ≤ B_fail := by
        rw [condExpGivenX_def]
        calc ∫ ε, F (x, ε) ∂(errorPiKernel θ.Q n x)
            ≤ ∫ _ε, B_fail ∂(errorPiKernel θ.Q n x) := by
              by_cases hint : Integrable (fun ε => F (x, ε)) (errorPiKernel θ.Q n x)
              · exact integral_mono hint (integrable_const B_fail) hpt_fail
              · rw [integral_undef hint]; exact integral_nonneg fun _ => sq_nonneg _
          _ = B_fail := by rw [integral_const, probReal_univ, one_smul]
      have hvmax_nn : 0 ≤ c.vMax := c.zero_lt_vMin.le.trans c.vMin_le_vMax
      have hM4_nn : 0 ≤ c.M4 := c.zero_lt_M4.le
      have hL_nn : 0 ≤ c.L := c.zero_lt_L.le
      have hBg_nn : 0 ≤ B_good := by dsimp only [B_good]; positivity
      linarith
    · have hx_ge : m_n ≤ ((𝒟 x).card : ℝ) := not_lt.mp hx
      rw [Set.indicator_of_notMem hx, add_zero, condExpGivenX_def]
      have hcond_eq : (fun ε : Fin n → ℝ => F (x, ε)) = fun ε =>
          ((((𝒟 x).card : ℝ)⁻¹ *
            ∑ Q ∈ 𝒟 x, (a_Q Q x ⬝ᵥ (fun i => θ.f (x i) + ε i)) ^ 2) - θ.sigmaSq) ^ 2 :=
        funext fun ε => by dsimp only [F]; rw [hest_good x hx_ge]
      rw [hcond_eq]
      exact cell_average_cond_mse_le c hd hθ 𝒟 a_Q hBn hm_pos x hx_cube herr hx_ge
        (hcells x hx_cube hx_ge)
  have hF_int' : Integrable F ((designPiMeasure θ.p n) ⊗ₘ errorPiKernel θ.Q n) := by
    rwa [← jointSampleLaw_def]
  have hcond_int : Integrable (condExpGivenX θ F) P := by
    have hce_eq : condExpGivenX θ F =
        fun x => ∫ ε, F (x, ε) ∂(errorPiKernel θ.Q n x) := funext fun x => condExpGivenX_def θ F x
    rw [hce_eq]; exact hF_int'.integral_compProd
  have hrhs_int : Integrable (fun x => B_good + S_fail.indicator (fun _ => B_fail) x) P :=
    (integrable_const B_good).add ((integrable_const B_fail).indicator hS_fail_meas)
  calc ∫ ω : SampleSpace c.d n, F ω ∂(jointSampleLaw θ n)
      = ∫ x, condExpGivenX θ F x ∂P := integral_jointSampleLaw_eq θ hF_int
    _ ≤ ∫ x, (B_good + S_fail.indicator (fun _ => B_fail) x) ∂P :=
        integral_mono_ae hcond_int hrhs_int hae_le
    _ = B_good + B_fail * P.real S_fail := by
        rw [integral_add (integrable_const B_good)
          ((integrable_const B_fail).indicator hS_fail_meas),
          integral_const, probReal_univ, one_smul,
          integral_indicator_const B_fail hS_fail_meas, smul_eq_mul, mul_comm]
    _ ≤ B_good + B_fail * p_fail := by gcongr

private lemma cellAvgEst_both_risks (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (𝒟 : ∀ n, ℝ → (Fin n → EuclideanSpace ℝ (Fin c.d)) →
      Finset (CellIndex c.d (dyadicScaleExp lam0 n)))
    (h𝒟_card : ∀ n eps, Measurable fun x => (𝒟 n eps x).card)
    (a_Q : ∀ n, ℝ → CellIndex c.d (dyadicScaleExp lam0 n) →
      (Fin n → EuclideanSpace ℝ (Fin c.d)) → Fin n → ℝ)
    (est : ℝ → ∀ n, ℝ → SampleSpace c.d n → ℝ) {C_B : ℝ} (hC_B : 0 < C_B)
    (hest_def : ∀ c₀ n eps ω,
      let S := 𝒟 n eps ω.1
      est c₀ n eps ω =
        if c₀ * (n : ℝ) * eps ^ c.d ≤ (S.card : ℝ) ∧ 0 < S.card then
          (S.card : ℝ)⁻¹ * ∑ Q ∈ S, (a_Q n eps Q ω.1 ⬝ᵥ ω.2) ^ 2
        else (c.vMin + c.vMax) / 2)
    (hint : ∀ c₀ n eps, 0 ≤ eps → eps ≤ 1 → ∀ {θ : RegressionParam c.d}, InTheta c θ →
      Integrable (fun ω : SampleSpace c.d n =>
        (est c₀ n eps (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2)
        (jointSampleLaw θ n))
    (hcell_ok : ∀ n eps, 0 ≤ eps → eps ≤ 1 →
      ∀ x : Fin n → EuclideanSpace ℝ (Fin c.d), ∀ Q ∈ 𝒟 n eps x,
        cellOccupancy hd (dyadicScaleExp lam0 n) Q x = q + 2 ∧
        (∀ i ∉ cellIndices hd (dyadicScaleExp lam0 n) Q x, a_Q n eps Q x i = 0) ∧
        a_Q n eps Q x ⬝ᵥ a_Q n eps Q x = 1)
    (hcell_bias : ∀ n eps, 0 ≤ eps → eps ≤ 1 →
      ∀ x : Fin n → EuclideanSpace ℝ (Fin c.d),
      ∀ {θ : RegressionParam c.d}, InTheta c θ → ∀ Q ∈ 𝒟 n eps x,
        (a_Q n eps Q x ⬝ᵥ fun i => θ.f (x i)) ^ 2 ≤
          C_B * cellScale c.d lam0 n ^ (2 * c.β_b) * eps ^ 2)
    (hfail_sub : ∀ {n : ℕ} {eps c₀ c₀' : ℝ}, 0 ≤ eps → eps ≤ 1 →
      c₀ * (n : ℝ) * eps ^ c.d ≤ c₀' * (n : ℝ) * eps ^ c.d →
      {x : Fin n → EuclideanSpace ℝ (Fin c.d) |
        ((𝒟 n eps x).card : ℝ) < c₀ * (n : ℝ) * eps ^ c.d} ⊆
        {x : Fin n → EuclideanSpace ℝ (Fin c.d) |
          ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ x
            (certKappa hd ψ) eps certV0).card : ℝ) < c₀' * (n : ℝ) * eps ^ c.d}) :
    ∃ c₀ > 0, ∃ c_exp > 0, ∀ {eps_n : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) → Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ C_risk > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        (∫ ω : SampleSpace c.d n,
          (est c₀ n (eps_n n) (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹)) ∧
        (∫ ω : SampleSpace c.d n,
          (est c₀ n (eps_n n) (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹ +
            Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d)))) := by
  obtain ⟨c₀_ch, hc₀_ch, C_ch, hC_ch, N_ch, hcheb⟩ := fixed_sample_availability_bound hd hlam ψ
  obtain ⟨c₀_po, hc₀_po, C_po, hC_po, c_exp, hc_exp, N_po, hpo⟩ :=
    fixed_sample_availability_poisson hd hlam ψ
  let c₀ : ℝ := min c₀_ch c₀_po
  have hc₀_pos : 0 < c₀ := lt_min hc₀_ch hc₀_po
  refine ⟨c₀, hc₀_pos, c_exp, hc_exp, fun {eps_n} ht_nn ht_zero ht_scale => ?_⟩
  let C_var : ℝ := 8 * c.vMax * c.L ^ 2 * ((q : ℝ) + 2) + 4 * c.M4
  let C_fail : ℝ := ((c.vMax - c.vMin) / 2) ^ 2
  let C_risk : ℝ := max (C_B ^ 2) (max (C_var / c₀ + C_fail * C_ch) (C_fail * C_po)) + 1
  have hvmax_nn : 0 ≤ c.vMax := c.zero_lt_vMin.le.trans c.vMin_le_vMax
  have hM4_nn : 0 ≤ c.M4 := c.zero_lt_M4.le
  have hL_nn : 0 ≤ c.L := c.zero_lt_L.le
  have hC_risk_pos : 0 < C_risk := by positivity
  have hle_h0 : ∀ᶠ n : ℕ in atTop, eps_n n ≤ certH0 hd ψ :=
    ht_zero.eventually (eventually_le_nhds (certH0_pos hd ψ))
  have hgt0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) * eps_n n ^ c.d :=
    ht_scale.eventually (eventually_gt_atTop 0)
  have heps_pos : ∀ᶠ n : ℕ in atTop, 0 < eps_n n := by
    filter_upwards [ht_nn, hgt0] with n hnn hpos
    by_contra hle
    have h0 : eps_n n = 0 := le_antisymm (not_lt.mp hle) hnn
    rw [h0, zero_pow hd.ne', mul_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨C_risk, hC_risk_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N_ch, eventually_ge_atTop N_po, ht_nn, hle_h0, heps_pos,
    hgt0] with n hn_ch hn_po hn_nn hn_h0 hpos hn_sc θ hθ
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by rw [designPiMeasure_def]; infer_instance
  have hn_le1 : eps_n n ≤ 1 := hn_h0.trans (certH0_le_one hd ψ)
  have hfail_lift : ∀ {c₀' : ℝ}, c₀ ≤ c₀' →
      (designPiMeasure θ.p n).real {x | ((𝒟 n (eps_n n) x).card : ℝ) <
        c₀ * (n : ℝ) * eps_n n ^ c.d} ≤
      (designPiMeasure θ.p n).real {x | ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ x
        (certKappa hd ψ) (eps_n n) certV0).card : ℝ) < c₀' * (n : ℝ) * eps_n n ^ c.d} :=
    fun hc_le => measureReal_mono (hfail_sub hn_nn hn_le1 (by nlinarith [hn_sc.le]))
      (measure_ne_top _ _)
  have hp_ch : (designPiMeasure θ.p n).real {x | ((𝒟 n (eps_n n) x).card : ℝ) <
      c₀ * (n : ℝ) * eps_n n ^ c.d} ≤ C_ch * ((n : ℝ) * eps_n n ^ c.d)⁻¹ :=
    (hfail_lift (min_le_left _ _)).trans
      ((hcheb n hn_ch (eps_n n) hpos hn_h0 θ hθ).trans_eq (div_eq_mul_inv _ _))
  have hp_po : (designPiMeasure θ.p n).real {x | ((𝒟 n (eps_n n) x).card : ℝ) <
      c₀ * (n : ℝ) * eps_n n ^ c.d} ≤ C_po * Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d)) :=
    (hfail_lift (min_le_right _ _)).trans (hpo n hn_po θ hθ (eps_n n) hpos hn_h0)
  let m_n : ℝ := c₀ * (n : ℝ) * eps_n n ^ c.d
  let B_n : ℝ := C_B * cellScale c.d lam0 n ^ (2 * c.β_b) * eps_n n ^ 2
  have hm_pos : 0 < m_n := by dsimp only [m_n]; rw [mul_assoc]; exact mul_pos hc₀_pos hn_sc
  have hH_nn : 0 ≤ cellScale c.d lam0 n := (cellScale_pos c.d lam0 n).le
  have hrun : ∀ {p_fail : ℝ},
      (designPiMeasure θ.p n).real {x | ((𝒟 n (eps_n n) x).card : ℝ) < m_n} ≤ p_fail →
      ∫ ω : SampleSpace c.d n, (est c₀ n (eps_n n) (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) -
        θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) ≤
        C_B ^ 2 * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4) +
          (C_var / c₀) * ((n : ℝ) * eps_n n ^ c.d)⁻¹ + C_fail * p_fail := by
    intro p_fail hpf
    have hmse := quadCellAvg_uncond_mse_le hd hθ (𝒟 n (eps_n n)) (h𝒟_card n (eps_n n))
      (a_Q n (eps_n n)) (est c₀ n (eps_n n)) (by positivity : 0 ≤ B_n) hm_pos
      (hint c₀ n (eps_n n) hn_nn hn_le1 hθ) hpf
      (fun x hx y => by
        have hcard_pos : 0 < (𝒟 n (eps_n n) x).card := by
          by_contra h0; have h0' : (𝒟 n (eps_n n) x).card = 0 := by omega
          rw [h0', Nat.cast_zero] at hx; linarith
        have hcond : c₀ * (n : ℝ) * eps_n n ^ c.d ≤ ((𝒟 n (eps_n n) x).card : ℝ) ∧
            0 < (𝒟 n (eps_n n) x).card := ⟨by simpa only [m_n] using hx, hcard_pos⟩
        rw [hest_def c₀ n (eps_n n) (x, y)]; dsimp only; simp only [hcond, and_self, ↓reduceIte])
      (fun x hx y => by
        have hnot : ¬ (c₀ * (n : ℝ) * eps_n n ^ c.d ≤ ((𝒟 n (eps_n n) x).card : ℝ) ∧
            0 < (𝒟 n (eps_n n) x).card) := fun h => not_lt_of_ge h.1 hx
        rw [hest_def c₀ n (eps_n n) (x, y)]; dsimp only; simp only [hnot, ↓reduceIte])
      (fun x _ _ Q hQ =>
        ⟨(hcell_ok n (eps_n n) hn_nn hn_le1 x Q hQ).1,
          (hcell_ok n (eps_n n) hn_nn hn_le1 x Q hQ).2.1,
          (hcell_ok n (eps_n n) hn_nn hn_le1 x Q hQ).2.2,
          hcell_bias n (eps_n n) hn_nn hn_le1 x hθ Q hQ⟩)
    have hBn_sq : B_n ^ 2 = C_B ^ 2 * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4) := by
      have hrp : (cellScale c.d lam0 n ^ (2 * c.β_b)) ^ 2 = cellScale c.d lam0 n ^ (4 * c.β_b) := by
        rw [← Real.rpow_natCast (cellScale c.d lam0 n ^ (2 * c.β_b)) 2,
          ← Real.rpow_mul hH_nn, Nat.cast_ofNat]
        congr 1; ring
      dsimp only [B_n]; rw [mul_pow, mul_pow, hrp]; ring
    have hm_eq : m_n⁻¹ = c₀⁻¹ * ((n : ℝ) * eps_n n ^ c.d)⁻¹ := by
      dsimp only [m_n]; rw [mul_assoc c₀, mul_inv]
    refine hmse.trans_eq ?_; dsimp only [C_var, C_fail]; rw [hBn_sq, div_eq_mul_inv, hm_eq]; ring
  have hX : 0 ≤ cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 := by positivity
  have hY : 0 ≤ ((n : ℝ) * eps_n n ^ c.d)⁻¹ := inv_nonneg.mpr hn_sc.le
  have hZ : 0 ≤ Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d)) := (Real.exp_pos _).le
  have ha : C_B ^ 2 ≤ C_risk := by
    dsimp only [C_risk]
    linarith [le_max_left (C_B ^ 2) (max (C_var / c₀ + C_fail * C_ch) (C_fail * C_po))]
  have hch_b : C_var / c₀ + C_fail * C_ch ≤ C_risk := by
    dsimp only [C_risk]
    linarith [le_trans (le_max_left (C_var / c₀ + C_fail * C_ch) (C_fail * C_po))
      (le_max_right (C_B ^ 2) (max (C_var / c₀ + C_fail * C_ch) (C_fail * C_po)))]
  have hvar_b : C_var / c₀ ≤ C_risk := by
    have hnn : 0 ≤ C_fail * C_ch := by positivity
    linarith
  have hpo_b : C_fail * C_po ≤ C_risk := by
    dsimp only [C_risk]
    linarith [le_trans (le_max_right (C_var / c₀ + C_fail * C_ch) (C_fail * C_po))
      (le_max_right (C_B ^ 2) (max (C_var / c₀ + C_fail * C_ch) (C_fail * C_po)))]
  have h1 := mul_le_mul_of_nonneg_right ha hX
  have h2 := mul_le_mul_of_nonneg_right hch_b hY
  have h3 := mul_le_mul_of_nonneg_right hvar_b hY
  have h4 := mul_le_mul_of_nonneg_right hpo_b hZ
  exact ⟨(hrun hp_ch).trans (by nlinarith), (hrun hp_po).trans (by nlinarith)⟩

private lemma balance_pre_risk (c : ModelConstants) {lam0 : ℝ} (hlam : 0 < lam0)
    (hbd : 4 * c.β_b < c.d) {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ}
    (hc_bw : 0 < c_bw) (hC_bw : 0 < C_bw)
    (heps : ∀ᶠ n : ℕ in atTop,
      c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
        eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d))
    (risk : RegressionParam c.d → ℕ → ℝ)
    (hpre : (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) → Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ C_risk > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        risk θ n ≤ C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
          ((n : ℝ) * eps_n n ^ c.d)⁻¹)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
      risk θ n ≤ C * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
  obtain ⟨heps_zero, hscale_top, ⟨C1, _, hterm1⟩, ⟨C2, _, hterm2⟩, _⟩ :=
    lr_bandwidth_balance c hlam hbd hc_bw hC_bw heps
  have heps_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n := by
    filter_upwards [heps, eventually_ge_atTop 1] with n hn hn1
    exact le_trans (mul_nonneg hc_bw.le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _).le) hn.1
  obtain ⟨C_risk, hC_risk, hrisk⟩ := hpre heps_nn heps_zero hscale_top
  refine ⟨C_risk * (C1 + C2), by positivity, ?_⟩
  filter_upwards [hrisk, hterm1, hterm2] with n hn h1 h2 θ hθ
  calc risk θ n
      ≤ C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
          ((n : ℝ) * eps_n n ^ c.d)⁻¹) := hn θ hθ
    _ ≤ C_risk * (C1 * (n : ℝ) ^ (-lrRateExp c.β_b c.d) +
          C2 * (n : ℝ) ^ (-lrRateExp c.β_b c.d)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_risk.le
    _ = (C_risk * (C1 + C2)) * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by ring

private lemma sSup_inTheta_le (c : ModelConstants) (F : RegressionParam c.d → ℝ) {B : ℝ}
    (hF : ∀ θ : RegressionParam c.d, InTheta c θ → F θ ≤ B) :
    sSup (F '' {θ | InTheta c θ}) ≤ B := by
  let ⟨θ₀, hθ₀⟩ := exists_mem_inTheta c
  refine csSup_le ⟨_, θ₀, hθ₀, rfl⟩ ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hF θ hθ

/-! ### 4. Ideal LR estimator `idealVarEst` and `prop:ideal_est_lr` -/

/-- Ideal low-regularity variance estimator `σ̂²_{n, LR}` (`eq:ideal-lr-estimator`,
`m.tex:575--586`), observable on `(X, Y) : SampleSpace c.d n`. -/
noncomputable def idealVarEst (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {q n : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (C c₀ eps : ℝ) (ω : SampleSpace c.d n) : ℝ :=
  let r := dyadicScaleExp lam0 n
  let S := idealGoodCells c hd r ψ ω.1 eps C (cellScale c.d lam0 n)
  if c₀ * (n : ℝ) * eps ^ c.d ≤ (S.card : ℝ) ∧ 0 < S.card then
    (S.card : ℝ)⁻¹ * ∑ Q ∈ S, (idealContrastGlobal c hd r ψ Q ω.1 ⬝ᵥ ω.2) ^ 2
  else
    (c.vMin + c.vMax) / 2

lemma idealVarEst_def (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {q n : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (C c₀ eps : ℝ) (ω : SampleSpace c.d n) :
    idealVarEst c hd lam0 ψ C c₀ eps ω =
      let r := dyadicScaleExp lam0 n
      let S := idealGoodCells c hd r ψ ω.1 eps C (cellScale c.d lam0 n)
      if c₀ * (n : ℝ) * eps ^ c.d ≤ (S.card : ℝ) ∧ 0 < S.card then
        (S.card : ℝ)⁻¹ * ∑ Q ∈ S, (idealContrastGlobal c hd r ψ Q ω.1 ⬝ᵥ ω.2) ^ 2
      else
        (c.vMin + c.vMax) / 2 := by rfl

theorem measurable_idealVarEst (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (C c₀ eps : ℝ) (n : ℕ) :
    Measurable (idealVarEst c hd lam0 (n := n) ψ C c₀ eps) :=
  measurable_cellAvgEst
    (fun X => idealGoodCells c hd (dyadicScaleExp lam0 n) ψ X eps C (cellScale c.d lam0 n))
    (measurable_idealGoodCells c hd (dyadicScaleExp lam0 n) ψ n eps C (cellScale c.d lam0 n))
    (fun Q X => idealContrastGlobal c hd (dyadicScaleExp lam0 n) ψ Q X)
    (fun Q => measurable_idealContrastGlobal c hd (dyadicScaleExp lam0 n) ψ Q n)
    c₀ eps ((c.vMin + c.vMax) / 2)

theorem integrable_idealVarEst_sq_sub (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {q n : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (C c₀ eps : ℝ) {θ : RegressionParam c.d} (hθ : InTheta c θ) :
    Integrable (fun ω : SampleSpace c.d n =>
      (idealVarEst c hd lam0 ψ C c₀ eps (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2)
      (jointSampleLaw θ n) := by
  let r := dyadicScaleExp lam0 n
  refine integrable_cellAvgEst_sq_sub hθ
    (fun X => idealGoodCells c hd r ψ X eps C (cellScale c.d lam0 n))
    (fun Q X => idealContrastGlobal c hd r ψ Q X)
    (idealVarEst c hd lam0 ψ C c₀ eps) (measurable_idealVarEst c hd lam0 ψ C c₀ eps n) ?_
  intro x _ ε
  rw [idealVarEst_def]; dsimp only
  split_ifs with hcond
  · refine Or.inr ⟨hcond.2, fun Q hQ => ?_, rfl⟩
    have hocc := ((mem_idealGoodCells_iff c hd r ψ x eps C (cellScale c.d lam0 n) Q).mp hQ).1
    exact idealContrastGlobal_unit c hd r ψ Q x (by omega)
  · exact Or.inl rfl

private lemma idealVarEst_both_risks (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ C > 0, ∃ c₀ > 0, ∃ c_exp > 0, ∀ {eps_n : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) → Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ C_risk > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        (∫ ω : SampleSpace c.d n,
          (idealVarEst c hd lam0 ψ C c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹)) ∧
        (∫ ω : SampleSpace c.d n,
          (idealVarEst c hd lam0 ψ C c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹ +
            Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d)))) := by
  obtain ⟨C_bias, hC_bias_pos, hsub_cells⟩ := goodWitnessCells_subset_idealGoodCells c hd ψ
  obtain ⟨c₀, hc₀, c_exp, hc_exp, hbound⟩ := cellAvgEst_both_risks c hd hlam ψ
    (fun n eps x => idealGoodCells c hd (dyadicScaleExp lam0 n) ψ x eps C_bias
      (cellScale c.d lam0 n))
    (fun n eps => measurable_idealGoodCells_card c hd (dyadicScaleExp lam0 n) ψ n eps C_bias
      (cellScale c.d lam0 n))
    (fun n _ Q x => idealContrastGlobal c hd (dyadicScaleExp lam0 n) ψ Q x)
    (fun c₀ _ eps => idealVarEst c hd lam0 ψ C_bias c₀ eps) hC_bias_pos
    (fun _ _ _ _ => rfl)
    (fun c₀ _ eps _ _ _ hθ => integrable_idealVarEst_sq_sub c hd lam0 ψ C_bias c₀ eps hθ)
    (fun n eps _ _ x Q hQ =>
      have hocc := ((mem_idealGoodCells_iff c hd (dyadicScaleExp lam0 n) ψ x eps C_bias
        (cellScale c.d lam0 n) Q).mp hQ).1
      ⟨hocc, fun _ hi => idealContrastGlobal_support c hd (dyadicScaleExp lam0 n) ψ Q x hi,
        idealContrastGlobal_unit c hd (dyadicScaleExp lam0 n) ψ Q x (by omega)⟩)
    (fun n eps _ _ x _ hθ Q hQ =>
      idealContrastGlobal_bias_le c hd (dyadicScaleExp lam0 n) ψ x hQ hθ)
    (fun h0 h1 hc => idealGoodCells_fail_subset c hd lam0 ψ hsub_cells h0 h1 hc)
  exact ⟨C_bias, hC_bias_pos, c₀, hc₀, c_exp, hc_exp, hbound⟩

/-- Pre-balance MSE bound for `idealVarEst` via Chebyshev availability
(`eq:ideal-risk-before-balance`, `m.tex:1544--1579`). -/
theorem idealVarEst_risk_before_balance (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ C > 0, ∃ c₀ > 0, ∀ {eps_n : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) →
      Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ C_risk > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        ∫ ω : SampleSpace c.d n,
          (idealVarEst c hd lam0 ψ C c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹) := by
  obtain ⟨C, hC, c₀, hc₀, _, _, hboth⟩ := idealVarEst_both_risks c hd hlam ψ
  refine ⟨C, hC, c₀, hc₀, fun ht_nn ht_zero ht_scale => ?_⟩
  obtain ⟨C_risk, hC_risk, hr⟩ := hboth ht_nn ht_zero ht_scale
  exact ⟨C_risk, hC_risk, hr.mono fun _ hn θ hθ => (hn θ hθ).1⟩

/-- Exponential-tail alternative pre-balance risk bound for `idealVarEst`
(`eq:lr-risk-exponential-alternative`, `m.tex:1604--1615`). -/
theorem idealVarEst_risk_exponential (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ C > 0, ∃ c₀ > 0, ∃ c_exp > 0, ∀ {eps_n : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) →
      Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ C_risk > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        ∫ ω : SampleSpace c.d n,
          (idealVarEst c hd lam0 ψ C c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹ +
            Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d))) := by
  obtain ⟨C, hC, c₀, hc₀, c_exp, hc_exp, hboth⟩ := idealVarEst_both_risks c hd hlam ψ
  refine ⟨C, hC, c₀, hc₀, c_exp, hc_exp, fun ht_nn ht_zero ht_scale => ?_⟩
  obtain ⟨C_risk, hC_risk, hr⟩ := hboth ht_nn ht_zero ht_scale
  exact ⟨C_risk, hC_risk, hr.mono fun _ hn θ hθ => (hn θ hθ).2⟩

/-- Uniform risk upper bound for `idealVarEst` (`prop:ideal_est_lr`, `eq:ideal-estimator-rate`,
`m.tex:591--598, 1544--1588`). -/
theorem prop_ideal_est_lr (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0)
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) :
    ∃ C_id > 0, ∃ c₀ > 0, ∀ {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ},
      0 < c_bw → 0 < C_bw →
      (∀ᶠ n : ℕ in atTop,
        c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
          eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) →
      ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        ∫ ω : SampleSpace c.d n,
          (idealVarEst c hd lam0 ψ C_id c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
  obtain ⟨C_id, hC_id, c₀, hc₀, hpre⟩ := idealVarEst_risk_before_balance c hd hlam ψ
  exact ⟨C_id, hC_id, c₀, hc₀, fun hc_bw hC_bw heps =>
    balance_pre_risk c hlam hbd hc_bw hC_bw heps _ (fun h1 h2 h3 => hpre h1 h2 h3)⟩

/-- Supremum corollary of `prop_ideal_est_lr` over `InTheta c` (`eq:ideal-estimator-rate`). -/
theorem prop_ideal_est_lr_sSup (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0)
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) :
    ∃ C_id > 0, ∃ c₀ > 0, ∀ {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ},
      0 < c_bw → 0 < C_bw →
      (∀ᶠ n : ℕ in atTop,
        c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
          eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) →
      ∃ C > 0, ∀ᶠ n : ℕ in atTop,
        sSup ((fun θ : RegressionParam c.d =>
          ∫ ω : SampleSpace c.d n,
            (idealVarEst c hd lam0 ψ C_id c₀ (eps_n n)
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
          C * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
  obtain ⟨C_id, hC_id, c₀, hc₀, hprop⟩ := prop_ideal_est_lr c hd hlam ψ hbd
  refine ⟨C_id, hC_id, c₀, hc₀, fun hc_bw hC_bw heps => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hprop hc_bw hC_bw heps
  exact ⟨C, hC, hbound.mono fun _ hn => sSup_inTheta_le c _ hn⟩

/-! ### 5. Feasible witness estimator `feasibleVarEst` and `prop:ideal_est_lr2` -/

/-- Feasible witness variance estimator `σ̃²_{n, LR}` (`eq:feasible-lr-estimator`,
`m.tex:631--644`), observable on `(X, Y) : SampleSpace c.d n`. -/
noncomputable def feasibleVarEst (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {ℓ q n : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    (κ v0 c₀ eps : ℝ) (ω : SampleSpace c.d n) : ℝ :=
  let r := dyadicScaleExp lam0 n
  let T := goodWitnessCells hd r ψ ω.1 κ eps v0
  if c₀ * (n : ℝ) * eps ^ c.d ≤ (T.card : ℝ) ∧ 0 < T.card then
    (T.card : ℝ)⁻¹ * ∑ Q ∈ T, (feasibleCellContrastGlobal hd r ψ Q ω.1 κ eps v0 ⬝ᵥ ω.2) ^ 2
  else
    (c.vMin + c.vMax) / 2

lemma feasibleVarEst_def (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {ℓ q n : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    (κ v0 c₀ eps : ℝ) (ω : SampleSpace c.d n) :
    feasibleVarEst c hd lam0 ψ κ v0 c₀ eps ω =
      let r := dyadicScaleExp lam0 n
      let T := goodWitnessCells hd r ψ ω.1 κ eps v0
      if c₀ * (n : ℝ) * eps ^ c.d ≤ (T.card : ℝ) ∧ 0 < T.card then
        (T.card : ℝ)⁻¹ * ∑ Q ∈ T, (feasibleCellContrastGlobal hd r ψ Q ω.1 κ eps v0 ⬝ᵥ ω.2) ^ 2
      else
        (c.vMin + c.vMax) / 2 := by rfl

theorem measurable_feasibleVarEst (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    (κ v0 c₀ eps : ℝ) (n : ℕ) :
    Measurable (feasibleVarEst c hd lam0 (n := n) ψ κ v0 c₀ eps) :=
  measurable_cellAvgEst
    (fun X => goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X κ eps v0)
    (measurable_goodWitnessCells hd (dyadicScaleExp lam0 n) ψ n κ eps v0)
    (fun Q X => feasibleCellContrastGlobal hd (dyadicScaleExp lam0 n) ψ Q X κ eps v0)
    (fun Q => measurable_feasibleCellContrastGlobal hd (dyadicScaleExp lam0 n) ψ Q n κ eps v0)
    c₀ eps ((c.vMin + c.vMax) / 2)

theorem integrable_feasibleVarEst_sq_sub (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ)
    {ℓ q n : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) (c₀ eps : ℝ)
    {θ : RegressionParam c.d} (hθ : InTheta c θ) :
    Integrable (fun ω : SampleSpace c.d n =>
      (feasibleVarEst c hd lam0 ψ κ v0 c₀ eps
        (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2)
      (jointSampleLaw θ n) := by
  have hq : 0 < q := by
    rw [← Fintype.card_fin q, ← Module.finrank_eq_card_basis ψ, finrank_polyDegLeSubmodule]
    exact polyDim_pos _ _
  let r := dyadicScaleExp lam0 n
  refine integrable_cellAvgEst_sq_sub hθ
    (fun X => goodWitnessCells hd r ψ X κ eps v0)
    (fun Q X => feasibleCellContrastGlobal hd r ψ Q X κ eps v0)
    (feasibleVarEst c hd lam0 ψ κ v0 c₀ eps)
    (measurable_feasibleVarEst c hd lam0 ψ κ v0 c₀ eps n) ?_
  intro x _ ε
  rw [feasibleVarEst_def]; dsimp only
  split_ifs with hcond
  · refine Or.inr ⟨hcond.2, fun Q hQ => ?_, rfl⟩
    have hgood := (mem_goodWitnessCells_iff hd r ψ x κ eps v0 Q).mp hQ
    exact feasibleCellContrastGlobal_unit hd r ψ hq Q x hκ hv0 hgood
  · exact Or.inl rfl

private lemma feasibleVarEst_both_risks (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ c₀ > 0, ∃ c_exp > 0, ∀ {eps_n : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) → Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ C_risk > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        (∫ ω : SampleSpace c.d n,
          (feasibleVarEst c hd lam0 ψ (certKappa hd ψ) certV0 c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹)) ∧
        (∫ ω : SampleSpace c.d n,
          (feasibleVarEst c hd lam0 ψ (certKappa hd ψ) certV0 c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹ +
            Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d)))) := by
  have hq : 0 < q := by
    rw [← Fintype.card_fin q, ← Module.finrank_eq_card_basis ψ, finrank_polyDegLeSubmodule]
    exact polyDim_pos _ _
  obtain ⟨C_bias, hC_bias_pos, hbias⟩ :=
    feasibleCellContrastGlobal_bias_bound c hd ψ (certKappa_pos hd ψ) certV0_pos
  obtain ⟨c₀, hc₀, c_exp, hc_exp, hbound⟩ := cellAvgEst_both_risks c hd hlam ψ
    (fun n eps x => goodWitnessCells hd (dyadicScaleExp lam0 n) ψ x (certKappa hd ψ) eps certV0)
    (fun n eps => measurable_goodWitnessCells_card hd (dyadicScaleExp lam0 n) ψ n
      (certKappa hd ψ) eps certV0)
    (fun n eps Q x => feasibleCellContrastGlobal hd (dyadicScaleExp lam0 n) ψ Q x
      (certKappa hd ψ) eps certV0)
    (fun c₀ _ eps => feasibleVarEst c hd lam0 ψ (certKappa hd ψ) certV0 c₀ eps)
    (sq_pos_of_pos hC_bias_pos) (fun _ _ _ _ => rfl)
    (fun c₀ _ eps _ _ _ hθ => integrable_feasibleVarEst_sq_sub c hd lam0 ψ
      (certKappa_pos hd ψ) certV0_pos c₀ eps hθ)
    (fun n eps _ _ x Q hQ => by
      have hgood := (mem_goodWitnessCells_iff hd (dyadicScaleExp lam0 n) ψ x
        (certKappa hd ψ) eps certV0 Q).mp hQ
      have hocc := (isGoodWitnessCell_def hd (dyadicScaleExp lam0 n) ψ Q x
        (certKappa hd ψ) eps certV0).mp hgood |>.1
      exact ⟨hocc, fun _ hi => feasibleCellContrastGlobal_support hd (dyadicScaleExp lam0 n)
        ψ Q x (certKappa hd ψ) eps certV0 hi,
        feasibleCellContrastGlobal_unit hd (dyadicScaleExp lam0 n) ψ hq Q x
          (certKappa_pos hd ψ) certV0_pos hgood⟩)
    (fun n eps h0 h1 x _ hθ Q hQ => by
      have hb := hbias (dyadicScaleExp lam0 n) Q x h0 h1 hQ hθ
      rwa [← cellScale_eq_two_pow c.d lam0 n] at hb)
    (fun _ _ hc x hx => lt_of_lt_of_le hx hc)
  refine ⟨c₀, hc₀, c_exp, hc_exp, fun ht_nn ht_zero ht_scale => ?_⟩
  obtain ⟨C_risk, hC_risk, hr⟩ := hbound ht_nn ht_zero ht_scale
  refine ⟨C_risk, hC_risk, ?_⟩
  filter_upwards [hr] with n hn θ hθ
  simpa only [show (C_bias ^ 2) ^ 2 = C_bias ^ 4 by ring] using hn θ hθ

/-- Pre-balance MSE bound for `feasibleVarEst` via Chebyshev availability
(`m.tex:1483--1485, 1590--1602`). -/
theorem feasibleVarEst_risk_before_balance (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ c₀ > 0, ∀ {eps_n : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) →
      Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ C_risk > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        ∫ ω : SampleSpace c.d n,
          (feasibleVarEst c hd lam0 ψ (certKappa hd ψ) certV0 c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹) := by
  obtain ⟨c₀, hc₀, _, _, hboth⟩ := feasibleVarEst_both_risks c hd hlam ψ
  refine ⟨c₀, hc₀, fun ht_nn ht_zero ht_scale => ?_⟩
  obtain ⟨C_risk, hC_risk, hr⟩ := hboth ht_nn ht_zero ht_scale
  exact ⟨C_risk, hC_risk, hr.mono fun _ hn θ hθ => (hn θ hθ).1⟩

/-- Exponential-tail alternative pre-balance risk bound for `feasibleVarEst`
(`eq:lr-risk-exponential-alternative`, `m.tex:1604--1615`). -/
theorem feasibleVarEst_risk_exponential (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ c₀ > 0, ∃ c_exp > 0, ∀ {eps_n : ℕ → ℝ},
      (∀ᶠ n : ℕ in atTop, 0 ≤ eps_n n) →
      Tendsto eps_n atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) * eps_n n ^ c.d) atTop atTop →
      ∃ C_risk > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        ∫ ω : SampleSpace c.d n,
          (feasibleVarEst c hd lam0 ψ (certKappa hd ψ) certV0 c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_risk * (cellScale c.d lam0 n ^ (4 * c.β_b) * eps_n n ^ 4 +
            ((n : ℝ) * eps_n n ^ c.d)⁻¹ +
            Real.exp (-(c_exp * (n : ℝ) * eps_n n ^ c.d))) := by
  obtain ⟨c₀, hc₀, c_exp, hc_exp, hboth⟩ := feasibleVarEst_both_risks c hd hlam ψ
  refine ⟨c₀, hc₀, c_exp, hc_exp, fun ht_nn ht_zero ht_scale => ?_⟩
  obtain ⟨C_risk, hC_risk, hr⟩ := hboth ht_nn ht_zero ht_scale
  exact ⟨C_risk, hC_risk, hr.mono fun _ hn θ hθ => (hn θ hθ).2⟩

/-- Uniform risk upper bound for `feasibleVarEst` (`prop:ideal_est_lr2`,
`eq:feasible-estimator-rate`, `m.tex:646--653, 1590--1602`). -/
theorem prop_ideal_est_lr2 (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0)
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) :
    ∃ κ > 0, ∃ v0 > 0, ∃ c₀ > 0, ∀ {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ},
      0 < c_bw → 0 < C_bw →
      (∀ᶠ n : ℕ in atTop,
        c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
          eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) →
      ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        ∫ ω : SampleSpace c.d n,
          (feasibleVarEst c hd lam0 ψ κ v0 c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
  obtain ⟨c₀, hc₀, hpre⟩ := feasibleVarEst_risk_before_balance c hd hlam ψ
  exact ⟨certKappa hd ψ, certKappa_pos hd ψ, certV0, certV0_pos, c₀, hc₀,
    fun hc_bw hC_bw heps =>
      balance_pre_risk c hlam hbd hc_bw hC_bw heps _ (fun h1 h2 h3 => hpre h1 h2 h3)⟩

/-- Supremum corollary of `prop_ideal_est_lr2` over `InTheta c`
(`eq:feasible-estimator-rate`). -/
theorem prop_ideal_est_lr2_sSup (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0)
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) :
    ∃ κ > 0, ∃ v0 > 0, ∃ c₀ > 0, ∀ {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ},
      0 < c_bw → 0 < C_bw →
      (∀ᶠ n : ℕ in atTop,
        c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
          eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) →
      ∃ C > 0, ∀ᶠ n : ℕ in atTop,
        sSup ((fun θ : RegressionParam c.d =>
          ∫ ω : SampleSpace c.d n,
            (feasibleVarEst c hd lam0 ψ κ v0 c₀ (eps_n n)
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
          C * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
  obtain ⟨κ, hκ, v0, hv0, c₀, hc₀, hprop⟩ := prop_ideal_est_lr2 c hd hlam ψ hbd
  refine ⟨κ, hκ, v0, hv0, c₀, hc₀, fun hc_bw hC_bw heps => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hprop hc_bw hC_bw heps
  exact ⟨C, hC, hbound.mono fun _ hn => sSup_inTheta_le c _ hn⟩

/-! ### 6. Main theorem (`thm:main`, `eq:sharp-estimator-definition`) -/

/-- Part 1 of `thm:main` (`m.tex:255--260, 1622`): the feasible witness estimator attains the rate
`C n^{-4(β_b + 1)/(d + 4)}` uniformly over `Θ(β_b, β_g, d)` for every `β_g > 0` without any
HOIF assumptions. -/
theorem main_feasible_rate (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0)
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) :
    ∃ κ > 0, ∃ v0 > 0, ∃ c₀ > 0, ∀ {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ},
      0 < c_bw → 0 < C_bw →
      (∀ᶠ n : ℕ in atTop,
        c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
          eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) →
      ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
        ∫ ω : SampleSpace c.d n,
          (feasibleVarEst c hd lam0 ψ κ v0 c₀ (eps_n n)
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C * (n : ℝ) ^ (-lrRateExp c.β_b c.d) :=
  prop_ideal_est_lr2 c hd hlam ψ hbd

/-- Supremum corollary of `main_feasible_rate` over `InTheta c` (`m.tex:257--259`). -/
theorem main_feasible_rate_sSup (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0)
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) :
    ∃ κ > 0, ∃ v0 > 0, ∃ c₀ > 0, ∀ {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ},
      0 < c_bw → 0 < C_bw →
      (∀ᶠ n : ℕ in atTop,
        c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
          eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) →
      ∃ C > 0, ∀ᶠ n : ℕ in atTop,
        sSup ((fun θ : RegressionParam c.d =>
          ∫ ω : SampleSpace c.d n,
            (feasibleVarEst c hd lam0 ψ κ v0 c₀ (eps_n n)
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
          C * (n : ℝ) ^ (-lrRateExp c.β_b c.d) :=
  prop_ideal_est_lr2_sSup c hd hlam ψ hbd

/-- Piecewise smoothness-dependent estimator `σ̂²_{n, sharp}` (`eq:sharp-estimator-definition`,
`m.tex:243--250`), combining the feasible witness estimator for `0 < β_g ≤ β_g^⋆` with the clipped
specialized HOIF estimator (see `hoif_covariance_specialization`) for `β_g > β_g^⋆`. -/
noncomputable def sharpVarEst (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    (κ v0 c₀ eps : ℝ) (estHOIF : ∀ n, SampleSpace c.d n → ℝ) (n : ℕ)
    (ω : SampleSpace c.d n) : ℝ :=
  if c.β_g ≤ betaStar c.β_b c.d then
    feasibleVarEst c hd lam0 ψ κ v0 c₀ eps ω
  else
    clipInterval c.vMin c.vMax (estHOIF n ω)

lemma sharpVarEst_def (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    (κ v0 c₀ eps : ℝ) (estHOIF : ∀ n, SampleSpace c.d n → ℝ) (n : ℕ)
    (ω : SampleSpace c.d n) :
    sharpVarEst c hd lam0 ψ κ v0 c₀ eps estHOIF n ω =
      if c.β_g ≤ betaStar c.β_b c.d then
        feasibleVarEst c hd lam0 ψ κ v0 c₀ eps ω
      else
        clipInterval c.vMin c.vMax (estHOIF n ω) := by rfl

theorem measurable_sharpVarEst (c : ModelConstants) (hd : 0 < c.d) (lam0 : ℝ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    (κ v0 c₀ eps : ℝ) (estHOIF : ∀ n, SampleSpace c.d n → ℝ)
    (hHOIF_meas : betaStar c.β_b c.d < c.β_g → ∀ n, Measurable (estHOIF n)) (n : ℕ) :
    Measurable (sharpVarEst c hd lam0 ψ κ v0 c₀ eps estHOIF n) := by
  by_cases hreg : c.β_g ≤ betaStar c.β_b c.d
  · have heq : sharpVarEst c hd lam0 ψ κ v0 c₀ eps estHOIF n =
        feasibleVarEst c hd lam0 ψ κ v0 c₀ eps := by
      ext ω; simp only [sharpVarEst_def, hreg, ↓reduceIte]
    rw [heq]; exact measurable_feasibleVarEst c hd lam0 ψ κ v0 c₀ eps n
  · have hgt : betaStar c.β_b c.d < c.β_g := lt_of_not_ge hreg
    have heq : sharpVarEst c hd lam0 ψ κ v0 c₀ eps estHOIF n =
        fun ω => clipInterval c.vMin c.vMax (estHOIF n ω) := by
      ext ω; simp only [sharpVarEst_def, hreg, ↓reduceIte]
    rw [heq]; exact (continuous_clipInterval c.vMin c.vMax).measurable.comp (hHOIF_meas hgt n)

/-- Part 2 of `thm:main` (`eq:sharp-smooth-piecewise`, `m.tex:261--274, 1624--1661`): under the
uniform integrated conditional bias and variance condition (`eq:hoif-uniform-moment-condition`) on
the specialized HOIF estimator when `β_g > β_g^⋆` (see `hoif_covariance_specialization`),
`sharpVarEst` achieves both regimes of the piecewise risk bound. -/
theorem main_sharp_piecewise (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0)
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ}
    (hc_bw : 0 < c_bw) (hC_bw : 0 < C_bw)
    (heps : ∀ᶠ n : ℕ in atTop,
      c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
        eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d))
    (estHOIF : ∀ n, SampleSpace c.d n → ℝ)
    (mT : ∀ n, MeasurableSpace (SampleSpace c.d n))
    (hmT : ∀ n, mT n ≤ Prod.instMeasurableSpace)
    (hHOIF_meas : betaStar c.β_b c.d < c.β_g → ∀ n,
      Measurable[Prod.instMeasurableSpace] (estHOIF n))
    (hHOIF_memLp : betaStar c.β_b c.d < c.β_g → ∀ n (θ : RegressionParam c.d), InTheta c θ →
      MemLp (fun ω : SampleSpace c.d n => estHOIF n (ω.1, fun i => θ.f (ω.1 i) + ω.2 i))
        2 (jointSampleLaw θ n))
    (hHOIF_cond : betaStar c.β_b c.d < c.β_g → ∃ C_hoif > 0, ∀ᶠ n : ℕ in atTop,
      ∀ θ : RegressionParam c.d, InTheta c θ →
        (∫ ω : SampleSpace c.d n,
          (((jointSampleLaw θ n)[fun ω' => estHOIF n (ω'.1, fun i => θ.f (ω'.1 i) + ω'.2 i) |
            mT n]) ω - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) ≤
          C_hoif * (n : ℝ) ^ (-hoifRateExp c.β_b c.d)) ∧
        (∫ ω : SampleSpace c.d n,
          (Var[fun ω' => estHOIF n (ω'.1, fun i => θ.f (ω'.1 i) + ω'.2 i);
            jointSampleLaw θ n | mT n]) ω ∂(jointSampleLaw θ n) ≤
          C_hoif * (n : ℝ) ^ (-hoifRateExp c.β_b c.d))) :
    ∃ κ > 0, ∃ v0 > 0, ∃ c₀ > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ θ : RegressionParam c.d, InTheta c θ →
        ∫ ω : SampleSpace c.d n,
          (sharpVarEst c hd lam0 ψ κ v0 c₀ (eps_n n) estHOIF n
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          if c.β_g ≤ betaStar c.β_b c.d then
            C * (n : ℝ) ^ (-lrRateExp c.β_b c.d)
          else
            C * (n : ℝ) ^ (-hoifRateExp c.β_b c.d) := by
  obtain ⟨κ, hκ, v0, hv0, c₀, hc₀, hLR⟩ := main_feasible_rate c hd hlam ψ hbd
  by_cases hreg : c.β_g ≤ betaStar c.β_b c.d
  · obtain ⟨C_lr, hC_lr, hLR_ev⟩ := hLR hc_bw hC_bw heps
    refine ⟨κ, hκ, v0, hv0, c₀, hc₀, C_lr, hC_lr, ?_⟩
    filter_upwards [hLR_ev] with n hn θ hθ
    simp only [sharpVarEst_def, hreg, ↓reduceIte]; exact hn θ hθ
  · have hgt : betaStar c.β_b c.d < c.β_g := lt_of_not_ge hreg
    obtain ⟨C_hoif, hC_hoif, hHOIF_ev⟩ := hHOIF_cond hgt
    refine ⟨κ, hκ, v0, hv0, c₀, hc₀, 2 * C_hoif, by positivity, ?_⟩
    filter_upwards [hHOIF_ev] with n hn θ hθ
    have hθ' := (InTheta_def c θ).mp hθ
    simp only [sharpVarEst_def, hreg, ↓reduceIte]
    have : IsProbabilityMeasure (jointSampleLaw θ n) :=
      isProbabilityMeasure_jointSampleLaw_of_inTheta hθ n
    let Z : SampleSpace c.d n → ℝ := fun ω => estHOIF n (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)
    let Zc : SampleSpace c.d n → ℝ := fun ω => clipInterval c.vMin c.vMax (Z ω)
    have hZ_lp : MemLp Z 2 (jointSampleLaw θ n) := hHOIF_memLp hgt n θ hθ
    have hZ_int : Integrable (fun ω => (Z ω - θ.sigmaSq) ^ 2) (jointSampleLaw θ n) :=
      (hZ_lp.sub (memLp_const θ.sigmaSq)).integrable_sq
    have hZc_int : Integrable (fun ω => (Zc ω - θ.sigmaSq) ^ 2) (jointSampleLaw θ n) := by
      have hZc_meas : Measurable[Prod.instMeasurableSpace]
          (fun ω : SampleSpace c.d n => (Zc ω - θ.sigmaSq) ^ 2) :=
        (((continuous_clipInterval c.vMin c.vMax).measurable.comp
          ((hHOIF_meas hgt n).comp (measurable_obsShift c.d n θ.f θ.measurable_f))).sub_const
          θ.sigmaSq).pow_const 2
      refine (integrable_const ((c.vMax - c.vMin) ^ 2)).mono' hZc_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have hmem1 := clipInterval_mem_Icc c.vMin_le_vMax (Z ω)
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hmem1.1, hθ'.2.2.2.1],
          by linarith [hmem1.2, hθ'.2.2.1]⟩) 2
    have hclip : ∫ ω, (Zc ω - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) ≤
        ∫ ω, (Z ω - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) :=
      integral_mono hZc_int hZ_int fun ω =>
        clipInterval_sub_sq_le ⟨hθ'.2.2.1, hθ'.2.2.2.1⟩ (Z ω)
    have hpyth := integral_sub_sq_eq_condExp_pythagoras (hmT n) hZ_lp θ.sigmaSq
    obtain ⟨hbias, hvar⟩ := hn θ hθ
    calc ∫ ω, (Zc ω - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n)
        ≤ ∫ ω, (Z ω - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) := hclip
      _ = ∫ ω, (Var[Z; jointSampleLaw θ n | mT n]) ω ∂(jointSampleLaw θ n) +
            ∫ ω, (((jointSampleLaw θ n)[Z | mT n]) ω - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n) := hpyth
      _ ≤ C_hoif * (n : ℝ) ^ (-hoifRateExp c.β_b c.d) +
            C_hoif * (n : ℝ) ^ (-hoifRateExp c.β_b c.d) := add_le_add hvar hbias
      _ = (2 * C_hoif) * (n : ℝ) ^ (-hoifRateExp c.β_b c.d) := by ring

/-- Supremum corollary of `main_sharp_piecewise` over `InTheta c`
(`eq:sharp-smooth-piecewise`, `m.tex:262--273`). -/
theorem main_sharp_piecewise_sSup (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0)
    {q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) {eps_n : ℕ → ℝ} {c_bw C_bw : ℝ}
    (hc_bw : 0 < c_bw) (hC_bw : 0 < C_bw)
    (heps : ∀ᶠ n : ℕ in atTop,
      c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ eps_n n ∧
        eps_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d))
    (estHOIF : ∀ n, SampleSpace c.d n → ℝ)
    (mT : ∀ n, MeasurableSpace (SampleSpace c.d n))
    (hmT : ∀ n, mT n ≤ Prod.instMeasurableSpace)
    (hHOIF_meas : betaStar c.β_b c.d < c.β_g → ∀ n,
      Measurable[Prod.instMeasurableSpace] (estHOIF n))
    (hHOIF_memLp : betaStar c.β_b c.d < c.β_g → ∀ n (θ : RegressionParam c.d), InTheta c θ →
      MemLp (fun ω : SampleSpace c.d n => estHOIF n (ω.1, fun i => θ.f (ω.1 i) + ω.2 i))
        2 (jointSampleLaw θ n))
    (hHOIF_cond : betaStar c.β_b c.d < c.β_g → ∃ C_hoif > 0, ∀ᶠ n : ℕ in atTop,
      ∀ θ : RegressionParam c.d, InTheta c θ →
        (∫ ω : SampleSpace c.d n,
          (((jointSampleLaw θ n)[fun ω' => estHOIF n (ω'.1, fun i => θ.f (ω'.1 i) + ω'.2 i) |
            mT n]) ω - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) ≤
          C_hoif * (n : ℝ) ^ (-hoifRateExp c.β_b c.d)) ∧
        (∫ ω : SampleSpace c.d n,
          (Var[fun ω' => estHOIF n (ω'.1, fun i => θ.f (ω'.1 i) + ω'.2 i);
            jointSampleLaw θ n | mT n]) ω ∂(jointSampleLaw θ n) ≤
          C_hoif * (n : ℝ) ^ (-hoifRateExp c.β_b c.d))) :
    ∃ κ > 0, ∃ v0 > 0, ∃ c₀ > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      sSup ((fun θ : RegressionParam c.d =>
        ∫ ω : SampleSpace c.d n,
          (sharpVarEst c hd lam0 ψ κ v0 c₀ (eps_n n) estHOIF n
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
        if c.β_g ≤ betaStar c.β_b c.d then
          C * (n : ℝ) ^ (-lrRateExp c.β_b c.d)
        else
          C * (n : ℝ) ^ (-hoifRateExp c.β_b c.d) := by
  obtain ⟨κ, hκ, v0, hv0, c₀, hc₀, C, hC, hbound⟩ :=
    main_sharp_piecewise c hd hlam ψ hbd hc_bw hC_bw heps estHOIF mT hmT hHOIF_meas
      hHOIF_memLp hHOIF_cond
  exact ⟨κ, hκ, v0, hv0, c₀, hc₀, C, hC, hbound.mono fun _ hn => sSup_inTheta_le c _ hn⟩

end Papers.arxiv_2609_08783
