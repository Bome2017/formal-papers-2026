module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunghyeon Jo, "An Improved Upper Bound for
   Multicolour Ramsey Numbers", arXiv:2609.04596, https://arxiv.org/abs/2609.04596. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Papers.arxiv_2609_04596.WeightedRegularization
public import Papers.arxiv_2609_04596.ParameterSelection

/-!
# Off-Diagonal Multicolour Ramsey Induction and Reservoir Bound

This module formalizes the reservoir lower bound and the flexible filter-order off-diagonal
multicolour Ramsey upper bound from Section 4 of Sunghyeon Jo, "An Improved Upper Bound for
Multicolour Ramsey Numbers" (`arXiv:2609.04596`).

## Main declarations

- `Papers.arxiv_2609_04596.reservoir_lower_bound`: lower bounds on `|W|` after weighted
  Erdős–Szekeres regularization stops early with `s < paramSStar C₀ d k`.
- `Papers.arxiv_2609_04596.ramseyExponent`,
  `Papers.arxiv_2609_04596.ramseyUpperBound`: the inductive exponent
  `H(k) - Γ ψ(k) + Γ K₀ 𝒯_{r,d}` and ceiling `⌈exp(·)⌉`.
- `Papers.arxiv_2609_04596.offdiag_ramsey_flex`: flexible off-diagonal multicolour Ramsey upper
  bound `R(k) ≤ ⌈exp(H(k) - c θ_{r,d} ψ(k) + A_{r,d})⌉` for `3 ≤ d ≤ max 3 (log(2r))`,
  assuming `SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{lem:reservoir}`: `reservoir_lower_bound`.
- `\label{thm:offdiag-flex}`: `offdiag_ramsey_flex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_04596

/-! ### 1. Reservoir Lower Bound -/

section ReservoirBound

private lemma ramseyEntropy_ge_minCoord_mul_log_r {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i) :
    minCoord (fun i ↦ (k i : ℝ)) * Real.log (r : ℝ) ≤
      ramseyEntropy (fun i ↦ (k i : ℝ)) := by
  let kf : Fin r → ℝ := fun i ↦ (k i : ℝ)
  set m : ℝ := minCoord kf
  set B : ℝ := ∑ j, kf j
  have hm_pos : 0 < m := lt_minCoord_iff.mpr fun i ↦ Nat.cast_pos.mpr (hk i)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hB_ge_rm : (r : ℝ) * m ≤ B := by
    calc (r : ℝ) * m = ∑ _i : Fin r, m := by simp
      _ ≤ ∑ i : Fin r, kf i := Finset.sum_le_sum fun i _ ↦ minCoord_le kf i
  obtain ⟨i₀, hi₀⟩ := exists_minCoord_eq kf
  have hterm_nn : ∀ i : Fin r, 0 ≤ kf i * Real.log (B / kf i) := fun i ↦ by
    have hki_pos : 0 < kf i := Nat.cast_pos.mpr (hk i)
    have hki_le_B : kf i ≤ B :=
      Finset.single_le_sum (fun j _ ↦ (Nat.cast_nonneg (k j) : 0 ≤ kf j)) (Finset.mem_univ i)
    exact mul_nonneg hki_pos.le (Real.log_nonneg ((one_le_div hki_pos).mpr hki_le_B))
  have hsingle : kf i₀ * Real.log (B / kf i₀) ≤ ∑ i : Fin r, kf i * Real.log (B / kf i) :=
    Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀)
  have hlog_r : Real.log (r : ℝ) ≤ Real.log (B / kf i₀) := by
    refine Real.log_le_log hr_pos ?_
    rw [le_div_iff₀ (by rw [hi₀]; exact hm_pos), hi₀]
    exact hB_ge_rm
  rw [ramseyEntropy_eq_sum_log_div fun i ↦ Nat.cast_pos.mpr (hk i)]
  calc m * Real.log (r : ℝ)
      = kf i₀ * Real.log (r : ℝ) := by rw [hi₀]
    _ ≤ kf i₀ * Real.log (B / kf i₀) := mul_le_mul_of_nonneg_left hlog_r (Nat.cast_nonneg _)
    _ ≤ ∑ i : Fin r, kf i * Real.log (B / kf i) := hsingle

private lemma ramseyEntropy_ge_quarter_mul_log {r : ℕ} [NeZero r] (hr : 2 ≤ r) {k : Fin r → ℕ}
    (hk : ∀ i, 1 ≤ k i) (hψ : 0 < ramseyPotential (fun i ↦ (k i : ℝ))) :
    (1 / 4 : ℝ) * (r : ℝ) * minCoord (fun i ↦ (k i : ℝ)) * Real.log (2 * (r : ℝ)) ≤
      ramseyEntropy (fun i ↦ (k i : ℝ)) := by
  let kf : Fin r → ℝ := fun i ↦ (k i : ℝ)
  set m : ℝ := minCoord kf
  set M : ℝ := maxCoord kf
  set B : ℝ := ∑ j, kf j
  have hm_pos : 0 < m := lt_minCoord_iff.mpr fun i ↦ Nat.cast_pos.mpr (hk i)
  have hB_ge_rm : (r : ℝ) * m ≤ B := by
    calc (r : ℝ) * m = ∑ _i : Fin r, m := by simp
      _ ≤ ∑ i : Fin r, kf i := Finset.sum_le_sum fun i _ ↦ minCoord_le kf i
  have hB_gt : M * ((r : ℝ) + 1) / 2 < B := sum_gt_maxCoord_mul_r_add_one_div_two hr hψ
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos (minCoord_le_maxCoord kf)
  have hBM_ge : ((r : ℝ) + 1) / 2 ≤ B / M := (le_div_iff₀ hM_pos).mpr (by linarith)
  have hlog_r1 : (1 / 4 : ℝ) * Real.log (2 * (r : ℝ)) ≤ Real.log (((r : ℝ) + 1) / 2) := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hpow : 32 * (r : ℝ) ≤ ((r : ℝ) + 1) ^ 4 := by
      have h1 : (0 : ℝ) ≤ ((r : ℝ) - 2) ^ 2 * ((r : ℝ) ^ 2 + 8 * (r : ℝ) + 20) := by positivity
      nlinarith
    have hdiv_pow : 2 * (r : ℝ) ≤ (((r : ℝ) + 1) / 2) ^ 4 := by linarith
    have hlog := Real.log_le_log (by positivity) hdiv_pow
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos (by positivity) hm_pos) hB_ge_rm
  have hlog_BM : Real.log (((r : ℝ) + 1) / 2) ≤ Real.log (B / M) :=
    Real.log_le_log (by positivity) hBM_ge
  have hEnt_lb : B * Real.log (B / M) ≤ ramseyEntropy kf := by
    rw [ramseyEntropy_eq_sum_log_div (fun i ↦ Nat.cast_pos.mpr (hk i))]
    calc B * Real.log (B / M)
        = (∑ i, kf i) * Real.log (B / M) := rfl
      _ = ∑ i, kf i * Real.log (B / M) := Finset.sum_mul _ _ _
      _ ≤ ∑ i, kf i * Real.log (B / kf i) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.log_le_log (div_pos hB_pos hM_pos)
            (div_le_div_of_nonneg_left hB_pos.le (Nat.cast_pos.mpr (hk i)) (le_maxCoord kf i))
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog2r_nn : 0 ≤ (1 / 4 : ℝ) * Real.log (2 * (r : ℝ)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  calc (1 / 4 : ℝ) * (r : ℝ) * minCoord (fun i ↦ (k i : ℝ)) * Real.log (2 * (r : ℝ))
      = ((r : ℝ) * m) * ((1 / 4 : ℝ) * Real.log (2 * (r : ℝ))) := by ring
    _ ≤ B * Real.log (B / M) :=
        mul_le_mul hB_ge_rm (hlog_r1.trans hlog_BM) hlog2r_nn hB_pos.le
    _ ≤ ramseyEntropy kf := hEnt_lb

private lemma eta_inv_le_calTRD {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    1 / paramEta C₀ r d ≤ (1 / (16 * paramGamma * paramB C₀)) * calTRD r d := by
  rw [paramEta_def, paramGammaTheta_def]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hlog1 : 1 ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := (log_two_r_d_gt_one hr hd).le
  have hr_exp : (r : ℝ) * (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤
      (r : ℝ) ^ ((2 * (d : ℝ) ^ 2 - 1) / ((d : ℝ) - 1) ^ 2) := by
    conv_lhs => lhs; rw [← Real.rpow_one (r : ℝ)]
    rw [← Real.rpow_add hr_pos]
    refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
    rw [add_div' _ _ _ hd_sub_pos.ne', one_mul,
      div_le_div_iff₀ hd_sub_pos (sq_pos_of_pos hd_sub_pos)]
    nlinarith
  have hd_exp : (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) ≤
      (d : ℝ) ^ (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) ^ 2) := by
    refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
    rw [div_le_div_iff₀ hd_sub_pos (sq_pos_of_pos hd_sub_pos)]; nlinarith
  have hl_exp : (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) ≤
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ (2 * (d : ℝ) ^ 2 / ((d : ℝ) - 1) ^ 2) := by
    refine Real.rpow_le_rpow_of_exponent_le hlog1 ?_
    rw [div_le_div_iff₀ hd_sub_pos (sq_pos_of_pos hd_sub_pos)]; nlinarith
  have hden_le : (r : ℝ) * ((r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1))) ≤
      calTRD r d := by
    rw [calTRD_def]
    calc (r : ℝ) * ((r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
          (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
          (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)))
        = ((r : ℝ) * (r : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) *
            (d : ℝ) ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
            (Real.log (2 * (r : ℝ) * (d : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hr_exp hd_exp (by positivity) (by positivity)) hl_exp
          (by positivity) (by positivity)
  have hθ_inv_le : 1 / thetaRD C₀ r d ≤ (1 / paramB C₀) * calTRD r d / (r : ℝ) := by
    rw [thetaRD_def, one_div_div]
    have hdiv_r := div_le_div_of_nonneg_right hden_le hr_pos.le
    rw [mul_div_cancel_left₀ _ hr_pos.ne'] at hdiv_r
    calc _ * (paramB C₀)⁻¹ = (1 / paramB C₀) * _ := by rw [one_div, mul_comm]
      _ ≤ (1 / paramB C₀) * (calTRD r d / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_r (one_div_pos.mpr (paramB_pos hC₀)).le
      _ = (1 / paramB C₀) * calTRD r d / (r : ℝ) := by rw [mul_div_assoc']
  have hγ := paramGamma_pos
  have hθ_pos := thetaRD_pos hC₀ hr hd
  calc 1 / (16 * (paramGamma * thetaRD C₀ r d) / (r : ℝ))
      = (r : ℝ) / (16 * paramGamma) * (1 / thetaRD C₀ r d) := by
        field_simp [hr_pos.ne', hγ.ne', hθ_pos.ne']
    _ ≤ (r : ℝ) / (16 * paramGamma) * ((1 / paramB C₀) * calTRD r d / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hθ_inv_le (by positivity)
    _ = (1 / (16 * paramGamma * paramB C₀)) * calTRD r d := by field_simp [hr_pos.ne']

private lemma eta_mul_wCard_ge_one {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d)
    {m w : ℝ} (hm_ge : paramK0 C₀ * calTRD r d ≤ m) (hw_pos : 0 < w)
    (hlogW : (1 / 8 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) ≤ Real.log w) :
    1 ≤ paramEta C₀ r d * w := by
  have hK0_η : 64 * Real.log (1 / (16 * paramGamma * paramB C₀)) + 10000 ≤ paramK0 C₀ := by
    rw [paramK0_def]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT_pos := calTRD_pos hr hd
  have hT1 := calTRD_ge_one hr hd
  have hlogT_le : Real.log (calTRD r d) ≤ calTRD r d :=
    (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
  have hη_pos : 0 < paramEta C₀ r d := by
    rw [paramEta_def, paramGammaTheta_def]
    have := paramGamma_pos; have := thetaRD_pos hC₀ hr hd
    have hr_pos : (0 : ℝ) < r := by positivity
    positivity
  have h16_pos : 0 < 16 * paramGamma * paramB C₀ := by
    have := paramGamma_pos; have := paramB_pos hC₀; positivity
  have h1 : Real.log (1 / paramEta C₀ r d) ≤
      Real.log (1 / (16 * paramGamma * paramB C₀)) + Real.log (calTRD r d) :=
    (Real.log_le_log (one_div_pos.mpr hη_pos) (eta_inv_le_calTRD hC₀ hr hd)).trans_eq
      (Real.log_mul (one_div_pos.mpr h16_pos).ne' hT_pos.ne')
  have hlog_nn : 0 ≤ Real.log (1 / (16 * paramGamma * paramB C₀)) := by
    refine Real.log_nonneg ((one_le_div h16_pos).mpr ?_)
    rw [paramGamma_def]; nlinarith [paramB_lt_one C₀, paramB_pos hC₀]
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog2r_ge1 := log_two_mul_r_ge_one hr
  have h1_m : 1 ≤ paramK0 C₀ * calTRD r d :=
    one_le_mul_of_one_le_of_one_le (paramK0_ge_one C₀) hT1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (h1_m.trans hm_ge)
  have h3 : 8 * (Real.log (1 / (16 * paramGamma * paramB C₀)) + calTRD r d) ≤
      (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
    have hlog_le_T := le_mul_of_one_le_right hlog_nn hT1
    have hK0_T : 8 * (Real.log (1 / (16 * paramGamma * paramB C₀)) * calTRD r d + calTRD r d) ≤
        paramK0 C₀ * calTRD r d := by
      have hlin : 8 * (Real.log (1 / (16 * paramGamma * paramB C₀)) + 1) ≤
          64 * Real.log (1 / (16 * paramGamma * paramB C₀)) + 10000 := by linarith [hlog_nn]
      calc 8 * (Real.log (1 / (16 * paramGamma * paramB C₀)) * calTRD r d + calTRD r d)
          = (8 * (Real.log (1 / (16 * paramGamma * paramB C₀)) + 1)) * calTRD r d := by ring
        _ ≤ paramK0 C₀ * calTRD r d :=
            mul_le_mul_of_nonneg_right (hlin.trans hK0_η) hT_pos.le
    have hm_le_rml : m ≤ (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
      have h1_rm : 1 ≤ (r : ℝ) * Real.log (2 * (r : ℝ)) := by nlinarith
      calc m = m * 1 := (mul_one m).symm
        _ ≤ m * ((r : ℝ) * Real.log (2 * (r : ℝ))) := mul_le_mul_of_nonneg_left h1_rm hm_pos.le
        _ = (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by ring
    linarith [hlog_le_T, hK0_T, hm_ge, hm_le_rml]
  have hlog_inv_η : Real.log (1 / paramEta C₀ r d) ≤ Real.log w := by linarith
  have hinv_le_W := (Real.log_le_log_iff (one_div_pos.mpr hη_pos) hw_pos).mp hlog_inv_η
  exact (div_le_iff₀ hw_pos).mp ((one_div_le hη_pos hw_pos).mp hinv_le_W)

/-- **Reservoir lower bound**: after weighted Erdős–Szekeres regularization stops
early with `s < paramSStar C₀ d k`, the reservoir `W` satisfies `η |W| ≥ 1`,
`|W| ≥ 2 r t exp(r t Ξ)`, and `|W| ≥ p_i^(-t) exp(Π_i t)` for every colour `i`. -/
theorem reservoir_lower_bound {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))))
    {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hψ : 0 < @ramseyPotential r ⟨by omega⟩ (fun i ↦ (k i : ℝ)))
    (hm_ge : paramK0 C₀ * calTRD r d ≤ @minCoord r ⟨by omega⟩ (fun i ↦ (k i : ℝ)))
    {N : ℕ} (hN : ramseyEntropy (fun i ↦ (k i : ℝ)) -
      paramGammaTheta C₀ r d * @ramseyPotential r ⟨by omega⟩ (fun i ↦ (k i : ℝ)) ≤
        Real.log (N : ℝ))
    {sVec : Fin r → ℕ} {wCard : ℕ}
    (hs_lt : ∑ i, sVec i < @paramSStar C₀ r ⟨by omega⟩ d k)
    (hsize : (N : ℝ) * (1 + paramEta C₀ r d) ^ (∑ i, sVec i) *
      ∏ i, ((k i : ℝ) / (∑ j, (k j : ℝ))) ^ sVec i ≤ (wCard : ℝ)) :
    1 ≤ paramEta C₀ r d * (wCard : ℝ) ∧
      2 * (r : ℝ) * (@paramT C₀ r ⟨by omega⟩ d k : ℝ) *
          Real.exp ((r : ℝ) * (@paramT C₀ r ⟨by omega⟩ d k : ℝ) *
            bookXi C₀ r d (paramLam0 C₀ d k) (bookMaxL (paramDelta C₀ d k))) ≤ (wCard : ℝ) ∧
      ∀ i, (paramP C₀ d k i) ^ (-((@paramT C₀ r ⟨by omega⟩ d k : ℕ) : ℤ)) *
          Real.exp (bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) *
            (@paramT C₀ r ⟨by omega⟩ d k : ℝ)) ≤ (wCard : ℝ) := by
  let _ : NeZero r := ⟨by omega⟩
  have hparams := parameter_selection_bounds hC₀ hr hd hd_max hk hψ hm_ge
  obtain ⟨hp_win, hp_pos, _, _, hδ, hlam0_ge, _, _, hPi_ub, hXi_ub, hθsq⟩ := hparams
  have hr_pos : (0 : ℝ) < r := by positivity
  have hθ_pos : 0 < thetaRD C₀ r d := thetaRD_pos hC₀ hr hd
  have hθ_lt : thetaRD C₀ r d < paramB C₀ := thetaRD_lt_paramB hC₀ hr hd
  have hθ_le_1 : thetaRD C₀ r d ≤ 1 := (hθ_lt.trans (paramB_lt_one C₀)).le
  have hlog2r_ge1 := log_two_mul_r_ge_one hr
  set m : ℝ := minCoord (fun i ↦ (k i : ℝ))
  have hm_ge_K0 : paramK0 C₀ ≤ m := by
    nlinarith [calTRD_ge_one hr hd, paramK0_ge_one C₀, hm_ge]
  have hm_pos : 0 < m := lt_of_lt_of_le (by linarith [paramK0_ge_one C₀]) hm_ge_K0
  have hEnt := ramseyEntropy_ge_quarter_mul_log hr hk hψ
  have hΓψ_le : paramGammaTheta C₀ r d * ramseyPotential (fun i ↦ (k i : ℝ)) ≤
      (1 / 16 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
    have hψ_le : ramseyPotential (fun i ↦ (k i : ℝ)) ≤ m :=
      ramseyPotential_le_minCoord fun i ↦ Nat.cast_nonneg _
    have hΓ_le : paramGammaTheta C₀ r d ≤ paramGamma * paramB C₀ := by
      rw [paramGammaTheta_def]; exact mul_le_mul_of_nonneg_left hθ_lt.le paramGamma_pos.le
    have h1 : paramGammaTheta C₀ r d * ramseyPotential (fun i ↦ (k i : ℝ)) ≤
        paramGamma * paramB C₀ * m :=
      mul_le_mul hΓ_le hψ_le (ramseyPotential_nonneg _)
        (mul_nonneg paramGamma_pos.le (paramB_pos hC₀).le)
    have h2 : paramGamma * paramB C₀ ≤ (1 / 16 : ℝ) * (r : ℝ) * Real.log (2 * (r : ℝ)) := by
      rw [paramGamma_def]; have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have hb := paramB_lt_one C₀; nlinarith
    have h3 : (1 / 16 : ℝ) * (r : ℝ) * Real.log (2 * (r : ℝ)) * m =
        (1 / 16 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by ring
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 hm_pos.le).trans_eq h3)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have h0 : 0 < (3 / 16 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by positivity
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    by_contra hle; push Not at hle
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    simp [hN0] at hlogN_pos
  have hq := q_window_of_potential_pos hr hk hψ
  set q : Fin r → ℝ := fun i ↦ (k i : ℝ) / (∑ j, (k j : ℝ))
  have hq_ge : ∀ i, 1 / (2 * (r : ℝ)) ≤ q i := fun i ↦ (hq i).1.le
  have hq_pos : ∀ i, 0 < q i := fun i ↦ lt_of_lt_of_le (by positivity) (hq_ge i)
  have hη_pos : 0 < paramEta C₀ r d := by
    rw [paramEta_def, paramGammaTheta_def]; have := paramGamma_pos; positivity
  have hW_pos : (0 : ℝ) < (wCard : ℝ) := by
    have hprod_pos : 0 < ∏ i, q i ^ sVec i := Finset.prod_pos fun i _ ↦ pow_pos (hq_pos i) _
    exact lt_of_lt_of_le (mul_pos (mul_pos hN_pos (pow_pos (by linarith) _)) hprod_pos) hsize
  have hθm_ge2 : 2 ≤ thetaRD C₀ r d * m := by
    have h1 : paramCrnd ≤ thetaRD C₀ r d * m := by
      calc paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * m := hθsq
        _ = thetaRD C₀ r d * (thetaRD C₀ r d * m) := by ring
        _ ≤ 1 * (thetaRD C₀ r d * m) := mul_le_mul_of_nonneg_right hθ_le_1 (by positivity)
        _ = thetaRD C₀ r d * m := one_mul _
    rw [paramCrnd_def] at h1; linarith
  have hs_le_real : (∑ i, sVec i : ℝ) ≤ 5 * paramGammaTheta C₀ r d * (r : ℝ) * m := by
    have hs_real : (∑ i, sVec i : ℝ) < 4 * paramGammaTheta C₀ r d * (r : ℝ) * m := by
      have : ((∑ i, sVec i : ℕ) : ℝ) < (paramSStar C₀ d k : ℝ) := by exact_mod_cast hs_lt
      rw [paramSStar_def] at this
      by_contra hge; push Not at hge
      have hceil : paramSStar C₀ d k ≤ ∑ i, sVec i := Nat.ceil_le.mpr (by exact_mod_cast hge)
      omega
    have hΓrm_ge_1 : 1 ≤ paramGammaTheta C₀ r d * (r : ℝ) * m := by
      have h1 : paramCrnd ≤ thetaRD C₀ r d * m := by
        calc paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * m := hθsq
          _ = thetaRD C₀ r d * (thetaRD C₀ r d * m) := by ring
          _ ≤ 1 * (thetaRD C₀ r d * m) := mul_le_mul_of_nonneg_right hθ_le_1 (by positivity)
          _ = thetaRD C₀ r d * m := one_mul _
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      rw [paramCrnd_def] at h1; rw [paramGammaTheta_def, paramGamma_def]; nlinarith
    linarith
  have hs_log_bound : (∑ i, sVec i : ℝ) * Real.log (2 * (r : ℝ)) ≤
      (1 / 16 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
    have hΓ_lt : 5 * paramGammaTheta C₀ r d ≤ 1 / 16 := by
      rw [paramGammaTheta_def, paramGamma_def]; nlinarith [hθ_le_1]
    have h1 : 5 * paramGammaTheta C₀ r d * (r : ℝ) * m * Real.log (2 * (r : ℝ)) ≤
        (1 / 16 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hΓ_lt hr_pos.le) hm_pos.le) (by linarith)
    exact (mul_le_mul_of_nonneg_right hs_le_real (by linarith)).trans h1
  have hlogW_lb : (1 / 8 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) ≤ Real.log (wCard : ℝ) := by
    have hprod_ge : (1 / (2 * (r : ℝ))) ^ (∑ i, sVec i) ≤ ∏ i, q i ^ sVec i := by
      calc (1 / (2 * (r : ℝ))) ^ (∑ i, sVec i)
          = ∏ i ∈ (Finset.univ : Finset (Fin r)), (1 / (2 * (r : ℝ))) ^ sVec i :=
            (Finset.prod_pow_eq_pow_sum (s := (Finset.univ : Finset (Fin r))) (f := sVec)
              (a := 1 / (2 * (r : ℝ)))).symm
        _ ≤ ∏ i ∈ (Finset.univ : Finset (Fin r)), q i ^ sVec i := by
            gcongr with i _; exact hq_ge i
    have hsize_1 : (N : ℝ) * (1 / (2 * (r : ℝ))) ^ (∑ i, sVec i) ≤ (wCard : ℝ) := by
      have h1 : (N : ℝ) * 1 * (1 / (2 * (r : ℝ))) ^ (∑ i, sVec i) ≤
          (N : ℝ) * (1 + paramEta C₀ r d) ^ (∑ i, sVec i) * ∏ i, q i ^ sVec i :=
        mul_le_mul (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hN_pos.le)
          hprod_ge (by positivity) (by positivity)
      linarith [hsize]
    have hlog1 := Real.log_le_log (by positivity) hsize_1
    rw [Real.log_mul hN_pos.ne' (by positivity), Real.log_pow, one_div, Real.log_inv] at hlog1
    push_cast at hlog1
    linarith [hN, hEnt, hΓψ_le, hs_log_bound]
  have hη_W : 1 ≤ paramEta C₀ r d * (wCard : ℝ) :=
    eta_mul_wCard_ge_one hC₀ hr hd hm_ge hW_pos hlogW_lb
  have hW_book : 2 * (r : ℝ) * (paramT C₀ d k : ℝ) *
      Real.exp ((r : ℝ) * (paramT C₀ d k : ℝ) *
        bookXi C₀ r d (paramLam0 C₀ d k) (bookMaxL (paramDelta C₀ d k))) ≤ (wCard : ℝ) := by
    have ht_ge1 : 1 ≤ paramT C₀ d k := by
      rw [paramT_def]; exact Nat.le_floor (by norm_num; linarith)
    have ht_pos : (0 : ℝ) < (paramT C₀ d k : ℝ) := Nat.cast_pos.mpr ht_ge1
    have hrml_nn : 0 ≤ (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by positivity
    have hlog_le : Real.log (2 * (r : ℝ) * (paramT C₀ d k : ℝ) *
        Real.exp ((r : ℝ) * (paramT C₀ d k : ℝ) *
          bookXi C₀ r d (paramLam0 C₀ d k) (bookMaxL (paramDelta C₀ d k)))) ≤
        Real.log (wCard : ℝ) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      linarith [hXi_ub, hlogW_lb, hrml_nn]
    exact (Real.log_le_log_iff (by positivity) hW_pos).mp hlog_le
  have hW_page : ∀ i, (paramP C₀ d k i) ^ (-((paramT C₀ d k : ℕ) : ℤ)) *
      Real.exp (bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) *
        (paramT C₀ d k : ℝ)) ≤ (wCard : ℝ) := by
    intro i
    have ht_le_θm : (paramT C₀ d k : ℝ) ≤ thetaRD C₀ r d * m :=
      Nat.floor_le (mul_nonneg hθ_pos.le hm_pos.le)
    have hlog_p : Real.log (1 / paramP C₀ d k i) ≤ Real.log (3 * (r : ℝ)) := by
      refine Real.log_le_log (one_div_pos.mpr (hp_pos i)) ?_
      exact (one_div_le_one_div_of_le (div_pos zero_lt_one (by positivity)) (hp_win i).1).trans
        (by rw [one_div_one_div])
    have hlog3r : Real.log (3 * (r : ℝ)) ≤ 2 * Real.log (2 * (r : ℝ)) := by
      have h1 : 3 * (r : ℝ) ≤ (2 * (r : ℝ)) ^ 2 := by
        have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith
      calc Real.log (3 * (r : ℝ))
          ≤ Real.log ((2 * (r : ℝ)) ^ 2) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log (2 * (r : ℝ)) := by rw [Real.log_pow, Nat.cast_ofNat]
    have hPi_small : bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) ≤ 1 := by
      have h1 := hPi_ub i
      have h3z : 3 * paramZeta + 6 / paramA ≤ 1 := by rw [paramZeta_def, paramA_def]; norm_num
      calc bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k)
          ≤ (3 * paramZeta + 6 / paramA) * thetaRD C₀ r d := h1
        _ ≤ 1 * 1 := mul_le_mul h3z hθ_le_1 hθ_pos.le zero_le_one
        _ = 1 := one_mul 1
    have hPi_nn : 0 ≤ bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) := by
      rw [bookPi_def]
      have hδ_pos := (hδ i).1; have hδ_le := (hδ i).2
      have hlogδ : 0 ≤ Real.log (1 / paramDelta C₀ d k i) :=
        Real.log_nonneg ((one_le_div hδ_pos).mpr ((hδ_le.trans (min_le_right _ _)).trans
          (by norm_num)))
      have hlogp : 0 ≤ Real.log (1 / paramP C₀ d k i) :=
        Real.log_nonneg ((one_le_div (hp_pos i)).mpr
          ((hp_win i).2.trans ((div_le_one hr_pos).mpr (by exact_mod_cast (by omega : 2 ≤ r)))))
      have hlam0_pos : 0 < paramLam0 C₀ d k :=
        lt_of_lt_of_le (by norm_num)
          ((le_max_left (2 : ℝ) (6 * bookMaxL (paramDelta C₀ d k))).trans hlam0_ge)
      have hpi := hp_pos i
      positivity
    have hlogp_nn : 0 ≤ Real.log (1 / paramP C₀ d k i) :=
      Real.log_nonneg ((one_le_div (hp_pos i)).mpr
        ((hp_win i).2.trans ((div_le_one hr_pos).mpr (by exact_mod_cast (by omega : 2 ≤ r)))))
    have hterm_le : (paramT C₀ d k : ℝ) * Real.log (1 / paramP C₀ d k i) +
        bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) *
          (paramT C₀ d k : ℝ) ≤
        (1 / 8 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by
      have h1 : (paramT C₀ d k : ℝ) * (Real.log (1 / paramP C₀ d k i) +
          bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k)) ≤
          (thetaRD C₀ r d * m) * (2 * Real.log (2 * (r : ℝ)) + 1) :=
        mul_le_mul ht_le_θm (add_le_add (hlog_p.trans hlog3r) hPi_small)
          (add_nonneg hlogp_nn hPi_nn) (by positivity)
      have h2 : 2 * Real.log (2 * (r : ℝ)) + 1 ≤ 3 * Real.log (2 * (r : ℝ)) := by
        linarith only [hlog2r_ge1]
      have h3 : thetaRD C₀ r d * 3 ≤ (1 / 8 : ℝ) * (r : ℝ) := by
        have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
        calc thetaRD C₀ r d * 3 ≤ paramB C₀ * 3 := mul_le_mul_of_nonneg_right hθ_lt.le (by norm_num)
          _ ≤ (1 / 1024 : ℝ) * 3 :=
              mul_le_mul_of_nonneg_right (paramB_le_one_div_1024 C₀) (by norm_num)
          _ ≤ (1 / 8 : ℝ) * (r : ℝ) := by linarith only [hr2]
      calc (paramT C₀ d k : ℝ) * Real.log (1 / paramP C₀ d k i) +
            bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) *
              (paramT C₀ d k : ℝ)
          = (paramT C₀ d k : ℝ) * (Real.log (1 / paramP C₀ d k i) +
              bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k)) := by ring
        _ ≤ (thetaRD C₀ r d * m) * (3 * Real.log (2 * (r : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (thetaRD C₀ r d * 3) * m * Real.log (2 * (r : ℝ)) := by ring
        _ ≤ (1 / 8 : ℝ) * (r : ℝ) * m * Real.log (2 * (r : ℝ)) := by gcongr
    have hlog_lhs : Real.log ((paramP C₀ d k i) ^ (-((paramT C₀ d k : ℕ) : ℤ)) *
        Real.exp (bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) *
          (paramT C₀ d k : ℝ))) ≤ Real.log (wCard : ℝ) := by
      have hp_ne := (hp_pos i).ne'
      rw [Real.log_mul (zpow_ne_zero _ hp_ne) (Real.exp_pos _).ne', Real.log_zpow, Real.log_exp,
        Int.cast_neg, Int.cast_natCast, neg_mul,
        show -((paramT C₀ d k : ℝ) * Real.log (paramP C₀ d k i)) =
          (paramT C₀ d k : ℝ) * Real.log (1 / paramP C₀ d k i) by rw [one_div, Real.log_inv]; ring]
      exact hterm_le.trans hlogW_lb
    exact (Real.log_le_log_iff (mul_pos (zpow_pos (hp_pos i) _) (Real.exp_pos _)) hW_pos).mp
      hlog_lhs
  exact ⟨hη_W, hW_book, hW_page⟩

end ReservoirBound

/-! ### 2. Monochromatic Clique Assembly Bridges -/

section CliqueBridges

private lemma isContained_completeGraph_of_isClique {V : Type*} {r N : ℕ}
    {C : SimpleGraph.TopEdgeLabeling V (Fin r)} {i : Fin r} {S : Finset V}
    (hcl : (C.labelGraph i).IsClique (S : Set V)) (hm : N ≤ S.card) :
    SimpleGraph.IsContained (⊤ : SimpleGraph (Fin N)) (C.labelGraph i) := by
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hm
  let e : Fin N ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'card])).symm
  refine ⟨⟨⟨fun x ↦ (e x).1, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ e.injective (Subtype.ext hxy)⟩⟩
  exact hcl (hS'sub (e x).2) (hS'sub (e y).2) (fun h ↦ hxy (e.injective (Subtype.ext h)))

private lemma isClique_union_of_isColorBook {V : Type*} [DecidableEq V] {r : ℕ}
    {C : SimpleGraph.TopEdgeLabeling V (Fin r)} {i : Fin r} {S W T : Finset V}
    (hS : (C.labelGraph i).IsClique (S : Set V))
    (hattach : ∀ u ∈ S, ∀ w ∈ W, ∃ h : u ≠ w, C.get u w h = i)
    (hTW : T ⊆ W) (hT : (C.labelGraph i).IsClique (T : Set V)) :
    (C.labelGraph i).IsClique ((S ∪ T : Finset V) : Set V) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxS | hxT <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyS | hyT
  · exact hS hxS hyS hxy
  · obtain ⟨hne, hget⟩ := hattach x hxS y (hTW hyT)
    exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hne, hget⟩
  · obtain ⟨hne, hget⟩ := hattach y hyS x (hTW hxT)
    exact ((SimpleGraph.TopEdgeLabeling.labelGraph_adj y x).mpr ⟨hne, hget⟩).symm
  · exact hT hxT hyT hxy

private lemma exists_ramsey_clique_in_finset {N r : ℕ}
    (C : SimpleGraph.TopEdgeLabeling (Fin N) (Fin r))
    (P : Finset (Fin N)) (c : Fin r → ℕ)
    (hmP : SimpleGraph.multicolorCliqueRamsey c ≤ P.card) :
    ∃ (j : Fin r) (K : Finset (Fin N)),
      K ⊆ P ∧ K.card = c j ∧ (C.labelGraph j).IsClique (K : Set (Fin N)) := by
  set m : ℕ := SimpleGraph.multicolorCliqueRamsey c
  obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hmP
  let e : Fin m ≃ P' := (Fintype.equivFinOfCardEq (by simp [hP'card])).symm
  let ι : Fin m → Fin N := fun x ↦ (e x).1
  have hι : Function.Injective ι := fun x y hxy ↦ e.injective (Subtype.ext hxy)
  let g : (⊤ : SimpleGraph (Fin m)) →g (⊤ : SimpleGraph (Fin N)) := ⟨ι, fun {a b} hab ↦ hι.ne hab⟩
  let C' : SimpleGraph.TopEdgeLabeling (Fin m) (Fin r) := SimpleGraph.EdgeLabeling.pullback C g
  obtain ⟨j, ⟨f⟩⟩ :=
    SimpleGraph.isEdgeRamsey_iff.mp (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey c) C'
  let K : Finset (Fin N) := Finset.univ.image (fun x : Fin (c j) ↦ ι (f x))
  have hinj : Function.Injective (fun x : Fin (c j) ↦ ι (f x)) := fun a b hab ↦ f.injective (hι hab)
  refine ⟨j, K, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact hP'sub (e (f x)).2
  · rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  · intro u hu v hv huv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
    have hxy : x ≠ y := fun h ↦ huv (by subst h; rfl)
    have hadj : (C'.labelGraph j).Adj (f x) (f y) := f.toHom.map_adj hxy
    rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hadj
    obtain ⟨_, hcol⟩ := hadj
    dsimp only [C'] at hcol
    rw [SimpleGraph.EdgeLabeling.pullback_apply] at hcol
    exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj (ι (f x)) (ι (f y))).mpr ⟨huv, hcol⟩

end CliqueBridges

/-! ### 3. Flexible Off-Diagonal Ramsey Bound -/

section OffDiagonalInduction

/-- The inductive exponent `H(k) - Γ ψ(k) + Γ K₀ 𝒯_{r,d}`. -/
noncomputable def ramseyExponent (C₀ : ℝ) (r d : ℕ) [NeZero r] (k : Fin r → ℕ) : ℝ :=
  ramseyEntropy (fun i ↦ (k i : ℝ)) -
    paramGammaTheta C₀ r d * ramseyPotential (fun i ↦ (k i : ℝ)) +
    paramGammaTheta C₀ r d * (paramK0 C₀ * calTRD r d)

/-- Definitional unfolding of `ramseyExponent`. -/
lemma ramseyExponent_def (C₀ : ℝ) (r d : ℕ) [NeZero r] (k : Fin r → ℕ) :
    ramseyExponent C₀ r d k = ramseyEntropy (fun i ↦ (k i : ℝ)) -
      paramGammaTheta C₀ r d * ramseyPotential (fun i ↦ (k i : ℝ)) +
      paramGammaTheta C₀ r d * (paramK0 C₀ * calTRD r d) := rfl

/-- The inductive Ramsey upper bound `⌈exp(ramseyExponent C₀ r d k)⌉`. -/
noncomputable def ramseyUpperBound (C₀ : ℝ) (r d : ℕ) [NeZero r] (k : Fin r → ℕ) : ℕ :=
  Nat.ceil (Real.exp (ramseyExponent C₀ r d k))

/-- Definitional unfolding of `ramseyUpperBound`. -/
lemma ramseyUpperBound_def (C₀ : ℝ) (r d : ℕ) [NeZero r] (k : Fin r → ℕ) :
    ramseyUpperBound C₀ r d k = Nat.ceil (Real.exp (ramseyExponent C₀ r d k)) := rfl

private lemma ramseyExponent_nonneg {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} [NeZero r]
    (hr : 2 ≤ r) (hd : 3 ≤ d) {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i) :
    0 ≤ ramseyExponent C₀ r d k := by
  have hθ_pos := thetaRD_pos hC₀ hr hd
  have hθ_lt := thetaRD_lt_paramB hC₀ hr hd
  have hΓ_pos : 0 < paramGammaTheta C₀ r d := by
    rw [paramGammaTheta_def]; exact mul_pos paramGamma_pos hθ_pos
  have hΓ_lt : paramGammaTheta C₀ r d < 1 / 2 := by
    rw [paramGammaTheta_def, paramGamma_def]; linarith [paramB_lt_one C₀]
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have h12 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
    rw [Real.exp_neg] at h12
    have h_half : Real.exp (1 / 2 : ℝ) < 2 := by
      rw [← inv_inv (2 : ℝ), lt_inv_comm₀ (Real.exp_pos _) (by norm_num)]; simpa using h12
    have hlog_lt := Real.log_lt_log (Real.exp_pos _) h_half
    rw [Real.log_exp] at hlog_lt
    exact hlog_lt.le
  have hlog_r : 1 / 2 ≤ Real.log (r : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hr))
  have hm_nn : 0 ≤ minCoord (fun i ↦ (k i : ℝ)) := le_minCoord_iff.mpr fun i ↦ Nat.cast_nonneg _
  have hψ_le : ramseyPotential (fun i ↦ (k i : ℝ)) ≤ minCoord (fun i ↦ (k i : ℝ)) :=
    ramseyPotential_le_minCoord fun i ↦ Nat.cast_nonneg _
  have hEnt := ramseyEntropy_ge_minCoord_mul_log_r hr hk
  have hA_nn : 0 ≤ paramGammaTheta C₀ r d * (paramK0 C₀ * calTRD r d) :=
    mul_nonneg hΓ_pos.le (mul_nonneg (by linarith [paramK0_ge_one C₀]) (calTRD_pos hr hd).le)
  have h1 : paramGammaTheta C₀ r d * ramseyPotential (fun i ↦ (k i : ℝ)) ≤
      Real.log (r : ℝ) * minCoord (fun i ↦ (k i : ℝ)) :=
    mul_le_mul (hΓ_lt.le.trans hlog_r) hψ_le (ramseyPotential_nonneg _)
      (le_trans (by norm_num) hlog_r)
  rw [ramseyExponent_def]; linarith

private lemma ramseyUpperBound_le_of_add_log_two_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    {r d : ℕ} [NeZero r] (hr : 2 ≤ r) (hd : 3 ≤ d) {c : Fin r → ℕ} (hc : ∀ i, 1 ≤ c i)
    {M : ℕ} (hM : Real.exp (ramseyExponent C₀ r d c + Real.log 2) ≤ (M : ℝ)) :
    ramseyUpperBound C₀ r d c ≤ M := by
  have hexp_ge1 : 1 ≤ Real.exp (ramseyExponent C₀ r d c) :=
    Real.one_le_exp (ramseyExponent_nonneg hC₀ hr hd hc)
  have hceil_lt : (ramseyUpperBound C₀ r d c : ℝ) < Real.exp (ramseyExponent C₀ r d c) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h2_eq : 2 * Real.exp (ramseyExponent C₀ r d c) =
      Real.exp (ramseyExponent C₀ r d c + Real.log 2) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hlt : (ramseyUpperBound C₀ r d c : ℝ) < (M : ℝ) := by linarith
  exact_mod_cast hlt.le

private lemma log_one_add_ge_half {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    η / 2 ≤ Real.log (1 + η) := by
  have h1 : 2 * η / (η + 2) ≤ Real.log (1 + η) := by
    simpa [add_comm] using Real.le_log_one_add_of_nonneg hη0
  have h2 : η / 2 ≤ 2 * η / (η + 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  exact h2.trans h1

private lemma log_one_sub_inv_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2) :
    Real.log (1 / (1 - x)) ≤ 2 * x := by
  have h1x : 0 < 1 - x := by linarith
  have hbound : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ h1x]; nlinarith
  have hlog := Real.log_le_log (one_div_pos.mpr h1x) hbound
  have hsub := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * x)
  linarith

private lemma real_log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma offdiag_case_s_eq_sStar {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} [NeZero r]
    (hr : 2 ≤ r) (hd : 3 ≤ d) {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hψ : 0 < ramseyPotential (fun i ↦ (k i : ℝ)))
    (hθsq : paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * minCoord (fun i ↦ (k i : ℝ)))
    {N : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ)) (hN : ramseyExponent C₀ r d k ≤ Real.log (N : ℝ))
    {sVec : Fin r → ℕ} {wCard : ℕ}
    (hs_eq : ∑ i, sVec i = paramSStar C₀ d k)
    (hs_lt_k : ∀ i, sVec i < k i)
    (hsize : (N : ℝ) * (1 + paramEta C₀ r d) ^ (∑ i, sVec i) *
      ∏ i, ((k i : ℝ) / (∑ j, (k j : ℝ))) ^ sVec i ≤ (wCard : ℝ))
    (ih_c : SimpleGraph.multicolorCliqueRamsey (fun i ↦ k i - sVec i) ≤
      ramseyUpperBound C₀ r d (fun i ↦ k i - sVec i)) :
    SimpleGraph.multicolorCliqueRamsey (fun i ↦ k i - sVec i) ≤ wCard := by
  let c : Fin r → ℕ := fun i ↦ k i - sVec i
  have hc_ge1 : ∀ i, 1 ≤ c i := fun i ↦ Nat.sub_pos_of_lt (hs_lt_k i)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hθ_pos := thetaRD_pos hC₀ hr hd
  have hθ_lt := thetaRD_lt_paramB hC₀ hr hd
  have hθ_le_1 : thetaRD C₀ r d ≤ 1 := (hθ_lt.trans (paramB_lt_one C₀)).le
  have hΓ_pos : 0 < paramGammaTheta C₀ r d := by
    rw [paramGammaTheta_def]; exact mul_pos paramGamma_pos hθ_pos
  have hη_pos : 0 < paramEta C₀ r d := by rw [paramEta_def]; positivity
  have hη_le1 : paramEta C₀ r d ≤ 1 := by
    calc paramEta C₀ r d
        = 16 * (paramGamma * thetaRD C₀ r d) / (r : ℝ) := by
          rw [paramEta_def, paramGammaTheta_def]
      _ ≤ 16 * ((1 / 1000000 : ℝ) * 1) / 2 := by
          refine div_le_div₀ (by positivity) ?_ (by norm_num) (by exact_mod_cast hr)
          rw [paramGamma_def]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_le_1 (by norm_num))
            (by norm_num)
      _ ≤ 1 := by norm_num
  let kf : Fin r → ℝ := fun i ↦ (k i : ℝ)
  let u : Fin r → ℝ := fun i ↦ (sVec i : ℝ)
  have hkf_pos : ∀ i, 0 < kf i := fun i ↦ Nat.cast_pos.mpr (hk i)
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ Nat.cast_nonneg _
  have hcf_eq : (fun i ↦ (c i : ℝ)) = (fun i ↦ kf i - u i) := by
    ext i; dsimp only [c, kf, u]; rw [Nat.cast_sub (hs_lt_k i).le]
  have hcf_pos : ∀ i, 0 < kf i - u i := fun i ↦ by
    have hi : (c i : ℝ) = kf i - u i := congr_fun hcf_eq i
    rw [← hi]; exact Nat.cast_pos.mpr (hc_ge1 i)
  have hq_pos : ∀ i, 0 < kf i / ∑ j, kf j := fun i ↦
    div_pos (hkf_pos i) (Finset.sum_pos (fun j _ ↦ hkf_pos j) Finset.univ_nonempty)
  have hW_pos : (0 : ℝ) < (wCard : ℝ) := by
    have hprod_pos : 0 < ∏ i, (kf i / ∑ j, kf j) ^ sVec i :=
      Finset.prod_pos fun i _ ↦ pow_pos (hq_pos i) _
    exact lt_of_lt_of_le (mul_pos (mul_pos hN_pos (pow_pos (by linarith) _)) hprod_pos) hsize
  have hlogW : ramseyExponent C₀ r d k + (∑ i, sVec i : ℝ) * Real.log (1 + paramEta C₀ r d) +
      ∑ i, u i * Real.log (kf i / ∑ j, kf j) ≤ Real.log (wCard : ℝ) := by
    have hlog := Real.log_le_log (by
      have hprod_pos : 0 < ∏ i, (kf i / ∑ j, kf j) ^ sVec i :=
        Finset.prod_pos fun i _ ↦ pow_pos (hq_pos i) _
      exact mul_pos (mul_pos hN_pos (pow_pos (by linarith) _)) hprod_pos) hsize
    rw [Real.log_mul (mul_ne_zero hN_pos.ne' (pow_ne_zero _ (by linarith)))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hq_pos i).ne'),
      Real.log_mul hN_pos.ne' (pow_ne_zero _ (by linarith)),
      Real.log_pow, Real.log_prod (fun i _ ↦ pow_ne_zero _ (hq_pos i).ne')] at hlog
    simp_rw [Real.log_pow] at hlog
    push_cast at hlog ⊢
    linarith
  have hkl := entropy_kl_identity kf u hkf_pos hu_nn hcf_pos
  have hpot := potential_step_bound hkf_pos hψ hu_nn hcf_pos hΓ_pos
  have hlog1η : paramEta C₀ r d / 2 ≤ Real.log (1 + paramEta C₀ r d) :=
    log_one_add_ge_half hη_pos.le hη_le1
  have hs_sum_u : ∑ i, u i = (∑ i, sVec i : ℝ) := rfl
  have hs_ge_sStar : 4 * paramGammaTheta C₀ r d * (r : ℝ) * minCoord kf ≤ (∑ i, sVec i : ℝ) :=
    by
    have hs_eq_r : (paramSStar C₀ d k : ℝ) = (∑ i, sVec i : ℝ) := by exact_mod_cast hs_eq.symm
    rw [← hs_eq_r, paramSStar_def]; exact Nat.le_ceil _
  have hΔ_nn := deltaEntropy_nonneg hkf_pos hu_nn hcf_pos
  have hs_eta_ge : 4 * paramGammaTheta C₀ r d * (∑ i, u i) / (r : ℝ) +
      16 * (paramGammaTheta C₀ r d) ^ 2 * minCoord kf ≤
      (∑ i, sVec i : ℝ) * Real.log (1 + paramEta C₀ r d) := by
    have hs_sum_nn : 0 ≤ (∑ i, sVec i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h1 : (∑ i, sVec i : ℝ) * (paramEta C₀ r d / 2) ≤
        (∑ i, sVec i : ℝ) * Real.log (1 + paramEta C₀ r d) :=
      mul_le_mul_of_nonneg_left hlog1η hs_sum_nn
    have hid : (∑ i, sVec i : ℝ) * (paramEta C₀ r d / 2) =
        8 * paramGammaTheta C₀ r d * (∑ i, sVec i : ℝ) / (r : ℝ) := by
      rw [paramEta_def]; ring
    have h2 : 16 * (paramGammaTheta C₀ r d) ^ 2 * minCoord kf ≤
        4 * paramGammaTheta C₀ r d * (∑ i, sVec i : ℝ) / (r : ℝ) := by
      calc 16 * (paramGammaTheta C₀ r d) ^ 2 * minCoord kf
          = 4 * paramGammaTheta C₀ r d * (4 * paramGammaTheta C₀ r d * (r : ℝ) * minCoord kf) /
              (r : ℝ) := by field_simp [hr_pos.ne']; ring
        _ ≤ 4 * paramGammaTheta C₀ r d * (∑ i, sVec i : ℝ) / (r : ℝ) := by
            gcongr
    have htwice : 8 * paramGammaTheta C₀ r d * (∑ i, sVec i : ℝ) / (r : ℝ) =
        4 * paramGammaTheta C₀ r d * (∑ i, sVec i : ℝ) / (r : ℝ) +
          4 * paramGammaTheta C₀ r d * (∑ i, sVec i : ℝ) / (r : ℝ) := by ring
    rw [hs_sum_u]; linarith [h1, hid, h2, htwice]
  have hmargin : 6 * (paramGammaTheta C₀ r d) ^ 2 * minCoord kf ≥ Real.log 2 := by
    have h1 : 1 ≤ 6 * (paramGammaTheta C₀ r d) ^ 2 * minCoord kf := by
      rw [paramGammaTheta_def]
      calc (1 : ℝ) ≤ 6 * paramGamma ^ 2 * paramCrnd := paramCrnd_rounding_margin.1
        _ ≤ 6 * paramGamma ^ 2 * ((thetaRD C₀ r d) ^ 2 * minCoord kf) :=
            mul_le_mul_of_nonneg_left hθsq (by positivity)
        _ = 6 * (paramGamma * thetaRD C₀ r d) ^ 2 * minCoord kf := by ring
    linarith [real_log_two_le_one]
  have hlogW_ge : ramseyExponent C₀ r d c + Real.log 2 ≤ Real.log (wCard : ℝ) := by
    rw [ramseyExponent_def] at hlogW
    rw [ramseyExponent_def, hcf_eq]
    linarith [hlogW, hkl, hpot, hs_eta_ge, hmargin, hΔ_nn]
  have hexp_le : Real.exp (ramseyExponent C₀ r d c + Real.log 2) ≤ (wCard : ℝ) :=
    (Real.le_log_iff_exp_le hW_pos).mp hlogW_ge
  exact ih_c.trans (ramseyUpperBound_le_of_add_log_two_le hC₀ hr hd hc_ge1 hexp_le)

private lemma offdiag_case_page_margin {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} [NeZero r]
    (hr : 2 ≤ r) (hd : 3 ≤ d) (hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))))
    {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hψ : 0 < ramseyPotential (fun i ↦ (k i : ℝ)))
    (hm_ge : paramK0 C₀ * calTRD r d ≤ minCoord (fun i ↦ (k i : ℝ)))
    {N : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ)) (hN : ramseyExponent C₀ r d k ≤ Real.log (N : ℝ))
    {sVec : Fin r → ℕ} {wCard : ℕ}
    (hs_lt : ∑ i, sVec i < paramSStar C₀ d k)
    (hs_lt_k : ∀ i, sVec i < k i)
    (hsize : (N : ℝ) * (1 + paramEta C₀ r d) ^ (∑ i, sVec i) *
      ∏ i, ((k i : ℝ) / (∑ j, (k j : ℝ))) ^ sVec i ≤ (wCard : ℝ))
    (i : Fin r) (hit : sVec i + paramT C₀ d k < k i) :
    let ci : Fin r → ℕ := fun j ↦ if j = i then k i - sVec i - paramT C₀ d k else k j - sVec j
    Real.exp (ramseyExponent C₀ r d ci + Real.log 2) ≤
      (wCard : ℝ) / ((paramP C₀ d k i) ^ (-((paramT C₀ d k : ℕ) : ℤ)) *
        Real.exp (bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) *
          (paramT C₀ d k : ℝ))) := by
  intro ci
  have hparams := parameter_selection_bounds hC₀ hr hd hd_max hk hψ hm_ge
  obtain ⟨hp_win, hp_pos, _, _, _, _, _, _, hPi_ub, _, hθsq⟩ := hparams
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hθ_pos := thetaRD_pos hC₀ hr hd
  have hθ_lt := thetaRD_lt_paramB hC₀ hr hd
  have hθ_le_1 : thetaRD C₀ r d ≤ 1 := (hθ_lt.trans (paramB_lt_one C₀)).le
  have hΓ_pos : 0 < paramGammaTheta C₀ r d := by
    rw [paramGammaTheta_def]; exact mul_pos paramGamma_pos hθ_pos
  have hη_pos : 0 < paramEta C₀ r d := by rw [paramEta_def]; positivity
  have hη_le1 : paramEta C₀ r d ≤ 1 := by
    calc paramEta C₀ r d
        = 16 * (paramGamma * thetaRD C₀ r d) / (r : ℝ) := by
          rw [paramEta_def, paramGammaTheta_def]
      _ ≤ 16 * ((1 / 1000000 : ℝ) * 1) / 2 := by
          refine div_le_div₀ (by positivity) ?_ (by norm_num) hr2
          rw [paramGamma_def]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_le_1 (by norm_num))
            (by norm_num)
      _ ≤ 1 := by norm_num
  let kf : Fin r → ℝ := fun j ↦ (k j : ℝ)
  set m : ℝ := minCoord kf
  have hm_pos : 0 < m := lt_minCoord_iff.mpr fun j ↦ Nat.cast_pos.mpr (hk j)
  have hM_lt : maxCoord kf < 2 * m := by
    linarith [two_mul_min_sub_max_pos_of_ramseyPotential_pos hψ]
  have hkf_pos : ∀ j, 0 < kf j := fun j ↦ Nat.cast_pos.mpr (hk j)
  have hq := q_window_of_potential_pos hr hk hψ
  let q : Fin r → ℝ := fun j ↦ kf j / ∑ l, kf l
  have hq_pos : ∀ j, 0 < q j := fun j ↦
    div_pos (hkf_pos j) (Finset.sum_pos (fun l _ ↦ hkf_pos l) Finset.univ_nonempty)
  let u : Fin r → ℝ := fun j ↦ (sVec j : ℝ) + if j = i then (paramT C₀ d k : ℝ) else 0
  have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ by
    dsimp only [u]; split_ifs <;> positivity
  have hci_ge1 : ∀ j, 1 ≤ ci j := fun j ↦ by
    dsimp only [ci]; split_ifs with hji
    · omega
    · exact Nat.sub_pos_of_lt (hs_lt_k j)
  have hcif_eq : (fun j ↦ (ci j : ℝ)) = (fun j ↦ kf j - u j) := by
    ext j; dsimp only [ci, kf, u]; split_ifs with hji
    · subst hji; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    · rw [Nat.cast_sub (hs_lt_k j).le, add_zero]
  have hcif_pos : ∀ j, 0 < kf j - u j := fun j ↦ by
    have hj : (ci j : ℝ) = kf j - u j := congr_fun hcif_eq j
    rw [← hj]; exact Nat.cast_pos.mpr (hci_ge1 j)
  have hW_pos : (0 : ℝ) < (wCard : ℝ) := by
    have hprod_pos : 0 < ∏ j, q j ^ sVec j := Finset.prod_pos fun j _ ↦ pow_pos (hq_pos j) _
    exact lt_of_lt_of_le (mul_pos (mul_pos hN_pos (pow_pos (by linarith) _)) hprod_pos) hsize
  have hlogW : ramseyExponent C₀ r d k + (∑ j, sVec j : ℝ) * Real.log (1 + paramEta C₀ r d) +
      ∑ j, (sVec j : ℝ) * Real.log (q j) ≤ Real.log (wCard : ℝ) := by
    have hlog := Real.log_le_log (by
      have hprod_pos : 0 < ∏ j, q j ^ sVec j := Finset.prod_pos fun j _ ↦ pow_pos (hq_pos j) _
      exact mul_pos (mul_pos hN_pos (pow_pos (by linarith) _)) hprod_pos) hsize
    rw [Real.log_mul (mul_ne_zero hN_pos.ne' (pow_ne_zero _ (by linarith)))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hq_pos j).ne'),
      Real.log_mul hN_pos.ne' (pow_ne_zero _ (by linarith)),
      Real.log_pow, Real.log_prod (fun j _ ↦ pow_ne_zero _ (hq_pos j).ne')] at hlog
    simp_rw [Real.log_pow] at hlog
    push_cast at hlog ⊢
    linarith
  have hu_log_q : ∑ j, u j * Real.log (q j) =
      ∑ j, (sVec j : ℝ) * Real.log (q j) + (paramT C₀ d k : ℝ) * Real.log (q i) := by
    calc ∑ j, u j * Real.log (q j)
        = ∑ j, ((sVec j : ℝ) * Real.log (q j) +
            (if j = i then (paramT C₀ d k : ℝ) * Real.log (q j) else 0)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [u]; split_ifs <;> ring
      _ = ∑ j, (sVec j : ℝ) * Real.log (q j) +
            ∑ j, (if j = i then (paramT C₀ d k : ℝ) * Real.log (q j) else 0) :=
          Finset.sum_add_distrib
      _ = _ := by simp
  have hkl := entropy_kl_identity kf u hkf_pos hu_nn hcif_pos
  have hpot := potential_step_bound hkf_pos hψ hu_nn hcif_pos hΓ_pos
  have hθm_ge2 : 2 ≤ thetaRD C₀ r d * m := by
    have h1 : paramCrnd ≤ thetaRD C₀ r d * m := by
      calc paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * m := hθsq
        _ = thetaRD C₀ r d * (thetaRD C₀ r d * m) := by ring
        _ ≤ 1 * (thetaRD C₀ r d * m) := mul_le_mul_of_nonneg_right hθ_le_1 (by positivity)
        _ = thetaRD C₀ r d * m := one_mul _
    rw [paramCrnd_def] at h1; linarith
  have ht_ge_half : thetaRD C₀ r d * m / 2 ≤ (paramT C₀ d k : ℝ) := by
    rw [paramT_def]; have hlt := Nat.lt_floor_add_one (thetaRD C₀ r d * m); linarith
  have ht_pos : (0 : ℝ) < (paramT C₀ d k : ℝ) := by linarith
  have hΓrm_ge_1 : 1 ≤ paramGammaTheta C₀ r d * (r : ℝ) * m := by
    have h1 : paramCrnd ≤ thetaRD C₀ r d * m := by
      calc paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * m := hθsq
        _ = thetaRD C₀ r d * (thetaRD C₀ r d * m) := by ring
        _ ≤ 1 * (thetaRD C₀ r d * m) := mul_le_mul_of_nonneg_right hθ_le_1 (by positivity)
        _ = thetaRD C₀ r d * m := one_mul _
    rw [paramCrnd_def] at h1; rw [paramGammaTheta_def, paramGamma_def]; nlinarith
  have hs_le_5 : (∑ j, sVec j : ℝ) ≤ 5 * paramGammaTheta C₀ r d * (r : ℝ) * m := by
    have hs_real : (∑ j, sVec j : ℝ) < 4 * paramGammaTheta C₀ r d * (r : ℝ) * m := by
      have : ((∑ j, sVec j : ℕ) : ℝ) < (paramSStar C₀ d k : ℝ) := by exact_mod_cast hs_lt
      rw [paramSStar_def] at this
      by_contra hge; push Not at hge
      have hceil : paramSStar C₀ d k ≤ ∑ j, sVec j := Nat.ceil_le.mpr (by exact_mod_cast hge)
      omega
    linarith
  have hz_ge : (paramT C₀ d k : ℝ) / 6 ≤ u i - q i * ∑ j, u j := by
    have hsum_u : ∑ j, u j = (∑ j, sVec j : ℝ) + (paramT C₀ d k : ℝ) := by
      calc ∑ j, u j = ∑ j, (sVec j : ℝ) + ∑ j, (if j = i then (paramT C₀ d k : ℝ) else 0) :=
            Finset.sum_add_distrib
        _ = (∑ j, sVec j : ℝ) + (paramT C₀ d k : ℝ) := by simp
    have hui : u i = (sVec i : ℝ) + (paramT C₀ d k : ℝ) := by dsimp only [u]; simp
    have hqi_ub : q i < 2 / ((r : ℝ) + 1) := (hq i).2
    have h1_sub_qi : 1 / 3 ≤ 1 - q i := by
      have : 2 / ((r : ℝ) + 1) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by linarith)
      linarith
    have hs_sum_nn : 0 ≤ ∑ j, (sVec j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hq_s : q i * (∑ j, sVec j : ℝ) ≤ 10 * paramGammaTheta C₀ r d * m := by
      have hqs1 : q i * (∑ j, sVec j : ℝ) ≤
          (2 / ((r : ℝ) + 1)) * (5 * paramGammaTheta C₀ r d * (r : ℝ) * m) :=
        mul_le_mul hqi_ub.le hs_le_5 hs_sum_nn (by positivity)
      have heq_qs : (2 / ((r : ℝ) + 1)) * (5 * paramGammaTheta C₀ r d * (r : ℝ) * m) =
          10 * paramGammaTheta C₀ r d * m * ((r : ℝ) / ((r : ℝ) + 1)) := by ring
      have hrr : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc q i * (∑ j, sVec j : ℝ)
          ≤ 10 * paramGammaTheta C₀ r d * m * ((r : ℝ) / ((r : ℝ) + 1)) := hqs1.trans_eq heq_qs
        _ ≤ 10 * paramGammaTheta C₀ r d * m * 1 :=
            mul_le_mul_of_nonneg_left hrr (by positivity)
        _ = 10 * paramGammaTheta C₀ r d * m := mul_one _
    have hm_le_2t : m ≤ 2 * (paramT C₀ d k : ℝ) / thetaRD C₀ r d := by
      rw [le_div_iff₀ hθ_pos]; linarith
    have h10Γm : 10 * paramGammaTheta C₀ r d * m ≤ 20 * paramGamma * (paramT C₀ d k : ℝ) := by
      rw [paramGammaTheta_def]
      calc 10 * (paramGamma * thetaRD C₀ r d) * m
          = 10 * paramGamma * (thetaRD C₀ r d * m) := by ring
        _ ≤ 10 * paramGamma * (2 * (paramT C₀ d k : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) paramGamma_pos.le)
        _ = 20 * paramGamma * (paramT C₀ d k : ℝ) := by ring
    have h20Γ_le : 20 * paramGamma ≤ 1 / 6 := by rw [paramGamma_def]; norm_num
    have hq_s_t : q i * (∑ j, sVec j : ℝ) ≤ (paramT C₀ d k : ℝ) / 6 := by
      calc q i * (∑ j, sVec j : ℝ) ≤ 20 * paramGamma * (paramT C₀ d k : ℝ) := hq_s.trans h10Γm
        _ ≤ (1 / 6) * (paramT C₀ d k : ℝ) := mul_le_mul_of_nonneg_right h20Γ_le ht_pos.le
        _ = (paramT C₀ d k : ℝ) / 6 := by ring
    have hsi_nn : (0 : ℝ) ≤ (sVec i : ℝ) := Nat.cast_nonneg _
    rw [hsum_u, hui]
    calc (paramT C₀ d k : ℝ) / 6
        = (1 / 3) * (paramT C₀ d k : ℝ) - (paramT C₀ d k : ℝ) / 6 := by ring
      _ ≤ (1 - q i) * (paramT C₀ d k : ℝ) - q i * (∑ j, sVec j : ℝ) :=
          sub_le_sub (mul_le_mul_of_nonneg_right h1_sub_qi ht_pos.le) hq_s_t
      _ ≤ (sVec i : ℝ) + (1 - q i) * (paramT C₀ d k : ℝ) - q i * (∑ j, sVec j : ℝ) := by linarith
      _ = (sVec i : ℝ) + (paramT C₀ d k : ℝ) - q i * ((∑ j, sVec j : ℝ) + (paramT C₀ d k : ℝ)) :=
          by ring
  have hΔ_ge : (paramT C₀ d k : ℝ) ^ 2 / (144 * m) ≤ deltaEntropy kf u := by
    have hkl_lb := entropy_kl_lower_bound kf u hkf_pos hu_nn hcif_pos
    have hterm_le : (u i - q i * ∑ j, u j) ^ 2 / kf i ≤
        ∑ l, (u l - q l * ∑ j, u j) ^ 2 / kf l :=
      Finset.single_le_sum (f := fun l ↦ (u l - q l * ∑ j, u j) ^ 2 / kf l)
        (fun l _ ↦ div_nonneg (sq_nonneg _) (hkf_pos l).le) (Finset.mem_univ i)
    have hki_lt : kf i < 2 * m := lt_of_le_of_lt (le_maxCoord kf i) hM_lt
    have hz_sq : ((paramT C₀ d k : ℝ) / 6) ^ 2 ≤ (u i - q i * ∑ j, u j) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hz_ge 2
    calc (paramT C₀ d k : ℝ) ^ 2 / (144 * m)
        = (1 / 2 : ℝ) * (((paramT C₀ d k : ℝ) / 6) ^ 2 / (2 * m)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((u i - q i * ∑ j, u j) ^ 2 / kf i) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (sq_nonneg _) hz_sq (hkf_pos i) hki_lt.le)
            (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ l, (u l - q l * ∑ j, u j) ^ 2 / kf l :=
          mul_le_mul_of_nonneg_left hterm_le (by norm_num)
      _ ≤ deltaEntropy kf u := hkl_lb
  have hhalfΔ :
      thetaRD C₀ r d * (paramT C₀ d k : ℝ) / 576 ≤ (1 / 2 : ℝ) * deltaEntropy kf u := by
    calc thetaRD C₀ r d * (paramT C₀ d k : ℝ) / 576
        = (thetaRD C₀ r d * m / 2) * (paramT C₀ d k : ℝ) / (288 * m) := by
          field_simp [hm_pos.ne']; ring
      _ ≤ (paramT C₀ d k : ℝ) * (paramT C₀ d k : ℝ) / (288 * m) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_ge_half ht_pos.le)
            (by positivity)
      _ = (1 / 2 : ℝ) * ((paramT C₀ d k : ℝ) ^ 2 / (144 * m)) := by ring
      _ ≤ (1 / 2 : ℝ) * deltaEntropy kf u := mul_le_mul_of_nonneg_left hΔ_ge (by norm_num)
  have hs_eta_ge : 4 * paramGammaTheta C₀ r d * (∑ j, sVec j : ℝ) / (r : ℝ) ≤
      (∑ j, sVec j : ℝ) * Real.log (1 + paramEta C₀ r d) := by
    have hs_sum_nn : 0 ≤ (∑ j, sVec j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left (log_one_add_ge_half hη_pos.le hη_le1) hs_sum_nn
    have hid : (∑ j, sVec j : ℝ) * (paramEta C₀ r d / 2) =
        8 * paramGammaTheta C₀ r d * (∑ j, sVec j : ℝ) / (r : ℝ) := by
      rw [paramEta_def]; ring
    have hpos : 0 ≤ 4 * paramGammaTheta C₀ r d * (∑ j, sVec j : ℝ) / (r : ℝ) := by positivity
    have htwice : 8 * paramGammaTheta C₀ r d * (∑ j, sVec j : ℝ) / (r : ℝ) =
        4 * paramGammaTheta C₀ r d * (∑ j, sVec j : ℝ) / (r : ℝ) +
          4 * paramGammaTheta C₀ r d * (∑ j, sVec j : ℝ) / (r : ℝ) := by ring
    linarith [h1, hid, hpos, htwice]
  have h4Γt_le : 4 * paramGammaTheta C₀ r d * (paramT C₀ d k : ℝ) / (r : ℝ) ≤
      2 * paramGamma * thetaRD C₀ r d * (paramT C₀ d k : ℝ) := by
    rw [paramGammaTheta_def]
    have hnum_nn : 0 ≤ 4 * (paramGamma * thetaRD C₀ r d) * (paramT C₀ d k : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg paramGamma_pos.le hθ_pos.le)) ht_pos.le
    calc 4 * (paramGamma * thetaRD C₀ r d) * (paramT C₀ d k : ℝ) / (r : ℝ)
        ≤ 4 * (paramGamma * thetaRD C₀ r d) * (paramT C₀ d k : ℝ) / 2 :=
          div_le_div_of_nonneg_left hnum_nn (by norm_num) hr2
      _ = 2 * paramGamma * thetaRD C₀ r d * (paramT C₀ d k : ℝ) := by ring
  have h10Γm_le : 10 * (paramGammaTheta C₀ r d) ^ 2 * m ≤
      20 * paramGamma ^ 2 * thetaRD C₀ r d * (paramT C₀ d k : ℝ) := by
    rw [paramGammaTheta_def]
    calc 10 * (paramGamma * thetaRD C₀ r d) ^ 2 * m
        = 10 * paramGamma ^ 2 * thetaRD C₀ r d * (thetaRD C₀ r d * m) := by ring
      _ ≤ 10 * paramGamma ^ 2 * thetaRD C₀ r d * (2 * (paramT C₀ d k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 20 * paramGamma ^ 2 * thetaRD C₀ r d * (paramT C₀ d k : ℝ) := by ring
  have hlog_qp : Real.log (q i / paramP C₀ d k i) ≤ 128 * paramGamma * thetaRD C₀ r d := by
    have hpi_eq : paramP C₀ d k i = q i - 2 * paramEta C₀ r d := rfl
    have hdiv_eq : q i / paramP C₀ d k i = 1 / (1 - 2 * paramEta C₀ r d / q i) := by
      have hp_ne := (hp_pos i).ne'
      have hq_ne := (hq_pos i).ne'
      rw [hpi_eq] at hp_ne ⊢
      field_simp [hp_ne, hq_ne]
    have hx_nn : 0 ≤ 2 * paramEta C₀ r d / q i := div_nonneg (by positivity) (hq_pos i).le
    have hx_ub : 2 * paramEta C₀ r d / q i ≤ 64 * paramGamma * thetaRD C₀ r d := by
      have hqi_lb : 1 / (2 * (r : ℝ)) ≤ q i := (hq i).1.le
      calc 2 * paramEta C₀ r d / q i
          ≤ 2 * paramEta C₀ r d / (1 / (2 * (r : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hqi_lb
        _ = 4 * (r : ℝ) * paramEta C₀ r d := by field_simp [hr_pos.ne']; ring
        _ = 64 * paramGamma * thetaRD C₀ r d := by
            rw [paramEta_def, paramGammaTheta_def]; field_simp [hr_pos.ne']; ring
    have hx_le_half : 2 * paramEta C₀ r d / q i ≤ 1 / 2 := by
      have h64 : 64 * paramGamma * thetaRD C₀ r d ≤ 64 * (1 / 1000000) * 1 := by
        rw [paramGamma_def]
        exact mul_le_mul_of_nonneg_left hθ_le_1 (by norm_num)
      exact hx_ub.trans (h64.trans (by norm_num))
    calc Real.log (q i / paramP C₀ d k i)
        = Real.log (1 / (1 - 2 * paramEta C₀ r d / q i)) := by rw [hdiv_eq]
      _ ≤ 2 * (2 * paramEta C₀ r d / q i) := log_one_sub_inv_le_two_mul hx_nn hx_le_half
      _ ≤ 2 * (64 * paramGamma * thetaRD C₀ r d) := by linarith
      _ = 128 * paramGamma * thetaRD C₀ r d := by ring
  have hPi_t :
      bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) * (paramT C₀ d k : ℝ) ≤
        (3 * paramZeta + 6 / paramA) * thetaRD C₀ r d * (paramT C₀ d k : ℝ) :=
    mul_le_mul_of_nonneg_right (hPi_ub i) ht_pos.le
  have hM_margin : Real.log 2 ≤
      (1 / 576 - (130 * paramGamma + 20 * paramGamma ^ 2 + 3 * paramZeta + 6 / paramA)) *
        thetaRD C₀ r d * (paramT C₀ d k : ℝ) := by
    have hθt_lb : paramCrnd / 2 ≤ thetaRD C₀ r d * (paramT C₀ d k : ℝ) := by
      calc paramCrnd / 2 ≤ ((thetaRD C₀ r d) ^ 2 * m) / 2 := by linarith
        _ = thetaRD C₀ r d * (thetaRD C₀ r d * m / 2) := by ring
        _ ≤ thetaRD C₀ r d * (paramT C₀ d k : ℝ) := mul_le_mul_of_nonneg_left ht_ge_half hθ_pos.le
    have hdiff_nn : 0 ≤ 1 / 576 -
        (130 * paramGamma + 20 * paramGamma ^ 2 + 3 * paramZeta + 6 / paramA) :=
      sub_nonneg.mpr constant_choice_ineq.1.le
    have h1 : 1 ≤ (1 / 576 -
        (130 * paramGamma + 20 * paramGamma ^ 2 + 3 * paramZeta + 6 / paramA)) *
        thetaRD C₀ r d * (paramT C₀ d k : ℝ) := by
      calc (1 : ℝ) ≤ (1 / 576 -
            (130 * paramGamma + 20 * paramGamma ^ 2 + 3 * paramZeta + 6 / paramA)) *
            paramCrnd / 2 := paramCrnd_rounding_margin.2
        _ = (1 / 576 -
            (130 * paramGamma + 20 * paramGamma ^ 2 + 3 * paramZeta + 6 / paramA)) *
            (paramCrnd / 2) := by ring
        _ ≤ (1 / 576 -
            (130 * paramGamma + 20 * paramGamma ^ 2 + 3 * paramZeta + 6 / paramA)) *
            (thetaRD C₀ r d * (paramT C₀ d k : ℝ)) := mul_le_mul_of_nonneg_left hθt_lb hdiff_nn
        _ = _ := by ring
    exact real_log_two_le_one.trans h1
  have hlog_qp_eq : -(paramT C₀ d k : ℝ) * Real.log (q i) -
      (paramT C₀ d k : ℝ) * Real.log (1 / paramP C₀ d k i) =
      -((paramT C₀ d k : ℝ) * Real.log (q i / paramP C₀ d k i)) := by
    rw [Real.log_div (hq_pos i).ne' (hp_pos i).ne', one_div, Real.log_inv]; ring
  have hsum_u_eq : ∑ j, u j = (∑ j, sVec j : ℝ) + (paramT C₀ d k : ℝ) := by
    calc ∑ j, u j = ∑ j, (sVec j : ℝ) + ∑ j, (if j = i then (paramT C₀ d k : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = (∑ j, sVec j : ℝ) + (paramT C₀ d k : ℝ) := by simp
  have hlog_comb : ramseyExponent C₀ r d ci + Real.log 2 +
      (paramT C₀ d k : ℝ) * Real.log (1 / paramP C₀ d k i) +
      bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) * (paramT C₀ d k : ℝ) ≤
      Real.log (wCard : ℝ) := by
    rw [ramseyExponent_def] at hlogW
    rw [ramseyExponent_def, hcif_eq]
    dsimp only [q] at hlogW hu_log_q hlog_qp_eq
    rw [paramGammaTheta_def] at hlogW hpot hs_eta_ge h4Γt_le h10Γm_le ⊢
    dsimp only [m] at h10Γm_le
    rw [hsum_u_eq, show 4 * (paramGamma * thetaRD C₀ r d) *
        ((∑ j, (sVec j : ℝ)) + (paramT C₀ d k : ℝ)) / (r : ℝ) =
        4 * (paramGamma * thetaRD C₀ r d) * (∑ j, (sVec j : ℝ)) / (r : ℝ) +
          4 * (paramGamma * thetaRD C₀ r d) * (paramT C₀ d k : ℝ) / (r : ℝ) by ring] at hpot
    have hM_eq : (1 / 576 - (130 * paramGamma + 20 * paramGamma ^ 2 + 3 * paramZeta + 6 / paramA)) *
        thetaRD C₀ r d * (paramT C₀ d k : ℝ) =
        thetaRD C₀ r d * (paramT C₀ d k : ℝ) / 576 -
          (2 * paramGamma * thetaRD C₀ r d * (paramT C₀ d k : ℝ) +
            20 * paramGamma ^ 2 * thetaRD C₀ r d * (paramT C₀ d k : ℝ) +
            128 * paramGamma * thetaRD C₀ r d * (paramT C₀ d k : ℝ) +
            (3 * paramZeta + 6 / paramA) * thetaRD C₀ r d * (paramT C₀ d k : ℝ)) := by ring
    rw [hM_eq] at hM_margin
    have hlog_qp_t : (paramT C₀ d k : ℝ) * Real.log (q i / paramP C₀ d k i) ≤
        128 * paramGamma * thetaRD C₀ r d * (paramT C₀ d k : ℝ) := by
      calc (paramT C₀ d k : ℝ) * Real.log (q i / paramP C₀ d k i)
          ≤ (paramT C₀ d k : ℝ) * (128 * paramGamma * thetaRD C₀ r d) :=
            mul_le_mul_of_nonneg_left hlog_qp ht_pos.le
        _ = 128 * paramGamma * thetaRD C₀ r d * (paramT C₀ d k : ℝ) := by ring
    dsimp only [q] at hlog_qp_t
    linarith [hlogW, hkl, hu_log_q, hpot, hhalfΔ, hs_eta_ge, h4Γt_le, h10Γm_le, hlog_qp_t,
      hPi_t, hM_margin, hlog_qp_eq]
  have hp_zpow_pos : 0 < (paramP C₀ d k i) ^ (-((paramT C₀ d k : ℕ) : ℤ)) :=
    zpow_pos (hp_pos i) _
  have hdenom_pos : 0 < (paramP C₀ d k i) ^ (-((paramT C₀ d k : ℕ) : ℤ)) *
      Real.exp (bookPi (paramP C₀ d k i) (paramDelta C₀ d k i) (paramLam0 C₀ d k) *
        (paramT C₀ d k : ℝ)) :=
    mul_pos hp_zpow_pos (Real.exp_pos _)
  rw [le_div_iff₀ hdenom_pos, ← Real.log_le_log_iff (mul_pos (Real.exp_pos _) hdenom_pos) hW_pos,
    Real.log_mul (Real.exp_pos _).ne' hdenom_pos.ne', Real.log_exp,
    Real.log_mul hp_zpow_pos.ne' (Real.exp_pos _).ne', Real.log_zpow, Real.log_exp,
    Int.cast_neg, Int.cast_natCast, neg_mul,
    show -((paramT C₀ d k : ℝ) * Real.log (paramP C₀ d k i)) =
      (paramT C₀ d k : ℝ) * Real.log (1 / paramP C₀ d k i) by rw [one_div, Real.log_inv]; ring]
  linarith

private lemma multicolorCliqueRamsey_pos_of_pos {r : ℕ} [NeZero r] {c : Fin r → ℕ}
    (hc : ∀ j, 1 ≤ c j) : 1 ≤ SimpleGraph.multicolorCliqueRamsey c := by
  by_contra h0
  have hle0 : SimpleGraph.multicolorCliqueRamsey c ≤ 0 := by omega
  rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff] at hle0
  obtain ⟨j, ⟨f⟩⟩ := hle0 default
  exact Fin.elim0 (f ⟨0, hc j⟩)

private lemma offdiag_ramsey_induction_aux
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis)
    {r d : ℕ} [NeZero r] (hr : 2 ≤ r) (hd : 3 ≤ d)
    (hd_max : (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ)))) :
    ∀ (B : ℕ) (k : Fin r → ℕ), (∀ i, 1 ≤ k i) → ∑ i, k i = B →
      SimpleGraph.multicolorCliqueRamsey k ≤ ramseyUpperBound (yangMaoConst hYM) r d k := by
  intro B
  let C₀ : ℝ := yangMaoConst hYM
  have hC₀ : 0 < C₀ := yangMaoConst_pos hYM
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro k hk hsumB
    let kf : Fin r → ℝ := fun i ↦ (k i : ℝ)
    have hθ_pos := thetaRD_pos hC₀ hr hd
    have hΓ_pos : 0 < paramGammaTheta C₀ r d := by
      rw [paramGammaTheta_def]; exact mul_pos paramGamma_pos hθ_pos
    have hT_pos := calTRD_pos hr hd
    have hK0_pos : 0 < paramK0 C₀ := by linarith [paramK0_ge_one C₀]
    by_cases hψ : 0 < ramseyPotential kf
    swap
    · have hψ0 : ramseyPotential kf = 0 :=
        le_antisymm (not_lt.mp hψ) (ramseyPotential_nonneg _)
      have hEnt_le : ramseyEntropy kf ≤ ramseyExponent C₀ r d k := by
        rw [ramseyExponent_def]; change ramseyEntropy kf ≤ ramseyEntropy kf -
          paramGammaTheta C₀ r d * ramseyPotential kf +
            paramGammaTheta C₀ r d * (paramK0 C₀ * calTRD r d)
        rw [hψ0, mul_zero, sub_zero]
        exact le_add_of_nonneg_right (mul_nonneg hΓ_pos.le (mul_nonneg hK0_pos.le hT_pos.le))
      have hES := erdosSzekeres_multinomial_exp_bound hr k hk
      have hreal :
          (SimpleGraph.multicolorCliqueRamsey k : ℝ) ≤ (ramseyUpperBound C₀ r d k : ℝ) := by
        have h1 : (SimpleGraph.multicolorCliqueRamsey k : ℝ) ≤
            (Nat.multinomial Finset.univ (fun i ↦ k i - 1) : ℝ) := by exact_mod_cast hES.1
        have h2 : (Nat.multinomial Finset.univ (fun i ↦ k i - 1) : ℝ) ≤
            (Nat.multinomial Finset.univ k : ℝ) := by exact_mod_cast hES.2.1
        exact h1.trans (h2.trans (hES.2.2.trans ((Real.exp_le_exp.mpr hEnt_le).trans
          (Nat.le_ceil _))))
      exact_mod_cast hreal
    by_cases hm : paramK0 C₀ * calTRD r d ≤ minCoord kf
    swap
    · have hm_lt : minCoord kf < paramK0 C₀ * calTRD r d := lt_of_not_ge hm
      have hψ_le : ramseyPotential kf ≤ paramK0 C₀ * calTRD r d :=
        (ramseyPotential_le_minCoord fun i ↦ Nat.cast_nonneg _).trans hm_lt.le
      have hEnt_le : ramseyEntropy kf ≤ ramseyExponent C₀ r d k := by
        rw [ramseyExponent_def]
        have h1 : paramGammaTheta C₀ r d * ramseyPotential kf ≤
            paramGammaTheta C₀ r d * (paramK0 C₀ * calTRD r d) :=
          mul_le_mul_of_nonneg_left hψ_le hΓ_pos.le
        change ramseyEntropy kf ≤ ramseyEntropy kf -
          paramGammaTheta C₀ r d * ramseyPotential kf +
            paramGammaTheta C₀ r d * (paramK0 C₀ * calTRD r d)
        linarith
      have hES := erdosSzekeres_multinomial_exp_bound hr k hk
      have hreal :
          (SimpleGraph.multicolorCliqueRamsey k : ℝ) ≤ (ramseyUpperBound C₀ r d k : ℝ) := by
        have h1 : (SimpleGraph.multicolorCliqueRamsey k : ℝ) ≤
            (Nat.multinomial Finset.univ (fun i ↦ k i - 1) : ℝ) := by exact_mod_cast hES.1
        have h2 : (Nat.multinomial Finset.univ (fun i ↦ k i - 1) : ℝ) ≤
            (Nat.multinomial Finset.univ k : ℝ) := by exact_mod_cast hES.2.1
        exact h1.trans (h2.trans (hES.2.2.trans ((Real.exp_le_exp.mpr hEnt_le).trans
          (Nat.le_ceil _))))
      exact_mod_cast hreal
    have hparams := parameter_selection_bounds hC₀ hr hd hd_max hk hψ hm
    obtain ⟨_, hp_pos, hη_lt_q, hsStar_ge1, hδ, hlam0_ge, ht_ge_lam0, _, _, _, hθsq⟩ := hparams
    set N : ℕ := ramseyUpperBound C₀ r d k
    rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff]
    intro C
    let q : Fin r → ℝ := fun i ↦ (k i : ℝ) / ∑ j, (k j : ℝ)
    have hB_pos : 0 < ∑ j : Fin r, (k j : ℝ) :=
      Finset.sum_pos (fun j _ ↦ Nat.cast_pos.mpr (hk j)) Finset.univ_nonempty
    have hq_pos : ∀ i, 0 < q i := fun i ↦ div_pos (Nat.cast_pos.mpr (hk i)) hB_pos
    have hq_sum : ∑ i, q i = 1 := by
      simp_rw [q, ← Finset.sum_div]; exact div_self hB_pos.ne'
    have hη_pos : 0 < paramEta C₀ r d := by rw [paramEta_def]; positivity
    obtain ⟨S, W, _, hSW, hclique, hattach, hsize, hor⟩ :=
      weighted_erdos_szekeres_regularization hsStar_ge1 q hq_pos hq_sum hη_pos hη_lt_q C
    by_cases hk_done : ∃ i, k i ≤ (S i).card
    · obtain ⟨i, hi⟩ := hk_done
      exact ⟨i, isContained_completeGraph_of_isClique (hclique i) hi⟩
    push Not at hk_done
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)
    have hN_log : ramseyExponent C₀ r d k ≤ Real.log (N : ℝ) :=
      (Real.le_log_iff_exp_le hN_pos).mpr (Nat.le_ceil _)
    have hW_size : (N : ℝ) * (1 + paramEta C₀ r d) ^ (∑ i, (S i).card) *
        ∏ i, ((k i : ℝ) / ∑ j, (k j : ℝ)) ^ (S i).card ≤ (W.card : ℝ) := by
      simpa [N, Fintype.card_fin] using hsize
    rcases hor with hs_eq | ⟨hs_lt, hdeg⟩
    · let c : Fin r → ℕ := fun i ↦ k i - (S i).card
      have hc_ge1 : ∀ i, 1 ≤ c i := fun i ↦ Nat.sub_pos_of_lt (hk_done i)
      have hsum_c_lt : ∑ i, c i < B := by
        have hs1 : 1 ≤ ∑ i, (S i).card := hs_eq ▸ hsStar_ge1
        have hsum_add : ∑ i, c i + ∑ i, (S i).card = B := by
          rw [← hsumB, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hk_done i).le
        omega
      have ih_c := ih (∑ i, c i) hsum_c_lt c hc_ge1 rfl
      have hW_ramsey : SimpleGraph.multicolorCliqueRamsey c ≤ W.card :=
        offdiag_case_s_eq_sStar hC₀ hr hd hk hψ hθsq hN_pos hN_log hs_eq hk_done hW_size ih_c
      obtain ⟨j, K, hKW, hKcard, hKcl⟩ := exists_ramsey_clique_in_finset C W c hW_ramsey
      have hUnion_cl := isClique_union_of_isColorBook (hclique j) (hattach j) hKW hKcl
      have hUnion_card : (S j ∪ K).card = k j := by
        rw [Finset.card_union_of_disjoint ((hSW j).mono_right hKW), hKcard]
        exact Nat.add_sub_of_le (hk_done j).le
      exact ⟨j, isContained_completeGraph_of_isClique hUnion_cl hUnion_card.ge⟩
    · have hN_res : ramseyEntropy kf - paramGammaTheta C₀ r d * ramseyPotential kf ≤
          Real.log (N : ℝ) := by
        have hA_nn : 0 ≤ paramGammaTheta C₀ r d * (paramK0 C₀ * calTRD r d) :=
          mul_nonneg hΓ_pos.le (mul_nonneg hK0_pos.le hT_pos.le)
        rw [ramseyExponent_def] at hN_log; linarith
      obtain ⟨hηW, hW_book, hW_page⟩ :=
        reservoir_lower_bound hC₀ hr hd hd_max hk hψ hm hN_res hs_lt hW_size
      have hW_ne : W.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hW0
        rw [hW0, Finset.card_empty, Nat.cast_zero, mul_zero] at hηW
        linarith
      have hbook_deg : ∀ i, ∀ w ∈ W, paramP C₀ d k i * (W.card : ℝ) ≤
          ((SimpleGraph.TopEdgeLabeling.colorNeighborsOn C i w W).card : ℝ) := by
        intro i w hw
        have hd1 := hdeg w hw i
        calc paramP C₀ d k i * (W.card : ℝ)
            = ((k i : ℝ) / ∑ j, (k j : ℝ) - paramEta C₀ r d) * (W.card : ℝ) -
                paramEta C₀ r d * (W.card : ℝ) := by rw [paramP_def]; ring
          _ ≤ ((k i : ℝ) / ∑ j, (k j : ℝ) - paramEta C₀ r d) * (W.card : ℝ) - 1 := by
              linarith [hηW]
          _ ≤ ((SimpleGraph.TopEdgeLabeling.colorNeighborsOn C i w W).card : ℝ) := hd1
      set t : ℕ := paramT C₀ d k
      have ht_ge1 : 1 ≤ t := by
        have hθ_le_1 : thetaRD C₀ r d ≤ 1 := ((thetaRD_lt_paramB hC₀ hr hd).trans
          (paramB_lt_one C₀)).le
        have hm_pos : 0 < minCoord kf := lt_minCoord_iff.mpr fun i ↦ Nat.cast_pos.mpr (hk i)
        have h1 : paramCrnd ≤ thetaRD C₀ r d * minCoord kf := by
          calc paramCrnd ≤ (thetaRD C₀ r d) ^ 2 * minCoord kf := hθsq
            _ = thetaRD C₀ r d * (thetaRD C₀ r d * minCoord kf) := by ring
            _ ≤ 1 * (thetaRD C₀ r d * minCoord kf) :=
                mul_le_mul_of_nonneg_right hθ_le_1 (by positivity)
            _ = thetaRD C₀ r d * minCoord kf := one_mul _
        rw [paramCrnd_def] at h1
        have h1' : (1 : ℝ) ≤ thetaRD C₀ r d * minCoord kf := by linarith
        dsimp only [kf] at h1'
        exact Nat.le_floor (by simpa using h1')
      let cVec : Fin r → Fin r → ℕ :=
        fun i j ↦ if j = i then k i - (S i).card - t else k j - (S j).card
      let mVec : Fin r → ℕ := fun i ↦
        if (S i).card + t < k i then SimpleGraph.multicolorCliqueRamsey (cVec i) else 1
      have hmVec : ∀ i, 1 ≤ mVec i := fun i ↦ by
        dsimp only [mVec]; split_ifs with hit
        · refine multicolorCliqueRamsey_pos_of_pos fun j ↦ ?_
          dsimp only [cVec]; split_ifs with hji
          · omega
          · exact Nat.sub_pos_of_lt (hk_done j)
        · exact le_rfl
      have hbook_page : ∀ i,
          (paramP C₀ d k i) ^ (-(t : ℤ)) *
              Real.exp (bookPi (paramP C₀ d k i) (paramDelta C₀ d k i)
                (paramLam0 C₀ d k) * (t : ℝ)) *
              (mVec i : ℝ) ≤ (W.card : ℝ) := by
        intro i; dsimp only [mVec]; split_ifs with hit
        · have hci_ge1 : ∀ j, 1 ≤ cVec i j := fun j ↦ by
            dsimp only [cVec]; split_ifs with hji
            · omega
            · exact Nat.sub_pos_of_lt (hk_done j)
          have hsum_ci_lt : ∑ j, cVec i j < B := by
            have hsum_add : ∑ j, cVec i j +
                ∑ j, (if j = i then (S i).card + t else (S j).card) = B := by
              rw [← hsumB, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [cVec]; split_ifs with hji
              · subst hji; omega
              · exact Nat.sub_add_cancel (hk_done j).le
            have ht_le_sum : t ≤ ∑ j, (if j = i then (S i).card + t else (S j).card) := by
              calc t ≤ (S i).card + t := Nat.le_add_left t _
                _ = (fun j ↦ if j = i then (S i).card + t else (S j).card) i := by simp
                _ ≤ ∑ j, (if j = i then (S i).card + t else (S j).card) :=
                    Finset.single_le_sum
                      (f := fun j ↦ if j = i then (S i).card + t else (S j).card)
                      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          have ih_ci := ih (∑ j, cVec i j) hsum_ci_lt (cVec i) hci_ge1 rfl
          have hmargin := offdiag_case_page_margin hC₀ hr hd hd_max hk hψ hm hN_pos hN_log hs_lt
            hk_done hW_size i hit
          have hp_zpow_pos : 0 < (paramP C₀ d k i) ^ (-(t : ℤ)) := zpow_pos (hp_pos i) _
          have hdenom_pos : 0 < (paramP C₀ d k i) ^ (-(t : ℤ)) *
              Real.exp (bookPi (paramP C₀ d k i) (paramDelta C₀ d k i)
                (paramLam0 C₀ d k) * (t : ℝ)) :=
            mul_pos hp_zpow_pos (Real.exp_pos _)
          have hexp_ge1 : 1 ≤ Real.exp (ramseyExponent C₀ r d (cVec i)) :=
            Real.one_le_exp (ramseyExponent_nonneg hC₀ hr hd hci_ge1)
          have hm_lt_exp : (SimpleGraph.multicolorCliqueRamsey (cVec i) : ℝ) <
              Real.exp (ramseyExponent C₀ r d (cVec i) + Real.log 2) := by
            have hceil_lt : (ramseyUpperBound C₀ r d (cVec i) : ℝ) <
                Real.exp (ramseyExponent C₀ r d (cVec i)) + 1 :=
              Nat.ceil_lt_add_one (Real.exp_pos _).le
            have h2_eq : 2 * Real.exp (ramseyExponent C₀ r d (cVec i)) =
                Real.exp (ramseyExponent C₀ r d (cVec i) + Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
            have hih_r : (SimpleGraph.multicolorCliqueRamsey (cVec i) : ℝ) ≤
                (ramseyUpperBound C₀ r d (cVec i) : ℝ) := by exact_mod_cast ih_ci
            linarith
          have hm_le_div : (SimpleGraph.multicolorCliqueRamsey (cVec i) : ℝ) ≤
              (W.card : ℝ) / ((paramP C₀ d k i) ^ (-(t : ℤ)) *
                Real.exp (bookPi (paramP C₀ d k i) (paramDelta C₀ d k i)
                  (paramLam0 C₀ d k) * (t : ℝ))) :=
            hm_lt_exp.le.trans hmargin
          rwa [le_div_iff₀ hdenom_pos, mul_comm] at hm_le_div
        · rw [Nat.cast_one, mul_one]; exact hW_page i
      obtain ⟨i, T, P, hTW, hTt, hPW, hPm, hBook⟩ :=
        book_of_density_bounds hYM hr hd C mVec hmVec (paramP C₀ d k) (paramDelta C₀ d k) hp_pos
          (fun i ↦ (hδ i).1) (fun i ↦ (hδ i).2) hlam0_ge ht_ge_lam0 W (fun _ ↦ W) hW_ne
          (fun _ ↦ hW_ne) hbook_deg hbook_page hW_book
      by_cases hit : (S i).card + t < k i
      · have hm_eq : mVec i = SimpleGraph.multicolorCliqueRamsey (cVec i) := by simp [mVec, hit]
        have hP_ge : SimpleGraph.multicolorCliqueRamsey (cVec i) ≤ P.card := by omega
        obtain ⟨j, K, hKP, hKcard, hKcl⟩ := exists_ramsey_clique_in_finset C P (cVec i) hP_ge
        have hKW : K ⊆ W := hKP.trans (hPW.trans Finset.sdiff_subset)
        by_cases hji : j = i
        · subst hji
          have hc_eq : cVec j j = k j - (S j).card - t := by simp [cVec]
          have hTK_disj : Disjoint T K := (hBook.1.mono_right hKP)
          have hTK_cl := isClique_union_of_isColorBook hBook.2.1 hBook.2.2 hKP hKcl
          have hTK_W : T ∪ K ⊆ W := Finset.union_subset hTW hKW
          have hSTK_cl := isClique_union_of_isColorBook (hclique j) (hattach j) hTK_W hTK_cl
          have hSTK_card : (S j ∪ (T ∪ K)).card = k j := by
            rw [Finset.card_union_of_disjoint ((hSW j).mono_right hTK_W),
              Finset.card_union_of_disjoint hTK_disj, hTt, hKcard, hc_eq]
            omega
          exact ⟨j, isContained_completeGraph_of_isClique hSTK_cl hSTK_card.ge⟩
        · have hc_eq : cVec i j = k j - (S j).card := by simp [cVec, hji]
          have hSK_cl := isClique_union_of_isColorBook (hclique j) (hattach j) hKW hKcl
          have hSK_card : (S j ∪ K).card = k j := by
            rw [Finset.card_union_of_disjoint ((hSW j).mono_right hKW), hKcard, hc_eq]
            exact Nat.add_sub_of_le (hk_done j).le
          exact ⟨j, isContained_completeGraph_of_isClique hSK_cl hSK_card.ge⟩
      · have hST_cl := isClique_union_of_isColorBook (hclique i) (hattach i) hTW hBook.2.1
        have hST_card : k i ≤ (S i ∪ T).card := by
          rw [Finset.card_union_of_disjoint ((hSW i).mono_right hTW), hTt]
          omega
        exact ⟨i, isContained_completeGraph_of_isClique hST_cl hST_card⟩

/-- **Flexible off-diagonal multicolour Ramsey upper bound**: assuming
`SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`, there exist absolute constants
`c, C > 0` such that for all `r ≥ 2`, `3 ≤ d ≤ max 3 (log(2r))`, there is
`A_{r,d} ≤ C θ_{r,d} 𝒯_{r,d}` with `R(k) ≤ ⌈exp(H(k) - c θ_{r,d} ψ(k) + A_{r,d})⌉` for every
positive integer vector `k`. -/
theorem offdiag_ramsey_flex
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {r d : ℕ} (hr : 2 ≤ r), 3 ≤ d → (d : ℝ) ≤ max 3 (Real.log (2 * (r : ℝ))) →
        ∃ A : ℝ, 0 < A ∧ A ≤ C * thetaRD (yangMaoConst hYM) r d * calTRD r d ∧
          ∀ (k : Fin r → ℕ), (∀ i, 1 ≤ k i) →
            SimpleGraph.multicolorCliqueRamsey k ≤
              Nat.ceil (Real.exp (ramseyEntropy (fun i ↦ (k i : ℝ)) -
                c * thetaRD (yangMaoConst hYM) r d *
                  @ramseyPotential r ⟨by omega⟩ (fun i ↦ (k i : ℝ)) + A)) := by
  let C₀ : ℝ := yangMaoConst hYM
  have hC₀ : 0 < C₀ := yangMaoConst_pos hYM
  refine ⟨paramGamma, paramGamma * paramK0 C₀, paramGamma_pos,
    mul_pos paramGamma_pos (by linarith [paramK0_ge_one C₀]), ?_⟩
  intro r d hr hd hd_max
  let _ : NeZero r := ⟨by omega⟩
  refine ⟨paramGammaTheta C₀ r d * (paramK0 C₀ * calTRD r d), ?_, ?_, ?_⟩
  · have hθ_pos := thetaRD_pos hC₀ hr hd
    have hT_pos := calTRD_pos hr hd
    have hK0_pos : 0 < paramK0 C₀ := by linarith [paramK0_ge_one C₀]
    rw [paramGammaTheta_def]
    exact mul_pos (mul_pos paramGamma_pos hθ_pos) (mul_pos hK0_pos hT_pos)
  · rw [paramGammaTheta_def]; exact le_of_eq (by ring)
  · intro k hk
    exact offdiag_ramsey_induction_aux hYM hr hd hd_max (∑ i, k i) k hk rfl

end OffDiagonalInduction

end Papers.arxiv_2609_04596
