module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Depen Morwani, Alexandru Meterez, Pranav
   Nair, Sham Kakade, "Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum
   Methods", arXiv:2606.19179 (v1), https://arxiv.org/abs/2606.19179. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19179.ASGDLowerBound
public import Papers.arxiv_2606_19179.HeavyBallLowerBound

/-!
# Intended-Domain Non-Vacuity Witnesses and Errata Counterexamples

This module provides:
1. **Joint intended-domain non-vacuity witnesses** on the non-degenerate `2 × 2` anisotropic
   power-law covariance matrix $H = \mathrm{diag}(1, 1/4)$ ($d = 2 \ge 2$, $a = 2 > 1$,
   $\kappa = 4 > 1$, $c_1 = c_2 = 1$), simultaneously inhabiting `IsPowerLawSpectrum`,
   deterministic stability bands (`lem_HB_det_band`, `lem_ASGD_det_band` with $\beta = 1/2 > 0$),
   strict stochastic stability (`hbOptimalSpectralRadius < 1`), main Heavy Ball and ASGD lower
   bounds (`thm_ce`, `thm_hb_lower_bound`, `cor_hb_power_law`, `thm_asgd_powerlaw`,
   `cor_asgd_earlier_than_hb`), and strict separation of the deterministic, trace-noise (`1/B`),
   exact fourth-moment, and Loewner (`2/B`) covariance operators.
2. **Compiling counterexamples on genuine carriers** satisfying all standing paper assumptions
   ($H \succ 0$, $B \ge 1$, $\eta > 0$, $\beta \in [0, 1)$) for the two statement discrepancies
   documented in `README.md#formalization-notes`:
   - `erratum_gaussian_fourth_nonsymm_counterexample` and
     `erratum_gaussian_fourth_indefinite_counterexample` (`\label{prop:gaussian_forth}` and
     `\label{eq:gaussian-fourth-b}`);
   - `erratum_secular_paper_denom_counterexample` and `erratum_secular_paper_pole_at_one`
     (`\label{eq:secular-exact}`, `\label{eq:sec-function}`, and `main.tex` lines 1174–1182).

## Main declarations

- `Papers.«arxiv-2606.19179».witnessCovMat`, `Papers.«arxiv-2606.19179».witnessCovMat_posDef`,
  `Papers.«arxiv-2606.19179».witnessCovMat_isPowerLaw`,
  `Papers.«arxiv-2606.19179».intended_domain_joint_witness`,
  `Papers.«arxiv-2606.19179».operator_hierarchy_strict_separation`.
- `Papers.«arxiv-2606.19179».erratum_gaussian_fourth_nonsymm_counterexample`,
  `Papers.«arxiv-2606.19179».erratum_gaussian_fourth_indefinite_counterexample`,
  `Papers.«arxiv-2606.19179».erratum_secular_paper_denom_counterexample`,
  `Papers.«arxiv-2606.19179».erratum_secular_paper_pole_at_one`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2606.19179v1`):
- Non-vacuity across Sections 3–4 and Appendices A–B (`\label{thm:hb_lower_bound}`,
  `\label{cor:hb_power_law}`, `\label{thm:asgd-powerlaw}`, `\label{cor:asgd-earlier-than-hb}`).
- Discrepancy counterexamples for `\label{prop:gaussian_forth}` (lines 366–376),
  `\label{eq:gaussian-fourth-b}` (lines 378–385), `\label{eq:secular-exact}` (lines 749–756),
  `\label{eq:sec-function}` (lines 933–943), and lines 1174–1182.

-/

public section

namespace Papers.arxiv_2606_19179

open scoped Matrix MatrixOrder BigOperators

section IntendedDomainWitness

/-- Concrete anisotropic `2 × 2` covariance matrix `diag(1, 1/4)` with power-law exponent
`a = 2` and condition number `κ = 4`. -/
noncomputable def witnessCovMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 1 / 4]

lemma witnessCovMat_def : witnessCovMat = Matrix.diagonal ![1, 1 / 4] := by rfl

/-- `witnessCovMat` is symmetric positive definite (`H ≻ 0`). -/
theorem witnessCovMat_posDef : witnessCovMat.PosDef := by
  rw [witnessCovMat_def]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Exact sorted eigenvalues `(1, 1/4)`, trace `5/4`, condition number `4`, and critical Heavy Ball
batch size `5/2` of `witnessCovMat`. -/
theorem witnessCovMat_spectral_values :
    let hH := witnessCovMat_posDef
    sortedEigenvalues hH.1 0 = 1 ∧
      sortedEigenvalues hH.1 1 = 1 / 4 ∧
      eigMax hH.1 = 1 ∧
      eigMin hH.1 = 1 / 4 ∧
      condNum hH.1 = 4 ∧
      witnessCovMat.trace = 5 / 4 ∧
      hbCritBatch witnessCovMat hH.1 = 5 / 2 := by
  let hH := witnessCovMat_posDef
  let lam := sortedEigenvalues hH.1
  let Q := sortedEigenUnitary hH.1
  have htr : witnessCovMat.trace = 5 / 4 := by
    simp [witnessCovMat_def, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hsum : lam 0 + lam 1 = 5 / 4 := by
    simpa [lam, Fin.sum_univ_two, htr] using sum_sortedEigenvalues_eq_trace hH.1
  have hdet_H : witnessCovMat.det = 1 / 4 := by
    simp [witnessCovMat_def, Matrix.det_diagonal, Fin.prod_univ_two]
  have hdet_Q : Qᵀ.det * Q.det = 1 := by
    rw [← Matrix.det_mul, sortedEigenUnitary_transpose_mul hH.1, Matrix.det_one]
  have hprod : lam 0 * lam 1 = 1 / 4 := by
    have hconj := congrArg Matrix.det (sortedEigenUnitary_conj_eq_diagonal hH.1)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two] at hconj
    change Qᵀ.det * witnessCovMat.det * Q.det = lam 0 * lam 1 at hconj
    rw [← hconj, mul_right_comm, hdet_Q, one_mul, hdet_H]
  have hanti : lam 1 ≤ lam 0 := antitone_sortedEigenvalues hH.1 (by decide : (0 : Fin 2) ≤ 1)
  have hquad : (lam 0 - 1) * (lam 0 - 1 / 4) = 0 := by
    nlinarith [hsum, hprod]
  have hlam0 : lam 0 = 1 := by
    rcases mul_eq_zero.mp hquad with h1 | h4
    · linarith
    · exfalso; linarith
  have hlam1 : lam 1 = 1 / 4 := by linarith
  have hmax : eigMax hH.1 = 1 := hlam0
  have hmin : eigMin hH.1 = 1 / 4 := hlam1
  have hcond : condNum hH.1 = 4 := by
    rw [condNum_def, hmax, hmin]; norm_num
  have hcrit : hbCritBatch witnessCovMat hH.1 = 5 / 2 := by
    rw [hbCritBatch_def, htr, hcond, hmax,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hlam0, hlam1, hmax, hmin, hcond, htr, hcrit⟩

/-- `witnessCovMat = diag(1, 1/4)` satisfies `IsPowerLawSpectrum witnessCovMat 2 1 1`. -/
theorem witnessCovMat_isPowerLaw : IsPowerLawSpectrum witnessCovMat 2 1 1 := by
  obtain ⟨h0, h1, _⟩ := witnessCovMat_spectral_values
  refine ⟨by norm_num, by norm_num, le_rfl, witnessCovMat_posDef, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      exact h0.ge
    · simp only [Fin.mk_one, Fin.isValue, Nat.cast_one, one_mul]
      rw [h1, show (1 + 1 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by
        rw [show (1 + 1 : ℝ) = 2 by norm_num,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]; norm_num]
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      exact h0.le
    · simp only [Fin.mk_one, Fin.isValue, Nat.cast_one, one_mul]
      rw [h1, show (1 + 1 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by
        rw [show (1 + 1 : ℝ) = 2 by norm_num,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]; norm_num]

/-- Joint intended-domain non-vacuity theorem: simultaneously exercises `lem_HB_det_band` and
`lem_ASGD_det_band` at nontrivial momentum `β = 1/2`, strict stochastic optimal stability
`hbOptimalSpectralRadius < 1`, `thm_ce`, `thm_hb_lower_bound`, `cor_hb_power_law`,
`thm_asgd_powerlaw`, `cor_asgd_earlier_than_hb`, and `cor_asgd_critBatch_ratio` on
`witnessCovMat = diag(1, 1/4)`. -/
theorem intended_domain_joint_witness :
    let hpow := witnessCovMat_isPowerLaw
    let hH := hpow.posDef
    witnessCovMat ≠ 1 ∧
      1 < condNum hH.1 ∧
      gelfandRadius (hbDetSymmOp witnessCovMat (1 / 2) (1 / 2)) < 1 ∧
      gelfandRadius (asgdDetSymmOp witnessCovMat (1 / 2) (1 / 2) (1 / 2)) < 1 ∧
      hbOptimalSpectralRadius witnessCovMat hH.1 2 < 1 ∧
      hbOptimalSpectralRadiusExact witnessCovMat hH.1 2 < 1 ∧
      1 - 8 * min ((2 : ℝ) * eigMin hH.1 / witnessCovMat.trace)
          (Real.sqrt (eigMin hH.1 / eigMax hH.1)) ≤
        hbOptimalSpectralRadius witnessCovMat hH.1 2 ∧
      1 - asgdPowerLawConst 2 1 1 * asgdPowerLawRate 2 2 2 ≤
        asgdOptimalSpectralRadius witnessCovMat hH.1 2 ∧
      asgdCritBatch 2 < hbCritBatch witnessCovMat hH.1 ∧
      asgdCritBatch 2 < (2 : ℝ) ^ (2 / 2 : ℝ) ∧
      ((2 : ℝ) ^ (2 / 2 : ℝ)) / asgdCritBatch 2 = (2 : ℝ) ^ ((2 - 1) / 2 : ℝ) := by
  let hpow := witnessCovMat_isPowerLaw
  let hH := hpow.posDef
  obtain ⟨_, _, hmax, _, hcond, _, _⟩ := witnessCovMat_spectral_values
  have hne1 : witnessCovMat ≠ 1 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [witnessCovMat_def] at h11
  have hhb_det : gelfandRadius (hbDetSymmOp witnessCovMat (1 / 2) (1 / 2)) < 1 := by
    have hmax' : eigMax hH.1 = 1 := hmax
    rw [lem_HB_det_band_gelfand hH (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2), hmax']
    norm_num
  have hasgd_det : gelfandRadius (asgdDetSymmOp witnessCovMat (1 / 2) (1 / 2) (1 / 2)) < 1 := by
    have hmax' : eigMax hH.1 = 1 := hmax
    rw [(lem_ASGD_det_band hH (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)).2, hmax']
    norm_num
  obtain ⟨hhb_lt1, hhb_ex_lt1⟩ := hbOptimalSpectralRadius_lt_one hH (by decide : 0 < 2)
  have hhb_lb := thm_hb_lower_bound hH (by decide : 0 < 2)
  have hasgd_lb := thm_asgd_powerlaw hpow (by decide : 0 < 2)
  have hasgd_cor := cor_asgd_earlier_than_hb hpow (by decide : 2 ≤ 2)
  have hasgd_rat := (cor_asgd_critBatch_ratio hpow).2.2.1 (by norm_num)
  exact ⟨hne1, by linarith [hcond], hhb_det, hasgd_det, hhb_lt1, hhb_ex_lt1,
    by simpa using hhb_lb, by simpa using hasgd_lb, hasgd_rat, hasgd_cor.2.2.1, hasgd_cor.1⟩

/-- Strict separation of the four Heavy Ball covariance operators (`hbDetSymmOp`, `hbStochOp`,
`hbStochOpExact`, `hbStochOpTwoB`) on `witnessCovMat = diag(1, 1/4)` at `S = I`, `η = 1`,
`β = 0`, `B = 2`. -/
theorem operator_hierarchy_strict_separation :
    let hH := witnessCovMat_posDef
    let S : Matrix.SymmFrobenius (Fin 2 × Fin 2) :=
      Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
    hbDetSymmOp witnessCovMat 1 0 S ≠ hbStochOp hH.1 1 0 2 S ∧
      hbStochOp hH.1 1 0 2 S ≠ hbStochOpExact hH.1 1 0 2 S ∧
      hbStochOpExact hH.1 1 0 2 S ≠ hbStochOpTwoB hH.1 1 0 2 S := by
  let hH := witnessCovMat_posDef
  let S : Matrix.SymmFrobenius (Fin 2 × Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
  have htop1 : hbTopLeft S.toMatrix = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, hbTopLeft_apply]
  have htr : (witnessCovMat * hbTopLeft S.toMatrix).trace = 5 / 4 := by
    rw [htop1, Matrix.mul_one]
    simp [witnessCovMat_def, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hH00 : witnessCovMat 0 0 = 1 := by simp [witnessCovMat_def]
  have hH11 : witnessCovMat 1 1 = 1 / 4 := by simp [witnessCovMat_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have e := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) (0, 0)) (0, 0)
    rw [hbDetSymmOp_apply, hbStochOp_apply, htr] at e
    simp [hbTwoBlockMat_apply, hH00] at e
  · have e := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) (0, 0)) (0, 0)
    rw [hbStochOp_apply, hbStochOpExact_apply, htr, htop1, Matrix.mul_one] at e
    have hsq00 : (witnessCovMat * witnessCovMat) 0 0 = 1 := by
      simp [witnessCovMat_def]
    simp [hbTwoBlockMat_apply, hH00, hsq00] at e
  · have e := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) (0, 1)) (0, 1)
    rw [hbStochOpExact_apply, hbStochOpTwoB_apply, htr, htop1, Matrix.mul_one] at e
    have hsq11 : (witnessCovMat * witnessCovMat) 1 1 = 1 / 16 := by
      simp [witnessCovMat_def]
      norm_num
    simp [hbTwoBlockMat_apply, hH11, hsq11] at e
    norm_num at e

end IntendedDomainWitness

section ErrataCounterexamples

/-- Counterexample to the symmetric Gaussian fourth-moment formulas without `S.IsSymm`: on `d = 2`
with positive-definite covariance `H = diag(1, 2)` and batch size `B = 2`, the non-symmetric matrix
`S = [[0, 1], [0, 0]]` refutes both `2 H S H + Tr(H S) H` and `(1 + 1/B) H S H + (1/B) Tr(H S) H`.
-/
theorem erratum_gaussian_fourth_nonsymm_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1
      | _, _ => 0
    H.PosDef ∧ 0 < (2 : ℕ) ∧ ¬ S.IsSymm ∧
      gaussianFourthMomentMatrix H S ≠ 2 • (H * S * H) + (H * S).trace • H ∧
      minibatchFourthMomentMatrix 2 H S ≠
        (1 + 1 / (2 : ℝ)) • (H * S * H) + ((1 / (2 : ℝ)) * (H * S).trace) • H := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | _, _ => 0
  have hH : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnsym : ¬ S.IsSymm := fun hs ↦ by
    have h10 := congrFun (congrFun hs 0) 1
    simp [S] at h10
  have htr : (H * S).trace = 0 := by
    simp [H, S, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hH, by decide, hnsym, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [prop_gaussian_fourth_general hH.posSemidef S] at heq
    have e10 := congrFun (congrFun heq 1) 0
    rw [htr] at e10
    simp [H, S, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at e10
  · rw [eq_gaussian_fourth_batch_general (by decide : 0 < 2) hH.posSemidef S] at heq
    have e10 := congrFun (congrFun heq 1) 0
    rw [htr] at e10
    simp [H, S, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at e10

/-- Counterexample to the Gaussian fourth-moment Loewner upper bounds without `S.PosSemidef`: on
`d = 2` with `H = 1` (`H.PosDef`), `B = 2`, and symmetric indefinite `S = diag(1, -1)` (`S.IsSymm`),
`(H * S).trace = 0`, while the `(0, 0)` entries of the Gaussian fourth-moment matrices equal `2`
and `3/2`, refuting both trace-scaled Loewner upper bounds. -/
theorem erratum_gaussian_fourth_indefinite_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    H.PosDef ∧ 0 < (2 : ℕ) ∧ S.IsSymm ∧ ¬ S.PosSemidef ∧
      ¬ (gaussianFourthMomentMatrix H S ≤ (3 * (H * S).trace) • H) ∧
      ¬ (minibatchFourthMomentMatrix 2 H S ≤ ((1 + 2 / (2 : ℝ)) * (H * S).trace) • H) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  have hH : H.PosDef := Matrix.PosDef.one
  have hsym : S.IsSymm := Matrix.isSymm_diagonal _
  have hnpsd : ¬ S.PosSemidef := fun hp ↦ by
    have h1 := hp.dotProduct_mulVec_nonneg ![0, 1]
    simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h1
    linarith
  have htr : (H * S).trace = 0 := by
    simp [H, S, Matrix.trace, Fin.sum_univ_two]
  refine ⟨hH, by decide, hsym, hnpsd, fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [prop_gaussian_fourth_symm hH.posSemidef hsym, two_smul, htr, mul_zero, zero_smul,
      add_zero, Matrix.le_iff] at hle
    have h0 := hle.dotProduct_mulVec_nonneg ![1, 0]
    simp [H, S, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0
    linarith
  · rw [eq_gaussian_fourth_batch_symm (by decide : 0 < 2) hH.posSemidef hsym, htr, mul_zero,
      zero_smul, add_zero, Matrix.le_iff] at hle
    have h0 := hle.dotProduct_mulVec_nonneg ![1, 0]
    simp [H, S, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0
    linarith

/-- Helper computing exact spectral radii on `d = 1, H = 1, β = 0` for `η = 3/2, B = 10` and
`η = 1, B = 10`. -/
private lemma scalar_hb_exact_radius_lt_one {η : ℝ}
    (hstep : (1 - η) ^ 2 + 2 * η ^ 2 / 10 < 1) :
    hbSpectralRadius (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.isHermitian_one η 0 10 < 1 ∧
      hbSpectralRadiusExact (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.isHermitian_one η 0 10 < 1 := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hH : H.PosDef := Matrix.PosDef.one
  suffices hex : hbSpectralRadiusExact H Matrix.isHermitian_one η 0 10 < 1 by
    exact ⟨(hb_stochOp_le_exact_radius hH.posSemidef η 0 10).trans_lt hex, hex⟩
  rw [hbSpectralRadiusExact_def]
  set T := hbStochOpExact (d := 1) Matrix.isHermitian_one η 0 10
  set ρ := gelfandRadius T
  obtain ⟨Sstar, _, hS_ne, hTS⟩ :=
    kreinRutman_psdCone T (hbStochOpExact_mapsTo_psdCone hH.posSemidef η 0 10)
  by_contra hge
  push Not at hge
  let s00 : ℝ := Sstar.toMatrix (0, 0) (0, 0)
  have hdet_entry : ∀ r₁ r₂ : Fin 2,
      (hbDetMat (1 : Matrix (Fin 1) (Fin 1) ℝ) η 0 * Sstar.toMatrix *
        (hbDetMat (1 : Matrix (Fin 1) (Fin 1) ℝ) η 0)ᵀ) (r₁, 0) (r₂, 0) =
        (if r₁ = 0 then 1 - η else 1) * (if r₂ = 0 then 1 - η else 1) * s00 := by
    intro r₁ r₂
    fin_cases r₁ <;> fin_cases r₂ <;>
      (simp only [hbDetMat_apply, hbTwoBlockMat_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, Matrix.one_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, ↓reduceIte, s00]; ring)
  have h00_eq : ρ * s00 = ((1 - η) ^ 2 + 2 * η ^ 2 / 10) * s00 := by
    have hentry := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hTS) (0, 0)) (0, 0)
    rw [hbStochOpExact_apply, map_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      hdet_entry 0 0] at hentry
    have htop : hbTopLeft Sstar.toMatrix = Matrix.of fun _ _ ↦ s00 := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
    rw [htop] at hentry
    simp only [hbTwoBlockMat_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, ↓reduceIte, Nat.cast_ofNat] at hentry
    linarith
  rcases eq_or_ne s00 0 with hs0 | hs_ne
  · apply hS_ne
    have hT0 : T Sstar = 0 := by
      ext ⟨r₁, i⟩ ⟨r₂, j⟩
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      have htop0 : hbTopLeft Sstar.toMatrix = 0 := by
        ext x y; rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; exact hs0
      rw [hbStochOpExact_apply, Matrix.add_apply, hdet_entry r₁ r₂, hs0, htop0]
      fin_cases r₁ <;> fin_cases r₂ <;> simp [hbTwoBlockMat_apply]
    have hρ0 : ρ • Sstar = 0 := hTS.symm.trans hT0
    rcases smul_eq_zero.mp hρ0 with h0 | h0
    · linarith
    · exact h0
  · have hρ_val : ρ = (1 - η) ^ 2 + 2 * η ^ 2 / 10 :=
      mul_right_cancel₀ hs_ne (h00_eq.trans (mul_comm _ _).symm |>.trans (mul_comm _ _))
    linarith

/-- Counterexample to positivity of the unscaled secular denominator `1 - c λ_i^2 ϕ_i(1)` in the
stable regime: at `d = 1`, `H = 1` (`H.PosDef`), `B = 10`, `β = 0` (`β ∈ [0, 1)`), and `η = 3/2`
(`η > 0`), both `hbStochOp` and `hbStochOpExact` are strictly stable (`ρ < 1`), yet
`1 - c λ_1^2 ϕ_1(1) = -2 < 0` and `hbSecularFnPaper` at `s = 1` is negative
(`-3/20 < 3/10 = hbSecularFn`), refuting `1 - c λ_i^2 ϕ_i(1) > 0` and
`hbSecularFnPaper 1 ≥ hbSecularFn 1` under stochastic stability. -/
theorem erratum_secular_paper_denom_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hH : H.PosDef := Matrix.PosDef.one
    let lam := sortedEigenvalues hH.1
    0 < (10 : ℕ) ∧ (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (0 : ℝ) < 3 / 2 ∧
      hbSpectralRadius H hH.1 (3 / 2) 0 10 < 1 ∧
      hbSpectralRadiusExact H hH.1 (3 / 2) 0 10 < 1 ∧
      1 - (3 / 2 : ℝ) ^ 2 * (1 - 0) ^ 2 * (lam 0) ^ 2 * hbPhi (lam 0) (3 / 2) 0 1 = -2 ∧
      hbSecularFnPaper lam (3 / 2) 0 10 1 = -3 / 20 ∧
      hbSecularFn lam (3 / 2) 0 10 1 = 3 / 10 ∧
      hbSecularFnPaper lam (3 / 2) 0 10 1 < hbSecularFn lam (3 / 2) 0 10 1 := by
  have hlam_eq : sortedEigenvalues (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).1 = fun _ ↦ 1 := by
    ext i; rw [Subsingleton.elim i 0]
    simpa [Matrix.trace, Fin.sum_univ_one] using
      sum_sortedEigenvalues_eq_trace (Matrix.isHermitian_one (n := Fin 1) (α := ℝ))
  obtain ⟨hst1, hst2⟩ := scalar_hb_exact_radius_lt_one (η := 3 / 2) (by norm_num)
  have hphi : hbPhi 1 (3 / 2) 0 1 = 4 / 3 := by
    rw [hbPhi_def]; norm_num
  have hden : 1 - (3 / 2 : ℝ) ^ 2 * (1 - 0) ^ 2 *
      (sortedEigenvalues (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).1 0) ^ 2 *
      hbPhi (sortedEigenvalues (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).1 0) (3 / 2) 0 1 = -2 := by
    rw [hlam_eq, hphi]; norm_num
  have hpap : hbSecularFnPaper (sortedEigenvalues (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).1)
      (3 / 2) 0 10 1 = -3 / 20 := by
    rw [hlam_eq, hbSecularFnPaper_def, Fin.sum_univ_one, hphi]; norm_num
  have htrue : hbSecularFn (sortedEigenvalues (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).1)
      (3 / 2) 0 10 1 = 3 / 10 := by
    rw [hlam_eq, hbSecularFn_def, Fin.sum_univ_one, hphi]; norm_num
  exact ⟨by decide, ⟨le_rfl, zero_lt_one⟩, by norm_num, hst1, hst2, hden, hpap, htrue,
    by linarith⟩

/-- Pole witness at `s = 1` for the unscaled secular denominator: at `d = 1`, `H = 1`, `B = 10`,
`β = 0`, `η = 1`, the iteration is strictly stable (`ρ < 1`), while `1 - c λ_1^2 ϕ_1(1) = 0` and
the `1/B`-scaled denominator equals `9/10`. -/
theorem erratum_secular_paper_pole_at_one :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hH : H.PosDef := Matrix.PosDef.one
    let lam := sortedEigenvalues hH.1
    hbSpectralRadius H hH.1 1 0 10 < 1 ∧
      hbSpectralRadiusExact H hH.1 1 0 10 < 1 ∧
      1 - (1 : ℝ) ^ 2 * (1 - 0) ^ 2 * (lam 0) ^ 2 * hbPhi (lam 0) 1 0 1 = 0 ∧
      1 - ((1 : ℝ) ^ 2 * (1 - 0) ^ 2 / 10) * (lam 0) ^ 2 * hbPhi (lam 0) 1 0 1 = 9 / 10 := by
  have hlam_eq : sortedEigenvalues (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).1 = fun _ ↦ 1 := by
    ext i; rw [Subsingleton.elim i 0]
    simpa [Matrix.trace, Fin.sum_univ_one] using
      sum_sortedEigenvalues_eq_trace (Matrix.isHermitian_one (n := Fin 1) (α := ℝ))
  obtain ⟨hst1, hst2⟩ := scalar_hb_exact_radius_lt_one (η := 1) (by norm_num)
  have hphi : hbPhi 1 1 0 1 = 1 := by
    rw [hbPhi_def]; norm_num
  refine ⟨hst1, hst2, ?_, ?_⟩ <;> (rw [hlam_eq, hphi]; norm_num)

end ErrataCounterexamples

end Papers.arxiv_2606_19179
