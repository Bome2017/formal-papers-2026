module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Jie Lu, "Robust Distributed
   Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection",
   arXiv:2602.22670, https://arxiv.org/abs/2602.22670. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22670.ConvergenceLemmas

/-!
# Repaired Parameter Feasibility, Sublinear Convergence Rate, and Communication Complexity

Repaired step-size and penalty parameter selections, feasibility of the Lyapunov LMI and
condition-number bounds, sublinear `O(1 / T)` convergence rate for RPP, RPP-CA algorithm
equivalence and `O(M̄ √κ_P / ε)` communication complexity via Chebyshev acceleration, and
intended-domain nonconvex multi-agent non-vacuity witnesses for *Robust Distributed Nonconvex
Optimization Enabling Communication Acceleration and Privacy Protection* (`arXiv:2602.22670v1`),
formalized under standard Lean axioms.

## Main declarations

* **Repaired parameters & feasibility**: `repairedTheta`, `repairedMargin`, `repairedRhoMin`,
  `coeffD2_le_one_div_twelve`, `repaired_c_ge`, `repairedTheta_gt_forty`,
  `coeffMuE_le_coeffD2_div_eighteen`, `sq_eta_add_sq_sigmaE_le_one_third`, `repairedMargin_ge`,
  `repairedMargin_pos`, `repairedRhoMin_pos`, `repaired_step_params_pos`, `repaired_posDef_matG`,
  `repaired_posDef_matB`, `repaired_condKappa_le`, `repaired_brange_posSemidef`,
  `exists_repaired_params`.
* **Repaired Theorem 1**: `repairedC1`, `repairedC2`, `repairedC1_nonneg`, `repairedC1_le_init`,
  `repaired_theorem1`.
* **RPP-CA & Repaired Proposition 1**: `RppCaIter`, `RppCaAlg1`, `rppCaIter_iff_rppIter`,
  `rppCaAlg1_iff_rppAlg1`, `repairedCommConst`, `repairedCommConst_pos`,
  `wNorm_le_chebPaperBound_mul_wNorm_chebNormMatrix`, `repaired_proposition1`,
  `repaired_proposition1_bounded_noise`.
* **Intended-domain nonconvex witnesses**: `exists_rppAlg1_zeroNoise`, `exists_rppCaAlg1_zeroNoise`,
  `theorem1_intended_domain_witness`, `proposition1_intended_domain_witness`.

## Source correspondence

Corresponds to `root.tex`, Section 3.3 and Section 4:
* Repaired parameter selections replacing (38)–(41): `repairedTheta`, `repairedMargin`,
  `repairedRhoMin`, `exists_repaired_params`, `repaired_condKappa_le`,
  `repaired_brange_posSemidef`.
* Repaired Theorem 1 and (42): `repairedC1`, `repairedC2`, `repairedC1_nonneg`,
  `repairedC1_le_init`, `repaired_theorem1`.
* RPP-CA execution, Lemma 5 integration, and Proposition 1 communication complexity: `RppCaIter`,
  `RppCaAlg1`, `rppCaAlg1_iff_rppAlg1`, `repaired_proposition1`,
  `repaired_proposition1_bounded_noise`.

## Formalization Notes

* Equations (38)–(41) of `root.tex` fail to guarantee feasibility of the LMI (35) and spectral bound
  (34) when `η ≠ 0` or `σ_e > 0`, and Theorem 1 / (42) writes `4 / α`, omits the initial `k = 1`
  gradient-noise contribution `2 ‖r^1‖^2 ≤ 2 σ_r^2 ‖x^1‖^2`, and omits the repaired `2 + max η 0`
  denominator. The repaired constants `repairedTheta`, `repairedMargin`, `repairedRhoMin`,
  `repairedC1`, and `repairedC2` resolve these issues whenever `σ_e^2` satisfies the spectral
  threshold in `repaired_theorem1`.
* Proposition 1 holds under the Lemma 5 precondition `1 < κ_P`, using the normalized Chebyshev
  consensus matrix `chebNormMatrix` with effective parameters
  `(β_CA * λ_1(P_τ), ρ_CA * λ_1(P_τ))`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_22670

/-! ### 1. Repaired Parameter Definitions and Feasibility -/

section RepairedParams

/-- Repaired scaling parameter `θ(d_2, c) = (c * d_2 + 1) / 2`. -/
noncomputable def repairedTheta (d2 c : ℝ) : ℝ := (c * d2 + 1) / 2

theorem repairedTheta_def (d2 c : ℝ) : repairedTheta d2 c = (c * d2 + 1) / 2 := rfl

/-- Repaired quadratic margin ensuring positive definiteness of the Lyapunov LMI. -/
noncomputable def repairedMargin (d2 η σe c : ℝ) : ℝ :=
  repairedTheta d2 c - 2 * (1 + 2 * c) * coeffMuE η σe -
    (5 * c / (6 * repairedTheta d2 c)) * (η ^ 2 + σe ^ 2)

theorem repairedMargin_def (d2 η σe c : ℝ) :
    repairedMargin d2 η σe c =
      repairedTheta d2 c - 2 * (1 + 2 * c) * coeffMuE η σe -
        (5 * c / (6 * repairedTheta d2 c)) * (η ^ 2 + σe ^ 2) := rfl

/-- Repaired minimum consensus penalty `ρ_min` guaranteeing the Lyapunov LMI and condition bound. -/
noncomputable def repairedRhoMin (Mbar d2 η σe σr c : ℝ) : ℝ :=
  ((1 + 2 * c) * (Mbar + 2 * σr)) / repairedMargin d2 η σe c +
    Real.sqrt ((5 * c * (Mbar ^ 2 + σr ^ 2) / (6 * repairedTheta d2 c)) /
      repairedMargin d2 η σe c)

theorem repairedRhoMin_def (Mbar d2 η σe σr c : ℝ) :
    repairedRhoMin Mbar d2 η σe σr c =
      ((1 + 2 * c) * (Mbar + 2 * σr)) / repairedMargin d2 η σe c +
        Real.sqrt ((5 * c * (Mbar ^ 2 + σr ^ 2) / (6 * repairedTheta d2 c)) /
          repairedMargin d2 η σe c) := rfl

/-- Upper bound `d_2 ≤ 1 / 12` when `λ_1(P) = 1`. -/
theorem coeffD2_le_one_div_twelve {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hPmax : Matrix.largestEigenvalue hP = 1) (hN : 2 ≤ N) (η : ℝ) :
    coeffD2 hP hN η ≤ 1 / 12 := by
  have hle : Matrix.secondSmallestEigenvalue hP (by simpa using hN) ≤ 1 := by
    rw [← hPmax]; exact Matrix.secondSmallestEigenvalue_le_largestEigenvalue hP (by simpa using hN)
  rw [coeffD2_def]
  exact (div_le_div_of_nonneg_right hle (by positivity)).trans (div_le_div_of_nonneg_left
    zero_le_one (by norm_num) (by linarith [le_max_right η 0] : (12 : ℝ) ≤ 6 * (2 + max η 0)))

/-- Lower bounds `960 ≤ c` and `80 ≤ c * d_2` from the repaired `c` threshold. -/
theorem repaired_c_ge {N : ℕ} [NeZero N] (hN : 2 ≤ N) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {η c : ℝ} (hc : 20 / (3 * coeffD2 hP.isHermitian hN η ^ 2) ≤ c) :
    960 ≤ c ∧ 80 ≤ c * coeffD2 hP.isHermitian hN η := by
  let d2 := coeffD2 hP.isHermitian hN η
  have hd2_pos : 0 < d2 := coeffD2_pos hP hN η
  have hd2_le := coeffD2_le_one_div_twelve hP.isHermitian hPmax hN η
  have hsq : 3 * d2 ^ 2 ≤ 1 / 48 := by nlinarith
  have hc960 : 960 ≤ c :=
    ((le_div_iff₀ (by positivity : 0 < 3 * d2 ^ 2)).mpr (by linarith)).trans hc
  have hmul := mul_le_mul_of_nonneg_right hc hd2_pos.le
  have hid : 20 / (3 * d2 ^ 2) * d2 = 20 / (3 * d2) := by field_simp [hd2_pos.ne']
  have h80 : (80 : ℝ) ≤ 20 / (3 * d2) :=
    (le_div_iff₀ (by positivity : 0 < 3 * d2)).mpr (by linarith)
  exact ⟨hc960, by linarith⟩

/-- Strict lower bound `40 < repairedTheta d_2 c`. -/
theorem repairedTheta_gt_forty {N : ℕ} [NeZero N] (hN : 2 ≤ N) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {η c : ℝ} (hc : 20 / (3 * coeffD2 hP.isHermitian hN η ^ 2) ≤ c) :
    40 < repairedTheta (coeffD2 hP.isHermitian hN η) c := by
  have hcd := (repaired_c_ge hN hP hPmax hc).2; rw [repairedTheta_def]; linarith

/-- Privacy-noise multiplier bound `μ_e ≤ d_2 / 18`. -/
theorem coeffMuE_le_coeffD2_div_eighteen {N : ℕ} (hN : 2 ≤ N) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) {η σe : ℝ} (hη : |η| < 1 / 2)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) * Matrix.secondSmallestEigenvalue hP (by simpa using hN) /
      (216 * (2 + max η 0))) :
    coeffMuE η σe ≤ coeffD2 hP hN η / 18 := by
  have hq := coeffQ_pos_of_abs_lt hη; have h12 : 0 < 1 - 2 * |η| := by linarith
  have h2m : 0 < 2 + max η 0 := by linarith [le_max_right η 0]
  rw [coeffMuE_def, coeffD2_def]
  have hdiv := div_le_div_of_nonneg_right hσe hq.le
  have hid : ((1 - 2 * |η|) * Matrix.secondSmallestEigenvalue hP (by simpa using hN) /
        (216 * (2 + max η 0))) / coeffQ η =
      Matrix.secondSmallestEigenvalue hP (by simpa using hN) / (6 * (2 + max η 0)) / 18 := by
    rw [coeffQ_def]; field_simp [h12.ne', h2m.ne']; ring
  linarith

/-- Uniform privacy-noise sum-of-squares bound `η^2 + σ_e^2 ≤ 1 / 3`. -/
theorem sq_eta_add_sq_sigmaE_le_one_third {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hPmax : Matrix.largestEigenvalue hP = 1) {η σe : ℝ} (hη : |η| < 1 / 2)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) * Matrix.secondSmallestEigenvalue hP (by simpa using hN) /
      (216 * (2 + max η 0))) :
    η ^ 2 + σe ^ 2 ≤ 1 / 3 := by
  have hlam : Matrix.secondSmallestEigenvalue hP (by simpa using hN) ≤ 1 := by
    rw [← hPmax]; exact Matrix.secondSmallestEigenvalue_le_largestEigenvalue hP (by simpa using hN)
  have hnum : (1 - 2 * |η|) * Matrix.secondSmallestEigenvalue hP (by simpa using hN) ≤ 1 := by
    have : 0 ≤ 1 - 2 * |η| := by linarith
    nlinarith [abs_nonneg η]
  have hσe_le : σe ^ 2 ≤ 1 / 432 :=
    hσe.trans ((div_le_div_of_nonneg_right hnum (by positivity)).trans (div_le_div_of_nonneg_left
      zero_le_one (by norm_num) (by linarith [le_max_right η 0] : (432 : ℝ) ≤ 216 * (2 + max η 0))))
  have hη_sq : η ^ 2 < 1 / 4 := by
    have h2 : |η| ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg η]
    rw [sq_abs] at h2; linarith
  linarith

/-- Lower bound `c * d_2 / 8 ≤ repairedMargin d_2 η σ_e c`. -/
theorem repairedMargin_ge {N : ℕ} [NeZero N] (hN : 2 ≤ N) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {η σe c : ℝ} (hη : |η| < 1 / 2)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) *
      Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) /
      (216 * (2 + max η 0)))
    (hc : 20 / (3 * coeffD2 hP.isHermitian hN η ^ 2) ≤ c) :
    c * coeffD2 hP.isHermitian hN η / 8 ≤
      repairedMargin (coeffD2 hP.isHermitian hN η) η σe c := by
  let d2 := coeffD2 hP.isHermitian hN η; let θ := repairedTheta d2 c
  have hd2_pos : 0 < d2 := coeffD2_pos hP hN η
  obtain ⟨hc960, _⟩ := repaired_c_ge hN hP hPmax hc
  have hθ_pos : 0 < θ := by linarith [repairedTheta_gt_forty hN hP hPmax hc]
  have hθ_ge : c * d2 / 2 ≤ θ := by change c * d2 / 2 ≤ (c * d2 + 1) / 2; linarith
  have hμe := coeffMuE_le_coeffD2_div_eighteen hN hP.isHermitian hη hσe
  have hterm2 : 2 * (1 + 2 * c) * coeffMuE η σe ≤ c * d2 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hμe (by linarith : 0 ≤ 2 * (1 + 2 * c))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (1 + 2 * c) ≤ 2 * ((9 / 4 : ℝ) * c))
      (by positivity : 0 ≤ d2 / 18)
    linarith
  have hsum_sq := sq_eta_add_sq_sigmaE_le_one_third hN hP.isHermitian hPmax hη hσe
  have hterm3 : (5 * c / (6 * θ)) * (η ^ 2 + σe ^ 2) ≤ c * d2 / 12 := by
    have hc_pos : 0 < c := by linarith
    have h5θ : 5 * c / (6 * θ) ≤ 5 / (3 * d2) := by
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 5 * c)
        (by positivity : 0 < 3 * (c * d2)) (by linarith : 3 * (c * d2) ≤ 6 * θ)
      linarith [show 5 * c / (3 * (c * d2)) = 5 / (3 * d2) by field_simp [hc_pos.ne', hd2_pos.ne']]
    have h5d2 : 5 / (3 * d2) ≤ c * d2 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right (hc : 20 / (3 * d2 ^ 2) ≤ c) hd2_pos.le
      have hid1 : 20 / (3 * d2 ^ 2) * d2 = 4 * (5 / (3 * d2)) := by field_simp [hd2_pos.ne']; ring
      linarith
    linarith [mul_le_mul (h5θ.trans h5d2) hsum_sq (by positivity) (by positivity)]
  rw [repairedMargin_def]; change c * d2 / 8 ≤ θ - _ - _; linarith

/-- Strict positivity of `repairedMargin` under the repaired parameter bounds. -/
theorem repairedMargin_pos {N : ℕ} [NeZero N] (hN : 2 ≤ N) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {η σe c : ℝ} (hη : |η| < 1 / 2)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) *
      Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) /
      (216 * (2 + max η 0)))
    (hc : 20 / (3 * coeffD2 hP.isHermitian hN η ^ 2) ≤ c) :
    0 < repairedMargin (coeffD2 hP.isHermitian hN η) η σe c := by
  have h1 := (repaired_c_ge hN hP hPmax hc).2; linarith [repairedMargin_ge hN hP hPmax hη hσe hc]

/-- Strict positivity of `repairedRhoMin` under the repaired parameter bounds. -/
theorem repairedRhoMin_pos {N : ℕ} [NeZero N] (hN : 2 ≤ N) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {Mbar η σe σr c : ℝ} (hMbar : 0 < Mbar) (hσr : 0 ≤ σr) (hη : |η| < 1 / 2)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) *
      Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) /
      (216 * (2 + max η 0)))
    (hc : 20 / (3 * coeffD2 hP.isHermitian hN η ^ 2) ≤ c) :
    0 < repairedRhoMin Mbar (coeffD2 hP.isHermitian hN η) η σe σr c := by
  have hm := repairedMargin_pos hN hP hPmax hη hσe hc
  have hc960 := (repaired_c_ge hN hP hPmax hc).1; rw [repairedRhoMin_def]
  have h1 : 0 < ((1 + 2 * c) * (Mbar + 2 * σr)) /
      repairedMargin (coeffD2 hP.isHermitian hN η) η σe c := by positivity
  linarith [Real.sqrt_nonneg ((5 * c * (Mbar ^ 2 + σr ^ 2) /
    (6 * repairedTheta (coeffD2 hP.isHermitian hN η) c)) /
    repairedMargin (coeffD2 hP.isHermitian hN η) η σe c)]

section FeasibilityGroup

variable {N : ℕ} [NeZero N] (hN : 2 ≤ N) {P : Matrix (Fin N) (Fin N) ℝ}
  (hP : IsConsensusMatrix P) (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
  {Mbar α β ρ η σe σr c : ℝ} (hMbar : 0 < Mbar) (hσr : 0 ≤ σr) (hη : |η| < 1 / 2)
  (hσe : σe ^ 2 ≤ (1 - 2 * |η|) *
    Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) /
    (216 * (2 + max η 0)))
  (hc : 20 / (3 * coeffD2 hP.isHermitian hN η ^ 2) ≤ c)
  (hρ : repairedRhoMin Mbar (coeffD2 hP.isHermitian hN η) η σe σr c ≤ ρ)
  (hα : α = (repairedTheta (coeffD2 hP.isHermitian hN η) c * ρ)⁻¹) (hβ : β = α / 2)

include hN hP hPmax hMbar hσr hη hσe hc hρ hα hβ

/-- Feasibility of `0 < ρ`, `0 < α`, `0 < β`, and `ρ ≤ (2 * α)⁻¹` under the repaired choices. -/
theorem repaired_step_params_pos : 0 < ρ ∧ 0 < α ∧ 0 < β ∧ ρ ≤ (2 * α)⁻¹ := by
  have hρ_pos : 0 < ρ := (repairedRhoMin_pos hN hP hPmax hMbar hσr hη hσe hc).trans_le hρ
  have hθ_pos : 0 < repairedTheta (coeffD2 hP.isHermitian hN η) c := by
    linarith [repairedTheta_gt_forty hN hP hPmax hc]
  have hα_pos : 0 < α := by rw [hα]; exact inv_pos.mpr (mul_pos hθ_pos hρ_pos)
  have hβ_pos : 0 < β := by rw [hβ]; linarith
  have hρ_le : ρ ≤ (2 * α)⁻¹ := by
    rw [hα, show (2 * (repairedTheta (coeffD2 hP.isHermitian hN η) c * ρ)⁻¹)⁻¹ =
      repairedTheta (coeffD2 hP.isHermitian hN η) c * ρ / 2 by field_simp [hθ_pos.ne', hρ_pos.ne']]
    nlinarith [repairedTheta_gt_forty hN hP hPmax hc]
  exact ⟨hρ_pos, hα_pos, hβ_pos, hρ_le⟩

/-- Positive definiteness of `matG α β P` under the repaired parameter choices. -/
theorem repaired_posDef_matG : (matG α β P).PosDef := by
  obtain ⟨_, _, hβ_pos, _⟩ := repaired_step_params_pos hN hP hPmax hMbar hσr hη hσe hc hρ hα hβ
  exact posDef_matG hP.isHermitian hβ_pos.le (by rw [hPmax, hβ]; linarith)

/-- Positive definiteness of `matB α β ρ P` under the repaired parameter choices. -/
theorem repaired_posDef_matB : (matB α β ρ P).PosDef := by
  obtain ⟨_, hα_pos, _, hρ_le⟩ :=
    repaired_step_params_pos hN hP hPmax hMbar hσr hη hσe hc hρ hα hβ
  rw [hβ]; exact posDef_matB_half hP.posSemidef hPmax hα_pos hρ_le

/-- Spectral condition-ratio bound `condKappa ... ≤ c * d_2 / λ_{N-1}(P)` under the repaired
parameter choices. -/
theorem repaired_condKappa_le
    (hB : (matB α β ρ P).PosDef :=
      repaired_posDef_matB hN hP hPmax hMbar hσr hη hσe hc hρ hα hβ) :
    condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) := by
  obtain ⟨hρ_pos, hα_pos, _, hρ_le⟩ :=
    repaired_step_params_pos hN hP hPmax hMbar hσr hη hσe hc hρ hα hβ
  have hB' : (matB α (α / 2) ρ P).PosDef := by simpa only [hβ] using hB
  have hmaxB := largestEigenvalue_matB_half hP.posSemidef hPmax hα_pos hρ_le hB'
  have hmax_eq : Matrix.largestEigenvalue hB.isHermitian = 2 / α - ρ := by subst hβ; exact hmaxB
  have h2α : 2 / α - ρ = c * coeffD2 hP.isHermitian hN η * ρ := by
    rw [hα, div_inv_eq_mul, repairedTheta_def]; ring
  have hlamP := Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
    (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  rw [condKappa_def, hmax_eq, h2α]
  exact (by field_simp [hρ_pos.ne', hlamP.ne'] :
    c * coeffD2 hP.isHermitian hN η * ρ /
      (ρ * Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN)) =
    c * coeffD2 hP.isHermitian hN η /
      Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN)).le

/-- Positive semidefiniteness of the Lyapunov LMI under the repaired parameter choices. -/
theorem repaired_brange_posSemidef :
    ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef := by
  obtain ⟨hρ_pos, hα_pos, _, hρ_le⟩ :=
    repaired_step_params_pos hN hP hPmax hMbar hσr hη hσe hc hρ hα hβ
  let d2 := coeffD2 hP.isHermitian hN η; let θ := repairedTheta d2 c
  let mar := repairedMargin d2 η σe c
  let A := (1 + 2 * c) * (Mbar + 2 * σr); let K := 5 * c * (Mbar ^ 2 + σr ^ 2) / (6 * θ)
  have hc960 := (repaired_c_ge hN hP hPmax hc).1
  have hθ_pos : 0 < θ := by linarith [repairedTheta_gt_forty hN hP hPmax hc]
  have hmar_pos := repairedMargin_pos hN hP hPmax hη hσe hc; have hK_nn : 0 ≤ K := by positivity
  have hmar_ρ : Real.sqrt (K / mar) ≤ ρ ∧ Real.sqrt (K / mar) * mar ≤ mar * ρ - A := by
    have h1 : A / mar + Real.sqrt (K / mar) ≤ ρ := by simpa only [repairedRhoMin_def] using hρ
    have hA_nn : 0 ≤ A / mar := div_nonneg (by positivity) hmar_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 hmar_pos.le
    rw [mul_add, mul_div_cancel₀ _ hmar_pos.ne', mul_comm mar] at h2
    exact ⟨by linarith, by linarith⟩
  have hquad : 0 ≤ mar * ρ - A - K / ρ := by
    have hmul := mul_le_mul hmar_ρ.1 hmar_ρ.2 (by positivity) hρ_pos.le
    have hsq : Real.sqrt (K / mar) * (Real.sqrt (K / mar) * mar) = K := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (div_nonneg hK_nn hmar_pos.le),
        div_mul_cancel₀ _ hmar_pos.ne']
    exact sub_nonneg.mpr ((div_le_iff₀ hρ_pos).mpr (by linarith))
  have hscalar : 0 ≤ (1 / 2 : ℝ) * α⁻¹ -
      (1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ) -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) * α := by
    have hα_inv : α⁻¹ = θ * ρ := by rw [hα, inv_inv]
    rw [show (1 / 2 : ℝ) * α⁻¹ - (1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ) -
        (5 * coeffD1 Mbar ρ η σe σr * c / 12) * α = (mar * ρ - A - K / ρ) / 2 by
      rw [hα_inv, hα, coeffD1_def]; dsimp only [mar, A, K]; rw [repairedMargin_def]; dsimp only [θ]
      field_simp [hθ_pos.ne', hρ_pos.ne']; ring]
    linarith
  have hB := repaired_posDef_matB hN hP hPmax hMbar hσr hη hσe hc hρ hα hβ
  have hBmin : hB.isHermitian.minEigenvalue = α⁻¹ := by
    have hB' : (matB α (α / 2) ρ P).PosDef := by simpa only [hβ] using hB
    have hm := minEigenvalue_matB_half hP.posSemidef hP.mulVec_one hPmax hα_pos hρ_le hB'
    subst hβ; exact hm
  have hBinv_max : hB.inv.isHermitian.maxEigenvalue = α := by
    rw [hB.maxEigenvalue_inv, hBmin, inv_inv]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (((hB.isHermitian.smul (IsSelfAdjoint.all _)).sub (Matrix.isHermitian_one.smul
      (IsSelfAdjoint.all _))).sub (hB.inv.isHermitian.smul (IsSelfAdjoint.all _))) fun v ↦ ?_
  have hvB := hB.isHermitian.minEigenvalue_mul_dotProduct_le v; rw [hBmin] at hvB
  have hvBinv := hB.inv.isHermitian.dotProduct_le_maxEigenvalue_mul v; rw [hBinv_max] at hvBinv
  have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hc3 : 0 ≤ 5 * coeffD1 Mbar ρ η σe σr * c / 12 := by
    have := coeffD1_nonneg Mbar ρ η σe σr; positivity
  have hmul_b := mul_le_mul_of_nonneg_left hvBinv hc3; have hmul_s := mul_nonneg hscalar hv_nn
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

end FeasibilityGroup

/-- Existence of feasible parameters `(c, α, β, ρ)` satisfying all repaired convergence conditions
under the spectral privacy-noise threshold. -/
theorem exists_repaired_params {N : ℕ} [NeZero N] (hN : 2 ≤ N) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {Mbar η σe σr : ℝ} (hMbar : 0 < Mbar) (hσr : 0 ≤ σr) (hη : |η| < 1 / 2)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) *
      Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) /
      (216 * (2 + max η 0))) :
    ∃ c α β ρ : ℝ,
      0 < c ∧ 20 / (3 * coeffD2 hP.isHermitian hN η ^ 2) ≤ c ∧
      0 < ρ ∧ repairedRhoMin Mbar (coeffD2 hP.isHermitian hN η) η σe σr c ≤ ρ ∧
      0 < α ∧ 0 < β ∧
      α = (repairedTheta (coeffD2 hP.isHermitian hN η) c * ρ)⁻¹ ∧ β = α / 2 ∧
      ρ ≤ (2 * α)⁻¹ ∧ (matG α β P).PosDef ∧
      ∃ hB : (matB α β ρ P).PosDef,
        condKappa hP.isHermitian hN hB.isHermitian ρ ≤
          c * coeffD2 hP.isHermitian hN η /
            Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) ∧
        ((1 / 2 : ℝ) • matB α β ρ P -
          ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
          (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef := by
  let d2 := coeffD2 hP.isHermitian hN η; let c := 20 / (3 * d2 ^ 2)
  let ρ := repairedRhoMin Mbar d2 η σe σr c; let α := (repairedTheta d2 c * ρ)⁻¹
  have hc960 := (repaired_c_ge hN hP hPmax (c := c) le_rfl).1
  obtain ⟨hρ_pos, hα_pos, hβ_pos, hρ_le⟩ :=
    repaired_step_params_pos hN hP hPmax hMbar hσr hη hσe (c := c) (ρ := ρ) le_rfl le_rfl rfl rfl
  have hB := repaired_posDef_matB hN hP hPmax hMbar hσr hη hσe le_rfl le_rfl rfl rfl
  exact ⟨c, α, α / 2, ρ, by linarith, le_rfl, hρ_pos, le_rfl, hα_pos, hβ_pos, rfl, rfl, hρ_le,
    repaired_posDef_matG hN hP hPmax hMbar hσr hη hσe le_rfl le_rfl rfl rfl, hB,
    repaired_condKappa_le hN hP hPmax hMbar hσr hη hσe le_rfl le_rfl rfl rfl hB,
    repaired_brange_posSemidef hN hP hPmax hMbar hσr hη hσe le_rfl le_rfl rfl rfl⟩

end RepairedParams

/-! ### 2. Repaired Theorem 1: Sublinear Convergence Rate of RPP -/

section RepairedTheorem1

/-- Repaired initial energy constant `C_1` in the `O(1 / T)` convergence rate bound. -/
noncomputable def repairedC1 {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Mbar : ℝ) (x1 : AgentVec N d) : ℝ :=
  stackedObj f x1 - optVal f + (2 / Mbar) * ‖stackedGrad g 0‖ ^ 2

theorem repairedC1_def {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Mbar : ℝ) (x1 : AgentVec N d) :
    repairedC1 f g Mbar x1 =
      stackedObj f x1 - optVal f + (2 / Mbar) * ‖stackedGrad g 0‖ ^ 2 := rfl

/-- Repaired rate multiplier `C_2` in the `O(1 / T)` convergence rate bound. -/
noncomputable def repairedC2 (α η c : ℝ) : ℝ := 9 / α + 8 + (36 + 72 / c) / (2 + max η 0)

theorem repairedC2_def (α η c : ℝ) :
    repairedC2 α η c = 9 / α + 8 + (36 + 72 / c) / (2 + max η 0) := rfl

private lemma alpha_inv_ge_of_brange {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {Mbar α β ρ η σe σr c : ℝ} (hα : 0 < α) (hB : (matB α β ρ P).PosDef) (hβ : β = α / 2)
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef) :
    (1 + 2 * c) * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ) +
      (5 * coeffD1 Mbar ρ η σe σr * c / 6) * α ≤ α⁻¹ := by
  subst hβ; set r : Fin N → ℝ := Matrix.consensusUnitVec (Fin N)
  have hr_norm : r ⬝ᵥ r = 1 := Matrix.consensusUnitVec_dotProduct_self
  have hPr : P *ᵥ r = 0 := by
    simpa [r, Matrix.consensusUnitVec_def, Matrix.mulVec_smul] using
      congrArg ((Real.sqrt (Fintype.card (Fin N)))⁻¹ • ·) hP.mulVec_one
  have hGpd := posDef_matG hP.isHermitian (α := α) (by positivity : 0 ≤ α / 2)
    (by rw [hPmax]; linarith)
  have hGr : matG α (α / 2) P *ᵥ r = α • r := by
    rw [matG_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPr,
      smul_zero, sub_zero]
  have hGinvr : (matG α (α / 2) P)⁻¹ *ᵥ r = α⁻¹ • r := by
    calc _ = α⁻¹ • ((matG α (α / 2) P)⁻¹ *ᵥ (matG α (α / 2) P *ᵥ r)) := by
            rw [hGr, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
      _ = α⁻¹ • r := by rw [Matrix.mulVec_mulVec, inv_matG_mul_matG hGpd, Matrix.one_mulVec]
  have hBr : matB α (α / 2) ρ P *ᵥ r = α⁻¹ • r := by
    rw [matB_def, Matrix.sub_mulVec, hGinvr, Matrix.smul_mulVec, hPr, smul_zero, sub_zero]
  have hBinvr : (matB α (α / 2) ρ P)⁻¹ *ᵥ r = α • r := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
    calc _ = α • ((matB α (α / 2) ρ P)⁻¹ *ᵥ (matB α (α / 2) ρ P *ᵥ r)) := by
            rw [hBr, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
      _ = α • r := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hdot := hBrange.dotProduct_mulVec_nonneg r
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBr, hBinvr,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hr_norm, mul_one] at hdot
  linarith

/-- Nonnegativity of `repairedC1` under the Lyapunov LMI and condition-number hypotheses. -/
theorem repairedC1_nonneg {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsLocalSmooth M f g] [IsLowerBoundedObj f]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {α β ρ η σe σr c : ℝ} (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 (maxSmoothConst M) ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) :
    0 ≤ repairedC1 f g (maxSmoothConst M) (x 1) := by
  have hMbar := maxSmoothConst_pos (@IsLocalSmooth.pos N d M f g _)
  have hfg := hasLipschitzGrad_stackedObj M f g
  have hlo := repaired_lemma4_ge_optVal (f := f) hN hP hPmax hfg hG hB hρ hη hc hκ hBrange hAlg 0
  have hhi := repaired_lemma4_init_norm_sq (f := f) hN hP hMbar hG hB hρ hη hc hκ hBrange hAlg
  have hμe := coeffMuE_nonneg_of_abs_lt hη σe; have hσr := hAlg.noise.nonneg_r
  have hR_ge : maxSmoothConst M ≤ maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ := by
    linarith [mul_nonneg hμe hρ.le]
  have hcoef : (2 + c) / ((1 + 2 * c) *
      (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ)) ≤ 2 / maxSmoothConst M :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hR_ge (by positivity))).trans
      ((div_le_div_iff₀ (by positivity) hMbar).mpr (by nlinarith))
  have hnorm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖stackedGrad g 0‖)
  rw [repairedC1_def]; linarith

/-- Upper bound `repairedC1 ... ≤ stackedObj f 0 - optVal f + (5 / (2 * M̄)) * ‖∇f̃(0)‖^2`. -/
theorem repairedC1_le_init {N d : ℕ} [NeZero N]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsLocalSmooth M f g]
    {α β ρ η σe σr c : ℝ} (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 (maxSmoothConst M) ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) :
    repairedC1 f g (maxSmoothConst M) (x 1) ≤
      stackedObj f 0 - optVal f + (5 / (2 * maxSmoothConst M)) * ‖stackedGrad g 0‖ ^ 2 := by
  have hMbar := maxSmoothConst_pos (@IsLocalSmooth.pos N d M f g _)
  have hfg := hasLipschitzGrad_stackedObj M f g
  let R := (1 + 2 * c) * (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ)
  have hμe := coeffMuE_nonneg_of_abs_lt hη σe; have hσr := hAlg.noise.nonneg_r
  have hGinv_psd : ((matG α β P)⁻¹ - R • 1).PosSemidef := by
    let K := 5 * coeffD1 (maxSmoothConst M) ρ η σe σr * c / 12
    have hK_nn : 0 ≤ K := by have := coeffD1_nonneg (maxSmoothConst M) ρ η σe σr; positivity
    have hmat_eq : (matG α β P)⁻¹ - R • 1 = (2 : ℝ) • (((1 / 2 : ℝ) • matB α β ρ P -
        (R / 2) • 1 - K • (matB α β ρ P)⁻¹) + K • (matB α β ρ P)⁻¹) + ρ • P := by
      rw [← matB_add_smul_eq_inv_matG (ρ := ρ)]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hBhalf_psd :
        ((1 / 2 : ℝ) • matB α β ρ P - (R / 2) • 1 - K • (matB α β ρ P)⁻¹).PosSemidef := by
      rwa [show R / 2 = (1 + 2 * c) / 2 * (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ) by
        dsimp only [R]; ring]
    rw [hmat_eq]
    exact ((hBhalf_psd.add (hB.inv.posSemidef.smul hK_nn)).smul (by norm_num)).add
      (hP.posSemidef.smul hρ.le)
  have hw_eq : wNorm (matG α β P)⁻¹ (x 1) = wNorm (matG α β P) (stackedGrad g 0) := by
    rw [hAlg.x_one, wNorm_neg, wNorm_def, wNorm_def, ← LinearMap.comp_apply,
      ← Matrix.kronIdMap_mul, inv_matG_mul_matG hG, Matrix.kronIdMap_id, LinearMap.id_apply,
      real_inner_comm]
  have hRx1 : R * ‖x 1‖ ^ 2 ≤ wNorm (matG α β P) (stackedGrad g 0) := by
    have hw := wNorm_nonneg hGinv_psd (x 1)
    rw [wNorm_sub_matrix, wNorm_smul_matrix, wNorm_one, hw_eq] at hw; linarith
  have hMbar_x1 := (mul_le_mul_of_nonneg_right
    (by nlinarith [mul_nonneg hμe hρ.le] : maxSmoothConst M ≤ R) (sq_nonneg ‖x 1‖)).trans hRx1
  have hw_nn := wNorm_nonneg hG.posSemidef (stackedGrad g 0)
  have hinner : ⟪stackedGrad g 0, x 1⟫_ℝ = -wNorm (matG α β P) (stackedGrad g 0) := by
    rw [hAlg.x_one, inner_neg_right, ← wNorm_def]
  have hsmooth := hfg.apply_le_add_inner_add_div_norm_sq 0 (x 1); rw [sub_zero, hinner] at hsmooth
  have h25 := mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hMbar (by positivity)).mpr
    (by linarith : 2 * (2 * maxSmoothConst M) ≤ 5 * maxSmoothConst M)) (sq_nonneg ‖stackedGrad g 0‖)
  rw [repairedC1_def]; linarith

private lemma largestEigenvalue_matG_le_alpha {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) {α β : ℝ} (hβ : 0 ≤ β) :
    Matrix.largestEigenvalue (isHermitian_matG α β hP.isHermitian) ≤ α := by
  rw [largestEigenvalue_eq_maxEigenvalue]; set hG := isHermitian_matG α β hP.isHermitian
  obtain ⟨i₀, hi₀⟩ := hG.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : Fin N → ℝ := ⇑(hG.eigenvectorBasis i₀)
  have hu_norm : u ⬝ᵥ u = 1 := by
    have h : ‖hG.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hG.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h; simpa [u, dotProduct, sq] using h
  have hu_eig : u ⬝ᵥ (matG α β P *ᵥ u) = hG.maxEigenvalue := by
    rw [hG.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, hi₀]
  have hPu : 0 ≤ u ⬝ᵥ (P *ᵥ u) := by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg u
  rw [← hu_eig, matG_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hu_norm, mul_one]
  nlinarith

private lemma potential_telescoping (pot : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (pot (k - 1) - pot k) = pot 0 - pot m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]; simp only [Nat.add_sub_cancel]; ring

private lemma pot_step_bounds {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr c : ℝ} (hfg : TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g))
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hIter : RppIter g P (matG α β P) ρ η x dvar dhat e r)
    (hNoise : PrivacyNoiseCond σe σr x e r)
    (hd0 : Matrix.kronIdMap P (dvar 0) = Matrix.kronIdMap P (dhat 0 + η • x 0))
    {k : ℕ} (hk : 1 ≤ k) :
    let pot := potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar
    wNorm (matB α β ρ P) (x (k + 1) - x k) ≤ 4 * (pot (k - 1) - pot k) ∧
      ρ * wNorm P (x (k + 1) - x k) ≤ 4 * (pot (k - 1) - pot k) ∧
      wNorm (matB α β ρ P) (wSeq x k) ≤ (12 / c) * (pot (k - 1) - pot k) := by
  have hstep := repaired_lemma3 hN hP hPmax hfg hG hB hρ hη hc hκ hBrange hIter hNoise hd0 hk
  have hwB := wNorm_nonneg hB.posSemidef (x (k + 1) - x k)
  have hwP := mul_nonneg hρ.le (wNorm_nonneg hP.posSemidef (x (k + 1) - x k))
  have hwc : 0 ≤ (c / 12) * wNorm (matB α β ρ P) (wSeq x k) :=
    mul_nonneg (by positivity) (wNorm_nonneg hB.posSemidef _)
  have hsplit : wNorm (matB α β ρ P + ρ • P) (x (k + 1) - x k) =
      wNorm (matB α β ρ P) (x (k + 1) - x k) + ρ * wNorm P (x (k + 1) - x k) := by
    rw [wNorm_add_matrix, wNorm_smul_matrix]
  have hw_le : (c / 12) * wNorm (matB α β ρ P) (wSeq x k) ≤
      potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar (k - 1) -
        potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar k := by linarith
  have hw_mul := mul_le_mul_of_nonneg_left hw_le (by positivity : 0 ≤ 12 / c)
  have hid : 12 / c * ((c / 12) * wNorm (matB α β ρ P) (wSeq x k)) =
      wNorm (matB α β ρ P) (wSeq x k) := by field_simp [hc.ne']
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma sum_avg_grad_sq_le {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsLocalSmooth M f g] [IsLowerBoundedObj f]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {α β ρ η σe σr c : ℝ} (hα_pos : 0 < α) (hc_pos : 0 < c) (hρ_pos : 0 < ρ)
    (hη : |η| < 1 / 2) (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef)
    (hBmin : hB.isHermitian.minEigenvalue = α⁻¹) (h2σr : (1 + 2 * c) * (2 * σr) ≤ α⁻¹)
    (hc_ge : 2 ≤ c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 (maxSmoothConst M) ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 ≤
      (9 / α) * (potentialSeq f hP.isHermitian hN hB.isHermitian (maxSmoothConst M) ρ η σe σr c
        x dvar 0 - optVal f + 2 * σr ^ 2 * α * ‖x 1‖ ^ 2) := by
  have hfg := hasLipschitzGrad_stackedObj M f g
  have hd0 := congrArg (Matrix.kronIdMap P) hAlg.d_zero_eq
  let pot := potentialSeq f hP.isHermitian hN hB.isHermitian (maxSmoothConst M) ρ η σe σr c x dvar
  have hpot_ge := repaired_lemma4_ge_optVal (f := f) hN hP hPmax.le hfg hG hB hρ_pos hη hc_pos hκ
    hBrange hAlg
  have hpot_dec : ∀ k, 1 ≤ k → pot k ≤ pot (k - 1) := fun k hk ↦
    repaired_lemma3_nonpos hN hP hPmax.le hfg hG hB hρ_pos hη hc_pos hκ hBrange
      hAlg.iter hAlg.noise hd0 hk
  have hdx_pot : ∀ k, 1 ≤ k → wNorm (matB α β ρ P) (x (k + 1) - x k) ≤ 4 * (pot (k - 1) - pot k) :=
    fun k hk ↦ (pot_step_bounds hN hP hPmax.le hfg hG hB hρ_pos hη hc_pos hκ hBrange
      hAlg.iter hAlg.noise hd0 hk).1
  have hgrad_k : ∀ k : ℕ, 1 ≤ k → (N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 ≤
      (8 / α) * (pot (k - 1) - pot k) + 2 * ‖r k‖ ^ 2 := fun k hk ↦ by
    have hJfo := congrArg (Matrix.kronIdMap (matJ N)) (hAlg.firstOrder_opt hG k)
    rw [map_zero, map_add, map_add, map_add, LinearMap.map_smul, ← LinearMap.comp_apply,
      ← Matrix.kronIdMap_mul, matJ_mul_eq_zero hP.isHermitian hP.mulVec_one,
      Matrix.kronIdMap_zero, LinearMap.zero_apply, smul_zero, add_zero] at hJfo
    have hJeq : Matrix.kronIdMap (matJ N) (stackedGrad g (x k)) =
        -(Matrix.kronIdMap (matJ N) (Matrix.kronIdMap (matB α β ρ P) (x (k + 1) - x k)) +
          Matrix.kronIdMap (matJ N) (r k)) := eq_neg_of_add_eq_zero_left (by rw [← hJfo]; abel)
    have hJnorm_sq : (N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 =
        ‖Matrix.kronIdMap (matJ N) (stackedGrad g (x k))‖ ^ 2 := by
      rw [norm_sq_kronIdMap_matJ]; simp only [stackedGrad_apply]
    have htri : ‖Matrix.kronIdMap (matJ N) (stackedGrad g (x k))‖ ^ 2 ≤
        2 * ‖Matrix.kronIdMap (matJ N) (Matrix.kronIdMap (matB α β ρ P) (x (k + 1) - x k))‖ ^ 2 +
          2 * ‖Matrix.kronIdMap (matJ N) (r k)‖ ^ 2 := by
      rw [hJeq, norm_neg]
      set a := Matrix.kronIdMap (matJ N) (Matrix.kronIdMap (matB α β ρ P) (x (k + 1) - x k))
      set b := Matrix.kronIdMap (matJ N) (r k)
      nlinarith [pow_le_pow_left₀ (norm_nonneg (a + b)) (norm_add_le a b) 2, sq_nonneg (‖a‖ - ‖b‖)]
    have hJB := norm_sq_kronIdMap_matJ_matB_le hα_pos hP.isHermitian hP.mulVec_one hG.isUnit
      hBmin.symm.le (x (k + 1) - x k)
    have hJr := norm_sq_kronIdMap_matJ_le (r k)
    have h2α := mul_le_mul_of_nonneg_left (hdx_pot k hk) (by positivity : (0 : ℝ) ≤ 2 * α⁻¹)
    linarith [show 2 * α⁻¹ * (4 * (pot (k - 1) - pot k)) = (8 / α) * (pot (k - 1) - pot k) by ring]
  have hsum_r : ∑ k ∈ Finset.Icc 1 T, 2 * ‖r k‖ ^ 2 ≤
      (1 / α) * (pot 0 - pot T + 2 * σr ^ 2 * α * ‖x 1‖ ^ 2) := by
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, sub_self, zero_add]
      positivity
    rw [show Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) by ext k; simp; omega,
      Finset.sum_insert (by simp)]
    have hr1 : 2 * ‖r 1‖ ^ 2 ≤ (1 / α) * (2 * σr ^ 2 * α * ‖x 1‖ ^ 2) := by
      have h1 := hAlg.noise.norm_sq_r_le (k := 1) le_rfl
      rw [Nat.sub_self, hAlg.x_zero, sub_zero] at h1
      linarith [show (1 / α) * (2 * σr ^ 2 * α * ‖x 1‖ ^ 2) = 2 * (σr ^ 2 * ‖x 1‖ ^ 2) by
        field_simp [hα_pos.ne']]
    have hr_tail : ∑ k ∈ Finset.Icc 2 T, 2 * ‖r k‖ ^ 2 ≤ (1 / α) * (pot 0 - pot T) := by
      have hstep : ∀ k ∈ Finset.Icc 2 T,
          2 * ‖r k‖ ^ 2 ≤ (1 / α) * (pot (k - 1 - 1) - pot (k - 1)) := fun k hk ↦ by
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        have hnr := hAlg.noise.norm_sq_r_le hk1; have hσr0 := hAlg.noise.nonneg_r
        have hσr_le : 2 * σr ^ 2 ≤ 1 / (4 * α ^ 2) := by
          have h2σr : 2 * σr ≤ (5 * α)⁻¹ := by
            simpa [div_eq_mul_inv, mul_comm] using (by nlinarith : 2 * σr ≤ α⁻¹ / 5)
          have hsq := pow_le_pow_left₀ (by positivity) h2σr 2
          have hdiv : (5 * α)⁻¹ ^ 2 / 2 ≤ 1 / (4 * α ^ 2) := by
            rw [show (5 * α)⁻¹ ^ 2 / 2 = 1 / (50 * α ^ 2) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [sq_pos_of_pos hα_pos]
          linarith [show 2 * σr ^ 2 = (2 * σr) ^ 2 / 2 by ring]
        have hBdx : α⁻¹ * ‖x k - x (k - 1)‖ ^ 2 ≤ wNorm (matB α β ρ P) (x k - x (k - 1)) := by
          rw [← hBmin]; exact minEigenvalue_mul_norm_sq_le_wNorm hB.isHermitian _
        have hdx_k : wNorm (matB α β ρ P) (x k - x (k - 1)) ≤
            4 * (pot (k - 1 - 1) - pot (k - 1)) := by
          have hs := hdx_pot (k - 1) (by have := (Finset.mem_Icc.mp hk).1; omega)
          rwa [Nat.sub_add_cancel hk1] at hs
        have h2σr_dx := mul_le_mul_of_nonneg_right hσr_le (sq_nonneg ‖x k - x (k - 1)‖)
        have h14 := mul_le_mul_of_nonneg_left (hBdx.trans hdx_k) (by positivity : 0 ≤ 1 / (4 * α))
        linarith only [hnr, h2σr_dx, h14,
          show (1 / (4 * α)) * (α⁻¹ * ‖x k - x (k - 1)‖ ^ 2) =
            1 / (4 * α ^ 2) * ‖x k - x (k - 1)‖ ^ 2 by field_simp [hα_pos.ne'],
          show (1 / (4 * α)) * (4 * (pot (k - 1 - 1) - pot (k - 1))) =
            (1 / α) * (pot (k - 1 - 1) - pot (k - 1)) by field_simp [hα_pos.ne']]
      have hshift : ∑ k ∈ Finset.Icc 2 T, (1 / α) * (pot (k - 1 - 1) - pot (k - 1)) =
          (1 / α) * ∑ j ∈ Finset.Icc 1 (T - 1), (pot (j - 1) - pot j) := by
        rw [Finset.mul_sum]; refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by simp) fun _ _ ↦ rfl
      have hsub_le : ∑ j ∈ Finset.Icc 1 (T - 1), (pot (j - 1) - pot j) ≤
          ∑ j ∈ Finset.Icc 1 T, (pot (j - 1) - pot j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun j hj _ ↦ sub_nonneg.mpr (hpot_dec j (Finset.mem_Icc.mp hj).1)
      exact (Finset.sum_le_sum hstep).trans_eq hshift |>.trans
        ((potential_telescoping pot T ▸ mul_le_mul_of_nonneg_left hsub_le (by positivity)))
    linarith
  have hsum1 : ∑ k ∈ Finset.Icc 1 T, (N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 ≤
      (8 / α) * (pot 0 - pot T) + ∑ k ∈ Finset.Icc 1 T, 2 * ‖r k‖ ^ 2 :=
    (Finset.sum_le_sum fun k hk ↦ hgrad_k k (Finset.mem_Icc.mp hk).1).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, potential_telescoping pot T])
  let X := pot 0 - optVal f + 2 * σr ^ 2 * α * ‖x 1‖ ^ 2
  have hT_le : pot 0 - pot T ≤ X := by
    linarith [hpot_ge T, (by positivity : 0 ≤ 2 * σr ^ 2 * α * ‖x 1‖ ^ 2)]
  have h8 := mul_le_mul_of_nonneg_left hT_le (by positivity : 0 ≤ 8 / α)
  have h1 := mul_le_mul_of_nonneg_left (by linarith [hpot_ge T] :
    pot 0 - pot T + 2 * σr ^ 2 * α * ‖x 1‖ ^ 2 ≤ X) (by positivity : 0 ≤ 1 / α)
  change _ ≤ (9 / α) * X
  linarith only [hsum1, hsum_r, h8, h1, show (8 / α) * X + (1 / α) * X = (9 / α) * X by ring]

private lemma sum_rho_wNorm_le {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsLocalSmooth M f g]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {α β ρ η σe σr c : ℝ} (hc_pos : 0 < c) (hρ_pos : 0 < ρ)
    (hη : |η| < 1 / 2) (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 (maxSmoothConst M) ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, ρ * wNorm P (x k) ≤
      (8 + (36 + 72 / c) / (2 + max η 0)) *
        (potentialSeq f hP.isHermitian hN hB.isHermitian (maxSmoothConst M) ρ η σe σr c x dvar 0 -
          potentialSeq f hP.isHermitian hN hB.isHermitian (maxSmoothConst M) ρ η σe σr c
            x dvar T) := by
  have hMbar := maxSmoothConst_pos (@IsLocalSmooth.pos N d M f g _)
  have hfg := hasLipschitzGrad_stackedObj M f g
  have hd0 := congrArg (Matrix.kronIdMap P) hAlg.d_zero_eq
  let pot := potentialSeq f hP.isHermitian hN hB.isHermitian (maxSmoothConst M) ρ η σe σr c x dvar
  have hd1_inv : ∀ u : AgentVec N d,
      coeffD1 (maxSmoothConst M) ρ η σe σr * wNorm (matB α β ρ P)⁻¹ u ≤
        (6 / (5 * c)) * wNorm (matB α β ρ P) u := fun u ↦ by
    have hw := wNorm_nonneg hBrange u
    rw [wNorm_sub_matrix, wNorm_sub_matrix, wNorm_smul_matrix, wNorm_smul_matrix,
      wNorm_smul_matrix, wNorm_one] at hw
    have hμe := coeffMuE_nonneg_of_abs_lt hη σe; have hσr := hAlg.noise.nonneg_r
    have hmid : 0 ≤ ((1 + 2 * c) / 2 *
        (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ)) * ‖u‖ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      (5 * coeffD1 (maxSmoothConst M) ρ η σe σr * c / 12) * wNorm (matB α β ρ P)⁻¹ u ≤
        (1 / 2) * wNorm (matB α β ρ P) u) (by positivity : 0 ≤ 12 / (5 * c))
    linarith [show 12 / (5 * c) * ((5 * coeffD1 (maxSmoothConst M) ρ η σe σr * c / 12) *
          wNorm (matB α β ρ P)⁻¹ u) =
        coeffD1 (maxSmoothConst M) ρ η σe σr * wNorm (matB α β ρ P)⁻¹ u by field_simp [hc_pos.ne'],
      show 12 / (5 * c) * ((1 / 2 : ℝ) * wNorm (matB α β ρ P) u) =
        (6 / (5 * c)) * wNorm (matB α β ρ P) u by field_simp [hc_pos.ne']; ring]
  have hlamP := Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
    (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have h2m_pos : 0 < 2 + max η 0 := by linarith [le_max_right η 0]
  have hκ_bnd : condKappa hP.isHermitian hN hB.isHermitian ρ ≤ c / (6 * (2 + max η 0)) := by
    have hdeq : coeffD2 hP.isHermitian hN η /
          Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) =
        1 / (6 * (2 + max η 0)) := by rw [coeffD2_def]; field_simp [hlamP.ne', h2m_pos.ne']
    exact hκ.trans_eq (by rw [mul_div_assoc, hdeq]; ring)
  have hP_k : ∀ k : ℕ, 1 ≤ k →
      ρ * wNorm P (x k) ≤ (8 + (36 + 72 / c) / (2 + max η 0)) * (pot (k - 1) - pot k) :=
    fun k hk ↦ by
      have htri : wNorm P (x k) ≤ 2 * wNorm P (x (k + 1)) + 2 * wNorm P (x (k + 1) - x k) := by
        conv_lhs => rw [show x k = x (k + 1) - (x (k + 1) - x k) by abel]
        exact wNorm_sub_le_two_mul hP.posSemidef _ _
      have hρ_tri := mul_le_mul_of_nonneg_left htri hρ_pos.le
      obtain ⟨hwB_dx, hwP_dx, hwB_w⟩ := pot_step_bounds hN hP hPmax.le hfg hG hB hρ_pos hη hc_pos
        hκ hBrange hAlg.iter hAlg.noise hd0 hk
      have hlem1 := (repaired_lemma1 hN hP hPmax.le hfg.lipschitz hG hB hρ_pos
        hAlg.iter hAlg.noise hd0 hk).2
      have hdxp_tri : wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) ≤
          2 * wNorm (matB α β ρ P)⁻¹ (x (k + 1) - x k) +
            2 * wNorm (matB α β ρ P)⁻¹ (wSeq x k) := by
        rw [show x k - x (k - 1) = (x (k + 1) - x k) - wSeq x k by rw [wSeq_def]; abel]
        exact wNorm_sub_le_two_mul hB.inv.posSemidef _ _
      have hd1_dxp : coeffD1 (maxSmoothConst M) ρ η σe σr *
            wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) ≤
          (12 / (5 * c)) * wNorm (matB α β ρ P) (x (k + 1) - x k) +
            (12 / (5 * c)) * wNorm (matB α β ρ P) (wSeq x k) := by
        have h1 := mul_le_mul_of_nonneg_left hdxp_tri (coeffD1_nonneg (maxSmoothConst M) ρ η σe σr)
        have h2 := mul_le_mul_of_nonneg_left (hd1_inv (x (k + 1) - x k)) zero_le_two
        have h3 := mul_le_mul_of_nonneg_left (hd1_inv (wSeq x k)) zero_le_two
        linarith only [h1, h2, h3,
          show 2 * (6 / (5 * c) * wNorm (matB α β ρ P) (x (k + 1) - x k)) =
            (12 / (5 * c)) * wNorm (matB α β ρ P) (x (k + 1) - x k) by ring,
          show 2 * (6 / (5 * c) * wNorm (matB α β ρ P) (wSeq x k)) =
            (12 / (5 * c)) * wNorm (matB α β ρ P) (wSeq x k) by ring,
          show coeffD1 (maxSmoothConst M) ρ η σe σr *
              (2 * wNorm (matB α β ρ P)⁻¹ (x (k + 1) - x k) +
                2 * wNorm (matB α β ρ P)⁻¹ (wSeq x k)) =
            2 * (coeffD1 (maxSmoothConst M) ρ η σe σr *
                wNorm (matB α β ρ P)⁻¹ (x (k + 1) - x k)) +
              2 * (coeffD1 (maxSmoothConst M) ρ η σe σr *
                wNorm (matB α β ρ P)⁻¹ (wSeq x k)) by ring]
      have h10κ : 2 * (ρ * wNorm P (x (k + 1))) ≤ (10 * (c / (6 * (2 + max η 0)))) *
          ((12 / (5 * c)) * wNorm (matB α β ρ P) (x (k + 1) - x k) +
            (1 + 12 / (5 * c)) * wNorm (matB α β ρ P) (wSeq x k)) := by
        have h4 := mul_le_mul
          (by linarith only [hκ_bnd] : 2 * (5 * condKappa hP.isHermitian hN hB.isHermitian ρ) ≤
            10 * (c / (6 * (2 + max η 0))))
          (by linarith only [hd1_dxp] : coeffD1 (maxSmoothConst M) ρ η σe σr *
              wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) + wNorm (matB α β ρ P) (wSeq x k) ≤
            (12 / (5 * c)) * wNorm (matB α β ρ P) (x (k + 1) - x k) +
              (1 + 12 / (5 * c)) * wNorm (matB α β ρ P) (wSeq x k))
          (add_nonneg (mul_nonneg (coeffD1_nonneg _ _ _ _ _) (wNorm_nonneg hB.inv.posSemidef _))
            (wNorm_nonneg hB.posSemidef _)) (by positivity)
        linarith only [hlem1, h4]
      have hc_prod1 : 10 * (c / (6 * (2 + max η 0))) * (12 / (5 * c)) = 4 / (2 + max η 0) := by
        field_simp [hc_pos.ne', h2m_pos.ne']; ring
      have hc_prod2 : 10 * (c / (6 * (2 + max η 0))) * (1 + 12 / (5 * c)) * (12 / c) =
          (20 + 48 / c) / (2 + max η 0) := by field_simp [hc_pos.ne', h2m_pos.ne']; ring
      have hterm_a : 10 * (c / (6 * (2 + max η 0))) * ((12 / (5 * c)) *
          wNorm (matB α β ρ P) (x (k + 1) - x k)) ≤
          (4 / (2 + max η 0)) * (4 * (pot (k - 1) - pot k)) := by
        rw [← mul_assoc, hc_prod1]; exact mul_le_mul_of_nonneg_left hwB_dx (by positivity)
      have hterm_b : 10 * (c / (6 * (2 + max η 0))) * ((1 + 12 / (5 * c)) *
          wNorm (matB α β ρ P) (wSeq x k)) ≤
          ((20 + 48 / c) / (2 + max η 0)) * (pot (k - 1) - pot k) := by
        have hmul := mul_le_mul_of_nonneg_left hwB_w
          (by positivity : 0 ≤ 10 * (c / (6 * (2 + max η 0))) * (1 + 12 / (5 * c)))
        rw [← hc_prod2]; simpa only [mul_assoc] using hmul
      have hpot_diff_nn : 0 ≤ pot (k - 1) - pot k := by
        have hpw : 0 ≤ ρ * wNorm P (x (k + 1) - x k) :=
          mul_nonneg hρ_pos.le (wNorm_nonneg hP.posSemidef _)
        linarith only [hpw, hwP_dx]
      have h48_mul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by linarith [div_le_div_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 72) hc_pos.le] :
          36 + 48 / c ≤ 36 + 72 / c) h2m_pos.le) hpot_diff_nn
      have hid_sum : 4 / (2 + max η 0) * (4 * (pot (k - 1) - pot k)) +
            (20 + 48 / c) / (2 + max η 0) * (pot (k - 1) - pot k) =
          ((36 + 48 / c) / (2 + max η 0)) * (pot (k - 1) - pot k) := by
        field_simp [hc_pos.ne', h2m_pos.ne']; ring
      have hexp : 10 * (c / (6 * (2 + max η 0))) *
            ((12 / (5 * c)) * wNorm (matB α β ρ P) (x (k + 1) - x k) +
              (1 + 12 / (5 * c)) * wNorm (matB α β ρ P) (wSeq x k)) =
          10 * (c / (6 * (2 + max η 0))) * ((12 / (5 * c)) *
              wNorm (matB α β ρ P) (x (k + 1) - x k)) +
            10 * (c / (6 * (2 + max η 0))) * ((1 + 12 / (5 * c)) *
              wNorm (matB α β ρ P) (wSeq x k)) := by ring
      have h2P_le : 2 * (ρ * wNorm P (x (k + 1))) ≤
          ((36 + 72 / c) / (2 + max η 0)) * (pot (k - 1) - pot k) := by
        linarith only [h10κ, hexp, hterm_a, hterm_b, hid_sum, h48_mul]
      linarith only [hρ_tri, hwP_dx, h2P_le,
        show ρ * (2 * wNorm P (x (k + 1)) + 2 * wNorm P (x (k + 1) - x k)) =
          2 * (ρ * wNorm P (x (k + 1))) + 2 * (ρ * wNorm P (x (k + 1) - x k)) by ring,
        show (8 + (36 + 72 / c) / (2 + max η 0)) * (pot (k - 1) - pot k) =
          8 * (pot (k - 1) - pot k) + ((36 + 72 / c) / (2 + max η 0)) * (pot (k - 1) - pot k) by
          ring]
  calc _ ≤ ∑ k ∈ Finset.Icc 1 T, (8 + (36 + 72 / c) / (2 + max η 0)) * (pot (k - 1) - pot k) :=
          Finset.sum_le_sum fun k hk ↦ hP_k k (Finset.mem_Icc.mp hk).1
    _ = _ := by rw [← Finset.mul_sum, potential_telescoping pot T]

/-- **Repaired Theorem 1**: `O(1 / T)` sublinear convergence rate of RPP under the repaired
parameter choices and spectral privacy-noise threshold. -/
theorem repaired_theorem1 {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsLocalSmooth M f g] [IsLowerBoundedObj f]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    {α β ρ η σe σr c : ℝ} (hη : |η| < 1 / 2)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) *
      Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) /
      (216 * (2 + max η 0)))
    (hc : 20 / (3 * coeffD2 hP.isHermitian hN η ^ 2) ≤ c)
    (hρ : repairedRhoMin (maxSmoothConst M) (coeffD2 hP.isHermitian hN η) η σe σr c ≤ ρ)
    (hα : α = (repairedTheta (coeffD2 hP.isHermitian hN η) c * ρ)⁻¹) (hβ : β = α / 2)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r)
    {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T,
        ((N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 + ρ * wNorm P (x k)) ≤
      repairedC1 f g (maxSmoothConst M) (x 1) * repairedC2 α η c / (T : ℝ) := by
  have hMbar := maxSmoothConst_pos (@IsLocalSmooth.pos N d M f g _)
  have hfg := hasLipschitzGrad_stackedObj M f g
  have hσr0 := hAlg.noise.nonneg_r
  obtain ⟨hc960, _⟩ := repaired_c_ge hN hP hPmax hc; have hc_pos : 0 < c := by linarith
  obtain ⟨hρ_pos, hα_pos, hβ_pos, hρ_le⟩ :=
    repaired_step_params_pos hN hP hPmax hMbar hσr0 hη hσe hc hρ hα hβ
  have hG := repaired_posDef_matG hN hP hPmax hMbar hσr0 hη hσe hc hρ hα hβ
  have hB := repaired_posDef_matB hN hP hPmax hMbar hσr0 hη hσe hc hρ hα hβ
  have hκ := repaired_condKappa_le hN hP hPmax hMbar hσr0 hη hσe hc hρ hα hβ hB
  have hBrange := repaired_brange_posSemidef hN hP hPmax hMbar hσr0 hη hσe hc hρ hα hβ
  have hBmin : hB.isHermitian.minEigenvalue = α⁻¹ := by
    have hB' : (matB α (α / 2) ρ P).PosDef := by simpa only [hβ] using hB
    have hm := minEigenvalue_matB_half hP.posSemidef hP.mulVec_one hPmax hα_pos hρ_le hB'
    subst hβ; exact hm
  have hα_inv_ge := alpha_inv_ge_of_brange hP hPmax hα_pos hB hβ hBrange
  have h5d1_nn : 0 ≤ (5 * coeffD1 (maxSmoothConst M) ρ η σe σr * c / 6) * α := by
    have := coeffD1_nonneg (maxSmoothConst M) ρ η σe σr; positivity
  have hμe_nn := coeffMuE_nonneg_of_abs_lt hη σe
  have h12c_Mbar : (1 + 2 * c) * maxSmoothConst M ≤ α⁻¹ := by
    nlinarith [mul_nonneg hμe_nn hρ_pos.le]
  have h2σr : (1 + 2 * c) * (2 * σr) ≤ α⁻¹ := by nlinarith [mul_nonneg hμe_nn hρ_pos.le]
  have hsum_grad := sum_avg_grad_sq_le (f := f) hN hP hPmax hα_pos hc_pos hρ_pos hη hG hB hBmin
    h2σr (by linarith) hκ hBrange hAlg T
  have hsum_P := sum_rho_wNorm_le (f := f) hN hP hPmax hc_pos hρ_pos hη hG hB hκ hBrange hAlg T
  have hpot_ge := repaired_lemma4_ge_optVal (f := f) hN hP hPmax.le hfg hG hB hρ_pos hη hc_pos hκ
    hBrange hAlg
  have hpot0_init :
      potentialSeq f hP.isHermitian hN hB.isHermitian (maxSmoothConst M) ρ η σe σr c x dvar 0 -
          optVal f + 2 * σr ^ 2 * α * ‖x 1‖ ^ 2 ≤
        repairedC1 f g (maxSmoothConst M) (x 1) := by
    have h0 := repaired_lemma4_init_norm_sq (f := f) hN hP hMbar hG hB hρ_pos hη hc_pos hκ hBrange
      hAlg
    have hx1_norm : ‖x 1‖ ^ 2 ≤ α ^ 2 * ‖stackedGrad g 0‖ ^ 2 := by
      have hGmax := largestEigenvalue_matG_le_alpha (α := α) hP hβ_pos.le
      have hnn : 0 ≤ Matrix.largestEigenvalue (isHermitian_matG α β hP.isHermitian) := by
        rw [largestEigenvalue_eq_maxEigenvalue]
        exact (hG.posSemidef.eigenvalues_nonneg 0).trans
          ((isHermitian_matG α β hP.isHermitian).eigenvalues_le_maxEigenvalue 0)
      have h1 := norm_sq_kronIdMap_le_largestEigenvalue_sq_mul_norm_sq hG.posSemidef
        (stackedGrad g 0)
      have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hGmax 2)
        (sq_nonneg ‖stackedGrad g 0‖)
      rw [hAlg.x_one, norm_neg]; exact h1.trans h2
    have h2σα : 2 * σr * α ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right (by nlinarith : 2 * σr ≤ α⁻¹) hα_pos.le
      rwa [inv_mul_cancel₀ hα_pos.ne'] at h2
    have hcoef : 2 * σr ^ 2 * α ^ 3 ≤ 1 / maxSmoothConst M := by
      have hsq : (2 * σr * α) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2σα
      have hα_mul : α * maxSmoothConst M ≤ 1 := by
        have h1 : α * ((1 + 2 * c) * maxSmoothConst M) ≤ α * α⁻¹ :=
          mul_le_mul_of_nonneg_left h12c_Mbar hα_pos.le
        rw [mul_inv_cancel₀ hα_pos.ne'] at h1
        nlinarith [mul_pos hα_pos hMbar]
      have hα_le : α ≤ 1 / maxSmoothConst M := (le_div_iff₀ hMbar).mpr hα_mul
      have h1 : 2 * σr ^ 2 * α ^ 3 = ((1 / 2 : ℝ) * (2 * σr * α) ^ 2) * α := by ring
      have h2 : ((1 / 2 : ℝ) * (2 * σr * α) ^ 2) * α ≤
          ((1 / 2 : ℝ) * 1) * (1 / maxSmoothConst M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hα_le hα_pos.le (by norm_num)
      have h3 : ((1 / 2 : ℝ) * 1) * (1 / maxSmoothConst M) ≤ 1 / maxSmoothConst M := by
        have : 0 ≤ 1 / maxSmoothConst M := div_nonneg zero_le_one hMbar.le; linarith only [this]
      linarith only [h1, h2, h3]
    have hE1_bnd : 2 * σr ^ 2 * α * ‖x 1‖ ^ 2 ≤ (1 / maxSmoothConst M) * ‖stackedGrad g 0‖ ^ 2 :=
      calc 2 * σr ^ 2 * α * ‖x 1‖ ^ 2
        _ ≤ 2 * σr ^ 2 * α * (α ^ 2 * ‖stackedGrad g 0‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hx1_norm (by positivity)
        _ = (2 * σr ^ 2 * α ^ 3) * ‖stackedGrad g 0‖ ^ 2 := by ring
        _ ≤ (1 / maxSmoothConst M) * ‖stackedGrad g 0‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have hR_ge : maxSmoothConst M ≤ maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ := by
      linarith [mul_nonneg hμe_nn hρ_pos.le]
    have hlem4_num : (2 + c) * maxSmoothConst M ≤
        1 * ((1 + 2 * c) * (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ)) := by
      have h2c : (2 + c : ℝ) ≤ 1 + 2 * c := by linarith only [hc960]
      exact (mul_le_mul_of_nonneg_right h2c hMbar.le).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hR_ge (by linarith only [hc_pos]))
    have hlem4_coef : (2 + c) / ((1 + 2 * c) *
        (maxSmoothConst M + 2 * σr + 2 * coeffMuE η σe * ρ)) ≤ 1 / maxSmoothConst M :=
      (div_le_div_iff₀ (by positivity) hMbar).mpr hlem4_num
    have hlem4_bnd := mul_le_mul_of_nonneg_right hlem4_coef (sq_nonneg ‖stackedGrad g 0‖)
    rw [repairedC1_def]
    linarith only [h0, hE1_bnd, hlem4_bnd, show 1 / maxSmoothConst M * ‖stackedGrad g 0‖ ^ 2 +
        1 / maxSmoothConst M * ‖stackedGrad g 0‖ ^ 2 =
      2 / maxSmoothConst M * ‖stackedGrad g 0‖ ^ 2 by ring]
  have h2m_pos : 0 < 2 + max η 0 := by linarith [le_max_right η 0]
  have hC2_nn : 0 ≤ repairedC2 α η c := by rw [repairedC2_def]; positivity
  have hP_le2 : ∑ k ∈ Finset.Icc 1 T, ρ * wNorm P (x k) ≤
      (8 + (36 + 72 / c) / (2 + max η 0)) *
        (potentialSeq f hP.isHermitian hN hB.isHermitian (maxSmoothConst M) ρ η σe σr c
          x dvar 0 - optVal f + 2 * σr ^ 2 * α * ‖x 1‖ ^ 2) :=
    hsum_P.trans (mul_le_mul_of_nonneg_left (by
      linarith only [hpot_ge T, (by positivity : 0 ≤ 2 * σr ^ 2 * α * ‖x 1‖ ^ 2)]) (by positivity))
  have hsum_all : ∑ k ∈ Finset.Icc 1 T,
        ((N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 + ρ * wNorm P (x k)) ≤
      repairedC1 f g (maxSmoothConst M) (x 1) * repairedC2 α η c := by
    rw [Finset.sum_add_distrib]
    have hadd := add_le_add hsum_grad hP_le2
    rw [← add_mul, ← add_assoc, ← repairedC2_def] at hadd
    exact hadd.trans ((mul_le_mul_of_nonneg_left hpot0_init hC2_nn).trans_eq (mul_comm _ _))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr hT_pos.le)).trans_eq
    (by rw [div_eq_inv_mul, mul_comm])

end RepairedTheorem1

end Papers.arxiv_2602_22670
