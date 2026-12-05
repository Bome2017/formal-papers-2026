module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Caraballo, Macarena Gómez-Mármol,
   Ignacio Roldán, "A Stochastic Model of Intracellular Calcium Concentrations",
   arXiv:2609.13213 (v1), https://arxiv.org/abs/2609.13213. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13213.SingleCellWellPosedness

/-!
# Coupled Two-Cell 6D Strong Existence and Pathwise Uniqueness (`\label{EU6D}`, `\eqref{lineal6d}`)

This file formalizes Theorem 4.2 (`\label{EU6D}`, `main.tex:826-849`) and Remark 4.3 on linear
coupled noise (`main.tex:851-856`):
1. Strong existence & pathwise uniqueness in $\mathcal{R} \times \mathcal{R}$ for the 4-Wiener
   6D coupled stochastic ICC model `\eqref{S6d}` on $[0, T]$ and $[0, \infty)$.
2. Exact growth bound $K = \max\{\sigma_1^2 + \frac{3}{2}\varepsilon \sigma_3^2 +
   6\varepsilon \sigma_5^2,\; \sigma_2^2 + \frac{3}{2}\varepsilon \sigma_4^2\}$ for the linear
   coupled noise coefficients $G_1, \dots, G_4$ (`\eqref{lineal6d}`).
3. Strong existence & pathwise uniqueness in $\mathcal{R} \times \mathcal{R}$ for the 4-Wiener
   linear coupled specialization and the 2-Wiener shared-noise coupled model `\eqref{lineal6d}`.
-/

namespace Papers.arxiv_2609_13213

open MeasureTheory ProbabilityTheory TauCeti Filter Set Finset Matrix Topology
open scoped NNReal ENNReal InnerProductSpace

@[expose] public section

noncomputable section

/-! ### 1. Clamped 6D Auxiliary Drift and Domain Retraction Estimates -/

private lemma norm_sq_fin6 (U : EuclideanSpace ℝ (Fin 6)) :
    ‖U‖ ^ 2 = (U.ofLp 0) ^ 2 + (U.ofLp 1) ^ 2 + (U.ofLp 2) ^ 2 +
      (U.ofLp 3) ^ 2 + (U.ofLp 4) ^ 2 + (U.ofLp 5) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]

private lemma inner_fin6 (U V : EuclideanSpace ℝ (Fin 6)) :
    ⟪U, V⟫_ℝ = U.ofLp 0 * V.ofLp 0 + U.ofLp 1 * V.ofLp 1 + U.ofLp 2 * V.ofLp 2 +
      U.ofLp 3 * V.ofLp 3 + U.ofLp 4 * V.ofLp 4 + U.ofLp 5 * V.ofLp 5 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_six]
  ring

private lemma norm_coupledICCDomainProj_le (Ξ : EuclideanSpace ℝ (Fin 6)) :
    ‖coupledICCDomainProj Ξ‖ ≤ ‖Ξ‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg Ξ)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_fin6, norm_sq_fin6]
  simp only [coupledICCDomainProj_apply_zero, coupledICCDomainProj_apply_one,
    coupledICCDomainProj_apply_two, coupledICCDomainProj_apply_three,
    coupledICCDomainProj_apply_four, coupledICCDomainProj_apply_five]
  linarith [max_zero_sq_le (Ξ.ofLp 2), max_zero_sq_le (Ξ.ofLp 5)]

private lemma norm_coupledICCDomainProj_sub_le (U V : EuclideanSpace ℝ (Fin 6)) :
    ‖coupledICCDomainProj U - coupledICCDomainProj V‖ ≤ ‖U - V‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (U - V))]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_fin6, norm_sq_fin6]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, coupledICCDomainProj_apply_zero,
    coupledICCDomainProj_apply_one, coupledICCDomainProj_apply_two,
    coupledICCDomainProj_apply_three, coupledICCDomainProj_apply_four,
    coupledICCDomainProj_apply_five]
  have hsq2 : (max (U.ofLp 2) 0 - max (V.ofLp 2) 0) ^ 2 ≤ (U.ofLp 2 - V.ofLp 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (U.ofLp 2 - V.ofLp 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_zero_sub_le (U.ofLp 2) (V.ofLp 2)) 2
  have hsq5 : (max (U.ofLp 5) 0 - max (V.ofLp 5) 0) ^ 2 ≤ (U.ofLp 5 - V.ofLp 5) ^ 2 := by
    rw [← sq_abs, ← sq_abs (U.ofLp 5 - V.ofLp 5)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_zero_sub_le (U.ofLp 5) (V.ofLp 5)) 2
  linarith

private def CoupledICCParams.clampedDrift (p : CoupledICCParams)
    (Ξ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![
    p.τ * (p.b₀ * Ξ.ofLp 1 + p.b₁ * Ξ.ofLp 0 - (Ξ.ofLp 0) ^ 3 -
      hillFeedback p.μ p.z₀ (max (Ξ.ofLp 2) 0)),
    p.τ * p.ε * p.k₁ * (p.a₀ * Ξ.ofLp 0 + p.a₁ * Ξ.ofLp 1 + p.a₂ +
      p.c * (Ξ.ofLp 0 - Ξ.ofLp 3)),
    p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 0) -
      (Ξ.ofLp 2 - p.zb) / p.τz),
    p.τ * (p.b₀ * Ξ.ofLp 4 + p.b₁ * Ξ.ofLp 3 - (Ξ.ofLp 3) ^ 3 -
      hillFeedback p.μ p.z₀ (max (Ξ.ofLp 5) 0)),
    p.τ * p.ε * p.k₂ * (p.a₀ * Ξ.ofLp 3 + p.a₁ * Ξ.ofLp 4 + p.a₂ +
      p.c * (Ξ.ofLp 3 - Ξ.ofLp 0)),
    p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 3) -
      (Ξ.ofLp 5 - p.zb) / p.τz)
  ]

private lemma CoupledICCParams.clampedDrift_eq_drift {p : CoupledICCParams}
    {Ξ : EuclideanSpace ℝ (Fin 6)} (hΞ : Ξ ∈ coupledICCDomain) :
    p.clampedDrift Ξ = p.drift Ξ := by
  rw [mem_coupledICCDomain_iff] at hΞ
  ext i
  fin_cases i <;> simp [CoupledICCParams.clampedDrift, max_eq_left hΞ.1, max_eq_left hΞ.2]

private lemma CoupledICCParams.continuous_clampedDrift (p : CoupledICCParams) :
    Continuous p.clampedDrift := by
  refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · have hc_hill : Continuous (fun Ξ : EuclideanSpace ℝ (Fin 6) ↦
        hillFeedback p.μ p.z₀ (max (Ξ.ofLp 2) 0)) := by
      simp only [hillFeedback_apply]
      exact (continuous_const.mul (((EuclideanSpace.proj 2).continuous).max continuous_const)).div
        ((((EuclideanSpace.proj 2).continuous).max continuous_const).add continuous_const)
        fun Ξ ↦ by linarith [le_max_right (Ξ.ofLp 2) 0, p.hz₀]
    exact continuous_const.mul
      ((((continuous_const.mul (EuclideanSpace.proj 1).continuous).add
        (continuous_const.mul (EuclideanSpace.proj 0).continuous)).sub
          (((EuclideanSpace.proj 0).continuous).pow 3)).sub hc_hill)
  · exact continuous_const.mul
      ((((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
        (continuous_const.mul (EuclideanSpace.proj 1).continuous)).add continuous_const).add
          (continuous_const.mul
            ((EuclideanSpace.proj 0).continuous.sub (EuclideanSpace.proj 3).continuous)))
  · exact continuous_const.mul
      (((continuous_sigmoidActivation p.lam p.ρ p.xon).comp
        (EuclideanSpace.proj 0).continuous).sub
          ((((EuclideanSpace.proj 2).continuous).sub continuous_const).div_const p.τz))
  · have hc_hill : Continuous (fun Ξ : EuclideanSpace ℝ (Fin 6) ↦
        hillFeedback p.μ p.z₀ (max (Ξ.ofLp 5) 0)) := by
      simp only [hillFeedback_apply]
      exact (continuous_const.mul (((EuclideanSpace.proj 5).continuous).max continuous_const)).div
        ((((EuclideanSpace.proj 5).continuous).max continuous_const).add continuous_const)
        fun Ξ ↦ by linarith [le_max_right (Ξ.ofLp 5) 0, p.hz₀]
    exact continuous_const.mul
      ((((continuous_const.mul (EuclideanSpace.proj 4).continuous).add
        (continuous_const.mul (EuclideanSpace.proj 3).continuous)).sub
          (((EuclideanSpace.proj 3).continuous).pow 3)).sub hc_hill)
  · exact continuous_const.mul
      ((((continuous_const.mul (EuclideanSpace.proj 3).continuous).add
        (continuous_const.mul (EuclideanSpace.proj 4).continuous)).add continuous_const).add
          (continuous_const.mul
            ((EuclideanSpace.proj 3).continuous.sub (EuclideanSpace.proj 0).continuous)))
  · exact continuous_const.mul
      (((continuous_sigmoidActivation p.lam p.ρ p.xon).comp
        (EuclideanSpace.proj 3).continuous).sub
          ((((EuclideanSpace.proj 5).continuous).sub continuous_const).div_const p.τz))

private lemma CoupledICCParams.clampedDrift_localLipschitz (p : CoupledICCParams) (n : ℕ) :
    ∃ L_f : ℝ, 0 ≤ L_f ∧ ∀ U V : EuclideanSpace ℝ (Fin 6),
      ‖U‖ ≤ n → ‖V‖ ≤ n → ‖p.clampedDrift U - p.clampedDrift V‖ ^ 2 ≤ L_f ^ 2 * ‖U - V‖ ^ 2 := by
  have := p.hτ; have := p.hb₁; have := p.hz₀; have := p.hε
  have := p.hk₁; have := p.hk₂; have := p.ha₀; have := p.ha₂
  have := p.hlam; have := p.hρ; have := p.hzb; have := p.hτz; have := p.hμ
  let L₀ : ℝ := p.τ * (|p.b₀| + p.b₁ + 3 * (n : ℝ) ^ 2 + p.μ / p.z₀)
  let L₁ : ℝ := p.τ * p.ε * max p.k₁ p.k₂ * (p.a₀ + |p.a₁| + 2 * |p.c|)
  let L₂ : ℝ := p.τ * p.ε * (p.lam * p.ρ / 4 + 1 / p.τz)
  let L_f : ℝ := Real.sqrt (2 * (L₀ ^ 2 + L₁ ^ 2 + L₂ ^ 2))
  refine ⟨L_f, Real.sqrt_nonneg _, fun U V hU hV ↦ ?_⟩
  have hcoord_le (W : EuclideanSpace ℝ (Fin 6)) (j : Fin 6) : |W.ofLp j| ≤ ‖W‖ := by
    have hsq : (W.ofLp j) ^ 2 ≤ ‖W‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun i : Fin 6 ↦ ‖W.ofLp i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg W)]
    exact Real.sqrt_le_sqrt hsq
  have hcub (j : Fin 6) : |(U.ofLp j) ^ 3 - (V.ofLp j) ^ 3| ≤
      3 * (n : ℝ) ^ 2 * ‖U - V‖ := by
    have ha : |U.ofLp j| ≤ n := (hcoord_le U j).trans hU
    have hb : |V.ofLp j| ≤ n := (hcoord_le V j).trans hV
    have hsub : |U.ofLp j - V.ofLp j| ≤ ‖U - V‖ := hcoord_le (U - V) j
    rw [show (U.ofLp j) ^ 3 - (V.ofLp j) ^ 3 =
      ((U.ofLp j) ^ 2 + U.ofLp j * V.ofLp j + (V.ofLp j) ^ 2) * (U.ofLp j - V.ofLp j) by ring,
      abs_mul]
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsub (by positivity))
    have h1 : (U.ofLp j) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h2 : (V.ofLp j) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h3 : |U.ofLp j * V.ofLp j| ≤ (n : ℝ) ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
    linarith [abs_add_three ((U.ofLp j) ^ 2) (U.ofLp j * V.ofLp j) ((V.ofLp j) ^ 2),
      abs_of_nonneg (sq_nonneg (U.ofLp j)), abs_of_nonneg (sq_nonneg (V.ofLp j))]
  have hd_fast (jx jy jz : Fin 6) :
      |p.τ * (p.b₀ * U.ofLp jy + p.b₁ * U.ofLp jx - (U.ofLp jx) ^ 3 -
          hillFeedback p.μ p.z₀ (max (U.ofLp jz) 0)) -
        p.τ * (p.b₀ * V.ofLp jy + p.b₁ * V.ofLp jx - (V.ofLp jx) ^ 3 -
          hillFeedback p.μ p.z₀ (max (V.ofLp jz) 0))| ≤ L₀ * ‖U - V‖ := by
    have hb0 : |p.b₀ * (U.ofLp jy - V.ofLp jy)| ≤ |p.b₀| * ‖U - V‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord_le (U - V) jy) (abs_nonneg _)
    have hb1 : |p.b₁ * (U.ofLp jx - V.ofLp jx)| ≤ p.b₁ * ‖U - V‖ := by
      rw [abs_mul, abs_of_pos p.hb₁]
      exact mul_le_mul_of_nonneg_left (hcoord_le (U - V) jx) p.hb₁.le
    have hhl : |hillFeedback p.μ p.z₀ (max (U.ofLp jz) 0) -
        hillFeedback p.μ p.z₀ (max (V.ofLp jz) 0)| ≤ (p.μ / p.z₀) * ‖U - V‖ :=
      ((abs_hillFeedback_sub_le p.hμ p.hz₀ (le_max_right _ _) (le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_left (abs_max_zero_sub_le _ _) (div_pos p.hμ p.hz₀).le)).trans
          (mul_le_mul_of_nonneg_left (hcoord_le (U - V) jz) (div_pos p.hμ p.hz₀).le)
    have htri1 := abs_sub_le
      (p.b₀ * (U.ofLp jy - V.ofLp jy) + p.b₁ * (U.ofLp jx - V.ofLp jx) -
        ((U.ofLp jx) ^ 3 - (V.ofLp jx) ^ 3)) 0
      (hillFeedback p.μ p.z₀ (max (U.ofLp jz) 0) - hillFeedback p.μ p.z₀ (max (V.ofLp jz) 0))
    have htri2 := abs_sub_le
      (p.b₀ * (U.ofLp jy - V.ofLp jy) + p.b₁ * (U.ofLp jx - V.ofLp jx)) 0
      ((U.ofLp jx) ^ 3 - (V.ofLp jx) ^ 3)
    have htri3 := abs_add_le (p.b₀ * (U.ofLp jy - V.ofLp jy)) (p.b₁ * (U.ofLp jx - V.ofLp jx))
    simp only [sub_zero, zero_sub, abs_neg] at htri1 htri2
    have hin : |p.b₀ * (U.ofLp jy - V.ofLp jy) + p.b₁ * (U.ofLp jx - V.ofLp jx) -
        ((U.ofLp jx) ^ 3 - (V.ofLp jx) ^ 3) -
        (hillFeedback p.μ p.z₀ (max (U.ofLp jz) 0) -
          hillFeedback p.μ p.z₀ (max (V.ofLp jz) 0))| ≤
        (|p.b₀| + p.b₁ + 3 * (n : ℝ) ^ 2 + p.μ / p.z₀) * ‖U - V‖ := by
      linarith [hcub jx]
    rw [show p.τ * (p.b₀ * U.ofLp jy + p.b₁ * U.ofLp jx - (U.ofLp jx) ^ 3 -
          hillFeedback p.μ p.z₀ (max (U.ofLp jz) 0)) -
        p.τ * (p.b₀ * V.ofLp jy + p.b₁ * V.ofLp jx - (V.ofLp jx) ^ 3 -
          hillFeedback p.μ p.z₀ (max (V.ofLp jz) 0)) =
        p.τ * (p.b₀ * (U.ofLp jy - V.ofLp jy) + p.b₁ * (U.ofLp jx - V.ofLp jx) -
          ((U.ofLp jx) ^ 3 - (V.ofLp jx) ^ 3) -
          (hillFeedback p.μ p.z₀ (max (U.ofLp jz) 0) -
            hillFeedback p.μ p.z₀ (max (V.ofLp jz) 0))) by ring,
      abs_mul, abs_of_pos p.hτ]
    simpa [L₀, mul_assoc] using mul_le_mul_of_nonneg_left hin p.hτ.le
  have hd_rec (kj : ℝ) (hkj_pos : 0 < kj) (hkj_le : kj ≤ max p.k₁ p.k₂) (jx jy jo : Fin 6) :
      |p.τ * p.ε * kj * (p.a₀ * U.ofLp jx + p.a₁ * U.ofLp jy + p.a₂ +
          p.c * (U.ofLp jx - U.ofLp jo)) -
        p.τ * p.ε * kj * (p.a₀ * V.ofLp jx + p.a₁ * V.ofLp jy + p.a₂ +
          p.c * (V.ofLp jx - V.ofLp jo))| ≤ L₁ * ‖U - V‖ := by
    rw [show p.τ * p.ε * kj * (p.a₀ * U.ofLp jx + p.a₁ * U.ofLp jy + p.a₂ +
          p.c * (U.ofLp jx - U.ofLp jo)) -
        p.τ * p.ε * kj * (p.a₀ * V.ofLp jx + p.a₁ * V.ofLp jy + p.a₂ +
          p.c * (V.ofLp jx - V.ofLp jo)) =
        p.τ * p.ε * kj * (p.a₀ * (U.ofLp jx - V.ofLp jx) + p.a₁ * (U.ofLp jy - V.ofLp jy) +
          p.c * ((U.ofLp jx - V.ofLp jx) - (U.ofLp jo - V.ofLp jo))) by ring,
      abs_mul, abs_of_pos (mul_pos (mul_pos p.hτ p.hε) hkj_pos)]
    have ha0 : |p.a₀ * (U.ofLp jx - V.ofLp jx)| ≤ p.a₀ * ‖U - V‖ := by
      rw [abs_mul, abs_of_pos p.ha₀]
      exact mul_le_mul_of_nonneg_left (hcoord_le (U - V) jx) p.ha₀.le
    have ha1 : |p.a₁ * (U.ofLp jy - V.ofLp jy)| ≤ |p.a₁| * ‖U - V‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord_le (U - V) jy) (abs_nonneg _)
    have hc_term : |p.c * ((U.ofLp jx - V.ofLp jx) - (U.ofLp jo - V.ofLp jo))| ≤
        2 * |p.c| * ‖U - V‖ := by
      rw [abs_mul]
      have hdiff_le : |(U.ofLp jx - V.ofLp jx) - (U.ofLp jo - V.ofLp jo)| ≤ 2 * ‖U - V‖ := by
        have ht := abs_sub_le (U.ofLp jx - V.ofLp jx) 0 (U.ofLp jo - V.ofLp jo)
        simp only [sub_zero, zero_sub, abs_neg] at ht
        have hjx : |U.ofLp jx - V.ofLp jx| ≤ ‖U - V‖ := hcoord_le (U - V) jx
        have hjo : |U.ofLp jo - V.ofLp jo| ≤ ‖U - V‖ := hcoord_le (U - V) jo
        linarith
      linarith [mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg p.c)]
    have hsum_in : |p.a₀ * (U.ofLp jx - V.ofLp jx) + p.a₁ * (U.ofLp jy - V.ofLp jy) +
        p.c * ((U.ofLp jx - V.ofLp jx) - (U.ofLp jo - V.ofLp jo))| ≤
          (p.a₀ + |p.a₁| + 2 * |p.c|) * ‖U - V‖ := by
      linarith [abs_add_three (p.a₀ * (U.ofLp jx - V.ofLp jx))
        (p.a₁ * (U.ofLp jy - V.ofLp jy))
        (p.c * ((U.ofLp jx - V.ofLp jx) - (U.ofLp jo - V.ofLp jo)))]
    have h1 := mul_le_mul_of_nonneg_left hsum_in (mul_pos (mul_pos p.hτ p.hε) hkj_pos).le
    have h2 : p.τ * p.ε * kj ≤ p.τ * p.ε * max p.k₁ p.k₂ :=
      mul_le_mul_of_nonneg_left hkj_le (mul_pos p.hτ p.hε).le
    dsimp only [L₁]
    exact h1.trans (by
      rw [mul_assoc (p.τ * p.ε * max p.k₁ p.k₂)]
      exact mul_le_mul_of_nonneg_right h2
        (mul_nonneg (by positivity) (norm_nonneg (U - V))))
  have hd_ca (jx jz : Fin 6) :
      |p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (U.ofLp jx) - (U.ofLp jz - p.zb) / p.τz) -
        p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (V.ofLp jx) - (V.ofLp jz - p.zb) / p.τz)| ≤
        L₂ * ‖U - V‖ := by
    have hs : |sigmoidActivation p.lam p.ρ p.xon (U.ofLp jx) -
        sigmoidActivation p.lam p.ρ p.xon (V.ofLp jx)| ≤ (p.lam * p.ρ / 4) * ‖U - V‖ :=
      (abs_sigmoidActivation_sub_le p.hlam p.hρ _ _).trans
        (mul_le_mul_of_nonneg_left (hcoord_le (U - V) jx) (by positivity))
    have hz : |(1 / p.τz) * (U.ofLp jz - V.ofLp jz)| ≤ (1 / p.τz) * ‖U - V‖ := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr p.hτz)]
      exact mul_le_mul_of_nonneg_left (hcoord_le (U - V) jz) (one_div_pos.mpr p.hτz).le
    have ht := abs_sub_le (sigmoidActivation p.lam p.ρ p.xon (U.ofLp jx) -
      sigmoidActivation p.lam p.ρ p.xon (V.ofLp jx)) 0 ((1 / p.τz) * (U.ofLp jz - V.ofLp jz))
    simp only [sub_zero, zero_sub, abs_neg] at ht
    have hin : |(sigmoidActivation p.lam p.ρ p.xon (U.ofLp jx) -
          sigmoidActivation p.lam p.ρ p.xon (V.ofLp jx)) -
        (1 / p.τz) * (U.ofLp jz - V.ofLp jz)| ≤
        (p.lam * p.ρ / 4 + 1 / p.τz) * ‖U - V‖ := by linarith
    rw [show p.τ * p.ε *
          (sigmoidActivation p.lam p.ρ p.xon (U.ofLp jx) - (U.ofLp jz - p.zb) / p.τz) -
        p.τ * p.ε *
          (sigmoidActivation p.lam p.ρ p.xon (V.ofLp jx) - (V.ofLp jz - p.zb) / p.τz) =
        p.τ * p.ε * ((sigmoidActivation p.lam p.ρ p.xon (U.ofLp jx) -
          sigmoidActivation p.lam p.ρ p.xon (V.ofLp jx)) -
          (1 / p.τz) * (U.ofLp jz - V.ofLp jz)) by ring,
      abs_mul, abs_of_pos (mul_pos p.hτ p.hε)]
    simpa [L₂, mul_assoc] using mul_le_mul_of_nonneg_left hin (mul_pos p.hτ p.hε).le
  have hc0 := pow_le_pow_left₀ (abs_nonneg _) (hd_fast 0 1 2) 2
  have hc1 := pow_le_pow_left₀ (abs_nonneg _) (hd_rec p.k₁ p.hk₁ (le_max_left _ _) 0 1 3) 2
  have hc2 := pow_le_pow_left₀ (abs_nonneg _) (hd_ca 0 2) 2
  have hc3 := pow_le_pow_left₀ (abs_nonneg _) (hd_fast 3 4 5) 2
  have hc4 := pow_le_pow_left₀ (abs_nonneg _) (hd_rec p.k₂ p.hk₂ (le_max_right _ _) 3 4 0) 2
  have hc5 := pow_le_pow_left₀ (abs_nonneg _) (hd_ca 3 5) 2
  rw [sq_abs, mul_pow] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [norm_sq_fin6]
  have hLf_sq : L_f ^ 2 = 2 * (L₀ ^ 2 + L₁ ^ 2 + L₂ ^ 2) := Real.sq_sqrt (by positivity)
  rw [hLf_sq]
  dsimp only [CoupledICCParams.clampedDrift, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

private lemma cpl_two_mul_le_sq_add_sq (a b : ℝ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  have h : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by ring
  linarith [h ▸ sq_nonneg (a - b)]

private lemma cpl_abs_mul_le_half_sq_add_sq (a b : ℝ) : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  exact cpl_two_mul_le_sq_add_sq |a| |b|

private lemma cpl_le_one_add_sq (a : ℝ) : a ≤ 1 + a ^ 2 := by
  have h : (a - 1) ^ 2 = 1 + a ^ 2 - 2 * a := by ring
  linarith [h ▸ sq_nonneg (a - 1), sq_nonneg a]

private lemma cpl_abs_le_one_add_sq (a : ℝ) : |a| ≤ 1 + a ^ 2 := by
  rw [← sq_abs a]
  exact cpl_le_one_add_sq |a|

private lemma CoupledICCParams.inner_clampedDrift_le (p : CoupledICCParams) :
    ∃ K_f : ℝ, 0 ≤ K_f ∧ ∀ Ξ : EuclideanSpace ℝ (Fin 6),
      ⟪Ξ, p.clampedDrift Ξ⟫_ℝ ≤ K_f * (1 + ‖Ξ‖ ^ 2) := by
  have := p.hτ; have := p.hb₁; have := p.hz₀; have := p.hε
  have := p.hk₁; have := p.hk₂; have := p.ha₀; have := p.ha₂
  have := p.hlam; have := p.hρ; have := p.hzb; have := p.hτz; have := p.hμ
  let K_cell : ℝ := p.τ * (|p.b₀| + p.b₁ + p.μ) +
    p.τ * p.ε * max p.k₁ p.k₂ * (p.a₀ + p.a₂ + 2 * |p.c|) +
    p.τ * p.ε * (p.lam + p.zb / p.τz)
  refine ⟨2 * K_cell, by dsimp [K_cell]; positivity, fun Ξ ↦ ?_⟩
  rw [inner_fin6, norm_sq_fin6]
  have hcell (jx jy jz jo : Fin 6) (kj : ℝ) (hkj_pos : 0 < kj)
      (hkj_le : kj ≤ max p.k₁ p.k₂) :
      Ξ.ofLp jx * (p.τ * (p.b₀ * Ξ.ofLp jy + p.b₁ * Ξ.ofLp jx - (Ξ.ofLp jx) ^ 3 -
          hillFeedback p.μ p.z₀ (max (Ξ.ofLp jz) 0))) +
        Ξ.ofLp jy * (p.τ * p.ε * kj * (p.a₀ * Ξ.ofLp jx + p.a₁ * Ξ.ofLp jy + p.a₂ +
          p.c * (Ξ.ofLp jx - Ξ.ofLp jo))) +
        Ξ.ofLp jz * (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp jx) -
          (Ξ.ofLp jz - p.zb) / p.τz)) ≤
        K_cell * (1 + ‖Ξ‖ ^ 2) := by
    have hsub_le (j : Fin 6) : (Ξ.ofLp j) ^ 2 ≤ ‖Ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun i : Fin 6 ↦ ‖Ξ.ofLp i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    set x := Ξ.ofLp jx
    set y := Ξ.ofLp jy
    set z := Ξ.ofLp jz
    set xo := Ξ.ofLp jo
    have hx_sq : x ^ 2 ≤ ‖Ξ‖ ^ 2 := hsub_le jx
    have hy_sq : y ^ 2 ≤ ‖Ξ‖ ^ 2 := hsub_le jy
    have hz_sq : z ^ 2 ≤ ‖Ξ‖ ^ 2 := hsub_le jz
    have hxo_sq : xo ^ 2 ≤ ‖Ξ‖ ^ 2 := hsub_le jo
    have hx_1 : x ^ 2 ≤ 1 + ‖Ξ‖ ^ 2 := by linarith
    have h1x_le : 1 + x ^ 2 ≤ 1 + ‖Ξ‖ ^ 2 := by linarith
    have h1y_le : 1 + y ^ 2 ≤ 1 + ‖Ξ‖ ^ 2 := by linarith
    have h1z_le : 1 + z ^ 2 ≤ 1 + ‖Ξ‖ ^ 2 := by linarith
    have hhill0 : 0 ≤ hillFeedback p.μ p.z₀ (max z 0) :=
      hillFeedback_nonneg p.hμ p.hz₀ (le_max_right z 0)
    have hhill_le : hillFeedback p.μ p.z₀ (max z 0) ≤ p.μ :=
      hillFeedback_le p.hμ p.hz₀ (le_max_right z 0)
    have hsig0 : 0 ≤ sigmoidActivation p.lam p.ρ p.xon x := (sigmoidActivation_pos p.hlam x).le
    have hsig_le : sigmoidActivation p.lam p.ρ p.xon x ≤ p.lam := sigmoidActivation_le p.hlam x
    have hb0_xy : p.b₀ * x * y ≤ |p.b₀| * (1 + ‖Ξ‖ ^ 2) := by
      have habs : p.b₀ * x * y ≤ |p.b₀| * |x * y| := by
        have := le_abs_self (p.b₀ * (x * y)); rwa [abs_mul, ← mul_assoc] at this
      have hxy : |x * y| ≤ 1 + ‖Ξ‖ ^ 2 := by
        linarith [cpl_abs_mul_le_half_sq_add_sq x y]
      exact habs.trans (mul_le_mul_of_nonneg_left hxy (abs_nonneg _))
    have hb1_x2 : p.b₁ * x ^ 2 ≤ p.b₁ * (1 + ‖Ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hx_1 p.hb₁.le
    have hhill_x : -x * hillFeedback p.μ p.z₀ (max z 0) ≤ p.μ * (1 + ‖Ξ‖ ^ 2) := by
      have h1 : |-x * hillFeedback p.μ p.z₀ (max z 0)| ≤ |x| * p.μ := by
        rw [abs_mul, abs_neg, abs_of_nonneg hhill0]
        exact mul_le_mul_of_nonneg_left hhill_le (abs_nonneg _)
      have h2 : |x| ≤ 1 + ‖Ξ‖ ^ 2 := (cpl_abs_le_one_add_sq x).trans h1x_le
      linarith [le_abs_self (-x * hillFeedback p.μ p.z₀ (max z 0)),
        mul_le_mul_of_nonneg_right h2 p.hμ.le]
    have hx4 : 0 ≤ p.τ * x ^ 4 := by positivity
    have ht0 : x * (p.τ * (p.b₀ * y + p.b₁ * x - x ^ 3 - hillFeedback p.μ p.z₀ (max z 0))) ≤
        p.τ * (|p.b₀| + p.b₁ + p.μ) * (1 + ‖Ξ‖ ^ 2) := by
      have hexp : x * (p.τ * (p.b₀ * y + p.b₁ * x - x ^ 3 - hillFeedback p.μ p.z₀ (max z 0))) =
          p.τ * (p.b₀ * x * y + p.b₁ * x ^ 2 + (-x * hillFeedback p.μ p.z₀ (max z 0))) -
            p.τ * x ^ 4 := by ring
      rw [hexp]
      have hsum_in : p.b₀ * x * y + p.b₁ * x ^ 2 + (-x * hillFeedback p.μ p.z₀ (max z 0)) ≤
          (|p.b₀| + p.b₁ + p.μ) * (1 + ‖Ξ‖ ^ 2) := by linarith
      have hm := mul_le_mul_of_nonneg_left hsum_in p.hτ.le
      linarith
    have ht1 : y * (p.τ * p.ε * kj * (p.a₀ * x + p.a₁ * y + p.a₂ + p.c * (x - xo))) ≤
        p.τ * p.ε * max p.k₁ p.k₂ * (p.a₀ + p.a₂ + 2 * |p.c|) * (1 + ‖Ξ‖ ^ 2) := by
      have ha1_y2 : p.τ * p.ε * kj * p.a₁ * y ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_neg_of_pos_of_neg (mul_pos (mul_pos p.hτ p.hε) hkj_pos) p.ha₁).le (sq_nonneg y)
      have hxy : x * y ≤ 1 + ‖Ξ‖ ^ 2 := by linarith [cpl_two_mul_le_sq_add_sq x y]
      have hy1 : y ≤ 1 + ‖Ξ‖ ^ 2 := (cpl_le_one_add_sq y).trans h1y_le
      have ha0_xy : p.a₀ * (x * y) ≤ p.a₀ * (1 + ‖Ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hxy p.ha₀.le
      have ha2_y : p.a₂ * y ≤ p.a₂ * (1 + ‖Ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hy1 p.ha₂.le
      have hcy : p.c * (x - xo) * y ≤ 2 * |p.c| * (1 + ‖Ξ‖ ^ 2) := by
        have habs : p.c * (x - xo) * y ≤ |p.c| * |(x - xo) * y| := by
          have := le_abs_self (p.c * ((x - xo) * y)); rwa [abs_mul, ← mul_assoc] at this
        have hdiff_y : |(x - xo) * y| ≤ 2 * (1 + ‖Ξ‖ ^ 2) := by
          rw [abs_mul]
          have h1 : |x - xo| * |y| ≤ |x * y| + |xo * y| := by
            rw [abs_mul x y, abs_mul xo y, ← add_mul]
            exact mul_le_mul_of_nonneg_right (by simpa using abs_sub_le x 0 xo) (abs_nonneg y)
          linarith [cpl_abs_mul_le_half_sq_add_sq x y, cpl_abs_mul_le_half_sq_add_sq xo y]
        linarith [mul_le_mul_of_nonneg_left hdiff_y (abs_nonneg p.c)]
      have hexp : y * (p.τ * p.ε * kj * (p.a₀ * x + p.a₁ * y + p.a₂ + p.c * (x - xo))) =
          p.τ * p.ε * kj * (p.a₀ * (x * y) + p.a₂ * y + p.c * (x - xo) * y) +
            p.τ * p.ε * kj * p.a₁ * y ^ 2 := by ring
      rw [hexp]
      have hsum_in : p.a₀ * (x * y) + p.a₂ * y + p.c * (x - xo) * y ≤
          (p.a₀ + p.a₂ + 2 * |p.c|) * (1 + ‖Ξ‖ ^ 2) := by linarith
      have hpos_tek : 0 < p.τ * p.ε * kj := mul_pos (mul_pos p.hτ p.hε) hkj_pos
      have hm1 := mul_le_mul_of_nonneg_left hsum_in hpos_tek.le
      have hm2 : p.τ * p.ε * kj ≤ p.τ * p.ε * max p.k₁ p.k₂ :=
        mul_le_mul_of_nonneg_left hkj_le (mul_pos p.hτ p.hε).le
      have hm3 : p.τ * p.ε * kj * ((p.a₀ + p.a₂ + 2 * |p.c|) * (1 + ‖Ξ‖ ^ 2)) ≤
          p.τ * p.ε * max p.k₁ p.k₂ * ((p.a₀ + p.a₂ + 2 * |p.c|) * (1 + ‖Ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right hm2 (mul_nonneg (by positivity) (by positivity))
      linarith
    have ht2 : z * (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon x - (z - p.zb) / p.τz)) ≤
        p.τ * p.ε * (p.lam + p.zb / p.τz) * (1 + ‖Ξ‖ ^ 2) := by
      have hsig_z : z * sigmoidActivation p.lam p.ρ p.xon x ≤ p.lam * (1 + ‖Ξ‖ ^ 2) := by
        have h1 : |z * sigmoidActivation p.lam p.ρ p.xon x| ≤ |z| * p.lam := by
          rw [abs_mul, abs_of_nonneg hsig0]
          exact mul_le_mul_of_nonneg_left hsig_le (abs_nonneg _)
        have h2 : |z| ≤ 1 + ‖Ξ‖ ^ 2 := (cpl_abs_le_one_add_sq z).trans h1z_le
        linarith [le_abs_self (z * sigmoidActivation p.lam p.ρ p.xon x),
          mul_le_mul_of_nonneg_right h2 p.hlam.le]
      have hzb_z : z * (p.zb / p.τz) ≤ (p.zb / p.τz) * (1 + ‖Ξ‖ ^ 2) := by
        have hz1 : z ≤ 1 + ‖Ξ‖ ^ 2 := (cpl_le_one_add_sq z).trans h1z_le
        exact (mul_comm z _).trans_le
          (mul_le_mul_of_nonneg_left hz1 (div_pos p.hzb p.hτz).le)
      have hz_diss : -(z ^ 2 / p.τz) ≤ 0 := neg_nonpos.mpr (div_nonneg (sq_nonneg z) p.hτz.le)
      have hexp : z * (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon x - (z - p.zb) / p.τz)) =
          p.τ * p.ε * (z * sigmoidActivation p.lam p.ρ p.xon x + z * (p.zb / p.τz) +
            (-(z ^ 2 / p.τz))) := by ring
      rw [hexp]
      have hsum_in : z * sigmoidActivation p.lam p.ρ p.xon x + z * (p.zb / p.τz) +
          (-(z ^ 2 / p.τz)) ≤ (p.lam + p.zb / p.τz) * (1 + ‖Ξ‖ ^ 2) := by linarith
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsum_in (mul_pos p.hτ p.hε).le
    dsimp only [K_cell]
    linarith
  have hc1 := hcell 0 1 2 3 p.k₁ p.hk₁ (le_max_left _ _)
  have hc2 := hcell 3 4 5 0 p.k₂ p.hk₂ (le_max_right _ _)
  rw [← norm_sq_fin6]
  dsimp only [CoupledICCParams.clampedDrift, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-! ### 2. Theorem 4.2 (`\label{EU6D}`, `main.tex:826-849`) and Remark 4.3 (`\eqref{lineal6d}`) -/

/-- **Theorem 4.2 (`\label{EU6D}`, `main.tex:826-849`, finite horizon $[0, T]$)**: under Borel
measurability, local Lipschitz continuity on bounded subsets of $\mathcal{R} \times \mathcal{R}$,
and $\frac{1}{2}G_1^2 + \frac{1}{2}\varepsilon G_2^2 + \frac{1}{2}G_3^2 + \frac{1}{2}\varepsilon
G_4^2 \le K(1 + \|\Xi\|^2)$ on $\mathcal{R} \times \mathcal{R}$, the 6D coupled stochastic ICC
model `\eqref{S6d}` admits a pathwise unique strong $L^2$ solution on $[0, T]$ remaining
$P$-almost surely in $\mathcal{R} \times \mathcal{R}$. -/
theorem CoupledICCParams.exists_unique_stochasticSolutionOn (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (T : ℝ≥0)
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ} {K : ℝ}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₃_meas : Measurable G₃) (hG₄_meas : Measurable G₄)
    (hG_lip : ∀ n : ℕ, 1 ≤ n → ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ U V : EuclideanSpace ℝ (Fin 6),
      U ∈ coupledICCDomain → V ∈ coupledICCDomain → ‖U‖ ≤ n → ‖V‖ ≤ n →
        |G₁ U - G₁ V| ≤ L_g * ‖U - V‖ ∧ |G₂ U - G₂ V| ≤ L_g * ‖U - V‖ ∧
        |G₃ U - G₃ V| ≤ L_g * ‖U - V‖ ∧ |G₄ U - G₄ V| ≤ L_g * ‖U - V‖)
    (hG_growth : ∀ Ξ ∈ coupledICCDomain,
      (1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2))
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    (hΞ₀_meas : StronglyMeasurable[ℱ 0] Ξ₀)
    (hΞ₀_lp : MemLp Ξ₀ 2 P)
    (hΞ₀_dom : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    ∃ Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      p.IsStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Ξ t ω ∈ coupledICCDomain) ∧
      ∀ (Ξ₀' : Ω → EuclideanSpace ℝ (Fin 6))
        (Ξ' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)),
        Ξ₀' =ᵐ[P] Ξ₀ → p.IsStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀' Ξ' →
          ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ' t ω = Ξ t ω := by
  have hK_nn : 0 ≤ K := by
    have h0 := hG_growth 0 (by simp)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h0
    have hnn : 0 ≤ (1 / 2) * (G₁ 0) ^ 2 + (1 / 2) * p.ε * (G₂ 0) ^ 2 +
        (1 / 2) * (G₃ 0) ^ 2 + (1 / 2) * p.ε * (G₄ 0) ^ 2 := by
      have := p.hε; positivity
    exact hnn.trans h0
  let f_cl : ℝ≥0 → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun _ Ξ ↦ p.clampedDrift Ξ
  let σ_cl : Fin 4 → ℝ≥0 → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun k _ Ξ ↦ p.diffusionVec (G₁ ∘ coupledICCDomainProj) (G₂ ∘ coupledICCDomainProj)
      (G₃ ∘ coupledICCDomainProj) (G₄ ∘ coupledICCDomainProj) k Ξ
  have hproj_cont : Continuous coupledICCDomainProj := by
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous
    · exact ((EuclideanSpace.proj 2).continuous).max continuous_const
    · exact (EuclideanSpace.proj 3).continuous
    · exact (EuclideanSpace.proj 4).continuous
    · exact ((EuclideanSpace.proj 5).continuous).max continuous_const
  have hf_cl_meas : Measurable (Function.uncurry f_cl) :=
    p.continuous_clampedDrift.measurable.comp measurable_snd
  have hσ_unclamped_meas (k : Fin 4) :
      Measurable (Function.uncurry fun (_ : ℝ≥0) Ξ ↦ p.diffusionVec G₁ G₂ G₃ G₄ k Ξ) := by
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 6 ↦ ?_)
    fin_cases k <;> fin_cases i
    all_goals first
      | exact measurable_const
      | exact hG₁_meas.comp measurable_snd
      | exact measurable_const.mul (hG₂_meas.comp measurable_snd)
      | exact hG₃_meas.comp measurable_snd
      | exact measurable_const.mul (hG₄_meas.comp measurable_snd)
  have hσ_cl_meas (k : Fin 4) : Measurable (Function.uncurry (σ_cl k)) := by
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 6 ↦ ?_)
    fin_cases k <;> fin_cases i
    all_goals first
      | exact measurable_const
      | exact (hG₁_meas.comp hproj_cont.measurable).comp measurable_snd
      | exact measurable_const.mul ((hG₂_meas.comp hproj_cont.measurable).comp measurable_snd)
      | exact (hG₃_meas.comp hproj_cont.measurable).comp measurable_snd
      | exact measurable_const.mul ((hG₄_meas.comp hproj_cont.measurable).comp measurable_snd)
  have hLip_cl : ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ U V : EuclideanSpace ℝ (Fin 6),
      ‖U‖ ≤ n → ‖V‖ ≤ n →
        ‖f_cl t U - f_cl t V‖ ^ 2 + ∑ k : Fin 4, ‖σ_cl k t U - σ_cl k t V‖ ^ 2 ≤
          L ^ 2 * ‖U - V‖ ^ 2 := by
    intro n hn
    obtain ⟨L_f, _, hLf⟩ := p.clampedDrift_localLipschitz n
    obtain ⟨L_g, hLg_nn, hLg⟩ := hG_lip n hn
    let L_tot : ℝ := Real.sqrt (L_f ^ 2 + 2 * (1 + p.ε) * L_g ^ 2)
    refine ⟨L_tot, Real.sqrt_nonneg _, fun _ _ U V hU hV ↦ ?_⟩
    have hg_all := hLg (coupledICCDomainProj U) (coupledICCDomainProj V)
      (coupledICCDomainProj_mem U) (coupledICCDomainProj_mem V)
      ((norm_coupledICCDomainProj_le U).trans hU) ((norm_coupledICCDomainProj_le V).trans hV)
    have hproj_sub := norm_coupledICCDomainProj_sub_le U V
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _)
      (hg_all.1.trans (mul_le_mul_of_nonneg_left hproj_sub hLg_nn)) 2
    have hsq2 := pow_le_pow_left₀ (abs_nonneg _)
      (hg_all.2.1.trans (mul_le_mul_of_nonneg_left hproj_sub hLg_nn)) 2
    have hsq3 := pow_le_pow_left₀ (abs_nonneg _)
      (hg_all.2.2.1.trans (mul_le_mul_of_nonneg_left hproj_sub hLg_nn)) 2
    have hsq4 := pow_le_pow_left₀ (abs_nonneg _)
      (hg_all.2.2.2.trans (mul_le_mul_of_nonneg_left hproj_sub hLg_nn)) 2
    rw [sq_abs, mul_pow] at hsq1 hsq2 hsq3 hsq4
    have hσ_sum : ∑ k : Fin 4, ‖σ_cl k 0 U - σ_cl k 0 V‖ ^ 2 =
        (G₁ (coupledICCDomainProj U) - G₁ (coupledICCDomainProj V)) ^ 2 +
        p.ε * (G₂ (coupledICCDomainProj U) - G₂ (coupledICCDomainProj V)) ^ 2 +
        (G₃ (coupledICCDomainProj U) - G₃ (coupledICCDomainProj V)) ^ 2 +
        p.ε * (G₄ (coupledICCDomainProj U) - G₄ (coupledICCDomainProj V)) ^ 2 := by
      rw [Fin.sum_univ_four, norm_sq_fin6, norm_sq_fin6, norm_sq_fin6, norm_sq_fin6]
      dsimp only [σ_cl, CoupledICCParams.diffusionVec_zero,
        CoupledICCParams.diffusionVec_one, CoupledICCParams.diffusionVec_two,
        CoupledICCParams.diffusionVec_three, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Function.comp_apply]
      have hε_sq : (Real.sqrt p.ε) ^ 2 = p.ε := Real.sq_sqrt p.hε.le
      calc
        _ = (G₁ (coupledICCDomainProj U) - G₁ (coupledICCDomainProj V)) ^ 2 +
            (Real.sqrt p.ε) ^ 2 * (G₂ (coupledICCDomainProj U) - G₂ (coupledICCDomainProj V)) ^ 2 +
            (G₃ (coupledICCDomainProj U) - G₃ (coupledICCDomainProj V)) ^ 2 +
            (Real.sqrt p.ε) ^ 2 * (G₄ (coupledICCDomainProj U) - G₄ (coupledICCDomainProj V)) ^ 2 :=
          by ring
        _ = _ := by rw [hε_sq]
    have hLtot_sq : L_tot ^ 2 = L_f ^ 2 + 2 * (1 + p.ε) * L_g ^ 2 :=
      Real.sq_sqrt (by have := p.hε; positivity)
    change ‖p.clampedDrift U - p.clampedDrift V‖ ^ 2 +
      ∑ k : Fin 4, ‖σ_cl k 0 U - σ_cl k 0 V‖ ^ 2 ≤ L_tot ^ 2 * ‖U - V‖ ^ 2
    rw [hσ_sum, hLtot_sq]
    linarith [hLf U V hU hV, mul_le_mul_of_nonneg_left hsq2 p.hε.le,
      mul_le_mul_of_nonneg_left hsq4 p.hε.le]
  obtain ⟨K_f, hKf_nn, hKf⟩ := p.inner_clampedDrift_le
  have hMono_cl : ∀ t ≤ T, ∀ Ξ : EuclideanSpace ℝ (Fin 6),
      ⟪Ξ, f_cl t Ξ⟫_ℝ + (1 / 2) * ∑ k : Fin 4, ‖σ_cl k t Ξ‖ ^ 2 ≤
        (K_f + K) * (1 + ‖Ξ‖ ^ 2) := by
    intro _ _ Ξ
    have hσ_sum : (1 / 2) * ∑ k : Fin 4, ‖σ_cl k 0 Ξ‖ ^ 2 =
        (1 / 2) * (G₁ (coupledICCDomainProj Ξ)) ^ 2 +
        (1 / 2) * p.ε * (G₂ (coupledICCDomainProj Ξ)) ^ 2 +
        (1 / 2) * (G₃ (coupledICCDomainProj Ξ)) ^ 2 +
        (1 / 2) * p.ε * (G₄ (coupledICCDomainProj Ξ)) ^ 2 := by
      rw [Fin.sum_univ_four, norm_sq_fin6, norm_sq_fin6, norm_sq_fin6, norm_sq_fin6]
      dsimp only [σ_cl, CoupledICCParams.diffusionVec_zero,
        CoupledICCParams.diffusionVec_one, CoupledICCParams.diffusionVec_two,
        CoupledICCParams.diffusionVec_three, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Function.comp_apply]
      have hε_sq : (Real.sqrt p.ε) ^ 2 = p.ε := Real.sq_sqrt p.hε.le
      calc
        _ = (1 / 2) * (G₁ (coupledICCDomainProj Ξ)) ^ 2 +
            (1 / 2) * (Real.sqrt p.ε) ^ 2 * (G₂ (coupledICCDomainProj Ξ)) ^ 2 +
            (1 / 2) * (G₃ (coupledICCDomainProj Ξ)) ^ 2 +
            (1 / 2) * (Real.sqrt p.ε) ^ 2 * (G₄ (coupledICCDomainProj Ξ)) ^ 2 := by ring
        _ = _ := by rw [hε_sq]
    have hdiff_le : (1 / 2) * ∑ k : Fin 4, ‖σ_cl k 0 Ξ‖ ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2) := by
      rw [hσ_sum]
      exact (hG_growth _ (coupledICCDomainProj_mem Ξ)).trans
        (mul_le_mul_of_nonneg_left
          (by linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_coupledICCDomainProj_le Ξ) 2]) hK_nn)
    change ⟪Ξ, p.clampedDrift Ξ⟫_ℝ + (1 / 2) * ∑ k : Fin 4, ‖σ_cl k 0 Ξ‖ ^ 2 ≤
      (K_f + K) * (1 + ‖Ξ‖ ^ 2)
    linarith [hKf Ξ]
  obtain ⟨Ξ, hΞ_cl, hΞ_cl_uniq⟩ := exists_unique_isStrongItoSDESolutionOn_of_monotoneGrowth
    hB hcW T hf_cl_meas hσ_cl_meas hLip_cl (add_nonneg hKf_nn hK_nn) hMono_cl hΞ₀_meas hΞ₀_lp
  have hσ2_zero : ∀ (k : Fin 4) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 6)),
      (σ_cl k s v).ofLp 2 = 0 := by
    intro k s v; fin_cases k <;> simp [σ_cl]
  have hσ5_zero : ∀ (k : Fin 4) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 6)),
      (σ_cl k s v).ofLp 5 = 0 := by
    intro k s v; fin_cases k <;> simp [σ_cl]
  have hz₁_eq := hΞ_cl.ae_forall_le_drift_coord_eq_of_zero_diff hcW 2 hσ2_zero
  have hz₂_eq := hΞ_cl.ae_forall_le_drift_coord_eq_of_zero_diff hcW 5 hσ5_zero
  have hΞ_dom : ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ t ω ∈ coupledICCDomain := by
    filter_upwards [hΞ₀_dom, hΞ_cl.ae_continuous, hz₁_eq, hz₂_eq] with ω h0 hcΞ heq₁ heq₂ t ht
    have hc1 := ((calcium_nonneg_and_pos_of_variation_of_constants p.cell1Params
      ((EuclideanSpace.proj 0).continuous.comp hcΞ)
      ((EuclideanSpace.proj 2).continuous.comp hcΞ) heq₁).1 h0.1).1 t ht
    have hc2 := ((calcium_nonneg_and_pos_of_variation_of_constants p.cell2Params
      ((EuclideanSpace.proj 3).continuous.comp hcΞ)
      ((EuclideanSpace.proj 5).continuous.comp hcΞ) heq₂).1 h0.2).1 t ht
    exact ⟨hc1, hc2⟩
  have hΞ_sol : p.IsStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ := by
    refine hΞ_cl.of_ae_forall_le_eq hcW hΞ_cl.isStronglyPredictable hΞ_cl.ae_continuous
      hσ_unclamped_meas ?_
    filter_upwards [hΞ_dom] with ω hdom t ht
    have hdt := hdom t ht
    have hproj := coupledICCDomainProj_eq_self hdt
    refine ⟨rfl, (CoupledICCParams.clampedDrift_eq_drift hdt).symm, fun k ↦ ?_⟩
    fin_cases k <;> simp [σ_cl, hproj]
  refine ⟨Ξ, hΞ_sol, hΞ_dom, fun Ξ₀' Ξ' hΞ₀' hΞ' ↦ ?_⟩
  have hΞ₀'_dom : ∀ᵐ ω ∂P, Ξ₀' ω ∈ coupledICCDomain := by
    filter_upwards [hΞ₀', hΞ₀_dom] with ω heq hdom; rwa [heq]
  have hΞ'_dom : ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ' t ω ∈ coupledICCDomain := by
    filter_upwards [(p.calcium_positivity_on hcW hΞ').1 hΞ₀'_dom] with ω hω
    exact hω.1
  have hΞ'_cl : IsStrongItoSDESolutionOn hB T f_cl σ_cl Ξ₀' Ξ' := by
    refine hΞ'.of_ae_forall_le_eq hcW hΞ'.isStronglyPredictable hΞ'.ae_continuous hσ_cl_meas ?_
    filter_upwards [hΞ'_dom] with ω hdom t ht
    have hdt := hdom t ht
    have hproj := coupledICCDomainProj_eq_self hdt
    refine ⟨rfl, CoupledICCParams.clampedDrift_eq_drift hdt, fun k ↦ ?_⟩
    fin_cases k <;> simp [σ_cl, hproj]
  exact hΞ_cl_uniq Ξ₀' Ξ' hΞ₀' hΞ'_cl

/-- **Global $[0, \infty)$ version of Theorem 4.2**: pathwise unique global strong
$L^2$ solution of the 6D coupled model `\eqref{S6d}` on $[0, \infty)$ in $\mathcal{R} \times
\mathcal{R}$. -/
theorem CoupledICCParams.exists_unique_stochasticSolution (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ} {K : ℝ}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₃_meas : Measurable G₃) (hG₄_meas : Measurable G₄)
    (hG_lip : ∀ n : ℕ, 1 ≤ n → ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ U V : EuclideanSpace ℝ (Fin 6),
      U ∈ coupledICCDomain → V ∈ coupledICCDomain → ‖U‖ ≤ n → ‖V‖ ≤ n →
        |G₁ U - G₁ V| ≤ L_g * ‖U - V‖ ∧ |G₂ U - G₂ V| ≤ L_g * ‖U - V‖ ∧
        |G₃ U - G₃ V| ≤ L_g * ‖U - V‖ ∧ |G₄ U - G₄ V| ≤ L_g * ‖U - V‖)
    (hG_growth : ∀ Ξ ∈ coupledICCDomain,
      (1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2))
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    (hΞ₀_meas : StronglyMeasurable[ℱ 0] Ξ₀)
    (hΞ₀_lp : MemLp Ξ₀ 2 P)
    (hΞ₀_dom : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    ∃ Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      p.IsStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ t ω ∈ coupledICCDomain) ∧
      ∀ (Ξ₀' : Ω → EuclideanSpace ℝ (Fin 6))
        (Ξ' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)),
        Ξ₀' =ᵐ[P] Ξ₀ → p.IsStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀' Ξ' →
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ' t ω = Ξ t ω := by
  have hex (N : ℕ) := p.exists_unique_stochasticSolutionOn hB hcW (N + 1 : ℝ≥0)
    hG₁_meas hG₂_meas hG₃_meas hG₄_meas hG_lip hG_growth hΞ₀_meas hΞ₀_lp hΞ₀_dom
  choose Ξseq hΞseq_sol _ hΞseq_uniq using hex
  let Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6) := fun t ω ↦ Ξseq ⌊(t : ℝ)⌋₊ t ω
  have hfst : @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable _ Prod.fst :=
    (StronglyAdapted.isStronglyPredictable_of_continuous
      (ℱ := ℱ) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_id)).measurable
  have hΞ_pred : IsStronglyPredictable ℱ Ξ := by
    have hidx (N : ℕ) :
        MeasurableSet[ℱ.predictable] ((fun q : ℝ≥0 × Ω ↦ ⌊(q.1 : ℝ)⌋₊) ⁻¹' {N}) := by
      have hpre : ((fun q : ℝ≥0 × Ω ↦ ⌊(q.1 : ℝ)⌋₊) ⁻¹' {N}) =
          Prod.fst ⁻¹' Set.Ico (N : ℝ≥0) (N + 1 : ℝ≥0) := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
          Nat.floor_eq_iff (NNReal.coe_nonneg t)]
        exact_mod_cast Iff.rfl
      rw [hpre]
      exact hfst measurableSet_Ico
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hset : (Function.uncurry Ξ) ⁻¹' S =
        ⋃ N : ℕ, ((fun q : ℝ≥0 × Ω ↦ ⌊(q.1 : ℝ)⌋₊) ⁻¹' {N}) ∩
          (Function.uncurry (Ξseq N) ⁻¹' S) := by ext q; simp [Ξ, Function.uncurry]
    rw [hset]
    exact MeasurableSet.iUnion fun N ↦
      (hidx N).inter ((hΞseq_sol N).isStronglyPredictable.measurable hS)
  have hcoh_pair (N M : ℕ) :
      ∀ᵐ ω ∂P, N ≤ M → ∀ t ≤ (N + 1 : ℝ≥0), Ξseq M t ω = Ξseq N t ω := by
    by_cases hNM : N ≤ M
    · have hle : (N + 1 : ℝ≥0) ≤ (M + 1 : ℝ≥0) := by exact_mod_cast Nat.add_le_add_right hNM 1
      filter_upwards [hΞseq_uniq N Ξ₀ (Ξseq M) EventuallyEq.rfl
        ((hΞseq_sol M).mono_horizon hcW hle)] with ω hω _
      exact hω
    · exact .of_forall fun _ h ↦ (hNM h).elim
  have hcoh : ∀ᵐ ω ∂P, (∀ (N : ℕ), Continuous (fun t ↦ Ξseq N t ω)) ∧
      ∀ (M : ℕ), ∀ t ≤ (M + 1 : ℝ≥0), Ξ t ω = Ξseq M t ω := by
    filter_upwards [ae_all_iff.mpr fun N ↦ (hΞseq_sol N).ae_continuous,
      ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun M ↦ hcoh_pair N M] with ω hc hpair
    refine ⟨hc, fun M t htM ↦ ?_⟩
    dsimp only [Ξ]
    have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    rcases le_total ⌊(t : ℝ)⌋₊ M with hNM | hMN
    · exact (hpair ⌊(t : ℝ)⌋₊ M hNM t ht_le).symm
    · exact hpair M ⌊(t : ℝ)⌋₊ hMN t htM
  have hΞ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Ξ t ω) := by
    filter_upwards [hcoh] with ω ⟨hc, heq⟩
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    let M := ⌊(t₀ : ℝ)⌋₊
    have ht₀_lt : t₀ < (M + 1 : ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one (t₀ : ℝ))
    have hev : (fun t ↦ Ξ t ω) =ᶠ[𝓝 t₀] (fun t ↦ Ξseq M t ω) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht₀_lt) fun t ht ↦ heq M t (le_of_lt ht)
    exact (hc M).continuousAt.congr hev.symm
  have hσ_meas (k : Fin 4) :
      Measurable (Function.uncurry fun (_ : ℝ≥0) Ξ ↦ p.diffusionVec G₁ G₂ G₃ G₄ k Ξ) := by
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 6 ↦ ?_)
    fin_cases k <;> fin_cases i
    all_goals first
      | exact measurable_const
      | exact hG₁_meas.comp measurable_snd
      | exact measurable_const.mul (hG₂_meas.comp measurable_snd)
      | exact hG₃_meas.comp measurable_snd
      | exact measurable_const.mul (hG₄_meas.comp measurable_snd)
  have hΞ_sol : p.IsStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ := by
    intro T
    let M := ⌊(T : ℝ)⌋₊
    have hTM : T ≤ (M + 1 : ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one (T : ℝ)).le
    refine ((hΞseq_sol M).mono_horizon hcW hTM).of_ae_forall_le_eq hcW hΞ_pred hΞ_cont
      hσ_meas ?_
    filter_upwards [hcoh] with ω ⟨_, heq⟩ t htT
    have heqt := heq M t (htT.trans hTM)
    exact ⟨heqt, by rw [heqt], fun _ ↦ by rw [heqt]⟩
  have hΞ_dom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ t ω ∈ coupledICCDomain := by
    filter_upwards [p.calcium_positivity_global hcW hΞ_sol hΞ₀_dom] with ω hω
    exact hω.1
  refine ⟨Ξ, hΞ_sol, hΞ_dom, fun Ξ₀' Ξ' hΞ₀' hΞ' ↦ ?_⟩
  have hN_eq (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N + 1 : ℝ≥0), Ξ' t ω = Ξ t ω := by
    filter_upwards [hΞseq_uniq N Ξ₀' Ξ' hΞ₀' (hΞ' (N + 1 : ℝ≥0)), hcoh] with ω h1 ⟨_, h2⟩ t ht
    exact (h1 t ht).trans (h2 N t ht).symm
  filter_upwards [ae_all_iff.mpr hN_eq] with ω hω t
  have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
    exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
  exact hω ⌊(t : ℝ)⌋₊ t ht_le

/-- **Exact growth constant for the 6D linear coupled noise coefficients (`\eqref{lineal6d}`,
`main.tex:851-856`)**: with
$$K = \max\!\left\{\sigma_1^2 + \frac{3}{2}\varepsilon \sigma_3^2 + 6\varepsilon \sigma_5^2,\;
  \sigma_2^2 + \frac{3}{2}\varepsilon \sigma_4^2\right\},$$
the linear coupled coefficients $G_1, G_2, G_3, G_4$ satisfy
$$\frac{1}{2}G_1(\Xi)^2 + \frac{1}{2}\varepsilon G_2(\Xi)^2 + \frac{1}{2}G_3(\Xi)^2 +
  \frac{1}{2}\varepsilon G_4(\Xi)^2 \le K(1 + \|\Xi\|^2).$$ -/
theorem CoupledICCParams.linearCoupledICCNoise_growth (p : CoupledICCParams)
    (σ₁ σ₂ σ₃ σ₄ σ₅ : ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (1 / 2) * (linearCoupledICCNoise1 σ₁ σ₂ Ξ) ^ 2 +
      (1 / 2) * p.ε * (linearCoupledICCNoise2 σ₃ σ₄ σ₅ Ξ) ^ 2 +
      (1 / 2) * (linearCoupledICCNoise3 σ₁ σ₂ Ξ) ^ 2 +
      (1 / 2) * p.ε * (linearCoupledICCNoise4 σ₃ σ₄ σ₅ Ξ) ^ 2 ≤
      max (σ₁ ^ 2 + (3 / 2) * p.ε * σ₃ ^ 2 + 6 * p.ε * σ₅ ^ 2)
        (σ₂ ^ 2 + (3 / 2) * p.ε * σ₄ ^ 2) * (1 + ‖Ξ‖ ^ 2) := by
  rw [norm_sq_fin6]
  simp only [linearCoupledICCNoise1_apply, linearCoupledICCNoise2_apply,
    linearCoupledICCNoise3_apply, linearCoupledICCNoise4_apply]
  set x₁ := Ξ.ofLp 0; set y₁ := Ξ.ofLp 1; set z₁ := Ξ.ofLp 2
  set x₂ := Ξ.ofLp 3; set y₂ := Ξ.ofLp 4; set z₂ := Ξ.ofLp 5
  set K := max (σ₁ ^ 2 + (3 / 2) * p.ε * σ₃ ^ 2 + 6 * p.ε * σ₅ ^ 2)
    (σ₂ ^ 2 + (3 / 2) * p.ε * σ₄ ^ 2)
  have hK1 : σ₁ ^ 2 + (3 / 2) * p.ε * σ₃ ^ 2 + 6 * p.ε * σ₅ ^ 2 ≤ K := le_max_left _ _
  have hK2 : σ₂ ^ 2 + (3 / 2) * p.ε * σ₄ ^ 2 ≤ K := le_max_right _ _
  have hK_nn : 0 ≤ K :=
    (by have := p.hε; positivity : 0 ≤ σ₁ ^ 2 + (3 / 2) * p.ε * σ₃ ^ 2 + 6 * p.ε * σ₅ ^ 2).trans
      hK1
  have hg1 : (1 / 2) * (σ₁ * x₁ + σ₂ * y₁) ^ 2 ≤ σ₁ ^ 2 * x₁ ^ 2 + σ₂ ^ 2 * y₁ ^ 2 := by
    nlinarith [sq_nonneg (σ₁ * x₁ - σ₂ * y₁)]
  have hg3 : (1 / 2) * (σ₁ * x₂ + σ₂ * y₂) ^ 2 ≤ σ₁ ^ 2 * x₂ ^ 2 + σ₂ ^ 2 * y₂ ^ 2 := by
    nlinarith [sq_nonneg (σ₁ * x₂ - σ₂ * y₂)]
  have htri1 : (σ₃ * x₁ + σ₄ * y₁ + σ₅ * (x₁ - x₂)) ^ 2 ≤
      3 * (σ₃ ^ 2 * x₁ ^ 2 + σ₄ ^ 2 * y₁ ^ 2 + σ₅ ^ 2 * (x₁ - x₂) ^ 2) := by
    nlinarith [sq_nonneg (σ₃ * x₁ - σ₄ * y₁), sq_nonneg (σ₄ * y₁ - σ₅ * (x₁ - x₂)),
      sq_nonneg (σ₅ * (x₁ - x₂) - σ₃ * x₁)]
  have htri2 : (σ₃ * x₂ + σ₄ * y₂ + σ₅ * (x₂ - x₁)) ^ 2 ≤
      3 * (σ₃ ^ 2 * x₂ ^ 2 + σ₄ ^ 2 * y₂ ^ 2 + σ₅ ^ 2 * (x₁ - x₂) ^ 2) := by
    nlinarith [sq_nonneg (σ₃ * x₂ - σ₄ * y₂), sq_nonneg (σ₄ * y₂ - σ₅ * (x₂ - x₁)),
      sq_nonneg (σ₅ * (x₂ - x₁) - σ₃ * x₂)]
  have hdiff_sq : (x₁ - x₂) ^ 2 ≤ 2 * (x₁ ^ 2 + x₂ ^ 2) := by nlinarith [sq_nonneg (x₁ + x₂)]
  have hg24 : (1 / 2) * p.ε * (σ₃ * x₁ + σ₄ * y₁ + σ₅ * (x₁ - x₂)) ^ 2 +
      (1 / 2) * p.ε * (σ₃ * x₂ + σ₄ * y₂ + σ₅ * (x₂ - x₁)) ^ 2 ≤
      (3 / 2) * p.ε * σ₃ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) +
        (3 / 2) * p.ε * σ₄ ^ 2 * (y₁ ^ 2 + y₂ ^ 2) +
        6 * p.ε * σ₅ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) := by
    have hsum := add_le_add
      (mul_le_mul_of_nonneg_left htri1 (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) p.hε).le)
      (mul_le_mul_of_nonneg_left htri2 (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) p.hε).le)
    have hσ5_le : 3 * p.ε * σ₅ ^ 2 * (x₁ - x₂) ^ 2 ≤
        6 * p.ε * σ₅ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) := by
      have hpos : 0 ≤ 3 * p.ε * σ₅ ^ 2 := by have := p.hε; positivity
      linarith [mul_le_mul_of_nonneg_left hdiff_sq hpos]
    linarith
  linarith [mul_le_mul_of_nonneg_right hK1 (add_nonneg (sq_nonneg x₁) (sq_nonneg x₂)),
    mul_le_mul_of_nonneg_right hK2 (add_nonneg (sq_nonneg y₁) (sq_nonneg y₂)),
    mul_nonneg hK_nn (add_nonneg zero_le_one (add_nonneg (sq_nonneg z₁) (sq_nonneg z₂)))]

/-- **Well-posedness of the 2-Wiener shared-noise 6D coupled model `\eqref{lineal6d}`
(`main.tex:789-803, 851-856`)**: on any horizon $[0, T]$, `\eqref{lineal6d}` driven by two shared
independent Wiener processes $W^1, W^2$ admits a pathwise unique strong $L^2$ solution remaining
$P$-almost surely in $\mathcal{R} \times \mathcal{R}$. -/
theorem CoupledICCParams.exists_unique_sharedStochasticSolutionOn (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (T : ℝ≥0)
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ} {K : ℝ}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₃_meas : Measurable G₃) (hG₄_meas : Measurable G₄)
    (hG_lip : ∀ n : ℕ, 1 ≤ n → ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ U V : EuclideanSpace ℝ (Fin 6),
      U ∈ coupledICCDomain → V ∈ coupledICCDomain → ‖U‖ ≤ n → ‖V‖ ≤ n →
        |G₁ U - G₁ V| ≤ L_g * ‖U - V‖ ∧ |G₂ U - G₂ V| ≤ L_g * ‖U - V‖ ∧
        |G₃ U - G₃ V| ≤ L_g * ‖U - V‖ ∧ |G₄ U - G₄ V| ≤ L_g * ‖U - V‖)
    (hG_growth : ∀ Ξ ∈ coupledICCDomain,
      (1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2))
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    (hΞ₀_meas : StronglyMeasurable[ℱ 0] Ξ₀)
    (hΞ₀_lp : MemLp Ξ₀ 2 P)
    (hΞ₀_dom : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    ∃ Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      p.IsSharedStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Ξ t ω ∈ coupledICCDomain) ∧
      ∀ (Ξ₀' : Ω → EuclideanSpace ℝ (Fin 6))
        (Ξ' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)),
        Ξ₀' =ᵐ[P] Ξ₀ → p.IsSharedStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀' Ξ' →
          ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ' t ω = Ξ t ω := by
  have hK_nn : 0 ≤ K := by
    have h0 := hG_growth 0 (by simp)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h0
    have hnn : 0 ≤ (1 / 2) * (G₁ 0) ^ 2 + (1 / 2) * p.ε * (G₂ 0) ^ 2 +
        (1 / 2) * (G₃ 0) ^ 2 + (1 / 2) * p.ε * (G₄ 0) ^ 2 := by
      have := p.hε; positivity
    exact hnn.trans h0
  let f_cl : ℝ≥0 → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun _ Ξ ↦ p.clampedDrift Ξ
  let σ_cl : Fin 2 → ℝ≥0 → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun k _ Ξ ↦ p.sharedDiffusionVec (G₁ ∘ coupledICCDomainProj) (G₂ ∘ coupledICCDomainProj)
      (G₃ ∘ coupledICCDomainProj) (G₄ ∘ coupledICCDomainProj) k Ξ
  have hproj_cont : Continuous coupledICCDomainProj := by
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous
    · exact ((EuclideanSpace.proj 2).continuous).max continuous_const
    · exact (EuclideanSpace.proj 3).continuous
    · exact (EuclideanSpace.proj 4).continuous
    · exact ((EuclideanSpace.proj 5).continuous).max continuous_const
  have hf_cl_meas : Measurable (Function.uncurry f_cl) :=
    p.continuous_clampedDrift.measurable.comp measurable_snd
  have hσ_unclamped_meas (k : Fin 2) :
      Measurable (Function.uncurry fun (_ : ℝ≥0) Ξ ↦ p.sharedDiffusionVec G₁ G₂ G₃ G₄ k Ξ) := by
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 6 ↦ ?_)
    fin_cases k <;> fin_cases i
    all_goals first
      | exact measurable_const
      | exact hG₁_meas.comp measurable_snd
      | exact measurable_const.mul (hG₂_meas.comp measurable_snd)
      | exact hG₃_meas.comp measurable_snd
      | exact measurable_const.mul (hG₄_meas.comp measurable_snd)
  have hσ_cl_meas (k : Fin 2) : Measurable (Function.uncurry (σ_cl k)) := by
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 6 ↦ ?_)
    fin_cases k <;> fin_cases i
    all_goals first
      | exact measurable_const
      | exact (hG₁_meas.comp hproj_cont.measurable).comp measurable_snd
      | exact measurable_const.mul ((hG₂_meas.comp hproj_cont.measurable).comp measurable_snd)
      | exact (hG₃_meas.comp hproj_cont.measurable).comp measurable_snd
      | exact measurable_const.mul ((hG₄_meas.comp hproj_cont.measurable).comp measurable_snd)
  have hLip_cl : ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ U V : EuclideanSpace ℝ (Fin 6),
      ‖U‖ ≤ n → ‖V‖ ≤ n →
        ‖f_cl t U - f_cl t V‖ ^ 2 + ∑ k : Fin 2, ‖σ_cl k t U - σ_cl k t V‖ ^ 2 ≤
          L ^ 2 * ‖U - V‖ ^ 2 := by
    intro n hn
    obtain ⟨L_f, _, hLf⟩ := p.clampedDrift_localLipschitz n
    obtain ⟨L_g, hLg_nn, hLg⟩ := hG_lip n hn
    let L_tot : ℝ := Real.sqrt (L_f ^ 2 + 2 * (1 + p.ε) * L_g ^ 2)
    refine ⟨L_tot, Real.sqrt_nonneg _, fun _ _ U V hU hV ↦ ?_⟩
    have hg_all := hLg (coupledICCDomainProj U) (coupledICCDomainProj V)
      (coupledICCDomainProj_mem U) (coupledICCDomainProj_mem V)
      ((norm_coupledICCDomainProj_le U).trans hU) ((norm_coupledICCDomainProj_le V).trans hV)
    have hproj_sub := norm_coupledICCDomainProj_sub_le U V
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _)
      (hg_all.1.trans (mul_le_mul_of_nonneg_left hproj_sub hLg_nn)) 2
    have hsq2 := pow_le_pow_left₀ (abs_nonneg _)
      (hg_all.2.1.trans (mul_le_mul_of_nonneg_left hproj_sub hLg_nn)) 2
    have hsq3 := pow_le_pow_left₀ (abs_nonneg _)
      (hg_all.2.2.1.trans (mul_le_mul_of_nonneg_left hproj_sub hLg_nn)) 2
    have hsq4 := pow_le_pow_left₀ (abs_nonneg _)
      (hg_all.2.2.2.trans (mul_le_mul_of_nonneg_left hproj_sub hLg_nn)) 2
    rw [sq_abs, mul_pow] at hsq1 hsq2 hsq3 hsq4
    have hσ_sum : ∑ k : Fin 2, ‖σ_cl k 0 U - σ_cl k 0 V‖ ^ 2 =
        (G₁ (coupledICCDomainProj U) - G₁ (coupledICCDomainProj V)) ^ 2 +
        p.ε * (G₂ (coupledICCDomainProj U) - G₂ (coupledICCDomainProj V)) ^ 2 +
        (G₃ (coupledICCDomainProj U) - G₃ (coupledICCDomainProj V)) ^ 2 +
        p.ε * (G₄ (coupledICCDomainProj U) - G₄ (coupledICCDomainProj V)) ^ 2 := by
      rw [Fin.sum_univ_two, norm_sq_fin6, norm_sq_fin6]
      dsimp only [σ_cl, CoupledICCParams.sharedDiffusionVec_zero,
        CoupledICCParams.sharedDiffusionVec_one, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Function.comp_apply]
      have hε_sq : (Real.sqrt p.ε) ^ 2 = p.ε := Real.sq_sqrt p.hε.le
      calc
        _ = (G₁ (coupledICCDomainProj U) - G₁ (coupledICCDomainProj V)) ^ 2 +
            (Real.sqrt p.ε) ^ 2 * (G₂ (coupledICCDomainProj U) - G₂ (coupledICCDomainProj V)) ^ 2 +
            (G₃ (coupledICCDomainProj U) - G₃ (coupledICCDomainProj V)) ^ 2 +
            (Real.sqrt p.ε) ^ 2 * (G₄ (coupledICCDomainProj U) - G₄ (coupledICCDomainProj V)) ^ 2 :=
          by ring
        _ = _ := by rw [hε_sq]
    have hLtot_sq : L_tot ^ 2 = L_f ^ 2 + 2 * (1 + p.ε) * L_g ^ 2 :=
      Real.sq_sqrt (by have := p.hε; positivity)
    change ‖p.clampedDrift U - p.clampedDrift V‖ ^ 2 +
      ∑ k : Fin 2, ‖σ_cl k 0 U - σ_cl k 0 V‖ ^ 2 ≤ L_tot ^ 2 * ‖U - V‖ ^ 2
    rw [hσ_sum, hLtot_sq]
    linarith [hLf U V hU hV, mul_le_mul_of_nonneg_left hsq2 p.hε.le,
      mul_le_mul_of_nonneg_left hsq4 p.hε.le]
  obtain ⟨K_f, hKf_nn, hKf⟩ := p.inner_clampedDrift_le
  have hMono_cl : ∀ t ≤ T, ∀ Ξ : EuclideanSpace ℝ (Fin 6),
      ⟪Ξ, f_cl t Ξ⟫_ℝ + (1 / 2) * ∑ k : Fin 2, ‖σ_cl k t Ξ‖ ^ 2 ≤
        (K_f + K) * (1 + ‖Ξ‖ ^ 2) := by
    intro _ _ Ξ
    have hσ_sum : (1 / 2) * ∑ k : Fin 2, ‖σ_cl k 0 Ξ‖ ^ 2 =
        (1 / 2) * (G₁ (coupledICCDomainProj Ξ)) ^ 2 +
        (1 / 2) * p.ε * (G₂ (coupledICCDomainProj Ξ)) ^ 2 +
        (1 / 2) * (G₃ (coupledICCDomainProj Ξ)) ^ 2 +
        (1 / 2) * p.ε * (G₄ (coupledICCDomainProj Ξ)) ^ 2 := by
      rw [Fin.sum_univ_two, norm_sq_fin6, norm_sq_fin6]
      dsimp only [σ_cl, CoupledICCParams.sharedDiffusionVec_zero,
        CoupledICCParams.sharedDiffusionVec_one, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Function.comp_apply]
      have hε_sq : (Real.sqrt p.ε) ^ 2 = p.ε := Real.sq_sqrt p.hε.le
      calc
        _ = (1 / 2) * (G₁ (coupledICCDomainProj Ξ)) ^ 2 +
            (1 / 2) * (Real.sqrt p.ε) ^ 2 * (G₂ (coupledICCDomainProj Ξ)) ^ 2 +
            (1 / 2) * (G₃ (coupledICCDomainProj Ξ)) ^ 2 +
            (1 / 2) * (Real.sqrt p.ε) ^ 2 * (G₄ (coupledICCDomainProj Ξ)) ^ 2 := by ring
        _ = _ := by rw [hε_sq]
    have hdiff_le : (1 / 2) * ∑ k : Fin 2, ‖σ_cl k 0 Ξ‖ ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2) := by
      rw [hσ_sum]
      exact (hG_growth _ (coupledICCDomainProj_mem Ξ)).trans
        (mul_le_mul_of_nonneg_left
          (by linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_coupledICCDomainProj_le Ξ) 2]) hK_nn)
    change ⟪Ξ, p.clampedDrift Ξ⟫_ℝ + (1 / 2) * ∑ k : Fin 2, ‖σ_cl k 0 Ξ‖ ^ 2 ≤
      (K_f + K) * (1 + ‖Ξ‖ ^ 2)
    linarith [hKf Ξ]
  obtain ⟨Ξ, hΞ_cl, hΞ_cl_uniq⟩ := exists_unique_isStrongItoSDESolutionOn_of_monotoneGrowth
    hB hcW T hf_cl_meas hσ_cl_meas hLip_cl (add_nonneg hKf_nn hK_nn) hMono_cl hΞ₀_meas hΞ₀_lp
  have hσ2_zero : ∀ (k : Fin 2) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 6)),
      (σ_cl k s v).ofLp 2 = 0 := by
    intro k s v; fin_cases k <;> simp [σ_cl]
  have hσ5_zero : ∀ (k : Fin 2) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 6)),
      (σ_cl k s v).ofLp 5 = 0 := by
    intro k s v; fin_cases k <;> simp [σ_cl]
  have hz₁_eq := hΞ_cl.ae_forall_le_drift_coord_eq_of_zero_diff hcW 2 hσ2_zero
  have hz₂_eq := hΞ_cl.ae_forall_le_drift_coord_eq_of_zero_diff hcW 5 hσ5_zero
  have hΞ_dom : ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ t ω ∈ coupledICCDomain := by
    filter_upwards [hΞ₀_dom, hΞ_cl.ae_continuous, hz₁_eq, hz₂_eq] with ω h0 hcΞ heq₁ heq₂ t ht
    have hc1 := ((calcium_nonneg_and_pos_of_variation_of_constants p.cell1Params
      ((EuclideanSpace.proj 0).continuous.comp hcΞ)
      ((EuclideanSpace.proj 2).continuous.comp hcΞ) heq₁).1 h0.1).1 t ht
    have hc2 := ((calcium_nonneg_and_pos_of_variation_of_constants p.cell2Params
      ((EuclideanSpace.proj 3).continuous.comp hcΞ)
      ((EuclideanSpace.proj 5).continuous.comp hcΞ) heq₂).1 h0.2).1 t ht
    exact ⟨hc1, hc2⟩
  have hΞ_sol : p.IsSharedStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ := by
    refine hΞ_cl.of_ae_forall_le_eq hcW hΞ_cl.isStronglyPredictable hΞ_cl.ae_continuous
      hσ_unclamped_meas ?_
    filter_upwards [hΞ_dom] with ω hdom t ht
    have hdt := hdom t ht
    have hproj := coupledICCDomainProj_eq_self hdt
    refine ⟨rfl, (CoupledICCParams.clampedDrift_eq_drift hdt).symm, fun k ↦ ?_⟩
    fin_cases k <;> simp [σ_cl, hproj]
  refine ⟨Ξ, hΞ_sol, hΞ_dom, fun Ξ₀' Ξ' hΞ₀' hΞ' ↦ ?_⟩
  have hΞ₀'_dom : ∀ᵐ ω ∂P, Ξ₀' ω ∈ coupledICCDomain := by
    filter_upwards [hΞ₀', hΞ₀_dom] with ω heq hdom; rwa [heq]
  have hΞ'_dom : ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ' t ω ∈ coupledICCDomain := by
    filter_upwards [(p.shared_calcium_positivity_on hcW hΞ').1 hΞ₀'_dom] with ω hω
    exact hω.1
  have hΞ'_cl : IsStrongItoSDESolutionOn hB T f_cl σ_cl Ξ₀' Ξ' := by
    refine hΞ'.of_ae_forall_le_eq hcW hΞ'.isStronglyPredictable hΞ'.ae_continuous hσ_cl_meas ?_
    filter_upwards [hΞ'_dom] with ω hdom t ht
    have hdt := hdom t ht
    have hproj := coupledICCDomainProj_eq_self hdt
    refine ⟨rfl, CoupledICCParams.clampedDrift_eq_drift hdt, fun k ↦ ?_⟩
    fin_cases k <;> simp [σ_cl, hproj]
  exact hΞ_cl_uniq Ξ₀' Ξ' hΞ₀' hΞ'_cl

/-- **Global $[0, \infty)$ well-posedness of the 2-Wiener shared-noise 6D coupled model
`\eqref{lineal6d}` (`main.tex:789-803, 851-856`)**: `\eqref{lineal6d}` driven by two shared
independent Wiener processes $W^1, W^2$ admits a pathwise unique global strong $L^2$ solution on
$[0, \infty)$ remaining $P$-almost surely in $\mathcal{R} \times \mathcal{R}$. -/
theorem CoupledICCParams.exists_unique_sharedStochasticSolution (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ} {K : ℝ}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₃_meas : Measurable G₃) (hG₄_meas : Measurable G₄)
    (hG_lip : ∀ n : ℕ, 1 ≤ n → ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ U V : EuclideanSpace ℝ (Fin 6),
      U ∈ coupledICCDomain → V ∈ coupledICCDomain → ‖U‖ ≤ n → ‖V‖ ≤ n →
        |G₁ U - G₁ V| ≤ L_g * ‖U - V‖ ∧ |G₂ U - G₂ V| ≤ L_g * ‖U - V‖ ∧
        |G₃ U - G₃ V| ≤ L_g * ‖U - V‖ ∧ |G₄ U - G₄ V| ≤ L_g * ‖U - V‖)
    (hG_growth : ∀ Ξ ∈ coupledICCDomain,
      (1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2))
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    (hΞ₀_meas : StronglyMeasurable[ℱ 0] Ξ₀)
    (hΞ₀_lp : MemLp Ξ₀ 2 P)
    (hΞ₀_dom : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    ∃ Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      p.IsSharedStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ t ω ∈ coupledICCDomain) ∧
      ∀ (Ξ₀' : Ω → EuclideanSpace ℝ (Fin 6))
        (Ξ' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)),
        Ξ₀' =ᵐ[P] Ξ₀ → p.IsSharedStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀' Ξ' →
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ' t ω = Ξ t ω := by
  have hex (N : ℕ) := p.exists_unique_sharedStochasticSolutionOn hB hcW (N + 1 : ℝ≥0)
    hG₁_meas hG₂_meas hG₃_meas hG₄_meas hG_lip hG_growth hΞ₀_meas hΞ₀_lp hΞ₀_dom
  choose Ξseq hΞseq_sol _ hΞseq_uniq using hex
  let Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6) := fun t ω ↦ Ξseq ⌊(t : ℝ)⌋₊ t ω
  have hfst : @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable _ Prod.fst :=
    (StronglyAdapted.isStronglyPredictable_of_continuous
      (ℱ := ℱ) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_id)).measurable
  have hΞ_pred : IsStronglyPredictable ℱ Ξ := by
    have hidx (N : ℕ) :
        MeasurableSet[ℱ.predictable] ((fun q : ℝ≥0 × Ω ↦ ⌊(q.1 : ℝ)⌋₊) ⁻¹' {N}) := by
      have hpre : ((fun q : ℝ≥0 × Ω ↦ ⌊(q.1 : ℝ)⌋₊) ⁻¹' {N}) =
          Prod.fst ⁻¹' Set.Ico (N : ℝ≥0) (N + 1 : ℝ≥0) := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
          Nat.floor_eq_iff (NNReal.coe_nonneg t)]
        exact_mod_cast Iff.rfl
      rw [hpre]
      exact hfst measurableSet_Ico
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hset : (Function.uncurry Ξ) ⁻¹' S =
        ⋃ N : ℕ, ((fun q : ℝ≥0 × Ω ↦ ⌊(q.1 : ℝ)⌋₊) ⁻¹' {N}) ∩
          (Function.uncurry (Ξseq N) ⁻¹' S) := by ext q; simp [Ξ, Function.uncurry]
    rw [hset]
    exact MeasurableSet.iUnion fun N ↦
      (hidx N).inter ((hΞseq_sol N).isStronglyPredictable.measurable hS)
  have hcoh_pair (N M : ℕ) :
      ∀ᵐ ω ∂P, N ≤ M → ∀ t ≤ (N + 1 : ℝ≥0), Ξseq M t ω = Ξseq N t ω := by
    by_cases hNM : N ≤ M
    · have hle : (N + 1 : ℝ≥0) ≤ (M + 1 : ℝ≥0) := by exact_mod_cast Nat.add_le_add_right hNM 1
      filter_upwards [hΞseq_uniq N Ξ₀ (Ξseq M) EventuallyEq.rfl
        ((hΞseq_sol M).mono_horizon hcW hle)] with ω hω _
      exact hω
    · exact .of_forall fun _ h ↦ (hNM h).elim
  have hcoh : ∀ᵐ ω ∂P, (∀ (N : ℕ), Continuous (fun t ↦ Ξseq N t ω)) ∧
      ∀ (M : ℕ), ∀ t ≤ (M + 1 : ℝ≥0), Ξ t ω = Ξseq M t ω := by
    filter_upwards [ae_all_iff.mpr fun N ↦ (hΞseq_sol N).ae_continuous,
      ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun M ↦ hcoh_pair N M] with ω hc hpair
    refine ⟨hc, fun M t htM ↦ ?_⟩
    dsimp only [Ξ]
    have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    rcases le_total ⌊(t : ℝ)⌋₊ M with hNM | hMN
    · exact (hpair ⌊(t : ℝ)⌋₊ M hNM t ht_le).symm
    · exact hpair M ⌊(t : ℝ)⌋₊ hMN t htM
  have hΞ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Ξ t ω) := by
    filter_upwards [hcoh] with ω ⟨hc, heq⟩
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    let M := ⌊(t₀ : ℝ)⌋₊
    have ht₀_lt : t₀ < (M + 1 : ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one (t₀ : ℝ))
    have hev : (fun t ↦ Ξ t ω) =ᶠ[𝓝 t₀] (fun t ↦ Ξseq M t ω) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht₀_lt) fun t ht ↦ heq M t (le_of_lt ht)
    exact (hc M).continuousAt.congr hev.symm
  have hσ_meas (k : Fin 2) :
      Measurable (Function.uncurry fun (_ : ℝ≥0) Ξ ↦ p.sharedDiffusionVec G₁ G₂ G₃ G₄ k Ξ) := by
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 6 ↦ ?_)
    fin_cases k <;> fin_cases i
    all_goals first
      | exact measurable_const
      | exact hG₁_meas.comp measurable_snd
      | exact measurable_const.mul (hG₂_meas.comp measurable_snd)
      | exact hG₃_meas.comp measurable_snd
      | exact measurable_const.mul (hG₄_meas.comp measurable_snd)
  have hΞ_sol : p.IsSharedStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ := by
    intro T
    let M := ⌊(T : ℝ)⌋₊
    have hTM : T ≤ (M + 1 : ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one (T : ℝ)).le
    refine ((hΞseq_sol M).mono_horizon hcW hTM).of_ae_forall_le_eq hcW hΞ_pred hΞ_cont
      hσ_meas ?_
    filter_upwards [hcoh] with ω ⟨_, heq⟩ t htT
    have heqt := heq M t (htT.trans hTM)
    exact ⟨heqt, by rw [heqt], fun _ ↦ by rw [heqt]⟩
  have hΞ_dom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ t ω ∈ coupledICCDomain := by
    filter_upwards [p.shared_calcium_positivity_global hcW hΞ_sol hΞ₀_dom] with ω hω
    exact hω.1
  refine ⟨Ξ, hΞ_sol, hΞ_dom, fun Ξ₀' Ξ' hΞ₀' hΞ' ↦ ?_⟩
  have hN_eq (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N + 1 : ℝ≥0), Ξ' t ω = Ξ t ω := by
    filter_upwards [hΞseq_uniq N Ξ₀' Ξ' hΞ₀' (hΞ' (N + 1 : ℝ≥0)), hcoh] with ω h1 ⟨_, h2⟩ t ht
    exact (h1 t ht).trans (h2 N t ht).symm
  filter_upwards [ae_all_iff.mpr hN_eq] with ω hω t
  have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
    exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
  exact hω ⌊(t : ℝ)⌋₊ t ht_le

private lemma linearCoupledICCNoise_meas_and_localLip (σ₁ σ₂ σ₃ σ₄ σ₅ : ℝ) :
    Measurable (linearCoupledICCNoise1 σ₁ σ₂) ∧
    Measurable (linearCoupledICCNoise2 σ₃ σ₄ σ₅) ∧
    Measurable (linearCoupledICCNoise3 σ₁ σ₂) ∧
    Measurable (linearCoupledICCNoise4 σ₃ σ₄ σ₅) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ U V : EuclideanSpace ℝ (Fin 6),
      U ∈ coupledICCDomain → V ∈ coupledICCDomain → ‖U‖ ≤ n → ‖V‖ ≤ n →
        |linearCoupledICCNoise1 σ₁ σ₂ U - linearCoupledICCNoise1 σ₁ σ₂ V| ≤ L_g * ‖U - V‖ ∧
        |linearCoupledICCNoise2 σ₃ σ₄ σ₅ U - linearCoupledICCNoise2 σ₃ σ₄ σ₅ V| ≤
          L_g * ‖U - V‖ ∧
        |linearCoupledICCNoise3 σ₁ σ₂ U - linearCoupledICCNoise3 σ₁ σ₂ V| ≤ L_g * ‖U - V‖ ∧
        |linearCoupledICCNoise4 σ₃ σ₄ σ₅ U - linearCoupledICCNoise4 σ₃ σ₄ σ₅ V| ≤
          L_g * ‖U - V‖) := by
  have hg1_cont : Continuous (linearCoupledICCNoise1 σ₁ σ₂) :=
    (continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      (continuous_const.mul (EuclideanSpace.proj 1).continuous)
  have hg2_cont : Continuous (linearCoupledICCNoise2 σ₃ σ₄ σ₅) :=
    ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      (continuous_const.mul (EuclideanSpace.proj 1).continuous)).add
      (continuous_const.mul ((EuclideanSpace.proj 0).continuous.sub
        (EuclideanSpace.proj 3).continuous))
  have hg3_cont : Continuous (linearCoupledICCNoise3 σ₁ σ₂) :=
    (continuous_const.mul (EuclideanSpace.proj 3).continuous).add
      (continuous_const.mul (EuclideanSpace.proj 4).continuous)
  have hg4_cont : Continuous (linearCoupledICCNoise4 σ₃ σ₄ σ₅) :=
    ((continuous_const.mul (EuclideanSpace.proj 3).continuous).add
      (continuous_const.mul (EuclideanSpace.proj 4).continuous)).add
      (continuous_const.mul ((EuclideanSpace.proj 3).continuous.sub
        (EuclideanSpace.proj 0).continuous))
  refine ⟨hg1_cont.measurable, hg2_cont.measurable, hg3_cont.measurable,
    hg4_cont.measurable, fun _ _ ↦ ?_⟩
  refine ⟨|σ₁| + |σ₂| + |σ₃| + |σ₄| + 2 * |σ₅|, by positivity, fun u v _ _ _ _ ↦ ?_⟩
  have hcoord (i : Fin 6) : |u.ofLp i - v.ofLp i| ≤ ‖u - v‖ := by
    have hsq : ((u - v).ofLp i) ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ((u - v).ofLp j)) (Finset.mem_univ i)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (u - v))]
    exact Real.sqrt_le_sqrt hsq
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h3 := hcoord 3
  have h4 := hcoord 4
  have h03 : |(u.ofLp 0 - u.ofLp 3) - (v.ofLp 0 - v.ofLp 3)| ≤ 2 * ‖u - v‖ := by
    rw [show (u.ofLp 0 - u.ofLp 3) - (v.ofLp 0 - v.ofLp 3) =
      (u.ofLp 0 - v.ofLp 0) - (u.ofLp 3 - v.ofLp 3) by ring]
    linarith [abs_sub (u.ofLp 0 - v.ofLp 0) (u.ofLp 3 - v.ofLp 3)]
  have h30 : |(u.ofLp 3 - u.ofLp 0) - (v.ofLp 3 - v.ofLp 0)| ≤ 2 * ‖u - v‖ := by
    rw [show (u.ofLp 3 - u.ofLp 0) - (v.ofLp 3 - v.ofLp 0) =
      (u.ofLp 3 - v.ofLp 3) - (u.ofLp 0 - v.ofLp 0) by ring]
    linarith [abs_sub (u.ofLp 3 - v.ofLp 3) (u.ofLp 0 - v.ofLp 0)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show linearCoupledICCNoise1 σ₁ σ₂ u - linearCoupledICCNoise1 σ₁ σ₂ v =
      σ₁ * (u.ofLp 0 - v.ofLp 0) + σ₂ * (u.ofLp 1 - v.ofLp 1) by simp; ring]
    have ht1 : |σ₁ * (u.ofLp 0 - v.ofLp 0)| ≤ |σ₁| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
    have ht2 : |σ₂ * (u.ofLp 1 - v.ofLp 1)| ≤ |σ₂| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hrest : 0 ≤ (|σ₃| + |σ₄| + 2 * |σ₅|) * ‖u - v‖ :=
      mul_nonneg (by positivity) (norm_nonneg _)
    linarith [abs_add_le (σ₁ * (u.ofLp 0 - v.ofLp 0)) (σ₂ * (u.ofLp 1 - v.ofLp 1))]
  · rw [show linearCoupledICCNoise2 σ₃ σ₄ σ₅ u - linearCoupledICCNoise2 σ₃ σ₄ σ₅ v =
      (σ₃ * (u.ofLp 0 - v.ofLp 0) + σ₄ * (u.ofLp 1 - v.ofLp 1)) +
        σ₅ * ((u.ofLp 0 - u.ofLp 3) - (v.ofLp 0 - v.ofLp 3)) by simp; ring]
    have ht3 : |σ₃ * (u.ofLp 0 - v.ofLp 0)| ≤ |σ₃| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
    have ht4 : |σ₄ * (u.ofLp 1 - v.ofLp 1)| ≤ |σ₄| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have ht5 : |σ₅ * ((u.ofLp 0 - u.ofLp 3) - (v.ofLp 0 - v.ofLp 3))| ≤
        2 * |σ₅| * ‖u - v‖ := by
      rw [abs_mul]
      calc |σ₅| * |(u.ofLp 0 - u.ofLp 3) - (v.ofLp 0 - v.ofLp 3)| ≤
            |σ₅| * (2 * ‖u - v‖) := mul_le_mul_of_nonneg_left h03 (abs_nonneg _)
        _ = 2 * |σ₅| * ‖u - v‖ := by ring
    have h12 : 0 ≤ (|σ₁| + |σ₂|) * ‖u - v‖ := mul_nonneg (by positivity) (norm_nonneg _)
    have hab1 := abs_add_le
      (σ₃ * (u.ofLp 0 - v.ofLp 0) + σ₄ * (u.ofLp 1 - v.ofLp 1))
      (σ₅ * ((u.ofLp 0 - u.ofLp 3) - (v.ofLp 0 - v.ofLp 3)))
    have hab2 := abs_add_le (σ₃ * (u.ofLp 0 - v.ofLp 0)) (σ₄ * (u.ofLp 1 - v.ofLp 1))
    linarith
  · rw [show linearCoupledICCNoise3 σ₁ σ₂ u - linearCoupledICCNoise3 σ₁ σ₂ v =
      σ₁ * (u.ofLp 3 - v.ofLp 3) + σ₂ * (u.ofLp 4 - v.ofLp 4) by simp; ring]
    have ht1 : |σ₁ * (u.ofLp 3 - v.ofLp 3)| ≤ |σ₁| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have ht2 : |σ₂ * (u.ofLp 4 - v.ofLp 4)| ≤ |σ₂| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    have hrest : 0 ≤ (|σ₃| + |σ₄| + 2 * |σ₅|) * ‖u - v‖ :=
      mul_nonneg (by positivity) (norm_nonneg _)
    linarith [abs_add_le (σ₁ * (u.ofLp 3 - v.ofLp 3)) (σ₂ * (u.ofLp 4 - v.ofLp 4))]
  · rw [show linearCoupledICCNoise4 σ₃ σ₄ σ₅ u - linearCoupledICCNoise4 σ₃ σ₄ σ₅ v =
      (σ₃ * (u.ofLp 3 - v.ofLp 3) + σ₄ * (u.ofLp 4 - v.ofLp 4)) +
        σ₅ * ((u.ofLp 3 - u.ofLp 0) - (v.ofLp 3 - v.ofLp 0)) by simp; ring]
    have ht3 : |σ₃ * (u.ofLp 3 - v.ofLp 3)| ≤ |σ₃| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have ht4 : |σ₄ * (u.ofLp 4 - v.ofLp 4)| ≤ |σ₄| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    have ht5 : |σ₅ * ((u.ofLp 3 - u.ofLp 0) - (v.ofLp 3 - v.ofLp 0))| ≤
        2 * |σ₅| * ‖u - v‖ := by
      rw [abs_mul]
      calc |σ₅| * |(u.ofLp 3 - u.ofLp 0) - (v.ofLp 3 - v.ofLp 0)| ≤
            |σ₅| * (2 * ‖u - v‖) := mul_le_mul_of_nonneg_left h30 (abs_nonneg _)
        _ = 2 * |σ₅| * ‖u - v‖ := by ring
    have h12 : 0 ≤ (|σ₁| + |σ₂|) * ‖u - v‖ := mul_nonneg (by positivity) (norm_nonneg _)
    have hab1 := abs_add_le
      (σ₃ * (u.ofLp 3 - v.ofLp 3) + σ₄ * (u.ofLp 4 - v.ofLp 4))
      (σ₅ * ((u.ofLp 3 - u.ofLp 0) - (v.ofLp 3 - v.ofLp 0)))
    have hab2 := abs_add_le (σ₃ * (u.ofLp 3 - v.ofLp 3)) (σ₄ * (u.ofLp 4 - v.ofLp 4))
    linarith

/-- **Well-posedness of the 4-Wiener linear coupled stochastic ICC model**: applying
`CoupledICCParams.exists_unique_stochasticSolution` and
`CoupledICCParams.linearCoupledICCNoise_growth` yields global strong existence and pathwise
uniqueness on $[0, \infty)$ in $\mathcal{R} \times \mathcal{R}$. -/
theorem CoupledICCParams.exists_unique_linearStochasticSolution (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (σ₁ σ₂ σ₃ σ₄ σ₅ : ℝ)
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    (hΞ₀_meas : StronglyMeasurable[ℱ 0] Ξ₀)
    (hΞ₀_lp : MemLp Ξ₀ 2 P)
    (hΞ₀_dom : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    ∃ Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      p.IsStochasticSolution hB
        (linearCoupledICCNoise1 σ₁ σ₂) (linearCoupledICCNoise2 σ₃ σ₄ σ₅)
        (linearCoupledICCNoise3 σ₁ σ₂) (linearCoupledICCNoise4 σ₃ σ₄ σ₅) Ξ₀ Ξ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ t ω ∈ coupledICCDomain) ∧
      ∀ (Ξ₀' : Ω → EuclideanSpace ℝ (Fin 6))
        (Ξ' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)),
        Ξ₀' =ᵐ[P] Ξ₀ →
          p.IsStochasticSolution hB
            (linearCoupledICCNoise1 σ₁ σ₂) (linearCoupledICCNoise2 σ₃ σ₄ σ₅)
            (linearCoupledICCNoise3 σ₁ σ₂) (linearCoupledICCNoise4 σ₃ σ₄ σ₅) Ξ₀' Ξ' →
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ' t ω = Ξ t ω := by
  obtain ⟨hg1, hg2, hg3, hg4, hg_lip⟩ := linearCoupledICCNoise_meas_and_localLip σ₁ σ₂ σ₃ σ₄ σ₅
  exact p.exists_unique_stochasticSolution hB hcW hg1 hg2 hg3 hg4 hg_lip
    (fun Ξ _ ↦ p.linearCoupledICCNoise_growth σ₁ σ₂ σ₃ σ₄ σ₅ Ξ) hΞ₀_meas hΞ₀_lp hΞ₀_dom

/-- **Well-posedness of the 2-Wiener linear coupled stochastic ICC model `\eqref{lineal6d}`
(`main.tex:789-803, 851-856`)**: applying `CoupledICCParams.exists_unique_sharedStochasticSolution`
and `CoupledICCParams.linearCoupledICCNoise_growth` yields global strong existence and pathwise
uniqueness on $[0, \infty)$ in $\mathcal{R} \times \mathcal{R}$. -/
theorem CoupledICCParams.exists_unique_linearSharedStochasticSolution (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (σ₁ σ₂ σ₃ σ₄ σ₅ : ℝ)
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    (hΞ₀_meas : StronglyMeasurable[ℱ 0] Ξ₀)
    (hΞ₀_lp : MemLp Ξ₀ 2 P)
    (hΞ₀_dom : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    ∃ Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      p.IsSharedStochasticSolution hB
        (linearCoupledICCNoise1 σ₁ σ₂) (linearCoupledICCNoise2 σ₃ σ₄ σ₅)
        (linearCoupledICCNoise3 σ₁ σ₂) (linearCoupledICCNoise4 σ₃ σ₄ σ₅) Ξ₀ Ξ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ t ω ∈ coupledICCDomain) ∧
      ∀ (Ξ₀' : Ω → EuclideanSpace ℝ (Fin 6))
        (Ξ' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)),
        Ξ₀' =ᵐ[P] Ξ₀ →
          p.IsSharedStochasticSolution hB
            (linearCoupledICCNoise1 σ₁ σ₂) (linearCoupledICCNoise2 σ₃ σ₄ σ₅)
            (linearCoupledICCNoise3 σ₁ σ₂) (linearCoupledICCNoise4 σ₃ σ₄ σ₅) Ξ₀' Ξ' →
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ' t ω = Ξ t ω := by
  obtain ⟨hg1, hg2, hg3, hg4, hg_lip⟩ := linearCoupledICCNoise_meas_and_localLip σ₁ σ₂ σ₃ σ₄ σ₅
  exact p.exists_unique_sharedStochasticSolution hB hcW hg1 hg2 hg3 hg4 hg_lip
    (fun Ξ _ ↦ p.linearCoupledICCNoise_growth σ₁ σ₂ σ₃ σ₄ σ₅ Ξ) hΞ₀_meas hΞ₀_lp hΞ₀_dom

end

end

end Papers.arxiv_2609_13213
