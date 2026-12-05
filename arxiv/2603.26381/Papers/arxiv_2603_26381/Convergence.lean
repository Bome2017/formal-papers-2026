module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_26381.OneStepEstimates

/-!
# Exponential Convergence of ABNKAm and Safeguarded Hybrid ABNKAm

This module formalizes the finite-horizon, global, and regime-wise asymptotic exponential
convergence theorems for the ideal adaptive momentum scheme (`abnkamIdealSeq`) and the
safeguarded hybrid adaptive momentum scheme (`abnkamHybridSeq`), building on the one-step descent
estimates in `OneStepEstimates.lean`.

## Main declarations

- `NonlinearKaczmarz.abnkamIdealSeq_converges_upto`,
  `NonlinearKaczmarz.abnkamIdealSeq_converges`,
  `NonlinearKaczmarz.abnkamIdealSeq_converges_upto_of_blockKer`,
  `NonlinearKaczmarz.abnkamIdealSeq_converges_of_blockKer`: finite-horizon and global exponential
  convergence of the ideal adaptive momentum scheme with rate `q < d^2 < d < 1`.
- `NonlinearKaczmarz.abnkamHybridSeq_converges_upto`,
  `NonlinearKaczmarz.abnkamHybridSeq_converges`,
  `NonlinearKaczmarz.abnkamHybridSeq_converges_upto_of_blockKer`,
  `NonlinearKaczmarz.abnkamHybridSeq_converges_of_blockKer`,
  `NonlinearKaczmarz.abnkamHybridSeq_asymptotic_rates`,
  `NonlinearKaczmarz.abnkamHybridSeq_eq_abnkSeq_of_forall_fallback`: finite-horizon, global, and
  regime-wise asymptotic convergence of the safeguarded hybrid scheme and fallback degeneration to
  the momentum-free ABNK sequence.

## Source correspondence

- `ex_article.tex` (`arXiv:2603.26381v1`):
  - `\label{th:ideal}` (and rate comparison on lines 732–739):
    `NonlinearKaczmarz.abnkamIdealSeq_converges_upto`,
    `NonlinearKaczmarz.abnkamIdealSeq_converges`,
    `NonlinearKaczmarz.abnkamIdealSeq_converges_upto_of_blockKer`,
    `NonlinearKaczmarz.abnkamIdealSeq_converges_of_blockKer`.
  - `\label{thm:them2}` (and fallback discussion on lines 961–964):
    `NonlinearKaczmarz.abnkamHybridSeq_converges_upto`,
    `NonlinearKaczmarz.abnkamHybridSeq_converges`,
    `NonlinearKaczmarz.abnkamHybridSeq_converges_upto_of_blockKer`,
    `NonlinearKaczmarz.abnkamHybridSeq_converges_of_blockKer`,
    `NonlinearKaczmarz.abnkamHybridSeq_asymptotic_rates`,
    `NonlinearKaczmarz.abnkamHybridSeq_eq_abnkSeq_of_forall_fallback`.

## Formalization notes

- `\label{th:ideal}` and `\label{thm:them2}` apply the factor `1 / (1 + η^2)` from `\label{le:cy}`
  together with `κ(F'_{J_k}(x_k))` under `ker(F'(x_*)) ⊆ ker(F'(x))`, and eq. `(723–725)` writes
  `(ker F'(x_k))ᗮ ⊆ (ker F'(x_*))ᗮ` alongside coercivity of `F'(x_k)` on
  `x_k - x_* ∈ (ker F'(x_*))ᗮ`. Full-Jacobian versions assume `ker(F'(x_*)) = ker(F'(x))`
  (giving both `(ker F'(x_k))ᗮ = (ker F'(x_*))ᗮ` and `R`-scaled coercivity), while block-kernel
  versions keep `ker(F'(x_*)) ⊆ ker(F'(x))` alongside `x_k - x_* ∈ (ker F'_{J_k}(x_k))ᗮ` and
  `κ(F'_{J_k}(x_k)) ≤ K`.
- In `\label{thm:them2}`, the threshold constants from `Parameters.lean` (`epsZero`, `boundC1`,
  `boundC4Repaired`) and shifted coefficient `hybridCoeffA1` ensure `q < d^2 < 1` and
  `b_3 + ξ < 1`, condition `(C1)` is guarded by `F(x_k) ≠ 0` and `(C3)` by
  `isMomentumActive`, and `b_1` uses `γ` (correcting the `\delta` typo on lines 658, 696, 875,
  911, and 931 of `ex_article.tex`).
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### 1. Exponential Convergence of the Ideal Adaptive Momentum Scheme -/
section IdealConvergence

variable {n m : ℕ}

private lemma one_le_fullBlockScale {m : ℕ} {θ η : ℝ} (hm : 0 < m) (hη : 0 < η) (hθ : 0 < θ) :
    1 ≤ fullBlockScale m θ η := by
  have hm1 : 0 ≤ (m : ℝ) - 1 := by
    have hcard : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [fullBlockScale_def]
  exact one_le_mul_of_one_le_of_one_le (by linarith [mul_nonneg hm1 hθ.le]) (by nlinarith)

private lemma abnkWorstRate_chain {η R K : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R) (hK : 1 ≤ K) :
    abnkWorstRate η R ^ 2 < abnkWorstRate η R ∧
      abnkWorstRate η R ≤ abnkContractionRate η R K ∧ abnkWorstRate η R < 1 := by
  have hd := abnkWorstRate_bounds hη₀ hη hR hstrict
  refine ⟨by nlinarith [hd.1, hd.2], ?_, hd.2⟩
  rw [abnkWorstRate_def, abnkContractionRate_def]
  have h12η : 0 ≤ 1 - 2 * η := by linarith
  have hRK : R ≤ R * K ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
  linarith [div_le_div_of_nonneg_left h12η (by linarith : 0 < R) hRK]

private lemma mem_balls_of_norm_sq_le_four_mul
    {x₀ x_star y : EuclideanSpace ℝ (Fin n)} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hx₀_q : x₀ ∈ Metric.ball x_star (δ₀ / 4))
    (hsub_ball : Metric.ball x_star (δ₀ / 2) ⊆ Metric.ball x₀ δ₀)
    (hle : ‖y - x_star‖ ^ 2 ≤ 4 * ‖x₀ - x_star‖ ^ 2) :
    y ∈ Metric.ball x_star (δ₀ / 2) ∧ y ∈ Metric.ball x₀ δ₀ := by
  have hy_half : y ∈ Metric.ball x_star (δ₀ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hx₀_lt : ‖x₀ - x_star‖ < δ₀ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀_q
    have hsq_lt : ‖y - x_star‖ ^ 2 < (δ₀ / 2) ^ 2 := by nlinarith [norm_nonneg (x₀ - x_star)]
    nlinarith [norm_nonneg (y - x_star)]
  exact ⟨hy_half, hsub_ball hy_half⟩

private lemma abnkamIdealStep_two_step_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ x_prev x x_star : EuclideanSpace ℝ (Fin n)}
    {δ₀ η θ R γ K β_max : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (hθ_le : θ ≤ 1)
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0)
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1) (hΔ : abnkamDelta F θ x_prev x ≠ 0)
    (hβ : 0 < abnkamBeta F θ x_prev x ∧ abnkamBeta F θ x_prev x < β_max)
    (hsin : Real.sin (vecAngle (blockGrad F (greedyBlock F θ x) x) (x - x_prev)) ^ 2 ≤ γ)
    (hratio : (1 / (R * K ^ 2)) * ‖x - x_star‖ ^ 2 ≤
      blockResidualNormSq F (greedyBlock F θ x) x /
        ‖restrictRows (jacobianMatrix F x) (greedyBlock F θ x)‖ ^ 2) :
    ‖abnkamIdealStep F θ x_prev x - x_star‖ ^ 2 ≤
      idealCoeffB1 η R γ K β_max * ‖x - x_star‖ ^ 2 +
        idealCoeffB2 β_max * ‖x_prev - x_star‖ ^ 2 := by
  set β := abnkamBeta F θ x_prev x
  have hest := abnkamIdealStep_norm_sq_sub_le_sin h hθ_le hx hxs hFxs hΔ hβ.1.le hsin hγ_le1
  have h12ηγ : 0 ≤ (1 - 2 * η * γ) / γ ^ 2 :=
    div_nonneg (by nlinarith [h.η_nonneg, h.η_lt_half]) (sq_pos_of_pos hγ_pos).le
  have hmul_desc := mul_le_mul_of_nonneg_left hratio h12ηγ
  have hc_eq : ((1 - 2 * η * γ) / γ ^ 2) * ((1 / (R * K ^ 2)) * ‖x - x_star‖ ^ 2) =
      momentumGain η R γ K * ‖x - x_star‖ ^ 2 := by rw [momentumGain_def]; ring
  have hm1 : (1 + 3 * β + 2 * β ^ 2) * ‖x - x_star‖ ^ 2 ≤
      (1 + 3 * β_max + 2 * β_max ^ 2) * ‖x - x_star‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [hβ.1, hβ.2]) (sq_nonneg _)
  have hm2 : (2 * β ^ 2 + β) * ‖x_prev - x_star‖ ^ 2 ≤
      (2 * β_max ^ 2 + β_max) * ‖x_prev - x_star‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [hβ.1, hβ.2]) (sq_nonneg _)
  dsimp only at hest; rw [idealCoeffB1_def, idealCoeffB2_def]; linarith

private abbrev IdealConvPost
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) (δ₀ η θ R γ K β_max : ℝ) (N : ℕ) : Prop :=
  (∀ k ≤ N + 1, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
      abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
      abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
    (∀ k, 1 ≤ k → k ≤ N →
      ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤
        momentumRate (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max) ^ k *
          (1 + momentumAux (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max)) *
          ‖x₀ - x_star‖ ^ 2) ∧
    idealCoeffB1 η R γ K β_max + idealCoeffB2 β_max ≤
      momentumRate (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max) ∧
    momentumRate (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max) < abnkWorstRate η R ^ 2 ∧
    abnkWorstRate η R ^ 2 < abnkWorstRate η R ∧
    abnkWorstRate η R ≤ abnkContractionRate η R K ∧ abnkWorstRate η R < 1

private theorem abnkamIdealSeq_converges_core
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ R γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hθ_le : θ ≤ 1) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η R γ K)
    (hΔ : ∀ j, 1 ≤ j → j ≤ N →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hβ : ∀ j, 1 ≤ j → j ≤ N →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hsin : ∀ j, 1 ≤ j → j ≤ N →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ)
    (hdesc : ∀ j, 1 ≤ j → j ≤ N →
      abnkamIdealSeq F θ x₀ j ∈ Metric.ball x_star (δ₀ / 2) →
      abnkamIdealSeq F θ x₀ j ∈ Metric.ball x₀ δ₀ →
      abnkamIdealSeq F θ x₀ j - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ →
      F (abnkamIdealSeq F θ x₀ j) ≠ 0 →
      (1 / (R * K ^ 2)) * ‖abnkamIdealSeq F θ x₀ j - x_star‖ ^ 2 ≤
        blockResidualNormSq F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))
          (abnkamIdealSeq F θ x₀ j) /
          ‖restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
            (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))‖ ^ 2) :
    IdealConvPost F x₀ x_star δ₀ η θ R γ K β_max N := by
  set x := abnkamIdealSeq F θ x₀; set E : ℕ → ℝ := fun k ↦ ‖x k - x_star‖ ^ 2
  set d := abnkWorstRate η R; set b₁ := idealCoeffB1 η R γ K β_max; set b₂ := idealCoeffB2 β_max
  set q := momentumRate b₁ b₂; set ξ := momentumAux b₁ b₂
  have hcoeff := ideal_coeff_properties h.η_nonneg h.η_lt_half hR hstrict hγ_gt hγ_lt
    hK_ge hK_lt hβ_pos hβ_lt
  dsimp only at hcoeff; rw [← idealCoeffB1_def η R γ K β_max, ← idealCoeffB2_def β_max] at hcoeff
  obtain ⟨hx₀_q, hsub_ball, hx₀_inv, hE1_le, hx₁_inv⟩ := init_balls_and_abnkStep h θ hxs hker
  have hE1_E0 : E 1 ≤ E 0 := by
    dsimp [E, x]; rw [abnkamIdealSeq_one, abnkamIdealSeq_zero]; exact hE1_le
  have hγ_lt1 : γ < 1 := hγ_lt.trans (epsZero_lt_one h.η_nonneg h.η_lt_half hR hstrict)
  have hγ_pos : 0 < γ := by linarith [epsZero_pos h.η_nonneg h.η_lt_half hR]
  have hmain : ∀ M ≤ N,
      (∀ k ≤ M + 1, x k ∈ Metric.ball x_star (δ₀ / 2) ∧ x k ∈ Metric.ball x₀ δ₀ ∧
        x k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ j, 1 ≤ j → j ≤ M → E (j + 1) ≤ b₁ * E j + b₂ * E (j - 1)) := by
    intro M hMN; induction M with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun j hj1 hj0 ↦ False.elim (by omega)⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · dsimp [x]; rw [abnkamIdealSeq_zero]; exact hx₀_inv
      · dsimp [x]; rw [abnkamIdealSeq_one]; exact hx₁_inv
    | succ M ih =>
      have ihM := ih (Nat.le_of_succ_le hMN); have hM1_pos : 1 ≤ M + 1 := Nat.succ_pos M
      have ih_cur := ihM.1 (M + 1) le_rfl
      have hΔM : abnkamDelta F θ (x M) (x (M + 1)) ≠ 0 := hΔ (M + 1) hM1_pos hMN
      have hFM : F (x (M + 1)) ≠ 0 := (blockResidualNormSq_pos_of_abnkamDelta_ne_zero hθ_le hΔM).1
      have hrec_step : E (M + 2) ≤ b₁ * E (M + 1) + b₂ * E M := by
        dsimp [E, x]; rw [abnkamIdealSeq_add_two]
        exact abnkamIdealStep_two_step_le h.toLocalTangentialCone hθ_le ih_cur.2.1 hxs.1 hxs.2.1
          hγ_pos hγ_lt1.le hΔM (hβ (M + 1) hM1_pos hMN) (hsin (M + 1) hM1_pos hMN)
          (hdesc (M + 1) hM1_pos hMN ih_cur.1 ih_cur.2.1 ih_cur.2.2 hFM)
      have hrec_all : ∀ j, 1 ≤ j → j ≤ M + 1 → E (j + 1) ≤ b₁ * E j + b₂ * E (j - 1) := by
        intro j hj1 hjM; rcases Nat.eq_or_lt_of_le hjM with rfl | hlt
        · exact hrec_step
        · exact ihM.2 j hj1 (Nat.lt_succ_iff.mp hlt)
      have hbound_M1 := two_step_recurrence_bound_upto hE1_E0 (fun j _ ↦ sq_nonneg _)
        hcoeff.1.le hrec_all (M + 1) le_rfl
      have hq_nn : 0 ≤ q := momentumRate_nonneg hcoeff.1.le
      have hq_lt1 : q < 1 := hcoeff.2.2.1.trans hcoeff.2.2.2.1
      have hpow_le : q ^ (M + 1) ≤ q := by
        rw [pow_succ']; exact mul_le_of_le_one_right hq_nn (pow_le_one₀ hq_nn hq_lt1.le)
      have hE_le_4 : ‖x (M + 2) - x_star‖ ^ 2 ≤ 4 * ‖x₀ - x_star‖ ^ 2 := by
        have h1ξ_nn : 0 ≤ 1 + ξ := by linarith [momentumAux_nonneg (a₁ := b₁) hcoeff.1.le]
        have h1 : q ^ (M + 1) * (1 + ξ) ≤ 4 :=
          (mul_le_mul_of_nonneg_right hpow_le h1ξ_nn).trans hcoeff.2.2.2.2.le
        simpa [E, x] using hbound_M1.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      have hballs := mem_balls_of_norm_sq_le_four_mul h.δ₀_pos hx₀_q hsub_ball hE_le_4
      have horthM2 : x (M + 2) - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
        dsimp [x]; rw [abnkamIdealSeq_add_two]
        exact abnkamIdealStep_sub_mem_orthogonal_ker θ (ihM.1 M (Nat.le_succ M)).2.2
          ih_cur.2.2 (hker _ ih_cur.1)
      refine ⟨fun k hk ↦ ?_, hrec_all⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact ⟨hballs.1, hballs.2, horthM2⟩
      · exact ihM.1 k (Nat.lt_succ_iff.mp hlt)
  have hN := hmain N le_rfl
  have hd_chain := abnkWorstRate_chain h.η_nonneg h.η_lt_half hR hstrict hK_ge
  refine ⟨hN.1, fun k _ hkN ↦ ?_, add_le_momentumRate hcoeff.1.le hcoeff.2.1, hcoeff.2.2.1,
    hd_chain.1, hd_chain.2.1, hd_chain.2.2⟩
  simpa [E, x] using two_step_recurrence_bound_upto hE1_E0 (fun j _ ↦ sq_nonneg _)
    hcoeff.1.le hN.2 k hkN

/-- Finite-horizon exponential convergence of `abnkamIdealSeq` (full-Jacobian form): under
`StandingAssumptions`, `0 < m`, `0 < η`, `0 < θ ≤ 1`, `ker F'(x_*) = ker F'(x)` on
`B_{δ₀/2}(x_*)`, and conditions `(C1)–(C3)` up to horizon `N`, iterates up to `N + 1` stay in
`B_{δ₀/2}(x_*) ⊆ B_{δ₀}(x₀)` with `x_k - x_* ∈ (ker F'(x_*))ᗮ`, and `‖x_{k+1} - x_*‖^2` decays at
rate `q < d^2 < d ≤ abnkContractionRate η R K` with `d < 1`. -/
theorem abnkamIdealSeq_converges_upto
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hm : 0 < m) (hη_pos : 0 < η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η (fullBlockScale m θ η) / 2 < γ)
    (hγ_lt : γ < epsZero η (fullBlockScale m θ η))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η (fullBlockScale m θ η) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η (fullBlockScale m θ η) γ K)
    (hΔ : ∀ j, 1 ≤ j → j ≤ N →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hC1 : ∀ j, 1 ≤ j → j ≤ N →
      rectCondNumber (jacobianMatrix F (abnkamIdealSeq F θ x₀ j)) ≤ K)
    (hC2 : ∀ j, 1 ≤ j → j ≤ N →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hC3 : ∀ j, 1 ≤ j → j ≤ N →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := fullBlockScale m θ η; let d := abnkWorstRate η R; let b₁ := idealCoeffB1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let q := momentumRate b₁ b₂; let ξ := momentumAux b₁ b₂
    (∀ k ≤ N + 1, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤ q ^ k * (1 + ξ) * ‖x₀ - x_star‖ ^ 2) ∧
      b₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d ≤ abnkContractionRate η R K ∧ d < 1 := by
  refine abnkamIdealSeq_converges_core h hθ_le (one_le_fullBlockScale hm hη_pos hθ_pos)
    (Or.inl hη_pos) hxs (fun x hx ↦ (hker x hx).le) hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt
    hΔ hC2 hC3 fun j hj1 hjN hj_half hj_ball hj_orth hj_F ↦ ?_
  exact blockResidual_div_opNorm_sq_ge_full h.toLocalTangentialCone hθ_pos hθ_le
    hj_ball hxs.1 hj_F hxs.2.1 hj_orth (hker _ hj_half).symm.le (hC1 j hj1 hjN)

/-- Global exponential convergence of `abnkamIdealSeq` (full-Jacobian form): when `(C1)–(C3)` and
`abnkamDelta ≠ 0` hold for every `j ≥ 1`, the sequence remains in `B_{δ₀/2}(x_*) ⊆ B_{δ₀}(x₀)` and
converges exponentially to `x_*` at rate `q < d^2 < d ≤ abnkContractionRate η R K` with `d < 1`. -/
theorem abnkamIdealSeq_converges
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ γ K β_max : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hm : 0 < m) (hη_pos : 0 < η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η (fullBlockScale m θ η) / 2 < γ)
    (hγ_lt : γ < epsZero η (fullBlockScale m θ η))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η (fullBlockScale m θ η) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η (fullBlockScale m θ η) γ K)
    (hΔ : ∀ j, 1 ≤ j →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hC1 : ∀ j, 1 ≤ j → rectCondNumber (jacobianMatrix F (abnkamIdealSeq F θ x₀ j)) ≤ K)
    (hC2 : ∀ j, 1 ≤ j →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hC3 : ∀ j, 1 ≤ j →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := fullBlockScale m θ η; let d := abnkWorstRate η R; let b₁ := idealCoeffB1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let q := momentumRate b₁ b₂; let ξ := momentumAux b₁ b₂
    (∀ k : ℕ, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤ q ^ k * (1 + ξ) * ‖x₀ - x_star‖ ^ 2) ∧
      b₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d ≤ abnkContractionRate η R K ∧ d < 1 := by
  have hu := fun N ↦ abnkamIdealSeq_converges_upto (N := N) h hm hη_pos hθ_pos hθ_le hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt (fun j hj _ ↦ hΔ j hj) (fun j hj _ ↦ hC1 j hj)
    (fun j hj _ ↦ hC2 j hj) (fun j hj _ ↦ hC3 j hj)
  exact ⟨fun k ↦ (hu k).1 k (Nat.le_succ k), fun k hk1 ↦ (hu k).2.1 k hk1 le_rfl, (hu 0).2.2⟩

/-- Finite-horizon exponential convergence of `abnkamIdealSeq` (block-kernel form) with block-scale
factor `R = (1 + η) ^ 2` when `x_j - x_* ∈ (ker F'_{J_j}(x_j))ᗮ` and `κ(F'_{J_j}(x_j)) ≤ K`. -/
theorem abnkamIdealSeq_converges_upto_of_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η) (hη_pos : 0 < η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η ((1 + η) ^ 2) / 2 < γ) (hγ_lt : γ < epsZero η ((1 + η) ^ 2))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η ((1 + η) ^ 2) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η ((1 + η) ^ 2) γ K)
    (horth_J : ∀ j, 1 ≤ j → j ≤ N →
      abnkamIdealSeq F θ x₀ j - x_star ∈
        (LinearMap.ker (restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
          (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))).toEuclideanLin)ᗮ)
    (hΔ : ∀ j, 1 ≤ j → j ≤ N →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hC1 : ∀ j, 1 ≤ j → j ≤ N →
      rectCondNumber (restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
        (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))) ≤ K)
    (hC2 : ∀ j, 1 ≤ j → j ≤ N →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hC3 : ∀ j, 1 ≤ j → j ≤ N →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := (1 + η) ^ 2; let d := abnkWorstRate η R; let b₁ := idealCoeffB1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let q := momentumRate b₁ b₂; let ξ := momentumAux b₁ b₂
    (∀ k ≤ N + 1, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤ q ^ k * (1 + ξ) * ‖x₀ - x_star‖ ^ 2) ∧
      b₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d ≤ abnkContractionRate η R K ∧ d < 1 := by
  refine abnkamIdealSeq_converges_core h hθ_le (by nlinarith) (Or.inl hη_pos) hxs hker hγ_gt hγ_lt
    hK_ge hK_lt hβ_pos hβ_lt hΔ hC2 hC3 fun j hj1 hjN _ hj_ball _ _ ↦ ?_
  exact blockResidual_div_opNorm_sq_ge_blockKer h.toLocalTangentialCone θ hj_ball hxs.1 hxs.2.1
    (horth_J j hj1 hjN) (hC1 j hj1 hjN)

/-- Global exponential convergence of `abnkamIdealSeq` (block-kernel form) with block-scale factor
`R = (1 + η) ^ 2`. -/
theorem abnkamIdealSeq_converges_of_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ γ K β_max : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η) (hη_pos : 0 < η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η ((1 + η) ^ 2) / 2 < γ) (hγ_lt : γ < epsZero η ((1 + η) ^ 2))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η ((1 + η) ^ 2) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η ((1 + η) ^ 2) γ K)
    (horth_J : ∀ j, 1 ≤ j →
      abnkamIdealSeq F θ x₀ j - x_star ∈
        (LinearMap.ker (restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
          (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))).toEuclideanLin)ᗮ)
    (hΔ : ∀ j, 1 ≤ j →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hC1 : ∀ j, 1 ≤ j →
      rectCondNumber (restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
        (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))) ≤ K)
    (hC2 : ∀ j, 1 ≤ j →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hC3 : ∀ j, 1 ≤ j →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := (1 + η) ^ 2; let d := abnkWorstRate η R; let b₁ := idealCoeffB1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let q := momentumRate b₁ b₂; let ξ := momentumAux b₁ b₂
    (∀ k : ℕ, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤ q ^ k * (1 + ξ) * ‖x₀ - x_star‖ ^ 2) ∧
      b₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d ≤ abnkContractionRate η R K ∧ d < 1 := by
  have hu := fun N ↦ abnkamIdealSeq_converges_upto_of_blockKer (N := N) h hη_pos hθ_le hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt (fun j hj _ ↦ horth_J j hj) (fun j hj _ ↦ hΔ j hj)
    (fun j hj _ ↦ hC1 j hj) (fun j hj _ ↦ hC2 j hj) (fun j hj _ ↦ hC3 j hj)
  exact ⟨fun k ↦ (hu k).1 k (Nat.le_succ k), fun k hk1 ↦ (hu k).2.1 k hk1 le_rfl, (hu 0).2.2⟩

end IdealConvergence

/-! ### 5. Convergence and Asymptotic Rates of the Safeguarded Hybrid Scheme -/

section HybridConvergence

variable {n m : ℕ}

private lemma hybrid_coeff_bounds {η R γ K β_max : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η R γ K) :
    0 < idealCoeffB2 β_max ∧ 0 < abnkContractionRate η R K ∧
      hybridCoeffA1 η R γ K β_max + idealCoeffB2 β_max < 1 ∧
      momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) < abnkWorstRate η R ^ 2 ∧
      abnkWorstRate η R ^ 2 < 1 ∧
      momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) ≤
        abnkContractionRate η R K +
          momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) ∧
      abnkContractionRate η R K +
        momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) < 1 ∧
      momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) *
        (1 + momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max)) < 2 ∧
      0 < momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) ∧
      0 ≤ momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) := by
  have hc := hybrid_coeff_properties hη₀ hη hR hstrict hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt
  dsimp only at hc; rw [← idealCoeffB1_def η R γ K β_max, ← abnkContractionRate_def η R K,
    ← hybridCoeffA1_def η R γ K β_max, ← idealCoeffB2_def β_max] at hc
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2, momentumRate_pos hc.1.le (Or.inr hc.1),
    momentumAux_nonneg hc.1.le⟩

private lemma hybridBoundFactor_le_four_of_lt {q b₃ ξ : ℝ} {k t : ℕ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hb₃ : 0 < b₃) (hξ₀ : 0 ≤ ξ) (hr₁ : b₃ + ξ < 1) :
    hybridBoundFactor q (b₃ + ξ) ξ k t ≤ 4 := by
  rw [hybridBoundFactor_def]
  have hp1 : q ^ (k - t) ≤ 1 := pow_le_one₀ hq₀.le hq₁.le
  have hp2 : (b₃ + ξ) ^ t ≤ 1 := pow_le_one₀ (by linarith) hr₁.le
  have hprod : q ^ (k - t) * (b₃ + ξ) ^ t ≤ 1 :=
    (mul_le_mul_of_nonneg_right hp1 (pow_nonneg (by linarith) _)).trans (by simpa using hp2)
  nlinarith [mul_le_mul hprod (by linarith : 1 + ξ ≤ 4) (by linarith) zero_le_one]

private lemma hybrid_step_bounds
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ x_star x_prev x : EuclideanSpace ℝ (Fin n)}
    {δ₀ η θ ε R γ K β_max : ℝ} (h : StandingAssumptions F D x₀ δ₀ η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0) (hx_ball : x ∈ Metric.ball x₀ δ₀)
    (hx_orth : x - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ)
    (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) (hb₃_nn : 0 ≤ abnkContractionRate η R K)
    (hsin : isMomentumActive F θ ε β_max x_prev x →
      Real.sin (vecAngle (blockGrad F (greedyBlock F θ x) x) (x - x_prev)) ^ 2 ≤ γ)
    (hdesc : F x ≠ 0 → (1 / (R * K ^ 2)) * ‖x - x_star‖ ^ 2 ≤
      blockResidualNormSq F (greedyBlock F θ x) x /
        ‖restrictRows (jacobianMatrix F x) (greedyBlock F θ x)‖ ^ 2) :
    (¬ isMomentumActive F θ ε β_max x_prev x →
      ‖abnkamHybridStep F θ ε β_max x_prev x - x_star‖ ^ 2 ≤
        abnkContractionRate η R K * ‖x - x_star‖ ^ 2) ∧
      (isMomentumActive F θ ε β_max x_prev x →
        ‖abnkamHybridStep F θ ε β_max x_prev x - x_star‖ ^ 2 ≤
          hybridCoeffA1 η R γ K β_max * ‖x - x_star‖ ^ 2 +
            idealCoeffB2 β_max * ‖x_prev - x_star‖ ^ 2) := by
  refine ⟨fun hnot ↦ ?_, fun hact ↦ ?_⟩
  · rw [abnkamHybridStep_of_neg hnot]
    rcases eq_or_ne (F x) 0 with hF0 | hFne
    · have hx_eq := eq_minNorm_of_apply_eq_zero_of_mem_orthogonal_ker h.toLocalTangentialCone
        hx_ball hxs.1 hF0 hxs.2 hx_orth
      rw [abnkStep_of_eq_zero hF0, hx_eq, sub_self, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hb₃_nn (by norm_num)
    · exact abnkStep_norm_sq_sub_le_of_ratio h.toLocalTangentialCone hx_ball hxs.1 hxs.2
        (hdesc hFne)
  · have hΔM : abnkamDelta F θ x_prev x ≠ 0 := (abnkamDelta_pos_of_isMomentumActive hact).ne'
    have hβM := (isMomentumActive_def F θ ε β_max x_prev x).mp hact
    have hFM : F x ≠ 0 := (blockResidualNormSq_pos_of_abnkamDelta_ne_zero hθ_le hΔM).1
    have hideal := abnkamIdealStep_two_step_le h.toLocalTangentialCone hθ_le hx_ball hxs.1 hxs.2
      hγ_pos hγ_lt1.le hΔM hβM.2 (hsin hact) (hdesc hFM)
    have hb1_le : idealCoeffB1 η R γ K β_max * ‖x - x_star‖ ^ 2 ≤
        hybridCoeffA1 η R γ K β_max * ‖x - x_star‖ ^ 2 := by
      rw [hybridCoeffA1_def]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    rw [abnkamHybridStep_of_pos hact]; linarith

private abbrev HybridConvPost
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) (δ₀ η θ ε R γ K β_max : ℝ) (N : ℕ) : Prop :=
  (∀ k ≤ N + 1, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
      abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
      abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
        (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
    (∀ k, 1 ≤ k → k ≤ N →
      ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
        hybridBoundFactor (momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max))
          (abnkContractionRate η R K +
            momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max))
          (momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max)) k
          (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
    hybridCoeffA1 η R γ K β_max + idealCoeffB2 β_max ≤
      momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) ∧
    momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) < abnkWorstRate η R ^ 2 ∧
    abnkWorstRate η R ^ 2 < abnkWorstRate η R ∧ abnkWorstRate η R < 1 ∧
    abnkContractionRate η R K +
      momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) < 1

private theorem abnkamHybridSeq_converges_core
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε R γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hθ_le : θ ≤ 1) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η R γ K)
    (hsin : ∀ j, 1 ≤ j → j ≤ N →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ)
    (hdesc : ∀ j, 1 ≤ j → j ≤ N →
      abnkamHybridSeq F θ ε β_max x₀ j ∈ Metric.ball x_star (δ₀ / 2) →
      abnkamHybridSeq F θ ε β_max x₀ j ∈ Metric.ball x₀ δ₀ →
      abnkamHybridSeq F θ ε β_max x₀ j - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ →
      F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      (1 / (R * K ^ 2)) * ‖abnkamHybridSeq F θ ε β_max x₀ j - x_star‖ ^ 2 ≤
        blockResidualNormSq F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j) /
          ‖restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
            (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))‖ ^ 2) :
    HybridConvPost F x₀ x_star δ₀ η θ ε R γ K β_max N := by
  set x := abnkamHybridSeq F θ ε β_max x₀; set isFB := abnkamHybridIsFallback F θ ε β_max x₀
  set E : ℕ → ℝ := fun k ↦ ‖x k - x_star‖ ^ 2
  set a₁ := hybridCoeffA1 η R γ K β_max; set b₂ := idealCoeffB2 β_max
  set b₃ := abnkContractionRate η R K; set q := momentumRate a₁ b₂; set ξ := momentumAux a₁ b₂
  have hcoeff := hybrid_coeff_bounds h.η_nonneg h.η_lt_half hR hstrict hγ_gt hγ_lt
    hK_ge hK_lt hβ_pos hβ_lt
  obtain ⟨hx₀_q, hsub_ball, hx₀_inv, hE1_le, hx₁_inv⟩ := init_balls_and_abnkStep h θ hxs hker
  have hE1_E0 : E 1 ≤ E 0 := by
    dsimp [E, x]; rw [abnkamHybridSeq_one, abnkamHybridSeq_zero]; exact hE1_le
  have hγ_lt1 : γ < 1 := hγ_lt.trans (epsZero_lt_one h.η_nonneg h.η_lt_half hR hstrict)
  have hγ_pos : 0 < γ := by linarith [epsZero_pos h.η_nonneg h.η_lt_half hR]
  have hmain : ∀ M ≤ N,
      (∀ k ≤ M + 1, x k ∈ Metric.ball x_star (δ₀ / 2) ∧ x k ∈ Metric.ball x₀ δ₀ ∧
        x k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ j, 1 ≤ j → j ≤ M →
        (isFB j → E (j + 1) ≤ b₃ * E j) ∧ (¬ isFB j → E (j + 1) ≤ a₁ * E j + b₂ * E (j - 1))) := by
    intro M hMN; induction M with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun j hj1 hj0 ↦ False.elim (by omega)⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · dsimp [x]; rw [abnkamHybridSeq_zero]; exact hx₀_inv
      · dsimp [x]; rw [abnkamHybridSeq_one]; exact hx₁_inv
    | succ M ih =>
      have ihM := ih (Nat.le_of_succ_le hMN); have hM1_pos : 1 ≤ M + 1 := Nat.succ_pos M
      have ih_cur := ihM.1 (M + 1) le_rfl
      have hsb := hybrid_step_bounds h hθ_le ⟨hxs.1, hxs.2.1⟩ ih_cur.2.1 ih_cur.2.2
        hγ_pos hγ_lt1 hcoeff.2.1.le (hsin (M + 1) hM1_pos hMN)
        (hdesc (M + 1) hM1_pos hMN ih_cur.1 ih_cur.2.1 ih_cur.2.2)
      have hrec_all : ∀ j, 1 ≤ j → j ≤ M + 1 →
          (isFB j → E (j + 1) ≤ b₃ * E j) ∧
          (¬ isFB j → E (j + 1) ≤ a₁ * E j + b₂ * E (j - 1)) := by
        intro j hj1 hjM; rcases Nat.eq_or_lt_of_le hjM with rfl | hlt
        · refine ⟨fun hfb ↦ ?_, fun hnotfb ↦ ?_⟩
          · dsimp [E, x]; rw [abnkamHybridSeq_add_two]
            exact hsb.1 (by simpa [isFB, x, abnkamHybridIsFallback_def] using hfb)
          · have hact : isMomentumActive F θ ε β_max (x M) (x (M + 1)) := by
              rw [show isFB (M + 1) ↔ ¬ isMomentumActive F θ ε β_max (x M) (x (M + 1)) from
                abnkamHybridIsFallback_def F θ ε β_max x₀ (M + 1)] at hnotfb
              exact not_not.mp hnotfb
            dsimp [E, x]; rw [abnkamHybridSeq_add_two]; exact hsb.2 hact
        · exact ihM.2 j hj1 (Nat.lt_succ_iff.mp hlt)
      have hbound_M1 := hybrid_recurrence_bound_upto isFB hE1_E0 (fun j _ ↦ sq_nonneg _)
        hcoeff.1.le hcoeff.2.1.le hrec_all (M + 1) le_rfl
      have hfac_le_4 := hybridBoundFactor_le_four_of_lt (k := M + 1)
        (t := caseTwoCount isFB (M + 1)) hcoeff.2.2.2.2.2.2.2.2.1
        (hcoeff.2.2.2.1.trans hcoeff.2.2.2.2.1) hcoeff.2.1
        hcoeff.2.2.2.2.2.2.2.2.2 hcoeff.2.2.2.2.2.2.1
      have hE_le_4 : ‖x (M + 2) - x_star‖ ^ 2 ≤ 4 * ‖x₀ - x_star‖ ^ 2 := by
        simpa [E, x] using hbound_M1.trans (mul_le_mul_of_nonneg_right hfac_le_4 (sq_nonneg _))
      have hballs := mem_balls_of_norm_sq_le_four_mul h.δ₀_pos hx₀_q hsub_ball hE_le_4
      have horthM2 : x (M + 2) - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
        dsimp [x]; rw [abnkamHybridSeq_add_two]
        exact abnkamHybridStep_sub_mem_orthogonal_ker θ ε β_max (ihM.1 M (Nat.le_succ M)).2.2
          ih_cur.2.2 (hker _ ih_cur.1)
      refine ⟨fun k hk ↦ ?_, hrec_all⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact ⟨hballs.1, hballs.2, horthM2⟩
      · exact ihM.1 k (Nat.lt_succ_iff.mp hlt)
  have hN := hmain N le_rfl
  have hd_chain := abnkWorstRate_chain h.η_nonneg h.η_lt_half hR hstrict hK_ge
  refine ⟨hN.1, fun k _ hkN ↦ ?_, add_le_momentumRate hcoeff.1.le hcoeff.2.2.1, hcoeff.2.2.2.1,
    hd_chain.1, hd_chain.2.2, hcoeff.2.2.2.2.2.2.1⟩
  simpa [E, x, isFB] using hybrid_recurrence_bound_upto isFB hE1_E0 (fun j _ ↦ sq_nonneg _)
    hcoeff.1.le hcoeff.2.1.le hN.2 k hkN

/-- Finite-horizon exponential convergence of `abnkamHybridSeq` (full-Jacobian form) under guarded
conditioning (`F (x_j) ≠ 0 → κ(F'(x_j)) ≤ K`) and guarded angle (`isMomentumActive → sin² θ_j ≤ γ`)
assumptions up to horizon `N`. -/
theorem abnkamHybridSeq_converges_upto
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hm : 0 < m) (hη_pos : 0 < η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η (fullBlockScale m θ η) / 2 < γ)
    (hγ_lt : γ < epsZero η (fullBlockScale m θ η))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η (fullBlockScale m θ η) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η (fullBlockScale m θ η) γ K)
    (hC1 : ∀ j, 1 ≤ j → j ≤ N → F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      rectCondNumber (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j)) ≤ K)
    (hC3 : ∀ j, 1 ≤ j → j ≤ N →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := fullBlockScale m θ η; let d := abnkWorstRate η R; let a₁ := hybridCoeffA1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let b₃ := abnkContractionRate η R K
    let q := momentumRate a₁ b₂; let ξ := momentumAux a₁ b₂
    (∀ k ≤ N + 1, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
          (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
          hybridBoundFactor q (b₃ + ξ) ξ k
            (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
      a₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d < 1 ∧ b₃ + ξ < 1 := by
  refine abnkamHybridSeq_converges_core h hθ_le (one_le_fullBlockScale hm hη_pos hθ_pos)
    (Or.inl hη_pos) hxs (fun x hx ↦ (hker x hx).le) hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt hC3
    fun j hj1 hjN hj_half hj_ball hj_orth hj_F ↦ ?_
  exact blockResidual_div_opNorm_sq_ge_full h.toLocalTangentialCone hθ_pos hθ_le
    hj_ball hxs.1 hj_F hxs.2.1 hj_orth (hker _ hj_half).symm.le (hC1 j hj1 hjN hj_F)

/-- Global exponential convergence of `abnkamHybridSeq` (full-Jacobian form) with both `q < d^2 < 1`
and `b₃ + ξ < 1`. -/
theorem abnkamHybridSeq_converges
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε γ K β_max : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hm : 0 < m) (hη_pos : 0 < η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η (fullBlockScale m θ η) / 2 < γ)
    (hγ_lt : γ < epsZero η (fullBlockScale m θ η))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η (fullBlockScale m θ η) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η (fullBlockScale m θ η) γ K)
    (hC1 : ∀ j, 1 ≤ j → F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      rectCondNumber (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j)) ≤ K)
    (hC3 : ∀ j, 1 ≤ j →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := fullBlockScale m θ η; let d := abnkWorstRate η R; let a₁ := hybridCoeffA1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let b₃ := abnkContractionRate η R K
    let q := momentumRate a₁ b₂; let ξ := momentumAux a₁ b₂
    (∀ k : ℕ, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
          (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
          hybridBoundFactor q (b₃ + ξ) ξ k
            (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
      a₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d < 1 ∧ b₃ + ξ < 1 := by
  have hu := fun N ↦ abnkamHybridSeq_converges_upto (N := N) h hm hη_pos hθ_pos hθ_le hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt (fun j hj _ ↦ hC1 j hj) (fun j hj _ ↦ hC3 j hj)
  exact ⟨fun k ↦ (hu k).1 k (Nat.le_succ k), fun k hk1 ↦ (hu k).2.1 k hk1 le_rfl, (hu 0).2.2⟩

/-- Finite-horizon exponential convergence of `abnkamHybridSeq` (block-kernel form) with
block-scale factor `R = (1 + η) ^ 2`. -/
theorem abnkamHybridSeq_converges_upto_of_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η) (hη_pos : 0 < η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η ((1 + η) ^ 2) / 2 < γ) (hγ_lt : γ < epsZero η ((1 + η) ^ 2))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η ((1 + η) ^ 2) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η ((1 + η) ^ 2) γ K)
    (horth_J : ∀ j, 1 ≤ j → j ≤ N →
      abnkamHybridSeq F θ ε β_max x₀ j - x_star ∈
        (LinearMap.ker (restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
          (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))).toEuclideanLin)ᗮ)
    (hC1 : ∀ j, 1 ≤ j → j ≤ N → F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      rectCondNumber (restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
        (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))) ≤ K)
    (hC3 : ∀ j, 1 ≤ j → j ≤ N →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := (1 + η) ^ 2; let d := abnkWorstRate η R
    let a₁ := hybridCoeffA1 η R γ K β_max; let b₂ := idealCoeffB2 β_max
    let b₃ := abnkContractionRate η R K; let q := momentumRate a₁ b₂
    let ξ := momentumAux a₁ b₂
    (∀ k ≤ N + 1, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
          (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
          hybridBoundFactor q (b₃ + ξ) ξ k
            (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
      a₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d < 1 ∧ b₃ + ξ < 1 := by
  refine abnkamHybridSeq_converges_core h hθ_le (by nlinarith) (Or.inl hη_pos) hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt hC3 fun j hj1 hjN _ hj_ball _ hj_F ↦ ?_
  exact blockResidual_div_opNorm_sq_ge_blockKer h.toLocalTangentialCone θ hj_ball hxs.1 hxs.2.1
    (horth_J j hj1 hjN) (hC1 j hj1 hjN hj_F)

/-- Global exponential convergence of `abnkamHybridSeq` (block-kernel form) with block-scale factor
`R = (1 + η) ^ 2`. -/
theorem abnkamHybridSeq_converges_of_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε γ K β_max : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η) (hη_pos : 0 < η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η ((1 + η) ^ 2) / 2 < γ) (hγ_lt : γ < epsZero η ((1 + η) ^ 2))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η ((1 + η) ^ 2) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η ((1 + η) ^ 2) γ K)
    (horth_J : ∀ j, 1 ≤ j →
      abnkamHybridSeq F θ ε β_max x₀ j - x_star ∈
        (LinearMap.ker (restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
          (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))).toEuclideanLin)ᗮ)
    (hC1 : ∀ j, 1 ≤ j → F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      rectCondNumber (restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
        (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))) ≤ K)
    (hC3 : ∀ j, 1 ≤ j →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := (1 + η) ^ 2; let d := abnkWorstRate η R
    let a₁ := hybridCoeffA1 η R γ K β_max; let b₂ := idealCoeffB2 β_max
    let b₃ := abnkContractionRate η R K; let q := momentumRate a₁ b₂
    let ξ := momentumAux a₁ b₂
    (∀ k : ℕ, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
          (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
          hybridBoundFactor q (b₃ + ξ) ξ k
            (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
      a₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d < 1 ∧ b₃ + ξ < 1 := by
  have hu := fun N ↦ abnkamHybridSeq_converges_upto_of_blockKer (N := N) h hη_pos hθ_le hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt (fun j hj _ ↦ horth_J j hj)
    (fun j hj _ ↦ hC1 j hj) (fun j hj _ ↦ hC3 j hj)
  exact ⟨fun k ↦ (hu k).1 k (Nat.le_succ k), fun k hk1 ↦ (hu k).2.1 k hk1 le_rfl, (hu 0).2.2⟩

/-- Regime-wise per-step geometric bounds and eventual upper bounds on the hybrid convergence
factor `Q(k, t_k) = hybridBoundFactor q (b₃ + ξ) ξ k (t_k)` across the vanishing-fallback
regime (`t_k / k → 0`), the minority-fallback regime (`2 * t_k ≤ k`), and `t_k ≤ k`. -/
theorem abnkamHybridSeq_asymptotic_rates
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {η R γ K β_max : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η R γ K) :
    let d := abnkWorstRate η R; let a₁ := hybridCoeffA1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let b₃ := abnkContractionRate η R K
    let q := momentumRate a₁ b₂; let ξ := momentumAux a₁ b₂
    let t := caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀)
    let Q := fun k ↦ hybridBoundFactor q (b₃ + ξ) ξ k (t k)
    (Filter.Tendsto (fun k : ℕ ↦ (t k : ℝ) / k) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun k : ℕ ↦ (Q k) ^ ((k : ℝ)⁻¹)) Filter.atTop (nhds q) ∧
          (∀ᶠ k in Filter.atTop, (Q k) ^ ((k : ℝ)⁻¹) < d ^ 2)) ∧
      (∀ᶠ k in Filter.atTop, Q k ≤ q) ∧ Real.sqrt (q * (b₃ + ξ)) < d ∧
      (∀ k : ℕ, 2 * t k ≤ k → Q k ≤ (Real.sqrt (q * (b₃ + ξ))) ^ k * (1 + ξ)) ∧
      (∀ᶠ k in Filter.atTop, Q k ≤ Real.sqrt (q * (b₃ + ξ))) ∧ b₃ + ξ < 1 ∧
      (∀ k : ℕ, Q k ≤ (b₃ + ξ) ^ k * (1 + ξ)) ∧
      (∀ᶠ k in Filter.atTop, Q k ≤ b₃ + ξ) ∧ Filter.Tendsto Q Filter.atTop (nhds 0) := by
  have hc := hybrid_coeff_bounds hη₀ hη hR hstrict hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt
  have hd := abnkWorstRate_bounds hη₀ hη hR hstrict
  set a₁ := hybridCoeffA1 η R γ K β_max; set b₂ := idealCoeffB2 β_max
  set b₃ := abnkContractionRate η R K; set q := momentumRate a₁ b₂; set ξ := momentumAux a₁ b₂
  set t := caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀)
  have hq₀ := hc.2.2.2.2.2.2.2.2.1; have hξ₀ := hc.2.2.2.2.2.2.2.2.2
  have hr₀ : 0 < b₃ + ξ := by linarith [hc.2.1, hξ₀]
  have hq₁ : q < 1 := hc.2.2.2.1.trans hc.2.2.2.2.1
  have hr₁ : b₃ + ξ < 1 := hc.2.2.2.2.2.2.1
  have ht := caseTwoCount_le (abnkamHybridIsFallback F θ ε β_max x₀)
  have hsp : 0 < Real.sqrt (q * (b₃ + ξ)) := Real.sqrt_pos.mpr (mul_pos hq₀ hr₀)
  refine ⟨fun hlim ↦ ?_, eventually_hybridBoundFactor_le hq₀.le hq₁ hr₀.le hr₁ hξ₀ ht hq₀,
    sqrt_mul_lt_of_lt_sq hq₀.le hc.2.2.2.1 hd.1 hr₀.le hr₁, fun k h2t ↦ ?_,
    eventually_hybridBoundFactor_le hq₀.le hq₁ hr₀.le hr₁ hξ₀ ht hsp, hr₁, fun k ↦ ?_,
    eventually_hybridBoundFactor_le hq₀.le hq₁ hr₀.le hr₁ hξ₀ ht hr₀,
    hybridBoundFactor_tendsto_zero hq₀.le hq₁ hr₀.le hr₁ hξ₀ ht⟩
  · have htend := tendsto_hybridBoundFactor_rpow_inv hq₀ hr₀ hξ₀ ht hlim
    exact ⟨htend, htend.eventually (Iio_mem_nhds hc.2.2.2.1)⟩
  · dsimp only; rw [hybridBoundFactor_def]
    exact mul_le_mul_of_nonneg_right
      (pow_sub_mul_pow_le_sqrt_pow hq₀.le hc.2.2.2.2.2.1 h2t) (by linarith)
  · dsimp only; rw [hybridBoundFactor_def]
    exact mul_le_mul_of_nonneg_right
      (pow_sub_mul_pow_le_right_pow hq₀.le hc.2.2.2.2.2.1 (ht k)) (by linarith)

/-- When every step `k ≥ 1` of `abnkamHybridSeq` takes the fallback branch, the safeguarded hybrid
sequence coincides identically with the momentum-free sequence `abnkSeq`. -/
theorem abnkamHybridSeq_eq_abnkSeq_of_forall_fallback
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {θ ε β_max : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hfb : ∀ k, 1 ≤ k → abnkamHybridIsFallback F θ ε β_max x₀ k) :
    ∀ k : ℕ, abnkamHybridSeq F θ ε β_max x₀ k = abnkSeq F θ x₀ k := by
  intro k; induction k with
  | zero => rw [abnkamHybridSeq_zero, abnkSeq_zero]
  | succ k ih =>
    cases k with
    | zero => rw [abnkamHybridSeq_one, abnkSeq_succ, abnkSeq_zero]
    | succ k =>
      have hnot : ¬ isMomentumActive F θ ε β_max
          (abnkamHybridSeq F θ ε β_max x₀ k) (abnkamHybridSeq F θ ε β_max x₀ (k + 1)) := by
        simpa [abnkamHybridIsFallback_def] using hfb (k + 1) (Nat.succ_pos k)
      rw [show k + 1 + 1 = k + 2 from rfl, abnkamHybridSeq_add_two,
        abnkamHybridStep_of_neg hnot, ih]
      exact (abnkSeq_succ F θ x₀ (k + 1)).symm

end HybridConvergence

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
