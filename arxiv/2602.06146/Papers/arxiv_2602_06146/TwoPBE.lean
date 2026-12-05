module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06146.StochasticStability
public import Papers.arxiv_2602_06146.TwoPBESmoothness

/-!
# Multiple Attracting Equilibria for Two-Dimensional Q-Learning and MSBE-SGD

Complete formalization under standard Lean axioms of Sections 3.1 and 3.3 of Prashant Mehta and
Sean Meyn, *Optimistic Training and Convergence of Q-Learning -- Extended Version*
(`arXiv:2602.06146v1`). Even in dimension two when the true optimal $Q$-function lies in the span
of the feature basis, both Q-learning (PBE) and MSBE-SGD under $(\varepsilon, \kappa)$-tamed Gibbs
or $\varepsilon$-greedy exploration can simultaneously possess two distinct Hurwitz-stable,
locally exponentially asymptotically stable mean-flow equilibria.

## Main declarations

* `Papers.arxiv_2602_06146.prop_twoPBE`: Proposition `t:TwoPBE`, coexistence of the true
  optimal equilibrium $\theta^\star = (1, 0)$ and a spurious Hurwitz-stable, locally exponentially
  stable equilibrium $\theta_t$ near $\theta^\blacklozenge(\beta_g)$ under the
  $(\varepsilon, \kappa)$-tamed Gibbs policy.
* `Papers.arxiv_2602_06146.epsGreedyPolicy`, `Papers.arxiv_2602_06146.epsGreedyStateMatrix`,
  `Papers.arxiv_2602_06146.epsGreedyJointStationary`,
  `Papers.arxiv_2602_06146.epsGreedyPbeMeanFlow`,
  `Papers.arxiv_2602_06146.prop_twoPBE_epsGreedy`: $\varepsilon$-greedy ($\kappa = \infty$)
  analog of Proposition `t:TwoPBE` (Section 3.1, line 3389).
* `Papers.arxiv_2602_06146.prop_twoPBE_msbe`: MSBE-SGD analog of Proposition `t:TwoPBE`
  (Section 3.3, line 3538).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_06146

/-! ### 1. Multiple Attracting Equilibria for Tamed Gibbs PBE and MSBE-SGD -/

section TwoPBEProp

private lemma exp_neg_mul_le_inv {c₁ κ : ℝ} (hc₁ : 0 < c₁) (hκ : 0 < κ) :
    Real.exp (-c₁ * κ) ≤ 1 / (c₁ * κ) := by
  have h1 : c₁ * κ ≤ Real.exp (c₁ * κ) := by linarith [Real.add_one_le_exp (c₁ * κ)]
  rw [show -c₁ * κ = -(c₁ * κ) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ (mul_pos hc₁ hκ) h1

private lemma one_add_mul_exp_neg_mul_le_inv {c₁ κ : ℝ} (hc₁ : 0 < c₁) (hκ : 0 < κ) :
    (1 + κ) * Real.exp (-c₁ * κ) ≤ (1 / c₁ + 4 / c₁ ^ 2) * (1 / κ) := by
  have h1 : Real.exp (-c₁ * κ) ≤ 1 / (c₁ * κ) := exp_neg_mul_le_inv hc₁ hκ
  have h2 : κ * Real.exp (-c₁ * κ) ≤ 4 / c₁ ^ 2 * (1 / κ) := by
    have hhalf : Real.exp (-(c₁ / 2) * κ) ≤ 1 / ((c₁ / 2) * κ) :=
      exp_neg_mul_le_inv (half_pos hc₁) hκ
    have hexp : Real.exp (-c₁ * κ) = Real.exp (-(c₁ / 2) * κ) * Real.exp (-(c₁ / 2) * κ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    calc κ * (Real.exp (-(c₁ / 2) * κ) * Real.exp (-(c₁ / 2) * κ))
        ≤ κ * ((1 / ((c₁ / 2) * κ)) * (1 / ((c₁ / 2) * κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hhalf hhalf (Real.exp_pos _).le (by positivity))
            hκ.le
      _ = 4 / c₁ ^ 2 * (1 / κ) := by field_simp [hc₁.ne', hκ.ne']; ring
  calc (1 + κ) * Real.exp (-c₁ * κ) = Real.exp (-c₁ * κ) + κ * Real.exp (-c₁ * κ) := by ring
    _ ≤ 1 / (c₁ * κ) + 4 / c₁ ^ 2 * (1 / κ) := add_le_add h1 h2
    _ = (1 / c₁ + 4 / c₁ ^ 2) * (1 / κ) := by field_simp [hc₁.ne', hκ.ne']

private lemma exists_twoPBE_tamed_pair
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f₀_g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {β_g : ℝ} {A₀_star A₀_g : Matrix (Fin 2) (Fin 2) ℝ}
    {c_neg_s c_neg_g : ℝ} (hc_neg_s : 0 < c_neg_s) (hc_neg_g : 0 < c_neg_g)
    (hquad_s : ∀ y : Fin 2 → ℝ, y ⬝ᵥ (A₀_star *ᵥ y) ≤ -c_neg_s * (y ⬝ᵥ y))
    (hquad_g : ∀ y : Fin 2 → ℝ, y ⬝ᵥ (A₀_g *ᵥ y) ≤ -c_neg_g * (y ⬝ᵥ y))
    (hUnit_g : IsUnit A₀_g)
    (hzero_g : f₀_g (thetaDiamond2 β_g) = 0)
    (hf_star_zero : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ κ > (0 : ℝ), f ε κ thetaStar2 = 0)
    {r_s Δ_s r_g Δ_g : ℝ} (hr_s : 0 < r_s) (hΔ_s : 0 < Δ_s) (hr_g : 0 < r_g) (hΔ_g : 0 < Δ_g)
    {ε₁_s κ₁_s C₆_s ε₁_g κ₁_g C₅_g C₆_g : ℝ}
    (hε₁_s0 : 0 < ε₁_s) (hκ₁_s0 : 0 < κ₁_s) (hC₆_s : 0 < C₆_s)
    (hε₁_g0 : 0 < ε₁_g) (hC₅_g : 0 < C₅_g) (hC₆_g : 0 < C₆_g)
    (hflow_s : ∀ {ε κ : ℝ}, 0 ≤ ε → ε ≤ ε₁_s → κ₁_s ≤ κ →
      ∀ {θ : EuclideanSpace ℝ (Fin 2)}, θ ∈ Metric.ball thetaStar2 r_s →
        ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
          HasFDerivAt (f ε κ) L θ ∧
          ‖L - toEuclideanCLM (𝕜 := ℝ) A₀_star‖ ≤
            C₆_s * (ε + (1 + κ) * Real.exp (-(Δ_s / Real.sqrt (1 + (‖thetaStar2‖ + r_s) ^ 2)) *
              κ)))
    (hflow_g : ∀ {ε κ : ℝ}, 0 ≤ ε → ε ≤ ε₁_g → κ₁_g ≤ κ →
      ∀ {θ : EuclideanSpace ℝ (Fin 2)}, θ ∈ Metric.ball (thetaDiamond2 β_g) r_g →
        ‖f ε κ θ - f₀_g θ‖ ≤
          C₅_g * (ε + Real.exp (-(Δ_g / Real.sqrt (1 + (‖thetaDiamond2 β_g‖ + r_g) ^ 2)) * κ)) ∧
        ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
          HasFDerivAt (f ε κ) L θ ∧
          ‖L - toEuclideanCLM (𝕜 := ℝ) A₀_g‖ ≤
            C₆_g * (ε + (1 + κ) * Real.exp
              (-(Δ_g / Real.sqrt (1 + (‖thetaDiamond2 β_g‖ + r_g) ^ 2)) * κ))) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∃ b₀ > (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ, ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∃ θ_t : EuclideanSpace ℝ (Fin 2),
          ‖θ_t - thetaDiamond2 β_g‖ ≤ b₀ * (ε + 1 / κ) ∧
          f ε κ θ_t = 0 ∧
          θ_t ≠ thetaStar2 ∧
          ∃ A_star A_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
            HasFDerivAt (f ε κ) A_star thetaStar2 ∧
            A_star.IsHurwitzStable ∧
            HasFDerivAt (f ε κ) A_g θ_t ∧
            A_g.IsHurwitzStable ∧
            IsLocallyExpStableEq (f ε κ) thetaStar2 ∧
            IsLocallyExpStableEq (f ε κ) θ_t := by
  set c₁_s := Δ_s / Real.sqrt (1 + (‖thetaStar2‖ + r_s) ^ 2)
  set c₁_g := Δ_g / Real.sqrt (1 + (‖thetaDiamond2 β_g‖ + r_g) ^ 2)
  have hc₁_s : 0 < c₁_s := div_pos hΔ_s (Real.sqrt_pos.mpr (by positivity))
  have hc₁_g : 0 < c₁_g := div_pos hΔ_g (Real.sqrt_pos.mpr (by positivity))
  set normInv_g : ℝ := ‖toEuclideanCLM (𝕜 := ℝ) A₀_g⁻¹‖
  set C₇_s : ℝ := C₆_s * max 1 (1 / c₁_s + 4 / c₁_s ^ 2)
  set C₇_g : ℝ := C₆_g * max 1 (1 / c₁_g + 4 / c₁_g ^ 2)
  set C₈_g : ℝ := C₅_g * max 1 (1 / c₁_g)
  set b₀ : ℝ := 2 * (normInv_g + 1) * C₈_g + 1
  have hb₀_pos : 0 < b₀ := by positivity
  set r_ball : ℝ := min (r_g / 2) (1 / 2)
  have hr_ball_pos : 0 < r_ball := lt_min (half_pos hr_g) (by norm_num)
  set err_g : ℝ := min (c_neg_g / 2) (1 / (2 * (normInv_g + 1)))
  have herr_g_pos : 0 < err_g := lt_min (half_pos hc_neg_g) (by positivity)
  set thresh_s : ℝ := (c_neg_s / 2) / C₇_s
  set thresh_g : ℝ := err_g / C₇_g
  set thresh_r : ℝ := r_ball / b₀
  set ε_γ : ℝ := min (min ε₁_s ε₁_g) (min (1 / 2) (min (thresh_s / 2) (min (thresh_g / 2)
    (thresh_r / 2))))
  have hε_γ0 : 0 < ε_γ := by positivity
  have hε_γ1 : ε_γ < 1 := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  refine ⟨ε_γ, hε_γ0, hε_γ1, b₀, hb₀_pos, fun ε hε ↦ ?_⟩
  set κ₀ : ℝ := max (max κ₁_s κ₁_g) (max 1 (max (2 / thresh_s) (max (2 / thresh_g)
    (2 / thresh_r))))
  refine ⟨κ₀, by positivity, fun κ hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity : 0 < κ₀) hκ
  have hε_Ioo1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε_γ1⟩
  have hε_le_s : ε ≤ ε₁_s := hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le_g : ε ≤ ε₁_g := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_ge_s : κ₁_s ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hκ_ge_g : κ₁_g ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have hinv_le : ∀ {t : ℝ}, 0 < t → 2 / t ≤ κ → 1 / κ ≤ t / 2 := fun {t} ht hkt ↦ by
    have h1 := one_div_le_one_div_of_le (by positivity : 0 < 2 / t) hkt
    have h2 : 1 / (2 / t) = t / 2 := by rw [one_div_div]
    exact h1.trans_eq h2
  have hsum_s : C₇_s * (ε + 1 / κ) ≤ c_neg_s / 2 := by
    have hε_half : ε ≤ thresh_s / 2 := hε.2.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hκ_half : 1 / κ ≤ thresh_s / 2 :=
      hinv_le (by positivity) (((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans hκ))
    calc C₇_s * (ε + 1 / κ) ≤ C₇_s * thresh_s :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c_neg_s / 2 := by dsimp [thresh_s]; field_simp [(by positivity : C₇_s ≠ 0)]
  have hsum_g : C₇_g * (ε + 1 / κ) ≤ err_g := by
    have hε_half : ε ≤ thresh_g / 2 := hε.2.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hκ_half : 1 / κ ≤ thresh_g / 2 :=
      hinv_le (by positivity) (((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hκ)))
    calc C₇_g * (ε + 1 / κ) ≤ C₇_g * thresh_g :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = err_g := by dsimp [thresh_g]; field_simp [(by positivity : C₇_g ≠ 0)]
  have hrad_le : b₀ * (ε + 1 / κ) ≤ r_ball := by
    have hε_half : ε ≤ thresh_r / 2 := hε.2.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hκ_half : 1 / κ ≤ thresh_r / 2 :=
      hinv_le (by positivity) (((le_max_right _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hκ)))
    calc b₀ * (ε + 1 / κ) ≤ b₀ * thresh_r :=
          mul_le_mul_of_nonneg_left (by linarith) hb₀_pos.le
      _ = r_ball := by dsimp [thresh_r]; field_simp [hb₀_pos.ne']
  set r_t : ℝ := b₀ * (ε + 1 / κ)
  have hr_t_pos : 0 < r_t := mul_pos hb₀_pos (add_pos hε.1 (one_div_pos.mpr hκ_pos))
  have hsub_ball : Metric.closedBall (thetaDiamond2 β_g) r_t ⊆
      Metric.ball (thetaDiamond2 β_g) r_g :=
    Metric.closedBall_subset_ball (hrad_le.trans_lt (lt_of_le_of_lt (min_le_left _ _)
      (half_lt_self hr_g)))
  have hmax_mul_le : ∀ {c : ℝ}, 0 < c →
      ε + (1 + κ) * Real.exp (-c * κ) ≤ max 1 (1 / c + 4 / c ^ 2) * (ε + 1 / κ) :=
    fun {c} hc ↦ by
      have h1 := one_add_mul_exp_neg_mul_le_inv hc hκ_pos
      have hm1 : (1 : ℝ) ≤ max 1 (1 / c + 4 / c ^ 2) := le_max_left _ _
      have hm2 : 1 / c + 4 / c ^ 2 ≤ max 1 (1 / c + 4 / c ^ 2) := le_max_right _ _
      calc ε + (1 + κ) * Real.exp (-c * κ)
          ≤ ε + (1 / c + 4 / c ^ 2) * (1 / κ) := add_le_add_right h1 ε
        _ ≤ max 1 (1 / c + 4 / c ^ 2) * ε + max 1 (1 / c + 4 / c ^ 2) * (1 / κ) :=
            add_le_add (le_mul_of_one_le_left hε.1.le hm1)
              (mul_le_mul_of_nonneg_right hm2 (by positivity))
        _ = max 1 (1 / c + 4 / c ^ 2) * (ε + 1 / κ) := by ring
  have hderiv_g_all : ∀ θ ∈ Metric.closedBall (thetaDiamond2 β_g) r_t,
      ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        HasFDerivAt (f ε κ) L θ ∧ ‖L - toEuclideanCLM (𝕜 := ℝ) A₀_g‖ ≤ err_g := fun θ hθ ↦ by
    obtain ⟨L, hL, hL_err⟩ := (hflow_g hε.1.le hε_le_g hκ_ge_g (hsub_ball hθ)).2
    refine ⟨L, hL, hL_err.trans ?_⟩
    exact ((mul_le_mul_of_nonneg_left (hmax_mul_le hc₁_g) hC₆_g.le).trans_eq
      (by dsimp [C₇_g]; ring)).trans hsum_g
  have hf0_g : ‖f ε κ (thetaDiamond2 β_g)‖ ≤ r_t / (2 * (normInv_g + 1)) := by
    have hf := (hflow_g hε.1.le hε_le_g hκ_ge_g (Metric.mem_ball_self hr_g)).1
    rw [hzero_g, sub_zero] at hf
    have h1 : ε + Real.exp (-c₁_g * κ) ≤ max 1 (1 / c₁_g) * (ε + 1 / κ) := by
      have he : Real.exp (-c₁_g * κ) ≤ (1 / c₁_g) * (1 / κ) :=
        (exp_neg_mul_le_inv hc₁_g hκ_pos).trans_eq (by ring)
      calc ε + Real.exp (-c₁_g * κ) ≤ ε + 1 / c₁_g * (1 / κ) := add_le_add_right he ε
        _ ≤ max 1 (1 / c₁_g) * ε + max 1 (1 / c₁_g) * (1 / κ) :=
            add_le_add (le_mul_of_one_le_left hε.1.le (le_max_left _ _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        _ = max 1 (1 / c₁_g) * (ε + 1 / κ) := by ring
    have h2 : ‖f ε κ (thetaDiamond2 β_g)‖ ≤ C₈_g * (ε + 1 / κ) :=
      hf.trans ((mul_le_mul_of_nonneg_left h1 hC₅_g.le).trans_eq (by dsimp [C₈_g]; ring))
    have hpos : 0 < 2 * (normInv_g + 1) := by positivity
    refine h2.trans ?_
    rw [le_div_iff₀ hpos]
    have hsum_nn : 0 ≤ ε + 1 / κ := add_nonneg hε.1.le (one_div_nonneg.mpr hκ_pos.le)
    calc C₈_g * (ε + 1 / κ) * (2 * (normInv_g + 1))
        = (2 * (normInv_g + 1) * C₈_g) * (ε + 1 / κ) := by ring
      _ ≤ b₀ * (ε + 1 / κ) := mul_le_mul_of_nonneg_right (by dsimp [b₀]; linarith) hsum_nn
  obtain ⟨θ_t, hθ_t_mem, hθ_t_zero⟩ := exists_zero_on_closedBall_of_hasFDerivAt_close hr_t_pos
    hUnit_g (fun θ hθ ↦ let ⟨L, hL, hLe⟩ := hderiv_g_all θ hθ
      ⟨L, hL, hLe.trans (min_le_right _ _)⟩) hf0_g
  have hθ_t_norm : ‖θ_t - thetaDiamond2 β_g‖ ≤ r_t := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hθ_t_mem
  have hθ_t_ne : θ_t ≠ thetaStar2 := by
    intro heq
    rw [heq] at hθ_t_norm
    have h1 := one_le_norm_thetaStar2_sub_thetaDiamond2 β_g
    have hlt : r_t < 1 := hrad_le.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    linarith
  obtain ⟨A_star, hA_star_deriv, hA_star_err⟩ :=
    hflow_s hε.1.le hε_le_s hκ_ge_s (Metric.mem_ball_self hr_s)
  have hA_star_hurw : A_star.IsHurwitzStable := by
    refine isHurwitzStable_clm_of_close_neg_quadratic hquad_s ?_
    calc ‖A_star - toEuclideanCLM (𝕜 := ℝ) A₀_star‖
        ≤ C₆_s * (ε + (1 + κ) * Real.exp (-c₁_s * κ)) := hA_star_err
      _ ≤ C₇_s * (ε + 1 / κ) :=
          (mul_le_mul_of_nonneg_left (hmax_mul_le hc₁_s) hC₆_s.le).trans_eq
            (by dsimp [C₇_s]; ring)
      _ ≤ c_neg_s / 2 := hsum_s
      _ < c_neg_s := half_lt_self hc_neg_s
  obtain ⟨A_g, hA_g_deriv, hA_g_err⟩ := hderiv_g_all θ_t hθ_t_mem
  have hA_g_hurw : A_g.IsHurwitzStable :=
    isHurwitzStable_clm_of_close_neg_quadratic hquad_g
      (hA_g_err.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hc_neg_g)))
  exact ⟨θ_t, hθ_t_norm, hθ_t_zero, hθ_t_ne, A_star, A_g, hA_star_deriv, hA_star_hurw,
    hA_g_deriv, hA_g_hurw,
    ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable
      (hf_star_zero ε hε_Ioo1 κ hκ_pos) hA_star_deriv hA_star_hurw,
    ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hθ_t_zero hA_g_deriv hA_g_hurw⟩

/-- **Proposition `t:TwoPBE` (Section 3.1 of `arXiv:2602.06146v1`)**: even in dimension two
when $Q^\star$ lies in the span of $\psi = (Q^\star, Q^\blacklozenge)$, under
$(\varepsilon, \kappa)$-tamed Gibbs exploration the parameters
$(\varepsilon_\gamma, \kappa_{\varepsilon, \gamma})$ from `prop_Qtamed` can be reduced/increased
so that `\eqref{e:QuadLyapQ}` and `\eqref{e:UBQ}` continue to hold alongside **both**
$\theta^\star = (1, 0)$ and a spurious equilibrium $\theta_t$ within $b_0(\varepsilon + 1/\kappa)$
of $\theta^\blacklozenge(\beta_g) = (0, \beta_g)$ satisfying `\eqref{e:SecondPBEsoln}`,
Hurwitz-stable Jacobians, and local exponential asymptotic stability. -/
theorem prop_twoPBE
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU_W : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef_W : (autocorrelationMatrix (twoBasis P c c_g γ)
      (jointStationaryOfState hApU_W.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef)
    (hUnichain_all : ∀ θ φ, IsGreedyPolicy (twoBasis P c c_g γ) θ φ →
      (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ)).IsUnichain)
    {φ_star φ_g : S → A}
    (hφ_star : IsGreedyPolicy (twoBasis P c c_g γ) thetaStar2 φ_star)
    {β_g : ℝ} (hβ_g : 0 < β_g)
    (hφ_g : IsGreedyPolicy (twoBasis P c c_g γ) (thetaDiamond2 β_g) φ_g)
    (hPosDef_star : (autocorrelationMatrix (twoBasis P c c_g γ)
      (jointStationaryOfState (hUnichain_all thetaStar2 φ_star hφ_star).stationary
        (deterministicPolicyMatrix φ_star))).PosDef)
    (hPosDef_g : (autocorrelationMatrix (twoBasis P c c_g γ)
      (jointStationaryOfState (hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g).stationary
        (deterministicPolicyMatrix φ_g))).PosDef)
    (hzero_g : pbeMeanFlow P c γ (twoBasis P c c_g γ)
      (jointStationaryOfState (hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g).stationary
        (deterministicPolicyMatrix φ_g)) (thetaDiamond2 β_g) = 0)
    (hcont_star : thetaStar2 ∈ policyContinuityRegion (twoBasis P c c_g γ))
    (hcont_g : thetaDiamond2 β_g ∈ policyContinuityRegion (twoBasis P c c_g γ)) :
    let ψ := twoBasis P c c_g γ
    let ϖ_g := jointStationaryOfState (hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g).stationary
      (deterministicPolicyMatrix φ_g)
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∃ b₀ > (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ, ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        (∃ ε₀ > (0 : ℝ), ∃ b₁ > (0 : ℝ), ∀ θ : EuclideanSpace ℝ (Fin 2),
          b₁ ≤ ‖θ‖ → ⟪θ, tamedPbeMeanFlow P c γ ψ ν ε κ θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2) ∧
        (∃ B > (0 : ℝ),
          ∀ {α : ℕ → ℝ}, IsRobbinsMonroStepSize α →
          ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
            {θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {X : ℕ → Ω → S} {U : ℕ → Ω → A},
            IsTamedQLearningProcess P c γ ψ ν ε κ (fun _ x u ↦ ψ (x, u)) α ℱ μ θ X U →
            ∀ᵐ ω ∂μ,
              (∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) ∧ Filter.limsup (fun n ↦ ‖θ n ω‖) atTop ≤ B) ∧
        ∃ θ_t : EuclideanSpace ℝ (Fin 2),
          ‖θ_t - thetaDiamond2 β_g‖ ≤ b₀ * (ε + 1 / κ) ∧
          tamedPbeMeanFlow P c γ ψ ν ε κ θ_t = 0 ∧
          (∑ z : S × A, (ϖ_g z * (c z.1 z.2 - β_g * c_g z.1 z.2)) • ψ z) = 0 ∧
          θ_t ≠ thetaStar2 ∧
          ∃ A_star A_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
            HasFDerivAt (tamedPbeMeanFlow P c γ ψ ν ε κ) A_star thetaStar2 ∧
            A_star.IsHurwitzStable ∧
            HasFDerivAt (tamedPbeMeanFlow P c γ ψ ν ε κ) A_g θ_t ∧
            A_g.IsHurwitzStable ∧
            IsLocallyExpStableEq (tamedPbeMeanFlow P c γ ψ ν ε κ) thetaStar2 ∧
            IsLocallyExpStableEq (tamedPbeMeanFlow P c γ ψ ν ε κ) θ_t := by
  classical
  dsimp only
  set ψ := twoBasis P c c_g γ
  set hU_star := hUnichain_all thetaStar2 φ_star hφ_star
  set hU_g := hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g
  set ϖ_star := jointStationaryOfState hU_star.stationary (deterministicPolicyMatrix φ_star)
  set ϖ_g := jointStationaryOfState hU_g.stationary (deterministicPolicyMatrix φ_g)
  obtain ⟨c_neg_s, hc_neg_s, hquad_s⟩ :=
    exists_neg_quadratic_pbePolicyJacobian_of_onPolicy hP hγ₀.le hγ₁ ψ hU_star hPosDef_star
  obtain ⟨c_neg_g, hc_neg_g, hquad_g⟩ :=
    exists_neg_quadratic_pbePolicyJacobian_of_onPolicy hP hγ₀.le hγ₁ ψ hU_g hPosDef_g
  have hUnit_g := (isHurwitzStable_pbePolicyJacobian_of_onPolicy hP hγ₀.le hγ₁ ψ hU_g hPosDef_g).2
  obtain ⟨r_s, hr_s, Δ_s, hΔ_s, hgap_s⟩ :=
    exists_ball_strict_gap_of_mem_policyContinuityRegion hcont_star hφ_star
  obtain ⟨r_g, hr_g, Δ_g, hΔ_g, hgap_g⟩ :=
    exists_ball_strict_gap_of_mem_policyContinuityRegion hcont_g hφ_g
  obtain ⟨ε₁_s, hε₁_s0, _, κ₁_s, hκ₁_s0, _, _, C₆_s, hC₆_s, hflow_s⟩ :=
    exists_hasFDerivAt_tamedPbeMeanFlow_on_ball hP c hγ₀.le ψ hν hr_s hΔ_s hgap_s hU_star
  obtain ⟨ε₁_g, hε₁_g0, _, κ₁_g, _, C₅_g, hC₅_g, C₆_g, hC₆_g, hflow_g⟩ :=
    exists_hasFDerivAt_tamedPbeMeanFlow_on_ball hP c hγ₀.le ψ hν hr_g hΔ_g hgap_g hU_g
  obtain ⟨ε₁, hε₁0, hε₁1, b₀, hb₀, hres⟩ := exists_twoPBE_tamed_pair hc_neg_s hc_neg_g
    hquad_s hquad_g hUnit_g hzero_g
    (fun ε _ κ _ ↦ tamedPbeMeanFlow_thetaStar2_eq_zero hP c c_g hγ₀.le hγ₁ ν ε κ)
    hr_s hΔ_s hr_g hΔ_g hε₁_s0 hκ₁_s0 hC₆_s hε₁_g0 hC₅_g hC₆_g
    (fun {_ _} hε₀ hε_le hκ_ge {_} hθ ↦ (hflow_s hε₀ hε_le hκ_ge hθ).2) hflow_g
  obtain ⟨ε₂, hε₂0, _, hqt⟩ := prop_Qtamed (Ω := Ω) (mΩ := mΩ)
    hP c hγ₀ hγ₁ ψ hν hApU_W hPosDef_W
  have hsecond_sum : (∑ z : S × A, (ϖ_g z * (c z.1 z.2 - β_g * c_g z.1 z.2)) • ψ z) = 0 := by
    rw [← pbeMeanFlow_thetaDiamond2_eq hP c c_g hγ₀.le hγ₁ ϖ_g hβ_g.le]; exact hzero_g
  refine ⟨min ε₁ ε₂, lt_min hε₁0 hε₂0, lt_of_le_of_lt (min_le_left _ _) hε₁1, b₀, hb₀,
    fun ε hε ↦ ?_⟩
  obtain ⟨κ₁, hκ₁, hκ_res⟩ := hres ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  obtain ⟨κ₂, hκ₂, hκ_qt⟩ := hqt ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  refine ⟨max κ₁ κ₂, lt_of_lt_of_le hκ₁ (le_max_left _ _), fun κ hκ_ge ↦ ?_⟩
  obtain ⟨hlyap, hubq, -⟩ := hκ_qt κ (le_trans (le_max_right _ _) hκ_ge)
  obtain ⟨θ_t, h1, h2, h3⟩ := hκ_res κ (le_trans (le_max_left _ _) hκ_ge)
  exact ⟨hlyap, hubq, θ_t, h1, h2, hsecond_sum, h3⟩

end TwoPBEProp

/-! ### 2. $\varepsilon$-Greedy and MSBE-SGD Analogs (Sections 3.1 and 3.3) -/

section EpsGreedyAndMSBE

variable {S A : Type*} {d : ℕ}

/-- Randomized $\varepsilon$-greedy policy matrix
$\pi_\varepsilon^\theta(u \mid x) = (1 - \varepsilon)\mathbf{1}\{u = \phi^\theta(x)\} +
\varepsilon \nu(u)$ corresponding to the $\kappa = \infty$ limit of the tamed Gibbs policy. -/
noncomputable def epsGreedyPolicy [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix S A ℝ :=
  Matrix.of fun x u ↦
    (1 - ε) * deterministicPolicyMatrix (greedyPolicyChoice ψ θ) x u + ε * ν u

/-- Entrywise evaluation of `epsGreedyPolicy`. -/
@[simp] lemma epsGreedyPolicy_apply [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    epsGreedyPolicy ψ ν ε θ x u =
      (1 - ε) * deterministicPolicyMatrix (greedyPolicyChoice ψ θ) x u + ε * ν u := rfl

/-- `epsGreedyPolicy` is row-stochastic for $\varepsilon \in [0, 1]$ and a probability distribution
$\nu$. -/
lemma isStochasticMatrix_epsGreedyPolicy [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    IsStochasticMatrix (epsGreedyPolicy ψ ν ε θ) := by
  have hdet := isStochasticMatrix_deterministicPolicyMatrix (S := S) (greedyPolicyChoice ψ θ)
  rw [isStochasticMatrix_iff]
  refine ⟨fun x u ↦ add_nonneg (mul_nonneg (by linarith) (hdet.nonneg x u))
      (mul_nonneg hε₀ (hν.nonneg u)), fun x ↦ ?_⟩
  simp_rw [epsGreedyPolicy_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    hdet.row_sum x, hν.sum_eq_one]
  ring

/-- Induced state transition matrix under the $\varepsilon$-greedy policy. -/
noncomputable def epsGreedyStateMatrix [Fintype A] [Nonempty A] (P : S → A → S → ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix S S ℝ :=
  mdpPolicyTransitionMatrix P (epsGreedyPolicy ψ ν ε θ)

/-- Closed-form stationary joint distribution under the $\varepsilon$-greedy policy. -/
noncomputable def epsGreedyJointStationary [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : S × A → ℝ :=
  jointStationaryOfState (unichainStationaryVec (epsGreedyStateMatrix P ψ ν ε θ))
    (epsGreedyPolicy ψ ν ε θ)

/-- PBE mean-flow vector field under the $\varepsilon$-greedy policy. -/
noncomputable def epsGreedyPbeMeanFlow [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  pbeMeanFlow P c γ ψ (epsGreedyJointStationary P ψ ν ε θ) θ

/-- Under any $(\nu, \varepsilon)$, `epsGreedyPbeMeanFlow` vanishes at `thetaStar2`. -/
theorem epsGreedyPbeMeanFlow_thetaStar2_eq_zero
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ν : A → ℝ) (ε : ℝ) :
    epsGreedyPbeMeanFlow P c γ (twoBasis P c c_g γ) ν ε thetaStar2 = 0 :=
  pbeMeanFlow_thetaStar2_eq_zero hP c c_g hγ₀ hγ₁ _

private lemma epsGreedyJointStationary_const_on_ball
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin d)} {r₀ Δ : ℝ} {φ₀ : S → A} (hΔ : 0 < Δ)
    (hgap : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ x : S, ∀ u : A,
      u ≠ φ₀ x → Δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ₀ x))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Metric.closedBall θ₀ r₀) :
    let π_ε := Matrix.of fun x u ↦ (1 - ε) * deterministicPolicyMatrix φ₀ x u + ε * ν u
    epsGreedyPolicy ψ ν ε θ = π_ε ∧
    epsGreedyJointStationary P ψ ν ε θ =
      jointStationaryOfState (unichainStationaryVec (mdpPolicyTransitionMatrix P π_ε)) π_ε := by
  have hgreedy : greedyPolicyChoice ψ θ = φ₀ := by
    have hcont : θ ∈ policyContinuityRegion ψ := fun x ↦ ⟨φ₀ x, fun u hu ↦ by
      linarith [hΔ, hgap θ hθ x u hu]⟩
    refine eq_of_isGreedyPolicy_of_mem_policyContinuityRegion hcont
      (isGreedyPolicy_greedyPolicyChoice ψ θ) ((isGreedyPolicy_iff_le ..).mpr fun x u ↦ ?_)
    by_cases hu : u = φ₀ x
    · subst hu; exact le_rfl
    · linarith [hΔ, hgap θ hθ x u hu]
  have hpol : epsGreedyPolicy ψ ν ε θ =
      Matrix.of fun x u ↦ (1 - ε) * deterministicPolicyMatrix φ₀ x u + ε * ν u := by
    ext x u; simp [epsGreedyPolicy_apply, hgreedy]
  exact ⟨hpol, by simp [epsGreedyJointStationary, epsGreedyStateMatrix, hpol]⟩

private lemma pbeMeanFlow_affine_hasFDerivAt_on_ball
    [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin d)} {r₀ Δ : ℝ} {φ₀ : S → A} (hΔ : 0 < Δ)
    (hgap : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ x : S, ∀ u : A,
      u ≠ φ₀ x → Δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ₀ x))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Metric.ball θ₀ r₀) :
    HasFDerivAt (pbeMeanFlow P c γ ψ ϖ)
      (toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ φ₀)) θ := by
  let b := -(∑ z : S × A, (ϖ z * c z.1 z.2) • ψ z)
  have haff : HasFDerivAt (fun θ' ↦ toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ φ₀) θ' - b)
      (toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ φ₀)) θ :=
    (toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ φ₀)).hasFDerivAt.sub_const b
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hθ] with θ' hθ'
  have hmin (x' : S) : minQ ψ θ' x' = linearQ ψ θ' x' (φ₀ x') := by
    refine le_antisymm (minQ_le ψ θ' x' (φ₀ x')) ((le_minQ_iff ..).mpr fun u ↦ ?_)
    by_cases hu : u = φ₀ x'
    · subst hu; exact le_rfl
    · linarith [hΔ, hgap θ' (Metric.ball_subset_closedBall hθ') x' u hu]
  ext i
  simp only [pbeMeanFlow_def, bellmanResidual_def, hmin, linearQ_def, PiLp.inner_apply,
    PiLp.sub_apply, Matrix.toEuclideanCLM_apply_apply, pbePolicyJacobian_apply, b, PiLp.neg_apply]
  change (∑ z : S × A, (ϖ z * (-(∑ j : Fin d, ⟪θ'.ofLp j, (ψ z).ofLp j⟫_ℝ) + c z.1 z.2 +
      γ * ∑ x' : S, P z.1 z.2 x' * ∑ j : Fin d, ⟪θ'.ofLp j, (ψ (x', φ₀ x')).ofLp j⟫_ℝ)) •
        ψ z).ofLp i =
    ∑ j : Fin d, (-∑ z : S × A, ϖ z * (ψ z).ofLp i *
      ((ψ z).ofLp j - γ * ∑ x' : S, P z.1 z.2 x' * (ψ (x', φ₀ x')).ofLp j)) * θ'.ofLp j -
    -(∑ z : S × A, (ϖ z * c z.1 z.2) • ψ z).ofLp i
  rw [WithLp.ofLp_sum, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [sub_neg_eq_add]
  have hrhs_swap : ∑ j : Fin d, (-∑ z : S × A, ϖ z * (ψ z).ofLp i *
      ((ψ z).ofLp j - γ * ∑ x' : S, P z.1 z.2 x' * (ψ (x', φ₀ x')).ofLp j)) * θ'.ofLp j =
      ∑ z : S × A, ∑ j : Fin d, -(ϖ z * (ψ z).ofLp i *
        ((ψ z).ofLp j - γ * ∑ x' : S, P z.1 z.2 x' * (ψ (x', φ₀ x')).ofLp j) *
        θ'.ofLp j) := by
    trans ∑ j : Fin d, ∑ z : S × A, -(ϖ z * (ψ z).ofLp i *
        ((ψ z).ofLp j - γ * ∑ x' : S, P z.1 z.2 x' * (ψ (x', φ₀ x')).ofLp j) * θ'.ofLp j)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    · exact Finset.sum_comm
  rw [hrhs_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h1 : ∑ j : Fin d, -(ϖ z * (ψ z).ofLp i *
      ((ψ z).ofLp j - γ * ∑ x' : S, P z.1 z.2 x' * (ψ (x', φ₀ x')).ofLp j) * θ'.ofLp j) =
      ϖ z * (-(∑ j : Fin d, (ψ z).ofLp j * θ'.ofLp j) +
        γ * ∑ x' : S, P z.1 z.2 x' * ∑ j : Fin d, (ψ (x', φ₀ x')).ofLp j * θ'.ofLp j) *
        (ψ z).ofLp i := by
    have hsw : ∑ j : Fin d, (∑ x' : S, P z.1 z.2 x' * (ψ (x', φ₀ x')).ofLp j) * θ'.ofLp j =
        ∑ x' : S, P z.1 z.2 x' * ∑ j : Fin d, (ψ (x', φ₀ x')).ofLp j * θ'.ofLp j := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x' _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [mul_sub, sub_mul, neg_sub, Finset.sum_sub_distrib]
    have h2 : ∑ j : Fin d, ϖ z * (ψ z).ofLp i * (γ * ∑ x' : S, P z.1 z.2 x' *
          (ψ (x', φ₀ x')).ofLp j) * θ'.ofLp j =
        ϖ z * (ψ z).ofLp i * γ * ∑ j : Fin d, (∑ x' : S, P z.1 z.2 x' *
          (ψ (x', φ₀ x')).ofLp j) * θ'.ofLp j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, hsw]
    have h3 : ∑ j : Fin d, ϖ z * (ψ z).ofLp i * (ψ z).ofLp j * θ'.ofLp j =
        ϖ z * (ψ z).ofLp i * ∑ j : Fin d, (ψ z).ofLp j * θ'.ofLp j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h3]; ring
  rw [h1]; ring

/-- **Proposition `t:TwoPBE` ($\varepsilon$-greedy extension, line 3389)**: the exact
$\kappa = \infty$ analog of `prop_twoPBE` for the $\varepsilon$-greedy policy, yielding a spurious
locally exponentially stable equilibrium $\theta_t$ within $b_0 \varepsilon$ of
$\theta^\blacklozenge(\beta_g)$ satisfying `\eqref{e:SecondPBEsoln}` alongside $\theta^\star$. -/
theorem prop_twoPBE_epsGreedy
    {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {ν : A → ℝ} (hν : IsProbDist ν)
    (hUnichain_all : ∀ θ φ, IsGreedyPolicy (twoBasis P c c_g γ) θ φ →
      (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ)).IsUnichain)
    {φ_star φ_g : S → A}
    (hφ_star : IsGreedyPolicy (twoBasis P c c_g γ) thetaStar2 φ_star)
    {β_g : ℝ} (hβ_g : 0 < β_g)
    (hφ_g : IsGreedyPolicy (twoBasis P c c_g γ) (thetaDiamond2 β_g) φ_g)
    (hPosDef_star : (autocorrelationMatrix (twoBasis P c c_g γ)
      (jointStationaryOfState (hUnichain_all thetaStar2 φ_star hφ_star).stationary
        (deterministicPolicyMatrix φ_star))).PosDef)
    (hPosDef_g : (autocorrelationMatrix (twoBasis P c c_g γ)
      (jointStationaryOfState (hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g).stationary
        (deterministicPolicyMatrix φ_g))).PosDef)
    (hzero_g : pbeMeanFlow P c γ (twoBasis P c c_g γ)
      (jointStationaryOfState (hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g).stationary
        (deterministicPolicyMatrix φ_g)) (thetaDiamond2 β_g) = 0)
    (hcont_star : thetaStar2 ∈ policyContinuityRegion (twoBasis P c c_g γ))
    (hcont_g : thetaDiamond2 β_g ∈ policyContinuityRegion (twoBasis P c c_g γ)) :
    let ψ := twoBasis P c c_g γ
    let ϖ_g := jointStationaryOfState (hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g).stationary
      (deterministicPolicyMatrix φ_g)
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∃ b₀ > (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
        ∃ θ_t : EuclideanSpace ℝ (Fin 2),
          ‖θ_t - thetaDiamond2 β_g‖ ≤ b₀ * ε ∧
          epsGreedyPbeMeanFlow P c γ ψ ν ε θ_t = 0 ∧
          (∑ z : S × A, (ϖ_g z * (c z.1 z.2 - β_g * c_g z.1 z.2)) • ψ z) = 0 ∧
          θ_t ≠ thetaStar2 ∧
          ∃ A_star A_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
            HasFDerivAt (epsGreedyPbeMeanFlow P c γ ψ ν ε) A_star thetaStar2 ∧
            A_star.IsHurwitzStable ∧
            HasFDerivAt (epsGreedyPbeMeanFlow P c γ ψ ν ε) A_g θ_t ∧
            A_g.IsHurwitzStable ∧
            IsLocallyExpStableEq (epsGreedyPbeMeanFlow P c γ ψ ν ε) thetaStar2 ∧
            IsLocallyExpStableEq (epsGreedyPbeMeanFlow P c γ ψ ν ε) θ_t := by
  classical
  dsimp only
  set ψ := twoBasis P c c_g γ
  set hU_star := hUnichain_all thetaStar2 φ_star hφ_star
  set hU_g := hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g
  set ϖ_star := jointStationaryOfState hU_star.stationary (deterministicPolicyMatrix φ_star)
  set ϖ_g := jointStationaryOfState hU_g.stationary (deterministicPolicyMatrix φ_g)
  set A₀_star := pbePolicyJacobian P γ ψ ϖ_star φ_star
  set A₀_g := pbePolicyJacobian P γ ψ ϖ_g φ_g
  obtain ⟨c_neg_s, hc_neg_s, hquad_s⟩ :=
    exists_neg_quadratic_pbePolicyJacobian_of_onPolicy hP hγ₀.le hγ₁ ψ hU_star hPosDef_star
  obtain ⟨c_neg_g, hc_neg_g, hquad_g⟩ :=
    exists_neg_quadratic_pbePolicyJacobian_of_onPolicy hP hγ₀.le hγ₁ ψ hU_g hPosDef_g
  have hUnit_g : IsUnit A₀_g := (isHurwitzStable_pbePolicyJacobian_of_onPolicy hP hγ₀.le hγ₁ ψ
    hU_g hPosDef_g).2
  obtain ⟨r_s, hr_s, Δ_s, hΔ_s, hgap_s⟩ :=
    exists_ball_strict_gap_of_mem_policyContinuityRegion hcont_star hφ_star
  obtain ⟨r_g, hr_g, Δ_g, hΔ_g, hgap_g⟩ :=
    exists_ball_strict_gap_of_mem_policyContinuityRegion hcont_g hφ_g
  obtain ⟨δ_s, hδ_s, C_s, hC_s, hpert_s⟩ :=
    exists_jointStationary_perturbation_bound hP φ_star hU_star
  obtain ⟨δ_g, hδ_g, C_g, hC_g, hpert_g⟩ := exists_jointStationary_perturbation_bound hP φ_g hU_g
  set Mψ : ℝ := ∑ z : S × A, ‖ψ z‖ + 1
  set Mc : ℝ := ∑ z : S × A, |c z.1 z.2| + 1
  set cardSA : ℝ := (Fintype.card (S × A) : ℝ)
  set Ljac : ℝ := 4 * cardSA * (1 + γ) * Mψ ^ 2 + 1
  set B_res_g : ℝ := (1 + γ) * (‖thetaDiamond2 β_g‖ + r_g) * Mψ + Mc
  set Lflow_g : ℝ := cardSA * C_g * B_res_g * Mψ + 1
  set normInv_g : ℝ := ‖toEuclideanCLM (𝕜 := ℝ) A₀_g⁻¹‖
  set b₀ : ℝ := 2 * (normInv_g + 1) * Lflow_g + 1
  have hb₀_pos : 0 < b₀ := by positivity
  set r_ball : ℝ := min (r_g / 2) (1 / 2)
  set err_g : ℝ := min (c_neg_g / 2) (1 / (2 * (normInv_g + 1)))
  set ε_γ : ℝ := min (min (1 / 2) (min δ_s δ_g)) (min ((c_neg_s / 2) / (Ljac * C_s + 1))
    (min (err_g / (Ljac * C_g + 1)) (r_ball / b₀)))
  have hε_γ0 : 0 < ε_γ := by
    have hL : 0 < Ljac := by dsimp [Ljac, cardSA]; positivity
    have hrg : 0 < r_ball := lt_min (half_pos hr_g) (by norm_num)
    have heg : 0 < err_g := lt_min (half_pos hc_neg_g) (by positivity)
    dsimp [ε_γ]; positivity
  have hε_γ1 : ε_γ < 1 := lt_of_le_of_lt (min_le_left _ _)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  refine ⟨ε_γ, hε_γ0, hε_γ1, b₀, hb₀_pos, fun ε hε ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hε.1.le
  have hε_le1 : ε ≤ 1 := hε.2.le.trans hε_γ1.le
  have hε_le_δs : ε ≤ δ_s := hε.2.le.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le_δg : ε ≤ δ_g := hε.2.le.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hν_le1 : ∀ u : A, ν u ≤ 1 := fun u ↦ by
    rw [← hν.sum_eq_one]; exact Finset.single_le_sum (fun v _ ↦ hν.nonneg v) (Finset.mem_univ u)
  have hpol_err : ∀ (φ₀ : S → A) (x : S) (u : A),
      |(Matrix.of fun x' u' ↦ (1 - ε) * deterministicPolicyMatrix φ₀ x' u' + ε * ν u') x u -
        deterministicPolicyMatrix φ₀ x u| ≤ ε := fun φ₀ x u ↦ by
    have hdet_01 : 0 ≤ deterministicPolicyMatrix φ₀ x u ∧
        deterministicPolicyMatrix φ₀ x u ≤ 1 := by
      rw [deterministicPolicyMatrix_apply]; split_ifs <;> norm_num
    have hν_err : |ν u - deterministicPolicyMatrix φ₀ x u| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hν.nonneg u, hdet_01.2], by linarith [hν_le1 u, hdet_01.1]⟩
    have heq : (Matrix.of fun x' u' ↦ (1 - ε) * deterministicPolicyMatrix φ₀ x' u' + ε * ν u') x u -
        deterministicPolicyMatrix φ₀ x u = ε * (ν u - deterministicPolicyMatrix φ₀ x u) := by
      simp only [Matrix.of_apply]; ring
    rw [heq, abs_mul, abs_of_nonneg hε_nn]
    exact (mul_le_mul_of_nonneg_left hν_err hε_nn).trans_eq (mul_one ε)
  have hjac_lip : ∀ (φ : S → A) (ϖ₁ ϖ₂ : S × A → ℝ) (η : ℝ), 0 ≤ η →
      (∀ z, |ϖ₁ z - ϖ₂ z| ≤ η) →
      ‖toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ₁ φ) -
        toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ₂ φ)‖ ≤ Ljac * η := by
    intro φ ϖ₁ ϖ₂ η hη hϖ
    have hψ_le : ∀ z : S × A, ‖ψ z‖ ≤ Mψ := fun z ↦ by
      linarith [Finset.single_le_sum (fun w _ ↦ norm_nonneg (ψ w)) (Finset.mem_univ z)]
    rw [← map_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [Ljac, cardSA]; positivity) fun h ↦ ?_
    have hcoord : ∀ i : Fin 2, |(toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ₁ φ -
        pbePolicyJacobian P γ ψ ϖ₂ φ) h) i| ≤ 2 * cardSA * ((1 + γ) * Mψ ^ 2) * η * ‖h‖ :=
      fun i ↦ by
        rw [Matrix.toEuclideanCLM_apply_apply]
        have hj_le : ∀ j : Fin 2, |((pbePolicyJacobian P γ ψ ϖ₁ φ -
            pbePolicyJacobian P γ ψ ϖ₂ φ) i j)| ≤ cardSA * ((1 + γ) * Mψ ^ 2) * η := fun j ↦ by
          simp only [Matrix.sub_apply, pbePolicyJacobian_apply]
          have heq : -∑ z : S × A, ϖ₁ z * ψ z i *
                (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j) -
              (-∑ z : S × A, ϖ₂ z * ψ z i *
                (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j)) =
              ∑ z : S × A, (ϖ₂ z - ϖ₁ z) * ψ z i *
                (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j) := by
            rw [neg_sub_neg, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ ↦ by ring
          rw [heq]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
            ((1 + γ) * Mψ ^ 2) * η) fun z _ ↦ ?_).trans_eq (by simp [cardSA]; ring))
          rw [abs_mul, abs_mul]
          have hi : |ψ z i| ≤ Mψ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (ψ z) i).trans
            (hψ_le z)
          have hPsum : |∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j| ≤ Mψ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x' _ ↦ ?_).trans
              (by rw [← Finset.sum_mul, hP.sum_eq_one z.1 z.2, one_mul]))
            rw [abs_mul, abs_of_nonneg (hP.nonneg z.1 z.2 x')]
            exact mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (ψ (x', φ x')) j).trans (hψ_le _))
              (hP.nonneg z.1 z.2 x')
          have hfac : |ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ x') j| ≤ (1 + γ) * Mψ := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hγ₀.le]
            exact (add_le_add
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (ψ z) j).trans (hψ_le z))
              (mul_le_mul_of_nonneg_left hPsum hγ₀.le)).trans_eq (by ring)
          have hϖ_z : |ϖ₂ z - ϖ₁ z| ≤ η := by rw [abs_sub_comm]; exact hϖ z
          exact (mul_le_mul (mul_le_mul hϖ_z hi (abs_nonneg _) hη) hfac (abs_nonneg _)
            (by positivity)).trans_eq (by ring)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hfin : ∑ j : Fin 2, |(pbePolicyJacobian P γ ψ ϖ₁ φ -
            pbePolicyJacobian P γ ψ ϖ₂ φ) i j * h j| ≤
            ∑ _j : Fin 2, cardSA * ((1 + γ) * Mψ ^ 2) * η * ‖h‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hj_le j) (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le h j)
            (abs_nonneg _) (by dsimp [cardSA]; positivity)
        refine hfin.trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
    have hnorm_v : ∀ v : EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin 2, |v i| ≤ 2 * cardSA * ((1 + γ) * Mψ ^ 2) * η * ‖h‖) →
        ‖v‖ ≤ Ljac * η * ‖h‖ := fun v hv ↦ by
      have hsq : ‖v‖ ^ 2 ≤ (Ljac * η * ‖h‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum2 : ∑ i : Fin 2, ‖v i‖ ^ 2 ≤
            ∑ _i : Fin 2, (2 * cardSA * ((1 + γ) * Mψ ^ 2) * η * ‖h‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [(abs_le.mp (hv i)).1])
              (by linarith [(abs_le.mp (hv i)).2])
        refine hsum2.trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hle2 : 2 * (2 * cardSA * ((1 + γ) * Mψ ^ 2) * η * ‖h‖) ^ 2 ≤
            (4 * cardSA * (1 + γ) * Mψ ^ 2 * η * ‖h‖) ^ 2 := by
          have hs2 : (4 * cardSA * (1 + γ) * Mψ ^ 2 * η * ‖h‖) ^ 2 =
              2 * (2 * (2 * cardSA * ((1 + γ) * Mψ ^ 2) * η * ‖h‖) ^ 2) := by ring
          rw [hs2]; nlinarith [sq_nonneg (2 * cardSA * ((1 + γ) * Mψ ^ 2) * η * ‖h‖)]
        refine hle2.trans ?_
        have hL : 4 * cardSA * (1 + γ) * Mψ ^ 2 * η * ‖h‖ ≤ Ljac * η * ‖h‖ := by
          have h0 : 0 ≤ η * ‖h‖ := mul_nonneg hη (norm_nonneg h)
          calc 4 * cardSA * (1 + γ) * Mψ ^ 2 * η * ‖h‖
              = (4 * cardSA * (1 + γ) * Mψ ^ 2) * (η * ‖h‖) := by ring
            _ ≤ Ljac * (η * ‖h‖) := mul_le_mul_of_nonneg_right (by dsimp [Ljac]; linarith) h0
            _ = Ljac * η * ‖h‖ := by ring
        exact pow_le_pow_left₀ (by dsimp [cardSA]; positivity) hL 2
      exact le_of_sq_le_sq hsq (by dsimp [Ljac, cardSA]; positivity)
    exact hnorm_v _ hcoord
  let π_ε_star := Matrix.of fun x u ↦ (1 - ε) * deterministicPolicyMatrix φ_star x u + ε * ν u
  let π_ε_g := Matrix.of fun x u ↦ (1 - ε) * deterministicPolicyMatrix φ_g x u + ε * ν u
  let ϖ_ε_star :=
    jointStationaryOfState (unichainStationaryVec (mdpPolicyTransitionMatrix P π_ε_star)) π_ε_star
  let ϖ_ε_g :=
    jointStationaryOfState (unichainStationaryVec (mdpPolicyTransitionMatrix P π_ε_g)) π_ε_g
  have hst_star : IsStochasticMatrix π_ε_star := by
    have hdet := isStochasticMatrix_deterministicPolicyMatrix (S := S) φ_star
    rw [isStochasticMatrix_iff]
    refine ⟨fun x u ↦ add_nonneg (mul_nonneg (by linarith) (hdet.nonneg x u))
        (mul_nonneg hε_nn (hν.nonneg u)), fun x ↦ ?_⟩
    simp only [π_ε_star, Matrix.of_apply]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdet.row_sum x, hν.sum_eq_one]
    ring
  have hst_g : IsStochasticMatrix π_ε_g := by
    have hdet := isStochasticMatrix_deterministicPolicyMatrix (S := S) φ_g
    rw [isStochasticMatrix_iff]
    refine ⟨fun x u ↦ add_nonneg (mul_nonneg (by linarith) (hdet.nonneg x u))
        (mul_nonneg hε_nn (hν.nonneg u)), fun x ↦ ?_⟩
    simp only [π_ε_g, Matrix.of_apply]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdet.row_sum x, hν.sum_eq_one]
    ring
  have hϖ_err_star : ∀ z, |ϖ_ε_star z - ϖ_star z| ≤ C_s * ε := fun z ↦
    hpert_s hst_star hε_nn hε_le_δs (hpol_err φ_star) z
  have hϖ_err_g : ∀ z, |ϖ_ε_g z - ϖ_g z| ≤ C_g * ε := fun z ↦
    hpert_g hst_g hε_nn hε_le_δg (hpol_err φ_g) z
  have hconst_star : ∀ θ ∈ Metric.closedBall thetaStar2 r_s,
      epsGreedyPbeMeanFlow P c γ ψ ν ε θ = pbeMeanFlow P c γ ψ ϖ_ε_star θ := fun θ hθ ↦ by
    rw [epsGreedyPbeMeanFlow,
      (epsGreedyJointStationary_const_on_ball P ψ ν ε hΔ_s hgap_s hθ).2]
  have hconst_g : ∀ θ ∈ Metric.closedBall (thetaDiamond2 β_g) r_g,
      epsGreedyPbeMeanFlow P c γ ψ ν ε θ = pbeMeanFlow P c γ ψ ϖ_ε_g θ := fun θ hθ ↦ by
    rw [epsGreedyPbeMeanFlow,
      (epsGreedyJointStationary_const_on_ball P ψ ν ε hΔ_g hgap_g hθ).2]
  set r_t : ℝ := b₀ * ε
  have hr_t_pos : 0 < r_t := mul_pos hb₀_pos hε.1
  have hrad_le : r_t ≤ r_ball := by
    have hε_r : ε ≤ r_ball / b₀ := hε.2.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    calc b₀ * ε ≤ b₀ * (r_ball / b₀) := mul_le_mul_of_nonneg_left hε_r hb₀_pos.le
      _ = r_ball := by field_simp [hb₀_pos.ne']
  have hsub_ball : Metric.closedBall (thetaDiamond2 β_g) r_t ⊆
      Metric.ball (thetaDiamond2 β_g) r_g :=
    Metric.closedBall_subset_ball (hrad_le.trans_lt (lt_of_le_of_lt (min_le_left _ _)
      (half_lt_self hr_g)))
  let A_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ_ε_g φ_g)
  have hAg_close : ‖A_g - toEuclideanCLM (𝕜 := ℝ) A₀_g‖ ≤ err_g := by
    refine (hjac_lip φ_g ϖ_ε_g ϖ_g (C_g * ε) (mul_nonneg hC_g.le hε_nn) hϖ_err_g).trans ?_
    have hε_g : ε ≤ err_g / (Ljac * C_g + 1) := hε.2.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hpos : 0 < Ljac * C_g + 1 := by dsimp [Ljac, cardSA]; positivity
    calc Ljac * (C_g * ε) = (Ljac * C_g) * ε := by ring
      _ ≤ (Ljac * C_g + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_nn
      _ ≤ (Ljac * C_g + 1) * (err_g / (Ljac * C_g + 1)) :=
          mul_le_mul_of_nonneg_left hε_g hpos.le
      _ = err_g := by field_simp [hpos.ne']
  have hderiv_g_all : ∀ θ ∈ Metric.closedBall (thetaDiamond2 β_g) r_t,
      HasFDerivAt (epsGreedyPbeMeanFlow P c γ ψ ν ε) A_g θ := fun θ hθ ↦ by
    refine (pbeMeanFlow_affine_hasFDerivAt_on_ball P c γ ψ ϖ_ε_g hΔ_g hgap_g
      (hsub_ball hθ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (hsub_ball hθ)] with θ' hθ'
    exact hconst_g θ' (Metric.ball_subset_closedBall hθ')
  have hf0_g : ‖epsGreedyPbeMeanFlow P c γ ψ ν ε (thetaDiamond2 β_g)‖ ≤
      r_t / (2 * (normInv_g + 1)) := by
    rw [hconst_g _ (Metric.mem_closedBall_self hr_g.le)]
    have h0 := hzero_g
    change pbeMeanFlow P c γ ψ ϖ_g (thetaDiamond2 β_g) = 0 at h0
    have hB_nn : 0 ≤ B_res_g := by dsimp [B_res_g, Mψ, Mc]; positivity
    have hdiff : ‖pbeMeanFlow P c γ ψ ϖ_ε_g (thetaDiamond2 β_g)‖ ≤ Lflow_g * ε := by
      rw [← sub_zero (pbeMeanFlow P c γ ψ ϖ_ε_g (thetaDiamond2 β_g)), ← h0,
        pbeMeanFlow_def, pbeMeanFlow_def, ← Finset.sum_sub_distrib]
      have hψ_le : ∀ z : S × A, ‖ψ z‖ ≤ Mψ := fun z ↦ by
        linarith [Finset.single_le_sum (fun w _ ↦ norm_nonneg (ψ w)) (Finset.mem_univ z)]
      have hc_le : ∀ z : S × A, |c z.1 z.2| ≤ Mc := fun z ↦ by
        linarith [Finset.single_le_sum (fun w _ ↦ abs_nonneg (c w.1 w.2)) (Finset.mem_univ z)]
      have hres_le : ∀ z : S × A,
          |bellmanResidual P c γ ψ (thetaDiamond2 β_g) z.1 z.2| ≤ B_res_g := fun z ↦ by
        have hq : ∀ x u, |linearQ ψ (thetaDiamond2 β_g) x u| ≤
            (‖thetaDiamond2 β_g‖ + r_g) * Mψ := fun x u ↦ by
          rw [linearQ_def]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (by linarith [norm_nonneg (thetaDiamond2 β_g), hr_g]) (hψ_le (x, u))
              (norm_nonneg _) (by positivity))
        have hmin : ∀ x' : S, minQ ψ (thetaDiamond2 β_g) x' =
            linearQ ψ (thetaDiamond2 β_g) x' (φ_g x') := fun x' ↦ by
          refine le_antisymm (minQ_le _ _ _ _) ((le_minQ_iff ..).mpr fun u ↦ ?_)
          by_cases hu : u = φ_g x'
          · subst hu; exact le_rfl
          · linarith [hΔ_g, hgap_g _ (Metric.mem_closedBall_self hr_g.le) x' u hu]
        rw [bellmanResidual_def]; simp_rw [hmin]
        have hP_sum : |∑ x' : S, P z.1 z.2 x' *
            linearQ ψ (thetaDiamond2 β_g) x' (φ_g x')| ≤
            (‖thetaDiamond2 β_g‖ + r_g) * Mψ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x' _ ↦ ?_).trans
            (by rw [← Finset.sum_mul, hP.sum_eq_one z.1 z.2, one_mul]))
          rw [abs_mul, abs_of_nonneg (hP.nonneg z.1 z.2 x')]
          exact mul_le_mul_of_nonneg_left (hq x' (φ_g x')) (hP.nonneg z.1 z.2 x')
        have h1 : |-linearQ ψ (thetaDiamond2 β_g) z.1 z.2 + c z.1 z.2 +
              γ * ∑ x' : S, P z.1 z.2 x' * linearQ ψ (thetaDiamond2 β_g) x' (φ_g x')| ≤
            (‖thetaDiamond2 β_g‖ + r_g) * Mψ + Mc + γ * ((‖thetaDiamond2 β_g‖ + r_g) * Mψ) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add ?_ (hc_le z))) ?_)
          · rw [abs_neg]; exact hq z.1 z.2
          · rw [abs_mul, abs_of_nonneg hγ₀.le]
            exact mul_le_mul_of_nonneg_left hP_sum hγ₀.le
        have h2 : (‖thetaDiamond2 β_g‖ + r_g) * Mψ + Mc +
            γ * ((‖thetaDiamond2 β_g‖ + r_g) * Mψ) = B_res_g := by
          dsimp [B_res_g]; ring
        exact h1.trans_eq h2
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
        C_g * ε * B_res_g * Mψ) fun z _ ↦ ?_).trans ?_)
      · rw [← sub_smul, ← sub_mul, norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul (hϖ_err_g z) (hres_le z) (abs_nonneg _)
          (mul_nonneg hC_g.le hε_nn)) (hψ_le z) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hC_g.le hε_nn) hB_nn)
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc (Fintype.card (S × A) : ℝ) * (C_g * ε * B_res_g * Mψ)
            = (cardSA * C_g * B_res_g * Mψ) * ε := by dsimp [cardSA]; ring
          _ ≤ Lflow_g * ε := mul_le_mul_of_nonneg_right (by dsimp [Lflow_g]; linarith) hε_nn
    refine hdiff.trans ?_
    have hpos : 0 < 2 * (normInv_g + 1) := by positivity
    rw [le_div_iff₀ hpos]
    calc Lflow_g * ε * (2 * (normInv_g + 1))
        = (2 * (normInv_g + 1) * Lflow_g) * ε := by ring
      _ ≤ b₀ * ε := mul_le_mul_of_nonneg_right (by dsimp [b₀]; linarith) hε_nn
  obtain ⟨θ_t, hθ_t_mem, hθ_t_zero⟩ := exists_zero_on_closedBall_of_hasFDerivAt_close hr_t_pos
    hUnit_g (fun θ hθ ↦ ⟨A_g, hderiv_g_all θ hθ, hAg_close.trans (min_le_right _ _)⟩) hf0_g
  have hθ_t_norm : ‖θ_t - thetaDiamond2 β_g‖ ≤ b₀ * ε := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hθ_t_mem
  have hθ_t_ne : θ_t ≠ thetaStar2 := by
    intro heq
    rw [heq] at hθ_t_norm
    have h1 := one_le_norm_thetaStar2_sub_thetaDiamond2 β_g
    have hlt : r_t < 1 := hrad_le.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    linarith
  let A_star : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ ϖ_ε_star φ_star)
  have hA_star_deriv : HasFDerivAt (epsGreedyPbeMeanFlow P c γ ψ ν ε) A_star thetaStar2 := by
    refine (pbeMeanFlow_affine_hasFDerivAt_on_ball P c γ ψ ϖ_ε_star hΔ_s hgap_s
      (Metric.mem_ball_self hr_s)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_s)] with θ' hθ'
    exact hconst_star θ' (Metric.ball_subset_closedBall hθ')
  have hA_star_hurw : A_star.IsHurwitzStable := by
    refine isHurwitzStable_clm_of_close_neg_quadratic hquad_s ?_
    refine (hjac_lip φ_star ϖ_ε_star ϖ_star (C_s * ε) (mul_nonneg hC_s.le hε_nn)
      hϖ_err_star).trans_lt ?_
    have hε_s : ε ≤ (c_neg_s / 2) / (Ljac * C_s + 1) := hε.2.le.trans ((min_le_right _ _).trans
      (min_le_left _ _))
    have hpos : 0 < Ljac * C_s + 1 := by dsimp [Ljac, cardSA]; positivity
    calc Ljac * (C_s * ε) = (Ljac * C_s) * ε := by ring
      _ ≤ (Ljac * C_s + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_nn
      _ ≤ (Ljac * C_s + 1) * ((c_neg_s / 2) / (Ljac * C_s + 1)) :=
          mul_le_mul_of_nonneg_left hε_s hpos.le
      _ = c_neg_s / 2 := by field_simp [hpos.ne']
      _ < c_neg_s := half_lt_self hc_neg_s
  have hA_g_deriv : HasFDerivAt (epsGreedyPbeMeanFlow P c γ ψ ν ε) A_g θ_t :=
    hderiv_g_all θ_t hθ_t_mem
  have hA_g_hurw : A_g.IsHurwitzStable :=
    isHurwitzStable_clm_of_close_neg_quadratic hquad_g
      (hAg_close.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hc_neg_g)))
  have hsecond_sum : (∑ z : S × A, (ϖ_g z * (c z.1 z.2 - β_g * c_g z.1 z.2)) • ψ z) = 0 := by
    rw [← pbeMeanFlow_thetaDiamond2_eq hP c c_g hγ₀.le hγ₁ ϖ_g hβ_g.le]; exact hzero_g
  exact ⟨θ_t, hθ_t_norm, hθ_t_zero, hsecond_sum, hθ_t_ne, A_star, A_g, hA_star_deriv,
    hA_star_hurw, hA_g_deriv, hA_g_hurw,
    ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable
      (epsGreedyPbeMeanFlow_thetaStar2_eq_zero hP c c_g hγ₀.le hγ₁ ν ε) hA_star_deriv hA_star_hurw,
    ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hθ_t_zero hA_g_deriv hA_g_hurw⟩

/-- **Proposition `t:TwoPBE` (MSBE-SGD analog, Section 3.3, line 3538)**: under the hypotheses of
`prop_twoPBE` with `msbeMeanFlow P c γ ψ ϖ_g φ_g (thetaDiamond2 β_g) = 0`, MSBE-SGD under the
$(\varepsilon, \kappa)$-tamed Gibbs policy preserves `\eqref{e:QuadLyapQ}` and `\eqref{e:UBQ}` from
`prop_QSGDtamed` for the reduced $\varepsilon_\gamma$ and increased $\kappa_{\varepsilon,\gamma}$
while simultaneously admitting two distinct Hurwitz-stable, locally exponentially asymptotically
stable equilibria near $\theta^\star$ and $\theta^\blacklozenge(\beta_g)$ satisfying the MSBE
analog of `\eqref{e:SecondPBEsoln}`. -/
theorem prop_twoPBE_msbe
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c c_g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU_W : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef_W : (autocorrelationMatrix (twoBasis P c c_g γ)
      (jointStationaryOfState hApU_W.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef)
    (hUnichain_all : ∀ θ φ, IsGreedyPolicy (twoBasis P c c_g γ) θ φ →
      (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ)).IsUnichain)
    {φ_star φ_g : S → A}
    (hφ_star : IsGreedyPolicy (twoBasis P c c_g γ) thetaStar2 φ_star)
    {β_g : ℝ} (hβ_g : 0 < β_g)
    (hφ_g : IsGreedyPolicy (twoBasis P c c_g γ) (thetaDiamond2 β_g) φ_g)
    (hPosDef_star : (autocorrelationMatrix (twoBasis P c c_g γ)
      (jointStationaryOfState (hUnichain_all thetaStar2 φ_star hφ_star).stationary
        (deterministicPolicyMatrix φ_star))).PosDef)
    (hPosDef_g : (autocorrelationMatrix (twoBasis P c c_g γ)
      (jointStationaryOfState (hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g).stationary
        (deterministicPolicyMatrix φ_g))).PosDef)
    (hzero_g : msbeMeanFlow P c γ (twoBasis P c c_g γ)
      (jointStationaryOfState (hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g).stationary
        (deterministicPolicyMatrix φ_g)) φ_g (thetaDiamond2 β_g) = 0)
    (hcont_star : thetaStar2 ∈ policyContinuityRegion (twoBasis P c c_g γ))
    (hcont_g : thetaDiamond2 β_g ∈ policyContinuityRegion (twoBasis P c c_g γ))
    (φRule : EuclideanSpace ℝ (Fin 2) → S → A)
    (hφRule : ∀ θ, IsGreedyPolicy (twoBasis P c c_g γ) θ (φRule θ)) :
    let ψ := twoBasis P c c_g γ
    let ϖ_g := jointStationaryOfState (hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g).stationary
      (deterministicPolicyMatrix φ_g)
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∃ b₀ > (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ, ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        (∃ ε₀ > (0 : ℝ), ∃ b₁ > (0 : ℝ), ∀ (φRule' : EuclideanSpace ℝ (Fin 2) → S → A),
          (∀ θ', IsGreedyPolicy ψ θ' (φRule' θ')) →
          ∀ θ : EuclideanSpace ℝ (Fin 2), b₁ ≤ ‖θ‖ →
            ⟪θ, tamedMsbeMeanFlow P c γ ψ ν ε κ φRule' θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2) ∧
        (∃ B > (0 : ℝ),
          ∀ (φRule' : EuclideanSpace ℝ (Fin 2) → S → A),
            (∀ θ', IsGreedyPolicy ψ θ' (φRule' θ')) →
            ∀ {α : ℕ → ℝ}, IsRobbinsMonroStepSize α →
            ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
              {θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {X : ℕ → Ω → S} {U : ℕ → Ω → A},
              IsTamedQLearningProcess P c γ ψ ν ε κ
                (fun θ' x u ↦ msbeElig P γ ψ (φRule' θ') x u) α ℱ μ θ X U →
              ∀ᵐ ω ∂μ,
                (∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) ∧ Filter.limsup (fun n ↦ ‖θ n ω‖) atTop ≤ B) ∧
        ∃ θ_t : EuclideanSpace ℝ (Fin 2),
          ‖θ_t - thetaDiamond2 β_g‖ ≤ b₀ * (ε + 1 / κ) ∧
          tamedMsbeMeanFlow P c γ ψ ν ε κ φRule θ_t = 0 ∧
          (∑ z : S × A,
            (ϖ_g z * (c z.1 z.2 - β_g * c_g z.1 z.2)) • msbeElig P γ ψ φ_g z.1 z.2) = 0 ∧
          θ_t ≠ thetaStar2 ∧
          ∃ A_star A_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
            HasFDerivAt (tamedMsbeMeanFlow P c γ ψ ν ε κ φRule) A_star thetaStar2 ∧
            A_star.IsHurwitzStable ∧
            HasFDerivAt (tamedMsbeMeanFlow P c γ ψ ν ε κ φRule) A_g θ_t ∧
            A_g.IsHurwitzStable ∧
            IsLocallyExpStableEq (tamedMsbeMeanFlow P c γ ψ ν ε κ φRule) thetaStar2 ∧
            IsLocallyExpStableEq (tamedMsbeMeanFlow P c γ ψ ν ε κ φRule) θ_t := by
  classical
  dsimp only
  set ψ := twoBasis P c c_g γ
  set hU_star := hUnichain_all thetaStar2 φ_star hφ_star
  set hU_g := hUnichain_all (thetaDiamond2 β_g) φ_g hφ_g
  set ϖ_g := jointStationaryOfState hU_g.stationary (deterministicPolicyMatrix φ_g)
  obtain ⟨c_neg_s, hc_neg_s, hquad_s⟩ :=
    exists_neg_quadratic_msbePolicyJacobian_of_onPolicy hP hγ₀.le hγ₁ ψ hU_star hPosDef_star
  obtain ⟨c_neg_g, hc_neg_g, hquad_g⟩ :=
    exists_neg_quadratic_msbePolicyJacobian_of_onPolicy hP hγ₀.le hγ₁ ψ hU_g hPosDef_g
  have hUnit_g := (isHurwitzStable_msbePolicyJacobian_of_onPolicy hP hγ₀.le hγ₁ ψ hU_g hPosDef_g).2
  obtain ⟨r_s, hr_s, Δ_s, hΔ_s, hgap_s⟩ :=
    exists_ball_strict_gap_of_mem_policyContinuityRegion hcont_star hφ_star
  obtain ⟨r_g, hr_g, Δ_g, hΔ_g, hgap_g⟩ :=
    exists_ball_strict_gap_of_mem_policyContinuityRegion hcont_g hφ_g
  obtain ⟨ε₁_s, hε₁_s0, _, κ₁_s, hκ₁_s0, _, _, C₆_s, hC₆_s, hflow_s⟩ :=
    exists_hasFDerivAt_tamedMsbeMeanFlow_on_ball hP c hγ₀.le ψ hν hr_s hΔ_s hgap_s hU_star
      φRule hφRule
  obtain ⟨ε₁_g, hε₁_g0, _, κ₁_g, _, C₅_g, hC₅_g, C₆_g, hC₆_g, hflow_g⟩ :=
    exists_hasFDerivAt_tamedMsbeMeanFlow_on_ball hP c hγ₀.le ψ hν hr_g hΔ_g hgap_g hU_g
      φRule hφRule
  obtain ⟨ε₁, hε₁0, hε₁1, b₀, hb₀, hres⟩ := exists_twoPBE_tamed_pair hc_neg_s hc_neg_g
    hquad_s hquad_g hUnit_g hzero_g
    (fun ε _ κ _ ↦ by
      change msbeMeanFlow P c γ ψ (tamedJointStationary P ψ ν ε κ thetaStar2)
        (φRule thetaStar2) thetaStar2 = 0
      exact msbeMeanFlow_thetaStar2_eq_zero hP c c_g hγ₀.le hγ₁ _ _)
    hr_s hΔ_s hr_g hΔ_g hε₁_s0 hκ₁_s0 hC₆_s hε₁_g0 hC₅_g hC₆_g
    (fun {_ _} hε₀ hε_le hκ_ge {_} hθ ↦ (hflow_s hε₀ hε_le hκ_ge hθ).2) hflow_g
  obtain ⟨ε₂, hε₂0, _, hqsgd⟩ := prop_QSGDtamed (Ω := Ω) (mΩ := mΩ)
    hP c hγ₀ hγ₁ ψ hν hApU_W hPosDef_W
  have hsecond_sum :
      (∑ z : S × A, (ϖ_g z * (c z.1 z.2 - β_g * c_g z.1 z.2)) •
        msbeElig P γ ψ φ_g z.1 z.2) = 0 := by
    rw [← msbeMeanFlow_thetaDiamond2_eq hP c c_g hγ₀.le hγ₁ ϖ_g φ_g hβ_g.le]
    exact hzero_g
  refine ⟨min ε₁ ε₂, lt_min hε₁0 hε₂0, lt_of_le_of_lt (min_le_left _ _) hε₁1, b₀, hb₀,
    fun ε hε ↦ ?_⟩
  obtain ⟨κ₁, hκ₁, hκ_res⟩ := hres ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  obtain ⟨κ₂, hκ₂, hκ_qsgd⟩ := hqsgd ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  refine ⟨max κ₁ κ₂, lt_of_lt_of_le hκ₁ (le_max_left _ _), fun κ hκ_ge ↦ ?_⟩
  obtain ⟨hlyap, hubq, -, -⟩ := hκ_qsgd κ (le_trans (le_max_right _ _) hκ_ge)
  obtain ⟨θ_t, h1, h2, h3⟩ := hκ_res κ (le_trans (le_max_left _ _) hκ_ge)
  exact ⟨hlyap, hubq, θ_t, h1, h2, hsecond_sum, h3⟩

end EpsGreedyAndMSBE

end Papers.arxiv_2602_06146
