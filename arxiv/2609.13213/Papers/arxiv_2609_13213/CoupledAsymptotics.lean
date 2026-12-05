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

public import Papers.arxiv_2609_13213.CoupledWellPosedness
public import Papers.arxiv_2609_13213.SingleCellAsymptotics

/-!
# Coupled Two-Cell 6D Asymptotic Oscillation Bounds and Remark 4.5
(`\eqref{condi6d}`)

This file formalizes:
1. **Unweighted 6D Lyapunov generator bound (`\eqref{dhatV}`, `main.tex:880-942`)** for
   $\hat{V}(\Xi) = \frac{1}{2}\|\Xi - \Xi^*\|^2$, applicable to both the 4-Wiener coupled model
   `\eqref{S6d}` and the 2-Wiener shared-noise coupled model `\eqref{lineal6d}`.
2. **Theorem 4.4 (Section 4 `\label{sec5}`, `\eqref{condi6d}`, `main.tex:860-949`)**: both at the
   trajectory level (under standard Lean axioms) and combined with Theorem 4.2
   under $K < \frac{\tau \varepsilon}{2}\min\{-k_1 a_1, -k_2 a_1, \frac{1}{\tau_z}\}$.
3. **Remark 4.5 (`\label{remfin}`, `main.tex:951-955`) and Non-Vacuity Witness**: antitonicity of
   the 6D parabolic remainders (and of the full 6D bound at $K = 0$) in $(|x_1^*|, |x_2^*|)$,
   monotonicity of the full 6D bound in the noise intensity $K$, vanishing of the parabolic terms
   in the deep total-oscillation-death regime, deterministic 6D global asymptotic stability at
   $K = 0$, and an explicit coupled ($c = 1 / 10 \ne 0$) `CoupledICCParams` regime possessing a
   unique globally asymptotically stable equilibrium in $\mathcal{R} \times \mathcal{R}$.
-/

namespace Papers.arxiv_2609_13213

open MeasureTheory ProbabilityTheory TauCeti Filter Set Finset Topology
open scoped NNReal ENNReal InnerProductSpace

@[expose] public section

noncomputable section

/-! ### 1. 6D Unweighted Lyapunov Function and Generator Estimate (`\eqref{dhatV}`) -/

private lemma mul_le_sq_div_add_quarter {R u v η : ℝ} (hη : 0 < η) :
    R * u * v ≤ (R ^ 2 / η) * u ^ 2 + (η / 4) * v ^ 2 := by
  have hsq : 0 ≤ (R * u - (η / 2) * v) ^ 2 := sq_nonneg _
  have hdiv := div_nonneg hsq hη.le
  have hid : (R * u - (η / 2) * v) ^ 2 / η =
      (R ^ 2 / η) * u ^ 2 + (η / 4) * v ^ 2 - R * u * v := by
    field_simp [hη.ne']; ring
  linarith

/-- Unweighted 6D Lyapunov function $\hat{V}(\Xi) = \frac{1}{2}\|\Xi - \Xi^*\|^2$
(`main.tex:880`). -/
def CoupledICCParams.lyapunov (_p : CoupledICCParams)
    (ΞStar Ξ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  weightedSqDist (fun _ ↦ 1) ΞStar Ξ

lemma CoupledICCParams.lyapunov_eq_half_norm_sub_sq (p : CoupledICCParams)
    (ΞStar Ξ : EuclideanSpace ℝ (Fin 6)) :
    p.lyapunov ΞStar Ξ = (1 / 2) * ‖Ξ - ΞStar‖ ^ 2 := by
  unfold CoupledICCParams.lyapunov
  rw [weightedSqDist_apply, EuclideanSpace.norm_sq_eq]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

/-- Exponential quadratic decay rate $c_0(p, K)$ in the 6D Lyapunov estimate (`main.tex:939`). -/
def CoupledICCParams.coupledDecayRate (p : CoupledICCParams) (K : ℝ) : ℝ :=
  (1 / 2) * min (-p.τ * p.ε * p.k₁ * p.a₁ - 2 * K)
    (min (-p.τ * p.ε * p.k₂ * p.a₁ - 2 * K) (p.τ * p.ε / p.τz - 2 * K))

/-- Constant term $C_1(p, \Xi^*, K) \ge 0$ in the 6D Lyapunov generator bound (`main.tex:941`). -/
def CoupledICCParams.coupledRemainderConst (p : CoupledICCParams)
    (ΞStar : EuclideanSpace ℝ (Fin 6)) (K : ℝ) : ℝ :=
  let L₁ := p.τ * p.μ / p.z₀
  let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
  let D₁ := p.τ * (p.b₀ + p.ε * p.k₁ * (p.a₀ + p.c))
  let D₂ := p.τ * (p.b₀ + p.ε * p.k₂ * (p.a₀ + p.c))
  let H₁ := -p.τ * p.ε * p.k₁ * p.c
  let H₂ := -p.τ * p.ε * p.k₂ * p.c
  let η_y₁ := -p.τ * p.ε * p.k₁ * p.a₁ - 2 * K
  let η_y₂ := -p.τ * p.ε * p.k₂ * p.a₁ - 2 * K
  let η_z := p.τ * p.ε / p.τz - 2 * K
  let c₀ := p.coupledDecayRate K
  let M₁ := D₁ ^ 2 / η_y₁ + H₂ ^ 2 / η_y₂ + (L₁ ^ 2 + L₂ ^ 2) / η_z + 2 * K
  let M₂ := D₂ ^ 2 / η_y₂ + H₁ ^ 2 / η_y₁ + (L₁ ^ 2 + L₂ ^ 2) / η_z + 2 * K
  2 * K * (1 + ‖ΞStar‖ ^ 2) +
    parabolicRemainder p.τ (p.τ * p.b₁ + M₁ + c₀) (ΞStar.ofLp 0) +
    parabolicRemainder p.τ (p.τ * p.b₁ + M₂ + c₀) (ΞStar.ofLp 3)

/-- Explicit closed-form 6D oscillation bound constant $C_6(p, \Xi^*, K) \ge 0$ in
`\eqref{condi6d}` (`main.tex:872, 939-947`). -/
def CoupledICCParams.coupledAsymptoticConst (p : CoupledICCParams)
    (ΞStar : EuclideanSpace ℝ (Fin 6)) (K : ℝ) : ℝ :=
  p.coupledRemainderConst ΞStar K / p.coupledDecayRate K

private lemma CoupledICCParams.growth_const_nonneg (p : CoupledICCParams)
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ} {K : ℝ}
    (hG_growth : ∀ Ξ ∈ coupledICCDomain,
      (1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2)) :
    0 ≤ K := by
  have h0 := hG_growth 0 (by simp)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_one] at h0
  exact (by have := p.hε; positivity :
    0 ≤ (1 / 2) * (G₁ 0) ^ 2 + (1 / 2) * p.ε * (G₂ 0) ^ 2 +
      (1 / 2) * (G₃ 0) ^ 2 + (1 / 2) * p.ε * (G₄ 0) ^ 2).trans h0

private lemma CoupledICCParams.coupledDecay_pos_and_rem_nonneg (p : CoupledICCParams)
    (ΞStar : EuclideanSpace ℝ (Fin 6)) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK_lt : K < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz))) :
    0 < p.coupledDecayRate K ∧ 0 ≤ p.coupledRemainderConst ΞStar K := by
  have hte_pos : 0 < p.τ * p.ε := mul_pos p.hτ p.hε
  let η_y₁ := -p.τ * p.ε * p.k₁ * p.a₁ - 2 * K
  let η_y₂ := -p.τ * p.ε * p.k₂ * p.a₁ - 2 * K
  let η_z := p.τ * p.ε / p.τz - 2 * K
  have hη_y₁_pos : 0 < η_y₁ := by
    have h1 := lt_of_lt_of_le hK_lt
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (half_pos hte_pos).le)
    dsimp [η_y₁]; linarith
  have hη_y₂_pos : 0 < η_y₂ := by
    have h2 := lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (half_pos hte_pos).le)
    dsimp [η_y₂]; linarith
  have hη_z_pos : 0 < η_z := by
    have h3 := lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) (half_pos hte_pos).le)
    dsimp [η_z]; linarith [show (p.τ * p.ε / 2) * (1 / p.τz) = (p.τ * p.ε / p.τz) / 2 by ring]
  have hc₀_pos : 0 < p.coupledDecayRate K :=
    mul_pos (by norm_num) (lt_min hη_y₁_pos (lt_min hη_y₂_pos hη_z_pos))
  refine ⟨hc₀_pos, ?_⟩
  unfold CoupledICCParams.coupledRemainderConst
  dsimp only
  have hM1_nn : 0 ≤ (p.τ * (p.b₀ + p.ε * p.k₁ * (p.a₀ + p.c))) ^ 2 / η_y₁ +
      (-p.τ * p.ε * p.k₂ * p.c) ^ 2 / η_y₂ +
      ((p.τ * p.μ / p.z₀) ^ 2 + (p.τ * p.ε * p.lam * p.ρ / 4) ^ 2) / η_z + 2 * K :=
    add_nonneg (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hη_y₁_pos.le)
      (div_nonneg (sq_nonneg _) hη_y₂_pos.le))
      (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hη_z_pos.le)) (by linarith)
  have hM2_nn : 0 ≤ (p.τ * (p.b₀ + p.ε * p.k₂ * (p.a₀ + p.c))) ^ 2 / η_y₂ +
      (-p.τ * p.ε * p.k₁ * p.c) ^ 2 / η_y₁ +
      ((p.τ * p.μ / p.z₀) ^ 2 + (p.τ * p.ε * p.lam * p.ρ / 4) ^ 2) / η_z + 2 * K :=
    add_nonneg (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hη_y₂_pos.le)
      (div_nonneg (sq_nonneg _) hη_y₁_pos.le))
      (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hη_z_pos.le)) (by linarith)
  exact add_nonneg (add_nonneg (by positivity)
    (parabolicRemainder_nonneg p.hτ (by have := p.hτ; have := p.hb₁; positivity) _))
    (parabolicRemainder_nonneg p.hτ (by have := p.hτ; have := p.hb₁; positivity) _)

/-- **Pointwise 6D drift + noise-trace bound (`main.tex:904-942`)**: for any equilibrium
$\Xi^* \in \mathcal{R} \times \mathcal{R}$ and any noise growth bound $K$ satisfying
$0 \le K < \frac{\tau \varepsilon}{2}\min\{-k_1 a_1, -k_2 a_1, \frac{1}{\tau_z}\}$, every
$\Xi \in \mathcal{R} \times \mathcal{R}$ satisfies
$$\langle \nabla\hat{V}(\Xi), F(\Xi)\rangle + \hat{G}(\Xi) \le C_1 - c_0 \|\Xi - \Xi^*\|^2.$$ -/
theorem CoupledICCParams.drift_plus_noise_le_lyapunov (p : CoupledICCParams)
    {ΞStar : EuclideanSpace ℝ (Fin 6)} (heq : p.IsEquilibrium ΞStar)
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ} {K : ℝ}
    (hG_growth : ∀ Ξ ∈ coupledICCDomain,
      (1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2))
    (hK_lt : K < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz)))
    {Ξ : EuclideanSpace ℝ (Fin 6)} (hΞ : Ξ ∈ coupledICCDomain) :
    fderiv ℝ (p.lyapunov ΞStar) Ξ (p.drift Ξ) +
      ((1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2) ≤
      p.coupledRemainderConst ΞStar K - p.coupledDecayRate K * ‖Ξ - ΞStar‖ ^ 2 := by
  let L₁ := p.τ * p.μ / p.z₀
  let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
  let D₁ := p.τ * (p.b₀ + p.ε * p.k₁ * (p.a₀ + p.c))
  let D₂ := p.τ * (p.b₀ + p.ε * p.k₂ * (p.a₀ + p.c))
  let H₁ := -p.τ * p.ε * p.k₁ * p.c
  let H₂ := -p.τ * p.ε * p.k₂ * p.c
  let η_y₁ := -p.τ * p.ε * p.k₁ * p.a₁ - 2 * K
  let η_y₂ := -p.τ * p.ε * p.k₂ * p.a₁ - 2 * K
  let η_z := p.τ * p.ε / p.τz - 2 * K
  let c₀ := p.coupledDecayRate K
  let M₁ := D₁ ^ 2 / η_y₁ + H₂ ^ 2 / η_y₂ + (L₁ ^ 2 + L₂ ^ 2) / η_z + 2 * K
  let M₂ := D₂ ^ 2 / η_y₂ + H₁ ^ 2 / η_y₁ + (L₁ ^ 2 + L₂ ^ 2) / η_z + 2 * K
  let E₁ := parabolicRemainder p.τ (p.τ * p.b₁ + M₁ + c₀) (ΞStar.ofLp 0)
  let E₂ := parabolicRemainder p.τ (p.τ * p.b₁ + M₂ + c₀) (ΞStar.ofLp 3)
  change fderiv ℝ (p.lyapunov ΞStar) Ξ (p.drift Ξ) +
      ((1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2) ≤
      (2 * K * (1 + ‖ΞStar‖ ^ 2) + E₁ + E₂) - c₀ * ‖Ξ - ΞStar‖ ^ 2
  obtain ⟨hz₁Star, hz₂Star, hf0, hf1, hf2, hf3, hf4, hf5⟩ := p.isEquilibrium_iff.mp heq
  have hK_nn : 0 ≤ K := p.growth_const_nonneg hG_growth
  have hte_pos : 0 < p.τ * p.ε := mul_pos p.hτ p.hε
  have hη_y₁_pos : 0 < η_y₁ := by
    have h1 : K < (p.τ * p.ε / 2) * (-p.k₁ * p.a₁) :=
      lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (half_pos hte_pos).le)
    dsimp [η_y₁]; linarith
  have hη_y₂_pos : 0 < η_y₂ := by
    have h2 : K < (p.τ * p.ε / 2) * (-p.k₂ * p.a₁) :=
      lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (min_le_left _ _)) (half_pos hte_pos).le)
    dsimp [η_y₂]; linarith
  have hη_z_pos : 0 < η_z := by
    have h3 : K < (p.τ * p.ε / 2) * (1 / p.τz) :=
      lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (min_le_right _ _)) (half_pos hte_pos).le)
    dsimp [η_z]
    linarith [show (p.τ * p.ε / 2) * (1 / p.τz) = (p.τ * p.ε / p.τz) / 2 by ring]
  have hc₀_pos : 0 < c₀ :=
    mul_pos (by norm_num) (lt_min hη_y₁_pos (lt_min hη_y₂_pos hη_z_pos))
  set ex₁ := Ξ.ofLp 0 - ΞStar.ofLp 0
  set ey₁ := Ξ.ofLp 1 - ΞStar.ofLp 1
  set ez₁ := Ξ.ofLp 2 - ΞStar.ofLp 2
  set ex₂ := Ξ.ofLp 3 - ΞStar.ofLp 3
  set ey₂ := Ξ.ofLp 4 - ΞStar.ofLp 4
  set ez₂ := Ξ.ofLp 5 - ΞStar.ofLp 5
  have hgrad : fderiv ℝ (p.lyapunov ΞStar) Ξ (p.drift Ξ) =
      ex₁ * (p.drift Ξ).ofLp 0 + ey₁ * (p.drift Ξ).ofLp 1 + ez₁ * (p.drift Ξ).ofLp 2 +
      ex₂ * (p.drift Ξ).ofLp 3 + ey₂ * (p.drift Ξ).ofLp 4 + ez₂ * (p.drift Ξ).ofLp 5 := by
    unfold CoupledICCParams.lyapunov
    rw [fderiv_weightedSqDist_apply, Fin.sum_univ_six]
    simp only [one_mul]; ring
  have hdecomp : fderiv ℝ (p.lyapunov ΞStar) Ξ (p.drift Ξ) =
      p.τ * (p.b₁ - (Ξ.ofLp 0) ^ 2 - Ξ.ofLp 0 * ΞStar.ofLp 0 - (ΞStar.ofLp 0) ^ 2) * ex₁ ^ 2 +
      p.τ * (p.b₁ - (Ξ.ofLp 3) ^ 2 - Ξ.ofLp 3 * ΞStar.ofLp 3 - (ΞStar.ofLp 3) ^ 2) * ex₂ ^ 2 +
      (p.τ * p.ε * p.k₁ * p.a₁) * ey₁ ^ 2 + (p.τ * p.ε * p.k₂ * p.a₁) * ey₂ ^ 2 +
      (-(p.τ * p.ε / p.τz)) * ez₁ ^ 2 + (-(p.τ * p.ε / p.τz)) * ez₂ ^ 2 +
      D₁ * ex₁ * ey₁ + D₂ * ex₂ * ey₂ + H₁ * ex₂ * ey₁ + H₂ * ex₁ * ey₂ -
      p.τ * (hillFeedback p.μ p.z₀ (Ξ.ofLp 2) - hillFeedback p.μ p.z₀ (ΞStar.ofLp 2)) * ex₁ -
      p.τ * (hillFeedback p.μ p.z₀ (Ξ.ofLp 5) - hillFeedback p.μ p.z₀ (ΞStar.ofLp 5)) * ex₂ +
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 0) -
        sigmoidActivation p.lam p.ρ p.xon (ΞStar.ofLp 0)) * ez₁ +
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 3) -
        sigmoidActivation p.lam p.ρ p.xon (ΞStar.ofLp 3)) * ez₂ := by
    rw [hgrad]
    simp only [CoupledICCParams.drift_apply_zero, CoupledICCParams.drift_apply_one,
      CoupledICCParams.drift_apply_two, CoupledICCParams.drift_apply_three,
      CoupledICCParams.drift_apply_four, CoupledICCParams.drift_apply_five]
    have hcub0 : (Ξ.ofLp 0) ^ 3 - (ΞStar.ofLp 0) ^ 3 =
        ((Ξ.ofLp 0) ^ 2 + Ξ.ofLp 0 * ΞStar.ofLp 0 + (ΞStar.ofLp 0) ^ 2) * ex₁ := by
      dsimp only [ex₁]; ring
    have hcub3 : (Ξ.ofLp 3) ^ 3 - (ΞStar.ofLp 3) ^ 3 =
        ((Ξ.ofLp 3) ^ 2 + Ξ.ofLp 3 * ΞStar.ofLp 3 + (ΞStar.ofLp 3) ^ 2) * ex₂ := by
      dsimp only [ex₂]; ring
    have hd0 : p.b₀ * Ξ.ofLp 1 + p.b₁ * Ξ.ofLp 0 - (Ξ.ofLp 0) ^ 3 -
        hillFeedback p.μ p.z₀ (Ξ.ofLp 2) =
        p.b₀ * ey₁ + (p.b₁ - (Ξ.ofLp 0) ^ 2 - Ξ.ofLp 0 * ΞStar.ofLp 0 - (ΞStar.ofLp 0) ^ 2) * ex₁ -
          (hillFeedback p.μ p.z₀ (Ξ.ofLp 2) - hillFeedback p.μ p.z₀ (ΞStar.ofLp 2)) := by
      have hp : (p.b₁ - (Ξ.ofLp 0) ^ 2 - Ξ.ofLp 0 * ΞStar.ofLp 0 - (ΞStar.ofLp 0) ^ 2) * ex₁ =
          p.b₁ * ex₁ - ((Ξ.ofLp 0) ^ 2 + Ξ.ofLp 0 * ΞStar.ofLp 0 + (ΞStar.ofLp 0) ^ 2) * ex₁ := by
        ring
      rw [hp, ← hcub0]
      dsimp only [ex₁, ey₁]; linarith [hf0]
    have hd1 : p.a₀ * Ξ.ofLp 0 + p.a₁ * Ξ.ofLp 1 + p.a₂ + p.c * (Ξ.ofLp 0 - Ξ.ofLp 3) =
        (p.a₀ + p.c) * ex₁ + p.a₁ * ey₁ - p.c * ex₂ := by
      dsimp only [ex₁, ey₁, ex₂]; linarith [hf1]
    have hd2 : sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 0) - (Ξ.ofLp 2 - p.zb) / p.τz =
        (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 0) -
          sigmoidActivation p.lam p.ρ p.xon (ΞStar.ofLp 0)) - ez₁ / p.τz := by
      dsimp only [ez₁]
      have hsub : (Ξ.ofLp 2 - p.zb) / p.τz - (ΞStar.ofLp 2 - p.zb) / p.τz =
          (Ξ.ofLp 2 - ΞStar.ofLp 2) / p.τz := by ring
      linarith [hf2]
    have hd3 : p.b₀ * Ξ.ofLp 4 + p.b₁ * Ξ.ofLp 3 - (Ξ.ofLp 3) ^ 3 -
        hillFeedback p.μ p.z₀ (Ξ.ofLp 5) =
        p.b₀ * ey₂ + (p.b₁ - (Ξ.ofLp 3) ^ 2 - Ξ.ofLp 3 * ΞStar.ofLp 3 - (ΞStar.ofLp 3) ^ 2) * ex₂ -
          (hillFeedback p.μ p.z₀ (Ξ.ofLp 5) - hillFeedback p.μ p.z₀ (ΞStar.ofLp 5)) := by
      have hp : (p.b₁ - (Ξ.ofLp 3) ^ 2 - Ξ.ofLp 3 * ΞStar.ofLp 3 - (ΞStar.ofLp 3) ^ 2) * ex₂ =
          p.b₁ * ex₂ - ((Ξ.ofLp 3) ^ 2 + Ξ.ofLp 3 * ΞStar.ofLp 3 + (ΞStar.ofLp 3) ^ 2) * ex₂ := by
        ring
      rw [hp, ← hcub3]
      dsimp only [ex₂, ey₂]; linarith [hf3]
    have hd4 : p.a₀ * Ξ.ofLp 3 + p.a₁ * Ξ.ofLp 4 + p.a₂ + p.c * (Ξ.ofLp 3 - Ξ.ofLp 0) =
        (p.a₀ + p.c) * ex₂ + p.a₁ * ey₂ - p.c * ex₁ := by
      dsimp only [ex₁, ex₂, ey₂]; linarith [hf4]
    have hd5 : sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 3) - (Ξ.ofLp 5 - p.zb) / p.τz =
        (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 3) -
          sigmoidActivation p.lam p.ρ p.xon (ΞStar.ofLp 3)) - ez₂ / p.τz := by
      dsimp only [ez₂]
      have hsub : (Ξ.ofLp 5 - p.zb) / p.τz - (ΞStar.ofLp 5 - p.zb) / p.τz =
          (Ξ.ofLp 5 - ΞStar.ofLp 5) / p.τz := by ring
      linarith [hf5]
    rw [hd0, hd1, hd2, hd3, hd4, hd5]
    dsimp [D₁, D₂, H₁, H₂]
    ring
  rw [hdecomp]
  have hD1_bd := mul_le_sq_div_add_quarter (R := D₁) (u := ex₁) (v := ey₁) hη_y₁_pos
  have hH1_bd := mul_le_sq_div_add_quarter (R := H₁) (u := ex₂) (v := ey₁) hη_y₁_pos
  have hD2_bd := mul_le_sq_div_add_quarter (R := D₂) (u := ex₂) (v := ey₂) hη_y₂_pos
  have hH2_bd := mul_le_sq_div_add_quarter (R := H₂) (u := ex₁) (v := ey₂) hη_y₂_pos
  have hE_cell (z zS ex ez : ℝ) (hz : 0 ≤ z) (hzS : 0 ≤ zS) (hez : ez = z - zS) :
      -p.τ * (hillFeedback p.μ p.z₀ z - hillFeedback p.μ p.z₀ zS) * ex ≤
        (L₁ ^ 2 / η_z) * ex ^ 2 + (η_z / 4) * ez ^ 2 := by
    have hlip := abs_hillFeedback_sub_le p.hμ p.hz₀ hz hzS
    have hprod : -p.τ * (hillFeedback p.μ p.z₀ z - hillFeedback p.μ p.z₀ zS) * ex ≤
        L₁ * |ex| * |ez| := by
      have habs : |-p.τ * (hillFeedback p.μ p.z₀ z - hillFeedback p.μ p.z₀ zS) * ex| ≤
          L₁ * |ex| * |ez| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos p.hτ]
        rw [← hez] at hlip
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlip p.hτ.le) (abs_nonneg ex)
        dsimp only [L₁]
        linarith [show p.τ * (p.μ / p.z₀ * |ez|) * |ex| =
          (p.τ * p.μ / p.z₀) * |ex| * |ez| by ring]
      exact (le_abs_self _).trans habs
    have hq := mul_le_sq_div_add_quarter (R := L₁) (u := |ex|) (v := |ez|) hη_z_pos
    rw [sq_abs, sq_abs] at hq
    exact hprod.trans hq
  have hF_cell (x xS ex ez : ℝ) (hex : ex = x - xS) :
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon x -
          sigmoidActivation p.lam p.ρ p.xon xS) * ez ≤
        (L₂ ^ 2 / η_z) * ex ^ 2 + (η_z / 4) * ez ^ 2 := by
    have hlip := abs_sigmoidActivation_sub_le (xon := p.xon) p.hlam p.hρ x xS
    have hprod : p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon x -
        sigmoidActivation p.lam p.ρ p.xon xS) * ez ≤ L₂ * |ex| * |ez| := by
      have habs : |p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon x -
          sigmoidActivation p.lam p.ρ p.xon xS) * ez| ≤ L₂ * |ex| * |ez| := by
        rw [abs_mul, abs_mul, abs_of_pos hte_pos]
        rw [← hex] at hlip
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlip hte_pos.le) (abs_nonneg ez)
        dsimp only [L₂]
        linarith [show p.τ * p.ε * (p.lam * p.ρ / 4 * |ex|) * |ez| =
          (p.τ * p.ε * p.lam * p.ρ / 4) * |ex| * |ez| by ring]
      exact (le_abs_self _).trans habs
    have hq := mul_le_sq_div_add_quarter (R := L₂) (u := |ex|) (v := |ez|) hη_z_pos
    rw [sq_abs, sq_abs] at hq
    exact hprod.trans hq
  have hE1 := hE_cell (Ξ.ofLp 2) (ΞStar.ofLp 2) ex₁ ez₁ hΞ.1 hz₁Star rfl
  have hE2 := hE_cell (Ξ.ofLp 5) (ΞStar.ofLp 5) ex₂ ez₂ hΞ.2 hz₂Star rfl
  have hF1 := hF_cell (Ξ.ofLp 0) (ΞStar.ofLp 0) ex₁ ez₁ rfl
  have hF2 := hF_cell (Ξ.ofLp 3) (ΞStar.ofLp 3) ex₂ ez₂ rfl
  have hnorm_sub : ‖Ξ - ΞStar‖ ^ 2 =
      ex₁ ^ 2 + ey₁ ^ 2 + ez₁ ^ 2 + ex₂ ^ 2 + ey₂ ^ 2 + ez₂ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    rfl
  have hG_bd : (1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
      (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2 ≤
      2 * K * (1 + ‖ΞStar‖ ^ 2) +
        2 * K * (ex₁ ^ 2 + ey₁ ^ 2 + ez₁ ^ 2 + ex₂ ^ 2 + ey₂ ^ 2 + ez₂ ^ 2) := by
    have hsplit : 1 + ‖Ξ‖ ^ 2 ≤ 2 * (1 + ‖Ξ - ΞStar‖ ^ 2 + ‖ΞStar‖ ^ 2) := by
      have htri : ‖Ξ‖ ≤ ‖Ξ - ΞStar‖ + ‖ΞStar‖ := by
        simpa using norm_add_le (Ξ - ΞStar) ΞStar
      have hsq : ‖Ξ‖ ^ 2 ≤ (‖Ξ - ΞStar‖ + ‖ΞStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hexp : (‖Ξ - ΞStar‖ + ‖ΞStar‖) ^ 2 + (‖Ξ - ΞStar‖ - ‖ΞStar‖) ^ 2 =
          2 * (‖Ξ - ΞStar‖ ^ 2 + ‖ΞStar‖ ^ 2) := by ring
      linarith [sq_nonneg (‖Ξ - ΞStar‖ - ‖ΞStar‖)]
    have hm := (hG_growth Ξ hΞ).trans (mul_le_mul_of_nonneg_left hsplit hK_nn)
    rw [hnorm_sub] at hm
    linarith
  have hM₁_nn : 0 ≤ M₁ := by
    dsimp only [M₁]
    exact add_nonneg (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hη_y₁_pos.le)
      (div_nonneg (sq_nonneg _) hη_y₂_pos.le))
      (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hη_z_pos.le)) (by linarith)
  have hM₂_nn : 0 ≤ M₂ := by
    dsimp only [M₂]
    exact add_nonneg (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hη_y₂_pos.le)
      (div_nonneg (sq_nonneg _) hη_y₁_pos.le))
      (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hη_z_pos.le)) (by linarith)
  have hpar1 : (p.τ * (p.b₁ - (Ξ.ofLp 0) ^ 2 - Ξ.ofLp 0 * ΞStar.ofLp 0 - (ΞStar.ofLp 0) ^ 2) +
      M₁) * ex₁ ^ 2 ≤ -c₀ * ex₁ ^ 2 + E₁ :=
    concave_parabola_bound (b₁ := p.b₁) (M := M₁) (γ := c₀)
      p.hτ (by have := p.hτ; have := p.hb₁; positivity) (ΞStar.ofLp 0) (Ξ.ofLp 0)
  have hpar2 : (p.τ * (p.b₁ - (Ξ.ofLp 3) ^ 2 - Ξ.ofLp 3 * ΞStar.ofLp 3 - (ΞStar.ofLp 3) ^ 2) +
      M₂) * ex₂ ^ 2 ≤ -c₀ * ex₂ ^ 2 + E₂ :=
    concave_parabola_bound (b₁ := p.b₁) (M := M₂) (γ := c₀)
      p.hτ (by have := p.hτ; have := p.hb₁; positivity) (ΞStar.ofLp 3) (Ξ.ofLp 3)
  have hc_y₁ : c₀ ≤ η_y₁ / 2 := by
    dsimp only [c₀, CoupledICCParams.coupledDecayRate, η_y₁, η_y₂, η_z]
    linarith [min_le_left η_y₁ (min η_y₂ η_z)]
  have hc_y₂ : c₀ ≤ η_y₂ / 2 := by
    dsimp only [c₀, CoupledICCParams.coupledDecayRate, η_y₁, η_y₂, η_z]
    linarith [(min_le_right η_y₁ (min η_y₂ η_z)).trans (min_le_left η_y₂ η_z)]
  have hc_z : c₀ ≤ η_z / 2 := by
    dsimp only [c₀, CoupledICCParams.coupledDecayRate, η_y₁, η_y₂, η_z]
    linarith [(min_le_right η_y₁ (min η_y₂ η_z)).trans (min_le_right η_y₂ η_z)]
  have hcomb :
      p.τ * (p.b₁ - (Ξ.ofLp 0) ^ 2 - Ξ.ofLp 0 * ΞStar.ofLp 0 - (ΞStar.ofLp 0) ^ 2) * ex₁ ^ 2 +
        p.τ * (p.b₁ - (Ξ.ofLp 3) ^ 2 - Ξ.ofLp 3 * ΞStar.ofLp 3 - (ΞStar.ofLp 3) ^ 2) * ex₂ ^ 2 +
        (p.τ * p.ε * p.k₁ * p.a₁) * ey₁ ^ 2 + (p.τ * p.ε * p.k₂ * p.a₁) * ey₂ ^ 2 +
        (-(p.τ * p.ε / p.τz)) * ez₁ ^ 2 + (-(p.τ * p.ε / p.τz)) * ez₂ ^ 2 +
        ((D₁ ^ 2 / η_y₁) * ex₁ ^ 2 + (η_y₁ / 4) * ey₁ ^ 2) +
        ((D₂ ^ 2 / η_y₂) * ex₂ ^ 2 + (η_y₂ / 4) * ey₂ ^ 2) +
        ((H₁ ^ 2 / η_y₁) * ex₂ ^ 2 + (η_y₁ / 4) * ey₁ ^ 2) +
        ((H₂ ^ 2 / η_y₂) * ex₁ ^ 2 + (η_y₂ / 4) * ey₂ ^ 2) +
        ((L₁ ^ 2 / η_z) * ex₁ ^ 2 + (η_z / 4) * ez₁ ^ 2) +
        ((L₁ ^ 2 / η_z) * ex₂ ^ 2 + (η_z / 4) * ez₂ ^ 2) +
        ((L₂ ^ 2 / η_z) * ex₁ ^ 2 + (η_z / 4) * ez₁ ^ 2) +
        ((L₂ ^ 2 / η_z) * ex₂ ^ 2 + (η_z / 4) * ez₂ ^ 2) +
        (2 * K * (1 + ‖ΞStar‖ ^ 2) +
          2 * K * (ex₁ ^ 2 + ey₁ ^ 2 + ez₁ ^ 2 + ex₂ ^ 2 + ey₂ ^ 2 + ez₂ ^ 2)) =
      (p.τ * (p.b₁ - (Ξ.ofLp 0) ^ 2 - Ξ.ofLp 0 * ΞStar.ofLp 0 - (ΞStar.ofLp 0) ^ 2) + M₁) *
          ex₁ ^ 2 +
        (p.τ * (p.b₁ - (Ξ.ofLp 3) ^ 2 - Ξ.ofLp 3 * ΞStar.ofLp 3 - (ΞStar.ofLp 3) ^ 2) + M₂) *
          ex₂ ^ 2 -
        (η_y₁ / 2) * ey₁ ^ 2 - (η_y₂ / 2) * ey₂ ^ 2 -
        (η_z / 2) * ez₁ ^ 2 - (η_z / 2) * ez₂ ^ 2 +
        2 * K * (1 + ‖ΞStar‖ ^ 2) := by
    dsimp only [M₁, M₂, η_y₁, η_y₂, η_z]
    ring
  have hc_dist : c₀ * (ex₁ ^ 2 + ey₁ ^ 2 + ez₁ ^ 2 + ex₂ ^ 2 + ey₂ ^ 2 + ez₂ ^ 2) =
      c₀ * ex₁ ^ 2 + c₀ * ey₁ ^ 2 + c₀ * ez₁ ^ 2 +
        c₀ * ex₂ ^ 2 + c₀ * ey₂ ^ 2 + c₀ * ez₂ ^ 2 := by ring
  rw [hnorm_sub]
  linarith [mul_le_mul_of_nonneg_right hc_y₁ (sq_nonneg ey₁),
    mul_le_mul_of_nonneg_right hc_y₂ (sq_nonneg ey₂),
    mul_le_mul_of_nonneg_right hc_z (sq_nonneg ez₁),
    mul_le_mul_of_nonneg_right hc_z (sq_nonneg ez₂)]

/-! ### 2. Theorem 4.4 (Section 4 `\label{sec5}`, `\eqref{condi6d}`, `main.tex:860-949`) -/

/-- **Trajectory-level Theorem 4.4 (Section 4 `\label{sec5}`, `\eqref{condi6d}`,
`main.tex:860-949`) under standard Lean axioms**: for any equilibrium $\Xi^* \in \mathcal{R} \times
\mathcal{R}$ and any global strong $L^2$ solution $\Xi_t$ of `\eqref{S6d}` starting in
$\mathcal{R} \times \mathcal{R}$ under $K < \frac{\tau \varepsilon}{2}\min\{-k_1 a_1, -k_2 a_1,
\frac{1}{\tau_z}\}$,
$$\limsup_{t \to \infty} \frac{1}{t}\,
  \mathbb{E}\!\left[\int_0^t \|\Xi_s - \Xi^*\|^2\,\mathrm{d}s\right]
  \le \mathrm{coupledAsymptoticConst}(p, \Xi^*, K).$$ -/
theorem CoupledICCParams.cesaro_oscillation_bound_of_solution (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {ΞStar : EuclideanSpace ℝ (Fin 6)} (heq : p.IsEquilibrium ΞStar)
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ} {K : ℝ}
    (hG_growth : ∀ Ξ ∈ coupledICCDomain,
      (1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2))
    (hK_lt : K < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz)))
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hsol : p.IsStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ)
    (hinit : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    let q : ℝ → ℝ := fun t ↦ (1 / t) * ∫ ω,
      (∫ s in Ioc 0 t.toNNReal, ‖Ξ s ω - ΞStar‖ ^ 2 ∂nnvolume) ∂P
    IsBoundedUnder (· ≤ ·) atTop q ∧
      IsCoboundedUnder (· ≤ ·) atTop q ∧
      Filter.limsup q atTop ≤ p.coupledAsymptoticConst ΞStar K ∧
      ∃ C > 0, Filter.limsup q atTop ≤ C := by
  intro q
  obtain ⟨hc₀_pos, hC₁_nn⟩ := p.coupledDecay_pos_and_rem_nonneg ΞStar
    (p.growth_const_nonneg hG_growth) hK_lt
  let ψ : EuclideanSpace ℝ (Fin 6) → ℝ := fun U ↦ ‖U - ΞStar‖ ^ 2
  have hψ_eq : ψ = weightedSqDist (fun _ ↦ 2) ΞStar := by
    ext U; dsimp only [ψ]
    rw [weightedSqDist_apply, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hS : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ t ω ∈ coupledICCDomain := fun T ↦ by
    filter_upwards [p.calcium_positivity_global hcW hsol hinit] with ω hω t _
    exact hω.1 t
  have hLV_all : ∀ (_ : ℝ≥0), ∀ U ∈ coupledICCDomain,
      fderiv ℝ (p.lyapunov ΞStar) U (p.drift U) +
        (1 / 2) * ∑ k : Fin 4,
          fderiv ℝ (fderiv ℝ (p.lyapunov ΞStar)) U
            (p.diffusionVec G₁ G₂ G₃ G₄ k U) (p.diffusionVec G₁ G₂ G₃ G₄ k U) ≤
        p.coupledRemainderConst ΞStar K - p.coupledDecayRate K * ψ U := by
    intro _ U hU
    have hd2 : (1 / 2) * ∑ k : Fin 4,
        fderiv ℝ (fderiv ℝ (p.lyapunov ΞStar)) U
          (p.diffusionVec G₁ G₂ G₃ G₄ k U) (p.diffusionVec G₁ G₂ G₃ G₄ k U) =
        (1 / 2) * (G₁ U) ^ 2 + (1 / 2) * p.ε * (G₂ U) ^ 2 +
          (1 / 2) * (G₃ U) ^ 2 + (1 / 2) * p.ε * (G₄ U) ^ 2 := by
      unfold CoupledICCParams.lyapunov
      rw [Fin.sum_univ_four]
      simp only [fderiv_fderiv_weightedSqDist_apply, one_mul, Fin.sum_univ_six,
        CoupledICCParams.diffusionVec_zero, CoupledICCParams.diffusionVec_one,
        CoupledICCParams.diffusionVec_two, CoupledICCParams.diffusionVec_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_pow, mul_pow, Real.sq_sqrt p.hε.le]; ring
    rw [hd2]
    exact p.drift_plus_noise_le_lyapunov heq hG_growth hK_lt hU
  have hw1 : ∀ i : Fin 6, 0 ≤ (fun _ : Fin 6 ↦ (1 : ℝ)) i := fun _ ↦ zero_le_one
  have hw2 : ∀ i : Fin 6, 0 ≤ (fun _ : Fin 6 ↦ (2 : ℝ)) i := fun _ ↦ by norm_num
  have hres := hsol.limsup_cesaro_le_of_lyapunov hcW hS
    (contDiff_weightedSqDist (fun _ ↦ 1) ΞStar)
    (weightedSqDist_nonneg hw1 ΞStar)
    (weightedSqDist_quad_le hw1 ΞStar)
    (hψ_eq ▸ (contDiff_weightedSqDist (fun _ ↦ 2) ΞStar).continuous)
    (hψ_eq ▸ weightedSqDist_nonneg hw2 ΞStar)
    (hψ_eq ▸ weightedSqDist_quad_le hw2 ΞStar)
    hC₁_nn hc₀_pos hLV_all
  refine ⟨hres.1, hres.2.1, hres.2.2, ⟨max (p.coupledAsymptoticConst ΞStar K) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hres.2.2.trans (le_max_left _ _)⟩⟩

/-- **Full Theorem 4.4 (Section 4 `\label{sec5}`, `\eqref{condi6d}`, `main.tex:860-875`)**:
combining Theorem 4.2 with the 6D Lyapunov estimate yields global strong
existence, positivity, and `\eqref{condi6d}` for `\eqref{S6d}`. -/
theorem CoupledICCParams.theorem_4_4_asymptotic_oscillation (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {ΞStar : EuclideanSpace ℝ (Fin 6)}
    (hGAS : ODE.IsGloballyAsymptoticallyStableIn p.drift coupledICCDomain ΞStar)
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
    (hK_lt : K < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz)))
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    (hΞ₀_meas : StronglyMeasurable[ℱ 0] Ξ₀)
    (hΞ₀_lp : MemLp Ξ₀ 2 P)
    (hΞ₀_dom : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    ∃ Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      p.IsStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Ξ t ω ∈ coupledICCDomain) ∧
      let q : ℝ → ℝ := fun t ↦ (1 / t) * ∫ ω,
        (∫ s in Ioc 0 t.toNNReal, ‖Ξ s ω - ΞStar‖ ^ 2 ∂nnvolume) ∂P
      IsBoundedUnder (· ≤ ·) atTop q ∧
        IsCoboundedUnder (· ≤ ·) atTop q ∧
        ∃ C > 0, Filter.limsup q atTop ≤ C := by
  obtain ⟨Ξ, hsol, hdom, _⟩ := p.exists_unique_stochasticSolution hB hcW
    hG₁_meas hG₂_meas hG₃_meas hG₄_meas hG_lip hG_growth hΞ₀_meas hΞ₀_lp hΞ₀_dom
  obtain ⟨hbdd, hcobdd, _, C, hC_pos, hlim⟩ := p.cesaro_oscillation_bound_of_solution hcW
    (p.isEquilibrium_of_isGloballyAsymptoticallyStableIn hGAS) hG_growth hK_lt hsol hΞ₀_dom
  exact ⟨Ξ, hsol, hdom, hbdd, hcobdd, C, hC_pos, hlim⟩

/-- **Shared-noise 2-Wiener version of `\eqref{condi6d}` (`\eqref{lineal6d}`)**: any global strong
$L^2$ solution of the 2-Wiener shared-noise model satisfies the identical Cesàro bound. -/
theorem CoupledICCParams.shared_cesaro_oscillation_bound_of_solution (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {ΞStar : EuclideanSpace ℝ (Fin 6)} (heq : p.IsEquilibrium ΞStar)
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ} {K : ℝ}
    (hG_growth : ∀ Ξ ∈ coupledICCDomain,
      (1 / 2) * (G₁ Ξ) ^ 2 + (1 / 2) * p.ε * (G₂ Ξ) ^ 2 +
        (1 / 2) * (G₃ Ξ) ^ 2 + (1 / 2) * p.ε * (G₄ Ξ) ^ 2 ≤ K * (1 + ‖Ξ‖ ^ 2))
    (hK_lt : K < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz)))
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hsol : p.IsSharedStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ)
    (hinit : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    let q : ℝ → ℝ := fun t ↦ (1 / t) * ∫ ω,
      (∫ s in Ioc 0 t.toNNReal, ‖Ξ s ω - ΞStar‖ ^ 2 ∂nnvolume) ∂P
    IsBoundedUnder (· ≤ ·) atTop q ∧
      IsCoboundedUnder (· ≤ ·) atTop q ∧
      Filter.limsup q atTop ≤ p.coupledAsymptoticConst ΞStar K ∧
      ∃ C > 0, Filter.limsup q atTop ≤ C := by
  intro q
  obtain ⟨hc₀_pos, hC₁_nn⟩ := p.coupledDecay_pos_and_rem_nonneg ΞStar
    (p.growth_const_nonneg hG_growth) hK_lt
  let ψ : EuclideanSpace ℝ (Fin 6) → ℝ := fun U ↦ ‖U - ΞStar‖ ^ 2
  have hψ_eq : ψ = weightedSqDist (fun _ ↦ 2) ΞStar := by
    ext U; dsimp only [ψ]
    rw [weightedSqDist_apply, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hS : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ t ω ∈ coupledICCDomain := fun T ↦ by
    filter_upwards [(p.shared_calcium_positivity_on hcW (hsol T)).1 hinit] with ω hω
    exact hω.1
  have hLV_all : ∀ (_ : ℝ≥0), ∀ U ∈ coupledICCDomain,
      fderiv ℝ (p.lyapunov ΞStar) U (p.drift U) +
        (1 / 2) * ∑ k : Fin 2,
          fderiv ℝ (fderiv ℝ (p.lyapunov ΞStar)) U
            (p.sharedDiffusionVec G₁ G₂ G₃ G₄ k U)
            (p.sharedDiffusionVec G₁ G₂ G₃ G₄ k U) ≤
        p.coupledRemainderConst ΞStar K - p.coupledDecayRate K * ψ U := by
    intro _ U hU
    have hd2 : (1 / 2) * ∑ k : Fin 2,
        fderiv ℝ (fderiv ℝ (p.lyapunov ΞStar)) U
          (p.sharedDiffusionVec G₁ G₂ G₃ G₄ k U)
          (p.sharedDiffusionVec G₁ G₂ G₃ G₄ k U) =
        (1 / 2) * (G₁ U) ^ 2 + (1 / 2) * p.ε * (G₂ U) ^ 2 +
          (1 / 2) * (G₃ U) ^ 2 + (1 / 2) * p.ε * (G₄ U) ^ 2 := by
      unfold CoupledICCParams.lyapunov
      rw [Fin.sum_univ_two]
      simp only [fderiv_fderiv_weightedSqDist_apply, one_mul, Fin.sum_univ_six,
        CoupledICCParams.sharedDiffusionVec_zero, CoupledICCParams.sharedDiffusionVec_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_pow, mul_pow, Real.sq_sqrt p.hε.le]; ring
    rw [hd2]
    exact p.drift_plus_noise_le_lyapunov heq hG_growth hK_lt hU
  have hw1 : ∀ i : Fin 6, 0 ≤ (fun _ : Fin 6 ↦ (1 : ℝ)) i := fun _ ↦ zero_le_one
  have hw2 : ∀ i : Fin 6, 0 ≤ (fun _ : Fin 6 ↦ (2 : ℝ)) i := fun _ ↦ by norm_num
  have hres := hsol.limsup_cesaro_le_of_lyapunov hcW hS
    (contDiff_weightedSqDist (fun _ ↦ 1) ΞStar)
    (weightedSqDist_nonneg hw1 ΞStar)
    (weightedSqDist_quad_le hw1 ΞStar)
    (hψ_eq ▸ (contDiff_weightedSqDist (fun _ ↦ 2) ΞStar).continuous)
    (hψ_eq ▸ weightedSqDist_nonneg hw2 ΞStar)
    (hψ_eq ▸ weightedSqDist_quad_le hw2 ΞStar)
    hC₁_nn hc₀_pos hLV_all
  refine ⟨hres.1, hres.2.1, hres.2.2, ⟨max (p.coupledAsymptoticConst ΞStar K) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hres.2.2.trans (le_max_left _ _)⟩⟩

/-! ### 3. Remark 4.5 (`\label{remfin}`, `main.tex:951-955`) and Coupled Non-Vacuity Witness -/

/-- **Remark 4.5 (`\label{remfin}`, `main.tex:951-955`)**: in the deterministic setting ($K = 0$),
when both cell equilibria $x_1^*, x_2^*$ lie sufficiently far past the fold curves that both
parabolic remainders vanish, `coupledAsymptoticConst p ΞStar 0 = 0` AND $\Xi^*$ is the **unique**
globally asymptotically stable equilibrium of `\eqref{6d}` in $\mathcal{R} \times \mathcal{R}$
(`ODE.IsGloballyAsymptoticallyStableIn`). -/
theorem CoupledICCParams.deterministic_GAS_of_total_oscillation_death (p : CoupledICCParams)
    {ΞStar : EuclideanSpace ℝ (Fin 6)} (heq : p.IsEquilibrium ΞStar)
    (hcell1 :
      let L₁ := p.τ * p.μ / p.z₀
      let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
      let D₁ := p.τ * (p.b₀ + p.ε * p.k₁ * (p.a₀ + p.c))
      let H₂ := -p.τ * p.ε * p.k₂ * p.c
      let η_y₁ := -p.τ * p.ε * p.k₁ * p.a₁
      let η_y₂ := -p.τ * p.ε * p.k₂ * p.a₁
      let η_z := p.τ * p.ε / p.τz
      let c₀ := (1 / 2) * min η_y₁ (min η_y₂ η_z)
      let M₁ := D₁ ^ 2 / η_y₁ + H₂ ^ 2 / η_y₂ + (L₁ ^ 2 + L₂ ^ 2) / η_z
      p.τ * p.b₁ + M₁ + c₀ ≤ (3 / 4) * p.τ * (ΞStar.ofLp 0) ^ 2)
    (hcell2 :
      let L₁ := p.τ * p.μ / p.z₀
      let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
      let D₂ := p.τ * (p.b₀ + p.ε * p.k₂ * (p.a₀ + p.c))
      let H₁ := -p.τ * p.ε * p.k₁ * p.c
      let η_y₁ := -p.τ * p.ε * p.k₁ * p.a₁
      let η_y₂ := -p.τ * p.ε * p.k₂ * p.a₁
      let η_z := p.τ * p.ε / p.τz
      let c₀ := (1 / 2) * min η_y₁ (min η_y₂ η_z)
      let M₂ := D₂ ^ 2 / η_y₂ + H₁ ^ 2 / η_y₁ + (L₁ ^ 2 + L₂ ^ 2) / η_z
      p.τ * p.b₁ + M₂ + c₀ ≤ (3 / 4) * p.τ * (ΞStar.ofLp 3) ^ 2) :
    p.coupledAsymptoticConst ΞStar 0 = 0 ∧
      ODE.IsGloballyAsymptoticallyStableIn p.drift coupledICCDomain ΞStar ∧
      ∀ H, p.IsEquilibrium H → H = ΞStar := by
  have hK0_lt : (0 : ℝ) < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz)) := by
    refine mul_pos (half_pos (mul_pos p.hτ p.hε)) (lt_min ?_ (lt_min ?_ (one_div_pos.mpr p.hτz)))
    · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr p.hk₁) p.ha₁
    · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr p.hk₂) p.ha₁
  let L₁ := p.τ * p.μ / p.z₀
  let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
  let D₁ := p.τ * (p.b₀ + p.ε * p.k₁ * (p.a₀ + p.c))
  let D₂ := p.τ * (p.b₀ + p.ε * p.k₂ * (p.a₀ + p.c))
  let H₁ := -p.τ * p.ε * p.k₁ * p.c
  let H₂ := -p.τ * p.ε * p.k₂ * p.c
  let η_y₁ := -p.τ * p.ε * p.k₁ * p.a₁
  let η_y₂ := -p.τ * p.ε * p.k₂ * p.a₁
  let η_z := p.τ * p.ε / p.τz
  have hη_y₁_pos : 0 < η_y₁ := by
    dsimp [η_y₁]
    have hneg : p.τ * p.ε * p.k₁ * p.a₁ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos p.hτ p.hε) p.hk₁) p.ha₁
    linarith
  have hη_y₂_pos : 0 < η_y₂ := by
    dsimp [η_y₂]
    have hneg : p.τ * p.ε * p.k₂ * p.a₁ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos p.hτ p.hε) p.hk₂) p.ha₁
    linarith
  have hη_z_pos : 0 < η_z := div_pos (mul_pos p.hτ p.hε) p.hτz
  let c₀ := (1 / 2) * min η_y₁ (min η_y₂ η_z)
  have hc₀_pos : 0 < c₀ :=
    mul_pos (by norm_num) (lt_min hη_y₁_pos (lt_min hη_y₂_pos hη_z_pos))
  let M₁ := D₁ ^ 2 / η_y₁ + H₂ ^ 2 / η_y₂ + (L₁ ^ 2 + L₂ ^ 2) / η_z
  let M₂ := D₂ ^ 2 / η_y₂ + H₁ ^ 2 / η_y₁ + (L₁ ^ 2 + L₂ ^ 2) / η_z
  have hM₁_nn : 0 ≤ M₁ :=
    add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hη_y₁_pos.le)
      (div_nonneg (sq_nonneg _) hη_y₂_pos.le))
      (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hη_z_pos.le)
  have hM₂_nn : 0 ≤ M₂ :=
    add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hη_y₂_pos.le)
      (div_nonneg (sq_nonneg _) hη_y₁_pos.le))
      (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hη_z_pos.le)
  have hE1_zero : parabolicRemainder p.τ (p.τ * p.b₁ + M₁ + c₀) (ΞStar.ofLp 0) = 0 :=
    (parabolicRemainder_antitone_and_vanishing p.hτ
      (by have := p.hτ; have := p.hb₁; positivity)).2 _ hcell1
  have hE2_zero : parabolicRemainder p.τ (p.τ * p.b₁ + M₂ + c₀) (ΞStar.ofLp 3) = 0 :=
    (parabolicRemainder_antitone_and_vanishing p.hτ
      (by have := p.hτ; have := p.hb₁; positivity)).2 _ hcell2
  have hrem_zero : p.coupledRemainderConst ΞStar 0 = 0 := by
    unfold CoupledICCParams.coupledRemainderConst CoupledICCParams.coupledDecayRate
    simp only [mul_zero, sub_zero, add_zero, zero_mul, zero_add]
    dsimp only [L₁, L₂, D₁, D₂, H₁, H₂, η_y₁, η_y₂, η_z, c₀, M₁, M₂] at hE1_zero hE2_zero
    rw [hE1_zero, hE2_zero, add_zero]
  have hconst_zero : p.coupledAsymptoticConst ΞStar 0 = 0 := by
    rw [CoupledICCParams.coupledAsymptoticConst, hrem_zero, zero_div]
  let κ := 2 * c₀
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hV_nonneg (U : EuclideanSpace ℝ (Fin 6)) : 0 ≤ p.lyapunov ΞStar U := by
    rw [p.lyapunov_eq_half_norm_sub_sq]; positivity
  have hderiv_le (Ξ : EuclideanSpace ℝ (Fin 6)) (hΞ : Ξ ∈ coupledICCDomain) :
      fderiv ℝ (p.lyapunov ΞStar) Ξ (p.drift Ξ) ≤ -κ * p.lyapunov ΞStar Ξ := by
    have h0 := p.drift_plus_noise_le_lyapunov heq
      (G₁ := fun _ ↦ 0) (G₂ := fun _ ↦ 0) (G₃ := fun _ ↦ 0) (G₄ := fun _ ↦ 0) (K := 0)
      (fun _ _ ↦ by simp) hK0_lt hΞ
    have hc0_eq : p.coupledDecayRate 0 = c₀ := by
      unfold CoupledICCParams.coupledDecayRate
      dsimp only [c₀, η_y₁, η_y₂, η_z]
      simp only [mul_zero, sub_zero]
    rw [hrem_zero, hc0_eq, zero_sub] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
    rw [p.lyapunov_eq_half_norm_sub_sq]
    dsimp only [κ]
    linarith
  have hlocal_decay {T : ℝ} {U : ℝ → EuclideanSpace ℝ (Fin 6)}
      (hT : 0 ≤ T) (hU : ODE.IsLocalForwardODESol p.drift Set.univ (U 0) T U)
      (hU0_dom : U 0 ∈ coupledICCDomain) {t : ℝ} (ht : t ∈ Icc 0 T) :
      Real.exp (κ * t) * p.lyapunov ΞStar (U t) ≤ p.lyapunov ΞStar (U 0) := by
    have hpos_T := (p.calcium_positivity_of_localForwardODESol hT hU hU0_dom).1
    let E : ℝ → ℝ := fun s ↦ Real.exp (κ * s) * p.lyapunov ΞStar (U s)
    change E t ≤ p.lyapunov ΞStar (U 0)
    have hE0 : E 0 = p.lyapunov ΞStar (U 0) := by simp [E]
    rw [← hE0]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_rfl
    · have hcV : ContinuousOn (fun s ↦ p.lyapunov ΞStar (U s)) (Icc 0 t) :=
        (contDiff_weightedSqDist (fun _ ↦ 1) ΞStar).continuous.comp_continuousOn
          (hU.continuousOn.mono (Icc_subset_Icc_right ht.2))
      have hcE : ContinuousOn E (Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcV
      have hdE : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt E (Real.exp (κ * s) * (κ * p.lyapunov ΞStar (U s) +
            fderiv ℝ (p.lyapunov ΞStar) (U s) (p.drift (U s)))) s := by
        intro s hs
        have hVU : HasDerivAt (fun r ↦ p.lyapunov ΞStar (U r))
            (fderiv ℝ (p.lyapunov ΞStar) (U s) (p.drift (U s))) s :=
          (((contDiff_weightedSqDist (fun _ ↦ 1) ΞStar).differentiable
            (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
            (hU.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩)
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (κ * r))
            (Real.exp (κ * s) * (κ * 1)) s :=
          ((hasDerivAt_id s).const_mul κ).exp
        convert hexp.mul hVU using 1
        ring
      obtain ⟨s₀, hs₀, hslope⟩ := exists_hasDerivAt_eq_slope E _ ht_pos hcE hdE
      have hd_nonpos : Real.exp (κ * s₀) * (κ * p.lyapunov ΞStar (U s₀) +
          fderiv ℝ (p.lyapunov ΞStar) (U s₀) (p.drift (U s₀))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [hderiv_le (U s₀) (hpos_T s₀ ⟨hs₀.1.le, hs₀.2.le.trans ht.2⟩)])
      rw [sub_zero] at hslope
      have hdiff : E t - E 0 = Real.exp (κ * s₀) * (κ * p.lyapunov ΞStar (U s₀) +
          fderiv ℝ (p.lyapunov ΞStar) (U s₀) (p.drift (U s₀))) * t := by
        field_simp [ht_pos.ne'] at hslope; linarith
      linarith [mul_nonpos_of_nonpos_of_nonneg hd_nonpos ht_pos.le]
  have hLyap : ODE.IsLyapunovStable p.drift ΞStar := by
    rw [ODE.isLyapunovStable_iff]
    refine ⟨heq.2, fun ε hε ↦ ?_⟩
    obtain ⟨hz1_pos, hz2_pos⟩ := heq.z_pos
    let δ := min (min (ΞStar.ofLp 2) (ΞStar.ofLp 5)) ε
    have hδ_pos : 0 < δ := lt_min (lt_min hz1_pos hz2_pos) hε
    refine ⟨δ, hδ_pos, fun T hT U hU hU0 t ht ↦ ?_⟩
    have hU0_dom : U 0 ∈ coupledICCDomain := by
      have hc2 : |(U 0).ofLp 2 - ΞStar.ofLp 2| ≤ ‖U 0 - ΞStar‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (U 0 - ΞStar) (2 : Fin 6)
      have hc5 : |(U 0).ofLp 5 - ΞStar.ofLp 5| ≤ ‖U 0 - ΞStar‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (U 0 - ΞStar) (5 : Fin 6)
      have hlt2 : |(U 0).ofLp 2 - ΞStar.ofLp 2| < ΞStar.ofLp 2 :=
        lt_of_le_of_lt hc2 (lt_of_lt_of_le hU0 ((min_le_left _ _).trans (min_le_left _ _)))
      have hlt5 : |(U 0).ofLp 5 - ΞStar.ofLp 5| < ΞStar.ofLp 5 :=
        lt_of_le_of_lt hc5 (lt_of_lt_of_le hU0 ((min_le_left _ _).trans (min_le_right _ _)))
      have hsub2 := neg_abs_le ((U 0).ofLp 2 - ΞStar.ofLp 2)
      have hsub5 := neg_abs_le ((U 0).ofLp 5 - ΞStar.ofLp 5)
      rw [mem_coupledICCDomain_iff]
      exact ⟨by linarith, by linarith⟩
    have hdecay := hlocal_decay hT hU hU0_dom ht
    have hVt_le : p.lyapunov ΞStar (U t) ≤ p.lyapunov ΞStar (U 0) :=
      calc
        p.lyapunov ΞStar (U t) = 1 * p.lyapunov ΞStar (U t) := (one_mul _).symm
        _ ≤ Real.exp (κ * t) * p.lyapunov ΞStar (U t) :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hκ_pos.le ht.1))
            (hV_nonneg (U t))
        _ ≤ p.lyapunov ΞStar (U 0) := hdecay
    rw [p.lyapunov_eq_half_norm_sub_sq, p.lyapunov_eq_half_norm_sub_sq] at hVt_le
    have hnorm0_lt : ‖U 0 - ΞStar‖ < ε := lt_of_lt_of_le hU0 (min_le_right _ _)
    have hnorm_le : ‖U t - ΞStar‖ ≤ ‖U 0 - ΞStar‖ := by
      nlinarith [norm_nonneg (U t - ΞStar), norm_nonneg (U 0 - ΞStar)]
    exact lt_of_le_of_lt hnorm_le hnorm0_lt
  have hGAS : ODE.IsGloballyAsymptoticallyStableIn p.drift coupledICCDomain ΞStar := by
    rw [ODE.isGloballyAsymptoticallyStableIn_iff]
    refine ⟨heq.1, hLyap, fun U hU hU0 ↦ ?_⟩
    have hnorm_decay (t : ℝ) (ht : 0 ≤ t) :
        ‖U t - ΞStar‖ ^ 2 ≤ (2 * p.lyapunov ΞStar (U 0)) * Real.exp (-κ * t) := by
      have hEt := hlocal_decay ht (hU.restrict_Icc ht) hU0 ⟨ht, le_rfl⟩
      have hVt : p.lyapunov ΞStar (U t) ≤ p.lyapunov ΞStar (U 0) * Real.exp (-κ * t) := by
        have hmul := mul_le_mul_of_nonneg_right hEt (Real.exp_pos (-κ * t)).le
        have hexp1 : p.lyapunov ΞStar (U t) * (Real.exp (κ * t) * Real.exp (-κ * t)) =
            p.lyapunov ΞStar (U t) := by rw [← Real.exp_add]; simp
        linarith
      rw [p.lyapunov_eq_half_norm_sub_sq] at hVt
      linarith
    have hsq_tendsto : Tendsto (fun t : ℝ ↦ ‖U t - ΞStar‖ ^ 2) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ (2 * p.lyapunov ΞStar (U 0)) * Real.exp (-κ * t))
          atTop (𝓝 0) := by
        have hneg : Tendsto (fun t : ℝ ↦ -κ * t) atTop atBot :=
          Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ_pos)
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul
          (2 * p.lyapunov ΞStar (U 0))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
        (.of_forall fun _ ↦ sq_nonneg _)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hnorm_decay t ht)
    have hnorm_tendsto : Tendsto (fun t : ℝ ↦ ‖U t - ΞStar‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto
  exact ⟨hconst_zero, hGAS, fun H hH ↦
    p.eq_of_isGloballyAsymptoticallyStableIn_of_isEquilibrium hGAS hH⟩

private lemma CoupledICCParams.coupledParabolicThresholds_nonneg
    (p : CoupledICCParams) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK_lt : K < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz))) :
    0 ≤ p.τ * p.b₁ +
        ((p.τ * (p.b₀ + p.ε * p.k₁ * (p.a₀ + p.c))) ^ 2 / (-p.τ * p.ε * p.k₁ * p.a₁ - 2 * K) +
          (-p.τ * p.ε * p.k₂ * p.c) ^ 2 / (-p.τ * p.ε * p.k₂ * p.a₁ - 2 * K) +
          ((p.τ * p.μ / p.z₀) ^ 2 + (p.τ * p.ε * p.lam * p.ρ / 4) ^ 2) /
            (p.τ * p.ε / p.τz - 2 * K) + 2 * K) + p.coupledDecayRate K ∧
      0 ≤ p.τ * p.b₁ +
        ((p.τ * (p.b₀ + p.ε * p.k₂ * (p.a₀ + p.c))) ^ 2 / (-p.τ * p.ε * p.k₂ * p.a₁ - 2 * K) +
          (-p.τ * p.ε * p.k₁ * p.c) ^ 2 / (-p.τ * p.ε * p.k₁ * p.a₁ - 2 * K) +
          ((p.τ * p.μ / p.z₀) ^ 2 + (p.τ * p.ε * p.lam * p.ρ / 4) ^ 2) /
            (p.τ * p.ε / p.τz - 2 * K) + 2 * K) + p.coupledDecayRate K := by
  have hte_pos : 0 < p.τ * p.ε := mul_pos p.hτ p.hε
  have hη_y₁_pos : 0 < -p.τ * p.ε * p.k₁ * p.a₁ - 2 * K := by
    have h1 := lt_of_lt_of_le hK_lt
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (half_pos hte_pos).le)
    linarith
  have hη_y₂_pos : 0 < -p.τ * p.ε * p.k₂ * p.a₁ - 2 * K := by
    have h2 := lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (half_pos hte_pos).le)
    linarith
  have hη_z_pos : 0 < p.τ * p.ε / p.τz - 2 * K := by
    have h3 := lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) (half_pos hte_pos).le)
    linarith [show (p.τ * p.ε / 2) * (1 / p.τz) = (p.τ * p.ε / p.τz) / 2 by ring]
  have hc₀_pos : 0 < p.coupledDecayRate K :=
    (p.coupledDecay_pos_and_rem_nonneg 0 hK_nn hK_lt).1
  refine ⟨by have := p.hτ; have := p.hb₁; positivity,
    by have := p.hτ; have := p.hb₁; positivity⟩

/-- **Remark 4.5 parabolic-part antitonicity in $(|x_1^*|, |x_2^*|)$ (`\label{remfin}`,
`main.tex:951-955`)**:
1. For any admissible noise level $0 \le K < \frac{\tau \varepsilon}{2}
   \min\{-k_1 a_1, -k_2 a_1, \frac{1}{\tau_z}\}$, the sum of the two parabolic remainders in
   `coupledRemainderConst` decreases monotonically as $|x_1^*|$ and $|x_2^*|$ increase
   (`|x₁| ≤ |x₁'|`, `|x₂| ≤ |x₂'|`), and vanishes identically whenever
   $\frac{3}{4}\tau (x_1^*)^2 \ge \tau b_1 + M_1 + c_0$ and
   $\frac{3}{4}\tau (x_2^*)^2 \ge \tau b_1 + M_2 + c_0$.
2. At $K = 0$, the full 6D asymptotic constant
   `coupledAsymptoticConst p (WithLp.toLp 2 ![x₁, y₁, z₁, x₂, y₂, z₂]) 0` is antitone in
   $(|x_1^*|, |x_2^*|)$. -/
theorem CoupledICCParams.coupledAsymptoticConst_parabolic_part_antitone_abs_xStar
    (p : CoupledICCParams) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK_lt : K < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz))) :
    let c₀ := p.coupledDecayRate K
    let M₁ := (p.τ * (p.b₀ + p.ε * p.k₁ * (p.a₀ + p.c))) ^ 2 / (-p.τ * p.ε * p.k₁ * p.a₁ - 2 * K) +
      (-p.τ * p.ε * p.k₂ * p.c) ^ 2 / (-p.τ * p.ε * p.k₂ * p.a₁ - 2 * K) +
      ((p.τ * p.μ / p.z₀) ^ 2 + (p.τ * p.ε * p.lam * p.ρ / 4) ^ 2) /
        (p.τ * p.ε / p.τz - 2 * K) + 2 * K
    let M₂ := (p.τ * (p.b₀ + p.ε * p.k₂ * (p.a₀ + p.c))) ^ 2 / (-p.τ * p.ε * p.k₂ * p.a₁ - 2 * K) +
      (-p.τ * p.ε * p.k₁ * p.c) ^ 2 / (-p.τ * p.ε * p.k₁ * p.a₁ - 2 * K) +
      ((p.τ * p.μ / p.z₀) ^ 2 + (p.τ * p.ε * p.lam * p.ρ / 4) ^ 2) /
        (p.τ * p.ε / p.τz - 2 * K) + 2 * K
    (∀ x₁ x₁' x₂ x₂' : ℝ, |x₁| ≤ |x₁'| → |x₂| ≤ |x₂'| →
      parabolicRemainder p.τ (p.τ * p.b₁ + M₁ + c₀) x₁' +
          parabolicRemainder p.τ (p.τ * p.b₁ + M₂ + c₀) x₂' ≤
        parabolicRemainder p.τ (p.τ * p.b₁ + M₁ + c₀) x₁ +
          parabolicRemainder p.τ (p.τ * p.b₁ + M₂ + c₀) x₂) ∧
      (∀ x₁ x₂ : ℝ,
        p.τ * p.b₁ + M₁ + c₀ ≤ (3 / 4) * p.τ * x₁ ^ 2 →
        p.τ * p.b₁ + M₂ + c₀ ≤ (3 / 4) * p.τ * x₂ ^ 2 →
        parabolicRemainder p.τ (p.τ * p.b₁ + M₁ + c₀) x₁ +
          parabolicRemainder p.τ (p.τ * p.b₁ + M₂ + c₀) x₂ = 0) ∧
      (∀ y₁ y₂ z₁ z₂ x₁ x₁' x₂ x₂' : ℝ, |x₁| ≤ |x₁'| → |x₂| ≤ |x₂'| →
        p.coupledAsymptoticConst (WithLp.toLp 2 ![x₁', y₁, z₁, x₂', y₂, z₂]) 0 ≤
          p.coupledAsymptoticConst (WithLp.toLp 2 ![x₁, y₁, z₁, x₂, y₂, z₂]) 0) := by
  dsimp only
  obtain ⟨hQ₁_nn, hQ₂_nn⟩ := p.coupledParabolicThresholds_nonneg hK_nn hK_lt
  have hpar₁ := parabolicRemainder_antitone_and_vanishing p.hτ hQ₁_nn
  have hpar₂ := parabolicRemainder_antitone_and_vanishing p.hτ hQ₂_nn
  refine ⟨fun x₁ x₁' x₂ x₂' hx₁ hx₂ ↦ add_le_add (hpar₁.1 x₁ x₁' hx₁) (hpar₂.1 x₂ x₂' hx₂),
    fun x₁ x₂ hfar₁ hfar₂ ↦ ?_, fun y₁ y₂ z₁ z₂ x₁ x₁' x₂ x₂' hx₁ hx₂ ↦ ?_⟩
  · rw [hpar₁.2 x₁ hfar₁, hpar₂.2 x₂ hfar₂, add_zero]
  · have hK0_lt : (0 : ℝ) <
        (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz)) := by
      refine mul_pos (half_pos (mul_pos p.hτ p.hε))
        (lt_min ?_ (lt_min ?_ (one_div_pos.mpr p.hτz)))
      · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr p.hk₁) p.ha₁
      · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr p.hk₂) p.ha₁
    have hc₀0_pos : 0 < p.coupledDecayRate 0 :=
      (p.coupledDecay_pos_and_rem_nonneg 0 le_rfl hK0_lt).1
    obtain ⟨hQ₁0_nn, hQ₂0_nn⟩ := p.coupledParabolicThresholds_nonneg le_rfl hK0_lt
    simp only [mul_zero, sub_zero, add_zero] at hQ₁0_nn hQ₂0_nn
    have hrem0_le :
        p.coupledRemainderConst (WithLp.toLp 2 ![x₁', y₁, z₁, x₂', y₂, z₂]) 0 ≤
          p.coupledRemainderConst (WithLp.toLp 2 ![x₁, y₁, z₁, x₂, y₂, z₂]) 0 := by
      unfold CoupledICCParams.coupledRemainderConst
      dsimp only
      simp only [Matrix.cons_val_zero, Matrix.cons_val,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      exact add_le_add
        ((parabolicRemainder_antitone_and_vanishing p.hτ hQ₁0_nn).1 x₁ x₁' hx₁)
        ((parabolicRemainder_antitone_and_vanishing p.hτ hQ₂0_nn).1 x₂ x₂' hx₂)
    exact div_le_div_of_nonneg_right hrem0_le hc₀0_pos.le

/-- **Remark 4.5 monotonicity in the noise level $K$ (`\label{remfin}`, `main.tex:954`)**:
for any equilibrium $\Xi^* \in \mathbb{R}^6$ and admissible noise intensities
$0 \le K_1 \le K_2 < \frac{\tau \varepsilon}{2}\min\{-k_1 a_1, -k_2 a_1, \frac{1}{\tau_z}\}$,
the 6D oscillation bound constant satisfies
`coupledAsymptoticConst p ΞStar K₁ ≤ coupledAsymptoticConst p ΞStar K₂`. -/
theorem CoupledICCParams.coupledAsymptoticConst_monotone_K (p : CoupledICCParams)
    (ΞStar : EuclideanSpace ℝ (Fin 6)) {K₁ K₂ : ℝ}
    (hK₁_nn : 0 ≤ K₁) (hK₁₂ : K₁ ≤ K₂)
    (hK₂_lt : K₂ < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz))) :
    p.coupledAsymptoticConst ΞStar K₁ ≤ p.coupledAsymptoticConst ΞStar K₂ := by
  have hK₂_nn : 0 ≤ K₂ := hK₁_nn.trans hK₁₂
  have hK₁_lt : K₁ < (p.τ * p.ε / 2) * min (-p.k₁ * p.a₁) (min (-p.k₂ * p.a₁) (1 / p.τz)) :=
    lt_of_le_of_lt hK₁₂ hK₂_lt
  have hte_pos : 0 < p.τ * p.ε := mul_pos p.hτ p.hε
  set L₁ := p.τ * p.μ / p.z₀
  set L₂ := p.τ * p.ε * p.lam * p.ρ / 4
  set D₁ := p.τ * (p.b₀ + p.ε * p.k₁ * (p.a₀ + p.c))
  set D₂ := p.τ * (p.b₀ + p.ε * p.k₂ * (p.a₀ + p.c))
  set H₁ := -p.τ * p.ε * p.k₁ * p.c
  set H₂ := -p.τ * p.ε * p.k₂ * p.c
  set a := -p.τ * p.ε * p.k₁ * p.a₁
  set b := -p.τ * p.ε * p.k₂ * p.a₁
  set d := p.τ * p.ε / p.τz
  set η_y₁1 := a - 2 * K₁
  set η_y₁2 := a - 2 * K₂
  set η_y₂1 := b - 2 * K₁
  set η_y₂2 := b - 2 * K₂
  set η_z1 := d - 2 * K₁
  set η_z2 := d - 2 * K₂
  have hη_y₁2_pos : 0 < η_y₁2 := by
    have h1 := lt_of_lt_of_le hK₂_lt
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (half_pos hte_pos).le)
    dsimp [η_y₁2, a]; linarith
  have hη_y₂2_pos : 0 < η_y₂2 := by
    have h2 := lt_of_lt_of_le hK₂_lt (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (half_pos hte_pos).le)
    dsimp [η_y₂2, b]; linarith
  have hη_z2_pos : 0 < η_z2 := by
    have h3 := lt_of_lt_of_le hK₂_lt (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) (half_pos hte_pos).le)
    dsimp [η_z2, d]
    linarith [show (p.τ * p.ε / 2) * (1 / p.τz) = (p.τ * p.ε / p.τz) / 2 by ring]
  have hη_y₁_le : η_y₁2 ≤ η_y₁1 := by dsimp [η_y₁1, η_y₁2]; linarith
  have hη_y₂_le : η_y₂2 ≤ η_y₂1 := by dsimp [η_y₂1, η_y₂2]; linarith
  have hη_z_le : η_z2 ≤ η_z1 := by dsimp [η_z1, η_z2]; linarith
  obtain ⟨hc1_pos, _⟩ := p.coupledDecay_pos_and_rem_nonneg ΞStar hK₁_nn hK₁_lt
  obtain ⟨hc2_pos, hrem2_nn⟩ := p.coupledDecay_pos_and_rem_nonneg ΞStar hK₂_nn hK₂_lt
  have hc_le : p.coupledDecayRate K₂ ≤ p.coupledDecayRate K₁ := by
    unfold CoupledICCParams.coupledDecayRate
    exact mul_le_mul_of_nonneg_left (min_le_min hη_y₁_le (min_le_min hη_y₂_le hη_z_le))
      (by norm_num)
  have h2Kc (K : ℝ) :
      2 * K + p.coupledDecayRate K =
        (1 / 2) * min (a + 2 * K) (min (b + 2 * K) (d + 2 * K)) := by
    unfold CoupledICCParams.coupledDecayRate
    have hshift : 4 * K + min (a - 2 * K) (min (b - 2 * K) (d - 2 * K)) =
        min (a + 2 * K) (min (b + 2 * K) (d + 2 * K)) := by
      rw [add_min, add_min]
      congr 1
      · ring
      · congr 1 <;> ring
    change 2 * K + (1 / 2) * min (a - 2 * K) (min (b - 2 * K) (d - 2 * K)) = _
    linarith
  have h2Kc_le : 2 * K₁ + p.coupledDecayRate K₁ ≤ 2 * K₂ + p.coupledDecayRate K₂ := by
    rw [h2Kc K₁, h2Kc K₂]
    exact mul_le_mul_of_nonneg_left
      (min_le_min (by linarith) (min_le_min (by linarith) (by linarith))) (by norm_num)
  obtain ⟨hQ₁1_nn, hQ₂1_nn⟩ := p.coupledParabolicThresholds_nonneg hK₁_nn hK₁_lt
  have hQ₁_le :
      p.τ * p.b₁ + (D₁ ^ 2 / η_y₁1 + H₂ ^ 2 / η_y₂1 + (L₁ ^ 2 + L₂ ^ 2) / η_z1 + 2 * K₁) +
          p.coupledDecayRate K₁ ≤
        p.τ * p.b₁ + (D₁ ^ 2 / η_y₁2 + H₂ ^ 2 / η_y₂2 + (L₁ ^ 2 + L₂ ^ 2) / η_z2 + 2 * K₂) +
          p.coupledDecayRate K₂ := by
    have h1 := div_le_div_of_nonneg_left (sq_nonneg D₁) hη_y₁2_pos hη_y₁_le
    have h2 := div_le_div_of_nonneg_left (sq_nonneg H₂) hη_y₂2_pos hη_y₂_le
    have h3 := div_le_div_of_nonneg_left (add_nonneg (sq_nonneg L₁) (sq_nonneg L₂))
      hη_z2_pos hη_z_le
    linarith
  have hQ₂_le :
      p.τ * p.b₁ + (D₂ ^ 2 / η_y₂1 + H₁ ^ 2 / η_y₁1 + (L₁ ^ 2 + L₂ ^ 2) / η_z1 + 2 * K₁) +
          p.coupledDecayRate K₁ ≤
        p.τ * p.b₁ + (D₂ ^ 2 / η_y₂2 + H₁ ^ 2 / η_y₁2 + (L₁ ^ 2 + L₂ ^ 2) / η_z2 + 2 * K₂) +
          p.coupledDecayRate K₂ := by
    have h1 := div_le_div_of_nonneg_left (sq_nonneg D₂) hη_y₂2_pos hη_y₂_le
    have h2 := div_le_div_of_nonneg_left (sq_nonneg H₁) hη_y₁2_pos hη_y₁_le
    have h3 := div_le_div_of_nonneg_left (add_nonneg (sq_nonneg L₁) (sq_nonneg L₂))
      hη_z2_pos hη_z_le
    linarith
  have hpar_mono {Q₁ Q₂ x : ℝ} (hQ₁_nn : 0 ≤ Q₁) (hQ : Q₁ ≤ Q₂) :
      parabolicRemainder p.τ Q₁ x ≤ parabolicRemainder p.τ Q₂ x := by
    change (8 * Q₁ / p.τ) * max (Q₁ - (3 / 4) * p.τ * x ^ 2) 0 ≤
      (8 * Q₂ / p.τ) * max (Q₂ - (3 / 4) * p.τ * x ^ 2) 0
    refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) p.hτ.le)
      (max_le_max_right 0 (by linarith)) (le_max_right _ _)
      (div_nonneg (by linarith) p.hτ.le)
  have hrem_le : p.coupledRemainderConst ΞStar K₁ ≤ p.coupledRemainderConst ΞStar K₂ := by
    unfold CoupledICCParams.coupledRemainderConst
    dsimp only
    have hD_le : 2 * K₁ * (1 + ‖ΞStar‖ ^ 2) ≤ 2 * K₂ * (1 + ‖ΞStar‖ ^ 2) := by
      have hnorm : 0 ≤ 1 + ‖ΞStar‖ ^ 2 := by positivity
      nlinarith
    exact add_le_add (add_le_add hD_le (hpar_mono hQ₁1_nn hQ₁_le)) (hpar_mono hQ₂1_nn hQ₂_le)
  unfold CoupledICCParams.coupledAsymptoticConst
  calc
    p.coupledRemainderConst ΞStar K₁ / p.coupledDecayRate K₁
        ≤ p.coupledRemainderConst ΞStar K₂ / p.coupledDecayRate K₁ :=
      div_le_div_of_nonneg_right hrem_le hc1_pos.le
    _ ≤ p.coupledRemainderConst ΞStar K₂ / p.coupledDecayRate K₂ :=
      div_le_div_of_nonneg_left hrem2_nn hc2_pos hc_le

/-- Explicit coupled ($c = 1 / 10 \ne 0$) parameter witness in the total-oscillation-death
regime (`main.tex:954`). -/
def witnessCoupledICCParams : CoupledICCParams where
  τ := 1
  b₀ := -41 / 40
  b₁ := 1 / 2
  z₀ := 2
  ε := 1
  k₁ := 1
  k₂ := 1
  a₀ := 1
  a₁ := -1
  a₂ := 64
  c := 1 / 10
  lam := 1
  ρ := 1
  xon := -4
  zb := 3 / 2
  τz := 1
  μ := 1
  hτ := by norm_num
  hb₀ := by norm_num
  hb₁ := by norm_num
  hz₀ := by norm_num
  hε := by norm_num
  hk₁ := by norm_num
  hk₂ := by norm_num
  ha₀ := by norm_num
  ha₁ := by norm_num
  ha₂ := by norm_num
  hlam := by norm_num
  hρ := by norm_num
  hzb := by norm_num
  hτz := by norm_num
  hμ := by norm_num

/-- Explicit homogeneous equilibrium $(-4, 60, 2, -4, 60, 2)^\top \in \mathcal{R} \times
\mathcal{R}$ of `witnessCoupledICCParams`. -/
def witnessCoupledICCEquilibrium : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![-4, 60, 2, -4, 60, 2]

/-- **Non-vacuity of Theorem 4.4's equilibrium hypothesis (Section 4 `\label{sec5}`)**: with
nonzero intercellular coupling $c = 1 / 10$, `witnessCoupledICCParams` possesses a unique
equilibrium in $\mathcal{R} \times \mathcal{R}$ that is globally asymptotically stable for
`\eqref{6d}` (`ODE.IsGloballyAsymptoticallyStableIn`, proved purely under standard Lean axioms). -/
theorem witnessCoupledICCParams_unique_GAS_equilibrium :
    witnessCoupledICCParams.c ≠ 0 ∧
      ODE.IsGloballyAsymptoticallyStableIn witnessCoupledICCParams.drift coupledICCDomain
        witnessCoupledICCEquilibrium ∧
      ∀ H, witnessCoupledICCParams.IsEquilibrium H → H = witnessCoupledICCEquilibrium := by
  have heq : witnessCoupledICCParams.IsEquilibrium witnessCoupledICCEquilibrium := by
    rw [CoupledICCParams.isEquilibrium_iff]
    simp only [witnessCoupledICCParams, witnessCoupledICCEquilibrium, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hillFeedback_apply,
      sigmoidActivation_apply, sub_self, mul_zero, Real.exp_zero]
    norm_num
  have hres := witnessCoupledICCParams.deterministic_GAS_of_total_oscillation_death heq
    (by
      have h0 : witnessCoupledICCEquilibrium.ofLp 0 = -4 := rfl
      simp only [witnessCoupledICCParams, h0]; norm_num)
    (by
      have h3 : witnessCoupledICCEquilibrium.ofLp 3 = -4 := rfl
      simp only [witnessCoupledICCParams, h3]; norm_num)
  exact ⟨by simp [witnessCoupledICCParams], hres.2.1, hres.2.2⟩

end

end

end Papers.arxiv_2609_13213
