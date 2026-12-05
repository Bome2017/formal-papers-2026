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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_06146.TamingRegularity

import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Deterministic Quadratic Lyapunov Stability and Brouwer Equilibrium Existence

Quadratic Lyapunov drift bounds, Brouwer fixed-point existence of PBE roots under the
$(\varepsilon, \kappa)$-tamed Gibbs policy, and deterministic quadratic Lyapunov / MSBE-loss
coercivity bounds for `arXiv:2602.06146v1`, Sections 2.3 and 2.5, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_06146.gibbsCore_sq_gap_le`,
  `Papers.arxiv_2602_06146.sum_minQ_sq_le_tamed`,
  `Papers.arxiv_2602_06146.exists_tamed_quad_gap_bound`: Gibbs action-gap second-moment
  estimate and uniform positive-definite autocorrelation contraction bound.
* `Papers.arxiv_2602_06146.prop_Qtamed_quadLyap`,
  `Papers.arxiv_2602_06146.exists_zero_of_continuous_coercive`,
  `Papers.arxiv_2602_06146.prop_Qtamed_deterministic`,
  `Papers.arxiv_2602_06146.prop_Qtamed_exists_root`: Proposition `t:Qtamed` deterministic
  quadratic Lyapunov drift `\eqref{e:QuadLyapQ}` and Brouwer equilibrium existence.
* `Papers.arxiv_2602_06146.prop_QSGDtamed_loss_coercive`,
  `Papers.arxiv_2602_06146.prop_QSGDtamed_quadLyap`: quadratic coercivity of `tamedMsbeLoss`
  and deterministic quadratic Lyapunov drift for `tamedMsbeMeanFlow` (Proposition `t:Q-SGDtamed`).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_06146

section QtamedDeterministic

private lemma sq_mul_exp_neg_le_two {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * Real.exp (-t) ≤ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg ht 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat] at hsum
  calc t ^ 2 * Real.exp (-t) = 2 * ((t ^ 2 / 2) * Real.exp (-t)) := by ring
    _ ≤ 2 * (Real.exp t * Real.exp (-t)) := by nlinarith [Real.exp_pos (-t)]
    _ = 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Gibbs action-gap quadratic bound**: under the core tamed Gibbs distribution
$\breve{\phi}_0^\theta(\cdot \mid x)$, the expected squared optimality gap is bounded by
$2 |A| (1 + \|\theta\|^2) / \kappa^2$. -/
theorem gibbsCore_sq_gap_le {S A : Type*} {d : ℕ} [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {κ : ℝ} (hκ : 0 < κ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) :
    ∑ u : A, tamedGibbsCore ψ κ θ x u * (linearQ ψ θ x u - minQ ψ θ x) ^ 2 ≤
      (2 * (Fintype.card A : ℝ)) * (1 + ‖θ‖ ^ 2) / κ ^ 2 := by
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u : A ↦ linearQ ψ θ x u)
  have hκθ : 0 < tamedInvTemp κ θ := tamedInvTemp_pos hκ θ
  have hZ_ge : Real.exp (-(tamedInvTemp κ θ * minQ ψ θ x)) ≤
      ∑ u' : A, Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u')) := by
    rw [minQ_def, hu₀]; exact Finset.single_le_sum
      (f := fun u' ↦ Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u')))
      (fun u' _ ↦ (Real.exp_pos _).le) (mem_univ u₀)
  have hterm (u : A) :
      tamedGibbsCore ψ κ θ x u * (linearQ ψ θ x u - minQ ψ θ x) ^ 2 ≤
        2 / (tamedInvTemp κ θ) ^ 2 := by
    set Δ : ℝ := linearQ ψ θ x u - minQ ψ θ x; have hΔ : 0 ≤ Δ := sub_nonneg.mpr (minQ_le ψ θ x u)
    have hcore_le : tamedGibbsCore ψ κ θ x u ≤ Real.exp (-(tamedInvTemp κ θ * Δ)) := by
      rw [tamedGibbsCore_apply]
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ_ge).trans_eq
        (by rw [← Real.exp_sub]; congr 1; simp only [Δ]; ring)
    calc tamedGibbsCore ψ κ θ x u * Δ ^ 2
        ≤ Real.exp (-(tamedInvTemp κ θ * Δ)) * Δ ^ 2 :=
          mul_le_mul_of_nonneg_right hcore_le (sq_nonneg Δ)
      _ = ((tamedInvTemp κ θ * Δ) ^ 2 * Real.exp (-(tamedInvTemp κ θ * Δ))) /
            (tamedInvTemp κ θ) ^ 2 := by field_simp [hκθ.ne']
      _ ≤ 2 / (tamedInvTemp κ θ) ^ 2 := div_le_div_of_nonneg_right
            (sq_mul_exp_neg_le_two (mul_nonneg hκθ.le hΔ)) (sq_nonneg _)
  calc ∑ u : A, tamedGibbsCore ψ κ θ x u * (linearQ ψ θ x u - minQ ψ θ x) ^ 2
      ≤ ∑ _u : A, 2 / (tamedInvTemp κ θ) ^ 2 := Finset.sum_le_sum fun u _ ↦ hterm u
    _ = (2 * (Fintype.card A : ℝ)) * (1 + ‖θ‖ ^ 2) / κ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, tamedInvTemp_def]
        have hsq : 0 < 1 + ‖θ‖ ^ 2 := by positivity
        rw [div_pow, Real.sq_sqrt hsq.le]; field_simp [hκ.ne', hsq.ne']

/-- **Stationary $\underline{Q}^\theta$ vs. $Q^\theta$ second-moment bound**. -/
theorem sum_minQ_sq_le_tamed {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {κ : ℝ} (hκ : 0 < κ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∑ x : S, tamedStateStationary P ψ ν ε κ θ x * (minQ ψ θ x) ^ 2 ≤
      ((1 + δ) / (1 - ε)) *
        (∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2) +
        (1 + 1 / δ) * (2 * (Fintype.card A : ℝ)) * (1 + ‖θ‖ ^ 2) / κ ^ 2 := by
  have h1ε : 0 < 1 - ε := by linarith
  have hπ_prob : IsProbDist (tamedStateStationary P ψ ν ε κ θ) := by
    rw [tamedStateStationary_eq_stationary hP ψ hν hU hε₀ hε₁.le κ θ]
    exact (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁.le κ θ
      ).isProbDist_stationary
  have hyoung (a b : ℝ) : (a - b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 := by
    have hid : (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 - (a - b) ^ 2 = (δ * a + b) ^ 2 / δ := by
      field_simp [hδ.ne']; ring
    linarith [div_nonneg (sq_nonneg (δ * a + b)) hδ.le]
  have hcore_row (x : S) : (minQ ψ θ x) ^ 2 ≤
      ((1 + δ) / (1 - ε)) * (∑ u : A, tamedGibbsPolicy ψ ν ε κ θ x u * (linearQ ψ θ x u) ^ 2) +
        (1 + 1 / δ) * (2 * (Fintype.card A : ℝ)) * (1 + ‖θ‖ ^ 2) / κ ^ 2 := by
    have hcore := isStochasticMatrix_tamedGibbsCore ψ κ θ
    calc (minQ ψ θ x) ^ 2
        = ∑ u : A, tamedGibbsCore ψ κ θ x u *
            (linearQ ψ θ x u - (linearQ ψ θ x u - minQ ψ θ x)) ^ 2 := by
          simp_rw [sub_sub_cancel, ← Finset.sum_mul, hcore.row_sum x, one_mul]
      _ ≤ ∑ u : A, tamedGibbsCore ψ κ θ x u * ((1 + δ) * (linearQ ψ θ x u) ^ 2 +
            (1 + 1 / δ) * (linearQ ψ θ x u - minQ ψ θ x) ^ 2) := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hyoung _ _) (hcore.nonneg x u)
      _ = (1 + δ) * (∑ u : A, tamedGibbsCore ψ κ θ x u * (linearQ ψ θ x u) ^ 2) +
            (1 + 1 / δ) *
              (∑ u : A, tamedGibbsCore ψ κ θ x u * (linearQ ψ θ x u - minQ ψ θ x) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ((1 + δ) / (1 - ε)) *
            (∑ u : A, tamedGibbsPolicy ψ ν ε κ θ x u * (linearQ ψ θ x u) ^ 2) +
            (1 + 1 / δ) * (2 * (Fintype.card A : ℝ)) * (1 + ‖θ‖ ^ 2) / κ ^ 2 := by
          refine add_le_add ?_ ((mul_le_mul_of_nonneg_left (gibbsCore_sq_gap_le ψ hκ θ x)
            (by positivity)).trans_eq (by ring))
          rw [div_mul_eq_mul_div, le_div_iff₀ h1ε, show (1 + δ) *
              (∑ u : A, tamedGibbsCore ψ κ θ x u * (linearQ ψ θ x u) ^ 2) * (1 - ε) =
            (1 + δ) * ∑ u : A, ((1 - ε) * tamedGibbsCore ψ κ θ x u) * (linearQ ψ θ x u) ^ 2 by
              rw [mul_comm, ← mul_assoc, mul_comm (1 - ε), mul_assoc, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
          rw [tamedGibbsPolicy_apply]; linarith [mul_nonneg hε₀.le (hν.nonneg u)]
  refine (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hcore_row x)
    (hπ_prob.nonneg x)).trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul]
  congr 1; rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    simp only [tamedJointStationary_apply]; ring

/-- Jensen's inequality $(\sum_i p_i f_i)^2 \le \sum_i p_i f_i^2$ for a finite probability
distribution $p$. -/
lemma sq_sum_prob_le {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : ι, p i = 1) (f : ι → ℝ) :
    (∑ i : ι, p i * f i) ^ 2 ≤ ∑ i : ι, p i * (f i) ^ 2 := by
  set μ : ℝ := ∑ i : ι, p i * f i
  have hnn : 0 ≤ ∑ i : ι, p i * (f i - μ) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn i) (sq_nonneg _)
  have hexp : ∑ i : ι, p i * (f i - μ) ^ 2 =
      (∑ i : ι, p i * (f i) ^ 2) - 2 * μ * (∑ i : ι, p i * f i) + μ ^ 2 * (∑ i : ι, p i) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, hp_sum] at hnn; simp only [μ] at hnn ⊢; nlinarith

private lemma sum_condExp_minQ_sq_le_stateStationary {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
        (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2 ≤
      ∑ x' : S, tamedStateStationary P ψ ν ε κ θ x' * (minQ ψ θ x') ^ 2 := by
  have hUθ := isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ
  have hπ_eq := tamedStateStationary_eq_stationary hP ψ hν hU hε₀ hε₁ κ θ
  have hϖ_nn (z : S × A) : 0 ≤ tamedJointStationary P ψ ν ε κ θ z := mul_nonneg
    (by rw [hπ_eq]; exact hUθ.isProbDist_stationary.nonneg z.1)
    ((isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁ κ θ).nonneg z.1 z.2)
  refine (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
    (sq_sum_prob_le (hP.nonneg z.1 z.2) (hP.sum_eq_one z.1 z.2) _) (hϖ_nn z)).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp_rw [tamedJointStationary_apply, Finset.mul_sum]
  trans ∑ x : S, ∑ x' : S, ∑ u : A,
      tamedStateStationary P ψ ν ε κ θ x * tamedGibbsPolicy ψ ν ε κ θ x u *
        (P x u x' * (minQ ψ θ x') ^ 2)
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
  have hstat : ∑ x : S, tamedStateStationary P ψ ν ε κ θ x * tamedStateMatrix P ψ ν ε κ θ x x' =
      tamedStateStationary P ψ ν ε κ θ x' := by
    rw [hπ_eq]; exact congr_fun hUθ.isStationaryMeasure_stationary x'
  rw [← hstat, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tamedStateMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_rayleigh_lb_of_posDef {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosDef) :
    ∃ lam0 > (0 : ℝ),
      ∀ y : EuclideanSpace ℝ (Fin d), lam0 * ‖y‖ ^ 2 ≤ y.ofLp ⬝ᵥ (R *ᵥ y.ofLp) := by
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun y ↦ by rw [Subsingleton.elim y 0]; simp⟩
  · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have he_inner (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ⟪y, e i⟫_ℝ = y.ofLp i := by
      rw [PiLp.inner_apply]; simp [e, Pi.single_apply]
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ i : Fin d, ⟪y, e i⟫_ℝ *
      ∑ j : Fin d, R i j * ⟪y, e j⟫_ℝ
    have hq_eq (y : EuclideanSpace ℝ (Fin d)) : q y = y.ofLp ⬝ᵥ (R *ᵥ y.ofLp) := by
      simp only [q, dotProduct, Matrix.mulVec, he_inner]
    have hq_cont : Continuous q := continuous_finsetSum _ fun i _ ↦ (continuous_id.inner
      continuous_const).mul (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_id.inner continuous_const))
    have he₀_mem : e i₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      have hsq : ‖e i₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he_inner]; simp [e]
      rw [Metric.mem_sphere, dist_zero_right]
      nlinarith [norm_nonneg (e i₀), sq_nonneg (‖e i₀‖ - 1)]
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      ).exists_isMinOn ⟨e i₀, he₀_mem⟩ hq_cont.continuousOn
    have hy₀_norm : ‖y₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy₀_mem
    have hy₀_ne : y₀.ofLp ≠ 0 := fun h0 ↦ by
      have hy0 : y₀ = 0 := by ext i; exact congr_fun h0 i
      rw [hy0, norm_zero] at hy₀_norm; norm_num at hy₀_norm
    refine ⟨q y₀, by rw [hq_eq]; simpa using hR.dotProduct_mulVec_pos hy₀_ne, fun y ↦ ?_⟩
    rw [← hq_eq]; by_cases hy : y = 0
    · subst hy; simp [q]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let u : EuclideanSpace ℝ (Fin d) := (‖y‖⁻¹) • y
      have hmin_u : q y₀ ≤ (‖y‖⁻¹) ^ 2 * q y := by
        refine (hy₀_min (a := u) (by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyn), inv_mul_cancel₀ hyn.ne'])).trans_eq ?_
        simp only [q, u, real_inner_smul_left]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact (mul_le_mul_of_nonneg_right hmin_u (sq_nonneg _)).trans_eq (by field_simp [hyn.ne'])

/-- Uniform quadratic lower bound on $\mathbb{E}_{\varpi_\theta}[(Q^\theta)^2]$ and contraction
bound on $\gamma \mathbb{E}_{\varpi_\theta}[(\mathbb{E}_P[\underline{Q}^\theta(X') \mid Z])^2]$
under positive-definite oblivious autocorrelation and $(\varepsilon, \kappa)$-taming. -/
theorem exists_tamed_quad_gap_bound {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∃ μ₀ > (0 : ℝ), ∀ κ ≥ κ₀, ∀ θ : EuclideanSpace ℝ (Fin d),
        μ₀ * ‖θ‖ ^ 2 ≤
          ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2 ∧
        γ * (∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
            (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) ≤
          (1 - (1 - γ) / 6) *
            (∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2) +
            ((1 - γ) / 6) * μ₀ := by
  obtain ⟨m, _, hm⟩ := exists_doeblin_minorization_of_isAperiodicUnichain hApU
  obtain ⟨lam0, hlam0, hray⟩ := exists_rayleigh_lb_of_posDef hPosDef
  refine ⟨(1 - γ) / 3, by linarith, by linarith, fun ε ⟨hε₀, hε_lt⟩ ↦ ?_⟩
  have hε₁ : ε < 1 := by linarith
  set δ : ℝ := (1 - γ) / 3; have hδ : 0 < δ := by positivity
  set μ₀ : ℝ := (ε ^ (m + 1) / 2) * lam0; have hμ₀ : 0 < μ₀ := by positivity
  set C_gap : ℝ := γ * ((1 + 1 / δ) * (2 * (Fintype.card A : ℝ)))
  set η : ℝ := ((1 - γ) / 6) * μ₀; have hη : 0 < η := by positivity
  set κ₀ : ℝ := Real.sqrt (C_gap / η) + 1
  refine ⟨κ₀, by positivity, μ₀, hμ₀, fun κ hκ θ ↦ ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hQ_lb : μ₀ * ‖θ‖ ^ 2 ≤
      ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2 := by
    calc μ₀ * ‖θ‖ ^ 2 = (ε ^ (m + 1) / 2) * (lam0 * ‖θ‖ ^ 2) := by simp only [μ₀]; ring
      _ ≤ (ε ^ (m + 1) / 2) * (θ.ofLp ⬝ᵥ (autocorrelationMatrix ψ
            (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν)) *ᵥ
              θ.ofLp)) := mul_le_mul_of_nonneg_left (hray θ) (by positivity)
      _ = ∑ z : S × A, ((ε ^ (m + 1) / 2) *
            jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν) z) *
              (linearQ ψ θ z.1 z.2) ^ 2 := by
          rw [dotProduct_autocorrelationMatrix_mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by simp only [linearQ_def]; ring
      _ ≤ _ := Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
            (tamedJointStationary_ge_mul_oblivious hP ψ hν hApU.isUnichain hm hε₀ hε₁.le κ θ z)
            (sq_nonneg _)
  refine ⟨hQ_lb, ?_⟩
  set Q_sq : ℝ := ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2
  have hQ_nn : 0 ≤ Q_sq := le_trans (by positivity) hQ_lb
  have hratio : γ * ((1 + δ) / (1 - ε)) ≤ 1 - (1 - γ) / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have h1 : (1 - δ) * (1 - δ) ≤ (1 - δ) * (1 - ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (by simp only [δ]; linarith)
    have h2 : (1 - δ) * (1 - δ) - γ * (1 + δ) = (2 * (1 - γ) / 3) ^ 2 := by simp only [δ]; ring
    simp only [δ] at h1 h2 ⊢; linarith [sq_nonneg (2 * (1 - γ) / 3)]
  have hκ_sq : C_gap / κ ^ 2 ≤ η := by
    have hrt : Real.sqrt (C_gap / η) ≤ κ := by simp only [κ₀] at hκ; linarith
    have hsq : C_gap / η ≤ κ ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (C_gap / η)]) hrt)
    rw [div_le_iff₀ (sq_pos_of_pos hκ_pos)]
    exact ((div_le_iff₀ hη).mp hsq).trans_eq (mul_comm _ _)
  have hpmin := (sum_condExp_minQ_sq_le_stateStationary hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ
    ).trans (sum_minQ_sq_le_tamed hP ψ hν hApU.isUnichain hδ hε₀ hε₁ hκ_pos θ)
  calc γ * (∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
          (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2)
      ≤ (γ * ((1 + δ) / (1 - ε))) * Q_sq + (C_gap / κ ^ 2) * (1 + ‖θ‖ ^ 2) :=
        (mul_le_mul_of_nonneg_left hpmin hγ₀.le).trans_eq (by simp only [C_gap]; ring)
    _ ≤ (1 - (1 - γ) / 3) * Q_sq + η * (1 + ‖θ‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hratio hQ_nn)
          (mul_le_mul_of_nonneg_right hκ_sq (by positivity))
    _ ≤ (1 - (1 - γ) / 6) * Q_sq + ((1 - γ) / 6) * μ₀ := by simp only [η]; nlinarith

private lemma exists_tamed_quad_gap_and_cost {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∃ C_max ≥ (0 : ℝ),
      (∀ z : S × A, (c z.1 z.2) ^ 2 ≤ C_max ^ 2) ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ, ∃ κ₀ > (0 : ℝ), ∃ μ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∀ θ : EuclideanSpace ℝ (Fin d),
          μ₀ * ‖θ‖ ^ 2 ≤
            ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2 ∧
          γ * (∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
              (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) ≤
            (1 - (1 - γ) / 6) *
              (∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2) +
              ((1 - γ) / 6) * μ₀ := by
  have : Nonempty S := hApU.isUnichain.nonempty
  obtain ⟨ε_γ, hε_γ0, hε_γ1, hcore⟩ := exists_tamed_quad_gap_bound hP hγ₀ hγ₁ ψ hν hApU hPosDef
  set C_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
  have hC_max : 0 ≤ C_max := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun w : S × A ↦ |c w.1 w.2|) (mem_univ (Classical.arbitrary (S × A))))
  refine ⟨ε_γ, hε_γ0, hε_γ1, C_max, hC_max, fun z ↦ ?_, hcore⟩
  have hle : |c z.1 z.2| ≤ C_max := Finset.le_sup' (fun w : S × A ↦ |c w.1 w.2|) (mem_univ z)
  nlinarith [sq_abs (c z.1 z.2), abs_nonneg (c z.1 z.2)]

/-- **Proposition `t:Qtamed` (i) — Deterministic Quadratic Lyapunov Drift**. -/
theorem prop_Qtamed_quadLyap {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∃ ε₀ > (0 : ℝ), ∃ b₀ > (0 : ℝ), ∀ θ : EuclideanSpace ℝ (Fin d),
          b₀ ≤ ‖θ‖ → ⟪θ, tamedPbeMeanFlow P c γ ψ ν ε κ θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2 := by
  obtain ⟨ε_γ, hε_γ0, hε_γ1, C_max, _, hcz_bound, hcore⟩ :=
    exists_tamed_quad_gap_and_cost hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, μ₀, _, hbound⟩ := hcore ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ ↦ ?_⟩
  set α₁ : ℝ := ((1 - γ) / 4) * μ₀; have hα₁ : 0 < α₁ := by positivity
  set K₀ : ℝ := ((1 - γ) / 12) * μ₀ + C_max ^ 2 / (1 - γ)
  have hK₀ : 0 ≤ K₀ := add_nonneg (by positivity) (div_nonneg (sq_nonneg _) (by linarith))
  set b₀ : ℝ := Real.sqrt ((K₀ + 1) / (α₁ / 2)) + 1
  refine ⟨α₁ / 2, by positivity, b₀, by positivity, fun θ hθ ↦ ?_⟩
  obtain ⟨hQ_lb, hpmin_le⟩ := hbound κ hκ θ
  have hϖ_prob := isProbDist_tamedJointStationary hP ψ hν hApU.isUnichain hε.1
    (by linarith [hε.2]) κ θ
  have hterm (z : S × A) : bellmanResidual P c γ ψ θ z.1 z.2 * linearQ ψ θ z.1 z.2 ≤
      -((3 - γ) / 4) * (linearQ ψ θ z.1 z.2) ^ 2 +
        (γ / 2) * (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2 + C_max ^ 2 / (1 - γ) := by
    set Qz := linearQ ψ θ z.1 z.2; set gz := ∑ x' : S, P z.1 z.2 x' * minQ ψ θ x'
    have hcz_sq : (c z.1 z.2) ^ 2 ≤ C_max ^ 2 := hcz_bound z
    have hy1 : c z.1 z.2 * Qz ≤ ((1 - γ) / 4) * Qz ^ 2 + (c z.1 z.2) ^ 2 / (1 - γ) := by
      have hid : ((1 - γ) / 4) * Qz ^ 2 + (c z.1 z.2) ^ 2 / (1 - γ) - c z.1 z.2 * Qz =
          (((1 - γ) / 2) * Qz - c z.1 z.2) ^ 2 / (1 - γ) := by
        field_simp [show 1 - γ ≠ 0 by linarith]; ring
      linarith [div_nonneg (sq_nonneg (((1 - γ) / 2) * Qz - c z.1 z.2))
        (show 0 ≤ 1 - γ by linarith)]
    have hy2 : γ * gz * Qz ≤ (γ / 2) * Qz ^ 2 + (γ / 2) * gz ^ 2 := by
      nlinarith [sq_nonneg (Qz - gz)]
    have hcost_le : (c z.1 z.2) ^ 2 / (1 - γ) ≤ C_max ^ 2 / (1 - γ) :=
      div_le_div_of_nonneg_right hcz_sq (by linarith)
    rw [bellmanResidual_def]; change (-Qz + c z.1 z.2 + γ * gz) * Qz ≤ _; linarith
  have hsum_le : ⟪θ, tamedPbeMeanFlow P c γ ψ ν ε κ θ⟫_ℝ ≤ -α₁ * ‖θ‖ ^ 2 + K₀ := by
    rw [tamedPbeMeanFlow_def, pbeMeanFlow_def, inner_sum]
    rw [show ∑ z : S × A, ⟪θ, (tamedJointStationary P ψ ν ε κ θ z *
          bellmanResidual P c γ ψ θ z.1 z.2) • ψ z⟫_ℝ =
        ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
          (bellmanResidual P c γ ψ θ z.1 z.2 * linearQ ψ θ z.1 z.2) from
      Finset.sum_congr rfl fun z _ ↦ by rw [real_inner_smul_right, ← linearQ_def]; ring]
    refine (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hterm z)
      (hϖ_prob.nonneg z)).trans ?_
    rw [show ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
          (-((3 - γ) / 4) * (linearQ ψ θ z.1 z.2) ^ 2 +
            (γ / 2) * (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2 + C_max ^ 2 / (1 - γ)) =
        -((3 - γ) / 4) *
          (∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2) +
          (1 / 2) * (γ * ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
            (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) + C_max ^ 2 / (1 - γ) by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hϖ_prob.sum_eq_one, one_mul,
        ← mul_assoc, mul_comm _ (-((3 - γ) / 4)), mul_comm _ (γ / 2), mul_assoc, ← Finset.mul_sum]
      ring]
    have hQ_nn : 0 ≤ ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
        (linearQ ψ θ z.1 z.2) ^ 2 := le_trans (by positivity) hQ_lb
    simp only [α₁, K₀]; nlinarith
  have hb_sq : (K₀ + 1) / (α₁ / 2) ≤ ‖θ‖ ^ 2 := by
    have hrt : Real.sqrt ((K₀ + 1) / (α₁ / 2)) ≤ ‖θ‖ := by simp only [b₀] at hθ; linarith
    exact (Real.sq_sqrt (by positivity)).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg ((K₀ + 1) / (α₁ / 2)), norm_nonneg θ]) hrt)
  linarith [(div_le_iff₀ (show 0 < α₁ / 2 by positivity)).mp hb_sq]

/-- **Brouwer zero theorem for coercive continuous vector fields**. -/
theorem exists_zero_of_continuous_coercive {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hcoerc : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = b₀ → ⟪θ, f θ⟫_ℝ < 0) :
    ∃ θStar : EuclideanSpace ℝ (Fin d), ‖θStar‖ ≤ b₀ ∧ f θStar = 0 := by
  by_contra hno; push Not at hno
  set C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) b₀
  have hne : ∀ x ∈ C, f x ≠ 0 := fun x hx ↦
    hno x (by simpa [C, Metric.mem_closedBall, dist_zero_right] using hx)
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (b₀ / ‖f x‖) • f x
  have hg_cont : ContinuousOn g C := (continuousOn_const.div hf.continuousOn.norm fun x hx ↦
    norm_ne_zero_iff.mpr (hne x hx)).smul hf.continuousOn
  have hg_maps : Set.MapsTo g C C := fun x hx ↦ by
    have hfx : 0 < ‖f x‖ := norm_pos_iff.mpr (hne x hx)
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb₀ hfx),
      div_mul_cancel₀ b₀ hfx.ne', le_rfl]
  obtain ⟨y, hy⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : EuclideanSpace ℝ (Fin d)) hb₀.le
    ⟨hg_maps.restrict g C C, hg_cont.mapsToRestrict hg_maps⟩
  have hy_eq : (b₀ / ‖f y.1‖) • f y.1 = y.1 := congrArg Subtype.val hy
  have hfy_pos : 0 < ‖f y.1‖ := norm_pos_iff.mpr (hne y.1 y.2)
  have hy_norm : ‖y.1‖ = b₀ := by
    rw [← hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb₀ hfy_pos),
      div_mul_cancel₀ b₀ hfy_pos.ne']
  have hprod : (b₀ / ‖f y.1‖) * ⟪y.1, f y.1⟫_ℝ = b₀ ^ 2 := by
    rw [← real_inner_smul_right, hy_eq, real_inner_self_eq_norm_sq, hy_norm]
  have hc_pos : 0 < b₀ / ‖f y.1‖ := div_pos hb₀ hfy_pos
  have hinner_pos : 0 < ⟪y.1, f y.1⟫_ℝ := by nlinarith [sq_pos_of_pos hb₀]
  linarith [hcoerc y.1 hy_norm]

/-- **Proposition `t:Qtamed` (i)–(ii) Combined Deterministic Theorem**. -/
theorem prop_Qtamed_deterministic {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        (∃ ε₀ > (0 : ℝ), ∃ b₀ > (0 : ℝ), ∀ θ : EuclideanSpace ℝ (Fin d),
          b₀ ≤ ‖θ‖ → ⟪θ, tamedPbeMeanFlow P c γ ψ ν ε κ θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2) ∧
        (∃ θStar : EuclideanSpace ℝ (Fin d), tamedPbeMeanFlow P c γ ψ ν ε κ θStar = 0) := by
  obtain ⟨ε_γ, hε_γ0, hε_γ1, hlyap⟩ := prop_Qtamed_quadLyap hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hlyap ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ_ge ↦ ?_⟩
  obtain ⟨ε₀, hε₀, b₀, hb₀, hdrift⟩ := hκ κ hκ_ge
  refine ⟨⟨ε₀, hε₀, b₀, hb₀, hdrift⟩, ?_⟩
  obtain ⟨θStar, _, hroot⟩ := exists_zero_of_continuous_coercive
    (continuous_tamedPbeMeanFlow hP c γ ψ hν hApU.isUnichain hε.1 (by linarith [hε.2]) κ) hb₀
    fun θ hnorm ↦ by
      have hle := hdrift θ hnorm.symm.le
      rw [hnorm] at hle
      nlinarith [sq_pos_of_pos hb₀]
  exact ⟨θStar, hroot⟩

/-- **Proposition `t:Qtamed` (ii) — Existence of a Solution to the Tamed PBE**. -/
theorem prop_Qtamed_exists_root {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∃ θStar : EuclideanSpace ℝ (Fin d), tamedPbeMeanFlow P c γ ψ ν ε κ θStar = 0 := by
  obtain ⟨ε_γ, hε_γ0, hε_γ1, hdet⟩ := prop_Qtamed_deterministic hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  exact ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ let ⟨κ₀, hκ₀, hκ⟩ := hdet ε hε
    ⟨κ₀, hκ₀, fun κ hκ_ge ↦ (hκ κ hκ_ge).2⟩⟩

end QtamedDeterministic

section QSGDtamedCoerciveAndLyap

/-- Algebraic identity factoring expectations of
$(Q^\theta)^2 - \gamma (\mathbb{E}_P \underline{Q}^\theta)^2$ under `tamedJointStationary`. -/
lemma sum_tamed_bellman_aux {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ)
    (ε κ γ a C : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hϖ : IsProbDist (tamedJointStationary P ψ ν ε κ θ)) :
    ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
        (a * ((linearQ ψ θ z.1 z.2) ^ 2 -
          γ * (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) + C) =
      a * ((∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2) -
        γ * ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
          (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) + C := by
  set S1 := ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (linearQ ψ θ z.1 z.2) ^ 2
  set S2 := ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
    (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2
  have hsum1 : ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
      (a * ((linearQ ψ θ z.1 z.2) ^ 2 -
        γ * (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) + C) =
      (a * S1 - a * γ * S2) + C := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hϖ.sum_eq_one, one_mul]
    congr 1
    simp only [S1, S2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hsum1]; ring

/-- **Coercivity of the $(\varepsilon, \kappa)$-tamed MSBE objective**: under the oblivious
aperiodic-unichain and positive-definite autocorrelation assumptions, `tamedMsbeLoss` grows at
least quadratically as $\|\theta\| \to \infty$. -/
theorem prop_QSGDtamed_loss_coercive {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∃ c₁ > (0 : ℝ), ∃ c₂ : ℝ, ∀ θ : EuclideanSpace ℝ (Fin d),
          c₁ * ‖θ‖ ^ 2 - c₂ ≤ tamedMsbeLoss P c γ ψ ν ε κ θ := by
  obtain ⟨ε_γ, hε_γ0, hε_γ1, C_max, _, hcz_bound, hcore⟩ :=
    exists_tamed_quad_gap_and_cost hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, μ₀, _, hbound⟩ := hcore ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ ↦ ⟨((1 - γ) ^ 2 / 12) * μ₀, by positivity,
    ((1 - γ) ^ 2 / 12) * μ₀ + C_max ^ 2, fun θ ↦ ?_⟩⟩
  obtain ⟨hQ_lb, hpmin_le⟩ := hbound κ hκ θ
  have hϖ := isProbDist_tamedJointStationary hP ψ hν hApU.isUnichain hε.1
    (by linarith [hε.2]) κ θ
  have hterm (z : S × A) : ((1 - γ) / 2) * ((linearQ ψ θ z.1 z.2) ^ 2 -
        γ * (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) + (-C_max ^ 2) ≤
      (bellmanResidual P c γ ψ θ z.1 z.2) ^ 2 := by
    set Qz := linearQ ψ θ z.1 z.2; set gz := ∑ x' : S, P z.1 z.2 x' * minQ ψ θ x'
    have hcz : (c z.1 z.2) ^ 2 ≤ C_max ^ 2 := hcz_bound z
    have hd : (1 - γ) * (Qz ^ 2 - γ * gz ^ 2) ≤ (Qz - γ * gz) ^ 2 := by
      nlinarith [sq_nonneg (Qz - gz)]
    rw [bellmanResidual_def]; change _ ≤ (-Qz + c z.1 z.2 + γ * gz) ^ 2
    nlinarith [sq_nonneg ((Qz - γ * gz) - 2 * c z.1 z.2)]
  have hsum : ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * (((1 - γ) / 2) *
        ((linearQ ψ θ z.1 z.2) ^ 2 - γ * (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) +
        (-C_max ^ 2)) ≤ tamedMsbeLoss P c γ ψ ν ε κ θ :=
    Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hterm z) (hϖ.nonneg z)
  rw [sum_tamed_bellman_aux P ψ ν ε κ γ ((1 - γ) / 2) (-C_max ^ 2) θ hϖ] at hsum
  nlinarith [show 0 < 1 - γ by linarith]

/-- **Proposition `t:Q-SGDtamed` (i) — Deterministic Quadratic Lyapunov Drift for MSBE-SGD**. -/
theorem prop_QSGDtamed_quadLyap {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef)
    (φRule : EuclideanSpace ℝ (Fin d) → S → A) (hφ : ∀ θ, IsGreedyPolicy ψ θ (φRule θ)) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∃ ε₀ > (0 : ℝ), ∃ b₀ > (0 : ℝ), ∀ θ : EuclideanSpace ℝ (Fin d),
          b₀ ≤ ‖θ‖ → ⟪θ, tamedMsbeMeanFlow P c γ ψ ν ε κ φRule θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2 := by
  obtain ⟨ε_γ, hε_γ0, hε_γ1, C_max, _, hcz_bound, hcore⟩ :=
    exists_tamed_quad_gap_and_cost hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, μ₀, _, hbound⟩ := hcore ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ ↦ ?_⟩
  set α₁ : ℝ := ((1 - γ) ^ 2 / 12) * μ₀; have hα₁ : 0 < α₁ := by positivity
  set K₀ : ℝ := α₁ + C_max ^ 2 / 2; have hK₀ : 0 ≤ K₀ := by positivity
  set b₀ : ℝ := Real.sqrt ((K₀ + 1) / (α₁ / 2)) + 1
  refine ⟨α₁ / 2, by positivity, b₀, by positivity, fun θ hθ ↦ ?_⟩
  obtain ⟨hQ_lb, hpmin_le⟩ := hbound κ hκ θ
  have hϖ := isProbDist_tamedJointStationary hP ψ hν hApU.isUnichain hε.1
    (by linarith [hε.2]) κ θ
  have hterm (z : S × A) :
      bellmanResidual P c γ ψ θ z.1 z.2 * ⟪θ, msbeElig P γ ψ (φRule θ) z.1 z.2⟫_ℝ ≤
        -((1 - γ) / 2) * ((linearQ ψ θ z.1 z.2) ^ 2 -
          γ * (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) + C_max ^ 2 / 2 := by
    rw [inner_msbeElig_of_isGreedyPolicy P γ ψ (hφ θ) z.1 z.2, bellmanResidual_def]
    set Qz := linearQ ψ θ z.1 z.2; set gz := ∑ x' : S, P z.1 z.2 x' * minQ ψ θ x'
    have hcz : (c z.1 z.2) ^ 2 ≤ C_max ^ 2 := hcz_bound z
    have hd : (1 - γ) * (Qz ^ 2 - γ * gz ^ 2) ≤ (Qz - γ * gz) ^ 2 := by
      nlinarith [sq_nonneg (Qz - gz)]
    change (-Qz + c z.1 z.2 + γ * gz) * (Qz - γ * gz) ≤ _
    nlinarith [sq_nonneg ((Qz - γ * gz) - c z.1 z.2)]
  have hsum_le : ⟪θ, tamedMsbeMeanFlow P c γ ψ ν ε κ φRule θ⟫_ℝ ≤ -α₁ * ‖θ‖ ^ 2 + K₀ := by
    rw [tamedMsbeMeanFlow_def, msbeMeanFlow_def, inner_sum]
    rw [show ∑ z : S × A, ⟪θ, (tamedJointStationary P ψ ν ε κ θ z *
          bellmanResidual P c γ ψ θ z.1 z.2) • msbeElig P γ ψ (φRule θ) z.1 z.2⟫_ℝ =
        ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
          (bellmanResidual P c γ ψ θ z.1 z.2 * ⟪θ, msbeElig P γ ψ (φRule θ) z.1 z.2⟫_ℝ) from
      Finset.sum_congr rfl fun z _ ↦ by rw [real_inner_smul_right]; ring]
    refine (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hterm z) (hϖ.nonneg z)).trans ?_
    rw [sum_tamed_bellman_aux P ψ ν ε κ γ (-((1 - γ) / 2)) (C_max ^ 2 / 2) θ hϖ]
    simp only [α₁, K₀]; nlinarith [show 0 < 1 - γ by linarith]
  have hb_sq : (K₀ + 1) / (α₁ / 2) ≤ ‖θ‖ ^ 2 := by
    have hrt : Real.sqrt ((K₀ + 1) / (α₁ / 2)) ≤ ‖θ‖ := by simp only [b₀] at hθ; linarith
    exact (Real.sq_sqrt (by positivity)).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg ((K₀ + 1) / (α₁ / 2)), norm_nonneg θ]) hrt)
  linarith [(div_le_iff₀ (show 0 < α₁ / 2 by positivity)).mp hb_sq]

end QSGDtamedCoerciveAndLyap

end Papers.arxiv_2602_06146
