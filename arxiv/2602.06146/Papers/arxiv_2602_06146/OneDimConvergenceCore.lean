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

public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import Papers.arxiv_2602_06146.OneDimAnalytic
public import Papers.arxiv_2602_06146.StochasticStabilityCore

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import PaperLib.Probability.StochasticApproximation.LyapunovLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Continuum

/-!
# Core 1D ODE Pseudotrajectory, Zero-Step Compression, and Markov Mixing Helpers

Foundational deterministic and probabilistic building blocks for the 1D almost-sure convergence
result in Prashant Mehta and Sean Meyn, *Optimistic Training and Convergence
of Q-Learning -- Extended Version* (`arXiv:2602.06146v1`), Section 2.4 and Section 3.3, under
standard Lean axioms:

1. Clamping helpers (`clampR`, `clampθ`, `norm_clampθ_le`) and ball-uniform boundedness and
   Lipschitz estimates for `bellmanResidual` and `tamedPbeMeanFlow`.
2. Deterministic 1D Benaïm–Lyapunov–connectedness convergence theorem
   (`tendsto_of_ben99_1d_perturbed_ode`) on compact intervals via `ODE.boundedLipschitzFlow`,
   `IsAsymptoticPseudotrajectory`, `IsInternallyChainTransitive`, and
   `TauCeti.isConnected_iInter_of_directed`.
3. Positive-step-size subsequence compression via `Nat.nth` (`posStepIdx`) for general
   `IsRobbinsMonroStepSize` sequences that may take value zero.
4. Multi-step radial-scale growth, Markov conditional-expectation perturbation bounds, and
   martingale-difference convergence helpers.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_06146

/-! ### 1. Clamping and Ball-Uniform Regularity of `tamedPbeMeanFlow` -/

section ClampingAndRegularity

/-- Scalar clamping onto `[-R, R]`: `clampR R t = max (-R) (min R t)`. -/
def clampR (R t : ℝ) : ℝ := max (-R) (min R t)

/-- Definitional formula for `clampR`. -/
lemma clampR_def (R : ℝ) : clampR R = fun t ↦ max (-R) (min R t) := by
  unfold clampR; rfl

/-- Pointwise evaluation of `clampR`. -/
@[simp] lemma clampR_apply (R t : ℝ) : clampR R t = max (-R) (min R t) := by
  unfold clampR; rfl

private lemma abs_min_sub_min_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  rw [abs_le]
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    exact ⟨by linarith [neg_abs_le (x - y), abs_nonneg (x - y)],
      by linarith [le_abs_self (x - y), abs_nonneg (x - y)]⟩

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rw [abs_le]
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya <;>
    simp only [max_eq_left, max_eq_right, *] <;>
    exact ⟨by linarith [neg_abs_le (x - y), abs_nonneg (x - y)],
      by linarith [le_abs_self (x - y), abs_nonneg (x - y)]⟩

lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clampR R t| ≤ R := by
  rw [clampR_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampR_eq_self {R t : ℝ} (ht : |t| ≤ R) : clampR R t = t := by
  rw [abs_le] at ht
  rw [clampR_apply, min_eq_right ht.2, max_eq_right ht.1]

lemma abs_clampR_sub_le (R t₁ t₂ : ℝ) : |clampR R t₁ - clampR R t₂| ≤ |t₁ - t₂| :=
  (abs_max_sub_max_le (-R) (min R t₁) (min R t₂)).trans (abs_min_sub_min_le R t₁ t₂)

lemma continuous_clampR (R : ℝ) : Continuous (clampR R) := by
  rw [clampR_def]; exact continuous_const.max (continuous_const.min continuous_id)

/-- One-dimensional Euclidean clamping onto the closed ball of radius `R`. -/
noncomputable def clampθ (R : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  euclideanSpaceFinOneEquiv (clampR R (euclideanSpaceFinOneEquiv.symm θ))

/-- Definitional formula for `clampθ`. -/
lemma clampθ_def (R : ℝ) :
    clampθ R =
      fun θ ↦ euclideanSpaceFinOneEquiv (clampR R (euclideanSpaceFinOneEquiv.symm θ)) := by
  unfold clampθ; rfl

/-- Pointwise evaluation of `clampθ`. -/
@[simp] lemma clampθ_apply (R : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    clampθ R θ = euclideanSpaceFinOneEquiv (clampR R (euclideanSpaceFinOneEquiv.symm θ)) := by
  unfold clampθ; rfl

lemma norm_clampθ_le {R : ℝ} (hR : 0 ≤ R) (θ : EuclideanSpace ℝ (Fin 1)) :
    ‖clampθ R θ‖ ≤ R := by
  rw [clampθ_apply, euclideanSpaceFinOneEquiv.norm_map, Real.norm_eq_abs]
  exact abs_clampR_le hR _

lemma clampθ_eq_self {R : ℝ} {θ : EuclideanSpace ℝ (Fin 1)} (hθ : ‖θ‖ ≤ R) :
    clampθ R θ = θ := by
  have hof : |euclideanSpaceFinOneEquiv.symm θ| ≤ R := by
    rw [← Real.norm_eq_abs, euclideanSpaceFinOneEquiv.symm.norm_map]
    exact hθ
  rw [clampθ_apply, clampR_eq_self hof, euclideanSpaceFinOneEquiv.apply_symm_apply]

lemma norm_clampθ_sub_le (R : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖clampθ R θ₁ - clampθ R θ₂‖ ≤ ‖θ₁ - θ₂‖ := by
  rw [clampθ_apply, clampθ_apply, ← map_sub euclideanSpaceFinOneEquiv,
    euclideanSpaceFinOneEquiv.norm_map, Real.norm_eq_abs]
  refine (abs_clampR_sub_le R _ _).trans_eq ?_
  rw [← Real.norm_eq_abs, ← euclideanSpaceFinOneEquiv.symm.map_sub,
    euclideanSpaceFinOneEquiv.symm.norm_map]

lemma continuous_clampθ (R : ℝ) : Continuous (clampθ R) := by
  rw [clampθ_def]
  exact euclideanSpaceFinOneEquiv.continuous.comp
    ((continuous_clampR R).comp euclideanSpaceFinOneEquiv.symm.continuous)

lemma abs_bellmanResidual_sub_le {S A : Type*} {d : ℕ}
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d))
    (x : S) (u : A) :
    |bellmanResidual P c γ ψ θ₁ x u - bellmanResidual P c γ ψ θ₂ x u| ≤
      (1 + |γ|) * (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖) *
        ‖θ₁ - θ₂‖ := by
  set Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
  have hsplit : bellmanResidual P c γ ψ θ₁ x u - bellmanResidual P c γ ψ θ₂ x u =
      -⟪θ₁ - θ₂, ψ (x, u)⟫_ℝ + γ * ∑ x' : S, P x u x' * (minQ ψ θ₁ x' - minQ ψ θ₂ x') := by
    simp only [bellmanResidual_def, linearQ_def, inner_sub_left, Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have h1 : |-⟪θ₁ - θ₂, ψ (x, u)⟫_ℝ| ≤ Mψ * ‖θ₁ - θ₂‖ := by
    rw [abs_neg]
    calc |⟪θ₁ - θ₂, ψ (x, u)⟫_ℝ| ≤ ‖θ₁ - θ₂‖ * ‖ψ (x, u)‖ := abs_real_inner_le_norm _ _
      _ = ‖ψ (x, u)‖ * ‖θ₁ - θ₂‖ := mul_comm _ _
      _ ≤ Mψ * ‖θ₁ - θ₂‖ := mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u))) (norm_nonneg _)
  have h2 : |γ * ∑ x' : S, P x u x' * (minQ ψ θ₁ x' - minQ ψ θ₂ x')| ≤
      |γ| * Mψ * ‖θ₁ - θ₂‖ := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (abs_sum_prob_mul_le (hP.nonneg x u)
      (hP.sum_eq_one x u) _ fun x' ↦ (abs_minQ_sub_minQ_le ψ θ₁ θ₂ x').trans
        (mul_le_mul_of_nonneg_right (Finset.sup'_le _ _ fun u' _ ↦
          Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x', u'))) (norm_nonneg _)))
      (abs_nonneg γ)
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma abs_bellmanResidual_le {S A : Type*} {d : ℕ}
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    |bellmanResidual P c γ ψ θ x u| ≤
      (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|) +
        (1 + |γ|) * (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖) * ‖θ‖ := by
  have h0 : bellmanResidual P c γ ψ 0 x u = c x u := by
    simp [bellmanResidual_def]
  have hsub := abs_bellmanResidual_sub_le hP c γ ψ θ 0 x u
  rw [h0, sub_zero] at hsub
  have hc : |c x u| ≤ Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2| :=
    Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (x, u))
  linarith [abs_sub_abs_le_abs_sub (bellmanResidual P c γ ψ θ x u) (c x u)]

lemma norm_tamedPbeMeanFlow_le_and_lip {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (κ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M_f ≥ (0 : ℝ), ∃ L_f ≥ (0 : ℝ),
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ R → ‖tamedPbeMeanFlow P c γ ψ ν ε κ θ‖ ≤ M_f) ∧
      (∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin d), ‖θ₁‖ ≤ R → ‖θ₂‖ ≤ R →
        ‖tamedPbeMeanFlow P c γ ψ ν ε κ θ₁ - tamedPbeMeanFlow P c γ ψ ν ε κ θ₂‖ ≤
          L_f * ‖θ₁ - θ₂‖) := by
  classical
  have : Nonempty S := hApU.isUnichain.nonempty
  set Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
  set C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
  have hC : 0 ≤ C_max := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (Classical.arbitrary (S × A))))
  obtain ⟨L_pi, hLpi, hpi_lip⟩ :=
    exists_lipschitz_decay_tamedJointStationary_and_deviationMatrix hP ψ hν hApU hε₀ hε₁ κ
  set B_e : ℝ := C_max + (1 + |γ|) * Mψ * R
  have hBe : 0 ≤ B_e := by positivity
  have he_bd {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ R) (z : S × A) :
      |bellmanResidual P c γ ψ θ z.1 z.2| ≤ B_e :=
    (abs_bellmanResidual_le hP c γ ψ θ z.1 z.2).trans (by
      simp only [B_e]; gcongr)
  set M_f : ℝ := B_e * Mψ
  set L_f : ℝ := ((Fintype.card (S × A) : ℝ) * L_pi * B_e + (1 + |γ|) * Mψ) * Mψ
  refine ⟨M_f, mul_nonneg hBe hMψ, L_f, by positivity, fun θ hθ ↦ ?_, fun θ₁ θ₂ hθ₁ hθ₂ ↦ ?_⟩
  · have hϖ := isProbDist_tamedJointStationary hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ
    rw [tamedPbeMeanFlow_def, pbeMeanFlow_def]
    calc ‖∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ z *
            bellmanResidual P c γ ψ θ z.1 z.2) • ψ z‖
        ≤ ∑ z : S × A, ‖(tamedJointStationary P ψ ν ε κ θ z *
            bellmanResidual P c γ ψ θ z.1 z.2) • ψ z‖ := norm_sum_le _ _
      _ = ∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ z *
            |bellmanResidual P c γ ψ θ z.1 z.2|) * ‖ψ z‖ :=
          Finset.sum_congr rfl fun z _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hϖ.nonneg z)]
      _ ≤ ∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ z * B_e) * Mψ :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul
            (mul_le_mul_of_nonneg_left (he_bd hθ z) (hϖ.nonneg z))
            (Finset.le_sup' (fun w : S × A ↦ ‖ψ w‖) (mem_univ z))
            (norm_nonneg _) (mul_nonneg (hϖ.nonneg z) hBe)
      _ = (∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z) * B_e * Mψ := by
          simp_rw [← Finset.sum_mul]
      _ = M_f := by rw [hϖ.sum_eq_one, one_mul]
  · have hϖ₂ := isProbDist_tamedJointStationary hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ₂
    rw [tamedPbeMeanFlow_def, tamedPbeMeanFlow_def, pbeMeanFlow_def, pbeMeanFlow_def,
      ← Finset.sum_sub_distrib]
    have hterm (z : S × A) :
        ‖(tamedJointStationary P ψ ν ε κ θ₁ z * bellmanResidual P c γ ψ θ₁ z.1 z.2) • ψ z -
          (tamedJointStationary P ψ ν ε κ θ₂ z * bellmanResidual P c γ ψ θ₂ z.1 z.2) • ψ z‖ ≤
        (L_pi * B_e + tamedJointStationary P ψ ν ε κ θ₂ z * ((1 + |γ|) * Mψ)) *
          ‖θ₁ - θ₂‖ * Mψ := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hsplit : tamedJointStationary P ψ ν ε κ θ₁ z * bellmanResidual P c γ ψ θ₁ z.1 z.2 -
          tamedJointStationary P ψ ν ε κ θ₂ z * bellmanResidual P c γ ψ θ₂ z.1 z.2 =
          (tamedJointStationary P ψ ν ε κ θ₁ z - tamedJointStationary P ψ ν ε κ θ₂ z) *
            bellmanResidual P c γ ψ θ₁ z.1 z.2 +
          tamedJointStationary P ψ ν ε κ θ₂ z *
            (bellmanResidual P c γ ψ θ₁ z.1 z.2 - bellmanResidual P c γ ψ θ₂ z.1 z.2) := by
        ring
      have hpi : |tamedJointStationary P ψ ν ε κ θ₁ z - tamedJointStationary P ψ ν ε κ θ₂ z| ≤
          L_pi * ‖θ₁ - θ₂‖ :=
        ((hpi_lip θ₁ θ₂).1 z).trans (div_le_self (mul_nonneg hLpi.le (norm_nonneg _))
          (by linarith [le_max_left ‖θ₁‖ ‖θ₂‖, norm_nonneg θ₁]))
      have habs : |tamedJointStationary P ψ ν ε κ θ₁ z * bellmanResidual P c γ ψ θ₁ z.1 z.2 -
          tamedJointStationary P ψ ν ε κ θ₂ z * bellmanResidual P c γ ψ θ₂ z.1 z.2| ≤
          (L_pi * B_e + tamedJointStationary P ψ ν ε κ θ₂ z * ((1 + |γ|) * Mψ)) * ‖θ₁ - θ₂‖ := by
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hϖ₂.nonneg z)]
        exact (add_le_add
          (mul_le_mul hpi (he_bd hθ₁ z) (abs_nonneg _) (mul_nonneg hLpi.le (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left (abs_bellmanResidual_sub_le hP c γ ψ θ₁ θ₂ z.1 z.2)
            (hϖ₂.nonneg z))).trans_eq (by ring)
      exact mul_le_mul habs (Finset.le_sup' (fun w : S × A ↦ ‖ψ w‖) (mem_univ z))
        (norm_nonneg _) (mul_nonneg (add_nonneg (mul_nonneg hLpi.le hBe)
          (mul_nonneg (hϖ₂.nonneg z) (mul_nonneg (by positivity) hMψ))) (norm_nonneg _))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ ↦ hterm z).trans_eq ?_)
    simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_mul, hϖ₂.sum_eq_one, one_mul, L_f]
    ring

end ClampingAndRegularity

/-! ### 2. Deterministic 1D Benaïm–Lyapunov–Connectedness Convergence -/

section Deterministic1D

private lemma aptOmegaLimit_eq_iInter_closure_Ici {X : ℝ → ℝ} :
    aptOmegaLimit X = ⋂ n : ℕ, closure (X '' Set.Ici (n : ℝ)) := by
  ext z
  simp only [mem_aptOmegaLimit_iff, Set.mem_iInter]
  constructor
  · rintro ⟨τ, hτ_top, hτ_lim⟩ n
    refine mem_closure_of_tendsto hτ_lim ?_
    filter_upwards [hτ_top.eventually_ge_atTop (n : ℝ)] with k hk
    exact ⟨τ k, hk, rfl⟩
  · intro hz
    have hex (k : ℕ) : ∃ t : ℝ, (k : ℝ) ≤ t ∧ dist (X t) z < ((k : ℝ) + 1)⁻¹ := by
      have hz' := hz k
      rw [Metric.mem_closure_iff] at hz'
      obtain ⟨y, ⟨t, ht, rfl⟩, hdy⟩ := hz' ((k : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨t, ht, by simpa [dist_comm] using hdy⟩
    choose τ hτ_ge hτ_dist using hex
    refine ⟨τ, tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop, Metric.tendsto_atTop.mpr ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hτ_dist k).trans_le ?_⟩
    calc ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
      _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
      _ ≤ ε := hN.le

/-- **Deterministic 1D Benaïm–Lyapunov convergence**: if a bounded real sequence `x n ∈ [-B, B]`
satisfies `x (n + 1) = x n + a n * (f (x n) + ζ n + b n)` with positive Robbins–Monro step
sizes `a`, Kushner–Clark noise `ζ`, `b n → 0`, Lipschitz bounded `f` on `[-(B + 1), B + 1]`, and
finitely many zeros of `f` in `[-B, B]`, then `x` converges to a root of `f` in `[-B, B]`. -/
theorem tendsto_of_ben99_1d_perturbed_ode {B M_f L_f : ℝ} (hB : 0 < B) (hMf : 0 ≤ M_f)
    (hLf : 0 ≤ L_f) {f : ℝ → ℝ} (hf_fin : {t ∈ Set.Icc (-B) B | f t = 0}.Finite)
    (hf_bdd : ∀ t ∈ Set.Icc (-(B + 1)) (B + 1), |f t| ≤ M_f)
    (hf_lip : ∀ t₁ ∈ Set.Icc (-(B + 1)) (B + 1), ∀ t₂ ∈ Set.Icc (-(B + 1)) (B + 1),
      |f t₁ - f t₂| ≤ L_f * |t₁ - t₂|)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0))
    {x ζ b : ℕ → ℝ} (hx_mem : ∀ n, x n ∈ Set.Icc (-B) B)
    (hrec : ∀ n, x (n + 1) = x n + a n * (f (x n) + ζ n + b n))
    (hζ : IsKushnerClarkNoise a ζ) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ xStar ∈ Set.Icc (-B) B, f xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) := by
  have hB1 : 0 ≤ B + 1 := by linarith
  let v₁ : ℝ → ℝ := fun t ↦ f (clampR (B + 1) t)
  have hclamp_mem (t : ℝ) : clampR (B + 1) t ∈ Set.Icc (-(B + 1)) (B + 1) :=
    abs_le.mp (abs_clampR_le hB1 t)
  have hv_bdd_pt (t : ℝ) : ‖v₁ t‖ ≤ M_f := by
    rw [Real.norm_eq_abs]; exact hf_bdd _ (hclamp_mem t)
  have hv_lip_global (t₁ t₂ : ℝ) : ‖v₁ t₁ - v₁ t₂‖ ≤ L_f * ‖t₁ - t₂‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hf_lip _ (hclamp_mem t₁) _ (hclamp_mem t₂)).trans
      (mul_le_mul_of_nonneg_left (abs_clampR_sub_le (B + 1) t₁ t₂) hLf)
  have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖v₁ t‖ ≤ M := ⟨M_f, hMf, hv_bdd_pt⟩
  have hv_lip : ∀ t₀ : ℝ, ∃ r > (0 : ℝ), ∃ L : ℝ≥0, LipschitzOnWith L v₁ (Metric.ball t₀ r) :=
    fun t₀ ↦ ⟨1, zero_lt_one, ⟨L_f, hLf⟩, LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
      have h := hv_lip_global a b
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      rw [Real.dist_eq, Real.dist_eq]
      exact h⟩
  let S₁ : ℝ → ℝ → ℝ := fun t y ↦ ODE.boundedLipschitzFlow v₁ hv_lip hv_bdd y t
  have hS_cont_uncurry : Continuous (Function.uncurry S₁) :=
    (ODE.continuous_boundedLipschitzFlow v₁ hv_lip hv_bdd).comp continuous_swap
  have hS₁ : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S₁ :=
    isContinuousSemigroup_of_continuousOn_uncurry
      (fun y ↦ ODE.boundedLipschitzFlow_zero v₁ hv_lip hv_bdd y)
      (fun t s _ _ y ↦ by
        simp only [S₁]; rw [add_comm]
        exact ODE.boundedLipschitzFlow_add v₁ hv_lip hv_bdd y s t)
      hS_cont_uncurry.continuousOn
  have hS₁_add_rev (y r : ℝ) (_ : 0 ≤ r) (s : ℝ) (_ : 0 ≤ s) : S₁ (r + s) y = S₁ s (S₁ r y) :=
    ODE.boundedLipschitzFlow_add v₁ hv_lip hv_bdd y r s
  have hS₁_deriv (y u : ℝ) : HasDerivAt (fun τ ↦ S₁ τ y) (v₁ (S₁ u y)) u :=
    ODE.hasDerivAt_boundedLipschitzFlow v₁ hv_lip hv_bdd y u
  have hv₁_eq_of_mem {t : ℝ} (ht : t ∈ Set.Icc (-B) B) : v₁ t = f t := by
    have hle : |t| ≤ B + 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [v₁]; rw [clampR_eq_self hle]
  have hrec' (n : ℕ) : x (n + 1) = x n + a n • (v₁ (x n) + ζ n + b n) := by
    rw [hv₁_eq_of_mem (hx_mem n), smul_eq_mul]; exact hrec n
  let K : Set ℝ := Set.Icc (-B) B
  have hK_comp : IsCompact K := isCompact_Icc
  have hx_bdd : Bornology.IsBounded (Set.range x) :=
    hK_comp.isBounded.subset (Set.range_subset_iff.mpr hx_mem)
  let X' : ℝ → ℝ := interpolatedPath a x
  have hX'_apt : IsAsymptoticPseudotrajectory S₁ X' :=
    isAsymptoticPseudotrajectory_interpolatedPath_of_hasDerivAt hLf hv_lip_global
      (fun y ↦ ODE.boundedLipschitzFlow_zero v₁ hv_lip hv_bdd y) hS₁_add_rev hS₁_deriv
      ha_pos ha_div ha_zero hrec' hx_bdd hζ hb
  have hX'_cont : Continuous X' := continuous_interpolatedPath ha_pos ha_div x
  have hX'_mem (t : ℝ) : X' t ∈ K :=
    interpolatedPath_mem_of_convex ha_pos ha_div (convex_Icc (-B) B) hx_mem t
  let L : Set ℝ := aptOmegaLimit X'
  obtain ⟨hL_ne, hL_sub_K, -, -⟩ :=
    hX'_apt.isStrictlyInvariant_aptOmegaLimit hS₁ hK_comp fun t _ ↦ hX'_mem t
  have hL_ict : Dynamics.Semigroup.IsInternallyChainTransitive S₁ L :=
    hX'_apt.isInternallyChainTransitive_aptOmegaLimit hS₁ hS_cont_uncurry.continuousOn hK_comp
      fun t _ ↦ hX'_mem t
  let T : ℕ → Set ℝ := fun n ↦ closure (X' '' Set.Ici (n : ℝ))
  have hL_eq_iInter : L = ⋂ n : ℕ, T n := aptOmegaLimit_eq_iInter_closure_Ici
  have hL_conn : IsConnected L := by
    rw [hL_eq_iInter]
    refine TauCeti.isConnected_iInter_of_directed ?_ ?_ ?_ ?_
    · intro m n; refine ⟨max m n, ?_, ?_⟩
      · exact closure_mono (Set.image_mono
          (Set.Ici_subset_Ici.mpr (by exact_mod_cast le_max_left m n)))
      · exact closure_mono (Set.image_mono
          (Set.Ici_subset_Ici.mpr (by exact_mod_cast le_max_right m n)))
    · intro n; exact ⟨X' (n : ℝ), subset_closure ⟨(n : ℝ), Set.mem_Ici.mpr le_rfl, rfl⟩⟩
    · intro n; exact hK_comp.of_isClosed_subset isClosed_closure
        (closure_minimal (Set.image_subset_iff.mpr fun t _ ↦ hX'_mem t) hK_comp.isClosed)
    · intro n; exact (isPreconnected_Ici.image X' hX'_cont.continuousOn).closure
  let V : ℝ → ℝ := fun y ↦ - ∫ s in (0 : ℝ)..y, v₁ s
  have hv₁_cont : Continuous v₁ := Metric.continuous_iff.mpr fun y ε hε ↦
    ⟨ε / (L_f + 1), by positivity, fun y' hy' ↦ by
      rw [Real.dist_eq] at hy' ⊢
      have hlip := hv_lip_global y' y
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
      calc |v₁ y' - v₁ y| ≤ L_f * |y' - y| := hlip
        _ ≤ (L_f + 1) * |y' - y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L_f + 1) * (ε / (L_f + 1)) := mul_lt_mul_of_pos_left hy' (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)⟩
  have hV_deriv (y : ℝ) : HasDerivAt V (-v₁ y) y :=
    (intervalIntegral.integral_hasDerivAt_right (hv₁_cont.intervalIntegrable 0 y)
      (hv₁_cont.stronglyMeasurableAtFilter _ _) hv₁_cont.continuousAt).neg
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun y ↦ (hV_deriv y).continuousAt
  have hV_orbit_deriv (y u : ℝ) : HasDerivAt (fun τ ↦ V (S₁ τ y)) (-(v₁ (S₁ u y)) ^ 2) u := by
    have h := (hV_deriv (S₁ u y)).comp u (hS₁_deriv y u)
    dsimp [Function.comp] at h
    rw [neg_mul, ← sq] at h
    exact h
  have hV_le : ∀ y ∈ L, ∀ ⦃t : ℝ⦄, 0 ≤ t → V (S₁ t y) ≤ V y := fun y _ t ht ↦ by
    have hanti : Antitone (fun τ ↦ V (S₁ τ y)) := antitone_of_deriv_nonpos
      (fun τ ↦ (hV_orbit_deriv y τ).differentiableAt)
      (fun τ ↦ by rw [(hV_orbit_deriv y τ).deriv]; exact neg_nonpos.mpr (sq_nonneg _))
    simpa only [ODE.boundedLipschitzFlow_zero, S₁] using hanti ht
  let Λ : Set ℝ := {y ∈ K | f y = 0}
  have hV_strict : ∀ y ∈ L, (∀ ⦃t : ℝ⦄, 0 ≤ t → V (S₁ t y) = V y) → y ∈ Λ := by
    intro y hy heq
    have hyK : y ∈ K := hL_sub_K hy
    have hd1 : derivWithin (fun τ ↦ V (S₁ τ y)) (Set.Ici (0 : ℝ)) 0 = -(v₁ y) ^ 2 := by
      have hz := (hV_orbit_deriv y 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
      simpa only [S₁, ODE.boundedLipschitzFlow_zero] using hz
    have hd2 : derivWithin (fun τ ↦ V (S₁ τ y)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      have hcon : derivWithin (fun τ ↦ V (S₁ τ y)) (Set.Ici (0 : ℝ)) 0 =
          derivWithin (fun _ ↦ V y) (Set.Ici (0 : ℝ)) 0 :=
        derivWithin_congr (fun t (ht : t ∈ Set.Ici (0 : ℝ)) ↦ heq ht) (heq le_rfl)
      rw [hcon, (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (V y)).derivWithin
        (uniqueDiffWithinAt_Ici (0 : ℝ))]
    have hv_zero : v₁ y = 0 := by nlinarith [hd1.symm.trans hd2]
    exact ⟨hyK, by rw [← hv₁_eq_of_mem hyK, hv_zero]⟩
  have hV_empty : interior (V '' Λ) = ∅ := by
    rw [← Set.subset_empty_iff]
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    have hinf_sub : (Set.Ioo (y - r) (y + r)).Infinite := Set.Ioo_infinite (by linarith)
    rw [← Real.ball_eq_Ioo] at hinf_sub
    exact (hinf_sub.mono (hball.trans interior_subset)) (hf_fin.image V)
  have hL_sub_Λ : L ⊆ Λ :=
    (hL_ict.const_and_subset_of_setLyapunov hS₁ hV_cont.continuousOn hV_le hV_strict hV_empty).2
  have hL_subsing : L.Subsingleton := by
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Set.Icc_infinite hlt).mono ((hL_conn.isPreconnected.Icc_subset hy₁ hy₂).trans hL_sub_Λ)
        hf_fin
    · exact (Set.Icc_infinite hgt).mono ((hL_conn.isPreconnected.Icc_subset hy₂ hy₁).trans hL_sub_Λ)
        hf_fin
  obtain ⟨xStar, hxStar_L⟩ := hL_ne
  have hL_eq : L = {xStar} := hL_subsing.eq_singleton_of_mem hxStar_L
  obtain ⟨hxStar_K, hxStar_f⟩ := hL_sub_Λ hxStar_L
  obtain ⟨-, -, hdist_lim⟩ :=
    tendsto_infDist_of_aptOmegaLimit_subset hK_comp (fun t _ ↦ hX'_mem t)
      (show aptOmegaLimit X' ⊆ {xStar} from hL_eq.subset)
  have hX'_lim : Tendsto X' atTop (𝓝 xStar) := by
    rw [Metric.tendsto_atTop] at hdist_lim ⊢
    intro ε hε
    obtain ⟨t₀, ht₀⟩ := hdist_lim ε hε
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have h1 := ht₀ t ht
    rwa [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
  have hx_lim : Tendsto x atTop (𝓝 xStar) := by
    have hclk : Tendsto (fun n ↦ X' (stepClock a n)) atTop (𝓝 xStar) :=
      hX'_lim.comp ((tendsto_stepClock_atTop_iff_not_summable fun n ↦ (ha_pos n).le).mpr ha_div)
    simpa only [X', interpolatedPath_stepClock ha_pos x] using hclk
  exact ⟨xStar, hxStar_K, hxStar_f, hx_lim⟩

end Deterministic1D

/-! ### 3. Zero-Step Subsequence Compression via `Nat.nth` -/

section ZeroStepCompression

/-- Subsequence of strictly positive step-size indices via `Nat.nth`. -/
noncomputable def posStepIdx (α : ℕ → ℝ) (m : ℕ) : ℕ :=
  Nat.nth (fun k ↦ 0 < α k) m

/-- Definitional formula for `posStepIdx`. -/
lemma posStepIdx_def (α : ℕ → ℝ) :
    posStepIdx α = Nat.nth (fun k ↦ 0 < α k) := by
  unfold posStepIdx; rfl

lemma infinite_setOf_pos_of_isRobbinsMonroStepSize {α : ℕ → ℝ}
    (hα : IsRobbinsMonroStepSize α) : (Set.ofPred (fun k ↦ 0 < α k)).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hsum : Summable α := summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ by
    have hnot : ¬ (0 < α k) := by simpa [Set.Finite.mem_toFinset] using hk
    exact le_antisymm (not_lt.mp hnot) (hα.nonneg k)
  exact hα.not_summable hsum

lemma posStepIdx_strictMono {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α) :
    StrictMono (posStepIdx α) :=
  Nat.nth_strictMono (infinite_setOf_pos_of_isRobbinsMonroStepSize hα)

lemma posStepIdx_pos {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α) (m : ℕ) :
    0 < α (posStepIdx α m) :=
  Nat.nth_mem_of_infinite (infinite_setOf_pos_of_isRobbinsMonroStepSize hα) m

lemma eq_zero_of_notMem_range_posStepIdx {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α)
    {j : ℕ} (hj : j ∉ Set.range (posStepIdx α)) : α j = 0 := by
  rw [posStepIdx_def,
    Nat.range_nth_of_infinite (infinite_setOf_pos_of_isRobbinsMonroStepSize hα)] at hj
  exact le_antisymm (not_lt.mp (by simpa using hj)) (hα.nonneg j)

lemma notMem_range_posStepIdx_of_lt_first {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α)
    {j : ℕ} (hj : j < posStepIdx α 0) : j ∉ Set.range (posStepIdx α) := by
  rintro ⟨p, rfl⟩
  have := (posStepIdx_strictMono hα).monotone (Nat.zero_le p)
  omega

lemma notMem_range_posStepIdx_of_between {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α)
    {m j : ℕ} (h1 : posStepIdx α m < j) (h2 : j < posStepIdx α (m + 1)) :
    j ∉ Set.range (posStepIdx α) := by
  rintro ⟨p, rfl⟩
  have hmono := posStepIdx_strictMono hα
  have hm_lt : m < p := hmono.lt_iff_lt.mp h1
  have hp_lt : p < m + 1 := hmono.lt_iff_lt.mp h2
  omega

lemma stepClock_comp_posStepIdx {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α) (m : ℕ) :
    stepClock (fun k ↦ α (posStepIdx α k)) m = stepClock α (posStepIdx α m) := by
  induction m with
  | zero =>
    rw [stepClock_zero, stepClock_def]
    exact (Finset.sum_eq_zero fun j hj ↦
      eq_zero_of_notMem_range_posStepIdx hα
        (notMem_range_posStepIdx_of_lt_first hα (Finset.mem_range.mp hj))).symm
  | succ m ih =>
    have hsub := stepClock_sub_of_le (a := α)
      ((posStepIdx_strictMono hα).monotone (Nat.le_succ m))
    rw [Finset.sum_eq_sum_Ico_succ_bot ((posStepIdx_strictMono hα) (Nat.lt_succ_self m))] at hsub
    have hrest : ∑ k ∈ Finset.Ico (posStepIdx α m + 1) (posStepIdx α (m + 1)), α k = 0 :=
      Finset.sum_eq_zero fun j hj ↦ eq_zero_of_notMem_range_posStepIdx hα
        (notMem_range_posStepIdx_of_between hα
          (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
    rw [stepClock_succ, ih]
    linarith

lemma sum_Ico_comp_posStepIdx {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α) (f : ℕ → ℝ)
    {n m : ℕ} (hnm : n ≤ m) :
    ∑ j ∈ Finset.Ico n m, α (posStepIdx α j) * f (posStepIdx α j) =
      ∑ k ∈ Finset.Ico (posStepIdx α n) (posStepIdx α m), α k * f k := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have hm := posStepIdx_strictMono hα
    rw [Finset.sum_Ico_succ_top hnm, ih, ← Finset.sum_Ico_consecutive (fun k ↦ α k * f k)
        (hm.monotone hnm) (hm.monotone (Nat.le_succ m)),
      Finset.sum_eq_sum_Ico_succ_bot (hm (Nat.lt_succ_self m))]
    have hrest : ∑ k ∈ Finset.Ico (posStepIdx α m + 1) (posStepIdx α (m + 1)), α k * f k = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [eq_zero_of_notMem_range_posStepIdx hα
          (notMem_range_posStepIdx_of_between hα
            (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2), zero_mul]
    rw [hrest, add_zero]

lemma isRobbinsMonroStepSize_comp_posStepIdx {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α) :
    IsRobbinsMonroStepSize (fun m ↦ α (posStepIdx α m)) := by
  rw [isRobbinsMonroStepSize_iff]
  refine ⟨fun m ↦ (posStepIdx_pos hα m).le, ?_,
    hα.summable_sq.comp_injective (posStepIdx_strictMono hα).injective⟩
  intro hsum
  apply hα.not_summable
  refine summable_of_sum_range_le hα.nonneg (c := ∑' m, α (posStepIdx α m)) fun N ↦ ?_
  have hle : N ≤ posStepIdx α N := (posStepIdx_strictMono hα).id_le N
  calc ∑ k ∈ Finset.range N, α k
      ≤ ∑ k ∈ Finset.range (posStepIdx α N), α k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun k _ _ ↦ hα.nonneg k
    _ = stepClock (fun m ↦ α (posStepIdx α m)) N := by
        rw [← stepClock_def, stepClock_comp_posStepIdx hα N]
    _ ≤ ∑' m, α (posStepIdx α m) := by
        rw [stepClock_def]
        exact hsum.sum_le_tsum (Finset.range N) fun m _ ↦ (posStepIdx_pos hα m).le

lemma isKushnerClarkNoise_comp_posStepIdx {α ζ : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α)
    (hζ : IsKushnerClarkNoise α ζ) :
    IsKushnerClarkNoise (fun m ↦ α (posStepIdx α m)) (fun m ↦ ζ (posStepIdx α m)) := by
  rw [isKushnerClarkNoise_iff] at hζ ⊢
  intro T hT ε hε
  obtain ⟨N, hN⟩ := hζ T hT ε hε
  refine ⟨N, fun n hn m hm hclk ↦ ?_⟩
  have hm_mono := posStepIdx_strictMono hα
  have h1 : N ≤ posStepIdx α n := le_trans hn (hm_mono.id_le n)
  have h2 : posStepIdx α n ≤ posStepIdx α m := hm_mono.monotone hm
  have h3 : stepClock α (posStepIdx α m) ≤ stepClock α (posStepIdx α n) + T := by
    simpa only [stepClock_comp_posStepIdx hα] using hclk
  have h4 := hN (posStepIdx α n) h1 (posStepIdx α m) h2 h3
  simpa only [Real.norm_eq_abs, smul_eq_mul, sum_Ico_comp_posStepIdx hα ζ hm] using h4

lemma eq_of_between_posStepIdx {E : Type*} {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α)
    {θ : ℕ → E} (hno : ∀ j, j ∉ Set.range (posStepIdx α) → θ (j + 1) = θ j)
    (m : ℕ) {k : ℕ} (h1 : posStepIdx α m < k) (h2 : k ≤ posStepIdx α (m + 1)) :
    θ k = θ (posStepIdx α (m + 1)) := by
  have hdiff : ∀ d : ℕ, posStepIdx α m < posStepIdx α (m + 1) - d →
      θ (posStepIdx α (m + 1) - d) = θ (posStepIdx α (m + 1)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hlt
      have hk1 : posStepIdx α (m + 1) - (d + 1) + 1 = posStepIdx α (m + 1) - d := by omega
      have hj_not : posStepIdx α (m + 1) - (d + 1) ∉ Set.range (posStepIdx α) :=
        notMem_range_posStepIdx_of_between hα hlt (by omega)
      have heq := hno _ hj_not
      rw [hk1] at heq
      rw [← heq]
      exact ih (by omega)
  have h := hdiff (posStepIdx α (m + 1) - k) (by omega)
  rwa [show posStepIdx α (m + 1) - (posStepIdx α (m + 1) - k) = k by omega] at h

lemma tendsto_of_tendsto_comp_posStepIdx {E : Type*} [TopologicalSpace E] {α : ℕ → ℝ}
    (hα : IsRobbinsMonroStepSize α) {θ : ℕ → E}
    (hno : ∀ j, j ∉ Set.range (posStepIdx α) → θ (j + 1) = θ j)
    {θStar : E} (hlim : Tendsto (fun m ↦ θ (posStepIdx α m)) atTop (𝓝 θStar)) :
    Tendsto θ atTop (𝓝 θStar) := by
  rw [tendsto_atTop'] at hlim ⊢
  intro U hU
  obtain ⟨M, hM⟩ := hlim U hU
  refine ⟨posStepIdx α M, fun k hk ↦ ?_⟩
  have hm_mono := posStepIdx_strictMono hα
  have hex : ∃ p : ℕ, k < posStepIdx α p :=
    ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k) (hm_mono.id_le (k + 1))⟩
  classical
  let p := Nat.find hex
  have hp_gt : k < posStepIdx α p := Nat.find_spec hex
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := Nat.eq_zero_of_not_pos hp0
    rw [hpz] at hp_gt
    have hk0 : posStepIdx α 0 ≤ k := le_trans (hm_mono.monotone (Nat.zero_le M)) hk
    omega
  let m := p - 1
  have hm_succ : m + 1 = p := Nat.sub_add_cancel hp_pos
  have hm_le : posStepIdx α m ≤ k := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex (Nat.sub_lt hp_pos Nat.zero_lt_one) hlt
  have hlt_succ : k < posStepIdx α (m + 1) := hm_succ ▸ hp_gt
  have hM_le_m : M ≤ m := by
    have hlt' : posStepIdx α M < posStepIdx α (m + 1) := lt_of_le_of_lt hk hlt_succ
    exact Nat.lt_succ_iff.mp (hm_mono.lt_iff_lt.mp hlt')
  rcases eq_or_lt_of_le hm_le with heq | hgt_m
  · rw [← heq]; exact hM m hM_le_m
  · rw [eq_of_between_posStepIdx hα hno m hgt_m hlt_succ.le]
    exact hM (m + 1) (Nat.le_succ_of_le hM_le_m)

end ZeroStepCompression

/-! ### 4. Radial-Scale Growth, Markov Mixing, and Martingale Noise Tools -/

section MarkovAndMartingale

private lemma radialScale_add_sub_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    radialScale (u + v) ≤ radialScale u + ‖v‖ := by
  rw [radialScale_apply, ← Real.sqrt_sq (add_nonneg (radialScale_pos u).le (norm_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]) (norm_add_le u v)
  nlinarith [radialScale_sq u, norm_le_radialScale u, norm_nonneg v]

lemma radialScale_le_exp_mul {d : ℕ} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {C_step : ℝ}
    (hstep : ∀ j, ‖θ (j + 1) - θ j‖ ≤ C_step * α j * radialScale (θ j))
    (k₀ s : ℕ) :
    radialScale (θ (k₀ + s)) ≤
      Real.exp (C_step * ∑ j ∈ Finset.Ico k₀ (k₀ + s), α j) * radialScale (θ k₀) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k₀ s), mul_add, Real.exp_add,
      mul_comm (Real.exp (C_step * ∑ j ∈ Finset.Ico k₀ (k₀ + s), α j))
        (Real.exp (C_step * α (k₀ + s))),
      mul_assoc]
    have h1 : radialScale (θ (k₀ + s + 1)) ≤
        (1 + C_step * α (k₀ + s)) * radialScale (θ (k₀ + s)) := by
      have hadd := radialScale_add_sub_le (θ (k₀ + s)) (θ (k₀ + s + 1) - θ (k₀ + s))
      rw [add_sub_cancel] at hadd
      calc radialScale (θ (k₀ + s + 1))
          ≤ radialScale (θ (k₀ + s)) + C_step * α (k₀ + s) * radialScale (θ (k₀ + s)) :=
            hadd.trans (add_le_add le_rfl (hstep (k₀ + s)))
        _ = (1 + C_step * α (k₀ + s)) * radialScale (θ (k₀ + s)) := by ring
    calc radialScale (θ (k₀ + s + 1))
        ≤ Real.exp (C_step * α (k₀ + s)) * radialScale (θ (k₀ + s)) :=
          h1.trans (mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (C_step * α (k₀ + s))])
            (radialScale_pos _).le)
      _ ≤ Real.exp (C_step * α (k₀ + s)) *
            (Real.exp (C_step * ∑ j ∈ Finset.Ico k₀ (k₀ + s), α j) * radialScale (θ k₀)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

lemma norm_theta_sub_le_of_step_bound {d : ℕ} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} (hα : ∀ j, 0 ≤ α j) {C_step A_max B : ℝ} (hC : 0 ≤ C_step)
    (hA : ∀ j, α j ≤ A_max) (hB : 0 ≤ B)
    (hstep : ∀ j, ‖θ (j + 1) - θ j‖ ≤ C_step * α j * radialScale (θ j))
    (k₀ M : ℕ) (hk₀ : ‖θ k₀‖ ≤ B) :
    ‖θ (k₀ + M) - θ k₀‖ ≤
      C_step * (Real.exp (C_step * (M : ℝ) * A_max) * (1 + B)) *
        ∑ j ∈ Finset.Ico k₀ (k₀ + M), α j := by
  have hsum_le (M' s : ℕ) (hs : s ≤ M') :
      ∑ j ∈ Finset.Ico k₀ (k₀ + s), α j ≤ (M' : ℝ) * A_max := by
    have hsub : Finset.Ico k₀ (k₀ + s) ⊆ Finset.Ico k₀ (k₀ + M') :=
      Finset.Ico_subset_Ico_right (Nat.add_le_add_left hs k₀)
    have hnn : 0 ≤ A_max := le_trans (hα 0) (hA 0)
    calc ∑ j ∈ Finset.Ico k₀ (k₀ + s), α j
        ≤ ∑ _j ∈ Finset.Ico k₀ (k₀ + M'), A_max :=
          Finset.sum_le_sum_of_subset_of_nonneg
            hsub (fun j _ _ ↦ hα j) |>.trans (Finset.sum_le_sum fun j _ ↦ hA j)
      _ = (M' : ℝ) * A_max := by simp [Nat.card_Ico]
  have hr₀ : radialScale (θ k₀) ≤ 1 + B :=
    (radialScale_le_one_add_norm _).trans (by linarith)
  induction M with
  | zero => simp
  | succ M ih =>
    have htri : ‖θ (k₀ + (M + 1)) - θ k₀‖ ≤
        ‖θ (k₀ + (M + 1)) - θ (k₀ + M)‖ + ‖θ (k₀ + M) - θ k₀‖ := by
      have hid : θ (k₀ + (M + 1)) - θ k₀ =
          (θ (k₀ + (M + 1)) - θ (k₀ + M)) + (θ (k₀ + M) - θ k₀) := by abel
      rw [hid]; exact norm_add_le _ _
    have hgrowth : radialScale (θ (k₀ + M)) ≤
        Real.exp (C_step * ((M + 1 : ℕ) : ℝ) * A_max) * (1 + B) := by
      have h1 := radialScale_le_exp_mul hstep k₀ M
      have hexp : Real.exp (C_step * ∑ j ∈ Finset.Ico k₀ (k₀ + M), α j) ≤
          Real.exp (C_step * ((M + 1 : ℕ) : ℝ) * A_max) := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hsum_le (M + 1) M (Nat.le_succ M)) hC
      exact h1.trans (mul_le_mul hexp hr₀ (radialScale_pos _).le (Real.exp_pos _).le)
    have hstep_M : ‖θ (k₀ + (M + 1)) - θ (k₀ + M)‖ ≤
        C_step * (Real.exp (C_step * ((M + 1 : ℕ) : ℝ) * A_max) * (1 + B)) * α (k₀ + M) := by
      rw [← add_assoc]
      calc ‖θ (k₀ + M + 1) - θ (k₀ + M)‖
          ≤ C_step * α (k₀ + M) * radialScale (θ (k₀ + M)) := hstep (k₀ + M)
        _ ≤ C_step * α (k₀ + M) * (Real.exp (C_step * ((M + 1 : ℕ) : ℝ) * A_max) * (1 + B)) :=
            mul_le_mul_of_nonneg_left hgrowth (mul_nonneg hC (hα _))
        _ = _ := by ring
    have ih_mono : ‖θ (k₀ + M) - θ k₀‖ ≤
        C_step * (Real.exp (C_step * ((M + 1 : ℕ) : ℝ) * A_max) * (1 + B)) *
          ∑ j ∈ Finset.Ico k₀ (k₀ + M), α j := by
      refine ih.trans ?_
      have hexp_mono : Real.exp (C_step * (M : ℝ) * A_max) ≤
          Real.exp (C_step * ((M + 1 : ℕ) : ℝ) * A_max) := by
        refine Real.exp_le_exp.mpr ?_
        have hnn : 0 ≤ A_max := le_trans (hα 0) (hA 0)
        gcongr; omega
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico k₀ (k₀ + M), α j := Finset.sum_nonneg fun j _ ↦ hα j
      gcongr
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k₀ M), mul_add]
    rw [← add_assoc] at hstep_M htri
    linarith

lemma integrable_of_sm_bound {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_sm : StronglyMeasurable[m] f)
    (B : ℝ) (hf_bd : ∀ᵐ ω ∂μ, |f ω| ≤ B) : Integrable f μ :=
  (MemLp.of_bound (p := 1) ((hf_sm.mono hm).aestronglyMeasurable (μ := μ)) B
    (hf_bd.mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω)).integrable le_rfl

lemma sum_indicator_pair_apply {Ω α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (U : Ω → β) (f : α × β → Ω → ℝ) (ω : Ω) :
    (∑ z : α × β, Set.indicator {ω' | X ω' = z.1 ∧ U ω' = z.2} (f z) ω) = f (X ω, U ω) ω := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (X ω, U ω)]
  · simp
  · intro z _ hz; simp only [ite_eq_right_iff]
    exact fun h ↦ (hz (Prod.ext h.1.symm h.2.symm)).elim
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim

lemma ae_tendsto_weightedNoiseSum_of_bounded_md {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ → Ω → ℝ}
    (hd_md : IsMartingaleDifference d ℱ μ) {B : ℝ} (hd_bd : ∀ k, ∀ᵐ ω ∂μ, |d k ω| ≤ B)
    {w : ℕ → ℝ} (hw : Summable (fun k ↦ w k ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ s : ℝ, Tendsto (fun n ↦ weightedNoiseSum (fun k _ ↦ w k) d n ω) atTop (𝓝 s) := by
  have hd_L2 (k : ℕ) : MemLp (d k) 2 μ :=
    MemLp.of_bound (μ := μ)
      (((hd_md.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable (μ := μ))
      B ((hd_bd k).mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω)
  have hvar (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω ∧
      μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω ≤ B ^ 2 := by
    have hnn := condExp_nonneg (m := ℱ k) (μ := μ) (ae_of_all μ fun ω' ↦ sq_nonneg ‖d k ω'‖)
    have hle := condExp_mono (m := ℱ k) ((hd_L2 k).integrable_sq) (integrable_const (B ^ 2))
      ((hd_bd k).mono fun ω' hω' ↦ sq_le_sq' (abs_le.mp hω').1 (abs_le.mp hω').2)
    rw [condExp_const (ℱ.le k)] at hle
    simp_rw [Real.norm_eq_abs, sq_abs] at hnn ⊢
    filter_upwards [hnn, hle] with ω h1 h2; exact ⟨h1, h2⟩
  filter_upwards [hd_md.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2 w,
    ae_all_iff.mpr hvar] with ω hconv hωv
  refine hconv (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (hωv k).1)
    (fun k ↦ mul_le_mul_of_nonneg_left (hωv k).2 (sq_nonneg _)) ?_)
  simpa [mul_comm] using hw.mul_left (B ^ 2)

private lemma abs_tele_le_local {g : ℕ → ℝ} {α : ℕ → ℝ} {L : ℝ}
    (hstep : ∀ j, |g (j + 1) - g j| ≤ L * α j) (k₀ t : ℕ) :
    |g (k₀ + t) - g k₀| ≤ L * ∑ j ∈ Finset.Ico k₀ (k₀ + t), α j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k₀ t), mul_add]
    exact (abs_sub_le _ (g (k₀ + t)) _).trans
      ((add_le_add (hstep (k₀ + t)) ih).trans_eq (add_comm _ _))

lemma abs_condExp_tamed_markov_step_le {Ω S A : Type*} {d : ℕ}
    {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (hν : IsProbDist ν)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    {M_e : ℝ} (hMe : ∀ θ x u, ‖elig θ x u‖ ≤ M_e)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → S} {U : ℕ → Ω → A}
    (hproc : IsTamedQLearningProcess P c γ ψ ν ε κ elig α ℱ μ θ X U) (k s : ℕ) :
    let Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
    let C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
    let C_step := (C_max + (|γ| + 1) * Mψ) * M_e
    let C_pol := 2 + 8 * |κ| * Mψ
    ∀ (F : EuclideanSpace ℝ (Fin d) → S × A → ℝ) (B_F : ℝ),
      0 ≤ B_F → (∀ z, Continuous fun θ' ↦ F θ' z) → (∀ θ' z, |F θ' z| ≤ B_F) →
      ∀ᵐ ω ∂μ,
        |μ[fun ω' ↦ F (θ k ω') (X (k + s) ω', U (k + s) ω') | ℱ k] ω -
          ((tamedJointMatrix P ψ ν ε κ (θ k ω) ^ s) *ᵥ F (θ k ω)) (X k ω, U k ω)| ≤
          (s : ℝ) * (Fintype.card A : ℝ) * B_F * C_pol * C_step *
            ∑ j ∈ Finset.Ico k (k + s), α j := by
  intro Mψ C_max C_step C_pol F B_F hBF hF_cont hF_bd
  induction s generalizing F with
  | zero =>
    have hm := stronglyMeasurable_pair_comp (hproc.theta_adapted k) (hproc.state_adapted k)
      (hproc.action_adapted k) hF_cont
    have hint := integrable_of_sm_bound (ℱ.le k) hm B_F (ae_of_all μ fun _ ↦ hF_bd _ _)
    filter_upwards [(condExp_of_stronglyMeasurable (ℱ.le k) hm hint).eventuallyEq] with ω hω
    simp [hω]
  | succ s ih =>
    have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
    have hC : 0 ≤ C_max := le_trans (abs_nonneg _)
      (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (Classical.arbitrary (S × A))))
    have hCstep : 0 ≤ C_step := mul_nonneg (add_nonneg hC (mul_nonneg (by positivity) hMψ))
      (le_trans (norm_nonneg _) (hMe 0 (Classical.arbitrary S) (Classical.arbitrary A)))
    have hCpol : 0 ≤ C_pol := by positivity
    let F₁ : EuclideanSpace ℝ (Fin d) → S × A → ℝ :=
      fun θ' ↦ (tamedJointMatrix P ψ ν ε κ θ') *ᵥ F θ'
    have hF₁_cont : ∀ z, Continuous fun θ' ↦ F₁ θ' z := fun z ↦ by
      simp only [F₁, Matrix.mulVec, dotProduct, tamedJointMatrix_apply]
      exact continuous_finsetSum _ fun z' _ ↦
        (continuous_const.mul ((continuous_tamedGibbsPolicy ψ ν ε κ).matrix_elem z'.1 z'.2)).mul
          (hF_cont z')
    have hF₁_bd : ∀ θ' z, |F₁ θ' z| ≤ B_F := fun θ' z ↦ by
      have hT := isStochasticMatrix_jointTransitionMatrix hP
        (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀ hε₁ κ θ')
      exact abs_sum_prob_mul_le (hT.nonneg z) (hT.row_sum z) (F θ') (hF_bd θ')
    have hih := ih F₁ hF₁_cont hF₁_bd
    have hk_le : k ≤ k + s := Nat.le_add_right k s
    have hmeas_ks : StronglyMeasurable[ℱ (k + s)] (θ k) :=
      (hproc.theta_adapted k).mono (ℱ.mono hk_le)
    have hF₁_int_ks := integrable_of_sm_bound (ℱ.le (k + s))
      (stronglyMeasurable_pair_comp hmeas_ks (hproc.state_adapted (k + s))
        (hproc.action_adapted (k + s)) hF₁_cont) B_F (ae_of_all μ fun _ ↦ hF₁_bd _ _)
    have hF_expand : (fun ω ↦ F (θ k ω) (X (k + s + 1) ω, U (k + s + 1) ω)) =
        fun ω ↦ ∑ z' : S × A,
          Set.indicator {ω' | X (k + s + 1) ω' = z'.1 ∧ U (k + s + 1) ω' = z'.2}
            (fun ω' ↦ F (θ k ω') z') ω := by
      ext ω; exact (sum_indicator_pair_apply (X (k + s + 1)) (U (k + s + 1))
        (fun z' ω' ↦ F (θ k ω') z') ω).symm
    have hcond_ks := condExp_sum_indicator_next_pair hproc (n := k + s)
      (f := fun z' ω ↦ F (θ k ω) z')
      (fun z' ↦ (hF_cont z').comp_stronglyMeasurable hmeas_ks) (fun z' ω ↦ hF_bd _ _)
    rw [← hF_expand] at hcond_ks
    have hpol_near {q θ₀ : EuclideanSpace ℝ (Fin d)} {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
        (hq : ‖q - θ₀‖ ≤ C_step * α₀ * radialScale θ₀) (x' : S) (u' : A) :
        |tamedGibbsPolicy ψ ν ε κ q x' u' - tamedGibbsPolicy ψ ν ε κ θ₀ x' u'| ≤
          C_pol * C_step * α₀ := by
      have hsup_le : 2 + 8 * |κ| *
          (Finset.univ.sup' Finset.univ_nonempty fun u'' : A ↦ ‖ψ (x', u'')‖) ≤ C_pol := by
        have hle : (Finset.univ.sup' Finset.univ_nonempty fun u'' : A ↦ ‖ψ (x', u'')‖) ≤ Mψ :=
          Finset.sup'_le _ _ fun u'' _ ↦ Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x', u''))
        simp only [C_pol]; nlinarith [abs_nonneg κ]
      have hden : radialScale θ₀ ≤ 1 + max ‖q‖ ‖θ₀‖ :=
        (radialScale_le_one_add_norm θ₀).trans (by linarith [le_max_right ‖q‖ ‖θ₀‖])
      calc |tamedGibbsPolicy ψ ν ε κ q x' u' - tamedGibbsPolicy ψ ν ε κ θ₀ x' u'|
          ≤ C_pol * ‖q - θ₀‖ / radialScale θ₀ :=
            (abs_tamedGibbsPolicy_sub_le ψ ν hε₀ hε₁ κ q θ₀ x' u').trans
              (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hsup_le (norm_nonneg _))
                (radialScale_pos _) hden)
        _ ≤ (C_pol * C_step * α₀ * radialScale θ₀) / radialScale θ₀ :=
            div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hq hCpol).trans_eq (by ring))
              (radialScale_pos _).le
        _ = C_pol * C_step * α₀ := mul_div_cancel_right₀ _ (radialScale_pos θ₀).ne'
    have hpol_q (ω : Ω) (x' : S) (u' : A) :
        |tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig (α (k + s))
            (θ (k + s) ω) (X (k + s) ω) (U (k + s) ω) x') x' u' -
          tamedGibbsPolicy ψ ν ε κ (θ k ω) x' u'| ≤
          C_pol * C_step * ∑ j ∈ Finset.Ico k (k + s + 1), α j := by
      have hq1 := hpol_near (hα (k + s))
        (norm_qLearningStep_sub_le c γ ψ elig hMe (hα (k + s)) (θ (k + s) ω)
          (X (k + s) ω) (U (k + s) ω) x') x' u'
      have htele := abs_tele_le_local (g := fun j ↦ tamedGibbsPolicy ψ ν ε κ (θ j ω) x' u')
        (L := C_pol * C_step) (fun j ↦ hpol_near (hα j) (by
          rw [hproc.recursion j ω]
          exact norm_qLearningStep_sub_le c γ ψ elig hMe (hα j) (θ j ω)
            (X j ω) (U j ω) (X (j + 1) ω)) x' u') k s
      rw [Finset.sum_Ico_succ_top (Nat.le_add_right k s), mul_add]
      exact (abs_sub_le _ (tamedGibbsPolicy ψ ν ε κ (θ (k + s) ω) x' u') _).trans
        ((add_le_add hq1 htele).trans_eq (add_comm _ _))
    have hstep_ae : ∀ᵐ ω ∂μ,
        |μ[fun ω' ↦ F (θ k ω') (X (k + s + 1) ω', U (k + s + 1) ω') | ℱ (k + s)] ω -
          F₁ (θ k ω) (X (k + s) ω, U (k + s) ω)| ≤
          (Fintype.card A : ℝ) * B_F * C_pol * C_step *
            ∑ j ∈ Finset.Ico k (k + s + 1), α j := by
      filter_upwards [hcond_ks] with ω hω; rw [hω]
      set x0 := X (k + s) ω; set u0 := U (k + s) ω
      have hF1_eq : F₁ (θ k ω) (x0, u0) = ∑ z' : S × A, F (θ k ω) z' *
          (P x0 u0 z'.1 * tamedGibbsPolicy ψ ν ε κ (θ k ω) z'.1 z'.2) := by
        simp only [F₁, Matrix.mulVec, dotProduct, tamedJointMatrix_apply]
        exact Finset.sum_congr rfl fun z' _ ↦ by ring
      rw [hF1_eq, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      simp_rw [show ∀ x' : S, ∑ u' : A,
          (F (θ k ω) (x', u') * (P x0 u0 x' * tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig
              (α (k + s)) (θ (k + s) ω) x0 u0 x') x' u') -
            F (θ k ω) (x', u') * (P x0 u0 x' * tamedGibbsPolicy ψ ν ε κ (θ k ω) x' u')) =
          P x0 u0 x' * ∑ u' : A, F (θ k ω) (x', u') *
            (tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig
              (α (k + s)) (θ (k + s) ω) x0 u0 x') x' u' -
              tamedGibbsPolicy ψ ν ε κ (θ k ω) x' u') from fun x' ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u' _ ↦ by ring]
      refine abs_sum_prob_mul_le (hP.nonneg x0 u0) (hP.sum_eq_one x0 u0) _ fun x' ↦ ?_
      calc |∑ u' : A, F (θ k ω) (x', u') * _|
          ≤ ∑ u' : A, |F (θ k ω) (x', u') * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u' : A, B_F * (C_pol * C_step * ∑ j ∈ Finset.Ico k (k + s + 1), α j) :=
            Finset.sum_le_sum fun u' _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hF_bd _ _) (hpol_q ω x' u') (abs_nonneg _) hBF
        _ = (Fintype.card A : ℝ) * B_F * C_pol * C_step *
              ∑ j ∈ Finset.Ico k (k + s + 1), α j := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hcond_step := abs_condExp_sub_le_of_ae_abs_le (ℱ.le k) integrable_condExp
      hF₁_int_ks hstep_ae
    have hsum_mono : ∑ j ∈ Finset.Ico k (k + s), α j ≤ ∑ j ∈ Finset.Ico k (k + s + 1), α j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ (k + s)))
        fun j _ _ ↦ hα j
    filter_upwards [hih, hcond_step, ℱ.condExp_condExp
      (fun ω' ↦ F (θ k ω') (X (k + s + 1) ω', U (k + s + 1) ω')) hk_le] with ω h1 h2 htow
    rw [htow] at h2
    rw [show k + (s + 1) = k + s + 1 from (add_assoc k s 1).symm, pow_succ,
      ← Matrix.mulVec_mulVec]
    calc |μ[fun ω' ↦ F (θ k ω') (X (k + s + 1) ω', U (k + s + 1) ω') | ℱ k] ω -
            ((tamedJointMatrix P ψ ν ε κ (θ k ω) ^ s) *ᵥ F₁ (θ k ω)) (X k ω, U k ω)|
        ≤ |μ[fun ω' ↦ F (θ k ω') (X (k + s + 1) ω', U (k + s + 1) ω') | ℱ k] ω -
              μ[fun ω' ↦ F₁ (θ k ω') (X (k + s) ω', U (k + s) ω') | ℱ k] ω| +
            |μ[fun ω' ↦ F₁ (θ k ω') (X (k + s) ω', U (k + s) ω') | ℱ k] ω -
              ((tamedJointMatrix P ψ ν ε κ (θ k ω) ^ s) *ᵥ F₁ (θ k ω)) (X k ω, U k ω)| :=
          abs_sub_le _ _ _
      _ ≤ (Fintype.card A : ℝ) * B_F * C_pol * C_step * ∑ j ∈ Finset.Ico k (k + s + 1), α j +
            (s : ℝ) * (Fintype.card A : ℝ) * B_F * C_pol * C_step *
              ∑ j ∈ Finset.Ico k (k + s + 1), α j :=
          add_le_add h2 (h1.trans (mul_le_mul_of_nonneg_left hsum_mono (by positivity)))
      _ = ((s + 1 : ℕ) : ℝ) * (Fintype.card A : ℝ) * B_F * C_pol * C_step *
            ∑ j ∈ Finset.Ico k (k + s + 1), α j := by push_cast; ring

end MarkovAndMartingale

end Papers.arxiv_2602_06146
