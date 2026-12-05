module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Alp Biyikoglu, R. Srikant,
   "Non-Ergodic Markovian Mirror Descent with Unbounded Noise", arXiv:2610.34433,
   https://arxiv.org/abs/2610.34433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34433.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.MarkovChain.MarkovProperty

/-! # Convergence Analysis of Non-Ergodic Markovian Mirror Descent

Section 4 under standard Lean axioms: Bregman progress/telescoping (`mmdIterates_step_*`,
`bregmanDivergence_succ_sub_le`, `sum_weighted_subopt_le`, `telescoping_expectation_bound`),
Poisson decomposition/MDS (`poisson_noise_decomp`, `condExp_poissonMDS_eq_zero`,
`integral_poissonMDS_eq_zero`, `integral_poissonPartIII_eq_zero`, `integral_poissonPartI_le`,
`integral_poissonPartII_le`), Theorem 4.1 (`mmd_convergence_expectation`), and Corollary 4.2.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped InnerProductSpace Gradient BigOperators ENNReal Topology

namespace Papers.arxiv_2610_34433

section

variable {n : ℕ} {X : Type*} [MeasurableSpace X]
  {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → X → ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {g V : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)} {κ : Kernel X X} {π : Measure X}
  {μ R RStar M : ℝ} {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
  {A₁ A₂ B₁ B₂ C₁ C₂ C₃ C₄ : X → ℝ} {x₀ : X} {ε : ℕ → ℝ}

/-- One-step primal-norm displacement bound `p (θ_{t+1} - θ_t) ≤ (ε_t / μ) * A₁ (ω_t)`. -/
theorem mmdIterates_step_primal_norm_le
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂) (hε : ∀ t, 0 < ε t) (ω : ℕ → X)
    (t : ℕ) :
    p (mmdIterates Θ g h ε θ₀ ω (t + 1) - mmdIterates Θ g h ε θ₀ ω t) ≤ (ε t / μ) * A₁ (ω t) := by
  have hm := hr.mmdIterates_mem_θTilde hε ω t; rw [mmdIterates_succ]
  exact (hr.p_mmdStep_sub_le hm (ω t) (hε t)).trans
    (mul_le_mul_of_nonneg_left (hsub.dualNorm_le hm (ω t)) (div_nonneg (hε t).le hr.pos_μ.le))

/-- One-step Bregman divergence progress inequality along the trajectory. -/
theorem bregmanDivergence_succ_sub_le
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂) (hε : ∀ t, 0 < ε t) (ω : ℕ → X)
    (t : ℕ) :
    bregmanDivergence h θStar (mmdIterates Θ g h ε θ₀ ω (t + 1)) -
        bregmanDivergence h θStar (mmdIterates Θ g h ε θ₀ ω t) ≤
      ε t * (stationaryObj π f θStar - stationaryObj π f (mmdIterates Θ g h ε θ₀ ω t)) +
        ε t * ⟪g (mmdIterates Θ g h ε θ₀ ω t) (ω t) - stationarySubgrad π g
          (mmdIterates Θ g h ε θ₀ ω t), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ +
        ((ε t) ^ 2 / (2 * μ)) * A₁ (ω t) ^ 2 := by
  set θt := mmdIterates Θ g h ε θ₀ ω t; set θ1 := mmdIterates Θ g h ε θ₀ ω (t + 1)
  have hθt := hr.mmdIterates_mem_θTilde hε ω t; have hθ1 := hr.mmdIterates_mem_θTilde hε ω (t + 1)
  have hfo : 0 ≤ ⟪g θt (ω t) - (1 / ε t) • ∇ h θt + (1 / ε t) • ∇ h θ1, θStar - θ1⟫_ℝ := by
    simpa only [θ1, mmdIterates_succ] using hr.first_order_optimality hθt (ω t) (hε t) hr.θStar_mem
  have hfo_s := mul_nonneg (hε t).le hfo
  rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, mul_add,
    mul_sub, ← mul_assoc, ← mul_assoc, mul_one_div_cancel (hε t).ne', one_mul, one_mul] at hfo_s
  have hsp : ⟪g θt (ω t), θStar - θ1⟫_ℝ = ⟪stationarySubgrad π g θt, θStar - θt⟫_ℝ +
      ⟪g θt (ω t) - stationarySubgrad π g θt, θStar - θt⟫_ℝ + ⟪g θt (ω t), θt - θ1⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel, ← inner_add_right]; congr 1; abel
  have hin : ⟪∇ h θt, θStar - θt⟫_ℝ - ⟪∇ h θt, θStar - θ1⟫_ℝ = ⟪∇ h θt, θ1 - θt⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  let dn := dualNorm p (g θt (ω t)); let dp := p (θ1 - θt)
  have hdual : ⟪g θt (ω t), θt - θ1⟫_ℝ ≤ dn * dp :=
    (inner_le_dualNorm_mul hr.norm_p _ _).trans_eq (by rw [← neg_sub θ1 θt, map_neg_eq_map])
  have hyoung : ε t * (dn * dp) ≤ ((ε t) ^ 2 / (2 * μ)) * dn ^ 2 + (μ / 2) * dp ^ 2 :=
    le_of_mul_le_mul_left ((show (2 * μ) * (ε t * (dn * dp)) ≤ (ε t * dn) ^ 2 + (μ * dp) ^ 2 by
      linarith [sq_nonneg (ε t * dn - μ * dp)]).trans_eq (by field_simp [hr.pos_μ.ne']))
      (by linarith [hr.pos_μ])
  have hdn : dn ^ 2 ≤ A₁ (ω t) ^ 2 := by
    have := hsub.dualNorm_le hθt (ω t); have := dualNorm_nonneg p (g θt (ω t)); nlinarith
  have hbg := hr.bregmanDivergence_ge (hr.θTilde_subset hθ1) hθt
  rw [Optimization.bregmanDivergence_eq_of_hasGradientAt h (hr.diffAt_h hθt).hasGradientAt] at hbg
  rw [Optimization.bregmanDivergence_eq_of_hasGradientAt h (hr.diffAt_h hθ1).hasGradientAt,
    Optimization.bregmanDivergence_eq_of_hasGradientAt h (hr.diffAt_h hθt).hasGradientAt]
  rw [hsp, mul_add, mul_add] at hfo_s
  linarith [mul_le_mul_of_nonneg_left hdn (div_nonneg (sq_nonneg (ε t))
    (by linarith [hr.pos_μ] : 0 ≤ 2 * μ)), mul_le_mul_of_nonneg_left
    (hr.stationaryObj_sub_ge hθt hr.θStar_mem) (hε t).le, mul_le_mul_of_nonneg_left hdual (hε t).le]

/-- Pathwise telescoping upper bound on the weighted sum of suboptimality gaps. -/
theorem sum_weighted_subopt_le
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂) (hε : ∀ t, 0 < ε t) (ω : ℕ → X)
    (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ε t * (stationaryObj π f (mmdIterates Θ g h ε θ₀ ω t) -
        stationaryObj π f θStar) ≤
      M + (1 / (2 * μ)) * ∑ t ∈ Finset.range (T + 1), (ε t) ^ 2 * A₁ (ω t) ^ 2 +
        ∑ t ∈ Finset.range (T + 1), ε t * ⟪g (mmdIterates Θ g h ε θ₀ ω t) (ω t) -
          stationarySubgrad π g (mmdIterates Θ g h ε θ₀ ω t),
          θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ := by
  set θ := mmdIterates Θ g h ε θ₀ ω
  have hsum : ∑ t ∈ Finset.range (T + 1), ε t * (stationaryObj π f (θ t) -
      stationaryObj π f θStar) ≤ ∑ t ∈ Finset.range (T + 1), ((bregmanDivergence h θStar (θ t) -
      bregmanDivergence h θStar (θ (t + 1))) + (1 / (2 * μ)) * ((ε t) ^ 2 * A₁ (ω t) ^ 2) +
      ε t * ⟪g (θ t) (ω t) - stationarySubgrad π g (θ t), θStar - θ t⟫_ℝ) :=
    Finset.sum_le_sum fun t _ ↦ by
      have := bregmanDivergence_succ_sub_le hr hsub hε ω t
      linarith [show ((ε t) ^ 2 / (2 * μ)) * A₁ (ω t) ^ 2 =
        (1 / (2 * μ)) * ((ε t) ^ 2 * A₁ (ω t) ^ 2) by ring]
  have htel : ∑ t ∈ Finset.range (T + 1), (bregmanDivergence h θStar (θ t) - bregmanDivergence h
      θStar (θ (t + 1))) = bregmanDivergence h θStar θ₀ - bregmanDivergence h θStar (θ (T + 1)) :=
    by
      simpa only [θ, mmdIterates_zero] using
        Finset.sum_range_sub' (fun t ↦ bregmanDivergence h θStar (θ t)) (T + 1)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htel] at hsum
  linarith [hr.bregman_θ₀_le hr.θStar_mem,
    hr.bregmanDivergence_nonneg hr.θStar_mem (hr.mmdIterates_mem_θTilde hε ω (T + 1))]

/-- Pathwise Poisson decomposition `(a) = (i) + (ii) + (iii)` of the subgradient error sum. -/
theorem poisson_noise_decomp
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂) (hε : ∀ t, 0 < ε t) (ω : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ε t * ⟪g (mmdIterates Θ g h ε θ₀ ω t) (ω t) -
        stationarySubgrad π g (mmdIterates Θ g h ε θ₀ ω t),
        θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ =
      ∑ t ∈ Finset.range (T + 1), ε t * ⟪V (mmdIterates Θ g h ε θ₀ ω t) (ω t) - V (mmdIterates Θ
          g h ε θ₀ ω (t + 1)) (ω (t + 1)), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ +
        ∑ t ∈ Finset.range (T + 1), ε t * ⟪V (mmdIterates Θ g h ε θ₀ ω (t + 1)) (ω (t + 1)) - V
          (mmdIterates Θ g h ε θ₀ ω t) (ω (t + 1)), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ +
        ∑ t ∈ Finset.range (T + 1), ε t * ⟪V (mmdIterates Θ g h ε θ₀ ω t) (ω (t + 1)) - ∫ y, V
          (mmdIterates Θ g h ε θ₀ ω t) y ∂(κ (ω t)), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [hp.poisson_eq (hr.mmdIterates_mem_θTilde hε ω t)]
  set θt := mmdIterates Θ g h ε θ₀ ω t; set θ1 := mmdIterates Θ g h ε θ₀ ω (t + 1)
  rw [show V θt (ω t) - ∫ y, V θt y ∂(κ (ω t)) = (V θt (ω t) - V θ1 (ω (t + 1))) +
    (V θ1 (ω (t + 1)) - V θt (ω (t + 1))) + (V θt (ω (t + 1)) - ∫ y, V θt y ∂(κ (ω t))) by abel,
    inner_add_left, inner_add_left]; ring

/-- Integrability and `𝔼[M_{t+1} | ℱ_t] = 0` a.s. under `markovChainLaw (Measure.dirac x₀) κ`. -/
theorem condExp_poissonMDS_eq_zero [IsMarkovKernel κ]
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t) (t : ℕ) :
    Integrable (fun ω ↦ ⟪V (mmdIterates Θ g h ε θ₀ ω t) (ω (t + 1)) - ∫ y, V (mmdIterates Θ g h ε
        θ₀ ω t) y ∂(κ (ω t)), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ)
        (markovChainLaw (Measure.dirac x₀) κ) ∧
      (markovChainLaw (Measure.dirac x₀) κ)[fun ω ↦ ⟪V (mmdIterates Θ g h ε θ₀ ω t) (ω (t + 1)) -
        ∫ y, V (mmdIterates Θ g h ε θ₀ ω t) y ∂(κ (ω t)), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ |
          Filtration.piLE t] =ᵐ[markovChainLaw (Measure.dirac x₀) κ] 0 := by
  set P := markovChainLaw (Measure.dirac x₀) κ; set θ := mmdIterates Θ g h ε θ₀
  let pref (ω : ℕ → X) (i : Fin (t + 1)) := ω i.1; let π_shift ω := (pref ω, (shift X)^[t] ω)
  let K_chain := κ.markovChainKernel.comap (fun w : Fin (t + 1) → X ↦ w (Fin.last t))
    (measurable_pi_apply _)
  have hπ_meas : Measurable π_shift :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_shift_iterate t)
  have hjoint := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd (Measure.dirac x₀) κ t
  obtain ⟨φ, hφ_meas, hφ_mem, hφ_eq⟩ := hr.exists_prefix_eq_mmdIterates hε t
  let F : (Fin (t + 1) → X) × (ℕ → X) → EuclideanSpace ℝ (Fin n) := fun q ↦ V (φ q.1) (q.2 1)
  have hF_meas : Measurable F := hp.measurable_V.comp
    ((hφ_meas.comp measurable_fst).prodMk ((measurable_pi_apply 1).comp measurable_snd))
  obtain ⟨c, hc, _, _, hdn⟩ := exists_dualNorm_bounds hr.norm_p
  have hF_int : Integrable F (P.map pref ⊗ₘ K_chain) := by
    rw [← hjoint, integrable_map_measure hF_meas.aestronglyMeasurable hπ_meas.aemeasurable]
    refine ((hcm.integrable_B₁ (t + 1)).const_mul c⁻¹).mono'
      (hF_meas.comp hπ_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    simp only [F, Function.comp_def, π_shift, pref, shift_iterate_apply, Nat.add_comm, ← hφ_eq ω]
    exact (le_inv_mul_iff₀ hc).mpr
      ((hdn _).1.trans (hp.dualNorm_le (hr.mmdIterates_mem_θTilde hε ω t) (ω (t + 1))))
  have hmap1 w : (K_chain w).map (fun η : ℕ → X ↦ η 1) = κ (w (Fin.last t)) := by
    simp only [K_chain, Kernel.comap_apply, Kernel.markovChainKernel_apply]
    rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _)]
  let m w := ∫ y, V (φ w) y ∂(κ (w (Fin.last t)))
  have hVm w : AEStronglyMeasurable (fun y ↦ V (φ w) y) (κ (w (Fin.last t))) :=
    (hp.measurable_V.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hm_eq w : (∫ η : ℕ → X, V (φ w) (η 1) ∂(K_chain w)) = m w := by
    rw [← integral_map (measurable_pi_apply 1).aemeasurable (hmap1 w ▸ hVm w), hmap1 w]
  have hκ_meas : StronglyMeasurable m := by
    have hV_sm : StronglyMeasurable (Function.uncurry fun w y ↦ V (φ w) y) :=
      (hp.measurable_V.comp (hφ_meas.prodMap measurable_id)).stronglyMeasurable
    simpa only [m, Kernel.comap_apply] using hV_sm.integral_kernel_prod_right
      (κ := κ.comap (fun w : Fin (t + 1) → X ↦ w (Fin.last t)) (measurable_pi_apply _))
  have hm_prod_int : Integrable (fun q : (Fin (t + 1) → X) × (ℕ → X) ↦ m q.1)
      (P.map pref ⊗ₘ K_chain) := (Measure.integrable_compProd_iff (f := fun q ↦ m q.1)
    (hκ_meas.comp_measurable measurable_fst).aestronglyMeasurable).mpr ⟨.of_forall fun w ↦
    integrable_const (m w), by simpa [integral_const] using (((Measure.integrable_compProd_iff
    hF_int.1).mp hF_int).2.mono' hκ_meas.aestronglyMeasurable (.of_forall fun w ↦ hm_eq w ▸
    norm_integral_le_integral_norm _)).norm⟩
  let H : (Fin (t + 1) → X) × (ℕ → X) → ℝ := fun q ↦ ⟪F q - m q.1, θStar - φ q.1⟫_ℝ
  have hH_int : Integrable H (P.map pref ⊗ₘ K_chain) := ((hF_int.sub hm_prod_int).norm.const_mul
    (c⁻¹ * RStar)).mono' ((hF_int.sub hm_prod_int).aestronglyMeasurable.inner
    (measurable_const.sub (hφ_meas.comp measurable_fst)).aestronglyMeasurable) (.of_forall
    fun q ↦ ((Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hc).mpr ((hdn _).1.trans (hr.diam_dual
    (hr.θTilde_subset (hφ_mem q.1)) hr.θStar_mem))) (norm_nonneg _)).trans_eq (mul_comm _ _)))
  have hM_eq : (fun ω ↦ H (π_shift ω)) = fun ω ↦ ⟪V (θ ω t) (ω (t + 1)) -
      ∫ y, V (θ ω t) y ∂(κ (ω t)), θStar - θ ω t⟫_ℝ := funext fun ω ↦ by
    simp only [H, F, m, π_shift, pref, shift_iterate_apply, Fin.last, Nat.add_comm, θ, ← hφ_eq ω]
  have hM_int : Integrable (fun ω ↦ ⟪V (θ ω t) (ω (t + 1)) -
      ∫ y, V (θ ω t) y ∂(κ (ω t)), θStar - θ ω t⟫_ℝ) P := by
    rw [← hM_eq]; exact (integrable_map_measure (hjoint.symm ▸ hH_int).1 hπ_meas.aemeasurable).mp
      (hjoint.symm ▸ hH_int)
  refine ⟨hM_int, (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.le _ t) hM_int
    (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn) ?_ aestronglyMeasurable_zero).symm⟩
  rw [Filtration.piLE_eq_comap_prefix]; rintro - ⟨A, hA, rfl⟩ -
  have hinner_zero w : ∫ η : ℕ → X, H (w, η) ∂(K_chain w) = 0 := by
    have hV_c : Integrable (fun η : ℕ → X ↦ V (φ w) (η 1)) (K_chain w) :=
      (integrable_map_measure (hmap1 w ▸ hVm w) (measurable_pi_apply 1).aemeasurable).mp
        (hmap1 w ▸ hp.integrable_step (hφ_mem w) _)
    have hs : Integrable (fun η : ℕ → X ↦ V (φ w) (η 1) - m w) (K_chain w) :=
      hV_c.sub (integrable_const _)
    change ∫ η : ℕ → X, ⟪V (φ w) (η 1) - m w, θStar - φ w⟫_ℝ ∂(K_chain w) = 0
    rw [integral_inner_left hs (θStar - φ w), integral_sub hV_c (integrable_const _),
      integral_const, show (K_chain w).real Set.univ = 1 by simp, one_smul, hm_eq w, sub_self,
      inner_zero_left]
  rw [show ∫ ω in pref ⁻¹' A, (0 : (ℕ → X) → ℝ) ω ∂P = 0 by simp,
    show pref ⁻¹' A = π_shift ⁻¹' (A ×ˢ Set.univ) by ext ω; simp [π_shift, pref],
    MeasureTheory.integral_congr_ae (ae_restrict_of_ae (.of_forall fun ω ↦ congrFun hM_eq.symm ω)),
    ← setIntegral_map (hA.prod .univ) (hjoint ▸ hH_int.1) hπ_meas.aemeasurable, hjoint,
    Measure.setIntegral_compProd hA .univ hH_int.integrableOn]; simp [hinner_zero]

/-- Vanishing expectation `𝔼[M_{t+1}] = 0` of each Poisson martingale-difference increment. -/
theorem integral_poissonMDS_eq_zero [IsMarkovKernel κ]
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t) (t : ℕ) :
    ∫ ω, ⟪V (mmdIterates Θ g h ε θ₀ ω t) (ω (t + 1)) - ∫ y, V (mmdIterates Θ g h ε θ₀ ω t) y
        ∂(κ (ω t)), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ ∂(markovChainLaw (Measure.dirac x₀) κ) =
      0 := by
  have hle := Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ X)) t
  rw [← integral_condExp hle, integral_congr_ae (condExp_poissonMDS_eq_zero hr hp hcm hε t).2]; simp

/-- Vanishing expectation `𝔼[(iii)] = 0` of the Poisson martingale-difference sum. -/
theorem integral_poissonPartIII_eq_zero [IsMarkovKernel κ]
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range (T + 1), ε t * ⟪V (mmdIterates Θ g h ε θ₀ ω t) (ω (t + 1)) - ∫ y, V
        (mmdIterates Θ g h ε θ₀ ω t) y ∂(κ (ω t)), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ
      ∂(markovChainLaw (Measure.dirac x₀) κ) = 0 := by
  rw [integral_finsetSum _ fun t _ ↦ (condExp_poissonMDS_eq_zero hr hp hcm hε t).1.const_mul (ε t)]
  exact Finset.sum_eq_zero fun t _ ↦ by
    rw [integral_const_mul, integral_poissonMDS_eq_zero hr hp hcm hε t, mul_zero]

private theorem integrable_inner_V_sub [IsMarkovKernel κ]
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t)
    (s₁ u₁ s₂ u₂ t : ℕ) :
    Integrable (fun ω ↦ ε t * ⟪V (mmdIterates Θ g h ε θ₀ ω s₁) (ω u₁) - V (mmdIterates Θ g h ε θ₀
        ω s₂) (ω u₂), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ)
      (markovChainLaw (Measure.dirac x₀) κ) := by
  have hV s u : Integrable (fun ω ↦ ⟪V (mmdIterates Θ g h ε θ₀ ω s) (ω u),
      θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ) (markovChainLaw (Measure.dirac x₀) κ) :=
    ((hcm.integrable_B₁ u).const_mul R).mono' ((hp.measurable_V.comp ((hr.measurable_mmdIterates
      hε s).prodMk (measurable_pi_apply u))).aestronglyMeasurable.inner ((measurable_const
      (a := θStar)).sub (hr.measurable_mmdIterates hε t)).aestronglyMeasurable) (.of_forall fun ω ↦
      (Real.norm_eq_abs _).trans_le ((abs_inner_le_dualNorm_mul hr.norm_p _ _).trans ((mul_le_mul
      (hp.dualNorm_le (hr.mmdIterates_mem_θTilde hε ω s) (ω u)) (hr.diam_primal
      (hr.mmdIterates_mem_Θ hε ω t) hr.θStar_mem) (apply_nonneg p _) (hp.nonneg_B₁ (ω u))).trans_eq
      (mul_comm _ _))))
  convert ((hV s₁ u₁).sub (hV s₂ u₂)).const_mul (ε t) using 1; ext ω; simp [inner_sub_left]

private theorem integrable_poissonNoise [IsMarkovKernel κ]
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t) (T : ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range (T + 1), ε t * ⟪g (mmdIterates Θ g h ε θ₀ ω t) (ω t) -
        stationarySubgrad π g (mmdIterates Θ g h ε θ₀ ω t), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ)
      (markovChainLaw (Measure.dirac x₀) κ) := by
  convert ((integrable_finsetSum (Finset.range (T + 1)) fun t _ ↦ integrable_inner_V_sub hr hp hcm
    hε t t (t + 1) (t + 1) t).add (integrable_finsetSum (Finset.range (T + 1)) fun t _ ↦
    integrable_inner_V_sub hr hp hcm hε (t + 1) (t + 1) t (t + 1) t)).add (integrable_finsetSum
    (Finset.range (T + 1)) fun t _ ↦ (condExp_poissonMDS_eq_zero hr hp hcm hε t).1.const_mul (ε t))
    using 1; exact funext fun ω ↦ poisson_noise_decomp hr hp hε ω T

/-- Expectation bound on the boundary/drift term `(i)`. -/
theorem integral_poissonPartI_le [IsMarkovKernel κ]
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t)
    (hε_anti : Antitone ε) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range (T + 1), ε t * ⟪V (mmdIterates Θ g h ε θ₀ ω t) (ω t) - V (mmdIterates Θ
        g h ε θ₀ ω (t + 1)) (ω (t + 1)), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ
      ∂(markovChainLaw (Measure.dirac x₀) κ) ≤
      2 * C₁ x₀ * R * ε 0 + (C₃ x₀ / μ) * ∑ t ∈ Finset.range (T + 1), (ε t) ^ 2 := by
  set P := markovChainLaw (Measure.dirac x₀) κ
  let fB (ω : ℕ → X) := R * ε 0 * B₁ (ω 0) + R * ε T * B₁ (ω (T + 1))
  let gS s (ω : ℕ → X) :=
    ((ε s) ^ 2 / μ) * (A₁ (ω s) * B₁ (ω (s + 1))) + (R * (ε s - ε (s + 1))) * B₁ (ω (s + 1))
  have hfB_int : Integrable fB P :=
    ((hcm.integrable_B₁ 0).const_mul _).add ((hcm.integrable_B₁ (T + 1)).const_mul _)
  have hgS_int s : Integrable (gS s) P :=
    ((hcm.integrable_A₁_B₁ s).const_mul _).add ((hcm.integrable_B₁ (s + 1)).const_mul _)
  have hpath (ω : ℕ → X) : ∑ t ∈ Finset.range (T + 1), ε t * ⟪V (mmdIterates Θ g h ε θ₀ ω t)
      (ω t) - V (mmdIterates Θ g h ε θ₀ ω (t + 1)) (ω (t + 1)),
      θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ ≤ fB ω + ∑ s ∈ Finset.range T, gS s ω := by
    let θ := mmdIterates Θ g h ε θ₀ ω; let a t := V (θ t) (ω t); let b t := ε t • (θStar - θ t)
    have h1 : ∑ t ∈ Finset.range (T + 1), ε t * ⟪a t - a (t + 1), θStar - θ t⟫_ℝ = ∑ t ∈
        Finset.range (T + 1), ⟪a t, b t⟫_ℝ - ∑ t ∈ Finset.range (T + 1), ⟪a (t + 1), b t⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by
        rw [inner_sub_left, mul_sub, real_inner_smul_right, real_inner_smul_right]
    have h2 : ∑ s ∈ Finset.range T, ⟪a (s + 1), b (s + 1)⟫_ℝ - ∑ s ∈ Finset.range T,
        ⟪a (s + 1), b s⟫_ℝ = ∑ s ∈ Finset.range T, ⟪a (s + 1), b (s + 1) - b s⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (inner_sub_right _ _ _).symm
    have hbd s t : |⟪a s, b t⟫_ℝ| ≤ R * ε t * B₁ (ω s) := (abs_inner_le_dualNorm_mul hr.norm_p
      _ _).trans ((mul_le_mul (hp.dualNorm_le (hr.mmdIterates_mem_θTilde hε ω s) (ω s)) (by
      simpa only [b, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (hε t)] using
        mul_le_mul_of_nonneg_left (hr.diam_primal (hr.mmdIterates_mem_Θ hε ω t) hr.θStar_mem)
        (hε t).le) (apply_nonneg p _) (hp.nonneg_B₁ (ω s))).trans_eq (by ring))
    have hmid s (_ : s ∈ Finset.range T) : ⟪a (s + 1), b (s + 1) - b s⟫_ℝ ≤ gS s ω := by
      have ha := hε_anti (Nat.le_add_right s 1)
      have ht1 : ε (s + 1) * p (θ s - θ (s + 1)) ≤ (ε s) ^ 2 * A₁ (ω s) / μ := by
        rw [← neg_sub (θ (s + 1)) (θ s), map_neg_eq_map]
        exact ((mul_le_mul_of_nonneg_left (mmdIterates_step_primal_norm_le hr hsub hε ω s)
          (hε (s + 1)).le).trans (mul_le_mul_of_nonneg_right ha (mul_nonneg (div_nonneg
          (hε s).le hr.pos_μ.le) (hsub.nonneg_A₁ (ω s))))).trans_eq (by ring)
      have ht2 := mul_le_mul_of_nonneg_left (hr.diam_primal (hr.mmdIterates_mem_Θ hε ω s)
        hr.θStar_mem) (sub_nonneg.mpr ha)
      have htri := (show b (s + 1) - b s = ε (s + 1) • (θ s - θ (s + 1)) + (ε (s + 1) - ε s) •
        (θStar - θ s) by dsimp only [b]; module) ▸ map_add_le_add p _ _
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (hε (s + 1)), abs_of_nonpos (sub_nonpos.mpr ha), neg_sub] at htri
      exact (abs_le.mp (abs_inner_le_dualNorm_mul hr.norm_p _ _)).2.trans ((mul_le_mul
        (hp.dualNorm_le (hr.mmdIterates_mem_θTilde hε ω (s + 1)) (ω (s + 1)))
        (by linarith : p (b (s + 1) - b s) ≤ (ε s) ^ 2 * A₁ (ω s) / μ + R * (ε s - ε (s + 1)))
        (apply_nonneg p _) (hp.nonneg_B₁ (ω (s + 1)))).trans_eq (by dsimp only [gS]; ring))
    change ∑ t ∈ Finset.range (T + 1), ε t * ⟪a t - a (t + 1), θStar - θ t⟫_ℝ ≤
      fB ω + ∑ s ∈ Finset.range T, gS s ω
    dsimp only [fB]; linarith [Finset.sum_range_succ' (fun t ↦ ⟪a t, b t⟫_ℝ) T,
      Finset.sum_range_succ (fun t ↦ ⟪a (t + 1), b t⟫_ℝ) T, (abs_le.mp (hbd 0 0)).2,
      (abs_le.mp (hbd (T + 1) T)).1, Finset.sum_le_sum hmid]
  have hfB_le : ∫ ω, fB ω ∂P ≤ (R * ε 0) * C₁ x₀ + (R * ε T) * C₁ x₀ := by
    rw [integral_add ((hcm.integrable_B₁ 0).const_mul _) ((hcm.integrable_B₁ (T + 1)).const_mul _),
      integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcm.bound_B₁ 0) (mul_nonneg hr.pos_R.le
      (hε 0).le)) (mul_le_mul_of_nonneg_left (hcm.bound_B₁ (T + 1)) (mul_nonneg hr.pos_R.le
      (hε T).le))
  have hsum : ∫ ω, ∑ s ∈ Finset.range T, gS s ω ∂P ≤ ∑ s ∈ Finset.range T,
      (((ε s) ^ 2 / μ) * C₃ x₀ + (R * (ε s - ε (s + 1))) * C₁ x₀) := by
    rw [integral_finsetSum (μ := P) _ fun s _ ↦ hgS_int s]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [integral_add ((hcm.integrable_A₁_B₁ s).const_mul _)
      ((hcm.integrable_B₁ (s + 1)).const_mul _), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcm.bound_A₁_B₁ s) (div_nonneg (sq_nonneg _)
      hr.pos_μ.le)) (mul_le_mul_of_nonneg_left (hcm.bound_B₁ (s + 1)) (mul_nonneg hr.pos_R.le
      (sub_nonneg.mpr (hε_anti (Nat.le_add_right s 1)))))
  have hfS_le : ∫ ω, ∑ s ∈ Finset.range T, gS s ω ∂P ≤ (C₃ x₀ / μ) * ∑ s ∈ Finset.range T,
      (ε s) ^ 2 + ((R * ε 0) * C₁ x₀ - (R * ε T) * C₁ x₀) := hsum.trans_eq (by
    rw [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_range_sub' (fun s ↦ R * ε s * C₁ x₀)
      T]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hfS_int := integrable_finsetSum (Finset.range T) fun s _ ↦ hgS_int s
  have hint := (integral_mono (integrable_finsetSum (Finset.range (T + 1)) fun t _ ↦
    integrable_inner_V_sub hr hp hcm hε t t (t + 1) (t + 1) t) (hfB_int.add hfS_int)
    hpath).trans_eq (integral_add hfB_int hfS_int)
  linarith [mul_le_mul_of_nonneg_left (show ∑ s ∈ Finset.range T, (ε s) ^ 2 ≤ ∑ t ∈ Finset.range
    (T + 1), (ε t) ^ 2 by rw [Finset.sum_range_succ]; linarith [sq_nonneg (ε T)])
    (div_nonneg hcm.nonneg_C₃ hr.pos_μ.le), show 2 * ((R * ε 0) * C₁ x₀) = 2 * C₁ x₀ * R * ε 0 by
    ring]

/-- Expectation bound on the Poisson-solution Lipschitz term `(ii)`. -/
theorem integral_poissonPartII_le [IsMarkovKernel κ]
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range (T + 1), ε t * ⟪V (mmdIterates Θ g h ε θ₀ ω (t + 1)) (ω (t + 1)) -
        V (mmdIterates Θ g h ε θ₀ ω t) (ω (t + 1)), θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ
      ∂(markovChainLaw (Measure.dirac x₀) κ) ≤
      (RStar * C₄ x₀ / μ) * ∑ t ∈ Finset.range (T + 1), (ε t) ^ 2 := by
  set P := markovChainLaw (Measure.dirac x₀) κ; set θ := mmdIterates Θ g h ε θ₀
  refine (integral_mono (integrable_finsetSum (Finset.range (T + 1)) fun t _ ↦
      integrable_inner_V_sub hr hp hcm hε (t + 1) (t + 1) t (t + 1) t)
    (integrable_finsetSum (Finset.range (T + 1)) fun t _ ↦ (hcm.integrable_A₁_B₂ t).const_mul
      ((RStar / μ) * (ε t) ^ 2)) fun ω ↦ Finset.sum_le_sum fun t _ ↦ by
      have hθt := hr.mmdIterates_mem_θTilde hε ω t
      have hθ1 := hr.mmdIterates_mem_θTilde hε ω (t + 1)
      have hin : ⟪V (θ ω (t + 1)) (ω (t + 1)) - V (θ ω t) (ω (t + 1)),
          θStar - θ ω t⟫_ℝ ≤
          dualNorm p (θStar - θ ω t) *
            p (V (θ ω (t + 1)) (ω (t + 1)) - V (θ ω t) (ω (t + 1))) := by
        rw [real_inner_comm]
        exact inner_le_dualNorm_mul hr.norm_p _ _
      have hbd : dualNorm p (θStar - θ ω t) *
          p (V (θ ω (t + 1)) (ω (t + 1)) - V (θ ω t) (ω (t + 1))) ≤
          RStar * (B₂ (ω (t + 1)) * ((ε t / μ) * A₁ (ω t))) :=
        mul_le_mul (hr.diam_dual (hr.θTilde_subset hθt) hr.θStar_mem)
          ((hp.lipschitz_V hθt hθ1 (ω (t + 1))).trans
            (mul_le_mul_of_nonneg_left (mmdIterates_step_primal_norm_le hr hsub hε ω t)
              (hp.nonneg_B₂ (ω (t + 1))))) (apply_nonneg p _) hr.pos_RStar.le
      exact (mul_le_mul_of_nonneg_left (hin.trans hbd) (hε t).le).trans_eq (by ring)).trans ?_
  rw [integral_finsetSum (μ := P) (Finset.range (T + 1))
    (f := fun t ω ↦ ((RStar / μ) * (ε t) ^ 2) * (A₁ (ω t) * B₂ (ω (t + 1))))
    fun t _ ↦ (hcm.integrable_A₁_B₂ t).const_mul _, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ by rw [integral_const_mul]; exact
    (mul_le_mul_of_nonneg_left (hcm.bound_A₁_B₂ t) (mul_nonneg (div_nonneg hr.pos_RStar.le
      hr.pos_μ.le) (sq_nonneg _))).trans_eq (by ring)

private theorem jensen_ergodicAvgIterate_sub_le
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hε : ∀ t, 0 < ε t) (ω : ℕ → X) (T : ℕ) :
    stationaryObj π f (ergodicAvgIterate Θ g h ε θ₀ T ω) - stationaryObj π f θStar ≤
      (∑ t ∈ Finset.range (T + 1), ε t)⁻¹ * ∑ t ∈ Finset.range (T + 1),
        ε t * (stationaryObj π f (mmdIterates Θ g h ε θ₀ ω t) - stationaryObj π f θStar) := by
  set θ := mmdIterates Θ g h ε θ₀ ω; let S := ∑ t ∈ Finset.range (T + 1), ε t
  have hS : 0 < S := Finset.sum_pos (fun t _ ↦ hε t) Finset.nonempty_range_add_one
  have hw : ∑ t ∈ Finset.range (T + 1), S⁻¹ * ε t = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
  have hj := hr.convex_fBar.map_sum_le (t := Finset.range (T + 1)) (w := fun t ↦ S⁻¹ * ε t)
    (p := θ) (fun t _ ↦ mul_nonneg (inv_nonneg.mpr hS.le) (hε t).le) hw
    (fun t _ ↦ hr.mmdIterates_mem_Θ hε ω t)
  rw [show ∑ t ∈ Finset.range (T + 1), (S⁻¹ * ε t) • θ t = ergodicAvgIterate Θ g h ε θ₀ T ω by
    rw [ergodicAvgIterate_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      (smul_smul _ _ _).symm] at hj
  simp only [smul_eq_mul] at hj; rw [Finset.mul_sum]; simp_rw [mul_sub, ← mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]; linarith

/-- Path-space integrability of `ω ↦ stationaryObj π f (mmdIterates ... ω t)`. -/
theorem integrable_stationaryObj_mmdIterates [IsMarkovKernel κ] (hus : IsUniqueStationary κ π)
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t) (t : ℕ) :
    Integrable (fun ω ↦ stationaryObj π f (mmdIterates Θ g h ε θ₀ ω t))
      (markovChainLaw (Measure.dirac x₀) κ) := by
  have := hus.isProb; set P := markovChainLaw (Measure.dirac x₀) κ; set θ := mmdIterates Θ g h ε θ₀
  exact ((((((integrable_const M).add ((integrable_finsetSum (Finset.range (t + 1)) fun s _ ↦
    (hcm.integrable_A₁_sq s).const_mul _).const_mul (1 / (2 * μ)))).add
    (integrable_poissonNoise hr hp hcm hε t)).const_mul (ε t)⁻¹).mono'
    ((hr.measurable_stationaryObj.comp (hr.measurable_mmdIterates hε t)).sub
      measurable_const).aestronglyMeasurable (.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hr.isMinOn_θStar
        (hr.mmdIterates_mem_Θ hε ω t))), ← inv_mul_cancel_left₀ (hε t).ne'
        (stationaryObj π f (θ ω t) - stationaryObj π f θStar)]
      exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun s ↦ ε s * (stationaryObj π f
        (θ ω s) - stationaryObj π f θStar)) (fun s _ ↦ mul_nonneg (hε s).le (sub_nonneg.mpr
        (hr.isMinOn_θStar (hr.mmdIterates_mem_Θ hε ω s)))) (Finset.mem_range.mpr
        (Nat.lt_succ_self t))).trans (sum_weighted_subopt_le hr hsub hε ω t))
        (inv_nonneg.mpr (hε t).le))).add (integrable_const (stationaryObj π f θStar))).congr
    (.of_forall fun ω ↦ sub_add_cancel _ _)

/-- Path-space integrability of `ω ↦ stationaryObj π f (ergodicAvgIterate ... T ω)`. -/
theorem integrable_stationaryObj_ergodicAvgIterate [IsMarkovKernel κ]
    (hus : IsUniqueStationary κ π)
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t) (T : ℕ) :
    Integrable (fun ω ↦ stationaryObj π f (ergodicAvgIterate Θ g h ε θ₀ T ω))
      (markovChainLaw (Measure.dirac x₀) κ) := by
  have := hus.isProb; set P := markovChainLaw (Measure.dirac x₀) κ
  exact ((((integrable_finsetSum (μ := P) (Finset.range (T + 1)) fun t _ ↦
    ((integrable_stationaryObj_mmdIterates hus hr hsub hp hcm hε t).sub
      (integrable_const (stationaryObj π f θStar))).const_mul (ε t)).const_mul
    (∑ t ∈ Finset.range (T + 1), ε t)⁻¹).mono'
    ((hr.measurable_stationaryObj.comp (hr.measurable_ergodicAvgIterate hε T)).sub
      measurable_const).aestronglyMeasurable (.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hr.isMinOn_θStar
        (ergodicAvgIterate_mem_of_convex hr.convex_Θ hε (fun t ↦ hr.mmdIterates_mem_Θ hε ω t))))]
      exact jensen_ergodicAvgIterate_sub_le hr hε ω T)).add
    (integrable_const (stationaryObj π f θStar))).congr (.of_forall fun ω ↦ sub_add_cancel _ _)

/-- Telescoping expectation bound (`\label{eq8}`, eq. 272) for the ergodic average iterate. -/
theorem telescoping_expectation_bound [IsMarkovKernel κ] (hus : IsUniqueStationary κ π)
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) (hε : ∀ t, 0 < ε t) (T : ℕ) :
    0 ≤ ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h ε θ₀ T ω)
          ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar ∧
      ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h ε θ₀ T ω)
          ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar ≤
        (∑ t ∈ Finset.range (T + 1), ε t)⁻¹ * (M + (C₂ x₀ / (2 * μ)) * ∑ t ∈ Finset.range
          (T + 1), (ε t) ^ 2 + ∫ ω, ∑ t ∈ Finset.range (T + 1), ε t * ⟪g (mmdIterates Θ g h ε θ₀
          ω t) (ω t) - stationarySubgrad π g (mmdIterates Θ g h ε θ₀ ω t),
          θStar - mmdIterates Θ g h ε θ₀ ω t⟫_ℝ ∂(markovChainLaw (Measure.dirac x₀) κ)) := by
  let P := markovChainLaw (Measure.dirac x₀) κ; let S := ∑ t ∈ Finset.range (T + 1), ε t
  have hS : 0 < S := Finset.sum_pos (fun t _ ↦ hε t) Finset.nonempty_range_add_one
  have hf_avg := integrable_stationaryObj_ergodicAvgIterate hus hr hsub hp hcm hε T
  refine ⟨?_, ?_⟩
  · rw [← show ∫ _, stationaryObj π f θStar ∂P = stationaryObj π f θStar by simp,
      ← integral_sub hf_avg (integrable_const _)]
    exact integral_nonneg fun ω ↦ sub_nonneg.mpr (hr.isMinOn_θStar
      (ergodicAvgIterate_mem_of_convex hr.convex_Θ hε (fun t ↦ hr.mmdIterates_mem_Θ hε ω t)))
  let fA₁ (ω : ℕ → X) := (1 / (2 * μ)) * ∑ t ∈ Finset.range (T + 1), (ε t) ^ 2 * A₁ (ω t) ^ 2
  have hA₁_int : Integrable fA₁ P :=
    (integrable_finsetSum _ fun t _ ↦ (hcm.integrable_A₁_sq t).const_mul _).const_mul _
  have hMA₁_int : Integrable (fun ω ↦ M + fA₁ ω) P := (integrable_const M).add hA₁_int
  have hnoise_int := integrable_poissonNoise hr hp hcm hε T
  have hint := integral_mono (hf_avg.sub (integrable_const _)) ((hMA₁_int.add hnoise_int).const_mul
    S⁻¹) fun ω ↦ (jensen_ergodicAvgIterate_sub_le hr hε ω T).trans (mul_le_mul_of_nonneg_left
    (sum_weighted_subopt_le hr hsub hε ω T) (inv_nonneg.mpr hS.le))
  change ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h ε θ₀ T ω) -
      stationaryObj π f θStar ∂P ≤ ∫ ω, S⁻¹ * ((M + fA₁ ω) + _) ∂P at hint
  rw [integral_sub hf_avg (integrable_const _), integral_const_mul, integral_add hMA₁_int
    hnoise_int, integral_add (integrable_const M) hA₁_int, integral_const, smul_eq_mul,
    show P.real Set.univ = 1 by simp, one_mul, show ∫ _ : ℕ → X, M ∂P = M by simp] at hint
  have hA₁_le : ∫ ω, fA₁ ω ∂P ≤ (C₂ x₀ / (2 * μ)) * ∑ t ∈ Finset.range (T + 1), (ε t) ^ 2 := by
    dsimp only [fA₁]; rw [integral_const_mul, integral_finsetSum (μ := P) _ fun t _ ↦
      (hcm.integrable_A₁_sq t).const_mul _, Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
      (hcm.bound_A₁_sq t) (sq_nonneg _)) (div_nonneg zero_le_one
      (by linarith [hr.pos_μ]))).trans_eq (by rw [← Finset.sum_mul]; ring)
  exact hint.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hA₁_le) le_rfl) (inv_nonneg.mpr hS.le))

/-- **Theorem 4.1** (`\label{convergence}`, eq. 229): expected suboptimality gap. -/
theorem mmd_convergence_expectation [IsMarkovKernel κ] (hus : IsUniqueStationary κ π)
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀)
    (hε : ∀ t, 0 < ε t) (hε_anti : Antitone ε) (T : ℕ) :
    0 ≤ ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h ε θ₀ T ω)
          ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar ∧
      ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h ε θ₀ T ω)
          ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar ≤
        (∑ t ∈ Finset.range (T + 1), ε t)⁻¹ * (M + 2 * C₁ x₀ * R * ε 0 + (1 / μ) *
          (C₂ x₀ / 2 + C₃ x₀ + RStar * C₄ x₀) * ∑ t ∈ Finset.range (T + 1), (ε t) ^ 2) := by
  obtain ⟨hlow, htel⟩ := telescoping_expectation_bound hus hr hsub hp hcm hε T
  refine ⟨hlow, htel.trans ?_⟩
  set P := markovChainLaw (Measure.dirac x₀) κ; set θ := mmdIterates Θ g h ε θ₀
  have hS : 0 < ∑ t ∈ Finset.range (T + 1), ε t :=
    Finset.sum_pos (fun t _ ↦ hε t) Finset.nonempty_range_add_one
  have hI := integrable_finsetSum (Finset.range (T + 1)) fun t _ ↦
    integrable_inner_V_sub hr hp hcm hε t t (t + 1) (t + 1) t
  have hII := integrable_finsetSum (Finset.range (T + 1)) fun t _ ↦
    integrable_inner_V_sub hr hp hcm hε (t + 1) (t + 1) t (t + 1) t
  have hIII := integrable_finsetSum (Finset.range (T + 1)) fun t _ ↦
    (condExp_poissonMDS_eq_zero hr hp hcm hε t).1.const_mul (ε t)
  have heq1 := integral_add (hI.add hII) hIII; have heq2 := integral_add hI hII
  dsimp only [Pi.add_apply] at heq1 heq2
  have hnoise_le : ∫ ω, ∑ t ∈ Finset.range (T + 1), ε t * ⟪g (θ ω t) (ω t) -
      stationarySubgrad π g (θ ω t), θStar - θ ω t⟫_ℝ ∂P ≤ 2 * C₁ x₀ * R * ε 0 +
      (C₃ x₀ / μ + RStar * C₄ x₀ / μ) * ∑ t ∈ Finset.range (T + 1), (ε t) ^ 2 := by
    rw [show (fun ω ↦ ∑ t ∈ Finset.range (T + 1), ε t * ⟪g (θ ω t) (ω t) -
        stationarySubgrad π g (θ ω t), θStar - θ ω t⟫_ℝ) = _ from
      funext fun ω ↦ poisson_noise_decomp hr hp hε ω T, heq1, heq2,
      integral_poissonPartIII_eq_zero hr hp hcm hε T, add_zero]
    linarith [integral_poissonPartI_le hr hsub hp hcm hε hε_anti T,
      integral_poissonPartII_le hr hsub hp hcm hε T]
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hnoise_le).trans_eq (by ring))
    (inv_nonneg.mpr hS.le)

/-- Sum-integral lower bound `2 * (√(T + 2) - 1) ≤ ∑_{t=0}^T (√(t + 1))⁻¹` (eq. 324). -/
theorem sum_inv_sqrt_ge (T : ℕ) :
    2 * (Real.sqrt ((T : ℝ) + 2) - 1) ≤
      ∑ t ∈ Finset.range (T + 1), (Real.sqrt ((t : ℝ) + 1))⁻¹ := by
  let ψ (u : ℝ) := (Real.sqrt (u + 1))⁻¹
  have hanti : AntitoneOn ψ (Set.Icc (0 : ℝ) (0 + ↑(T + 1))) := fun x hx _ _ hxy ↦
    inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hx.1])) (Real.sqrt_le_sqrt (by linarith))
  have hs : ∫ u in (0 : ℝ)..0 + ↑(T + 1), ψ u = ∫ v in (1 : ℝ)..↑(T + 2), (Real.sqrt v)⁻¹ := by
    simpa only [ψ, zero_add, ← Nat.cast_succ] using intervalIntegral.integral_comp_add_right
      (f := fun v : ℝ ↦ (Real.sqrt v)⁻¹) (a := (0 : ℝ)) (b := ↑(T + 1)) 1
  have hshift : ∫ u in (0 : ℝ)..0 + ↑(T + 1), ψ u =
      ∫ v in (1 : ℝ)..↑(T + 2), v ^ (-(1 / 2 : ℝ)) := hs.trans (intervalIntegral.integral_congr
    fun v hv ↦ by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg]; rcases Set.mem_uIcc.mp hv with h | h
      <;> linarith [h.1, (by norm_cast; omega : (1 : ℝ) ≤ ↑(T + 2))])
  rw [← show ∫ u in (0 : ℝ)..0 + ↑(T + 1), ψ u = 2 * (Real.sqrt ((T : ℝ) + 2) - 1) by
    rw [hshift, integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      Real.one_rpow, ← Real.sqrt_eq_rpow]; push_cast; ring]
  simpa only [ψ, zero_add] using hanti.integral_le_sum

/-- Sum-integral upper bound `∑_{t=0}^T (t + 1)⁻¹ ≤ 1 + log (T + 1)` (eq. 325). -/
theorem sum_inv_nat_add_one_le (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ((t : ℝ) + 1)⁻¹ ≤ 1 + Real.log ((T : ℝ) + 1) := by
  let ψ (u : ℝ) := (u + 1)⁻¹
  have hanti : AntitoneOn ψ (Set.Icc (0 : ℝ) (0 + ↑T)) := fun x hx _ _ hxy ↦
    inv_anti₀ (by linarith [hx.1]) (by linarith)
  have hs : ∫ u in (0 : ℝ)..0 + ↑T, ψ u = ∫ v in (1 : ℝ)..↑(T + 1), v⁻¹ := by
    simpa only [ψ, zero_add, Nat.cast_succ] using
      intervalIntegral.integral_comp_add_right (f := fun v : ℝ ↦ v⁻¹) (a := (0 : ℝ)) (b := ↑T) 1
  have hint_eq : ∫ u in (0 : ℝ)..0 + ↑T, ψ u = Real.log ((T : ℝ) + 1) := by
    rw [hs, integral_inv_of_pos zero_lt_one (by exact_mod_cast Nat.succ_pos T), div_one]
    push_cast; rfl
  rw [Finset.sum_range_succ' (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) T]
  simp only [Nat.cast_zero, zero_add, inv_one, Nat.cast_add, Nat.cast_one]
  rw [show ∑ k ∈ Finset.range T, ((k : ℝ) + 1 + 1)⁻¹ = ∑ k ∈ Finset.range T, ψ (0 + ↑(k + 1)) from
    Finset.sum_congr rfl fun k _ ↦ by simp [ψ, Nat.cast_add, add_assoc]]
  linarith [hanti.sum_le_integral, hint_eq]

/-- **Corollary 4.2(i)** explicit bound (`\label{order bound}`, eq. 331) for `ε_t = α / √(t+1)`. -/
theorem mmd_unknownHorizon_bound [IsMarkovKernel κ] (hus : IsUniqueStationary κ π)
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) {α : ℝ} (hα : 0 < α) (T : ℕ) :
    0 ≤ ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h (fun t ↦ α / Real.sqrt (t + 1)) θ₀ T ω)
          ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar ∧
      ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h (fun t ↦ α / Real.sqrt (t + 1)) θ₀ T ω)
          ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar ≤
        (2 * α * (Real.sqrt ((T : ℝ) + 2) - 1))⁻¹ * (M + 2 * α * C₁ x₀ * R +
          (α ^ 2 / μ) * (C₂ x₀ / 2 + C₃ x₀ + RStar * C₄ x₀) * (1 + Real.log ((T : ℝ) + 1))) := by
  let ε' (t : ℕ) := α / Real.sqrt (t + 1); set D := C₂ x₀ / 2 + C₃ x₀ + RStar * C₄ x₀
  have hε t : 0 < ε' t := div_pos hα (Real.sqrt_pos.mpr (by positivity))
  have hε_anti : Antitone ε' := fun _ _ hab ↦ div_le_div_of_nonneg_left hα.le
    (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hab))
  obtain ⟨hlow, hup⟩ := mmd_convergence_expectation hus hr hsub hp hcm hε hε_anti T
  have hden : 0 < 2 * α * (Real.sqrt ((T : ℝ) + 2) - 1) := mul_pos (by positivity)
    (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)))
  have hsum_ge : 2 * α * (Real.sqrt ((T : ℝ) + 2) - 1) ≤ ∑ t ∈ Finset.range (T + 1), ε' t := by
    have h1 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_ge T) hα.le
    simp only [Finset.mul_sum, ← div_eq_mul_inv] at h1; linarith
  have := hr.pos_M; have := hcm.nonneg_C₁; have := hr.pos_R; have := hr.pos_μ
  have := hcm.nonneg_C₂; have := hcm.nonneg_C₃; have := hr.pos_RStar; have := hcm.nonneg_C₄
  have hssq : ∑ t ∈ Finset.range (T + 1), (ε' t) ^ 2 ≤ α ^ 2 * (1 + Real.log ((T : ℝ) + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left (sum_inv_nat_add_one_le T) (sq_nonneg α)
    have h2 : ∑ t ∈ Finset.range (T + 1), (ε' t) ^ 2 =
        α ^ 2 * ∑ t ∈ Finset.range (T + 1), ((t : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [ε']; rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
    exact h2.symm ▸ h1
  have hnum : M + 2 * C₁ x₀ * R * ε' 0 + (1 / μ) * D * ∑ t ∈ Finset.range (T + 1), (ε' t) ^ 2 ≤
      M + 2 * α * C₁ x₀ * R + (α ^ 2 / μ) * D * (1 + Real.log ((T : ℝ) + 1)) := by
    have ht : (1 / μ) * D * ∑ t ∈ Finset.range (T + 1), (ε' t) ^ 2 ≤
        (α ^ 2 / μ) * D * (1 + Real.log ((T : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_left hssq (by positivity)).trans_eq (by ring)
    rw [show ε' 0 = α by simp [ε']]; linarith
  exact ⟨hlow, hup.trans (mul_le_mul (inv_anti₀ hden hsum_ge) hnum (add_nonneg (add_nonneg
    hr.pos_M.le (by positivity)) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _))) (inv_nonneg.mpr hden.le))⟩

/-- **Corollary 4.2(i)** asymptotic rate `O(log T / √T)` for `ε_t = α / √(t + 1)`. -/
theorem mmd_unknownHorizon_isBigO [IsMarkovKernel κ] (hus : IsUniqueStationary κ π)
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) {α : ℝ} (hα : 0 < α) :
    (fun T : ℕ ↦ ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h (fun t ↦ α / Real.sqrt (t + 1))
        θ₀ T ω) ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar) =O[atTop]
      (fun T : ℕ ↦ Real.log T / Real.sqrt T) := by
  let D := C₂ x₀ / 2 + C₃ x₀ + RStar * C₄ x₀
  have := hcm.nonneg_C₂; have := hcm.nonneg_C₃; have := hr.pos_RStar; have := hcm.nonneg_C₄
  have := hr.pos_M; have := hcm.nonneg_C₁; have := hr.pos_R; have := hr.pos_μ
  refine Asymptotics.IsBigO.of_bound ((M + 2 * α * C₁ x₀ * R + 3 * (α ^ 2 / μ) * D) / α)
    (Filter.eventually_atTop.mpr ⟨4, fun T hT ↦ ?_⟩)
  obtain ⟨hlow, hup⟩ := mmd_unknownHorizon_bound hus hr hsub hp hcm hα T
  have hT_ge : (4 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrtT : 2 ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hlogT : 1 < Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hden_ge : α * Real.sqrt T ≤ 2 * α * (Real.sqrt ((T : ℝ) + 2) - 1) := by
    have := Real.sqrt_le_sqrt (show (T : ℝ) ≤ T + 2 by linarith)
    linarith [mul_le_mul_of_nonneg_left (show Real.sqrt T / 2 ≤ Real.sqrt ((T : ℝ) + 2) - 1 by
      linarith) (by positivity : 0 ≤ 2 * α)]
  have hlog_add : Real.log ((T : ℝ) + 1) ≤ 2 * Real.log T := by
    have := Real.log_le_log (by linarith) (show (T : ℝ) + 1 ≤ (T : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at this; simpa using this
  have hnum_le : M + 2 * α * C₁ x₀ * R + (α ^ 2 / μ) * D * (1 + Real.log ((T : ℝ) + 1)) ≤
      (M + 2 * α * C₁ x₀ * R + 3 * (α ^ 2 / μ) * D) * Real.log T := by
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ M + 2 * α * C₁ x₀ * R) hlogT.le,
      mul_le_mul_of_nonneg_left (show 1 + Real.log ((T : ℝ) + 1) ≤ 3 * Real.log T by linarith)
        (by positivity : 0 ≤ (α ^ 2 / μ) * D)]
  rw [Real.norm_eq_abs, abs_of_nonneg hlow, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith : 0 ≤ Real.log T) (by linarith : 0 ≤ Real.sqrt T))]
  exact hup.trans ((mul_le_mul (inv_anti₀ (mul_pos hα (by linarith)) hden_ge) hnum_le (add_nonneg
    (by positivity) (mul_nonneg (by positivity) (add_nonneg zero_le_one (Real.log_nonneg
    (by linarith))))) (inv_nonneg.mpr (mul_pos hα (by linarith)).le)).trans_eq (by ring))

/-- **Corollary 4.2(ii)** explicit bound (eq. 337) for `ε_t = α / √(T + 1)`. -/
theorem mmd_knownHorizon_bound [IsMarkovKernel κ] (hus : IsUniqueStationary κ π)
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) {α : ℝ} (hα : 0 < α) (T : ℕ) :
    0 ≤ ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω)
          ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar ∧
      ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω)
          ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar ≤
        M / (α * Real.sqrt ((T : ℝ) + 1)) + 2 * C₁ x₀ * R / ((T : ℝ) + 1) +
          α * (C₂ x₀ / 2 + C₃ x₀ + RStar * C₄ x₀) / (μ * Real.sqrt ((T : ℝ) + 1)) := by
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hsq : 0 < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_pos.mpr hT1
  obtain ⟨hlow, hup⟩ :=
    mmd_convergence_expectation hus hr hsub hp hcm (fun _ ↦ div_pos hα hsq) antitone_const T
  refine ⟨hlow, hup.trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, Real.sq_sqrt hT1.le]
  push_cast; field_simp [hα.ne', hsq.ne', hr.pos_μ.ne', hT1.ne']
  ring_nf; rw [show (1 : ℝ) + ↑T = ↑T + 1 by ring, Real.sq_sqrt hT1.le]; ring

/-- **Corollary 4.2(ii)** asymptotic rate `O(T⁻¹/²)` for `ε_t = α / √(T + 1)`. -/
theorem mmd_knownHorizon_isBigO [IsMarkovKernel κ] (hus : IsUniqueStationary κ π)
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (hp : IsPoissonRegular κ π θTilde p g V B₁ B₂)
    (hcm : HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀) {α : ℝ} (hα : 0 < α) :
    (fun T : ℕ ↦ ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h (fun _ ↦ α / Real.sqrt (T + 1))
        θ₀ T ω) ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f θStar) =O[atTop]
      (fun T : ℕ ↦ (Real.sqrt T)⁻¹) := by
  let D := C₂ x₀ / 2 + C₃ x₀ + RStar * C₄ x₀
  have := hcm.nonneg_C₂; have := hcm.nonneg_C₃; have := hr.pos_RStar; have := hcm.nonneg_C₄
  have := hr.pos_M; have := hcm.nonneg_C₁; have := hr.pos_R; have := hr.pos_μ
  refine Asymptotics.IsBigO.of_bound (M / α + 2 * C₁ x₀ * R + α * D / μ)
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
  obtain ⟨hlow, hup⟩ := mmd_knownHorizon_bound hus hr hsub hp hcm hα T
  have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrtT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hinv_s := inv_anti₀ hsqrtT (Real.sqrt_le_sqrt (show (T : ℝ) ≤ T + 1 by linarith))
  have hinv_l := inv_anti₀ hsqrtT
    (Real.sqrt_le_iff.mpr ⟨by linarith, show (T : ℝ) ≤ ((T : ℝ) + 1) ^ 2 by nlinarith⟩)
  have hdiv {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) :
      c / (d * Real.sqrt ((T : ℝ) + 1)) ≤ (c / d) * (Real.sqrt T)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hinv_s (div_nonneg hc hd.le)
  rw [Real.norm_eq_abs, abs_of_nonneg hlow, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hsqrtT.le)]
  exact hup.trans (by linarith [hdiv hr.pos_M.le hα, hdiv (by positivity : 0 ≤ α * D) hr.pos_μ,
    (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_l (by positivity) :
      2 * C₁ x₀ * R / ((T : ℝ) + 1) ≤ (2 * C₁ x₀ * R) * (Real.sqrt T)⁻¹)])

/-- Positivity and global optimality of `αStar = √(M * μ / (C₂ x₀ / 2 + C₃ x₀ + RStar * C₄ x₀))`
(eq. 342) on `(0, ∞)`. -/
theorem isMinOn_optStepSize {c₂ c₃ c₄ : ℝ} (hμ : 0 < μ) (hM : 0 < M)
    (hD : 0 < c₂ / 2 + c₃ + RStar * c₄) :
    0 < Real.sqrt (M * μ / (c₂ / 2 + c₃ + RStar * c₄)) ∧
      IsMinOn (fun α : ℝ ↦ M / α + α * (c₂ / 2 + c₃ + RStar * c₄) / μ) (Set.Ioi 0)
        (Real.sqrt (M * μ / (c₂ / 2 + c₃ + RStar * c₄))) := by
  let D := c₂ / 2 + c₃ + RStar * c₄; let αStar := Real.sqrt (M * μ / D)
  have hαS : 0 < αStar := Real.sqrt_pos.mpr (div_pos (mul_pos hM hμ) hD)
  refine ⟨hαS, fun α (hα : 0 < α) ↦ sub_nonneg.mp ?_⟩
  have hM' : αStar ^ 2 * D / μ = M := by
    rw [Real.sq_sqrt (div_pos (mul_pos hM hμ) hD).le, div_mul_cancel₀ _ hD.ne',
      mul_div_cancel_right₀ _ hμ.ne']
  have hiden : M / α + α * D / μ - (M / αStar + αStar * D / μ) =
      (α - αStar) ^ 2 * D / (α * μ) := by
    rw [← hM']; field_simp [hα.ne', hαS.ne', hμ.ne']; ring
  rw [hiden]; positivity

/-- The scalar `αStar` minimizes the full known-horizon bound of Corollary 4.2(ii) on `(0, ∞)`. -/
theorem isMinOn_optStepSize_knownHorizon {c₁ c₂ c₃ c₄ : ℝ} (hμ : 0 < μ) (hM : 0 < M)
    (hD : 0 < c₂ / 2 + c₃ + RStar * c₄) (T : ℕ) :
    IsMinOn (fun α : ℝ ↦ M / (α * Real.sqrt ((T : ℝ) + 1)) + 2 * c₁ * R / ((T : ℝ) + 1) +
        α * (c₂ / 2 + c₃ + RStar * c₄) / (μ * Real.sqrt ((T : ℝ) + 1))) (Set.Ioi 0)
      (Real.sqrt (M * μ / (c₂ / 2 + c₃ + RStar * c₄))) := by
  set αStar := Real.sqrt (M * μ / (c₂ / 2 + c₃ + RStar * c₄))
  obtain ⟨hαS, hmin⟩ := isMinOn_optStepSize (RStar := RStar) hμ hM hD
  intro α (hα : 0 < α)
  have hsq : 0 < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have heq {a : ℝ} (ha : 0 < a) : (Real.sqrt ((T : ℝ) + 1))⁻¹ *
      (M / a + a * (c₂ / 2 + c₃ + RStar * c₄) / μ) + 2 * c₁ * R / ((T : ℝ) + 1) =
      M / (a * Real.sqrt ((T : ℝ) + 1)) + 2 * c₁ * R / ((T : ℝ) + 1) +
        a * (c₂ / 2 + c₃ + RStar * c₄) / (μ * Real.sqrt ((T : ℝ) + 1)) := by
    field_simp [hsq.ne', ha.ne', hμ.ne']; ring
  have hle := add_le_add_left (mul_le_mul_of_nonneg_left (hmin hα) (inv_nonneg.mpr hsq.le))
    (2 * c₁ * R / ((T : ℝ) + 1))
  dsimp only at hle; rwa [heq hαS, heq hα] at hle

end

end Papers.arxiv_2610_34433
