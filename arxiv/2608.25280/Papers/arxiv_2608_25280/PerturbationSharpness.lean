module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.PerturbationCounterexample

/-!
# Sharpness and Counterexamples for Proposition 2

This module provides constructive counterexamples, sharpness results, and a standing-hypothesis
non-vacuity witness accompanying **Proposition 2** (`\label{prop:auxiliary-perturbation}`,
Section 3, p. 11) of Han, Modisette, Li, and Haque (`arXiv:2608.25280v1`):

1. **Counterexample to the unscaled one-step $H$-chain bound**: on the genuine 3-vertex undirected
   edge-count ERGM `SimpleGraph (Fin 3)` with $p = 1$, $H = 8$ chains, multivariate Gaussian
   innovation $\epsilon \sim N_1(0, 10^{12})$, and a literal 1-step $\pi(\cdot \mid \theta')$-
   invariant auxiliary kernel $K_{\theta'}$ satisfying
   $\sup_{\theta', x} \mathrm{tvDist}(K_{\theta'}^1(x), \pi(\cdot \mid \theta')) \le \varepsilon_L$,
   we prove $\mathrm{tvDist}(P_L(z_0), P(z_0)) > \varepsilon_L$ for every DE scale
   $\gamma \in \mathbb{R}$, showing that the $H$-fold sequential sweep factor $H$ in
   `prop_auxiliary_perturbation_one_step` cannot be dropped.
2. **Dobrushin non-contraction on unbounded $\mathbb{R}^p$**: for every ERGM `(s, y)`,
   $\lambda_1, \lambda_2 > 0$, $p \ge 1$, $H \ge 3$, $\gamma \in \mathbb{R}$, and every
   innovation density $\varphi$ (including `gaussianInnovationDensity S`), the ideal Algorithm 1
   kernel satisfies `ProbabilityTheory.dobrushinCoeff P = 1`, so $\tau(P) < 1$ never holds on
   unbounded $\mathbb{R}^p$.
3. **Joint stationary-perturbation non-vacuity**: a concrete minorized witness on
   `Fin 3 → ChainState 1` preserving the exact $3$-chain product ERGM augmented posterior
   $\Pi_H$ with $\tau(P) = 1/2 < 1$ and
   $0 < \mathrm{tvDist}(\Pi_L, \Pi_H) = \varepsilon / (1 - \tau(P))$.

## Main declarations

* `tvDist_popExchangeGibbsKernel_simpleGraph3_gt_eps`,
  `exists_tvDist_popExchangeGibbsKernel_gt_eps`: genuine-ERGM counterexamples to the unscaled
  bound $\sup_z \|P_L(z, \cdot) - P(z, \cdot)\|_{\mathrm{TV}} \le \varepsilon_L$.
* `ennrealDobrushinCoeff_idealPopExchangeGibbsKernel_eq_one`,
  `dobrushinCoeff_idealPopExchangeGibbsKernel_eq_one`,
  `dobrushinCoeff_idealPopExchangeGibbsKernel_gaussian_eq_one`,
  `not_dobrushinCoeff_idealPopExchangeGibbsKernel_lt_one`: proof that $\tau(P) = 1$ (and hence
  $\neg(\tau(P) < 1)$) on unbounded $\mathbb{R}^p$.
* `exists_stationary_perturbation_doeblin_witness`: concrete non-vacuity and equality witness for
  the stationary-law perturbation bound under $\tau(P) < 1$.

## Source correspondence

* `main.tex` (`\label{sec:algorithms}`, Section 3, p. 11): see `Papers/arxiv_2608_25280/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25280

/-! ### 1. Counterexamples to the Unscaled $H$-Chain Bound in Proposition 2 -/

/-- Measurability of the reset-mixture transition probability
`θ' ↦ resetMixtureKernel (1 - η) (ergmMeasure s θ') x {y'}` on a finite network space. -/
theorem measurable_resetMixtureKernel_ergmMeasure {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (η : ℝ) (x y' : 𝒴) :
    Measurable (fun θ' ↦ resetMixtureKernel (1 - η) (ergmMeasure s θ') x {y'}) := by
  have heq : (fun θ' : Fin p → ℝ ↦
        resetMixtureKernel (1 - η) (ergmMeasure s θ') x {y'}) =
      fun θ' ↦ ENNReal.ofReal (1 - (1 - η)) * Measure.dirac x {y'} +
        ENNReal.ofReal (1 - η) * ENNReal.ofReal (ergmProb s θ' y') := by
    ext θ'
    simp only [resetMixtureKernel_apply', ergmMeasure_def,
      PMF.toMeasure_apply_singleton _ y' (measurableSet_singleton y'), ergmPMF_apply]
  rw [heq]
  exact measurable_const.add
    (measurable_const.mul (ENNReal.measurable_ofReal.comp (continuous_ergmProb s y').measurable))

/-- **Genuine-ERGM counterexample to the unscaled one-step bound in Proposition 2**
(`\label{prop:auxiliary-perturbation}`, Section 3, p. 11 of `arXiv:2608.25280v1`): on the
3-vertex undirected edge-count ERGM (`SimpleGraph (Fin 3)`), with $p = 1$, $H = 8$ chains,
Gaussian innovation $\epsilon \sim N_1(0, 10^{12})$, and the $\pi(\cdot \mid \theta')$-invariant
auxiliary kernel $K_{\theta'}(x, \cdot) =
\frac{1}{40}\delta_x + \frac{39}{40}\pi(\cdot \mid \theta')$ started at $x_0(\theta') = \bot$
($L = 1$), we have $\sup_{\theta', x} \mathrm{tvDist}(K_{\theta'}^1(x), \pi(\cdot \mid \theta'))
\le \varepsilon_L = 1/20$, yet $\mathrm{tvDist}(P_L(z_0), P(z_0)) > \varepsilon_L$ for every DE
scale factor $\gamma \in \mathbb{R}$. -/
theorem tvDist_popExchangeGibbsKernel_simpleGraph3_gt_eps (γ : ℝ) :
    let _ : MeasurableSpace (SimpleGraph (Fin 3)) := ⊤
    let _ : MeasurableSingletonClass (SimpleGraph (Fin 3)) := ⟨fun _ ↦ trivial⟩
    let s : SimpleGraph (Fin 3) → Fin 1 → ℝ := triEdgeStat
    let y : SimpleGraph (Fin 3) := ⊤
    let lam1 : ℝ := 1
    let lam2 : ℝ := 1 / 2000000
    let hlam1 : 0 < lam1 := by norm_num
    let hlam2 : 0 < lam2 := by norm_num
    let hH : 3 ≤ (8 : ℕ) := by norm_num
    let S : Matrix (Fin 1) (Fin 1) ℝ := diagSigmaMat (10 ^ 6)
    let hS : S.PosDef := posDef_diagSigmaMat (by norm_num)
    let η : ℝ := 1 / 40
    let ε_L : ℝ := 1 / 20
    let K_aux : (Fin 1 → ℝ) → Kernel (SimpleGraph (Fin 3)) (SimpleGraph (Fin 3)) :=
      fun θ' ↦ resetMixtureKernel (1 - η) (ergmMeasure s θ')
    have : ∀ θ', IsMarkovKernel (K_aux θ') :=
      fun θ' ↦ isMarkovKernel_resetMixtureKernel (by norm_num [η]) (by norm_num [η]) _
    have hK_meas : ∀ x y' : SimpleGraph (Fin 3), Measurable (fun θ' ↦ K_aux θ' x {y'}) :=
      measurable_resetMixtureKernel_ergmMeasure s η
    let x₀ : (Fin 1 → ℝ) → SimpleGraph (Fin 3) := fun _ ↦ ⊥
    let z₀ : Fin 8 → ChainState 1 := fun _ ↦ (0, fun _ ↦ 2)
    (∀ θ', (K_aux θ').Invariant (ergmMeasure s θ')) ∧
    (∀ θ' x, tvDist ((K_aux θ' ^ 1) x) (ergmMeasure s θ') ≤ ε_L) ∧
    ε_L < tvDist
      (popExchangeGibbsKernel s y hlam1 hlam2 hH γ
        (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
        (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
        (measurable_auxLawFromKernel K_aux hK_meas 1 measurable_const)
        (auxLawFromKernel_nonneg K_aux 1 x₀) (auxLawFromKernel_sum K_aux 1 x₀) z₀)
      (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
        (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
        (integrable_gaussianInnovationDensity hS)
        (integral_gaussianInnovationDensity_eq_one hS) z₀) := by
  intro mS mSing s y lam1 lam2 hlam1 hlam2 hH S hS η ε_L K_aux hK_markov hK_meas x₀ z₀
  refine ⟨?_, ?_, ?_⟩
  · intro θ'
    exact invariant_resetMixtureKernel (by norm_num [η]) (by norm_num [η]) (ergmMeasure s θ')
  · intro θ' x
    have hetv : etvDist ((K_aux θ' ^ 1) x) (ergmMeasure s θ') ≤ 2 * ENNReal.ofReal η := by
      rw [pow_one, etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])]
      intro A _
      simp only [K_aux, resetMixtureKernel_apply', sub_sub_cancel]
      have h1 : ENNReal.ofReal η * Measure.dirac x A ≤ ENNReal.ofReal η :=
        mul_le_of_le_one_right' prob_le_one
      have h2 : ENNReal.ofReal (1 - η) * ergmMeasure s θ' A ≤ ergmMeasure s θ' A :=
        mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by norm_num [η]))
      exact (add_le_add h1 h2).trans_eq (add_comm _ _)
    rw [tvDist]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      hetv).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (by norm_num [η])]; norm_num [η, ε_L])
  · classical
    let φ := gaussianInnovationDensity S
    let hφ_meas := measurable_gaussianInnovationDensity S
    let hφ_nn := gaussianInnovationDensity_nonneg S
    let hφ_int := integrable_gaussianInnovationDensity hS
    let hφ_one := integral_gaussianInnovationDensity_eq_one hS
    let μ_L := auxLawFromKernel K_aux 1 x₀
    let hμL_meas := measurable_auxLawFromKernel K_aux hK_meas 1
      (measurable_const (a := (⊥ : SimpleGraph (Fin 3))))
    let hμL_nn := auxLawFromKernel_nonneg K_aux 1 x₀
    let hμL_sum := auxLawFromKernel_sum K_aux 1 x₀
    let t₀ : Fin 1 → ℝ := fun _ ↦ 2
    let q₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun θ θ' ↦ φ (θ' - θ)
    have hμL_eq : ∀ θ' y', μ_L θ' y' = (1 - η) * ergmProb s θ' y' + if y' = ⊥ then η else 0 := by
      intro θ' y'
      simp only [μ_L, auxLawFromKernel_def, pow_one, K_aux, x₀, resetMixtureKernel_apply',
        sub_sub_cancel, ergmMeasure_def,
        PMF.toMeasure_apply_singleton _ y' (measurableSet_singleton y'),
        ergmPMF_apply, Measure.dirac_apply' _ (measurableSet_singleton y')]
      by_cases hy' : y' = ⊥
      · subst hy'
        simp only [↓reduceIte, indicator_of_mem (mem_singleton (⊥ : SimpleGraph (Fin 3))),
          Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_mul (by norm_num [η]),
          ← ENNReal.ofReal_add (by norm_num [η])
            (mul_nonneg (by norm_num [η]) (ergmProb_pos s θ' ⊥).le),
          ENNReal.toReal_ofReal (add_nonneg (by norm_num [η])
            (mul_nonneg (by norm_num [η]) (ergmProb_pos s θ' ⊥).le)),
          add_comm]
      · simp only [hy', ↓reduceIte,
          indicator_of_notMem (Ne.symm hy' : (⊥ : SimpleGraph (Fin 3)) ∉ {y'}),
          mul_zero, zero_add, add_zero]
        rw [← ENNReal.ofReal_mul (by norm_num [η]),
          ENNReal.toReal_ofReal (mul_nonneg (by norm_num [η]) (ergmProb_pos s θ' y').le)]
    let a_id : ℝ := ∫ u : Fin 1 → ℝ, φ u *
      genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q₀ (fun θ' y' ↦ ergmProb s θ' y') 0 u
    let a_L : ℝ := ∫ u : Fin 1 → ℝ, φ u *
      genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q₀ μ_L 0 u
    let a_bot : ℝ := ∫ u : Fin 1 → ℝ, φ u *
      exchangeAcceptProb s y ⊥ (condGaussPrior lam2 t₀) q₀ 0 u
    let r_id : ℝ := 1 - a_id
    let r_L : ℝ := 1 - a_L
    have ha_id_bd : 0 ≤ a_id ∧ a_id < 0.003 := by
      refine ⟨integral_nonneg fun u ↦ mul_nonneg (hφ_nn u)
        (genAuxExpectedAcceptProb_nonneg s y (condGaussPrior_pos hlam2 t₀)
          (fun a b ↦ hφ_nn _) (fun a b ↦ (ergmProb_pos s a b).le) 0 u), ?_⟩
      exact accept_prob_upper_bound
    have hα_L_id : ∀ u : Fin 1 → ℝ,
        genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q₀ μ_L 0 u =
          (1 - η) * genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q₀
            (fun θ' y' ↦ ergmProb s θ' y') 0 u +
          η * exchangeAcceptProb s y ⊥ (condGaussPrior lam2 t₀) q₀ 0 u := fun u ↦ by
      simp_rw [genAuxExpectedAcceptProb_def, hμL_eq, add_mul, Finset.sum_add_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum]
    have hq₀_meas : Measurable (Function.uncurry q₀) :=
      hφ_meas.comp (measurable_snd.sub measurable_fst)
    have ha_int_id : Integrable fun u : Fin 1 → ℝ ↦
        φ u * genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q₀
          (fun θ' y' ↦ ergmProb s θ' y') 0 u := by
      refine hφ_int.mono' ?_ ?_
      · exact (hφ_meas.mul ((measurable_genAuxExpectedAcceptProb s y
          (continuous_condGaussPrior lam2 t₀).measurable
          hq₀_meas (fun y' ↦ (continuous_ergmProb s y').measurable)).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      · filter_upwards with u
        have hnn := genAuxExpectedAcceptProb_nonneg s y (condGaussPrior_pos hlam2 t₀)
          (fun a b ↦ hφ_nn (b - a)) (fun a b ↦ (ergmProb_pos s a b).le) 0 u
        have h1 := genAuxExpectedAcceptProb_le_one s y (condGaussPrior lam2 t₀) q₀
          (fun a b ↦ (ergmProb_pos s a b).le) (fun a ↦ sum_ergmProb s a) 0 u
        rw [Real.norm_of_nonneg (mul_nonneg (hφ_nn u) hnn)]
        exact mul_le_of_le_one_right (hφ_nn u) h1
    have ha_int_bot : Integrable fun u : Fin 1 → ℝ ↦
        φ u * exchangeAcceptProb s y ⊥ (condGaussPrior lam2 t₀) q₀ 0 u := by
      refine hφ_int.mono' ?_ ?_
      · refine (hφ_meas.mul ?_).aestronglyMeasurable
        change Measurable fun u : Fin 1 → ℝ ↦
          exchangeAcceptProb s y ⊥ (condGaussPrior lam2 t₀) q₀ 0 u
        simp only [exchangeAcceptProb_def, exchangeRatio_def, dotProduct, Fin.sum_univ_one]
        exact measurable_const.min (((Real.continuous_exp.measurable.comp (by fun_prop)).mul
          (((continuous_condGaussPrior lam2 t₀).measurable).div measurable_const)).mul
          ((hφ_meas.comp (measurable_const.sub measurable_id)).div
            (hφ_meas.comp (measurable_id.sub measurable_const))))
      · filter_upwards with u
        have hnn := exchangeAcceptProb_nonneg s y ⊥ (prop := q₀)
          (condGaussPrior_pos hlam2 t₀ 0).le (condGaussPrior_pos hlam2 t₀ u).le
          (hφ_nn (u - 0)) (hφ_nn (0 - u))
        have h1 := exchangeAcceptProb_le_one s y ⊥ (condGaussPrior lam2 t₀) q₀ 0 u
        rw [Real.norm_of_nonneg (mul_nonneg (hφ_nn u) hnn)]
        exact mul_le_of_le_one_right (hφ_nn u) h1
    have ha_L_eq : a_L = (1 - η) * a_id + η * a_bot := by
      have hfun : (fun u : Fin 1 → ℝ ↦ φ u *
            genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q₀ μ_L 0 u) =
          fun u ↦ (1 - η) * (φ u * genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q₀
            (fun θ' y' ↦ ergmProb s θ' y') 0 u) +
            η * (φ u * exchangeAcceptProb s y ⊥ (condGaussPrior lam2 t₀) q₀ 0 u) := by
        ext u; rw [hα_L_id u]; ring
      dsimp only [a_L, a_id, a_bot]
      rw [hfun, integral_add (ha_int_id.const_mul _) (ha_int_bot.const_mul _),
        integral_const_mul, integral_const_mul]
    have ha_bot_gt : 0.186 < a_bot := accept_prob_window_lower_bound
    have ha_bot_le : a_bot ≤ 1 := by
      calc a_bot ≤ ∫ u : Fin 1 → ℝ, φ u := integral_mono ha_int_bot hφ_int fun u ↦
            mul_le_of_le_one_right (hφ_nn u) (exchangeAcceptProb_le_one _ _ _ _ _ _ _)
        _ = 1 := hφ_one
    have hr_id_gt : 0.997 < r_id := by dsimp only [r_id]; linarith
    have hr_id_le : r_id ≤ 1 := by dsimp only [r_id]; linarith
    have hr_L_gt : 0.972 < r_L := by
      dsimp only [r_L]; rw [ha_L_eq]; linarith
    have hdiff_gt : η * (0.186 - 0.003) < r_id - r_L := by
      have : r_id - r_L = η * (a_bot - a_id) := by dsimp only [r_id, r_L]; rw [ha_L_eq]; ring
      rw [this]; nlinarith
    have hpow_diff : 8 * r_L ^ 7 * (r_id - r_L) ≤ r_id ^ 8 - r_L ^ 8 := by
      have hr0 : 0 ≤ r_L := by linarith
      have hrle : r_L ≤ r_id := by linarith
      have hfactor : r_id ^ 8 - r_L ^ 8 =
          (r_id - r_L) * (r_id ^ 7 + r_id ^ 6 * r_L + r_id ^ 5 * r_L ^ 2 + r_id ^ 4 * r_L ^ 3 +
            r_id ^ 3 * r_L ^ 4 + r_id ^ 2 * r_L ^ 5 + r_id * r_L ^ 6 + r_L ^ 7) := by ring
      have hterm : ∀ k ≤ 7, r_L ^ 7 ≤ r_id ^ (7 - k) * r_L ^ k := fun k hk ↦ by
        calc r_L ^ 7 = r_L ^ (7 - k + k) := by rw [Nat.sub_add_cancel hk]
          _ = r_L ^ (7 - k) * r_L ^ k := pow_add _ _ _
          _ ≤ r_id ^ (7 - k) * r_L ^ k :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hrle _) (pow_nonneg hr0 _)
      have hsum8 : 8 * r_L ^ 7 ≤ r_id ^ 7 + r_id ^ 6 * r_L + r_id ^ 5 * r_L ^ 2 +
          r_id ^ 4 * r_L ^ 3 + r_id ^ 3 * r_L ^ 4 + r_id ^ 2 * r_L ^ 5 +
          r_id * r_L ^ 6 + r_L ^ 7 := by
        have h0 := hterm 0 (by omega)
        have h1 := hterm 1 (by omega)
        have h2 := hterm 2 (by omega)
        have h3 := hterm 3 (by omega)
        have h4 := hterm 4 (by omega)
        have h5 := hterm 5 (by omega)
        have h6 := hterm 6 (by omega)
        norm_num at h0 h1 h2 h3 h4 h5 h6
        linarith
      rw [hfactor, mul_comm (r_id - r_L)]
      exact mul_le_mul_of_nonneg_right hsum8 (sub_nonneg.mpr hrle)
    have hpow7_ge : 0.804 ≤ r_L ^ 7 := by
      have : (0.972 : ℝ) ^ 7 ≤ r_L ^ 7 := pow_le_pow_left₀ (by norm_num) hr_L_gt.le 7
      linarith [show (0.804 : ℝ) ≤ (0.972 : ℝ) ^ 7 by norm_num]
    have htv_num : ε_L < 2 * (r_id ^ 8 - r_L ^ 8) := by
      have h1 : 0.183 * η < r_id - r_L := by linarith
      have h2 : ε_L = 2 * η := by norm_num [ε_L, η]
      calc ε_L = 2 * η := h2
        _ < 2 * (8 * 0.804 * (0.183 * η)) := by norm_num [η]
        _ ≤ 2 * (8 * r_L ^ 7 * (0.183 * η)) := by
            have : 0 ≤ η := by norm_num [η]
            gcongr
        _ < 2 * (8 * r_L ^ 7 * (r_id - r_L)) := by
            have hrL_pos : 0 < r_L ^ 7 := by linarith
            gcongr
        _ ≤ 2 * (r_id ^ 8 - r_L ^ 8) := by gcongr
    have hstay_id : idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
        hφ_meas hφ_nn hφ_int hφ_one z₀ (stayAllEvent (List.finRange 8)) =
        ENNReal.ofReal (r_id ^ 8) := by
      have : ∀ h z, IsMarkovKernel (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn
          hφ_int hφ_one (fun y' ↦ (continuous_ergmProb s y').measurable)
          (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') h z) :=
        isMarkovKernel_popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          _ _ _
      rw [idealPopExchangeGibbsKernel_def, popExchangeGibbsKernel_def]
      have hlen : (List.finRange 8).length = 8 := List.length_finRange
      conv_rhs => rw [← hlen]
      refine sequentialPopKernel_stayAllEvent _ _ t₀ (by linarith) (fun h z hzh hz0 ↦ ?_)
        (List.nodup_finRange 8) z₀ (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      have heq_p := popChainSliceKernel_zero_stay_prob (by norm_num : 1 ≤ 1) s y hlam1 hlam2
        hH γ hφ_meas hφ_nn hφ_int hφ_one
        (fun y' ↦ (continuous_ergmProb s y').measurable)
        (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') t₀ h z hzh hz0
      have hprop_eq : popDEProposalDensity γ φ (fun i ↦ (z i).1) h = q₀ := by
        ext a b; exact popDEProposalDensity_of_all_zero hH γ φ hz0 h a b
      rwa [hprop_eq] at heq_p
    have hstay_L : popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμL_meas hμL_nn hμL_sum z₀ (stayAllEvent (List.finRange 8)) =
        ENNReal.ofReal (r_L ^ 8) := by
      have : ∀ h z, IsMarkovKernel (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn
          hφ_int hφ_one hμL_meas hμL_nn hμL_sum h z) :=
        isMarkovKernel_popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          _ _ _
      rw [popExchangeGibbsKernel_def]
      have hlen : (List.finRange 8).length = 8 := List.length_finRange
      conv_rhs => rw [← hlen]
      refine sequentialPopKernel_stayAllEvent _ _ t₀ (by linarith) (fun h z hzh hz0 ↦ ?_)
        (List.nodup_finRange 8) z₀ (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      have heq_p := popChainSliceKernel_zero_stay_prob (by norm_num : 1 ≤ 1) s y hlam1 hlam2
        hH γ hφ_meas hφ_nn hφ_int hφ_one hμL_meas hμL_nn hμL_sum t₀ h z hzh hz0
      have hprop_eq : popDEProposalDensity γ φ (fun i ↦ (z i).1) h = q₀ := by
        ext a b; exact popDEProposalDensity_of_all_zero hH γ φ hz0 h a b
      rwa [hprop_eq] at heq_p
    let P_L := popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμL_meas hμL_nn hμL_sum z₀
    let P_id := idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one z₀
    have hetv : 2 * (P_id (stayAllEvent (List.finRange 8)) -
        P_L (stayAllEvent (List.finRange 8))) ≤ etvDist P_L P_id := by
      rw [etvDist_comm, etvDist_eq_two_mul_iSup_sub (by rw [measure_univ, measure_univ])]
      exact mul_le_mul_of_nonneg_left
        (le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦ P_id A - P_L A)
          (stayAllEvent (List.finRange 8)) (measurableSet_stayAllEvent (List.finRange 8)))
        (by norm_num)
    have hto := ENNReal.toReal_mono (etvDist_ne_top P_L P_id) hetv
    have hrpow_le : r_L ^ 8 ≤ r_id ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
    have hrpow0 : 0 ≤ r_L ^ 8 := pow_nonneg (by linarith) 8
    have hsub_enn : P_id (stayAllEvent (List.finRange 8)) -
        P_L (stayAllEvent (List.finRange 8)) = ENNReal.ofReal (r_id ^ 8 - r_L ^ 8) := by
      change idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one z₀
          (stayAllEvent (List.finRange 8)) -
        popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμL_meas hμL_nn hμL_sum z₀ (stayAllEvent (List.finRange 8)) = _
      rw [hstay_id, hstay_L, ENNReal.ofReal_sub _ hrpow0]
    rw [hsub_enn, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hrpow_le), ← tvDist] at hto
    exact htv_num.trans_le hto

/-- Existential counterexample to the literal unscaled Proposition 2 one-step bound
`\sup_z \|P_L(z, \cdot) - P(z, \cdot)\|_{\mathrm{TV}} \le \varepsilon_L` (`main.tex:1102`)
across every DE scale parameter $\gamma \in \mathbb{R}$, using both the multivariate Gaussian
innovation bridge and the literal $L$-step auxiliary ERGM kernel power formulation. -/
theorem exists_tvDist_popExchangeGibbsKernel_gt_eps (γ : ℝ) :
    ∃ (𝒴 : Type) (_ : Fintype 𝒴) (_ : Nonempty 𝒴) (_ : MeasurableSpace 𝒴)
      (_ : MeasurableSingletonClass 𝒴)
      (p H : ℕ) (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ)
      (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hH : 3 ≤ H)
      (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosDef)
      (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴)
      (_ : ∀ θ', IsMarkovKernel (K_aux θ'))
      (hK_meas : ∀ x y' : 𝒴, Measurable (fun θ' ↦ K_aux θ' x {y'}))
      (L : ℕ) (x₀ : (Fin p → ℝ) → 𝒴) (hx₀ : Measurable x₀)
      (ε_L : ℝ) (_ : 0 ≤ ε_L),
      (∀ θ', (K_aux θ').Invariant (ergmMeasure s θ')) ∧
      (∀ θ' x, tvDist ((K_aux θ' ^ L) x) (ergmMeasure s θ') ≤ ε_L) ∧
      ∃ z : Fin H → ChainState p,
        ε_L < tvDist
          (popExchangeGibbsKernel s y hlam1 hlam2 hH γ
            (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
            (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
            (measurable_auxLawFromKernel K_aux hK_meas L hx₀)
            (auxLawFromKernel_nonneg K_aux L x₀) (auxLawFromKernel_sum K_aux L x₀) z)
          (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
            (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
            (integrable_gaussianInnovationDensity hS)
            (integral_gaussianInnovationDensity_eq_one hS) z) := by
  let mS : MeasurableSpace (SimpleGraph (Fin 3)) := ⊤
  let mSing : MeasurableSingletonClass (SimpleGraph (Fin 3)) := ⟨fun _ ↦ trivial⟩
  have hmain := tvDist_popExchangeGibbsKernel_simpleGraph3_gt_eps γ
  exact ⟨SimpleGraph (Fin 3), inferInstance, inferInstance, mS, mSing, 1, 8,
    triEdgeStat, ⊤, 1, 1 / 2000000, by norm_num, by norm_num, by norm_num,
    diagSigmaMat (10 ^ 6), posDef_diagSigmaMat (by norm_num),
    fun θ' ↦ resetMixtureKernel (1 - 1 / 40) (ergmMeasure triEdgeStat θ'),
    fun θ' ↦ isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _,
    measurable_resetMixtureKernel_ergmMeasure triEdgeStat (1 / 40),
    1, fun _ ↦ ⊥, measurable_const, 1 / 20, by norm_num,
    hmain.1, hmain.2.1, ⟨fun _ ↦ (0, fun _ ↦ 2), hmain.2.2⟩⟩

/-! ### 2. Non-Contraction ($\tau(P) = 1$) of `idealPopExchangeGibbsKernel` on $\mathbb{R}^p$ -/

/-- On unbounded $\mathbb{R}^p$ ($p \ge 1$), the ideal Algorithm 1 population exchange–Gibbs kernel
always has extended Dobrushin coefficient `ennrealDobrushinCoeff P = 1`. -/
theorem ennrealDobrushinCoeff_idealPopExchangeGibbsKernel_eq_one
    {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ} (hp : 1 ≤ p)
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1) :
    ProbabilityTheory.ennrealDobrushinCoeff
      (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one) = 1 := by
  let P := idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
  refine le_antisymm (ennrealDobrushinCoeff_le_one P) ?_
  let h0 : Fin H := ⟨0, by omega⟩
  let p0 : Fin p := ⟨0, hp⟩
  let t₀ : Fin p → ℝ := fun _ ↦ 2
  let x_n : ℕ → Fin p → ℝ := fun n j ↦ if j = p0 then (2 * n : ℝ) else 0
  let z₀ : Fin H → ChainState p := fun _ ↦ (0, t₀)
  let z_n : ℕ → Fin H → ChainState p := fun n h ↦ if h = h0 then (x_n n, t₀) else (0, t₀)
  let E_n : ℕ → Set (Fin p → ℝ) := fun n ↦ {θ' | (n : ℝ) ≤ θ' p0}
  let F_n : ℕ → Set (Fin p → ℝ) := fun n ↦ {u | u p0 < -(n : ℝ)}
  let A_n : ℕ → Set (Fin H → ChainState p) := fun n ↦ {w | (w h0).1 ∈ E_n n}
  have hE_meas : ∀ n, MeasurableSet (E_n n) := fun n ↦
    measurableSet_le measurable_const (measurable_pi_apply p0)
  have hF_meas : ∀ n, MeasurableSet (F_n n) := fun n ↦
    measurableSet_lt (measurable_pi_apply p0) measurable_const
  have hA_meas : ∀ n, MeasurableSet (A_n n) := fun n ↦
    (hE_meas n).preimage (measurable_fst.comp (measurable_pi_apply h0))
  let νφ : Measure (Fin p → ℝ) := volume.withDensity (fun u ↦ ENNReal.ofReal (φ u))
  have hν_univ : νφ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nn),
      hφ_one, ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure νφ := ⟨hν_univ⟩
  have hbound_0 : ∀ n : ℕ, 1 ≤ n → P z₀ (A_n n) ≤ νφ (E_n n) := fun n hn ↦ by
    dsimp only [P]
    rw [idealPopExchangeGibbsKernel_head_apply s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        z₀ (hE_meas n)]
    change popStageOneCondKernel s y lam2 γ φ (fun θ' y' ↦ ergmProb s θ' y') h0 z₀ t₀ 0
        (E_n n) ≤ νφ (E_n n)
    rw [popStageOneCondKernel_def, genExchangeMCMCKernel_def]
    let q₀ := popDEProposalDensity γ φ (fun i ↦ (z₀ i).1) h0
    let α := fun θ θ' ↦ ENNReal.ofReal (genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀)
      q₀ (fun u v ↦ ergmProb s u v) θ θ')
    have hq_eq : q₀ = fun θ θ' ↦ φ (θ' - θ) := by
      ext θ θ'; exact popDEProposalDensity_of_all_zero hH γ φ (fun _ ↦ rfl) h0 θ θ'
    have hq_meas : Measurable (Function.uncurry q₀) := by
      rw [hq_eq]; exact hφ_meas.comp (measurable_snd.sub measurable_fst)
    have hq_nn : ∀ θ θ', 0 ≤ q₀ θ θ' := popDEProposalDensity_nonneg γ hφ_nn _ h0
    have hq_int : ∀ θ, Integrable (q₀ θ) := fun θ ↦ by
      rw [hq_eq]; exact hφ_int.comp_sub_right θ
    have hq_one : ∀ θ, ∫ θ', q₀ θ θ' = 1 :=
      integral_popDEProposalDensity_eq_one hH γ hφ_int hφ_one _ h0
    have : IsMarkovKernel (exchangeMCMCProposalKernel q₀) :=
      isMarkovKernel_exchangeMCMCProposalKernel hq_meas hq_nn hq_int hq_one
    have hα_meas : Measurable (Function.uncurry α) := ENNReal.measurable_ofReal.comp
      (measurable_genAuxExpectedAcceptProb s y (continuous_condGaussPrior lam2 t₀).measurable
        hq_meas (fun y' ↦ (continuous_ergmProb s y').measurable))
    have hm_q : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q₀ a b)) :=
      ENNReal.measurable_ofReal.comp hq_meas
    rw [acceptRejectKernel_apply' _ hα_meas (0 : Fin p → ℝ) (hE_meas n)]
    have h0not : (0 : Fin p → ℝ) ∉ E_n n := by
      simp only [E_n, mem_ofPred_eq, Pi.zero_apply, not_le]
      exact_mod_cast (by omega : (0 : ℕ) < n)
    rw [indicator_of_notMem h0not, zero_mul, add_zero, exchangeMCMCProposalKernel_def,
      proposalDensityKernel_apply volume hm_q (0 : Fin p → ℝ)]
    have hα_le : ∀ θ', α 0 θ' ≤ 1 := fun θ' ↦ ENNReal.ofReal_le_one.mpr
      (genAuxExpectedAcceptProb_le_one s y (condGaussPrior lam2 t₀) q₀
        (fun a b ↦ (ergmProb_pos s a b).le) (fun a ↦ sum_ergmProb s a) 0 θ')
    calc ∫⁻ θ' in E_n n, α 0 θ' ∂(volume.withDensity (fun θ' ↦ ENNReal.ofReal (q₀ 0 θ')))
      _ ≤ ∫⁻ _ in E_n n, (1 : ℝ≥0∞) ∂(volume.withDensity (fun θ' ↦ ENNReal.ofReal (q₀ 0 θ'))) :=
          setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun θ' _ ↦ hα_le θ')
      _ = (volume.withDensity (fun θ' ↦ ENNReal.ofReal (q₀ 0 θ'))) (E_n n) := by
          rw [setLIntegral_const, one_mul]
      _ = νφ (E_n n) := by
          rw [withDensity_apply _ (hE_meas n), withDensity_apply _ (hE_meas n)]
          refine setLIntegral_congr_fun (hE_meas n) fun θ' _ ↦ ?_
          rw [hq_eq]
          dsimp only
          rw [sub_zero]
  have hbound_n : ∀ n : ℕ, P (z_n n) (A_n n)ᶜ ≤ νφ (F_n n) := fun n ↦ by
    dsimp only [P]
    have hcompl_eq : (A_n n)ᶜ = {w : Fin H → ChainState p | (w h0).1 ∈ (E_n n)ᶜ} := rfl
    rw [hcompl_eq, idealPopExchangeGibbsKernel_head_apply s y hlam1 hlam2 hH γ hφ_meas hφ_nn
      hφ_int hφ_one (z_n n) (hE_meas n).compl]
    have hznh0 : z_n n h0 = (x_n n, t₀) := by simp [z_n]
    have hznh_other : ∀ i ≠ h0, (z_n n i).1 = 0 := fun i hi ↦ by simp [z_n, hi]
    rw [hznh0, popStageOneCondKernel_def, genExchangeMCMCKernel_def]
    let q_n := popDEProposalDensity γ φ (fun i ↦ (z_n n i).1) h0
    let α := fun θ θ' ↦ ENNReal.ofReal (genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀)
      q_n (fun u v ↦ ergmProb s u v) θ θ')
    have hq_eq : q_n = fun θ θ' ↦ φ (θ' - θ) := by
      ext θ θ'
      dsimp only [q_n]
      rw [popDEProposalDensity_def]
      have hconst : ∀ q ∈ admissiblePairs H h0,
          φ (θ' - θ - γ • ((z_n n q.1).1 - (z_n n q.2).1)) = φ (θ' - θ) := fun q hq ↦ by
        rw [mem_admissiblePairs] at hq
        simp [hznh_other q.1 hq.2.1, hznh_other q.2 hq.2.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀
          (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (admissiblePairs_nonempty hH h0)).ne'),
        one_mul]
    have hq_meas : Measurable (Function.uncurry q_n) := by
      rw [hq_eq]; exact hφ_meas.comp (measurable_snd.sub measurable_fst)
    have hq_nn : ∀ θ θ', 0 ≤ q_n θ θ' := popDEProposalDensity_nonneg γ hφ_nn _ h0
    have hq_int : ∀ θ, Integrable (q_n θ) := fun θ ↦ by
      rw [hq_eq]; exact hφ_int.comp_sub_right θ
    have hq_one : ∀ θ, ∫ θ', q_n θ θ' = 1 :=
      integral_popDEProposalDensity_eq_one hH γ hφ_int hφ_one _ h0
    have : IsMarkovKernel (exchangeMCMCProposalKernel q_n) :=
      isMarkovKernel_exchangeMCMCProposalKernel hq_meas hq_nn hq_int hq_one
    have hα_meas : Measurable (Function.uncurry α) := ENNReal.measurable_ofReal.comp
      (measurable_genAuxExpectedAcceptProb s y (continuous_condGaussPrior lam2 t₀).measurable
        hq_meas (fun y' ↦ (continuous_ergmProb s y').measurable))
    have hm_q : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_n a b)) :=
      ENNReal.measurable_ofReal.comp hq_meas
    rw [acceptRejectKernel_apply' _ hα_meas (x_n n) (hE_meas n).compl]
    have hxnot : x_n n ∉ (E_n n)ᶜ := by
      simp only [mem_compl_iff, E_n, mem_ofPred_eq, not_not, x_n, ↓reduceIte]
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    rw [indicator_of_notMem hxnot, zero_mul, add_zero, exchangeMCMCProposalKernel_def,
      proposalDensityKernel_apply volume hm_q (x_n n)]
    have hα_le : ∀ θ', α (x_n n) θ' ≤ 1 := fun θ' ↦ ENNReal.ofReal_le_one.mpr
      (genAuxExpectedAcceptProb_le_one s y (condGaussPrior lam2 t₀) q_n
        (fun a b ↦ (ergmProb_pos s a b).le) (fun a ↦ sum_ergmProb s a) (x_n n) θ')
    calc ∫⁻ θ' in (E_n n)ᶜ, α (x_n n) θ'
          ∂(volume.withDensity (fun θ' ↦ ENNReal.ofReal (q_n (x_n n) θ')))
      _ ≤ ∫⁻ _ in (E_n n)ᶜ, (1 : ℝ≥0∞)
            ∂(volume.withDensity (fun θ' ↦ ENNReal.ofReal (q_n (x_n n) θ'))) :=
          setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun θ' _ ↦ hα_le θ')
      _ = ∫⁻ θ' in (E_n n)ᶜ, ENNReal.ofReal (φ (θ' - x_n n)) ∂volume := by
          rw [setLIntegral_const, one_mul, withDensity_apply _ (hE_meas n).compl]
          refine setLIntegral_congr_fun (hE_meas n).compl fun θ' _ ↦ ?_
          rw [hq_eq]
      _ = νφ (F_n n) := by
          have hpre : (E_n n)ᶜ = (fun θ' : Fin p → ℝ ↦ θ' - x_n n) ⁻¹' F_n n := by
            ext θ'
            simp only [mem_compl_iff, E_n, F_n, mem_ofPred_eq, not_le, mem_preimage, Pi.sub_apply,
              x_n, ↓reduceIte]
            constructor <;> intro h <;> linarith
          have hmp :=
            MeasureTheory.measurePreserving_sub_right (volume : Measure (Fin p → ℝ)) (x_n n)
          have hemb : MeasurableEmbedding (fun θ' : Fin p → ℝ ↦ θ' - x_n n) :=
            (MeasurableEquiv.subRight (x_n n)).measurableEmbedding
          rw [hpre, hmp.setLIntegral_comp_preimage_emb hemb (fun u ↦ ENNReal.ofReal (φ u))
            (F_n n), withDensity_apply _ (hF_meas n)]
  have hE_tendsto : Tendsto (fun n : ℕ ↦ νφ (E_n n)) atTop (𝓝 0) := by
    have hinter : ⋂ n : ℕ, E_n n = ∅ := by
      ext u
      simp only [mem_iInter, E_n, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact exists_nat_gt (u p0)
    have hanti : Antitone E_n := by
      intro m n hmn u hu
      simp only [E_n, mem_ofPred_eq] at hu ⊢
      exact le_trans (Nat.cast_le.mpr hmn) hu
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top νφ _⟩
    rw [hinter, measure_empty] at ht
    exact ht
  have hF_tendsto : Tendsto (fun n : ℕ ↦ νφ (F_n n)) atTop (𝓝 0) := by
    have hinter : ⋂ n : ℕ, F_n n = ∅ := by
      ext u
      simp only [mem_iInter, F_n, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨N, hN⟩ := exists_nat_gt (-u p0)
      exact ⟨N, by linarith⟩
    have hanti : Antitone F_n := by
      intro m n hmn u hu
      simp only [F_n, mem_ofPred_eq] at hu ⊢
      exact lt_of_lt_of_le hu (neg_le_neg (Nat.cast_le.mpr hmn))
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hF_meas n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top νφ _⟩
    rw [hinter, measure_empty] at ht
    exact ht
  have hstep : ∀ᶠ n : ℕ in atTop,
      1 ≤ νφ (E_n n) + ProbabilityTheory.ennrealDobrushinCoeff P + νφ (F_n n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    calc (1 : ℝ≥0∞)
      _ = P (z_n n) univ := (measure_univ (μ := P (z_n n))).symm
      _ = P (z_n n) (A_n n) + P (z_n n) (A_n n)ᶜ :=
          (measure_add_measure_compl (hA_meas n)).symm
      _ ≤ (P z₀ (A_n n) + ProbabilityTheory.ennrealDobrushinCoeff P) + P (z_n n) (A_n n)ᶜ :=
          add_le_add (apply_le_add_ennrealDobrushinCoeff P (z_n n) z₀ (hA_meas n)) le_rfl
      _ ≤ (νφ (E_n n) + ProbabilityTheory.ennrealDobrushinCoeff P) + νφ (F_n n) := by
          gcongr
          · exact hbound_0 n hn
          · exact hbound_n n
  have hlim : Tendsto (fun n : ℕ ↦
      νφ (E_n n) + ProbabilityTheory.ennrealDobrushinCoeff P + νφ (F_n n)) atTop
      (𝓝 (0 + ProbabilityTheory.ennrealDobrushinCoeff P + 0)) :=
    (hE_tendsto.add_const _).add hF_tendsto
  simpa only [zero_add, add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds hlim hstep

/-- Real-valued Dobrushin contraction coefficient of the ideal Algorithm 1 population
exchange–Gibbs kernel on unbounded $\mathbb{R}^p$ ($p \ge 1$) is identically `1`, showing that
$\tau(P) < 1$ never holds on the unbounded state space. -/
theorem dobrushinCoeff_idealPopExchangeGibbsKernel_eq_one
    {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ} (hp : 1 ≤ p)
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1) :
    ProbabilityTheory.dobrushinCoeff
      (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one) = 1 := by
  rw [ProbabilityTheory.dobrushinCoeff_def,
    ennrealDobrushinCoeff_idealPopExchangeGibbsKernel_eq_one hp s y hlam1 hlam2 hH γ
      hφ_meas hφ_nn hφ_int hφ_one,
    ENNReal.toReal_one]

/-- Specialization of `dobrushinCoeff_idealPopExchangeGibbsKernel_eq_one` to Algorithm 1 with
multivariate Gaussian innovation $\epsilon \sim N_p(0, S)$ (`gaussianInnovationDensity S`). -/
theorem dobrushinCoeff_idealPopExchangeGibbsKernel_gaussian_eq_one
    {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ} (hp : 1 ≤ p)
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ProbabilityTheory.dobrushinCoeff
      (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
        (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
        (integrable_gaussianInnovationDensity hS)
        (integral_gaussianInnovationDensity_eq_one hS)) = 1 :=
  dobrushinCoeff_idealPopExchangeGibbsKernel_eq_one hp s y hlam1 hlam2 hH γ
    (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
    (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)

/-- Non-contraction corollary on unbounded $\mathbb{R}^p$ ($p \ge 1$): the Dobrushin contraction
hypothesis $\tau(P) < 1$ never holds for `idealPopExchangeGibbsKernel`. -/
theorem not_dobrushinCoeff_idealPopExchangeGibbsKernel_lt_one
    {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ} (hp : 1 ≤ p)
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1) :
    ¬ ProbabilityTheory.dobrushinCoeff
        (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one) < 1 := by
  rw [dobrushinCoeff_idealPopExchangeGibbsKernel_eq_one hp s y hlam1 hlam2 hH γ
    hφ_meas hφ_nn hφ_int hφ_one]
  exact lt_irrefl 1

/-! ### 3. Joint Non-Vacuity Witness for Dobrushin Stationary Perturbation ($\tau(P) < 1$) -/

/-- Joint non-vacuity and equality witness for the Dobrushin stationary-law perturbation bound on
`Fin 3 → ChainState 1` using the $3$-chain product ERGM augmented posterior `Π_H` of
`triEdgeStat` on `SimpleGraph (Fin 3)` and Doeblin reset-mixture kernels `P`, `P_L`: all standing
hypotheses (`IsProbabilityMeasure PiH`, `IsProbabilityMeasure PiL`, `P.Invariant PiH`,
`P_L.Invariant PiL`, `dobrushinCoeff P < 1`, `∀ z, tvDist (P_L z) (P z) ≤ 1 / 10`) hold
jointly with `0 < tvDist PiL PiH` and `tvDist PiL PiH = (1 / 10) / (1 - dobrushinCoeff P)`. -/
theorem exists_stationary_perturbation_doeblin_witness :
    let μ₀ := ergmAugPosteriorMeasure triEdgeStat (⊤ : SimpleGraph (Fin 3)) 1 1
    let PiH : Measure (Fin 3 → ChainState 1) := Measure.pi fun _ ↦ μ₀
    let z₀ : Fin 3 → ChainState 1 := fun _ ↦ (0, fun _ ↦ 2)
    let PiL : Measure (Fin 3 → ChainState 1) :=
      ENNReal.ofReal (9 / 10) • PiH + ENNReal.ofReal (1 / 10) • Measure.dirac z₀
    let P : Kernel (Fin 3 → ChainState 1) (Fin 3 → ChainState 1) :=
      ProbabilityTheory.resetMixtureKernel (1 / 2) PiH
    let P_L : Kernel (Fin 3 → ChainState 1) (Fin 3 → ChainState 1) :=
      ProbabilityTheory.resetMixtureKernel (1 / 2) PiL
    IsProbabilityMeasure PiH ∧
    IsProbabilityMeasure PiL ∧
    ProbabilityTheory.IsMarkovKernel P ∧
    ProbabilityTheory.IsMarkovKernel P_L ∧
    P.Invariant PiH ∧
    P_L.Invariant PiL ∧
    ProbabilityTheory.dobrushinCoeff P = 1 / 2 ∧
    ProbabilityTheory.dobrushinCoeff P < 1 ∧
    (∀ z, tvDist (P_L z) (P z) ≤ 1 / 10) ∧
    0 < tvDist PiL PiH ∧
    tvDist PiL PiH = (1 / 10) / (1 - ProbabilityTheory.dobrushinCoeff P) := by
  let μ₀ := ergmAugPosteriorMeasure triEdgeStat (⊤ : SimpleGraph (Fin 3)) 1 1
  let PiH : Measure (Fin 3 → ChainState 1) := Measure.pi fun _ ↦ μ₀
  let z₀ : Fin 3 → ChainState 1 := fun _ ↦ (0, fun _ ↦ 2)
  let PiL : Measure (Fin 3 → ChainState 1) :=
    ENNReal.ofReal (9 / 10) • PiH + ENNReal.ofReal (1 / 10) • Measure.dirac z₀
  let P : Kernel (Fin 3 → ChainState 1) (Fin 3 → ChainState 1) :=
    ProbabilityTheory.resetMixtureKernel (1 / 2) PiH
  let P_L : Kernel (Fin 3 → ChainState 1) (Fin 3 → ChainState 1) :=
    ProbabilityTheory.resetMixtureKernel (1 / 2) PiL
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_ergmAugPosteriorMeasure triEdgeStat ⊤ zero_lt_one zero_lt_one
  have hPiH_prob : IsProbabilityMeasure PiH := inferInstance
  have hPiL_univ : PiL univ = 1 := by
    simp only [PiL, add_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  have hPiL_prob : IsProbabilityMeasure PiL := ⟨hPiL_univ⟩
  have hP_markov : ProbabilityTheory.IsMarkovKernel P :=
    ProbabilityTheory.isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) PiH
  have hPL_markov : ProbabilityTheory.IsMarkovKernel P_L :=
    ProbabilityTheory.isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) PiL
  have hP_inv : P.Invariant PiH :=
    ProbabilityTheory.invariant_resetMixtureKernel (by norm_num) (by norm_num) PiH
  have hPL_inv : P_L.Invariant PiL :=
    ProbabilityTheory.invariant_resetMixtureKernel (by norm_num) (by norm_num) PiL
  have hτ : ProbabilityTheory.dobrushinCoeff P = 1 / 2 := by
    rw [ProbabilityTheory.dobrushinCoeff_resetMixtureKernel (by norm_num) (by norm_num) PiH]
    norm_num
  have hPiL_le : ∀ B : Set (Fin 3 → ChainState 1),
      PiL B ≤ PiH B + ENNReal.ofReal (1 / 10) := fun B ↦ by
    dsimp only [PiL]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : ENNReal.ofReal (9 / 10) * PiH B ≤ PiH B :=
      mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by norm_num))
    have h2 : ENNReal.ofReal (1 / 10) * Measure.dirac z₀ B ≤ ENNReal.ofReal (1 / 10) :=
      mul_le_of_le_one_right' prob_le_one
    exact add_le_add h1 h2
  have hPL_tv : ∀ z, tvDist (P_L z) (P z) ≤ 1 / 10 := fun z ↦ by
    have hetv : etvDist (P_L z) (P z) ≤ 2 * ENNReal.ofReal (1 / 20) := by
      rw [etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])]
      intro B _
      simp only [P_L, P, ProbabilityTheory.resetMixtureKernel_apply']
      have hB : ENNReal.ofReal (1 / 2) * PiL B ≤
          ENNReal.ofReal (1 / 2) * PiH B + ENNReal.ofReal (1 / 20) := by
        calc ENNReal.ofReal (1 / 2) * PiL B
          _ ≤ ENNReal.ofReal (1 / 2) * (PiH B + ENNReal.ofReal (1 / 10)) :=
              mul_le_mul_of_nonneg_left (hPiL_le B) zero_le
          _ = ENNReal.ofReal (1 / 2) * PiH B +
                ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 10) := mul_add _ _ _
          _ = ENNReal.ofReal (1 / 2) * PiH B + ENNReal.ofReal (1 / 20) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      calc ENNReal.ofReal (1 - 1 / 2) * Measure.dirac z B + ENNReal.ofReal (1 / 2) * PiL B
        _ ≤ ENNReal.ofReal (1 - 1 / 2) * Measure.dirac z B +
              (ENNReal.ofReal (1 / 2) * PiH B + ENNReal.ofReal (1 / 20)) := by gcongr
        _ = ENNReal.ofReal (1 - 1 / 2) * Measure.dirac z B + ENNReal.ofReal (1 / 2) * PiH B +
              ENNReal.ofReal (1 / 20) := (add_assoc _ _ _).symm
    rw [tvDist]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      hetv).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num)
  have hPiH_sing : PiH {z₀} = 0 := by
    have hvol0 : (volume : Measure (ChainState 1)) {(0, fun _ ↦ (2 : ℝ))} = 0 := by
      have hprod : ({(0, fun _ ↦ (2 : ℝ))} : Set (ChainState 1)) =
          {(0 : Fin 1 → ℝ)} ×ˢ {fun _ : Fin 1 ↦ (2 : ℝ)} := by
        ext q; simp [Prod.ext_iff]
      rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, volume_pi, Measure.pi_singleton,
        Fin.prod_univ_one, Real.volume_singleton, zero_mul]
    have hμ0 : μ₀ {(0, fun _ ↦ (2 : ℝ))} = 0 := by
      dsimp only [μ₀]
      rw [ergmAugPosteriorMeasure_def, withDensity_apply _ (measurableSet_singleton _)]
      exact setLIntegral_measure_zero _ _ hvol0
    dsimp only [PiH]
    rw [Measure.pi_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) hμ0
  have hPiL_sing : PiL {z₀} = ENNReal.ofReal (1 / 10) := by
    simp only [PiL, add_apply, smul_apply, smul_eq_mul,
      hPiH_sing, mul_zero, zero_add, Measure.dirac_apply' _ (measurableSet_singleton z₀),
      indicator_of_mem (mem_singleton z₀), Pi.one_apply, mul_one]
  have htv_upper : tvDist PiL PiH ≤ 1 / 5 := by
    have hetv : etvDist PiL PiH ≤ 2 * ENNReal.ofReal (1 / 10) := by
      rw [etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])]
      intro B _; exact hPiL_le B
    rw [tvDist]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      hetv).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num)
  have htv_lower : 1 / 5 ≤ tvDist PiL PiH := by
    have hetv : 2 * (PiL {z₀} - PiH {z₀}) ≤ etvDist PiL PiH := by
      rw [etvDist_eq_two_mul_iSup_sub (by rw [measure_univ, measure_univ])]
      exact mul_le_mul_of_nonneg_left
        (le_iSup₂ (f := fun B (_ : MeasurableSet B) ↦ PiL B - PiH B)
          {z₀} (measurableSet_singleton z₀)) (by norm_num)
    rw [hPiL_sing, hPiH_sing, tsub_zero] at hetv
    have hto := ENNReal.toReal_mono (etvDist_ne_top PiL PiH) hetv
    rw [← tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by norm_num)] at hto
    linarith
  have htv_eq : tvDist PiL PiH = 1 / 5 := le_antisymm htv_upper htv_lower
  refine ⟨hPiH_prob, hPiL_prob, hP_markov, hPL_markov, hP_inv, hPL_inv, hτ, by linarith, hPL_tv,
    by linarith, ?_⟩
  rw [htv_eq, hτ]
  norm_num

end Papers.arxiv_2608_25280

end
