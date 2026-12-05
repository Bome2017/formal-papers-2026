module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.UniformLLN

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential Posterior Decay, Posterior Consistency, and Identifiability

Formalization of Section 3.1 and the
specification/identifiability definitions
of Johannes Milz, Alexander Shapiro, and Enlu Zhou,
*Stochastic Optimal Control with Side Information and Bayesian Learning* (`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.sublevelV`, `Papers.arxiv_2602_22047.superlevelU`,
  `Papers.arxiv_2602_22047.kappa`, `Papers.arxiv_2602_22047.kappa_pos`: sublevel/superlevel
  neighborhoods of $\Theta^*$ and positivity of the Lebesgue volume
  $\kappa(\beta) = \int_{U_{\beta/2}} \mathrm{d}\theta$.
* `Papers.arxiv_2602_22047.ae_eventually_iSup_postDensityN_le`: exponential decay of the
  posterior density outside neighborhoods of $\Theta^*$.
* `Papers.arxiv_2602_22047.ae_tendsto_postMeasureN_dist_ge`,
  `Papers.arxiv_2602_22047.ae_tendsto_postMeasureN_ball_compl_of_singleton`: posterior
  consistency $\mathrm{dist}(\theta_N, \Theta^*) \xrightarrow{\mathsf{P}_N} 0$ and
  $\theta_N \xrightarrow{\mathsf{P}_N} \theta^*$ in the singleton case, $\mathbb{P}^*$-almost
  surely.
* `Papers.arxiv_2602_22047.IsCorrectlySpecified`, `Papers.arxiv_2602_22047.IsIdentifiableAt`,
  `Papers.arxiv_2602_22047.SpecAndIdentAssumptions`: correct specification and identifiability
  definitions.
* `Papers.arxiv_2602_22047.thetaStarSet_eq_singleton_of_identifiable`: collapse $\Theta^* =
  \{\theta^*\}$ under correct specification and identifiability.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* `\label{lem:exp-decay}` (line 813): `sublevelV`, `superlevelU`, `kappa`, `kappa_pos`,
  `ae_eventually_iSup_postDensityN_le`.
* `\label{thm:consistency}` (line 835): `ae_tendsto_postMeasureN_dist_ge`,
  `ae_tendsto_postMeasureN_ball_compl_of_singleton`.
* `\label{def-cor}` (line 874), `\label{assume:infinite-horizon-1}` (line 913):
  `IsCorrectlySpecified`, `IsIdentifiableAt`, `SpecAndIdentAssumptions`,
  `thetaStarSet_eq_singleton_of_identifiable`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2602_22047

/-! ### 1. Exponential Decay Away from $\Theta^*$ -/

section ExponentialDecay

variable {dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]

/-- The sublevel exterior $V_\varepsilon = \{\theta \in \Theta : \lambda(\theta^*) -
\lambda(\theta) \ge \varepsilon\}$. -/
def sublevelV (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (psi : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) (eps : ℝ) :
    Set (EuclideanSpace ℝ (Fin dTheta)) :=
  {θ ∈ Theta | eps ≤ psi thetaStar - psi θ}

/-- The superlevel neighborhood $U_\varepsilon = \Theta \setminus V_\varepsilon =
\{\theta \in \Theta : \lambda(\theta^*) - \lambda(\theta) < \varepsilon\}$. -/
def superlevelU (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (psi : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) (eps : ℝ) :
    Set (EuclideanSpace ℝ (Fin dTheta)) :=
  {θ ∈ Theta | psi thetaStar - psi θ < eps}

/-- The Lebesgue volume $\kappa(\beta) = \int_{U_{\beta/2}} \mathrm{d}\theta$. -/
def kappa (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (psi : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) (beta : ℝ) : ℝ :=
  volume.real (superlevelU Theta psi thetaStar (beta / 2))

lemma superlevelU_subset_theta (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (psi : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) (eps : ℝ) :
    superlevelU Theta psi thetaStar eps ⊆ Theta :=
  fun _ h ↦ h.1

lemma sublevelV_subset_theta (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (psi : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) (eps : ℝ) :
    sublevelV Theta psi thetaStar eps ⊆ Theta :=
  fun _ h ↦ h.1

lemma theta_diff_sublevelV_eq_superlevelU (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (psi : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) (eps : ℝ) :
    Theta \ sublevelV Theta psi thetaStar eps = superlevelU Theta psi thetaStar eps := by
  ext θ
  simp only [Set.mem_sdiff, sublevelV, superlevelU, Set.mem_ofPred_eq, not_and, not_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

lemma measurableSet_superlevelU {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (hTheta : MeasurableSet Theta) {psi : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hpsi_cont : ContinuousOn psi Theta) (thetaStar : EuclideanSpace ℝ (Fin dTheta)) (eps : ℝ) :
    MeasurableSet (superlevelU Theta psi thetaStar eps) := by
  have hopen : IsOpen (Subtype.val ⁻¹' {θ | psi thetaStar - psi θ < eps} : Set Theta) := by
    change IsOpen {b : Theta | psi thetaStar - (Theta.domRestrict psi) b < eps}
    exact isOpen_lt (continuous_const.sub hpsi_cont.domRestrict) continuous_const
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen
  have heq : superlevelU Theta psi thetaStar eps = Theta ∩ U := by
    ext θ
    simp only [superlevelU, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hθ, hlt⟩
      have hmem : (⟨θ, hθ⟩ : Theta) ∈ Subtype.val ⁻¹' U := by rw [hU_eq]; exact hlt
      exact ⟨hθ, hmem⟩
    · rintro ⟨hθ, hU⟩
      have hmem : (⟨θ, hθ⟩ : Theta) ∈
          (Subtype.val ⁻¹' {θ' | psi thetaStar - psi θ' < eps} : Set Theta) := by
        rw [← hU_eq]; exact hU
      exact ⟨hθ, hmem⟩
  rw [heq]
  exact hTheta.inter hU_open.measurableSet

lemma measurableSet_sublevelV {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (hTheta : MeasurableSet Theta) {psi : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hpsi_cont : ContinuousOn psi Theta) (thetaStar : EuclideanSpace ℝ (Fin dTheta)) (eps : ℝ) :
    MeasurableSet (sublevelV Theta psi thetaStar eps) := by
  have heq : sublevelV Theta psi thetaStar eps = Theta \ superlevelU Theta psi thetaStar eps := by
    rw [← theta_diff_sublevelV_eq_superlevelU]
    ext θ
    simp only [Set.mem_sdiff, sublevelV, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact hTheta.diff (measurableSet_superlevelU hTheta hpsi_cont thetaStar eps)

/-- Positivity of $\kappa(\beta) = \int_{U_{\beta/2}} \mathrm{d}\theta > 0$ when $\Theta$ is
convex and compact with nonempty interior, $\theta^* \in \Theta$, $\lambda$ is continuous on
$\Theta$, and $\beta > 0$. -/
theorem kappa_pos
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (hTheta_conv : Convex ℝ Theta)
    (hTheta_compact : IsCompact Theta)
    (hTheta_int : (interior Theta).Nonempty)
    {psi : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hpsi_cont : ContinuousOn psi Theta)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hthetaStar_mem : thetaStar ∈ Theta)
    {beta : ℝ} (hbeta : 0 < beta) :
    0 < kappa Theta psi thetaStar beta := by
  obtain ⟨x₀, hx₀_int⟩ := hTheta_int
  have hx₀_nhds : Theta ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀_int
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hx₀_nhds
  have hcont_within : ContinuousWithinAt psi Theta thetaStar :=
    hpsi_cont.continuousWithinAt hthetaStar_mem
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp hcont_within (beta / 2) (half_pos hbeta)
  have hM_pos : 0 < dist x₀ thetaStar + r := by positivity
  let t : ℝ := min 1 (δ / (2 * (dist x₀ thetaStar + r)))
  have ht_pos : 0 < t := by positivity
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_mul_lt : t * (dist x₀ thetaStar + r) < δ := by
    have ht_le : t ≤ δ / (2 * (dist x₀ thetaStar + r)) := min_le_right _ _
    have h1 : t * (dist x₀ thetaStar + r) ≤ δ / 2 := by
      calc
        t * (dist x₀ thetaStar + r)
          ≤ (δ / (2 * (dist x₀ thetaStar + r))) * (dist x₀ thetaStar + r) :=
            mul_le_mul_of_nonneg_right ht_le hM_pos.le
        _ = δ / 2 := by field_simp [hM_pos.ne']
    linarith
  let z : EuclideanSpace ℝ (Fin dTheta) := (1 - t) • thetaStar + t • x₀
  have hball_sub : Metric.ball z (t * r) ⊆ superlevelU Theta psi thetaStar (beta / 2) := by
    intro w hw
    have hw_dist : dist w z < t * r := Metric.mem_ball.mp hw
    let y : EuclideanSpace ℝ (Fin dTheta) := x₀ + t⁻¹ • (w - z)
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hy_sub : y - x₀ = t⁻¹ • (w - z) := by
        dsimp only [y]
        abel
      rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      rw [dist_eq_norm] at hw_dist
      calc
        t⁻¹ * ‖w - z‖ < t⁻¹ * (t * r) :=
          mul_lt_mul_of_pos_left hw_dist (inv_pos.mpr ht_pos)
        _ = r := by field_simp [ht_pos.ne']
    have hy_Theta : y ∈ Theta := hr_sub hy_ball
    have hw_eq : (1 - t) • thetaStar + t • y = w := by
      dsimp only [y, z]
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      abel
    have hw_Theta : w ∈ Theta := by
      rw [← hw_eq]
      exact hTheta_conv hthetaStar_mem hy_Theta (sub_nonneg.mpr ht_le_one) ht_pos.le
        (sub_add_cancel 1 t)
    have hw_dist_star : dist w thetaStar < δ := by
      have hw_sub : w - thetaStar = t • (y - thetaStar) := by
        rw [← hw_eq]
        module
      rw [dist_eq_norm, hw_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hy_dist_star : ‖y - thetaStar‖ < dist x₀ thetaStar + r := by
        calc
          ‖y - thetaStar‖ = dist y thetaStar := (dist_eq_norm y thetaStar).symm
          _ ≤ dist y x₀ + dist x₀ thetaStar := dist_triangle y x₀ thetaStar
          _ < r + dist x₀ thetaStar := add_lt_add_left (Metric.mem_ball.mp hy_ball) _
          _ = dist x₀ thetaStar + r := add_comm _ _
      calc
        t * ‖y - thetaStar‖ < t * (dist x₀ thetaStar + r) :=
          mul_lt_mul_of_pos_left hy_dist_star ht_pos
        _ < δ := ht_mul_lt
    have hpsi_lt : psi thetaStar - psi w < beta / 2 := by
      have hdist_psi : dist (psi w) (psi thetaStar) < beta / 2 := hδ hw_Theta hw_dist_star
      rw [Real.dist_eq] at hdist_psi
      linarith [neg_le_abs (psi w - psi thetaStar)]
    exact ⟨hw_Theta, hpsi_lt⟩
  have hball_pos : 0 < volume (Metric.ball z (t * r)) :=
    Metric.measure_ball_pos volume z (mul_pos ht_pos hr_pos)
  have hle : volume (Metric.ball z (t * r)) ≤
      volume (superlevelU Theta psi thetaStar (beta / 2)) :=
    measure_mono hball_sub
  have hU_ne_top : volume (superlevelU Theta psi thetaStar (beta / 2)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (superlevelU_subset_theta Theta psi thetaStar (beta / 2)))
      hTheta_compact.measure_lt_top).ne
  rw [kappa, Measure.real_def]
  exact ENNReal.toReal_pos (lt_of_lt_of_le hball_pos hle).ne' hU_ne_top

omit [Fintype H] [DecidableEq H] in
private lemma prod_density_eq_exp_empLogLik
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf_pos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, 0 < f h θ ξ)
    {xi : ℕ → EuclideanSpace ℝ (Fin dXi)} (hxi : ∀ i, xi i ∈ Xi)
    (eta : ℕ → H) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) :
    (∏ i ∈ Finset.range N, f (eta i) θ (xi i)) =
      Real.exp ((N : ℝ) * empLogLik f xi eta N θ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empLogLik_def, mul_inv_cancel_left₀ hN_ne, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.exp_log (hf_pos (eta i) (xi i) (hxi i) θ hθ)]

lemma ae_trueProcessLaw_obs_regular
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta_init : H) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      (∀ i : ℕ, (ω i).1 ∈ Xi) ∧ (∀ i : ℕ, varpi (ω i).2 (ω (i + 1)).2 ≠ 0) := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by
    rw [contextKernel_def]; infer_instance
  have _ : ∀ idx : H × ℕ, IsProbabilityMeasure (condRandMeasure Xi q idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq idx.1
  generalize hP_H : markovChainLaw (Measure.dirac eta_init) (contextKernel hw) = P_H
  generalize hP_grid : Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1) = P_grid
  have _ : IsProbabilityMeasure P_H := by rw [← hP_H]; infer_instance
  have _ : IsProbabilityMeasure P_grid := by rw [← hP_grid]; infer_instance
  have hlaw_eq : trueProcessLaw Xi q hw eta_init = (P_H.prod P_grid).map realizePath := by
    rw [← hP_H, ← hP_grid]; rfl
  have hae_xi : ∀ᵐ ξ_grid ∂P_grid, ∀ h : H, ∀ k : ℕ, ξ_grid (h, k) ∈ Xi := by
    rw [ae_all_iff]; intro h
    rw [ae_all_iff]; intro k
    have hmap_eval : P_grid.map (fun ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin dXi) ↦
        ξ_grid (h, k)) = condRandMeasure Xi q h := by
      rw [← hP_grid]
      exact Measure.infinitePi_map_eval _ (h, k)
    have hae_eval : ∀ᵐ ξ ∂(P_grid.map fun ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin dXi) ↦
        ξ_grid (h, k)), ξ ∈ Xi := by
      rw [hmap_eval, condRandMeasure_def, ae_withDensity_iff (hq.1 h).ennreal_ofReal]
      filter_upwards [ae_restrict_mem hXi] with ξ hξ _
      exact hξ
    exact ae_of_ae_map (measurable_pi_apply (h, k)).aemeasurable hae_eval
  have hae_eta : ∀ᵐ η ∂P_H, ∀ i : ℕ, varpi (η i) (η (i + 1)) ≠ 0 := by
    rw [ae_all_iff]; intro i
    have h_pair : ∀ h h' : H, varpi h h' = 0 → ∀ᵐ η ∂P_H, ¬ (η i = h ∧ η (i + 1) = h') := by
      intro h h' hw0
      simp only [ae_iff, Classical.not_not]
      have hset : {η : ℕ → H | η i = h ∧ η (i + 1) = h'} =
          (fun η : ℕ → H ↦ (η i, η (i + 1))) ⁻¹' {(h, h')} := by
        ext η; simp
      rw [hset, ← Measure.map_apply (measurable_pi_apply i |>.prodMk (measurable_pi_apply (i + 1)))
        (measurableSet_singleton (h, h')), ← hP_H,
        TauCeti.Probability.markovChainLaw_map_pair_succ,
        Measure.compProd_apply (measurableSet_singleton (h, h'))]
      have hsec (a : H) : Prod.mk a ⁻¹' ({(h, h')} : Set (H × H)) =
          if a = h then {h'} else ∅ := by
        ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        split_ifs with ha <;> simp [ha]
      simp_rw [hsec]
      rw [lintegral_eq_zero_iff (by fun_prop)]
      refine ae_of_all _ fun a ↦ ?_
      dsimp only
      split_ifs with ha
      · subst ha
        rw [Pi.zero_apply, contextKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
          ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]
        exact (coe_toRowStochastic_apply hw a h').trans hw0
      · simp
    have hfin : ∀ᵐ η ∂P_H, ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : H × H ↦ varpi p.1 p.2 = 0), ¬ (η i = p.1 ∧ η (i + 1) = p.2) := by
      rw [eventually_all_finset]
      rintro ⟨h, h'⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      exact h_pair h h' hp
    filter_upwards [hfin] with η hη hw0
    exact hη (η i, η (i + 1)) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hw0⟩) ⟨rfl, rfl⟩
  have hmeas_varpi_pair : Measurable (fun p : H × H ↦ varpi p.1 p.2) :=
    measurable_of_countable _
  have hmeas_ev : MeasurableSet {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H |
      (∀ i : ℕ, (ω i).1 ∈ Xi) ∧ (∀ i : ℕ, varpi (ω i).2 (ω (i + 1)).2 ≠ 0)} := by
    convert (MeasurableSet.iInter fun i ↦
        hXi.preimage (measurable_fst.comp (measurable_pi_apply i))).inter
      (MeasurableSet.iInter fun i ↦
        (measurableSet_singleton (0 : ℝ)).compl.preimage
          (hmeas_varpi_pair.comp ((measurable_snd.comp (measurable_pi_apply i)).prodMk
            (measurable_snd.comp (measurable_pi_apply (i + 1)))))) using 1
    ext ω; simp
  rw [hlaw_eq, ae_map_iff measurable_realizePath.aemeasurable hmeas_ev]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_eta,
    Measure.quasiMeasurePreserving_snd.ae hae_xi] with p hη hξ
  exact ⟨fun i ↦ hξ _ _, fun i ↦ hη i⟩

private lemma bddAbove_postDensityN_image
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    {xi : ℕ → EuclideanSpace ℝ (Fin dXi)} (hxi : ∀ i, xi i ∈ Xi)
    (eta : ℕ → H) (N : ℕ) (S : Set (EuclideanSpace ℝ (Fin dTheta))) (hS : S ⊆ Theta) :
    BddAbove ((postDensityN Theta f varpi p xi eta N) '' S) := by
  obtain ⟨c₁, c₂, hc₂_pos, hc₂_le_c₁, hp_bds⟩ := hass.prior_bounds
  have hTheta_ne : Theta.Nonempty := hass.nonempty_interior_theta.mono interior_subset
  have hMi : ∀ i : ℕ, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ θ ∈ Theta, f (eta i) θ (xi i) ≤ M_i := by
    intro i
    have hbdd := hass.isCompact_theta.bddAbove_image (hass.density_cont (eta i) (xi i) (hxi i))
    obtain ⟨M₀, hM₀⟩ := hbdd
    obtain ⟨θ₀, hθ₀⟩ := hTheta_ne
    refine ⟨max 0 M₀, le_max_left _ _, fun θ hθ ↦ le_trans (hM₀ ⟨θ, hθ, rfl⟩) (le_max_right _ _)⟩
  choose M_i hM_nn hM_le using hMi
  let B : ℝ := ((∏ i ∈ Finset.range N, M_i i) *
      (∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1))) * c₁) /
    postNormN Theta f varpi p xi eta N
  refine ⟨B, ?_⟩
  rintro _ ⟨θ, hθS, rfl⟩
  have hθ : θ ∈ Theta := hS hθS
  rw [postDensityN_def, likN_def]
  have hnorm_nn : 0 ≤ postNormN Theta f varpi p xi eta N := by
    rw [postNormN_def]
    refine setIntegral_nonneg_of_ae (ae_of_all _ fun θ' ↦ ?_)
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hf.2.1 _ _ _)
      (Finset.prod_nonneg fun _ _ ↦ hw.1 _ _)) (hp.2.1 θ')
  refine div_le_div_of_nonneg_right ?_ hnorm_nn
  have hw_nn : 0 ≤ ∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1)) :=
    Finset.prod_nonneg fun _ _ ↦ hw.1 _ _
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le hc₂_pos hc₂_le_c₁
  have hprod_f :
      (∏ i ∈ Finset.range N, f (eta i) θ (xi i)) ≤ ∏ i ∈ Finset.range N, M_i i := by
    induction Finset.range N using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hM_le a θ hθ) ih (Finset.prod_nonneg fun _ _ ↦ hf.2.1 _ _ _) (hM_nn a)
  have hM_prod_nn : 0 ≤ ∏ i ∈ Finset.range N, M_i i := Finset.prod_nonneg fun i _ ↦ hM_nn i
  have hprod_le :
      (∏ i ∈ Finset.range N, f (eta i) θ (xi i)) *
        (∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1))) ≤
      (∏ i ∈ Finset.range N, M_i i) *
        (∏ i ∈ Finset.range (N - 1), varpi (eta i) (eta (i + 1))) :=
    mul_le_mul hprod_f le_rfl hw_nn hM_prod_nn
  exact mul_le_mul hprod_le (hp_bds θ hθ).2 (hp.2.1 θ) (mul_nonneg hM_prod_nn hw_nn)

omit [Fintype H] [DecidableEq H] in
private lemma aestronglyMeasurable_postDensityN
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf_cont : ∀ h, ∀ ξ ∈ Xi, ContinuousOn (fun θ ↦ f h θ ξ) Theta)
    (varpi : Matrix H H ℝ) {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp_meas : Measurable p)
    {xi : ℕ → EuclideanSpace ℝ (Fin dXi)} (hxi : ∀ i, xi i ∈ Xi)
    (eta : ℕ → H) (N : ℕ) :
    AEStronglyMeasurable (postDensityN Theta f varpi p xi eta N) (volume.restrict Theta) := by
  have hprod : AEStronglyMeasurable (fun θ ↦ ∏ i ∈ Finset.range N, f (eta i) θ (xi i))
      (volume.restrict Theta) := by
    induction Finset.range N using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact aestronglyMeasurable_const
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact ((hf_cont (eta a) (xi a) (hxi a)).aestronglyMeasurable hTheta).mul ih
  have hlik : AEStronglyMeasurable (fun θ ↦ likN f varpi xi eta N θ * p θ)
      (volume.restrict Theta) :=
    (hprod.mul aestronglyMeasurable_const).mul hp_meas.aestronglyMeasurable
  change AEStronglyMeasurable
    (fun θ ↦ (likN f varpi xi eta N θ * p θ) * (postNormN Theta f varpi p xi eta N)⁻¹)
    (volume.restrict Theta)
  exact hlik.mul_const _

/-- **Exponential decay away from $\Theta^*$**: under
`ConsistencyAssumptions`, $\theta^* \in \Theta^*$, and prior bounds
$0 < c_2 \le p(\theta) \le c_1$ on $\Theta$, for any $0 < \beta < \alpha < \varepsilon$,
$\mathbb{P}^*$-almost surely for all sufficiently large $N$,
$$\sup_{\theta \in V_\varepsilon} \mathsf{p}_N(\theta) \le \kappa(\beta)^{-1} (c_1 / c_2)^2
\exp\{-N(\alpha - \beta)\}.$$ -/
theorem ae_eventually_iSup_postDensityN_le [Nonempty H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    (eta_init : H)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hthetaStar_max : thetaStar ∈ thetaStarSet Theta
      (popLogLik Xi q f (stationaryDist hw hass.irreducible_varpi)))
    {c₁ c₂ : ℝ} (hc₂_pos : 0 < c₂) (hc₂_le_c₁ : c₂ ≤ c₁)
    (hp_bds : ∀ θ ∈ Theta, c₂ ≤ p θ ∧ p θ ≤ c₁)
    {eps alpha beta : ℝ} (hbeta : 0 < beta) (hba : beta < alpha) (hae : alpha < eps) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      ∀ᶠ N : ℕ in atTop,
        sSup ((postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) ''
          sublevelV Theta
            (popLogLik Xi q f (stationaryDist hw hass.irreducible_varpi))
            thetaStar eps) ≤
          (kappa Theta
            (popLogLik Xi q f (stationaryDist hw hass.irreducible_varpi))
            thetaStar beta)⁻¹ * (c₁ / c₂) ^ 2 *
            Real.exp (-(N : ℝ) * (alpha - beta)) := by
  set nu := stationaryDist hw hass.irreducible_varpi
  set psi := popLogLik Xi q f nu
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le hc₂_pos hc₂_le_c₁
  have hTheta_meas : MeasurableSet Theta := hass.isCompact_theta.measurableSet
  have hpsi_cont : ContinuousOn psi Theta :=
    continuousOn_popLogLik_of_consistency hXi hq hf hass nu
  have hkappa_pos : 0 < kappa Theta psi thetaStar beta :=
    kappa_pos hass.convex_theta hass.isCompact_theta hass.nonempty_interior_theta
      hpsi_cont hthetaStar_max.1 hbeta
  have hab_pos : 0 < alpha - beta := sub_pos.mpr hba
  set delta : ℝ := min ((eps - alpha) / 2) (beta / 4)
  have hdelta_pos : 0 < delta := lt_min (by linarith) (by linarith)
  have hdelta_le1 : delta ≤ (eps - alpha) / 2 := min_le_left _ _
  have hdelta_le2 : delta ≤ beta / 4 := min_le_right _ _
  have hulln :=
    ae_tendsto_iSup_abs_empLogLik_sub_popLogLik_of_consistency hXi hq hf hw hass eta_init
  have hobs := ae_trueProcessLaw_obs_regular hXi hq hw eta_init
  filter_upwards [hulln, hobs] with ω hω_ulln ⟨h_xi, h_w⟩
  have hTheta_ne : Theta.Nonempty := hass.nonempty_interior_theta.mono interior_subset
  filter_upwards [(hω_ulln.eventually (Metric.ball_mem_nhds 0 hdelta_pos)),
    eventually_ge_atTop 1] with N hN_unif hN1
  have h_unif_bound : ∀ θ ∈ Theta,
      |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ - psi θ| < delta := by
    intro θ hθ
    have hsum_cont : ContinuousOn
        (fun θ' ↦ ∑ i ∈ Finset.range N, Real.log (f (ω i).2 θ' (ω i).1)) Theta := by
      induction Finset.range N using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousOn_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        refine ContinuousOn.add ?_ ih
        exact (hass.density_cont (ω a).2 (ω a).1 (h_xi a)).log fun θ' hθ' ↦
          (hass.density_pos (ω a).2 (ω a).1 (h_xi a) θ' hθ').ne'
    have hbdd : BddAbove ((fun θ' ↦
        |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ' - psi θ'|) '' Theta) :=
      hass.isCompact_theta.bddAbove_image ((ContinuousOn.sub (continuousOn_const.mul hsum_cont)
        hpsi_cont).abs)
    have hle := le_csSup hbdd ⟨θ, hθ, rfl⟩
    have hlt : sSup ((fun θ' ↦
        |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ' - psi θ'|) '' Theta) < delta := by
      have h0 : 0 ≤ sSup ((fun θ' ↦
          |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ' - psi θ'|) '' Theta) := by
        obtain ⟨θ₀, hθ₀⟩ := hTheta_ne
        exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩)
      change dist (sSup ((fun θ' ↦
          |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ' - psi θ'|) '' Theta)) 0 < delta
        at hN_unif
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hN_unif
      exact hN_unif
    exact lt_of_le_of_lt hle hlt
  have hw_prod_ne : ∏ i ∈ Finset.range (N - 1), varpi (ω i).2 (ω (i + 1)).2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ h_w i
  let gN : EuclideanSpace ℝ (Fin dTheta) → ℝ := fun θ ↦
    (∏ i ∈ Finset.range N, f (ω i).2 θ (ω i).1) * p θ
  have hgN_nonneg : ∀ θ : EuclideanSpace ℝ (Fin dTheta), 0 ≤ gN θ := fun θ ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ hf.2.1 _ _ _) (hp.2.1 θ)
  have hgN_meas : AEStronglyMeasurable gN (volume.restrict Theta) := by
    have hprod : AEStronglyMeasurable (fun θ ↦ ∏ i ∈ Finset.range N, f (ω i).2 θ (ω i).1)
        (volume.restrict Theta) := by
      induction Finset.range N using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact aestronglyMeasurable_const
      | @insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact ((hass.density_cont (ω a).2 (ω a).1 (h_xi a)).aestronglyMeasurable
          hTheta_meas).mul ih
    exact hprod.mul hp.1.aestronglyMeasurable
  have hgN_int_Theta : IntegrableOn gN Theta volume := by
    have hbdd_gN : ∀ θ ∈ Theta, ‖gN θ‖ ≤ c₁ * Real.exp ((N : ℝ) * (psi thetaStar + delta)) := by
      intro θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (hgN_nonneg θ)]
      dsimp only [gN]
      rw [prod_density_eq_exp_empLogLik hass.density_pos h_xi _ hN1 hθ]
      have hphi_lt : empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ ≤
          psi thetaStar + delta := by
        have h1 := (abs_lt.mp (h_unif_bound θ hθ)).2
        have h2 := hthetaStar_max.2 θ hθ
        linarith
      calc
        Real.exp ((N : ℝ) * empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) * p θ
          ≤ Real.exp ((N : ℝ) * (psi thetaStar + delta)) * c₁ :=
            mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hphi_lt (Nat.cast_nonneg N)))
              (hp_bds θ hθ).2 (hp.2.1 θ) (Real.exp_nonneg _)
        _ = c₁ * Real.exp ((N : ℝ) * (psi thetaStar + delta)) := mul_comm _ _
    exact (integrableOn_const (hs := hass.isCompact_theta.measure_lt_top.ne)).mono'
      hgN_meas (ae_restrict_of_forall_mem hTheta_meas hbdd_gN)
  let L_den : ℝ := c₂ * kappa Theta psi thetaStar beta *
    Real.exp ((N : ℝ) * (psi thetaStar - 3 * beta / 4))
  have hL_den_pos : 0 < L_den := by positivity
  have hden_ge : L_den ≤ ∫ θ in Theta, gN θ := by
    have hU_sub := superlevelU_subset_theta Theta psi thetaStar (beta / 2)
    have hU_meas := measurableSet_superlevelU hTheta_meas hpsi_cont thetaStar (beta / 2)
    have hU_ne_top : volume (superlevelU Theta psi thetaStar (beta / 2)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hU_sub) hass.isCompact_theta.measure_lt_top).ne
    have h1 : (∫ θ in superlevelU Theta psi thetaStar (beta / 2), gN θ) ≤ ∫ θ in Theta, gN θ :=
      setIntegral_mono_set hgN_int_Theta (ae_of_all _ hgN_nonneg) (Eventually.of_forall hU_sub)
    have h2 : (∫ _ in superlevelU Theta psi thetaStar (beta / 2),
        c₂ * Real.exp ((N : ℝ) * (psi thetaStar - 3 * beta / 4))) ≤
        ∫ θ in superlevelU Theta psi thetaStar (beta / 2), gN θ := by
      refine setIntegral_mono_on (integrableOn_const (hs := hU_ne_top))
        (hgN_int_Theta.mono_set hU_sub) hU_meas ?_
      intro θ hθ
      dsimp only [gN]
      rw [prod_density_eq_exp_empLogLik hass.density_pos h_xi _ hN1 hθ.1]
      have hphi_gt : psi thetaStar - 3 * beta / 4 ≤
          empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
        have h1' := (abs_lt.mp (h_unif_bound θ hθ.1)).1
        have h2' := hθ.2
        linarith
      calc
        c₂ * Real.exp ((N : ℝ) * (psi thetaStar - 3 * beta / 4))
          ≤ Real.exp ((N : ℝ) * empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) * c₂ := by
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hc₂_pos.le
            exact mul_le_mul_of_nonneg_left hphi_gt (Nat.cast_nonneg N)
        _ ≤ Real.exp ((N : ℝ) * empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) * p θ :=
            mul_le_mul_of_nonneg_left (hp_bds θ hθ.1).1 (Real.exp_nonneg _)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h2
    have hL_eq : L_den =
        (volume (superlevelU Theta psi thetaStar (beta / 2))).toReal *
          (c₂ * Real.exp ((N : ℝ) * (psi thetaStar - 3 * beta / 4))) := by
      dsimp only [L_den, kappa]
      rw [Measure.real_def]
      ring
    rw [hL_eq]
    exact le_trans h2 h1
  have hrhs_nonneg : 0 ≤ (kappa Theta psi thetaStar beta)⁻¹ * (c₁ / c₂) ^ 2 *
      Real.exp (-(N : ℝ) * (alpha - beta)) := by positivity
  by_cases hV_ne : (sublevelV Theta psi thetaStar eps).Nonempty
  · refine csSup_le (hV_ne.image _) ?_
    rintro _ ⟨θ, hθV, rfl⟩
    rw [postDensityN_eq_ratio_prod Theta f varpi p _ _ N θ hw_prod_ne]
    change gN θ / ∫ θ' in Theta, gN θ' ≤ _
    have hnum_le :
        gN θ ≤ c₁ * Real.exp ((N : ℝ) * (psi thetaStar - alpha)) := by
      dsimp only [gN]
      rw [prod_density_eq_exp_empLogLik hass.density_pos h_xi _ hN1 hθV.1]
      have hphi_lt : empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ ≤
          psi thetaStar - alpha := by
        have h1 := (abs_lt.mp (h_unif_bound θ hθV.1)).2
        have h2 := hθV.2
        linarith
      calc
        Real.exp ((N : ℝ) * empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) * p θ
          ≤ Real.exp ((N : ℝ) * (psi thetaStar - alpha)) * c₁ :=
            mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hphi_lt (Nat.cast_nonneg N)))
              (hp_bds θ hθV.1).2 (hp.2.1 θ) (Real.exp_nonneg _)
        _ = c₁ * Real.exp ((N : ℝ) * (psi thetaStar - alpha)) := mul_comm _ _
    have hdiv_le : gN θ / (∫ θ' in Theta, gN θ') ≤
        (c₁ * Real.exp ((N : ℝ) * (psi thetaStar - alpha))) / L_den :=
      div_le_div₀ (mul_nonneg hc₁_pos.le (Real.exp_nonneg _)) hnum_le hL_den_pos hden_ge
    refine le_trans hdiv_le ?_
    dsimp only [L_den]
    have h_exp_ratio :
        Real.exp ((N : ℝ) * (psi thetaStar - alpha)) /
          Real.exp ((N : ℝ) * (psi thetaStar - 3 * beta / 4)) ≤
          Real.exp (-(N : ℝ) * (alpha - beta)) := by
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have h_alg : (N : ℝ) * (psi thetaStar - alpha) -
          (N : ℝ) * (psi thetaStar - 3 * beta / 4) =
          -(N : ℝ) * (alpha - 3 * beta / 4) := by ring
      rw [h_alg]
      have h_step : alpha - beta ≤ alpha - 3 * beta / 4 := by linarith [hab_pos]
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    have hc_ratio : c₁ / c₂ ≤ (c₁ / c₂) ^ 2 := by
      have h1 : 1 ≤ c₁ / c₂ := (one_le_div hc₂_pos).mpr hc₂_le_c₁
      nlinarith
    have h_rew : (c₁ * Real.exp ((N : ℝ) * (psi thetaStar - alpha))) /
        (c₂ * kappa Theta psi thetaStar beta *
          Real.exp ((N : ℝ) * (psi thetaStar - 3 * beta / 4))) =
        (kappa Theta psi thetaStar beta)⁻¹ * (c₁ / c₂) *
          (Real.exp ((N : ℝ) * (psi thetaStar - alpha)) /
            Real.exp ((N : ℝ) * (psi thetaStar - 3 * beta / 4))) := by
      field_simp [hkappa_pos.ne', hc₂_pos.ne']
    rw [h_rew]
    refine mul_le_mul ?_ h_exp_ratio (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hc_ratio (inv_nonneg.mpr hkappa_pos.le)
  · rw [Set.not_nonempty_iff_eq_empty.mp hV_ne, Set.image_empty, Real.sSup_empty]
    exact hrhs_nonneg

end ExponentialDecay

/-! ### 2. Posterior Consistency and Identifiability
-/

section PosteriorConsistency

variable {dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]

/-- **Posterior consistency**: under `ConsistencyAssumptions`,
$\mathbb{P}^*$-almost surely for every $\delta > 0$,
$\mathsf{P}_N(\{\theta \in \Theta : \mathrm{dist}(\theta, \Theta^*) \ge \delta\}) \to 0$
as $N \to \infty$. -/
theorem ae_tendsto_postMeasureN_dist_ge [Nonempty H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    (eta_init : H) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N : ℕ ↦
          (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real
            {θ ∈ Theta | δ ≤ Metric.infDist θ (thetaStarSet Theta
              (popLogLik Xi q f (stationaryDist hw hass.irreducible_varpi)))})
          atTop (𝓝 0) := by
  set nu := stationaryDist hw hass.irreducible_varpi
  set psi := popLogLik Xi q f nu
  have hTheta_meas : MeasurableSet Theta := hass.isCompact_theta.measurableSet
  have hTheta_ne : Theta.Nonempty := hass.nonempty_interior_theta.mono interior_subset
  have hpsi_cont : ContinuousOn psi Theta :=
    continuousOn_popLogLik_of_consistency hXi hq hf hass nu
  obtain ⟨thetaStar, hthetaStar_mem, hthetaStar_isMax⟩ :=
    hass.isCompact_theta.exists_isMaxOn hTheta_ne hpsi_cont
  have hthetaStar_max : thetaStar ∈ thetaStarSet Theta psi :=
    ⟨hthetaStar_mem, fun θ' hθ' ↦ hthetaStar_isMax hθ'⟩
  let S_star := thetaStarSet Theta psi
  have hobs := ae_trueProcessLaw_obs_regular hXi hq hw eta_init
  have h_for_n : ∀ n : ℕ,
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
        Tendsto (fun N : ℕ ↦
          (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real
            {θ ∈ Theta | δ ≤ Metric.infDist θ S_star})
          atTop (𝓝 0) := by
    intro n δ
    let K_δ : Set (EuclideanSpace ℝ (Fin dTheta)) := {θ ∈ Theta | δ ≤ Metric.infDist θ S_star}
    have hK_compact : IsCompact K_δ := by
      refine hass.isCompact_theta.of_isClosed_subset ?_ (fun _ h ↦ h.1)
      exact hass.isCompact_theta.isClosed.inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt S_star))
    by_cases hK_ne : K_δ.Nonempty
    · have hdiff_cont : ContinuousOn (fun θ ↦ psi thetaStar - psi θ) K_δ :=
        (continuousOn_const.sub hpsi_cont).mono (fun _ h ↦ h.1)
      obtain ⟨θ_min, hθ_min_mem, hθ_min_isMin⟩ := hK_compact.exists_isMinOn hK_ne hdiff_cont
      set eps : ℝ := psi thetaStar - psi θ_min
      have heps_pos : 0 < eps := by
        by_contra! hle
        have hθ_min_S : θ_min ∈ S_star := ⟨hθ_min_mem.1, fun θ' hθ' ↦ by
          linarith [hthetaStar_max.2 θ' hθ']⟩
        have hdist0 : Metric.infDist θ_min S_star = 0 := Metric.infDist_zero_of_mem hθ_min_S
        have hδ_pos : 0 < δ := by positivity
        linarith [hθ_min_mem.2]
      have hK_sub_V : K_δ ⊆ sublevelV Theta psi thetaStar eps := fun θ hθ ↦
        ⟨hθ.1, hθ_min_isMin hθ⟩
      obtain ⟨c₁, c₂, hc₂_pos, hc₂_le_c₁, hp_bds⟩ := hass.prior_bounds
      have hae_dec :=
        ae_eventually_iSup_postDensityN_le hXi hq hf hw hp hass eta_init
          hthetaStar_max hc₂_pos hc₂_le_c₁ hp_bds (by positivity : 0 < eps / 4)
          (by linarith : eps / 4 < eps / 2) (by linarith : eps / 2 < eps)
      filter_upwards [hae_dec, hobs] with ω hω_dec ⟨h_xi, _⟩
      have hpost_meas := aestronglyMeasurable_postDensityN hTheta_meas hass.density_cont varpi
        hp.1 h_xi (fun i ↦ (ω i).2)
      refine squeeze_zero
        (g := fun N : ℕ ↦ volume.real Theta *
          sSup ((postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) ''
            sublevelV Theta psi thetaStar eps))
        (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) ?_
      · change (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real K_δ ≤
          volume.real Theta *
            sSup ((postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) ''
              sublevelV Theta psi thetaStar eps)
        have hK_meas : MeasurableSet K_δ := hK_compact.measurableSet
        have hK_sub_Theta : K_δ ⊆ Theta := fun _ h ↦ h.1
        rw [Measure.real_def, postMeasureN_def,
          withDensity_apply _ hK_meas, Measure.restrict_restrict hK_meas,
          Set.inter_eq_left.mpr hK_sub_Theta]
        have hpost_nn := fun θ ↦ postDensityN_nonneg Theta f varpi p
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ hf.2.1 hw.1 hp.2.1
        have hbdd_V := bddAbove_postDensityN_image hf hw hp hass h_xi (fun i ↦ (ω i).2) N
          (sublevelV Theta psi thetaStar eps) (sublevelV_subset_theta Theta psi thetaStar eps)
        have hpost_int : IntegrableOn
            (postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) K_δ volume := by
          obtain ⟨B, hB⟩ := hbdd_V
          refine (integrableOn_const (hs := hK_compact.measure_lt_top.ne) (C := B)).mono'
            ((hpost_meas N).mono_measure (Measure.restrict_mono hK_sub_Theta le_rfl)) ?_
          refine ae_restrict_of_forall_mem hK_meas fun θ hθ ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (hpost_nn θ)]
          exact hB ⟨θ, hK_sub_V hθ, rfl⟩
        rw [← integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ hpost_nn) hpost_int.aestronglyMeasurable]
        have hsup_nn : 0 ≤ sSup ((postDensityN Theta f varpi p
            (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) '' sublevelV Theta psi thetaStar eps) := by
          obtain ⟨θ₀, hθ₀⟩ := hK_ne
          exact le_trans (hpost_nn θ₀) (le_csSup hbdd_V ⟨θ₀, hK_sub_V hθ₀, rfl⟩)
        calc
          ∫ θ in K_δ, postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ
            ≤ ∫ _ in K_δ, sSup ((postDensityN Theta f varpi p
                (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) '' sublevelV Theta psi thetaStar eps) := by
              refine setIntegral_mono_on hpost_int
                (integrableOn_const (hs := hK_compact.measure_lt_top.ne)) hK_meas fun θ hθ ↦ ?_
              exact le_csSup hbdd_V ⟨θ, hK_sub_V hθ, rfl⟩
          _ = volume.real K_δ * sSup ((postDensityN Theta f varpi p
                (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) '' sublevelV Theta psi thetaStar eps) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
          _ ≤ volume.real Theta * sSup ((postDensityN Theta f varpi p
                (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) '' sublevelV Theta psi thetaStar eps) := by
              refine mul_le_mul_of_nonneg_right ?_ hsup_nn
              exact measureReal_mono hK_sub_Theta hass.isCompact_theta.measure_lt_top.ne
      · have hexp_lim : Tendsto (fun N : ℕ ↦
            volume.real Theta * ((kappa Theta psi thetaStar (eps / 4))⁻¹ * (c₁ / c₂) ^ 2 *
              Real.exp (-(N : ℝ) * (eps / 2 - eps / 4)))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun N : ℕ ↦ -(N : ℝ) * (eps / 2 - eps / 4)) atTop atBot := by
            have hlin : (fun N : ℕ ↦ -(N : ℝ) * (eps / 2 - eps / 4)) =
                fun N : ℕ ↦ -((eps / 2 - eps / 4) * (N : ℝ)) := by ext N; ring
            rw [hlin]
            exact Filter.tendsto_neg_atTop_atBot.comp
              (Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop)
          simpa only [mul_zero, Function.comp_def] using
            (tendsto_const_nhds (x := volume.real Theta)).mul
              ((tendsto_const_nhds (x := (kappa Theta psi thetaStar (eps / 4))⁻¹ *
                (c₁ / c₂) ^ 2)).mul (Real.tendsto_exp_atBot.comp h1))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
          (Eventually.of_forall fun N ↦ ?_) ?_
        · refine mul_nonneg measureReal_nonneg ?_
          obtain ⟨θ₀, hθ₀⟩ := hK_ne
          have hbdd_V := bddAbove_postDensityN_image hf hw hp hass h_xi (fun i ↦ (ω i).2) N
            (sublevelV Theta psi thetaStar eps) (sublevelV_subset_theta Theta psi thetaStar eps)
          exact le_trans (postDensityN_nonneg Theta f varpi p
            (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀ hf.2.1 hw.1 hp.2.1)
            (le_csSup hbdd_V ⟨θ₀, hK_sub_V hθ₀, rfl⟩)
        · filter_upwards [hω_dec] with N hN_dec
          exact mul_le_mul_of_nonneg_left hN_dec measureReal_nonneg
    · have hK_emp : K_δ = ∅ := Set.not_nonempty_iff_eq_empty.mp hK_ne
      refine ae_of_all _ fun ω ↦ ?_
      simp [K_δ, hK_emp]
  filter_upwards [ae_all_iff.mpr h_for_n, hobs] with ω hω ⟨h_xi, _⟩ δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_le : 1 / ((n : ℝ) + 1) ≤ δ := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    linarith
  have hpost_meas := aestronglyMeasurable_postDensityN hTheta_meas hass.density_cont varpi
    hp.1 h_xi (fun i ↦ (ω i).2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) (hω n)
  refine measureReal_mono (fun θ hθ ↦ ⟨hθ.1, le_trans hn_le hθ.2⟩) ?_
  have hfin_post : IsFiniteMeasure
      (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) := by
    refine ⟨?_⟩
    rw [postMeasureN_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hpost_nn := fun θ ↦ postDensityN_nonneg Theta f varpi p
      (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ hf.2.1 hw.1 hp.2.1
    have hpost_int : IntegrableOn
        (postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) Theta volume := by
      have hbdd_T := bddAbove_postDensityN_image hf hw hp hass h_xi (fun i ↦ (ω i).2) N
        Theta Set.Subset.rfl
      obtain ⟨B, hB⟩ := hbdd_T
      refine (integrableOn_const (hs := hass.isCompact_theta.measure_lt_top.ne) (C := B)).mono'
        (hpost_meas N) (ae_restrict_of_forall_mem hTheta_meas fun θ hθ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hpost_nn θ)]
      exact hB ⟨θ, hθ, rfl⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hpost_int (ae_of_all _ hpost_nn)]
    exact ENNReal.ofReal_lt_top
  exact measure_ne_top _ _

/-- **Posterior consistency at a unique maximizer**: under
`ConsistencyAssumptions`, if $\Theta^* = \{\theta^*\}$ is a singleton, then $\mathbb{P}^*$-almost
surely for every $\delta > 0$,
$\mathsf{P}_N(\Theta \setminus B_\delta(\theta^*)) \to 0$ as $N \to \infty$. -/
theorem ae_tendsto_postMeasureN_ball_compl_of_singleton [Nonempty H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    (eta_init : H)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (h_sing : thetaStarSet Theta (popLogLik Xi q f (stationaryDist hw hass.irreducible_varpi)) =
      {thetaStar}) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N : ℕ ↦
          (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real
            (Theta \ Metric.ball thetaStar δ))
          atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_postMeasureN_dist_ge hXi hq hf hw hp hass eta_init] with ω hω δ hδ
  refine (hω δ hδ).congr fun N ↦ ?_
  congr 1
  ext θ
  simp only [Set.mem_sdiff, Metric.mem_ball, not_lt, Set.mem_ofPred_eq, h_sing,
    Metric.infDist_singleton]

/-- Correct specification predicate: there exists $\theta^* \in \Theta$ such
that $f(\xi \mid \eta, \theta^*) = q(\xi \mid \eta)$ for all $\eta \in \mathcal{H}$ and
$\xi \in \Xi$. -/
def IsCorrectlySpecified
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ) : Prop :=
  ∃ thetaStar ∈ Theta, ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ

/-- Identifiability predicate at $\theta^*$: if $f(\cdot \mid h, \theta') =
f(\cdot \mid h, \theta^*)$ Lebesgue-a.e. on $\Xi$ for every context $h \in \mathcal{H}$ with
$\theta' \in \Theta$, then $\theta' = \theta^*$. -/
def IsIdentifiableAt
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) : Prop :=
  ∀ θ' ∈ Theta, (∀ h, ∀ᵐ ξ ∂(volume.restrict Xi), f h θ' ξ = f h thetaStar ξ) → θ' = thetaStar

/-- Pointwise identifiability predicate at $\theta^*$: if $f(\xi \mid h,
\theta') = f(\xi \mid h, \theta^*)$ for all $(h, \xi) \in \mathcal{H} \times \Xi$ with
$\theta' \in \Theta$, then $\theta' = \theta^*$. -/
def IsIdentifiableAtPointwise
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) : Prop :=
  ∀ θ' ∈ Theta, (∀ h, ∀ ξ ∈ Xi, f h θ' ξ = f h thetaStar ξ) → θ' = thetaStar

omit [Fintype H] [DecidableEq H] in
/-- On any domain $\Xi \subseteq \overline{\mathrm{int}(\Xi)}$, pointwise identifiability
implies `IsIdentifiableAt` whenever $f(h, \theta, \cdot)$ is continuous on $\Xi$. -/
lemma isIdentifiableAt_of_pointwise_of_continuousOn
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi_dense : Xi ⊆ closure (interior Xi))
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf_cont_xi : ∀ h, ∀ θ ∈ Theta, ContinuousOn (f h θ) Xi)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} (hthetaStar : thetaStar ∈ Theta)
    (hident : IsIdentifiableAtPointwise Xi Theta f thetaStar) :
    IsIdentifiableAt Xi Theta f thetaStar := by
  intro θ' hθ' hae
  exact hident θ' hθ' fun h ↦
    MeasureTheory.Measure.eqOn_of_ae_eq (hae h) (hf_cont_xi h θ' hθ')
      (hf_cont_xi h thetaStar hthetaStar) hXi_dense

/-- Assumption 3.2: the true parameter $\theta^*$ lies in
$\mathrm{int}(\Theta)$, the model is correctly specified at $\theta^*$, and $\theta^*$ is
identifiable. -/
structure SpecAndIdentAssumptions
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) : Prop where
  /-- $\theta^* \in \mathrm{int}(\Theta)$. -/
  thetaStar_mem_interior : thetaStar ∈ interior Theta
  /-- Correct specification $f(\xi \mid \eta, \theta^*) = q(\xi \mid \eta)$. -/
  correctly_specified : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ
  /-- Identifiability at $\theta^*$. -/
  identifiable : IsIdentifiableAt Xi Theta f thetaStar

/-- Under `ConsistencyAssumptions` and `SpecAndIdentAssumptions` at $\theta^*$, the population
log-likelihood maximizer set collapses to the singleton $\Theta^* = \{\theta^*\}$. -/
theorem thetaStarSet_eq_singleton_of_identifiable [Nonempty H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hspec : SpecAndIdentAssumptions Xi Theta q f thetaStar) :
    thetaStarSet Theta
      (popLogLik Xi q f (stationaryDist hw hass.irreducible_varpi)) =
      {thetaStar} := by
  set nu := stationaryDist hw hass.irreducible_varpi
  obtain ⟨M, hM_int, hM_dom⟩ := hass.dominating_bound
  have hthetaStar_Theta : thetaStar ∈ Theta := interior_subset hspec.thetaStar_mem_interior
  have h_pt_kl : ∀ (h : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
      {ξ : EuclideanSpace ℝ (Fin dXi)} (hξ : ξ ∈ Xi),
      0 ≤ (f h θ ξ - q h ξ) - (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ) := by
    intro h θ hθ ξ hξ
    rcases (hq.2.1 h ξ).lt_or_eq with hq_pos | hq_zero
    · have hf_pos := hass.density_pos h ξ hξ θ hθ
      have hlog := Real.log_le_sub_one_of_pos (div_pos hf_pos hq_pos)
      rw [Real.log_div hf_pos.ne' hq_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
      have halg : q h ξ * (f h θ ξ / q h ξ - 1) = f h θ ξ - q h ξ := by
        field_simp [hq_pos.ne']
      rw [halg] at hmul
      linarith [show Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ =
        q h ξ * (Real.log (f h θ ξ) - Real.log (q h ξ)) by ring]
    · simp [← hq_zero, hf.2.1 h θ ξ]
  have h_int_f_eq_q : ∀ (h : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta),
      IntegrableOn (f h θ) Xi volume ∧ IntegrableOn (q h) Xi volume := by
    intro h θ hθ
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have h0 := integral_undef hnot
      rw [hf.2.2 h θ hθ] at h0
      norm_num at h0
    · by_contra hnot
      have h0 := integral_undef hnot
      rw [hq.2.2 h] at h0
      norm_num at h0
  have h_int_log_q : ∀ (h : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta),
      IntegrableOn (fun ξ ↦ Real.log (f h θ ξ) * q h ξ) Xi volume := by
    intro h θ hθ
    refine (hM_int h).mono' ((hf.1 h θ).log.mul (hq.1 h)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hXi] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.2.1 h ξ)]
    exact mul_le_mul_of_nonneg_right (hM_dom h ξ hξ θ hθ) (hq.2.1 h ξ)
  have h_kl_nonneg : ∀ (h : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta),
      0 ≤ ∫ ξ in Xi, ((f h θ ξ - q h ξ) -
        (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ)) := by
    intro h θ hθ
    exact setIntegral_nonneg hXi fun ξ hξ ↦ h_pt_kl h hθ hξ
  have h_psi_le : ∀ θ ∈ Theta, popLogLik Xi q f nu θ ≤ popLogLik Xi q f nu thetaStar := by
    intro θ hθ
    simp only [popLogLik_def]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (stationaryDist_nonneg hw hass.irreducible_varpi h)
    have heq_star : (∫ ξ in Xi, Real.log (f h thetaStar ξ) * q h ξ) =
        ∫ ξ in Xi, Real.log (q h ξ) * q h ξ := by
      refine setIntegral_congr_fun hXi fun ξ hξ ↦ ?_
      rw [hspec.correctly_specified h ξ hξ]
    rw [heq_star]
    obtain ⟨hf_int, hq_int⟩ := h_int_f_eq_q h hθ
    have h1 := h_int_log_q h hθ
    have h2 := h_int_log_q h hthetaStar_Theta
    have h2' : IntegrableOn (fun ξ ↦ Real.log (q h ξ) * q h ξ) Xi volume := by
      refine h2.congr_fun (fun ξ hξ ↦ ?_) hXi
      dsimp only
      rw [hspec.correctly_specified h ξ hξ]
    have hkl := h_kl_nonneg h hθ
    have hsub1 : (∫ ξ in Xi, ((f h θ ξ - q h ξ) -
        (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ))) =
        (∫ ξ in Xi, (f h θ ξ - q h ξ)) -
        (∫ ξ in Xi, (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ)) :=
      integral_sub (hf_int.sub hq_int) (h1.sub h2')
    have hsub2 : (∫ ξ in Xi, (f h θ ξ - q h ξ)) =
        (∫ ξ in Xi, f h θ ξ) - ∫ ξ in Xi, q h ξ :=
      integral_sub hf_int hq_int
    have hsub3 : (∫ ξ in Xi, (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ)) =
        (∫ ξ in Xi, Real.log (f h θ ξ) * q h ξ) - ∫ ξ in Xi, Real.log (q h ξ) * q h ξ :=
      integral_sub h1 h2'
    rw [hsub1, hsub2, hsub3, hf.2.2 h θ hθ, hq.2.2 h, sub_self] at hkl
    linarith
  ext θ
  simp only [thetaStarSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hθ, hmax⟩ ↦ ?_, ?_⟩
  · have hsum_zero : ∑ h : H, nu h * ∫ ξ in Xi,
        ((f h θ ξ - q h ξ) - (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ)) = 0 := by
      have hge := hmax thetaStar hthetaStar_Theta
      have hle := h_psi_le θ hθ
      have heq_psi : popLogLik Xi q f nu θ = popLogLik Xi q f nu thetaStar := le_antisymm hle hge
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      have hnu_pos : 0 < nu h := stationaryDist_pos hw hass.irreducible_varpi h
      have hterm_nn : 0 ≤ nu h * ∫ ξ in Xi,
          ((f h θ ξ - q h ξ) - (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ)) :=
        mul_nonneg hnu_pos.le (h_kl_nonneg h hθ)
      have hsum_eq : (∑ h' : H, nu h' * ∫ ξ in Xi,
          ((f h' θ ξ - q h' ξ) - (Real.log (f h' θ ξ) * q h' ξ - Real.log (q h' ξ) * q h' ξ))) =
          popLogLik Xi q f nu thetaStar - popLogLik Xi q f nu θ := by
        simp only [popLogLik_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h' _ ↦ ?_
        rw [← mul_sub]
        congr 1
        obtain ⟨hf_int, hq_int⟩ := h_int_f_eq_q h' hθ
        have h1 := h_int_log_q h' hθ
        have h2 := h_int_log_q h' hthetaStar_Theta
        have h2' : IntegrableOn (fun ξ ↦ Real.log (q h' ξ) * q h' ξ) Xi volume :=
          h2.congr_fun (fun ξ hξ ↦ by dsimp only; rw [hspec.correctly_specified h' ξ hξ]) hXi
        have heq_star : (∫ ξ in Xi, Real.log (f h' thetaStar ξ) * q h' ξ) =
            ∫ ξ in Xi, Real.log (q h' ξ) * q h' ξ :=
          setIntegral_congr_fun hXi fun ξ hξ ↦ by rw [hspec.correctly_specified h' ξ hξ]
        have hsub1 : (∫ ξ in Xi, ((f h' θ ξ - q h' ξ) -
            (Real.log (f h' θ ξ) * q h' ξ - Real.log (q h' ξ) * q h' ξ))) =
            (∫ ξ in Xi, (f h' θ ξ - q h' ξ)) -
            (∫ ξ in Xi, (Real.log (f h' θ ξ) * q h' ξ - Real.log (q h' ξ) * q h' ξ)) :=
          integral_sub (hf_int.sub hq_int) (h1.sub h2')
        have hsub2 : (∫ ξ in Xi, (f h' θ ξ - q h' ξ)) =
            (∫ ξ in Xi, f h' θ ξ) - ∫ ξ in Xi, q h' ξ :=
          integral_sub hf_int hq_int
        have hsub3 : (∫ ξ in Xi, (Real.log (f h' θ ξ) * q h' ξ - Real.log (q h' ξ) * q h' ξ)) =
            (∫ ξ in Xi, Real.log (f h' θ ξ) * q h' ξ) - ∫ ξ in Xi, Real.log (q h' ξ) * q h' ξ :=
          integral_sub h1 h2'
        rw [heq_star, hsub1, hsub2, hsub3, hf.2.2 h' θ hθ, hq.2.2 h', sub_self]
        ring
      have hsum0 : (∑ h' : H, nu h' * ∫ ξ in Xi,
          ((f h' θ ξ - q h' ξ) -
            (Real.log (f h' θ ξ) * q h' ξ - Real.log (q h' ξ) * q h' ξ))) = 0 := by
        rw [hsum_eq, heq_psi, sub_self]
      have hle_sum : nu h * ∫ ξ in Xi,
          ((f h θ ξ - q h ξ) - (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ)) ≤ 0 := by
        rw [← hsum0]
        exact Finset.single_le_sum (fun h' _ ↦ mul_nonneg
          (stationaryDist_nonneg hw hass.irreducible_varpi h') (h_kl_nonneg h' hθ))
          (Finset.mem_univ h)
      exact le_antisymm hle_sum hterm_nn
    refine hspec.identifiable θ hθ fun h ↦ ?_
    have hnu_pos : 0 < nu h := stationaryDist_pos hw hass.irreducible_varpi h
    have hzero_term : nu h * ∫ ξ in Xi,
        ((f h θ ξ - q h ξ) - (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ)) = 0 := by
      refine le_antisymm ?_ (mul_nonneg hnu_pos.le (h_kl_nonneg h hθ))
      rw [← hsum_zero]
      exact Finset.single_le_sum (fun h' _ ↦ mul_nonneg
        (stationaryDist_nonneg hw hass.irreducible_varpi h') (h_kl_nonneg h' hθ))
        (Finset.mem_univ h)
    have hint_zero : (∫ ξ in Xi,
        ((f h θ ξ - q h ξ) - (Real.log (f h θ ξ) * q h ξ - Real.log (q h ξ) * q h ξ))) = 0 :=
      (mul_eq_zero.mp hzero_term).resolve_left hnu_pos.ne'
    obtain ⟨hf_int, hq_int⟩ := h_int_f_eq_q h hθ
    have h1 := h_int_log_q h hθ
    have h2' : IntegrableOn (fun ξ ↦ Real.log (q h ξ) * q h ξ) Xi volume :=
      (h_int_log_q h hthetaStar_Theta).congr_fun
        (fun ξ hξ ↦ by dsimp only; rw [hspec.correctly_specified h ξ hξ]) hXi
    rw [integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hXi fun ξ hξ ↦ h_pt_kl h hθ hξ)
      ((hf_int.sub hq_int).sub (h1.sub h2'))] at hint_zero
    filter_upwards [hint_zero, ae_restrict_mem hXi] with ξ hξ_eq hξ
    simp only [Pi.zero_apply] at hξ_eq
    rw [hspec.correctly_specified h ξ hξ]
    rcases (hq.2.1 h ξ).lt_or_eq with hq_pos | hq_zero
    · have hf_pos := hass.density_pos h ξ hξ θ hθ
      have hlog_eq : Real.log (f h θ ξ / q h ξ) = f h θ ξ / q h ξ - 1 := by
        rw [Real.log_div hf_pos.ne' hq_pos.ne']
        have halg : q h ξ * (Real.log (f h θ ξ) - Real.log (q h ξ)) =
            f h θ ξ - q h ξ := by linarith
        field_simp [hq_pos.ne'] at halg ⊢
        linarith
      have hdiv1 : f h θ ξ / q h ξ = 1 := by
        by_contra hne
        have hsub_ne : f h θ ξ / q h ξ - 1 ≠ 0 := sub_ne_zero.mpr hne
        have hlt := Real.add_one_lt_exp hsub_ne
        rw [sub_add_cancel, ← hlog_eq, Real.exp_log (div_pos hf_pos hq_pos)] at hlt
        exact lt_irrefl _ hlt
      exact (div_eq_one_iff_eq hq_pos.ne').mp hdiv1
    · rw [← hq_zero] at hξ_eq ⊢
      linarith
  · rintro rfl
    exact ⟨hthetaStar_Theta, h_psi_le⟩

end PosteriorConsistency

end Papers.arxiv_2602_22047
