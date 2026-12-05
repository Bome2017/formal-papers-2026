module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.ActorTracking
public import Papers.arxiv_2609_35466.MirrorRegret
public import Papers.arxiv_2609_35466.PerformanceAndOccupancy

/-!
# Main Value-Gap and Tuned Finite-Time Convergence Theorems (Theorem 1 and Theorem 3)

Formalization of Theorem 1 and Theorem 3 for *An analysis of Mirror-Descent Soft Actor-Critic*
(`arXiv:2609.35466v1`):

* `convFirstBoundConst`: explicit constant $\mathrm{C}$ of Theorem 1 (`main_arxiv.tex` Eq. (994)–
  (1000)), independent of $\lambda, h, n, w_0, \widehat{Q}$.
* `thm_conv_1_explicit` and `thm_conv_1`:
  suboptimality gap $\min_{0 \le r \le n-1} V_\tau^{\pi_{w^r}}(\rho) - V_\tau^{\pi^*}(\rho)$
  bounded by $\mathrm{C}$ times optimization error, average actor tracking error, and
  $\varepsilon_{\mathrm{approx}}(n)$.
* `actorTrackingConstBound`, `tunedConvergenceConst`, `thm_tuned_convergence_rate_of_curvBound`,
  and `thm_tuned_convergence_rate`: tuning $\lambda =
  \frac{\vartheta}{2N^{4/5}}$ with $\vartheta = \min\{\tau^{-1}, \chi^{-1}\}$ and $0 < h <
  \frac{\tau}{2\tau + R_{\widehat{Q}}}$ gives rate $O(N^{-1/5} + \varepsilon_{\mathrm{approx}}(N))$
  with constant independent of $N$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 8 (`\label{thm:conv_1}`, Eq. (395)–(405)).
  * Section 8 (`\label{thm:tuned_convergence_rate}`, Eq. (498)–(506)).
  * Section 9 (`\label{sec:proof_of_thm_1}`, Eq. (842)–(1002)).
  * Appendix G (`\label{thm:tuned_convergence_rate}`, Eq. (1892)–(1936)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Theorem 1 constant and change-of-measure helpers -/

/-- Explicit outer constant $\mathrm{C}$ of Theorem 1 (`\label{thm:conv_1}`, `main_arxiv.tex`
Eq. (994)–(1000)), depending only on
`(mdp, ρ, σ, R, QMax, A₂)` and independent of $\lambda, h, n, w_0, \widehat{Q}$. -/
def convFirstBoundConst {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) (σ : Fin M → ℝ) (R QMax A₂ : ℝ) : ℝ :=
  max
    ((1 - mdp.discount)⁻¹ *
      ∫ s, (klDiv (optPolicy mdp s) (actionLebesgue M)).toReal
        ∂(occMeasure mdp (optPolicy mdp) ρ))
    (max
      ((QMax + mdp.tau * (2 * QMax / mdp.tau)) ^ 2 / (2 * (1 - mdp.discount)))
      (max
        (A₂ * (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) /
          (1 - mdp.discount) ^ ((3 : ℝ) / 2))
        (2 / (1 - mdp.discount))))

theorem convFirstBoundConst_def {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) (σ : Fin M → ℝ) (R QMax A₂ : ℝ) :
    convFirstBoundConst mdp ρ σ R QMax A₂ =
      max
        ((1 - mdp.discount)⁻¹ *
          ∫ s, (klDiv (optPolicy mdp s) (actionLebesgue M)).toReal
            ∂(occMeasure mdp (optPolicy mdp) ρ))
        (max
          ((QMax + mdp.tau * (2 * QMax / mdp.tau)) ^ 2 / (2 * (1 - mdp.discount)))
          (max
            (A₂ * (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) /
              (1 - mdp.discount) ^ ((3 : ℝ) / 2))
            (2 / (1 - mdp.discount)))) := by
  rfl

theorem convFirstBoundConst_nonneg {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) (σ : Fin M → ℝ) (R QMax A₂ : ℝ) :
    0 ≤ convFirstBoundConst mdp ρ σ R QMax A₂ := by
  have h1γ : 0 ≤ 1 - mdp.discount := sub_nonneg.mpr mdp.discount_lt_one.le
  rw [convFirstBoundConst_def]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (div_nonneg zero_le_two h1γ)))

private def qValueBorelMap {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) : BoundedBorelMap (S × ActionSpace M) ℝ :=
  bellmanQMap mdp (valueFnBorelMap mdp π hπ)

private lemma qValueBorelMap_apply {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (sa : S × ActionSpace M) :
    qValueBorelMap mdp π hπ sa = qValueFn mdp π sa := by
  simp only [qValueBorelMap, bellmanQMap_apply, qValueFn_def, valueFnBorelMap_apply]

private lemma occMeasure_sqrt_klDiv_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R lam QMax : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ paramBall d R) (ρ : Measure S)
    [IsProbabilityMeasure ρ] {A₂ : ℝ}
    (hConc : HasOccupancyConcentrability mdp (optPolicy mdp) ρ A₂)
    (ρk : Measure S) [IsProbabilityMeasure ρk]
    (hρk : ENNReal.ofReal (1 - mdp.discount) • ρ ≤ ρk) (k : ℕ) :
    Integrable
        (fun s ↦ √(klDiv (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s)
          (mirrorTarget mdp lam QHat k s)).toReal)
        (occMeasure mdp (optPolicy mdp) ρ) ∧
      ∫ s, √(klDiv (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s)
          (mirrorTarget mdp lam QHat k s)).toReal ∂(occMeasure mdp (optPolicy mdp) ρ) ≤
        (A₂ / √(1 - mdp.discount)) *
          √(actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ ρk w
            (mirrorTarget mdp lam QHat k)) := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hR : 0 ≤ R := (norm_nonneg w).trans (mem_closedBall_zero_iff.mp hw)
  set μ := occMeasure mdp (optPolicy mdp) ρ
  let _ : IsProbabilityMeasure μ := inferInstance
  let φ : S → ℝ := fun s ↦
    √(klDiv (actorPolicy x hx_meas σ w s) (mirrorTarget mdp lam QHat k s)).toReal
  have hφ_meas : Measurable φ :=
    (Kernel.measurable_klDiv (actorPolicy x hx_meas σ w)
      (mirrorTarget mdp lam QHat k)).ennreal_toReal.sqrt
  have hB_nn : 0 ≤ √(entropyLowerBound M σ R + 2 * QMax / mdp.tau) := Real.sqrt_nonneg _
  have hφ_bdd : ∀ s : S, ‖φ s‖ ≤ √(entropyLowerBound M σ R + 2 * QMax / mdp.tau) := fun s ↦ by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (klDiv_actorPolicy_mirrorTarget_le mdp hx hσ hlam hτlam hQMax QHat hQ
      hw k s)
  have hφ_int_μ : Integrable φ μ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable _ (Eventually.of_forall hφ_bdd)
  have hφ2_int_ρk : Integrable (fun s ↦ φ s ^ 2) ρk := by
    have heq : (fun s ↦ φ s ^ 2) = fun s ↦
        (klDiv (actorPolicy x hx_meas σ w s) (mirrorTarget mdp lam QHat k s)).toReal := by
      ext s
      exact Real.sq_sqrt ENNReal.toReal_nonneg
    rw [heq]
    refine Integrable.of_bound
      (Kernel.measurable_klDiv (actorPolicy x hx_meas σ w)
        (mirrorTarget mdp lam QHat k)).ennreal_toReal.aestronglyMeasurable
      (entropyLowerBound M σ R + 2 * QMax / mdp.tau) (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact klDiv_actorPolicy_mirrorTarget_le mdp hx hσ hlam hτlam hQMax QHat hQ hw k s
  have hφ2_int_ρ : Integrable (fun s ↦ φ s ^ 2) ρ := by
    refine Integrable.of_bound (hφ_meas.pow_const 2).aestronglyMeasurable
      ((√(entropyLowerBound M σ R + 2 * QMax / mdp.tau)) ^ 2) (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbdd_s := hφ_bdd s
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hbdd_s
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbdd_s 2
  obtain ⟨hA₂, hac, hmem, hL2⟩ := hasOccupancyConcentrability_iff.mp hConc
  have hhc : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hrn_eq : (fun s ↦ μ.rnDeriv ρ s ^ (2 : ℝ)) =ᵐ[ρ]
      fun s ↦ ENNReal.ofReal ((μ.rnDeriv ρ s).toReal ^ 2) := by
    filter_upwards [Measure.rnDeriv_lt_top μ ρ] with s hs
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hs.ne]
  have hsq_rn : Integrable (fun s ↦ (μ.rnDeriv ρ s).toReal ^ 2) ρ :=
    (memLp_two_iff_integrable_sq
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable).mp hmem
  have hrn_le : (∫⁻ s, μ.rnDeriv ρ s ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal A₂ := by
    rw [lintegral_congr_ae hrn_eq,
      ← ofReal_integral_eq_lintegral_ofReal hsq_rn (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal hL2
  have hφ_eq : (fun s ↦ ENNReal.ofReal (φ s) ^ (2 : ℝ)) =
      fun s ↦ ENNReal.ofReal (φ s ^ 2) := by
    ext s
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  have hφ_rpow : (∫⁻ s, ENNReal.ofReal (φ s) ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal √(∫ s, φ s ^ 2 ∂ρ) := by
    rw [hφ_eq,
      ← ofReal_integral_eq_lintegral_ofReal hφ2_int_ρ (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow]
  have hcs_enn : ENNReal.ofReal (∫ s, φ s ∂μ) ≤
      ENNReal.ofReal (A₂ * √(∫ s, φ s ^ 2 ∂ρ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hφ_int_μ
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ρ hac]
    rw [show (fun s ↦ ENNReal.ofReal (φ s)) = ENNReal.ofReal ∘ φ from rfl,
      lintegral_withDensity_eq_lintegral_mul ρ (Measure.measurable_rnDeriv _ _)
        (ENNReal.measurable_ofReal.comp hφ_meas)]
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hhc
      (Measure.measurable_rnDeriv μ ρ).aemeasurable
      (ENNReal.measurable_ofReal.comp hφ_meas).aemeasurable
    calc ∫⁻ s, (μ.rnDeriv ρ * fun s ↦ ENNReal.ofReal (φ s)) s ∂ρ
        ≤ (∫⁻ s, μ.rnDeriv ρ s ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) *
            (∫⁻ s, ENNReal.ofReal (φ s) ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) := hmul
      _ ≤ ENNReal.ofReal A₂ * ENNReal.ofReal √(∫ s, φ s ^ 2 ∂ρ) := by
          rw [hφ_rpow]
          exact mul_le_mul_of_nonneg_right hrn_le zero_le
      _ = ENNReal.ofReal (A₂ * √(∫ s, φ s ^ 2 ∂ρ)) := (ENNReal.ofReal_mul hA₂).symm
  have hcs : ∫ s, φ s ∂μ ≤ A₂ * √(∫ s, φ s ^ 2 ∂ρ) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA₂ (Real.sqrt_nonneg _))).mp hcs_enn
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hmeas_le : (1 - mdp.discount) * ∫ s, φ s ^ 2 ∂ρ ≤
      actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k) := by
    have hmono := integral_mono_measure hρk
      (Eventually.of_forall fun s ↦ sq_nonneg (φ s)) hφ2_int_ρk
    rw [integral_smul_measure, ENNReal.toReal_ofReal h1γ.le, smul_eq_mul] at hmono
    refine hmono.trans_eq ?_
    rw [actorObjective_def]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ Real.sq_sqrt ENNReal.toReal_nonneg)
  have hdiv_le : ∫ s, φ s ^ 2 ∂ρ ≤
      (1 - mdp.discount)⁻¹ * actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k) := by
    have h1 := mul_le_mul_of_nonneg_left hmeas_le (inv_nonneg.mpr h1γ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul] at h1
  have hsqrt_le : √(∫ s, φ s ^ 2 ∂ρ) ≤
      (√(1 - mdp.discount))⁻¹ *
        √(actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k)) := by
    calc √(∫ s, φ s ^ 2 ∂ρ)
        ≤ √((1 - mdp.discount)⁻¹ *
            actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k)) :=
          Real.sqrt_le_sqrt hdiv_le
      _ = √((1 - mdp.discount)⁻¹) *
            √(actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k)) :=
          Real.sqrt_mul (inv_nonneg.mpr h1γ.le) _
      _ = (√(1 - mdp.discount))⁻¹ *
            √(actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k)) := by
          rw [Real.sqrt_inv]
  refine ⟨hφ_int_μ, hcs.trans ?_⟩
  calc A₂ * √(∫ s, φ s ^ 2 ∂ρ)
      ≤ A₂ * ((√(1 - mdp.discount))⁻¹ *
          √(actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hA₂
    _ = (A₂ / √(1 - mdp.discount)) *
          √(actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k)) := by ring

private lemma mirrorTarget_term_integrable {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R lam QMax : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ paramBall d R)
    (μ : Measure S) [IsFiniteMeasure μ] (k : ℕ) :
    Integrable (fun s ↦
      (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
        (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
        mdp.tau * (actionEntropy (optPolicy mdp s) -
          actionEntropy (mirrorTarget mdp lam QHat k s))) μ ∧
    Integrable (fun s ↦
      (∫ a, QHat k (s, a) ∂(actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s)) -
        (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) +
        mdp.tau * (actionEntropy (mirrorTarget mdp lam QHat k s) -
          actionEntropy (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s))) μ := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hQ_int : ∀ (π : Kernel S (ActionSpace M)) [IsMarkovKernel π],
      Integrable (fun s ↦ ∫ a, QHat k (s, a) ∂(π s)) μ := fun π _ ↦
    Integrable.of_bound
      ((QHat k).measurable.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
      ‖QHat k‖ (Eventually.of_forall fun s ↦ by
        let _ : IsProbabilityMeasure (π s) := inferInstance
        have hle := norm_integral_le_of_norm_le_const (μ := π s) (C := ‖QHat k‖)
          (Eventually.of_forall fun a ↦ (QHat k).norm_coe_le_norm (s, a))
        rwa [probReal_univ, mul_one] at hle)
  have hEnt_opt : Integrable (fun s ↦ actionEntropy (optPolicy mdp s)) μ :=
    (actionEntropyBorelMap (optPolicy mdp) (hasBoundedActionEntropy_optPolicy mdp)).integrable μ
      |>.congr (Eventually.of_forall fun s ↦ actionEntropyBorelMap_apply _ _ s)
  have hEnt_act : Integrable (fun s ↦ actionEntropy (actorPolicy x hx_meas σ w s)) μ :=
    (actionEntropyBorelMap (actorPolicy x hx_meas σ w)
      (hasBoundedActionEntropy_actorPolicy hx hσ hw)).integrable μ
      |>.congr (Eventually.of_forall fun s ↦ actionEntropyBorelMap_apply _ _ s)
  have hEnt_mir : Integrable (fun s ↦ actionEntropy (mirrorTarget mdp lam QHat k s)) μ := by
    have hm : Measurable fun s : S ↦ actionEntropy (mirrorTarget mdp lam QHat k s) := by
      simp_rw [actionEntropy_def]
      exact (Kernel.measurable_klDiv (mirrorTarget mdp lam QHat k)
        (Kernel.const S (actionLebesgue M))).ennreal_toReal.neg
    refine Integrable.of_bound hm.aestronglyMeasurable (2 * QMax / mdp.tau)
      (Eventually.of_forall fun s ↦ ?_)
    have hmT := hasBoundedLogDensity_mirrorTarget mdp lam QHat k s
    let _ := hmT.isProbabilityMeasure
    rw [Real.norm_eq_abs, actionEntropy_eq_neg_integral_llr _ hmT.ac_lebesgue, abs_neg]
    have hle := norm_integral_le_of_norm_le_const (μ := mirrorTarget mdp lam QHat k s)
      (C := 2 * QMax / mdp.tau) (hmT.ac_lebesgue.ae_le (by
        filter_upwards [abs_llr_mirrorTarget_le mdp hlam hτlam hQMax QHat hQ k s] with a ha
        rwa [Real.norm_eq_abs]))
    simpa [probReal_univ, mul_one, Real.norm_eq_abs] using hle
  refine ⟨((hQ_int _).sub (hQ_int _)).add ((hEnt_opt.sub hEnt_mir).const_mul mdp.tau),
    ((hQ_int _).sub (hQ_int _)).add ((hEnt_mir.sub hEnt_act).const_mul mdp.tau)⟩

private lemma perf_diff_step_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R lam QMax epsCrit : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ paramBall d R) (k : ℕ)
    (hCrit : ∀ sa : S × ActionSpace M,
      |QHat k sa - qValueFn mdp (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w) sa| ≤
        epsCrit)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {A₂ : ℝ}
    (hConc : HasOccupancyConcentrability mdp (optPolicy mdp) ρ A₂)
    (ρk : Measure S) [IsProbabilityMeasure ρk]
    (hρk : ENNReal.ofReal (1 - mdp.discount) • ρ ≤ ρk) :
    expectedValue mdp (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w) ρ -
        expectedValue mdp (optPolicy mdp) ρ ≤
      (1 - mdp.discount)⁻¹ *
          ∫ s, ((∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
            (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
            mdp.tau * (actionEntropy (optPolicy mdp s) -
              actionEntropy (mirrorTarget mdp lam QHat k s)))
            ∂(occMeasure mdp (optPolicy mdp) ρ) +
        (A₂ * (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) /
          (1 - mdp.discount) ^ ((3 : ℝ) / 2)) *
          √(actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ ρk w
            (mirrorTarget mdp lam QHat k)) +
        (2 / (1 - mdp.discount)) * epsCrit := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let πw := actorPolicy x hx_meas σ w
  have hπw : HasBoundedActionEntropy πw := hasBoundedActionEntropy_actorPolicy hx hσ hw
  let μ := occMeasure mdp (optPolicy mdp) ρ
  let _ : IsProbabilityMeasure μ := inferInstance
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  let Qb := qValueBorelMap mdp πw hπw
  have hpd := expectedValue_sub_expectedValue_optPolicy mdp πw hπw ρ
  have hsplit_pt : ∀ s : S,
      (∫ a, qValueFn mdp πw (s, a) ∂(πw s)) -
          (∫ a, qValueFn mdp πw (s, a) ∂(optPolicy mdp s)) +
          mdp.tau * (actionEntropy (optPolicy mdp s) - actionEntropy (πw s)) ≤
        ((∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
            (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
            mdp.tau * (actionEntropy (optPolicy mdp s) -
              actionEntropy (mirrorTarget mdp lam QHat k s))) +
          ((∫ a, QHat k (s, a) ∂(πw s)) -
            (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) +
            mdp.tau * (actionEntropy (mirrorTarget mdp lam QHat k s) - actionEntropy (πw s))) +
          2 * epsCrit := by
    intro s
    have hi_Q_π : Integrable (fun a ↦ qValueFn mdp πw (s, a)) (πw s) :=
      ((Qb.compL (Prod.mk s) (measurable_const.prodMk measurable_id)).integrable (πw s)).congr
        (Eventually.of_forall fun a ↦ (BoundedBorelMap.compL_apply _ _ Qb a).trans
          (qValueBorelMap_apply mdp πw hπw (s, a)))
    have hi_Qh_π : Integrable (fun a ↦ QHat k (s, a)) (πw s) :=
      (((QHat k).compL (Prod.mk s) (measurable_const.prodMk measurable_id)).integrable
        (πw s)).congr (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply _ _ (QHat k) a)
    have hi_Q_opt : Integrable (fun a ↦ qValueFn mdp πw (s, a)) (optPolicy mdp s) :=
      ((Qb.compL (Prod.mk s) (measurable_const.prodMk measurable_id)).integrable
        (optPolicy mdp s)).congr (Eventually.of_forall fun a ↦
          (BoundedBorelMap.compL_apply _ _ Qb a).trans (qValueBorelMap_apply mdp πw hπw (s, a)))
    have hi_Qh_opt : Integrable (fun a ↦ QHat k (s, a)) (optPolicy mdp s) :=
      (((QHat k).compL (Prod.mk s) (measurable_const.prodMk measurable_id)).integrable
        (optPolicy mdp s)).congr (Eventually.of_forall fun a ↦
          BoundedBorelMap.compL_apply _ _ (QHat k) a)
    have hb1 : (∫ a, qValueFn mdp πw (s, a) ∂(πw s)) - (∫ a, QHat k (s, a) ∂(πw s)) ≤
        epsCrit := by
      rw [← integral_sub hi_Q_π hi_Qh_π]
      refine (le_abs_self _).trans ?_
      have hle := norm_integral_le_of_norm_le_const (μ := πw s) (C := epsCrit)
        (Eventually.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hCrit (s, a))
      simpa [Real.norm_eq_abs, probReal_univ, mul_one] using hle
    have hb2 : (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) -
        (∫ a, qValueFn mdp πw (s, a) ∂(optPolicy mdp s)) ≤ epsCrit := by
      rw [← integral_sub hi_Qh_opt hi_Q_opt]
      refine (le_abs_self _).trans ?_
      let _ : IsProbabilityMeasure (optPolicy mdp s) := inferInstance
      have hpr : (optPolicy mdp s).real univ = 1 := probReal_univ
      have hle := norm_integral_le_of_norm_le_const (μ := optPolicy mdp s) (C := epsCrit)
        (Eventually.of_forall fun a ↦ by
          rw [Real.norm_eq_abs]
          exact hCrit (s, a))
      rw [Real.norm_eq_abs, hpr, mul_one] at hle
      exact hle
    linarith
  have hQ_orig_int : Integrable (fun s ↦
      (∫ a, qValueFn mdp πw (s, a) ∂(πw s)) -
        (∫ a, qValueFn mdp πw (s, a) ∂(optPolicy mdp s)) +
        mdp.tau * (actionEntropy (optPolicy mdp s) - actionEntropy (πw s))) μ := by
    have h1 : Integrable (fun s ↦ ∫ a, qValueFn mdp πw (s, a) ∂(πw s)) μ :=
      Integrable.of_bound
        ((Qb.measurable.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable.congr
          (Eventually.of_forall fun s ↦ integral_congr_ae (Eventually.of_forall fun a ↦
            qValueBorelMap_apply mdp πw hπw (s, a))))
        ‖Qb‖ (Eventually.of_forall fun s ↦ by
          have heq : (∫ a, qValueFn mdp πw (s, a) ∂(πw s)) = ∫ a, Qb (s, a) ∂(πw s) :=
            integral_congr_ae (Eventually.of_forall fun a ↦
              (qValueBorelMap_apply mdp πw hπw (s, a)).symm)
          rw [heq]
          simpa [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := πw s)
            (C := ‖Qb‖) (Eventually.of_forall fun a ↦ Qb.norm_coe_le_norm (s, a)))
    have h2 : Integrable (fun s ↦ ∫ a, qValueFn mdp πw (s, a) ∂(optPolicy mdp s)) μ :=
      Integrable.of_bound
        ((Qb.measurable.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable.congr
          (Eventually.of_forall fun s ↦ integral_congr_ae (Eventually.of_forall fun a ↦
            qValueBorelMap_apply mdp πw hπw (s, a))))
        ‖Qb‖ (Eventually.of_forall fun s ↦ by
          let _ : IsProbabilityMeasure (optPolicy mdp s) := inferInstance
          have hpr : (optPolicy mdp s).real univ = 1 := probReal_univ
          have heq : (∫ a, qValueFn mdp πw (s, a) ∂(optPolicy mdp s)) =
              ∫ a, Qb (s, a) ∂(optPolicy mdp s) :=
            integral_congr_ae (Eventually.of_forall fun a ↦
              (qValueBorelMap_apply mdp πw hπw (s, a)).symm)
          rw [heq]
          have hle := norm_integral_le_of_norm_le_const (μ := optPolicy mdp s) (C := ‖Qb‖)
            (Eventually.of_forall fun a ↦ Qb.norm_coe_le_norm (s, a))
          rwa [hpr, mul_one] at hle)
    have h3 : Integrable (fun s ↦ actionEntropy (optPolicy mdp s)) μ :=
      (actionEntropyBorelMap (optPolicy mdp) (hasBoundedActionEntropy_optPolicy mdp)).integrable μ
        |>.congr (Eventually.of_forall fun s ↦ actionEntropyBorelMap_apply _ _ s)
    have h4 : Integrable (fun s ↦ actionEntropy (πw s)) μ :=
      (actionEntropyBorelMap πw hπw).integrable μ |>.congr
        (Eventually.of_forall fun s ↦ actionEntropyBorelMap_apply _ _ s)
    exact (h1.sub h2).add ((h3.sub h4).const_mul mdp.tau)
  obtain ⟨hi_reg, hi_proj⟩ := mirrorTarget_term_integrable mdp hx hσ hlam hτlam hQMax QHat hQ hw μ k
  let fReg : S → ℝ := fun s ↦
    (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
      (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
      mdp.tau * (actionEntropy (optPolicy mdp s) - actionEntropy (mirrorTarget mdp lam QHat k s))
  let fProj : S → ℝ := fun s ↦
    (∫ a, QHat k (s, a) ∂(πw s)) -
      (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) +
      mdp.tau * (actionEntropy (mirrorTarget mdp lam QHat k s) - actionEntropy (πw s))
  have hμ_int : ∫ s,
      ((∫ a, qValueFn mdp πw (s, a) ∂(πw s)) -
        (∫ a, qValueFn mdp πw (s, a) ∂(optPolicy mdp s)) +
        mdp.tau * (actionEntropy (optPolicy mdp s) - actionEntropy (πw s))) ∂μ ≤
      (∫ s, fReg s ∂μ) + (∫ s, fProj s ∂μ) + 2 * epsCrit := by
    calc ∫ s, _ ∂μ
        ≤ ∫ s, (fReg s + fProj s + 2 * epsCrit) ∂μ :=
          integral_mono hQ_orig_int ((hi_reg.add hi_proj).add (integrable_const _)) hsplit_pt
      _ = (∫ s, fReg s ∂μ) + (∫ s, fProj s ∂μ) + 2 * epsCrit := by
          rw [integral_add (f := fun s ↦ fReg s + fProj s) (g := fun _ ↦ 2 * epsCrit)
              (hi_reg.add hi_proj) (integrable_const _),
            integral_add (f := fReg) (g := fProj) hi_reg hi_proj,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hproj_pt : ∀ s : S,
      (∫ a, QHat k (s, a) ∂(πw s)) - (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) +
          mdp.tau * (actionEntropy (mirrorTarget mdp lam QHat k s) - actionEntropy (πw s)) ≤
        (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) *
          √(klDiv (πw s) (mirrorTarget mdp lam QHat k s)).toReal := by
    intro s
    have hne := klDiv_actorPolicy_ne_top_of_boundedLogDensity x hx_meas hσ w s
      (hasBoundedLogDensity_mirrorTarget mdp lam QHat k s)
    let Qs := (QHat k).compL (Prod.mk s) (measurable_const.prodMk measurable_id)
    have hQs_norm : ‖Qs‖ ≤ QMax := by
      refine (BoundedBorelMap.norm_le hQMax).mpr fun a ↦ ?_
      rw [BoundedBorelMap.compL_apply]
      exact ((QHat k).norm_coe_le_norm (s, a)).trans (hQ k)
    have hp1 : (∫ a, QHat k (s, a) ∂(πw s)) -
          (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) ≤
        √2 * QMax * √(klDiv (πw s) (mirrorTarget mdp lam QHat k s)).toReal := by
      have hp := abs_integral_sub_le_norm_mul_sqrt_two_klDiv (πw s)
        (mirrorTarget mdp lam QHat k s) hne Qs
      simp_rw [Qs, BoundedBorelMap.compL_apply] at hp
      calc (∫ a, QHat k (s, a) ∂(πw s)) -
            (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s))
          ≤ |∫ a, QHat k (s, a) ∂(πw s) -
              ∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)| := le_abs_self _
        _ ≤ ‖Qs‖ * √(2 * (klDiv (πw s) (mirrorTarget mdp lam QHat k s)).toReal) := hp
        _ ≤ QMax * (√2 * √(klDiv (πw s) (mirrorTarget mdp lam QHat k s)).toReal) := by
            rw [Real.sqrt_mul zero_le_two]
            exact mul_le_mul_of_nonneg_right hQs_norm (by positivity)
        _ = √2 * QMax * √(klDiv (πw s) (mirrorTarget mdp lam QHat k s)).toReal := by ring
    have hp2 : actionEntropy (mirrorTarget mdp lam QHat k s) - actionEntropy (πw s) ≤
        entropyKLContConst mdp σ R QMax *
          √(klDiv (πw s) (mirrorTarget mdp lam QHat k s)).toReal := by
      calc actionEntropy (mirrorTarget mdp lam QHat k s) - actionEntropy (πw s)
          ≤ |actionEntropy (mirrorTarget mdp lam QHat k s) - actionEntropy (πw s)| := le_abs_self _
        _ = |actionEntropy (πw s) - actionEntropy (mirrorTarget mdp lam QHat k s)| :=
            abs_sub_comm _ _
        _ ≤ entropyKLContConst mdp σ R QMax *
              √(klDiv (πw s) (mirrorTarget mdp lam QHat k s)).toReal :=
            abs_actionEntropy_actorPolicy_sub_mirrorTarget_le mdp hx hσ hlam hτlam hQMax QHat hQ
              hw k s
    have hcomb := add_le_add hp1 (mul_le_mul_of_nonneg_left hp2 mdp.tau_pos.le)
    linarith
  obtain ⟨hi_sqrt, hcs_le⟩ := occMeasure_sqrt_klDiv_le mdp hx hσ hlam hτlam hQMax QHat hQ hw ρ
    hConc ρk hρk k
  have hC_nn : 0 ≤ √2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hQMax)
      (mul_nonneg mdp.tau_pos.le (entropyKLContConst_nonneg mdp hσ hQMax))
  have hproj_int : ∫ s,
      ((∫ a, QHat k (s, a) ∂(πw s)) - (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) +
        mdp.tau * (actionEntropy (mirrorTarget mdp lam QHat k s) - actionEntropy (πw s))) ∂μ ≤
      (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) *
        ((A₂ / √(1 - mdp.discount)) *
          √(actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k))) := by
    calc ∫ s, _ ∂μ
        ≤ ∫ s, (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) *
            √(klDiv (πw s) (mirrorTarget mdp lam QHat k s)).toReal ∂μ :=
          integral_mono hi_proj (hi_sqrt.const_mul _) hproj_pt
      _ = (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) *
            ∫ s, √(klDiv (πw s) (mirrorTarget mdp lam QHat k s)).toReal ∂μ :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs_le hC_nn
  have hrpow32 : (1 - mdp.discount) * √(1 - mdp.discount) =
      (1 - mdp.discount) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => lhs; rw [← Real.rpow_one (1 - mdp.discount)]
    rw [← Real.rpow_add h1γ]
    norm_num
  have halg_eq : (1 - mdp.discount)⁻¹ *
      ((√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) *
        ((A₂ / √(1 - mdp.discount)) *
          √(actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k)))) =
      (A₂ * (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) /
        (1 - mdp.discount) ^ ((3 : ℝ) / 2)) *
        √(actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k)) := by
    rw [← hrpow32]
    field_simp [h1γ.ne', (Real.sqrt_pos.mpr h1γ).ne']
  rw [hpd]
  dsimp only [fReg, fProj] at hμ_int
  have htot := mul_le_mul_of_nonneg_left
    (hμ_int.trans (add_le_add (add_le_add le_rfl hproj_int) le_rfl)) (inv_nonneg.mpr h1γ.le)
  calc (1 - mdp.discount)⁻¹ * ∫ s, _ ∂μ
      ≤ (1 - mdp.discount)⁻¹ * ((∫ s, ((∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
            (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
            mdp.tau * (actionEntropy (optPolicy mdp s) -
              actionEntropy (mirrorTarget mdp lam QHat k s))) ∂μ) +
          (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) *
            ((A₂ / √(1 - mdp.discount)) *
              √(actorObjective x hx_meas σ ρk w (mirrorTarget mdp lam QHat k))) +
          2 * epsCrit) := htot
    _ = _ := by
        rw [mul_add, mul_add, halg_eq]
        ring

/-! ### Theorem 1 (`thm:conv_1` / `thm:main_final_bound`) -/

/-- **Theorem 1, explicit constant (`\label{thm:conv_1}`,
`main_arxiv.tex` Eq. (395)–(405), (994)–(1000))**: under Assumptions 1 and 2 and $0 < \tau\lambda
< 1$, for all $n \ge 1$,
$$\min_{0 \le r \le n-1} V_\tau^{\pi_{w^r}}(\rho) - V_\tau^{\pi^*}(\rho) \le
  \mathrm{C}\left(\lambda\left(\frac{1}{\lambda^2 n} + 1\right) +
    \frac{1}{n}\sum_{k=0}^{n-1}(J_k(w^k, \pi^k) - J_k(w_*^k, \pi^k))^{1/2} +
    \varepsilon_{\mathrm{approx}}(n)\right),$$
with $\mathrm{C} = \mathrm{convFirstBoundConst}$ independent of $\lambda, h, n, w_0,
\widehat{Q}$. -/
theorem thm_conv_1_explicit {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ paramBall d R) {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1)
    (h : ℝ) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QMax epsCrit : ℝ} {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hOracle : IsCriticOracle mdp
      (fun k ↦ actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ
        (actorIter mdp x (isBoundedFeatureMap_iff.mp hx).1 σ R χ lam h ρ w₀ QHat k))
      QHat QMax epsCrit)
    {A₂ : ℝ} (hConc : HasOccupancyConcentrability mdp (optPolicy mdp) ρ A₂)
    {n : ℕ} (hn : 1 ≤ n) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let wSeq := fun k ↦ actorIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
    let wStar := fun k ↦ actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat k
    let ρSeq := fun k ↦ replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
    let πSeq := mirrorTarget mdp lam QHat
    (Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun r ↦ expectedValue mdp (actorPolicy x hx_meas σ (wSeq r)) ρ -
          expectedValue mdp (optPolicy mdp) ρ) ≤
      convFirstBoundConst mdp ρ σ R QMax A₂ *
        (lam * (1 / (lam ^ 2 * (n : ℝ)) + 1) +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
              actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) +
          approxError x hx_meas σ R epsCrit ρSeq πSeq n) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hR : 0 ≤ R := (norm_nonneg w₀).trans (mem_closedBall_zero_iff.mp hw₀)
  have hlam : 0 < lam := (mul_pos_iff_of_pos_left mdp.tau_pos).mp hlam_pos
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  obtain ⟨heps, hQMax, _, hQ, hCrit⟩ := isCriticOracle_iff.mp hOracle
  have hA₂ : 0 ≤ A₂ := (hasOccupancyConcentrability_iff.mp hConc).1
  let wSeq := fun k ↦ actorIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
  let wStar := fun k ↦ actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat k
  let ρSeq := fun k ↦ replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
  let πSeq := mirrorTarget mdp lam QHat
  have hwSeq_mem : ∀ k, wSeq k ∈ paramBall d R := fun k ↦ by
    dsimp only [wSeq]; rw [actorIter_def]
    exact projectedSACState_fst_mem_paramBall mdp x hx_meas σ hR χ lam h ρ hw₀ πSeq k
  have hprob : ∀ k, IsProbabilityMeasure (ρSeq k) := fun k ↦
    isProbabilityMeasure_replayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat k
  have hρ_le : ∀ k, ENNReal.ofReal (1 - mdp.discount) • ρ ≤ ρSeq k := fun k ↦ by
    dsimp only [ρSeq]
    rw [replayIter_def, projectedSACState_snd_eq_emaReplaySeq]
    exact emaReplaySeq_ge_one_sub_discount_smul mdp ρ hχ₀ hχ₁ _ k
  have hobj_sqrt_split : ∀ k : ℕ,
      √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k)) ≤
        √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
            actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) +
          √(actorApproxError x hx_meas σ R (ρSeq k) (πSeq k)) := by
    intro k
    have hmin := (actorMinimizer_mem_and_isMinOn mdp hx hσ hR hχ₀ hχ₁ h ρ w₀ QHat k).2
    have hdiff_nn : 0 ≤ actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
        actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k) :=
      sub_nonneg.mpr (hmin (hwSeq_mem k))
    have hstar_nn : 0 ≤ actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k) := by
      rw [actorObjective_def]
      exact integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    have hsplit : √((actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
          actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) +
          actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) ≤
        √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
            actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) +
          √(actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) := by
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      nlinarith [Real.sq_sqrt hdiff_nn, Real.sq_sqrt hstar_nn,
        Real.sqrt_nonneg (actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
          actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)),
        Real.sqrt_nonneg (actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k))]
    rw [sub_add_cancel] at hsplit
    have hact :=
      actorApproxError_eq_actorObjective_actorMinimizer mdp hx hσ hR hχ₀ hχ₁ h ρ w₀ QHat k
    dsimp only at hact
    change actorApproxError x hx_meas σ R (ρSeq k) (πSeq k) =
      actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k) at hact
    conv_rhs at hsplit => rhs; rw [← hact]
    exact hsplit
  set cConc := A₂ * (√2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax) /
    (1 - mdp.discount) ^ ((3 : ℝ) / 2)
  have hcConc_nn : 0 ≤ cConc := by
    have h2 : 0 ≤ √2 * QMax + mdp.tau * entropyKLContConst mdp σ R QMax :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hQMax)
        (mul_nonneg mdp.tau_pos.le (entropyKLContConst_nonneg mdp hσ hQMax))
    exact div_nonneg (mul_nonneg hA₂ h2) (Real.rpow_nonneg h1γ.le _)
  have hterm : ∀ k : ℕ,
      expectedValue mdp (actorPolicy x hx_meas σ (wSeq k)) ρ -
          expectedValue mdp (optPolicy mdp) ρ ≤
        (1 - mdp.discount)⁻¹ *
            ∫ s, ((∫ a, QHat k (s, a) ∂(πSeq k s)) - (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
              mdp.tau * (actionEntropy (optPolicy mdp s) - actionEntropy (πSeq k s)))
              ∂(occMeasure mdp (optPolicy mdp) ρ) +
          cConc * (√(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
              actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) +
            √(actorApproxError x hx_meas σ R (ρSeq k) (πSeq k))) +
          (2 / (1 - mdp.discount)) * epsCrit := by
    intro k
    let _ := hprob k
    have hp := perf_diff_step_le mdp hx hσ hlam hlam_lt.le hQMax QHat hQ (hwSeq_mem k) k
      (hCrit k) ρ hConc (ρSeq k) (hρ_le k)
    exact hp.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hobj_sqrt_split k) hcConc_nn)) le_rfl)
  have hsum : ∑ k ∈ Finset.range n,
      (expectedValue mdp (actorPolicy x hx_meas σ (wSeq k)) ρ -
        expectedValue mdp (optPolicy mdp) ρ) ≤
      (1 - mdp.discount)⁻¹ *
          (lam⁻¹ * ∫ s, (klDiv (optPolicy mdp s) (actionLebesgue M)).toReal
              ∂(occMeasure mdp (optPolicy mdp) ρ) +
            (n : ℝ) * lam / 2 * (QMax + mdp.tau * (2 * QMax / mdp.tau)) ^ 2) +
        cConc * ((∑ k ∈ Finset.range n,
            √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
              actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k))) +
          ∑ k ∈ Finset.range n, √(actorApproxError x hx_meas σ R (ρSeq k) (πSeq k))) +
        (n : ℝ) * ((2 / (1 - mdp.discount)) * epsCrit) := by
    have hreg := mirror_regret_sum mdp ρ hlam hlam_lt.le hQMax QHat hQ n
    simp only [mirrorTarget_zero, Kernel.const_apply] at hreg
    calc ∑ k ∈ Finset.range n, (expectedValue mdp (actorPolicy x hx_meas σ (wSeq k)) ρ -
            expectedValue mdp (optPolicy mdp) ρ)
        ≤ ∑ k ∈ Finset.range n,
            ((1 - mdp.discount)⁻¹ *
              ∫ s, ((∫ a, QHat k (s, a) ∂(πSeq k s)) -
                (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
                mdp.tau * (actionEntropy (optPolicy mdp s) - actionEntropy (πSeq k s)))
                ∂(occMeasure mdp (optPolicy mdp) ρ) +
              cConc * (√(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
                  actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) +
                √(actorApproxError x hx_meas σ R (ρSeq k) (πSeq k))) +
              (2 / (1 - mdp.discount)) * epsCrit) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (1 - mdp.discount)⁻¹ *
              (∑ k ∈ Finset.range n,
                ∫ s, ((∫ a, QHat k (s, a) ∂(πSeq k s)) -
                  (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
                  mdp.tau * (actionEntropy (optPolicy mdp s) - actionEntropy (πSeq k s)))
                  ∂(occMeasure mdp (optPolicy mdp) ρ)) +
            cConc * ((∑ k ∈ Finset.range n,
                √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
                  actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k))) +
              ∑ k ∈ Finset.range n, √(actorApproxError x hx_meas σ R (ρSeq k) (πSeq k))) +
            (n : ℝ) * ((2 / (1 - mdp.discount)) * epsCrit) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hreg (inv_nonneg.mpr h1γ.le))
            le_rfl) le_rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne_range : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hinf_le_avg :
      (Finset.range n).inf' hne_range
          (fun r ↦ expectedValue mdp (actorPolicy x hx_meas σ (wSeq r)) ρ -
            expectedValue mdp (optPolicy mdp) ρ) ≤
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (expectedValue mdp (actorPolicy x hx_meas σ (wSeq k)) ρ -
            expectedValue mdp (optPolicy mdp) ρ) := by
    have hmul : (n : ℝ) * (Finset.range n).inf' hne_range
        (fun r ↦ expectedValue mdp (actorPolicy x hx_meas σ (wSeq r)) ρ -
          expectedValue mdp (optPolicy mdp) ρ) ≤
        ∑ k ∈ Finset.range n, (expectedValue mdp (actorPolicy x hx_meas σ (wSeq k)) ρ -
          expectedValue mdp (optPolicy mdp) ρ) := by
      calc (n : ℝ) * (Finset.range n).inf' hne_range _
          = ∑ _k ∈ Finset.range n, (Finset.range n).inf' hne_range
              (fun r ↦ expectedValue mdp (actorPolicy x hx_meas σ (wSeq r)) ρ -
                expectedValue mdp (optPolicy mdp) ρ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range n, (expectedValue mdp (actorPolicy x hx_meas σ (wSeq k)) ρ -
              expectedValue mdp (optPolicy mdp) ρ) :=
            Finset.sum_le_sum fun k hk ↦ Finset.inf'_le
              (fun r ↦ expectedValue mdp (actorPolicy x hx_meas σ (wSeq r)) ρ -
                expectedValue mdp (optPolicy mdp) ρ) hk
    calc (Finset.range n).inf' hne_range _
        = (n : ℝ)⁻¹ * ((n : ℝ) * (Finset.range n).inf' hne_range _) := by
            rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, _ :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hn_pos.le)
  have havg_le : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (expectedValue mdp (actorPolicy x hx_meas σ (wSeq k)) ρ -
        expectedValue mdp (optPolicy mdp) ρ) ≤
      (1 / (lam * (n : ℝ))) * ((1 - mdp.discount)⁻¹ *
          ∫ s, (klDiv (optPolicy mdp s) (actionLebesgue M)).toReal
            ∂(occMeasure mdp (optPolicy mdp) ρ)) +
        lam * ((QMax + mdp.tau * (2 * QMax / mdp.tau)) ^ 2 / (2 * (1 - mdp.discount))) +
        cConc * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
            actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k))) +
        cConc * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          √(actorApproxError x hx_meas σ R (ρSeq k) (πSeq k))) +
        (2 / (1 - mdp.discount)) * epsCrit := by
    have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    refine hdiv.trans_eq ?_
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have h1γ_ne : 1 - mdp.discount ≠ 0 := h1γ.ne'
    field_simp
    ring
  set C := convFirstBoundConst mdp ρ σ R QMax A₂
  have hc1 : (1 - mdp.discount)⁻¹ *
      ∫ s, (klDiv (optPolicy mdp s) (actionLebesgue M)).toReal
        ∂(occMeasure mdp (optPolicy mdp) ρ) ≤ C := le_max_left _ _
  have hc2 : (QMax + mdp.tau * (2 * QMax / mdp.tau)) ^ 2 / (2 * (1 - mdp.discount)) ≤ C :=
    le_max_of_le_right (le_max_left _ _)
  have hc3 : cConc ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hc4 : 2 / (1 - mdp.discount) ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h1 : 0 ≤ 1 / (lam * (n : ℝ)) := by positivity
  have h2 : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
        actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  have h3 : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      √(actorApproxError x hx_meas σ R (ρSeq k) (πSeq k)) :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  have hlam_id : 1 / (lam * (n : ℝ)) + lam = lam * (1 / (lam ^ 2 * (n : ℝ)) + 1) := by
    field_simp [hlam.ne', hn_pos.ne']
  calc (Finset.range n).inf' hne_range _
      ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, _ := hinf_le_avg
    _ ≤ (1 / (lam * (n : ℝ))) * ((1 - mdp.discount)⁻¹ *
          ∫ s, (klDiv (optPolicy mdp s) (actionLebesgue M)).toReal
            ∂(occMeasure mdp (optPolicy mdp) ρ)) +
          lam * ((QMax + mdp.tau * (2 * QMax / mdp.tau)) ^ 2 / (2 * (1 - mdp.discount))) +
          cConc * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
              actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k))) +
          cConc * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            √(actorApproxError x hx_meas σ R (ρSeq k) (πSeq k))) +
          (2 / (1 - mdp.discount)) * epsCrit := havg_le
    _ ≤ (1 / (lam * (n : ℝ))) * C + lam * C + C * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
              actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k))) +
          C * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            √(actorApproxError x hx_meas σ R (ρSeq k) (πSeq k))) + C * epsCrit := by
        gcongr
    _ = C * (lam * (1 / (lam ^ 2 * (n : ℝ)) + 1) +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
              actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) +
          approxError x hx_meas σ R epsCrit ρSeq πSeq n) := by
        rw [← hlam_id, approxError_def]
        ring

/-- **Theorem 1 (`\label{thm:conv_1}`,
`main_arxiv.tex` Eq. (395)–(405))**: existential outer-constant form. -/
theorem thm_conv_1 {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ paramBall d R) {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1)
    (h : ℝ) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QMax epsCrit : ℝ} {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hOracle : IsCriticOracle mdp
      (fun k ↦ actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ
        (actorIter mdp x (isBoundedFeatureMap_iff.mp hx).1 σ R χ lam h ρ w₀ QHat k))
      QHat QMax epsCrit)
    {A₂ : ℝ} (hConc : HasOccupancyConcentrability mdp (optPolicy mdp) ρ A₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 1 ≤ n),
      let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
      let wSeq := fun k ↦ actorIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
      let wStar := fun k ↦ actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat k
      let ρSeq := fun k ↦ replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
      let πSeq := mirrorTarget mdp lam QHat
      (Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun r ↦ expectedValue mdp (actorPolicy x hx_meas σ (wSeq r)) ρ -
            expectedValue mdp (optPolicy mdp) ρ) ≤
        C * (lam * (1 / (lam ^ 2 * (n : ℝ)) + 1) +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
              actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) +
          approxError x hx_meas σ R epsCrit ρSeq πSeq n) :=
  ⟨convFirstBoundConst mdp ρ σ R QMax A₂, convFirstBoundConst_nonneg mdp ρ σ R QMax A₂,
    fun {_n} hn ↦
      thm_conv_1_explicit mdp hx hσ hw₀ hχ₀ hχ₁ h ρ hlam_pos hlam_lt hOracle hConc hn⟩

/-! ### Theorem 3 (`thm:tuned_convergence_rate`) -/

/-- Upper bound on `actorTrackingConst` depending only on an explicit curvature cap
`RCurv ≥ criticCurvatureSup QHat`, completely independent of $\widehat{Q}, \lambda, h, n, w_0$. -/
def actorTrackingConstBound {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R χ QMax RCurv : ℝ) : ℝ :=
  let κ := (1 - mdp.discount) * (2 - RCurv / mdp.tau) *
    gaussianSquashConst σ R * featureMinEigenvalue x ρ
  let L := 2 + RCurv / mdp.tau
  let C₃ := √(actorGradBound σ mdp QMax + L * R)
  let C_init := 8 * R ^ 2 / κ
  let C_drift := κ⁻¹ * (16 * QMax + 4 * χ * mirrorKLBound mdp σ R QMax)
  let C_track := 4 * C_drift / κ ^ 2
  C₃ * (max C_init C_track) ^ ((1 : ℝ) / 4)

theorem actorTrackingConstBound_nonneg {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (ρ : Measure S)
    (hpos : HasPosFeatureEigenvalue x ρ) (σ : Fin M → ℝ) (R χ QMax : ℝ)
    {RCurv : ℝ} (hcurv : RCurv / 2 < mdp.tau) :
    0 ≤ actorTrackingConstBound mdp x ρ σ R χ QMax RCurv := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have h2m : 0 < 2 - RCurv / mdp.tau := by
    have hlt : RCurv / mdp.tau < 2 := (div_lt_iff₀ mdp.tau_pos).mpr (by linarith)
    linarith
  have hκ : 0 < (1 - mdp.discount) * (2 - RCurv / mdp.tau) *
      gaussianSquashConst σ R * featureMinEigenvalue x ρ :=
    mul_pos (mul_pos (mul_pos h1γ h2m) (gaussianSquashConst_pos σ R))
      (hasPosFeatureEigenvalue_iff.mp hpos)
  dsimp only [actorTrackingConstBound]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (le_max_of_le_left (div_nonneg (by positivity) hκ.le)) _)

private lemma actorTrackingConst_le_bound {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (ρ : Measure S)
    (hpos : HasPosFeatureEigenvalue x ρ) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    {R χ QMax : ℝ} (hR : 0 ≤ R) (hχ : 0 ≤ χ) (hQMax : 0 ≤ QMax)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ} {RCurv : ℝ}
    (hcurv : RCurv / 2 < mdp.tau) (hRQ : criticCurvatureSup QHat ≤ RCurv) :
    actorTrackingConst mdp x ρ σ R χ QMax QHat ≤
      actorTrackingConstBound mdp x ρ σ R χ QMax RCurv := by
  have hcurvQ : criticCurvatureSup QHat / 2 < mdp.tau := by linarith
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have h2m_b : 0 < 2 - RCurv / mdp.tau := by
    have hlt : RCurv / mdp.tau < 2 := (div_lt_iff₀ mdp.tau_pos).mpr (by linarith)
    linarith
  have hκ_pos : 0 < (1 - mdp.discount) * (2 - RCurv / mdp.tau) *
      gaussianSquashConst σ R * featureMinEigenvalue x ρ :=
    mul_pos (mul_pos (mul_pos h1γ h2m_b) (gaussianSquashConst_pos σ R))
      (hasPosFeatureEigenvalue_iff.mp hpos)
  have hκ_le : (1 - mdp.discount) * (2 - RCurv / mdp.tau) *
      gaussianSquashConst σ R * featureMinEigenvalue x ρ ≤
      actorStrongConvexConst mdp x ρ σ R QHat := by
    rw [actorStrongConvexConst_def]
    have hdiv : criticCurvatureSup QHat / mdp.tau ≤ RCurv / mdp.tau :=
      div_le_div_of_nonneg_right hRQ mdp.tau_pos.le
    have hsub : 2 - RCurv / mdp.tau ≤ 2 - criticCurvatureSup QHat / mdp.tau := by linarith
    have hc := (gaussianSquashConst_pos σ R).le
    have hlam := (hasPosFeatureEigenvalue_iff.mp hpos).le
    gcongr
  have hL_le : actorSmoothConst mdp QHat ≤ 2 + RCurv / mdp.tau := by
    rw [actorSmoothConst_def]
    linarith [div_le_div_of_nonneg_right hRQ mdp.tau_pos.le]
  have hC3_le : √(actorGradBound σ mdp QMax + actorSmoothConst mdp QHat * R) ≤
      √(actorGradBound σ mdp QMax + (2 + RCurv / mdp.tau) * R) :=
    Real.sqrt_le_sqrt (by gcongr)
  have hCi_le : 8 * R ^ 2 / actorStrongConvexConst mdp x ρ σ R QHat ≤
      8 * R ^ 2 / ((1 - mdp.discount) * (2 - RCurv / mdp.tau) *
        gaussianSquashConst σ R * featureMinEigenvalue x ρ) :=
    div_le_div_of_nonneg_left (by positivity) hκ_pos hκ_le
  have hkl_nn : 0 ≤ mirrorKLBound mdp σ R QMax := mirrorKLBound_nonneg mdp hσ hR hQMax
  have hnum_nn : 0 ≤ 16 * QMax + 4 * χ * mirrorKLBound mdp σ R QMax := by positivity
  have hdrift_le : mirrorDriftConst mdp x ρ σ R χ QMax QHat ≤
      ((1 - mdp.discount) * (2 - RCurv / mdp.tau) *
        gaussianSquashConst σ R * featureMinEigenvalue x ρ)⁻¹ *
        (16 * QMax + 4 * χ * mirrorKLBound mdp σ R QMax) := by
    rw [mirrorDriftConst_def]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ hκ_pos hκ_le)) hnum_nn
  have hCt_le : 4 * mirrorDriftConst mdp x ρ σ R χ QMax QHat /
        (actorStrongConvexConst mdp x ρ σ R QHat) ^ 2 ≤
      4 * (((1 - mdp.discount) * (2 - RCurv / mdp.tau) *
          gaussianSquashConst σ R * featureMinEigenvalue x ρ)⁻¹ *
          (16 * QMax + 4 * χ * mirrorKLBound mdp σ R QMax)) /
        ((1 - mdp.discount) * (2 - RCurv / mdp.tau) *
          gaussianSquashConst σ R * featureMinEigenvalue x ρ) ^ 2 := by
    have hdrift_nn := mirrorDriftConst_nonneg mdp ρ hpos hσ hR hχ hQMax hcurvQ
    exact div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos hκ_pos)
      (pow_le_pow_left₀ hκ_pos.le hκ_le 2)
  have hmax_nn : 0 ≤ max (8 * R ^ 2 / actorStrongConvexConst mdp x ρ σ R QHat)
      (4 * mirrorDriftConst mdp x ρ σ R χ QMax QHat /
        (actorStrongConvexConst mdp x ρ σ R QHat) ^ 2) :=
    le_max_of_le_left (div_nonneg (by positivity)
      (actorStrongConvexConst_pos mdp ρ σ R QHat hcurvQ hpos).le)
  have hmax_le : max (8 * R ^ 2 / actorStrongConvexConst mdp x ρ σ R QHat)
        (4 * mirrorDriftConst mdp x ρ σ R χ QMax QHat /
          (actorStrongConvexConst mdp x ρ σ R QHat) ^ 2) ^ ((1 : ℝ) / 4) ≤
      max (8 * R ^ 2 / ((1 - mdp.discount) * (2 - RCurv / mdp.tau) *
          gaussianSquashConst σ R * featureMinEigenvalue x ρ))
        (4 * (((1 - mdp.discount) * (2 - RCurv / mdp.tau) *
            gaussianSquashConst σ R * featureMinEigenvalue x ρ)⁻¹ *
            (16 * QMax + 4 * χ * mirrorKLBound mdp σ R QMax)) /
          ((1 - mdp.discount) * (2 - RCurv / mdp.tau) *
            gaussianSquashConst σ R * featureMinEigenvalue x ρ) ^ 2) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hmax_nn (max_le_max hCi_le hCt_le) (by norm_num)
  rw [actorTrackingConst_def]
  exact mul_le_mul hC3_le hmax_le (Real.rpow_nonneg hmax_nn _) (Real.sqrt_nonneg _)

/-- Tuned finite-time convergence constant $C$ from Theorem 3
(`\label{thm:tuned_convergence_rate}`, `main_arxiv.tex` Eq. (1927)–(1935)), independent of $N$
and $\widehat{Q}$. -/
def tunedConvergenceConst {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R χ h QMax A₂ RCurv : ℝ) : ℝ :=
  let ϑ := min mdp.tau⁻¹ χ⁻¹
  let C₀ := max (convFirstBoundConst mdp ρ σ R QMax A₂)
    (convFirstBoundConst mdp ρ σ R QMax A₂ *
      actorTrackingConstBound mdp x ρ σ R χ QMax RCurv)
  C₀ * max (2 / ϑ + ϑ / 2 + (1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4)) 1

theorem tunedConvergenceConst_nonneg {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R χ h QMax A₂ RCurv : ℝ) :
    0 ≤ tunedConvergenceConst mdp x ρ σ R χ h QMax A₂ RCurv := by
  dsimp only [tunedConvergenceConst]
  exact mul_nonneg (le_max_of_le_left (convFirstBoundConst_nonneg mdp ρ σ R QMax A₂))
    (le_max_of_le_right zero_le_one)

/-- **Theorem 3, uniform curvature-cap form (`\label{thm:tuned_convergence_rate}`,
`main_arxiv.tex` L498–506, L1892–1936)**: valid even when the critic sequence $\widehat{Q}^{(N)}$
varies with horizon $N$ provided curvature remains uniformly bounded by $R_{\mathrm{curv}} < 2\tau$
and $0 < h < \frac{\tau}{2\tau + R_{\mathrm{curv}}}$. -/
theorem thm_tuned_convergence_rate_of_curvBound
    {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ paramBall d R) {χ h : ℝ} (hχ : 0 < χ) (hh₀ : 0 < h)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hpos : HasPosFeatureEigenvalue x ρ)
    {QMax epsCrit A₂ RCurv : ℝ} (hcurv : RCurv / 2 < mdp.tau)
    (hh_lt : h < mdp.tau / (2 * mdp.tau + RCurv))
    (hConc : HasOccupancyConcentrability mdp (optPolicy mdp) ρ A₂)
    {QHat : ℕ → ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hQHat : ∀ N : ℕ, 1 ≤ N →
      let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
      let ϑ := min mdp.tau⁻¹ χ⁻¹
      let lam := ϑ / (2 * (N : ℝ) ^ ((4 : ℝ) / 5))
      IsCriticOracle mdp
          (fun k ↦ actorPolicy x hx_meas σ
            (actorIter mdp x hx_meas σ R χ lam h ρ w₀ (QHat N) k))
          (QHat N) QMax epsCrit ∧
        HasBoundedCriticCurvature (QHat N) ∧ criticCurvatureSup (QHat N) ≤ RCurv)
    {N : ℕ} (hN : 1 ≤ N) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let ϑ := min mdp.tau⁻¹ χ⁻¹
    let lam := ϑ / (2 * (N : ℝ) ^ ((4 : ℝ) / 5))
    let wSeq := fun k ↦ actorIter mdp x hx_meas σ R χ lam h ρ w₀ (QHat N) k
    let ρSeq := fun k ↦ replayIter mdp x hx_meas σ R χ lam h ρ w₀ (QHat N) k
    let πSeq := mirrorTarget mdp lam (QHat N)
    (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun r ↦ expectedValue mdp (actorPolicy x hx_meas σ (wSeq r)) ρ -
          expectedValue mdp (optPolicy mdp) ρ) ≤
      tunedConvergenceConst mdp x ρ σ R χ h QMax A₂ RCurv *
        ((N : ℝ) ^ (-(1 : ℝ) / 5) + approxError x hx_meas σ R epsCrit ρSeq πSeq N) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hS : Nonempty S := nonempty_of_isProbabilityMeasure ρ
  have hR : 0 ≤ R := (norm_nonneg w₀).trans (mem_closedBall_zero_iff.mp hw₀)
  obtain ⟨hOracle, hbdd, hRQ⟩ := hQHat N hN
  obtain ⟨heps, hQMax, hC2, hQ, _⟩ := isCriticOracle_iff.mp hOracle
  have hcurvQ : criticCurvatureSup (QHat N) / 2 < mdp.tau := by linarith
  have hR_nn : 0 ≤ RCurv := (criticCurvatureSup_nonneg hbdd).trans hRQ
  have hh_ltQ : h < mdp.tau / (2 * mdp.tau + criticCurvatureSup (QHat N)) :=
    lt_of_lt_of_le hh_lt (div_le_div_of_nonneg_left mdp.tau_pos.le
      (by linarith [criticCurvatureSup_nonneg hbdd, mdp.tau_pos]) (by linarith))
  set ϑ := min mdp.tau⁻¹ χ⁻¹
  have hϑ : 0 < ϑ := lt_min (inv_pos.mpr mdp.tau_pos) (inv_pos.mpr hχ)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN45_ge1 : 1 ≤ (N : ℝ) ^ ((4 : ℝ) / 5) := Real.one_le_rpow hN1 (by norm_num)
  have hN45_pos : 0 < (N : ℝ) ^ ((4 : ℝ) / 5) := by linarith
  set lam := ϑ / (2 * (N : ℝ) ^ ((4 : ℝ) / 5))
  have hlam : 0 < lam := div_pos hϑ (by positivity)
  have hτlam_pos : 0 < mdp.tau * lam := mul_pos mdp.tau_pos hlam
  have hτlam_lt : mdp.tau * lam < 1 := by
    have h1 : ϑ ≤ mdp.tau⁻¹ := min_le_left mdp.tau⁻¹ χ⁻¹
    have h2 : (2 : ℝ) * 1 ≤ 2 * (N : ℝ) ^ ((4 : ℝ) / 5) := by linarith
    calc mdp.tau * lam
        = mdp.tau * (ϑ / (2 * (N : ℝ) ^ ((4 : ℝ) / 5))) := rfl
      _ ≤ mdp.tau * (mdp.tau⁻¹ / (2 * 1)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (inv_nonneg.mpr mdp.tau_pos.le) h1 (by norm_num) h2) mdp.tau_pos.le
      _ = 1 / 2 := by field_simp [mdp.tau_pos.ne']
      _ < 1 := by norm_num
  have hχlam0 : 0 ≤ χ * lam := mul_nonneg hχ.le hlam.le
  have hχlam1 : χ * lam ≤ 1 := by
    have h1 : ϑ ≤ χ⁻¹ := min_le_right mdp.tau⁻¹ χ⁻¹
    have h2 : (2 : ℝ) * 1 ≤ 2 * (N : ℝ) ^ ((4 : ℝ) / 5) := by linarith
    calc χ * lam
        = χ * (ϑ / (2 * (N : ℝ) ^ ((4 : ℝ) / 5))) := rfl
      _ ≤ χ * (χ⁻¹ / (2 * 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h1 (by positivity) h2) hχ.le
      _ = 1 / 2 := by field_simp [hχ.ne']
      _ ≤ 1 := by norm_num
  have hconv := thm_conv_1_explicit mdp hx hσ hw₀ hχlam0 hχlam1 h ρ hτlam_pos hτlam_lt hOracle
    hConc hN
  have htrack := lemma_actor_tracking mdp hx hσ hw₀ hχlam0 hχlam1 hh₀ ρ hpos hτlam_pos hτlam_lt
    hQMax hC2 hQ hbdd hcurvQ hh_ltQ hN
  have hC1_le := actorTrackingConst_le_bound mdp ρ hpos hσ hR hχ.le hQMax hcurv hRQ
  have hN_m15 : ((N : ℝ) ^ ((4 : ℝ) / 5)) / (N : ℝ) = (N : ℝ) ^ (-(1 : ℝ) / 5) := by
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hN_pos]
    norm_num
  have hinv_lamN : (lam * (N : ℝ))⁻¹ = (2 / ϑ) * (N : ℝ) ^ (-(1 : ℝ) / 5) := by
    calc (lam * (N : ℝ))⁻¹
        = (2 * (N : ℝ) ^ ((4 : ℝ) / 5)) / (ϑ * (N : ℝ)) := by
          dsimp only [lam]; field_simp
      _ = (2 / ϑ) * (((N : ℝ) ^ ((4 : ℝ) / 5)) / (N : ℝ)) := by ring
      _ = (2 / ϑ) * (N : ℝ) ^ (-(1 : ℝ) / 5) := by rw [hN_m15]
  have hneg45 : (N : ℝ) ^ (-(4 : ℝ) / 5) = ((N : ℝ) ^ ((4 : ℝ) / 5))⁻¹ := by
    rw [show (-(4 : ℝ) / 5 : ℝ) = -((4 : ℝ) / 5) by ring, Real.rpow_neg hN_pos.le]
  have hlam_exp : lam = (ϑ / 2) * (N : ℝ) ^ (-(4 : ℝ) / 5) := by
    rw [hneg45]
    dsimp only [lam]; ring
  have hlam_bound : lam ≤ (ϑ / 2) * (N : ℝ) ^ (-(1 : ℝ) / 5) := by
    rw [hlam_exp]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by positivity)
  have hopt_bound : lam * (1 / (lam ^ 2 * (N : ℝ)) + 1) ≤
      (2 / ϑ + ϑ / 2) * (N : ℝ) ^ (-(1 : ℝ) / 5) := by
    rw [show lam * (1 / (lam ^ 2 * (N : ℝ)) + 1) = (lam * (N : ℝ))⁻¹ + lam by
      field_simp [hlam.ne', hN_pos.ne'], hinv_lamN]
    linarith
  have htrack_arg : 1 / (h * (N : ℝ)) + lam / h ^ 2 ≤
      (N : ℝ) ^ (-(4 : ℝ) / 5) * (1 / h + ϑ / (2 * h ^ 2)) := by
    have hN15_ge1 : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow hN1 (by norm_num)
    have hN_split : (N : ℝ) = (N : ℝ) ^ ((4 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    have h1_le : 1 / (h * (N : ℝ)) ≤ (N : ℝ) ^ (-(4 : ℝ) / 5) * (1 / h) := by
      rw [hneg45]
      calc 1 / (h * (N : ℝ))
          = 1 / (h * ((N : ℝ) ^ ((4 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 5))) := by
            conv_lhs => rw [hN_split]
        _ ≤ 1 / (h * ((N : ℝ) ^ ((4 : ℝ) / 5) * 1)) := by gcongr
        _ = ((N : ℝ) ^ ((4 : ℝ) / 5))⁻¹ * (1 / h) := by ring
    have h2_eq : lam / h ^ 2 = (N : ℝ) ^ (-(4 : ℝ) / 5) * (ϑ / (2 * h ^ 2)) := by
      rw [hlam_exp]; ring
    linarith
  have htrack_rpow : (1 / (h * (N : ℝ)) + lam / h ^ 2) ^ ((1 : ℝ) / 4) ≤
      (1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 5) := by
    have h1 : 0 ≤ 1 / (h * (N : ℝ)) + lam / h ^ 2 := by positivity
    have h2 : ((N : ℝ) ^ (-(4 : ℝ) / 5)) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ (-(1 : ℝ) / 5) := by
      rw [← Real.rpow_mul hN_pos.le]
      norm_num
    calc (1 / (h * (N : ℝ)) + lam / h ^ 2) ^ ((1 : ℝ) / 4)
        ≤ ((N : ℝ) ^ (-(4 : ℝ) / 5) * (1 / h + ϑ / (2 * h ^ 2))) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow h1 htrack_arg (by norm_num)
      _ = ((N : ℝ) ^ (-(4 : ℝ) / 5)) ^ ((1 : ℝ) / 4) *
            (1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (by positivity)
      _ = (1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 5) := by
          rw [h2, mul_comm]
  set C1 := convFirstBoundConst mdp ρ σ R QMax A₂
  set C1B := actorTrackingConstBound mdp x ρ σ R χ QMax RCurv
  set C0 := max C1 (C1 * C1B)
  have hC1_nn : 0 ≤ C1 := convFirstBoundConst_nonneg mdp ρ σ R QMax A₂
  have htrack_comb :
      C1 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        √(actorObjective x hx_meas σ
            (replayIter mdp x hx_meas σ R χ lam h ρ w₀ (QHat N) k)
            (actorIter mdp x hx_meas σ R χ lam h ρ w₀ (QHat N) k)
            (mirrorTarget mdp lam (QHat N) k) -
          actorObjective x hx_meas σ
            (replayIter mdp x hx_meas σ R χ lam h ρ w₀ (QHat N) k)
            (actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ (QHat N) k)
            (mirrorTarget mdp lam (QHat N) k))) ≤
        C0 * ((1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 5)) := by
    calc C1 * _
        ≤ C1 * (actorTrackingConst mdp x ρ σ R χ QMax (QHat N) *
            (1 / (h * (N : ℝ)) + lam / h ^ 2) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left htrack hC1_nn
      _ ≤ C1 * (C1B * ((1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 5))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hC1_le htrack_rpow (by positivity)
            (actorTrackingConstBound_nonneg mdp ρ hpos σ R χ QMax hcurv)) hC1_nn
      _ = (C1 * C1B) * ((1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 5)) := by
          ring
      _ ≤ C0 * ((1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have happ_nn : 0 ≤ approxError x hx_meas σ R epsCrit
      (fun k ↦ replayIter mdp x hx_meas σ R χ lam h ρ w₀ (QHat N) k)
      (mirrorTarget mdp lam (QHat N)) N := by
    rw [approxError_def]
    exact add_nonneg heps
      (mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
  set M₀ := max (2 / ϑ + ϑ / 2 + (1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4)) 1
  have hC0_nn : 0 ≤ C0 := le_max_of_le_left hC1_nn
  calc (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega)) _
      ≤ C1 * (lam * (1 / (lam ^ 2 * (N : ℝ)) + 1) +
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, _ + approxError x hx_meas σ R epsCrit _ _ N) := hconv
    _ = C1 * (lam * (1 / (lam ^ 2 * (N : ℝ)) + 1)) + C1 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, _) +
          C1 * approxError x hx_meas σ R epsCrit _ _ N := by ring
    _ ≤ C0 * ((2 / ϑ + ϑ / 2) * (N : ℝ) ^ (-(1 : ℝ) / 5)) +
          C0 * ((1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 5)) +
          C0 * approxError x hx_meas σ R epsCrit _ _ N := by
        refine add_le_add (add_le_add ?_ htrack_comb)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) happ_nn)
        calc C1 * (lam * (1 / (lam ^ 2 * (N : ℝ)) + 1))
            ≤ C1 * ((2 / ϑ + ϑ / 2) * (N : ℝ) ^ (-(1 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left hopt_bound hC1_nn
          _ ≤ C0 * ((2 / ϑ + ϑ / 2) * (N : ℝ) ^ (-(1 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = C0 * ((2 / ϑ + ϑ / 2 + (1 / h + ϑ / (2 * h ^ 2)) ^ ((1 : ℝ) / 4)) *
            (N : ℝ) ^ (-(1 : ℝ) / 5) + approxError x hx_meas σ R epsCrit _ _ N) := by ring
    _ ≤ C0 * (M₀ * (N : ℝ) ^ (-(1 : ℝ) / 5) + M₀ * approxError x hx_meas σ R epsCrit _ _ N) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC0_nn
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · exact le_mul_of_one_le_left happ_nn (le_max_right _ _)
    _ = tunedConvergenceConst mdp x ρ σ R χ h QMax A₂ RCurv *
          ((N : ℝ) ^ (-(1 : ℝ) / 5) + approxError x hx_meas σ R epsCrit _ _ N) := by
        dsimp only [tunedConvergenceConst, M₀, C0, C1, C1B]
        ring

/-- **Theorem 3 (`\label{thm:tuned_convergence_rate}`, `main_arxiv.tex` L498–506, L1892–1936)**:
under Assumptions 1–3, $\frac{R_{\widehat{Q}}}{2} < \tau$, and $0 < h < \frac{\tau}{2\tau +
R_{\widehat{Q}}}$, setting $\lambda = \frac{\vartheta}{2N^{4/5}}$ with $\vartheta =
\min\{\tau^{-1}, \chi^{-1}\}$ yields a finite constant $C \ge 0$ independent of $N$ such that
for all $N \ge 1$,
$$\min_{0 \le r \le N-1} V_\tau^{\pi_{w^r}}(\rho) - V_\tau^{\pi^*}(\rho) \le
  C\left(N^{-1/5} + \varepsilon_{\mathrm{approx}}(N)\right).$$ -/
theorem thm_tuned_convergence_rate
    {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ paramBall d R) {χ h : ℝ} (hχ : 0 < χ) (hh₀ : 0 < h)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hpos : HasPosFeatureEigenvalue x ρ)
    {QMax epsCrit A₂ : ℝ}
    (hConc : HasOccupancyConcentrability mdp (optPolicy mdp) ρ A₂)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hbdd : HasBoundedCriticCurvature QHat)
    (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (hh_lt : h < mdp.tau / (2 * mdp.tau + criticCurvatureSup QHat))
    (hOracle : ∀ N : ℕ, 1 ≤ N →
      let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
      let ϑ := min mdp.tau⁻¹ χ⁻¹
      let lam := ϑ / (2 * (N : ℝ) ^ ((4 : ℝ) / 5))
      IsCriticOracle mdp
        (fun k ↦ actorPolicy x hx_meas σ (actorIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k))
        QHat QMax epsCrit) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (_hN : 1 ≤ N),
      let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
      let ϑ := min mdp.tau⁻¹ χ⁻¹
      let lam := ϑ / (2 * (N : ℝ) ^ ((4 : ℝ) / 5))
      let wSeq := fun k ↦ actorIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
      let ρSeq := fun k ↦ replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
      let πSeq := mirrorTarget mdp lam QHat
      (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun r ↦ expectedValue mdp (actorPolicy x hx_meas σ (wSeq r)) ρ -
            expectedValue mdp (optPolicy mdp) ρ) ≤
        C * ((N : ℝ) ^ (-(1 : ℝ) / 5) + approxError x hx_meas σ R epsCrit ρSeq πSeq N) :=
  ⟨tunedConvergenceConst mdp x ρ σ R χ h QMax A₂ (criticCurvatureSup QHat),
    tunedConvergenceConst_nonneg mdp x ρ σ R χ h QMax A₂ (criticCurvatureSup QHat),
    fun {_N} hN ↦
      thm_tuned_convergence_rate_of_curvBound mdp hx hσ hw₀ hχ hh₀ ρ hpos hcurv hh_lt hConc
        (QHat := fun _ ↦ QHat) (fun M hM ↦ ⟨hOracle M hM, hbdd, le_rfl⟩) hN⟩

end Papers.arxiv_2609_35466
