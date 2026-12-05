module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00007.Defs
public import Papers.arxiv_2605_00007.GoverningEquations
public import Papers.arxiv_2605_00007.LinearGuidance
public import Papers.arxiv_2605_00007.StochasticCalculus
public import PaperLib.Probability.HypoellipticDiffusion.CrossOrthogonality
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.EuclideanCompactFormula
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Stochastic Control Verification and Itô-Calculus Linear Guidance on Wiener Space

Formalizes the stochastic-control verification theorem for the mean-field Hamilton--Jacobi--Bellman
cost-to-go (`SI:eq:cost-J`, `SI:eq:hjb-mf`), the direct multi-Brownian Itô-calculus proof of the
linear guidance theorem (`thm:linear-guidance`, Steps 1--4) via `IsBoundedMultiItoProcess`
spacetime embedding and exit-time localization on `MultiWienerSpace (Fin n)`, and an explicit
non-degenerate two-dimensional Ornstein--Uhlenbeck bridge witness instantiating both results.

## Main declarations

* `Papers.arxiv_2605_00007.hjb_costToGo_verification`: Bellman verification inequality and
  feedback optimality equality $v_t^*(x) = -\nabla J_t(x)$ along controlled diffusions.
* `Papers.arxiv_2605_00007.thm_linear_guidance_ito_guided` and
  `Papers.arxiv_2605_00007.thm_linear_guidance_ito`: direct Itô-calculus proof of linear mean
  evolution $m_t = (1 - t)\bar m^{(\mathrm{in})} + t\bar m^{(\mathrm{tar})}$ via spacetime
  `ContDiff` Itô expansion and HJB spatial-gradient cancellation.
* `Papers.arxiv_2605_00007.stochasticGuidance_nonvacuous_witness`: explicit two-dimensional
  Ornstein--Uhlenbeck bridge witness with nonzero terminal mean and strictly positive interaction
  strength instantiating both `hjb_costToGo_verification` and `thm_linear_guidance_ito`.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 640--726 and 966--990 (`\label{thm:linear-guidance}`,
  `\label{SI:eq:cost-J}`, `\label{SI:eq:hjb-mf}`) in `arXiv:2605.00007`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_00007

open MeasureTheory InnerProductSpace Filter ProbabilityTheory TauCeti TauCeti.PDE
open scoped RealInnerProductSpace Laplacian Gradient Topology NNReal ENNReal

section VerificationAndGuidance

/-- **Bellman verification theorem (`SI:eq:cost-J`, `SI:eq:hjb-mf`)**: along any controlled
diffusion $X$ on `MultiWienerSpace (Fin n)` with drift $f_t(X_t) + v_t(X_t)$ and unit-basis
Brownian diffusion, a spacetime-$C^2$ solution $J_t(x)$ of the mean-field HJB equation on
$[t_0, t_1] \times \mathbb{R}^n$ satisfies the value-function lower bound
$$\mathbb{E}[J_{t_0}(X_{t_0})] \le \mathbb{E}[J_{t_1}(X_{t_1})] +
\int_{t_0}^{t_1} \mathbb{E}\!\left[\frac{1}{2}\|v_s(X_s)\|^2 +
V_s^{(\mathrm{eff})}(X_s)\right]\mathrm{d}s,$$
with exact equality when $v_s(x) =
  -\nabla J_s(x)$ everywhere on $[t_0, t_1] \times \mathbb{R}^n$. -/
theorem hjb_costToGo_verification {n : ℕ} {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁)
    (Veff : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ : ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ J (y 0) (WithLp.toLp 2 (Fin.tail y))))
    (hf_meas : Measurable (Function.uncurry f))
    (hv_meas : Measurable (Function.uncurry v))
    (hVeff_meas : Measurable (Function.uncurry Veff))
    (hHJB : ∀ s ∈ Set.Icc t₀ t₁, ∀ x, IsMFHJBSolutionAt Veff f J s x)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_ito : ∀ i : Fin n, IsMultiItoProcess (multiWienerFiltration (Fin n))
      (multiWienerCoord (κ := Fin n)) (multiWienerMeasure (Fin n))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ (f (s : ℝ) (X s ω) + v (s : ℝ) (X s ω)) i)
      (fun k _ _ ↦ if k = i then 1 else 0))
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t₁,
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖f s x‖ ≤ C * (1 + ‖x‖) ∧ ‖v s x‖ ≤ C * (1 + ‖x‖) ∧
        |J s x| ≤ C * (1 + ‖x‖ ^ 2) ∧ |deriv (fun r ↦ J r x) s| ≤ C * (1 + ‖x‖ ^ 2) ∧
        ‖∇ (J s) x‖ ≤ C * (1 + ‖x‖) ∧ |Δ (J s) x| ≤ C * (1 + ‖x‖ ^ 2) ∧
        |Veff s x| ≤ C * (1 + ‖x‖ ^ 2)) :
    let P := multiWienerMeasure (Fin n)
    (∫ ω, J t₀ (X (Real.toNNReal t₀) ω) ∂P ≤
      ∫ ω, J t₁ (X (Real.toNNReal t₁) ω) ∂P +
        ∫ s in Set.Ioc (Real.toNNReal t₀) (Real.toNNReal t₁),
          ∫ ω, ((1 / 2 : ℝ) * ‖v (s : ℝ) (X s ω)‖ ^ 2 + Veff (s : ℝ) (X s ω)) ∂P ∂nnvolume) ∧
    ((∀ s ∈ Set.Icc t₀ t₁, ∀ x, v s x = -∇ (J s) x) →
      ∫ ω, J t₀ (X (Real.toNNReal t₀) ω) ∂P =
        ∫ ω, J t₁ (X (Real.toNNReal t₁) ω) ∂P +
          ∫ s in Set.Ioc (Real.toNNReal t₀) (Real.toNNReal t₁),
            ∫ ω, ((1 / 2 : ℝ) * ‖v (s : ℝ) (X s ω)‖ ^ 2 + Veff (s : ℝ) (X s ω)) ∂P ∂nnvolume) := by
  intro P
  obtain ⟨C, hC, hg⟩ := hgrowth
  let T₀ : ℝ≥0 := Real.toNNReal t₀
  let T₁ : ℝ≥0 := Real.toNNReal t₁
  have hT₀₁ : T₀ ≤ T₁ := Real.toNNReal_le_toNNReal ht₀₁
  have ht₀_eq : (T₀ : ℝ) = t₀ := Real.coe_toNNReal t₀ ht₀
  have ht₁_eq : (T₁ : ℝ) = t₁ := Real.coe_toNNReal t₁ (ht₀.trans ht₀₁)
  let mu : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s x ↦ f s x + v s x
  have hmu_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t₁) (x : EuclideanSpace ℝ (Fin n)) :
      ‖mu s x‖ ≤ (2 * C) * (1 + ‖x‖) := by
    have h1 := (norm_add_le (f s x) (v s x)).trans (add_le_add (hg s hs x).1 (hg s hs x).2.1)
    linarith
  have hmu_bdd (T : ℝ≥0) (hT : T ≤ T₁) : ∀ R : ℝ, 0 < R → ∃ M : ℝ,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R → ‖mu s x‖ ≤ M :=
    fun R _ ↦ ⟨2 * C * (1 + R), fun s hs x hx ↦
      (hmu_le ⟨hs.1, hs.2.trans (ht₁_eq ▸ NNReal.coe_le_coe.mpr hT)⟩ x).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right hx 1) (by positivity))⟩
  let K : ℝ := 2 * C + 2 * C * (2 * C) + 1
  have hJ_growth (T : ℝ≥0) (hT : T ≤ T₁) : ∃ K' : ℝ, 0 ≤ K' ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin n),
        |J s x| ≤ K' * (1 + ‖x‖ ^ 2) ∧ |deriv (fun r ↦ J r x) s| ≤ K' * (1 + ‖x‖ ^ 2) ∧
        |deriv (fun r ↦ J r x) s + ⟪∇ (J s) x, mu s x⟫_ℝ + (1 / 2 : ℝ) * Δ (J s) x| ≤
          K' * (1 + ‖x‖ ^ 2) :=
    ⟨K, by positivity, fun s hs x ↦ by
      have hs1 : s ∈ Set.Icc (0 : ℝ) t₁ := ⟨hs.1, hs.2.trans (ht₁_eq ▸ NNReal.coe_le_coe.mpr hT)⟩
      obtain ⟨_, _, hJ, hJt, hJg, hJl, _⟩ := hg s hs1 x
      exact (ito_drift_quad_bound hC (by positivity) hJ hJt hJg hJl (hmu_le hs1 x)).2⟩
  have heq₁ := ito_expectation_of_isMultiItoProcess hX_cont hX_ito T₁ (hmu_bdd T₁ le_rfl) J hΦ
    (hJ_growth T₁ le_rfl)
  have heq₀ := ito_expectation_of_isMultiItoProcess hX_cont hX_ito T₀ (hmu_bdd T₀ hT₀₁) J hΦ
    (hJ_growth T₀ hT₀₁)
  rw [ht₁_eq] at heq₁; rw [ht₀_eq] at heq₀
  let L_J (s : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : ℝ :=
    deriv (fun r ↦ J r (X s ω)) (s : ℝ) +
      ⟪∇ (J (s : ℝ)) (X s ω), mu (s : ℝ) (X s ω)⟫_ℝ + (1 / 2 : ℝ) * Δ (J (s : ℝ)) (X s ω)
  let G_cost (s : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : ℝ :=
    (1 / 2 : ℝ) * ‖v (s : ℝ) (X s ω)‖ ^ 2 + Veff (s : ℝ) (X s ω)
  have hX_meas : Measurable (Function.uncurry X) := measurable_uncurry_X hX_ito
  have hL_meas : Measurable (Function.uncurry L_J) :=
    measurable_ito_drift_op hΦ hX_meas (hf_meas.add hv_meas)
  have hG_meas : Measurable (Function.uncurry G_cost) := by
    have hp_meas := (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk hX_meas
    exact (measurable_const.mul ((hv_meas.comp hp_meas).norm.pow_const 2)).add
      (hVeff_meas.comp hp_meas)
  have hG_bd (s : ℝ≥0) (hs : s ≤ T₁) (ω : MultiWienerSpace (Fin n)) :
      |G_cost s ω| ≤ (C ^ 2 + C) * (1 + ‖X s ω‖ ^ 2) := by
    have hs1 : (s : ℝ) ∈ Set.Icc (0 : ℝ) t₁ := ⟨s.coe_nonneg, ht₁_eq ▸ NNReal.coe_le_coe.mpr hs⟩
    obtain ⟨_, hv, _, _, _, _, hV⟩ := hg (s : ℝ) hs1 (X s ω)
    have h1x : (1 + ‖X s ω‖) ^ 2 ≤ 2 * (1 + ‖X s ω‖ ^ 2) := by nlinarith [sq_nonneg (‖X s ω‖ - 1)]
    dsimp [G_cost]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    have h1 : (1 / 2 : ℝ) * ‖v (s : ℝ) (X s ω)‖ ^ 2 ≤ C ^ 2 * (1 + ‖X s ω‖ ^ 2) := by
      calc (1 / 2 : ℝ) * ‖v (s : ℝ) (X s ω)‖ ^ 2
          ≤ (1 / 2 : ℝ) * (C * (1 + ‖X s ω‖)) ^ 2 := by gcongr
        _ = (1 / 2 : ℝ) * C ^ 2 * (1 + ‖X s ω‖) ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * C ^ 2 * (2 * (1 + ‖X s ω‖ ^ 2)) := by gcongr
        _ = C ^ 2 * (1 + ‖X s ω‖ ^ 2) := by ring
    linarith
  have hL_bd : ∀ s ≤ T₁, ∀ ω, |L_J s ω| ≤ K * (1 + ‖X s ω‖ ^ 2) := fun s hs ω ↦ by
    have hs1 : (s : ℝ) ∈ Set.Icc (0 : ℝ) t₁ :=
      ⟨s.coe_nonneg, ht₁_eq ▸ NNReal.coe_le_coe.mpr hs⟩
    obtain ⟨_, _, hJ, hJt, hJg, hJl, _⟩ := hg (s : ℝ) hs1 (X s ω)
    exact (ito_drift_quad_bound hC (by positivity) hJ hJt hJg hJl (hmu_le hs1 (X s ω))).2.2.2
  have hL_int_ω (s : ℝ≥0) (hs : s ≤ T₁) : Integrable (L_J s) P :=
    integrable_quad_growth hX_ito s
      (hL_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hL_bd s hs)
  have hG_int_ω (s : ℝ≥0) (hs : s ≤ T₁) : Integrable (G_cost s) P :=
    integrable_quad_growth hX_ito s
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hG_bd s hs)
  have hL_int_Ioc : IntegrableOn (fun s ↦ ∫ ω, L_J s ω ∂P) (Set.Ioc 0 T₁) nnvolume :=
    integrableOn_ito_drift_op hX_cont hX_ito T₁ hL_meas (by positivity) hL_bd
  have hG_int_Ioc : IntegrableOn (fun s ↦ ∫ ω, G_cost s ω ∂P) (Set.Ioc T₀ T₁) nnvolume :=
    (integrableOn_ito_drift_op hX_cont hX_ito T₁ hG_meas (by positivity) hG_bd).mono_set
      (Set.Ioc_subset_Ioc_left bot_le)
  have hsplit := setIntegral_Ioc_split hT₀₁ hL_int_Ioc
  have hdiff_eq : (∫ ω, J t₁ (X T₁ ω) ∂P) - ∫ ω, J t₀ (X T₀ ω) ∂P =
      ∫ s in Set.Ioc T₀ T₁, (∫ ω, L_J s ω ∂P) ∂nnvolume := by
    dsimp [L_J, mu] at heq₁ heq₀ ⊢; linarith
  have hL_pt (s : ℝ≥0) (hs : s ∈ Set.Ioc T₀ T₁) (ω : MultiWienerSpace (Fin n)) :
      L_J s ω = (1 / 2 : ℝ) * ‖v (s : ℝ) (X s ω) + ∇ (J (s : ℝ)) (X s ω)‖ ^ 2 - G_cost s ω := by
    have hs_cc : (s : ℝ) ∈ Set.Icc t₀ t₁ :=
      ⟨ht₀_eq ▸ (NNReal.coe_lt_coe.mpr hs.1).le, ht₁_eq ▸ NNReal.coe_le_coe.mpr hs.2⟩
    have hhjb := (isMFHJBSolutionAt_iff Veff f J (s : ℝ) (X s ω)).mp (hHJB (s : ℝ) hs_cc (X s ω))
    have hdt : deriv (fun r ↦ J r (X s ω)) (s : ℝ) =
        -(Veff (s : ℝ) (X s ω) + ⟪f (s : ℝ) (X s ω), ∇ (J (s : ℝ)) (X s ω)⟫_ℝ +
          (1 / 2 : ℝ) * Δ (J (s : ℝ)) (X s ω) -
          (1 / 2 : ℝ) * ‖∇ (J (s : ℝ)) (X s ω)‖ ^ 2) := by linarith
    dsimp only [L_J, G_cost, mu]
    rw [hdt, inner_add_right, real_inner_comm (f (s : ℝ) (X s ω)) (∇ (J (s : ℝ)) (X s ω)),
      real_inner_comm (v (s : ℝ) (X s ω)) (∇ (J (s : ℝ)) (X s ω)), norm_add_sq_real]
    ring
  refine ⟨?_, fun hopt ↦ ?_⟩
  · have hineq : -(∫ s in Set.Ioc T₀ T₁, ∫ ω, G_cost s ω ∂P ∂nnvolume) ≤
        ∫ s in Set.Ioc T₀ T₁, ∫ ω, L_J s ω ∂P ∂nnvolume := by
      rw [← integral_neg]
      refine setIntegral_mono_on hG_int_Ioc.neg
        (hL_int_Ioc.mono_set (Set.Ioc_subset_Ioc_left bot_le)) measurableSet_Ioc
        fun s hs ↦ ?_
      rw [← integral_neg]
      exact integral_mono (hG_int_ω s hs.2).neg (hL_int_ω s hs.2) fun ω ↦ by
        rw [hL_pt s hs ω]; linarith [sq_nonneg ‖v (s : ℝ) (X s ω) + ∇ (J (s : ℝ)) (X s ω)‖]
    linarith
  · have heq : ∫ s in Set.Ioc T₀ T₁, ∫ ω, L_J s ω ∂P ∂nnvolume =
        -(∫ s in Set.Ioc T₀ T₁, ∫ ω, G_cost s ω ∂P ∂nnvolume) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have hs_cc : (s : ℝ) ∈ Set.Icc t₀ t₁ :=
        ⟨ht₀_eq ▸ (NNReal.coe_lt_coe.mpr hs.1).le, ht₁_eq ▸ NNReal.coe_le_coe.mpr hs.2⟩
      rw [hL_pt s hs ω, hopt (s : ℝ) hs_cc (X s ω), neg_add_cancel, norm_zero]
      ring
    linarith

/-- **Theorem (`thm:linear-guidance`, guided Itô-calculus form on `MultiWienerSpace (Fin n)`)**:
for zero base drift $f_t = 0$, self-consistent guided quadratic potential
$V_t^{(\mathrm{eff})}(x) = \frac{\beta_t}{2}\|x - m_t\|^2 + c_t$ with $m_t = \mathbb{E}[X_t]$,
and optimal feedback control $u_t(x) = -\nabla J_t(x)$, spacetime $C^2$ Itô expansion on each
coordinate $u_t^{(i)}(X_t)$ combined with HJB spatial-gradient cancellation and self-consistency
forces $\frac{\mathrm{d}}{\mathrm{d}t}\mathbb{E}[u_t(X_t)] = 0$ on $(0, 1)$, hence
$m_t = (1 - t)\bar m^{(\mathrm{in})} + t\bar m^{(\mathrm{tar})}$ on $[0, 1]$. -/
theorem thm_linear_guidance_ito_guided {n : ℕ} (β c : ℝ → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℝ → EuclideanSpace ℝ (Fin n)) (mIn mTar : EuclideanSpace ℝ (Fin n))
    (hu_eq : ∀ s x, u s x = -∇ (J s) x)
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hm_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      m s = ∫ ω, X (Real.toNNReal s) ω ∂(multiWienerMeasure (Fin n)))
    (hm_in : m 0 = mIn) (hm_tar : m 1 = mTar)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_ito : ∀ i : Fin n, IsMultiItoProcess (multiWienerFiltration (Fin n))
      (multiWienerCoord (κ := Fin n)) (multiWienerMeasure (Fin n))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ u (s : ℝ) (X s ω) i) (fun k _ _ ↦ if k = i then 1 else 0))
    (hHJB : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x,
      IsMFHJBSolutionAt (fun r z ↦ guidedQuadPotential (β r) (m r) z + c r) 0 J s x)
    (hu_c2 : ∀ i : Fin n, ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ u (y 0) (WithLp.toLp 2 (Fin.tail y)) i))
    (hJ_tx : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (s, x))
    (hJ_x3 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ContDiffAt ℝ 3 (J s) x)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖u s x‖ ≤ C * (1 + ‖x‖) ∧ |β s| ≤ C ∧
        ∀ i : Fin n,
          |deriv (fun r ↦ u r x i) s| ≤ C * (1 + ‖x‖ ^ 2) ∧
          ‖∇ (fun z ↦ u s z i) x‖ ≤ C * (1 + ‖x‖) ∧
          |Δ (fun z ↦ u s z i) x| ≤ C * (1 + ‖x‖ ^ 2)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, m t = linearInterpolant mIn mTar t := by
  let P := multiWienerMeasure (Fin n)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨C, hC, hg⟩ := hgrowth
  have hu_cont (i : Fin n) : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i) :=
    ((hu_c2 i).continuous.comp (spacetimeVecCLM n).continuous).congr fun p ↦ by
      simp [spacetimeVecCLM_apply, spacetimeVec_zero, toLp_tail_spacetimeVec]
  have hX_meas : Measurable (Function.uncurry X) := measurable_uncurry_X hX_ito
  have hu_meas : Measurable (Function.uncurry u) := by
    rw [show Function.uncurry u = fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, (u p.1 p.2 j) • e j from funext fun p ↦ eq_sum_basisFun (u p.1 p.2)]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ (hu_cont j).measurable.smul_const (e j)
  have hu_int_t {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Integrable (fun ω ↦ u t (X (Real.toNNReal t) ω)) P := by
    rw [show (fun ω ↦ u t (X (Real.toNNReal t) ω)) =
        fun ω ↦ ∑ i : Fin n, (u t (X (Real.toNNReal t) ω) i) • e i from
      funext fun ω ↦ eq_sum_basisFun (u t (X (Real.toNNReal t) ω))]
    refine integrable_finsetSum Finset.univ fun i _ ↦ (integrable_quad_growth hX_ito
      (Real.toNNReal t) (C := 2 * C) ((hu_cont i).measurable.comp (measurable_const.prodMk
        (hX_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      fun ω ↦ ?_).smul_const (e i)
    have h1x : 1 + ‖X (Real.toNNReal t) ω‖ ≤ 2 * (1 + ‖X (Real.toNNReal t) ω‖ ^ 2) := by
      nlinarith [sq_nonneg (‖X (Real.toNNReal t) ω‖ - 1)]
    calc |u t (X (Real.toNNReal t) ω) i|
        ≤ ‖u t (X (Real.toNNReal t) ω)‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u t (X (Real.toNNReal t) ω)) i
      _ ≤ C * (1 + ‖X (Real.toNNReal t) ω‖) := (hg t ht _).1
      _ ≤ C * (2 * (1 + ‖X (Real.toNNReal t) ω‖ ^ 2)) := mul_le_mul_of_nonneg_left h1x hC
      _ = (2 * C) * (1 + ‖X (Real.toNNReal t) ω‖ ^ 2) := by ring
  let m' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ ∫ ω, u s (X (Real.toNNReal s) ω) ∂P
  have hcW (k : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hm_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m (m' t) t := fun t ht ↦ by
    have hu_contAt (i : Fin n) : ContinuousAt
        (fun r : ℝ ↦ ∫ ω, u r (X (Real.toNNReal r) ω) i ∂P) t := by
      rw [ContinuousAt, tendsto_iff_seq_tendsto]
      intro r hr
      let M_X : MultiWienerSpace (Fin n) → ℝ :=
        fun ω ↦ ∑ j : Fin n, sSup ((fun s ↦ |X s ω j|) '' Set.Icc 0 1)
      have hdom : Integrable (fun ω ↦ C * (1 + M_X ω)) P :=
        ((integrable_const (1 : ℝ)).add ((memLp_finsetSum Finset.univ fun j _ ↦
          (hX_ito j).memLp_sSup_abs_Icc hcW 1).integrable one_le_two)).const_mul C
      have hmeas (k : ℕ) : AEStronglyMeasurable (fun ω ↦ u (r k) (X (Real.toNNReal (r k)) ω) i) P :=
        ((hu_cont i).measurable.comp (measurable_const.prodMk
          (hX_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hr (isOpen_Ioo.mem_nhds ht))
      refine (tendsto_add_atTop_iff_nat k₀).mp (tendsto_integral_of_dominated_convergence
        (fun ω ↦ C * (1 + M_X ω)) (fun k ↦ hmeas (k + k₀)) hdom
        (fun k ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_))
      · have hk_cc := Set.Ioo_subset_Icc_self (hk₀ (k + k₀) (Nat.le_add_left k₀ k))
        have hX_le : ‖X (Real.toNNReal (r (k + k₀))) ω‖ ≤ M_X ω :=
          norm_le_sSup_Icc hX_cont 1 (Real.toNNReal_le_one.mpr hk_cc.2) ω
        rw [Real.norm_eq_abs]
        exact ((PiLp.norm_apply_le _ i).trans (hg (r (k + k₀)) hk_cc _).1).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right hX_le 1) hC)
      · have hr_shift := hr.comp (tendsto_add_atTop_nat k₀)
        have hlim : Tendsto
            (fun a ↦ (r (a + k₀), X (Real.toNNReal (r (a + k₀))) ω)) atTop
            (𝓝 (t, X (Real.toNNReal t) ω)) := by
          rw [nhds_prod_eq]
          exact hr_shift.prodMk ((hX_cont ω).continuousAt.tendsto.comp
            (continuous_real_toNNReal.continuousAt.tendsto.comp hr_shift))
        exact (hu_cont i).continuousAt.tendsto.comp hlim
    have hd := hasDerivAt_mean_of_isMultiItoProcess ht.1 (f := 0) (u := u)
      (by simpa using hX_ito) (by simpa using hu_int_t (Set.Ioo_subset_Icc_self ht))
      (fun i ↦ by simpa using hu_contAt i)
    refine (hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ?_)).congr_deriv (by
        simp [m', P])
    exact hm_eq s (Set.Ioo_subset_Icc_self hs)
  have hm'_const : ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → t₁ < 1 → m' t₁ = m' t₀ := by
    intro t₀ t₁ ht₀ ht₀₁ ht₁
    let T₀ : ℝ≥0 := Real.toNNReal t₀
    let T₁ : ℝ≥0 := Real.toNNReal t₁
    have hT₀₁ : T₀ ≤ T₁ := Real.toNNReal_le_toNNReal ht₀₁
    have ht₀_eq : (T₀ : ℝ) = t₀ := Real.coe_toNNReal t₀ ht₀.le
    have ht₁_eq : (T₁ : ℝ) = t₁ := Real.coe_toNNReal t₁ (ht₀.le.trans ht₀₁)
    have hT₁_lt : T₁ < 1 := NNReal.coe_lt_coe.mp (by rw [ht₁_eq]; exact ht₁)
    have hmu_bdd (T : ℝ≥0) (hT : T ≤ T₁) : ∀ R : ℝ, 0 < R → ∃ M : ℝ,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R → ‖u s x‖ ≤ M :=
      fun R _ ↦ ⟨C * (1 + R), fun s hs x hx ↦
        (hg s ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr (hT.trans hT₁_lt.le))⟩ x).1.trans
          (mul_le_mul_of_nonneg_left (add_le_add_right hx 1) hC)⟩
    ext i
    let F_i : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ u s x i
    let K : ℝ := 2 * (2 * C) + 2 * (2 * C) * C + 1
    have hFi_bd {T : ℝ≥0} (hT : T ≤ T₁) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
        (x : EuclideanSpace ℝ (Fin n)) :
        |F_i s x| ≤ K * (1 + ‖x‖ ^ 2) ∧ |deriv (fun r ↦ F_i r x) s| ≤ K * (1 + ‖x‖ ^ 2) ∧
        |deriv (fun r ↦ F_i r x) s + ⟪∇ (F_i s) x, u s x⟫_ℝ + (1 / 2 : ℝ) * Δ (F_i s) x| ≤
          K * (1 + ‖x‖ ^ 2) := by
      obtain ⟨hu, _, hui⟩ :=
        hg s ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr (hT.trans hT₁_lt.le))⟩ x
      obtain ⟨hdt, hgrad, hlap⟩ := hui i
      have hFi : |F_i s x| ≤ (2 * C) * (1 + ‖x‖ ^ 2) :=
        ((PiLp.norm_apply_le (u s x) i).trans hu).trans (by
          have h1x : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
          calc C * (1 + ‖x‖) ≤ C * (2 * (1 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left h1x hC
            _ = (2 * C) * (1 + ‖x‖ ^ 2) := by ring)
      have hdt2 : |deriv (fun r ↦ F_i r x) s| ≤ (2 * C) * (1 + ‖x‖ ^ 2) :=
        hdt.trans (by nlinarith [sq_nonneg ‖x‖])
      have hgrad2 : ‖∇ (F_i s) x‖ ≤ (2 * C) * (1 + ‖x‖) :=
        hgrad.trans (by nlinarith [norm_nonneg x])
      have hlap2 : |Δ (F_i s) x| ≤ (2 * C) * (1 + ‖x‖ ^ 2) :=
        hlap.trans (by nlinarith [sq_nonneg ‖x‖])
      exact (ito_drift_quad_bound (by positivity) hC hFi hdt2 hgrad2 hlap2 hu).2
    have hFi_growth (T : ℝ≥0) (hT : T ≤ T₁) : ∃ K' : ℝ, 0 ≤ K' ∧
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin n),
          |F_i s x| ≤ K' * (1 + ‖x‖ ^ 2) ∧ |deriv (fun r ↦ F_i r x) s| ≤ K' * (1 + ‖x‖ ^ 2) ∧
          |deriv (fun r ↦ F_i r x) s + ⟪∇ (F_i s) x, u s x⟫_ℝ + (1 / 2 : ℝ) * Δ (F_i s) x| ≤
            K' * (1 + ‖x‖ ^ 2) :=
      ⟨K, by positivity, fun s hs x ↦ hFi_bd hT hs x⟩
    have heq₁ := ito_expectation_of_isMultiItoProcess hX_cont hX_ito T₁ (hmu_bdd T₁ le_rfl)
      F_i (hu_c2 i) (hFi_growth T₁ le_rfl)
    have heq₀ := ito_expectation_of_isMultiItoProcess hX_cont hX_ito T₀ (hmu_bdd T₀ hT₀₁)
      F_i (hu_c2 i) (hFi_growth T₀ hT₀₁)
    dsimp only at heq₁ heq₀
    let L_i (s : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : ℝ :=
      deriv (fun r ↦ F_i r (X s ω)) (s : ℝ) +
        ⟪∇ (F_i (s : ℝ)) (X s ω), u (s : ℝ) (X s ω)⟫_ℝ + (1 / 2 : ℝ) * Δ (F_i (s : ℝ)) (X s ω)
    have hL_zero (s : ℝ≥0) (hs : s ∈ Set.Ioc T₀ T₁) : ∫ ω, L_i s ω ∂P = 0 := by
      have hs_oo : (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨ht₀.trans (ht₀_eq ▸ NNReal.coe_lt_coe.mpr hs.1),
         (NNReal.coe_le_coe.mpr hs.2).trans_lt (ht₁_eq ▸ ht₁)⟩
      have hL_pt (x : EuclideanSpace ℝ (Fin n)) :
          deriv (fun r ↦ F_i r x) (s : ℝ) + ⟪∇ (F_i (s : ℝ)) x, u (s : ℝ) x⟫_ℝ +
            (1 / 2 : ℝ) * Δ (F_i (s : ℝ)) x = β (s : ℝ) * (x i - m (s : ℝ) i) := by
        let Veff : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
          fun r z ↦ guidedQuadPotential (β r) (m r) z + c r
        have hVeff_grad : HasGradientAt (Veff (s : ℝ)) (β (s : ℝ) • (x - m (s : ℝ))) x :=
          hasGradientAt_iff_hasFDerivAt.mpr
            ((hasGradientAt_guidedQuadPotential (β (s : ℝ)) (m (s : ℝ)) x).hasFDerivAt.add_const _)
        have hstep2 := hasDerivAt_hjb_spatial_grad (Veff := Veff) (f := 0) (J := J)
          (Filter.eventually_of_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs_oo, trivial⟩)
            fun q hq ↦ hHJB q.1 hq.1 q.2)
          (hJ_tx (s : ℝ) hs_oo x) (hJ_x3 (s : ℝ) hs_oo x) hVeff_grad.differentiableAt
          (differentiableAt_const 0)
        rw [show (fun r z ↦ -∇ (J r) z) = u from funext₂ fun r z ↦ (hu_eq r z).symm] at hstep2
        have hstep2' : HasDerivAt (fun r ↦ u r x)
            (∇ (Veff (s : ℝ)) x - fderiv ℝ (u (s : ℝ)) x (u (s : ℝ) x) -
              (1 / 2 : ℝ) • Δ (u (s : ℝ)) x) (s : ℝ) := by
          have hfd0 : (fderiv ℝ ((0 : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              (s : ℝ)) x).adjoint (u (s : ℝ) x) = 0 := by
            rw [show (0 : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (s : ℝ) =
                fun _ ↦ 0 from rfl, fderiv_const_apply, map_zero, zero_apply]
          change HasDerivAt (fun r ↦ u r x)
            (∇ (Veff (s : ℝ)) x - (fderiv ℝ ((0 : ℝ → EuclideanSpace ℝ (Fin n) →
              EuclideanSpace ℝ (Fin n)) (s : ℝ)) x).adjoint (u (s : ℝ) x) -
              fderiv ℝ (u (s : ℝ)) x ((0 : ℝ → EuclideanSpace ℝ (Fin n) →
                EuclideanSpace ℝ (Fin n)) (s : ℝ) x + u (s : ℝ) x) -
              (1 / 2 : ℝ) • Δ (u (s : ℝ)) x) (s : ℝ) at hstep2
          rw [hfd0] at hstep2
          simpa only [Pi.zero_apply, zero_add, sub_zero] using hstep2
        let L := innerSL ℝ (e i)
        have hF_eq_L : F_i (s : ℝ) = ⇑L ∘ u (s : ℝ) := funext fun z ↦ by
          dsimp only [L, e, F_i, Function.comp_apply]
          rw [innerSL_apply_apply, EuclideanSpace.basisFun_inner]
        have hdt_i : deriv (fun r ↦ F_i r x) (s : ℝ) =
            L (∇ (Veff (s : ℝ)) x - fderiv ℝ (u (s : ℝ)) x (u (s : ℝ) x) -
              (1 / 2 : ℝ) • Δ (u (s : ℝ)) x) :=
          ((L.hasFDerivAt.comp_hasDerivAt (s : ℝ) hstep2').congr_of_eventuallyEq
            (.of_forall fun r ↦ by
              dsimp only [L, e, F_i, Function.comp_apply]
              rw [innerSL_apply_apply, EuclideanSpace.basisFun_inner])).deriv
        have hu_c2_s : ContDiffAt ℝ 2 (u (s : ℝ)) x := by
          rw [show u (s : ℝ) = fun z ↦ -∇ (J (s : ℝ)) z from funext fun z ↦ hu_eq (s : ℝ) z]
          exact ((hJ_x3 (s : ℝ) hs_oo x).gradient_right (by norm_num)).neg
        have hlap_i : Δ (F_i (s : ℝ)) x = L (Δ (u (s : ℝ)) x) := by
          rw [hF_eq_L]; exact hu_c2_s.laplacian_CLM_comp_left (l := L)
        have hgrad_i : ⟪∇ (F_i (s : ℝ)) x, u (s : ℝ) x⟫_ℝ =
            L (fderiv ℝ (u (s : ℝ)) x (u (s : ℝ) x)) := by
          rw [hF_eq_L, ← toDual_apply_apply, toDual_gradient,
            (L.hasFDerivAt.comp x (hu_c2_s.differentiableAt (by norm_num)).hasFDerivAt).fderiv,
            ContinuousLinearMap.comp_apply]
        rw [hdt_i, hgrad_i, hlap_i, hVeff_grad.gradient, map_sub, map_sub, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul]
        dsimp only [L, e]
        rw [innerSL_apply_apply, inner_sub_right, EuclideanSpace.basisFun_inner,
          EuclideanSpace.basisFun_inner]
        ring
      have hm_i : ∫ ω, X s ω i ∂P = m (s : ℝ) i := by
        have hm_s := hm_eq (s : ℝ) (Set.Ioo_subset_Icc_self hs_oo)
        rw [Real.toNNReal_coe] at hm_s
        have hXs_int : Integrable (X s) P := by
          rw [show X s = fun ω ↦ ∑ j : Fin n, (X s ω j) • e j from
            funext fun ω ↦ eq_sum_basisFun (X s ω)]
          exact integrable_finsetSum Finset.univ fun j _ ↦
            ((hX_ito j).memLp_X s |>.integrable one_le_two).smul_const (e j)
        have hL := (innerSL ℝ (e i)).integral_comp_comm hXs_int
        dsimp only [e] at hL
        simp only [innerSL_apply_apply, EuclideanSpace.basisFun_inner] at hL
        exact hL.trans (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hm_s.symm)
      rw [show L_i s = fun ω ↦ β (s : ℝ) * X s ω i - β (s : ℝ) * m (s : ℝ) i from
        funext fun ω ↦ by dsimp only [L_i]; rw [hL_pt (X s ω)]; ring,
        integral_sub (((hX_ito i).memLp_X s |>.integrable one_le_two).const_mul _)
          (integrable_const _), integral_const_mul, integral_const, probReal_univ,
        one_smul, hm_i, sub_self]
    have hL_int_Ioc := integrableOn_ito_drift_op hX_cont hX_ito T₁
      (measurable_ito_drift_op (hu_c2 i) hX_meas hu_meas) (by positivity)
      fun s hs ω ↦ (hFi_bd le_rfl ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ (X s ω)).2.2
    have hsplit := setIntegral_Ioc_split hT₀₁ hL_int_Ioc
    have hIoc_zero : ∫ s in Set.Ioc T₀ T₁, (∫ ω, L_i s ω ∂P) ∂nnvolume = 0 :=
      (setIntegral_congr_fun measurableSet_Ioc hL_zero).trans (by simp)
    dsimp only [L_i] at hsplit hIoc_zero
    have hmi_eq (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
        m' t i = ∫ ω, u t (X (Real.toNNReal t) ω) i ∂P := by
      have hL := (innerSL ℝ (e i)).integral_comp_comm (hu_int_t (Set.Ioo_subset_Icc_self ht))
      dsimp only [e] at hL
      simp only [innerSL_apply_apply, EuclideanSpace.basisFun_inner] at hL
      exact hL.symm
    rw [hmi_eq t₁ ⟨ht₀.trans_le ht₀₁, ht₁⟩, hmi_eq t₀ ⟨ht₀, ht₀₁.trans_lt ht₁⟩]
    rw [← ht₁_eq, ← ht₀_eq]
    simp only [Real.toNNReal_coe]
    change ∫ ω, F_i (T₁ : ℝ) (X T₁ ω) ∂P = ∫ ω, F_i (T₀ : ℝ) (X T₀ ω) ∂P
    linarith
  have hm''_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m' 0 t := fun t ht ↦
    (hasDerivAt_const t (m' t)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
        rcases le_total s t with hst | hts
        · exact (hm'_const s t hs.1 hst ht.2).symm
        · exact hm'_const t s ht.1 hts hs.2)
  exact eq_linearInterpolant_of_second_deriv_zero hm_cont hm_deriv hm''_zero hm_in hm_tar

/-- **Theorem (`thm:linear-guidance`, `SI:eq:nu-linear`, measure effective-potential form)**:
for $f_t = 0$ and mean-field effective potential
$V_t^{(\mathrm{eff})}(x) = \int \frac{\beta_t}{2}\|x - y\|^2\,\mathrm{d}(\mathrm{Law}(X_t))(y)$,
spacetime $C^2$ Itô calculus on `MultiWienerSpace (Fin n)` forces
$m_t = (1 - t)\bar m^{(\mathrm{in})} + t\bar m^{(\mathrm{tar})}$ for all $t \in [0, 1]$. -/
theorem thm_linear_guidance_ito {n : ℕ} (β : ℝ → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℝ → EuclideanSpace ℝ (Fin n)) (mIn mTar : EuclideanSpace ℝ (Fin n))
    (hu_eq : ∀ s x, u s x = -∇ (J s) x)
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hm_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      m s = ∫ ω, X (Real.toNNReal s) ω ∂(multiWienerMeasure (Fin n)))
    (hm_in : m 0 = mIn) (hm_tar : m 1 = mTar)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_ito : ∀ i : Fin n, IsMultiItoProcess (multiWienerFiltration (Fin n))
      (multiWienerCoord (κ := Fin n)) (multiWienerMeasure (Fin n))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ u (s : ℝ) (X s ω) i) (fun k _ _ ↦ if k = i then 1 else 0))
    (hHJB : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x,
      IsMFHJBSolutionAt
        (fun r z ↦ effectivePotential (isotropicQuadPotential (β r))
          (Measure.map (X (Real.toNNReal r)) (multiWienerMeasure (Fin n))) z)
        0 J s x)
    (hu_c2 : ∀ i : Fin n, ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ u (y 0) (WithLp.toLp 2 (Fin.tail y)) i))
    (hJ_tx : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (s, x))
    (hJ_x3 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ContDiffAt ℝ 3 (J s) x)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖u s x‖ ≤ C * (1 + ‖x‖) ∧ |β s| ≤ C ∧
        ∀ i : Fin n,
          |deriv (fun r ↦ u r x i) s| ≤ C * (1 + ‖x‖ ^ 2) ∧
          ‖∇ (fun z ↦ u s z i) x‖ ≤ C * (1 + ‖x‖) ∧
          |Δ (fun z ↦ u s z i) x| ≤ C * (1 + ‖x‖ ^ 2)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, m t = linearInterpolant mIn mTar t := by
  let P := multiWienerMeasure (Fin n)
  let c : ℝ → ℝ := fun r ↦
    (β r / 2) * (TauCeti.covMatrix (Measure.map (X (Real.toNNReal r)) P)).trace
  have hX_meas := measurable_uncurry_X hX_ito
  have hHJB' : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x,
      IsMFHJBSolutionAt (fun r z ↦ guidedQuadPotential (β r) (m r) z + c r) 0 J s x := by
    intro s hs x
    have hXs_meas : Measurable (X (Real.toNNReal s)) :=
      hX_meas.comp (measurable_const.prodMk measurable_id)
    have : IsProbabilityMeasure (Measure.map (X (Real.toNNReal s)) P) :=
      (Measure.isProbabilityMeasure_map_iff hXs_meas.aemeasurable).mpr inferInstance
    have hXs_lp : MemLp (X (Real.toNNReal s)) 2 P :=
      (memLp_norm_iff hXs_meas.aestronglyMeasurable).mp
        (memLp_norm_euclidean hX_ito (Real.toNNReal s))
    have hid_lp : MemLp id 2 (Measure.map (X (Real.toNNReal s)) P) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hXs_meas.aemeasurable).mpr hXs_lp
    have hint_map : ∫ y, y ∂(Measure.map (X (Real.toNNReal s)) P) = m s := by
      change ∫ y, id y ∂(Measure.map (X (Real.toNNReal s)) P) = m s
      rw [integral_map hXs_meas.aemeasurable aestronglyMeasurable_id]
      exact (hm_eq s (Set.Ioo_subset_Icc_self hs)).symm
    have hveff := effectivePotential_isotropicQuad (β s)
      (Measure.map (X (Real.toNNReal s)) P) hid_lp x
    rw [hint_map] at hveff
    have hhjb := hHJB s hs x
    simp only [isMFHJBSolutionAt_iff] at hhjb ⊢
    rw [hveff] at hhjb
    dsimp only [c]
    simpa only [Pi.zero_apply, inner_zero_left, zero_add] using hhjb
  exact thm_linear_guidance_ito_guided β c X X₀ J u m mIn mTar hu_eq hm_cont hm_eq hm_in hm_tar
    hX_cont hX_ito hHJB' hu_c2 hJ_tx hJ_x3 hgrowth

end VerificationAndGuidance

section NonvacuousWitness

private lemma witness_path_integral_eq (w : ℝ≥0 → ℝ) (hw : Continuous w) (_hw0 : w 0 = 0)
    (m : ℝ) (t : ℝ≥0) :
    let z : ℝ≥0 → ℝ := fun r ↦ Real.exp (-2 * (r : ℝ)) *
      ∫ s in Set.Ioc 0 r, Real.exp (2 * (s : ℝ)) * w s ∂nnvolume
    (t : ℝ) * m + w t - 2 * z t =
      (∫ s in Set.Ioc 0 t, (-2 * ((s : ℝ) * m + w s - 2 * z s) + (2 * (s : ℝ) + 1) * m) ∂nnvolume) +
        w t := by
  intro z
  let g : ℝ → ℝ := fun r ↦ Real.exp (2 * r) * w (Real.toNNReal r)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hw.comp continuous_real_toNNReal)
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  have hI_deriv (r : ℝ) : HasDerivAt I (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  let Z : ℝ → ℝ := fun r ↦ Real.exp (-2 * r) * I r
  have hZ_deriv (r : ℝ) : HasDerivAt Z (-2 * Z r + w (Real.toNNReal r)) r := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (-2 * Real.exp (-2 * r)) r :=
      (((hasDerivAt_id r).const_mul (-2)).exp).congr_deriv (by simp only [id_eq]; ring)
    refine (hexp.mul (hI_deriv r)).congr_deriv ?_
    dsimp only [Z, g]
    rw [show -2 * Real.exp (-2 * r) * I r + Real.exp (-2 * r) * (Real.exp (2 * r) *
        w (Real.toNNReal r)) = -2 * (Real.exp (-2 * r) * I r) +
        (Real.exp (-2 * r) * Real.exp (2 * r)) * w (Real.toNNReal r) by ring,
      ← Real.exp_add, show -2 * r + 2 * r = 0 by ring, Real.exp_zero, one_mul]
  have hZ_cont : Continuous Z := continuous_iff_continuousAt.mpr fun r ↦ (hZ_deriv r).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hZ_deriv r)
    ((continuous_const.mul hZ_cont).add (hw.comp continuous_real_toNNReal) |>.intervalIntegrable
      0 (t : ℝ))
  have hIr (r : ℝ≥0) : I (r : ℝ) = ∫ s in Set.Ioc 0 r, Real.exp (2 * (s : ℝ)) * w s ∂nnvolume := by
    dsimp only [I]
    rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral]; simp [g]
  have hZr (r : ℝ≥0) : Z (r : ℝ) = z r := by simp [Z, z, hIr r]
  have hZ0 : Z 0 = 0 := by simp [Z, I]
  have hz_int : z t = ∫ s in Set.Ioc 0 t, (-2 * z s + w s) ∂nnvolume := by
    rw [← hZr t, ← sub_zero (Z (t : ℝ)), ← hZ0, ← hftc,
      ← setIntegral_Ioc_nnvolume_eq_intervalIntegral]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [hZr s]
  have hint_const : ∫ _s in Set.Ioc 0 t, m ∂nnvolume = (t : ℝ) * m := by
    simp [Measure.real_def, nnvolume_Ioc]
  have hint_integrand : IntegrableOn (fun s ↦ -2 * z s + w s) (Set.Ioc 0 t) nnvolume := by
    have hz_cont : Continuous z := by
      rw [show z = fun r : ℝ≥0 ↦ Z (r : ℝ) from funext fun r ↦ (hZr r).symm]
      exact hZ_cont.comp NNReal.continuous_coe
    have hcont : Continuous (fun s : ℝ≥0 ↦ -2 * z s + w s) :=
      (continuous_const.mul hz_cont).add hw
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    exact IntegrableOn.of_bound (by simp [nnvolume_Ioc])
      hcont.aestronglyMeasurable.restrict M
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hM s (Set.Ioc_subset_Icc_self hs))
  have hrew : (fun s : ℝ≥0 ↦ -2 * ((s : ℝ) * m + w s - 2 * z s) + (2 * (s : ℝ) + 1) * m) =
      fun s : ℝ≥0 ↦ m + (-2) * (-2 * z s + w s) := funext fun s ↦ by ring
  rw [hrew, integral_add (integrableOn_const (by simp [nnvolume_Ioc])) (hint_integrand.const_mul _),
    integral_const_mul, hint_const, ← hz_int]
  ring

private lemma witness_isMultiItoProcess (m : ℝ) (i : Fin 2) :
    let P := multiWienerMeasure (Fin 2)
    let ℱ := multiWienerFiltration (Fin 2)
    let hW := fun k : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k
    let X : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun t ω ↦
      (t : ℝ) * m + multiWienerCoord i t ω -
        2 * Real.exp (-2 * (t : ℝ)) *
          ∫ s in Set.Ioc 0 t, Real.exp (2 * (s : ℝ)) * multiWienerCoord i s ω ∂nnvolume
    IsMultiItoProcess ℱ (multiWienerCoord (κ := Fin 2)) P hW X (fun _ ↦ 0)
      (fun s ω ↦ -2 * X s ω + (2 * (s : ℝ) + 1) * m) (fun k _ _ ↦ if k = i then 1 else 0) := by
  intro P ℱ hW X
  have hcW (k : Fin 2) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  let H : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
    fun s ω ↦ Real.exp (2 * (s : ℝ)) * multiWienerCoord i s ω
  have hW_pred : IsStronglyPredictable ℱ (multiWienerCoord i) :=
    (adapted_multiWienerCoord i).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord i)
  have hH_pred : IsStronglyPredictable ℱ H :=
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).mul hW_pred
  have hH_bi : BrownianIntegrable ℱ P H := by
    refine brownianIntegrable_of_uniform_L2_bound hH_pred fun T ↦
      ⟨Real.exp (4 * (T : ℝ)) * (T : ℝ), fun s hs ↦ ?_⟩
    have hWs_lp : MemLp (multiWienerCoord i s) 2 P := by
      simpa using memLp_sub_multiWienerCoord i bot_le 2
    refine ⟨hWs_lp.const_mul _, ?_⟩
    have hsq : (fun ω ↦ (H s ω) ^ 2) =
        fun ω ↦ Real.exp (4 * (s : ℝ)) * (multiWienerCoord i s ω - multiWienerCoord i 0 ω) ^ 2 :=
      funext fun ω ↦ by
        simp only [H, multiWienerCoord_zero, sub_zero, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hsq, integral_const_mul]
    have h2 : ∫ ω, (multiWienerCoord i s ω - multiWienerCoord i 0 ω) ^ 2 ∂P = (s : ℝ) := by
      simpa using integral_pow_two_mul_sub_multiWienerCoord i bot_le 1
    rw [h2]; gcongr
  have hX_cont (ω : MultiWienerSpace (Fin 2)) : Continuous (fun t ↦ X t ω) := by
    let g : ℝ → ℝ := fun r ↦ Real.exp (2 * r) * multiWienerCoord i (Real.toNNReal r) ω
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_multiWienerCoord i ω).comp continuous_real_toNNReal)
    have hint_cont : Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
      have heq : (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) =
          fun t : ℝ≥0 ↦ ∫ r in (0 : ℝ)..(t : ℝ), g r := funext fun t ↦ by
        rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral]; simp [H, g]
      rw [heq]
      exact (intervalIntegral.continuous_primitive
        (fun a b ↦ hg_cont.intervalIntegrable a b) 0).comp NNReal.continuous_coe
    exact ((NNReal.continuous_coe.mul continuous_const).add (continuous_multiWienerCoord i ω)).sub
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).mul hint_cont)
  have hX_pred : IsStronglyPredictable ℱ X := by
    refine StronglyAdapted.isStronglyPredictable_of_continuous (fun t ↦ ?_) hX_cont
    exact (stronglyMeasurable_const.add (adapted_multiWienerCoord i t).stronglyMeasurable).sub
      (((isStronglyPredictable_integral_Ioc hH_pred).stronglyAdapted t).const_mul _)
  have hX_lp (t : ℝ≥0) : MemLp (X t) 2 P := by
    have hWt_lp : MemLp (multiWienerCoord i t) 2 P := by
      simpa using memLp_sub_multiWienerCoord i bot_le 2
    exact ((memLp_const ((t : ℝ) * m)).add hWt_lp).sub
      ((memLp_and_integral_sq_integral_Ioc_le hH_bi t).1.const_mul _)
  have hX_bi : BrownianIntegrable ℱ P X := by
    refine brownianIntegrable_of_uniform_L2_bound hX_pred fun T ↦ ?_
    obtain ⟨habs_lp, _⟩ := memLp_and_integral_sq_setIntegral_abs_le hH_bi T
    let C_T : ℝ := 3 * (((T : ℝ) * |m|) ^ 2 + (T : ℝ) +
      4 * ∫ ω, (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ∂P)
    refine ⟨C_T, fun t ht ↦ ⟨hX_lp t, ?_⟩⟩
    have hpw : ∀ᵐ ω ∂P, (X t ω) ^ 2 ≤
        3 * (((T : ℝ) * |m|) ^ 2 + (multiWienerCoord i t ω - multiWienerCoord i 0 ω) ^ 2 +
          4 * (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2) := by
      filter_upwards [ae_integrableOn_and_continuous_integral_Ioc hH_bi] with ω hω
      have h1 : ((t : ℝ) * m) ^ 2 ≤ ((T : ℝ) * |m|) ^ 2 := by
        rw [← sq_abs ((t : ℝ) * m), abs_mul, abs_of_nonneg t.coe_nonneg]
        gcongr
      have hI_norm : |∫ s in Set.Ioc 0 t, H s ω ∂nnvolume| ≤
          ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)
      have hI_le : |∫ s in Set.Ioc 0 t, H s ω ∂nnvolume| ≤
          ∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume :=
        hI_norm.trans (setIntegral_mono_set (hω.1 T).norm (.of_forall fun _ ↦ abs_nonneg _)
          (.of_forall fun _ hx ↦ Set.Ioc_subset_Ioc_right ht hx))
      have hexp_le : Real.exp (-2 * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg])
      have h3 : (2 * Real.exp (-2 * (t : ℝ)) * ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2 ≤
          4 * (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 := by
        calc (2 * Real.exp (-2 * (t : ℝ)) * ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2
            = 4 * (Real.exp (-2 * (t : ℝ))) ^ 2 *
                |∫ s in Set.Ioc 0 t, H s ω ∂nnvolume| ^ 2 := by rw [sq_abs]; ring
          _ ≤ 4 * 1 ^ 2 * (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 := by gcongr
          _ = 4 * (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 := by ring
      have hsum3 : ∀ a b c : ℝ, (a + b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b + c), sq_nonneg (a + c)]
      have h0 := hsum3 ((t : ℝ) * m) (multiWienerCoord i t ω)
        (2 * Real.exp (-2 * (t : ℝ)) * ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume)
      simp only [X, multiWienerCoord_zero, sub_zero] at h0 ⊢
      linarith
    have h2 : ∫ ω, (multiWienerCoord i t ω - multiWienerCoord i 0 ω) ^ 2 ∂P = (t : ℝ) := by
      simpa using integral_pow_two_mul_sub_multiWienerCoord i bot_le 1
    have hwt_sq : Integrable (fun ω ↦ (multiWienerCoord i t ω - multiWienerCoord i 0 ω) ^ 2) P :=
      (memLp_sub_multiWienerCoord i bot_le 2).integrable_sq
    have hint_rhs : Integrable (fun ω ↦ 3 * (((T : ℝ) * |m|) ^ 2 +
        (multiWienerCoord i t ω - multiWienerCoord i 0 ω) ^ 2 +
        4 * (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2)) P :=
      (((integrable_const _).add hwt_sq).add (habs_lp.integrable_sq.const_mul 4)).const_mul 3
    have hint1 : Integrable (fun ω ↦ ((T : ℝ) * |m|) ^ 2 +
        (multiWienerCoord i t ω - multiWienerCoord i 0 ω) ^ 2) P :=
      (integrable_const _).add hwt_sq
    refine (integral_mono_ae (hX_lp t).integrable_sq hint_rhs hpw).trans ?_
    rw [integral_const_mul, integral_add hint1 (habs_lp.integrable_sq.const_mul 4),
      integral_add (integrable_const _) hwt_sq,
      integral_const, probReal_univ, one_smul, h2, integral_const_mul]
    have ht_real : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
    linarith
  have ha_bi : BrownianIntegrable ℱ P (fun s ω ↦ -2 * X s ω + (2 * (s : ℝ) + 1) * m) := by
    refine (hX_bi.const_mul (-2)).add (brownianIntegrable_of_local_bound
      (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ by fun_prop)) fun T ↦ ⟨(2 * (T : ℝ) + 1) * |m|, fun s hs _ ↦ ?_⟩)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [NNReal.coe_le_coe.mpr hs]) (abs_nonneg _)
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const, MemLp.zero, hX_pred, .of_forall hX_cont, hX_lp, ha_bi,
    fun k ↦ brownianIntegrable_of_bound
      (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const)) (K := 1) (fun _ _ ↦ by split_ifs <;> norm_num),
    fun t ↦ ?_⟩
  have h0 (k : Fin 2) :
      (hW k).itoIntegral (fun _ _ ↦ if k = i then (1 : ℝ) else 0) t =ᵐ[P]
        fun ω ↦ if k = i then multiWienerCoord i t ω else 0 := by
    by_cases hk : k = i
    · subst hk
      rw [show (fun _ _ ↦ if k = k then (1 : ℝ) else 0) =
          (1 : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) from funext₂ fun _ _ ↦ by simp]
      exact (((hW k).itoIntegral_one_indist (hcW k)).ae_eq_eval t).mono fun ω hω ↦ by simp [hω]
    · rw [show (fun _ _ ↦ if k = i then (1 : ℝ) else 0) =
          (0 : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) from funext₂ fun _ _ ↦ by simp [hk]]
      exact (((hW k).itoIntegral_zero_indist (hcW k)).ae_eq_eval t).mono fun ω hω ↦ by
        simp [hk, hω]
  filter_upwards [ae_all_iff.mpr h0] with ω hWω
  have hsum : ∑ k : Fin 2, (hW k).itoIntegral (fun _ _ ↦ if k = i then (1 : ℝ) else 0) t ω =
      multiWienerCoord i t ω := by
    simp only [hWω]
    fin_cases i <;> simp
  rw [hsum, zero_add]
  dsimp only [X]
  have hpi := witness_path_integral_eq (fun s ↦ multiWienerCoord i s ω)
    (continuous_multiWienerCoord i ω) (multiWienerCoord_zero i ω) m t
  dsimp only at hpi; simpa only [mul_assoc] using hpi

private noncomputable def witnessX (mTar : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ (t : ℝ) * mTar i + multiWienerCoord i t ω -
    2 * Real.exp (-2 * (t : ℝ)) *
      ∫ s in Set.Ioc 0 t, Real.exp (2 * (s : ℝ)) * multiWienerCoord i s ω ∂nnvolume

private noncomputable def witnessU (mTar : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-2 : ℝ) • x + (2 * s + 1) • mTar

private lemma witnessX_continuous (mTar : EuclideanSpace ℝ (Fin 2))
    (ω : MultiWienerSpace (Fin 2)) : Continuous (fun t ↦ witnessX mTar t ω) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  let g : ℝ → ℝ := fun r ↦ Real.exp (2 * r) * multiWienerCoord i (Real.toNNReal r) ω
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_multiWienerCoord i ω).comp continuous_real_toNNReal)
  have hint : Continuous (fun t : ℝ≥0 ↦
      ∫ s in Set.Ioc 0 t, Real.exp (2 * (s : ℝ)) * multiWienerCoord i s ω ∂nnvolume) := by
    rw [show (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t,
          Real.exp (2 * (s : ℝ)) * multiWienerCoord i s ω ∂nnvolume) =
        fun t : ℝ≥0 ↦ ∫ r in (0 : ℝ)..(t : ℝ), g r from funext fun t ↦ by
      rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral]; simp [g]]
    exact (intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.intervalIntegrable a b) 0).comp NNReal.continuous_coe
  exact ((NNReal.continuous_coe.mul continuous_const).add (continuous_multiWienerCoord i ω)).sub
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe))).mul hint)

private lemma witnessX_isMultiItoProcess (mTar : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    IsMultiItoProcess (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
      (multiWienerMeasure (Fin 2)) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ witnessX mTar s ω i) (fun _ ↦ 0)
      (fun s ω ↦ witnessU mTar (s : ℝ) (witnessX mTar s ω) i)
      (fun k _ _ ↦ if k = i then 1 else 0) := by
  simpa [witnessX, witnessU, PiLp.toLp_apply, smul_eq_mul, add_comm, add_left_comm,
    add_assoc] using witness_isMultiItoProcess (mTar i) i

private lemma witnessU_bdd (mTar : EuclideanSpace ℝ (Fin 2)) (T : ℝ≥0) :
    ∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ R → ‖witnessU mTar s x‖ ≤ M :=
  fun R _ ↦ ⟨2 * R + (2 * (T : ℝ) + 1) * ‖mTar‖, fun s hs x hx ↦ by
    calc ‖witnessU mTar s x‖ = ‖(-2 : ℝ) • x + (2 * s + 1) • mTar‖ := rfl
      _ ≤ ‖(-2 : ℝ) • x‖ + ‖(2 * s + 1) • mTar‖ := norm_add_le _ _
      _ = 2 * ‖x‖ + |2 * s + 1| * ‖mTar‖ := by rw [norm_smul, norm_smul]; norm_num
      _ ≤ 2 * R + (2 * (T : ℝ) + 1) * ‖mTar‖ := by
          rw [abs_of_nonneg (by linarith [hs.1])]
          gcongr; exact hs.2⟩

private lemma hasGradientAt_coord_e2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) x :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)).hasFDerivAt).congr_of_eventuallyEq
    (.of_forall fun z ↦ by dsimp only; rw [innerSL_apply_apply, EuclideanSpace.basisFun_inner])

private lemma witness_mean_coord (mTar : EuclideanSpace ℝ (Fin 2)) (T : ℝ≥0) (i : Fin 2) :
    ∫ ω, witnessX mTar T ω i ∂(multiWienerMeasure (Fin 2)) = (T : ℝ) * mTar i := by
  let P := multiWienerMeasure (Fin 2)
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let pᵢ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i.succ
  let F₁ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s x ↦ Real.exp (2 * s) * (x i - s * mTar i)
  let Φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ Real.exp (2 * y 0) * (y i.succ - y 0 * mTar i)
  have hΦ₁ : ContDiff ℝ 2 Φ₁ := by
    have heq : Φ₁ = fun y ↦ Real.exp (2 * p₀ y) * (pᵢ y - p₀ y * mTar i) := rfl
    rw [heq]
    exact ((contDiff_const.mul p₀.contDiff).exp).mul
      (pᵢ.contDiff.sub (p₀.contDiff.mul contDiff_const))
  have hF₁_grad (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      HasGradientAt (F₁ s) (Real.exp (2 * s) • EuclideanSpace.basisFun (Fin 2) ℝ i) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact ((hasGradientAt_coord_e2 i x).hasFDerivAt.sub_const
      (s * mTar i)).const_mul (Real.exp (2 * s))
  have hF₁_lap (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Δ (F₁ s) x = 0 := by
    rw [← pointwiseDiv_gradient]
    have hg : ∇ (F₁ s) = fun z ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z +
        Real.exp (2 * s) • EuclideanSpace.basisFun (Fin 2) ℝ i := by
      ext z j; rw [(hF₁_grad s z).gradient]; simp
    rw [hg, pointwiseDiv_affine_toEuclideanLin]; simp
  have hF₁_dt (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      deriv (fun r ↦ F₁ r x) s = Real.exp (2 * s) * (2 * (x i - s * mTar i) - mTar i) := by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r)) (2 * Real.exp (2 * s)) s :=
      (((hasDerivAt_id s).const_mul 2).exp).congr_deriv (by simp only [id_eq]; ring)
    have hl : HasDerivAt (fun r : ℝ ↦ x i - r * mTar i) (-mTar i) s := by
      simpa using ((hasDerivAt_id s).mul_const (mTar i)).const_sub (x i)
    exact (he.mul hl).deriv.trans (by ring)
  have hL₁_zero (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      deriv (fun r ↦ F₁ r x) s + ⟪∇ (F₁ s) x, witnessU mTar s x⟫_ℝ +
        (1 / 2 : ℝ) * Δ (F₁ s) x = 0 := by
    rw [hF₁_dt, (hF₁_grad s x).gradient, hF₁_lap, inner_smul_left, EuclideanSpace.basisFun_inner]
    simp [witnessU]; ring
  let C₁ : ℝ := Real.exp (2 * (T : ℝ)) * (2 + (2 * (T : ℝ) + 1) * ‖mTar‖)
  have hF₁_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ x : EuclideanSpace ℝ (Fin 2),
        |F₁ s x| ≤ K * (1 + ‖x‖ ^ 2) ∧ |deriv (fun r ↦ F₁ r x) s| ≤ K * (1 + ‖x‖ ^ 2) ∧
        |deriv (fun r ↦ F₁ r x) s + ⟪∇ (F₁ s) x, witnessU mTar s x⟫_ℝ +
          (1 / 2 : ℝ) * Δ (F₁ s) x| ≤ K * (1 + ‖x‖ ^ 2) := by
    refine ⟨C₁, by positivity, fun s hs x ↦ ?_⟩
    have hexp : Real.exp (2 * s) ≤ Real.exp (2 * (T : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [hs.2])
    have hxi : |x i| ≤ 1 + ‖x‖ ^ 2 :=
      (PiLp.norm_apply_le x i).trans (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)])
    have hmi : |mTar i| ≤ ‖mTar‖ := PiLp.norm_apply_le mTar i
    have h1x : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    refine ⟨?_, ?_, by rw [hL₁_zero, abs_zero]; positivity⟩
    · calc |Real.exp (2 * s) * (x i - s * mTar i)|
          = Real.exp (2 * s) * |x i - s * mTar i| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (2 * (T : ℝ)) * (|x i| + s * |mTar i|) := by
            gcongr; exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hs.1])
        _ ≤ Real.exp (2 * (T : ℝ)) * (1 + ‖x‖ ^ 2 + (T : ℝ) * ‖mTar‖ * (1 + ‖x‖ ^ 2)) := by
            have hsm : s * |mTar i| ≤ (T : ℝ) * ‖mTar‖ * (1 + ‖x‖ ^ 2) :=
              (mul_le_mul hs.2 hmi (abs_nonneg _) (NNReal.coe_nonneg T)).trans
                (le_mul_of_one_le_right (by positivity) h1x)
            gcongr
        _ = Real.exp (2 * (T : ℝ)) * (1 + (T : ℝ) * ‖mTar‖) * (1 + ‖x‖ ^ 2) := by ring
        _ ≤ C₁ * (1 + ‖x‖ ^ 2) := by
            dsimp [C₁]; gcongr <;> linarith [NNReal.coe_nonneg T, norm_nonneg mTar]
    · rw [hF₁_dt, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlin : |2 * (x i - s * mTar i) - mTar i| ≤ 2 * |x i| + (2 * s + 1) * |mTar i| := by
        rw [show 2 * (x i - s * mTar i) - mTar i = 2 * x i - (2 * s + 1) * mTar i by ring]
        exact (abs_sub _ _).trans (by
          rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_nonneg (by norm_num),
            show |2 * s + 1| = 2 * s + 1 from abs_of_nonneg (by linarith [hs.1])])
      have hsm : (2 * s + 1) * |mTar i| ≤ (2 * (T : ℝ) + 1) * ‖mTar‖ * (1 + ‖x‖ ^ 2) :=
        (mul_le_mul (by linarith [hs.2]) hmi (abs_nonneg _)
          (by linarith [NNReal.coe_nonneg T])).trans (le_mul_of_one_le_right (by positivity) h1x)
      calc Real.exp (2 * s) * |2 * (x i - s * mTar i) - mTar i|
          ≤ Real.exp (2 * (T : ℝ)) * (2 * |x i| + (2 * s + 1) * |mTar i|) := by gcongr
        _ ≤ Real.exp (2 * (T : ℝ)) *
              (2 * (1 + ‖x‖ ^ 2) + (2 * (T : ℝ) + 1) * ‖mTar‖ * (1 + ‖x‖ ^ 2)) := by gcongr
        _ = C₁ * (1 + ‖x‖ ^ 2) := by dsimp [C₁]; ring
  have heq := ito_expectation_of_isMultiItoProcess (X₀ := fun _ ↦ 0)
    (witnessX_continuous mTar) (witnessX_isMultiItoProcess mTar) T (witnessU_bdd mTar T)
    F₁ hΦ₁ hF₁_growth
  dsimp only at heq
  have hL_zero : ∫ s in Set.Ioc 0 T, (∫ ω, (deriv (fun r ↦ F₁ r (witnessX mTar s ω)) (s : ℝ) +
      ⟪∇ (F₁ (s : ℝ)) (witnessX mTar s ω), witnessU mTar (s : ℝ) (witnessX mTar s ω)⟫_ℝ +
      (1 / 2 : ℝ) * Δ (F₁ (s : ℝ)) (witnessX mTar s ω)) ∂P) ∂nnvolume = 0 := by
    simp_rw [hL₁_zero]; simp
  have h0_zero : ∫ ω, F₁ 0 (witnessX mTar 0 ω) ∂P = 0 := by
    have hX0 (ω : MultiWienerSpace (Fin 2)) : witnessX mTar 0 ω i = 0 := by
      simp [witnessX, multiWienerCoord_zero]
    simp [F₁, hX0]
  rw [hL_zero, h0_zero, add_zero] at heq
  have hXT_int : Integrable (fun ω ↦ witnessX mTar T ω i) P :=
    ((witnessX_isMultiItoProcess mTar i).memLp_X T).integrable one_le_two
  have hF₁_eq : ∫ ω, F₁ (T : ℝ) (witnessX mTar T ω) ∂P =
      Real.exp (2 * (T : ℝ)) * ((∫ ω, witnessX mTar T ω i ∂P) - (T : ℝ) * mTar i) := by
    simp only [F₁]
    rw [integral_const_mul, integral_sub hXT_int (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [hF₁_eq, mul_eq_zero, or_iff_right (Real.exp_ne_zero _), sub_eq_zero] at heq
  exact heq

private lemma witness_mean_eq (mTar : EuclideanSpace ℝ (Fin 2)) (T : ℝ≥0) :
    ∫ ω, witnessX mTar T ω ∂(multiWienerMeasure (Fin 2)) = (T : ℝ) • mTar := by
  let P := multiWienerMeasure (Fin 2)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hXT_int : Integrable (witnessX mTar T) P := by
    rw [show witnessX mTar T = fun ω ↦ ∑ i : Fin 2, (witnessX mTar T ω i) • e i from
      funext fun ω ↦ eq_sum_basisFun (witnessX mTar T ω)]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (((witnessX_isMultiItoProcess mTar i).memLp_X T).integrable one_le_two).smul_const (e i)
  ext i
  have hL := (innerSL ℝ (e i)).integral_comp_comm hXT_int
  dsimp only [e] at hL
  simp only [innerSL_apply_apply, EuclideanSpace.basisFun_inner] at hL
  rw [← hL, witness_mean_coord mTar T i]
  simp

private lemma witness_var_norm_sq (mTar : EuclideanSpace ℝ (Fin 2)) (T : ℝ≥0) :
    ∫ ω, ‖witnessX mTar T ω - (T : ℝ) • mTar‖ ^ 2 ∂(multiWienerMeasure (Fin 2)) =
      (1 - Real.exp (-4 * (T : ℝ))) / 2 := by
  let P := multiWienerMeasure (Fin 2)
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let pᵢ (j : Fin 2) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j.succ
  let F₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun s x ↦ Real.exp (4 * s) * ‖x - s • mTar‖ ^ 2
  let Φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ F₂ (y 0) (WithLp.toLp 2 (Fin.tail y))
  have hΦ₂ : ContDiff ℝ 2 Φ₂ := by
    rw [show Φ₂ = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (4 * p₀ y) *
          ((pᵢ 0 y - p₀ y * mTar 0) ^ 2 + (pᵢ 1 y - p₀ y * mTar 1) ^ 2) from
      funext fun y ↦ by
        simp only [Φ₂, F₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, Fin.tail]; rfl]
    exact ((contDiff_const.mul p₀.contDiff).exp).mul
      ((((pᵢ 0).contDiff.sub (p₀.contDiff.mul contDiff_const)).pow 2).add
        (((pᵢ 1).contDiff.sub (p₀.contDiff.mul contDiff_const)).pow 2))
  have hF₂_grad (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      HasGradientAt (F₂ s) ((2 * Real.exp (4 * s)) • (x - s • mTar)) x := by
    have heq : F₂ s = guidedQuadPotential (2 * Real.exp (4 * s)) (s • mTar) :=
      funext fun z ↦ by simp [F₂, guidedQuadPotential_apply]
    rw [heq]
    exact hasGradientAt_guidedQuadPotential (2 * Real.exp (4 * s)) (s • mTar) x
  have hF₂_lap (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Δ (F₂ s) x = 4 * Real.exp (4 * s) := by
    rw [← pointwiseDiv_gradient]
    have hg : ∇ (F₂ s) = fun z ↦
        ((2 * Real.exp (4 * s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z +
          (-(2 * Real.exp (4 * s) * s) • mTar) := by
      ext z i; rw [(hF₂_grad s z).gradient]; simp [Matrix.toEuclideanLin]; ring
    rw [hg, pointwiseDiv_affine_toEuclideanLin]; simp [Matrix.trace]; ring
  have hF₂_dt (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      deriv (fun r ↦ F₂ r x) s =
        4 * Real.exp (4 * s) * ‖x - s • mTar‖ ^ 2 -
          2 * Real.exp (4 * s) * ⟪x - s • mTar, mTar⟫_ℝ := by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (4 * r)) (4 * Real.exp (4 * s)) s :=
      (((hasDerivAt_id s).const_mul 4).exp).congr_deriv (by simp only [id_eq]; ring)
    have hsub : HasDerivAt (fun r ↦ x - r • mTar) (-mTar) s := by
      simpa using (hasDerivAt_const s x).fun_sub ((hasDerivAt_id s).smul_const mTar)
    have hsq : HasDerivAt (fun r ↦ ‖x - r • mTar‖ ^ 2) (-2 * ⟪x - s • mTar, mTar⟫_ℝ) s := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact (hsub.inner ℝ hsub).congr_deriv (by
        simp only [inner_neg_left, inner_neg_right, real_inner_comm mTar (x - s • mTar)]; ring)
    exact (he.mul hsq).deriv.trans (by ring)
  have hL₂_eq (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      deriv (fun r ↦ F₂ r x) s + ⟪∇ (F₂ s) x, witnessU mTar s x⟫_ℝ +
        (1 / 2 : ℝ) * Δ (F₂ s) x = 2 * Real.exp (4 * s) := by
    rw [hF₂_dt, (hF₂_grad s x).gradient, hF₂_lap]
    have hu_rew : witnessU mTar s x = (-2 : ℝ) • (x - s • mTar) + mTar := by
      ext j; simp [witnessU]; ring
    rw [hu_rew, inner_smul_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  let B : ℝ := (T : ℝ) ^ 2 + 1
  let M : ℝ := ‖mTar‖ ^ 2 + 1
  let C₂ : ℝ := Real.exp (4 * (T : ℝ)) * (12 * B * M)
  have hF₂_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ x : EuclideanSpace ℝ (Fin 2),
        |F₂ s x| ≤ K * (1 + ‖x‖ ^ 2) ∧ |deriv (fun r ↦ F₂ r x) s| ≤ K * (1 + ‖x‖ ^ 2) ∧
        |deriv (fun r ↦ F₂ r x) s + ⟪∇ (F₂ s) x, witnessU mTar s x⟫_ℝ +
          (1 / 2 : ℝ) * Δ (F₂ s) x| ≤ K * (1 + ‖x‖ ^ 2) := by
    refine ⟨C₂, by positivity, fun s hs x ↦ ?_⟩
    have hexp : Real.exp (4 * s) ≤ Real.exp (4 * (T : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [hs.2])
    have h1B : (1 : ℝ) ≤ B := le_add_of_nonneg_left (sq_nonneg _)
    have h1M : (1 : ℝ) ≤ M := le_add_of_nonneg_left (sq_nonneg _)
    have h1X : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hBM_ge1 : (1 : ℝ) ≤ B * M := one_le_mul_of_one_le_of_one_le h1B h1M
    have hxm_le : ‖x - s • mTar‖ ^ 2 ≤ 2 * B * M * (1 + ‖x‖ ^ 2) := by
      have h1 : ‖x - s • mTar‖ ≤ ‖x‖ + s * ‖mTar‖ := (norm_sub_le x _).trans
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1])
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hs2 : s ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
      have hsq_le : ‖x - s • mTar‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ((T : ℝ) ^ 2 * ‖mTar‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x‖ - s * ‖mTar‖), sq_nonneg ‖mTar‖]
      have hax : ‖x‖ ^ 2 ≤ B * M * ‖x‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hBM_ge1
      have hbm : (T : ℝ) ^ 2 * ‖mTar‖ ^ 2 ≤ B * M := mul_le_mul
        (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
        (sq_nonneg _) (by positivity)
      calc ‖x - s • mTar‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ((T : ℝ) ^ 2 * ‖mTar‖ ^ 2) := hsq_le
        _ ≤ 2 * (B * M * ‖x‖ ^ 2) + 2 * (B * M) := by linarith
        _ = 2 * B * M * (1 + ‖x‖ ^ 2) := by ring
    have hin_le : |⟪x - s • mTar, mTar⟫_ℝ| ≤ 2 * B * M * (1 + ‖x‖ ^ 2) := by
      have h1 := abs_real_inner_le_norm (x - s • mTar) mTar
      have h2 : ‖x - s • mTar‖ ≤ ‖x‖ + (T : ℝ) * ‖mTar‖ := (norm_sub_le x _).trans
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact add_le_add_right (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)) _)
      have h3 : ‖x‖ * ‖mTar‖ ≤ B * M * (1 + ‖x‖ ^ 2) := by
        have hx2 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
        have hm2 : ‖mTar‖ ≤ M := by dsimp [M]; nlinarith [sq_nonneg (‖mTar‖ - 1 / 2)]
        exact ((mul_le_mul hx2 hm2 (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)).trans
          ((le_mul_of_one_le_left (by positivity) h1B).trans_eq (by ring))
      have h4 : (T : ℝ) * ‖mTar‖ ^ 2 ≤ B * M * (1 + ‖x‖ ^ 2) := by
        have hTB : (T : ℝ) ≤ B := by dsimp [B]; nlinarith [sq_nonneg ((T : ℝ) - 1 / 2)]
        exact (mul_le_mul hTB (le_add_of_nonneg_right zero_le_one)
          (sq_nonneg _) (by positivity)).trans (le_mul_of_one_le_right (by positivity) h1X)
      have h5 := (mul_le_mul_of_nonneg_right h2 (norm_nonneg mTar)).trans_eq (add_mul _ _ _)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [show |F₂ s x| = Real.exp (4 * s) * ‖x - s • mTar‖ ^ 2 from
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hbm_nn : 0 ≤ B * M * (1 + ‖x‖ ^ 2) := by positivity
      calc Real.exp (4 * s) * ‖x - s • mTar‖ ^ 2
          ≤ Real.exp (4 * (T : ℝ)) * (2 * B * M * (1 + ‖x‖ ^ 2)) :=
            mul_le_mul hexp hxm_le (sq_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp (4 * (T : ℝ)) * (12 * B * M * (1 + ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = C₂ * (1 + ‖x‖ ^ 2) := by dsimp [C₂]; ring
    · rw [hF₂_dt]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num),
        abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (by norm_num)]
      have ht1 := mul_le_mul hexp hxm_le (sq_nonneg _) (Real.exp_pos _).le
      have ht2 := mul_le_mul hexp hin_le (abs_nonneg _) (Real.exp_pos _).le
      dsimp [C₂]; linarith
    · rw [hL₂_eq, abs_of_pos (by positivity)]
      have h12 : Real.exp (4 * s) ≤ Real.exp (4 * (T : ℝ)) * (B * M * (1 + ‖x‖ ^ 2)) :=
        hexp.trans (le_mul_of_one_le_right (Real.exp_pos _).le
          (one_le_mul_of_one_le_of_one_le hBM_ge1 h1X))
      calc 2 * Real.exp (4 * s) ≤ 12 * Real.exp (4 * s) := by linarith [Real.exp_pos (4 * s)]
        _ ≤ 12 * (Real.exp (4 * (T : ℝ)) * (B * M * (1 + ‖x‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = C₂ * (1 + ‖x‖ ^ 2) := by dsimp [C₂]; ring
  have heq := ito_expectation_of_isMultiItoProcess (X₀ := fun _ ↦ 0)
    (witnessX_continuous mTar) (witnessX_isMultiItoProcess mTar) T (witnessU_bdd mTar T)
    F₂ hΦ₂ hF₂_growth
  dsimp only at heq
  have h0_zero : ∫ ω, F₂ 0 (witnessX mTar 0 ω) ∂P = 0 := by
    have hX0 (ω : MultiWienerSpace (Fin 2)) : witnessX mTar 0 ω = 0 := by
      ext j; simp [witnessX, multiWienerCoord_zero]
    simp [F₂, hX0]
  have hL_int : ∫ s in Set.Ioc 0 T, (∫ ω, (deriv (fun r ↦ F₂ r (witnessX mTar s ω)) (s : ℝ) +
      ⟪∇ (F₂ (s : ℝ)) (witnessX mTar s ω), witnessU mTar (s : ℝ) (witnessX mTar s ω)⟫_ℝ +
      (1 / 2 : ℝ) * Δ (F₂ (s : ℝ)) (witnessX mTar s ω)) ∂P) ∂nnvolume =
      (Real.exp (4 * (T : ℝ)) - 1) / 2 := by
    have hpt : (fun s : ℝ≥0 ↦ ∫ ω, (deriv (fun r ↦ F₂ r (witnessX mTar s ω)) (s : ℝ) +
        ⟪∇ (F₂ (s : ℝ)) (witnessX mTar s ω), witnessU mTar (s : ℝ) (witnessX mTar s ω)⟫_ℝ +
        (1 / 2 : ℝ) * Δ (F₂ (s : ℝ)) (witnessX mTar s ω)) ∂P) =
        fun s : ℝ≥0 ↦ 2 * Real.exp (4 * (s : ℝ)) := by
      ext s; simp_rw [hL₂_eq]; simp [integral_const, probReal_univ]
    rw [hpt, setIntegral_Ioc_nnvolume_eq_intervalIntegral (g := fun r : ℝ ↦ 2 * Real.exp (4 * r))]
    have hderiv (r : ℝ) : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp (4 * y))
        (2 * Real.exp (4 * r)) r :=
      ((((hasDerivAt_id r).const_mul 4).exp).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp only [id_eq]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 (T : ℝ))
    rw [hftc]; simp; ring
  have hLHS : ∫ ω, F₂ (T : ℝ) (witnessX mTar T ω) ∂P =
      Real.exp (4 * (T : ℝ)) * ∫ ω, ‖witnessX mTar T ω - (T : ℝ) • mTar‖ ^ 2 ∂P := by
    simp only [F₂, integral_const_mul]
  rw [h0_zero, zero_add, hL_int, hLHS] at heq
  have hexp_mul : Real.exp (-4 * (T : ℝ)) * Real.exp (4 * (T : ℝ)) = 1 := by
    rw [← Real.exp_add, show -4 * (T : ℝ) + 4 * (T : ℝ) = 0 by ring, Real.exp_zero]
  calc ∫ ω, ‖witnessX mTar T ω - (T : ℝ) • mTar‖ ^ 2 ∂P
      = (Real.exp (-4 * (T : ℝ)) * Real.exp (4 * (T : ℝ))) *
          ∫ ω, ‖witnessX mTar T ω - (T : ℝ) • mTar‖ ^ 2 ∂P := by rw [hexp_mul, one_mul]
    _ = Real.exp (-4 * (T : ℝ)) * ((Real.exp (4 * (T : ℝ)) - 1) / 2) := by rw [mul_assoc, heq]
    _ = (1 - Real.exp (-4 * (T : ℝ))) / 2 := by
        rw [← mul_div_assoc, mul_sub, hexp_mul, mul_one]

private lemma witness_Veff_eq (mTar : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    effectivePotential (isotropicQuadPotential 4)
        (Measure.map (witnessX mTar (Real.toNNReal s)) (multiWienerMeasure (Fin 2))) x =
      2 * ‖x - (Real.toNNReal s : ℝ) • mTar‖ ^ 2 +
        (1 - Real.exp (-4 * (Real.toNNReal s : ℝ))) := by
  let P := multiWienerMeasure (Fin 2)
  let T : ℝ≥0 := Real.toNNReal s
  have hX_meas : Measurable (Function.uncurry (witnessX mTar)) := measurable_uncurry_X
    (X₀ := fun _ ↦ 0) (a := fun s ω ↦ witnessU mTar (s : ℝ) (witnessX mTar s ω))
    (witnessX_isMultiItoProcess mTar)
  have hXT_meas : Measurable (witnessX mTar T) :=
    hX_meas.comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure (Measure.map (witnessX mTar T) P) :=
    (Measure.isProbabilityMeasure_map_iff hXT_meas.aemeasurable).mpr inferInstance
  have hXT_lp : MemLp (witnessX mTar T) 2 P :=
    (memLp_norm_iff hXT_meas.aestronglyMeasurable).mp (memLp_norm_euclidean (X₀ := fun _ ↦ 0)
      (a := fun s ω ↦ witnessU mTar (s : ℝ) (witnessX mTar s ω))
      (witnessX_isMultiItoProcess mTar) T)
  have hid_lp : MemLp id 2 (Measure.map (witnessX mTar T) P) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXT_meas.aemeasurable).mpr hXT_lp
  have hint_map : ∫ y, y ∂(Measure.map (witnessX mTar T) P) = (T : ℝ) • mTar := by
    change ∫ y, id y ∂(Measure.map (witnessX mTar T) P) = (T : ℝ) • mTar
    rw [integral_map hXT_meas.aemeasurable aestronglyMeasurable_id]; exact witness_mean_eq mTar T
  have hcov : (TauCeti.covMatrix (Measure.map (witnessX mTar T) P)).trace =
      (1 - Real.exp (-4 * (T : ℝ))) / 2 := by
    have hvar_eq := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (Measure.map (witnessX mTar T) P) hid_lp ((T : ℝ) • mTar)
    rw [hint_map, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hvar_eq
    have hmap_var : ∫ y, ‖y - (T : ℝ) • mTar‖ ^ 2 ∂(Measure.map (witnessX mTar T) P) =
        ∫ ω, ‖witnessX mTar T ω - (T : ℝ) • mTar‖ ^ 2 ∂P := integral_map hXT_meas.aemeasurable
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    rw [← hvar_eq, hmap_var, witness_var_norm_sq mTar T]
  rw [effectivePotential_isotropicQuad 4 (Measure.map (witnessX mTar T) P) hid_lp x,
    hint_map, guidedQuadPotential_apply, hcov]; ring

/-- Explicit non-degenerate two-dimensional Ornstein--Uhlenbeck bridge witness on
`MultiWienerSpace (Fin 2)` with nonzero terminal mean $\bar m^{(\mathrm{tar})} = (2, -1)$ and
strictly positive interaction strength $\beta_t \equiv 4$, instantiating both
`hjb_costToGo_verification` (with Bellman optimality equality on $[0, 1]$) and
`thm_linear_guidance_ito`. -/
theorem stochasticGuidance_nonvacuous_witness :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    let P := multiWienerMeasure (Fin 2)
    let mTar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    let β : ℝ → ℝ := fun _ ↦ 4
    let X : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
      WithLp.toLp 2 fun i ↦ (t : ℝ) * mTar i + multiWienerCoord i t ω -
        2 * Real.exp (-2 * (t : ℝ)) *
          ∫ s in Set.Ioc 0 t, Real.exp (2 * (s : ℝ)) * multiWienerCoord i s ω ∂nnvolume
    let J : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s x ↦
      ‖x‖ ^ 2 - (2 * s + 1) * ⟪mTar, x⟫_ℝ - 3 * s - (1 / 4 : ℝ) * Real.exp (-4 * s) +
        (s ^ 2 + s / 2) * ‖mTar‖ ^ 2
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s x ↦
      -2 • x + (2 * s + 1) • mTar
    let Veff : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s x ↦
      effectivePotential (isotropicQuadPotential (β s)) (Measure.map (X (Real.toNNReal s)) P) x
    let m : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • mTar
    mTar ≠ 0 ∧
    (∀ s x, u s x = -∇ (J s) x) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, m s = ∫ ω, X (Real.toNNReal s) ω ∂P) ∧
    (∫ ω, J 0 (X 0 ω) ∂P =
      ∫ ω, J 1 (X 1 ω) ∂P +
        ∫ s in Set.Ioc (0 : ℝ≥0) 1,
          ∫ ω, ((1 / 2 : ℝ) * ‖u (s : ℝ) (X s ω)‖ ^ 2 + Veff (s : ℝ) (X s ω)) ∂P ∂nnvolume) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, m t = linearInterpolant 0 mTar t) := by
  have hnt : Nontrivial (MultiWienerSpace (Fin 2)) :=
    ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0,
      fun _ _ ↦ ContinuousMap.const unitInterval 1, fun h ↦ by
        have h01 := congrArg (fun ω : MultiWienerSpace (Fin 2) ↦ ω 0 0 0) h; norm_num at h01⟩
  refine ⟨hnt, ?_⟩
  intro P mTar β X J u Veff m
  have hmTar_ne : mTar ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [mTar] at h0
  have hX_eq : X = witnessX mTar := rfl
  have hu_eq' : u = witnessU mTar := by ext s x j; simp [u, witnessU]
  have hJ_grad (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      HasGradientAt (J s) ((2 : ℝ) • x - (2 * s + 1) • mTar) x := by
    have hsq : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
      have h1 := hasGradientAt_guidedQuadPotential 2 0 x
      simp only [sub_zero] at h1
      exact h1.congr_of_eventuallyEq (.of_forall fun z ↦ by simp [guidedQuadPotential_apply])
    have hin : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪mTar, z⟫_ℝ) mTar x :=
      hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ mTar).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt] at hsq hin ⊢
    exact ((hsq.fun_sub (hin.const_mul (2 * s + 1))).add_const
      (-3 * s - (1 / 4 : ℝ) * Real.exp (-4 * s) + (s ^ 2 + s / 2) * ‖mTar‖ ^ 2)).congr_fderiv
      (by simp only [map_sub, map_smul]) |>.congr_of_eventuallyEq (.of_forall fun z ↦ by
        dsimp only [J]; ring)
  have hu_eq (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : u s x = -∇ (J s) x := by
    rw [(hJ_grad s x).gradient]; ext i; simp [u]; ring
  have hJ_lap (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Δ (J s) x = 4 := by
    rw [← pointwiseDiv_gradient, show ∇ (J s) = fun z ↦
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z + (-(2 * s + 1) • mTar) from
      funext fun z ↦ by ext i; rw [(hJ_grad s z).gradient]; simp [sub_eq_add_neg]; ring,
      pointwiseDiv_affine_toEuclideanLin]; norm_num [Matrix.trace]
  have hJ_dt (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      deriv (fun r ↦ J r x) s = -2 * ⟪mTar, x⟫_ℝ - 3 + Real.exp (-4 * s) +
        (2 * s + 1 / 2) * ‖mTar‖ ^ 2 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(2 * r + 1) * ⟪mTar, x⟫_ℝ) (-2 * ⟪mTar, x⟫_ℝ) s := by
      simpa using (((hasDerivAt_id s).const_mul 2).add_const 1).neg.mul_const ⟪mTar, x⟫_ℝ
    have h2 : HasDerivAt (fun r : ℝ ↦ -3 * r) (-3) s := by
      simpa using (hasDerivAt_id s).const_mul (-3)
    have h3 : HasDerivAt (fun r : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-4 * r)) (Real.exp (-4 * s)) s :=
      ((((hasDerivAt_id s).const_mul (-4)).exp).const_mul (-(1 / 4 : ℝ))).congr_deriv
        (by simp only [id_eq]; ring)
    have h4 : HasDerivAt (fun r : ℝ ↦ (r ^ 2 + r / 2) * ‖mTar‖ ^ 2)
        ((2 * s + 1 / 2) * ‖mTar‖ ^ 2) s := by
      simpa using ((hasDerivAt_pow 2 s).fun_add ((hasDerivAt_id s).div_const 2)).mul_const
        (‖mTar‖ ^ 2)
    have htot := (((h1.const_add (‖x‖ ^ 2)).add h2).add h3).add h4
    refine (htot.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).deriv.trans (by ring)
    dsimp only [J]; simp only [Pi.add_apply]; ring
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := by rw [hX_eq]; exact witnessX_continuous mTar
  have hX_ito : ∀ i : Fin 2, IsMultiItoProcess (multiWienerFiltration (Fin 2))
      (multiWienerCoord (κ := Fin 2)) P (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun _ ↦ 0) (fun s ω ↦ u (s : ℝ) (X s ω) i)
      (fun k _ _ ↦ if k = i then 1 else 0) := fun i ↦ by
    rw [hX_eq, hu_eq']; exact witnessX_isMultiItoProcess mTar i
  have hm_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, m s = ∫ ω, X (Real.toNNReal s) ω ∂P := fun s hs ↦ by
    rw [hX_eq, witness_mean_eq mTar, Real.coe_toNNReal s hs.1]
  have hVeff_eq (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      Veff s x = 2 * ‖x - (Real.toNNReal s : ℝ) • mTar‖ ^ 2 +
        (1 - Real.exp (-4 * (Real.toNNReal s : ℝ))) := by
    dsimp only [Veff, β]; rw [hX_eq]; exact witness_Veff_eq mTar s x
  have hVeff_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
      Veff s x = 2 * ‖x - s • mTar‖ ^ 2 + (1 - Real.exp (-4 * s)) := by
    rw [hVeff_eq s x, Real.coe_toNNReal s hs.1]
  have hVeff_meas : Measurable (Function.uncurry Veff) := by
    rw [show Function.uncurry Veff = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        2 * ‖p.2 - (Real.toNNReal p.1 : ℝ) • mTar‖ ^ 2 +
          (1 - Real.exp (-4 * (Real.toNNReal p.1 : ℝ))) from funext fun p ↦ hVeff_eq p.1 p.2]
    have hr : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (Real.toNNReal p.1 : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_fst)
    exact ((continuous_const.mul ((continuous_snd.sub (hr.smul continuous_const)).norm.pow 2)).add
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul hr)))).measurable
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let pᵢ (j : Fin 2) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j.succ
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ J (y 0) (WithLp.toLp 2 (Fin.tail y))
  have hΦ_2 : ContDiff ℝ 2 Φ := by
    rw [show Φ = fun y : EuclideanSpace ℝ (Fin 3) ↦ ((pᵢ 0 y) ^ 2 + (pᵢ 1 y) ^ 2) -
          (2 * p₀ y + 1) * (pᵢ 0 y * mTar 0 + pᵢ 1 y * mTar 1) - 3 * p₀ y -
          (1 / 4 : ℝ) * Real.exp (-4 * p₀ y) + ((p₀ y) ^ 2 + p₀ y / 2) * ‖mTar‖ ^ 2 from
      funext fun y ↦ by
        have htail (j : Fin 2) : Fin.tail y.ofLp j = y.ofLp j.succ := rfl
        have hp0 : p₀ y = y 0 := rfl; have hpi (j : Fin 2) : pᵢ j y = y j.succ := rfl
        simp only [Φ, J, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, htail, hp0, hpi]]
    exact (((((pᵢ 0).contDiff.pow 2).add ((pᵢ 1).contDiff.pow 2)).sub
      (((contDiff_const.mul p₀.contDiff).add contDiff_const).mul
        (((pᵢ 0).contDiff.mul contDiff_const).add ((pᵢ 1).contDiff.mul contDiff_const)))).sub
      (contDiff_const.mul p₀.contDiff)).sub
      (contDiff_const.mul ((contDiff_const.mul p₀.contDiff).exp)) |>.add
      (((p₀.contDiff.pow 2).add (p₀.contDiff.div_const 2)).mul contDiff_const)
  have hHJB_Icc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, IsMFHJBSolutionAt Veff 0 J s x := by
    intro s hs x
    rw [isMFHJBSolutionAt_iff, hJ_dt, hJ_lap, (hJ_grad s x).gradient, hVeff_Icc hs x]
    have hn1 : ‖(2 : ℝ) • x - (2 * s + 1) • mTar‖ ^ 2 =
        4 * ‖x‖ ^ 2 - 4 * (2 * s + 1) * ⟪mTar, x⟫_ℝ + (2 * s + 1) ^ 2 * ‖mTar‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith [hs.1]),
        inner_smul_left, inner_smul_right, real_inner_comm mTar x, starRingEnd_apply, star_trivial]
      ring
    have hn2 : ‖x - s • mTar‖ ^ 2 = ‖x‖ ^ 2 - 2 * s * ⟪mTar, x⟫_ℝ + s ^ 2 * ‖mTar‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
        inner_smul_right, real_inner_comm mTar x]; ring
    rw [hn1, hn2]; simp only [Pi.zero_apply, inner_zero_left, add_zero]; ring
  let C : ℝ := 10 + 5 * ‖mTar‖ + 5 * ‖mTar‖ ^ 2
  have hC : 0 ≤ C := by positivity
  have hu_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
      ‖u s x‖ ≤ C * (1 + ‖x‖) := by
    have h1 : ‖u s x‖ ≤ 2 * ‖x‖ + (2 * s + 1) * ‖mTar‖ := by
      calc ‖u s x‖ = ‖(-2 : ℝ) • x + (2 * s + 1) • mTar‖ := by rw [hu_eq']; rfl
        _ ≤ ‖(-2 : ℝ) • x‖ + ‖(2 * s + 1) • mTar‖ := norm_add_le _ _
        _ = 2 * ‖x‖ + (2 * s + 1) * ‖mTar‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg (by linarith [hs.1])]
    have h2 : (2 * s + 1) * ‖mTar‖ ≤ 3 * ‖mTar‖ * (1 + ‖x‖) :=
      (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (norm_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))
    have hC1 : 2 + 3 * ‖mTar‖ ≤ C := by dsimp [C]; nlinarith [norm_nonneg mTar, sq_nonneg ‖mTar‖]
    exact (by linarith : ‖u s x‖ ≤ (2 + 3 * ‖mTar‖) * (1 + ‖x‖)).trans
      (mul_le_mul_of_nonneg_right hC1 (by positivity))
  have hgrowth_verif : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖(0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) s x‖ ≤ K * (1 + ‖x‖) ∧
        ‖u s x‖ ≤ K * (1 + ‖x‖) ∧
        |J s x| ≤ K * (1 + ‖x‖ ^ 2) ∧ |deriv (fun r ↦ J r x) s| ≤ K * (1 + ‖x‖ ^ 2) ∧
        ‖∇ (J s) x‖ ≤ K * (1 + ‖x‖) ∧ |Δ (J s) x| ≤ K * (1 + ‖x‖ ^ 2) ∧
        |Veff s x| ≤ K * (1 + ‖x‖ ^ 2) := by
    refine ⟨C, hC, fun s hs x ↦ ?_⟩
    have hexp_le : Real.exp (-4 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hexp_pos : 0 < Real.exp (-4 * s) := Real.exp_pos _
    have h1x : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hin_le : |⟪mTar, x⟫_ℝ| ≤ ‖mTar‖ * (1 + ‖x‖ ^ 2) :=
      (abs_real_inner_le_norm mTar x).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]) (norm_nonneg mTar))
    refine ⟨by simp only [Pi.zero_apply, norm_zero]; positivity, hu_le hs x, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [J]
      have habs : |‖x‖ ^ 2 - (2 * s + 1) * ⟪mTar, x⟫_ℝ - 3 * s -
          (1 / 4 : ℝ) * Real.exp (-4 * s) + (s ^ 2 + s / 2) * ‖mTar‖ ^ 2| ≤
          ‖x‖ ^ 2 + (2 * s + 1) * |⟪mTar, x⟫_ℝ| + 3 * s + (1 / 4 : ℝ) * Real.exp (-4 * s) +
            (s ^ 2 + s / 2) * ‖mTar‖ ^ 2 := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          (abs_of_nonneg (sq_nonneg ‖x‖)).le (by
            rw [abs_mul, abs_of_nonneg (by linarith [hs.1])])))
          (abs_of_nonneg (by linarith [hs.1])).le))
          (abs_of_nonneg (by positivity)).le))
        (abs_of_nonneg (mul_nonneg (by nlinarith [hs.1]) (sq_nonneg _))).le)
      have ht1 : (2 * s + 1) * |⟪mTar, x⟫_ℝ| ≤ 3 * (‖mTar‖ * (1 + ‖x‖ ^ 2)) :=
        mul_le_mul (by linarith [hs.2]) hin_le (abs_nonneg _) (by positivity)
      have ht2 : (s ^ 2 + s / 2) * ‖mTar‖ ^ 2 ≤ 2 * ‖mTar‖ ^ 2 * (1 + ‖x‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right (by nlinarith [hs.1, hs.2]) (sq_nonneg _)).trans
          (le_mul_of_one_le_right (by positivity) h1x)
      have ht3 : ‖x‖ ^ 2 + (2 * s + 1) * |⟪mTar, x⟫_ℝ| + 3 * s +
          (1 / 4 : ℝ) * Real.exp (-4 * s) + (s ^ 2 + s / 2) * ‖mTar‖ ^ 2 ≤
          (5 + 3 * ‖mTar‖ + 2 * ‖mTar‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
        linarith [hs.2, hexp_le, sq_nonneg ‖x‖]
      exact (habs.trans ht3).trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith [norm_nonneg mTar, sq_nonneg ‖mTar‖]) (by positivity))
    · rw [hJ_dt]
      have habs : |-2 * ⟪mTar, x⟫_ℝ - 3 + Real.exp (-4 * s) + (2 * s + 1 / 2) * ‖mTar‖ ^ 2| ≤
          2 * |⟪mTar, x⟫_ℝ| + 3 + Real.exp (-4 * s) + (2 * s + 1 / 2) * ‖mTar‖ ^ 2 :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (by rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num])
            (by norm_num))) (abs_of_pos hexp_pos).le))
          (abs_of_nonneg (mul_nonneg (by linarith [hs.1]) (sq_nonneg _))).le)
      have ht2 : (2 * s + 1 / 2) * ‖mTar‖ ^ 2 ≤ 3 * ‖mTar‖ ^ 2 * (1 + ‖x‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (sq_nonneg _)).trans
          (le_mul_of_one_le_right (by positivity) h1x)
      have ht3 : 2 * |⟪mTar, x⟫_ℝ| + 3 + Real.exp (-4 * s) + (2 * s + 1 / 2) * ‖mTar‖ ^ 2 ≤
          (4 + 2 * ‖mTar‖ + 3 * ‖mTar‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
        linarith [hexp_le, sq_nonneg ‖x‖]
      exact (habs.trans ht3).trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith [norm_nonneg mTar, sq_nonneg ‖mTar‖]) (by positivity))
    · rw [show ∇ (J s) x = -u s x by rw [hu_eq, neg_neg], norm_neg]; exact hu_le hs x
    · rw [hJ_lap, abs_of_nonneg (by norm_num)]
      have h4C : (4 : ℝ) ≤ C := by dsimp [C]; linarith [norm_nonneg mTar, sq_nonneg ‖mTar‖]
      exact h4C.trans (le_mul_of_one_le_right hC h1x)
    · rw [hVeff_Icc hs x]
      have h1 : ‖x - s • mTar‖ ≤ ‖x‖ + s * ‖mTar‖ := (norm_sub_le x _).trans
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1])
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have hsq : ‖x - s • mTar‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖mTar‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x‖ - s * ‖mTar‖), sq_nonneg ‖mTar‖]
      rw [abs_of_nonneg (by linarith [sq_nonneg ‖x - s • mTar‖, hexp_le])]
      have hm2 : ‖mTar‖ ^ 2 ≤ ‖mTar‖ ^ 2 * (1 + ‖x‖ ^ 2) :=
        le_mul_of_one_le_right (sq_nonneg _) h1x
      exact (show 2 * ‖x - s • mTar‖ ^ 2 + (1 - Real.exp (-4 * s)) ≤
          (4 + 4 * ‖mTar‖ ^ 2) * (1 + ‖x‖ ^ 2) by linarith [hexp_pos, sq_nonneg ‖x‖]).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [norm_nonneg mTar, sq_nonneg ‖mTar‖])
          (by positivity))
  have hu_meas : Measurable (Function.uncurry u) := by
    rw [hu_eq']
    have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ witnessU mTar p.1 p.2) := by
      dsimp only [witnessU]; fun_prop
    exact hc.measurable
  have hverif := (hjb_costToGo_verification (t₀ := 0) (t₁ := 1) le_rfl zero_le_one
    Veff 0 u J X (fun _ ↦ 0) hΦ_2 measurable_zero hu_meas hVeff_meas hHJB_Icc hX_cont
    (fun i ↦ by simpa using hX_ito i) hgrowth_verif).2 (fun s _ x ↦ hu_eq s x)
  simp only [Real.toNNReal_zero, Real.toNNReal_one] at hverif
  have hJ_uncurry_c3 : ContDiff ℝ 3 (Function.uncurry J) := by
    rw [show Function.uncurry J = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ⟪p.2, p.2⟫_ℝ - (2 * p.1 + 1) * ⟪mTar, p.2⟫_ℝ - 3 * p.1 -
          (1 / 4 : ℝ) * Real.exp (-4 * p.1) + (p.1 ^ 2 + p.1 / 2) * ‖mTar‖ ^ 2 from
      funext fun p ↦ by simp only [Function.uncurry, J, real_inner_self_eq_norm_sq]]
    exact (((((contDiff_snd.inner ℝ contDiff_snd).sub (((contDiff_const.mul contDiff_fst).add
      contDiff_const).mul (contDiff_const.inner ℝ contDiff_snd))).sub
      (contDiff_const.mul contDiff_fst)).sub
      (contDiff_const.mul ((contDiff_const.mul contDiff_fst).exp))).add
      (((contDiff_fst.pow 2).add (contDiff_fst.div_const 2)).mul contDiff_const))
  have hJ_tx : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (s, x) :=
    fun _ _ _ ↦ (hJ_uncurry_c3.of_le (by norm_num)).contDiffAt
  have hJ_x3 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ContDiffAt ℝ 3 (J s) x := fun s _ _ ↦
    (hJ_uncurry_c3.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hu_c2 : ∀ i : Fin 2, ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ u (y 0) (WithLp.toLp 2 (Fin.tail y)) i) := fun i ↦ by
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ u (y 0) (WithLp.toLp 2 (Fin.tail y)) i) =
        fun y : EuclideanSpace ℝ (Fin 3) ↦ -2 * pᵢ i y + (2 * p₀ y + 1) * mTar i from
      funext fun y ↦ by
        have hp0 : p₀ y = y 0 := rfl; have hpi : pᵢ i y = (WithLp.toLp 2 (Fin.tail y)) i := rfl
        rw [hp0, hpi]; simp [u]]
    exact (contDiff_const.mul (pᵢ i).contDiff).add
      (((contDiff_const.mul p₀.contDiff).add contDiff_const).mul contDiff_const)
  have hu_dt (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      deriv (fun r ↦ u r x i) s = 2 * mTar i := by
    have hd : HasDerivAt (fun r : ℝ ↦ -2 * x i + (2 * r + 1) * mTar i) (2 * mTar i) s := by
      simpa using ((((hasDerivAt_id s).const_mul 2).add_const 1).mul_const (mTar i)).const_add
        (-2 * x i)
    exact (hd.congr_of_eventuallyEq (.of_forall fun r ↦ by simp [u])).deriv
  have hu_grad (s : ℝ) (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ u s w i)
        ((-2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ i) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (((hasGradientAt_coord_e2 i z).hasFDerivAt.const_mul (-2 : ℝ)).add_const
      ((2 * s + 1) * mTar i)).congr_of_eventuallyEq (.of_forall fun w ↦ by simp [u])
  have hgrowth_ito : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ x : EuclideanSpace ℝ (Fin 2), ‖u s x‖ ≤ K * (1 + ‖x‖) ∧ |β s| ≤ K ∧
        ∀ i : Fin 2, |deriv (fun r ↦ u r x i) s| ≤ K * (1 + ‖x‖ ^ 2) ∧
          ‖∇ (fun z ↦ u s z i) x‖ ≤ K * (1 + ‖x‖) ∧
          |Δ (fun z ↦ u s z i) x| ≤ K * (1 + ‖x‖ ^ 2) := by
    refine ⟨C, hC, fun s hs x ↦ ⟨hu_le hs x,
      by dsimp [β, C]; norm_num; linarith [norm_nonneg mTar, sq_nonneg ‖mTar‖], fun i ↦ ?_⟩⟩
    have hu_lap : Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ u s z i) x = 0 := by
      rw [← pointwiseDiv_gradient]
      have hg : ∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ u s z i) = fun z ↦
          (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z +
            ((-2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ i) := by
        ext z j; rw [(hu_grad s i z).gradient]; simp
      rw [hg, pointwiseDiv_affine_toEuclideanLin]; simp
    have h1x : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    refine ⟨?_, ?_, by rw [hu_lap, abs_zero]; positivity⟩
    · rw [hu_dt, abs_mul, abs_of_nonneg (by norm_num)]
      have hmi : 2 * |mTar i| ≤ C := by
        have h1 : |mTar i| ≤ ‖mTar‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le mTar i
        dsimp [C]; linarith [norm_nonneg mTar, sq_nonneg ‖mTar‖]
      exact hmi.trans (le_mul_of_one_le_right hC h1x)
    · rw [(hu_grad s i x).gradient, norm_smul, Real.norm_eq_abs,
        (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one,
        show |(-2 : ℝ)| = 2 by norm_num]
      exact (show (2 : ℝ) ≤ C by dsimp [C]; linarith [norm_nonneg mTar, sq_nonneg ‖mTar‖]).trans
        (le_mul_of_one_le_right hC (le_add_of_nonneg_right (norm_nonneg _)))
  have hlin := thm_linear_guidance_ito β X (fun _ ↦ 0) J u m 0 mTar hu_eq
    (continuous_id.smul continuous_const).continuousOn hm_eq
    (by simp [m]) (by simp [m]) hX_cont hX_ito
    (fun s hs x ↦ hHJB_Icc s (Set.Ioo_subset_Icc_self hs) x) hu_c2 hJ_tx hJ_x3 hgrowth_ito
  exact ⟨hmTar_ne, hu_eq, hm_eq, hverif, hlin⟩

end NonvacuousWitness

end Papers.arxiv_2605_00007
