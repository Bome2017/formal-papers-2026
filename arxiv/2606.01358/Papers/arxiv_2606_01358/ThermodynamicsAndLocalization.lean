module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.KineticWaveProperties

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rayleigh–Jeans Thermodynamics and Small-Ball Localized Stationary Solutions

Formalizes the thermodynamic identities and localized stationary solutions of Section 6 of
Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review
on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean axioms:

* Rayleigh–Jeans entropy `rjEntropy`, Euler identity `rj_euler_identity`, joint Fréchet derivative
  `hasFDerivAt_rjEntropy`, partial derivatives `hasDerivAt_rjEntropy_beta` and
  `hasDerivAt_rjEntropy_gamma`, and thermodynamic relations
  `\eqref{SEMbetagamma}`–`\eqref{pouledeau2}` (`rj_param_partial_identities`,
  `rj_thermodynamic_relations`).
* Near-diagonal quadruples `nearDiagonalQuadruples`, `nearDiagonalNeighborhood`, disjointness
  from $\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega)$
  (`nearDiagonalQuadruples_disjoint_effectiveCubicResonantSet`), and small-ball localized
  stationary solutions (`exists_ball_fputCollisionOp_eq_zero`).
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric PhononBoltzmann

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local instance instFactTwoPiPosThermLoc : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Thermodynamics of Rayleigh–Jeans States and Localized Stationary Solutions -/

section ThermodynamicsAndLocalization

/-- Entropy functional of a Rayleigh–Jeans state $S(\beta, \gamma) =
\int_{\mathbb{T}} \log \mathfrak{f}_{\beta,\gamma}(\xi)\,\mathrm{d}\xi$. -/
def rjEntropy (ω : AddCircle (2 * Real.pi) → ℝ) (β γ : ℝ) : ℝ :=
  ∫ ξ, Real.log (rayleighJeans ω β γ ξ) ∂brillouinMeasure
theorem rjEntropy_def (ω : AddCircle (2 * Real.pi) → ℝ) (β γ : ℝ) :
    rjEntropy ω β γ = ∫ ξ, Real.log (rayleighJeans ω β γ ξ) ∂brillouinMeasure := by rfl

/-- Euler identity $\beta \mathcal{E}(\beta,\gamma) + \gamma \mathcal{M}(\beta,\gamma) = 2\pi$
for any strictly positive continuous Rayleigh–Jeans state. -/
theorem rj_euler_identity {ω : AddCircle (2 * Real.pi) → ℝ} {β γ : ℝ} (hω : Continuous ω)
    (hpos : ∀ ξ, 0 < β * ω ξ + γ) :
    β * phononEnergy ω (rayleighJeans ω β γ) + γ * phononMass (rayleighJeans ω β γ) =
      2 * Real.pi := by
  have hrj_c : Continuous (rayleighJeans ω β γ) := by
    rw [show rayleighJeans ω β γ = fun ξ ↦ (β * ω ξ + γ)⁻¹ from funext (rayleighJeans_def ω β γ)]
    exact ((continuous_const.mul hω).add continuous_const).inv₀ fun ξ ↦ (hpos ξ).ne'
  have hint_m : Integrable (rayleighJeans ω β γ) brillouinMeasure :=
    hrj_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_e : Integrable (fun ξ ↦ ω ξ * rayleighJeans ω β γ ξ) brillouinMeasure :=
    (hω.mul hrj_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : (fun ξ ↦ β * (ω ξ * rayleighJeans ω β γ ξ) + γ * rayleighJeans ω β γ ξ) =
      fun _ ↦ (1 : ℝ) := funext fun ξ ↦ by
    rw [rayleighJeans_def]; have := (hpos ξ).ne'; field_simp
  rw [phononEnergy_def, phononMass_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_e.const_mul β) (hint_m.const_mul γ), h1, integral_const, Measure.real,
    brillouinMeasure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, mul_one]

/-- Joint Fréchet derivative of $(\beta, \gamma) \mapsto S(\beta, \gamma)$. -/
theorem hasFDerivAt_rjEntropy {ω : AddCircle (2 * Real.pi) → ℝ} {β γ : ℝ} (hω : Continuous ω)
    (hpos : ∀ ξ, 0 < β * ω ξ + γ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ rjEntropy ω p.1 p.2)
      ((-phononEnergy ω (rayleighJeans ω β γ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-phononMass (rayleighJeans ω β γ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (β, γ) := by
  have hc_bg : Continuous fun ξ ↦ β * ω ξ + γ := (continuous_const.mul hω).add continuous_const
  obtain ⟨ξ_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc_bg.continuousOn
  set m : ℝ := β * ω ξ_min + γ
  have hm : 0 < m := hpos ξ_min
  obtain ⟨Mω, hMω⟩ := isCompact_univ.exists_bound_of_continuousOn hω.continuousOn
  set Cω : ℝ := max Mω 0 + 1
  have hCω : ∀ ξ, |ω ξ| ≤ Cω := fun ξ ↦ by
    have hb : |ω ξ| ≤ Mω := by rw [← Real.norm_eq_abs]; exact hMω ξ trivial
    linarith [le_max_left Mω 0]
  set r : ℝ := m / (4 * Cω)
  have hr : 0 < r := div_pos hm (by positivity)
  have hlow : ∀ p ∈ ball (β, γ) r, ∀ ξ, m / 2 ≤ p.1 * ω ξ + p.2 := fun p hp ξ ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
    have hmin_ξ : m ≤ β * ω ξ + γ := hmin trivial
    have hdiff : |(p.1 - β) * ω ξ + (p.2 - γ)| ≤ r * Cω + r := by
      have h1 : |(p.1 - β) * ω ξ| ≤ r * Cω := by
        rw [abs_mul]; exact mul_le_mul hp.1.le (hCω ξ) (abs_nonneg _) hr.le
      linarith [abs_add_le ((p.1 - β) * ω ξ) (p.2 - γ), hp.2]
    have hrC : r * Cω + r ≤ m / 2 := by
      have h1 : r * Cω = m / 4 := by dsimp [r]; field_simp [show Cω ≠ 0 by positivity]
      have h2 : r ≤ m / 4 := by
        dsimp [r]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 ≤ Cω := by dsimp [Cω]; linarith [le_max_right Mω 0]
        nlinarith
      linarith
    linarith [(abs_le.mp (hdiff.trans hrC)).1]
  let F : ℝ × ℝ → T → ℝ := fun p ξ ↦ Real.log (rayleighJeans ω p.1 p.2 ξ)
  let F' : ℝ × ℝ → T → (ℝ × ℝ →L[ℝ] ℝ) := fun p ξ ↦
    (-(ω ξ * rayleighJeans ω p.1 p.2 ξ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-rayleighJeans ω p.1 p.2 ξ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF_diff : ∀ ξ, ∀ p ∈ ball (β, γ) r, HasFDerivAt (F · ξ) (F' p ξ) p := fun ξ p hp ↦ by
    have hp_pos : 0 < p.1 * ω ξ + p.2 := lt_of_lt_of_le (half_pos hm) (hlow p hp ξ)
    have hlin : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * ω ξ + q.2)
        (ω ξ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst.mul_const (ω ξ)).add hasFDerivAt_snd |>.congr_fderiv (by ext <;> simp)
    have hlog := (hlin.log hp_pos.ne').neg
    refine (hlog.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [isOpen_ball.mem_nhds hp] with q _
      dsimp only [F, Pi.neg_apply]; rw [rayleighJeans_def, Real.log_inv]
    · ext
      · simp [F', rayleighJeans_def]; ring
      · simp [F', rayleighJeans_def]
  have hF_cont : ∀ p ∈ ball (β, γ) r, Continuous (F p) := fun p hp ↦ by
    have hc : Continuous fun ξ ↦ (p.1 * ω ξ + p.2)⁻¹ :=
      ((continuous_const.mul hω).add continuous_const).inv₀ fun ξ ↦
        (lt_of_lt_of_le (half_pos hm) (hlow p hp ξ)).ne'
    have hne : ∀ ξ, (p.1 * ω ξ + p.2)⁻¹ ≠ 0 := fun ξ ↦
      inv_ne_zero (lt_of_lt_of_le (half_pos hm) (hlow p hp ξ)).ne'
    have hlog_c := Real.continuousOn_log.comp_continuous hc hne
    exact hlog_c.congr fun ξ ↦ by dsimp [F, Function.comp]; rw [rayleighJeans_def]
  have hF'_cont : Continuous (F' (β, γ)) := by
    have hc : Continuous (rayleighJeans ω β γ) := by
      rw [show rayleighJeans ω β γ = fun ξ ↦ (β * ω ξ + γ)⁻¹ from funext (rayleighJeans_def ω β γ)]
      exact ((continuous_const.mul hω).add continuous_const).inv₀ fun ξ ↦ (hpos ξ).ne'
    exact ((hω.mul hc).neg.smul continuous_const).add (hc.neg.smul continuous_const)
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := brillouinMeasure)
    (F := F) (F' := F') (s := ball (β, γ) r) (bound := fun _ ↦ (Cω + 1) * (2 / m))
    (ball_mem_nhds (β, γ) hr)
    (by filter_upwards [ball_mem_nhds (β, γ) hr] with p hp
        exact (hF_cont p hp).aestronglyMeasurable)
    ((hF_cont (β, γ) (mem_ball_self hr)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hF'_cont.aestronglyMeasurable
    (Eventually.of_forall fun ξ p hp ↦ by
      have hp_pos : 0 < p.1 * ω ξ + p.2 := lt_of_lt_of_le (half_pos hm) (hlow p hp ξ)
      have hinv_le : (p.1 * ω ξ + p.2)⁻¹ ≤ 2 / m := by
        rw [inv_le_iff_one_le_mul₀ hp_pos, div_mul_eq_mul_div, one_le_div hm]
        linarith [hlow p hp ξ]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _
      have hv2 : |v.2| ≤ ‖v‖ := le_max_right _ _
      simp only [F', rayleighJeans_def, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
      have h1 : |-(ω ξ * (p.1 * ω ξ + p.2)⁻¹) * v.1| ≤ Cω * (2 / m) * ‖v‖ := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
        exact mul_le_mul (mul_le_mul (hCω ξ) hinv_le (inv_pos.mpr hp_pos).le (by positivity))
          hv1 (abs_nonneg _) (by positivity)
      have h2 : |-(p.1 * ω ξ + p.2)⁻¹ * v.2| ≤ (2 / m) * ‖v‖ := by
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hp_pos)]
        exact mul_le_mul hinv_le hv2 (abs_nonneg _) (by positivity)
      linarith [abs_add_le (-(ω ξ * (p.1 * ω ξ + p.2)⁻¹) * v.1) (-(p.1 * ω ξ + p.2)⁻¹ * v.2)])
    (integrable_const _) (Eventually.of_forall hF_diff)
  have hrj_c : Continuous (rayleighJeans ω β γ) := by
    rw [show rayleighJeans ω β γ = fun ξ ↦ (β * ω ξ + γ)⁻¹ from funext (rayleighJeans_def ω β γ)]
    exact ((continuous_const.mul hω).add continuous_const).inv₀ fun ξ ↦ (hpos ξ).ne'
  have hint_e : Integrable (fun ξ ↦ -(ω ξ * rayleighJeans ω β γ ξ)) brillouinMeasure :=
    (hω.mul hrj_c).neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_m : Integrable (fun ξ ↦ -rayleighJeans ω β γ ξ) brillouinMeasure :=
    hrj_c.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_clm : ∫ ξ, F' (β, γ) ξ ∂brillouinMeasure =
      (-phononEnergy ω (rayleighJeans ω β γ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-phononMass (rayleighJeans ω β γ)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [integral_add (hint_e.smul_const _) (hint_m.smul_const _), integral_smul_const,
      integral_smul_const, integral_neg, integral_neg, phononEnergy_def, phononMass_def]
  exact (hfd.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ (rjEntropy_def ω p.1 p.2).symm)
    ).congr_fderiv hint_clm

/-- Partial derivative $\partial_\beta S(\beta, \gamma) = -\mathcal{E}(\beta, \gamma)$. -/
theorem hasDerivAt_rjEntropy_beta {ω : AddCircle (2 * Real.pi) → ℝ} {β γ : ℝ} (hω : Continuous ω)
    (hpos : ∀ ξ, 0 < β * ω ξ + γ) :
    HasDerivAt (fun b ↦ rjEntropy ω b γ) (-phononEnergy ω (rayleighJeans ω β γ)) β := by
  refine ((hasFDerivAt_rjEntropy hω hpos).comp_hasDerivAt
    (l := fun p : ℝ × ℝ ↦ rjEntropy ω p.1 p.2) β
    ((hasDerivAt_id' β).prodMk (hasDerivAt_const β γ))).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- Partial derivative $\partial_\gamma S(\beta, \gamma) = -\mathcal{M}(\beta, \gamma)$. -/
theorem hasDerivAt_rjEntropy_gamma {ω : AddCircle (2 * Real.pi) → ℝ} {β γ : ℝ}
    (hω : Continuous ω) (hpos : ∀ ξ, 0 < β * ω ξ + γ) :
    HasDerivAt (fun g ↦ rjEntropy ω β g) (-phononMass (rayleighJeans ω β γ)) γ := by
  refine ((hasFDerivAt_rjEntropy hω hpos).comp_hasDerivAt
    (l := fun p : ℝ × ℝ ↦ rjEntropy ω p.1 p.2) γ
    ((hasDerivAt_const γ β).prodMk (hasDerivAt_id' γ))).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- Differentiated Euler identities along any differentiable moment-to-parameter map
$(E, M) \mapsto (\beta(E, M), \gamma(E, M))$. -/
theorem rj_param_partial_identities {β γ : ℝ → ℝ → ℝ} {E M βE βM γE γM : ℝ}
    (hEuler : ∀ᶠ p : ℝ × ℝ in 𝓝 (E, M), β p.1 p.2 * p.1 + γ p.1 p.2 * p.2 = 2 * Real.pi)
    (hβE : HasDerivAt (fun e ↦ β e M) βE E) (hγE : HasDerivAt (fun e ↦ γ e M) γE E)
    (hβM : HasDerivAt (fun m ↦ β E m) βM M) (hγM : HasDerivAt (fun m ↦ γ E m) γM M) :
    βE * E + β E M + γE * M = 0 ∧ βM * E + γM * M + γ E M = 0 := by
  have hE_ev : ∀ᶠ e in 𝓝 E, β e M * e + γ e M * M = 2 * Real.pi :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hEuler
  have hM_ev : ∀ᶠ m in 𝓝 M, β E m * E + γ E m * m = 2 * Real.pi :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hEuler
  have hdE := ((hβE.mul (hasDerivAt_id E)).add (hγE.mul_const M)).unique
    ((hasDerivAt_const E (2 * Real.pi)).congr_of_eventuallyEq hE_ev)
  have hdM := ((hβM.mul_const E).add (hγM.mul (hasDerivAt_id M))).unique
    ((hasDerivAt_const M (2 * Real.pi)).congr_of_eventuallyEq hM_ev)
  dsimp only [id] at hdE hdM; exact ⟨by linarith, by linarith⟩

/-- Thermodynamic partial derivative relations $\partial_{\mathcal{E}} S = \beta$ and
$\partial_{\mathcal{M}} S = \gamma$. -/
theorem rj_thermodynamic_relations {ω : AddCircle (2 * Real.pi) → ℝ} (hω : Continuous ω)
    {β γ : ℝ → ℝ → ℝ} {E M βE βM γE γM : ℝ}
    (hpos : ∀ ξ, 0 < β E M * ω ξ + γ E M)
    (hE_eq : phononEnergy ω (rayleighJeans ω (β E M) (γ E M)) = E)
    (hM_eq : phononMass (rayleighJeans ω (β E M) (γ E M)) = M)
    (hEuler : ∀ᶠ p : ℝ × ℝ in 𝓝 (E, M), β p.1 p.2 * p.1 + γ p.1 p.2 * p.2 = 2 * Real.pi)
    (hβE : HasDerivAt (fun e ↦ β e M) βE E) (hγE : HasDerivAt (fun e ↦ γ e M) γE E)
    (hβM : HasDerivAt (fun m ↦ β E m) βM M) (hγM : HasDerivAt (fun m ↦ γ E m) γM M) :
    HasDerivAt (fun e ↦ rjEntropy ω (β e M) (γ e M)) (β E M) E ∧
      HasDerivAt (fun m ↦ rjEntropy ω (β E m) (γ E m)) (γ E M) M := by
  obtain ⟨hpE, hpM⟩ := rj_param_partial_identities hEuler hβE hγE hβM hγM
  have hS := hasFDerivAt_rjEntropy hω hpos
  refine ⟨(hS.comp_hasDerivAt (l := fun p : ℝ × ℝ ↦ rjEntropy ω p.1 p.2)
      E (hβE.prodMk hγE)).congr_deriv ?_,
    (hS.comp_hasDerivAt (l := fun p : ℝ × ℝ ↦ rjEntropy ω p.1 p.2)
      M (hβM.prodMk hγM)).congr_deriv ?_⟩
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, hE_eq, hM_eq]
    linarith
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, hE_eq, hM_eq]
    linarith

/-- Near-diagonal quadruple set $S_a$ of quadruples with at least three entries equal to $a$. -/
def nearDiagonalQuadruples (a : AddCircle (2 * Real.pi)) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {q | (q.2.1 = a ∧ q.2.2.1 = a ∧ q.2.2.2 = a) ∨ (q.1 = a ∧ q.2.2.1 = a ∧ q.2.2.2 = a) ∨
    (q.1 = a ∧ q.2.1 = a ∧ q.2.2.2 = a) ∨ (q.1 = a ∧ q.2.1 = a ∧ q.2.2.1 = a)}
theorem nearDiagonalQuadruples_def (a : AddCircle (2 * Real.pi)) :
    nearDiagonalQuadruples a =
      {q | (q.2.1 = a ∧ q.2.2.1 = a ∧ q.2.2.2 = a) ∨ (q.1 = a ∧ q.2.2.1 = a ∧ q.2.2.2 = a) ∨
        (q.1 = a ∧ q.2.1 = a ∧ q.2.2.2 = a) ∨ (q.1 = a ∧ q.2.1 = a ∧ q.2.2.1 = a)} := by rfl

/-- $r$-neighborhood $S_{a,r}$ of quadruples with at least three entries in `Metric.ball a r`. -/
def nearDiagonalNeighborhood (a : AddCircle (2 * Real.pi)) (r : ℝ) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {q | (q.2.1 ∈ ball a r ∧ q.2.2.1 ∈ ball a r ∧ q.2.2.2 ∈ ball a r) ∨
    (q.1 ∈ ball a r ∧ q.2.2.1 ∈ ball a r ∧ q.2.2.2 ∈ ball a r) ∨
    (q.1 ∈ ball a r ∧ q.2.1 ∈ ball a r ∧ q.2.2.2 ∈ ball a r) ∨
    (q.1 ∈ ball a r ∧ q.2.1 ∈ ball a r ∧ q.2.2.1 ∈ ball a r)}
theorem nearDiagonalNeighborhood_def (a : AddCircle (2 * Real.pi)) (r : ℝ) :
    nearDiagonalNeighborhood a r =
      {q | (q.2.1 ∈ ball a r ∧ q.2.2.1 ∈ ball a r ∧ q.2.2.2 ∈ ball a r) ∨
        (q.1 ∈ ball a r ∧ q.2.2.1 ∈ ball a r ∧ q.2.2.2 ∈ ball a r) ∨
        (q.1 ∈ ball a r ∧ q.2.1 ∈ ball a r ∧ q.2.2.2 ∈ ball a r) ∨
        (q.1 ∈ ball a r ∧ q.2.1 ∈ ball a r ∧ q.2.2.1 ∈ ball a r)} := by rfl

/-- For every $a \in \mathbb{T}$, $S_a \cap \mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega) = \emptyset$.
-/
theorem nearDiagonalQuadruples_disjoint_effectiveCubicResonantSet
    (ω : AddCircle (2 * Real.pi) → ℝ) (a : AddCircle (2 * Real.pi)) :
    Disjoint (nearDiagonalQuadruples a) (effectiveCubicResonantSet ω) := by
  refine Set.disjoint_left.mpr fun ⟨ξ₀, ξ₁, ξ₂, ξ₃⟩ hS heff ↦ ?_
  rw [nearDiagonalQuadruples_def, Set.mem_ofPred] at hS; dsimp only at hS
  rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet] at heff
  rcases heff with ⟨⟨hmom, _⟩, hnt⟩
  simp only [signInt_false, signInt_true, neg_one_smul, one_smul] at hmom
  have hsum : ξ₀ + ξ₁ = ξ₂ + ξ₃ := by rw [hmom]; abel
  rcases hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hnt (Or.inl ⟨(add_right_cancel hsum).symm, rfl⟩)
  · exact hnt (Or.inl ⟨rfl, (add_left_cancel hsum).symm⟩)
  · exact hnt (Or.inl ⟨(add_right_cancel hsum).symm, rfl⟩)
  · exact hnt (Or.inl ⟨rfl, (add_left_cancel hsum).symm⟩)

private lemma continuousAt_fputResonantMap {a : AddCircle (2 * Real.pi)} (ha : a ≠ 0) :
    ContinuousAt (Function.uncurry fputResonantMap) (a, a) := by
  have htp1 : ContinuousAt (fun p : T × T ↦ toIcoTwoPi p.1) (a, a) :=
    (continuousAt_toIcoTwoPi ha).comp continuous_fst.continuousAt
  have htp2 : ContinuousAt (fun p : T × T ↦ toIcoTwoPi p.2) (a, a) :=
    (continuousAt_toIcoTwoPi ha).comp continuous_snd.continuousAt
  have hsub : ContinuousAt (fun p : T × T ↦ toIcoTwoPi p.2 - toIcoTwoPi p.1) (a, a) :=
    htp2.sub htp1
  have hadd : ContinuousAt (fun p : T × T ↦ toIcoTwoPi p.1 + toIcoTwoPi p.2) (a, a) :=
    htp1.add htp2
  have habs4 : ContinuousAt (fun p : T × T ↦ |toIcoTwoPi p.2 - toIcoTwoPi p.1| / 4) (a, a) :=
    (continuous_abs.continuousAt.comp hsub).div_const 4
  have htan : ContinuousAt (fun p : T × T ↦
      Real.tan (|toIcoTwoPi p.2 - toIcoTwoPi p.1| / 4)) (a, a) := by
    simp_rw [Real.tan_eq_sin_div_cos]
    exact (Real.continuous_sin.continuousAt.comp habs4).div
      (Real.continuous_cos.continuousAt.comp habs4) (by simp)
  have hreal : ContinuousAt (fun p : T × T ↦
      fputResonantReal (toIcoTwoPi p.1) (toIcoTwoPi p.2)) (a, a) := by
    rw [show (fun p : T × T ↦ fputResonantReal (toIcoTwoPi p.1) (toIcoTwoPi p.2)) = fun p ↦
        (toIcoTwoPi p.2 - toIcoTwoPi p.1) / 2 + 2 * Real.arcsin
          (Real.tan (|toIcoTwoPi p.2 - toIcoTwoPi p.1| / 4) *
            Real.cos ((toIcoTwoPi p.1 + toIcoTwoPi p.2) / 4)) from
      funext fun p ↦ fputResonantReal_def _ _]
    exact (hsub.div_const 2).add (continuousAt_const.mul
      (Real.continuous_arcsin.continuousAt.comp
        (htan.mul (Real.continuous_cos.continuousAt.comp (hadd.div_const 4)))))
  have hmk : Continuous ((↑) : ℝ → T) := AddCircle.continuous_mk' (2 * Real.pi)
  rw [show Function.uncurry fputResonantMap = ((↑) : ℝ → T) ∘
      fun p : T × T ↦ fputResonantReal (toIcoTwoPi p.1) (toIcoTwoPi p.2) from
    funext fun p ↦ fputResonantMap_def p.1 p.2]
  exact hmk.continuousAt.comp hreal

/-- Small-ball localized stationary solutions: for every $a \in \mathbb{T} \setminus \{0\}$, there
exists $r > 0$ such that $S_{a,r}$ is disjoint from
$\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega_{\mathrm{FPUT}})$ and every function supported in
`Metric.ball a r` annihilates `fputCollisionIntegrand` and `fputCollisionOp` everywhere. -/
theorem exists_ball_fputCollisionOp_eq_zero {a : AddCircle (2 * Real.pi)} (ha : a ≠ 0) :
    ∃ r > 0, Disjoint (nearDiagonalNeighborhood a r) (effectiveCubicResonantSet fputDispersion) ∧
      ∀ f : AddCircle (2 * Real.pi) → ℝ, (∀ ξ, ξ ∉ ball a r → f ξ = 0) →
        (∀ ξ₀ ξ₂, fputCollisionIntegrand f ξ₀ ξ₂ = 0) ∧ fputCollisionOp f = 0 := by
  have hcont_res : ContinuousAt (Function.uncurry fputResonantMap) (a, a) :=
    continuousAt_fputResonantMap ha
  have hval_aa : fputResonantMap a a = 0 := by
    rw [fputResonantMap_def, fputResonantReal_def]; simp
  have hd_pos : 0 < dist a 0 := dist_pos.mpr ha
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_res (dist a 0 / 2) (half_pos hd_pos)
  set r : ℝ := min (δ / 3) (dist a 0 / 6)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hr_δ : 3 * r ≤ δ := by dsimp [r]; linarith [min_le_left (δ / 3) (dist a 0 / 6)]
  have hr_d : 3 * r ≤ dist a 0 / 2 := by
    dsimp [r]; linarith [min_le_right (δ / 3) (dist a 0 / 6)]
  have houtside : ∀ {ξ₀ ξ₂ : T}, ξ₀ ∈ ball a (3 * r) → ξ₂ ∈ ball a (3 * r) →
      fputResonantMap ξ₀ ξ₂ ∉ ball a r ∧ fputFourthFreq ξ₀ ξ₂ ∉ ball a r := by
    intro ξ₀ ξ₂ h0 h2
    have h1_dist : dist (fputResonantMap ξ₀ ξ₂) 0 < dist a 0 / 2 := by
      have hsub := hδ_ball (x := (ξ₀, ξ₂)) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨(Metric.mem_ball.mp h0).trans_le hr_δ, (Metric.mem_ball.mp h2).trans_le hr_δ⟩)
      dsimp only [Function.uncurry_apply_pair] at hsub
      rwa [hval_aa] at hsub
    have h3_dist : dist (fputFourthFreq ξ₀ ξ₂) 0 < dist a 0 / 2 := by
      have hsub := hδ_ball (x := (ξ₂, ξ₀)) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨(Metric.mem_ball.mp h2).trans_le hr_δ, (Metric.mem_ball.mp h0).trans_le hr_δ⟩)
      dsimp only [Function.uncurry_apply_pair] at hsub
      rwa [← fputFourthFreq_eq_swap, hval_aa] at hsub
    refine ⟨fun h1a ↦ ?_, fun h3a ↦ ?_⟩
    · have ht := dist_triangle a (fputResonantMap ξ₀ ξ₂) 0
      rw [dist_comm a (fputResonantMap ξ₀ ξ₂)] at ht
      linarith [Metric.mem_ball.mp h1a]
    · have ht := dist_triangle a (fputFourthFreq ξ₀ ξ₂) 0
      rw [dist_comm a (fputFourthFreq ξ₀ ξ₂)] at ht
      linarith [Metric.mem_ball.mp h3a]
  have hno_three : ∀ ξ₀ ξ₂ : T,
      (ξ₀, fputResonantMap ξ₀ ξ₂, ξ₂, fputFourthFreq ξ₀ ξ₂) ∉
        nearDiagonalNeighborhood a r := by
    intro ξ₀ ξ₂ hmem
    rw [nearDiagonalNeighborhood_def, Set.mem_ofPred] at hmem; dsimp only at hmem
    set ξ₁ := fputResonantMap ξ₀ ξ₂; set ξ₃ := fputFourthFreq ξ₀ ξ₂
    have hdist_eq : dist ξ₀ ξ₂ = dist ξ₃ ξ₁ := by
      have hsub : ξ₀ - ξ₂ = ξ₃ - ξ₁ := by dsimp only [ξ₁, ξ₃]; rw [fputFourthFreq_def]; abel
      rw [dist_eq_norm, dist_eq_norm, hsub]
    rcases hmem with ⟨h1, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h1, h2⟩
    · have h0_3r : ξ₀ ∈ ball a (3 * r) := by
        rw [Metric.mem_ball] at h1 h2 h3 ⊢
        calc dist ξ₀ a ≤ dist ξ₀ ξ₂ + dist ξ₂ a := dist_triangle _ _ _
          _ = dist ξ₃ ξ₁ + dist ξ₂ a := by rw [hdist_eq]
          _ ≤ (dist ξ₃ a + dist a ξ₁) + dist ξ₂ a := by linarith [dist_triangle ξ₃ a ξ₁]
          _ < 3 * r := by rw [dist_comm a ξ₁]; linarith
      exact (houtside h0_3r (ball_subset_ball (by linarith) h2)).1 h1
    · exact (houtside (ball_subset_ball (by linarith) h0)
        (ball_subset_ball (by linarith) h2)).2 h3
    · have h2_3r : ξ₂ ∈ ball a (3 * r) := by
        rw [Metric.mem_ball] at h0 h1 h3 ⊢
        calc dist ξ₂ a ≤ dist ξ₂ ξ₀ + dist ξ₀ a := dist_triangle _ _ _
          _ = dist ξ₃ ξ₁ + dist ξ₀ a := by rw [dist_comm ξ₂ ξ₀, hdist_eq]
          _ ≤ (dist ξ₃ a + dist a ξ₁) + dist ξ₀ a := by linarith [dist_triangle ξ₃ a ξ₁]
          _ < 3 * r := by rw [dist_comm a ξ₁]; linarith
      exact (houtside (ball_subset_ball (by linarith) h0) h2_3r).1 h1
    · exact (houtside (ball_subset_ball (by linarith) h0)
        (ball_subset_ball (by linarith) h2)).1 h1
  refine ⟨r, hr, Set.disjoint_left.mpr fun q hq heff ↦ ?_, fun f hsupp ↦ ?_⟩
  · rw [effectiveCubicResonantSet_fputDispersion_eq] at heff
    rcases heff with ⟨⟨ξ₀, ξ₂⟩, _, rfl⟩; exact hno_three ξ₀ ξ₂ hq
  · have hint0 : ∀ ξ₀ ξ₂, fputCollisionIntegrand f ξ₀ ξ₂ = 0 := fun ξ₀ ξ₂ ↦ by
      have hnot := hno_three ξ₀ ξ₂
      rw [fputCollisionIntegrand_eq_mul_bracket, cubicCollisionBracket_def]
      have hterm : ∀ {u v w : T},
          ¬ (u ∈ ball a r ∧ v ∈ ball a r ∧ w ∈ ball a r) → f u * f v * f w = 0 := fun h ↦ by
        by_contra hne
        exact h ⟨by_contra fun hu ↦ hne (by simp [hsupp _ hu]),
          by_contra fun hv ↦ hne (by simp [hsupp _ hv]),
          by_contra fun hw ↦ hne (by simp [hsupp _ hw])⟩
      rw [nearDiagonalNeighborhood_def, Set.mem_ofPred] at hnot; dsimp only at hnot
      push Not at hnot
      have h1 := hterm fun ⟨ha1, hb1, hc1⟩ ↦ hnot.1 ha1 hb1 hc1
      have h2 := hterm fun ⟨ha1, hb1, hc1⟩ ↦ hnot.2.1 ha1 hb1 hc1
      have h3 := hterm fun ⟨ha1, hb1, hc1⟩ ↦ hnot.2.2.1 ha1 hb1 hc1
      have h4 := hterm fun ⟨ha1, hb1, hc1⟩ ↦ hnot.2.2.2 ha1 hb1 hc1
      rw [h1, h2, h3, h4]; ring
    exact ⟨hint0, funext fun ξ₀ ↦ by simp [fputCollisionOp_def, hint0]⟩

end ThermodynamicsAndLocalization

end Papers.arxiv_2606_01358

end
end
