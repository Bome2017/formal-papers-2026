module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.LinearResponse
public import PaperLib.Probability.MarkovProcess.ErgodicAveraging

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transient Time-Correlation Functions (§6.1)

This module formalizes Section 6.1 (`\label{sec:TTCF}`, lines 1610–1647) of `arXiv:2605.10507`
under standard Lean axioms:

1. Perturbed-generator $L^2(\pi)$ adjoint identities $\mathcal{L}_\eta^\star \mathbf{1} = \eta S$
   for abstract nonequilibrium perturbations and concrete overdamped and underdamped Langevin
   force perturbations.
2. Finite-time $C_0$-semigroup and Markov-process transient time-correlation function (TTCF)
   identities (`ttcf_semigroup_domain_eq`, `ttcf_semigroup_eq`, `ttcf_markovProcess_eq`), cleanly
   distinguishing the bound integration variable $s \in [0, t]$ from the upper limit $t$.
3. Infinite-horizon nonlinear response identities under exponential $L^2(\pi)$ relaxation
   (`ttcf_infinite_horizon_of_exp_decay`, `ttcf_markovProcess_infinite_horizon`), recovery of the
   equilibrium Green–Kubo formula as $\eta \to 0$ via dominated convergence
   (`ttcf_tendsto_greenKubo_of_exp_decay`), and the empirical TTCF estimator `ttcfEstimator` with
   finite-time expectation and fixed-$\eta$ asymptotic unbiasedness as $T \to +\infty$
   (`ttcfEstimator_expectation_eq`, `ttcfEstimator_asymptotically_unbiased`).

## Main declarations

* `Papers.«arxiv-2605.10507».integral_perturbedGenerator_eq`,
  `Papers.«arxiv-2605.10507».integral_overdampedForcePerturbedGenerator_eq`,
  `Papers.«arxiv-2605.10507».integral_underdampedForcePerturbedGenerator_eq`:
  perturbed-generator $L^2(\pi)$ adjoint identities $\mathcal{L}_\eta^\star \mathbf{1} = \eta S$.
* `Papers.«arxiv-2605.10507».semigroup_realOperator_sub_eq_integral_generator`,
  `Papers.«arxiv-2605.10507».ttcf_semigroup_domain_eq`,
  `Papers.«arxiv-2605.10507».ttcf_semigroup_eq`,
  `Papers.«arxiv-2605.10507».ttcf_markovProcess_eq`: finite-time semigroup and Markov-process
  TTCF identities.
* `Papers.«arxiv-2605.10507».ttcf_infinite_horizon_of_exp_decay`,
  `Papers.«arxiv-2605.10507».ttcf_markovProcess_infinite_horizon`,
  `Papers.«arxiv-2605.10507».ttcf_tendsto_greenKubo_of_exp_decay`: infinite-horizon nonlinear
  response and $\eta \to 0$ Green–Kubo limit.
* `Papers.«arxiv-2605.10507».ttcfEstimator`,
  `Papers.«arxiv-2605.10507».ttcfEstimator_expectation_eq`,
  `Papers.«arxiv-2605.10507».ttcfEstimator_asymptotically_unbiased`: empirical TTCF estimator
  and asymptotic unbiasedness for fixed $\eta \ne 0$.

## Source correspondence

* `noneq_review.tex` §6.1 (`\label{sec:TTCF}`, L1610–1647, including
  `\label{eq:noneq_dynamics_started_eq}`, `\label{eq:nl_response}`, `\label{eq:TTCF_estimator}`):
  `integral_perturbedGenerator_eq`, `integral_overdampedForcePerturbedGenerator_eq`,
  `integral_underdampedForcePerturbedGenerator_eq`, `ttcf_semigroup_domain_eq`,
  `ttcf_semigroup_eq`, `ttcf_markovProcess_eq`, `ttcf_infinite_horizon_of_exp_decay`,
  `ttcf_markovProcess_infinite_horizon`, `ttcf_tendsto_greenKubo_of_exp_decay`, `ttcfEstimator`,
  `ttcfEstimator_expectation_eq`, `ttcfEstimator_asymptotically_unbiased`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_10507

section TTCF

private noncomputable def oneLp {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsFiniteMeasure π] : Lp ℝ 2 π :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top π Set.univ) (1 : ℝ)

private lemma inner_oneLp_eq_integral {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsFiniteMeasure π] (f : Lp ℝ 2 π) :
    ⟪oneLp π, f⟫_ℝ = ∫ x, (f : X → ℝ) x ∂π := by
  dsimp only [oneLp]
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp

private lemma inner_lp_eq_integral_mul {X : Type*} [MeasurableSpace X] (π : Measure X)
    (f g : Lp ℝ 2 π) :
    ⟪f, g⟫_ℝ = ∫ x, (f : X → ℝ) x * (g : X → ℝ) x ∂π := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [RCLike.inner_apply, mul_comm])

/-- **Perturbed-generator $L^2(\pi)$ adjoint identity
$\mathcal{L}_\eta^\star \mathbf{1} = \eta S$**: when $\mathcal{L}_0$ preserves $\pi$
($\int \mathcal{L}_0 \varphi\,\mathrm{d}\pi = 0$) and $\widetilde{\mathcal{L}}^\star \mathbf{1}
= S$, integrating $\mathcal{L}_\eta \varphi = \mathcal{L}_0 \varphi + \eta
\widetilde{\mathcal{L}}\varphi$ gives $\eta \int S \varphi\,\mathrm{d}\pi$. -/
theorem integral_perturbedGenerator_eq {X : Type*} [MeasurableSpace X] (π : Measure X)
    (L₀ Ltilde : (X → ℝ) → (X → ℝ)) (η : ℝ) (S φ : X → ℝ)
    (hL₀_int : Integrable (L₀ φ) π) (hLt_int : Integrable (Ltilde φ) π)
    (hinv : ∫ x, L₀ φ x ∂π = 0)
    (hadj : ∫ x, Ltilde φ x ∂π = ∫ x, φ x * S x ∂π) :
    ∫ x, perturbedGenerator L₀ Ltilde η φ x ∂π = η * ∫ x, S x * φ x ∂π := by
  have hrew : (fun x ↦ perturbedGenerator L₀ Ltilde η φ x) =
      fun x ↦ L₀ φ x + η * Ltilde φ x := funext fun x ↦ rfl
  rw [hrew, integral_add hL₀_int (hLt_int.const_mul η), hinv, zero_add,
    integral_const_mul, hadj]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Concrete overdamped Langevin $\mathcal{L}_\eta^\star \mathbf{1} = \eta S$ identity on
`canonicalPositionMeasure β V volume`. -/
theorem integral_overdampedForcePerturbedGenerator_eq {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {V : (Fin d → ℝ) → ℝ} (F : (Fin d → ℝ) → Fin d → ℝ) (η : ℝ) {φ : (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) (hF : Differentiable ℝ F) (hφ : ContDiff ℝ 2 φ)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hdφ : ∀ i : Fin d, Integrable (coordPartial i φ) (canonicalPositionMeasure β V volume))
    (hpos : ∀ i : Fin d, Integrable (posGibbsAdjoint β V i (coordPartial i φ))
      (canonicalPositionMeasure β V volume))
    (hφF : ∀ i : Fin d, Integrable (fun q ↦ φ q * F q i) (canonicalPositionMeasure β V volume))
    (hFdφ : ∀ i : Fin d, Integrable (fun q ↦ F q i * coordPartial i φ q)
      (canonicalPositionMeasure β V volume))
    (hφdF : ∀ i : Fin d, Integrable (fun q ↦ φ q * coordPartial i (fun y ↦ F y i) q)
      (canonicalPositionMeasure β V volume))
    (hφFdV : ∀ i : Fin d, Integrable (fun q ↦ φ q * (F q i * coordPartial i V q))
      (canonicalPositionMeasure β V volume)) :
    ∫ q, perturbedGenerator (overdampedGenerator β V) (overdampedForcePert F) η φ q
        ∂(canonicalPositionMeasure β V volume) =
      η * ∫ q, overdampedForceConj β V F q * φ q ∂(canonicalPositionMeasure β V volume) := by
  let ν := canonicalPositionMeasure β V volume
  have hL₀_int : Integrable (overdampedGenerator β V φ) ν := by
    have hrew : overdampedGenerator β V φ = fun q ↦
        -β⁻¹ * ∑ i : Fin d, posGibbsAdjoint β V i (coordPartial i φ) q :=
      funext fun q ↦ overdampedGenerator_eq_weighted_adjoint hβ V φ q
    rw [hrew]; exact (integrable_finsetSum Finset.univ fun i _ ↦ hpos i).const_mul (-β⁻¹)
  have hLt_int : Integrable (overdampedForcePert F φ) ν := by
    have hrew : overdampedForcePert F φ = fun q ↦ ∑ i : Fin d, F q i * coordPartial i φ q := rfl
    rw [hrew]; exact integrable_finsetSum Finset.univ fun i _ ↦ hFdφ i
  have hinv := integral_overdampedGenerator_eq_zero hβ hV hφ hZ_int hdφ hpos
  have hadj := integral_overdampedForcePert_eq β hV hZ_int hF (hφ.differentiable (by norm_num))
    hφF hFdφ hφdF hφFdV
  exact integral_perturbedGenerator_eq ν (overdampedGenerator β V) (overdampedForcePert F) η
    (overdampedForceConj β V F) φ hL₀_int hLt_int hinv hadj

/-- Concrete underdamped Langevin $\mathcal{L}_\eta^\star \mathbf{1} = \eta S$ identity on
`canonicalPhaseMeasure β m V volume`. -/
theorem integral_underdampedForcePerturbedGenerator_eq {d : ℕ} {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    (F : (Fin d → ℝ) → Fin d → ℝ) (η : ℝ) {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hφ : ContDiff ℝ 2 φ)
    (h_p_φ : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_dV_φ : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_pdV_φ : ∀ i : Fin d, Integrable
      (fun x ↦ (x.2 i / m i) * coordPartial i V x.1 * φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_pQ : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * phasePartialQ i φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_pP : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * phasePartialP i φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_dP : ∀ i : Fin d, Integrable (fun x ↦ phasePartialP i φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_mom : ∀ i : Fin d, Integrable
      (fun x ↦ phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i φ y.1 y.2) x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (hFdφ : ∀ i : Fin d, Integrable (fun x ↦ F x.1 i * phasePartialP i φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (hφFp : ∀ i : Fin d, Integrable (fun x ↦ φ x * (F x.1 i * (x.2 i / m i)))
      (canonicalPhaseMeasure β m V volume)) :
    ∫ x, perturbedGenerator (underdampedGenerator β γ m V)
        (fun ψ x ↦ underdampedForcePert F ψ x.1 x.2) η φ x
        ∂(canonicalPhaseMeasure β m V volume) =
      η * ∫ x, underdampedForceConj β m F x.1 x.2 * φ x
        ∂(canonicalPhaseMeasure β m V volume) := by
  let μ := canonicalPhaseMeasure β m V volume
  have hL₀_int : Integrable (underdampedGenerator β γ m V φ) μ := by
    have hham : Integrable (hamiltonianGenerator m V φ) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ h_pQ i).sub
        (integrable_finsetSum Finset.univ fun i _ ↦ h_pP i)
    have hou : Integrable (ouMomentumGenerator β m φ) μ := by
      have heq : ouMomentumGenerator β m φ = fun x ↦ -β⁻¹ * ∑ i : Fin d,
          phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i φ y.1 y.2) x.1 x.2 :=
        funext fun ⟨q, p⟩ ↦ ouMomentumGenerator_eq_neg_weighted_adjoint hβ.ne' m φ q p
      rw [heq]; exact (integrable_finsetSum Finset.univ fun i _ ↦ h_mom i).const_mul (-β⁻¹)
    exact hham.add (hou.const_mul γ)
  have hLt_int : Integrable (fun x ↦ underdampedForcePert F φ x.1 x.2) μ := by
    have heq : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ underdampedForcePert F φ x.1 x.2) =
        fun x ↦ ∑ i : Fin d, F x.1 i * phasePartialP i φ x.1 x.2 := funext fun ⟨q, p⟩ ↦ rfl
    rw [heq]; exact integrable_finsetSum Finset.univ fun i _ ↦ hFdφ i
  have hinv := integral_underdampedGenerator_eq_zero hβ γ hm hV hZ_int hφ h_p_φ h_dV_φ h_pdV_φ
    h_pQ h_pP h_dP h_mom
  have hadj := integral_underdampedForcePert_eq hβ hm (NeZero.ne (volume : Measure (Fin d → ℝ)))
    hZ_int F (fun q ↦ (hφ.differentiable (by norm_num)).comp
      ((differentiable_const q).prodMk differentiable_id))
    (fun i ↦ (hFdφ i).congr (ae_of_all _ fun x ↦ by simp [phasePartialP_apply]))
    hφFp
  exact integral_perturbedGenerator_eq μ (underdampedGenerator β γ m V)
    (fun ψ x ↦ underdampedForcePert F ψ x.1 x.2) η
    (fun x ↦ underdampedForceConj β m F x.1 x.2) φ hL₀_int hLt_int hinv hadj

/-- Fundamental theorem of calculus for a $C_0$-semigroup orbit in the generator domain:
`S(t) x - x = ∫₀ᵗ A(S(s) x) ds = ∫₀ᵗ S(s)(A x) ds`. -/
theorem semigroup_realOperator_sub_eq_integral_generator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (x : S.domain) {t : ℝ} (ht : 0 ≤ t) :
    (S.realOperator t (x : X) - (x : X) =
        ∫ s in (0 : ℝ)..t,
          S.generator ⟨S.realOperator s x, by
            rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩) ∧
      (S.realOperator t (x : X) - (x : X) =
        ∫ s in (0 : ℝ)..t,
          S.realOperator s (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩)) := by
  let z : X := S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩
  have hcomm (s : ℝ) :
      S.generator ⟨S.realOperator s x, by
        rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩ =
        S.realOperator s z :=
    S.realOperator_generator_map x
  have hzint : IntervalIntegrable (fun s : ℝ ↦ S.realOperator s z) volume 0 t :=
    (S.continuous_realOperator_apply z).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    ((S.realOperator_continuousOn_Ici x).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (S.realOperator_hasDerivWithinAt_map_generator x hs.1.le).mono
      Set.Ioi_subset_Ici_self)
    hzint
  rw [S.realOperator_zero_apply] at hftc
  have hcongr : ∫ s in (0 : ℝ)..t, S.generator ⟨S.realOperator s x, by
        rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩ =
      ∫ s in (0 : ℝ)..t, S.realOperator s z :=
    intervalIntegral.integral_congr fun s _ ↦ hcomm s
  exact ⟨(hcongr.trans hftc).symm, hftc.symm⟩

/-- **Finite-time TTCF semigroup identity on $D(\mathcal{L}_\eta)$**:
for a $C_0$-semigroup $T_\eta(t) = e^{t\mathcal{L}_\eta}$ on $L^2(\pi)$ satisfying
$\mathcal{L}_\eta^\star \mathbf{1} = \eta S$, every $R \in D(\mathcal{L}_\eta)$ satisfies the
finite-time generator and time-correlation integral identities. -/
theorem ttcf_semigroup_domain_eq {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π]
    (T_η : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    (s_lp : Lp ℝ 2 π) {η : ℝ} (hη : η ≠ 0)
    (hadj : ∀ φ : T_η.domain,
      ∫ x, (T_η.generator ⟨(φ : Lp ℝ 2 π), by
        rw [T_η.generator_domain]; exact φ.property⟩ : X → ℝ) x ∂π =
        η * ∫ x, (s_lp : X → ℝ) x * ((φ : Lp ℝ 2 π) : X → ℝ) x ∂π)
    (r_lp : T_η.domain) {t : ℝ} (ht : 0 ≤ t) :
    let Lr : Lp ℝ 2 π :=
      T_η.generator ⟨(r_lp : Lp ℝ 2 π), by rw [T_η.generator_domain]; exact r_lp.property⟩
    ((∫ x, (T_η.realOperator t (r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) -
        (∫ x, ((r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) =
      ∫ s in (0 : ℝ)..t, ∫ x,
        (T_η.generator ⟨T_η.realOperator s (r_lp : Lp ℝ 2 π), by
          rw [T_η.generator_domain]; exact T_η.realOperator_mem_domain r_lp.property⟩ :
            X → ℝ) x ∂π) ∧
    ((∫ x, (T_η.realOperator t (r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) -
        (∫ x, ((r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) =
      ∫ s in (0 : ℝ)..t, ∫ x, (T_η.realOperator s Lr : X → ℝ) x ∂π) ∧
    (((∫ x, (T_η.realOperator t (r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) -
        (∫ x, ((r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π)) / η =
      ∫ s in (0 : ℝ)..t, ⟪s_lp, T_η.realOperator s (r_lp : Lp ℝ 2 π)⟫_ℝ) ∧
    (∫ s in (0 : ℝ)..t, ⟪s_lp, T_η.realOperator s (r_lp : Lp ℝ 2 π)⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ∫ x, (s_lp : X → ℝ) x *
        (T_η.realOperator s (r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) := by
  intro Lr
  let φ₁ : Lp ℝ 2 π →L[ℝ] ℝ := innerSL ℝ (oneLp π)
  have hsub := (semigroup_realOperator_sub_eq_integral_generator T_η r_lp ht).2
  have hint_Lr : IntervalIntegrable (fun s : ℝ ↦ T_η.realOperator s Lr) volume 0 t :=
    (T_η.continuous_realOperator_apply Lr).intervalIntegrable 0 t
  have hcomm := φ₁.intervalIntegral_comp_comm hint_Lr
  have hdiff : (∫ x, (T_η.realOperator t (r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) -
      (∫ x, ((r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) =
      φ₁ (T_η.realOperator t (r_lp : Lp ℝ 2 π) - (r_lp : Lp ℝ 2 π)) := by
    rw [map_sub]
    simp only [φ₁, innerSL_apply_apply, inner_oneLp_eq_integral]
  have h2 : (∫ x, (T_η.realOperator t (r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) -
      (∫ x, ((r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) =
      ∫ s in (0 : ℝ)..t, ∫ x, (T_η.realOperator s Lr : X → ℝ) x ∂π := by
    rw [hdiff, hsub, ← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [φ₁, innerSL_apply_apply, inner_oneLp_eq_integral]
  have h1 : (∫ x, (T_η.realOperator t (r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) -
      (∫ x, ((r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) =
      ∫ s in (0 : ℝ)..t, ∫ x,
        (T_η.generator ⟨T_η.realOperator s (r_lp : Lp ℝ 2 π), by
          rw [T_η.generator_domain]; exact T_η.realOperator_mem_domain r_lp.property⟩ :
            X → ℝ) x ∂π := by
    rw [h2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have heq : T_η.realOperator s Lr =
        T_η.generator ⟨T_η.realOperator s (r_lp : Lp ℝ 2 π), by
          rw [T_η.generator_domain]; exact T_η.realOperator_mem_domain r_lp.property⟩ :=
      (T_η.realOperator_generator_map r_lp).symm
    rw [heq]
  have h3 : ((∫ x, (T_η.realOperator t (r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π) -
      (∫ x, ((r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π)) / η =
      ∫ s in (0 : ℝ)..t, ⟪s_lp, T_η.realOperator s (r_lp : Lp ℝ 2 π)⟫_ℝ := by
    rw [h1]
    have hcongr : ∫ s in (0 : ℝ)..t, ∫ x,
          (T_η.generator ⟨T_η.realOperator s (r_lp : Lp ℝ 2 π), by
            rw [T_η.generator_domain]
            exact T_η.realOperator_mem_domain r_lp.property⟩ : X → ℝ) x ∂π =
        ∫ s in (0 : ℝ)..t, η * ⟪s_lp, T_η.realOperator s (r_lp : Lp ℝ 2 π)⟫_ℝ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hs_eq := hadj ⟨T_η.realOperator s (r_lp : Lp ℝ 2 π),
        T_η.realOperator_mem_domain r_lp.property⟩
      rw [hs_eq, inner_lp_eq_integral_mul]
    rw [hcongr, intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ hη]
  have h4 : ∫ s in (0 : ℝ)..t, ⟪s_lp, T_η.realOperator s (r_lp : Lp ℝ 2 π)⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ∫ x, (s_lp : X → ℝ) x *
        (T_η.realOperator s (r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π :=
    intervalIntegral.integral_congr fun s _ ↦ inner_lp_eq_integral_mul π s_lp _
  exact ⟨h1, h2, h3, h4⟩

/-- **General $L^2(\pi)$ finite-time TTCF semigroup identity**:
via the orbit integral $\int_0^t T_\eta(s) R\,\mathrm{d}s \in D(\mathcal{L}_\eta)$, the TTCF
identity holds for arbitrary $R \in L^2(\pi)$ without requiring $R \in D(\mathcal{L}_\eta)$. -/
theorem ttcf_semigroup_eq {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
    (T_η : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    (s_lp : Lp ℝ 2 π) {η : ℝ} (hη : η ≠ 0)
    (hadj : ∀ φ : T_η.domain,
      ∫ x, (T_η.generator ⟨(φ : Lp ℝ 2 π), by
        rw [T_η.generator_domain]; exact φ.property⟩ : X → ℝ) x ∂π =
        η * ∫ x, (s_lp : X → ℝ) x * ((φ : Lp ℝ 2 π) : X → ℝ) x ∂π)
    (r_lp : Lp ℝ 2 π) {t : ℝ} (ht : 0 ≤ t) :
    ((∫ x, (T_η.realOperator t r_lp : X → ℝ) x ∂π) - (∫ x, (r_lp : X → ℝ) x ∂π)) / η =
      ∫ s in (0 : ℝ)..t, ⟪s_lp, T_η.realOperator s r_lp⟫_ℝ := by
  let I : Lp ℝ 2 π := ∫ s in Set.Ioc 0 t, T_η.realOperator s r_lp
  have hI_mem : I ∈ T_η.domain := T_η.integral_orbit_mem_domain r_lp t
  have hgen : T_η.generator ⟨I, by rw [T_η.generator_domain]; exact hI_mem⟩ =
      T_η.realOperator t r_lp - r_lp :=
    T_η.generator_integral_orbit r_lp t
  have hadj_I := hadj ⟨I, hI_mem⟩
  have hL : ∫ x, (T_η.generator ⟨I, by rw [T_η.generator_domain]; exact hI_mem⟩ : X → ℝ) x ∂π =
      (∫ x, (T_η.realOperator t r_lp : X → ℝ) x ∂π) - (∫ x, (r_lp : X → ℝ) x ∂π) := by
    rw [hgen, ← inner_oneLp_eq_integral, inner_sub_right, inner_oneLp_eq_integral,
      inner_oneLp_eq_integral]
  have hint : IntegrableOn (fun s : ℝ ↦ T_η.realOperator s r_lp) (Set.Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      ((T_η.continuous_realOperator_apply r_lp).intervalIntegrable 0 t)
  have hR : ∫ x, (s_lp : X → ℝ) x * (I : X → ℝ) x ∂π =
      ∫ s in (0 : ℝ)..t, ⟪s_lp, T_η.realOperator s r_lp⟫_ℝ := by
    rw [← inner_lp_eq_integral_mul]
    change (innerSL ℝ s_lp) (∫ s in Set.Ioc 0 t, T_η.realOperator s r_lp) = _
    rw [← (innerSL ℝ s_lp).integral_comp_comm hint.integrable, ← intervalIntegral.integral_of_le ht]
    rfl
  rw [hL, hR] at hadj_I
  rw [hadj_I, mul_div_cancel_left₀ _ hη]

/-- **Process-level finite-time TTCF identity** for an `IsMarkovTwoTimeProcess` started at
equilibrium $y_0^\eta \sim \pi$ whose Markov transition semigroup induces $T_\eta$ on
$L^2(\pi)$. -/
theorem ttcf_markovProcess_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {π : Measure X} [IsProbabilityMeasure π]
    {P_η : ℝ → Kernel X X} {y : ℝ → Ω → X} (hY : IsMarkovTwoTimeProcess P P_η y)
    (hinit : P.map (y 0) = π)
    (T_η : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    {R S : X → ℝ} (hR_meas : Measurable R) (hR_bdd : ∃ M_R, ∀ x, |R x| ≤ M_R)
    (hS_meas : Measurable S) (hS_bdd : ∃ M_S, ∀ x, |S x| ≤ M_S)
    (r_lp s_lp : Lp ℝ 2 π)
    (hr_ae : (r_lp : X → ℝ) =ᵐ[π] R) (hs_ae : (s_lp : X → ℝ) =ᵐ[π] S)
    (hrep : ∀ s : ℝ, 0 ≤ s → ((T_η.realOperator s r_lp : Lp ℝ 2 π) : X → ℝ) =ᵐ[π]
      (P_η s).integralOp R)
    {η : ℝ} (hη : η ≠ 0)
    (hadj : ∀ φ : T_η.domain,
      ∫ x, (T_η.generator ⟨(φ : Lp ℝ 2 π), by
        rw [T_η.generator_domain]; exact φ.property⟩ : X → ℝ) x ∂π =
        η * ∫ x, (s_lp : X → ℝ) x * ((φ : Lp ℝ 2 π) : X → ℝ) x ∂π)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, R (y t ω) ∂P - ∫ ω, R (y 0 ω) ∂P =
      η * ∫ s in (0 : ℝ)..t, ∫ ω, S (y 0 ω) * R (y s ω) ∂P) ∧
    ((∫ ω, R (y t ω) ∂P - ∫ ω, R (y 0 ω) ∂P) / η =
      ∫ s in (0 : ℝ)..t, ∫ ω, S (y 0 ω) * R (y s ω) ∂P) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hy0_meas : Measurable (y 0) := hY.measurable_at 0
  have h1_bdd : ∃ M, ∀ x : X, |(1 : ℝ)| ≤ M := ⟨1, fun _ ↦ by norm_num⟩
  have hR_eval (s : ℝ) (hs : 0 ≤ s) :
      ∫ ω, R (y s ω) ∂P = ∫ x, (T_η.realOperator s r_lp : X → ℝ) x ∂π := by
    have hdis := hY.two_time_integral le_rfl hs measurable_const h1_bdd hR_meas hR_bdd
    simp only [one_mul, sub_zero] at hdis
    have hmap : ∫ ω, (P_η s).integralOp R (y 0 ω) ∂P = ∫ x, (P_η s).integralOp R x ∂π := by
      have hm := integral_map hy0_meas.aemeasurable
        ((P_η s).measurable_integralOp hR_meas).aestronglyMeasurable (μ := P)
      rw [hinit] at hm
      exact hm.symm
    rw [hdis]
    simp_rw [← Kernel.integralOp_apply]
    rw [hmap]
    exact integral_congr_ae (hrep s hs).symm
  have hR0 : ∫ ω, R (y 0 ω) ∂P = ∫ x, (r_lp : X → ℝ) x ∂π := by
    have hm := integral_map hy0_meas.aemeasurable hR_meas.aestronglyMeasurable (μ := P)
    rw [hinit] at hm
    rw [← hm]
    exact integral_congr_ae hr_ae.symm
  have hcorr (s : ℝ) (hs : 0 ≤ s) :
      ∫ ω, S (y 0 ω) * R (y s ω) ∂P = ⟪s_lp, T_η.realOperator s r_lp⟫_ℝ := by
    have hdis := hY.two_time_integral le_rfl hs hS_meas hS_bdd hR_meas hR_bdd
    simp only [sub_zero] at hdis
    have hmap : ∫ ω, S (y 0 ω) * (P_η s).integralOp R (y 0 ω) ∂P =
        ∫ x, S x * (P_η s).integralOp R x ∂π := by
      have hm := integral_map hy0_meas.aemeasurable
        (hS_meas.mul ((P_η s).measurable_integralOp hR_meas)).aestronglyMeasurable (μ := P)
      rw [hinit] at hm
      exact hm.symm
    rw [hdis]
    simp_rw [← Kernel.integralOp_apply]
    rw [hmap, inner_lp_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hs_ae, hrep s hs] with x hxS hxR
    rw [hxS, hxR]
  have hcongr_int : ∫ s in (0 : ℝ)..t, ∫ ω, S (y 0 ω) * R (y s ω) ∂P =
      ∫ s in (0 : ℝ)..t, ⟪s_lp, T_η.realOperator s r_lp⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    exact hcorr s hs.1
  have hsg := ttcf_semigroup_eq π T_η s_lp hη hadj r_lp ht
  rw [← hR_eval t ht, ← hR0, ← hcongr_int] at hsg
  refine ⟨?_, hsg⟩
  rw [← hsg]; field_simp [hη]

/-- **Infinite-horizon TTCF nonlinear response identity** under $L^2(\pi)$ exponential
relaxation $\|e^{t\mathcal{L}_\eta} R - c_\eta \mathbf{1}\|_{L^2(\pi)} \le C e^{-\kappa t}$
($\kappa > 0$) and $\int S\,\mathrm{d}\pi = 0$. -/
theorem ttcf_infinite_horizon_of_exp_decay {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π]
    (T_η : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    (s_lp r_lp : Lp ℝ 2 π) {η C κ c_η : ℝ} (hη : η ≠ 0) (hκ : 0 < κ)
    (hS_zero : ∫ x, (s_lp : X → ℝ) x ∂π = 0)
    (hadj : ∀ φ : T_η.domain,
      ∫ x, (T_η.generator ⟨(φ : Lp ℝ 2 π), by
        rw [T_η.generator_domain]; exact φ.property⟩ : X → ℝ) x ∂π =
        η * ∫ x, (s_lp : X → ℝ) x * ((φ : Lp ℝ 2 π) : X → ℝ) x ∂π)
    (hrelax : ∀ t : ℝ, 0 ≤ t →
      ‖T_η.realOperator t r_lp -
        c_η • indicatorConstLp 2 MeasurableSet.univ (measure_ne_top π Set.univ) (1 : ℝ)‖ ≤
        C * Real.exp (-κ * t)) :
    IntegrableOn (fun t : ℝ ↦ ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ) (Set.Ioi 0) ∧
      Tendsto (fun t : ℝ ↦ ∫ x, (T_η.realOperator t r_lp : X → ℝ) x ∂π) atTop (𝓝 c_η) ∧
      ((c_η - ∫ x, (r_lp : X → ℝ) x ∂π) / η =
        ∫ t in Set.Ioi (0 : ℝ), ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ) := by
  have hs_one : ⟪s_lp, oneLp π⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_oneLp_eq_integral, hS_zero]
  have hone_one : ⟪oneLp π, oneLp π⟫_ℝ = 1 := by
    dsimp only [oneLp]
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    simp [probReal_univ]
  have hcorr_eq (t : ℝ) :
      ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ = ⟪s_lp, T_η.realOperator t r_lp - c_η • oneLp π⟫_ℝ := by
    rw [inner_sub_right, inner_smul_right, hs_one, mul_zero, sub_zero]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ)
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : Continuous fun t : ℝ ↦ ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ :=
      (innerSL ℝ s_lp).continuous.comp (T_η.continuous_realOperator_apply r_lp)
    exact hcont.aestronglyMeasurable
  have hint : IntegrableOn (fun t : ℝ ↦ ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ) (Set.Ioi 0) := by
    refine Integrable.mono'
      ((exp_neg_integrableOn_Ioi 0 hκ).integrable.const_mul (‖s_lp‖ * C)) hmeas
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
    rw [hcorr_eq t, Real.norm_eq_abs]
    calc |⟪s_lp, T_η.realOperator t r_lp - c_η • oneLp π⟫_ℝ|
        ≤ ‖s_lp‖ * ‖T_η.realOperator t r_lp - c_η • oneLp π‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖s_lp‖ * (C * Real.exp (-κ * t)) :=
          mul_le_mul_of_nonneg_left (hrelax t ht.le) (norm_nonneg _)
      _ = ‖s_lp‖ * C * Real.exp (-κ * t) := by ring
  have hlim_c :
      Tendsto (fun t : ℝ ↦ ∫ x, (T_η.realOperator t r_lp : X → ℝ) x ∂π) atTop (𝓝 c_η) := by
    have hexp_zero : Tendsto (fun t : ℝ ↦ ‖oneLp π‖ * C * Real.exp (-κ * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -(κ * t)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ)
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (‖oneLp π‖ * C)
      simpa only [Function.comp_def, neg_mul, mul_zero] using h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_zero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hdiff : ∫ x, (T_η.realOperator t r_lp : X → ℝ) x ∂π - c_η =
        ⟪oneLp π, T_η.realOperator t r_lp - c_η • oneLp π⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, inner_oneLp_eq_integral, hone_one, mul_one]
    rw [Real.norm_eq_abs, hdiff]
    calc |⟪oneLp π, T_η.realOperator t r_lp - c_η • oneLp π⟫_ℝ|
        ≤ ‖oneLp π‖ * ‖T_η.realOperator t r_lp - c_η • oneLp π‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖oneLp π‖ * (C * Real.exp (-κ * t)) :=
          mul_le_mul_of_nonneg_left (hrelax t ht) (norm_nonneg _)
      _ = ‖oneLp π‖ * C * Real.exp (-κ * t) := by ring
  have hlim_lhs : Tendsto (fun t : ℝ ↦
      ((∫ x, (T_η.realOperator t r_lp : X → ℝ) x ∂π) - ∫ x, (r_lp : X → ℝ) x ∂π) / η)
      atTop (𝓝 ((c_η - ∫ x, (r_lp : X → ℝ) x ∂π) / η)) :=
    (hlim_c.sub tendsto_const_nhds).div_const η
  have hlim_rhs : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, ⟪s_lp, T_η.realOperator s r_lp⟫_ℝ)
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hev : ∀ᶠ t in atTop,
      ((∫ x, (T_η.realOperator t r_lp : X → ℝ) x ∂π) - ∫ x, (r_lp : X → ℝ) x ∂π) / η =
        ∫ s in (0 : ℝ)..t, ⟪s_lp, T_η.realOperator s r_lp⟫_ℝ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ttcf_semigroup_eq π T_η s_lp hη hadj r_lp ht
  exact ⟨hint, hlim_c, tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs⟩

/-- **Process-level infinite-horizon TTCF nonlinear response identity** for an
`IsMarkovTwoTimeProcess`. -/
theorem ttcf_markovProcess_infinite_horizon {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {π π_η : Measure X} [IsProbabilityMeasure π]
    {P_η : ℝ → Kernel X X} {y : ℝ → Ω → X} (hY : IsMarkovTwoTimeProcess P P_η y)
    (hinit : P.map (y 0) = π)
    (T_η : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    {R S : X → ℝ} (hR_meas : Measurable R) (hR_bdd : ∃ M_R, ∀ x, |R x| ≤ M_R)
    (hS_meas : Measurable S) (hS_bdd : ∃ M_S, ∀ x, |S x| ≤ M_S)
    (r_lp s_lp : Lp ℝ 2 π)
    (hr_ae : (r_lp : X → ℝ) =ᵐ[π] R) (hs_ae : (s_lp : X → ℝ) =ᵐ[π] S)
    (hrep : ∀ s : ℝ, 0 ≤ s → ((T_η.realOperator s r_lp : Lp ℝ 2 π) : X → ℝ) =ᵐ[π]
      (P_η s).integralOp R)
    {η C κ : ℝ} (hη : η ≠ 0) (hκ : 0 < κ) (hS_zero : ∫ x, S x ∂π = 0)
    (hadj : ∀ φ : T_η.domain,
      ∫ x, (T_η.generator ⟨(φ : Lp ℝ 2 π), by
        rw [T_η.generator_domain]; exact φ.property⟩ : X → ℝ) x ∂π =
        η * ∫ x, (s_lp : X → ℝ) x * ((φ : Lp ℝ 2 π) : X → ℝ) x ∂π)
    (hrelax : ∀ t : ℝ, 0 ≤ t →
      ‖T_η.realOperator t r_lp - (∫ x, R x ∂π_η) •
        indicatorConstLp 2 MeasurableSet.univ (measure_ne_top π Set.univ) (1 : ℝ)‖ ≤
        C * Real.exp (-κ * t)) :
    IntegrableOn (fun t : ℝ ↦ ∫ ω, S (y 0 ω) * R (y t ω) ∂P) (Set.Ioi 0) ∧
      ((∫ x, R x ∂π_η - ∫ x, R x ∂π) / η =
        ∫ t in Set.Ioi (0 : ℝ), ∫ ω, S (y 0 ω) * R (y t ω) ∂P) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hy0_meas : Measurable (y 0) := hY.measurable_at 0
  have hS0 : ∫ x, (s_lp : X → ℝ) x ∂π = 0 := (integral_congr_ae hs_ae).trans hS_zero
  have hR0 : ∫ x, (r_lp : X → ℝ) x ∂π = ∫ x, R x ∂π := integral_congr_ae hr_ae
  have hinf := ttcf_infinite_horizon_of_exp_decay π T_η s_lp r_lp hη hκ hS0 hadj hrelax
  have hcorr_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ ω, S (y 0 ω) * R (y t ω) ∂P = ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ := fun t (ht : 0 < t) ↦ by
    have hdis := hY.two_time_integral le_rfl ht.le hS_meas hS_bdd hR_meas hR_bdd
    simp only [sub_zero] at hdis
    have hmap : ∫ ω, S (y 0 ω) * (P_η t).integralOp R (y 0 ω) ∂P =
        ∫ x, S x * (P_η t).integralOp R x ∂π := by
      have hm := integral_map hy0_meas.aemeasurable
        (hS_meas.mul ((P_η t).measurable_integralOp hR_meas)).aestronglyMeasurable (μ := P)
      rw [hinit] at hm
      exact hm.symm
    rw [hdis]
    simp_rw [← Kernel.integralOp_apply]
    rw [hmap, inner_lp_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hs_ae, hrep t ht.le] with x hxS hxR
    rw [hxS, hxR]
  have hint : IntegrableOn (fun t : ℝ ↦ ∫ ω, S (y 0 ω) * R (y t ω) ∂P) (Set.Ioi 0) :=
    hinf.1.congr_fun (fun t ht ↦ (hcorr_eq t ht).symm) measurableSet_Ioi
  have heq : ∫ t in Set.Ioi (0 : ℝ), ∫ ω, S (y 0 ω) * R (y t ω) ∂P =
      ∫ t in Set.Ioi (0 : ℝ), ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ :=
    setIntegral_congr_fun measurableSet_Ioi hcorr_eq
  refine ⟨hint, ?_⟩
  rw [heq, ← hR0]
  exact hinf.2.2

/-- **Recovery of the Green–Kubo formula from TTCF as $\eta \to 0$**:
under a uniform exponential envelope on $\langle S, e^{t \mathcal{L}_\eta} R \rangle_{L^2(\pi)}$
and pointwise-in-$t$ convergence to $\langle S, e^{t \mathcal{L}_0} R \rangle_{L^2(\pi)}$,
`linearResponse πFam R` equals the equilibrium Green–Kubo integral. -/
theorem ttcf_tendsto_greenKubo_of_exp_decay {X : Type*} [MeasurableSpace X] (π : Measure X)
    (πFam : ℝ → Measure X) (hπ0 : πFam 0 = π)
    (T_fam : ℝ → TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    (s_lp r_lp : Lp ℝ 2 π) {R : X → ℝ} (hR_center : ∫ x, R x ∂π = 0)
    (httcf : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      (∫ x, R x ∂(πFam η) - ∫ x, R x ∂π) / η =
        ∫ t in Set.Ioi (0 : ℝ), ⟪s_lp, (T_fam η).realOperator t r_lp⟫_ℝ)
    {M κ : ℝ} (hκ : 0 < κ)
    (hunif : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖⟪s_lp, (T_fam η).realOperator t r_lp⟫_ℝ‖ ≤ M * Real.exp (-κ * t))
    (hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      Tendsto (fun η ↦ ⟪s_lp, (T_fam η).realOperator t r_lp⟫_ℝ) (𝓝[≠] (0 : ℝ))
        (𝓝 ⟪s_lp, T₀.realOperator t r_lp⟫_ℝ)) :
    IntegrableOn (fun t : ℝ ↦ ⟪s_lp, T₀.realOperator t r_lp⟫_ℝ) (Set.Ioi 0) ∧
      Tendsto (fun η ↦ (∫ x, R x ∂(πFam η)) / η) (𝓝[≠] (0 : ℝ))
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), ⟪s_lp, T₀.realOperator t r_lp⟫_ℝ)) ∧
      linearResponse πFam R = ∫ t in Set.Ioi (0 : ℝ), ⟪s_lp, T₀.realOperator t r_lp⟫_ℝ := by
  have hmeas_fam : ∀ η : ℝ, AEStronglyMeasurable
      (fun t : ℝ ↦ ⟪s_lp, (T_fam η).realOperator t r_lp⟫_ℝ) (volume.restrict (Set.Ioi 0)) :=
    fun η ↦ ((innerSL ℝ s_lp).continuous.comp
      ((T_fam η).continuous_realOperator_apply r_lp)).aestronglyMeasurable
  have hmeas_0 : AEStronglyMeasurable (fun t : ℝ ↦ ⟪s_lp, T₀.realOperator t r_lp⟫_ℝ)
      (volume.restrict (Set.Ioi 0)) :=
    ((innerSL ℝ s_lp).continuous.comp (T₀.continuous_realOperator_apply r_lp)).aestronglyMeasurable
  have hbound_int : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-κ * t)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hκ).integrable.const_mul M
  have hbd_ae : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ‖⟪s_lp, (T_fam η).realOperator t r_lp⟫_ℝ‖ ≤ M * Real.exp (-κ * t) := by
    filter_upwards [hunif] with η hη
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hη t ht
  have hpt_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun η ↦ ⟪s_lp, (T_fam η).realOperator t r_lp⟫_ℝ) (𝓝[≠] (0 : ℝ))
        (𝓝 ⟪s_lp, T₀.realOperator t r_lp⟫_ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hpt t ht
  have hdct := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Set.Ioi 0))
    (bound := fun t : ℝ ↦ M * Real.exp (-κ * t))
    (Eventually.of_forall hmeas_fam) hbd_ae hbound_int hpt_ae
  have hlim_ttcf : Tendsto (fun η ↦ (∫ x, R x ∂(πFam η)) / η) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), ⟪s_lp, T₀.realOperator t r_lp⟫_ℝ)) := by
    refine hdct.congr' ?_
    filter_upwards [httcf] with η hη
    simpa only [hR_center, sub_zero] using hη.symm
  have h0_int : IntegrableOn (fun t : ℝ ↦ ⟪s_lp, T₀.realOperator t r_lp⟫_ℝ) (Set.Ioi 0) := by
    refine Integrable.mono' hbound_int hmeas_0
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have hlim_norm : Tendsto (fun η ↦ ‖⟪s_lp, (T_fam η).realOperator t r_lp⟫_ℝ‖) (𝓝[≠] (0 : ℝ))
        (𝓝 ‖⟪s_lp, T₀.realOperator t r_lp⟫_ℝ‖) :=
      (hpt t ht).norm
    exact le_of_tendsto hlim_norm (hunif.mono fun η hη ↦ hη t ht)
  have h_lr := linearResponse_eq_of_mean_zero_of_tendsto (by rw [hπ0, hR_center]) hlim_ttcf
  exact ⟨h0_int, hlim_ttcf, h_lr⟩

/-- **Empirical TTCF estimator**:
$\widehat{A}^{\mathrm{TTCF}}_{K, T} = \frac{1}{K} \sum_{k=1}^K \int_0^T R(y_t^{\eta, k})
S(y_0^{\eta, k})\,\mathrm{d}t$. -/
noncomputable def ttcfEstimator {X : Type*} (K : ℕ) (R S : X → ℝ) (T : ℝ)
    (y : Fin K → ℝ → X) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, R (y k t) * S (y k 0)

/-- Function-level definitional equation for `ttcfEstimator`. -/
lemma ttcfEstimator_def {X : Type*} (K : ℕ) (R S : X → ℝ) (T : ℝ) :
    ttcfEstimator K R S T =
      fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, R (y k t) * S (y k 0) := by rfl

/-- Pointwise evaluation equation for `ttcfEstimator`. -/
@[simp, grind =] lemma ttcfEstimator_apply {X : Type*} (K : ℕ) (R S : X → ℝ) (T : ℝ)
    (y : Fin K → ℝ → X) :
    ttcfEstimator K R S T y =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, R (y k t) * S (y k 0) := by rfl

/-- **Finite-time expectation of `ttcfEstimator`**: for $K \ge 1$ Markov realizations started from
$\pi$, $\mathbb{E}[\widehat{A}^{\mathrm{TTCF}}_{K, T}] =
\eta^{-1}(\mathbb{E}_\pi[e^{T\mathcal{L}_\eta} R] - \mathbb{E}_\pi[R])$. -/
theorem ttcfEstimator_expectation_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure X} [IsProbabilityMeasure π]
    {P_η : ℝ → Kernel X X} {K : ℕ} (hK : 0 < K) {y : Fin K → ℝ → Ω → X}
    (hY : ∀ k : Fin K, IsMarkovTwoTimeProcess P P_η (y k))
    (hinit : ∀ k : Fin K, P.map (y k 0) = π)
    (T_η : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    {R S : X → ℝ} (hR_meas : Measurable R) (hR_bdd : ∃ M_R, ∀ x, |R x| ≤ M_R)
    (hS_meas : Measurable S) (hS_bdd : ∃ M_S, ∀ x, |S x| ≤ M_S)
    (r_lp s_lp : Lp ℝ 2 π)
    (hr_ae : (r_lp : X → ℝ) =ᵐ[π] R) (hs_ae : (s_lp : X → ℝ) =ᵐ[π] S)
    (hrep : ∀ s : ℝ, 0 ≤ s → ((T_η.realOperator s r_lp : Lp ℝ 2 π) : X → ℝ) =ᵐ[π]
      (P_η s).integralOp R)
    {η : ℝ} (hη : η ≠ 0)
    (hadj : ∀ φ : T_η.domain,
      ∫ x, (T_η.generator ⟨(φ : Lp ℝ 2 π), by
        rw [T_η.generator_domain]; exact φ.property⟩ : X → ℝ) x ∂π =
        η * ∫ x, (s_lp : X → ℝ) x * ((φ : Lp ℝ 2 π) : X → ℝ) x ∂π)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, ttcfEstimator K R S T (fun k t ↦ y k t ω) ∂P =
      ∫ t in (0 : ℝ)..T, ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ ∧
    ∫ ω, ttcfEstimator K R S T (fun k t ↦ y k t ω) ∂P =
      ((∫ x, (T_η.realOperator T r_lp : X → ℝ) x ∂π) - ∫ x, R x ∂π) / η := by
  obtain ⟨M_R, hMR⟩ := hR_bdd
  obtain ⟨M_S, hMS⟩ := hS_bdd
  let νT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hνT_fin : IsFiniteMeasure νT := ⟨by
    simp [νT, Real.volume_Ioc]⟩
  have hprod_int (k : Fin K) :
      Integrable (Function.uncurry fun t ω ↦ R (y k t ω) * S (y k 0 ω)) (νT.prod P) := by
    have hm1 : Measurable (fun p : ℝ × Ω ↦ R (y k p.1 p.2)) :=
      hR_meas.comp (hY k).measurable_uncurry
    have hm2 : Measurable (fun p : ℝ × Ω ↦ S (y k 0 p.2)) :=
      hS_meas.comp (((hY k).measurable_at 0).comp measurable_snd)
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable (M_R * M_S)
      (.of_forall fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMR _) (hMS _) (abs_nonneg _)
      ((abs_nonneg (R (y k p.1 p.2))).trans (hMR _))
  have hk_int (k : Fin K) :
      Integrable (fun ω ↦ ∫ t in (0 : ℝ)..T, R (y k t ω) * S (y k 0 ω)) P := by
    simp_rw [intervalIntegral.integral_of_le hT]
    exact (hprod_int k).integral_prod_right
  have hk_eq (k : Fin K) :
      ∫ ω, (∫ t in (0 : ℝ)..T, R (y k t ω) * S (y k 0 ω)) ∂P =
        ∫ t in (0 : ℝ)..T, ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ := by
    simp_rw [intervalIntegral.integral_of_le hT]
    have hfub : ∫ ω, (∫ t in Set.Ioc 0 T, R (y k t ω) * S (y k 0 ω)) ∂P =
        ∫ t in Set.Ioc 0 T, (∫ ω, R (y k t ω) * S (y k 0 ω) ∂P) :=
      (integral_prod_symm _ (hprod_int k)).symm.trans (integral_prod _ (hprod_int k))
    rw [hfub, ← intervalIntegral.integral_of_le hT,
      ← intervalIntegral.integral_of_le hT (μ := volume)
        (f := fun t ↦ ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    have hdis := (hY k).two_time_integral le_rfl ht.1 hS_meas ⟨M_S, hMS⟩ hR_meas ⟨M_R, hMR⟩
    simp only [sub_zero] at hdis
    have hy0m := (hY k).measurable_at 0
    have hcomm : ∫ ω, R (y k t ω) * S (y k 0 ω) ∂P = ∫ ω, S (y k 0 ω) * R (y k t ω) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
    have hmap : ∫ ω, S (y k 0 ω) * (P_η t).integralOp R (y k 0 ω) ∂P =
        ∫ x, S x * (P_η t).integralOp R x ∂π := by
      have hm := integral_map hy0m.aemeasurable
        (hS_meas.mul ((P_η t).measurable_integralOp hR_meas)).aestronglyMeasurable (μ := P)
      rw [hinit k] at hm
      exact hm.symm
    rw [hcomm, hdis]
    simp_rw [← Kernel.integralOp_apply]
    rw [hmap, inner_lp_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hs_ae, hrep t ht.1] with x hxS hxR
    rw [hxS, hxR]
  have hsum : ∫ ω, ttcfEstimator K R S T (fun k t ↦ y k t ω) ∂P =
      ∫ t in (0 : ℝ)..T, ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ := by
    simp only [ttcfEstimator_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hk_int k]
    simp_rw [hk_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    field_simp
  have hsg := ttcf_semigroup_eq π T_η s_lp hη hadj r_lp hT
  have hR0 : ∫ x, (r_lp : X → ℝ) x ∂π = ∫ x, R x ∂π := integral_congr_ae hr_ae
  exact ⟨hsum, by rw [hsum, ← hsg, hR0]⟩

/-- **Asymptotic unbiasedness of `ttcfEstimator` for any fixed $\eta \ne 0$**:
as $T \to +\infty$, $\mathbb{E}[\widehat{A}^{\mathrm{TTCF}}_{K, T}] \to
\frac{\mathbb{E}_{\pi_\eta}[R] - \mathbb{E}_\pi[R]}{\eta}$, capturing the full nonlinear
response at arbitrary $\eta \ne 0$. -/
theorem ttcfEstimator_asymptotically_unbiased {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {π π_η : Measure X} [IsProbabilityMeasure π]
    {P_η : ℝ → Kernel X X} {K : ℕ} (hK : 0 < K)
    {y : Fin K → ℝ → Ω → X} (hY : ∀ k : Fin K, IsMarkovTwoTimeProcess P P_η (y k))
    (hinit : ∀ k : Fin K, P.map (y k 0) = π)
    (T_η : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    {R S : X → ℝ} (hR_meas : Measurable R) (hR_bdd : ∃ M_R, ∀ x, |R x| ≤ M_R)
    (hS_meas : Measurable S) (hS_bdd : ∃ M_S, ∀ x, |S x| ≤ M_S)
    (r_lp s_lp : Lp ℝ 2 π)
    (hr_ae : (r_lp : X → ℝ) =ᵐ[π] R) (hs_ae : (s_lp : X → ℝ) =ᵐ[π] S)
    (hrep : ∀ s : ℝ, 0 ≤ s → ((T_η.realOperator s r_lp : Lp ℝ 2 π) : X → ℝ) =ᵐ[π]
      (P_η s).integralOp R)
    {η C κ : ℝ} (hη : η ≠ 0) (hκ : 0 < κ) (hS_zero : ∫ x, S x ∂π = 0)
    (hadj : ∀ φ : T_η.domain,
      ∫ x, (T_η.generator ⟨(φ : Lp ℝ 2 π), by
        rw [T_η.generator_domain]; exact φ.property⟩ : X → ℝ) x ∂π =
        η * ∫ x, (s_lp : X → ℝ) x * ((φ : Lp ℝ 2 π) : X → ℝ) x ∂π)
    (hrelax : ∀ t : ℝ, 0 ≤ t →
      ‖T_η.realOperator t r_lp - (∫ x, R x ∂π_η) •
        indicatorConstLp 2 MeasurableSet.univ (measure_ne_top π Set.univ) (1 : ℝ)‖ ≤
        C * Real.exp (-κ * t)) :
    Tendsto (fun T : ℝ ↦ ∫ ω, ttcfEstimator K R S T (fun k t ↦ y k t ω) ∂P) atTop
      (𝓝 ((∫ x, R x ∂π_η - ∫ x, R x ∂π) / η)) := by
  have hS0 : ∫ x, (s_lp : X → ℝ) x ∂π = 0 := (integral_congr_ae hs_ae).trans hS_zero
  have hR0 : ∫ x, (r_lp : X → ℝ) x ∂π = ∫ x, R x ∂π := integral_congr_ae hr_ae
  have hinf := ttcf_infinite_horizon_of_exp_decay π T_η s_lp r_lp hη hκ hS0 hadj hrelax
  rw [hR0] at hinf
  have hlim_int : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ⟪s_lp, T_η.realOperator t r_lp⟫_ℝ)
      atTop (𝓝 ((∫ x, R x ∂π_η - ∫ x, R x ∂π) / η)) := by
    rw [hinf.2.2]
    exact intervalIntegral_tendsto_integral_Ioi 0 hinf.1 tendsto_id
  refine hlim_int.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (ttcfEstimator_expectation_eq hK hY hinit T_η hR_meas hR_bdd hS_meas hS_bdd r_lp s_lp
    hr_ae hs_ae hrep hη hadj hT).1.symm

end TTCF

end Papers.arxiv_2605_10507
