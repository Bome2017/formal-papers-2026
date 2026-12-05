module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14947.TargetRegularity
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Similarity

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Closed-Loop Semigroup, Exponential Decay, and Impedance Asymptotics

Constructs the exponentially shifted target semigroup and the conjugated closed-loop
$C_0$-semigroup on `ChainStateSpace c₀ hc₀`, establishes existence and uniqueness of mild and
classical solutions together with the exponential decay estimate \eqref{eq:ratedecay}, and
proves the supporting static-equilibrium uniqueness (`sec:idea`) and impedance/amplification
bounds (`rem:impedance`).

## Main declarations

- `targetDampedSemigroup`, `norm_targetDampedSemigroup_apply`,
  `targetDampedSemigroup_generator`: exponentially shifted target semigroup $e^{-\lambda t} U(t)$
  with exact norm decay $N_\psi(t) = e^{-\lambda t} N_\psi(0)$ and generator $\mathcal{A} -
  \lambda I$.
- `closedLoopSemigroup`, `closedLoopGen`, `mem_closedLoopGen_domain_iff`,
  `closedLoopGen_apply`: closed-loop $C_0$-semigroup
  $\mathcal{T}_\lambda^{\mathrm{aug},-1} (e^{-\lambda t} U(t)) \mathcal{T}_\lambda^{\mathrm{aug}}$
  and its infinitesimal generator.
- `closedLoopDecayConst`, `one_le_closedLoopDecayConst`, `norm_closedLoopSemigroup_le`,
  `isMildSolution_closedLoop`, `isMildSolution_closedLoop_unique`,
  `isClassicalSolution_closedLoop`, `isClassicalSolution_closedLoop_unique`,
  `isMildSolution_closedLoop_decay`, `isClassicalSolution_closedLoop_decay`,
  `disp_decay_of_isMildSolution`: well-posedness and exponential decay \eqref{eq:ratedecay}.
- `static_equilibrium_unique`, `tendsto_tanh_two_mul_atTop`,
  `exp_two_mul_abs_le_opNorm_backstepTransform`, `exp_four_mul_abs_le_backstepCondConst`:
  static-equilibrium uniqueness (`sec:idea`) and Remark `rem:impedance` asymptotics.

## Source correspondence

- `\label{eq:goal}`, `\label{eq:goalbc}`, `sec:idea`: `static_equilibrium_unique`.
- `\label{thm:rapid}`, `\label{eq:ratedecay}`: `targetDampedSemigroup`, `closedLoopSemigroup`,
  `closedLoopGen`, `isMildSolution_closedLoop`, `isMildSolution_closedLoop_unique`,
  `isClassicalSolution_closedLoop`, `isClassicalSolution_closedLoop_unique`,
  `isMildSolution_closedLoop_decay`, `isClassicalSolution_closedLoop_decay`.
- `\label{rem:impedance}`: `tendsto_tanh_two_mul_atTop`,
  `exp_two_mul_abs_le_opNorm_backstepTransform`, `exp_four_mul_abs_le_backstepCondConst`.

-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction Interval

namespace Papers.arxiv_2609_14947

/-! ### Section 1: Exponentially Shifted Target Semigroup -/

section TargetAndClosedLoopSemigroup

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

/-- Target damped $C_0$-semigroup $S_\lambda^{\mathrm{tgt}}(t) = e^{-\lambda t} U(t)$ on
`ChainStateSpace c₀ hc₀`, corresponding to $\psi(x, t) = e^{-\lambda t}\varphi(x, t)$
(`thm:rapid`, `chain05.tex:444-448`). -/
def targetDampedSemigroup (lam : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (ChainStateSpace c₀ hc₀) :=
  (targetConservativeGroup c₀ hc₀).toSemigroup.expShift lam

theorem targetDampedSemigroup_realOperator_of_nonneg (lam : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : ChainStateSpace c₀ hc₀) :
    (targetDampedSemigroup c₀ hc₀ lam).realOperator t z =
      Real.exp (-(lam * t)) • targetConservativeGroup c₀ hc₀ t z := by
  unfold targetDampedSemigroup
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg
      _ lam t ht,
    DFunLike.congr_fun
      ((targetConservativeGroup c₀ hc₀).toSemigroup_realOperator_of_nonneg ht) z]

/-- Exact target norm decay $N_\psi(t) = e^{-\lambda t} N_\psi(0)$ along `targetDampedSemigroup`
(`chain05.tex:448`, `chain05.tex:564`). -/
theorem norm_targetDampedSemigroup_apply (lam : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : ChainStateSpace c₀ hc₀) :
    ‖(targetDampedSemigroup c₀ hc₀ lam).realOperator t z‖ = Real.exp (-lam * t) * ‖z‖ := by
  rw [targetDampedSemigroup_realOperator_of_nonneg c₀ hc₀ lam ht z, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_targetConservativeGroup_apply, neg_mul]

/-- The target damped semigroup has exponential growth bound `(-λ, 1)`. -/
theorem targetDampedSemigroup_hasGrowthBound (lam : ℝ) :
    (targetDampedSemigroup c₀ hc₀ lam).HasGrowthBound (-lam) 1 := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl
    fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [norm_targetDampedSemigroup_apply c₀ hc₀ lam ht z, one_mul]

/-- The generator of `targetDampedSemigroup` is `targetWaveGen - λ I` (`thm:rapid`). -/
theorem targetDampedSemigroup_generator (lam : ℝ) :
    (targetDampedSemigroup c₀ hc₀ lam).generator =
      LinearPMap.subScalar (targetWaveGen c₀ hc₀) lam := by
  unfold targetDampedSemigroup
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift,
    ← TauCeti.Semigroups.StronglyContinuousGroup.generator_def,
    targetConservativeGroup_generator]

theorem mem_targetDampedSemigroup_domain_iff (lam : ℝ) {z : ChainStateSpace c₀ hc₀} :
    z ∈ (targetDampedSemigroup c₀ hc₀ lam).domain ↔ z ∈ (targetWaveGen c₀ hc₀).domain := by
  rw [← (targetDampedSemigroup c₀ hc₀ lam).generator_domain,
    targetDampedSemigroup_generator, LinearPMap.subScalar_domain]

theorem targetDampedSemigroup_generator_apply (lam : ℝ)
    (z : (targetDampedSemigroup c₀ hc₀ lam).generator.domain) :
    (targetDampedSemigroup c₀ hc₀ lam).generator z =
      targetWaveGen c₀ hc₀ ⟨(z : ChainStateSpace c₀ hc₀), by
        have hz : (z : ChainStateSpace c₀ hc₀) ∈ (targetDampedSemigroup c₀ hc₀ lam).domain := by
          rw [← (targetDampedSemigroup c₀ hc₀ lam).generator_domain]; exact z.2
        exact (mem_targetDampedSemigroup_domain_iff c₀ hc₀ lam).mp hz⟩ -
      lam • (z : ChainStateSpace c₀ hc₀) := by
  have hz_mem : (z : ChainStateSpace c₀ hc₀) ∈
      (LinearPMap.subScalar (targetWaveGen c₀ hc₀) lam).domain := by
    rw [← targetDampedSemigroup_generator c₀ hc₀ lam]; exact z.2
  have heq := LinearPMap.congr_fun (targetDampedSemigroup_generator c₀ hc₀ lam) z.2 hz_mem
  rw [show z = ⟨(z : ChainStateSpace c₀ hc₀), z.2⟩ from rfl, heq, LinearPMap.subScalar_apply]

/-! ### Section 2: Conjugated Closed-Loop Semigroup and Cauchy Problem (`thm:rapid`) -/

/-- Closed-loop $C_0$-semigroup $S_\lambda^{\mathrm{cl}}(t) =
\mathcal{T}_\lambda^{\mathrm{aug},-1} S_\lambda^{\mathrm{tgt}}(t)
\mathcal{T}_\lambda^{\mathrm{aug}}$ on `ChainStateSpace c₀ hc₀` (`thm:rapid`). -/
def closedLoopSemigroup (lam : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (ChainStateSpace c₀ hc₀) :=
  (targetDampedSemigroup c₀ hc₀ lam).similar (augmentedBackstepEquiv c₀ hc₀ lam).symm

/-- Infinitesimal generator of the closed-loop heavy-chain semigroup (`thm:rapid`). -/
def closedLoopGen (lam : ℝ) :
    ChainStateSpace c₀ hc₀ →ₗ.[ℝ] ChainStateSpace c₀ hc₀ :=
  (closedLoopSemigroup c₀ hc₀ lam).generator

theorem closedLoopSemigroup_realOperator_apply (lam t : ℝ) (z : ChainStateSpace c₀ hc₀) :
    (closedLoopSemigroup c₀ hc₀ lam).realOperator t z =
      (augmentedBackstepEquiv c₀ hc₀ lam).symm
        ((targetDampedSemigroup c₀ hc₀ lam).realOperator t
          (augmentedBackstepEquiv c₀ hc₀ lam z)) := by
  unfold closedLoopSemigroup
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_realOperator_apply,
    ContinuousLinearEquiv.symm_symm]

/-- Domain equivalence: $z \in D(\mathcal{A}_\lambda^{\mathrm{cl}})$ iff
$\mathcal{T}_\lambda^{\mathrm{aug}} z \in D(\mathcal{A})$ (`thm:rapid`). -/
theorem mem_closedLoopGen_domain_iff (lam : ℝ) {z : ChainStateSpace c₀ hc₀} :
    z ∈ (closedLoopGen c₀ hc₀ lam).domain ↔
      augmentedBackstepEquiv c₀ hc₀ lam z ∈ (targetWaveGen c₀ hc₀).domain := by
  unfold closedLoopGen closedLoopSemigroup
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff,
    ContinuousLinearEquiv.symm_symm, mem_targetDampedSemigroup_domain_iff]

/-- Generator action $\mathcal{A}_\lambda^{\mathrm{cl}} z =
\mathcal{T}_\lambda^{\mathrm{aug},-1}(\mathcal{A}(\mathcal{T}_\lambda^{\mathrm{aug}} z)) -
\lambda z$ for $z \in D(\mathcal{A}_\lambda^{\mathrm{cl}})$ (`thm:rapid`). -/
theorem closedLoopGen_apply (lam : ℝ) (z : (closedLoopGen c₀ hc₀ lam).domain) :
    closedLoopGen c₀ hc₀ lam z =
      (augmentedBackstepEquiv c₀ hc₀ lam).symm
          (targetWaveGen c₀ hc₀ ⟨augmentedBackstepEquiv c₀ hc₀ lam z,
            (mem_closedLoopGen_domain_iff c₀ hc₀ lam).mp z.2⟩) -
        lam • (z : ChainStateSpace c₀ hc₀) := by
  let T := augmentedBackstepEquiv c₀ hc₀ lam
  let S := targetDampedSemigroup c₀ hc₀ lam
  have hz_sim : (z : ChainStateSpace c₀ hc₀) ∈ (S.similar T.symm).domain := by
    rw [← (S.similar T.symm).generator_domain]; exact z.2
  have hsim := S.similar_generator_apply T.symm hz_sim
  have hTz : T (z : ChainStateSpace c₀ hc₀) ∈ S.domain := by
    simpa [T, S, mem_targetDampedSemigroup_domain_iff] using
      (mem_closedLoopGen_domain_iff c₀ hc₀ lam).mp z.2
  have hSgen := targetDampedSemigroup_generator_apply c₀ hc₀ lam
    ⟨T z, by rw [S.generator_domain]; exact hTz⟩
  have hsub : (⟨T.symm.symm (z : ChainStateSpace c₀ hc₀), by
      rw [S.generator_domain]; exact (S.mem_similar_domain_iff T.symm z).mp hz_sim⟩ :
      S.generator.domain) = ⟨T z, by rw [S.generator_domain]; exact hTz⟩ := by
    ext1; exact ContinuousLinearEquiv.symm_symm_apply T z
  have heq_gen : (S.similar T.symm).generator z =
      (S.similar T.symm).generator ⟨(z : ChainStateSpace c₀ hc₀), by
        rw [(S.similar T.symm).generator_domain]; exact hz_sim⟩ := rfl
  change (S.similar T.symm).generator z = _
  rw [heq_gen, hsim, hsub, hSgen, map_sub, map_smul]
  have hid : T.symm (T (z : ChainStateSpace c₀ hc₀)) = z := T.symm_apply_apply _
  have heq_dom : (⟨T z, by
      have hz' : T z ∈ S.domain := hTz
      exact (mem_targetDampedSemigroup_domain_iff c₀ hc₀ lam).mp hz'⟩ :
      (targetWaveGen c₀ hc₀).domain) =
      ⟨T z, (mem_closedLoopGen_domain_iff c₀ hc₀ lam).mp z.2⟩ := rfl
  rw [hid, heq_dom]

/-- Closed-loop exponential-decay prefactor
$M_{\lambda, c_0} = \|\mathcal{T}_\lambda^{\mathrm{aug},-1}\| \,
\|\mathcal{T}_\lambda^{\mathrm{aug}}\| \ge 1$ (`thm:rapid`, \eqref{eq:ratedecay}). -/
@[expose] def closedLoopDecayConst (lam : ℝ) : ℝ :=
  ‖(augmentedBackstepEquiv c₀ hc₀ lam).symm.toContinuousLinearMap‖ *
    ‖(augmentedBackstepEquiv c₀ hc₀ lam).toContinuousLinearMap‖

theorem closedLoopDecayConst_def (lam : ℝ) :
    closedLoopDecayConst c₀ hc₀ lam =
      ‖(augmentedBackstepEquiv c₀ hc₀ lam).symm.toContinuousLinearMap‖ *
        ‖(augmentedBackstepEquiv c₀ hc₀ lam).toContinuousLinearMap‖ := rfl

/-- The prefactor satisfies $M_{\lambda, c_0} \ge 1$ (`thm:rapid`). -/
theorem one_le_closedLoopDecayConst (lam : ℝ) :
    1 ≤ closedLoopDecayConst c₀ hc₀ lam := by
  let T := augmentedBackstepEquiv c₀ hc₀ lam
  let z₀ : ChainStateSpace c₀ hc₀ := besselEigenChainState c₀ hc₀ 0
  have hz₀_pos : 0 < ‖z₀‖ := by
    rw [norm_pos_iff]
    intro h0
    have htr := congrArg (fun z : ChainStateSpace c₀ hc₀ ↦ chainVTrace c₀ hc₀ z.fst) h0
    rw [chainVTrace_besselEigenChainState, mul_zero] at htr
    change Real.besselI 0 0 = chainVTrace c₀ hc₀ (0 : ChainV c₀ hc₀) at htr
    rw [map_zero, Real.besselI_zero, ite_eq_left rfl] at htr
    exact one_ne_zero htr
  have hid : ‖z₀‖ ≤ (‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖) * ‖z₀‖ := by
    calc ‖z₀‖ = ‖T.symm (T z₀)‖ := by rw [T.symm_apply_apply]
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T z₀‖ :=
          T.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * (‖T.toContinuousLinearMap‖ * ‖z₀‖) :=
          mul_le_mul_of_nonneg_left (T.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)
      _ = (‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖) * ‖z₀‖ := by ring
  rw [← closedLoopDecayConst_def] at hid
  exact (le_mul_iff_one_le_left hz₀_pos).mp hid

/-- Operator-orbit exponential decay \eqref{eq:ratedecay} along `closedLoopSemigroup`:
$\|S_\lambda^{\mathrm{cl}}(t) z\| \le M_{\lambda, c_0} e^{-\lambda t} \|z\|$ for all $t \ge 0$. -/
theorem norm_closedLoopSemigroup_le (lam : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : ChainStateSpace c₀ hc₀) :
    ‖(closedLoopSemigroup c₀ hc₀ lam).realOperator t z‖ ≤
      closedLoopDecayConst c₀ hc₀ lam * Real.exp (-lam * t) * ‖z‖ := by
  let T := augmentedBackstepEquiv c₀ hc₀ lam
  calc ‖(closedLoopSemigroup c₀ hc₀ lam).realOperator t z‖
      = ‖T.symm ((targetDampedSemigroup c₀ hc₀ lam).realOperator t (T z))‖ := by
          rw [closedLoopSemigroup_realOperator_apply]
    _ ≤ ‖T.symm.toContinuousLinearMap‖ *
          ‖(targetDampedSemigroup c₀ hc₀ lam).realOperator t (T z)‖ :=
          T.symm.toContinuousLinearMap.le_opNorm _
    _ = ‖T.symm.toContinuousLinearMap‖ * (Real.exp (-lam * t) * ‖T z‖) := by
          rw [norm_targetDampedSemigroup_apply c₀ hc₀ lam ht]
    _ ≤ ‖T.symm.toContinuousLinearMap‖ *
          (Real.exp (-lam * t) * (‖T.toContinuousLinearMap‖ * ‖z‖)) := by
          gcongr
          exact T.toContinuousLinearMap.le_opNorm z
    _ = closedLoopDecayConst c₀ hc₀ lam * Real.exp (-lam * t) * ‖z‖ := by
          rw [closedLoopDecayConst_def]; ring

/-- Exponential growth bound `(-λ, M_{λ, c₀})` for `closedLoopSemigroup`. -/
theorem closedLoopSemigroup_hasGrowthBound (lam : ℝ) :
    (closedLoopSemigroup c₀ hc₀ lam).HasGrowthBound (-lam) (closedLoopDecayConst c₀ hc₀ lam) := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound
    (one_le_closedLoopDecayConst c₀ hc₀ lam) fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (zero_le_one.trans (one_le_closedLoopDecayConst c₀ hc₀ lam))
      (Real.exp_pos _).le) fun z ↦ ?_
  exact norm_closedLoopSemigroup_le c₀ hc₀ lam ht z

/-- Mild solution existence for every initial state in `ChainStateSpace c₀ hc₀` (`thm:rapid`). -/
theorem isMildSolution_closedLoop (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    TauCeti.Semigroups.IsMildSolution (closedLoopGen c₀ hc₀ lam) z
      (fun t ↦ (closedLoopSemigroup c₀ hc₀ lam).realOperator t z) :=
  (closedLoopSemigroup c₀ hc₀ lam).isMildSolution_realOperator z

/-- Uniqueness of mild solutions to the closed-loop Cauchy problem on `[0, ∞)` (`thm:rapid`). -/
theorem isMildSolution_closedLoop_unique (lam : ℝ) {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsMildSolution (closedLoopGen c₀ hc₀ lam) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = (closedLoopSemigroup c₀ hc₀ lam).realOperator t z :=
  hu.eq_realOperator ht

/-- Classical solution existence for every initial state in `D(closedLoopGen)` (`thm:rapid`). -/
theorem isClassicalSolution_closedLoop (lam : ℝ)
    (z : (closedLoopGen c₀ hc₀ lam).domain) :
    TauCeti.Semigroups.IsClassicalSolution (closedLoopGen c₀ hc₀ lam)
      (z : ChainStateSpace c₀ hc₀)
      (fun t ↦ (closedLoopSemigroup c₀ hc₀ lam).realOperator t (z : ChainStateSpace c₀ hc₀)) :=
  (closedLoopSemigroup c₀ hc₀ lam).isClassicalSolution_realOperator
    ⟨(z : ChainStateSpace c₀ hc₀), by
      rw [← (closedLoopSemigroup c₀ hc₀ lam).generator_domain]; exact z.2⟩

/-- Uniqueness of classical solutions to the closed-loop Cauchy problem on `[0, ∞)`
(`thm:rapid`). -/
theorem isClassicalSolution_closedLoop_unique (lam : ℝ) {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsClassicalSolution (closedLoopGen c₀ hc₀ lam) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = (closedLoopSemigroup c₀ hc₀ lam).realOperator t z :=
  hu.eq_realOperator ht

/-- Exponential decay \eqref{eq:ratedecay} for every mild solution of the closed loop
(`thm:rapid`): $\|(u, u_t)(t)\| \le M_{\lambda, c_0} e^{-\lambda t} \|(u, u_t)(0)\|$. -/
theorem isMildSolution_closedLoop_decay (lam : ℝ) {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsMildSolution (closedLoopGen c₀ hc₀ lam) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ≤ closedLoopDecayConst c₀ hc₀ lam * Real.exp (-lam * t) * ‖u 0‖ := by
  rw [isMildSolution_closedLoop_unique c₀ hc₀ lam hu ht, hu.apply_zero]
  exact norm_closedLoopSemigroup_le c₀ hc₀ lam ht z

/-- Exponential decay \eqref{eq:ratedecay} for every classical solution of the closed loop
(`thm:rapid`). -/
theorem isClassicalSolution_closedLoop_decay (lam : ℝ) {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsClassicalSolution (closedLoopGen c₀ hc₀ lam) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ≤ closedLoopDecayConst c₀ hc₀ lam * Real.exp (-lam * t) * ‖u 0‖ := by
  rw [isClassicalSolution_closedLoop_unique c₀ hc₀ lam hu ht, hu.apply_zero]
  exact norm_closedLoopSemigroup_le c₀ hc₀ lam ht z

/-- Exponential decay of the $L^2(0, 1)$ displacement along any mild closed-loop solution via the
Poincaré bound \eqref{eq:poincare} (`chain05.tex:564`). -/
theorem disp_decay_of_isMildSolution (lam : ℝ) {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsMildSolution (closedLoopGen c₀ hc₀ lam) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖chainVToL2 c₀ hc₀ (u t).fst‖ ≤
      √2 * (1 + 1 / √c₀) * closedLoopDecayConst c₀ hc₀ lam * Real.exp (-lam * t) * ‖u 0‖ := by
  have hpoin := poincare_bound c₀ hc₀ (u t).fst
  have hnorm_sq := norm_sq_chainStateSpace c₀ hc₀ (u t)
  have hg_le : ‖chainVGrad c₀ hc₀ (u t).fst‖ ≤ ‖u t‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖(u t).snd‖, mul_nonneg hc₀.le (sq_nonneg (chainVTrace c₀ hc₀
        (u t).fst))])
  have htr_le : |chainVTrace c₀ hc₀ (u t).fst| ≤ (1 / √c₀) * ‖u t‖ := by
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs, mul_pow, one_div_pow, Real.sq_sqrt hc₀.le, one_div_mul_eq_div, le_div_iff₀ hc₀]
    nlinarith [sq_nonneg ‖chainVGrad c₀ hc₀ (u t).fst‖, sq_nonneg ‖(u t).snd‖]
  have hdisp_le : ‖chainVToL2 c₀ hc₀ (u t).fst‖ ≤ √2 * (1 + 1 / √c₀) * ‖u t‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have htr_sq : (chainVTrace c₀ hc₀ (u t).fst) ^ 2 ≤ (1 / √c₀ * ‖u t‖) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htr_le 2
    have hg_sq : ‖chainVGrad c₀ hc₀ (u t).fst‖ ^ 2 ≤ ‖u t‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg_le 2
    have hcross : 0 ≤ 2 * (1 / √c₀) * ‖u t‖ ^ 2 := by positivity
    nlinarith [hpoin, htr_sq, hg_sq, hcross, show (1 + 1 / √c₀) ^ 2 * ‖u t‖ ^ 2 =
      ‖u t‖ ^ 2 + 2 * (1 / √c₀) * ‖u t‖ ^ 2 + (1 / √c₀ * ‖u t‖) ^ 2 by ring]
  calc ‖chainVToL2 c₀ hc₀ (u t).fst‖
      ≤ √2 * (1 + 1 / √c₀) * ‖u t‖ := hdisp_le
    _ ≤ √2 * (1 + 1 / √c₀) * (closedLoopDecayConst c₀ hc₀ lam * Real.exp (-lam * t) * ‖u 0‖) :=
        mul_le_mul_of_nonneg_left (isMildSolution_closedLoop_decay c₀ hc₀ lam hu ht)
          (by positivity)
    _ = √2 * (1 + 1 / √c₀) * closedLoopDecayConst c₀ hc₀ lam * Real.exp (-lam * t) * ‖u 0‖ := by
        ring

end TargetAndClosedLoopSemigroup

/-! ### Section 3: Static Equilibrium Uniqueness (`sec:idea`) and Remark `rem:impedance` -/

/-- Static equilibrium uniqueness (`sec:idea`, `chain05.tex:92`): for $\lambda > 0$ and $c_0 > 0$,
the function $u(x) = c\,I_0(2\lambda\sqrt{x})$ solves $(x u_x)_x = \lambda^2 u$ on $(0, 1)$ with
$\lim_{x\to 0^+} x u_x(x) = 0$; imposing the spring boundary condition $u_x(1) = -c_0 u(1)$ forces
$c[\lambda I_1(2\lambda) + c_0 I_0(2\lambda)] = 0$, hence $c = 0$. -/
theorem static_equilibrium_unique {c₀ lam c : ℝ} (hc₀ : 0 < c₀) (hlam : 0 < lam) :
    let u : ℝ → ℝ := fun x ↦ c * Real.besselI 0 (2 * lam * √x)
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun t ↦ t * deriv u t) x = lam ^ 2 * u x) ∧
    Tendsto (fun x ↦ x * deriv u x) (𝓝[>] 0) (𝓝 0) ∧
    (derivWithin u (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * u 1 → c = 0) := by
  intro u
  have hu_deriv : ∀ {x : ℝ}, 0 < x →
      HasDerivAt u (c * lam / √x * Real.besselI 1 (2 * lam * √x)) x := fun {x} hx ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * lam * √t) (lam / √x) x := by
      have hsq := (Real.hasDerivAt_sqrt hx.ne').const_mul (2 * lam)
      refine hsq.congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hx).ne']
    have hbi := Real.hasDerivAt_besselI_int 0 (2 * lam * √x)
    rw [Int.cast_zero, zero_sub, zero_add, show Real.besselI (-1) (2 * lam * √x) =
        Real.besselI 1 (2 * lam * √x) by simpa using Real.besselI_neg_int 1 (2 * lam * √x),
      add_self_div_two] at hbi
    exact ((hbi.comp x harg).const_mul c).congr_deriv (by ring)
  have hq_eq : ∀ {x : ℝ}, 0 < x → x * deriv u x = c * lam * √x * Real.besselI 1 (2 * lam * √x) :=
    fun {x} hx ↦ by
      have hsq_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      calc x * deriv u x
          = (√x * √x) * (c * lam / √x * Real.besselI 1 (2 * lam * √x)) := by
            rw [Real.mul_self_sqrt hx.le, (hu_deriv hx).deriv]
        _ = c * lam * √x * Real.besselI 1 (2 * lam * √x) := by field_simp [hsq_ne]
  refine ⟨fun x hx ↦ ?_, ?_, fun hbc ↦ ?_⟩
  · have hflux_ev : (fun t ↦ t * deriv u t) =ᶠ[𝓝 x]
        fun t ↦ c * lam * √t * Real.besselI 1 (2 * lam * √t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact hq_eq ht.1
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * lam * √t) (lam / √x) x := by
      have hsq := (Real.hasDerivAt_sqrt hx.1.ne').const_mul (2 * lam)
      refine hsq.congr_deriv ?_; field_simp [(Real.sqrt_pos.mpr hx.1).ne']
    have hbi1 := Real.hasDerivAt_besselI_int 1 (2 * lam * √x)
    rw [Int.cast_one] at hbi1
    have hrec := Real.two_mul_self_mul_besselI (1 : ℝ) (2 * lam * √x)
    simp only [sub_self, mul_one, show (1 : ℝ) + 1 = 2 by norm_num] at hrec
    have hd_rbi : HasDerivAt (fun t ↦ √t * Real.besselI 1 (2 * lam * √t))
        (lam * Real.besselI 0 (2 * lam * √x)) x := by
      have hd1 := Real.hasDerivAt_sqrt hx.1.ne'
      have hd2 := hbi1.comp x harg
      refine (hd1.mul hd2).congr_deriv ?_
      change _ / _ * Real.besselI 1 (2 * lam * √x) + _ = _
      simp only [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
      rw [show 2 * lam * √x = 2 * √x * lam by ring] at hrec
      field_simp [(Real.sqrt_pos.mpr hx.1).ne']; linarith
    rw [hflux_ev.deriv_eq, show (fun t ↦ c * lam * √t * Real.besselI 1 (2 * lam * √t)) =
        fun t ↦ (c * lam) * (√t * Real.besselI 1 (2 * lam * √t)) from funext fun _ ↦ by ring,
      (hd_rbi.const_mul (c * lam)).deriv]
    dsimp [u]; ring
  · have hev : (fun x ↦ x * deriv u x) =ᶠ[𝓝[>] 0]
        fun x ↦ c * lam * √x * Real.besselI 1 (2 * lam * √x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hq_eq hx
    have hbi_cont : Continuous fun x : ℝ ↦ Real.besselI 1 (2 * lam * √x) := by
      have hc : Continuous fun x : ℝ ↦ Real.besselI ((1 : ℤ) : ℝ) (2 * lam * √x) :=
        (Real.contDiff_besselI_int 1).continuous.comp (continuous_const.mul Real.continuous_sqrt)
      simpa using hc
    have hcont : Continuous (fun x : ℝ ↦ c * lam * √x * Real.besselI 1 (2 * lam * √x)) :=
      (continuous_const.mul Real.continuous_sqrt).mul hbi_cont
    have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [Real.sqrt_zero] using h0.congr' hev.symm
  · have hdw : derivWithin u (Set.Ioc (0 : ℝ) 1) 1 = c * lam * Real.besselI 1 (2 * lam) := by
      have hd1 := (hu_deriv zero_lt_one).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ioc 0 1 1 ⟨zero_lt_one, le_rfl⟩)
      simpa using hd1
    have hprod : c * (lam * Real.besselI 1 (2 * lam) + c₀ * Real.besselI 0 (2 * lam)) = 0 := by
      dsimp [u] at hbc
      rw [hdw, Real.sqrt_one, mul_one] at hbc
      linarith
    have hpos_i1 : 0 < Real.besselI 1 (2 * lam) :=
      Real.besselI_pos (by norm_num) (by positivity)
    have hpos_i0 : 0 < Real.besselI 0 (2 * lam) := Real.besselI_zero_left_pos (2 * lam)
    have hpos_sum : lam * Real.besselI 1 (2 * lam) + c₀ * Real.besselI 0 (2 * lam) ≠ 0 := by
      positivity
    exact (mul_eq_zero.mp hprod).resolve_right hpos_sum

/-- Limit of the collocated mismatched-impedance gain $\tanh(2\lambda) \to 1$ as
$\lambda \to +\infty$ (`rem:impedance`, `chain05.tex:450`). -/
theorem tendsto_tanh_two_mul_atTop :
    Tendsto (fun lam : ℝ ↦ Real.tanh (2 * lam)) atTop (𝓝 1) := by
  have he4 : Tendsto (fun lam : ℝ ↦ Real.exp (-4 * lam)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hlim : Tendsto (fun lam : ℝ ↦ (1 - Real.exp (-4 * lam)) / (1 + Real.exp (-4 * lam)))
      atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub he4
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add he4
    have h12 := h1.div h2 (by norm_num)
    rw [sub_zero, add_zero, div_one] at h12
    exact h12
  refine hlim.congr' (Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hmul : Real.exp (2 * lam) * Real.exp (-4 * lam) = Real.exp (-2 * lam) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden : (Real.exp (2 * lam) + Real.exp (-(2 * lam))) / 2 ≠ 0 := by positivity
  have hden2 : 1 + Real.exp (-4 * lam) ≠ 0 := by positivity
  rw [div_eq_div_iff hden2 hden, show -(2 * lam) = -2 * lam by ring]
  linear_combination -hmul

private lemma backstepTransform_localized_lower_bound (lam C₀ : ℝ) (hC₀pos : 0 < C₀)
    (hC₀ : ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
      |kernelXX lam xh yh| + |kernelXY lam xh yh| +
        |kernelYX lam xh yh| + |kernelYY lam xh yh| ≤ C₀ * Real.sqrt (yh / xh))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 2) :
    Real.exp (2 * lam - |lam| * δ) * (1 - C₀ * δ) ≤ ‖backstepTransform lam‖ := by
  let S : Set ℝ := Set.Ioo (2 - δ) 2
  have hS_sub : S ⊆ Set.Ioo (0 : ℝ) 2 := Set.Ioo_subset_Ioo_left (by linarith [hδ.2])
  let indFn : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hind_meas : AEStronglyMeasurable indFn μ02 :=
    (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
  have : IsFiniteMeasure μ02 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have hind_memLp : MemLp indFn 2 μ02 :=
    MemLp.of_bound hind_meas 1 (Eventually.of_forall fun y ↦ by
      dsimp [indFn]; by_cases hy : y ∈ S <;> simp [hy])
  let f : L2Riemann := hind_memLp.toLp indFn
  have hf_ae : (f : ℝ → ℝ) =ᵐ[μ02] indFn := hind_memLp.coeFn_toLp
  have hμS : μ02 S = ENNReal.ofReal δ := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hS_sub, Real.volume_Ioo]
    congr 1; ring
  have hnorm_f_sq : ‖f‖ ^ 2 = δ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ ⟪f x, f x⟫_ℝ) =ᵐ[μ02] S.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hf_ae] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]; dsimp [indFn]
      by_cases hxS : x ∈ S <;> simp [hxS]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, setIntegral_const,
      Measure.real_def, hμS, ENNReal.toReal_ofReal hδ.1.le, smul_eq_mul, mul_one]
  have hnorm_f : ‖f‖ = √δ := (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [hnorm_f_sq, Real.sq_sqrt hδ.1.le])
  let p : L2RiemannPair := WithLp.toLp 2 (f, (0 : L2Riemann))
  have hp_fst : p.fst = f := rfl
  have hp_snd : p.snd = 0 := rfl
  have hp_norm : ‖p‖ = √δ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, hp_fst, hp_snd, hnorm_f_sq, norm_zero, sq, mul_zero,
      add_zero, Real.sq_sqrt hδ.1.le]
  have hp_pos : 0 < ‖p‖ := by rw [hp_norm]; exact Real.sqrt_pos.mpr hδ.1
  let Tp := (backstepTransform lam p).fst
  have hTp_ae : (Tp : ℝ → ℝ) =ᵐ[μ02] fun xh ↦
      Real.exp (lam * xh) * (f xh - (volterraOpXX lam f xh + volterraOpXY lam 0 xh)) := by
    have hmap : backstepTransform lam p = expMultCLM lam (p - backstepVolterraCLM lam p) :=
      backstepTransform_apply lam p
    have hTp_eq : Tp = expScalarMultCLM lam
        (f - (volterraOpXX lam f + volterraOpXY lam 0)) := by
      change (backstepTransform lam p).fst = _
      rw [hmap, expMultCLM_apply, backstepVolterraCLM_apply, hp_fst, hp_snd]
      rfl
    rw [hTp_eq]
    filter_upwards [expScalarMultCLM_ae_eq lam (f - (volterraOpXX lam f + volterraOpXY lam 0)),
      Lp.coeFn_sub f (volterraOpXX lam f + volterraOpXY lam 0),
      Lp.coeFn_add (volterraOpXX lam f) (volterraOpXY lam 0)] with xh he hs ha
    rw [he, hs, Pi.sub_apply, ha, Pi.add_apply]
  have hvol_zero : (volterraOpXY lam 0 : ℝ → ℝ) =ᵐ[μ02] fun _ ↦ 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ 2 μ02
  have hvol_le : ∀ᵐ xh ∂μ02, xh ∈ S → |volterraOpXX lam f xh| ≤ C₀ * δ := by
    filter_upwards [volterraOpXX_ae_eq lam f, ae_restrict_mem measurableSet_Ioo] with xh hv hxh hxS
    rw [hv]
    have h_ae : (fun yh ↦ kernelXX lam xh yh * f yh) =ᵐ[volume.restrict (Set.Ioo 0 xh)]
        fun yh ↦ kernelXX lam xh yh * indFn yh := by
      refine ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hxh.2.le) le_rfl) ?_
      filter_upwards [hf_ae] with yh hyh; rw [hyh]
    rw [integral_congr_ae h_ae]
    have hsub : Set.Ioo (2 - δ) xh ⊆ Set.Ioo (0 : ℝ) xh :=
      Set.Ioo_subset_Ioo_left (by linarith [hδ.2])
    have hk_bd : ∀ yh ∈ Set.Ioo (0 : ℝ) xh, ‖kernelXX lam xh yh * indFn yh‖ ≤ C₀ :=
      fun yh hyh ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hk := hC₀ xh yh hxh.1 hxh.2.le hyh.1.le hyh.2.le
        have hk_le : |kernelXX lam xh yh| ≤ C₀ := by
          have hsq : √(yh / xh) ≤ 1 := by
            simpa using Real.sqrt_le_sqrt ((div_le_one hxh.1).mpr hyh.2.le)
          calc |kernelXX lam xh yh|
              ≤ |kernelXX lam xh yh| + |kernelXY lam xh yh| +
                  |kernelYX lam xh yh| + |kernelYY lam xh yh| := by
                    linarith [abs_nonneg (kernelXY lam xh yh), abs_nonneg (kernelYX lam xh yh),
                      abs_nonneg (kernelYY lam xh yh)]
            _ ≤ C₀ * √(yh / xh) := hk
            _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hsq hC₀pos.le
            _ = C₀ := mul_one C₀
        have hind_le : |indFn yh| ≤ 1 := by
          dsimp [indFn]; by_cases hyS : yh ∈ S <;> simp [hyS]
        simpa using mul_le_mul hk_le hind_le (abs_nonneg _) hC₀pos.le
    have hint_dom : IntegrableOn (fun _ : ℝ ↦ C₀) (Set.Ioo (2 - δ) xh) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    have hint_k : IntegrableOn (fun yh ↦ kernelXX lam xh yh * indFn yh)
        (Set.Ioo (0 : ℝ) xh) volume := by
      have hk_cont : ContinuousOn (kernelXX lam xh) (Set.Ioo (0 : ℝ) xh) :=
        ((kernel_contDiffOn lam).1.continuousOn).comp (continuousOn_const.prodMk continuousOn_id)
          fun yh hyh ↦ ⟨hxh.1, hyh.1⟩
      have hint_dom_full : IntegrableOn (fun _ : ℝ ↦ C₀) (Set.Ioo (0 : ℝ) xh) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      refine hint_dom_full.mono' ?_ ?_
      · exact (hk_cont.aestronglyMeasurable measurableSet_Ioo).mul
          (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with yh hyh
        exact hk_bd yh hyh
    have hsplit : (∫ yh in Set.Ioo (0 : ℝ) xh, kernelXX lam xh yh * indFn yh) =
        ∫ yh in Set.Ioo (2 - δ) xh, kernelXX lam xh yh * indFn yh := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun yh ↦ ?_)
      by_cases hy0 : yh ∈ Set.Ioo (0 : ℝ) xh
      · by_cases hy2 : yh ∈ Set.Ioo (2 - δ) xh
        · simp [hy0, hy2]
        · have hnot : yh ∉ S := fun hyS ↦ hy2 ⟨hyS.1, hy0.2⟩
          simp [hy0, hy2, indFn, hnot]
      · have hy2 : yh ∉ Set.Ioo (2 - δ) xh := fun hy2' ↦ hy0 (hsub hy2')
        simp [hy0, hy2]
    rw [hsplit]
    calc |∫ yh in Set.Ioo (2 - δ) xh, kernelXX lam xh yh * indFn yh|
        ≤ ∫ yh in Set.Ioo (2 - δ) xh, ‖kernelXX lam xh yh * indFn yh‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (2 - δ) xh, C₀ := by
          refine integral_mono_ae ((hint_k.mono_set hsub).norm) hint_dom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with yh hyh
          exact hk_bd yh (hsub hyh)
      _ = C₀ * (xh - (2 - δ)) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith [hxS.1]), smul_eq_mul, mul_comm]
      _ ≤ C₀ * δ := mul_le_mul_of_nonneg_left (by linarith [hxS.2]) hC₀pos.le
  let E : ℝ := Real.exp (2 * lam - |lam| * δ) * max (1 - C₀ * δ) 0
  have hS_bd : ∀ᵐ xh ∂μ02, S.indicator (fun _ ↦ E ^ 2) xh ≤ ‖Tp xh‖ ^ 2 := by
    filter_upwards [hTp_ae, hf_ae, hvol_zero, hvol_le] with xh hT hfa hv0 hvx
    by_cases hxS : xh ∈ S
    · rw [Set.indicator_of_mem hxS, Real.norm_eq_abs]
      have hfx : f xh = 1 := by rw [hfa]; simp [indFn, hxS]
      have hvx' : |volterraOpXX lam f xh| ≤ C₀ * δ := hvx hxS
      have hbr : max (1 - C₀ * δ) 0 ≤ |1 - volterraOpXX lam f xh| := by
        rcases le_or_gt (1 - C₀ * δ) 0 with hle | hgt
        · rw [max_eq_right hle]; exact abs_nonneg _
        · rw [max_eq_left hgt.le]
          calc 1 - C₀ * δ ≤ 1 - |volterraOpXX lam f xh| := by linarith
            _ ≤ 1 - volterraOpXX lam f xh := by linarith [le_abs_self (volterraOpXX lam f xh)]
            _ ≤ |1 - volterraOpXX lam f xh| := le_abs_self _
      have hexp : Real.exp (2 * lam - |lam| * δ) ≤ Real.exp (lam * xh) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos2 : 0 ≤ 2 - xh := sub_nonneg.mpr hxS.2.le
        have h1 : lam * (2 - xh) ≤ |lam| * δ := calc
          lam * (2 - xh) ≤ |lam * (2 - xh)| := le_abs_self _
          _ = |lam| * (2 - xh) := by rw [abs_mul, abs_of_nonneg hpos2]
          _ ≤ |lam| * δ := mul_le_mul_of_nonneg_left (by linarith [hxS.1]) (abs_nonneg lam)
        linarith
      have hTp_ge : E ≤ |Tp xh| := by
        rw [hT, hfx, hv0, add_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hexp hbr (by positivity) (Real.exp_pos _).le
      exact pow_le_pow_left₀ (by positivity) hTp_ge 2
    · rw [Set.indicator_of_notMem hxS]; exact sq_nonneg _
  have hTp_int : Integrable (fun xh ↦ ‖Tp xh‖ ^ 2) μ02 := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp Tp).integrable_sq
  have hind_int : Integrable (S.indicator (fun _ ↦ E ^ 2)) μ02 :=
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).indicator
      measurableSet_Ioo
  have hnorm_eq : ‖Tp‖ ^ 2 = ∫ xh, ‖Tp xh‖ ^ 2 ∂μ02 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun xh ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, sq]
  have hnorm_Tp_sq : E ^ 2 * δ ≤ ‖Tp‖ ^ 2 := by
    have hint_mono := integral_mono_ae hind_int hTp_int hS_bd
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real_def, hμS,
      ENNReal.toReal_ofReal hδ.1.le, smul_eq_mul, mul_comm, ← hnorm_eq] at hint_mono
    exact hint_mono
  have hnorm_p_ge : E * √δ ≤ ‖backstepTransform lam p‖ := by
    have h1 : E * √δ ≤ ‖Tp‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by
      rw [mul_pow, Real.sq_sqrt hδ.1.le]; exact hnorm_Tp_sq)
    have h2 : ‖Tp‖ ≤ ‖backstepTransform lam p‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖(backstepTransform lam p).snd‖]
    exact h1.trans h2
  have hop : E ≤ ‖backstepTransform lam‖ := by
    have hle := hnorm_p_ge.trans ((backstepTransform lam).le_opNorm p)
    rw [hp_norm] at hle
    exact le_of_mul_le_mul_right hle (Real.sqrt_pos.mpr hδ.1)
  calc Real.exp (2 * lam - |lam| * δ) * (1 - C₀ * δ)
      ≤ Real.exp (2 * lam - |lam| * δ) * max (1 - C₀ * δ) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
    _ = E := rfl
    _ ≤ ‖backstepTransform lam‖ := hop

private lemma exp_two_mul_le_opNorm_backstepTransform (mu : ℝ) :
    Real.exp (2 * mu) ≤ ‖backstepTransform mu‖ := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := kernel_abs_le_sqrt mu
  refine le_of_tendsto (f := fun δ : ℝ ↦ Real.exp (2 * mu - |mu| * δ) * (1 - C₀ * δ))
    (x := 𝓝[>] (0 : ℝ)) ?_ ?_
  · have hc : Continuous fun δ : ℝ ↦ Real.exp (2 * mu - |mu| * δ) * (1 - C₀ * δ) :=
      (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
        (continuous_const.sub (continuous_const.mul continuous_id))
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with δ hδ
    exact backstepTransform_localized_lower_bound mu C₀ hC₀pos hC₀ hδ

private noncomputable def riemannPairSwap : L2RiemannPair ≃ₗᵢ[ℝ] L2RiemannPair where
  toFun p := WithLp.toLp 2 (p.snd, p.fst)
  invFun p := WithLp.toLp 2 (p.snd, p.fst)
  left_inv p := by rw [WithLp.ext_iff]; rfl
  right_inv p := by rw [WithLp.ext_iff]; rfl
  map_add' p q := by rw [WithLp.ext_iff]; rfl
  map_smul' r p := by rw [WithLp.ext_iff]; rfl
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.snd‖ ^ 2 + ‖p.fst‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    ring

private lemma riemannPairSwap_radialEigenPsiLp (s : ℝ) :
    riemannPairSwap (radialEigenPsiLp s) = -radialEigenPsiLp (-s) := by
  refine WithLp.ofLp_injective 2 (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · filter_upwards [radialEigenPsiLp_snd_ae s, Lp.coeFn_neg (radialEigenPsiLp (-s)).fst,
      radialEigenPsiLp_fst_ae (-s), ae_restrict_mem measurableSet_Ioo] with r h1 hn h2 hr
    change ((radialEigenPsiLp s).snd : ℝ → ℝ) r = ((-(radialEigenPsiLp (-s)).fst : L2Riemann) :
      ℝ → ℝ) r
    rw [h1, hn, Pi.neg_apply, h2, radialEigenPsi_def, radialEigenPsi_def]
    have hb0 : Real.besselI 0 (-s * r) = Real.besselI 0 (s * r) := by
      simpa [neg_mul] using Real.besselI_int_neg 0 (s * r)
    have hb1 : Real.besselI 1 (-s * r) = -Real.besselI 1 (s * r) := by
      simpa [neg_mul] using Real.besselI_int_neg 1 (s * r)
    dsimp only; rw [hb0, hb1]; ring
  · filter_upwards [radialEigenPsiLp_fst_ae s, Lp.coeFn_neg (radialEigenPsiLp (-s)).snd,
      radialEigenPsiLp_snd_ae (-s), ae_restrict_mem measurableSet_Ioo] with r h1 hn h2 hr
    change ((radialEigenPsiLp s).fst : ℝ → ℝ) r = ((-(radialEigenPsiLp (-s)).snd : L2Riemann) :
      ℝ → ℝ) r
    rw [h1, hn, Pi.neg_apply, h2, radialEigenPsi_def, radialEigenPsi_def]
    have hb0 : Real.besselI 0 (-s * r) = Real.besselI 0 (s * r) := by
      simpa [neg_mul] using Real.besselI_int_neg 0 (s * r)
    have hb1 : Real.besselI 1 (-s * r) = -Real.besselI 1 (s * r) := by
      simpa [neg_mul] using Real.besselI_int_neg 1 (s * r)
    dsimp only; rw [hb0, hb1]; ring

private lemma backstepTransform_comp_riemannPairSwap (lam : ℝ) :
    (backstepTransform lam).comp riemannPairSwap.toContinuousLinearEquiv.toContinuousLinearMap =
      riemannPairSwap.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (backstepTransform (-lam)) := by
  refine ContinuousLinearMap.ext_on dense_span_radialEigenPsiLp ?_
  rintro _ ⟨s, rfl⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [riemannPairSwap_radialEigenPsiLp s, map_neg, backstepTransform_radialEigenPsiLp,
    backstepTransform_radialEigenPsiLp, show -s + lam = -(s + -lam) by ring,
    riemannPairSwap_radialEigenPsiLp]

private lemma opNorm_backstepTransform_neg (lam : ℝ) :
    ‖backstepTransform (-lam)‖ = ‖backstepTransform lam‖ := by
  have hle : ∀ μ : ℝ, ‖backstepTransform (-μ)‖ ≤ ‖backstepTransform μ‖ := fun μ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ ?_
    have hcomp := congrArg (fun T : L2RiemannPair →L[ℝ] L2RiemannPair ↦ T p)
      (backstepTransform_comp_riemannPairSwap μ)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcomp
    calc ‖backstepTransform (-μ) p‖
        = ‖riemannPairSwap (backstepTransform (-μ) p)‖ := (riemannPairSwap.norm_map _).symm
      _ = ‖backstepTransform μ (riemannPairSwap p)‖ := by rw [← hcomp]
      _ ≤ ‖backstepTransform μ‖ * ‖riemannPairSwap p‖ := (backstepTransform μ).le_opNorm _
      _ = ‖backstepTransform μ‖ * ‖p‖ := by rw [riemannPairSwap.norm_map]
  exact le_antisymm (hle lam) (by simpa using hle (-lam))

/-- Exponential growth lower bound $e^{2|\lambda|} \le \|\mathcal{T}_\lambda\|$ of Remark
`rem:impedance` (`chain05.tex:452`). -/
theorem exp_two_mul_abs_le_opNorm_backstepTransform (lam : ℝ) :
    Real.exp (2 * |lam|) ≤ ‖backstepTransform lam‖ := by
  rcases le_total 0 lam with h | h
  · rw [abs_of_nonneg h]
    exact exp_two_mul_le_opNorm_backstepTransform lam
  · rw [abs_of_nonpos h, ← opNorm_backstepTransform_neg lam]
    exact exp_two_mul_le_opNorm_backstepTransform (-lam)

/-- Condition-number amplification lower bound $e^{4|\lambda|} \le M_\lambda =
\|\mathcal{T}_\lambda\|\,\|\mathcal{T}_{-\lambda}\|$ of Remark `rem:impedance`. -/
theorem exp_four_mul_abs_le_backstepCondConst (lam : ℝ) :
    Real.exp (4 * |lam|) ≤ backstepCondConst lam := by
  rw [backstepCondConst_def, show (4 * |lam| : ℝ) = 2 * |lam| + 2 * |-lam| by rw [abs_neg]; ring,
    Real.exp_add]
  exact mul_le_mul (exp_two_mul_abs_le_opNorm_backstepTransform lam)
    (exp_two_mul_abs_le_opNorm_backstepTransform (-lam)) (Real.exp_pos _).le (norm_nonneg _)

end Papers.arxiv_2609_14947
