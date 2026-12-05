module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2607_16188.Asymptotics.TaylorExpansion
public import Papers.arxiv_2607_16188.Formulation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Strong Control Regime ($u^\alpha \sim O(\varepsilon^{1/2})$): Linearized PMP and LQR Optimality

Formalization of Section 3.1 (`\subsection{Strong control regime}`) of Pearson W. Miller,
*"Optimal control of symmetry-breaking dynamics near criticality"* (`arXiv:2607.16188`),
verified under standard Lean axioms (with matrix Riccati synthesis and mode coupling in
`Papers.«arxiv-2607.16188».Asymptotics.StrongRiccati`):

- **Asymptotic $O(\varepsilon^{1/2})$ PMP reduction (Eqs. 33–35)**: derivation of the linearized
  state, backward costate, stationarity, and boundary equations (`IsLinearizedStateTrajectory`,
  `IsStrongLinearizedPMP`, `strong_leading_equations_pointwise`,
  `strong_linearized_pmp_of_asymptotic_expansion`) from half-power expansions of nonlinear
  Pontryagin extremals via `r_asymptotic_expansion_order_three`,
  `fderiv_state_asymptotic_order_zero`, and `fderiv_control_asymptotic_order_zero`.
- **Linearized LQR optimality and uniqueness**: exact quadratic Bolza cost-gap identity
  (`IsStrongLinearizedPMP.bolzaObjective_sub_eq`), global optimality among continuous and
  piecewise-admissible linearized processes (`IsStrongLinearizedPMP.bolzaObjective_le`,
  `IsStrongLinearizedPMP.bolzaCost_le_piecewise`), and uniqueness of the optimal control and
  state trajectory on $[0, T]$ (`IsStrongLinearizedPMP.unique_optimal`).

## Main declarations

- `toLp_jacobianAtOrigin_mulVec`, `toLp_jacobianAtOrigin_transpose_mulVec`
- `IsLinearizedStateTrajectory`, `IsStrongLinearizedPMP`,
  `IsStrongLinearizedPMP.continuousOn_control`
- `strong_leading_equations_pointwise`, `strong_linearized_pmp_of_asymptotic_expansion`
- `IsStrongLinearizedPMP.bolzaObjective_sub_eq`, `IsStrongLinearizedPMP.bolzaObjective_le`,
  `IsStrongLinearizedPMP.bolzaCost_le_piecewise`, `IsStrongLinearizedPMP.unique_optimal`

## Source correspondence

- `sec3_asymptotics.tex`, Section 3.1 (lines 27–41): Eqs. (33)–(35) (`IsLinearizedStateTrajectory`,
  `IsStrongLinearizedPMP`, `strong_linearized_pmp_of_asymptotic_expansion`), quadratic LQR
  optimality, and uniqueness (`IsStrongLinearizedPMP.bolzaObjective_le`,
  `IsStrongLinearizedPMP.unique_optimal`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### Part 1: Asymptotic Coefficient Extraction and Linearized Jacobian Bridges -/

section AsymptoticHelpers

variable {n m : ℕ}

private lemma eq_zero_of_sqrt_smul_isBigO_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {v : E}
    (hO : (fun eps ↦ F eps - Real.sqrt eps • v) =O[𝓝[≥] (0 : ℝ)] id)
    (hF : ∀ᶠ eps in 𝓝[>] (0 : ℝ), F eps = 0) :
    v = 0 := by
  obtain ⟨C, hC⟩ := hO.bound
  have hC_gt : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ‖F eps - Real.sqrt eps • v‖ ≤ C * ‖(id : ℝ → ℝ) eps‖ :=
    hC.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hle : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ‖v‖ ≤ C * Real.sqrt eps := by
    filter_upwards [hC_gt, hF, self_mem_nhdsWithin] with eps hb h0 hpos
    have hs_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr hpos
    rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le, id_eq,
      Real.norm_of_nonneg hpos.le] at hb
    have hb' : ‖v‖ * Real.sqrt eps ≤ (C * Real.sqrt eps) * Real.sqrt eps := by
      calc ‖v‖ * Real.sqrt eps = Real.sqrt eps * ‖v‖ := mul_comm _ _
        _ ≤ C * eps := hb
        _ = C * (Real.sqrt eps * Real.sqrt eps) := by rw [Real.mul_self_sqrt hpos.le]
        _ = (C * Real.sqrt eps) * Real.sqrt eps := (mul_assoc _ _ _).symm
    exact le_of_mul_le_mul_right hb' hs_pos
  have htend : Tendsto (fun eps ↦ C * Real.sqrt eps) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : C * Real.sqrt 0 = 0 := by simp
    conv_rhs => rw [← h0]
    exact ((continuous_const.mul Real.continuous_sqrt).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend hle)

private lemma eq_of_sub_sqrt_smul_isBigO_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} {v w : E}
    (hF : (fun eps ↦ F eps - Real.sqrt eps • v) =O[𝓝[≥] (0 : ℝ)] id)
    (hG : (fun eps ↦ G eps - Real.sqrt eps • w) =O[𝓝[≥] (0 : ℝ)] id)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ), F eps = G eps) :
    v = w := by
  have hsub : (fun eps ↦ (F eps - G eps) - Real.sqrt eps • (v - w)) =O[𝓝[≥] (0 : ℝ)] id := by
    refine (hF.sub hG).congr' (Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [smul_sub]
    abel
  exact sub_eq_zero.mp (eq_zero_of_sqrt_smul_isBigO_id hsub
    (heq.mono fun eps heps ↦ sub_eq_zero.mpr heps))

private lemma isBigO_id_le_sqrt : (id : ℝ → ℝ) =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
    self_mem_nhdsWithin] with eps heps hge
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
  have hs : 0 ≤ Real.sqrt eps := Real.sqrt_nonneg eps
  have hs1 : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le
  rw [id_eq, Real.norm_of_nonneg hge, Real.norm_of_nonneg hs, one_mul]
  conv_lhs => rw [← Real.mul_self_sqrt hge]
  exact mul_le_of_le_one_right hs hs1

private lemma isBigO_sqrt_of_sub_sqrt_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (hf : (fun eps ↦ f eps - Real.sqrt eps • v) =O[𝓝[≥] (0 : ℝ)] id) :
    f =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  have hlead : (fun eps ↦ Real.sqrt eps • v) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
    Asymptotics.IsBigO.of_bound ‖v‖ (Eventually.of_forall fun eps ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg eps), mul_comm])
  simpa only [sub_add_cancel] using (hf.trans isBigO_id_le_sqrt).add hlead

private lemma adjoint_apply_asymptotic_order_one {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {L : ℝ → E →L[ℝ] F} {L₀ : E →L[ℝ] F} {p : ℝ → F} {p₁ : F}
    (hL : (fun eps ↦ L eps - L₀) =O[𝓝[≥] (0 : ℝ)] Real.sqrt)
    (hp : (fun eps ↦ p eps - Real.sqrt eps • p₁) =O[𝓝[≥] (0 : ℝ)] id) :
    (fun eps ↦ (L eps).adjoint (p eps) - Real.sqrt eps • L₀.adjoint p₁) =O[𝓝[≥] (0 : ℝ)] id := by
  have hp_sqrt : p =O[𝓝[≥] (0 : ℝ)] Real.sqrt := isBigO_sqrt_of_sub_sqrt_smul hp
  have hadj : (fun eps ↦ (L eps).adjoint - L₀.adjoint) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun eps ↦ by
      rw [one_mul, ← map_sub, LinearIsometryEquiv.norm_map])).trans hL
  have h1 : (fun eps ↦ ((L eps).adjoint - L₀.adjoint) (p eps)) =O[𝓝[≥] (0 : ℝ)] id := by
    have hmul := hadj.norm_left.mul hp_sqrt.norm_left
    have hprod : (fun eps ↦ ((L eps).adjoint - L₀.adjoint) (p eps)) =O[𝓝[≥] (0 : ℝ)]
        fun eps ↦ ‖(L eps).adjoint - L₀.adjoint‖ * ‖p eps‖ :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun eps ↦ by
        rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact ContinuousLinearMap.le_opNorm _ _)
    refine (hprod.trans hmul).trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [self_mem_nhdsWithin] with eps hge
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg eps) (Real.sqrt_nonneg eps)),
      Real.mul_self_sqrt hge, id_eq, Real.norm_of_nonneg hge, one_mul]
  have h2 : (fun eps ↦ L₀.adjoint (p eps - Real.sqrt eps • p₁)) =O[𝓝[≥] (0 : ℝ)] id :=
    (L₀.adjoint.isBigO_comp _ _).trans hp
  refine (h1.add h2).congr' (Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
  simp only [sub_apply, map_sub, map_smul]
  abel

/-- First-order `O(ε^{1/2})` asymptotic expansion of `r(c(ε), u(ε), ε)` with `O(ε)` remainder,
derived directly from `r_asymptotic_expansion_order_three` and local Lipschitz regularity of `r`. -/
private lemma r_asymptotic_expansion_order_one
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (c₁ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m))
    (hc_exp : (fun eps ↦ c eps - Real.sqrt eps • c₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hu_exp : (fun eps ↦ u eps - Real.sqrt eps • u₁) =O[𝓝[≥] (0 : ℝ)] id) :
    (fun eps ↦ r (c eps) (u eps) eps -
        Real.sqrt eps • (fderiv ℝ (fun x ↦ r x 0 0) 0 c₁ + controlJacobianAtOrigin r u₁))
      =O[𝓝[≥] (0 : ℝ)] id := by
  let cHat : ℝ → EuclideanSpace ℝ (Fin n) := fun eps ↦ Real.sqrt eps • c₁
  let uHat : ℝ → EuclideanSpace ℝ (Fin m) := fun eps ↦ Real.sqrt eps • u₁
  have hcHat : (fun eps ↦ cHat eps - (Real.sqrt eps • c₁ + eps • (0 : _) +
      (eps * Real.sqrt eps) • (0 : _))) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have h0 : (fun eps ↦ cHat eps - (Real.sqrt eps • c₁ + eps • (0 : _) +
        (eps * Real.sqrt eps) • (0 : _))) = 0 := by ext eps i; simp [cHat]
    rw [h0]; exact Asymptotics.isBigO_zero _ _
  have huHat : (fun eps ↦ uHat eps - (Real.sqrt eps • u₁ + eps • (0 : _) +
      (eps * Real.sqrt eps) • (0 : _))) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have h0 : (fun eps ↦ uHat eps - (Real.sqrt eps • u₁ + eps • (0 : _) +
        (eps * Real.sqrt eps) • (0 : _))) = 0 := by ext eps i; simp [uHat]
    rw [h0]; exact Asymptotics.isBigO_zero _ _
  have htay3 := r_asymptotic_expansion_order_three hr0 hr4 c₁ 0 0 u₁ 0 0 hcHat huHat
  have hsq_id : (fun eps : ℝ ↦ eps ^ 2) =O[𝓝[≥] (0 : ℝ)] id := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
      self_mem_nhdsWithin] with eps heps hge
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
    rw [Real.norm_of_nonneg (sq_nonneg eps), id_eq, Real.norm_of_nonneg hge, one_mul, sq]
    exact mul_le_of_le_one_right hge heps.le
  have h15_id : (fun eps : ℝ ↦ eps * Real.sqrt eps) =O[𝓝[≥] (0 : ℝ)] id := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
      self_mem_nhdsWithin] with eps heps hge
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
    have hs1 : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le
    rw [Real.norm_of_nonneg (mul_nonneg hge (Real.sqrt_nonneg eps)), id_eq,
      Real.norm_of_nonneg hge, one_mul]
    exact mul_le_of_le_one_right hge hs1
  let r_o1 := fderiv ℝ (fun x ↦ r x 0 0) 0 c₁ + controlJacobianAtOrigin r u₁
  let r_o2 := fderiv ℝ (fun x ↦ r x 0 0) 0 0 + controlJacobianAtOrigin r 0 +
    (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r +
    secondControlStateDerivAtOrigin r u₁ c₁ + (1 / 2 : ℝ) • secondControlDerivAtOrigin r u₁ u₁
  let r_o3 := fderiv ℝ (fun x ↦ r x 0 0) 0 0 + secondStateDerivAtOrigin r c₁ 0 +
    (1 / 6 : ℝ) • thirdStateDerivAtOrigin r c₁ c₁ c₁ + paramStateDerivAtOrigin r c₁ +
    controlJacobianAtOrigin r 0 + secondControlStateDerivAtOrigin r 0 c₁ +
    secondControlStateDerivAtOrigin r u₁ 0 + secondControlDerivAtOrigin r 0 u₁ +
    paramControlDerivAtOrigin r u₁ + (1 / 6 : ℝ) • thirdControlDerivAtOrigin r u₁ u₁ u₁ +
    (1 / 2 : ℝ) • thirdControlControlStateDerivAtOrigin r u₁ u₁ c₁ +
    (1 / 2 : ℝ) • thirdStateStateControlDerivAtOrigin r c₁ c₁ u₁
  have ho2_id : (fun eps : ℝ ↦ eps • r_o2) =O[𝓝[≥] (0 : ℝ)] id :=
    Asymptotics.IsBigO.of_bound ‖r_o2‖ (Eventually.of_forall fun eps ↦ by
      rw [norm_smul, id_eq, mul_comm])
  have ho3_id : (fun eps : ℝ ↦ (eps * Real.sqrt eps) • r_o3) =O[𝓝[≥] (0 : ℝ)] id :=
    (Asymptotics.IsBigO.of_bound ‖r_o3‖ (Eventually.of_forall fun eps ↦ by
      rw [norm_smul, mul_comm])).trans h15_id
  have hHat_o1 : (fun eps ↦ r (cHat eps) (uHat eps) eps - Real.sqrt eps • r_o1)
      =O[𝓝[≥] (0 : ℝ)] id := by
    refine (((htay3.trans hsq_id).add ho2_id).add ho3_id).congr'
      (Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
    dsimp only [r_o1, r_o2, r_o3]
    abel
  let rP : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →
      EuclideanSpace ℝ (Fin n) := fun z ↦ r z.1 z.2.1 z.2.2
  obtain ⟨K, s, hs_mem, hK⟩ :=
    (hr4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).exists_lipschitzOnWith
  have hsqrt_tend : Tendsto Real.sqrt (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hc_tend : Tendsto c (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
    (isBigO_sqrt_of_sub_sqrt_smul hc_exp).trans_tendsto hsqrt_tend
  have hu_tend : Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
    (isBigO_sqrt_of_sub_sqrt_smul hu_exp).trans_tendsto hsqrt_tend
  have hcHat_tend : Tendsto cHat (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have h0 : cHat 0 = 0 := by simp [cHat]
    conv_rhs => rw [← h0]
    exact (Real.continuous_sqrt.smul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have huHat_tend : Tendsto uHat (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have h0 : uHat 0 = 0 := by simp [uHat]
    conv_rhs => rw [← h0]
    exact (Real.continuous_sqrt.smul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have he_tend : Tendsto (id : ℝ → ℝ) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hzAct_tend := hc_tend.prodMk_nhds (hu_tend.prodMk_nhds he_tend)
  have hzHat_tend := hcHat_tend.prodMk_nhds (huHat_tend.prodMk_nhds he_tend)
  have hlip_ev : ∀ᶠ eps in 𝓝[≥] (0 : ℝ),
      ‖r (c eps) (u eps) eps - r (cHat eps) (uHat eps) eps‖ ≤
        (K : ℝ) * (‖c eps - cHat eps‖ + ‖u eps - uHat eps‖) := by
    filter_upwards [hzAct_tend hs_mem, hzHat_tend hs_mem] with eps h1 h2
    have hb := hK.norm_sub_le h1 h2
    dsimp only [rP, id_eq] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg K))
    have hp : (c eps, u eps, eps) - (cHat eps, uHat eps, eps) =
        (c eps - cHat eps, u eps - uHat eps, 0) := by ext <;> simp
    rw [hp, Prod.norm_def, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have hlip : (fun eps ↦ r (c eps) (u eps) eps - r (cHat eps) (uHat eps) eps)
      =O[𝓝[≥] (0 : ℝ)] id :=
    (Asymptotics.IsBigO.of_bound (K : ℝ) (hlip_ev.mono fun eps hb ↦ by
      rwa [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])).trans
      (hc_exp.norm_left.add hu_exp.norm_left)
  exact (hlip.add hHat_o1).congr' (Eventually.of_forall fun eps ↦ by dsimp only; abel)
    EventuallyEq.rfl

/-- Coordinate-to-Hilbert bridge for `jacobianAtOrigin r *ᵥ WithLp.ofLp x`. -/
lemma toLp_jacobianAtOrigin_mulVec
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp x) =
      fderiv ℝ (fun c ↦ r c 0 0) 0 x := by
  rw [jacobianAtOrigin_def, jacobianAt_mulVec, WithLp.toLp_ofLp]

/-- Coordinate-to-Hilbert bridge for `(jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp p`. -/
lemma toLp_jacobianAtOrigin_transpose_mulVec
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp p) =
      (fderiv ℝ (fun c ↦ r c 0 0) 0).adjoint p := by
  rw [Matrix.mulVec_transpose, jacobianAtOrigin_def, ← adjoint_fderiv_state_eq_vecMul]

end AsymptoticHelpers

/-! ### Part 2: Strong-Regime Linearized PMP (Eqs. 33–35) and $O(\varepsilon^{1/2})$ Derivation -/

section StrongLinearizedPMP

variable {n m : ℕ}

/-- A trajectory `c₁` solves the critical linearized state equation (Eq. 33)
`dc₁/dt = r^i_j c₁^j + r^i_α u₁^α` on `[0, T]` with initial condition `c₁ 0 = c₁₀`. -/
def IsLinearizedStateTrajectory
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (c₁₀ : EuclideanSpace ℝ (Fin n))
    (c₁ : ℝ → EuclideanSpace ℝ (Fin n)) (u₁ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  c₁ 0 = c₁₀ ∧ ContinuousOn c₁ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt c₁
        (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁ t)) +
          controlJacobianAtOrigin r (u₁ t)) (Icc 0 T) t

lemma isLinearizedStateTrajectory_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (c₁₀ : EuclideanSpace ℝ (Fin n))
    (c₁ : ℝ → EuclideanSpace ℝ (Fin n)) (u₁ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsLinearizedStateTrajectory r T c₁₀ c₁ u₁ =
      (c₁ 0 = c₁₀ ∧ ContinuousOn c₁ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          HasDerivWithinAt c₁
            (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁ t)) +
              controlJacobianAtOrigin r (u₁ t)) (Icc 0 T) t) := by rfl

@[simp, grind =]
lemma isLinearizedStateTrajectory_iff
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {c₁ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsLinearizedStateTrajectory r T c₁₀ c₁ u₁ ↔
      c₁ 0 = c₁₀ ∧ ContinuousOn c₁ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          HasDerivWithinAt c₁
            (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁ t)) +
              controlJacobianAtOrigin r (u₁ t)) (Icc 0 T) t := by rfl

/-- Leading-order strong-regime linearized Pontryagin system (Eqs. 33–35) with boundary conditions
`c₁ 0 = c₁₀` and `p₁ T = χ • (c₁ T - c₁_star T)` on `[0, T]`. -/
def IsStrongLinearizedPMP
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n)) (chi zeta T : ℝ)
    (c₁₀ : EuclideanSpace ℝ (Fin n))
    (c₁ p₁ : ℝ → EuclideanSpace ℝ (Fin n)) (u₁ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsLinearizedStateTrajectory r T c₁₀ c₁ u₁ ∧
    p₁ T = chi • (c₁ T - c₁_star T) ∧
    ContinuousOn p₁ (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T,
      HasDerivWithinAt p₁
        (-(zeta • (c₁ t - c₁_star t) +
          WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp (p₁ t)))) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, u₁ t = -((controlJacobianAtOrigin r).adjoint (p₁ t)))

lemma isStrongLinearizedPMP_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁_star : ℝ → EuclideanSpace ℝ (Fin n)) (chi zeta T : ℝ)
    (c₁₀ : EuclideanSpace ℝ (Fin n))
    (c₁ p₁ : ℝ → EuclideanSpace ℝ (Fin n)) (u₁ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁ p₁ u₁ =
      (IsLinearizedStateTrajectory r T c₁₀ c₁ u₁ ∧
        p₁ T = chi • (c₁ T - c₁_star T) ∧
        ContinuousOn p₁ (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt p₁
            (-(zeta • (c₁ t - c₁_star t) +
              WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp (p₁ t)))) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, u₁ t = -((controlJacobianAtOrigin r).adjoint (p₁ t)))) := by rfl

@[simp, grind =]
lemma isStrongLinearizedPMP_iff
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta T : ℝ}
    {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {c₁ p₁ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁ p₁ u₁ ↔
      IsLinearizedStateTrajectory r T c₁₀ c₁ u₁ ∧
        p₁ T = chi • (c₁ T - c₁_star T) ∧
        ContinuousOn p₁ (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt p₁
            (-(zeta • (c₁ t - c₁_star t) +
              WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp (p₁ t)))) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, u₁ t = -((controlJacobianAtOrigin r).adjoint (p₁ t))) := by rfl

/-- The stationarity law Eq. (35) implies continuity of `u₁` on `[0, T]` from continuity of `p₁`.
-/
theorem IsStrongLinearizedPMP.continuousOn_control
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta T : ℝ}
    {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {c₁ p₁ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hpmp : IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁ p₁ u₁) :
    ContinuousOn u₁ (Icc 0 T) :=
  (((controlJacobianAtOrigin r).adjoint.continuous.comp_continuousOn hpmp.2.2.1).neg).congr
    fun t ht ↦ hpmp.2.2.2.2 t ht

/-- **Pointwise $O(\varepsilon^{1/2})$ derivation of Eqs. (33)–(35)**: if a family of state,
costate, control, target, and time-derivative values satisfies the nonlinear PMP equations for
`ε > 0` and admits half-power expansions with `O(ε)` remainders as `ε → 0⁺`, then the leading
coefficients satisfy Eqs. (33)–(35). -/
theorem strong_leading_equations_pointwise
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {zeta : ℝ}
    {c p c_star c_dot p_dot : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {c₁ p₁ c₁_star c₁_dot p₁_dot : EuclideanSpace ℝ (Fin n)}
    {u₁ : EuclideanSpace ℝ (Fin m)}
    (hc_exp : (fun eps ↦ c eps - Real.sqrt eps • c₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hp_exp : (fun eps ↦ p eps - Real.sqrt eps • p₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hu_exp : (fun eps ↦ u eps - Real.sqrt eps • u₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hcs_exp : (fun eps ↦ c_star eps - Real.sqrt eps • c₁_star) =O[𝓝[≥] (0 : ℝ)] id)
    (hdc_exp : (fun eps ↦ c_dot eps - Real.sqrt eps • c₁_dot) =O[𝓝[≥] (0 : ℝ)] id)
    (hdp_exp : (fun eps ↦ p_dot eps - Real.sqrt eps • p₁_dot) =O[𝓝[≥] (0 : ℝ)] id)
    (hstate : ∀ᶠ eps in 𝓝[>] (0 : ℝ), c_dot eps = r (c eps) (u eps) eps)
    (hcostate : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      -p_dot eps = zeta • (c eps - c_star eps) +
        (fderiv ℝ (fun x ↦ r x (u eps) eps) (c eps)).adjoint (p eps))
    (hstat : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      u eps = -(fderiv ℝ (fun v ↦ r (c eps) v eps) (u eps)).adjoint (p eps)) :
    c₁_dot = WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₁) +
        controlJacobianAtOrigin r u₁ ∧
      -p₁_dot = zeta • (c₁ - c₁_star) +
        WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp p₁) ∧
      u₁ = -((controlJacobianAtOrigin r).adjoint p₁) := by
  have hr2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0 := hr4.of_le (by norm_num)
  have hc_sqrt := isBigO_sqrt_of_sub_sqrt_smul hc_exp
  have hu_sqrt := isBigO_sqrt_of_sub_sqrt_smul hu_exp
  refine ⟨?_, ?_, ?_⟩
  · have hr_exp := r_asymptotic_expansion_order_one hr0 hr4 c₁ u₁ hc_exp hu_exp
    rw [toLp_jacobianAtOrigin_mulVec]
    exact eq_of_sub_sqrt_smul_isBigO_id hdc_exp hr_exp hstate
  · have hJ0 := fderiv_state_asymptotic_order_zero hr2 hc_sqrt hu_sqrt
    have hadj_exp := adjoint_apply_asymptotic_order_one hJ0 hp_exp
    have htrack_exp : (fun eps ↦ zeta • (c eps - c_star eps) -
        Real.sqrt eps • (zeta • (c₁ - c₁_star))) =O[𝓝[≥] (0 : ℝ)] id := by
      refine ((hc_exp.sub hcs_exp).const_smul_left zeta).congr'
        (Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
      dsimp only
      simp only [Pi.smul_apply, smul_sub, smul_comm zeta (Real.sqrt eps)]
      abel
    have hrhs_exp : (fun eps ↦ (zeta • (c eps - c_star eps) +
        (fderiv ℝ (fun x ↦ r x (u eps) eps) (c eps)).adjoint (p eps)) -
        Real.sqrt eps • (zeta • (c₁ - c₁_star) +
          (fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint p₁)) =O[𝓝[≥] (0 : ℝ)] id :=
      (htrack_exp.add hadj_exp).congr'
        (Eventually.of_forall fun eps ↦ by dsimp only; rw [smul_add]; abel) EventuallyEq.rfl
    have hlhs_exp : (fun eps ↦ -p_dot eps - Real.sqrt eps • (-p₁_dot)) =O[𝓝[≥] (0 : ℝ)] id :=
      hdp_exp.neg_left.congr'
        (Eventually.of_forall fun eps ↦ by dsimp only; rw [smul_neg]; abel) EventuallyEq.rfl
    rw [toLp_jacobianAtOrigin_transpose_mulVec]
    exact eq_of_sub_sqrt_smul_isBigO_id hlhs_exp hrhs_exp hcostate
  · have hB0 := fderiv_control_asymptotic_order_zero hr2 hc_sqrt hu_sqrt
    have hadj_exp : (fun eps ↦ -(fderiv ℝ (fun v ↦ r (c eps) v eps) (u eps)).adjoint (p eps) -
        Real.sqrt eps • (-(controlJacobianAtOrigin r).adjoint p₁)) =O[𝓝[≥] (0 : ℝ)] id :=
      (adjoint_apply_asymptotic_order_one hB0 hp_exp).neg_left.congr'
        (Eventually.of_forall fun eps ↦ by dsimp only; rw [smul_neg]; abel) EventuallyEq.rfl
    exact eq_of_sub_sqrt_smul_isBigO_id hu_exp hadj_exp hstat

/-- **Trajectory-level $O(\varepsilon^{1/2})$ derivation of `IsStrongLinearizedPMP` (Eqs. 33–35)**:
if `(c ε, p ε, u ε)` solves the nonlinear Pontryagin boundary-value problem on `[0, T]` (`T > 0`)
for `ε > 0` near `0` and admits half-power expansions together with `derivWithin` on `[0, T]`, then
the leading-order triple `(c₁, p₁, u₁)` satisfies `IsStrongLinearizedPMP`. -/
theorem strong_linearized_pmp_of_asymptotic_expansion
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {chi zeta T : ℝ} (hT : 0 < T)
    {c₀ : ℝ → EuclideanSpace ℝ (Fin n)} {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {c p c_star : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    {c₁ p₁ c₁_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₁ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc₁_cont : ContinuousOn c₁ (Icc 0 T)) (hp₁_cont : ContinuousOn p₁ (Icc 0 T))
    (hc₁_diff : ∀ t ∈ Icc 0 T, DifferentiableWithinAt ℝ c₁ (Icc 0 T) t)
    (hp₁_diff : ∀ t ∈ Icc 0 T, DifferentiableWithinAt ℝ p₁ (Icc 0 T) t)
    (hc₀_exp : (fun eps ↦ c₀ eps - Real.sqrt eps • c₁₀) =O[𝓝[≥] (0 : ℝ)] id)
    (hc_exp : ∀ t ∈ Icc 0 T, (fun eps ↦ c eps t - Real.sqrt eps • c₁ t) =O[𝓝[≥] (0 : ℝ)] id)
    (hp_exp : ∀ t ∈ Icc 0 T, (fun eps ↦ p eps t - Real.sqrt eps • p₁ t) =O[𝓝[≥] (0 : ℝ)] id)
    (hu_exp : ∀ t ∈ Icc 0 T, (fun eps ↦ u eps t - Real.sqrt eps • u₁ t) =O[𝓝[≥] (0 : ℝ)] id)
    (hcs_exp : ∀ t ∈ Icc 0 T,
      (fun eps ↦ c_star eps t - Real.sqrt eps • c₁_star t) =O[𝓝[≥] (0 : ℝ)] id)
    (hdc_exp : ∀ t ∈ Icc 0 T,
      (fun eps ↦ derivWithin (c eps) (Icc 0 T) t -
        Real.sqrt eps • derivWithin c₁ (Icc 0 T) t) =O[𝓝[≥] (0 : ℝ)] id)
    (hdp_exp : ∀ t ∈ Icc 0 T,
      (fun eps ↦ derivWithin (p eps) (Icc 0 T) t -
        Real.sqrt eps • derivWithin p₁ (Icc 0 T) t) =O[𝓝[≥] (0 : ℝ)] id)
    (hpmp : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      IsStateTrajectory r eps T (c₀ eps) (c eps) (u eps) ∧
      p eps T = chi • (c eps T - c_star eps T) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt (p eps)
          (-(zeta • (c eps t - c_star eps t) +
            (fderiv ℝ (fun x ↦ r x (u eps t) eps) (c eps t)).adjoint (p eps t)))
          (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T,
        u eps t = -(fderiv ℝ (fun v ↦ r (c eps t) v eps) (u eps t)).adjoint (p eps t))) :
    IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁ p₁ u₁ := by
  have huniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hc₁_init : c₁ 0 = c₁₀ :=
    eq_of_sub_sqrt_smul_isBigO_id (hc_exp 0 h0_mem) hc₀_exp (hpmp.mono fun _ h ↦ h.1.1)
  have hp₁_term : p₁ T = chi • (c₁ T - c₁_star T) := by
    have hrhs : (fun eps ↦ chi • (c eps T - c_star eps T) -
        Real.sqrt eps • (chi • (c₁ T - c₁_star T))) =O[𝓝[≥] (0 : ℝ)] id := by
      refine (((hc_exp T hT_mem).sub (hcs_exp T hT_mem)).const_smul_left chi).congr'
        (Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
      dsimp only
      simp only [Pi.smul_apply, smul_sub, smul_comm chi (Real.sqrt eps)]
      abel
    exact eq_of_sub_sqrt_smul_isBigO_id (hp_exp T hT_mem) hrhs (hpmp.mono fun _ h ↦ h.2.1)
  have hpt : ∀ t ∈ Icc 0 T,
      derivWithin c₁ (Icc 0 T) t =
          WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁ t)) +
            controlJacobianAtOrigin r (u₁ t) ∧
        -derivWithin p₁ (Icc 0 T) t =
          zeta • (c₁ t - c₁_star t) +
            WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp (p₁ t)) ∧
        u₁ t = -((controlJacobianAtOrigin r).adjoint (p₁ t)) := by
    intro t ht
    refine strong_leading_equations_pointwise hr0 hr4 (hc_exp t ht) (hp_exp t ht) (hu_exp t ht)
      (hcs_exp t ht) (hdc_exp t ht) (hdp_exp t ht) ?_ ?_ (hpmp.mono fun _ h ↦ h.2.2.2 t ht)
    · refine hpmp.mono fun eps h ↦ (h.1.2.2 t ht).derivWithin (huniq t ht)
    · refine hpmp.mono fun eps h ↦ ?_
      rw [(h.2.2.1 t ht).derivWithin (huniq t ht), neg_neg]
  refine ⟨⟨hc₁_init, hc₁_cont, fun t ht ↦ ?_⟩, hp₁_term, hp₁_cont, fun t ht ↦ ?_,
    fun t ht ↦ (hpt t ht).2.2⟩
  · rw [← (hpt t ht).1]
    exact (hc₁_diff t ht).hasDerivWithinAt
  · have hp_eq : derivWithin p₁ (Icc 0 T) t =
        -(zeta • (c₁ t - c₁_star t) +
          WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp (p₁ t))) := by
      rw [← (hpt t ht).2.1, neg_neg]
    rw [← hp_eq]
    exact (hp₁_diff t ht).hasDerivWithinAt

end StrongLinearizedPMP

/-! ### Part 3: LQR Quadratic Cost-Gap Identity, Global Optimality, and Uniqueness -/

section LinearizedLQROptimality

variable {n m : ℕ}

private lemma norm_sub_sq_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x x₁ x_star : E) :
    ‖x - x_star‖ ^ 2 - ‖x₁ - x_star‖ ^ 2 =
      2 * inner ℝ (x₁ - x_star) (x - x₁) + ‖x - x₁‖ ^ 2 := by
  have hsplit : x - x_star = (x₁ - x_star) + (x - x₁) := by abel
  rw [hsplit, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x₁ - x_star),
    ← real_inner_self_eq_norm_sq (x - x₁), inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (x - x₁) (x₁ - x_star)]
  ring

private lemma bolza_ibp_identity
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta T : ℝ} (hT : 0 ≤ T)
    {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {c₁ p₁ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hpmp : IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁ p₁ u₁)
    (hc₁_star : ContinuousOn c₁_star (Icc 0 T))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (htraj : IsLinearizedStateTrajectory r T c₁₀ c u) (hu : ContinuousOn u (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T,
        (-inner ℝ (zeta • (c₁ t - c₁_star t)) (c t - c₁ t) - inner ℝ (u₁ t) (u t - u₁ t)) =
      inner ℝ (chi • (c₁ T - c₁_star T)) (c T - c₁ T) := by
  have hu₁ : ContinuousOn u₁ (Icc 0 T) := hpmp.continuousOn_control
  let δc : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c t - c₁ t
  let δu : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ u t - u₁ t
  let A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ (fun x ↦ r x 0 0) 0
  let B₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) := controlJacobianAtOrigin r
  let v_der : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ A₀ (δc t) + B₀ (δu t)
  let w_der : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ -(zeta • (c₁ t - c₁_star t) + A₀.adjoint (p₁ t))
  have hδc_cont : ContinuousOn δc (Icc 0 T) := htraj.2.1.sub hpmp.1.2.1
  have hv_cont : ContinuousOn v_der (Icc 0 T) :=
    (A₀.continuous.comp_continuousOn hδc_cont).add
      (B₀.continuous.comp_continuousOn (hu.sub hu₁))
  have hw_cont : ContinuousOn w_der (Icc 0 T) :=
    (((hpmp.1.2.1.sub hc₁_star).const_smul zeta).add
      (A₀.adjoint.continuous.comp_continuousOn hpmp.2.2.1)).neg
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    (F := ∅) hT hδc_cont hpmp.2.2.1
    (hv_cont.intervalIntegrable_of_Icc hT) (hw_cont.intervalIntegrable_of_Icc hT)
    (fun t ht ↦ by
      have htIcc := Ioo_subset_Icc_self ht.1
      have hd := ((htraj.2.2 t htIcc).sub (hpmp.1.2.2 t htIcc)).hasDerivAt
        (Icc_mem_nhds ht.1.1 ht.1.2)
      refine hd.congr_deriv ?_
      simp only [v_der, A₀, B₀, δc, δu, toLp_jacobianAtOrigin_mulVec, map_sub]
      abel)
    (fun t ht ↦ by
      have htIcc := Ioo_subset_Icc_self ht.1
      have hd := (hpmp.2.2.2.1 t htIcc).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)
      refine hd.congr_deriv ?_
      simp only [w_der, A₀, toLp_jacobianAtOrigin_transpose_mulVec])
  have hδc0 : δc 0 = 0 := by simp [δc, htraj.1, hpmp.1.1]
  rw [hδc0, inner_zero_right, sub_zero, hpmp.2.1] at hibp
  rw [← hibp]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  have hadj_u : (controlJacobianAtOrigin r).adjoint (p₁ t) = -u₁ t := by
    rw [hpmp.2.2.2.2 t ht, neg_neg]
  dsimp only [v_der, w_der, δc, δu]
  rw [inner_add_right, inner_neg_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left A₀,
    ← ContinuousLinearMap.adjoint_inner_left B₀, hadj_u, inner_neg_left]
  ring

private lemma bolza_integral_diff
    {c₁_star c₁ c : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₁ u : ℝ → EuclideanSpace ℝ (Fin m)}
    (zeta T : ℝ) (hT : 0 ≤ T)
    (hc₁_star : ContinuousOn c₁_star (Icc 0 T))
    (hc₁ : ContinuousOn c₁ (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T))
    (hu₁ : ContinuousOn u₁ (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (zeta * ‖c t - c₁_star t‖ ^ 2 + ‖u t‖ ^ 2)) -
      (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (zeta * ‖c₁ t - c₁_star t‖ ^ 2 + ‖u₁ t‖ ^ 2)) =
      -(∫ t in (0 : ℝ)..T,
          (-inner ℝ (zeta • (c₁ t - c₁_star t)) (c t - c₁ t) - inner ℝ (u₁ t) (u t - u₁ t))) +
        ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (zeta * ‖c t - c₁ t‖ ^ 2 + ‖u t - u₁ t‖ ^ 2) := by
  have hL_cont : ContinuousOn
      (fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c t - c₁_star t‖ ^ 2 + ‖u t‖ ^ 2)) (Icc 0 T) :=
    continuousOn_const.mul
      ((continuousOn_const.mul ((hc.sub hc₁_star).norm.pow 2)).add (hu.norm.pow 2))
  have hL₁_cont : ContinuousOn
      (fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c₁ t - c₁_star t‖ ^ 2 + ‖u₁ t‖ ^ 2)) (Icc 0 T) :=
    continuousOn_const.mul
      ((continuousOn_const.mul ((hc₁.sub hc₁_star).norm.pow 2)).add (hu₁.norm.pow 2))
  have hlin_cont : ContinuousOn
      (fun t ↦ -inner ℝ (zeta • (c₁ t - c₁_star t)) (c t - c₁ t) -
        inner ℝ (u₁ t) (u t - u₁ t)) (Icc 0 T) :=
    ((((hc₁.sub hc₁_star).const_smul zeta).inner (hc.sub hc₁)).neg).sub
      (hu₁.inner (hu.sub hu₁))
  have hquad_cont : ContinuousOn
      (fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c t - c₁ t‖ ^ 2 + ‖u t - u₁ t‖ ^ 2)) (Icc 0 T) :=
    continuousOn_const.mul
      ((continuousOn_const.mul ((hc.sub hc₁).norm.pow 2)).add ((hu.sub hu₁).norm.pow 2))
  have hint_lhs :
      (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (zeta * ‖c t - c₁_star t‖ ^ 2 + ‖u t‖ ^ 2)) -
        (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (zeta * ‖c₁ t - c₁_star t‖ ^ 2 + ‖u₁ t‖ ^ 2)) =
      ∫ t in (0 : ℝ)..T,
        ((1 / 2 : ℝ) * (zeta * ‖c t - c₁_star t‖ ^ 2 + ‖u t‖ ^ 2) -
          (1 / 2 : ℝ) * (zeta * ‖c₁ t - c₁_star t‖ ^ 2 + ‖u₁ t‖ ^ 2)) :=
    (intervalIntegral.integral_sub (hL_cont.intervalIntegrable_of_Icc hT)
      (hL₁_cont.intervalIntegrable_of_Icc hT)).symm
  have hint_rhs :
      -(∫ t in (0 : ℝ)..T,
          (-inner ℝ (zeta • (c₁ t - c₁_star t)) (c t - c₁ t) - inner ℝ (u₁ t) (u t - u₁ t))) +
        ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (zeta * ‖c t - c₁ t‖ ^ 2 + ‖u t - u₁ t‖ ^ 2) =
      ∫ t in (0 : ℝ)..T,
        (-(-inner ℝ (zeta • (c₁ t - c₁_star t)) (c t - c₁ t) - inner ℝ (u₁ t) (u t - u₁ t)) +
          (1 / 2 : ℝ) * (zeta * ‖c t - c₁ t‖ ^ 2 + ‖u t - u₁ t‖ ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    exact (intervalIntegral.integral_add (hlin_cont.neg.intervalIntegrable_of_Icc hT)
      (hquad_cont.intervalIntegrable_of_Icc hT)).symm
  rw [hint_lhs, hint_rhs]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hst := norm_sub_sq_decomp (c t) (c₁ t) (c₁_star t)
  have hct := norm_sub_sq_decomp (u t) (u₁ t) 0
  simp only [sub_zero] at hct
  rw [inner_smul_left, RCLike.conj_to_real]
  linear_combination (1 / 2 : ℝ) * zeta * hst + (1 / 2 : ℝ) * hct

/-- **Exact quadratic Bolza cost-gap identity** for any solution `(c₁, p₁, u₁)` of
`IsStrongLinearizedPMP` and any admissible linearized trajectory `(c, u)` with `c 0 = c₁₀`. -/
theorem IsStrongLinearizedPMP.bolzaObjective_sub_eq
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta T : ℝ} (hT : 0 ≤ T)
    {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {c₁ p₁ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hpmp : IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁ p₁ u₁)
    (hc₁_star : ContinuousOn c₁_star (Icc 0 T))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (htraj : IsLinearizedStateTrajectory r T c₁₀ c u) (hu : ContinuousOn u (Icc 0 T)) :
    bolzaObjective c₁_star chi zeta T c u - bolzaObjective c₁_star chi zeta T c₁ u₁ =
      bolzaObjective (fun _ ↦ 0) chi zeta T (fun t ↦ c t - c₁ t) (fun t ↦ u t - u₁ t) := by
  have hibp_simp := bolza_ibp_identity hT hpmp hc₁_star htraj hu
  have hint_diff := bolza_integral_diff zeta T hT hc₁_star hpmp.1.2.1 htraj.2.1
    hpmp.continuousOn_control hu
  have hterm_diff :
      (chi / 2 : ℝ) * ‖c T - c₁_star T‖ ^ 2 - (chi / 2 : ℝ) * ‖c₁ T - c₁_star T‖ ^ 2 =
      inner ℝ (chi • (c₁ T - c₁_star T)) (c T - c₁ T) + (chi / 2 : ℝ) * ‖c T - c₁ T‖ ^ 2 := by
    have hT_sq := norm_sub_sq_decomp (c T) (c₁ T) (c₁_star T)
    rw [inner_smul_left, RCLike.conj_to_real]
    linear_combination (chi / 2 : ℝ) * hT_sq
  rw [bolzaObjective_apply, bolzaObjective_apply, bolzaObjective_apply]
  simp only [sub_zero]
  linarith

/-- **Global optimality of strong-regime LQR solutions**: for `χ, ζ, T ≥ 0`, any solution of
`IsStrongLinearizedPMP` globally minimizes `bolzaObjective` over all continuous-control linearized
trajectories starting at `c₁₀`. -/
theorem IsStrongLinearizedPMP.bolzaObjective_le
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta T : ℝ}
    (hchi : 0 ≤ chi) (hzeta : 0 ≤ zeta) (hT : 0 ≤ T)
    {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {c₁ p₁ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hpmp : IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁ p₁ u₁)
    (hc₁_star : ContinuousOn c₁_star (Icc 0 T))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (htraj : IsLinearizedStateTrajectory r T c₁₀ c u) (hu : ContinuousOn u (Icc 0 T)) :
    bolzaObjective c₁_star chi zeta T c₁ u₁ ≤ bolzaObjective c₁_star chi zeta T c u := by
  have hgap := hpmp.bolzaObjective_sub_eq hT hc₁_star htraj hu
  have hnn := bolzaObjective_nonneg hchi hzeta hT (fun _ ↦ 0)
    (fun t ↦ c t - c₁ t) (fun t ↦ u t - u₁ t)
  linarith

/-- **Mangasarian–Pontryagin global optimality over piecewise-admissible processes**: `(c₁, u₁)`
globally minimizes `bolzaObjective` even among piecewise-`C¹` trajectories with discontinuous
piecewise controls (`Dynamics.IsPiecewiseAdmissibleProcess`). -/
theorem IsStrongLinearizedPMP.bolzaCost_le_piecewise
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta T : ℝ}
    (hchi : 0 ≤ chi) (hzeta : 0 ≤ zeta) (hT : 0 ≤ T)
    {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {c₁ p₁ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hpmp : IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁ p₁ u₁)
    (hc₁_star : ContinuousOn c₁_star (Icc 0 T))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess
      (fun _ x v ↦ WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp x) +
        controlJacobianAtOrigin r v)
      (bolzaRunningCost c₁_star zeta) Set.univ 0 T c₁₀ c u) :
    bolzaObjective c₁_star chi zeta T c₁ u₁ ≤ bolzaObjective c₁_star chi zeta T c u := by
  let f_lin : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) :=
    fun _ x v ↦ WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp x) + controlJacobianAtOrigin r v
  have hu₁ : ContinuousOn u₁ (Icc 0 T) := hpmp.continuousOn_control
  have hf₁_state_cont : ContinuousOn
      (fun t ↦ WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁ t))) (Icc 0 T) := by
    have hfun : (fun t ↦ WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp (c₁ t))) =
        fun t ↦ (fderiv ℝ (fun x ↦ r x 0 0) 0) (c₁ t) :=
      funext fun t ↦ toLp_jacobianAtOrigin_mulVec r (c₁ t)
    rw [hfun]
    exact (fderiv ℝ (fun x ↦ r x 0 0) 0).continuous.comp_continuousOn hpmp.1.2.1
  have hf₁_cont : ContinuousOn (fun t ↦ f_lin t (c₁ t) (u₁ t)) (Icc 0 T) :=
    hf₁_state_cont.add ((controlJacobianAtOrigin r).continuous.comp_continuousOn hu₁)
  have hL₁_cont : ContinuousOn (fun t ↦ bolzaRunningCost c₁_star zeta t (c₁ t) (u₁ t)) (Icc 0 T) :=
    continuousOn_const.mul
      ((continuousOn_const.mul ((hpmp.1.2.1.sub hc₁_star).norm.pow 2)).add (hu₁.norm.pow 2))
  have hadm₁ : Dynamics.IsPiecewiseAdmissibleProcess f_lin (bolzaRunningCost c₁_star zeta)
      Set.univ 0 T c₁₀ c₁ u₁ :=
    ⟨hpmp.1.1, hpmp.1.2.1, fun _ _ ↦ trivial, hf₁_cont.intervalIntegrable_of_Icc hT,
      hL₁_cont.intervalIntegrable_of_Icc hT, ∅, fun t ht ↦
        (hpmp.1.2.2 t (Ioo_subset_Icc_self ht.1)).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)⟩
  let p' : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ -(zeta • (c₁ t - c₁_star t) +
      WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp (p₁ t)))
  have hp'_adj_cont : ContinuousOn
      (fun t ↦ WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp (p₁ t))) (Icc 0 T) := by
    have hfun : (fun t ↦ WithLp.toLp 2 ((jacobianAtOrigin r)ᵀ *ᵥ WithLp.ofLp (p₁ t))) =
        fun t ↦ (fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint (p₁ t) :=
      funext fun t ↦ toLp_jacobianAtOrigin_transpose_mulVec r (p₁ t)
    rw [hfun]
    exact (fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint.continuous.comp_continuousOn hpmp.2.2.1
  have hp'_cont : ContinuousOn p' (Icc 0 T) :=
    (((hpmp.1.2.1.sub hc₁_star).const_smul zeta).add hp'_adj_cont).neg
  rw [bolzaObjective_eq_bolzaCost, bolzaObjective_eq_bolzaCost]
  refine Dynamics.bolzaCost_le_of_pontryagin_free_endpoint (F_p := ∅) hT hadm₁ hpmp.2.2.1
    (hp'_cont.intervalIntegrable_of_Icc hT)
    (fun t ht ↦ (hpmp.2.2.2.1 t (Ioo_subset_Icc_self ht.1)).hasDerivAt
      (Icc_mem_nhds ht.1.1 ht.1.2))
    (fun t ht v _ ↦ ?_) (fun t ht y v _ ↦ ?_) (fun y ↦ ?_) hadm
  · have htIcc := Ioo_subset_Icc_self ht
    simp only [Dynamics.pontryaginHamiltonian_apply, bolzaRunningCost_apply, f_lin,
      inner_add_right]
    have hct := norm_sub_sq_decomp v (u₁ t) 0
    simp only [sub_zero] at hct
    have hpair : inner ℝ (p₁ t) (controlJacobianAtOrigin r v - controlJacobianAtOrigin r (u₁ t)) =
        -inner ℝ (u₁ t) (v - u₁ t) := by
      have hadj_u : (controlJacobianAtOrigin r).adjoint (p₁ t) = -u₁ t := by
        rw [hpmp.2.2.2.2 t htIcc, neg_neg]
      rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, hadj_u, inner_neg_left]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖v - u₁ t‖ ^ 2 := by positivity
    linarith [inner_sub_right (𝕜 := ℝ) (p₁ t) (controlJacobianAtOrigin r v)
      (controlJacobianAtOrigin r (u₁ t))]
  · simp only [Dynamics.pontryaginHamiltonian_apply, bolzaRunningCost_apply, f_lin, p',
      inner_neg_left, neg_neg, inner_add_left, inner_add_right, inner_smul_left,
      RCLike.conj_to_real, toLp_jacobianAtOrigin_mulVec, toLp_jacobianAtOrigin_transpose_mulVec,
      ContinuousLinearMap.adjoint_inner_left]
    have hst := norm_sub_sq_decomp y (c₁ t) (c₁_star t)
    have hst' : (1 / 2 : ℝ) * (zeta * ‖y - c₁_star t‖ ^ 2) -
        (1 / 2 : ℝ) * (zeta * ‖c₁ t - c₁_star t‖ ^ 2) =
        zeta * inner ℝ (c₁ t - c₁_star t) (y - c₁ t) +
          (1 / 2 : ℝ) * zeta * ‖y - c₁ t‖ ^ 2 := by
      linear_combination ((1 / 2 : ℝ) * zeta) * hst
    have hmap : inner ℝ (p₁ t) (fderiv ℝ (fun x ↦ r x 0 0) 0 (y - c₁ t)) =
        inner ℝ (p₁ t) (fderiv ℝ (fun x ↦ r x 0 0) 0 y) -
          inner ℝ (p₁ t) (fderiv ℝ (fun x ↦ r x 0 0) 0 (c₁ t)) := by
      rw [map_sub, inner_sub_right]
    have hsq : 0 ≤ (1 / 2 : ℝ) * zeta * ‖y - c₁ t‖ ^ 2 := by positivity
    linarith
  · simp only [bolzaTerminalCost_apply, hpmp.2.1, inner_smul_left, RCLike.conj_to_real]
    have hT_sq := norm_sub_sq_decomp y (c₁ T) (c₁_star T)
    have hT_sq' : (chi / 2 : ℝ) * ‖y - c₁_star T‖ ^ 2 - (chi / 2 : ℝ) * ‖c₁ T - c₁_star T‖ ^ 2 =
        chi * inner ℝ (c₁ T - c₁_star T) (y - c₁ T) + (chi / 2 : ℝ) * ‖y - c₁ T‖ ^ 2 := by
      linear_combination (chi / 2 : ℝ) * hT_sq
    have hsq : 0 ≤ (chi / 2 : ℝ) * ‖y - c₁ T‖ ^ 2 := by positivity
    linarith

/-- **Uniqueness of the optimal strong-regime LQR control and trajectory** on `[0, T]` (`T > 0`):
any admissible linearized trajectory `(c, u)` achieving cost `≤ bolzaObjective ... c₁ u₁` coincides
everywhere on `[0, T]` with `(c₁, u₁)`. -/
theorem IsStrongLinearizedPMP.unique_optimal
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c₁_star : ℝ → EuclideanSpace ℝ (Fin n)} {chi zeta T : ℝ}
    (hchi : 0 ≤ chi) (hzeta : 0 ≤ zeta) (hT : 0 < T)
    {c₁₀ : EuclideanSpace ℝ (Fin n)}
    {c₁ p₁ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hpmp : IsStrongLinearizedPMP r c₁_star chi zeta T c₁₀ c₁ p₁ u₁)
    (hc₁_star : ContinuousOn c₁_star (Icc 0 T))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (htraj : IsLinearizedStateTrajectory r T c₁₀ c u) (hu : ContinuousOn u (Icc 0 T))
    (hopt : bolzaObjective c₁_star chi zeta T c u ≤ bolzaObjective c₁_star chi zeta T c₁ u₁) :
    (∀ t ∈ Icc 0 T, u t = u₁ t) ∧ (∀ t ∈ Icc 0 T, c t = c₁ t) := by
  have hle := hpmp.bolzaObjective_le hchi hzeta hT.le hc₁_star htraj hu
  have hgap_zero :
      bolzaObjective (fun _ ↦ 0) chi zeta T (fun t ↦ c t - c₁ t) (fun t ↦ u t - u₁ t) = 0 := by
    linarith [hpmp.bolzaObjective_sub_eq hT.le hc₁_star htraj hu]
  have hu_sub_zero := control_eq_zero_of_bolzaObjective_eq_zero hchi hzeta hT continuousOn_const
    (htraj.2.1.sub hpmp.1.2.1) (hu.sub hpmp.continuousOn_control) hgap_zero
  have hu_eq : ∀ t ∈ Icc 0 T, u t = u₁ t := fun t ht ↦ sub_eq_zero.mp (hu_sub_zero t ht)
  refine ⟨hu_eq, ?_⟩
  let A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ (fun x ↦ r x 0 0) 0
  let δc : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c t - c₁ t
  have hδc_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt δc (A₀ (δc t)) (Icc 0 T) t := fun t ht ↦ by
    refine ((htraj.2.2 t ht).sub (hpmp.1.2.2 t ht)).congr_deriv ?_
    simp only [A₀, δc, toLp_jacobianAtOrigin_mulVec, hu_eq t ht, map_sub]
    abel
  have hδc_zero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hδc_deriv
    (fun t _ ↦ A₀.le_opNorm (δc t)) (left_mem_Icc.mpr hT.le) (by simp [δc, htraj.1, hpmp.1.1])
  exact fun t ht ↦ sub_eq_zero.mp (hδc_zero t ht)

end LinearizedLQROptimality

end Papers.arxiv_2607_16188
