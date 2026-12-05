module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.FlowMapApprox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Flow-Map, Regularity, and Equilibrium Necessity Counterexamples

This module constructs compiling counterexamples for statement discrepancies and sharpness
boundaries in `arXiv:2602.13169v1`:

1. `shiftedConstantFamily` and `cor_appx_flow_map_constants_depend_on_paramSet_sup`: unit-diameter
   shifted-interval family (`diam(paramSet) = 1`, `horizon = 1`) proving constants in
   Corollaries 4.3 and 4.5 must
   depend on parameter amplitude rather than `(diam(paramSet), horizon)` alone.
2. `equilibrium_pointwise_necessity_counterexample`: proves both the `∀ᵐ t` guard (on a regular MFG
   perturbed at a single time `t = 1/2` where `0 < μ_t(0)`) and the positive-mass `0 < μ_t(x)` guard
   (on `zeroRateOptimalMFG` with `rateSet = [0, 1]`, strictly convex `f`, and `(μ_t)_1 = 0`) are
   necessary in `isMFGEquilibrium_iff_eq_sol_of_isRegular` vs. literal Section 2.1 / `fig:diagram`.
3. `nonUniformTerminalLipFamily` and `nonUniformTerminalLipFamily_counterexample`: smooth,
   `κ`-Lipschitz, Lasry–Lions monotone family where each `toMFG κ` is `IsRegularMFG` yet
   per-`κ` `η`-Lipschitz constants `L_g(κ)` diverge as `κ → 0`, refuting Assumption 2.2 without
   uniform `L_g` against `flowMap_jointly_lipschitz` and `u_stability_term_condition`.
4. `discontinuousParamFamily` and `discontinuousParamFamily_counterexample`: satisfies all uniform
   `toMFG κ` regularity conditions and the literal `∀ κ₁ κ₂, ∃ C` quantifier order of
   Assumption 2.2 (`main.tex:396`), yet refutes `flowMap_jointly_lipschitz` and
   `u_stability_term_condition` due to discontinuity at `κ = 0`.
5. `localHessianMfg` and `localHessianMfg_counterexample`: satisfies literal Assumption B.3
   (`\label{asmp:hamiltonian-hess}`, `main.tex:758`) on `(-3/2, 3/2)` without linking `W` to
   `oscBoundAt r₀ ≤ W`, yet `4 ≤ oscBoundAt r₀`, `H(0, ·)` fails `C^2` at `p = (0, 2)`,
   `¬ IsRegularMFG localHessianMfg`, and `D^2 H(1, Δ_1 g) = 0`.
6. `emptyParamFamily` and `emptyParamSet_no_probMeasure`: shows `IsParametricRegular` holds
   vacuously when `paramSet = ∅`, while `sample_complexity`'s measure hypothesis forces
   `paramSet.Nonempty`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_13169

/-! ## Shared 2-State Quadratic-Cost Dynamics Helpers -/

private noncomputable def quadSelector (lo hi c : ℝ) (x : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun y : Fin 2 ↦
    if y = x then -∑ z ∈ Finset.univ.erase x, max lo (min hi (c - (p.ofLp z - p.ofLp x) / 2))
    else max lo (min hi (c - (p.ofLp y - p.ofLp x) / 2)))

private theorem quadSelector_isOptimal {lo hi c : ℝ} (hle : lo ≤ hi) (x : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsOptimalRateSelector (Icc lo hi)
      (fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - c) ^ 2) (quadSelector lo hi c) x p := by
  let γ := quadSelector lo hi c x p
  have hγ_off : ∀ {y : Fin 2}, y ≠ x → γ.ofLp y = max lo (min hi (c - (p.ofLp y - p.ofLp x) / 2)) :=
    fun {y} hy ↦ by
      change (if y = x then _ else _) = _; exact ite_eq_right_iff.mpr fun h ↦ (hy h).elim
  have hmem : γ ∈ AdmissibleRateVec (Icc lo hi) x := by
    refine ⟨fun y hy ↦ by
      rw [hγ_off hy]; exact ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩, ?_⟩
    change (if x = x then _ else _) = -∑ z ∈ Finset.univ.erase x, _
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    exact congrArg (-·) (Finset.sum_congr rfl fun z hz ↦ (hγ_off (Finset.ne_of_mem_erase hz)).symm)
  refine ⟨hmem, fun a ha hne ↦ ?_⟩
  have hquad : ∀ u ∈ Icc lo hi, ∀ q : ℝ, let u₀ := max lo (min hi (c - q / 2));
      (u₀ - c) ^ 2 + u₀ * q ≤ (u - c) ^ 2 + u * q ∧
        (u ≠ u₀ → (u₀ - c) ^ 2 + u₀ * q < (u - c) ^ 2 + u * q) := fun u hu q ↦ by
    set u₀ : ℝ := max lo (min hi (c - q / 2))
    have hdiff : ((u - c) ^ 2 + u * q) - ((u₀ - c) ^ 2 + u₀ * q) =
        (u - u₀) ^ 2 + 2 * (u₀ - (c - q / 2)) * (u - u₀) := by ring
    have hcross : 0 ≤ (u₀ - (c - q / 2)) * (u - u₀) := by
      by_cases h1 : c - q / 2 ≤ lo
      · rw [show u₀ = lo by dsimp [u₀]; rw [min_eq_right (h1.trans hle), max_eq_left h1]]
        exact mul_nonneg (by linarith) (by linarith [hu.1])
      · by_cases h3 : hi ≤ c - q / 2
        · rw [show u₀ = hi by dsimp [u₀]; rw [min_eq_left h3, max_eq_right hle]]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hu.2])
        · rw [show u₀ = c - q / 2 by
            dsimp [u₀]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]]; simp
    exact ⟨by linarith [sq_nonneg (u - u₀)],
      fun hneq ↦ by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)]⟩
  have hinner_eq : ∀ b ∈ AdmissibleRateVec (Icc lo hi) x,
      ⟪b, p⟫ = ∑ y ∈ Finset.univ.erase x, b.ofLp y * (p.ofLp y - p.ofLp x) := fun b hb ↦ by
    rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hb.2]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_neg, Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  change (∑ y ∈ Finset.univ.erase x, (γ.ofLp y - c) ^ 2) + ⟪γ, p⟫ <
    (∑ y ∈ Finset.univ.erase x, (a.ofLp y - c) ^ 2) + ⟪a, p⟫
  rw [hinner_eq γ hmem, hinner_eq a ha, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hex_ne : ∃ y ∈ Finset.univ.erase x, a.ofLp y ≠ γ.ofLp y := by
    by_contra hall; push Not at hall; apply hne; ext y
    by_cases hy : y = x
    · subst hy; rw [ha.2, hmem.2]; exact congrArg (-·) (Finset.sum_congr rfl fun z hz ↦ hall z hz)
    · exact hall y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
  obtain ⟨y₀, hy₀, hne_y₀⟩ := hex_ne
  refine Finset.sum_lt_sum (fun y hy ↦ ?_) ⟨y₀, hy₀, ?_⟩
  · have hyx := Finset.ne_of_mem_erase hy
    rw [hγ_off hyx]; exact (hquad (a.ofLp y) (ha.1 y hyx) (p.ofLp y - p.ofLp x)).1
  · have hyx := Finset.ne_of_mem_erase hy₀
    rw [hγ_off hyx] at hne_y₀ ⊢
    exact (hquad (a.ofLp y₀) (ha.1 y₀ hyx) (p.ofLp y₀ - p.ofLp x)).2 hne_y₀

private theorem quadBox_hamiltonian_eq (M : FiniteStateMFG 2) (lo hi c : ℝ)
    (hlo : lo = c - 1) (hhi : hi = c + 1) (hrate : M.rateSet = Icc lo hi)
    (hact : M.runningActionCost = fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - c) ^ 2)
    (hsel : M.rateSelector = quadSelector lo hi c)
    (x : Fin 2) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ openGradBox 2 2 x) :
    M.hamiltonian x p = ∑ y ∈ Finset.univ.erase x, (c * p.ofLp y - (p.ofLp y) ^ 2 / 4) := by
  subst hlo; subst hhi
  let p₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun y : Fin 2 ↦ if y = x then 0 else p.ofLp y)
  have hp₀_sub : p₀ ∈ gradSubspace x := by simp [p₀]
  have hγ : IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p₀ := by
    rw [hrate, hact, hsel]; exact quadSelector_isOptimal (by linarith) x p₀
  rw [M.hamiltonian_congr_offDiag x (p₂ := p₀) (fun y hy ↦ by simp [p₀, hy]),
    M.hamiltonian_eq_of_isOptimalRateSelector hp₀_sub hγ, (sum_erase_mul_eq_inner _ hp₀_sub).symm,
    hact, hsel]
  change (∑ y ∈ Finset.univ.erase x, ((quadSelector (c - 1) (c + 1) c x p₀).ofLp y - c) ^ 2) +
      ∑ y ∈ Finset.univ.erase x, (quadSelector (c - 1) (c + 1) c x p₀).ofLp y * p₀.ofLp y = _
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyx : y ≠ x := Finset.ne_of_mem_erase hy
  have hp_lt := abs_lt.mp (hp y hyx)
  have hp₀_y : p₀.ofLp y = p.ofLp y := by simp [p₀, hyx]
  have hp₀_x : p₀.ofLp x = 0 := by simp [p₀]
  have hγ_y : (quadSelector (c - 1) (c + 1) c x p₀).ofLp y = c - p.ofLp y / 2 := by
    change (if y = x then _ else
      max (c - 1) (min (c + 1) (c - (p₀.ofLp y - p₀.ofLp x) / 2))) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim), hp₀_y, hp₀_x, sub_zero,
      min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [hγ_y, hp₀_y]; ring

private theorem quadBox_hamiltonian_reg (M : FiniteStateMFG 2) (lo hi c : ℝ)
    (hlo : lo = c - 1) (hhi : hi = c + 1) (hrate : M.rateSet = Icc lo hi)
    (hact : M.runningActionCost = fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - c) ^ 2)
    (hsel : M.rateSelector = quadSelector lo hi c)
    {W W' : ℝ} (hWW' : W < W') (hW' : W' ≤ 2) (x : Fin 2) :
    ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox 2 W' x) ∧
    LipschitzOnWith 0 (fderiv ℝ (fderiv ℝ (M.hamiltonian x))) (closedGradBox 2 W x) ∧
    ∀ p ∈ closedGradBox 2 W x, ∀ v ∈ gradSubspace x,
      fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p v v ≤ -2 * (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
  let Q (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    ∑ y ∈ Finset.univ.erase x, (c * p.ofLp y - (p.ofLp y) ^ 2 / 4)
  have hEqOn : EqOn (M.hamiltonian x) Q (openGradBox 2 2 x) := fun p hp ↦
    quadBox_hamiltonian_eq M lo hi c hlo hhi hrate hact hsel x hp
  have hEqOn' : EqOn (M.hamiltonian x) Q (openGradBox 2 W' x) :=
    hEqOn.mono (show openGradBox 2 W' x ⊆ openGradBox 2 2 x from
      fun _ hp y hy ↦ (hp y hy).trans_le hW')
  have hQ_smooth : ContDiff ℝ 2 Q := ContDiff.sum fun y _ ↦ by
    have hp := (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff (n := 2)
    exact (contDiff_const.mul hp).sub ((hp.pow 2).div_const 4)
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ∑ y ∈ Finset.univ.erase x, c • (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  let B2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ∑ y ∈ Finset.univ.erase x,
      (-(1 / 2 : ℝ)) • ((EuclideanSpace.proj y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
  have hQ_fderiv : ∀ p : EuclideanSpace ℝ (Fin 2), HasFDerivAt Q (L1 + B2 p) p := fun p ↦ by
    have hterm : ∀ y ∈ Finset.univ.erase x,
        HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * q.ofLp y - (q.ofLp y) ^ 2 / 4)
          (c • (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
            (-(1 / 2 : ℝ)) • (p.ofLp y •
              (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) p := fun y _ ↦ by
      have hp_d := (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := p)
      have hsq := (hp_d.pow 2).const_mul (1 / 4 : ℝ)
      rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * q.ofLp y - (q.ofLp y) ^ 2 / 4) =
          fun q ↦ c * q.ofLp y - (1 / 4 : ℝ) * (q.ofLp y) ^ 2 from funext fun _ ↦ by ring]
      refine ((hp_d.const_mul c).sub hsq).congr_fderiv ?_
      have hp_eq : (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p = p.ofLp y := rfl
      rw [hp_eq, show (2 : ℕ) - 1 = 1 from rfl, pow_one, two_nsmul]; module
    refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
    dsimp only [L1, B2]; rw [Finset.sum_add_distrib]; congr 1
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; rfl
  have hH_eq_fderiv2 : ∀ p ∈ closedGradBox 2 W x,
      fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p = B2 := fun p hp ↦ by
    have hp_open : p ∈ openGradBox 2 2 x :=
      closedGradBox_subset_openGradBox (hWW'.trans_le hW') x hp
    have hfd1_ev : fderiv ℝ (M.hamiltonian x) =ᶠ[𝓝 p] fderiv ℝ Q := by
      filter_upwards [(isOpen_openGradBox 2 2 x).mem_nhds hp_open] with q hq
      exact (Filter.eventuallyEq_of_mem ((isOpen_openGradBox 2 2 x).mem_nhds hq) hEqOn).fderiv_eq
    rw [hfd1_ev.fderiv_eq,
      show fderiv ℝ Q = fun q ↦ L1 + B2 q from funext fun q ↦ (hQ_fderiv q).fderiv]
    have h1 := (hasFDerivAt_const L1 p).add B2.hasFDerivAt
    rw [zero_add] at h1; exact h1.fderiv
  refine ⟨hQ_smooth.contDiffOn.congr hEqOn',
    LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ by
      rw [hH_eq_fderiv2 p hp, hH_eq_fderiv2 q hq, dist_self]; simp,
    fun p hp v hv ↦ ?_⟩
  rw [hH_eq_fderiv2 p hp]
  have hB2_eval : B2 v v = -(1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have hsum : B2 v v = ∑ y ∈ Finset.univ.erase x, -(1 / 2 : ℝ) * (v.ofLp y * v.ofLp y) := by
      simp [B2, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
    rw [hsum, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x), show v.ofLp x = 0 from hv,
      zero_pow two_ne_zero, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun y _ ↦ (sq (v.ofLp y)).symm)
  rw [hB2_eval]; linarith

private theorem quad2_isRegularMFG_constF (M : FiniteStateMFG 2)
    (hT : M.horizon = 1) (hrate : M.rateSet = Icc 1 3)
    (hact : M.runningActionCost = fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2)
    (hF : M.runningMeanFieldCost = fun _ _ ↦ 0)
    (hsel : M.rateSelector = quadSelector 1 3 2)
    (hg_diff : ∀ x : Fin 2, ∀ η ∈ probSimplexSet 2, DifferentiableAt ℝ (M.terminalCost x) η)
    {L_g : ℝ≥0}
    (hg_lip : ∀ x : Fin 2, LipschitzOnWith L_g (fderiv ℝ (M.terminalCost x)) (probSimplexSet 2))
    (hg_mono : IsLasryLionsMonotone M.terminalCost)
    {gLo gHi : ℝ} (hg_lo : ∀ x : Fin 2, ∀ η : ProbSimplex 2, gLo ≤ M.terminalCost x η)
    (hg_hi : ∀ x : Fin 2, ∀ η : ProbSimplex 2, M.terminalCost x η ≤ gHi)
    (hg_osc : gHi - gLo ≤ 1) :
    IsRegularMFG M := by
  have h2_mem : (2 : ℝ) ∈ M.rateSet := by rw [hrate]; norm_num
  have hosc : M.oscBoundAt 2 ≤ 1 := by
    have hle := M.oscBoundAt_le h2_mem (by rw [hT]; exact zero_le_one)
      (gLo := gLo) (gHi := gHi) (fLo := 0) (fConstHi := 0) (FLo := 0) (FHi := 0)
      hg_lo hg_hi
      (fun x a _ ↦ by rw [hact]; exact Finset.sum_nonneg fun y _ ↦ sq_nonneg _)
      (fun x ↦ by
        rw [hact]
        exact (Finset.sum_eq_zero fun y hy ↦ by
          simp [constRateVec_ofLp, Finset.ne_of_mem_erase hy]).le)
      (fun _ _ ↦ by rw [hF]) (fun _ _ ↦ by rw [hF])
    rw [hT] at hle; norm_num at hle; linarith
  have hconst_lip : LipschitzOnWith 0 (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)))
      (probSimplexSet 2) :=
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
      rw [show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 from by ext; simp]; simp
  refine ⟨by rw [hT]; exact zero_lt_one, ⟨2, h2_mem⟩, by rw [hrate]; exact isCompact_Icc,
    fun a ha ↦ by rw [hrate] at ha; exact le_trans zero_le_one ha.1,
    fun x ↦ by
      rw [hrate, hact]
      exact (continuous_finsetSum _ fun y _ ↦
        ((EuclideanSpace.proj y).continuous.sub continuous_const).pow 2).continuousOn,
    fun x p ↦ by rw [hrate, hact, hsel]; exact quadSelector_isOptimal (by norm_num) x p,
    fun x _ _ ↦ by rw [hF]; exact differentiableAt_const _,
    hg_diff, ⟨0, fun x ↦ by rw [hF]; exact hconst_lip⟩, ⟨L_g, hg_lip⟩,
    fun _ _ ↦ by simp [hF], hg_mono,
    1, 2, 1 / 4, 0, by norm_num, by norm_num, ⟨2, h2_mem, hosc⟩,
    fun x ↦ quadBox_hamiltonian_reg M 1 3 2 (by norm_num) (by norm_num)
      hrate hact hsel (by norm_num) le_rfl x⟩

private noncomputable def quad2ExactMu (η : ProbSimplex 2) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let z0 := (η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2
  WithLp.toLp 2 ![1 / 2 + Real.exp (-4 * t) * z0, 1 / 2 - Real.exp (-4 * t) * z0]

private theorem quad2ExactMu_sol (M : FiniteStateMFG 2)
    (hT : M.horizon = 1) (hrate : M.rateSet = Icc 1 3)
    (hact : M.runningActionCost = fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2)
    (hF : M.runningMeanFieldCost = fun _ _ ↦ 0)
    (hsel : M.rateSelector = quadSelector 1 3 2)
    (hg_state_indep : ∀ x : Fin 2, ∀ η' : EuclideanSpace ℝ (Fin 2),
      M.terminalCost x η' = M.terminalCost 0 η')
    (η : ProbSimplex 2) :
    let val : ℝ := M.terminalCost 0 (quad2ExactMu η 1)
    let u_c : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ val)
    IsMFGSystemSolutionOn M 0 η u_c (quad2ExactMu η) := by
  intro val u_c
  have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-4 * t) *
      ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hμ_cont : ContinuousOn (quad2ExactMu η) (Icc 0 M.horizon) := by
    refine Continuous.continuousOn ?_
    rw [continuous_iff_continuousAt]
    intro t
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.comp
      (continuousAt_pi.mpr fun x ↦ ?_)
    fin_cases x
    · exact (continuous_const.add hcont_exp).continuousAt
    · exact (continuous_const.sub hcont_exp).continuousAt
  have hz0_abs : |(η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [η.nonneg 0], by linarith [η.le_one 0]⟩
  have hμ_simp : ∀ t ∈ Icc 0 M.horizon, quad2ExactMu η t ∈ probSimplexSet 2 := fun t ht ↦ by
    rw [hT] at ht
    have hexp_pos : 0 ≤ Real.exp (-4 * t) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hprod_le :
        |Real.exp (-4 * t) * ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hexp_pos]
      exact (mul_le_mul hexp_le hz0_abs (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hpb := abs_le.mp hprod_le
    refine ⟨fun x ↦ ?_, ?_⟩
    · fin_cases x
      · change 0 ≤ 1 / 2 + Real.exp (-4 * t) * ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2)
        linarith [hpb.1]
      · change 0 ≤ 1 / 2 - Real.exp (-4 * t) * ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2)
        linarith [hpb.2]
    · rw [Fin.sum_univ_two]
      change (1 / 2 + Real.exp (-4 * t) * _) + (1 / 2 - Real.exp (-4 * t) * _) = 1; ring
  have hμ_0 : quad2ExactMu η 0 = (η : EuclideanSpace ℝ (Fin 2)) := by
    have hsum := η.sum_eq_one; rw [Fin.sum_univ_two] at hsum
    ext x; fin_cases x
    · change 1 / 2 + Real.exp (-4 * 0) * ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2) = _
      simp
    · change 1 / 2 - Real.exp (-4 * 0) * ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2) = _
      simp; linarith
  have hγ0 : ∀ y : Fin 2, M.rateSelector y 0 = constRateVec y 2 := fun y ↦ by
    rw [hsel]; ext z
    change (if z = y then -∑ _ ∈ Finset.univ.erase y, max (1 : ℝ) (min 3 (2 - (0 - 0) / 2))
      else max 1 (min 3 (2 - (0 - 0) / 2))) = (if z = y then -(((2 : ℝ) - 1) * 2) else 2)
    have h2 : max (1 : ℝ) (min 3 (2 - (0 - 0) / 2)) = 2 := by norm_num
    simp_rw [h2]; split_ifs with hz
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
        Fintype.card_fin]; norm_num
    · rfl
  refine ⟨by rw [hT]; exact zero_le_one, continuousOn_const, hμ_cont, hμ_simp, hμ_0,
    fun x ↦ by
      change val = M.terminalCost x (quad2ExactMu η M.horizon)
      rw [hT, hg_state_indep x],
    fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
  · have hgd : discreteGrad (u_c t) x = 0 := by ext y; simp [u_c, discreteGrad_ofLp]
    have hH0 : M.hamiltonian x 0 = 0 := by
      rw [quadBox_hamiltonian_eq M 1 3 2 (by norm_num) (by norm_num) hrate hact hsel x (p := 0)
        (fun _ _ ↦ by simp)]; simp
    change HasDerivWithinAt (fun _ : ℝ ↦ val)
      (-M.extHamiltonian x (quad2ExactMu η t) (discreteGrad (u_c t) x)) (Icc 0 M.horizon) t
    rw [FiniteStateMFG.extHamiltonian_def, hgd, hH0, hF, add_zero, neg_zero]
    exact hasDerivWithinAt_const t (Icc 0 M.horizon) val
  · have hgd : ∀ y : Fin 2, discreteGrad (u_c t) y = 0 := fun y ↦ by
      ext z; simp [u_c, discreteGrad_ofLp]
    have hsum0 : ∑ y : Fin 2, (quad2ExactMu η t).ofLp y *
          (M.rateSelector y (discreteGrad (u_c t) y)).ofLp 0 =
        -4 * Real.exp (-4 * t) * ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2) := by
      simp_rw [hgd, hγ0]; rw [Fin.sum_univ_two]; simp [constRateVec_ofLp, quad2ExactMu]; ring
    have hsum1 : ∑ y : Fin 2, (quad2ExactMu η t).ofLp y *
          (M.rateSelector y (discreteGrad (u_c t) y)).ofLp 1 =
        4 * Real.exp (-4 * t) * ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2) := by
      simp_rw [hgd, hγ0]; rw [Fin.sum_univ_two]; simp [constRateVec_ofLp, quad2ExactMu]; ring
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * s) *
        ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2))
        (-4 * Real.exp (-4 * t) * ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2)) t :=
      ((((hasDerivAt_id' t).const_mul (-4 : ℝ)).exp).mul_const
        ((η : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2)).congr_deriv (by ring)
    fin_cases x
    · change HasDerivWithinAt (fun s ↦ (quad2ExactMu η s).ofLp 0)
        (∑ y : Fin 2, (quad2ExactMu η t).ofLp y *
          (M.rateSelector y (discreteGrad (u_c t) y)).ofLp 0) (Icc 0 M.horizon) t
      rw [hsum0]
      exact ((hasDerivAt_const t (1 / 2 : ℝ)).add hexp_d).congr_deriv (by ring)
        |>.hasDerivWithinAt
    · change HasDerivWithinAt (fun s ↦ (quad2ExactMu η s).ofLp 1)
        (∑ y : Fin 2, (quad2ExactMu η t).ofLp y *
          (M.rateSelector y (discreteGrad (u_c t) y)).ofLp 1) (Icc 0 M.horizon) t
      rw [hsum1]
      exact ((hasDerivAt_const t (1 / 2 : ℝ)).sub hexp_d).congr_deriv (by ring)
        |>.hasDerivWithinAt

/-! ## 1. Erratum Counterexample: Constants Must Depend on Parameter Amplitude -/

/-- Shifted constant-terminal-cost MFG family on `d = 2` states with `horizon = 1`,
`paramTerminalCost κ _ _ = 2 * κ.ofLp 0`, and `paramSet = [R, R + 1]` (`Metric.diam = 1`). -/
def shiftedConstantFamily (R : ℝ) : ParametricMFGFamily 2 1 where
  horizon := 1
  rateSet := Icc 1 3
  runningActionCost := fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2
  runningMeanFieldCost := fun _ _ ↦ 0
  paramSet := {κ : EuclideanSpace ℝ (Fin 1) | κ.ofLp 0 ∈ Icc R (R + 1)}
  paramTerminalCost := fun κ _ _ ↦ 2 * κ.ofLp 0
  rateSelector := quadSelector 1 3 2

private theorem shiftedConstantFamily_isRegular (R : ℝ) :
    IsParametricRegular (shiftedConstantFamily R) := by
  let fam := shiftedConstantFamily R
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hosc : ∀ κ ∈ fam.paramSet, (fam.toMFG κ).oscBoundAt 2 ≤ 1 := fun κ _ ↦ by
    have hle := (fam.toMFG κ).oscBoundAt_le (r₀ := 2) (by norm_num : (2 : ℝ) ∈ Icc 1 3)
      zero_le_one (gLo := 2 * κ.ofLp 0) (gHi := 2 * κ.ofLp 0) (fLo := 0) (fConstHi := 0)
      (FLo := 0) (FHi := 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (fun x a _ ↦ show 0 ≤ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2 from
        Finset.sum_nonneg fun y _ ↦ sq_nonneg _)
      (fun x ↦ by
        change ∑ y ∈ Finset.univ.erase x, ((constRateVec x 2).ofLp y - 2) ^ 2 ≤ 0
        exact (Finset.sum_eq_zero fun y hy ↦ by
          simp [constRateVec_ofLp, Finset.ne_of_mem_erase hy]).le)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    norm_num at hle; linarith
  have h2_mem : (2 : ℝ) ∈ (shiftedConstantFamily R).rateSet := by
    change (2 : ℝ) ∈ Icc 1 3; norm_num
  have hconst_lip : ∀ c : ℝ,
      LipschitzOnWith 0 (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)) (probSimplexSet 2) :=
    fun c ↦ LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
      rw [show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = 0 from by ext; simp]; simp
  refine ⟨e1.isClosedEmbedding.isCompact_preimage isCompact_Icc, zero_lt_one, ⟨2, h2_mem⟩,
    isCompact_Icc,
    fun a (ha : a ∈ Icc (1 : ℝ) 3) ↦ by change 0 ≤ a; linarith [ha.1],
    fun x ↦ by
      change ContinuousOn (fun a : EuclideanSpace ℝ (Fin 2) ↦
        ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2) (AdmissibleRateVec (Icc 1 3) x)
      exact (continuous_finsetSum _ fun y _ ↦
        ((EuclideanSpace.proj y).continuous.sub continuous_const).pow 2).continuousOn,
    fun x p ↦ quadSelector_isOptimal (lo := 1) (hi := 3) (c := 2) (by norm_num) x p,
    fun _ _ _ ↦ differentiableAt_const _, ⟨0, fun _ ↦ hconst_lip 0⟩,
    fun _ _ ↦ by change 0 ≤ ∑ _ : Fin 2, ((0 : ℝ) - 0) * _; simp,
    ⟨0, fun κ _ _ ↦ ⟨fun _ _ ↦ differentiableAt_const _, hconst_lip (2 * κ.ofLp 0)⟩⟩,
    fun κ _ _ _ ↦ by change 0 ≤ ∑ _ : Fin 2, (2 * κ.ofLp 0 - 2 * κ.ofLp 0) * _; simp,
    ⟨1, 2, 1 / 4, 0, by norm_num, by norm_num, ⟨2, h2_mem, hosc⟩,
      fun κ _ x ↦ quadBox_hamiltonian_reg (fam.toMFG κ) 1 3 2 (by norm_num) (by norm_num)
        rfl rfl rfl (by norm_num) le_rfl x⟩,
    ⟨2, zero_lt_two, fun κ₁ _ κ₂ _ _ _ _ ↦ by
      change |2 * κ₁.ofLp 0 - 2 * κ₂.ofLp 0| ≤ 2 * ‖κ₁ - κ₂‖
      rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (κ₁ - κ₂) 0) zero_le_two⟩⟩

private theorem shiftedConstantFamily_flowMap_eq (R : ℝ) {κ : EuclideanSpace ℝ (Fin 1)}
    (hκ : κ ∈ (shiftedConstantFamily R).paramSet) (η : ProbSimplex 2) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (shiftedConstantFamily R).flowMap t η κ = WithLp.toLp 2 (fun _ : Fin 2 ↦ 2 * κ.ofLp 0) := by
  let M := (shiftedConstantFamily R).toMFG κ
  have hsol := quad2ExactMu_sol M rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) η
  have heq := M.eqOn_sol_of_isMFGSystemSolutionOn
    ((shiftedConstantFamily_isRegular R).isRegularMFG hκ) ⟨le_rfl, zero_le_one⟩ hsol
  rw [ParametricMFGFamily.flowMap_def]; exact (heq.1 ht).symm

private theorem diam_shiftedConstantFamily_paramSet (R : ℝ) :
    Metric.diam (shiftedConstantFamily R).paramSet = 1 := by
  have hdist : ∀ κ₁ κ₂ : EuclideanSpace ℝ (Fin 1), dist κ₁ κ₂ = |κ₁.ofLp 0 - κ₂.ofLp 0| := by
    intro κ₁ κ₂; rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun κ₁ hκ₁ κ₂ hκ₂ ↦ by
    rw [hdist]; exact abs_le.mpr ⟨by linarith [hκ₁.1, hκ₂.2], by linarith [hκ₁.2, hκ₂.1]⟩) ?_
  have h1 := Metric.dist_le_diam_of_mem (shiftedConstantFamily_isRegular R).1.isBounded
    (show WithLp.toLp 2 (fun _ : Fin 1 ↦ R) ∈ (shiftedConstantFamily R).paramSet from
      ⟨le_rfl, by linarith⟩)
    (show WithLp.toLp 2 (fun _ : Fin 1 ↦ R + 1) ∈ (shiftedConstantFamily R).paramSet from
      ⟨by linarith, le_rfl⟩)
  rw [hdist] at h1
  have habs : |R - (R + 1)| = 1 := by rw [show R - (R + 1) = -1 by ring]; norm_num
  change |R - (R + 1)| ≤ _ at h1; linarith

/-- **Erratum counterexample for Corollaries 4.3 and 4.5**: for every `c, C > 0`, choosing
`R = max C 1 + 1 > 1` yields the regular parametric MFG family `shiftedConstantFamily R` with
`horizon = 1` and `Metric.diam paramSet = 1`, yet at `K = 1` no network
`Ψ ∈ nnClass (2 + 1 + 1) 2 W L K` acting on raw `(t, η, κ)` tuples achieves uniform error
`≤ C * K ^ (-1 / 5)`. Hence constants cannot depend solely on `(diam(paramSet), horizon)`. -/
theorem cor_appx_flow_map_constants_depend_on_paramSet_sup :
    ∀ c C : ℝ, 0 < c → 0 < C →
      ∃ (R : ℝ) (W L : ℕ) (K : ℝ),
        1 < R ∧
        IsParametricRegular (shiftedConstantFamily R) ∧
        (shiftedConstantFamily R).horizon = 1 ∧
        Metric.diam (shiftedConstantFamily R).paramSet = 1 ∧
        1 ≤ K ∧
        c * (2 : ℝ) * K ^ ((2 * ((2 : ℝ) + (1 : ℝ)) + 3) / (2 * ((2 : ℝ) + (1 : ℝ)) + 4)) ≤
          (W : ℝ) ∧
        2 * ⌈Real.log ((2 + 1 + 1 : ℕ) : ℝ)⌉₊ + 2 ≤ L ∧
        ∀ Ψ : ReLUNetwork (2 + 1 + 1) 2 L, InNNClass Ψ W K →
          ∃ t ∈ Icc 0 (shiftedConstantFamily R).horizon,
            ∃ η : ProbSimplex 2, ∃ κ ∈ (shiftedConstantFamily R).paramSet,
              C * K ^ (-(1 : ℝ) / ((2 : ℝ) + (1 : ℝ) + 2)) <
                ‖(shiftedConstantFamily R).flowMap t η κ -
                  Ψ.evalEuclidean (WithLp.toLp 2 (flowMapInput t η κ))‖ := by
  intro c C hc hC; let R : ℝ := max C 1 + 1
  have hR_gt1 : 1 < R := by dsimp [R]; linarith [le_max_right C 1]
  refine ⟨R, ⌈c * (2 : ℝ)⌉₊, 2 * ⌈Real.log ((2 + 1 + 1 : ℕ) : ℝ)⌉₊ + 2, 1, hR_gt1,
    shiftedConstantFamily_isRegular R, rfl, diam_shiftedConstantFamily_paramSet R, le_rfl,
    by rw [Real.one_rpow, mul_one]; exact Nat.le_ceil _, le_rfl, fun Ψ hΨ ↦ ?_⟩
  let κ_hi : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ R + 1)
  have hκ_hi : κ_hi ∈ (shiftedConstantFamily R).paramSet := ⟨by linarith, le_rfl⟩
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, basisSimplex 0, κ_hi, hκ_hi, ?_⟩
  set x := flowMapInput (0 : ℝ) (basisSimplex (0 : Fin 2)) κ_hi
  have hflow := shiftedConstantFamily_flowMap_eq R hκ_hi (basisSimplex 0) 0 ⟨le_rfl, zero_le_one⟩
  have hfold_le : max (Finset.univ.fold max 0 (fun r : Fin 4 ↦ |x r|)) 1 ≤ R + 1 := by
    refine max_le ((fold_max_zero_le_iff _ _).mpr ⟨by linarith, fun r ↦ ?_⟩) (by linarith)
    fin_cases r
    · change |(0 : ℝ)| ≤ R + 1; simp; linarith
    · change |(1 : ℝ)| ≤ R + 1; norm_num; linarith
    · change |(0 : ℝ)| ≤ R + 1; simp; linarith
    · change |R + 1| ≤ R + 1; rw [abs_of_pos (by linarith)]
  have hΨ_bd : |Ψ.eval x 0| ≤ R + 1 := by
    rw [inNNClass_def] at hΨ
    exact (Ψ.abs_eval_le x 0).trans
      ((mul_le_mul hΨ.2 hfold_le (by positivity) zero_le_one).trans_eq (one_mul _))
  have hcoord_le : |((shiftedConstantFamily R).flowMap 0 (basisSimplex 0) κ_hi -
        Ψ.evalEuclidean (WithLp.toLp 2 x)).ofLp 0| ≤
      ‖(shiftedConstantFamily R).flowMap 0 (basisSimplex 0) κ_hi -
        Ψ.evalEuclidean (WithLp.toLp 2 x)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
      ((shiftedConstantFamily R).flowMap 0 (basisSimplex 0) κ_hi -
        Ψ.evalEuclidean (WithLp.toLp 2 x)) 0
  have hgap : R + 1 ≤ |((shiftedConstantFamily R).flowMap 0 (basisSimplex 0) κ_hi -
      Ψ.evalEuclidean (WithLp.toLp 2 x)).ofLp 0| := by
    rw [PiLp.sub_apply, hflow, ReLUNetwork.ofLp_evalEuclidean]
    change R + 1 ≤ |2 * (R + 1) - Ψ.eval x 0|
    rw [abs_of_pos (by linarith [(abs_le.mp hΨ_bd).2])]; linarith [(abs_le.mp hΨ_bd).2]
  rw [Real.one_rpow, mul_one]; linarith [le_max_left C 1]

/-! ## 2. Pointwise vs. `∀ᵐ t` and Positive-Mass Guards in Equilibrium Necessity -/

/-- Two-state MFG with `rateSet = [0, 1]`, strictly convex quadratic action cost `∑_{y ≠ x} a_y^2`,
and `F = g = 0`: every cost and selector condition of Section 2.1 holds with unique system
solution `(0, basisSimplex 0)`, while `(μ_t)_1 = 0` everywhere on `[0, 1]`. -/
def zeroRateOptimalMFG : FiniteStateMFG 2 where
  horizon := 1
  rateSet := Icc 0 1
  runningActionCost := fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y) ^ 2
  runningMeanFieldCost := fun _ _ ↦ 0
  terminalCost := fun _ _ ↦ 0
  rateSelector := quadSelector 0 1 0

/-- **Necessity of `∀ᵐ t` and `0 < μ_t(x)` in `isMFGEquilibrium_iff_eq_sol_of_isRegular`**:
(a) on the regular MFG `(shiftedConstantFamily 0).toMFG 0`, perturbing the equilibrium control at
`t = 1/2` preserves `IsMFGEquilibrium` even though `0 < (measureSol η₀ (1/2)).ofLp 0`;
(b) on `zeroRateOptimalMFG` (satisfying optimal selector, strictly convex action cost, and smooth
monotone `F = g = 0`), setting row `1` (where `(μ t)_1 = 0`) to `1/2` gives an `IsMFGEquilibrium`
that differs from `equilibriumControl u t 1 0 = 0` at every `t ∈ [0, 1]`. -/
theorem equilibrium_pointwise_necessity_counterexample :
    (∃ (M : FiniteStateMFG 2) (η₀ : ProbSimplex 2) (α : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsRegularMFG M ∧ IsMFGEquilibrium M η₀ α (M.measureSol η₀) ∧
      (1 / 2 : ℝ) ∈ Icc 0 M.horizon ∧ 0 < (M.measureSol η₀ (1 / 2)).ofLp 0 ∧
      α (1 / 2) 0 1 ≠ M.equilibriumControl (M.valueSol η₀) (1 / 2) 0 1) ∧
    (∃ (η₀ : ProbSimplex 2) (α_alt : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
        (μ₀ : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < zeroRateOptimalMFG.horizon ∧
      zeroRateOptimalMFG.rateSet.Nonempty ∧
      IsCompact zeroRateOptimalMFG.rateSet ∧
      zeroRateOptimalMFG.rateSet ⊆ Ici 0 ∧
      (∀ x : Fin 2, ContinuousOn (zeroRateOptimalMFG.runningActionCost x)
        (AdmissibleRateVec zeroRateOptimalMFG.rateSet x)) ∧
      (∀ x : Fin 2, ∀ p : EuclideanSpace ℝ (Fin 2),
        IsOptimalRateSelector zeroRateOptimalMFG.rateSet zeroRateOptimalMFG.runningActionCost
          zeroRateOptimalMFG.rateSelector x p) ∧
      IsMFGSystemSolution zeroRateOptimalMFG η₀ 0 μ₀ ∧
      IsMFGEquilibrium zeroRateOptimalMFG η₀ α_alt μ₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (μ₀ t).ofLp 1 = 0 ∧ α_alt t 1 0 = 1 / 2 ∧
        ∀ u μ : ℝ → EuclideanSpace ℝ (Fin 2), IsMFGSystemSolution zeroRateOptimalMFG η₀ u μ →
          α_alt t 1 0 ≠ zeroRateOptimalMFG.equilibriumControl u t 1 0) := by
  constructor
  · let M := (shiftedConstantFamily 0).toMFG 0
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (shiftedConstantFamily 0).paramSet :=
      ⟨by simp, by simp⟩
    have hreg : IsRegularMFG M := (shiftedConstantFamily_isRegular 0).isRegularMFG h0_mem
    let η₀ : ProbSimplex 2 := basisSimplex 0
    let α : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t x y ↦
      if t = 1 / 2 then (constRateVec x 3).ofLp y else (constRateVec x 2).ofLp y
    have hα_adm : IsAdmissibleControl M.rateSet 0 M.horizon α := by
      refine ⟨fun x y ↦ ?_, fun t _ x ↦ ?_⟩
      · have hset : MeasurableSet {t : Icc (0 : ℝ) M.horizon | (t : ℝ) = 1 / 2} :=
          (measurableSet_singleton (1 / 2 : ℝ)).preimage continuous_subtype_val.measurable
        exact measurable_const.ite hset measurable_const
      · change WithLp.toLp 2 (α t x) ∈ AdmissibleRateVec (Icc 1 3) x
        by_cases ht : t = 1 / 2
        · have heq : WithLp.toLp 2 (α t x) = constRateVec x 3 := by
            ext y; dsimp [α]; split_ifs <;> rfl
          rw [heq]; exact constRateVec_mem_admissibleRateVec x (by norm_num)
        · have heq : WithLp.toLp 2 (α t x) = constRateVec x 2 := by
            ext y; dsimp [α]; split_ifs <;> rfl
          rw [heq]; exact constRateVec_mem_admissibleRateVec x (by norm_num)
    have hsol := quad2ExactMu_sol M rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) η₀
    have heq_sol := M.eqOn_sol_of_isMFGSystemSolutionOn hreg ⟨le_rfl, zero_le_one⟩ hsol
    have hu_eq : ∀ t ∈ Icc (0 : ℝ) 1, M.valueSol η₀ t = 0 := fun t ht ↦ by
      change M.valueSolOn 0 η₀ t = 0
      rw [← heq_sol.1 (show t ∈ Icc 0 M.horizon from ht)]
      ext x; change 2 * (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0; simp
    have hae : ∀ᵐ t ∂volume.restrict (Icc 0 M.horizon), ∀ x y : Fin 2,
        0 < (M.measureSol η₀ t).ofLp x →
        α t x y = M.equilibriumControl (M.valueSol η₀) t x y := by
      have hne_ae : ∀ᵐ t : ℝ, t ≠ 1 / 2 := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne_ae] with
        t ht hne x y _
      have hu0 := hu_eq t ht
      rw [FiniteStateMFG.equilibriumControl_apply, hu0, discreteGrad_zero]
      have hsel0 : M.rateSelector x 0 = constRateVec x 2 := by
        ext z
        change (if z = x then -∑ _ ∈ Finset.univ.erase x, max (1 : ℝ) (min 3 (2 - (0 - 0) / 2))
          else max 1 (min 3 (2 - (0 - 0) / 2))) = (if z = x then -(((2 : ℝ) - 1) * 2) else 2)
        have h2 : max (1 : ℝ) (min 3 (2 - (0 - 0) / 2)) = 2 := by norm_num
        simp_rw [h2]; split_ifs with hz
        · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
            Fintype.card_fin]; norm_num
        · rfl
      rw [hsel0]
      change (if t = 1 / 2 then (constRateVec x 3).ofLp y else (constRateVec x 2).ofLp y) =
        (constRateVec x 2).ofLp y
      exact ite_eq_right_iff.mpr fun h12 ↦ (hne h12).elim
    refine ⟨M, η₀, α, hreg,
      (M.isMFGEquilibrium_iff_eq_sol_of_isRegular hreg η₀).mpr ⟨hα_adm, fun _ _ ↦ rfl, hae⟩,
      ⟨by norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩, ?_, ?_⟩
    · change 0 < (M.measureSolOn 0 η₀ (1 / 2)).ofLp 0
      rw [← heq_sol.2 ⟨by norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩]
      change 0 < 1 / 2 + Real.exp (-4 * (1 / 2)) *
        ((η₀ : EuclideanSpace ℝ (Fin 2)).ofLp 0 - 1 / 2)
      have hη0 : (η₀ : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 1 := by simp [η₀, basisSimplex_ofLp]
      rw [hη0]; positivity
    · have hu_half := hu_eq (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [FiniteStateMFG.equilibriumControl_apply, hu_half, discreteGrad_zero]
      have hval1 : α (1 / 2) 0 1 = 3 := by simp [α, constRateVec_ofLp]
      have hval2 : (M.rateSelector 0 0).ofLp 1 = 2 := by
        change max (1 : ℝ) (min 3 (2 - (0 - 0) / 2)) = 2; norm_num
      rw [hval1, hval2]; norm_num
  · let η₀ : ProbSimplex 2 := basisSimplex 0
    let μ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (η₀ : EuclideanSpace ℝ (Fin 2))
    let α_alt : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ x y ↦
      if x = 0 then 0 else (constRateVec 1 (1 / 2)).ofLp y
    have hγ : ∀ x p, IsOptimalRateSelector zeroRateOptimalMFG.rateSet
        zeroRateOptimalMFG.runningActionCost zeroRateOptimalMFG.rateSelector x p := fun x p ↦ by
      simpa [zeroRateOptimalMFG] using
        quadSelector_isOptimal (lo := 0) (hi := 1) (c := 0) zero_le_one x p
    have hf_cont : ∀ x : Fin 2, ContinuousOn (zeroRateOptimalMFG.runningActionCost x)
        (AdmissibleRateVec zeroRateOptimalMFG.rateSet x) := fun x ↦ by
      change ContinuousOn (fun a : EuclideanSpace ℝ (Fin 2) ↦
        ∑ y ∈ Finset.univ.erase x, (a.ofLp y) ^ 2) _
      exact (continuous_finsetSum _ fun y _ ↦
        (EuclideanSpace.proj y).continuous.pow 2).continuousOn
    have hγ0 : ∀ y : Fin 2, zeroRateOptimalMFG.rateSelector y 0 = 0 := fun y ↦ by
      ext z
      change (if z = y then -∑ _ ∈ Finset.univ.erase y, max (0 : ℝ) (min 1 (0 - (0 - 0) / 2))
        else max 0 (min 1 (0 - (0 - 0) / 2))) = 0
      have h0 : max (0 : ℝ) (min 1 (0 - (0 - 0) / 2)) = 0 := by norm_num
      simp_rw [h0]; split_ifs <;> simp
    have hsol0 : IsMFGSystemSolution zeroRateOptimalMFG η₀ 0 μ₀ := by
      refine ⟨zero_le_one, continuousOn_const, continuousOn_const, fun _ _ ↦ η₀.2, rfl,
        fun _ ↦ rfl, fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
      · have hH0 : zeroRateOptimalMFG.hamiltonian x 0 = 0 := by
          rw [zeroRateOptimalMFG.hamiltonian_eq_of_isOptimalRateSelector (by simp) (hγ x 0),
            hγ0 x]
          simp [zeroRateOptimalMFG]
        change HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
          (-(zeroRateOptimalMFG.hamiltonian x (discreteGrad 0 x) + 0)) (Icc 0 1) t
        rw [discreteGrad_zero, hH0, add_zero, neg_zero]; exact hasDerivWithinAt_const t _ 0
      · have hsum0 : ∑ y : Fin 2, (μ₀ t).ofLp y *
            (zeroRateOptimalMFG.rateSelector y (discreteGrad 0 y)).ofLp x = 0 := by
          simp [discreteGrad_zero, hγ0]
        rw [show (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t = 0 from rfl, hsum0]
        exact hasDerivWithinAt_const t (Icc 0 1) ((η₀ : EuclideanSpace ℝ (Fin 2)).ofLp x)
    have hα_adm : IsAdmissibleControl zeroRateOptimalMFG.rateSet 0 zeroRateOptimalMFG.horizon
        α_alt := by
      refine isAdmissibleControl_of_continuousOn continuousOn_const fun _ _ x ↦ ?_
      change WithLp.toLp 2 (α_alt 0 x) ∈ AdmissibleRateVec (Icc 0 1) x
      fin_cases x <;> dsimp
      · rw [show WithLp.toLp 2 (α_alt 0 0) = constRateVec 0 0 by
            ext y; simp [α_alt, constRateVec_ofLp]]
        exact constRateVec_mem_admissibleRateVec 0 (by norm_num)
      · rw [show WithLp.toLp 2 (α_alt 0 1) = constRateVec 1 (1 / 2) by ext y; simp [α_alt]]
        exact constRateVec_mem_admissibleRateVec 1 (by norm_num)
    have hlaw_alt : IsStateLawFrom 0 1 η₀ α_alt μ₀ := by
      refine ⟨continuousOn_const, rfl, fun _ _ ↦ η₀.2, fun t _ x ↦ ?_⟩
      have hsum : ∀ s : ℝ, ∑ y : Fin 2, (μ₀ s).ofLp y * α_alt s y x = 0 := fun s ↦ by
        rw [Fin.sum_univ_two]
        simp [μ₀, η₀, basisSimplex_ofLp, α_alt]
      simp_rw [hsum, intervalIntegral.integral_zero, add_zero]; rfl
    have hμ_eq : EqOn μ₀ (stateLawFrom 0 1 η₀ α_alt) (Icc 0 1) :=
      eqOn_stateLawFrom_of_isStateLawFrom (A := Icc 0 1) zero_le_one (fun _ h ↦ h.1)
        isCompact_Icc.bddAbove η₀ hα_adm hlaw_alt
    have hcost_alt : zeroRateOptimalMFG.costFunctional η₀ α_alt μ₀ = 0 := by
      rw [FiniteStateMFG.costFunctional_def, show zeroRateOptimalMFG.horizon = 1 from rfl]
      have hzero_int : EqOn (fun t ↦ ∑ x : Fin 2, (stateLawFrom 0 1 η₀ α_alt t).ofLp x *
            (zeroRateOptimalMFG.runningActionCost x (WithLp.toLp 2 (α_alt t x)) +
              zeroRateOptimalMFG.runningMeanFieldCost x (μ₀ t)))
          (fun _ ↦ 0) (Icc 0 1) := fun t ht ↦ by
        have hμ_t : stateLawFrom 0 1 η₀ α_alt t = μ₀ t := (hμ_eq ht).symm
        dsimp only
        rw [hμ_t, Fin.sum_univ_two]
        have h1 : (μ₀ t).ofLp 1 = 0 := by simp [μ₀, η₀, basisSimplex_ofLp]
        simp [h1, zeroRateOptimalMFG, α_alt]
      rw [intervalIntegral.integral_congr
          (fun t ht ↦ hzero_int (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)),
        intervalIntegral.integral_zero, zero_add]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [zeroRateOptimalMFG]
    have heq_alt : IsMFGEquilibrium zeroRateOptimalMFG η₀ α_alt μ₀ := by
      refine ⟨hα_adm, fun α' hα' ↦ ?_, fun t ht ↦ hμ_eq ht⟩
      rw [hcost_alt, FiniteStateMFG.costFunctional_def,
        show zeroRateOptimalMFG.horizon = 1 from rfl]
      have hlaw' := isStateLawFrom_stateLawFrom (A := Icc 0 1) zero_le_one (fun _ h ↦ h.1)
        isCompact_Icc.bddAbove η₀ hα'
      have hterm0 : ∑ x : Fin 2, (stateLawFrom 0 1 η₀ α' 1).ofLp x *
          zeroRateOptimalMFG.terminalCost x (μ₀ 1) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [zeroRateOptimalMFG]
      rw [hterm0, add_zero]
      refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        Finset.sum_nonneg fun x _ ↦ mul_nonneg ((hlaw'.2.2.1 t ht).1 x) ?_
      change 0 ≤ (∑ y ∈ Finset.univ.erase x, (α' t x y) ^ 2) + 0
      exact add_nonneg (Finset.sum_nonneg fun y _ ↦ sq_nonneg _) le_rfl
    have huniq_u : ∀ u μ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsMFGSystemSolution zeroRateOptimalMFG η₀ u μ → EqOn u 0 (Icc 0 1) := by
      intro u μ hsol t ht
      obtain ⟨L_hjb, hLhjb_pos, hL_hjb⟩ := hjbFieldOfMeasure_lipschitzWith zeroRateOptimalMFG
        ⟨0, by change (0 : ℝ) ∈ Icc 0 1; norm_num⟩ isCompact_Icc hf_cont
      have hCF : ∀ x : Fin 2, LipschitzOnWith 0 (zeroRateOptimalMFG.runningMeanFieldCost x)
          (probSimplexSet 2) := fun x ↦
        LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp [zeroRateOptimalMFG]
      have hgr := hjb_backward_gronwall_bound (M₁ := zeroRateOptimalMFG) (M₂ := zeroRateOptimalMFG)
        rfl rfl rfl hLhjb_pos hL_hjb hCF le_rfl hsol.2.1 hsol.2.2.2.1 hsol.2.2.2.2.2.2.1
        continuousOn_const hsol0.2.2.2.1 hsol0.2.2.2.2.2.2.1 le_rfl (by norm_num : (0 : ℝ) ≤ 2)
        (δ_T := 0) (M_μ := 2)
        (by
          rw [show (u zeroRateOptimalMFG.horizon : EuclideanSpace ℝ (Fin 2)) = 0 from by
            ext x; exact hsol.2.2.2.2.2.1 x]
          simp)
        (fun s hs ↦ (norm_sub_le (μ s) (μ₀ s)).trans (by
          linarith [norm_le_one_of_mem_probSimplexSet (hsol.2.2.2.1 s hs),
            norm_le_one_of_mem_probSimplexSet (hsol0.2.2.2.1 s hs)]))
        t ht
      simp only [NNReal.coe_zero, mul_zero, zero_mul, zero_div, add_zero] at hgr
      have hgr0 : ‖u t‖ ≤ 0 := by convert hgr using 2; ext x; simp
      change u t = 0
      exact norm_le_zero_iff.mp hgr0
    refine ⟨η₀, α_alt, μ₀, zero_lt_one, ⟨0, by change (0 : ℝ) ∈ Icc 0 1; norm_num⟩,
      isCompact_Icc, fun _ h ↦ h.1, hf_cont, hγ, hsol0, heq_alt,
      fun t ht ↦ ⟨by simp [μ₀, η₀, basisSimplex_ofLp], by simp [α_alt, constRateVec_ofLp],
        fun u μ hsol ↦ ?_⟩⟩
    rw [FiniteStateMFG.equilibriumControl_apply, huniq_u u μ hsol ht,
      show (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t = 0 from rfl, discreteGrad_zero, hγ0 1]
    simp [α_alt, constRateVec_ofLp]

/-! ## 3. Uniform `L_g` and Uniform `C_κ` Necessity in Assumption 2.2 -/

/-- Two-state parametric MFG family with compact parameter set `[0, 1]`, `C^∞` terminal costs
`g_κ(x, η) = κ₀^3 (η₀ - 1/2) / (κ₀^4 + (η₀ - 1/2)^2)` satisfying `IsRegularMFG` individually
and uniform `κ`-Lipschitzness (`C_κ = 3/2`), while `L_g(κ)` diverges as `κ → 0`. -/
def nonUniformTerminalLipFamily : ParametricMFGFamily 2 1 where
  horizon := 1
  rateSet := Icc 1 3
  runningActionCost := fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2
  runningMeanFieldCost := fun _ _ ↦ 0
  paramSet := {κ : EuclideanSpace ℝ (Fin 1) | κ.ofLp 0 ∈ Icc 0 1}
  paramTerminalCost := fun κ _ η ↦
    let s := κ.ofLp 0
    let z := η.ofLp 0 - 1 / 2
    s ^ 3 * z / (s ^ 4 + z ^ 2)
  rateSelector := quadSelector 1 3 2

private theorem nonUniformTerminalLip_abs_le_half {s : ℝ} (hs : s ∈ Icc 0 1) (z : ℝ) :
    |s ^ 3 * z / (s ^ 4 + z ^ 2)| ≤ 1 / 2 := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hden_pos : 0 < s ^ 4 + z ^ 2 := by positivity
    have ham : 2 * (s ^ 2 * |z|) ≤ s ^ 4 + z ^ 2 := by
      have hsq : 0 ≤ (s ^ 2 - |z|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs z]
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_mul, abs_pow, abs_of_pos hs_pos]
    have hstep : s ^ 3 * |z| ≤ s * ((s ^ 4 + z ^ 2) / 2) := by
      rw [show s ^ 3 * |z| = s * (s ^ 2 * |z|) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hs.1
    exact hstep.trans ((mul_le_mul_of_nonneg_right hs.2 (by positivity)).trans_eq (by ring))

/-- **Counterexample for uniform `L_g` in Assumption 2.2**: `nonUniformTerminalLipFamily` has a
compact nonempty parameter set, satisfies `IsRegularMFG (toMFG κ)` for every `κ ∈ paramSet` and
uniform `κ`-Lipschitzness (`C_κ = 3/2`), yet fails both `flowMap_jointly_lipschitz` and
`u_stability_term_condition`. -/
theorem nonUniformTerminalLipFamily_counterexample :
    IsCompact nonUniformTerminalLipFamily.paramSet ∧
    nonUniformTerminalLipFamily.paramSet.Nonempty ∧
    (∀ κ ∈ nonUniformTerminalLipFamily.paramSet,
      IsRegularMFG (nonUniformTerminalLipFamily.toMFG κ)) ∧
    (∃ C_κ > 0, ∀ κ₁ ∈ nonUniformTerminalLipFamily.paramSet,
      ∀ κ₂ ∈ nonUniformTerminalLipFamily.paramSet, ∀ x : Fin 2, ∀ η ∈ probSimplexSet 2,
        |nonUniformTerminalLipFamily.paramTerminalCost κ₁ x η -
          nonUniformTerminalLipFamily.paramTerminalCost κ₂ x η| ≤ C_κ * ‖κ₁ - κ₂‖) ∧
    (∀ C : ℝ, ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      ∃ η₁ η₂ : ProbSimplex 2, ∃ κ₁ ∈ nonUniformTerminalLipFamily.paramSet,
      ∃ κ₂ ∈ nonUniformTerminalLipFamily.paramSet,
        C * (|t - s| + ‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ + ‖κ₁ - κ₂‖) <
          ‖nonUniformTerminalLipFamily.flowMap t η₁ κ₁ -
            nonUniformTerminalLipFamily.flowMap s η₂ κ₂‖) ∧
    (∀ C : ℝ, ∃ t₀ ∈ Icc (0 : ℝ) 1, ∃ η₁ η₂ : ProbSimplex 2,
      ∃ κ₁ ∈ nonUniformTerminalLipFamily.paramSet, ∃ κ₂ ∈ nonUniformTerminalLipFamily.paramSet,
      ∃ u₁ μ₁ u₂ μ₂ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsMFGSystemSolutionOn (nonUniformTerminalLipFamily.toMFG κ₁) t₀ η₁ u₁ μ₁ ∧
        IsMFGSystemSolutionOn (nonUniformTerminalLipFamily.toMFG κ₂) t₀ η₂ u₂ μ₂ ∧
        ∃ t ∈ Icc t₀ 1,
          C * (‖κ₁ - κ₂‖ +
            sSup ((fun r ↦ ‖μ₁ r - μ₂ r‖) '' Icc t₀ 1)) < ‖u₁ t - u₂ t‖) := by
  let fam := nonUniformTerminalLipFamily
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hcomp : IsCompact fam.paramSet := e1.isClosedEmbedding.isCompact_preimage isCompact_Icc
  have hne : fam.paramSet.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hreg : ∀ κ ∈ fam.paramSet, IsRegularMFG (fam.toMFG κ) := fun κ hκ ↦ by
    have hκ_icc : κ.ofLp 0 ∈ Icc 0 1 := hκ
    have hg_mono : IsLasryLionsMonotone (fam.toMFG κ).terminalCost := fun η₁ η₂ ↦ by
      have hsub : (η₁ : EuclideanSpace ℝ (Fin 2)).ofLp 0 - (η₂ : EuclideanSpace ℝ (Fin 2)).ofLp 0 +
          ((η₁ : EuclideanSpace ℝ (Fin 2)).ofLp 1 - (η₂ : EuclideanSpace ℝ (Fin 2)).ofLp 1) =
          0 := by
        linarith [η₁.sum_eq_one, η₂.sum_eq_one,
          Fin.sum_univ_two (fun x ↦ (η₁ : EuclideanSpace ℝ (Fin 2)).ofLp x),
          Fin.sum_univ_two (fun x ↦ (η₂ : EuclideanSpace ℝ (Fin 2)).ofLp x)]
      change 0 ≤ ∑ x : Fin 2, ((fam.paramTerminalCost κ 0 η₁) - (fam.paramTerminalCost κ 0 η₂)) *
        ((η₁ : EuclideanSpace ℝ (Fin 2)).ofLp x - (η₂ : EuclideanSpace ℝ (Fin 2)).ofLp x)
      rw [← Finset.mul_sum, Fin.sum_univ_two, hsub, mul_zero]
    by_cases hs0 : κ.ofLp 0 = 0
    · have hzero : (fam.toMFG κ).terminalCost = fun _ _ ↦ 0 := by
        ext x η; change (κ.ofLp 0) ^ 3 * (η.ofLp 0 - 1 / 2) / _ = 0; simp [hs0]
      exact quad2_isRegularMFG_constF (fam.toMFG κ) rfl rfl rfl rfl rfl
        (fun x _ _ ↦ by rw [hzero]; exact differentiableAt_const _)
        (L_g := 0) (fun x ↦ LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
          rw [hzero, show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 from by
            ext; simp]; simp)
        hg_mono (gLo := 0) (gHi := 0) (fun _ _ ↦ by rw [hzero]) (fun _ _ ↦ by rw [hzero])
        (by norm_num)
    · have hs_pos : 0 < κ.ofLp 0 := lt_of_le_of_ne hκ_icc.1 (Ne.symm hs0)
      have hc2 : ∀ x : Fin 2, ContDiff ℝ 2 ((fam.toMFG κ).terminalCost x) := fun x ↦ by
        have hp : ContDiff ℝ 2 (fun η : EuclideanSpace ℝ (Fin 2) ↦ η.ofLp 0 - 1 / 2) :=
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.sub
            contDiff_const
        exact (contDiff_const.mul hp).div (contDiff_const.add (hp.pow 2)) fun η ↦ by positivity
      have hc1 : ContDiffOn ℝ 1 (fderiv ℝ ((fam.toMFG κ).terminalCost 0)) univ :=
        (hc2 0).contDiffOn.fderiv_of_isOpen isOpen_univ (m := 1) (by norm_num)
      obtain ⟨C, hC⟩ := (isCompact_probSimplexSet 2).exists_bound_of_continuousOn
        ((hc1.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).mono (subset_univ _))
      have hlip_df : LipschitzOnWith (max C 0).toNNReal
          (fderiv ℝ ((fam.toMFG κ).terminalCost 0)) (probSimplexSet 2) := by
        refine (convex_probSimplexSet 2).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
          (fun η _ ↦ ((hc1.differentiableOn one_ne_zero) η (mem_univ _)).differentiableAt
            (isOpen_univ.mem_nhds (mem_univ _)) |>.hasFDerivAt.hasFDerivWithinAt)
          fun η hη ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
        exact (hC η hη).trans (le_max_left C 0)
      exact quad2_isRegularMFG_constF (fam.toMFG κ) rfl rfl rfl rfl rfl
        (fun x η _ ↦ (hc2 x).differentiable (by norm_num) η)
        (L_g := (max C 0).toNNReal) (fun _ ↦ hlip_df) hg_mono
        (gLo := -(1 / 2)) (gHi := 1 / 2)
        (fun x η ↦ (abs_le.mp (nonUniformTerminalLip_abs_le_half hκ_icc _)).1)
        (fun x η ↦ (abs_le.mp (nonUniformTerminalLip_abs_le_half hκ_icc _)).2)
        (by norm_num)
  have hκ_lip : ∃ C_κ > 0, ∀ κ₁ ∈ fam.paramSet, ∀ κ₂ ∈ fam.paramSet, ∀ x : Fin 2,
      ∀ η ∈ probSimplexSet 2, |fam.paramTerminalCost κ₁ x η - fam.paramTerminalCost κ₂ x η| ≤
        C_κ * ‖κ₁ - κ₂‖ := by
    refine ⟨3 / 2, by norm_num, fun κ₁ _ κ₂ _ x η _ ↦ ?_⟩
    let z : ℝ := η.ofLp 0 - 1 / 2
    let φ : ℝ → ℝ := fun s ↦ s ^ 3 * z / (s ^ 4 + z ^ 2)
    have hφ_lip : |φ (κ₁.ofLp 0) - φ (κ₂.ofLp 0)| ≤ (3 / 2 : ℝ) * |κ₁.ofLp 0 - κ₂.ofLp 0| := by
      by_cases hz0 : z = 0
      · simp [φ, hz0]
      · have hden_pos : ∀ s : ℝ, 0 < s ^ 4 + z ^ 2 := fun s ↦ by positivity
        have hderiv : ∀ s : ℝ, HasDerivAt φ
            ((s ^ 2 * z * (3 * z ^ 2 - s ^ 4)) / (s ^ 4 + z ^ 2) ^ 2) s := fun s ↦ by
          have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 3 * z) (3 * s ^ 2 * z) s :=
            ((hasDerivAt_pow 3 s).mul_const z).congr_deriv (by norm_num)
          have hden : HasDerivAt (fun t : ℝ ↦ t ^ 4 + z ^ 2) (4 * s ^ 3) s :=
            ((hasDerivAt_pow 4 s).add_const (z ^ 2)).congr_deriv (by norm_num)
          convert hnum.div hden (hden_pos s).ne' using 1; ring
        have hbd : ∀ s : ℝ,
            ‖(s ^ 2 * z * (3 * z ^ 2 - s ^ 4)) / (s ^ 4 + z ^ 2) ^ 2‖ ≤ (3 / 2 : ℝ) := fun s ↦ by
          have hd2_pos : 0 < (s ^ 4 + z ^ 2) ^ 2 := sq_pos_of_pos (hden_pos s)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hd2_pos, div_le_iff₀ hd2_pos]
          have ham : 2 * (s ^ 2 * |z|) ≤ s ^ 4 + z ^ 2 := by
            have hsq : 0 ≤ (s ^ 2 - |z|) ^ 2 := sq_nonneg _
            nlinarith [sq_abs z]
          have habs1 : |s ^ 2 * z * (3 * z ^ 2 - s ^ 4)| ≤ s ^ 2 * |z| * (3 * z ^ 2 + s ^ 4) := by
            rw [abs_mul, abs_mul, abs_pow, sq_abs]
            exact mul_le_mul_of_nonneg_left ((abs_sub (3 * z ^ 2) (s ^ 4)).trans_eq
              (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]))
              (by positivity)
          have h3 : 3 * z ^ 2 + s ^ 4 ≤ 3 * (s ^ 4 + z ^ 2) := by linarith [sq_nonneg (s ^ 2)]
          calc |s ^ 2 * z * (3 * z ^ 2 - s ^ 4)|
            _ ≤ (s ^ 2 * |z|) * (3 * z ^ 2 + s ^ 4) := habs1
            _ ≤ ((s ^ 4 + z ^ 2) / 2) * (3 * (s ^ 4 + z ^ 2)) :=
                mul_le_mul (by linarith) h3 (by positivity) (by positivity)
            _ = (3 / 2) * (s ^ 4 + z ^ 2) ^ 2 := by ring
        have hlip := (convex_univ : Convex ℝ univ).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (f' := fun s ↦ (s ^ 2 * z * (3 * z ^ 2 - s ^ 4)) / (s ^ 4 + z ^ 2) ^ 2)
          (C := (3 / 2 : ℝ≥0)) (fun s _ ↦ (hderiv s).hasDerivWithinAt)
          (fun s _ ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hbd s)
        simpa [Real.dist_eq] using
          hlip.dist_le_mul (κ₁.ofLp 0) (mem_univ _) (κ₂.ofLp 0) (mem_univ _)
    have hcoord : |κ₁.ofLp 0 - κ₂.ofLp 0| ≤ ‖κ₁ - κ₂‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (κ₁ - κ₂) 0
    exact hφ_lip.trans (mul_le_mul_of_nonneg_left hcoord (by norm_num))
  have hex_gap : ∀ C : ℝ, ∃ (η₁ η₂ : ProbSimplex 2) (κ : EuclideanSpace ℝ (Fin 1))
      (u₁ μ₁ u₂ μ₂ : ℝ → EuclideanSpace ℝ (Fin 2)),
      κ ∈ fam.paramSet ∧
      IsMFGSystemSolutionOn (fam.toMFG κ) 0 η₁ u₁ μ₁ ∧
      IsMFGSystemSolutionOn (fam.toMFG κ) 0 η₂ u₂ μ₂ ∧
      fam.flowMap 0 η₁ κ = u₁ 0 ∧ fam.flowMap 0 η₂ κ = u₂ 0 ∧
      C * (‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ +
        sSup ((fun r ↦ ‖μ₁ r - μ₂ r‖) '' Icc (0 : ℝ) 1)) < ‖u₁ 0 - u₂ 0‖ ∧
      C * ‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ < ‖u₁ 0 - u₂ 0‖ ∧
      C * sSup ((fun r ↦ ‖μ₁ r - μ₂ r‖) '' Icc (0 : ℝ) 1) < ‖u₁ 0 - u₂ 0‖ := by
    intro C
    let C' := max C 1
    let c : ℝ := min (1 / 4) (Real.exp (-2) / (8 * (C' + 1)))
    have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
    have hc_le4 : c ≤ 1 / 4 := min_le_left _ _
    have hc_le_bd : c ≤ Real.exp (-2) / (8 * (C' + 1)) := min_le_right _ _
    have hc2_le : c ^ 2 ≤ 1 / 16 := by nlinarith
    let s : ℝ := Real.exp (-2) * c
    have hs_pos : 0 < s := mul_pos (Real.exp_pos _) hc_pos
    have hs_le1 : s ≤ 1 := by
      have hexp1 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith
    let κ_c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ s)
    have hκ_c : κ_c ∈ fam.paramSet := ⟨hs_pos.le, hs_le1⟩
    let η₁ : ProbSimplex 2 := ⟨WithLp.toLp 2 ![1 / 2 + c ^ 2, 1 / 2 - c ^ 2],
      ⟨fun x ↦ by fin_cases x <;> dsimp <;> linarith [sq_nonneg c],
        by rw [Fin.sum_univ_two]; dsimp; ring⟩⟩
    let η₂ : ProbSimplex 2 := ⟨WithLp.toLp 2 ![1 / 2, 1 / 2],
      ⟨fun x ↦ by fin_cases x <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩⟩
    have hsol₁ := quad2ExactMu_sol (fam.toMFG κ_c) rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) η₁
    have hsol₂ := quad2ExactMu_sol (fam.toMFG κ_c) rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) η₂
    let u₁ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ fam.paramTerminalCost κ_c 0 (quad2ExactMu η₁ 1))
    let u₂ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ fam.paramTerminalCost κ_c 0 (quad2ExactMu η₂ 1))
    have heq₁ := (fam.toMFG κ_c).eqOn_sol_of_isMFGSystemSolutionOn (hreg κ_c hκ_c)
      ⟨le_rfl, zero_le_one⟩ hsol₁
    have heq₂ := (fam.toMFG κ_c).eqOn_sol_of_isMFGSystemSolutionOn (hreg κ_c hκ_c)
      ⟨le_rfl, zero_le_one⟩ hsol₂
    have hη_dist : ‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ = Real.sqrt 2 * c ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hd0 : ((η₁ : EuclideanSpace ℝ (Fin 2)) - η₂).ofLp 0 = c ^ 2 := by
        change (1 / 2 + c ^ 2) - 1 / 2 = c ^ 2; ring
      have hd1 : ((η₁ : EuclideanSpace ℝ (Fin 2)) - η₂).ofLp 1 = -(c ^ 2) := by
        change (1 / 2 - c ^ 2) - 1 / 2 = -(c ^ 2); ring
      rw [hd0, hd1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq, ← two_mul,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (sq_nonneg c)]
    have hμ_le : ∀ r ∈ Icc (0 : ℝ) 1,
        ‖quad2ExactMu η₁ r - quad2ExactMu η₂ r‖ ≤ ‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ := by
      intro r hr
      have hdiff : quad2ExactMu η₁ r - quad2ExactMu η₂ r =
          Real.exp (-4 * r) • ((η₁ : EuclideanSpace ℝ (Fin 2)) - η₂) := by
        ext x; fin_cases x
        · change (1 / 2 + Real.exp (-4 * r) * ((1 / 2 + c ^ 2) - 1 / 2)) -
              (1 / 2 + Real.exp (-4 * r) * (1 / 2 - 1 / 2)) =
            Real.exp (-4 * r) * ((1 / 2 + c ^ 2) - 1 / 2)
          ring
        · change (1 / 2 - Real.exp (-4 * r) * ((1 / 2 + c ^ 2) - 1 / 2)) -
              (1 / 2 - Real.exp (-4 * r) * (1 / 2 - 1 / 2)) =
            Real.exp (-4 * r) * ((1 / 2 - c ^ 2) - 1 / 2)
          ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hr.1]))
    have hsup_le : sSup ((fun r ↦ ‖quad2ExactMu η₁ r - quad2ExactMu η₂ r‖) '' Icc (0 : ℝ) 1) ≤
        ‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ :=
      csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hμ_le r hr)
    have hg₁ : fam.paramTerminalCost κ_c 0 (quad2ExactMu η₁ 1) = s / 2 := by
      have hz1 : (quad2ExactMu η₁ 1).ofLp 0 - 1 / 2 = s ^ 2 := by
        change (1 / 2 + Real.exp (-4 * 1) * ((1 / 2 + c ^ 2) - 1 / 2)) - 1 / 2 =
          (Real.exp (-2) * c) ^ 2
        rw [show (-4 * 1 : ℝ) = -2 + -2 by ring, Real.exp_add]; ring
      change κ_c.ofLp 0 ^ 3 * ((quad2ExactMu η₁ 1).ofLp 0 - 1 / 2) /
          (κ_c.ofLp 0 ^ 4 + ((quad2ExactMu η₁ 1).ofLp 0 - 1 / 2) ^ 2) = s / 2
      rw [hz1, show κ_c.ofLp 0 = s from rfl]
      have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs_pos.ne'
      field_simp [hs4]; ring
    have hg₂ : fam.paramTerminalCost κ_c 0 (quad2ExactMu η₂ 1) = 0 := by
      have hz2 : (quad2ExactMu η₂ 1).ofLp 0 - 1 / 2 = 0 := by
        change (1 / 2 + Real.exp (-4 * 1) * (1 / 2 - 1 / 2)) - 1 / 2 = 0; ring
      change κ_c.ofLp 0 ^ 3 * ((quad2ExactMu η₂ 1).ofLp 0 - 1 / 2) / _ = 0
      rw [hz2]; simp
    have hu_dist : ‖u₁ 0 - u₂ 0‖ = Real.sqrt 2 * (s / 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hd : ∀ x : Fin 2, (u₁ 0 - u₂ 0).ofLp x = s / 2 := fun x ↦ by
        change fam.paramTerminalCost κ_c 0 (quad2ExactMu η₁ 1) -
            fam.paramTerminalCost κ_c 0 (quad2ExactMu η₂ 1) = s / 2
        rw [hg₁, hg₂, sub_zero]
      rw [hd 0, hd 1, Real.norm_eq_abs, sq_abs, ← two_mul, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by positivity : 0 ≤ s / 2)]
    have hCc_lt : 2 * (C' * c) < Real.exp (-2) / 2 := by
      have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      have h1 : 2 * (C' * c) ≤ 2 * (C' * (Real.exp (-2) / (8 * (C' + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_le_bd hC'_pos.le) (by norm_num)
      have h2 : 2 * C' / (8 * (C' + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h3 : 2 * (C' * (Real.exp (-2) / (8 * (C' + 1)))) =
          (2 * C' / (8 * (C' + 1))) * Real.exp (-2) := by ring
      rw [h3] at h1
      exact h1.trans_lt ((mul_lt_mul_of_pos_right h2 (Real.exp_pos (-2))).trans_eq (by ring))
    have hC'_strict : C' * (2 * (Real.sqrt 2 * c ^ 2)) < Real.sqrt 2 * (s / 2) := by
      have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h2 : C' * (2 * (Real.sqrt 2 * c ^ 2)) = (Real.sqrt 2 * c) * (2 * (C' * c)) := by ring
      have h3 : (Real.sqrt 2 * c) * (2 * (C' * c)) < (Real.sqrt 2 * c) * (Real.exp (-2) / 2) :=
        mul_lt_mul_of_pos_left hCc_lt (mul_pos hr2_pos hc_pos)
      have h4 : (Real.sqrt 2 * c) * (Real.exp (-2) / 2) = Real.sqrt 2 * (s / 2) := by
        dsimp [s]; ring
      linarith
    have hsup_nn : 0 ≤ sSup ((fun r ↦ ‖quad2ExactMu η₁ r - quad2ExactMu η₂ r‖) '' Icc (0 : ℝ) 1) :=
      (norm_nonneg _).trans (le_csSup (⟨‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖, by
        rintro _ ⟨r, hr, rfl⟩; exact hμ_le r hr⟩) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    have hC'_pos : 0 ≤ C' := (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).le
    have hgap1 : C * (‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ +
        sSup ((fun r ↦ ‖quad2ExactMu η₁ r - quad2ExactMu η₂ r‖) '' Icc (0 : ℝ) 1)) <
        ‖u₁ 0 - u₂ 0‖ := by
      rw [hu_dist]
      calc C * (‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ +
            sSup ((fun r ↦ ‖quad2ExactMu η₁ r - quad2ExactMu η₂ r‖) '' Icc (0 : ℝ) 1))
        _ ≤ C' * (‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ +
            sSup ((fun r ↦ ‖quad2ExactMu η₁ r - quad2ExactMu η₂ r‖) '' Icc (0 : ℝ) 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left C 1) (add_nonneg (norm_nonneg _) hsup_nn)
        _ ≤ C' * (2 * (Real.sqrt 2 * c ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith [hη_dist, hsup_le]) hC'_pos
        _ < Real.sqrt 2 * (s / 2) := hC'_strict
    have hgap2 : C * ‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ < ‖u₁ 0 - u₂ 0‖ := by
      rw [hu_dist]
      calc C * ‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖
        _ ≤ C' * (Real.sqrt 2 * c ^ 2) := by
            rw [hη_dist]; exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
        _ ≤ C' * (2 * (Real.sqrt 2 * c ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (by linarith [mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg c)]) hC'_pos
        _ < Real.sqrt 2 * (s / 2) := hC'_strict
    have hgap3 : C * sSup ((fun r ↦ ‖quad2ExactMu η₁ r - quad2ExactMu η₂ r‖) '' Icc (0 : ℝ) 1) <
        ‖u₁ 0 - u₂ 0‖ := by
      rw [hu_dist]
      calc C * sSup ((fun r ↦ ‖quad2ExactMu η₁ r - quad2ExactMu η₂ r‖) '' Icc (0 : ℝ) 1)
        _ ≤ C' * sSup ((fun r ↦ ‖quad2ExactMu η₁ r - quad2ExactMu η₂ r‖) '' Icc (0 : ℝ) 1) :=
            mul_le_mul_of_nonneg_right (le_max_left C 1) hsup_nn
        _ ≤ C' * (2 * (Real.sqrt 2 * c ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith [hη_dist, hsup_le]) hC'_pos
        _ < Real.sqrt 2 * (s / 2) := hC'_strict
    refine ⟨η₁, η₂, κ_c, u₁, quad2ExactMu η₁, u₂, quad2ExactMu η₂, hκ_c, hsol₁, hsol₂,
      (heq₁.1 ⟨le_rfl, zero_le_one⟩).symm, (heq₂.1 ⟨le_rfl, zero_le_one⟩).symm, hgap1, hgap2,
      hgap3⟩
  refine ⟨hcomp, hne, hreg, hκ_lip, fun C ↦ ?_, fun C ↦ ?_⟩
  · obtain ⟨η₁, η₂, κ_c, u₁, _, u₂, _, hκ_c, _, _, hf₁, hf₂, _, hgap2, _⟩ := hex_gap C
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, η₁, η₂, κ_c, hκ_c, κ_c, hκ_c, ?_⟩
    rw [sub_self, abs_zero, zero_add, sub_self, norm_zero, add_zero, hf₁, hf₂]
    exact hgap2
  · obtain ⟨η₁, η₂, κ_c, u₁, μ₁, u₂, μ₂, hκ_c, hsol₁, hsol₂, _, _, _, _, hgap3⟩ := hex_gap C
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, η₁, η₂, κ_c, hκ_c, κ_c, hκ_c, u₁, μ₁, u₂, μ₂, hsol₁, hsol₂,
      0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rwa [sub_self, norm_zero, zero_add]

/-- Two-state parametric MFG family with compact parameter set `[-1, 1]` and discontinuous step
terminal cost `g_κ(x, η) = if κ₀ ≤ 0 then 0 else 1`: satisfies all uniform `toMFG κ`
regularity hypotheses and the literal `∀ κ₁ κ₂, ∃ C` quantifier order of Assumption 2.2, yet
violates uniform `κ`-Lipschitzness. -/
def discontinuousParamFamily : ParametricMFGFamily 2 1 where
  horizon := 1
  rateSet := Icc 1 3
  runningActionCost := fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2
  runningMeanFieldCost := fun _ _ ↦ 0
  paramSet := {κ : EuclideanSpace ℝ (Fin 1) | κ.ofLp 0 ∈ Icc (-1) 1}
  paramTerminalCost := fun κ _ _ ↦ if κ.ofLp 0 ≤ 0 then 0 else 1
  rateSelector := quadSelector 1 3 2

/-- **Counterexample for uniform `C_κ` quantifier order in Assumption 2.2**:
`discontinuousParamFamily` satisfies uniform `IsRegularMFG` bounds (including `L_g = 0`, `W = 1`)
and literal `∀ κ₁ κ₂ ∈ paramSet, ∃ C > 0, |g_{κ₁} - g_{κ₂}| ≤ C * ‖κ₁ - κ₂‖`, yet fails both
`flowMap_jointly_lipschitz` and `u_stability_term_condition`. -/
theorem discontinuousParamFamily_counterexample :
    IsCompact discontinuousParamFamily.paramSet ∧
    discontinuousParamFamily.paramSet.Nonempty ∧
    (∀ κ ∈ discontinuousParamFamily.paramSet,
      IsRegularMFG (discontinuousParamFamily.toMFG κ)) ∧
    (∀ κ₁ ∈ discontinuousParamFamily.paramSet, ∀ κ₂ ∈ discontinuousParamFamily.paramSet,
      ∃ C > 0, ∀ x : Fin 2, ∀ η ∈ probSimplexSet 2,
        |discontinuousParamFamily.paramTerminalCost κ₁ x η -
          discontinuousParamFamily.paramTerminalCost κ₂ x η| ≤ C * ‖κ₁ - κ₂‖) ∧
    (∀ C : ℝ, ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      ∃ η₁ η₂ : ProbSimplex 2, ∃ κ₁ ∈ discontinuousParamFamily.paramSet,
      ∃ κ₂ ∈ discontinuousParamFamily.paramSet,
        C * (|t - s| + ‖(η₁ : EuclideanSpace ℝ (Fin 2)) - η₂‖ + ‖κ₁ - κ₂‖) <
          ‖discontinuousParamFamily.flowMap t η₁ κ₁ -
            discontinuousParamFamily.flowMap s η₂ κ₂‖) ∧
    (∀ C : ℝ, ∃ t₀ ∈ Icc (0 : ℝ) 1, ∃ η₁ η₂ : ProbSimplex 2,
      ∃ κ₁ ∈ discontinuousParamFamily.paramSet, ∃ κ₂ ∈ discontinuousParamFamily.paramSet,
      ∃ u₁ μ₁ u₂ μ₂ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsMFGSystemSolutionOn (discontinuousParamFamily.toMFG κ₁) t₀ η₁ u₁ μ₁ ∧
        IsMFGSystemSolutionOn (discontinuousParamFamily.toMFG κ₂) t₀ η₂ u₂ μ₂ ∧
        ∃ t ∈ Icc t₀ 1,
          C * (‖κ₁ - κ₂‖ +
            sSup ((fun r ↦ ‖μ₁ r - μ₂ r‖) '' Icc t₀ 1)) < ‖u₁ t - u₂ t‖) := by
  let fam := discontinuousParamFamily
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hcomp : IsCompact fam.paramSet := e1.isClosedEmbedding.isCompact_preimage isCompact_Icc
  have hne : fam.paramSet.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hreg : ∀ κ ∈ fam.paramSet, IsRegularMFG (fam.toMFG κ) := fun κ _ ↦ by
    let c : ℝ := if κ.ofLp 0 ≤ 0 then 0 else 1
    have hconst_lip : LipschitzOnWith 0 (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c))
        (probSimplexSet 2) :=
      LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
        rw [show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = 0 from by ext; simp]; simp
    exact quad2_isRegularMFG_constF (fam.toMFG κ) rfl rfl rfl rfl rfl
      (fun _ _ _ ↦ differentiableAt_const _) (L_g := 0) (fun _ ↦ hconst_lip)
      (fun _ _ ↦ by change 0 ≤ ∑ _ : Fin 2, (c - c) * _; simp)
      (gLo := c) (gHi := c) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (by norm_num)
  have hptwise : ∀ κ₁ ∈ fam.paramSet, ∀ κ₂ ∈ fam.paramSet,
      ∃ C > 0, ∀ x : Fin 2, ∀ η ∈ probSimplexSet 2,
        |fam.paramTerminalCost κ₁ x η - fam.paramTerminalCost κ₂ x η| ≤ C * ‖κ₁ - κ₂‖ := by
    intro κ₁ _ κ₂ _
    by_cases hκ : κ₁ = κ₂
    · subst hκ; exact ⟨1, zero_lt_one, fun _ _ _ ↦ by simp⟩
    · have hnorm_pos : 0 < ‖κ₁ - κ₂‖ := norm_sub_pos_iff.mpr hκ
      refine ⟨1 / ‖κ₁ - κ₂‖, div_pos zero_lt_one hnorm_pos, fun _ _ _ ↦ ?_⟩
      rw [div_mul_cancel₀ _ hnorm_pos.ne']
      change |(if κ₁.ofLp 0 ≤ 0 then (0 : ℝ) else 1) - (if κ₂.ofLp 0 ≤ 0 then 0 else 1)| ≤ 1
      split_ifs <;> norm_num
  have hex_gap : ∀ C : ℝ, ∃ (η : ProbSimplex 2) (κ₁ κ₂ : EuclideanSpace ℝ (Fin 1))
      (u₁ μ₁ u₂ μ₂ : ℝ → EuclideanSpace ℝ (Fin 2)),
      κ₁ ∈ fam.paramSet ∧ κ₂ ∈ fam.paramSet ∧
      IsMFGSystemSolutionOn (fam.toMFG κ₁) 0 η u₁ μ₁ ∧
      IsMFGSystemSolutionOn (fam.toMFG κ₂) 0 η u₂ μ₂ ∧
      fam.flowMap 0 η κ₁ = u₁ 0 ∧ fam.flowMap 0 η κ₂ = u₂ 0 ∧
      C * (‖κ₁ - κ₂‖ + sSup ((fun r ↦ ‖μ₁ r - μ₂ r‖) '' Icc (0 : ℝ) 1)) < ‖u₁ 0 - u₂ 0‖ ∧
      C * ‖κ₁ - κ₂‖ < ‖u₁ 0 - u₂ 0‖ := by
    intro C
    let C' := max C 1
    let δ : ℝ := min 1 (1 / (2 * (C' + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le_bd : δ ≤ 1 / (2 * (C' + 1)) := min_le_right _ _
    let κ₁ : EuclideanSpace ℝ (Fin 1) := 0
    let κ₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ δ)
    have hκ₁ : κ₁ ∈ fam.paramSet := ⟨by simp [κ₁], by simp [κ₁]⟩
    have hκ₂ : κ₂ ∈ fam.paramSet := ⟨by linarith, hδ_le1⟩
    let η : ProbSimplex 2 := basisSimplex 0
    have hsol₁ := quad2ExactMu_sol (fam.toMFG κ₁) rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) η
    have hsol₂ := quad2ExactMu_sol (fam.toMFG κ₂) rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) η
    have hc1 : (fam.toMFG κ₁).terminalCost 0 (quad2ExactMu η 1) = 0 := by
      change (if (0 : ℝ) ≤ 0 then (0 : ℝ) else 1) = 0; simp
    have hc2 : (fam.toMFG κ₂).terminalCost 0 (quad2ExactMu η 1) = 1 := by
      change (if δ ≤ 0 then (0 : ℝ) else 1) = 1; split_ifs <;> [linarith; rfl]
    let u₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let u₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    have hu1_eq : (fun _ : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦
        (fam.toMFG κ₁).terminalCost 0 (quad2ExactMu η 1))) = u₁ := by
      ext _ x; simp [u₁, hc1]
    have hu2_eq : (fun _ : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦
        (fam.toMFG κ₂).terminalCost 0 (quad2ExactMu η 1))) = u₂ := by
      ext _ x; simp [u₂, hc2]
    dsimp only at hsol₁ hsol₂
    rw [hu1_eq] at hsol₁; rw [hu2_eq] at hsol₂
    have heq₁ := (fam.toMFG κ₁).eqOn_sol_of_isMFGSystemSolutionOn (hreg κ₁ hκ₁)
      ⟨le_rfl, zero_le_one⟩ hsol₁
    have heq₂ := (fam.toMFG κ₂).eqOn_sol_of_isMFGSystemSolutionOn (hreg κ₂ hκ₂)
      ⟨le_rfl, zero_le_one⟩ hsol₂
    have hκ_norm : ‖κ₁ - κ₂‖ = δ := by
      rw [zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      change Real.sqrt (‖δ‖ ^ 2) = δ
      rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq hδ_pos.le]
    have hu_norm : ‖u₁ 0 - u₂ 0‖ = Real.sqrt 2 := by
      rw [zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change Real.sqrt (‖(1 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2) = Real.sqrt 2
      norm_num
    have hsup0 : sSup ((fun r ↦ ‖quad2ExactMu η r - quad2ExactMu η r‖) '' Icc (0 : ℝ) 1) = 0 := by
      have himg : ((fun r ↦ ‖quad2ExactMu η r - quad2ExactMu η r‖) '' Icc (0 : ℝ) 1) = {0} := by
        ext z; simp only [sub_self, norm_zero, mem_image, mem_Icc, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hz.symm⟩⟩
      rw [himg, csSup_singleton]
    have hlt2 : C * ‖κ₁ - κ₂‖ < ‖u₁ 0 - u₂ 0‖ := by
      rw [hκ_norm, hu_norm]
      have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      have h1 : C * δ ≤ C' * δ := mul_le_mul_of_nonneg_right (le_max_left C 1) hδ_pos.le
      have h2 : C' * δ ≤ C' / (2 * (C' + 1)) :=
        (mul_le_mul_of_nonneg_left hδ_le_bd hC'_pos.le).trans_eq (by ring)
      have h3 : C' / (2 * (C' + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hr2 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    have hlt : C * (‖κ₁ - κ₂‖ +
        sSup ((fun r ↦ ‖quad2ExactMu η r - quad2ExactMu η r‖) '' Icc (0 : ℝ) 1)) <
        ‖u₁ 0 - u₂ 0‖ := by
      simpa [hsup0] using hlt2
    refine ⟨η, κ₁, κ₂, u₁, quad2ExactMu η, u₂, quad2ExactMu η, hκ₁, hκ₂, hsol₁, hsol₂,
      (heq₁.1 ⟨le_rfl, zero_le_one⟩).symm, (heq₂.1 ⟨le_rfl, zero_le_one⟩).symm, hlt, hlt2⟩
  refine ⟨hcomp, hne, hreg, hptwise, fun C ↦ ?_, fun C ↦ ?_⟩
  · obtain ⟨η, κ₁, κ₂, u₁, _, u₂, _, hκ₁, hκ₂, _, _, hf₁, hf₂, _, hlt2⟩ := hex_gap C
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, η, η, κ₁, hκ₁, κ₂, hκ₂, ?_⟩
    rw [sub_self, abs_zero, zero_add, sub_self, norm_zero, zero_add, hf₁, hf₂]
    exact hlt2
  · obtain ⟨η, κ₁, κ₂, u₁, μ₁, u₂, μ₂, hκ₁, hκ₂, hsol₁, hsol₂, _, _, hlt, _⟩ := hex_gap C
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, η, η, κ₁, hκ₁, κ₂, hκ₂, u₁, μ₁, u₂, μ₂, hsol₁, hsol₂,
      0, ⟨le_rfl, zero_le_one⟩, hlt⟩

/-! ## 4. Oscillation-Linked `W` Necessity in Assumption B.3 (`asmp:hamiltonian-hess`) -/

/-- Two-state MFG with `rateSet = [0, 2]`, `f(x, a) = ∑_{y ≠ x} (a_y - 1)^2`, `F = 0`, and
terminal cost `g(0, η) = 4, g(1, η) = 0`: satisfies local `C^2` strict concavity on `(-3/2, 3/2)`
(`W = 1 < W' = 3/2`), yet `4 ≤ oscBoundAt r₀` and `H(0, ·)` loses `C^2` at `p = (0, 2)`. -/
def localHessianMfg : FiniteStateMFG 2 where
  horizon := 1
  rateSet := Icc 0 2
  runningActionCost := fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 1) ^ 2
  runningMeanFieldCost := fun _ _ ↦ 0
  terminalCost := fun x _ ↦ if x = 0 then 4 else 0
  rateSelector := quadSelector 0 2 1

private theorem localHessianMfg_hamiltonian_const_one {x y : Fin 2} (hyx : y ≠ x)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : 2 ≤ p.ofLp y) :
    localHessianMfg.hamiltonian x p = 1 := by
  have hcomp : IsCompact localHessianMfg.rateSet := by
    change IsCompact (Icc (0 : ℝ) 2); exact isCompact_Icc
  have hf_cont : ContinuousOn (localHessianMfg.runningActionCost x)
      (AdmissibleRateVec localHessianMfg.rateSet x) := by
    change ContinuousOn (fun a : EuclideanSpace ℝ (Fin 2) ↦
      ∑ z ∈ Finset.univ.erase x, (a.ofLp z - 1) ^ 2) _
    exact (continuous_finsetSum _ fun z _ ↦
      ((EuclideanSpace.proj z).continuous.sub continuous_const).pow 2).continuousOn
  have h0_mem : constRateVec x 0 ∈ AdmissibleRateVec localHessianMfg.rateSet x :=
    constRateVec_mem_admissibleRateVec x (by change (0 : ℝ) ∈ Icc 0 2; norm_num)
  have hup := localHessianMfg.hamiltonian_le hcomp x hf_cont p h0_mem
  have hval0 : localHessianMfg.runningActionCost x (constRateVec x 0) +
      ∑ z ∈ Finset.univ.erase x, (constRateVec x 0).ofLp z * p.ofLp z = 1 := by
    have her : Finset.univ.erase x = {y} := by
      ext z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    change (∑ z ∈ Finset.univ.erase x, ((constRateVec x 0).ofLp z - 1) ^ 2) +
      ∑ z ∈ Finset.univ.erase x, (constRateVec x 0).ofLp z * p.ofLp z = 1
    rw [her]; simp [constRateVec_ofLp]
  have hlow : 1 ≤ localHessianMfg.hamiltonian x p := by
    refine le_csInf ⟨_, _, h0_mem, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have her : Finset.univ.erase x = {y} := by
      ext z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    have hay : 0 ≤ a.ofLp y := (ha.1 y hyx).1
    change 1 ≤ (∑ z ∈ Finset.univ.erase x, (a.ofLp z - 1) ^ 2) +
      ∑ z ∈ Finset.univ.erase x, a.ofLp z * p.ofLp z
    rw [her, Finset.sum_singleton, Finset.sum_singleton]
    nlinarith [sq_nonneg (a.ofLp y)]
  exact le_antisymm (hup.trans_eq hval0) hlow

private theorem not_contDiffAt_two_of_piecewise {ψ : ℝ → ℝ}
    (hleft : ∀ t ∈ Ioo (0 : ℝ) 2, ψ t = t - t ^ 2 / 4)
    (hright : ∀ t ∈ Ici (2 : ℝ), ψ t = 1) :
    ¬ ContDiffAt ℝ 2 ψ 2 := by
  intro h
  have hcont : ContinuousAt (deriv (deriv ψ)) 2 :=
    ((h.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  have hdd_left : ∀ t ∈ Ioo (0 : ℝ) 2, deriv (deriv ψ) t = -(1 / 2) := fun t ht ↦ by
    have hev : ψ =ᶠ[𝓝 t] fun s ↦ s - s ^ 2 / 4 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hleft
    have hev1 : deriv ψ =ᶠ[𝓝 t] fun s ↦ 1 - s / 2 := by
      filter_upwards [hev.eventually_nhds] with s hs
      rw [Filter.EventuallyEq.deriv_eq hs]
      have hd : HasDerivAt (fun r : ℝ ↦ r - r ^ 2 / 4) (1 - s / 2) s :=
        ((hasDerivAt_id' s).fun_sub ((hasDerivAt_pow 2 s).div_const 4)).congr_deriv (by ring)
      exact hd.deriv
    rw [hev1.deriv_eq]
    exact (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const 2)).congr_deriv
      (by norm_num)).deriv
  have hdd_right : ∀ t ∈ Ioi (2 : ℝ), deriv (deriv ψ) t = 0 := fun t ht ↦ by
    have hev : ψ =ᶠ[𝓝 t] fun _ ↦ 1 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hright s hs.le
    have hev1 : deriv ψ =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [hev.eventually_nhds] with s hs
      rw [Filter.EventuallyEq.deriv_eq hs]; exact (hasDerivAt_const s (1 : ℝ)).deriv
    rw [hev1.deriv_eq]; exact (hasDerivAt_const t (0 : ℝ)).deriv
  have hl : deriv (deriv ψ) 2 = -(1 / 2) := tendsto_nhds_unique
    (hcont.continuousWithinAt.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 2)) hdd_left))
    tendsto_const_nhds
  have hr : deriv (deriv ψ) 2 = 0 := tendsto_nhds_unique
    (hcont.continuousWithinAt.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin hdd_right))
    tendsto_const_nhds
  linarith

private theorem localHessianMfg_not_c2 (W' : ℝ) (hW' : 2 < W') :
    ¬ ContDiffOn ℝ 2 (localHessianMfg.hamiltonian 0) (openGradBox 2 W' 0) := by
  intro hc2
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he1_mem : ∀ t ∈ Ioo (-W') W', t • e₁ ∈ openGradBox 2 W' 0 := fun t ht y hy ↦ by
    fin_cases y
    · exact absurd rfl hy
    · change |t * 1| < W'; rw [mul_one, abs_lt]; exact ht
  have hpath : ContDiffAt ℝ 2 (fun t : ℝ ↦ localHessianMfg.hamiltonian 0 (t • e₁)) 2 :=
    (hc2.comp (contDiff_id.smul contDiff_const).contDiffOn fun t ht ↦ he1_mem t ht).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, hW'⟩)
  refine not_contDiffAt_two_of_piecewise (fun t ht ↦ ?_) (fun t ht ↦ ?_) hpath
  · have hbox : t • e₁ ∈ openGradBox 2 2 0 := fun y hy ↦ by
      fin_cases y
      · exact absurd rfl hy
      · change |t * 1| < 2; rw [mul_one, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hq := quadBox_hamiltonian_eq localHessianMfg 0 2 1 (by norm_num) (by norm_num)
      rfl rfl rfl 0 hbox
    have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [hq, her, Finset.sum_singleton, one_mul]
    have ht1 : (t • e₁).ofLp 1 = t := by simp [e₁]
    rw [ht1]
  · refine localHessianMfg_hamiltonian_const_one (by decide : (1 : Fin 2) ≠ 0) ?_
    change 2 ≤ t * 1; rw [mul_one]; exact ht

/-- **Counterexample for oscillation-linked `W` in Assumption B.3 (`asmp:hamiltonian-hess`)**:
`localHessianMfg` satisfies every condition of `IsRegularMFG` except `oscBoundAt r₀ ≤ W` (at
`W = 1, W' = 3/2`), yet `4 ≤ oscBoundAt r₀` for all `r₀ ∈ rateSet`, `H(0, ·)` is not `C^2` on
`openGradBox 2 W' 0` for any `W' > 2`, `¬ IsRegularMFG localHessianMfg`, and
`D^2 H(1, Δ_1 g) = 0`. -/
theorem localHessianMfg_counterexample :
    (0 < localHessianMfg.horizon ∧
      localHessianMfg.rateSet.Nonempty ∧
      IsCompact localHessianMfg.rateSet ∧
      localHessianMfg.rateSet ⊆ Ici 0 ∧
      (∀ x : Fin 2, ContinuousOn (localHessianMfg.runningActionCost x)
        (AdmissibleRateVec localHessianMfg.rateSet x)) ∧
      (∀ x : Fin 2, ∀ p : EuclideanSpace ℝ (Fin 2),
        IsOptimalRateSelector localHessianMfg.rateSet localHessianMfg.runningActionCost
          localHessianMfg.rateSelector x p) ∧
      (∀ x : Fin 2, ∀ η ∈ probSimplexSet 2,
        DifferentiableAt ℝ (localHessianMfg.runningMeanFieldCost x) η) ∧
      (∀ x : Fin 2, ∀ η ∈ probSimplexSet 2,
        DifferentiableAt ℝ (localHessianMfg.terminalCost x) η) ∧
      (∃ L_F : ℝ≥0, ∀ x : Fin 2,
        LipschitzOnWith L_F (fderiv ℝ (localHessianMfg.runningMeanFieldCost x))
          (probSimplexSet 2)) ∧
      (∃ L_g : ℝ≥0, ∀ x : Fin 2,
        LipschitzOnWith L_g (fderiv ℝ (localHessianMfg.terminalCost x)) (probSimplexSet 2)) ∧
      IsLasryLionsMonotone localHessianMfg.runningMeanFieldCost ∧
      IsLasryLionsMonotone localHessianMfg.terminalCost ∧
      ∀ x : Fin 2,
        ContDiffOn ℝ 2 (localHessianMfg.hamiltonian x) (openGradBox 2 (3 / 2) x) ∧
        LipschitzOnWith 0 (fderiv ℝ (fderiv ℝ (localHessianMfg.hamiltonian x)))
          (closedGradBox 2 1 x) ∧
        ∀ p ∈ closedGradBox 2 1 x, ∀ v ∈ gradSubspace x,
          fderiv ℝ (fderiv ℝ (localHessianMfg.hamiltonian x)) p v v ≤
            -2 * (1 / 4 : ℝ) * ‖v‖ ^ 2) ∧
    (∀ r₀ ∈ localHessianMfg.rateSet, 4 ≤ localHessianMfg.oscBoundAt r₀) ∧
    (∀ W' : ℝ, 2 < W' → ¬ ContDiffOn ℝ 2 (localHessianMfg.hamiltonian 0) (openGradBox 2 W' 0)) ∧
    ¬ IsRegularMFG localHessianMfg ∧
    fderiv ℝ (fderiv ℝ (localHessianMfg.hamiltonian 1))
      (discreteGrad (WithLp.toLp 2 ![4, 0]) 1) = 0 := by
  have hconst_lip : ∀ c : ℝ,
      LipschitzOnWith 0 (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)) (probSimplexSet 2) :=
    fun c ↦ LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
      rw [show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = 0 from by ext; simp]; simp
  have hosc_ge : ∀ r₀ ∈ localHessianMfg.rateSet, 4 ≤ localHessianMfg.oscBoundAt r₀ := fun r₀ _ ↦ by
    have hbdd_inner_hi : ∀ z : Fin 2, BddAbove (range fun ν : ProbSimplex 2 ↦
        localHessianMfg.terminalCost z (ν : EuclideanSpace ℝ (Fin 2))) := fun z ↦
      ⟨4, by rintro _ ⟨_, rfl⟩; change (if z = 0 then (4 : ℝ) else 0) ≤ 4; split_ifs <;> norm_num⟩
    have hbdd_inner_lo : ∀ z : Fin 2, BddBelow (range fun ν : ProbSimplex 2 ↦
        localHessianMfg.terminalCost z (ν : EuclideanSpace ℝ (Fin 2))) := fun z ↦
      ⟨0, by rintro _ ⟨_, rfl⟩; change 0 ≤ (if z = 0 then (4 : ℝ) else 0); split_ifs <;> norm_num⟩
    have hgMax : 4 ≤ ⨆ z : Fin 2, ⨆ ν : ProbSimplex 2,
        localHessianMfg.terminalCost z (ν : EuclideanSpace ℝ (Fin 2)) := by
      have h0 : (4 : ℝ) ≤ ⨆ ν : ProbSimplex 2,
          localHessianMfg.terminalCost 0 (ν : EuclideanSpace ℝ (Fin 2)) :=
        (le_ciSup (hbdd_inner_hi 0) (basisSimplex 0)).trans_eq' (by simp [localHessianMfg])
      exact h0.trans (le_ciSup (f := fun z : Fin 2 ↦
        ⨆ ν : ProbSimplex 2, localHessianMfg.terminalCost z (ν : EuclideanSpace ℝ (Fin 2)))
        (Finite.bddAbove_range _) 0)
    have hgMin : ⨅ z : Fin 2, ⨅ ν : ProbSimplex 2,
        localHessianMfg.terminalCost z (ν : EuclideanSpace ℝ (Fin 2)) ≤ 0 := by
      have h1 : (⨅ ν : ProbSimplex 2,
          localHessianMfg.terminalCost 1 (ν : EuclideanSpace ℝ (Fin 2))) ≤ 0 :=
        (ciInf_le (hbdd_inner_lo 1) (basisSimplex 0)).trans_eq (by simp [localHessianMfg])
      exact (ciInf_le (f := fun z : Fin 2 ↦
        ⨅ ν : ProbSimplex 2, localHessianMfg.terminalCost z (ν : EuclideanSpace ℝ (Fin 2)))
        (Finite.bddBelow_range _) 1).trans h1
    rw [FiniteStateMFG.oscBoundAt_def]
    have hnonneg : 0 ≤ max localHessianMfg.horizon 0 *
        (max ((⨆ x, localHessianMfg.runningActionCost x (constRateVec x r₀)) +
          ⨆ x, ⨆ η : ProbSimplex 2, localHessianMfg.runningMeanFieldCost x η) 0 +
          max (-((⨅ x, sInf ((fun a ↦ localHessianMfg.runningActionCost x a) ''
            AdmissibleRateVec localHessianMfg.rateSet x)) +
            ⨅ x, ⨅ η : ProbSimplex 2, localHessianMfg.runningMeanFieldCost x η)) 0) :=
      by positivity
    linarith
  have hnot_reg : ¬ IsRegularMFG localHessianMfg := by
    intro hreg
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, W, W', _, _, _, hWW', ⟨r₀, hr₀, hr₀_le⟩, hH⟩ :=
      hreg
    exact localHessianMfg_not_c2 W' (by linarith [hosc_ge r₀ hr₀]) (hH 0).1
  have hD2_zero : fderiv ℝ (fderiv ℝ (localHessianMfg.hamiltonian 1))
      (discreteGrad (WithLp.toLp 2 ![4, 0]) 1) = 0 := by
    let p_sol := discreteGrad (WithLp.toLp 2 ![4, 0]) 1
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {p | 2 < p.ofLp 0}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hp_mem : p_sol ∈ U := by change (2 : ℝ) < 4 - 0; norm_num
    have hEv : localHessianMfg.hamiltonian 1 =ᶠ[𝓝 p_sol] fun _ ↦ 1 :=
      Filter.eventually_of_mem (hU_open.mem_nhds hp_mem) fun p hp ↦
        localHessianMfg_hamiltonian_const_one (by decide : (0 : Fin 2) ≠ 1) hp.le
    have hEv_fd : fderiv ℝ (localHessianMfg.hamiltonian 1) =ᶠ[𝓝 p_sol] fun _ ↦ 0 := by
      filter_upwards [hEv.eventually_nhds] with q hq
      have hq_ev : localHessianMfg.hamiltonian 1 =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := hq
      rw [hq_ev.fderiv_eq]; simp
    rw [hEv_fd.fderiv_eq]; simp
  refine ⟨⟨zero_lt_one, ⟨1, by change (1 : ℝ) ∈ Icc 0 2; norm_num⟩, isCompact_Icc,
      fun _ h ↦ h.1, fun x ↦ by
        change ContinuousOn (fun a : EuclideanSpace ℝ (Fin 2) ↦
          ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 1) ^ 2) _
        exact (continuous_finsetSum _ fun y _ ↦
          ((EuclideanSpace.proj y).continuous.sub continuous_const).pow 2).continuousOn,
      fun x p ↦ by
        simpa [localHessianMfg, show (1 + 1 : ℝ) = 2 by norm_num] using
          quadSelector_isOptimal (lo := 0) (hi := 2) (c := 1) (by norm_num) x p,
      fun _ _ _ ↦ differentiableAt_const _, fun _ _ _ ↦ differentiableAt_const _,
      ⟨0, fun _ ↦ hconst_lip 0⟩, ⟨0, fun x ↦ hconst_lip (if x = 0 then 4 else 0)⟩,
      fun _ _ ↦ by simp [localHessianMfg], fun _ _ ↦ by simp [localHessianMfg],
      fun x ↦ quadBox_hamiltonian_reg localHessianMfg 0 2 1 (by norm_num) (by norm_num)
        rfl rfl rfl (by norm_num) (by norm_num) x⟩,
    hosc_ge, localHessianMfg_not_c2, hnot_reg, hD2_zero⟩

/-! ## 5. Empty Parameter Set Boundary (`paramSet = ∅`) -/

/-- Parametric family with empty parameter set `paramSet = ∅`: satisfies `IsParametricRegular`
vacuously, while admitting no probability measure supported on `flowMapDomainSet`. -/
def emptyParamFamily : ParametricMFGFamily 2 1 where
  horizon := 1
  rateSet := Icc 1 3
  runningActionCost := fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2
  runningMeanFieldCost := fun _ _ ↦ 0
  paramSet := ∅
  paramTerminalCost := fun _ _ _ ↦ 0
  rateSelector := quadSelector 1 3 2

/-- `emptyParamFamily` satisfies `IsParametricRegular`, yet no probability measure `ρ` is
supported on `flowMapDomainSet emptyParamFamily` (`sample_complexity`'s measure hypothesis forces
`paramSet.Nonempty`). -/
theorem emptyParamSet_no_probMeasure :
    IsParametricRegular emptyParamFamily ∧
    ¬ ∃ ρ : Measure (Fin (2 + 1 + 1) → ℝ),
      IsProbabilityMeasure ρ ∧ ρ (flowMapDomainSet emptyParamFamily)ᶜ = 0 := by
  have hconst_lip : LipschitzOnWith 0 (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)))
      (probSimplexSet 2) :=
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
      rw [show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 from by ext; simp]; simp
  have hreg : IsParametricRegular emptyParamFamily :=
    ⟨isCompact_empty, zero_lt_one, ⟨2, by change (2 : ℝ) ∈ Icc 1 3; norm_num⟩, isCompact_Icc,
      fun a ha ↦ le_trans zero_le_one ha.1,
      fun x ↦ by
        change ContinuousOn (fun a : EuclideanSpace ℝ (Fin 2) ↦
          ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2) _
        exact (continuous_finsetSum _ fun y _ ↦
          ((EuclideanSpace.proj y).continuous.sub continuous_const).pow 2).continuousOn,
      fun x p ↦ quadSelector_isOptimal (lo := 1) (hi := 3) (c := 2) (by norm_num) x p,
      fun _ _ _ ↦ differentiableAt_const _, ⟨0, fun _ ↦ hconst_lip⟩,
      fun _ _ ↦ by simp [emptyParamFamily],
      ⟨0, fun _ hκ ↦ False.elim hκ⟩, fun _ hκ ↦ False.elim hκ,
      ⟨1, 2, 1 / 4, 0, by norm_num, by norm_num,
        ⟨2, by change (2 : ℝ) ∈ Icc 1 3; norm_num, fun _ hκ ↦ False.elim hκ⟩,
        fun _ hκ ↦ False.elim hκ⟩,
      ⟨1, zero_lt_one, fun _ hκ ↦ False.elim hκ⟩⟩
  refine ⟨hreg, fun ⟨ρ, _, hρ⟩ ↦ ?_⟩
  have hemp : flowMapDomainSet emptyParamFamily = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ hx.2.2
  rw [hemp, compl_empty, measure_univ] at hρ
  exact one_ne_zero hρ

end Papers.arxiv_2602_13169

