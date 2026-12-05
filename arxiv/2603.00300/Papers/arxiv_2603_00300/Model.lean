module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Xiaoqian Gong, Alexander Keimer,
   "Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model",
   arXiv:2603.00300, https://arxiv.org/abs/2603.00300. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The Bando--Follow-the-Leader Car-Following Model

This module formalizes the optimal velocity function, the Bando--Follow-the-Leader (Bando-FtL)
acceleration, the coupled nonlinear ODE system for $N + 1$ vehicles (and the two-vehicle case),
and comparison barrier lemmas used in finite- and infinite-horizon well-posedness.

## Main declarations

* `OptimalVelocityFn`: optimal velocity function $V \in C^1([0, \infty); [0, v_{\max}])$ with
  strictly positive bounded derivative $V'(h) \in (0, L]$ and $\sup_{h \ge 0} V(h) = v_{\max}$.
* `exampleOptimalVelocity`: concrete hyperbolic-tangent optimal velocity function.
* `bandoAcc`: the Bando--Follow-the-Leader acceleration $\mathrm{Acc}(a, b, c)$.
* `IsBandoFtLSol` / `IsTwoVehicleSol`: integral and classical solutions of the $N + 1$ and
  two-vehicle Bando-FtL systems (finite-horizon existence/uniqueness is in `FiniteHorizon.lean`).

## Source correspondence

* `ex_article.tex`, `defi:bando_acceleration`, `eq:assumption_V`, `defi:ACC` (Section 2).
* `ex_article.tex`, `rem:optimal_velocity`, `eq:optimal_velocity_function_example` (Section 2).
* `ex_article.tex`, `system_dyn`, `defi:solution` (Section 2).
* `ex_article.tex`, `eqn: leading`, `dyn_2_vehicle` (Section 3.1).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2603_00300

/-! ### Optimal velocity function -/

/-- An admissible optimal velocity function $V : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with
maximal velocity $v_{\max} = \sup_{h \ge 0} V(h) > 0$ and derivative $V'(h) \in (0, L]$ on
$[0, \infty)$. -/
structure OptimalVelocityFn where
  /-- Underlying velocity map $h \mapsto V(h)$. -/
  toFun : ℝ → ℝ
  /-- Derivative map $h \mapsto V'(h)$ on $[0, \infty)$. -/
  derivFun : ℝ → ℝ
  /-- Maximal allowable velocity $v_{\max} = \|V\|_{L^\infty([0,\infty))}$. -/
  vMax : ℝ
  /-- Lipschitz / derivative upper bound $L > 0$. -/
  lipBound : ℝ
  /-- Positivity of $v_{\max}$. -/
  vMax_pos : 0 < vMax
  /-- Positivity of the derivative upper bound $L$. -/
  lipBound_pos : 0 < lipBound
  /-- Differentiability of $V$ with derivative `derivFun` on $[0, \infty)$. -/
  hasDerivAt_of_nonneg : ∀ {h : ℝ}, 0 ≤ h → HasDerivAt toFun (derivFun h) h
  /-- Continuity of $V'$ on $[0, \infty)$. -/
  continuousOn_deriv : ContinuousOn derivFun (Ici 0)
  /-- Nonnegativity of $V$ on $[0, \infty)$. -/
  nonneg : ∀ {h : ℝ}, 0 ≤ h → 0 ≤ toFun h
  /-- Upper bound $V(h) \le v_{\max}$ on $[0, \infty)$. -/
  le_vMax : ∀ {h : ℝ}, 0 ≤ h → toFun h ≤ vMax
  /-- Strict positivity of $V'$ on $[0, \infty)$. -/
  deriv_pos : ∀ {h : ℝ}, 0 ≤ h → 0 < derivFun h
  /-- Upper bound $V'(h) \le L$ on $[0, \infty)$. -/
  deriv_le : ∀ {h : ℝ}, 0 ≤ h → derivFun h ≤ lipBound
  /-- Asymptotic attainment $\sup_{h \ge 0} V(h) = v_{\max}$ (every $u < v_{\max}$ is exceeded). -/
  exists_gt_of_lt_vMax : ∀ {u : ℝ}, u < vMax → ∃ h : ℝ, 0 ≤ h ∧ u < toFun h

/-- Coercion from an `OptimalVelocityFn` to its underlying real-valued function. -/
instance : CoeFun OptimalVelocityFn fun _ ↦ ℝ → ℝ := ⟨OptimalVelocityFn.toFun⟩

namespace OptimalVelocityFn

/-- Continuity of $V$ on $[0, \infty)$. -/
lemma continuousOn (V : OptimalVelocityFn) : ContinuousOn V (Ici 0) :=
  fun _ hh ↦ (V.hasDerivAt_of_nonneg hh).continuousAt.continuousWithinAt

/-- Strict monotonicity of $V$ on $[0, \infty)$. -/
lemma strictMonoOn (V : OptimalVelocityFn) : StrictMonoOn V (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) V.continuousOn ?_
  intro h hh
  have hh0 : 0 ≤ h := interior_subset hh
  rw [(V.hasDerivAt_of_nonneg hh0).deriv]
  exact V.deriv_pos hh0

/-- Monotonicity of $V$ on $[0, \infty)$. -/
lemma monotoneOn (V : OptimalVelocityFn) : MonotoneOn V (Ici 0) :=
  V.strictMonoOn.monotoneOn

/-- Global Lipschitz property of $V$ on $[0, \infty)$ with constant `lipBound`. -/
lemma lipschitzOnWith (V : OptimalVelocityFn) :
    LipschitzOnWith ⟨V.lipBound, V.lipBound_pos.le⟩ V (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y hy x hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope V V.derivFun hlt
      (V.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx)))
      (fun s hs ↦ V.hasDerivAt_of_nonneg (le_trans hx hs.1.le))
    have hc0 : 0 ≤ c := le_trans hx hc.1.le
    have hdiff : V y - V x = V.derivFun c * (y - x) :=
      (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (V x) (V y), abs_sub_comm x y, hdiff, abs_mul,
      abs_of_pos (V.deriv_pos hc0), abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (V.deriv_le hc0) (sub_nonneg.mpr hlt.le)

/-- Intermediate value property: every $u \in [V(0), v_{\max})$ is attained at a unique
$h \ge 0$. -/
lemma existsUnique_of_mem_Ico (V : OptimalVelocityFn) {u : ℝ} (hu : u ∈ Ico (V 0) V.vMax) :
    ∃! h : ℝ, 0 ≤ h ∧ V h = u := by
  obtain ⟨h₁, hh₁, hu₁⟩ := V.exists_gt_of_lt_vMax hu.2
  have hmem : u ∈ Icc (V 0) (V h₁) := ⟨hu.1, hu₁.le⟩
  have hivt := intermediate_value_Icc hh₁ (V.continuousOn.mono (Icc_subset_Ici_self)) hmem
  obtain ⟨h, hh_icc, hh_eq⟩ := hivt
  refine ⟨h, ⟨hh_icc.1, hh_eq⟩, fun y hy ↦ ?_⟩
  exact V.strictMonoOn.injOn hy.1 hh_icc.1 (hy.2.trans hh_eq.symm)

/-- Inverse optimal velocity $V^{-1}(u) \in [0, \infty)$ for $u \in [V(0), v_{\max})$, extended
by `0` outside $[V(0), v_{\max})$. -/
noncomputable def invVel (V : OptimalVelocityFn) (u : ℝ) : ℝ :=
  if hu : u ∈ Ico (V 0) V.vMax then Classical.choose (V.existsUnique_of_mem_Ico hu).exists else 0

lemma invVel_nonneg (V : OptimalVelocityFn) (u : ℝ) : 0 ≤ V.invVel u := by
  unfold invVel
  split_ifs with hu
  · exact (Classical.choose_spec (V.existsUnique_of_mem_Ico hu).exists).1
  · exact le_rfl

@[simp]
lemma apply_invVel (V : OptimalVelocityFn) {u : ℝ} (hu : u ∈ Ico (V 0) V.vMax) :
    V (V.invVel u) = u := by
  unfold invVel
  split_ifs
  exact (Classical.choose_spec (V.existsUnique_of_mem_Ico hu).exists).2

lemma invVel_pos (V : OptimalVelocityFn) {u : ℝ} (hu : u ∈ Ioo (V 0) V.vMax) :
    0 < V.invVel u := by
  have h0 := V.invVel_nonneg u
  refine lt_of_le_of_ne h0 fun h_eq ↦ ?_
  have hspec := V.apply_invVel ⟨hu.1.le, hu.2⟩
  rw [← h_eq] at hspec
  linarith [hu.1]

@[simp]
lemma invVel_apply (V : OptimalVelocityFn) {h : ℝ} (hh : 0 ≤ h) (hv : V h < V.vMax) :
    V.invVel (V h) = h := by
  have hu : V h ∈ Ico (V 0) V.vMax := ⟨V.monotoneOn le_rfl hh hh, hv⟩
  exact V.strictMonoOn.injOn (V.invVel_nonneg _) hh (V.apply_invVel hu)

lemma strictMonoOn_invVel (V : OptimalVelocityFn) :
    StrictMonoOn V.invVel (Ico (V 0) V.vMax) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hle
  push Not at hle
  have := V.monotoneOn (V.invVel_nonneg u₂) (V.invVel_nonneg u₁) hle
  rw [V.apply_invVel hu₁, V.apply_invVel hu₂] at this
  linarith

lemma monotoneOn_invVel (V : OptimalVelocityFn) :
    MonotoneOn V.invVel (Ico (V 0) V.vMax) :=
  V.strictMonoOn_invVel.monotoneOn

lemma invVel_lt_iff (V : OptimalVelocityFn) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ico (V 0) V.vMax) (hu₂ : u₂ ∈ Ico (V 0) V.vMax) :
    V.invVel u₁ < V.invVel u₂ ↔ u₁ < u₂ :=
  V.strictMonoOn_invVel.lt_iff_lt hu₁ hu₂

lemma invVel_le_iff (V : OptimalVelocityFn) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ico (V 0) V.vMax) (hu₂ : u₂ ∈ Ico (V 0) V.vMax) :
    V.invVel u₁ ≤ V.invVel u₂ ↔ u₁ ≤ u₂ :=
  V.strictMonoOn_invVel.le_iff_le hu₁ hu₂

end OptimalVelocityFn

/-! ### Example optimal velocity function (Remark 2.3) -/

/-- Raw formula for the hyperbolic-tangent optimal velocity function $V(h)$ from Eq. (2.2). -/
@[expose] noncomputable def tanhOVRaw (vMax l c ds h : ℝ) : ℝ :=
  vMax * (Real.tanh (c * h - ds) + Real.tanh (l + ds)) / (1 + Real.tanh (l + ds))

/-- Derivative $V'(h)$ of the hyperbolic-tangent optimal velocity function from Eq. (2.2). -/
@[expose] noncomputable def tanhOVDerivRaw (vMax l c ds h : ℝ) : ℝ :=
  c * vMax / (1 + Real.tanh (l + ds)) * (1 / Real.cosh (c * h - ds) ^ 2)

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

private lemma neg_one_lt_tanh (x : ℝ) : -1 < Real.tanh x := by
  have h := tanh_lt_one (-x)
  rw [Real.tanh_neg] at h
  linarith

private lemma tanh_nondecreasing : Monotone Real.tanh := by
  refine monotone_of_deriv_nonneg (fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
  rw [(Real.hasDerivAt_tanh x).deriv]
  positivity

/-- The explicit optimal velocity function from Remark 2.3:
$V(h) = v_{\max} \frac{\tanh(c h - d_s) + \tanh(l + d_s)}{1 + \tanh(l + d_s)}$
for parameters $l, v_{\max}, c, d_s > 0$. -/
noncomputable def exampleOptimalVelocity
    {vMax l c ds : ℝ} (hvMax : 0 < vMax) (hl : 0 < l) (hc : 0 < c) (hds : 0 < ds) :
    OptimalVelocityFn where
  toFun := tanhOVRaw vMax l c ds
  derivFun := tanhOVDerivRaw vMax l c ds
  vMax := vMax
  lipBound := c * vMax / (1 + Real.tanh (l + ds))
  vMax_pos := hvMax
  lipBound_pos := by
    have h1 : 0 < 1 + Real.tanh (l + ds) := by linarith [neg_one_lt_tanh (l + ds)]
    positivity
  hasDerivAt_of_nonneg {h} _ := by
    unfold tanhOVRaw tanhOVDerivRaw
    have hinner : HasDerivAt (fun x ↦ c * x - ds) c h := by
      simpa using ((hasDerivAt_id h).const_mul c).sub_const ds
    have htanh := (Real.hasDerivAt_tanh (c * h - ds)).comp h hinner
    convert ((htanh.add_const (Real.tanh (l + ds))).const_mul vMax).div_const
      (1 + Real.tanh (l + ds)) using 1
    · ext x; dsimp only [Function.comp_apply]
    · ring
  continuousOn_deriv := by
    unfold tanhOVDerivRaw
    fun_prop (disch := intro x _; exact pow_ne_zero 2 (Real.cosh_pos _).ne')
  nonneg {h} hh := by
    unfold tanhOVRaw
    have hlds : 0 < l + ds := add_pos hl hds
    have h1 : 0 < 1 + Real.tanh (l + ds) := by linarith [neg_one_lt_tanh (l + ds)]
    have hle : -(l + ds) ≤ c * h - ds := by nlinarith [hlds]
    have hmono := tanh_nondecreasing hle
    rw [Real.tanh_neg] at hmono
    have hnum : 0 ≤ Real.tanh (c * h - ds) + Real.tanh (l + ds) := by linarith
    positivity
  le_vMax {h} _ := by
    unfold tanhOVRaw
    have h1 : 0 < 1 + Real.tanh (l + ds) := by linarith [neg_one_lt_tanh (l + ds)]
    rw [div_le_iff₀ h1]
    have hlt := tanh_lt_one (c * h - ds)
    nlinarith
  deriv_pos {h} _ := by
    unfold tanhOVDerivRaw
    have h1 : 0 < 1 + Real.tanh (l + ds) := by linarith [neg_one_lt_tanh (l + ds)]
    have hcosh := Real.cosh_pos (c * h - ds)
    positivity
  deriv_le {h} _ := by
    unfold tanhOVDerivRaw
    have h1 : 0 < 1 + Real.tanh (l + ds) := by linarith [neg_one_lt_tanh (l + ds)]
    have hcosh : 1 ≤ Real.cosh (c * h - ds) ^ 2 := by
      have := Real.one_le_cosh (c * h - ds)
      nlinarith
    have hinv : 1 / Real.cosh (c * h - ds) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hcosh
    have hpref : 0 ≤ c * vMax / (1 + Real.tanh (l + ds)) := by positivity
    nlinarith
  exists_gt_of_lt_vMax {u} hu := by
    have h1 : 0 < 1 + Real.tanh (l + ds) := by linarith [neg_one_lt_tanh (l + ds)]
    set ε : ℝ := (vMax - u) * (1 + Real.tanh (l + ds)) / (2 * vMax)
    have hε_pos : 0 < ε := by positivity
    set M : ℝ := Real.log (2 / ε) / 2
    set h : ℝ := max 0 ((M + ds) / c)
    refine ⟨h, le_max_left _ _, ?_⟩
    unfold tanhOVRaw
    rw [lt_div_iff₀ h1]
    have hM_le : M ≤ c * h - ds := by
      have : (M + ds) / c ≤ h := le_max_right _ _
      have := (div_le_iff₀ hc).mp this
      linarith
    have hmono := tanh_nondecreasing hM_le
    have htM : 1 - ε < Real.tanh M := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hexpM : Real.exp M * Real.exp M = Real.exp (2 * M) := by
        rw [← Real.exp_add]; ring_nf
      have h2M : 2 * M = Real.log (2 / ε) := by unfold M; ring
      have hexp2M : Real.exp (2 * M) = 2 / ε := by
        rw [h2M, Real.exp_log (by positivity)]
      have hexp_neg : Real.exp (-M) * Real.exp M = 1 := by
        rw [← Real.exp_add]; simp
      have hcosh_pos : 0 < (Real.exp M + Real.exp (-M)) / 2 := by positivity
      rw [lt_div_iff₀ hcosh_pos]
      have hmul : (Real.exp M + Real.exp (-M)) * Real.exp M = 2 / ε + 1 := by
        calc (Real.exp M + Real.exp (-M)) * Real.exp M
            = Real.exp M * Real.exp M + Real.exp (-M) * Real.exp M := by ring
          _ = 2 / ε + 1 := by rw [hexpM, hexp2M, hexp_neg]
      have hsub : (Real.exp M - Real.exp (-M)) * Real.exp M = 2 / ε - 1 := by
        calc (Real.exp M - Real.exp (-M)) * Real.exp M
            = Real.exp M * Real.exp M - Real.exp (-M) * Real.exp M := by ring
          _ = 2 / ε - 1 := by rw [hexpM, hexp2M, hexp_neg]
      have hexp_pos := Real.exp_pos M
      have hkey : ((1 - ε) * ((Real.exp M + Real.exp (-M)) / 2)) * Real.exp M <
          ((Real.exp M - Real.exp (-M)) / 2) * Real.exp M := by
        have h1' : ((1 - ε) * ((Real.exp M + Real.exp (-M)) / 2)) * Real.exp M =
            (1 - ε) * (2 / ε + 1) / 2 := by linear_combination (1 - ε) / 2 * hmul
        have h2' : ((Real.exp M - Real.exp (-M)) / 2) * Real.exp M = (2 / ε - 1) / 2 := by
          linear_combination (1 / 2 : ℝ) * hsub
        rw [h1', h2']
        have hε_ne : ε ≠ 0 := hε_pos.ne'
        have : (1 - ε) * (2 / ε + 1) = 2 / ε - 1 - ε := by field_simp; ring
        linarith
      exact lt_of_mul_lt_mul_right hkey hexp_pos.le
    have hε_eq : ε * vMax = (vMax - u) * (1 + Real.tanh (l + ds)) / 2 := by
      unfold ε; field_simp
    nlinarith

lemma exampleOptimalVelocity_apply
    {vMax l c ds : ℝ} (hvMax : 0 < vMax) (hl : 0 < l) (hc : 0 < c) (hds : 0 < ds) (h : ℝ) :
    exampleOptimalVelocity hvMax hl hc hds h =
      vMax * (Real.tanh (c * h - ds) + Real.tanh (l + ds)) / (1 + Real.tanh (l + ds)) := by
  unfold exampleOptimalVelocity
  rfl

lemma exampleOptimalVelocity_deriv
    {vMax l c ds : ℝ} (hvMax : 0 < vMax) (hl : 0 < l) (hc : 0 < c) (hds : 0 < ds) (h : ℝ) :
    (exampleOptimalVelocity hvMax hl hc hds).derivFun h =
      c * vMax / (1 + Real.tanh (l + ds)) * (1 / Real.cosh (c * h - ds) ^ 2) := by
  unfold exampleOptimalVelocity
  rfl

lemma exampleOptimalVelocity_vMax
    {vMax l c ds : ℝ} (hvMax : 0 < vMax) (hl : 0 < l) (hc : 0 < c) (hds : 0 < ds) :
    (exampleOptimalVelocity hvMax hl hc hds).vMax = vMax := by
  unfold exampleOptimalVelocity
  rfl

/-! ### Bando--Follow-the-Leader acceleration and ODE solutions -/

/-- The Bando--Follow-the-Leader acceleration $\mathrm{Acc}(a, b, c) = \alpha(V(a) - b) +
\beta \frac{c - b}{a^2}$ for space headway $a > 0$, follower velocity $b$, and leader velocity
$c$ (Definition 2.1). -/
@[expose] noncomputable def bandoAcc (α β : ℝ) (V : OptimalVelocityFn) (a b c : ℝ) : ℝ :=
  α * (V a - b) + β * ((c - b) / a ^ 2)

@[simp]
lemma bandoAcc_apply (α β : ℝ) (V : OptimalVelocityFn) (a b c : ℝ) :
    bandoAcc α β V a b c = α * (V a - b) + β * ((c - b) / a ^ 2) := rfl

lemma bandoAcc_eq_zero_at_eq (α β : ℝ) (V : OptimalVelocityFn) {hStar vStar : ℝ}
    (hV : V hStar = vStar) :
    bandoAcc α β V hStar vStar vStar = 0 := by
  simp [bandoAcc, hV]

/-- An integral solution $(x, v)$ to the $N + 1$-vehicle Bando--Follow-the-Leader system on $[0, T]$
(Definitions 2.4 and 2.5), indexed by $i \in \mathrm{Fin}(N + 1)$ where $i = 0$ is the leader
with prescribed velocity $v_\ell$ and $i = k + 1$ ($0 \le k < N$) are the $N$ followers. -/
structure IsBandoFtLSol {N : ℕ} (α β l : ℝ) (V : OptimalVelocityFn) (T : ℝ)
    (vLead : ℝ → ℝ) (x₀ v₀ : Fin (N + 1) → ℝ) (x v : Fin (N + 1) → ℝ → ℝ) : Prop where
  /-- Leader velocity matches $v_\ell$ on $[0, T]$. -/
  leader_vel : ∀ t ∈ Icc (0 : ℝ) T, v 0 t = vLead t
  /-- Nonnegativity of velocities on $[0, T]$. -/
  vel_nonneg : ∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ v i t
  /-- Positive intervehicle space headway $h_{k+1}(t) = x_k(t) - x_{k+1}(t) - l > 0$ on $[0, T]$. -/
  headway_pos : ∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
    0 < x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l
  /-- Integrability of velocities on $[0, T]$. -/
  vel_integrable : ∀ i : Fin (N + 1), IntervalIntegrable (v i) volume 0 T
  /-- Position integral equation $x_i(t) = x_{i,0} + \int_0^t v_i(s)\,ds$. -/
  pos_eq : ∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) T,
    x i t = x₀ i + ∫ s in (0 : ℝ)..t, v i s
  /-- Integrability of follower accelerations on $[0, T]$. -/
  acc_integrable : ∀ (k : ℕ) (hk : k < N),
    IntervalIntegrable (fun s ↦ bandoAcc α β V
      (x ⟨k, Nat.lt_succ_of_lt hk⟩ s - x ⟨k + 1, Nat.succ_lt_succ hk⟩ s - l)
      (v ⟨k + 1, Nat.succ_lt_succ hk⟩ s) (v ⟨k, Nat.lt_succ_of_lt hk⟩ s)) volume 0 T
  /-- Velocity integral equation for each follower $k + 1$. -/
  vel_eq : ∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
    v ⟨k + 1, Nat.succ_lt_succ hk⟩ t = v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ +
      ∫ s in (0 : ℝ)..t, bandoAcc α β V
        (x ⟨k, Nat.lt_succ_of_lt hk⟩ s - x ⟨k + 1, Nat.succ_lt_succ hk⟩ s - l)
        (v ⟨k + 1, Nat.succ_lt_succ hk⟩ s) (v ⟨k, Nat.lt_succ_of_lt hk⟩ s)

/-- Classical / global-in-time solution of the two-vehicle Bando--Follow-the-Leader system on
$[0, \infty)$ (Definition 3.3, Eqs. (3.2)–(3.3)). -/
structure IsTwoVehicleSol (α β l : ℝ) (V : OptimalVelocityFn)
    (vLead : ℝ → ℝ) (xLead₀ x₀ v₀ : ℝ) (xLead x v : ℝ → ℝ) : Prop where
  /-- Leader position initial value. -/
  xLead_zero : xLead 0 = xLead₀
  /-- Leader velocity derivative $\dot{x}_\ell(t) = v_\ell(t)$ for $t \ge 0$. -/
  hasDerivAt_xLead : ∀ {t : ℝ}, 0 ≤ t → HasDerivAt xLead (vLead t) t
  /-- Follower position initial value. -/
  x_zero : x 0 = x₀
  /-- Follower velocity initial value. -/
  v_zero : v 0 = v₀
  /-- Follower velocity nonnegativity for $t \ge 0$. -/
  vel_nonneg : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ v t
  /-- Follower positive space headway $h(t) = x_\ell(t) - x(t) - l > 0$ for $t \ge 0$. -/
  headway_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < xLead t - x t - l
  /-- Follower position ODE $\dot{x}(t) = v(t)$ for $t \ge 0$. -/
  hasDerivAt_x : ∀ {t : ℝ}, 0 ≤ t → HasDerivAt x (v t) t
  /-- Follower velocity ODE $\dot{v}(t) = \mathrm{Acc}(h(t), v(t), v_\ell(t))$ for $t \ge 0$. -/
  hasDerivAt_v : ∀ {t : ℝ}, 0 ≤ t →
    HasDerivAt v (bandoAcc α β V (xLead t - x t - l) (v t) (vLead t)) t

/-- Space headway $h(t) = x_\ell(t) - x(t) - l$ of the follower. -/
@[expose] def headway (l : ℝ) (xLead x : ℝ → ℝ) (t : ℝ) : ℝ :=
  xLead t - x t - l

@[simp]
lemma headway_apply (l : ℝ) (xLead x : ℝ → ℝ) (t : ℝ) :
    headway l xLead x t = xLead t - x t - l := rfl

lemma IsTwoVehicleSol.hasDerivAt_headway
    {α β l : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (headway l xLead x) (vLead t - v t) t := by
  unfold headway
  exact ((hsol.hasDerivAt_xLead ht).sub (hsol.hasDerivAt_x ht)).sub_const l

/-! ### Barrier comparison helpers on intervals -/

/-- If $f$ is continuous on $[a, b]$ with $f(a) \le M$ and $f'(s) \le 0$ whenever $s \in (a, b]$
and $f(s) > M$, then $f(t) \le M$ for all $t \in [a, b]$. -/
lemma barrier_le_of_derivWithin_nonpos {f f' : ℝ → ℝ} {a b M : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ M)
    (hderiv : ∀ s ∈ Ioc a b, M < f s → HasDerivWithinAt f (f' s) (Icc a b) s ∧ f' s ≤ 0) :
    ∀ t ∈ Icc a b, f t ≤ M := by
  intro t ht
  by_contra hgt
  push Not at hgt
  let S := {s ∈ Icc a t | f s ≤ M}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, ha⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have hcont_t : ContinuousOn f (Icc a t) := hf.mono (Icc_subset_Icc_right ht.2)
    have hS_eq : S = Icc a t ∩ (Icc a t ∩ f ⁻¹' Iic M) := by
      ext s; simp [S]
    rw [hS_eq]
    exact isClosed_Icc.inter (hcont_t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  let s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun h_eq ↦ by linarith [h_eq ▸ hs₀_mem.2]
  have hgt_on : ∀ s ∈ Ioc s₀ t, M < f s := by
    intro s hs
    by_contra hle_s
    push Not at hle_s
    have : s ≤ s₀ := le_csSup hS_bdd ⟨⟨le_trans hs₀_mem.1.1 hs.1.le, hs.2⟩, hle_s⟩
    linarith [hs.1]
  have hfs₀_eq : f s₀ = M := by
    refine le_antisymm hs₀_mem.2 ?_
    have hcont_at : ContinuousWithinAt f (Icc a t) s₀ :=
      hf.mono (Icc_subset_Icc_right ht.2) s₀ hs₀_mem.1
    have hlim : Tendsto f (𝓝[Ioo s₀ t] s₀) (𝓝 (f s₀)) :=
      hcont_at.tendsto.mono_left (nhdsWithin_mono s₀ (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc_left hs₀_mem.1.1)))
    have hne : NeBot (𝓝[Ioo s₀ t] s₀) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hs₀_lt.ne]; exact ⟨le_rfl, hs₀_lt.le⟩)
    exact ge_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_on s ⟨hs.1, hs.2.le⟩).le)
  have hderiv_open : ∀ s ∈ Ioo s₀ t, HasDerivAt f (f' s) s := by
    intro s hs
    have hs_ioc : s ∈ Ioc a b := ⟨lt_of_le_of_lt hs₀_mem.1.1 hs.1, le_trans hs.2.le ht.2⟩
    have hwd := (hderiv s hs_ioc (hgt_on s ⟨hs.1, hs.2.le⟩)).1
    exact hwd.hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt hs₀_mem.1.1 hs.1)
      (lt_of_lt_of_le hs.2 ht.2))
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hs₀_lt
    (hf.mono (Icc_subset_Icc hs₀_mem.1.1 ht.2)) hderiv_open
  have hc_nonpos := (hderiv c ⟨lt_of_le_of_lt hs₀_mem.1.1 hc_mem.1, le_trans hc_mem.2.le ht.2⟩
    (hgt_on c ⟨hc_mem.1, hc_mem.2.le⟩)).2
  have hslope_pos : 0 < (f t - f s₀) / (t - s₀) := div_pos (by linarith) (by linarith)
  linarith

/-- Dual barrier lemma on $[a, b]$ using right/within derivatives on $[a, b]$. -/
lemma barrier_ge_of_derivWithin_nonneg {f f' : ℝ → ℝ} {a b M : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : M ≤ f a)
    (hderiv : ∀ s ∈ Ioc a b, f s < M → HasDerivWithinAt f (f' s) (Icc a b) s ∧ 0 ≤ f' s) :
    ∀ t ∈ Icc a b, M ≤ f t := by
  have h := barrier_le_of_derivWithin_nonpos (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) (M := -M)
    hf.neg (neg_le_neg ha) fun s hs hlt ↦
      ⟨(hderiv s hs (neg_lt_neg_iff.mp hlt)).1.neg,
        neg_nonpos.mpr (hderiv s hs (neg_lt_neg_iff.mp hlt)).2⟩
  intro t ht
  exact neg_le_neg_iff.mp (h t ht)

/-- Global-ray barrier lemma on $[0, \infty)$: if $f$ is continuous on $[0, \infty)$ with
$f(0) \le M$ and $\dot{f}(s) \le 0$ whenever $s > 0$ and $f(s) > M$, then $f(t) \le M$ for all
$t \ge 0$. -/
lemma barrier_le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn f (Ici 0)) (ha : f 0 ≤ M)
    (hderiv : ∀ s : ℝ, 0 < s → M < f s → HasDerivAt f (f' s) s ∧ f' s ≤ 0) :
    ∀ t : ℝ, 0 ≤ t → f t ≤ M := by
  intro t ht
  exact barrier_le_of_derivWithin_nonpos (hf.mono Icc_subset_Ici_self) ha
    (fun s hs hgt ↦ ⟨(hderiv s hs.1 hgt).1.hasDerivWithinAt, (hderiv s hs.1 hgt).2⟩)
    t ⟨ht, le_rfl⟩

/-- Dual global-ray barrier lemma on $[0, \infty)$. -/
lemma barrier_ge_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn f (Ici 0)) (ha : M ≤ f 0)
    (hderiv : ∀ s : ℝ, 0 < s → f s < M → HasDerivAt f (f' s) s ∧ 0 ≤ f' s) :
    ∀ t : ℝ, 0 ≤ t → M ≤ f t := by
  intro t ht
  exact barrier_ge_of_derivWithin_nonneg (hf.mono Icc_subset_Ici_self) ha
    (fun s hs hlt ↦ ⟨(hderiv s hs.1 hlt).1.hasDerivWithinAt, (hderiv s hs.1 hlt).2⟩)
    t ⟨ht, le_rfl⟩


end Papers.arxiv_2603_00300
