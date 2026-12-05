module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Ping Tang, Guan-Ju Peng, "Characterizing
   Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning",
   arXiv:2608.26765 (v1), https://arxiv.org/abs/2608.26765v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_26765.Noise

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Setting, Zero-Sum State Space, Objective Regularity, and Asymptotic Scales

This module defines the zero-sum control state space, Option-II control-variate reparametrization,
$C^5$ strongly convex objective assumptions, Taylor remainder bounds, and bivariate asymptotic
scales and coefficients for the homogeneous scalar fixed-$H$ stochastic SCAFFOLD analysis of
`arXiv:2608.26765v1`.

## Main declarations

* `zeroSumSubspace`, `ZeroSumState`: closed zero-sum control subspace
  $\mathcal{X}_0 = \{(x, \xi) \in \mathbb{R} \times \mathbb{R}^N : \sum_{c=1}^N \xi_c = 0\}$
  equipped with the Euclidean $L^2$ norm on $\xi$ and Polish/proper Borel structure.
* `optionIIClientControl`, `optionIIServerControl`, `optionII_control_reparametrization`:
  exact equivalence between standard Option-II SCAFFOLD control updates and zero-sum variables
  $\xi_c = c_{\mathrm{srv}} - c_c$.
* `SmoothObjective`: $C^5$ strongly convex, $L$-smooth scalar objective with unique minimizer at
  $x^\star = 0$ (`SmoothObjective.strict_min_zero`), sample-loss smoothness inheritance
  (`SmoothObjective.sampleLoss`), quadratic and cubic remainder bounds for $q(y) = f'(y) - a y$,
  and $C^5$ gradient Taylor remainder bounds.
* `smallScale`, `remScale`, `fourthScale`, `B20Local`, `B20Ctrl`, `B20SCAF`,
  `crossoverScale`, `biasHeightFactor`, `B20SCAF_ne_zero_iff`: bivariate asymptotic scales and
  stationary-bias coefficients.

## Source correspondence

* `sections/03_setting.tex`: Option-II control reparametrization.
* `sections/04_main_result.tex`: $B_{20}^{\mathrm{SCAF}}(H)$, crossover scale $N_\times$,
  monotonicity of $(H-1)(5H-1)/H$, and quadratic/deterministic vanishing.
* `sections/05_mechanism.tex`: source-wise coefficients $B_{20}^{\mathrm{local}}(H)$ and
  $B_{20}^{\mathrm{ctrl}}(H)$ (`\label{eq:Blocal-main}`--`\label{eq:Bsum-main}`).
* `appendix/A_scope_and_inputs.tex`: Assumptions `\label{ass:scope}`, sample-loss representation
  remark, and scales `\label{eq:scales}`.
* `appendix/I_uniformity_and_semantics.tex`: Remark on when $B_{20}^{\mathrm{SCAF}}(H) \ne 0$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval Topology

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section ZeroSumStateSpace

/-- Closed zero-sum control subspace
$\{\xi \in \mathbb{R}^N : \sum_{c=1}^N \xi_c = 0\}$ inside `EuclideanSpace ℝ (Fin N)`. -/
def zeroSumSubspace (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := {ξ | ∑ c : Fin N, ξ c = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib] at hu hv ⊢
    rw [hu, hv, add_zero]
  smul_mem' := by
    intro r u hu
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hu ⊢
    rw [hu, mul_zero]

@[simp]
theorem mem_zeroSumSubspace_iff {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) :
    ξ ∈ zeroSumSubspace N ↔ ∑ c : Fin N, ξ c = 0 :=
  Iff.rfl

@[simp]
theorem sum_zeroSumSubspace {N : ℕ} (ξ : zeroSumSubspace N) :
    ∑ c : Fin N, ξ.1 c = 0 :=
  ξ.2

/-- Closedness of `zeroSumSubspace N` in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_zeroSumSubspace (N : ℕ) :
    IsClosed (zeroSumSubspace N : Set (EuclideanSpace ℝ (Fin N))) := by
  have hsum : ∀ s : Finset (Fin N),
      Continuous (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ∑ c ∈ s, ξ c) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) a).add ih
  exact isClosed_singleton.preimage (hsum Finset.univ)

/-- Completeness of `zeroSumSubspace N`. -/
instance instCompleteSpaceZeroSumSubspace (N : ℕ) : CompleteSpace (zeroSumSubspace N) :=
  (isClosed_zeroSumSubspace N).completeSpace_coe

/-- Second-countability of `zeroSumSubspace N`. -/
instance instSecondCountableZeroSumSubspace (N : ℕ) :
    SecondCountableTopology (zeroSumSubspace N) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Borel measurable space on `zeroSumSubspace N`. -/
instance instMeasurableSpaceZeroSumSubspace (N : ℕ) :
    MeasurableSpace (zeroSumSubspace N) :=
  borel (zeroSumSubspace N)

/-- `BorelSpace` instance on `zeroSumSubspace N`. -/
instance instBorelSpaceZeroSumSubspace (N : ℕ) : BorelSpace (zeroSumSubspace N) :=
  ⟨rfl⟩

/-- `ProperSpace` instance on `zeroSumSubspace N` (closed balls are compact). -/
instance instProperSpaceZeroSumSubspace (N : ℕ) : ProperSpace (zeroSumSubspace N) where
  isCompact_closedBall x r := by
    have himg : Subtype.val '' Metric.closedBall x r =
        (zeroSumSubspace N : Set (EuclideanSpace ℝ (Fin N))) ∩
          Metric.closedBall (x : EuclideanSpace ℝ (Fin N)) r := by
      ext y
      simp only [Set.mem_image, Subtype.exists, Metric.mem_closedBall, Subtype.dist_eq,
        Set.mem_inter_iff, SetLike.mem_coe]
      exact ⟨fun ⟨a, ha, hd, haeq⟩ ↦ haeq ▸ ⟨ha, hd⟩, fun ⟨hy, hd⟩ ↦ ⟨y, hy, hd, rfl⟩⟩
    have hind : Topology.IsInducing
        (Subtype.val : zeroSumSubspace N → EuclideanSpace ℝ (Fin N)) :=
      Topology.IsInducing.subtypeVal
    rw [hind.isCompact_iff, himg]
    exact (isCompact_closedBall (x : EuclideanSpace ℝ (Fin N)) r).of_isClosed_subset
      ((isClosed_zeroSumSubspace N).inter Metric.isClosed_closedBall)
      Set.inter_subset_right

/-- Zero-sum SCAFFOLD state space
$\mathcal{X}_0 = \mathbb{R} \times \mathrm{zeroSumSubspace}(N)$. -/
abbrev ZeroSumState (N : ℕ) : Type := ℝ × zeroSumSubspace N

/-- Option-II client control refresh
$c_c^+ = c_c - c_{\mathrm{srv}} + \frac{x - \theta_{c,H}}{\gamma H}$. -/
def optionIIClientControl (cSrv c_c x θH γ : ℝ) (H : ℕ) : ℝ :=
  c_c - cSrv + (x - θH) / (γ * H)

@[simp]
theorem optionIIClientControl_apply (cSrv c_c x θH γ : ℝ) (H : ℕ) :
    optionIIClientControl cSrv c_c x θH γ H = c_c - cSrv + (x - θH) / (γ * H) := by
  rfl

/-- Option-II server control refresh
$c_{\mathrm{srv}}^+ = c_{\mathrm{srv}} + N^{-1}\sum_j (c_j^+ - c_j)$. -/
def optionIIServerControl {N : ℕ} (cSrv : ℝ) (c cPlus : Fin N → ℝ) : ℝ :=
  cSrv + (N : ℝ)⁻¹ * ∑ j : Fin N, (cPlus j - c j)

@[simp]
theorem optionIIServerControl_apply {N : ℕ} (cSrv : ℝ) (c cPlus : Fin N → ℝ) :
    optionIIServerControl cSrv c cPlus = cSrv + (N : ℝ)⁻¹ * ∑ j : Fin N, (cPlus j - c j) := by
  rfl

/-- Exact equivalence between standard Option-II SCAFFOLD control updates and zero-sum
control variables $\xi_c = c_{\mathrm{srv}} - c_c$ under full participation. -/
theorem optionII_control_reparametrization {N : ℕ} (hN : 0 < N) (H : ℕ) (hH : 0 < H)
    {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) (cInit θH : Fin N → ℝ) :
    let cSrv := (N : ℝ)⁻¹ * ∑ j : Fin N, cInit j
    let ξ : Fin N → ℝ := fun c ↦ cSrv - cInit c
    let xPlus := (N : ℝ)⁻¹ * ∑ j : Fin N, θH j
    let cPlus : Fin N → ℝ := fun c ↦ optionIIClientControl cSrv (cInit c) x (θH c) γ H
    let cSrvPlus := optionIIServerControl cSrv cInit cPlus
    (∑ c : Fin N, (cSrvPlus - cPlus c) = 0) ∧
    (∀ c : Fin N, cSrvPlus - cPlus c = ξ c + (θH c - xPlus) / (γ * H)) := by
  intro cSrv ξ xPlus cPlus cSrvPlus
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hsum_diff : ∑ j : Fin N, (cPlus j - cInit j) =
      -(N : ℝ) * cSrv + (N : ℝ) * (x - xPlus) / (γ * H) := by
    have hterm : ∀ j : Fin N, cPlus j - cInit j = -cSrv + (x - θH j) / (γ * H) := by
      intro j
      dsimp only [cPlus, optionIIClientControl]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hxplus : ∑ j : Fin N, θH j = (N : ℝ) * xPlus := by
      dsimp only [xPlus]
      rw [mul_inv_cancel_left₀ hN0]
    rw [hxplus]
    ring
  have hsrv : cSrvPlus = (x - xPlus) / (γ * H) := by
    dsimp only [cSrvPlus, optionIIServerControl]
    rw [hsum_diff]
    field_simp [hN0, hγ, hH0]
    ring
  have hcoord : ∀ c : Fin N, cSrvPlus - cPlus c = ξ c + (θH c - xPlus) / (γ * H) := by
    intro c
    rw [hsrv]
    dsimp only [cPlus, optionIIClientControl, ξ]
    field_simp [hγ, hH0]
    ring
  refine ⟨?_, hcoord⟩
  simp_rw [hcoord, Finset.sum_add_distrib]
  have hsum1 : ∑ c : Fin N, ξ c = 0 := by
    have h1 : ∑ c : Fin N, (cSrv - cInit c) = (N : ℝ) * cSrv - ∑ c : Fin N, cInit c := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h2 : ∑ c : Fin N, cInit c = (N : ℝ) * cSrv := by
      dsimp only [cSrv]
      rw [mul_inv_cancel_left₀ hN0]
    dsimp only [ξ]
    rw [h1, h2, sub_self]
  have hsum2 : ∑ c : Fin N, (θH c - xPlus) / (γ * H) = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hxplus : ∑ c : Fin N, θH c = (N : ℝ) * xPlus := by
      dsimp only [xPlus]
      rw [mul_inv_cancel_left₀ hN0]
    rw [hxplus, sub_self, zero_div]
  rw [hsum1, hsum2, add_zero]

end ZeroSumStateSpace

section Objective

/-- Smooth strongly convex scalar objective translated so its unique minimizer is at $x^\star = 0$,
satisfying $\mu \le f''(y) \le L$, $f \in C^5(\mathbb{R})$, and uniform derivative bounds
$\sup_y |f^{(j)}(y)| \le K_j$ for $j \in \{3, 4, 5\}$. -/
@[ext]
structure SmoothObjective where
  /-- Objective function $f : \mathbb{R} \to \mathbb{R}$. -/
  f : ℝ → ℝ
  /-- Strong convexity parameter $\mu > 0$. -/
  μ : ℝ
  /-- Smoothness parameter $L \ge \mu$. -/
  L : ℝ
  /-- Uniform bound $K_3 \ge 0$ on $|f'''|$. -/
  K₃ : ℝ
  /-- Uniform bound $K_4 \ge 0$ on $|f''''|$. -/
  K₄ : ℝ
  /-- Uniform bound $K_5 \ge 0$ on $|f^{(5)}|$. -/
  K₅ : ℝ
  /-- Positivity of $\mu$. -/
  μ_pos : 0 < μ
  /-- Ordering $\mu \le L$. -/
  μ_le_L : μ ≤ L
  /-- Nonnegativity of $K_3$. -/
  K₃_nonneg : 0 ≤ K₃
  /-- Nonnegativity of $K_4$. -/
  K₄_nonneg : 0 ≤ K₄
  /-- Nonnegativity of $K_5$. -/
  K₅_nonneg : 0 ≤ K₅
  /-- Five-times continuous differentiability of $f$. -/
  contDiff : ContDiff ℝ 5 f
  /-- Stationarity at the translated optimum $x^\star = 0$. -/
  deriv_zero : deriv f 0 = 0
  /-- Uniform strong convexity $\mu \le f''(y)$. -/
  second_deriv_ge : ∀ y : ℝ, μ ≤ iteratedDeriv 2 f y
  /-- Uniform smoothness $f''(y) \le L$. -/
  second_deriv_le : ∀ y : ℝ, iteratedDeriv 2 f y ≤ L
  /-- Uniform third-derivative bound $|f'''(y)| \le K_3$. -/
  third_deriv_abs_le : ∀ y : ℝ, |iteratedDeriv 3 f y| ≤ K₃
  /-- Uniform fourth-derivative bound $|f''''(y)| \le K_4$. -/
  fourth_deriv_abs_le : ∀ y : ℝ, |iteratedDeriv 4 f y| ≤ K₄
  /-- Uniform fifth-derivative bound $|f^{(5)}(y)| \le K_5$. -/
  fifth_deriv_abs_le : ∀ y : ℝ, |iteratedDeriv 5 f y| ≤ K₅

namespace SmoothObjective

variable (obj : SmoothObjective)

/-- Curvature at the optimum: $a := f''(0) > 0$. -/
def a : ℝ := iteratedDeriv 2 obj.f 0

theorem a_def : obj.a = iteratedDeriv 2 obj.f 0 := by rfl

/-- Third derivative at the optimum: $\tau := f'''(0)$. -/
def τ : ℝ := iteratedDeriv 3 obj.f 0

theorem τ_def : obj.τ = iteratedDeriv 3 obj.f 0 := by rfl

/-- Fourth derivative at the optimum: $\kappa := f''''(0)$. -/
def κ : ℝ := iteratedDeriv 4 obj.f 0

theorem κ_def : obj.κ = iteratedDeriv 4 obj.f 0 := by rfl

/-- Nonlinear gradient remainder $q(y) := f'(y) - a y$. -/
def q (y : ℝ) : ℝ := deriv obj.f y - obj.a * y

theorem q_def (y : ℝ) : obj.q y = deriv obj.f y - obj.a * y := by rfl

/-- Linear-plus-nonlinear decomposition $f'(y) = a y + q(y)$. -/
theorem deriv_eq_add_q (y : ℝ) : deriv obj.f y = obj.a * y + obj.q y := by
  dsimp only [q]; ring

/-- Quintic gradient Taylor remainder
$\rho_5(y) := f'(y) - a y - \frac{\tau}{2} y^2 - \frac{\kappa}{6} y^3$. -/
def rho5 (y : ℝ) : ℝ :=
  deriv obj.f y - obj.a * y - (obj.τ / 2) * y ^ 2 - (obj.κ / 6) * y ^ 3

theorem rho5_def (y : ℝ) :
    obj.rho5 y = deriv obj.f y - obj.a * y - (obj.τ / 2) * y ^ 2 - (obj.κ / 6) * y ^ 3 := by
  rfl

/-- Cubic Taylor expansion of the gradient:
$f'(y) = a y + \frac{\tau}{2} y^2 + \frac{\kappa}{6} y^3 + \rho_5(y)$
(Equation `eq:grad-taylor`). -/
theorem deriv_eq_taylor_add_rho5 (y : ℝ) :
    deriv obj.f y =
      obj.a * y + (obj.τ / 2) * y ^ 2 + (obj.κ / 6) * y ^ 3 + obj.rho5 y := by
  dsimp only [rho5]; ring

/-- Sample-loss representation $F_\varepsilon(y) := f(y) + \varepsilon y$ of the additive
stochastic-gradient oracle (`appendix/A_scope_and_inputs.tex` Remark A.4). -/
def sampleLoss (ε y : ℝ) : ℝ := obj.f y + ε * y

@[simp]
theorem sampleLoss_apply (ε y : ℝ) : obj.sampleLoss ε y = obj.f y + ε * y := by rfl

/-- Positivity of $L$. -/
theorem L_pos : 0 < obj.L := obj.μ_pos.trans_le obj.μ_le_L

/-- Lower bound $\mu \le a$. -/
theorem μ_le_a : obj.μ ≤ obj.a := obj.second_deriv_ge 0

/-- Upper bound $a \le L$. -/
theorem a_le_L : obj.a ≤ obj.L := obj.second_deriv_le 0

/-- Positivity $0 < a$. -/
theorem a_pos : 0 < obj.a := obj.μ_pos.trans_le obj.μ_le_a

/-- Bound $|\tau| \le K_3$. -/
theorem abs_τ_le : |obj.τ| ≤ obj.K₃ := obj.third_deriv_abs_le 0

/-- Bound $|\kappa| \le K_4$. -/
theorem abs_κ_le : |obj.κ| ≤ obj.K₄ := obj.fourth_deriv_abs_le 0

/-- $f' \in C^4(\mathbb{R})$. -/
theorem contDiff_deriv : ContDiff ℝ 4 (deriv obj.f) := by
  have h5 : ContDiff ℝ ((4 : ℕ∞) + 1) obj.f := by
    convert obj.contDiff
    rfl
  exact (contDiff_succ_iff_deriv.mp h5).2.2

/-- Continuity of $f'$. -/
theorem continuous_deriv : Continuous (deriv obj.f) :=
  obj.contDiff_deriv.continuous

/-- Continuity of $q$. -/
theorem continuous_q : Continuous obj.q :=
  obj.continuous_deriv.sub (continuous_const.mul continuous_id)

/-- Continuity of $\rho_5$. -/
theorem continuous_rho5 : Continuous obj.rho5 :=
  (((obj.continuous_deriv.sub (continuous_const.mul continuous_id)).sub
    (continuous_const.mul (continuous_pow 2))).sub
    (continuous_const.mul (continuous_pow 3)))

@[simp]
theorem q_zero : obj.q 0 = 0 := by
  simp [q, obj.deriv_zero]

/-- `HasDerivAt` for $f'$. -/
theorem hasDerivAt_deriv (y : ℝ) :
    HasDerivAt (deriv obj.f) (iteratedDeriv 2 obj.f y) y := by
  have hd : DifferentiableAt ℝ (deriv obj.f) y :=
    (obj.contDiff_deriv.differentiable (by norm_num)).differentiableAt
  rw [congr_fun (iteratedDeriv_succ (n := 1) (f := obj.f)) y, iteratedDeriv_one]
  exact hd.hasDerivAt

/-- Sample-loss gradient identity $\nabla F_\varepsilon(y) = f'(y) + \varepsilon$ and inherited
second-derivative bounds $\mu \le F_\varepsilon''(y) = f''(y) \le L$
(`appendix/A_scope_and_inputs.tex` Remark A.4). -/
theorem sampleLoss_deriv_and_smoothness (ε y : ℝ) :
    deriv (obj.sampleLoss ε) y = deriv obj.f y + ε ∧
      iteratedDeriv 2 (obj.sampleLoss ε) y = iteratedDeriv 2 obj.f y ∧
      obj.μ ≤ iteratedDeriv 2 (obj.sampleLoss ε) y ∧
      iteratedDeriv 2 (obj.sampleLoss ε) y ≤ obj.L := by
  have hdf : Differentiable ℝ obj.f := obj.contDiff.differentiable (by norm_num)
  have hd1_eq : deriv (obj.sampleLoss ε) = fun t ↦ deriv obj.f t + ε := by
    ext t
    have hd : HasDerivAt (obj.f + fun z : ℝ ↦ ε * z) (deriv obj.f t + ε * 1) t :=
      (hdf t).hasDerivAt.add ((hasDerivAt_id' t).const_mul ε)
    have hfun : obj.sampleLoss ε = (obj.f + fun z : ℝ ↦ ε * z) := rfl
    rw [hfun, hd.deriv, mul_one]
  have hd2_eq : iteratedDeriv 2 (obj.sampleLoss ε) y = iteratedDeriv 2 obj.f y := by
    rw [congr_fun (iteratedDeriv_succ (n := 1) (f := obj.sampleLoss ε)) y, iteratedDeriv_one,
      hd1_eq]
    exact ((obj.hasDerivAt_deriv y).add_const ε).deriv
  exact ⟨congr_fun hd1_eq y, hd2_eq, hd2_eq ▸ obj.second_deriv_ge y,
    hd2_eq ▸ obj.second_deriv_le y⟩

/-- The translated origin $x^\star = 0$ is the strict unique global minimizer of $f$, with
quadratic growth $f(0) + \frac{\mu}{2} y^2 \le f(y)$ (`appendix/A_scope_and_inputs.tex`
Assumption `ass:scope`). -/
theorem strict_min_zero :
    (∀ y : ℝ, obj.f 0 + (obj.μ / 2) * y ^ 2 ≤ obj.f y) ∧
    (∀ y : ℝ, y ≠ 0 → obj.f 0 < obj.f y) := by
  have hquad : ∀ y : ℝ, obj.f 0 + (obj.μ / 2) * y ^ 2 ≤ obj.f y := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hg : ContDiffOn ℝ ((1 : ℕ) + 1) obj.f (uIcc 0 y) :=
      (obj.contDiff.of_le (by norm_num)).contDiffOn
    obtain ⟨x', _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hy.symm hg
    have hu : UniqueDiffOn ℝ (uIcc 0 y) := uniqueDiffOn_uIcc hy.symm
    have hpoly : taylorWithinEval obj.f 1 (uIcc 0 y) 0 y = obj.f 0 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      have hd0 : iteratedDerivWithin 0 obj.f (uIcc 0 y) 0 = obj.f 0 := by
        rw [iteratedDerivWithin_zero]
      have hd1 : iteratedDerivWithin 1 obj.f (uIcc 0 y) 0 = 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu
          ((obj.contDiff.of_le (by norm_num)).contDiffAt) left_mem_uIcc,
          iteratedDeriv_one, obj.deriv_zero]
      simp [hd0, hd1]
    rw [hpoly, sub_zero, show (1 + 1 : ℕ) = 2 from rfl] at hrem
    have hge : obj.μ * y ^ 2 ≤ iteratedDeriv 2 obj.f x' * y ^ 2 :=
      mul_le_mul_of_nonneg_right (obj.second_deriv_ge x') (sq_nonneg y)
    have h2 : (↑(2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [h2] at hrem
    linarith
  refine ⟨hquad, fun y hy ↦ ?_⟩
  have hpos : 0 < (obj.μ / 2) * y ^ 2 := mul_pos (half_pos obj.μ_pos) (sq_pos_of_ne_zero hy)
  linarith [hquad y]

/-- `HasDerivAt` for $q$. -/
theorem hasDerivAt_q (y : ℝ) :
    HasDerivAt obj.q (iteratedDeriv 2 obj.f y - obj.a) y :=
  (obj.hasDerivAt_deriv y).sub (by simpa using (hasDerivAt_id y).const_mul obj.a)

/-- Derivative formula $q'(y) = f''(y) - a$. -/
theorem deriv_q_eq : deriv obj.q = fun y ↦ iteratedDeriv 2 obj.f y - obj.a := by
  ext y
  exact (obj.hasDerivAt_q y).deriv

@[simp]
theorem deriv_q_zero : deriv obj.q 0 = 0 := by
  rw [obj.deriv_q_eq]
  dsimp only [a]
  exact sub_self _

/-- $q \in C^3(\mathbb{R})$. -/
theorem contDiff_q : ContDiff ℝ 3 obj.q := by
  have h3 : ContDiff ℝ 3 (deriv obj.f) := obj.contDiff_deriv.of_le (by norm_num)
  exact h3.sub (contDiff_const.mul contDiff_id)

/-- $L$-Lipschitz continuity of $f'$. -/
theorem abs_deriv_sub_le (y z : ℝ) :
    |deriv obj.f y - deriv obj.f z| ≤ obj.L * |y - z| := by
  have hdiff : Differentiable ℝ (deriv obj.f) :=
    obj.contDiff_deriv.differentiable (by norm_num)
  have hbound : ∀ t : ℝ, ‖deriv (deriv obj.f) t‖ ≤ obj.L := by
    intro t
    rw [← iteratedDeriv_one, ← congr_fun (iteratedDeriv_succ' (n := 1) (f := obj.f)) t,
      Real.norm_eq_abs]
    have hlow : -obj.L ≤ iteratedDeriv (1 + 1) obj.f t := by
      linarith [obj.second_deriv_ge t, obj.μ_pos, obj.L_pos]
    exact abs_le.mpr ⟨hlow, obj.second_deriv_le t⟩
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x) (fun t _ ↦ hbound t)
      convex_univ (mem_univ z) (mem_univ y)

/-- Linear growth bound $|f'(y)| \le L |y|$. -/
theorem abs_deriv_le (y : ℝ) : |deriv obj.f y| ≤ obj.L * |y| := by
  simpa only [obj.deriv_zero, sub_zero] using obj.abs_deriv_sub_le y 0

/-- Contraction of a single gradient step $y \mapsto y - \gamma f'(y)$ when $0 \le \gamma$ and
$\gamma L \le 1$. -/
theorem sub_step_contraction {γ : ℝ} (hγ0 : 0 ≤ γ) (hγL : γ * obj.L ≤ 1) (y z : ℝ) :
    |(y - γ * deriv obj.f y) - (z - γ * deriv obj.f z)| ≤ (1 - obj.μ * γ) * |y - z| := by
  let g : ℝ → ℝ := fun t ↦ t - γ * deriv obj.f t
  have hg_diff : Differentiable ℝ g :=
    differentiable_id.sub ((obj.contDiff_deriv.differentiable (by norm_num)).const_mul γ)
  have hg_bound : ∀ t : ℝ, ‖deriv g t‖ ≤ 1 - obj.μ * γ := by
    intro t
    have hd : HasDerivAt g (1 - γ * iteratedDeriv 2 obj.f t) t :=
      (hasDerivAt_id t).sub ((obj.hasDerivAt_deriv t).const_mul γ)
    rw [hd.deriv, Real.norm_eq_abs]
    have hlow : 0 ≤ 1 - γ * iteratedDeriv 2 obj.f t := by
      have : γ * iteratedDeriv 2 obj.f t ≤ γ * obj.L :=
        mul_le_mul_of_nonneg_left (obj.second_deriv_le t) hγ0
      linarith
    have hhigh : 1 - γ * iteratedDeriv 2 obj.f t ≤ 1 - obj.μ * γ := by
      have : obj.μ * γ ≤ γ * iteratedDeriv 2 obj.f t := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (obj.second_deriv_ge t) hγ0
      linarith
    exact abs_le.mpr ⟨by linarith, hhigh⟩
  simpa only [g, Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hg_diff x) (fun t _ ↦ hg_bound t)
      convex_univ (mem_univ z) (mem_univ y)

/-- Global contraction of the $H$-step server map $\Phi_\gamma(x) = x - \gamma H f'(x)$:
$|\Phi_\gamma(y) - \Phi_\gamma(z)| \le (1 - \mu H \gamma) |y - z|$ and
$(x - \gamma H f'(x))^2 \le (1 - \mu H \gamma) x^2$ when $0 \le \gamma$ and $\gamma H L \le 1$. -/
theorem sq_sub_step_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγL : γ * obj.L ≤ 1) (y : ℝ) :
    (y - γ * deriv obj.f y) ^ 2 ≤ (1 - obj.μ * γ) * y ^ 2 := by
  have h1 := obj.sub_step_contraction hγ0 hγL y 0
  simp only [obj.deriv_zero, mul_zero, sub_zero] at h1
  have h2 : (y - γ * deriv obj.f y) ^ 2 ≤ (1 - obj.μ * γ) ^ 2 * y ^ 2 := by
    calc (y - γ * deriv obj.f y) ^ 2
        = |y - γ * deriv obj.f y| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 - obj.μ * γ) * |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (1 - obj.μ * γ) ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
  have h0c : 0 ≤ 1 - obj.μ * γ := by
    have : obj.μ * γ ≤ γ * obj.L := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left obj.μ_le_L hγ0
    linarith
  have hc1 : 1 - obj.μ * γ ≤ 1 := by
    have : 0 ≤ obj.μ * γ := mul_nonneg obj.μ_pos.le hγ0
    linarith
  have hsq : (1 - obj.μ * γ) ^ 2 ≤ 1 - obj.μ * γ := by nlinarith
  exact h2.trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg y))

/-- Quadratic remainder bound $|q(y)| \le \frac{K_3}{2} y^2$ (Equation `eq:q-quadratic`). -/
theorem abs_q_le_quad (y : ℝ) : |obj.q y| ≤ (obj.K₃ / 2) * y ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hg : ContDiffOn ℝ ((1 : ℕ) + 1) obj.q (uIcc 0 y) :=
    (obj.contDiff_q.of_le (by norm_num)).contDiffOn
  obtain ⟨x', _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hy.symm hg
  have hu : UniqueDiffOn ℝ (uIcc 0 y) := uniqueDiffOn_uIcc hy.symm
  have hpoly : taylorWithinEval obj.q 1 (uIcc 0 y) 0 y = 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : iteratedDerivWithin 0 obj.q (uIcc 0 y) 0 = 0 := by
      rw [iteratedDerivWithin_zero, obj.q_zero]
    have hd1 : iteratedDerivWithin 1 obj.q (uIcc 0 y) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        ((obj.contDiff_q.of_le (by norm_num)).contDiffAt) left_mem_uIcc,
        iteratedDeriv_one, obj.deriv_q_zero]
    simp [hd0, hd1]
  have hd2 : iteratedDeriv 2 obj.q x' = iteratedDeriv 3 obj.f x' := by
    rw [congr_fun (iteratedDeriv_succ (n := 1) (f := obj.q)) x', iteratedDeriv_one, obj.deriv_q_eq]
    have hd : HasDerivAt (fun t ↦ iteratedDeriv 2 obj.f t - obj.a)
        (iteratedDeriv 3 obj.f x') x' := by
      have hdiff : DifferentiableAt ℝ (iteratedDeriv 2 obj.f) x' :=
        ((obj.contDiff.differentiable_iteratedDeriv 2 (by norm_num)).differentiableAt)
      rw [congr_fun (iteratedDeriv_succ (n := 2) (f := obj.f)) x']
      exact hdiff.hasDerivAt.sub_const obj.a
    exact hd.deriv
  rw [hpoly, sub_zero, sub_zero, hd2] at hrem
  rw [hrem, abs_div, abs_mul, abs_pow, sq_abs]
  norm_num only
  have hbound : |iteratedDeriv 3 obj.f x'| * y ^ 2 ≤ obj.K₃ * y ^ 2 :=
    mul_le_mul_of_nonneg_right (obj.third_deriv_abs_le x') (sq_nonneg y)
  linarith

/-- Cubic remainder bound $|q(y) - \frac{\tau}{2} y^2| \le \frac{K_4}{6} |y|^3$ used in Step 3 of
Lemma `lem:G5b`. -/
theorem abs_q_sub_quad_le (y : ℝ) :
    |obj.q y - (obj.τ / 2) * y ^ 2| ≤ (obj.K₄ / 6) * |y| ^ 3 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hg : ContDiffOn ℝ ((2 : ℕ) + 1) obj.q (uIcc 0 y) := obj.contDiff_q.contDiffOn
  obtain ⟨x', _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hy.symm hg
  have hu : UniqueDiffOn ℝ (uIcc 0 y) := uniqueDiffOn_uIcc hy.symm
  have hd2_eq : ∀ t : ℝ, iteratedDeriv 2 obj.q t = iteratedDeriv 3 obj.f t := by
    intro t
    rw [congr_fun (iteratedDeriv_succ (n := 1) (f := obj.q)) t, iteratedDeriv_one, obj.deriv_q_eq]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv 2 obj.f) t :=
      (obj.contDiff.differentiable_iteratedDeriv 2 (by norm_num)).differentiableAt
    rw [congr_fun (iteratedDeriv_succ (n := 2) (f := obj.f)) t]
    exact (hdiff.hasDerivAt.sub_const obj.a).deriv
  have hpoly : taylorWithinEval obj.q 2 (uIcc 0 y) 0 y = (obj.τ / 2) * y ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : iteratedDerivWithin 0 obj.q (uIcc 0 y) 0 = 0 := by
      rw [iteratedDerivWithin_zero, obj.q_zero]
    have hd1 : iteratedDerivWithin 1 obj.q (uIcc 0 y) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        ((obj.contDiff_q.of_le (by norm_num)).contDiffAt) left_mem_uIcc,
        iteratedDeriv_one, obj.deriv_q_zero]
    have hd2_0 : iteratedDerivWithin 2 obj.q (uIcc 0 y) 0 = obj.τ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        ((obj.contDiff_q.of_le (by norm_num)).contDiffAt) left_mem_uIcc,
        hd2_eq 0, ← obj.τ_def]
    simp only [hd0, hd1, hd2_0, sub_zero, smul_eq_mul]
    norm_num
    ring
  have hd3 : iteratedDeriv 3 obj.q x' = iteratedDeriv 4 obj.f x' := by
    rw [congr_fun (iteratedDeriv_succ (n := 2) (f := obj.q)) x',
      show iteratedDeriv 2 obj.q = iteratedDeriv 3 obj.f from funext hd2_eq,
      ← congr_fun (iteratedDeriv_succ (n := 3) (f := obj.f)) x']
  rw [hpoly, sub_zero, hd3] at hrem
  rw [hrem, abs_div, abs_mul, abs_pow, show (2 + 1 : ℕ) = 3 from rfl]
  have h6 : |(↑(3 : ℕ).factorial : ℝ)| = 6 := by norm_num
  rw [h6]
  have hbound : |iteratedDeriv 4 obj.f x'| * |y| ^ 3 ≤ obj.K₄ * |y| ^ 3 :=
    mul_le_mul_of_nonneg_right (obj.fourth_deriv_abs_le x') (by positivity)
  linarith

/-- Global linear bound $|q(y)| \le (L + a) |y|$. -/
theorem abs_q_le_lin (y : ℝ) : |obj.q y| ≤ (obj.L + obj.a) * |y| := by
  calc |obj.q y|
      = |deriv obj.f y - obj.a * y| := rfl
    _ ≤ |deriv obj.f y| + |obj.a * y| := abs_sub _ _
    _ ≤ obj.L * |y| + obj.a * |y| := by
        rw [abs_mul, abs_of_pos obj.a_pos]
        linarith [obj.abs_deriv_le y]
    _ = (obj.L + obj.a) * |y| := by ring

/-- Linear growth bound $|q'(y)| \le K_3 |y|$. -/
theorem abs_deriv_q_le (y : ℝ) : |deriv obj.q y| ≤ obj.K₃ * |y| := by
  rw [obj.deriv_q_eq]
  have hdiff : Differentiable ℝ (iteratedDeriv 2 obj.f) :=
    obj.contDiff.differentiable_iteratedDeriv 2 (by norm_num)
  have hbound : ∀ t : ℝ, ‖deriv (iteratedDeriv 2 obj.f) t‖ ≤ obj.K₃ := by
    intro t
    rw [← congr_fun (iteratedDeriv_succ (n := 2) (f := obj.f)) t, Real.norm_eq_abs]
    exact obj.third_deriv_abs_le t
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x) (fun t _ ↦ hbound t)
    convex_univ (mem_univ 0) (mem_univ y)
  simpa only [Real.norm_eq_abs, sub_zero, a] using hmv

/-- Uniform bound $|q'(y)| \le L + a$. -/
theorem abs_deriv_q_le_bound (y : ℝ) : |deriv obj.q y| ≤ obj.L + obj.a := by
  rw [obj.deriv_q_eq]
  calc |iteratedDeriv 2 obj.f y - obj.a|
      ≤ |iteratedDeriv 2 obj.f y| + |obj.a| := abs_sub _ _
    _ ≤ obj.L + obj.a := by
        rw [abs_of_pos (obj.μ_pos.trans_le (obj.second_deriv_ge y)), abs_of_pos obj.a_pos]
        linarith [obj.second_deriv_le y]

/-- $(L + a)$-Lipschitz continuity of $q$. -/
theorem abs_q_sub_le (y z : ℝ) : |obj.q y - obj.q z| ≤ (obj.L + obj.a) * |y - z| := by
  have hdiff : Differentiable ℝ obj.q := obj.contDiff_q.differentiable (by norm_num)
  have hbound : ∀ t : ℝ, ‖deriv obj.q t‖ ≤ obj.L + obj.a := by
    intro t
    rw [Real.norm_eq_abs]
    exact obj.abs_deriv_q_le_bound t
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x) (fun t _ ↦ hbound t)
      convex_univ (mem_univ z) (mem_univ y)

/-- Local Taylor remainder for $q$ around $x$:
$|q(x + \delta) - q(x) - q'(x)\delta| \le \frac{K_3}{2}\delta^2$ (Equation `eq:q-around-x`). -/
theorem abs_q_taylor_le (x δ : ℝ) :
    |obj.q (x + δ) - obj.q x - deriv obj.q x * δ| ≤ (obj.K₃ / 2) * δ ^ 2 := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  have hne : x ≠ x + δ := by intro h; exact hδ (by linarith)
  have hg : ContDiffOn ℝ ((1 : ℕ) + 1) obj.q (uIcc x (x + δ)) :=
    (obj.contDiff_q.of_le (by norm_num)).contDiffOn
  obtain ⟨x', _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hg
  have hu : UniqueDiffOn ℝ (uIcc x (x + δ)) := uniqueDiffOn_uIcc hne
  have hpoly : taylorWithinEval obj.q 1 (uIcc x (x + δ)) x (x + δ) =
      obj.q x + deriv obj.q x * δ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : iteratedDerivWithin 0 obj.q (uIcc x (x + δ)) x = obj.q x := by
      rw [iteratedDerivWithin_zero]
    have hd1 : iteratedDerivWithin 1 obj.q (uIcc x (x + δ)) x = deriv obj.q x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        ((obj.contDiff_q.of_le (by norm_num)).contDiffAt) left_mem_uIcc,
        iteratedDeriv_one]
    simp [hd0, hd1, add_sub_cancel_left]
    ring
  have hd2 : iteratedDeriv 2 obj.q x' = iteratedDeriv 3 obj.f x' := by
    rw [congr_fun (iteratedDeriv_succ (n := 1) (f := obj.q)) x', iteratedDeriv_one, obj.deriv_q_eq]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv 2 obj.f) x' :=
      obj.contDiff.differentiable_iteratedDeriv 2 (by norm_num) |>.differentiableAt
    rw [congr_fun (iteratedDeriv_succ (n := 2) (f := obj.f)) x']
    exact (hdiff.hasDerivAt.sub_const obj.a).deriv
  rw [hpoly, hd2, add_sub_cancel_left] at hrem
  rw [show obj.q (x + δ) - obj.q x - deriv obj.q x * δ =
      obj.q (x + δ) - (obj.q x + deriv obj.q x * δ) by ring,
    hrem, abs_div, abs_mul, abs_pow, sq_abs]
  norm_num only
  have hbound : |iteratedDeriv 3 obj.f x'| * δ ^ 2 ≤ obj.K₃ * δ ^ 2 :=
    mul_le_mul_of_nonneg_right (obj.third_deriv_abs_le x') (sq_nonneg δ)
  linarith

/-- General $C^5$ Taylor remainder bound on the gradient:
$|\rho_5(y)| \le \frac{K_5}{24} y^4$ (Equation `eq:grad-taylor`). -/
theorem abs_rho5_le (y : ℝ) : |obj.rho5 y| ≤ (obj.K₅ / 24) * y ^ 4 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [rho5, obj.deriv_zero]
  have hg : ContDiffOn ℝ ((3 : ℕ) + 1) (deriv obj.f) (uIcc 0 y) :=
    obj.contDiff_deriv.contDiffOn
  obtain ⟨x', _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hy.symm hg
  have hu : UniqueDiffOn ℝ (uIcc 0 y) := uniqueDiffOn_uIcc hy.symm
  have hk_deriv : ∀ k : ℕ, k ≤ 3 →
      iteratedDerivWithin k (deriv obj.f) (uIcc 0 y) 0 = iteratedDeriv (k + 1) obj.f 0 := by
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      ((obj.contDiff_deriv.of_le (by exact_mod_cast Nat.le_succ_of_le hk)).contDiffAt)
      left_mem_uIcc, ← congr_fun (iteratedDeriv_succ' (n := k) (f := obj.f)) 0]
  have hpoly : taylorWithinEval (deriv obj.f) 3 (uIcc 0 y) 0 y =
      obj.a * y + (obj.τ / 2) * y ^ 2 + (obj.κ / 6) * y ^ 3 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [hk_deriv 0 (by omega), hk_deriv 1 (by omega), hk_deriv 2 (by omega),
      hk_deriv 3 (by omega)]
    simp only [zero_add, Nat.reduceAdd, iteratedDeriv_one, obj.deriv_zero, sub_zero,
      smul_eq_mul, mul_zero]
    dsimp only [a, τ, κ]
    norm_num
    ring
  have hd4 : iteratedDeriv 4 (deriv obj.f) x' = iteratedDeriv 5 obj.f x' :=
    (congr_fun (iteratedDeriv_succ' (n := 4) (f := obj.f)) x').symm
  rw [hpoly, hd4, sub_zero] at hrem
  rw [show obj.rho5 y = deriv obj.f y - (obj.a * y + (obj.τ / 2) * y ^ 2 + (obj.κ / 6) * y ^ 3)
      by dsimp only [rho5]; ring,
    hrem, abs_div, abs_mul, abs_pow, show (3 + 1 : ℕ) = 4 from rfl]
  have h4 : |y| ^ 4 = y ^ 4 := Even.pow_abs (by decide : Even 4) y
  have h24 : |(↑(4 : ℕ).factorial : ℝ)| = 24 := by norm_num
  rw [h4, h24]
  have hbound : |iteratedDeriv 5 obj.f x'| * y ^ 4 ≤ obj.K₅ * y ^ 4 :=
    mul_le_mul_of_nonneg_right (obj.fifth_deriv_abs_le x') (by positivity)
  linarith

end SmoothObjective

end Objective

section ScalesAndCoefficients

/-- Small bivariate scale $s_{\gamma, N} := \frac{\gamma}{N} + \gamma^2$ (Equation `eq:scales`). -/
def smallScale (γ : ℝ) (N : ℕ) : ℝ := γ / N + γ ^ 2

theorem smallScale_def (γ : ℝ) (N : ℕ) : smallScale γ N = γ / N + γ ^ 2 := by rfl

/-- Remainder bivariate scale $r_{\gamma, N} := \frac{\gamma^2}{N} + \gamma^3$
satisfying $r_{\gamma, N} = \gamma s_{\gamma, N}$ (Equation `eq:scales`). -/
def remScale (γ : ℝ) (N : ℕ) : ℝ := γ ^ 2 / N + γ ^ 3

theorem remScale_def (γ : ℝ) (N : ℕ) : remScale γ N = γ ^ 2 / N + γ ^ 3 := by rfl

/-- Fourth-moment bivariate scale $v_{\gamma, N} := \frac{\gamma^2}{N^2} + \gamma^3$
(Equation `eq:scales`). -/
def fourthScale (γ : ℝ) (N : ℕ) : ℝ := γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3

theorem fourthScale_def (γ : ℝ) (N : ℕ) : fourthScale γ N = γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3 := by rfl

/-- Direct local-noise second-order bias coefficient
$B_{20}^{\mathrm{local}}(H) := -\frac{\tau \sigma^2}{4 a}(H - 1)$ (Equation `eq:Blocal-main`). -/
def B20Local (obj : SmoothObjective) (noise : BoundedNoiseLaw) (H : ℕ) : ℝ :=
  -(obj.τ * noise.σ ^ 2) / (4 * obj.a) * ((H : ℝ) - 1)

theorem B20Local_def (obj : SmoothObjective) (noise : BoundedNoiseLaw) (H : ℕ) :
    B20Local obj noise H = -(obj.τ * noise.σ ^ 2) / (4 * obj.a) * ((H : ℝ) - 1) := by
  rfl

/-- Persistent control second-moment bias coefficient
$B_{20}^{\mathrm{ctrl}}(H) := -\frac{\tau \sigma^2}{12 a}\frac{(H - 1)(2H - 1)}{H}$
(Equation `eq:Bctrl-main`). -/
def B20Ctrl (obj : SmoothObjective) (noise : BoundedNoiseLaw) (H : ℕ) : ℝ :=
  -(obj.τ * noise.σ ^ 2) / (12 * obj.a) * (((H : ℝ) - 1) * (2 * (H : ℝ) - 1) / (H : ℝ))

theorem B20Ctrl_def (obj : SmoothObjective) (noise : BoundedNoiseLaw) (H : ℕ) :
    B20Ctrl obj noise H =
      -(obj.τ * noise.σ ^ 2) / (12 * obj.a) * (((H : ℝ) - 1) * (2 * (H : ℝ) - 1) / (H : ℝ)) := by
  rfl

/-- Client-independent second-order stationary-bias coefficient
$B_{20}^{\mathrm{SCAF}}(H) := -\frac{\tau \sigma^2}{12 a}\frac{(H - 1)(5H - 1)}{H}$
(Equation `eq:B20-main`). -/
def B20SCAF (obj : SmoothObjective) (noise : BoundedNoiseLaw) (H : ℕ) : ℝ :=
  -(obj.τ * noise.σ ^ 2) / (12 * obj.a) * (((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / (H : ℝ))

theorem B20SCAF_def (obj : SmoothObjective) (noise : BoundedNoiseLaw) (H : ℕ) :
    B20SCAF obj noise H =
      -(obj.τ * noise.σ ^ 2) / (12 * obj.a) * (((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / (H : ℝ)) := by
  rfl

/-- Dimensionless local-computation factor $H \mapsto \frac{(H - 1)(5H - 1)}{H}$ in
$B_{20}^{\mathrm{SCAF}}(H)$. -/
def biasHeightFactor (H : ℕ) : ℝ :=
  ((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / (H : ℝ)

theorem biasHeightFactor_def (H : ℕ) :
    biasHeightFactor H = ((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / (H : ℝ) := by
  rfl

/-- Crossover client scale
$N_\times := \frac{3 H}{a (H - 1)(5H - 1)}\gamma^{-1}$ comparing the magnitudes of the
displayed $\gamma / N$ and $\gamma^2$ terms (`sections/04_main_result.tex`). -/
def crossoverScale (obj : SmoothObjective) (H : ℕ) (γ : ℝ) : ℝ :=
  3 * (H : ℝ) / (obj.a * ((H : ℝ) - 1) * (5 * (H : ℝ) - 1)) * γ⁻¹

theorem crossoverScale_def (obj : SmoothObjective) (H : ℕ) (γ : ℝ) :
    crossoverScale obj H γ =
      3 * (H : ℝ) / (obj.a * ((H : ℝ) - 1) * (5 * (H : ℝ) - 1)) * γ⁻¹ := by
  rfl

/-- Canonical source-wise decomposition
$B_{20}^{\mathrm{SCAF}}(H) = B_{20}^{\mathrm{local}}(H) + B_{20}^{\mathrm{ctrl}}(H)$
(Corollary `cor:decomp` / Equation `eq:Bsum-main`). -/
theorem B20SCAF_eq_add (obj : SmoothObjective) (noise : BoundedNoiseLaw) {H : ℕ} (hH : H ≠ 0) :
    B20SCAF obj noise H = B20Local obj noise H + B20Ctrl obj noise H := by
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH
  dsimp only [B20SCAF, B20Local, B20Ctrl]
  field_simp [hH0]
  ring

/-- Nonvanishing criterion for $B_{20}^{\mathrm{SCAF}}(H)$
(`appendix/I_uniformity_and_semantics.tex` Remark I.6): for $H \ge 1$,
$B_{20}^{\mathrm{SCAF}}(H) \ne 0$ iff $\tau \sigma^2 (H - 1) \ne 0$. -/
theorem B20SCAF_ne_zero_iff (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 1 ≤ H) :
    B20SCAF obj noise H ≠ 0 ↔ obj.τ * noise.σ ^ 2 * ((H : ℝ) - 1) ≠ 0 := by
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h5Hm1 : 5 * (H : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have ha0 : 12 * obj.a ≠ 0 := mul_ne_zero (by norm_num) obj.a_pos.ne'
  dsimp only [B20SCAF]
  constructor <;> intro h
  · intro hzero
    apply h
    have hrew :
        -(obj.τ * noise.σ ^ 2) / (12 * obj.a) * (((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / (H : ℝ)) =
          -(obj.τ * noise.σ ^ 2 * ((H : ℝ) - 1)) * (5 * (H : ℝ) - 1) /
            ((12 * obj.a) * (H : ℝ)) := by
      field_simp [hH0, ha0]
    rw [hrew, hzero]
    simp
  · intro hzero
    apply h
    have hrew :
        -(obj.τ * noise.σ ^ 2) / (12 * obj.a) * (((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / (H : ℝ)) =
          -(obj.τ * noise.σ ^ 2 * ((H : ℝ) - 1)) * (5 * (H : ℝ) - 1) /
            ((12 * obj.a) * (H : ℝ)) := by
      field_simp [hH0, ha0]
    rw [hrew, div_eq_zero_iff] at hzero
    rcases hzero with hnum | hden
    · rcases mul_eq_zero.mp hnum with hneg | h5
      · exact neg_eq_zero.mp hneg
      · exact absurd h5 h5Hm1
    · exact absurd hden (mul_ne_zero ha0 hH0)

/-- The local-computation factor $\frac{(H - 1)(5H - 1)}{H}$ is strictly increasing over
integers $H \ge 2$ (`sections/04_main_result.tex`). -/
theorem biasHeightFactor_strictMono {H₁ H₂ : ℕ} (h1 : 2 ≤ H₁) (h12 : H₁ < H₂) :
    biasHeightFactor H₁ < biasHeightFactor H₂ := by
  have hH1 : (0 : ℝ) < H₁ := Nat.cast_pos.mpr (by omega)
  have hH2 : (0 : ℝ) < H₂ := Nat.cast_pos.mpr (by omega)
  have hlt : (H₁ : ℝ) < H₂ := Nat.cast_lt.mpr h12
  have hge2 : (2 : ℝ) ≤ H₁ := by exact_mod_cast h1
  dsimp only [biasHeightFactor]
  rw [div_lt_div_iff₀ hH1 hH2]
  have hdiff : (0 : ℝ) < (H₂ : ℝ) - H₁ := sub_pos.mpr hlt
  have hfac : (0 : ℝ) < 5 * (H₁ : ℝ) * H₂ - 1 := by nlinarith
  have hprod : 0 < ((H₂ : ℝ) - H₁) * (5 * (H₁ : ℝ) * H₂ - 1) := mul_pos hdiff hfac
  linarith

/-- At $N = N_\times$, the displayed $\gamma / N$ and $\gamma^2$ bias layers have equal
magnitude (`sections/04_main_result.tex`). -/
theorem crossover_magnitude_eq (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) {γ : ℝ} (hγ : γ ≠ 0) :
    let N := crossoverScale obj H γ;
    -(obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / N) =
      B20SCAF obj noise H * γ ^ 2 := by
  intro N
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hHm1 : (H : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have h5Hm1 : 5 * (H : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have ha0 : obj.a ≠ 0 := obj.a_pos.ne'
  dsimp only [N, crossoverScale, B20SCAF]
  field_simp [hH0, hHm1, h5Hm1, ha0, hγ]
  ring

/-- Both displayed stationary-bias coefficients vanish for quadratic objectives ($f'''(0) = 0$)
or deterministic gradients ($\sigma = 0$). -/
theorem bias_coefficients_eq_zero_of_quadratic_or_deterministic (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (H : ℕ) (h : obj.τ = 0 ∨ noise.σ = 0) :
    -(obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) = 0 ∧ B20SCAF obj noise H = 0 := by
  rcases h with hτ | hσ
  · simp [B20SCAF, hτ]
  · simp [B20SCAF, hσ]

/-- Nonnegativity of `smallScale`. -/
theorem smallScale_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : 0 ≤ smallScale γ N := by
  dsimp only [smallScale]; positivity

/-- Nonnegativity of `remScale`. -/
theorem remScale_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : 0 ≤ remScale γ N := by
  dsimp only [remScale]; positivity

/-- Nonnegativity of `fourthScale`. -/
theorem fourthScale_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : 0 ≤ fourthScale γ N := by
  dsimp only [fourthScale]; positivity

/-- Identity $r_{\gamma, N} = \gamma s_{\gamma, N}$. -/
theorem remScale_eq_mul_smallScale (γ : ℝ) (N : ℕ) :
    remScale γ N = γ * smallScale γ N := by
  dsimp only [remScale, smallScale]; ring

/-- Lower bound $\gamma^2 \le s_{\gamma, N}$. -/
theorem gamma_sq_le_smallScale (γ : ℝ) (N : ℕ) (hγ : 0 ≤ γ) :
    γ ^ 2 ≤ smallScale γ N := by
  dsimp only [smallScale]
  have h1 : 0 ≤ γ / N := by positivity
  linarith

/-- Ordering $v_{\gamma, N} \le r_{\gamma, N}$ for $N \ge 1$. -/
theorem fourthScale_le_remScale (γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    fourthScale γ N ≤ remScale γ N := by
  dsimp only [fourthScale, remScale]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hdiv : γ ^ 2 / (N : ℝ) ^ 2 ≤ γ ^ 2 / N :=
    div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity) hle
  linarith

/-- Ordering $v_{\gamma, N} \le \gamma s_{\gamma, N}$ for $N \ge 1$. -/
theorem fourthScale_le_gamma_smallScale (γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    fourthScale γ N ≤ γ * smallScale γ N := by
  rw [← remScale_eq_mul_smallScale]; exact fourthScale_le_remScale γ hN

/-- Mixed scale inequality $\gamma^3 / \sqrt{N} \le \frac{1}{2}(\gamma^2 / N + \gamma^4)$. -/
theorem gamma_cubed_div_sqrt_le (γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    γ ^ 3 / Real.sqrt N ≤ (1 / 2 : ℝ) * (γ ^ 2 / N + γ ^ 4) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2ab : 2 * (γ / Real.sqrt N) * γ ^ 2 ≤ (γ / Real.sqrt N) ^ 2 + (γ ^ 2) ^ 2 :=
    two_mul_le_add_sq _ _
  rw [div_pow, Real.sq_sqrt hN0.le] at h2ab
  have hid1 : 2 * (γ / Real.sqrt N) * γ ^ 2 = 2 * (γ ^ 3 / Real.sqrt N) := by ring
  have hid2 : (γ ^ 2) ^ 2 = γ ^ 4 := by ring
  rw [hid1, hid2] at h2ab
  linarith

/-- Mixed scale inequality $\gamma^2 \sqrt{\gamma / N} \le \frac{1}{2}(\gamma^2 / N + \gamma^3)$
(`appendix/I_uniformity_and_semantics.tex`). -/
theorem gamma_five_halves_div_sqrt_le {γ : ℝ} (hγ : 0 ≤ γ) {N : ℕ} (hN : 1 ≤ N) :
    γ ^ 2 * Real.sqrt (γ / N) ≤ (1 / 2 : ℝ) * (γ ^ 2 / N + γ ^ 3) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2ab : 2 * (γ / Real.sqrt N) * (γ * Real.sqrt γ) ≤
      (γ / Real.sqrt N) ^ 2 + (γ * Real.sqrt γ) ^ 2 := two_mul_le_add_sq _ _
  have hsq1 : (γ / Real.sqrt N) ^ 2 = γ ^ 2 / N := by rw [div_pow, Real.sq_sqrt hN0.le]
  have hsq2 : (γ * Real.sqrt γ) ^ 2 = γ ^ 3 := by rw [mul_pow, Real.sq_sqrt hγ]; ring
  have hid : 2 * (γ / Real.sqrt N) * (γ * Real.sqrt γ) =
      2 * (γ ^ 2 * Real.sqrt (γ / N)) := by rw [Real.sqrt_div hγ]; ring
  linarith

/-- Mixed scale inequality $\gamma^2 \sqrt{s_{\gamma, N}} \le 2 r_{\gamma, N}$. -/
theorem gamma_sq_sqrt_smallScale_le {γ : ℝ} (hγ : 0 ≤ γ) {N : ℕ} (hN : 1 ≤ N) :
    γ ^ 2 * Real.sqrt (smallScale γ N) ≤ 2 * remScale γ N := by
  have hsqrt : Real.sqrt (smallScale γ N) ≤ Real.sqrt (γ / N) + γ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by positivity)]
    have hprod : 0 ≤ 2 * Real.sqrt (γ / N) * γ := by positivity
    dsimp only [smallScale]; linarith
  have h1 := gamma_five_halves_div_sqrt_le hγ hN
  calc γ ^ 2 * Real.sqrt (smallScale γ N)
      ≤ γ ^ 2 * (Real.sqrt (γ / N) + γ) := mul_le_mul_of_nonneg_left hsqrt (sq_nonneg γ)
    _ ≤ (1 / 2 : ℝ) * (γ ^ 2 / N + γ ^ 3) + γ ^ 3 := by linarith
    _ ≤ 2 * remScale γ N := by
        dsimp only [remScale]
        have hpos : 0 ≤ γ ^ 2 / N := by positivity
        have hγ3 : 0 ≤ γ ^ 3 := pow_nonneg hγ 3
        linarith

end ScalesAndCoefficients

end Papers.arxiv_2608_26765
