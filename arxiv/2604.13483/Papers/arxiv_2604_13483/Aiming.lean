/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Xun Qian,
   Peter Richtárik, "Broximal Alignment for Global Non-Convex Optimization", arXiv:2604.13483,
   https://arxiv.org/abs/2604.13483. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_13483/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Papers.arxiv_2604_13483.Basic
public import Papers.arxiv_2604_13483.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Aiming Condition, Broximal Alignment, and Connectedness Repairs

Formalizes the aiming condition of Liu, Zhu, and Belkin as analyzed in Section 5.5 and
Appendix C.6 (`arXiv:2604.13483`), proves that aiming implies Assumption 2 and the Euclidean
aligned inequality with respect to nearest-point projections, deduces membership in
$\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$ when the global minimizer is unique, and
establishes the repaired connectedness theorems for global minimizers under the aiming condition
(see `Papers.arxiv_2604_13483.AimingCounterexample` for the unbounded $\mathbb{R}^2$
counterexample).

## Main declarations

- `mem_nearestPts_iff_norm_sub_sq_le`: Euclidean squared-distance characterization of
  `VariationalAnalysis.nearestPts`.
- `IsAimingWith`, `IsAiming`, `isAimingWith_def`, `isAimingWith_iff`, `isAiming_def`,
  `isAiming_iff`, `IsAiming.nonempty_globalMinimizers`, `IsAiming.mem_globalMinimizers_iff`,
  `isAimingWith_norm_sq`, `isAiming_norm_sq`, `aiming_standing_nonvacuous`: aiming condition
  definitions, basic API, and standing-hypothesis non-vacuity witness on $x \mapsto \|x\|^2$.
- `aiming_part`: aiming implies `SatisfiesAs2 1 t` and the broximal projection inequality for
  every $t > 0$.
- `inBroximalAligned_of_isAiming_unique`: aiming with a unique global minimizer implies
  `InBroximalAligned 1 t` for every $t > 0$.
- `isConnected_globalMinimizers_of_isAiming_of_isBounded`,
  `isConnected_globalMinimizers_of_isAiming_of_isCompact`,
  `isConnected_globalMinimizers_of_isAiming_fin1`: repaired connectedness theorems for bounded
  (compact) minimizer sets in any dimension and unconditionally in dimension $d = 1$.

## Source correspondence

Read against `example_paper.tex` (`arXiv:2604.13483`):
- Section 5.5: `IsAimingWith`, `IsAiming`.
- Appendix C.6: `aiming_part`.
- Section 5.5 & Appendix C.6: `inBroximalAligned_of_isAiming_unique`.
- Appendix C.6: repaired theorems
  `isConnected_globalMinimizers_of_isAiming_of_isBounded`,
  `isConnected_globalMinimizers_of_isAiming_of_isCompact`, and
  `isConnected_globalMinimizers_of_isAiming_fin1`; see `AimingCounterexample.lean` for the
  refutation on $\mathbb{R}^2$.

## Formalization Notes

Proposition `\label{prop:aiming_connected}` in Appendix C.6 (`arXiv:2604.13483`) claims that
every differentiable function $f : \mathbb{R}^d \to \mathbb{R}$ satisfying the aiming condition
has a connected global minimizer set $\mathcal{X}_f$. That claim fails for $d \ge 2$ when
$\mathcal{X}_f$ is unbounded (formalized in `AimingCounterexample.lean`). Connectedness holds
when $\mathcal{X}_f$ is bounded (hence compact,
`isConnected_globalMinimizers_of_isAiming_of_isBounded`), and holds unconditionally in dimension
$d = 1$ (`isConnected_globalMinimizers_of_isAiming_fin1`).
-/

public section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2604_13483

section AimingCondition

/-- Characterization of `VariationalAnalysis.nearestPts` in a seminormed additive commutative
group via squared norms: $y \in \Pi(x, S)$ iff $y \in S$ and $\|x - y\|^2 \le \|x - z\|^2$ for
all $z \in S$. -/
theorem mem_nearestPts_iff_norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    {x y : E} :
    y ∈ VariationalAnalysis.nearestPts S x ↔ y ∈ S ∧ ∀ z ∈ S, ‖x - y‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  rw [VariationalAnalysis.mem_nearestPts_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  constructor
  · intro h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  · intro h
    nlinarith [norm_nonneg (x - y), norm_nonneg (x - z)]

variable {d : ℕ}

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ satisfies the aiming condition with parameter
$\theta > 0$ if $\inf f = f_\star = 0$ is attained and for every $x \in \mathbb{R}^d$ there
exists $\bar{x} \in \Pi(x, \mathcal{X}_f)$ such that
$\theta f(x) \le \langle \nabla f(x), x - \bar{x} \rangle$. -/
def IsAimingWith (θ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < θ ∧ (∃ xStar, f xStar = 0) ∧ (∀ x, 0 ≤ f x) ∧
    ∀ x, ∃ xBar ∈ VariationalAnalysis.nearestPts (globalMinimizers (fun z ↦ (f z : EReal))) x,
      θ * f x ≤ ⟪gradient f x, x - xBar⟫

/-- Definitional unfolding of `IsAimingWith`. -/
theorem isAimingWith_def (θ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAimingWith θ f =
      (0 < θ ∧ (∃ xStar, f xStar = 0) ∧ (∀ x, 0 ≤ f x) ∧
        ∀ x, ∃ xBar ∈
            VariationalAnalysis.nearestPts (globalMinimizers (fun z ↦ (f z : EReal))) x,
          θ * f x ≤ ⟪gradient f x, x - xBar⟫) := by rfl

/-- Equivalence characterization of `IsAimingWith`. -/
@[simp]
theorem isAimingWith_iff {θ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAimingWith θ f ↔
      0 < θ ∧ (∃ xStar, f xStar = 0) ∧ (∀ x, 0 ≤ f x) ∧
        ∀ x, ∃ xBar ∈
            VariationalAnalysis.nearestPts (globalMinimizers (fun z ↦ (f z : EReal))) x,
          θ * f x ≤ ⟪gradient f x, x - xBar⟫ := by rfl

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ satisfies the aiming condition if there exists
$\theta > 0$ such that `IsAimingWith θ f`. -/
def IsAiming (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ θ, IsAimingWith θ f

/-- Definitional unfolding of `IsAiming`. -/
theorem isAiming_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAiming f = ∃ θ, IsAimingWith θ f := by rfl

/-- Equivalence characterization of `IsAiming`. -/
@[simp]
theorem isAiming_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAiming f ↔ ∃ θ, IsAimingWith θ f := by rfl

/-- Under `IsAimingWith θ f`, membership in `globalMinimizers` is equivalent to `f x = 0`. -/
theorem IsAimingWith.mem_globalMinimizers_iff {θ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (haim : IsAimingWith θ f) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ globalMinimizers (fun z ↦ (f z : EReal)) ↔ f x = 0 := by
  obtain ⟨_, ⟨xStar, hxStar⟩, hnonneg, _⟩ := haim
  rw [mem_globalMinimizers_coe_iff]
  constructor
  · intro hmin
    exact le_antisymm (by simpa [hxStar] using hmin xStar) (hnonneg x)
  · intro hx y
    rw [hx]
    exact hnonneg y

/-- Under `IsAiming f`, membership in `globalMinimizers` is equivalent to `f x = 0`. -/
theorem IsAiming.mem_globalMinimizers_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (haim : IsAiming f) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ globalMinimizers (fun z ↦ (f z : EReal)) ↔ f x = 0 :=
  let ⟨_, hθ⟩ := haim
  hθ.mem_globalMinimizers_iff

/-- Under `IsAimingWith θ f`, the global minimizer set is nonempty. -/
theorem IsAimingWith.nonempty_globalMinimizers {θ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (haim : IsAimingWith θ f) :
    (globalMinimizers (fun z ↦ (f z : EReal))).Nonempty :=
  let ⟨xStar, hxStar⟩ := haim.2.1
  ⟨xStar, haim.mem_globalMinimizers_iff.mpr hxStar⟩

/-- Under `IsAiming f`, the global minimizer set is nonempty. -/
theorem IsAiming.nonempty_globalMinimizers {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (haim : IsAiming f) :
    (globalMinimizers (fun z ↦ (f z : EReal))).Nonempty :=
  let ⟨_, hθ⟩ := haim
  hθ.nonempty_globalMinimizers

/-- Under `IsAimingWith θ f`, every stationary point ($\nabla f(x) = 0$) is a global
minimizer. -/
theorem IsAimingWith.mem_globalMinimizers_of_gradient_eq_zero {θ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (haim : IsAimingWith θ f)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : gradient f x = 0) :
    x ∈ globalMinimizers (fun z ↦ (f z : EReal)) := by
  have haim' := haim
  obtain ⟨hθ, _, hnonneg, hpt⟩ := haim'
  obtain ⟨xBar, _, hineq⟩ := hpt x
  rw [hgrad, inner_zero_left] at hineq
  have hfx : f x = 0 := by nlinarith [hnonneg x]
  exact haim.mem_globalMinimizers_iff.mpr hfx

/-- Under `IsAiming f`, every stationary point ($\nabla f(x) = 0$) is a global minimizer. -/
theorem IsAiming.mem_globalMinimizers_of_gradient_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (haim : IsAiming f) {x : EuclideanSpace ℝ (Fin d)} (hgrad : gradient f x = 0) :
    x ∈ globalMinimizers (fun z ↦ (f z : EReal)) :=
  let ⟨_, hθ⟩ := haim
  hθ.mem_globalMinimizers_of_gradient_eq_zero hgrad

private lemma globalMinimizers_norm_sq :
    globalMinimizers (fun z : EuclideanSpace ℝ (Fin d) ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) = {0} := by
  ext z
  rw [mem_globalMinimizers_coe_iff (f := fun z ↦ ‖z‖ ^ 2), mem_singleton_iff]
  constructor
  · intro hz
    have h0 := hz 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg z]) (norm_nonneg z))
  · rintro rfl y
    simp

/-- Non-vacuity witness: $x \mapsto \|x\|^2$ on `EuclideanSpace ℝ (Fin d)` satisfies
`IsAimingWith 2`. -/
theorem isAimingWith_norm_sq :
    IsAimingWith (2 : ℝ) (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
  refine ⟨by norm_num, ⟨0, by simp⟩, fun x ↦ sq_nonneg ‖x‖, fun x ↦ ?_⟩
  have hgrad : gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) x = (2 : ℝ) • x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hgrad' :
        HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert h using 1
      ext y
      simp [InnerProductSpace.toDual_apply_apply]
    exact hgrad'.gradient
  refine ⟨0, ?_, ?_⟩
  · change (0 : EuclideanSpace ℝ (Fin d)) ∈
      VariationalAnalysis.nearestPts
        (globalMinimizers (fun z ↦ ((‖z‖ ^ 2 : ℝ) : EReal))) x
    rw [globalMinimizers_norm_sq, VariationalAnalysis.nearestPts_singleton]
    exact mem_singleton 0
  · rw [hgrad, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Non-vacuity witness: $x \mapsto \|x\|^2$ on `EuclideanSpace ℝ (Fin d)` satisfies
`IsAiming`. -/
theorem isAiming_norm_sq :
    IsAiming (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
  ⟨2, isAimingWith_norm_sq⟩

/-- Standing-hypothesis non-vacuity witness for `\label{prop:aiming_connected}` and
`\label{thm:aiming}`: $x \mapsto \|x\|^2$ on `EuclideanSpace ℝ (Fin d)` has a proper, lower
semicontinuous extended-real lift with nonempty connected global minimizer set, is everywhere
differentiable, and satisfies `IsAiming`. -/
theorem aiming_standing_nonvacuous :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      VariationalAnalysis.IsProperPotential (fun z ↦ (f z : EReal)) ∧
        LowerSemicontinuous (fun z ↦ (f z : EReal)) ∧
        (globalMinimizers (fun z ↦ (f z : EReal))).Nonempty ∧
        Differentiable ℝ f ∧
        IsAiming f ∧
        IsConnected (globalMinimizers (fun z ↦ (f z : EReal))) := by
  refine ⟨fun x ↦ ‖x‖ ^ 2, ?_, ?_, isAiming_norm_sq.nonempty_globalMinimizers,
    fun x ↦ (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt, isAiming_norm_sq, ?_⟩
  · exact VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  · exact (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous
  · rw [globalMinimizers_norm_sq]
    exact isConnected_singleton

end AimingCondition

section BroximalAlignmentFromAiming

variable {d : ℕ}

private lemma not_mem_globalMinimizers_of_mem_brox_not_mem_add
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x u : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx : x ∉ globalMinimizers f + xBall (1 : Matrix (Fin d) (Fin d) ℝ) 0 t)
    (hu : u ∈ brox (1 : Matrix (Fin d) (Fin d) ℝ) t f x) :
    u ∉ globalMinimizers f := by
  intro hu_min
  exact hx (mem_globalMinimizers_add_xBall_iff.mpr ⟨u, hu_min, (mem_brox_iff.mp hu).1⟩)

/-- Lemma: if $f : \mathbb{R}^d \to \mathbb{R}$ is
differentiable and satisfies `IsAiming`, then for every $t > 0$, `SatisfiesAs2 1 t` holds and
for every $x \in \mathrm{dom}(f) \setminus (\mathcal{X}_f + \mathcal{B}(0, t))$ and every
$u \in \mathrm{brox}^t_f(x)$, there exists $\bar{u} \in \Pi(u, \mathcal{X}_f)$ with
$\langle x - u, \bar{u} - u \rangle \le 0$. -/
theorem aiming_part {f : EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : Differentiable ℝ f)
    (haim : IsAiming f) {t : ℝ} (ht : 0 < t) :
    SatisfiesAs2 (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) ∧
      ∀ x ∈ effDom (fun z ↦ (f z : EReal)) \
        (globalMinimizers (fun z ↦ (f z : EReal)) +
          xBall (1 : Matrix (Fin d) (Fin d) ℝ) 0 t),
        ∀ u ∈ brox (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) x,
          ∃ uBar ∈ VariationalAnalysis.nearestPts
            (globalMinimizers (fun z ↦ (f z : EReal))) u,
            xInner (1 : Matrix (Fin d) (Fin d) ℝ) (x - u) (uBar - u) ≤ 0 := by
  obtain ⟨θ, haimθ⟩ := haim
  have has2 : SatisfiesAs2 (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) := by
    rw [satisfiesAs2_iff]
    intro x _ hbrox
    have hx_mem : x ∈ brox (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) x := by
      rw [hbrox]
      exact mem_singleton x
    have hcone := neg_gradient_mem_normalCone_of_mem_brox posDef_one hx_mem (hdiff x)
    have hlt : xNorm (1 : Matrix (Fin d) (Fin d) ℝ) (x - x) < t := by simpa using ht
    rw [normalCone_xBall_eq_of_lt posDef_one hlt, mem_singleton_iff, neg_eq_zero] at hcone
    exact haimθ.mem_globalMinimizers_of_gradient_eq_zero hcone
  refine ⟨has2, fun x hx u hu ↦ ?_⟩
  have hx_not : x ∉ globalMinimizers (fun z ↦ (f z : EReal)) +
      xBall (1 : Matrix (Fin d) (Fin d) ℝ) 0 t := hx.2
  have hu_not : u ∉ globalMinimizers (fun z ↦ (f z : EReal)) :=
    not_mem_globalMinimizers_of_mem_brox_not_mem_add hx_not hu
  have hcone := neg_gradient_mem_normalCone_of_mem_brox posDef_one hu (hdiff u)
  have hball : ‖x - u‖ ≤ t := by
    have hmem := (mem_brox_iff.mp hu).1
    rwa [mem_xBall_iff, xNorm_one, norm_sub_rev] at hmem
  rcases eq_or_lt_of_le hball with heq | hlt
  · have hnorm_cone := normalCone_xBall_one_eq_of_eq ht heq
    rw [hnorm_cone, mem_ofPred_eq] at hcone
    obtain ⟨c, hc_nonneg, hgrad_eq⟩ := hcone
    have hc_pos : 0 < c := by
      refine lt_of_le_of_ne hc_nonneg ?_
      intro hc0
      rw [← hc0, zero_smul, neg_eq_zero] at hgrad_eq
      exact hu_not (haimθ.mem_globalMinimizers_of_gradient_eq_zero hgrad_eq)
    have hgrad : gradient f u = c • (x - u) := by
      calc
        gradient f u = -(-gradient f u) := (neg_neg _).symm
        _ = -(c • (u - x)) := by rw [hgrad_eq]
        _ = c • (-(u - x)) := (smul_neg c (u - x)).symm
        _ = c • (x - u) := by rw [neg_sub]
    have haimθ' := haimθ
    obtain ⟨hθ', _, hnonneg, hpt⟩ := haimθ'
    obtain ⟨uBar, huBar_near, hineq⟩ := hpt u
    rw [hgrad, real_inner_smul_left] at hineq
    have hnonneg_inner : 0 ≤ ⟪x - u, u - uBar⟫ := by
      have hθf : 0 ≤ θ * f u := mul_nonneg hθ'.le (hnonneg u)
      nlinarith
    refine ⟨uBar, huBar_near, ?_⟩
    rw [xInner_one, ← neg_sub u uBar, inner_neg_right, neg_nonpos]
    exact hnonneg_inner
  · have hlt' : xNorm (1 : Matrix (Fin d) (Fin d) ℝ) (x - u) < t := by simpa using hlt
    rw [normalCone_xBall_eq_of_lt posDef_one hlt', mem_singleton_iff, neg_eq_zero] at hcone
    exact False.elim (hu_not (haimθ.mem_globalMinimizers_of_gradient_eq_zero hcone))

/-- Theorem: if $f : \mathbb{R}^d \to \mathbb{R}$ is differentiable,
satisfies the aiming condition, and has a unique global minimizer, then
$f \in \mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$ for every $t > 0$. -/
theorem inBroximalAligned_of_isAiming_unique {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : Differentiable ℝ f) (haim : IsAiming f)
    (huniq : (globalMinimizers (fun z ↦ (f z : EReal))).Subsingleton)
    {t : ℝ} (ht : 0 < t) :
    InBroximalAligned (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) := by
  have hprop : VariationalAnalysis.IsProperPotential (fun z ↦ (f z : EReal)) :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hlsc : LowerSemicontinuous (fun z ↦ (f z : EReal)) :=
    (continuous_coe_real_ereal.comp hdiff.continuous).lowerSemicontinuous
  obtain ⟨has2, halign⟩ := aiming_part hdiff haim ht
  obtain ⟨xStar, hxStar⟩ := haim.nonempty_globalMinimizers
  have has1 : SatisfiesAs1 (1 : Matrix (Fin d) (Fin d) ℝ) t (fun z ↦ (f z : EReal)) := by
    rw [satisfiesAs1_iff]
    refine ⟨xStar, satisfiesAs1At_iff.mpr ⟨hxStar, fun x hx u hu ↦ ?_⟩⟩
    obtain ⟨uBar, huBar_near, hineq⟩ := halign x hx u hu
    have huBar_mem : uBar ∈ globalMinimizers (fun z ↦ (f z : EReal)) :=
      VariationalAnalysis.nearestPts_subset _ _ huBar_near
    rwa [huniq huBar_mem hxStar] at hineq
  exact inBroximalAligned_iff.mpr ⟨hprop, hlsc, has1, has2⟩

end BroximalAlignmentFromAiming

section ConnectednessRepairs

variable {d : ℕ}

private lemma eq_right_of_collinear_nearest {p x₁ x₂ xBar : EuclideanSpace ℝ (Fin d)}
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hp : p = (1 - t₀) • x₁ + t₀ • x₂)
    (hdist : ‖x₁ - x₂‖ ≤ ‖x₁ - xBar‖) (hnear : ‖p - xBar‖ ≤ ‖p - x₂‖) :
    xBar = x₂ := by
  have hx₁p : x₁ - p = t₀ • (x₁ - x₂) := by
    rw [hp]
    module
  have hpx₂ : p - x₂ = (1 - t₀) • (x₁ - x₂) := by
    rw [hp]
    module
  have hnx₁p : ‖x₁ - p‖ = t₀ * ‖x₁ - x₂‖ := by
    rw [hx₁p, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀.1]
  have hnpx₂ : ‖p - x₂‖ = (1 - t₀) * ‖x₁ - x₂‖ := by
    rw [hpx₂, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht₀.2)]
  have hsum : ‖x₁ - p‖ + ‖p - x₂‖ = ‖x₁ - x₂‖ := by
    rw [hnx₁p, hnpx₂]
    ring
  have htri : ‖x₁ - xBar‖ ≤ ‖x₁ - p‖ + ‖p - xBar‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x₁ - p) (p - xBar)
  have hnorm_eq : ‖p - xBar‖ = ‖p - x₂‖ := by linarith
  have htri_eq : ‖x₁ - xBar‖ = ‖x₁ - p‖ + ‖p - xBar‖ := by linarith
  have hexp : ‖x₁ - xBar‖ ^ 2 = ‖x₁ - p‖ ^ 2 + 2 * ⟪x₁ - p, p - xBar⟫ + ‖p - xBar‖ ^ 2 := by
    rw [show x₁ - xBar = (x₁ - p) + (p - xBar) by abel, norm_add_sq_real]
  have hinner₁ : ⟪x₁ - p, p - xBar⟫ = ‖x₁ - p‖ * ‖p - xBar‖ := by
    have hsq : ‖x₁ - xBar‖ ^ 2 = (‖x₁ - p‖ + ‖p - xBar‖) ^ 2 := by rw [htri_eq]
    linarith
  let c : ℝ := t₀ / (1 - t₀)
  have hc_pos : 0 < c := div_pos ht₀.1 (sub_pos.mpr ht₀.2)
  have h1mt₀ : 1 - t₀ ≠ 0 := (sub_pos.mpr ht₀.2).ne'
  have hscale : x₁ - p = c • (p - x₂) := by
    rw [hx₁p, hpx₂, smul_smul]
    simp [c, div_mul_cancel₀ _ h1mt₀]
  have hnorm_scale : ‖x₁ - p‖ = c * ‖p - x₂‖ := by
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  rw [hnorm_scale] at hinner₁
  rw [hscale, real_inner_smul_left, mul_assoc] at hinner₁
  have hinner₂ : ⟪p - x₂, p - xBar⟫ = ‖p - x₂‖ ^ 2 := by
    have hcancel := mul_left_cancel₀ hc_pos.ne' hinner₁
    rw [hcancel, hnorm_eq, sq]
  have hdiff_sq : ‖xBar - x₂‖ ^ 2 = 0 := by
    calc
      ‖xBar - x₂‖ ^ 2 = ‖(p - x₂) - (p - xBar)‖ ^ 2 := by
        rw [show (p - x₂) - (p - xBar) = xBar - x₂ by abel]
      _ = ‖p - x₂‖ ^ 2 - 2 * ⟪p - x₂, p - xBar⟫ + ‖p - xBar‖ ^ 2 := norm_sub_sq_real _ _
      _ = 0 := by rw [hinner₂, hnorm_eq]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff_sq))

private lemma eq_left_of_collinear_nearest {p x₁ x₂ xBar : EuclideanSpace ℝ (Fin d)}
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hp : p = (1 - t₀) • x₁ + t₀ • x₂)
    (hdist : ‖x₁ - x₂‖ ≤ ‖xBar - x₂‖) (hnear : ‖p - xBar‖ ≤ ‖p - x₁‖) :
    xBar = x₁ := by
  have hp' : p = (1 - (1 - t₀)) • x₂ + (1 - t₀) • x₁ := by
    rw [hp]
    module
  have ht₀' : 1 - t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht₀.2, by linarith [ht₀.1]⟩
  have hdist' : ‖x₂ - x₁‖ ≤ ‖x₂ - xBar‖ := by
    rwa [norm_sub_rev x₂ x₁, norm_sub_rev x₂ xBar]
  exact eq_right_of_collinear_nearest ht₀' hp' hdist' hnear

private lemma exists_closest_pair_of_isCompact_disjoint
    {E : Type*} [NormedAddCommGroup E] {K₁ K₂ : Set E}
    (hK₁_comp : IsCompact K₁) (hK₂_comp : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty) (hK_disj : K₁ ∩ K₂ = ∅) :
    ∃ x₁ ∈ K₁, ∃ x₂ ∈ K₂, x₁ ≠ x₂ ∧ ∀ y₁ ∈ K₁, ∀ y₂ ∈ K₂, ‖x₁ - x₂‖ ≤ ‖y₁ - y₂‖ := by
  have hdist_cont : Continuous (fun q : E × E ↦ ‖q.1 - q.2‖) := by
    simpa only [Pi.sub_apply] using (continuous_fst.sub continuous_snd).norm
  obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hmin⟩ :=
    (hK₁_comp.prod hK₂_comp).exists_isMinOn (hK₁_ne.prod hK₂_ne) hdist_cont.continuousOn
  have hx₁₂_ne : x₁ ≠ x₂ := by
    intro h
    subst h
    have hx : x₁ ∈ K₁ ∩ K₂ := ⟨hx₁, hx₂⟩
    rw [hK_disj] at hx
    exact hx
  refine ⟨x₁, hx₁, x₂, hx₂, hx₁₂_ne, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  exact hmin (mk_mem_prod hy₁ hy₂)

/-- Repair 1 (bounded minimizer set): if $f : \mathbb{R}^d \to \mathbb{R}$ is differentiable,
satisfies the aiming condition, and has a bounded global minimizer set $\mathcal{X}_f$, then
$\mathcal{X}_f$ is connected. -/
theorem isConnected_globalMinimizers_of_isAiming_of_isBounded
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : Differentiable ℝ f) (haim : IsAiming f)
    (hbdd : Bornology.IsBounded (globalMinimizers (fun z ↦ (f z : EReal)))) :
    IsConnected (globalMinimizers (fun z ↦ (f z : EReal))) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := globalMinimizers (fun z ↦ (f z : EReal))
  have hS_ne : S.Nonempty := haim.nonempty_globalMinimizers
  have hS_eq : S = f ⁻¹' {0} := by
    ext z
    exact haim.mem_globalMinimizers_iff
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_singleton.preimage hdiff.continuous
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hbdd
  refine ⟨hS_ne, isPreconnected_iff_subset_of_disjoint_closed.mpr fun u v hu hv hsub hdisj ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨a, haS, ha_not⟩ := Set.not_subset.mp hnot.2
  obtain ⟨b, hbS, hb_not⟩ := Set.not_subset.mp hnot.1
  have ha_u : a ∈ u := (hsub haS).resolve_right ha_not
  have hb_v : b ∈ v := (hsub hbS).resolve_left hb_not
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := S ∩ u
  let K₂ : Set (EuclideanSpace ℝ (Fin d)) := S ∩ v
  have hK₁_ne : K₁.Nonempty := ⟨a, haS, ha_u⟩
  have hK₂_ne : K₂.Nonempty := ⟨b, hbS, hb_v⟩
  have hK₁_comp : IsCompact K₁ := hS_compact.inter_right hu
  have hK₂_comp : IsCompact K₂ := hS_compact.inter_right hv
  have hK_disj : K₁ ∩ K₂ = ∅ := by
    ext z
    simp only [K₁, K₂, mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hzS, hzu⟩, ⟨_, hzv⟩⟩
    have hz : z ∈ S ∩ (u ∩ v) := ⟨hzS, hzu, hzv⟩
    rw [hdisj] at hz
    exact hz
  obtain ⟨x₁, hx₁_K₁, x₂, hx₂_K₂, hx₁₂_ne, hdist_min⟩ :=
    exists_closest_pair_of_isCompact_disjoint hK₁_comp hK₂_comp hK₁_ne hK₂_ne hK_disj
  have hd_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₁₂_ne)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (1 - s) • x₁ + s • x₂
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (x₂ - x₁) s := by
    intro s
    have hγ_eq : γ = fun r : ℝ ↦ x₁ + r • (x₂ - x₁) := by
      funext r
      dsimp [γ]
      module
    rw [hγ_eq]
    simpa using ((hasDerivAt_id s).smul_const (x₂ - x₁)).const_add x₁
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt (f ∘ γ) ⟪gradient f (γ s), x₂ - x₁⟫ s := by
    intro s
    have hcomp := (hdiff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    rwa [← inner_gradient_left] at hcomp
  have hφ_eq : (f ∘ γ) 0 = (f ∘ γ) 1 := by
    have h0 : f x₁ = 0 := haim.mem_globalMinimizers_iff.mp hx₁_K₁.1
    have h1 : f x₂ = 0 := haim.mem_globalMinimizers_iff.mp hx₂_K₂.1
    simp [γ, h0, h1]
  obtain ⟨t₀, ht₀, hrolle⟩ :=
    exists_hasDerivAt_eq_zero zero_lt_one (hdiff.continuous.comp hγ_cont).continuousOn hφ_eq
      fun s _ ↦ hφ_deriv s
  let p : EuclideanSpace ℝ (Fin d) := γ t₀
  have haim' := haim
  obtain ⟨θ, hθ, _, hnonneg, hpt⟩ := haim'
  obtain ⟨xBar, hxBar_near, hxBar_ineq⟩ := hpt p
  have hxBar_S : xBar ∈ S := VariationalAnalysis.nearestPts_subset _ _ hxBar_near
  have hxBar_cases : xBar ∈ K₁ ∨ xBar ∈ K₂ := by
    rcases hsub hxBar_S with hu_mem | hv_mem
    · exact Or.inl ⟨hxBar_S, hu_mem⟩
    · exact Or.inr ⟨hxBar_S, hv_mem⟩
  have hnear_sq : ∀ z ∈ S, ‖p - xBar‖ ≤ ‖p - z‖ := by
    intro z hz
    have h := (VariationalAnalysis.mem_nearestPts_iff.mp hxBar_near).2 z hz
    simpa [dist_eq_norm] using h
  have hp_eq : p = (1 - t₀) • x₁ + t₀ • x₂ := rfl
  have hxBar_end : xBar = x₁ ∨ xBar = x₂ := by
    rcases hxBar_cases with hxBar₁ | hxBar₂
    · exact Or.inl (eq_left_of_collinear_nearest ht₀ hp_eq
        (hdist_min xBar hxBar₁ x₂ hx₂_K₂) (hnear_sq x₁ hx₁_K₁.1))
    · exact Or.inr (eq_right_of_collinear_nearest ht₀ hp_eq
        (hdist_min x₁ hx₁_K₁ xBar hxBar₂) (hnear_sq x₂ hx₂_K₂.1))
  have hgrad_inner : ⟪gradient f p, p - xBar⟫ = 0 := by
    rcases hxBar_end with hxBar_eq | hxBar_eq
    · rw [hxBar_eq]
      have hp_sub : p - x₁ = t₀ • (x₂ - x₁) := by
        dsimp [p, γ]
        module
      rw [hp_sub, real_inner_smul_right, hrolle, mul_zero]
    · rw [hxBar_eq]
      have hp_sub : p - x₂ = (-(1 - t₀)) • (x₂ - x₁) := by
        dsimp [p, γ]
        module
      rw [hp_sub, real_inner_smul_right, hrolle, mul_zero]
  have hfp_le : θ * f p ≤ 0 := by linarith [hxBar_ineq, hgrad_inner]
  have hfp : f p = 0 := le_antisymm (nonpos_of_mul_nonpos_right hfp_le hθ) (hnonneg p)
  have hpS : p ∈ S := haim.mem_globalMinimizers_iff.mpr hfp
  rcases hsub hpS with hpu | hpv
  · have hle : ‖x₁ - x₂‖ ≤ ‖p - x₂‖ := hdist_min p ⟨hpS, hpu⟩ x₂ hx₂_K₂
    have hpx₂ : ‖p - x₂‖ = (1 - t₀) * ‖x₁ - x₂‖ := by
      have hsub_eq : p - x₂ = (1 - t₀) • (x₁ - x₂) := by
        dsimp [p, γ]
        module
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht₀.2)]
    have hmul : (1 - t₀) * ‖x₁ - x₂‖ = ‖x₁ - x₂‖ - t₀ * ‖x₁ - x₂‖ := by ring
    have hcontra : t₀ * ‖x₁ - x₂‖ ≤ 0 := by linarith [hle, hpx₂, hmul]
    exact absurd (mul_pos ht₀.1 hd_pos) (not_lt.mpr hcontra)
  · have hle : ‖x₁ - x₂‖ ≤ ‖x₁ - p‖ := hdist_min x₁ hx₁_K₁ p ⟨hpS, hpv⟩
    have hx₁p : ‖x₁ - p‖ = t₀ * ‖x₁ - x₂‖ := by
      have hsub_eq : x₁ - p = t₀ • (x₁ - x₂) := by
        dsimp [p, γ]
        module
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀.1]
    have hmul : t₀ * ‖x₁ - x₂‖ = ‖x₁ - x₂‖ - (1 - t₀) * ‖x₁ - x₂‖ := by ring
    have hcontra : (1 - t₀) * ‖x₁ - x₂‖ ≤ 0 := by linarith [hle, hx₁p, hmul]
    exact absurd (mul_pos (sub_pos.mpr ht₀.2) hd_pos) (not_lt.mpr hcontra)

/-- Repair 1 (compact minimizer set): corollary of
`isConnected_globalMinimizers_of_isAiming_of_isBounded` when `globalMinimizers` is compact. -/
theorem isConnected_globalMinimizers_of_isAiming_of_isCompact
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hdiff : Differentiable ℝ f) (haim : IsAiming f)
    (hcomp : IsCompact (globalMinimizers (fun z ↦ (f z : EReal)))) :
    IsConnected (globalMinimizers (fun z ↦ (f z : EReal))) :=
  isConnected_globalMinimizers_of_isAiming_of_isBounded hdiff haim hcomp.isBounded

private noncomputable def pt1 (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ s)

private lemma pt1_coord (x : EuclideanSpace ℝ (Fin 1)) : pt1 (x 0) = x := by
  ext i
  fin_cases i
  rfl

private lemma pt1_eq_smul (s : ℝ) : pt1 s = s • pt1 1 := by
  ext i
  fin_cases i
  simp [pt1]

private lemma continuous_pt1 : Continuous pt1 := by
  have heq : pt1 = fun s : ℝ ↦ s • pt1 1 := funext pt1_eq_smul
  rw [heq]
  exact continuous_id.smul continuous_const

private lemma hasDerivAt_pt1 (s : ℝ) : HasDerivAt pt1 (pt1 1) s := by
  have heq : pt1 = fun r : ℝ ↦ r • pt1 1 := funext pt1_eq_smul
  rw [heq]
  simpa using (hasDerivAt_id s).smul_const (pt1 1)

/-- Repair 2 (unconditional connectedness in dimension $d = 1$): if
$f : \mathbb{R}^1 \to \mathbb{R}$ is differentiable and satisfies the aiming condition, then
$\mathcal{X}_f$ is connected without any boundedness hypothesis. -/
theorem isConnected_globalMinimizers_of_isAiming_fin1
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hdiff : Differentiable ℝ f) (haim : IsAiming f) :
    IsConnected (globalMinimizers (fun z ↦ (f z : EReal))) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := globalMinimizers (fun z ↦ (f z : EReal))
  let T : Set ℝ := {s : ℝ | pt1 s ∈ S}
  have hT_eq : T = (fun s ↦ f (pt1 s)) ⁻¹' {0} := by
    ext s
    exact haim.mem_globalMinimizers_iff
  have hT_closed : IsClosed T := by
    rw [hT_eq]
    exact isClosed_singleton.preimage (hdiff.continuous.comp continuous_pt1)
  have hT_ne : T.Nonempty := by
    obtain ⟨x, hx⟩ := haim.nonempty_globalMinimizers
    refine ⟨x 0, ?_⟩
    change pt1 (x 0) ∈ S
    rwa [pt1_coord x]
  have hT_ord : T.OrdConnected := by
    refine ⟨fun a ha b hb p hp ↦ ?_⟩
    by_contra hp_not
    have hap : a < p := lt_of_le_of_ne hp.1 fun h ↦ hp_not (h ▸ ha)
    have hpb : p < b := lt_of_le_of_ne hp.2 fun h ↦ hp_not (h.symm ▸ hb)
    let A : Set ℝ := T ∩ Set.Iic p
    let B : Set ℝ := T ∩ Set.Ici p
    have hA_closed : IsClosed A := hT_closed.inter isClosed_Iic
    have hB_closed : IsClosed B := hT_closed.inter isClosed_Ici
    have hA_ne : A.Nonempty := ⟨a, ha, hp.1⟩
    have hB_ne : B.Nonempty := ⟨b, hb, hp.2⟩
    have hA_bdd : BddAbove A := ⟨p, fun _ hx ↦ hx.2⟩
    have hB_bdd : BddBelow B := ⟨p, fun _ hx ↦ hx.2⟩
    let a' : ℝ := sSup A
    let b' : ℝ := sInf B
    have ha'_mem : a' ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
    have hb'_mem : b' ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have ha'_lt : a' < p := lt_of_le_of_ne ha'_mem.2 fun h ↦ hp_not (h ▸ ha'_mem.1)
    have hb'_gt : p < b' := lt_of_le_of_ne hb'_mem.2 fun h ↦ hp_not (h.symm ▸ hb'_mem.1)
    have hab' : a' < b' := ha'_lt.trans hb'_gt
    have hφ_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ f (pt1 r)) ⟪gradient f (pt1 s), pt1 1⟫ s := by
      intro s
      have hcomp := (hdiff (pt1 s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pt1 s)
      rwa [← inner_gradient_left] at hcomp
    have hφ_eq : f (pt1 a') = f (pt1 b') := by
      have ha'0 : f (pt1 a') = 0 := haim.mem_globalMinimizers_iff.mp ha'_mem.1
      have hb'0 : f (pt1 b') = 0 := haim.mem_globalMinimizers_iff.mp hb'_mem.1
      rw [ha'0, hb'0]
    obtain ⟨c, hc_Ioo, hc_deriv⟩ :=
      exists_hasDerivAt_eq_zero hab' (hdiff.continuous.comp continuous_pt1).continuousOn hφ_eq
        fun s _ ↦ hφ_deriv s
    have hgrad0 : gradient f (pt1 c) = 0 := by
      rw [← pt1_coord (gradient f (pt1 c)), pt1_eq_smul]
      have h1 : ⟪pt1 1, pt1 1⟫ = (1 : ℝ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
        simp [pt1]
      have hcomp : gradient f (pt1 c) 0 = 0 := by
        have h' : ⟪gradient f (pt1 c) 0 • pt1 1, pt1 1⟫ = 0 := by
          simpa [← pt1_eq_smul, pt1_coord] using hc_deriv
        rw [real_inner_smul_left, h1, mul_one] at h'
        exact h'
      simp [hcomp]
    have hcT : c ∈ T := haim.mem_globalMinimizers_of_gradient_eq_zero hgrad0
    rcases le_total c p with hcp | hpc
    · have hcA : c ≤ a' := le_csSup hA_bdd ⟨hcT, hcp⟩
      linarith [hc_Ioo.1]
    · have hb'c : b' ≤ c := csInf_le hB_bdd ⟨hcT, hpc⟩
      linarith [hc_Ioo.2]
  have hT_conn : IsConnected T := ⟨hT_ne, isPreconnected_iff_ordConnected.mpr hT_ord⟩
  have hS_img : S = pt1 '' T := by
    ext x
    constructor
    · intro hx
      exact ⟨x 0, by change pt1 (x 0) ∈ S; rwa [pt1_coord x], pt1_coord x⟩
    · rintro ⟨s, hs, rfl⟩
      exact hs
  change IsConnected S
  rw [hS_img]
  exact hT_conn.image pt1 continuous_pt1.continuousOn

end ConnectednessRepairs

end Papers.arxiv_2604_13483

