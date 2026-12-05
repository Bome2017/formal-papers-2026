module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "$p$-variational capacity
   of interior condensers and geometric reduction by a fixed phase", arXiv:2604.11448v1,
   https://arxiv.org/abs/2604.11448v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_11448/README.md.
-/

public import Papers.arxiv_2604_11448.Reduced1DProps

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Errata Counterexample for Unqualified Phase Reparametrization Invariance

Formalization of an explicit mathematical counterexample demonstrating that
`\label{lem:invariancia-reparametrizacion-fase}` (in
`20_reduccion_1d_capacidad.tex`) is false as stated without the
additional hypothesis that $\phi'(t) > 0$ almost everywhere on $(a, b)$:

- On $\Omega = B(0, 3) \subset \mathbb{R}^1$ with $p = 2$, $a = 0$, $b = 1$, and the Lipschitz
  admissible phase
  $\theta(x) = \frac{1}{2} + \max(0, 1 - |x_0 - 1|) - \max(0, 1 - |x_0 + 1|)$,
  we have $A_{2,\theta}(t) = 2$ for all $t \in (0, 1) \setminus \{1/2\}$, so
  $R_{2,\theta}(0, 1) = 1/2$ and $\mathrm{cap}_{2,\theta}(0, 1) = 2$.
- Taking a dense open union $U \subset \mathbb{R}$ around $\mathbb{Q}$ with $|U| \le 1/2$ and
  $\phi(t) = \int_0^t \mathbf{1}_U(s)\,\mathrm{d}s$, the reparametrization $\phi$ is
  $1$-Lipschitz and strictly increasing with $\phi(0) = 0$ and $\phi(1) \le 1/2$, satisfies
  $\phi'(t) = 1$ on $U$ and $\phi'(t) = 0$ a.e. on $U^c$, and maps $(0, 1) \setminus U$ to a
  set of measure zero.
- Consequently $R_{2,\phi \circ \theta}(\phi(0), \phi(1)) \le 1/4 < 1/2 = R_{2,\theta}(0, 1)$
  and $\mathrm{cap}_{2,\theta}(0, 1) = 2 < 4 \le \mathrm{cap}_{2,\phi \circ \theta}(\phi(0),
  \phi(1))$.

## Main declarations

- `counterexampleDomain`, `counterexamplePhase`, `counterexampleOpenSet`, `counterexampleReparam`
- `counterexample_isAdmissibleLevels`, `counterexample_energyWeight_eq`,
  `counterexample_reducedResistance_eq`, `counterexample_reducedCapacity_eq`
- `counterexample_reparam_lipschitzWith`, `counterexample_reparam_strictMono`,
  `counterexample_reparam_deriv_eq_one_on`, `counterexample_reparam_deriv_ae_eq_zero`,
  `counterexample_reparam_image_null`, `counterexample_reparam_reducedResistance_le`,
  `counterexample_reparam_reducedCapacity_ge`
- `counterexample_phase_reparametrization_without_pos_deriv`

## Source correspondence

- `20_reduccion_1d_capacidad.tex` (Section 3.5, Lemma 3.10, Equations (23)–(25)).

## Formalization notes

Documents and disproves the unqualified statement of Lemma 3.10 (missing $\phi'(t) > 0$ a.e.
on $(a, b)$).
-/

public section

namespace Papers.arxiv_2604_11448

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter TopologicalSpace TauCeti

section CounterexampleDomainAndPhase

/-- The bounded open interval $(-3, 3) \subset \mathbb{R}^1$ represented as a Euclidean ball. -/
@[expose] noncomputable def counterexampleDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.ball 0 3

theorem counterexampleDomain_def :
    counterexampleDomain = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 3 := rfl

theorem isOpen_counterexampleDomain : IsOpen counterexampleDomain :=
  Metric.isOpen_ball

theorem isBounded_counterexampleDomain : Bornology.IsBounded counterexampleDomain :=
  Metric.isBounded_ball

/-- The Lipschitz admissible phase
$\theta(x) = \frac{1}{2} + \max(0, 1 - |x_0 - 1|) - \max(0, 1 - |x_0 + 1|)$ on $\mathbb{R}^1$. -/
@[expose] noncomputable def counterexamplePhase (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 / 2 + max 0 (1 - |x 0 - 1|) - max 0 (1 - |x 0 + 1|)

theorem counterexamplePhase_def (x : EuclideanSpace ℝ (Fin 1)) :
    counterexamplePhase x = 1 / 2 + max 0 (1 - |x 0 - 1|) - max 0 (1 - |x 0 + 1|) := rfl

private noncomputable def pt1D (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) r

private theorem pt1D_apply (r : ℝ) : pt1D r 0 = r := by
  simp [pt1D]

private theorem pt1D_eq_self (x : EuclideanSpace ℝ (Fin 1)) : pt1D (x 0) = x := by
  ext i
  fin_cases i
  exact pt1D_apply (x 0)

private theorem pt1D_injective : Function.Injective pt1D := by
  intro r s h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simpa [pt1D_apply] using this

private theorem norm_euclideanSpace_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private theorem opNorm_proj_fin_one :
    ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul, Real.norm_eq_abs, norm_euclideanSpace_fin_one]
    rfl
  · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).le_opNorm (pt1D 1)
    have hpt_norm : ‖pt1D 1‖ = 1 := by
      rw [norm_euclideanSpace_fin_one, pt1D_apply, abs_one]
    have hval : ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (pt1D 1)‖ = 1 := by
      change |pt1D 1 0| = 1
      rw [pt1D_apply, abs_one]
    rw [hpt_norm, mul_one, hval] at h1
    exact h1

/-- `counterexamplePhase` is $2$-Lipschitz on $\mathbb{R}^1$. -/
theorem lipschitzWith_counterexamplePhase : LipschitzWith 2 counterexamplePhase := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hcoord : |x 0 - y 0| = dist x y := by
    rw [dist_eq_norm, norm_euclideanSpace_fin_one]
    rfl
  have hterm : ∀ c : ℝ, |max (0 : ℝ) (1 - |x 0 - c|) - max 0 (1 - |y 0 - c|)| ≤ dist x y := by
    intro c
    have hmax := abs_max_sub_max_le_max (0 : ℝ) (1 - |x 0 - c|) 0 (1 - |y 0 - c|)
    rw [sub_self, abs_zero] at hmax
    have h2 : |(1 - |x 0 - c|) - (1 - |y 0 - c|)| ≤ dist x y := by
      rw [show (1 - |x 0 - c|) - (1 - |y 0 - c|) = |y 0 - c| - |x 0 - c| by ring]
      calc
        abs (|y 0 - c| - |x 0 - c|) ≤ |(y 0 - c) - (x 0 - c)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |x 0 - y 0| := by rw [show (y 0 - c) - (x 0 - c) = -(x 0 - y 0) by ring, abs_neg]
        _ = dist x y := hcoord
    exact hmax.trans (max_le dist_nonneg h2)
  rw [Real.dist_eq, counterexamplePhase_def, counterexamplePhase_def]
  have hsub :
      (1 / 2 + max 0 (1 - |x 0 - 1|) - max 0 (1 - |x 0 + 1|)) -
        (1 / 2 + max 0 (1 - |y 0 - 1|) - max 0 (1 - |y 0 + 1|)) =
      (max 0 (1 - |x 0 - 1|) - max 0 (1 - |y 0 - 1|)) -
        (max 0 (1 - |x 0 + 1|) - max 0 (1 - |y 0 + 1|)) := by ring
  rw [hsub]
  calc
    |(max 0 (1 - |x 0 - 1|) - max 0 (1 - |y 0 - 1|)) -
        (max 0 (1 - |x 0 + 1|) - max 0 (1 - |y 0 + 1|))|
      ≤ |max 0 (1 - |x 0 - 1|) - max 0 (1 - |y 0 - 1|)| +
          |max 0 (1 - |x 0 + 1|) - max 0 (1 - |y 0 + 1|)| := abs_sub _ _
    _ ≤ dist x y + dist x y := add_le_add (hterm 1) (by simpa [sub_neg_eq_add] using hterm (-1))
    _ = ((2 : ℝ≥0) : ℝ) * dist x y := by norm_num; ring

/-- The pair $(0, 1)$ forms admissible levels for `counterexamplePhase` on
`counterexampleDomain`. -/
theorem counterexample_isAdmissibleLevels :
    IsAdmissibleLevels counterexampleDomain counterexamplePhase 0 1 := by
  refine ⟨zero_lt_one, ?_, ?_, ?_⟩
  · intro x hx
    have hcl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx.1
    have hnot : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
      simpa [counterexampleDomain_def, Metric.isOpen_ball.interior_eq] using hx.2
    have hdist : dist x (0 : EuclideanSpace ℝ (Fin 1)) = 3 :=
      le_antisymm (Metric.mem_closedBall.mp hcl) (not_lt.mp (by simpa [Metric.mem_ball] using hnot))
    rw [dist_zero_right, norm_euclideanSpace_fin_one] at hdist
    have hval : counterexamplePhase x = 1 / 2 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3) |>.mp hdist with hx3 | hx3 <;>
        simp [counterexamplePhase_def, hx3] <;> norm_num
    rw [hval]
    norm_num
  · refine ⟨pt1D (-1), ?_, ?_⟩
    · rw [counterexampleDomain_def, Metric.mem_ball, dist_zero_right, norm_euclideanSpace_fin_one,
        pt1D_apply]
      norm_num
    · simp only [counterexamplePhase_def, pt1D_apply]
      norm_num
  · refine ⟨pt1D 1, ?_, ?_⟩
    · rw [counterexampleDomain_def, Metric.mem_ball, dist_zero_right, norm_euclideanSpace_fin_one,
        pt1D_apply]
      norm_num
    · simp only [counterexamplePhase_def, pt1D_apply]
      norm_num

private theorem norm_gradient_counterexamplePhase_of_Ioo_neg2_neg1
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ Ioo (-2 : ℝ) (-1)) :
    ‖_root_.gradient counterexamplePhase x‖ = 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Ioo (-2 : ℝ) (-1)}
  have hS_open : IsOpen S := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hev : counterexamplePhase =ᶠ[𝓝 x] fun y => -3 / 2 - y 0 := by
    filter_upwards [hS_open.mem_nhds hx] with y hy
    have h1 : |y 0 - 1| = -(y 0 - 1) := abs_of_neg (by linarith [hy.2])
    have h2 : |y 0 + 1| = -(y 0 + 1) := abs_of_neg (by linarith [hy.2])
    rw [counterexamplePhase_def, h1, h2, max_eq_left (by linarith [hy.2]),
      max_eq_right (by linarith [hy.1])]
    ring
  have hf_lin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => -3 / 2 - y 0)
      (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)
    have hsub := (hasFDerivAt_const (-3 / 2 : ℝ) x).sub hp
    rw [zero_sub] at hsub
    exact hsub
  have hf : fderiv ℝ counterexamplePhase x = -EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
    (hf_lin.congr_of_eventuallyEq hev).fderiv
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hf, norm_neg, opNorm_proj_fin_one]

private theorem norm_gradient_counterexamplePhase_of_Ioo_neg1_one
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ Ioo (-1 : ℝ) 1) :
    ‖_root_.gradient counterexamplePhase x‖ = 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Ioo (-1 : ℝ) 1}
  have hS_open : IsOpen S := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hev : counterexamplePhase =ᶠ[𝓝 x] fun y => 1 / 2 + y 0 := by
    filter_upwards [hS_open.mem_nhds hx] with y hy
    have h1 : |y 0 - 1| = -(y 0 - 1) := abs_of_neg (by linarith [hy.2])
    have h2 : |y 0 + 1| = y 0 + 1 := abs_of_pos (by linarith [hy.1])
    rw [counterexamplePhase_def, h1, h2]
    by_cases hy0 : y 0 ≤ 0
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · push Not at hy0
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hf_lin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => 1 / 2 + y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)
    have hadd := (hasFDerivAt_const (1 / 2 : ℝ) x).add hp
    rw [zero_add] at hadd
    exact hadd
  have hf : fderiv ℝ counterexamplePhase x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
    (hf_lin.congr_of_eventuallyEq hev).fderiv
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hf, opNorm_proj_fin_one]

private theorem norm_gradient_counterexamplePhase_of_Ioo_one_two
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ Ioo (1 : ℝ) 2) :
    ‖_root_.gradient counterexamplePhase x‖ = 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Ioo (1 : ℝ) 2}
  have hS_open : IsOpen S := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hev : counterexamplePhase =ᶠ[𝓝 x] fun y => 5 / 2 - y 0 := by
    filter_upwards [hS_open.mem_nhds hx] with y hy
    have h1 : |y 0 - 1| = y 0 - 1 := abs_of_pos (by linarith [hy.1])
    have h2 : |y 0 + 1| = y 0 + 1 := abs_of_pos (by linarith [hy.1])
    rw [counterexamplePhase_def, h1, h2, max_eq_right (by linarith [hy.2]),
      max_eq_left (by linarith [hy.1])]
    ring
  have hf_lin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => 5 / 2 - y 0)
      (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)
    have hsub := (hasFDerivAt_const (5 / 2 : ℝ) x).sub hp
    rw [zero_sub] at hsub
    exact hsub
  have hf : fderiv ℝ counterexamplePhase x = -EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
    (hf_lin.congr_of_eventuallyEq hev).fderiv
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hf, norm_neg, opNorm_proj_fin_one]

private theorem counterexamplePhase_eval (r : ℝ) :
    counterexamplePhase (pt1D r) =
      if r ≤ -2 then 1 / 2
      else if r ≤ -1 then -3 / 2 - r
      else if r ≤ 1 then 1 / 2 + r
      else if r ≤ 2 then 5 / 2 - r
      else 1 / 2 := by
  simp only [counterexamplePhase_def, pt1D_apply]
  split_ifs with h1 h2 h3 h4
  · rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)]
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
    by_cases hr0 : r ≤ 0
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · push Not at hr0
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

private theorem levelFiber_counterexample_low {t : ℝ} (ht0 : 0 < t) (ht12 : t < 1 / 2) :
    levelFiber counterexampleDomain counterexamplePhase t =
      {pt1D (-3 / 2 - t), pt1D (t - 1 / 2)} := by
  ext x
  rw [mem_levelFiber_iff, counterexampleDomain_def, Metric.mem_ball, dist_zero_right,
    norm_euclideanSpace_fin_one, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx3, hθ⟩
    rw [← pt1D_eq_self x, counterexamplePhase_eval (x 0)] at hθ
    split_ifs at hθ with h1 h2 h3 h4
    · linarith
    · left
      rw [← pt1D_eq_self x]
      congr 1
      linarith
    · right
      rw [← pt1D_eq_self x]
      congr 1
      linarith
    · linarith
    · linarith
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rw [pt1D_apply, abs_lt]
        constructor <;> linarith
      · rw [counterexamplePhase_eval]
        split_ifs <;> linarith
    · refine ⟨?_, ?_⟩
      · rw [pt1D_apply, abs_lt]
        constructor <;> linarith
      · rw [counterexamplePhase_eval]
        split_ifs <;> linarith

private theorem levelFiber_counterexample_high {t : ℝ} (ht12 : 1 / 2 < t) (ht1 : t < 1) :
    levelFiber counterexampleDomain counterexamplePhase t =
      {pt1D (t - 1 / 2), pt1D (5 / 2 - t)} := by
  ext x
  rw [mem_levelFiber_iff, counterexampleDomain_def, Metric.mem_ball, dist_zero_right,
    norm_euclideanSpace_fin_one, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx3, hθ⟩
    rw [← pt1D_eq_self x, counterexamplePhase_eval (x 0)] at hθ
    split_ifs at hθ with h1 h2 h3 h4
    · linarith
    · linarith
    · left
      rw [← pt1D_eq_self x]
      congr 1
      linarith
    · right
      rw [← pt1D_eq_self x]
      congr 1
      linarith
    · linarith
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rw [pt1D_apply, abs_lt]
        constructor <;> linarith
      · rw [counterexamplePhase_eval]
        split_ifs <;> linarith
    · refine ⟨?_, ?_⟩
      · rw [pt1D_apply, abs_lt]
        constructor <;> linarith
      · rw [counterexamplePhase_eval]
        split_ifs <;> linarith

/-- For every $t \in (0, 1) \setminus \{1/2\}$, the level fiber $\Sigma_t \cap \Omega$ consists of
two regular points with $|\nabla\theta| = 1$, so $A_{2,\theta}(t) = 2$. -/
theorem counterexample_energyWeight_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht_ne : t ≠ 1 / 2) :
    energyWeight 2 counterexampleDomain counterexamplePhase t = 2 := by
  have helper : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1),
      x₁ ≠ x₂ →
      ‖_root_.gradient counterexamplePhase x₁‖ = 1 →
      ‖_root_.gradient counterexamplePhase x₂‖ = 1 →
      levelFiber counterexampleDomain counterexamplePhase t = {x₁, x₂} →
      energyWeight 2 counterexampleDomain counterexamplePhase t = 2 := by
    intro x₁ x₂ hne hg₁ hg₂ hfib
    rw [energyWeight_def, hfib]
    have hdim : (1 - 1 : ℕ) = 0 := rfl
    rw [hdim, Measure.euclideanHausdorffMeasure_zero]
    have hunion : ({x₁, x₂} : Set (EuclideanSpace ℝ (Fin 1))) = {x₁} ∪ {x₂} := rfl
    have hdisj : Disjoint ({x₁} : Set (EuclideanSpace ℝ (Fin 1))) {x₂} :=
      disjoint_singleton.mpr hne
    rw [hunion, lintegral_union (measurableSet_singleton x₂) hdisj,
      lintegral_singleton _ x₁, lintegral_singleton _ x₂,
      Measure.hausdorffMeasure_zero_singleton, Measure.hausdorffMeasure_zero_singleton]
    simp [hg₁, hg₂, one_add_one_eq_two]
  rcases lt_or_gt_of_ne ht_ne with ht_low | ht_high
  · refine helper (pt1D (-3 / 2 - t)) (pt1D (t - 1 / 2)) ?_ ?_ ?_
      (levelFiber_counterexample_low ht.1 ht_low)
    · intro h
      have := pt1D_injective h
      linarith [ht.1]
    · exact norm_gradient_counterexamplePhase_of_Ioo_neg2_neg1
        (by rw [pt1D_apply]; constructor <;> linarith [ht.1])
    · exact norm_gradient_counterexamplePhase_of_Ioo_neg1_one
        (by rw [pt1D_apply]; constructor <;> linarith [ht.1])
  · refine helper (pt1D (t - 1 / 2)) (pt1D (5 / 2 - t)) ?_ ?_ ?_
      (levelFiber_counterexample_high ht_high ht.2)
    · intro h
      have := pt1D_injective h
      linarith [ht.2]
    · exact norm_gradient_counterexamplePhase_of_Ioo_neg1_one
        (by rw [pt1D_apply]; constructor <;> linarith [ht.2])
    · exact norm_gradient_counterexamplePhase_of_Ioo_one_two
        (by rw [pt1D_apply]; constructor <;> linarith [ht.2])

/-- On $(0, 1)$, $A_{2,\theta}(t) = 2$ almost everywhere. -/
theorem counterexample_energyWeight_ae :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      energyWeight 2 counterexampleDomain counterexamplePhase t = 2 := by
  have hne : ∀ᵐ t : ℝ, t ≠ 1 / 2 := ae_iff.mpr (by simp)
  have hne_res : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ 1 / 2 :=
    ae_restrict_of_ae hne
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_res] with t ht ht_ne
  exact counterexample_energyWeight_eq ht ht_ne

/-- $R_{2,\theta}(0, 1) = 1/2$ for the counterexample domain and phase. -/
theorem counterexample_reducedResistance_eq :
    reducedResistance 2 counterexampleDomain counterexamplePhase 0 1 = ENNReal.ofReal (1 / 2) := by
  rw [reducedResistance_def]
  have hcongr :
      (∫⁻ t in Ioo (0 : ℝ) 1,
        (energyWeight 2 counterexampleDomain counterexamplePhase t) ^ (-(1 / ((2 : ℝ) - 1)))) =
      ∫⁻ _ in Ioo (0 : ℝ) 1, (2 : ℝ≥0∞)⁻¹ := by
    refine lintegral_congr_ae ?_
    filter_upwards [counterexample_energyWeight_ae] with t ht
    rw [ht, show -(1 / ((2 : ℝ) - 1)) = (-1 : ℝ) by norm_num, ENNReal.rpow_neg_one]
  rw [hcongr, setLIntegral_const, Real.volume_Ioo]
  simp only [sub_zero, ENNReal.ofReal_one, mul_one]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

/-- $\mathrm{cap}_{2,\theta}(0, 1) = 2$ for the counterexample domain and phase. -/
theorem counterexample_reducedCapacity_eq :
    reducedCapacity 2 counterexampleDomain counterexamplePhase 0 1 = 2 := by
  rw [reducedCapacity_eq_rpow_reducedResistance one_lt_two
    isOpen_counterexampleDomain.measurableSet counterexamplePhase zero_lt_one,
    counterexample_reducedResistance_eq, show (1 - (2 : ℝ)) = -1 by norm_num,
    ENNReal.rpow_neg_one, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos zero_lt_two, inv_inv, ENNReal.ofReal_ofNat]

end CounterexampleDomainAndPhase

section ThickCantorReparametrization

private noncomputable def ratEnum : ℕ → ℚ :=
  Classical.choose (exists_surjective_nat ℚ)

private theorem ratEnum_surjective : Function.Surjective ratEnum :=
  Classical.choose_spec (exists_surjective_nat ℚ)

/-- Dense open subset $U \subset \mathbb{R}$ around $\mathbb{Q}$ of Lebesgue measure at most $1/2$.
-/
noncomputable def counterexampleOpenSet : Set ℝ :=
  ⋃ k : ℕ, Ioo ((ratEnum k : ℝ) - (2⁻¹ : ℝ) ^ (k + 3))
    ((ratEnum k : ℝ) + (2⁻¹ : ℝ) ^ (k + 3))

theorem isOpen_counterexampleOpenSet : IsOpen counterexampleOpenSet :=
  isOpen_iUnion fun _ => isOpen_Ioo

private theorem rat_mem_counterexampleOpenSet (r : ℚ) : (r : ℝ) ∈ counterexampleOpenSet := by
  obtain ⟨k, hk⟩ := ratEnum_surjective r
  refine mem_iUnion.mpr ⟨k, ?_⟩
  rw [hk, mem_Ioo]
  have hpow : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 3) := by positivity
  constructor <;> linarith

private theorem volume_counterexampleOpenSet_le :
    volume counterexampleOpenSet ≤ ENNReal.ofReal (1 / 2) := by
  have htwo_inv : (ENNReal.ofReal (2⁻¹ : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  calc
    volume counterexampleOpenSet
      ≤ ∑' k : ℕ, volume (Ioo ((ratEnum k : ℝ) - (2⁻¹ : ℝ) ^ (k + 3))
          ((ratEnum k : ℝ) + (2⁻¹ : ℝ) ^ (k + 3))) := measure_iUnion_le _
    _ = ∑' k : ℕ, ((2⁻¹ : ℝ≥0∞) ^ 2 * (2⁻¹ : ℝ≥0∞) ^ k) := by
        refine tsum_congr fun k => ?_
        rw [Real.volume_Ioo]
        have hlen :
            ((ratEnum k : ℝ) + (2⁻¹ : ℝ) ^ (k + 3)) -
              ((ratEnum k : ℝ) - (2⁻¹ : ℝ) ^ (k + 3)) = (2⁻¹ : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ k := by
          ring
        rw [hlen, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow (by positivity), htwo_inv]
    _ = (2⁻¹ : ℝ≥0∞) ^ 2 * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
    _ = (2⁻¹ : ℝ≥0∞) ^ 2 * (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (1 / 2) := by
        have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
          rw [← ENNReal.ofReal_one, ← htwo_inv, ← ENNReal.ofReal_sub _ (by norm_num)]
          norm_num
        rw [h12, inv_inv, ← htwo_inv, ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_ofNat (2 : ℕ), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- Strictly increasing $1$-Lipschitz reparametrization $\phi(t) = \int_0^t \mathbf{1}_U(s)\,
\mathrm{d}s$. -/
@[expose] noncomputable def counterexampleReparam (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) s

theorem counterexampleReparam_def (t : ℝ) :
    counterexampleReparam t =
      ∫ s in (0 : ℝ)..t, counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) s := rfl

private theorem intervalIntegrable_ind (a b : ℝ) :
    IntervalIntegrable (counterexampleOpenSet.indicator (fun _ => (1 : ℝ))) volume a b := by
  have hm : AEStronglyMeasurable (counterexampleOpenSet.indicator (fun _ => (1 : ℝ)))
      (volume.restrict (uIoc a b)) :=
    (measurable_const.indicator isOpen_counterexampleOpenSet.measurableSet).aestronglyMeasurable
  rw [intervalIntegrable_iff]
  have hfin : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound hm 1 (Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ counterexampleOpenSet <;> simp [hs]

/-- `counterexampleReparam` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem counterexample_reparam_lipschitzWith : LipschitzWith 1 counterexampleReparam := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    counterexampleReparam_def, counterexampleReparam_def]
  have hsub :
      (∫ r in (0 : ℝ)..s, counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) r) -
        (∫ r in (0 : ℝ)..t, counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) r) =
      ∫ r in t..s, counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) r := by
    rw [sub_eq_neg_add, ← intervalIntegral.integral_symm,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ind t 0) (intervalIntegrable_ind 0 s)]
  rw [hsub, ← Real.norm_eq_abs]
  have hbd :
      ‖∫ r in t..s, counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) r‖ ≤ 1 * |s - t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s) (C := (1 : ℝ))
      fun r _ => by classical rw [Set.indicator_apply]; split_ifs <;> norm_num
  simpa [Real.norm_eq_abs] using hbd

/-- `counterexampleReparam` is strictly increasing on $\mathbb{R}$. -/
theorem counterexample_reparam_strictMono : StrictMono counterexampleReparam := by
  intro s t hst
  have hdiff : counterexampleReparam t - counterexampleReparam s =
      ∫ r in s..t, counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) r := by
    rw [counterexampleReparam_def, counterexampleReparam_def, sub_eq_neg_add,
      ← intervalIntegral.integral_symm,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ind s 0) (intervalIntegrable_ind 0 t)]
  obtain ⟨r₀, hrs, hrt⟩ := exists_rat_btwn hst
  have hr₀_U : (r₀ : ℝ) ∈ counterexampleOpenSet := rat_mem_counterexampleOpenSet r₀
  have hU_open : IsOpen (counterexampleOpenSet ∩ Ioo s t) :=
    isOpen_counterexampleOpenSet.inter isOpen_Ioo
  have hU_pos : 0 < volume (counterexampleOpenSet ∩ Ioo s t) :=
    hU_open.measure_pos volume ⟨(r₀ : ℝ), hr₀_U, hrs, hrt⟩
  have hU_ioc_pos : 0 < volume (Ioc s t ∩ counterexampleOpenSet) := by
    refine lt_of_lt_of_le hU_pos (measure_mono fun y hy => ?_)
    exact ⟨Ioo_subset_Ioc_self hy.2, hy.1⟩
  have hU_ioc_lt_top : volume (Ioc s t ∩ counterexampleOpenSet) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono inter_subset_left) ?_
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hint_pos :
      0 < ∫ r in s..t, counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) r := by
    rw [intervalIntegral.integral_of_le hst.le,
      setIntegral_indicator isOpen_counterexampleOpenSet.measurableSet,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact ENNReal.toReal_pos hU_ioc_pos.ne' hU_ioc_lt_top.ne
  linarith

theorem counterexample_reparam_zero : counterexampleReparam 0 = 0 := by
  simp [counterexampleReparam_def]

theorem counterexample_reparam_one_le : counterexampleReparam 1 ≤ 1 / 2 := by
  rw [counterexampleReparam_def, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator isOpen_counterexampleOpenSet.measurableSet,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hle : volume (Ioc (0 : ℝ) 1 ∩ counterexampleOpenSet) ≤ ENNReal.ofReal (1 / 2) :=
    (measure_mono inter_subset_right).trans volume_counterexampleOpenSet_le
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- At every $t \in U$, `counterexampleReparam` has derivative $1$. -/
theorem counterexample_reparam_hasDerivAt_one {t : ℝ} (ht : t ∈ counterexampleOpenSet) :
    HasDerivAt counterexampleReparam 1 t := by
  have hev : counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [isOpen_counterexampleOpenSet.mem_nhds ht] with s hs
    simp [hs]
  have hf := intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_ind 0 t)
    ((measurable_const.indicator
      isOpen_counterexampleOpenSet.measurableSet).stronglyMeasurable.stronglyMeasurableAtFilter)
    (continuousAt_const.congr hev.symm)
  simp only [indicator_of_mem ht] at hf
  have hfn :
      (fun u => ∫ x in (0 : ℝ)..u, counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) x) =
        counterexampleReparam :=
    funext fun u => (counterexampleReparam_def u).symm
  rwa [hfn] at hf

theorem counterexample_reparam_deriv_eq_one_on {t : ℝ} (ht : t ∈ counterexampleOpenSet) :
    deriv counterexampleReparam t = 1 :=
  (counterexample_reparam_hasDerivAt_one ht).deriv

private theorem counterexample_reparam_ae_hasDerivAt :
    ∀ᵐ t : ℝ,
      HasDerivAt counterexampleReparam
        (counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) t) t := by
  have hloc :
      LocallyIntegrable (counterexampleOpenSet.indicator (fun _ => (1 : ℝ))) volume := by
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    have hfin : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine Integrable.of_bound
      ((measurable_const.indicator
        isOpen_counterexampleOpenSet.measurableSet).aestronglyMeasurable)
      1 (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ counterexampleOpenSet <;> simp [hs]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
  exact ht 0

/-- On $U^c$, `counterexampleReparam` has derivative $0$ almost everywhere. -/
theorem counterexample_reparam_deriv_ae_eq_zero :
    ∀ᵐ t ∂volume.restrict counterexampleOpenSetᶜ, deriv counterexampleReparam t = 0 := by
  rw [ae_restrict_iff' isOpen_counterexampleOpenSet.measurableSet.compl]
  filter_upwards [counterexample_reparam_ae_hasDerivAt] with t ht ht_compl
  have hnot : t ∉ counterexampleOpenSet := ht_compl
  have ht0 : counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) t = 0 :=
    indicator_of_notMem hnot _
  rw [ht0] at ht
  exact ht.deriv

/-- The image of $(0, 1) \setminus U$ under `counterexampleReparam` has Lebesgue measure zero. -/
theorem counterexample_reparam_image_null :
    volume (counterexampleReparam '' (Ioo 0 1 \ counterexampleOpenSet)) = 0 := by
  let N : Set ℝ := toMeasurable volume
    {t : ℝ |
      ¬ HasDerivAt counterexampleReparam (counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) t) t}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
  have hN_vol : volume N = 0 := by
    rw [measure_toMeasurable]
    simpa [ae_iff] using counterexample_reparam_ae_hasDerivAt
  have hφN_vol : volume (counterexampleReparam '' N) = 0 := by
    rw [← MeasureTheory.hausdorffMeasure_real]
    refine nonpos_iff_eq_zero.mp
      ((counterexample_reparam_lipschitzWith.hausdorffMeasure_image_le zero_le_one N).trans ?_)
    simp [MeasureTheory.hausdorffMeasure_real, hN_vol]
  let E : Set ℝ := (Ioo 0 1 \ counterexampleOpenSet) \ N
  have hE_meas : MeasurableSet E :=
    (measurableSet_Ioo.diff isOpen_counterexampleOpenSet.measurableSet).diff hN_meas
  have hE_deriv : ∀ t ∈ E, HasDerivWithinAt counterexampleReparam 0 E t := by
    intro t ht
    have hnot_U : t ∉ counterexampleOpenSet := ht.1.2
    have hnot_N : t ∉ N := ht.2
    have hda :
        HasDerivAt counterexampleReparam
          (counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) t) t := by
      by_contra hbad
      exact hnot_N (subset_toMeasurable volume _ hbad)
    have h0 : counterexampleOpenSet.indicator (fun _ => (1 : ℝ)) t = 0 := by simp [hnot_U]
    rw [h0] at hda
    exact hda.hasDerivWithinAt
  have hφE_vol : volume (counterexampleReparam '' E) = 0 := by
    have h1 := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      hE_meas hE_deriv (counterexample_reparam_strictMono.monotone.monotoneOn E) (fun _ => 1)
    simpa using h1
  have hsub : counterexampleReparam '' (Ioo 0 1 \ counterexampleOpenSet) ⊆
      counterexampleReparam '' E ∪ counterexampleReparam '' N := by
    rintro y ⟨t, ht, rfl⟩
    by_cases htN : t ∈ N
    · exact Or.inr ⟨t, htN, rfl⟩
    · exact Or.inl ⟨t, ⟨ht, htN⟩, rfl⟩
  exact measure_mono_null hsub (measure_union_null hφE_vol hφN_vol)

/-- $R_{2, \phi \circ \theta}(\phi(0), \phi(1)) \le 1/4 < 1/2 = R_{2,\theta}(0, 1)$. -/
theorem counterexample_reparam_reducedResistance_le :
    reducedResistance 2 counterexampleDomain (counterexampleReparam ∘ counterexamplePhase)
      (counterexampleReparam 0) (counterexampleReparam 1) ≤ ENNReal.ofReal (1 / 4) := by
  let S : Set ℝ := counterexampleOpenSet ∩ (Ioo (0 : ℝ) 1 \ {1 / 2})
  have hS_meas : MeasurableSet S :=
    isOpen_counterexampleOpenSet.measurableSet.inter
      (measurableSet_Ioo.diff (measurableSet_singleton (1 / 2 : ℝ)))
  have hφ_image :
      counterexampleReparam '' Ioo 0 1 =
        Ioo (counterexampleReparam 0) (counterexampleReparam 1) := by
    ext y
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨counterexample_reparam_strictMono ht0, counterexample_reparam_strictMono ht1⟩
    · rintro ⟨hy0, hy1⟩
      obtain ⟨t, ht_mem, rfl⟩ := intermediate_value_Ioo zero_le_one
        counterexample_reparam_lipschitzWith.continuous.continuousOn ⟨hy0, hy1⟩
      exact ⟨t, ht_mem, rfl⟩
  have hφS_ae :
      counterexampleReparam '' S =ᵐ[volume]
        Ioo (counterexampleReparam 0) (counterexampleReparam 1) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := volume))
      rcases hy with ⟨⟨t, hts, rfl⟩, hnot⟩
      exact False.elim (hnot ⟨counterexample_reparam_strictMono hts.2.1.1,
        counterexample_reparam_strictMono hts.2.1.2⟩)
    · have hsub : Ioo (counterexampleReparam 0) (counterexampleReparam 1) \
          counterexampleReparam '' S ⊆
          counterexampleReparam '' (Ioo 0 1 \ counterexampleOpenSet) ∪
            {counterexampleReparam (1 / 2)} := by
        rintro y ⟨hy_ioo, hnot⟩
        obtain ⟨t, ht_ioo, rfl⟩ := hφ_image ▸ hy_ioo
        by_cases htU : t ∈ counterexampleOpenSet
        · by_cases ht12 : t = 1 / 2
          · exact Or.inr (by simp [ht12])
          · exact False.elim (hnot ⟨t, ⟨htU, ht_ioo, ht12⟩, rfl⟩)
        · exact Or.inl ⟨t, ⟨ht_ioo, htU⟩, rfl⟩
      exact measure_mono_null hsub
        (measure_union_null counterexample_reparam_image_null Real.volume_singleton)
  have hderiv_S : ∀ t ∈ S, HasDerivWithinAt counterexampleReparam 1 S t :=
    fun t ht => (counterexample_reparam_hasDerivAt_one ht.1).hasDerivWithinAt
  have hweight_S : ∀ t ∈ S,
      energyWeight 2 counterexampleDomain (counterexampleReparam ∘ counterexamplePhase)
        (counterexampleReparam t) = 2 := by
    intro t ht
    have hθ_meas : Measurable counterexamplePhase :=
      lipschitzWith_counterexamplePhase.continuous.measurable
    have hdφ : DifferentiableAt ℝ counterexampleReparam t :=
      (counterexample_reparam_hasDerivAt_one ht.1).differentiableAt
    have hderiv1 : deriv counterexampleReparam t = 1 :=
      counterexample_reparam_deriv_eq_one_on ht.1
    rw [energyWeight_comp_strictMono one_lt_two isOpen_counterexampleDomain.measurableSet
      hθ_meas counterexample_reparam_strictMono counterexample_reparam_lipschitzWith.continuous
      hdφ (by rw [hderiv1]; exact zero_lt_one),
      hderiv1, counterexample_energyWeight_eq ht.2.1 ht.2.2]
    simp
  rw [reducedResistance_def, ← setLIntegral_congr hφS_ae,
    MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hS_meas hderiv_S
      (counterexample_reparam_strictMono.monotone.monotoneOn S)]
  have hcongr :
      (∫⁻ t in S, ENNReal.ofReal 1 *
        (energyWeight 2 counterexampleDomain (counterexampleReparam ∘ counterexamplePhase)
          (counterexampleReparam t)) ^ (-(1 / ((2 : ℝ) - 1)))) =
      ∫⁻ _ in S, (2 : ℝ≥0∞)⁻¹ := by
    refine setLIntegral_congr_fun hS_meas fun t ht => ?_
    rw [hweight_S t ht, ENNReal.ofReal_one, one_mul,
      show -(1 / ((2 : ℝ) - 1)) = (-1 : ℝ) by norm_num, ENNReal.rpow_neg_one]
  rw [hcongr, setLIntegral_const]
  calc
    (2 : ℝ≥0∞)⁻¹ * volume S
      ≤ (2 : ℝ≥0∞)⁻¹ * volume counterexampleOpenSet :=
          mul_le_mul_right (measure_mono inter_subset_left) _
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 / 2) :=
          mul_le_mul_right volume_counterexampleOpenSet_le _
    _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_ofNat (2 : ℕ), ← ENNReal.ofReal_inv_of_pos zero_lt_two,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num

/-- $\mathrm{cap}_{2,\phi \circ \theta}(\phi(0), \phi(1)) \ge 4 > 2 =
\mathrm{cap}_{2,\theta}(0, 1)$. -/
theorem counterexample_reparam_reducedCapacity_ge :
    (4 : ℝ≥0∞) ≤
      reducedCapacity 2 counterexampleDomain (counterexampleReparam ∘ counterexamplePhase)
        (counterexampleReparam 0) (counterexampleReparam 1) := by
  have hlt : counterexampleReparam 0 < counterexampleReparam 1 :=
    counterexample_reparam_strictMono zero_lt_one
  rw [reducedCapacity_eq_rpow_reducedResistance one_lt_two
    isOpen_counterexampleDomain.measurableSet (counterexampleReparam ∘ counterexamplePhase) hlt]
  have hle :
      (ENNReal.ofReal (1 / 4)) ^ (1 - (2 : ℝ)) ≤
        (reducedResistance 2 counterexampleDomain (counterexampleReparam ∘ counterexamplePhase)
          (counterexampleReparam 0) (counterexampleReparam 1)) ^ (1 - (2 : ℝ)) :=
    ENNReal.rpow_le_rpow_of_nonpos counterexample_reparam_reducedResistance_le (by norm_num)
  have hfour : (ENNReal.ofReal (1 / 4)) ^ (1 - (2 : ℝ)) = 4 := by
    rw [show (1 - (2 : ℝ)) = -1 by norm_num, ENNReal.rpow_neg_one,
      show (1 / 4 : ℝ) = 4⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv,
      ENNReal.ofReal_ofNat]
  exact hfour ▸ hle

/-- **Counterexample to unguarded phase-reparametrization invariance**
(`\label{lem:invariancia-reparametrizacion-fase}`): there exist an open bounded domain
$\Omega \subset \mathbb{R}^1$, a Lipschitz phase $\theta$ with admissible levels $(0, 1)$, and a
strictly increasing $1$-Lipschitz reparametrization $\phi : \mathbb{R} \to \mathbb{R}$ (which
violates $\phi' > 0$ a.e. on $(0, 1)$) such that both the reduced resistance and reduced capacity
strictly fail to be invariant under $\theta \mapsto \phi \circ \theta$. -/
theorem counterexample_phase_reparametrization_without_pos_deriv :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (θ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (φ : ℝ → ℝ) (Kθ Kφ : ℝ≥0),
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      LipschitzWith Kθ θ ∧ LipschitzWith Kφ φ ∧ StrictMono φ ∧
      IsAdmissibleLevels Ω θ 0 1 ∧
      IsAdmissibleLevels Ω (φ ∘ θ) (φ 0) (φ 1) ∧
      reducedResistance 2 Ω θ 0 1 = ENNReal.ofReal (1 / 2) ∧
      reducedResistance 2 Ω (φ ∘ θ) (φ 0) (φ 1) ≤ ENNReal.ofReal (1 / 4) ∧
      reducedResistance 2 Ω (φ ∘ θ) (φ 0) (φ 1) ≠ reducedResistance 2 Ω θ 0 1 ∧
      reducedCapacity 2 Ω θ 0 1 = 2 ∧
      (4 : ℝ≥0∞) ≤ reducedCapacity 2 Ω (φ ∘ θ) (φ 0) (φ 1) ∧
      reducedCapacity 2 Ω (φ ∘ θ) (φ 0) (φ 1) ≠ reducedCapacity 2 Ω θ 0 1 := by
  refine ⟨counterexampleDomain, counterexamplePhase, counterexampleReparam, 2, 1,
    isOpen_counterexampleDomain, isBounded_counterexampleDomain,
    lipschitzWith_counterexamplePhase, counterexample_reparam_lipschitzWith,
    counterexample_reparam_strictMono, counterexample_isAdmissibleLevels, ?_,
    counterexample_reducedResistance_eq, counterexample_reparam_reducedResistance_le, ?_,
    counterexample_reducedCapacity_eq, counterexample_reparam_reducedCapacity_ge, ?_⟩
  · rcases counterexample_isAdmissibleLevels with ⟨hab, hfr, ⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
    refine ⟨counterexample_reparam_strictMono hab, ?_, ?_, ?_⟩
    · intro x hx
      have hxt := hfr x hx
      exact ⟨counterexample_reparam_strictMono hxt.1, counterexample_reparam_strictMono hxt.2⟩
    · refine ⟨x₀, (mem_sublevelPlate_iff.mp hx₀).1, ?_⟩
      exact counterexample_reparam_strictMono.monotone (mem_sublevelPlate_iff.mp hx₀).2
    · refine ⟨x₁, (mem_superlevelPlate_iff.mp hx₁).1, ?_⟩
      exact counterexample_reparam_strictMono.monotone (mem_superlevelPlate_iff.mp hx₁).2
  · rw [counterexample_reducedResistance_eq]
    intro heq
    have hle : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 4) :=
      heq ▸ counterexample_reparam_reducedResistance_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp hle
    norm_num at hreal
  · rw [counterexample_reducedCapacity_eq]
    intro heq
    have hle : (4 : ℝ≥0∞) ≤ 2 := heq ▸ counterexample_reparam_reducedCapacity_ge
    norm_num at hle

end ThickCantorReparametrization

end Papers.arxiv_2604_11448
