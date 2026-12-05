module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02479.Trajectories
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Global Banach Carathéodory ODEs, Continuous-Time Opial's Lemma, and Weighted Decay Criterion

Continuous-time existence, uniqueness, weak-convergence, and asymptotic decay tools under standard
Lean axioms for general real Banach and Hilbert spaces (without finite-dimensionality or
separability assumptions):

1. **Global Banach-space Carathéodory Cauchy–Lipschitz theorem**: existence and uniqueness of
   global trajectories on $[t_0, +\infty)$ under local ballwise or monotone-modulus
   Carathéodory–Lipschitz and linear-growth bounds, together with a state-independent Lipschitz
   specialization and a counterexample on $\mathbb{R}$ showing why monotonicity (or ballwise
   formulation) of the Lipschitz modulus $M(t, l)$ is essential.
2. **Continuous-time Opial's lemma**: weak convergence as $t \to +\infty$ of Hilbert-space
   trajectories admitting anchor-distance limits and weak sequential cluster containment.
3. **Weighted decay criterion**: strong convergence $\lim_{t \to +\infty} \|F(t)\| = 0$ for locally
   absolutely continuous trajectories with integrable $r(t) \|F(t)\|^2$, non-integrable weight $r$,
   and tail derivative bound $\|\dot{F}(t)\| \le L r(t)$.

## Main declarations

* `IsCaratheodoryGlobalSol`, `isCaratheodoryGlobalSol_iff_integral`,
  `ae_ball_lipschitz_of_monotoneOn`, `existsUnique_caratheodoryGlobalSol_of_ball_lipschitz`,
  `existsUnique_caratheodoryGlobalSol`, `existsUnique_caratheodoryGlobalSol_of_lipschitz`:
  global Banach-space Carathéodory well-posedness.
* `exists_nonunique_without_monotone_lip_modulus`: counterexample on $\mathbb{R}$ when $M(t, l)$ is
  non-monotone in $l$.
* `IsWeakSeqClusterPtAtTop`, `isWeakSeqClusterPtAtTop_iff_inner`, `opial_weak_tendsto_atTop`:
  continuous-time Opial's lemma on complete real Hilbert spaces.
* `tendsto_integral_atTop_iff_not_integrableOn`,
  `tendsto_norm_zero_of_weighted_integral_and_deriv_le_of_tail_nonneg`,
  `tendsto_norm_zero_of_weighted_integral_and_deriv_le`,
  `tendsto_zero_of_weighted_integral_and_deriv_le`,
  `tendsto_norm_zero_of_weighted_integral_and_not_integrableOn`: weighted decay criterion on
  complete real Hilbert spaces.

## Source correspondence

* `main.tex` (`arXiv:2609.02479`):
  * Lemma 2.2 (`\label{cauchy-lipschitz}`, lines 295–305):
    `IsCaratheodoryGlobalSol`, `existsUnique_caratheodoryGlobalSol`,
    `existsUnique_caratheodoryGlobalSol_of_ball_lipschitz`,
    `existsUnique_caratheodoryGlobalSol_of_lipschitz`.
  * Lemma 2.3 (`\label{lem:opial}`, lines 307–315):
    `IsWeakSeqClusterPtAtTop`, `opial_weak_tendsto_atTop`.
  * Lemma 2.4 (`\label{lem:weighted_decay_criterion}`, lines 317–365):
    `tendsto_norm_zero_of_weighted_integral_and_deriv_le`,
    `tendsto_zero_of_weighted_integral_and_deriv_le`,
    `tendsto_norm_zero_of_weighted_integral_and_not_integrableOn`.

## Formalization notes

* In Lemma 2.2 (`cauchy-lipschitz`, lines 299–300 of `arXiv:2609.02479`), condition (i)
  writes $\|F(t, x) - F(t, y)\| \le M(t, \|x\| + \|y\|)\|x - y\|$ with $M(\cdot, l) \in
  L^1_{\mathrm{loc}}([t_0, +\infty))$ for each $l > 0$, omitting the monotonicity of $l \mapsto
  M(t, l)$ (or the equivalent bounded-set formulation $\|x\| + \|y\| \le l \implies
  \|F(t, x) - F(t, y)\| \le M(t, l)\|x - y\|$) from Haraux (1991, Proposition 6.2.1). Without
  monotonicity in $l$, uniqueness fails even for autonomous bounded scalar ODEs, as shown by
  `exists_nonunique_without_monotone_lip_modulus` ($F(t, x) = \min(1, \sqrt{|x|})$,
  $M(t, l) = l^{-1/2}$). Section 3 of the paper applies Lemma 2.2 only with an $l$-independent
  modulus $L_F(t)$, which trivially satisfies monotonicity; see
  `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_02479

/-! ### 1. Global Banach-space Carathéodory Cauchy–Lipschitz theorem and counterexample -/

section GlobalCaratheodory

section NormedGroup

variable {X : Type*} [NormedAddCommGroup X]

/-- Monotonicity of `M(t, ·)` on `(0, +∞)` upgrades the pointwise bound
`‖F t x - F t y‖ ≤ M t (‖x‖ + ‖y‖) * ‖x - y‖` to the ballwise Carathéodory–Lipschitz condition. -/
theorem ae_ball_lipschitz_of_monotoneOn {t₀ : ℝ} {F : ℝ → X → X} {M : ℝ → ℝ → ℝ}
    (hmono : ∀ᵐ t ∂volume.restrict (Ici t₀), MonotoneOn (M t) (Ioi 0))
    (hlip : ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ x y : X,
      ‖F t x - F t y‖ ≤ M t (‖x‖ + ‖y‖) * ‖x - y‖) :
    ∀ l > 0, ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ x y : X,
      ‖x‖ + ‖y‖ ≤ l → ‖F t x - F t y‖ ≤ M t l * ‖x - y‖ := by
  intro l hl
  filter_upwards [hmono, hlip] with t ht_mono ht_lip x y hxy
  by_cases hsum : ‖x‖ + ‖y‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x, norm_nonneg y])
    have hy0 : y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x, norm_nonneg y])
    subst hx0 hy0
    simp
  · have hpos : 0 < ‖x‖ + ‖y‖ := lt_of_le_of_ne (by positivity) (Ne.symm hsum)
    exact (ht_lip x y).trans
      (mul_le_mul_of_nonneg_right (ht_mono hpos hl hxy) (norm_nonneg _))

end NormedGroup

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Global Carathéodory trajectory on `[t₀, +∞)` for `x'(t) = F(t, x(t))` with initial value
`x(t₀) = x₀`: `x` is locally absolutely continuous on `[t₀, +∞)`, satisfies `x t₀ = x₀`, and
has derivative `F t (x t)` at almost every `t ≥ t₀`. -/
def IsCaratheodoryGlobalSol (t₀ : ℝ) (F : ℝ → X → X) (x₀ : X) (x : ℝ → X) : Prop :=
  IsLocallyACOnIci t₀ x ∧ x t₀ = x₀ ∧
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (F t (x t)) t

/-- Definitional unfolding of `IsCaratheodoryGlobalSol`. -/
theorem isCaratheodoryGlobalSol_def (t₀ : ℝ) (F : ℝ → X → X) (x₀ : X) (x : ℝ → X) :
    IsCaratheodoryGlobalSol t₀ F x₀ x =
      (IsLocallyACOnIci t₀ x ∧ x t₀ = x₀ ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (F t (x t)) t) := rfl

/-- Equivalence characterization of `IsCaratheodoryGlobalSol`. -/
@[simp, grind =]
theorem isCaratheodoryGlobalSol_iff (t₀ : ℝ) (F : ℝ → X → X) (x₀ : X) (x : ℝ → X) :
    IsCaratheodoryGlobalSol t₀ F x₀ x ↔
      IsLocallyACOnIci t₀ x ∧ x t₀ = x₀ ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (F t (x t)) t := Iff.rfl

/-- Integral-equation characterization of `IsCaratheodoryGlobalSol` on a Banach space when
`t ↦ F t (x t)` is locally Bochner-integrable on `[t₀, +∞)`. -/
theorem isCaratheodoryGlobalSol_iff_integral [CompleteSpace X] {t₀ : ℝ} {F : ℝ → X → X} {x₀ : X}
    {x : ℝ → X} (hF_int : ∀ T ≥ t₀, IntegrableOn (fun t ↦ F t (x t)) (Icc t₀ T) volume) :
    IsCaratheodoryGlobalSol t₀ F x₀ x ↔
      ContinuousOn x (Ici t₀) ∧ ∀ t ∈ Ici t₀, x t = x₀ + ∫ s in t₀..t, F s (x s) := by
  constructor
  · rintro ⟨hx_ac, hx₀, hx_deriv⟩
    refine ⟨hx_ac.continuousOn, fun t ht ↦ ?_⟩
    have hsub : Icc t₀ t ⊆ Ici t₀ := Icc_subset_Ici_self
    have hd_sub : ∀ᵐ s ∂volume.restrict (Icc t₀ t), HasDerivAt x (F s (x s)) s :=
      ae_restrict_of_ae_restrict_of_subset hsub hx_deriv
    have hint_eq :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        ht (hF_int t ht)).mp ⟨hx_ac.absolutelyContinuousOnInterval ht, hd_sub⟩) t ⟨ht, le_rfl⟩
    rwa [hx₀] at hint_eq
  · rintro ⟨_, heq⟩
    have hx₀ : x t₀ = x₀ := by simpa using heq t₀ le_rfl
    obtain ⟨hx_ac, hx_deriv⟩ := isLocallyACOnIci_of_eq_add_intervalIntegral hF_int
      fun t ht ↦ hx₀ ▸ heq t ht
    exact ⟨hx_ac, hx₀, hx_deriv⟩

/-- Radial retraction onto the closed ball of radius `R ≥ 0` in any real normed space. -/
private noncomputable def radialRetract (R : ℝ) (x : X) : X :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma radialRetract_of_norm_le {R : ℝ} {x : X} (hx : ‖x‖ ≤ R) :
    radialRetract R x = x := by
  simp [radialRetract, hx]

private lemma radialRetract_zero {R : ℝ} (hR : 0 ≤ R) :
    radialRetract R (0 : X) = 0 := by
  simp [radialRetract, hR]

private lemma norm_radialRetract_le_self {R : ℝ} (hR : 0 ≤ R) (x : X) :
    ‖radialRetract R x‖ ≤ ‖x‖ := by
  dsimp only [radialRetract]
  split_ifs with hx
  · exact le_rfl
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hx
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
    exact hx.le

private lemma norm_radialRetract_le {R : ℝ} (hR : 0 ≤ R) (x : X) :
    ‖radialRetract R x‖ ≤ R := by
  dsimp only [radialRetract]
  split_ifs with hx
  · exact hx
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hx
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']

/-- The radial retraction onto `closedBall 0 R` (`R ≥ 0`) is `2`-Lipschitz on any normed space. -/
private lemma norm_radialRetract_sub_le {R : ℝ} (hR : 0 ≤ R) (x y : X) :
    ‖radialRetract R x - radialRetract R y‖ ≤ 2 * ‖x - y‖ := by
  wlog hle_xy : ‖x‖ ≤ ‖y‖ generalizing x y
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact this y x (le_of_not_ge hle_xy)
  dsimp only [radialRetract]
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · push Not at hy
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
    have h1 : x - (R / ‖y‖) • y = (x - y) + ((‖y‖ - R) / ‖y‖) • y := by
      rw [sub_div, div_self hy_pos.ne', sub_smul, one_smul]; abel
    have h2 : ‖((‖y‖ - R) / ‖y‖) • y‖ = ‖y‖ - R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hy_pos.le),
        div_mul_cancel₀ _ hy_pos.ne']
    have h3 : ‖y‖ - R ≤ ‖x - y‖ := by
      have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
    calc ‖x - (R / ‖y‖) • y‖
      _ ≤ ‖x - y‖ + ‖((‖y‖ - R) / ‖y‖) • y‖ := by rw [h1]; exact norm_add_le _ _
      _ = ‖x - y‖ + (‖y‖ - R) := by rw [h2]
      _ ≤ 2 * ‖x - y‖ := by linarith
  · exfalso; linarith
  · push Not at hx hy
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hx
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
    have h1 : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y := by
      have hcoef : R / ‖x‖ - R / ‖y‖ = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by field_simp
      rw [smul_sub, ← hcoef, sub_smul]; abel
    have h2 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr hx.le)
    have h3 : ‖(R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hR,
        abs_of_pos (mul_pos hx_pos hy_pos)]
      have hcoef_eq : R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by
        field_simp [hx_pos.ne', hy_pos.ne']
      rw [hcoef_eq]
      calc (R / ‖x‖) * |‖y‖ - ‖x‖|
        _ ≤ 1 * |‖y‖ - ‖x‖| :=
            mul_le_mul_of_nonneg_right ((div_le_one hx_pos).mpr hx.le) (abs_nonneg _)
        _ = |‖x‖ - ‖y‖| := by rw [one_mul, abs_sub_comm]
        _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    calc ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖
      _ ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖(R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y‖ := by
          rw [h1]; exact norm_add_le _ _
      _ ≤ 2 * ‖x - y‖ := by linarith

/-- Truncated vector field `F(t, radialRetract R x)` satisfies `ODE.IsCaratheodoryLipschitzOn` on
every compact interval `[t₀, T]` (`t₀ ≤ T`) when `F` satisfies ballwise Carathéodory–Lipschitz
hypotheses. -/
private lemma isCaratheodoryLipschitzOn_radialRetract {t₀ T R : ℝ} (hT : t₀ ≤ T) (hR : 0 < R)
    {F : ℝ → X → X} {M : ℝ → ℝ → ℝ}
    (hM_int : ∀ l > 0, ∀ T ≥ t₀, IntegrableOn (fun t ↦ M t l) (Icc t₀ T) volume)
    (hF_lip : ∀ l > 0, ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ x y : X,
      ‖x‖ + ‖y‖ ≤ l → ‖F t x - F t y‖ ≤ M t l * ‖x - y‖)
    (hF_loc : ∀ x : X, ∀ T ≥ t₀, IntegrableOn (fun t ↦ F t x) (Icc t₀ T) volume) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ F t (radialRetract R x)) t₀ T
      (fun t ↦ 2 * |M t (2 * R)|) := by
  have h2R : 0 < 2 * R := by positivity
  have hsub : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  refine ⟨hT, (hM_int (2 * R) h2R T hT).norm.const_mul 2,
    Eventually.of_forall fun _ ↦ by positivity,
    fun x ↦ (hF_loc (radialRetract R x) T hT).aestronglyMeasurable, ?_, ?_⟩
  · simpa only [radialRetract_zero hR.le] using hF_loc 0 T hT
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hF_lip (2 * R) h2R)]
      with t ht x y
    have hsum : ‖radialRetract R x‖ + ‖radialRetract R y‖ ≤ 2 * R := by
      linarith [norm_radialRetract_le hR.le x, norm_radialRetract_le hR.le y]
    calc ‖F t (radialRetract R x) - F t (radialRetract R y)‖
      _ ≤ M t (2 * R) * ‖radialRetract R x - radialRetract R y‖ := ht _ _ hsum
      _ ≤ |M t (2 * R)| * (2 * ‖x - y‖) :=
          mul_le_mul (le_abs_self _) (norm_radialRetract_sub_le hR.le x y)
            (norm_nonneg _) (abs_nonneg _)
      _ = 2 * |M t (2 * R)| * ‖x - y‖ := by ring

section CompleteBanach

variable [CompleteSpace X]

/-- **Global Banach-space Carathéodory Cauchy–Lipschitz theorem (ballwise form).**
Let `X` be a real Banach space and `F : ℝ → X → X` satisfy:
1. for every `l > 0`, `M(·, l) ∈ L¹_loc([t₀, +∞))` and for a.e. `t ≥ t₀`,
   `‖x‖ + ‖y‖ ≤ l → ‖F t x - F t y‖ ≤ M t l * ‖x - y‖`;
2. for every `x : X`, `F(·, x) ∈ L¹_loc([t₀, +∞); X)`;
3. `P ∈ L¹_loc([t₀, +∞))` with `‖F t x‖ ≤ P t * (1 + ‖x‖)` for a.e. `t ≥ t₀` and all `x : X`.
Then for every `x₀ : X`, `x'(t) = F(t, x(t))`, `x(t₀) = x₀` admits a global Carathéodory solution
on `[t₀, +∞)`, unique up to equality on `[t₀, +∞)`. -/
theorem existsUnique_caratheodoryGlobalSol_of_ball_lipschitz {t₀ : ℝ} {F : ℝ → X → X}
    {M : ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    (hM_int : ∀ l > 0, ∀ T ≥ t₀, IntegrableOn (fun t ↦ M t l) (Icc t₀ T) volume)
    (hF_lip : ∀ l > 0, ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ x y : X,
      ‖x‖ + ‖y‖ ≤ l → ‖F t x - F t y‖ ≤ M t l * ‖x - y‖)
    (hF_loc : ∀ x : X, ∀ T ≥ t₀, IntegrableOn (fun t ↦ F t x) (Icc t₀ T) volume)
    (hP_int : ∀ T ≥ t₀, IntegrableOn P (Icc t₀ T) volume)
    (hP_growth : ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ x : X, ‖F t x‖ ≤ P t * (1 + ‖x‖))
    (x₀ : X) :
    ∃ x : ℝ → X, IsCaratheodoryGlobalSol t₀ F x₀ x ∧
      ∀ y : ℝ → X, IsCaratheodoryGlobalSol t₀ F x₀ y → EqOn y x (Ici t₀) := by
  have hcomp_int : ∀ {T : ℝ} (_ : t₀ ≤ T) {y : ℝ → X},
      ContinuousOn y (Icc t₀ T) → IntegrableOn (fun t ↦ F t (y t)) (Icc t₀ T) volume := by
    intro T hT y hy
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
    let R : ℝ := max B 0 + 1
    have hR : 0 < R := by positivity
    have hcar := isCaratheodoryLipschitzOn_radialRetract hT hR hM_int hF_lip hF_loc
    refine (hcar.integrableOn_comp hy).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    have hyt : ‖y t‖ ≤ R := (hB t ht).trans ((le_max_left B 0).trans (by linarith))
    simp [radialRetract_of_norm_le hyt]
  let R_bound : ℝ → ℝ := fun T ↦
    (1 + ‖x₀‖) * Real.exp (∫ s in t₀..T, |P s|) + 1
  have hR_pos : ∀ T ≥ t₀, 0 < R_bound T := fun T _ ↦ by
    dsimp only [R_bound]; positivity
  have hapriori : ∀ {T : ℝ} (_ : t₀ ≤ T) {g y : ℝ → X},
      ContinuousOn y (Icc t₀ T) →
      IntegrableOn g (Icc t₀ T) volume →
      (∀ᵐ s ∂volume.restrict (Icc t₀ T), ‖g s‖ ≤ |P s| * (1 + ‖y s‖)) →
      (∀ t ∈ Icc t₀ T, y t = x₀ + ∫ s in t₀..t, g s) →
      ∀ t ∈ Icc t₀ T, ‖y t‖ ≤ R_bound T := by
    intro T hT g y hy hg_int hg_le hy_eq t ht
    let u : ℝ → ℝ := fun r ↦ 1 + ‖y r‖
    have hu_cont : ContinuousOn u (Icc t₀ T) := continuousOn_const.add hy.norm
    have hk_int : IntegrableOn (fun s ↦ |P s|) (Icc t₀ T) volume := (hP_int T hT).norm
    have hku_int : IntegrableOn (fun s ↦ |P s| * u s) (Icc t₀ T) volume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
      refine (hk_int.mul_const (max C 0)).mono'
        (hk_int.aestronglyMeasurable.mul (hu_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul, Real.norm_eq_abs, abs_abs]
      exact mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_left C 0)) (abs_nonneg _)
    have hle : ∀ r ∈ Icc t₀ T, u r ≤ (1 + ‖x₀‖) + ∫ s in t₀..r, |P s| * u s := by
      intro r hr
      have hsub : Icc t₀ r ⊆ Icc t₀ T := Icc_subset_Icc_right hr.2
      have hku_ii : IntervalIntegrable (fun s ↦ |P s| * u s) volume t₀ r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hku_int.mono_set hsub)
      have hpt : ∀ᵐ s, s ∈ Ioc t₀ r → ‖g s‖ ≤ |P s| * u s := by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_le] with s hs hsr
        exact hs ⟨hsr.1.le, hsr.2.trans hr.2⟩
      have hnorm_int : ‖∫ s in t₀..r, g s‖ ≤ ∫ s in t₀..r, |P s| * u s :=
        intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt hku_ii
      have hyr : ‖y r‖ ≤ ‖x₀‖ + ‖∫ s in t₀..r, g s‖ := by
        rw [hy_eq r hr]; exact norm_add_le _ _
      dsimp only [u]
      linarith
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hle t ht
    have hexp_mono : (∫ s in t₀..t, |P s|) ≤ ∫ s in t₀..T, |P s| :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hk_int)
    have h1 : Real.exp (∫ s in t₀..t, |P s|) ≤ Real.exp (∫ s in t₀..T, |P s|) :=
      Real.exp_le_exp.mpr hexp_mono
    have h2 : (1 + ‖x₀‖) * Real.exp (∫ s in t₀..t, |P s|) ≤
        (1 + ‖x₀‖) * Real.exp (∫ s in t₀..T, |P s|) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    dsimp only [u, R_bound] at hgr ⊢
    linarith
  let T_seq : ℕ → ℝ := fun N ↦ t₀ + (N : ℝ) + 1
  have hT_seq_ge : ∀ N : ℕ, t₀ ≤ T_seq N := fun N ↦ by
    dsimp only [T_seq]; linarith [Nat.cast_nonneg (α := ℝ) N]
  let hcar_N : ∀ N : ℕ,
      ODE.IsCaratheodoryLipschitzOn (fun t x ↦ F t (radialRetract (R_bound (T_seq N)) x))
        t₀ (T_seq N) (fun t ↦ 2 * |M t (2 * R_bound (T_seq N))|) := fun N ↦
    isCaratheodoryLipschitzOn_radialRetract (hT_seq_ge N) (hR_pos (T_seq N) (hT_seq_ge N))
      hM_int hF_lip hF_loc
  let sol_N : ℕ → ℝ → X := fun N ↦ (hcar_N N).forwardSol x₀
  have hsol_N_untrunc : ∀ N : ℕ, ContinuousOn (sol_N N) (Icc t₀ (T_seq N)) ∧
      ∀ t ∈ Icc t₀ (T_seq N), sol_N N t = x₀ + ∫ s in t₀..t, F s (sol_N N s) := by
    intro N
    have hcont := (hcar_N N).continuousOn_forwardSol x₀
    have heq_trunc := (hcar_N N).forwardSol_eq_add_intervalIntegral x₀
    have hR := (hR_pos (T_seq N) (hT_seq_ge N)).le
    have hG_le : ∀ᵐ s ∂volume.restrict (Icc t₀ (T_seq N)),
        ‖F s (radialRetract (R_bound (T_seq N)) (sol_N N s))‖ ≤ |P s| * (1 + ‖sol_N N s‖) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hP_growth]
        with s hs
      have hnr := norm_radialRetract_le_self hR (sol_N N s)
      calc ‖F s (radialRetract (R_bound (T_seq N)) (sol_N N s))‖
        _ ≤ P s * (1 + ‖radialRetract (R_bound (T_seq N)) (sol_N N s)‖) := hs _
        _ ≤ |P s| * (1 + ‖radialRetract (R_bound (T_seq N)) (sol_N N s)‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |P s| * (1 + ‖sol_N N s‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hbnd := hapriori (hT_seq_ge N) hcont ((hcar_N N).integrableOn_comp hcont) hG_le heq_trunc
    refine ⟨hcont, fun t ht ↦ ?_⟩
    dsimp only [sol_N]
    rw [heq_trunc t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [radialRetract_of_norm_le (hbnd s ⟨hs.1, hs.2.trans ht.2⟩)]
  have huniq_Icc : ∀ {T : ℝ} (_ : t₀ ≤ T) {y₁ y₂ : ℝ → X},
      ContinuousOn y₁ (Icc t₀ T) → ContinuousOn y₂ (Icc t₀ T) →
      (∀ t ∈ Icc t₀ T, y₁ t = x₀ + ∫ s in t₀..t, F s (y₁ s)) →
      (∀ t ∈ Icc t₀ T, y₂ t = x₀ + ∫ s in t₀..t, F s (y₂ s)) →
      EqOn y₁ y₂ (Icc t₀ T) := by
    intro T hT y₁ y₂ hy₁ hy₂ heq₁ heq₂
    have hR := hR_pos T hT
    have hcar := isCaratheodoryLipschitzOn_radialRetract hT hR hM_int hF_lip hF_loc
    have hG_le : ∀ {y : ℝ → X},
        ∀ᵐ s ∂volume.restrict (Icc t₀ T), ‖F s (y s)‖ ≤ |P s| * (1 + ‖y s‖) := fun {y} ↦ by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hP_growth]
        with s hs
      exact (hs (y s)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hb₁ := hapriori hT hy₁ (hcomp_int hT hy₁) hG_le heq₁
    have hb₂ := hapriori hT hy₂ (hcomp_int hT hy₂) hG_le heq₂
    have htr₁ := hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hy₁ fun t ht ↦ by
      rw [heq₁ t ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [radialRetract_of_norm_le (hb₁ s ⟨hs.1, hs.2.trans ht.2⟩)]
    have htr₂ := hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hy₂ fun t ht ↦ by
      rw [heq₂ t ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [radialRetract_of_norm_le (hb₂ s ⟨hs.1, hs.2.trans ht.2⟩)]
    exact fun t ht ↦ (htr₁ ht).trans (htr₂ ht).symm
  let x : ℝ → X := fun t ↦ if t < t₀ then x₀ else sol_N ⌊t - t₀⌋₊ t
  have hx_agrees : ∀ (N : ℕ), ∀ t ∈ Icc t₀ (T_seq N), x t = sol_N N t := by
    intro N t ht
    dsimp only [x]
    split_ifs with hlt
    · exfalso; linarith [ht.1]
    set M_idx : ℕ := ⌊t - t₀⌋₊
    have ht_M : t ∈ Icc t₀ (T_seq M_idx) := by
      refine ⟨ht.1, ?_⟩
      dsimp only [T_seq, M_idx]
      linarith [Nat.lt_floor_add_one (t - t₀)]
    rcases le_total M_idx N with hMN | hNM
    · have hMN_r : (M_idx : ℝ) ≤ N := Nat.cast_le.mpr hMN
      have hsub : Icc t₀ (T_seq M_idx) ⊆ Icc t₀ (T_seq N) :=
        Icc_subset_Icc_right (by dsimp only [T_seq]; linarith)
      exact huniq_Icc (hT_seq_ge M_idx) (hsol_N_untrunc M_idx).1
        ((hsol_N_untrunc N).1.mono hsub) (hsol_N_untrunc M_idx).2
        (fun s hs ↦ (hsol_N_untrunc N).2 s (hsub hs)) ht_M
    · have hNM_r : (N : ℝ) ≤ M_idx := Nat.cast_le.mpr hNM
      have hsub : Icc t₀ (T_seq N) ⊆ Icc t₀ (T_seq M_idx) :=
        Icc_subset_Icc_right (by dsimp only [T_seq]; linarith)
      exact (huniq_Icc (hT_seq_ge N) (hsol_N_untrunc N).1
        ((hsol_N_untrunc M_idx).1.mono hsub) (hsol_N_untrunc N).2
        (fun s hs ↦ (hsol_N_untrunc M_idx).2 s (hsub hs)) ht).symm
  have hx_cont : ContinuousOn x (Ici t₀) := by
    intro t ht
    let N : ℕ := ⌊t - t₀⌋₊
    have ht_N : t < T_seq N := by dsimp only [T_seq, N]; linarith [Nat.lt_floor_add_one (t - t₀)]
    have hcont_N : ContinuousOn x (Icc t₀ (T_seq N)) :=
      (hsol_N_untrunc N).1.congr fun s hs ↦ hx_agrees N s hs
    exact (hcont_N t ⟨ht, ht_N.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (T_seq N), isOpen_Iio, mem_Iio.mpr ht_N,
        fun _ ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  have hx_int_eq : ∀ t ∈ Ici t₀, x t = x₀ + ∫ s in t₀..t, F s (x s) := by
    intro t ht
    let N : ℕ := ⌊t - t₀⌋₊
    have ht_N : t ∈ Icc t₀ (T_seq N) := ⟨ht, by
      dsimp only [T_seq, N]; linarith [Nat.lt_floor_add_one (t - t₀)]⟩
    rw [hx_agrees N t ht_N, (hsol_N_untrunc N).2 t ht_N]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [hx_agrees N s ⟨hs.1, hs.2.trans ht_N.2⟩]
  have hx_F_int : ∀ T ≥ t₀, IntegrableOn (fun s ↦ F s (x s)) (Icc t₀ T) volume := fun T hT ↦
    hcomp_int hT (hx_cont.mono Icc_subset_Ici_self)
  have hx_sol : IsCaratheodoryGlobalSol t₀ F x₀ x :=
    (isCaratheodoryGlobalSol_iff_integral hx_F_int).mpr ⟨hx_cont, hx_int_eq⟩
  refine ⟨x, hx_sol, fun y hy t ht ↦ ?_⟩
  have hy_F_int : ∀ T ≥ t₀, IntegrableOn (fun s ↦ F s (y s)) (Icc t₀ T) volume := fun T hT ↦
    hcomp_int hT (hy.1.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨hy_cont, hy_eq⟩ := (isCaratheodoryGlobalSol_iff_integral hy_F_int).mp hy
  exact huniq_Icc ht (hy_cont.mono Icc_subset_Ici_self) (hx_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hy_eq s hs.1) (fun s hs ↦ hx_int_eq s hs.1) ⟨ht, le_rfl⟩

/-- **Global Banach-space Carathéodory Cauchy–Lipschitz theorem (monotone-modulus form).**
Global Carathéodory existence and uniqueness on `[t₀, +∞)` when `M(t, ·)` is monotone on
`(0, +∞)` for a.e. `t ≥ t₀`, `‖F t x - F t y‖ ≤ M t (‖x‖ + ‖y‖) * ‖x - y‖` (which in particular
implies continuity of `F(t, ·)`), `F(·, x) ∈ L¹_loc([t₀, +∞); X)`, and
`‖F t x‖ ≤ P t * (1 + ‖x‖)` with `P ∈ L¹_loc([t₀, +∞))`. -/
theorem existsUnique_caratheodoryGlobalSol {t₀ : ℝ} {F : ℝ → X → X} {M : ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    (hM_int : ∀ l > 0, ∀ T ≥ t₀, IntegrableOn (fun t ↦ M t l) (Icc t₀ T) volume)
    (hM_mono : ∀ᵐ t ∂volume.restrict (Ici t₀), MonotoneOn (M t) (Ioi 0))
    (hF_lip : ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ x y : X,
      ‖F t x - F t y‖ ≤ M t (‖x‖ + ‖y‖) * ‖x - y‖)
    (hF_loc : ∀ x : X, ∀ T ≥ t₀, IntegrableOn (fun t ↦ F t x) (Icc t₀ T) volume)
    (hP_int : ∀ T ≥ t₀, IntegrableOn P (Icc t₀ T) volume)
    (hP_growth : ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ x : X, ‖F t x‖ ≤ P t * (1 + ‖x‖))
    (x₀ : X) :
    ∃ x : ℝ → X, IsCaratheodoryGlobalSol t₀ F x₀ x ∧
      ∀ y : ℝ → X, IsCaratheodoryGlobalSol t₀ F x₀ y → EqOn y x (Ici t₀) :=
  existsUnique_caratheodoryGlobalSol_of_ball_lipschitz hM_int
    (ae_ball_lipschitz_of_monotoneOn hM_mono hF_lip) hF_loc hP_int hP_growth x₀

/-- **Global Carathéodory existence and uniqueness under a state-independent Lipschitz weight.**
When `‖F t x - F t y‖ ≤ L t * ‖x - y‖` with `L ∈ L¹_loc([t₀, +∞))` and `F(·, x) ∈ L¹_loc`,
global Carathéodory existence and uniqueness hold directly without an auxiliary growth weight. -/
theorem existsUnique_caratheodoryGlobalSol_of_lipschitz {t₀ : ℝ} {F : ℝ → X → X} {L : ℝ → ℝ}
    (hL_int : ∀ T ≥ t₀, IntegrableOn L (Icc t₀ T) volume)
    (hF_lip : ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ x y : X, ‖F t x - F t y‖ ≤ L t * ‖x - y‖)
    (hF_loc : ∀ x : X, ∀ T ≥ t₀, IntegrableOn (fun t ↦ F t x) (Icc t₀ T) volume)
    (x₀ : X) :
    ∃ x : ℝ → X, IsCaratheodoryGlobalSol t₀ F x₀ x ∧
      ∀ y : ℝ → X, IsCaratheodoryGlobalSol t₀ F x₀ y → EqOn y x (Ici t₀) := by
  let P : ℝ → ℝ := fun t ↦ max (|L t|) ‖F t 0‖
  have hP_int : ∀ T ≥ t₀, IntegrableOn P (Icc t₀ T) volume := fun T hT ↦
    (hL_int T hT).norm.sup (hF_loc 0 T hT).norm
  have hP_growth : ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ x : X, ‖F t x‖ ≤ P t * (1 + ‖x‖) := by
    filter_upwards [hF_lip] with t ht x
    have hsub_lip : ‖F t x - F t 0‖ ≤ L t * ‖x‖ := by simpa only [sub_zero] using ht x 0
    have htri : ‖F t x‖ ≤ ‖F t x - F t 0‖ + ‖F t 0‖ := by
      calc ‖F t x‖ = ‖(F t x - F t 0) + F t 0‖ := by abel_nf
        _ ≤ ‖F t x - F t 0‖ + ‖F t 0‖ := norm_add_le _ _
    have hle_abs : L t * ‖x‖ ≤ |L t| * ‖x‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self (L t)) (norm_nonneg x)
    nlinarith [le_max_left (|L t|) ‖F t 0‖, le_max_right (|L t|) ‖F t 0‖, norm_nonneg x]
  exact existsUnique_caratheodoryGlobalSol_of_ball_lipschitz (M := fun t _ ↦ |L t|) (P := P)
    (fun _ _ T hT ↦ (hL_int T hT).norm)
    (fun _ _ ↦ by
      filter_upwards [hF_lip] with t ht x y _
      exact (ht x y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
    hF_loc hP_int hP_growth x₀

end CompleteBanach

end NormedSpace

/-- **Counterexample to global uniqueness without monotonicity of `l ↦ M(t, l)`.**
On `X = ℝ` with `t₀ = 0`, `F(t, x) = min(1, √|x|)`, `M(t, l) = 1 / √l`, and `P(t) = 1`:
1. `F(t, ·)` is globally continuous;
2. `‖F t x - F t y‖ ≤ M t (‖x‖ + ‖y‖) * ‖x - y‖` for all `t, x, y ∈ ℝ`;
3. `M(·, l) ∈ L¹([0, T])` for every `l > 0` and `T ≥ 0`;
4. `F(·, x) ∈ L¹([0, T])` for every `x ∈ ℝ` and `T ≥ 0`;
5. `P ∈ L¹([0, T])` for every `T ≥ 0` and `‖F t x‖ ≤ P t * (1 + ‖x‖)` everywhere;
yet `x₁(t) = 0` and `x₂(t) = t² / 4` (on `[0, 2]`, extended linearly by `t - 1` for `t > 2`) are
two distinct global classical (hence Carathéodory) solutions starting at `x(0) = 0`. -/
theorem exists_nonunique_without_monotone_lip_modulus :
    ∃ (F : ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (x₁ x₂ : ℝ → ℝ),
      (∀ t : ℝ, Continuous (F t)) ∧
      (∀ t x y : ℝ, ‖F t x - F t y‖ ≤ M t (‖x‖ + ‖y‖) * ‖x - y‖) ∧
      (∀ l > 0, ∀ T ≥ (0 : ℝ), IntegrableOn (fun t ↦ M t l) (Icc 0 T) volume) ∧
      (∀ x : ℝ, ∀ T ≥ (0 : ℝ), IntegrableOn (fun t ↦ F t x) (Icc 0 T) volume) ∧
      (∀ T ≥ (0 : ℝ), IntegrableOn P (Icc 0 T) volume) ∧
      (∀ t x : ℝ, ‖F t x‖ ≤ P t * (1 + ‖x‖)) ∧
      IsCaratheodoryGlobalSol 0 F 0 x₁ ∧
      IsCaratheodoryGlobalSol 0 F 0 x₂ ∧
      ¬ EqOn x₁ x₂ (Ici 0) := by
  let F : ℝ → ℝ → ℝ := fun _ x ↦ min 1 (Real.sqrt |x|)
  let M : ℝ → ℝ → ℝ := fun _ l ↦ 1 / Real.sqrt l
  let P : ℝ → ℝ := fun _ ↦ 1
  let x₁ : ℝ → ℝ := fun _ ↦ 0
  let x₂ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else if t ≤ 2 then t ^ 2 / 4 else t - 1
  refine ⟨F, M, P, x₁, x₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact continuous_const.min (Real.continuous_sqrt.comp continuous_abs)
  · intro _ x y
    dsimp only [F, M]
    simp only [Real.norm_eq_abs]
    by_cases hxy : x = y
    · subst hxy; simp
    have hsum_pos : 0 < |x| + |y| := by
      by_contra hle
      have hx0 : x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x, abs_nonneg y])
      have hy0 : y = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x, abs_nonneg y])
      exact hxy (hx0.trans hy0.symm)
    have hsqrt_pos : 0 < Real.sqrt (|x| + |y|) := Real.sqrt_pos.mpr hsum_pos
    let sx : ℝ := Real.sqrt |x|
    let sy : ℝ := Real.sqrt |y|
    have hmin_le : |min 1 sx - min 1 sy| ≤ |sx - sy| := by
      have := (LipschitzWith.id.min (LipschitzWith.const 1)).dist_le_mul sx sy
      simpa [min_comm, Real.dist_eq] using this
    have hprod_le : |sx - sy| * Real.sqrt (|x| + |y|) ≤ |x - y| := by
      have hsum_sqrt : Real.sqrt (|x| + |y|) ≤ sx + sy := by
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg |x|) (Real.sqrt_nonneg |y|))]
        refine Real.sqrt_le_sqrt ?_
        nlinarith [Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y),
          Real.sqrt_nonneg |x|, Real.sqrt_nonneg |y|]
      have hdiff_sq : |sx - sy| * (sx + sy) = |(|x| - |y|)| := by
        have hsq : (sx - sy) * (sx + sy) = |x| - |y| := by
          dsimp only [sx, sy]
          nlinarith [Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y)]
        have hnn : 0 ≤ sx + sy := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [← abs_of_nonneg hnn, ← abs_mul, hsq]
      calc |sx - sy| * Real.sqrt (|x| + |y|)
        _ ≤ |sx - sy| * (sx + sy) := mul_le_mul_of_nonneg_left hsum_sqrt (abs_nonneg _)
        _ = |(|x| - |y|)| := hdiff_sq
        _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
    calc |min 1 sx - min 1 sy|
      _ ≤ |sx - sy| := hmin_le
      _ ≤ |x - y| / Real.sqrt (|x| + |y|) := (le_div_iff₀ hsqrt_pos).mpr hprod_le
      _ = 1 / Real.sqrt (|x| + |y|) * |x - y| := by ring
  · exact fun _ _ _ _ ↦ continuousOn_const.integrableOn_Icc
  · exact fun _ _ _ ↦ continuousOn_const.integrableOn_Icc
  · exact fun _ _ ↦ continuousOn_const.integrableOn_Icc
  · intro _ x; dsimp only [F, P]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (le_min (by norm_num) (Real.sqrt_nonneg _))]
    exact (min_le_left 1 _).trans (by linarith [abs_nonneg x])
  · refine ⟨isLocallyACOnIci_of_contDiffOn (contDiffOn_const (c := (0 : ℝ))), rfl, ?_⟩
    exact Eventually.of_forall fun t ↦ by simpa [F, x₁] using hasDerivAt_const t (0 : ℝ)
  · have hx₂_deriv : ∀ t : ℝ, HasDerivAt x₂ (F t (x₂ t)) t := by
      intro t
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0_pos
      · have hev : x₂ =ᶠ[𝓝 t] fun _ ↦ 0 := by
          filter_upwards [Iio_mem_nhds ht0] with s hs; simp [x₂, le_of_lt hs]
        have hval : F t (x₂ t) = 0 := by simp [F, x₂, le_of_lt ht0]
        exact hval ▸ (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · have hval : F 0 (x₂ 0) = 0 := by simp [F, x₂]
        rw [hval]
        have hleft : HasDerivWithinAt x₂ 0 (Iic 0) 0 :=
          (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
            (fun s hs ↦ by simp [x₂, mem_Iic.mp hs]) (by simp [x₂])
        have hright : HasDerivWithinAt x₂ 0 (Ici 0) 0 := by
          have hq : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / 4) 0 (Ici 0) 0 := by
            simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const 4).hasDerivWithinAt (s := Ici 0)
          refine hq.congr_of_eventuallyEq ?_ (by simp [x₂])
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)),
            self_mem_nhdsWithin] with s hs_lt hs_ge
          rcases (mem_Ici.mp hs_ge).eq_or_lt with rfl | hs_pos
          · simp [x₂]
          · simp [x₂, not_le.mpr hs_pos, le_of_lt hs_lt]
        exact (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
      · rcases lt_trichotomy t 2 with ht2 | rfl | ht2_gt
        · have hev : x₂ =ᶠ[𝓝 t] fun s ↦ s ^ 2 / 4 := by
            filter_upwards [Ioo_mem_nhds ht0_pos ht2] with s hs
            simp [x₂, not_le.mpr hs.1, le_of_lt hs.2]
          have hd : HasDerivAt x₂ (t / 2) t :=
            (((hasDerivAt_pow 2 t).div_const 4).congr_of_eventuallyEq hev).congr_deriv (by ring)
          have hval : F t (x₂ t) = t / 2 := by
            have hx2_eq : x₂ t = (t / 2) ^ 2 := by
              simp [x₂, not_le.mpr ht0_pos, le_of_lt ht2]; ring
            rw [hx2_eq]; dsimp only [F]
            rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith)]
            exact min_eq_right (by linarith)
          exact hval ▸ hd
        · have hval : F 2 (x₂ 2) = 1 := by
            have hx2_2 : x₂ 2 = 1 := by simp [x₂]; norm_num
            simp [F, hx2_2]
          rw [hval]
          have hleft : HasDerivWithinAt x₂ 1 (Iic 2) 2 := by
            have hq : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / 4) 1 (Iic 2) 2 :=
              (((hasDerivAt_pow 2 (2 : ℝ)).div_const 4).hasDerivWithinAt
                (s := Iic 2)).congr_deriv (by ring)
            refine hq.congr_of_eventuallyEq ?_ (by simp [x₂])
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)),
              self_mem_nhdsWithin] with s hs_gt hs_le
            simp [x₂, not_le.mpr (mem_Ioi.mp hs_gt), mem_Iic.mp hs_le]
          have hright : HasDerivWithinAt x₂ 1 (Ici 2) 2 := by
            refine (((hasDerivAt_id (2 : ℝ)).sub_const 1).hasDerivWithinAt).congr (fun s hs ↦ ?_)
              (by simp [x₂]; norm_num)
            rcases (mem_Ici.mp hs).eq_or_lt with rfl | hs_gt
            · simp [x₂]; norm_num
            · simp [x₂, not_le.mpr (by linarith : (0 : ℝ) < s), not_le.mpr hs_gt]
          exact (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
        · have hev : x₂ =ᶠ[𝓝 t] fun s ↦ s - 1 := by
            filter_upwards [Ioi_mem_nhds ht2_gt] with s hs
            have hs_gt2 : 2 < s := mem_Ioi.mp hs
            simp [x₂, not_le.mpr (by linarith : (0 : ℝ) < s), not_le.mpr hs_gt2]
          have hd : HasDerivAt x₂ 1 t :=
            ((hasDerivAt_id t).sub_const 1).congr_of_eventuallyEq hev
          have hval : F t (x₂ t) = 1 := by
            have hx2_eq : x₂ t = t - 1 := by simp [x₂, not_le.mpr ht0_pos, not_le.mpr ht2_gt]
            rw [hx2_eq]; dsimp only [F]
            have hge1 : 1 ≤ Real.sqrt |t - 1| := by
              rw [abs_of_nonneg (by linarith)]
              exact Real.le_sqrt_of_sq_le (by linarith)
            exact min_eq_left hge1
          exact hval ▸ hd
    have hx₂_c1 : ContDiff ℝ 1 x₂ := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t ↦ (hx₂_deriv t).differentiableAt, ?_⟩
      have hderiv_eq : deriv x₂ = fun t ↦ F t (x₂ t) := funext fun t ↦ (hx₂_deriv t).deriv
      rw [hderiv_eq]
      have hx₂_cont : Continuous x₂ :=
        Differentiable.continuous fun t ↦ (hx₂_deriv t).differentiableAt
      exact continuous_const.min (Real.continuous_sqrt.comp (continuous_abs.comp hx₂_cont))
    exact ⟨isLocallyACOnIci_of_contDiffOn hx₂_c1.contDiffOn, by simp [x₂],
      Eventually.of_forall fun t ↦ hx₂_deriv t⟩
  · intro heq
    have h2 := heq (by norm_num : (2 : ℝ) ∈ Ici 0)
    simp [x₁, x₂] at h2
    norm_num at h2

end GlobalCaratheodory

/-! ### 2. Continuous-time Opial's lemma -/

section Opial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A vector `z : H` is a **weak sequential cluster point of `x(t)` as `t → +∞`** if there exists
a sequence `seq : ℕ → ℝ` with `seq n → +∞` such that `x (seq n) ⇀ z` in `WeakSpace ℝ H`. -/
def IsWeakSeqClusterPtAtTop (x : ℝ → H) (z : H) : Prop :=
  ∃ seq : ℕ → ℝ, Tendsto seq atTop atTop ∧
    Tendsto (fun n ↦ toWeakSpace ℝ H (x (seq n))) atTop (𝓝 (toWeakSpace ℝ H z))

/-- Definitional unfolding of `IsWeakSeqClusterPtAtTop`. -/
theorem isWeakSeqClusterPtAtTop_def (x : ℝ → H) (z : H) :
    IsWeakSeqClusterPtAtTop x z =
      (∃ seq : ℕ → ℝ, Tendsto seq atTop atTop ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (seq n))) atTop (𝓝 (toWeakSpace ℝ H z))) := rfl

/-- Characterization of `IsWeakSeqClusterPtAtTop` via diverging time sequences. -/
@[simp, grind =]
theorem isWeakSeqClusterPtAtTop_iff (x : ℝ → H) (z : H) :
    IsWeakSeqClusterPtAtTop x z ↔
      ∃ seq : ℕ → ℝ, Tendsto seq atTop atTop ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (seq n))) atTop (𝓝 (toWeakSpace ℝ H z)) := Iff.rfl

/-- Inner-product characterization of `IsWeakSeqClusterPtAtTop` in a complete real Hilbert space. -/
theorem isWeakSeqClusterPtAtTop_iff_inner [CompleteSpace H] (x : ℝ → H) (z : H) :
    IsWeakSeqClusterPtAtTop x z ↔
      ∃ seq : ℕ → ℝ, Tendsto seq atTop atTop ∧
        ∀ v : H, Tendsto (fun n ↦ ⟪v, x (seq n)⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ) := by
  refine exists_congr fun seq ↦ and_congr_right fun _ ↦ ?_
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro hf v
    exact hf (innerSL ℝ v)
  · intro hv f
    let v : H := (InnerProductSpace.toDual ℝ H).symm f
    have hveq : ∀ u : H, f u = ⟪v, u⟫_ℝ := fun u ↦
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (x := u) (y := f)).symm
    simpa only [hveq] using hv v

/-- Weak sequential compactness of bounded sequences in a complete real Hilbert space. -/
private lemma exists_tendsto_toWeakSpace_subseq_of_norm_le [CompleteSpace H]
    {u : ℕ → H} {M : ℝ} (hM : 0 ≤ M) (hu : ∀ n : ℕ, ‖u n‖ ≤ M) :
    ∃ z : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  let F : ℕ → (ℕ → ℝ) := fun n m ↦ ⟪u m, u n⟫_ℝ
  let P : Set (ℕ → ℝ) := Set.pi Set.univ fun _ : ℕ ↦ Icc (-(M ^ 2)) (M ^ 2)
  have hP_comp : IsCompact P := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hF_mem : ∀ n : ℕ, F n ∈ P := fun n m _ ↦ by
    have habs : |⟪u m, u n⟫_ℝ| ≤ M ^ 2 := by
      calc |⟪u m, u n⟫_ℝ| ≤ ‖u m‖ * ‖u n‖ := abs_real_inner_le_norm _ _
        _ ≤ M * M := mul_le_mul (hu m) (hu n) (norm_nonneg _) hM
        _ = M ^ 2 := (sq M).symm
    exact abs_le.mp habs
  obtain ⟨a, _, φ, hφ, hF_tend⟩ := hP_comp.tendsto_subseq hF_mem
  have hgen : ∀ m : ℕ, Tendsto (fun k ↦ ⟪u m, u (φ k)⟫_ℝ) atTop (𝓝 (a m)) := fun m ↦
    (tendsto_pi_nhds.mp hF_tend) m
  let S₀ : Submodule ℝ H := Submodule.span ℝ (range u)
  have hspan : ∀ y ∈ S₀, ∃ l : ℝ, Tendsto (fun k ↦ ⟪y, u (φ k)⟫_ℝ) atTop (𝓝 l) := by
    intro y hy
    refine Submodule.span_induction
      (p := fun y _ ↦ ∃ l : ℝ, Tendsto (fun k ↦ ⟪y, u (φ k)⟫_ℝ) atTop (𝓝 l)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨m, rfl⟩
      exact ⟨a m, hgen m⟩
    · exact ⟨0, by simpa only [inner_zero_left] using tendsto_const_nhds⟩
    · rintro y₁ y₂ _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
      exact ⟨l₁ + l₂, by simpa only [inner_add_left] using hl₁.add hl₂⟩
    · rintro c y₁ _ ⟨l₁, hl₁⟩
      exact ⟨c * l₁, by simpa only [real_inner_smul_left] using hl₁.const_mul c⟩
  let K : Set H := closure (S₀ : Set H)
  have hK_zero : (0 : H) ∈ K := subset_closure S₀.zero_mem
  have hK_add : ∀ {w₁ w₂ : H}, w₁ ∈ K → w₂ ∈ K → w₁ + w₂ ∈ K := fun {w₁ w₂} hw₁ hw₂ ↦ by
    obtain ⟨s₁, hs₁, hlim₁⟩ := mem_closure_iff_seq_limit.mp hw₁
    obtain ⟨s₂, hs₂, hlim₂⟩ := mem_closure_iff_seq_limit.mp hw₂
    exact mem_closure_iff_seq_limit.mpr
      ⟨fun n ↦ s₁ n + s₂ n, fun n ↦ S₀.add_mem (hs₁ n) (hs₂ n), hlim₁.add hlim₂⟩
  have hK_smul : ∀ (c : ℝ) {w : H}, w ∈ K → c • w ∈ K := fun c {w} hw ↦ by
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hw
    exact mem_closure_iff_seq_limit.mpr
      ⟨fun n ↦ c • s n, fun n ↦ S₀.smul_mem c (hs n), hlim.const_smul c⟩
  have hK_lim : ∀ y ∈ K, ∃ l : ℝ, Tendsto (fun k ↦ ⟪y, u (φ k)⟫_ℝ) atTop (𝓝 l) := by
    intro y hy
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hδ : 0 < ε / (3 * (M + 1)) := div_pos hε (by positivity)
    obtain ⟨y₀, hy₀, hdist⟩ := Metric.mem_closure_iff.mp hy (ε / (3 * (M + 1))) hδ
    rw [dist_eq_norm] at hdist
    obtain ⟨l₀, hl₀⟩ := hspan y₀ hy₀
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl₀.cauchySeq (ε / 3) (by linarith)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : ⟪y, u (φ j)⟫_ℝ - ⟪y, u (φ k)⟫_ℝ =
        ⟪y - y₀, u (φ j)⟫_ℝ + (⟪y₀, u (φ j)⟫_ℝ - ⟪y₀, u (φ k)⟫_ℝ) - ⟪y - y₀, u (φ k)⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]; ring
    have hb1 : |⟪y - y₀, u (φ j)⟫_ℝ| ≤ ‖y - y₀‖ * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu (φ j)) (norm_nonneg _))
    have hb2 : |⟪y - y₀, u (φ k)⟫_ℝ| ≤ ‖y - y₀‖ * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu (φ k)) (norm_nonneg _))
    have hmul : ‖y - y₀‖ * M < ε / 3 := by
      have hM1 : (0 : ℝ) < M + 1 := by positivity
      calc ‖y - y₀‖ * M ≤ ‖y - y₀‖ * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (3 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right hdist hM1
        _ = ε / 3 := by field_simp [hM1.ne']
    have hmid : |⟪y₀, u (φ j)⟫_ℝ - ⟪y₀, u (φ k)⟫_ℝ| < ε / 3 := by
      simpa only [Real.dist_eq] using hN j hj k hk
    have htri1 := abs_sub (⟪y - y₀, u (φ j)⟫_ℝ + (⟪y₀, u (φ j)⟫_ℝ - ⟪y₀, u (φ k)⟫_ℝ))
      ⟪y - y₀, u (φ k)⟫_ℝ
    have htri2 := abs_add_le ⟪y - y₀, u (φ j)⟫_ℝ (⟪y₀, u (φ j)⟫_ℝ - ⟪y₀, u (φ k)⟫_ℝ)
    rw [h1]
    linarith
  have hproj : ∀ y : H, ∃ p ∈ K, ∀ w ∈ K, ⟪y - p, w⟫_ℝ = 0 := by
    intro y
    let D : Set ℝ := (fun w : H ↦ ‖y - w‖) '' K
    have hD_ne : D.Nonempty := ⟨‖y - 0‖, 0, hK_zero, rfl⟩
    have hD_bdd : BddBelow D := ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩
    let d : ℝ := sInf D
    have hd_nn : 0 ≤ d := le_csInf hD_ne (by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _)
    have hd_le : ∀ w ∈ K, d ≤ ‖y - w‖ := fun w hw ↦ csInf_le hD_bdd ⟨w, hw, rfl⟩
    have hex_seq : ∀ n : ℕ, ∃ w ∈ K, ‖y - w‖ < d + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨r, ⟨w, hw, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hD_ne
        (lt_add_of_pos_right d (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨w, hw, hr⟩
    choose p hp_mem hp_lt using hex_seq
    have hp_cauchy : CauchySeq p := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let δ : ℝ := min 1 (ε ^ 2 / (8 * (d + 1)))
      have hδ_pos : 0 < δ := lt_min one_pos (div_pos (sq_pos_of_pos hε) (by positivity))
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hmid_mem : (1 / 2 : ℝ) • (p m + p n) ∈ K :=
        hK_smul (1 / 2) (hK_add (hp_mem m) (hp_mem n))
      have hmid_ge : d ≤ ‖y - (1 / 2 : ℝ) • (p m + p n)‖ := hd_le _ hmid_mem
      have hpar : ‖(y - p m) + (y - p n)‖ ^ 2 + ‖(y - p m) - (y - p n)‖ ^ 2 =
          2 * ‖y - p m‖ ^ 2 + 2 * ‖y - p n‖ ^ 2 := by
        have h1 := norm_add_sq_real (y - p m) (y - p n)
        have h2 := norm_sub_sq_real (y - p m) (y - p n)
        linarith
      have hadd_eq : (y - p m) + (y - p n) = (2 : ℝ) • (y - (1 / 2 : ℝ) • (p m + p n)) := by
        module
      have hsub_eq : (y - p m) - (y - p n) = p n - p m := by abel
      have h2d : 4 * d ^ 2 ≤ ‖(y - p m) + (y - p n)‖ ^ 2 := by
        rw [hadd_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
        have hsq : d ^ 2 ≤ ‖y - (1 / 2 : ℝ) • (p m + p n)‖ ^ 2 :=
          pow_le_pow_left₀ hd_nn hmid_ge 2
        linarith
      have h1_lt : 1 < δ * (N : ℝ) := by
        have := (div_lt_iff₀ hδ_pos).mp hN
        linarith
      have hinv_m : 1 / ((m : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        nlinarith
      have hinv_n : 1 / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        nlinarith
      have hm_lt : ‖y - p m‖ < d + δ := lt_trans (hp_lt m) (by linarith)
      have hn_lt : ‖y - p n‖ < d + δ := lt_trans (hp_lt n) (by linarith)
      have hsq_m : ‖y - p m‖ ^ 2 < (d + δ) ^ 2 :=
        pow_lt_pow_left₀ hm_lt (norm_nonneg _) (by norm_num)
      have hsq_n : ‖y - p n‖ ^ 2 < (d + δ) ^ 2 :=
        pow_lt_pow_left₀ hn_lt (norm_nonneg _) (by norm_num)
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_le2 : 8 * (d + 1) * δ ≤ ε ^ 2 := by
        have hpos : (0 : ℝ) < 8 * (d + 1) := by positivity
        have h := (le_div_iff₀ hpos).mp (min_le_right 1 (ε ^ 2 / (8 * (d + 1))))
        linarith
      have hdiff_sq : ‖p m - p n‖ ^ 2 < ε ^ 2 := by
        rw [norm_sub_rev, ← hsub_eq]
        nlinarith
      nlinarith [norm_nonneg (p m - p n)]
    obtain ⟨p₀, hp₀_tend⟩ := cauchySeq_tendsto_of_complete hp_cauchy
    have hp₀_mem : p₀ ∈ K := isClosed_closure.mem_of_tendsto hp₀_tend (Eventually.of_forall hp_mem)
    have hp₀_norm : ‖y - p₀‖ = d := by
      have hnorm_tend : Tendsto (fun n ↦ ‖y - p n‖) atTop (𝓝 ‖y - p₀‖) :=
        (tendsto_const_nhds.sub hp₀_tend).norm
      have hupper : Tendsto (fun n : ℕ ↦ d + 1 / ((n : ℝ) + 1)) atTop (𝓝 d) := by
        simpa only [Function.comp_apply, add_zero, one_div] using
          (tendsto_const_nhds (x := d)).add
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      exact le_antisymm
        (le_of_tendsto_of_tendsto hnorm_tend hupper (Eventually.of_forall fun n ↦ (hp_lt n).le))
        (hd_le p₀ hp₀_mem)
    refine ⟨p₀, hp₀_mem, fun w hw ↦ ?_⟩
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖w‖ ^ 2 - 2 * t * ⟪y - p₀, w⟫_ℝ := fun t ↦ by
      have hmem_t : p₀ + t • w ∈ K := hK_add hp₀_mem (hK_smul t hw)
      have hle : ‖y - p₀‖ ≤ ‖y - (p₀ + t • w)‖ := hp₀_norm.symm ▸ hd_le _ hmem_t
      have hsq : ‖y - p₀‖ ^ 2 ≤ ‖(y - p₀) - t • w‖ ^ 2 := by
        rw [show (y - p₀) - t • w = y - (p₀ + t • w) by abel]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [norm_sub_sq_real (y - p₀) (t • w), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right] at hsq
      linarith [show 2 * (t * ⟪y - p₀, w⟫_ℝ) = 2 * t * ⟪y - p₀, w⟫_ℝ by ring]
    set c : ℝ := ⟪y - p₀, w⟫_ℝ
    have hspec := hquad (c / (‖w‖ ^ 2 + 1))
    have hden_pos : 0 < ‖w‖ ^ 2 + 1 := by positivity
    have hmul := mul_nonneg hspec (sq_nonneg (‖w‖ ^ 2 + 1))
    have hrew : ((c / (‖w‖ ^ 2 + 1)) ^ 2 * ‖w‖ ^ 2 - 2 * (c / (‖w‖ ^ 2 + 1)) * c) *
        (‖w‖ ^ 2 + 1) ^ 2 = -(c ^ 2 * (‖w‖ ^ 2 + 2)) := by
      field_simp [hden_pos.ne']; ring
    rw [hrew] at hmul
    nlinarith [sq_nonneg ‖w‖, sq_nonneg c]
  have hall : ∀ y : H, ∃ l : ℝ, Tendsto (fun k ↦ ⟪y, u (φ k)⟫_ℝ) atTop (𝓝 l) := by
    intro y
    obtain ⟨p, hpK, hp_orth⟩ := hproj y
    obtain ⟨l, hl⟩ := hK_lim p hpK
    refine ⟨l, hl.congr fun k ↦ ?_⟩
    have huK : u (φ k) ∈ K := subset_closure (Submodule.subset_span (mem_range_self (φ k)))
    have horth : ⟪y - p, u (φ k)⟫_ℝ = 0 := hp_orth (u (φ k)) huK
    rw [inner_sub_left] at horth
    linarith
  choose L hL using hall
  have hL_add : ∀ y₁ y₂ : H, L (y₁ + y₂) = L y₁ + L y₂ := fun y₁ y₂ ↦
    tendsto_nhds_unique (hL (y₁ + y₂))
      (((hL y₁).add (hL y₂)).congr fun k ↦ (inner_add_left _ _ _).symm)
  have hL_smul : ∀ (c : ℝ) (y : H), L (c • y) = c * L y := fun c y ↦
    tendsto_nhds_unique (hL (c • y))
      (((hL y).const_mul c).congr fun k ↦ (real_inner_smul_left _ _ _).symm)
  have hL_bdd : ∀ y : H, ‖L y‖ ≤ M * ‖y‖ := fun y ↦ by
    rw [Real.norm_eq_abs]
    refine le_of_tendsto (hL y).abs (Eventually.of_forall fun k ↦ ?_)
    calc |⟪y, u (φ k)⟫_ℝ| ≤ ‖y‖ * ‖u (φ k)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖y‖ * M := mul_le_mul_of_nonneg_left (hu (φ k)) (norm_nonneg _)
      _ = M * ‖y‖ := mul_comm _ _
  let f : H →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := L
        map_add' := hL_add
        map_smul' := fun c y ↦ by simpa only [RingHom.id_apply, smul_eq_mul] using hL_smul c y }
      M hL_bdd
  let z : H := (InnerProductSpace.toDual ℝ H).symm f
  have hz_inner : ∀ y : H, ⟪y, z⟫_ℝ = L y := fun y ↦ by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (x := y) (y := f)
  refine ⟨z, φ, hφ, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro g
  let y : H := (InnerProductSpace.toDual ℝ H).symm g
  have hgeq : ∀ w : H, g w = ⟪y, w⟫_ℝ := fun w ↦
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (x := w) (y := g)).symm
  simpa only [hgeq, hz_inner y] using hL y

/-- **Continuous-time Opial's lemma.**
Let `H` be a complete real Hilbert space, `S ⊆ H` be nonempty, and `x : ℝ → H` satisfy:
1. for every `xStar ∈ S`, `lim_{t → +∞} ‖x t - xStar‖` exists in `ℝ`;
2. every weak sequential cluster point of `x(t)` as `t → +∞` belongs to `S`.
Then `x(t)` converges weakly as `t → +∞` to a (unique) point `xBar ∈ S`. -/
theorem opial_weak_tendsto_atTop [CompleteSpace H] {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hlim : ∀ xStar ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 l))
    (hcluster : ∀ z : H, IsWeakSeqClusterPtAtTop x z → z ∈ S) :
    ∃ xBar ∈ S,
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xBar)) ∧
        ∀ y : H, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H y)) →
          y = xBar := by
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim x₀ hx₀
  have hexists_subseq : ∀ seq : ℕ → ℝ, Tendsto seq atTop atTop →
      ∃ z ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (seq (φ k)))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    intro seq hseq
    have hnorm_tend : Tendsto (fun n ↦ ‖x (seq n) - x₀‖) atTop (𝓝 l₀) := hl₀.comp hseq
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hnorm_tend).2 (l₀ + 1) (lt_add_one l₀))
    let B : ℝ := max (l₀ + 1) (∑ k ∈ Finset.range N, ‖x (seq k) - x₀‖)
    have hB : ∀ n : ℕ, ‖x (seq n) - x₀‖ ≤ B := fun n ↦ by
      rcases lt_or_ge n N with hn | hn
      · exact (Finset.single_le_sum (f := fun k ↦ ‖x (seq k) - x₀‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · exact (hN n hn).le.trans (le_max_left _ _)
    have hB_nn : 0 ≤ B + ‖x₀‖ := by
      have h0 : 0 ≤ B := (norm_nonneg (x (seq 0) - x₀)).trans (hB 0)
      linarith [norm_nonneg x₀]
    have hnorm_le : ∀ n : ℕ, ‖x (seq n)‖ ≤ B + ‖x₀‖ := fun n ↦ by
      have htri : ‖x (seq n)‖ ≤ ‖x (seq n) - x₀‖ + ‖x₀‖ := by
        calc ‖x (seq n)‖
          _ = ‖(x (seq n) - x₀) + x₀‖ := by abel_nf
          _ ≤ ‖x (seq n) - x₀‖ + ‖x₀‖ := norm_add_le _ _
      linarith [hB n]
    obtain ⟨z, φ, hφ, hweak⟩ :=
      exists_tendsto_toWeakSpace_subseq_of_norm_le hB_nn hnorm_le
    have hz_mem : z ∈ S := hcluster z ⟨fun k ↦ seq (φ k), hseq.comp hφ.tendsto_atTop, hweak⟩
    exact ⟨z, hz_mem, φ, hφ, hweak⟩
  have huniq_cluster : ∀ {z₁ z₂ : H}, z₁ ∈ S → z₂ ∈ S →
      IsWeakSeqClusterPtAtTop x z₁ → IsWeakSeqClusterPtAtTop x z₂ → z₁ = z₂ := by
    rintro z₁ z₂ hz₁ hz₂ ⟨seq₁, hseq₁, hw₁⟩ ⟨seq₂, hseq₂, hw₂⟩
    obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
    obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
    have hdiff : Tendsto (fun t ↦ ‖x t - z₁‖ ^ 2 - ‖x t - z₂‖ ^ 2) atTop
        (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
      (hl₁.pow 2).sub (hl₂.pow 2)
    have hid : ∀ w : H,
        ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
      intro w
      rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
      have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      linarith
    have hin₁ : Tendsto (fun n ↦ ⟪z₁ - z₂, x (seq₁ n)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₁) (innerSL ℝ (z₁ - z₂))
    have hin₂ : Tendsto (fun n ↦ ⟪z₁ - z₂, x (seq₂ n)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₂) (innerSL ℝ (z₁ - z₂))
    have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hseq₁)
        ((tendsto_const_nhds.sub (hin₁.const_mul 2)).congr fun n ↦ (hid (x (seq₁ n))).symm)
    have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hseq₂)
        ((tendsto_const_nhds.sub (hin₂.const_mul 2)).congr fun n ↦ (hid (x (seq₂ n))).symm)
    have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  obtain ⟨xBar, hxBar_S, φ₀, hφ₀, hw₀⟩ :=
    hexists_subseq (fun n : ℕ ↦ (n : ℝ)) tendsto_natCast_atTop_atTop
  have hxBar_cl : IsWeakSeqClusterPtAtTop x xBar :=
    ⟨fun k ↦ (φ₀ k : ℝ), tendsto_natCast_atTop_atTop.comp hφ₀.tendsto_atTop, hw₀⟩
  have hfull : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    rw [tendsto_iff_seq_tendsto]
    intro seq hseq
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, hz_S, τ, hτ, hw_z⟩ :=
      hexists_subseq (fun k ↦ seq (ν (σ k))) (hseq.comp hνσ.tendsto_atTop)
    have hz_cl : IsWeakSeqClusterPtAtTop x z :=
      ⟨fun k ↦ seq (ν (σ (τ k))),
        (hseq.comp hνσ.tendsto_atTop).comp hτ.tendsto_atTop, hw_z⟩
    have hzeq : z = xBar := huniq_cluster hz_S hxBar_S hz_cl hxBar_cl
    subst hzeq
    exact ⟨fun k ↦ σ (τ k),
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_z) f⟩
  refine ⟨xBar, hxBar_S, hfull, fun y hy ↦ ?_⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy hfull)

end Opial

/-! ### 3. Weighted decay criterion on `[t₀, +∞)` -/

section WeightedDecay

/-- For a nonnegative locally integrable weight `r` on `[t₀, +∞)`, divergence of the improper
integral `∫_{t₀}^T r(t) dt → +∞` is equivalent to `¬ IntegrableOn r (Ici t₀) volume`. -/
theorem tendsto_integral_atTop_iff_not_integrableOn {t₀ : ℝ} {r : ℝ → ℝ}
    (hr_nonneg : ∀ t ∈ Ici t₀, 0 ≤ r t)
    (hr_loc : ∀ T ≥ t₀, IntegrableOn r (Icc t₀ T) volume) :
    Tendsto (fun T ↦ ∫ t in t₀..T, r t) atTop atTop ↔ ¬ IntegrableOn r (Ici t₀) volume := by
  have hmono : MonotoneOn (fun T ↦ ∫ t in t₀..T, r t) (Ici t₀) := by
    intro T₁ hT₁ T₂ hT₂ hle
    exact intervalIntegral.integral_mono_interval le_rfl hT₁ hle
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hr_nonneg t ht.1.le)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT₂).mpr (hr_loc T₂ hT₂))
  constructor
  · intro hdiv hint
    let B : ℝ := ∫ t in Ici t₀, r t
    obtain ⟨T, hT_gt, hT_ge⟩ :=
      ((Filter.tendsto_atTop.mp hdiv (max B 0 + 1)).and (eventually_ge_atTop t₀)).exists
    have hle : (∫ t in t₀..T, r t) ≤ B := by
      rw [intervalIntegral.integral_of_le hT_ge]
      exact setIntegral_mono_set hint
        (ae_restrict_of_forall_mem measurableSet_Ici hr_nonneg)
        (Eventually.of_forall fun _ (ht : _ ∈ Ioc t₀ T) ↦ le_of_lt ht.1)
    linarith [le_max_left B 0]
  · intro hnot_int
    by_contra hnot_div
    rw [Filter.tendsto_atTop] at hnot_div
    push Not at hnot_div
    obtain ⟨B, hB⟩ := hnot_div
    have hub : ∀ T ≥ t₀, (∫ t in t₀..T, r t) ≤ max B 0 := by
      intro T hT
      obtain ⟨T', hT'_ge, hT'_lt⟩ := (frequently_atTop.mp hB) T
      exact (hmono hT (hT.trans hT'_ge) hT'_ge).trans (hT'_lt.le.trans (le_max_left B 0))
    apply hnot_int
    let s : ℕ → Set ℝ := fun n ↦ Icc t₀ (t₀ + (n : ℝ) + 1)
    have hcover : Ici t₀ = ⋃ n : ℕ, s n := by
      ext t
      simp only [mem_Ici, mem_iUnion, s, mem_Icc]
      refine ⟨fun ht ↦ ⟨⌊t - t₀⌋₊, ht, ?_⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
      linarith [Nat.lt_floor_add_one (t - t₀)]
    have hdir : Directed (· ⊆ ·) s := Monotone.directed_le fun i j hij ↦
      Icc_subset_Icc_right (by linarith [(Nat.cast_le (α := ℝ)).mpr hij])
    have hTn : ∀ n : ℕ, t₀ ≤ t₀ + (n : ℝ) + 1 := fun n ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmeas : AEStronglyMeasurable r (volume.restrict (Ici t₀)) := by
      rw [hcover]
      exact AEStronglyMeasurable.iUnion fun n ↦ (hr_loc _ (hTn n)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, hcover, setLIntegral_iUnion_of_directed _ hdir]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := max B 0))
    have hsn_int := hr_loc (t₀ + (n : ℝ) + 1) (hTn n)
    have hint_eq : (∫ t in s n, ‖r t‖) = ∫ t in t₀..(t₀ + (n : ℝ) + 1), r t := by
      rw [intervalIntegral.integral_of_le (hTn n), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hr_nonneg t ht.1)]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hsn_int, hint_eq]
    exact ENNReal.ofReal_le_ofReal (hub _ (hTn n))

/-- **Tail-nonnegative weighted decay criterion on complete real Hilbert spaces.**
If `r` is locally integrable on `[t₀, +∞)` with `∫_{t₀}^T r(t) dt → +∞`, `0 ≤ r(t)` on `[t₁, +∞)`
for some `t₁ ≥ t₀`, `F` is locally absolutely continuous on `[t₁, +∞)`, `r(t) ‖F(t)‖²` is
integrable on `[t₁, +∞)`, and `‖deriv F t‖ ≤ L * r t` a.e. on `[t₁, +∞)` (`L > 0`), then
`lim_{t → +∞} ‖F t‖ = 0`. -/
theorem tendsto_norm_zero_of_weighted_integral_and_deriv_le_of_tail_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t₀ t₁ : ℝ} {r : ℝ → ℝ} {F : ℝ → H} {L : ℝ} (ht₁ : t₀ ≤ t₁)
    (hr_nonneg : ∀ t ∈ Ici t₁, 0 ≤ r t) (hr_loc : ∀ T ≥ t₀, IntegrableOn r (Icc t₀ T) volume)
    (hr_div : Tendsto (fun T ↦ ∫ t in t₀..T, r t) atTop atTop) (hF_ac : IsLocallyACOnIci t₁ F)
    (hF_int : IntegrableOn (fun t ↦ r t * ‖F t‖ ^ 2) (Ici t₁) volume) (hL : 0 < L)
    (hderiv_ae : ∀ᵐ t ∂volume.restrict (Ici t₁), ‖deriv F t‖ ≤ L * r t) :
    Tendsto (fun t ↦ ‖F t‖) atTop (𝓝 0) := by
  by_contra hnot
  have hfreq : ∃ ε > 0, ∀ T : ℝ, ∃ a ≥ T, ε ≤ ‖F a‖ := by
    rw [Metric.tendsto_nhds] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    refine ⟨ε, hε, fun T ↦ ?_⟩
    obtain ⟨a, haT, haε⟩ := frequently_atTop.mp hfreq T
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at haε
    exact ⟨a, haT, haε⟩
  obtain ⟨ε, hε, hex_a⟩ := hfreq
  let δ : ℝ := ε / (2 * L)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hex_b : ∀ a ≥ t₁, ∃ b > a, ∫ u in a..b, r u = δ := by
    intro a ha
    have ha0 : t₀ ≤ a := ht₁.trans ha
    let φ : ℝ → ℝ := fun T ↦ ∫ u in a..T, r u
    have hφ_cont : ContinuousOn φ (Ici a) := by
      intro T hT
      have hTa : a ≤ T := mem_Ici.mp hT
      have hTa1 : a ≤ T + 1 := hTa.trans (lt_add_one T).le
      have hint_T : IntegrableOn r (uIcc a (T + 1)) volume := by
        rw [uIcc_of_le hTa1]
        exact (hr_loc (T + 1) (ha0.trans hTa1)).mono_set (Icc_subset_Icc ha0 le_rfl)
      have hprim := intervalIntegral.continuousOn_primitive_interval hint_T
      rw [uIcc_of_le hTa1] at hprim
      exact (hprim T ⟨hTa, (lt_add_one T).le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio (T + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one T),
          fun _ ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
    have hφ_div : Tendsto φ atTop atTop := by
      have hshift : ∀ᶠ T in atTop, φ T = (∫ u in t₀..T, r u) - ∫ u in t₀..a, r u := by
        filter_upwards [eventually_ge_atTop a] with T hT
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ha0).mpr (hr_loc a ha0))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
            ((hr_loc T (ha0.trans hT)).mono_set (Icc_subset_Icc_left ha0)))
        dsimp only [φ]; linarith
      exact (hr_div.atTop_add tendsto_const_nhds).congr' (hshift.mono fun _ h ↦ h.symm)
    obtain ⟨T_hi, hThi_gt, hThi_ge⟩ :=
      ((Filter.tendsto_atTop.mp hφ_div δ).and (eventually_ge_atTop a)).exists
    have hφ_a : φ a = 0 := by simp [φ]
    obtain ⟨b, hb_Icc, hb_eq⟩ := intermediate_value_Icc hThi_ge (hφ_cont.mono Icc_subset_Ici_self)
      ⟨by linarith, hThi_gt⟩
    exact ⟨b, lt_of_le_of_ne hb_Icc.1 fun h ↦ by subst h; linarith, hb_eq⟩
  choose nextA hnextA_ge hnextA_norm using hex_a
  choose nextB hnextB_gt hnextB_int using fun a : {x : ℝ // t₁ ≤ x} ↦ hex_b a.1 a.2
  let step : {x : ℝ // t₁ ≤ x} → {x : ℝ // t₁ ≤ x} := fun s ↦
    let a : ℝ := nextA s.1
    have ha_t1 : t₁ ≤ a := s.2.trans (hnextA_ge s.1)
    ⟨nextB ⟨a, ha_t1⟩ + 1, by linarith [hnextB_gt ⟨a, ha_t1⟩]⟩
  let state : ℕ → {x : ℝ // t₁ ≤ x} := fun k ↦ Nat.rec ⟨t₁, le_rfl⟩ (fun _ q ↦ step q) k
  let a_seq : ℕ → ℝ := fun k ↦ nextA (state k).1
  let a_sub : ℕ → {x : ℝ // t₁ ≤ x} := fun k ↦
    ⟨a_seq k, (state k).2.trans (hnextA_ge (state k).1)⟩
  let b_seq : ℕ → ℝ := fun k ↦ nextB (a_sub k)
  have ha_t1 : ∀ k, t₁ ≤ a_seq k := fun k ↦ (a_sub k).2
  have hab_lt : ∀ k, a_seq k < b_seq k := fun k ↦ hnextB_gt (a_sub k)
  have hb_lt_next : ∀ k, b_seq k + 1 ≤ a_seq (k + 1) := fun k ↦ hnextA_ge (b_seq k + 1)
  have ha_norm : ∀ k, ε ≤ ‖F (a_seq k)‖ := fun k ↦ hnextA_norm (state k).1
  have hab_int : ∀ k, ∫ u in a_seq k..b_seq k, r u = δ := fun k ↦ hnextB_int (a_sub k)
  have hmono_a : StrictMono a_seq := strictMono_nat_of_lt_succ fun k ↦ by
    linarith [hab_lt k, hb_lt_next k]
  let g : ℝ → ℝ := fun u ↦ r u * ‖F u‖ ^ 2
  have hg_nonneg : ∀ u ∈ Ici t₁, 0 ≤ g u := fun u hu ↦ mul_nonneg (hr_nonneg u hu) (sq_nonneg _)
  have hblock_lb : ∀ k : ℕ, ε ^ 3 / (8 * L) ≤ ∫ u in Ioc (a_seq k) (b_seq k), g u := by
    intro k
    have hk_t1 : t₁ ≤ a_seq k := ha_t1 k
    have hk_t0 : t₀ ≤ a_seq k := ht₁.trans hk_t1
    have hk_le : a_seq k ≤ b_seq k := (hab_lt k).le
    have hnorm_ge : ∀ t ∈ Icc (a_seq k) (b_seq k), ε / 2 ≤ ‖F t‖ := by
      intro t ht
      have ht_t1 : t₁ ≤ t := hk_t1.trans ht.1
      have ht_t0 : t₀ ≤ t := ht₁.trans ht_t1
      have hdiff_eq : F t - F (a_seq k) = ∫ u in a_seq k..t, deriv F u := by
        have h1 := hF_ac.eq_add_intervalIntegral ht_t1
        have h2 := hF_ac.eq_add_intervalIntegral hk_t1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hk_t1).mpr
            (hF_ac.locallyIntegrableOn_deriv hk_t1))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hF_ac.locallyIntegrableOn_deriv ht_t1).mono_set (Icc_subset_Icc_left hk_t1)))
        rw [h1, h2, ← hadd]; abel
      have hd_ii : IntervalIntegrable (fun u ↦ ‖deriv F u‖) volume (a_seq k) t :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hF_ac.locallyIntegrableOn_deriv ht_t1).mono_set (Icc_subset_Icc_left hk_t1))).norm
      have hr_ii : IntervalIntegrable (fun u ↦ L * r u) volume (a_seq k) t :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hr_loc t ht_t0).mono_set (Icc_subset_Icc_left hk_t0))).const_mul L
      have hr_ab_ii : IntervalIntegrable r volume (a_seq k) (b_seq k) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hk_le).mpr
          ((hr_loc (b_seq k) (hk_t0.trans hk_le)).mono_set (Icc_subset_Icc_left hk_t0))
      have hd_le_Lr : ∀ᵐ u ∂volume.restrict (Icc (a_seq k) t), ‖deriv F u‖ ≤ L * r u :=
        ae_restrict_of_ae_restrict_of_subset (fun _ hu ↦ hk_t1.trans hu.1) hderiv_ae
      have hnorm_diff : ‖F t - F (a_seq k)‖ ≤ ε / 2 := by
        calc ‖F t - F (a_seq k)‖
          _ = ‖∫ u in a_seq k..t, deriv F u‖ := by rw [hdiff_eq]
          _ ≤ ∫ u in a_seq k..t, ‖deriv F u‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ u in a_seq k..t, L * r u :=
              intervalIntegral.integral_mono_ae_restrict ht.1 hd_ii hr_ii hd_le_Lr
          _ = L * ∫ u in a_seq k..t, r u := intervalIntegral.integral_const_mul L _
          _ ≤ L * ∫ u in a_seq k..b_seq k, r u :=
              mul_le_mul_of_nonneg_left
                (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
                  (ae_restrict_of_forall_mem measurableSet_Ioc
                    fun u hu ↦ hr_nonneg u (hk_t1.trans hu.1.le)) hr_ab_ii) hL.le
          _ = L * δ := by rw [hab_int k]
          _ = ε / 2 := by dsimp only [δ]; field_simp [hL.ne']
      have htri : ‖F (a_seq k)‖ ≤ ‖F t‖ + ‖F t - F (a_seq k)‖ := by
        calc ‖F (a_seq k)‖ = ‖F t - (F t - F (a_seq k))‖ := by abel_nf
          _ ≤ ‖F t‖ + ‖F t - F (a_seq k)‖ := norm_sub_le _ _
      linarith [ha_norm k]
    have hg_ii : IntervalIntegrable g volume (a_seq k) (b_seq k) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hk_le).mpr
        (hF_int.mono_set fun _ hu ↦ hk_t1.trans hu.1)
    have hr_const_ii :
        IntervalIntegrable (fun u ↦ (ε / 2) ^ 2 * r u) volume (a_seq k) (b_seq k) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hk_le).mpr
        ((hr_loc (b_seq k) (hk_t0.trans hk_le)).mono_set (Icc_subset_Icc_left hk_t0))).const_mul _
    have hint_ge : (∫ u in a_seq k..b_seq k, (ε / 2) ^ 2 * r u) ≤ ∫ u in a_seq k..b_seq k, g u := by
      refine intervalIntegral.integral_mono_on hk_le hr_const_ii hg_ii fun u hu ↦ ?_
      have hfn : (ε / 2) ^ 2 ≤ ‖F u‖ ^ 2 := by nlinarith [hnorm_ge u hu, norm_nonneg (F u)]
      have hrp : 0 ≤ r u := hr_nonneg u (hk_t1.trans hu.1)
      dsimp only [g]; nlinarith
    have hlhs_val : (∫ u in a_seq k..b_seq k, (ε / 2) ^ 2 * r u) = ε ^ 3 / (8 * L) := by
      rw [intervalIntegral.integral_const_mul, hab_int k]; dsimp only [δ]; field_simp [hL.ne']; ring
    rw [← intervalIntegral.integral_of_le hk_le]; linarith
  have hdisj :
      Pairwise fun i j : ℕ ↦ Disjoint (Ioc (a_seq i) (b_seq i)) (Ioc (a_seq j) (b_seq j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun u hui huj ↦ ?_
    have h2 : a_seq (i + 1) ≤ a_seq j := hmono_a.monotone (Nat.succ_le_of_lt hlt)
    linarith [hb_lt_next i, hui.2, huj.1]
  let C_int : ℝ := ∫ u in Ici t₁, g u
  let c_step : ℝ := ε ^ 3 / (8 * L)
  have hc_pos : 0 < c_step := by dsimp only [c_step]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C_int / c_step)
  have hsum_le : (N : ℝ) * c_step ≤ C_int := by
    calc (N : ℝ) * c_step
      _ = ∑ _k ∈ Finset.range N, c_step := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∫ u in Ioc (a_seq k) (b_seq k), g u :=
          Finset.sum_le_sum fun k _ ↦ hblock_lb k
      _ = ∫ u in ⋃ k ∈ Finset.range N, Ioc (a_seq k) (b_seq k), g u :=
          (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
            (fun _ _ _ _ hij ↦ hdisj hij)
            (fun k _ ↦ hF_int.mono_set fun _ hu ↦ (ha_t1 k).trans hu.1.le)).symm
      _ ≤ C_int := by
          refine setIntegral_mono_set hF_int (ae_restrict_of_forall_mem measurableSet_Ici hg_nonneg)
            (Eventually.of_forall fun u hu ↦ ?_)
          simp only [mem_iUnion, mem_Ioc] at hu
          obtain ⟨k, _, hk1, _⟩ := hu
          exact (ha_t1 k).trans hk1.le
  linarith [(div_lt_iff₀ hc_pos).mp hN]

/-- **Weighted decay criterion on complete real Hilbert spaces.**
Let `r : ℝ → ℝ` be positive and locally integrable on `[t₀, +∞)` with `∫_{t₀}^{+∞} r(t) dt = +∞`,
and let `F : ℝ → H` be locally absolutely continuous on `[t₀, +∞)`. If
`∫_{t₀}^{+∞} r(t) ‖F(t)‖² dt < +∞` and `‖deriv F t‖ ≤ L * r t` for a.e. `t ≥ t₁` (for some
`t₁ ≥ t₀` and `L > 0`), then `lim_{t → +∞} ‖F t‖ = 0`. -/
theorem tendsto_norm_zero_of_weighted_integral_and_deriv_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t₀ : ℝ} {r : ℝ → ℝ} {F : ℝ → H} (hr_pos : ∀ t ∈ Ici t₀, 0 < r t)
    (hr_loc : ∀ T ≥ t₀, IntegrableOn r (Icc t₀ T) volume)
    (hr_div : Tendsto (fun T ↦ ∫ t in t₀..T, r t) atTop atTop) (hF_ac : IsLocallyACOnIci t₀ F)
    (hF_int : IntegrableOn (fun t ↦ r t * ‖F t‖ ^ 2) (Ici t₀) volume)
    (hF_deriv : ∃ t₁ ≥ t₀, ∃ L > 0, ∀ᵐ t ∂volume.restrict (Ici t₁), ‖deriv F t‖ ≤ L * r t) :
    Tendsto (fun t ↦ ‖F t‖) atTop (𝓝 0) := by
  obtain ⟨t₁, ht₁, L, hL, hderiv_ae⟩ := hF_deriv
  exact tendsto_norm_zero_of_weighted_integral_and_deriv_le_of_tail_nonneg ht₁
    (fun t ht ↦ (hr_pos t (ht₁.trans ht)).le) hr_loc hr_div (hF_ac.mono ht₁)
    (hF_int.mono_set (Ici_subset_Ici.mpr ht₁)) hL hderiv_ae

/-- Vector-limit corollary of `tendsto_norm_zero_of_weighted_integral_and_deriv_le`. -/
theorem tendsto_zero_of_weighted_integral_and_deriv_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t₀ : ℝ} {r : ℝ → ℝ} {F : ℝ → H} (hr_pos : ∀ t ∈ Ici t₀, 0 < r t)
    (hr_loc : ∀ T ≥ t₀, IntegrableOn r (Icc t₀ T) volume)
    (hr_div : Tendsto (fun T ↦ ∫ t in t₀..T, r t) atTop atTop) (hF_ac : IsLocallyACOnIci t₀ F)
    (hF_int : IntegrableOn (fun t ↦ r t * ‖F t‖ ^ 2) (Ici t₀) volume)
    (hF_deriv : ∃ t₁ ≥ t₀, ∃ L > 0, ∀ᵐ t ∂volume.restrict (Ici t₁), ‖deriv F t‖ ≤ L * r t) :
    Tendsto F atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_norm_zero_of_weighted_integral_and_deriv_le hr_pos hr_loc hr_div hF_ac hF_int hF_deriv)

/-- Formulation of the weighted decay criterion accepting `¬ IntegrableOn r (Ici t₀) volume`. -/
theorem tendsto_norm_zero_of_weighted_integral_and_not_integrableOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t₀ : ℝ} {r : ℝ → ℝ} {F : ℝ → H} (hr_pos : ∀ t ∈ Ici t₀, 0 < r t)
    (hr_loc : ∀ T ≥ t₀, IntegrableOn r (Icc t₀ T) volume)
    (hr_not_int : ¬ IntegrableOn r (Ici t₀) volume) (hF_ac : IsLocallyACOnIci t₀ F)
    (hF_int : IntegrableOn (fun t ↦ r t * ‖F t‖ ^ 2) (Ici t₀) volume)
    (hF_deriv : ∃ t₁ ≥ t₀, ∃ L > 0, ∀ᵐ t ∂volume.restrict (Ici t₁), ‖deriv F t‖ ≤ L * r t) :
    Tendsto (fun t ↦ ‖F t‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_weighted_integral_and_deriv_le hr_pos hr_loc
    ((tendsto_integral_atTop_iff_not_integrableOn (fun t ht ↦ (hr_pos t ht).le) hr_loc).mpr
      hr_not_int)
    hF_ac hF_int hF_deriv

end WeightedDecay

end Papers.arxiv_2609_02479
