module

/-
Source paper attribution (adapted work):
- Title: Constructal Evolution as a Nonsmooth Dynamical System:
  Stability and Selection of Flow Architectures
- Author: Pascal Stiefenhofer (Newcastle University, United Kingdom)
- Copyright: Copyright (c) 2026 Pascal Stiefenhofer
- Source: https://arxiv.org/abs/2603.06705 (arXiv:2603.06705v1)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
- Modifications: Adapted into a Lean 4 formalization and disproof suite;
  no endorsement by the original author is implied.
-/

public import Papers.arxiv_2603_06705.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Formal Disproofs of Theorem 2.17 and Proposition 2.22(ii)

This module constructs a smooth-interior, boundary-regularized 2D resistance-driven Filippov
system on the compact convex rectangle $K = [1, 2] \times [-1, 1] \subset \mathbb{R}^2$ satisfying
**every** standing and local assumption of Section 2 (`IsFiniteArchitecture`, `Convex`,
`IsFilippovRegularOn`, `IsViableOn`, `HasConstructalDissipation`, `IsResistanceDrivenAdjustment`,
`HasUniformResistanceCurvature`, and `IsMetricRegular`), yet admitting three distinct boundary
equilibria $(2, -1/2)$, $(2, 0)$, and $(2, 1/2)$ in $K$.

Consequently:
* **Theorem 2.17 (`thm:global_contraction`, `paper_00-5.tex:1252-1270`) is false**: constant
  Filippov solutions at $(2, -1/2)$ and $(2, 1/2)$ maintain $\|x_1(t) - x_2(t)\| = 1$ for all
  $t \ge 0$, refuting incremental exponential decay
  (`not_global_incremental_exponential_stability`).
* **Proposition 2.22(ii) (`prop:resistance_convergence`, `paper_00-5.tex:1922`) is false**:
  equilibria $(2, 0)$ and $(2, 1/2)$ have distinct resistances $\frac{1}{2} \neq \frac{5}{8}$,
  refuting convergence of $\mathcal{R}(x(t))$ to a single common equilibrium value across all
  admissible trajectories (`not_universal_equilibrium_resistance_limit`).

## Main declarations

* `Papers.arxiv_2603_06705.boundaryRectArch`
* `Papers.arxiv_2603_06705.shiftedQuadResistance`
* `Papers.arxiv_2603_06705.boundarySlideField`
* `Papers.arxiv_2603_06705.joint_assumptions_boundaryRect`
* `Papers.arxiv_2603_06705.three_equilibria_boundarySlideField`
* `Papers.arxiv_2603_06705.not_global_incremental_exponential_stability`
* `Papers.arxiv_2603_06705.not_universal_equilibrium_resistance_limit`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_06705

open scoped InnerProductSpace Matrix Pointwise Topology NNReal
open Filter MeasureTheory Metric Set

/-- Compact convex admissible rectangle $K = [1, 2] \times [-1, 1] \subset \mathbb{R}^2$. -/
def boundaryRectArch : Set (ArchSpace 2) :=
  {x | x 0 ∈ Set.Icc (1 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Shifted smooth strongly convex quadratic resistance
$\mathcal{R}(x) = \frac{1}{2}((x_0 - 3)^2 + x_1^2)$ on $\mathbb{R}^2$ ($\lambda = 1$). -/
def shiftedQuadResistance (x : ArchSpace 2) : ℝ :=
  (1 / 2 : ℝ) * ((x 0 - 3) ^ 2 + (x 1) ^ 2)

/-- Polynomial off-diagonal mobility entry $\psi(s) = 2s - \frac{2}{9}s(1 - 4s^2)^2$. -/
def offDiagPoly (s : ℝ) : ℝ :=
  2 * s - (2 / 9 : ℝ) * s * (1 - 4 * s ^ 2) ^ 2

/-- Clamped off-diagonal mobility entry equal to `offDiagPoly s` on $[-1, 1]$ and globally
Lipschitz on $\mathbb{R}$. -/
def clampedOffDiag (s : ℝ) : ℝ :=
  offDiagPoly (max (-2) (min 2 s))

/-- Symmetric positive-definite state-dependent mobility matrix
$M(x) = \begin{pmatrix} 10 & \psi(x_1) \\ \psi(x_1) & 2 \end{pmatrix} \succeq I_2$ on $K$. -/
def polyMobilityMat (x : ArchSpace 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(10 : ℝ), clampedOffDiag (x 1); clampedOffDiag (x 1), 2]

/-- Smooth resistance-driven velocity $f(x) = -M(x) \nabla \mathcal{R}(x)$ on $\mathbb{R}^2$. -/
def polyInteriorVec (x : ArchSpace 2) : ArchSpace 2 :=
  -Matrix.toEuclideanCLM (𝕜 := ℝ) (polyMobilityMat x) (WithLp.toLp 2 ![x 0 - 3, x 1])

/-- Autonomous Filippov inclusion on $K = [1, 2] \times [-1, 1]$ combining interior gradient-type
drift with right-boundary normal-cone convexification at $x_0 = 2$. -/
def boundarySlideField (x : ArchSpace 2) : Set (ArchSpace 2) :=
  if x 0 < 2 then {polyInteriorVec x}
  else {v : ArchSpace 2 | v 0 ∈ Set.Icc 0 (polyInteriorVec x 0) ∧ v 1 = polyInteriorVec x 1}

/-- Continuous nonnegative Constructal dissipation residual on $K = [1, 2] \times [-1, 1]$. -/
def boundarySlidePsi (x : ArchSpace 2) : ℝ :=
  (2 - x 0) ^ 2 + (2 / 9 : ℝ) * (x 1) ^ 2 * (1 - 4 * (x 1) ^ 2) ^ 2

/-- Lower boundary equilibrium $(2, -1/2) \in K$. -/
def boundaryEqNeg : ArchSpace 2 := WithLp.toLp 2 ![(2 : ℝ), -(1 / 2 : ℝ)]

/-- Central boundary equilibrium $(2, 0) \in K$. -/
def boundaryEqZero : ArchSpace 2 := WithLp.toLp 2 ![(2 : ℝ), 0]

/-- Upper boundary equilibrium $(2, 1/2) \in K$. -/
def boundaryEqPos : ArchSpace 2 := WithLp.toLp 2 ![(2 : ℝ), (1 / 2 : ℝ)]

private lemma contDiff_shiftedQuadResistance : ContDiff ℝ 2 shiftedQuadResistance := by
  let p0 : ArchSpace 2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : ArchSpace 2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : ContDiff ℝ 2 p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 2 p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  change ContDiff ℝ 2 (fun x : ArchSpace 2 ↦ (1 / 2 : ℝ) * ((p0 x - 3) ^ 2 + (p1 x) ^ 2))
  exact contDiff_const.mul (((hp0.sub contDiff_const).pow 2).add (hp1.pow 2))

private lemma continuous_boundarySlidePsi : Continuous boundarySlidePsi := by
  let p0 : ArchSpace 2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : ArchSpace 2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : Continuous p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 : Continuous p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  change Continuous (fun x : ArchSpace 2 ↦
    (2 - p0 x) ^ 2 + (2 / 9 : ℝ) * (p1 x) ^ 2 * (1 - 4 * (p1 x) ^ 2) ^ 2)
  exact ((continuous_const.sub hp0).pow 2).add
    ((continuous_const.mul (hp1.pow 2)).mul
      ((continuous_const.sub (continuous_const.mul (hp1.pow 2))).pow 2))

private lemma clampedOffDiag_eq_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    clampedOffDiag s = offDiagPoly s := by
  have h1 : min 2 s = s := min_eq_right (by linarith [hs.2])
  have h2 : max (-2) s = s := max_eq_right (by linarith [hs.1])
  simp [clampedOffDiag, h1, h2]

private lemma abs_offDiagPoly_le_two {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    |offDiagPoly s| ≤ 2 := by
  have hs_sq : 0 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 := ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
  have hfac_bds : (0 : ℝ) ≤ 2 - (2 / 9 : ℝ) * (1 - 4 * s ^ 2) ^ 2 ∧
      2 - (2 / 9 : ℝ) * (1 - 4 * s ^ 2) ^ 2 ≤ 2 := by
    have h9 : (1 - 4 * s ^ 2) ^ 2 ≤ 9 := by nlinarith [hs_sq.1, hs_sq.2]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (1 - 4 * s ^ 2)]⟩
  have heq : offDiagPoly s = s * (2 - (2 / 9 : ℝ) * (1 - 4 * s ^ 2) ^ 2) := by
    dsimp [offDiagPoly]
    ring
  rw [heq, abs_mul, abs_of_nonneg hfac_bds.1]
  have habs_s : |s| ≤ 1 := abs_le.mpr hs
  nlinarith [abs_nonneg s]

private lemma abs_coord_le_norm2 (v : ArchSpace 2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_right]
      positivity
    · simp only [Fin.mk_one, Fin.isValue, Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_left]
      positivity
  nlinarith [abs_nonneg (v i), norm_nonneg v, sq_abs (v i)]

private lemma lipschitzWith_clampedOffDiag :
    ∃ K_lip : ℝ≥0, LipschitzWith K_lip clampedOffDiag := by
  have hpoly_lip : ∀ a b : ℝ, a ∈ Set.Icc (-2 : ℝ) 2 → b ∈ Set.Icc (-2 : ℝ) 2 →
      |offDiagPoly a - offDiagPoly b| ≤ 300 * |a - b| := fun a b ha hb ↦ by
    let Q : ℝ := 2 - (2 / 9 : ℝ) * (1 - 8 * (a ^ 2 + a * b + b ^ 2) +
      16 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4))
    have hfac : offDiagPoly a - offDiagPoly b = Q * (a - b) := by
      dsimp [offDiagPoly, Q]
      ring
    have ha2 : a ^ 2 ≤ 4 := by nlinarith [ha.1, ha.2]
    have hb2 : b ^ 2 ≤ 4 := by nlinarith [hb.1, hb.2]
    have hab_abs : |a * b| ≤ 4 := by
      have h1 : |a| ≤ 2 := abs_le.mpr ha
      have h2 : |b| ≤ 2 := abs_le.mpr hb
      rw [abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg b]
    have hQ_le : |Q| ≤ 300 := by
      rw [abs_le]
      dsimp [Q]
      have ha4 : a ^ 4 ≤ 16 := by nlinarith [sq_nonneg a]
      have hb4 : b ^ 4 ≤ 16 := by nlinarith [sq_nonneg b]
      have hab_bd : -4 ≤ a * b ∧ a * b ≤ 4 := abs_le.mp hab_abs
      have ha3b : -16 ≤ a ^ 3 * b ∧ a ^ 3 * b ≤ 16 := by
        have hsq : a ^ 2 * (a * b) = a ^ 3 * b := by ring
        exact ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
      have hab3 : -16 ≤ a * b ^ 3 ∧ a * b ^ 3 ≤ 16 := by
        have hsq : b ^ 2 * (a * b) = a * b ^ 3 := by ring
        exact ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    rw [hfac, abs_mul]
    exact mul_le_mul_of_nonneg_right hQ_le (abs_nonneg _)
  refine ⟨300, LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  set c₁ := max (-2) (min 2 s₁)
  set c₂ := max (-2) (min 2 s₂)
  have hc₁ : c₁ ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hc₂ : c₂ ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_lip : |c₁ - c₂| ≤ |s₁ - s₂| := by
    have hd1 : s₁ - s₂ ≤ |s₁ - s₂| := le_abs_self _
    have hd2 : s₂ - s₁ ≤ |s₁ - s₂| := abs_sub_comm s₁ s₂ ▸ le_abs_self _
    simp only [c₁, c₂, max_def, min_def]
    rw [abs_le]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  calc |clampedOffDiag s₁ - clampedOffDiag s₂|
      = |offDiagPoly c₁ - offDiagPoly c₂| := rfl
    _ ≤ 300 * |c₁ - c₂| := hpoly_lip c₁ c₂ hc₁ hc₂
    _ ≤ (300 : ℝ≥0) * |s₁ - s₂| := by
        change 300 * |c₁ - c₂| ≤ 300 * |s₁ - s₂|
        linarith

private lemma polyInteriorVec_coords {x : ArchSpace 2} (hx : x ∈ boundaryRectArch) :
    polyInteriorVec x 0 = 10 * (3 - x 0) - offDiagPoly (x 1) * x 1 ∧
    polyInteriorVec x 1 = offDiagPoly (x 1) * (3 - x 0) - 2 * x 1 := by
  have hclamp : clampedOffDiag (x 1) = offDiagPoly (x 1) := clampedOffDiag_eq_of_mem_Icc hx.2
  constructor <;>
    simp [polyInteriorVec, polyMobilityMat, hclamp] <;>
    ring

private lemma polyInteriorVec_first_ge_eight {x : ArchSpace 2} (hx : x ∈ boundaryRectArch) :
    8 ≤ polyInteriorVec x 0 := by
  obtain ⟨hv0, _⟩ := polyInteriorVec_coords hx
  have habs := abs_offDiagPoly_le_two hx.2
  have hprod : offDiagPoly (x 1) * x 1 ≤ 2 := by
    have h1 : |offDiagPoly (x 1) * x 1| ≤ 2 * 1 := by
      rw [abs_mul]
      exact mul_le_mul habs (abs_le.mpr hx.2) (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp h1).2]
  have hx0_le : x 0 ≤ 2 := hx.1.2
  linarith

private lemma second_coord_step_mem_Icc {s u t : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 20)) :
    s + t * (offDiagPoly s * u - 2 * s) ∈ Set.Icc (-1 : ℝ) 1 := by
  have h_end : ∀ w : ℝ, w ∈ Set.Icc (0 : ℝ) 1 →
      w + (1 / 20 : ℝ) * (offDiagPoly w * u - 2 * w) ≤ 1 := fun w hw ↦ by
    have hw_sq : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    have hfac_nn : 0 ≤ 2 - (2 / 9 : ℝ) * (1 - 4 * w ^ 2) ^ 2 := by
      have h9 : (1 - 4 * w ^ 2) ^ 2 ≤ 9 := by nlinarith [sq_nonneg w, hw_sq]
      nlinarith
    have hu_le : offDiagPoly w * u ≤ offDiagPoly w * 2 := by
      have heq : offDiagPoly w = w * (2 - (2 / 9 : ℝ) * (1 - 4 * w ^ 2) ^ 2) := by
        dsimp [offDiagPoly]; ring
      rw [heq]
      have hwnn : 0 ≤ w * (2 - (2 / 9 : ℝ) * (1 - 4 * w ^ 2) ^ 2) := mul_nonneg hw.1 hfac_nn
      exact mul_le_mul_of_nonneg_left hu.2 hwnn
    have h1 : w + (1 / 20 : ℝ) * (offDiagPoly w * u - 2 * w) ≤
        (11 / 10 : ℝ) * w - (1 / 45 : ℝ) * w * (1 - 4 * w ^ 2) ^ 2 := by
      dsimp [offDiagPoly] at hu_le ⊢
      linarith
    by_cases hw9 : w ≤ 9 / 10
    · have hnn : 0 ≤ (1 / 45 : ℝ) * w * (1 - 4 * w ^ 2) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hw.1) (sq_nonneg _)
      linarith
    · push Not at hw9
      have hsq5 : 5 ≤ (1 - 4 * w ^ 2) ^ 2 := by
        have hw2 : (81 / 100 : ℝ) ≤ w ^ 2 := by nlinarith
        have h4w : (56 / 25 : ℝ) ≤ 4 * w ^ 2 - 1 := by linarith
        nlinarith
      nlinarith [hw.2]
  have h_end_both : s + (1 / 20 : ℝ) * (offDiagPoly s * u - 2 * s) ∈ Set.Icc (-1 : ℝ) 1 := by
    by_cases hs0 : 0 ≤ s
    · refine ⟨?_, h_end s ⟨hs0, hs.2⟩⟩
      have habs := abs_offDiagPoly_le_two hs
      have hlow : -4 ≤ offDiagPoly s * u := by
        have h1 : -2 ≤ offDiagPoly s := (abs_le.mp habs).1
        nlinarith [hu.1, hu.2]
      linarith [hs.2]
    · push Not at hs0
      have hneg_mem : -s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.1]⟩
      have hodd : offDiagPoly (-s) = -offDiagPoly s := by dsimp [offDiagPoly]; ring
      have htop := h_end (-s) hneg_mem
      rw [hodd] at htop
      have habs := abs_offDiagPoly_le_two hs
      have hhigh : offDiagPoly s * u ≤ 4 := by
        have h1 : offDiagPoly s ≤ 2 := (abs_le.mp habs).2
        nlinarith [hu.1, hu.2]
      exact ⟨by linarith, by linarith [hs.1]⟩
  have hconv_step : s + t * (offDiagPoly s * u - 2 * s) =
      (1 - 20 * t) * s + (20 * t) * (s + (1 / 20 : ℝ) * (offDiagPoly s * u - 2 * s)) := by ring
  rw [hconv_step]
  exact ⟨by nlinarith [hs.1, h_end_both.1, ht.1, ht.2],
    by nlinarith [hs.2, h_end_both.2, ht.1, ht.2]⟩

private lemma hasStrictFDerivAt_shiftedQuadResistance (x : ArchSpace 2) :
    HasStrictFDerivAt shiftedQuadResistance
      (innerSL ℝ (WithLp.toLp 2 ![x 0 - 3, x 1])) x := by
  let p0 : ArchSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : ArchSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : HasStrictFDerivAt (fun y : ArchSpace 2 ↦ y 0 - 3) p0 x :=
    p0.hasStrictFDerivAt.sub_const 3
  have hp1 : HasStrictFDerivAt (fun y : ArchSpace 2 ↦ y 1) p1 x := p1.hasStrictFDerivAt
  have hsum : HasStrictFDerivAt (fun y : ArchSpace 2 ↦ (y 0 - 3) ^ 2 + (y 1) ^ 2)
      (((2 : ℕ) • (x 0 - 3) ^ (2 - 1)) • p0 + ((2 : ℕ) • (x 1) ^ (2 - 1)) • p1) x := by
    have hadd := (hp0.pow 2).add (hp1.pow 2)
    have hf_eq : (fun y : ArchSpace 2 ↦ (y 0 - 3) ^ 2 + (y 1) ^ 2) =
        ((fun y : ArchSpace 2 ↦ (y 0 - 3) ^ 2) + (fun y : ArchSpace 2 ↦ (y 1) ^ 2)) := rfl
    rwa [hf_eq]
  have h1 := hsum.const_mul (1 / 2 : ℝ)
  have hfun : shiftedQuadResistance =
      fun y : ArchSpace 2 ↦ (1 / 2 : ℝ) * ((y 0 - 3) ^ 2 + (y 1) ^ 2) := rfl
  rw [hfun]
  refine h1.congr_fderiv ?_
  ext v
  rw [innerSL_apply_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_two, p0, p1, PiLp.proj_apply]
  ring

/-- Joint non-vacuity of **all** standing and local Section 2 assumptions on the 2D boundary
sliding system (`boundaryRectArch`, `boundarySlideField`, `shiftedQuadResistance`,
`polyMobilityMat`, identity metric `W ≡ I_2`). -/
theorem joint_assumptions_boundaryRect :
    IsFiniteArchitecture boundaryRectArch ∧
    Convex ℝ boundaryRectArch ∧
    (interior boundaryRectArch).Nonempty ∧
    IsFilippovRegularOn boundaryRectArch boundarySlideField ∧
    IsViableOn boundaryRectArch boundarySlideField ∧
    HasConstructalDissipation boundaryRectArch boundarySlideField
      shiftedQuadResistance (1 / 2) boundarySlidePsi ∧
    IsResistanceDrivenAdjustment boundaryRectArch boundarySlideField
      shiftedQuadResistance polyMobilityMat 1 ∧
    HasUniformResistanceCurvature boundaryRectArch shiftedQuadResistance 1 ∧
    IsMetricRegular boundaryRectArch boundarySlideField (fun _ ↦ 1) 1 1 := by
  have hK_closed : IsClosed boundaryRectArch := by
    have heq : boundaryRectArch =
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Icc 1 2) ∩
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Icc (-1) 1) := rfl
    rw [heq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
  have hK_sub : boundaryRectArch ⊆ Metric.closedBall 0 3 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 5 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    nlinarith [norm_nonneg x]
  have hK_fin : IsFiniteArchitecture boundaryRectArch :=
    ⟨⟨boundaryEqZero, by simp [boundaryRectArch, boundaryEqZero]⟩,
      IsCompact.of_isClosed_subset (isCompact_closedBall 0 3) hK_closed hK_sub⟩
  have hK_conv : Convex ℝ boundaryRectArch := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      nlinarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2, hx.2.1, hx.2.2, hy.2.1, hy.2.2]
  have hK_int : (interior boundaryRectArch).Nonempty := by
    refine ⟨WithLp.toLp 2 ![(3 / 2 : ℝ), 0], mem_interior_iff_mem_nhds.mpr ?_⟩
    rw [Metric.mem_nhds_iff]
    refine ⟨1 / 4, by norm_num, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h0 : |y 0 - 3 / 2| < 1 / 4 := by
      have hle : |y 0 - 3 / 2| ≤ ‖y - WithLp.toLp 2 ![(3 / 2 : ℝ), 0]‖ := by
        simpa [PiLp.sub_apply] using
          abs_coord_le_norm2 (y - WithLp.toLp 2 ![(3 / 2 : ℝ), 0]) 0
      exact hle.trans_lt hy
    have h1 : |y 1| < 1 / 4 := by
      have hle : |y 1| ≤ ‖y - WithLp.toLp 2 ![(3 / 2 : ℝ), 0]‖ := by
        simpa [PiLp.sub_apply] using
          abs_coord_le_norm2 (y - WithLp.toLp 2 ![(3 / 2 : ℝ), 0]) 1
      exact hle.trans_lt hy
    obtain ⟨h0l, h0r⟩ := abs_lt.mp h0
    obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨K_lip, hLip_clamp⟩ := lipschitzWith_clampedOffDiag
  have hM_lip : LipschitzWith K_lip
      (fun x : ArchSpace 2 ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (polyMobilityMat x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm]
    let c : ℝ := clampedOffDiag (x 1) - clampedOffDiag (y 1)
    have hdiff_op : Matrix.toEuclideanCLM (𝕜 := ℝ) (polyMobilityMat x) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (polyMobilityMat y) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) !![(0 : ℝ), c; c, 0] := by
      rw [← map_sub]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [polyMobilityMat, c]
    rw [hdiff_op]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) !![(0 : ℝ), c; c, 0] v‖ = |c| * ‖v‖ := by
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) !![(0 : ℝ), c; c, 0] v‖ ^ 2 =
          (|c| * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, sq_abs, EuclideanSpace.norm_sq_eq]
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) !![(0 : ℝ), c; c, 0] v),
        mul_nonneg (abs_nonneg c) (norm_nonneg v)]
    rw [hv_norm]
    have hc_le : |c| ≤ (K_lip : ℝ) * dist x y := by
      calc |c| ≤ (K_lip : ℝ) * |x 1 - y 1| := by
            simpa [c, Real.dist_eq] using hLip_clamp.dist_le_mul (x 1) (y 1)
        _ ≤ (K_lip : ℝ) * dist x y := by
            gcongr
            rw [dist_eq_norm]
            simpa [PiLp.sub_apply] using abs_coord_le_norm2 (x - y) 1
    exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg v)
  have hvec_cont : Continuous polyInteriorVec := by
    have h1 : Continuous (fun x : ArchSpace 2 ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (polyMobilityMat x)) := hM_lip.continuous
    have h2 : Continuous (fun x : ArchSpace 2 ↦ WithLp.toLp 2 ![x 0 - 3, x 1]) := by
      apply (PiLp.continuous_toLp 2 _).comp
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub continuous_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (h1.clm_apply h2).neg
  have hseg_eq : ∀ x ∈ boundaryRectArch, ¬ x 0 < 2 →
      boundarySlideField x =
        (fun s : ℝ ↦ WithLp.toLp 2 ![s, polyInteriorVec x 1]) ''
          Set.Icc 0 (polyInteriorVec x 0) := fun x _ hx2 ↦ by
    ext v
    simp only [boundarySlideField, hx2, ↓reduceIte, Set.mem_ofPred, Set.mem_image]
    refine ⟨fun ⟨hv0, hv1⟩ ↦ ⟨v 0, hv0, ?_⟩, ?_⟩
    · ext i
      fin_cases i
      · simp
      · simp [hv1]
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hs, rfl⟩
  have hF_reg : IsFilippovRegularOn boundaryRectArch boundarySlideField := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx U hU hsub ↦ ?_,
      fun x hx ↦ ?_⟩
    · by_cases hx2 : x 0 < 2
      · simp [boundarySlideField, hx2]
      · rw [hseg_eq x hx hx2]
        exact ⟨_, ⟨0, ⟨le_rfl, by linarith [polyInteriorVec_first_ge_eight hx]⟩, rfl⟩⟩
    · by_cases hx2 : x 0 < 2
      · simp [boundarySlideField, hx2]
      · rw [hseg_eq x hx hx2]
        have hmap_cont : Continuous (fun s : ℝ ↦ WithLp.toLp 2 ![s, polyInteriorVec x 1]) := by
          apply (PiLp.continuous_toLp 2 _).comp
          refine continuous_pi fun i ↦ ?_
          fin_cases i
          · exact continuous_id
          · exact continuous_const
        exact isCompact_Icc.image hmap_cont
    · by_cases hx2 : x 0 < 2
      · simp [boundarySlideField, hx2, convex_singleton]
      · intro u hu w hw a b ha hb hab
        simp only [boundarySlideField, hx2, ↓reduceIte, Set.mem_ofPred] at hu hw ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        refine ⟨⟨by nlinarith [hu.1.1, hw.1.1], ?_⟩, ?_⟩
        · calc a * u 0 + b * w 0
              ≤ a * polyInteriorVec x 0 + b * polyInteriorVec x 0 :=
                add_le_add (mul_le_mul_of_nonneg_left hu.1.2 ha)
                  (mul_le_mul_of_nonneg_left hw.1.2 hb)
            _ = (a + b) * polyInteriorVec x 0 := by ring
            _ = polyInteriorVec x 0 := by rw [hab, one_mul]
        · rw [hu.2, hw.2]
          calc a * polyInteriorVec x 1 + b * polyInteriorVec x 1
              = (a + b) * polyInteriorVec x 1 := by ring
            _ = polyInteriorVec x 1 := by rw [hab, one_mul]
    · by_cases hx2 : x 0 < 2
      · have hxU : polyInteriorVec x ∈ U := hsub (by simp [boundarySlideField, hx2])
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
          (hvec_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))
        refine ⟨min δ₁ (2 - x 0), lt_min hδ₁_pos (by linarith), fun y _ hy v hv ↦ ?_⟩
        have hy0_lt : y 0 < 2 := by
          have hd : |y 0 - x 0| ≤ dist y x := by
            rw [dist_eq_norm]
            simpa [PiLp.sub_apply] using abs_coord_le_norm2 (y - x) 0
          have hlt2 : dist y x < 2 - x 0 := hy.trans_le (min_le_right _ _)
          linarith [(abs_le.mp hd).2]
        simp only [boundarySlideField, hy0_lt, ↓reduceIte, Set.mem_singleton_iff] at hv
        rw [hv]
        exact hδ₁ (hy.trans_le (min_le_left _ _))
      · have hFx_comp : IsCompact (boundarySlideField x) := by
          rw [hseg_eq x hx hx2]
          have hmap_cont : Continuous (fun s : ℝ ↦ WithLp.toLp 2 ![s, polyInteriorVec x 1]) := by
            apply (PiLp.continuous_toLp 2 _).comp
            refine continuous_pi fun i ↦ ?_
            fin_cases i
            · exact continuous_id
            · exact continuous_const
          exact isCompact_Icc.image hmap_cont
        have hFx_ne : (boundarySlideField x).Nonempty := by
          rw [hseg_eq x hx hx2]
          exact ⟨_, ⟨0, ⟨le_rfl, by linarith [polyInteriorVec_first_ge_eight hx]⟩, rfl⟩⟩
        choose r hr_pos hr_sub using fun z : boundarySlideField x ↦
          Metric.isOpen_iff.mp hU z.1 (hsub z.2)
        have hcov : boundarySlideField x ⊆
            ⋃ z : boundarySlideField x, Metric.ball z.1 (r z / 2) := fun w hw ↦
          Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨w, hw⟩))⟩
        obtain ⟨S, hS⟩ := hFx_comp.elim_finite_subcover
          (fun z : boundarySlideField x ↦ Metric.ball z.1 (r z / 2))
          (fun _ ↦ Metric.isOpen_ball) hcov
        have hS_ne : S.Nonempty := by
          obtain ⟨w₀, hw₀⟩ := hFx_ne
          have hw_cov := hS hw₀
          rw [Set.mem_iUnion₂] at hw_cov
          obtain ⟨z, hz, _⟩ := hw_cov
          exact ⟨z, hz⟩
        let ε : ℝ := S.inf' hS_ne fun z ↦ r z / 2
        have hε_pos : 0 < ε := (Finset.lt_inf'_iff hS_ne).mpr fun z _ ↦ half_pos (hr_pos z)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hvec_cont.continuousAt
          (ε / 2) (half_pos hε_pos)
        refine ⟨δ, hδ_pos, fun y hyK hy_dist v hv ↦ ?_⟩
        have hvy_close : ‖polyInteriorVec y - polyInteriorVec x‖ < ε / 2 := by
          simpa [dist_eq_norm] using hδ hy_dist
        have hv0_diff : |polyInteriorVec y 0 - polyInteriorVec x 0| < ε / 2 := by
          have hle0 : |polyInteriorVec y 0 - polyInteriorVec x 0| ≤
              ‖polyInteriorVec y - polyInteriorVec x‖ := by
            simpa [PiLp.sub_apply] using
              abs_coord_le_norm2 (polyInteriorVec y - polyInteriorVec x) 0
          exact lt_of_le_of_lt hle0 hvy_close
        have hv1_diff : |polyInteriorVec y 1 - polyInteriorVec x 1| < ε / 2 := by
          have hle1 : |polyInteriorVec y 1 - polyInteriorVec x 1| ≤
              ‖polyInteriorVec y - polyInteriorVec x‖ := by
            simpa [PiLp.sub_apply] using
              abs_coord_le_norm2 (polyInteriorVec y - polyInteriorVec x) 1
          exact lt_of_le_of_lt hle1 hvy_close
        have hv_bds : 0 ≤ v 0 ∧ v 0 ≤ polyInteriorVec y 0 ∧ v 1 = polyInteriorVec y 1 := by
          by_cases hy2 : y 0 < 2
          · simp only [boundarySlideField, hy2, ↓reduceIte, Set.mem_singleton_iff] at hv
            rw [hv]
            exact ⟨by linarith [polyInteriorVec_first_ge_eight hyK], le_rfl, rfl⟩
          · simp only [boundarySlideField, hy2, ↓reduceIte, Set.mem_ofPred] at hv
            exact ⟨hv.1.1, hv.1.2, hv.2⟩
        let w : ArchSpace 2 := WithLp.toLp 2 ![min (v 0) (polyInteriorVec x 0),
          polyInteriorVec x 1]
        have hw_mem : w ∈ boundarySlideField x := by
          simp only [boundarySlideField, hx2, ↓reduceIte, Set.mem_ofPred, w,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact ⟨⟨le_min hv_bds.1 (by linarith [polyInteriorVec_first_ge_eight hx]),
            min_le_right _ _⟩, trivial⟩
        have hvw_lt : dist v w < ε := by
          rw [dist_eq_norm]
          have h0_lt : |v 0 - w 0| < ε / 2 := by
            have hw0 : w 0 = min (v 0) (polyInteriorVec x 0) := rfl
            rw [hw0]
            by_cases hle_vx : v 0 ≤ polyInteriorVec x 0
            · rw [min_eq_left hle_vx, sub_self, abs_zero]
              exact half_pos hε_pos
            · push Not at hle_vx
              rw [min_eq_right hle_vx.le, abs_of_pos (sub_pos.mpr hle_vx)]
              linarith [(abs_lt.mp hv0_diff).2, hv_bds.2.1]
          have h1_lt : |v 1 - w 1| < ε / 2 := by
            have hw1 : w 1 = polyInteriorVec x 1 := rfl
            rw [hw1, hv_bds.2.2]
            exact hv1_diff
          have hsq : ‖v - w‖ ^ 2 < ε ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            nlinarith [sq_abs (v 0 - w 0), sq_abs (v 1 - w 1),
              abs_nonneg (v 0 - w 0), abs_nonneg (v 1 - w 1)]
          nlinarith [norm_nonneg (v - w)]
        have hw_cov := hS hw_mem
        rw [Set.mem_iUnion₂] at hw_cov
        obtain ⟨z, hzS, hw_ball⟩ := hw_cov
        have hε_le : ε ≤ r z / 2 := Finset.inf'_le (fun j ↦ r j / 2) hzS
        apply hr_sub z
        rw [Metric.mem_ball] at hw_ball ⊢
        calc dist v z.1 ≤ dist v w + dist w z.1 := dist_triangle v w z.1
          _ < ε + r z / 2 := add_lt_add hvw_lt hw_ball
          _ ≤ r z := by linarith
    · refine ⟨1, zero_lt_one, 35, by norm_num, fun y hyK _ v hv ↦ ?_⟩
      obtain ⟨hy0, hy1⟩ := polyInteriorVec_coords hyK
      have habs := abs_offDiagPoly_le_two hyK.2
      have hpy0_le : polyInteriorVec y 0 ≤ 22 := by
        rw [hy0]
        have h1 : -2 ≤ offDiagPoly (y 1) * y 1 := by
          have hb : |offDiagPoly (y 1) * y 1| ≤ 2 * 1 := by
            rw [abs_mul]
            exact mul_le_mul habs (abs_le.mpr hyK.2) (abs_nonneg _) (by norm_num)
          linarith [(abs_le.mp hb).1]
        linarith [hyK.1.1]
      have hpy1_abs : |polyInteriorVec y 1| ≤ 6 := by
        rw [hy1, abs_le]
        obtain ⟨hl, hr⟩ := abs_le.mp habs
        constructor <;> nlinarith [hyK.1.1, hyK.1.2, hyK.2.1, hyK.2.2]
      have hv_bds : 0 ≤ v 0 ∧ v 0 ≤ polyInteriorVec y 0 ∧ v 1 = polyInteriorVec y 1 := by
        by_cases hy2 : y 0 < 2
        · simp only [boundarySlideField, hy2, ↓reduceIte, Set.mem_singleton_iff] at hv
          rw [hv]
          exact ⟨by linarith [polyInteriorVec_first_ge_eight hyK], le_rfl, rfl⟩
        · simp only [boundarySlideField, hy2, ↓reduceIte, Set.mem_ofPred] at hv
          exact ⟨hv.1.1, hv.1.2, hv.2⟩
      have hsq : ‖v‖ ^ 2 ≤ 35 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hv_bds.2.2]
        have h1sq : (polyInteriorVec y 1) ^ 2 ≤ 36 := by
          nlinarith [abs_le.mp hpy1_abs]
        nlinarith [hv_bds.1, hv_bds.2.1, hpy0_le]
      nlinarith [norm_nonneg v]
  have hviab : IsViableOn boundaryRectArch boundarySlideField := by
    intro x hx
    by_cases hx2 : x 0 < 2
    · refine ⟨polyInteriorVec x, by simp [boundarySlideField, hx2], ?_⟩
      apply Optimization.radialCone_subset_bouligandTangentCone hK_conv hx
      rw [Optimization.mem_radialCone_iff]
      have hv0_pos : 0 < polyInteriorVec x 0 := by linarith [polyInteriorVec_first_ge_eight hx]
      let t : ℝ := min ((2 - x 0) / polyInteriorVec x 0) (1 / 20)
      have ht_pos : 0 < t := lt_min (div_pos (by linarith) hv0_pos) (by norm_num)
      refine ⟨hx, t⁻¹, inv_nonneg.mpr ht_pos.le, x + t • polyInteriorVec x, ?_, ?_⟩
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith [hx.1.1, ht_pos, hv0_pos]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have ht_le : t ≤ (2 - x 0) / polyInteriorVec x 0 := min_le_left _ _
          have hmul : t * polyInteriorVec x 0 ≤ 2 - x 0 :=
            (le_div_iff₀ hv0_pos).mp ht_le
          linarith
        · obtain ⟨_, hv1⟩ := polyInteriorVec_coords hx
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv1]
          exact second_coord_step_mem_Icc hx.2 ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩
            ⟨ht_pos.le, min_le_right _ _⟩
      · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    · let vSlide : ArchSpace 2 := WithLp.toLp 2 ![0, polyInteriorVec x 1]
      refine ⟨vSlide, ?_, ?_⟩
      · simp only [boundarySlideField, hx2, ↓reduceIte, Set.mem_ofPred, vSlide,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨⟨le_rfl, by linarith [polyInteriorVec_first_ge_eight hx]⟩, trivial⟩
      · apply Optimization.radialCone_subset_bouligandTangentCone hK_conv hx
        rw [Optimization.mem_radialCone_iff]
        refine ⟨hx, 20, by norm_num, x + (1 / 20 : ℝ) • vSlide, ?_, ?_⟩
        · obtain ⟨_, hv1⟩ := polyInteriorVec_coords hx
          refine ⟨?_, ?_⟩
          · simp [vSlide, hx.1]
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vSlide,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, hv1]
            exact second_coord_step_mem_Icc hx.2 ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩
              ⟨by norm_num, le_rfl⟩
        · rw [add_sub_cancel_left, smul_smul]
          norm_num
  have hM_coerc : ∀ x ∈ boundaryRectArch, ∀ v : ArchSpace 2,
      1 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (polyMobilityMat x) v⟫_ℝ :=
    fun x hx v ↦ by
      have hclamp := clampedOffDiag_eq_of_mem_Icc hx.2
      have habs := abs_offDiagPoly_le_two hx.2
      have hsq_le : offDiagPoly (x 1) ^ 2 ≤ 4 := by
        obtain ⟨hl, hr⟩ := abs_le.mp habs
        nlinarith
      rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, polyMobilityMat, hclamp,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      nlinarith [sq_nonneg (3 * v 0 + (offDiagPoly (x 1) / 3) * v 1), sq_nonneg (v 1)]
  have hdiss : HasConstructalDissipation boundaryRectArch boundarySlideField
      shiftedQuadResistance (1 / 2) boundarySlidePsi := by
    have hR_conv : ConvexOn ℝ Set.univ shiftedQuadResistance := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hb_eq : b = 1 - a := by linarith
      have hid : a * shiftedQuadResistance x + b * shiftedQuadResistance y -
          shiftedQuadResistance (a • x + b • y) =
          (1 / 2 : ℝ) * a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
        simp only [shiftedQuadResistance, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq]
        ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb) (by positivity)
      simp only [smul_eq_mul]
      linarith
    have hR_cont : Continuous shiftedQuadResistance := contDiff_shiftedQuadResistance.continuous
    refine ⟨by norm_num, continuous_boundarySlidePsi.continuousOn,
      fun x _ ↦ by unfold boundarySlidePsi; positivity,
      fun x _ ↦ VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hR_conv
        hR_cont.continuousAt, fun x hx v hv ↦ ?_⟩
    rw [clarkeDirDerivReal_of_hasStrictFDerivAt (hasStrictFDerivAt_shiftedQuadResistance x)]
    by_cases hx2 : x 0 < 2
    · simp only [boundarySlideField, hx2, ↓reduceIte, Set.mem_singleton_iff] at hv
      rw [hv, polyInteriorVec, inner_neg_right]
      set g : ArchSpace 2 := WithLp.toLp 2 ![x 0 - 3, x 1]
      have hco := hM_coerc x hx g
      have hg_norm : ‖g‖ ^ 2 = (3 - x 0) ^ 2 + (x 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, g, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        ring
      have hpsi_le : (1 / 2 : ℝ) * boundarySlidePsi x ≤ (3 - x 0) ^ 2 + (x 1) ^ 2 := by
        unfold boundarySlidePsi
        have hx1_sq : (x 1) ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
        have h9 : (1 - 4 * (x 1) ^ 2) ^ 2 ≤ 9 := by nlinarith [sq_nonneg (x 1), hx1_sq]
        have h2x0 : (2 - x 0) ^ 2 ≤ 1 := by nlinarith [hx.1.1, hx.1.2]
        have h3x0 : 1 ≤ (3 - x 0) ^ 2 := by nlinarith [hx.1.2]
        nlinarith [sq_nonneg (x 1)]
      linarith
    · have hx0_eq : x 0 = 2 := le_antisymm hx.1.2 (not_lt.mp hx2)
      simp only [boundarySlideField, hx2, ↓reduceIte, Set.mem_ofPred] at hv
      obtain ⟨_, hv1_coord⟩ := polyInteriorVec_coords hx
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_two, hx0_eq, hv.2, hv1_coord, boundarySlidePsi, offDiagPoly]
      nlinarith [hv.1.1, sq_nonneg (x 1 * (1 - 4 * (x 1) ^ 2))]
  have hres_driv : IsResistanceDrivenAdjustment boundaryRectArch boundarySlideField
      shiftedQuadResistance polyMobilityMat 1 := by
    refine ⟨zero_lt_one, hM_lip.locallyLipschitz, fun x _ ↦ ?_, hM_coerc, fun x hx ↦ ?_,
      fun x hx v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [polyMobilityMat]
    · have hx0 : x 0 < 2 := by
        obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
        let y : ArchSpace 2 := x + (ε / 2) • WithLp.toLp 2 ![(1 : ℝ), 0]
        have hy_ball : y ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y - x = (ε / 2) • WithLp.toLp 2 ![(1 : ℝ), 0] := by
            simp [y]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
          have he1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : ArchSpace 2)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]
            simp [Fin.sum_univ_two]
          rw [he1, mul_one]
          linarith
        have hyK : y ∈ boundaryRectArch := hball hy_ball
        have hy0 : y 0 ≤ 2 := hyK.1.2
        have hy0_eq : y 0 = x 0 + ε / 2 := by
          simp [y]
        linarith
      have hgrad :
          (InnerProductSpace.toDual ℝ (ArchSpace 2)).symm (fderiv ℝ shiftedQuadResistance x) =
          WithLp.toLp 2 ![x 0 - 3, x 1] := by
        apply (InnerProductSpace.toDual ℝ (ArchSpace 2)).injective
        rw [LinearIsometryEquiv.apply_symm_apply,
          (hasStrictFDerivAt_shiftedQuadResistance x).hasFDerivAt.fderiv]
        ext v
        simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
      rw [hgrad]
      simp [boundarySlideField, hx0, polyInteriorVec]
    · rw [(hasStrictFDerivAt_shiftedQuadResistance x).clarkeGradSubdiff_eq_singleton]
      by_cases hx2 : x 0 < 2
      · simp only [boundarySlideField, hx2, ↓reduceIte, Set.mem_singleton_iff] at hv
        rw [hv]
        exact ⟨polyInteriorVec x, ⟨_, rfl, rfl⟩, 0,
          Optimization.zero_mem_bouligandTangentCone hx, by simp⟩
      · have hx0_eq : x 0 = 2 := le_antisymm hx.1.2 (not_lt.mp hx2)
        simp only [boundarySlideField, hx2, ↓reduceIte, Set.mem_ofPred] at hv
        let w : ArchSpace 2 := v - polyInteriorVec x
        have hw_mem : w ∈ Optimization.bouligandTangentCone boundaryRectArch x := by
          by_cases hw0 : w 0 = 0
          · have hw_zero : w = 0 := by
              ext i
              fin_cases i
              · exact hw0
              · simp [w, hv.2]
            rw [hw_zero]
            exact Optimization.zero_mem_bouligandTangentCone hx
          · have hw0_neg : w 0 < 0 := lt_of_le_of_ne (by simp [w]; linarith [hv.1.2]) hw0
            apply Optimization.radialCone_subset_bouligandTangentCone hK_conv hx
            rw [Optimization.mem_radialCone_iff]
            let s_step : ℝ := (-w 0)⁻¹
            have hs_pos : 0 < s_step := inv_pos.mpr (by linarith)
            refine ⟨hx, (-w 0), by linarith, x + s_step • w, ?_, ?_⟩
            · refine ⟨⟨?_, ?_⟩, ?_⟩
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0_eq]
                have hprod : s_step * w 0 = -1 := by
                  dsimp [s_step]
                  field_simp [hw0]
                linarith
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0_eq]
                nlinarith [hs_pos.le, hw0_neg]
              · simp [w, hv.2, hx.2]
            · rw [add_sub_cancel_left, smul_smul]
              dsimp [s_step]
              rw [mul_inv_cancel₀ (by linarith), one_smul]
        refine ⟨polyInteriorVec x, ⟨_, rfl, rfl⟩, w, hw_mem, ?_⟩
        simp [w]
  have hcurv : HasUniformResistanceCurvature boundaryRectArch shiftedQuadResistance 1 := by
    refine ⟨zero_lt_one, Set.univ, isOpen_univ, Set.subset_univ _,
      contDiff_shiftedQuadResistance.contDiffOn, fun x _ v ↦ ?_⟩
    have hf1 : fderiv ℝ shiftedQuadResistance =
        fun y ↦ (innerSL ℝ : ArchSpace 2 →L[ℝ] (ArchSpace 2 →L[ℝ] ℝ)) y -
          innerSL ℝ (WithLp.toLp 2 ![(3 : ℝ), 0]) := by
      ext y u
      rw [(hasStrictFDerivAt_shiftedQuadResistance y).hasFDerivAt.fderiv, sub_apply,
        innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left]
      congr 1
      ext i
      fin_cases i <;> simp
    have hf2 : HasFDerivAt (fderiv ℝ shiftedQuadResistance)
        (innerSL ℝ : ArchSpace 2 →L[ℝ] (ArchSpace 2 →L[ℝ] ℝ)) x := by
      rw [hf1]
      simpa using (innerSL ℝ : ArchSpace 2 →L[ℝ] (ArchSpace 2 →L[ℝ] ℝ)).hasFDerivAt.sub_const
        (innerSL ℝ (WithLp.toLp 2 ![(3 : ℝ), 0]))
    rw [hf2.fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    linarith
  have hmetric : IsMetricRegular boundaryRectArch boundarySlideField (fun _ ↦ 1) 1 1 := by
    refine ⟨zero_lt_one, le_rfl, (LipschitzWith.const _).locallyLipschitz,
      fun _ _ ↦ Matrix.isSymm_one, fun _ _ d ↦ ?_, ⟨0, le_rfl, fun x _ v _ i j ↦ ?_⟩⟩
    · simp
    · have hconst : HasStrictFDerivAt (fun _ : ArchSpace 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
          (innerSL ℝ (0 : ArchSpace 2)) x := by
        simpa using hasStrictFDerivAt_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) x
      rw [clarkeDirDerivReal_of_hasStrictFDerivAt hconst]
      simp
  exact ⟨hK_fin, hK_conv, hK_int, hF_reg, hviab, hdiss, hres_driv, hcurv, hmetric⟩

/-- All three configurations `boundaryEqNeg`, `boundaryEqZero`, and `boundaryEqPos` belong to
`boundaryRectArch` and are equilibria ($0 \in F(x^\ast)$) of `boundarySlideField`. -/
theorem three_equilibria_boundarySlideField :
    boundaryEqNeg ∈ boundaryRectArch ∧
    boundaryEqZero ∈ boundaryRectArch ∧
    boundaryEqPos ∈ boundaryRectArch ∧
    (0 : ArchSpace 2) ∈ boundarySlideField boundaryEqNeg ∧
    (0 : ArchSpace 2) ∈ boundarySlideField boundaryEqZero ∧
    (0 : ArchSpace 2) ∈ boundarySlideField boundaryEqPos ∧
    ‖boundaryEqPos - boundaryEqNeg‖ = 1 := by
  have hm_neg : boundaryEqNeg ∈ boundaryRectArch := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [boundaryEqNeg] <;> norm_num
  have hm_zero : boundaryEqZero ∈ boundaryRectArch := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [boundaryEqZero]
  have hm_pos : boundaryEqPos ∈ boundaryRectArch := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [boundaryEqPos] <;> norm_num
  have heq_neg : (0 : ArchSpace 2) ∈ boundarySlideField boundaryEqNeg := by
    have hnlt : ¬ boundaryEqNeg 0 < 2 := by simp [boundaryEqNeg]
    obtain ⟨_, hv1⟩ := polyInteriorVec_coords hm_neg
    simp only [boundarySlideField, hnlt, ↓reduceIte, Set.mem_ofPred, PiLp.zero_apply]
    refine ⟨⟨le_rfl, by linarith [polyInteriorVec_first_ge_eight hm_neg]⟩, ?_⟩
    rw [hv1]
    simp [boundaryEqNeg, offDiagPoly]
    norm_num
  have heq_zero : (0 : ArchSpace 2) ∈ boundarySlideField boundaryEqZero := by
    have hnlt : ¬ boundaryEqZero 0 < 2 := by simp [boundaryEqZero]
    obtain ⟨_, hv1⟩ := polyInteriorVec_coords hm_zero
    simp only [boundarySlideField, hnlt, ↓reduceIte, Set.mem_ofPred, PiLp.zero_apply]
    refine ⟨⟨le_rfl, by linarith [polyInteriorVec_first_ge_eight hm_zero]⟩, ?_⟩
    rw [hv1]
    simp [boundaryEqZero, offDiagPoly]
  have heq_pos : (0 : ArchSpace 2) ∈ boundarySlideField boundaryEqPos := by
    have hnlt : ¬ boundaryEqPos 0 < 2 := by simp [boundaryEqPos]
    obtain ⟨_, hv1⟩ := polyInteriorVec_coords hm_pos
    simp only [boundarySlideField, hnlt, ↓reduceIte, Set.mem_ofPred, PiLp.zero_apply]
    refine ⟨⟨le_rfl, by linarith [polyInteriorVec_first_ge_eight hm_pos]⟩, ?_⟩
    rw [hv1]
    simp [boundaryEqPos, offDiagPoly]
    norm_num
  have hdist : ‖boundaryEqPos - boundaryEqNeg‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, boundaryEqPos, boundaryEqNeg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
    norm_num
  exact ⟨hm_neg, hm_zero, hm_pos, heq_neg, heq_zero, heq_pos, hdist⟩

/-- Formal refutation of Theorem 2.17 (`thm:global_contraction`, `paper_00-5.tex:1252-1270`):
under **all** standing and local Section 2 assumptions (`IsFiniteArchitecture`, `Convex`,
`IsFilippovRegularOn`, `IsViableOn`, `HasConstructalDissipation`, `IsResistanceDrivenAdjustment`,
`HasUniformResistanceCurvature`, `IsMetricRegular`), global incremental exponential stability at
rate $\nu = m\lambda$ fails. -/
theorem not_global_incremental_exponential_stability :
    ¬ (∀ (n : ℕ) (K : Set (ArchSpace n)) (F : ArchSpace n → Set (ArchSpace n))
        (R : ArchSpace n → ℝ) (M W : ArchSpace n → Matrix (Fin n) (Fin n) ℝ)
        (α : ℝ) (Ψ : ArchSpace n → ℝ) (m lam lamLower lamUpper : ℝ),
      IsFiniteArchitecture K →
      Convex ℝ K →
      (interior K).Nonempty →
      IsFilippovRegularOn K F →
      IsViableOn K F →
      HasConstructalDissipation K F R α Ψ →
      IsResistanceDrivenAdjustment K F R M m →
      HasUniformResistanceCurvature K R lam →
      IsMetricRegular K F W lamLower lamUpper →
      ∀ x₁ x₂ : ℝ → ArchSpace n,
        IsFilippovSolution F x₁ → IsFilippovSolution F x₂ →
        (∀ t ≥ 0, x₁ t ∈ K) → (∀ t ≥ 0, x₂ t ∈ K) →
        ∃ C ≥ (1 : ℝ), ∀ t ≥ 0,
          ‖x₁ t - x₂ t‖ ≤ C * Real.exp (-(m * lam) * t) * ‖x₁ 0 - x₂ 0‖) := by
  intro hclaim
  obtain ⟨hK_fin, hK_conv, hK_int, hF_reg, hviab, hdiss, hres, hcurv, hmetric⟩ :=
    joint_assumptions_boundaryRect
  obtain ⟨hm_neg, _, hm_pos, heq_neg, _, heq_pos, hdist⟩ := three_equilibria_boundarySlideField
  have hsol₁ := isFilippovSolution_const_of_zero_mem heq_pos
  have hsol₂ := isFilippovSolution_const_of_zero_mem heq_neg
  obtain ⟨C, hC_ge, hdec⟩ := hclaim 2 boundaryRectArch boundarySlideField shiftedQuadResistance
    polyMobilityMat (fun _ ↦ 1) (1 / 2) boundarySlidePsi 1 1 1 1
    hK_fin hK_conv hK_int hF_reg hviab hdiss hres hcurv hmetric
    (fun _ ↦ boundaryEqPos) (fun _ ↦ boundaryEqNeg)
    hsol₁ hsol₂ (fun _ _ ↦ hm_pos) (fun _ _ ↦ hm_neg)
  let t : ℝ := Real.log (2 * C)
  have ht_nn : 0 ≤ t := Real.log_nonneg (by linarith)
  have hle := hdec t ht_nn
  rw [hdist, mul_one, one_mul, neg_one_mul] at hle
  have hexp : Real.exp (-t) = (2 * C)⁻¹ := by
    dsimp [t]
    rw [Real.exp_neg, Real.exp_log (by linarith)]
  rw [hexp] at hle
  have hC_pos : 0 < C := by linarith
  have hprod : C * (2 * C)⁻¹ = 1 / 2 := by
    field_simp [hC_pos.ne']
  linarith

/-- Formal refutation of Proposition 2.22(ii) (`prop:resistance_convergence`,
`paper_00-5.tex:1922`): under **all** standing and local Section 2 assumptions, there does not
exist a single equilibrium architecture $x^\ast \in K$ whose resistance $\mathcal{R}(x^\ast)$
is the universal limit $\lim_{t \to \infty} \mathcal{R}(x(t))$ of all Filippov solutions in $K$. -/
theorem not_universal_equilibrium_resistance_limit :
    ¬ (∀ (n : ℕ) (K : Set (ArchSpace n)) (F : ArchSpace n → Set (ArchSpace n))
        (R : ArchSpace n → ℝ) (M W : ArchSpace n → Matrix (Fin n) (Fin n) ℝ)
        (α : ℝ) (Ψ : ArchSpace n → ℝ) (m lam lamLower lamUpper : ℝ),
      IsFiniteArchitecture K →
      Convex ℝ K →
      (interior K).Nonempty →
      IsFilippovRegularOn K F →
      IsViableOn K F →
      HasConstructalDissipation K F R α Ψ →
      IsResistanceDrivenAdjustment K F R M m →
      HasUniformResistanceCurvature K R lam →
      IsMetricRegular K F W lamLower lamUpper →
      ∃ xStar ∈ K, ∀ x : ℝ → ArchSpace n,
        IsFilippovSolution F x → (∀ t ≥ 0, x t ∈ K) →
        Tendsto (fun t ↦ R (x t)) atTop (𝓝 (R xStar))) := by
  intro hclaim
  obtain ⟨hK_fin, hK_conv, hK_int, hF_reg, hviab, hdiss, hres, hcurv, hmetric⟩ :=
    joint_assumptions_boundaryRect
  obtain ⟨_, hm_zero, hm_pos, _, heq_zero, heq_pos, _⟩ := three_equilibria_boundarySlideField
  obtain ⟨xStar, _, hlim⟩ := hclaim 2 boundaryRectArch boundarySlideField shiftedQuadResistance
    polyMobilityMat (fun _ ↦ 1) (1 / 2) boundarySlidePsi 1 1 1 1
    hK_fin hK_conv hK_int hF_reg hviab hdiss hres hcurv hmetric
  have hlim₀ := hlim (fun _ ↦ boundaryEqZero) (isFilippovSolution_const_of_zero_mem heq_zero)
    (fun _ _ ↦ hm_zero)
  have hlim₁ := hlim (fun _ ↦ boundaryEqPos) (isFilippovSolution_const_of_zero_mem heq_pos)
    (fun _ _ ↦ hm_pos)
  have heq₀ : shiftedQuadResistance boundaryEqZero = shiftedQuadResistance xStar :=
    tendsto_nhds_unique tendsto_const_nhds hlim₀
  have heq₁ : shiftedQuadResistance boundaryEqPos = shiftedQuadResistance xStar :=
    tendsto_nhds_unique tendsto_const_nhds hlim₁
  have hval₀ : shiftedQuadResistance boundaryEqZero = 1 / 2 := by
    simp [shiftedQuadResistance, boundaryEqZero]
    norm_num
  have hval₁ : shiftedQuadResistance boundaryEqPos = 5 / 8 := by
    simp [shiftedQuadResistance, boundaryEqPos]
    norm_num
  linarith

end Papers.arxiv_2603_06705

end
