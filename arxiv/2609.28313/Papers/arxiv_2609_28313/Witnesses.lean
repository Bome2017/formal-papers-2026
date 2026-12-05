module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Duprez, Vanessa Lleras, Alexei
   Lozinski, Vincent Vigon, Lisl Weynans, "phi-FD, a second order finite difference scheme for
   geometries defined by a level-set function: the Neumann case", arXiv:2609.28313,
   https://arxiv.org/abs/2609.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_28313.Conditioning
public import Papers.arxiv_2609_28313.Consistency

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Concrete Bean-Domain, Manufactured-Solution, Isolation, and Conditioning Witnesses

Formalization of the concrete non-convex bean-shaped geometry, manufactured trigonometric
Poisson–Neumann test problem, coarse-grid boundary-isolated point configuration, and shared
zero-level rank-deficiency example from `phiFD_neumann.tex`
(`arXiv:2609.28313`, `\label{sec:scheme}` and `\label{sec:num}`, lines 109–119 and 138–195):

1. **Non-convex bean domain (`beanPhi`)**: smooth level-set function
   $\varphi_R(x, y) = \frac{4}{5} x^2 + \bigl(y + \frac{7}{5} x^2\bigr)^2 - R^2$, exact gradient
   and critical-point characterization, non-degeneracy on $\{\varphi_R = 0\}$ for $R \ne 0$,
   strict non-convexity at $R = \frac{1}{2}$, sublevel compactness, finiteness of $\Omega_h$,
   and nonemptiness of $\Omega_h^{\mathrm{in}}$ and $\partial\Omega_h$.
2. **Manufactured Poisson–Neumann problem (`mfgSolution`, `mfgRhs`, `mfgNeumannExt`)**: smooth
   exact solution $u_K(x, y) = \sin(K x)\cos(K y)$, exact PDE $-\Delta u_K + u_K = f_K$,
   smooth normal-flux extension $g_{R,K} = \langle\nabla u_K, \nabla\varphi_R\rangle /
   \|\nabla\varphi_R\|$ on $\{\nabla\varphi_R \ne 0\}$, and exact $O(h^2)$ interior truncation
   bound across all $h > 0$.
3. **Joint non-vacuity on the benchmark parameters ($R = \frac{1}{2}$, $K = \pi / \frac{4}{5}$,
   $\tau = \frac{1}{10}$)**: simultaneous verification of non-convexity, finite nonempty grid
   sets, $O(h^2)$ interior consistency, uniform $\tau$-threshold interior coupling, and uniform
   $O(h^3)$ (non-isolated) / $O(h^2)$ (general) boundary consistency for both `tauCoupledNode`
   and `nearestGridNode`.
4. **Coarse-grid boundary-isolated points and rank-deficiency witnesses**: verification that
   `![3, -5]` and `![-3, -5]` are boundary-isolated boundary nodes on `beanPhi (1 / 2)` at
   $h = \frac{1}{7}$, and concrete singularity $\det A = 0$ when distinct boundary nodes share a
   zero-level coupled node.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2609_28313

open Filter InnerProductSpace Metric Set
open scoped ContDiff Gradient Laplacian Topology

/-! ### 0. Calculus Helpers on `EuclideanSpace ℝ (Fin 2)` -/

section Helpers

private lemma toDual_toLp_two (a b : ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a, b]) =
      a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        b • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := by
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change v 0 * a + v 1 * b = a * v 0 + b * v 1; ring

private lemma hasGradientAt_of_hasFDerivAt_proj {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : HasFDerivAt f
      (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        b • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x) :
    HasGradientAt f (WithLp.toLp 2 ![a, b]) x := by
  rwa [hasGradientAt_iff_hasFDerivAt, toDual_toLp_two]

private lemma deriv_const_mul_sin_affine (c K a : ℝ) :
    deriv (fun t : ℝ ↦ c * Real.sin (K * (a + t))) =
      fun t ↦ (c * K) * Real.cos (K * (a + t)) := by
  ext t
  have hinner : HasDerivAt (fun r : ℝ ↦ K * (a + r)) K t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_add a).const_mul K
  rw [(hinner.sin.const_mul c).deriv]; ring

private lemma deriv_const_mul_cos_affine (c K a : ℝ) :
    deriv (fun t : ℝ ↦ c * Real.cos (K * (a + t))) =
      fun t ↦ -(c * K) * Real.sin (K * (a + t)) := by
  ext t
  have hinner : HasDerivAt (fun r : ℝ ↦ K * (a + r)) K t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_add a).const_mul K
  rw [(hinner.cos.const_mul c).deriv]; ring

end Helpers

/-! ### 1. Non-Convex Bean Level-Set Geometry (`beanPhi`) -/

section BeanDomain

/-- Bent-ellipse ("bean") level-set function
`φ_R(x) = (4/5) x₀² + (x₁ + (7/5) x₀²)² - R²` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def beanPhi (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 / 5 : ℝ) * (x 0) ^ 2 + (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2) ^ 2 - R ^ 2

/-- Function-level unfolding of `beanPhi`. -/
lemma beanPhi_def (R : ℝ) : beanPhi R = fun x ↦
    (4 / 5 : ℝ) * (x 0) ^ 2 + (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2) ^ 2 - R ^ 2 := by
  unfold beanPhi; rfl

/-- Pointwise evaluation of `beanPhi`. -/
@[simp, grind =] lemma beanPhi_apply (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    beanPhi R x = (4 / 5 : ℝ) * (x 0) ^ 2 + (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2) ^ 2 - R ^ 2 := by
  unfold beanPhi; rfl

/-- Value of `beanPhi R` at the origin. -/
lemma beanPhi_zero (R : ℝ) : beanPhi R 0 = -R ^ 2 := by simp [beanPhi_apply]

/-- Decimal-coefficient identity matching `0.8 x² + (y + 1.4 x²)² - 0.5²` at `R = 1 / 2`. -/
lemma beanPhi_half_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ((4 / 5 : ℝ) = (0.8 : ℝ) ∧ (7 / 5 : ℝ) = (1.4 : ℝ) ∧ (1 / 2 : ℝ) = (0.5 : ℝ)) ∧
      beanPhi (1 / 2) x =
        (0.8 : ℝ) * (x 0) ^ 2 + (x 1 + (1.4 : ℝ) * (x 0) ^ 2) ^ 2 - (0.5 : ℝ) ^ 2 :=
  ⟨by norm_num, by rw [beanPhi_apply]; norm_num⟩

/-- Global `C^∞` smoothness of `beanPhi R`. -/
theorem contDiff_beanPhi (R : ℝ) : ContDiff ℝ ∞ (beanPhi R) := by
  rw [beanPhi_def]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff (n := ∞)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff (n := ∞)
  exact ((contDiff_const.mul (hp0.pow 2)).add
    ((hp1.add (contDiff_const.mul (hp0.pow 2))).pow 2)).sub contDiff_const

/-- Pointwise `HasGradientAt` formula for `beanPhi R`. -/
theorem hasGradientAt_beanPhi (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (beanPhi R)
      (WithLp.toLp 2
        ![(8 / 5 : ℝ) * x 0 + (28 / 5 : ℝ) * x 0 * (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2),
          2 * (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2)]) x := by
  rw [beanPhi_def]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
  have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) ((2 * x 0) • p0) x := by
    convert h0.pow 2 using 1
    ext v; simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]; ring
  have hterm1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (4 / 5 : ℝ) * (y 0) ^ 2)
      (((8 / 5 : ℝ) * x 0) • p0) x := by
    convert hsq0.const_mul (4 / 5 : ℝ) using 1; ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hbend : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 + (7 / 5 : ℝ) * (y 0) ^ 2)
      (p1 + ((14 / 5 : ℝ) * x 0) • p0) x := by
    refine h1.add ?_
    convert hsq0.const_mul (7 / 5 : ℝ) using 1; ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hterm2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 + (7 / 5 : ℝ) * (y 0) ^ 2) ^ 2)
      ((2 * (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2)) • (p1 + ((14 / 5 : ℝ) * x 0) • p0)) x := by
    convert hbend.pow 2 using 1
    ext v; simp only [add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]; ring
  refine hasGradientAt_of_hasFDerivAt_proj ?_
  convert ((hterm1.add hterm2).sub_const (R ^ 2)) using 1
  ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Explicit coordinate formulas for `gradient (beanPhi R) x`. -/
theorem gradient_beanPhi (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (beanPhi R) x 0 =
        (8 / 5 : ℝ) * x 0 + (28 / 5 : ℝ) * x 0 * (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2) ∧
      gradient (beanPhi R) x 1 = 2 * (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2) := by
  rw [(hasGradientAt_beanPhi R x).gradient]; simp

/-- The origin is the unique critical point of `beanPhi R`. -/
theorem gradient_beanPhi_eq_zero_iff (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (beanPhi R) x = 0 ↔ x = 0 := by
  refine ⟨fun hgrad ↦ ?_, ?_⟩
  · obtain ⟨hg0, hg1⟩ := gradient_beanPhi R x
    have h0 : gradient (beanPhi R) x 0 = 0 := by rw [hgrad]; simp
    have h1 : gradient (beanPhi R) x 1 = 0 := by rw [hgrad]; simp
    rw [hg0] at h0; rw [hg1] at h1
    have hbend : x 1 + (7 / 5 : ℝ) * (x 0) ^ 2 = 0 := by linarith
    have hx0 : x 0 = 0 := by rw [hbend] at h0; linarith
    have hx1 : x 1 = 0 := by nlinarith [hbend, hx0]
    ext k; fin_cases k <;> assumption
  · rintro rfl; obtain ⟨hg0, hg1⟩ := gradient_beanPhi R 0
    ext k; fin_cases k <;> [simpa using hg0; simpa using hg1]

/-- Non-degeneracy of `beanPhi R` on its zero level set whenever `R ≠ 0`. -/
theorem beanPhi_gradient_ne_zero_of_eq_zero {R : ℝ} (hR : R ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : beanPhi R x = 0) :
    gradient (beanPhi R) x ≠ 0 ∧ fderiv ℝ (beanPhi R) x ≠ 0 := by
  have hx_ne : x ≠ 0 := by
    rintro rfl; rw [beanPhi_zero] at hx; exact hR (sq_eq_zero_iff.mp (neg_eq_zero.mp hx))
  have hgrad : gradient (beanPhi R) x ≠ 0 := mt (gradient_beanPhi_eq_zero_iff R x).mp hx_ne
  exact ⟨hgrad, mt TauCeti.gradient_eq_zero_iff.mpr hgrad⟩

/-- For `R ≠ 0`, `0 ∈ {x | beanPhi R x < 0}` and `0 ∈ omegaIn (beanPhi R) h` for all `h`. -/
theorem beanDomain_nonempty {R : ℝ} (hR : R ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ {x | beanPhi R x < 0} ∧
      ∀ h : ℝ, (0 : Fin 2 → ℤ) ∈ omegaIn (beanPhi R) h := by
  have h0 : beanPhi R 0 < 0 := by rw [beanPhi_zero]; nlinarith [sq_pos_of_ne_zero hR]
  exact ⟨h0, fun h ↦ by rwa [mem_omegaIn_iff, gridPt_zero]⟩

/-- Strict non-convexity of the bean domain `{x | beanPhi (1 / 2) x < 0}`. -/
theorem beanDomain_nonConvex :
    ¬ Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | beanPhi (1 / 2) x < 0} := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), -(11 / 20 : ℝ)]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), -(11 / 20 : ℝ)]
  have hp : p ∈ {x : EuclideanSpace ℝ (Fin 2) | beanPhi (1 / 2) x < 0} := by
    change beanPhi (1 / 2) p < 0; simp only [beanPhi_apply, p]; norm_num
  have hq : q ∈ {x : EuclideanSpace ℝ (Fin 2) | beanPhi (1 / 2) x < 0} := by
    change beanPhi (1 / 2) q < 0; simp only [beanPhi_apply, q]; norm_num
  have hm : beanPhi (1 / 2) ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) < 0 :=
    hconv hp hq (by norm_num) (by norm_num) (by norm_num)
  have hm0 : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) 0 = 0 := by simp [p, q]
  have hm1 : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) 1 = -(11 / 20 : ℝ) := by simp [p, q]; ring
  rw [beanPhi_apply, hm0, hm1] at hm; norm_num at hm

/-- Every sublevel set `{x | beanPhi R x ≤ C}` lies inside an explicit closed ball. -/
theorem beanSublevel_subset_closedBall (R C : ℝ) :
    {x : EuclideanSpace ℝ (Fin 2) | beanPhi R x ≤ C} ⊆
      Metric.closedBall 0 (4 * max (C + R ^ 2) 0 + 7 * max (C + R ^ 2) 0 ^ 2 + 1) := by
  intro x (hx : beanPhi R x ≤ C); rw [beanPhi_apply] at hx
  let M : ℝ := max (C + R ^ 2) 0; let B : ℝ := 4 * M + 7 * M ^ 2 + 1
  have hM : 0 ≤ M := le_max_right _ _; have hB : 0 < B := by dsimp [B]; positivity
  have hsum : (4 / 5 : ℝ) * (x 0) ^ 2 + (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2) ^ 2 ≤ M :=
    (by linarith : _ ≤ C + R ^ 2).trans (le_max_left _ _)
  have hx0 : (x 0) ^ 2 ≤ (5 / 4 : ℝ) * M := by
    nlinarith [sq_nonneg (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2)]
  have hx0_4 : (x 0) ^ 4 ≤ ((5 / 4 : ℝ) * M) ^ 2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg (x 0)) hx0 2
  have hy : (x 1 + (7 / 5 : ℝ) * (x 0) ^ 2) ^ 2 ≤ M := by nlinarith [sq_nonneg (x 0)]
  have hx1 : (x 1) ^ 2 ≤ 2 * M + (49 / 8 : ℝ) * M ^ 2 := by
    nlinarith [sq_nonneg ((x 1 + (7 / 5 : ℝ) * (x 0) ^ 2) + (7 / 5 : ℝ) * (x 0) ^ 2)]
  have hnorm_sq : ‖x‖ ^ 2 ≤ B ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [B]; nlinarith [sq_nonneg M]
  rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x]

/-- Boundedness of the closed and open bean domains inside an explicit closed ball. -/
theorem beanDomain_subset_closedBall (R : ℝ) :
    {x : EuclideanSpace ℝ (Fin 2) | beanPhi R x < 0} ⊆
        {x : EuclideanSpace ℝ (Fin 2) | beanPhi R x ≤ 0} ∧
      {x : EuclideanSpace ℝ (Fin 2) | beanPhi R x ≤ 0} ⊆
        Metric.closedBall 0 (4 * R ^ 2 + 7 * R ^ 4 + 1) := by
  refine ⟨fun x (hx : beanPhi R x < 0) ↦ (le_of_lt hx : beanPhi R x ≤ 0), ?_⟩
  have hsub := beanSublevel_subset_closedBall R 0
  rw [zero_add, max_eq_left (sq_nonneg R)] at hsub
  convert hsub using 2; ring

/-- Euclidean norm bound on `gridPt h α` for every `α ∈ omegaH (beanPhi R) h` (`h > 0`). -/
lemma norm_gridPt_le_of_mem_omegaH_beanPhi (R : ℝ) {h : ℝ} (hh : 0 < h) {α : Fin 2 → ℤ}
    (hα : α ∈ omegaH (beanPhi R) h) :
    ‖gridPt h α‖ ≤ (4 * R ^ 2 + 7 * R ^ 4 + 1) + h := by
  have hdom := (beanDomain_subset_closedBall R).2
  rcases (mem_omegaH_iff (beanPhi R) h).mp hα with hin | hbd
  · have hmem := hdom (le_of_lt ((mem_omegaIn_iff (beanPhi R) h).mp hin))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
  · obtain ⟨δ, hδ, hδin⟩ := ((mem_bdryOmega_iff (beanPhi R) h).mp hbd).2
    have hmem := hdom (le_of_lt ((mem_omegaIn_iff (beanPhi R) h).mp hδin))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hstep : ‖gridPt h α - gridPt h (α + δ)‖ = h := by
      rw [norm_sub_rev, norm_gridPt_add_unitDir_sub hδ, abs_of_pos hh]
    have htri := norm_sub_le_norm_sub_add_norm_sub (gridPt h α) (gridPt h (α + δ)) 0
    simp only [sub_zero] at htri; linarith

/-- Finiteness of the computational grid `omegaH (beanPhi R) h` for every `h > 0`. -/
theorem finite_omegaH_beanPhi (R : ℝ) {h : ℝ} (hh : 0 < h) :
    (omegaH (beanPhi R) h).Finite := by
  let B : ℝ := (4 * R ^ 2 + 7 * R ^ 4 + 1) + h
  let N : ℕ := Nat.ceil (B / h)
  refine (Set.Finite.pi fun _ : Fin 2 ↦ Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset
    fun α hα k _ ↦ ?_
  have hnorm := norm_gridPt_le_of_mem_omegaH_beanPhi R hh hα
  have hcoord_sq : (gridPt h α k) ^ 2 ≤ ‖gridPt h α‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases k <;>
      [change (gridPt h α 0) ^ 2 ≤ _; change (gridPt h α 1) ^ 2 ≤ _] <;>
      nlinarith [sq_nonneg (gridPt h α 0), sq_nonneg (gridPt h α 1)]
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) hnorm
  have hcoord_abs : |gridPt h α k| ≤ B := by
    have h1 : |gridPt h α k| ^ 2 ≤ B ^ 2 := by
      rw [sq_abs]; exact hcoord_sq.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    nlinarith [abs_nonneg (gridPt h α k)]
  rw [gridPt_apply, abs_mul, abs_of_pos hh] at hcoord_abs
  have hak := ((le_div_iff₀ hh).mpr hcoord_abs).trans (Nat.le_ceil (B / h))
  rw [abs_le] at hak
  exact ⟨by exact_mod_cast hak.1, by exact_mod_cast hak.2⟩

/-- Nonempty `Fintype` witness on `omegaH (beanPhi R) h` for every `h > 0`. -/
theorem nonempty_fintype_omegaH_beanPhi (R : ℝ) {h : ℝ} (hh : 0 < h) :
    Nonempty (Fintype (omegaH (beanPhi R) h)) :=
  ⟨(finite_omegaH_beanPhi R hh).fintype⟩

/-- For `R ≠ 0` and `h > 0`, the discrete boundary `bdryOmega (beanPhi R) h` is nonempty. -/
theorem bdryOmega_beanPhi_nonempty {R : ℝ} (hR : R ≠ 0) {h : ℝ} (hh : 0 < h) :
    (bdryOmega (beanPhi R) h).Nonempty := by
  classical
  let B₀ : ℝ := 4 * R ^ 2 + 7 * R ^ 4 + 1
  let N : ℕ := Nat.ceil (B₀ / h) + 1
  have hex : ∃ n : ℕ, (n : ℤ) • unitDir0 ∉ omegaIn (beanPhi R) h := by
    refine ⟨N, fun hin ↦ ?_⟩
    have hNh : B₀ < (N : ℝ) * h := (div_lt_iff₀ hh).mp
      (by dsimp [N]; push_cast; linarith [Nat.le_ceil (B₀ / h)])
    have hcoord : gridPt h ((N : ℤ) • unitDir0) 0 = (N : ℝ) * h := by rw [← unitDir_zero]; simp
    have hle : (N : ℝ) * h ≤ ‖gridPt h ((N : ℤ) • unitDir0)‖ := by
      have hsq : ((N : ℝ) * h) ^ 2 ≤ ‖gridPt h ((N : ℤ) • unitDir0)‖ ^ 2 := by
        rw [← hcoord, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_nonneg (gridPt h ((N : ℤ) • unitDir0) 1)]
      have hpos : 0 ≤ (N : ℝ) * h := by positivity
      nlinarith [norm_nonneg (gridPt h ((N : ℤ) • unitDir0))]
    have hmem := (beanDomain_subset_closedBall R).2
      (le_of_lt ((mem_omegaIn_iff (beanPhi R) h).mp hin))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
  let m : ℕ := Nat.find hex
  have hm_spec : (m : ℤ) • unitDir0 ∉ omegaIn (beanPhi R) h := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun hm0 ↦ hm_spec
    (by rw [hm0, Nat.cast_zero, zero_smul]; exact (beanDomain_nonempty hR).2 h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk_in : (k : ℤ) • unitDir0 ∈ omegaIn (beanPhi R) h :=
    not_not.mp (Nat.find_min hex (by omega))
  refine ⟨(m : ℤ) • unitDir0,
    (mem_bdryOmega_iff (beanPhi R) h).mpr ⟨hm_spec, -unitDir0, by simp, ?_⟩⟩
  have hstep : (m : ℤ) • unitDir0 + -unitDir0 = (k : ℤ) • unitDir0 := by
    rw [hk]; push_cast; module
  rwa [hstep]

end BeanDomain

/-! ### 2. Manufactured Trigonometric Solution and Smooth Neumann Extension -/

section ManufacturedSolution

/-- Smooth manufactured solution `u_K(x) = sin(K x₀) cos(K x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (K * x 0) * Real.cos (K * x 1)

/-- Function-level unfolding of `mfgSolution`. -/
lemma mfgSolution_def (K : ℝ) : mfgSolution K = fun x ↦ Real.sin (K * x 0) * Real.cos (K * x 1) :=
  by unfold mfgSolution; rfl

/-- Pointwise evaluation of `mfgSolution`. -/
@[simp, grind =] lemma mfgSolution_apply (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfgSolution K x = Real.sin (K * x 0) * Real.cos (K * x 1) := by unfold mfgSolution; rfl

/-- Exact right-hand side `f_K(x) = (2 K² + 1) u_K(x)` for `-Δ u_K + u_K = f_K`. -/
noncomputable def mfgRhs (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * K ^ 2 + 1) * mfgSolution K x

/-- Function-level unfolding of `mfgRhs`. -/
lemma mfgRhs_def (K : ℝ) : mfgRhs K = fun x ↦ (2 * K ^ 2 + 1) * mfgSolution K x := by
  unfold mfgRhs; rfl

/-- Pointwise evaluation of `mfgRhs`. -/
@[simp, grind =] lemma mfgRhs_apply (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfgRhs K x = (2 * K ^ 2 + 1) * mfgSolution K x := by unfold mfgRhs; rfl

/-- Global `C^∞` smoothness of `mfgSolution K`. -/
theorem contDiff_mfgSolution (K : ℝ) : ContDiff ℝ ∞ (mfgSolution K) := by
  rw [mfgSolution_def]
  exact (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff)).mul
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff))

/-- Global `C^∞` smoothness of `mfgRhs K`. -/
theorem contDiff_mfgRhs (K : ℝ) : ContDiff ℝ ∞ (mfgRhs K) := by
  rw [mfgRhs_def]; exact contDiff_const.mul (contDiff_mfgSolution K)

/-- Pointwise `HasGradientAt` formula for `mfgSolution K`. -/
theorem hasGradientAt_mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (mfgSolution K) (WithLp.toLp 2
      ![K * Real.cos (K * x 0) * Real.cos (K * x 1),
        -K * Real.sin (K * x 0) * Real.sin (K * x 1)]) x := by
  rw [mfgSolution_def]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hprod : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (K * y 0) * Real.cos (K * y 1))
      (Real.sin (K * x 0) • (-Real.sin (K * x 1) • (K • p1)) +
        Real.cos (K * x 1) • (Real.cos (K * x 0) • (K • p0))) x :=
    (p0.hasFDerivAt.const_mul K).sin.mul (p1.hasFDerivAt.const_mul K).cos
  refine hasGradientAt_of_hasFDerivAt_proj ?_
  convert hprod using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul, p0, p1]; ring

/-- Explicit coordinate formulas for `gradient (mfgSolution K) x`. -/
theorem gradient_mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (mfgSolution K) x 0 = K * Real.cos (K * x 0) * Real.cos (K * x 1) ∧
      gradient (mfgSolution K) x 1 = -K * Real.sin (K * x 0) * Real.sin (K * x 1) := by
  rw [(hasGradientAt_mfgSolution K x).gradient]; simp

private lemma line0_mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (fun t : ℝ ↦ mfgSolution K (x + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ Real.cos (K * x 1) * Real.sin (K * (x 0 + t)) := by
  ext t; let v : EuclideanSpace ℝ (Fin 2) := x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hc0 : v 0 = x 0 + t := by simp [v]
  have hc1 : v 1 = x 1 := by simp [v]
  change mfgSolution K v = _; rw [mfgSolution_apply, hc0, hc1, mul_comm]

private lemma line1_mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (fun t : ℝ ↦ mfgSolution K (x + t • EuclideanSpace.single 1 1)) =
      fun t : ℝ ↦ Real.sin (K * x 0) * Real.cos (K * (x 1 + t)) := by
  ext t; let v : EuclideanSpace ℝ (Fin 2) := x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hc0 : v 0 = x 0 := by simp [v]
  have hc1 : v 1 = x 1 + t := by simp [v]
  change mfgSolution K v = _; rw [mfgSolution_apply, hc0, hc1]

private lemma iteratedDeriv_two_line0_mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedDeriv 2 (fun t : ℝ ↦ mfgSolution K (x + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ -(K ^ 2 * Real.cos (K * x 1)) * Real.sin (K * (x 0 + t)) := by
  rw [line0_mfgSolution, iteratedDeriv_succ, iteratedDeriv_one, deriv_const_mul_sin_affine,
    deriv_const_mul_cos_affine]; ext t; ring

private lemma iteratedDeriv_two_line1_mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedDeriv 2 (fun t : ℝ ↦ mfgSolution K (x + t • EuclideanSpace.single 1 1)) =
      fun t : ℝ ↦ -(K ^ 2 * Real.sin (K * x 0)) * Real.cos (K * (x 1 + t)) := by
  rw [line1_mfgSolution, iteratedDeriv_succ, iteratedDeriv_one, deriv_const_mul_cos_affine,
    deriv_const_mul_sin_affine]; ext t; ring

private lemma iteratedDeriv_four_line0_mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedDeriv 4 (fun t : ℝ ↦ mfgSolution K (x + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ (K ^ 4 * Real.cos (K * x 1)) * Real.sin (K * (x 0 + t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_two_line0_mfgSolution,
    deriv_const_mul_sin_affine, deriv_const_mul_cos_affine]; ext t; ring

private lemma iteratedDeriv_four_line1_mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedDeriv 4 (fun t : ℝ ↦ mfgSolution K (x + t • EuclideanSpace.single 1 1)) =
      fun t : ℝ ↦ (K ^ 4 * Real.sin (K * x 0)) * Real.cos (K * (x 1 + t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_two_line1_mfgSolution,
    deriv_const_mul_cos_affine, deriv_const_mul_sin_affine]; ext t; ring

/-- Exact Laplacian formula `Δ (mfgSolution K) x = -(2 K²) * mfgSolution K x`. -/
theorem laplacian_mfgSolution (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (mfgSolution K) x = -(2 * K ^ 2) * mfgSolution K x := by
  have hcd : ContDiffAt ℝ 2 (mfgSolution K) x :=
    ((contDiff_mfgSolution K).of_le (by simp)).contDiffAt
  rw [laplacian_eq_sum_iteratedDeriv_two hcd, Fin.sum_univ_two,
    iteratedDeriv_two_line0_mfgSolution, iteratedDeriv_two_line1_mfgSolution]
  simp only [add_zero, mfgSolution_apply]; ring

/-- Exact Poisson–Helmholtz identity `-Δ (mfgSolution K) x + mfgSolution K x = mfgRhs K x`. -/
theorem mfgSolution_pde (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ (mfgSolution K) x + mfgSolution K x = mfgRhs K x := by
  rw [laplacian_mfgSolution, mfgRhs_apply]; ring

/-- Global explicit `O(h²)` interior consistency bound for `mfgSolution K` for all `h > 0`. -/
theorem abs_interiorEquationResidual_mfgSolution_le (K : ℝ) {h : ℝ} (hh : 0 < h)
    (α : Fin 2 → ℤ) :
    |interiorEquationResidual h (mfgRhs K) (mfgSolution K ∘ gridPt h) α| ≤
      (K ^ 4 / 6) * h ^ 2 := by
  let x := gridPt h α
  rw [interiorEquationResidual_apply, Function.comp_apply, ← mfgSolution_pde K x,
    show -discreteLaplacian h (mfgSolution K ∘ gridPt h) α + mfgSolution K x -
      (-Δ (mfgSolution K) x + mfgSolution K x) =
      -(discreteLaplacian h (mfgSolution K ∘ gridPt h) α - Δ (mfgSolution K) x) by ring, abs_neg]
  have hcd : ContDiffAt ℝ 2 (mfgSolution K) x :=
    ((contDiff_mfgSolution K).of_le (by simp)).contDiffAt
  rw [laplacian_eq_sum_iteratedDeriv_two hcd, Fin.sum_univ_two, discreteLaplacian_apply]
  have hline_cd : ∀ k : Fin 2, ContDiffOn ℝ 4
      (fun t : ℝ ↦ mfgSolution K (x + t • EuclideanSpace.single k 1)) (Set.Icc (0 - h) (0 + h)) :=
    fun k ↦ (((contDiff_mfgSolution K).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).of_le (by simp)).contDiffOn
  have h0 := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hh (hline_cd 0)
    fun t _ ↦ by
      rw [iteratedDeriv_four_line0_mfgSolution, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      calc K ^ 4 * |Real.cos (K * x 1)| * |Real.sin (K * (x 0 + t))|
          ≤ K ^ 4 * 1 * 1 := by gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
        _ = K ^ 4 := by ring
  have h1 := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hh (hline_cd 1)
    fun t _ ↦ by
      rw [iteratedDeriv_four_line1_mfgSolution, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      calc K ^ 4 * |Real.sin (K * x 0)| * |Real.cos (K * (x 1 + t))|
          ≤ K ^ 4 * 1 * 1 := by gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
        _ = K ^ 4 := by ring
  have h0p : mfgSolution K (x + (0 + h) • EuclideanSpace.single 0 1) =
      mfgSolution K (gridPt h (α + unitDir0)) := by
    rw [zero_add, ← unitDir_zero, gridPt_add_unitDir]
  have h0m : mfgSolution K (x + (0 - h) • EuclideanSpace.single 0 1) =
      mfgSolution K (gridPt h (α - unitDir0)) := by
    rw [zero_sub, neg_smul, ← sub_eq_add_neg, ← unitDir_zero, gridPt_sub_unitDir]
  have h1p : mfgSolution K (x + (0 + h) • EuclideanSpace.single 1 1) =
      mfgSolution K (gridPt h (α + unitDir1)) := by
    rw [zero_add, ← unitDir_one, gridPt_add_unitDir]
  have h1m : mfgSolution K (x + (0 - h) • EuclideanSpace.single 1 1) =
      mfgSolution K (gridPt h (α - unitDir1)) := by
    rw [zero_sub, neg_smul, ← sub_eq_add_neg, ← unitDir_one, gridPt_sub_unitDir]
  have hx0 : mfgSolution K (x + (0 : ℝ) • EuclideanSpace.single 0 1) = mfgSolution K x := by simp
  have hx1 : mfgSolution K (x + (0 : ℝ) • EuclideanSpace.single 1 1) = mfgSolution K x := by simp
  rw [h0p, h0m, hx0] at h0; rw [h1p, h1m, hx1] at h1
  set d0 := (mfgSolution K (gridPt h (α + unitDir0)) +
    mfgSolution K (gridPt h (α - unitDir0)) - 2 * mfgSolution K x) / h ^ 2
  set d1 := (mfgSolution K (gridPt h (α + unitDir1)) +
    mfgSolution K (gridPt h (α - unitDir1)) - 2 * mfgSolution K x) / h ^ 2
  set s0 := iteratedDeriv 2
    (fun t : ℝ ↦ mfgSolution K (x + t • EuclideanSpace.single 0 (1 : ℝ))) 0
  set s1 := iteratedDeriv 2
    (fun t : ℝ ↦ mfgSolution K (x + t • EuclideanSpace.single 1 (1 : ℝ))) 0
  have h0' : |d0 - s0| ≤ (K ^ 4 / 12) * h ^ 2 := by convert h0 using 2; dsimp [d0]; ring
  have h1' : |d1 - s1| ≤ (K ^ 4 / 12) * h ^ 2 := by convert h1 using 2; dsimp [d1]; ring
  change |(d0 + d1) - (s0 + s1)| ≤ (K ^ 4 / 6) * h ^ 2
  rw [show (d0 + d1) - (s0 + s1) = (d0 - s0) + (d1 - s1) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h0' h1').trans_eq (by ring))

/-- Non-critical open locus `U_bean R = {x | gradient (beanPhi R) x ≠ 0}` of `beanPhi R`. -/
def U_bean (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | gradient (beanPhi R) x ≠ 0}

/-- Unfolding of `U_bean`. -/
lemma U_bean_def (R : ℝ) : U_bean R = {x | gradient (beanPhi R) x ≠ 0} := by unfold U_bean; rfl

/-- Membership characterization for `U_bean R`. -/
@[simp, grind =] lemma mem_U_bean_iff (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ U_bean R ↔ gradient (beanPhi R) x ≠ 0 := by unfold U_bean; rfl

/-- Openness of `U_bean R`. -/
theorem isOpen_U_bean (R : ℝ) : IsOpen (U_bean R) := by
  rw [U_bean_def]; exact isOpen_ne.preimage ((contDiff_beanPhi R).continuous_gradient (by simp))

/-- For `R ≠ 0`, the zero level set `{beanPhi R = 0}` lies inside `U_bean R`. -/
theorem zeroLevel_subset_U_bean {R : ℝ} (hR : R ≠ 0) :
    {x : EuclideanSpace ℝ (Fin 2) | beanPhi R x = 0} ⊆ U_bean R := fun x hx ↦
  (mem_U_bean_iff R x).mpr (beanPhi_gradient_ne_zero_of_eq_zero hR x hx).1

/-- Smooth normal-flux extension `g_{R,K}(x) = ⟪∇ u_K(x), ∇ φ_R(x)⟫ / ‖∇ φ_R(x)‖`. -/
noncomputable def mfgNeumannExt (R K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪gradient (mfgSolution K) x, gradient (beanPhi R) x⟫_ℝ / ‖gradient (beanPhi R) x‖

/-- Function-level unfolding of `mfgNeumannExt`. -/
lemma mfgNeumannExt_def (R K : ℝ) : mfgNeumannExt R K = fun x ↦
    ⟪gradient (mfgSolution K) x, gradient (beanPhi R) x⟫_ℝ / ‖gradient (beanPhi R) x‖ := by
  unfold mfgNeumannExt; rfl

/-- Pointwise evaluation of `mfgNeumannExt`. -/
@[simp, grind =] lemma mfgNeumannExt_apply (R K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfgNeumannExt R K x =
      ⟪gradient (mfgSolution K) x, gradient (beanPhi R) x⟫_ℝ / ‖gradient (beanPhi R) x‖ := by
  unfold mfgNeumannExt; rfl

/-- `C^∞` regularity of `mfgNeumannExt R K` on `U_bean R`. -/
theorem contDiffOn_mfgNeumannExt (R K : ℝ) : ContDiffOn ℝ ∞ (mfgNeumannExt R K) (U_bean R) := by
  rw [mfgNeumannExt_def]
  have hgu : ContDiff ℝ ∞ (gradient (mfgSolution K)) :=
    (contDiff_mfgSolution K).gradient_right (by simp)
  have hgφ : ContDiff ℝ ∞ (gradient (beanPhi R)) := (contDiff_beanPhi R).gradient_right (by simp)
  have hgrad : ∀ x ∈ U_bean R, gradient (beanPhi R) x ≠ 0 := fun x hx ↦ (mem_U_bean_iff R x).mp hx
  exact (hgu.contDiffOn.inner ℝ hgφ.contDiffOn).div
    (hgφ.contDiffOn.norm ℝ hgrad) (fun x hx ↦ norm_ne_zero_iff.mpr (hgrad x hx))

/-- Exact vanishing of `continuousNeumannResidual` for `mfgSolution K` and `mfgNeumannExt R K`
across `U_bean R` (and in particular on `{beanPhi R = 0}` when `R ≠ 0`). -/
theorem continuousNeumannResidual_mfgNeumannExt (R K : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ U_bean R) :
    continuousNeumannResidual (beanPhi R) (mfgSolution K) (mfgNeumannExt R K) x = 0 := by
  rw [continuousNeumannResidual_apply, mfgNeumannExt_apply,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ((mem_U_bean_iff R x).mp hx)), sub_self]

/-- Vanishing of `continuousNeumannResidual` on `{beanPhi R = 0}` whenever `R ≠ 0`. -/
theorem continuousNeumannResidual_mfgNeumannExt_of_eq_zero {R : ℝ} (hR : R ≠ 0) (K : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : beanPhi R x = 0) :
    continuousNeumannResidual (beanPhi R) (mfgSolution K) (mfgNeumannExt R K) x = 0 :=
  continuousNeumannResidual_mfgNeumannExt R K (zeroLevel_subset_U_bean hR hx)

end ManufacturedSolution

/-! ### 3. Joint Non-Vacuity Theorem on the Benchmark Bean Problem -/

section JointBenchmarkWitness

/-- Open level-set neighborhood `{x | beanPhi (1 / 2) x ∈ (-3 / 16, 1 / 2)}` excluding `0`. -/
def beanBandOpen : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | beanPhi (1 / 2) x ∈ Set.Ioo (-3 / 16 : ℝ) (1 / 2)}

/-- Unfolding of `beanBandOpen`. -/
lemma beanBandOpen_def : beanBandOpen = {x | beanPhi (1 / 2) x ∈ Set.Ioo (-3 / 16 : ℝ) (1 / 2)} :=
  by unfold beanBandOpen; rfl

/-- Membership characterization for `beanBandOpen`. -/
@[simp, grind =] lemma mem_beanBandOpen_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ beanBandOpen ↔ beanPhi (1 / 2) x ∈ Set.Ioo (-3 / 16 : ℝ) (1 / 2) := by
  unfold beanBandOpen; rfl

/-- Compact boundary band `{x | beanPhi (1 / 2) x ∈ [-1 / 8, 3 / 8]}` around `{beanPhi = 0}`. -/
def beanBandCompact : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | beanPhi (1 / 2) x ∈ Set.Icc (-1 / 8 : ℝ) (3 / 8)}

/-- Unfolding of `beanBandCompact`. -/
lemma beanBandCompact_def :
    beanBandCompact = {x | beanPhi (1 / 2) x ∈ Set.Icc (-1 / 8 : ℝ) (3 / 8)} := by
  unfold beanBandCompact; rfl
/-- Membership characterization for `beanBandCompact`. -/
@[simp, grind =] lemma mem_beanBandCompact_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ beanBandCompact ↔ beanPhi (1 / 2) x ∈ Set.Icc (-1 / 8 : ℝ) (3 / 8) := by
  unfold beanBandCompact; rfl

/-- Openness of `beanBandOpen`. -/
lemma isOpen_beanBandOpen : IsOpen beanBandOpen := by
  rw [beanBandOpen_def]; exact isOpen_Ioo.preimage (contDiff_beanPhi (1 / 2)).continuous

/-- Compactness of `beanBandCompact`. -/
lemma isCompact_beanBandCompact : IsCompact beanBandCompact := by
  have hclosed : IsClosed beanBandCompact := by
    rw [beanBandCompact_def]; exact isClosed_Icc.preimage (contDiff_beanPhi (1 / 2)).continuous
  refine (isCompact_closedBall 0
    (4 * max ((3 / 8 : ℝ) + (1 / 2 : ℝ) ^ 2) 0 +
      7 * max ((3 / 8 : ℝ) + (1 / 2 : ℝ) ^ 2) 0 ^ 2 + 1)).of_isClosed_subset hclosed fun x hx ↦
    beanSublevel_subset_closedBall (1 / 2) (3 / 8) ((mem_beanBandCompact_iff x).mp hx).2

/-- Inclusions `{beanPhi (1 / 2) = 0} ⊆ beanBandCompact ⊆ beanBandOpen ⊆ U_bean (1 / 2)`. -/
lemma beanBand_inclusions :
    {x : EuclideanSpace ℝ (Fin 2) | beanPhi (1 / 2) x = 0} ⊆ beanBandCompact ∧
      beanBandCompact ⊆ beanBandOpen ∧ beanBandOpen ⊆ U_bean (1 / 2) := by
  refine ⟨fun x hx ↦ by rw [mem_beanBandCompact_iff, hx]; norm_num, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_beanBandCompact_iff x).mp hx
    rw [mem_beanBandOpen_iff]; exact ⟨by linarith, by linarith⟩
  · rw [mem_U_bean_iff]; intro hgrad
    have hmem := ((mem_beanBandOpen_iff x).mp hx).1
    rw [(gradient_beanPhi_eq_zero_iff (1 / 2) x).mp hgrad, beanPhi_zero] at hmem; norm_num at hmem

/-- For small `h > 0`, every `α ∈ bdryOmega (beanPhi (1 / 2)) h` lies in `beanBandCompact`. -/
lemma exists_step_bdryOmega_subset_beanBandCompact :
    ∃ h_band > 0, ∀ h ∈ Set.Ioo 0 h_band, ∀ α ∈ bdryOmega (beanPhi (1 / 2)) h,
      gridPt h α ∈ beanBandCompact := by
  let φ := beanPhi (1 / 2)
  let B₁ : ℝ := (4 * (1 / 2 : ℝ) ^ 2 + 7 * (1 / 2 : ℝ) ^ 4 + 1) + 1
  have hcont : ContinuousOn (fun y ↦ ‖gradient φ y‖) (Metric.closedBall 0 B₁) :=
    ((contDiff_beanPhi (1 / 2)).continuous_gradient (by simp)).norm.continuousOn
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) B₁).exists_bound_of_continuousOn hcont
  let M₁ : ℝ := max M 0
  have hM₁_nonneg : 0 ≤ M₁ := le_max_right _ _
  let h_band : ℝ := min 1 (3 / (8 * (M₁ + 1)))
  refine ⟨h_band, lt_min zero_lt_one (by positivity), fun h hh α hα ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_le_one : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  have hh_le_M : h ≤ 3 / (8 * (M₁ + 1)) := hh.2.le.trans (min_le_right _ _)
  obtain ⟨δ, hδ, hδin⟩ := ((mem_bdryOmega_iff φ h).mp hα).2
  have hmem_ball : ∀ β ∈ omegaH φ h, gridPt h β ∈ Metric.closedBall 0 B₁ := fun β hβ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm := norm_gridPt_le_of_mem_omegaH_beanPhi (1 / 2) hh_pos hβ; dsimp [B₁]; linarith
  have hseg := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) B₁).segment_subset
    (hmem_ball α (mem_omegaH_of_mem_bdryOmega φ h hα))
    (hmem_ball (α + δ) (mem_omegaH_of_mem_omegaIn φ h hδin))
  have habs := abs_phi_bdryOmega_le hh_pos hα hδ hδin fun y hy ↦
    ⟨(hasGradientAt_beanPhi (1 / 2) y).differentiableAt, by
      have hyM := hM y (hseg hy); rw [Real.norm_eq_abs, abs_norm] at hyM
      exact hyM.trans (le_max_left M 0)⟩
  have hnonneg : 0 ≤ φ (gridPt h α) := nonneg_of_mem_bdryOmega φ h hα
  have hupper : φ (gridPt h α) ≤ 3 / 8 := by
    have h1 : φ (gridPt h α) ≤ M₁ * h := (le_abs_self _).trans habs
    have h2 : h * (8 * (M₁ + 1)) ≤ 3 := (le_div_iff₀ (by positivity)).mp hh_le_M
    nlinarith
  rw [mem_beanBandCompact_iff]; exact ⟨by linarith, hupper⟩

private lemma exists_posX_notMem_omegaIn {h : ℝ} (hh : 0 < h) :
    ∃ n : ℕ, (n : ℤ) • unitDir0 ∉ omegaIn (beanPhi (1 / 2)) h := by
  set B₀ : ℝ := 4 * (1 / 2 : ℝ) ^ 2 + 7 * (1 / 2 : ℝ) ^ 4 + 1
  let N : ℕ := Nat.ceil (B₀ / h) + 1
  refine ⟨N, fun hin ↦ ?_⟩
  have hNh : B₀ < (N : ℝ) * h := (div_lt_iff₀ hh).mp
    (by dsimp [N]; push_cast; linarith [Nat.le_ceil (B₀ / h)])
  have hcoord : gridPt h ((N : ℤ) • unitDir0) 0 = (N : ℝ) * h := by rw [← unitDir_zero]; simp
  have hle : (N : ℝ) * h ≤ ‖gridPt h ((N : ℤ) • unitDir0)‖ := by
    have hsq : ((N : ℝ) * h) ^ 2 ≤ ‖gridPt h ((N : ℤ) • unitDir0)‖ ^ 2 := by
      rw [← hcoord, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [sq_nonneg (gridPt h ((N : ℤ) • unitDir0) 1)]
    have hpos : 0 ≤ (N : ℝ) * h := by positivity
    nlinarith [norm_nonneg (gridPt h ((N : ℤ) • unitDir0))]
  have hmem := (beanDomain_subset_closedBall (1 / 2)).2
    (le_of_lt ((mem_omegaIn_iff (beanPhi (1 / 2)) h).mp hin))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  dsimp [B₀] at hNh
  linarith

private noncomputable def posXBoundaryIdx {h : ℝ} (hh : 0 < h) : ℕ :=
  @Nat.find _ (fun _ ↦ Classical.propDecidable _) (exists_posX_notMem_omegaIn hh)

/-- Positive `x`-axis boundary index `α(h) = (m(h) : ℤ) • unitDir0` on `beanPhi (1 / 2)` for
`0 < h` (totalized to `0` when `h ≤ 0`), defined as the least `m : ℕ` with
`(m : ℤ) • unitDir0 ∉ omegaIn (beanPhi (1 / 2)) h`. -/
noncomputable def posXBoundaryNode (h : ℝ) : Fin 2 → ℤ :=
  @dite _ (0 < h) (Classical.propDecidable _) (fun hh ↦ (posXBoundaryIdx hh : ℤ) • unitDir0)
    (fun _ ↦ 0)

private lemma beanPhi_half_gridPt_eq (h : ℝ) (a b : ℤ) :
    beanPhi (1 / 2) (gridPt h (a • unitDir0 + b • unitDir1)) =
      (4 / 5 : ℝ) * ((a : ℝ) * h) ^ 2 +
        ((b : ℝ) * h + (7 / 5 : ℝ) * ((a : ℝ) * h) ^ 2) ^ 2 - (1 / 4 : ℝ) := by
  have hc0 : gridPt h (a • unitDir0 + b • unitDir1) 0 = (a : ℝ) * h := by
    rw [← unitDir_zero, ← unitDir_one]; simp
  have hc1 : gridPt h (a • unitDir0 + b • unitDir1) 1 = (b : ℝ) * h := by
    rw [← unitDir_zero, ← unitDir_one]; simp
  rw [beanPhi_apply, hc0, hc1]; norm_num

/-- For every `h ∈ (0, 1 / 20)`, `posXBoundaryNode h` lies in `bdryOmega (beanPhi (1 / 2)) h` and
is **not** boundary-isolated in `omegaH (beanPhi (1 / 2)) h`. -/
theorem posXBoundaryNode_mem_bdryOmega_and_not_isolated {h : ℝ}
    (hh : h ∈ Set.Ioo (0 : ℝ) (1 / 20)) :
    posXBoundaryNode h ∈ bdryOmega (beanPhi (1 / 2)) h ∧
      ¬ IsBoundaryIsolated (omegaH (beanPhi (1 / 2)) h) (posXBoundaryNode h) := by
  obtain ⟨hh_pos, hh_lt⟩ := hh
  let φ := beanPhi (1 / 2)
  let m : ℕ := posXBoundaryIdx hh_pos
  have hpos_eq : posXBoundaryNode h = (m : ℤ) • unitDir0 := by
    unfold posXBoundaryNode
    split_ifs with h0
    · rfl
    · exact False.elim (h0 hh_pos)
  rw [hpos_eq]
  have hm_out : (m : ℤ) • unitDir0 ∉ omegaIn φ h :=
    @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (exists_posX_notMem_omegaIn hh_pos)
  have hm_min : ∀ n < m, (n : ℤ) • unitDir0 ∈ omegaIn φ h := fun n hn ↦
    not_not.mp (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _)
      (exists_posX_notMem_omegaIn hh_pos) n hn)
  have hm_ge : 4 ≤ m := by
    by_contra hlt; push Not at hlt
    apply hm_out; rw [mem_omegaIn_iff]
    have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hmh_lt : (m : ℝ) * h < 3 / 20 := by nlinarith
    have hmh_nn : 0 ≤ (m : ℝ) * h := by positivity
    have hsq : ((m : ℝ) * h) ^ 2 ≤ 9 / 400 := by nlinarith
    have heq := beanPhi_half_gridPt_eq h (m : ℤ) 0
    simp only [zero_smul, add_zero, Int.cast_natCast, Int.cast_zero, zero_mul, zero_add] at heq
    change beanPhi (1 / 2) (gridPt h ((m : ℤ) • unitDir0)) < 0
    rw [heq]; nlinarith [sq_nonneg ((m : ℝ) * h)]
  let k : ℕ := m - 1
  have hk_lt : k < m := by omega
  have hk2_lt : m - 2 < m := by omega
  have hk_in : (k : ℤ) • unitDir0 ∈ omegaIn φ h := hm_min k hk_lt
  have hk2_in : ((m - 2 : ℕ) : ℤ) • unitDir0 ∈ omegaIn φ h := hm_min (m - 2) hk2_lt
  have hbdry : (m : ℤ) • unitDir0 ∈ bdryOmega φ h := by
    refine (mem_bdryOmega_iff φ h).mpr ⟨hm_out, -unitDir0, by simp, ?_⟩
    have hstep : (m : ℤ) • unitDir0 + -unitDir0 = (k : ℤ) • unitDir0 := by
      have hm_eq : (m : ℤ) = (k : ℤ) + 1 := by omega
      rw [hm_eq]; module
    rwa [hstep]
  refine ⟨hbdry, ?_⟩
  rw [isBoundaryIsolated_iff]; push Not
  intro dir
  fin_cases dir
  · change ¬ IsBoundaryIsolatedDir (omegaH φ h) 0 ((m : ℤ) • unitDir0)
    rw [isBoundaryIsolatedDir_iff_mem_not]
    intro hIso
    apply hIso.2.2
    have hs1 : (m : ℤ) • unitDir0 - unitDir 0 = (k : ℤ) • unitDir0 := by
      rw [unitDir_zero]
      have hm_eq : (m : ℤ) = (k : ℤ) + 1 := by omega
      rw [hm_eq]; module
    have hs2 : (m : ℤ) • unitDir0 - (2 : ℤ) • unitDir 0 = ((m - 2 : ℕ) : ℤ) • unitDir0 := by
      rw [unitDir_zero]
      have hm_eq : (m : ℤ) = ((m - 2 : ℕ) : ℤ) + 2 := by omega
      rw [hm_eq]; module
    rw [hs1, hs2]
    exact ⟨mem_omegaH_of_mem_omegaIn φ h hk_in, mem_omegaH_of_mem_omegaIn φ h hk2_in⟩
  · change ¬ IsBoundaryIsolatedDir (omegaH φ h) 1 ((m : ℤ) • unitDir0)
    rw [isBoundaryIsolatedDir_iff_mem_not]
    intro hIso
    apply hIso.2.2
    have hmh_ge : (2 / 5 : ℝ) < (m : ℝ) * h := by
      by_contra hle; push Not at hle
      apply hm_out; rw [mem_omegaIn_iff]
      have hmh_nn : 0 ≤ (m : ℝ) * h := by positivity
      have hsq : ((m : ℝ) * h) ^ 2 ≤ 4 / 25 := by nlinarith
      have heq := beanPhi_half_gridPt_eq h (m : ℤ) 0
      simp only [zero_smul, add_zero, Int.cast_natCast, Int.cast_zero, zero_mul, zero_add] at heq
      change beanPhi (1 / 2) (gridPt h ((m : ℤ) • unitDir0)) < 0
      rw [heq]; nlinarith [sq_nonneg ((m : ℝ) * h)]
    have hkh_gt : (7 / 20 : ℝ) < (k : ℝ) * h := by
      have hmk : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast (by omega : m = k + 1)
      nlinarith
    have hk_phi : (4 / 5 : ℝ) * ((k : ℝ) * h) ^ 2 +
        ((7 / 5 : ℝ) * ((k : ℝ) * h) ^ 2) ^ 2 - (1 / 4 : ℝ) < 0 := by
      have hin := (mem_omegaIn_iff φ h).mp hk_in
      have heq := beanPhi_half_gridPt_eq h (k : ℤ) 0
      simp only [zero_smul, add_zero, Int.cast_natCast, Int.cast_zero, zero_mul, zero_add] at heq
      change beanPhi (1 / 2) (gridPt h ((k : ℤ) • unitDir0)) < 0 at hin
      rwa [heq] at hin
    have hshift_in : ∀ s : ℤ, s = -1 ∨ s = -2 →
        (k : ℤ) • unitDir0 + s • unitDir1 ∈ omegaIn φ h := by
      intro s hs
      rw [mem_omegaIn_iff]; change beanPhi (1 / 2) (gridPt h _) < 0
      rw [beanPhi_half_gridPt_eq, Int.cast_natCast]
      have hkh_sq : (49 / 400 : ℝ) < ((k : ℝ) * h) ^ 2 := by nlinarith
      rcases hs with rfl | rfl <;> norm_num <;> nlinarith
    have h1_mem : (m : ℤ) • unitDir0 - unitDir 1 ∈ omegaH φ h := by
      have eq1 : (m : ℤ) • unitDir0 - unitDir 1 =
          ((k : ℤ) • unitDir0 + (-1 : ℤ) • unitDir1) + unitDir 0 := by
        rw [unitDir_zero, unitDir_one]
        have hm_eq : (m : ℤ) = (k : ℤ) + 1 := by omega
        rw [hm_eq]; module
      rw [eq1]
      exact mem_omegaH_add_unitDir_of_mem_omegaIn φ h (hshift_in (-1) (Or.inl rfl)) 0
    have h2_mem : (m : ℤ) • unitDir0 - (2 : ℤ) • unitDir 1 ∈ omegaH φ h := by
      have eq2 : (m : ℤ) • unitDir0 - (2 : ℤ) • unitDir 1 =
          ((k : ℤ) • unitDir0 + (-2 : ℤ) • unitDir1) + unitDir 0 := by
        rw [unitDir_zero, unitDir_one]
        have hm_eq : (m : ℤ) = (k : ℤ) + 1 := by omega
        rw [hm_eq]; module
      rw [eq2]
      exact mem_omegaH_add_unitDir_of_mem_omegaIn φ h (hshift_in (-2) (Or.inr rfl)) 0
    exact ⟨h1_mem, h2_mem⟩

/-- **Joint Non-Vacuity Theorem on the Benchmark Bean Domain**:
For `φ = beanPhi (1 / 2)`, `u = mfgSolution (Real.pi / (4 / 5))`,
`f = mfgRhs (Real.pi / (4 / 5))`, `g = mfgNeumannExt (1 / 2) (Real.pi / (4 / 5))`, and
`τ = 1 / 10`, non-convexity, finite nonempty computational domains, global `O(h²)` interior
consistency, uniform `τ`-threshold interior coupling, concrete non-isolated boundary nodes
`posXBoundaryNode h ∈ bdryOmega φ h` with unconditional `O(h³)` bounds and `=O[𝓝[>] 0] (h³)`
asymptotics, and uniform `O(h³)` (non-isolated) / `O(h²)` (general) boundary consistency hold
simultaneously for both `tauCoupledNode` and `nearestGridNode` across `h ∈ (0, h₁)`. -/
theorem bean_mfg_joint_consistency_and_coupling_witness :
    let φ := beanPhi (1 / 2)
    let K := Real.pi / (4 / 5 : ℝ)
    let u := mfgSolution K
    let f := mfgRhs K
    let g := mfgNeumannExt (1 / 2) K
    ¬ Convex ℝ {x | φ x < 0} ∧ IsOpen beanBandOpen ∧ IsCompact beanBandCompact ∧
      {x | φ x = 0} ⊆ beanBandCompact ∧ beanBandCompact ⊆ beanBandOpen ∧
      ContDiffOn ℝ ∞ g beanBandOpen ∧
      (∀ x ∈ beanBandOpen, gradient φ x ≠ 0 ∧ continuousNeumannResidual φ u g x = 0) ∧
      (∀ h > 0, (omegaH φ h).Finite ∧ (omegaIn φ h).Nonempty ∧ (bdryOmega φ h).Nonempty) ∧
      (∀ h > 0, ∀ α ∈ omegaIn φ h,
        |interiorEquationResidual h f (u ∘ gridPt h) α| ≤ (K ^ 4 / 6) * h ^ 2) ∧
      ((fun h : ℝ ↦
          boundaryEquationResidual φ g (tauCoupledNode φ h (1 / 10)) h (u ∘ gridPt h)
            (posXBoundaryNode h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) ∧
      ((fun h : ℝ ↦
          boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h)
            (posXBoundaryNode h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) ∧
      ∃ h₁ > 0, ∃ C₀ > 0, ∃ C₃ ≥ 0, ∃ C₂ ≥ 0, ∀ h ∈ Set.Ioo 0 h₁,
        (posXBoundaryNode h ∈ bdryOmega φ h ∧
          ¬ IsBoundaryIsolated (omegaH φ h) (posXBoundaryNode h) ∧
          |boundaryEquationResidual φ g (tauCoupledNode φ h (1 / 10)) h (u ∘ gridPt h)
              (posXBoundaryNode h)| ≤ C₃ * h ^ 3 ∧
          |boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h)
              (posXBoundaryNode h)| ≤ C₃ * h ^ 3) ∧
        ∀ α ∈ bdryOmega φ h,
          gridPt h α ∈ beanBandCompact ∧ (tauCoupledSet φ h (1 / 10)).Nonempty ∧
          tauCoupledNode φ h (1 / 10) α ∈ omegaIn φ h ∧
          (1 / 10 : ℝ) * h ≤ |φ (gridPt h (tauCoupledNode φ h (1 / 10) α))| ∧
          ‖gridPt h α - gridPt h (tauCoupledNode φ h (1 / 10) α)‖ ≤ C₀ * h ∧
          (¬ IsBoundaryIsolated (omegaH φ h) α →
            |boundaryEquationResidual φ g (tauCoupledNode φ h (1 / 10)) h (u ∘ gridPt h) α| ≤
                C₃ * h ^ 3 ∧
              |boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h) α| ≤
                C₃ * h ^ 3) ∧
          |boundaryEquationResidual φ g (tauCoupledNode φ h (1 / 10)) h (u ∘ gridPt h) α| ≤
              C₂ * h ^ 2 ∧
          |boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h) α| ≤
              C₂ * h ^ 2 := by
  dsimp only
  let φ := beanPhi (1 / 2); let K := Real.pi / (4 / 5 : ℝ)
  let u := mfgSolution K; let f := mfgRhs K; let g := mfgNeumannExt (1 / 2) K
  obtain ⟨hzero_sub, hK_sub, hU_sub⟩ := beanBand_inclusions
  have hU_open := isOpen_beanBandOpen; have hK_cpt := isCompact_beanBandCompact
  have hg_cd : ContDiffOn ℝ ∞ g beanBandOpen := (contDiffOn_mfgNeumannExt (1 / 2) K).mono hU_sub
  have hU_props : ∀ x ∈ beanBandOpen, gradient φ x ≠ 0 ∧ continuousNeumannResidual φ u g x = 0 :=
    fun x hx ↦ ⟨(mem_U_bean_iff (1 / 2) x).mp (hU_sub hx),
      continuousNeumannResidual_mfgNeumannExt (1 / 2) K (hU_sub hx)⟩
  have hfderiv_ne : ∀ x ∈ beanBandOpen, φ x = 0 → fderiv ℝ φ x ≠ 0 := fun x hx _ ↦
    mt TauCeti.gradient_eq_zero_iff.mpr (hU_props x hx).1
  have hNeumann : ∀ x ∈ beanBandOpen, φ x = 0 → continuousNeumannResidual φ u g x = 0 :=
    fun x hx _ ↦ (hU_props x hx).2
  obtain ⟨r₀, hr₀, hcthick⟩ := hK_cpt.exists_cthickening_subset_open hU_open hK_sub
  have hball_U : ∀ x ∈ beanBandCompact, Metric.closedBall x r₀ ⊆ beanBandOpen := fun x hx y hy ↦
    hcthick (Metric.mem_cthickening_of_dist_le y x r₀ beanBandCompact hx
      (Metric.mem_closedBall.mp hy))
  have hφ_cd3 : ContDiffOn ℝ 3 φ beanBandOpen :=
    ((contDiff_beanPhi (1 / 2)).of_le (by simp)).contDiffOn
  have hu_cd3 : ContDiffOn ℝ 3 u beanBandOpen :=
    ((contDiff_mfgSolution K).of_le (by simp)).contDiffOn
  have hg_cd2 : ContDiffOn ℝ 2 g beanBandOpen := hg_cd.of_le (by simp)
  obtain ⟨C₀, hC₀_pos, h₀, hh₀_pos, htau⟩ := tauCoupledNode_norm_sub_le_of_compact
    hU_open hK_cpt hr₀ hball_U (hφ_cd3.of_le (by norm_num))
    (fun x hx _ ↦ (hU_props x hx).1) (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨h_band, hh_band, hband⟩ := exists_step_bdryOmega_subset_beanBandCompact
  let C_max : ℝ := max C₀ 1
  have hC_max_nonneg : 0 ≤ C_max := le_trans hC₀_pos.le (le_max_left _ _)
  obtain ⟨hMax₃, hhMax₃, C₃, hC₃, hbd₃⟩ := abs_boundaryEquationResidual_le_of_not_isolated
    hU_open hK_cpt hK_sub hφ_cd3 hu_cd3 hg_cd2 hfderiv_ne hNeumann hC_max_nonneg
  obtain ⟨hMax₂, hhMax₂, C₂, hC₂, hbd₂⟩ := abs_boundaryEquationResidual_le_of_isolated
    hU_open hK_cpt hK_sub hφ_cd3 hu_cd3 hg_cd2 hfderiv_ne hNeumann hC_max_nonneg
  let h₁ : ℝ := min (min (min h_band h₀) (1 / 20)) (min hMax₃ hMax₂)
  have hh₁ : 0 < h₁ :=
    lt_min (lt_min (lt_min hh_band hh₀_pos) (by norm_num)) (lt_min hhMax₃ hhMax₂)
  have h_all : ∀ h ∈ Set.Ioo 0 h₁, ∀ α ∈ bdryOmega φ h,
      gridPt h α ∈ beanBandCompact ∧ (tauCoupledSet φ h (1 / 10)).Nonempty ∧
      tauCoupledNode φ h (1 / 10) α ∈ omegaIn φ h ∧
      (1 / 10 : ℝ) * h ≤ |φ (gridPt h (tauCoupledNode φ h (1 / 10) α))| ∧
      ‖gridPt h α - gridPt h (tauCoupledNode φ h (1 / 10) α)‖ ≤ C₀ * h ∧
      (¬ IsBoundaryIsolated (omegaH φ h) α →
        |boundaryEquationResidual φ g (tauCoupledNode φ h (1 / 10)) h (u ∘ gridPt h) α| ≤
            C₃ * h ^ 3 ∧
          |boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h) α| ≤
            C₃ * h ^ 3) ∧
      |boundaryEquationResidual φ g (tauCoupledNode φ h (1 / 10)) h (u ∘ gridPt h) α| ≤
          C₂ * h ^ 2 ∧
      |boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h) α| ≤
          C₂ * h ^ 2 := fun h hh α hα ↦ by
    have hh_pos : 0 < h := hh.1
    have hh_band_mem : h ∈ Set.Ioo 0 h_band :=
      ⟨hh_pos, hh.2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))⟩
    have hh₀_mem : h ∈ Set.Ioo 0 h₀ :=
      ⟨hh_pos, hh.2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))⟩
    have hh₃_le : h ≤ hMax₃ := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh₂_le : h ≤ hMax₂ := hh.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hαK : gridPt h α ∈ beanBandCompact := hband h hh_band_mem α hα
    obtain ⟨htau_ne, htau_in, htau_ge, htau_dist⟩ := htau h hh₀_mem α hα hαK
    have htau_dist_max : ‖gridPt h α - gridPt h (tauCoupledNode φ h (1 / 10) α)‖ ≤ C_max * h :=
      htau_dist.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hh_pos.le)
    have hnear_in : nearestGridNode (omegaIn φ h) α ∈ omegaIn φ h :=
      nearestGridNode_mem (omegaIn_nonempty_of_mem_bdryOmega φ h hα) α
    have hnear_dist_max :
        ‖gridPt h α - gridPt h (nearestGridNode (omegaIn φ h) α)‖ ≤ C_max * h := by
      rw [norm_gridPt_sub_nearestInteriorNode_eq hh_pos hα]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right C₀ 1) hh_pos.le
    exact ⟨hαK, htau_ne, htau_in, htau_ge, htau_dist, fun hNotIso ↦
      ⟨hbd₃ hh_pos hh₃_le hα hNotIso htau_in hαK htau_dist_max,
       hbd₃ hh_pos hh₃_le hα hNotIso hnear_in hαK hnear_dist_max⟩,
      hbd₂ hh_pos hh₂_le hα htau_in hαK htau_dist_max,
      hbd₂ hh_pos hh₂_le hα hnear_in hαK hnear_dist_max⟩
  have hbigO_tau : (fun h : ℝ ↦
      boundaryEquationResidual φ g (tauCoupledNode φ h (1 / 10)) h (u ∘ gridPt h)
        (posXBoundaryNode h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
    refine boundaryEquationResidual_isBigO_of_not_isolated hU_open hK_cpt hK_sub hφ_cd3 hu_cd3
      hg_cd2 hfderiv_ne hNeumann hC₀_pos.le ?_
    filter_upwards [Ioo_mem_nhdsGT hh₁] with h hh
    have hh20 : h ∈ Set.Ioo (0 : ℝ) (1 / 20) :=
      ⟨hh.1, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    obtain ⟨hbd, hnotiso⟩ := posXBoundaryNode_mem_bdryOmega_and_not_isolated hh20
    obtain ⟨hK_mem, _, htau_in, _, htau_dist, _⟩ := h_all h hh (posXBoundaryNode h) hbd
    exact ⟨hbd, hnotiso, htau_in, hK_mem, htau_dist⟩
  have hbigO_near : (fun h : ℝ ↦
      boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h)
        (posXBoundaryNode h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
    refine boundaryEquationResidual_nearestGridNode_isBigO_of_not_isolated hU_open hK_cpt hK_sub
      hφ_cd3 hu_cd3 hg_cd2 hfderiv_ne hNeumann ?_
    filter_upwards [Ioo_mem_nhdsGT hh₁] with h hh
    have hh20 : h ∈ Set.Ioo (0 : ℝ) (1 / 20) :=
      ⟨hh.1, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    obtain ⟨hbd, hnotiso⟩ := posXBoundaryNode_mem_bdryOmega_and_not_isolated hh20
    exact ⟨hbd, hnotiso, (h_all h hh (posXBoundaryNode h) hbd).1⟩
  refine ⟨beanDomain_nonConvex, hU_open, hK_cpt, hzero_sub, hK_sub, hg_cd, hU_props,
    fun h hh ↦ ⟨finite_omegaH_beanPhi (1 / 2) hh, ⟨0, (beanDomain_nonempty (by norm_num)).2 h⟩,
      bdryOmega_beanPhi_nonempty (by norm_num) hh⟩,
    fun h hh α _ ↦ abs_interiorEquationResidual_mfgSolution_le K hh α,
    hbigO_tau, hbigO_near,
    h₁, hh₁, C₀, hC₀_pos, C₃, hC₃, C₂, hC₂, fun h hh ↦ ⟨?_, h_all h hh⟩⟩
  have hh20 : h ∈ Set.Ioo (0 : ℝ) (1 / 20) :=
    ⟨hh.1, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨hbd, hnotiso⟩ := posXBoundaryNode_mem_bdryOmega_and_not_isolated hh20
  obtain ⟨h3_tau, h3_near⟩ := (h_all h hh (posXBoundaryNode h) hbd).2.2.2.2.2.1 hnotiso
  exact ⟨hbd, hnotiso, h3_tau, h3_near⟩

end JointBenchmarkWitness

/-! ### 4. Coarse-Grid Boundary-Isolated Nodes and Shared-Zero Rank Deficiency -/

section ConcreteDiscreteWitnesses

private lemma isBoundaryIsolatedDir_of_notMem_neighbors {Ω : Set (Fin 2 → ℤ)} {k : Fin 2}
    {α : Fin 2 → ℤ} (hp : α + unitDir k ∉ Ω) (hm : α - unitDir k ∉ Ω) :
    IsBoundaryIsolatedDir Ω k α := by
  rw [isBoundaryIsolatedDir_iff_mem_not]; exact ⟨fun h ↦ hp h.1, fun h ↦ hp h.1, fun h ↦ hm h.1⟩

private lemma notMem_omegaH_of_five_nonneg {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h : ℝ}
    {β : Fin 2 → ℤ} (h0 : 0 ≤ φ (gridPt h β)) (hp0 : 0 ≤ φ (gridPt h (β + unitDir0)))
    (hp1 : 0 ≤ φ (gridPt h (β + unitDir1))) (hm0 : 0 ≤ φ (gridPt h (β - unitDir0)))
    (hm1 : 0 ≤ φ (gridPt h (β - unitDir1))) : β ∉ omegaH φ h := by
  rw [mem_omegaH_iff, mem_omegaIn_iff, mem_bdryOmega_iff, mem_omegaIn_iff]
  rintro (hlt | ⟨_, δ, hδ, hδlt⟩); · linarith
  rw [mem_omegaIn_iff] at hδlt
  rcases mem_unitDirs_iff.mp hδ with rfl | rfl | rfl | rfl <;>
    first | linarith | (rw [← sub_eq_add_neg] at hδlt; linarith)

private lemma beanPhi_half_seventh_eq (m n : ℤ) :
    beanPhi (1 / 2) (gridPt (1 / 7) ![m, n]) =
      (4 / 5 : ℝ) * ((m : ℝ) * (1 / 7)) ^ 2 +
        ((n : ℝ) * (1 / 7) + (7 / 5 : ℝ) * ((m : ℝ) * (1 / 7)) ^ 2) ^ 2 - (1 / 2) ^ 2 := by
  simp [beanPhi_apply]

private lemma vec2_add_unitDir0 (m n : ℤ) : ![m, n] + unitDir0 = ![m + 1, n] := by
  rw [← unitDir_zero]; ext k; fin_cases k <;> simp

private lemma vec2_sub_unitDir0 (m n : ℤ) : ![m, n] - unitDir0 = ![m - 1, n] := by
  rw [← unitDir_zero]; ext k; fin_cases k <;> simp

private lemma vec2_add_unitDir1 (m n : ℤ) : ![m, n] + unitDir1 = ![m, n + 1] := by
  rw [← unitDir_one]; ext k; fin_cases k <;> simp

private lemma vec2_sub_unitDir1 (m n : ℤ) : ![m, n] - unitDir1 = ![m, n - 1] := by
  rw [← unitDir_one]; ext k; fin_cases k <;> simp

private lemma notMem_omegaH_beanPhi_seventh {m n : ℤ}
    (h0 : 0 ≤ beanPhi (1 / 2) (gridPt (1 / 7) ![m, n]))
    (hp0 : 0 ≤ beanPhi (1 / 2) (gridPt (1 / 7) ![m + 1, n]))
    (hp1 : 0 ≤ beanPhi (1 / 2) (gridPt (1 / 7) ![m, n + 1]))
    (hm0 : 0 ≤ beanPhi (1 / 2) (gridPt (1 / 7) ![m - 1, n]))
    (hm1 : 0 ≤ beanPhi (1 / 2) (gridPt (1 / 7) ![m, n - 1])) :
    (![m, n] : Fin 2 → ℤ) ∉ omegaH (beanPhi (1 / 2)) (1 / 7) :=
  notMem_omegaH_of_five_nonneg h0 (by rwa [vec2_add_unitDir0]) (by rwa [vec2_add_unitDir1])
    (by rwa [vec2_sub_unitDir0]) (by rwa [vec2_sub_unitDir1])

/-- **Coarse-grid boundary-isolated point witness (`h = 1 / 7`)**:
On `beanPhi (1 / 2)` at step size `h = 1 / 7`, `![3, -5]` and `![-3, -5]` both belong to
`bdryOmega (beanPhi (1 / 2)) (1 / 7)` and are boundary-isolated in coordinate direction `0`. -/
theorem beanPhi_coarse_grid_boundaryIsolated_witness :
    let φ := beanPhi (1 / 2)
    let h : ℝ := 1 / 7
    (![3, -5] : Fin 2 → ℤ) ≠ ![-3, -5] ∧
      (![3, -5] : Fin 2 → ℤ) ∈ bdryOmega φ h ∧ (![-3, -5] : Fin 2 → ℤ) ∈ bdryOmega φ h ∧
      IsBoundaryIsolatedDir (omegaH φ h) 0 ![3, -5] ∧
      IsBoundaryIsolatedDir (omegaH φ h) 0 ![-3, -5] ∧
      IsBoundaryIsolated (omegaH φ h) ![3, -5] ∧
      IsBoundaryIsolated (omegaH φ h) ![-3, -5] := by
  dsimp only
  have hne : (![3, -5] : Fin 2 → ℤ) ≠ ![-3, -5] := fun heq ↦ by
    have h0 := congrFun heq 0; norm_num at h0
  have h_pos_bd : (![3, -5] : Fin 2 → ℤ) ∈ bdryOmega (beanPhi (1 / 2)) (1 / 7) :=
    (mem_bdryOmega_iff _ _).mpr ⟨by rw [mem_omegaIn_iff, beanPhi_half_seventh_eq]; norm_num,
      unitDir1, by simp,
      by rw [mem_omegaIn_iff, vec2_add_unitDir1, beanPhi_half_seventh_eq]; norm_num⟩
  have h_neg_bd : (![-3, -5] : Fin 2 → ℤ) ∈ bdryOmega (beanPhi (1 / 2)) (1 / 7) :=
    (mem_bdryOmega_iff _ _).mpr ⟨by rw [mem_omegaIn_iff, beanPhi_half_seventh_eq]; norm_num,
      unitDir1, by simp,
      by rw [mem_omegaIn_iff, vec2_add_unitDir1, beanPhi_half_seventh_eq]; norm_num⟩
  have h4_out : (![4, -5] : Fin 2 → ℤ) ∉ omegaH (beanPhi (1 / 2)) (1 / 7) := by
    apply notMem_omegaH_beanPhi_seventh <;> (rw [beanPhi_half_seventh_eq]; norm_num)
  have h2_out : (![2, -5] : Fin 2 → ℤ) ∉ omegaH (beanPhi (1 / 2)) (1 / 7) := by
    apply notMem_omegaH_beanPhi_seventh <;> (rw [beanPhi_half_seventh_eq]; norm_num)
  have hm4_out : (![-4, -5] : Fin 2 → ℤ) ∉ omegaH (beanPhi (1 / 2)) (1 / 7) := by
    apply notMem_omegaH_beanPhi_seventh <;> (rw [beanPhi_half_seventh_eq]; norm_num)
  have hm2_out : (![-2, -5] : Fin 2 → ℤ) ∉ omegaH (beanPhi (1 / 2)) (1 / 7) := by
    apply notMem_omegaH_beanPhi_seventh <;> (rw [beanPhi_half_seventh_eq]; norm_num)
  have hiso_pos : IsBoundaryIsolatedDir (omegaH (beanPhi (1 / 2)) (1 / 7)) 0 ![3, -5] :=
    isBoundaryIsolatedDir_of_notMem_neighbors
      (by rwa [unitDir_zero, vec2_add_unitDir0]) (by rwa [unitDir_zero, vec2_sub_unitDir0])
  have hiso_neg : IsBoundaryIsolatedDir (omegaH (beanPhi (1 / 2)) (1 / 7)) 0 ![-3, -5] :=
    isBoundaryIsolatedDir_of_notMem_neighbors
      (by rwa [unitDir_zero, vec2_add_unitDir0]) (by rwa [unitDir_zero, vec2_sub_unitDir0])
  exact ⟨hne, h_pos_bd, h_neg_bd, hiso_pos, hiso_neg,
    (isBoundaryIsolated_iff _ _).mpr ⟨0, hiso_pos⟩,
    (isBoundaryIsolated_iff _ _).mpr ⟨0, hiso_neg⟩⟩

/-- Canonical `Fintype` instance on `omegaH (beanPhi 1) 1` from `finite_omegaH_beanPhi`. -/
noncomputable instance instFintypeOmegaHBeanPhiOne : Fintype (omegaH (beanPhi 1) 1) :=
  (finite_omegaH_beanPhi 1 zero_lt_one).fintype

/-- **Concrete shared-zero rank-deficiency witness (`beanPhi 1`, `h = 1`)**:
On `φ = beanPhi 1` at `h = 1`, `![1, 0]` and `![-1, 0]` are distinct boundary nodes in
`bdryOmega φ 1` with `φ > 0`, while `![0, 1] ∈ bdryOmega φ 1` has `φ = 0`. Sharing a coupled
node on `{φ = 0}` yields `(phiFDMatrix φ α₀ 1).det = 0` and `¬ IsUnit (phiFDMatrix φ α₀ 1)`. -/
theorem beanPhi_one_rank_deficient_witness :
    ∃ α₁ α₂ : ↥(omegaH (beanPhi 1) 1),
      α₁.1 ∈ bdryOmega (beanPhi 1) 1 ∧ α₂.1 ∈ bdryOmega (beanPhi 1) 1 ∧ α₁ ≠ α₂ ∧
      0 < beanPhi 1 (gridPt 1 α₁.1) ∧ 0 < beanPhi 1 (gridPt 1 α₂.1) ∧
      (![0, 1] : Fin 2 → ℤ) ∈ bdryOmega (beanPhi 1) 1 ∧
      beanPhi 1 (gridPt 1 (![0, 1] : Fin 2 → ℤ)) = 0 ∧
      (phiFDMatrix (beanPhi 1) (fun _ ↦ ![0, 1]) 1).det = 0 ∧
      ¬ IsUnit (phiFDMatrix (beanPhi 1) (fun _ ↦ ![0, 1]) 1) := by
  have h0_in : (![0, 0] : Fin 2 → ℤ) ∈ omegaIn (beanPhi 1) 1 := by
    rw [mem_omegaIn_iff]; simp [beanPhi_apply]
  have h1_bd : (![1, 0] : Fin 2 → ℤ) ∈ bdryOmega (beanPhi 1) 1 :=
    (mem_bdryOmega_iff _ _).mpr
      ⟨by rw [mem_omegaIn_iff]; simp [beanPhi_apply]; norm_num, -unitDir0, by simp,
        by rw [← sub_eq_add_neg, vec2_sub_unitDir0, sub_self]; exact h0_in⟩
  have hm1_bd : (![-1, 0] : Fin 2 → ℤ) ∈ bdryOmega (beanPhi 1) 1 :=
    (mem_bdryOmega_iff _ _).mpr
      ⟨by rw [mem_omegaIn_iff]; simp [beanPhi_apply]; norm_num, unitDir0, by simp,
        by rw [vec2_add_unitDir0, neg_add_cancel]; exact h0_in⟩
  have h01_bd : (![0, 1] : Fin 2 → ℤ) ∈ bdryOmega (beanPhi 1) 1 :=
    (mem_bdryOmega_iff _ _).mpr
      ⟨by rw [mem_omegaIn_iff]; simp [beanPhi_apply], -unitDir1, by simp,
        by rw [← sub_eq_add_neg, vec2_sub_unitDir1, sub_self]; exact h0_in⟩
  let α₁ : ↥(omegaH (beanPhi 1) 1) := ⟨![1, 0], mem_omegaH_of_mem_bdryOmega _ 1 h1_bd⟩
  let α₂ : ↥(omegaH (beanPhi 1) 1) := ⟨![-1, 0], mem_omegaH_of_mem_bdryOmega _ 1 hm1_bd⟩
  have hne : α₁ ≠ α₂ := fun heq ↦ by
    have h0 := congrFun (congrArg Subtype.val heq) 0; norm_num [α₁, α₂] at h0
  have hpos1 : 0 < beanPhi 1 (gridPt 1 α₁.1) := by simp [α₁, beanPhi_apply]; norm_num
  have hpos2 : 0 < beanPhi 1 (gridPt 1 α₂.1) := by simp [α₂, beanPhi_apply]; norm_num
  have hzero : beanPhi 1 (gridPt 1 (![0, 1] : Fin 2 → ℤ)) = 0 := by simp [beanPhi_apply]
  exact ⟨α₁, α₂, h1_bd, hm1_bd, hne, hpos1, hpos2, h01_bd, hzero,
    phiFDMatrix_det_eq_zero_of_shared_zero h1_bd hm1_bd hne rfl hzero,
    not_isUnit_phiFDMatrix_of_shared_zero h1_bd hm1_bd hne rfl hzero⟩

end ConcreteDiscreteWitnesses

end Papers.arxiv_2609_28313
