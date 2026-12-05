module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Morsalani and Mohammed Barkatou, "Non-Autonomous Return Dynamics for Nested Convex
Bodies: Cubic Tangency, Summable Geometric Variation, and Critical Regimes", arXiv:2604.09872 (v2),
https://arxiv.org/abs/2604.09872v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_09872.C2Norm

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometric Transition Maps Between Nested Convex Boundaries

This module formalizes the local geometric transition between consecutive nested planar convex
bodies sharing a common tangency point at the origin, represented locally as graphs
$c_k(x) = (x, f_k(x))$ over a symmetric interval $I_{\rho_0} = (-\rho_0, \rho_0)$ with uniform
$C^2$ bound $M_2$.

## Main declarations

* `Papers.arxiv_2604_09872.NestedConvexGraphs`: canonical family of nested concave $C^2$-bounded
  local boundary graphs with $f_k(0) = f_k'(0) = 0$.
* `Papers.arxiv_2604_09872.graphPt`, `Papers.arxiv_2604_09872.localBody`,
  `Papers.arxiv_2604_09872.unnormalizedNormal`, `Papers.arxiv_2604_09872.outwardNormal`,
  `Papers.arxiv_2604_09872.convex_localBody`, `Papers.arxiv_2604_09872.localBody_nested`,
  `Papers.arxiv_2604_09872.norm_outwardNormal`,
  `Papers.arxiv_2604_09872.inner_sub_graphPt_outwardNormal_le_zero`: planar Euclidean geometry
  and supporting outward unit normals.
* `Papers.arxiv_2604_09872.NestedConvexGraphs.geomVariation`: consecutive $C^2$ geometric
  variation $\varepsilon_k = \|f_{k+1} - f_k\|_{C^2(I_{\rho_0})}$.
* `Papers.arxiv_2604_09872.uniformRadius`,
  `Papers.arxiv_2604_09872.uniform_normal_intersection`,
  `Papers.arxiv_2604_09872.NestedConvexGraphs.normalParam`,
  `Papers.arxiv_2604_09872.NestedConvexGraphs.normalTargetX`,
  `Papers.arxiv_2604_09872.NestedConvexGraphs.geomTransition`: uniform local existence,
  chart-local uniqueness, and quantitative bounds for the normal transition $\mathcal{G}_k$.
* `Papers.arxiv_2604_09872.offset_independence`,
  `Papers.arxiv_2604_09872.geomTransition_offset_independence`: independence of the first
  intersection of an inward normal ray from a parallel offset boundary on the offset distance
  $d > 0$.
* `Papers.arxiv_2604_09872.signedArclength`,
  `Papers.arxiv_2604_09872.NestedConvexGraphs.arclengthInv`,
  `Papers.arxiv_2604_09872.NestedConvexGraphs.scalarTransition`,
  `Papers.arxiv_2604_09872.NestedConvexGraphs.defectConst`,
  `Papers.arxiv_2604_09872.abs_scalarTransition_sub_le`,
  `Papers.arxiv_2604_09872.transition_defect`: signed arclength parametrization, scalar
  transition map $G_k = s_{k+1} \circ X_k \circ s_k^{-1}$, and uniform cubic
  transition-defect estimate $|G_k(s) - s| \le C \varepsilon_k |s|^3$.
* `Papers.arxiv_2604_09872.contDiffAt_normalParam_zero`,
  `Papers.arxiv_2604_09872.contDiffAt_normalTargetX_zero`,
  `Papers.arxiv_2604_09872.contDiffAt_signedArclength_zero`,
  `Papers.arxiv_2604_09872.contDiffAt_arclengthInv_zero`,
  `Papers.arxiv_2604_09872.contDiffAt_scalarTransition_zero`,
  `Papers.arxiv_2604_09872.parabolic_tangency`, `Papers.arxiv_2604_09872.diagonal_vanishing`:
  IFT regularity transfer, parabolic 2-jet at $0$, and diagonal vanishing when $f_{k+1} = f_k$.
* `Papers.arxiv_2604_09872.NestedConvexGraphs.normalizedDefect`,
  `Papers.arxiv_2604_09872.normalizedDefect_nonneg`,
  `Papers.arxiv_2604_09872.normalizedDefect_le`,
  `Papers.arxiv_2604_09872.abs_scalarTransition_sub_le_normalizedDefect`: normalized transition
  defect $D_k(r) = \sup_{0 < |s| \le r} |G_k(s) - s| / |s|^3$.

## Source correspondence

Formalizes Section 2 of `cubic_Dynamics_v3.tex`
(`arXiv:2604.09872v2`):
* `\label{lem:uniform-normal-intersection}` — `uniform_normal_intersection`.
* `\label{thm:offset-independence}` — `offset_independence` and
  `geomTransition_offset_independence`.
* `\label{thm:transition-defect}` — `transition_defect` and `abs_scalarTransition_sub_le`.
* `\label{cor:parabolic-tangency}` — `parabolic_tangency`.
* `\label{cor:diagonal-vanishing}` — `diagonal_vanishing`.
* `\label{eq:normalized-transition-defect}` — `NestedConvexGraphs.normalizedDefect` and
  `normalizedDefect_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_09872

open Filter Topology

/-! ### Canonical family of nested concave $C^2$ boundary graphs -/

/-- A family of nested concave $C^2$-bounded local boundary graphs over `Set.Ioo (-ρ₀) ρ₀`
with common tangency data `f k 0 = 0` and `deriv (f k) 0 = 0`, uniformly bounded in `c2Norm`
by `M₂`. -/
structure NestedConvexGraphs where
  /-- Half-width of the common symmetric local graph neighbourhood `(-ρ₀, ρ₀)`. -/
  ρ₀ : ℝ
  /-- Positivity of the local graph half-width `ρ₀`. -/
  hρ₀ : 0 < ρ₀
  /-- Uniform upper bound on the $C^2(I_{\rho_0})$ norms of the boundary graphs. -/
  M₂ : ℝ
  /-- Nonnegativity of the uniform $C^2$ bound `M₂`. -/
  hM₂ : 0 ≤ M₂
  /-- Sequence of local boundary graph functions `f k : ℝ → ℝ`. -/
  f : ℕ → ℝ → ℝ
  /-- Each graph function is $C^2$ on `Set.Ioo (-ρ₀) ρ₀`. -/
  smooth : ∀ k, ContDiffOn ℝ 2 (f k) (Set.Ioo (-ρ₀) ρ₀)
  /-- Each graph function is $C^2$-bounded on `Set.Ioo (-ρ₀) ρ₀`. -/
  bounded : ∀ k, IsC2Bounded ρ₀ (f k)
  /-- Uniform bound `c2Norm ρ₀ (f k) ≤ M₂` for all `k`. -/
  c2_le : ∀ k, c2Norm ρ₀ (f k) ≤ M₂
  /-- Common tangency point at the origin: `f k 0 = 0`. -/
  value_zero : ∀ k, f k 0 = 0
  /-- Common horizontal tangent at the origin: `deriv (f k) 0 = 0`. -/
  deriv_zero : ∀ k, deriv (f k) 0 = 0
  /-- Local concavity of each boundary graph on `Set.Ioo (-ρ₀) ρ₀`. -/
  concave : ∀ k, ConcaveOn ℝ (Set.Ioo (-ρ₀) ρ₀) (f k)
  /-- Nesting monotonicity `f (k + 1) x ≤ f k x` on `Set.Ioo (-ρ₀) ρ₀`. -/
  nested : ∀ k, ∀ x ∈ Set.Ioo (-ρ₀) ρ₀, f (k + 1) x ≤ f k x

/-! ### Planar geometry in `EuclideanSpace ℝ (Fin 2)` -/

/-- The point `(x, f x)` on the local boundary graph of `f` in `EuclideanSpace ℝ (Fin 2)`. -/
def graphPt (f : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, f x]

theorem graphPt_def (f : ℝ → ℝ) (x : ℝ) : graphPt f x = !₂[x, f x] := by rw [graphPt]

@[simp] theorem graphPt_zero (f : ℝ → ℝ) (x : ℝ) : graphPt f x 0 = x := by rw [graphPt_def]; rfl
@[simp] theorem graphPt_one (f : ℝ → ℝ) (x : ℝ) : graphPt f x 1 = f x := by rw [graphPt_def]; rfl

/-- The local convex body beneath the graph of `f` over `Set.Ioo (-ρ₀) ρ₀`. -/
def localBody (ρ₀ : ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Set.Ioo (-ρ₀) ρ₀ ∧ z 1 ≤ f (z 0)}

theorem localBody_def (ρ₀ : ℝ) (f : ℝ → ℝ) :
    localBody ρ₀ f = {z | z 0 ∈ Set.Ioo (-ρ₀) ρ₀ ∧ z 1 ≤ f (z 0)} := by rw [localBody]

@[simp]
theorem mem_localBody {ρ₀ : ℝ} {f : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ localBody ρ₀ f ↔ z 0 ∈ Set.Ioo (-ρ₀) ρ₀ ∧ z 1 ≤ f (z 0) := by rw [localBody_def]; rfl

/-- Concavity of `f` on `Set.Ioo (-ρ₀) ρ₀` implies convexity of `localBody ρ₀ f`. -/
theorem convex_localBody {ρ₀ : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ioo (-ρ₀) ρ₀) f) : Convex ℝ (localBody ρ₀ f) := by
  intro z hz w hw a b ha hb hab
  rw [mem_localBody] at hz hw ⊢
  refine ⟨convex_Ioo (-ρ₀) ρ₀ hz.1 hw.1 ha hb hab, ?_⟩
  have hconc := hf.2 hz.1 hw.1 ha hb hab
  have h0 : (a • z + b • w) 0 = a * z 0 + b * w 0 := rfl
  have h1 : (a • z + b • w) 1 = a * z 1 + b * w 1 := rfl
  rw [h0, h1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hz.2 ha)
    (mul_le_mul_of_nonneg_left hw.2 hb)).trans (by simpa [smul_eq_mul] using hconc)

/-- Nesting of consecutive local bodies induced by `G.nested`. -/
theorem localBody_nested (G : NestedConvexGraphs) (k : ℕ) :
    localBody G.ρ₀ (G.f (k + 1)) ⊆ localBody G.ρ₀ (G.f k) := by
  intro z hz; rw [mem_localBody] at hz ⊢; exact ⟨hz.1, hz.2.trans (G.nested k (z 0) hz.1)⟩

/-- The unnormalized outward normal vector `(-deriv f x, 1)` to the graph of `f` at `x`. -/
noncomputable def unnormalizedNormal (f : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-deriv f x, 1]

theorem unnormalizedNormal_def (f : ℝ → ℝ) (x : ℝ) :
    unnormalizedNormal f x = !₂[-deriv f x, 1] := by rw [unnormalizedNormal]

@[simp] theorem unnormalizedNormal_zero (f : ℝ → ℝ) (x : ℝ) :
    unnormalizedNormal f x 0 = -deriv f x := by rw [unnormalizedNormal_def]; rfl

@[simp] theorem unnormalizedNormal_one (f : ℝ → ℝ) (x : ℝ) :
    unnormalizedNormal f x 1 = 1 := by rw [unnormalizedNormal_def]; rfl

/-- The outward unit normal vector to the graph of `f` at `x`. -/
noncomputable def outwardNormal (f : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt (1 + deriv f x ^ 2)) • unnormalizedNormal f x

theorem outwardNormal_def (f : ℝ → ℝ) (x : ℝ) :
    outwardNormal f x = (1 / Real.sqrt (1 + deriv f x ^ 2)) • unnormalizedNormal f x := by
  rw [outwardNormal]

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The outward unit normal has Euclidean norm `1`. -/
@[simp]
theorem norm_outwardNormal (f : ℝ → ℝ) (x : ℝ) : ‖outwardNormal f x‖ = 1 := by
  have hsqrt : 0 < Real.sqrt (1 + deriv f x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm_u : ‖unnormalizedNormal f x‖ = Real.sqrt (1 + deriv f x ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [unnormalizedNormal_zero, unnormalizedNormal_one, Real.norm_eq_abs, sq_abs,
      neg_sq, one_pow, add_comm]
  rw [outwardNormal_def, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsqrt),
    hnorm_u, one_div_mul_cancel hsqrt.ne']

/-- Supporting half-space inequality for a concave graph: every point of `localBody ρ₀ f` lies
in the closed half-space `{z | ⟪z - graphPt f x, outwardNormal f x⟫ ≤ 0}`. -/
theorem inner_sub_graphPt_outwardNormal_le_zero {ρ₀ : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ioo (-ρ₀) ρ₀) f)
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) (hdiff : DifferentiableAt ℝ f x)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ localBody ρ₀ f) :
    inner ℝ (z - graphPt f x) (outwardNormal f x) ≤ 0 := by
  rw [mem_localBody] at hz
  have hconv : ConvexOn ℝ (Set.Ioo (-ρ₀) ρ₀) (fun t ↦ -f t) := hconc.neg
  have hdiff_neg : DifferentiableAt ℝ (fun t ↦ -f t) x := hdiff.neg
  have htan : f (z 0) ≤ f x + deriv f x * (z 0 - x) := by
    rcases lt_trichotomy (z 0) x with hlt | heq | hgt
    · have hsl := hconv.slope_le_deriv hz.1 hx hlt hdiff_neg
      rw [slope_def_field, deriv.fun_neg'] at hsl
      have hpos : 0 < x - z 0 := sub_pos.mpr hlt
      have hmul := mul_le_mul_of_nonneg_right hsl hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
    · rw [heq]; ring_nf; exact le_rfl
    · have hsl := hconv.deriv_le_slope hx hz.1 hgt hdiff_neg
      rw [slope_def_field, deriv.fun_neg'] at hsl
      have hpos : 0 < z 0 - x := sub_pos.mpr hgt
      have hmul := mul_le_mul_of_nonneg_right hsl hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
  have hpos : 0 < Real.sqrt (1 + deriv f x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [outwardNormal_def, inner_smul_right, inner_fin2]
  have h0 : (z - graphPt f x) 0 = z 0 - x := by
    change z 0 - graphPt f x 0 = z 0 - x; rw [graphPt_zero]
  have h1 : (z - graphPt f x) 1 = z 1 - f x := by
    change z 1 - graphPt f x 1 = z 1 - f x; rw [graphPt_one]
  rw [h0, h1, unnormalizedNormal_zero, unnormalizedNormal_one]
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hpos.le) (by linarith [hz.2])

/-! ### Consecutive $C^2$ geometric variation -/

/-- The consecutive $C^2$ geometric variation `‖f (k + 1) - f k‖_{C^2(I_{ρ₀})}`. -/
noncomputable def NestedConvexGraphs.geomVariation (G : NestedConvexGraphs) (k : ℕ) : ℝ :=
  c2Norm G.ρ₀ (fun x ↦ G.f (k + 1) x - G.f k x)

theorem geomVariation_def (G : NestedConvexGraphs) (k : ℕ) :
    G.geomVariation k = c2Norm G.ρ₀ (fun x ↦ G.f (k + 1) x - G.f k x) := by
  rw [NestedConvexGraphs.geomVariation]

/-- Nonnegativity of `geomVariation`. -/
theorem geomVariation_nonneg (G : NestedConvexGraphs) (k : ℕ) : 0 ≤ G.geomVariation k :=
  c2Norm_nonneg G.hρ₀ (isC2Bounded_sub (G.smooth (k + 1)) (G.smooth k)
    (G.bounded (k + 1)) (G.bounded k))

/-- Uniform upper bound `geomVariation G k ≤ 2 * G.M₂`. -/
theorem geomVariation_le_two_mul (G : NestedConvexGraphs) (k : ℕ) :
    G.geomVariation k ≤ 2 * G.M₂ := by
  rw [geomVariation_def]
  have hle := c2Norm_sub_le G.hρ₀ (G.smooth (k + 1)) (G.smooth k)
    (G.bounded (k + 1)) (G.bounded k)
  linarith [G.c2_le (k + 1), G.c2_le k]

/-! ### Private calculus helpers on `NestedConvexGraphs` -/

private lemma differentiableAt_f (G : NestedConvexGraphs) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀) : DifferentiableAt ℝ (G.f k) x :=
  ((G.smooth k).differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)

private lemma continuousOn_deriv_f (G : NestedConvexGraphs) (k : ℕ) :
    ContinuousOn (deriv (G.f k)) (Set.Ioo (-G.ρ₀) G.ρ₀) :=
  ((G.smooth k).deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn

private lemma abs_deriv_f_le (G : NestedConvexGraphs) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀) : |deriv (G.f k) x| ≤ G.M₂ * |x| :=
  (abs_deriv_le_c2Norm_mul_abs G.hρ₀ (G.smooth k) (G.bounded k) (G.deriv_zero k) hx).trans
    (mul_le_mul_of_nonneg_right (G.c2_le k) (abs_nonneg x))

private lemma abs_deriv_f_le_M2_rho (G : NestedConvexGraphs) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀) : |deriv (G.f k) x| ≤ G.M₂ * G.ρ₀ :=
  (abs_deriv_f_le G k hx).trans (mul_le_mul_of_nonneg_left (le_of_lt (abs_lt.2 hx)) G.hM₂)

private lemma gap_le (G : NestedConvexGraphs) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀) :
    G.f k x - G.f (k + 1) x ≤ (1 / 2) * G.geomVariation k * |x| ^ 2 := by
  have hdiff_c2 : ContDiffOn ℝ 2 (fun t ↦ G.f (k + 1) t - G.f k t) (Set.Ioo (-G.ρ₀) G.ρ₀) :=
    (G.smooth (k + 1)).sub (G.smooth k)
  have hdiff_bdd : IsC2Bounded G.ρ₀ (fun t ↦ G.f (k + 1) t - G.f k t) :=
    isC2Bounded_sub (G.smooth (k + 1)) (G.smooth k) (G.bounded (k + 1)) (G.bounded k)
  have h0 : G.f (k + 1) 0 - G.f k 0 = 0 := by simp [G.value_zero]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  have h'0 : deriv (fun t ↦ G.f (k + 1) t - G.f k t) 0 = 0 := by
    rw [deriv_fun_sub (differentiableAt_f G (k + 1) h0_mem) (differentiableAt_f G k h0_mem),
      G.deriv_zero, G.deriv_zero, sub_self]
  have hge := (abs_le.1 (abs_le_half_c2Norm_mul_sq G.hρ₀ hdiff_c2 hdiff_bdd h0 h'0 hx)).1
  rw [← geomVariation_def] at hge; linarith

/-! ### Uniform local existence and uniqueness of the normal intersection -/

/-- Explicit uniform chart radius `r₀ > 0` depending only on `ρ₀` and `M₂`. -/
noncomputable def uniformRadius (ρ₀ M₂ : ℝ) : ℝ :=
  min (ρ₀ / 2) (min (1 / (2 * (M₂ + 1))) (min (1 / (4 * (M₂ + 1) ^ 2 * (ρ₀ + 1)))
    (ρ₀ / (2 * (1 + (4 / 3) * (M₂ + 1) ^ 2 * ρ₀ ^ 2)))))

theorem uniformRadius_def (ρ₀ M₂ : ℝ) :
    uniformRadius ρ₀ M₂ = min (ρ₀ / 2) (min (1 / (2 * (M₂ + 1)))
      (min (1 / (4 * (M₂ + 1) ^ 2 * (ρ₀ + 1)))
        (ρ₀ / (2 * (1 + (4 / 3) * (M₂ + 1) ^ 2 * ρ₀ ^ 2))))) := by rw [uniformRadius]

/-- Positivity of `uniformRadius ρ₀ M₂` for `0 < ρ₀` and `0 ≤ M₂`. -/
theorem uniformRadius_pos {ρ₀ M₂ : ℝ} (hρ₀ : 0 < ρ₀) (hM₂ : 0 ≤ M₂) :
    0 < uniformRadius ρ₀ M₂ := by
  rw [uniformRadius_def]
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- The uniform radius is strictly smaller than `ρ₀`. -/
theorem uniformRadius_lt {ρ₀ M₂ : ℝ} (hρ₀ : 0 < ρ₀) : uniformRadius ρ₀ M₂ < ρ₀ := by
  rw [uniformRadius_def]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)

/-- Uniform chart radius associated with a family `G : NestedConvexGraphs`. -/
noncomputable def NestedConvexGraphs.r₀ (G : NestedConvexGraphs) : ℝ := uniformRadius G.ρ₀ G.M₂

theorem NestedConvexGraphs.r₀_def (G : NestedConvexGraphs) :
    G.r₀ = uniformRadius G.ρ₀ G.M₂ := by rw [NestedConvexGraphs.r₀]

theorem NestedConvexGraphs.r₀_pos (G : NestedConvexGraphs) : 0 < G.r₀ :=
  uniformRadius_pos G.hρ₀ G.hM₂

theorem NestedConvexGraphs.r₀_lt (G : NestedConvexGraphs) : G.r₀ < G.ρ₀ := uniformRadius_lt G.hρ₀

private lemma mem_Ioo_of_abs_le_r₀ (G : NestedConvexGraphs) {x : ℝ} (hx : |x| ≤ G.r₀) :
    x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := abs_lt.1 (lt_of_le_of_lt hx G.r₀_lt)

/-- Uniform derivative bound `|deriv (G.f k) x| ≤ 1 / 2` for `|x| ≤ G.r₀`. -/
theorem abs_deriv_le_half_of_le_r₀ (G : NestedConvexGraphs) (k : ℕ) {x : ℝ} (hx : |x| ≤ G.r₀) :
    |deriv (G.f k) x| ≤ 1 / 2 := by
  have hx_mem := mem_Ioo_of_abs_le_r₀ G hx
  have hr : G.r₀ ≤ 1 / (2 * (G.M₂ + 1)) := by
    rw [NestedConvexGraphs.r₀_def, uniformRadius_def]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have h1 := abs_deriv_f_le G k hx_mem
  have h2 : G.M₂ * |x| ≤ G.M₂ * (1 / (2 * (G.M₂ + 1))) :=
    mul_le_mul_of_nonneg_left (hx.trans hr) G.hM₂
  have hpos : 0 < G.M₂ + 1 := by linarith [G.hM₂]
  have h3 : G.M₂ * (1 / (2 * (G.M₂ + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith [G.hM₂]
  exact h1.trans (h2.trans h3)

/-- Uniform product bound `|deriv (G.f (k + 1)) y * deriv (G.f k) x| ≤ 1 / 4` whenever
`|x| ≤ G.r₀` and `y ∈ Set.Ioo (-G.ρ₀) G.ρ₀`. -/
theorem abs_deriv_mul_deriv_le_quarter (G : NestedConvexGraphs) (k : ℕ) {x y : ℝ}
    (hx : |x| ≤ G.r₀) (hy : y ∈ Set.Ioo (-G.ρ₀) G.ρ₀) :
    |deriv (G.f (k + 1)) y * deriv (G.f k) x| ≤ 1 / 4 := by
  have hx_mem := mem_Ioo_of_abs_le_r₀ G hx
  have hr : G.r₀ ≤ 1 / (4 * (G.M₂ + 1) ^ 2 * (G.ρ₀ + 1)) := by
    rw [NestedConvexGraphs.r₀_def, uniformRadius_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  rw [abs_mul]
  have hprod : |deriv (G.f (k + 1)) y| * |deriv (G.f k) x| ≤
      (G.M₂ * G.ρ₀) * (G.M₂ * G.r₀) := mul_le_mul (abs_deriv_f_le_M2_rho G (k + 1) hy)
      ((abs_deriv_f_le G k hx_mem).trans (mul_le_mul_of_nonneg_left hx G.hM₂))
      (abs_nonneg _) (mul_nonneg G.hM₂ G.hρ₀.le)
  have hden : 0 < 4 * (G.M₂ + 1) ^ 2 * (G.ρ₀ + 1) := by have := G.hM₂; have := G.hρ₀; positivity
  have hbound : (G.M₂ * G.ρ₀) * (G.M₂ * G.r₀) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr G.hM₂)
      (mul_nonneg G.hM₂ G.hρ₀.le)).trans ?_
    have hnum : G.M₂ ^ 2 * G.ρ₀ ≤ (G.M₂ + 1) ^ 2 * (G.ρ₀ + 1) :=
      mul_le_mul (by nlinarith [G.hM₂]) (by linarith) G.hρ₀.le (by positivity)
    rw [show (G.M₂ * G.ρ₀) * (G.M₂ * (1 / (4 * (G.M₂ + 1) ^ 2 * (G.ρ₀ + 1)))) =
        (G.M₂ ^ 2 * G.ρ₀) / (4 * (G.M₂ + 1) ^ 2 * (G.ρ₀ + 1)) by ring,
      div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact hprod.trans hbound

/-- The scalar intersection equation `F_{k,x}(λ) = f_k(x) - λ - f_{k+1}(x + λ f_k'(x))` whose
zeros give intersections of the inward normal ray from `(x, f_k(x))` with the graph of `f_{k+1}`. -/
noncomputable def NestedConvexGraphs.normalEquation (G : NestedConvexGraphs) (k : ℕ)
    (x lam : ℝ) : ℝ := G.f k x - lam - G.f (k + 1) (x + lam * deriv (G.f k) x)

theorem normalEquation_def (G : NestedConvexGraphs) (k : ℕ) (x lam : ℝ) :
    G.normalEquation k x lam = G.f k x - lam - G.f (k + 1) (x + lam * deriv (G.f k) x) := by
  rw [NestedConvexGraphs.normalEquation]

private lemma hasDerivAt_normalEquation (G : NestedConvexGraphs) (k : ℕ) {x lam : ℝ}
    (hmem : x + lam * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀) :
    HasDerivAt (G.normalEquation k x)
      (-1 - deriv (G.f (k + 1)) (x + lam * deriv (G.f k) x) * deriv (G.f k) x) lam := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t * deriv (G.f k) x) (deriv (G.f k) x) lam := by
    simpa [one_mul] using ((hasDerivAt_id lam).mul_const (deriv (G.f k) x)).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ G.f (k + 1) (x + t * deriv (G.f k) x))
      (deriv (G.f (k + 1)) (x + lam * deriv (G.f k) x) * deriv (G.f k) x) lam :=
    (differentiableAt_f G (k + 1) hmem).hasDerivAt.comp lam hlin
  have hleft : HasDerivAt (fun t : ℝ ↦ G.f k x - t) (-1) lam := by
    have h0 := (hasDerivAt_const lam (G.f k x)).sub (hasDerivAt_id lam)
    have hf : (fun _ : ℝ ↦ G.f k x) - id = fun t : ℝ ↦ G.f k x - t := rfl
    rw [hf, zero_sub] at h0; exact h0
  have hsub := hleft.sub hcomp
  have hfn : (fun t : ℝ ↦ G.f k x - t) - (fun t : ℝ ↦ G.f (k + 1) (x + t * deriv (G.f k) x)) =
      G.normalEquation k x := by funext t; exact (normalEquation_def G k x t).symm
  rwa [hfn] at hsub

private lemma normalEquation_sub_le (G : NestedConvexGraphs) (k : ℕ) {x a b : ℝ}
    (hx : |x| ≤ G.r₀) (hab : a ≤ b)
    (ha : x + a * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀)
    (hb : x + b * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀) :
    G.normalEquation k x b ≤ G.normalEquation k x a - (3 / 4) * (b - a) := by
  have hmem_Icc : ∀ t ∈ Set.Icc a b, x + t * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := by
    intro t ht
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [le_antisymm ht.2 ht.1]; exact ha
    · have hpos : 0 < b - a := sub_pos.mpr hlt
      let θ := (t - a) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_right ht.2 a))
      have hpt := (convex_Ioo (-G.ρ₀) G.ρ₀) ha hb hθ1 hθ0 (by ring)
      have heq : (1 - θ) • (x + a * deriv (G.f k) x) + θ • (x + b * deriv (G.f k) x) =
          x + t * deriv (G.f k) x := by simp only [smul_eq_mul, θ]; field_simp [hpos.ne']; ring
      rwa [heq] at hpt
  let ψ : ℝ → ℝ := fun t ↦ G.normalEquation k x t + (3 / 4) * t
  have hψ_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt ψ
        (-1 - deriv (G.f (k + 1)) (x + t * deriv (G.f k) x) * deriv (G.f k) x + 3 / 4) t :=
    fun t ht ↦ (hasDerivAt_normalEquation G k (hmem_Icc t ht)).add
      (by simpa using (hasDerivAt_id t).const_mul (3 / 4 : ℝ))
  have hanti : AntitoneOn ψ (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc a b := interior_subset ht
    rw [(hψ_deriv t ht').deriv]
    linarith [(abs_le.1 (abs_deriv_mul_deriv_le_quarter G k hx (hmem_Icc t ht'))).1]
  have hle := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [ψ] at hle; linarith

private lemma target_mem_Ioo_of_le_star (G : NestedConvexGraphs) (k : ℕ) {x lam : ℝ}
    (hx : |x| ≤ G.r₀) (h0 : 0 ≤ lam) (hlam : lam ≤ (4 / 3) * (G.f k x - G.f (k + 1) x)) :
    x + lam * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := by
  have hx_mem := mem_Ioo_of_abs_le_r₀ G hx
  have hgap := gap_le G k hx_mem
  have hε := geomVariation_le_two_mul G k
  have hlam_bd : lam ≤ (4 / 3) * G.M₂ * |x| ^ 2 := by have : 0 ≤ |x| ^ 2 := sq_nonneg _; nlinarith
  have hd := abs_deriv_f_le G k hx_mem
  have hshift : |lam * deriv (G.f k) x| ≤ (4 / 3) * G.M₂ ^ 2 * |x| ^ 3 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc lam * |deriv (G.f k) x|
        ≤ ((4 / 3) * G.M₂ * |x| ^ 2) * (G.M₂ * |x|) :=
          mul_le_mul hlam_bd hd (abs_nonneg _) (by have := G.hM₂; positivity)
      _ = (4 / 3) * G.M₂ ^ 2 * |x| ^ 3 := by ring
  have hsq : |x| ^ 2 ≤ G.ρ₀ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg x) (le_of_lt (lt_of_le_of_lt hx G.r₀_lt)) 2
  have htot : |x + lam * deriv (G.f k) x| ≤
      |x| * (1 + (4 / 3) * (G.M₂ + 1) ^ 2 * G.ρ₀ ^ 2) := by
    have htri := abs_add_le x (lam * deriv (G.f k) x)
    have hM : G.M₂ ^ 2 ≤ (G.M₂ + 1) ^ 2 := by nlinarith [G.hM₂]
    have hprod : (4 / 3) * G.M₂ ^ 2 * |x| ^ 2 ≤ (4 / 3) * (G.M₂ + 1) ^ 2 * G.ρ₀ ^ 2 := by
      have := mul_le_mul hM hsq (sq_nonneg _) (by positivity); linarith
    have hpow : |x| ^ 3 = |x| * |x| ^ 2 := by ring
    nlinarith [abs_nonneg x]
  have hr : G.r₀ ≤ G.ρ₀ / (2 * (1 + (4 / 3) * (G.M₂ + 1) ^ 2 * G.ρ₀ ^ 2)) := by
    rw [NestedConvexGraphs.r₀_def, uniformRadius_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hfac : 0 < 1 + (4 / 3) * (G.M₂ + 1) ^ 2 * G.ρ₀ ^ 2 := by positivity
  have hlt : |x + lam * deriv (G.f k) x| < G.ρ₀ := by
    have h2 := mul_le_mul_of_nonneg_right (hx.trans hr) hfac.le
    have hsimp : G.ρ₀ / (2 * (1 + (4 / 3) * (G.M₂ + 1) ^ 2 * G.ρ₀ ^ 2)) *
        (1 + (4 / 3) * (G.M₂ + 1) ^ 2 * G.ρ₀ ^ 2) = G.ρ₀ / 2 := by field_simp [hfac.ne']
    linarith [half_lt_self G.hρ₀]
  exact abs_lt.1 hlt

/-- Uniform local existence, chart-local uniqueness, and quantitative bounds for the normal
intersection between consecutive nested convex boundary graphs. -/
theorem uniform_normal_intersection (G : NestedConvexGraphs) (k : ℕ) {x : ℝ} (hx : |x| ≤ G.r₀) :
    ∃! lam : ℝ,
      0 ≤ lam ∧ x + lam * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ ∧
      G.f k x - lam = G.f (k + 1) (x + lam * deriv (G.f k) x) ∧
      lam ≤ (2 / 3) * G.geomVariation k * |x| ^ 2 ∧ (∀ μ, 0 ≤ μ → μ < lam →
        G.f (k + 1) (x + μ * deriv (G.f k) x) < G.f k x - μ) ∧
      |x + lam * deriv (G.f k) x - x| ≤ (2 / 3) * G.M₂ * G.geomVariation k * |x| ^ 3 := by
  have hx_mem := mem_Ioo_of_abs_le_r₀ G hx
  have hgap0 : 0 ≤ G.f k x - G.f (k + 1) x := sub_nonneg.mpr (G.nested k x hx_mem)
  let lamStar : ℝ := (4 / 3) * (G.f k x - G.f (k + 1) x)
  have hstar_nonneg : 0 ≤ lamStar := by dsimp [lamStar]; linarith
  have hmem_Icc : ∀ t ∈ Set.Icc 0 lamStar, x + t * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ :=
    fun t ht ↦ target_mem_Ioo_of_le_star G k hx ht.1 ht.2
  have hF0 : G.normalEquation k x 0 = G.f k x - G.f (k + 1) x := by simp [normalEquation_def]
  have hF_star : G.normalEquation k x lamStar ≤ 0 := by
    have hle := normalEquation_sub_le G k hx hstar_nonneg
      (hmem_Icc 0 ⟨le_rfl, hstar_nonneg⟩) (hmem_Icc lamStar ⟨hstar_nonneg, le_rfl⟩)
    rw [hF0, sub_zero] at hle; dsimp only [lamStar] at hle; linarith
  have hcont : ContinuousOn (G.normalEquation k x) (Set.Icc 0 lamStar) :=
    fun t ht ↦ (hasDerivAt_normalEquation G k (hmem_Icc t ht)).continuousAt.continuousWithinAt
  obtain ⟨lam, hlam_Icc, hFlam⟩ :=
    intermediate_value_Icc' hstar_nonneg hcont ⟨hF_star, by rw [hF0]; exact hgap0⟩
  have hlam_mem : x + lam * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := hmem_Icc lam hlam_Icc
  have hlam_eq : G.f k x - lam = G.f (k + 1) (x + lam * deriv (G.f k) x) := by
    rw [normalEquation_def] at hFlam; linarith
  have hlam_le : lam ≤ (2 / 3) * G.geomVariation k * |x| ^ 2 := by
    have hgap_le := gap_le G k hx_mem
    have h2 : lam ≤ lamStar := hlam_Icc.2
    dsimp only [lamStar] at h2; linarith
  have hfirst : ∀ μ, 0 ≤ μ → μ < lam → G.f (k + 1) (x + μ * deriv (G.f k) x) < G.f k x - μ := by
    intro μ hμ0 hμlt
    have hμ_mem : x + μ * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ :=
      hmem_Icc μ ⟨hμ0, le_trans hμlt.le hlam_Icc.2⟩
    have hdec := normalEquation_sub_le G k hx hμlt.le hμ_mem hlam_mem
    rw [hFlam] at hdec; have hpos : 0 < G.normalEquation k x μ := by linarith
    rw [normalEquation_def] at hpos; linarith
  have hshift : |x + lam * deriv (G.f k) x - x| ≤
      (2 / 3) * G.M₂ * G.geomVariation k * |x| ^ 3 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hlam_Icc.1]
    calc lam * |deriv (G.f k) x|
        ≤ ((2 / 3) * G.geomVariation k * |x| ^ 2) * (G.M₂ * |x|) :=
          mul_le_mul hlam_le (abs_deriv_f_le G k hx_mem) (abs_nonneg _)
            (by have := geomVariation_nonneg G k; positivity)
      _ = (2 / 3) * G.M₂ * G.geomVariation k * |x| ^ 3 := by ring
  refine ⟨lam, ⟨hlam_Icc.1, hlam_mem, hlam_eq, hlam_le, hfirst, hshift⟩, ?_⟩
  rintro lam' ⟨-, hlam'_mem, hlam'_eq, -, -, -⟩
  have hFlam' : G.normalEquation k x lam' = 0 := by rw [normalEquation_def]; linarith
  rcases lt_trichotomy lam' lam with hlt | heq | hgt
  · linarith [normalEquation_sub_le G k hx hlt.le hlam'_mem hlam_mem]
  · exact heq
  · linarith [normalEquation_sub_le G k hx hgt.le hlam_mem hlam'_mem]

/-- Chart-local uniqueness of any solution to the normal intersection equation. -/
theorem normalEquation_unique (G : NestedConvexGraphs) (k : ℕ) {x lam₁ lam₂ : ℝ}
    (hx : |x| ≤ G.r₀)
    (hmem₁ : x + lam₁ * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀)
    (hmem₂ : x + lam₂ * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀)
    (heq₁ : G.f k x - lam₁ = G.f (k + 1) (x + lam₁ * deriv (G.f k) x))
    (heq₂ : G.f k x - lam₂ = G.f (k + 1) (x + lam₂ * deriv (G.f k) x)) :
    lam₁ = lam₂ := by
  have hF₁ : G.normalEquation k x lam₁ = 0 := by rw [normalEquation_def]; linarith
  have hF₂ : G.normalEquation k x lam₂ = 0 := by rw [normalEquation_def]; linarith
  rcases lt_trichotomy lam₁ lam₂ with hlt | heq | hgt
  · linarith [normalEquation_sub_le G k hx hlt.le hmem₁ hmem₂]
  · exact heq
  · linarith [normalEquation_sub_le G k hx hgt.le hmem₂ hmem₁]

/-- The unique chart-local normal intersection parameter `λ_k(x)` for `|x| ≤ G.r₀`
(extended by `0` outside `[-G.r₀, G.r₀]`). -/
noncomputable def NestedConvexGraphs.normalParam (G : NestedConvexGraphs) (k : ℕ) (x : ℝ) : ℝ :=
  if hx : |x| ≤ G.r₀ then (uniform_normal_intersection G k hx).choose else 0

theorem normalParam_spec (G : NestedConvexGraphs) (k : ℕ) {x : ℝ} (hx : |x| ≤ G.r₀) :
    0 ≤ G.normalParam k x ∧ x + G.normalParam k x * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ ∧
    G.f k x - G.normalParam k x = G.f (k + 1) (x + G.normalParam k x * deriv (G.f k) x) ∧
    G.normalParam k x ≤ (2 / 3) * G.geomVariation k * |x| ^ 2 ∧
    (∀ μ, 0 ≤ μ → μ < G.normalParam k x → G.f (k + 1) (x + μ * deriv (G.f k) x) < G.f k x - μ) ∧
    |x + G.normalParam k x * deriv (G.f k) x - x| ≤
      (2 / 3) * G.M₂ * G.geomVariation k * |x| ^ 3 := by
  simpa only [NestedConvexGraphs.normalParam, hx, ↓reduceDIte] using
    (uniform_normal_intersection G k hx).choose_spec.1

theorem normalParam_nonneg (G : NestedConvexGraphs) (k : ℕ) (x : ℝ) : 0 ≤ G.normalParam k x := by
  by_cases hx : |x| ≤ G.r₀
  · exact (normalParam_spec G k hx).1
  · simp [NestedConvexGraphs.normalParam, hx]

theorem normalParam_target_mem_Ioo (G : NestedConvexGraphs) (k : ℕ) {x : ℝ} (hx : |x| ≤ G.r₀) :
    x + G.normalParam k x * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ :=
  (normalParam_spec G k hx).2.1

theorem normalParam_eq_graph (G : NestedConvexGraphs) (k : ℕ) {x : ℝ} (hx : |x| ≤ G.r₀) :
    G.f k x - G.normalParam k x = G.f (k + 1) (x + G.normalParam k x * deriv (G.f k) x) :=
  (normalParam_spec G k hx).2.2.1

theorem normalParam_le (G : NestedConvexGraphs) (k : ℕ) {x : ℝ} (hx : |x| ≤ G.r₀) :
    G.normalParam k x ≤ (2 / 3) * G.geomVariation k * |x| ^ 2 := (normalParam_spec G k hx).2.2.2.1

theorem normalParam_unique (G : NestedConvexGraphs) (k : ℕ) {x lam : ℝ} (hx : |x| ≤ G.r₀)
    (hmem : x + lam * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀)
    (heq : G.f k x - lam = G.f (k + 1) (x + lam * deriv (G.f k) x)) :
    lam = G.normalParam k x :=
  normalEquation_unique G k hx hmem (normalParam_target_mem_Ioo G k hx)
    heq (normalParam_eq_graph G k hx)

@[simp]
theorem normalParam_zero (G : NestedConvexGraphs) (k : ℕ) : G.normalParam k 0 = 0 := by
  have hle := normalParam_le G k (by simpa using G.r₀_pos.le : |(0 : ℝ)| ≤ G.r₀)
  simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
  exact le_antisymm hle (normalParam_nonneg G k 0)

/-- The horizontal target coordinate `X_k(x) = x + λ_k(x) f_k'(x)` of the geometric transition. -/
noncomputable def NestedConvexGraphs.normalTargetX (G : NestedConvexGraphs) (k : ℕ) (x : ℝ) : ℝ :=
  x + G.normalParam k x * deriv (G.f k) x

theorem normalTargetX_def (G : NestedConvexGraphs) (k : ℕ) (x : ℝ) :
    G.normalTargetX k x = x + G.normalParam k x * deriv (G.f k) x := by
  rw [NestedConvexGraphs.normalTargetX]

@[simp]
theorem normalTargetX_zero (G : NestedConvexGraphs) (k : ℕ) : G.normalTargetX k 0 = 0 := by
  simp [normalTargetX_def]

theorem normalTargetX_mem_Ioo (G : NestedConvexGraphs) (k : ℕ) {x : ℝ} (hx : |x| ≤ G.r₀) :
    G.normalTargetX k x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := normalParam_target_mem_Ioo G k hx

/-- Cubic horizontal displacement bound `|X_k(x) - x| ≤ (2/3) M₂ ε_k |x|^3`. -/
theorem abs_normalTargetX_sub_le (G : NestedConvexGraphs) (k : ℕ) {x : ℝ} (hx : |x| ≤ G.r₀) :
    |G.normalTargetX k x - x| ≤ (2 / 3) * G.M₂ * G.geomVariation k * |x| ^ 3 :=
  (normalParam_spec G k hx).2.2.2.2.2

/-- The planar geometric transition map `𝒢_k(c_k(x)) = (X_k(x), f_{k+1}(X_k(x)))`. -/
noncomputable def NestedConvexGraphs.geomTransition (G : NestedConvexGraphs) (k : ℕ) (x : ℝ) :
    EuclideanSpace ℝ (Fin 2) := graphPt (G.f (k + 1)) (G.normalTargetX k x)

theorem geomTransition_def (G : NestedConvexGraphs) (k : ℕ) (x : ℝ) :
    G.geomTransition k x = graphPt (G.f (k + 1)) (G.normalTargetX k x) := by
  rw [NestedConvexGraphs.geomTransition]

/-- Representation of `geomTransition G k x` along the inward unnormalized normal ray. -/
theorem geomTransition_eq_sub_normal (G : NestedConvexGraphs) (k : ℕ) {x : ℝ}
    (hx : |x| ≤ G.r₀) :
    G.geomTransition k x =
      graphPt (G.f k) x - G.normalParam k x • unnormalizedNormal (G.f k) x := by
  ext i
  fin_cases i
  · change G.geomTransition k x 0 =
      graphPt (G.f k) x 0 - G.normalParam k x * unnormalizedNormal (G.f k) x 0
    rw [geomTransition_def, graphPt_zero, graphPt_zero, unnormalizedNormal_zero, normalTargetX_def]
    ring
  · change G.geomTransition k x 1 =
      graphPt (G.f k) x 1 - G.normalParam k x * unnormalizedNormal (G.f k) x 1
    rw [geomTransition_def, graphPt_one, graphPt_one, unnormalizedNormal_one, normalTargetX_def,
      ← normalParam_eq_graph G k hx]
    ring

@[simp]
theorem geomTransition_zero (G : NestedConvexGraphs) (k : ℕ) :
    G.geomTransition k 0 = graphPt (G.f (k + 1)) 0 := by simp [geomTransition_def]

/-! ### Offset independence -/

/-- General offset independence for nested sets inside a supporting half-space: an inward ray
issued from a parallel offset `c + d • ν` (`d > 0`) cannot enter `C₁ ⊆ C₀` before `t = d`,
and its first intersection with `C₁` coincides with that of the ray `c - u • ν`, independently
of `d`. -/
theorem offset_independence {C₁ C₀ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : C₁ ⊆ C₀)
    {c ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1)
    (hsupp : ∀ z ∈ C₀, inner ℝ (z - c) ν ≤ 0) {d : ℝ} (hd : 0 < d) :
    (∀ t, 0 ≤ t → t < d → (c + d • ν) - t • ν ∉ C₁) ∧
    (∀ t, 0 ≤ t → ((c + d • ν) - t • ν ∈ C₁ ↔ d ≤ t ∧ c - (t - d) • ν ∈ C₁)) ∧
    (∀ u₀, 0 ≤ u₀ → c - u₀ • ν ∈ C₁ → (∀ u, 0 ≤ u → u < u₀ → c - u • ν ∉ C₁) →
      0 < d + u₀ ∧ (c + d • ν) - (d + u₀) • ν ∈ C₁ ∧
      (∀ t, 0 ≤ t → t < d + u₀ → (c + d • ν) - t • ν ∉ C₁) ∧
      (c + d • ν) - (d + u₀) • ν = c - u₀ • ν) := by
  have hinner_ν : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hout : ∀ t, 0 ≤ t → t < d → (c + d • ν) - t • ν ∉ C₁ := by
    intro t _ ht hmem
    have hle := hsupp _ (hsub hmem)
    have hdiff : ((c + d • ν) - t • ν) - c = (d - t) • ν := by rw [sub_smul]; abel
    rw [hdiff, inner_smul_left, hinner_ν, mul_one, RCLike.conj_to_real] at hle; linarith
  have hiff : ∀ t, 0 ≤ t → ((c + d • ν) - t • ν ∈ C₁ ↔ d ≤ t ∧ c - (t - d) • ν ∈ C₁) := by
    intro t ht0
    have heq : (c + d • ν) - t • ν = c - (t - d) • ν := by rw [sub_smul]; abel
    constructor
    · intro hmem
      have hdt : d ≤ t := by by_contra hlt; exact hout t ht0 (lt_of_not_ge hlt) hmem
      exact ⟨hdt, heq ▸ hmem⟩
    · rintro ⟨_, hmem⟩; exact heq.symm ▸ hmem
  refine ⟨hout, hiff, ?_⟩
  intro u₀ hu₀ hmem hfirst
  have hpt_eq : (c + d • ν) - (d + u₀) • ν = c - u₀ • ν := by rw [add_smul]; abel
  refine ⟨by linarith, by rwa [hpt_eq], ?_, hpt_eq⟩
  intro t ht0 htlt
  by_cases htd : t < d
  · exact hout t ht0 htd
  · rw [hiff t ht0]; rintro ⟨hdt, hmem'⟩
    exact hfirst (t - d) (sub_nonneg.mpr hdt) (by linarith) hmem'

/-- Concrete offset independence for `NestedConvexGraphs`: for `|x| ≤ G.r₀` and `d > 0`, the first
intersection of the offset inward normal ray from `graphPt (G.f k) x + d • outwardNormal (G.f k) x`
with `localBody G.ρ₀ (G.f (k + 1))` occurs at
`t = d + G.normalParam k x * √(1 + deriv (G.f k) x ^ 2) > 0` and equals `G.geomTransition k x`. -/
theorem geomTransition_offset_independence (G : NestedConvexGraphs) (k : ℕ) {x : ℝ}
    (hx : |x| ≤ G.r₀) {d : ℝ} (hd : 0 < d) :
    let c := graphPt (G.f k) x
    let ν := outwardNormal (G.f k) x
    let u₀ := G.normalParam k x * Real.sqrt (1 + deriv (G.f k) x ^ 2)
    0 < d + u₀ ∧ (c + d • ν) - (d + u₀) • ν ∈ localBody G.ρ₀ (G.f (k + 1)) ∧
    (∀ t, 0 ≤ t → t < d + u₀ → (c + d • ν) - t • ν ∉ localBody G.ρ₀ (G.f (k + 1))) ∧
    (c + d • ν) - (d + u₀) • ν = G.geomTransition k x := by
  intro c ν u₀
  have hx_mem := mem_Ioo_of_abs_le_r₀ G hx
  have hsqrt_pos : 0 < Real.sqrt (1 + deriv (G.f k) x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hu₀_nonneg : 0 ≤ u₀ := mul_nonneg (normalParam_nonneg G k x) hsqrt_pos.le
  have hray_eq : ∀ u : ℝ, c - u • ν = graphPt (G.f k) x -
      (u / Real.sqrt (1 + deriv (G.f k) x ^ 2)) • unnormalizedNormal (G.f k) x := fun u ↦ by
    simp only [c, ν, outwardNormal_def, smul_smul, div_eq_mul_inv, one_mul]
  have hu₀_pt : c - u₀ • ν = G.geomTransition k x := by
    rw [hray_eq u₀, geomTransition_eq_sub_normal G k hx]
    dsimp only [u₀]; rw [mul_div_cancel_right₀ _ hsqrt_pos.ne']
  have hmem_u₀ : c - u₀ • ν ∈ localBody G.ρ₀ (G.f (k + 1)) := by
    rw [hu₀_pt, geomTransition_def, mem_localBody, graphPt_zero, graphPt_one]
    exact ⟨normalTargetX_mem_Ioo G k hx, le_rfl⟩
  have hfirst_u₀ : ∀ u, 0 ≤ u → u < u₀ → c - u • ν ∉ localBody G.ρ₀ (G.f (k + 1)) := by
    intro u hu0 hult hmem
    let μ := u / Real.sqrt (1 + deriv (G.f k) x ^ 2)
    have hstrict := (normalParam_spec G k hx).2.2.2.2.1 μ
      (div_nonneg hu0 hsqrt_pos.le) ((div_lt_iff₀ hsqrt_pos).mpr hult)
    rw [hray_eq u, mem_localBody] at hmem
    have h0 : (graphPt (G.f k) x - μ • unnormalizedNormal (G.f k) x) 0 =
        x + μ * deriv (G.f k) x := by
      change graphPt (G.f k) x 0 - μ * unnormalizedNormal (G.f k) x 0 = x + μ * deriv (G.f k) x
      rw [graphPt_zero, unnormalizedNormal_zero]; ring
    have h1 : (graphPt (G.f k) x - μ • unnormalizedNormal (G.f k) x) 1 = G.f k x - μ := by
      change graphPt (G.f k) x 1 - μ * unnormalizedNormal (G.f k) x 1 = G.f k x - μ
      rw [graphPt_one, unnormalizedNormal_one]; ring
    rw [h0, h1] at hmem; linarith [hmem.2]
  have hsupp : ∀ z ∈ localBody G.ρ₀ (G.f k), inner ℝ (z - c) ν ≤ 0 := fun z hz ↦
    inner_sub_graphPt_outwardNormal_le_zero (G.concave k) hx_mem (differentiableAt_f G k hx_mem) hz
  have hoff := (offset_independence (localBody_nested G k) (norm_outwardNormal (G.f k) x)
    hsupp hd).2.2 u₀ hu₀_nonneg hmem_u₀ hfirst_u₀
  exact ⟨hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.trans hu₀_pt⟩

/-! ### Signed arclength, scalar transition map, and cubic transition defect -/

/-- Signed arclength coordinate `s(x) = ∫_0^x √(1 + f'(u)^2) du` along the graph of `f`. -/
noncomputable def signedArclength (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, Real.sqrt (1 + deriv f u ^ 2)

theorem signedArclength_def (f : ℝ → ℝ) (x : ℝ) :
    signedArclength f x = ∫ u in (0 : ℝ)..x, Real.sqrt (1 + deriv f u ^ 2) := by
  rw [signedArclength]

@[simp]
theorem signedArclength_zero (f : ℝ → ℝ) : signedArclength f 0 = 0 := by simp [signedArclength_def]

private lemma continuousOn_arclength_integrand {ρ₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn (deriv f) (Set.Ioo (-ρ₀) ρ₀)) :
    ContinuousOn (fun u ↦ Real.sqrt (1 + deriv f u ^ 2)) (Set.Ioo (-ρ₀) ρ₀) :=
  (continuousOn_const.add (hf.pow 2)).sqrt

private lemma intervalIntegrable_arclength {ρ₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn (deriv f) (Set.Ioo (-ρ₀) ρ₀))
    {a b : ℝ} (ha : a ∈ Set.Ioo (-ρ₀) ρ₀) (hb : b ∈ Set.Ioo (-ρ₀) ρ₀) :
    IntervalIntegrable (fun u ↦ Real.sqrt (1 + deriv f u ^ 2)) MeasureTheory.volume a b :=
  ((continuousOn_arclength_integrand hf).mono
    ((convex_Ioo (-ρ₀) ρ₀).ordConnected.uIcc_subset ha hb)).intervalIntegrable

/-- Derivative of `signedArclength f` at `x ∈ Set.Ioo (-ρ₀) ρ₀`. -/
theorem hasDerivAt_signedArclength {ρ₀ : ℝ} {f : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ContinuousOn (deriv f) (Set.Ioo (-ρ₀) ρ₀))
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) :
    HasDerivAt (signedArclength f) (Real.sqrt (1 + deriv f x ^ 2)) x := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ρ₀) ρ₀ := ⟨neg_lt_zero.mpr hρ₀, hρ₀⟩
  have hint := intervalIntegrable_arclength hf h0 hx
  have hcont := continuousOn_arclength_integrand hf
  have hcont_at : ContinuousAt (fun u ↦ Real.sqrt (1 + deriv f u ^ 2)) x :=
    (hcont x hx).continuousAt (isOpen_Ioo.mem_nhds hx)
  have hmeas := hcont.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo x hx
  have h := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  have hfn : (fun u ↦ ∫ t in (0 : ℝ)..u, Real.sqrt (1 + deriv f t ^ 2)) = signedArclength f :=
    funext (fun u ↦ (signedArclength_def f u).symm)
  rwa [hfn] at h

/-- `signedArclength f` is strictly increasing on `Set.Ioo (-ρ₀) ρ₀`. -/
theorem strictMonoOn_signedArclength {ρ₀ : ℝ} {f : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ContinuousOn (deriv f) (Set.Ioo (-ρ₀) ρ₀)) :
    StrictMonoOn (signedArclength f) (Set.Ioo (-ρ₀) ρ₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-ρ₀) ρ₀)
    (fun x hx ↦ (hasDerivAt_signedArclength hρ₀ hf hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]; intro x hx; rw [(hasDerivAt_signedArclength hρ₀ hf hx).deriv]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma one_le_sqrt_one_add_sq (a : ℝ) : 1 ≤ Real.sqrt (1 + a ^ 2) := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg a))

/-- Lower expansion bound `|x| ≤ |signedArclength f x|` on `Set.Ioo (-ρ₀) ρ₀`. -/
theorem abs_le_abs_signedArclength {ρ₀ : ℝ} {f : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ContinuousOn (deriv f) (Set.Ioo (-ρ₀) ρ₀))
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) :
    |x| ≤ |signedArclength f x| := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ρ₀) ρ₀ := ⟨neg_lt_zero.mpr hρ₀, hρ₀⟩
  let g : ℝ → ℝ := fun t ↦ signedArclength f t - t
  have hg_deriv : ∀ t ∈ Set.Ioo (-ρ₀) ρ₀, HasDerivAt g (Real.sqrt (1 + deriv f t ^ 2) - 1) t :=
    fun t ht ↦ (hasDerivAt_signedArclength hρ₀ hf ht).sub (hasDerivAt_id t)
  have hmono : MonotoneOn g (Set.Ioo (-ρ₀) ρ₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-ρ₀) ρ₀)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (by rw [interior_Ioo]; exact fun t ht ↦
        (hg_deriv t ht).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioo]; intro t ht; rw [(hg_deriv t ht).deriv]
    linarith [one_le_sqrt_one_add_sq (deriv f t)]
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_total 0 x with hx0 | hx0
  · have hle := hmono h0 hx hx0
    rw [hg0] at hle; dsimp only [g] at hle
    rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith)]; linarith
  · have hle := hmono hx h0 hx0
    rw [hg0] at hle; dsimp only [g] at hle
    rw [abs_of_nonpos hx0, abs_of_nonpos (by linarith)]; linarith

/-- Uniform Lipschitz bound for `signedArclength (G.f k)` on `Set.Ioo (-G.ρ₀) G.ρ₀`. -/
theorem signedArclength_lipschitz (G : NestedConvexGraphs) (k : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀) (hy : y ∈ Set.Ioo (-G.ρ₀) G.ρ₀) :
    |signedArclength (G.f k) y - signedArclength (G.f k) x| ≤
      Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) * |y - x| := by
  have hdiff : ∀ t ∈ Set.Ioo (-G.ρ₀) G.ρ₀, DifferentiableAt ℝ (signedArclength (G.f k)) t :=
    fun t ht ↦ (hasDerivAt_signedArclength G.hρ₀ (continuousOn_deriv_f G k) ht).differentiableAt
  have hbd : ∀ t ∈ Set.Ioo (-G.ρ₀) G.ρ₀,
      ‖deriv (signedArclength (G.f k)) t‖ ≤ Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) := by
    intro t ht
    rw [(hasDerivAt_signedArclength G.hρ₀ (continuousOn_deriv_f G k) ht).deriv,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hsq : deriv (G.f k) t ^ 2 ≤ (G.M₂ * G.ρ₀) ^ 2 := by
      rw [← sq_abs (deriv (G.f k) t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_f_le_M2_rho G k ht) 2
    linarith
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd (convex_Ioo (-G.ρ₀) G.ρ₀) hx hy

/-- Existence and uniqueness of the signed-arclength preimage on the image of `[-G.r₀, G.r₀]`. -/
theorem existsUnique_signedArclength_eq (G : NestedConvexGraphs) (k : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (signedArclength (G.f k) (-G.r₀)) (signedArclength (G.f k) G.r₀)) :
    ∃! x : ℝ, x ∈ Set.Icc (-G.r₀) G.r₀ ∧ signedArclength (G.f k) x = s := by
  have hsub : Set.Icc (-G.r₀) G.r₀ ⊆ Set.Ioo (-G.ρ₀) G.ρ₀ :=
    fun x hx ↦ mem_Ioo_of_abs_le_r₀ G (abs_le.2 hx)
  have hcont : ContinuousOn (signedArclength (G.f k)) (Set.Icc (-G.r₀) G.r₀) := fun x hx ↦
    (hasDerivAt_signedArclength G.hρ₀ (continuousOn_deriv_f G k) (hsub hx)).continuousAt
      |>.continuousWithinAt
  obtain ⟨x, hx_Icc, hxs⟩ := intermediate_value_Icc (by linarith [G.r₀_pos]) hcont hs
  refine ⟨x, ⟨hx_Icc, hxs⟩, ?_⟩
  rintro y ⟨hy_Icc, hys⟩
  have hmono := (strictMonoOn_signedArclength G.hρ₀ (continuousOn_deriv_f G k)).mono hsub
  exact hmono.injOn hy_Icc hx_Icc (hys.trans hxs.symm)

/-- Every `s` with `|s| ≤ G.r₀` lies in the arclength image of `[-G.r₀, G.r₀]`. -/
theorem mem_arclength_image_of_abs_le_r₀ (G : NestedConvexGraphs) (k : ℕ) {s : ℝ}
    (hs : |s| ≤ G.r₀) :
    s ∈ Set.Icc (signedArclength (G.f k) (-G.r₀)) (signedArclength (G.f k) G.r₀) := by
  have hmono := strictMonoOn_signedArclength G.hρ₀ (continuousOn_deriv_f G k)
  have h0 : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  have hr_mem : G.r₀ ∈ Set.Ioo (-G.ρ₀) G.ρ₀ :=
    mem_Ioo_of_abs_le_r₀ G (by rw [abs_of_pos G.r₀_pos])
  have hmr_mem : -G.r₀ ∈ Set.Ioo (-G.ρ₀) G.ρ₀ :=
    mem_Ioo_of_abs_le_r₀ G (by rw [abs_neg, abs_of_pos G.r₀_pos])
  have hpos_r : 0 < signedArclength (G.f k) G.r₀ := by
    simpa [signedArclength_zero] using hmono h0 hr_mem G.r₀_pos
  have hneg_r : signedArclength (G.f k) (-G.r₀) < 0 := by
    simpa [signedArclength_zero] using hmono hmr_mem h0 (neg_lt_zero.mpr G.r₀_pos)
  have habs_r := abs_le_abs_signedArclength G.hρ₀ (continuousOn_deriv_f G k) hr_mem
  have habs_mr := abs_le_abs_signedArclength G.hρ₀ (continuousOn_deriv_f G k) hmr_mem
  rw [abs_of_pos G.r₀_pos, abs_of_pos hpos_r] at habs_r
  rw [abs_neg, abs_of_pos G.r₀_pos, abs_of_neg hneg_r] at habs_mr
  rcases abs_le.1 hs with ⟨hs1, hs2⟩
  exact ⟨by linarith, by linarith⟩

/-- Inverse of `signedArclength (G.f k)` on the arclength image of `[-G.r₀, G.r₀]`
(extended by `0` outside). -/
noncomputable def NestedConvexGraphs.arclengthInv (G : NestedConvexGraphs) (k : ℕ) (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc (signedArclength (G.f k) (-G.r₀)) (signedArclength (G.f k) G.r₀)
  then (existsUnique_signedArclength_eq G k hs).choose
  else 0

theorem arclengthInv_mem_Icc (G : NestedConvexGraphs) (k : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (signedArclength (G.f k) (-G.r₀)) (signedArclength (G.f k) G.r₀)) :
    G.arclengthInv k s ∈ Set.Icc (-G.r₀) G.r₀ := by
  simpa only [NestedConvexGraphs.arclengthInv, hs, ↓reduceDIte] using
    (existsUnique_signedArclength_eq G k hs).choose_spec.1.1

theorem signedArclength_arclengthInv (G : NestedConvexGraphs) (k : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (signedArclength (G.f k) (-G.r₀)) (signedArclength (G.f k) G.r₀)) :
    signedArclength (G.f k) (G.arclengthInv k s) = s := by
  simpa only [NestedConvexGraphs.arclengthInv, hs, ↓reduceDIte] using
    (existsUnique_signedArclength_eq G k hs).choose_spec.1.2

theorem arclengthInv_signedArclength (G : NestedConvexGraphs) (k : ℕ) {x : ℝ} (hx : |x| ≤ G.r₀) :
    G.arclengthInv k (signedArclength (G.f k) x) = x := by
  have hsub : Set.Icc (-G.r₀) G.r₀ ⊆ Set.Ioo (-G.ρ₀) G.ρ₀ :=
    fun t ht ↦ mem_Ioo_of_abs_le_r₀ G (abs_le.2 ht)
  have hmono := (strictMonoOn_signedArclength G.hρ₀ (continuousOn_deriv_f G k)).mono hsub
  have hx_Icc : x ∈ Set.Icc (-G.r₀) G.r₀ := abs_le.1 hx
  have hle : -G.r₀ ≤ G.r₀ := by linarith [G.r₀_pos]
  have hs : signedArclength (G.f k) x ∈
      Set.Icc (signedArclength (G.f k) (-G.r₀)) (signedArclength (G.f k) G.r₀) :=
    ⟨hmono.monotoneOn ⟨le_rfl, hle⟩ hx_Icc hx_Icc.1,
     hmono.monotoneOn hx_Icc ⟨hle, le_rfl⟩ hx_Icc.2⟩
  exact hmono.injOn (arclengthInv_mem_Icc G k hs) hx_Icc (signedArclength_arclengthInv G k hs)

theorem abs_arclengthInv_le (G : NestedConvexGraphs) (k : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (signedArclength (G.f k) (-G.r₀)) (signedArclength (G.f k) G.r₀)) :
    |G.arclengthInv k s| ≤ |s| := by
  have hx_mem := mem_Ioo_of_abs_le_r₀ G (abs_le.2 (arclengthInv_mem_Icc G k hs))
  have hle := abs_le_abs_signedArclength G.hρ₀ (continuousOn_deriv_f G k) hx_mem
  rwa [signedArclength_arclengthInv G k hs] at hle

@[simp]
theorem arclengthInv_zero (G : NestedConvexGraphs) (k : ℕ) : G.arclengthInv k 0 = 0 := by
  simpa [signedArclength_zero] using
    arclengthInv_signedArclength G k (by simpa using G.r₀_pos.le : |(0 : ℝ)| ≤ G.r₀)

/-- The scalar transition map `G_k(s) = s_{k+1}(X_k(s_k⁻¹(s)))` in signed arclength coordinates. -/
noncomputable def NestedConvexGraphs.scalarTransition (G : NestedConvexGraphs) (k : ℕ)
    (s : ℝ) : ℝ := signedArclength (G.f (k + 1)) (G.normalTargetX k (G.arclengthInv k s))

theorem scalarTransition_def (G : NestedConvexGraphs) (k : ℕ) (s : ℝ) :
    G.scalarTransition k s =
      signedArclength (G.f (k + 1)) (G.normalTargetX k (G.arclengthInv k s)) := by
  rw [NestedConvexGraphs.scalarTransition]

@[simp]
theorem scalarTransition_zero (G : NestedConvexGraphs) (k : ℕ) :
    G.scalarTransition k 0 = 0 := by simp [scalarTransition_def]

/-- Coordinate characterization `G_k(s_k(x)) = s_{k+1}(X_k(x))` for all `|x| ≤ G.r₀`. -/
theorem scalarTransition_signedArclength (G : NestedConvexGraphs) (k : ℕ) {x : ℝ}
    (hx : |x| ≤ G.r₀) :
    G.scalarTransition k (signedArclength (G.f k) x) =
      signedArclength (G.f (k + 1)) (G.normalTargetX k x) := by
  rw [scalarTransition_def, arclengthInv_signedArclength G k hx]

/-- Explicit uniform defect constant independent of `k` for the cubic transition-defect bound. -/
noncomputable def NestedConvexGraphs.defectConst (G : NestedConvexGraphs) : ℝ :=
  (2 / 3) * G.M₂ * Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) + G.M₂ / 3 + 1

theorem defectConst_def (G : NestedConvexGraphs) :
    G.defectConst = (2 / 3) * G.M₂ * Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) + G.M₂ / 3 + 1 := by
  rw [NestedConvexGraphs.defectConst]

theorem defectConst_pos (G : NestedConvexGraphs) : 0 < G.defectConst := by
  rw [defectConst_def]
  have hM₂ := G.hM₂
  have h1 : 0 ≤ (2 / 3) * G.M₂ * Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) := by positivity
  linarith

private lemma abs_arclength_diff_le (G : NestedConvexGraphs) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀) :
    |signedArclength (G.f (k + 1)) x - signedArclength (G.f k) x| ≤
      (G.M₂ / 3) * G.geomVariation k * |x| ^ 3 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  have hdiff_c2 : ContDiffOn ℝ 2 (fun t ↦ G.f (k + 1) t - G.f k t) (Set.Ioo (-G.ρ₀) G.ρ₀) :=
    (G.smooth (k + 1)).sub (G.smooth k)
  have hdiff_bdd : IsC2Bounded G.ρ₀ (fun t ↦ G.f (k + 1) t - G.f k t) :=
    isC2Bounded_sub (G.smooth (k + 1)) (G.smooth k) (G.bounded (k + 1)) (G.bounded k)
  have h'0 : deriv (fun t ↦ G.f (k + 1) t - G.f k t) 0 = 0 := by
    rw [deriv_fun_sub (differentiableAt_f G (k + 1) h0) (differentiableAt_f G k h0),
      G.deriv_zero, G.deriv_zero, sub_self]
  let d : ℝ → ℝ := fun u ↦
    Real.sqrt (1 + deriv (G.f (k + 1)) u ^ 2) - Real.sqrt (1 + deriv (G.f k) u ^ 2)
  have hd_bd : ∀ u ∈ Set.Ioo (-G.ρ₀) G.ρ₀, |d u| ≤ G.M₂ * G.geomVariation k * u ^ 2 := by
    intro u hu
    set a₁ := Real.sqrt (1 + deriv (G.f (k + 1)) u ^ 2)
    set a₀ := Real.sqrt (1 + deriv (G.f k) u ^ 2)
    have ha₁ : 1 ≤ a₁ := one_le_sqrt_one_add_sq (deriv (G.f (k + 1)) u)
    have ha₀ : 1 ≤ a₀ := one_le_sqrt_one_add_sq (deriv (G.f k) u)
    have hmul : (a₁ - a₀) * (a₁ + a₀) =
        (deriv (G.f (k + 1)) u - deriv (G.f k) u) * (deriv (G.f (k + 1)) u + deriv (G.f k) u) := by
      have h1 : a₁ ^ 2 = 1 + deriv (G.f (k + 1)) u ^ 2 := Real.sq_sqrt (by positivity)
      have h2 : a₀ ^ 2 = 1 + deriv (G.f k) u ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hdiff_d : |deriv (G.f (k + 1)) u - deriv (G.f k) u| ≤ G.geomVariation k * |u| := by
      have h := abs_deriv_le_c2Norm_mul_abs G.hρ₀ hdiff_c2 hdiff_bdd h'0 hu
      rw [deriv_fun_sub (differentiableAt_f G (k + 1) hu) (differentiableAt_f G k hu)] at h
      simpa only [geomVariation_def] using h
    have hsum_d : |deriv (G.f (k + 1)) u + deriv (G.f k) u| ≤ 2 * G.M₂ * |u| := by
      have htri := abs_add_le (deriv (G.f (k + 1)) u) (deriv (G.f k) u)
      linarith [abs_deriv_f_le G (k + 1) hu, abs_deriv_f_le G k hu]
    have hprod_eq : |a₁ - a₀| * (a₁ + a₀) =
        |deriv (G.f (k + 1)) u - deriv (G.f k) u| * |deriv (G.f (k + 1)) u + deriv (G.f k) u| := by
      rw [← abs_of_pos (by linarith : 0 < a₁ + a₀), ← abs_mul, hmul, abs_mul]
    have hprod_le : |a₁ - a₀| * (a₁ + a₀) ≤ (G.geomVariation k * |u|) * (2 * G.M₂ * |u|) := by
      rw [hprod_eq]; exact mul_le_mul hdiff_d hsum_d (abs_nonneg _)
        (mul_nonneg (geomVariation_nonneg G k) (abs_nonneg u))
    have hsq : |u| * |u| = u ^ 2 := by rw [← sq, sq_abs]
    have h2le : |a₁ - a₀| * 2 ≤ |a₁ - a₀| * (a₁ + a₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    dsimp only [d]
    have : (G.geomVariation k * |u|) * (2 * G.M₂ * |u|) =
        2 * (G.M₂ * G.geomVariation k * u ^ 2) := by
      calc (G.geomVariation k * |u|) * (2 * G.M₂ * |u|)
          = 2 * (G.M₂ * G.geomVariation k * (|u| * |u|)) := by ring
        _ = 2 * (G.M₂ * G.geomVariation k * u ^ 2) := by rw [hsq]
    linarith
  have hsub : Set.uIcc 0 x ⊆ Set.Ioo (-G.ρ₀) G.ρ₀ :=
    (convex_Ioo (-G.ρ₀) G.ρ₀).ordConnected.uIcc_subset h0 hx
  have hint1 := intervalIntegrable_arclength (continuousOn_deriv_f G (k + 1)) h0 hx
  have hint0 := intervalIntegrable_arclength (continuousOn_deriv_f G k) h0 hx
  have hsub_int : signedArclength (G.f (k + 1)) x - signedArclength (G.f k) x =
      ∫ u in (0 : ℝ)..x, d u := by
    rw [signedArclength_def, signedArclength_def, ← intervalIntegral.integral_sub hint1 hint0]
  rw [hsub_int]
  set C := G.M₂ * G.geomVariation k
  have hC : 0 ≤ C := mul_nonneg G.hM₂ (geomVariation_nonneg G k)
  have hint_d : IntervalIntegrable (fun u ↦ |d u|) MeasureTheory.volume 0 x :=
    (hint1.sub hint0).norm
  have hint_q : IntervalIntegrable (fun u ↦ C * u ^ 2) MeasureTheory.volume 0 x :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 x
  have hnorm_le : |∫ u in (0 : ℝ)..x, d u| ≤ |∫ u in (0 : ℝ)..x, C * u ^ 2| := by
    rcases le_total 0 x with hx0 | hx0
    · have h1 := intervalIntegral.abs_integral_le_integral_abs
        (f := d) (μ := MeasureTheory.volume) hx0
      have h2 := intervalIntegral.integral_mono_on hx0 hint_d hint_q
        (fun u hu ↦ hd_bd u (hsub (by rw [Set.uIcc_of_le hx0]; exact hu)))
      have h3 : 0 ≤ ∫ u in (0 : ℝ)..x, C * u ^ 2 :=
        intervalIntegral.integral_nonneg hx0 (fun u _ ↦ mul_nonneg hC (sq_nonneg u))
      rw [abs_of_nonneg h3]; exact h1.trans h2
    · rw [intervalIntegral.integral_symm x 0, abs_neg, intervalIntegral.integral_symm x 0, abs_neg]
      have h1 := intervalIntegral.abs_integral_le_integral_abs
        (f := d) (μ := MeasureTheory.volume) hx0
      have h2 := intervalIntegral.integral_mono_on hx0 hint_d.symm hint_q.symm
        (fun u hu ↦ hd_bd u (hsub (by rw [Set.uIcc_of_ge hx0]; exact hu)))
      have h3 : 0 ≤ ∫ u in x..(0 : ℝ), C * u ^ 2 :=
        intervalIntegral.integral_nonneg hx0 (fun u _ ↦ mul_nonneg hC (sq_nonneg u))
      rw [abs_of_nonneg h3]; exact h1.trans h2
  have hcalc : ∫ u in (0 : ℝ)..x, C * u ^ 2 = (C / 3) * x ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  rw [hcalc, abs_mul, abs_of_nonneg (div_nonneg hC (by norm_num : (0 : ℝ) ≤ 3)),
    abs_pow] at hnorm_le
  simpa only [C, mul_div_right_comm, mul_assoc] using hnorm_le

/-- Concrete cubic transition-defect bound with explicit constant `G.defectConst` on
`[-G.r₀, G.r₀]`. -/
theorem abs_scalarTransition_sub_le (G : NestedConvexGraphs) (k : ℕ) {s : ℝ} (hs : |s| ≤ G.r₀) :
    |G.scalarTransition k s - s| ≤ G.defectConst * G.geomVariation k * |s| ^ 3 := by
  have hs_mem := mem_arclength_image_of_abs_le_r₀ G k hs
  set x := G.arclengthInv k s
  have hx_abs : |x| ≤ G.r₀ := abs_le.2 (arclengthInv_mem_Icc G k hs_mem)
  have hx_mem : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := mem_Ioo_of_abs_le_r₀ G hx_abs
  have hsplit : G.scalarTransition k s - s =
      (signedArclength (G.f (k + 1)) (G.normalTargetX k x) - signedArclength (G.f (k + 1)) x) +
      (signedArclength (G.f (k + 1)) x - signedArclength (G.f k) x) := by
    rw [scalarTransition_def, signedArclength_arclengthInv G k hs_mem]; ring
  have hterm1 : |signedArclength (G.f (k + 1)) (G.normalTargetX k x) -
      signedArclength (G.f (k + 1)) x| ≤
      (2 / 3) * G.M₂ * Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) * G.geomVariation k * |x| ^ 3 := by
    calc |signedArclength (G.f (k + 1)) (G.normalTargetX k x) - signedArclength (G.f (k + 1)) x|
        ≤ Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) * |G.normalTargetX k x - x| :=
          signedArclength_lipschitz G (k + 1) hx_mem (normalTargetX_mem_Ioo G k hx_abs)
      _ ≤ Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) * ((2 / 3) * G.M₂ * G.geomVariation k * |x| ^ 3) :=
          mul_le_mul_of_nonneg_left (abs_normalTargetX_sub_le G k hx_abs) (Real.sqrt_nonneg _)
      _ = (2 / 3) * G.M₂ * Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) * G.geomVariation k * |x| ^ 3 := by
          ring
  have hterm2 := abs_arclength_diff_le G k hx_mem
  have hcube : |x| ^ 3 ≤ |s| ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg x) (abs_arclengthInv_le G k hs_mem) 3
  have hε := geomVariation_nonneg G k
  calc |G.scalarTransition k s - s|
      ≤ |signedArclength (G.f (k + 1)) (G.normalTargetX k x) - signedArclength (G.f (k + 1)) x| +
        |signedArclength (G.f (k + 1)) x - signedArclength (G.f k) x| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ ((2 / 3) * G.M₂ * Real.sqrt (1 + (G.M₂ * G.ρ₀) ^ 2) + G.M₂ / 3) *
          G.geomVariation k * |x| ^ 3 := by linarith
    _ ≤ G.defectConst * G.geomVariation k * |x| ^ 3 := by
        rw [defectConst_def]; have hnonneg : 0 ≤ G.geomVariation k * |x| ^ 3 := by positivity
        nlinarith
    _ ≤ G.defectConst * G.geomVariation k * |s| ^ 3 :=
        mul_le_mul_of_nonneg_left hcube (mul_nonneg (defectConst_pos G).le hε)

/-- Geometric transition-defect estimate: there exist `r > 0` and `C > 0`, independent of `k`,
such that `|G.scalarTransition k s - s| ≤ C * G.geomVariation k * |s| ^ 3` for all `|s| ≤ r`. -/
theorem transition_defect (G : NestedConvexGraphs) :
    ∃ r > 0, ∃ C > 0, ∀ k : ℕ, ∀ s : ℝ, |s| ≤ r →
      |G.scalarTransition k s - s| ≤ C * G.geomVariation k * |s| ^ 3 :=
  ⟨G.r₀, G.r₀_pos, G.defectConst, defectConst_pos G, fun k _ hs ↦
    abs_scalarTransition_sub_le G k hs⟩

/-! ### Implicit-function-theorem regularity transfer, parabolic tangency, and diagonal vanishing -/

private lemma contDiffAt_deriv_of_succ {m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) : ContDiffAt ℝ m (deriv f) x :=
  hf.derivWithin (by norm_cast)

private lemma hasFDerivAt_normalEquation_zero (G : NestedConvexGraphs) (k : ℕ)
    (hf₀' : DifferentiableAt ℝ (deriv (G.f k)) 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1, G.normalEquation k p.1 p.2))
      ((ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
        (ContinuousLinearEquiv.neg ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (0, 0) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    hasFDerivAt_snd
  have hzero_fst :
      ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) ∘L ContinuousLinearMap.fst ℝ ℝ ℝ =
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) := by apply ContinuousLinearMap.ext; intro p; simp
  have hf₀_d : HasFDerivAt (fun p : ℝ × ℝ ↦ G.f k p.1) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    have hd : HasDerivAt (G.f k) 0 0 := by
      simpa [G.deriv_zero k] using (differentiableAt_f G k h0_mem).hasDerivAt
    simpa only [Function.comp_def, hzero_fst] using hd.hasFDerivAt.comp (0, 0) hfst
  have hmul_d : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * deriv (G.f k) p.1)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    have hprod := hsnd.mul (hf₀'.hasFDerivAt.comp (0, 0) hfst)
    have h0 : (0 : ℝ × ℝ).2 • fderiv ℝ (deriv (G.f k)) 0 ∘L ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (G.f k) 0 • ContinuousLinearMap.snd ℝ ℝ ℝ = (0 : (ℝ × ℝ) →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext; intro p; simp [G.deriv_zero k]
    exact h0 ▸ hprod
  have harg_d : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + p.2 * deriv (G.f k) p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    simpa only [Pi.add_def, add_zero] using hfst.add hmul_d
  have hf₁_d : HasFDerivAt (fun p : ℝ × ℝ ↦ G.f (k + 1) (p.1 + p.2 * deriv (G.f k) p.1))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    have hd : HasDerivAt (G.f (k + 1)) 0 ((0 : ℝ) + 0 * deriv (G.f k) 0) := by
      simpa [G.deriv_zero (k + 1)] using (differentiableAt_f G (k + 1) h0_mem).hasDerivAt
    simpa only [Function.comp_def, hzero_fst] using hd.hasFDerivAt.comp (0, 0) harg_d
  have hF_d : HasFDerivAt (fun p : ℝ × ℝ ↦ G.normalEquation k p.1 p.2)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have heq : (fun p : ℝ × ℝ ↦ G.normalEquation k p.1 p.2) =
        (fun p : ℝ × ℝ ↦ G.f k p.1) - Prod.snd -
          fun p : ℝ × ℝ ↦ G.f (k + 1) (p.1 + p.2 * deriv (G.f k) p.1) := by
      funext p; exact normalEquation_def G k p.1 p.2
    rw [heq]; simpa only [zero_sub, sub_zero] using (hf₀_d.sub hsnd).sub hf₁_d
  have hprod := hfst.prodMk hF_d
  have hlin : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ) =
      ((ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
        (ContinuousLinearEquiv.neg ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext; intro p; ext <;> simp
  rwa [← hlin]

/-- Smoothness transfer to `normalParam` at `0` via the inverse function theorem: if `G.f k` and
`G.f (k + 1)` are `C^{m + 1}` at `0` (`1 ≤ m`), then `G.normalParam k` is `C^m` at `0`. -/
theorem contDiffAt_normalParam_zero (G : NestedConvexGraphs) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hf₀ : ContDiffAt ℝ (m + 1 : ℕ) (G.f k) 0)
    (hf₁ : ContDiffAt ℝ (m + 1 : ℕ) (G.f (k + 1)) 0) :
    ContDiffAt ℝ m (G.normalParam k) 0 := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, G.normalEquation k p.1 p.2)
  have hΦ0 : Φ (0, 0) = (0, 0) := by simp [Φ, normalEquation_def, G.value_zero]
  have hf₀' : ContDiffAt ℝ m (deriv (G.f k)) 0 := contDiffAt_deriv_of_succ hf₀
  have hΦ_cd : ContDiffAt ℝ m Φ (0, 0) := by
    refine contDiffAt_fst.prodMk ?_
    have h1 : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ G.f k p.1) (0, 0) :=
      (hf₀.of_le (by norm_cast; omega)).comp (0, 0) contDiffAt_fst
    have harg : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ p.1 + p.2 * deriv (G.f k) p.1) (0, 0) :=
      contDiffAt_fst.add (contDiffAt_snd.mul (hf₀'.comp (0, 0) contDiffAt_fst))
    have h3 : ContDiffAt ℝ m
        (fun p : ℝ × ℝ ↦ G.f (k + 1) (p.1 + p.2 * deriv (G.f k) p.1)) (0, 0) := by
      have hf₁m : ContDiffAt ℝ m (G.f (k + 1)) ((0 : ℝ) + 0 * deriv (G.f k) 0) := by
        simpa using hf₁.of_le (by norm_cast; omega)
      exact hf₁m.comp (0, 0) harg
    simpa only [normalEquation_def] using (h1.sub contDiffAt_snd).sub h3
  have hΦ_deriv := hasFDerivAt_normalEquation_zero G k (hf₀'.differentiableAt (by norm_cast; omega))
  have hm_ne : (m : WithTop ℕ∞) ≠ 0 := by positivity
  let Ψ := hΦ_cd.localInverse hΦ_deriv hm_ne
  have hΨ_cd : ContDiffAt ℝ m Ψ (0, 0) := by
    simpa [hΦ0] using hΦ_cd.to_localInverse hΦ_deriv hm_ne
  have hΨ_right : ∀ᶠ q in 𝓝 (0, 0), Φ (Ψ q) = q := by
    simpa [hΦ0, Ψ, ContDiffAt.localInverse] using
      (hΦ_cd.hasStrictFDerivAt hΦ_deriv hm_ne).eventually_right_inverse
  have hΨ0 : Ψ (0, 0) = (0, 0) := by
    simpa [hΦ0, Ψ] using hΦ_cd.localInverse_apply_image hΦ_deriv hm_ne
  have hslice_cont : ContinuousAt (fun x : ℝ ↦ (x, (0 : ℝ))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have h_eq : G.normalParam k =ᶠ[𝓝 0] fun x ↦ (Ψ (x, 0)).2 := by
    have hball : ∀ᶠ x : ℝ in 𝓝 0, |x| ≤ G.r₀ :=
      eventually_of_mem (Metric.ball_mem_nhds 0 G.r₀_pos) fun x hx ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; exact hx.le
    have hinv_x : ∀ᶠ x : ℝ in 𝓝 0, Φ (Ψ (x, 0)) = (x, 0) := hslice_cont.eventually hΨ_right
    have hmem_x : ∀ᶠ x : ℝ in 𝓝 0,
        x + (Ψ (x, 0)).2 * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := by
      have hΨ2 : ContinuousAt (fun x : ℝ ↦ (Ψ (x, 0)).2) 0 :=
        continuousAt_snd.comp (hΨ_cd.continuousAt.comp (f := fun x : ℝ ↦ (x, (0 : ℝ))) hslice_cont)
      have hval0 : (0 : ℝ) + (Ψ (0, 0)).2 * deriv (G.f k) 0 ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := by
        rw [hΨ0]; simpa using (⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩ : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀)
      exact (continuousAt_id.add (hΨ2.mul hf₀'.continuousAt)).eventually (isOpen_Ioo.mem_nhds hval0)
    filter_upwards [hball, hinv_x, hmem_x] with x hx hinv hmem
    have h1 : (Ψ (x, 0)).1 = x := congrArg Prod.fst hinv
    have h2 : G.normalEquation k (Ψ (x, 0)).1 (Ψ (x, 0)).2 = 0 := congrArg Prod.snd hinv
    rw [h1, normalEquation_def] at h2
    exact (normalParam_unique G k hx hmem (by linarith)).symm
  have hslice_cd : ContDiffAt ℝ m (fun x : ℝ ↦ (x, (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hΨ_slice : ContDiffAt ℝ m (fun x : ℝ ↦ Ψ (x, (0 : ℝ))) 0 :=
    ContDiffAt.comp (f := fun x : ℝ ↦ (x, (0 : ℝ))) (g := Ψ) (0 : ℝ) hΨ_cd hslice_cd
  have hcomp_cd : ContDiffAt ℝ m (fun x : ℝ ↦ (Ψ (x, 0)).2) 0 :=
    ContDiffAt.comp (f := fun x : ℝ ↦ Ψ (x, (0 : ℝ))) (g := Prod.snd) (0 : ℝ)
      contDiffAt_snd hΨ_slice
  exact hcomp_cd.congr_of_eventuallyEq h_eq

/-- Smoothness transfer to `normalTargetX` at `0`. -/
theorem contDiffAt_normalTargetX_zero (G : NestedConvexGraphs) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hf₀ : ContDiffAt ℝ (m + 1 : ℕ) (G.f k) 0)
    (hf₁ : ContDiffAt ℝ (m + 1 : ℕ) (G.f (k + 1)) 0) :
    ContDiffAt ℝ m (G.normalTargetX k) 0 := by
  have h : G.normalTargetX k = fun x ↦ x + G.normalParam k x * deriv (G.f k) x :=
    funext (normalTargetX_def G k)
  rw [h]; exact contDiffAt_id.add
    ((contDiffAt_normalParam_zero G k hm hf₀ hf₁).mul (contDiffAt_deriv_of_succ hf₀))

/-- Smoothness transfer to `signedArclength (G.f k)` at `0`. -/
theorem contDiffAt_signedArclength_zero (G : NestedConvexGraphs) (k : ℕ) {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) (G.f k) 0) :
    ContDiffAt ℝ (m + 1 : ℕ) (signedArclength (G.f k)) 0 := by
  have hf' : ContDiffAt ℝ m (deriv (G.f k)) 0 := contDiffAt_deriv_of_succ hf
  have hsqrt : ContDiffAt ℝ m (fun x ↦ Real.sqrt (1 + deriv (G.f k) x ^ 2)) 0 :=
    (contDiffAt_const.add (hf'.pow 2)).sqrt (by positivity)
  rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 by norm_cast,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (Real.sqrt (1 + deriv (G.f k) x ^ 2)), ?_, ?_⟩
  · refine ⟨Set.Ioo (-G.ρ₀) G.ρ₀, isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩, ?_⟩
    intro x hx; exact (hasDerivAt_signedArclength G.hρ₀ (continuousOn_deriv_f G k) hx).hasFDerivAt
  · exact (contDiffAt_const (c := (1 : ℝ →L[ℝ] ℝ))).smulRight hsqrt

/-- Smoothness transfer to `arclengthInv` at `0` via the inverse function theorem. -/
theorem contDiffAt_arclengthInv_zero (G : NestedConvexGraphs) (k : ℕ) {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) (G.f k) 0) :
    ContDiffAt ℝ (m + 1 : ℕ) (G.arclengthInv k) 0 := by
  have hs_cd := contDiffAt_signedArclength_zero G k hf
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  have hs_deriv : HasFDerivAt (signedArclength (G.f k))
      ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) 0 := by
    have h := hasDerivAt_signedArclength G.hρ₀ (continuousOn_deriv_f G k) h0_mem
    simp only [G.deriv_zero k, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_one] at h
    convert h.hasFDerivAt using 1; apply ContinuousLinearMap.ext; intro x; simp
  have hm_ne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by positivity
  let inv := hs_cd.localInverse hs_deriv hm_ne
  have hinv_cd : ContDiffAt ℝ (m + 1 : ℕ) inv 0 := by
    simpa [signedArclength_zero] using hs_cd.to_localInverse hs_deriv hm_ne
  have hinv_right : ∀ᶠ s in 𝓝 (0 : ℝ), signedArclength (G.f k) (inv s) = s := by
    simpa [signedArclength_zero, inv, ContDiffAt.localInverse] using
      (hs_cd.hasStrictFDerivAt hs_deriv hm_ne).eventually_right_inverse
  have hinv0 : inv 0 = 0 := by
    simpa [signedArclength_zero, inv] using hs_cd.localInverse_apply_image hs_deriv hm_ne
  have h_eq : G.arclengthInv k =ᶠ[𝓝 0] inv := by
    have hinv_ball : ∀ᶠ s in 𝓝 (0 : ℝ), |inv s| ≤ G.r₀ := by
      have hval : inv 0 ∈ Metric.ball (0 : ℝ) G.r₀ := by
        rw [hinv0, Metric.mem_ball, dist_self]; exact G.r₀_pos
      filter_upwards [hinv_cd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hval)] with s hs
      change dist (inv s) 0 < G.r₀ at hs
      rw [Real.dist_eq, sub_zero] at hs; exact hs.le
    filter_upwards [hinv_right, hinv_ball] with s hs hball
    have harc := arclengthInv_signedArclength G k hball
    rwa [hs] at harc
  exact hinv_cd.congr_of_eventuallyEq h_eq

/-- Smoothness transfer to `scalarTransition` at `0`: if `G.f k` and `G.f (k + 1)` are
`C^{m + 1}` at `0` (`1 ≤ m`), then `G.scalarTransition k` is `C^m` at `0`. -/
theorem contDiffAt_scalarTransition_zero (G : NestedConvexGraphs) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hf₀ : ContDiffAt ℝ (m + 1 : ℕ) (G.f k) 0)
    (hf₁ : ContDiffAt ℝ (m + 1 : ℕ) (G.f (k + 1)) 0) :
    ContDiffAt ℝ m (G.scalarTransition k) 0 := by
  have hs₁ : ContDiffAt ℝ m (signedArclength (G.f (k + 1))) (G.normalTargetX k 0) := by
    rw [normalTargetX_zero]
    exact (contDiffAt_signedArclength_zero G (k + 1) hf₁).of_le (by norm_cast; omega)
  have hX := contDiffAt_normalTargetX_zero G k hm hf₀ hf₁
  have hinv : ContDiffAt ℝ m (G.arclengthInv k) 0 :=
    (contDiffAt_arclengthInv_zero G k hf₀).of_le (by norm_cast; omega)
  have h1 : ContDiffAt ℝ m (fun x ↦ signedArclength (G.f (k + 1)) (G.normalTargetX k x))
      (G.arclengthInv k 0) := by rw [arclengthInv_zero]; exact hs₁.comp 0 hX
  have hcomp : G.scalarTransition k =
      (fun x ↦ signedArclength (G.f (k + 1)) (G.normalTargetX k x)) ∘ G.arclengthInv k :=
    funext (scalarTransition_def G k)
  rw [hcomp]; exact h1.comp 0 hinv

private lemma abs_le_of_mem_Icc_zero {u t : ℝ} (hu : u ∈ Set.Icc (min 0 t) (max 0 t)) :
    |u| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [min_eq_left h, max_eq_right h] at hu
    rw [abs_of_nonneg hu.1, abs_of_nonneg h]; exact hu.2
  · rw [min_eq_right h, max_eq_left h] at hu
    rw [abs_of_nonpos hu.2, abs_of_nonpos h]; linarith [hu.1]

private lemma deriv_deriv_eq_zero_of_cubic_bound {ψ : ℝ → ℝ} {r K : ℝ} (hr : 0 < r)
    (hcd : ContDiffAt ℝ 2 ψ 0) (hψ0 : ψ 0 = 0) (hψ'0 : deriv ψ 0 = 0)
    (hbd : ∀ t, |t| ≤ r → |ψ t| ≤ K * |t| ^ 3) :
    deriv (deriv ψ) 0 = 0 := by
  have hcd' : ContDiffAt ℝ 1 (deriv ψ) 0 := contDiffAt_deriv_of_succ (m := 1) hcd
  have hψ_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ t :=
    (hcd.eventually (by decide)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  rcases Metric.eventually_nhds_iff.1 hψ_diff_ev with ⟨δ, hδ, hdiff_ball⟩
  set r₁ := min r (δ / 2)
  have hr₁ : 0 < r₁ := lt_min hr (half_pos hδ)
  have hslope : Tendsto (fun t : ℝ ↦ (deriv ψ t - deriv ψ 0) / t) (𝓝[≠] 0)
      (𝓝 (deriv (deriv ψ) 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.1 (hcd'.differentiableAt (by norm_num)).hasDerivAt
    have hfn : slope (deriv ψ) 0 = fun t : ℝ ↦ (deriv ψ t - deriv ψ 0) / t := by
      funext t; rw [slope_def_field, sub_zero]
    rwa [← hfn]
  have hnum : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ c ∈ Set.Ioo (min 0 t) (max 0 t),
      (ψ t - (deriv (deriv ψ) 0 / 2) * t ^ 2) / t ^ 2 =
        (deriv ψ c - deriv (deriv ψ) 0 * c) / (2 * c) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr₁), self_mem_nhdsWithin] with
      t ht (hne : t ≠ 0)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hlt_δ : ∀ u ∈ Set.Icc (min 0 t) (max 0 t), DifferentiableAt ℝ ψ u := fun u hu ↦
      hdiff_ball (by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt (abs_le_of_mem_Icc_zero hu)
          (lt_of_lt_of_le ht (le_trans (min_le_right _ _) (half_lt_self hδ).le)))
    let f₁ : ℝ → ℝ := fun u ↦ ψ u - (deriv (deriv ψ) 0 / 2) * u ^ 2
    let f₂ : ℝ → ℝ := fun u ↦ u ^ 2
    have hf₁_d : ∀ u ∈ Set.Icc (min 0 t) (max 0 t),
        HasDerivAt f₁ (deriv ψ u - deriv (deriv ψ) 0 * u) u := fun u hu ↦ by
      have hq' : HasDerivAt (fun v : ℝ ↦ (deriv (deriv ψ) 0 / 2) * v ^ 2)
          (deriv (deriv ψ) 0 * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul (deriv (deriv ψ) 0 / 2) using 1; ring
      exact (hlt_δ u hu).hasDerivAt.sub hq'
    have hf₂_d : ∀ u ∈ Set.Icc (min 0 t) (max 0 t), HasDerivAt f₂ (2 * u) u := fun u _ ↦ by
      convert hasDerivAt_pow 2 u using 1; ring
    have hf10 : f₁ 0 = 0 := by simp [f₁, hψ0]
    have hf20 : f₂ 0 = 0 := by simp [f₂]
    have hmvt : ∀ {a b : ℝ}, a < b → min 0 t = a → max 0 t = b → ∃ c ∈ Set.Ioo a b,
          (f₂ b - f₂ a) * (deriv ψ c - deriv (deriv ψ) 0 * c) = (f₁ b - f₁ a) * (2 * c) :=
      fun hab ha hb ↦ exists_ratio_hasDerivAt_eq_ratio_slope f₁
        (fun u ↦ deriv ψ u - deriv (deriv ψ) 0 * u) hab
        (fun u hu ↦ (hf₁_d u (by rwa [ha, hb])).continuousAt.continuousWithinAt)
        (fun u hu ↦ hf₁_d u (by rw [ha, hb]; exact Set.Ioo_subset_Icc_self hu))
        f₂ (fun u ↦ 2 * u)
        (fun u hu ↦ (hf₂_d u (by rwa [ha, hb])).continuousAt.continuousWithinAt)
        (fun u hu ↦ hf₂_d u (by rw [ha, hb]; exact Set.Ioo_subset_Icc_self hu))
    rcases lt_or_gt_of_ne hne with ht_neg | ht_pos
    · obtain ⟨c, hc, hcmvt⟩ := hmvt ht_neg (min_eq_right ht_neg.le) (max_eq_left ht_neg.le)
      refine ⟨c, by rwa [min_eq_right ht_neg.le, max_eq_left ht_neg.le], ?_⟩
      rw [hf10, hf20, zero_sub, zero_sub] at hcmvt; dsimp only [f₁, f₂] at hcmvt
      rw [div_eq_div_iff (pow_ne_zero 2 hne) (mul_ne_zero two_ne_zero hc.2.ne)]; linarith
    · obtain ⟨c, hc, hcmvt⟩ := hmvt ht_pos (min_eq_left ht_pos.le) (max_eq_right ht_pos.le)
      refine ⟨c, by rwa [min_eq_left ht_pos.le, max_eq_right ht_pos.le], ?_⟩
      rw [hf10, hf20, sub_zero, sub_zero] at hcmvt; dsimp only [f₁, f₂] at hcmvt
      rw [div_eq_div_iff (pow_ne_zero 2 hne) (mul_ne_zero two_ne_zero hc.1.ne')]; linarith
  have hsub_tendsto :
      Tendsto (fun t : ℝ ↦ (ψ t - (deriv (deriv ψ) 0 / 2) * t ^ 2) / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hslope0 : Tendsto (fun c : ℝ ↦ (deriv ψ c - deriv (deriv ψ) 0 * c) / (2 * c))
        (𝓝[≠] 0) (𝓝 0) := by
      have heq : (fun c : ℝ ↦ (deriv ψ c - deriv (deriv ψ) 0 * c) / (2 * c)) =ᶠ[𝓝[≠] 0]
          fun c ↦ ((deriv ψ c - deriv ψ 0) / c - deriv (deriv ψ) 0) / 2 := by
        filter_upwards [self_mem_nhdsWithin] with c (hc : c ≠ 0)
        rw [hψ'0, sub_zero]; field_simp [hc]
      have hlim := ((hslope.sub_const (deriv (deriv ψ) 0)).div_const 2)
      rw [sub_self, zero_div] at hlim; exact hlim.congr' heq.symm
    rcases (Metric.nhdsWithin_basis_ball.tendsto_iff Metric.nhds_basis_ball).1 hslope0 ε hε with
      ⟨η, hη, hη_bd⟩
    filter_upwards [hnum, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hη)] with t ⟨c, hc, hce⟩ ht
    rw [hce]
    have hc_ne : c ≠ 0 := by
      rcases le_total 0 t with h0t | ht0
      · rw [min_eq_left h0t] at hc; exact hc.1.ne'
      · rw [max_eq_left ht0] at hc; exact hc.2.ne
    have hc_dist : dist c 0 < η := by
      rw [Metric.mem_ball] at ht; rw [Real.dist_eq, sub_zero] at ht ⊢
      exact lt_of_le_of_lt (abs_le_of_mem_Icc_zero (Set.Ioo_subset_Icc_self hc)) ht
    simpa [Real.dist_eq, sub_zero] using hη_bd c ⟨hc_dist, hc_ne⟩
  have hlim_val : Tendsto (fun t : ℝ ↦ ψ t / t ^ 2) (𝓝[≠] 0) (𝓝 (deriv (deriv ψ) 0 / 2)) := by
    have heq_t : (fun t : ℝ ↦ ψ t / t ^ 2) =ᶠ[𝓝[≠] 0]
        fun t ↦ (ψ t - (deriv (deriv ψ) 0 / 2) * t ^ 2) / t ^ 2 + deriv (deriv ψ) 0 / 2 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0); field_simp [ht]; ring
    simpa using (hsub_tendsto.add_const (deriv (deriv ψ) 0 / 2)).congr' heq_t.symm
  have hlim_zero : Tendsto (fun t : ℝ ↦ ψ t / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hK : Tendsto (fun t : ℝ ↦ K * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ K * |t|) (𝓝 0) (𝓝 (K * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin] with
      t ht (hne : t ≠ 0)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have htabs : 0 < |t| := abs_pos.mpr hne
    rw [Real.norm_eq_abs, abs_div, abs_pow]
    calc |ψ t| / |t| ^ 2 ≤ (K * |t| ^ 3) / |t| ^ 2 :=
          div_le_div_of_nonneg_right (hbd t ht.le) (sq_nonneg _)
      _ = K * |t| := by field_simp [htabs.ne']
  linarith [tendsto_nhds_unique hlim_val hlim_zero]

/-- Parabolic tangency: if `G.f k` and `G.f (k + 1)` are `C^3` at `0`, then `G.scalarTransition k`
is `C^2` at `0` with value `0`, first derivative `1`, and second derivative `0`. -/
theorem parabolic_tangency (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 3 (G.f k) 0) (hf₁ : ContDiffAt ℝ 3 (G.f (k + 1)) 0) :
    ContDiffAt ℝ 2 (G.scalarTransition k) 0 ∧ G.scalarTransition k 0 = 0 ∧
    deriv (G.scalarTransition k) 0 = 1 ∧ deriv (deriv (G.scalarTransition k)) 0 = 0 := by
  have hcd : ContDiffAt ℝ 2 (G.scalarTransition k) 0 :=
    contDiffAt_scalarTransition_zero G k (m := 2) (by omega)
      (by simpa using hf₀) (by simpa using hf₁)
  let ψ : ℝ → ℝ := fun s ↦ G.scalarTransition k s - s
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  set K := G.defectConst * G.geomVariation k
  have hψ_d1 : HasDerivAt ψ 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ K * |t| ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ K * |t| ^ 2) (𝓝 0) (𝓝 (K * |(0 : ℝ)| ^ 2)) :=
        (continuous_const.mul (continuous_abs.pow 2)).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 G.r₀_pos), self_mem_nhdsWithin] with
      t ht (hne : t ≠ 0)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have htabs : 0 < |t| := abs_pos.mpr hne
    rw [Real.norm_eq_abs, smul_eq_mul, zero_add, hψ0, sub_zero, abs_mul, abs_inv]
    calc |t|⁻¹ * |ψ t| ≤ |t|⁻¹ * (K * |t| ^ 3) :=
          mul_le_mul_of_nonneg_left (abs_scalarTransition_sub_le G k ht.le)
            (inv_nonneg.mpr htabs.le)
      _ = K * |t| ^ 2 := by field_simp [htabs.ne']
  have hG'0 : deriv (G.scalarTransition k) 0 = 1 := by
    have hdiffG : DifferentiableAt ℝ (G.scalarTransition k) 0 := hcd.differentiableAt (by norm_num)
    have hsub := hψ_d1.deriv
    have heq : deriv ψ 0 = deriv (G.scalarTransition k) 0 - 1 := by
      simpa using deriv_fun_sub hdiffG differentiableAt_id
    linarith
  have hψ_d2 : deriv (deriv ψ) 0 = 0 :=
    deriv_deriv_eq_zero_of_cubic_bound G.r₀_pos (hcd.sub contDiffAt_id) hψ0 hψ_d1.deriv
      (fun t ht ↦ abs_scalarTransition_sub_le G k ht)
  have hG''0 : deriv (deriv (G.scalarTransition k)) 0 = 0 := by
    have hev : deriv ψ =ᶠ[𝓝 0] fun s ↦ deriv (G.scalarTransition k) s - 1 := by
      filter_upwards [(hcd.eventually (by decide)).mono fun s hs ↦
        hs.differentiableAt (by norm_num)] with s hs
      simpa using deriv_fun_sub hs differentiableAt_id
    have hdiffG' : DifferentiableAt ℝ (deriv (G.scalarTransition k)) 0 :=
      (contDiffAt_deriv_of_succ (m := 1) (by simpa using hcd)).differentiableAt (by norm_num)
    rw [hev.deriv_eq, deriv_fun_sub hdiffG' (differentiableAt_const _), deriv_const, sub_zero]
      at hψ_d2
    exact hψ_d2
  exact ⟨hcd, scalarTransition_zero G k, hG'0, hG''0⟩

/-- Diagonal vanishing: if `G.f (k + 1)` agrees with `G.f k` on `Set.Ioo (-G.ρ₀) G.ρ₀`, then
`G.scalarTransition k` is the identity on `[-G.r₀, G.r₀]` and every iterated derivative of
`s ↦ G.scalarTransition k s - s` vanishes at `0`. -/
theorem diagonal_vanishing (G : NestedConvexGraphs) (k : ℕ)
    (heq : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f (k + 1) x = G.f k x) :
    (∀ s, |s| ≤ G.r₀ → G.scalarTransition k s = s) ∧
    (∀ j : ℕ, iteratedDeriv j (fun s ↦ G.scalarTransition k s - s) 0 = 0) := by
  have hε0 : G.geomVariation k = 0 := by
    have hzero : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀,
        |G.f (k + 1) x - G.f k x| ≤ 0 ∧
        |deriv (fun t ↦ G.f (k + 1) t - G.f k t) x| ≤ 0 ∧
        |deriv (deriv (fun t ↦ G.f (k + 1) t - G.f k t)) x| ≤ 0 := fun x hx ↦ by
      have hev : (fun t ↦ G.f (k + 1) t - G.f k t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; simp [heq t ht]
      have hev1 : deriv (fun t ↦ G.f (k + 1) t - G.f k t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        have hevt : (fun u ↦ G.f (k + 1) u - G.f k u) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu; simp [heq u hu]
        rw [hevt.deriv_eq, deriv_const]
      exact ⟨by simp [heq x hx], by rw [hev.deriv_eq, deriv_const, abs_zero],
        by rw [hev1.deriv_eq, deriv_const, abs_zero]⟩
    exact le_antisymm (c2Norm_le G.hρ₀ hzero) (geomVariation_nonneg G k)
  have hid : ∀ s, |s| ≤ G.r₀ → G.scalarTransition k s = s := fun s hs ↦ by
    have hbd := abs_scalarTransition_sub_le G k hs
    rw [hε0, mul_zero, zero_mul] at hbd
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _)))
  refine ⟨hid, fun j ↦ ?_⟩
  have hev : (fun s ↦ G.scalarTransition k s - s) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds 0 G.r₀_pos] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; simp [hid s hs.le]
  rw [hev.iteratedDeriv_eq]
  have hzero_iter : ∀ n (x : ℝ), iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [iteratedDeriv_succ,
        show iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext ih, deriv_const]
  exact hzero_iter j 0

/-! ### Normalized transition defect -/

/-- The normalized transition defect `D_k(r) = sup_{0 < |s| ≤ r} |G_k(s) - s| / |s|^3`. -/
noncomputable def NestedConvexGraphs.normalizedDefect (G : NestedConvexGraphs) (k : ℕ)
    (r : ℝ) : ℝ :=
  sSup ((fun s ↦ |G.scalarTransition k s - s| / |s| ^ 3) '' {s : ℝ | 0 < |s| ∧ |s| ≤ r})

theorem normalizedDefect_def (G : NestedConvexGraphs) (k : ℕ) (r : ℝ) :
    G.normalizedDefect k r = sSup ((fun s ↦ |G.scalarTransition k s - s| / |s| ^ 3) ''
      {s : ℝ | 0 < |s| ∧ |s| ≤ r}) := by rw [NestedConvexGraphs.normalizedDefect]

private lemma bddAbove_normalizedDefect_image (G : NestedConvexGraphs) (k : ℕ) {r : ℝ}
    (hr : r ≤ G.r₀) :
    BddAbove ((fun s ↦ |G.scalarTransition k s - s| / |s| ^ 3) '' {s : ℝ | 0 < |s| ∧ |s| ≤ r}) := by
  refine ⟨G.defectConst * G.geomVariation k, ?_⟩; rintro y ⟨s, ⟨hs_pos, hs_le⟩, rfl⟩
  exact (div_le_iff₀ (pow_pos hs_pos 3)).mpr (abs_scalarTransition_sub_le G k (hs_le.trans hr))

/-- Nonnegativity of `normalizedDefect G k r` for `0 < r ≤ G.r₀`. -/
theorem normalizedDefect_nonneg (G : NestedConvexGraphs) (k : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ G.r₀) : 0 ≤ G.normalizedDefect k r := by
  have hmem : r ∈ {s : ℝ | 0 < |s| ∧ |s| ≤ r} := ⟨by rwa [abs_of_pos hr0], by rw [abs_of_pos hr0]⟩
  exact le_trans (div_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) 3))
    (le_csSup (bddAbove_normalizedDefect_image G k hr) ⟨r, hmem, rfl⟩)

/-- Upper bound `D_k(r) ≤ G.defectConst * G.geomVariation k` for `0 < r ≤ G.r₀`. -/
theorem normalizedDefect_le (G : NestedConvexGraphs) (k : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ G.r₀) : G.normalizedDefect k r ≤ G.defectConst * G.geomVariation k := by
  have hne : ({s : ℝ | 0 < |s| ∧ |s| ≤ r}).Nonempty :=
    ⟨r, ⟨by rwa [abs_of_pos hr0], by rw [abs_of_pos hr0]⟩⟩
  refine csSup_le (hne.image _) ?_; rintro y ⟨s, ⟨hs_pos, hs_le⟩, rfl⟩
  exact (div_le_iff₀ (pow_pos hs_pos 3)).mpr (abs_scalarTransition_sub_le G k (hs_le.trans hr))

/-- Pointwise recovery of the cubic transition-defect bound from `normalizedDefect`. -/
theorem abs_scalarTransition_sub_le_normalizedDefect (G : NestedConvexGraphs) (k : ℕ) {r s : ℝ}
    (hr : r ≤ G.r₀) (hs : |s| ≤ r) :
    |G.scalarTransition k s - s| ≤ G.normalizedDefect k r * |s| ^ 3 := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hs_pos : 0 < |s| := abs_pos.mpr hs0
    exact (div_le_iff₀ (pow_pos hs_pos 3)).mp
      (le_csSup (bddAbove_normalizedDefect_image G k hr) ⟨s, ⟨hs_pos, hs⟩, rfl⟩)

end Papers.arxiv_2604_09872

end
