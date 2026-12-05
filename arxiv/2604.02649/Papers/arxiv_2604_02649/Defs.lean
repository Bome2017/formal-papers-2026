module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergi Burniol Clotet, Françoise Dal'Bo,
   Sergio Herrero Vila, "Bellis strong stable sets on infinite hyperbolic surfaces",
   arXiv:2604.02649, https://arxiv.org/abs/2604.02649. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement

/-!
# Core Definitions for Bellis Strong Stable Sets on Infinite Hyperbolic Surfaces

Formalizes the foundational objects from Section 2 (`Preliminaries`) of Burniol Clotet, Dal'Bo,
and Herrero Vila (`arXiv:2604.02649`):

* The unit tangent bundle $T^1\mathbb{H}^2$ identified with $\mathrm{PSL}(2, \mathbb{R})$ via the
  simply transitive action on unit tangent vectors, together with the geodesic flow $(g_t)$ and
  horocyclic flow $(h_s)$ (`geodesicFlow`, `horocycleFlow`).
* The Busemann cocycle $B_\xi(x, y)$ (`busemann`) and horocycles (`horocycle`).
* The Ballmann distance $d_1$ on $T^1\mathbb{H}^2$ (`distOne`) and its quotient on
  $T^1 S = \Gamma \backslash T^1\mathbb{H}^2$ (`surfDistOne`), defining the strong-stable set
  $W^{ss}(u)$ (`strongStableSet`).
* Nested sequences of hyperbolic isometries (`IsNestedSequence`).

## Main declarations

* `Papers.arxiv_2604_02649.basepoint`, `Papers.arxiv_2604_02649.forwardEndpoint`,
  `Papers.arxiv_2604_02649.backwardEndpoint`, `Papers.arxiv_2604_02649.unitTangentOf`
* `Papers.arxiv_2604_02649.geodesicFlow`, `Papers.arxiv_2604_02649.horocycleFlow`
* `Papers.arxiv_2604_02649.busemann`, `Papers.arxiv_2604_02649.horocycle`
* `Papers.arxiv_2604_02649.distOne`, `Papers.arxiv_2604_02649.HyperbolicSurface`,
  `Papers.arxiv_2604_02649.UnitTangentSurface`, `Papers.arxiv_2604_02649.surfDistOne`,
  `Papers.arxiv_2604_02649.strongStableSet`
* `Papers.arxiv_2604_02649.IsNestedSequence`

## Source correspondence

* `STRONG_STABLE_SETS.tex` (`arXiv:2604.02649`, Section 2):
  - Busemann cocycle (`STRONG_STABLE_SETS.tex:212-219`): `busemann`, `busemann_infty`,
    `busemann_smul`, `busemann_add`, `abs_busemann_le_dist`.
  - Horocycles (`STRONG_STABLE_SETS.tex:227-235`): `horocycle`.
  - Geodesic and horocyclic flows (`STRONG_STABLE_SETS.tex:252-260`): `geodesicFlow`,
    `horocycleFlow`, `geodesicFlow_horocycleFlow`.
  - Ballmann distance $d_1$ and strong-stable set (`STRONG_STABLE_SETS.tex:263-304`): `distOne`,
    `surfDistOne`, `strongStableSet`, `horocycleOrbit_subset_strongStableSet`.
  - Nested sequence (`STRONG_STABLE_SETS.tex:317-335`, ):
    `IsNestedSequence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace Papers.arxiv_2604_02649

open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_coe
  upperRightHom_smul_infty)
open Matrix.SpecialLinearGroup (dilation dilation_add dilation_inv dilation_zero)
open TauCeti.UpperHalfPlane (IsHyperbolic attractingFixedPoint dilation_smul_infty
  eq_of_geodesicLine_zero_eq_of_smul_infty_eq exists_eq_upperRightHom_mul_dilation
  exists_geodesicLine_zero_eq_and_smul_infty_eq geodesicLine geodesicLine_def
  geodesicLine_mul_dilation geodesicLine_one_apply geodesicLine_zero hyperbolicAxis
  repellingFixedPoint smul_geodesicLine translationLength upperRightHom_smul)

/-! ### 1. Unit Tangent Bundle `T¹ℍ² ≃ PSL(2, ℝ)` and Flows -/

/-- The basepoint $\tilde v(0) \in \mathbb{H}^2$ of a unit tangent vector
$\tilde v \in T^1\mathbb{H}^2$ identified with $\mathrm{PSL}(2, \mathbb{R})$. -/
@[expose] def basepoint (v : PSL(2, ℝ)) : ℍ :=
  geodesicLine v 0

/-- Definitional unfolding of `basepoint`. -/
theorem basepoint_def (v : PSL(2, ℝ)) : basepoint v = geodesicLine v 0 := rfl

/-- `basepoint v` is `v • I`. -/
theorem basepoint_eq_smul_I (v : PSL(2, ℝ)) : basepoint v = v • UpperHalfPlane.I :=
  geodesicLine_zero v

/-- Left action of `PSL(2, ℝ)` on `basepoint`. -/
@[simp]
theorem basepoint_mul (g v : PSL(2, ℝ)) : basepoint (g * v) = g • basepoint v := by
  simp [basepoint_def]

/-- The forward ideal endpoint $\tilde v(+\infty) \in \partial\mathbb{H}^2$ of $\tilde v$. -/
@[expose] def forwardEndpoint (v : PSL(2, ℝ)) : OnePoint ℝ :=
  v • (∞ : OnePoint ℝ)

/-- Definitional unfolding of `forwardEndpoint`. -/
theorem forwardEndpoint_def (v : PSL(2, ℝ)) : forwardEndpoint v = v • (∞ : OnePoint ℝ) := rfl

/-- Left action of `PSL(2, ℝ)` on `forwardEndpoint`. -/
@[simp]
theorem forwardEndpoint_mul (g v : PSL(2, ℝ)) :
    forwardEndpoint (g * v) = g • forwardEndpoint v := by
  simp [forwardEndpoint_def, mul_smul]

/-- The backward ideal endpoint $\tilde v(-\infty) \in \partial\mathbb{H}^2$ of $\tilde v$. -/
@[expose] def backwardEndpoint (v : PSL(2, ℝ)) : OnePoint ℝ :=
  v • ((0 : ℝ) : OnePoint ℝ)

/-- Definitional unfolding of `backwardEndpoint`. -/
theorem backwardEndpoint_def (v : PSL(2, ℝ)) :
    backwardEndpoint v = v • ((0 : ℝ) : OnePoint ℝ) := rfl

/-- Left action of `PSL(2, ℝ)` on `backwardEndpoint`. -/
@[simp]
theorem backwardEndpoint_mul (g v : PSL(2, ℝ)) :
    backwardEndpoint (g * v) = g • backwardEndpoint v := by
  simp [backwardEndpoint_def, mul_smul]

/-- The reference unit tangent vector $\tilde u_0 \in T^1\mathbb{H}^2$ based at $i$ and pointing
toward $\infty$. -/
@[expose] def tildeU0 : PSL(2, ℝ) := 1

/-- Definitional unfolding of `tildeU0`. -/
theorem tildeU0_def : tildeU0 = (1 : PSL(2, ℝ)) := rfl

@[simp]
theorem basepoint_tildeU0 : basepoint tildeU0 = UpperHalfPlane.I := by
  simp [basepoint_def, tildeU0_def, geodesicLine_zero]

@[simp]
theorem forwardEndpoint_tildeU0 : forwardEndpoint tildeU0 = (∞ : OnePoint ℝ) := by
  simp [tildeU0_def, forwardEndpoint_def]

@[simp]
theorem geodesicLine_tildeU0 (t : ℝ) :
    geodesicLine tildeU0 t = UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t) := by
  rw [tildeU0_def, geodesicLine_one_apply]

/-- The unique unit tangent vector in $T^1\mathbb{H}^2$ with basepoint $z \in \mathbb{H}^2$ and
forward ideal endpoint $\xi \in \partial\mathbb{H}^2$. -/
@[expose] def unitTangentOf (z : ℍ) (ξ : OnePoint ℝ) : PSL(2, ℝ) :=
  (exists_geodesicLine_zero_eq_and_smul_infty_eq z ξ).choose

/-- Definitional unfolding of `unitTangentOf`. -/
theorem unitTangentOf_def (z : ℍ) (ξ : OnePoint ℝ) :
    unitTangentOf z ξ = (exists_geodesicLine_zero_eq_and_smul_infty_eq z ξ).choose := rfl

@[simp]
theorem basepoint_unitTangentOf (z : ℍ) (ξ : OnePoint ℝ) :
    basepoint (unitTangentOf z ξ) = z :=
  (exists_geodesicLine_zero_eq_and_smul_infty_eq z ξ).choose_spec.1

@[simp]
theorem forwardEndpoint_unitTangentOf (z : ℍ) (ξ : OnePoint ℝ) :
    forwardEndpoint (unitTangentOf z ξ) = ξ :=
  (exists_geodesicLine_zero_eq_and_smul_infty_eq z ξ).choose_spec.2

/-- Uniqueness of a unit tangent vector from its basepoint and forward ideal endpoint. -/
theorem eq_unitTangentOf {v : PSL(2, ℝ)} {z : ℍ} {ξ : OnePoint ℝ}
    (hz : basepoint v = z) (hξ : forwardEndpoint v = ξ) :
    v = unitTangentOf z ξ :=
  eq_of_geodesicLine_zero_eq_of_smul_infty_eq
    (hz.trans (basepoint_unitTangentOf z ξ).symm)
    (hξ.trans (forwardEndpoint_unitTangentOf z ξ).symm)

/-- Naturality of `unitTangentOf` under the left action of `PSL(2, ℝ)`. -/
theorem mul_unitTangentOf (g : PSL(2, ℝ)) (z : ℍ) (ξ : OnePoint ℝ) :
    g * unitTangentOf z ξ = unitTangentOf (g • z) (g • ξ) :=
  eq_unitTangentOf
    (by rw [basepoint_mul, basepoint_unitTangentOf])
    (by rw [forwardEndpoint_mul, forwardEndpoint_unitTangentOf])

/-- The geodesic flow $(g_t)_{t \in \mathbb{R}}$ on $T^1\mathbb{H}^2$. -/
@[expose] def geodesicFlow (t : ℝ) (v : PSL(2, ℝ)) : PSL(2, ℝ) :=
  v * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))

/-- Definitional unfolding of `geodesicFlow`. -/
theorem geodesicFlow_def (t : ℝ) (v : PSL(2, ℝ)) :
    geodesicFlow t v = v * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := rfl

@[simp]
theorem geodesicFlow_zero (v : PSL(2, ℝ)) : geodesicFlow 0 v = v := by
  simp [geodesicFlow_def, dilation_zero]

theorem geodesicFlow_add (s t : ℝ) (v : PSL(2, ℝ)) :
    geodesicFlow (s + t) v = geodesicFlow s (geodesicFlow t v) := by
  simp only [geodesicFlow_def, mul_assoc]
  congr 1
  rw [← QuotientGroup.mk_mul, ← dilation_add, add_comm, dilation_add, QuotientGroup.mk_mul]

theorem mul_geodesicFlow (g : PSL(2, ℝ)) (t : ℝ) (v : PSL(2, ℝ)) :
    g * geodesicFlow t v = geodesicFlow t (g * v) := by
  simp [geodesicFlow_def, mul_assoc]

@[simp]
theorem geodesicLine_geodesicFlow (t : ℝ) (v : PSL(2, ℝ)) (s : ℝ) :
    geodesicLine (geodesicFlow t v) s = geodesicLine v (t + s) :=
  geodesicLine_mul_dilation v t s

@[simp]
theorem basepoint_geodesicFlow (t : ℝ) (v : PSL(2, ℝ)) :
    basepoint (geodesicFlow t v) = geodesicLine v t := by
  rw [basepoint_def, geodesicLine_geodesicFlow, add_zero]

@[simp]
theorem forwardEndpoint_geodesicFlow (t : ℝ) (v : PSL(2, ℝ)) :
    forwardEndpoint (geodesicFlow t v) = forwardEndpoint v := by
  rw [forwardEndpoint_def, forwardEndpoint_def, geodesicFlow_def, mul_smul, dilation_smul_infty]

/-- The horocyclic flow $(h_s)_{s \in \mathbb{R}}$ on $T^1\mathbb{H}^2$. -/
@[expose] def horocycleFlow (s : ℝ) (v : PSL(2, ℝ)) : PSL(2, ℝ) :=
  v * upperRightHom s

/-- Definitional unfolding of `horocycleFlow`. -/
theorem horocycleFlow_def (s : ℝ) (v : PSL(2, ℝ)) :
    horocycleFlow s v = v * upperRightHom s := rfl

@[simp]
theorem horocycleFlow_zero (v : PSL(2, ℝ)) : horocycleFlow 0 v = v := by
  simp [horocycleFlow_def]

theorem horocycleFlow_add (s₁ s₂ : ℝ) (v : PSL(2, ℝ)) :
    horocycleFlow (s₁ + s₂) v = horocycleFlow s₁ (horocycleFlow s₂ v) := by
  simp only [horocycleFlow_def, mul_assoc]
  congr 1
  rw [← AddChar.map_add_eq_mul, add_comm, AddChar.map_add_eq_mul]

theorem mul_horocycleFlow (g : PSL(2, ℝ)) (s : ℝ) (v : PSL(2, ℝ)) :
    g * horocycleFlow s v = horocycleFlow s (g * v) := by
  simp [horocycleFlow_def, mul_assoc]

@[simp]
theorem forwardEndpoint_horocycleFlow (s : ℝ) (v : PSL(2, ℝ)) :
    forwardEndpoint (horocycleFlow s v) = forwardEndpoint v := by
  simp [forwardEndpoint_def, horocycleFlow_def, mul_smul, upperRightHom_smul_infty]

/-- Conjugation relation between the geodesic and horocyclic flows:
$g_t(h_s(\tilde v)) = h_{s e^{-t}}(g_t(\tilde v))$. -/
theorem geodesicFlow_horocycleFlow (t s : ℝ) (v : PSL(2, ℝ)) :
    geodesicFlow t (horocycleFlow s v) = horocycleFlow (s * Real.exp (-t)) (geodesicFlow t v) := by
  have hconj :
      upperRightHom s * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom (s * Real.exp (-t)) := by
    refine FaithfulSMul.eq_of_smul_eq_smul fun z : ℍ ↦ UpperHalfPlane.coe_injective ?_
    rw [mul_smul, mul_smul, upperRightHom_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.pslMk_smul,
      TauCeti.UpperHalfPlane.coe_dilation_smul, UpperHalfPlane.pslMk_smul,
      TauCeti.UpperHalfPlane.coe_dilation_smul, upperRightHom_smul, UpperHalfPlane.coe_vadd]
    push_cast
    calc (s : ℂ) + Complex.exp ↑t * (z : ℂ)
        = (s : ℂ) * (Complex.exp ↑t * Complex.exp (-↑t)) + Complex.exp ↑t * (z : ℂ) := by
            rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp ↑t * ((s : ℂ) * Complex.exp (-↑t) + (z : ℂ)) := by ring
  simp only [geodesicFlow_def, horocycleFlow_def, mul_assoc, hconj]

/-! ### 2. Busemann Cocycle and Horocycles -/

private lemma dist_geodesicLine_one_sub_tendsto (x : ℍ) :
    Tendsto (fun t : ℝ ↦ dist x (geodesicLine 1 t) - t) atTop (𝓝 (-Real.log x.im)) := by
  have him : 0 < x.im := x.im_pos
  have hcosh (t : ℝ) :
      Real.cosh (dist x (geodesicLine 1 t)) =
        Real.exp t / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * Real.exp (-t) := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, sub_zero]
    have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have him_ne : x.im ≠ 0 := him.ne'
    rw [Real.exp_neg]
    field_simp
    ring
  have h1 : Tendsto (fun t : ℝ ↦
      (1 / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * Real.exp (-2 * t)) +
        Real.sqrt ((1 / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * Real.exp (-2 * t)) ^ 2 -
          Real.exp (-2 * t))) atTop
      (𝓝 ((1 / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * 0) +
        Real.sqrt ((1 / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * 0) ^ 2 - 0))) := by
    have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    refine (tendsto_const_nhds.add (tendsto_const_nhds.mul hexp2)).add ?_
    refine Continuous.tendsto Real.continuous_sqrt _ |>.comp ?_
    exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul hexp2)).pow 2).sub hexp2
  have hlim_val :
      (1 / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * 0) +
        Real.sqrt ((1 / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * 0) ^ 2 - 0) =
      x.im⁻¹ := by
    simp only [mul_zero, add_zero, sub_zero, Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * x.im))]
    field_simp
    ring
  rw [hlim_val] at h1
  have hlog := (Real.continuousAt_log (inv_ne_zero him.ne')).tendsto.comp h1
  rw [Real.log_inv] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (Real.log (2 * x.im)))] with t ht
  have htlog : Real.log (2 * x.im) < t := lt_of_le_of_lt (le_max_right _ _) ht
  have h2im : 2 * x.im < Real.exp t := by
    calc 2 * x.im = Real.exp (Real.log (2 * x.im)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp t := Real.exp_lt_exp.mpr htlog
  have hC_gt_one : 1 < Real.cosh (dist x (geodesicLine 1 t)) := by
    rw [hcosh]
    have hpos2 : 0 ≤ (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * Real.exp (-t) := by positivity
    have hgt1 : 1 < Real.exp t / (2 * x.im) := (one_lt_div (by positivity)).mpr h2im
    linarith
  have hd_pos : 0 < dist x (geodesicLine 1 t) := by
    by_contra hle
    push Not at hle
    have hd0 : dist x (geodesicLine 1 t) = 0 := le_antisymm hle dist_nonneg
    rw [hd0, Real.cosh_zero] at hC_gt_one
    exact lt_irrefl 1 hC_gt_one
  set A := 1 / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * Real.exp (-2 * t)
  have hC_eq : Real.cosh (dist x (geodesicLine 1 t)) = Real.exp t * A := by
    rw [hcosh]
    have hexp2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    have hexp1 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [A]
    calc Real.exp t / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * Real.exp (-t)
        = Real.exp t * (1 / (2 * x.im)) +
            (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * (Real.exp t * Real.exp (-t)) * Real.exp (-t) := by
          rw [hexp1]; ring
      _ = Real.exp t *
            (1 / (2 * x.im) + (x.re ^ 2 + x.im ^ 2) / (2 * x.im) * Real.exp (-2 * t)) := by
          rw [hexp2]; ring
  have hA_gt : Real.exp (-t) < A := by
    have : Real.exp t * Real.exp (-t) < Real.exp t * A := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hC_eq]
      exact hC_gt_one
    exact lt_of_mul_lt_mul_left this (Real.exp_pos t).le
  have hsinh :
      Real.sinh (dist x (geodesicLine 1 t)) =
        Real.exp t * Real.sqrt (A ^ 2 - Real.exp (-2 * t)) := by
    have hsq : Real.sinh (dist x (geodesicLine 1 t)) ^ 2 =
        (Real.exp t * Real.sqrt (A ^ 2 - Real.exp (-2 * t))) ^ 2 := by
      have hsub : 0 ≤ A ^ 2 - Real.exp (-2 * t) := by
        have hexp2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
          rw [sq, ← Real.exp_add]; ring_nf
        rw [hexp2]
        nlinarith [Real.exp_pos (-t)]
      rw [Real.sinh_sq, hC_eq, mul_pow, mul_pow, Real.sq_sqrt hsub]
      have hexp2 : Real.exp t ^ 2 * Real.exp (-2 * t) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
      ring_nf at hexp2 ⊢
      linarith
    have hs1 : 0 ≤ Real.sinh (dist x (geodesicLine 1 t)) :=
      Real.sinh_nonneg_iff.mpr hd_pos.le
    have hs2 : 0 ≤ Real.exp t * Real.sqrt (A ^ 2 - Real.exp (-2 * t)) := by positivity
    nlinarith
  have hexp_d : Real.exp (dist x (geodesicLine 1 t)) =
      Real.exp t * (A + Real.sqrt (A ^ 2 - Real.exp (-2 * t))) := by
    rw [← Real.sinh_add_cosh, hsinh, hC_eq]
    ring
  have hpos_rhs : 0 < A + Real.sqrt (A ^ 2 - Real.exp (-2 * t)) := by
    have : 0 < A := lt_trans (Real.exp_pos (-t)) hA_gt
    positivity
  rw [Function.comp_apply]
  have hlog_eq : Real.log (A + Real.sqrt (A ^ 2 - Real.exp (-2 * t))) =
      dist x (geodesicLine 1 t) - t := by
    have h1 := congrArg Real.log hexp_d
    rw [Real.log_exp, Real.log_mul (Real.exp_pos t).ne' hpos_rhs.ne', Real.log_exp] at h1
    linarith
  exact hlog_eq

private lemma tendsto_busemann_of_smul_infty_eq_infty {g : PSL(2, ℝ)}
    (hg : g • (∞ : OnePoint ℝ) = ∞) (x y : ℍ) :
    Tendsto (fun t : ℝ ↦ dist x (geodesicLine g t) - dist y (geodesicLine g t)) atTop
      (𝓝 (Real.log y.im - Real.log x.im)) := by
  obtain ⟨a, s, rfl⟩ := exists_eq_upperRightHom_mul_dilation hg
  have hgeod (t : ℝ) : geodesicLine (upperRightHom a * ↑(dilation s)) t =
      a +ᵥ geodesicLine 1 (s + t) := by
    rw [← smul_geodesicLine, upperRightHom_smul, ← one_mul (↑(dilation s) : PSL(2, ℝ)),
      geodesicLine_mul_dilation]
  have hshift : Tendsto (fun t : ℝ ↦ s + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop s tendsto_id
  have h1 : Tendsto (fun t : ℝ ↦ dist ((-a) +ᵥ x) (geodesicLine 1 (s + t)) - (s + t)) atTop
      (𝓝 (-Real.log ((-a) +ᵥ x).im)) :=
    (dist_geodesicLine_one_sub_tendsto ((-a) +ᵥ x)).comp hshift
  have h2 : Tendsto (fun t : ℝ ↦ dist ((-a) +ᵥ y) (geodesicLine 1 (s + t)) - (s + t)) atTop
      (𝓝 (-Real.log ((-a) +ᵥ y).im)) :=
    (dist_geodesicLine_one_sub_tendsto ((-a) +ᵥ y)).comp hshift
  have hsub := h1.sub h2
  simp only [UpperHalfPlane.vadd_im] at hsub
  have hlim : -Real.log x.im - -Real.log y.im = Real.log y.im - Real.log x.im := by ring
  rw [hlim] at hsub
  refine hsub.congr fun t ↦ ?_
  rw [hgeod]
  have hvadd_dist (z w : ℍ) : dist ((-a) +ᵥ z) w = dist z (a +ᵥ w) := by
    have h := (isometry_smul ℍ (upperRightHom a)).dist_eq ((-a) +ᵥ z) w
    simpa [upperRightHom_smul, vadd_vadd] using h.symm
  rw [hvadd_dist x, hvadd_dist y]
  ring

/-- The Busemann cocycle $B_\xi(x, y) := \lim_{t \to +\infty} (d(x, \sigma(t)) - d(y, \sigma(t)))$
based at $\xi \in \partial\mathbb{H}^2$, where $\sigma$ is a geodesic ray converging to $\xi$. -/
@[expose] def busemann (ξ : OnePoint ℝ) (x y : ℍ) : ℝ :=
  limUnder atTop fun t : ℝ ↦
    dist x (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t) -
      dist y (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t)

/-- Definitional unfolding of `busemann`. -/
theorem busemann_def (ξ : OnePoint ℝ) (x y : ℍ) :
    busemann ξ x y = limUnder atTop fun t : ℝ ↦
      dist x (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t) -
        dist y (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t) := rfl

/-- Explicit formula for the Busemann cocycle based at $\infty$:
$B_\infty(x, y) = \log(\mathrm{Im} y) - \log(\mathrm{Im} x)$. -/
theorem busemann_infty (x y : ℍ) :
    busemann (∞ : OnePoint ℝ) x y = Real.log y.im - Real.log x.im := by
  rw [busemann_def]
  exact (tendsto_busemann_of_smul_infty_eq_infty
    (forwardEndpoint_unitTangentOf UpperHalfPlane.I (∞ : OnePoint ℝ)) x y).limUnder_eq

/-- For any geodesic ray $\sigma(t) = \mathrm{geodesicLine}\;g\;t$ with $g \bullet \infty = \xi$,
$d(x, \sigma(t)) - d(y, \sigma(t)) \to B_\xi(x, y)$ as $t \to +\infty$. -/
theorem tendsto_sub_dist_geodesicLine_busemann {g : PSL(2, ℝ)} {ξ : OnePoint ℝ}
    (hg : g • (∞ : OnePoint ℝ) = ξ) (x y : ℍ) :
    Tendsto (fun t : ℝ ↦ dist x (geodesicLine g t) - dist y (geodesicLine g t)) atTop
      (𝓝 (busemann ξ x y)) := by
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ
  have h1 : (h⁻¹ * g) • (∞ : OnePoint ℝ) = ∞ := by rw [mul_smul, hg, inv_smul_eq_iff, hh]
  have h2 : (h⁻¹ * unitTangentOf UpperHalfPlane.I ξ) • (∞ : OnePoint ℝ) = ∞ := by
    rw [mul_smul, ← forwardEndpoint_def, forwardEndpoint_unitTangentOf, inv_smul_eq_iff, hh]
  have ht1 := tendsto_busemann_of_smul_infty_eq_infty h1 (h⁻¹ • x) (h⁻¹ • y)
  have ht2 := tendsto_busemann_of_smul_infty_eq_infty h2 (h⁻¹ • x) (h⁻¹ • y)
  have hconv1 : (fun t : ℝ ↦ dist (h⁻¹ • x) (geodesicLine (h⁻¹ * g) t) -
      dist (h⁻¹ • y) (geodesicLine (h⁻¹ * g) t)) =
      fun t : ℝ ↦ dist x (geodesicLine g t) - dist y (geodesicLine g t) := by
    funext t
    simp_rw [← smul_geodesicLine, (isometry_smul ℍ h⁻¹).dist_eq]
  have hconv2 :
      (fun t : ℝ ↦ dist (h⁻¹ • x) (geodesicLine (h⁻¹ * unitTangentOf UpperHalfPlane.I ξ) t) -
        dist (h⁻¹ • y) (geodesicLine (h⁻¹ * unitTangentOf UpperHalfPlane.I ξ) t)) =
      fun t : ℝ ↦ dist x (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t) -
        dist y (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t) := by
    funext t
    simp_rw [← smul_geodesicLine, (isometry_smul ℍ h⁻¹).dist_eq]
  rw [hconv1] at ht1
  rw [hconv2] at ht2
  rw [busemann_def, ht2.limUnder_eq]
  exact ht1

/-- $\mathrm{PSL}(2, \mathbb{R})$-invariance of the Busemann cocycle:
$B_{g \bullet \xi}(g \bullet x, g \bullet y) = B_\xi(x, y)$. -/
theorem busemann_smul (g : PSL(2, ℝ)) (ξ : OnePoint ℝ) (x y : ℍ) :
    busemann (g • ξ) (g • x) (g • y) = busemann ξ x y := by
  have h1 := tendsto_sub_dist_geodesicLine_busemann
    (g := g * unitTangentOf UpperHalfPlane.I ξ) (ξ := g • ξ)
    (by rw [mul_smul, ← forwardEndpoint_def, forwardEndpoint_unitTangentOf]) (g • x) (g • y)
  have h2 := tendsto_sub_dist_geodesicLine_busemann
    (g := unitTangentOf UpperHalfPlane.I ξ) (ξ := ξ)
    (forwardEndpoint_unitTangentOf UpperHalfPlane.I ξ) x y
  have heq :
      (fun t : ℝ ↦ dist (g • x) (geodesicLine (g * unitTangentOf UpperHalfPlane.I ξ) t) -
        dist (g • y) (geodesicLine (g * unitTangentOf UpperHalfPlane.I ξ) t)) =
      fun t : ℝ ↦ dist x (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t) -
        dist y (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t) := by
    funext t
    simp_rw [← smul_geodesicLine, (isometry_smul ℍ g).dist_eq]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- The cocycle identity $B_\xi(x, z) = B_\xi(x, y) + B_\xi(y, z)$. -/
theorem busemann_add (ξ : OnePoint ℝ) (x y z : ℍ) :
    busemann ξ x z = busemann ξ x y + busemann ξ y z := by
  have hx := tendsto_sub_dist_geodesicLine_busemann
    (forwardEndpoint_unitTangentOf UpperHalfPlane.I ξ) x y
  have hy := tendsto_sub_dist_geodesicLine_busemann
    (forwardEndpoint_unitTangentOf UpperHalfPlane.I ξ) y z
  have hz := tendsto_sub_dist_geodesicLine_busemann
    (forwardEndpoint_unitTangentOf UpperHalfPlane.I ξ) x z
  have hsum :
      Tendsto (fun t : ℝ ↦ dist x (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t) -
        dist z (geodesicLine (unitTangentOf UpperHalfPlane.I ξ) t)) atTop
        (𝓝 (busemann ξ x y + busemann ξ y z)) :=
    (hx.add hy).congr fun t ↦ by ring
  exact tendsto_nhds_unique hz hsum

@[simp]
theorem busemann_self (ξ : OnePoint ℝ) (x : ℍ) : busemann ξ x x = 0 := by
  have h := busemann_add ξ x x x
  linarith

theorem busemann_swap (ξ : OnePoint ℝ) (x y : ℍ) : busemann ξ y x = -busemann ξ x y := by
  have h := busemann_add ξ x y x
  rw [busemann_self] at h
  linarith

/-- Triangle-inequality bound $|B_\xi(x, y)| \le d(x, y)$. -/
theorem abs_busemann_le_dist (ξ : OnePoint ℝ) (x y : ℍ) : |busemann ξ x y| ≤ dist x y := by
  have hlim := tendsto_sub_dist_geodesicLine_busemann
    (forwardEndpoint_unitTangentOf UpperHalfPlane.I ξ) x y
  refine le_of_tendsto' (Continuous.tendsto continuous_abs _ |>.comp hlim) fun t ↦ ?_
  exact abs_dist_sub_le x y _

/-- Evaluation of the Busemann cocycle along a geodesic ending at $\tilde v(+\infty)$:
$B_{\tilde v(+\infty)}(\tilde v(s), \tilde v(t)) = t - s$. -/
theorem busemann_geodesicLine (v : PSL(2, ℝ)) (s t : ℝ) :
    busemann (forwardEndpoint v) (geodesicLine v s) (geodesicLine v t) = t - s := by
  have h1 : geodesicLine v s = v • geodesicLine 1 s := by rw [smul_geodesicLine, mul_one]
  have h2 : geodesicLine v t = v • geodesicLine 1 t := by rw [smul_geodesicLine, mul_one]
  rw [forwardEndpoint_def, h1, h2, busemann_smul, busemann_infty, geodesicLine_one_apply,
    geodesicLine_one_apply, UpperHalfPlane.mk_im, UpperHalfPlane.mk_im,
    Real.log_exp, Real.log_exp]

/-- The horocycle centered at $\xi \in \partial\mathbb{H}^2$ passing through $x_0 \in \mathbb{H}^2$
(Definition 2 of `arXiv:2604.02649`). -/
@[expose] def horocycle (ξ : OnePoint ℝ) (x₀ : ℍ) : Set ℍ :=
  {x : ℍ | busemann ξ x x₀ = 0}

/-- Definitional unfolding of `horocycle`. -/
theorem horocycle_def (ξ : OnePoint ℝ) (x₀ : ℍ) :
    horocycle ξ x₀ = {x : ℍ | busemann ξ x x₀ = 0} := rfl

@[simp, grind =]
theorem mem_horocycle_iff (ξ : OnePoint ℝ) (x₀ x : ℍ) :
    x ∈ horocycle ξ x₀ ↔ busemann ξ x x₀ = 0 := Iff.rfl

/-- The basepoint of $h_s(\tilde v)$ lies on the horocycle centered at $\tilde v(+\infty)$
passing through $\tilde v(0)$. -/
theorem basepoint_horocycleFlow_mem_horocycle (s : ℝ) (v : PSL(2, ℝ)) :
    basepoint (horocycleFlow s v) ∈ horocycle (forwardEndpoint v) (basepoint v) := by
  rw [mem_horocycle_iff, horocycleFlow_def, basepoint_mul, forwardEndpoint_def,
    basepoint_eq_smul_I, basepoint_eq_smul_I, upperRightHom_smul, busemann_smul,
    busemann_infty, UpperHalfPlane.vadd_im, sub_self]

/-! ### 3. Ballmann Metric `d₁`, Quotient Bundle `T¹S`, and Strong-Stable Sets `W^{ss}` -/

/-- The Ballmann distance $d_1(\tilde v, \tilde w) := d(\tilde v(0), \tilde w(0)) +
d(\tilde v(1), \tilde w(1))$ on $T^1\mathbb{H}^2$. -/
@[expose] def distOne (v w : PSL(2, ℝ)) : ℝ :=
  dist (geodesicLine v 0) (geodesicLine w 0) + dist (geodesicLine v 1) (geodesicLine w 1)

/-- Definitional unfolding of `distOne`. -/
theorem distOne_def (v w : PSL(2, ℝ)) :
    distOne v w =
      dist (geodesicLine v 0) (geodesicLine w 0) + dist (geodesicLine v 1) (geodesicLine w 1) :=
  rfl

theorem distOne_nonneg (v w : PSL(2, ℝ)) : 0 ≤ distOne v w :=
  add_nonneg dist_nonneg dist_nonneg

@[simp]
theorem distOne_self (v : PSL(2, ℝ)) : distOne v v = 0 := by
  simp [distOne_def]

theorem distOne_comm (v w : PSL(2, ℝ)) : distOne v w = distOne w v := by
  simp [distOne_def, dist_comm]

theorem distOne_triangle (u v w : PSL(2, ℝ)) :
    distOne u w ≤ distOne u v + distOne v w := by
  simp only [distOne_def]
  linarith [dist_triangle (geodesicLine u 0) (geodesicLine v 0) (geodesicLine w 0),
    dist_triangle (geodesicLine u 1) (geodesicLine v 1) (geodesicLine w 1)]

/-- Left $\mathrm{PSL}(2, \mathbb{R})$-invariance of $d_1$. -/
@[simp]
theorem distOne_mul_left (g v w : PSL(2, ℝ)) : distOne (g * v) (g * w) = distOne v w := by
  simp only [distOne_def, ← smul_geodesicLine, (isometry_smul ℍ g).dist_eq]

/-- $d_1$-distance along a geodesic flow line: $d_1(g_s \tilde v, g_t \tilde v) = 2 |s - t|$. -/
theorem distOne_geodesicFlow (s t : ℝ) (v : PSL(2, ℝ)) :
    distOne (geodesicFlow s v) (geodesicFlow t v) = 2 * |s - t| := by
  simp only [distOne_def, geodesicLine_geodesicFlow, TauCeti.UpperHalfPlane.dist_geodesicLine]
  ring_nf

/-- Exponential contraction of horocyclic displacement under the geodesic flow:
$d_1(g_t h_s \tilde u_0, g_t \tilde u_0) \le |s| (e^{-t} + e^{-(t+1)})$. -/
theorem distOne_geodesicFlow_horocycleFlow_tildeU0_le (t s : ℝ) :
    distOne (geodesicFlow t (horocycleFlow s tildeU0)) (geodesicFlow t tildeU0) ≤
      |s| * (Real.exp (-t) + Real.exp (-(t + 1))) := by
  have hpoint (r : ℝ) :
      dist (geodesicLine (geodesicFlow t (horocycleFlow s tildeU0)) r)
        (geodesicLine (geodesicFlow t tildeU0) r) ≤ |s| * Real.exp (-(t + r)) := by
    rw [geodesicLine_geodesicFlow, geodesicLine_geodesicFlow, horocycleFlow_def, tildeU0_def,
      one_mul, ← mul_one (upperRightHom s), ← smul_geodesicLine, upperRightHom_smul,
      geodesicLine_one_apply]
    have h1 := UpperHalfPlane.dist_le_dist_coe_div_sqrt
      (s +ᵥ UpperHalfPlane.mk ⟨0, Real.exp (t + r)⟩ (Real.exp_pos (t + r)))
      (UpperHalfPlane.mk ⟨0, Real.exp (t + r)⟩ (Real.exp_pos (t + r)))
    simp only [UpperHalfPlane.coe_vadd, UpperHalfPlane.vadd_im, UpperHalfPlane.mk_im,
      Real.sqrt_mul_self (Real.exp_pos (t + r)).le] at h1
    rw [Complex.dist_eq, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv,
      ← Real.exp_neg] at h1
    exact h1
  rw [distOne_def]
  have h0 := hpoint 0
  have h1 := hpoint 1
  rw [add_zero] at h0
  linarith

/-- The hyperbolic surface $S = \Gamma \backslash \mathbb{H}^2$ associated to $\Gamma \le
\mathrm{PSL}(2, \mathbb{R})$. -/
abbrev HyperbolicSurface (Γ : Subgroup PSL(2, ℝ)) : Type :=
  MulAction.orbitRel.Quotient Γ ℍ

/-- The unit tangent bundle $T^1 S = \Gamma \backslash T^1\mathbb{H}^2$ of $S = \Gamma \backslash
\mathbb{H}^2$, where $\Gamma$ acts on $T^1\mathbb{H}^2 \simeq \mathrm{PSL}(2, \mathbb{R})$ by left
multiplication. -/
abbrev UnitTangentSurface (Γ : Subgroup PSL(2, ℝ)) : Type :=
  MulAction.orbitRel.Quotient Γ PSL(2, ℝ)

/-- Canonical covering projection $\pi : T^1\mathbb{H}^2 \to T^1 S$. -/
@[expose] def surfProj (Γ : Subgroup PSL(2, ℝ)) (v : PSL(2, ℝ)) : UnitTangentSurface Γ :=
  Quotient.mk (MulAction.orbitRel Γ PSL(2, ℝ)) v

/-- Definitional unfolding of `surfProj`. -/
theorem surfProj_def (Γ : Subgroup PSL(2, ℝ)) (v : PSL(2, ℝ)) :
    surfProj Γ v = Quotient.mk (MulAction.orbitRel Γ PSL(2, ℝ)) v := rfl

@[simp]
theorem surfProj_smul (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) (v : PSL(2, ℝ)) :
    surfProj Γ ((γ : PSL(2, ℝ)) * v) = surfProj Γ v :=
  Quotient.sound ⟨γ, rfl⟩

/-- The geodesic flow $(g_t)_{t \in \mathbb{R}}$ descended to $T^1 S$. -/
@[expose] def surfGeodesicFlow (Γ : Subgroup PSL(2, ℝ)) (t : ℝ) :
    UnitTangentSurface Γ → UnitTangentSurface Γ :=
  Quotient.map' (geodesicFlow t) fun _ _ ⟨γ, hγ⟩ ↦
    ⟨γ, by change (γ : PSL(2, ℝ)) * geodesicFlow t _ = geodesicFlow t _
           have hγ' : (γ : PSL(2, ℝ)) * _ = _ := hγ
           rw [mul_geodesicFlow, hγ']⟩

@[simp]
theorem surfGeodesicFlow_surfProj (Γ : Subgroup PSL(2, ℝ)) (t : ℝ) (v : PSL(2, ℝ)) :
    surfGeodesicFlow Γ t (surfProj Γ v) = surfProj Γ (geodesicFlow t v) := rfl

@[simp]
theorem surfGeodesicFlow_zero (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    surfGeodesicFlow Γ 0 u = u := by
  induction u using Quotient.inductionOn with | h v =>
  change surfGeodesicFlow Γ 0 (surfProj Γ v) = surfProj Γ v
  rw [surfGeodesicFlow_surfProj, geodesicFlow_zero]

theorem surfGeodesicFlow_add (Γ : Subgroup PSL(2, ℝ)) (s t : ℝ) (u : UnitTangentSurface Γ) :
    surfGeodesicFlow Γ (s + t) u = surfGeodesicFlow Γ s (surfGeodesicFlow Γ t u) := by
  induction u using Quotient.inductionOn with | h v =>
  change surfGeodesicFlow Γ (s + t) (surfProj Γ v) =
    surfGeodesicFlow Γ s (surfGeodesicFlow Γ t (surfProj Γ v))
  simp only [surfGeodesicFlow_surfProj, geodesicFlow_add]

/-- The horocyclic flow $(h_s)_{s \in \mathbb{R}}$ descended to $T^1 S$. -/
@[expose] def surfHorocycleFlow (Γ : Subgroup PSL(2, ℝ)) (s : ℝ) :
    UnitTangentSurface Γ → UnitTangentSurface Γ :=
  Quotient.map' (horocycleFlow s) fun _ _ ⟨γ, hγ⟩ ↦
    ⟨γ, by change (γ : PSL(2, ℝ)) * horocycleFlow s _ = horocycleFlow s _
           have hγ' : (γ : PSL(2, ℝ)) * _ = _ := hγ
           rw [mul_horocycleFlow, hγ']⟩

@[simp]
theorem surfHorocycleFlow_surfProj (Γ : Subgroup PSL(2, ℝ)) (s : ℝ) (v : PSL(2, ℝ)) :
    surfHorocycleFlow Γ s (surfProj Γ v) = surfProj Γ (horocycleFlow s v) := rfl

/-- The horocyclic orbit $h_{\mathbb{R}}(u) \subset T^1 S$ of $u \in T^1 S$. -/
@[expose] def horocycleOrbit (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    Set (UnitTangentSurface Γ) :=
  Set.range fun s : ℝ ↦ surfHorocycleFlow Γ s u

/-- Definitional unfolding of `horocycleOrbit`. -/
theorem horocycleOrbit_def (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    horocycleOrbit Γ u = Set.range fun s : ℝ ↦ surfHorocycleFlow Γ s u := rfl

theorem mem_horocycleOrbit_self (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    u ∈ horocycleOrbit Γ u := by
  refine ⟨0, ?_⟩
  induction u using Quotient.inductionOn with | h v =>
  change surfHorocycleFlow Γ 0 (surfProj Γ v) = surfProj Γ v
  rw [surfHorocycleFlow_surfProj, horocycleFlow_zero]

private lemma bddBelow_range_distOne_smul (Γ : Subgroup PSL(2, ℝ)) (v w : PSL(2, ℝ)) :
    BddBelow (Set.range fun γ : Γ ↦ distOne v ((γ : PSL(2, ℝ)) * w)) :=
  ⟨0, by rintro _ ⟨γ, rfl⟩; exact distOne_nonneg _ _⟩

/-- Invariance of the infimal `distOne` over $\Gamma$-cosets under left $\Gamma$-multiplication. -/
theorem iInf_distOne_smul_congr (Γ : Subgroup PSL(2, ℝ)) {v₁ v₂ w₁ w₂ : PSL(2, ℝ)}
    (hv : MulAction.orbitRel Γ PSL(2, ℝ) v₁ v₂)
    (hw : MulAction.orbitRel Γ PSL(2, ℝ) w₁ w₂) :
    (⨅ γ : Γ, distOne v₁ ((γ : PSL(2, ℝ)) * w₁)) =
      (⨅ γ : Γ, distOne v₂ ((γ : PSL(2, ℝ)) * w₂)) := by
  obtain ⟨γ₁, hγ₁⟩ := hv
  obtain ⟨γ₂, hγ₂⟩ := hw
  have hγ₁' : (γ₁ : PSL(2, ℝ)) * v₂ = v₁ := hγ₁
  have hγ₂' : (γ₂ : PSL(2, ℝ)) * w₂ = w₁ := hγ₂
  rw [← hγ₁', ← hγ₂']
  have hterm (γ : Γ) :
      distOne ((γ₁ : PSL(2, ℝ)) * v₂) ((γ : PSL(2, ℝ)) * ((γ₂ : PSL(2, ℝ)) * w₂)) =
        distOne v₂ (((γ₁⁻¹ * γ * γ₂ : Γ) : PSL(2, ℝ)) * w₂) := by
    have hmul : (γ : PSL(2, ℝ)) * ((γ₂ : PSL(2, ℝ)) * w₂) =
        (γ₁ : PSL(2, ℝ)) * (((γ₁⁻¹ * γ * γ₂ : Γ) : PSL(2, ℝ)) * w₂) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [hmul, distOne_mul_left]
  simp_rw [hterm]
  exact ((Equiv.mulLeft γ₁⁻¹).trans (Equiv.mulRight γ₂)).iInf_comp
    (g := fun γ : Γ ↦ distOne v₂ ((γ : PSL(2, ℝ)) * w₂))

/-- The quotient distance $d_1(u, v) := \inf_{\gamma \in \Gamma} d_1(\tilde u, \gamma \tilde v)$
on $T^1 S$. -/
@[expose] def surfDistOne (Γ : Subgroup PSL(2, ℝ)) :
    UnitTangentSurface Γ → UnitTangentSurface Γ → ℝ :=
  Quotient.lift₂ (fun v w ↦ ⨅ γ : Γ, distOne v ((γ : PSL(2, ℝ)) * w))
    fun _ _ _ _ hv hw ↦ iInf_distOne_smul_congr Γ hv hw

@[simp]
theorem surfDistOne_surfProj (Γ : Subgroup PSL(2, ℝ)) (v w : PSL(2, ℝ)) :
    surfDistOne Γ (surfProj Γ v) (surfProj Γ w) =
      ⨅ γ : Γ, distOne v ((γ : PSL(2, ℝ)) * w) := rfl

theorem surfDistOne_nonneg (Γ : Subgroup PSL(2, ℝ)) (u v : UnitTangentSurface Γ) :
    0 ≤ surfDistOne Γ u v := by
  induction u using Quotient.inductionOn with | h u' =>
  induction v using Quotient.inductionOn with | h v' =>
  change 0 ≤ surfDistOne Γ (surfProj Γ u') (surfProj Γ v')
  rw [surfDistOne_surfProj]
  exact Real.iInf_nonneg fun _ ↦ distOne_nonneg _ _

@[simp]
theorem surfDistOne_self (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    surfDistOne Γ u u = 0 := by
  refine le_antisymm ?_ (surfDistOne_nonneg Γ u u)
  induction u using Quotient.inductionOn with | h u' =>
  change surfDistOne Γ (surfProj Γ u') (surfProj Γ u') ≤ 0
  rw [surfDistOne_surfProj]
  refine (ciInf_le (bddBelow_range_distOne_smul Γ u' u') 1).trans_eq ?_
  simp

theorem surfDistOne_le_distOne_of_mem (Γ : Subgroup PSL(2, ℝ)) {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ)
    (v w : PSL(2, ℝ)) :
    surfDistOne Γ (surfProj Γ v) (surfProj Γ w) ≤ distOne v (γ * w) := by
  rw [surfDistOne_surfProj]
  exact ciInf_le (bddBelow_range_distOne_smul Γ v w) ⟨γ, hγ⟩

theorem surfDistOne_le_distOne (Γ : Subgroup PSL(2, ℝ)) (v w : PSL(2, ℝ)) :
    surfDistOne Γ (surfProj Γ v) (surfProj Γ w) ≤ distOne v w := by
  simpa using surfDistOne_le_distOne_of_mem Γ Γ.one_mem v w

theorem surfDistOne_comm (Γ : Subgroup PSL(2, ℝ)) (u v : UnitTangentSurface Γ) :
    surfDistOne Γ u v = surfDistOne Γ v u := by
  induction u using Quotient.inductionOn with | h u' =>
  induction v using Quotient.inductionOn with | h v' =>
  change surfDistOne Γ (surfProj Γ u') (surfProj Γ v') =
    surfDistOne Γ (surfProj Γ v') (surfProj Γ u')
  simp only [surfDistOne_surfProj]
  have hterm (γ : Γ) :
      distOne u' ((γ : PSL(2, ℝ)) * v') = distOne v' (((γ⁻¹ : Γ) : PSL(2, ℝ)) * u') := by
    rw [distOne_comm, ← distOne_mul_left (γ : PSL(2, ℝ))⁻¹]
    congr 1
    simp
  simp_rw [hterm]
  exact (Equiv.inv Γ).iInf_comp (g := fun γ : Γ ↦ distOne v' ((γ : PSL(2, ℝ)) * u'))

theorem surfDistOne_triangle (Γ : Subgroup PSL(2, ℝ)) (u v w : UnitTangentSurface Γ) :
    surfDistOne Γ u w ≤ surfDistOne Γ u v + surfDistOne Γ v w := by
  induction u using Quotient.inductionOn with | h u' =>
  induction v using Quotient.inductionOn with | h v' =>
  induction w using Quotient.inductionOn with | h w' =>
  change surfDistOne Γ (surfProj Γ u') (surfProj Γ w') ≤
    surfDistOne Γ (surfProj Γ u') (surfProj Γ v') + surfDistOne Γ (surfProj Γ v') (surfProj Γ w')
  simp only [surfDistOne_surfProj]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ₁, h1⟩ := exists_lt_of_ciInf_lt
    (f := fun γ : Γ ↦ distOne u' ((γ : PSL(2, ℝ)) * v'))
    (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨γ₂, h2⟩ := exists_lt_of_ciInf_lt
    (f := fun γ : Γ ↦ distOne v' ((γ : PSL(2, ℝ)) * w'))
    (lt_add_of_pos_right _ (half_pos hε))
  have hle := ciInf_le (bddBelow_range_distOne_smul Γ u' w') (γ₁ * γ₂)
  have htri : distOne u' (((γ₁ * γ₂ : Γ) : PSL(2, ℝ)) * w') ≤
      distOne u' ((γ₁ : PSL(2, ℝ)) * v') + distOne v' ((γ₂ : PSL(2, ℝ)) * w') := by
    have hmul : ((γ₁ * γ₂ : Γ) : PSL(2, ℝ)) * w' =
        (γ₁ : PSL(2, ℝ)) * ((γ₂ : PSL(2, ℝ)) * w') := by
      simp [Subgroup.coe_mul, mul_assoc]
    rw [hmul, ← distOne_mul_left (γ₁ : PSL(2, ℝ)) v' ((γ₂ : PSL(2, ℝ)) * w')]
    exact distOne_triangle _ _ _
  linarith

/-- The strong-stable set
$W^{ss}(u) := \{v \in T^1 S : \lim_{t \to +\infty} d_1(g_t u, g_t v) = 0\}$
of $u \in T^1 S$ (Definition 3 of `arXiv:2604.02649`). -/
@[expose] def strongStableSet (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    Set (UnitTangentSurface Γ) :=
  {v : UnitTangentSurface Γ |
    Tendsto (fun t : ℝ ↦ surfDistOne Γ (surfGeodesicFlow Γ t u) (surfGeodesicFlow Γ t v))
      atTop (𝓝 0)}

/-- Definitional unfolding of `strongStableSet`. -/
theorem strongStableSet_def (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    strongStableSet Γ u = {v : UnitTangentSurface Γ |
      Tendsto (fun t : ℝ ↦ surfDistOne Γ (surfGeodesicFlow Γ t u) (surfGeodesicFlow Γ t v))
        atTop (𝓝 0)} := rfl

@[simp, grind =]
theorem mem_strongStableSet_iff (Γ : Subgroup PSL(2, ℝ)) (u v : UnitTangentSurface Γ) :
    v ∈ strongStableSet Γ u ↔
      Tendsto (fun t : ℝ ↦ surfDistOne Γ (surfGeodesicFlow Γ t u) (surfGeodesicFlow Γ t v))
        atTop (𝓝 0) := Iff.rfl

/-- The horocyclic orbit of any vector $u \in T^1 S$ is contained in its strong-stable set
$W^{ss}(u)$. -/
theorem horocycleOrbit_subset_strongStableSet (Γ : Subgroup PSL(2, ℝ))
    (u : UnitTangentSurface Γ) :
    horocycleOrbit Γ u ⊆ strongStableSet Γ u := by
  rintro _ ⟨s, rfl⟩
  induction u using Quotient.inductionOn with | h u' =>
  change Tendsto (fun t : ℝ ↦
    surfDistOne Γ (surfGeodesicFlow Γ t (surfProj Γ u'))
      (surfGeodesicFlow Γ t (surfHorocycleFlow Γ s (surfProj Γ u')))) atTop (𝓝 0)
  rw [surfHorocycleFlow_surfProj]
  have hbound (t : ℝ) :
      surfDistOne Γ (surfGeodesicFlow Γ t (surfProj Γ u'))
        (surfGeodesicFlow Γ t (surfProj Γ (horocycleFlow s u'))) ≤
        |s| * (Real.exp (-t) + Real.exp (-(t + 1))) := by
    rw [surfGeodesicFlow_surfProj, surfGeodesicFlow_surfProj, surfDistOne_comm]
    refine (surfDistOne_le_distOne Γ (geodesicFlow t (horocycleFlow s u'))
      (geodesicFlow t u')).trans ?_
    have hmul : geodesicFlow t (horocycleFlow s u') =
        u' * geodesicFlow t (horocycleFlow s tildeU0) := by
      simp [geodesicFlow_def, horocycleFlow_def, tildeU0_def, mul_assoc]
    have hmul' : geodesicFlow t u' = u' * geodesicFlow t tildeU0 := by
      simp [geodesicFlow_def, tildeU0_def]
    rw [hmul, hmul', distOne_mul_left]
    exact distOne_geodesicFlow_horocycleFlow_tildeU0_le t s
  have hlim :
      Tendsto (fun t : ℝ ↦ |s| * (Real.exp (-t) + Real.exp (-(t + 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-(t + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds))
    simpa using tendsto_const_nhds.mul (h1.add h2)
  exact squeeze_zero (fun t ↦ surfDistOne_nonneg Γ _ _) hbound hlim

/-! ### 4. Nested Sequences of Hyperbolic Isometries -/

/-- A sequence $(\gamma_n)_{n \ge 0}$ of hyperbolic isometries in $\mathrm{PSL}(2, \mathbb{R})$ is
a *nested sequence* (Definition 4 of `arXiv:2604.02649`) if:
1. $F = \langle \gamma_n : n \ge 0 \rangle$ is discrete;
2. $(\gamma_n^+)_{n \ge 0}$ is a strictly increasing sequence in $\mathbb{R}^+$;
3. $(\gamma_n^-)_{n \ge 0}$ is a strictly decreasing sequence in $\mathbb{R}^-$;
4. for every $n \ge 0$,
   $(\gamma_n^-, \gamma_n^+) \cap \tilde u_0(\mathbb{R}^+) = \{\tilde u_0(t_n)\}$ with $t_n > 0$;
5. $(\ell(\gamma_n))_{n \ge 0}$ is strictly decreasing and converges to $0$. -/
structure IsNestedSequence (γ : ℕ → PSL(2, ℝ)) where
  /-- Each $\gamma_n$ is hyperbolic. -/
  hyperbolic : ∀ n : ℕ, IsHyperbolic (γ n)
  /-- The subgroup generated by $\{\gamma_n : n \ge 0\}$ is discrete. -/
  discrete_closure : DiscreteTopology (Subgroup.closure (Set.range γ))
  /-- Real coordinates of the attracting fixed points $\gamma_n^+ \in \mathbb{R}^+$. -/
  attractingReal : ℕ → ℝ
  /-- Each $\gamma_n^+$ is strictly positive. -/
  attractingReal_pos : ∀ n : ℕ, 0 < attractingReal n
  /-- $\gamma_n^+$ equals `attractingReal n` in `OnePoint ℝ`. -/
  attractingFixedPoint_eq : ∀ n : ℕ,
    attractingFixedPoint (hyperbolic n) = (attractingReal n : OnePoint ℝ)
  /-- $(\gamma_n^+)_{n \ge 0}$ is strictly increasing. -/
  attractingReal_strictMono : StrictMono attractingReal
  /-- Real coordinates of the repelling fixed points $\gamma_n^- \in \mathbb{R}^-$. -/
  repellingReal : ℕ → ℝ
  /-- Each $\gamma_n^-$ is strictly negative. -/
  repellingReal_neg : ∀ n : ℕ, repellingReal n < 0
  /-- $\gamma_n^-$ equals `repellingReal n` in `OnePoint ℝ`. -/
  repellingFixedPoint_eq : ∀ n : ℕ,
    repellingFixedPoint (hyperbolic n) = (repellingReal n : OnePoint ℝ)
  /-- $(\gamma_n^-)_{n \ge 0}$ is strictly decreasing. -/
  repellingReal_strictAnti : StrictAnti repellingReal
  /-- Positive intersection times $t_n > 0$ of $\tilde u_0(\mathbb{R}^+)$ with
  $(\gamma_n^-, \gamma_n^+)$. -/
  crossingTime : ℕ → ℝ
  /-- Each intersection time $t_n$ is strictly positive. -/
  crossingTime_pos : ∀ n : ℕ, 0 < crossingTime n
  /-- $\tilde u_0(t_n)$ lies on the axis of $\gamma_n$. -/
  crossingTime_mem_axis : ∀ n : ℕ,
    geodesicLine tildeU0 (crossingTime n) ∈
      Set.range (geodesicLine (hyperbolicAxis (hyperbolic n)))
  /-- $(\ell(\gamma_n))_{n \ge 0}$ is strictly decreasing. -/
  translationLength_strictAnti : StrictAnti fun n : ℕ ↦ translationLength (hyperbolic n)
  /-- $\lim_{n \to \infty} \ell(\gamma_n) = 0$. -/
  translationLength_tendsto :
    Tendsto (fun n : ℕ ↦ translationLength (hyperbolic n)) atTop (𝓝 0)

end Papers.arxiv_2604_02649
