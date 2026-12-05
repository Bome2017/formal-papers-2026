module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.AdaptedChart
public import Papers.arxiv_2610_10813.Smoothness

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Adapted Frame, Dual Coframe, Affine Abnormal Coordinate, and Flow Bounds (`arXiv:2610.10813`)

Formalization of Lemma `lem:adapted` (local orthonormal frame straightening `ū ≡ e₁`, dual
coframe `\label{eq:coframe}`, affine abnormal coordinate `\label{eq:alinear}`, uniform `C^3`
bounds for transported coordinate fields, and short-time localization) from Boarotto (*Strong
Legendre regularity and short-time analysis of abnormal curves*, `arXiv:2610.10813`), using
standard Lean axioms.

## Main declarations

* `AdaptedNormalization`, `AdaptedNormalization.hd_pos`, `AdaptedNormalization.Y₀`: packaged
  adapted frame data and accessors.
* `affineCoord`, `affineCoord_self`, `iteratedFDeriv_affineCoord_eq_zero`: affine abnormal
  coordinate `\label{eq:alinear}` and vanishing of second and higher chart derivatives.
* `H_joint`, `exists_bound_iteratedFDeriv_H_joint`: joint coordinate representation of transported
  frame fields and uniform `C^3` bounds on the compact tube.
* `exists_adaptedFrame`: main existence theorem for `AdaptedNormalization`.

## Source correspondence

* `Legendre_paper.tex`: Section 3.2.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Matrix MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

/-! ### 1. Adapted frame structure (`lem:adapted`) and accessors -/

section AdaptedFrameStruct

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
  Matrix.linftyOpTopologicalSpace

/-- Data witnessing Lemma `lem:adapted`: local smooth orthogonal change of frame straightening the
reference abnormal control to `e₁`, dual coframe in chart coordinates, affine abnormal coordinate,
joint `C^∞` transported coordinate fields, and localization radii. -/
structure AdaptedNormalization
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q₀ : M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (q : ℝ → M)
    (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) where
  /-- Control dimension satisfies `2 ≤ d`. -/
  hd : 2 ≤ d
  /-- Positive localization horizon `t₀ ∈ (0, 1]`. -/
  t₀ : ℝ
  ht₀_pos : 0 < t₀
  ht₀_le : t₀ ≤ 1
  /-- Precompact open neighborhood `O₁` with `closure O₁ ⊆ O ⊆ (extChartAt I q₀).source`. -/
  O₁ : Set M
  /-- Open neighborhood `O` containing `closure O₁` and lying in `(extChartAt I q₀).source`. -/
  O : Set M
  hO₁_open : IsOpen O₁
  hO_open : IsOpen O
  hq₀_mem : q₀ ∈ O₁
  hO₁_sub : closure O₁ ⊆ O
  hK₁_compact : IsCompact (closure O₁)
  hO_src : O ⊆ (extChartAt I q₀).source
  /-- Trajectory `q` stays in `O₁` and is injective on `[0, t₀]`. -/
  hq_O₁ : ∀ s ∈ Icc 0 t₀, q s ∈ O₁
  hq_inj : Set.InjOn q (Icc 0 t₀)
  /-- Smooth pointwise orthogonal matrix `R : M → O(d)` on `O`. -/
  R : M → Matrix (Fin d) (Fin d) ℝ
  hR_cd : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O
  hR_orth : ∀ x ∈ O, (R x)ᵀ * R x = 1
  /-- Globally smooth adapted frame `Y` matching `frameChangeField X R` on `O`. -/
  Y : Fin d → (x : M) → TangentSpace I x
  hY_cd : ∀ i, ContMDiff I I.tangent ∞ (T% (Y i))
  hY_eq : ∀ i, ∀ x ∈ O, Y i x = frameChangeField X R i x
  /-- Straightening (i): `q` is controlled by `e₁`, `R (q τ) *ᵥ e₁ = ū(τ)`, equals flow of `Y₀`,
  and `lam` lifts. -/
  hq_ctrl : IsControlledCurve Y q₀ (fun _ ↦ e1Vec d) 0 t₀ q
  hRu : ∀ τ ∈ Icc 0 t₀,
    WithLp.toLp 2 (R (q τ) *ᵥ (e1Vec d).ofLp) = continuousControl X u lam c τ
  hq_flow : ∀ t ∈ Icc 0 t₀, ∀ τ ∈ Icc 0 t₀,
    (t - τ, q τ) ∈ TauCeti.flowDomain (Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) ∧
      TauCeti.flowOf (Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) (t - τ) (q τ) = q t
  hflow_dom : ∀ s ∈ Icc (-2 * t₀) (2 * t₀), ∀ x ∈ closure O₁,
    (s, x) ∈ TauCeti.flowDomain (Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) ∧
      TauCeti.flowOf (Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) s x ∈ O
  hlam_lift : IsAdjointLift Y q (fun _ ↦ e1Vec d) 0 t₀ lam
  hlam_ne : ∀ t ∈ Icc 0 t₀, (lam t).2 ≠ 0
  hlam_perp : ∀ t ∈ Icc 0 t₀, ∀ i : Fin d, (lam t).2 (Y i (q t)) = 0
  hlam_goh : ∀ t ∈ Icc 0 t₀, ∀ i j : Fin d,
    (lam t).2 (VectorField.mlieBracket I (Y i) (Y j) (q t)) = 0
  hlam_leg : ∀ t ∈ Icc 0 t₀, ∀ w : EuclideanSpace ℝ (Fin d),
    ⟪w, e1Vec d⟫_ℝ = 0 → c * ‖w‖ ^ 2 ≤ legendreFormAt Y (lam t) (e1Vec d) w
  /-- Coframe (ii): continuous chart covectors dual to `(Y j)(q t)` on `[0, t₀]`. -/
  coframeChart : ℝ → Fin d → StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  hcoframe_cont : ∀ k, ContinuousOn (fun t ↦ coframeChart t k) (Icc 0 t₀)
  hcoframe_dual : ∀ t ∈ Icc 0 t₀, ∀ k j : Fin d,
    coframeChart t k (chartFieldCoord I q₀ (Y j) (adaptedBaseChart I q₀ (q t))) =
      if k = j then 1 else 0
  /-- Uniform operator-norm bound on `coframeChart t k` over `t ∈ [0, t₀]`. -/
  C_eta : ℝ
  hC_eta_pos : 0 < C_eta
  hC_eta_bnd : ∀ t ∈ Icc 0 t₀, ∀ k, ‖coframeChart t k‖ ≤ C_eta
  /-- Affine abnormal coordinate (iii): chart pullback of `lam t` along `q`. -/
  chartCovector : ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  hchartCovector_cont : ContinuousOn chartCovector (Icc 0 t₀)
  hchartCovector_apply : ∀ t ∈ Icc 0 t₀, ∀ V : (x : M) → TangentSpace I x,
    chartCovector t (chartFieldCoord I q₀ V (adaptedBaseChart I q₀ (q t))) = (lam t).2 (V (q t))
  /-- Uniform operator-norm bound on `chartCovector t` over `t ∈ [0, t₀]`. -/
  C_ell : ℝ
  hC_ell_pos : 0 < C_ell
  hC_ell_bnd : ∀ t ∈ Icc 0 t₀, ‖chartCovector t‖ ≤ C_ell
  /-- Uniform `C^3` tube (iv): open product `U_t ×ˢ U_B` supporting smooth `H_joint`. -/
  U_t : Set ℝ
  /-- Open chart neighborhood `U_B` containing `closure (κ '' O₁)`. -/
  U_B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  hUt_open : IsOpen U_t
  hUB_open : IsOpen U_B
  hUt_sub : Icc (-2 * t₀) (2 * t₀) ⊆ U_t
  hUB_sub : closure (adaptedBaseChart I q₀ '' O₁) ⊆ U_B
  hUB_tar : U_B ⊆ (modelChartEquiv E).symm ⁻¹' (extChartAt I q₀).target
  hU_dom : ∀ s ∈ U_t, ∀ z ∈ U_B,
    (s, adaptedBaseChartSymm I q₀ z) ∈
      TauCeti.flowDomain (Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩)
  transported_eq_shift : ∀ i t τ z, t ∈ Icc 0 t₀ → τ ∈ Icc 0 t₀ → z ∈ U_B →
    chartFieldCoord I q₀
        (transportedField (Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) (Y i) t τ) z =
      chartFieldCoord I q₀
        (transportedField (Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) (Y i) 0 (τ - t)) z
  contDiffOn_H_joint : ∀ i, ContDiffOn ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      chartFieldCoord I q₀
        (transportedField (Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) (Y i) 0 p.1) p.2)
    (U_t ×ˢ U_B)
  /-- Localization (v): transport speed bound `L₀` and chart ball radius `δ` with
  `2 L₀ t₀ < δ`. -/
  L₀ : ℝ
  /-- Chart ball radius `δ` around `κ(q s)` inside `κ '' O₁`. -/
  δ : ℝ
  hL₀_pos : 0 < L₀
  hδ_pos : 0 < δ
  ht₀_loc : 2 * L₀ * t₀ < δ
  hL₀_bnd : ∀ t ∈ Icc 0 t₀, ∀ τ ∈ Icc 0 t₀, ∀ z ∈ adaptedBaseChart I q₀ '' closure O₁,
    ∀ w : EuclideanSpace ℝ (Fin d),
      ‖∑ i : Fin d, w i • chartFieldCoord I q₀
        (transportedField (Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) (Y i) t τ) z‖ ≤
        L₀ * ‖w‖
  hδ_ball : ∀ s ∈ Icc 0 t₀,
    Metric.ball (adaptedBaseChart I q₀ (q s)) δ ⊆ adaptedBaseChart I q₀ '' O₁

end AdaptedFrameStruct

namespace AdaptedNormalization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-- Positivity `0 < d` extracted from `A.hd : 2 ≤ d`. -/
lemma hd_pos (A : AdaptedNormalization X q₀ u q lam c) : 0 < d :=
  Nat.lt_of_lt_of_le Nat.zero_lt_two A.hd

/-- Straightened base vector field `Y₀` in the adapted frame. -/
def Y₀ (A : AdaptedNormalization X q₀ u q lam c) : (x : M) → TangentSpace I x :=
  A.Y ⟨0, A.hd_pos⟩

lemma Y₀_def (A : AdaptedNormalization X q₀ u q lam c) : A.Y₀ = A.Y ⟨0, A.hd_pos⟩ := by rfl

@[simp, grind =]
lemma Y₀_apply (A : AdaptedNormalization X q₀ u q lam c) (x : M) :
    A.Y₀ x = A.Y ⟨0, A.hd_pos⟩ x := by rfl

end AdaptedNormalization

/-! ### 2. Affine abnormal coordinate and uniform `C^3` bounds -/

section AffineAndJointBounds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-- Affine abnormal coordinate `ℓ_t(x) = ⟨chartCovector t, κ(x) - κ(q(t))⟩`. -/
def affineCoord (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) (x : M) : ℝ :=
  A.chartCovector t (adaptedBaseChart I q₀ x - adaptedBaseChart I q₀ (q t))

lemma affineCoord_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) :
    affineCoord A t =
      fun x ↦ A.chartCovector t (adaptedBaseChart I q₀ x - adaptedBaseChart I q₀ (q t)) := by
  rfl

@[simp, grind =]
lemma affineCoord_apply (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) (x : M) :
    affineCoord A t x =
      A.chartCovector t (adaptedBaseChart I q₀ x - adaptedBaseChart I q₀ (q t)) := by rfl

/-- The affine abnormal coordinate vanishes along the reference trajectory `q`. -/
theorem affineCoord_self (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) :
    affineCoord A t (q t) = 0 := by
  rw [affineCoord_apply, sub_self, map_zero]

lemma affineCoord_comp_symm_eq (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (modelChartEquiv E).symm y ∈ (extChartAt I q₀).target) :
    affineCoord A t (adaptedBaseChartSymm I q₀ y) =
      A.chartCovector t (y - adaptedBaseChart I q₀ (q t)) := by
  rw [affineCoord_apply, adaptedBaseChart_apply, adaptedBaseChartSymm_apply,
    (extChartAt I q₀).right_inv hy, ContinuousLinearEquiv.apply_symm_apply]

lemma affineCoord_comp_symm_add_eq (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (modelChartEquiv E).symm (z + adaptedBaseChart I q₀ (q t)) ∈ (extChartAt I q₀).target) :
    affineCoord A t (adaptedBaseChartSymm I q₀ (z + adaptedBaseChart I q₀ (q t))) =
      A.chartCovector t z := by
  rw [affineCoord_comp_symm_eq A t hz, add_sub_cancel_right]

private lemma affineCoord_eventuallyEq_chartCovector (A : AdaptedNormalization X q₀ u q lam c)
    (t : ℝ) {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (modelChartEquiv E).symm (z + adaptedBaseChart I q₀ (q t)) ∈ (extChartAt I q₀).target) :
    (fun w ↦ affineCoord A t (adaptedBaseChartSymm I q₀ (w + adaptedBaseChart I q₀ (q t))))
      =ᶠ[𝓝 z] A.chartCovector t :=
  Eventually.mono (((isOpen_extChartAt_target q₀).preimage
    ((modelChartEquiv E).symm.continuous.comp (continuous_id.add continuous_const))).mem_nhds hz)
    fun _ hw ↦ affineCoord_comp_symm_add_eq A t hw

/-- In centered chart coordinates `z ↦ affineCoord A t (κ⁻¹ (z + κ (q t)))`, the affine
abnormal coordinate is locally linear with derivative `A.chartCovector t`. -/
theorem hasFDerivAt_affineCoord_comp_symm_add (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (modelChartEquiv E).symm (z + adaptedBaseChart I q₀ (q t)) ∈ (extChartAt I q₀).target) :
    HasFDerivAt
      (fun w ↦ affineCoord A t (adaptedBaseChartSymm I q₀ (w + adaptedBaseChart I q₀ (q t))))
      (A.chartCovector t) z :=
  (A.chartCovector t).hasFDerivAt.congr_of_eventuallyEq
    (affineCoord_eventuallyEq_chartCovector A t hz)

/-- All derivatives of order `k ≥ 2` of `z ↦ affineCoord A t (κ⁻¹ (z + κ (q t)))` vanish on the
chart domain. -/
theorem iteratedFDeriv_affineCoord_eq_zero (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (modelChartEquiv E).symm (z + adaptedBaseChart I q₀ (q t)) ∈ (extChartAt I q₀).target)
    {k : ℕ} (hk : 2 ≤ k) :
    iteratedFDeriv ℝ k
      (fun w ↦ affineCoord A t (adaptedBaseChartSymm I q₀ (w + adaptedBaseChart I q₀ (q t)))) z =
      0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [((affineCoord_eventuallyEq_chartCovector A t hz).iteratedFDeriv ℝ (j + 2)).eq_of_nhds]
  exact (A.chartCovector t).iteratedFDeriv_add_two j z

/-- Joint coordinate representation
`(s, z) ↦ chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) 0 s) z` on `U_t ×ˢ U_B`. -/
def H_joint (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    (p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) 0 p.1) p.2

lemma H_joint_def (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) :
    H_joint A i = fun p ↦
      chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) 0 p.1) p.2 := by rfl

@[simp, grind =]
lemma H_joint_apply (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    (p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    H_joint A i p = chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) 0 p.1) p.2 := by rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] in
private lemma continuousOn_adaptedBaseChart' [FiniteDimensional ℝ E] (q₀ : M) :
    ContinuousOn (adaptedBaseChart I q₀) (extChartAt I q₀).source := by
  rw [adaptedBaseChart_def]
  exact (modelChartEquiv E).continuous.comp_continuousOn (continuousOn_extChartAt q₀)

/-- Uniform `C^3` bound for `H_joint` and its derivatives `iteratedFDeriv ℝ k` (`k ≤ 3`) over the
compact tube `Icc (-2 * A.t₀) (2 * A.t₀) ×ˢ (adaptedBaseChart I q₀ '' closure A.O₁)`. -/
theorem exists_bound_iteratedFDeriv_H_joint (A : AdaptedNormalization X q₀ u q lam c) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin d, ∀ k ≤ 3,
      ∀ p ∈ Icc (-2 * A.t₀) (2 * A.t₀) ×ˢ (adaptedBaseChart I q₀ '' closure A.O₁),
        ‖iteratedFDeriv ℝ k (H_joint A i) p‖ ≤ C := by
  have hκ_cont : ContinuousOn (adaptedBaseChart I q₀) (closure A.O₁) := by
    rw [adaptedBaseChart_def]
    exact (modelChartEquiv E).continuous.comp_continuousOn
      ((continuousOn_extChartAt q₀).mono (A.hO₁_sub.trans A.hO_src))
  let K := Icc (-2 * A.t₀) (2 * A.t₀) ×ˢ (adaptedBaseChart I q₀ '' closure A.O₁)
  have hK_compact : IsCompact K :=
    isCompact_Icc.prod (A.hK₁_compact.image_of_continuousOn hκ_cont)
  have hK_sub : K ⊆ A.U_t ×ˢ A.U_B :=
    prod_mono A.hUt_sub (hκ_cont.image_closure.trans A.hUB_sub)
  have hU_open : IsOpen (A.U_t ×ˢ A.U_B) := A.hUt_open.prod A.hUB_open
  have hbound_ik : ∀ i : Fin d, ∀ k ≤ 3, ∃ C_ik : ℝ,
      ∀ p ∈ K, ‖iteratedFDeriv ℝ k (H_joint A i) p‖ ≤ C_ik := fun i k _ ↦ by
    have h_cd : ContDiffOn ℝ ∞ (H_joint A i) (A.U_t ×ˢ A.U_B) := by
      rw [H_joint_def]; exact (A.contDiffOn_H_joint i).congr fun p _ ↦ by
        simp [AdaptedNormalization.Y₀_def]
    have hcont : ContinuousOn (iteratedFDeriv ℝ k (H_joint A i)) (A.U_t ×ˢ A.U_B) :=
      (h_cd.continuousOn_iteratedFDerivWithin (by simp) hU_open.uniqueDiffOn).congr fun p hp ↦
        (iteratedFDerivWithin_of_isOpen k hU_open hp).symm
    exact hK_compact.exists_bound_of_continuousOn (hcont.mono hK_sub)
  choose C_ik hC_ik using hbound_ik
  let C : ℝ := 1 + ∑ i : Fin d, ∑ k : Fin 4, max (C_ik i k.1 (Nat.le_of_lt_succ k.2)) 0
  refine ⟨C, by positivity, fun i k hk p hp ↦ ?_⟩
  let kf : Fin 4 := ⟨k, Nat.lt_succ_of_le hk⟩
  have h1 : ‖iteratedFDeriv ℝ k (H_joint A i) p‖ ≤
      max (C_ik i kf.1 (Nat.le_of_lt_succ kf.2)) 0 :=
    (hC_ik i k hk p hp).trans (le_max_left _ _)
  have h2 : max (C_ik i kf.1 (Nat.le_of_lt_succ kf.2)) 0 ≤
      ∑ k' : Fin 4, max (C_ik i k'.1 (Nat.le_of_lt_succ k'.2)) 0 :=
    Finset.single_le_sum (f := fun k' : Fin 4 ↦ max (C_ik i k'.1 (Nat.le_of_lt_succ k'.2)) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ kf)
  have h3 := Finset.single_le_sum
    (f := fun i' ↦ ∑ k' : Fin 4, max (C_ik i' k'.1 (Nat.le_of_lt_succ k'.2)) 0)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)
  linarith [h1.trans (h2.trans h3)]

end AffineAndJointBounds

/-! ### 3. Construction helpers for `exists_adaptedFrame` -/

section ChartConstruction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma continuousOn_adaptedBaseChart (q₀ : M) :
    ContinuousOn (adaptedBaseChart I q₀) (extChartAt I q₀).source := by
  rw [adaptedBaseChart_def]
  exact (modelChartEquiv E).continuous.comp_continuousOn (continuousOn_extChartAt q₀)

omit [CompleteSpace E] [T2Space M] in
private lemma linearIndependent_chartFieldCoord_iff {d : ℕ}
    (V : Fin d → (x : M) → TangentSpace I x) (q₀ : M) {x : M}
    (hx : x ∈ (extChartAt I q₀).source) :
    LinearIndependent ℝ (fun i ↦ chartFieldCoord I q₀ (V i) (adaptedBaseChart I q₀ x)) ↔
      LinearIndependent ℝ (fun i ↦ V i x) := by
  let Φ := modelChartEquiv E
  let L : TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    Φ.toLinearEquiv.toLinearMap.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I q₀) x).toLinearMap
  let ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) hx
  have hL_inj : Function.Injective L := Φ.injective.comp (by rw [← he]; exact e.injective)
  have hEq : (fun i ↦ chartFieldCoord I q₀ (V i) (adaptedBaseChart I q₀ x)) =
      fun i ↦ L (V i x) := by
    ext i m
    simp only [L, chartFieldCoord_apply, adaptedBaseChart_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [chartField_apply, VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv (V i) hx
      (by rw [I.range_eq_univ]; exact Filter.univ_mem)]
    rfl
  rw [hEq]
  exact ⟨fun h ↦ h.of_comp L, fun h ↦ h.map' L (LinearMap.ker_eq_bot.mpr hL_inj)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma mlieBracket_sum_left {d : ℕ} {V : Fin d → (x : M) → TangentSpace I x}
    {Z : (x : M) → TangentSpace I x} {x : M}
    (hV : ∀ i, ContMDiffAt I I.tangent ∞ (T% (V i)) x) :
    VectorField.mlieBracket I (fun y ↦ ∑ i : Fin d, V i y) Z x =
      ∑ i : Fin d, VectorField.mlieBracket I (V i) Z x := by
  classical
  suffices ∀ s : Finset (Fin d),
      VectorField.mlieBracket I (fun y ↦ ∑ i ∈ s, V i y) Z x =
        ∑ i ∈ s, VectorField.mlieBracket I (V i) Z x from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact congrFun VectorField.mlieBracket_zero_left _
  | insert a s ha ih =>
    have h1 : (fun y ↦ ∑ i ∈ insert a s, V i y) = V a + fun y ↦ ∑ i ∈ s, V i y :=
      funext fun y ↦ Finset.sum_insert ha
    have hsd : MDiffAt (T% (fun y ↦ ∑ i ∈ s, V i y)) x := by
      have : (T% (fun y ↦ ∑ i ∈ s, V i y)) = fun y ↦ ⟨y, ∑ i ∈ s, V i y⟩ := rfl
      exact (ContMDiffAt.sum_section (V := TangentSpace I)
        fun i _ ↦ hV i).mdifferentiableAt (by simp)
    rw [h1, VectorField.mlieBracket_add_left ((hV a).mdifferentiableAt (by simp)) hsd, ih,
      Finset.sum_insert ha]

omit [FiniteDimensional ℝ E] in
private lemma isControlledCurve_flowOf_const {d : ℕ} (hd : 0 < d)
    {Y : Fin d → (x : M) → TangentSpace I x} (hY : ∀ i, ContMDiff I I.tangent ∞ (T% (Y i)))
    {q₀ : M} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hdom : ∀ s ∈ Icc 0 t₀, (s, q₀) ∈ TauCeti.flowDomain (Y ⟨0, hd⟩)) :
    IsControlledCurve Y q₀ (fun _ ↦ e1Vec d) 0 t₀ (fun s ↦ TauCeti.flowOf (Y ⟨0, hd⟩) s q₀) := by
  let Y₀ := Y ⟨0, hd⟩
  have h1 : ContMDiff I I.tangent 1 (T% Y₀) := (hY ⟨0, hd⟩).of_le (by simp)
  have hcont : ContinuousOn (fun s ↦ TauCeti.flowOf Y₀ s q₀) (Icc 0 t₀) :=
    (TauCeti.contMDiffOn_flowOf le_rfl h1).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ hdom s hs
  refine (isControlledCurve_iff Y q₀ (fun _ ↦ e1Vec d) 0 t₀ _).mpr
    ⟨ht₀, memLp_const (e1Vec d), TauCeti.flowOf_zero Y₀ q₀, hcont, fun f hf s hs ↦ ?_⟩
  have hder : ∀ τ ∈ uIcc 0 s, HasDerivAt (fun r ↦ f (TauCeti.flowOf Y₀ r q₀))
      (mvfderiv I f (TauCeti.flowOf Y₀ τ q₀)
        (controlField Y (e1Vec d) (TauCeti.flowOf Y₀ τ q₀))) τ := fun τ hτ ↦ by
    have hτ' : τ ∈ Icc 0 t₀ := by rw [uIcc_of_le hs.1] at hτ; exact ⟨hτ.1, hτ.2.trans hs.2⟩
    simpa only [controlField_single, e1Vec_def, hd, ↓reduceDIte] using
      TauCeti.hasDerivAt_comp_flowOf h1 (hdom τ hτ') ((hf _).mdifferentiableAt (by simp))
  have hg_cont : ContinuousOn
      (fun τ ↦ mvfderiv I f (TauCeti.flowOf Y₀ τ q₀) (Y₀ (TauCeti.flowOf Y₀ τ q₀)))
      (Icc 0 t₀) :=
    (hf.mvfderiv (hY ⟨0, hd⟩) (by simp)).continuous.continuousOn.comp hcont (mapsTo_univ _ _)
  have hint : IntervalIntegrable (fun τ ↦ mvfderiv I f (TauCeti.flowOf Y₀ τ q₀)
      (controlField Y (e1Vec d) (TauCeti.flowOf Y₀ τ q₀))) volume 0 s :=
    (hg_cont.mono (Icc_subset_Icc_right hs.2) |>.congr fun τ _ ↦ by
      rw [e1Vec_def]; split_ifs; rw [controlField_single]).intervalIntegrable_of_Icc hs.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [TauCeti.flowOf_zero] at hftc; linarith

omit [CompleteSpace E] [T2Space M] in
private lemma exists_coframe_chart {d : ℕ}
    {Y : Fin d → (x : M) → TangentSpace I x} (hY : ∀ i, ContMDiff I I.tangent ∞ (T% (Y i)))
    (q₀ : M) {t₀ : ℝ} (_ht₀ : 0 ≤ t₀) {q : ℝ → M} (hq_cont : ContinuousOn q (Icc 0 t₀))
    (hq_src : ∀ t ∈ Icc 0 t₀, q t ∈ (extChartAt I q₀).source)
    (hY_li : ∀ t ∈ Icc 0 t₀, LinearIndependent ℝ (fun i ↦ Y i (q t))) :
    ∃ coframeChart : ℝ → Fin d → StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      (∀ k, ContinuousOn (fun t ↦ coframeChart t k) (Icc 0 t₀)) ∧
      (∀ t ∈ Icc 0 t₀, ∀ k j : Fin d,
        coframeChart t k (chartFieldCoord I q₀ (Y j) (adaptedBaseChart I q₀ (q t))) =
          if k = j then 1 else 0) ∧
      ∃ C_eta : ℝ, 0 < C_eta ∧ ∀ t ∈ Icc 0 t₀, ∀ k, ‖coframeChart t k‖ ≤ C_eta := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let v : ℝ → Fin d → F_κ := fun t j ↦ chartFieldCoord I q₀ (Y j) (adaptedBaseChart I q₀ (q t))
  have hv_cont : ∀ j : Fin d, ContinuousOn (fun t ↦ v t j) (Icc 0 t₀) := fun j ↦
    (contDiffOn_chartFieldCoord (hY j) q₀).continuousOn.comp
      ((continuousOn_adaptedBaseChart q₀).comp hq_cont hq_src) fun t ht ↦ by
        rw [adaptedBaseChart_apply, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
        exact (extChartAt I q₀).map_source (hq_src t ht)
  let G : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ Matrix.gram ℝ (v t)
  have hG_det_ne : ∀ t ∈ Icc 0 t₀, (G t).det ≠ 0 := fun t ht ↦
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
      ((linearIndependent_chartFieldCoord_iff Y q₀ (hq_src t ht)).mpr (hY_li t ht))
  have hG_cont : Continuous ((Icc 0 t₀).domRestrict G) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuousOn_iff_continuous_domRestrict.mp (hv_cont i)).inner
        (continuousOn_iff_continuous_domRestrict.mp (hv_cont j))
  have hG_inv_cont : ContinuousOn (fun t ↦ (G t)⁻¹) (Icc 0 t₀) :=
    (continuousOn_iff_continuous_domRestrict.mpr
      (((hG_cont.matrix_det).inv₀ fun t ↦ hG_det_ne t.1 t.2).smul hG_cont.matrix_adjugate)).congr
      fun t _ ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  let coframeChart : ℝ → Fin d → StrongDual ℝ F_κ := fun t k ↦
    ∑ l : Fin d, ((G t)⁻¹ k l) • InnerProductSpace.toDual ℝ F_κ (v t l)
  have hcoframe_cont : ∀ k : Fin d, ContinuousOn (fun t ↦ coframeChart t k) (Icc 0 t₀) := fun k ↦
    continuousOn_finsetSum Finset.univ fun l _ ↦
      ((continuousOn_apply l _).comp ((continuousOn_apply k _).comp hG_inv_cont
        (mapsTo_univ _ _)) (mapsTo_univ _ _)).smul
        ((InnerProductSpace.toDual ℝ F_κ).continuous.comp_continuousOn (hv_cont l))
  have hcoframe_dual : ∀ t ∈ Icc 0 t₀, ∀ k j : Fin d, coframeChart t k (v t j) =
      if k = j then 1 else 0 := fun t ht k j ↦ by
    simp only [coframeChart, sum_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    have hij := congrFun (congrFun (Matrix.nonsing_inv_mul (G t)
      (isUnit_iff_ne_zero.mpr (hG_det_ne t ht))) k) j
    simpa only [Matrix.mul_apply, G, Matrix.gram_apply, Matrix.one_apply] using hij
  choose B_k hB_k using fun k ↦ isCompact_Icc.exists_bound_of_continuousOn (hcoframe_cont k)
  refine ⟨coframeChart, hcoframe_cont, hcoframe_dual, 1 + ∑ k : Fin d, max (B_k k) 0,
    by positivity, fun t ht k ↦ (hB_k k t ht).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun m _ ↦ le_max_right (B_k m) 0) (Finset.mem_univ k)).trans
        (by linarith)))⟩

omit [CompleteSpace E] [T2Space M] in
private lemma exists_chart_covector (q₀ : M) {t₀ : ℝ} (_ht₀ : 0 ≤ t₀) {q : ℝ → M}
    {lam : ℝ → TauCeti.CotangentBundle I M} (hlam_proj : ∀ t ∈ Icc 0 t₀, (lam t).proj = q t)
    (hlam_cont : ContinuousOn lam (Icc 0 t₀))
    (hq_src : ∀ t ∈ Icc 0 t₀, q t ∈ (extChartAt I q₀).source) :
    ∃ chartCovector : ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      ContinuousOn chartCovector (Icc 0 t₀) ∧
      (∀ t ∈ Icc 0 t₀, ∀ V : (x : M) → TangentSpace I x,
        chartCovector t (chartFieldCoord I q₀ V (adaptedBaseChart I q₀ (q t))) =
          (lam t).2 (V (q t))) ∧
      ∃ C_ell : ℝ, 0 < C_ell ∧ ∀ t ∈ Icc 0 t₀, ‖chartCovector t‖ ≤ C_ell := by
  let Φ := modelChartEquiv E
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e := trivializationAt E (TangentSpace I) q₀
  let precompΦ : (E →L[ℝ] ℝ) →L[ℝ] StrongDual ℝ F_κ :=
    ContinuousLinearMap.compL ℝ F_κ E ℝ |>.flip Φ.symm.toContinuousLinearMap
  let chartCovector : ℝ → StrongDual ℝ F_κ := fun t ↦
    ((lam t).2 ∘L e.symmL ℝ (lam t).proj) ∘L Φ.symm.toContinuousLinearMap
  let z₀ : TauCeti.CotangentBundle I M := TotalSpace.mk' (E →L[ℝ] ℝ) q₀ 0
  have hlam_src : ∀ t ∈ Icc 0 t₀, lam t ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).source := by
    intro t ht
    have hx := hq_src t ht
    rw [extChartAt_source] at hx ⊢
    simpa [FiberBundle.chartedSpace_chartAt, hom_trivializationAt_apply, hlam_proj t ht] using hx
  have hcont : ContinuousOn chartCovector (Icc 0 t₀) :=
    (precompΦ.continuous.comp_continuousOn (continuousOn_snd.comp
      ((continuousOn_extChartAt z₀).comp hlam_cont hlam_src) (mapsTo_univ _ _))).congr
      fun t _ ↦ by
        dsimp only [Function.comp_apply, precompΦ, chartCovector]
        rw [TauCeti.CotangentBundle.extChartAt_apply z₀ (lam t)]; rfl
  have happly : ∀ t ∈ Icc 0 t₀, ∀ V : (x : M) → TangentSpace I x,
      chartCovector t (chartFieldCoord I q₀ V (adaptedBaseChart I q₀ (q t))) =
        (lam t).2 (V (q t)) := fun t ht V ↦ by
    have hmem_src := hq_src t ht
    have hmem_base : q t ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I) q₀]
        using hmem_src
    have hpb := VectorField.mpullbackWithin_extChartAt_symm_apply V hmem_src
    rw [I.range_eq_univ, VectorField.mpullbackWithin_univ, ← chartField_apply] at hpb
    have heq_v : e.symmL ℝ (q t) (chartField I q₀ V (extChartAt I q₀ (q t))) = V (q t) := by
      rw [hpb, ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hmem_base,
        e.symmL_continuousLinearMapAt hmem_base]
    dsimp only [chartCovector, Φ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      chartFieldCoord_apply, adaptedBaseChart_apply, ContinuousLinearEquiv.symm_apply_apply]
    rcases hlam_t : lam t with ⟨p, φ⟩
    have hp : p = q t := by simpa [hlam_t] using hlam_proj t ht
    dsimp only; subst hp; exact congrArg φ heq_v
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨chartCovector, hcont, happly, max B 0 + 1, by positivity, fun t ht ↦
    (hB t ht).trans (by linarith [le_max_left B 0])⟩

end ChartConstruction

section OrthoFrame

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
  Matrix.linftyOpTopologicalSpace

private lemma linearIndependent_replace_zero_coord {d : ℕ} (hd_pos : 0 < d)
    {v : EuclideanSpace ℝ (Fin d)} {i₀ : Fin d} (hi₀ : v i₀ ≠ 0) :
    LinearIndependent ℝ (fun k : Fin d ↦
      if k = ⟨0, hd_pos⟩ then v
      else EuclideanSpace.single (Equiv.swap ⟨0, hd_pos⟩ i₀ k) (1 : ℝ)) := by
  let σ : Fin d ≃ Fin d := Equiv.swap ⟨0, hd_pos⟩ i₀
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦
    if k = ⟨0, hd_pos⟩ then v else EuclideanSpace.single (σ k) (1 : ℝ)
  change LinearIndependent ℝ w
  rw [Fintype.linearIndependent_iff]; intro a ha
  have h0_eq : a ⟨0, hd_pos⟩ = 0 := by
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i₀) ha
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hc
    have hs : ∑ k : Fin d, a k * w k i₀ = a ⟨0, hd_pos⟩ * v i₀ := by
      rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
      · dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      · intro k _ hk
        have hσ : i₀ ≠ σ k := fun h ↦
          hk (σ.injective (by rw [← h]; exact Equiv.swap_apply_left _ _)).symm
        dsimp only [w]
        rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, PiLp.single_apply,
          ite_eq_right_iff.mpr fun h ↦ (hσ h).elim, mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [hs] at hc; exact (mul_eq_zero.mp hc).resolve_right hi₀
  intro k; by_cases hk : k = ⟨0, hd_pos⟩
  · exact hk ▸ h0_eq
  · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z (σ k)) ha
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hc
    have hs : ∑ j : Fin d, a j * w j (σ k) = a k := by
      rw [Finset.sum_eq_single k]
      · dsimp only [w]
        rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, PiLp.single_apply,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one]
      · intro j _ hj; by_cases hj0 : j = ⟨0, hd_pos⟩
        · rw [hj0, h0_eq, zero_mul]
        · dsimp only [w]
          rw [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim, PiLp.single_apply,
            ite_eq_right_iff.mpr fun h ↦ (σ.injective.ne hj.symm h).elim, mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rwa [hs] at hc

private lemma gramSchmidt_matrix_orth {d : ℕ} (w : Fin d → EuclideanSpace ℝ (Fin d))
    (hw_li : LinearIndependent ℝ w) :
    (Matrix.of fun i k : Fin d ↦ InnerProductSpace.gramSchmidtNormed ℝ w k i)ᵀ *
      (Matrix.of fun i k : Fin d ↦ InnerProductSpace.gramSchmidtNormed ℝ w k i) = 1 := by
  have horth := InnerProductSpace.gramSchmidtNormed_orthonormal hw_li
  ext k l
  have hin : ∑ i : Fin d,
      InnerProductSpace.gramSchmidtNormed ℝ w k i *
        InnerProductSpace.gramSchmidtNormed ℝ w l i =
      ⟪InnerProductSpace.gramSchmidtNormed ℝ w k,
        InnerProductSpace.gramSchmidtNormed ℝ w l⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    hin] using orthonormal_iff_ite.mp horth k l

private lemma gramSchmidt_matrix_mulVec_e1 {d : ℕ} (hd_pos : 0 < d)
    (w : Fin d → EuclideanSpace ℝ (Fin d)) (hw0_norm : ‖w ⟨0, hd_pos⟩‖ = 1) :
    (Matrix.of fun i k : Fin d ↦ InnerProductSpace.gramSchmidtNormed ℝ w k i) *ᵥ
        (e1Vec d).ofLp =
      (w ⟨0, hd_pos⟩).ofLp := by
  have hgs0 : InnerProductSpace.gramSchmidtNormed ℝ w ⟨0, hd_pos⟩ = w ⟨0, hd_pos⟩ :=
    InnerProductSpace.gramSchmidtNormed_eq_self_of_inner_eq_zero
      (fun j hj ↦ absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero j.1)) hw0_norm
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, e1Vec_def, hd_pos, ↓reduceDIte,
    PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hgs0]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private lemma contMDiffOn_normalize_on {d : ℕ} {q₀ : M} {O : Set M}
    {u_M : M → EuclideanSpace ℝ (Fin d)}
    (huM_cd : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ u_M O)
    (hO_src : O ⊆ (extChartAt I q₀).source) (huM_ne : ∀ x ∈ O, u_M x ≠ 0) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun x ↦ (‖u_M x‖)⁻¹ • u_M x) O := by
  let U : Set E := (extChartAt I q₀).symm ⁻¹' O ∩ (extChartAt I q₀).target
  have huM_chart : ContDiffOn ℝ ∞ (fun z ↦ u_M ((extChartAt I q₀).symm z)) U :=
    contMDiffOn_iff_contDiffOn.mp (huM_cd.comp
      ((contMDiffOn_extChartAt_symm q₀).mono inter_subset_right) inter_subset_left)
  have hv₁_chart : ContDiffOn ℝ ∞
      (fun z ↦ (‖u_M ((extChartAt I q₀).symm z)‖)⁻¹ • u_M ((extChartAt I q₀).symm z)) U :=
    ((huM_chart.norm ℝ fun _ hz ↦ huM_ne _ hz.1).inv
      fun _ hz ↦ norm_ne_zero_iff.mpr (huM_ne _ hz.1)).smul huM_chart
  exact (hv₁_chart.contMDiffOn.comp
    ((contMDiffOn_extChartAt (I := I) (x := q₀)).mono fun _ hx ↦ by
      rw [← extChartAt_source (I := I) q₀]; exact hO_src hx)
    fun x hx ↦
      ⟨by rwa [mem_preimage, (extChartAt I q₀).left_inv (hO_src hx)],
        (extChartAt I q₀).map_source (hO_src hx)⟩).congr
    fun x hx ↦ by
      dsimp only [Function.comp_apply]
      rw [(extChartAt I q₀).left_inv (hO_src hx)]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private lemma contMDiffOn_gramSchmidt_matrix {d : ℕ} {q₀ : M} {O : Set M}
    {w : Fin d → M → EuclideanSpace ℝ (Fin d)}
    (hw_cd : ∀ k, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (w k) O)
    (hO_src : O ⊆ (extChartAt I q₀).source)
    (hw_li : ∀ x ∈ O, LinearIndependent ℝ (fun k ↦ w k x)) :
    ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞
      (fun x ↦ Matrix.of fun i k ↦
        InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ w j x) k i) O := by
  let U : Set E := (extChartAt I q₀).symm ⁻¹' O ∩ (extChartAt I q₀).target
  have hw_chart : ∀ k : Fin d, ContDiffOn ℝ ∞ (fun z ↦ w k ((extChartAt I q₀).symm z)) U :=
    fun k ↦ contMDiffOn_iff_contDiffOn.mp ((hw_cd k).comp
      ((contMDiffOn_extChartAt_symm q₀).mono inter_subset_right) inter_subset_left)
  have hgs_chart : ∀ k : Fin d, ContDiffOn ℝ ∞
      (fun z ↦ InnerProductSpace.gramSchmidtNormed ℝ
        (fun j ↦ w j ((extChartAt I q₀).symm z)) k) U := fun k ↦
    ContDiffOn.gramSchmidtNormed k (fun i _ ↦ hw_chart i)
      (fun z hz ↦ (hw_li _ hz.1).linearIndepOn _)
  let gs_M : Fin d → M → EuclideanSpace ℝ (Fin d) := fun k x ↦
    InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ w j x) k
  have hgs_cd : ∀ k : Fin d, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (gs_M k) O :=
    fun k ↦
      ((hgs_chart k).contMDiffOn.comp
        ((contMDiffOn_extChartAt (I := I) (x := q₀)).mono fun _ hx ↦ by
          rw [← extChartAt_source (I := I) q₀]; exact hO_src hx)
        fun x hx ↦
          ⟨by rwa [mem_preimage, (extChartAt I q₀).left_inv (hO_src hx)],
            (extChartAt I q₀).map_source (hO_src hx)⟩).congr
        fun x hx ↦ by
          dsimp only [Function.comp_apply, gs_M]
          rw [(extChartAt I q₀).left_inv (hO_src hx)]
  exact contMDiffOn_matrix_of_entries fun i k ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
      (hgs_cd k)

private lemma exists_local_ortho_frame {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
    {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}
    (hX_indep : LinearIndependent ℝ (fun i ↦ X i q₀))
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    (hLeg : SatisfiesStrongLegendre X u lam c) :
    ∃ t_loc ∈ Ioc (0 : ℝ) 1, ∃ O_li : Set M, IsOpen O_li ∧ q₀ ∈ O_li ∧
      O_li ⊆ (extChartAt I q₀).source ∧ (∀ x ∈ O_li, LinearIndependent ℝ (fun i ↦ X i x)) ∧
      (∀ s ∈ Icc 0 t_loc, q s ∈ O_li) ∧ Set.InjOn q (Icc 0 t_loc) ∧
      ∃ R : M → Matrix (Fin d) (Fin d) ℝ,
        ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O_li ∧
        (∀ x ∈ O_li, (R x)ᵀ * R x = 1) ∧
        (∀ s ∈ Icc 0 t_loc,
          R (q s) *ᵥ (e1Vec d).ofLp = (continuousControl X u lam c s).ofLp) := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  let ubar := continuousControl X u lam c
  have hu_sm := contDiffOn_continuousControl hd hX hq hu hlam hgoh hLeg
  have hu0 : ‖ubar 0‖ = 1 := norm_continuousControl hd X u lam c 0
  have hq_ubar : IsControlledCurve X q₀ ubar 0 1 q :=
    hq.congr_ae (continuousControl_ae_eq hd hX hu hlam hgoh hLeg).symm
  obtain ⟨t_loc, ht_loc, O_loc, hO_loc_open, hq₀_Oloc, hOloc_src, hq_Oloc, hq_inj_loc, u_M,
    huM_cd, huM_eq⟩ := exists_smooth_local_ext_control hX hq_ubar hu_sm hu0 hX_indep
  rcases (isControlledCurve_iff X q₀ ubar 0 1 q).mp hq_ubar with ⟨-, -, hq0, hq_cont, -⟩
  let O₀ : Set M := {x ∈ O_loc | u_M x ≠ 0}
  have hO₀_open : IsOpen O₀ := huM_cd.continuousOn.isOpen_inter_preimage hO_loc_open isOpen_ne
  have hq₀_O₀ : q₀ ∈ O₀ := ⟨hq₀_Oloc, fun h0 ↦ by
    have h1 : ‖u_M q₀‖ = 1 := by rw [← hq0, huM_eq 0 ⟨le_rfl, ht_loc.1.le⟩]; exact hu0
    rw [h0, norm_zero] at h1; exact zero_ne_one h1⟩
  let v₁ : M → EuclideanSpace ℝ (Fin d) := fun x ↦ (‖u_M x‖)⁻¹ • u_M x
  have hv₁_norm : ∀ x ∈ O₀, ‖v₁ x‖ = 1 := fun x hx ↦ norm_smul_inv_norm hx.2
  have hv₁_q₀_ne : v₁ q₀ ≠ 0 := fun h ↦ by
    have hn := hv₁_norm q₀ hq₀_O₀; rw [h, norm_zero] at hn; exact zero_ne_one hn
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v₁ q₀ i₀ ≠ 0 := by
    by_contra h_all; push Not at h_all; exact hv₁_q₀_ne (by ext i; exact h_all i)
  let σ : Fin d ≃ Fin d := Equiv.swap ⟨0, hd_pos⟩ i₀
  let w_frame : Fin d → M → EuclideanSpace ℝ (Fin d) := fun k x ↦
    if k = ⟨0, hd_pos⟩ then v₁ x else EuclideanSpace.single (σ k) (1 : ℝ)
  have hw_q₀_li : LinearIndependent ℝ (fun k ↦ w_frame k q₀) :=
    linearIndependent_replace_zero_coord hd_pos hi₀
  have hv₁_cd₀ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ v₁ O₀ :=
    contMDiffOn_normalize_on (huM_cd.mono fun _ hx ↦ hx.1)
      (fun _ hx ↦ hOloc_src hx.1) (fun _ hx ↦ hx.2)
  have hw_cont : ∀ k, ContinuousOn (fun x ↦ w_frame k x) O₀ := fun k ↦ by
    dsimp only [w_frame]; split_ifs; exacts [hv₁_cd₀.continuousOn, continuousOn_const]
  have hX_chart_cont : ∀ i, ContinuousOn
      (fun x ↦ chartFieldCoord I q₀ (X i) (adaptedBaseChart I q₀ x)) (extChartAt I q₀).source :=
    fun i ↦ (contDiffOn_chartFieldCoord (hX i) q₀).continuousOn.comp
      (continuousOn_adaptedBaseChart q₀)
      fun x hx ↦ by
        rw [adaptedBaseChart_apply, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
        exact (extChartAt I q₀).map_source hx
  let det_w : M → ℝ := fun x ↦ (Matrix.gram ℝ (fun k ↦ w_frame k x)).det
  let det_X : M → ℝ := fun x ↦
    (Matrix.gram ℝ (fun i ↦ chartFieldCoord I q₀ (X i) (adaptedBaseChart I q₀ x))).det
  have hdet_w_cont : ContinuousOn det_w O₀ := continuousOn_iff_continuous_domRestrict.mpr
    (Continuous.matrix_det (continuous_pi fun k ↦ continuous_pi fun l ↦
      (continuousOn_iff_continuous_domRestrict.mp (hw_cont k)).inner
        (continuousOn_iff_continuous_domRestrict.mp (hw_cont l))))
  have hdet_X_cont : ContinuousOn det_X (extChartAt I q₀).source :=
    continuousOn_iff_continuous_domRestrict.mpr (Continuous.matrix_det (continuous_pi fun i ↦
      continuous_pi fun j ↦ (continuousOn_iff_continuous_domRestrict.mp (hX_chart_cont i)).inner
        (continuousOn_iff_continuous_domRestrict.mp (hX_chart_cont j))))
  let O_li : Set M := {x ∈ O₀ | det_w x ≠ 0 ∧ det_X x ≠ 0}
  have hO_li_open : IsOpen O_li := by
    have heq : O_li = {x ∈ O₀ | det_w x ≠ 0} ∩ {x ∈ (extChartAt I q₀).source | det_X x ≠ 0} := by
      ext x; exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, hOloc_src h.1.1, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2.2⟩⟩
    exact heq ▸ (hdet_w_cont.isOpen_inter_preimage hO₀_open isOpen_ne).inter
      (hdet_X_cont.isOpen_inter_preimage (isOpen_extChartAt_source q₀) isOpen_ne)
  have hq₀_li : q₀ ∈ O_li := ⟨hq₀_O₀,
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hw_q₀_li,
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
      ((linearIndependent_chartFieldCoord_iff X q₀ (mem_extChartAt_source q₀)).mpr hX_indep)⟩
  obtain ⟨δ_q, hδ_q, hq_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hq_cont 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin (hq0 ▸ hO_li_open.mem_nhds hq₀_li))
  let t' : ℝ := min t_loc (δ_q / 2)
  have ht'_pos : 0 < t' := lt_min ht_loc.1 (half_pos hδ_q)
  have ht'_le : t' ≤ t_loc := min_le_left _ _
  have hw_cd_li : ∀ k, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (w_frame k) O_li :=
    fun k ↦ by
      dsimp only [w_frame]; split_ifs
      exacts [hv₁_cd₀.mono fun _ hx ↦ hx.1, contMDiffOn_const]
  let R : M → Matrix (Fin d) (Fin d) ℝ := fun x ↦
    Matrix.of fun i k ↦ InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ w_frame j x) k i
  have hR_cd : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O_li :=
    contMDiffOn_gramSchmidt_matrix hw_cd_li (fun _ hx ↦ hOloc_src hx.1.1)
      fun _ hx ↦ Matrix.det_gram_ne_zero_iff_linearIndependent.mp hx.2.1
  have hq_mem_li : ∀ s ∈ Icc 0 t', q s ∈ O_li := fun s hs ↦ hq_ball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_q)),
    hs.1, hs.2.trans (ht'_le.trans ht_loc.2)⟩
  refine ⟨t', ⟨ht'_pos, ht'_le.trans ht_loc.2⟩, O_li, hO_li_open, hq₀_li,
    fun _ hx ↦ hOloc_src hx.1.1,
    fun x hx ↦ (linearIndependent_chartFieldCoord_iff X q₀ (hOloc_src hx.1.1)).mp
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hx.2.2),
    hq_mem_li, hq_inj_loc.mono (Icc_subset_Icc_right ht'_le), R, hR_cd,
    fun x hx ↦ gramSchmidt_matrix_orth (fun j ↦ w_frame j x)
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hx.2.1),
    fun s hs ↦ ?_⟩
  have hv₁_qs : v₁ (q s) = ubar s := by
    dsimp only [v₁]
    rw [huM_eq s ⟨hs.1, hs.2.trans ht'_le⟩, norm_continuousControl hd X u lam c s, inv_one,
      one_smul]
  have hw0_eq : w_frame ⟨0, hd_pos⟩ (q s) = ubar s := by
    dsimp only [w_frame]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; exact hv₁_qs
  have hw0_norm : ‖w_frame ⟨0, hd_pos⟩ (q s)‖ = 1 := by
    rw [hw0_eq]; exact norm_continuousControl hd X u lam c s
  dsimp only [R, ubar]
  exact (gramSchmidt_matrix_mulVec_e1 hd_pos (fun j ↦ w_frame j (q s)) hw0_norm).trans
    (congrArg WithLp.ofLp hw0_eq)

end OrthoFrame

/-! ### 4. Main theorem: existence of adapted frame -/

section MainTheorem

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
  Matrix.linftyOpTopologicalSpace

/-- **Existence of an adapted frame and chart**: along a strong-Legendre
abnormal extremal `(q, λ)` with `2 ≤ d` and linearly independent `X_i(q₀)`, there exists a local
adapted frame `Y` on `[0, t₀]` satisfying straightening (i), dual coframe (ii), affine abnormal
coordinate (iii), uniform `C^3` transported bounds (iv), and chart localization (v). -/
theorem exists_adaptedFrame
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} (hd : 2 ≤ d) {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
    {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (hX_indep : LinearIndependent ℝ (fun i ↦ X i q₀))
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAbnormalLift X q u lam) (hgoh : SatisfiesGoh X q lam)
    (hLeg : SatisfiesStrongLegendre X u lam c) :
    Nonempty (AdaptedNormalization X q₀ u q lam c) := by
  classical
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  let ubar := continuousControl X u lam c
  rcases (isAbnormalLift_def X q u lam).mp hlam with ⟨hlam_lift0, hlam_ne0, hlam_perp0⟩
  rcases (isAdjointLift_def X q u 0 1 lam).mp hlam_lift0 with
    ⟨-, -, hlam_proj0, hlam_cont0, hlam_int0⟩
  have hu_ae : ubar =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] u :=
    continuousControl_ae_eq hd hX hu hlam_lift0 hgoh hLeg
  obtain ⟨t_loc, ht_loc, O_li, hO_li_open, hq₀_li, hO_li_src, hX_li_on, hq_Oli, hq_inj_loc,
    R, hR_cd_li, hR_orth_li, hRu_li⟩ :=
    exists_local_ortho_frame hd hX hX_indep hq hu hlam_lift0 hgoh hLeg
  obtain ⟨ρ, hρ_tar, hρ_sub⟩ := TauCeti.exists_contDiffBump_extChartAt_subset (I := I) (x := q₀)
    hO_li_open hq₀_li
  obtain ⟨χ, hχ_cd, -, hχ_supp, hχ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq
      (I := I) (M := M) (c := q₀) (ρ.contDiff : ContDiff ℝ ∞ ρ) ρ.hasCompactSupport
      (by rw [ρ.tsupport_eq]; exact hρ_tar)
  have hχ_supp_li : tsupport χ ⊆ O_li := hχ_supp.trans (by rw [ρ.tsupport_eq]; exact hρ_sub)
  let Y : Fin d → (x : M) → TangentSpace I x := fun a x ↦
    if x ∈ O_li then χ x • frameChangeField X R a x else 0
  have hY_cd : ∀ a, ContMDiff I I.tangent ∞ (T% (Y a)) := fun a ↦ by
    have hRe : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ R x i a) O_li := fun i ↦
      ((LinearMap.toContinuousLinearMap
        { toFun := fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i a
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).contMDiff.comp_contMDiffOn
        hR_cd_li)
    have hfc_cd : ContMDiffOn I I.tangent ∞ (T% (frameChangeField X R a)) O_li := by
      rw [show (T% (frameChangeField X R a)) =
          T% (fun x ↦ ∑ i : Fin d, ((fun y ↦ R y i a) • X i) x)
        from funext fun x ↦ by simp [frameChangeField_apply]]
      exact ContMDiffOn.sum_section fun i _ ↦ (hRe i).smul_section (hX i).contMDiffOn
    have hOn_li : ContMDiffOn I I.tangent ∞ (T% (Y a)) O_li :=
      (hχ_cd.contMDiffOn.smul_section hfc_cd).congr fun x hx ↦ by
        dsimp only [Y]; rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]; rfl
    have hOn_out : ContMDiffOn I I.tangent ∞ (T% (Y a)) (tsupport χ)ᶜ :=
      (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn.congr fun x hx ↦ by
        dsimp only [Y]; split_ifs
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]; rfl
        · rfl
    have huniv : O_li ∪ (tsupport χ)ᶜ = univ :=
      eq_univ_iff_forall.mpr fun x ↦
        (em (x ∈ tsupport χ)).elim (fun h ↦ Or.inl (hχ_supp_li h)) Or.inr
    rw [← contMDiffOn_univ, ← huniv]
    exact hOn_li.union_of_isOpen hOn_out hO_li_open (isClosed_tsupport χ).isOpen_compl
  let Y₀ := Y ⟨0, hd_pos⟩
  have hY₀_1 : ContMDiff I I.tangent 1 (T% Y₀) := (hY_cd ⟨0, hd_pos⟩).of_le (by simp)
  let Φ := modelChartEquiv E
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let z₀_E : E := extChartAt I q₀ q₀
  let z₀_F : F_κ := adaptedBaseChart I q₀ q₀
  let O : Set M := {x ∈ (extChartAt I q₀).source | extChartAt I q₀ x ∈ ball z₀_E ρ.rIn}
  have hO_open : IsOpen O := (continuousOn_extChartAt q₀).isOpen_inter_preimage
    (isOpen_extChartAt_source q₀) isOpen_ball
  have hO_sub_li : O ⊆ O_li := fun x hx ↦
    hρ_sub ⟨extChartAt I q₀ x,
      ball_subset_closedBall (Metric.ball_subset_ball ρ.rIn_lt_rOut.le hx.2),
      (extChartAt I q₀).left_inv hx.1⟩
  have hO_src : O ⊆ (extChartAt I q₀).source := fun _ hx ↦ hx.1
  have hY_eq_O : ∀ a, ∀ x ∈ O, Y a x = frameChangeField X R a x := fun a x hx ↦ by
    have h1 := hχ_eq (extChartAt I q₀ x) ((extChartAt I q₀).map_source hx.1)
    rw [(extChartAt I q₀).left_inv hx.1] at h1
    simp only [Y, hO_sub_li hx, ↓reduceIte, h1,
      ρ.one_of_mem_closedBall (ball_subset_closedBall hx.2), one_smul]
  have hpre_nhds : Φ.symm ⁻¹' ball z₀_E ρ.rIn ∈ 𝓝 z₀_F :=
    (Φ.symm.continuous.continuousAt).preimage_mem_nhds
      (by simpa [z₀_F, z₀_E, adaptedBaseChart_apply, Φ,
        ContinuousLinearEquiv.symm_apply_apply] using ball_mem_nhds z₀_E ρ.rIn_pos)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  have hcb_r₁ : Φ.symm '' closedBall z₀_F (r₁ / 2) ⊆ ball z₀_E ρ.rIn := by
    rintro _ ⟨z, hz, rfl⟩
    exact hr₁_sub (closedBall_subset_ball (half_lt_self hr₁_pos) hz)
  have hcb_r₁_tar : ∀ z ∈ closedBall z₀_F (r₁ / 2),
      (modelChartEquiv E).symm z ∈ (extChartAt I q₀).target := fun z hz ↦
    hρ_tar (ball_subset_closedBall
      (Metric.ball_subset_ball ρ.rIn_lt_rOut.le (hcb_r₁ ⟨z, hz, rfl⟩)))
  have hsymm_cont : ∀ r' ≤ r₁ / 2,
      ContinuousOn (adaptedBaseChartSymm I q₀) (closedBall z₀_F r') := fun r' hr' ↦ by
    rw [adaptedBaseChartSymm_def]
    exact (continuousOn_extChartAt_symm q₀).comp Φ.symm.continuous.continuousOn
      fun z hz ↦ hcb_r₁_tar z (closedBall_subset_closedBall hr' hz)
  have hsymm_inv : ∀ r' ≤ r₁ / 2, ∀ z ∈ closedBall z₀_F r',
      adaptedBaseChartSymm I q₀ z ∈ (extChartAt I q₀).source ∧
        adaptedBaseChart I q₀ (adaptedBaseChartSymm I q₀ z) = z := fun r' hr' z hz ↦ by
    have htar := hcb_r₁_tar z (closedBall_subset_closedBall hr' hz)
    refine ⟨?_, ?_⟩
    · rw [adaptedBaseChartSymm_apply]; exact (extChartAt I q₀).map_target htar
    · rw [adaptedBaseChart_apply, adaptedBaseChartSymm_apply, (extChartAt I q₀).right_inv htar,
        ContinuousLinearEquiv.apply_symm_apply]
  let O₁ : Set M := {x ∈ (extChartAt I q₀).source | adaptedBaseChart I q₀ x ∈ ball z₀_F (r₁ / 4)}
  have hO₁_open : IsOpen O₁ := (continuousOn_adaptedBaseChart q₀).isOpen_inter_preimage
    (isOpen_extChartAt_source q₀) isOpen_ball
  have hq₀_O₁ : q₀ ∈ O₁ := ⟨mem_extChartAt_source q₀, mem_ball_self (by positivity)⟩
  let K₁ : Set M := adaptedBaseChartSymm I q₀ '' closedBall z₀_F (r₁ / 4)
  have hK₁_compact : IsCompact K₁ :=
    (isCompact_closedBall z₀_F (r₁ / 4)).image_of_continuousOn (hsymm_cont _ (by linarith))
  have hcl_O₁_eq : closure O₁ = K₁ := by
    refine Subset.antisymm (closure_minimal (fun x hx ↦ ⟨adaptedBaseChart I q₀ x,
      ball_subset_closedBall hx.2, by
        rw [adaptedBaseChartSymm_apply, adaptedBaseChart_apply,
          ContinuousLinearEquiv.symm_apply_apply, (extChartAt I q₀).left_inv hx.1]⟩)
      hK₁_compact.isClosed) ?_
    dsimp only [K₁]
    have hc_ball : ContinuousOn (adaptedBaseChartSymm I q₀) (closure (ball z₀_F (r₁ / 4))) := by
      rw [closure_ball z₀_F (show r₁ / 4 ≠ 0 by positivity)]
      exact hsymm_cont (r₁ / 4) (by linarith)
    rw [← closure_ball z₀_F (show r₁ / 4 ≠ 0 by positivity)]
    refine hc_ball.image_closure.trans (closure_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    have hi := hsymm_inv (r₁ / 4) (by linarith) z (ball_subset_closedBall hz)
    exact ⟨hi.1, hi.2.symm ▸ hz⟩
  have hO₁_sub : closure O₁ ⊆ O := by
    rw [hcl_O₁_eq]; rintro _ ⟨z, hz, rfl⟩
    have htar := hcb_r₁_tar z (closedBall_subset_closedBall (by linarith) hz)
    refine ⟨?_, ?_⟩
    · rw [adaptedBaseChartSymm_apply]; exact (extChartAt I q₀).map_target htar
    · rw [adaptedBaseChartSymm_apply, (extChartAt I q₀).right_inv htar]
      exact hcb_r₁ ⟨z, closedBall_subset_closedBall (by linarith) hz, rfl⟩
  let U_B : Set F_κ := ball z₀_F (r₁ / 2)
  have hUB_open : IsOpen U_B := isOpen_ball
  have himg_O₁ : adaptedBaseChart I q₀ '' O₁ = ball z₀_F (r₁ / 4) := by
    ext z; refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx.2, fun hz ↦ ?_⟩
    have hi := hsymm_inv (r₁ / 4) (by linarith) z (ball_subset_closedBall hz)
    exact ⟨adaptedBaseChartSymm I q₀ z, ⟨hi.1, hi.2.symm ▸ hz⟩, hi.2⟩
  have hUB_sub : closure (adaptedBaseChart I q₀ '' O₁) ⊆ U_B := by
    rw [himg_O₁, closure_ball z₀_F (by positivity)]; exact closedBall_subset_ball (by linarith)
  have hUB_tar : U_B ⊆ Φ.symm ⁻¹' (extChartAt I q₀).target :=
    fun z hz ↦ hcb_r₁_tar z (ball_subset_closedBall hz)
  let K_B : Set M := adaptedBaseChartSymm I q₀ '' closedBall z₀_F (r₁ / 2)
  have hKB_compact : IsCompact K_B :=
    (isCompact_closedBall z₀_F (r₁ / 2)).image_of_continuousOn (hsymm_cont _ le_rfl)
  obtain ⟨U₁_t, V₁_M, hU₁_open, _, h0_U₁, hKB_V₁, hUV₁_dom⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hKB_compact (TauCeti.isOpen_flowDomain hY₀_1)
    (fun ⟨s, x⟩ ⟨hs, _⟩ ↦ by
      obtain rfl : s = 0 := mem_singleton_iff.mp hs
      exact TauCeti.mem_flowDomain_zero hY₀_1 x)
  obtain ⟨t₁, ht₁_pos, ht₁_sub⟩ := Metric.isOpen_iff.mp hU₁_open 0 (h0_U₁ rfl)
  let D_O := TauCeti.flowDomain Y₀ ∩ (fun p : ℝ × M ↦ TauCeti.flowOf Y₀ p.1 p.2) ⁻¹' O
  have hDO_open : IsOpen D_O := (TauCeti.contMDiffOn_flowOf le_rfl hY₀_1).continuousOn
    |>.isOpen_inter_preimage (TauCeti.isOpen_flowDomain hY₀_1) hO_open
  obtain ⟨U₂_t, V₂_M, hU₂_open, _, h0_U₂, hK₁_V₂, hUV₂_DO⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (hcl_O₁_eq ▸ hK₁_compact) hDO_open
    (fun ⟨s, x⟩ ⟨hs, hx⟩ ↦ by
      obtain rfl : s = 0 := mem_singleton_iff.mp hs
      exact ⟨TauCeti.mem_flowDomain_zero hY₀_1 x,
        show TauCeti.flowOf Y₀ 0 x ∈ O by rw [TauCeti.flowOf_zero]; exact hO₁_sub hx⟩)
  obtain ⟨t₂, ht₂_pos, ht₂_sub⟩ := Metric.isOpen_iff.mp hU₂_open 0 (h0_U₂ rfl)
  let U_t : Set ℝ := Ioo (-min t₁ t₂) (min t₁ t₂)
  have hUt_open : IsOpen U_t := isOpen_Ioo
  have hU_dom : ∀ s ∈ U_t, ∀ z ∈ U_B,
      (s, adaptedBaseChartSymm I q₀ z) ∈ TauCeti.flowDomain Y₀ := fun s hs z hz ↦
    hUV₁_dom ⟨ht₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
        hs.2.trans_le (min_le_left _ _)⟩),
      hKB_V₁ ⟨z, ball_subset_closedBall hz, rfl⟩⟩
  let t_cap : ℝ := min t_loc (min t₁ t₂ / 4)
  have ht_cap_pos : 0 < t_cap := lt_min ht_loc.1 (by positivity)
  have ht_cap_sub : Icc (-2 * t_cap) (2 * t_cap) ⊆ U_t := fun s hs ↦
    ⟨by linarith [hs.1, min_le_right t_loc (min t₁ t₂ / 4)],
     by linarith [hs.2, min_le_right t_loc (min t₁ t₂ / 4)]⟩
  have hcd_joint : ∀ i : Fin d, ContDiffOn ℝ ∞ (fun p : ℝ × F_κ ↦
      chartFieldCoord I q₀ (transportedField Y₀ (Y i) 0 p.1) p.2) (U_t ×ˢ U_B) := fun i ↦
    contDiffOn_chartFieldCoord_transportedField (hY_cd ⟨0, hd_pos⟩) (hY_cd i) q₀
      hUt_open hUB_open hUB_tar fun τ hτ z hz ↦ by
        simpa only [sub_zero] using hU_dom τ hτ z hz
  let K_img : Set F_κ := adaptedBaseChart I q₀ '' closure O₁
  have hK_img_eq : K_img = closedBall z₀_F (r₁ / 4) := by
    dsimp only [K_img]; rw [hcl_O₁_eq]; ext z; refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rw [(hsymm_inv (r₁ / 4) (by linarith) w hw).2]; exact hw
    · exact ⟨adaptedBaseChartSymm I q₀ z, ⟨z, hz, rfl⟩,
        (hsymm_inv (r₁ / 4) (by linarith) z hz).2⟩
  have hK_prod_compact : IsCompact (Icc (-2 * t_cap) (2 * t_cap) ×ˢ K_img) :=
    isCompact_Icc.prod (hK_img_eq ▸ isCompact_closedBall z₀_F (r₁ / 4))
  have hK_prod_sub : Icc (-2 * t_cap) (2 * t_cap) ×ˢ K_img ⊆ U_t ×ˢ U_B :=
    prod_mono ht_cap_sub (hK_img_eq ▸ closedBall_subset_ball (by linarith))
  choose M_i hM_i using fun i ↦ hK_prod_compact.exists_bound_of_continuousOn
    ((hcd_joint i).continuousOn.mono hK_prod_sub)
  let L₀ : ℝ := 1 + √(∑ i : Fin d, (max (M_i i) 0) ^ 2)
  have hL₀_pos : 0 < L₀ := by positivity
  let δ : ℝ := r₁ / 8
  have hδ_pos : 0 < δ := by positivity
  rcases (isControlledCurve_iff X q₀ ubar 0 1 q).mp
      (hq.congr_ae hu_ae.symm) with ⟨-, -, hq0, hq_cont, -⟩
  have hκq_cont : ContinuousOn (fun s ↦ adaptedBaseChart I q₀ (q s)) (Icc 0 t_cap) :=
    (continuousOn_adaptedBaseChart q₀).comp
      (hq_cont.mono (Icc_subset_Icc_right ((min_le_left _ _).trans ht_loc.2)))
      fun τ hτ ↦ hO_li_src (hq_Oli τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩)
  obtain ⟨δ_q, hδ_q, hq_δ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hκq_cont 0 ⟨le_rfl, ht_cap_pos.le⟩).preimage_mem_nhdsWithin
      (by rw [hq0]; exact Metric.ball_mem_nhds z₀_F hδ_pos))
  let t₀ : ℝ := min t_cap (min (δ_q / 2) (δ / (4 * L₀)))
  have ht₀_pos : 0 < t₀ := lt_min ht_cap_pos (lt_min (half_pos hδ_q) (by positivity))
  have ht₀_le_cap : t₀ ≤ t_cap := min_le_left _ _
  have ht₀_le_loc : t₀ ≤ t_loc := ht₀_le_cap.trans (min_le_left _ _)
  have ht₀_le : t₀ ≤ 1 := ht₀_le_loc.trans ht_loc.2
  have hq_dist_lt : ∀ s ∈ Icc 0 t₀, dist (adaptedBaseChart I q₀ (q s)) z₀_F < r₁ / 8 := fun s hs ↦
    hq_δ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_right _ _).trans_lt (lt_of_le_of_lt (min_le_left _ _)
        (half_lt_self hδ_q))),
      hs.1, hs.2.trans ht₀_le_cap⟩
  have hq_O₁ : ∀ s ∈ Icc 0 t₀, q s ∈ O₁ := fun s hs ↦
    ⟨hO_li_src (hq_Oli s ⟨hs.1, hs.2.trans ht₀_le_loc⟩), (hq_dist_lt s hs).trans (by linarith)⟩
  have hq_O : ∀ s ∈ Icc 0 t₀, q s ∈ O := fun s hs ↦ hO₁_sub (subset_closure (hq_O₁ s hs))
  have hflow_dom : ∀ s ∈ Icc (-2 * t₀) (2 * t₀), ∀ x ∈ closure O₁,
      (s, x) ∈ TauCeti.flowDomain Y₀ ∧ TauCeti.flowOf Y₀ s x ∈ O := fun s hs x hx ↦ by
    have hs_U : s ∈ U_t :=
      ht_cap_sub ⟨by linarith [hs.1, ht₀_le_cap], by linarith [hs.2, ht₀_le_cap]⟩
    exact hUV₂_DO ⟨ht₂_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right t₁ t₂)) hs_U.1,
        hs_U.2.trans_le (min_le_right t₁ t₂)⟩), hK₁_V₂ hx⟩
  have hq_ctrl : IsControlledCurve Y q₀ (fun _ ↦ e1Vec d) 0 t₀ q := by
    have hq_ubar_t₀ := (hq.congr_ae hu_ae.symm).mono hX le_rfl ht₀_pos.le ht₀_le
    rw [hq0] at hq_ubar_t₀
    have hq_fc := (isControlledCurve_frameChange (hR_cd_li.mono hO_sub_li)
      (fun x hx ↦ hR_orth_li x (hO_sub_li hx)) hq_O).mp hq_ubar_t₀
    rw [isControlledCurve_iff] at hq_fc ⊢
    rcases hq_fc with ⟨_, _, hq0', hq_c', heq⟩
    refine ⟨ht₀_pos.le, memLp_const (e1Vec d), hq0', hq_c', fun f hf s hs ↦ ?_⟩
    rw [heq f hf s hs]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_t₀ : τ ∈ Icc 0 t₀ := by rw [uIcc_of_le hs.1] at hτ; exact ⟨hτ.1, hτ.2.trans hs.2⟩
    have hu_eq : WithLp.toLp 2 ((R (q τ))ᵀ *ᵥ (ubar τ).ofLp) = e1Vec d := by
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_toLp, ← hRu_li τ ⟨hτ_t₀.1, hτ_t₀.2.trans ht₀_le_loc⟩,
        Matrix.mulVec_mulVec, hR_orth_li (q τ) (hq_Oli τ ⟨hτ_t₀.1, hτ_t₀.2.trans ht₀_le_loc⟩),
        Matrix.one_mulVec]
    have hcf : controlField (frameChangeField X R) (WithLp.toLp 2 ((R (q τ))ᵀ *ᵥ (ubar τ).ofLp))
        (q τ) = controlField Y (e1Vec d) (q τ) := by
      rw [hu_eq, controlField_apply, controlField_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hY_eq_O i (q τ) (hq_O τ hτ_t₀)]
    rw [hcf]
  have hq_eq_flow : ∀ s ∈ Icc 0 t₀, q s = TauCeti.flowOf Y₀ s q₀ := fun s hs ↦
    controlledCurve_eqOn hY_cd hq_ctrl (isControlledCurve_flowOf_const hd_pos hY_cd ht₀_pos.le
      fun τ hτ ↦ (hflow_dom τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ q₀
        (subset_closure hq₀_O₁)).1) hs
  have hq_flow : ∀ t ∈ Icc 0 t₀, ∀ τ ∈ Icc 0 t₀,
      (t - τ, q τ) ∈ TauCeti.flowDomain Y₀ ∧ TauCeti.flowOf Y₀ (t - τ) (q τ) = q t := by
    intro t ht τ hτ
    have hdom_tτ := (hflow_dom (t - τ) ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩
      (q τ) (subset_closure (hq_O₁ τ hτ))).1
    have hdom_τ := (hflow_dom τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ q₀
      (subset_closure hq₀_O₁)).1
    refine ⟨hdom_tτ, ?_⟩
    rw [hq_eq_flow τ hτ, (TauCeti.flowOf_add hY₀_1 hdom_τ (hq_eq_flow τ hτ ▸ hdom_tτ)).2,
      show τ + (t - τ) = t by ring, ← hq_eq_flow t ht]
  have hlam_lift : IsAdjointLift Y q (fun _ ↦ e1Vec d) 0 t₀ lam := by
    rw [isAdjointLift_def]
    refine ⟨ht₀_pos.le, memLp_const (e1Vec d),
      fun t ht ↦ hlam_proj0 t ⟨ht.1, ht.2.trans ht₀_le⟩,
      hlam_cont0.mono (Icc_subset_Icc_right ht₀_le), fun Z hZ t ht ↦ ?_⟩
    have hRe : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ R x i ⟨0, hd_pos⟩) O := fun i ↦
      ((LinearMap.toContinuousLinearMap
        { toFun := fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i ⟨0, hd_pos⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).contMDiff.comp_contMDiffOn
        (hR_cd_li.mono hO_sub_li))
    have h0_t₀ : Icc 0 t₀ ⊆ Icc 0 1 := Icc_subset_Icc_right ht₀_le
    have hint_ae : ∀ᵐ τ ∂volume.restrict (Icc 0 t₀),
        (lam τ).2 (VectorField.mlieBracket I (controlField Y (e1Vec d)) Z (q τ)) =
          (lam τ).2 (VectorField.mlieBracket I (controlField X (u τ)) Z (q τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset h0_t₀ hu_ae] with τ hτ huτ
      have hY₀_ev : controlField Y (e1Vec d) =ᶠ[𝓝 (q τ)]
          fun x ↦ ∑ i : Fin d, ((fun y ↦ R y i ⟨0, hd_pos⟩) • X i) x := by
        filter_upwards [hO_open.mem_nhds (hq_O τ hτ)] with x hx
        rw [e1Vec_def]; split_ifs
        rw [controlField_single, hY_eq_O ⟨0, hd_pos⟩ x hx, frameChangeField_apply]; rfl
      have hterm : ∀ i : Fin d,
          ContMDiffAt I I.tangent ∞ (T% ((fun y ↦ R y i ⟨0, hd_pos⟩) • X i)) (q τ) := fun i ↦
        ((hRe i).contMDiffAt (hO_open.mem_nhds (hq_O τ hτ))).smul_section ((hX i).contMDiffAt)
      have hlam_Y : (lam τ).2 (VectorField.mlieBracket I (controlField Y (e1Vec d)) Z (q τ)) =
          ∑ i : Fin d, R (q τ) i ⟨0, hd_pos⟩ *
            (lam τ).2 (VectorField.mlieBracket I (X i) Z (q τ)) := by
        have hbr : VectorField.mlieBracket I (controlField Y (e1Vec d)) Z (q τ) =
          ∑ i : Fin d,
            VectorField.mlieBracket I ((fun y ↦ R y i ⟨0, hd_pos⟩) • X i) Z (q τ) :=
          (hY₀_ev.mlieBracket_vectorField_eq .rfl).trans (mlieBracket_sum_left hterm)
        refine (congrArg (lam τ).2 hbr).trans
          ((map_sum (lam τ).2 _ Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
        have h1 : VectorField.mlieBracket I ((fun y ↦ R y i ⟨0, hd_pos⟩) • X i) Z (q τ) =
            -((d% fun y ↦ R y i ⟨0, hd_pos⟩) (q τ)) (Z (q τ)) • X i (q τ) +
              R (q τ) i ⟨0, hd_pos⟩ • VectorField.mlieBracket I (X i) Z (q τ) :=
          VectorField.mlieBracket_smul_left (W := Z)
            (((hRe i).contMDiffAt (hO_open.mem_nhds (hq_O τ hτ))).mdifferentiableAt (by simp))
            ((hX i).mdifferentiable (by simp) (q τ))
        have h2 := (congrArg (lam τ).2 h1).trans
          (((lam τ).2.map_add _ _).trans
            (congrArg₂ (· + ·) ((lam τ).2.map_smul _ _) ((lam τ).2.map_smul _ _)))
        have h3 : -((d% fun y ↦ R y i ⟨0, hd_pos⟩) (q τ)) (Z (q τ)) • (lam τ).2 (X i (q τ)) =
            0 :=
          (congrArg (-((d% fun y ↦ R y i ⟨0, hd_pos⟩) (q τ)) (Z (q τ)) • ·)
            (hlam_perp0 τ (h0_t₀ hτ) i)).trans (smul_zero _)
        exact h2.trans ((congrArg (· + _) h3).trans (zero_add _))
      have hlam_X : (lam τ).2 (VectorField.mlieBracket I (controlField X (u τ)) Z (q τ)) =
          ∑ i : Fin d, u τ i * (lam τ).2 (VectorField.mlieBracket I (X i) Z (q τ)) := by
        have hbr : VectorField.mlieBracket I (controlField X (u τ)) Z (q τ) =
            ∑ i : Fin d, VectorField.mlieBracket I (u τ i • X i) Z (q τ) := by
          rw [show controlField X (u τ) = fun x ↦ ∑ i : Fin d, (u τ i • X i) x from
              funext (controlField_apply X (u τ))]
          exact mlieBracket_sum_left fun i ↦ (hX i).const_smul_section (q τ)
        refine (congrArg (lam τ).2 hbr).trans
          ((map_sum (lam τ).2 _ Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
        have h1 : VectorField.mlieBracket I (u τ i • X i) Z (q τ) =
            u τ i • VectorField.mlieBracket I (X i) Z (q τ) :=
          VectorField.mlieBracket_const_smul_left ((hX i).mdifferentiable (by simp) (q τ))
        exact (congrArg (lam τ).2 h1).trans ((lam τ).2.map_smul _ _)
      rw [hlam_Y, hlam_X]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hRi : R (q τ) i ⟨0, hd_pos⟩ = ubar τ i := by
        simpa [Matrix.mulVec, dotProduct, e1Vec_def, hd_pos] using
          congrFun (hRu_li τ ⟨hτ.1, hτ.2.trans ht₀_le_loc⟩) i
      rw [hRi, huτ]
    have hint_eq : ∫ τ in (0 : ℝ)..t,
        (lam τ).2 (VectorField.mlieBracket I (controlField Y (e1Vec d)) Z (q τ)) =
        ∫ τ in (0 : ℝ)..t,
          (lam τ).2 (VectorField.mlieBracket I (controlField X (u τ)) Z (q τ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hint_ae] with τ hτ hτt
      rw [uIoc_of_le ht.1] at hτt; exact hτ ⟨hτt.1.le, hτt.2.trans ht.2⟩
    rw [hint_eq]; exact hlam_int0 Z hZ t (h0_t₀ ht)
  have hlam_perp : ∀ t ∈ Icc 0 t₀, ∀ i : Fin d, (lam t).2 (Y i (q t)) = 0 := fun t ht i ↦ by
    rw [hY_eq_O i (q t) (hq_O t ht), frameChangeField_apply]
    refine (map_sum (lam t).2 _ Finset.univ).trans (Finset.sum_eq_zero fun k _ ↦ ?_)
    exact ((lam t).2.map_smul _ _).trans (by
      rw [smul_eq_mul, hlam_perp0 t ⟨ht.1, ht.2.trans ht₀_le⟩ k, mul_zero])
  have hlam_goh : ∀ t ∈ Icc 0 t₀, ∀ a b : Fin d,
      (lam t).2 (VectorField.mlieBracket I (Y a) (Y b) (q t)) = 0 := fun t ht a b ↦ by
    have hYa : Y a =ᶠ[𝓝 (q t)] frameChangeField X R a :=
      Eventually.mono (hO_open.mem_nhds (hq_O t ht)) fun x hx ↦ hY_eq_O a x hx
    have hYb : Y b =ᶠ[𝓝 (q t)] frameChangeField X R b :=
      Eventually.mono (hO_open.mem_nhds (hq_O t ht)) fun x hx ↦ hY_eq_O b x hx
    have heq := (congrArg (lam t).2 (hYa.mlieBracket_vectorField_eq hYb)).trans
      (lam_mlieBracket_frameChange hO_open (hq_O t ht) (lam t).2 (fun i ↦ (hX i).contMDiffOn)
        (hR_cd_li.mono hO_sub_li) (hlam_perp0 t ⟨ht.1, ht.2.trans ht₀_le⟩) a b)
    refine heq.trans (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
    exact (congrArg (R (q t) i a * R (q t) j b * ·)
      ((satisfiesGoh_iff X q lam).mp hgoh t ⟨ht.1, ht.2.trans ht₀_le⟩ i j)).trans (mul_zero _)
  have hlam_leg : ∀ t ∈ Icc 0 t₀, ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪w, e1Vec d⟫_ℝ = 0 → c * ‖w‖ ^ 2 ≤ legendreFormAt Y (lam t) (e1Vec d) w := by
    intro t ht w hw
    have ht_1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht₀_le⟩
    have hproj_qt : (lam t).proj = q t := hlam_proj0 t ht_1
    have hY_ev : ∀ v : EuclideanSpace ℝ (Fin d),
        controlField Y v =ᶠ[𝓝 (lam t).proj] controlField (frameChangeField X R) v := fun v ↦
      Eventually.mono (hO_open.mem_nhds (hproj_qt ▸ hq_O t ht)) fun x hx ↦ by
        rw [controlField_apply, controlField_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hY_eq_O i x hx]
    have hform_eq : legendreFormAt Y (lam t) (e1Vec d) w =
        legendreFormAt (frameChangeField X R) (lam t) (e1Vec d) w := by
      rw [legendreFormAt_def, legendreFormAt_def, bracketTrilinear_def, bracketTrilinear_def]
      exact congrArg (lam t).2 (((hY_ev (e1Vec d)).mlieBracket_vectorField
        (hY_ev w)).mlieBracket_vectorField_eq (hY_ev w))
    rw [hform_eq, legendreFormAt_frameChange hO_open (hproj_qt ▸ hq_O t ht)
      (fun i ↦ (hX i).contMDiffOn) (hR_cd_li.mono hO_sub_li)
      (fun i ↦ by rw [hproj_qt]; exact hlam_perp0 t ht_1 i)
      (fun i j ↦ by rw [hproj_qt]; exact (satisfiesGoh_iff X q lam).mp hgoh t ht_1 i j)]
    have hRu_t : WithLp.toLp 2 (R (lam t).proj *ᵥ (e1Vec d).ofLp) = ubar t := by
      apply WithLp.ofLp_injective 2; rw [WithLp.ofLp_toLp, hproj_qt]
      exact hRu_li t ⟨ht.1, ht.2.trans ht₀_le_loc⟩
    let w' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (R (lam t).proj *ᵥ w.ofLp)
    have horth := hR_orth_li (lam t).proj (hO_sub_li (hproj_qt ▸ hq_O t ht))
    have hinn : ∀ a b : EuclideanSpace ℝ (Fin d),
        ⟪WithLp.toLp 2 (R (lam t).proj *ᵥ a.ofLp),
          WithLp.toLp 2 (R (lam t).proj *ᵥ b.ofLp)⟫_ℝ = ⟪a, b⟫_ℝ := fun a b ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth,
        Matrix.one_mulVec]
    have hw'_norm : ‖w'‖ = ‖w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]; exact hinn w w
    rw [hRu_t]; change c * ‖w‖ ^ 2 ≤ legendreFormAt X (lam t) (ubar t) w'; rw [← hw'_norm]
    exact legendreFormAt_continuousControl_ge hd hX hu hlam_lift0 hgoh hLeg ht_1
      (by change ⟪w', ubar t⟫_ℝ = 0; rw [← hRu_t]; exact (hinn w (e1Vec d)).trans hw)
  have hY_li : ∀ t ∈ Icc 0 t₀, LinearIndependent ℝ (fun i ↦ Y i (q t)) := fun t ht ↦ by
    have hqt_O := hq_O t ht
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha' : ∑ i : Fin d, (∑ k : Fin d, R (q t) i k * a k) • X i (q t) = 0 := by
      rw [← ha]; simp_rw [fun k ↦ hY_eq_O k (q t) hqt_O, frameChangeField_apply, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_smul]
        exact congrArg (· • X i (q t)) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
    have hmul : R (q t) *ᵥ a = 0 := funext fun i ↦
      Fintype.linearIndependent_iff.mp (hX_li_on (q t) (hO_sub_li hqt_O)) _ ha' i
    have h0 := congrArg ((R (q t))ᵀ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, hR_orth_li (q t) (hO_sub_li hqt_O), Matrix.one_mulVec,
      Matrix.mulVec_zero] at h0
    exact fun k ↦ congrFun h0 k
  have hq_cont_t₀ : ContinuousOn q (Icc 0 t₀) := hq_cont.mono (Icc_subset_Icc_right ht₀_le)
  have hq_src_t₀ : ∀ t ∈ Icc 0 t₀, q t ∈ (extChartAt I q₀).source := fun t ht ↦ hO_src (hq_O t ht)
  obtain ⟨coframeChart, hcoframe_cont, hcoframe_dual, C_eta, hC_eta_pos, hC_eta_bnd⟩ :=
    exists_coframe_chart hY_cd q₀ ht₀_pos.le hq_cont_t₀ hq_src_t₀ hY_li
  obtain ⟨chartCovector, hchartCovector_cont, hchartCovector_apply, C_ell, hC_ell_pos,
    hC_ell_bnd⟩ :=
    exists_chart_covector q₀ ht₀_pos.le (fun t ht ↦ hlam_proj0 t ⟨ht.1, ht.2.trans ht₀_le⟩)
      (hlam_cont0.mono (Icc_subset_Icc_right ht₀_le)) hq_src_t₀
  have hL₀_bnd : ∀ t ∈ Icc 0 t₀, ∀ τ ∈ Icc 0 t₀, ∀ z ∈ adaptedBaseChart I q₀ '' closure O₁,
      ∀ w : EuclideanSpace ℝ (Fin d),
        ‖∑ i : Fin d, w i • chartFieldCoord I q₀ (transportedField Y₀ (Y i) t τ) z‖ ≤
          L₀ * ‖w‖ := by
    intro t ht τ hτ z hz w
    simp_rw [show ∀ i, transportedField Y₀ (Y i) t τ = transportedField Y₀ (Y i) 0 (τ - t) from
      fun i ↦ by rw [transportedField_def, transportedField_def, sub_zero]]
    have hsub : (τ - t, z) ∈ Icc (-2 * t_cap) (2 * t_cap) ×ˢ K_img :=
      ⟨⟨by linarith [ht.2, hτ.1, ht₀_le_cap], by linarith [ht.1, hτ.2, ht₀_le_cap]⟩, hz⟩
    calc ‖∑ i : Fin d, w i • chartFieldCoord I q₀ (transportedField Y₀ (Y i) 0 (τ - t)) z‖
      _ ≤ ∑ i : Fin d, |w i| * ‖chartFieldCoord I q₀ (transportedField Y₀ (Y i) 0 (τ - t)) z‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ i : Fin d, |w i| * max (M_i i) 0 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((hM_i i _ hsub).trans (le_max_left _ _)) (abs_nonneg _)
      _ ≤ √(∑ i : Fin d, |w i| ^ 2) * √(∑ i : Fin d, (max (M_i i) 0) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |w i|) (fun i ↦ max (M_i i) 0)
      _ = ‖w‖ * √(∑ i : Fin d, (max (M_i i) 0) ^ 2) := by
          congr 1; rw [EuclideanSpace.norm_eq]
          exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs])
      _ ≤ L₀ * ‖w‖ := by
          dsimp only [L₀]
          nlinarith [norm_nonneg w, Real.sqrt_nonneg (∑ i : Fin d, (max (M_i i) 0) ^ 2)]
  exact ⟨{
    hd, t₀, ht₀_pos, ht₀_le, O₁, O, hO₁_open, hO_open,
    hq₀_mem := hq₀_O₁, hO₁_sub, hK₁_compact := hcl_O₁_eq ▸ hK₁_compact, hO_src,
    hq_O₁, hq_inj := hq_inj_loc.mono (Icc_subset_Icc_right ht₀_le_loc),
    R, hR_cd := hR_cd_li.mono hO_sub_li, hR_orth := fun x hx ↦ hR_orth_li x (hO_sub_li hx),
    Y, hY_cd, hY_eq := hY_eq_O, hq_ctrl,
    hRu := fun τ hτ ↦ WithLp.ofLp_injective 2 (by
      rw [WithLp.ofLp_toLp]; exact hRu_li τ ⟨hτ.1, hτ.2.trans ht₀_le_loc⟩),
    hq_flow, hflow_dom, hlam_lift,
    hlam_ne := fun t ht ↦ hlam_ne0 t ⟨ht.1, ht.2.trans ht₀_le⟩,
    hlam_perp, hlam_goh, hlam_leg,
    coframeChart, hcoframe_cont, hcoframe_dual, C_eta, hC_eta_pos, hC_eta_bnd,
    chartCovector, hchartCovector_cont, hchartCovector_apply, C_ell, hC_ell_pos, hC_ell_bnd,
    U_t, U_B, hUt_open, hUB_open,
    hUt_sub := fun s hs ↦ ht_cap_sub ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    hUB_sub, hUB_tar, hU_dom,
    transported_eq_shift := fun i t τ z _ _ _ ↦ by
      rw [transportedField_def, transportedField_def, sub_zero],
    contDiffOn_H_joint := hcd_joint,
    L₀, δ, hL₀_pos, hδ_pos,
    ht₀_loc := by
      have h1 : t₀ ≤ δ / (4 * L₀) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : 2 * L₀ * t₀ ≤ δ / 2 := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by field_simp [hL₀_pos.ne']; ring)
      linarith,
    hL₀_bnd,
    hδ_ball := fun s hs z hz ↦ by
      rw [himg_O₁, Metric.mem_ball]
      exact (dist_triangle z (adaptedBaseChart I q₀ (q s)) z₀_F).trans_lt
        ((add_lt_add (Metric.mem_ball.mp hz) (hq_dist_lt s hs)).trans_eq
          (by dsimp only [δ]; ring))
  }⟩

end MainTheorem

end

end Papers.arxiv_2610_10813
