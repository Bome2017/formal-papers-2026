module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "New inequalities for eigenvalues
   of the Dirichlet Laplacian on the hyperbolic space", arXiv:2604.20343,
   https://arxiv.org/abs/2604.20343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.BottomSpectrum
public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import Papers.arxiv_2604_20343.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Hyperbolic Domain Compactness, Poincaré Inequality, and Barta Lower Bound

Establishes the metric/variational analytic prerequisites for bounded nonempty open domains
`Ω : Opens (UpperHalfSpace (EuclideanSpace ℝ (Fin m)))`:

1. **Compactness of closure**: boundedness in the hyperbolic Riemannian distance
   `MetricSpace.ofRiemannianMetric` implies `IsCompact (closure Ω)` via completeness and
   Hopf–Rinow properness.
2. **Height and conformal-weight extrema**: `tMin Ω`, `tMax Ω`, `rhoMin Ω`, `rhoMax Ω`, with
   positivity and `rhoMax Ω / rhoMin Ω = tMax Ω ^ 2 / tMin Ω ^ 2`.
3. **Uniform Poincaré inequality on `SmoothCompactSupport` for all `m : ℕ`** (including `m = 0`):
   proved via a localized Picone identity against `stripBarrierFun m c (tMin Ω)`.
4. **McKean / Barta lower bound**: `(m : ℝ) ^ 2 / 4 ≤ dirichletEigenvalue Jm Ω 0` and
   `(m : ℝ) ^ 2 / 4 * massForm w w ≤ dirichletForm w w` via `bartaHeightFun m`.

## Main declarations

* `isCompact_closure_of_isBounded_uhs`: Hopf–Rinow compactness of bounded domains in
  `UpperHalfSpace`.
* `tMin`, `tMax`, `rhoMin`, `rhoMax`: closure height and conformal factor extrema on `Ω`.
* `poincareConst`, `poincare_smoothCompactSupport_uhs`: strict positive Poincaré inequality.
* `barta_massForm_le_dirichletForm`, `barta_dirichletEigenvalue_zero_ge`: McKean bottom-of-spectrum
  lower bound `(n - 1)² / 4`.

## Source correspondence

* Supports the spectral setup (`L108–125`, `L155–160`) and the `(n - 1)² / 4` shift in
  Theorem 1 (`\ref{main thm1}`) and Theorem 2 (`\ref{main thm2}`) of `arXiv:2604.20343`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2604_20343

section CompactnessAndExtrema

variable {m : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "Pm" => WithLp 2 (Em × ℝ)
local notation "Jm" => 𝓘(ℝ, Pm)

/-- Any set in `UpperHalfSpace Em` bounded with respect to the hyperbolic Riemannian metric
has compact closure (via completeness and Hopf–Rinow properness). -/
theorem isCompact_closure_of_isBounded_uhs (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (hbd : @Bornology.IsBounded _
      (TauCeti.MetricSpace.ofRiemannianMetric Jm
        (TauCeti.UpperHalfSpace Em)).toPseudoMetricSpace.toBornology
      (Ω : Set (TauCeti.UpperHalfSpace Em))) :
    IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))) := by
  let _ : MetricSpace (TauCeti.UpperHalfSpace Em) :=
    TauCeti.MetricSpace.ofRiemannianMetric Jm (TauCeti.UpperHalfSpace Em)
  have _ : CompleteSpace (TauCeti.UpperHalfSpace Em) :=
    TauCeti.UpperHalfSpace.completeSpace_of_riemannianMetric
  have _ : ProperSpace (TauCeti.UpperHalfSpace Em) :=
    TauCeti.Manifold.properSpace_of_completeSpace Jm
  exact hbd.isCompact_closure

/-- Minimum height `x_n` over the compact closure `closure Ω`. -/
def tMin (Ω : Opens (TauCeti.UpperHalfSpace Em)) : ℝ :=
  sInf (TauCeti.UpperHalfSpace.height '' closure (Ω : Set (TauCeti.UpperHalfSpace Em)))

/-- Maximum height `x_n` over the compact closure `closure Ω`. -/
def tMax (Ω : Opens (TauCeti.UpperHalfSpace Em)) : ℝ :=
  sSup (TauCeti.UpperHalfSpace.height '' closure (Ω : Set (TauCeti.UpperHalfSpace Em)))

/-- Minimum conformal weight `ρ_min = min (1 / x_n²) = 1 / tMax²` over `closure Ω`. -/
def rhoMin (Ω : Opens (TauCeti.UpperHalfSpace Em)) : ℝ :=
  (tMax Ω ^ 2)⁻¹

/-- Maximum conformal weight `ρ_max = max (1 / x_n²) = 1 / tMin²` over `closure Ω`. -/
def rhoMax (Ω : Opens (TauCeti.UpperHalfSpace Em)) : ℝ :=
  (tMin Ω ^ 2)⁻¹

theorem tMin_pos {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    0 < tMin Ω := by
  have himg_comp : IsCompact (TauCeti.UpperHalfSpace.height ''
      closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    hcomp.image contMDiff_height.continuous
  obtain ⟨x₀, _, hx₀⟩ := himg_comp.sInf_mem (hne.closure.image _)
  rw [tMin, ← hx₀]
  exact TauCeti.UpperHalfSpace.height_pos x₀

theorem tMax_pos {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    0 < tMax Ω := by
  have himg_comp : IsCompact (TauCeti.UpperHalfSpace.height ''
      closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    hcomp.image contMDiff_height.continuous
  obtain ⟨x₀, _, hx₀⟩ := himg_comp.sSup_mem (hne.closure.image _)
  rw [tMax, ← hx₀]
  exact TauCeti.UpperHalfSpace.height_pos x₀

theorem tMin_le_height_of_mem_closure {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    {x : TauCeti.UpperHalfSpace Em} (hx : x ∈ closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :
    tMin Ω ≤ TauCeti.UpperHalfSpace.height x :=
  (hcomp.image contMDiff_height.continuous).bddBelow |> fun hb ↦
    csInf_le hb (mem_image_of_mem _ hx)

theorem height_le_tMax_of_mem_closure {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    {x : TauCeti.UpperHalfSpace Em} (hx : x ∈ closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :
    TauCeti.UpperHalfSpace.height x ≤ tMax Ω :=
  (hcomp.image contMDiff_height.continuous).bddAbove |> fun hb ↦
    le_csSup hb (mem_image_of_mem _ hx)

theorem tMin_le_height {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    {x : TauCeti.UpperHalfSpace Em} (hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))) :
    tMin Ω ≤ TauCeti.UpperHalfSpace.height x :=
  tMin_le_height_of_mem_closure hcomp (subset_closure hx)

theorem height_le_tMax {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    {x : TauCeti.UpperHalfSpace Em} (hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))) :
    TauCeti.UpperHalfSpace.height x ≤ tMax Ω :=
  height_le_tMax_of_mem_closure hcomp (subset_closure hx)

theorem tMin_le_tMax {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    tMin Ω ≤ tMax Ω := by
  obtain ⟨x, hx⟩ := hne
  exact (tMin_le_height hcomp hx).trans (height_le_tMax hcomp hx)

theorem rhoMin_pos {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    0 < rhoMin Ω :=
  inv_pos.mpr (sq_pos_of_pos (tMax_pos hne hcomp))

theorem rhoMax_pos {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    0 < rhoMax Ω :=
  inv_pos.mpr (sq_pos_of_pos (tMin_pos hne hcomp))

theorem rhoMax_div_rhoMin_eq (Ω : Opens (TauCeti.UpperHalfSpace Em)) :
    rhoMax Ω / rhoMin Ω = tMax Ω ^ 2 / tMin Ω ^ 2 := by
  rw [rhoMax, rhoMin, inv_div_inv]

theorem rhoMin_eq_sInf {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    rhoMin Ω =
      sInf ((fun x : TauCeti.UpperHalfSpace Em ↦ (TauCeti.UpperHalfSpace.height x ^ 2)⁻¹) ''
        closure (Ω : Set (TauCeti.UpperHalfSpace Em))) := by
  have hcont : Continuous (fun x : TauCeti.UpperHalfSpace Em ↦
      (TauCeti.UpperHalfSpace.height x ^ 2)⁻¹) :=
    Continuous.inv₀ (contMDiff_height.continuous.pow 2) fun x ↦
      pow_ne_zero 2 (TauCeti.UpperHalfSpace.height_pos x).ne'
  have hbd : BddBelow ((fun x : TauCeti.UpperHalfSpace Em ↦
      (TauCeti.UpperHalfSpace.height x ^ 2)⁻¹) ''
        closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    (hcomp.image hcont).bddBelow
  have htmax_pos : 0 < tMax Ω := tMax_pos hne hcomp
  have himg_comp : IsCompact (TauCeti.UpperHalfSpace.height ''
      closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    hcomp.image contMDiff_height.continuous
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := himg_comp.sSup_mem (hne.closure.image _)
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne.closure.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle : TauCeti.UpperHalfSpace.height x ≤ tMax Ω := height_le_tMax_of_mem_closure hcomp hx
    have hsq : TauCeti.UpperHalfSpace.height x ^ 2 ≤ tMax Ω ^ 2 :=
      pow_le_pow_left₀ (TauCeti.UpperHalfSpace.height_pos x).le hle 2
    exact (inv_anti₀ (sq_pos_of_pos (TauCeti.UpperHalfSpace.height_pos x)) hsq)
  · rw [rhoMin, show tMax Ω = TauCeti.UpperHalfSpace.height x₀ from hx₀_eq.symm]
    exact csInf_le hbd (mem_image_of_mem _ hx₀)

theorem rhoMax_eq_sSup {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    rhoMax Ω =
      sSup ((fun x : TauCeti.UpperHalfSpace Em ↦ (TauCeti.UpperHalfSpace.height x ^ 2)⁻¹) ''
        closure (Ω : Set (TauCeti.UpperHalfSpace Em))) := by
  have hcont : Continuous (fun x : TauCeti.UpperHalfSpace Em ↦
      (TauCeti.UpperHalfSpace.height x ^ 2)⁻¹) :=
    Continuous.inv₀ (contMDiff_height.continuous.pow 2) fun x ↦
      pow_ne_zero 2 (TauCeti.UpperHalfSpace.height_pos x).ne'
  have hbd : BddAbove ((fun x : TauCeti.UpperHalfSpace Em ↦
      (TauCeti.UpperHalfSpace.height x ^ 2)⁻¹) ''
        closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    (hcomp.image hcont).bddAbove
  have htmin_pos : 0 < tMin Ω := tMin_pos hne hcomp
  have himg_comp : IsCompact (TauCeti.UpperHalfSpace.height ''
      closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    hcomp.image contMDiff_height.continuous
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := himg_comp.sInf_mem (hne.closure.image _)
  refine le_antisymm ?_ ?_
  · rw [rhoMax, show tMin Ω = TauCeti.UpperHalfSpace.height x₀ from hx₀_eq.symm]
    exact le_csSup hbd (mem_image_of_mem _ hx₀)
  · refine csSup_le (hne.closure.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle : tMin Ω ≤ TauCeti.UpperHalfSpace.height x := tMin_le_height_of_mem_closure hcomp hx
    have hsq : tMin Ω ^ 2 ≤ TauCeti.UpperHalfSpace.height x ^ 2 :=
      pow_le_pow_left₀ htmin_pos.le hle 2
    exact (inv_anti₀ (sq_pos_of_pos htmin_pos) hsq)

/-- Explicit positive Poincaré constant on a nonempty bounded open domain in `UpperHalfSpace Em`,
valid for all `m : ℕ` including `m = 0`. -/
def poincareConst (Ω : Opens (TauCeti.UpperHalfSpace Em)) : ℝ :=
  ((m : ℝ) ^ 2 / 4 + (Real.pi / (4 * Real.log (2 * tMax Ω / tMin Ω))) ^ 2)⁻¹

theorem poincareConst_pos {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    0 < poincareConst Ω := by
  have ht1 : 0 < tMin Ω := tMin_pos hne hcomp
  have ht12 : tMin Ω ≤ tMax Ω := tMin_le_tMax hne hcomp
  have hgt1 : 1 < 2 * tMax Ω / tMin Ω := by
    rw [one_lt_div ht1]
    linarith
  have hlog : 0 < Real.log (2 * tMax Ω / tMin Ω) := Real.log_pos hgt1
  have hc : 0 < Real.pi / (4 * Real.log (2 * tMax Ω / tMin Ω)) :=
    div_pos Real.pi_pos (mul_pos (by norm_num) hlog)
  have hsum : 0 < (m : ℝ) ^ 2 / 4 + (Real.pi / (4 * Real.log (2 * tMax Ω / tMin Ω))) ^ 2 := by
    positivity
  exact inv_pos.mpr hsum

end CompactnessAndExtrema

section PiconePoincareAndBarta

variable {m : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "Pm" => WithLp 2 (Em × ℝ)
local notation "Jm" => 𝓘(ℝ, Pm)

private lemma neg_integral_sq_div_mul_laplaceBeltrami_le_on
    {Ω : Opens (TauCeti.UpperHalfSpace Em)} (u : SmoothCompactSupport Jm Ω)
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    {v : TauCeti.UpperHalfSpace Em → ℝ} (hv : ContMDiff Jm 𝓘(ℝ) 2 v)
    (hv_pos : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), 0 < v x) :
    -∫ x, (u x ^ 2 / v x) * laplaceBeltrami Jm v x
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) ≤
      dirichletBilinForm Jm Ω u u := by
  let _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  let w : TauCeti.UpperHalfSpace Em → ℝ := fun x ↦ u x ^ 2 / v x
  have hsupp_sub : Function.support w ⊆ Function.support (u : TauCeti.UpperHalfSpace Em → ℝ) := by
    intro x hx hux
    exact hx (by simp [w, hux])
  have hts_sub : tsupport w ⊆ tsupport (u : TauCeti.UpperHalfSpace Em → ℝ) :=
    closure_mono hsupp_sub
  have hw_supp : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport.isCompact
      (hsupp_sub.trans (subset_tsupport _))
  have hw_c1 : ContMDiff Jm 𝓘(ℝ) 1 w := fun x ↦ by
    by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
    · have heq : w = fun y ↦ u y ^ 2 * (v y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
      rw [heq]
      exact ((u.contMDiff.of_le (by simp) x).pow 2).mul
        ((hv.of_le (by simp) x).inv₀ (hv_pos x hx).ne')
    · have hnot : x ∉ tsupport w := fun h ↦ hx (u.tsupport_subset (hts_sub h))
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hnot)
  have hgreen : ∫ x, w x * laplaceBeltrami Jm v x
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) =
      -∫ x, ⟪mgradient Jm w x, mgradient Jm v x⟫_ℝ
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) :=
    integral_mul_laplaceBeltrami hw_c1 hw_supp hv
  have hle_pt : ∀ x, ⟪mgradient Jm w x, mgradient Jm v x⟫_ℝ ≤
      ‖mgradient Jm (u : TauCeti.UpperHalfSpace Em → ℝ) x‖ ^ 2 := fun x ↦ by
    by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
    · have hpic := picone_pointwise_identity (I := Jm)
        ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero x)
        ((hv.of_le (by simp)).mdifferentiable one_ne_zero x) (hv_pos x hx).ne'
      have hsq : 0 ≤ ‖mgradient Jm (u : TauCeti.UpperHalfSpace Em → ℝ) x -
          (u x / v x) • mgradient Jm v x‖ ^ 2 := sq_nonneg _
      dsimp only [w]
      linarith
    · have hnot_u : x ∉ tsupport (u : TauCeti.UpperHalfSpace Em → ℝ) :=
        fun h ↦ hx (u.tsupport_subset h)
      have hnot_w : x ∉ tsupport w := fun h ↦ hnot_u (hts_sub h)
      rw [mgradient_eq_zero_of_notMem_tsupport Jm hnot_w,
        mgradient_eq_zero_of_notMem_tsupport Jm hnot_u, inner_zero_left, norm_zero,
        zero_pow two_ne_zero]
  have hint_lhs : Integrable (fun x ↦ ⟪mgradient Jm w x, mgradient Jm v x⟫_ℝ)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    (continuous_inner_mgradient hw_c1 (hv.of_le (by simp))).integrable_of_hasCompactSupport
      (hw_supp.inner_mgradient (I := Jm) (mgradient Jm v))
  have hint_rhs : Integrable (fun x ↦ ‖mgradient Jm (u : TauCeti.UpperHalfSpace Em → ℝ) x‖ ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_inner_mgradient_smoothCompact Jm u u
  have hint_le : ∫ x, ⟪mgradient Jm w x, mgradient Jm v x⟫_ℝ
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) ≤
      ∫ x, ‖mgradient Jm (u : TauCeti.UpperHalfSpace Em → ℝ) x‖ ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) :=
    integral_mono hint_lhs hint_rhs hle_pt
  rw [dirichletBilinForm_apply]
  simp_rw [real_inner_self_eq_norm_sq]
  dsimp only [w] at hgreen
  linarith

/-- Uniform Poincaré inequality on `SmoothCompactSupport Jm Ω` via localized Picone against
`stripBarrierFun m c (tMin Ω)`. -/
theorem poincare_smoothCompactSupport_uhs (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (u : SmoothCompactSupport Jm Ω) :
    massBilinForm Jm Ω u u ≤ poincareConst Ω * dirichletBilinForm Jm Ω u u := by
  let _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have ht1 : 0 < tMin Ω := tMin_pos hne hcomp
  have ht12 : tMin Ω ≤ tMax Ω := tMin_le_tMax hne hcomp
  let L : ℝ := Real.log (2 * tMax Ω / tMin Ω)
  have hgt1 : 1 < 2 * tMax Ω / tMin Ω := by rw [one_lt_div ht1]; linarith
  have hL : 0 < L := Real.log_pos hgt1
  let c : ℝ := Real.pi / (4 * L)
  have hc : 0 < c := div_pos Real.pi_pos (mul_pos (by norm_num) hL)
  let lam : ℝ := (m : ℝ) ^ 2 / 4 + c ^ 2
  have hlam : 0 < lam := by positivity
  let v : TauCeti.UpperHalfSpace Em → ℝ := stripBarrierFun m c (tMin Ω)
  have hv_c2 : ContMDiff Jm 𝓘(ℝ) 2 v :=
    (contMDiff_stripBarrierFun m c (tMin Ω) ht1).of_le (by simp)
  have hv_pos : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), 0 < v x := fun x hx ↦ by
    have hx_lo : tMin Ω ≤ TauCeti.UpperHalfSpace.height x := tMin_le_height hcomp hx
    have hx_hi : TauCeti.UpperHalfSpace.height x ≤ tMax Ω := height_le_tMax hcomp hx
    have hdiv_ge : 1 ≤ TauCeti.UpperHalfSpace.height x / tMin Ω := (one_le_div ht1).mpr hx_lo
    have hdiv_lt : TauCeti.UpperHalfSpace.height x / tMin Ω < 2 * tMax Ω / tMin Ω :=
      div_lt_div_of_pos_right (by linarith) ht1
    have hlog_nn : 0 ≤ Real.log (TauCeti.UpperHalfSpace.height x / tMin Ω) :=
      Real.log_nonneg hdiv_ge
    have hlog_lt : Real.log (TauCeti.UpperHalfSpace.height x / tMin Ω) < L :=
      Real.log_lt_log (by positivity) hdiv_lt
    have harg_lo : -(Real.pi / 2) < c * Real.log (TauCeti.UpperHalfSpace.height x / tMin Ω) := by
      have h0 : 0 ≤ c * Real.log (TauCeti.UpperHalfSpace.height x / tMin Ω) :=
        mul_nonneg hc.le hlog_nn
      linarith [Real.pi_pos]
    have harg_hi : c * Real.log (TauCeti.UpperHalfSpace.height x / tMin Ω) < Real.pi / 2 := by
      have hmul : c * Real.log (TauCeti.UpperHalfSpace.height x / tMin Ω) < c * L :=
        mul_lt_mul_of_pos_left hlog_lt hc
      have hcL : c * L = Real.pi / 4 := by
        dsimp only [c]
        field_simp [hL.ne']
      linarith [Real.pi_pos]
    dsimp only [v]
    rw [stripBarrierFun_apply]
    exact mul_pos (Real.rpow_pos_of_pos (TauCeti.UpperHalfSpace.height_pos x) _)
      (Real.cos_pos_of_mem_Ioo ⟨harg_lo, harg_hi⟩)
  have hpic := neg_integral_sq_div_mul_laplaceBeltrami_le_on u hv_c2 hv_pos
  have hint_eq : ∫ x, (u x ^ 2 / v x) * laplaceBeltrami Jm v x
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) =
      (-lam) * massBilinForm Jm Ω u u := by
    rw [massBilinForm_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show v = stripBarrierFun m c (tMin Ω) from rfl,
      laplaceBeltrami_stripBarrierFun m c (tMin Ω) ht1 x]
    by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
    · have hne0 : stripBarrierFun m c (tMin Ω) x ≠ 0 := (hv_pos x hx).ne'
      dsimp only [lam]
      field_simp [hne0]
    · have hu0 : u x = 0 := u.eq_zero_of_notMem hx
      rw [hu0]
      simp
  rw [hint_eq] at hpic
  have hmul_le : lam * massBilinForm Jm Ω u u ≤ dirichletBilinForm Jm Ω u u := by linarith
  have hpc_eq : poincareConst Ω = lam⁻¹ := rfl
  rw [hpc_eq, inv_mul_eq_div, le_div_iff₀ hlam]
  linarith

/-- Barta lower bound on `SmoothCompactSupport Jm Ω`:
`((m : ℝ) ^ 2 / 4) * ∫ u² dV ≤ ∫ ‖∇u‖² dV`. -/
theorem barta_smoothCompactSupport_uhs (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (u : SmoothCompactSupport Jm Ω) :
    ((m : ℝ) ^ 2 / 4) * massBilinForm Jm Ω u u ≤ dirichletBilinForm Jm Ω u u := by
  let _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hpic := neg_integral_sq_div_mul_laplaceBeltrami_le_on u
    ((contMDiff_bartaHeightFun m).of_le (by simp)) fun x _ ↦ bartaHeightFun_pos m x
  have hint_eq : ∫ x, (u x ^ 2 / bartaHeightFun m x) *
          laplaceBeltrami Jm (bartaHeightFun m) x
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) =
      (-((m : ℝ) ^ 2 / 4)) * massBilinForm Jm Ω u u := by
    rw [massBilinForm_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [laplaceBeltrami_bartaHeightFun]
    have hpos : bartaHeightFun m x ≠ 0 := (bartaHeightFun_pos m x).ne'
    field_simp [hpos]
  rw [hint_eq] at hpic
  linarith

/-- Barta / McKean lower bound on `SobolevH10 Jm Ω`:
`((m : ℝ) ^ 2 / 4) * massForm w w ≤ dirichletForm w w`. -/
theorem barta_massForm_le_dirichletForm (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (w : SobolevH10 Jm Ω) :
    ((m : ℝ) ^ 2 / 4) * SobolevH10.massForm w w ≤ SobolevH10.dirichletForm w w := by
  let _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  induction w using SobolevH10.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | h u =>
    simpa only [SobolevH10.massForm_ofSmoothCompact, SobolevH10.dirichletForm_ofSmoothCompact] using
      barta_smoothCompactSupport_uhs Ω u

/-- Barta / McKean lower bound on the principal Dirichlet eigenvalue of any nonempty open domain
`Ω ⊆ ℍ^{m+1}`: `m² / 4 ≤ dirichletEigenvalue Jm Ω 0`. -/
theorem barta_dirichletEigenvalue_zero_ge (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty) :
    (m : ℝ) ^ 2 / 4 ≤ dirichletEigenvalue Jm Ω 0 := by
  let _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hcf : ((dirichletBilinForm Jm Ω).courantFischerSet (massBilinForm Jm Ω) ⊤ 0).Nonempty :=
    courantFischerSet_zero_nonempty_of_nonempty hne
  rw [dirichletEigenvalue_eq_smooth hcf, LinearMap.BilinForm.courantFischer_def]
  refine le_csInf hcf ?_
  rintro r ⟨W, ⟨_, hFin, hDim⟩, rfl⟩
  obtain ⟨u, huW, hune⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hm_pos : 0 < massBilinForm Jm Ω u u := massBilinForm_isPosDefOn Ω u trivial hune
  have hray : (m : ℝ) ^ 2 / 4 ≤
      (dirichletBilinForm Jm Ω).rayleighQuotient (massBilinForm Jm Ω) u :=
    (LinearMap.BilinForm.le_rayleighQuotient_iff hm_pos).mpr
      (barta_smoothCompactSupport_uhs Ω u)
  have hbdd : BddAbove
      ((dirichletBilinForm Jm Ω).subspaceRayleighSet (massBilinForm Jm Ω) W) :=
    @LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _
      (dirichletBilinForm Jm Ω) (massBilinForm Jm Ω) W hFin
      ((massBilinForm_isPosDefOn Ω).mono le_top)
  exact hray.trans (le_csSup hbdd ⟨u, ⟨huW, hune⟩, rfl⟩)

end PiconePoincareAndBarta

end Papers.arxiv_2604_20343

end
