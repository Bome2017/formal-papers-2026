module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ge, "Unbounded mean convex domains in
   Euclidean space", arXiv:2605.16802, https://arxiv.org/abs/2605.16802. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Euclidean `C^2` Boundary Geometry, Curvature, and Submanifold Hessians

This module develops under standard Lean axioms the Euclidean `C^2` boundary geometry: local
`C^2` defining functions, `HasC2Boundary`, the intrinsic outward unit normal `outwardUnitNormal`,
the boundary tangent hyperplane `tangentSpace` and orthogonal projection `tangentialProj`, the
second fundamental form `secondFundForm`, unnormalized mean curvature `meanCurvature`, mean
convexity `IsMeanConvex`, and the intrinsic single and product submanifold Hessians.

## Main declarations

* `Papers.arxiv_2605_16802.IsLocalC2Defining`, `Papers.arxiv_2605_16802.HasC2Boundary`:
  local `C^2` defining functions and `C^2` boundary domains in `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2605_16802.outwardUnitNormal`, `Papers.arxiv_2605_16802.tangentSpace`,
  `Papers.arxiv_2605_16802.tangentialProj`:
  intrinsic outward unit normal, boundary tangent hyperplane, and orthogonal tangential projection.
* `Papers.arxiv_2605_16802.secondFundForm`, `Papers.arxiv_2605_16802.meanCurvature`,
  `Papers.arxiv_2605_16802.IsMeanConvex`:
  second fundamental form, unnormalized mean curvature, and mean convexity.
* `Papers.arxiv_2605_16802.submanifoldHessian`,
  `Papers.arxiv_2605_16802.prodSubmanifoldHessian`:
  intrinsic single and product submanifold Hessians on `frontier X`.

## Source correspondence

* `MC.tex` (`arXiv:2605.16802`):
  Section 0 (`\label{thm:Main}` standing `C^2` boundary, outward unit normal `ν`, and mean
  curvature `H`) and Section 1 (`\eqref{eq:H01}`–`\eqref{eq:H03}`, `(1.10)`–`(1.12)` submanifold
  Hessian identities).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16802

open Filter Metric Module Set Topology
open scoped ContDiff Gradient InnerProductSpace Pointwise

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Part 1: Local `C^2` Defining Functions and `HasC2Boundary` -/

/-- A function `φ` is a local `C^2` defining function for `X ⊆ ℝⁿ` on an open neighborhood `U` of
`x` if `φ` is `C^2` on `U`, `U ∩ X = {y ∈ U | φ y < 0}`, `U ∩ frontier X = {y ∈ U | φ y = 0}`,
and `gradient φ x ≠ 0`. -/
def IsLocalC2Defining {n : ℕ} (X U : Set Euc[n]) (φ : Euc[n] → ℝ) (x : Euc[n]) : Prop :=
  IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ X ↔ φ y < 0) ∧
    (∀ y ∈ U, y ∈ frontier X ↔ φ y = 0) ∧ gradient φ x ≠ 0

/-- Unfolding lemma for `IsLocalC2Defining`. -/
lemma isLocalC2Defining_def {n : ℕ} (X U : Set Euc[n]) (φ : Euc[n] → ℝ) (x : Euc[n]) :
    IsLocalC2Defining X U φ x =
      (IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ X ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier X ↔ φ y = 0) ∧ gradient φ x ≠ 0) := by rfl

/-- Characterization of `IsLocalC2Defining`. -/
@[simp, grind =]
lemma isLocalC2Defining_iff {n : ℕ} {X U : Set Euc[n]} {φ : Euc[n] → ℝ} {x : Euc[n]} :
    IsLocalC2Defining X U φ x ↔
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ X ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier X ↔ φ y = 0) ∧ gradient φ x ≠ 0 := by rfl

/-- An open subset `X ⊆ ℝⁿ` has `C^2` smooth boundary if every boundary point admits a local `C^2`
defining function. -/
def HasC2Boundary {n : ℕ} (X : Set Euc[n]) : Prop :=
  IsOpen X ∧ ∀ x ∈ frontier X, ∃ U φ, IsLocalC2Defining X U φ x

/-- Unfolding lemma for `HasC2Boundary`. -/
lemma hasC2Boundary_def {n : ℕ} (X : Set Euc[n]) :
    HasC2Boundary X = (IsOpen X ∧ ∀ x ∈ frontier X, ∃ U φ, IsLocalC2Defining X U φ x) := by rfl

/-- Characterization of `HasC2Boundary`. -/
@[simp, grind =]
lemma hasC2Boundary_iff {n : ℕ} {X : Set Euc[n]} :
    HasC2Boundary X ↔ IsOpen X ∧ ∀ x ∈ frontier X, ∃ U φ, IsLocalC2Defining X U φ x := by rfl

/-- A set satisfying `HasC2Boundary` is open. -/
theorem HasC2Boundary.isOpen {n : ℕ} {X : Set Euc[n]} (hX : HasC2Boundary X) : IsOpen X :=
  hX.1

/-- Convenience constructor for `IsLocalC2Defining`: for an open set `X`, if `φ` is `C^2` on an
open neighborhood `U` of `x` with `U ∩ X = {y ∈ U | φ y < 0}`, nonvanishing gradient along
`{y ∈ U | φ y = 0}`, and `gradient φ x ≠ 0`, then `{y ∈ U | φ y = 0} = U ∩ frontier X` holds
automatically. -/
theorem isLocalC2Defining_of_lt {n : ℕ} {X U : Set Euc[n]} {φ : Euc[n] → ℝ} {x : Euc[n]}
    (hX : IsOpen X) (hU : IsOpen U) (hxU : x ∈ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hlt : ∀ y ∈ U, y ∈ X ↔ φ y < 0) (hreg : ∀ y ∈ U, φ y = 0 → gradient φ y ≠ 0)
    (hgx : gradient φ x ≠ 0) :
    IsLocalC2Defining X U φ x := by
  refine ⟨hU, hxU, hφ, hlt, fun y hyU ↦ ⟨fun hyfr ↦ ?_, fun hy0 ↦ ?_⟩, hgx⟩
  · rcases lt_trichotomy (φ y) 0 with hneg | hzero | hpos
    · exact absurd (hX.interior_eq.symm ▸ (hlt y hyU).mpr hneg) hyfr.2
    · exact hzero
    · have hop : IsOpen {z ∈ U | 0 < φ z} :=
        hφ.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
      rcases (_root_.mem_closure_iff.mp hyfr.1) _ hop ⟨hyU, hpos⟩ with ⟨z, ⟨hzU, hzpos⟩, hzX⟩
      linarith [(hlt z hzU).mp hzX]
  · refine ⟨mem_closure_iff_nhds.mpr fun V hV ↦ ?_, ?_⟩
    · let g := gradient φ y
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (hreg y hyU hy0)
      let σ : ℝ → Euc[n] := fun t ↦ y - t • g
      have hσ0 : σ 0 = y := by simp [σ]
      have hσd : HasDerivAt σ (-g) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const g).const_sub y).congr_deriv (by simp)
      have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ g) (σ 0) :=
        hσ0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp
          (((hφ.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by norm_num)).hasGradientAt)
      have hd_comp : HasDerivAt (φ ∘ σ) (-‖g‖ ^ 2) 0 :=
        (hfd.comp_hasDerivAt 0 hσd).congr_deriv (by
          rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq])
      have htend :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd_comp.hasDerivWithinAt
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          slope (φ ∘ σ) 0 t < 0 ∧ (0 : ℝ) < t ∧ σ t ∈ U ∧ σ t ∈ V := by
        filter_upwards [htend.eventually (gt_mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos hg_pos))),
          self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU.mem_nhds hyU)),
          nhdsWithin_le_nhds (hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hV))]
          with t htsl htpos htU htV
        exact ⟨htsl, htpos, htU, htV⟩
      rcases hev.exists with ⟨t, htsl, htpos, htU, htV⟩
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hσ0, hy0, sub_zero, sub_zero,
        div_lt_iff₀ htpos, zero_mul] at htsl
      exact ⟨σ t, htV, (hlt (σ t) htU).mpr htsl⟩
    · rw [hX.interior_eq]; exact fun hyX ↦ by linarith [(hlt y hyU).mp hyX]

/-! ### Part 2: Outward Unit Normal, Tangent Space, and Tangential Projection -/

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma contDiffOn_gradient_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {φ : E → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) : ContDiffOn ℝ 1 (gradient φ) U :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (hφ.fderiv_of_isOpen hU (by norm_num))

private lemma contDiffOn_unitGrad_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {φ : E → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) :
    IsOpen {y ∈ U | gradient φ y ≠ 0} ∧
      ContDiffOn ℝ 1 (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) {y ∈ U | gradient φ y ≠ 0} := by
  have hg : ContDiffOn ℝ 1 (gradient φ) U := contDiffOn_gradient_of_isOpen hU hφ
  have hgW : ContDiffOn ℝ 1 (gradient φ) {y ∈ U | gradient φ y ≠ 0} := hg.mono fun _ h ↦ h.1
  exact ⟨hg.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton,
    ((hgW.norm ℝ fun _ hy ↦ hy.2).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy.2).smul hgW⟩

private lemma exists_frontier_curve_tangent {n : ℕ} {X U : Set Euc[n]} {x v : Euc[n]}
    {φ : Euc[n] → ℝ} (hxfr : x ∈ frontier X) (hdef : IsLocalC2Defining X U φ x)
    (horth : ⟪gradient φ x, v⟫_ℝ = 0) :
    ∃ γ : ℝ → Euc[n], γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ frontier X) ∧ HasDerivAt γ v 0 := by
  rcases hdef with ⟨hU, hxU, hφcd, -, hφfr, hg_ne⟩
  let g := gradient φ x
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let u := ‖g‖⁻¹ • g
  have hu_norm : ‖u‖ = 1 := norm_inv_norm_smul hg_ne
  have hgu : ⟪g, u⟫_ℝ = ‖g‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hg_pos.ne']
  have hφx : φ x = 0 := (hφfr x hxU).mp hxfr
  have hlo := hasGradientAt_iff_isLittleO_nhds_zero.mp
    (((hφcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasGradientAt)
  let c₀ : ℝ := (‖v‖ + 1) / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hvc_pos : 0 < ‖v‖ + c₀ := by positivity
  rcases Metric.isOpen_iff.mp hU x hxU with ⟨δU, hδU, hballU⟩
  rcases Metric.mem_nhds_iff.mp (hlo.def (by positivity : 0 < ‖g‖ / 4)) with ⟨δ₀, hδ₀, hδ₀_lo⟩
  let r₀ : ℝ := min δU δ₀ / (‖v‖ + c₀)
  have hr₀ : 0 < r₀ := div_pos (lt_min hδU hδ₀) hvc_pos
  have hnorm_le : ∀ t s : ℝ, |s| ≤ c₀ * |t| → ‖t • v + s • u‖ ≤ (‖v‖ + c₀) * |t| := fun t s hs ↦
    (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]; linarith)
  have hrem_of : ∀ {ε δ : ℝ}, 0 ≤ ε →
      ball 0 δ ⊆ {h | ‖φ (x + h) - φ x - ⟪g, h⟫_ℝ‖ ≤ ε * ‖h‖} →
      ∀ {t s : ℝ}, |s| ≤ c₀ * |t| → (‖v‖ + c₀) * |t| < δ →
      |φ (x + (t • v + s • u)) - s * ‖g‖| ≤ ε * ((‖v‖ + c₀) * |t|) :=
    fun {ε δ} hε hδ_lo {t s} hs htδ ↦ by
      have hh : t • v + s • u ∈ ball 0 δ := by
        rw [mem_ball, dist_zero_right]; exact (hnorm_le t s hs).trans_lt htδ
      have hb : ‖φ (x + (t • v + s • u)) - φ x - ⟪g, t • v + s • u⟫_ℝ‖ ≤
        ε * ‖t • v + s • u‖ := hδ_lo hh
      rw [hφx, sub_zero, inner_add_right, real_inner_smul_right, horth, mul_zero, zero_add,
        real_inner_smul_right, hgu, Real.norm_eq_abs] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (hnorm_le t s hs) hε)
  have hex : ∀ t : ℝ, 0 < |t| ∧ |t| < r₀ →
      ∃ s ∈ Icc (-(c₀ * |t|)) (c₀ * |t|), φ (x + (t • v + s • u)) = 0 := fun t ⟨ht0, htr⟩ ↦ by
    have hlt_min : (‖v‖ + c₀) * |t| < min δU δ₀ := by rwa [lt_div_iff₀' hvc_pos] at htr
    have hmemU : ∀ s ∈ Icc (-(c₀ * |t|)) (c₀ * |t|), x + (t • v + s • u) ∈ U := fun s hs ↦
      hballU (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (hnorm_le t s (abs_le.mpr hs)).trans_lt (hlt_min.trans_le (min_le_left _ _)))
    let ψ : ℝ → ℝ := fun s ↦ φ (x + (t • v + s • u))
    have hrem : ∀ s : ℝ, |s| ≤ c₀ * |t| → |ψ s - s * ‖g‖| ≤ (‖g‖ / 4) * ((‖v‖ + c₀) * |t|) :=
      fun _ hs ↦ hrem_of (by positivity) hδ₀_lo hs (hlt_min.trans_le (min_le_right _ _))
    have hgap : (‖g‖ / 4) * ((‖v‖ + c₀) * |t|) < c₀ * |t| * ‖g‖ := by
      have h1 : (‖v‖ + c₀) / 4 < c₀ := by dsimp [c₀]; linarith [norm_nonneg v]
      linarith [mul_lt_mul_of_pos_right h1 (mul_pos ht0 hg_pos)]
    have hle_l : ψ (-(c₀ * |t|)) ≤ 0 := by
      have h := (abs_le.mp (hrem (-(c₀ * |t|))
        (by rw [abs_neg, abs_of_pos (mul_pos hc₀_pos ht0)]))).2
      rw [neg_mul, sub_neg_eq_add] at h; linarith
    have hle_r : 0 ≤ ψ (c₀ * |t|) := by
      have h := (abs_le.mp (hrem (c₀ * |t|) (by rw [abs_of_pos (mul_pos hc₀_pos ht0)]))).1
      linarith
    exact intermediate_value_Icc (by linarith [mul_pos hc₀_pos ht0])
      (hφcd.continuousOn.comp (continuous_const.add
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn hmemU)
      ⟨hle_l, hle_r⟩
  classical
  let σ : ℝ → ℝ := fun t ↦ if ht : 0 < |t| ∧ |t| < r₀ then Classical.choose (hex t ht) else 0
  let γ : ℝ → Euc[n] := fun t ↦ x + (t • v + σ t • u)
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hγ0 : γ 0 = x := by simp [γ, hσ0]
  have hσ_le : ∀ t, |t| < r₀ → |σ t| ≤ c₀ * |t| := fun t htr ↦ by
    by_cases ht0 : t = 0
    · simp [ht0, hσ0]
    · have ht : 0 < |t| ∧ |t| < r₀ := ⟨abs_pos.mpr ht0, htr⟩
      simp only [σ, ht]; exact abs_le.mpr (Classical.choose_spec (hex t ht)).1
  have hγ_fr : ∀ t, |t| < r₀ → γ t ∈ U ∧ γ t ∈ frontier X := fun t htr ↦ by
    by_cases ht0 : t = 0
    · simpa [ht0, hγ0] using ⟨hxU, hxfr⟩
    · have ht : 0 < |t| ∧ |t| < r₀ := ⟨abs_pos.mpr ht0, htr⟩
      have hlt_min : (‖v‖ + c₀) * |t| < min δU δ₀ := by rwa [lt_div_iff₀' hvc_pos] at htr
      have hU_t : γ t ∈ U := hballU (by
        rw [mem_ball, dist_eq_norm]; simpa [γ] using
          (hnorm_le t (σ t) (hσ_le t htr)).trans_lt (hlt_min.trans_le (min_le_left _ _)))
      have hφ0 : φ (γ t) = 0 := by
        simp only [γ, σ, ht]; exact (Classical.choose_spec (hex t ht)).2
      exact ⟨hU_t, (hφfr (γ t) hU_t).mpr hφ0⟩
  have hσ_d : HasDerivAt σ 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    let η : ℝ := ε * ‖g‖ / (‖v‖ + c₀)
    rcases Metric.mem_nhds_iff.mp (hlo.def (by positivity : 0 < η)) with ⟨δ₁, hδ₁, hδ₁_lo⟩
    filter_upwards [ball_mem_nhds (0 : ℝ) (lt_min hr₀ (div_pos hδ₁ hvc_pos))] with t ht
    rw [mem_ball, Real.dist_eq, sub_zero] at ht
    have htr : |t| < r₀ := ht.trans_le (min_le_left _ _)
    have htδ₁ : (‖v‖ + c₀) * |t| < δ₁ := (lt_div_iff₀' hvc_pos).mp (ht.trans_le (min_le_right _ _))
    have hb := hrem_of (by positivity) hδ₁_lo (hσ_le t htr) htδ₁
    rw [(hφfr (γ t) (hγ_fr t htr).1).mp (hγ_fr t htr).2, zero_sub, abs_neg, abs_mul,
      abs_of_pos hg_pos] at hb
    simp only [zero_add, hσ0, sub_zero, smul_zero, Real.norm_eq_abs]
    have hb' : |σ t| * ‖g‖ ≤ (ε * ‖g‖) * |t| :=
      hb.trans_eq (by dsimp [η]; field_simp [hvc_pos.ne'])
    exact le_of_mul_le_mul_right (by linarith) hg_pos
  refine ⟨γ, hγ0, ?_, ((((hasDerivAt_id (0 : ℝ)).smul_const v).fun_add
    (hσ_d.smul_const u)).const_add x).congr_deriv (by simp)⟩
  filter_upwards [ball_mem_nhds (0 : ℝ) hr₀] with t ht
  rw [mem_ball, Real.dist_eq, sub_zero] at ht; exact (hγ_fr t ht).2

private lemma unitGrad_unique_at_frontier {n : ℕ} {X U₁ U₂ : Set Euc[n]} {x : Euc[n]}
    {φ₁ φ₂ : Euc[n] → ℝ} (hx : x ∈ frontier X) (hdef₁ : IsLocalC2Defining X U₁ φ₁ x)
    (hdef₂ : IsLocalC2Defining X U₂ φ₂ x) :
    ‖gradient φ₁ x‖⁻¹ • gradient φ₁ x = ‖gradient φ₂ x‖⁻¹ • gradient φ₂ x := by
  rcases hdef₁ with ⟨hU₁, hxU₁, hφ₁cd, hφ₁X, hφ₁fr, hg₁⟩
  rcases hdef₂ with ⟨hU₂, hxU₂, hφ₂cd, hφ₂X, hφ₂fr, hg₂⟩
  have hg₁_pos : 0 < ‖gradient φ₁ x‖ := norm_pos_iff.mpr hg₁
  let u₁ := ‖gradient φ₁ x‖⁻¹ • gradient φ₁ x
  have hu₁_norm : ‖u₁‖ = 1 := norm_inv_norm_smul hg₁
  have hfd₁ : HasGradientAt φ₁ (gradient φ₁ x) x :=
    ((hφ₁cd.contDiffAt (hU₁.mem_nhds hxU₁)).differentiableAt (by norm_num)).hasGradientAt
  have hfd₂ : HasGradientAt φ₂ (gradient φ₂ x) x :=
    ((hφ₂cd.contDiffAt (hU₂.mem_nhds hxU₂)).differentiableAt (by norm_num)).hasGradientAt
  have hφ₂le : ∀ y ∈ U₂, y ∈ closure X → φ₂ y ≤ 0 := fun y hyU₂ hycl ↦ by
    by_cases hyi : y ∈ interior X
    · exact ((hφ₂X y hyU₂).mp (interior_subset hyi)).le
    · exact ((hφ₂fr y hyU₂).mp ⟨hycl, hyi⟩).le
  have horth : ∀ v, ⟪gradient φ₁ x, v⟫_ℝ = 0 → ⟪gradient φ₂ x, v⟫_ℝ = 0 := fun v hv ↦ by
    rcases exists_frontier_curve_tangent hx ⟨hU₁, hxU₁, hφ₁cd, hφ₁X, hφ₁fr, hg₁⟩ hv with
      ⟨γ, hγ0, hγfr, hγd⟩
    have hfd₂' : HasFDerivAt φ₂ (InnerProductSpace.toDual ℝ _ (gradient φ₂ x)) (γ 0) := by
      rw [hγ0]; exact hasGradientAt_iff_hasFDerivAt.mp hfd₂
    have hmax : IsLocalMax (φ₂ ∘ γ) 0 := by
      filter_upwards [hγfr, hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU₂.mem_nhds hxU₂)]
        with t htfr htU₂
      simpa [Function.comp_apply, hγ0, (hφ₂fr x hxU₂).mp hx] using
        hφ₂le (γ t) htU₂ (frontier_subset_closure htfr)
    exact hmax.hasDerivAt_eq_zero
      ((hfd₂'.comp_hasDerivAt 0 hγd).congr_deriv InnerProductSpace.toDual_apply_apply)
  let α : ℝ := ⟪gradient φ₂ x, u₁⟫_ℝ
  have hg₂_eq : gradient φ₂ x = α • u₁ := by
    let w := gradient φ₂ x - α • u₁
    have huw : ⟪u₁, w⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₁_norm, one_pow,
        mul_one, real_inner_comm]
      exact sub_self _
    have hgw := horth w ((mul_eq_zero.mp
      (real_inner_smul_left (gradient φ₁ x) w ‖gradient φ₁ x‖⁻¹ ▸ huw)).resolve_left
        (inv_ne_zero hg₁_pos.ne'))
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
      (by rw [inner_sub_left, hgw, real_inner_smul_left, huw]; simp))
  have hα_nonneg : 0 ≤ α := by
    let σ : ℝ → Euc[n] := fun t ↦ x - t • u₁
    have hσ0 : σ 0 = x := by simp [σ]
    have hσd : HasDerivAt σ (-u₁) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const u₁).const_sub x).congr_deriv (by simp)
    have hlim : ∀ {ψ : Euc[n] → ℝ} {w : Euc[n]}, HasGradientAt ψ w x →
        Filter.Tendsto (slope (ψ ∘ σ) 0) (𝓝[>] 0) (𝓝 (-⟪w, u₁⟫_ℝ)) := fun {ψ w} hw ↦ by
      have hfd : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ w) (σ 0) :=
        hσ0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hw
      exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        ((hfd.comp_hasDerivAt 0 hσd).congr_deriv
          (by rw [InnerProductSpace.toDual_apply_apply, inner_neg_right])).hasDerivWithinAt
    have htend₁ := hlim hfd₁
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hg₁_pos.ne']
      at htend₁
    have hφ₁0 : φ₁ (σ 0) = 0 := hσ0.symm ▸ (hφ₁fr x hxU₁).mp hx
    have hφ₂0 : φ₂ (σ 0) = 0 := hσ0.symm ▸ (hφ₂fr x hxU₂).mp hx
    have hev₂ : ∀ᶠ t in 𝓝[>] 0, slope (φ₂ ∘ σ) 0 t ≤ 0 := by
      filter_upwards [htend₁.eventually (gt_mem_nhds (neg_lt_zero.mpr hg₁_pos)),
        self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU₁.mem_nhds hxU₁)),
        nhdsWithin_le_nhds (hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU₂.mem_nhds hxU₂))]
        with t hlt₁ htpos htU₁ htU₂
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hφ₁0, sub_zero, sub_zero,
        div_lt_iff₀ htpos, zero_mul] at hlt₁
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hφ₂0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg
        (hφ₂le (σ t) htU₂ (subset_closure ((hφ₁X (σ t) htU₁).mpr hlt₁))) htpos.le
    linarith [le_of_tendsto (hlim hfd₂) hev₂]
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg fun h0 ↦ hg₂ (by simp [hg₂_eq, ← h0])
  rw [hg₂_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, hu₁_norm, mul_one,
    smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]

/-- The intrinsic outward unit normal of `X ⊆ ℝⁿ` at `x`: when `x ∈ frontier X` admits a local
`C^2` defining function `φ`, this equals `‖gradient φ x‖⁻¹ • gradient φ x` (independently of the
choice of `(U, φ)`), and equals `0` otherwise. -/
noncomputable def outwardUnitNormal {n : ℕ} (X : Set Euc[n]) (x : Euc[n]) : Euc[n] := by
  classical
  exact if h : x ∈ frontier X ∧ ∃ U φ, IsLocalC2Defining X U φ x then
    let φ := Classical.choose (Classical.choose_spec h.2)
    ‖gradient φ x‖⁻¹ • gradient φ x
  else 0

/-- Outside `frontier X`, `outwardUnitNormal X x` vanishes. -/
@[simp]
theorem outwardUnitNormal_of_notMem_frontier {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hx : x ∉ frontier X) : outwardUnitNormal X x = 0 := by
  classical
  simp [outwardUnitNormal, hx]

/-- At any boundary point `x ∈ frontier X`, `outwardUnitNormal X x` equals the normalized gradient
of any local `C^2` defining function `φ` at `x`. -/
theorem outwardUnitNormal_eq_unitGrad {n : ℕ} {X U : Set Euc[n]} {φ : Euc[n] → ℝ} {x : Euc[n]}
    (hx : x ∈ frontier X) (hdef : IsLocalC2Defining X U φ x) :
    outwardUnitNormal X x = ‖gradient φ x‖⁻¹ • gradient φ x := by
  classical
  have hex : x ∈ frontier X ∧ ∃ U' φ', IsLocalC2Defining X U' φ' x := ⟨hx, U, φ, hdef⟩
  simp only [outwardUnitNormal, hex]
  exact unitGrad_unique_at_frontier hx
    (Classical.choose_spec (Classical.choose_spec hex.2)) hdef

/-- For a `C^2` boundary domain `X`, `outwardUnitNormal X x` has unit norm on `frontier X`. -/
theorem norm_outwardUnitNormal {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hX : HasC2Boundary X) (hx : x ∈ frontier X) :
    ‖outwardUnitNormal X x‖ = 1 := by
  rcases hX.2 x hx with ⟨U, φ, hdef⟩
  rw [outwardUnitNormal_eq_unitGrad hx hdef]
  exact norm_inv_norm_smul hdef.2.2.2.2.2

/-- For a `C^2` boundary domain `X`, `outwardUnitNormal X x` is nonzero on `frontier X`. -/
theorem outwardUnitNormal_ne_zero {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hX : HasC2Boundary X) (hx : x ∈ frontier X) :
    outwardUnitNormal X x ≠ 0 := by
  intro h0
  have h1 := norm_outwardUnitNormal hX hx
  simp [h0] at h1

/-- Around every boundary point `x ∈ frontier X` of a `C^2` boundary domain `X`, there exists a
local `C^1` unit vector field `νExt` on an open neighborhood `W` of `x` extending
`outwardUnitNormal X` along `W ∩ frontier X`. -/
theorem exists_outwardUnitNormal_extension {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hX : HasC2Boundary X) (hx : x ∈ frontier X) :
    ∃ W νExt, IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ 1 νExt W ∧
      (∀ y ∈ W, ‖νExt y‖ = 1) ∧ ∀ y ∈ W ∩ frontier X, νExt y = outwardUnitNormal X y := by
  rcases hX.2 x hx with ⟨U, φ, hU, hxU, hφcd, hφX, hφfr, hgx⟩
  rcases contDiffOn_unitGrad_of_isOpen hU hφcd with ⟨hWopen, hνcd⟩
  refine ⟨{y ∈ U | gradient φ y ≠ 0}, fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y,
    hWopen, ⟨hxU, hgx⟩, hνcd, fun y hy ↦ norm_inv_norm_smul hy.2, fun y ⟨hyW, hyfr⟩ ↦ ?_⟩
  exact (outwardUnitNormal_eq_unitGrad hyfr ⟨hU, hyW.1, hφcd, hφX, hφfr, hyW.2⟩).symm

/-- The tangent space `T_x(∂X)` to the boundary of `X` at `x`, defined as the orthogonal complement
of `outwardUnitNormal X x` in `ℝⁿ`. -/
noncomputable def tangentSpace {n : ℕ} (X : Set Euc[n]) (x : Euc[n]) : Submodule ℝ Euc[n] :=
  (ℝ ∙ outwardUnitNormal X x)ᗮ

/-- Unfolding lemma for `tangentSpace`. -/
lemma tangentSpace_def {n : ℕ} (X : Set Euc[n]) (x : Euc[n]) :
    tangentSpace X x = (ℝ ∙ outwardUnitNormal X x)ᗮ := by rfl

/-- Membership in `tangentSpace X x` is orthogonality to `outwardUnitNormal X x`. -/
@[simp, grind =]
lemma mem_tangentSpace_iff {n : ℕ} {X : Set Euc[n]} {x v : Euc[n]} :
    v ∈ tangentSpace X x ↔ ⟪outwardUnitNormal X x, v⟫_ℝ = 0 := by
  rw [tangentSpace, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Orthogonal projection `v ↦ v - ⟪ν_x, v⟫ ν_x` onto `tangentSpace X x` as a continuous linear
map on `ℝⁿ`. -/
noncomputable def tangentialProj {n : ℕ} (X : Set Euc[n]) (x : Euc[n]) : Euc[n] →L[ℝ] Euc[n] :=
  ContinuousLinearMap.id ℝ Euc[n] -
    (innerSL ℝ (outwardUnitNormal X x)).smulRight (outwardUnitNormal X x)

/-- Unfolding lemma for `tangentialProj`. -/
lemma tangentialProj_def {n : ℕ} (X : Set Euc[n]) (x : Euc[n]) :
    tangentialProj X x =
      ContinuousLinearMap.id ℝ Euc[n] -
        (innerSL ℝ (outwardUnitNormal X x)).smulRight (outwardUnitNormal X x) := by rfl

/-- Evaluation formula for `tangentialProj`. -/
@[simp, grind =]
lemma tangentialProj_apply {n : ℕ} (X : Set Euc[n]) (x v : Euc[n]) :
    tangentialProj X x v = v - ⟪outwardUnitNormal X x, v⟫_ℝ • outwardUnitNormal X x := by
  simp [tangentialProj]

/-- At any boundary point `x ∈ frontier X` of a `C^2` boundary domain, `tangentialProj X x v` lies
in `tangentSpace X x`. -/
theorem tangentialProj_mem_tangentSpace {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hX : HasC2Boundary X) (hx : x ∈ frontier X) (v : Euc[n]) :
    tangentialProj X x v ∈ tangentSpace X x := by
  rw [mem_tangentSpace_iff, tangentialProj_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_outwardUnitNormal hX hx, one_pow, mul_one, sub_self]

/-- Any vector `v ∈ tangentSpace X x` is fixed by `tangentialProj X x`. -/
theorem tangentialProj_eq_self_of_mem_tangentSpace {n : ℕ} {X : Set Euc[n]} {x v : Euc[n]}
    (hv : v ∈ tangentSpace X x) :
    tangentialProj X x v = v := by
  rw [tangentialProj_apply, mem_tangentSpace_iff.mp hv, zero_smul, sub_zero]

/-- Orthogonal Pythagorean decomposition `‖v‖² = ‖tangentialProj X x v‖² + ⟪v, ν_x⟫²` at any
boundary point `x ∈ frontier X`. -/
theorem norm_sq_eq_norm_sq_tangentialProj_add_inner_sq {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hX : HasC2Boundary X) (hx : x ∈ frontier X) (v : Euc[n]) :
    ‖v‖ ^ 2 = ‖tangentialProj X x v‖ ^ 2 + ⟪v, outwardUnitNormal X x⟫_ℝ ^ 2 := by
  have hdecomp : v = tangentialProj X x v + ⟪outwardUnitNormal X x, v⟫_ℝ • outwardUnitNormal X x :=
    by simp [tangentialProj_apply]
  have horth : ⟪tangentialProj X x v, ⟪outwardUnitNormal X x, v⟫_ℝ • outwardUnitNormal X x⟫_ℝ = 0 :=
    by
      rw [real_inner_smul_right, real_inner_comm (outwardUnitNormal X x),
        mem_tangentSpace_iff.mp (tangentialProj_mem_tangentSpace hX hx v), mul_zero]
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
    norm_outwardUnitNormal hX hx, mul_one, sq_abs, real_inner_comm]

/-- At any boundary point `x ∈ frontier X`, `‖tangentialProj X x v‖ ≤ ‖v‖`. -/
theorem norm_tangentialProj_le {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hX : HasC2Boundary X) (hx : x ∈ frontier X) (v : Euc[n]) :
    ‖tangentialProj X x v‖ ≤ ‖v‖ := by
  have hsq := norm_sq_eq_norm_sq_tangentialProj_add_inner_sq hX hx v
  have hle : ‖tangentialProj X x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg ⟪v, outwardUnitNormal X x⟫_ℝ]
  nlinarith [norm_nonneg (tangentialProj X x v), norm_nonneg v]

/-- For `n ≥ 1`, `tangentSpace X x` at any boundary point `x ∈ frontier X` has dimension `n - 1`. -/
theorem finrank_tangentSpace {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hX : HasC2Boundary X) (hx : x ∈ frontier X) (hn : 1 ≤ n) :
    Module.finrank ℝ (tangentSpace X x) = n - 1 := by
  have h := (ℝ ∙ outwardUnitNormal X x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (outwardUnitNormal_ne_zero hX hx), finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ (ℝ ∙ outwardUnitNormal X x)ᗮ = n - 1
  omega

/-! ### Part 3: Second Fundamental Form, Mean Curvature, Mean Convexity, and Submanifold Hessians -/

private lemma fderiv_ext_eq_on_tangentSpace {n : ℕ} {X U W₁ W₂ : Set Euc[n]} {x u : Euc[n]}
    {φ : Euc[n] → ℝ} {νExt₁ νExt₂ : Euc[n] → Euc[n]} (hx : x ∈ frontier X)
    (hdef : IsLocalC2Defining X U φ x)
    (hW₁ : IsOpen W₁) (hxW₁ : x ∈ W₁) (hcd₁ : ContDiffOn ℝ 1 νExt₁ W₁)
    (hag₁ : ∀ y ∈ W₁ ∩ frontier X, νExt₁ y = outwardUnitNormal X y)
    (hW₂ : IsOpen W₂) (hxW₂ : x ∈ W₂) (hcd₂ : ContDiffOn ℝ 1 νExt₂ W₂)
    (hag₂ : ∀ y ∈ W₂ ∩ frontier X, νExt₂ y = outwardUnitNormal X y)
    (hu : u ∈ tangentSpace X x) :
    fderiv ℝ νExt₁ x u = fderiv ℝ νExt₂ x u := by
  have hνeq := outwardUnitNormal_eq_unitGrad hx hdef
  have hu_orth : ⟪outwardUnitNormal X x, u⟫_ℝ = 0 := mem_tangentSpace_iff.mp hu
  have hu_g : ⟪gradient φ x, u⟫_ℝ = 0 :=
    (mul_eq_zero.mp (by rwa [hνeq, real_inner_smul_left] at hu_orth)).resolve_left
      (inv_ne_zero (norm_pos_iff.mpr hdef.2.2.2.2.2).ne')
  rcases exists_frontier_curve_tangent hx hdef hu_g with ⟨γ, hγ0, hγfr, hγd⟩
  have hd₁ : HasFDerivAt νExt₁ (fderiv ℝ νExt₁ x) (γ 0) :=
    hγ0.symm ▸ ((hcd₁.contDiffAt (hW₁.mem_nhds hxW₁)).differentiableAt one_ne_zero).hasFDerivAt
  have hd₂ : HasFDerivAt νExt₂ (fderiv ℝ νExt₂ x) (γ 0) :=
    hγ0.symm ▸ ((hcd₂.contDiffAt (hW₂.mem_nhds hxW₂)).differentiableAt one_ne_zero).hasFDerivAt
  have hev : (νExt₁ ∘ γ) =ᶠ[𝓝 0] (νExt₂ ∘ γ) := by
    filter_upwards [hγfr, hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hW₁.mem_nhds hxW₁),
      hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hW₂.mem_nhds hxW₂)] with t htfr htW₁ htW₂
    exact (hag₁ (γ t) ⟨htW₁, htfr⟩).trans (hag₂ (γ t) ⟨htW₂, htfr⟩).symm
  exact (hd₁.comp_hasDerivAt 0 hγd).unique ((hd₂.comp_hasDerivAt 0 hγd).congr_of_eventuallyEq hev)

private lemma inner_fderiv_unitGrad_eq_hessian {n : ℕ} {X U : Set Euc[n]} {φ : Euc[n] → ℝ}
    {x u v : Euc[n]} (hx : x ∈ frontier X) (hdef : IsLocalC2Defining X U φ x)
    (hv : v ∈ tangentSpace X x) :
    ⟪fderiv ℝ (fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y) x u, v⟫_ℝ =
      ‖gradient φ x‖⁻¹ * fderiv ℝ (fderiv ℝ φ) x u v := by
  rcases hdef with ⟨hU, hxU, hφcd, hφX, hφfr, hgx⟩
  have hdef' : IsLocalC2Defining X U φ x := ⟨hU, hxU, hφcd, hφX, hφfr, hgx⟩
  have hνeq := outwardUnitNormal_eq_unitGrad hx hdef'
  have hg_pos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hgx
  have hgv : ⟪gradient φ x, v⟫_ℝ = 0 := by
    have hv_orth : ⟪outwardUnitNormal X x, v⟫_ℝ = 0 := mem_tangentSpace_iff.mp hv
    exact (mul_eq_zero.mp (by rwa [hνeq, real_inner_smul_left] at hv_orth)).resolve_left
      (inv_ne_zero hg_pos.ne')
  have hg_diff : DifferentiableAt ℝ (gradient φ) x :=
    ((contDiffOn_gradient_of_isOpen hU hφcd).contDiffAt (hU.mem_nhds hxU)).differentiableAt
      one_ne_zero
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ ‖gradient φ y‖⁻¹) x :=
    (hg_diff.norm ℝ hgx).inv (norm_ne_zero_iff.mpr hgx)
  let ν₀ : Euc[n] → Euc[n] := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
  have hfd_ν₀ : HasFDerivAt ν₀
      ((fderiv ℝ (fun y ↦ ‖gradient φ y‖⁻¹) x).smulRight (gradient φ x) +
        ‖gradient φ x‖⁻¹ • fderiv ℝ (gradient φ) x) x :=
    (hinv_diff.hasFDerivAt.smul hg_diff.hasFDerivAt).congr_fderiv (add_comm _ _)
  have heq_grad : gradient φ =ᶠ[𝓝 x]
      fun y ↦ (InnerProductSpace.toDual ℝ Euc[n]).symm (fderiv ℝ φ y) :=
          (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦
        ((hφcd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
          |>.hasGradientAt.gradient)
  have hfd_grad : fderiv ℝ (gradient φ) x =
      (InnerProductSpace.toDual ℝ Euc[n]).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ φ) x) := by
    rw [heq_grad.fderiv_eq]
    have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφcd.fderiv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds hxU)).differentiableAt
        one_ne_zero
    exact ((InnerProductSpace.toDual ℝ Euc[n]).symm.hasFDerivAt.comp x hd2.hasFDerivAt).fderiv
  rw [hfd_ν₀.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, inner_add_left, real_inner_smul_left, hgv, mul_zero, zero_add]
  rw [hfd_grad]
  change ‖gradient φ x‖⁻¹ *
      ⟪(InnerProductSpace.toDual ℝ Euc[n]).symm (fderiv ℝ (fderiv ℝ φ) x u), v⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]

/-- The intrinsic second fundamental form `h(u, v) = ⟪D_{u^⊤} ν, v^⊤⟫` of `frontier X` at `x` with
respect to `outwardUnitNormal X` (returning `0` when `x` does not admit a local `C^2` defining
function on `frontier X`). -/
noncomputable def secondFundForm {n : ℕ} (X : Set Euc[n]) (x u v : Euc[n]) : ℝ := by
  classical
  exact if h : x ∈ frontier X ∧ ∃ U φ, IsLocalC2Defining X U φ x then
    let φ := Classical.choose (Classical.choose_spec h.2)
    let ν₀ : Euc[n] → Euc[n] := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
    ⟪fderiv ℝ ν₀ x (tangentialProj X x u), tangentialProj X x v⟫_ℝ
  else 0

private lemma secondFundForm_of_exists {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (h : x ∈ frontier X ∧ ∃ U φ, IsLocalC2Defining X U φ x) (u v : Euc[n]) :
    secondFundForm X x u v =
      ⟪fderiv ℝ (fun y ↦ ‖gradient (Classical.choose (Classical.choose_spec h.2)) y‖⁻¹ •
        gradient (Classical.choose (Classical.choose_spec h.2)) y) x
        (tangentialProj X x u), tangentialProj X x v⟫_ℝ := by
  classical
  rw [secondFundForm, dite_eq_left_of_eq_true (eq_true h)]

private lemma secondFundForm_of_not_exists {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (h : ¬ (x ∈ frontier X ∧ ∃ U φ, IsLocalC2Defining X U φ x)) (u v : Euc[n]) :
    secondFundForm X x u v = 0 := by
  classical
  rw [secondFundForm, dite_eq_right_of_eq_false (eq_false h)]

/-- For any local `C^1` extension `νExt` of `outwardUnitNormal X` on an open neighborhood `W` of
`x ∈ frontier X` and any `u, v ∈ tangentSpace X x`,
`secondFundForm X x u v = ⟪fderiv ℝ νExt x u, v⟫`. -/
theorem secondFundForm_eq_inner_fderiv_ext {n : ℕ} {X W : Set Euc[n]} {νExt : Euc[n] → Euc[n]}
    {x u v : Euc[n]} (hX : HasC2Boundary X) (hx : x ∈ frontier X)
    (hW : IsOpen W) (hxW : x ∈ W) (hcd : ContDiffOn ℝ 1 νExt W)
    (hag : ∀ y ∈ W ∩ frontier X, νExt y = outwardUnitNormal X y)
    (hu : u ∈ tangentSpace X x) (hv : v ∈ tangentSpace X x) :
    secondFundForm X x u v = ⟪fderiv ℝ νExt x u, v⟫_ℝ := by
  have hex : x ∈ frontier X ∧ ∃ U φ, IsLocalC2Defining X U φ x := ⟨hx, hX.2 x hx⟩
  rw [secondFundForm_of_exists hex,
    tangentialProj_eq_self_of_mem_tangentSpace hu, tangentialProj_eq_self_of_mem_tangentSpace hv]
  let U₀ := Classical.choose hex.2
  let φ₀ := Classical.choose (Classical.choose_spec hex.2)
  have hdef₀ : IsLocalC2Defining X U₀ φ₀ x := Classical.choose_spec (Classical.choose_spec hex.2)
  rcases contDiffOn_unitGrad_of_isOpen hdef₀.1 hdef₀.2.2.1 with ⟨hW₀, hcd₀⟩
  have hag₀ : ∀ y ∈ {z ∈ U₀ | gradient φ₀ z ≠ 0} ∩ frontier X,
      ‖gradient φ₀ y‖⁻¹ • gradient φ₀ y = outwardUnitNormal X y := fun y ⟨hyW₀, hyfr⟩ ↦
    (outwardUnitNormal_eq_unitGrad hyfr
      ⟨hdef₀.1, hyW₀.1, hdef₀.2.2.1, hdef₀.2.2.2.1, hdef₀.2.2.2.2.1, hyW₀.2⟩).symm
  rw [show (fun y ↦ ‖gradient (Classical.choose (Classical.choose_spec hex.2)) y‖⁻¹ •
        gradient (Classical.choose (Classical.choose_spec hex.2)) y) =
      fun y ↦ ‖gradient φ₀ y‖⁻¹ • gradient φ₀ y from rfl,
    fderiv_ext_eq_on_tangentSpace hx hdef₀ hW₀ ⟨hdef₀.2.1, hdef₀.2.2.2.2.2⟩ hcd₀ hag₀
      hW hxW hcd hag hu]

/-- At any boundary point `x ∈ frontier X` with local `C^2` defining function `φ`, the second
fundamental form on `u, v ∈ tangentSpace X x` equals `‖gradient φ x‖⁻¹ * D²φ(x)(u, v)`. -/
theorem secondFundForm_eq_hessian_defining {n : ℕ} {X U : Set Euc[n]} {φ : Euc[n] → ℝ}
    {x u v : Euc[n]} (hx : x ∈ frontier X) (hdef : IsLocalC2Defining X U φ x)
    (hu : u ∈ tangentSpace X x) (hv : v ∈ tangentSpace X x) :
    secondFundForm X x u v = ‖gradient φ x‖⁻¹ * fderiv ℝ (fderiv ℝ φ) x u v := by
  have hex : x ∈ frontier X ∧ ∃ U' φ', IsLocalC2Defining X U' φ' x := ⟨hx, U, φ, hdef⟩
  rw [secondFundForm_of_exists hex,
    tangentialProj_eq_self_of_mem_tangentSpace hu, tangentialProj_eq_self_of_mem_tangentSpace hv]
  let U₀ := Classical.choose hex.2
  let φ₀ := Classical.choose (Classical.choose_spec hex.2)
  have hdef₀ : IsLocalC2Defining X U₀ φ₀ x := Classical.choose_spec (Classical.choose_spec hex.2)
  rcases contDiffOn_unitGrad_of_isOpen hdef₀.1 hdef₀.2.2.1 with ⟨hW₀, hcd₀⟩
  rcases contDiffOn_unitGrad_of_isOpen hdef.1 hdef.2.2.1 with ⟨hW, hcd⟩
  have hag₀ : ∀ y ∈ {z ∈ U₀ | gradient φ₀ z ≠ 0} ∩ frontier X,
      ‖gradient φ₀ y‖⁻¹ • gradient φ₀ y = outwardUnitNormal X y := fun y ⟨hyW₀, hyfr⟩ ↦
    (outwardUnitNormal_eq_unitGrad hyfr
      ⟨hdef₀.1, hyW₀.1, hdef₀.2.2.1, hdef₀.2.2.2.1, hdef₀.2.2.2.2.1, hyW₀.2⟩).symm
  have hag : ∀ y ∈ {z ∈ U | gradient φ z ≠ 0} ∩ frontier X,
      ‖gradient φ y‖⁻¹ • gradient φ y = outwardUnitNormal X y := fun y ⟨hyW, hyfr⟩ ↦
    (outwardUnitNormal_eq_unitGrad hyfr
      ⟨hdef.1, hyW.1, hdef.2.2.1, hdef.2.2.2.1, hdef.2.2.2.2.1, hyW.2⟩).symm
  rw [show (fun y ↦ ‖gradient (Classical.choose (Classical.choose_spec hex.2)) y‖⁻¹ •
        gradient (Classical.choose (Classical.choose_spec hex.2)) y) =
      fun y ↦ ‖gradient φ₀ y‖⁻¹ • gradient φ₀ y from rfl,
    fderiv_ext_eq_on_tangentSpace hx hdef₀ hW₀ ⟨hdef₀.2.1, hdef₀.2.2.2.2.2⟩ hcd₀ hag₀
      hW ⟨hdef.2.1, hdef.2.2.2.2.2⟩ hcd hag hu]
  exact inner_fderiv_unitGrad_eq_hessian hx hdef hv

/-- Symmetry of the second fundamental form `secondFundForm X x u v = secondFundForm X x v u`. -/
theorem secondFundForm_symm {n : ℕ} (X : Set Euc[n]) (x u v : Euc[n]) :
    secondFundForm X x u v = secondFundForm X x v u := by
  by_cases h : x ∈ frontier X ∧ ∃ U φ, IsLocalC2Defining X U φ x
  · let U₀ := Classical.choose h.2
    let φ₀ := Classical.choose (Classical.choose_spec h.2)
    have hdef₀ : IsLocalC2Defining X U₀ φ₀ x := Classical.choose_spec (Classical.choose_spec h.2)
    have hnorm : ‖outwardUnitNormal X x‖ = 1 := by
      rw [outwardUnitNormal_eq_unitGrad h.1 hdef₀]
      exact norm_inv_norm_smul hdef₀.2.2.2.2.2
    have hproj_mem : ∀ w, tangentialProj X x w ∈ tangentSpace X x := fun w ↦ by
      rw [mem_tangentSpace_iff, tangentialProj_apply, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, sub_self]
    have hu' := hproj_mem u
    have hv' := hproj_mem v
    have heq₁ : secondFundForm X x u v =
        secondFundForm X x (tangentialProj X x u) (tangentialProj X x v) := by
      rw [secondFundForm_of_exists h, secondFundForm_of_exists h,
        tangentialProj_eq_self_of_mem_tangentSpace hu',
        tangentialProj_eq_self_of_mem_tangentSpace hv']
    have heq₂ : secondFundForm X x v u =
        secondFundForm X x (tangentialProj X x v) (tangentialProj X x u) := by
      rw [secondFundForm_of_exists h, secondFundForm_of_exists h,
        tangentialProj_eq_self_of_mem_tangentSpace hu',
        tangentialProj_eq_self_of_mem_tangentSpace hv']
    rw [heq₁, heq₂, secondFundForm_eq_hessian_defining h.1 hdef₀ hu' hv',
      secondFundForm_eq_hessian_defining h.1 hdef₀ hv' hu']
    have hsym := (hdef₀.2.2.1.contDiffAt (hdef₀.1.mem_nhds hdef₀.2.1)).isSymmSndFDerivAt
      (by norm_num)
    rw [hsym (tangentialProj X x u) (tangentialProj X x v)]
  · rw [secondFundForm_of_not_exists h, secondFundForm_of_not_exists h]

/-- Unnormalized Euclidean mean curvature `H(x) = ∑ᵢ h(eᵢ, eᵢ)` of `frontier X` at `x` with
respect to `outwardUnitNormal X`, equal to `0` outside `frontier X`. -/
noncomputable def meanCurvature {n : ℕ} (X : Set Euc[n]) (x : Euc[n]) : ℝ := by
  classical
  exact if x ∈ frontier X then
    ∑ i : Fin (Module.finrank ℝ (tangentSpace X x)),
      secondFundForm X x (stdOrthonormalBasis ℝ (tangentSpace X x) i)
        (stdOrthonormalBasis ℝ (tangentSpace X x) i)
  else 0

/-- Outside `frontier X`, `meanCurvature X x` vanishes. -/
@[simp]
theorem meanCurvature_of_notMem_frontier {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hx : x ∉ frontier X) : meanCurvature X x = 0 := by
  classical
  simp [meanCurvature, hx]

private lemma sum_bilinear_orthonormalBasis_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ V) (b₂ : OrthonormalBasis ι₂ ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    (∑ i : ι₁, B (b₁ i) (b₁ i)) = ∑ j : ι₂, B (b₂ j) (b₂ j) := by
  have hexpand : ∀ i : ι₁,
      B (b₁ i) (b₁ i) = ∑ j : ι₂, ∑ k : ι₂, ⟪b₂ j, b₁ i⟫_ℝ * ⟪b₂ k, b₁ i⟫_ℝ * B (b₂ j) (b₂ k) :=
    fun i ↦ by
      have h1 : B (b₁ i) (b₁ i) = (B (∑ j : ι₂, ⟪b₂ j, b₁ i⟫_ℝ • b₂ j)) (b₁ i) :=
        congrArg (fun w ↦ B w (b₁ i)) (b₂.sum_repr' (b₁ i)).symm
      rw [h1, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h2 : B (b₂ j) (b₁ i) = ∑ k : ι₂, ⟪b₂ k, b₁ i⟫_ℝ * B (b₂ j) (b₂ k) := by
        conv_lhs => rw [← b₂.sum_repr' (b₁ i)]
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner_jk : ∀ k : ι₂,
      (∑ i : ι₁, ⟪b₂ j, b₁ i⟫_ℝ * ⟪b₂ k, b₁ i⟫_ℝ * B (b₂ j) (b₂ k)) =
        ⟪b₂ j, b₂ k⟫_ℝ * B (b₂ j) (b₂ k) := fun k ↦ by
    rw [← Finset.sum_mul]
    congr 1
    calc ∑ i : ι₁, ⟪b₂ j, b₁ i⟫_ℝ * ⟪b₂ k, b₁ i⟫_ℝ
        = ∑ i : ι₁, ⟪b₂ j, ⟪b₁ i, b₂ k⟫_ℝ • b₁ i⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_right, real_inner_comm (b₁ i) (b₂ k), mul_comm]
      _ = ⟪b₂ j, ∑ i : ι₁, ⟪b₁ i, b₂ k⟫_ℝ • b₁ i⟫_ℝ := (inner_sum _ _ _).symm
      _ = ⟪b₂ j, b₂ k⟫_ℝ := by rw [b₁.sum_repr']
  simp_rw [hinner_jk]
  rw [Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, b₂.orthonormal.1 j, one_pow, one_mul]
  · intro k _ hkj
    rw [b₂.orthonormal.2 (Ne.symm hkj), zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Independence of `meanCurvature` from the choice of orthonormal basis of `tangentSpace X x`. -/
theorem meanCurvature_eq_sum_orthonormalBasis {n : ℕ} {X : Set Euc[n]} {x : Euc[n]}
    (hx : x ∈ frontier X) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (tangentSpace X x)) :
    meanCurvature X x = ∑ i : ι, secondFundForm X x (b i) (b i) := by
  classical
  simp only [meanCurvature, hx, ↓reduceIte]
  by_cases h : x ∈ frontier X ∧ ∃ U φ, IsLocalC2Defining X U φ x
  · let φ₀ := Classical.choose (Classical.choose_spec h.2)
    let ν₀ : Euc[n] → Euc[n] := fun y ↦ ‖gradient φ₀ y‖⁻¹ • gradient φ₀ y
    let P := (tangentialProj X x).toLinearMap.comp (tangentSpace X x).subtype
    let B : tangentSpace X x →ₗ[ℝ] tangentSpace X x →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦
          { toFun := fun v ↦ ⟪fderiv ℝ ν₀ x (P u), P v⟫_ℝ
            map_add' := fun v₁ v₂ ↦ by simp [map_add, inner_add_right]
            map_smul' := fun c v ↦ by simp [map_smul, real_inner_smul_right] }
        map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add, inner_add_left]
        map_smul' := fun c u ↦ by ext v; simp [map_smul, real_inner_smul_left] }
    have heq_B : ∀ u v : tangentSpace X x, secondFundForm X x u.1 v.1 = B u v := fun u v ↦ by
      rw [secondFundForm_of_exists h]
      rfl
    simp_rw [heq_B]
    exact sum_bilinear_orthonormalBasis_eq (stdOrthonormalBasis ℝ (tangentSpace X x)) b B
  · simp_rw [secondFundForm_of_not_exists h, Finset.sum_const_zero]

/-- At any boundary point `x ∈ frontier X` of a `C^2` boundary domain `X`, `meanCurvature X x`
equals the tangential divergence `(∑ i, ⟪DνExt(x)(eᵢ), eᵢ⟫) - ⟪DνExt(x)(ν_x), ν_x⟫` of any local
`C^1` extension `νExt` of `outwardUnitNormal X`. -/
theorem meanCurvature_eq_tangentialDiv_ext {n : ℕ} {X W : Set Euc[n]} {νExt : Euc[n] → Euc[n]}
    {x : Euc[n]} (hX : HasC2Boundary X) (hx : x ∈ frontier X)
    (hW : IsOpen W) (hxW : x ∈ W) (hcd : ContDiffOn ℝ 1 νExt W)
    (hag : ∀ y ∈ W ∩ frontier X, νExt y = outwardUnitNormal X y) :
    meanCurvature X x =
      (∑ i : Fin n, ⟪fderiv ℝ νExt x e[i], e[i]⟫_ℝ) -
        ⟪fderiv ℝ νExt x (outwardUnitNormal X x), outwardUnitNormal X x⟫_ℝ := by
  let u := outwardUnitNormal X x
  let K : Submodule ℝ Euc[n] := tangentSpace X x
  let b := stdOrthonormalBasis ℝ K
  let L := fderiv ℝ νExt x
  have hsum_e : ∀ w : Euc[n], ∑ i : Fin n, ⟪w, e[i]⟫_ℝ • e[i] = w := fun w ↦ by
    ext k; simp [EuclideanSpace.inner_single_right, Pi.single_apply]
  have hdecomp : ∀ z : Euc[n],
      z = ⟪u, z⟫_ℝ • u + ∑ j, ⟪(b j : Euc[n]), z⟫_ℝ • (b j : Euc[n]) := fun z ↦ by
    let p : K := ⟨tangentialProj X x z, tangentialProj_mem_tangentSpace hX hx z⟩
    have hrep := congrArg K.subtype (b.sum_repr' p)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hrep
    have hrep' : (∑ j, ⟪(b j : Euc[n]), z⟫_ℝ • (b j : Euc[n])) = z - ⟪u, z⟫_ℝ • u := by
      have hp_val : (p : Euc[n]) = z - ⟪u, z⟫_ℝ • u := by simp [p, u, tangentialProj_apply]
      rw [← hp_val, ← hrep]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • (b j : Euc[n])) ?_
      change ⟪(b j : Euc[n]), z⟫_ℝ = ⟪(b j : Euc[n]), (p : Euc[n])⟫_ℝ
      rw [hp_val, inner_sub_right, real_inner_smul_right, real_inner_comm u (b j : Euc[n]),
        mem_tangentSpace_iff.mp (b j).2, mul_zero, sub_zero]
    rw [hrep', add_sub_cancel]
  have hterm : ∀ i : Fin n, ⟪L e[i], e[i]⟫_ℝ = ⟪L (⟪u, e[i]⟫_ℝ • e[i]), u⟫_ℝ +
      ∑ j, ⟪L (⟪(b j : Euc[n]), e[i]⟫_ℝ • e[i]), (b j : Euc[n])⟫_ℝ := fun i ↦ by
    calc ⟪L e[i], e[i]⟫_ℝ
        = ⟪L e[i], ⟪u, e[i]⟫_ℝ • u + ∑ j, ⟪(b j : Euc[n]), e[i]⟫_ℝ • (b j : Euc[n])⟫_ℝ := by
            rw [← hdecomp e[i]]
      _ = _ := by
          rw [inner_add_right, inner_sum, real_inner_smul_right, map_smul, real_inner_smul_left]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_right, map_smul, real_inner_smul_left]
  have hsum_all : ∑ i : Fin n, ⟪L e[i], e[i]⟫_ℝ = ⟪L u, u⟫_ℝ + ∑ j, ⟪L (b j), (b j)⟫_ℝ := by
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · rw [← sum_inner, ← map_sum, hsum_e u]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sum_inner, ← map_sum, hsum_e (b j)]
  rw [meanCurvature_eq_sum_orthonormalBasis hx b]
  have hb_eq : ∀ j, secondFundForm X x (b j) (b j) = ⟪L (b j), (b j)⟫_ℝ := fun j ↦
    secondFundForm_eq_inner_fderiv_ext hX hx hW hxW hcd hag (b j).2 (b j).2
  simp_rw [hb_eq]
  linarith [hsum_all]

/-- A domain `X ⊆ ℝⁿ` is (weakly) mean convex if its outward mean curvature is nonnegative at
every boundary point `x ∈ frontier X`. -/
def IsMeanConvex {n : ℕ} (X : Set Euc[n]) : Prop :=
  ∀ x ∈ frontier X, 0 ≤ meanCurvature X x

/-- Unfolding lemma for `IsMeanConvex`. -/
lemma isMeanConvex_def {n : ℕ} (X : Set Euc[n]) :
    IsMeanConvex X = (∀ x ∈ frontier X, 0 ≤ meanCurvature X x) := by rfl

/-- Characterization of `IsMeanConvex`. -/
@[simp, grind =]
lemma isMeanConvex_iff {n : ℕ} {X : Set Euc[n]} :
    IsMeanConvex X ↔ ∀ x ∈ frontier X, 0 ≤ meanCurvature X x := by rfl

/-- The Riemannian submanifold Hessian `Hess_{∂X} f(u, v) = D²f(x)(u^⊤, v^⊤) - h(u, v) Df(x)(ν_x)`
of an ambient function `f : ℝⁿ → ℝ` along `frontier X`. -/
noncomputable def submanifoldHessian {n : ℕ} (X : Set Euc[n]) (f : Euc[n] → ℝ)
    (x u v : Euc[n]) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (tangentialProj X x u) (tangentialProj X x v) -
    secondFundForm X x u v * fderiv ℝ f x (outwardUnitNormal X x)

/-- Unfolding lemma for `submanifoldHessian`. -/
lemma submanifoldHessian_def {n : ℕ} (X : Set Euc[n]) (f : Euc[n] → ℝ) (x u v : Euc[n]) :
    submanifoldHessian X f x u v =
      fderiv ℝ (fderiv ℝ f) x (tangentialProj X x u) (tangentialProj X x v) -
        secondFundForm X x u v * fderiv ℝ f x (outwardUnitNormal X x) := by rfl

/-- The Riemannian product-submanifold Hessian of `G : ℝⁿ × ℝⁿ → ℝ` at `(x, y)` along
`frontier X × frontier X`. -/
noncomputable def prodSubmanifoldHessian {n : ℕ} (X : Set Euc[n]) (G : Euc[n] × Euc[n] → ℝ)
    (x y : Euc[n]) (V W : Euc[n] × Euc[n]) : ℝ :=
  fderiv ℝ (fderiv ℝ G) (x, y)
      (tangentialProj X x V.1, tangentialProj X y V.2)
      (tangentialProj X x W.1, tangentialProj X y W.2) -
    secondFundForm X x V.1 W.1 * fderiv ℝ (fun p ↦ G (p, y)) x (outwardUnitNormal X x) -
    secondFundForm X y V.2 W.2 * fderiv ℝ (fun q ↦ G (x, q)) y (outwardUnitNormal X y)

/-- Unfolding lemma for `prodSubmanifoldHessian`. -/
lemma prodSubmanifoldHessian_def {n : ℕ} (X : Set Euc[n]) (G : Euc[n] × Euc[n] → ℝ)
    (x y : Euc[n]) (V W : Euc[n] × Euc[n]) :
    prodSubmanifoldHessian X G x y V W =
      fderiv ℝ (fderiv ℝ G) (x, y)
          (tangentialProj X x V.1, tangentialProj X y V.2)
          (tangentialProj X x W.1, tangentialProj X y W.2) -
        secondFundForm X x V.1 W.1 * fderiv ℝ (fun p ↦ G (p, y)) x (outwardUnitNormal X x) -
        secondFundForm X y V.2 W.2 * fderiv ℝ (fun q ↦ G (x, q)) y (outwardUnitNormal X y) := by
  rfl

/-- For `f` differentiable at `x` and tangent vectors `u, v ∈ tangentSpace X x`,
`submanifoldHessian X f x u v = D²f(x)(u, v) - h(u, v) ⟪∇f(x), ν_x⟫`. -/
theorem submanifoldHessian_eq_hessian_sub_inner_grad {n : ℕ} {X : Set Euc[n]} {f : Euc[n] → ℝ}
    {x u v : Euc[n]} (hf : DifferentiableAt ℝ f x) (hu : u ∈ tangentSpace X x)
    (hv : v ∈ tangentSpace X x) :
    submanifoldHessian X f x u v =
      fderiv ℝ (fderiv ℝ f) x u v -
        secondFundForm X x u v * ⟪gradient f x, outwardUnitNormal X x⟫_ℝ := by
  rw [submanifoldHessian_def, tangentialProj_eq_self_of_mem_tangentSpace hu,
    tangentialProj_eq_self_of_mem_tangentSpace hv,
    (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv,
    InnerProductSpace.toDual_apply_apply]

end Papers.arxiv_2605_16802
