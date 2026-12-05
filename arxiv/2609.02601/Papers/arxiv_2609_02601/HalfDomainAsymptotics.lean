/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Complex.LocalNormalForm
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Papers.arxiv_2609_02601.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Half-domain asymptotics for `C¹` boundaries in `ℂ`

Local `C¹` defining-function and rotated epigraph characterizations near `0`, together with the
half-disk boundary length and area asymptotics `L_Ω(ρ) = π ρ + o(ρ)` and
`A_Ω(ρ) = (π / 2) ρ² + o(ρ²)` as `ρ → 0⁺`, linear/quadratic upper bounds, and verification of
the `C¹` boundary condition for images of the unit disk under biholomorphic local coordinates.

## Main declarations

* `Papers.arxiv_2609_02601.HasC1BoundaryAtZero`: open set `Ω ⊆ ℂ` with `0 ∈ frontier Ω` defined
  locally near `0` by `{Φ < 0}` for a `C¹` function `Φ` with `Φ 0 = 0` and `fderiv ℝ Φ 0 ≠ 0`.
* `Papers.arxiv_2609_02601.HasC1EpigraphAtZero`: open set `Ω ⊆ ℂ` matching a rotated `C¹`
  epigraph `{w | φ (w / u).re < (w / u).im}` with `φ 0 = 0` and `deriv φ 0 = 0` near `0`.
* `Papers.arxiv_2609_02601.HasC1BoundaryAtZero.exists_rotated_epigraph` and
  `Papers.arxiv_2609_02601.hasC1BoundaryAtZero_of_rotated_epigraph`: equivalence via the
  implicit function theorem (`HasStrictFDerivAt.implicitFunctionOfProdDomain`).
* `Papers.arxiv_2609_02601.lemma_half_domain_asymptotics`: `L_Ω(ρ) = π ρ + o(ρ)` and
  `A_Ω(ρ) = (π / 2) ρ² + o(ρ²)` as `ρ → 0⁺`.
* `Papers.arxiv_2609_02601.lemma_half_domain_upper_bounds`: linear length and quadratic area
  bounds for small `ρ > 0`.
* `Papers.arxiv_2609_02601.hasC1BoundaryAtZero_of_openPartialHomeomorph_sphere`: `C¹` boundary
  at `0` for `e '' (e.source ∩ Metric.ball 0 1)` when `‖z₀‖ = 1` and `e z₀ = 0`.

## Source correspondence

* Lemma 2.1 (`\label{lem3.1}`, lines 526–589) of `arXiv:2609.02601`:
  `lemma_half_domain_asymptotics` and `lemma_half_domain_upper_bounds`.

## Formalization Notes

None.
-/

public noncomputable section

open Asymptotics Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2609_02601

/-! ### `C¹` boundary and rotated epigraph characterizations at `0` -/

section C1Boundary

/-- An open set `Ω ⊆ ℂ` has a `C¹` boundary near `0` if `0 ∈ frontier Ω` and near `0` the domain
is given as the sublevel set `{Φ < 0}` of a `C¹` real function with `Φ 0 = 0` and
`fderiv ℝ Φ 0 ≠ 0`. -/
def HasC1BoundaryAtZero (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ (0 : ℂ) ∈ frontier Ω ∧
    ∃ (W : Set ℂ) (Φ : ℂ → ℝ),
      IsOpen W ∧ (0 : ℂ) ∈ W ∧ ContDiffOn ℝ 1 Φ W ∧ Φ 0 = 0 ∧ fderiv ℝ Φ 0 ≠ 0 ∧
        Ω ∩ W = {w ∈ W | Φ w < 0}

theorem hasC1BoundaryAtZero_def (Ω : Set ℂ) :
    HasC1BoundaryAtZero Ω =
      (IsOpen Ω ∧ (0 : ℂ) ∈ frontier Ω ∧
        ∃ (W : Set ℂ) (Φ : ℂ → ℝ),
          IsOpen W ∧ (0 : ℂ) ∈ W ∧ ContDiffOn ℝ 1 Φ W ∧ Φ 0 = 0 ∧ fderiv ℝ Φ 0 ≠ 0 ∧
            Ω ∩ W = {w ∈ W | Φ w < 0}) := by
  rfl

@[simp]
theorem hasC1BoundaryAtZero_iff (Ω : Set ℂ) :
    HasC1BoundaryAtZero Ω ↔
      IsOpen Ω ∧ (0 : ℂ) ∈ frontier Ω ∧
        ∃ (W : Set ℂ) (Φ : ℂ → ℝ),
          IsOpen W ∧ (0 : ℂ) ∈ W ∧ ContDiffOn ℝ 1 Φ W ∧ Φ 0 = 0 ∧ fderiv ℝ Φ 0 ≠ 0 ∧
            Ω ∩ W = {w ∈ W | Φ w < 0} := by
  rfl

/-- An open set `Ω ⊆ ℂ` is locally a rotated `C¹` epigraph near `0` if for some unit complex
number `u`, radius `r₀ > 0`, and `C¹` function `φ : (-r₀, r₀) → ℝ` with `φ 0 = 0` and
`deriv φ 0 = 0`, `Ω ∩ ball 0 r₀` equals `{w ∈ ball 0 r₀ | φ (w / u).re < (w / u).im}`. -/
def HasC1EpigraphAtZero (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧
    ∃ (u : ℂ) (r₀ : ℝ) (φ : ℝ → ℝ),
      ‖u‖ = 1 ∧ 0 < r₀ ∧ ContDiffOn ℝ 1 φ (Ioo (-r₀) r₀) ∧ φ 0 = 0 ∧ deriv φ 0 = 0 ∧
        Ω ∩ Metric.ball 0 r₀ = {w ∈ Metric.ball 0 r₀ | φ (w / u).re < (w / u).im}

theorem hasC1EpigraphAtZero_def (Ω : Set ℂ) :
    HasC1EpigraphAtZero Ω =
      (IsOpen Ω ∧
        ∃ (u : ℂ) (r₀ : ℝ) (φ : ℝ → ℝ),
          ‖u‖ = 1 ∧ 0 < r₀ ∧ ContDiffOn ℝ 1 φ (Ioo (-r₀) r₀) ∧ φ 0 = 0 ∧ deriv φ 0 = 0 ∧
            Ω ∩ Metric.ball 0 r₀ = {w ∈ Metric.ball 0 r₀ | φ (w / u).re < (w / u).im}) := by
  rfl

@[simp]
theorem hasC1EpigraphAtZero_iff (Ω : Set ℂ) :
    HasC1EpigraphAtZero Ω ↔
      IsOpen Ω ∧
        ∃ (u : ℂ) (r₀ : ℝ) (φ : ℝ → ℝ),
          ‖u‖ = 1 ∧ 0 < r₀ ∧ ContDiffOn ℝ 1 φ (Ioo (-r₀) r₀) ∧ φ 0 = 0 ∧ deriv φ 0 = 0 ∧
            Ω ∩ Metric.ball 0 r₀ = {w ∈ Metric.ball 0 r₀ | φ (w / u).re < (w / u).im} := by
  rfl

private lemma mem_frontier_of_local_sublevel {Ω W : Set ℂ} {Φ : ℂ → ℝ}
    (h0W : (0 : ℂ) ∈ W) (hWo : IsOpen W) (hΦ_diff : DifferentiableAt ℝ Φ 0)
    (hΦ0 : Φ 0 = 0) (hD0 : fderiv ℝ Φ 0 ≠ 0) (hΩW : Ω ∩ W = {w ∈ W | Φ w < 0}) :
    (0 : ℂ) ∈ frontier Ω := by
  have h0_not_mem : (0 : ℂ) ∉ Ω := by
    intro h0Ω
    have hmem : (0 : ℂ) ∈ Ω ∩ W := ⟨h0Ω, h0W⟩
    rw [hΩW] at hmem
    linarith [hmem.2]
  have h0_not_int : (0 : ℂ) ∉ interior Ω := fun h ↦ h0_not_mem (interior_subset h)
  have h0_cl : (0 : ℂ) ∈ closure Ω := by
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℂ, fderiv ℝ Φ 0 v₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hD0 (ContinuousLinearMap.ext h)
    obtain ⟨v, hv_neg⟩ : ∃ v : ℂ, fderiv ℝ Φ 0 v < 0 := by
      rcases lt_or_gt_of_ne hv₀ with hlt | hgt
      · exact ⟨v₀, hlt⟩
      · exact ⟨-v₀, by simpa only [map_neg, neg_lt_zero] using hgt⟩
    have hline : HasDerivAt (fun t : ℝ ↦ Φ (t • v)) (fderiv ℝ Φ 0 v) 0 := by
      have ht : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
      have hΦ_at0 : HasFDerivAt Φ (fderiv ℝ Φ 0) ((0 : ℝ) • v) := by
        simpa only [zero_smul] using hΦ_diff.hasFDerivAt
      exact hΦ_at0.comp_hasDerivAt (0 : ℝ) ht
    have htend_deriv :
        Tendsto (fun t : ℝ ↦ t⁻¹ * (Φ (t • v) - Φ 0)) (𝓝[≠] 0) (𝓝 (fderiv ℝ Φ 0 v)) := by
      simpa only [zero_add, zero_smul, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hline
    have hlt_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, Φ (t • v) < 0 := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ * Φ (t • v) < 0 := by
        simpa only [hΦ0, sub_zero] using htend_deriv.eventually (gt_mem_nhds hv_neg)
      have hsub : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ hx ↦ ne_of_gt hx
      have h2 := h1.filter_mono (nhdsWithin_mono (0 : ℝ) hsub)
      filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
      have htpos : 0 < t := ht0
      nlinarith [inv_pos.mpr htpos, mul_inv_cancel₀ htpos.ne']
    have htend0 : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hW_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ W := htend0.eventually (hWo.mem_nhds h0W)
    refine mem_closure_of_tendsto htend0 ?_
    filter_upwards [hW_ev, hlt_ev] with t htW htlt
    have hmem : t • v ∈ Ω ∩ W := by
      rw [hΩW]
      exact ⟨htW, htlt⟩
    exact hmem.1
  exact ⟨h0_cl, h0_not_int⟩

private lemma real_mulCLM_isInvertible {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    ?_ ?_
  · ext
    simp [hc]
  · ext
    simp [hc]

/-- A domain with `C¹` boundary at `0` can be rotated so that near `0` it is the epigraph of a `C¹`
function `φ` with `φ 0 = 0` and `deriv φ 0 = 0`. -/
theorem HasC1BoundaryAtZero.exists_rotated_epigraph {Ω : Set ℂ} (hΩ : HasC1BoundaryAtZero Ω) :
    HasC1EpigraphAtZero Ω := by
  obtain ⟨hΩo, -, W, Φ, hWo, h0W, hΦ, hΦ0, hD0, hΩW⟩ := hΩ
  let L : ℂ →L[ℝ] ℝ := fderiv ℝ Φ 0
  let a : ℂ := (L 1 : ℂ) + (L I : ℂ) * I
  have ha_re : a.re = L 1 := by simp [a]
  have ha_im : a.im = L I := by simp [a]
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h1 : L 1 = 0 := by simpa [ha_re] using congrArg Complex.re ha0
    have hI : L I = 0 := by simpa [ha_im] using congrArg Complex.im ha0
    apply hD0
    ext z
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    calc L z = L (z.re • (1 : ℂ) + z.im • I) := congrArg L hz
      _ = z.re * L 1 + z.im * L I := by
          rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
      _ = 0 := by simp [h1, hI]
  have hanorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  let u : ℂ := I * a / (‖a‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_norm]
    exact div_self hanorm_pos.ne'
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hLu : L u = 0 := by
    have hIa : I * a = (-L I) • (1 : ℂ) + (L 1) • I := by
      apply Complex.ext
      · simp [a, Complex.real_smul]
      · simp [a, Complex.real_smul]
    have hLIa : L (I * a) = 0 := by
      rw [hIa, L.map_add, L.map_smul, L.map_smul]
      simp [smul_eq_mul, mul_comm]
    have hu_eq : u = (‖a‖⁻¹ : ℝ) • (I * a) := by
      simp [u, div_eq_mul_inv, Complex.real_smul, mul_comm]
    rw [hu_eq, L.map_smul, hLIa, smul_zero]
  have hLuI : L (u * I) = -‖a‖ := by
    have huI_eq : u * I = (-‖a‖⁻¹ : ℝ) • a := by
      calc u * I = (I * a / (‖a‖ : ℂ)) * I := rfl
        _ = (I * I) * a / (‖a‖ : ℂ) := by ring
        _ = (-1) * a / (‖a‖ : ℂ) := by rw [Complex.I_mul_I]
        _ = (-‖a‖⁻¹ : ℝ) • a := by
            simp only [neg_mul, one_mul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_inv]
            ring
    have ha_decomp : a = (L 1) • (1 : ℂ) + (L I) • I := by
      simp [a, Complex.real_smul]
    have hLa : L a = ‖a‖ ^ 2 := by
      calc L a = L ((L 1) • (1 : ℂ) + (L I) • I) := congrArg L ha_decomp
        _ = (L 1) ^ 2 + (L I) ^ 2 := by
            rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul, sq, sq]
        _ = Complex.normSq a := by simp [Complex.normSq_apply, ha_re, ha_im, sq]
        _ = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a
    rw [huI_eq, L.map_smul, hLa, smul_eq_mul]
    field_simp [hanorm_pos.ne']
  let mulU : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℝ ℂ) u)
  have hmulU_apply (z : ℂ) : mulU z = u * z := rfl
  let A : ℝ × ℝ →L[ℝ] ℂ := mulU.comp (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  have hA_apply (p : ℝ × ℝ) : A p = u * (p.1 + p.2 * I) := by
    simp [A, hmulU_apply, Complex.equivRealProdCLM_symm_apply]
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ Φ (A p)
  let S : Set (ℝ × ℝ) := A ⁻¹' W
  have hS_open : IsOpen S := hWo.preimage A.continuous
  have h0S : (0 : ℝ × ℝ) ∈ S := by
    change A 0 ∈ W
    simpa [map_zero] using h0W
  have hΨ_on : ContDiffOn ℝ 1 Ψ S :=
    hΦ.comp A.contDiff.contDiffOn fun _ hp ↦ hp
  have hΨ_at : ContDiffAt ℝ 1 Ψ (0, 0) := hΨ_on.contDiffAt (hS_open.mem_nhds h0S)
  have hΦ_at : ContDiffAt ℝ 1 Φ 0 := hΦ.contDiffAt (hWo.mem_nhds h0W)
  have hΨ'_eq : fderiv ℝ Ψ (0, 0) = L.comp A := by
    have hΦ_diff := hΦ_at.differentiableAt one_ne_zero
    have hA0 : A (0, 0) = 0 := map_zero A
    have hΦ_atA0 : HasFDerivAt Φ (fderiv ℝ Φ 0) (A (0, 0)) := hA0.symm ▸ hΦ_diff.hasFDerivAt
    exact (hΦ_atA0.comp (0 : ℝ × ℝ) (A.hasFDerivAt (x := (0, 0)))).fderiv
  have h_inl : fderiv ℝ Ψ (0, 0) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ = 0 := by
    ext
    simp only [hΨ'_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, zero_apply,
      hA_apply, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, mul_one, hLu]
  have h_inr_eq : fderiv ℝ Ψ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      (-‖a‖) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp only [hΨ'_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, smul_apply,
      ContinuousLinearMap.id_apply, hA_apply, Complex.ofReal_zero, Complex.ofReal_one, zero_add,
      one_mul, smul_eq_mul, mul_one, hLuI]
  have h_inr_inv : (fderiv ℝ Ψ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [h_inr_eq]
    exact real_mulCLM_isInvertible (neg_ne_zero.mpr hanorm_pos.ne')
  let hΨ_strict := hΨ_at.hasStrictFDerivAt_fderiv one_ne_zero
  let φ : ℝ → ℝ := hΨ_strict.implicitFunctionOfProdDomain h_inr_inv
  have hφ_cd : ContDiffAt ℝ 1 φ 0 := by
    simpa only [ContDiffAt.implicitFunction_def] using
      hΨ_at.contDiffAt_implicitFunction one_ne_zero h_inr_inv
  have hφ_tend : Tendsto φ (𝓝 0) (𝓝 0) :=
    hΨ_strict.tendsto_implicitFunctionOfProdDomain h_inr_inv
  have hφ0 : φ 0 = 0 := eq_of_tendsto_nhds hφ_tend
  have hφ_strict := hΨ_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain h_inr_inv
  have hφ_deriv0 : deriv φ 0 = 0 := by
    have hf0 : HasDerivAt φ 0 0 := by
      have hfd := hφ_strict.hasFDerivAt
      rw [h_inl, ContinuousLinearMap.comp_zero, neg_zero] at hfd
      simpa only [zero_apply] using hfd.hasDerivAt
    exact hf0.deriv
  have hΨ_zero_ev : ∀ᶠ x in 𝓝 0, Ψ (x, φ x) = 0 := by
    refine (hΨ_strict.eventually_apply_implicitFunctionOfProdDomain h_inr_inv).mono fun x hx ↦ ?_
    have hA0 : A (0, 0) = 0 := map_zero A
    have hΨ0 : Ψ (0, 0) = 0 := by simp [Ψ, hA0, hΦ0]
    exact hx.trans hΨ0
  obtain ⟨U₁, hU₁_nhds, hφ_onU₁⟩ := hφ_cd.contDiffOn le_rfl (by simp)
  have hcont_dΨ : ContinuousOn (fun p ↦ fderiv ℝ Ψ p (0, 1)) S :=
    (hΨ_on.continuousOn_fderiv_of_isOpen hS_open le_rfl).clm_apply continuousOn_const
  have h0_dΨ_neg : fderiv ℝ Ψ (0, 0) (0, 1) < 0 := by
    have hval : fderiv ℝ Ψ (0, 0) (0, 1) = -‖a‖ := by
      have := DFunLike.congr_fun h_inr_eq 1
      simpa using this
    linarith [hanorm_pos]
  have hS_neg_nhds : {p : ℝ × ℝ | p ∈ S ∧ fderiv ℝ Ψ p (0, 1) < 0} ∈ 𝓝 (0, 0) := by
    have h_ev := (hcont_dΨ (0, 0) h0S).continuousAt (hS_open.mem_nhds h0S)
    filter_upwards [hS_open.mem_nhds h0S, h_ev.eventually (gt_mem_nhds h0_dΨ_neg)] with p hpS hpneg
    exact ⟨hpS, hpneg⟩
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hS_neg_nhds
  let r₁' := r₁ / 2
  have hr₁' : 0 < r₁' := half_pos hr₁
  have hbox : ∀ p ∈ Ioo (-r₁') r₁' ×ˢ Ioo (-r₁') r₁',
      p ∈ S ∧ fderiv ℝ Ψ p (0, 1) < 0 := fun p hp ↦ by
    apply hr₁_ball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    dsimp only [r₁'] at hp
    constructor <;>
    · rw [Real.dist_eq, sub_zero, abs_lt]
      have hsub := hp.1
      have hsub2 := hp.2
      constructor <;> linarith [hsub.1, hsub.2, hsub2.1, hsub2.2]
  have h_x_nhds : {x : ℝ | x ∈ U₁ ∧ Ψ (x, φ x) = 0 ∧ φ x ∈ Ioo (-r₁') r₁'} ∈ 𝓝 (0 : ℝ) :=
    inter_mem hU₁_nhds (inter_mem hΨ_zero_ev (hφ_tend.eventually (isOpen_Ioo.mem_nhds ⟨by linarith,
      by linarith⟩)))
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.mem_nhds_iff.mp h_x_nhds
  obtain ⟨r₃, hr₃, hr₃_ball⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds h0W)
  let r₀ : ℝ := min r₁' (min r₂ r₃)
  have hr₀ : 0 < r₀ := lt_min hr₁' (lt_min hr₂ hr₃)
  refine ⟨hΩo, u, r₀, φ, hu_norm, hr₀, ?_, hφ0, hφ_deriv0, ?_⟩
  · refine hφ_onU₁.mono fun x hx ↦ ?_
    have hx2 : x ∈ Metric.ball (0 : ℝ) r₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hx.1, min_le_right r₁' (min r₂ r₃), min_le_left r₂ r₃],
        by linarith [hx.2, min_le_right r₁' (min r₂ r₃), min_le_left r₂ r₃]⟩
    exact (hr₂_ball hx2).1
  · ext w
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hwΩ, hw_ball⟩
      have hwW : w ∈ W := hr₃_ball (Metric.ball_subset_ball
        (le_trans (min_le_right _ _) (min_le_right _ _)) hw_ball)
      have hwΦ : Φ w < 0 := by
        have hmem : w ∈ Ω ∩ W := ⟨hwΩ, hwW⟩
        rw [hΩW] at hmem
        exact hmem.2
      refine ⟨hw_ball, ?_⟩
      let x : ℝ := (w / u).re
      let y : ℝ := (w / u).im
      have hwu_norm : ‖w / u‖ < r₀ := by
        simpa [hu_norm, div_one] using Metric.mem_ball.mp hw_ball
      have hx_mem : x ∈ Ioo (-r₁') r₁' := by
        have hx_le : |x| ≤ ‖w / u‖ := Complex.abs_re_le_norm (w / u)
        exact abs_lt.mp (lt_of_le_of_lt hx_le (lt_of_lt_of_le hwu_norm (min_le_left _ _)))
      have hy_mem : y ∈ Ioo (-r₁') r₁' := by
        have hy_le : |y| ≤ ‖w / u‖ := Complex.abs_im_le_norm (w / u)
        exact abs_lt.mp (lt_of_le_of_lt hy_le (lt_of_lt_of_le hwu_norm (min_le_left _ _)))
      have hx_ball2 : x ∈ Metric.ball (0 : ℝ) r₂ := by
        have hx_le : |x| ≤ ‖w / u‖ := Complex.abs_re_le_norm (w / u)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hx_le (lt_of_lt_of_le hwu_norm
          (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hφx_zero : Ψ (x, φ x) = 0 := (hr₂_ball hx_ball2).2.1
      have hφx_mem : φ x ∈ Ioo (-r₁') r₁' := (hr₂_ball hx_ball2).2.2
      have hPsi_eq : Ψ (x, y) = Φ w := by
        have hwu : u * (x + y * I) = w := by
          simp only [x, y, Complex.re_add_im, mul_div_cancel₀ w hu_ne]
        simp [Ψ, hA_apply, hwu]
      have h_anti : StrictAntiOn (fun t ↦ Ψ (x, t)) (Ioo (-r₁') r₁') := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo (-r₁') r₁') ?_ ?_
        · intro t ht
          have htS : (x, t) ∈ S := (hbox (x, t) ⟨hx_mem, ht⟩).1
          have hcd := (hΨ_on.contDiffAt (hS_open.mem_nhds htS)).continuousAt
          exact (hcd.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
        · intro t ht
          rw [interior_Ioo] at ht
          have hp := hbox (x, t) ⟨hx_mem, ht⟩
          have hdiff : DifferentiableAt ℝ Ψ (x, t) :=
            (hΨ_on.contDiffAt (hS_open.mem_nhds hp.1)).differentiableAt one_ne_zero
          have hline : HasDerivAt (fun s ↦ Ψ (x, s)) (fderiv ℝ Ψ (x, t) (0, 1)) t :=
            hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
          rw [hline.deriv]
          exact hp.2
      exact (h_anti.lt_iff_gt hy_mem hφx_mem).mp (by simpa [hPsi_eq, hφx_zero] using hwΦ)
    · rintro ⟨hw_ball, hw_epi⟩
      have hwW : w ∈ W := hr₃_ball (Metric.ball_subset_ball
        (le_trans (min_le_right _ _) (min_le_right _ _)) hw_ball)
      let x : ℝ := (w / u).re
      let y : ℝ := (w / u).im
      have hwu_norm : ‖w / u‖ < r₀ := by
        simpa [hu_norm, div_one] using Metric.mem_ball.mp hw_ball
      have hx_mem : x ∈ Ioo (-r₁') r₁' := by
        have hx_le : |x| ≤ ‖w / u‖ := Complex.abs_re_le_norm (w / u)
        exact abs_lt.mp (lt_of_le_of_lt hx_le (lt_of_lt_of_le hwu_norm (min_le_left _ _)))
      have hy_mem : y ∈ Ioo (-r₁') r₁' := by
        have hy_le : |y| ≤ ‖w / u‖ := Complex.abs_im_le_norm (w / u)
        exact abs_lt.mp (lt_of_le_of_lt hy_le (lt_of_lt_of_le hwu_norm (min_le_left _ _)))
      have hx_ball2 : x ∈ Metric.ball (0 : ℝ) r₂ := by
        have hx_le : |x| ≤ ‖w / u‖ := Complex.abs_re_le_norm (w / u)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hx_le (lt_of_lt_of_le hwu_norm
          (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hφx_zero : Ψ (x, φ x) = 0 := (hr₂_ball hx_ball2).2.1
      have hφx_mem : φ x ∈ Ioo (-r₁') r₁' := (hr₂_ball hx_ball2).2.2
      have hPsi_eq : Ψ (x, y) = Φ w := by
        have hwu : u * (x + y * I) = w := by
          simp only [x, y, Complex.re_add_im, mul_div_cancel₀ w hu_ne]
        simp [Ψ, hA_apply, hwu]
      have h_anti : StrictAntiOn (fun t ↦ Ψ (x, t)) (Ioo (-r₁') r₁') := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo (-r₁') r₁') ?_ ?_
        · intro t ht
          have htS : (x, t) ∈ S := (hbox (x, t) ⟨hx_mem, ht⟩).1
          have hcd := (hΨ_on.contDiffAt (hS_open.mem_nhds htS)).continuousAt
          exact (hcd.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
        · intro t ht
          rw [interior_Ioo] at ht
          have hp := hbox (x, t) ⟨hx_mem, ht⟩
          have hdiff : DifferentiableAt ℝ Ψ (x, t) :=
            (hΨ_on.contDiffAt (hS_open.mem_nhds hp.1)).differentiableAt one_ne_zero
          have hline : HasDerivAt (fun s ↦ Ψ (x, s)) (fderiv ℝ Ψ (x, t) (0, 1)) t :=
            hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
          rw [hline.deriv]
          exact hp.2
      have hwΦ : Φ w < 0 := by
        rw [← hPsi_eq, ← hφx_zero]
        exact h_anti hφx_mem hy_mem hw_epi
      have hmem : w ∈ Ω ∩ W := by
        rw [hΩW]
        exact ⟨hwW, hwΦ⟩
      exact ⟨hmem.1, hw_ball⟩

/-- Conversely, an open set locally coinciding near `0` with a rotated `C¹` epigraph satisfies
`HasC1BoundaryAtZero`. -/
theorem hasC1BoundaryAtZero_of_rotated_epigraph {Ω : Set ℂ} (hΩ : HasC1EpigraphAtZero Ω) :
    HasC1BoundaryAtZero Ω := by
  obtain ⟨hΩo, u, r₀, φ, hu_norm, hr₀, hφ, hφ0, hφ', hΩ_eq⟩ := hΩ
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  let W : Set ℂ := Metric.ball (0 : ℂ) r₀
  let rotInv : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℝ ℂ) u⁻¹)
  let reRot : ℂ →L[ℝ] ℝ := Complex.reCLM.comp rotInv
  let imRot : ℂ →L[ℝ] ℝ := Complex.imCLM.comp rotInv
  have hreRot (w : ℂ) : reRot w = (w / u).re := by
    simp [reRot, rotInv, div_eq_inv_mul]
  have himRot (w : ℂ) : imRot w = (w / u).im := by
    simp [imRot, rotInv, div_eq_inv_mul]
  let Φ : ℂ → ℝ := fun w ↦ φ (w / u).re - (w / u).im
  have hΦ_eq : Φ = fun w ↦ φ (reRot w) - imRot w := by
    ext w
    simp [Φ, hreRot, himRot]
  have hΦ_cd : ContDiffOn ℝ 1 Φ W := by
    rw [hΦ_eq]
    have hcomp : ContDiffOn ℝ 1 (fun w ↦ φ (reRot w)) W := by
      refine hφ.comp reRot.contDiff.contDiffOn fun w hw ↦ ?_
      have hwu : ‖w / u‖ < r₀ := by
        simpa [hu_norm, div_one] using Metric.mem_ball.mp hw
      have hre_lt : |(w / u).re| < r₀ := lt_of_le_of_lt (Complex.abs_re_le_norm (w / u)) hwu
      rw [hreRot]
      exact abs_lt.mp hre_lt
    exact hcomp.sub imRot.contDiff.contDiffOn
  have hΦ0 : Φ 0 = 0 := by
    simp [Φ, hφ0]
  have hΦ_diff0 : DifferentiableAt ℝ Φ 0 := (hΦ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hr₀))).differentiableAt one_ne_zero
  have hD0 : fderiv ℝ Φ 0 ≠ 0 := by
    have hφ_diff0 : DifferentiableAt ℝ φ 0 :=
      (hφ.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hr₀⟩)).differentiableAt one_ne_zero
    have hfderiv_φ0 : fderiv ℝ φ 0 = 0 := by
      ext
      simp [hφ']
    have hf_comp : HasFDerivAt (fun w ↦ φ (reRot w)) ((fderiv ℝ φ 0).comp reRot) 0 := by
      have hre0 : reRot 0 = 0 := map_zero reRot
      have h1 : HasFDerivAt φ (fderiv ℝ φ 0) (reRot 0) := hre0.symm ▸ hφ_diff0.hasFDerivAt
      exact h1.comp 0 reRot.hasFDerivAt
    rw [hfderiv_φ0, ContinuousLinearMap.zero_comp] at hf_comp
    have hf_Φ : HasFDerivAt Φ (-imRot) 0 := by
      have hsub := (hf_comp.sub imRot.hasFDerivAt).congr_of_eventuallyEq (f₁ := Φ)
        (Eventually.of_forall fun w ↦ by simp [Φ, hreRot, himRot])
      convert hsub using 1
      rw [zero_sub]
    intro hzero
    have hval := DFunLike.congr_fun (hzero ▸ hf_Φ.fderiv.symm) (u * I)
    simp only [zero_apply, neg_apply, himRot, mul_div_cancel_left₀ _ hu_ne, Complex.I_im] at hval
    norm_num at hval
  have hΩW : Ω ∩ W = {w ∈ W | Φ w < 0} := by
    rw [show W = Metric.ball 0 r₀ from rfl, hΩ_eq]
    ext w
    simp [Φ]
  exact ⟨hΩo, mem_frontier_of_local_sublevel (Metric.mem_ball_self hr₀) Metric.isOpen_ball
    hΦ_diff0 hΦ0 hD0 hΩW, W, Φ, Metric.isOpen_ball, Metric.mem_ball_self hr₀, hΦ_cd, hΦ0,
    hD0, hΩW⟩

/-- Equivalence between `HasC1BoundaryAtZero` and `HasC1EpigraphAtZero`. -/
theorem hasC1BoundaryAtZero_iff_hasC1EpigraphAtZero (Ω : Set ℂ) :
    HasC1BoundaryAtZero Ω ↔ HasC1EpigraphAtZero Ω :=
  ⟨HasC1BoundaryAtZero.exists_rotated_epigraph, hasC1BoundaryAtZero_of_rotated_epigraph⟩

end C1Boundary

/-! ### Angular slice geometry and half-domain asymptotics -/

section HalfDomainAsymptotics

private lemma image_circleMap_Ioc_two_pi {ρ : ℝ} (hρ : 0 < ρ) :
    circleMap 0 ρ '' Ioc 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) ρ := by
  ext w
  simp only [mem_image, mem_Ioc, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨θ, -, rfl⟩
    simp [norm_circleMap_zero, abs_of_pos hρ]
  · intro hw
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      linarith
    have hrep : circleMap 0 ρ w.arg = w := by
      simpa [circleMap, hw] using Complex.norm_mul_exp_arg_mul_I w
    have harg := Complex.arg_mem_Ioc w
    by_cases hpos : 0 < w.arg
    · exact ⟨w.arg, ⟨hpos, harg.2.trans (by linarith [Real.pi_pos])⟩, hrep⟩
    · refine ⟨w.arg + 2 * Real.pi, ⟨by linarith [harg.1], by linarith⟩, ?_⟩
      simpa [periodic_circleMap 0 ρ w.arg] using hrep

private lemma setOf_sin_gt_eq_Ioo {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    {θ ∈ Ioc 0 (2 * Real.pi) | c < Real.sin θ} = Ioo (Real.arcsin c) (Real.pi - Real.arcsin c) := by
  set α := Real.arcsin c
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr hc0
  have hα_lt : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hc1
  have hsin_α : Real.sin α = c := Real.sin_arcsin (by linarith) hc1.le
  ext θ
  simp only [mem_ofPred_eq, mem_Ioc, mem_Ioo]
  constructor
  · rintro ⟨⟨hθ0, hθ2π⟩, hsin⟩
    have hsin_pos : 0 < Real.sin θ := lt_of_le_of_lt hc0 hsin
    have hθ_lt_pi : θ < Real.pi := by
      by_contra hpi
      push Not at hpi
      rcases eq_or_lt_of_le hpi with rfl | hgt
      · simp at hsin_pos
      · rcases eq_or_lt_of_le hθ2π with rfl | hlt2π
        · simp at hsin_pos
        · have hneg : Real.sin (θ - 2 * Real.pi) < 0 :=
            Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
          rw [Real.sin_sub_two_pi] at hneg
          linarith
    rcases le_or_gt θ (Real.pi / 2) with hle | hgt
    · have hα_lt_θ : α < θ := by
        by_contra hle'
        push Not at hle'
        have hle_sin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα_lt.le hle'
        linarith
      exact ⟨hα_lt_θ, by linarith⟩
    · have hθ'_le : Real.pi - θ < Real.pi / 2 := by linarith
      have hα_lt_θ' : α < Real.pi - θ := by
        by_contra hle'
        push Not at hle'
        have hle_sin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα_lt.le hle'
        rw [Real.sin_pi_sub] at hle_sin
        linarith
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases le_or_gt θ (Real.pi / 2) with hle | hgt
    · rw [← hsin_α]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle h1
    · rw [← hsin_α, ← Real.sin_pi_sub θ]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma setOf_sin_ge_neg_eq_sdiff {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    {θ ∈ Ioc 0 (2 * Real.pi) | -c ≤ Real.sin θ} =
      Ioc 0 (2 * Real.pi) \ Ioo (Real.pi + Real.arcsin c) (2 * Real.pi - Real.arcsin c) := by
  set α := Real.arcsin c
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr hc0
  have hα_lt : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hc1
  have hsub :
      {θ ∈ Ioc 0 (2 * Real.pi) | Real.sin θ < -c} =
        Ioo (Real.pi + α) (2 * Real.pi - α) := by
    ext θ
    simp only [mem_ofPred_eq, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨⟨hθ0, hθ2π⟩, hsin⟩
      have hsin_neg : Real.sin θ < 0 := by linarith
      have hpi_lt : Real.pi < θ := by
        by_contra hle
        push Not at hle
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le hle
        linarith
      have hlt_2pi : θ < 2 * Real.pi := by
        rcases eq_or_lt_of_le hθ2π with rfl | hlt
        · simp at hsin_neg
        · exact hlt
      have hmem_gt : θ - Real.pi ∈ {φ ∈ Ioc 0 (2 * Real.pi) | c < Real.sin φ} := by
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [Real.sin_sub_pi]
        linarith
      rw [setOf_sin_gt_eq_Ioo hc0 hc1, mem_Ioo] at hmem_gt
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hmem : θ - Real.pi ∈ Ioo α (Real.pi - α) := ⟨by linarith, by linarith⟩
      rw [← setOf_sin_gt_eq_Ioo hc0 hc1, mem_ofPred_eq] at hmem
      refine ⟨⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
      rw [Real.sin_sub_pi] at hmem
      linarith
  calc {θ ∈ Ioc 0 (2 * Real.pi) | -c ≤ Real.sin θ}
      = Ioc 0 (2 * Real.pi) \ {θ ∈ Ioc 0 (2 * Real.pi) | Real.sin θ < -c} := by
        ext θ
        simp only [mem_ofPred_eq, Set.mem_sdiff]
        exact ⟨fun h ↦ ⟨h.1, fun h' ↦ not_lt.mpr h.2 h'.2⟩,
          fun h ↦ ⟨h.1, not_lt.mp fun hlt ↦ h.2 ⟨h.1, hlt⟩⟩⟩
    _ = Ioc 0 (2 * Real.pi) \ Ioo (Real.pi + α) (2 * Real.pi - α) := by rw [hsub]

private lemma volumeReal_setOf_sin_gt {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    volume.real {θ ∈ Ioc 0 (2 * Real.pi) | c < Real.sin θ} = Real.pi - 2 * Real.arcsin c := by
  rw [setOf_sin_gt_eq_Ioo hc0 hc1, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal]
  · ring
  · have hα_lt := Real.arcsin_lt_pi_div_two.mpr hc1
    linarith

private lemma volumeReal_setOf_sin_ge_neg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    volume.real {θ ∈ Ioc 0 (2 * Real.pi) | -c ≤ Real.sin θ} = Real.pi + 2 * Real.arcsin c := by
  set α := Real.arcsin c
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr hc0
  have hα_lt : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hc1
  have hsub : Ioo (Real.pi + α) (2 * Real.pi - α) ⊆ Ioc 0 (2 * Real.pi) := fun θ hθ ↦
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hfin : volume (Ioc 0 (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  rw [setOf_sin_ge_neg_eq_sdiff hc0 hc1, measureReal_sdiff hsub measurableSet_Ioo hfin,
    measureReal_def, measureReal_def, Real.volume_Ioc, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma hausdorffMeasure_sphere_inter_eq_rotation {Ω : Set ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (ρ : ℝ) :
    μH[1] (Ω ∩ Metric.sphere (0 : ℂ) ρ) =
      μH[1] (((fun z ↦ u * z) ⁻¹' Ω) ∩ Metric.sphere (0 : ℂ) ρ) := by
  let u₀ : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let R : ℂ ≃ᵢ ℂ := (rotation u₀).toIsometryEquiv
  have hR_img : R '' (((fun z ↦ u * z) ⁻¹' Ω) ∩ Metric.sphere (0 : ℂ) ρ) =
      Ω ∩ Metric.sphere (0 : ℂ) ρ := by
    ext w
    simp only [mem_image, mem_inter_iff, mem_preimage, Metric.mem_sphere, dist_zero_right, R,
      LinearIsometryEquiv.coe_toIsometryEquiv, rotation_apply]
    constructor
    · rintro ⟨z, ⟨hzΩ, hzρ⟩, rfl⟩
      exact ⟨hzΩ, by simpa [norm_mul, hu] using hzρ⟩
    · rintro ⟨hwΩ, hwρ⟩
      refine ⟨w / u, ⟨?_, ?_⟩, ?_⟩
      · have hu_ne : u ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hu
          norm_num at hu
        simpa [mul_div_cancel₀ w hu_ne] using hwΩ
      · simpa [norm_div, hu] using hwρ
      · have hu_ne : u ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hu
          norm_num at hu
        exact mul_div_cancel₀ w hu_ne
  rw [← hR_img, R.hausdorffMeasure_image]

private lemma volume_ball_inter_eq_rotation {Ω : Set ℂ} {u : ℂ} (hu : ‖u‖ = 1) (ρ : ℝ) :
    volume (Ω ∩ Metric.ball (0 : ℂ) ρ) =
      volume (((fun z ↦ u * z) ⁻¹' Ω) ∩ Metric.ball (0 : ℂ) ρ) := by
  let u₀ : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let R := rotation u₀
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  have hpre : R ⁻¹' (Ω ∩ Metric.ball (0 : ℂ) ρ) =
      ((fun z ↦ u * z) ⁻¹' Ω) ∩ Metric.ball (0 : ℂ) ρ := by
    ext z
    simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, dist_zero_right, R, rotation_apply]
    have hnorm : ‖(u₀ : ℂ) * z‖ = ‖z‖ := by simp [u₀, hu]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hnorm ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hnorm.symm ▸ h2⟩⟩
  rw [← hpre, hmp.measure_preimage_emb R.toHomeomorph.isOpenEmbedding.measurableEmbedding]

private lemma measurable_volumeReal_slice {Ω₀ : Set ℂ} (hΩ₀ : IsOpen Ω₀) :
    Measurable (fun r : ℝ ↦ volume.real {θ ∈ Ioc 0 (2 * Real.pi) | circleMap 0 r θ ∈ Ω₀}) := by
  let S : Set (ℝ × ℝ) := {p | circleMap 0 p.1 p.2 ∈ Ω₀}
  have hcont : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
    have h1 : (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) =
        fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I) := by
      ext p
      simp [circleMap]
    rw [h1]
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const))
  have hS_meas : MeasurableSet S := (hΩ₀.preimage hcont).measurableSet
  have hmeas_fun : Measurable (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS_meas
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable (fun r : ℝ ↦ ∫⁻ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, θ) ∂ν) :=
    hmeas_fun.lintegral_prod_right'
  have heq : (fun r : ℝ ↦ volume.real {θ ∈ Ioc 0 (2 * Real.pi) | circleMap 0 r θ ∈ Ω₀}) =
      fun r ↦ (∫⁻ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, θ) ∂ν).toReal := by
    ext r
    have hset : {θ : ℝ | (r, θ) ∈ S} ∩ Ioc 0 (2 * Real.pi) =
        {θ ∈ Ioc 0 (2 * Real.pi) | circleMap 0 r θ ∈ Ω₀} := by
      ext θ
      simp [S, and_comm]
    have hSr : MeasurableSet {θ : ℝ | (r, θ) ∈ S} :=
      hS_meas.preimage (measurable_const.prodMk measurable_id)
    rw [measureReal_def, ← hset]
    congr 1
    calc volume ({θ : ℝ | (r, θ) ∈ S} ∩ Ioc 0 (2 * Real.pi))
        = ν {θ : ℝ | (r, θ) ∈ S} := by rw [Measure.restrict_apply hSr]
      _ = ∫⁻ θ : ℝ, ({θ : ℝ | (r, θ) ∈ S}).indicator (fun _ ↦ (1 : ℝ≥0∞)) θ ∂ν := by
          rw [lintegral_indicator hSr, setLIntegral_const, one_mul]
      _ = ∫⁻ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, θ) ∂ν := by
          refine lintegral_congr fun θ ↦ ?_
          by_cases h : (r, θ) ∈ S <;> simp [h]
  rw [heq]
  exact hm.ennreal_toReal

/-- **Half-domain asymptotics**: if `Ω ⊆ ℂ` has a `C¹` boundary near `0`, then
`μH[1].real (Ω ∩ sphere 0 ρ) = π * ρ + o(ρ)` and
`volume.real (Ω ∩ ball 0 ρ) = (π / 2) * ρ ^ 2 + o(ρ ^ 2)` as `ρ → 0⁺`. -/
theorem lemma_half_domain_asymptotics {Ω : Set ℂ} (hΩ : HasC1BoundaryAtZero Ω) :
    (fun ρ : ℝ ↦ (μH[1]).real (Ω ∩ Metric.sphere (0 : ℂ) ρ) - Real.pi * ρ) =o[𝓝[>] 0] id ∧
      (fun ρ : ℝ ↦ volume.real (Ω ∩ Metric.ball (0 : ℂ) ρ) - (Real.pi / 2) * ρ ^ 2) =o[𝓝[>] 0]
        (fun ρ ↦ ρ ^ 2) := by
  obtain ⟨hΩo, u, r₀, φ, hu_norm, hr₀, hφ, hφ0, hφ', hΩ_eq⟩ := hΩ.exists_rotated_epigraph
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  let Ω₀ : Set ℂ := (fun z ↦ u * z) ⁻¹' Ω
  have hΩ₀_open : IsOpen Ω₀ := hΩo.preimage (continuous_const.mul continuous_id)
  have hΩ₀_eq : Ω₀ ∩ Metric.ball 0 r₀ = {z ∈ Metric.ball 0 r₀ | φ z.re < z.im} := by
    ext z
    simp only [Ω₀, mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    have hnorm : ‖u * z‖ = ‖z‖ := by simp [hu_norm]
    constructor
    · rintro ⟨hzΩ, hz_ball⟩
      have hmem : u * z ∈ Ω ∩ Metric.ball 0 r₀ := by
        refine ⟨hzΩ, ?_⟩
        rw [Metric.mem_ball, dist_zero_right, hnorm]
        exact hz_ball
      rw [hΩ_eq] at hmem
      refine ⟨hz_ball, ?_⟩
      simpa [mul_div_cancel_left₀ _ hu_ne] using hmem.2
    · rintro ⟨hz_ball, hz_epi⟩
      have hmem : u * z ∈ {w ∈ Metric.ball 0 r₀ | φ (w / u).re < (w / u).im} := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, hnorm]
          exact hz_ball
        · simpa [mul_div_cancel_left₀ _ hu_ne] using hz_epi
      rw [← hΩ_eq] at hmem
      exact ⟨hmem.1, hz_ball⟩
  let δ : ℝ → ℝ := fun ρ ↦ sSup ((fun x ↦ |φ x|) '' Icc (-ρ) ρ)
  have hδ_bdd {ρ : ℝ} (hρ : ρ < r₀) : BddAbove ((fun x ↦ |φ x|) '' Icc (-ρ) ρ) := by
    have hsub : Icc (-ρ) ρ ⊆ Ioo (-r₀) r₀ := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcont : ContinuousOn (fun x ↦ |φ x|) (Icc (-ρ) ρ) :=
      (hφ.continuousOn.mono hsub).abs
    exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hδ_nn {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < r₀) : 0 ≤ δ ρ := by
    have h0_mem : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, hρ0⟩
    have hmem : |φ 0| ∈ (fun x ↦ |φ x|) '' Icc (-ρ) ρ := ⟨0, h0_mem, rfl⟩
    simpa [hφ0] using le_csSup (hδ_bdd hρ1) hmem
  have hφ_le_δ {ρ x : ℝ} (hρ1 : ρ < r₀) (hx : |x| ≤ ρ) : |φ x| ≤ δ ρ := by
    have hx_mem : x ∈ Icc (-ρ) ρ := abs_le.mp hx
    exact le_csSup (hδ_bdd hρ1) ⟨x, hx_mem, rfl⟩
  have hδ_o : δ =o[𝓝[>] 0] id := by
    have hφ_diff : DifferentiableAt ℝ φ 0 :=
      (hφ.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hr₀⟩)).differentiableAt one_ne_zero
    have hderiv0 : HasDerivAt φ 0 0 := by
      simpa [hφ'] using hφ_diff.hasDerivAt
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * φ t) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_add, smul_eq_mul, hφ0, sub_zero] using
        hasDerivAt_iff_tendsto_slope_zero.mp hderiv0
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h_ev0 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x⁻¹ * φ x ∈ Metric.ball (0 : ℝ) c :=
      htend.eventually (Metric.ball_mem_nhds 0 hc)
    have hφ_ev : ∀ᶠ x in 𝓝 (0 : ℝ), |φ x| ≤ c * |x| := by
      rw [eventually_nhdsWithin_iff] at h_ev0
      filter_upwards [h_ev0] with x hx
      by_cases hx0 : x = 0
      · simp [hx0, hφ0]
      · have hball := hx hx0
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_inv] at hball
        calc |φ x| = |x| * (|x|⁻¹ * |φ x|) := by
              rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hx0), one_mul]
          _ ≤ |x| * c := mul_le_mul_of_nonneg_left hball.le (abs_nonneg x)
          _ = c * |x| := mul_comm _ _
    have h_ev := inter_mem hφ_ev (Ioo_mem_nhds (by linarith : -r₀ < 0) hr₀)
    obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp h_ev
    have h_mem : Ioo 0 (min η r₀) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hη hr₀)
    filter_upwards [h_mem] with ρ hρ
    have hρ0 : 0 ≤ ρ := hρ.1.le
    have hρ1 : ρ < r₀ := hρ.2.trans_le (min_le_right _ _)
    have hρ_η : ρ < η := hρ.2.trans_le (min_le_left _ _)
    have hδ_le : δ ρ ≤ c * ρ := by
      refine csSup_le ⟨|φ 0|, ⟨0, ⟨by linarith, hρ0⟩, rfl⟩⟩ ?_
      rintro y ⟨x, hx, rfl⟩
      have hx_abs : |x| ≤ ρ := abs_le.mpr hx
      have hx_ball : x ∈ Metric.ball (0 : ℝ) η := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hx_abs hρ_η
      have h1 : |φ x| ≤ c * |x| := (hη_ball hx_ball).1
      exact h1.trans (mul_le_mul_of_nonneg_left hx_abs hc.le)
    rw [Real.norm_of_nonneg (hδ_nn hρ0 hρ1)]
    simpa [Real.norm_of_nonneg hρ0] using hδ_le
  let E : ℝ → Set ℝ := fun ρ ↦ {θ ∈ Ioc 0 (2 * Real.pi) | circleMap 0 ρ θ ∈ Ω₀}
  have hE_meas (ρ : ℝ) : MeasurableSet (E ρ) :=
    measurableSet_Ioc.inter (hΩ₀_open.measurableSet.preimage (continuous_circleMap 0 ρ).measurable)
  have hL_eq_enn {ρ : ℝ} (hρ : 0 < ρ) :
      μH[1] (Ω ∩ Metric.sphere (0 : ℂ) ρ) = ENNReal.ofReal ρ * volume (E ρ) := by
    rw [hausdorffMeasure_sphere_inter_eq_rotation hu_norm]
    have himg : Ω₀ ∩ Metric.sphere (0 : ℂ) ρ = circleMap 0 ρ '' E ρ := by
      ext w
      constructor
      · rintro ⟨hwΩ, hw_sph⟩
        have hw_img : w ∈ circleMap 0 ρ '' Ioc 0 (2 * Real.pi) := by
          rw [image_circleMap_Ioc_two_pi hρ]
          exact hw_sph
        obtain ⟨θ, hθ, rfl⟩ := hw_img
        exact ⟨θ, ⟨hθ, hwΩ⟩, rfl⟩
      · rintro ⟨θ, ⟨hθ, hwΩ⟩, rfl⟩
        exact ⟨hwΩ, circleMap_mem_sphere 0 hρ.le θ⟩
    rw [himg, hausdorffMeasure_one_image_eq_lintegral (hE_meas ρ)
      (fun θ _ ↦ (hasDerivAt_circleMap 0 ρ θ).differentiableAt)
      (fun θ _ ↦ by
        rw [(hasDerivAt_circleMap 0 ρ θ).deriv]
        exact mul_ne_zero (circleMap_ne_center hρ.ne') Complex.I_ne_zero)
      (by
        have hinj : InjOn (circleMap 0 ρ) (Ioc 0 (2 * Real.pi)) := by
          rw [← uIoc_of_le Real.two_pi_pos.le]
          exact injOn_circleMap_of_abs_sub_le hρ.ne'
            (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])
        exact hinj.mono fun _ h ↦ h.1)]
    have hderiv_norm : ∀ θ ∈ E ρ, ‖deriv (circleMap 0 ρ) θ‖ₑ = ENNReal.ofReal ρ := fun θ _ ↦ by
      rw [(hasDerivAt_circleMap 0 ρ θ).deriv, ← ofReal_norm, norm_mul,
        Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hρ]
    rw [setLIntegral_congr_fun (hE_meas ρ) hderiv_norm, setLIntegral_const]
  have hL_eq {ρ : ℝ} (hρ : 0 < ρ) :
      (μH[1]).real (Ω ∩ Metric.sphere (0 : ℂ) ρ) = ρ * volume.real (E ρ) := by
    rw [measureReal_def, hL_eq_enn hρ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.le,
      measureReal_def]
  have hE_sand {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < r₀) :
      {θ ∈ Ioc 0 (2 * Real.pi) | δ ρ / ρ < Real.sin θ} ⊆ E ρ ∧
        E ρ ⊆ {θ ∈ Ioc 0 (2 * Real.pi) | -(δ ρ / ρ) ≤ Real.sin θ} := by
    constructor
    · rintro θ ⟨hθ, hsin⟩
      refine ⟨hθ, ?_⟩
      have hw_ball : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ0]
        exact hρ1
      have hre_le : |(circleMap 0 ρ θ).re| ≤ ρ := by
        rw [circleMap_zero_re, abs_mul, abs_of_pos hρ0]
        exact mul_le_of_le_one_right hρ0.le (Real.abs_cos_le_one θ)
      have hphi_le : φ (circleMap 0 ρ θ).re ≤ δ ρ :=
        (le_abs_self _).trans (hφ_le_δ hρ1 hre_le)
      have him_gt : δ ρ < (circleMap 0 ρ θ).im := by
        rw [circleMap_zero_im]
        exact (div_lt_iff₀' hρ0).mp hsin
      have hmem : circleMap 0 ρ θ ∈ {z ∈ Metric.ball 0 r₀ | φ z.re < z.im} :=
        ⟨hw_ball, lt_of_le_of_lt hphi_le him_gt⟩
      rw [← hΩ₀_eq] at hmem
      exact hmem.1
    · rintro θ ⟨hθ, hwΩ⟩
      refine ⟨hθ, ?_⟩
      have hw_ball : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ0]
        exact hρ1
      have hmem : circleMap 0 ρ θ ∈ Ω₀ ∩ Metric.ball 0 r₀ := ⟨hwΩ, hw_ball⟩
      rw [hΩ₀_eq] at hmem
      have hre_le : |(circleMap 0 ρ θ).re| ≤ ρ := by
        rw [circleMap_zero_re, abs_mul, abs_of_pos hρ0]
        exact mul_le_of_le_one_right hρ0.le (Real.abs_cos_le_one θ)
      have hneg_le : -δ ρ ≤ φ (circleMap 0 ρ θ).re :=
        neg_le_of_abs_le (hφ_le_δ hρ1 hre_le)
      have him_gt : -δ ρ < ρ * Real.sin θ := by
        have := lt_of_le_of_lt hneg_le hmem.2
        simpa [circleMap_zero_im] using this
      have hdiv : -(δ ρ / ρ) < Real.sin θ := by
        rw [← neg_div, div_lt_iff₀' hρ0]
        exact him_gt
      exact hdiv.le
  have hdiv_tendsto : Tendsto (fun ρ ↦ δ ρ / ρ) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have h_ev := (Asymptotics.isLittleO_iff.mp hδ_o) (half_pos hε)
    obtain ⟨η, hη, hη_mem⟩ := Metric.mem_nhdsWithin_iff.mp h_ev
    refine ⟨min η r₀, lt_min hη hr₀, fun ρ hρ1 hρ2 ↦ ?_⟩
    have hρ0 : 0 < ρ := hρ1
    have hρ_lt : |ρ| < min η r₀ := by simpa [Real.dist_eq, sub_zero] using hρ2
    have hρ_r₀ : ρ < r₀ := lt_of_le_of_lt (le_abs_self ρ) (lt_of_lt_of_le hρ_lt (min_le_right _ _))
    have hρ_ball : ρ ∈ Metric.ball (0 : ℝ) η ∩ Ioi 0 := by
      refine ⟨?_, hρ0⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hbound := hη_mem hρ_ball
    change ‖δ ρ‖ ≤ ε / 2 * ‖id ρ‖ at hbound
    rw [Real.norm_of_nonneg (hδ_nn hρ0.le hρ_r₀), id_eq, Real.norm_of_nonneg hρ0.le] at hbound
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hδ_nn hρ0.le hρ_r₀) hρ0.le)]
    exact (div_lt_iff₀ hρ0).mpr (hbound.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hρ0))
  have hE_tendsto : Tendsto (fun ρ ↦ volume.real (E ρ)) (𝓝[>] 0) (𝓝 Real.pi) := by
    have hlow : Tendsto (fun ρ ↦ Real.pi - 2 * Real.arcsin (δ ρ / ρ)) (𝓝[>] 0) (𝓝 Real.pi) := by
      have h1 := (Real.continuous_arcsin.continuousAt.tendsto.comp hdiv_tendsto).const_mul (2 : ℝ)
      simpa [Real.arcsin_zero] using tendsto_const_nhds.sub h1
    have hupp : Tendsto (fun ρ ↦ Real.pi + 2 * Real.arcsin (δ ρ / ρ)) (𝓝[>] 0) (𝓝 Real.pi) := by
      have h1 := (Real.continuous_arcsin.continuousAt.tendsto.comp hdiv_tendsto).const_mul (2 : ℝ)
      simpa [Real.arcsin_zero] using tendsto_const_nhds.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hr₀, hdiv_tendsto.eventually (gt_mem_nhds one_pos)] with
        ρ hρ hlt1
      have hc0 : 0 ≤ δ ρ / ρ := div_nonneg (hδ_nn hρ.1.le hρ.2) hρ.1.le
      rw [← volumeReal_setOf_sin_gt hc0 hlt1]
      have hsub : E ρ ⊆ Ioc 0 (2 * Real.pi) := fun _ h ↦ h.1
      exact measureReal_mono (hE_sand hρ.1 hρ.2).1
        (ne_of_lt ((measure_mono hsub).trans_lt (by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top)))
    · filter_upwards [Ioo_mem_nhdsGT hr₀, hdiv_tendsto.eventually (gt_mem_nhds one_pos)] with
        ρ hρ hlt1
      have hc0 : 0 ≤ δ ρ / ρ := div_nonneg (hδ_nn hρ.1.le hρ.2) hρ.1.le
      rw [← volumeReal_setOf_sin_ge_neg hc0 hlt1]
      have hsub : {θ ∈ Ioc 0 (2 * Real.pi) | -(δ ρ / ρ) ≤ Real.sin θ} ⊆ Ioc 0 (2 * Real.pi) :=
        fun _ h ↦ h.1
      exact measureReal_mono (hE_sand hρ.1 hρ.2).2
        (ne_of_lt ((measure_mono hsub).trans_lt (by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top)))
  have hL_o : (fun ρ : ℝ ↦ (μH[1]).real (Ω ∩ Metric.sphere (0 : ℂ) ρ) - Real.pi * ρ) =o[𝓝[>] 0]
      id := by
    have ho1 : (fun ρ ↦ volume.real (E ρ) - Real.pi) =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [hE_tendsto.eventually (Metric.ball_mem_nhds Real.pi hc)] with ρ hρ
      rw [Real.norm_eq_abs, norm_one, mul_one]
      rw [Real.dist_eq] at hρ
      exact hρ.le
    have hmul : (fun ρ : ℝ ↦ ρ * (volume.real (E ρ) - Real.pi)) =o[𝓝[>] 0] (fun ρ ↦ ρ * 1) :=
      (isBigO_refl id (𝓝[>] 0)).mul_isLittleO ho1
    refine hmul.congr' ?_ (Eventually.of_forall fun ρ ↦ mul_one ρ)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [hL_eq hρ]
    ring
  have hA_eq {ρ : ℝ} (hρ : 0 < ρ) :
      volume.real (Ω ∩ Metric.ball (0 : ℂ) ρ) = ∫ r in Ioo 0 ρ, r * volume.real (E r) := by
    have hL0_enn {r : ℝ} (hr : 0 < r) :
        μH[1] (Ω₀ ∩ Metric.sphere (0 : ℂ) r) = ENNReal.ofReal (r * volume.real (E r)) := by
      have h1 := hL_eq_enn hr
      rw [hausdorffMeasure_sphere_inter_eq_rotation hu_norm] at h1
      have hsub : E r ⊆ Ioc 0 (2 * Real.pi) := fun _ h ↦ h.1
      rw [h1, measureReal_def, ENNReal.ofReal_mul hr.le, ENNReal.ofReal_toReal]
      exact ne_of_lt ((measure_mono hsub).trans_lt (by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top))
    have hvol_eq : volume (Ω ∩ Metric.ball (0 : ℂ) ρ) =
        ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal (r * volume.real (E r)) := by
      rw [volume_ball_inter_eq_rotation hu_norm,
        TauCeti.volume_inter_ball_eq_lintegral_Ioo_euclideanHausdorffMeasure_inter_sphere
          (0 : ℂ) ρ hΩ₀_open.measurableSet.nullMeasurableSet]
      simp only [Complex.finrank_real_complex, Nat.add_one_sub_one,
        Measure.euclideanHausdorffMeasure_one]
      exact setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hL0_enn hr.1
    have hmeas_g : Measurable (fun r : ℝ ↦ r * volume.real (E r)) :=
      measurable_id.mul (measurable_volumeReal_slice hΩ₀_open)
    have hint_g : IntegrableOn (fun r : ℝ ↦ r * volume.real (E r)) (Ioo 0 ρ) := by
      refine MeasureTheory.Measure.integrableOn_of_bounded (M := ρ * (2 * Real.pi))
        (by simp [Real.volume_Ioo]) hmeas_g.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
      have hE_le : volume.real (E r) ≤ 2 * Real.pi := by
        have hsub : E r ⊆ Ioc 0 (2 * Real.pi) := fun _ h ↦ h.1
        have hfin : volume (Ioc 0 (2 * Real.pi)) ≠ ⊤ := by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top.ne
        calc volume.real (E r) ≤ volume.real (Ioc 0 (2 * Real.pi)) := measureReal_mono hsub hfin
          _ = 2 * Real.pi := by
              rw [measureReal_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
              ring
      have hnn : 0 ≤ r * volume.real (E r) := mul_nonneg hr.1.le measureReal_nonneg
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_mul hr.2.le hE_le measureReal_nonneg hρ.le
    have hofReal :
        ENNReal.ofReal (∫ r in Ioo 0 ρ, r * volume.real (E r)) =
          volume (Ω ∩ Metric.ball (0 : ℂ) ρ) := by
      rw [hvol_eq]
      exact ofReal_integral_eq_lintegral_ofReal hint_g
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          mul_nonneg hr.1.le measureReal_nonneg)
    have hnn_int : 0 ≤ ∫ r in Ioo 0 ρ, r * volume.real (E r) :=
      setIntegral_nonneg measurableSet_Ioo fun r hr ↦ mul_nonneg hr.1.le measureReal_nonneg
    rw [measureReal_def, ← hofReal, ENNReal.toReal_ofReal hnn_int]
  have hA_o :
      (fun ρ : ℝ ↦ volume.real (Ω ∩ Metric.ball (0 : ℂ) ρ) - (Real.pi / 2) * ρ ^ 2) =o[𝓝[>] 0]
        (fun ρ ↦ ρ ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hE_tendsto c hc
    filter_upwards [Ioo_mem_nhdsGT hδ₁] with ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have hpi_int : (Real.pi / 2) * ρ ^ 2 = ∫ r in Ioo 0 ρ, r * Real.pi := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hρ0.le,
        intervalIntegral.integral_mul_const, integral_id]
      ring
    have hint_E : IntegrableOn (fun r : ℝ ↦ r * volume.real (E r)) (Ioo 0 ρ) := by
      have hmeas_g : Measurable (fun r : ℝ ↦ r * volume.real (E r)) :=
        measurable_id.mul (measurable_volumeReal_slice hΩ₀_open)
      refine MeasureTheory.Measure.integrableOn_of_bounded (M := ρ * (2 * Real.pi))
        (by simp [Real.volume_Ioo]) hmeas_g.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
      have hE_le : volume.real (E r) ≤ 2 * Real.pi := by
        have hsub : E r ⊆ Ioc 0 (2 * Real.pi) := fun _ h ↦ h.1
        have hfin : volume (Ioc 0 (2 * Real.pi)) ≠ ⊤ := by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top.ne
        calc volume.real (E r) ≤ volume.real (Ioc 0 (2 * Real.pi)) := measureReal_mono hsub hfin
          _ = 2 * Real.pi := by
              rw [measureReal_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
              ring
      rw [Real.norm_of_nonneg (mul_nonneg hr.1.le measureReal_nonneg)]
      exact mul_le_mul hr.2.le hE_le measureReal_nonneg hρ0.le
    have hint_pi : IntegrableOn (fun r : ℝ ↦ r * Real.pi) (Ioo 0 ρ) :=
      ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hint_c : IntegrableOn (fun r : ℝ ↦ r * c) (Ioo 0 ρ) :=
      ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hint_sub : IntegrableOn (fun r ↦ r * (volume.real (E r) - Real.pi)) (Ioo 0 ρ) :=
      (hint_E.sub hint_pi).congr_fun (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring)
        measurableSet_Ioo
    have hdiff_eq :
        volume.real (Ω ∩ Metric.ball (0 : ℂ) ρ) - (Real.pi / 2) * ρ ^ 2 =
          ∫ r in Ioo 0 ρ, r * (volume.real (E r) - Real.pi) := by
      rw [hA_eq hρ0, hpi_int, ← integral_sub hint_E hint_pi]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      ring
    have hnorm_le :
        ‖volume.real (Ω ∩ Metric.ball (0 : ℂ) ρ) - (Real.pi / 2) * ρ ^ 2‖ ≤
          ∫ r in Ioo 0 ρ, r * c := by
      rw [hdiff_eq]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        hint_sub.norm hint_c measurableSet_Ioo fun r hr ↦ ?_)
      have hr_ball : r ∈ Metric.ball (0 : ℝ) δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
        exact hr.2.trans hρ.2
      have hdist := hδ₁_bound hr.1 hr_ball
      rw [Real.dist_eq] at hdist
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      exact mul_le_mul_of_nonneg_left hdist.le hr.1.le
    have hc_int : ∫ r in Ioo 0 ρ, r * c = (c / 2) * ρ ^ 2 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hρ0.le,
        intervalIntegral.integral_mul_const, integral_id]
      ring
    rw [hc_int] at hnorm_le
    rw [Real.norm_of_nonneg (sq_nonneg ρ)]
    nlinarith [sq_nonneg ρ]
  exact ⟨hL_o, hA_o⟩

/-- Local linear length and quadratic area upper bounds for a `C¹` boundary near `0`. -/
theorem lemma_half_domain_upper_bounds {Ω : Set ℂ} (hΩ : HasC1BoundaryAtZero Ω) :
    ∃ δ₀ > 0, ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ ρ ∈ Ioo 0 δ₀,
      (μH[1]).real (Ω ∩ Metric.sphere (0 : ℂ) ρ) ≤ α * ρ ∧
        volume.real (Ω ∩ Metric.ball (0 : ℂ) ρ) ≤ β * ρ ^ 2 := by
  obtain ⟨hL_o, hA_o⟩ := lemma_half_domain_asymptotics hΩ
  have h1 := (Asymptotics.isLittleO_iff.mp hL_o) zero_lt_one
  have h2 := (Asymptotics.isLittleO_iff.mp hA_o) zero_lt_one
  obtain ⟨δ₁, hδ₁, hδ₁_mem⟩ := Metric.mem_nhdsWithin_iff.mp h1
  obtain ⟨δ₂, hδ₂, hδ₂_mem⟩ := Metric.mem_nhdsWithin_iff.mp h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Real.pi + 1, Real.pi / 2 + 1,
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], fun ρ hρ ↦ ?_⟩
  have hρ1 : ρ ∈ Metric.ball (0 : ℝ) δ₁ ∩ Ioi 0 := by
    refine ⟨?_, hρ.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ.1]
    exact hρ.2.trans_le (min_le_left _ _)
  have hρ2 : ρ ∈ Metric.ball (0 : ℝ) δ₂ ∩ Ioi 0 := by
    refine ⟨?_, hρ.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ.1]
    exact hρ.2.trans_le (min_le_right _ _)
  have hL_bd := hδ₁_mem hρ1
  have hA_bd := hδ₂_mem hρ2
  change ‖(μH[1]).real (Ω ∩ Metric.sphere (0 : ℂ) ρ) - Real.pi * ρ‖ ≤ 1 * ‖id ρ‖ at hL_bd
  change ‖volume.real (Ω ∩ Metric.ball (0 : ℂ) ρ) - Real.pi / 2 * ρ ^ 2‖ ≤ 1 * ‖ρ ^ 2‖ at hA_bd
  rw [one_mul, Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hρ.1.le] at hL_bd
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ρ)] at hA_bd
  constructor
  · linarith [(abs_le.mp hL_bd).2]
  · linarith [(abs_le.mp hA_bd).2]

/-- The image of `e.source ∩ Metric.ball 0 1` under a biholomorphic local coordinate `e` mapping
a boundary point `z₀ ∈ Metric.sphere 0 1` to `0` has `C¹` boundary at `0`. -/
theorem hasC1BoundaryAtZero_of_openPartialHomeomorph_sphere
    {e : OpenPartialHomeomorph ℂ ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (htgt : e.target = Metric.ball 0 r₀)
    {z₀ : ℂ} (hz₀ : z₀ ∈ e.source) (hez₀ : e z₀ = 0) (hz₀_norm : ‖z₀‖ = 1)
    (he : AnalyticOnNhd ℂ e e.source) (hes : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hds : deriv e.symm 0 ≠ 0) :
    HasC1BoundaryAtZero (e '' (e.source ∩ Metric.ball (0 : ℂ) 1)) := by
  let Ω : Set ℂ := e '' (e.source ∩ Metric.ball (0 : ℂ) 1)
  let W : Set ℂ := Metric.ball (0 : ℂ) r₀
  let Φ : ℂ → ℝ := fun w ↦ ‖e.symm w‖ ^ 2 - 1
  have hΩ_open : IsOpen Ω :=
    e.isOpen_image_of_subset_source (e.open_source.inter Metric.isOpen_ball) inter_subset_left
  have h0W : (0 : ℂ) ∈ W := Metric.mem_ball_self hr₀
  have hes_cd : ContDiffOn ℂ 1 e.symm W := hes.contDiffOn_of_completeSpace
  have hΦ_cd : ContDiffOn ℝ 1 Φ W :=
    ((hes_cd.restrict_scalars ℝ).norm_sq (𝕜 := ℝ)).sub contDiffOn_const
  have hsymm0 : e.symm 0 = z₀ := by
    simpa [hez₀] using e.left_inv hz₀
  have hΦ0 : Φ 0 = 0 := by
    simp [Φ, hsymm0, hz₀_norm]
  have hD0 : fderiv ℝ Φ 0 ≠ 0 := by
    have hsymm_c : HasDerivAt e.symm (deriv e.symm 0) 0 :=
      (hes 0 h0W).differentiableAt.hasDerivAt
    have hsymm_r : HasFDerivAt e.symm
        ((ContinuousLinearMap.mul ℝ ℂ (deriv e.symm 0))) 0 := by
      have h1 := hsymm_c.hasFDerivAt.restrictScalars ℝ
      convert h1 using 1
      ext v
      simp [smul_eq_mul, mul_comm]
    have hnorm_sq : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) (2 • innerSL ℝ z₀) (e.symm 0) :=
      hsymm0.symm ▸ (hasStrictFDerivAt_norm_sq z₀).hasFDerivAt
    have hcomp : HasFDerivAt Φ ((2 • innerSL ℝ z₀).comp
        (ContinuousLinearMap.mul ℝ ℂ (deriv e.symm 0))) 0 :=
      (hasFDerivAt_sub_const_iff (1 : ℝ)).mpr (hnorm_sq.comp (0 : ℂ) hsymm_r)
    intro hzero
    have hval := DFunLike.congr_fun (hzero ▸ hcomp.fderiv.symm) (z₀ / deriv e.symm 0)
    simp only [zero_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      ContinuousLinearMap.mul_apply', mul_div_cancel₀ _ hds, real_inner_self_eq_norm_sq,
      hz₀_norm] at hval
    norm_num at hval
  have hΩW : Ω ∩ W = {w ∈ W | Φ w < 0} := by
    ext w
    simp only [Ω, W, Φ, mem_inter_iff, mem_image, Metric.mem_ball, dist_zero_right,
      mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z, ⟨hz_src, hz_ball⟩, rfl⟩, hw_ball⟩
      refine ⟨hw_ball, ?_⟩
      rw [e.left_inv hz_src]
      nlinarith [norm_nonneg z]
    · rintro ⟨hw_ball, hlt⟩
      have hw_tgt : w ∈ e.target := by
        rw [htgt, Metric.mem_ball, dist_zero_right]
        exact hw_ball
      have hz_src : e.symm w ∈ e.source := e.map_target hw_tgt
      have hz_norm : ‖e.symm w‖ < 1 := by
        nlinarith [norm_nonneg (e.symm w)]
      exact ⟨⟨e.symm w, ⟨hz_src, hz_norm⟩, e.right_inv hw_tgt⟩, hw_ball⟩
  have h0_front : (0 : ℂ) ∈ frontier Ω := by
    have h0_not_mem : (0 : ℂ) ∉ Ω := by
      intro h0Ω
      have hmem : (0 : ℂ) ∈ Ω ∩ W := ⟨h0Ω, h0W⟩
      rw [hΩW] at hmem
      linarith [hmem.2]
    have h0_cl : (0 : ℂ) ∈ closure Ω := by
      have htend_in : Tendsto (fun t : ℝ ↦ (1 - t) • z₀) (𝓝[>] 0) (𝓝 z₀) := by
        have hc : Continuous (fun t : ℝ ↦ (1 - t) • z₀) :=
          (continuous_const.sub continuous_id).smul continuous_const
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have htend_e : Tendsto (fun t : ℝ ↦ e ((1 - t) • z₀)) (𝓝[>] 0) (𝓝 0) := by
        rw [← hez₀]
        exact (he z₀ hz₀).continuousAt.tendsto.comp htend_in
      refine mem_closure_of_tendsto htend_e ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, htend_in.eventually (e.open_source.mem_nhds hz₀)]
        with t ht ht_src
      refine ⟨(1 - t) • z₀, ⟨ht_src, ?_⟩, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
        hz₀_norm, mul_one]
      linarith [ht.1]
    exact ⟨h0_cl, fun h ↦ h0_not_mem (interior_subset h)⟩
  exact ⟨hΩ_open, h0_front, W, Φ, Metric.isOpen_ball, h0W, hΦ_cd, hΦ0, hD0, hΩW⟩

end HalfDomainAsymptotics

end Papers.arxiv_2609_02601
