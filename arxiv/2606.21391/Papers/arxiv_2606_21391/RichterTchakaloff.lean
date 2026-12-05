module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Martin Kružík, Stephan Weis,
   "Extreme points and faces in the moment problem", arXiv:2606.21391 (v1),
   https://arxiv.org/abs/2606.21391v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# General Richter–Tchakaloff Theorem and Extended-Real Measure Integration

This module formalizes under standard Lean axioms the measure-space Richter–Tchakaloff theorem for
arbitrary measurable spaces without topological or compactness assumptions, together with the
extended-real integral `∫ f dμ ∈ EReal` and the joint `(p, f)` finitely atomic reduction required
for linear programs over probability measures under moment constraints.

## Main declarations

* `Papers.arxiv_2606_21391.integral_mem_convexHull_range`: for any measurable space `(X, ℱ)`,
  probability measure `μ` on `X`, finite-dimensional real normed vector space `E`, and
  `μ`-integrable map `φ : X → E`, the Bochner integral `∫ x, φ x ∂μ` lies in
  `convexHull ℝ (Set.range φ)`.
* `Papers.arxiv_2606_21391.richter_tchakaloff_fin`: for any probability measure `μ` on `(X, ℱ)`
  and componentwise `μ`-integrable map `p : X → Fin d → ℝ`, there exist `1 ≤ k ≤ d + 1`, injective
  nodes `x : Fin k → X`, and positive weights `w : Fin k → ℝ` summing to `1` such that `p ∘ x` is
  affinely independent and `∑ j, w j • p (x j) = fun i ↦ ∫ y, p y i ∂μ`.
* `Papers.arxiv_2606_21391.erealMeasureIntegral`: extended-real integral of `f : X → EReal` with
  respect to a measure `μ`, accompanied by definitional, Dirac, finite-Dirac-sum, real-coercion,
  shifted-lintegral, monotonicity, and convex-combination APIs (`erealMeasureIntegral_def`,
  `erealMeasureIntegral_zero_measure`, `erealMeasureIntegral_dirac`,
  `erealMeasureIntegral_sum_dirac`, `erealMeasureIntegral_coe_real`,
  `erealMeasureIntegral_eq_add_lintegral_sub`, `erealMeasureIntegral_ne_bot_of_le`,
  `le_erealMeasureIntegral_of_le`, `erealMeasureIntegral_mono`,
  `erealMeasureIntegral_sum_dirac_mono`, `erealMeasureIntegral_smul_add`).
* `Papers.arxiv_2606_21391.exists_finAtomic_moment_and_erealMeasureIntegral_eq`: joint `(p, f)`
  extended-real Richter–Tchakaloff theorem producing `1 ≤ k ≤ d + 2` distinct nodes where `f < ⊤`
  matching both `∫ y, p y ∂μ` and `erealMeasureIntegral f μ`.
* `Papers.arxiv_2606_21391.richter_tchakaloff_unitInterval_example`: non-vacuity verification on
  the continuous uniform Lebesgue probability distribution on `[0, 1] ⊆ ℝ` with polynomial moments
  and an extended-real integrand taking the value `⊤` at `0`.

## Source correspondence

Read against `\label{sec:measure-lp}` (lines 1153–1189 and 1390–1455) of
`2026-06-19T15-Extreme-points-and-faces-in-the-moment-problem.tex`:
* `\label{def:moment-problems}`, `\label{eq:PM-atomic}`–`\label{eq:PM-ext}`:
  `erealMeasureIntegral`, `erealMeasureIntegral_sum_dirac`,
  `erealMeasureIntegral_eq_add_lintegral_sub`, `erealMeasureIntegral_mono`,
  `erealMeasureIntegral_smul_add`.
* Proof of `\label{thm:RTR}` (lines 1422–1440, Richter–Tchakaloff reduction on `(p, f)`):
  `integral_mem_convexHull_range`, `richter_tchakaloff_fin`,
  `exists_finAtomic_moment_and_erealMeasureIntegral_eq`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2606_21391

/-! ### 1. General Richter–Tchakaloff Theorem -/

section RichterTchakaloff

private lemma zero_mem_convexHull_range_sub_imp {X E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : X → E} {y : E} (h0 : (0 : E) ∈ convexHull ℝ (Set.range fun x ↦ φ x - y)) :
    y ∈ convexHull ℝ (Set.range φ) := by
  rw [mem_convexHull_iff] at h0 ⊢
  intro T hT_sub hT_conv
  let T₀ : Set E := {v | v + y ∈ T}
  have hT₀_sub : Set.range (fun x ↦ φ x - y) ⊆ T₀ := by
    rintro _ ⟨x, rfl⟩
    change φ x - y + y ∈ T
    simpa [sub_add_cancel] using hT_sub (Set.mem_range_self x)
  have hT₀_conv : Convex ℝ T₀ := by
    intro u hu v hv a b ha hb hab
    change a • u + b • v + y ∈ T
    have h_eq : a • u + b • v + y = a • (u + y) + b • (v + y) := by
      calc a • u + b • v + y = a • u + b • v + (a + b) • y := by rw [hab, one_smul]
        _ = a • (u + y) + b • (v + y) := by simp [add_smul, smul_add, add_add_add_comm]
    rw [h_eq]
    exact hT_conv hu hv ha hb hab
  simpa [T₀] using h0 T₀ hT₀_sub hT₀_conv

private lemma affineSpan_range_subtype_eq_top {X E : Type*} [AddCommGroup E] [Module ℝ E]
    {ψ : X → E} (h0_aff : (0 : E) ∈ affineSpan ℝ (Set.range ψ)) :
    affineSpan ℝ (Set.range fun x : X ↦
      (⟨ψ x, Submodule.subset_span (Set.mem_range_self x)⟩ : Submodule.span ℝ (Set.range ψ))) =
        ⊤ := by
  set W : Submodule ℝ E := Submodule.span ℝ (Set.range ψ)
  let ψW : X → W := fun x ↦ ⟨ψ x, Submodule.subset_span (Set.mem_range_self x)⟩
  have h_img_lin : W.subtype '' Set.range ψW = Set.range ψ := by
    ext v
    simp [ψW]
  have h_img : W.subtype.toAffineMap '' Set.range ψW = Set.range ψ := h_img_lin
  have h_map : (affineSpan ℝ (Set.range ψW)).map W.subtype.toAffineMap =
      affineSpan ℝ (Set.range ψ) := by
    rw [AffineSubspace.map_span, h_img]
  have h0W : (0 : W) ∈ affineSpan ℝ (Set.range ψW) := by
    rw [← h_map] at h0_aff
    obtain ⟨w, hw, hw0⟩ := AffineSubspace.mem_map.mp h0_aff
    have hw_eq : w = 0 := Subtype.ext (by simpa using hw0)
    exact hw_eq ▸ hw
  have hmap_span : (Submodule.span ℝ (Set.range ψW)).map W.subtype = W := by
    change (Submodule.span ℝ (Set.range ψW)).map W.subtype = Submodule.span ℝ (Set.range ψ)
    rw [← Submodule.span_image, h_img_lin]
  have hspanW : Submodule.span ℝ (Set.range ψW) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw_mem : w.1 ∈ (Submodule.span ℝ (Set.range ψW)).map W.subtype :=
      hmap_span.symm ▸ w.2
    obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hw_mem
    exact Subtype.ext huv ▸ hu
  have hdir_top : (affineSpan ℝ (Set.range ψW)).direction = ⊤ := by
    rw [eq_top_iff, ← hspanW, Submodule.span_le]
    rintro u ⟨x, rfl⟩
    have hu_aff : ψW x ∈ affineSpan ℝ (Set.range ψW) :=
      subset_affineSpan ℝ (Set.range ψW) (Set.mem_range_self x)
    simpa using AffineSubspace.vsub_mem_direction hu_aff h0W
  rw [eq_top_iff]
  intro w _
  have hw_dir : w -ᵥ (0 : W) ∈ (affineSpan ℝ (Set.range ψW)).direction := by
    rw [hdir_top]
    trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hw_dir h0W

private lemma comap_subtype_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    {S : Set X} (hS_meas : MeasurableSet S) (hSc_null : μ Sᶜ = 0) :
    MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.comap (Subtype.val : S → X) μ) := by
  refine ⟨?_⟩
  rw [MeasureTheory.Measure.comap_apply (Subtype.val : S → X) Subtype.val_injective
    (fun t ht ↦ hS_meas.subtype_image ht) _ MeasurableSet.univ, Subtype.coe_image_univ]
  have h_ae : S ∈ MeasureTheory.ae μ := MeasureTheory.mem_ae_iff.mpr hSc_null
  have h_rest : μ.restrict S = μ := MeasureTheory.Measure.restrict_eq_self_of_ae_mem h_ae
  calc μ S = μ.restrict S Set.univ := (MeasureTheory.Measure.restrict_apply_univ S).symm
    _ = μ Set.univ := by rw [h_rest]
    _ = 1 := MeasureTheory.measure_univ

/-- **General Richter–Tchakaloff Theorem (Convex-Hull Form)**: for any measurable space `(X, ℱ)`,
any probability measure `μ` on `X`, any finite-dimensional real normed vector space `E`, and any
`μ`-integrable map `φ : X → E`, the Bochner integral `∫ x, φ x ∂μ` belongs to
`convexHull ℝ (Set.range φ)`. No topological or compactness assumptions on `X` or `Set.range φ`
are required. -/
theorem integral_mem_convexHull_range {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {φ : X → E} (hφ : MeasureTheory.Integrable φ μ) :
    (∫ x, φ x ∂μ) ∈ convexHull ℝ (Set.range φ) := by
  induction hn : Module.finrank ℝ E using Nat.strong_induction_on generalizing X E with
  | _ n ih =>
  let y : E := ∫ x, φ x ∂μ
  let ψ : X → E := fun x ↦ φ x - y
  have hψ : MeasureTheory.Integrable ψ μ := hφ.sub (MeasureTheory.integrable_const y)
  have hψ_int : ∫ x, ψ x ∂μ = 0 := by
    change ∫ x, (φ x - y) ∂μ = 0
    rw [MeasureTheory.integral_sub hφ (MeasureTheory.integrable_const y),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    exact sub_self y
  by_contra h_not_mem
  have h0_not : (0 : E) ∉ convexHull ℝ (Set.range ψ) :=
    fun h0 ↦ h_not_mem (zero_mem_convexHull_range_sub_imp h0)
  have h0_aff : (0 : E) ∈ affineSpan ℝ (Set.range ψ) := by
    rw [← hψ_int]
    exact (affineSpan ℝ (Set.range ψ)).convex.integral_mem
      (affineSpan ℝ (Set.range ψ)).isClosed_of_finiteDimensional
      (Filter.Eventually.of_forall fun x ↦
        subset_affineSpan ℝ (Set.range ψ) (Set.mem_range_self x))
      hψ
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range ψ)
  let ψW : X → W := fun x ↦ ⟨ψ x, Submodule.subset_span (Set.mem_range_self x)⟩
  have haff_top : affineSpan ℝ (Set.range ψW) = ⊤ := affineSpan_range_subtype_eq_top h0_aff
  let K : Set W := convexHull ℝ (Set.range ψW)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range ψW)
  have hK_img : W.subtype '' K = convexHull ℝ (Set.range ψ) := by
    change W.subtype '' convexHull ℝ (Set.range ψW) = convexHull ℝ (Set.range ψ)
    rw [W.subtype.image_convexHull]
    congr 1
    ext v
    simp [ψW]
  have h0W_not : (0 : W) ∉ K := by
    intro h0K
    apply h0_not
    rw [← hK_img]
    exact ⟨0, h0K, map_zero W.subtype⟩
  have h0W_not_int : (0 : W) ∉ interior K := fun h ↦ h0W_not (interior_subset h)
  obtain ⟨w₀, hw₀⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr haff_top
  obtain ⟨l₀, hl₀⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior h0W_not_int
  let L : W →L[ℝ] ℝ := -l₀
  have hL_pos : ∀ u ∈ interior K, 0 < L u := by
    intro u hu
    have hlt : l₀ u < 0 := by simpa using hl₀ u hu
    simp [L, hlt]
  have hL_nonneg_K : ∀ z ∈ K, 0 ≤ L z := by
    intro z hz
    have hz_cl : z ∈ closure (interior K) := by
      rw [hK_conv.closure_interior_eq_closure_of_nonempty_interior ⟨w₀, hw₀⟩]
      exact subset_closure hz
    exact closure_minimal (fun u hu ↦ (hL_pos u hu).le)
      (isClosed_le continuous_const L.continuous) hz_cl
  have hL_nonneg : ∀ x : X, 0 ≤ L (ψW x) := fun x ↦
    hL_nonneg_K (ψW x) (subset_convexHull ℝ (Set.range ψW) (Set.mem_range_self x))
  obtain ⟨pW, hpW⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let PW : E →L[ℝ] W := pW.toContinuousLinearMap
  have hPW_eq : ψW = fun x ↦ PW (ψ x) := by
    ext1 x
    have h_id := LinearMap.congr_fun hpW (ψW x)
    exact h_id.symm
  have hψW : MeasureTheory.Integrable ψW μ := by
    rw [hPW_eq]
    exact PW.integrable_comp hψ
  have hψW_int : ∫ x, ψW x ∂μ = 0 := by
    rw [hPW_eq, PW.integral_comp_comm hψ, hψ_int, map_zero]
  have hL_int : ∫ x, L (ψW x) ∂μ = 0 := by
    rw [L.integral_comp_comm hψW, hψW_int, map_zero]
  have hL_ae : ∀ᵐ x ∂μ, L (ψW x) = 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg hL_nonneg (L.integrable_comp hψW)).mp hL_int
  have h_null : μ {x : X | L (ψW x) ≠ 0} = 0 := MeasureTheory.ae_iff.mp hL_ae
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := MeasureTheory.exists_measurable_superset_of_null h_null
  let S : Set X := Nᶜ
  have hS_meas : MeasurableSet S := hN_meas.compl
  have hSc_null : μ Sᶜ = 0 := by simpa [S] using hN_null
  have hx_ker : ∀ x ∈ S, ψW x ∈ LinearMap.ker L.toLinearMap := by
    intro x hxS
    have hx_not_N : x ∉ N := hxS
    have hx_eq : ¬ L (ψW x) ≠ 0 := fun hne ↦ hx_not_N (hN_sub hne)
    push Not at hx_eq
    exact hx_eq
  let V : Submodule ℝ W := LinearMap.ker L.toLinearMap
  have hV_lt : Module.finrank ℝ V < n := by
    have h_rn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have h_range_pos : 0 < Module.finrank ℝ (LinearMap.range L.toLinearMap) := by
      have : Nontrivial (LinearMap.range L.toLinearMap) :=
        ⟨⟨0, ⟨L w₀, LinearMap.mem_range_self L.toLinearMap w₀⟩,
          fun h_eq ↦ (hL_pos w₀ hw₀).ne (congrArg Subtype.val h_eq)⟩⟩
      exact Module.finrank_pos
    have hW_le : Module.finrank ℝ W ≤ n := hn ▸ Submodule.finrank_le W
    change Module.finrank ℝ (LinearMap.ker L.toLinearMap) < n
    omega
  let μS : MeasureTheory.Measure S := MeasureTheory.Measure.comap Subtype.val μ
  let _ : MeasureTheory.IsProbabilityMeasure μS :=
    comap_subtype_isProbabilityMeasure hS_meas hSc_null
  have hS_ae : S ∈ MeasureTheory.ae μ := MeasureTheory.mem_ae_iff.mpr hSc_null
  have h_rest : μ.restrict S = μ := MeasureTheory.Measure.restrict_eq_self_of_ae_mem hS_ae
  have h_map_μS : MeasureTheory.Measure.map Subtype.val μS = μ := by
    rw [(MeasurableEmbedding.subtype_coe hS_meas).map_comap, Subtype.range_coe, h_rest]
  have hψW_S : MeasureTheory.Integrable (fun x : S ↦ ψW x.1) μS := by
    change MeasureTheory.Integrable (ψW ∘ Subtype.val) μS
    rw [← (MeasurableEmbedding.subtype_coe hS_meas).integrable_map_iff, h_map_μS]
    exact hψW
  have hψW_S_int : ∫ x : S, ψW x.1 ∂μS = 0 := by
    rw [MeasureTheory.integral_subtype_comap hS_meas ψW, h_rest, hψW_int]
  obtain ⟨qV, hqV⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let QV : W →L[ℝ] V := qV.toContinuousLinearMap
  let ψV : S → V := fun x ↦ ⟨ψW x.1, hx_ker x.1 x.2⟩
  have hQV_eq : ψV = fun x : S ↦ QV (ψW x.1) := by
    ext1 x
    have h_id := LinearMap.congr_fun hqV (ψV x)
    exact h_id.symm
  have hψV : MeasureTheory.Integrable ψV μS := by
    rw [hQV_eq]
    exact QV.integrable_comp hψW_S
  have hψV_int : ∫ x : S, ψV x ∂μS = 0 := by
    rw [hQV_eq, QV.integral_comp_comm hψW_S, hψW_S_int, map_zero]
  have h0V_mem : (0 : V) ∈ convexHull ℝ (Set.range ψV) := by
    rw [← hψV_int]
    exact ih (Module.finrank ℝ V) hV_lt μS hψV rfl
  let ιVE : V →ₗ[ℝ] E := W.subtype.comp V.subtype
  have h0E_mem : ιVE 0 ∈ ιVE '' convexHull ℝ (Set.range ψV) := ⟨0, h0V_mem, rfl⟩
  rw [map_zero, ιVE.image_convexHull] at h0E_mem
  have h_sub : ιVE '' Set.range ψV ⊆ Set.range ψ := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x.1, rfl⟩
  exact h0_not (convexHull_mono h_sub h0E_mem)

/-- **General Richter–Tchakaloff Theorem (Finitely Atomic Form)**: for any measurable space
`(X, ℱ)`, probability measure `μ` on `X`, dimension `d : ℕ`, and componentwise `μ`-integrable map
`p : X → Fin d → ℝ`, there exist `1 ≤ k ≤ d + 1`, an injective node tuple `x : Fin k → X`, and
strictly positive weights `w : Fin k → ℝ` summing to `1` such that `j ↦ p (x j)` is affinely
independent in `ℝ^d` and matches the moment vector `fun i ↦ ∫ y, p y i ∂μ`. -/
theorem richter_tchakaloff_fin {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {d : ℕ} {p : X → Fin d → ℝ}
    (hp : ∀ i, MeasureTheory.Integrable (fun x ↦ p x i) μ) :
    ∃ (k : ℕ) (x : Fin k → X) (w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ d + 1 ∧ Function.Injective x ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧
      AffineIndependent ℝ (fun j ↦ p (x j)) ∧
      ∑ j, w j • p (x j) = fun i ↦ ∫ y, p y i ∂μ := by
  have hp_pi : MeasureTheory.Integrable p μ := MeasureTheory.integrable_pi_iff.mpr hp
  have hp_int_eq : (∫ y, p y ∂μ) = fun i ↦ ∫ y, p y i ∂μ := by
    ext i
    simpa using ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).integral_comp_comm hp_pi).symm
  have h_mem : (fun i ↦ ∫ y, p y i ∂μ) ∈ convexHull ℝ (Set.range p) := by
    rw [← hp_int_eq]
    exact integral_mem_convexHull_range μ hp_pi
  obtain ⟨ι, hι_fin, z, α, hz_sub, hz_aff, hα_pos, hα_sum1, hα_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h_mem
  let _ : Fintype ι := hι_fin
  have hι_ne : Nonempty ι := by
    by_contra hne
    simp [not_nonempty_iff.mp hne] at hα_sum1
  let k : ℕ := Fintype.card ι
  have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr hι_ne
  have hk_le : k ≤ d + 1 := by
    calc k ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := hz_aff.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (Fin d → ℝ) + 1 := Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = d + 1 := by rw [Module.finrank_fin_fun]
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  have hz_mem : ∀ j : Fin k, ∃ xj : X, p xj = z (e j) := fun j ↦
    hz_sub (Set.mem_range_self (e j))
  choose x hx using hz_mem
  let w : Fin k → ℝ := fun j ↦ α (e j)
  have hpx_eq : (fun j ↦ p (x j)) = z ∘ e := funext hx
  have h_aff : AffineIndependent ℝ (fun j ↦ p (x j)) := by
    rw [hpx_eq]
    exact hz_aff.comp_embedding e.toEmbedding
  have hx_inj : Function.Injective x :=
    Function.Injective.of_comp (f := p) h_aff.injective
  refine ⟨k, x, w, hk_pos, hk_le, hx_inj, fun j ↦ hα_pos (e j), ?_, h_aff, ?_⟩
  · exact (e.sum_comp α).trans hα_sum1
  · calc ∑ j, w j • p (x j) = ∑ j, α (e j) • z (e j) := by simp [w, hx]
      _ = ∑ i, α i • z i := e.sum_comp (fun i ↦ α i • z i)
      _ = fun i ↦ ∫ y, p y i ∂μ := hα_eq

end RichterTchakaloff

/-! ### 2. Extended-Real Measure Integration `erealMeasureIntegral` -/

section ERealMeasureIntegral

/-- Extended-real integral `∫ f dμ ∈ EReal` of `f : X → EReal` with respect to a measure `μ`,
defined as the difference of the lower Lebesgue integrals of the positive and negative parts of `f`
in `EReal`. -/
noncomputable def erealMeasureIntegral {X : Type*} [MeasurableSpace X]
    (f : X → EReal) (μ : MeasureTheory.Measure X) : EReal :=
  (∫⁻ x, (f x).toENNReal ∂μ).toEReal - (∫⁻ x, (-f x).toENNReal ∂μ).toEReal

/-- Definitional unfolding of `erealMeasureIntegral`. -/
theorem erealMeasureIntegral_def {X : Type*} [MeasurableSpace X]
    (f : X → EReal) (μ : MeasureTheory.Measure X) :
    erealMeasureIntegral f μ =
      (∫⁻ x, (f x).toENNReal ∂μ).toEReal - (∫⁻ x, (-f x).toENNReal ∂μ).toEReal := by
  rfl

/-- Integrating any extended-real map against the zero measure yields `0`. -/
@[simp]
theorem erealMeasureIntegral_zero_measure {X : Type*} [MeasurableSpace X] (f : X → EReal) :
    erealMeasureIntegral f 0 = 0 := by
  simp [erealMeasureIntegral]

private lemma toENNReal_toEReal_eq_coe_toReal {u : ℝ≥0∞} (hu : u ≠ ⊤) :
    u.toEReal = (u.toReal : EReal) := by
  lift u to NNReal using hu
  rfl

private lemma toENNReal_mono {x y : EReal} (hxy : x ≤ y) : x.toENNReal ≤ y.toENNReal := by
  rcases le_total x 0 with hx0 | hx0
  · simp [EReal.toENNReal_of_nonpos hx0]
  · have hy0 : 0 ≤ y := hx0.trans hxy
    have h_coe : (x.toENNReal : EReal) ≤ (y.toENNReal : EReal) := by
      rwa [EReal.coe_toENNReal hx0, EReal.coe_toENNReal hy0]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h_coe

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, EReal.coe_add, ih, Finset.sum_insert hat]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact EReal.add_ne_bot_iff.mpr ⟨hg a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_eq_top_of_mem_eq_top {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg_bot : ∀ i ∈ s, g i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : g i₀ = ⊤) :
    ∑ i ∈ s, g i = ⊤ := by
  classical
  rw [← Finset.insert_erase hi₀, Finset.sum_insert (Finset.notMem_erase i₀ s), htop, add_comm]
  refine EReal.add_top_of_ne_bot ?_
  exact ereal_sum_ne_bot _ fun i hi ↦ hg_bot i (Finset.mem_of_mem_erase hi)

private lemma ereal_coe_nonneg_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {z : EReal} (hz : z ≠ ⊥) :
    (c : EReal) * z ≠ ⊥ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · induction z using EReal.rec with
    | bot => exact absurd rfl hz
    | coe r =>
      rw [← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    | top =>
      rw [EReal.coe_mul_top_of_pos hc_pos]
      exact top_ne_bot

/-- On a measurable space with measurable singletons, the extended-real integral of any map
`f : X → EReal` with `f a ≠ ⊥` against `Measure.dirac a` equals `f a`, without any measurability
assumption on `f`. -/
theorem erealMeasureIntegral_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {a : X} {f : X → EReal} (hf : f a ≠ ⊥) :
    erealMeasureIntegral f (MeasureTheory.Measure.dirac a) = f a := by
  rw [erealMeasureIntegral, MeasureTheory.lintegral_dirac, MeasureTheory.lintegral_dirac]
  induction hfa : f a using EReal.rec with
  | bot => exact absurd hfa hf
  | coe r =>
    have h_neg : (-(r : EReal)).toENNReal = ENNReal.ofReal (-r) := by
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [EReal.real_coe_toENNReal, h_neg]
    change (ENNReal.ofReal r : EReal) - (ENNReal.ofReal (-r) : EReal) = (r : EReal)
    rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, ← EReal.coe_sub]
    congr 1
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right hr, max_eq_left (by linarith)]
      ring
  | top =>
    simp

/-- On a measurable space with measurable singletons, the extended-real integral of any map
`f : X → EReal` avoiding `⊥` against a nonnegative finite linear combination of Dirac measures
equals `∑ j, (w j : EReal) * f (x j)`, without any measurability assumption on `f`. -/
theorem erealMeasureIntegral_sum_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {k : ℕ} {x : Fin k → X} {w : Fin k → ℝ} {f : X → EReal}
    (hw : ∀ j, 0 ≤ w j) (hf : ∀ y, f y ≠ ⊥) :
    erealMeasureIntegral f (∑ j, ENNReal.ofReal (w j) • MeasureTheory.Measure.dirac (x j)) =
      ∑ j, (w j : EReal) * f (x j) := by
  rw [erealMeasureIntegral, MeasureTheory.lintegral_finsetSum_measure,
    MeasureTheory.lintegral_finsetSum_measure]
  simp only [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac, smul_eq_mul]
  set P : ℝ≥0∞ := ∑ j, ENNReal.ofReal (w j) * (f (x j)).toENNReal
  set N : ℝ≥0∞ := ∑ j, ENNReal.ofReal (w j) * (-f (x j)).toENNReal
  have hN_term_lt : ∀ j : Fin k, ENNReal.ofReal (w j) * (-f (x j)).toENNReal < ⊤ := by
    intro j
    have hneg_ne_top : (-f (x j)).toENNReal ≠ ⊤ := by
      rw [EReal.toENNReal_ne_top_iff, ne_eq, EReal.neg_eq_top_iff]
      exact hf (x j)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hneg_ne_top.lt_top
  have hN_lt_top : N < ⊤ := ENNReal.sum_lt_top.mpr fun j _ ↦ hN_term_lt j
  by_cases h_exists_top : ∃ j : Fin k, 0 < w j ∧ f (x j) = ⊤
  · obtain ⟨j₀, hj₀_pos, hj₀_top⟩ := h_exists_top
    have hP_top : P = ⊤ := by
      rw [ENNReal.sum_eq_top]
      refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      rw [hj₀_top, EReal.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hj₀_pos).ne']
    have hLHS : P.toEReal - N.toEReal = ⊤ := by
      rw [hP_top, toENNReal_toEReal_eq_coe_toReal hN_lt_top.ne]
      exact EReal.top_sub_coe _
    have hRHS : ∑ j, (w j : EReal) * f (x j) = ⊤ := by
      refine ereal_sum_eq_top_of_mem_eq_top Finset.univ
        (fun j _ ↦ ereal_coe_nonneg_mul_ne_bot (hw j) (hf (x j))) (Finset.mem_univ j₀) ?_
      rw [hj₀_top, EReal.coe_mul_top_of_pos hj₀_pos]
    rw [hLHS, hRHS]
  · push Not at h_exists_top
    have hP_term_lt : ∀ j : Fin k, ENNReal.ofReal (w j) * (f (x j)).toENNReal < ⊤ := by
      intro j
      rcases (hw j).eq_or_lt with hw0 | hw_pos
      · simp [← hw0]
      · have hne_top : (f (x j)).toENNReal ≠ ⊤ :=
          EReal.toENNReal_ne_top_iff.mpr (h_exists_top j hw_pos)
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hne_top.lt_top
    have hP_lt_top : P < ⊤ := ENNReal.sum_lt_top.mpr fun j _ ↦ hP_term_lt j
    rw [toENNReal_toEReal_eq_coe_toReal hP_lt_top.ne, toENNReal_toEReal_eq_coe_toReal hN_lt_top.ne,
      ← EReal.coe_sub]
    have hP_real : P.toReal = ∑ j, w j * ((f (x j)).toENNReal).toReal := by
      rw [ENNReal.toReal_sum (fun j _ ↦ (hP_term_lt j).ne)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases (hw j).eq_or_lt with hw0 | hw_pos
      · simp [← hw0]
      · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw j)]
    have hN_real : N.toReal = ∑ j, w j * ((-f (x j)).toENNReal).toReal := by
      rw [ENNReal.toReal_sum (fun j _ ↦ (hN_term_lt j).ne)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw j)]
    rw [hP_real, hN_real, ← Finset.sum_sub_distrib, ereal_coe_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (hw j).eq_or_lt with hw0 | hw_pos
    · simp [← hw0]
    · have hj_ne_top : f (x j) ≠ ⊤ := h_exists_top j hw_pos
      have hj_ne_bot : f (x j) ≠ ⊥ := hf (x j)
      set r : ℝ := (f (x j)).toReal
      have hfx : f (x j) = (r : EReal) := (EReal.coe_toReal hj_ne_top hj_ne_bot).symm
      have h_neg : (-f (x j)).toENNReal = ENNReal.ofReal (-r) := by
        rw [hfx, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      rw [h_neg, hfx, EReal.real_coe_toENNReal, ← EReal.coe_mul]
      congr 1
      rcases le_total 0 r with hr | hr
      · rw [ENNReal.toReal_ofReal hr, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero]
        ring
      · rw [ENNReal.ofReal_of_nonpos hr, ENNReal.toReal_zero, ENNReal.toReal_ofReal (by linarith)]
        ring

/-- For a `μ`-integrable real-valued function `g : X → ℝ`, the extended-real integral of
`x ↦ (g x : EReal)` agrees with `((∫ x, g x ∂μ : ℝ) : EReal)`. -/
theorem erealMeasureIntegral_coe_real {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {g : X → ℝ} (hg : MeasureTheory.Integrable g μ) :
    erealMeasureIntegral (fun x ↦ (g x : EReal)) μ = ((∫ x, g x ∂μ : ℝ) : EReal) := by
  rw [erealMeasureIntegral]
  have h_pos_eq : (fun x ↦ ((g x : EReal)).toENNReal) = fun x ↦ ENNReal.ofReal (g x) := by
    ext x; exact EReal.real_coe_toENNReal (g x)
  have h_neg_eq : (fun x ↦ (-(g x : EReal)).toENNReal) = fun x ↦ ENNReal.ofReal (-g x) := by
    ext x; rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [h_pos_eq, h_neg_eq]
  have h_pos_lt : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) < ⊤ := hg.lintegral_lt_top
  have h_neg_lt : (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) < ⊤ := hg.neg.lintegral_lt_top
  rw [toENNReal_toEReal_eq_coe_toReal h_pos_lt.ne, toENNReal_toEReal_eq_coe_toReal h_neg_lt.ne,
    ← EReal.coe_sub, MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]

private lemma toENNReal_add_ofReal_neg_eq {y : EReal} {M : ℝ} (hM : (M : EReal) ≤ y) :
    y.toENNReal + ENNReal.ofReal (-M) =
      (y - (M : EReal)).toENNReal + (-y).toENNReal + ENNReal.ofReal M := by
  induction y using EReal.rec with
  | bot => exact absurd hM (not_le_of_gt (EReal.bot_lt_coe M))
  | coe r =>
    have hMr : M ≤ r := EReal.coe_le_coe_iff.mp hM
    have h_sub : ((r : EReal) - (M : EReal)).toENNReal = ENNReal.ofReal (r - M) := by
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    have h_neg : (-(r : EReal)).toENNReal = ENNReal.ofReal (-r) := by
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [EReal.real_coe_toENNReal, h_sub, h_neg]
    have hr0 : ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by simp
    have hnr0 : ENNReal.ofReal (-r) = ENNReal.ofReal (max (-r) 0) := by simp
    have hM0 : ENNReal.ofReal M = ENNReal.ofReal (max M 0) := by simp
    have hnM0 : ENNReal.ofReal (-M) = ENNReal.ofReal (max (-M) 0) := by simp
    rw [hr0, hnM0, hnr0, hM0, ← ENNReal.ofReal_add (le_max_right r 0) (le_max_right (-M) 0),
      ← ENNReal.ofReal_add (sub_nonneg.mpr hMr) (le_max_right (-r) 0),
      ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hMr) (le_max_right (-r) 0))
        (le_max_right M 0)]
    congr 1
    have h_id1 : r - M + max (-r) 0 + max M 0 = (r + max (-r) 0) + (-M + max M 0) := by ring
    have h_id_r : r + max (-r) 0 = max r 0 := by
      rcases le_total 0 r with ht | ht
      · rw [max_eq_left ht, max_eq_right (by linarith)]; ring
      · rw [max_eq_right ht, max_eq_left (by linarith)]; ring
    have h_id_M : -M + max M 0 = max (-M) 0 := by
      rcases le_total 0 M with ht | ht
      · rw [max_eq_left ht, max_eq_right (by linarith)]; ring
      · rw [max_eq_right ht, max_eq_left (by linarith)]; ring
    rw [h_id1, h_id_r, h_id_M]
  | top =>
    have h_sub_top : (⊤ : EReal) - (M : EReal) = ⊤ := EReal.top_sub_coe M
    simp [h_sub_top]

/-- For a probability measure `μ` and a measurable map `f : X → EReal` bounded below by a real
constant `M`, the extended-real integral satisfies the shifted nonnegative representation
`erealMeasureIntegral f μ = (M : EReal) + (∫⁻ x, (f x - M).toENNReal ∂μ).toEReal`. -/
theorem erealMeasureIntegral_eq_add_lintegral_sub {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {f : X → EReal} (hf_meas : Measurable f) {M : ℝ} (hM : ∀ x, (M : EReal) ≤ f x) :
    erealMeasureIntegral f μ =
      (M : EReal) + (∫⁻ x, (f x - (M : EReal)).toENNReal ∂μ).toEReal := by
  have hf_neg_meas : Measurable (fun x ↦ -f x) := continuous_neg.measurable.comp hf_meas
  have hf_sub_meas : Measurable (fun x ↦ f x - (M : EReal)) := by
    change Measurable (fun x ↦ f x + -(M : EReal))
    exact hf_meas.add measurable_const
  set P : ℝ≥0∞ := ∫⁻ x, (f x).toENNReal ∂μ
  set N : ℝ≥0∞ := ∫⁻ x, (-f x).toENNReal ∂μ
  set D : ℝ≥0∞ := ∫⁻ x, (f x - (M : EReal)).toENNReal ∂μ
  have h_pt : (fun x ↦ (f x).toENNReal + ENNReal.ofReal (-M)) =
      fun x ↦ (f x - (M : EReal)).toENNReal + (-f x).toENNReal + ENNReal.ofReal M := by
    ext x
    exact toENNReal_add_ofReal_neg_eq (hM x)
  have h_lint : P + ENNReal.ofReal (-M) = D + N + ENNReal.ofReal M := by
    have h1 : ∫⁻ x, ((f x).toENNReal + ENNReal.ofReal (-M)) ∂μ = P + ENNReal.ofReal (-M) := by
      rw [MeasureTheory.lintegral_add_left hf_meas.ereal_toENNReal,
        MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    have h_sum_meas :
        Measurable (fun x ↦ (f x - (M : EReal)).toENNReal + (-f x).toENNReal) := by
      fun_prop
    have h2 : ∫⁻ x, ((f x - (M : EReal)).toENNReal + (-f x).toENNReal + ENNReal.ofReal M) ∂μ =
        D + N + ENNReal.ofReal M := by
      rw [MeasureTheory.lintegral_add_left h_sum_meas,
        MeasureTheory.lintegral_add_left hf_sub_meas.ereal_toENNReal,
        MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    rw [← h1, ← h2, h_pt]
  have hN_le : N ≤ ENNReal.ofReal (-M) := by
    calc N ≤ ∫⁻ _, ENNReal.ofReal (-M) ∂μ := by
          refine MeasureTheory.lintegral_mono fun x ↦ ?_
          have h_le : (-f x).toENNReal ≤ (-(M : EReal)).toENNReal :=
            toENNReal_mono (EReal.neg_le_neg_iff.mpr (hM x))
          rwa [← EReal.coe_neg, EReal.real_coe_toENNReal] at h_le
      _ = ENNReal.ofReal (-M) := by
          rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  have hN_lt_top : N < ⊤ := hN_le.trans_lt ENNReal.ofReal_lt_top
  rw [erealMeasureIntegral_def]
  change P.toEReal - N.toEReal = (M : EReal) + D.toEReal
  rcases eq_or_ne D ⊤ with hD_top | hD_ne_top
  · have hP_top : P = ⊤ := by
      rw [hD_top, top_add, top_add] at h_lint
      rcases ENNReal.add_eq_top.mp h_lint with hP | hM_top
      · exact hP
      · exact absurd hM_top ENNReal.ofReal_ne_top
    rw [hD_top, hP_top, toENNReal_toEReal_eq_coe_toReal hN_lt_top.ne]
    simp
  · have hRHS_lt_top : D + N + ENNReal.ofReal M < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hD_ne_top.lt_top, hN_lt_top⟩,
        ENNReal.ofReal_lt_top⟩
    have hP_lt_top : P < ⊤ :=
      (le_self_add.trans_eq h_lint).trans_lt hRHS_lt_top
    rw [toENNReal_toEReal_eq_coe_toReal hP_lt_top.ne, toENNReal_toEReal_eq_coe_toReal hN_lt_top.ne,
      toENNReal_toEReal_eq_coe_toReal hD_ne_top, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    have h_real := congrArg ENNReal.toReal h_lint
    rw [ENNReal.toReal_add hP_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨hD_ne_top.lt_top, hN_lt_top⟩).ne
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hD_ne_top hN_lt_top.ne] at h_real
    have hM_diff : (ENNReal.ofReal M).toReal - (ENNReal.ofReal (-M)).toReal = M := by
      rcases le_total 0 M with hM0 | hM0
      · rw [ENNReal.toReal_ofReal hM0, ENNReal.ofReal_of_nonpos (by linarith),
          ENNReal.toReal_zero]
        ring
      · rw [ENNReal.ofReal_of_nonpos hM0, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (by linarith)]
        ring
    linarith

/-- For a probability measure `μ` and a measurable map `f : X → EReal` bounded below by a real
constant `M`, the extended-real integral satisfies `(M : EReal) ≤ erealMeasureIntegral f μ`. -/
theorem le_erealMeasureIntegral_of_le {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {f : X → EReal} (hf_meas : Measurable f) {M : ℝ} (hM : ∀ x, (M : EReal) ≤ f x) :
    (M : EReal) ≤ erealMeasureIntegral f μ := by
  rw [erealMeasureIntegral_eq_add_lintegral_sub μ hf_meas hM]
  have h_nn : (0 : EReal) ≤ (∫⁻ x, (f x - (M : EReal)).toENNReal ∂μ).toEReal :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr zero_le
  exact le_add_of_nonneg_right h_nn

/-- For a probability measure `μ` and a measurable map `f : X → EReal` bounded below by a real
constant `M`, `erealMeasureIntegral f μ` is never `⊥`. -/
theorem erealMeasureIntegral_ne_bot_of_le {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {f : X → EReal} (hf_meas : Measurable f) {M : ℝ} (hM : ∀ x, (M : EReal) ≤ f x) :
    erealMeasureIntegral f μ ≠ ⊥ := by
  intro hbot
  have hle := le_erealMeasureIntegral_of_le μ hf_meas hM
  rw [hbot] at hle
  exact not_le_of_gt (EReal.bot_lt_coe M) hle

/-- Monotonicity of `erealMeasureIntegral` on a probability measure `μ` for measurable functions
`f₁ ≤ f₂` bounded below by a real constant `M`. -/
theorem erealMeasureIntegral_mono {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {f₁ f₂ : X → EReal} {M : ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hM : ∀ x, (M : EReal) ≤ f₁ x) (hle : f₁ ≤ f₂) :
    erealMeasureIntegral f₁ μ ≤ erealMeasureIntegral f₂ μ := by
  rw [erealMeasureIntegral_eq_add_lintegral_sub μ hf₁_meas hM,
    erealMeasureIntegral_eq_add_lintegral_sub μ hf₂_meas (fun x ↦ (hM x).trans (hle x))]
  gcongr
  rw [EReal.coe_ennreal_le_coe_ennreal_iff]
  refine MeasureTheory.lintegral_mono fun x ↦ toENNReal_mono ?_
  exact EReal.sub_le_sub (hle x) le_rfl

/-- Monotonicity of `erealMeasureIntegral` on nonnegative finite combinations of Dirac measures
for arbitrary maps `f₁ ≤ f₂` avoiding `⊥` (without measurability assumptions). -/
theorem erealMeasureIntegral_sum_dirac_mono {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {k : ℕ} {x : Fin k → X} {w : Fin k → ℝ}
    {f₁ f₂ : X → EReal} (hw : ∀ j, 0 ≤ w j)
    (hf₁ : ∀ y, f₁ y ≠ ⊥) (hf₂ : ∀ y, f₂ y ≠ ⊥) (hle : f₁ ≤ f₂) :
    erealMeasureIntegral f₁ (∑ j, ENNReal.ofReal (w j) • MeasureTheory.Measure.dirac (x j)) ≤
      erealMeasureIntegral f₂ (∑ j, ENNReal.ofReal (w j) • MeasureTheory.Measure.dirac (x j)) := by
  rw [erealMeasureIntegral_sum_dirac hw hf₁, erealMeasureIntegral_sum_dirac hw hf₂]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hle (x j)) (EReal.coe_nonneg.mpr (hw j))

private lemma ereal_coe_mul_add_toEReal {c M : ℝ} (hc : 0 ≤ c) (u : ℝ≥0∞) :
    (c : EReal) * ((M : EReal) + u.toEReal) =
      ((c * M : ℝ) : EReal) + (ENNReal.ofReal c * u).toEReal := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rcases eq_or_ne u ⊤ with rfl | hu
    · have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
      change (c : EReal) * ((M : EReal) + ⊤) =
        ((c * M : ℝ) : EReal) + (ENNReal.ofReal c * ⊤).toEReal
      rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hc_pos, ENNReal.mul_top hc_ne]
      exact (EReal.coe_add_top (c * M)).symm
    · rw [toENNReal_toEReal_eq_coe_toReal hu,
        toENNReal_toEReal_eq_coe_toReal (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.lt_top).ne,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← EReal.coe_add, ← EReal.coe_mul,
        ← EReal.coe_add]
      congr 1
      ring

/-- Convex-combination linearity of `erealMeasureIntegral` for probability measures `η, ξ`,
weights `0 ≤ a`, `0 ≤ b` with `a + b = 1`, and measurable `f : X → EReal` bounded below by a real
constant `M`. -/
theorem erealMeasureIntegral_smul_add {X : Type*} [MeasurableSpace X]
    (η ξ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure η] [MeasureTheory.IsProbabilityMeasure ξ]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {f : X → EReal} (hf_meas : Measurable f) {M : ℝ} (hM : ∀ x, (M : EReal) ≤ f x) :
    erealMeasureIntegral f (ENNReal.ofReal a • η + ENNReal.ofReal b • ξ) =
      (a : EReal) * erealMeasureIntegral f η + (b : EReal) * erealMeasureIntegral f ξ := by
  let ν : MeasureTheory.Measure X := ENNReal.ofReal a • η + ENNReal.ofReal b • ξ
  have hν_prob : MeasureTheory.IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, MeasureTheory.measure_univ, ← ENNReal.ofReal_add ha hb, hab]
  rw [erealMeasureIntegral_eq_add_lintegral_sub ν hf_meas hM,
    erealMeasureIntegral_eq_add_lintegral_sub η hf_meas hM,
    erealMeasureIntegral_eq_add_lintegral_sub ξ hf_meas hM,
    ereal_coe_mul_add_toEReal ha, ereal_coe_mul_add_toEReal hb]
  simp only [ν, MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure,
    smul_eq_mul]
  set Ua : ℝ≥0∞ := ENNReal.ofReal a * ∫⁻ x, (f x - (M : EReal)).toENNReal ∂η
  set Ub : ℝ≥0∞ := ENNReal.ofReal b * ∫⁻ x, (f x - (M : EReal)).toENNReal ∂ξ
  have h_enn : (Ua + Ub).toEReal = Ua.toEReal + Ub.toEReal := EReal.coe_ennreal_add Ua Ub
  have h_real : ((a * M : ℝ) : EReal) + ((b * M : ℝ) : EReal) = (M : EReal) := by
    rw [← EReal.coe_add]
    congr 1
    calc a * M + b * M = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  rw [h_enn]
  calc (M : EReal) + (Ua.toEReal + Ub.toEReal) =
        (((a * M : ℝ) : EReal) + ((b * M : ℝ) : EReal)) + (Ua.toEReal + Ub.toEReal) := by
          rw [h_real]
    _ = (((a * M : ℝ) : EReal) + Ua.toEReal) + (((b * M : ℝ) : EReal) + Ub.toEReal) :=
          add_add_add_comm _ _ _ _

end ERealMeasureIntegral

/-! ### 3. Joint `(p, f)` Extended-Real Richter–Tchakaloff Theorem and Continuous Benchmark -/

section JointRichterTchakaloff

/-- **Joint `(p, f)` Extended-Real Richter–Tchakaloff Theorem**: for any measurable space
`(X, ℱ)`, probability measure `μ` on `X`, componentwise `μ`-integrable moment map
`p : X → Fin d → ℝ`, and measurable extended-real objective `f : X → EReal` bounded below by a
real constant `M` with `erealMeasureIntegral f μ < ⊤`, there exist `1 ≤ k ≤ d + 2`, an injective
tuple `x : Fin k → X` with `f (x j) < ⊤`, and strictly positive weights `w : Fin k → ℝ` summing
to `1` that match both the moment vector `∫ y, p y ∂μ` and `erealMeasureIntegral f μ`. -/
theorem exists_finAtomic_moment_and_erealMeasureIntegral_eq {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {d : ℕ} {p : X → Fin d → ℝ} {f : X → EReal} {M : ℝ}
    (hp : ∀ i, MeasureTheory.Integrable (fun x ↦ p x i) μ)
    (hf_meas : Measurable f) (hM : ∀ x, (M : EReal) ≤ f x)
    (hfin : erealMeasureIntegral f μ < ⊤) :
    ∃ (k : ℕ) (x : Fin k → X) (w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ d + 2 ∧ Function.Injective x ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧
      (∀ j, f (x j) < ⊤) ∧
      (∑ j, w j • p (x j) = fun i ↦ ∫ y, p y i ∂μ) ∧
      (∑ j, (w j : EReal) * f (x j) = erealMeasureIntegral f μ) := by
  have h_repr := erealMeasureIntegral_eq_add_lintegral_sub μ hf_meas hM
  let g : X → ℝ≥0∞ := fun x ↦ (f x - (M : EReal)).toENNReal
  have hg_meas : Measurable g := by
    have hf_sub : Measurable (fun x ↦ f x - (M : EReal)) := by
      change Measurable (fun x ↦ f x + -(M : EReal))
      exact hf_meas.add measurable_const
    exact hf_sub.ereal_toENNReal
  have hD_ne_top : (∫⁻ x, g x ∂μ) ≠ ⊤ := by
    intro htop
    rw [htop] at h_repr
    have h_eq_top : erealMeasureIntegral f μ = ⊤ := by
      rw [h_repr]
      exact EReal.coe_add_top M
    exact hfin.ne h_eq_top
  have hg_ae_lt : ∀ᵐ x ∂μ, g x < ⊤ := MeasureTheory.ae_lt_top hg_meas hD_ne_top
  have hg_top_iff : ∀ x : X, g x < ⊤ ↔ f x < ⊤ := by
    intro x
    rw [lt_top_iff_ne_top, lt_top_iff_ne_top, EReal.toENNReal_ne_top_iff]
    refine ⟨fun hsub hfx ↦ hsub ?_, fun hfx ↦ ?_⟩
    · rw [hfx]
      exact EReal.top_sub_coe M
    · have hfx_bot : f x ≠ ⊥ := fun hb ↦
        not_le_of_gt (EReal.bot_lt_coe M) (hb ▸ hM x)
      rw [← EReal.coe_toReal hfx hfx_bot, ← EReal.coe_sub]
      exact EReal.coe_ne_top _
  let S : Set X := {x : X | f x < ⊤}
  have hS_meas : MeasurableSet S := hf_meas measurableSet_Iio
  have hS_ae : S ∈ MeasureTheory.ae μ := by
    filter_upwards [hg_ae_lt] with x hx
    exact (hg_top_iff x).mp hx
  have hSc_null : μ Sᶜ = 0 := MeasureTheory.mem_ae_iff.mp hS_ae
  have h_rest : μ.restrict S = μ := MeasureTheory.Measure.restrict_eq_self_of_ae_mem hS_ae
  let μS : MeasureTheory.Measure S := MeasureTheory.Measure.comap Subtype.val μ
  let _ : MeasureTheory.IsProbabilityMeasure μS :=
    comap_subtype_isProbabilityMeasure hS_meas hSc_null
  have h_map_μS : MeasureTheory.Measure.map Subtype.val μS = μ := by
    rw [(MeasurableEmbedding.subtype_coe hS_meas).map_comap, Subtype.range_coe, h_rest]
  have hpS : ∀ i : Fin d, MeasureTheory.Integrable (fun x : S ↦ p x.1 i) μS := by
    intro i
    change MeasureTheory.Integrable ((fun y ↦ p y i) ∘ Subtype.val) μS
    rw [← (MeasurableEmbedding.subtype_coe hS_meas).integrable_map_iff, h_map_μS]
    exact hp i
  have hpS_int : ∀ i : Fin d, (∫ x : S, p x.1 i ∂μS) = ∫ y, p y i ∂μ := by
    intro i
    rw [MeasureTheory.integral_subtype_comap hS_meas (fun y ↦ p y i), h_rest]
  have hgS_lint : (∫⁻ x : S, g x.1 ∂μS) = ∫⁻ y, g y ∂μ := by
    rw [MeasureTheory.lintegral_subtype_comap hS_meas g, h_rest]
  have hgS_meas : Measurable (fun x : S ↦ g x.1) := hg_meas.comp measurable_subtype_coe
  have hgS_int : MeasureTheory.Integrable (fun x : S ↦ (g x.1).toReal) μS :=
    MeasureTheory.integrable_toReal_of_lintegral_ne_top hgS_meas.aemeasurable
      (hgS_lint.symm ▸ hD_ne_top)
  have hfS_eq : (fun x : S ↦ (f x.1).toReal) = fun x : S ↦ M + (g x.1).toReal := by
    ext x
    have hfx_top : f x.1 ≠ ⊤ := x.2.ne
    have hfx_bot : f x.1 ≠ ⊥ := fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe M) (hb ▸ hM x.1)
    set r : ℝ := (f x.1).toReal
    have hfx_coe : f x.1 = (r : EReal) := (EReal.coe_toReal hfx_top hfx_bot).symm
    have hMr : M ≤ r := EReal.coe_le_coe_iff.mp (hfx_coe ▸ hM x.1)
    have hgx : g x.1 = ENNReal.ofReal (r - M) := by
      change (f x.1 - (M : EReal)).toENNReal = ENNReal.ofReal (r - M)
      rw [hfx_coe, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [hgx, ENNReal.toReal_ofReal (sub_nonneg.mpr hMr)]
    ring
  have hfS : MeasureTheory.Integrable (fun x : S ↦ (f x.1).toReal) μS := by
    rw [hfS_eq]
    exact (MeasureTheory.integrable_const M).add hgS_int
  have hfS_int_ereal : ((∫ x : S, (f x.1).toReal ∂μS : ℝ) : EReal) =
      erealMeasureIntegral f μ := by
    rw [hfS_eq, MeasureTheory.integral_add (MeasureTheory.integrable_const M) hgS_int,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
      MeasureTheory.integral_toReal hgS_meas.aemeasurable
        (Filter.Eventually.of_forall fun x ↦ (hg_top_iff x.1).mpr x.2),
      hgS_lint, EReal.coe_add, ← toENNReal_toEReal_eq_coe_toReal hD_ne_top, h_repr]
  let P_ext : S → Fin (d + 1) → ℝ := fun x ↦ Fin.snoc (p x.1) (f x.1).toReal
  have hP_ext : ∀ i : Fin (d + 1), MeasureTheory.Integrable (fun x : S ↦ P_ext x i) μS := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
    · simpa [P_ext] using hpS i₀
    · simpa [P_ext] using hfS
  obtain ⟨k, xS, w, hk_pos, hk_le, hxS_inj, hw_pos, hw_sum1, -, h_eq⟩ :=
    richter_tchakaloff_fin μS hP_ext
  refine ⟨k, fun j ↦ (xS j).1, w, hk_pos, hk_le, Subtype.val_injective.comp hxS_inj,
    hw_pos, hw_sum1, fun j ↦ (xS j).2, ?_, ?_⟩
  · ext i
    have h_i := congrFun h_eq i.castSucc
    simpa [P_ext, hpS_int i] using h_i
  · have h_last := congrArg ((↑) : ℝ → EReal) (congrFun h_eq (Fin.last d))
    simp only [P_ext, Fin.snoc_last, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h_last
    rw [ereal_coe_finset_sum] at h_last
    simp only [EReal.coe_mul] at h_last
    rw [hfS_int_ereal] at h_last
    rw [← h_last]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfx_top : f (xS j).1 ≠ ⊤ := (xS j).2.ne
    have hfx_bot : f (xS j).1 ≠ ⊥ := fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe M) (hb ▸ hM (xS j).1)
    rw [EReal.coe_toReal hfx_top hfx_bot]

/-- Non-vacuity benchmark on the continuous uniform Lebesgue probability distribution on
`[0, 1] ⊆ ℝ` (`MeasureTheory.volume.restrict (Set.Icc 0 1)`): the restricted Lebesgue measure is an
atomless probability measure (`∀ t, μ {t} = 0`), and for the quadratic moment map
`p t = ![t, t ^ 2]` and the extended-real integrand `f t = ⊤` at `t = 0` and `t ^ 4` for `t ≠ 0`,
both `richter_tchakaloff_fin` and `exists_finAtomic_moment_and_erealMeasureIntegral_eq` produce
finitely atomic quadrature rules matching the continuous Lebesgue moments and extended-real
integral while avoiding the `+∞` pole at `0`. -/
theorem richter_tchakaloff_unitInterval_example :
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let p : ℝ → Fin 2 → ℝ := fun t ↦ ![t, t ^ 2]
    let f : ℝ → EReal := fun t ↦ if t = 0 then ⊤ else ((t ^ 4 : ℝ) : EReal)
    MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ t : ℝ, μ {t} = 0) ∧
      (∃ (k : ℕ) (x : Fin k → ℝ) (w : Fin k → ℝ),
        1 ≤ k ∧ k ≤ 3 ∧ Function.Injective x ∧ (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧
          AffineIndependent ℝ (fun j ↦ p (x j)) ∧
          ∑ j, w j • p (x j) = fun i ↦ ∫ y, p y i ∂μ) ∧
      (∃ (k : ℕ) (x : Fin k → ℝ) (w : Fin k → ℝ),
        1 ≤ k ∧ k ≤ 4 ∧ Function.Injective x ∧ (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧
          (∀ j, x j ≠ 0) ∧
          (∑ j, w j • p (x j) = fun i ↦ ∫ y, p y i ∂μ) ∧
          (∑ j, (w j : EReal) * f (x j) = erealMeasureIntegral f μ)) := by
  intro μ p f
  have hμ_prob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  let _ : MeasureTheory.IsProbabilityMeasure μ := hμ_prob
  have hμ_atomless : ∀ t : ℝ, μ {t} = 0 := by
    intro t
    rw [MeasureTheory.Measure.restrict_apply (measurableSet_singleton t)]
    exact MeasureTheory.measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hp_int : ∀ i : Fin 2, MeasureTheory.Integrable (fun t ↦ p t i) μ := by
    intro i
    fin_cases i
    · exact continuous_id.continuousOn.integrableOn_Icc
    · exact (continuous_pow 2).continuousOn.integrableOn_Icc
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      ((continuous_pow 4).measurable.coe_real_ereal)
  have hf_lb : ∀ t : ℝ, ((0 : ℝ) : EReal) ≤ f t := by
    intro t
    dsimp [f]
    split_ifs with ht
    · exact le_top
    · exact EReal.coe_nonneg.mpr (by positivity)
  have hf_fin : erealMeasureIntegral f μ < ⊤ := by
    rw [erealMeasureIntegral_eq_add_lintegral_sub μ hf_meas hf_lb, EReal.coe_zero, zero_add]
    have h_ae : (fun t : ℝ ↦ (f t - 0).toENNReal) =ᵐ[μ]
        fun t : ℝ ↦ ENNReal.ofReal (t ^ 4) := by
      have h0_null : μ {0} = 0 := hμ_atomless 0
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (fun t ht ↦ ?_) h0_null
      by_contra ht0
      apply ht
      have hne : t ≠ 0 := ht0
      dsimp only [f]
      rw [ite_eq_right hne, sub_zero, EReal.real_coe_toENNReal]
    rw [MeasureTheory.lintegral_congr_ae h_ae]
    have h_pow4 : MeasureTheory.Integrable (fun t : ℝ ↦ t ^ 4) μ :=
      (continuous_pow 4).continuousOn.integrableOn_Icc
    exact lt_top_iff_ne_top.mpr (EReal.coe_ennreal_eq_top_iff.not.mpr h_pow4.lintegral_lt_top.ne)
  obtain ⟨k₁, x₁, w₁, hk₁_pos, hk₁_le, hx₁_inj, hw₁_pos, hw₁_sum, h_aff₁, hm₁⟩ :=
    richter_tchakaloff_fin μ hp_int
  obtain ⟨k₂, x₂, w₂, hk₂_pos, hk₂_le, hx₂_inj, hw₂_pos, hw₂_sum, hf_lt, hm₂, hf_eq⟩ :=
    exists_finAtomic_moment_and_erealMeasureIntegral_eq μ hp_int hf_meas hf_lb hf_fin
  refine ⟨hμ_prob, hμ_atomless,
    ⟨k₁, x₁, w₁, hk₁_pos, hk₁_le, hx₁_inj, hw₁_pos, hw₁_sum, h_aff₁, hm₁⟩,
    ⟨k₂, x₂, w₂, hk₂_pos, hk₂_le, hx₂_inj, hw₂_pos, hw₂_sum, ?_, hm₂, hf_eq⟩⟩
  intro j hj0
  have htop : f (x₂ j) = ⊤ := by simp [f, hj0]
  exact (hf_lt j).ne htop

end JointRichterTchakaloff

end Papers.arxiv_2606_21391
