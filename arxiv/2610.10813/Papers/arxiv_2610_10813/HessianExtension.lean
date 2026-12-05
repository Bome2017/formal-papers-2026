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

public import Papers.arxiv_2610_10813.Completion
public import Papers.arxiv_2610_10813.LocalizationDefect
public import Papers.arxiv_2610_10813.ReducedHessian

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2610_10813.ChronologicalDiff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Legendre Transport, Hessian Reduction, and Continuous Extension (`arXiv:2610.10813`)

Formalization of:
* Transport of the Legendre form (`\label{lem:transport}`, `legKernel_sum_eq_legendreFormAt` and
  `hessianLegTerm_eq_integral_legendreForm`).
* Reduction of the quadratic Hessian `\mathcal Q^t(\bv)` (`\label{eq:hessGnoV1}`,
  `reducedHessian_eq_extendedHessian`).
* Boundedness and unique continuous extension of `\widehat{H^t}` on `\mathcal K`
  (`\label{lem:boundedextension}`, `extendedHessian_bound`, `extendedHessianK`, and
  `existsUnique_continuous_extension_hessian`), using standard Lean axioms.

## Source correspondence

* `Legendre_paper.tex`: Section 4.1 and Section 4.3.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open AdaptedNormalization Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

/-! ### 1. Transport of the Legendre form and reduction -/

section TransportAndReduction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-- **Legendre kernel identity**: `∑ j k, w_j w_k legKernel A t τ j k = Q^τ(0, w)` for
all `t, τ ∈ [0, A.t₀]` and `w ∈ ℝ^{d-1}`. -/
theorem legKernel_sum_eq_legendreFormAt (A : AdaptedNormalization X q₀ u q lam c)
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀)
    (w : EuclideanSpace ℝ (Fin (d - 1))) :
    (∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w j * w k * legKernel A t τ j k) =
      legendreFormAt A.Y (lam τ) (e1Vec d) (joinSplit 0 w) := by
  let z_t := adaptedBaseChart I q₀ (q t)
  have hz_t : z_t ∈ A.U_B := qt_chart_mem_UB A ht
  let F₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun z ↦ ∑ j : Fin (d - 1), w j • dTransportedCoord A (tailIdx j) t τ z
  let F₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun z ↦ ∑ k : Fin (d - 1), w k • transportedCoord A (tailIdx k) t τ z
  have hsum_br : ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w j * w k * legKernel A t τ j k =
      A.chartCovector t (VectorField.lieBracket ℝ F₁ F₂ z_t) := by
    dsimp only [F₁, F₂]
    rw [chartCovector_lieBracket_sum_sum A Finset.univ Finset.univ w w
      (fun j _ ↦ differentiableAt_dTransportedCoord A (tailIdx j) ht hτ hz_t)
      (fun k _ ↦ differentiableAt_transportedCoord A (tailIdx k) ht hτ hz_t)]
    dsimp only [z_t]; simp_rw [← legKernel_def]
  rw [hsum_br, chartCovector_lieBracket_eq_of_eventuallyEq A ht
    (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦
      (chartFieldCoord_mlieBracket_Y₀_controlField_eq A ht hτ w hz).symm)
    (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦ by
      rw [chartFieldCoord_controlField_transported_eq A ht hτ (joinSplit 0 w) hz,
        sum_fin_eq_zero_add_tail A.hd_pos, joinSplit_zero_at_zero, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [joinSplit_tailIdx])
    (ContDiffAt.sum fun j _ ↦ (contDiffAt_dTransportedCoord A (tailIdx j) ht hτ hz_t).const_smul _)
    (ContDiffAt.sum fun k _ ↦ (contDiffAt_transportedCoord A (tailIdx k) ht hτ hz_t).const_smul _)]
  exact A.transport_legendreForm ht hτ (joinSplit 0 w)

/-- Identification of the Legendre term `I₁` with the integrated transported Legendre form
`\int_0^t Q^τ(0, f(τ)) dτ`. -/
theorem hessianLegTerm_eq_integral_legendreForm (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) :
    hessianLegTerm A t f f =
      ∫ τ in (0 : ℝ)..t, legendreFormAt A.Y (lam τ) (e1Vec d) (joinSplit 0 (f τ)) := by
  rw [hessianLegTerm_def]
  exact intervalIntegral.integral_congr fun τ hτ ↦
    legKernel_sum_eq_legendreFormAt A ht (Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hτ)) (f τ)

/-- **Reduction of the Hessian**: the reduced quadratic Hessian
`\mathcal Q^t(\bv)` depends only on the transverse primitive `(V(t), V)` and equals
`⟨λ(t), \widehat{H^t}(V(t), V)⟩` for every `t ∈ [0, A.t₀]` and `v ∈ L¹([0, t], ℝ^d)`. -/
theorem reducedHessian_eq_extendedHessian (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IntegrableOn v (Icc 0 t)) :
    reducedHessian A t v =
      (lam t).2 (extendedHessian A t (splitTail (primitive v t))
        (fun τ ↦ splitTail (primitive v τ))) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let z_t := adaptedBaseChart I q₀ (q t)
  have hz_t : z_t ∈ A.U_B := qt_chart_mem_UB A ht
  have hibp := lam₀_simplex2_lieBracket_ibp ht.1 (shiftedUt_isOpen A t)
    ((Icc_subset_Icc_right ht.2).trans (Icc_subset_shiftedUt' A ht)) A.hUB_open hz_t
    (fun i ↦ (contDiffOn_transportedCoord A i t).of_le (by simp))
    (fun i _ hτ _ hz ↦ hasDerivAt_transportedCoord A i hτ hz) hv (A.chartCovector t)
  dsimp only at hibp
  let V := primitive v
  let f : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := fun τ ↦ splitTail (V τ)
  let Z : ℝ → F_κ → F_κ := fun τ z ↦ ∑ i : Fin d, v τ i • transportedCoord A i t τ z
  let ZV : ℝ → F_κ → F_κ := fun τ z ↦ ∑ i : Fin d, V τ i • transportedCoord A i t τ z
  let dZV : ℝ → F_κ → F_κ := fun τ z ↦ ∑ i : Fin d, V τ i • dTransportedCoord A i t τ z
  let Xf : ℝ → F_κ → F_κ :=
    fun τ z ↦ ∑ j : Fin (d - 1), f τ j • transportedCoord A (tailIdx j) t τ z
  let dXf : ℝ → F_κ → F_κ :=
    fun τ z ↦ ∑ j : Fin (d - 1), f τ j • dTransportedCoord A (tailIdx j) t τ z
  let Xa : F_κ → F_κ :=
    fun z ↦ ∑ j : Fin (d - 1), splitTail (V t) j • transportedCoord A (tailIdx j) t t z
  have hV_cont : ContinuousOn V (Icc 0 t) := by
    change ContinuousOn (fun τ ↦ primitive v τ) (Icc 0 t); rw [primitive_def]
    exact uIcc_of_le ht.1 ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le ht.1 ▸ hv)
  let L_tail : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (tailIdx j))
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (L_tail.continuous.continuousOn.comp hV_cont (mapsTo_univ _ _)).congr fun τ _ ↦ by
      ext j; exact splitTail_apply_tailIdx (V τ) j
  have hf_memLp : MemLp f 2 (volume.restrict (Icc 0 t)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    exact MemLp.of_bound (hf_cont.aestronglyMeasurable measurableSet_Icc) B
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hB τ hτ)
  have htr0_diff : ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (transportedCoord A ⟨0, A.hd_pos⟩ t τ) z_t :=
    fun τ hτ ↦ differentiableAt_transportedCoord A ⟨0, A.hd_pos⟩ ht ⟨hτ.1, hτ.2.trans ht.2⟩ hz_t
  have hXf_diff : ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (Xf τ) z_t := fun τ hτ ↦
    DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_transportedCoord A (tailIdx j) ht
      ⟨hτ.1, hτ.2.trans ht.2⟩ hz_t).fun_const_smul _
  have hXa_diff : DifferentiableAt ℝ Xa z_t := DifferentiableAt.fun_sum fun j _ ↦
    (differentiableAt_transportedCoord A (tailIdx j) ht ht hz_t).fun_const_smul _
  have hdZV_ev : ∀ τ ∈ Icc 0 t, dZV τ =ᶠ[𝓝 z_t] dXf τ := fun τ hτ ↦
    Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦ by
      dsimp only [dZV, dXf]
      rw [sum_fin_eq_zero_add_tail A.hd_pos, A.dTransportedCoord_zero_eq_zero
        (Icc_subset_shiftedUt' A ht ⟨hτ.1, hτ.2.trans ht.2⟩) hz, smul_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← splitTail_apply_tailIdx]
  have hZV_ev : ∀ τ ∈ Icc 0 t, ZV τ = fun z ↦
      V τ ⟨0, A.hd_pos⟩ • transportedCoord A ⟨0, A.hd_pos⟩ t τ z + Xf τ z :=
        fun τ _ ↦ funext fun z ↦ by
    dsimp only [ZV, Xf]; rw [sum_fin_eq_zero_add_tail A.hd_pos]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← splitTail_apply_tailIdx]
  have hlhs : reducedHessian A t v = simplex2Integral t fun τ₂ τ₁ ↦
      A.chartCovector t (VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) z_t) := by
    rw [reducedHessian_def, simplex2Integral_apply, simplex2Integral_apply]
    refine intervalIntegral.integral_congr fun τ₁ hτ₁ ↦
      intervalIntegral.integral_congr fun τ₂ hτ₂ ↦ ?_
    have hτ₁_t : τ₁ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ₁
    have hτ₂_t : τ₂ ∈ Icc 0 t :=
      have h' : τ₂ ∈ Icc 0 τ₁ := uIcc_of_le hτ₁_t.1 ▸ hτ₂; ⟨h'.1, h'.2.trans hτ₁_t.2⟩
    have hτ₁_t₀ : τ₁ ∈ Icc 0 A.t₀ := ⟨hτ₁_t.1, hτ₁_t.2.trans ht.2⟩
    have hτ₂_t₀ : τ₂ ∈ Icc 0 A.t₀ := ⟨hτ₂_t.1, hτ₂_t.2.trans ht.2⟩
    exact (chartCovector_lieBracket_eq_of_eventuallyEq A ht
      (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦
        (chartFieldCoord_controlField_transported_eq A ht hτ₂_t₀ (v τ₂) hz).symm)
      (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦
        (chartFieldCoord_controlField_transported_eq A ht hτ₁_t₀ (v τ₁) hz).symm)
      (ContDiffAt.sum fun i _ ↦ (contDiffAt_transportedCoord A i ht hτ₂_t₀ hz_t).const_smul _)
      (ContDiffAt.sum fun i _ ↦
        (contDiffAt_transportedCoord A i ht hτ₁_t₀ hz_t).const_smul _)).symm
  have hT1 : (∫ τ in (0 : ℝ)..t, A.chartCovector t (VectorField.lieBracket ℝ (ZV τ) (Z τ) z_t)) =
      0 := by
    calc ∫ τ in (0 : ℝ)..t, A.chartCovector t (VectorField.lieBracket ℝ (ZV τ) (Z τ) z_t)
      _ = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_congr fun τ hτ ↦ by
          have hτ_t : τ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ
          have hτ_t₀ : τ ∈ Icc 0 A.t₀ := ⟨hτ_t.1, hτ_t.2.trans ht.2⟩
          rw [chartCovector_lieBracket_sum_sum A Finset.univ Finset.univ (V τ) (v τ)
            (fun i _ ↦ differentiableAt_transportedCoord A i ht hτ_t₀ hz_t)
            (fun j _ ↦ differentiableAt_transportedCoord A j ht hτ_t₀ hz_t)]
          exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [lieBracket_chart_transported_coord_eq A ht hτ_t₀ hτ_t₀ i j,
              A.lam_transported_mlieBracket_eq_zero ht hτ_t₀ i j, mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hT2 : (∫ τ in (0 : ℝ)..t, A.chartCovector t (VectorField.lieBracket ℝ (dZV τ) (ZV τ) z_t)) =
      A.chartCovector t (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ (dXf τ) (Xf τ) z_t) := by
    rw [← (A.chartCovector t).intervalIntegral_comp_comm
      (extendedHessianChart_part1_split A ht hf_memLp).1]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_t : τ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ
    have hτ_t₀ : τ ∈ Icc 0 A.t₀ := ⟨hτ_t.1, hτ_t.2.trans ht.2⟩
    have hev_br : VectorField.lieBracket ℝ (dZV τ) (ZV τ) z_t =
        VectorField.lieBracket ℝ (dXf τ) (ZV τ) z_t := by
      simp only [VectorField.lieBracket_eq, (hdZV_ev τ hτ_t).fderiv_eq,
        (hdZV_ev τ hτ_t).self_of_nhds]
    have hvan : A.chartCovector t (VectorField.lieBracket ℝ (dXf τ)
        (transportedCoord A ⟨0, A.hd_pos⟩ t τ) z_t) = 0 := by
      have h_sum := chartCovector_lieBracket_sum_sum A (t := t) Finset.univ ({()} : Finset Unit)
        (f τ) (fun _ ↦ (1 : ℝ)) (F₁ := fun j ↦ dTransportedCoord A (tailIdx j) t τ)
        (F₂ := fun _ ↦ transportedCoord A ⟨0, A.hd_pos⟩ t τ)
        (fun j _ ↦ differentiableAt_dTransportedCoord A (tailIdx j) ht hτ_t₀ hz_t)
        (fun _ _ ↦ htr0_diff τ hτ_t)
      simp only [Finset.sum_singleton, one_smul, mul_one] at h_sum
      dsimp only [dXf]; rw [h_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [lieBracket_chart_dTransported_zero_eq_zero A ht hτ_t₀ j, mul_zero]
    rw [hev_br, hZV_ev τ hτ_t,
      lieBracket_add_right ((htr0_diff τ hτ_t).fun_const_smul _) (hXf_diff τ hτ_t),
      lieBracket_const_smul_right _ (htr0_diff τ hτ_t), map_add, map_smul, smul_eq_mul, hvan,
      mul_zero, zero_add]
  have hT3 : (∫ τ in (0 : ℝ)..t, A.chartCovector t (VectorField.lieBracket ℝ
      (fun z ↦ ZV t z + ∫ θ in (0 : ℝ)..τ, dZV θ z) (dZV τ) z_t)) =
      A.chartCovector t (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ
        (fun z ↦ Xa z + ∫ θ in (0 : ℝ)..τ, dXf θ z) (dXf τ) z_t) := by
    have hf_int : IntegrableOn f (Icc 0 t) := hf_memLp.integrable one_le_two
    obtain ⟨hW_fder, -, -⟩ := hasFDerivAt_integral_dXf_tail A ht hf_int
    rw [← (A.chartCovector t).intervalIntegral_comp_comm
      (extendedHessianChart_part2_split A ht (splitTail (V t)) hf_int).1]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_t : τ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ
    have hτ_t₀ : τ ∈ Icc 0 A.t₀ := ⟨hτ_t.1, hτ_t.2.trans ht.2⟩
    have hev_left : (fun z ↦ ZV t z + ∫ θ in (0 : ℝ)..τ, dZV θ z) =ᶠ[𝓝 z_t]
        fun z ↦ V t ⟨0, A.hd_pos⟩ • transportedCoord A ⟨0, A.hd_pos⟩ t t z +
          (Xa z + ∫ θ in (0 : ℝ)..τ, dXf θ z) :=
      Eventually.mono (A.hUB_open.mem_nhds hz_t) fun z hz ↦ by
        have hint_eq : (∫ θ in (0 : ℝ)..τ, dZV θ z) = ∫ θ in (0 : ℝ)..τ, dXf θ z :=
          intervalIntegral.integral_congr fun θ hθ ↦ by
            have hθ_t := Icc_subset_Icc_right hτ_t.2 (uIcc_of_le hτ_t.1 ▸ hθ)
            dsimp only [dZV, dXf]
            rw [sum_fin_eq_zero_add_tail A.hd_pos, A.dTransportedCoord_zero_eq_zero
              (Icc_subset_shiftedUt' A ht ⟨hθ_t.1, hθ_t.2.trans ht.2⟩) hz, smul_zero, zero_add]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← splitTail_apply_tailIdx]
        dsimp only; rw [congrFun (hZV_ev t (right_mem_Icc.mpr ht.1)) z, hint_eq]; abel
    have h_ev_br : VectorField.lieBracket ℝ
          (fun z ↦ ZV t z + ∫ θ in (0 : ℝ)..τ, dZV θ z) (dZV τ) z_t =
        VectorField.lieBracket ℝ (fun z ↦ V t ⟨0, A.hd_pos⟩ •
          transportedCoord A ⟨0, A.hd_pos⟩ t t z + (Xa z + ∫ θ in (0 : ℝ)..τ, dXf θ z))
          (dXf τ) z_t := by
      simp only [VectorField.lieBracket_eq, hev_left.fderiv_eq, (hdZV_ev τ hτ_t).fderiv_eq,
        hev_left.self_of_nhds, (hdZV_ev τ hτ_t).self_of_nhds]
    have hvan : A.chartCovector t (VectorField.lieBracket ℝ (transportedCoord A ⟨0, A.hd_pos⟩ t t)
        (dXf τ) z_t) = 0 := by
      have h_sum := chartCovector_lieBracket_sum_sum A (t := t) ({()} : Finset Unit) Finset.univ
        (fun _ ↦ (1 : ℝ)) (f τ) (F₁ := fun _ ↦ transportedCoord A ⟨0, A.hd_pos⟩ t t)
        (F₂ := fun j ↦ dTransportedCoord A (tailIdx j) t τ)
        (fun _ _ ↦ htr0_diff t (right_mem_Icc.mpr ht.1))
        (fun j _ ↦ differentiableAt_dTransportedCoord A (tailIdx j) ht hτ_t₀ hz_t)
      simp only [Finset.sum_singleton, one_smul, one_mul] at h_sum
      dsimp only [dXf]; rw [h_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [lieBracket_chart_zero_dTransported_eq_zero A ht hτ_t₀ j, mul_zero]
    rw [h_ev_br, lieBracket_add_left ((htr0_diff t (right_mem_Icc.mpr ht.1)).fun_const_smul _)
        (hXa_diff.fun_add (hW_fder τ hτ_t).differentiableAt),
      lieBracket_const_smul_left _ (htr0_diff t (right_mem_Icc.mpr ht.1)),
      map_add, map_smul, smul_eq_mul, hvan, mul_zero, zero_add]
  rw [hlhs, hibp, hT1, zero_add, hT2, hT3, ← map_add, lam_extendedHessian_eq A ht,
    extendedHessianChart_def]

end TransportAndReduction

/-! ### 2. Boundedness and continuous extension on `\mathcal K` -/

section BoundedExtension

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

private lemma integrableOn_prod_mul_smul_continuousOn {t : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 t)) (hg : IntegrableOn g (Icc 0 t))
    {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (Icc 0 t ×ˢ Icc 0 t)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (f p.1 * g p.2) * K p) (Icc 0 t ×ˢ Icc 0 t) := by
  have hfg : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (Icc 0 t ×ˢ Icc 0 t) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf.mul_prod hg
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  refine (hfg.norm.mul_const (max B 0)).mono' (hfg.aestronglyMeasurable.mul
    (hK.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs (K p) ▸ hB p hp).trans (le_max_left B 0))
    (abs_nonneg _)

private lemma l2_inner_norm_le {t : ℝ} (ht : 0 ≤ t)
    {f g : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : MemLp f 2 (volume.restrict (Icc 0 t))) (hg : MemLp g 2 (volume.restrict (Icc 0 t))) :
    (∫ τ in (0 : ℝ)..t, ‖f τ‖ * ‖g τ‖) ≤
      √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2) * √(∫ τ in (0 : ℝ)..t, ‖g τ‖ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hf_ioc : MemLp (fun τ ↦ ‖f τ‖) 2 μ :=
    hf.norm.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hg_ioc : MemLp (fun τ ↦ ‖g τ‖) 2 μ :=
    hg.norm.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  let F₁ : Lp ℝ 2 μ := hf_ioc.toLp (fun τ ↦ ‖f τ‖)
  let F₂ : Lp ℝ 2 μ := hg_ioc.toLp (fun τ ↦ ‖g τ‖)
  have hinn : (∫ τ in (0 : ℝ)..t, ‖f τ‖ * ‖g τ‖) = ⟪F₁, F₂⟫_ℝ := by
    rw [intervalIntegral.integral_of_le ht, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hf_ioc.coeFn_toLp, hg_ioc.coeFn_toLp] with τ h1 h2
    simp only [F₁, F₂, h1, h2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have hF₁ : ‖F₁‖ = √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg F₁), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq F₁,
      intervalIntegral.integral_of_le ht]
    refine congrArg Real.sqrt (MeasureTheory.integral_congr_ae ?_)
    filter_upwards [hf_ioc.coeFn_toLp] with τ h1
    rw [h1, Real.norm_of_nonneg (norm_nonneg _)]
  have hF₂ : ‖F₂‖ = √(∫ τ in (0 : ℝ)..t, ‖g τ‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg F₂), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq F₂,
      intervalIntegral.integral_of_le ht]
    refine congrArg Real.sqrt (MeasureTheory.integral_congr_ae ?_)
    filter_upwards [hg_ioc.coeFn_toLp] with τ h2
    rw [h2, Real.norm_of_nonneg (norm_nonneg _)]
  rw [hinn, ← hF₁, ← hF₂]
  exact real_inner_le_norm F₁ F₂

private lemma hessian_bilinear_terms_bound (A : AdaptedNormalization X q₀ u q lam c)
    {K₀ : ℝ} (hK₀_pos : 0 < K₀)
    (hK₀ : ∀ t ∈ Icc 0 A.t₀, ∀ θ ∈ Icc 0 A.t₀, ∀ τ ∈ Icc 0 A.t₀,
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin (d - 1)),
        |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * legKernel A t τ j k| ≤
          K₀ * ‖w₁‖ * ‖w₂‖ ∧
        |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * crossKernel A t τ j k| ≤
          K₀ * ‖w₁‖ * ‖w₂‖ ∧
        |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * iterKernel A t θ τ j k| ≤
          K₀ * ‖w₁‖ * ‖w₂‖)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) (a : EuclideanSpace ℝ (Fin (d - 1)))
    {f g : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : MemLp f 2 (volume.restrict (Icc 0 t))) (hg : MemLp g 2 (volume.restrict (Icc 0 t))) :
    let Nf := √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2)
    let Ng := √(∫ τ in (0 : ℝ)..t, ‖g τ‖ ^ 2)
    |hessianLegTerm A t f g| ≤ K₀ * Nf * Ng ∧
      |hessianCrossTerm A t a g| ≤ K₀ * ‖a‖ * (√t * Ng) ∧
      |hessianIterTerm A t f g| ≤ K₀ * (√t * Nf) * (√t * Ng) := by
  intro Nf Ng
  have ht0 : 0 ≤ t := ht.1
  have hf_int : IntegrableOn f (Icc 0 t) := hf.integrable one_le_two
  have hg_int : IntegrableOn g (Icc 0 t) := hg.integrable one_le_two
  have hf_norm_iv : IntervalIntegrable (fun τ ↦ ‖f τ‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr hf_int.norm
  have hg_norm_iv : IntervalIntegrable (fun τ ↦ ‖g τ‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr hg_int.norm
  have hfg_iv : IntervalIntegrable (fun τ ↦ ‖f τ‖ * ‖g τ‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr (hf.norm.integrable_mul hg.norm)
  have hL1f : (∫ τ in (0 : ℝ)..t, ‖f τ‖) ≤ √t * Nf := by
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖f τ‖ :=
      intervalIntegral.integral_nonneg ht0 fun _ _ ↦ norm_nonneg _
    rw [← Real.sqrt_sq hnn]
    calc √((∫ τ in (0 : ℝ)..t, ‖f τ‖) ^ 2)
      _ ≤ √(t * ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2) :=
          Real.sqrt_le_sqrt (sq_intervalIntegral_norm_le ht0 hf)
      _ = √t * Nf := Real.sqrt_mul ht0 _
  have hL1g : (∫ τ in (0 : ℝ)..t, ‖g τ‖) ≤ √t * Ng := by
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖g τ‖ :=
      intervalIntegral.integral_nonneg ht0 fun _ _ ↦ norm_nonneg _
    rw [← Real.sqrt_sq hnn]
    calc √((∫ τ in (0 : ℝ)..t, ‖g τ‖) ^ 2)
      _ ≤ √(t * ∫ τ in (0 : ℝ)..t, ‖g τ‖ ^ 2) :=
          Real.sqrt_le_sqrt (sq_intervalIntegral_norm_le ht0 hg)
      _ = √t * Ng := Real.sqrt_mul ht0 _
  refine ⟨?_, ?_, ?_⟩
  · rw [hessianLegTerm_def, ← Real.norm_eq_abs]
    calc ‖∫ τ in (0 : ℝ)..t,
          ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), f τ j * g τ k * legKernel A t τ j k‖
      _ ≤ ∫ τ in (0 : ℝ)..t, K₀ * (‖f τ‖ * ‖g τ‖) :=
          intervalIntegral.norm_integral_le_of_norm_le ht0 (Eventually.of_forall fun τ hτ ↦ by
            have hτ' : τ ∈ Icc 0 A.t₀ := ⟨hτ.1.le, hτ.2.trans ht.2⟩
            rw [Real.norm_eq_abs, ← mul_assoc]
            exact (hK₀ t ht t ht τ hτ' (f τ) (g τ)).1) (hfg_iv.const_mul K₀)
      _ = K₀ * ∫ τ in (0 : ℝ)..t, ‖f τ‖ * ‖g τ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ K₀ * (Nf * Ng) := mul_le_mul_of_nonneg_left (l2_inner_norm_le ht0 hf hg) hK₀_pos.le
      _ = K₀ * Nf * Ng := by ring
  · rw [hessianCrossTerm_def, ← Real.norm_eq_abs]
    calc ‖∫ τ in (0 : ℝ)..t,
          ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), a j * g τ k * crossKernel A t τ j k‖
      _ ≤ ∫ τ in (0 : ℝ)..t, (K₀ * ‖a‖) * ‖g τ‖ :=
          intervalIntegral.norm_integral_le_of_norm_le ht0 (Eventually.of_forall fun τ hτ ↦ by
            have hτ' : τ ∈ Icc 0 A.t₀ := ⟨hτ.1.le, hτ.2.trans ht.2⟩
            rw [Real.norm_eq_abs]
            exact (hK₀ t ht t ht τ hτ' a (g τ)).2.1) (hg_norm_iv.const_mul (K₀ * ‖a‖))
      _ = K₀ * ‖a‖ * ∫ τ in (0 : ℝ)..t, ‖g τ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ K₀ * ‖a‖ * (√t * Ng) :=
          mul_le_mul_of_nonneg_left hL1g (mul_nonneg hK₀_pos.le (norm_nonneg a))
  · let h : ℝ → ℝ → ℝ := fun θ τ ↦
      ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), f θ j * g τ k * iterKernel A t θ τ j k
    have h_prod : IntegrableOn (Function.uncurry h) (Icc 0 t ×ˢ Icc 0 t) := by
      have h_eq : Function.uncurry h = fun p : ℝ × ℝ ↦ ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
          (f p.1 j * g p.2 k) * iterKernel A t p.1 p.2 j k :=
        funext fun p ↦ rfl
      rw [h_eq]
      refine integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ ?_
      exact integrableOn_prod_mul_smul_continuousOn
        (integrableOn_tail_coord hf_int j) (integrableOn_tail_coord hg_int k)
        ((continuousOn_iterKernel A j k).comp
          (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
          fun _ hp ↦ ⟨ht, ⟨hp.1.1, hp.1.2.trans ht.2⟩, ⟨hp.2.1, hp.2.2.trans ht.2⟩⟩)
    have h_slice : ∀ τ ∈ Ioc 0 t, IntervalIntegrable (fun θ ↦ h θ τ) volume 0 t := fun τ hτ ↦ by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
      refine integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ ?_
      have hfk := integrableOn_tail_coord hf_int j
      have hc : ContinuousOn (fun θ ↦ iterKernel A t θ τ j k) (Icc 0 t) :=
        (continuousOn_iterKernel A j k).comp
          (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
          fun _ hθ ↦ ⟨ht, ⟨hθ.1, hθ.2.trans ht.2⟩, ⟨hτ.1.le, hτ.2.trans ht.2⟩⟩
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine ((hfk.mul_const (g τ k)).norm.mul_const (max B 0)).mono'
        ((hfk.mul_const (g τ k)).aestronglyMeasurable.mul
          (hc.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs (iterKernel A t θ τ j k) ▸ hB θ hθ).trans (le_max_left B 0))
        (abs_nonneg _)
    have h_inner_iv : IntervalIntegrable (fun τ ↦ ∫ θ in (0 : ℝ)..t, ‖h θ τ‖) volume 0 t := by
      let μ : Measure ℝ := volume.restrict (Ioc 0 t)
      have h_ioc : Integrable (Function.uncurry h) (μ.prod μ) := by
        rw [Measure.prod_restrict]
        exact h_prod.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
      exact (MeasureTheory.Integrable.integral_prod_right h_ioc.norm).congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun τ _ ↦ (intervalIntegral.integral_of_le ht0).symm))
    rw [hessianIterTerm_def, ← simplex2Integral_apply, ← Real.norm_eq_abs]
    calc ‖simplex2Integral t h‖
      _ ≤ ∫ τ in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..t, ‖h θ τ‖ :=
          simplex2Integral_norm_le_of_integrableOn_prod ht0 h_prod h_slice
      _ ≤ ∫ τ in (0 : ℝ)..t, (K₀ * (∫ θ in (0 : ℝ)..t, ‖f θ‖)) * ‖g τ‖ :=
          intervalIntegral.integral_mono_on ht0 h_inner_iv
            (hg_norm_iv.const_mul (K₀ * ∫ θ in (0 : ℝ)..t, ‖f θ‖)) fun τ hτ ↦ by
              have hτ' : τ ∈ Icc 0 A.t₀ := ⟨hτ.1, hτ.2.trans ht.2⟩
              have h_le : (∫ θ in (0 : ℝ)..t, ‖h θ τ‖) ≤
                  ∫ θ in (0 : ℝ)..t, (K₀ * ‖g τ‖) * ‖f θ‖ :=
                intervalIntegral.integral_mono_on ht0
                  ((intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr (by
                    refine integrable_finsetSum Finset.univ fun j _ ↦
                      integrable_finsetSum Finset.univ fun k _ ↦ ?_
                    have hfj := integrableOn_tail_coord hf_int j
                    have hc : ContinuousOn (fun θ ↦ iterKernel A t θ τ j k) (Icc 0 t) :=
                      (continuousOn_iterKernel A j k).comp
                        (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
                        fun _ hθ ↦ ⟨ht, ⟨hθ.1, hθ.2.trans ht.2⟩, ⟨hτ.1, hτ.2.trans ht.2⟩⟩
                    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
                    refine ((hfj.mul_const (g τ k)).norm.mul_const (max B 0)).mono'
                      ((hfj.mul_const (g τ k)).aestronglyMeasurable.mul
                        (hc.aestronglyMeasurable measurableSet_Icc)) ?_
                    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
                    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
                    exact mul_le_mul_of_nonneg_left
                      ((Real.norm_eq_abs (iterKernel A t θ τ j k) ▸ hB θ hθ).trans
                        (le_max_left B 0))
                      (abs_nonneg _))).norm
                  (hf_norm_iv.const_mul (K₀ * ‖g τ‖)) fun θ hθ ↦ by
                    have hθ' : θ ∈ Icc 0 A.t₀ := ⟨hθ.1, hθ.2.trans ht.2⟩
                    rw [Real.norm_eq_abs]
                    exact (hK₀ t ht θ hθ' τ hτ' (f θ) (g τ)).2.2.trans_eq (by ring)
              rw [intervalIntegral.integral_const_mul] at h_le
              exact h_le.trans_eq (by ring)
      _ = (K₀ * ∫ θ in (0 : ℝ)..t, ‖f θ‖) * ∫ τ in (0 : ℝ)..t, ‖g τ‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (K₀ * (√t * Nf)) * (√t * Ng) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL1f hK₀_pos.le) hL1g
            (intervalIntegral.integral_nonneg ht0 fun _ _ ↦ norm_nonneg _)
            (mul_nonneg hK₀_pos.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = K₀ * (√t * Nf) * (√t * Ng) := by ring

/-- **Boundedness of the extended Hessian**: there exists
`K > 0`, independent of `t ∈ (0, A.t₀]`, such that
`|⟨λ(t), \widehat{H^t}(a, f)⟩| ≤ K (|a|² + ‖f‖_{L²([0, t], ℝ^{d-1})}²)` for all
`a ∈ ℝ^{d-1}` and `f ∈ L²([0, t], ℝ^{d-1})`. -/
theorem extendedHessian_bound (A : AdaptedNormalization X q₀ u q lam c) :
    ∃ K > 0, ∀ t ∈ Ioc 0 A.t₀, ∀ a : EuclideanSpace ℝ (Fin (d - 1)),
      ∀ f : ℝ → EuclideanSpace ℝ (Fin (d - 1)),
        MemLp f 2 (volume.restrict (Icc 0 t)) →
          |(lam t).2 (extendedHessian A t a f)| ≤
            K * (‖a‖ ^ 2 + ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2) := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_kernel_bound A
  refine ⟨(5 / 2 : ℝ) * K₀, by positivity, fun t ht a f hf ↦ ?_⟩
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  have ht_le_one : t ≤ 1 := ht.2.trans A.ht₀_le
  have hsqrt_le : √t ≤ 1 := (Real.sqrt_le_sqrt ht_le_one).trans_eq Real.sqrt_one
  obtain ⟨h1, h2, h3⟩ := hessian_bilinear_terms_bound A hK₀_pos hK₀ ht_icc a hf hf
  set Nf := √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2)
  have hNf_nn : 0 ≤ Nf := Real.sqrt_nonneg _
  have hNf_sq : Nf ^ 2 = ∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ sq_nonneg _)
  have hst : √t * Nf ≤ Nf := mul_le_of_le_one_left hNf_nn hsqrt_le
  have h1' : |hessianLegTerm A t f f| ≤ K₀ * Nf ^ 2 := by nlinarith
  have h2' : |hessianCrossTerm A t a f| ≤ K₀ * (‖a‖ * Nf) := by
    have hle : K₀ * ‖a‖ * (√t * Nf) ≤ K₀ * ‖a‖ * Nf :=
      mul_le_mul_of_nonneg_left hst (mul_nonneg hK₀_pos.le (norm_nonneg a))
    linarith
  have h3' : |hessianIterTerm A t f f| ≤ K₀ * Nf ^ 2 := by
    have hmul : (√t * Nf) * (√t * Nf) ≤ Nf * Nf :=
      mul_le_mul hst hst (mul_nonneg (Real.sqrt_nonneg _) hNf_nn) hNf_nn
    have hle : K₀ * (√t * Nf) * (√t * Nf) ≤ K₀ * (Nf * Nf) := by
      rw [mul_assoc K₀]; exact mul_le_mul_of_nonneg_left hmul hK₀_pos.le
    nlinarith
  have hyoung : ‖a‖ * Nf ≤ (1 / 2 : ℝ) * (‖a‖ ^ 2 + Nf ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - Nf)]
  rw [lam_extendedHessian_eq_split A ht_icc a hf, ← hNf_sq]
  calc |hessianLegTerm A t f f + hessianCrossTerm A t a f + hessianIterTerm A t f f|
    _ ≤ |hessianLegTerm A t f f + hessianCrossTerm A t a f| + |hessianIterTerm A t f f| :=
        abs_add_le _ _
    _ ≤ (|hessianLegTerm A t f f| + |hessianCrossTerm A t a f|) + |hessianIterTerm A t f f| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ K₀ * Nf ^ 2 + K₀ * ((1 / 2 : ℝ) * (‖a‖ ^ 2 + Nf ^ 2)) + K₀ * Nf ^ 2 := by
        nlinarith
    _ = (1 / 2 : ℝ) * K₀ * ‖a‖ ^ 2 + (5 / 2 : ℝ) * K₀ * Nf ^ 2 := by ring
    _ ≤ (5 / 2 : ℝ) * K₀ * (‖a‖ ^ 2 + Nf ^ 2) := by
        nlinarith [sq_nonneg ‖a‖]

/-- Continuous quadratic extension `extendedHessianK A t : KSpace (d - 1) t → ℝ` of
`⟨λ(t), \widehat{H^t}(a, f)⟩` to `KSpace (d - 1) t = ℝ^{d-1} × L²([0, t], ℝ^{d-1})`. -/
def extendedHessianK (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) :
    KSpace (d - 1) t → ℝ :=
  fun p ↦ (lam t).2 (extendedHessian A t p.fst p.snd)

lemma extendedHessianK_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) :
    extendedHessianK A t = fun p ↦ (lam t).2 (extendedHessian A t p.fst p.snd) := by rfl

lemma extendedHessianK_apply (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (p : KSpace (d - 1) t) :
    extendedHessianK A t p = (lam t).2 (extendedHessian A t p.fst p.snd) := by rfl

private lemma ae_Icc_of_Ioo {t : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ x ∂volume.restrict (Ioo 0 t), P x) :
    ∀ᵐ x ∂volume.restrict (Icc 0 t), P x := by
  have hμ : volume.restrict (Ioo 0 t) = volume.restrict (Icc 0 t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  exact hμ ▸ h

private lemma memLp_Icc_of_lp {d' : ℕ} {t : ℝ}
    (g : Lp (EuclideanSpace ℝ (Fin d')) 2 (volume.restrict (Ioo 0 t))) :
    MemLp (g : ℝ → EuclideanSpace ℝ (Fin d')) 2 (volume.restrict (Icc 0 t)) :=
  (Lp.memLp g).mono_measure
    (Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := t))).symm.le

private lemma lp_norm_sq_eq_intervalIntegral {d' : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (g : Lp (EuclideanSpace ℝ (Fin d')) 2 (volume.restrict (Ioo 0 t))) :
    ‖g‖ ^ 2 = ∫ τ in (0 : ℝ)..t, ‖(g : ℝ → EuclideanSpace ℝ (Fin d')) τ‖ ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g, intervalIntegral.integral_of_le ht,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma legTerm_integrable (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) {f g : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : MemLp f 2 (volume.restrict (Icc 0 t))) (hg : MemLp g 2 (volume.restrict (Icc 0 t))) :
    IntervalIntegrable (fun τ ↦ ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
      f τ j * g τ k * legKernel A t τ j k) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  refine integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have hmul : IntegrableOn (fun τ ↦ f τ j * g τ k) (Icc 0 t) :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ).comp_memLp'
      hf).integrable_mul
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ).comp_memLp' hg)
  have hc : ContinuousOn (fun τ ↦ legKernel A t τ j k) (Icc 0 t) :=
    (continuousOn_legKernel A j k).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hτ ↦ ⟨ht, ⟨hτ.1, hτ.2.trans ht.2⟩⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine (hmul.norm.mul_const (max B 0)).mono'
    (hmul.aestronglyMeasurable.mul (hc.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs (legKernel A t τ j k) ▸ hB τ hτ).trans (le_max_left B 0))
    (abs_nonneg _)

private lemma crossTerm_integrable (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) (a : EuclideanSpace ℝ (Fin (d - 1)))
    {g : ℝ → EuclideanSpace ℝ (Fin (d - 1))} (hg : MemLp g 2 (volume.restrict (Icc 0 t))) :
    IntervalIntegrable (fun τ ↦ ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
      a j * g τ k * crossKernel A t τ j k) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  refine integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have hgk := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ).comp_memLp'
    hg).integrable one_le_two
  have hc : ContinuousOn (fun τ ↦ crossKernel A t τ j k) (Icc 0 t) :=
    (continuousOn_crossKernel A j k).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨ht, ⟨hτ.1, hτ.2.trans ht.2⟩⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ((hgk.const_mul (a j)).norm.mul_const (max B 0)).mono'
    ((hgk.const_mul (a j)).aestronglyMeasurable.mul
      (hc.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs (crossKernel A t τ j k) ▸ hB τ hτ).trans (le_max_left B 0))
    (abs_nonneg _)

private lemma iterTerm_inner_integrable (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) {f g : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : MemLp f 2 (volume.restrict (Icc 0 t))) (hg : MemLp g 2 (volume.restrict (Icc 0 t))) :
    let h : ℝ → ℝ → ℝ := fun θ τ ↦
      ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), f θ j * g τ k * iterKernel A t θ τ j k
    (∀ τ ∈ Icc 0 t, IntervalIntegrable (fun θ ↦ h θ τ) volume 0 τ) ∧
      IntervalIntegrable (fun τ ↦ ∫ θ in (0 : ℝ)..τ, h θ τ) volume 0 t := by
  intro h
  have hf_int : IntegrableOn f (Icc 0 t) := hf.integrable one_le_two
  have hg_int : IntegrableOn g (Icc 0 t) := hg.integrable one_le_two
  have h_prod : IntegrableOn (Function.uncurry h) (Icc 0 t ×ˢ Icc 0 t) := by
    have h_eq : Function.uncurry h = fun p : ℝ × ℝ ↦ ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
        (f p.1 j * g p.2 k) * iterKernel A t p.1 p.2 j k :=
      funext fun p ↦ rfl
    rw [h_eq]
    exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      integrableOn_prod_mul_smul_continuousOn
        (integrableOn_tail_coord hf_int j) (integrableOn_tail_coord hg_int k)
        ((continuousOn_iterKernel A j k).comp
          (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
          fun _ hp ↦ ⟨ht, ⟨hp.1.1, hp.1.2.trans ht.2⟩, ⟨hp.2.1, hp.2.2.trans ht.2⟩⟩)
  have h_slice : ∀ τ ∈ Icc 0 t, IntervalIntegrable (fun θ ↦ h θ τ) volume 0 t := fun τ hτ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    refine integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have hfj := integrableOn_tail_coord hf_int j
    have hc : ContinuousOn (fun θ ↦ iterKernel A t θ τ j k) (Icc 0 t) :=
      (continuousOn_iterKernel A j k).comp
        (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
        fun _ hθ ↦ ⟨ht, ⟨hθ.1, hθ.2.trans ht.2⟩, ⟨hτ.1, hτ.2.trans ht.2⟩⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ((hfj.mul_const (g τ k)).norm.mul_const (max B 0)).mono'
      ((hfj.mul_const (g τ k)).aestronglyMeasurable.mul
        (hc.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs (iterKernel A t θ τ j k) ▸ hB θ hθ).trans (le_max_left B 0))
      (abs_nonneg _)
  refine ⟨fun τ hτ ↦ (h_slice τ hτ).mono_set
    (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le ht.1).symm ▸ hτ)), ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have h_ioc : Integrable (Function.uncurry h) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact h_prod.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have h_tri_int : Integrable (tri.indicator (Function.uncurry h)) (μ.prod μ) :=
    h_ioc.indicator (isClosed_le continuous_fst continuous_snd).measurableSet
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine (MeasureTheory.Integrable.integral_prod_right h_tri_int).congr
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ ↦ ?_))
  have h_ind_eq : (fun θ ↦ tri.indicator (Function.uncurry h) (θ, τ)) =
      (Iic τ).indicator (fun θ ↦ h θ τ) := funext fun θ ↦ by
    by_cases hθτ : θ ≤ τ <;> simp [tri, hθτ]
  dsimp only
  rw [h_ind_eq, setIntegral_indicator measurableSet_Iic,
    show Ioc 0 t ∩ Iic τ = Ioc 0 τ from by
      ext θ; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hτ.2⟩, h2⟩⟩,
    intervalIntegral.integral_of_le hτ.1.le]

private lemma hessianLegTerm_congr_ae (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : 0 ≤ t) {f₁ f₂ g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : f₁ =ᵐ[volume.restrict (Icc 0 t)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (Icc 0 t)] g₂) :
    hessianLegTerm A t f₁ g₁ = hessianLegTerm A t f₂ g₂ := by
  rw [hessianLegTerm_def, hessianLegTerm_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hf' := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf
  have hg' := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hg
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hf',
    (ae_restrict_iff' measurableSet_Ioc).mp hg'] with τ h1 h2 hτ
  rw [uIoc_of_le ht] at hτ
  rw [h1 hτ, h2 hτ]

private lemma hessianCrossTerm_congr_ae (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : 0 ≤ t) (a : EuclideanSpace ℝ (Fin (d - 1)))
    {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hg : g₁ =ᵐ[volume.restrict (Icc 0 t)] g₂) :
    hessianCrossTerm A t a g₁ = hessianCrossTerm A t a g₂ := by
  rw [hessianCrossTerm_def, hessianCrossTerm_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hg' := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hg
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hg'] with τ h2 hτ
  rw [uIoc_of_le ht] at hτ
  rw [h2 hτ]

private lemma hessianIterTerm_congr_ae (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : 0 ≤ t) {f₁ f₂ g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : f₁ =ᵐ[volume.restrict (Icc 0 t)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (Icc 0 t)] g₂) :
    hessianIterTerm A t f₁ g₁ = hessianIterTerm A t f₂ g₂ := by
  rw [hessianIterTerm_def, hessianIterTerm_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hg' := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hg
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hg'] with τ h2 hτ
  rw [uIoc_of_le ht] at hτ
  rw [h2 hτ]
  refine intervalIntegral.integral_congr_ae ?_
  have hf' := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc_right hτ.2)) hf
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hf'] with θ h1 hθ
  rw [uIoc_of_le hτ.1.le] at hθ
  rw [h1 hθ]

private def extendedHessianBilin (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) :
    KSpace (d - 1) t →ₗ[ℝ] KSpace (d - 1) t →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦
        hessianLegTerm A t p.snd q.snd + hessianCrossTerm A t p.fst q.snd +
          hessianIterTerm A t p.snd q.snd
      map_add' := fun q₁ q₂ ↦ by
        let fp : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := p.snd
        let g₁ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := q₁.snd
        let g₂ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := q₂.snd
        let g₁₂ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := (q₁ + q₂).snd
        have hfp : MemLp fp 2 (volume.restrict (Icc 0 t)) := memLp_Icc_of_lp p.snd
        have hg₁ : MemLp g₁ 2 (volume.restrict (Icc 0 t)) := memLp_Icc_of_lp q₁.snd
        have hg₂ : MemLp g₂ 2 (volume.restrict (Icc 0 t)) := memLp_Icc_of_lp q₂.snd
        have hae : g₁₂ =ᵐ[volume.restrict (Icc 0 t)] fun τ ↦ g₁ τ + g₂ τ :=
          ae_Icc_of_Ioo (MeasureTheory.Lp.coeFn_add q₁.snd q₂.snd)
        rw [hessianLegTerm_congr_ae A ht.1 EventuallyEq.rfl hae,
          hessianCrossTerm_congr_ae A ht.1 p.fst hae,
          hessianIterTerm_congr_ae A ht.1 EventuallyEq.rfl hae]
        have hleg : hessianLegTerm A t fp (fun τ ↦ g₁ τ + g₂ τ) =
            hessianLegTerm A t fp g₁ + hessianLegTerm A t fp g₂ := by
          simp only [hessianLegTerm_def]
          rw [← intervalIntegral.integral_add (legTerm_integrable A ht hfp hg₁)
            (legTerm_integrable A ht hfp hg₂)]
          exact intervalIntegral.integral_congr fun τ _ ↦ by
            simp only [PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        have hcross : hessianCrossTerm A t p.fst (fun τ ↦ g₁ τ + g₂ τ) =
            hessianCrossTerm A t p.fst g₁ + hessianCrossTerm A t p.fst g₂ := by
          simp only [hessianCrossTerm_def]
          rw [← intervalIntegral.integral_add (crossTerm_integrable A ht p.fst hg₁)
            (crossTerm_integrable A ht p.fst hg₂)]
          exact intervalIntegral.integral_congr fun τ _ ↦ by
            simp only [PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        have hiter : hessianIterTerm A t fp (fun τ ↦ g₁ τ + g₂ τ) =
            hessianIterTerm A t fp g₁ + hessianIterTerm A t fp g₂ := by
          have hi₁ := iterTerm_inner_integrable A ht hfp hg₁
          have hi₂ := iterTerm_inner_integrable A ht hfp hg₂
          simp only [hessianIterTerm_def]
          rw [← intervalIntegral.integral_add hi₁.2 hi₂.2]
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          have hτ' : τ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ
          rw [← intervalIntegral.integral_add (hi₁.1 τ hτ') (hi₂.1 τ hτ')]
          exact intervalIntegral.integral_congr fun θ _ ↦ by
            simp only [PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        rw [hleg, hcross, hiter]; ring
      map_smul' := fun r q ↦ by
        let fp : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := p.snd
        let g : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := q.snd
        let gr : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := (r • q).snd
        have hae : gr =ᵐ[volume.restrict (Icc 0 t)] fun τ ↦ r • g τ :=
          ae_Icc_of_Ioo (MeasureTheory.Lp.coeFn_smul r q.snd)
        rw [hessianLegTerm_congr_ae A ht.1 EventuallyEq.rfl hae,
          hessianCrossTerm_congr_ae A ht.1 p.fst hae,
          hessianIterTerm_congr_ae A ht.1 EventuallyEq.rfl hae]
        have hleg : hessianLegTerm A t fp (fun τ ↦ r • g τ) = r * hessianLegTerm A t fp g := by
          simp only [hessianLegTerm_def, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun τ _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [PiLp.smul_apply, smul_eq_mul]; ring
        have hcross : hessianCrossTerm A t p.fst (fun τ ↦ r • g τ) =
            r * hessianCrossTerm A t p.fst g := by
          simp only [hessianCrossTerm_def, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun τ _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [PiLp.smul_apply, smul_eq_mul]; ring
        have hiter : hessianIterTerm A t fp (fun τ ↦ r • g τ) = r * hessianIterTerm A t fp g := by
          simp only [hessianIterTerm_def]
          have hin : (fun τ ↦ ∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
              fp θ j * (r • g τ) k * iterKernel A t θ τ j k) =
              fun τ ↦ r * ∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
                fp θ j * g τ k * iterKernel A t θ τ j k := funext fun τ ↦ by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun θ _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [PiLp.smul_apply, smul_eq_mul]; ring
          rw [hin, intervalIntegral.integral_const_mul]
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [hleg, hcross, hiter]; ring }
  map_add' := fun p₁ p₂ ↦ by
    ext q
    let f₁ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := p₁.snd
    let f₂ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := p₂.snd
    let f₁₂ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := (p₁ + p₂).snd
    let gq : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := q.snd
    have hf₁ : MemLp f₁ 2 (volume.restrict (Icc 0 t)) := memLp_Icc_of_lp p₁.snd
    have hf₂ : MemLp f₂ 2 (volume.restrict (Icc 0 t)) := memLp_Icc_of_lp p₂.snd
    have hgq : MemLp gq 2 (volume.restrict (Icc 0 t)) := memLp_Icc_of_lp q.snd
    have hae : f₁₂ =ᵐ[volume.restrict (Icc 0 t)] fun τ ↦ f₁ τ + f₂ τ :=
      ae_Icc_of_Ioo (MeasureTheory.Lp.coeFn_add p₁.snd p₂.snd)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [hessianLegTerm_congr_ae A ht.1 hae EventuallyEq.rfl,
      hessianIterTerm_congr_ae A ht.1 hae EventuallyEq.rfl]
    have hleg : hessianLegTerm A t (fun τ ↦ f₁ τ + f₂ τ) gq =
        hessianLegTerm A t f₁ gq + hessianLegTerm A t f₂ gq := by
      simp only [hessianLegTerm_def]
      rw [← intervalIntegral.integral_add (legTerm_integrable A ht hf₁ hgq)
        (legTerm_integrable A ht hf₂ hgq)]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    have hcross : hessianCrossTerm A t (p₁ + p₂).fst gq =
        hessianCrossTerm A t p₁.fst gq + hessianCrossTerm A t p₂.fst gq := by
      simp only [hessianCrossTerm_def]
      rw [← intervalIntegral.integral_add (crossTerm_integrable A ht p₁.fst hgq)
        (crossTerm_integrable A ht p₂.fst hgq)]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        simp only [WithLp.add_fst, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    have hiter : hessianIterTerm A t (fun τ ↦ f₁ τ + f₂ τ) gq =
        hessianIterTerm A t f₁ gq + hessianIterTerm A t f₂ gq := by
      have hi₁ := iterTerm_inner_integrable A ht hf₁ hgq
      have hi₂ := iterTerm_inner_integrable A ht hf₂ hgq
      simp only [hessianIterTerm_def]
      rw [← intervalIntegral.integral_add hi₁.2 hi₂.2]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ
      rw [← intervalIntegral.integral_add (hi₁.1 τ hτ') (hi₂.1 τ hτ')]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hleg, hcross, hiter]; ring
  map_smul' := fun r p ↦ by
    ext q
    let fp : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := p.snd
    let fr : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := (r • p).snd
    let gq : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := q.snd
    have hae : fr =ᵐ[volume.restrict (Icc 0 t)] fun τ ↦ r • fp τ :=
      ae_Icc_of_Ioo (MeasureTheory.Lp.coeFn_smul r p.snd)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul]
    rw [hessianLegTerm_congr_ae A ht.1 hae EventuallyEq.rfl,
      hessianIterTerm_congr_ae A ht.1 hae EventuallyEq.rfl]
    have hleg : hessianLegTerm A t (fun τ ↦ r • fp τ) gq = r * hessianLegTerm A t fp gq := by
      simp only [hessianLegTerm_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have hcross : hessianCrossTerm A t (r • p).fst gq =
        r * hessianCrossTerm A t p.fst gq := by
      simp only [hessianCrossTerm_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [WithLp.smul_fst, PiLp.smul_apply, smul_eq_mul]; ring
    have hiter : hessianIterTerm A t (fun τ ↦ r • fp τ) gq = r * hessianIterTerm A t fp gq := by
      simp only [hessianIterTerm_def]
      have hin : (fun τ ↦ ∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
          (r • fp θ) j * gq τ k * iterKernel A t θ τ j k) =
          fun τ ↦ r * ∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
            fp θ j * gq τ k * iterKernel A t θ τ j k := funext fun τ ↦ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [hin, intervalIntegral.integral_const_mul]
    rw [hleg, hcross, hiter]; ring

/-- Continuity of `extendedHessianK A t : KSpace (d - 1) t → ℝ` for every `t ∈ [0, A.t₀]`. -/
theorem continuous_extendedHessianK (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) :
    Continuous (extendedHessianK A t) := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_kernel_bound A
  have hsqrt_le : √t ≤ 1 := (Real.sqrt_le_sqrt (ht.2.trans A.ht₀_le)).trans_eq Real.sqrt_one
  have hbound : ∀ p q : KSpace (d - 1) t, ‖extendedHessianBilin A ht p q‖ ≤
    (3 * K₀) * ‖p‖ * ‖q‖ := by
    intro p q
    obtain ⟨h1, h2, h3⟩ := hessian_bilinear_terms_bound A hK₀_pos hK₀ ht p.fst
      (memLp_Icc_of_lp p.snd) (memLp_Icc_of_lp q.snd)
    have hp_sq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
    have hq_sq : ‖q‖ ^ 2 = ‖q.fst‖ ^ 2 + ‖q.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 q
    have hpa : ‖p.fst‖ ≤ ‖p‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖p.snd‖])
    have hpsnd : ‖p.snd‖ ≤ ‖p‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖p.fst‖])
    have hqsnd : ‖q.snd‖ ≤ ‖q‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖q.fst‖])
    have hpf : √(∫ τ in (0 : ℝ)..t, ‖(p.snd : ℝ → EuclideanSpace ℝ (Fin (d - 1))) τ‖ ^ 2) ≤
        ‖p‖ := by
      rw [← lp_norm_sq_eq_intervalIntegral ht.1 p.snd, Real.sqrt_sq (norm_nonneg _)]
      exact hpsnd
    have hqg : √(∫ τ in (0 : ℝ)..t, ‖(q.snd : ℝ → EuclideanSpace ℝ (Fin (d - 1))) τ‖ ^ 2) ≤
        ‖q‖ := by
      rw [← lp_norm_sq_eq_intervalIntegral ht.1 q.snd, Real.sqrt_sq (norm_nonneg _)]
      exact hqsnd
    set Np := √(∫ τ in (0 : ℝ)..t, ‖(p.snd : ℝ → EuclideanSpace ℝ (Fin (d - 1))) τ‖ ^ 2)
    set Nq := √(∫ τ in (0 : ℝ)..t, ‖(q.snd : ℝ → EuclideanSpace ℝ (Fin (d - 1))) τ‖ ^ 2)
    have hst_p : √t * Np ≤ ‖p‖ :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsqrt_le).trans hpf
    have hst_q : √t * Nq ≤ ‖q‖ :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsqrt_le).trans hqg
    have h1' : |hessianLegTerm A t p.snd q.snd| ≤ K₀ * ‖p‖ * ‖q‖ :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpf hK₀_pos.le) hqg
        (Real.sqrt_nonneg _) (mul_nonneg hK₀_pos.le (norm_nonneg p)))
    have h2' : |hessianCrossTerm A t p.fst q.snd| ≤ K₀ * ‖p‖ * ‖q‖ :=
      h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpa hK₀_pos.le) hst_q
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg hK₀_pos.le (norm_nonneg p)))
    have h3' : |hessianIterTerm A t p.snd q.snd| ≤ K₀ * ‖p‖ * ‖q‖ :=
      h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hst_p hK₀_pos.le) hst_q
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg hK₀_pos.le (norm_nonneg p)))
    change |hessianLegTerm A t p.snd q.snd + hessianCrossTerm A t p.fst q.snd +
      hessianIterTerm A t p.snd q.snd| ≤ (3 * K₀) * ‖p‖ * ‖q‖
    calc |hessianLegTerm A t p.snd q.snd + hessianCrossTerm A t p.fst q.snd +
          hessianIterTerm A t p.snd q.snd|
      _ ≤ |hessianLegTerm A t p.snd q.snd + hessianCrossTerm A t p.fst q.snd| +
            |hessianIterTerm A t p.snd q.snd| := abs_add_le _ _
      _ ≤ (|hessianLegTerm A t p.snd q.snd| + |hessianCrossTerm A t p.fst q.snd|) +
            |hessianIterTerm A t p.snd q.snd| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (3 * K₀) * ‖p‖ * ‖q‖ := by linarith
  let B_clm : KSpace (d - 1) t →L[ℝ] KSpace (d - 1) t →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ (extendedHessianBilin A ht) (3 * K₀) hbound
  have heq : extendedHessianK A t = fun p ↦ B_clm p p := funext fun p ↦ by
    rw [extendedHessianK_apply,
      lam_extendedHessian_eq_split A ht p.fst (memLp_Icc_of_lp p.snd)]
    rfl
  rw [heq]
  exact B_clm.continuous₂.comp (continuous_id.prodMk continuous_id)

/-- On `H¹([0, t], ℝ^{d-1})` embedded into `KSpace (d - 1) t`, `extendedHessianK A t` agrees
with `⟨λ(t), \widehat{H^t}(V(t), V)⟩`. -/
theorem extendedHessianK_toKSpace_eq (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) (V : H1Space (d - 1) t ht.1) :
    extendedHessianK A t (H1Space.toKSpace (d - 1) t ht.1 V) =
      (lam t).2 (extendedHessian A t (V.eval t) V.eval) := by
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  have hV_mem : MemLp V.eval 2 (volume.restrict (Icc 0 t)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn V.continuousOn_eval
    exact MemLp.of_bound (V.continuousOn_eval.aestronglyMeasurable measurableSet_Icc) B
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hB τ hτ)
  have hae : (V.toLp : ℝ → EuclideanSpace ℝ (Fin (d - 1))) =ᵐ[volume.restrict (Icc 0 t)]
      V.eval :=
    ae_Icc_of_Ioo V.toLp_ae_eq
  rw [extendedHessianK_apply, H1Space.toKSpace_fst, H1Space.toKSpace_snd,
    lam_extendedHessian_eq_split A ht_icc (V.eval t) (memLp_Icc_of_lp V.toLp),
    lam_extendedHessian_eq_split A ht_icc (V.eval t) hV_mem,
    hessianLegTerm_congr_ae A ht.1.le hae hae,
    hessianCrossTerm_congr_ae A ht.1.le (V.eval t) hae,
    hessianIterTerm_congr_ae A ht.1.le hae hae]

/-- Unique continuous extension of the reduced Hessian from `H¹([0, t], ℝ^{d-1})` to
`KSpace (d - 1) t`. -/
theorem existsUnique_continuous_extension_hessian (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) :
    ∃! H : KSpace (d - 1) t → ℝ, Continuous H ∧
      ∀ V : H1Space (d - 1) t ht.1, H (H1Space.toKSpace (d - 1) t ht.1 V) =
        (lam t).2 (extendedHessian A t (V.eval t) V.eval) :=
  ⟨extendedHessianK A t, ⟨continuous_extendedHessianK A ⟨ht.1.le, ht.2⟩,
    extendedHessianK_toKSpace_eq A ht⟩,
    fun _ ⟨hH_cont, hH_eq⟩ ↦ (denseRange_toKSpace (d - 1) t ht.1).equalizer
      hH_cont (continuous_extendedHessianK A ⟨ht.1.le, ht.2⟩)
      (funext fun V ↦ (hH_eq V).trans (extendedHessianK_toKSpace_eq A ht V).symm)⟩

end BoundedExtension

end

end Papers.arxiv_2610_10813
