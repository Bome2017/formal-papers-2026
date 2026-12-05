module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Julin, Giampiero Palatucci, "A
   counterexample to the fractional Michael-Simon inequality", arXiv:2610.27973,
   https://arxiv.org/abs/2610.27973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.FractionalPerimeter.FirstVariation
public import Papers.arxiv_2610_27973.MaximizerGeometry

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Vanishing of Fractional Mean Curvature on Internal Boundary Spheres

This module formalizes in Lean with standard Lean axioms the inner-sphere stationarity part of
Lemma 2.3 (`lemma_max` / `eq_zero`): for `2 ≤ n`, `0 < s < 1`, `4 ≤ N` even, `0 < R`, and any
maximizer `r ∈ radialSimplex N R` of the fractional perimeter `P_s(A(r))`, the fractional mean
curvature `H_s^{A_{N,R}}(x)` vanishes at every point `x ∈ ∂A_{N,R} ∩ B_R` of every internal
boundary sphere.

## Main declarations

* `Papers.arxiv_2610_27973.fractionalMeanCurvature_maximizer_innerSphere_eq_zero`: Lemma 2.3
  (`lemma_max` / `eq_zero`): `H_s^{A_{N,R}}(x) = 0` for all `x ∈ frontier (openSmoothRep r) ∩ B_R`.

## Source correspondence

* `Julin-Palatucci_MS-fractional.tex`:
  * `\label{lemma_max}`, `\label{eq_zero}` (lines 270--342)

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_27973

open Bornology Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Topology

section InnerCurvature

variable {n : ℕ}

private theorem nontrivial_euclid_curv (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
  simp at this

private theorem volume_sphere_eq_zero_curv (hn : 1 ≤ n) (ρ : ℝ) :
    volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ) = 0 := by
  have := nontrivial_euclid_curv hn
  have hae := (volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_closedBall_ae_eq_ball 0 ρ
  have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
      Metric.closedBall 0 ρ \ Metric.ball 0 ρ := fun x hx ↦ ⟨hx.le, not_lt_of_ge hx.ge⟩
  exact measure_mono_null hsub (ae_eq_set.mp hae).1

private theorem closure_openSmoothRep_radial {N : ℕ} (r : Fin N → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ = ‖y‖) :
    x ∈ closure (openSmoothRep (n := n) r) ↔ y ∈ closure (openSmoothRep (n := n) r) := by
  let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hRx : R x = y := Submodule.reflection_sub hxy
  have hpre_ann : (R.toHomeomorph : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      annularSet (n := n) r = annularSet (n := n) r := by
    ext z
    exact annularSet_radial r (R.norm_map z)
  have hpre_rep : (R.toHomeomorph : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      openSmoothRep (n := n) r = openSmoothRep (n := n) r := by
    rw [openSmoothRep_def, R.toHomeomorph.preimage_interior, R.toHomeomorph.preimage_closure]
    exact congrArg (interior ∘ closure) hpre_ann
  have hpre_cl : (R.toHomeomorph : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      closure (openSmoothRep (n := n) r) = closure (openSmoothRep (n := n) r) := by
    rw [R.toHomeomorph.preimage_closure, hpre_rep]
  calc
    x ∈ closure (openSmoothRep (n := n) r) ↔
        x ∈ (R.toHomeomorph : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
          closure (openSmoothRep (n := n) r) := by rw [hpre_cl]
    _ ↔ y ∈ closure (openSmoothRep (n := n) r) := by simp [hRx]

private theorem ae_eq_image_of_differentiable
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_diff : Differentiable ℝ f)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))} (hS : S₁ =ᵐ[volume] S₂) :
    f '' S₁ =ᵐ[volume] f '' S₂ := by
  rw [ae_eq_set] at hS ⊢
  have h1 : f '' S₁ \ f '' S₂ ⊆ f '' (S₁ \ S₂) := by
    rintro y ⟨⟨x, hx1, rfl⟩, hx2⟩
    exact ⟨x, ⟨hx1, fun hx2' ↦ hx2 ⟨x, hx2', rfl⟩⟩, rfl⟩
  have h2 : f '' S₂ \ f '' S₁ ⊆ f '' (S₂ \ S₁) := by
    rintro y ⟨⟨x, hx2, rfl⟩, hx1⟩
    exact ⟨x, ⟨hx2, fun hx1' ↦ hx1 ⟨x, hx1', rfl⟩⟩, rfl⟩
  exact ⟨measure_mono_null h1
      (MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        hf_diff.differentiableOn hS.1),
    measure_mono_null h2
      (MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        hf_diff.differentiableOn hS.2)⟩

private theorem image_compl_eq_compl_image {α β : Type*} {f : α → β}
    (hf : Function.Bijective f) (S : Set α) :
    (f '' S)ᶜ = f '' Sᶜ := by
  ext y
  rcases hf.2 y with ⟨x, rfl⟩
  simp only [mem_compl_iff, mem_image]
  constructor
  · intro hx
    exact ⟨x, fun h ↦ hx ⟨x, h, rfl⟩, rfl⟩
  · rintro ⟨z, hz, hzx⟩ ⟨w, hw, hwx⟩
    exact hz (hf.1 (hzx.trans hwx.symm) ▸ hw)

private theorem exists_isolating_radius {m : ℕ} {ρ : Fin m → ℝ} (hρ_mono : StrictMono ρ)
    {R ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_lt : ρ₀ < R) (k₀ : Fin m) (hk₀ : ρ k₀ = ρ₀) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < ρ₀ - δ ∧ ρ₀ + δ < R ∧
      ∀ k : Fin m, k ≠ k₀ → ρ k ∉ Ioo (ρ₀ - δ) (ρ₀ + δ) := by
  let d₁ : ℝ := min (ρ₀ / 2) ((R - ρ₀) / 2)
  have hd₁ : 0 < d₁ := lt_min (half_pos hρ₀_pos) (half_pos (sub_pos.mpr hρ₀_lt))
  let S : Finset (Fin m) := Finset.univ.erase k₀
  by_cases hS : S.Nonempty
  · let d₂ : ℝ := S.inf' hS fun k ↦ |ρ k - ρ₀|
    have hd₂ : 0 < d₂ := by
      rw [Finset.lt_inf'_iff]
      intro k hk
      have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      rw [abs_pos, sub_ne_zero, ← hk₀]
      exact hρ_mono.injective.ne hne
    refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_, ?_, fun k hk hmem ↦ ?_⟩
    · have hle : min d₁ d₂ ≤ ρ₀ / 2 := (min_le_left d₁ d₂).trans (min_le_left _ _)
      linarith
    · have hle : min d₁ d₂ ≤ (R - ρ₀) / 2 := (min_le_left d₁ d₂).trans (min_le_right _ _)
      linarith
    · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
      have hd_le : min d₁ d₂ ≤ |ρ k - ρ₀| :=
        (min_le_right d₁ d₂).trans (Finset.inf'_le (fun j ↦ |ρ j - ρ₀|) hkS)
      rw [mem_Ioo] at hmem
      have habs : |ρ k - ρ₀| < min d₁ d₂ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨d₁, hd₁, ?_, ?_, fun k hk _ ↦ ?_⟩
    · have hle : d₁ ≤ ρ₀ / 2 := min_le_left _ _
      linarith
    · have hle : d₁ ≤ (R - ρ₀) / 2 := min_le_right _ _
      linarith
    · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
      rw [hS] at hkS
      exact False.elim (Finset.notMem_empty k hkS)

private theorem exists_radial_bump_data {ρ₀ δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : ℝ → ℝ) (M : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ψ ρ₀ = 1 ∧
      (∀ u : ℝ, u ∉ Ioo (ρ₀ - δ) (ρ₀ + δ) → ψ u = 0) ∧
      0 < M ∧ ∀ u : ℝ, |deriv ψ u| ≤ M := by
  let b : ContDiffBump ρ₀ :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := half_pos hδ
      rIn_lt_rOut := half_lt_self hδ }
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (b : ℝ → ℝ) := b.contDiff
  have hψ_one : b ρ₀ = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ).le)
  have hψ_zero : ∀ u : ℝ, u ∉ Ioo (ρ₀ - δ) (ρ₀ + δ) → b u = 0 := by
    intro u hu
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    by_contra hlt
    push Not at hlt
    rw [abs_sub_lt_iff] at hlt
    exact hu ⟨by linarith, by linarith⟩
  have hderiv_cont : Continuous (deriv (b : ℝ → ℝ)) :=
    (b.contDiff (n := (2 : ℕ∞))).continuous_deriv (by decide)
  have hderiv_supp : HasCompactSupport (deriv (b : ℝ → ℝ)) :=
    b.hasCompactSupport.deriv
  obtain ⟨M₀, hM₀⟩ := hderiv_supp.exists_bound_of_continuous hderiv_cont
  refine ⟨b, max M₀ 1, hψ_cd, hψ_one, hψ_zero, zero_lt_one.trans_le (le_max_right M₀ 1),
    fun u ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (hM₀ u).trans (le_max_left M₀ 1)

private theorem radialVectorField_contDiff {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    {ρ₀ δ : ℝ} (hlow : 0 < ρ₀ - δ)
    (hψ_zero : ∀ u : ℝ, u ∉ Ioo (ρ₀ - δ) (ρ₀ + δ) → ψ u = 0) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
      if ‖y‖ = 0 then (0 : EuclideanSpace ℝ (Fin n)) else (ψ ‖y‖ / ‖y‖) • y) := by
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ if ‖y‖ = 0 then 0 else (ψ ‖y‖ / ‖y‖) • y
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · have hy_in : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ₀ - δ) := by
      rw [mem_ball_zero_iff, ← hy0]
      exact hlow
    have hev : X =ᶠ[𝓝 y] fun _ ↦ (0 : EuclideanSpace ℝ (Fin n)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_in] with z hz
      rw [mem_ball_zero_iff] at hz
      have hz_not : ‖z‖ ∉ Ioo (ρ₀ - δ) (ρ₀ + δ) := fun h ↦ by linarith [h.1]
      simp [X, hψ_zero ‖z‖ hz_not]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
    have hnorm_cd : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y :=
      contDiffAt_norm ℝ hy_ne
    have hnum_cd : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ ψ ‖z‖) y :=
      hψ_cd.contDiffAt.comp y hnorm_cd
    have hquot_cd : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ ψ ‖z‖ / ‖z‖) y :=
      hnum_cd.div hnorm_cd hy_pos.ne'
    have hsmul_cd :
        ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ (ψ ‖z‖ / ‖z‖) • z) y :=
      hquot_cd.smul contDiffAt_id
    have hev : X =ᶠ[𝓝 y] fun z ↦ (ψ ‖z‖ / ‖z‖) • z := by
      filter_upwards [(isOpen_ne (x := (0 : EuclideanSpace ℝ (Fin n)))).mem_nhds hy_ne] with z hz
      simp [X, hz]
    exact hsmul_cd.congr_of_eventuallyEq hev

private theorem radialProfile_bijective_and_strictMono {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    {M : ℝ} (hM : 0 < M) (hψ_deriv : ∀ u : ℝ, |deriv ψ u| ≤ M)
    {t : ℝ} (ht : |t| < 1 / (2 * M)) :
    StrictMono (fun u : ℝ ↦ u + t * ψ u) ∧
      Function.Bijective (fun u : ℝ ↦ u + t * ψ u) := by
  let f : ℝ → ℝ := fun u ↦ u + t * ψ u
  have hf_diff : Differentiable ℝ f :=
    differentiable_id.add ((differentiable_const t).mul (hψ_cd.differentiable one_ne_zero))
  have hf_deriv : ∀ u : ℝ, deriv f u = 1 + t * deriv ψ u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt ψ (deriv ψ u) u :=
      (hψ_cd.differentiable one_ne_zero u).hasDerivAt
    exact (h1.add (h2.const_mul t)).deriv
  have hstep : ∀ u v : ℝ, u < v → (1 / 2) * (v - u) ≤ f v - f u := by
    intro u v huv
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f huv
      hf_diff.continuous.continuousOn hf_diff.differentiableOn
    have hbound : |t * deriv ψ c| ≤ 1 / 2 := by
      rw [abs_mul]
      calc
        |t| * |deriv ψ c| ≤ (1 / (2 * M)) * M :=
          mul_le_mul ht.le (hψ_deriv c) (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hM.ne']
    have hc_ge : 1 / 2 ≤ deriv f c := by
      rw [hf_deriv c]
      have := (abs_le.mp hbound).1
      linarith
    rw [hc, le_div_iff₀ (sub_pos.mpr huv)] at hc_ge
    linarith
  have hf_mono : StrictMono f := by
    intro u v huv
    have h1 := hstep u v huv
    linarith [sub_pos.mpr huv]
  refine ⟨hf_mono, hf_mono.injective, fun y ↦ ?_⟩
  let B : ℝ := 2 * |y - f 0| + 1
  have hB_pos : 0 < B := by positivity
  have hleft : f (-B) ≤ y := by
    have h1 := hstep (-B) 0 (neg_lt_zero.mpr hB_pos)
    have habs : -(y - f 0) ≤ |y - f 0| := neg_le_abs (y - f 0)
    dsimp [B] at h1
    linarith
  have hright : y ≤ f B := by
    have h1 := hstep 0 B hB_pos
    have habs : y - f 0 ≤ |y - f 0| := le_abs_self (y - f 0)
    dsimp [B] at h1
    linarith
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : -B ≤ B)
    hf_diff.continuous.continuousOn ⟨hleft, hright⟩
  exact ⟨u, hu⟩

private theorem radialPerturbation_bijective {ψ : ℝ → ℝ} {t : ℝ}
    {f : ℝ → ℝ} (hf_def : f = fun u ↦ u + t * ψ u)
    (hf0 : f 0 = 0) (hf_mono : StrictMono f) (hf_bij : Function.Bijective f) :
    let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ if ‖y‖ = 0 then 0 else (ψ ‖y‖ / ‖y‖) • y
    (∀ y : EuclideanSpace ℝ (Fin n), ‖y + t • X y‖ = f ‖y‖) ∧
      Function.Bijective (fun y : EuclideanSpace ℝ (Fin n) ↦ y + t • X y) := by
  intro X
  have hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin n), ‖y + t • X y‖ = f ‖y‖ := by
    intro y
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
    · have hy_zero : y = 0 := norm_eq_zero.mp hy0.symm
      subst hy_zero
      simp [X, hf0]
    · have hne : ‖y‖ ≠ 0 := hy_pos.ne'
      have hvec : y + t • X y = (f ‖y‖ / ‖y‖) • y := by
        dsimp [X]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), smul_smul]
        nth_rw 1 [← one_smul ℝ y]
        rw [← add_smul, hf_def]
        congr 1
        field_simp [hne]
      have hf_pos : 0 < f ‖y‖ := hf0 ▸ hf_mono hy_pos
      rw [hvec, norm_smul, Real.norm_of_nonneg (div_nonneg hf_pos.le hy_pos.le),
        div_mul_cancel₀ _ hne]
  refine ⟨hnorm_eq, ?_, ?_⟩
  · intro y₁ y₂ heq
    dsimp only at heq
    have hn12 : f ‖y₁‖ = f ‖y₂‖ := by
      rw [← hnorm_eq y₁, ← hnorm_eq y₂, heq]
    have hnorm12 : ‖y₁‖ = ‖y₂‖ := hf_bij.1 hn12
    rcases eq_or_lt_of_le (norm_nonneg y₁) with hy0 | hy_pos
    · have hy1_0 : y₁ = 0 := norm_eq_zero.mp hy0.symm
      have hy2_0 : y₂ = 0 := norm_eq_zero.mp (hnorm12.symm.trans hy0.symm)
      rw [hy1_0, hy2_0]
    · have hne1 : ‖y₁‖ ≠ 0 := hy_pos.ne'
      have hne2 : ‖y₂‖ ≠ 0 := hnorm12 ▸ hne1
      have hf_pos : 0 < f ‖y₁‖ := hf0 ▸ hf_mono hy_pos
      have hc_ne : f ‖y₁‖ / ‖y₁‖ ≠ 0 := div_ne_zero hf_pos.ne' hne1
      have hv1 : y₁ + t • X y₁ = (f ‖y₁‖ / ‖y₁‖) • y₁ := by
        dsimp [X]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h), smul_smul]
        nth_rw 1 [← one_smul ℝ y₁]
        rw [← add_smul, hf_def]
        congr 1
        field_simp [hne1]
      have hv2 : y₂ + t • X y₂ = (f ‖y₁‖ / ‖y₁‖) • y₂ := by
        dsimp [X]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne2 h), hnorm12, smul_smul]
        nth_rw 1 [← one_smul ℝ y₂]
        rw [← add_smul, hf_def]
        congr 1
        field_simp [hne2]
      rw [hv1, hv2] at heq
      exact smul_right_injective _ hc_ne heq
  · intro z
    rcases eq_or_ne z 0 with rfl | hz_ne
    · exact ⟨0, by simp [X]⟩
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      obtain ⟨u, hu⟩ := hf_bij.2 ‖z‖
      have hu_pos : 0 < u := by
        by_contra hle
        push Not at hle
        have hfu : f u ≤ 0 := hf0 ▸ hf_mono.monotone hle
        linarith
      let y : EuclideanSpace ℝ (Fin n) := (u / ‖z‖) • z
      have hy_norm : ‖y‖ = u := by
        dsimp [y]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hu_pos.le hz_pos.le),
          div_mul_cancel₀ _ hz_pos.ne']
      refine ⟨y, ?_⟩
      have hy_ne : ‖y‖ ≠ 0 := hy_norm ▸ hu_pos.ne'
      dsimp [X]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy_ne h), hy_norm, smul_smul]
      nth_rw 1 [← one_smul ℝ y]
      rw [← add_smul]
      have hcoef : 1 + t * (ψ u / u) = f u / u := by
        rw [hf_def]
        field_simp [hu_pos.ne']
      rw [hcoef, hu]
      dsimp [y]
      rw [smul_smul]
      have h1 : ‖z‖ / u * (u / ‖z‖) = 1 := by field_simp [hz_pos.ne', hu_pos.ne']
      rw [h1, one_smul]

private theorem integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : Integrable f (μ a) := hf a (Finset.mem_insert_self a t)
    have hfs : ∀ i ∈ t, Integrable f (μ i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add_measure hfa (integrable_finset_sum_measure hfs), ih hfs]

/-- **Lemma 2.3 (Inner-Sphere Stationarity)**: for `2 ≤ n`, `0 < s < 1`, `4 ≤ N` even, `0 < R`,
and any maximizer `r ∈ radialSimplex N R` of the fractional perimeter `P_s(A(r))`, the fractional
mean curvature `H_s^{A_{N,R}}(x)` vanishes on every internal boundary sphere
`frontier (openSmoothRep r) ∩ Metric.ball 0 R`. -/
theorem fractionalMeanCurvature_maximizer_innerSphere_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    {R : ℝ} (hR : 0 < R) {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R)
    (hmax : IsMaxOn
      (fun t : Fin N → ℝ ↦
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
      (radialSimplex N R) r)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (openSmoothRep (n := n) r) ∩ Metric.ball 0 R) :
    TauCeti.PDE.fractionalMeanCurvature s (openSmoothRep (n := n) r) x = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : Set E := openSmoothRep (n := n) r
  let Ω : Set E := closure A
  obtain ⟨hΩ, hA, hintΩ⟩ := isCompactSmoothDomain_closure_openSmoothRep (n := n) hn hr
  obtain ⟨m, ρ, ε, hm_pos, _, hρ_mono, hρ_pos, hρ_le, hρ_last, _, hε_sign, _, hfr_A, _,
    hfr_inner, hsm_A, hnorm_A⟩ :=
    exists_concentricSpheres_of_isMaxOn_radialSimplex (n := n) hn hs0 hs1 (by omega : 2 ≤ N)
      hEven hR hr hmax
  have hsm_Ω : TauCeti.PDE.surfaceMeasure Ω = TauCeti.PDE.surfaceMeasure A := by
    change TauCeti.PDE.surfaceMeasure Ω = TauCeti.PDE.surfaceMeasure (openSmoothRep (n := n) r)
    rw [← hintΩ, hΩ.surfaceMeasure_interior]
  have hnorm_Ω : TauCeti.PDE.boundaryOutwardUnitNormal Ω =
      TauCeti.PDE.boundaryOutwardUnitNormal A := by
    change TauCeti.PDE.boundaryOutwardUnitNormal Ω =
      TauCeti.PDE.boundaryOutwardUnitNormal (openSmoothRep (n := n) r)
    rw [← hintΩ, TauCeti.PDE.boundaryOutwardUnitNormal_interior]
  have hΩ_ae_A : Ω =ᵐ[volume] A := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : Ω \ A ⊆ frontier A := by
        rw [(isOpen_openSmoothRep r).frontier_eq]
      rw [hfr_A] at hsub
      exact measure_mono_null hsub
        (measure_iUnion_null fun k ↦ volume_sphere_eq_zero_curv (by omega) (ρ k))
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hΩ_ae_ann : Ω =ᵐ[volume] annularSet (n := n) r :=
    hΩ_ae_A.trans (openSmoothRep_ae_eq_annularSet (n := n) (by omega) hr)
  have hH_Ω_eq_A : TauCeti.PDE.fractionalMeanCurvature s Ω x =
      TauCeti.PDE.fractionalMeanCurvature s A x :=
    TauCeti.PDE.fractionalMeanCurvature_congr_ae s hΩ_ae_A x
  rw [← hH_Ω_eq_A]
  rw [hfr_inner, mem_iUnion] at hx
  rcases hx with ⟨j, hx_sph⟩
  let k₀ : Fin m := ⟨j.1, by omega⟩
  let ρ₀ : ℝ := ρ k₀
  have hx_sph₀ : x ∈ Metric.sphere (0 : E) ρ₀ := hx_sph
  have hρ₀_pos : 0 < ρ₀ := hρ_pos k₀
  have hρ₀_lt_R : ρ₀ < R := by
    have hk_lt : k₀ < ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ := Fin.mk_lt_mk.mpr j.2
    rw [← hρ_last hm_pos]
    exact hρ_mono hk_lt
  obtain ⟨δ, hδ_pos, hlow_pos, hhigh_lt, h_isol⟩ :=
    exists_isolating_radius hρ_mono hρ₀_pos hρ₀_lt_R k₀ rfl
  obtain ⟨ψ, M, hψ_cd, hψ_one, hψ_zero, hM_pos, hψ_deriv⟩ := exists_radial_bump_data hδ_pos
  have hψ_cd1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by decide)
  let X : E → E := fun y ↦ if ‖y‖ = 0 then 0 else (ψ ‖y‖ / ‖y‖) • y
  have hX_cd1 : ContDiff ℝ 1 X := radialVectorField_contDiff hψ_cd1 hlow_pos hψ_zero
  let τ₀ : ℝ := 1 / (2 * M)
  have hτ₀_pos : 0 < τ₀ := by positivity
  let g : ℝ → ℝ := fun t ↦
    (MeasureTheory.nonlocalInteraction s ((fun y ↦ y + t • X y) '' Ω)
      ((fun y ↦ y + t • X y) '' Ω)ᶜ).toReal
  have hg_locMax : IsLocalMax g 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hτ₀_pos) fun t ht ↦ ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    let f : ℝ → ℝ := fun u ↦ u + t * ψ u
    obtain ⟨hf_mono, hf_bij⟩ := radialProfile_bijective_and_strictMono hψ_cd1 hM_pos hψ_deriv ht
    have h0_not : (0 : ℝ) ∉ Ioo (ρ₀ - δ) (ρ₀ + δ) := fun h ↦ by linarith [h.1]
    have hR_not : R ∉ Ioo (ρ₀ - δ) (ρ₀ + δ) := fun h ↦ by linarith [h.2]
    have hf0 : f 0 = 0 := by simp [f, hψ_zero 0 h0_not]
    have hfR : f R = R := by simp [f, hψ_zero R hR_not]
    obtain ⟨hnorm_eq, hΦ_bij⟩ :=
      radialPerturbation_bijective (n := n) (t := t) rfl hf0 hf_mono hf_bij
    let Φ : E → E := fun y ↦ y + t • X y
    have hΦ_diff : Differentiable ℝ Φ :=
      differentiable_id.add ((hX_cd1.differentiable one_ne_zero).const_smul t)
    have hΦ_ann : Φ '' annularSet (n := n) r = annularSet (n := n) (f ∘ r) := by
      ext z
      rcases hΦ_bij.2 z with ⟨y, rfl⟩
      rw [hΦ_bij.1.mem_set_image, mem_annularSet_iff, mem_annularSet_iff]
      refine exists_congr fun i ↦ ?_
      simp only [Function.comp_apply, hnorm_eq y]
      exact and_congr hf_mono.lt_iff_lt.symm hf_mono.lt_iff_lt.symm
    have hΦ_ae : Φ '' Ω =ᵐ[volume] annularSet (n := n) (f ∘ r) := by
      rw [← hΦ_ann]
      exact ae_eq_image_of_differentiable hΦ_diff hΩ_ae_ann
    have hΦ_ae_compl : (Φ '' Ω)ᶜ =ᵐ[volume] (annularSet (n := n) (f ∘ r))ᶜ := by
      rw [image_compl_eq_compl_image hΦ_bij Ω, ← hΦ_ann,
        image_compl_eq_compl_image hΦ_bij (annularSet (n := n) r)]
      exact ae_eq_image_of_differentiable hΦ_diff hΩ_ae_ann.compl
    have hg_t : g t = (MeasureTheory.nonlocalInteraction s
        (annularSet (n := n) (f ∘ r)) (annularSet (n := n) (f ∘ r))ᶜ).toReal := by
      dsimp [g, Φ]
      rw [MeasureTheory.nonlocalInteraction_congr_ae s hΦ_ae hΦ_ae_compl]
    have hg_0 : g 0 = (MeasureTheory.nonlocalInteraction s
        (annularSet (n := n) r) (annularSet (n := n) r)ᶜ).toReal := by
      have himg0 : (fun y : E ↦ y + (0 : ℝ) • X y) '' Ω = Ω := by
        ext z
        simp
      dsimp [g]
      rw [himg0, MeasureTheory.nonlocalInteraction_congr_ae s hΩ_ae_ann hΩ_ae_ann.compl]
    rw [hg_t, hg_0]
    exact hmax (comp_mem_radialSimplex hr hf0 hfR fun _ _ _ _ hab ↦ hf_mono.monotone hab)
  have hg_deriv : HasDerivAt g
      (∫ y, TauCeti.PDE.fractionalMeanCurvature s Ω y *
        ⟪X y, TauCeti.PDE.boundaryOutwardUnitNormal Ω y⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) 0 :=
    TauCeti.PDE.hasDerivAt_nonlocalInteraction_compl_toReal_deformation hn hs0 hs1 hΩ hX_cd1
  have hint_zero : ∫ y, TauCeti.PDE.fractionalMeanCurvature s Ω y *
      ⟪X y, TauCeti.PDE.boundaryOutwardUnitNormal Ω y⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω = 0 :=
    hg_locMax.hasDerivAt_eq_zero hg_deriv
  let μ : Fin m → Measure E := fun k ↦
    (μHE[n - 1] : Measure E).restrict (Metric.sphere 0 (ρ k))
  let F : E → ℝ := fun y ↦
    TauCeti.PDE.fractionalMeanCurvature s Ω y * ⟪X y, TauCeti.PDE.boundaryOutwardUnitNormal Ω y⟫_ℝ
  have hF_const : ∀ k : Fin m, ∀ y ∈ Metric.sphere (0 : E) (ρ k),
      F y = if k = k₀ then ε k₀ * TauCeti.PDE.fractionalMeanCurvature s Ω x else 0 := by
    intro k y hy
    have hy_norm : ‖y‖ = ρ k := mem_sphere_zero_iff_norm.mp hy
    have hy_ne : ‖y‖ ≠ 0 := hy_norm ▸ (hρ_pos k).ne'
    dsimp [F]
    rw [hnorm_Ω, hnorm_A k y hy]
    split_ifs with hk
    · subst hk
      have hXy : X y = ρ₀⁻¹ • y := by
        dsimp [X, ρ₀]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy_ne h), hy_norm, hψ_one, one_div]
      have hHy : TauCeti.PDE.fractionalMeanCurvature s Ω y =
          TauCeti.PDE.fractionalMeanCurvature s Ω x :=
        TauCeti.PDE.fractionalMeanCurvature_eq_on_sphere_of_radial s
          (fun y z ↦ closure_openSmoothRep_radial (n := n) r (x := y) (y := z)) hy hx_sph₀
      rw [hXy, hHy, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hy_norm]
      simp only [conj_trivial]
      have hcalc : ρ₀⁻¹ * (ε k₀ * (ρ k₀)⁻¹ * ρ k₀ ^ 2) = ε k₀ := by
        have hk₀_ne : ρ k₀ ≠ 0 := hρ₀_pos.ne'
        dsimp [ρ₀]
        field_simp [hk₀_ne]
      rw [hcalc, mul_comm]
    · have hψk : ψ (ρ k) = 0 := hψ_zero (ρ k) (h_isol k hk)
      have hXy : X y = 0 := by
        dsimp [X]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy_ne h), hy_norm, hψk, zero_div, zero_smul]
      rw [hXy, inner_zero_left, mul_zero]
  have hμ_fin : ∀ k : Fin m, μ k Set.univ < ⊤ := by
    intro k
    have hsm_lt : TauCeti.PDE.surfaceMeasure Ω Set.univ < ⊤ := by
      rw [hsm_Ω]
      exact TauCeti.PDE.surfaceMeasure_lt_top hn hA
    have hsum_apply : ∀ s : Finset (Fin m), (∑ i ∈ s, μ i) Set.univ = ∑ i ∈ s, μ i Set.univ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg₂ (· + ·) rfl ih
    rw [hsm_Ω, hsm_A] at hsm_lt
    change (∑ i : Fin m, μ i) Set.univ < ⊤ at hsm_lt
    rw [hsum_apply] at hsm_lt
    exact lt_of_le_of_lt
      (Finset.single_le_sum (f := fun i : Fin m ↦ μ i Set.univ) (fun _ _ ↦ bot_le)
        (Finset.mem_univ k))
      hsm_lt
  have hF_int : ∀ k : Fin m, Integrable F (μ k) := by
    intro k
    have hμ_fin' : IsFiniteMeasure (μ k) := ⟨hμ_fin k⟩
    have hae : F =ᵐ[μ k] fun _ ↦
        if k = k₀ then ε k₀ * TauCeti.PDE.fractionalMeanCurvature s Ω x else 0 := by
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
      exact hF_const k y hy
    exact (integrable_const _).congr hae.symm
  have hμ_int : ∀ k : Fin m,
      ∫ y, F y ∂(μ k) =
        if k = k₀ then
          (μ k₀ Set.univ).toReal * (ε k₀ * TauCeti.PDE.fractionalMeanCurvature s Ω x)
        else 0 := by
    intro k
    have hae : F =ᵐ[μ k] fun _ ↦
        if k = k₀ then ε k₀ * TauCeti.PDE.fractionalMeanCurvature s Ω x else 0 := by
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
      exact hF_const k y hy
    rw [integral_congr_ae hae, integral_const, smul_eq_mul]
    split_ifs with hk
    · subst hk
      simp [Measure.real]
    · simp
  have hsum_eq : ∫ y, F y ∂TauCeti.PDE.surfaceMeasure Ω =
      (μ k₀ Set.univ).toReal * (ε k₀ * TauCeti.PDE.fractionalMeanCurvature s Ω x) := by
    rw [hsm_Ω, hsm_A, integral_finset_sum_measure fun k _ ↦ hF_int k]
    rw [Finset.sum_eq_single k₀]
    · simp [hμ_int k₀]
    · intro k _ hk
      simp [hμ_int k, hk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k₀))
  have hprod_zero :
      (μ k₀ Set.univ).toReal * (ε k₀ * TauCeti.PDE.fractionalMeanCurvature s Ω x) = 0 := by
    rw [← hsum_eq]
    exact hint_zero
  have hμ₀_pos : 0 < (μ k₀ Set.univ).toReal := by
    have hsm_ball : TauCeti.PDE.surfaceMeasure (Metric.closedBall (0 : E) ρ₀) = μ k₀ := by
      rw [TauCeti.PDE.surfaceMeasure_def,
        TauCeti.PDE.frontier_closedBall_eq_sphere (by omega) 0 hρ₀_pos]
    rw [← hsm_ball]
    exact TauCeti.PDE.surfaceMeasure_closedBall_toReal_pos hn 0 hρ₀_pos
  have hε₀_ne : ε k₀ ≠ 0 := by
    rcases hε_sign k₀ with h1 | hm1
    · simp [h1]
    · simp [hm1]
  rcases mul_eq_zero.mp hprod_zero with hμ0 | hprod2
  · linarith
  · rcases mul_eq_zero.mp hprod2 with hε0 | hH0
    · exact False.elim (hε₀_ne hε0)
    · exact hH0

end InnerCurvature

end arxiv_2610_27973

end Papers
