module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.HalfPlaneMollifierApprox
public import Papers.arxiv_2609_24614.DarbouxEnergy
public import PaperLib.MeasureTheory.Function.Lp.WeakStarExt

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Uniqueness for Vanishing Disk Averages and $L^1(\mathbb{H})$ Span Density

Combines the two-scale Schwartz regularization from `HalfPlaneMollifier` /
`HalfPlaneMollifierApprox` with the weighted $L^2$ Darboux-energy uniqueness theorem from
`DarbouxEnergy` and the Hahn--Banach theorem to complete Lemma 3.5
(`\label{lem:halfplane-unique}`) of Guangfu Cao, Li He, and Shuqing Zhang,
*Compactness of Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`):

1. **Uniqueness (`ae_eq_zero_of_upperHalfPlaneDisk_integral_eq_zero`,
   `\label{eq:halfplane-zero}`)**:
   if $F \in L^\infty(\mathbb{H})$ has zero integral over every Euclidean disk
   $B((x, t), qt) \subset \mathbb{H}$ for a fixed $q \in (0, 1)$, then $F = 0$ in
   $L^\infty(\mathbb{H})$.
2. **$L^1(\mathbb{H})$ span density (`dense_span_indicatorConstLp_upperHalfPlaneDisk`,
   `\label{eq:halfplane-dense}`)**: for any fixed $q \in (0, 1)$, the $\mathbb{C}$-linear span of
   the disk indicators $\{\mathbf{1}_{B((x, t), qt)} : x \in \mathbb{R},\ t > 0\}$ is dense in
   $L^1(\mathbb{H})$.

## Source correspondence

* `arXiv:2609.24614`:
  - Section 3.2 (`\label{lem:halfplane-unique}`, `\label{eq:halfplane-zero}`,
    `\label{eq:halfplane-dense}`):
    `upperHalfPlaneMeasure_disk_lt_top`, `halfPlaneMollify_eq_zero_on_upperHalfPlane`,
    `ae_eq_zero_of_upperHalfPlaneDisk_integral_eq_zero`,
    `dense_span_indicatorConstLp_upperHalfPlaneDisk`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real FourierTransform SchwartzMap

namespace Papers.arxiv_2609_24614

section HalfPlaneUniqueness

private lemma upperHalfPlaneMeasure_restrict_eq' {S : Set (ℝ × ℝ)}
    (hS_meas : MeasurableSet S) (hS : S ⊆ upperHalfPlaneSet) :
    upperHalfPlaneMeasure.restrict S = volume.restrict S := by
  rw [upperHalfPlaneMeasure_def, Measure.restrict_restrict hS_meas, inter_eq_left.mpr hS]

private lemma upperHalfPlaneDisk_subset_box' (x t r : ℝ) (hr : 0 ≤ r) :
    upperHalfPlaneDisk x t r ⊆ Icc (x - r) (x + r) ×ˢ Icc (t - r) (t + r) := by
  intro p hp
  rw [mem_upperHalfPlaneDisk_iff] at hp
  have h1 : |p.1 - x| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]; nlinarith [sq_nonneg (p.2 - t)]
  have h2 : |p.2 - t| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]; nlinarith [sq_nonneg (p.1 - x)]
  rw [abs_le] at h1 h2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every Euclidean disk `upperHalfPlaneDisk x t r` with `0 ≤ r` has finite
`upperHalfPlaneMeasure`. -/
theorem upperHalfPlaneMeasure_disk_lt_top {x t r : ℝ} (hr : 0 ≤ r) :
    upperHalfPlaneMeasure (upperHalfPlaneDisk x t r) < ⊤ :=
  (measure_mono (upperHalfPlaneDisk_subset_box' x t r hr)).trans_lt <|
    (by rw [upperHalfPlaneMeasure_def]; exact Measure.restrict_apply_le _ _ :
      upperHalfPlaneMeasure (Icc (x - r) (x + r) ×ˢ Icc (t - r) (t + r)) ≤
        volume (Icc (x - r) (x + r) ×ˢ Icc (t - r) (t + r))).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- For `F ∈ L^∞(ℍ)` with vanishing disk averages on `B((x, t), q t)`, the two-scale
regularization `halfPlaneMollify F ε δ` vanishes identically on `upperHalfPlaneSet`. -/
theorem halfPlaneMollify_eq_zero_on_upperHalfPlane (F : Lp ℂ ∞ upperHalfPlaneMeasure) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hF : ∀ x : ℝ, ∀ t > 0,
      ∫ p in upperHalfPlaneDisk x t (q * t), (F : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure = 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ x : ℝ, ∀ t > 0, halfPlaneMollify F ε δ (x, t) = 0 := by
  obtain ⟨Λ, hΛ_pos, hband⟩ := halfPlaneMollify_bandlimit_reproducing F hε hδ
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := Λ + 1
      rOut := Λ + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let χ : ℝ → ℂ := fun ξ : ℝ ↦ ((b ξ : ℝ) : ℂ)
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hχ_supp : HasCompactSupport χ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ_one : ∀ ξ ∈ Icc (-Λ) Λ, χ ξ = 1 := fun ξ hξ ↦ by
    dsimp only [χ]
    have hmem : ξ ∈ closedBall (0 : ℝ) b.rIn := by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      exact ⟨by dsimp [b]; linarith [hξ.1], by dsimp [b]; linarith [hξ.2]⟩
    rw [b.one_of_mem_closedBall hmem, Complex.ofReal_one]
  let m : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap
    (f := fun ξ : ℝ ↦ -(((2 : ℂ) * Real.pi * Complex.ofRealCLM ξ) ^ 2) * χ ξ)
    hχ_supp.mul_left
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).pow 2).neg.mul hχ_cd)
  exact eq_zero_of_smooth_halfPlane_disk_avg_eq_zero
    (contDiffOn_halfPlaneMollify F hε hδ) hq0 hq1
    (fun x t ht ↦ setIntegral_halfPlaneMollify_disk_eq_zero F hq0 hq1 hF ε hδ x ht)
    (halfPlaneMollify_derivative_bounds F hε hδ)
    ⟨𝓕⁻ m, fun t ht x ↦ hband χ hχ_cd hχ_supp hχ_one t ht x⟩

private lemma ae_eq_zero_of_halfPlaneMollify_eq_zero_on_uhp (F : Lp ℂ ∞ upperHalfPlaneMeasure)
    (hG : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ∀ x : ℝ, ∀ t > 0, halfPlaneMollify F ε δ (x, t) = 0) :
    (F : ℝ × ℝ → ℂ) =ᵐ[upperHalfPlaneMeasure] 0 := by
  let K : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc (-(n + 1 : ℝ)) (n + 1) ×ˢ Icc ((n + 1 : ℝ)⁻¹) (n + 1)
  have hK_comp : ∀ n : ℕ, IsCompact (K n) := fun _ ↦ isCompact_Icc.prod isCompact_Icc
  have hK_sub : ∀ n : ℕ, K n ⊆ upperHalfPlaneSet := fun n p hp ↦ by
    rw [mem_upperHalfPlaneSet_iff]; exact lt_of_lt_of_le (inv_pos.mpr (by positivity)) hp.2.1
  have hunion : upperHalfPlaneSet = ⋃ n : ℕ, K n := by
    ext p; rw [mem_upperHalfPlaneSet_iff, mem_iUnion]
    refine ⟨fun hp2 ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (inv_pos.mpr (by positivity)) hn.2.1⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max |p.1| (max p.2 p.2⁻¹))
    have h1 : |p.1| ≤ (n : ℝ) + 1 := by linarith [le_max_left |p.1| (max p.2 p.2⁻¹)]
    have h2 : max p.2 p.2⁻¹ ≤ (n : ℝ) + 1 := by linarith [le_max_right |p.1| (max p.2 p.2⁻¹)]
    refine ⟨n, abs_le.mp h1, ?_, (le_max_left p.2 p.2⁻¹).trans h2⟩
    rw [inv_le_comm₀ (by positivity) hp2]; exact (le_max_right p.2 p.2⁻¹).trans h2
  have hae_n : ∀ n : ℕ, (F : ℝ × ℝ → ℂ) =ᵐ[volume.restrict (K n)] 0 := by
    intro n
    have hsm_F : IntegrableOn (fun p : ℝ × ℝ ↦ ‖(F : ℝ × ℝ → ℂ) p‖) (K n) := by
      refine (integrableOn_const (hs := (hK_comp n).measure_lt_top.ne) (C := ‖F‖)).mono'
        (Lp.stronglyMeasurable F).norm.aestronglyMeasurable.restrict ?_
      rw [← upperHalfPlaneMeasure_restrict_eq' (hK_comp n).measurableSet (hK_sub n)]
      exact ae_mono Measure.restrict_le_self
        ((Lp.ae_norm_le_norm_top F).mono fun _ hp ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
    let I2 (ε : ℝ) : ℝ :=
      ∫ p in K n, ‖horizMollify F ε p - (F : ℝ × ℝ → ℂ) p‖ ∂upperHalfPlaneMeasure
    have hle_ε : ∀ ε > 0, ∫ p in K n, ‖(F : ℝ × ℝ → ℂ) p‖ ≤ I2 ε := by
      intro ε hε
      let I1 (δ : ℝ) : ℝ :=
        ∫ p in K n, ‖halfPlaneMollify F ε δ p - horizMollify F ε p‖ ∂upperHalfPlaneMeasure
      have hle_δ : ∀ δ > 0, ∫ p in K n, ‖(F : ℝ × ℝ → ℂ) p‖ ≤ I1 δ + I2 ε := by
        intro δ hδ; dsimp only [I1, I2]
        rw [upperHalfPlaneMeasure_restrict_eq' (hK_comp n).measurableSet (hK_sub n)]
        have hG0 : ∀ p ∈ K n, halfPlaneMollify F ε δ p = 0 := fun p hp ↦
          hG hε hδ p.1 p.2 (mem_upperHalfPlaneSet_iff.mp (hK_sub n hp))
        have hsm_1 : IntegrableOn
            (fun p : ℝ × ℝ ↦ ‖halfPlaneMollify F ε δ p - horizMollify F ε p‖) (K n) := by
          have hcongr : EqOn (fun p : ℝ × ℝ ↦ ‖halfPlaneMollify F ε δ p - horizMollify F ε p‖)
              (fun p : ℝ × ℝ ↦ ‖horizMollify F ε p‖) (K n) := fun p hp ↦ by
            dsimp only; rw [hG0 p hp, zero_sub, norm_neg]
          rw [integrableOn_congr_fun hcongr (hK_comp n).measurableSet]
          refine (integrableOn_const (hs := (hK_comp n).measure_lt_top.ne)
            (C := ‖F‖ * ∫ b, ‖horizKernelRescaled ε b‖)).mono'
            (stronglyMeasurable_horizMollify F ε).norm.aestronglyMeasurable.restrict ?_
          rw [← upperHalfPlaneMeasure_restrict_eq' (hK_comp n).measurableSet (hK_sub n)]
          refine ae_mono Measure.restrict_le_self ?_
          exact (ae_norm_horizMollify_scale_le F ε 0).mono fun p hp ↦ by
            simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_of_nonneg (norm_nonneg _)]
              using hp
        have hsm_2 : IntegrableOn
            (fun p : ℝ × ℝ ↦ ‖horizMollify F ε p - (F : ℝ × ℝ → ℂ) p‖) (K n) := by
          refine (integrableOn_const (hs := (hK_comp n).measure_lt_top.ne)
            (C := (‖F‖ * ∫ b, ‖horizKernelRescaled ε b‖) + ‖F‖)).mono'
            ((stronglyMeasurable_horizMollify F ε).sub
              (Lp.stronglyMeasurable F)).norm.aestronglyMeasurable.restrict ?_
          rw [← upperHalfPlaneMeasure_restrict_eq' (hK_comp n).measurableSet (hK_sub n)]
          refine ae_mono Measure.restrict_le_self ?_
          filter_upwards [ae_norm_horizMollify_scale_le F ε 0, Lp.ae_norm_le_norm_top F]
            with p hp1 hp2
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          have hp1' : ‖horizMollify F ε p‖ ≤ ‖F‖ * ∫ b, ‖horizKernelRescaled ε b‖ := by
            simpa only [zero_mul, Real.exp_zero, one_mul] using hp1
          exact (norm_sub_le _ _).trans (add_le_add hp1' hp2)
        refine (setIntegral_mono_on hsm_F (hsm_1.add hsm_2) (hK_comp n).measurableSet
          fun p hp ↦ ?_).trans_eq (integral_add hsm_1 hsm_2)
        dsimp only [Pi.add_apply]; rw [hG0 p hp, zero_sub, norm_neg]
        simpa [sub_sub_cancel] using
          norm_sub_le (horizMollify F ε p) (horizMollify F ε p - (F : ℝ × ℝ → ℂ) p)
      have htend := (tendsto_setIntegral_norm_halfPlaneMollify_sub_horizMollify F hε
        (hK_comp n) (hK_sub n)).add_const (I2 ε)
      rw [zero_add] at htend; exact ge_of_tendsto (f := fun δ ↦ I1 δ + I2 ε) htend
        (eventually_nhdsWithin_of_forall hle_δ)
    have hint0 : ∫ p in K n, ‖(F : ℝ × ℝ → ℂ) p‖ = 0 := le_antisymm
      (ge_of_tendsto (f := I2) (tendsto_setIntegral_norm_horizMollify_sub F (hK_comp n) (hK_sub n))
        (eventually_nhdsWithin_of_forall hle_ε))
      (setIntegral_nonneg (hK_comp n).measurableSet fun _ _ ↦ norm_nonneg _)
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _) hsm_F]
      at hint0
    filter_upwards [hint0] with p hp; exact norm_eq_zero.mp hp
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | ¬ (F : ℝ × ℝ → ℂ) p = 0}
  change upperHalfPlaneMeasure E = 0
  rw [upperHalfPlaneMeasure_def, Measure.restrict_apply' measurableSet_upperHalfPlaneSet,
    show E ∩ upperHalfPlaneSet = ⋃ n : ℕ, (E ∩ K n) by rw [hunion, inter_iUnion],
    measure_iUnion_null_iff]
  intro n; have h := hae_n n
  change ∀ᵐ p : ℝ × ℝ ∂volume.restrict (K n), (F : ℝ × ℝ → ℂ) p = 0 at h
  rwa [ae_iff, Measure.restrict_apply' (hK_comp n).measurableSet] at h

/-- **Lemma 3.5 (`\label{lem:halfplane-unique}`, `\label{eq:halfplane-zero}`)**: if
$F \in L^\infty(\mathbb{H})$ satisfies $\int_{B((x, t), qt)} F(u, v)\,\mathrm{d}u\,\mathrm{d}v = 0$
for all $x \in \mathbb{R}$ and $t > 0$ for a fixed $q \in (0, 1)$, then $F = 0$ in
$L^\infty(\mathbb{H})$. -/
theorem ae_eq_zero_of_upperHalfPlaneDisk_integral_eq_zero
    {F : Lp ℂ ∞ upperHalfPlaneMeasure} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hF : ∀ x : ℝ, ∀ t > 0,
      ∫ p in upperHalfPlaneDisk x t (q * t), (F : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure = 0) :
    F = 0 := by
  have hae := ae_eq_zero_of_halfPlaneMollify_eq_zero_on_uhp F
    (fun hε hδ x t ht ↦ halfPlaneMollify_eq_zero_on_upperHalfPlane F hq0 hq1 hF hε hδ x t ht)
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ ∞ upperHalfPlaneMeasure).symm)

/-- **Lemma 3.5 (`\label{eq:halfplane-dense}`)**: for any fixed $q \in (0, 1)$, the
$\mathbb{C}$-linear span of the Euclidean disk indicators
$\{\mathbf{1}_{B((x, t), qt)} : x \in \mathbb{R},\ t > 0\}$ is dense in $L^1(\mathbb{H})$. -/
theorem dense_span_indicatorConstLp_upperHalfPlaneDisk {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Dense (Submodule.span ℂ
      {g : Lp ℂ 1 upperHalfPlaneMeasure | ∃ (x t : ℝ) (ht : 0 < t),
        g = indicatorConstLp 1 (measurableSet_upperHalfPlaneDisk x t (q * t))
          (upperHalfPlaneMeasure_disk_lt_top (mul_nonneg hq0.le ht.le)).ne (1 : ℂ)} :
      Set (Lp ℂ 1 upperHalfPlaneMeasure)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  by_contra hne
  let M₀ : Submodule ℂ (Lp ℂ 1 upperHalfPlaneMeasure) := Submodule.span ℂ
    {u : Lp ℂ 1 upperHalfPlaneMeasure | ∃ (x' t' : ℝ) (ht' : 0 < t'),
      u = indicatorConstLp 1 (measurableSet_upperHalfPlaneDisk x' t' (q * t'))
        (upperHalfPlaneMeasure_disk_lt_top (mul_nonneg hq0.le ht'.le)).ne (1 : ℂ)}
  let M : Submodule ℂ (Lp ℂ 1 upperHalfPlaneMeasure) := M₀.topologicalClosure
  have : IsClosed (M : Set (Lp ℂ 1 upperHalfPlaneMeasure)) := M₀.isClosed_topologicalClosure
  obtain ⟨g₀, hg₀⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  have hq_ne : (Submodule.Quotient.mk g₀ : Lp ℂ 1 upperHalfPlaneMeasure ⧸ M) ≠ 0 := by
    intro h0; rw [Submodule.Quotient.mk_eq_zero] at h0; exact hg₀.2 h0
  obtain ⟨ψ, _, hψ_val⟩ := exists_dual_vector ℂ
    (Submodule.Quotient.mk g₀ : Lp ℂ 1 upperHalfPlaneMeasure ⧸ M) (norm_ne_zero_iff.mpr hq_ne)
  let mkQL : Lp ℂ 1 upperHalfPlaneMeasure →L[ℂ] (Lp ℂ 1 upperHalfPlaneMeasure ⧸ M) :=
    LinearMap.mkContinuous M.mkQ 1 fun x ↦ by
      rw [one_mul]; exact Submodule.Quotient.norm_mk_le M x
  let Λ : StrongDual ℂ (Lp ℂ 1 upperHalfPlaneMeasure) := ψ.comp mkQL
  have hΛ_ker : ∀ {u : Lp ℂ 1 upperHalfPlaneMeasure}, u ∈ M → Λ u = 0 := fun {u} hu ↦ by
    change ψ (M.mkQ u) = 0
    have hu0 : (Submodule.Quotient.mk u : Lp ℂ 1 upperHalfPlaneMeasure ⧸ M) = 0 := by
      rwa [Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mkQ_apply, hu0, map_zero]
  have hΛ_ne : Λ g₀ ≠ 0 := by
    change ψ (Submodule.Quotient.mk g₀) ≠ 0
    rw [hψ_val]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq_ne)
  let F : Lp ℂ ∞ upperHalfPlaneMeasure :=
    (MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ upperHalfPlaneMeasure).symm Λ
  have hF_zero : F = 0 := by
    refine ae_eq_zero_of_upperHalfPlaneDisk_integral_eq_zero hq0 hq1 fun x t ht ↦ ?_
    let g : Lp ℂ 1 upperHalfPlaneMeasure :=
      indicatorConstLp 1 (measurableSet_upperHalfPlaneDisk x t (q * t))
        (upperHalfPlaneMeasure_disk_lt_top (mul_nonneg hq0.le ht.le)).ne (1 : ℂ)
    have hg_mem : g ∈ M :=
      Submodule.le_topologicalClosure M₀ (Submodule.subset_span ⟨x, t, ht, rfl⟩)
    have hΛg : Λ g = 0 := hΛ_ker hg_mem
    have hpair : Λ g = ∫ p, (F : ℝ × ℝ → ℂ) p * (g : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure := by
      have hsymm :=
        (MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ upperHalfPlaneMeasure).apply_symm_apply Λ
      rw [← hsymm, MeasureTheory.Lp.dualOneEquivSigmaFinite_apply]
    rw [hpair] at hΛg
    have hint_eq : ∫ p, (F : ℝ × ℝ → ℂ) p * (g : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure =
        ∫ p in upperHalfPlaneDisk x t (q * t), (F : ℝ × ℝ → ℂ) p ∂upperHalfPlaneMeasure := by
      rw [← integral_indicator (measurableSet_upperHalfPlaneDisk x t (q * t))]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 1)
        (hs := measurableSet_upperHalfPlaneDisk x t (q * t))
        (hμs := (upperHalfPlaneMeasure_disk_lt_top (mul_nonneg hq0.le ht.le)).ne)
        (c := (1 : ℂ))] with p hp
      dsimp only [g]; rw [hp]
      by_cases hpD : p ∈ upperHalfPlaneDisk x t (q * t) <;> simp [hpD]
    rwa [← hint_eq]
  have hΛ0 : Λ = 0 := by
    have h1 := congrArg (MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ upperHalfPlaneMeasure) hF_zero
    rw [LinearIsometryEquiv.apply_symm_apply, map_zero] at h1
    exact h1
  exact hΛ_ne (by simp [hΛ0])

end HalfPlaneUniqueness

end Papers.arxiv_2609_24614
