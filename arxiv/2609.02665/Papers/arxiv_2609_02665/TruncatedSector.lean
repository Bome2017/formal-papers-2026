module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis S. Grebenkov, "Survival in a
   partially reactive wedge", arXiv:2609.02665 (v1), https://arxiv.org/abs/2609.02665. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02665.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Truncated-Sector Robin Maximum Principle and Discrepancy Analysis

Classical PDE analysis for the auxiliary truncated circular-sector harmonic Robin boundary value
problem `IsTruncatedSectorRobinSolution` on `Ω_{α, R} = {(ρ, φ) : 0 < ρ < R, -α / 2 < φ < α / 2}`
from Section 2.5 of Denis S. Grebenkov, *Survival in a partially reactive wedge*.

## Main results

- `Papers.arxiv_2609_02665.truncatedSectorRobin_arc_nonneg`,
  `Papers.arxiv_2609_02665.truncatedSectorRobin_arc_pos`, and
  `Papers.arxiv_2609_02665.truncatedSectorRobin_arc_endpoints`:
  Sign and endpoint vanishing of the far-field Dirichlet boundary datum `R^ν cos(ν φ)` on the
  circular arc `ρ = R`.
- `Papers.arxiv_2609_02665.harmonicRobin_truncatedSector_le_max`:
  Classical Robin Maximum Principle for harmonic functions in `Ω_{α, R}` satisfying the
  parameter-free Robin boundary conditions `(± 1 / ρ) ∂_φ w + w = 0` on `φ = ±α / 2`.
- `Papers.arxiv_2609_02665.truncatedSectorRobin_bounds`:
  Two-sided Robin Maximum and Minimum Principle bounding `v(ρ, φ)` between `min 0 (v 0 0)` and
  `max (R ^ wedgeExponent α) (v 0 0)`.
- `Papers.arxiv_2609_02665.truncatedSectorRobin_discrepancy_bound`:
  Uniform finite-radius discrepancy estimate for `u(ρ, φ) / b_ν - v(ρ, φ)` controlled by the
  apex discrepancy `|1 / b_ν - v(0, 0)|` and the outer-arc discrepancy on `ρ = R`.

## Source correspondence

- `wedge_v6.tex`, Section 2.5 (lines 401–421).
-/

public section

namespace Papers.arxiv_2609_02665

open Real Set Filter
open scoped Topology

/-! ### Outer-arc boundary properties -/

/-- On the outer circular arc `ρ = R` (`-α / 2 ≤ φ ≤ α / 2`), the truncated-sector Dirichlet datum
`v(R, φ) = R^ν cos(ν φ)` is nonnegative. -/
theorem truncatedSectorRobin_arc_nonneg {α R : ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hR : 0 < R) (hv : IsTruncatedSectorRobinSolution α R v)
    {φ : ℝ} (hφ₁ : -α / 2 ≤ φ) (hφ₂ : φ ≤ α / 2) :
    0 ≤ v R φ := by
  rw [hv.2.2.2.2.2.2 φ hφ₁ hφ₂]
  have hrpow : 0 ≤ R ^ wedgeExponent α := (Real.rpow_pos_of_pos hR _).le
  have hcos : 0 ≤ Real.cos (wedgeExponent α * φ) := by
    apply Real.cos_nonneg_of_mem_Icc
    rw [wedgeExponent_def]
    constructor
    · have h1 : -(Real.pi / 2) = (Real.pi / α) * (-α / 2) := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hφ₁ (div_nonneg Real.pi_pos.le hα.le)
    · have h2 : Real.pi / 2 = (Real.pi / α) * (α / 2) := by field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left hφ₂ (div_nonneg Real.pi_pos.le hα.le)
  exact mul_nonneg hrpow hcos

/-- On the open outer circular arc `ρ = R` (`-α / 2 < φ < α / 2`), the truncated-sector Dirichlet
datum `v(R, φ) = R^ν cos(ν φ)` is strictly positive. -/
theorem truncatedSectorRobin_arc_pos {α R : ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hR : 0 < R) (hv : IsTruncatedSectorRobinSolution α R v)
    {φ : ℝ} (hφ₁ : -α / 2 < φ) (hφ₂ : φ < α / 2) :
    0 < v R φ := by
  rw [hv.2.2.2.2.2.2 φ hφ₁.le hφ₂.le]
  have hrpow : 0 < R ^ wedgeExponent α := Real.rpow_pos_of_pos hR _
  have hcos : 0 < Real.cos (wedgeExponent α * φ) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [wedgeExponent_def]
    constructor
    · have h1 : -(Real.pi / 2) = (Real.pi / α) * (-α / 2) := by field_simp
      rw [h1]
      exact mul_lt_mul_of_pos_left hφ₁ (div_pos Real.pi_pos hα)
    · have h2 : Real.pi / 2 = (Real.pi / α) * (α / 2) := by field_simp
      rw [h2]
      exact mul_lt_mul_of_pos_left hφ₂ (div_pos Real.pi_pos hα)
  exact mul_pos hrpow hcos

/-- At the corner endpoints `(R, ±α / 2)` of the outer circular arc, the Dirichlet datum
vanishes. -/
theorem truncatedSectorRobin_arc_endpoints {α R : ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hv : IsTruncatedSectorRobinSolution α R v) :
    v R (α / 2) = 0 ∧ v R (-α / 2) = 0 := by
  have hα0 : α ≠ 0 := hα.ne'
  constructor
  · rw [hv.2.2.2.2.2.2 (α / 2) (by linarith) le_rfl, wedgeExponent_def]
    have harg : Real.pi / α * (α / 2) = Real.pi / 2 := by field_simp [hα0]
    rw [harg, Real.cos_pi_div_two, mul_zero]
  · rw [hv.2.2.2.2.2.2 (-α / 2) le_rfl (by linarith), wedgeExponent_def]
    have harg : Real.pi / α * (-α / 2) = -(Real.pi / 2) := by field_simp [hα0]
    rw [harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

/-! ### Local extremum calculus helpers -/

private lemma deriv_nonneg_of_isMaxOn_Icc_right {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmax : IsMaxOn g (Icc a b) b) (hdiff : DifferentiableAt ℝ g b) :
    0 ≤ deriv g b := by
  have htend : Tendsto (slope g b) (𝓝[<] b) (𝓝 (deriv g b)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono b fun _ hx ↦ ne_of_lt hx)
  have hev : ∀ᶠ x in 𝓝[<] b, 0 ≤ slope g b x := by
    have hmem : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
    filter_upwards [hmem] with x hx
    rw [slope_def_field]
    have hnum : g x - g b ≤ 0 := sub_nonpos.mpr (hmax ⟨hx.1.le, hx.2.le⟩)
    have hden : x - b < 0 := sub_neg.mpr hx.2
    exact div_nonneg_of_nonpos hnum hden.le
  exact ge_of_tendsto htend hev

private lemma deriv_nonpos_of_isMaxOn_Icc_left {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmax : IsMaxOn g (Icc a b) a) (hdiff : DifferentiableAt ℝ g a) :
    deriv g a ≤ 0 := by
  have htend : Tendsto (slope g a) (𝓝[>] a) (𝓝 (deriv g a)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono a fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ x in 𝓝[>] a, slope g a x ≤ 0 := by
    have hmem : Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
    filter_upwards [hmem] with x hx
    rw [slope_def_field]
    have hnum : g x - g a ≤ 0 := sub_nonpos.mpr (hmax ⟨hx.1.le, hx.2.le⟩)
    have hden : 0 < x - a := sub_pos.mpr hx.1
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  exact le_of_tendsto htend hev

private lemma contDiffAt_two_differentiableAt_deriv {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by simp [one_add_one_eq_two])).differentiableAt_one

private lemma contDiffAt_two_eventually_differentiableAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)

private lemma deriv_deriv_nonpos_of_isLocalMax {h : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax h x₀) (hc2 : ContDiffAt ℝ 2 h x₀) :
    deriv (deriv h) x₀ ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv h x₀ = 0 := hmax.deriv_eq_zero
  have hd_diff : DifferentiableAt ℝ (deriv h) x₀ :=
    contDiffAt_two_differentiableAt_deriv hc2
  have hcont_ev : ∀ᶠ x in 𝓝 x₀, ContinuousAt h x :=
    (hc2.eventually (by simp)).mono fun _ hx ↦ hx.continuousAt
  have hslope : Tendsto (slope (deriv h) x₀) (𝓝[>] x₀) (𝓝 (deriv (deriv h) x₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_diff.hasDerivAt).mono_left
      (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx)
  have hpos_slope : ∀ᶠ x in 𝓝 x₀, x ∈ Ioi x₀ → 0 < slope (deriv h) x₀ x :=
    eventually_nhdsWithin_iff.mp (hslope.eventually (Ioi_mem_nhds hlt))
  have hcomb : ∀ᶠ x in 𝓝 x₀,
      h x ≤ h x₀ ∧ ContinuousAt h x ∧ (x ∈ Ioi x₀ → 0 < slope (deriv h) x₀ x) :=
    hmax.and (hcont_ev.and hpos_slope)
  rcases Metric.eventually_nhds_iff.mp hcomb with ⟨δ₀, hδ₀, hball⟩
  set δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hδ_lt : δ < δ₀ := half_lt_self hδ₀
  have hcont_Icc : ContinuousOn h (Icc x₀ (x₀ + δ)) := fun x hx ↦ by
    have hdist : dist x x₀ < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    exact (hball hdist).2.1.continuousWithinAt
  have hderiv_pos : ∀ x ∈ interior (Icc x₀ (x₀ + δ)), 0 < deriv h x := by
    intro x hx
    rw [interior_Icc] at hx
    have hdist : dist x x₀ < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2]
    have hsl : 0 < slope (deriv h) x₀ x := (hball hdist).2.2 hx.1
    rw [slope_def_field, hd0, sub_zero] at hsl
    have hden : 0 < x - x₀ := sub_pos.mpr hx.1
    exact (div_pos_iff_of_pos_right hden).mp hsl
  have hmono : StrictMonoOn h (Icc x₀ (x₀ + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc x₀ (x₀ + δ)) hcont_Icc hderiv_pos
  have hlt_val : h x₀ < h (x₀ + δ) :=
    hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hdist_end : dist (x₀ + δ) x₀ < δ₀ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact hδ_lt
  exact not_lt_of_ge (hball hdist_end).1 hlt_val

private lemma isOpen_truncatedSectorPolar (α R : ℝ) :
    IsOpen {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2} := by
  have heq : {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2} =
      Ioo 0 R ×ˢ Ioo (-α / 2) (α / 2) := by
    ext ⟨r, ψ⟩
    simp only [mem_ofPred_eq, inTruncatedSectorPolar_iff, mem_prod, mem_Ioo]
    tauto
  rw [heq]
  exact isOpen_Ioo.prod isOpen_Ioo

private lemma polarLaplacian_add_eps_sq {α R ρ₀ φ₀ ε : ℝ} {w : ℝ → ℝ → ℝ}
    (hw_c2 : ContDiffOn ℝ 2 (Function.uncurry w) {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2})
    (hp₀ : InTruncatedSectorPolar α R ρ₀ φ₀) :
    polarLaplacian (fun ρ φ ↦ w ρ φ + ε * ρ ^ 2) ρ₀ φ₀ = polarLaplacian w ρ₀ φ₀ + 4 * ε := by
  have hc2_p₀ : ContDiffAt ℝ 2 (Function.uncurry w) (ρ₀, φ₀) :=
    hw_c2.contDiffAt ((isOpen_truncatedSectorPolar α R).mem_nhds hp₀)
  have hc2_r : ContDiffAt ℝ 2 (fun r ↦ w r φ₀) ρ₀ :=
    hc2_p₀.comp ρ₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hdiff_ev : ∀ᶠ r in 𝓝 ρ₀, DifferentiableAt ℝ (fun s ↦ w s φ₀) r :=
    contDiffAt_two_eventually_differentiableAt hc2_r
  have hderiv_ev :
      (fun r ↦ deriv (fun s ↦ w s φ₀ + ε * s ^ 2) r) =ᶠ[𝓝 ρ₀]
        (fun r ↦ deriv (fun s ↦ w s φ₀) r + 2 * ε * r) := by
    filter_upwards [hdiff_ev] with r hr
    have hq : HasDerivAt (fun s : ℝ ↦ ε * s ^ 2) (2 * ε * r) r := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsq.const_mul ε
    exact (hr.hasDerivAt.add hq).deriv
  have hd1 : deriv (fun r ↦ w r φ₀ + ε * r ^ 2) ρ₀ =
      deriv (fun r ↦ w r φ₀) ρ₀ + 2 * ε * ρ₀ := hderiv_ev.self_of_nhds
  have hd2 : deriv (fun r ↦ deriv (fun s ↦ w s φ₀ + ε * s ^ 2) r) ρ₀ =
      deriv (fun r ↦ deriv (fun s ↦ w s φ₀) r) ρ₀ + 2 * ε := by
    rw [hderiv_ev.deriv_eq]
    have hdw_diff : DifferentiableAt ℝ (fun r ↦ deriv (fun s ↦ w s φ₀) r) ρ₀ :=
      contDiffAt_two_differentiableAt_deriv hc2_r
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * ε * r) (2 * ε) ρ₀ := by
      simpa using (hasDerivAt_id ρ₀).const_mul (2 * ε)
    exact (hdw_diff.hasDerivAt.add hlin).deriv
  have hdφ : deriv (fun ψ ↦ deriv (fun θ ↦ w ρ₀ θ + ε * ρ₀ ^ 2) ψ) φ₀ =
      deriv (fun ψ ↦ deriv (fun θ ↦ w ρ₀ θ) ψ) φ₀ := by
    have hfun : (fun ψ ↦ deriv (fun θ ↦ w ρ₀ θ + ε * ρ₀ ^ 2) ψ) =
        (fun ψ ↦ deriv (fun θ ↦ w ρ₀ θ) ψ) := by
      ext ψ
      exact deriv_add_const (ε * ρ₀ ^ 2)
    rw [hfun]
  have hρ₀ : ρ₀ ≠ 0 := hp₀.1.ne'
  rw [polarLaplacian_def, polarLaplacian_def, hd1, hd2, hdφ]
  field_simp [hρ₀]
  ring

/-! ### Robin Maximum Principle on the truncated sector -/

/-- Classical Robin Maximum Principle on the truncated sector `Ω_{α, R}`: a function `w` that is
`C²` and harmonic on `Ω_{α, R}`, continuous on the closed sector `[0, R] × [-α / 2, α / 2]`,
satisfies the homogeneous parameter-free Robin conditions `(± 1 / ρ) ∂_φ w + w = 0` on `φ = ±α / 2`
for `0 < ρ < R`, and is bounded above by `M ≥ 0` on the apex `ρ = 0` and outer arc `ρ = R`, is
bounded above by `M` throughout the closed sector. -/
theorem harmonicRobin_truncatedSector_le_max {α R M : ℝ} {w : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hR : 0 < R)
    (hw_c2 : ContDiffOn ℝ 2 (Function.uncurry w) {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2})
    (hw_cont : ContinuousOn (Function.uncurry w)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ R ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2})
    (hw_harm : ∀ ρ φ : ℝ, InTruncatedSectorPolar α R ρ φ → polarLaplacian w ρ φ = 0)
    (hw_robin : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      DifferentiableAt ℝ (fun ψ ↦ w ρ ψ) (α / 2) ∧
        DifferentiableAt ℝ (fun ψ ↦ w ρ ψ) (-α / 2) ∧
        innerRobinUpper w α ρ = 0 ∧ innerRobinLower w α ρ = 0)
    (hM : 0 ≤ M)
    (hw0 : ∀ φ : ℝ, -α / 2 ≤ φ → φ ≤ α / 2 → w 0 φ ≤ M)
    (hwR : ∀ φ : ℝ, -α / 2 ≤ φ → φ ≤ α / 2 → w R φ ≤ M)
    {ρ φ : ℝ} (hρ₁ : 0 ≤ ρ) (hρ₂ : ρ ≤ R) (hφ₁ : -α / 2 ≤ φ) (hφ₂ : φ ≤ α / 2) :
    w ρ φ ≤ M := by
  set K : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc (-α / 2) (α / 2)
  have hK_eq : K = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ R ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2} := by
    ext ⟨r, ψ⟩
    simp only [K, mem_prod, mem_Icc, mem_ofPred_eq]
    tauto
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, hR.le⟩, ⟨by linarith, by linarith⟩⟩
  have hΩ_open : IsOpen {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2} :=
    isOpen_truncatedSectorPolar α R
  have hstep : ∀ ε : ℝ, 0 < ε → w ρ φ ≤ M + ε * R ^ 2 := by
    intro ε hε
    let F : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2 + ε * p.1 ^ 2
    have hF_cont : ContinuousOn F K := by
      have h1 : ContinuousOn (Function.uncurry w) K := hK_eq ▸ hw_cont
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ ε * p.1 ^ 2) K :=
        continuousOn_const.mul (continuous_fst.continuousOn.pow 2)
      exact h1.add h2
    obtain ⟨⟨ρ₀, φ₀⟩, hp₀_mem, hp₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hF_cont
    have hρ₀_le : 0 ≤ ρ₀ ∧ ρ₀ ≤ R := hp₀_mem.1
    have hφ₀_le : -α / 2 ≤ φ₀ ∧ φ₀ ≤ α / 2 := hp₀_mem.2
    have hFp₀_le : F (ρ₀, φ₀) ≤ M + ε * R ^ 2 := by
      by_cases hρ₀_zero : ρ₀ = 0
      · subst hρ₀_zero
        have hw0' : w 0 φ₀ ≤ M := hw0 φ₀ hφ₀_le.1 hφ₀_le.2
        have hsq : 0 ≤ ε * R ^ 2 := mul_nonneg hε.le (sq_nonneg R)
        simp only [F, sq, mul_zero, add_zero]
        linarith
      · by_cases hρ₀_R : ρ₀ = R
        · have hwR' : w R φ₀ ≤ M := hwR φ₀ hφ₀_le.1 hφ₀_le.2
          simp only [F, hρ₀_R]
          linarith
        · have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_ne hρ₀_le.1 (Ne.symm hρ₀_zero)
          have hρ₀_lt : ρ₀ < R := lt_of_le_of_ne hρ₀_le.2 hρ₀_R
          have hsq_le : ε * ρ₀ ^ 2 ≤ ε * R ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hρ₀_le.2) hε.le
          have hrob := hw_robin ρ₀ hρ₀_pos hρ₀_lt
          by_cases hφ₀_top : φ₀ = α / 2
          · subst hφ₀_top
            have hmax_φ : IsMaxOn (fun ψ ↦ w ρ₀ ψ) (Icc (-α / 2) (α / 2)) (α / 2) := by
              intro ψ hψ
              have hle : F (ρ₀, ψ) ≤ F (ρ₀, α / 2) := hp₀_max ⟨hp₀_mem.1, hψ⟩
              simp only [F] at hle
              exact le_of_add_le_add_right hle
            have hd_nonneg : 0 ≤ deriv (fun ψ ↦ w ρ₀ ψ) (α / 2) :=
              deriv_nonneg_of_isMaxOn_Icc_right (by linarith) hmax_φ hrob.1
            have hrob_eq := hrob.2.2.1
            rw [innerRobinUpper_def] at hrob_eq
            have hterm : 0 ≤ (1 / ρ₀) * deriv (fun ψ ↦ w ρ₀ ψ) (α / 2) :=
              mul_nonneg (one_div_nonneg.mpr hρ₀_pos.le) hd_nonneg
            have hw_le : w ρ₀ (α / 2) ≤ 0 := by linarith
            simp only [F]
            linarith
          · by_cases hφ₀_bot : φ₀ = -α / 2
            · subst hφ₀_bot
              have hmax_φ : IsMaxOn (fun ψ ↦ w ρ₀ ψ) (Icc (-α / 2) (α / 2)) (-α / 2) := by
                intro ψ hψ
                have hle : F (ρ₀, ψ) ≤ F (ρ₀, -α / 2) := hp₀_max ⟨hp₀_mem.1, hψ⟩
                simp only [F] at hle
                exact le_of_add_le_add_right hle
              have hd_nonpos : deriv (fun ψ ↦ w ρ₀ ψ) (-α / 2) ≤ 0 :=
                deriv_nonpos_of_isMaxOn_Icc_left (by linarith) hmax_φ hrob.2.1
              have hrob_eq := hrob.2.2.2
              rw [innerRobinLower_def] at hrob_eq
              have hterm : 0 ≤ -(1 / ρ₀) * deriv (fun ψ ↦ w ρ₀ ψ) (-α / 2) := by
                have hpos : 0 ≤ (1 / ρ₀) * (-deriv (fun ψ ↦ w ρ₀ ψ) (-α / 2)) :=
                  mul_nonneg (one_div_nonneg.mpr hρ₀_pos.le) (neg_nonneg.mpr hd_nonpos)
                linarith
              have hw_le : w ρ₀ (-α / 2) ≤ 0 := by linarith
              simp only [F]
              linarith
            · exfalso
              have hφ₀_gt : -α / 2 < φ₀ := lt_of_le_of_ne hφ₀_le.1 (Ne.symm hφ₀_bot)
              have hφ₀_lt : φ₀ < α / 2 := lt_of_le_of_ne hφ₀_le.2 hφ₀_top
              have hp₀_int : InTruncatedSectorPolar α R ρ₀ φ₀ :=
                ⟨hρ₀_pos, hρ₀_lt, hφ₀_gt, hφ₀_lt⟩
              have hc2_p₀ : ContDiffAt ℝ 2 (Function.uncurry w) (ρ₀, φ₀) :=
                hw_c2.contDiffAt (hΩ_open.mem_nhds hp₀_int)
              have hc2_Fr : ContDiffAt ℝ 2 (fun r ↦ w r φ₀ + ε * r ^ 2) ρ₀ :=
                (hc2_p₀.comp ρ₀ (contDiffAt_id.prodMk contDiffAt_const)).add
                  (contDiffAt_const.mul (contDiffAt_id.pow 2))
              have hc2_Fφ : ContDiffAt ℝ 2 (fun ψ ↦ w ρ₀ ψ + ε * ρ₀ ^ 2) φ₀ :=
                (hc2_p₀.comp φ₀ (contDiffAt_const.prodMk contDiffAt_id)).add contDiffAt_const
              have hmax_Fr : IsLocalMax (fun r ↦ w r φ₀ + ε * r ^ 2) ρ₀ := by
                filter_upwards [Ioo_mem_nhds hρ₀_pos hρ₀_lt] with r hr
                have hle : F (r, φ₀) ≤ F (ρ₀, φ₀) := hp₀_max ⟨⟨hr.1.le, hr.2.le⟩, hp₀_mem.2⟩
                exact hle
              have hmax_Fφ : IsLocalMax (fun ψ ↦ w ρ₀ ψ + ε * ρ₀ ^ 2) φ₀ := by
                filter_upwards [Ioo_mem_nhds hφ₀_gt hφ₀_lt] with ψ hψ
                have hle : F (ρ₀, ψ) ≤ F (ρ₀, φ₀) := hp₀_max ⟨hp₀_mem.1, ⟨hψ.1.le, hψ.2.le⟩⟩
                exact hle
              have hd1_r : deriv (fun r ↦ w r φ₀ + ε * r ^ 2) ρ₀ = 0 := hmax_Fr.deriv_eq_zero
              have hd2_r : deriv (fun r ↦ deriv (fun s ↦ w s φ₀ + ε * s ^ 2) r) ρ₀ ≤ 0 :=
                deriv_deriv_nonpos_of_isLocalMax hmax_Fr hc2_Fr
              have hd2_φ : deriv (fun ψ ↦ deriv (fun θ ↦ w ρ₀ θ + ε * ρ₀ ^ 2) ψ) φ₀ ≤ 0 :=
                deriv_deriv_nonpos_of_isLocalMax hmax_Fφ hc2_Fφ
              have hlap_le : polarLaplacian (fun ρ φ ↦ w ρ φ + ε * ρ ^ 2) ρ₀ φ₀ ≤ 0 := by
                rw [polarLaplacian_def, hd1_r, mul_zero, add_zero]
                have hterm : (1 / ρ₀ ^ 2) *
                    deriv (fun ψ ↦ deriv (fun θ ↦ w ρ₀ θ + ε * ρ₀ ^ 2) ψ) φ₀ ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (sq_nonneg ρ₀)) hd2_φ
                linarith
              have hlap_eq : polarLaplacian (fun ρ φ ↦ w ρ φ + ε * ρ ^ 2) ρ₀ φ₀ = 4 * ε := by
                rw [polarLaplacian_add_eps_sq hw_c2 hp₀_int, hw_harm ρ₀ φ₀ hp₀_int, zero_add]
              linarith
    have hF_le : F (ρ, φ) ≤ F (ρ₀, φ₀) := hp₀_max ⟨⟨hρ₁, hρ₂⟩, ⟨hφ₁, hφ₂⟩⟩
    have hsq_nonneg : 0 ≤ ε * ρ ^ 2 := mul_nonneg hε.le (sq_nonneg ρ)
    simp only [F] at hF_le
    linarith
  by_contra hlt
  push Not at hlt
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  set ε : ℝ := (w ρ φ - M) / (2 * R ^ 2)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hbound := hstep ε hε
  have hmul : ε * R ^ 2 = (w ρ φ - M) / 2 := by
    simp only [ε]
    field_simp [hR2.ne']
  linarith

/-! ### Linearity helpers for harmonic-Robin combinations -/

private lemma deriv_linear_comb_and_second {f₁ f₂ : ℝ → ℝ} {x c₁ c₂ : ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ x) (hf₂ : ContDiffAt ℝ 2 f₂ x) :
    deriv (fun t ↦ c₁ * f₁ t + c₂ * f₂ t) x = c₁ * deriv f₁ x + c₂ * deriv f₂ x ∧
      deriv (fun t ↦ deriv (fun s ↦ c₁ * f₁ s + c₂ * f₂ s) t) x =
        c₁ * deriv (fun t ↦ deriv (fun s ↦ f₁ s) t) x +
          c₂ * deriv (fun t ↦ deriv (fun s ↦ f₂ s) t) x := by
  have hev :
      (fun t ↦ deriv (fun s ↦ c₁ * f₁ s + c₂ * f₂ s) t) =ᶠ[𝓝 x]
        (fun t ↦ c₁ * deriv f₁ t + c₂ * deriv f₂ t) := by
    filter_upwards [contDiffAt_two_eventually_differentiableAt hf₁,
      contDiffAt_two_eventually_differentiableAt hf₂] with t ht₁ ht₂
    exact ((ht₁.hasDerivAt.const_mul c₁).add (ht₂.hasDerivAt.const_mul c₂)).deriv
  refine ⟨hev.self_of_nhds, ?_⟩
  rw [hev.deriv_eq]
  exact (((contDiffAt_two_differentiableAt_deriv hf₁).hasDerivAt.const_mul c₁).add
    ((contDiffAt_two_differentiableAt_deriv hf₂).hasDerivAt.const_mul c₂)).deriv

private lemma polarLaplacian_linear_comb {α R ρ φ c₁ c₂ : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : ContDiffOn ℝ 2 (Function.uncurry w₁) {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2})
    (hw₂ : ContDiffOn ℝ 2 (Function.uncurry w₂) {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2})
    (hp : InTruncatedSectorPolar α R ρ φ) :
    polarLaplacian (fun r ψ ↦ c₁ * w₁ r ψ + c₂ * w₂ r ψ) ρ φ =
      c₁ * polarLaplacian w₁ ρ φ + c₂ * polarLaplacian w₂ ρ φ := by
  have hmem : {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2} ∈ 𝓝 (ρ, φ) :=
    (isOpen_truncatedSectorPolar α R).mem_nhds hp
  have hc2₁ : ContDiffAt ℝ 2 (Function.uncurry w₁) (ρ, φ) := hw₁.contDiffAt hmem
  have hc2₂ : ContDiffAt ℝ 2 (Function.uncurry w₂) (ρ, φ) := hw₂.contDiffAt hmem
  have hr₁ : ContDiffAt ℝ 2 (fun r ↦ w₁ r φ) ρ :=
    hc2₁.comp ρ (contDiffAt_id.prodMk contDiffAt_const)
  have hr₂ : ContDiffAt ℝ 2 (fun r ↦ w₂ r φ) ρ :=
    hc2₂.comp ρ (contDiffAt_id.prodMk contDiffAt_const)
  have hφ₁ : ContDiffAt ℝ 2 (fun ψ ↦ w₁ ρ ψ) φ :=
    hc2₁.comp φ (contDiffAt_const.prodMk contDiffAt_id)
  have hφ₂ : ContDiffAt ℝ 2 (fun ψ ↦ w₂ ρ ψ) φ :=
    hc2₂.comp φ (contDiffAt_const.prodMk contDiffAt_id)
  have hr := deriv_linear_comb_and_second (c₁ := c₁) (c₂ := c₂) hr₁ hr₂
  have hφ := deriv_linear_comb_and_second (c₁ := c₁) (c₂ := c₂) hφ₁ hφ₂
  rw [polarLaplacian_def, polarLaplacian_def, polarLaplacian_def, hr.1, hr.2, hφ.2]
  ring

private lemma innerRobinUpper_linear_comb {α ρ c₁ c₂ : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (hd₁ : DifferentiableAt ℝ (fun ψ ↦ w₁ ρ ψ) (α / 2))
    (hd₂ : DifferentiableAt ℝ (fun ψ ↦ w₂ ρ ψ) (α / 2)) :
    innerRobinUpper (fun r ψ ↦ c₁ * w₁ r ψ + c₂ * w₂ r ψ) α ρ =
      c₁ * innerRobinUpper w₁ α ρ + c₂ * innerRobinUpper w₂ α ρ := by
  have hd : deriv (fun ψ ↦ c₁ * w₁ ρ ψ + c₂ * w₂ ρ ψ) (α / 2) =
      c₁ * deriv (fun ψ ↦ w₁ ρ ψ) (α / 2) + c₂ * deriv (fun ψ ↦ w₂ ρ ψ) (α / 2) :=
    ((hd₁.hasDerivAt.const_mul c₁).add (hd₂.hasDerivAt.const_mul c₂)).deriv
  rw [innerRobinUpper_def, innerRobinUpper_def, innerRobinUpper_def, hd]
  ring

private lemma innerRobinLower_linear_comb {α ρ c₁ c₂ : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (hd₁ : DifferentiableAt ℝ (fun ψ ↦ w₁ ρ ψ) (-α / 2))
    (hd₂ : DifferentiableAt ℝ (fun ψ ↦ w₂ ρ ψ) (-α / 2)) :
    innerRobinLower (fun r ψ ↦ c₁ * w₁ r ψ + c₂ * w₂ r ψ) α ρ =
      c₁ * innerRobinLower w₁ α ρ + c₂ * innerRobinLower w₂ α ρ := by
  have hd : deriv (fun ψ ↦ c₁ * w₁ ρ ψ + c₂ * w₂ ρ ψ) (-α / 2) =
      c₁ * deriv (fun ψ ↦ w₁ ρ ψ) (-α / 2) + c₂ * deriv (fun ψ ↦ w₂ ρ ψ) (-α / 2) :=
    ((hd₁.hasDerivAt.const_mul c₁).add (hd₂.hasDerivAt.const_mul c₂)).deriv
  rw [innerRobinLower_def, innerRobinLower_def, innerRobinLower_def, hd]
  ring

/-! ### Robin Maximum & Minimum Principle and finite-radius discrepancy bound -/

/-- Two-sided Robin Maximum and Minimum Principle for the truncated-sector BVP:
every solution `v` of `IsTruncatedSectorRobinSolution α R v` satisfies
`min 0 (v 0 0) ≤ v ρ φ ≤ max (R ^ wedgeExponent α) (v 0 0)` on the closed sector
`[0, R] × [-α / 2, α / 2]`. -/
theorem truncatedSectorRobin_bounds {α R : ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hR : 0 < R) (hv : IsTruncatedSectorRobinSolution α R v)
    {ρ φ : ℝ} (hρ₁ : 0 ≤ ρ) (hρ₂ : ρ ≤ R) (hφ₁ : -α / 2 ≤ φ) (hφ₂ : φ ≤ α / 2) :
    min 0 (v 0 0) ≤ v ρ φ ∧ v ρ φ ≤ max (R ^ wedgeExponent α) (v 0 0) := by
  have hrpow_nonneg : 0 ≤ R ^ wedgeExponent α := (Real.rpow_pos_of_pos hR _).le
  constructor
  · let w : ℝ → ℝ → ℝ := fun r ψ ↦ (-1) * v r ψ + 0 * v r ψ
    have hw_eq : ∀ r ψ, w r ψ = -v r ψ := fun r ψ ↦ by simp [w]
    have hw_c2 : ContDiffOn ℝ 2 (Function.uncurry w)
        {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2} := by
      have hfun : Function.uncurry w = fun p ↦ -Function.uncurry v p := by
        ext ⟨r, ψ⟩
        exact hw_eq r ψ
      rw [hfun]
      exact hv.1.neg
    have hw_cont : ContinuousOn (Function.uncurry w)
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ R ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2} := by
      have hfun : Function.uncurry w = fun p ↦ -Function.uncurry v p := by
        ext ⟨r, ψ⟩
        exact hw_eq r ψ
      rw [hfun]
      exact hv.2.1.neg
    have hw_harm : ∀ r ψ, InTruncatedSectorPolar α R r ψ → polarLaplacian w r ψ = 0 := by
      intro r ψ hp
      rw [polarLaplacian_linear_comb hv.1 hv.1 hp, hv.2.2.1 r ψ hp]
      ring
    have hw_robin : ∀ r, 0 < r → r < R →
        DifferentiableAt ℝ (fun ψ ↦ w r ψ) (α / 2) ∧
          DifferentiableAt ℝ (fun ψ ↦ w r ψ) (-α / 2) ∧
          innerRobinUpper w α r = 0 ∧ innerRobinLower w α r = 0 := by
      intro r hr1 hr2
      have hrob := hv.2.2.2.1 r hr1 hr2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [w] using hrob.1.neg
      · simpa [w] using hrob.2.1.neg
      · rw [innerRobinUpper_linear_comb hrob.1 hrob.1, hrob.2.2.1]; ring
      · rw [innerRobinLower_linear_comb hrob.2.1 hrob.2.1, hrob.2.2.2]; ring
    have hw_le : w ρ φ ≤ max 0 (-v 0 0) :=
      harmonicRobin_truncatedSector_le_max hα hR hw_c2 hw_cont hw_harm hw_robin
        (le_max_left 0 _)
        (fun ψ hψ1 hψ2 ↦ by
          rw [hw_eq, hv.2.2.2.2.2.1 ψ hψ1 hψ2]
          exact le_max_right 0 _)
        (fun ψ hψ1 hψ2 ↦ by
          rw [hw_eq]
          have hnonneg := truncatedSectorRobin_arc_nonneg hα hR hv hψ1 hψ2
          exact le_trans (neg_nonpos.mpr hnonneg) (le_max_left 0 _))
        hρ₁ hρ₂ hφ₁ hφ₂
    rw [hw_eq] at hw_le
    rcases le_total 0 (v 0 0) with h0 | h0
    · rw [min_eq_left h0]
      rw [max_eq_left (by linarith)] at hw_le
      linarith
    · rw [min_eq_right h0]
      rw [max_eq_right (by linarith)] at hw_le
      linarith
  · exact harmonicRobin_truncatedSector_le_max hα hR hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
      (le_trans hrpow_nonneg (le_max_left _ _))
      (fun ψ hψ1 hψ2 ↦ by
        rw [hv.2.2.2.2.2.1 ψ hψ1 hψ2]
        exact le_max_right _ _)
      (fun ψ hψ1 hψ2 ↦ by
        rw [hv.2.2.2.2.2.2 ψ hψ1 hψ2]
        calc R ^ wedgeExponent α * Real.cos (wedgeExponent α * ψ)
            ≤ R ^ wedgeExponent α * 1 :=
              mul_le_mul_of_nonneg_left (Real.cos_le_one _) hrpow_nonneg
          _ = R ^ wedgeExponent α := mul_one _
          _ ≤ max (R ^ wedgeExponent α) (v 0 0) := le_max_left _ _)
      hρ₁ hρ₂ hφ₁ hφ₂

/-- Finite-radius discrepancy estimate comparing a rescaled inner harmonic Robin solution `u / b_ν`
against a truncated-sector solution `v` on `[0, R] × [-α / 2, α / 2]`: the uniform discrepancy
`|u(ρ, φ) / b_ν - v(ρ, φ)|` is controlled by `max |1 / b_ν - v(0, 0)| M_arc`, where `M_arc`
bounds the discrepancy on the outer circular arc `ρ = R`. -/
theorem truncatedSectorRobin_discrepancy_bound {α R b_ν M_arc : ℝ} {u v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hR : 0 < R) (hb : b_ν ≠ 0)
    (hu : IsInnerRobinSolution α u) (hv : IsTruncatedSectorRobinSolution α R v)
    (harc : ∀ φ : ℝ, -α / 2 ≤ φ → φ ≤ α / 2 →
      |u R φ / b_ν - R ^ wedgeExponent α * Real.cos (wedgeExponent α * φ)| ≤ M_arc)
    {ρ φ : ℝ} (hρ₁ : 0 ≤ ρ) (hρ₂ : ρ ≤ R) (hφ₁ : -α / 2 ≤ φ) (hφ₂ : φ ≤ α / 2) :
    |u ρ φ / b_ν - v ρ φ| ≤ max |1 / b_ν - v 0 0| M_arc := by
  set M : ℝ := max |1 / b_ν - v 0 0| M_arc
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hb_pos : 0 < |b_ν| := abs_pos.mpr hb
  have hu_c2 : ContDiffOn ℝ 2 (Function.uncurry u)
      {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2} :=
    hu.1.mono fun p hp ↦ ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
  have hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ R ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2} :=
    hu.2.1.mono fun p hp ↦ ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
  have hcomb_bound : ∀ c₁ c₂ : ℝ,
      (∀ ψ : ℝ, -α / 2 ≤ ψ → ψ ≤ α / 2 → c₁ * u 0 ψ + c₂ * v 0 ψ ≤ |b_ν| * M) →
      (∀ ψ : ℝ, -α / 2 ≤ ψ → ψ ≤ α / 2 → c₁ * u R ψ + c₂ * v R ψ ≤ |b_ν| * M) →
      c₁ * u ρ φ + c₂ * v ρ φ ≤ |b_ν| * M := by
    intro c₁ c₂ h0 hR_bd
    let w : ℝ → ℝ → ℝ := fun r ψ ↦ c₁ * u r ψ + c₂ * v r ψ
    have hw_c2 : ContDiffOn ℝ 2 (Function.uncurry w)
        {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2} :=
      (contDiffOn_const.mul hu_c2).add (contDiffOn_const.mul hv.1)
    have hw_cont : ContinuousOn (Function.uncurry w)
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ R ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2} :=
      (continuousOn_const.mul hu_cont).add (continuousOn_const.mul hv.2.1)
    have hw_harm : ∀ r ψ, InTruncatedSectorPolar α R r ψ → polarLaplacian w r ψ = 0 := by
      intro r ψ hp
      rw [polarLaplacian_linear_comb hu_c2 hv.1 hp,
        hu.2.2.1 r ψ ⟨hp.1, hp.2.2.1, hp.2.2.2⟩, hv.2.2.1 r ψ hp]
      ring
    have hw_robin : ∀ r, 0 < r → r < R →
        DifferentiableAt ℝ (fun ψ ↦ w r ψ) (α / 2) ∧
          DifferentiableAt ℝ (fun ψ ↦ w r ψ) (-α / 2) ∧
          innerRobinUpper w α r = 0 ∧ innerRobinLower w α r = 0 := by
      intro r hr1 hr2
      have hru := hu.2.2.2.1 r hr1
      have hrv := hv.2.2.2.1 r hr1 hr2
      refine ⟨(hru.1.const_mul c₁).add (hrv.1.const_mul c₂),
        (hru.2.1.const_mul c₁).add (hrv.2.1.const_mul c₂), ?_, ?_⟩
      · rw [innerRobinUpper_linear_comb hru.1 hrv.1, hru.2.2.1, hrv.2.2.1]; ring
      · rw [innerRobinLower_linear_comb hru.2.1 hrv.2.1, hru.2.2.2, hrv.2.2.2]; ring
    exact harmonicRobin_truncatedSector_le_max hα hR hw_c2 hw_cont hw_harm hw_robin
      (mul_nonneg hb_pos.le hM_nonneg) h0 hR_bd hρ₁ hρ₂ hφ₁ hφ₂
  have h0_abs : ∀ ψ : ℝ, -α / 2 ≤ ψ → ψ ≤ α / 2 → |u 0 ψ - b_ν * v 0 ψ| ≤ |b_ν| * M := by
    intro ψ hψ1 hψ2
    rw [hu.2.2.2.2.2.1 ψ hψ1 hψ2, hv.2.2.2.2.2.1 ψ hψ1 hψ2]
    have hfactor : (1 : ℝ) - b_ν * v 0 0 = b_ν * (1 / b_ν - v 0 0) := by
      rw [mul_sub, mul_one_div_cancel hb]
    rw [hfactor, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hb_pos.le
  have hR_abs : ∀ ψ : ℝ, -α / 2 ≤ ψ → ψ ≤ α / 2 → |u R ψ - b_ν * v R ψ| ≤ |b_ν| * M := by
    intro ψ hψ1 hψ2
    rw [hv.2.2.2.2.2.2 ψ hψ1 hψ2]
    have hfactor : u R ψ - b_ν * (R ^ wedgeExponent α * Real.cos (wedgeExponent α * ψ)) =
        b_ν * (u R ψ / b_ν - R ^ wedgeExponent α * Real.cos (wedgeExponent α * ψ)) := by
      rw [mul_sub, mul_div_cancel₀ _ hb]
    rw [hfactor, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (le_trans (harc ψ hψ1 hψ2) (le_max_right _ _)) hb_pos.le
  have hpos : u ρ φ - b_ν * v ρ φ ≤ |b_ν| * M := by
    have h := hcomb_bound 1 (-b_ν)
      (fun ψ hψ1 hψ2 ↦ by
        have habs := (abs_le.mp (h0_abs ψ hψ1 hψ2)).2
        linarith)
      (fun ψ hψ1 hψ2 ↦ by
        have habs := (abs_le.mp (hR_abs ψ hψ1 hψ2)).2
        linarith)
    linarith
  have hneg : -(u ρ φ - b_ν * v ρ φ) ≤ |b_ν| * M := by
    have h := hcomb_bound (-1) b_ν
      (fun ψ hψ1 hψ2 ↦ by
        have habs := (abs_le.mp (h0_abs ψ hψ1 hψ2)).1
        linarith)
      (fun ψ hψ1 hψ2 ↦ by
        have habs := (abs_le.mp (hR_abs ψ hψ1 hψ2)).1
        linarith)
    linarith
  have hscaled : |u ρ φ - b_ν * v ρ φ| ≤ |b_ν| * M := abs_le.mpr ⟨by linarith, hpos⟩
  have hfactor : u ρ φ - b_ν * v ρ φ = b_ν * (u ρ φ / b_ν - v ρ φ) := by
    rw [mul_sub, mul_div_cancel₀ _ hb]
  rw [hfactor, abs_mul] at hscaled
  exact le_of_mul_le_mul_left hscaled hb_pos

end Papers.arxiv_2609_02665
