module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Nie, "(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces",
arXiv:2610.12165, https://arxiv.org/abs/2610.12165. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.Convex.RockafellarConvergence
public import PaperLib.Analysis.PDE.AlexandrovDirichlet.ConvexData
public import PaperLib.Analysis.PDE.AlexandrovDirichlet.VagueContinuity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2610_12165.Defs
public import TauCeti.Analysis.Convex.MongeAmpere.Comparison
public import TauCeti.Analysis.Convex.MongeAmpere.Convergence

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Topology.Frontier

/-!
# Preliminaries on Monge–Ampère Measures, Boundary Slopes, and Subcritical Comparison

Formalization of Sections 2.1 and 2.2 of Xin Nie, *(In)finiteness of slopes for Monge-Ampère
equations at flat boundary pieces* (arXiv:2610.12165):

1. **Maximum-principle and distance helpers**: boundary sign propagation for convex functions
   (`nonpos_on_closure_of_convexOn_forall_frontier_nonpos`,
   `nonpos_of_convexOn_eqOn_zero_frontier`, `neg_of_convexOn_eqOn_zero_frontier_of_ne_zero`) and
   equality of distances to the complement and to the frontier on open sets
   (`infDist_compl_eq_infDist_frontier`).
2. **Standard Monge–Ampère toolkit (Lemmas 2.1–2.5)**: Aleksandrov maximum principle
   (`alexandrov_max_principle_explicit`, `alexandrov_max_principle`,
   `alexandrov_max_principle_real`), comparison principle (`mongeAmpere_comparison_principle`),
   Dirichlet existence for convex-extendable boundary data (`mongeAmpere_dirichlet_existence`),
   weak stability of Monge–Ampère measures (`mongeAmpere_measure_stability`), and Rockafellar
   compact uniform convergence (`convex_uniform_convergence`).
3. **Boundary slope equivalences (Proposition 2.6 and flat boundary pieces)**: the four-way TFAE
   characterization of finite slope at a boundary point (`hasFiniteSlope_tfae`), vanishing of
   boundary subgradients along a flat boundary piece on which `u = 0`
   (`inner_eq_zero_of_mem_relSubdiff_of_eqOn_zero`,
   `mem_relSubdiff_of_mem_relSubdiff_of_eqOn_zero`), and propagation of finite/infinite slope across
   a flat boundary piece (`hasFiniteSlopeOn_iff_exists_relInterior`,
   `not_hasFiniteSlopeOn_iff_forall_relInterior`).
4. **Subcritical comparison principle (Lemma 2.8)**: comparison for Alexandrov sub- and
   supersolutions of `det D²u = M (-u)^α` with `α < n` and `M > 0`
   (`subcritical_comparison_principle`).

## Main declarations

* `Papers.arxiv_2610_12165.infDist_compl_eq_infDist_frontier`,
  `Papers.arxiv_2610_12165.nonpos_on_closure_of_convexOn_forall_frontier_nonpos`,
  `Papers.arxiv_2610_12165.nonpos_of_convexOn_eqOn_zero_frontier`,
  `Papers.arxiv_2610_12165.neg_of_convexOn_eqOn_zero_frontier_of_ne_zero`.
* `Papers.arxiv_2610_12165.alexandrov_max_principle_explicit`,
  `Papers.arxiv_2610_12165.alexandrov_max_principle`,
  `Papers.arxiv_2610_12165.alexandrov_max_principle_real`.
* `Papers.arxiv_2610_12165.mongeAmpere_comparison_principle`,
  `Papers.arxiv_2610_12165.mongeAmpere_dirichlet_existence`,
  `Papers.arxiv_2610_12165.mongeAmpere_measure_stability`,
  `Papers.arxiv_2610_12165.convex_uniform_convergence`.
* `Papers.arxiv_2610_12165.hasFiniteSlope_tfae`,
  `Papers.arxiv_2610_12165.inner_eq_zero_of_mem_relSubdiff_of_eqOn_zero`,
  `Papers.arxiv_2610_12165.mem_relSubdiff_of_mem_relSubdiff_of_eqOn_zero`,
  `Papers.arxiv_2610_12165.hasFiniteSlopeOn_iff_exists_relInterior`,
  `Papers.arxiv_2610_12165.not_hasFiniteSlopeOn_iff_forall_relInterior`.
* `Papers.arxiv_2610_12165.subcritical_comparison_principle`.

## Source correspondence

* `Infiniteness_of_slopes.tex`, Section 2.1 (lines 507–586):
  `\label{lemma_AlexandrovMP}`, and flat-piece
  slope propagation (line 585).
* `Infiniteness_of_slopes.tex`, Section 2.2 (lines 597–685):
  `\label{lemma_Lecomparison}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12165

open MeasureTheory Measure Set Filter Metric Module Bornology TauCeti
open scoped Topology ENNReal InnerProductSpace Gradient CompactlySupported Pointwise

/-! ### 1. Distance to Frontier and Convex Maximum Principle Helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For an open set `Ω` with nonempty complement and a point `x ∈ Ω`, the distance from `x` to `Ωᶜ`
equals the distance from `x` to `frontier Ω`. -/
theorem infDist_compl_eq_infDist_frontier {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : Ωᶜ.Nonempty) {x : E} (hx : x ∈ Ω) :
    Metric.infDist x Ωᶜ = Metric.infDist x (frontier Ω) := by
  have hfr_sub : frontier Ω ⊆ Ωᶜ := by
    rw [hΩo.frontier_eq]; exact sdiff_subset_compl _ _
  have hfr_ne : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨x, hx⟩, fun h ↦ by simp [h] at hΩc⟩
  refine le_antisymm (Metric.infDist_le_infDist_of_subset hfr_sub hfr_ne) ?_
  rw [Metric.le_infDist hΩc]
  intro y hy
  obtain ⟨z, ⟨a, b, ha, hb, hab, hzeq⟩, hz_fr⟩ :=
    ((convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩).isPreconnected
      |>.inter_frontier_nonempty ⟨x, left_mem_segment ℝ x y, hx⟩
      ⟨y, right_mem_segment ℝ x y, hy⟩
  calc Metric.infDist x (frontier Ω)
      ≤ dist x z := Metric.infDist_le_dist_of_mem hz_fr
    _ = ‖b • (x - y)‖ := by
        rw [dist_eq_norm, ← hzeq, show a = 1 - b by linarith]; congr 1; module
    _ = b * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
    _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = dist x y := by rw [one_mul, dist_eq_norm]

/-- Along any nonzero direction `v`, a ray starting at an interior point `x ∈ Ω` of a bounded open
set meets `frontier Ω` at some positive parameter `s > 0`. -/
private lemma exists_pos_ray_mem_frontier {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω)
    {x v : E} (hx : x ∈ Ω) (hv : v ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ x + s • v ∈ frontier Ω := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall x |>.1 hΩb
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have ht : 0 < t := by positivity
  have hxt_not : x + t • v ∉ Ω := fun hmem ↦ by
    have hdist : dist (x + t • v) x ≤ R := by simpa [Metric.mem_closedBall] using hR hmem
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hdist
    have hmul : t * ‖v‖ = max R 0 + 1 := div_mul_cancel₀ _ hv_pos.ne'
    linarith [le_max_left R 0]
  obtain ⟨z, ⟨a, b, ha, hb, hab, hzeq⟩, hz_fr⟩ :=
    ((convex_segment x (x + t • v)).isConnected ⟨x, left_mem_segment ℝ x _⟩).isPreconnected
      |>.inter_frontier_nonempty ⟨x, left_mem_segment ℝ x _, hx⟩
      ⟨x + t • v, right_mem_segment ℝ x _, hxt_not⟩
  have hzeq' : z = x + (b * t) • v := by
    rw [← hzeq, show a = 1 - b by linarith]; module
  have hb_pos : 0 < b := hb.lt_of_ne' fun hb0 ↦ by
    rw [hb0, zero_mul, zero_smul, add_zero] at hzeq'
    exact (hΩo.frontier_eq ▸ hz_fr).2 (hzeq' ▸ hx)
  exact ⟨b * t, mul_pos hb_pos ht, hzeq' ▸ hz_fr⟩

/-- **Convex maximum principle (nonpositive boundary).** If `u` is convex on a bounded convex
domain `Ω` in a nontrivial real inner product space, continuous on `closure Ω`, and `u ≤ 0` on
`frontier Ω`, then `u ≤ 0` on `closure Ω`. -/
theorem nonpos_on_closure_of_convexOn_forall_frontier_nonpos [Nontrivial E]
    {Ω : Set E} (hΩ : IsBoundedConvexDomain Ω) {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, u x ≤ 0) :
    ∀ x ∈ closure Ω, u x ≤ 0 := by
  obtain ⟨hΩd, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, _, _⟩ := isConvexDomain_iff.1 hΩd
  have hu_cl : ConvexOn ℝ (closure Ω) u := hu.closure_of_continuousOn huc
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨s₁, hs₁, hz₁⟩ := exists_pos_ray_mem_frontier hΩo hΩb hxΩ hv
    obtain ⟨s₂, hs₂, hz₂⟩ := exists_pos_ray_mem_frontier hΩo hΩb hxΩ (neg_ne_zero.2 hv)
    have hsum : 0 < s₁ + s₂ := add_pos hs₁ hs₂
    have hcomb : (s₂ / (s₁ + s₂)) • (x + s₁ • v) + (s₁ / (s₁ + s₂)) • (x + s₂ • (-v)) = x := by
      have ha : s₂ / (s₁ + s₂) + s₁ / (s₁ + s₂) = 1 := by field_simp [hsum.ne']; ring
      have hb : (s₂ / (s₁ + s₂)) * s₁ - (s₁ / (s₁ + s₂)) * s₂ = 0 := by field_simp [hsum.ne']; ring
      calc (s₂ / (s₁ + s₂)) • (x + s₁ • v) + (s₁ / (s₁ + s₂)) • (x + s₂ • (-v))
          = (s₂ / (s₁ + s₂) + s₁ / (s₁ + s₂)) • x +
              ((s₂ / (s₁ + s₂)) * s₁ - (s₁ / (s₁ + s₂)) * s₂) • v := by
            simp only [smul_add, smul_neg, smul_smul, add_smul, sub_smul]; abel
        _ = x := by rw [ha, hb, one_smul, zero_smul, add_zero]
    have hcv := hu_cl.2 (frontier_subset_closure hz₁) (frontier_subset_closure hz₂)
      (div_nonneg hs₂.le hsum.le) (div_nonneg hs₁.le hsum.le) (by field_simp [hsum.ne']; ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
    have h1 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs₂.le hsum.le) (hfr _ hz₁)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs₁.le hsum.le) (hfr _ hz₂)
    linarith
  · exact hfr x (hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩)

/-- **Convex maximum principle (zero boundary).** A convex function on a bounded convex domain
`Ω` continuous on `closure Ω` and vanishing on `frontier Ω` is nonpositive on `Ω`. -/
theorem nonpos_of_convexOn_eqOn_zero_frontier [Nontrivial E]
    {Ω : Set E} (hΩ : IsBoundedConvexDomain Ω) {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    (hfr : EqOn u 0 (frontier Ω)) :
    ∀ x ∈ Ω, u x ≤ 0 := fun x hx ↦
  nonpos_on_closure_of_convexOn_forall_frontier_nonpos hΩ hu huc
    (fun _ hy ↦ (hfr hy).le) x (subset_closure hx)

/-- **Strict convex maximum principle (zero boundary).** If a convex function `u` on a bounded
convex domain `Ω` is continuous on `closure Ω`, vanishes on `frontier Ω`, and is not identically
zero on `Ω`, then `u < 0` everywhere on `Ω`. -/
theorem neg_of_convexOn_eqOn_zero_frontier_of_ne_zero [Nontrivial E]
    {Ω : Set E} (hΩ : IsBoundedConvexDomain Ω) {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    (hfr : EqOn u 0 (frontier Ω)) (hne : ∃ y ∈ Ω, u y ≠ 0) :
    ∀ x ∈ Ω, u x < 0 := by
  obtain ⟨hΩd, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, _, _⟩ := isConvexDomain_iff.1 hΩd
  obtain ⟨y, hyΩ, huy_ne⟩ := hne
  have huy_neg : u y < 0 :=
    (nonpos_of_convexOn_eqOn_zero_frontier hΩ hu huc hfr y hyΩ).lt_of_ne huy_ne
  have hu_cl : ConvexOn ℝ (closure Ω) u := hu.closure_of_continuousOn huc
  intro x hxΩ
  by_cases hxy : x = y
  · exact hxy ▸ huy_neg
  · obtain ⟨s, hs, hw_fr⟩ :=
      exists_pos_ray_mem_frontier hΩo hΩb hxΩ (sub_ne_zero.2 hxy)
    have hs1 : 0 < 1 + s := by linarith
    have hcomb : (s / (1 + s)) • y + (1 / (1 + s)) • (x + s • (x - y)) = x := by
      have ha : 1 / (1 + s) + (1 / (1 + s)) * s = 1 := by field_simp [hs1.ne']
      have hb : s / (1 + s) - (1 / (1 + s)) * s = 0 := by field_simp [hs1.ne']; ring
      calc (s / (1 + s)) • y + (1 / (1 + s)) • (x + s • (x - y))
          = (1 / (1 + s) + (1 / (1 + s)) * s) • x + (s / (1 + s) - (1 / (1 + s)) * s) • y := by
            simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]; abel
        _ = x := by rw [ha, hb, one_smul, zero_smul, add_zero]
    have hcv := hu_cl.2 (subset_closure hyΩ) (frontier_subset_closure hw_fr)
      (div_nonneg hs.le hs1.le) (div_nonneg zero_le_one hs1.le) (by field_simp [hs1.ne']; ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul, hfr hw_fr, Pi.zero_apply, mul_zero, add_zero] at hcv
    exact hcv.trans_lt (mul_neg_of_pos_of_neg (div_pos hs hs1) huy_neg)

end Helpers

/-! ### 2. Standard Monge–Ampère Toolkit (Section 2.1, Lemmas 2.1–2.5) -/

section StandardToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 2.1 (Alexandrov maximum principle, explicit constant form).** On a nontrivial
finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E`, every
convex function `u` on a bounded convex domain `Ω` continuous on `closure Ω` and vanishing on
`frontier Ω` satisfies
`|u x| ^ n ≤ (2 ^ (n + 1) / volume(B₁)) * diam(Ω) ^ (n - 1) * dist(x, ∂Ω) * MA_u(Ω)`
for all `x ∈ Ω`. -/
theorem alexandrov_max_principle_explicit [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsBoundedConvexDomain Ω)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    (hfr : EqOn u 0 (frontier Ω)) {x : E} (hx : x ∈ Ω) :
    ENNReal.ofReal (|u x| ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal
          ((2 ^ (Module.finrank ℝ E + 1) / (volume (Metric.ball (0 : E) 1)).toReal) *
            Metric.diam Ω ^ (Module.finrank ℝ E - 1) * Metric.infDist x (frontier Ω)) *
        TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) Ω := by
  obtain ⟨hΩd, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, _, _⟩ := isConvexDomain_iff.1 hΩd
  have hux_nonpos : u x ≤ 0 := nonpos_of_convexOn_eqOn_zero_frontier hΩ hu huc hfr x hx
  have hΩc_ne : Ωᶜ.Nonempty :=
    nonempty_compl.2 fun h ↦ NormedSpace.unbounded_univ ℝ E (h ▸ hΩb)
  have hdist_eq : Metric.infDist x Ωᶜ = Metric.infDist x (frontier Ω) :=
    infDist_compl_eq_infDist_frontier hΩo hΩc_ne hx
  have hAMP := TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure
    (volume : Measure E) hΩo hΩb hu huc (fun y hy ↦ (hfr hy).ge) hx
  rw [hdist_eq] at hAMP
  set n := Module.finrank ℝ E
  set B : ℝ≥0∞ := volume (Metric.ball (0 : E) 1)
  have hB0 : B ≠ 0 := (measure_ball_pos (volume : Measure E) (0 : E) one_pos).ne'
  have hBtop : B ≠ ⊤ := measure_ball_lt_top.ne
  have hB_pos : 0 < B.toReal := ENNReal.toReal_pos hB0 hBtop
  have hB_eq : ENNReal.ofReal B.toReal = B := ENNReal.ofReal_toReal hBtop
  have hLHS : ENNReal.ofReal (|u x| ^ n) = ENNReal.ofReal (-u x) ^ n := by
    rw [abs_of_nonpos hux_nonpos, ENNReal.ofReal_pow (neg_nonneg.2 hux_nonpos)]
  have hRHS_coeff :
      ENNReal.ofReal
          ((2 ^ (n + 1) / B.toReal) * Metric.diam Ω ^ (n - 1) * Metric.infDist x (frontier Ω)) =
        2 ^ (n + 1) * ENNReal.ofReal (Metric.diam Ω ^ (n - 1) * Metric.infDist x (frontier Ω)) *
          B⁻¹ := by
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hB_pos, hB_eq,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, div_eq_mul_inv]
    ring
  rw [hLHS, hRHS_coeff]
  calc ENNReal.ofReal (-u x) ^ n
      = ENNReal.ofReal (-u x) ^ n * B * B⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hB0 hBtop, mul_one]
    _ ≤ (2 ^ (n + 1) * ENNReal.ofReal (Metric.diam Ω ^ (n - 1) * Metric.infDist x (frontier Ω)) *
          TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) Ω) *
          B⁻¹ := mul_le_mul_left hAMP B⁻¹
    _ = 2 ^ (n + 1) * ENNReal.ofReal (Metric.diam Ω ^ (n - 1) * Metric.infDist x (frontier Ω)) *
          B⁻¹ *
          TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) Ω := by
          ring

/-- **Lemma 2.1 (`\label{lemma_AlexandrovMP}`, Alexandrov maximum principle).** There exists a
constant `C > 0` depending only on the space `E` such that for every bounded convex domain `Ω ⊆ E`,
every convex `u` continuous on `closure Ω` vanishing on `frontier Ω`, and every `x ∈ Ω`,
`|u x| ^ n ≤ C * diam(Ω) ^ (n - 1) * dist(x, ∂Ω) * MA_u(Ω)` in `ℝ≥0∞`. -/
theorem alexandrov_max_principle [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ),
      IsBoundedConvexDomain Ω → ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) →
      EqOn u 0 (frontier Ω) → ∀ x ∈ Ω,
      ENNReal.ofReal (|u x| ^ Module.finrank ℝ E) ≤
        ENNReal.ofReal
            (C * Metric.diam Ω ^ (Module.finrank ℝ E - 1) * Metric.infDist x (frontier Ω)) *
          TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) Ω := by
  have hB_pos : 0 < (volume (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos (volume : Measure E) (0 : E) one_pos).ne'
      measure_ball_lt_top.ne
  refine ⟨2 ^ (Module.finrank ℝ E + 1) / (volume (Metric.ball (0 : E) 1)).toReal, by positivity,
    fun Ω _ u hΩ hu huc hfr x hx ↦ alexandrov_max_principle_explicit hΩ hu huc hfr hx⟩

/-- **Lemma 2.1 (real-valued corollary).** When `MA_u(Ω) < ⊤`, the Alexandrov maximum principle
holds as a real-valued inequality with a constant `C > 0` depending only on `E`. -/
theorem alexandrov_max_principle_real [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ),
      IsBoundedConvexDomain Ω → ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) →
      EqOn u 0 (frontier Ω) →
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) Ω < ⊤ →
      ∀ x ∈ Ω,
      |u x| ^ Module.finrank ℝ E ≤
        C * Metric.diam Ω ^ (Module.finrank ℝ E - 1) * Metric.infDist x (frontier Ω) *
          (TauCeti.mongeAmpereMeasure volume
            (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) Ω).toReal := by
  obtain ⟨C, hC, hAMP⟩ := alexandrov_max_principle (E := E)
  refine ⟨C, hC, fun Ω _ u hΩ hu huc hfr hfin x hx ↦ ?_⟩
  have hle := hAMP Ω u hΩ hu huc hfr x hx
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hle
  rw [ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg _) _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le (pow_nonneg diam_nonneg _))
      infDist_nonneg)] at hreal
  exact hreal

/-- **Lemma 2.2 (`\label{lemma_comparison}`, comparison principle).** If `u, v` are convex on a
bounded convex domain `Ω`, continuous on `closure Ω`, satisfy `v ≤ u` on `frontier Ω` and
`MA_u ≤ MA_v`, then `v ≤ u` on `Ω`. -/
theorem mongeAmpere_comparison_principle [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsBoundedConvexDomain Ω)
    {u v : E → ℝ} (hu : ConvexOn ℝ Ω u) (hv : ConvexOn ℝ Ω v)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, v x ≤ u x)
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤)) :
    ∀ x ∈ Ω, v x ≤ u x :=
  fun _ hx ↦ TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (volume : Measure E)
    (isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 hΩ).1).1
    (isBoundedConvexDomain_iff.1 hΩ).2 hu hv huc hvc hMA hfr hx

/-- **Lemma 2.3 (`\label{lemma_existence}`, Dirichlet existence for convex-extendable data).**
Given a bounded convex domain `Ω`, a Borel measure `μ` with `μ Ω < ⊤`, and a boundary datum `φ`
agreeing on `frontier Ω` with a continuous convex function `w` on `closure Ω`, there exists a
continuous convex Aleksandrov Dirichlet solution `u` with `MA_u = μ.restrict Ω` and `u = φ` on
`frontier Ω`. -/
theorem mongeAmpere_dirichlet_existence [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsBoundedConvexDomain Ω)
    {μ : Measure E} (hμ : μ Ω < ⊤) {φ w : E → ℝ}
    (hwc : ConvexOn ℝ (closure Ω) w) (hwcont : ContinuousOn w (closure Ω))
    (hwfr : EqOn w φ (frontier Ω)) :
    ∃ u : E → ℝ, TauCeti.IsAlexandrovDirichletSolution Ω μ φ u := by
  obtain ⟨hΩd, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, hΩne⟩ := isConvexDomain_iff.1 hΩd
  exact AlexandrovDirichlet.exists_isAlexandrovDirichletSolution_of_convexOn
    hΩo hΩc hΩb hΩne hμ hwc hwcont hwfr

/-- **Lemma 2.4 (`\label{lemma_stability}`, weak stability of Monge–Ampère measures).** If a
sequence `u k` of convex functions on a convex domain `Ω` converges to `uInf` uniformly on compact
subsets of `Ω`, then `MA_{u k}` converges weakly to `MA_{uInf}` on `Ω` (in the vague test-function
sense, as well as the Portmanteau compact `limsup` and open `liminf` inequalities). -/
theorem mongeAmpere_measure_stability [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsConvexDomain Ω)
    {u : ℕ → E → ℝ} {uInf : E → ℝ}
    (hu : ∀ k, ConvexOn ℝ Ω (u k))
    (hlim : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn u uInf atTop K) :
    (∀ φ : C_c(E, ℝ), tsupport φ ⊆ Ω →
      Tendsto (fun k ↦ ∫ x, φ x ∂TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ Ω then (u k y : EReal) else ⊤))
        atTop
        (𝓝 (∫ x, φ x ∂TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ Ω then (uInf y : EReal) else ⊤)))) ∧
    (∀ K ⊆ Ω, IsCompact K →
      limsup (fun k ↦ TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ Ω then (u k y : EReal) else ⊤) K) atTop ≤
        TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ Ω then (uInf y : EReal) else ⊤) K) ∧
    (∀ U ⊆ Ω, IsOpen U →
      TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ Ω then (uInf y : EReal) else ⊤) U ≤
        liminf (fun k ↦ TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ Ω then (u k y : EReal) else ⊤) U) atTop) := by
  have hΩo : IsOpen Ω := (isConvexDomain_iff.1 hΩ).1
  have hloc : TendstoLocallyUniformlyOn u uInf atTop Ω :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩo).2 hlim
  exact ⟨fun φ hφ ↦
      TauCeti.tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn hΩo hu hloc φ hφ,
    fun K hKΩ hK ↦
      TauCeti.limsup_mongeAmpereMeasure_le (volume : Measure E) Measure.AbsolutelyContinuous.rfl
        hΩo (Eventually.of_forall hu) hloc hK hKΩ,
    fun U hUΩ hU ↦
      TauCeti.mongeAmpereMeasure_le_liminf (volume : Measure E) Measure.AbsolutelyContinuous.rfl
        hΩo (Eventually.of_forall hu) hloc hU hUΩ⟩

/-- **Lemma 2.5 (`\label{lemma_uniform}`, Rockafellar uniform convergence).** If a sequence `u k`
of convex functions on a convex domain `Ω` converges pointwise on `Ω` to `uInf`, then `uInf` is
convex and continuous on `Ω`, and `u k → uInf` uniformly on every compact subset of `Ω`. -/
theorem convex_uniform_convergence {Ω : Set E} (hΩ : IsConvexDomain Ω)
    {u : ℕ → E → ℝ} {uInf : E → ℝ}
    (hu : ∀ k, ConvexOn ℝ Ω (u k))
    (hpt : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (uInf x))) :
    ConvexOn ℝ Ω uInf ∧ ContinuousOn uInf Ω ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn u uInf atTop K := by
  have hΩo : IsOpen Ω := (isConvexDomain_iff.1 hΩ).1
  have huInf : ConvexOn ℝ Ω uInf := TauCeti.convexOn_of_tendsto (Eventually.of_forall hu) hpt
  exact ⟨huInf, huInf.continuousOn hΩo, fun K hKΩ hK ↦
    (Convex.convexOn_and_tendstoUniformlyOn_of_tendsto hΩo hK hKΩ
      (Eventually.of_forall hu) hpt).2.2⟩

end StandardToolkit

/-! ### 3. Characterization of Finite Slope and Flat Boundary Pieces (Section 2.1, Prop. 2.6) -/

section BoundarySlopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity of one-sided convex difference quotients along a ray from a boundary point. -/
private lemma diffQuot_mono {Ω : Set E} {u : E → ℝ} (hu_cl : ConvexOn ℝ (closure Ω) u)
    {x₀ x₁ : E} (hx₀ : x₀ ∈ closure Ω) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht_mem : x₀ + t • (x₁ - x₀) ∈ closure Ω) :
    (u (x₀ + s • (x₁ - x₀)) - u x₀) / s ≤ (u (x₀ + t • (x₁ - x₀)) - u x₀) / t := by
  have ht : 0 < t := hs.trans_le hst
  have hcomb : (1 - s / t) • x₀ + (s / t) • (x₀ + t • (x₁ - x₀)) = x₀ + s • (x₁ - x₀) := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ ht.ne', sub_smul, one_smul]
    abel
  have hcv := hu_cl.2 hx₀ ht_mem (sub_nonneg.2 ((div_le_one ht).2 hst))
    (div_nonneg hs.le ht.le) (by ring)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
  rw [div_le_div_iff₀ hs ht]
  have hmul : s * (u (x₀ + t • (x₁ - x₀)) - u x₀) =
      t * ((s / t) * (u (x₀ + t • (x₁ - x₀)) - u x₀)) := by
    field_simp [ht.ne']
  nlinarith

/-- At an interior point of differentiability of a convex function on an open set `Ω`, the gradient
is a relative subgradient on `Ω`. -/
private lemma inner_gradient_le_of_differentiableAt [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩo : IsOpen Ω) {u : E → ℝ} (hu : ConvexOn ℝ Ω u)
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x) :
    ∀ y ∈ Ω, u x + ⟪∇ u x, y - x⟫_ℝ ≤ u y := by
  classical
  have heq : (fun z ↦ ((if z ∈ Ω then (u z : EReal) else ⊤)).toReal) =ᶠ[𝓝 x] u :=
    eventually_of_mem (hΩo.mem_nhds hx) fun z hz ↦ by simp [hz]
  have hgrad : ∇ (fun z ↦ ((if z ∈ Ω then (u z : EReal) else ⊤)).toReal) x = ∇ u x :=
    heq.gradient_eq
  have hd' : DifferentiableAt ℝ (fun z ↦ ((if z ∈ Ω then (u z : EReal) else ⊤)).toReal) x :=
    hd.congr_of_eventuallyEq heq
  have hsub := TauCeti.gradient_toReal_mem_subdifferential
    (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot (by simp [hx]) hd'
  rw [hgrad, TauCeti.mem_subdifferential_ite_iff (innerₗ E) hx] at hsub
  intro y hy
  simpa only [innerₗ_apply_apply, real_inner_comm (y - x) (∇ u x)] using hsub y hy

/-- **Proposition 2.6 (`\label{prop_slopes}`, finite-slope equivalences).** For a convex function
`u` on a bounded convex domain `Ω` continuous on `closure Ω` and a boundary point `x₀ ∈ frontier Ω`,
the following four conditions are equivalent:
1. the one-sided directional derivative at `x₀` towards some interior point `x₁ ∈ Ω` is finite;
2. the one-sided directional derivative at `x₀` towards every interior point `x₁ ∈ Ω` is finite;
3. `u` has finite slope at `x₀` (i.e. `TauCeti.relSubdiff Ω u x₀` is nonempty);
4. there is a sequence `x k ∈ Ω` tending to `x₀` at which `u` is differentiable and `‖∇ u (x k)‖`
   does not tend to `+∞`. -/
theorem hasFiniteSlope_tfae [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsBoundedConvexDomain Ω) {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) :
    List.TFAE
      [ ∃ x₁ ∈ Ω, ∃ L : ℝ,
          Tendsto (fun t : ℝ ↦ (u (x₀ + t • (x₁ - x₀)) - u x₀) / t) (𝓝[>] 0) (𝓝 L),
        ∀ x₁ ∈ Ω, ∃ L : ℝ,
          Tendsto (fun t : ℝ ↦ (u (x₀ + t • (x₁ - x₀)) - u x₀) / t) (𝓝[>] 0) (𝓝 L),
        HasFiniteSlope Ω u x₀,
        ∃ x : ℕ → E, (∀ k, x k ∈ Ω) ∧ Tendsto x atTop (𝓝 x₀) ∧
          (∀ k, DifferentiableAt ℝ u (x k)) ∧
          ¬ Tendsto (fun k ↦ ‖∇ u (x k)‖) atTop atTop ] := by
  obtain ⟨hΩd, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, hΩne⟩ := isConvexDomain_iff.1 hΩd
  have hx₀_cl : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  have hu_cl : ConvexOn ℝ (closure Ω) u := hu.closure_of_continuousOn huc
  -- (3) → (2)
  have h32 : HasFiniteSlope Ω u x₀ →
      ∀ x₁ ∈ Ω, ∃ L : ℝ,
        Tendsto (fun t : ℝ ↦ (u (x₀ + t • (x₁ - x₀)) - u x₀) / t) (𝓝[>] 0) (𝓝 L) := by
    intro hfin x₁ hx₁
    obtain ⟨a, ha⟩ := (hasFiniteSlope_iff_forall_mem huc hx₀_cl).1 hfin
    let g : ℝ → ℝ := fun t ↦ (u (x₀ + t • (x₁ - x₀)) - u x₀) / t
    have hseg : ∀ t ∈ Ioc (0 : ℝ) 1, x₀ + t • (x₁ - x₀) ∈ Ω := fun t ht ↦ by
      have hcomb : (1 - t) • x₀ + t • x₁ = x₀ + t • (x₁ - x₀) := by module
      rw [← hcomb]
      exact hΩo.interior_eq ▸ hΩc.combo_closure_interior_mem_interior hx₀_cl
        (hΩo.interior_eq.symm ▸ hx₁) (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hbdd : BddBelow (g '' Ioc (0 : ℝ) 1) := ⟨⟪a, x₁ - x₀⟫_ℝ, by
      rintro _ ⟨t, ht, rfl⟩
      have h1 := ha _ (hseg t ht)
      rw [add_sub_cancel_left, real_inner_smul_right] at h1
      exact (le_div_iff₀ ht.1).2 (by linarith)⟩
    have hne : (g '' Ioc (0 : ℝ) 1).Nonempty := ⟨g 1, 1, right_mem_Ioc.2 zero_lt_one, rfl⟩
    refine ⟨sInf (g '' Ioc (0 : ℝ) 1), Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
    have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀.2⟩
    have hlo : sInf (g '' Ioc (0 : ℝ) 1) ≤ g t := csInf_le hbdd ⟨t, htIoc, rfl⟩
    have hhi : g t ≤ g t₀ :=
      diffQuot_mono hu_cl hx₀_cl ht.1 ht.2.le (subset_closure (hseg t₀ ht₀))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- (2) → (1)
  have h21 : (∀ x₁ ∈ Ω, ∃ L : ℝ,
        Tendsto (fun t : ℝ ↦ (u (x₀ + t • (x₁ - x₀)) - u x₀) / t) (𝓝[>] 0) (𝓝 L)) →
      ∃ x₁ ∈ Ω, ∃ L : ℝ,
        Tendsto (fun t : ℝ ↦ (u (x₀ + t • (x₁ - x₀)) - u x₀) / t) (𝓝[>] 0) (𝓝 L) := by
    intro h2; obtain ⟨x₁, hx₁⟩ := hΩne; exact ⟨x₁, hx₁, h2 x₁ hx₁⟩
  -- (1) → (3) via Hahn–Banach separation of open epigraph and ray
  have h13 : (∃ x₁ ∈ Ω, ∃ L : ℝ,
        Tendsto (fun t : ℝ ↦ (u (x₀ + t • (x₁ - x₀)) - u x₀) / t) (𝓝[>] 0) (𝓝 L)) →
      HasFiniteSlope Ω u x₀ := by
    rintro ⟨x₁, hx₁, L, hL⟩
    let A : Set (E × ℝ) := {p : E × ℝ | p.1 ∈ Ω ∧ u p.1 < p.2}
    let B : Set (E × ℝ) :=
      {p : E × ℝ | ∃ t : ℝ, 0 ≤ t ∧ p = (x₀ + t • (x₁ - x₀), u x₀ + t * L)}
    have hAopen : IsOpen A := by
      have hEq : A = (Prod.fst ⁻¹' Ω) ∩ (fun p : E × ℝ ↦ p.2 - u p.1) ⁻¹' Ioi 0 := by
        ext p; simp [A, sub_pos]
      rw [hEq]
      exact (continuousOn_snd.sub ((huc.mono subset_closure).comp continuousOn_fst
        fun _ hp ↦ hp)).isOpen_inter_preimage (hΩo.preimage continuous_fst) isOpen_Ioi
    have hAconv : Convex ℝ A := fun p hp q hq a b ha hb hab ↦ by
      refine ⟨hΩc hp.1 hq.1 ha hb hab, ?_⟩
      have hcv := hu.2 hp.1 hq.1 ha hb hab
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hcv ⊢
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith [hq.2]
      · nlinarith [hp.2, hq.2]
    have hBconv : Convex ℝ B := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
      refine ⟨a * t₁ + b * t₂, by positivity, ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst]
        calc a • (x₀ + t₁ • (x₁ - x₀)) + b • (x₀ + t₂ • (x₁ - x₀))
            = (a + b) • x₀ + (a * t₁ + b * t₂) • (x₁ - x₀) := by
              simp only [smul_add, smul_smul, add_smul]; abel
          _ = x₀ + (a * t₁ + b * t₂) • (x₁ - x₀) := by rw [hab, one_smul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination u x₀ * hab
    have hdisj : Disjoint A B := Set.disjoint_left.2 fun p hpA ⟨t, ht, hpeq⟩ ↦ by
      rw [hpeq] at hpA
      obtain ⟨htΩ, htlt⟩ := hpA
      have ht_pos : 0 < t := ht.lt_of_ne' fun ht0 ↦ by
        rw [ht0, zero_smul, add_zero] at htΩ
        exact (hΩo.frontier_eq ▸ hx₀).2 htΩ
      have hL_le : L ≤ (u (x₀ + t • (x₁ - x₀)) - u x₀) / t :=
        le_of_tendsto hL <| by
          filter_upwards [Ioo_mem_nhdsGT ht_pos] with r hr
          exact diffQuot_mono hu_cl hx₀_cl hr.1 hr.2.le (subset_closure htΩ)
      have hmul : L * t ≤ u (x₀ + t • (x₁ - x₀)) - u x₀ := (le_div_iff₀ ht_pos).1 hL_le
      linarith
    obtain ⟨f, c, hfA, hfB⟩ := geometric_hahn_banach_open hAconv hAopen hBconv hdisj
    let g : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
    let β : ℝ := f (0, 1)
    have hf_split (x : E) (s : ℝ) : f (x, s) = g x + β * s := by
      have hpair : (x, s) = (x, 0) + s • (0, (1 : ℝ)) := by ext <;> simp
      rw [hpair, map_add, map_smul, smul_eq_mul, mul_comm]; rfl
    have hβ_nonpos : β ≤ 0 := by
      by_contra! hβ_pos
      let s : ℝ := max (u x₁ + 1) ((c - g x₁ + 1) / β)
      have hsA : (x₁, s) ∈ A := ⟨hx₁, lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)⟩
      have h1 := hfA _ hsA
      rw [hf_split] at h1
      have h2 : c - g x₁ + 1 ≤ β * s := by
        calc c - g x₁ + 1 = β * ((c - g x₁ + 1) / β) := (mul_div_cancel₀ _ hβ_pos.ne').symm
          _ ≤ β * s := mul_le_mul_of_nonneg_left (le_max_right _ _) hβ_pos.le
      linarith
    have hβ_ne : β ≠ 0 := fun hβ0 ↦ by
      have h1 : f (x₁, u x₁ + 1) < c := hfA _ ⟨hx₁, lt_add_one _⟩
      have h2 : c ≤ f (x₁, u x₀ + L) := hfB _ ⟨1, zero_le_one, by simp⟩
      rw [hf_split, hβ0, zero_mul, add_zero] at h1 h2
      linarith
    have hβ_neg : β < 0 := hβ_nonpos.lt_of_ne hβ_ne
    have hnegβ_pos : 0 < -β := neg_pos.2 hβ_neg
    have hx₀B : c ≤ g x₀ + β * u x₀ := by
      simpa [hf_split] using hfB (x₀, u x₀) ⟨0, le_rfl, by simp⟩
    let a : E := (InnerProductSpace.toDual ℝ E).symm ((-β)⁻¹ • g)
    refine (hasFiniteSlope_iff_forall_mem huc hx₀_cl).2 ⟨a, fun x hx ↦ ?_⟩
    have hle_gx : g x + β * u x ≤ g x₀ + β * u x₀ := by
      by_contra! hgt
      let ε : ℝ := (g x + β * u x - (g x₀ + β * u x₀)) / (2 * (-β))
      have hε : 0 < ε := div_pos (sub_pos.2 hgt) (by positivity)
      have hlt := hfA (x, u x + ε) ⟨hx, lt_add_of_pos_right _ hε⟩
      rw [hf_split] at hlt
      have hcalc : β * ε = -(g x + β * u x - (g x₀ + β * u x₀)) / 2 := by
        dsimp only [ε]; field_simp [hnegβ_pos.ne']
      linarith
    have hinner : ⟪a, x - x₀⟫_ℝ = (-β)⁻¹ * (g x - g x₀) := by
      change ((InnerProductSpace.toDual ℝ E) a) (x - x₀) = _
      simp [a, map_sub, smul_eq_mul]; ring
    rw [hinner]
    have hmul : (-β) * (u x₀ + (-β)⁻¹ * (g x - g x₀)) ≤ (-β) * u x := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hnegβ_pos.ne', one_mul]
      linarith
    exact le_of_mul_le_mul_left hmul hnegβ_pos
  -- (3) → (4) via cone-inscribed balls, TauCeti subgradient bound, and Rademacher's theorem
  have h34 : HasFiniteSlope Ω u x₀ →
      ∃ x : ℕ → E, (∀ k, x k ∈ Ω) ∧ Tendsto x atTop (𝓝 x₀) ∧
        (∀ k, DifferentiableAt ℝ u (x k)) ∧
        ¬ Tendsto (fun k ↦ ‖∇ u (x k)‖) atTop atTop := by
    intro hfin
    obtain ⟨a, ha⟩ := (hasFiniteSlope_iff_forall_mem huc hx₀_cl).1 hfin
    obtain ⟨x₁, hx₁⟩ := hΩne
    obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.isOpen_iff.1 hΩo x₁ hx₁
    let r : ℝ := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have hball2r : ball x₁ (2 * r) ⊆ Ω := by
      rw [show 2 * r = r₀ by dsimp only [r]; ring]; exact hr₀_ball
    let v : E → ℝ := fun y ↦ u y - (u x₀ + ⟪a, y - x₀⟫_ℝ)
    have hv_cont : ContinuousOn v (closure Ω) :=
      huc.sub (continuousOn_const.add
        ((continuous_const.inner (continuous_id.sub continuous_const)).continuousOn))
    have hv_conv : ConvexOn ℝ Ω v :=
      hu.sub ((((innerSL ℝ a).toLinearMap.concaveOn hΩc).add_const (u x₀ - ⟪a, x₀⟫_ℝ)).congr
        fun y _ ↦ by
          simp only [Pi.add_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
            inner_sub_right]; ring)
    have hv_cl : ConvexOn ℝ (closure Ω) v := hv_conv.closure_of_continuousOn hv_cont
    have hv_nonneg : ∀ y ∈ Ω, 0 ≤ v y := fun y hy ↦ sub_nonneg.2 (ha y hy)
    have hv_x₀ : v x₀ = 0 := by simp [v]
    obtain ⟨M₀, hM₀⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hv_cont
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hv_le_M : ∀ y ∈ closure Ω, v y ≤ M := fun y hy ↦
      ((le_abs_self (v y)).trans (by simpa [Real.norm_eq_abs] using hM₀ y hy)).trans
        (le_max_left _ _)
    let p : ℝ → E := fun t ↦ x₀ + t • (x₁ - x₀)
    have hball_sub (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
        ball (p t) (2 * t * r) ⊆ Ω ∧ ∀ y ∈ ball (p t) (2 * t * r), |v y| ≤ t * M := by
      have hmem : ∀ y ∈ ball (p t) (2 * t * r),
          ∃ w ∈ ball x₁ (2 * r), y = (1 - t) • x₀ + t • w := fun y hy ↦ by
        refine ⟨x₁ + t⁻¹ • (y - p t), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
          rw [mem_ball, dist_eq_norm] at hy
          calc t⁻¹ * ‖y - p t‖ < t⁻¹ * (2 * t * r) :=
                mul_lt_mul_of_pos_left hy (inv_pos.2 ht0)
            _ = 2 * r := by field_simp [ht0.ne']
        · simp only [p, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
          module
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨w, hw, rfl⟩ := hmem y hy
        exact hΩo.interior_eq ▸ hΩc.combo_closure_interior_mem_interior hx₀_cl
          (hΩo.interior_eq.symm ▸ hball2r hw) (sub_nonneg.2 ht1) ht0 (by ring)
      · obtain ⟨w, hw, rfl⟩ := hmem y hy
        have hyΩ : (1 - t) • x₀ + t • w ∈ Ω :=
          hΩo.interior_eq ▸ hΩc.combo_closure_interior_mem_interior hx₀_cl
            (hΩo.interior_eq.symm ▸ hball2r hw) (sub_nonneg.2 ht1) ht0 (by ring)
        have hcv := hv_cl.2 hx₀_cl (subset_closure (hball2r hw))
          (sub_nonneg.2 ht1) ht0.le (by ring)
        simp only [smul_eq_mul, hv_x₀, mul_zero, zero_add] at hcv
        rw [abs_of_nonneg (hv_nonneg _ hyΩ)]
        exact hcv.trans (mul_le_mul_of_nonneg_left (hv_le_M w (subset_closure (hball2r hw))) ht0.le)
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    let tk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have htk_pos (k : ℕ) : 0 < tk k := inv_pos.2 (by positivity)
    have htk_le (k : ℕ) : tk k ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hex_k : ∀ k : ℕ, ∃ y ∈ ball (p (tk k)) (tk k * r), DifferentiableAt ℝ u y := fun k ↦ by
      have hpos_meas : (Measure.addHaar : Measure E) (ball (p (tk k)) (tk k * r)) ≠ 0 :=
        (measure_ball_pos (Measure.addHaar : Measure E) _ (mul_pos (htk_pos k) hr)).ne'
      obtain ⟨y, hyB, hdy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos_meas
        (ae_restrict_of_ae (hu.ae_differentiableAt_of_mem (μ := Measure.addHaar)))
      have hyΩ : y ∈ Ω := (hball_sub (tk k) (htk_pos k) (htk_le k)).1
        (ball_subset_ball (by linarith [mul_pos (htk_pos k) hr]) hyB)
      exact ⟨y, hyB, hdy hyΩ⟩
    choose x hxB hxdiff using hex_k
    have hxΩ (k : ℕ) : x k ∈ Ω :=
      (hball_sub (tk k) (htk_pos k) (htk_le k)).1
        (ball_subset_ball (by linarith [mul_pos (htk_pos k) hr]) (hxB k))
    have hxtend : Tendsto x atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htk0 : Tendsto (fun k ↦ tk k * (r + ‖x₁ - x₀‖)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (r + ‖x₁ - x₀‖)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (htk0.eventually (gt_mem_nhds hε))
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 : dist (x k) (p (tk k)) < tk k * r := mem_ball.1 (hxB k)
      have h2 : dist (p (tk k)) x₀ = tk k * ‖x₁ - x₀‖ := by
        rw [dist_eq_norm, show p (tk k) - x₀ = tk k • (x₁ - x₀) by simp [p],
          norm_smul, Real.norm_of_nonneg (htk_pos k).le]
      calc dist (x k) x₀ ≤ dist (x k) (p (tk k)) + dist (p (tk k)) x₀ := dist_triangle _ _ _
        _ < tk k * r + tk k * ‖x₁ - x₀‖ := by linarith
        _ = tk k * (r + ‖x₁ - x₀‖) := by ring
        _ < ε := hN k hk
    have hgrad_bdd : ∀ k, ‖∇ u (x k)‖ ≤ 4 * M / r + ‖a‖ := fun k ↦ by
      have hlin_fderiv : HasFDerivAt (fun y : E ↦ u x₀ + ⟪a, y - x₀⟫_ℝ)
          (InnerProductSpace.toDual ℝ E a) (x k) := by
        have h1 : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) (x k) :=
          (hasFDerivAt_id (x k)).sub_const x₀
        have h2 : HasFDerivAt (fun y : E ↦ ⟪a, y - x₀⟫_ℝ)
            (InnerProductSpace.toDual ℝ E a) (x k) := by
          have hcomp := (InnerProductSpace.toDual ℝ E a).hasFDerivAt.comp (x k) h1
          simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
            ContinuousLinearMap.comp_id] using hcomp
        exact h2.const_add (u x₀)
      have hv_grad : HasGradientAt v (∇ u (x k) - a) (x k) := by
        rw [hasGradientAt_iff_hasFDerivAt, map_sub]
        exact (hxdiff k).hasGradientAt.hasFDerivAt.sub hlin_fderiv
      have hsub_v := inner_gradient_le_of_differentiableAt hΩo hv_conv (hxΩ k)
        hv_grad.differentiableAt
      rw [hv_grad.gradient] at hsub_v
      have hcb_sub : closedBall (x k) (tk k * r / 2) ⊆ ball (p (tk k)) (2 * tk k * r) := by
        intro z hz
        rw [mem_closedBall] at hz
        have hxpk : dist (x k) (p (tk k)) < tk k * r := mem_ball.1 (hxB k)
        rw [mem_ball]
        calc dist z (p (tk k)) ≤ dist z (x k) + dist (x k) (p (tk k)) := dist_triangle _ _ _
          _ < tk k * r / 2 + tk k * r := by linarith
          _ < 2 * tk k * r := by linarith [mul_pos (htk_pos k) hr]
      have hmul_le := TauCeti.mul_norm_le_of_forall_add_inner_le
        (δ := tk k * r / 2) (M := tk k * M) (by positivity)
        (hcb_sub.trans (hball_sub (tk k) (htk_pos k) (htk_le k)).1)
        (fun z hz ↦ (hball_sub (tk k) (htk_pos k) (htk_le k)).2 z (hcb_sub hz))
        (fun z hz ↦ by simpa only [real_inner_comm (z - x k)] using hsub_v z hz)
      have hnorm_v : ‖∇ u (x k) - a‖ ≤ 4 * M / r := by
        rw [le_div_iff₀ hr]
        have hpos_t : 0 < tk k := htk_pos k
        nlinarith
      calc ‖∇ u (x k)‖ = ‖(∇ u (x k) - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖∇ u (x k) - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ 4 * M / r + ‖a‖ := add_le_add_left hnorm_v _
    refine ⟨x, hxΩ, hxtend, hxdiff, fun htop ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually_ge_atTop (4 * M / r + ‖a‖ + 1))
    linarith [hN N le_rfl, hgrad_bdd N]
  -- (4) → (3) via Bolzano–Weierstrass on bounded subsequence of gradients
  have h43 : (∃ x : ℕ → E, (∀ k, x k ∈ Ω) ∧ Tendsto x atTop (𝓝 x₀) ∧
        (∀ k, DifferentiableAt ℝ u (x k)) ∧
        ¬ Tendsto (fun k ↦ ‖∇ u (x k)‖) atTop atTop) →
      HasFiniteSlope Ω u x₀ := by
    rintro ⟨x, hxΩ, hxtend, hxdiff, hnot_top⟩
    rw [Filter.tendsto_atTop] at hnot_top
    push Not at hnot_top
    obtain ⟨B, hB⟩ := hnot_top
    have hfreq : ∃ᶠ k in atTop, ∇ u (x k) ∈ closedBall (0 : E) B :=
      hB.mono fun _ hlt ↦ mem_closedBall_zero_iff.2 hlt.le
    obtain ⟨a, _, φ, hφ_mono, hφ_grad⟩ := (isCompact_closedBall (0 : E) B).tendsto_subseq' hfreq
    have hφ_x : Tendsto (x ∘ φ) atTop (𝓝 x₀) := hxtend.comp hφ_mono.tendsto_atTop
    have hφ_u : Tendsto (fun m ↦ u (x (φ m))) atTop (𝓝 (u x₀)) :=
      (huc x₀ hx₀_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_x
          (Eventually.of_forall fun m ↦ subset_closure (hxΩ (φ m))))
    refine (hasFiniteSlope_iff_forall_mem huc hx₀_cl).2 ⟨a, fun y hy ↦ ?_⟩
    have hlim : Tendsto (fun m ↦ u (x (φ m)) + ⟪∇ u (x (φ m)), y - x (φ m)⟫_ℝ)
        atTop (𝓝 (u x₀ + ⟪a, y - x₀⟫_ℝ)) :=
      hφ_u.add (hφ_grad.inner (tendsto_const_nhds.sub hφ_x))
    exact le_of_tendsto hlim (Eventually.of_forall fun m ↦
      inner_gradient_le_of_differentiableAt hΩo hu (hxΩ (φ m)) (hxdiff (φ m)) y hy)
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_have 1 → 3 := h13
  tfae_have 3 → 4 := h34
  tfae_have 4 → 3 := h43
  tfae_finish

/-- If `u` is continuous on `closure Ω` and vanishes on a flat boundary piece `F = frontier Ω ∩ L`,
then every relative subgradient `a ∈ TauCeti.relSubdiff Ω u x₀` at a relative interior point
`x₀ ∈ relInterior F L` is orthogonal to `L.direction`. -/
theorem inner_eq_zero_of_mem_relSubdiff_of_eqOn_zero
    {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hF : IsFlatBoundaryPiece Ω F L d) {u : E → ℝ}
    (huc : ContinuousOn u (closure Ω)) (huF : EqOn u 0 F)
    {x₀ a : E} (hx₀ : x₀ ∈ relInterior F L) (ha : a ∈ TauCeti.relSubdiff Ω u x₀) :
    ∀ v ∈ L.direction, ⟪a, v⟫_ℝ = 0 := by
  obtain ⟨_, _, hFeq, _⟩ := isFlatBoundaryPiece_iff.1 hF
  obtain ⟨hx₀F, hx₀L, r, hr, hball⟩ := mem_relInterior_iff.1 hx₀
  have hx₀_cl : x₀ ∈ closure Ω := frontier_subset_closure (hFeq ▸ hx₀F).1
  have hsub := (TauCeti.mem_relSubdiff_iff_forall_mem_closure huc hx₀_cl).1 ha
  intro v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  let t : ℝ := r / (2 * ‖v‖)
  have ht : 0 < t := by positivity
  have hstep (s : ℝ) (hs : |s| = t) : x₀ + s • v ∈ F := by
    refine hball ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs]
      have : t * ‖v‖ = r / 2 := by dsimp only [t]; field_simp
      linarith
    · have hsv : s • v ∈ L.direction := L.direction.smul_mem s hv
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hsv hx₀L
  have hposF : x₀ + t • v ∈ F := hstep t (abs_of_pos ht)
  have hnegF : x₀ + (-t) • v ∈ F := hstep (-t) (by rw [abs_neg, abs_of_pos ht])
  have h1 := hsub (x₀ + t • v) (frontier_subset_closure (hFeq ▸ hposF).1)
  have h2 := hsub (x₀ + (-t) • v) (frontier_subset_closure (hFeq ▸ hnegF).1)
  simp only [huF hx₀F, huF hposF, Pi.zero_apply, add_sub_cancel_left,
    real_inner_smul_right] at h1
  simp only [huF hx₀F, huF hnegF, Pi.zero_apply, add_sub_cancel_left,
    real_inner_smul_right] at h2
  have hle : ⟪a, v⟫_ℝ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ht
  have hge : 0 ≤ ⟪a, v⟫_ℝ := by nlinarith
  exact le_antisymm hle hge

/-- Under the hypotheses of `inner_eq_zero_of_mem_relSubdiff_of_eqOn_zero`, any subgradient
`a ∈ TauCeti.relSubdiff Ω u x₀` at `x₀ ∈ relInterior F L` is a subgradient of `u` at every point
`x₁ ∈ F`. -/
theorem mem_relSubdiff_of_mem_relSubdiff_of_eqOn_zero
    {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hF : IsFlatBoundaryPiece Ω F L d) {u : E → ℝ}
    (huc : ContinuousOn u (closure Ω)) (huF : EqOn u 0 F)
    {x₀ a : E} (hx₀ : x₀ ∈ relInterior F L) (ha : a ∈ TauCeti.relSubdiff Ω u x₀) :
    ∀ x₁ ∈ F, a ∈ TauCeti.relSubdiff Ω u x₁ := by
  obtain ⟨_, _, hFeq, _⟩ := isFlatBoundaryPiece_iff.1 hF
  have hx₀F : x₀ ∈ F := relInterior_subset F L hx₀
  have hx₀L : x₀ ∈ L := (hFeq ▸ hx₀F).2
  have hx₀_cl : x₀ ∈ closure Ω := frontier_subset_closure (hFeq ▸ hx₀F).1
  have horth := inner_eq_zero_of_mem_relSubdiff_of_eqOn_zero hF huc huF hx₀ ha
  have hsub := (TauCeti.mem_relSubdiff_iff_forall_mem_of_continuousOn huc hx₀_cl).1 ha
  intro x₁ hx₁
  have hx₁L : x₁ ∈ L := (hFeq ▸ hx₁).2
  have hx₁_cl : x₁ ∈ closure Ω := frontier_subset_closure (hFeq ▸ hx₁).1
  refine (TauCeti.mem_relSubdiff_iff_forall_mem_of_continuousOn huc hx₁_cl).2 fun z hz ↦ ?_
  have hdir : x₁ - x₀ ∈ L.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx₁L hx₀L
  have hsplit : ⟪a, z - x₁⟫_ℝ = ⟪a, z - x₀⟫_ℝ - ⟪a, x₁ - x₀⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [huF hx₁, Pi.zero_apply, hsplit, horth (x₁ - x₀) hdir, sub_zero]
  have h0 := hsub z hz
  rwa [huF hx₀F, Pi.zero_apply] at h0

/-- **Flat boundary piece slope propagation (Section 2.1, line 585).** If `u` is continuous on
`closure Ω` and vanishes on a flat boundary piece `F = frontier Ω ∩ L`, then `u` has finite slope
at some relative interior point of `F` if and only if `u` has finite slope at every point of `F`. -/
theorem hasFiniteSlopeOn_iff_exists_relInterior
    {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hF : IsFlatBoundaryPiece Ω F L d) {u : E → ℝ}
    (huc : ContinuousOn u (closure Ω)) (huF : EqOn u 0 F) :
    (∃ x₀ ∈ relInterior F L, HasFiniteSlope Ω u x₀) ↔ HasFiniteSlopeOn Ω F u := by
  constructor
  · rintro ⟨x₀, hx₀, hfin⟩
    obtain ⟨a, ha⟩ := hasFiniteSlope_iff.1 hfin
    rw [hasFiniteSlopeOn_iff]
    intro x₁ hx₁
    exact hasFiniteSlope_iff.2 ⟨a, mem_relSubdiff_of_mem_relSubdiff_of_eqOn_zero hF huc huF
      hx₀ ha x₁ hx₁⟩
  · intro hall
    obtain ⟨x₀, hx₀⟩ := (isFlatBoundaryPiece_iff.1 hF).2.2.2
    exact ⟨x₀, hx₀, (hasFiniteSlopeOn_iff.1 hall) x₀ (relInterior_subset F L hx₀)⟩

/-- Contrapositive of `hasFiniteSlopeOn_iff_exists_relInterior`: `u` fails to have finite slope on
a flat boundary piece `F` (where `u = 0`) if and only if `u` has infinite slope at every relative
interior point of `F`. -/
theorem not_hasFiniteSlopeOn_iff_forall_relInterior
    {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hF : IsFlatBoundaryPiece Ω F L d) {u : E → ℝ}
    (huc : ContinuousOn u (closure Ω)) (huF : EqOn u 0 F) :
    ¬ HasFiniteSlopeOn Ω F u ↔ ∀ x₀ ∈ relInterior F L, HasInfiniteSlope Ω u x₀ := by
  rw [← hasFiniteSlopeOn_iff_exists_relInterior hF huc huF]
  push Not
  simp only [hasInfiniteSlope_iff]

end BoundarySlopes

/-! ### 4. Subcritical Comparison Principle (Section 2.2, Lemma 2.8) -/

section SubcriticalComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Core contradiction step for the `0 ≤ α < n` branch of Lemma 2.8: a convex barrier `w` touching
`u` from below at an interior point `x₀ ∈ Ω`, strictly below `u` on `frontier Ω`, and obeying
`M (-w)^α dV ≤ MA_w` cannot coexist with `MA_u ≤ M (-u)^α dV`. -/
private lemma false_of_subcritical_barrier
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsBoundedConvexDomain Ω)
    {u w : E → ℝ} (hu : ConvexOn ℝ Ω u) (hw : ConvexOn ℝ Ω w)
    (huc : ContinuousOn u (closure Ω)) (hwc : ContinuousOn w (closure Ω))
    {α M : ℝ} (hα0 : 0 ≤ α) (hM : 0 < M)
    (hu_nonpos : ∀ x ∈ Ω, u x ≤ 0)
    (hle : ∀ x ∈ Ω, w x ≤ u x) {x₀ : E} (hx₀ : x₀ ∈ Ω) (heq : u x₀ = w x₀)
    (hfr_strict : ∀ x ∈ frontier Ω, w x < u x)
    (hMAu : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α)))
    (hMAw : (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-w x) ^ α)) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (w x : EReal) else ⊤)) :
    False := by
  obtain ⟨hΩd, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, _, hΩne⟩ := isConvexDomain_iff.1 hΩd
  have hfr_ne : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨hΩne, fun h ↦ NormedSpace.unbounded_univ ℝ E (h ▸ hΩb)⟩
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y₀, hy₀, hmin⟩ := hfr_cpt.exists_isMinOn hfr_ne
    ((huc.sub hwc).mono frontier_subset_closure)
  set ε : ℝ := u y₀ - w y₀
  have hε : 0 < ε := sub_pos.2 (hfr_strict y₀ hy₀)
  have hfr_eps : ∀ y ∈ frontier Ω, w y + ε ≤ u y := fun y hy ↦ by
    have h := isMinOn_iff.1 hmin y hy
    dsimp only [Pi.sub_apply] at h
    linarith
  have hMA_uw : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then ((w x + ε : ℝ) : EReal) else ⊤) := by
    have hshift := TauCeti.mongeAmpereMeasure_ite_add_linearMap (volume : Measure E) (U := Ω) w 0 ε
    simp only [LinearMap.zero_apply, add_zero] at hshift
    rw [hshift]
    refine hMAu.trans ((withDensity_mono ?_).trans hMAw)
    refine ae_restrict_of_forall_mem hΩo.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (neg_nonneg.2 (hu_nonpos x hx)) (neg_le_neg (hle x hx)) hα0) hM.le
  have hcomp := mongeAmpere_comparison_principle hΩ hu (hw.add_const ε)
    huc (hwc.add continuousOn_const) hfr_eps hMA_uw x₀ hx₀
  dsimp only [Pi.add_apply] at hcomp
  linarith

omit [Nontrivial E] in
/-- Change-of-variables lower bound for the dilated potential `v_λ(x) = v(λ⁻¹ • x)` when `0 ∈ Ω`
and `1 < λ`. -/
private lemma withDensity_le_mongeAmpereMeasure_dilate
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsBoundedConvexDomain Ω)
    {v : E → ℝ} (hv : ConvexOn ℝ Ω v) {α M lam : ℝ} (h0Ω : (0 : E) ∈ Ω) (hlam : 1 < lam)
    (hMAv : (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-v x) ^ α)) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤)) :
    (volume.restrict Ω).withDensity
        (fun x ↦ ENNReal.ofReal (lam⁻¹ ^ (2 * Module.finrank ℝ E) * (M * (-v (lam⁻¹ • x)) ^ α))) ≤
      TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Ω then (v (lam⁻¹ • x) : EReal) else ⊤) := by
  classical
  obtain ⟨hΩd, _⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, _⟩ := isConvexDomain_iff.1 hΩd
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hinv_pos : 0 < lam⁻¹ := inv_pos.2 hlam_pos
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  let A : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E lam⁻¹ hinv_pos.ne').toAffineEquiv
  have hA_apply (x : E) : A x = lam⁻¹ • x := rfl
  have hAsymm_apply (x : E) : A.symm x = lam • x := by
    apply A.injective
    rw [A.apply_symm_apply, hA_apply, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
  have hA_sub : Ω ⊆ A ⁻¹' Ω := fun x hx ↦ by
    change lam⁻¹ • x ∈ Ω
    have hcomb : lam⁻¹ • x + (1 - lam⁻¹) • (0 : E) = lam⁻¹ • x := by simp
    rw [← hcomb]
    exact hΩc hx h0Ω hinv_pos.le (sub_nonneg.2 hinv_lt.le) (by ring)
  have hA_conv : ConvexOn ℝ (A ⁻¹' Ω) (fun x ↦ v (A x)) := hv.comp_affineMap (A : E →ᵃ[ℝ] E)
  have hdet : |LinearMap.det (A.linear : E →ₗ[ℝ] E)| = lam⁻¹ ^ Module.finrank ℝ E := by
    have hlin : (A.linear : E →ₗ[ℝ] E) = lam⁻¹ • LinearMap.id := by
      ext x; rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_of_pos (pow_pos hinv_pos _)]
  have hcomp_eq : (fun x ↦ if x ∈ A ⁻¹' Ω then (v (A x) : EReal) else ⊤) =
      (fun y ↦ if y ∈ Ω then (v y : EReal) else ⊤) ∘ A := by
    funext x; by_cases hx : A x ∈ Ω <;> simp [hx]
  have hmap_vol : Measure.map (A.symm : E → E) (volume : Measure E) =
      ENNReal.ofReal (lam⁻¹ ^ Module.finrank ℝ E) • (volume : Measure E) := by
    have hfn : (A.symm : E → E) = (lam • ·) := funext hAsymm_apply
    rw [hfn, Measure.map_addHaar_smul (volume : Measure E) hlam_pos.ne',
      abs_of_pos (inv_pos.2 (pow_pos hlam_pos _)), inv_pow]
  have hme : MeasurableEmbedding (A.symm : E → E) :=
    (AffineEquiv.toContinuousAffineEquiv A.symm).toHomeomorph.measurableEmbedding
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hite_eq : TauCeti.mongeAmpereMeasure (volume : Measure E)
        (fun x ↦ if x ∈ Ω then (v (lam⁻¹ • x) : EReal) else ⊤) s =
      ENNReal.ofReal (lam⁻¹ ^ Module.finrank ℝ E) *
        TauCeti.mongeAmpereMeasure (volume : Measure E)
          (fun y ↦ if y ∈ Ω then (v y : EReal) else ⊤) (A '' (s ∩ Ω)) := by
    have hdec : (fun x ↦ if x ∈ Ω then (v (lam⁻¹ • x) : EReal) else ⊤) =
        (fun x ↦ if x ∈ Ω then (v (A x) : EReal) else ⊤) := funext fun x ↦ by
      split_ifs <;> rfl
    rw [hdec, TauCeti.mongeAmpereMeasure_ite_eq_restrict (volume : Measure E) hΩo hΩc
        hA_sub hA_conv,
      Measure.restrict_apply hs, hcomp_eq,
      TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply (volume : Measure E) _ A
        (hs.inter hΩo.measurableSet), hdet]
  rw [hite_eq, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have himg_sub : A '' (s ∩ Ω) ⊆ Ω := by
    rintro _ ⟨x, ⟨_, hxΩ⟩, rfl⟩; exact hA_sub hxΩ
  have himg_meas : MeasurableSet (A '' (s ∩ Ω)) :=
    (AffineEquiv.toContinuousAffineEquiv A).toHomeomorph.measurableEmbedding.measurableSet_image.2
      (hs.inter hΩo.measurableSet)
  have hMAv_s := Measure.le_iff'.1 hMAv (A '' (s ∩ Ω))
  rw [withDensity_apply _ himg_meas, Measure.restrict_restrict himg_meas,
    inter_eq_left.2 himg_sub] at hMAv_s
  let g : E → ℝ≥0∞ := (s ∩ Ω).indicator (fun x ↦ ENNReal.ofReal (M * (-v (A x)) ^ α))
  have hg_comp : ∀ y, g (A.symm y) =
      (A '' (s ∩ Ω)).indicator (fun y ↦ ENNReal.ofReal (M * (-v y) ^ α)) y := fun y ↦ by
    by_cases hy : y ∈ A '' (s ∩ Ω)
    · have hy' : A.symm y ∈ s ∩ Ω := by
        obtain ⟨x, hx, rfl⟩ := hy; simpa using hx
      simp [g, hy, hy', A.apply_symm_apply]
    · have hy' : A.symm y ∉ s ∩ Ω := fun h ↦ hy ⟨A.symm y, h, A.apply_symm_apply y⟩
      simp [g, hy, hy']
  have hlint : ∫⁻ y in A '' (s ∩ Ω), ENNReal.ofReal (M * (-v y) ^ α) ∂volume =
      ENNReal.ofReal (lam⁻¹ ^ Module.finrank ℝ E) *
        ∫⁻ x in s ∩ Ω, ENNReal.ofReal (M * (-v (lam⁻¹ • x)) ^ α) ∂volume := by
    rw [← lintegral_indicator himg_meas, ← funext hg_comp, ← hme.lintegral_map g, hmap_vol,
      lintegral_smul_measure, smul_eq_mul, lintegral_indicator (hs.inter hΩo.measurableSet)]
    rfl
  calc ∫⁻ x in s ∩ Ω, ENNReal.ofReal
          (lam⁻¹ ^ (2 * Module.finrank ℝ E) * (M * (-v (lam⁻¹ • x)) ^ α)) ∂volume
      = ∫⁻ x in s ∩ Ω, ENNReal.ofReal (lam⁻¹ ^ (2 * Module.finrank ℝ E)) *
          ENNReal.ofReal (M * (-v (lam⁻¹ • x)) ^ α) ∂volume := by
        refine setLIntegral_congr_fun (hs.inter hΩo.measurableSet) fun x _ ↦ ?_
        rw [ENNReal.ofReal_mul (pow_nonneg hinv_pos.le _)]
    _ = ENNReal.ofReal (lam⁻¹ ^ (2 * Module.finrank ℝ E)) *
          ∫⁻ x in s ∩ Ω, ENNReal.ofReal (M * (-v (lam⁻¹ • x)) ^ α) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (lam⁻¹ ^ Module.finrank ℝ E) *
          (ENNReal.ofReal (lam⁻¹ ^ Module.finrank ℝ E) *
            ∫⁻ x in s ∩ Ω, ENNReal.ofReal (M * (-v (lam⁻¹ • x)) ^ α) ∂volume) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hinv_pos.le _), ← pow_add, two_mul]
    _ = ENNReal.ofReal (lam⁻¹ ^ Module.finrank ℝ E) *
          ∫⁻ y in A '' (s ∩ Ω), ENNReal.ofReal (M * (-v y) ^ α) ∂volume := by rw [← hlint]
    _ ≤ ENNReal.ofReal (lam⁻¹ ^ Module.finrank ℝ E) *
          TauCeti.mongeAmpereMeasure (volume : Measure E)
            (fun y ↦ if y ∈ Ω then (v y : EReal) else ⊤) (A '' (s ∩ Ω)) :=
        mul_le_mul_right hMAv_s _

/-- **Lemma 2.8 (`\label{lemma_Lecomparison}`, subcritical comparison principle).**
On a bounded convex domain `Ω ⊆ E` in a nontrivial finite-dimensional real inner product space of
dimension `n = Module.finrank ℝ E`, let `u, v` be convex on `Ω` and continuous on `closure Ω` with
`v ≤ u ≤ 0` on `frontier Ω` and `v < 0` in `Ω`. If `α < n`, `0 < M`, `MA_u ≤ M (-u)^α dV`, and
`M (-v)^α dV ≤ MA_v`, then `v ≤ u` in `Ω`. -/
theorem subcritical_comparison_principle
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsBoundedConvexDomain Ω)
    {u v : E → ℝ} (hu : ConvexOn ℝ Ω u) (hv : ConvexOn ℝ Ω v)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, v x ≤ u x ∧ u x ≤ 0)
    (hv_neg : ∀ x ∈ Ω, v x < 0)
    {α M : ℝ} (hα : α < (Module.finrank ℝ E : ℝ)) (hM : 0 < M)
    (hMAu : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α)))
    (hMAv : (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-v x) ^ α)) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤)) :
    ∀ x ∈ Ω, v x ≤ u x := by
  obtain ⟨hΩd, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, _⟩ := isConvexDomain_iff.1 hΩd
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, hlt_x₀⟩ := hnot
  have hu_nonpos_cl : ∀ x ∈ closure Ω, u x ≤ 0 :=
    nonpos_on_closure_of_convexOn_forall_frontier_nonpos hΩ hu huc fun x hx ↦ (hfr x hx).2
  have hv_nonpos_cl : ∀ x ∈ closure Ω, v x ≤ 0 :=
    nonpos_on_closure_of_convexOn_forall_frontier_nonpos hΩ hv hvc fun x hx ↦
      (hfr x hx).1.trans (hfr x hx).2
  rcases lt_or_ge α 0 with hα_neg | hα_nonneg
  · -- Case α < 0: compare Monge–Ampère masses on `G = {x ∈ Ω | u x < v x - ε}`.
    set ε : ℝ := (v x₀ - u x₀) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 hlt_x₀)
    set w : E → ℝ := fun x ↦ v x - ε
    have hw_conv : ConvexOn ℝ Ω w := hv.add_const (-ε)
    have hw_cont : ContinuousOn w (closure Ω) := hvc.sub continuousOn_const
    have hfrw : ∀ y ∈ frontier Ω, w y < u y := fun y hy ↦ by
      dsimp only [w]; linarith [(hfr y hy).1]
    obtain ⟨G, hGo, hGΩ, hGc, hx₀G, hposG, hfrG⟩ :=
      TauCeti.exists_isOpen_subset_pos_forall_frontier_le hΩo huc hw_cont hfrw hx₀
        (by dsimp only [w, ε]; linarith)
    have hGb : IsBounded G := hΩb.subset hGΩ
    have hMA_vw : TauCeti.mongeAmpereMeasure (volume : Measure E)
          (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤) G ≤
        TauCeti.mongeAmpereMeasure (volume : Measure E)
          (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) G := by
      have hshift := TauCeti.mongeAmpereMeasure_ite_add_linearMap (volume : Measure E)
        (U := Ω) v 0 (-ε)
      simp only [LinearMap.zero_apply, add_zero, ← sub_eq_add_neg] at hshift
      rw [← hshift,
        TauCeti.mongeAmpereMeasure_ite_apply volume hΩo hw_conv Measure.AbsolutelyContinuous.rfl
          hGo.measurableSet,
        TauCeti.mongeAmpereMeasure_ite_apply volume hΩo hu Measure.AbsolutelyContinuous.rfl
          hGo.measurableSet]
      refine measure_mono (iUnion₂_subset fun y hy p hp ↦ ?_)
      obtain ⟨x₁, hx₁, hlocal⟩ := TauCeti.exists_forall_add_inner_add_le_of_forall_frontier_le
        (q := 0) hGb.isCompact_closure (huc.mono (closure_mono hGΩ))
        (hw_cont.mono (closure_mono hGΩ)) hfrG hy.1 (fun x' hx' ↦ hp x' (hGΩ hx'))
        (by simpa using (hposG y hy.1).le)
      have hglob := hu.add_le_of_eventually_add_le (hGΩ hx₁) ((innerₗ E).flip p) <| by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hGo.mem_nhds hx₁)] with x' hx'
        simpa only [LinearMap.flip_apply, innerₗ_apply_apply, add_zero] using hlocal x' hx'
      exact mem_biUnion ⟨hx₁, hGΩ hx₁⟩ fun x' hx' ↦ by
        simpa only [LinearMap.flip_apply, innerₗ_apply_apply] using hglob x' hx'
    have hle_lint :
        ∫⁻ x in G, ENNReal.ofReal (M * (-v x) ^ α) ∂volume ≤
          ∫⁻ x in G, ENNReal.ofReal (M * (-u x) ^ α) ∂volume := by
      have h1 := Measure.le_iff'.1 hMAv G
      have h2 := Measure.le_iff'.1 hMAu G
      rw [withDensity_apply _ hGo.measurableSet, Measure.restrict_restrict hGo.measurableSet,
        inter_eq_left.2 hGΩ] at h1 h2
      exact h1.trans (hMA_vw.trans h2)
    have hu_le_w_cl : ∀ x ∈ closure G, u x ≤ v x - ε := fun x hx ↦
      le_on_closure (fun y hy ↦ (sub_pos.1 (hposG y hy)).le)
        (huc.mono (closure_mono hGΩ)) (hw_cont.mono (closure_mono hGΩ)) hx
    have hgap_pos : ∀ x ∈ closure G, 0 < M * (-v x) ^ α - M * (-u x) ^ α := fun x hx ↦ by
      have hvx : 0 < -v x := neg_pos.2 (hv_neg x (hGc hx))
      have hlt_neg : -v x < -u x := by linarith [hu_le_w_cl x hx]
      exact sub_pos.2 (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_neg hvx hlt_neg hα_neg) hM)
    have hcont_vpow : ContinuousOn (fun x ↦ M * (-v x) ^ α) (closure G) :=
      continuousOn_const.mul (((hvc.mono (hGc.trans subset_closure)).neg).rpow_const
        fun x hx ↦ Or.inl (neg_pos.2 (hv_neg x (hGc hx))).ne')
    have hcont_upow : ContinuousOn (fun x ↦ M * (-u x) ^ α) (closure G) :=
      continuousOn_const.mul (((huc.mono (hGc.trans subset_closure)).neg).rpow_const
        fun x hx ↦ Or.inl (by linarith [hv_neg x (hGc hx), hu_le_w_cl x hx] : -u x ≠ 0))
    obtain ⟨z_min, hz_min, hmin_gap⟩ := hGb.isCompact_closure.exists_isMinOn
      ⟨x₀, subset_closure hx₀G⟩ (hcont_vpow.sub hcont_upow)
    obtain ⟨z_max, hz_max, hmax_v⟩ := hGb.isCompact_closure.exists_isMaxOn
      ⟨x₀, subset_closure hx₀G⟩ hcont_vpow
    set δ : ℝ := M * (-v z_min) ^ α - M * (-u z_min) ^ α
    have hδ : 0 < δ := hgap_pos z_min hz_min
    set B : ℝ := M * (-v z_max) ^ α
    have hvol_pos : 0 < (volume : Measure E) G := hGo.measure_pos volume ⟨x₀, hx₀G⟩
    have hvol_top : (volume : Measure E) G ≠ ⊤ := hGb.measure_lt_top.ne
    have hfin_u : ∫⁻ x in G, ENNReal.ofReal (M * (-u x) ^ α) ∂volume ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_
        (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := B)) hvol_top.lt_top))
      calc ∫⁻ x in G, ENNReal.ofReal (M * (-u x) ^ α) ∂volume
          ≤ ∫⁻ _ in G, ENNReal.ofReal B ∂volume := by
            refine setLIntegral_mono' hGo.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            have h1 := hgap_pos x (subset_closure hx)
            have h2 := isMaxOn_iff.1 hmax_v x (subset_closure hx)
            linarith
        _ = ENNReal.ofReal B * (volume : Measure E) G := by rw [setLIntegral_const]
    have hstrict : ∫⁻ x in G, ENNReal.ofReal (M * (-u x) ^ α) ∂volume <
        ∫⁻ x in G, ENNReal.ofReal (M * (-v x) ^ α) ∂volume := by
      have hadd_pos : ENNReal.ofReal δ * (volume : Measure E) G ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.2 hδ).ne' hvol_pos.ne'
      calc ∫⁻ x in G, ENNReal.ofReal (M * (-u x) ^ α) ∂volume
          < (∫⁻ x in G, ENNReal.ofReal (M * (-u x) ^ α) ∂volume) +
              ENNReal.ofReal δ * (volume : Measure E) G := ENNReal.lt_add_right hfin_u hadd_pos
        _ = ∫⁻ x in G, (ENNReal.ofReal (M * (-u x) ^ α) + ENNReal.ofReal δ) ∂volume := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        _ ≤ ∫⁻ x in G, ENNReal.ofReal (M * (-v x) ^ α) ∂volume := by
            refine setLIntegral_mono' hGo.measurableSet fun x hx ↦ ?_
            have hu_nn : 0 ≤ M * (-u x) ^ α :=
              mul_nonneg hM.le (Real.rpow_nonneg (neg_nonneg.2 (hu_nonpos_cl x (subset_closure
                (hGΩ hx)))) α)
            rw [← ENNReal.ofReal_add hu_nn hδ.le]
            exact ENNReal.ofReal_le_ofReal (by
              have h := isMinOn_iff.1 hmin_gap x (subset_closure hx)
              dsimp only [Pi.sub_apply] at h; linarith)
    exact not_lt_of_ge hle_lint hstrict
  · -- Case 0 ≤ α < n: translate `x₀` to `0`, dilate `v`, and apply `false_of_subcritical_barrier`.
    let Φ : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.vaddConst ℝ (-x₀)
    have hΦx₀ : Φ x₀ = 0 := by simp [Φ]
    set Ω' : Set E := Φ '' Ω
    let _ : DecidablePred (· ∈ Ω') := Classical.decPred _
    set u' : E → ℝ := fun y ↦ u (Φ.symm y)
    set v' : E → ℝ := fun y ↦ v (Φ.symm y)
    have hΩ'o : IsOpen Ω' := Φ.toHomeomorph.isOpen_image.2 hΩo
    have hΩ'c : Convex ℝ Ω' := hΩc.affine_image Φ.toAffineMap
    have hΩ'b : IsBounded Ω' := Φ.lipschitzWith.isBounded_image hΩb
    have h0Ω' : (0 : E) ∈ Ω' := hΦx₀ ▸ ⟨x₀, hx₀, rfl⟩
    have hΩ' : IsBoundedConvexDomain Ω' :=
      isBoundedConvexDomain_iff.2 ⟨isConvexDomain_iff.2 ⟨hΩ'o, hΩ'c, ⟨0, h0Ω'⟩⟩, hΩ'b⟩
    have hcl' : closure Ω' = Φ '' closure Ω := (Φ.toHomeomorph.image_closure Ω).symm
    have hfr' : frontier Ω' = Φ '' frontier Ω := (Φ.toHomeomorph.image_frontier Ω).symm
    have hpre : Ω' = Φ.symm ⁻¹' Ω := by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx,
        fun hy ↦ ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩⟩
    have hu' : ConvexOn ℝ Ω' u' := hpre ▸ hu.comp_affineMap Φ.symm.toAffineMap
    have hv' : ConvexOn ℝ Ω' v' := hpre ▸ hv.comp_affineMap Φ.symm.toAffineMap
    have huc' : ContinuousOn u' (closure Ω') :=
      huc.comp Φ.symm.continuous.continuousOn fun y hy ↦ by
        rw [hcl'] at hy; obtain ⟨x, hx, rfl⟩ := hy; simpa using hx
    have hvc' : ContinuousOn v' (closure Ω') :=
      hvc.comp Φ.symm.continuous.continuousOn fun y hy ↦ by
        rw [hcl'] at hy; obtain ⟨x, hx, rfl⟩ := hy; simpa using hx
    have hMAu' : TauCeti.mongeAmpereMeasure (volume : Measure E)
          (fun y ↦ if y ∈ Ω' then (u' y : EReal) else ⊤) ≤
        (volume.restrict Ω').withDensity (fun y ↦ ENNReal.ofReal (M * (-u' y) ^ α)) :=
      (mongeAmpereMeasure_le_withDensity_iff_affineIsometryEquiv Φ Ω u
        (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α))).2 hMAu
    have hMAv' : (volume.restrict Ω').withDensity (fun y ↦ ENNReal.ofReal (M * (-v' y) ^ α)) ≤
        TauCeti.mongeAmpereMeasure (volume : Measure E)
          (fun y ↦ if y ∈ Ω' then (v' y : EReal) else ⊤) :=
      (withDensity_le_mongeAmpereMeasure_iff_affineIsometryEquiv Φ Ω v
        (fun x ↦ ENNReal.ofReal (M * (-v x) ^ α))).2 hMAv
    have hu'0_lt : u' 0 < v' 0 := by
      have hsym0 : Φ.symm 0 = x₀ := by rw [← hΦx₀, Φ.symm_apply_apply]
      simpa [u', v', hsym0] using hlt_x₀
    have hv'0_neg : v' 0 < 0 := by
      have hsym0 : Φ.symm 0 = x₀ := by rw [← hΦx₀, Φ.symm_apply_apply]
      simpa [v', hsym0] using hv_neg x₀ hx₀
    have hfr'_ineq : ∀ y ∈ frontier Ω', v' y ≤ u' y ∧ u' y ≤ 0 := fun y hy ↦ by
      rw [hfr'] at hy; obtain ⟨x, hx, rfl⟩ := hy; simpa [u', v'] using hfr x hx
    have hu'_nonpos : ∀ y ∈ closure Ω', u' y ≤ 0 := fun y hy ↦ by
      rw [hcl'] at hy; obtain ⟨x, hx, rfl⟩ := hy; simpa [u'] using hu_nonpos_cl x hx
    have hv'_nonpos : ∀ y ∈ closure Ω', v' y ≤ 0 := fun y hy ↦ by
      rw [hcl'] at hy; obtain ⟨x, hx, rfl⟩ := hy; simpa [v'] using hv_nonpos_cl x hx
    set n : ℕ := Module.finrank ℝ E
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 Module.finrank_pos
    set R : ℝ := u' 0 / v' 0
    have hR_gt : 1 < R := (one_lt_div_of_neg hv'0_neg).2 hu'0_lt
    have hexp_pos : 0 < ((n : ℝ) - α) / (2 * n) := by positivity
    have hRpow_gt : 1 < R ^ (((n : ℝ) - α) / (2 * n)) := Real.one_lt_rpow hR_gt hexp_pos
    set lam : ℝ := (1 + min R (R ^ (((n : ℝ) - α) / (2 * n)))) / 2
    have hmin_gt : 1 < min R (R ^ (((n : ℝ) - α) / (2 * n))) := lt_min hR_gt hRpow_gt
    have hlam_gt : 1 < lam := by dsimp only [lam]; linarith
    have hlam_lt_R : lam < R := by
      have hmin : min R (R ^ (((n : ℝ) - α) / (2 * n))) ≤ R := min_le_left _ _
      dsimp only [lam]; linarith
    have hlam_lt_pow : lam < R ^ (((n : ℝ) - α) / (2 * n)) := by
      have hmin : min R (R ^ (((n : ℝ) - α) / (2 * n))) ≤ R ^ (((n : ℝ) - α) / (2 * n)) :=
        min_le_right _ _
      dsimp only [lam]; linarith
    have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
    have hinv_pos : 0 < lam⁻¹ := inv_pos.2 hlam_pos
    have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt
    set vlam : E → ℝ := fun y ↦ v' (lam⁻¹ • y)
    have hv'_cl : ConvexOn ℝ (closure Ω') v' := hv'.closure_of_continuousOn hvc'
    have hvlam_mem_cl : ∀ y ∈ closure Ω', lam⁻¹ • y ∈ Ω' := fun y hy ↦ by
      have hcomb : lam⁻¹ • y + (1 - lam⁻¹) • (0 : E) = lam⁻¹ • y := by simp
      rw [← hcomb]
      exact hΩ'o.interior_eq ▸ hΩ'c.combo_closure_interior_mem_interior hy
        (hΩ'o.interior_eq.symm ▸ h0Ω') hinv_pos.le (sub_pos.2 hinv_lt) (by ring)
    have hvlam_lt : ∀ y ∈ closure Ω', vlam y < lam⁻¹ * v' y := fun y hy ↦ by
      have hcomb : lam⁻¹ • y + (1 - lam⁻¹) • (0 : E) = lam⁻¹ • y := by simp
      have hcv := hv'_cl.2 hy (subset_closure h0Ω') hinv_pos.le (sub_nonneg.2 hinv_lt.le) (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
      have hneg : (1 - lam⁻¹) * v' 0 < 0 := mul_neg_of_pos_of_neg (sub_pos.2 hinv_lt) hv'0_neg
      dsimp only [vlam]; linarith
    have hvlam_neg : ∀ y ∈ closure Ω', vlam y < 0 := fun y hy ↦
      (hvlam_lt y hy).trans_le (mul_nonpos_of_nonneg_of_nonpos hinv_pos.le (hv'_nonpos y hy))
    have hvlam_conv : ConvexOn ℝ Ω' vlam := by
      have hpre : Ω' ⊆ (LinearMap.lsmul ℝ E lam⁻¹) ⁻¹' Ω' :=
        fun y hy ↦ hvlam_mem_cl y (subset_closure hy)
      exact (hv'.comp_linearMap (LinearMap.lsmul ℝ E lam⁻¹)).subset hpre hΩ'c
    have hvlam_cont : ContinuousOn vlam (closure Ω') :=
      hvc'.comp (continuous_const_smul lam⁻¹).continuousOn fun y hy ↦
        subset_closure (hvlam_mem_cl y hy)
    have hdiv_cont : ContinuousOn (fun y ↦ u' y / vlam y) (closure Ω') :=
      huc'.div hvlam_cont fun y hy ↦ (hvlam_neg y hy).ne
    obtain ⟨y_max, hy_max_cl, hmax⟩ :=
      hΩ'b.isCompact_closure.exists_isMaxOn ⟨0, subset_closure h0Ω'⟩ hdiv_cont
    set Λ : ℝ := u' y_max / vlam y_max
    have hR_le_Λ : R ≤ Λ := by
      have h0 := isMaxOn_iff.1 hmax 0 (subset_closure h0Ω')
      simpa [R, vlam] using h0
    have hlam_lt_Λ : lam < Λ := hlam_lt_R.trans_le hR_le_Λ
    have hΛ_pos : 0 < Λ := hlam_pos.trans hlam_lt_Λ
    have hy_max_Ω' : y_max ∈ Ω' := by
      by_contra hnotΩ'
      have hy_fr : y_max ∈ frontier Ω' := hΩ'o.frontier_eq.symm ▸ ⟨hy_max_cl, hnotΩ'⟩
      have h1 : vlam y_max < lam⁻¹ * u' y_max :=
        (hvlam_lt y_max hy_max_cl).trans_le
          (mul_le_mul_of_nonneg_left (hfr'_ineq y_max hy_fr).1 hinv_pos.le)
      have h2 : lam * vlam y_max < u' y_max := by
        have := mul_lt_mul_of_pos_left h1 hlam_pos
        rwa [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul] at this
      have h3 : Λ < lam := (div_lt_iff_of_neg (hvlam_neg y_max hy_max_cl)).2 h2
      linarith
    set w : E → ℝ := fun y ↦ Λ * vlam y
    have hw_conv : ConvexOn ℝ Ω' w := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hvlam_conv.smul hΛ_pos.le
    have hw_cont : ContinuousOn w (closure Ω') := continuousOn_const.mul hvlam_cont
    have hw_le_u' : ∀ y ∈ Ω', w y ≤ u' y := fun y hy ↦
      (div_le_iff_of_neg (hvlam_neg y (subset_closure hy))).1
        (isMaxOn_iff.1 hmax y (subset_closure hy))
    have hw_eq : u' y_max = w y_max := by
      dsimp only [w, Λ]
      exact (div_mul_cancel₀ _ (hvlam_neg y_max hy_max_cl).ne).symm
    have hw_fr_strict : ∀ y ∈ frontier Ω', w y < u' y := fun y hy ↦ by
      have hy_cl := frontier_subset_closure hy
      have h1 : vlam y < lam⁻¹ * u' y :=
        (hvlam_lt y hy_cl).trans_le (mul_le_mul_of_nonneg_left (hfr'_ineq y hy).1 hinv_pos.le)
      have h2 : lam * vlam y < u' y := by
        have := mul_lt_mul_of_pos_left h1 hlam_pos
        rwa [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul] at this
      have h3 : Λ * vlam y < lam * vlam y :=
        mul_lt_mul_of_neg_right hlam_lt_Λ (hvlam_neg y hy_cl)
      exact h3.trans h2
    have hcoeff_ge : 1 ≤ Λ ^ n * lam⁻¹ ^ (2 * n) * Λ ^ (-α) := by
      have hpow1 : lam ^ (2 * n) < R ^ ((n : ℝ) - α) := by
        have h2n_pos : (0 : ℝ) < (2 * n : ℕ) := by push_cast; linarith
        calc lam ^ (2 * n) = lam ^ ((2 * n : ℕ) : ℝ) := (Real.rpow_natCast lam (2 * n)).symm
          _ < (R ^ (((n : ℝ) - α) / (2 * n))) ^ ((2 * n : ℕ) : ℝ) :=
              Real.rpow_lt_rpow hlam_pos.le hlam_lt_pow h2n_pos
          _ = R ^ ((((n : ℝ) - α) / (2 * n)) * (2 * n : ℕ)) := by
              rw [← Real.rpow_mul (zero_lt_one.trans hR_gt).le]
          _ = R ^ ((n : ℝ) - α) := by
              congr 1; push_cast; field_simp [hn_pos.ne']
      have hpow2 : R ^ ((n : ℝ) - α) ≤ Λ ^ ((n : ℝ) - α) :=
        Real.rpow_le_rpow (zero_lt_one.trans hR_gt).le hR_le_Λ (sub_pos.2 hα).le
      have hlam_le_Λ : lam ^ (2 * n) ≤ Λ ^ ((n : ℝ) - α) := hpow1.le.trans hpow2
      have hprod : Λ ^ n * Λ ^ (-α) = Λ ^ ((n : ℝ) - α) := by
        rw [← Real.rpow_natCast Λ n, ← Real.rpow_add hΛ_pos, sub_eq_add_neg]
      rw [mul_right_comm, hprod, inv_pow, mul_comm, inv_mul_eq_div,
        one_le_div (pow_pos hlam_pos _)]
      exact hlam_le_Λ
    have hMAw : (volume.restrict Ω').withDensity (fun y ↦ ENNReal.ofReal (M * (-w y) ^ α)) ≤
        TauCeti.mongeAmpereMeasure (volume : Measure E)
          (fun y ↦ if y ∈ Ω' then (w y : EReal) else ⊤) := by
      have hdil := withDensity_le_mongeAmpereMeasure_dilate hΩ' hv' h0Ω' hlam_gt hMAv'
      have hscale := TauCeti.mongeAmpereMeasure_ite_mul_of_pos (volume : Measure E)
        (Ω := Ω') (u := vlam) hΛ_pos
      rw [hscale]
      refine le_trans ?_ (smul_le_smul_left (ENNReal.ofReal (Λ ^ n)) hdil)
      rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      refine withDensity_mono (ae_restrict_of_forall_mem hΩ'o.measurableSet fun y hy ↦ ?_)
      have hv_pos : 0 < -vlam y := neg_pos.2 (hvlam_neg y (subset_closure hy))
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (pow_nonneg hΛ_pos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw_rpow : (-w y) ^ α = Λ ^ α * (-vlam y) ^ α := by
        rw [show -w y = Λ * (-vlam y) by dsimp only [w]; ring,
          Real.mul_rpow hΛ_pos.le hv_pos.le]
      have hcancel : Λ ^ α * Λ ^ (-α) = 1 := by
        rw [← Real.rpow_add hΛ_pos, add_neg_cancel, Real.rpow_zero]
      calc M * (-w y) ^ α
          = 1 * (M * (-w y) ^ α) := (one_mul _).symm
        _ ≤ (Λ ^ n * lam⁻¹ ^ (2 * n) * Λ ^ (-α)) * (M * (-w y) ^ α) :=
            mul_le_mul_of_nonneg_right hcoeff_ge
              (mul_nonneg hM.le (Real.rpow_nonneg (mul_nonneg hΛ_pos.le hv_pos.le) α |>.trans_eq
                (by rw [show Λ * -vlam y = -w y by dsimp only [w]; ring])))
        _ = Λ ^ n * (lam⁻¹ ^ (2 * n) * (M * (-vlam y) ^ α)) := by
            rw [hw_rpow]
            calc Λ ^ n * lam⁻¹ ^ (2 * n) * Λ ^ (-α) * (M * (Λ ^ α * (-vlam y) ^ α))
                = (Λ ^ α * Λ ^ (-α)) * (Λ ^ n * (lam⁻¹ ^ (2 * n) * (M * (-vlam y) ^ α))) := by
                  ring
              _ = Λ ^ n * (lam⁻¹ ^ (2 * n) * (M * (-vlam y) ^ α)) := by rw [hcancel, one_mul]
    exact false_of_subcritical_barrier hΩ' hu' hw_conv huc' hw_cont hα_nonneg hM
      (fun y hy ↦ hu'_nonpos y (subset_closure hy)) hw_le_u' hy_max_Ω' hw_eq hw_fr_strict
      hMAu' hMAw

end SubcriticalComparison

end Papers.arxiv_2610_12165
