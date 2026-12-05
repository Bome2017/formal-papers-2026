module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Geissler, Shreya Jha, Ricardo
   Baptista, Benjamin Peherstorfer, "One-Step Generative Surrogate Models via Block-Triangular
   Joint Drifting", arXiv:2609.26435 (v1), https://arxiv.org/abs/2609.26435v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26435.PotentialVariation

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.OptimalTransport.Brenier

/-!
# First Variation of Quadratic Wasserstein Distance and Zero-Temperature Drifting Field

Formalizes Santambrogio Proposition 7.17 and the Brenier displacement identity for the
unregularized (`ε = 0`) drifting field in Section 3.5 (`\label{sec:CDrift:Theory}`, lines 395–439)
of `arXiv:2609.26435v1`:

1. `sinkhornDiv_zero_eq_toReal_transportCost`: identification of `sinkhornDiv 0` with
   `(TauCeti.transportCost (quadCost E) ...).toReal`.
2. `isFirstVariationAt_half_w2_sq`: directional first variation of
   `ρ ↦ sinkhornDiv 0 (measureOf ρ) (measureOf p_t)` at `q` along compactly supported
   perturbations in `TauCeti.WassersteinSpace 2 E`, attained by the extended Kantorovich potential
   `cTransformOn (closure Ω_p) ψ` (Santambrogio Proposition 7.17).
3. `exists_convex_potential_driftField_zero` and `driftField_zero_self_ae_eq_zero`: existence of a
   finite convex potential `u : E → ℝ` whose gradient is the quadratic optimal transport map from
   `q` to `p_t` and satisfies `driftField 0 p_t q y = gradient u y - y` for `q`-a.e. `y`, together
   with the equilibrium identity `driftField 0 q q =ᵐ[measureOf q] 0`.

## Source correspondence

- `maintext.tex` (`arXiv:2609.26435v1`, Section 3.5, lines 395–439,
  citing Santambrogio 2015 Proposition 7.17 and Ambrosio–Gigli 2013 Theorem 2.26).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace Gradient BoundedContinuousFunction

namespace Papers.arxiv_2609_26435

section FirstVariationW2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- At `ε = 0`, `sinkhornDiv 0 (measureOf μ) (measureOf ν)` equals the real quadratic Kantorovich
transport cost `(TauCeti.transportCost (quadCost E) (measureOf μ) (measureOf ν)).toReal`. -/
theorem sinkhornDiv_zero_eq_toReal_transportCost
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    sinkhornDiv 0 (measureOf μ) (measureOf ν) =
      (TauCeti.transportCost (quadCost E) (measureOf μ) (measureOf ν)).toReal := by
  rw [sinkhornDiv_zero_eq]
  have h2 : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (measureOf μ) (measureOf ν) =
      (2 : ℝ≥0∞) * TauCeti.transportCost (quadCost E) (measureOf μ) (measureOf ν) := by
    have hfn : (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) =
        fun z ↦ (2 : ℝ≥0∞) * quadCost E z := by
      ext z
      rw [quadCost_apply]
      exact TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two z
    rw [hfn]
    exact TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top
  have hW := TauCeti.wassersteinEDist_rpow_eq_transportCost (p := 2) measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top (measureOf μ) (measureOf ν)
  simp only [ENNReal.toReal_ofNat] at hW
  have hdist : edist μ ν ^ (2 : ℝ) =
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (measureOf μ) (measureOf ν) := by
    simpa [TauCeti.WassersteinSpace.edist_def, measureOf_def] using hW
  rw [← hdist, edist_dist, ENNReal.rpow_two] at h2
  have htoReal := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cTransformOn_add_const {K : Set E} (hKne : K.Nonempty) {ψ : E → ℝ}
    (hψ_bdd : BddAbove (ψ '' K)) (c : ℝ) (z : E) :
    cTransformOn K (fun y ↦ ψ y + c) z = cTransformOn K ψ z - c := by
  have : Nonempty K := hKne.coe_sort
  obtain ⟨Mψ, hMψ⟩ := hψ_bdd
  have hbd₁ : BddBelow (Set.range fun y : K ↦ ‖z - y.1‖ ^ 2 / 2 - (ψ y.1 + c)) :=
    ⟨-(Mψ + c), Set.forall_mem_range.2 fun y ↦ by
      have : 0 ≤ ‖z - y.1‖ ^ 2 / 2 := by positivity
      linarith [hMψ (Set.mem_image_of_mem ψ y.2)]⟩
  have hbd₂ : BddBelow (Set.range fun y : K ↦ ‖z - y.1‖ ^ 2 / 2 - ψ y.1) :=
    ⟨-Mψ, Set.forall_mem_range.2 fun y ↦ by
      have : 0 ≤ ‖z - y.1‖ ^ 2 / 2 := by positivity
      linarith [hMψ (Set.mem_image_of_mem ψ y.2)]⟩
  rw [cTransformOn_def, cTransformOn_def]
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le]
    refine le_ciInf fun y ↦ ?_
    have hle := ciInf_le hbd₁ y
    linarith
  · refine le_ciInf fun y ↦ ?_
    have hle := ciInf_le hbd₂ y
    linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cTransformOn_sub_le_of_uniform_bound {K : Set E} (hKne : K.Nonempty)
    {φ₁ φ₂ : E → ℝ} (hφ₁ : BddAbove (φ₁ '' K)) (hφ₂ : BddAbove (φ₂ '' K))
    {δ : ℝ} (_hδ : 0 ≤ δ) (hbound : ∀ x ∈ K, |φ₁ x - φ₂ x| ≤ δ) (y : E) :
    |cTransformOn K φ₁ y - cTransformOn K φ₂ y| ≤ δ := by
  have : Nonempty K := hKne.coe_sort
  obtain ⟨M₁, hM₁⟩ := hφ₁
  obtain ⟨M₂, hM₂⟩ := hφ₂
  have hbd₁ : BddBelow (Set.range fun x : K ↦ ‖y - x.1‖ ^ 2 / 2 - φ₁ x.1) :=
    ⟨-M₁, Set.forall_mem_range.2 fun x ↦ by
      have : 0 ≤ ‖y - x.1‖ ^ 2 / 2 := by positivity
      linarith [hM₁ (Set.mem_image_of_mem φ₁ x.2)]⟩
  have hbd₂ : BddBelow (Set.range fun x : K ↦ ‖y - x.1‖ ^ 2 / 2 - φ₂ x.1) :=
    ⟨-M₂, Set.forall_mem_range.2 fun x ↦ by
      have : 0 ≤ ‖y - x.1‖ ^ 2 / 2 := by positivity
      linarith [hM₂ (Set.mem_image_of_mem φ₂ x.2)]⟩
  rw [cTransformOn_def, cTransformOn_def]
  have h12 : (⨅ x : K, (‖y - x.1‖ ^ 2 / 2 - φ₁ x.1)) -
      (⨅ x : K, (‖y - x.1‖ ^ 2 / 2 - φ₂ x.1)) ≤ δ := by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_ciInf fun x ↦ ?_
    have hle := ciInf_le hbd₁ x
    have hx := (abs_le.1 (hbound x.1 x.2)).1
    have h1 : ‖y - x.1‖ ^ 2 / 2 - φ₁ x.1 - δ ≤ ‖y - x.1‖ ^ 2 / 2 - φ₂ x.1 := by
      set c := ‖y - x.1‖ ^ 2 / 2
      linarith
    exact (sub_le_sub_right hle δ).trans h1
  have h21 : (⨅ x : K, (‖y - x.1‖ ^ 2 / 2 - φ₂ x.1)) -
      (⨅ x : K, (‖y - x.1‖ ^ 2 / 2 - φ₁ x.1)) ≤ δ := by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_ciInf fun x ↦ ?_
    have hle := ciInf_le hbd₂ x
    have hx := (abs_le.1 (hbound x.1 x.2)).2
    have h1 : ‖y - x.1‖ ^ 2 / 2 - φ₂ x.1 - δ ≤ ‖y - x.1‖ ^ 2 / 2 - φ₁ x.1 := by
      set c := ‖y - x.1‖ ^ 2 / 2
      linarith
    exact (sub_le_sub_right hle δ).trans h1
  exact abs_le.2 ⟨by linarith, h12⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma double_cTransformOn_props {K₀ Kp : Set E} (hK₀ : IsCompact K₀) (hKp : IsCompact Kp)
    (hK₀_ne : K₀.Nonempty) (hKp_ne : Kp.Nonempty) {ψ : E → ℝ} (hψ_bdd : BddAbove (ψ '' Kp)) :
    let Φ := cTransformOn Kp ψ
    let ψ₂ := cTransformOn K₀ Φ
    BddAbove (Φ '' K₀) ∧ BddAbove (ψ₂ '' Kp) ∧
      (∀ y ∈ Kp, ψ y ≤ ψ₂ y) ∧ (∀ x ∈ K₀, cTransformOn Kp ψ₂ x = Φ x) := by
  intro Φ ψ₂
  have : Nonempty K₀ := hK₀_ne.coe_sort
  have hΦ_cont : Continuous Φ := continuous_cTransformOn hKp hKp_ne hψ_bdd
  have hΦ_bdd : BddAbove (Φ '' K₀) := hK₀.bddAbove_image hΦ_cont.continuousOn
  have hψ₂_cont : Continuous ψ₂ := continuous_cTransformOn hK₀ hK₀_ne hΦ_bdd
  have hψ₂_bdd : BddAbove (ψ₂ '' Kp) := hKp.bddAbove_image hψ₂_cont.continuousOn
  have hψ_le : ∀ y ∈ Kp, ψ y ≤ ψ₂ y := fun y hy ↦ by
    dsimp only [ψ₂]
    rw [cTransformOn_def]
    refine le_ciInf fun x : K₀ ↦ ?_
    have hle := cTransformOn_add_le hψ_bdd x.1 hy
    rw [norm_sub_rev] at hle
    dsimp only [Φ]
    linarith
  have hdouble : ∀ x ∈ K₀, cTransformOn Kp ψ₂ x = Φ x := fun x hx ↦ by
    have : Nonempty Kp := hKp_ne.coe_sort
    obtain ⟨Mψ₂, hMψ₂⟩ := hψ₂_bdd
    have hbd : BddBelow (Set.range fun y : Kp ↦ ‖x - y.1‖ ^ 2 / 2 - ψ₂ y.1) :=
      ⟨-Mψ₂, Set.forall_mem_range.2 fun y ↦ by
        have : 0 ≤ ‖x - y.1‖ ^ 2 / 2 := by positivity
        linarith [hMψ₂ (Set.mem_image_of_mem ψ₂ y.2)]⟩
    refine le_antisymm ?_ ?_
    · rw [cTransformOn_def]
      dsimp only [Φ]
      rw [cTransformOn_def]
      refine ciInf_mono hbd fun y ↦ ?_
      linarith [hψ_le y.1 y.2]
    · rw [cTransformOn_def]
      refine le_ciInf fun y : Kp ↦ ?_
      have hle := cTransformOn_add_le hΦ_bdd y.1 hx
      rw [norm_sub_rev] at hle
      linarith
  exact ⟨hΦ_bdd, hψ₂_bdd, hψ_le, hdouble⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrable_of_continuousOn_support {K : Set E} (hK : IsCompact K)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0)
    {f : E → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_of_measure_compl_eq_zero hμK] with x hx
  exact hC ⟨x, hx, rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integral_sub_le_of_sup_bound {K : Set E} {μ : Measure E} [IsProbabilityMeasure μ]
    (hμK : μ Kᶜ = 0) {f g : E → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {δ : ℝ} (_hδ : 0 ≤ δ) (hbound : ∀ x ∈ K, |f x - g x| ≤ δ) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ δ := by
  rw [← integral_sub hf hg]
  calc |∫ x, (f x - g x) ∂μ| ≤ ∫ x, |f x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, δ ∂μ := by
          refine integral_mono_ae (hf.sub hg).norm (integrable_const δ) ?_
          filter_upwards [ae_mem_of_measure_compl_eq_zero hμK] with x hx
          exact hbound x hx
    _ = δ := by simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma transportCost_quad_ne_top_of_compact {K₁ K₂ : Set E} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ K₁ᶜ = 0) (hν : ν K₂ᶜ = 0) :
    TauCeti.transportCost (quadCost E) μ ν ≠ ⊤ := by
  obtain ⟨M, hM⟩ := (hK₁.prod hK₂).bddAbove_image
    (by fun_prop : Continuous fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2).continuousOn
  have hcoup : TauCeti.IsCoupling (μ.prod ν) μ ν := ⟨by simp, by simp⟩
  have hle : TauCeti.transportCost (quadCost E) μ ν ≤ ∫⁻ z, quadCost E z ∂(μ.prod ν) :=
    TauCeti.transportCost_le_lintegral hcoup _
  have hprod_null : (μ.prod ν) (K₁ ×ˢ K₂)ᶜ = 0 := by
    have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ (K₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ K₂ᶜ) := by
      rintro ⟨x, y⟩ hxy
      rw [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hxy
      rcases hxy with hx | hy
      · exact Or.inl ⟨hx, trivial⟩
      · exact Or.inr ⟨trivial, hy⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    exact ⟨by simp [Measure.prod_prod, hμ], by simp [Measure.prod_prod, hν]⟩
  have hbound : ∫⁻ z, quadCost E z ∂(μ.prod ν) ≤ ENNReal.ofReal M * (μ.prod ν) Set.univ := by
    calc ∫⁻ z, quadCost E z ∂(μ.prod ν)
        ≤ ∫⁻ _, ENNReal.ofReal M ∂(μ.prod ν) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_mem_of_measure_compl_eq_zero hprod_null] with z hz
            rw [quadCost_apply]
            exact ENNReal.ofReal_le_ofReal (hM ⟨z, hz, rfl⟩)
      _ = ENNReal.ofReal M * (μ.prod ν) Set.univ := by simp
  have hfin : ENNReal.ofReal M * (μ.prod ν) Set.univ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact ne_of_lt (lt_of_le_of_lt (hle.trans hbound) hfin)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma weakDuality_on_supports {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ K₁ᶜ = 0) (hν : ν K₂ᶜ = 0) {φ ψ : E → ℝ}
    (hφ_int : Integrable φ μ) (hψ_int : Integrable ψ ν)
    (hfeas : ∀ x ∈ K₁, ∀ y ∈ K₂, φ x + ψ y ≤ ‖x - y‖ ^ 2 / 2) :
    ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν ≤ (TauCeti.transportCost (quadCost E) μ ν).toReal := by
  have hfin : TauCeti.transportCost (quadCost E) μ ν ≠ ⊤ :=
    transportCost_quad_ne_top_of_compact hK₁ hK₂ hμ hν
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  have hπ_fst : ∀ᵐ z ∂π, z.1 ∈ K₁ := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    change ∀ᵐ x ∂π.fst, x ∈ K₁
    rw [hπ.fst_eq]
    exact ae_mem_of_measure_compl_eq_zero hμ
  have hπ_snd : ∀ᵐ z ∂π, z.2 ∈ K₂ := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    change ∀ᵐ y ∂π.snd, y ∈ K₂
    rw [hπ.snd_eq]
    exact ae_mem_of_measure_compl_eq_zero hν
  have hφ_π : Integrable (fun z : E × E ↦ φ z.1) π := by
    have hmp : MeasurePreserving Prod.fst π μ := ⟨measurable_fst, hπ.fst_eq⟩
    exact hmp.integrable_comp_of_integrable hφ_int
  have hψ_π : Integrable (fun z : E × E ↦ ψ z.2) π := by
    have hmp : MeasurePreserving Prod.snd π ν := ⟨measurable_snd, hπ.snd_eq⟩
    exact hmp.integrable_comp_of_integrable hψ_int
  have hsum_eq : ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν = ∫ z, (φ z.1 + ψ z.2) ∂π := by
    have h1 : ∫ x, φ x ∂μ = ∫ z, φ z.1 ∂π := by
      have h1' := integral_map measurable_fst.aemeasurable
        (hπ.fst_eq ▸ hφ_int.aestronglyMeasurable)
      change ∫ x, φ x ∂π.fst = ∫ z, φ z.1 ∂π at h1'
      rw [hπ.fst_eq] at h1'
      exact h1'
    have h2 : ∫ y, ψ y ∂ν = ∫ z, ψ z.2 ∂π := by
      have h2' := integral_map measurable_snd.aemeasurable
        (hπ.snd_eq ▸ hψ_int.aestronglyMeasurable)
      change ∫ y, ψ y ∂π.snd = ∫ z, ψ z.2 ∂π at h2'
      rw [hπ.snd_eq] at h2'
      exact h2'
    rw [h1, h2, ← integral_add hφ_π hψ_π]
  have hadd_int : Integrable (fun z : E × E ↦ φ z.1 + ψ z.2) π := hφ_π.add hψ_π
  rw [hsum_eq, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hadd_int]
  calc ENNReal.ofReal
        ((∫⁻ z, ENNReal.ofReal (φ z.1 + ψ z.2) ∂π).toReal -
          (∫⁻ z, ENNReal.ofReal (-(φ z.1 + ψ z.2)) ∂π).toReal)
      ≤ ENNReal.ofReal (∫⁻ z, ENNReal.ofReal (φ z.1 + ψ z.2) ∂π).toReal :=
          ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)
    _ ≤ ∫⁻ z, ENNReal.ofReal (φ z.1 + ψ z.2) ∂π := ENNReal.ofReal_toReal_le
    _ ≤ ∫⁻ z, quadCost E z ∂π := by
          refine lintegral_mono_ae ?_
          filter_upwards [hπ_fst, hπ_snd] with z hz₁ hz₂
          rw [quadCost_apply]
          exact ENNReal.ofReal_le_ofReal (hfeas z.1 hz₁ z.2 hz₂)

private lemma abs_sinkhornDiv_zero_convexComb_sub_le (q ν p_t : TauCeti.WassersteinSpace 2 E)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |sinkhornDiv 0 (measureOf (MeasureTheory.wassersteinConvexComb s q ν)) (measureOf p_t) -
        sinkhornDiv 0 (measureOf q) (measureOf p_t)| ≤
      Real.sqrt s * (dist ν q * (dist ν q + 2 * dist q p_t) + 1) := by
  let ρs := MeasureTheory.wassersteinConvexComb s q ν
  have hw := MeasureTheory.dist_wassersteinConvexComb_left_sq_le hs q ν
  have htri1 : dist ρs p_t ≤ dist ρs q + dist q p_t := dist_triangle _ _ _
  have htri2 : dist q p_t ≤ dist ρs q + dist ρs p_t := by
    rw [dist_comm ρs q]
    exact dist_triangle _ _ _
  have habs_dist : |dist ρs p_t - dist q p_t| ≤ dist ρs q := abs_le.2 ⟨by linarith, by linarith⟩
  have hsqrt : dist ρs q ≤ Real.sqrt s * dist ν q := by
    calc dist ρs q = Real.sqrt (dist ρs q ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (s * dist ν q ^ 2) := Real.sqrt_le_sqrt hw
      _ = Real.sqrt s * dist ν q := by
          rw [Real.sqrt_mul hs.1, Real.sqrt_sq dist_nonneg]
  have hdq_le : dist ρs q ≤ dist ν q := by
    have : Real.sqrt s ≤ 1 := by
      calc Real.sqrt s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs.2
        _ = 1 := Real.sqrt_one
    nlinarith [dist_nonneg (x := ν) (y := q)]
  have hsum_nonneg : 0 ≤ (dist ρs p_t + dist q p_t) / 2 :=
    div_nonneg (add_nonneg dist_nonneg dist_nonneg) zero_le_two
  have hsum_le : (dist ρs p_t + dist q p_t) / 2 ≤ dist ν q + 2 * dist q p_t := by
    linarith [dist_nonneg (x := ν) (y := q), dist_nonneg (x := q) (y := p_t)]
  rw [sinkhornDiv_zero_eq, sinkhornDiv_zero_eq]
  have hfac : dist ρs p_t ^ 2 / 2 - dist q p_t ^ 2 / 2 =
      (dist ρs p_t - dist q p_t) * ((dist ρs p_t + dist q p_t) / 2) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
  have hprod : |dist ρs p_t - dist q p_t| * ((dist ρs p_t + dist q p_t) / 2) ≤
      (Real.sqrt s * dist ν q) * (dist ν q + 2 * dist q p_t) :=
    mul_le_mul (habs_dist.trans hsqrt) hsum_le hsum_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  nlinarith [Real.sqrt_nonneg s, dist_nonneg (x := ν) (y := q), dist_nonneg (x := q) (y := p_t)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma convexOn_half_norm_sq_sub_cTransformOn {K : Set E} (hK : IsCompact K)
    (hKne : K.Nonempty) {ψ : E → ℝ} (hψ_bdd : BddAbove (ψ '' K)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2 / 2 - cTransformOn K ψ x) := by
  have : Nonempty K := hKne.coe_sort
  obtain ⟨M, hM⟩ := hψ_bdd
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hid : ∀ x : E, ‖x‖ ^ 2 / 2 - cTransformOn K ψ x =
      ⨆ y : K, (⟪x, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) := by
    intro x
    have hbd_below : BddBelow (Set.range fun y : K ↦ ‖x - y.1‖ ^ 2 / 2 - ψ y.1) :=
      ⟨-M, Set.forall_mem_range.2 fun y ↦ by
        have : 0 ≤ ‖x - y.1‖ ^ 2 / 2 := by positivity
        linarith [hM (Set.mem_image_of_mem ψ y.2)]⟩
    have hbd_above : BddAbove (Set.range fun y : K ↦ ⟪x, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) := by
      refine ⟨‖x‖ * R + M, Set.forall_mem_range.2 fun y ↦ ?_⟩
      have hyR : ‖y.1‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR y.2
      have hcs : ⟪x, y.1⟫ ≤ ‖x‖ * R :=
        (real_inner_le_norm x y.1).trans (mul_le_mul_of_nonneg_left hyR (norm_nonneg _))
      have hsq : 0 ≤ ‖y.1‖ ^ 2 / 2 := by positivity
      linarith [hM (Set.mem_image_of_mem ψ y.2)]
    have hterm : ∀ y : K, ⟪x, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1) =
        ‖x‖ ^ 2 / 2 - (‖x - y.1‖ ^ 2 / 2 - ψ y.1) := fun y ↦ by
      rw [norm_sub_sq_real]; ring
    rw [cTransformOn_def]
    refine le_antisymm ?_ ?_
    · rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
      refine le_ciInf fun y ↦ ?_
      have hle := le_ciSup hbd_above y
      rw [hterm y] at hle
      linarith
    · refine ciSup_le fun y ↦ ?_
      rw [hterm y]
      exact sub_le_sub_left (ciInf_le hbd_below y) _
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [hid (a • x₁ + b • x₂), hid x₁, hid x₂]
  refine ciSup_le fun y ↦ ?_
  have hbd_above : ∀ z : E,
      BddAbove (Set.range fun y : K ↦ ⟪z, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) := fun z ↦ by
    refine ⟨‖z‖ * R + M, Set.forall_mem_range.2 fun y' ↦ ?_⟩
    have hyR : ‖y'.1‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR y'.2
    have hcs : ⟪z, y'.1⟫ ≤ ‖z‖ * R :=
      (real_inner_le_norm z y'.1).trans (mul_le_mul_of_nonneg_left hyR (norm_nonneg _))
    have hsq : 0 ≤ ‖y'.1‖ ^ 2 / 2 := by positivity
    linarith [hM (Set.mem_image_of_mem ψ y'.2)]
  have h1 := le_ciSup (hbd_above x₁) y
  have h2 := le_ciSup (hbd_above x₂) y
  have hlin : ⟪a • x₁ + b • x₂, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1) =
      a * (⟪x₁, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) +
        b * (⟪x₂, y.1⟫ - (‖y.1‖ ^ 2 / 2 - ψ y.1)) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have : ‖y.1‖ ^ 2 / 2 - ψ y.1 = (a + b) * (‖y.1‖ ^ 2 / 2 - ψ y.1) := by rw [hab, one_mul]
    linarith
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- **Santambrogio Proposition 7.17 (first variation of `½ W₂²` at `q`).**
If `q, p_t ∈ P₂(E)` are supported on the closures of bounded open convex domains `Ω_q, Ω_p ⊆ E`
with positive Lebesgue densities on `Ω_q` and `Ω_p`, and `(cTransformOn (closure Ω_p) ψ, ψ)` is a
quadratic Kantorovich dual maximizer pair for `(q, p_t)`, then `cTransformOn (closure Ω_p) ψ`
attains the directional first variation of `ρ ↦ sinkhornDiv 0 (measureOf ρ) (measureOf p_t)` at
`q` along every compactly supported perturbation in `TauCeti.WassersteinSpace 2 E`. -/
theorem isFirstVariationAt_half_w2_sq
    {Ω_q Ω_p : Set E} (hΩq_open : IsOpen Ω_q) (hΩq_bdd : Bornology.IsBounded Ω_q)
    (hΩq_conv : Convex ℝ Ω_q) (hΩp_open : IsOpen Ω_p) (hΩp_bdd : Bornology.IsBounded Ω_p)
    (_hΩp_conv : Convex ℝ Ω_p) {q p_t : TauCeti.WassersteinSpace 2 E}
    (hq_supp : (measureOf q) (closure Ω_q)ᶜ = 0)
    (hq_ac : measureOf q ≪ volume) {c_q : ℝ≥0} (hc_q : 0 < c_q)
    (hq_lo : ∀ᵐ x ∂volume, x ∈ Ω_q → (c_q : ℝ≥0∞) ≤ (measureOf q).rnDeriv volume x)
    (hp_supp : (measureOf p_t) (closure Ω_p)ᶜ = 0)
    (_hp_ac : measureOf p_t ≪ volume) {c_p : ℝ≥0} (hc_p : 0 < c_p)
    (hp_lo : ∀ᵐ x ∂volume, x ∈ Ω_p → (c_p : ℝ≥0∞) ≤ (measureOf p_t).rnDeriv volume x)
    {ψ : E → ℝ} (hψ_bdd : BddAbove (ψ '' closure Ω_p)) (hψ_int : Integrable ψ (measureOf p_t))
    (hmax : ∫ x, cTransformOn (closure Ω_p) ψ x ∂measureOf q + ∫ y, ψ y ∂measureOf p_t =
      (TauCeti.transportCost (quadCost E) (measureOf q) (measureOf p_t)).toReal) :
    IsFirstVariationAt (fun ρ ↦ sinkhornDiv 0 (measureOf ρ) (measureOf p_t)) q
      (cTransformOn (closure Ω_p) ψ) := by
  classical
  let Kq : Set E := closure Ω_q
  let Kp : Set E := closure Ω_p
  let Φ : E → ℝ := cTransformOn Kp ψ
  have hKq : IsCompact Kq := isCompact_closure_of_isBounded hΩq_bdd
  have hKp : IsCompact Kp := isCompact_closure_of_isBounded hΩp_bdd
  have hKq_ne : Kq.Nonempty := nonempty_of_measure_compl_eq_zero hq_supp
  have hKp_ne : Kp.Nonempty := nonempty_of_measure_compl_eq_zero hp_supp
  have hΦ_cont : Continuous Φ := continuous_cTransformOn hKp hKp_ne hψ_bdd
  have hΦ_int_q : Integrable Φ (measureOf q) :=
    integrable_of_continuousOn_support hKq hq_supp hΦ_cont
  rw [isFirstVariationAt_def]
  intro ν hνK
  let Kν_supp : Set E := (measureOf ν).support
  have hν_supp : (measureOf ν) Kν_suppᶜ = 0 := Measure.measure_compl_support (μ := measureOf ν)
  have hΦ_int_ν : Integrable Φ (measureOf ν) :=
    integrable_of_continuousOn_support hνK hν_supp hΦ_cont
  refine ⟨hΦ_int_ν, hΦ_int_q, ?_⟩
  let K₀ : Set E := Kq ∪ Kν_supp
  have hK₀ : IsCompact K₀ := hKq.union hνK
  have hK₀_ne : K₀.Nonempty := hKq_ne.mono Set.subset_union_left
  let ρ : ℝ → TauCeti.WassersteinSpace 2 E := fun s ↦ MeasureTheory.wassersteinConvexComb s q ν
  let F : ℝ → ℝ := fun s ↦ sinkhornDiv 0 (measureOf (ρ s)) (measureOf p_t)
  let D : ℝ := ∫ x, Φ x ∂measureOf ν - ∫ x, Φ x ∂measureOf q
  have hF0 : F 0 = (TauCeti.transportCost (quadCost E) (measureOf q) (measureOf p_t)).toReal := by
    dsimp only [F, ρ]
    rw [MeasureTheory.wassersteinConvexComb_zero, sinkhornDiv_zero_eq_toReal_transportCost]
  have hρ_supp : ∀ s ∈ Set.Icc (0 : ℝ) 1, (measureOf (ρ s)) K₀ᶜ = 0 := by
    intro s hs
    have hmeas : measureOf (ρ s) =
        ENNReal.ofReal (1 - s) • measureOf q + ENNReal.ofReal s • measureOf ν := by
      dsimp only [ρ]
      rw [measureOf_def, measureOf_def, measureOf_def]
      exact MeasureTheory.wassersteinConvexComb_toMeasure_of_mem_Icc hs q ν
    rw [hmeas, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hq0 : (measureOf q) K₀ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_left) hq_supp
    have hν0 : (measureOf ν) K₀ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_right) hν_supp
    rw [hq0, hν0, mul_zero, mul_zero, add_zero]
  have hρ_int : ∀ (s : ℝ) (_hs : s ∈ Set.Icc (0 : ℝ) 1) {f : E → ℝ}, Continuous f →
      ∫ x, f x ∂measureOf (ρ s) =
        (1 - s) * ∫ x, f x ∂measureOf q + s * ∫ x, f x ∂measureOf ν := by
    intro _ hs f hf
    have hq_int_f : Integrable f (q : Measure E) := by
      rw [← measureOf_def]
      exact integrable_of_continuousOn_support hKq hq_supp hf
    have hν_int_f : Integrable f (ν : Measure E) := by
      rw [← measureOf_def]
      exact integrable_of_continuousOn_support hνK hν_supp hf
    dsimp only [ρ]
    rw [measureOf_def, measureOf_def, measureOf_def]
    exact MeasureTheory.integral_wassersteinConvexComb hs hq_int_f hν_int_f
  have hF_lower : ∀ s ∈ Set.Icc (0 : ℝ) 1, F 0 + s * D ≤ F s := by
    intro s hs
    have hFs : F s =
        (TauCeti.transportCost (quadCost E) (measureOf (ρ s)) (measureOf p_t)).toReal :=
      sinkhornDiv_zero_eq_toReal_transportCost (ρ s) p_t
    have hwd := weakDuality_on_supports hK₀ hKp (hρ_supp s hs) hp_supp
      (integrable_of_continuousOn_support hK₀ (hρ_supp s hs) hΦ_cont) hψ_int
      (fun x _ y hy ↦ cTransformOn_add_le hψ_bdd x hy)
    have hlin := hρ_int s hs hΦ_cont
    dsimp only [D, Φ] at hlin ⊢
    linarith
  obtain ⟨x₀, hx₀⟩ := hKq_ne
  have hx₀K₀ : x₀ ∈ K₀ := Set.subset_union_left hx₀
  obtain ⟨R₀, hR₀⟩ := (hK₀.union hKp).isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hK₀Kp_ball : K₀ ∪ Kp ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  have hK₀_ball : K₀ ⊆ closedBall (0 : E) R := Set.subset_union_left.trans hK₀Kp_ball
  have hKp_ball : Kp ⊆ closedBall (0 : E) R := Set.subset_union_right.trans hK₀Kp_ball
  have hex_pot : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ∃ (Φs ψs : E → ℝ),
        Continuous Φs ∧
        Φs x₀ = Φ x₀ ∧
        (∀ x₁ ∈ K₀, ∀ x₂ ∈ K₀, |Φs x₁ - Φs x₂| ≤ 2 * R * dist x₁ x₂) ∧
        (∀ x ∈ K₀, |Φs x| ≤ |Φ x₀| + 2 * R * (2 * R)) ∧
        (∀ x ∈ K₀, ∀ y ∈ Kp, Φs x + ψs y ≤ ‖x - y‖ ^ 2 / 2) ∧
        (∀ y ∈ Kp, ψs y = cTransformOn K₀ Φs y) ∧
        ∫ x, Φs x ∂measureOf (ρ s) + ∫ y, ψs y ∂measureOf p_t = F s ∧
        (F s - F 0) / s ≤ ∫ x, Φs x ∂measureOf ν - ∫ x, Φs x ∂measureOf q := by
    intro s hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
    obtain ⟨ψ₀, hψ₀_bdd, hΦ₀_int, hψ₀_int, _, hmax₀⟩ :=
      exists_cTransformOn_dualMax hK₀ hKp (hρ_supp s hs_icc) hp_supp
    set c_s : ℝ := cTransformOn Kp ψ₀ x₀ - Φ x₀
    let ψ₁ : E → ℝ := fun y ↦ ψ₀ y + c_s
    have hψ₁_bdd : BddAbove (ψ₁ '' Kp) := by
      obtain ⟨M, hM⟩ := hψ₀_bdd
      refine ⟨M + c_s, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      linarith [hM (Set.mem_image_of_mem ψ₀ hy)]
    let Φs : E → ℝ := cTransformOn Kp ψ₁
    have hΦs_eq : ∀ x : E, Φs x = cTransformOn Kp ψ₀ x - c_s :=
      cTransformOn_add_const hKp_ne hψ₀_bdd c_s
    have hΦs_x₀ : Φs x₀ = Φ x₀ := by
      rw [hΦs_eq x₀]; dsimp only [c_s]; ring
    have hΦs_cont : Continuous Φs := continuous_cTransformOn hKp hKp_ne hψ₁_bdd
    obtain ⟨hΦs_bdd_K₀, _, hψ₁_le_ψ₂, _⟩ :=
      double_cTransformOn_props hK₀ hKp hK₀_ne hKp_ne hψ₁_bdd
    let ψs : E → ℝ := cTransformOn K₀ Φs
    have hψs_cont : Continuous ψs := continuous_cTransformOn hK₀ hK₀_ne hΦs_bdd_K₀
    have hΦs_int_ρ : Integrable Φs (measureOf (ρ s)) :=
      integrable_of_continuousOn_support hK₀ (hρ_supp s hs_icc) hΦs_cont
    have hψs_int_p : Integrable ψs (measureOf p_t) :=
      integrable_of_continuousOn_support hKp hp_supp hψs_cont
    have hfeas_s : ∀ x ∈ K₀, ∀ y ∈ Kp, Φs x + ψs y ≤ ‖x - y‖ ^ 2 / 2 := by
      intro x hx y _
      have h := cTransformOn_add_le hΦs_bdd_K₀ y hx
      dsimp only [ψs]
      rw [norm_sub_rev] at h
      linarith
    have hmax_s : ∫ x, Φs x ∂measureOf (ρ s) + ∫ y, ψs y ∂measureOf p_t = F s := by
      have hFs : F s =
          (TauCeti.transportCost (quadCost E) (measureOf (ρ s)) (measureOf p_t)).toReal :=
        sinkhornDiv_zero_eq_toReal_transportCost (ρ s) p_t
      have hle := weakDuality_on_supports hK₀ hKp
        (hρ_supp s hs_icc) hp_supp hΦs_int_ρ hψs_int_p hfeas_s
      have hψ₁_int : Integrable ψ₁ (measureOf p_t) := hψ₀_int.add (integrable_const c_s)
      have hshift_eq : ∫ x, Φs x ∂measureOf (ρ s) + ∫ y, ψ₁ y ∂measureOf p_t = F s := by
        have h1 : ∫ x, Φs x ∂measureOf (ρ s) =
            ∫ x, cTransformOn Kp ψ₀ x ∂measureOf (ρ s) - c_s := by
          simp_rw [hΦs_eq]
          rw [integral_sub hΦ₀_int (integrable_const c_s), integral_const, probReal_univ, one_smul]
        have h2 : ∫ y, ψ₁ y ∂measureOf p_t = ∫ y, ψ₀ y ∂measureOf p_t + c_s := by
          dsimp only [ψ₁]
          rw [integral_add hψ₀_int (integrable_const c_s), integral_const, probReal_univ, one_smul]
        linarith
      have hmono : ∫ y, ψ₁ y ∂measureOf p_t ≤ ∫ y, ψs y ∂measureOf p_t := by
        refine integral_mono_ae hψ₁_int hψs_int_p ?_
        filter_upwards [ae_mem_of_measure_compl_eq_zero hp_supp] with y hy
        exact hψ₁_le_ψ₂ y hy
      linarith
    have hwd0 := weakDuality_on_supports hK₀ hKp (hρ_supp 0 (left_mem_Icc.2 zero_le_one)) hp_supp
      (integrable_of_continuousOn_support hK₀ (hρ_supp 0 (left_mem_Icc.2 zero_le_one)) hΦs_cont)
      hψs_int_p hfeas_s
    have hρ0 : ρ 0 = q := MeasureTheory.wassersteinConvexComb_zero q ν
    have hlin_s := hρ_int s hs_icc hΦs_cont
    have hdiff_le : F s - F 0 ≤ s * (∫ x, Φs x ∂measureOf ν - ∫ x, Φs x ∂measureOf q) := by
      rw [hρ0] at hwd0
      linarith
    refine ⟨Φs, ψs, hΦs_cont, hΦs_x₀,
      fun x₁ hx₁ x₂ hx₂ ↦ cTransformOn_sub_le_on_ball hKp_ne hψ₁_bdd hR_nonneg hKp_ball
        (hK₀_ball hx₁) (hK₀_ball hx₂),
      fun x hx ↦ ?_, hfeas_s, fun _ _ ↦ rfl, hmax_s, (div_le_iff₀ hs.1).2 (by linarith)⟩
    have hlip := cTransformOn_sub_le_on_ball hKp_ne hψ₁_bdd hR_nonneg hKp_ball
      (hK₀_ball hx) (hK₀_ball hx₀K₀)
    change |Φs x - Φs x₀| ≤ 2 * R * dist x x₀ at hlip
    rw [hΦs_x₀] at hlip
    have hdist_le : dist x x₀ ≤ 2 * R := by
      have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hK₀_ball hx
      have hx₀R : ‖x₀‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hK₀_ball hx₀K₀
      calc dist x x₀ = ‖x - x₀‖ := dist_eq_norm x x₀
        _ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
        _ ≤ R + R := add_le_add hxR hx₀R
        _ = 2 * R := by ring
    have habs_x : |Φs x| ≤ |Φ x₀| + |Φs x - Φ x₀| := by
      simpa [sub_add_cancel] using abs_add_le (Φ x₀) (Φs x - Φ x₀)
    have hmul : 2 * R * dist x x₀ ≤ 2 * R * (2 * R) :=
      mul_le_mul_of_nonneg_left hdist_le (by positivity)
    linarith
  choose Φ_fam ψ_fam hΦ_cont_fam hΦ_x₀ hΦ_lip hΦ_bdd hΦ_feas hψ_def hΦ_max hΦ_upper using hex_pot
  let G : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Ioc (0 : ℝ) 1 then
      ∫ x, Φ_fam s hs x ∂measureOf ν - ∫ x, Φ_fam s hs x ∂measureOf q
    else D
  have hG_tendsto : Tendsto G (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 D) := by
    refine tendsto_of_seq_tendsto fun s_raw hs_raw ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs_raw.eventually_mem self_mem_nhdsWithin)
    let s : ℕ → ℝ := fun k ↦ s_raw (k + N)
    have hs_mem : ∀ k, s k ∈ Set.Ioc (0 : ℝ) 1 := fun k ↦ hN (k + N) (Nat.le_add_left N k)
    have hs_lim : Tendsto s atTop (𝓝 0) :=
      (tendsto_nhdsWithin_iff.1 hs_raw).1.comp (tendsto_add_atTop_nat N)
    suffices h_shift : Tendsto (fun k ↦ G (s k)) atTop (𝓝 D) by
      exact (tendsto_add_atTop_iff_nat N).1 h_shift
    refine tendsto_of_subseq_tendsto fun α hα ↦ ?_
    have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀
    let B : ℝ := |Φ x₀| + 2 * R * (2 * R)
    let f_seq : ℕ → (K₀ →ᵇ ℝ) := fun k ↦
      ⟨⟨fun x : K₀ ↦ Φ_fam (s (α k)) (hs_mem (α k)) x.1,
        (hΦ_cont_fam (s (α k)) (hs_mem (α k))).comp continuous_subtype_val⟩,
        2 * B, fun x y ↦ by
          rw [Real.dist_eq]
          have h1 := hΦ_bdd (s (α k)) (hs_mem (α k)) x.1 x.2
          have h2 := hΦ_bdd (s (α k)) (hs_mem (α k)) y.1 y.2
          have htri := abs_sub (Φ_fam (s (α k)) (hs_mem (α k)) x.1)
            (Φ_fam (s (α k)) (hs_mem (α k)) y.1)
          dsimp only [B] at h1 h2 ⊢
          linarith⟩
    let A : Set (K₀ →ᵇ ℝ) := Set.range f_seq
    have hA_compact : IsCompact (closure A) := by
      refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B) B) isCompact_Icc A ?_ ?_
      · intro f z hf
        rcases hf with ⟨k, rfl⟩
        exact abs_le.1 (hΦ_bdd (s (α k)) (hs_mem (α k)) z.1 z.2)
      · intro x
        rw [Metric.equicontinuousAt_iff]
        intro ε hε
        refine ⟨ε / (2 * R + 1), by positivity, ?_⟩
        rintro y hy ⟨_, ⟨k, rfl⟩⟩
        rw [Real.dist_eq]
        change |Φ_fam (s (α k)) (hs_mem (α k)) x.1 - Φ_fam (s (α k)) (hs_mem (α k)) y.1| < ε
        have hlip := hΦ_lip (s (α k)) (hs_mem (α k)) x.1 x.2 y.1 y.2
        have hle1 : 2 * R * dist x.1 y.1 ≤ (2 * R + 1) * dist y x := by
          have : (dist x.1 y.1 : ℝ) = dist y x := dist_comm x y
          rw [this]
          nlinarith [dist_nonneg (x := y) (y := x)]
        have hlt2 : (2 * R + 1) * dist y x < ε := by
          have := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * R + 1)).1 hy
          linarith
        linarith
    obtain ⟨f_lim, -, β, hβ_mono, hβ_lim⟩ :=
      hA_compact.isSeqCompact (fun k ↦ subset_closure ⟨k, rfl⟩)
    let Φ_lim : E → ℝ := fun x ↦ if hx : x ∈ K₀ then f_lim ⟨x, hx⟩ else 0
    let ψ_lim : E → ℝ := cTransformOn K₀ Φ_lim
    have hΦ_lim_cont : ContinuousOn Φ_lim K₀ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : K₀.domRestrict Φ_lim = fun x : K₀ ↦ f_lim x := funext fun x ↦ dite_eq_left x.2
      rw [hres]
      exact f_lim.continuous
    have hΦ_lim_bdd : BddAbove (Φ_lim '' K₀) := hK₀.bddAbove_image hΦ_lim_cont
    have hψ_lim_cont : Continuous ψ_lim := continuous_cTransformOn hK₀ hK₀_ne hΦ_lim_bdd
    have hψ_lim_int : Integrable ψ_lim (measureOf p_t) :=
      integrable_of_continuousOn_support hKp hp_supp hψ_lim_cont
    have hq_K₀ : (measureOf q) K₀ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_left) hq_supp
    have hν_K₀ : (measureOf ν) K₀ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_right) hν_supp
    have hΦ_lim_int_q : Integrable Φ_lim (measureOf q) := by
      obtain ⟨C, hC⟩ := hK₀.bddAbove_image hΦ_lim_cont.norm
      have haes : AEStronglyMeasurable Φ_lim (measureOf q) := by
        rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_of_measure_compl_eq_zero hq_K₀)]
        exact hΦ_lim_cont.aestronglyMeasurable hK₀.measurableSet
      refine Integrable.of_bound haes C ?_
      filter_upwards [ae_mem_of_measure_compl_eq_zero hq_supp] with x hx
      exact hC ⟨x, Set.subset_union_left hx, rfl⟩
    have hΦ_lim_int_ν : Integrable Φ_lim (measureOf ν) := by
      obtain ⟨C, hC⟩ := hK₀.bddAbove_image hΦ_lim_cont.norm
      have haes : AEStronglyMeasurable Φ_lim (measureOf ν) := by
        rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_of_measure_compl_eq_zero hν_K₀)]
        exact hΦ_lim_cont.aestronglyMeasurable hK₀.measurableSet
      refine Integrable.of_bound haes C ?_
      filter_upwards [ae_mem_of_measure_compl_eq_zero hν_supp] with x hx
      exact hC ⟨x, Set.subset_union_right hx, rfl⟩
    have hfeas_lim : ∀ x ∈ K₀, ∀ y ∈ Kp, Φ_lim x + ψ_lim y ≤ ‖x - y‖ ^ 2 / 2 := by
      intro x hx y _
      have h := cTransformOn_add_le hΦ_lim_bdd y hx
      dsimp only [ψ_lim]
      rw [norm_sub_rev] at h
      linarith
    have hq_diff_lim : Tendsto
        (fun k ↦ ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x ∂measureOf q)
        atTop (𝓝 (∫ x, Φ_lim x ∂measureOf q)) := by
      rw [Metric.tendsto_atTop] at hβ_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hβ_lim ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (integral_sub_le_of_sup_bound hq_K₀
        (integrable_of_continuousOn_support hKq hq_supp (hΦ_cont_fam _ _)) hΦ_lim_int_q
        dist_nonneg fun x hx ↦ ?_) (hN k hk)
      have hpt := BoundedContinuousFunction.dist_coe_le_dist (x := (⟨x, hx⟩ : K₀))
        (f := f_seq (β k)) (g := f_lim)
      simpa [f_seq, Φ_lim, dite_eq_left hx, Real.dist_eq] using hpt
    have hν_diff_lim : Tendsto
        (fun k ↦ ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x ∂measureOf ν)
        atTop (𝓝 (∫ x, Φ_lim x ∂measureOf ν)) := by
      rw [Metric.tendsto_atTop] at hβ_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hβ_lim ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (integral_sub_le_of_sup_bound hν_K₀
        (integrable_of_continuousOn_support hνK hν_supp (hΦ_cont_fam _ _)) hΦ_lim_int_ν
        dist_nonneg fun x hx ↦ ?_) (hN k hk)
      have hpt := BoundedContinuousFunction.dist_coe_le_dist (x := (⟨x, hx⟩ : K₀))
        (f := f_seq (β k)) (g := f_lim)
      simpa [f_seq, Φ_lim, dite_eq_left hx, Real.dist_eq] using hpt
    have hψ_diff_lim : Tendsto
        (fun k ↦ ∫ y, ψ_fam (s (α (β k))) (hs_mem (α (β k))) y ∂measureOf p_t)
        atTop (𝓝 (∫ y, ψ_lim y ∂measureOf p_t)) := by
      rw [Metric.tendsto_atTop] at hβ_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hβ_lim ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hψk_cont : Continuous (cTransformOn K₀ (Φ_fam (s (α (β k))) (hs_mem (α (β k))))) :=
        continuous_cTransformOn hK₀ hK₀_ne
          (hK₀.bddAbove_image (hΦ_cont_fam _ _).continuousOn)
      have hψk_int : Integrable (ψ_fam (s (α (β k))) (hs_mem (α (β k)))) (measureOf p_t) := by
        refine (integrable_of_continuousOn_support hKp hp_supp hψk_cont).congr ?_
        filter_upwards [ae_mem_of_measure_compl_eq_zero hp_supp] with y hy
        exact (hψ_def _ _ y hy).symm
      refine lt_of_le_of_lt (integral_sub_le_of_sup_bound hp_supp
        hψk_int hψ_lim_int dist_nonneg fun y hy ↦ ?_) (hN k hk)
      rw [hψ_def _ _ y hy]
      dsimp only [ψ_lim]
      refine cTransformOn_sub_le_of_uniform_bound hK₀_ne
        (hK₀.bddAbove_image (hΦ_cont_fam _ _).continuousOn) hΦ_lim_bdd dist_nonneg (fun x hx ↦ ?_) y
      have hpt := BoundedContinuousFunction.dist_coe_le_dist (x := (⟨x, hx⟩ : K₀))
        (f := f_seq (β k)) (g := f_lim)
      simpa [f_seq, Φ_lim, dite_eq_left hx, Real.dist_eq] using hpt
    have hmax_lim : ∫ x, Φ_lim x ∂measureOf q + ∫ y, ψ_lim y ∂measureOf p_t = F 0 := by
      have hle0 := weakDuality_on_supports hK₀ hKp hq_K₀ hp_supp hΦ_lim_int_q hψ_lim_int hfeas_lim
      have hs_sub : Tendsto (fun k ↦ s (α (β k))) atTop (𝓝 0) :=
        hs_lim.comp (hα.comp hβ_mono.tendsto_atTop)
      have hF_sub : Tendsto (fun k ↦ F (s (α (β k)))) atTop (𝓝 (F 0)) := by
        rw [Metric.tendsto_atTop] at hs_sub ⊢
        intro ε hε
        let Cw := dist ν q * (dist ν q + 2 * dist q p_t) + 1
        obtain ⟨N, hN⟩ := hs_sub (min 1 ((ε / Cw) ^ 2)) (by positivity)
        refine ⟨N, fun k hk ↦ ?_⟩
        have hsk := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_pos (hs_mem (α (β k))).1] at hsk
        have hsk_nn : 0 ≤ s (α (β k)) := le_of_lt (hs_mem (α (β k))).1
        have hsk_le1 : s (α (β k)) ≤ 1 := (hs_mem (α (β k))).2
        have hbound : |F (s (α (β k))) - F 0| ≤ Real.sqrt (s (α (β k))) * Cw := by
          dsimp only [F, ρ, Cw]
          rw [MeasureTheory.wassersteinConvexComb_zero]
          exact abs_sinkhornDiv_zero_convexComb_sub_le q ν p_t ⟨hsk_nn, hsk_le1⟩
        have hsqrt_lt : Real.sqrt (s (α (β k))) < ε / Cw := by
          calc Real.sqrt (s (α (β k))) < Real.sqrt ((ε / Cw) ^ 2) :=
                Real.sqrt_lt_sqrt hsk_nn (lt_of_lt_of_le hsk (min_le_right _ _))
            _ = ε / Cw := Real.sqrt_sq (by positivity)
        rw [Real.dist_eq]
        have hlt : Real.sqrt (s (α (β k))) * Cw < ε :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < Cw)).1 hsqrt_lt
        exact lt_of_le_of_lt hbound (by simpa only [Cw] using hlt)
      have hsum_lim : Tendsto
          (fun k ↦ ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x ∂measureOf (ρ (s (α (β k)))) +
            ∫ y, ψ_fam (s (α (β k))) (hs_mem (α (β k))) y ∂measureOf p_t)
          atTop (𝓝 (∫ x, Φ_lim x ∂measureOf q + ∫ y, ψ_lim y ∂measureOf p_t)) := by
        have h1 : Tendsto
            (fun k ↦ ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x ∂measureOf (ρ (s (α (β k)))))
            atTop (𝓝 (∫ x, Φ_lim x ∂measureOf q)) := by
          have hlin_k : ∀ k : ℕ,
              ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x ∂measureOf (ρ (s (α (β k)))) =
                (1 - s (α (β k))) * ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x ∂measureOf q +
                  s (α (β k)) * ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x ∂measureOf ν :=
            fun k ↦ hρ_int (s (α (β k))) (Set.Ioc_subset_Icc_self (hs_mem (α (β k))))
              (hΦ_cont_fam _ _)
          simp_rw [hlin_k]
          have hlim_comb := ((tendsto_const_nhds (x := (1 : ℝ)).sub hs_sub).mul hq_diff_lim).add
            (hs_sub.mul hν_diff_lim)
          simpa only [sub_zero, one_mul, zero_mul, add_zero] using hlim_comb
        exact h1.add hψ_diff_lim
      have hconst : (fun k ↦ ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x
            ∂measureOf (ρ (s (α (β k)))) +
          ∫ y, ψ_fam (s (α (β k))) (hs_mem (α (β k))) y ∂measureOf p_t) =
          fun k ↦ F (s (α (β k))) :=
        funext fun k ↦ hΦ_max _ _
      rw [hconst] at hsum_lim
      exact tendsto_nhds_unique hsum_lim hF_sub
    have hΦ_x₀_lim : Φ_lim x₀ = Φ x₀ := by
      have hpt : Tendsto (fun k ↦ f_seq (β k) ⟨x₀, hx₀K₀⟩) atTop (𝓝 (f_lim ⟨x₀, hx₀K₀⟩)) := by
        rw [Metric.tendsto_atTop] at hβ_lim ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hβ_lim ε hε
        exact ⟨N, fun k hk ↦
          lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist _) (hN k hk)⟩
      have hval : (fun k ↦ f_seq (β k) ⟨x₀, hx₀K₀⟩) = fun _ ↦ Φ x₀ :=
        funext fun k ↦ hΦ_x₀ _ _
      rw [hval] at hpt
      have heq := tendsto_nhds_unique hpt tendsto_const_nhds
      simpa [Φ_lim, dite_eq_left hx₀K₀] using heq
    obtain ⟨a, ha⟩ := kantorovichPotential_unique_continuous_on_support hΩq_open hΩq_bdd hΩq_conv
      hKp hq_supp hp_supp hq_ac hc_q hq_lo hΦ_lim_int_q hψ_lim_int
      (fun x hx y hy ↦ hfeas_lim x (Set.subset_union_left hx) y hy) (hmax_lim.trans hF0)
      (hΦ_lim_cont.mono Set.subset_union_left) hΦ_int_q hψ_int
      (fun x _ y hy ↦ cTransformOn_add_le hψ_bdd x hy) hmax hΦ_cont.continuousOn
    have ha0 : a = 0 := by
      have hx := ha hx₀
      linarith
    have hKq_eq : Kq.EqOn Φ_lim Φ := fun x hx ↦ by
      have := ha hx
      linarith
    have hfin' : TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (measureOf q) (measureOf p_t) ≠ ⊤ := by
      have hcost_eq : (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) = quadCost E :=
        funext fun z ↦ (quadCost_apply E z.1 z.2).symm
      rw [hcost_eq]
      exact transportCost_quad_ne_top_of_compact hKq hKp hq_supp hp_supp
    obtain ⟨uB, -, -, -, -, hBT, -, -⟩ :=
      TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hq_ac hfin'
    set T : E → E := ∇ fun x ↦ (uB x).toReal
    have hT_meas : Measurable T := TauCeti.measurable_gradient _
    have hT_law : HasLaw T (measureOf p_t) (measureOf q) := hBT.toHasLaw
    have hcost_eq : (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) = quadCost E :=
      funext fun z ↦ (quadCost_apply E z.1 z.2).symm
    have hT_opt : TauCeti.IsKantorovichOptimalTransportMap (quadCost E)
        (measureOf q) (measureOf p_t) T := by
      simpa only [hcost_eq] using hBT
    have hTx : ∀ᵐ x ∂measureOf q, T x ∈ Kp :=
      ae_of_ae_map hT_meas.aemeasurable
        (hT_law.map_eq.symm ▸ ae_mem_of_measure_compl_eq_zero hp_supp)
    have hT_cost_int : Integrable (fun x ↦ ‖x - T x‖ ^ 2 / 2) (measureOf q) := by
      obtain ⟨Mb, hMb⟩ := (hKq.prod hKp).bddAbove_image
        (by fun_prop : Continuous fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2).continuousOn
      refine Integrable.of_bound
        (((measurable_id.sub hT_meas).norm.pow_const 2).div_const 2).aestronglyMeasurable Mb ?_
      filter_upwards [ae_mem_of_measure_compl_eq_zero hq_supp, hTx] with x hx hxT
      rw [Real.norm_of_nonneg (by positivity)]
      exact hMb ⟨(x, T x), ⟨hx, hxT⟩, rfl⟩
    have hmp : MeasurePreserving T (measureOf q) (measureOf p_t) := hT_law.measurePreserving hT_meas
    have hψ_T : Integrable (fun x ↦ ψ (T x)) (measureOf q) :=
      hmp.integrable_comp_of_integrable hψ_int
    have hψ_lim_T : Integrable (fun x ↦ ψ_lim (T x)) (measureOf q) :=
      hmp.integrable_comp_of_integrable hψ_lim_int
    have hT_cost_eq : ∫ x, ‖x - T x‖ ^ 2 / 2 ∂measureOf q = F 0 := by
      have hopt_eq := hT_opt.transportMapCost_eq
      rw [TauCeti.transportMapCost_def] at hopt_eq
      rw [hF0, ← hopt_eq]
      simp_rw [quadCost_apply]
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
        hT_cost_int.aestronglyMeasurable
    have hcontact1 : ∀ᵐ x ∂measureOf q, Φ x + ψ (T x) = ‖x - T x‖ ^ 2 / 2 := by
      have hle_ae : ∀ᵐ x ∂measureOf q, 0 ≤ ‖x - T x‖ ^ 2 / 2 - (Φ x + ψ (T x)) := by
        filter_upwards [hTx] with x hxT
        linarith [cTransformOn_add_le hψ_bdd x hxT]
      have h0 : ∫ x, (‖x - T x‖ ^ 2 / 2 - (Φ x + ψ (T x))) ∂measureOf q = 0 := by
        have h1 : ∫ x, (Φ x + ψ (T x)) ∂measureOf q =
            ∫ x, Φ x ∂measureOf q + ∫ y, ψ y ∂measureOf p_t := by
          rw [integral_add hΦ_int_q hψ_T]
          congr 1
          exact (integral_map hT_meas.aemeasurable
            (hT_law.map_eq.symm ▸ hψ_int.aestronglyMeasurable)).symm.trans (by rw [hT_law.map_eq])
        have hsub1 : ∫ x, (‖x - T x‖ ^ 2 / 2 - (Φ x + ψ (T x))) ∂measureOf q =
            ∫ x, ‖x - T x‖ ^ 2 / 2 ∂measureOf q - ∫ x, (Φ x + ψ (T x)) ∂measureOf q :=
          integral_sub hT_cost_int (hΦ_int_q.add hψ_T)
        rw [hsub1, hT_cost_eq, h1, hmax, hF0, sub_self]
      exact (integral_eq_zero_iff_of_nonneg_ae hle_ae
        (hT_cost_int.sub (hΦ_int_q.add hψ_T))).1 h0 |>.mono fun x hx ↦ by
          dsimp only at hx; rw [Pi.zero_apply] at hx; linarith
    have hcontact2 : ∀ᵐ x ∂measureOf q, Φ_lim x + ψ_lim (T x) = ‖x - T x‖ ^ 2 / 2 := by
      have hle_ae : ∀ᵐ x ∂measureOf q, 0 ≤ ‖x - T x‖ ^ 2 / 2 - (Φ_lim x + ψ_lim (T x)) := by
        filter_upwards [ae_mem_of_measure_compl_eq_zero hq_supp, hTx] with x hx hxT
        linarith [hfeas_lim x (Set.subset_union_left hx) (T x) hxT]
      have h0 : ∫ x, (‖x - T x‖ ^ 2 / 2 - (Φ_lim x + ψ_lim (T x))) ∂measureOf q = 0 := by
        have h1 : ∫ x, (Φ_lim x + ψ_lim (T x)) ∂measureOf q =
            ∫ x, Φ_lim x ∂measureOf q + ∫ y, ψ_lim y ∂measureOf p_t := by
          rw [integral_add hΦ_lim_int_q hψ_lim_T]
          congr 1
          exact (integral_map hT_meas.aemeasurable
            (hT_law.map_eq.symm ▸ hψ_lim_int.aestronglyMeasurable)).symm.trans
            (by rw [hT_law.map_eq])
        have hsub2 : ∫ x, (‖x - T x‖ ^ 2 / 2 - (Φ_lim x + ψ_lim (T x))) ∂measureOf q =
            ∫ x, ‖x - T x‖ ^ 2 / 2 ∂measureOf q - ∫ x, (Φ_lim x + ψ_lim (T x)) ∂measureOf q :=
          integral_sub hT_cost_int (hΦ_lim_int_q.add hψ_lim_T)
        rw [hsub2, hT_cost_eq, h1, hmax_lim, sub_self]
      exact (integral_eq_zero_iff_of_nonneg_ae hle_ae
        (hT_cost_int.sub (hΦ_lim_int_q.add hψ_lim_T))).1 h0 |>.mono fun x hx ↦ by
          dsimp only at hx; rw [Pi.zero_apply] at hx; linarith
    have hψ_ae : ψ_lim =ᵐ[measureOf p_t] ψ := by
      have habs_int : Integrable (fun y ↦ |ψ_lim y - ψ y|) (measureOf p_t) :=
        (hψ_lim_int.sub hψ_int).norm
      have h0 : ∫ y, |ψ_lim y - ψ y| ∂measureOf p_t = 0 := by
        rw [← hT_law.map_eq, integral_map hT_meas.aemeasurable
          (hT_law.map_eq.symm ▸ habs_int.aestronglyMeasurable)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_mem_of_measure_compl_eq_zero hq_supp, hcontact1, hcontact2] with
          x hx hc1 hc2
        have hΦx : Φ_lim x = Φ x := hKq_eq hx
        have hψx : ψ_lim (T x) = ψ (T x) := by linarith
        simp [hψx]
      exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) habs_int).1 h0
        |>.mono fun y hy ↦ sub_eq_zero.1 (abs_eq_zero.1 hy)
    have hKq_ne : Kq.Nonempty := nonempty_of_measure_compl_eq_zero hq_supp
    have : Nonempty Kq := hKq_ne.coe_sort
    let ψ_can : E → ℝ := cTransformOn Kq Φ
    have hΦ_bdd_Kq : BddAbove (Φ '' Kq) := hKq.bddAbove_image hΦ_cont.continuousOn
    have hψ_can_cont : Continuous ψ_can := continuous_cTransformOn hKq hKq_ne hΦ_bdd_Kq
    have hψ_can_le : ∀ y ∈ Kp, ψ y ≤ ψ_can y := fun y hy ↦ by
      dsimp only [ψ_can]; rw [cTransformOn_def]
      refine le_ciInf fun x : Kq ↦ ?_
      have hle := cTransformOn_add_le hψ_bdd x.1 hy
      rw [norm_sub_rev] at hle
      linarith
    have hψ_can_int : Integrable ψ_can (measureOf p_t) :=
      integrable_of_continuousOn_support hKp hp_supp hψ_can_cont
    have hψ_can_ae : ψ_can =ᵐ[measureOf p_t] ψ := by
      have hfeas_c : ∀ x ∈ Kq, ∀ y ∈ Kp, Φ x + ψ_can y ≤ ‖x - y‖ ^ 2 / 2 := fun x hx y _ ↦ by
        have h := cTransformOn_add_le hΦ_bdd_Kq y hx
        rw [norm_sub_rev] at h
        linarith
      have hwd_c := weakDuality_on_supports hKq hKp hq_supp hp_supp hΦ_int_q hψ_can_int hfeas_c
      have hmono_c : ∫ y, ψ y ∂measureOf p_t ≤ ∫ y, ψ_can y ∂measureOf p_t := by
        refine integral_mono_ae hψ_int hψ_can_int ?_
        filter_upwards [ae_mem_of_measure_compl_eq_zero hp_supp] with y hy
        exact hψ_can_le y hy
      have h0 : ∫ y, (ψ_can y - ψ y) ∂measureOf p_t = 0 := by
        rw [integral_sub hψ_can_int hψ_int]
        linarith
      have hnn : ∀ᵐ y ∂measureOf p_t, 0 ≤ ψ_can y - ψ y := by
        filter_upwards [ae_mem_of_measure_compl_eq_zero hp_supp] with y hy
        exact sub_nonneg.2 (hψ_can_le y hy)
      exact (integral_eq_zero_iff_of_nonneg_ae hnn (hψ_can_int.sub hψ_int)).1 h0 |>.mono fun y hy ↦
        sub_eq_zero.1 hy
    have hKp_eq : Kp.EqOn ψ_lim ψ_can :=
      eqOn_closure_of_ae_eq hΩp_open hc_p hp_lo hψ_lim_cont.continuousOn hψ_can_cont.continuousOn
        (hψ_ae.trans hψ_can_ae.symm)
    have hΦ_lim_le : ∀ x ∈ K₀, Φ_lim x ≤ Φ x := fun x hx ↦ by
      have : Nonempty Kp := hKp_ne.coe_sort
      dsimp only [Φ]
      rw [cTransformOn_def]
      refine le_ciInf fun y : Kp ↦ ?_
      have hf := hfeas_lim x hx y.1 y.2
      have heq := hKp_eq y.2
      have hle := hψ_can_le y.1 y.2
      linarith
    have hD_lim_le : ∫ x, Φ_lim x ∂measureOf ν - ∫ x, Φ_lim x ∂measureOf q ≤ D := by
      have hq_eq_int : ∫ x, Φ_lim x ∂measureOf q = ∫ x, Φ x ∂measureOf q := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_of_measure_compl_eq_zero hq_supp] with x hx
        exact hKq_eq hx
      have hν_le_int : ∫ x, Φ_lim x ∂measureOf ν ≤ ∫ x, Φ x ∂measureOf ν := by
        refine integral_mono_ae hΦ_lim_int_ν hΦ_int_ν ?_
        filter_upwards [ae_mem_of_measure_compl_eq_zero hν_K₀] with x hx
        exact hΦ_lim_le x hx
      dsimp only [D]
      linarith
    have hG_sub_lim : Tendsto (fun k ↦ G (s (α (β k)))) atTop
        (𝓝 (∫ x, Φ_lim x ∂measureOf ν - ∫ x, Φ_lim x ∂measureOf q)) := by
      have hEq : (fun k ↦ G (s (α (β k)))) =
          fun k ↦ ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x ∂measureOf ν -
            ∫ x, Φ_fam (s (α (β k))) (hs_mem (α (β k))) x ∂measureOf q :=
        funext fun k ↦ dite_eq_left (hs_mem (α (β k)))
      rw [hEq]
      exact hν_diff_lim.sub hq_diff_lim
    -- Combine upper bound `G → ∫ Φ_lim dν - ∫ Φ_lim dq ≤ D` with lower bound `D ≤ G`
    have hD_le_G : ∀ k : ℕ, D ≤ G (s (α (β k))) := fun k ↦ by
      have hk := hs_mem (α (β k))
      have hEq : G (s (α (β k))) =
          ∫ x, Φ_fam (s (α (β k))) hk x ∂measureOf ν -
            ∫ x, Φ_fam (s (α (β k))) hk x ∂measureOf q := dite_eq_left hk
      rw [hEq]
      have hlo' : D ≤ (F (s (α (β k))) - F 0) / s (α (β k)) := by
        rw [le_div_iff₀ hk.1]
        linarith [hF_lower (s (α (β k))) (Set.Ioc_subset_Icc_self hk)]
      exact hlo'.trans (hΦ_upper (s (α (β k))) hk)
    have hlim_eq_D : ∫ x, Φ_lim x ∂measureOf ν - ∫ x, Φ_lim x ∂measureOf q = D :=
      le_antisymm hD_lim_le (ge_of_tendsto hG_sub_lim (Eventually.of_forall hD_le_G))
    rw [hlim_eq_D] at hG_sub_lim
    exact ⟨β, hG_sub_lim⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Set.Icc (0 : ℝ) 1 \ {0} = Set.Ioc (0 : ℝ) 1 := by
    ext x; simp [lt_iff_le_and_ne, ne_comm]
  rw [hdiff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG_tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, sub_zero, le_div_iff₀ hs.1]
    linarith [hF_lower s (Set.Ioc_subset_Icc_self hs)]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hEq : G s = ∫ x, Φ_fam s hs x ∂measureOf ν - ∫ x, Φ_fam s hs x ∂measureOf q :=
      dite_eq_left hs
    rw [slope_def_field, sub_zero, hEq]
    exact hΦ_upper s hs

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_half_norm_sq (y : E) :
    HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2 / 2) (innerSL ℝ y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : E ↦ ‖y + h‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2 - innerSL ℝ y h) =
      fun h : E ↦ ‖h‖ ^ 2 / 2 := by
    ext h
    rw [norm_add_sq_real, innerSL_apply_apply]
    ring
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : (0 : ℝ) < 2 * c)] with h hh
  rw [mem_ball, dist_zero_right] at hh
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : ‖h‖ ^ 2 ≤ (2 * c) * ‖h‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_half_norm_sq (y : E) :
    gradient (fun x : E ↦ ‖x‖ ^ 2 / 2) y = y := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, (hasFDerivAt_half_norm_sq y).fderiv]
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- **Zero-temperature drifting field as Brenier displacement** (`maintext.tex`, Section 3.5,
lines 395–413): for `q, p_t ∈ P₂(E)` supported on the closures of bounded open convex domains
`Ω_q, Ω_p ⊆ E` with positive Lebesgue densities, there exists a finite convex function
`u : E → ℝ` whose gradient `gradient u` is a quadratic Kantorovich optimal transport map from
`measureOf q` to `measureOf p_t` and satisfies `driftField 0 p_t q y = gradient u y - y` for
`measureOf q`-almost every `y`. -/
theorem exists_convex_potential_driftField_zero
    {Ω_q Ω_p : Set E} (hΩq_open : IsOpen Ω_q) (hΩq_bdd : Bornology.IsBounded Ω_q)
    (hΩq_conv : Convex ℝ Ω_q) (hΩp_open : IsOpen Ω_p) (hΩp_bdd : Bornology.IsBounded Ω_p)
    (hΩp_conv : Convex ℝ Ω_p) {q p_t : TauCeti.WassersteinSpace 2 E}
    (hq_supp : (measureOf q) (closure Ω_q)ᶜ = 0)
    (hq_ac : measureOf q ≪ volume) {c_q : ℝ≥0} (hc_q : 0 < c_q)
    (hq_lo : ∀ᵐ x ∂volume, x ∈ Ω_q → (c_q : ℝ≥0∞) ≤ (measureOf q).rnDeriv volume x)
    (hp_supp : (measureOf p_t) (closure Ω_p)ᶜ = 0)
    (hp_ac : measureOf p_t ≪ volume) {c_p : ℝ≥0} (hc_p : 0 < c_p)
    (hp_lo : ∀ᵐ x ∂volume, x ∈ Ω_p → (c_p : ℝ≥0∞) ≤ (measureOf p_t).rnDeriv volume x) :
    ∃ u : E → ℝ,
      ConvexOn ℝ Set.univ u ∧
      HasLaw (gradient u) (measureOf p_t) (measureOf q) ∧
      TauCeti.IsKantorovichOptimalTransportMap (quadCost E)
        (measureOf q) (measureOf p_t) (gradient u) ∧
      ∀ᵐ y ∂measureOf q, driftField 0 p_t q y = gradient u y - y := by
  let Kq : Set E := closure Ω_q
  let Kp : Set E := closure Ω_p
  have hKq : IsCompact Kq := isCompact_closure_of_isBounded hΩq_bdd
  have hKp : IsCompact Kp := isCompact_closure_of_isBounded hΩp_bdd
  have hKp_ne : Kp.Nonempty := nonempty_of_measure_compl_eq_zero hp_supp
  obtain ⟨ψ, hψ_bdd, hΦ_int_q, hψ_int, _, hmax⟩ :=
    exists_cTransformOn_dualMax hKq hKp hq_supp hp_supp
  let Φ : E → ℝ := cTransformOn Kp ψ
  have hfv : IsFirstVariationAt (fun ρ ↦ sinkhornDiv 0 (measureOf ρ) (measureOf p_t)) q Φ :=
    isFirstVariationAt_half_w2_sq hΩq_open hΩq_bdd hΩq_conv hΩp_open hΩp_bdd hΩp_conv
      hq_supp hq_ac hc_q hq_lo hp_supp hp_ac hc_p hp_lo hψ_bdd hψ_int hmax
  let u : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 - Φ x
  have hu_conv : ConvexOn ℝ Set.univ u := convexOn_half_norm_sq_sub_cTransformOn hKp hKp_ne hψ_bdd
  have hu_epi : Convex ℝ {p : E × ℝ | (u p.1 : EReal) ≤ p.2} := by
    simpa only [u, EReal.coe_le_coe_iff, mem_univ, true_and] using hu_conv.convex_epigraph
  have hu_diff_vol : ∀ᵐ y ∂volume, DifferentiableAt ℝ u y := by
    filter_upwards [TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume)
      hu_epi (fun _ ↦ EReal.coe_ne_bot _)] with y hy
    have hdy := (hy (EReal.coe_ne_top _)).2
    have hfun : (fun x' ↦ ((u x' : EReal)).toReal) = u := funext fun _ ↦ rfl
    rwa [hfun] at hdy
  have hu_diff_q : ∀ᵐ y ∂measureOf q, DifferentiableAt ℝ u y := hq_ac.ae_le hu_diff_vol
  have hfin' : TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (measureOf q) (measureOf p_t) ≠ ⊤ := by
    have hcost_eq : (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) = quadCost E :=
      funext fun z ↦ (quadCost_apply E z.1 z.2).symm
    rw [hcost_eq]
    exact transportCost_quad_ne_top_of_compact hKq hKp hq_supp hp_supp
  obtain ⟨uB, -, -, -, -, hBT, -, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hq_ac hfin'
  set T : E → E := ∇ fun x ↦ (uB x).toReal
  have hT_meas : Measurable T := TauCeti.measurable_gradient _
  have hT_law : HasLaw T (measureOf p_t) (measureOf q) := hBT.toHasLaw
  have hcost_eq : (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) = quadCost E :=
    funext fun z ↦ (quadCost_apply E z.1 z.2).symm
  have hT_opt : TauCeti.IsKantorovichOptimalTransportMap (quadCost E)
      (measureOf q) (measureOf p_t) T := by
    simpa only [hcost_eq] using hBT
  have hTx : ∀ᵐ x ∂measureOf q, T x ∈ Kp :=
    ae_of_ae_map hT_meas.aemeasurable
      (hT_law.map_eq.symm ▸ ae_mem_of_measure_compl_eq_zero hp_supp)
  have hT_cost_int : Integrable (fun x ↦ ‖x - T x‖ ^ 2 / 2) (measureOf q) := by
    obtain ⟨Mb, hMb⟩ := (hKq.prod hKp).bddAbove_image
      (by fun_prop : Continuous fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2).continuousOn
    refine Integrable.of_bound
      (((measurable_id.sub hT_meas).norm.pow_const 2).div_const 2).aestronglyMeasurable Mb ?_
    filter_upwards [ae_mem_of_measure_compl_eq_zero hq_supp, hTx] with x hx hxT
    rw [Real.norm_of_nonneg (by positivity)]
    exact hMb ⟨(x, T x), ⟨hx, hxT⟩, rfl⟩
  have hmp : MeasurePreserving T (measureOf q) (measureOf p_t) := hT_law.measurePreserving hT_meas
  have hψ_T : Integrable (fun x ↦ ψ (T x)) (measureOf q) :=
    hmp.integrable_comp_of_integrable hψ_int
  have hcontact : ∀ᵐ x ∂measureOf q, Φ x + ψ (T x) = ‖x - T x‖ ^ 2 / 2 := by
    have hle_ae : ∀ᵐ x ∂measureOf q, 0 ≤ ‖x - T x‖ ^ 2 / 2 - (Φ x + ψ (T x)) := by
      filter_upwards [hTx] with x hxT
      linarith [cTransformOn_add_le hψ_bdd x hxT]
    have h0 : ∫ x, (‖x - T x‖ ^ 2 / 2 - (Φ x + ψ (T x))) ∂measureOf q = 0 := by
      have h1 : ∫ x, (Φ x + ψ (T x)) ∂measureOf q =
          ∫ x, Φ x ∂measureOf q + ∫ y, ψ y ∂measureOf p_t := by
        rw [integral_add hΦ_int_q hψ_T]
        congr 1
        exact (integral_map hT_meas.aemeasurable
          (hT_law.map_eq.symm ▸ hψ_int.aestronglyMeasurable)).symm.trans (by rw [hT_law.map_eq])
      have h2 : ∫ x, ‖x - T x‖ ^ 2 / 2 ∂measureOf q =
          (TauCeti.transportCost (quadCost E) (measureOf q) (measureOf p_t)).toReal := by
        have hopt_eq := hT_opt.transportMapCost_eq
        rw [TauCeti.transportMapCost_def] at hopt_eq
        rw [← hopt_eq]
        simp_rw [quadCost_apply]
        exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
          hT_cost_int.aestronglyMeasurable
      have hsub_int : ∫ x, (‖x - T x‖ ^ 2 / 2 - (Φ x + ψ (T x))) ∂measureOf q =
          ∫ x, ‖x - T x‖ ^ 2 / 2 ∂measureOf q - ∫ x, (Φ x + ψ (T x)) ∂measureOf q :=
        integral_sub hT_cost_int (hΦ_int_q.add hψ_T)
      rw [hsub_int, h2, h1, hmax, sub_self]
    exact (integral_eq_zero_iff_of_nonneg_ae hle_ae
      (hT_cost_int.sub (hΦ_int_q.add hψ_T))).1 h0 |>.mono fun x hx ↦ by
        dsimp only at hx; rw [Pi.zero_apply] at hx; linarith
  have hsub_u : ∀ᵐ x ∂measureOf q, T x ∈ TauCeti.subdifferential (innerₗ E)
      (fun z ↦ (u z : EReal)) x := by
    filter_upwards [hcontact, hTx] with x hcx hxT
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    have h1 := cTransformOn_add_le hψ_bdd x' hxT
    rw [innerₗ_apply_apply]
    have h2 : ‖x' - T x‖ ^ 2 / 2 = ‖x'‖ ^ 2 / 2 - ⟪x', T x⟫ + ‖T x‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real]; ring
    have h3 : ‖x - T x‖ ^ 2 / 2 = ‖x‖ ^ 2 / 2 - ⟪x, T x⟫ + ‖T x‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real]; ring
    dsimp only [u, Φ] at h1 hcx ⊢
    rw [h2] at h1
    rw [h3] at hcx
    rw [inner_sub_left]
    linarith
  have hgrad_eq_T : gradient u =ᵐ[measureOf q] T := by
    filter_upwards [hu_diff_q, hsub_u] with x hdx hsx
    have hg := TauCeti.gradient_toReal_eq_of_mem_subdifferential hsx
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hdx
    have hfun : (fun z ↦ ((u z : EReal)).toReal) = u := funext fun _ ↦ rfl
    rwa [hfun] at hg
  have hgrad_law : HasLaw (gradient u) (measureOf p_t) (measureOf q) :=
    ⟨TauCeti.measurable_gradient u |>.aemeasurable,
      (Measure.map_congr hgrad_eq_T).trans hT_law.map_eq⟩
  have hgrad_opt : TauCeti.IsKantorovichOptimalTransportMap (quadCost E)
      (measureOf q) (measureOf p_t) (gradient u) :=
    hT_opt.congr hgrad_eq_T
  refine ⟨u, hu_conv, hgrad_law, hgrad_opt, ?_⟩
  filter_upwards [hu_diff_q] with y hdy
  rw [driftField_eq_neg_gradient_of_isFirstVariationAt hfv y]
  have hΦ_eq : Φ = fun x ↦ ‖x‖ ^ 2 / 2 - u x := by
    ext x; dsimp only [u]; ring
  rw [hΦ_eq]
  have hquad_diff : DifferentiableAt ℝ (fun x : E ↦ ‖x‖ ^ 2 / 2) y :=
    (hasFDerivAt_half_norm_sq y).differentiableAt
  have hgrad_sub : gradient (fun x : E ↦ ‖x‖ ^ 2 / 2 - u x) y =
      gradient (fun x : E ↦ ‖x‖ ^ 2 / 2) y - gradient u y := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [map_sub, toDual_gradient, toDual_gradient, toDual_gradient]
    change fderiv ℝ ((fun x : E ↦ ‖x‖ ^ 2 / 2) - u) y = _
    exact fderiv_sub hquad_diff hdy
  rw [hgrad_sub, gradient_half_norm_sq y]
  abel

/-- **Self-equilibrium of the zero-temperature drifting field** (`maintext.tex`, Section 3.5,
lines 415–439): when `q = p_t`, `driftField 0 q q = 0` `measureOf q`-almost everywhere. -/
theorem driftField_zero_self_ae_eq_zero
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    {q : TauCeti.WassersteinSpace 2 E}
    (hq_supp : (measureOf q) (closure Ω)ᶜ = 0)
    (hq_ac : measureOf q ≪ volume) {c_lo : ℝ≥0} (hc_lo : 0 < c_lo)
    (hq_lo : ∀ᵐ x ∂volume, x ∈ Ω → (c_lo : ℝ≥0∞) ≤ (measureOf q).rnDeriv volume x) :
    ∀ᵐ y ∂measureOf q, driftField 0 q q y = 0 := by
  obtain ⟨u, _, _, hopt, hdrift⟩ :=
    exists_convex_potential_driftField_zero hΩ_open hΩ_bdd hΩ_conv hΩ_open hΩ_bdd hΩ_conv
      hq_supp hq_ac hc_lo hq_lo hq_supp hq_ac hc_lo hq_lo
  have hKq : IsCompact (closure Ω) := isCompact_closure_of_isBounded hΩ_bdd
  have hcost_zero : TauCeti.transportCost (quadCost E) (measureOf q) (measureOf q) = 0 := by
    have h0 : (TauCeti.transportCost (quadCost E) (measureOf q) (measureOf q)).toReal = 0 := by
      rw [← sinkhornDiv_zero_eq_toReal_transportCost, sinkhornDiv_zero_eq, dist_self]
      ring
    exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right
      (transportCost_quad_ne_top_of_compact hKq hKq hq_supp hq_supp)
  have hmap_cost := hopt.transportMapCost_eq
  rw [TauCeti.transportMapCost_def, hcost_zero] at hmap_cost
  have h_ae0 : ∀ᵐ y ∂measureOf q, quadCost E (y, gradient u y) = 0 :=
    (lintegral_eq_zero_iff (measurable_quadCost E |>.comp
      (measurable_id.prodMk (TauCeti.measurable_gradient u)))).1 hmap_cost
  filter_upwards [hdrift, h_ae0] with y hdy hcy
  rw [quadCost_apply, ENNReal.ofReal_eq_zero] at hcy
  have hsq : ‖y - gradient u y‖ ^ 2 ≤ 0 := by linarith
  have hnorm0 : ‖y - gradient u y‖ = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
  have hy_eq : gradient u y = y := (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm
  rw [hdy, hy_eq, sub_self]

end FirstVariationW2

end Papers.arxiv_2609_26435

end
