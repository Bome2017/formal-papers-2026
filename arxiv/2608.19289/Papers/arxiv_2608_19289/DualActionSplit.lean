module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania M. Demaria, Fernando D. Mazzone,
   "Existence of periodic solutions for Hamiltonian inclusion systems using Clarke duality",
   arXiv:2608.19289, https://arxiv.org/abs/2608.19289. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19289.Defs
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Analysis.Convex.DirectionalDerivative

import PaperLib.Analysis.AnisotropicOrlicz.SymplecticSobolev
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Measurability, Open-Hull Integrability, and Dual-Action Splitting (`arXiv:2608.19289`)

Foundational analytic ingredients for Section 3 of
`arXiv:2608.19289`: Carathéodory quantifier conversion, measurability of
$\mathcal{H}^\star(t, w(t))$, uniform $L^1$ bounds on balls inside the open hull
$\Pi(E^{G^\star}, \lambda)$, local Clarke calculus helpers, integration by parts for the
symplectic quadratic form $Q$, and directional derivative bounds for the convex integral term $J$.

## Main declarations

* `Papers.arxiv_2608_19289.caratheodory_ae_forall_bound_of_forall_ae`
* `Papers.arxiv_2608_19289.hamiltonianConj_aestronglyMeasurable_comp`
* `Papers.arxiv_2608_19289.integrableOn_of_mem_orliczOpenHull`
* `Papers.arxiv_2608_19289.integrableOn_realGConj_of_mem_orliczOpenHull`
* `Papers.arxiv_2608_19289.quadAction`, `quadActionDeriv`, `convAction`
* `Papers.arxiv_2608_19289.convAction_locallyLipschitz_and_clarkeDirDeriv_le`

## Source correspondence

Corresponds to `SistHamiltoniano.tex` (`arXiv:2608.19289`),
Section 3 (, , proof of Theorem ,
L435–484), proved under standard Lean axioms.

## Formalization Notes

None.
-/

open Bornology Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2608_19289

public section

section QuantifierConversionAndMeasurability

/-- **Quantifier conversion for Carathéodory convex Hamiltonians**: if `H` satisfies
`CaratheodoryConvexHamiltonian T n H`, `φ₁ φ₂ : PhaseSpace n → ℝ` are continuous, and for each
`y : PhaseSpace n` the two-sided bound `φ₁ y - beta t ≤ H t y ≤ φ₂ y + gamma t` holds for
a.e. `t ∈ (0, T)`, then for a.e. `t ∈ (0, T)` it holds simultaneously for all `y : PhaseSpace n`.
-/
theorem caratheodory_ae_forall_bound_of_forall_ae {T : ℝ} {n : ℕ}
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {φ₁ φ₂ : PhaseSpace n → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    {beta gamma : ℝ → ℝ}
    (hbound : ∀ y : PhaseSpace n, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      φ₁ y - beta t ≤ H t y ∧ H t y ≤ φ₂ y + gamma t) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ y : PhaseSpace n, φ₁ y - beta t ≤ H t y ∧ H t y ≤ φ₂ y + gamma t := by
  let q := TopologicalSpace.denseSeq (PhaseSpace n)
  have hq := TopologicalSpace.denseRange_denseSeq (PhaseSpace n)
  rw [caratheodoryConvexHamiltonian_iff] at hH
  filter_upwards [ae_all_iff.2 fun m ↦ hbound (q m), hH.2] with t ht_q ht_conv y
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.1 (hq.closure_range ▸ mem_univ y)
  have ht_s : ∀ k, φ₁ (s k) - beta t ≤ H t (s k) ∧ H t (s k) ≤ φ₂ (s k) + gamma t := fun k ↦
    let ⟨m, hm⟩ := hs_mem k; hm ▸ ht_q m
  have hH_t := ht_conv.locallyLipschitz.continuous.continuousAt.tendsto.comp hs_lim
  exact ⟨le_of_tendsto_of_tendsto ((hφ₁.continuousAt.tendsto.comp hs_lim).sub tendsto_const_nhds)
      hH_t (Eventually.of_forall fun k ↦ (ht_s k).1),
    le_of_tendsto_of_tendsto hH_t ((hφ₂.continuousAt.tendsto.comp hs_lim).add tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ (ht_s k).2)⟩

/-- **Measurability of Fenchel conjugate composition**: if `CaratheodoryConvexHamiltonian T n H`
and `w : ℝ → PhaseSpace n` is `AEStronglyMeasurable` on `(0, T)`, then
`t ↦ hamiltonianConj H t (w t)` is `AEStronglyMeasurable` on `(0, T)`. -/
theorem hamiltonianConj_aestronglyMeasurable_comp {T : ℝ} {n : ℕ}
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {w : ℝ → PhaseSpace n} (hw : AEStronglyMeasurable w (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (fun t ↦ hamiltonianConj H t (w t)) (volume.restrict (Ioo 0 T)) := by
  let _ : MeasurableSpace (PhaseSpace n) := borel (PhaseSpace n)
  have _ : BorelSpace (PhaseSpace n) := ⟨rfl⟩
  let q := TopologicalSpace.denseSeq (PhaseSpace n)
  have hq := TopologicalSpace.denseRange_denseSeq (PhaseSpace n)
  rw [caratheodoryConvexHamiltonian_iff] at hH
  let μ := volume.restrict (Ioo 0 T)
  have hae : (fun t ↦ hamiltonianConjEReal H t (w t)) =ᵐ[μ]
      fun t ↦ ⨆ m : ℕ, ((⟪q m, w t⟫_ℝ - H t (q m) : ℝ) : EReal) := by
    filter_upwards [hw.ae_eq_mk, hH.2] with t _ ht_conv
    rw [hamiltonianConjEReal_apply, gConj_apply, TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun m ↦ ?_)
    · rw [innerₗ_apply_apply, ← EReal.coe_sub]
      have hf : Continuous (fun z : PhaseSpace n ↦ ⟪z, w t⟫_ℝ - H t z) :=
        (continuous_id.inner continuous_const).sub ht_conv.locallyLipschitz.continuous
      have h_r : ∀ r : ℝ, r < ⟪x, w t⟫_ℝ - H t x →
          (r : EReal) ≤ ⨆ m : ℕ, ((⟪q m, w t⟫_ℝ - H t (q m) : ℝ) : EReal) := fun r hr ↦ by
        obtain ⟨m, hm⟩ := hq.exists_mem_open (isOpen_lt continuous_const hf) ⟨x, hr⟩
        exact (EReal.coe_le_coe_iff.2 hm.le).trans
          (le_iSup (fun m ↦ ((⟪q m, w t⟫_ℝ - H t (q m) : ℝ) : EReal)) m)
      generalize ⨆ m : ℕ, ((⟪q m, w t⟫_ℝ - H t (q m) : ℝ) : EReal) = S at h_r ⊢
      cases S with
      | bot => exact absurd (h_r _ (sub_one_lt _)) (not_le_of_gt (EReal.bot_lt_coe _))
      | top => exact le_top
      | coe s => exact EReal.coe_le_coe_iff.2 (not_lt.1 fun h ↦
          let ⟨r, _, hr⟩ := exists_between h; by linarith [EReal.coe_le_coe_iff.1 (h_r r hr)])
    · simpa only [innerₗ_apply_apply, EReal.coe_sub] using le_iSup
        (fun x : PhaseSpace n ↦ ((innerₗ (PhaseSpace n) x (w t) : EReal) - (H t x : EReal))) (q m)
  have hm : AEMeasurable (fun t ↦ ⨆ m : ℕ, ((⟪q m, w t⟫_ℝ - H t (q m) : ℝ) : EReal)) μ :=
    AEMeasurable.iSup fun m ↦ AEMeasurable.coe_real_ereal <|
      ((continuous_const.inner continuous_id).measurable.comp_aemeasurable hw.aemeasurable).sub
        (hH.1 (q m)).aemeasurable
  simp_rw [hamiltonianConj_apply]
  exact (hm.congr hae.symm).ereal_toReal.aestronglyMeasurable

end QuantifierConversionAndMeasurability

section OrliczOpenHullIntegrability

/-- Every element of `AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T))` is Bochner
integrable on `(0, T)`. -/
theorem aniso_integrable {n : ℕ} {φ : PhaseSpace n → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (g : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T))) :
    Integrable (fun t ↦ g t) (volume.restrict (Ioo 0 T)) :=
  integrableOn_univ.1 (AnisoOrliczSpace.integrableOn_of_measure_ne_top g (by simp))

/-- The indicator-constant element on `Set.univ` of `Ioo 0 T` agrees a.e. with the constant
function `fun _ ↦ y`. -/
theorem coeFn_indicatorConst_univ {n : ℕ} {φ : PhaseSpace n → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (y : PhaseSpace n) :
    (AnisoOrliczSpace.indicatorConst (φ := φ) (μ := volume.restrict (Ioo 0 T))
      MeasurableSet.univ (by simp) y : ℝ → PhaseSpace n) =ᵐ[volume.restrict (Ioo 0 T)]
      fun _ ↦ y :=
  (AnisoOrliczSpace.coeFn_indicatorConst MeasurableSet.univ (by simp) y).trans
    (Eventually.of_forall fun _ ↦ indicator_of_mem (mem_univ _) _)

private lemma integrable_and_integral_le_one_of_anisoModular_le_one {n : ℕ}
    {φ : PhaseSpace n → ℝ} (hφ : IsRealGFunction φ) {μ : Measure ℝ} {f : ℝ → PhaseSpace n}
    (hf : AEStronglyMeasurable f μ) (hmod : anisoModular φ f μ ≤ 1) :
    Integrable (fun t ↦ φ (f t)) μ ∧ ∫ t, φ (f t) ∂μ ≤ 1 := by
  have hint : Integrable (fun t ↦ φ (f t)) μ :=
    ⟨hφ.continuous.comp_aestronglyMeasurable hf, by
      change ∫⁻ t, ‖φ (f t)‖ₑ ∂μ < ⊤
      rw [show ∫⁻ t, ‖φ (f t)‖ₑ ∂μ = ∫⁻ t, ENNReal.ofReal (φ (f t)) ∂μ from
        lintegral_congr fun _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ.nonneg _)],
        ← anisoModular_apply]
      exact hmod.trans_lt ENNReal.one_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ hφ.nonneg _),
    ENNReal.ofReal_one, ← anisoModular_apply]
  exact hmod

/-- **Uniform ball integrability on the open hull $\Pi(E^\phi, \lambda)$**: for any finite-valued
Trudinger $G$-function `φ`, `0 < T`, `0 < lam`, and `w ∈ orliczOpenHull φ T lam`, there exist
`δ > 0`, `r > 1`, and `M ≥ 0` such that for every `z ∈ ball w δ`, both
`t ↦ φ ((r / lam) • z t)` and `t ↦ φ (lam⁻¹ • z t)` are `IntegrableOn` `(0, T)` with integrals
bounded uniformly by `M`. -/
theorem integrableOn_of_mem_orliczOpenHull {n : ℕ} {φ : PhaseSpace n → ℝ}
    [hφ : Fact (IsRealGFunction φ)] {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    {w : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T))}
    (hw : w ∈ orliczOpenHull φ T lam) :
    ∃ δ > (0 : ℝ), ∃ r > (1 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ z ∈ ball w δ,
        IntegrableOn (fun t ↦ φ ((r / lam) • z t)) (Ioo 0 T) ∧
        IntegrableOn (fun t ↦ φ (lam⁻¹ • z t)) (Ioo 0 T) ∧
        (∫ t in Ioo 0 T, φ ((r / lam) • z t)) ≤ M ∧ (∫ t in Ioo 0 T, φ (lam⁻¹ • z t)) ≤ M := by
  let μ := volume.restrict (Ioo 0 T); have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨g, hg_mem, hg_dist⟩ := mem_orliczOpenHull_iff.1 hw
  set d := lam - ‖w - g‖; have hd_pos : 0 < d := sub_pos.2 hg_dist
  set δ := d / 4
  obtain ⟨f, hf_memLp, hgf⟩ := (mem_orliczFiniteSubspace_iff.1 hg_mem) δ (by positivity)
  set c₁ := lam - d / 4
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith [sub_le_self lam (norm_nonneg (w - g))]
  set r := (lam + c₁) / (2 * c₁)
  have hr_gt : 1 < r := by dsimp [r]; rw [one_lt_div (by positivity)]; dsimp [c₁]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  set θ := (lam + c₁) / (2 * lam); have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 := by dsimp [θ]; rw [div_lt_one (by positivity)]; dsimp [c₁]; linarith
  have h1mθ_pos : 0 < 1 - θ := sub_pos.2 hθ_lt
  set c₂ := (1 - θ) * lam / r; have hc₂_pos : 0 < c₂ := by positivity
  set M_f := (eLpNormEssSup (f : ℝ → PhaseSpace n) μ).toReal
  have hf_ae_bd : ∀ᵐ t ∂μ, ‖(f : ℝ → PhaseSpace n) t‖ ≤ M_f := by
    filter_upwards [ae_le_eLpNormEssSup (f := (f : ℝ → PhaseSpace n)) (μ := μ)] with t ht
    have htop : eLpNormEssSup (f : ℝ → PhaseSpace n) μ ≠ ⊤ :=
      (eLpNorm_exponent_top (AnisoOrliczSpace.aestronglyMeasurable f)) ▸ hf_memLp.eLpNorm_ne_top
    simpa [M_f, eNorm_eq_nnNorm] using ENNReal.toReal_mono htop ht
  obtain ⟨B₀, hB₀⟩ := hφ.out.bddAbove_closedBall (0 : PhaseSpace n) (c₂⁻¹ * M_f)
  set B := max B₀ 0; set M := θ + (1 - θ) * B * T
  refine ⟨δ, by positivity, r, hr_gt, M, by positivity, fun z hz ↦ ?_⟩
  have hzf_norm : ‖z - f‖ < c₁ := by
    have hzw : ‖z - w‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
    have htri := (norm_sub_le_norm_sub_add_norm_sub z g f).trans
      (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub z w g) _)
    linarith [show ‖w - g‖ = lam - d by dsimp [d]; ring,
      show c₁ = d / 4 + (lam - d) + d / 4 + d / 4 by dsimp [c₁]; ring]
  have hae_zf : (fun t ↦ c₁⁻¹ • (z t - f t)) =ᵐ[μ]
      fun t ↦ c₁⁻¹ • ((z - f : AnisoOrliczSpace (PhaseSpace n) φ μ) t) :=
    (AnisoOrliczSpace.coeFn_sub z f).symm.mono fun t (ht : (z t - f t) = (z - f : _) t) ↦
      congrArg (c₁⁻¹ • ·) ht
  have hmod_zf : anisoModular φ (fun t ↦ c₁⁻¹ • (z t - f t)) μ ≤ 1 := by
    rw [anisoModular_congr_ae hae_zf,
      ← anisoELuxemburgNorm_le_ofReal_iff hφ.out
        (AnisoOrliczSpace.aestronglyMeasurable (z - f)) hc₁_pos,
      ← ENNReal.ofReal_toReal (AnisoOrliczSpace.eLuxemburgNorm_ne_top (z - f))]
    exact ENNReal.ofReal_le_ofReal
      (by rw [← anisoLuxemburgNorm_apply, ← AnisoOrliczSpace.norm_def]; exact hzf_norm.le)
  obtain ⟨hint_zf, hint_zf_le⟩ := integrable_and_integral_le_one_of_anisoModular_le_one hφ.out
    (((AnisoOrliczSpace.aestronglyMeasurable z).sub
      (AnisoOrliczSpace.aestronglyMeasurable f)).const_smul c₁⁻¹) hmod_zf
  have hpt_bound : ∀ᵐ t ∂μ, φ ((r / lam) • z t) ≤ θ * φ (c₁⁻¹ • (z t - f t)) + (1 - θ) * B := by
    filter_upwards [hf_ae_bd] with t ht_f
    have hsplit : (r / lam) • z t = θ • (c₁⁻¹ • (z t - f t)) + (1 - θ) • (c₂⁻¹ • f t) := by
      rw [smul_smul, smul_smul, show θ * c₁⁻¹ = r / lam by dsimp [θ, r]; field_simp,
        show (1 - θ) * c₂⁻¹ = r / lam by dsimp [c₂]; field_simp, smul_sub, sub_add_cancel]
    have hconv := hφ.out.convexOn.2 (mem_univ (c₁⁻¹ • (z t - f t))) (mem_univ (c₂⁻¹ • f t))
      hθ_pos.le h1mθ_pos.le (add_sub_cancel θ 1)
    rw [← hsplit, smul_eq_mul, smul_eq_mul] at hconv
    have hfb : φ (c₂⁻¹ • f t) ≤ B :=
      (hB₀ ⟨_, by simpa [dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hc₂_pos.le)] using
          mul_le_mul_of_nonneg_left ht_f (inv_nonneg.2 hc₂_pos.le), rfl⟩).trans
        (le_max_left B₀ 0)
    linarith [mul_le_mul_of_nonneg_left hfb h1mθ_pos.le]
  have hint_dom := (hint_zf.const_mul θ).add (integrable_const ((1 - θ) * B))
  have hint_rz : Integrable (fun t ↦ φ ((r / lam) • z t)) μ :=
    hint_dom.mono' (hφ.out.continuous.comp_aestronglyMeasurable
      ((AnisoOrliczSpace.aestronglyMeasurable z).const_smul (r / lam)))
      (hpt_bound.mono fun t ht ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (hφ.out.nonneg _)])
  have hint_rz_le : ∫ t in Ioo 0 T, φ ((r / lam) • z t) ≤ M := by
    refine (integral_mono_ae hint_rz hint_dom hpt_bound).trans ?_
    change ∫ t in Ioo 0 T, (θ * φ ((c₁⁻¹ • (⇑z - ⇑f)) t) + (1 - θ) * B) ≤ M
    rw [integral_add (hint_zf.const_mul θ) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, mul_comm (μ.real univ) _,
      show μ.real univ = T by simp [μ, Measure.real, hT.le]]
    have hθ_int : θ * ∫ t in Ioo 0 T, φ (c₁⁻¹ • (z t - f t)) ≤ θ :=
      mul_le_of_le_one_right hθ_pos.le hint_zf_le
    dsimp [M]; linarith
  have hpt_lam : ∀ t : ℝ, φ (lam⁻¹ • z t) ≤ φ ((r / lam) • z t) := fun t ↦ by
    rw [show lam⁻¹ • z t = r⁻¹ • ((r / lam) • z t) by rw [smul_smul]; congr 1; field_simp]
    have hri := (inv_le_one₀ hr_pos).2 hr_gt.le
    exact (hφ.out.smul_le_of_le_one (inv_nonneg.2 hr_pos.le) hri _).trans
      (mul_le_of_le_one_left (hφ.out.nonneg _) hri)
  have hint_lam : Integrable (fun t ↦ φ (lam⁻¹ • z t)) μ :=
    hint_rz.mono' (hφ.out.continuous.comp_aestronglyMeasurable
      ((AnisoOrliczSpace.aestronglyMeasurable z).const_smul lam⁻¹))
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ.out.nonneg _)]; exact hpt_lam t)
  exact ⟨hint_rz, hint_lam, hint_rz_le, (integral_mono hint_lam hint_rz hpt_lam).trans hint_rz_le⟩

/-- **Uniform ball integrability of $\mathcal{H}^\star(t, z(t))$ on $\Pi(E^{G^\star}, \lambda)$**:
under Carathéodory convexity and two-sided `G`-growth bounds on `H`, if
`w ∈ orliczOpenHull (realGConj G) T lam`, then on some open ball `ball w δ` there exists `M_J ≥ 0`
such that `t ↦ hamiltonianConj H t (z t)` is `IntegrableOn` `(0, T)` with `L¹` norm uniformly
`≤ M_J` for every `z ∈ ball w δ`. -/
theorem integrableOn_realGConj_of_mem_orliczOpenHull {n : ℕ} {G : PhaseSpace n → ℝ}
    {T lam Lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) (hLam : 0 < Lam)
    [hG : Fact (IsRealGFunction G)] [hG_conj : Fact (IsRealGFunction (realGConj G))]
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {beta gamma : ℝ → ℝ} (hbeta : IntegrableOn beta (Ioo 0 T))
    (hgamma : IntegrableOn gamma (Ioo 0 T))
    (hbound : ∀ y : PhaseSpace n, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      G (lam • y) - beta t ≤ H t y ∧ H t y ≤ G (Lam • y) + gamma t)
    {w : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))}
    (hw : w ∈ orliczOpenHull (realGConj G) T lam) :
    ∃ δ > (0 : ℝ), ∃ M_J ≥ (0 : ℝ),
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ y : PhaseSpace n,
        hamiltonianConjEReal H t y ≠ ⊤ ∧
        realGConj G (Lam⁻¹ • y) - gamma t ≤ hamiltonianConj H t y ∧
        hamiltonianConj H t y ≤ realGConj G (lam⁻¹ • y) + beta t ∧
        ConvexOn ℝ univ (hamiltonianConj H t)) ∧
      ∀ z ∈ ball w δ,
        IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T) ∧
        (∫ t in Ioo 0 T, |hamiltonianConj H t (z t)|) ≤ M_J ∧
        |∫ t in Ioo 0 T, hamiltonianConj H t (z t)| ≤ M_J := by
  obtain ⟨δ, hδ, _, _, M, hM, hball⟩ := integrableOn_of_mem_orliczOpenHull hT hlam hw
  have hae_H := caratheodory_ae_forall_bound_of_forall_ae hH
    (hG.out.continuous.comp (continuous_const_smul lam))
    (hG.out.continuous.comp (continuous_const_smul Lam)) hbound
  have hae_conj : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ y : PhaseSpace n,
      hamiltonianConjEReal H t y ≠ ⊤ ∧
      realGConj G (Lam⁻¹ • y) - gamma t ≤ hamiltonianConj H t y ∧
      hamiltonianConj H t y ≤ realGConj G (lam⁻¹ • y) + beta t ∧
      ConvexOn ℝ univ (hamiltonianConj H t) := by
    filter_upwards [hae_H] with t ht y
    obtain ⟨hb, hcvx⟩ := hamiltonianConj_two_sided_bound hG.out hG_conj.out hlam hLam
      (fun x ↦ (ht x).1) (fun x ↦ (ht x).2)
    exact ⟨hamiltonianConjEReal_ne_top_of_lower_bound hG.out hG_conj.out hlam
      (fun x ↦ (ht x).1) y, (hb y).1, (hb y).2, hcvx⟩
  set M_J := M + (∫ t in Ioo 0 T, |beta t|) + (∫ t in Ioo 0 T, |gamma t|)
  refine ⟨δ, hδ, M_J, by positivity, hae_conj, fun z hz ↦ ?_⟩
  obtain ⟨_, hint_lam, _, hint_lam_le⟩ := hball z hz
  have hint_dom : IntegrableOn (fun t ↦ realGConj G (lam⁻¹ • z t) + |beta t| + |gamma t|)
      (Ioo 0 T) := (hint_lam.add hbeta.abs).add hgamma.abs
  have hpt_abs : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      |hamiltonianConj H t (z t)| ≤ realGConj G (lam⁻¹ • z t) + |beta t| + |gamma t| := by
    filter_upwards [hae_conj] with t ht
    obtain ⟨_, h1, h2, _⟩ := ht (z t)
    have hnn1 := hG_conj.out.nonneg (Lam⁻¹ • z t); have hnn2 := hG_conj.out.nonneg (lam⁻¹ • z t)
    exact abs_le.2 ⟨by linarith [le_abs_self (gamma t), abs_nonneg (beta t)],
      by linarith [le_abs_self (beta t), abs_nonneg (gamma t)]⟩
  have hint_H : IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T) :=
    hint_dom.mono' (hamiltonianConj_aestronglyMeasurable_comp hH
      (AnisoOrliczSpace.aestronglyMeasurable z))
      (hpt_abs.mono fun t ht ↦ by rwa [Real.norm_eq_abs])
  have h12 : IntegrableOn (fun t ↦ realGConj G (lam⁻¹ • z t) + |beta t|) (Ioo 0 T) :=
    hint_lam.add hbeta.abs
  have hint_abs_le : ∫ t in Ioo 0 T, |hamiltonianConj H t (z t)| ≤ M_J := by
    refine (integral_mono_ae hint_H.abs hint_dom hpt_abs).trans ?_
    change ∫ t in Ioo 0 T, ((realGConj G (lam⁻¹ • z t) + |beta t|) + |gamma t|) ≤ M_J
    rw [integral_add h12 hgamma.abs, integral_add hint_lam hbeta.abs]
    exact add_le_add (add_le_add hint_lam_le le_rfl) le_rfl
  exact ⟨hint_H, hint_abs_le, abs_integral_le_integral_abs.trans hint_abs_le⟩

end OrliczOpenHullIntegrability

section LocalClarkeCalculusHelpers

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f f' x) :
    IsLocallyLipschitzAt f x := by
  have hbd : ∀ᶠ p : E × E in 𝓝 x ×ˢ 𝓝 x, ‖f p.1 - f p.2 - f' (p.1 - p.2)‖ ≤ ‖p.1 - p.2‖ := by
    rw [← nhds_prod_eq]; simpa using hf.isLittleO.bound zero_lt_one
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hbd
  refine ⟨‖f'‖ + 1, by positivity, U ∩ V, inter_mem hU hV, fun y hy z hz ↦ ?_⟩
  have hle : |f y - f z - f' (y - z)| ≤ ‖y - z‖ := by
    simpa [Real.norm_eq_abs] using hUV (mk_mem_prod hy.1 hz.2)
  have htri := abs_add_le (f y - f z - f' (y - z)) (f' (y - z))
  rw [sub_add_cancel] at htri
  linarith [f'.le_opNorm (y - z), Real.norm_eq_abs (f' (y - z))]

private lemma clarkeDirDeriv_congr_nhds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} {x : E} (h : f₁ =ᶠ[𝓝 x] f₂) (v : E) :
    clarkeDirDeriv f₁ x v = clarkeDirDeriv f₂ x v := by
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  have hlim : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) :=
    Continuous.tendsto' (f := fun p : E × ℝ ↦ p.1 + p.2 • v) (by fun_prop) (x, 0) x (by simp)
  have hle : 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (x, (0 : ℝ)) :=
    (prod_mono_right (𝓝 x) (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).trans_eq nhds_prod_eq.symm
  refine limsup_congr ?_
  filter_upwards [(hlim.mono_left hle).eventually h, tendsto_fst.eventually h] with p hp1 hp2
  rw [hp1, hp2]

/-- Functions agreeing on a neighborhood of `x` have identical Clarke subdifferentials at `x`. -/
theorem clarkeSubdiff_congr_nhds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} {x : E} (h : f₁ =ᶠ[𝓝 x] f₂) : clarkeSubdiff f₁ x = clarkeSubdiff f₂ x := by
  ext ξ; simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_congr_nhds h]

private lemma isLocallyLipschitzAt_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    {f₁ f₂ : E → ℝ} {x : E} (h : f₁ =ᶠ[𝓝 x] f₂) :
    IsLocallyLipschitzAt f₁ x ↔ IsLocallyLipschitzAt f₂ x := by
  constructor <;> rintro ⟨K, hK, U, hU, hlip⟩ <;>
    refine ⟨K, hK, U ∩ {y | f₁ y = f₂ y}, inter_mem hU h, fun y hy z hz ↦ ?_⟩
  · rw [← hy.2, ← hz.2]; exact hlip y hy.1 z hz.1
  · rw [hy.2, hz.2]; exact hlip y hy.1 z hz.1

/-- Clarke subdifferential sum rule when the first summand is strictly Fréchet differentiable at
`x`. -/
theorem clarkeSubdiff_add_eq_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₁ f₂ : E → ℝ} {f₁' : E →L[ℝ] ℝ} {x : E}
    (hf₁ : HasStrictFDerivAt f₁ f₁' x) {η : E →L[ℝ] ℝ} :
    η ∈ clarkeSubdiff (f₁ + f₂) x ↔ η - f₁' ∈ clarkeSubdiff f₂ x := by
  have hdir : ∀ v : E, clarkeDirDeriv (f₁ + f₂) x v = (f₁' v : EReal) + clarkeDirDeriv f₂ x v :=
    fun v ↦ by
      have h1 := clarkeDirDeriv_add_le (.inl (isLocallyLipschitzAt_of_hasStrictFDerivAt hf₁))
        (f := f₁) (g := f₂) v
      have h2 := clarkeDirDeriv_add_le (.inl (isLocallyLipschitzAt_of_hasStrictFDerivAt hf₁.neg))
        (f := -f₁) (g := f₁ + f₂) v
      rw [hf₁.clarkeDirDeriv_eq v] at h1
      rw [hf₁.neg.clarkeDirDeriv_eq v, neg_apply, neg_add_cancel_left] at h2
      refine le_antisymm h1 ?_
      cases hz : clarkeDirDeriv f₂ x v with
      | bot => rw [EReal.add_bot]; exact bot_le
      | coe a =>
        rw [hz] at h2
        cases hw : clarkeDirDeriv (f₁ + f₂) x v with
        | bot => rw [hw, EReal.add_bot] at h2; exact absurd h2 (not_le_of_gt (EReal.bot_lt_coe _))
        | coe b =>
          rw [hw] at h2
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h2 ⊢
          linarith
        | top => exact le_top
      | top =>
        rw [hz] at h2; rw [EReal.coe_add_top]
        cases hw : clarkeDirDeriv (f₁ + f₂) x v with
        | bot => rw [hw, EReal.add_bot] at h2; exact absurd h2 (not_le_of_gt bot_lt_top)
        | coe b =>
          rw [hw, ← EReal.coe_add] at h2; exact absurd h2 (not_le_of_gt (EReal.coe_lt_top _))
        | top => rfl
  simp only [mem_clarkeSubdiff_iff, hdir, sub_apply]
  refine forall_congr' fun v ↦ ?_
  cases clarkeDirDeriv f₂ x v with
  | bot => rw [EReal.add_bot]; simp only [le_bot_iff, EReal.coe_ne_bot]
  | top => rw [EReal.coe_add_top]; simp only [le_top]
  | coe a =>
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma convexOn_lipschitzOnWith_of_abs_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hconv : ConvexOn ℝ (ball x₀ δ) f) (hbdd : ∀ z ∈ ball x₀ δ, |f z| ≤ M) :
    LipschitzOnWith (Real.toNNReal (8 * M / δ)) f (ball x₀ (δ / 2)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have hone : ∀ u ∈ ball x₀ (δ / 2), ∀ w ∈ ball x₀ (δ / 2), f u - f w ≤ (8 * M / δ) * ‖u - w‖ :=
    fun u hu w hw ↦ by
      rcases eq_or_ne u w with rfl | huw; · simp
      have hnw : 0 < ‖u - w‖ := norm_pos_iff.2 (sub_ne_zero.2 huw)
      set t := (δ / 4) / ‖u - w‖; have ht_pos : 0 < t := by positivity
      set z := u + t • (u - w)
      have hz_ball : z ∈ ball x₀ δ := by
        rw [mem_ball, dist_eq_norm] at hu ⊢
        calc ‖z - x₀‖ = ‖(u - x₀) + t • (u - w)‖ := by dsimp [z]; abel_nf
          _ ≤ ‖u - x₀‖ + t * ‖u - w‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le])
          _ < δ := by linarith [show t * ‖u - w‖ = δ / 4 by dsimp [t]; field_simp]
      have hw_ball : w ∈ ball x₀ δ := ball_subset_ball (by linarith) hw
      have h2 : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp; ring
      have hcomb : (t / (1 + t)) • w + (1 / (1 + t)) • z = u := by
        dsimp [z]; simp only [smul_add, smul_sub, smul_smul, one_div_mul_eq_div]
        rw [add_comm ((1 / (1 + t)) • u), ← add_assoc, add_sub_cancel, ← add_smul, h2, one_smul]
      have hcv := hconv.2 hw_ball hz_ball (by positivity) (by positivity) h2
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
      have hmul : (1 + t) * (f u - f w) ≤ f z - f w := by
        have h1 : (1 + t) * (t / (1 + t) * f w + 1 / (1 + t) * f z) = t * f w + f z := by
          field_simp
        linarith [mul_le_mul_of_nonneg_left hcv (by positivity : 0 ≤ 1 + t)]
      rcases le_total (f u - f w) 0 with hle0 | _
      · exact hle0.trans (by positivity)
      · have htf : t * (f u - f w) ≤ 2 * M := (by nlinarith : t * (f u - f w) ≤ _).trans
          (hmul.trans (by linarith [(abs_le.1 (hbdd z hz_ball)).2, (abs_le.1 (hbdd w hw_ball)).1]))
        exact ((le_div_iff₀' ht_pos).2 htf).trans_eq (by dsimp [t]; field_simp; ring)
  intro x hx y hy
  rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact abs_sub_le_iff.2 ⟨hone x hx y hy, norm_sub_rev x y ▸ hone y hy x hx⟩

private lemma rightDirDeriv_tendsto_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ univ φ) (x y : E) :
    Tendsto (fun k : ℕ ↦ (φ (x + ((k : ℝ) + 1)⁻¹ • y) - φ x) / ((k : ℝ) + 1)⁻¹) atTop
      (𝓝 (TauCeti.rightDirDeriv φ x y)) := by
  have ht := TauCeti.tendsto_rightDirDerivOn (u := y) hφ (mem_univ x)
    ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
  rw [TauCeti.rightDirDerivOn_univ] at ht
  exact ht.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
    Eventually.of_forall fun k ↦ inv_pos.2 (by positivity)⟩)

/-- Characterization of convex subdifferential membership via the right-hand directional
derivative on an inner product space. -/
theorem mem_subdifferential_iff_forall_le_rightDirDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} (hφ : ConvexOn ℝ univ φ) (x u : E) :
    u ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x ↔
      ∀ y : E, ⟪u, y⟫_ℝ ≤ TauCeti.rightDirDeriv φ x y := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun h y ↦ (TauCeti.rightDirDeriv_def φ x y).symm ▸ le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩
      ?_, fun h x' ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hi := h (x + t • y)
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm] at hi
    rw [le_div_iff₀ ht]; linarith
  · have hle := (h (x' - x)).trans <| by
      simpa only [TauCeti.rightDirDerivOn_univ] using
        TauCeti.rightDirDerivOn_le_secant hφ ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one (mem_univ _)
    rw [one_smul, add_sub_cancel, div_one] at hle
    rw [innerₗ_apply_apply, real_inner_comm]; linarith

end LocalClarkeCalculusHelpers

section QuadraticAndConvexSplitting

/-- Canonical continuous bilinear symplectic form `(x, y) ↦ ⟪symplecticJ n x, y⟫_ℝ` on
`PhaseSpace n`. -/
noncomputable def symplecticBil (n : ℕ) : PhaseSpace n →L[ℝ] PhaseSpace n →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun x y : PhaseSpace n ↦ ⟪symplecticJ n x, y⟫_ℝ)
    (fun _ _ _ ↦ by rw [map_add, inner_add_left])
    (fun _ _ _ ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun _ _ _ ↦ by rw [inner_add_right])
    (fun _ _ _ ↦ by rw [real_inner_smul_right, smul_eq_mul])).mkContinuous₂ 1 fun x y ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (symplecticJ n x) y).trans_eq (by rw [(symplecticJ n).norm_map])

@[simp] theorem symplecticBil_apply (n : ℕ) (x y : PhaseSpace n) :
    symplecticBil n x y = ⟪symplecticJ n x, y⟫_ℝ := by rfl

private lemma integral_norm_le_mul_norm {n : ℕ} {φ : PhaseSpace n → ℝ}
    [hφ : Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T) :
    ∃ C > (0 : ℝ), ∀ d : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T)),
      ∫ t in Ioo 0 T, ‖d t‖ ≤ C * ‖d‖ := by
  obtain ⟨c₅, hc₅, hP5⟩ := hφ.out.exists_pos_mul_norm_le_add_one
  refine ⟨c₅⁻¹ * (1 + T), by positivity, fun d ↦ ?_⟩
  let μ := volume.restrict (Ioo 0 T)
  rcases eq_or_ne ‖d‖ 0 with h0 | hne
  · rw [integral_eq_zero_of_ae ((AnisoOrliczSpace.eq_zero_iff_ae_eq_zero.1
      (norm_eq_zero.1 h0)).mono fun t ht ↦ by simp [ht]), h0, mul_zero]
  · have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
    have hpt : ∀ t : ℝ, ‖d t‖ ≤ (‖d‖ / c₅) * (φ (‖d‖⁻¹ • d t) + 1) := fun t ↦ by
      have h5 := mul_le_mul_of_nonneg_left (hP5 (‖d‖⁻¹ • d t)) hpos.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)] at h5
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₅]
      linarith [show ‖d‖ * (c₅ * (‖d‖⁻¹ * ‖d t‖)) = c₅ * ‖d t‖ by field_simp [hpos.ne']]
    obtain ⟨hint_φ, hmod_real⟩ := integrable_and_integral_le_one_of_anisoModular_le_one hφ.out
      (f := fun t ↦ ‖d‖⁻¹ • d t) (μ := μ)
      ((AnisoOrliczSpace.aestronglyMeasurable d).const_smul ‖d‖⁻¹)
      (anisoModular_div_anisoLuxemburgNorm_le_one hφ.out (AnisoOrliczSpace.memAnisoOrlicz d) hne)
    calc ∫ t, ‖d t‖ ∂μ
        ≤ ∫ t, (‖d‖ / c₅) * (φ (‖d‖⁻¹ • d t) + 1) ∂μ :=
          integral_mono (aniso_integrable d).norm
            ((hint_φ.add (integrable_const (1 : ℝ))).const_mul _) hpt
      _ = (‖d‖ / c₅) * ((∫ t, φ (‖d‖⁻¹ • d t) ∂μ) + T) := by
          rw [integral_const_mul, integral_add hint_φ (integrable_const (1 : ℝ)), integral_const,
            smul_eq_mul, mul_one, show μ.real univ = T by simp [μ, Measure.real, hT.le]]
      _ ≤ (‖d‖ / c₅) * (1 + T) := by gcongr
      _ = c₅⁻¹ * (1 + T) * ‖d‖ := by ring

/-- Skew-symmetry of the symplectic pairing `⟪symplecticJ n x, y⟫_ℝ = -⟪symplecticJ n y, x⟫_ℝ`. -/
theorem inner_symplecticJ_comm_neg (n : ℕ) (x y : PhaseSpace n) :
    ⟪symplecticJ n x, y⟫_ℝ = -⟪symplecticJ n y, x⟫_ℝ := by
  rw [symplecticJ_apply, symplecticJ_apply, MeasureTheory.inner_symplecticJ_left, real_inner_comm]

/-- Interval integrability of `t ↦ ⟪symplecticJ n (d t), f t⟫_ℝ` for an Orlicz function `d` and
continuous `f`. -/
theorem intervalIntegrable_inner_symplecticJ {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 ≤ T)
    (d : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T)))
    {f : ℝ → PhaseSpace n} (hf : Continuous f) :
    IntervalIntegrable (fun t ↦ ⟪symplecticJ n (d t), f t⟫_ℝ) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.continuousOn.norm
  refine ((aniso_integrable d).norm.const_mul (max M 0)).mono'
    ((continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
      (((symplecticJ n).continuous.comp_aestronglyMeasurable
        (AnisoOrliczSpace.aestronglyMeasurable d)).prodMk hf.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, mul_comm]
  exact ((abs_real_inner_le_norm _ _).trans_eq (by rw [(symplecticJ n).norm_map])).trans
    (mul_le_mul_of_nonneg_left ((hM ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left M 0))
      (norm_nonneg _))

/-- Interval integrability of `t ↦ ⟪symplecticJ n (f t), d t⟫_ℝ` for continuous `f` and an Orlicz
function `d`. -/
theorem intervalIntegrable_inner_symplecticJ_left {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 ≤ T) {f : ℝ → PhaseSpace n} (hf : Continuous f)
    (d : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable (fun t ↦ ⟪symplecticJ n (f t), d t⟫_ℝ) volume 0 T := by
  rw [show (fun t ↦ ⟪symplecticJ n (f t), d t⟫_ℝ) = fun t ↦ -⟪symplecticJ n (d t), f t⟫_ℝ from
    funext fun t ↦ inner_symplecticJ_comm_neg n _ _]
  exact (intervalIntegrable_inner_symplecticJ hT d hf).neg

/-- Interval integrals over `[a, b]` with `a ≤ b` are invariant under a.e. equality on `(a, b)`. -/
theorem intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E} (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    ∫ t in a..b, f t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_ae measurableSet_Ioo (ae_imp_of_ae_restrict h)

private lemma derivOrlicz_sub_norm_le {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T)
    (w v : AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T) :
    ‖w.1.derivOrlicz - v.1.derivOrlicz‖ ≤ ‖w - v‖ := by
  change ‖(w - v).1.derivOrlicz‖ ≤ ‖(w - v).1‖; rw [AnisoOrliczSobolev.norm_eq_of_pos hT]
  exact le_add_of_nonneg_left (anisoLuxemburgNorm_nonneg _ _ _)

/-- Integration by parts for periodic Orlicz–Sobolev paths paired via `symplecticJ`. -/
theorem integral_inner_symplecticJ_deriv_add_eq_zero {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T)
    (u w : AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T) :
    ∫ t in (0 : ℝ)..T, (⟪symplecticJ n (u.1.derivOrlicz t), w.1 t⟫_ℝ +
        ⟪symplecticJ n (u.1 t), w.1.derivOrlicz t⟫_ℝ) = 0 := by
  let V : ℝ → PhaseSpace n × PhaseSpace n := fun t ↦ (u.1.derivOrlicz t, w.1.derivOrlicz t)
  have hV_int : IntervalIntegrable V volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact (((ContinuousLinearMap.inl ℝ (PhaseSpace n) (PhaseSpace n)).integrable_comp
      (aniso_integrable u.1.derivOrlicz)).add ((ContinuousLinearMap.inr ℝ (PhaseSpace n)
        (PhaseSpace n)).integrable_comp (aniso_integrable w.1.derivOrlicz))).congr
      (Eventually.of_forall fun t ↦ by simp [V])
  let γ₀ : ℝ → PhaseSpace n × PhaseSpace n := fun t ↦ (u.1 0, w.1 0) + ∫ s in (0 : ℝ)..t, V s
  have hγ₀_eq : ∀ t ∈ Icc 0 T, γ₀ t = (u.1 t, w.1 t) := fun t ht ↦ by
    have hVs := hV_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht))
    have h1 := (ContinuousLinearMap.fst ℝ (PhaseSpace n) _).intervalIntegral_comp_comm hVs
    have h2 := (ContinuousLinearMap.snd ℝ (PhaseSpace n) _).intervalIntegral_comp_comm hVs
    rw [ContinuousLinearMap.coe_fst'] at h1; rw [ContinuousLinearMap.coe_snd'] at h2
    exact Prod.ext (by dsimp only [γ₀, Prod.fst_add]; rw [← h1]; exact (u.1.ftc_apply ht).symm)
      (by dsimp only [γ₀, Prod.snd_add]; rw [← h2]; exact (w.1.ftc_apply ht).symm)
  have hγ₀_ac : AbsolutelyContinuousOnInterval γ₀ 0 T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hV_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hγ₀_deriv : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → HasDerivAt γ₀ (V t) t :=
    (IntervalIntegrable.ae_hasDerivAt_integral hV_int).mono fun t ht hmem ↦
      (ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_add (u.1 0, w.1 0)
  have hftc := hγ₀_ac.integral_fderiv_apply_eq_sub hγ₀_deriv
    (symplecticBil n).isBoundedBilinearMap.contDiff
  rw [hγ₀_eq T (right_mem_Icc.2 hT.le), hγ₀_eq 0 (left_mem_Icc.2 hT.le),
    mem_anisoOrliczSobolevPeriodic_iff.1 u.2, mem_anisoOrliczSobolevPeriodic_iff.1 w.2,
    sub_self] at hftc
  refine Eq.trans (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)) hftc
  rw [((symplecticBil n).isBoundedBilinearMap.hasFDerivAt (γ₀ t)).fderiv,
    (symplecticBil n).isBoundedBilinearMap.deriv_apply,
    hγ₀_eq t (Ioc_subset_Icc_self (uIoc_of_le hT.le ▸ ht))]
  exact add_comm _ _

private noncomputable def quadActionBil {n : ℕ} {G : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction (realGConj G))] {T : ℝ} (hT : 0 < T) :
    AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ]
      AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ] ℝ :=
  let hsup := AnisoOrliczSobolev.norm_apply_le (E := PhaseSpace n) (φ := realGConj G) hT
  let hl1 := integral_norm_le_mul_norm (φ := realGConj G) hT
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun w ↦
            (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (u.1.derivOrlicz t), w.1 t⟫_ℝ
          map_add' := fun w₁ w₂ ↦ by
            simp only [Submodule.coe_add, AnisoOrliczSobolev.coeFn_add, Pi.add_apply,
              inner_add_right]
            rw [intervalIntegral.integral_add
              (intervalIntegrable_inner_symplecticJ hT.le u.1.derivOrlicz w₁.1.continuous)
              (intervalIntegrable_inner_symplecticJ hT.le u.1.derivOrlicz w₂.1.continuous),
              mul_add]
          map_smul' := fun c w ↦ by
            simp only [Submodule.coe_smul_of_tower, AnisoOrliczSobolev.coeFn_smul, Pi.smul_apply,
              real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
            rw [intervalIntegral.integral_const_mul]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext w
        have hae : (fun t ↦ ⟪symplecticJ n ((u₁ + u₂).1.derivOrlicz t), w.1 t⟫_ℝ) =ᵐ[
            volume.restrict (Ioo 0 T)] fun t ↦ ⟪symplecticJ n (u₁.1.derivOrlicz t), w.1 t⟫_ℝ +
              ⟪symplecticJ n (u₂.1.derivOrlicz t), w.1 t⟫_ℝ :=
          (AnisoOrliczSpace.coeFn_add u₁.1.derivOrlicz u₂.1.derivOrlicz).mono fun t ht ↦ by
            dsimp only at ht ⊢; simp only [Submodule.coe_add, AnisoOrliczSobolev.derivOrlicz_add]
            rw [ht, Pi.add_apply, map_add, inner_add_left]
        change (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, _ =
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, _) + (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, _)
        rw [intervalIntegral_congr_ae_Ioo hT.le hae, intervalIntegral.integral_add
          (intervalIntegrable_inner_symplecticJ hT.le u₁.1.derivOrlicz w.1.continuous)
          (intervalIntegrable_inner_symplecticJ hT.le u₂.1.derivOrlicz w.1.continuous), mul_add]
      map_smul' := fun c u ↦ by
        ext w
        have hae : (fun t ↦ ⟪symplecticJ n ((c • u).1.derivOrlicz t), w.1 t⟫_ℝ) =ᵐ[
            volume.restrict (Ioo 0 T)] fun t ↦ c * ⟪symplecticJ n (u.1.derivOrlicz t), w.1 t⟫_ℝ :=
          (AnisoOrliczSpace.coeFn_smul c u.1.derivOrlicz).mono fun t ht ↦ by
            dsimp only at ht ⊢; simp only [Submodule.coe_smul_of_tower,
              AnisoOrliczSobolev.derivOrlicz_smul]; rw [ht, Pi.smul_apply, map_smul,
              real_inner_smul_left]
        change (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, _ = c * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, _)
        rw [intervalIntegral_congr_ae_Ioo hT.le hae, intervalIntegral.integral_const_mul]; ring }
    ((1 / 2 : ℝ) * hsup.choose * hl1.choose) fun u w ↦ by
      rw [Real.norm_eq_abs]
      change |(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (u.1.derivOrlicz t), w.1 t⟫_ℝ| ≤ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      have hint_uw := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1
        (intervalIntegrable_inner_symplecticJ hT.le u.1.derivOrlicz w.1.continuous)
      have hc1 := hsup.choose_spec.1; have hc2 := hl1.choose_spec.1
      have hbd_int : |∫ t in Ioo 0 T, ⟪symplecticJ n (u.1.derivOrlicz t), w.1 t⟫_ℝ| ≤
          (hsup.choose * ‖w‖) * ∫ t in Ioo 0 T, ‖u.1.derivOrlicz t‖ := by
        refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hint_uw.abs
          ((aniso_integrable u.1.derivOrlicz).norm.const_mul (hsup.choose * ‖w‖)) measurableSet_Ioo
          fun t ht ↦ ?_).trans_eq (integral_const_mul _ _))
        rw [mul_comm (hsup.choose * ‖w‖)]
        exact ((abs_real_inner_le_norm _ _).trans_eq (by rw [(symplecticJ n).norm_map])).trans
          (mul_le_mul_of_nonneg_left (hsup.choose_spec.2 w.1 (Ioo_subset_Icc_self ht))
            (norm_nonneg _))
      have hu_der : ‖u.1.derivOrlicz‖ ≤ ‖u‖ := by simpa using derivOrlicz_sub_norm_le hT u 0
      calc (1 / 2 : ℝ) * |∫ t in Ioo 0 T, ⟪symplecticJ n (u.1.derivOrlicz t), w.1 t⟫_ℝ|
          ≤ (1 / 2 : ℝ) * ((hsup.choose * ‖w‖) * (hl1.choose * ‖u.1.derivOrlicz‖)) := by
            gcongr; exact hbd_int.trans (mul_le_mul_of_nonneg_left
              (hl1.choose_spec.2 u.1.derivOrlicz) (by positivity))
        _ ≤ (1 / 2 : ℝ) * ((hsup.choose * ‖w‖) * (hl1.choose * ‖u‖)) := by gcongr
        _ = (1 / 2 : ℝ) * hsup.choose * hl1.choose * ‖u‖ * ‖w‖ := by ring

/-- Quadratic part of the Clarke dual action: `(1/2) * ∫_0^T ⟪J w'(t), w(t)⟫ dt`. -/
noncomputable def quadAction {n : ℕ} {G : PhaseSpace n → ℝ} {T : ℝ} (hT : 0 < T)
    [Fact (IsRealGFunction (realGConj G))]
    (w : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T) : ℝ :=
  quadActionBil hT w w

/-- Strict Fréchet derivative of `quadAction hT` at `v`. -/
noncomputable def quadActionDeriv {n : ℕ} {G : PhaseSpace n → ℝ} {T : ℝ} (hT : 0 < T)
    [Fact (IsRealGFunction (realGConj G))]
    (v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T) :
    AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ] ℝ :=
  quadActionBil hT v + (quadActionBil hT).flip v

/-- `quadAction hT` has strict Fréchet derivative `quadActionDeriv hT v` at every `v`. -/
theorem hasStrictFDerivAt_quadAction {n : ℕ} {G : PhaseSpace n → ℝ} {T : ℝ} (hT : 0 < T)
    [Fact (IsRealGFunction (realGConj G))]
    (v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T) :
    HasStrictFDerivAt (quadAction hT) (quadActionDeriv hT v) v :=
  ((quadActionBil hT).hasStrictFDerivAt.clm_apply (hasStrictFDerivAt_id (𝕜 := ℝ) v)).congr_fderiv
    (by ext h'; simp [quadActionDeriv])

/-- Integral formula for `quadActionDeriv hT v h`. -/
theorem quadActionDeriv_apply {n : ℕ} {G : PhaseSpace n → ℝ} {T : ℝ} (hT : 0 < T)
    [Fact (IsRealGFunction (realGConj G))]
    (v h : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T) :
    quadActionDeriv hT v h = ∫ t in (0 : ℝ)..T,
      ((1 / 2 : ℝ) * ⟪symplecticJ n (v.1.derivOrlicz t), h.1 t⟫_ℝ -
        (1 / 2 : ℝ) * ⟪symplecticJ n (v.1 t), h.1.derivOrlicz t⟫_ℝ) := by
  have hi1 := (intervalIntegrable_inner_symplecticJ hT.le v.1.derivOrlicz h.1.continuous).const_mul
    (1 / 2 : ℝ)
  have hi2 := (intervalIntegrable_inner_symplecticJ_left hT.le v.1.continuous
    h.1.derivOrlicz).const_mul (1 / 2 : ℝ)
  change quadActionBil hT v h + quadActionBil hT h v = _
  dsimp only [quadActionBil, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, show (fun t ↦ ⟪symplecticJ n (v.1 t),
      h.1.derivOrlicz t⟫_ℝ) = fun t ↦ -⟪symplecticJ n (h.1.derivOrlicz t), v.1 t⟫_ℝ from
      funext fun t ↦ inner_symplecticJ_comm_neg n _ _, intervalIntegral.integral_neg]; ring

private noncomputable def conjIntegral {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (IsRealGFunction (realGConj G))] (T : ℝ) (H : ℝ → PhaseSpace n → ℝ)
    (z : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))) : ℝ :=
  ∫ t in Ioo 0 T, hamiltonianConj H t (z t)

/-- Convex integral part of the Clarke dual action: `∫_0^T hamiltonianConj H t (w'(t)) dt`. -/
noncomputable def convAction {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (IsRealGFunction (realGConj G))] (T : ℝ) (H : ℝ → PhaseSpace n → ℝ)
    (w : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T) : ℝ :=
  conjIntegral G T H w.1.derivOrlicz

/-- Local equality `dualAction =ᶠ[𝓝 v] quadAction + convAction` on an integrable ball around
`v.1.derivOrlicz`. -/
theorem dualAction_eventuallyEq_quadAction_add_convAction {n : ℕ} {G : PhaseSpace n → ℝ}
    {T : ℝ} (hT : 0 < T) [Fact (IsRealGFunction (realGConj G))] {H : ℝ → PhaseSpace n → ℝ}
    {v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ z ∈ ball v.1.derivOrlicz δ,
      IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T)) :
    dualAction G T H =ᶠ[𝓝 v] (quadAction hT + convAction G T H) := by
  filter_upwards [ball_mem_nhds v hδ] with w hw
  have hw_der : w.1.derivOrlicz ∈ ball v.1.derivOrlicz δ := mem_ball.2
    ((dist_eq_norm _ _).trans_lt ((derivOrlicz_sub_norm_le hT w v).trans_lt
      (by simpa [mem_ball, dist_eq_norm] using hw)))
  rw [dualAction_apply, intervalIntegral.integral_add
    ((intervalIntegrable_inner_symplecticJ hT.le w.1.derivOrlicz w.1.continuous).const_mul _)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (hball _ hw_der))]
  change _ = quadActionBil hT w w + conjIntegral G T H w.1.derivOrlicz
  dsimp only [quadActionBil, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    conjIntegral]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT.le (f := fun t ↦
    hamiltonianConj H t (w.1.derivOrlicz t)), integral_Ioc_eq_integral_Ioo]

private lemma conjIntegral_convexOn_and_lipschitzOn {n : ℕ} {G : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction (realGConj G))] {T : ℝ} {H : ℝ → PhaseSpace n → ℝ}
    {v' : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))}
    {δ M_J : ℝ} (hδ : 0 < δ) (hM_J : 0 ≤ M_J)
    (hae_conv : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ConvexOn ℝ univ (hamiltonianConj H t))
    (hball : ∀ z ∈ ball v' δ, IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T) ∧
      |∫ t in Ioo 0 T, hamiltonianConj H t (z t)| ≤ M_J) :
    ConvexOn ℝ (ball v' δ) (conjIntegral G T H) ∧
      LipschitzOnWith (Real.toNNReal (8 * M_J / δ)) (conjIntegral G T H) (ball v' (δ / 2)) := by
  have hconv : ConvexOn ℝ (ball v' δ) (conjIntegral G T H) := by
    refine ⟨convex_ball v' δ, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    have hpt : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), hamiltonianConj H t ((a • z₁ + b • z₂) t) ≤
        a * hamiltonianConj H t (z₁ t) + b * hamiltonianConj H t (z₂ t) := by
      filter_upwards [hae_conv, (AnisoOrliczSpace.coeFn_add (a • z₁) (b • z₂)).trans
        ((AnisoOrliczSpace.coeFn_smul a z₁).add (AnisoOrliczSpace.coeFn_smul b z₂))]
        with t ht_conv ht_eq
      simp only [Pi.add_apply, Pi.smul_apply] at ht_eq
      rw [ht_eq]; exact ht_conv.2 (mem_univ _) (mem_univ _) ha hb hab
    have h1 := (hball z₁ hz₁).1; have h2 := (hball z₂ hz₂).1
    calc conjIntegral G T H (a • z₁ + b • z₂)
        ≤ ∫ t in Ioo 0 T, (a * hamiltonianConj H t (z₁ t) + b * hamiltonianConj H t (z₂ t)) :=
          integral_mono_ae (hball _ ((convex_ball v' δ) hz₁ hz₂ ha hb hab)).1
            ((h1.const_mul a).add (h2.const_mul b)) hpt
      _ = a • conjIntegral G T H z₁ + b • conjIntegral G T H z₂ := by
          rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul,
            integral_const_mul]; rfl
  exact ⟨hconv, convexOn_lipschitzOnWith_of_abs_le hδ hM_J hconv fun z hz ↦ (hball z hz).2⟩

/-- Positive homogeneity of the right directional derivative of `hamiltonianConj H t` composed
with an Orlicz function. -/
theorem rightDirDeriv_conj_smul_ae {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (H : ℝ → PhaseSpace n → ℝ)
    (v' g : AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Ioo 0 T)))
    {c : ℝ} (hc : 0 ≤ c) :
    (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) ((c • g) t)) =ᵐ[
        volume.restrict (Ioo 0 T)]
      fun t ↦ c * TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t) :=
  (AnisoOrliczSpace.coeFn_smul c g).mono fun t ht ↦ by
    dsimp only at ht ⊢; simp only [Pi.smul_apply] at ht
    rw [ht, TauCeti.rightDirDeriv_smul_of_nonneg _ _ _ hc]

private lemma rightDirDeriv_conjIntegral_aux {n : ℕ} {G : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction (realGConj G))] {T : ℝ} {H : ℝ → PhaseSpace n → ℝ}
    {v' : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))} {δ M_J : ℝ}
    (hae_conv : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ConvexOn ℝ univ (hamiltonianConj H t))
    (hball : ∀ z ∈ ball v' δ, IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T) ∧
      |∫ t in Ioo 0 T, hamiltonianConj H t (z t)| ≤ M_J)
    {g : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))} (hg : ‖g‖ < δ) :
    IntegrableOn (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t)) (Ioo 0 T) ∧
      Tendsto (fun k : ℕ ↦ (conjIntegral G T H (v' + ((k : ℝ) + 1)⁻¹ • g) -
          conjIntegral G T H v') / ((k : ℝ) + 1)⁻¹) atTop
        (𝓝 (∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t))) ∧
      |∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t)| ≤ 2 * M_J := by
  let μ := volume.restrict (Ioo 0 T)
  have hv' : v' ∈ ball v' δ := mem_ball_self (lt_of_le_of_lt (norm_nonneg g) hg)
  have hvp : v' + g ∈ ball v' δ := by simpa [mem_ball, dist_eq_norm] using hg
  have hvm : v' - g ∈ ball v' δ := by simpa [mem_ball, dist_eq_norm, norm_neg] using hg
  have hvt : ∀ k : ℕ, v' + ((k : ℝ) + 1)⁻¹ • g ∈ ball v' δ := fun k ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg g)
      ((inv_le_one₀ (by positivity)).2 (by linarith))).trans_lt hg
  let q_pt : ℕ → ℝ → ℝ := fun k t ↦
    (hamiltonianConj H t (v' t + ((k : ℝ) + 1)⁻¹ • g t) - hamiltonianConj H t (v' t)) /
      ((k : ℝ) + 1)⁻¹
  let D_lo : ℝ → ℝ := fun t ↦ hamiltonianConj H t (v' t) - hamiltonianConj H t (v' t - g t)
  let D_hi : ℝ → ℝ := fun t ↦ hamiltonianConj H t (v' t + g t) - hamiltonianConj H t (v' t)
  have hD_lo_ae : D_lo =ᵐ[μ] fun t ↦ hamiltonianConj H t (v' t) -
      hamiltonianConj H t ((v' - g) t) :=
    (AnisoOrliczSpace.coeFn_sub v' g).mono fun t ht ↦ by
      dsimp only [D_lo] at ht ⊢; simp only [Pi.sub_apply] at ht ⊢; rw [ht]
  have hD_hi_ae : D_hi =ᵐ[μ] fun t ↦ hamiltonianConj H t ((v' + g) t) -
      hamiltonianConj H t (v' t) :=
    (AnisoOrliczSpace.coeFn_add v' g).mono fun t ht ↦ by
      dsimp only [D_hi] at ht ⊢; simp only [Pi.add_apply] at ht ⊢; rw [ht]
  have hD_lo_int : Integrable D_lo μ :=
    ((hball v' hv').1.sub (hball (v' - g) hvm).1).congr hD_lo_ae.symm
  have hD_hi_int : Integrable D_hi μ :=
    ((hball (v' + g) hvp).1.sub (hball v' hv').1).congr hD_hi_ae.symm
  have hq_ae : ∀ k : ℕ, q_pt k =ᵐ[μ] fun t ↦
      (hamiltonianConj H t ((v' + ((k : ℝ) + 1)⁻¹ • g) t) - hamiltonianConj H t (v' t)) /
        ((k : ℝ) + 1)⁻¹ := fun k ↦
    ((AnisoOrliczSpace.coeFn_add v' (((k : ℝ) + 1)⁻¹ • g)).trans
      (EventuallyEq.rfl.add (AnisoOrliczSpace.coeFn_smul _ g))).mono fun t ht ↦ by
        dsimp only [q_pt] at ht ⊢; simp only [Pi.add_apply, Pi.smul_apply] at ht ⊢; rw [ht]
  have hq_int : ∀ k : ℕ, Integrable (q_pt k) μ := fun k ↦
    (((hball _ (hvt k)).1.sub (hball v' hv').1).div_const _).congr (hq_ae k).symm
  have hq_bound : ∀ k : ℕ, ∀ᵐ t ∂μ, ‖q_pt k t‖ ≤ |D_lo t| + |D_hi t| := fun k ↦ by
    filter_upwards [hae_conv] with t ht_conv
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hlo : D_lo t ≤ q_pt k t := by
      simpa [D_lo, q_pt] using
        TauCeti.secant_backward_le_forward ht_conv zero_lt_one hk (mem_univ _) (mem_univ _)
    have hhi : q_pt k t ≤ D_hi t := by
      simpa [D_hi, q_pt] using TauCeti.secant_mono_forward ht_conv
        (mem_univ _) hk ((inv_le_one₀ (by positivity)).2 (by linarith)) (mem_univ _)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (D_lo t), abs_nonneg (D_hi t)],
      by linarith [le_abs_self (D_hi t), abs_nonneg (D_lo t)]⟩
  have hq_lim : ∀ᵐ t ∂μ, Tendsto (fun k : ℕ ↦ q_pt k t) atTop
      (𝓝 (TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t))) :=
    hae_conv.mono fun t ht_conv ↦ rightDirDeriv_tendsto_nat ht_conv (v' t) (g t)
  have hdom_int := hD_lo_int.abs.add hD_hi_int.abs
  have hdct := tendsto_integral_of_dominated_convergence (fun t ↦ |D_lo t| + |D_hi t|)
    (fun k ↦ (hq_int k).aestronglyMeasurable) hdom_int hq_bound hq_lim
  have hdir_int : IntegrableOn (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t))
      (Ioo 0 T) :=
    hdom_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hq_int k).aestronglyMeasurable) hq_lim) (by
        filter_upwards [ae_all_iff.2 hq_bound, hq_lim] with t ht_bd ht_lim
        exact le_of_tendsto ht_lim.norm (Eventually.of_forall ht_bd))
  have hqt_eq : ∀ k : ℕ, ∫ t in Ioo 0 T, q_pt k t =
      (conjIntegral G T H (v' + ((k : ℝ) + 1)⁻¹ • g) - conjIntegral G T H v') /
        ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    rw [integral_congr_ae (hq_ae k), integral_div,
      integral_sub (hball _ (hvt k)).1 (hball v' hv').1]; rfl
  have hbd_dir : |∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t)| ≤
      2 * M_J := by
    have h1 := integral_mono_ae hD_lo_int hdir_int (hae_conv.mono fun t ht ↦ by
      have h1' := TauCeti.secant_le_leftDirDerivOn (x := v' t) (u := g t) ht
        ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one (mem_univ _)
      have h2' := TauCeti.leftDirDerivOn_le_rightDirDerivOn (x := v' t) (u := g t) ht
        ⟨1, zero_lt_one, mem_univ _⟩ ⟨1, zero_lt_one, mem_univ _⟩
      rw [TauCeti.rightDirDerivOn_univ] at h2'; simpa [D_lo] using h1'.trans h2')
    have h2 := integral_mono_ae hdir_int hD_hi_int (hae_conv.mono fun t ht ↦ by
      simpa [D_hi, TauCeti.rightDirDerivOn_univ] using TauCeti.rightDirDerivOn_le_secant
        (x := v' t) (u := g t) ht ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one (mem_univ _))
    rw [integral_congr_ae hD_lo_ae, integral_sub (hball v' hv').1 (hball _ hvm).1] at h1
    rw [integral_congr_ae hD_hi_ae, integral_sub (hball _ hvp).1 (hball v' hv').1] at h2
    exact abs_le.2 ⟨by linarith [(abs_le.1 (hball v' hv').2).1, (abs_le.1 (hball _ hvm).2).2],
      by linarith [(abs_le.1 (hball _ hvp).2).2, (abs_le.1 (hball v' hv').2).1]⟩
  exact ⟨hdir_int, by simpa only [hqt_eq, μ] using hdct, hbd_dir⟩

/-- Integrability and `L^1`-norm continuity bound for the pointwise directional derivative of
`hamiltonianConj H t` at `v'`. -/
theorem rightDirDeriv_conjIntegral_bound {n : ℕ} {G : PhaseSpace n → ℝ}
    {δ : ℝ} (hδ : 0 < δ) [Fact (IsRealGFunction (realGConj G))]
    {T : ℝ} {H : ℝ → PhaseSpace n → ℝ}
    {v' : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))}
    {M_J : ℝ}
    (hae_conv : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ConvexOn ℝ univ (hamiltonianConj H t))
    (hball : ∀ z ∈ ball v' δ, IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T) ∧
      |∫ t in Ioo 0 T, hamiltonianConj H t (z t)| ≤ M_J)
    (g : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t)) (Ioo 0 T) ∧
      |∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t)| ≤
        (4 * M_J / δ) * ‖g‖ := by
  let μ := volume.restrict (Ioo 0 T)
  rcases eq_or_ne g 0 with rfl | hne
  · have hae0 : (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t)
        (((0 : AnisoOrliczSpace (PhaseSpace n) (realGConj G) μ) : ℝ → PhaseSpace n) t)) =ᵐ[μ] 0 :=
      AnisoOrliczSpace.coeFn_zero.mono fun t ht ↦ by
        simp only [Pi.zero_apply] at ht ⊢; rw [ht, TauCeti.rightDirDeriv_zero_right]
    refine ⟨(integrable_zero _ _ μ).congr hae0.symm, ?_⟩
    rw [integral_eq_zero_of_ae hae0, abs_zero, norm_zero, mul_zero]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hne
    set c := (δ / 2) / ‖g‖; have hc_pos : 0 < c := by positivity
    have hcg_lt : ‖c • g‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      linarith [show c * ‖g‖ = δ / 2 by dsimp [c]; field_simp [hg_pos.ne']]
    obtain ⟨hint_cg, _, hbd_cg⟩ := rightDirDeriv_conjIntegral_aux hae_conv hball hcg_lt
    have hae_eq : (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g t)) =ᵐ[μ]
        fun t ↦ c⁻¹ * TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) ((c • g) t) :=
      (rightDirDeriv_conj_smul_ae H v' g hc_pos.le).mono fun t ht ↦ by
        dsimp only at ht ⊢; rw [ht, inv_mul_cancel_left₀ hc_pos.ne']
    refine ⟨(hint_cg.const_mul c⁻¹).congr hae_eq.symm, ?_⟩
    rw [integral_congr_ae hae_eq, integral_const_mul, abs_mul, abs_of_pos (inv_pos.2 hc_pos)]
    exact (mul_le_mul_of_nonneg_left hbd_cg (inv_nonneg.2 hc_pos.le)).trans_eq
      (by dsimp [c]; field_simp [hδ.ne', hg_pos.ne']; ring)

/-- Subadditivity of the directional-derivative integral functional on `L^{G⋆}`. -/
theorem integral_rightDirDeriv_conj_add_le {n : ℕ} {G : PhaseSpace n → ℝ}
    {δ : ℝ} (hδ : 0 < δ) [Fact (IsRealGFunction (realGConj G))]
    {T : ℝ} {H : ℝ → PhaseSpace n → ℝ}
    {v' : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))}
    {M_J : ℝ}
    (hae_conv : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ConvexOn ℝ univ (hamiltonianConj H t))
    (hball : ∀ z ∈ ball v' δ, IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T) ∧
      |∫ t in Ioo 0 T, hamiltonianConj H t (z t)| ≤ M_J)
    (g₁ g₂ : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) ((g₁ + g₂) t)) ≤
      (∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g₁ t)) +
        ∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g₂ t) := by
  have h1 := (rightDirDeriv_conjIntegral_bound hδ hae_conv hball g₁).1
  have h2 := (rightDirDeriv_conjIntegral_bound hδ hae_conv hball g₂).1
  have h12 := (rightDirDeriv_conjIntegral_bound hδ hae_conv hball (g₁ + g₂)).1
  refine (integral_mono_ae h12 (h1.add h2) ?_).trans_eq (integral_add h1 h2)
  filter_upwards [hae_conv, AnisoOrliczSpace.coeFn_add g₁ g₂] with t ht_conv ht_eq
  simp only [Pi.add_apply] at ht_eq
  rw [ht_eq]
  change _ ≤ TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g₁ t) +
    TauCeti.rightDirDeriv (hamiltonianConj H t) (v' t) (g₂ t)
  simpa only [TauCeti.rightDirDerivOn_univ] using TauCeti.rightDirDerivOn_add_le ht_conv
    (fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ mem_univ _⟩) (g₁ t) (g₂ t)

private lemma clarkeDirDeriv_toReal_le_slope_of_convexOn_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x₀ v : E} {δ K s : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hsv : s * ‖v‖ < δ / 4) (hconv : ConvexOn ℝ (ball x₀ δ) f)
    (hlip : LipschitzOnWith (Real.toNNReal K) f (ball x₀ (δ / 2))) (hK : 0 ≤ K)
    (hf_lip : IsLocallyLipschitzWithAt K f x₀) :
    (clarkeDirDeriv f x₀ v).toReal ≤ (f (x₀ + s • v) - f x₀) / s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← EReal.coe_le_coe_iff, hf_lip.coe_toReal_clarkeDirDeriv v, EReal.coe_add, clarkeDirDeriv_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  set ρ := min (δ / 4) (ε * s / (2 * K + 1))
  filter_upwards [prod_mem_prod (ball_mem_nhds x₀ (by positivity : 0 < ρ)) (Ioo_mem_nhdsGT hs)]
    with p ⟨hp1, hp2⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hp_dist : ‖p.1 - x₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hp1
  have hp_ball4 : ‖p.1 - x₀‖ < δ / 4 := hp_dist.trans_le (min_le_left _ _)
  have hp_ball2 : p.1 ∈ ball x₀ (δ / 2) := mem_ball.2 ((dist_eq_norm _ _).trans_lt (by linarith))
  have hps_ball2 : p.1 + s • v ∈ ball x₀ (δ / 2) := mem_ball.2 <| (dist_eq_norm _ _).trans_lt <|
    (norm_add_le (p.1 - x₀) (s • v) |>.trans_eq' (by congr 1; abel)).trans_lt
      (by rw [norm_smul, Real.norm_of_nonneg hs.le]; linarith)
  have hxs_ball2 : x₀ + s • v ∈ ball x₀ (δ / 2) := mem_ball.2 <| (dist_eq_norm _ _).trans_lt <| by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]; linarith
  have hcomb : p.1 + p.2 • v = (1 - p.2 / s) • p.1 + (p.2 / s) • (p.1 + s • v) := by
    rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hs.ne']; abel
  have hcv := hconv.2 (ball_subset_ball (by linarith) hp_ball2)
    (ball_subset_ball (by linarith) hps_ball2) (sub_nonneg.2 ((div_le_one hs).2 hp2.2.le))
    (div_nonneg hp2.1.le hs.le) (sub_add_cancel _ _)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
  have hsec : (f (p.1 + p.2 • v) - f p.1) / p.2 ≤ (f (p.1 + s • v) - f p.1) / s := by
    have hmul := mul_le_mul_of_nonneg_left hcv hs.le
    rw [show s * ((1 - p.2 / s) * f p.1 + p.2 / s * f (p.1 + s • v)) =
      (s - p.2) * f p.1 + p.2 * f (p.1 + s • v) by field_simp [hs.ne']] at hmul
    rw [div_le_div_iff₀ hp2.1 hs]; linarith
  have hd1 := hlip.dist_le_mul (p.1 + s • v) hps_ball2 (x₀ + s • v) hxs_ball2
  have hd2 := hlip.dist_le_mul p.1 hp_ball2 x₀ (mem_ball_self (by positivity))
  rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub, Real.coe_toNNReal K hK] at hd1
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK] at hd2
  have h2K : (2 * K * ‖p.1 - x₀‖) / s ≤ ε := by
    rw [div_le_iff₀ hs]
    have h2 : 2 * K * (ε * s / (2 * K + 1)) ≤ ε * s := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < 2 * K + 1)]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg hε.le hs.le)).trans_eq' (by ring)
    exact (mul_le_mul_of_nonneg_left (hp_dist.le.trans (min_le_right _ _)) (by positivity)).trans h2
  linarith [hsec, div_le_div_of_nonneg_right
    (show (f (p.1 + s • v) - f p.1) - (f (x₀ + s • v) - f x₀) ≤ 2 * K * ‖p.1 - x₀‖ by
      linarith [(abs_le.1 hd1).2, (abs_le.1 hd2).1]) hs.le,
    show ((f (p.1 + s • v) - f p.1) - (f (x₀ + s • v) - f x₀)) / s =
      (f (p.1 + s • v) - f p.1) / s - (f (x₀ + s • v) - f x₀) / s by ring]

/-- Local Lipschitzness of `convAction` and `dualAction`, together with the integral upper bound on
`clarkeDirDeriv (convAction G T H) v h`. -/
theorem convAction_locallyLipschitz_and_clarkeDirDeriv_le {n : ℕ} {G : PhaseSpace n → ℝ}
    {T : ℝ} (hT : 0 < T) [Fact (IsRealGFunction (realGConj G))] {H : ℝ → PhaseSpace n → ℝ}
    (v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T)
    {δ M_J : ℝ} (hδ : 0 < δ) (hM_J : 0 ≤ M_J)
    (hae_conv : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ConvexOn ℝ univ (hamiltonianConj H t))
    (hball : ∀ z ∈ ball v.1.derivOrlicz δ,
      IntegrableOn (fun t ↦ hamiltonianConj H t (z t)) (Ioo 0 T) ∧
      |∫ t in Ioo 0 T, hamiltonianConj H t (z t)| ≤ M_J) :
    IsLocallyLipschitzWithAt (8 * M_J / δ) (convAction G T H) v ∧
      IsLocallyLipschitzAt (dualAction G T H) v ∧
      ∀ h : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
        (clarkeDirDeriv (convAction G T H) v h).toReal ≤
          ∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)
            (h.1.derivOrlicz t) := by
  obtain ⟨hconv_I, hlip_I⟩ := conjIntegral_convexOn_and_lipschitzOn hδ hM_J hae_conv hball
  set K := 8 * M_J / δ; have hK_nn : 0 ≤ K := by positivity
  have hmem_δ : ∀ {w : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T} {r : ℝ},
      w ∈ ball v r → w.1.derivOrlicz ∈ ball v.1.derivOrlicz r := fun hw ↦ mem_ball.2 <|
    (dist_eq_norm _ _).trans_lt ((derivOrlicz_sub_norm_le hT _ v).trans_lt
      (by simpa [mem_ball, dist_eq_norm] using hw))
  have hconv_J : ConvexOn ℝ (ball v δ) (convAction G T H) :=
    ⟨convex_ball v δ, fun _ hw₁ _ hw₂ _ _ ha hb hab ↦ hconv_I.2 (hmem_δ hw₁) (hmem_δ hw₂) ha hb hab⟩
  have hlip_J : LipschitzOnWith (Real.toNNReal K) (convAction G T H) (ball v (δ / 2)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro w hw z hz
    have hd := hlip_I.dist_le_mul _ (hmem_δ hw) _ (hmem_δ hz)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK_nn] at hd ⊢
    exact hd.trans (mul_le_mul_of_nonneg_left (derivOrlicz_sub_norm_le hT w z) hK_nn)
  have hJ_lipWith : IsLocallyLipschitzWithAt K (convAction G T H) v :=
    ⟨hK_nn, ball v (δ / 2), ball_mem_nhds v (by positivity), fun w hw z hz ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK_nn] using
        hlip_J.dist_le_mul w hw z hz⟩
  have hchi_lip : IsLocallyLipschitzAt (dualAction G T H) v :=
    (isLocallyLipschitzAt_congr_nhds (dualAction_eventuallyEq_quadAction_add_convAction hT hδ
      fun z hz ↦ (hball z hz).1)).2 ((isLocallyLipschitzAt_of_hasStrictFDerivAt
        (hasStrictFDerivAt_quadAction hT v)).add hJ_lipWith.isLocallyLipschitzAt)
  refine ⟨hJ_lipWith, hchi_lip, fun h ↦ ?_⟩
  set r₁ := (δ / 4) / (‖h‖ + 1); have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_mul_lt : r₁ * ‖h‖ < δ / 4 := calc
    r₁ * ‖h‖ = (δ / 4) * (‖h‖ / (‖h‖ + 1)) := by dsimp [r₁]; ring
    _ < (δ / 4) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith))
        (by positivity)
    _ = δ / 4 := mul_one _
  have hr₁_norm : ‖r₁ • h.1.derivOrlicz‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hr₁_pos.le]
    have hder : ‖h.1.derivOrlicz‖ ≤ ‖h‖ := by simpa using derivOrlicz_sub_norm_le hT h 0
    linarith [mul_le_mul_of_nonneg_left hder hr₁_pos.le]
  obtain ⟨_, htend_r₁, _⟩ := rightDirDeriv_conjIntegral_aux hae_conv hball hr₁_norm
  have hlim_h : Tendsto (fun k : ℕ ↦ (convAction G T H (v + (r₁ / ((k : ℝ) + 1)) • h) -
        convAction G T H v) / (r₁ / ((k : ℝ) + 1))) atTop
      (𝓝 (∫ t in Ioo 0 T, TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)
        (h.1.derivOrlicz t))) := by
    have hae : (fun t ↦ TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)
          (h.1.derivOrlicz t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ r₁⁻¹ * TauCeti.rightDirDeriv (hamiltonianConj H t) (v.1.derivOrlicz t)
          ((r₁ • h.1.derivOrlicz) t) :=
      (rightDirDeriv_conj_smul_ae H v.1.derivOrlicz h.1.derivOrlicz hr₁_pos.le).mono
        fun t ht ↦ by dsimp only at ht ⊢; rw [ht, inv_mul_cancel_left₀ hr₁_pos.ne']
    rw [integral_congr_ae hae, integral_const_mul]
    simp_rw [show ∀ k : ℕ, (convAction G T H (v + (r₁ / ((k : ℝ) + 1)) • h) -
          convAction G T H v) / (r₁ / ((k : ℝ) + 1)) =
        r₁⁻¹ * ((conjIntegral G T H (v.1.derivOrlicz + ((k : ℝ) + 1)⁻¹ • (r₁ • h.1.derivOrlicz)) -
          conjIntegral G T H v.1.derivOrlicz) / ((k : ℝ) + 1)⁻¹) from fun k ↦ by
      have hder_eq : (v + (r₁ / ((k : ℝ) + 1)) • h).1.derivOrlicz =
          v.1.derivOrlicz + ((k : ℝ) + 1)⁻¹ • (r₁ • h.1.derivOrlicz) := by
        change v.1.derivOrlicz + (r₁ / ((k : ℝ) + 1)) • h.1.derivOrlicz = _
        rw [smul_smul, div_eq_mul_inv, mul_comm]
      dsimp only [convAction]; rw [hder_eq]; field_simp [hr₁_pos.ne']]
    exact htend_r₁.const_mul r₁⁻¹
  refine ge_of_tendsto hlim_h (Eventually.of_forall fun k ↦ ?_)
  have hs_mul : (r₁ / ((k : ℝ) + 1)) * ‖h‖ < δ / 4 :=
    (mul_le_mul_of_nonneg_right (div_le_self hr₁_pos.le (by linarith)) (norm_nonneg _)).trans_lt
      hr₁_mul_lt
  exact clarkeDirDeriv_toReal_le_slope_of_convexOn_ball hδ (by positivity) hs_mul hconv_J hlip_J
    hK_nn hJ_lipWith

end QuadraticAndConvexSplitting

end

end Papers.arxiv_2608_19289
