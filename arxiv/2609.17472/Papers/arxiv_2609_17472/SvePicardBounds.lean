module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_17472.SveDefs
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Probability.Process.Filtration.Progressive

/-!
# Linear-Growth Coefficient Estimates and Volterra Picard Slab Bounds

This module establishes deterministic kernel-approximation slice upgrades, linear-growth `L^p(Ω)`
coefficient bounds, Minkowski–Bochner and Burkholder–Davis–Gundy Volterra slice estimates,
geometric small-slab Picard bounds, and geometric `L^p(Ω)` / almost-sure Cauchy convergence
helpers used in the well-posedness and Hölder-regularity theory of stochastic Volterra equations
in `arXiv:2609.17472v1`.

## Main declarations

* `Papers.«arxiv-2609.17472».HasUnifNonConvKernelApproxWith.ae_abs_le_and_hasNonConvKernelBounds`
* `Papers.«arxiv-2609.17472».HasUnifNonConvKernelApproxWith.hasNonConvKernelBounds`
* `Papers.«arxiv-2609.17472».HasUnifNonConvKernelApprox.hasNonConvKernelBounds`
* `Papers.«arxiv-2609.17472».sveCoeffBoundDrift`,
  `Papers.«arxiv-2609.17472».sveCoeffBoundDiffusion`
* `Papers.«arxiv-2609.17472».HasLipschitzSVECoeffs.essSup_drift_le_sveCoeffBoundDrift`,
  `Papers.«arxiv-2609.17472».HasLipschitzSVECoeffs.essSup_diffusion_le_sveCoeffBoundDiffusion`,
  `Papers.«arxiv-2609.17472».HasLipschitzSVECoeffs.c0LpNorm_drift_and_diffusion_le`
* `Papers.«arxiv-2609.17472».norm_lp_bochnerVolterra_le`,
  `Papers.«arxiv-2609.17472».norm_lp_volterraStochIntegralOn_slice_le`
* `Papers.«arxiv-2609.17472».volterra_slab_bound`,
  `Papers.«arxiv-2609.17472».volterra_slab_seq_geom`,
  `Papers.«arxiv-2609.17472».volterra_slab_eq_zero`,
  `Papers.«arxiv-2609.17472».volterra_slab_ae_zero`
* `Papers.«arxiv-2609.17472».ae_tendsto_and_eLpNorm_limUnder_of_geom`

## Source correspondence

Formalizes material from Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio,
*Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
(`arXiv:2609.17472v1`), Sections 2.2 and 3.1:

* `\label{ass:assu_noco_unif_xi}` —
  `HasUnifNonConvKernelApproxWith.ae_abs_le_and_hasNonConvKernelBounds`,
  `HasUnifNonConvKernelApprox.hasNonConvKernelBounds`.
* `\label{rmk:def_bT_sigmaT}`, `\label{eq:bbar_sigmabar}` — `sveCoeffBoundDrift`,
  `sveCoeffBoundDiffusion`, `HasLipschitzSVECoeffs.essSup_drift_le_sveCoeffBoundDrift`,
  `HasLipschitzSVECoeffs.essSup_diffusion_le_sveCoeffBoundDiffusion`,
  `HasLipschitzSVECoeffs.c0LpNorm_drift_and_diffusion_le`.
* `\label{prop:existence_uniqueness_SVE}` (Picard / slab auxiliary bounds) —
  `norm_lp_bochnerVolterra_le`, `norm_lp_volterraStochIntegralOn_slice_le`,
  `volterra_slab_seq_geom`, `volterra_slab_eq_zero`, `volterra_slab_ae_zero`,
  `ae_tendsto_and_eLpNorm_limUnder_of_geom`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

/-! ### Pointwise slice majorization upgrade for `ξ`-uniform kernel approximations -/

private lemma exists_good_right_point {a b : ℝ} (hab : a < b) {N : Set ℝ} (hN : volume N = 0) :
    ∃ r ∈ Set.Ioo a b, r ∉ N := by
  have hpos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  by_contra h; push Not at h; exact hpos.ne' (measure_mono_null h hN)

private lemma ae_abs_le_slice_of_majorizesOnTriangle {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {KHat KBar : ℝ → ℝ → ℝ} (hKHat : Measurable (Function.uncurry KHat))
    (hKBar : Measurable (Function.uncurry KBar)) {T η' α' t : ℝ} (hα' : α' ∈ Set.Ioc 0 1)
    (ht : t ∈ Set.Icc 0 T) (hmaj : MajorizesOnTriangle (T + 1) KHat KBar)
    (hrep : HasContinuousLpRep (T + 1) p KBar)
    (hinc : ∀ r, t ≤ r → r ≤ T + 1 →
      MemLpSlice (fun u ↦ KHat r u - KHat t u) p 0 t (η' * (r - t) ^ α')) :
    ∀ᵐ u ∂volume.restrict (Set.Ioo 0 t), |KHat t u| ≤ KBar t u := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let μt := volume.restrict (Set.Ioo 0 t)
  have hsub_t : Set.Ioo 0 t ⊆ Set.Ioo 0 (T + 1) :=
    Set.Ioo_subset_Ioo_right (ht.2.trans (by linarith))
  have hprod : ∀ᵐ q ∂volume.prod volume,
      q ∈ volterraTriangle (Set.Icc 0 (T + 1)) → |KHat q.1 q.2| ≤ KBar q.1 q.2 := by
    rw [← Measure.volume_eq_prod]
    exact (ae_restrict_iff' (measurableSet_volterraTriangle measurableSet_Icc)).1 hmaj
  have hslice_ae : ∀ᵐ r ∂volume, r ∈ Set.Ioo t (T + 1) → ∀ᵐ u ∂μt, |KHat r u| ≤ KBar r u := by
    filter_upwards [Measure.ae_ae_of_ae_prod hprod] with r hr hr_mem
    filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
    exact hu ⟨⟨by linarith [ht_pos, hr_mem.1], hr_mem.2.le⟩,
      ⟨hu_mem.1.le, by linarith [hu_mem.2, ht.2]⟩, hu_mem.2.le.trans hr_mem.1.le⟩
  have hlt_n (n : ℕ) : t < min (T + 1) (t + 1 / (n + 1)) :=
    lt_min (by linarith [ht.2]) (lt_add_of_pos_right t (by positivity))
  choose rn hrn_mem hrn_good using fun n : ℕ ↦
    exists_good_right_point (hlt_n n) (ae_iff.1 hslice_ae)
  have hrn_Ioo (n : ℕ) : rn n ∈ Set.Ioo t (T + 1) :=
    ⟨(hrn_mem n).1, (hrn_mem n).2.trans_le (min_le_left _ _)⟩
  have hrn_maj (n : ℕ) : ∀ᵐ u ∂μt, |KHat (rn n) u| ≤ KBar (rn n) u := by
    by_contra hnot; exact hrn_good n fun h ↦ hnot (h (hrn_Ioo n))
  have hrn_tendsto : Tendsto rn atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hrn_mem n).1.le) fun n ↦ (hrn_mem n).2.le.trans (min_le_right _ _)
  obtain ⟨U, hU⟩ := hrep
  let g : ℝ → ℝ := fun u ↦ max (|KHat t u| - KBar t u) 0
  have hg_m : Measurable g :=
    (hKHat.of_uncurry_left.norm.sub hKBar.of_uncurry_left).max measurable_const
  let t_pt : Set.Icc 0 (T + 1) := ⟨t, ⟨ht_pos.le, by linarith [ht.2]⟩⟩
  have hg_le (n : ℕ) : eLpNorm g p μt ≤ ENNReal.ofReal (η' * (rn n - t) ^ α') +
      ENNReal.ofReal ‖U ⟨rn n, ⟨by linarith [(hrn_Ioo n).1], (hrn_Ioo n).2.le⟩⟩ - U t_pt‖ := by
    let r_pt : Set.Icc 0 (T + 1) := ⟨rn n, ⟨by linarith [(hrn_Ioo n).1], (hrn_Ioo n).2.le⟩⟩
    have htri : eLpNorm g p μt ≤ eLpNorm (fun u ↦ KHat (rn n) u - KHat t u) p μt +
        eLpNorm (fun u ↦ KBar (rn n) u - KBar t u) p μt :=
      (eLpNorm_mono_ae_real hg_m.aestronglyMeasurable ((hrn_maj n).mono fun u hmaj_u ↦ by
        dsimp only [Pi.add_apply, g]
        rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |KHat t u| - |KHat (rn n) u| ≤ |KHat (rn n) u - KHat t u| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        exact max_le (by linarith [le_abs_self (KBar (rn n) u - KBar t u)])
          (by positivity))).trans <|
        (eLpNorm_add_le (f := fun u ↦ ‖KHat (rn n) u - KHat t u‖)
          (g := fun u ↦ ‖KBar (rn n) u - KBar t u‖) hp1).trans_eq (congrArg₂ (· + ·)
          (eLpNorm_norm (fun u ↦ KHat (rn n) u - KHat t u)
            (hKHat.of_uncurry_left.sub hKHat.of_uncurry_left).aestronglyMeasurable)
          (eLpNorm_norm (fun u ↦ KBar (rn n) u - KBar t u)
            (hKBar.of_uncurry_left.sub hKBar.of_uncurry_left).aestronglyMeasurable))
    rcases hinc (rn n) (hrn_Ioo n).1.le (hrn_Ioo n).2.le with ⟨hmem, hbd⟩
    have h2_ae : (fun u ↦ KBar (rn n) u - KBar t u) =ᵐ[μt] ⇑(U r_pt - U t_pt) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t (hU r_pt),
        ae_restrict_of_ae_restrict_of_subset hsub_t (hU t_pt),
        ae_restrict_of_ae_restrict_of_subset hsub_t (Lp.coeFn_sub (U r_pt) (U t_pt))]
        with u hu1 hu2 husub
      rw [husub, Pi.sub_apply, hu1, hu2]
    exact htri.trans (add_le_add
      (by rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal hbd)
      (by rw [eLpNorm_congr_ae h2_ae, Lp.norm_def,
            ENNReal.ofReal_toReal (Lp.memLp (U r_pt - U t_pt)).eLpNorm_ne_top]
          exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hsub_t)))
  have htend1 : Tendsto (fun n ↦ ENNReal.ofReal (η' * (rn n - t) ^ α')) atTop (𝓝 0) := by
    simpa [Function.comp_def, sub_self, Real.zero_rpow hα'.1.ne'] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := η')).mul
        ((hrn_tendsto.sub (tendsto_const_nhds (x := t))).rpow_const (Or.inr hα'.1.le)))
  have htend2 : Tendsto (fun n ↦ ENNReal.ofReal
      ‖U ⟨rn n, ⟨by linarith [(hrn_Ioo n).1], (hrn_Ioo n).2.le⟩⟩ - U t_pt‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((U.continuous.tendsto t_pt).comp (tendsto_subtype_rng.2 hrn_tendsto)).sub
        (tendsto_const_nhds (x := U t_pt))).norm)
  filter_upwards [(eLpNorm_eq_zero_iff hp0).1 (nonpos_iff_eq_zero.1
    (ge_of_tendsto (by simpa using htend1.add htend2) (Eventually.of_forall hg_le)))] with u hu
  dsimp only [g, Pi.zero_apply] at hu
  linarith [le_max_left (|KHat t u| - KBar t u) 0]

/-- Pointwise-in-`t` slice majorization upgrade and individual `HasNonConvKernelBounds` deduction
from `HasUnifNonConvKernelApproxWith`. -/
theorem HasUnifNonConvKernelApproxWith.ae_abs_le_and_hasNonConvKernelBounds {Ξ : Type*}
    {KHat₁ KHat₂ : Ξ → ℝ → ℝ → ℝ} {KBar₁ KBar₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (h : HasUnifNonConvKernelApproxWith KHat₁ KHat₂ KBar₁ KBar₂ η α) :
    (∀ T > 0, ∀ (ξ : Ξ), ∀ t ∈ Set.Icc 0 T,
      (∀ᵐ u ∂volume.restrict (Set.Ioo 0 t), |KHat₁ ξ t u| ≤ KBar₁ t u) ∧
        (∀ᵐ u ∂volume.restrict (Set.Ioo 0 t), |KHat₂ ξ t u| ≤ KBar₂ t u)) ∧
      ∀ ξ : Ξ, HasNonConvKernelBounds (KHat₁ ξ) (KHat₂ ξ) η α := by
  rcases hasUnifNonConvKernelApproxWith_iff.mp h with ⟨_, hKHat, hKBar₁, hKBar₂, _, hT_all⟩
  have hmaj_pt : ∀ T > 0, ∀ (ξ : Ξ), ∀ t ∈ Set.Icc 0 T,
      (∀ᵐ u ∂volume.restrict (Set.Ioo 0 t), |KHat₁ ξ t u| ≤ KBar₁ t u) ∧
        (∀ᵐ u ∂volume.restrict (Set.Ioo 0 t), |KHat₂ ξ t u| ≤ KBar₂ t u) := fun T hT ξ t ht ↦ by
    rcases hT_all (T + 1) (by linarith) with ⟨_, hα', hmaj, hrep₁, hrep₂, _, hinc⟩
    exact ⟨ae_abs_le_slice_of_majorizesOnTriangle (p := 1) (hKHat ξ).1.1 hKBar₁.1 hα' ht
        (hmaj ξ).1 hrep₁ (fun r htr hrT1 ↦ (hinc ξ t r ht.1 htr hrT1).1),
      ae_abs_le_slice_of_majorizesOnTriangle (p := 2) (hKHat ξ).2.1 hKBar₂.1 hα' ht
        (hmaj ξ).2 hrep₂ (fun r htr hrT1 ↦ (hinc ξ t r ht.1 htr hrT1).2)⟩
  refine ⟨hmaj_pt, fun ξ ↦ hasNonConvKernelBounds_iff.mpr
    ⟨hasNonConvKernelDiagBounds_iff.mpr ⟨(hKHat ξ).1, (hKHat ξ).2, fun T hT ↦ ?_⟩,
      fun T hT s t hs hst htT ↦ (hT_all T hT).2.2.2.2.2.2 ξ s t hs hst htT⟩⟩
  rcases hT_all T hT with ⟨hη, hα, _, _, _, hdiag, _⟩
  refine ⟨hη, hα, fun s t hs hst htT ↦ ?_⟩
  rcases hmaj_pt T hT ξ t ⟨hs.trans hst, htT⟩ with ⟨hmaj₁, hmaj₂⟩
  rcases hdiag s t hs hst htT with ⟨hB₁, hB₂⟩
  have htr {KH KB : ℝ → ℝ} (p : ℝ≥0∞) (hKH_m : Measurable KH)
      (hmaj_u : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 t), |KH u| ≤ KB u)
      (hKB : MemLpSlice KB p s t (η T * (t - s) ^ α T)) :
      MemLpSlice KH p s t (η T * (t - s) ^ α T) := by
    have heLp := eLpNorm_mono_ae (p := p) (g := KB) hKH_m.aestronglyMeasurable
      ((ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hs) hmaj_u).mono
        fun u hu ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hu.trans (le_abs_self _))
    exact ⟨memLp_iff.mpr (heLp.trans_lt hKB.1.eLpNorm_lt_top),
      (ENNReal.toReal_mono hKB.1.eLpNorm_ne_top heLp).trans hKB.2⟩
  exact ⟨htr 1 (hKHat ξ).1.1.of_uncurry_left hmaj₁ hB₁,
    htr 2 (hKHat ξ).2.1.of_uncurry_left hmaj₂ hB₂⟩

/-- Every approximation pair `(KHat₁ ξ, KHat₂ ξ)` in `HasUnifNonConvKernelApproxWith` satisfies
`HasNonConvKernelBounds` with `(η, α)`. -/
theorem HasUnifNonConvKernelApproxWith.hasNonConvKernelBounds {Ξ : Type*}
    {KHat₁ KHat₂ : Ξ → ℝ → ℝ → ℝ} {KBar₁ KBar₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (h : HasUnifNonConvKernelApproxWith KHat₁ KHat₂ KBar₁ KBar₂ η α) (ξ : Ξ) :
    HasNonConvKernelBounds (KHat₁ ξ) (KHat₂ ξ) η α :=
  h.ae_abs_le_and_hasNonConvKernelBounds.2 ξ

/-- Every approximation pair `(KHat₁ ξ, KHat₂ ξ)` in `HasUnifNonConvKernelApprox` satisfies
`HasNonConvKernelBounds` with `(η, α)`. -/
theorem HasUnifNonConvKernelApprox.hasNonConvKernelBounds {Ξ : Type*}
    {KHat₁ KHat₂ : Ξ → ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (h : HasUnifNonConvKernelApprox KHat₁ KHat₂ η α) (ξ : Ξ) :
    HasNonConvKernelBounds (KHat₁ ξ) (KHat₂ ξ) η α :=
  let ⟨_, _, hW⟩ := hasUnifNonConvKernelApprox_iff.mp h
  hW.hasNonConvKernelBounds ξ

/-! ### Linear-growth `L^p` bounds, Bochner/BDG Volterra slice inequalities, and slab bounds -/

private abbrev MatL2 (m d : ℕ) := PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)

private def matToL2 {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : MatL2 m d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M i j

private lemma continuous_matToL2 {m d : ℕ} : Continuous (@matToL2 m d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)))

private lemma continuous_l2ToMat {m d : ℕ} :
    Continuous (fun X : MatL2 m d ↦ Matrix.of fun i j ↦ X i j) :=
  continuous_matrix fun i j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

private lemma eLpNorm_matToL2_comp {m d : ℕ} {α : Type*} {mα : MeasurableSpace α}
    (f : α → Matrix (Fin m) (Fin d) ℝ) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun a ↦ matToL2 (f a)) p μ = eLpNorm f p μ := by
  have hiff : AEStronglyMeasurable (fun a ↦ matToL2 (f a)) μ ↔ AEStronglyMeasurable f μ :=
    ⟨continuous_l2ToMat.comp_aestronglyMeasurable, continuous_matToL2.comp_aestronglyMeasurable⟩
  classical simp only [eLpNorm, hiff, eLpNormEssSup, eLpNorm']; rfl

private lemma memLp_and_norm_comp_le_of_linear_growth {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : E → F} {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hcont : Continuous φ)
    (hgrow : ∀ x, ‖φ x‖ ≤ C₀ + L * ‖x‖) {p : ℝ} (hp : 1 ≤ p) {f : Ω → E}
    (hf : MemLp f (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ φ (f ω)) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ φ (f ω)) (ENNReal.ofReal p) P).toReal ≤
        C₀ + L * (eLpNorm f (ENNReal.ofReal p) P).toReal := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hp)).ne'
  have hc_le : eLpNorm (fun _ : Ω ↦ C₀) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C₀ := by
    rw [eLpNorm_const' C₀ hp0 ENNReal.ofReal_ne_top, measure_univ, ENNReal.one_rpow, mul_one,
      Real.eNorm_eq_ofReal hC₀]
  have hl_le : eLpNorm (fun ω ↦ L * ‖f ω‖) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L * eLpNorm f (ENNReal.ofReal p) P := by
    change eLpNorm (L • fun ω ↦ ‖f ω‖) _ _ ≤ _
    exact (eLpNorm_const_smul_le' (c := L) (f := fun ω ↦ ‖f ω‖)).trans_eq
      (by rw [Real.eNorm_eq_ofReal hL]; exact congrArg _ (eLpNorm_norm f hf.aestronglyMeasurable))
  have hle : eLpNorm (fun ω ↦ φ (f ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C₀ + L * (eLpNorm f (ENNReal.ofReal p) P).toReal) :=
    (eLpNorm_mono_ae_real (g := (fun _ : Ω ↦ C₀) + fun ω ↦ L * ‖f ω‖)
      (hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun ω ↦ hgrow (f ω))).trans <|
      (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp)).trans <| (add_le_add hc_le hl_le).trans_eq <| by
        rw [ENNReal.ofReal_add hC₀ (by positivity), ENNReal.ofReal_mul hL,
          ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  exact ⟨memLp_iff.mpr (hle.trans_lt ENNReal.ofReal_lt_top),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩

section CoeffBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {m d : ℕ}
  {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L p T : ℝ}
  {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}

/-- Linear-growth `L^p(Ω)` upper bound `b̄_T` for `b ∘ Y` on `[0, T]`. -/
def sveCoeffBoundDrift (P : Measure Ω) (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (L : ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) : ℝ :=
  ‖b 0‖ + L * (essSup (fun t : ℝ≥0 ↦ eLpNorm (Y t) (ENNReal.ofReal p) P)
    (nnvolume.restrict (Set.Icc 0 T.toNNReal))).toReal

/-- Definitional formula for `sveCoeffBoundDrift`. -/
@[simp, grind =]
theorem sveCoeffBoundDrift_def (P : Measure Ω)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L : ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) :
    sveCoeffBoundDrift P b L Y p T = ‖b 0‖ + L * (essSup (fun t : ℝ≥0 ↦
      eLpNorm (Y t) (ENNReal.ofReal p) P) (nnvolume.restrict (Set.Icc 0 T.toNNReal))).toReal := by
  rfl

/-- Nonnegativity of `sveCoeffBoundDrift` when `0 ≤ L`. -/
theorem sveCoeffBoundDrift_nonneg (hL : 0 ≤ L) : 0 ≤ sveCoeffBoundDrift P b L Y p T :=
  add_nonneg (norm_nonneg _) (mul_nonneg hL ENNReal.toReal_nonneg)

/-- Linear-growth `L^p(Ω)` upper bound `σ̄_T` for `σ ∘ Y` on `[0, T]`. -/
def sveCoeffBoundDiffusion (P : Measure Ω)
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (L : ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) : ℝ :=
  ‖σ 0‖ + L * (essSup (fun t : ℝ≥0 ↦ eLpNorm (Y t) (ENNReal.ofReal p) P)
    (nnvolume.restrict (Set.Icc 0 T.toNNReal))).toReal

/-- Definitional formula for `sveCoeffBoundDiffusion`. -/
@[simp, grind =]
theorem sveCoeffBoundDiffusion_def (P : Measure Ω)
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ) (L : ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (p T : ℝ) :
    sveCoeffBoundDiffusion P σ L Y p T = ‖σ 0‖ + L * (essSup (fun t : ℝ≥0 ↦
      eLpNorm (Y t) (ENNReal.ofReal p) P) (nnvolume.restrict (Set.Icc 0 T.toNNReal))).toReal := by
  rfl

/-- Nonnegativity of `sveCoeffBoundDiffusion` when `0 ≤ L`. -/
theorem sveCoeffBoundDiffusion_nonneg (hL : 0 ≤ L) : 0 ≤ sveCoeffBoundDiffusion P σ L Y p T :=
  add_nonneg (norm_nonneg _) (mul_nonneg hL ENNReal.toReal_nonneg)

/-- Pointwise `L^p(Ω)` linear-growth estimate for `b ∘ f` under `HasLipschitzSVECoeffs`. -/
theorem HasLipschitzSVECoeffs.memLp_and_norm_drift_comp_le [IsProbabilityMeasure P]
    (hLip : HasLipschitzSVECoeffs b σ L) (hp : 1 ≤ p) {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hf : MemLp f (ENNReal.ofReal p) P) : MemLp (fun ω ↦ b (f ω)) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ b (f ω)) (ENNReal.ofReal p) P).toReal ≤
        ‖b 0‖ + L * (eLpNorm f (ENNReal.ofReal p) P).toReal :=
  memLp_and_norm_comp_le_of_linear_growth (norm_nonneg _) hLip.pos.le hLip.continuous_drift
    hLip.norm_drift_le hp hf

/-- Pointwise `L^p(Ω)` linear-growth estimate for `σ ∘ f` under `HasLipschitzSVECoeffs`. -/
theorem HasLipschitzSVECoeffs.memLp_and_norm_diffusion_comp_le [IsProbabilityMeasure P]
    (hLip : HasLipschitzSVECoeffs b σ L) (hp : 1 ≤ p) {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hf : MemLp f (ENNReal.ofReal p) P) : MemLp (fun ω ↦ σ (f ω)) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ σ (f ω)) (ENNReal.ofReal p) P).toReal ≤
        ‖σ 0‖ + L * (eLpNorm f (ENNReal.ofReal p) P).toReal :=
  memLp_and_norm_comp_le_of_linear_growth (norm_nonneg _) hLip.pos.le hLip.continuous_diffusion
    hLip.norm_diffusion_le hp hf

/-- Essential-supremum `L^p(Ω)` bound on `[0, T]` for `b ∘ Y`. -/
theorem HasLipschitzSVECoeffs.essSup_drift_le_sveCoeffBoundDrift [IsProbabilityMeasure P]
    (hLip : HasLipschitzSVECoeffs b σ L) (hp : 1 ≤ p)
    (hfin : essSup (fun t : ℝ≥0 ↦ eLpNorm (Y t) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) :
    essSup (fun t : ℝ≥0 ↦ eLpNorm (fun ω ↦ b (Y t ω)) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤
        ENNReal.ofReal (sveCoeffBoundDrift P b L Y p T) :=
  essSup_le_of_ae_le _
    ((ENNReal.ae_le_essSup (fun t : ℝ≥0 ↦ eLpNorm (Y t) (ENNReal.ofReal p) P)).mono fun t ht ↦
      let ⟨hm, hle⟩ := hLip.memLp_and_norm_drift_comp_le hp (ht.trans_lt hfin)
      (ENNReal.ofReal_toReal hm.eLpNorm_ne_top).symm.trans_le (ENNReal.ofReal_le_ofReal
        (hle.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne ht) hLip.pos.le)))))

/-- Essential-supremum `L^p(Ω)` bound on `[0, T]` for `σ ∘ Y`. -/
theorem HasLipschitzSVECoeffs.essSup_diffusion_le_sveCoeffBoundDiffusion [IsProbabilityMeasure P]
    (hLip : HasLipschitzSVECoeffs b σ L) (hp : 1 ≤ p)
    (hfin : essSup (fun t : ℝ≥0 ↦ eLpNorm (Y t) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) :
    essSup (fun t : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Y t ω)) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤
        ENNReal.ofReal (sveCoeffBoundDiffusion P σ L Y p T) :=
  essSup_le_of_ae_le _
    ((ENNReal.ae_le_essSup (fun t : ℝ≥0 ↦ eLpNorm (Y t) (ENNReal.ofReal p) P)).mono fun t ht ↦
      let ⟨hm, hle⟩ := hLip.memLp_and_norm_diffusion_comp_le hp (ht.trans_lt hfin)
      (ENNReal.ofReal_toReal hm.eLpNorm_ne_top).symm.trans_le (ENNReal.ofReal_le_ofReal
        (hle.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne ht) hLip.pos.le)))))

/-- `C^0([0, T]; L^p(Ω))` linear-growth bound for `b ∘ Y` and `σ ∘ Y`. -/
theorem HasLipschitzSVECoeffs.c0LpNorm_drift_and_diffusion_le [IsProbabilityMeasure P]
    (hLip : HasLipschitzSVECoeffs b σ L) (hp : 1 ≤ p) (hfin : eC0LpNorm P Y p T < ⊤) :
    (eC0LpNorm P (fun t ω ↦ b (Y t ω)) p T < ⊤ ∧
      c0LpNorm P (fun t ω ↦ b (Y t ω)) p T ≤ ‖b 0‖ + L * c0LpNorm P Y p T) ∧
    (eC0LpNorm P (fun t ω ↦ σ (Y t ω)) p T < ⊤ ∧
      c0LpNorm P (fun t ω ↦ σ (Y t ω)) p T ≤ ‖σ 0‖ + L * c0LpNorm P Y p T) := by
  have hb := eC0LpNorm_le_and_c0LpNorm_le (P := P) (X := fun t ω ↦ b (Y t ω)) (p := p) (T := T)
    (M := ‖b 0‖ + L * c0LpNorm P Y p T)
    (add_nonneg (norm_nonneg _) (mul_nonneg hLip.pos.le (c0LpNorm_nonneg _ _ _ _))) fun t ht ↦
      let ⟨hm, hle⟩ :=
        hLip.memLp_and_norm_drift_comp_le hp ((eLpNorm_le_eC0LpNorm ht).trans_lt hfin)
      ⟨hm, hle.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (toReal_eLpNorm_le_c0LpNorm hfin ht) hLip.pos.le))⟩
  have hσ := eC0LpNorm_le_and_c0LpNorm_le (P := P) (X := fun t ω ↦ σ (Y t ω)) (p := p) (T := T)
    (M := ‖σ 0‖ + L * c0LpNorm P Y p T)
    (add_nonneg (norm_nonneg _) (mul_nonneg hLip.pos.le (c0LpNorm_nonneg _ _ _ _))) fun t ht ↦
      let ⟨hm, hle⟩ :=
        hLip.memLp_and_norm_diffusion_comp_le hp ((eLpNorm_le_eC0LpNorm ht).trans_lt hfin)
      ⟨hm, hle.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (toReal_eLpNorm_le_c0LpNorm hfin ht) hLip.pos.le))⟩
  exact ⟨⟨hb.1.trans_lt ENNReal.ofReal_lt_top, hb.2⟩,
    ⟨hσ.1.trans_lt ENNReal.ofReal_lt_top, hσ.2⟩⟩

end CoeffBounds

/-- Bridge identifying `eLpNormEssSup` on `Set.Icc 0 T` with `essSup` wrt `nnvolume` on
`Set.Icc 0 T.toNNReal` for measurable `F : ℝ≥0 → ℝ≥0∞`. -/
theorem essSup_nnvolume_Icc_eq_eLpNormEssSup {F : ℝ≥0 → ℝ≥0∞} {T : ℝ} (hT : 0 ≤ T)
    (hFm : Measurable F) :
    eLpNormEssSup (fun u : ℝ ↦ F u.toNNReal) (volume.restrict (Set.Icc 0 T)) =
      essSup F (nnvolume.restrict (Set.Icc 0 T.toNNReal)) := by
  have hmp : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Set.Icc 0 T.toNNReal))
      (volume.restrict (Set.Icc 0 T)) := ⟨NNReal.continuous_coe.measurable, by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc 0 T = Set.Icc 0 T.toNNReal := by
      ext u; simp [Real.le_toNNReal_iff_coe_le hT]
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Icc,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.2 fun u (hu : u ∈ Set.Icc 0 T) ↦ hu.1]⟩
  change essSup (F ∘ Real.toNNReal) (volume.restrict (Set.Icc 0 T)) = _
  rw [← hmp.map_eq, essSup_map_measure (hFm.comp measurable_real_toNNReal).aemeasurable
    NNReal.continuous_coe.measurable.aemeasurable]
  exact essSup_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦ by
    simp [Function.comp_apply, Real.toNNReal_coe])

/-- Measurability of `u ↦ eLpNorm (V u) q P` for any strongly progressive process `V` into a
second-countable Borel normed space. -/
theorem measurable_eLpNorm_of_isStronglyProgressive {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [SFinite P] {ℱ : Filtration ℝ≥0 mΩ} {V : ℝ≥0 → Ω → E}
    (hVp : IsStronglyProgressive ℱ V) (q : ℝ≥0∞) :
    Measurable (fun u : ℝ≥0 ↦ eLpNorm (V u) q P) := by
  have hVm : Measurable (Function.uncurry V) := hVp.isProgressive.measurable
  rw [show (fun u : ℝ≥0 ↦ eLpNorm (V u) q P) = fun u ↦ eLpNorm
    (fun ω ↦ ‖Function.uncurry V (u, ω)‖ₑ) q P from funext fun u ↦
      (eLpNorm_eNorm (V u) hVm.of_uncurry_left.aestronglyMeasurable).symm]
  exact hVm.eNorm.eLpNorm_prod_right (ν := P) (p := q)

/-- Measurability of `u ↦ eLpNorm (Z u) q P` (with Frobenius norm) for any strongly progressive
matrix-valued process `Z`. -/
theorem measurable_eLpNorm_matrix_of_isStronglyProgressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {m d : ℕ} {P : Measure Ω} [SFinite P] {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} (hZp : IsStronglyProgressive ℱ Z) (q : ℝ≥0∞) :
    Measurable (fun u : ℝ≥0 ↦ eLpNorm (Z u) q P) := by
  rw [show (fun u : ℝ≥0 ↦ eLpNorm (Z u) q P) =
    fun u ↦ eLpNorm (fun ω ↦ matToL2 (Z u ω)) q P from
      funext fun u ↦ (eLpNorm_matToL2_comp (Z u) q P).symm]
  exact measurable_eLpNorm_of_isStronglyProgressive
    (fun S ↦ continuous_matToL2.comp_stronglyMeasurable (hZp S)) q

/-- Every marginal `Y t` of a strongly progressive process is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_eval_of_isStronglyProgressive {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [TopologicalSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → E} (hYp : IsStronglyProgressive ℱ Y) (t : ℝ≥0) :
    AEStronglyMeasurable (Y t) P :=
  (((hYp t).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le t))).comp_measurable
    ((measurable_const (a := (⟨t, le_rfl⟩ : Set.Iic t))).prodMk measurable_id)).aestronglyMeasurable

/-- Minkowski–Bochner `L^p(Ω)` estimate on `(s, t)` (`0 ≤ s ≤ t ≤ T`) for deterministic Volterra
integrals of a strongly progressive process `V` with finite `essSup` of `eLpNorm` on `[0, T]`. -/
theorem norm_lp_bochnerVolterra_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {K : ℝ → ℝ → ℝ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {s t T p : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) (hp : 1 ≤ p) (hKm : Measurable (K t))
    (hK1 : MemLp (K t) 1 (volume.restrict (Set.Ioo s t))) (hVp : IsStronglyProgressive ℱ V)
    (hV_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (V u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) :
    (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ K t u • V u.toNNReal ω) (Set.Ioo s t) volume) ∧
      MemLp (fun ω ↦ ∫ u in Set.Ioo s t, K t u • V u.toNNReal ω) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ ∫ u in Set.Ioo s t, K t u • V u.toNNReal ω) (ENNReal.ofReal p) P).toReal ≤
        ∫ u in Set.Ioo s t, |K t u| * (eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hVm : Measurable (Function.uncurry V) := hVp.isProgressive.measurable
  have hFn_m := measurable_eLpNorm_of_isStronglyProgressive (P := P) hVp (ENNReal.ofReal p)
  have hV_ess_real : eLpNormEssSup (fun u : ℝ ↦ eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P)
      (volume.restrict (Set.Icc 0 T)) < ⊤ := by
    rwa [essSup_nnvolume_Icc_eq_eLpNormEssSup (hs.trans (hst.trans htT)) hFn_m]
  let ν := volume.restrict (Set.Ioo s t)
  have hae_le : ∀ᵐ u ∂ν, eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P ≤ eLpNormEssSup
      (fun r : ℝ ↦ eLpNorm (V r.toNNReal) (ENNReal.ofReal p) P) (volume.restrict (Set.Icc 0 T)) :=
    ((ae_le_eLpNormEssSup (f := fun r : ℝ ↦ eLpNorm (V r.toNNReal) (ENNReal.ofReal p) P)
      (μ := volume.restrict (Set.Icc 0 T))).filter_mono (ae_mono (Measure.restrict_mono
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hs htT)) le_rfl))).mono fun _ hu ↦
          (eNorm_eq_self _).symm.trans_le hu
  let F (ω : Ω) (u : ℝ) : EuclideanSpace ℝ (Fin m) := K t u • V u.toNNReal ω
  have hF_m : Measurable (Function.uncurry F) := (hKm.comp measurable_snd).smul
    (hVm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
  have hmink : (∫⁻ ω, (∫⁻ u, ‖F ω u‖ₑ ∂ν) ^ p ∂P) ^ (1 / p) ≤
      ∫⁻ u, ENNReal.ofReal |K t u| * eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P ∂ν := by
    refine (TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := ν) (f := fun ω u ↦ ‖F ω u‖ₑ)
      hF_m.eNorm.aemeasurable hp).trans (lintegral_mono fun u ↦ ?_)
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := ENNReal.ofReal p) (μ := P)
      hp_ne0 ENNReal.ofReal_ne_top (f := K t u • V u.toNNReal)
      (hF_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp0.le] at he
    dsimp only [F]
    change (∫⁻ x, ‖(K t u • V u.toNNReal) x‖ₑ ^ p ∂P) ^ (1 / p) ≤ _
    rw [← he, ← Real.eNorm_eq_ofReal_abs]
    exact eLpNorm_const_smul_le
  have hK_int : IntegrableOn (fun u ↦ |K t u|) (Set.Ioo s t) volume :=
    (memLp_one_iff_integrable.1 hK1).norm
  have hInt_rhs : IntegrableOn
      (fun u ↦ |K t u| * (eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P).toReal)
      (Set.Ioo s t) volume :=
    (hK_int.mul_const ((eLpNormEssSup (fun r : ℝ ↦ eLpNorm (V r.toNNReal) (ENNReal.ofReal p) P)
      (volume.restrict (Set.Icc 0 T))).toReal)).mono' (hK_int.aestronglyMeasurable.mul
        ((hFn_m.comp measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
      (hae_le.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hV_ess_real.ne hu) (abs_nonneg _))
  have hrhs_eq : ∫⁻ u, ENNReal.ofReal |K t u| * eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P ∂ν =
      ENNReal.ofReal (∫ u in Set.Ioo s t,
        |K t u| * (eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P).toReal) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt_rhs (.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr_ae (hae_le.mono fun u hu ↦ by
      dsimp only
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal (hu.trans_lt hV_ess_real).ne])
  have hpow_lt : ∫⁻ ω, (∫⁻ u, ‖F ω u‖ₑ ∂ν) ^ p ∂P < ⊤ := by
    by_contra htop; rw [not_lt_top_iff] at htop
    have hlt := (hmink.trans_eq hrhs_eq).trans_lt ENNReal.ofReal_lt_top
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)] at hlt; exact lt_irrefl _ hlt
  have hae_int : ∀ᵐ ω ∂P, IntegrableOn (F ω) (Set.Ioo s t) volume :=
    (ae_lt_top' (hF_m.eNorm.lintegral_prod_right'.pow_const p).aemeasurable hpow_lt.ne).mono
      fun ω hω ↦ ⟨(hF_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.2 (by
          dsimp only [Function.uncurry] at hω; by_contra ht; rw [not_lt_top_iff] at ht
          rw [ht, ENNReal.top_rpow_of_pos hp0] at hω; exact lt_irrefl _ hω)⟩
  have hI_sm : StronglyMeasurable (fun ω ↦ ∫ u in Set.Ioo s t, K t u • V u.toNNReal ω) :=
    hF_m.stronglyMeasurable.integral_prod_right' (ν := ν)
  have heLp_le : eLpNorm (fun ω ↦ ∫ u in Set.Ioo s t, K t u • V u.toNNReal ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (∫ u in Set.Ioo s t,
        |K t u| * (eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P).toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hI_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    exact (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦
      ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm (F ω)) hp0.le)
      (one_div_pos.2 hp0).le).trans (hmink.trans_eq hrhs_eq)
  exact ⟨hae_int, heLp_le.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
      (ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity))⟩

/-- Dimension-free Volterra BDG `L^p(Ω)` estimate on any slice `(s, t)` (`0 ≤ s ≤ t ≤ T`, `2 ≤ p`)
from `MemLp (K t) 2 (volume.restrict (Set.Ioo s t))` and finite `essSup` of `eLpNorm` on
`[0, T]`. -/
theorem norm_lp_volterraStochIntegralOn_slice_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω))
    {K : ℝ → ℝ → ℝ} {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t T p : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (hp : 2 ≤ p) (hKm : Measurable (K t))
    (hK2 : MemLp (K t) 2 (volume.restrict (Set.Ioo s t))) (hZp : IsStronglyProgressive ℱ Z)
    (hZ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) :
    VolterraStochIntegrable ℱ P K Z s t ∧
      MemLp (volterraStochIntegralOn hW K Z s t) (ENNReal.ofReal p) P ∧
      (eLpNorm (volterraStochIntegralOn hW K Z s t) (ENNReal.ofReal p) P).toReal ≤
        Real.sqrt (sveBdgConst p) * Real.sqrt (∫ u in Set.Ioo s t,
          |K t u| ^ 2 * (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) := by
  have := hW.isProbabilityMeasure
  have hFn_m := measurable_eLpNorm_matrix_of_isStronglyProgressive (P := P) hZp (ENNReal.ofReal p)
  have hZ_ess_r : eLpNormEssSup (fun u : ℝ ↦ eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P)
      (volume.restrict (Set.Icc 0 T)) < ⊤ := by
    rwa [essSup_nnvolume_Icc_eq_eLpNormEssSup (hs.trans (hst.trans htT)) hFn_m]
  have hae_le : ∀ᵐ u ∂volume.restrict (Set.Ioo s t),
      eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P ≤ eLpNormEssSup
        (fun r : ℝ ↦ eLpNorm (Z r.toNNReal) (ENNReal.ofReal p) P)
        (volume.restrict (Set.Icc 0 T)) :=
    ((ae_le_eLpNormEssSup (f := fun r : ℝ ↦ eLpNorm (Z r.toNNReal) (ENNReal.ofReal p) P)
      (μ := volume.restrict (Set.Icc 0 T))).filter_mono (ae_mono (Measure.restrict_mono
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hs htT)) le_rfl))).mono fun _ hu ↦
          (eNorm_eq_self _).symm.trans_le hu
  have hK_int : IntegrableOn (fun u ↦ |K t u| ^ 2) (Set.Ioo s t) volume := by
    simp_rw [sq_abs]; exact hK2.integrable_sq
  refine norm_lp_volterraStochIntegralOn_le_bdg hW hc hs hst hp hKm hZp
    (hae_le.mono fun u hu _ ↦ hu.trans_lt hZ_ess_r)
    ((hK_int.mul_const ((eLpNormEssSup (fun r : ℝ ↦ eLpNorm (Z r.toNNReal) (ENNReal.ofReal p) P)
      (volume.restrict (Set.Icc 0 T))).toReal ^ 2)).mono'
      (hK_int.aestronglyMeasurable.mul
        (((hFn_m.comp measurable_real_toNNReal).ennreal_toReal.pow_const 2
          ).aestronglyMeasurable.restrict)) <|
      hae_le.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hZ_ess_r.ne hu) 2)
          (sq_nonneg _))

/-- Small-slab coupled `L¹`–`L²` Volterra integral bound on `[0, T]`. -/
theorem volterra_slab_bound {T η_T α_T C₁ C₂ : ℝ} (hT : 0 < T) (hη : 0 < η_T)
    (hα : α_T ∈ Set.Ioc 0 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : Measurable (Function.uncurry K₁)) (hK₂m : Measurable (Function.uncurry K₂))
    (hslice : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      MemLpSlicePair (K₁ t) (K₂ t) s t (η_T * (t - s) ^ α_T)) :
    ∃ δ > 0, ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → t - s ≤ δ → ∀ (g : ℝ → ℝ) {M₁ M₂ : ℝ},
      0 ≤ M₁ → 0 ≤ M₂ → (∀ᵐ u ∂volume.restrict (Set.Ioo 0 s), 0 ≤ g u ∧ g u ≤ M₁) →
      (∀ᵐ u ∂volume.restrict (Set.Ioo s t), 0 ≤ g u ∧ g u ≤ M₂) →
      C₁ * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
        C₂ * Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2) ≤
        (C₁ + C₂) * (η_T * T ^ α_T) * M₁ + (1 / 2) * M₂ := by
  have hα0 : 0 < α_T := hα.1
  let C : ℝ := C₁ + C₂ + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := min T ((2 * C * η_T) ^ (-1 / α_T))
  have hδ : 0 < δ := lt_min hT (Real.rpow_pos_of_pos (by positivity) _)
  have hcδ : (C₁ + C₂) * (η_T * δ ^ α_T) ≤ 1 / 2 := by
    have hpow : ((2 * C * η_T) ^ (-1 / α_T)) ^ α_T = (2 * C * η_T)⁻¹ := by
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ (-1) hα0.ne', Real.rpow_neg_one]
    exact (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow hδ.le (min_le_right _ _) hα0.le).trans_eq hpow) hη.le)
        hC.le).trans_eq (by field_simp))
  refine ⟨δ, hδ, fun {s t} hs hst htT htsδ g {M₁ M₂} hM₁ hM₂ hg1 hg2 ↦ ?_⟩
  have hsub_u : Set.Ioo 0 t ⊆ Set.Icc 0 s ∪ Set.Icc s t := fun u hu ↦
    (le_total u s).imp (fun h ↦ ⟨hu.1.le, h⟩) fun h ↦ ⟨h, hu.2.le⟩
  have hq_int (q : ℝ) (hq : 0 < q) {K : ℝ → ℝ} (hKm : Measurable K) {a b a' b' M B : ℝ}
      (hsub_ab : Set.Ioo a b ⊆ Set.Ioo a' b') (hM : 0 ≤ M) (hB : 0 ≤ B)
      (hg_ab : ∀ᵐ u ∂volume.restrict (Set.Ioo a b), 0 ≤ g u ∧ g u ≤ M)
      (hl : ∫⁻ u in Set.Ioo a' b', ‖K u‖ₑ ^ q ≤ ENNReal.ofReal (B ^ q)) :
      ∫⁻ u in Set.Ioo a b, ‖|K u| ^ q * g u ^ q‖ₑ ≤ ENNReal.ofReal ((M * B) ^ q) := by
    have hpt : ∀ᵐ u ∂volume.restrict (Set.Ioo a b),
        ‖|K u| ^ q * g u ^ q‖ₑ ≤ ENNReal.ofReal (M ^ q) * ‖K u‖ₑ ^ q :=
      hg_ab.mono fun u ⟨h0, hu⟩ ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) q)
          (Real.rpow_nonneg h0 q)), Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hM q)]
        have hmul : |K u| ^ q * g u ^ q ≤ M ^ q * |K u| ^ q := by
          rw [mul_comm (M ^ q)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hu hq.le)
            (Real.rpow_nonneg (abs_nonneg _) q)
        exact ENNReal.ofReal_le_ofReal hmul
    refine ((lintegral_mono_ae hpt).trans (lintegral_mono_set hsub_ab)).trans ?_
    rw [lintegral_const_mul _ (hKm.eNorm.pow_const q)]
    refine (mul_le_mul_of_nonneg_left hl zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM q), ← Real.mul_rpow hM hB]
  have hl1 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
      ∫⁻ u in Set.Ioo a b, ‖K₁ b u‖ₑ ^ (1 : ℝ) ≤
        ENNReal.ofReal ((η_T * (b - a) ^ α_T) ^ (1 : ℝ)) := by
    rcases (hslice a b ha hab hbT).1 with ⟨hmem, hbd⟩
    simpa [ENNReal.rpow_one] using
      (eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable).symm.trans_le
        (by rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal hbd)
  have hl2 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
      ∫⁻ u in Set.Ioo a b, ‖K₂ b u‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((η_T * (b - a) ^ α_T) ^ (2 : ℝ)) := by
    rcases (hslice a b ha hab hbT).2 with ⟨hmem, hbd⟩
    have hle : eLpNorm (K₂ b) 2 (volume.restrict (Set.Ioo a b)) ≤
        ENNReal.ofReal (η_T * (b - a) ^ α_T) := by
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal hbd
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmem.aestronglyMeasurable, ENNReal.toReal_ofNat] at hle
    have hsq := ENNReal.rpow_le_rpow hle zero_le_two
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hη.le (Real.rpow_nonneg (sub_nonneg.2 hab) _))
        zero_le_two] at hsq
  have hKT_le (q : ℝ) (hq : 0 ≤ q) :
      ENNReal.ofReal ((η_T * (t - 0) ^ α_T) ^ q) ≤ ENNReal.ofReal ((η_T * T ^ α_T) ^ q) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (mul_nonneg hη.le (Real.rpow_nonneg (sub_nonneg.2 (hs.trans hst)) _))
      (mul_le_mul_of_nonneg_left
        (by rw [sub_zero]; exact Real.rpow_le_rpow (hs.trans hst) htT hα0.le) hη.le) hq)
  have hKδ_le (q : ℝ) (hq : 0 ≤ q) :
      ENNReal.ofReal ((η_T * (t - s) ^ α_T) ^ q) ≤ ENNReal.ofReal ((η_T * δ ^ α_T) ^ q) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (mul_nonneg hη.le (Real.rpow_nonneg (sub_nonneg.2 hst) _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.2 hst) htsδ hα0.le) hη.le) hq)
  have h1 : 0 ≤ M₁ * (η_T * T ^ α_T) :=
    mul_nonneg hM₁ (mul_nonneg hη.le (Real.rpow_nonneg hT.le _))
  have h2 : 0 ≤ M₂ * (η_T * δ ^ α_T) :=
    mul_nonneg hM₂ (mul_nonneg hη.le (Real.rpow_nonneg hδ.le _))
  have hBT : 0 ≤ η_T * T ^ α_T := mul_nonneg hη.le (Real.rpow_nonneg hT.le _)
  have hBδ : 0 ≤ η_T * δ ^ α_T := mul_nonneg hη.le (Real.rpow_nonneg hδ.le _)
  have hB1 : ∫ u in Set.Ioo 0 t, |K₁ t u| * g u ≤ M₁ * (η_T * T ^ α_T) + M₂ * (η_T * δ ^ α_T) := by
    have hL : ∫⁻ u in Set.Ioo 0 t, ‖|K₁ t u| * g u‖ₑ ≤
        ENNReal.ofReal (M₁ * (η_T * T ^ α_T) + M₂ * (η_T * δ ^ α_T)) := by
      refine ((lintegral_mono_set hsub_u).trans ((lintegral_union_le _ _ _).trans_eq (by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
          Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]))).trans ?_
      simpa only [Real.rpow_one, ENNReal.ofReal_add h1 h2] using add_le_add
        (hq_int 1 zero_lt_one hK₁m.of_uncurry_left (Set.Ioo_subset_Ioo_right hst) hM₁ hBT hg1
          ((hl1 le_rfl (hs.trans hst) htT).trans (hKT_le 1 zero_le_one)))
        (hq_int 1 zero_lt_one hK₁m.of_uncurry_left Subset.rfl hM₂ hBδ hg2
          ((hl1 hs hst htT).trans (hKδ_le 1 zero_le_one)))
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg h1 h2)).1 ((ENNReal.ofReal_le_ofReal
      (le_abs_self _)).trans
        (Real.eNorm_eq_ofReal_abs _ ▸ (eNorm_integral_le_lintegral_eNorm _).trans hL))
  have hB2 : Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2) ≤
      M₁ * (η_T * T ^ α_T) + M₂ * (η_T * δ ^ α_T) := by
    have hL : ∫⁻ u in Set.Ioo 0 t, ‖|K₂ t u| ^ 2 * g u ^ 2‖ₑ ≤
        ENNReal.ofReal ((M₁ * (η_T * T ^ α_T)) ^ 2 + (M₂ * (η_T * δ ^ α_T)) ^ 2) := by
      refine ((lintegral_mono_set hsub_u).trans ((lintegral_union_le _ _ _).trans_eq (by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
          Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]))).trans ?_
      simpa only [Real.rpow_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using add_le_add
        (hq_int 2 zero_lt_two hK₂m.of_uncurry_left (Set.Ioo_subset_Ioo_right hst) hM₁ hBT hg1
          ((hl2 le_rfl (hs.trans hst) htT).trans (hKT_le 2 zero_le_two)))
        (hq_int 2 zero_lt_two hK₂m.of_uncurry_left Subset.rfl hM₂ hBδ hg2
          ((hl2 hs hst htT).trans (hKδ_le 2 zero_le_two)))
    have hJ : ∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2 ≤
        (M₁ * (η_T * T ^ α_T)) ^ 2 + (M₂ * (η_T * δ ^ α_T)) ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((ENNReal.ofReal_le_ofReal
        (le_abs_self _)).trans
          (Real.eNorm_eq_ofReal_abs _ ▸ (eNorm_integral_le_lintegral_eNorm _).trans hL))
    exact (Real.sqrt_le_sqrt (hJ.trans (by nlinarith : _ ≤
      (M₁ * (η_T * T ^ α_T) + M₂ * (η_T * δ ^ α_T)) ^ 2))).trans_eq
        (Real.sqrt_sq (add_nonneg h1 h2))
  calc C₁ * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
        C₂ * Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2)
      ≤ C₁ * (M₁ * (η_T * T ^ α_T) + M₂ * (η_T * δ ^ α_T)) +
          C₂ * (M₁ * (η_T * T ^ α_T) + M₂ * (η_T * δ ^ α_T)) := by gcongr
    _ = (C₁ + C₂) * (η_T * T ^ α_T) * M₁ + ((C₁ + C₂) * (η_T * δ ^ α_T)) * M₂ := by ring
    _ ≤ (C₁ + C₂) * (η_T * T ^ α_T) * M₁ + (1 / 2) * M₂ := by gcongr

private lemma slab_step_gap_le {T δ : ℝ} (hδ : 0 < δ) {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc 0 (min T ((k + 1 : ℕ) * δ))) : t - min t (min T (k * δ)) ≤ δ := by
  by_cases hkT : (k : ℝ) * δ ≤ T
  · rw [min_eq_right hkT]
    rcases le_total t ((k : ℝ) * δ) with h | h
    · simp [min_eq_left h, hδ.le]
    · have htk1 : t ≤ (k + 1 : ℕ) * δ := ht.2.trans (min_le_right _ _)
      rw [min_eq_right h]; push_cast at htk1; linarith
  · rw [min_eq_left (le_of_not_ge hkT), min_eq_left (ht.2.trans (min_le_left _ _)), sub_self]
    exact hδ.le

/-- Geometric `(3 / 4)^n` Picard-iteration decay on `[0, T]` via small-slab Volterra induction. -/
theorem volterra_slab_seq_geom {T η_T α_T C₁ C₂ : ℝ} (hT : 0 < T) (hη : 0 < η_T)
    (hα : α_T ∈ Set.Ioc 0 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : Measurable (Function.uncurry K₁)) (hK₂m : Measurable (Function.uncurry K₂))
    (hslice : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      MemLpSlicePair (K₁ t) (K₂ t) s t (η_T * (t - s) ^ α_T)) {g : ℕ → ℝ → ℝ} {B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (hg0 : ∀ n u, 0 ≤ g n u) (hg_init : ∀ t ∈ Set.Icc 0 T, g 0 t ≤ B₀)
    (hg_step : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, g (n + 1) t ≤
      C₁ * (∫ u in Set.Ioo 0 t, |K₁ t u| * g n u) +
        C₂ * Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g n u ^ 2)) :
    ∃ A ≥ 0, ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, g n t ≤ A * (3 / 4) ^ n := by
  obtain ⟨δ, hδ, hslab⟩ := volterra_slab_bound hT hη hα hC₁ hC₂ hK₁m hK₂m hslice
  let KT : ℝ := (C₁ + C₂) * (η_T * T ^ α_T)
  have hKT : 0 ≤ KT := by dsimp [KT]; positivity
  let W : ℝ := 4 * KT + 1
  have hW1 : 1 ≤ W := by dsimp [W]; linarith
  let a (k : ℕ) : ℝ := min T (k * δ)
  have hind (n : ℕ) : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 (a k), g n t ≤ B₀ * W ^ k * (3 / 4) ^ n := by
    induction n with
    | zero =>
      intro k t ht
      have h0 : g 0 t ≤ B₀ * W ^ k :=
        (hg_init t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).trans
          (le_mul_of_one_le_right hB₀ (one_le_pow₀ hW1))
      simpa using h0
    | succ n ih =>
      intro k; rcases k with _ | k
      · intro t ht
        have ht0 : t = 0 := le_antisymm (ht.2.trans (by simp [a, hT.le])) ht.1
        subst ht0
        have hstep0 : g (n + 1) 0 ≤ 0 := by
          simpa only [Set.Ioo_self, setIntegral_empty, mul_zero, Real.sqrt_zero, add_zero] using
            hg_step n 0 ⟨le_rfl, hT.le⟩
        exact hstep0.trans (by positivity)
      · intro t ht
        refine (hg_step n t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).trans
          ((hslab (le_min ht.1 (le_min hT.le (by positivity))) (min_le_left _ _)
            (ht.2.trans (min_le_left _ _)) (slab_step_gap_le hδ ht) (g n)
            (by positivity) (by positivity)
            ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
              ⟨hg0 n u, ih k u ⟨hu.1.le, hu.2.le.trans (min_le_right _ _)⟩⟩)
            ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ⟨hg0 n u,
              ih (k + 1) u ⟨(le_min ht.1 (le_min hT.le (by positivity))).trans hu.1.le,
                hu.2.le.trans ht.2⟩⟩)).trans ?_)
        have hKW : KT ≤ (1 / 4) * W := by dsimp [W]; linarith
        calc KT * (B₀ * W ^ k * (3 / 4) ^ n) + 1 / 2 * (B₀ * W ^ (k + 1) * (3 / 4) ^ n)
            ≤ (1 / 4 * W) * (B₀ * W ^ k * (3 / 4) ^ n) +
                1 / 2 * (B₀ * W ^ (k + 1) * (3 / 4) ^ n) := by gcongr
          _ = B₀ * W ^ (k + 1) * (3 / 4) ^ (n + 1) := by ring
  let m := ⌈T / δ⌉₊
  have ha_top : a m = T := min_eq_left ((div_le_iff₀ hδ).1 (Nat.le_ceil _))
  exact ⟨B₀ * W ^ m, by positivity, fun n t ht ↦ hind n m t (ha_top.symm ▸ ht)⟩

/-- Pointwise vanishing on `[0, T]` for any bounded non-negative function satisfying the coupled
`L¹`–`L²` Volterra integral inequality at every `t ∈ [0, T]`. -/
theorem volterra_slab_eq_zero {T η_T α_T C₁ C₂ B₀ : ℝ} (hT : 0 < T) (hη : 0 < η_T)
    (hα : α_T ∈ Set.Ioc 0 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : Measurable (Function.uncurry K₁)) (hK₂m : Measurable (Function.uncurry K₂))
    (hslice : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      MemLpSlicePair (K₁ t) (K₂ t) s t (η_T * (t - s) ^ α_T)) {g : ℝ → ℝ}
    (hB₀ : 0 ≤ B₀) (hg0 : ∀ u, 0 ≤ g u) (hg_bdd : ∀ t ∈ Set.Icc 0 T, g t ≤ B₀)
    (hg_ineq : ∀ t ∈ Set.Icc 0 T, g t ≤
      C₁ * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
        C₂ * Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2)) :
    ∀ t ∈ Set.Icc 0 T, g t = 0 := by
  obtain ⟨A, _, hA⟩ := volterra_slab_seq_geom hT hη hα hC₁ hC₂ hK₁m hK₂m hslice
    (g := fun _ ↦ g) hB₀ (fun _ ↦ hg0) hg_bdd (fun _ ↦ hg_ineq)
  have ht0 : Tendsto (fun n : ℕ ↦ A * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := A)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  exact fun t ht ↦ le_antisymm (ge_of_tendsto ht0 (Eventually.of_forall fun n ↦ hA n t ht)) (hg0 t)

/-- Almost-everywhere vanishing on `[0, T]` for any `essSup`-bounded non-negative function
satisfying the coupled `L¹`–`L²` Volterra integral inequality almost everywhere on `[0, T]`. -/
theorem volterra_slab_ae_zero {T η_T α_T C₁ C₂ : ℝ} (hT : 0 < T) (hη : 0 < η_T)
    (hα : α_T ∈ Set.Ioc 0 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : Measurable (Function.uncurry K₁)) (hK₂m : Measurable (Function.uncurry K₂))
    (hslice : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      MemLpSlicePair (K₁ t) (K₂ t) s t (η_T * (t - s) ^ α_T)) {g : ℝ → ℝ}
    (hg0 : ∀ u, 0 ≤ g u)
    (hg_ess : essSup (fun u ↦ ENNReal.ofReal (g u)) (volume.restrict (Set.Icc 0 T)) < ⊤)
    (hg_ineq : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), g t ≤
      C₁ * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
        C₂ * Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2)) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), g t = 0 := by
  classical
  let E := essSup (fun u ↦ ENNReal.ofReal (g u)) (volume.restrict (Set.Icc 0 T))
  have hgood : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), g t ≤ E.toReal ∧
      g t ≤ C₁ * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
        C₂ * Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2) :=
    (ENNReal.ae_le_essSup (fun u ↦ ENNReal.ofReal (g u))).mp (hg_ineq.mono fun t hin hle ↦
      ⟨(ENNReal.toReal_ofReal (hg0 t)) ▸ ENNReal.toReal_mono hg_ess.ne hle, hin⟩)
  obtain ⟨N, hsub_N, hN_m, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hvolN : volume (N ∩ Set.Icc 0 T) = 0 := by rwa [Measure.restrict_apply hN_m] at hN0
  let g₀ (u : ℝ) : ℝ := if u ∈ Set.Icc 0 T ∧ u ∉ N then g u else 0
  have hg₀_nn (u : ℝ) : 0 ≤ g₀ u := by dsimp [g₀]; split_ifs <;> simp [hg0 u]
  have hg_eq (t : ℝ) (ht : t ≤ T) : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 t), g u = g₀ u := by
    have h0 : (volume.restrict (Set.Ioo 0 t)) (N ∩ Set.Icc 0 T) = 0 :=
      measure_mono_null Set.inter_subset_left (by
        rw [Measure.restrict_apply hN_m]
        exact measure_mono_null (Set.inter_subset_inter_right _
          (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht))) hvolN)
    filter_upwards [compl_mem_ae_iff.2 h0, ae_restrict_mem measurableSet_Ioo] with u huN hu
    have hun : u ∉ N := fun h ↦ huN ⟨h, hu.1.le, hu.2.le.trans ht⟩
    simp [g₀, hu.1.le, hu.2.le.trans ht, hun]
  have hg₀_zero := volterra_slab_eq_zero hT hη hα hC₁ hC₂ hK₁m hK₂m hslice
    (B₀ := E.toReal) ENNReal.toReal_nonneg hg₀_nn
    (fun t _ ↦ by
      dsimp [g₀]; split_ifs with h
      · exact (not_not.1 fun hn ↦ h.2 (hsub_N hn)).1
      · exact ENNReal.toReal_nonneg)
    (fun t ht ↦ by
      have h1 : (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) = ∫ u in Set.Ioo 0 t, |K₁ t u| * g₀ u :=
        integral_congr_ae ((hg_eq t ht.2).mono fun u hu ↦ by dsimp only; rw [hu])
      have h2 : (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2) =
          ∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g₀ u ^ 2 :=
        integral_congr_ae ((hg_eq t ht.2).mono fun u hu ↦ by dsimp only; rw [hu])
      dsimp only [g₀]; split_ifs with h
      · exact h1 ▸ h2 ▸ (not_not.1 fun hn ↦ h.2 (hsub_N hn)).2
      · exact add_nonneg (mul_nonneg hC₁ (setIntegral_nonneg measurableSet_Ioo fun u _ ↦
          mul_nonneg (abs_nonneg _) (hg₀_nn u))) (mul_nonneg hC₂ (Real.sqrt_nonneg _)))
  filter_upwards [compl_mem_ae_iff.2 hN0, ae_restrict_mem measurableSet_Icc] with t htN ht
  have hgt := hg₀_zero t ht
  rwa [show g₀ t = g t by simp [g₀, ht.1, ht.2, show t ∉ N from htN]] at hgt

/-- Almost-sure convergence and geometric `L^q(Ω)` tail bound for a sequence `W : ℕ → Ω → E` in a
complete Borel normed space with geometrically decaying `L^q(Ω)` increments. -/
theorem ae_tendsto_and_eLpNorm_limUnder_of_geom {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hWm : ∀ k, AEStronglyMeasurable (W k) P) {q : ℝ} (hq : 1 ≤ q) {A r : ℝ} (hA : 0 ≤ A)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ k, eLpNorm (W (k + 1) - W k) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (A * r ^ k)) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ W k ω) atTop (𝓝 (limUnder atTop fun k ↦ W k ω))) ∧
      ∀ n, eLpNorm ((fun ω ↦ limUnder atTop fun k ↦ W k ω) - W n) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (A * r ^ n / (1 - r)) := by
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have htsum : ∫⁻ ω, ∑' k, ‖(W (k + 1) - W k) ω‖ₑ ∂P < ⊤ := by
    rw [lintegral_tsum fun k ↦ ((hWm (k + 1)).sub (hWm k)).aemeasurable.eNorm]
    refine (tsum_le_tsum (g := fun k ↦ ENNReal.ofReal (A * r ^ k)) fun k ↦ ?_).trans_lt ?_
    · rw [← eLpNorm_one_eq_lintegral_eNorm ((hWm (k + 1)).sub (hWm k))]
      exact (eLpNorm_le_eLpNorm_of_exponent_le hq1).trans (hstep k)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left A)]
      exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ W k ω) atTop (𝓝 (limUnder atTop fun k ↦ W k ω)) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦
      ((hWm (k + 1)).sub (hWm k)).aemeasurable.eNorm) htsum.ne] with ω hω
    have hcau : CauchySeq (fun k ↦ W k ω) := cauchySeq_of_summable_dist (by
      have hs : Summable (fun k ↦ (‖(W (k + 1) - W k) ω‖₊ : ℝ)) := by
        simpa only [NNReal.summable_coe] using ENNReal.tsum_coe_ne_top_iff_summable.1 hω.ne
      exact hs.congr fun k ↦ by rw [dist_comm, dist_eq_norm]; rfl)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
    simpa only [hy.limUnder_eq] using hy
  refine ⟨hae, fun n ↦ ?_⟩
  have htail (m : ℕ) : eLpNorm (W (n + m) - W n) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (A * r ^ n * (1 - r ^ m) / (1 - r)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hdecomp : W (n + (m + 1)) - W n =
          (W (n + m) - W n) + (W (n + m + 1) - W (n + m)) := by
        ext ω; simp only [Pi.sub_apply, Pi.add_apply]; abel_nf
      rw [hdecomp]
      refine (eLpNorm_add_le hq1).trans ((add_le_add ih (hstep (n + m))).trans ?_)
      have h1 : 0 ≤ A * r ^ n * (1 - r ^ m) / (1 - r) :=
        div_nonneg (mul_nonneg (mul_nonneg hA (pow_nonneg hr0 _))
          (sub_nonneg.2 (pow_le_one₀ hr0 hr1.le))) h1r.le
      rw [← ENNReal.ofReal_add h1 (mul_nonneg hA (pow_nonneg hr0 _))]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [pow_add, pow_succ]; field_simp; ring
  have hlim_m : AEStronglyMeasurable (fun ω ↦ limUnder atTop fun k ↦ W k ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hWm hae
  refine Lp.eLpNorm_le_of_ae_tendsto (f := fun N ω ↦ W N ω - W n ω) ?_
    (fun N ↦ (hWm N).sub (hWm n)) (hlim_m.sub (hWm n))
    (hae.mono fun ω hω ↦ hω.sub tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop n] with N hNn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNn
  refine (htail m).trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg hA (pow_nonneg hr0 _)) (sub_le_self 1 (pow_nonneg hr0 _))) h1r.le

end Papers.arxiv_2609_17472

end
