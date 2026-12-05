module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import Papers.arxiv_2610_14321.Caccioppoli
public import Papers.arxiv_2610_14321.FirstVariation
public import Papers.arxiv_2610_14321.Functional
public import Papers.arxiv_2610_14321.Integrand
public import Papers.arxiv_2610_14321.MeasureHelpers

/-!
# The Liouville Property for Entire Local Minimizers in `BV_loc(ℝ², ℝᴺ)`

This module establishes the main Liouville theorem (Theorem 1.2) and its pure-singular corollary
(Corollary 1.5) for entire local minimizers `u ∈ BV_loc(ℝ², ℝᴺ)` of relaxed variational
integrals `Ĵ[u, Ω]` with strictly convex integrands `f` of linear growth.

## Main declarations

* `Papers.«arxiv-2610.14321».locallyIntegrable_of_memBVLoc`: every `u ∈ BV_loc(ℝ², ℝᴺ)` is
  locally integrable on `ℝ²`.
* `Papers.«arxiv-2610.14321».ae_eq_const_of_acGrad_eq_zero_of_singularGradVar_eq_zero`:
  constancy criterion for `BV_loc(ℝ², ℝᴺ)` functions whose absolutely continuous and singular
  gradient parts vanish on every centered open ball.
* `Papers.«arxiv-2610.14321».liouville_of_isEntireLocalMinimizer_of_acGrad_eq_zero`,
  `Papers.«arxiv-2610.14321».liouville_of_isEntireLocalMinimizer_of_globalAcGrad_eq_zero`:
  **Corollary 1.5** — any entire local minimizer with `∇ᵃu = 0` almost everywhere is constant.
* `Papers.«arxiv-2610.14321».liouville_of_isEntireLocalMinimizer_of_memLp_top`,
  `Papers.«arxiv-2610.14321».liouville_of_isEntireLocalMinimizer_of_isBounded`:
  **Theorem 1.2** — every bounded entire local minimizer `u ∈ BV_loc(ℝ², ℝᴺ)` is constant.

## Source correspondence

Read against `main.tex`:
* Corollary `1.5` (lines 108–114): `liouville_of_isEntireLocalMinimizer_of_acGrad_eq_zero`.
* Theorem `1.2` and Section 2 equations `(2.3)`–`(2.6)` (lines 94–96, 120–154):
  `liouville_of_isEntireLocalMinimizer_of_isBounded`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

section LiouvilleTheorems

/-- Every `u ∈ BV_loc(ℝ², ℝᴺ)` is locally integrable with respect to Lebesgue measure on `ℝ²`. -/
theorem locallyIntegrable_of_memBVLoc {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : MemBVLoc u) :
    LocallyIntegrable u volume := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 (max R 1), Metric.isOpen_ball⟩
  have hsub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦
    Metric.mem_ball.2 ((Metric.mem_ball.1 (hR hx)).trans_le (le_max_left R 1))
  exact (hu.integrableOn Metric.isBounded_ball).mono_set hsub

/-- Any `u ∈ BV_loc(ℝ², ℝᴺ)` whose absolutely continuous gradient density and singular total
variation vanish on every centered open ball `Metric.ball 0 R` (`R > 0`) is almost everywhere equal
to a constant vector `c : ℝᴺ`. -/
theorem ae_eq_const_of_acGrad_eq_zero_of_singularGradVar_eq_zero {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MemBVLoc u)
    (hac : ∀ R : ℝ, 0 < R →
      let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      acGrad Ω u =ᵐ[volume.restrict Ω] 0)
    (hsing : ∀ R : ℝ, 0 < R →
      let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      singularGradVar Ω u = 0) :
    ∃ c : EuclideanSpace ℝ (Fin N), u =ᵐ[volume] fun _ ↦ c := by
  refine exists_ae_eq_const_of_forall_testFunction_integral_eq_zero
    (locallyIntegrable_of_memBVLoc hu) fun R hR φ k j ↦ ?_
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hvar0 : singularGradVar Ω u = 0 := hsing R hR
  have hsing0 : singularGrad Ω u = 0 := by
    rw [singularGrad_eq_withDensityᵥ Ω u, hvar0]
    refine VectorMeasure.ext fun s hs ↦ ?_
    rw [withDensityᵥ_apply integrable_zero_measure hs]
    simp
  have hac_ae := hac R hR
  dsimp only at hac_ae
  have hac_coe : (fun x : Ω ↦ acGrad Ω u x.1) =ᵐ[MeasureTheory.volumeΩ Ω] 0 := by
    have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    rw [← MeasureTheory.map_subtype_val_volumeΩ Ω] at hac_ae
    exact hincl.ae_map_iff.1 hac_ae
  have hac_coe_int : Integrable (fun x : Ω ↦ acGrad Ω u x.1) (MeasureTheory.volumeΩ Ω) := by
    have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    have h1 := integrableOn_acGrad Ω u
    rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω] at h1
    exact hincl.integrable_map_iff.1 h1
  have hac0 : (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1) = 0 := by
    refine VectorMeasure.ext fun s hs ↦ ?_
    rw [withDensityᵥ_apply hac_coe_int hs, zero_apply]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae hac_coe)
  have hgrad0 : gradMeasure Ω u = 0 := by
    rw [gradMeasure_eq_add Ω u, hac0, hsing0, add_zero]
  have hd0 : MeasureTheory.distributionalDeriv Ω u = 0 := by
    refine VectorMeasure.ext fun s hs ↦ ?_
    have hmt : (gradMeasure Ω u).matrixTranspose = MeasureTheory.distributionalDeriv Ω u := by
      refine VectorMeasure.ext fun t _ ↦ ?_
      simp [gradMeasure_def, VectorMeasure.matrixTranspose_apply]
    rw [← hmt, VectorMeasure.matrixTranspose_apply, hgrad0]
    simp
  let φ₁ : TestFunction Ω ℝ 1 :=
    { toFun := φ, contDiff' := φ.contDiff.of_le (by simp),
      hasCompactSupport' := φ.hasCompactSupport, tsupport_subset' := φ.tsupport_subset }
  have hibp := (MeasureTheory.hasDistributionalDeriv_def.1
    (hu Ω Metric.isBounded_ball).hasDistributionalDeriv).2 φ₁ k j
  change ∫ x in Ω, (u x).ofLp k * lineDeriv ℝ (⇑φ₁) x (EuclideanSpace.single j 1) = 0
  rw [hibp, hd0, VectorMeasure.matrixEntry_zero]
  simp

private lemma singularGradVar_eq_zero_of_cutoff_integral_eq_zero {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MemBVLoc u) {R : ℝ} (hR : 0 < R)
    {p : ℝ} (hp : 1 ≤ p)
    (hint0 :
      let Ω₂ : Opens (EuclideanSpace ℝ (Fin 2)) :=
        ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
      ∫ x : Ω₂, (radialCutoff R x.1) ^ p *
        recessionIntegrand f (singularPolar Ω₂ u x) ∂(singularGradVar Ω₂ u) = 0) :
    let Ω₁ : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    singularGradVar Ω₁ u = 0 := by
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let Ω₂ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
  dsimp only at hint0 ⊢
  let g : Ω₂ → ℝ := fun x ↦ (radialCutoff R x.1) ^ p * recessionIntegrand f (singularPolar Ω₂ u x)
  have hg_nonneg : ∀ x : Ω₂, 0 ≤ g x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (radialCutoff_nonneg R x.1) p)
      (recessionIntegrand_nonneg (singularPolar Ω₂ u x))
  have hg_int : Integrable g (singularGradVar Ω₂ u) := by
    refine (integrable_comp_singularPolar (f := f) Ω₂ u).mono'
      (((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp
        ((contDiff_radialCutoff R).continuous.comp continuous_subtype_val)).aestronglyMeasurable.mul
        ((recessionIntegrand_continuous (f := f)).comp_aestronglyMeasurable
          (measurable_singularPolar Ω₂ u).aestronglyMeasurable))
      (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_of_nonneg (hg_nonneg _)]
    have hpow : (radialCutoff R x.1) ^ p ≤ 1 :=
      Real.rpow_le_one (radialCutoff_nonneg R x.1) (radialCutoff_le_one R x.1) (by linarith)
    exact mul_le_of_le_one_left (recessionIntegrand_nonneg _) hpow
  have hae0 : g =ᵐ[singularGradVar Ω₂ u] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_int).1 hint0
  have hsub : Ω₁ ≤ Ω₂ := Metric.ball_subset_ball (by linarith)
  let ι : Ω₁ → Ω₂ := Set.inclusion hsub
  have hcomap : singularGradVar Ω₁ u = (singularGradVar Ω₂ u).comap ι :=
    singularGradVar_eq_comap_of_le hsub (hu Ω₂ Metric.isBounded_ball)
  have hrange0 : (singularGradVar Ω₂ u) (Set.range ι) = 0 := by
    have hsub_null :
        Set.range ι ⊆ {x : Ω₂ | g x ≠ 0} ∪ {x : Ω₂ | ‖singularPolar Ω₂ u x‖ ≠ 1} := by
      rintro _ ⟨y, rfl⟩
      by_cases hnorm : ‖singularPolar Ω₂ u (ι y)‖ = 1
      · left
        have hp_ne : singularPolar Ω₂ u (ι y) ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero] at hnorm
          norm_num at hnorm
        have hrec_pos : 0 < recessionIntegrand f (singularPolar Ω₂ u (ι y)) := by
          have hlt := fderiv_lt_recessionIntegrand (f := f) 0 hp_ne
          rw [hf.deriv_zero, zero_apply] at hlt
          exact hlt
        have hy1 : radialCutoff R (ι y).1 = 1 := radialCutoff_eq_one_of_mem_ball hR y.2
        have hg_pos : 0 < g (ι y) := by
          simp only [g, hy1, Real.one_rpow, one_mul]
          exact hrec_pos
        exact hg_pos.ne'
      · exact Or.inr hnorm
    exact measure_mono_null hsub_null
      (measure_union_null (ae_iff.1 hae0) (ae_iff.1 (ae_norm_singularPolar_eq_one Ω₂ u)))
  refine Measure.measure_univ_eq_zero.1 ?_
  rw [hcomap, (measurableEmbedding_opens_inclusion hsub).comap_apply, Set.image_univ]
  exact hrange0

/-- **Corollary 1.5 of Bildhauer–Fuchs (`arXiv:2610.14321`)**: If `f` is an admissible integrand
and `u ∈ BV_loc(ℝ², ℝᴺ)` is an entire local minimizer of `relaxedEnergy f` whose absolutely
continuous gradient `acGrad Ω u` vanishes almost everywhere on every bounded open set `Ω`, then
`u` is almost everywhere equal to a constant vector. -/
theorem liouville_of_isEntireLocalMinimizer_of_acGrad_eq_zero {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : IsEntireLocalMinimizer f u)
    (hac : ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      acGrad Ω u =ᵐ[volume.restrict Ω] 0) :
    ∃ c : EuclideanSpace ℝ (Fin N), u =ᵐ[volume] fun _ ↦ c := by
  refine ae_eq_const_of_acGrad_eq_zero_of_singularGradVar_eq_zero hu.memBVLoc
    (fun R _ ↦ hac _ Metric.isBounded_ball) fun R hR ↦ ?_
  dsimp only
  let Ω₂ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
  have h1 := firstVariation_eq_zero (Ω := Ω₂) hu Metric.isBounded_ball
    ((contDiff_radialCutoff R).of_le (by simp))
    (hasCompactSupport_radialCutoff hR) (tsupport_radialCutoff_subset hR)
  have hac_int :
      (∫ x in Ω₂, fderiv ℝ f (acGrad Ω₂ u x)
        (radialCutoff R x • acGrad Ω₂ u x +
          outerProd (scalarGrad (radialCutoff R) x) (u x))) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hac Ω₂ Metric.isBounded_ball] with x hx
    rw [hx, Pi.zero_apply, hf.deriv_zero, zero_apply]
    rfl
  rw [hac_int, zero_add] at h1
  refine singularGradVar_eq_zero_of_cutoff_integral_eq_zero (f := f) hu.memBVLoc hR le_rfl ?_
  simpa only [Real.rpow_one] using h1

/-- **Corollary 1.5 of Bildhauer–Fuchs (`arXiv:2610.14321`, global representative)**: If `f` is
an admissible integrand and `u ∈ BV_loc(ℝ², ℝᴺ)` is an entire local minimizer of `relaxedEnergy f`
with `globalAcGrad u =ᵐ[volume] 0`, then `u` is almost everywhere equal to a constant vector. -/
theorem liouville_of_isEntireLocalMinimizer_of_globalAcGrad_eq_zero {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : IsEntireLocalMinimizer f u)
    (hac : globalAcGrad u =ᵐ[volume] 0) :
    ∃ c : EuclideanSpace ℝ (Fin N), u =ᵐ[volume] fun _ ↦ c := by
  refine liouville_of_isEntireLocalMinimizer_of_acGrad_eq_zero hu fun Ω hΩ ↦ ?_
  exact (globalAcGrad_ae_eq_acGrad hΩ hu.memBVLoc).symm.trans (ae_restrict_of_ae hac)

/-- **Theorem 1.2 of Bildhauer–Fuchs (`arXiv:2610.14321`, `L^∞` form)**: Every essentially bounded
entire local minimizer `u ∈ BV_loc(ℝ², ℝᴺ)` of `relaxedEnergy f` for an admissible integrand `f`
is almost everywhere equal to a constant vector `c : ℝᴺ`. -/
theorem liouville_of_isEntireLocalMinimizer_of_memLp_top {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : IsEntireLocalMinimizer f u)
    {Mw : ℝ} (hu_bdd : ∀ᵐ x ∂volume, ‖u x‖ ≤ Mw) :
    ∃ c : EuclideanSpace ℝ (Fin N), u =ᵐ[volume] fun _ ↦ c := by
  let A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin N) ℝ := fun _ ↦ 0
  let S : ℝ → ℝ := fun R ↦
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
    ∫ x : Ω, (radialCutoff R x.1) ^ 2 *
      recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u)
  have hS_nonneg : ∀ R : ℝ, 0 < R → 0 ≤ S R := fun R _ ↦
    integral_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (recessionIntegrand_nonneg (singularPolar _ u x))
  have hcacc : ∀ R : ℝ, 0 < R →
      let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
        ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
      let η := radialCutoff R
      IntegrableOn
        (fun x ↦ hessianAvgForm f (A₀ x) (globalAcGrad u x) (globalAcGrad u x)) Ω volume ∧
      (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f (A₀ x) (globalAcGrad u x) (globalAcGrad u x)) +
        S R ≤
          -2 * ∫ x in Ω, η x * hessianAvgBilin f (A₀ x) (globalAcGrad u x) (globalAcGrad u x)
            (outerProd (scalarGrad η x) (u x)) := by
    intro R hR
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
    let η := radialCutoff R
    have hP_ae : globalAcGrad u =ᵐ[volume.restrict Ω] acGrad Ω u :=
      globalAcGrad_ae_eq_acGrad Metric.isBounded_ball hu.memBVLoc
    have hsq_eq : ∀ p : Matrix (Fin 2) (Fin N) ℝ,
        hessianAvgForm f 0 p p = fderiv ℝ f p p :=
      fun p ↦ (fderiv_self_eq_hessianAvgForm p).symm
    have hbil_eq : ∀ p q : Matrix (Fin 2) (Fin N) ℝ,
        hessianAvgBilin f 0 p p q = fderiv ℝ f p q := fun p q ↦ by
      have h0 := (fderiv_sub_eq_hessianAvgBilin (f := f) 0 p q).symm
      simpa only [zero_add, hf.deriv_zero, zero_apply, sub_zero] using h0
    obtain ⟨A_fd, hA_pos, hfd⟩ := hf.norm_fderiv_le
    have hint_ac : IntegrableOn
        (fun x ↦ hessianAvgForm f (A₀ x) (globalAcGrad u x) (globalAcGrad u x)) Ω volume := by
      have hint_u : IntegrableOn (fun x ↦ fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)) Ω volume := by
        refine ((integrableOn_acGrad Ω u).norm.const_mul A_fd).mono' ?_
          (ae_of_all _ fun x ↦ ?_)
        · exact Continuous.comp_aestronglyMeasurable
            (g := fun pq : Matrix (Fin 2) (Fin N) ℝ × Matrix (Fin 2) (Fin N) ℝ ↦
              fderiv ℝ f pq.1 pq.2)
            (by
              rw [continuous_iff_continuousAt]
              rintro ⟨p₀, q₀⟩
              exact ((hf.contDiff.continuous_fderiv two_ne_zero).continuousAt.comp
                continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt)
            ((measurable_acGrad Ω u).aestronglyMeasurable.prodMk
              (measurable_acGrad Ω u).aestronglyMeasurable)
        · calc |fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)|
              = ‖fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ f (acGrad Ω u x)‖ * ‖acGrad Ω u x‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ A_fd * ‖acGrad Ω u x‖ :=
                mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
      refine hint_u.congr_fun_ae ?_
      filter_upwards [hP_ae] with x hx
      dsimp only [A₀]
      rw [hx, hsq_eq]
    refine ⟨hint_ac, ?_⟩
    have hfv := firstVariation_sq_eq_zero hu (Ω := Ω) Metric.isBounded_ball
      ((contDiff_radialCutoff R).of_le (by simp))
      (hasCompactSupport_radialCutoff hR) (tsupport_radialCutoff_subset hR)
    have hlhs_congr :
        (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f (A₀ x) (globalAcGrad u x) (globalAcGrad u x)) =
          ∫ x in Ω, (η x) ^ 2 * fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x) := by
      refine integral_congr_ae ?_
      filter_upwards [hP_ae] with x hx
      dsimp only [A₀]
      rw [hx, hsq_eq]
    have hrhs_congr :
        (∫ x in Ω, η x * hessianAvgBilin f (A₀ x) (globalAcGrad u x) (globalAcGrad u x)
            (outerProd (scalarGrad η x) (u x))) =
          ∫ x in Ω, η x * fderiv ℝ f (acGrad Ω u x) (outerProd (scalarGrad η x) (u x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hP_ae] with x hx
      dsimp only [A₀]
      rw [hx, hbil_eq]
    dsimp only [S] at hfv ⊢
    rw [hlhs_congr, hrhs_congr, hfv]
  obtain ⟨hP0, _⟩ := ae_eq_zero_of_caccioppoli_ball (f := f)
    measurable_const (measurable_globalAcGrad u)
    (locallyIntegrable_of_memBVLoc hu.memBVLoc).aestronglyMeasurable
    hu_bdd S hS_nonneg hcacc
  exact liouville_of_isEntireLocalMinimizer_of_globalAcGrad_eq_zero hu hP0

/-- **Theorem 1.2 of Bildhauer–Fuchs (`arXiv:2610.14321`)**: Let `f` satisfy `(1.2)`–`(1.4)`
(`IsAdmissibleIntegrand f`) and let `u ∈ BV_loc(ℝ², ℝᴺ)` be an entire local minimizer of
`relaxedEnergy f`. If `u` is bounded on `ℝ²`, then `u` is almost everywhere constant. -/
theorem liouville_of_isEntireLocalMinimizer_of_isBounded {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [IsAdmissibleIntegrand f]
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : IsEntireLocalMinimizer f u) (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ c : EuclideanSpace ℝ (Fin N), u =ᵐ[volume] fun _ ↦ c := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin N))
  refine liouville_of_isEntireLocalMinimizer_of_memLp_top (Mw := R) hu
    (ae_of_all _ fun x ↦ ?_)
  have hx : ‖u x‖ < R := by
    simpa only [dist_zero_right] using Metric.mem_ball.1 (hR (Set.mem_range_self x))
  exact hx.le

end LiouvilleTheorems

end Papers.arxiv_2610_14321

end
