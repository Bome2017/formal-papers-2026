module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24939.EigenvalueInterlacing
public import Papers.arxiv_2605_24939.HatCounterexample

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Errata Counterexamples for Fisher Information and Linear-MDP Realizability

Formalizes three counterexamples and structural obstructions resolving source discrepancies in
`arXiv:2605.24939v1`:

1. `Papers.arxiv_2605_24939.posDef_fimAt_of_aspAffineMaxSet`: under `AspAffineMaxSet` and an
   open-positive probability measure `μ`, `fimAt` is universally positive definite.
2. `Papers.arxiv_2605_24939.gQuadErr`,
   `Papers.arxiv_2605_24939.aspAffineMaxSet_gQuadErr`,
   `Papers.arxiv_2605_24939.disproof_singularity_of_fim_mdp_simplex_under_affine`,
   `Papers.arxiv_2605_24939.disproof_spectrum_of_fim_under_affine`: quadratic polynomial
   feature map on `PUnit × Set.Icc (0 : ℝ) 1` with `muHat3` satisfying `AspAffineMaxSet` while
   refuting literal `prp:app:mdp:singularity_of_fim_mdp_simplex` and `cor:app:mdp:spectrum_of_fim`.
3. `Papers.arxiv_2605_24939.gConstLinMDP`,
   `Papers.arxiv_2605_24939.linearMDP_decomp_gConstLinMDP`,
   `Papers.arxiv_2605_24939.not_qRealizability_gConstLinMDP`: constant-feature linear MDP
   violating `QRealizability` without feature linear independence.

## Source correspondence & errata

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- `prp:app:mdp:singularity_of_fim_mdp_simplex` (`L2448–2451`) and `cor:app:mdp:spectrum_of_fim`
  (`L2472–2477`): literally cite `\ref{asp:app:mdp:max_set_affine}` instead of the simplex
  sum-to-one condition `∑ i, g_i(s, a) = 1`.
- Linear-MDP `QRealizability` remark (`L291–297`): asserts uniqueness in `QRealizability` for
  every linear MDP without assuming linear independence of the feature components `{g_i}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_24939

/-! ### Universal Positive-Definiteness of `fimAt` under `AspAffineMaxSet` -/

section AffinePositiveDefiniteness

/-- Under `AspAffineMaxSet` and an open-positive probability measure `μ`, the Fisher information
matrix `fimAt g (piTheta μ g hg hg_bdd θ) s` is positive definite at every `(θ, s)`. -/
theorem posDef_fimAt_of_aspAffineMaxSet {S A : Type*} {p : ℕ}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace S]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspAffineMaxSet μ g) (θ : EuclideanSpace ℝ (Fin p)) (s : S) :
    (fimAt g (piTheta μ g hg hg_bdd θ) s).PosDef := by
  let πθ := piTheta μ g hg hg_bdd θ
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_fimAt g πθ s, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun hv0 ↦ hx (congrArg WithLp.ofLp hv0)
  rw [star_trivial, show x = v.ofLp from rfl, fimAt_quadratic_eq g hg hg_bdd πθ s v]
  let φ : A → ℝ := fun a ↦ ⟪v, centeredFeature g πθ s a⟫_ℝ ^ 2
  have hφ_nn : (0 : A → ℝ) ≤ φ := fun _ ↦ sq_nonneg _
  have hcf_cont : Continuous fun a ↦ centeredFeature g πθ s a := by
    rw [show (fun a ↦ centeredFeature g πθ s a) = fun a ↦ g (s, a) - meanFeature g πθ s from
      funext (centeredFeature_def g πθ s)]
    exact (h_asp.continuous s).sub continuous_const
  have hφ_cont : Continuous φ := (continuous_const.inner hcf_cont).pow 2
  have hφ_int : Integrable φ (πθ s) := by
    refine Integrable.of_bound hφ_cont.aestronglyMeasurable ((‖v‖ * 2) ^ 2) (.of_forall fun a ↦ ?_)
    have hca : ‖centeredFeature g πθ s a‖ ≤ 2 := by
      rw [centeredFeature_def]
      calc ‖g (s, a) - meanFeature g πθ s‖
          ≤ ‖g (s, a)‖ + ‖meanFeature g πθ s‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hg_bdd s a) (norm_meanFeature_le_one g hg hg_bdd πθ s)
        _ = 2 := one_add_one_eq_two
    have h_abs : |⟪v, centeredFeature g πθ s a⟫_ℝ| ≤ ‖v‖ * 2 :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hca (norm_nonneg v))
    dsimp only [φ]
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    gcongr
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hφ_nn hφ_int]
  have hopen : IsOpen (Function.support φ) := by
    rw [show Function.support φ = φ ⁻¹' ({0} : Set ℝ)ᶜ from rfl]
    exact isClosed_singleton.isOpen_compl.preimage hφ_cont
  have hπ_open : (πθ s).IsOpenPosMeasure := by
    have hac : μ ≪ πθ s := by
      change μ ≪ piTheta μ g hg hg_bdd θ s
      rw [piTheta_def]
      exact mu_ac_softmaxPolicy μ (featureScore g hg hg_bdd θ) s
    exact hac.isOpenPosMeasure
  refine hopen.measure_pos (πθ s) ?_
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have h_eq : ∀ a : A, ⟪v, g (s, a)⟫_ℝ = ⟪v, meanFeature g πθ s⟫_ℝ := fun a ↦ by
    have ha0 : φ a = 0 := by
      by_contra hne
      have hmem : a ∈ Function.support φ := hne
      rwa [h_empty] at hmem
    have hin : ⟪v, centeredFeature g πθ s a⟫_ℝ = 0 := sq_eq_zero_iff.mp ha0
    rw [centeredFeature_def, inner_sub_right] at hin
    exact sub_eq_zero.mp hin
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin p) := ‖v‖⁻¹ • v
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  exact (h_asp.fullAffineSpan s).1 u hu_sphere ⟨‖v‖⁻¹ * ⟪v, meanFeature g πθ s⟫_ℝ, fun a ↦ by
    dsimp only [u]
    rw [real_inner_smul_left, h_eq a]⟩

end AffinePositiveDefiniteness

/-! ### Quadratic Polynomial Counterexample to Simplex Claims under `AspAffineMaxSet` -/

section QuadraticCounterexample

/-- Quadratic polynomial feature map on `PUnit × [0, 1]` satisfying `AspAffineMaxSet` while
failing the simplex sum-to-one constraint. -/
def gQuadErr : PUnit.{1} × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) :=
  fun p ↦ WithLp.toLp 2
    ![(1 / 2 : ℝ) * (p.2.1 - 1 / 2), (1 / 2 : ℝ) * ((p.2.1 - 1 / 2) ^ 2 - 1 / 12) + 1 / 2]

theorem gQuadErr_def :
    gQuadErr = fun p ↦ WithLp.toLp 2
      ![(1 / 2 : ℝ) * (p.2.1 - 1 / 2), (1 / 2 : ℝ) * ((p.2.1 - 1 / 2) ^ 2 - 1 / 12) + 1 / 2] := by
  rfl

@[simp]
theorem gQuadErr_apply (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    gQuadErr (s, a) i =
      (![(2 : ℝ)⁻¹ * (a.1 - (2 : ℝ)⁻¹),
        (2 : ℝ)⁻¹ * ((a.1 - (2 : ℝ)⁻¹) ^ 2 - (12 : ℝ)⁻¹) + (2 : ℝ)⁻¹] : Fin 2 → ℝ) i := by
  rw [gQuadErr_def]
  simp only [one_div]

theorem gQuadErr_apply_eq (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) :
    gQuadErr (s, a) 0 = (1 / 2 : ℝ) * (a.1 - 1 / 2) ∧
      gQuadErr (s, a) 1 = (1 / 2 : ℝ) * ((a.1 - 1 / 2) ^ 2 - 1 / 12) + 1 / 2 := by
  refine ⟨?_, ?_⟩ <;> simp [one_div]

theorem continuous_gQuadErr : Continuous gQuadErr := by
  rw [gQuadErr_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hval : Continuous (fun p : PUnit.{1} × Set.Icc (0 : ℝ) 1 ↦ p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  fin_cases i <;> dsimp only
  · exact continuous_const.mul (hval.sub continuous_const)
  · exact (continuous_const.mul (((hval.sub continuous_const).pow 2).sub continuous_const)).add
      continuous_const

theorem measurable_gQuadErr : Measurable gQuadErr :=
  continuous_gQuadErr.measurable

theorem norm_gQuadErr_le_one (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) : ‖gQuadErr (s, a)‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := gQuadErr_apply_eq s a
  have ha0 : 0 ≤ a.1 := a.2.1
  have ha1 : a.1 ≤ 1 := a.2.2
  have ht2 : (a.1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq : ‖gQuadErr (s, a)‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
    nlinarith [sq_nonneg (a.1 - 1 / 2)]
  nlinarith [norm_nonneg (gQuadErr (s, a))]

/-- `gQuadErr` satisfies `AspAffineMaxSet` with respect to `muHat3`: for every unit direction `u`,
`a ↦ ⟪u, gQuadErr (s, a)⟫` is a nonconstant linear or quadratic polynomial in `a.1`, so its
maximizer set has at most two points and hence `muHat3`-measure zero. -/
theorem aspAffineMaxSet_gQuadErr : AspAffineMaxSet muHat3 gQuadErr := by
  rw [aspAffineMaxSet_iff]
  refine ⟨fun s ↦ continuous_gQuadErr.comp (continuous_const.prodMk continuous_id),
    fun s u hu ↦ ?_⟩
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu_norm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  by_cases hne : (argmaxFeatureSet gQuadErr s u).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    let c : ℝ := ⟪u, gQuadErr (s, a₀)⟫_ℝ
    have hval : ∀ a ∈ argmaxFeatureSet gQuadErr s u,
        u 0 * ((1 / 2 : ℝ) * (a.1 - 1 / 2)) +
          u 1 * ((1 / 2 : ℝ) * ((a.1 - 1 / 2) ^ 2 - 1 / 12) + 1 / 2) = c := by
      intro a ha
      have heq : ⟪u, gQuadErr (s, a)⟫_ℝ = c := le_antisymm
        ((mem_argmaxFeatureSet_iff _ _ _ _).mp ha₀ a)
        ((mem_argmaxFeatureSet_iff _ _ _ _).mp ha a₀)
      obtain ⟨hg0, hg1⟩ := gQuadErr_apply_eq s a
      rw [PiLp.inner_apply, Fin.sum_univ_two] at heq
      simpa only [RCLike.inner_apply, conj_trivial, hg0, hg1, mul_comm] using heq
    by_cases hu1 : u 1 = 0
    · have hu0 : u 0 ≠ 0 := by intro h0; rw [h0, hu1] at hu_sq; norm_num at hu_sq
      let x₀ : ℝ := 1 / 2 + 2 * c / u 0
      have hsub : Subtype.val '' argmaxFeatureSet gQuadErr s u ⊆ {x₀} := by
        rintro x ⟨a, ha, rfl⟩
        have hv := hval a ha
        rw [hu1, zero_mul, add_zero] at hv
        rw [Set.mem_singleton_iff]
        dsimp only [x₀]; field_simp; linarith
      rw [muHat3_apply]
      exact measure_mono_null hsub (by simp)
    · let b : ℝ := u 0 / (2 * u 1)
      let d : ℝ := b ^ 2 - (11 / 12 - 2 * c / u 1)
      have hsq_eq : ∀ a ∈ argmaxFeatureSet gQuadErr s u, (a.1 - 1 / 2 + b) ^ 2 = d := by
        intro a ha
        have hdiff : (a.1 - 1 / 2 + b) ^ 2 - d = (2 / u 1) *
            (u 0 * ((1 / 2 : ℝ) * (a.1 - 1 / 2)) +
              u 1 * ((1 / 2 : ℝ) * ((a.1 - 1 / 2) ^ 2 - 1 / 12) + 1 / 2) - c) := by
          dsimp only [b, d]; field_simp; ring
        rw [hval a ha, sub_self, mul_zero] at hdiff
        exact sub_eq_zero.mp hdiff
      rcases lt_or_ge d 0 with hd | hd
      · have hemp : argmaxFeatureSet gQuadErr s u = ∅ := by
          ext a; simp only [Set.mem_empty_iff_false, iff_false]
          intro ha; linarith [hsq_eq a ha, sq_nonneg (a.1 - 1 / 2 + b)]
        rw [hemp, measure_empty]
      · let x₁ : ℝ := 1 / 2 - b + Real.sqrt d
        let x₂ : ℝ := 1 / 2 - b - Real.sqrt d
        have hsub : Subtype.val '' argmaxFeatureSet gQuadErr s u ⊆ {x₁, x₂} := by
          rintro x ⟨a, ha, rfl⟩
          have hs := hsq_eq a ha
          rw [← Real.sq_sqrt hd, sq_eq_sq_iff_eq_or_eq_neg] at hs
          rcases hs with hs1 | hs2
          · exact Or.inl (by dsimp only [x₁]; linarith)
          · exact Or.inr (by rw [Set.mem_singleton_iff]; dsimp only [x₂]; linarith)
        have hvol0 : volume ({x₁, x₂} : Set ℝ) = 0 := by
          rw [Set.insert_eq]
          exact measure_union_null (by simp) (by simp)
        rw [muHat3_apply]
        exact measure_mono_null hsub hvol0
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]

theorem piTheta_gQuadErr_zero :
    piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0 () = muHat3 := by
  have hpart : softmaxPartition muHat3
      (featureScore gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) () = 1 := by
    rw [softmaxPartition_def]; simp [featureScore_apply]
  have hdens : (fun a ↦ ENNReal.ofReal (softmaxDensity muHat3
      (featureScore gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) () a)) = 1 := by
    ext a; simp [softmaxDensity_def, hpart, featureScore_apply]
  rw [piTheta_def, softmaxPolicy_apply, hdens, withDensity_one]

private lemma intervalIntegral_gQuadErr_mean0 :
    ∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * (x - 1 / 2) = 0 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (t - 1 / 2) ^ 2) ((1 / 2 : ℝ) * (x - 1 / 2)) x :=
    fun x _ ↦ ((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 2).const_mul
      (1 / 4 : ℝ)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 0 1)]
  norm_num

private lemma intervalIntegral_gQuadErr_mean1 :
    ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12) + 1 / 2) = 1 / 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 / 6 : ℝ) * (t - 1 / 2) ^ 3 + (11 / 24 : ℝ) * t)
        ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12) + 1 / 2) x := fun x _ ↦
    (((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 3).const_mul (1 / 6 : ℝ)).add
      ((hasDerivAt_id' x).const_mul (11 / 24 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul (((continuous_id.sub continuous_const).pow 2).sub
      continuous_const)).add continuous_const).intervalIntegrable 0 1)]
  norm_num

private lemma intervalIntegral_gQuadErr_fim00 :
    ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * (x - 1 / 2)) * ((1 / 2 : ℝ) * (x - 1 / 2)) = 1 / 48 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 / 12 : ℝ) * (t - 1 / 2) ^ 3)
        (((1 / 2 : ℝ) * (x - 1 / 2)) * ((1 / 2 : ℝ) * (x - 1 / 2))) x := fun x _ ↦
    ((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 3).const_mul (1 / 12 : ℝ)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul (continuous_id.sub continuous_const)).mul
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable 0 1)]
  norm_num

private lemma intervalIntegral_gQuadErr_fim01 :
    ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * (x - 1 / 2)) *
      ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12)) = 0 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 / 16 : ℝ) * (t - 1 / 2) ^ 4 - (1 / 96 : ℝ) * (t - 1 / 2) ^ 2)
        (((1 / 2 : ℝ) * (x - 1 / 2)) * ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12))) x :=
    fun x _ ↦ (((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 4).const_mul (1 / 16 : ℝ)).sub
      ((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 2).const_mul (1 / 96 : ℝ))).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul (continuous_id.sub continuous_const)).mul (continuous_const.mul
      (((continuous_id.sub continuous_const).pow 2).sub continuous_const))).intervalIntegrable 0 1)]
  norm_num

private lemma intervalIntegral_gQuadErr_fim11 :
    ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12)) *
      ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12)) = 1 / 720 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 / 20 : ℝ) * (t - 1 / 2) ^ 5 -
          (1 / 72 : ℝ) * (t - 1 / 2) ^ 3 + (1 / 576 : ℝ) * t)
        (((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12)) *
          ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12))) x := fun x _ ↦
    ((((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 5).const_mul (1 / 20 : ℝ)).sub
      ((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 3).const_mul (1 / 72 : ℝ))).add
      ((hasDerivAt_id' x).const_mul (1 / 576 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul (((continuous_id.sub continuous_const).pow 2).sub
      continuous_const)).mul (continuous_const.mul
      (((continuous_id.sub continuous_const).pow 2).sub continuous_const))).intervalIntegrable
      0 1)]
  norm_num

theorem meanFeature_gQuadErr_zero :
    meanFeature gQuadErr (piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) () =
      WithLp.toLp 2 ![0, 1 / 2] := by
  let π₀ := piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0
  have hint : Integrable (fun a ↦ gQuadErr ((), a)) muHat3 :=
    Integrable.of_bound
      ((measurable_gQuadErr.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
      (.of_forall fun a ↦ norm_gQuadErr_le_one () a)
  have hm : ∀ i : Fin 2, meanFeature gQuadErr π₀ () i = ∫ a, gQuadErr ((), a) i ∂muHat3 := by
    intro i
    rw [meanFeature_def, show π₀ () = muHat3 from piTheta_gQuadErr_zero]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
  have h0 : meanFeature gQuadErr π₀ () 0 = 0 := by
    rw [hm 0, show (fun a : Set.Icc (0 : ℝ) 1 ↦ gQuadErr ((), a) 0) =
        fun a ↦ (1 / 2 : ℝ) * (a.1 - 1 / 2) from funext fun a ↦ (gQuadErr_apply_eq () a).1,
      integral_muHat3 (fun x ↦ (1 / 2 : ℝ) * (x - 1 / 2)), intervalIntegral_gQuadErr_mean0]
  have h1 : meanFeature gQuadErr π₀ () 1 = 1 / 2 := by
    rw [hm 1, show (fun a : Set.Icc (0 : ℝ) 1 ↦ gQuadErr ((), a) 1) =
        fun a ↦ (1 / 2 : ℝ) * ((a.1 - 1 / 2) ^ 2 - 1 / 12) + 1 / 2 from
        funext fun a ↦ (gQuadErr_apply_eq () a).2,
      integral_muHat3 (fun x ↦ (1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12) + 1 / 2),
      intervalIntegral_gQuadErr_mean1]
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem fimAt_gQuadErr_zero :
    fimAt gQuadErr (piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) () =
      !![(1 / 48 : ℝ), 0; 0, (1 / 720 : ℝ)] := by
  let π₀ := piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0
  have hcf0 : ∀ a, centeredFeature gQuadErr π₀ () a 0 = (1 / 2 : ℝ) * (a.1 - 1 / 2) := fun a ↦ by
    rw [centeredFeature_def, PiLp.sub_apply, (gQuadErr_apply_eq () a).1, meanFeature_gQuadErr_zero]
    simp
  have hcf1 : ∀ a,
      centeredFeature gQuadErr π₀ () a 1 = (1 / 2 : ℝ) * ((a.1 - 1 / 2) ^ 2 - 1 / 12) :=
    fun a ↦ by
      rw [centeredFeature_def, PiLp.sub_apply, (gQuadErr_apply_eq () a).2,
        meanFeature_gQuadErr_zero]
      simp
  have hπ : π₀ () = muHat3 := piTheta_gQuadErr_zero
  have h00 : fimAt gQuadErr π₀ () 0 0 = 1 / 48 := by
    rw [fimAt_apply, hπ]; simp_rw [hcf0]
    rw [integral_muHat3 (fun x ↦ ((1 / 2 : ℝ) * (x - 1 / 2)) * ((1 / 2 : ℝ) * (x - 1 / 2))),
      intervalIntegral_gQuadErr_fim00]
  have h01 : fimAt gQuadErr π₀ () 0 1 = 0 := by
    rw [fimAt_apply, hπ]; simp_rw [hcf0, hcf1]
    rw [integral_muHat3 (fun x ↦ ((1 / 2 : ℝ) * (x - 1 / 2)) *
      ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12))), intervalIntegral_gQuadErr_fim01]
  have h10 : fimAt gQuadErr π₀ () 1 0 = 0 := by
    rw [fimAt_apply, hπ]; simp_rw [hcf1, hcf0]
    rw [show (fun a : Set.Icc (0 : ℝ) 1 ↦ ((1 / 2 : ℝ) * ((a.1 - 1 / 2) ^ 2 - 1 / 12)) *
        ((1 / 2 : ℝ) * (a.1 - 1 / 2))) = fun a ↦ ((1 / 2 : ℝ) * (a.1 - 1 / 2)) *
        ((1 / 2 : ℝ) * ((a.1 - 1 / 2) ^ 2 - 1 / 12)) from funext fun _ ↦ mul_comm _ _,
      integral_muHat3 (fun x ↦ ((1 / 2 : ℝ) * (x - 1 / 2)) *
        ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12))), intervalIntegral_gQuadErr_fim01]
  have h11 : fimAt gQuadErr π₀ () 1 1 = 1 / 720 := by
    rw [fimAt_apply, hπ]; simp_rw [hcf1]
    rw [integral_muHat3 (fun x ↦ ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12)) *
      ((1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12))), intervalIntegral_gQuadErr_fim11]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using h00
  · simpa using h01
  · simpa using h10
  · simpa using h11

theorem featureCovAt_gQuadErr_zero :
    featureCovAt gQuadErr
        (piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) () =
      !![(1 / 48 : ℝ), 0; 0, (181 / 720 : ℝ)] := by
  rw [featureCovAt_eq_fimAt_add_vecMulVec gQuadErr measurable_gQuadErr norm_gQuadErr_le_one _ (),
    fimAt_gQuadErr_zero, meanFeature_gQuadErr_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp; norm_num

private lemma minEigenvalue_diag_fin_two {a d : ℝ} (had : d ≤ a) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, d]
    ∃ hM : M.IsSymm, (Matrix.isHermitian_iff_isSymm.mpr hM).minEigenvalue = d := by
  dsimp only; set M : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, d]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have ht : M.trace = a + d := by simp [M, Matrix.trace_fin_two]
  have hd : M.det = a * d := by simp [M, Matrix.det_fin_two]
  have hsq : M.trace ^ 2 - 4 * M.det = (a - d) ^ 2 := by rw [ht, hd]; ring
  refine ⟨hM, ?_⟩
  rw [Matrix.minEigenvalue_fin_two_of_isSymm hM, hsq, Real.sqrt_sq (sub_nonneg.mpr had), ht]; ring

theorem minEigenvalue_fimAt_gQuadErr_zero :
    (isHermitian_fimAt gQuadErr
      (piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) ()).minEigenvalue =
      1 / 720 := by
  obtain ⟨hM, hmin⟩ := minEigenvalue_diag_fin_two (a := (1 / 48 : ℝ)) (d := 1 / 720) (by norm_num)
  exact (Matrix.IsHermitian.minEigenvalue_congr fimAt_gQuadErr_zero _ _).trans hmin

theorem minEigenvalue_featureCovAt_gQuadErr_zero :
    (isHermitian_featureCovAt gQuadErr
      (piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) ()).minEigenvalue =
      1 / 48 := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 48 : ℝ), 0; 0, (181 / 720 : ℝ)]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have ht : M.trace = 1 / 48 + 181 / 720 := by simp [M, Matrix.trace_fin_two]
  have hd : M.det = (1 / 48) * (181 / 720) := by simp [M, Matrix.det_fin_two]
  have hsq : M.trace ^ 2 - 4 * M.det = (181 / 720 - 1 / 48 : ℝ) ^ 2 := by rw [ht, hd]; ring
  have hmin : (Matrix.isHermitian_iff_isSymm.mpr hM).minEigenvalue = 1 / 48 := by
    rw [Matrix.minEigenvalue_fin_two_of_isSymm hM, hsq, Real.sqrt_sq (by norm_num), ht]; ring
  exact (Matrix.IsHermitian.minEigenvalue_congr featureCovAt_gQuadErr_zero _ _).trans hmin

/-- Disproof of literal `prp:app:mdp:singularity_of_fim_mdp_simplex` under `AspAffineMaxSet`
(instead of simplex features): for `gQuadErr` (which satisfies `aspAffineMaxSet_gQuadErr`),
`fimAt` does not annihilate `onesVec 2` and has strictly positive minimum eigenvalue `1 / 720`. -/
theorem disproof_singularity_of_fim_mdp_simplex_under_affine :
    (fimAt gQuadErr (piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) ()) *ᵥ
      (onesVec 2).ofLp ≠ 0 ∧
      0 < (isHermitian_fimAt gQuadErr
        (piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) ()).minEigenvalue := by
  refine ⟨?_, ?_⟩
  · intro h0
    have h0' := congrFun h0 0
    rw [fimAt_gQuadErr_zero] at h0'
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, onesVec_apply, mul_one,
      Pi.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0'
    norm_num at h0'
  · rw [minEigenvalue_fimAt_gQuadErr_zero]; norm_num

/-- Disproof of literal `cor:app:mdp:spectrum_of_fim` under `AspAffineMaxSet` (instead of
simplex features): for `gQuadErr` and `y = (1, -1) ∈ (onesVec 2)ᗮ`,
`‖G^{π_0}(s) y_⊥‖ < λ_min(Σ^{π_0}(s)) ‖y_⊥‖`. -/
theorem disproof_spectrum_of_fim_under_affine :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    ‖WithLp.toLp 2 (fimAt gQuadErr
      (piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) () *ᵥ
        (perpOnes 2 y).ofLp)‖ <
      (isHermitian_featureCovAt gQuadErr
        (piTheta muHat3 gQuadErr measurable_gQuadErr norm_gQuadErr_le_one 0) ()).minEigenvalue *
        ‖perpOnes 2 y‖ := by
  intro y
  have hy_orth : ⟪y, onesVec 2⟫_ℝ = 0 := by
    rw [inner_onesVec_right, Fin.sum_univ_two]; norm_num [y]
  have hy_perp : perpOnes 2 y = y := by
    rw [perpOnes_def, hy_orth, mul_zero, zero_smul, sub_zero]
  rw [hy_perp, fimAt_gQuadErr_zero, minEigenvalue_featureCovAt_gQuadErr_zero]
  have hmul : !![(1 / 48 : ℝ), 0; 0, (1 / 720 : ℝ)] *ᵥ y.ofLp = ![1 / 48, -1 / 720] := by
    ext i; fin_cases i <;> simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  rw [hmul]
  have h_lhs_sq :
      ‖(WithLp.toLp 2 ![(1 / 48 : ℝ), -1 / 720] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (1 / 48 : ℝ) ^ 2 + (1 / 720 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have h_rhs_sq : ((1 / 48 : ℝ) * ‖y‖) ^ 2 = 2 * (1 / 48 : ℝ) ^ 2 := by
    have hy_sq : ‖y‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y]; norm_num
    rw [mul_pow, hy_sq]; ring
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 48 : ℝ), -1 / 720] : EuclideanSpace ℝ (Fin 2)),
    norm_nonneg y]

end QuadraticCounterexample

/-! ### Counterexample to Linear-MDP `QRealizability` without Feature Linear Independence -/

section LinearMDPCounterexample

/-- Constant feature map `g(s, a) = (1/2, 1/2)` on `PUnit × [0, 1]` whose two coordinate functions
are linearly dependent. -/
def gConstLinMDP : PUnit.{1} × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]

theorem gConstLinMDP_def :
    gConstLinMDP = fun _ ↦ WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] := by rfl

@[simp]
theorem gConstLinMDP_apply (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    gConstLinMDP (s, a) i = (2 : ℝ)⁻¹ := by
  rw [gConstLinMDP_def]
  fin_cases i <;> simp [one_div]

theorem measurable_gConstLinMDP : Measurable gConstLinMDP := by
  rw [gConstLinMDP_def]; exact measurable_const

theorem norm_gConstLinMDP_le_one (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) :
    ‖gConstLinMDP (s, a)‖ ≤ 1 := by
  have hsq : ‖gConstLinMDP (s, a)‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [gConstLinMDP_apply]; norm_num
  nlinarith [norm_nonneg (gConstLinMDP (s, a))]

theorem sum_gConstLinMDP_eq_one (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin 2, gConstLinMDP (s, a) i = 1 := by
  rw [Fin.sum_univ_two]; simp [gConstLinMDP_apply]; norm_num

/-- Linear-MDP decomposition for `P := Kernel.const _ (Measure.dirac PUnit.unit)` and `c := 0`
with features `gConstLinMDP`. -/
theorem linearMDP_decomp_gConstLinMDP :
    let P : Kernel (PUnit.{1} × Set.Icc (0 : ℝ) 1) PUnit.{1} :=
      Kernel.const _ (Measure.dirac PUnit.unit)
    let c : BoundedBorelMap (PUnit.{1} × Set.Icc (0 : ℝ) 1) ℝ := 0
    (∀ s a, c (s, a) = ⟪(0 : EuclideanSpace ℝ (Fin 2)), gConstLinMDP (s, a)⟫_ℝ) ∧
      (∀ s a (E : Set PUnit.{1}), P (s, a) E =
        ∑ i : Fin 2, ENNReal.ofReal (gConstLinMDP (s, a) i) • Measure.dirac PUnit.unit E) := by
  refine ⟨fun s a ↦ by simp, fun s a E ↦ ?_⟩
  rw [Kernel.const_apply, Fin.sum_univ_two]
  simp only [gConstLinMDP_apply, smul_eq_mul, ← add_mul]
  have hsum : ENNReal.ofReal (2 : ℝ)⁻¹ + ENNReal.ofReal (2 : ℝ)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [hsum, one_mul]

/-- Disproof of the unguarded linear-MDP `QRealizability` remark: `P`, `c`, and `gConstLinMDP`
satisfy the linear MDP decomposition, yet uniqueness in `QRealizability` fails at `f = 0` because
both `0` and `WithLp.toLp 2 ![1, -1]` realize `-τ⁻¹ Q^π_τ = 0`. -/
theorem not_qRealizability_gConstLinMDP :
    ¬ QRealizability (Kernel.const (PUnit.{1} × Set.Icc (0 : ℝ) 1) (Measure.dirac PUnit.unit))
      0 (1 / 2) 1 (by norm_num) (by norm_num) muHat3 gConstLinMDP := by
  rw [qRealizability_def]
  intro hQ
  obtain ⟨θ, _, huniq⟩ := hQ 0
  have hq_zero : ∀ s a,
      qValueFun (Kernel.const (PUnit.{1} × Set.Icc (0 : ℝ) 1) (Measure.dirac PUnit.unit))
        0 (1 / 2) 1 (by norm_num) (by norm_num) muHat3 0 (s, a) = 0 := by
    intro s a
    have hpart : ∀ s' : PUnit.{1},
        softmaxPartition muHat3 (0 : BoundedBorelMap (PUnit.{1} × Set.Icc (0 : ℝ) 1) ℝ) s' =
          1 := fun s' ↦ by
      rw [softmaxPartition_def]; simp
    have hlog : ∀ (s' : PUnit.{1}) (a' : Set.Icc (0 : ℝ) 1),
        logSoftmaxDensity muHat3 (0 : BoundedBorelMap _ ℝ) (s', a') = 0 := fun s' a' ↦ by
      rw [logSoftmaxDensity_apply, hpart s']; simp
    have hstep : ∀ s' : PUnit.{1},
        policyExpectedStepCost (0 : BoundedBorelMap _ ℝ) 1 muHat3 0 s' = 0 := fun s' ↦ by
      rw [policyExpectedStepCost_apply]; simp [hlog s']
    have hval : ∀ s' : PUnit.{1},
        valueFun (Kernel.const (PUnit.{1} × Set.Icc (0 : ℝ) 1) (Measure.dirac PUnit.unit))
          0 (1 / 2) 1 (by norm_num) (by norm_num) muHat3 0 s' = 0 := fun s' ↦ by
      rw [valueFun_apply]; simp_rw [hstep]; simp
    rw [qValueFun_apply]; simp_rw [hval]; simp
  have h0_eq : (0 : EuclideanSpace ℝ (Fin 2)) = θ := huniq 0 fun s a ↦ by
    rw [hq_zero s a]; simp
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have h1_eq : θ₁ = θ := huniq θ₁ fun s a ↦ by
    rw [hq_zero s a, PiLp.inner_apply, Fin.sum_univ_two]; simp [θ₁, gConstLinMDP_apply]
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) = θ₁ := h0_eq.trans h1_eq.symm
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
  norm_num [θ₁] at hcoord

/-- Combined counterexample showing `P`, `c`, `gConstLinMDP` satisfy the linear-MDP
decomposition while failing `QRealizability`. -/
theorem disproof_linearMDP_qRealizability_without_linear_indep :
    let P : Kernel (PUnit.{1} × Set.Icc (0 : ℝ) 1) PUnit.{1} :=
      Kernel.const _ (Measure.dirac PUnit.unit)
    let c : BoundedBorelMap (PUnit.{1} × Set.Icc (0 : ℝ) 1) ℝ := 0
    (∀ s a, c (s, a) = ⟪(0 : EuclideanSpace ℝ (Fin 2)), gConstLinMDP (s, a)⟫_ℝ) ∧
      (∀ s a (E : Set PUnit.{1}), P (s, a) E =
        ∑ i : Fin 2, ENNReal.ofReal (gConstLinMDP (s, a) i) • Measure.dirac PUnit.unit E) ∧
      ¬ QRealizability P c (1 / 2) 1 (by norm_num) (by norm_num) muHat3 gConstLinMDP :=
  ⟨linearMDP_decomp_gConstLinMDP.1, linearMDP_decomp_gConstLinMDP.2,
    not_qRealizability_gConstLinMDP⟩

end LinearMDPCounterexample

end Papers.arxiv_2605_24939

end
