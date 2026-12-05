module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03653.FiniteSeparation
public import Papers.arxiv_2609_03653.BinaryCoords
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Section 4: Weak Convergence, Tilted Stieltjes Measures, and Infinite Curve Separation

Formalizes the infinite-index half of Section 4 (`Lemma \ref{weakconvergence}`,
`Lemma \ref{noatomzero}`, `\eqref{Hminusinfty}`, `\eqref{Finfiniteint}`–`\eqref{Fhatinfinite}`,
`Proposition \ref{infiniteP}`, `\eqref{infiniteSelf}`, `Proposition \ref{infinitecross}`,
`\eqref{strongquotientinfinite}`, and `Theorem \ref{infiniteseparation}`) of Jiangtao Li's
*The derived set of multiple star polylogarithms* (`arXiv:2609.03653`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to Section 4 (lines 1178–1322: `Lemma \ref{weakconvergence}` through
`Theorem \ref{infiniteseparation}`) of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_03653

/-! ### Local Analytical Helpers -/

section Helpers

private lemma zero_mem_slitOne : (0 : ℂ) ∈ slitOne :=
  mem_slitOne_iff.mpr (Or.inr (by norm_num))

private lemma neg_one_mem_slitOne : (-1 : ℂ) ∈ slitOne :=
  mem_slitOne_iff.mpr (Or.inr (by norm_num))

private lemma one_sub_mul_ne_zero_slitOne {z : ℂ} (hz : z ∈ slitOne) (t : unitInterval) :
    1 - z * (t : ℝ) ≠ 0 := by
  by_cases ht : (t : ℝ) = 0
  · simp [ht]
  · rw [sub_ne_zero]; intro h
    have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hz_eq : z = (((t : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← mul_inv_cancel_right₀ htc z, ← h]; push_cast; ring
    rw [mem_slitOne_iff, hz_eq, Complex.ofReal_im, Complex.ofReal_re] at hz
    rcases hz with him | hre
    · exact him rfl
    · have h1 : (1 : ℝ) ≤ (t : ℝ)⁻¹ :=
        (one_le_inv₀ (lt_of_le_of_ne t.2.1 (Ne.symm ht))).mpr t.2.2
      linarith

private lemma integrable_inv_one_sub_unitInterval (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ slitOne) :
    Integrable (fun t : unitInterval ↦ (1 - z * (t : ℝ))⁻¹) ρ :=
  (Continuous.inv₀ (by fun_prop) (one_sub_mul_ne_zero_slitOne hz)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma im_exp_I_mul_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    0 < (Complex.exp (Complex.I * θ)).im := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

end Helpers

/-! ### 1. Weak Convergence and Derivative Convergence (`Lemma \ref{weakconvergence}`) -/

section WeakConvergence

/-- **Lemma `\ref{weakconvergence}`** (pushed forward to `ℝ`): for every infinite positive index
`k : ℕ → ℕ+`, the finite-prefix measures `sigmaMeasure (infPrefix k (r + 1))` pushed forward to
`ℝ` converge weakly to the pushforward of `infMeasure k`. -/
theorem tendsto_probabilityMeasure_map_sigmaMeasure_infPrefix (k : ℕ → ℕ+) :
    Tendsto
      (fun r : ℕ ↦
        @Measure.toProbabilityMeasure ℝ _ ((sigmaMeasure (infPrefix k (r + 1))).map Subtype.val)
          ((Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
            (isProbabilityMeasure_sigmaMeasure (infPrefix_succ_ne_nil k r))))
      atTop
      (𝓝 (@Measure.toProbabilityMeasure ℝ _ ((infMeasure k).map Subtype.val)
        ((Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
          (isProbabilityMeasure_infMeasure k)))) := by
  have _ (r : ℕ) := isProbabilityMeasure_sigmaMeasure (infPrefix_succ_ne_nil k r)
  have _ := isProbabilityMeasure_infMeasure k
  have hK : ((infMeasure k).map (Subtype.val : unitInterval → ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by ext x; simp
    simp [hpre]
  have hs : ∀ m : ℕ, ∀ᶠ r in atTop,
      Integrable (fun x : ℝ ↦ x ^ m) ((sigmaMeasure (infPrefix k (r + 1))).map Subtype.val) :=
    fun m ↦ Eventually.of_forall fun r ↦
      (integrable_map_measure (continuous_pow m).aestronglyMeasurable
        measurable_subtype_coe.aemeasurable).mpr
        (((continuous_pow m).comp continuous_subtype_val).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  have hmom : ∀ m : ℕ,
      Tendsto (fun r ↦ ∫ x : ℝ, x ^ m ∂((sigmaMeasure (infPrefix k (r + 1))).map Subtype.val))
        atTop (𝓝 (∫ x : ℝ, x ^ m ∂((infMeasure k).map Subtype.val))) := fun m ↦ by
    have h1 (r : ℕ) :
        ∫ x : ℝ, x ^ m ∂((sigmaMeasure (infPrefix k (r + 1))).map Subtype.val) =
          coeffA (infPrefix k (r + 1)) m := by
      rw [unitInterval.measurableEmbedding_coe.integral_map]
      exact (representsHausdorffMoment_sigmaMeasure (infPrefix_succ_ne_nil k r)).integral_pow_eq m
    have h2 : ∫ x : ℝ, x ^ m ∂((infMeasure k).map Subtype.val) = infCoeffA k m := by
      rw [unitInterval.measurableEmbedding_coe.integral_map]; exact integral_pow_infMeasure k m
    simp_rw [h1, h2]; exact tendsto_coeffA_infPrefix k m
  exact MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_pow
    isCompact_Icc hK hs hmom

/-- **Lemma `\ref{weakconvergence}`** (on `unitInterval`): the prefix probability measures
`sigmaMeasure (infPrefix k (r + 1))` converge weakly on `[0, 1]` to `infMeasure k`. -/
theorem tendsto_probabilityMeasure_sigmaMeasure_infPrefix (k : ℕ → ℕ+) :
    Tendsto
      (fun r : ℕ ↦
        @Measure.toProbabilityMeasure unitInterval _ (sigmaMeasure (infPrefix k (r + 1)))
          (isProbabilityMeasure_sigmaMeasure (infPrefix_succ_ne_nil k r)))
      atTop
      (𝓝 (@Measure.toProbabilityMeasure unitInterval _ (infMeasure k)
        (isProbabilityMeasure_infMeasure k))) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let p : C(ℝ, unitInterval) := ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
  have hmap := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_probabilityMeasure_map_sigmaMeasure_infPrefix k)) (f.compContinuous p)
  have heval (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] :
      ∫ t : unitInterval, f t ∂ρ = ∫ x : ℝ, (f.compContinuous p) x ∂(ρ.map Subtype.val) := by
    rw [unitInterval.measurableEmbedding_coe.integral_map]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [p, Set.projIcc_val])
  have _ (r : ℕ) := isProbabilityMeasure_sigmaMeasure (infPrefix_succ_ne_nil k r)
  have _ := isProbabilityMeasure_infMeasure k
  simpa only [Measure.coe_toProbabilityMeasure, ← heval] using hmap

/-- **Lemma `\ref{weakconvergence}`** (derivatives of `finH`): every `n`-th complex derivative of
`finH (infPrefix k (r + 1))` converges locally uniformly on `slitOne` to
`iteratedDeriv n (infH k)`. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_finH_infPrefix_slitOne (k : ℕ → ℕ+) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun r z ↦ iteratedDeriv n (finH (infPrefix k (r + 1))) z)
      (iteratedDeriv n (infH k)) atTop slitOne :=
  tendstoLocallyUniformlyOn_iteratedDeriv_of_tendstoLocallyUniformlyOn isOpen_slitOne
    (Eventually.of_forall fun _ ↦ differentiableOn_finH_slitOne _)
    (tendstoLocallyUniformlyOn_finH_infPrefix_slitOne k) n

/-- For every infinite index `k`, `infF k` is complex-differentiable on `slitOne`. -/
theorem differentiableOn_infF_slitOne (k : ℕ → ℕ+) : DifferentiableOn ℂ (infF k) slitOne :=
  (show infF k = fun z ↦ infH k z - 1 from funext (infF_def k)) ▸
    (differentiableOn_infH_slitOne k).sub (differentiableOn_const 1)

/-- For every infinite index `k`, `infF k` is complex analytic on `slitOne`. -/
theorem analyticOnNhd_infF_slitOne (k : ℕ → ℕ+) : AnalyticOnNhd ℂ (infF k) slitOne :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_slitOne).2 (differentiableOn_infF_slitOne k)

/-- On `slitOne`, the prefix functions `finF (infPrefix k (r + 1))` converge locally uniformly to
`infF k`. -/
theorem tendstoLocallyUniformlyOn_finF_infPrefix_slitOne (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn (fun r ↦ finF (infPrefix k (r + 1))) (infF k) atTop slitOne := by
  have hsub := (tendstoLocallyUniformlyOn_finH_infPrefix_slitOne k).fun_sub
    ((tendsto_const_nhds (x := (1 : ℂ))).tendstoUniformlyOn_const
      slitOne).tendstoLocallyUniformlyOn
  simpa only [fun r ↦ funext (finF_def (infPrefix k (r + 1))), funext (infF_def k)] using hsub

/-- Every `n`-th complex derivative of `finF (infPrefix k (r + 1))` converges locally uniformly on
`slitOne` to `iteratedDeriv n (infF k)`. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_finF_infPrefix_slitOne (k : ℕ → ℕ+) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun r z ↦ iteratedDeriv n (finF (infPrefix k (r + 1))) z)
      (iteratedDeriv n (infF k)) atTop slitOne :=
  tendstoLocallyUniformlyOn_iteratedDeriv_of_tendstoLocallyUniformlyOn isOpen_slitOne
    (Eventually.of_forall fun _ ↦ differentiableOn_finF_slitOne _)
    (tendstoLocallyUniformlyOn_finF_infPrefix_slitOne k) n

end WeakConvergence

/-! ### 2. Absence of Atom at Zero (`Lemma \ref{noatomzero}`, `\eqref{Hminusinfty}`) -/

section NoAtomZero

private lemma finH_neg_real_eq_integral {p : List ℕ+} (hp : p ≠ []) {x : ℝ} (hx : 0 ≤ x) :
    (finH p (-x)).re = ∫ t in Ioo (0 : ℝ) 1, (1 + x * t)⁻¹ * sigmaDensity p t := by
  have hx_slit : (-(x : ℂ)) ∈ slitOne := mem_slitOne_iff.mpr (Or.inr (by simp; linarith))
  have hEq : (fun t : ℝ ↦ (sigmaDensity p t : ℂ) / (1 - (t : ℂ) * (-(x : ℂ)))) =
      fun t : ℝ ↦ (((1 + x * t)⁻¹ * sigmaDensity p t : ℝ) : ℂ) := by
    ext t; push_cast; ring_nf
  rw [finH_eq_integral_sigmaDensity hp (-(x : ℂ)) hx_slit, hEq, integral_complex_ofReal,
    Complex.ofReal_re]

/-- For every nonempty finite index `p` and `x ≥ 0`, `Re H_p(-x) ≤ Re H_{[p_0]}(-x)`. -/
theorem finH_neg_le_singleton {p : List ℕ+} (hp : p ≠ []) {x : ℝ} (hx : 0 ≤ x) :
    (finH p (-x)).re ≤ (finH [p.head hp] (-x)).re := by
  rcases p with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · exact (hp rfl).elim
  · exact le_rfl
  · have hrev : revLexFinite (a :: b :: bs) [a] :=
      (revLexFinite_cons_cons _ _ _ _).mpr <|
        Or.inr ⟨rfl, (revLexFinite_cons_nil b bs).mpr trivial⟩
    have ha : ([a] : List ℕ+) ≠ [] := List.cons_ne_nil a []
    have hq : a :: b :: bs ≠ [] := List.cons_ne_nil a (b :: bs)
    let φ : ℝ → ℝ := fun t ↦ (1 + x * t)⁻¹
    let r : ℝ → ℝ := fun t ↦ sigmaDensity (a :: b :: bs) t / sigmaDensity [a] t
    have h1x : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < 1 + x * t := fun t ht ↦ by nlinarith [ht.1]
    have hφ_m : AEStronglyMeasurable φ (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (h1x t ht).ne').aestronglyMeasurable
        measurableSet_Ioo
    have hφ_b : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖φ t‖ ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (h1x t ht).le)]
      exact inv_le_one_of_one_le₀ (by nlinarith [ht.1])
    have hrw : EqOn (fun t ↦ r t * sigmaDensity [a] t) (sigmaDensity (a :: b :: bs)) (Ioo 0 1) :=
      fun t ht ↦ div_mul_cancel₀ _ (sigmaDensity_pos ha t ht).ne'
    have hφrw : EqOn (fun t ↦ φ t * r t * sigmaDensity [a] t)
        (fun t ↦ φ t * sigmaDensity (a :: b :: bs) t) (Ioo 0 1) := fun t ht ↦ by
      dsimp only [r]; rw [mul_assoc, div_mul_cancel₀ _ (sigmaDensity_pos ha t ht).ne']
    have hcov := cov_nonpos_of_antitoneOn_monotoneOn
      (fun s hs t ht hst ↦ inv_anti₀ (h1x s hs) (by nlinarith))
      (sigmaDensity_monotoneOn_div hrev ha) (fun t ht ↦ (sigmaDensity_pos ha t ht).le)
      (sigmaDensity_integrableOn ha) (integral_sigmaDensity_eq_one ha)
      ((sigmaDensity_integrableOn ha).bdd_mul hφ_m hφ_b)
      ((sigmaDensity_integrableOn hq).congr_fun hrw.symm measurableSet_Ioo)
      (IntegrableOn.congr_fun ((sigmaDensity_integrableOn hq).bdd_mul hφ_m hφ_b)
        (fun t ht ↦ (hφrw ht).symm) measurableSet_Ioo)
    have h1 : (∫ t in Ioo (0 : ℝ) 1, φ t * r t * sigmaDensity [a] t) =
        (finH (a :: b :: bs) (-x)).re := by
      rw [setIntegral_congr_fun measurableSet_Ioo hφrw]
      exact (finH_neg_real_eq_integral hq hx).symm
    have h3 : (∫ t in Ioo (0 : ℝ) 1, r t * sigmaDensity [a] t) = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioo hrw, integral_sigmaDensity_eq_one hq]
    rw [h1, ← finH_neg_real_eq_integral ha hx, h3, mul_one] at hcov
    simpa [List.head_cons] using sub_nonpos.mp hcov

/-- For every infinite index `k` and `x ≥ 0`, `infH k (-x)` satisfies
`0 ≤ Re(infH k (-x)) ≤ Re(H_{[k 0]}(-x))` and `(infH k (-x)).im = 0`. -/
theorem infH_neg_le_singleton (k : ℕ → ℕ+) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (infH k (-x)).re ∧ (infH k (-x)).re ≤ (finH [k 0] (-x)).re ∧ (infH k (-x)).im = 0 := by
  have hx_slit : (-(x : ℂ)) ∈ slitOne := mem_slitOne_iff.mpr (Or.inr (by simp; linarith))
  have hreal := (inStieltjesT_infH k).im_eq_zero_and_re_nonneg_of_lt_one (x := -x) (by linarith)
  simp only [Complex.ofReal_neg] at hreal
  refine ⟨hreal.2, le_of_tendsto ((Complex.continuous_re.tendsto _).comp
    ((tendstoLocallyUniformlyOn_finH_infPrefix_slitOne k).tendsto_at hx_slit))
    (Eventually.of_forall fun r ↦ ?_), hreal.1⟩
  have hhead : (infPrefix k (r + 1)).head (infPrefix_succ_ne_nil k r) = k 0 := by
    rw [List.head_eq_getElem, infPrefix_getElem]
  simpa only [Function.comp_def, hhead] using
    finH_neg_le_singleton (infPrefix_succ_ne_nil k r) hx

/-- **Lemma `\ref{noatomzero}` (`\eqref{Hminusinfty}`, `H`)**: along the negative real ray,
`infH k (-x) → 0` as `x → +∞`. -/
theorem tendsto_infH_neg_atTop (k : ℕ → ℕ+) :
    Tendsto (fun x : ℝ ↦ infH k (-x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_finH_neg_atTop (List.cons_ne_nil (k 0) [])))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  obtain ⟨hre0, hre_le, him⟩ := infH_neg_le_singleton k hx
  have hnorm_inf : ‖infH k (-x)‖ = (infH k (-x)).re := by
    conv_lhs => rw [show infH k (-x) = ((infH k (-x)).re : ℂ) from Complex.ext rfl him]
    rw [Complex.norm_real, Real.norm_of_nonneg hre0]
  rw [Real.norm_of_nonneg (norm_nonneg _), hnorm_inf]
  exact hre_le.trans (Complex.re_le_norm _)

/-- **Lemma `\ref{noatomzero}` (`\eqref{Hminusinfty}`, `F`)**: along the negative real ray,
`infF k (-x) → -1` as `x → +∞`. -/
theorem tendsto_infF_neg_atTop (k : ℕ → ℕ+) :
    Tendsto (fun x : ℝ ↦ infF k (-x)) atTop (𝓝 (-1 : ℂ)) := by
  simpa only [infF_def, zero_sub] using (tendsto_infH_neg_atTop k).sub_const (1 : ℂ)

/-- **Lemma `\ref{noatomzero}`**: the representing Hausdorff–Stieltjes probability measure
`infMeasure k` has no atom at `0`. -/
theorem infMeasure_singleton_zero (k : ℕ → ℕ+) :
    (infMeasure k).real {(0 : unitInterval)} = 0 := by
  have _ := isProbabilityMeasure_infMeasure k
  exact Complex.ofReal_inj.mp (measureReal_zero_eq_of_tendsto_neg_atTop
    (infH_eq_unitStieltjesTransform_slitOne k) (tendsto_infH_neg_atTop k))

end NoAtomZero

/-! ### 3. `infF`, `infFhat`, and Tilted Probability Measure `infTiltMeasure` -/

section InfFAndFhat

/-- At `z = 0`, `infF k 0 = 0` for every infinite index `k`. -/
@[simp, grind =]
theorem infF_zero (k : ℕ → ℕ+) : infF k 0 = 0 := by
  rw [infF_def, (inStieltjesT_infH k).apply_zero, sub_self]

/-- Conjugation symmetry `infF k (conj z) = conj (infF k z)` on `slitOne`. -/
theorem infF_map_conj (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    infF k (starRingEnd ℂ z) = starRingEnd ℂ (infF k z) := by
  simp [infF_def, (inStieltjesT_infH k).map_conj hz]

/-- Equation `\eqref{Finfiniteint}`: for `z ∈ slitOne`,
`infF k z = z * ∫ t : unitInterval, (t : ℂ) / (1 - z * t) ∂(infMeasure k)`. -/
theorem infF_eq_mul_integral (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    infF k z = z * ∫ t : unitInterval, ((t : ℝ) : ℂ) / (1 - z * (t : ℝ)) ∂(infMeasure k) := by
  have _ := isProbabilityMeasure_infMeasure k
  have h1 := integrable_inv_one_sub_unitInterval (infMeasure k) hz
  have h2 : Integrable (fun _ : unitInterval ↦ (1 : ℂ)) (infMeasure k) := integrable_const 1
  rw [infF_def, infH_eq_unitStieltjesTransform_slitOne k z hz,
    Complex.unitStieltjesTransform_apply]
  nth_rw 2 [← show (∫ _ : unitInterval, (1 : ℂ) ∂(infMeasure k)) = 1 by simp [probReal_univ]]
  rw [← integral_sub h1 h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  field_simp [one_sub_mul_ne_zero_slitOne hz t]; ring

/-- The derivative of `infF k` at `0` equals the binary coordinate `binaryCoord k`. -/
theorem deriv_infF_zero (k : ℕ → ℕ+) : deriv (infF k) 0 = (binaryCoord k : ℂ) := by
  have _ := isProbabilityMeasure_infMeasure k
  have hd : deriv (infF k) 0 = deriv (infH k) 0 := by
    rw [show infF k = fun w ↦ infH k w - 1 from funext (infF_def k)]
    exact ((analyticOnNhd_infH_slitOne k 0 zero_mem_slitOne).differentiableAt.hasDerivAt.sub_const
      1).deriv
  have hev : infH k =ᶠ[𝓝 (0 : ℂ)] Complex.unitStieltjesTransform (infMeasure k) :=
    Filter.eventually_of_mem (isOpen_slitOne.mem_nhds zero_mem_slitOne)
      (infH_eq_unitStieltjesTransform_slitOne k)
  have hm := Complex.iteratedDeriv_unitStieltjesTransform_zero_div_factorial (infMeasure k) 1
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at hm
  rw [hd, hev.deriv_eq, hm, ← infCoeffA_one_eq_binaryCoord k]
  simpa only [pow_one] using congrArg ((↑) : ℝ → ℂ) (integral_pow_infMeasure k 1)

/-- Normalized divided difference `infFhat k z = dslope (infF k) 0 z / binaryCoord k`
(`\eqref{Fhatinfinite}`). -/
def infFhat (k : ℕ → ℕ+) (z : ℂ) : ℂ := dslope (infF k) 0 z / (binaryCoord k : ℂ)

/-- Definitional unfolding lemma for `infFhat`. -/
theorem infFhat_def (k : ℕ → ℕ+) :
    infFhat k = fun z ↦ dslope (infF k) 0 z / (binaryCoord k : ℂ) := by
  funext z; rw [infFhat]

/-- Application lemma for `infFhat`. -/
theorem infFhat_apply (k : ℕ → ℕ+) (z : ℂ) :
    infFhat k z = dslope (infF k) 0 z / (binaryCoord k : ℂ) := by
  rw [infFhat]

/-- At `z = 0`, `infFhat k 0 = 1`. -/
@[simp, grind =]
theorem infFhat_zero (k : ℕ → ℕ+) : infFhat k 0 = 1 := by
  rw [infFhat_apply, dslope_same, deriv_infF_zero k,
    div_self (Complex.ofReal_ne_zero.mpr (binaryCoord_pos k).ne')]

private lemma dslope_infF_of_ne_zero (k : ℕ → ℕ+) {z : ℂ} (hz : z ≠ 0) :
    dslope (infF k) 0 z = infF k z / z := by
  rw [dslope_of_ne _ hz, slope_def_field, sub_zero, infF_zero, sub_zero]

/-- For `z ≠ 0`, `infFhat k z = infF k z / ((binaryCoord k : ℂ) * z)`. -/
theorem infFhat_of_ne_zero (k : ℕ → ℕ+) {z : ℂ} (hz : z ≠ 0) :
    infFhat k z = infF k z / ((binaryCoord k : ℂ) * z) := by
  rw [infFhat_apply, dslope_infF_of_ne_zero k hz, div_div, mul_comm]

/-- For every `k : ℕ → ℕ+` and `z : ℂ`, `infF k z = (binaryCoord k : ℂ) * z * infFhat k z`. -/
theorem infF_eq_mul_infFhat (k : ℕ → ℕ+) (z : ℂ) :
    infF k z = (binaryCoord k : ℂ) * z * infFhat k z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [infFhat_of_ne_zero k hz]
    field_simp [hz, Complex.ofReal_ne_zero.mpr (binaryCoord_pos k).ne']

/-- For every infinite index `k`, `infFhat k` is complex-differentiable on `slitOne`. -/
theorem differentiableOn_infFhat_slitOne (k : ℕ → ℕ+) :
    DifferentiableOn ℂ (infFhat k) slitOne := by
  rw [infFhat_def]
  exact ((analyticOnNhd_infF_slitOne k).dslope 0).differentiableOn.div_const _

/-- For every infinite index `k`, `infFhat k` is complex analytic on `slitOne`. -/
theorem analyticOnNhd_infFhat_slitOne (k : ℕ → ℕ+) :
    AnalyticOnNhd ℂ (infFhat k) slitOne :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_slitOne).2
    (differentiableOn_infFhat_slitOne k)

private def tiltMeasure (ρ : Measure unitInterval) (c : ℝ) : Measure unitInterval :=
  ρ.withDensity (fun t ↦ ENNReal.ofReal ((t : ℝ) / c))

private lemma tiltMeasure_eq_toNNReal (ρ : Measure unitInterval) (c : ℝ) :
    tiltMeasure ρ c = ρ.withDensity (fun t ↦ (Real.toNNReal ((t : ℝ) / c) : ℝ≥0∞)) :=
  withDensity_congr_ae (ae_of_all _ fun t ↦ by simp [ENNReal.ofReal])

private lemma aemeasurable_tiltWeight (ρ : Measure unitInterval) (c : ℝ) :
    AEMeasurable (fun t : unitInterval ↦ Real.toNNReal ((t : ℝ) / c)) ρ :=
  (continuous_real_toNNReal.comp (continuous_subtype_val.div_const c)).measurable.aemeasurable

private lemma isProbabilityMeasure_tiltMeasure {ρ : Measure unitInterval} [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (h1 : ∫ t : unitInterval, (t : ℝ) ∂ρ = c) :
    IsProbabilityMeasure (tiltMeasure ρ c) := ⟨by
  have hmeas : MeasurableSet (Set.univ : Set unitInterval) := MeasurableSet.univ
  rw [tiltMeasure, withDensity_apply _ hmeas, Measure.restrict_univ]
  have hint : Integrable (fun t : unitInterval ↦ (t : ℝ) / c) ρ :=
    (continuous_subtype_val.div_const c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t : unitInterval ↦ div_nonneg t.2.1 hc.le),
    integral_div, h1, div_self hc.ne', ENNReal.ofReal_one]⟩

private lemma integral_pow_tiltMeasure {ρ : Measure unitInterval}
    {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∫ t : unitInterval, (t : ℝ) ^ m ∂(tiltMeasure ρ c) =
      (∫ t : unitInterval, (t : ℝ) ^ (m + 1) ∂ρ) / c := by
  rw [tiltMeasure_eq_toNNReal,
    integral_withDensity_eq_integral_smul₀ (aemeasurable_tiltWeight ρ c)]
  have hfn : (fun t : unitInterval ↦ Real.toNNReal ((t : ℝ) / c) • (t : ℝ) ^ m) =
      fun t : unitInterval ↦ c⁻¹ * (t : ℝ) ^ (m + 1) := funext fun t ↦ by
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (div_nonneg t.2.1 hc.le), pow_succ']
    ring
  rw [hfn, integral_const_mul, div_eq_inv_mul]

private lemma unitStieltjesTransform_tiltMeasure {ρ : Measure unitInterval}
    [IsProbabilityMeasure ρ] {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ slitOne) (hz0 : z ≠ 0) :
    Complex.unitStieltjesTransform (tiltMeasure ρ c) z =
      (Complex.unitStieltjesTransform ρ z - 1) / ((c : ℂ) * z) := by
  rw [Complex.unitStieltjesTransform_apply, tiltMeasure_eq_toNNReal,
    integral_withDensity_eq_integral_smul₀ (aemeasurable_tiltWeight ρ c)]
  have hfn : (fun t : unitInterval ↦ Real.toNNReal ((t : ℝ) / c) • (1 - z * (t : ℝ))⁻¹) =
      fun t : unitInterval ↦ ((c : ℂ) * z)⁻¹ * ((1 - z * (t : ℝ))⁻¹ - 1) := funext fun t ↦ by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg t.2.1 hc.le), Complex.real_smul]
    have ht0 := one_sub_mul_ne_zero_slitOne hz t
    have ht0' : 1 - (t : ℂ) * z ≠ 0 := by rw [mul_comm]; exact ht0
    push_cast; field_simp [ht0, ht0', hc.ne', hz0]; ring
  rw [hfn, integral_const_mul,
    integral_sub (integrable_inv_one_sub_unitInterval ρ hz) (integrable_const 1)]
  simp [Complex.unitStieltjesTransform_apply, probReal_univ, div_eq_inv_mul]

/-- The tilted probability measure `ν_k` on `unitInterval` representing `infFhat k` in
`\eqref{Fhatinfinite}`. -/
def infTiltMeasure (k : ℕ → ℕ+) : Measure unitInterval :=
  (infMeasure k).withDensity (fun t ↦ ENNReal.ofReal ((t : ℝ) / binaryCoord k))

/-- Definitional unfolding lemma for `infTiltMeasure`. -/
theorem infTiltMeasure_def (k : ℕ → ℕ+) :
    infTiltMeasure k =
      (infMeasure k).withDensity (fun t ↦ ENNReal.ofReal ((t : ℝ) / binaryCoord k)) := by
  rw [infTiltMeasure]

/-- For every infinite index `k`, `infTiltMeasure k` is a Borel probability measure on
`unitInterval`. -/
theorem isProbabilityMeasure_infTiltMeasure (k : ℕ → ℕ+) :
    IsProbabilityMeasure (infTiltMeasure k) := by
  have _ := isProbabilityMeasure_infMeasure k
  have h1 : ∫ t : unitInterval, (t : ℝ) ∂(infMeasure k) = binaryCoord k := by
    simpa only [pow_one, infCoeffA_one_eq_binaryCoord] using integral_pow_infMeasure k 1
  rw [infTiltMeasure_def]
  exact isProbabilityMeasure_tiltMeasure (binaryCoord_pos k) h1

/-- The `m`-th Hausdorff moment of `infTiltMeasure k` is `infCoeffA k (m + 1) / binaryCoord k`. -/
theorem integral_pow_infTiltMeasure (k : ℕ → ℕ+) (m : ℕ) :
    ∫ t : unitInterval, (t : ℝ) ^ m ∂(infTiltMeasure k) =
      infCoeffA k (m + 1) / binaryCoord k := by
  have _ := isProbabilityMeasure_infMeasure k
  rw [infTiltMeasure_def, ← tiltMeasure, integral_pow_tiltMeasure (binaryCoord_pos k) m,
    integral_pow_infMeasure k (m + 1)]

/-- Equation `\eqref{Fhatinfinite}`: on `slitOne`, `infFhat k` coincides with the Stieltjes
transform `Complex.unitStieltjesTransform (infTiltMeasure k)`. -/
theorem infFhat_eq_unitStieltjesTransform_slitOne (k : ℕ → ℕ+) :
    ∀ z ∈ slitOne, infFhat k z = Complex.unitStieltjesTransform (infTiltMeasure k) z := by
  intro z hz
  have _ := isProbabilityMeasure_infMeasure k
  have _ := isProbabilityMeasure_infTiltMeasure k
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [infFhat_of_ne_zero k hz0, infF_def, infH_eq_unitStieltjesTransform_slitOne k z hz,
      infTiltMeasure_def, ← tiltMeasure,
      unitStieltjesTransform_tiltMeasure (binaryCoord_pos k) hz hz0]

/-- For every infinite positive index `k`, `infFhat k ∈ InStieltjesT`. -/
theorem inStieltjesT_infFhat (k : ℕ → ℕ+) : InStieltjesT (infFhat k) := by
  have _ := isProbabilityMeasure_infTiltMeasure k
  exact (inStieltjesT_unitStieltjesTransform (infTiltMeasure k)).congr
    (infFhat_eq_unitStieltjesTransform_slitOne k)

/-- For every infinite positive index `k`, `infFhat k` is zero-free on `slitOne`. -/
theorem infFhat_ne_zero_of_mem_slitOne (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    infFhat k z ≠ 0 :=
  (inStieltjesT_infFhat k).ne_zero_of_mem_slitOne hz

/-- For every infinite positive index `k`, `infF k` has no nonzero zeros in `slitOne`. -/
theorem infF_ne_zero_of_mem_slitOne_ne_zero (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ slitOne)
    (hz0 : z ≠ 0) : infF k z ≠ 0 :=
  (infF_eq_mul_infFhat k z) ▸ mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (binaryCoord_pos k).ne') hz0)
    (infFhat_ne_zero_of_mem_slitOne k hz)

/-- On the open upper half-plane, `(infF k z).im > 0` for every infinite index `k`. -/
theorem im_infF_pos_of_im_pos (k : ℕ → ℕ+) {z : ℂ} (hz : 0 < z.im) : 0 < (infF k z).im := by
  simpa only [infF_def, Complex.sub_im, Complex.one_im, sub_zero] using
    (inStieltjesT_infH k).im_pos_of_nonconst (fun ⟨c, hc⟩ ↦
      infF_ne_zero_of_mem_slitOne_ne_zero k neg_one_mem_slitOne (by norm_num) <| by
        rw [infF_def]
        exact sub_eq_zero.mpr ((hc neg_one_mem_slitOne).trans
          ((hc zero_mem_slitOne).symm.trans (inStieltjesT_infH k).apply_zero))) hz

/-- On `(0, π)`, `(infF k (exp (I * θ))).im > 0` for every infinite index `k`. -/
theorem im_infF_exp_pos (k : ℕ → ℕ+) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    0 < (infF k (Complex.exp (Complex.I * θ))).im :=
  im_infF_pos_of_im_pos k (im_exp_I_mul_pos hθ)

/-- On `slitOne`, `finFhat (infPrefix k (r + 1))` converges locally uniformly to `infFhat k`. -/
theorem tendstoLocallyUniformlyOn_finFhat_infPrefix_slitOne (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn
      (fun r ↦ finFhat (infPrefix k (r + 1))) (infFhat k) atTop slitOne := by
  let ν : ℕ → Measure unitInterval := fun r ↦
    tiltMeasure (sigmaMeasure (infPrefix k (r + 1))) (coeffA (infPrefix k (r + 1)) 1)
  have h1 (r : ℕ) :
      ∫ t : unitInterval, (t : ℝ) ∂(sigmaMeasure (infPrefix k (r + 1))) =
        coeffA (infPrefix k (r + 1)) 1 := by
    simpa only [pow_one] using
      (representsHausdorffMoment_sigmaMeasure (infPrefix_succ_ne_nil k r)).integral_pow_eq 1
  have _ (r : ℕ) := isProbabilityMeasure_sigmaMeasure (infPrefix_succ_ne_nil k r)
  have _ (r : ℕ) : IsProbabilityMeasure (ν r) :=
    isProbabilityMeasure_tiltMeasure (coeffA_pos (infPrefix_succ_ne_nil k r) 1) (h1 r)
  have _ := isProbabilityMeasure_infTiltMeasure k
  have hmom : ∀ m : ℕ,
      Tendsto (fun r ↦ ∫ t : unitInterval, (t : ℝ) ^ m ∂(ν r)) atTop
        (𝓝 (∫ t : unitInterval, (t : ℝ) ^ m ∂(infTiltMeasure k))) := fun m ↦ by
    have heq (r : ℕ) : ∫ t : unitInterval, (t : ℝ) ^ m ∂(ν r) =
        coeffA (infPrefix k (r + 1)) (m + 1) / coeffA (infPrefix k (r + 1)) 1 := by
      dsimp only [ν]
      rw [integral_pow_tiltMeasure (coeffA_pos (infPrefix_succ_ne_nil k r) 1) m,
        (representsHausdorffMoment_sigmaMeasure (infPrefix_succ_ne_nil k r)).integral_pow_eq
          (m + 1)]
    simp_rw [heq, integral_pow_infTiltMeasure k m, ← infCoeffA_one_eq_binaryCoord k]
    exact (tendsto_coeffA_infPrefix k (m + 1)).div (tendsto_coeffA_infPrefix k 1)
      ((infCoeffA_one_eq_binaryCoord k) ▸ (binaryCoord_pos k).ne')
  refine ((tendstoLocallyUniformlyOn_unitStieltjesTransform_of_tendsto_moments hmom).congr
    fun r z hz ↦ ?_).congr_right fun z hz ↦
    (infFhat_eq_unitStieltjesTransform_slitOne k z hz).symm
  by_cases hz0 : z = 0
  · subst hz0; simp [finFhat_zero (infPrefix_succ_ne_nil k r)]
  · rw [finFhat_of_ne_zero _ hz0, finF_def,
      finH_eq_unitStieltjesTransform (infPrefix_succ_ne_nil k r) z hz]
    exact unitStieltjesTransform_tiltMeasure (coeffA_pos (infPrefix_succ_ne_nil k r) 1) hz hz0

/-- On `slitOne`, `deriv (finFhat (infPrefix k (r + 1)))` converges locally uniformly to
`deriv (infFhat k)`. -/
theorem tendstoLocallyUniformlyOn_deriv_finFhat_infPrefix_slitOne (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn (fun r z ↦ deriv (finFhat (infPrefix k (r + 1))) z)
      (deriv (infFhat k)) atTop slitOne := by
  have hdiff : ∀ᶠ r in atTop, DifferentiableOn ℂ (finFhat (infPrefix k (r + 1))) slitOne :=
    Eventually.of_forall fun r ↦ by
      rw [finFhat_def]
      exact ((analyticOnNhd_finF_slitOne _).dslope 0).differentiableOn.div_const _
  simpa only [iteratedDeriv_one] using
    tendstoLocallyUniformlyOn_iteratedDeriv_of_tendstoLocallyUniformlyOn isOpen_slitOne
      hdiff (tendstoLocallyUniformlyOn_finFhat_infPrefix_slitOne k) 1

end InfFAndFhat

/-! ### 4. Logarithmic Derivative `infP` and Self-Monotonicity (`Proposition \ref{infiniteP}`) -/

section PropositionInfiniteP

/-- Logarithmic derivative `infP k z = z * deriv (infF k) z / infF k z` filled by `1` at `z = 0`.
-/
def infP (k : ℕ → ℕ+) (z : ℂ) : ℂ :=
  if z = 0 then 1 else z * deriv (infF k) z / infF k z

/-- Definitional unfolding lemma for `infP`. -/
theorem infP_def (k : ℕ → ℕ+) :
    infP k = fun z ↦ if z = 0 then 1 else z * deriv (infF k) z / infF k z := by
  funext z; rw [infP]

/-- Application lemma for `infP`. -/
theorem infP_apply (k : ℕ → ℕ+) (z : ℂ) :
    infP k z = if z = 0 then 1 else z * deriv (infF k) z / infF k z := by
  rw [infP]

/-- At `z = 0`, `infP k 0 = 1`. -/
@[simp, grind =]
theorem infP_zero (k : ℕ → ℕ+) : infP k 0 = 1 := by
  rw [infP_def]; simp

/-- Away from `z = 0`, `infP k z = z * deriv (infF k) z / infF k z`. -/
theorem infP_apply_eq_deriv_div (k : ℕ → ℕ+) {z : ℂ} (hz : z ≠ 0) :
    infP k z = z * deriv (infF k) z / infF k z := by
  rw [infP_def]; simp [hz]

/-- On `slitOne`, `infP k z = 1 + z * deriv (infFhat k) z / infFhat k z`. -/
theorem infP_eq_one_add_deriv_div_infFhat (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    infP k z = 1 + z * deriv (infFhat k) z / infFhat k z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hd_hat : DifferentiableAt ℂ (infFhat k) z :=
      (differentiableOn_infFhat_slitOne k z hz).differentiableAt (isOpen_slitOne.mem_nhds hz)
    have hderiv : deriv (infF k) z =
        (binaryCoord k : ℂ) * (infFhat k z + z * deriv (infFhat k) z) := by
      conv_lhs => rw [show infF k = fun w ↦ (binaryCoord k : ℂ) * (w * infFhat k w) from
        funext fun w ↦ by rw [infF_eq_mul_infFhat k w, mul_assoc]]
      simpa only [one_mul] using
        (((hasDerivAt_id' z).fun_mul hd_hat.hasDerivAt).const_mul (binaryCoord k : ℂ)).deriv
    rw [infP_apply_eq_deriv_div k hz0, hderiv, infF_eq_mul_infFhat k z]
    field_simp [hz0, Complex.ofReal_ne_zero.mpr (binaryCoord_pos k).ne',
      infFhat_ne_zero_of_mem_slitOne k hz]

/-- On `slitOne`, `finP p z = 1 + z * deriv (finFhat p) z / finFhat p z` for nonempty `p`. -/
theorem finP_eq_one_add_deriv_div_finFhat {p : List ℕ+} (hp : p ≠ []) {z : ℂ} (hz : z ∈ slitOne) :
    finP p z = 1 + z * deriv (finFhat p) z / finFhat p z := by
  rw [finP_eq_one_add_dslope hp hz, finFhat_def]
  dsimp only
  have hd : deriv (fun w ↦ dslope (finF p) 0 w / (coeffA p 1 : ℂ)) z =
      deriv (dslope (finF p) 0) z / (coeffA p 1 : ℂ) := by simp [deriv_div_const]
  rw [hd]; simp only [mul_div_assoc,
    div_div_div_cancel_right₀ (c := (coeffA p 1 : ℂ))
      (Complex.ofReal_ne_zero.mpr (coeffA_pos hp 1).ne')]

/-- On `slitOne`, `finP (infPrefix k (r + 1))` converges locally uniformly to `infP k`. -/
theorem tendstoLocallyUniformlyOn_finP_infPrefix_slitOne (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn (fun r ↦ finP (infPrefix k (r + 1))) (infP k) atTop slitOne := by
  have hid : TendstoLocallyUniformlyOn (fun (_ : ℕ) (z : ℂ) ↦ z) (fun z ↦ z) atTop slitOne :=
    (tendstoUniformlyOn_iff_tendsto.mpr
      (tendsto_diag_uniformity Prod.snd _)).tendstoLocallyUniformlyOn
  have h1 : TendstoLocallyUniformlyOn (fun (_ : ℕ) (_ : ℂ) ↦ (1 : ℂ)) (fun _ ↦ 1) atTop slitOne :=
    ((tendsto_const_nhds (x := (1 : ℂ))).tendstoUniformlyOn_const
      slitOne).tendstoLocallyUniformlyOn
  have hnum := hid.fun_mul₀ (tendstoLocallyUniformlyOn_deriv_finFhat_infPrefix_slitOne k)
    continuousOn_id (analyticOnNhd_infFhat_slitOne k).deriv.continuousOn
  have hquot := hnum.fun_div₀ (tendstoLocallyUniformlyOn_finFhat_infPrefix_slitOne k)
    (continuousOn_id.mul (analyticOnNhd_infFhat_slitOne k).deriv.continuousOn)
    (differentiableOn_infFhat_slitOne k).continuousOn
    (fun z hz ↦ infFhat_ne_zero_of_mem_slitOne k hz)
  exact ((h1.fun_add hquot).congr fun r z hz ↦
    (finP_eq_one_add_deriv_div_finFhat (infPrefix_succ_ne_nil k r) hz).symm).congr_right
    fun z hz ↦ (infP_eq_one_add_deriv_div_infFhat k hz).symm

/-- **Proposition `\ref{infiniteP}` (part 1)**: for every infinite index `k`,
`infP k ∈ InStieltjesT`. -/
theorem inStieltjesT_infP (k : ℕ → ℕ+) : InStieltjesT (infP k) :=
  inStieltjesT_closure_locallyUniform_slitOne _
    (fun r ↦ inStieltjesT_finP (infPrefix_succ_ne_nil k r))
    (tendstoLocallyUniformlyOn_finP_infPrefix_slitOne k)

/-- At `z = 0`, `deriv (infP k) 0 = infCoeffA k 2 / binaryCoord k`. -/
theorem deriv_infP_zero (k : ℕ → ℕ+) :
    deriv (infP k) 0 = (infCoeffA k 2 / binaryCoord k : ℂ) := by
  have hder := tendstoLocallyUniformlyOn_iteratedDeriv_of_tendstoLocallyUniformlyOn
    isOpen_slitOne (Eventually.of_forall fun r ↦ differentiableOn_finP_slitOne
      (infPrefix_succ_ne_nil k r)) (tendstoLocallyUniformlyOn_finP_infPrefix_slitOne k) 1
  have ht1 : Tendsto (fun r ↦ deriv (finP (infPrefix k (r + 1))) 0) atTop
      (𝓝 (deriv (infP k) 0)) := by
    simpa only [iteratedDeriv_one] using hder.tendsto_at zero_mem_slitOne
  have ht2 : Tendsto (fun r ↦ deriv (finP (infPrefix k (r + 1))) 0) atTop
      (𝓝 ((infCoeffA k 2 / binaryCoord k : ℝ) : ℂ)) := by
    have heq (r : ℕ) : deriv (finP (infPrefix k (r + 1))) 0 =
        ((coeffA (infPrefix k (r + 1)) 2 / coeffA (infPrefix k (r + 1)) 1 : ℝ) : ℂ) := by
      rw [deriv_finP_zero (infPrefix_succ_ne_nil k r)]; push_cast; rfl
    simp_rw [heq]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    rw [← infCoeffA_one_eq_binaryCoord k]
    exact (tendsto_coeffA_infPrefix k 2).div (tendsto_coeffA_infPrefix k 1)
      ((infCoeffA_one_eq_binaryCoord k) ▸ (binaryCoord_pos k).ne')
  simpa only [Complex.ofReal_div] using tendsto_nhds_unique ht1 ht2

/-- **Proposition `\ref{infiniteP}` (part 2)**: for every infinite index `k`, `infP k` is not
constant on `slitOne`. -/
theorem infP_not_const (k : ℕ → ℕ+) :
    ¬ ∃ c : ℂ, Set.EqOn (infP k) (fun _ ↦ c) slitOne := fun ⟨c, hc⟩ ↦
  div_ne_zero (Complex.ofReal_ne_zero.mpr (infCoeffA_pos k 2).ne')
    (Complex.ofReal_ne_zero.mpr (binaryCoord_pos k).ne') <| by
    have hev : infP k =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ c :=
      Filter.eventually_of_mem (isOpen_slitOne.mem_nhds zero_mem_slitOne) hc
    exact ((hev.deriv_eq.trans (deriv_const (0 : ℂ) c)).symm.trans (deriv_infP_zero k)).symm

/-- Equation `\eqref{infiniteSelf}` (argument derivative): for every infinite index `k` and
`θ ∈ (0, π)`, `t ↦ (infF k (exp (I * t))).arg` has derivative `(infP k (exp (I * θ))).re > 0`
at `θ`. -/
theorem hasDerivAt_arg_infF (k : ℕ → ℕ+) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (fun t : ℝ ↦ (infF k (Complex.exp (Complex.I * t))).arg)
        (infP k (Complex.exp (Complex.I * θ))).re θ ∧
      0 < (infP k (Complex.exp (Complex.I * θ))).re :=
  (hasDerivAt_arg_and_norm_of_inStieltjesT (differentiableOn_infF_slitOne k)
    (inStieltjesT_infP k) (infP_not_const k) (fun _ _ hz0 ↦ infP_apply_eq_deriv_div k hz0)
    (fun _ ht ↦ im_infF_exp_pos k ht) hθ).1

/-- Equation `\eqref{infiniteSelf}` (argument): for every infinite index `k` and `θ ∈ (0, π)`,
`t ↦ (infF k (exp (I * t))).arg` is differentiable at `θ` with strictly positive derivative. -/
theorem deriv_arg_infF_pos (k : ℕ → ℕ+) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    DifferentiableAt ℝ (fun t : ℝ ↦ (infF k (Complex.exp (Complex.I * t))).arg) θ ∧
      0 < deriv (fun t : ℝ ↦ (infF k (Complex.exp (Complex.I * t))).arg) θ := by
  obtain ⟨hd, hpos⟩ := hasDerivAt_arg_infF k hθ
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ hpos⟩

/-- Equation `\eqref{infiniteSelf}` (modulus derivative): for every infinite index `k` and
`θ ∈ (0, π)`, `t ↦ ‖infF k (exp (I * t))‖` has negative derivative
`-‖infF k (exp (I * θ))‖ * (infP k (exp (I * θ))).im < 0` at `θ`. -/
theorem hasDerivAt_norm_infF (k : ℕ → ℕ+) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (fun t : ℝ ↦ ‖infF k (Complex.exp (Complex.I * t))‖)
        (-(‖infF k (Complex.exp (Complex.I * θ))‖ *
          (infP k (Complex.exp (Complex.I * θ))).im)) θ ∧
      -(‖infF k (Complex.exp (Complex.I * θ))‖ *
        (infP k (Complex.exp (Complex.I * θ))).im) < 0 := by
  obtain ⟨hd, _, hneg⟩ := (hasDerivAt_arg_and_norm_of_inStieltjesT (differentiableOn_infF_slitOne k)
    (inStieltjesT_infP k) (infP_not_const k) (fun _ _ hz0 ↦ infP_apply_eq_deriv_div k hz0)
    (fun _ ht ↦ im_infF_exp_pos k ht) hθ).2
  exact ⟨hd, hneg⟩

/-- Equation `\eqref{infiniteSelf}` (modulus): for every infinite index `k` and `θ ∈ (0, π)`,
`t ↦ ‖infF k (exp (I * t))‖` is differentiable at `θ` with strictly negative derivative. -/
theorem deriv_norm_infF_neg (k : ℕ → ℕ+) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    DifferentiableAt ℝ (fun t : ℝ ↦ ‖infF k (Complex.exp (Complex.I * t))‖) θ ∧
      deriv (fun t : ℝ ↦ ‖infF k (Complex.exp (Complex.I * t))‖) θ < 0 := by
  obtain ⟨hd, hneg⟩ := hasDerivAt_norm_infF k hθ
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ hneg⟩

/-- **Proposition `\ref{infiniteP}`**: for every infinite index `k`, `infP k ∈ InStieltjesT` and is
nonconstant on `slitOne`; hence for every `θ ∈ (0, π)`, both `t ↦ (infF k (exp (I * t))).arg`
and `t ↦ ‖infF k (exp (I * t))‖` are differentiable at `θ` with
`0 < deriv (fun t ↦ (infF k (exp (I * t))).arg) θ` and
`deriv (fun t ↦ ‖infF k (exp (I * t))‖) θ < 0` (`\eqref{infiniteSelf}`). -/
theorem prop_infiniteP (k : ℕ → ℕ+) :
    InStieltjesT (infP k) ∧
      (¬ ∃ c : ℂ, Set.EqOn (infP k) (fun _ ↦ c) slitOne) ∧
      ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        DifferentiableAt ℝ (fun t : ℝ ↦ (infF k (Complex.exp (Complex.I * t))).arg) θ ∧
          0 < deriv (fun t : ℝ ↦ (infF k (Complex.exp (Complex.I * t))).arg) θ ∧
          DifferentiableAt ℝ (fun t : ℝ ↦ ‖infF k (Complex.exp (Complex.I * t))‖) θ ∧
          deriv (fun t : ℝ ↦ ‖infF k (Complex.exp (Complex.I * t))‖) θ < 0 :=
  ⟨inStieltjesT_infP k, infP_not_const k, fun _ hθ ↦
    ⟨(deriv_arg_infF_pos k hθ).1, (deriv_arg_infF_pos k hθ).2,
      (deriv_norm_infF_neg k hθ).1, (deriv_norm_infF_neg k hθ).2⟩⟩

private lemma infF_self_mono (k : ℕ → ℕ+) :
    StrictMonoOn (fun θ : ℝ ↦ (infF k (Complex.exp (Complex.I * θ))).arg) (Ioo 0 Real.pi) ∧
      StrictAntiOn (fun θ : ℝ ↦ ‖infF k (Complex.exp (Complex.I * θ))‖) (Ioo 0 Real.pi) :=
  strictMonoOn_arg_and_strictAntiOn_norm_of_inStieltjesT (differentiableOn_infF_slitOne k)
    (inStieltjesT_infP k) (infP_not_const k) (fun _ _ hz0 ↦ infP_apply_eq_deriv_div k hz0)
    (fun _ hθ ↦ im_infF_exp_pos k hθ)

/-- Equation `\eqref{infiniteSelf}` (argument): `(infF k (exp (I * θ))).arg` strictly increases
on `(0, π)`. -/
theorem strictMonoOn_arg_infF (k : ℕ → ℕ+) :
    StrictMonoOn (fun θ : ℝ ↦ (infF k (Complex.exp (Complex.I * θ))).arg) (Ioo 0 Real.pi) :=
  (infF_self_mono k).1

/-- Equation `\eqref{infiniteSelf}` (modulus): `‖infF k (exp (I * θ))‖` strictly decreases on
`(0, π)`. -/
theorem strictAntiOn_norm_infF (k : ℕ → ℕ+) :
    StrictAntiOn (fun θ : ℝ ↦ ‖infF k (Complex.exp (Complex.I * θ))‖) (Ioo 0 Real.pi) :=
  (infF_self_mono k).2

end PropositionInfiniteP

/-! ### 5. Cross Inequalities (`Proposition \ref{infinitecross}`) -/

section PropositionInfiniteCross

private lemma eventually_revLexFinite_infPrefix {k l : ℕ → ℕ+} (hkl : revLexInf k l) :
    ∀ᶠ r in atTop, revLexFinite (infPrefix k (r + 1)) (infPrefix l (r + 1)) := by
  obtain ⟨i, hi_eq, hi_lt⟩ := revLexInf_iff.mp hkl
  refine eventually_atTop.mpr ⟨i, fun r hr ↦ (revLexFinite_iff_prefix_or_exists_diff _ _).mpr ?_⟩
  have hir : i < r + 1 := Nat.lt_succ_of_le hr
  exact Or.inr ⟨i, fun j hj ↦ by simp [hj.trans hir, hi_eq j hj], k i, l i,
    by simp [hir], by simp [hir], hi_lt⟩

private lemma integrableOn_id_mul_sigma {p : List ℕ+} (hp : p ≠ []) :
    IntegrableOn (fun t : ℝ ↦ t * sigmaDensity p t) (Ioo 0 1) volume :=
  (sigmaDensity_integrableOn hp).bdd_mul (c := (1 : ℝ)) continuous_id.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_of_nonneg ht.1.le]; exact ht.2.le)

private lemma quotient_finFhat_inStieltjesT {p q : List ℕ+} (hpq : revLexFinite p q)
    (hq : q ≠ []) : InStieltjesT (fun z ↦ finFhat p z / finFhat q z) := by
  have hp : p ≠ [] := fun h ↦ by rw [h] at hpq; exact (revLexFinite_nil_left q).mp hpq
  refine quotientLemma (c := 0) le_rfl (inStieltjesT_finFhat hp) (inStieltjesT_finFhat hq)
    (fun _ hz ↦ finFhat_eq_density_integral hp hz)
    (fun _ hz ↦ by simpa using finFhat_eq_density_integral hq hz)
    (fun t ht ↦ div_pos (mul_pos ht.1 (sigmaDensity_pos hp t ht)) (coeffA_pos hp 1))
    (fun t ht ↦ div_pos (mul_pos ht.1 (sigmaDensity_pos hq t ht)) (coeffA_pos hq 1))
    ((integrableOn_id_mul_sigma hp).div_const _) ((integrableOn_id_mul_sigma hq).div_const _)
    fun a ha b hb hab ↦ ?_
  have hrew {t} (ht : t ∈ Ioo (0 : ℝ) 1) :
      (t * sigmaDensity p t / coeffA p 1) / (t * sigmaDensity q t / coeffA q 1) =
        (coeffA q 1 / coeffA p 1) * (sigmaDensity p t / sigmaDensity q t) := by
    field_simp [ht.1.ne', (coeffA_pos hp 1).ne', (coeffA_pos hq 1).ne']
  dsimp only; rw [hrew ha, hrew hb]
  exact mul_le_mul_of_nonneg_left ((sigmaDensity_monotoneOn_div hpq hq) ha hb hab)
    (div_pos (coeffA_pos hq 1) (coeffA_pos hp 1)).le

/-- If `revLexInf k l`, then `z ↦ infFhat k z / infFhat l z` belongs to `InStieltjesT`. -/
theorem inStieltjesT_infFhat_div_of_revLexInf {k l : ℕ → ℕ+} (hkl : revLexInf k l) :
    InStieltjesT (fun z ↦ infFhat k z / infFhat l z) :=
  inStieltjesT_of_tendstoLocallyUniformlyOn
    ((eventually_revLexFinite_infPrefix hkl).mono fun r hr ↦
      quotient_finFhat_inStieltjesT hr (infPrefix_succ_ne_nil l r))
    ((tendstoLocallyUniformlyOn_finFhat_infPrefix_slitOne k).fun_div₀
      (tendstoLocallyUniformlyOn_finFhat_infPrefix_slitOne l)
      (differentiableOn_infFhat_slitOne k).continuousOn
      (differentiableOn_infFhat_slitOne l).continuousOn
      (fun _ hz ↦ infFhat_ne_zero_of_mem_slitOne l hz))

/-- Along the negative real ray, `infFhat k (-x) / infFhat l (-x)` converges to
`binaryCoord l / binaryCoord k`. -/
theorem tendsto_infFhat_div_neg_atTop (k l : ℕ → ℕ+) :
    Tendsto (fun x : ℝ ↦ infFhat k (-x) / infFhat l (-x)) atTop
      (𝓝 ((binaryCoord l / binaryCoord k : ℝ) : ℂ)) := by
  have hlim := (tendsto_const_nhds (x := ((binaryCoord l / binaryCoord k : ℝ) : ℂ))).mul
    ((tendsto_infF_neg_atTop k).div (tendsto_infF_neg_atTop l) (by norm_num))
  rw [show ((binaryCoord l / binaryCoord k : ℝ) : ℂ) * ((-1 : ℂ) / -1) =
    ((binaryCoord l / binaryCoord k : ℝ) : ℂ) by simp] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  have hx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx.ne')
  dsimp only; rw [Pi.div_apply, infFhat_of_ne_zero _ hx0, infFhat_of_ne_zero _ hx0]; push_cast
  field_simp [hx0, Complex.ofReal_ne_zero.mpr hx.ne',
    Complex.ofReal_ne_zero.mpr (binaryCoord_pos k).ne',
    Complex.ofReal_ne_zero.mpr (binaryCoord_pos l).ne']

private lemma infF_cross_aux {k l : ℕ → ℕ+} (hkl : revLexInf k l) :
    (∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      ‖infF l (Complex.exp (Complex.I * θ))‖ < ‖infF k (Complex.exp (Complex.I * θ))‖ ∧
        (infF l (Complex.exp (Complex.I * θ))).arg <
          (infF k (Complex.exp (Complex.I * θ))).arg) ∧
      1 < (infF k (-1) / infF l (-1)).re := by
  let c : ℝ := binaryCoord k / binaryCoord l
  have hc : 1 < c := (one_lt_div (binaryCoord_pos l)).mpr (binaryCoord_lt_of_revLexInf hkl)
  refine cross_ineq_of_inStieltjesT hc (inStieltjesT_infFhat_div_of_revLexInf hkl)
    (by simpa [c, inv_div] using tendsto_infFhat_div_neg_atTop k l) (fun z _ hz0 ↦ ?_)
    (fun _ ↦ im_infF_exp_pos k) (fun _ ↦ im_infF_exp_pos l)
  rw [infFhat_of_ne_zero _ hz0, infFhat_of_ne_zero _ hz0]; dsimp only [c]; push_cast
  field_simp [hz0, Complex.ofReal_ne_zero.mpr (binaryCoord_pos k).ne',
    Complex.ofReal_ne_zero.mpr (binaryCoord_pos l).ne']

/-- **Proposition `\ref{infinitecross}`**: if `revLexInf k l`, then for every `θ ∈ (0, π)`,
`‖infF l (exp (I * θ))‖ < ‖infF k (exp (I * θ))‖` and
`(infF l (exp (I * θ))).arg < (infF k (exp (I * θ))).arg`. -/
theorem norm_lt_and_arg_lt_infF_of_revLexInf {k l : ℕ → ℕ+} (hkl : revLexInf k l) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    ‖infF l (Complex.exp (Complex.I * θ))‖ < ‖infF k (Complex.exp (Complex.I * θ))‖ ∧
      (infF l (Complex.exp (Complex.I * θ))).arg < (infF k (Complex.exp (Complex.I * θ))).arg :=
  (infF_cross_aux hkl).1 θ hθ

/-- At `z = -1`, if `revLexInf k l` then `1 < (infF k (-1) / infF l (-1)).re`
(`\eqref{strongquotientinfinite}`). -/
theorem one_lt_re_infF_neg_one_div_of_revLexInf {k l : ℕ → ℕ+} (hkl : revLexInf k l) :
    1 < (infF k (-1) / infF l (-1)).re :=
  (infF_cross_aux hkl).2

end PropositionInfiniteCross

/-! ### 6. Infinite Curve Separation (`Theorem \ref{infiniteseparation}`) -/

section TheoremInfiniteSeparation

/-- **Theorem `\ref{infiniteseparation}`** (ordered `infF` form): if `revLexInf k l`, then
`infF k z₁ ≠ infF l z₂` for all `z₁, z₂ ∈ unitCircleSet \ {1}`. -/
theorem infF_ne_of_revLexInf {k l : ℕ → ℕ+} (hkl : revLexInf k l) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ unitCircleSet \ {1}) (hz₂ : z₂ ∈ unitCircleSet \ {1}) :
    infF k z₁ ≠ infF l z₂ := by
  obtain ⟨hcross, hneg1⟩ := infF_cross_aux hkl
  have hconj m z (hz : z ∈ unitCircleSet \ {1}) :=
    infF_map_conj m (halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD hz))
  refine curve_separation_of_cross_and_self (fun _ ↦ im_infF_exp_pos k)
    (fun _ ↦ im_infF_exp_pos l) (strictMonoOn_arg_infF l) (strictAntiOn_norm_infF l)
    hcross (hconj k) (hconj l) (fun h ↦ ?_) z₁ hz₁ z₂ hz₂
  rw [h, div_self (infF_ne_zero_of_mem_slitOne_ne_zero l neg_one_mem_slitOne (by norm_num)),
    Complex.one_re] at hneg1
  linarith

/-- **Theorem `\ref{infiniteseparation}`** (ordered `infH` form): if `revLexInf k l`, then
`infH k z₁ ≠ infH l z₂` for all `z₁, z₂ ∈ unitCircleSet \ {1}`. -/
theorem infH_ne_of_revLexInf {k l : ℕ → ℕ+} (hkl : revLexInf k l) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ unitCircleSet \ {1}) (hz₂ : z₂ ∈ unitCircleSet \ {1}) :
    infH k z₁ ≠ infH l z₂ :=
  fun h ↦ infF_ne_of_revLexInf hkl hz₁ hz₂ (by simp [infF_def, h])

/-- **Theorem `\ref{infiniteseparation}`** (distinct-index curve separation): if `k ≠ l`, then
`infH k z₁ ≠ infH l z₂` for all `z₁, z₂ ∈ unitCircleSet \ {1}`. -/
theorem infH_ne_of_ne {k l : ℕ → ℕ+} (hkl : k ≠ l) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ unitCircleSet \ {1}) (hz₂ : z₂ ∈ unitCircleSet \ {1}) :
    infH k z₁ ≠ infH l z₂ := by
  rcases revLexInf_trichotomous k l with h | heq | h
  · exact infH_ne_of_revLexInf h hz₁ hz₂
  · exact absurd heq hkl
  · exact (infH_ne_of_revLexInf h hz₂ hz₁).symm

/-- **Theorem `\ref{infiniteseparation}`** (single-index injectivity on `S¹ \ {1}`): for every
infinite positive index `k`, `infH k` is injective on `unitCircleSet \ {1}`. -/
theorem injOn_infH_unitCircle (k : ℕ → ℕ+) :
    InjOn (infH k) (unitCircleSet \ {1}) :=
  (infH_injOn_halfPlaneD k).mono unitCircleSet_sub_one_subset_halfPlaneD

end TheoremInfiniteSeparation

end Papers.arxiv_2609_03653

end
