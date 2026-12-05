module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01479.Defs
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Diffusion Generator Matrix and Moment ODEs

Formalizes the polynomial diffusion generator matrix, Itô moment ODEs, `lem:tech`, and
conditional-expectation integral-moment interchange for `arXiv:2608.01479v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_01479.polyGeneratorMatrix`,
  `Papers.arxiv_2608_01479.polyTransitionMatrix`,
  `Papers.arxiv_2608_01479.itoGenerator_monomial_le_two`
* `Papers.arxiv_2608_01479.isItoProcess_moment_setIntegral_eq`,
  `Papers.arxiv_2608_01479.isItoProcess_moment_setIntegral_hasDerivAt`
* `Papers.arxiv_2608_01479.polyTransitionMatrix_sol`,
  `Papers.arxiv_2608_01479.polyMomentMatrixODE_eq_polyTransitionMatrix`,
  `Papers.arxiv_2608_01479.isItoProcess_condExp_moment`,
  `Papers.arxiv_2608_01479.lem_tech`,
  `Papers.arxiv_2608_01479.polyDiffusionMomentCoeff`,
  `Papers.arxiv_2608_01479.isPolynomialSemigroup_two_of_polyMoments`,
  `Papers.arxiv_2608_01479.condExp_intervalIntegral_poly`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`):
  Section 2.4 (`sec:polynomial`, `lem:tech`, lines 449–455) and Appendix B.2 (`app:proof_lem`,
  lines 910–919).

## Formalization Notes

None in `lem:tech` or Appendix B.2 (note `b_1` in lines 913 and 916 corresponds to `m_1` in
line 913).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology Matrix

namespace Papers.arxiv_2608_01479

/-! ### Private Calculus, Measure, and Moment Helpers -/

section PrivateHelpers

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) {a b : ℝ≥0} (hab : a ≤ b) :
    (∫ s in Ioc a b, f s ∂nnvolume) = ∫ u in (a : ℝ)..(b : ℝ), f u.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ a.coe_nonneg.trans hx.1.le
  have hpre : NNReal.toReal ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by ext s; simp
  calc (∫ s in Ioc a b, f s ∂nnvolume)
      = ∫ s in NNReal.toReal ⁻¹' Ioc (a : ℝ) (b : ℝ), f s.toReal.toNNReal ∂nnvolume := by
          simp only [hpre, Real.toNNReal_coe]
    _ = ∫ u in Ioc (a : ℝ) (b : ℝ), f u.toNNReal ∂(Measure.map NNReal.toReal nnvolume) :=
          (NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
            (fun u : ℝ ↦ f u.toNNReal) (Ioc (a : ℝ) (b : ℝ))).symm
    _ = ∫ u in Ioc (a : ℝ) (b : ℝ), f u.toNNReal ∂volume := by
          rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr hsub]

private lemma continuousOn_primitive_Icc {t T : ℝ} (htT : t ≤ T) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume t T) :
    ContinuousOn (fun s ↦ ∫ τ in t..s, g τ) (Icc t T) := by
  simpa [uIcc_of_le htT] using intervalIntegral.continuousOn_primitive_interval' hg (a := t)
    (by rw [uIcc_of_le htT]; exact ⟨le_rfl, htT⟩)

private lemma hasDerivAt_intervalIntegral_Icc {t T s : ℝ} (hs : s ∈ Ioo t T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc t T)) : HasDerivAt (fun r ↦ ∫ τ in t..r, g τ) (g s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hg.continuousAt (Icc_mem_nhds hs.1 hs.2))

private lemma linear_ode_eq_zero_of_hasDerivAt {t T : ℝ} (htT : t ≤ T) {c f : ℝ → ℝ}
    (hc : ContinuousOn c (Icc t T)) (hf : ContinuousOn f (Icc t T))
    (hderiv : ∀ s ∈ Ioo t T, HasDerivAt f (c s * f s) s) (hinit : f t = 0) :
    ∀ s ∈ Icc t T, f s = 0 := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (-∫ τ in t..s, c τ)
  have hg_c := hf.mul (Real.continuous_exp.comp_continuousOn
    (continuousOn_primitive_Icc htT (hc.intervalIntegrable_of_Icc htT)).neg)
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hts
  · exact hinit
  · obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hts
      (hg_c.mono (Icc_subset_Icc_right hs.2)) fun r hr ↦ by
        have hI := (hasDerivAt_intervalIntegral_Icc ⟨hr.1, hr.2.trans_le hs.2⟩ hc).neg.exp
        convert (hderiv r ⟨hr.1, hr.2.trans_le hs.2⟩).mul hI using 1; ring
    have hgs : g s = 0 := by
      have hsub := sub_eq_zero.mp ((div_eq_zero_iff.mp hξ.symm).resolve_right
        (sub_ne_zero.mpr hts.ne'))
      simpa [g, hinit] using hsub
    exact (mul_eq_zero.mp hgs).resolve_right (Real.exp_ne_zero _)

private lemma linear_ode_exp_integral {t T : ℝ} (htT : t ≤ T) {c f : ℝ → ℝ}
    (hc : ContinuousOn c (Icc t T)) (hf : ContinuousOn f (Icc t T))
    (hderiv : ∀ s ∈ Ioo t T, HasDerivAt f (c s * f s) s) (hinit : f t = 1) :
    ∀ s ∈ Icc t T, f s = Real.exp (∫ τ in t..s, c τ) := by
  let h : ℝ → ℝ := fun s ↦ f s - Real.exp (∫ τ in t..s, c τ)
  have hh_c := hf.sub (Real.continuous_exp.comp_continuousOn
    (continuousOn_primitive_Icc htT (hc.intervalIntegrable_of_Icc htT)))
  refine fun s hs ↦ sub_eq_zero.mp (linear_ode_eq_zero_of_hasDerivAt htT hc hh_c
    (fun r hr ↦ ?_) (by dsimp [h]; simp [hinit]) s hs)
  exact ((hderiv r hr).sub (hasDerivAt_intervalIntegral_Icc hr hc).exp).congr_deriv
    (by dsimp [h]; ring)

private lemma integrable_continuousOn_mul_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {a b s : ℝ} (hsb : s ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) {F : ℝ × Ω → ℝ}
    (hF : Integrable F ((volume.restrict (Ioc a b)).prod P)) {A : Set Ω} :
    Integrable (fun p : ℝ × Ω ↦ g p.1 * F p)
      ((volume.restrict (Ioc a s)).prod (P.restrict A)) := by
  have hmono : (volume.restrict (Ioc a s)).prod (P.restrict A) ≤
      (volume.restrict (Ioc a b)).prod P :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hsb) le_rfl)
      Measure.restrict_le_self
  have hF_sub := hF.mono_measure hmono
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove
  have hg_meas : AEStronglyMeasurable (fun p : ℝ × Ω ↦ g p.1)
      ((volume.restrict (Ioc a s)).prod (P.restrict A)) :=
    (((hg.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mono_measure hmono
  refine (hF_sub.norm.const_mul (max C 0)).mono' (hg_meas.mul hF_sub.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with ⟨r, ω⟩ hr
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hC ⟨r, ⟨hr.1.le, hr.2.trans hsb⟩, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)

private lemma isItoProcess_setIntegral_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {Y dY gY : ℝ≥0 → Ω → ℝ} {dR : ℝ → Ω → ℝ}
    (hY : IsItoProcess ℱ W P Y dY gY) (hBY : BrownianIntegrable ℱ P gY)
    {t s : ℝ≥0} (hts : t ≤ s) {A : Set Ω} (hA : MeasurableSet[ℱ t] A)
    (hYt_int : Integrable (Y t) P) (hYs_int : Integrable (Y s) P)
    (hd_prod : Integrable (fun p : ℝ × Ω ↦ dR p.1 p.2)
      ((volume.restrict (Ioc (t : ℝ) (s : ℝ))).prod (P.restrict A)))
    (hd_eq : ∀ r : ℝ≥0, ∀ ω, dY r ω = dR (r : ℝ) ω) :
    ∫ ω in A, Y s ω ∂P =
      ∫ ω in A, Y t ω ∂P + ∫ r in (t : ℝ)..(s : ℝ), ∫ ω in A, dR r ω ∂P := by
  have hW := hY.isFilteredPreBrownian
  have hM := hW.martingale_itoIntegral hY.ae_continuous_W hBY
  have hdiff : (fun ω ↦ Y s ω - Y t ω) =ᵐ[P] fun ω ↦ (∫ r in (t : ℝ)..(s : ℝ), dR r ω) +
      (hW.itoIntegral gY s ω - hW.itoIntegral gY t ω) := by
    filter_upwards [hY.eq_indist.ae_eq_eval s, hY.eq_indist.ae_eq_eval t,
      (hW.localItoIntegral_eq_itoIntegral_indist hY.ae_continuous_W hBY).ae_eq_eval s,
      (hW.localItoIntegral_eq_itoIntegral_indist hY.ae_continuous_W hBY).ae_eq_eval t,
      hY.ae_integrableOn_drift] with ω hYs hYt hMs hMt hdrift
    have hsplit : (∫ r in Ioc 0 s, dY r ω ∂nnvolume) - ∫ r in Ioc 0 t, dY r ω ∂nnvolume =
        ∫ r in Ioc t s, dY r ω ∂nnvolume := by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le hts,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hdrift t)
          ((hdrift s).mono_set (Ioc_subset_Ioc_left zero_le))]; ring
    have hnn : ∫ r in Ioc t s, dY r ω ∂nnvolume = ∫ r in (t : ℝ)..(s : ℝ), dR r ω := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ hd_eq r ω,
        integral_Ioc_nnvolume_eq_intervalIntegral (fun r ↦ dR (r : ℝ) ω) hts]
      exact intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le (NNReal.coe_le_coe.mpr hts)] at hr
        rw [Real.coe_toNNReal r (t.coe_nonneg.trans hr.1)]
    rw [hYs, hYt, hMs, hMt]; linarith [hsplit, hnn]
  have hM_eq : ∫ ω in A, (hW.itoIntegral gY s ω - hW.itoIntegral gY t ω) ∂P = 0 := by
    rw [integral_sub (hM.integrable s).integrableOn (hM.integrable t).integrableOn,
      ← setIntegral_condExp (ℱ.le t) (hM.integrable s) hA,
      setIntegral_congr_ae (ℱ.le t _ hA) ((hM.condExp_ae_eq hts).mono fun _ h _ ↦ h), sub_self]
  have hcon := setIntegral_congr_ae (ℱ.le t _ hA) (hdiff.mono fun _ h _ ↦ h)
  have hle : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hts
  have hF_int : Integrable (fun ω ↦ ∫ r in (t : ℝ)..(s : ℝ), dR r ω) (P.restrict A) := by
    simpa only [intervalIntegral.integral_of_le hle] using hd_prod.integral_prod_right
  have hM_int : Integrable (fun ω ↦ hW.itoIntegral gY s ω - hW.itoIntegral gY t ω)
      (P.restrict A) := ((hM.integrable s).sub (hM.integrable t)).integrableOn
  rw [integral_sub hYs_int.integrableOn hYt_int.integrableOn, integral_add hF_int hM_int, hM_eq,
    add_zero] at hcon
  simp_rw [intervalIntegral.integral_of_le hle] at hcon
  rw [← MeasureTheory.integral_integral_swap hd_prod] at hcon
  rw [intervalIntegral.integral_of_le hle]; linarith

private lemma natDegree_quadratic_eq_two {c₀ c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2).natDegree = 2 := by
  have hlt : (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X).natDegree < 2 :=
    (Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt (by simp) (Polynomial.natDegree_mul_le.trans_lt (by simp)))
  have h2 : (Polynomial.C c₂ * Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 c₂ hc₂
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (h2.symm ▸ hlt), h2]


end PrivateHelpers


/-! ### 1. Polynomial Diffusion Generator Matrix, Moment ODEs, and `lem:tech` -/

section PolynomialMomentsAndLemTech

/-- `3 × 3` upper-triangular generator matrix `M(t)` on `span{1, x, x^2}` for a polynomial
diffusion with drift `m₀(t) + m₁(t) x` and squared diffusion `a₀(t) + a₁(t) x + a₂(t) x^2`. -/
def polyGeneratorMatrix (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => m₀ t | 0, 2 => a₀ t | 1, 1 => m₁ t | 1, 2 => 2 * m₀ t + a₁ t
    | 2, 2 => 2 * m₁ t + a₂ t | _, _ => 0

/-- Function-level unfolding of `polyGeneratorMatrix`. -/
lemma polyGeneratorMatrix_def (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ t = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 1 => m₀ t | 0, 2 => a₀ t | 1, 1 => m₁ t | 1, 2 => 2 * m₀ t + a₁ t
      | 2, 2 => 2 * m₁ t + a₂ t | _, _ => 0 := by rfl

/-- Entrywise evaluation of `polyGeneratorMatrix`. -/
@[simp, grind =]
lemma polyGeneratorMatrix_apply (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t : ℝ) (i j : Fin 3) :
    polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ t i j = match i, j with
      | 0, 1 => m₀ t | 0, 2 => a₀ t | 1, 1 => m₁ t | 1, 2 => 2 * m₀ t + a₁ t
      | 2, 2 => 2 * m₁ t + a₂ t | _, _ => 0 := by rfl

/-- `polyGeneratorMatrix` is upper triangular (`M_{i, j}(t) = 0` for `j < i`). -/
lemma polyGeneratorMatrix_isUpperTriangular (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    (polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ t).IsUpperTriangular := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Action of the polynomial diffusion generator on `1`, `x`, and `x^2`. -/
theorem itoGenerator_monomial_le_two {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} {μ σ : ℝ → ℝ → ℝ}
    (hcoeff : IsPolynomialDiffusionCoeffs m₀ m₁ a₀ a₁ a₂ μ σ) (t x : ℝ) :
    itoGenerator (μ t) (σ t) (fun _ ↦ (1 : ℝ)) x = 0 ∧
      itoGenerator (μ t) (σ t) id x = m₀ t + m₁ t * x ∧
      itoGenerator (μ t) (σ t) (fun y ↦ y ^ 2) x =
        a₀ t + (2 * m₀ t + a₁ t) * x + (2 * m₁ t + a₂ t) * x ^ 2 := by
  rw [isPolynomialDiffusionCoeffs_iff] at hcoeff
  exact ⟨by rw [itoGenerator_const, Pi.zero_apply], by rw [itoGenerator_id, hcoeff.1 t x],
    by rw [itoGenerator_sq, hcoeff.1 t x, hcoeff.2 t x]; ring⟩

/-- Itô's formula derivation of the integral equations for the `A`-restricted first and second
moments (`A ∈ ℱ t`) of a polynomial diffusion `IsItoProcess`. -/
theorem isItoProcess_moment_setIntegral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} {μ σ : ℝ → ℝ → ℝ}
    (hX : IsItoProcess ℱ W P X (fun s ω ↦ μ (s : ℝ) (X s ω)) (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hcoeff : IsPolynomialDiffusionCoeffs m₀ m₁ a₀ a₁ a₂ μ σ) {t T : ℝ≥0} (htT : t ≤ T)
    (hm₀ : ContinuousOn m₀ (Icc (t : ℝ) (T : ℝ))) (hm₁ : ContinuousOn m₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₀ : ContinuousOn a₀ (Icc (t : ℝ) (T : ℝ))) (ha₁ : ContinuousOn a₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₂ : ContinuousOn a₂ (Icc (t : ℝ) (T : ℝ)))
    (hB1 : BrownianIntegrable ℱ P (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hB2 : BrownianIntegrable ℱ P (fun s ω ↦ 2 * X s ω * σ (s : ℝ) (X s ω)))
    (hX_int : ∀ s ∈ Icc t T, Integrable (X s) P)
    (hX2_int : ∀ s ∈ Icc t T, Integrable (fun ω ↦ X s ω ^ 2) P)
    (hX_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    (hX2_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2 ^ 2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) {s : ℝ≥0} (hts : t ≤ s) (hsT : s ≤ T) :
    (∫ ω in A, X s ω ∂P = ∫ ω in A, X t ω ∂P + ∫ r in (t : ℝ)..(s : ℝ),
        (m₀ r * P.real A + m₁ r * ∫ ω in A, X r.toNNReal ω ∂P)) ∧
    (∫ ω in A, X s ω ^ 2 ∂P = ∫ ω in A, X t ω ^ 2 ∂P + ∫ r in (t : ℝ)..(s : ℝ),
        (a₀ r * P.real A + (2 * m₀ r + a₁ r) * ∫ ω in A, X r.toNNReal ω ∂P +
          (2 * m₁ r + a₂ r) * ∫ ω in A, X r.toNNReal ω ^ 2 ∂P)) := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  rw [isPolynomialDiffusionCoeffs_iff] at hcoeff
  have h1_prod : Integrable (fun _ : ℝ × Ω ↦ (1 : ℝ))
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P) := integrable_const _
  have hts' : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hts
  have hsT' : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
  have hm0_int : Integrable (fun p : ℝ × Ω ↦ m₀ p.1)
      ((volume.restrict (Ioc (t : ℝ) (s : ℝ))).prod (P.restrict A)) := by
    simpa only [mul_one] using integrable_continuousOn_mul_prod hsT' hm₀ h1_prod (A := A) (s := s)
  have hd1_prod : Integrable (fun p : ℝ × Ω ↦ m₀ p.1 + m₁ p.1 * X p.1.toNNReal p.2)
      ((volume.restrict (Ioc (t : ℝ) (s : ℝ))).prod (P.restrict A)) :=
    hm0_int.add (integrable_continuousOn_mul_prod hsT' hm₁ hX_prod (A := A) (s := s))
  have ha0_int : Integrable (fun p : ℝ × Ω ↦ a₀ p.1)
      ((volume.restrict (Ioc (t : ℝ) (s : ℝ))).prod (P.restrict A)) := by
    simpa only [mul_one] using integrable_continuousOn_mul_prod hsT' ha₀ h1_prod (A := A) (s := s)
  have hd2_prod : Integrable (fun p : ℝ × Ω ↦ a₀ p.1 +
      (2 * m₀ p.1 + a₁ p.1) * X p.1.toNNReal p.2 +
      (2 * m₁ p.1 + a₂ p.1) * X p.1.toNNReal p.2 ^ 2)
      ((volume.restrict (Ioc (t : ℝ) (s : ℝ))).prod (P.restrict A)) :=
    (ha0_int.add (integrable_continuousOn_mul_prod hsT'
      ((continuousOn_const (c := (2 : ℝ)).mul hm₀).add ha₁) hX_prod (A := A) (s := s))).add
      (integrable_continuousOn_mul_prod hsT'
        ((continuousOn_const (c := (2 : ℝ)).mul hm₁).add ha₂) hX2_prod (A := A) (s := s))
  have hsub1 := isItoProcess_setIntegral_sub hX hB1 hts hA (hX_int t ⟨le_rfl, htT⟩)
    (hX_int s ⟨hts, hsT⟩) (dR := fun u ω ↦ m₀ u + m₁ u * X u.toNNReal ω) hd1_prod
    (fun r ω ↦ by simp [hcoeff.1, Real.toNNReal_coe])
  have hX2_ito := hX.comp_contDiff (by fun_prop : ContDiff ℝ 2 (fun z : ℝ ↦ z ^ 2))
  have hd1 : ∀ y : ℝ, deriv (fun z : ℝ ↦ z ^ 2) y = 2 * y := fun y ↦ by
    simp [(hasDerivAt_pow 2 y).deriv]
  have hd2 : ∀ y : ℝ, deriv (deriv (fun z : ℝ ↦ z ^ 2)) y = 2 := fun y ↦ by
    rw [show deriv (fun z : ℝ ↦ z ^ 2) = fun z : ℝ ↦ 2 * z from funext hd1]
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul 2).deriv
  have hB2' : BrownianIntegrable ℱ P
      (fun r ω ↦ deriv (fun z : ℝ ↦ z ^ 2) (X r ω) * σ (r : ℝ) (X r ω)) := by
    rwa [show (fun r ω ↦ deriv (fun z : ℝ ↦ z ^ 2) (X r ω) * σ (r : ℝ) (X r ω)) =
      fun r ω ↦ 2 * X r ω * σ (r : ℝ) (X r ω) from by ext r ω; rw [hd1]]
  have hsub2 := isItoProcess_setIntegral_sub hX2_ito hB2' hts hA (hX2_int t ⟨le_rfl, htT⟩)
    (hX2_int s ⟨hts, hsT⟩)
    (dR := fun u ω ↦
      a₀ u + (2 * m₀ u + a₁ u) * X u.toNNReal ω + (2 * m₁ u + a₂ u) * X u.toNNReal ω ^ 2)
    hd2_prod (fun r ω ↦ by simp only [Real.toNNReal_coe, hd1, hd2, hcoeff.1, hcoeff.2]; ring)
  have hco_fn : ∀ r ∈ uIcc (t : ℝ) (s : ℝ), r.toNNReal ∈ Icc t T := fun r hr ↦ by
    rw [uIcc_of_le hts'] at hr
    exact ⟨(Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr.1)).mpr hr.1,
      Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hsT')⟩
  refine ⟨?_, ?_⟩
  · rw [hsub1]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [integral_add (integrable_const _).integrableOn
      ((hX_int r.toNNReal (hco_fn r hr)).integrableOn.const_mul _),
      setIntegral_const, smul_eq_mul, integral_const_mul]; ring
  · rw [hsub2]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hiX := (hX_int r.toNNReal (hco_fn r hr)).integrableOn (s := A)
    have hiX2 := (hX2_int r.toNNReal (hco_fn r hr)).integrableOn (s := A)
    rw [integral_add (f := fun ω ↦ a₀ r + (2 * m₀ r + a₁ r) * X r.toNNReal ω)
        ((integrable_const _).integrableOn.add (hiX.const_mul _)) (hiX2.const_mul _),
      integral_add (f := fun _ ↦ a₀ r) (integrable_const _).integrableOn (hiX.const_mul _),
      setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul]; ring

/-- Itô's formula derivation of the linear ODE system satisfied on `(t, T)` by the `A`-restricted
first and second moments (`A ∈ ℱ t`) of a polynomial diffusion. -/
theorem isItoProcess_moment_setIntegral_hasDerivAt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} {μ σ : ℝ → ℝ → ℝ}
    (hX : IsItoProcess ℱ W P X (fun s ω ↦ μ (s : ℝ) (X s ω)) (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hcoeff : IsPolynomialDiffusionCoeffs m₀ m₁ a₀ a₁ a₂ μ σ) {t T : ℝ≥0} (htT : t ≤ T)
    (hm₀ : ContinuousOn m₀ (Icc (t : ℝ) (T : ℝ))) (hm₁ : ContinuousOn m₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₀ : ContinuousOn a₀ (Icc (t : ℝ) (T : ℝ))) (ha₁ : ContinuousOn a₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₂ : ContinuousOn a₂ (Icc (t : ℝ) (T : ℝ)))
    (hB1 : BrownianIntegrable ℱ P (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hB2 : BrownianIntegrable ℱ P (fun s ω ↦ 2 * X s ω * σ (s : ℝ) (X s ω)))
    (hX_int : ∀ s ∈ Icc t T, Integrable (X s) P)
    (hX2_int : ∀ s ∈ Icc t T, Integrable (fun ω ↦ X s ω ^ 2) P)
    (hX_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    (hX2_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2 ^ 2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    let u₁ : ℝ → ℝ := fun r ↦ ∫ ω in A, X r.toNNReal ω ∂P
    let u₂ : ℝ → ℝ := fun r ↦ ∫ ω in A, X r.toNNReal ω ^ 2 ∂P
    ContinuousOn u₁ (Icc (t : ℝ) (T : ℝ)) ∧ ContinuousOn u₂ (Icc (t : ℝ) (T : ℝ)) ∧
    ∀ s ∈ Ioo (t : ℝ) (T : ℝ),
      HasDerivAt u₁ (m₀ s * P.real A + m₁ s * u₁ s) s ∧
      HasDerivAt u₂ (a₀ s * P.real A + (2 * m₀ s + a₁ s) * u₁ s +
        (2 * m₁ s + a₂ s) * u₂ s) s := by
  intro u₁ u₂
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  let g₁ : ℝ → ℝ := fun r ↦ m₀ r * P.real A + m₁ r * u₁ r
  let g₂ : ℝ → ℝ := fun r ↦ a₀ r * P.real A + (2 * m₀ r + a₁ r) * u₁ r + (2 * m₁ r + a₂ r) * u₂ r
  have htT' : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  have hint_eq : ∀ s ∈ Icc (t : ℝ) (T : ℝ),
      u₁ s = u₁ t + ∫ r in (t : ℝ)..s, g₁ r ∧ u₂ s = u₂ t + ∫ r in (t : ℝ)..s, g₂ r :=
    fun s hs ↦ by
      have hm := isItoProcess_moment_setIntegral_eq hX hcoeff htT hm₀ hm₁ ha₀ ha₁ ha₂
        hB1 hB2 hX_int hX2_int hX_prod hX2_prod hA
        ((Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hs.1)).mpr hs.1)
        (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      rw [Real.coe_toNNReal s (t.coe_nonneg.trans hs.1)] at hm
      simpa only [u₁, u₂, Real.toNNReal_coe] using hm
  have hprod_sub : ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod (P.restrict A)) ≤
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P) :=
    Measure.prod_mono le_rfl (Measure.restrict_le_self (μ := P) (s := A))
  have hu₁_int : IntervalIntegrable u₁ volume (t : ℝ) (T : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT']
    have hsub := hX_prod.mono_measure hprod_sub
    exact hsub.norm.integral_prod_left.mono' hsub.integral_prod_left.aestronglyMeasurable
      (.of_forall fun _ ↦ norm_integral_le_integral_norm _)
  have hu₂_int : IntervalIntegrable u₂ volume (t : ℝ) (T : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT']
    have hsub := hX2_prod.mono_measure hprod_sub
    exact hsub.integral_prod_left.mono' hsub.integral_prod_left.aestronglyMeasurable
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg
        (setIntegral_nonneg (ℱ.le t _ hA) fun _ _ ↦ sq_nonneg _)])
  have hg₁_int : IntervalIntegrable g₁ volume (t : ℝ) (T : ℝ) :=
    ((hm₀.intervalIntegrable_of_Icc htT').mul_const _).add
      (hu₁_int.continuousOn_mul (uIcc_of_le htT' ▸ hm₁))
  have hg₂_int : IntervalIntegrable g₂ volume (t : ℝ) (T : ℝ) :=
    (((ha₀.intervalIntegrable_of_Icc htT').mul_const _).add
      (hu₁_int.continuousOn_mul (uIcc_of_le htT' ▸
        ((continuousOn_const (c := (2 : ℝ)).mul hm₀).add ha₁)))).add
      (hu₂_int.continuousOn_mul (uIcc_of_le htT' ▸
        ((continuousOn_const (c := (2 : ℝ)).mul hm₁).add ha₂)))
  have hu₁_c := (continuousOn_const.add (continuousOn_primitive_Icc htT' hg₁_int)).congr
    fun s hs ↦ (hint_eq s hs).1
  have hu₂_c := (continuousOn_const.add (continuousOn_primitive_Icc htT' hg₂_int)).congr
    fun s hs ↦ (hint_eq s hs).2
  have hg₁_c : ContinuousOn g₁ (Icc (t : ℝ) (T : ℝ)) :=
    (hm₀.mul continuousOn_const).add (hm₁.mul hu₁_c)
  have hg₂_c : ContinuousOn g₂ (Icc (t : ℝ) (T : ℝ)) :=
    ((ha₀.mul continuousOn_const).add
      (((continuousOn_const (c := (2 : ℝ)).mul hm₀).add ha₁).mul hu₁_c)).add
      (((continuousOn_const (c := (2 : ℝ)).mul hm₁).add ha₂).mul hu₂_c)
  refine ⟨hu₁_c, hu₂_c, fun s hs ↦ ?_⟩
  have hmvt := Icc_mem_nhds hs.1 hs.2
  exact ⟨((hasDerivAt_intervalIntegral_Icc hs hg₁_c).const_add (u₁ t)).congr_of_eventuallyEq
      (eventually_of_mem hmvt fun r hr ↦ (hint_eq r hr).1),
    ((hasDerivAt_intervalIntegral_Icc hs hg₂_c).const_add (u₂ t)).congr_of_eventuallyEq
      (eventually_of_mem hmvt fun r hr ↦ (hint_eq r hr).2)⟩

/-- Explicit `3 × 3` upper-triangular state-transition matrix `\Phi(t, s)` solving
`\partial_s \Phi(t, s) = \Phi(t, s) M(s)` with `\Phi(t, t) = I` by scalar variation of
constants from `(m_0, m_1, a_0, a_1, a_2)`. -/
def polyTransitionMatrix (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => Real.exp (∫ τ in t..s, m₁ τ) *
        ∫ τ in t..s, m₀ τ * Real.exp (-∫ ρ in t..τ, m₁ ρ)
    | 0, 2 => Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
        ∫ τ in t..s, (a₀ τ + (2 * m₀ τ + a₁ τ) * (Real.exp (∫ ρ in t..τ, m₁ ρ) *
          ∫ σ in t..τ, m₀ σ * Real.exp (-∫ η in t..σ, m₁ η))) *
          Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ))
    | 1, 1 => Real.exp (∫ τ in t..s, m₁ τ)
    | 1, 2 => Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
        ∫ τ in t..s, (2 * m₀ τ + a₁ τ) * Real.exp (∫ ρ in t..τ, m₁ ρ) *
          Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ))
    | 2, 2 => Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ))
    | _, _ => 0

/-- Function-level unfolding of `polyTransitionMatrix`. -/
lemma polyTransitionMatrix_def (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t s : ℝ) :
    polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => Real.exp (∫ τ in t..s, m₁ τ) *
          ∫ τ in t..s, m₀ τ * Real.exp (-∫ ρ in t..τ, m₁ ρ)
      | 0, 2 => Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
          ∫ τ in t..s, (a₀ τ + (2 * m₀ τ + a₁ τ) * (Real.exp (∫ ρ in t..τ, m₁ ρ) *
            ∫ σ in t..τ, m₀ σ * Real.exp (-∫ η in t..σ, m₁ η))) *
            Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ))
      | 1, 1 => Real.exp (∫ τ in t..s, m₁ τ)
      | 1, 2 => Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
          ∫ τ in t..s, (2 * m₀ τ + a₁ τ) * Real.exp (∫ ρ in t..τ, m₁ ρ) *
            Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ))
      | 2, 2 => Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ))
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `polyTransitionMatrix`. -/
@[simp, grind =]
lemma polyTransitionMatrix_apply (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t s : ℝ) (i j : Fin 3) :
    polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s i j = match i, j with
      | 0, 0 => 1
      | 0, 1 => Real.exp (∫ τ in t..s, m₁ τ) *
          ∫ τ in t..s, m₀ τ * Real.exp (-∫ ρ in t..τ, m₁ ρ)
      | 0, 2 => Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
          ∫ τ in t..s, (a₀ τ + (2 * m₀ τ + a₁ τ) * (Real.exp (∫ ρ in t..τ, m₁ ρ) *
            ∫ σ in t..τ, m₀ σ * Real.exp (-∫ η in t..σ, m₁ η))) *
            Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ))
      | 1, 1 => Real.exp (∫ τ in t..s, m₁ τ)
      | 1, 2 => Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
          ∫ τ in t..s, (2 * m₀ τ + a₁ τ) * Real.exp (∫ ρ in t..τ, m₁ ρ) *
            Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ))
      | 2, 2 => Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ))
      | _, _ => 0 := by rfl

/-- Initial condition `polyTransitionMatrix ... t t = 1`. -/
lemma polyTransitionMatrix_init (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t t = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entrywise continuity of `polyTransitionMatrix` on `[t, T]` when `(m₀, m₁, a₀, a₁, a₂)` are
continuous on `[t, T]`. -/
lemma polyTransitionMatrix_continuousOn {t T : ℝ} (htT : t ≤ T) {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ}
    (hm₀ : ContinuousOn m₀ (Icc t T)) (hm₁ : ContinuousOn m₁ (Icc t T))
    (ha₀ : ContinuousOn a₀ (Icc t T)) (ha₁ : ContinuousOn a₁ (Icc t T))
    (ha₂ : ContinuousOn a₂ (Icc t T)) :
    ∀ i j : Fin 3,
      ContinuousOn (fun s ↦ polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s i j) (Icc t T) := by
  have hi1 : ContinuousOn (fun r ↦ ∫ τ in t..r, m₁ τ) (Icc t T) :=
    continuousOn_primitive_Icc htT (hm₁.intervalIntegrable_of_Icc htT)
  have hi2 : ContinuousOn (fun r ↦ ∫ τ in t..r, (2 * m₁ τ + a₂ τ)) (Icc t T) :=
    continuousOn_primitive_Icc htT
      (((continuousOn_const.mul hm₁).add ha₂).intervalIntegrable_of_Icc htT)
  have he1 : ContinuousOn (fun r ↦ Real.exp (∫ τ in t..r, m₁ τ)) (Icc t T) :=
    Real.continuous_exp.comp_continuousOn hi1
  have hen1 : ContinuousOn (fun r ↦ Real.exp (-∫ τ in t..r, m₁ τ)) (Icc t T) :=
    Real.continuous_exp.comp_continuousOn hi1.neg
  have he2 : ContinuousOn (fun r ↦ Real.exp (∫ τ in t..r, (2 * m₁ τ + a₂ τ))) (Icc t T) :=
    Real.continuous_exp.comp_continuousOn hi2
  have hen2 : ContinuousOn (fun r ↦ Real.exp (-∫ τ in t..r, (2 * m₁ τ + a₂ τ))) (Icc t T) :=
    Real.continuous_exp.comp_continuousOn hi2.neg
  have h01_int : ContinuousOn (fun r ↦ ∫ τ in t..r, m₀ τ * Real.exp (-∫ ρ in t..τ, m₁ ρ))
      (Icc t T) :=
    continuousOn_primitive_Icc htT ((hm₀.mul hen1).intervalIntegrable_of_Icc htT)
  have h01 : ContinuousOn (fun r ↦ Real.exp (∫ τ in t..r, m₁ τ) *
      ∫ τ in t..r, m₀ τ * Real.exp (-∫ ρ in t..τ, m₁ ρ)) (Icc t T) := he1.mul h01_int
  have h12_int : ContinuousOn (fun r ↦ ∫ τ in t..r,
      (2 * m₀ τ + a₁ τ) * Real.exp (∫ ρ in t..τ, m₁ ρ) *
        Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ))) (Icc t T) :=
    continuousOn_primitive_Icc htT
      (((((continuousOn_const.mul hm₀).add ha₁).mul he1).mul hen2).intervalIntegrable_of_Icc htT)
  have h02_int : ContinuousOn (fun r ↦ ∫ τ in t..r,
      (a₀ τ + (2 * m₀ τ + a₁ τ) * (Real.exp (∫ ρ in t..τ, m₁ ρ) *
        ∫ σ in t..τ, m₀ σ * Real.exp (-∫ η in t..σ, m₁ η))) *
        Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ))) (Icc t T) :=
    continuousOn_primitive_Icc htT
      (((ha₀.add (((continuousOn_const.mul hm₀).add ha₁).mul h01)).mul
        hen2).intervalIntegrable_of_Icc htT)
  intro i j; fin_cases i <;> fin_cases j <;> simp only [polyTransitionMatrix_apply]
  · exact continuousOn_const
  · exact h01
  · exact he2.mul h02_int
  · exact continuousOn_const
  · exact he1
  · exact he2.mul h12_int
  · exact continuousOn_const
  · exact continuousOn_const
  · exact he2

/-- Entrywise derivative of `polyTransitionMatrix` on `(t, T)`:
`\partial_s \Phi(t, s) = \Phi(t, s) M(s)`. -/
lemma polyTransitionMatrix_hasDerivAt {t T : ℝ} (htT : t ≤ T) {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ}
    (hm₀ : ContinuousOn m₀ (Icc t T)) (hm₁ : ContinuousOn m₁ (Icc t T))
    (ha₀ : ContinuousOn a₀ (Icc t T)) (ha₁ : ContinuousOn a₁ (Icc t T))
    (ha₂ : ContinuousOn a₂ (Icc t T)) :
    ∀ s ∈ Ioo t T, ∀ i j : Fin 3,
      HasDerivAt (fun r ↦ polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t r i j)
        ((polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ s) i j)
        s := by
  have hi1 : ContinuousOn (fun r ↦ ∫ τ in t..r, m₁ τ) (Icc t T) :=
    continuousOn_primitive_Icc htT (hm₁.intervalIntegrable_of_Icc htT)
  have hi2 : ContinuousOn (fun r ↦ ∫ τ in t..r, (2 * m₁ τ + a₂ τ)) (Icc t T) :=
    continuousOn_primitive_Icc htT
      (((continuousOn_const.mul hm₁).add ha₂).intervalIntegrable_of_Icc htT)
  have he1 : ContinuousOn (fun r ↦ Real.exp (∫ τ in t..r, m₁ τ)) (Icc t T) :=
    Real.continuous_exp.comp_continuousOn hi1
  have hen1 : ContinuousOn (fun r ↦ Real.exp (-∫ τ in t..r, m₁ τ)) (Icc t T) :=
    Real.continuous_exp.comp_continuousOn hi1.neg
  have hen2 : ContinuousOn (fun r ↦ Real.exp (-∫ τ in t..r, (2 * m₁ τ + a₂ τ))) (Icc t T) :=
    Real.continuous_exp.comp_continuousOn hi2.neg
  have h01 : ContinuousOn (fun r ↦ Real.exp (∫ τ in t..r, m₁ τ) *
      ∫ τ in t..r, m₀ τ * Real.exp (-∫ ρ in t..τ, m₁ ρ)) (Icc t T) :=
    he1.mul (continuousOn_primitive_Icc htT ((hm₀.mul hen1).intervalIntegrable_of_Icc htT))
  intro s hs i j
  have hd_i1 : HasDerivAt (fun r ↦ ∫ τ in t..r, m₁ τ) (m₁ s) s :=
    hasDerivAt_intervalIntegral_Icc hs hm₁
  have hd_i2 : HasDerivAt (fun r ↦ ∫ τ in t..r, (2 * m₁ τ + a₂ τ)) (2 * m₁ s + a₂ s) s :=
    hasDerivAt_intervalIntegral_Icc hs ((continuousOn_const.mul hm₁).add ha₂)
  have hd_e1 := hd_i1.exp
  have hd_e2 := hd_i2.exp
  have hd_01_int := hasDerivAt_intervalIntegral_Icc hs (hm₀.mul hen1)
  have hd_01 : HasDerivAt (fun r ↦ Real.exp (∫ τ in t..r, m₁ τ) *
      ∫ τ in t..r, m₀ τ * Real.exp (-∫ ρ in t..τ, m₁ ρ))
      (m₀ s + m₁ s * polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s 0 1) s := by
    have hmul := hd_e1.mul hd_01_int
    refine hmul.congr_deriv ?_
    simp only [polyTransitionMatrix_apply, Pi.mul_apply]
    have hex : Real.exp (∫ τ in t..s, m₁ τ) * Real.exp (-∫ τ in t..s, m₁ τ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show Real.exp (∫ τ in t..s, m₁ τ) * (m₀ s * Real.exp (-∫ τ in t..s, m₁ τ)) =
      m₀ s * (Real.exp (∫ τ in t..s, m₁ τ) * Real.exp (-∫ τ in t..s, m₁ τ)) by ring, hex, mul_one]
    ring
  have hd_12_int := hasDerivAt_intervalIntegral_Icc hs
    ((((continuousOn_const (c := (2 : ℝ)).mul hm₀).add ha₁).mul he1).mul hen2)
  have hd_12 : HasDerivAt (fun r ↦ Real.exp (∫ τ in t..r, (2 * m₁ τ + a₂ τ)) *
      ∫ τ in t..r, (2 * m₀ τ + a₁ τ) * Real.exp (∫ ρ in t..τ, m₁ ρ) *
        Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ)))
      ((2 * m₀ s + a₁ s) * polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s 1 1 +
        (2 * m₁ s + a₂ s) * polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s 1 2) s := by
    have hmul := hd_e2.mul hd_12_int
    refine hmul.congr_deriv ?_
    simp only [polyTransitionMatrix_apply, Pi.mul_apply, Pi.add_apply]
    have hex : Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
        Real.exp (-∫ τ in t..s, (2 * m₁ τ + a₂ τ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
        ((2 * m₀ s + a₁ s) * Real.exp (∫ ρ in t..s, m₁ ρ) *
          Real.exp (-∫ τ in t..s, (2 * m₁ τ + a₂ τ))) =
      ((2 * m₀ s + a₁ s) * Real.exp (∫ ρ in t..s, m₁ ρ)) *
        (Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
          Real.exp (-∫ τ in t..s, (2 * m₁ τ + a₂ τ))) by ring, hex, mul_one]
    ring
  have hd_02_int := hasDerivAt_intervalIntegral_Icc hs
    ((ha₀.add (((continuousOn_const (c := (2 : ℝ)).mul hm₀).add ha₁).mul h01)).mul hen2)
  have hd_02 : HasDerivAt (fun r ↦ Real.exp (∫ τ in t..r, (2 * m₁ τ + a₂ τ)) *
      ∫ τ in t..r, (a₀ τ + (2 * m₀ τ + a₁ τ) * (Real.exp (∫ ρ in t..τ, m₁ ρ) *
        ∫ σ in t..τ, m₀ σ * Real.exp (-∫ η in t..σ, m₁ η))) *
        Real.exp (-∫ ρ in t..τ, (2 * m₁ ρ + a₂ ρ)))
      (a₀ s + (2 * m₀ s + a₁ s) * polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s 0 1 +
        (2 * m₁ s + a₂ s) * polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s 0 2) s := by
    have hmul := hd_e2.mul hd_02_int
    refine hmul.congr_deriv ?_
    simp only [polyTransitionMatrix_apply, Pi.mul_apply, Pi.add_apply]
    have hex : Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
        Real.exp (-∫ τ in t..s, (2 * m₁ τ + a₂ τ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
        ((a₀ s + (2 * m₀ s + a₁ s) * (Real.exp (∫ ρ in t..s, m₁ ρ) *
          ∫ σ in t..s, m₀ σ * Real.exp (-∫ η in t..σ, m₁ η))) *
          Real.exp (-∫ τ in t..s, (2 * m₁ τ + a₂ τ))) =
      (a₀ s + (2 * m₀ s + a₁ s) * (Real.exp (∫ ρ in t..s, m₁ ρ) *
        ∫ σ in t..s, m₀ σ * Real.exp (-∫ η in t..σ, m₁ η))) *
        (Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) *
          Real.exp (-∫ τ in t..s, (2 * m₁ τ + a₂ τ))) by ring, hex, mul_one]
    ring
  fin_cases i <;> fin_cases j <;>
    simp only [polyTransitionMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three,
      polyGeneratorMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
  · simpa using hasDerivAt_const s (1 : ℝ)
  · simpa [polyTransitionMatrix_apply, add_comm, mul_comm] using hd_01
  · simpa [polyTransitionMatrix_apply, add_comm, add_left_comm, mul_comm] using hd_02
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa [mul_comm] using hd_e1
  · simpa [polyTransitionMatrix_apply, mul_comm] using hd_12
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa [mul_comm] using hd_e2

private lemma polyMomentMatrixODE_sol_aux {t T : ℝ} (htT : t ≤ T) {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ}
    (hm₁ : ContinuousOn m₁ (Icc t T)) (ha₂ : ContinuousOn a₂ (Icc t T))
    {Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hΦ_init : Φ t = 1)
    (hΦ_cont : ∀ i j : Fin 3, ContinuousOn (fun s ↦ Φ s i j) (Icc t T))
    (hΦ_ode : ∀ s ∈ Ioo t T, ∀ i j : Fin 3,
      HasDerivAt (fun r ↦ Φ r i j)
        ((Φ s * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ s) i j) s) :
    ∀ s ∈ Icc t T,
      (Φ s).IsUpperTriangular ∧ Φ s 0 0 = 1 ∧
      Φ s 1 1 = Real.exp (∫ τ in t..s, m₁ τ) ∧ 0 < Φ s 1 1 ∧
      Φ s 2 2 = Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) ∧ 0 < Φ s 2 2 ∧
      (Polynomial.C (Φ s 0 2) + Polynomial.C (Φ s 1 2) * Polynomial.X +
        Polynomial.C (Φ s 2 2) * Polynomial.X ^ 2).natDegree = 2 ∧
      0 < (Polynomial.C (Φ s 0 2) + Polynomial.C (Φ s 1 2) * Polynomial.X +
        Polynomial.C (Φ s 2 2) * Polynomial.X ^ 2).leadingCoeff := by
  have hcol0 : ∀ i : Fin 3, ∀ s ∈ Icc t T, Φ s i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 :=
    fun i s hs ↦ sub_eq_zero.mp (linear_ode_eq_zero_of_hasDerivAt htT continuousOn_const
      ((hΦ_cont i 0).sub continuousOn_const) (fun r hr ↦ by
        have hmul : (Φ r * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ r) i 0 = 0 := by
          simp [Matrix.mul_apply]
        convert (hΦ_ode r hr i 0).sub_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i 0) using 1
        rw [hmul, zero_mul]) (by simp [hΦ_init]) s hs)
  have h00 : ∀ s ∈ Icc t T, Φ s 0 0 = 1 := fun s hs ↦ by simpa using hcol0 0 s hs
  have h10 : ∀ s ∈ Icc t T, Φ s 1 0 = 0 := fun s hs ↦ by simpa using hcol0 1 s hs
  have h20 : ∀ s ∈ Icc t T, Φ s 2 0 = 0 := fun s hs ↦ by simpa using hcol0 2 s hs
  have h21 : ∀ s ∈ Icc t T, Φ s 2 1 = 0 := fun s hs ↦
    linear_ode_eq_zero_of_hasDerivAt htT hm₁ (hΦ_cont 2 1) (fun r hr ↦ by
      have hmul : (Φ r * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ r) 2 1 = m₁ r * Φ r 2 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, h20 r ⟨hr.1.le, hr.2.le⟩, mul_comm]
      simpa [hmul] using hΦ_ode r hr 2 1) (by simp [hΦ_init]) s hs
  have h11 : ∀ s ∈ Icc t T, Φ s 1 1 = Real.exp (∫ τ in t..s, m₁ τ) := fun s hs ↦
    linear_ode_exp_integral htT hm₁ (hΦ_cont 1 1) (fun r hr ↦ by
      have hmul : (Φ r * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ r) 1 1 = m₁ r * Φ r 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, h10 r ⟨hr.1.le, hr.2.le⟩, mul_comm]
      simpa [hmul] using hΦ_ode r hr 1 1) (by simp [hΦ_init]) s hs
  have h22 : ∀ s ∈ Icc t T, Φ s 2 2 = Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) := fun s hs ↦
    linear_ode_exp_integral htT ((continuousOn_const (c := (2 : ℝ)).mul hm₁).add ha₂)
      (hΦ_cont 2 2) (fun r hr ↦ by
        have hmul : (Φ r * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ r) 2 2 =
            (2 * m₁ r + a₂ r) * Φ r 2 2 := by
          simp [Matrix.mul_apply, Fin.sum_univ_three, h20 r ⟨hr.1.le, hr.2.le⟩,
            h21 r ⟨hr.1.le, hr.2.le⟩, mul_comm]
        simpa [hmul] using hΦ_ode r hr 2 2) (by simp [hΦ_init]) s hs
  intro s hs
  have hut : (Φ s).IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h10 s hs | exact h20 s hs | exact h21 s hs
  have h11_pos : 0 < Φ s 1 1 := by rw [h11 s hs]; exact Real.exp_pos _
  have h22_pos : 0 < Φ s 2 2 := by rw [h22 s hs]; exact Real.exp_pos _
  have hq_deg := natDegree_quadratic_eq_two (c₀ := Φ s 0 2) (c₁ := Φ s 1 2) h22_pos.ne'
  refine ⟨hut, h00 s hs, h11 s hs, h11_pos, h22 s hs, h22_pos, hq_deg, ?_⟩
  rw [Polynomial.leadingCoeff, hq_deg]; simpa using h22_pos

/-- **Technical Lemma (`lem:tech`, Appendix B.2)**: on `[t, T]`, the explicit state-transition
matrix `polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s` is upper triangular with diagonal entries
`1`, `\exp(\int_t^s m_1(\tau)\,d\tau) > 0`, and
`\exp(\int_t^s (2 m_1(\tau) + a_2(\tau))\,d\tau) > 0`, giving exact degree `2` and strictly
positive leading coefficient. -/
theorem polyTransitionMatrix_sol {t T : ℝ} (htT : t ≤ T) {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ}
    (hm₀ : ContinuousOn m₀ (Icc t T)) (hm₁ : ContinuousOn m₁ (Icc t T))
    (ha₀ : ContinuousOn a₀ (Icc t T)) (ha₁ : ContinuousOn a₁ (Icc t T))
    (ha₂ : ContinuousOn a₂ (Icc t T)) :
    ∀ s ∈ Icc t T,
      let Φ := polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s
      Φ.IsUpperTriangular ∧ Φ 0 0 = 1 ∧
      Φ 1 1 = Real.exp (∫ τ in t..s, m₁ τ) ∧ 0 < Φ 1 1 ∧
      Φ 2 2 = Real.exp (∫ τ in t..s, (2 * m₁ τ + a₂ τ)) ∧ 0 < Φ 2 2 ∧
      (Polynomial.C (Φ 0 2) + Polynomial.C (Φ 1 2) * Polynomial.X +
        Polynomial.C (Φ 2 2) * Polynomial.X ^ 2).natDegree = 2 ∧
      0 < (Polynomial.C (Φ 0 2) + Polynomial.C (Φ 1 2) * Polynomial.X +
        Polynomial.C (Φ 2 2) * Polynomial.X ^ 2).leadingCoeff :=
  polyMomentMatrixODE_sol_aux htT hm₁ ha₂ (polyTransitionMatrix_init m₀ m₁ a₀ a₁ a₂ t)
    (polyTransitionMatrix_continuousOn htT hm₀ hm₁ ha₀ ha₁ ha₂)
    (polyTransitionMatrix_hasDerivAt htT hm₀ hm₁ ha₀ ha₁ ha₂)

/-- **Uniqueness of the `3 × 3` state-transition ODE**: any continuous solution `\Phi` of
`\partial_s \Phi(s) = \Phi(s) M(s)` on `(t, T)` with `\Phi(t) = I` equals
`polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s` everywhere on `[t, T]`. -/
theorem polyMomentMatrixODE_eq_polyTransitionMatrix {t T : ℝ} (htT : t ≤ T)
    {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} (hm₀ : ContinuousOn m₀ (Icc t T))
    (hm₁ : ContinuousOn m₁ (Icc t T)) (ha₀ : ContinuousOn a₀ (Icc t T))
    (ha₁ : ContinuousOn a₁ (Icc t T)) (ha₂ : ContinuousOn a₂ (Icc t T))
    {Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hΦ_init : Φ t = 1)
    (hΦ_cont : ∀ i j : Fin 3, ContinuousOn (fun s ↦ Φ s i j) (Icc t T))
    (hΦ_ode : ∀ s ∈ Ioo t T, ∀ i j : Fin 3,
      HasDerivAt (fun r ↦ Φ r i j)
        ((Φ s * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ s) i j) s) :
    ∀ s ∈ Icc t T, Φ s = polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s := by
  let Ψ := polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t
  have hΨ_init := polyTransitionMatrix_init m₀ m₁ a₀ a₁ a₂ t
  have hΨ_cont := polyTransitionMatrix_continuousOn htT hm₀ hm₁ ha₀ ha₁ ha₂
  have hΨ_ode := polyTransitionMatrix_hasDerivAt htT hm₀ hm₁ ha₀ ha₁ ha₂
  let Δ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Φ s - Ψ s
  have hΔ_init : ∀ i j : Fin 3, Δ t i j = 0 := fun i j ↦ by
    dsimp only [Δ, Ψ]; rw [hΦ_init, hΨ_init, sub_self, Matrix.zero_apply]
  have hΔ0 : ∀ i : Fin 3, ∀ s ∈ Icc t T, Δ s i 0 = 0 := fun i s hs ↦
    linear_ode_eq_zero_of_hasDerivAt htT continuousOn_const
      ((hΦ_cont i 0).sub (hΨ_cont i 0)) (fun r hr ↦ by
        have hm1 : (Φ r * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ r) i 0 = 0 := by
          simp [Matrix.mul_apply]
        have hm2 : (Ψ r * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ r) i 0 = 0 := by
          simp [Matrix.mul_apply]
        convert (hΦ_ode r hr i 0).sub (hΨ_ode r hr i 0) using 1
        rw [hm1, hm2, sub_self, zero_mul]) (hΔ_init i 0) s hs
  have hΔ1 : ∀ i : Fin 3, ∀ s ∈ Icc t T, Δ s i 1 = 0 := fun i s hs ↦
    linear_ode_eq_zero_of_hasDerivAt htT hm₁ ((hΦ_cont i 1).sub (hΨ_cont i 1)) (fun r hr ↦ by
      have hm0 := hΔ0 i r ⟨hr.1.le, hr.2.le⟩
      simp only [Δ, Matrix.sub_apply] at hm0
      have hd := (hΦ_ode r hr i 1).sub (hΨ_ode r hr i 1)
      refine hd.congr_deriv ?_
      simp only [Matrix.mul_apply, Fin.sum_univ_three, polyGeneratorMatrix_apply, mul_zero,
        add_zero, Pi.sub_apply]
      have h0 : Φ r i 0 = Ψ r i 0 := sub_eq_zero.mp hm0
      dsimp only [Ψ] at h0
      rw [h0]; ring) (hΔ_init i 1) s hs
  have hΔ2 : ∀ i : Fin 3, ∀ s ∈ Icc t T, Δ s i 2 = 0 := fun i s hs ↦
    linear_ode_eq_zero_of_hasDerivAt htT ((continuousOn_const (c := (2 : ℝ)).mul hm₁).add ha₂)
      ((hΦ_cont i 2).sub (hΨ_cont i 2)) (fun r hr ↦ by
      have hm0 := hΔ0 i r ⟨hr.1.le, hr.2.le⟩
      have hm1 := hΔ1 i r ⟨hr.1.le, hr.2.le⟩
      simp only [Δ, Matrix.sub_apply] at hm0 hm1
      have hd := (hΦ_ode r hr i 2).sub (hΨ_ode r hr i 2)
      refine hd.congr_deriv ?_
      simp only [Matrix.mul_apply, Fin.sum_univ_three, polyGeneratorMatrix_apply, Pi.sub_apply,
        Pi.add_apply, Pi.mul_apply]
      have h0 : Φ r i 0 = Ψ r i 0 := sub_eq_zero.mp hm0
      have h1 : Φ r i 1 = Ψ r i 1 := sub_eq_zero.mp hm1
      dsimp only [Ψ] at h0 h1
      rw [h0, h1]; ring) (hΔ_init i 2) s hs
  intro s hs; ext i j
  fin_cases j
  · exact sub_eq_zero.mp (hΔ0 i s hs)
  · exact sub_eq_zero.mp (hΔ1 i s hs)
  · exact sub_eq_zero.mp (hΔ2 i s hs)

private theorem isItoProcess_condExp_moment_of_ode_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} {μ σ : ℝ → ℝ → ℝ}
    (hX : IsItoProcess ℱ W P X (fun s ω ↦ μ (s : ℝ) (X s ω)) (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hcoeff : IsPolynomialDiffusionCoeffs m₀ m₁ a₀ a₁ a₂ μ σ) {t T : ℝ≥0} (htT : t ≤ T)
    (hm₀ : ContinuousOn m₀ (Icc (t : ℝ) (T : ℝ))) (hm₁ : ContinuousOn m₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₀ : ContinuousOn a₀ (Icc (t : ℝ) (T : ℝ))) (ha₁ : ContinuousOn a₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₂ : ContinuousOn a₂ (Icc (t : ℝ) (T : ℝ)))
    (hB1 : BrownianIntegrable ℱ P (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hB2 : BrownianIntegrable ℱ P (fun s ω ↦ 2 * X s ω * σ (s : ℝ) (X s ω)))
    (hX_int : ∀ s ∈ Icc t T, Integrable (X s) P)
    (hX2_int : ∀ s ∈ Icc t T, Integrable (fun ω ↦ X s ω ^ 2) P)
    (hX_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    (hX2_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2 ^ 2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    {Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hΦ_init : Φ t = 1)
    (hΦ_cont : ∀ i j : Fin 3, ContinuousOn (fun s ↦ Φ s i j) (Icc (t : ℝ) (T : ℝ)))
    (hΦ_ode : ∀ s ∈ Ioo (t : ℝ) (T : ℝ), ∀ i j : Fin 3,
      HasDerivAt (fun r ↦ Φ r i j) ((Φ s * polyGeneratorMatrix m₀ m₁ a₀ a₁ a₂ s) i j) s)
    {s : ℝ≥0} (hts : t ≤ s) (hsT : s ≤ T) :
    (P[X s | ℱ t] =ᵐ[P] fun ω ↦ Φ s 0 1 + Φ s 1 1 * X t ω) ∧
    (P[fun ω ↦ X s ω ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ Φ s 0 2 + Φ s 1 2 * X t ω + Φ s 2 2 * X t ω ^ 2) := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hΦ_sol := polyMomentMatrixODE_sol_aux (NNReal.coe_le_coe.mpr htT) hm₁ ha₂
    hΦ_init hΦ_cont hΦ_ode
  have hset : ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      (∫ ω in A, X s ω ∂P = Φ s 0 1 * P.real A + Φ s 1 1 * ∫ ω in A, X t ω ∂P) ∧
      (∫ ω in A, X s ω ^ 2 ∂P = Φ s 0 2 * P.real A + Φ s 1 2 * ∫ ω in A, X t ω ∂P +
        Φ s 2 2 * ∫ ω in A, X t ω ^ 2 ∂P) := fun A hA ↦ by
    obtain ⟨hu1_c, hu2_c, hu_d⟩ := isItoProcess_moment_setIntegral_hasDerivAt hX hcoeff htT
      hm₀ hm₁ ha₀ ha₁ ha₂ hB1 hB2 hX_int hX2_int hX_prod hX2_prod hA
    let u₁ : ℝ → ℝ := fun r ↦ ∫ ω in A, X r.toNNReal ω ∂P
    let u₂ : ℝ → ℝ := fun r ↦ ∫ ω in A, X r.toNNReal ω ^ 2 ∂P
    let w₁ : ℝ → ℝ := fun r ↦ u₁ r - (Φ r 0 1 * P.real A + Φ r 1 1 * u₁ t)
    let w₂ : ℝ → ℝ := fun r ↦ u₂ r - (Φ r 0 2 * P.real A + Φ r 1 2 * u₁ t + Φ r 2 2 * u₂ t)
    have h10z : ∀ r ∈ Ioo (t : ℝ) (T : ℝ), Φ r 1 0 = 0 :=
      fun r hr ↦ (hΦ_sol r ⟨hr.1.le, hr.2.le⟩).1 (by decide : (0 : Fin 3) < 1)
    have h20z : ∀ r ∈ Ioo (t : ℝ) (T : ℝ), Φ r 2 0 = 0 :=
      fun r hr ↦ (hΦ_sol r ⟨hr.1.le, hr.2.le⟩).1 (by decide : (0 : Fin 3) < 2)
    have h21z : ∀ r ∈ Ioo (t : ℝ) (T : ℝ), Φ r 2 1 = 0 :=
      fun r hr ↦ (hΦ_sol r ⟨hr.1.le, hr.2.le⟩).1 (by decide : (1 : Fin 3) < 2)
    have h00 : ∀ r ∈ Ioo (t : ℝ) (T : ℝ), Φ r 0 0 = 1 :=
      fun r hr ↦ (hΦ_sol r ⟨hr.1.le, hr.2.le⟩).2.1
    have hw1_z : ∀ r ∈ Icc (t : ℝ) (T : ℝ), w₁ r = 0 :=
      linear_ode_eq_zero_of_hasDerivAt (NNReal.coe_le_coe.mpr htT) hm₁
        (hu1_c.sub (((hΦ_cont 0 1).mul continuousOn_const).add
          ((hΦ_cont 1 1).mul continuousOn_const)))
        (fun r hr ↦ by
          have d0 := hΦ_ode r hr 0 1; have d1 := hΦ_ode r hr 1 1
          simp only [Matrix.mul_apply, Fin.sum_univ_three, polyGeneratorMatrix_apply,
            h00 r hr, h10z r hr, mul_zero, add_zero, one_mul, zero_mul] at d0 d1
          convert (hu_d r hr).1.sub ((d0.mul_const _).add (d1.mul_const _)) using 1
          dsimp [w₁]; ring) (by simp [w₁, hΦ_init])
    have hw2_z : ∀ r ∈ Icc (t : ℝ) (T : ℝ), w₂ r = 0 :=
      linear_ode_eq_zero_of_hasDerivAt (NNReal.coe_le_coe.mpr htT) (c := fun r ↦ 2 * m₁ r + a₂ r)
        ((continuousOn_const (c := (2 : ℝ)).mul hm₁).add ha₂)
        (hu2_c.sub ((((hΦ_cont 0 2).mul continuousOn_const).add
          ((hΦ_cont 1 2).mul continuousOn_const)).add ((hΦ_cont 2 2).mul continuousOn_const)))
        (fun r hr ↦ by
          have d0 := hΦ_ode r hr 0 2; have d1 := hΦ_ode r hr 1 2; have d2 := hΦ_ode r hr 2 2
          simp only [Matrix.mul_apply, Fin.sum_univ_three, polyGeneratorMatrix_apply,
            h00 r hr, h10z r hr, h20z r hr, h21z r hr, one_mul, zero_mul, add_zero,
            zero_add] at d0 d1 d2
          have hu1r : u₁ r = Φ r 0 1 * P.real A + Φ r 1 1 * u₁ t :=
            sub_eq_zero.mp (hw1_z r ⟨hr.1.le, hr.2.le⟩)
          convert (hu_d r hr).2.sub (((d0.mul_const _).add (d1.mul_const _)).add
            (d2.mul_const _)) using 1
          dsimp only [w₂, u₁, u₂] at hu1r ⊢; rw [hu1r]; ring) (by simp [w₂, hΦ_init])
    have hs_mem : (s : ℝ) ∈ Icc (t : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_le_coe.mpr hts, NNReal.coe_le_coe.mpr hsT⟩
    dsimp only [w₁, w₂, u₁, u₂] at hw1_z hw2_z
    exact ⟨by simpa only [Real.toNNReal_coe] using sub_eq_zero.mp (hw1_z s hs_mem),
      by simpa only [Real.toNNReal_coe] using sub_eq_zero.mp (hw2_z s hs_mem)⟩
  have hXt_sm : StronglyMeasurable[ℱ t] (X t) := hX.isStronglyPredictable_X.stronglyAdapted t
  have hXt_int := hX_int t ⟨le_rfl, htT⟩
  have hXt2_int := hX2_int t ⟨le_rfl, htT⟩
  refine ⟨(ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) (hX_int s ⟨hts, hsT⟩)
    (fun _ _ _ ↦ ((integrable_const _).add (hXt_int.const_mul _)).integrableOn) (fun A hA _ ↦ by
      dsimp only [Pi.add_apply]
      rw [(hset A hA).1, integral_add (integrable_const _).integrableOn
        (hXt_int.integrableOn.const_mul _), setIntegral_const, smul_eq_mul, integral_const_mul]
      ring) (stronglyMeasurable_const.add (hXt_sm.const_mul _)).aestronglyMeasurable).symm,
    (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) (hX2_int s ⟨hts, hsT⟩)
    (fun _ _ _ ↦ (((integrable_const _).add (hXt_int.const_mul _)).add
      (hXt2_int.const_mul _)).integrableOn) (fun A hA _ ↦ by
      dsimp only [Pi.add_apply]
      rw [(hset A hA).2, integral_add (f := fun ω ↦ Φ s 0 2 + Φ s 1 2 * X t ω)
          (g := fun ω ↦ Φ s 2 2 * X t ω ^ 2)
          ((integrable_const _).integrableOn.add (hXt_int.integrableOn.const_mul _))
          (hXt2_int.integrableOn.const_mul _),
        integral_add (f := fun _ ↦ Φ s 0 2) (g := fun ω ↦ Φ s 1 2 * X t ω)
          (integrable_const _).integrableOn (hXt_int.integrableOn.const_mul _),
        setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul]; ring)
    ((stronglyMeasurable_const.add (hXt_sm.const_mul _)).add
      ((hXt_sm.pow 2).const_mul _)).aestronglyMeasurable).symm⟩

/-- Conditional first and second moments of a polynomial diffusion `IsItoProcess` expressed
directly in terms of `polyTransitionMatrix`. -/
theorem isItoProcess_condExp_moment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} {μ σ : ℝ → ℝ → ℝ}
    (hX : IsItoProcess ℱ W P X (fun s ω ↦ μ (s : ℝ) (X s ω)) (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hcoeff : IsPolynomialDiffusionCoeffs m₀ m₁ a₀ a₁ a₂ μ σ) {t T : ℝ≥0} (htT : t ≤ T)
    (hm₀ : ContinuousOn m₀ (Icc (t : ℝ) (T : ℝ))) (hm₁ : ContinuousOn m₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₀ : ContinuousOn a₀ (Icc (t : ℝ) (T : ℝ))) (ha₁ : ContinuousOn a₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₂ : ContinuousOn a₂ (Icc (t : ℝ) (T : ℝ)))
    (hB1 : BrownianIntegrable ℱ P (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hB2 : BrownianIntegrable ℱ P (fun s ω ↦ 2 * X s ω * σ (s : ℝ) (X s ω)))
    (hX_int : ∀ s ∈ Icc t T, Integrable (X s) P)
    (hX2_int : ∀ s ∈ Icc t T, Integrable (fun ω ↦ X s ω ^ 2) P)
    (hX_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    (hX2_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2 ^ 2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    {s : ℝ≥0} (hts : t ≤ s) (hsT : s ≤ T) :
    let Φ := polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s
    (P[X s | ℱ t] =ᵐ[P] fun ω ↦ Φ 0 1 + Φ 1 1 * X t ω) ∧
    (P[fun ω ↦ X s ω ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ Φ 0 2 + Φ 1 2 * X t ω + Φ 2 2 * X t ω ^ 2) :=
  isItoProcess_condExp_moment_of_ode_aux hX hcoeff htT hm₀ hm₁ ha₀ ha₁ ha₂ hB1 hB2 hX_int
    hX2_int hX_prod hX2_prod (polyTransitionMatrix_init m₀ m₁ a₀ a₁ a₂ t)
    (polyTransitionMatrix_continuousOn (NNReal.coe_le_coe.mpr htT) hm₀ hm₁ ha₀ ha₁ ha₂)
    (polyTransitionMatrix_hasDerivAt (NNReal.coe_le_coe.mpr htT) hm₀ hm₁ ha₀ ha₁ ha₂) hts hsT

/-- Conditional second-moment polynomial (`lem:tech`, Appendix B.2) for a polynomial Itô diffusion
has exact degree `2` and strictly positive leading coefficient
`\exp(\int_t^s (2 m_1(\tau) + a_2(\tau))\,d\tau)`. -/
theorem lem_tech {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} {μ σ : ℝ → ℝ → ℝ}
    (hX : IsItoProcess ℱ W P X (fun s ω ↦ μ (s : ℝ) (X s ω)) (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hcoeff : IsPolynomialDiffusionCoeffs m₀ m₁ a₀ a₁ a₂ μ σ) {t T : ℝ≥0} (htT : t ≤ T)
    (hm₀ : ContinuousOn m₀ (Icc (t : ℝ) (T : ℝ))) (hm₁ : ContinuousOn m₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₀ : ContinuousOn a₀ (Icc (t : ℝ) (T : ℝ))) (ha₁ : ContinuousOn a₁ (Icc (t : ℝ) (T : ℝ)))
    (ha₂ : ContinuousOn a₂ (Icc (t : ℝ) (T : ℝ)))
    (hB1 : BrownianIntegrable ℱ P (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hB2 : BrownianIntegrable ℱ P (fun s ω ↦ 2 * X s ω * σ (s : ℝ) (X s ω)))
    (hX_int : ∀ s ∈ Icc t T, Integrable (X s) P)
    (hX2_int : ∀ s ∈ Icc t T, Integrable (fun ω ↦ X s ω ^ 2) P)
    (hX_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    (hX2_prod : Integrable (fun p : ℝ × Ω ↦ X p.1.toNNReal p.2 ^ 2)
      ((volume.restrict (Ioc (t : ℝ) (T : ℝ))).prod P))
    {s : ℝ≥0} (hts : t ≤ s) (hsT : s ≤ T) :
    let Φ := polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s
    let q : Polynomial ℝ := Polynomial.C (Φ 0 2) + Polynomial.C (Φ 1 2) * Polynomial.X +
      Polynomial.C (Φ 2 2) * Polynomial.X ^ 2
    q.natDegree = 2 ∧ 0 < q.leadingCoeff ∧
      P[fun ω ↦ X s ω ^ 2 | ℱ t] =ᵐ[P] fun ω ↦ q.eval (X t ω) := by
  intro Φ q
  have hsol := polyTransitionMatrix_sol (NNReal.coe_le_coe.mpr htT) hm₀ hm₁ ha₀ ha₁ ha₂
    (s : ℝ) ⟨NNReal.coe_le_coe.mpr hts, NNReal.coe_le_coe.mpr hsT⟩
  have hce := (isItoProcess_condExp_moment hX hcoeff htT hm₀ hm₁ ha₀ ha₁ ha₂ hB1 hB2
    hX_int hX2_int hX_prod hX2_prod hts hsT).2
  refine ⟨hsol.2.2.2.2.2.2.1, hsol.2.2.2.2.2.2.2, ?_⟩
  filter_upwards [hce] with ω hω
  rw [hω]
  dsimp only [q, Φ]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]

/-- Monomial conditional moment coefficients `b(t, s; l, k)` (`k ≤ 2`) associated with
`polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s`. -/
def polyDiffusionMomentCoeff (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t s : ℝ) (l k : ℕ) : ℝ :=
  let Φ := polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s
  match l, k with
  | 0, 0 => 1
  | 0, 1 => Φ 0 1
  | 1, 1 => Φ 1 1
  | 0, 2 => Φ 0 2
  | 1, 2 => Φ 1 2
  | 2, 2 => Φ 2 2
  | _, _ => 0

/-- Function-level unfolding of `polyDiffusionMomentCoeff`. -/
lemma polyDiffusionMomentCoeff_def (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t s : ℝ) :
    polyDiffusionMomentCoeff m₀ m₁ a₀ a₁ a₂ t s = fun l k : ℕ ↦
      let Φ := polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s
      match l, k with
      | 0, 0 => 1
      | 0, 1 => Φ 0 1
      | 1, 1 => Φ 1 1
      | 0, 2 => Φ 0 2
      | 1, 2 => Φ 1 2
      | 2, 2 => Φ 2 2
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `polyDiffusionMomentCoeff`. -/
@[simp, grind =]
lemma polyDiffusionMomentCoeff_apply (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (t s : ℝ) (l k : ℕ) :
    polyDiffusionMomentCoeff m₀ m₁ a₀ a₁ a₂ t s l k =
      let Φ := polyTransitionMatrix m₀ m₁ a₀ a₁ a₂ t s
      match l, k with
      | 0, 0 => 1
      | 0, 1 => Φ 0 1
      | 1, 1 => Φ 1 1
      | 0, 2 => Φ 0 2
      | 1, 2 => Φ 1 2
      | 2, 2 => Φ 2 2
      | _, _ => 0 := by rfl

/-- Continuity and strict diagonal positivity of `polyDiffusionMomentCoeff` on `[t, T]`. -/
theorem polyDiffusionMomentCoeff_props {t T : ℝ} (htT : t ≤ T) {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ}
    (hm₀ : ContinuousOn m₀ (Icc t T)) (hm₁ : ContinuousOn m₁ (Icc t T))
    (ha₀ : ContinuousOn a₀ (Icc t T)) (ha₁ : ContinuousOn a₁ (Icc t T))
    (ha₂ : ContinuousOn a₂ (Icc t T)) :
    (∀ l k : ℕ, l ≤ k → k ≤ 2 →
      ContinuousOn (fun u ↦ polyDiffusionMomentCoeff m₀ m₁ a₀ a₁ a₂ t u l k) (Icc t T)) ∧
    (∀ u ∈ Icc t T, polyDiffusionMomentCoeff m₀ m₁ a₀ a₁ a₂ t u 0 0 = 1) ∧
    (∀ u ∈ Icc t T, 0 < polyDiffusionMomentCoeff m₀ m₁ a₀ a₁ a₂ t u 1 1) ∧
    (∀ u ∈ Icc t T, 0 < polyDiffusionMomentCoeff m₀ m₁ a₀ a₁ a₂ t u 2 2) := by
  have hc := polyTransitionMatrix_continuousOn htT hm₀ hm₁ ha₀ ha₁ ha₂
  have hs := polyTransitionMatrix_sol htT hm₀ hm₁ ha₀ ha₁ ha₂
  refine ⟨fun l k _ _ ↦ ?_, fun _ _ ↦ rfl, fun u hu ↦ (hs u hu).2.2.2.1,
    fun u hu ↦ (hs u hu).2.2.2.2.2.1⟩
  interval_cases k <;> interval_cases l <;> simp only [polyDiffusionMomentCoeff_apply]
  · exact continuousOn_const
  · exact hc 0 1
  · exact hc 1 1
  · exact hc 0 2
  · exact hc 1 2
  · exact hc 2 2

/-- **Polynomial semigroup criterion from degree-`≤ 2` moment transitions**: any Markov
two-parameter kernel whose first and second moments are polynomials of degree `≤ 1` and `≤ 2` is
a polynomial semigroup of degree `2` (`IsPolynomialSemigroup Q t₀ 2`). -/
theorem isPolynomialSemigroup_two_of_polyMoments {Q : ℝ → ℝ → Kernel ℝ ℝ} {t₀ : ℝ}
    (hQ : ∀ t s : ℝ, t₀ ≤ t → t ≤ s → IsMarkovKernel (Q t s))
    (b : ℝ → ℝ → ℕ → ℕ → ℝ)
    (hQ_int : ∀ t s : ℝ, t₀ ≤ t → t ≤ s → ∀ k ≤ 2, ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ y ^ k) (Q t s x))
    (hQ_mom : ∀ t s : ℝ, t₀ ≤ t → t ≤ s → ∀ k ∈ ({1, 2} : Finset ℕ), ∀ x : ℝ,
      twoParamSemigroupOp Q t s (fun y ↦ y ^ k) x = ∑ l ∈ Finset.range (k + 1), b t s l k * x ^ l) :
    IsPolynomialSemigroup Q t₀ 2 := by
  rw [isPolynomialSemigroup_iff]
  intro t s ht hts k hk p hp
  have _ : IsMarkovKernel (Q t s) := hQ t s ht hts
  have hmom1 : ∀ x : ℝ, ∫ y, y ∂Q t s x = b t s 0 1 + b t s 1 1 * x := fun x ↦ by
    simpa [twoParamSemigroupOp_apply, Finset.sum_range_succ] using hQ_mom t s ht hts 1 (by simp) x
  have hmom2 : ∀ x : ℝ, ∫ y, y ^ 2 ∂Q t s x =
      b t s 0 2 + b t s 1 2 * x + b t s 2 2 * x ^ 2 := fun x ↦ by
    simpa [twoParamSemigroupOp_apply, Finset.sum_range_succ, add_assoc] using
      hQ_mom t s ht hts 2 (by simp) x
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
  · refine ⟨Polynomial.C (p.coeff 0), (Polynomial.natDegree_C _).le, fun x ↦ ?_⟩
    have hpe : ∀ y : ℝ, p.eval y = p.coeff 0 := fun y ↦ by
      simpa using Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) y
    simp [twoParamSemigroupOp_apply, hpe]
  · refine ⟨Polynomial.C (p.coeff 0 + p.coeff 1 * b t s 0 1) +
        Polynomial.C (p.coeff 1 * b t s 1 1) * Polynomial.X, ?_, fun x ↦ ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C _).le.trans zero_le_one) ?_)
      exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    · have hpe : ∀ y : ℝ, p.eval y = p.coeff 0 + p.coeff 1 * y := fun y ↦ by
        simpa [Finset.sum_range_succ] using Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) y
      rw [twoParamSemigroupOp_apply]; simp_rw [hpe]
      have hi1 : Integrable (fun y : ℝ ↦ p.coeff 1 * y) (Q t s x) := by
        simpa only [pow_one] using (hQ_int t s ht hts 1 (by omega) x).const_mul (p.coeff 1)
      rw [integral_add (f := fun _ ↦ p.coeff 0) (g := fun y ↦ p.coeff 1 * y)
          (integrable_const _) hi1,
        integral_const, probReal_univ, one_smul, integral_const_mul, hmom1 x]
      simp; ring
  · refine ⟨Polynomial.C (p.coeff 0 + p.coeff 1 * b t s 0 1 + p.coeff 2 * b t s 0 2) +
        Polynomial.C (p.coeff 1 * b t s 1 1 + p.coeff 2 * b t s 1 2) * Polynomial.X +
        Polynomial.C (p.coeff 2 * b t s 2 2) * Polynomial.X ^ 2, ?_, fun x ↦ ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans
          (by omega)) (Polynomial.natDegree_mul_le.trans
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega))))
        (Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le _)))
    · have hpe : ∀ y : ℝ, p.eval y = p.coeff 0 + p.coeff 1 * y + p.coeff 2 * y ^ 2 := fun y ↦ by
        simpa [Finset.sum_range_succ, add_assoc] using
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) y
      rw [twoParamSemigroupOp_apply]; simp_rw [hpe]
      have hi1 : Integrable (fun y : ℝ ↦ p.coeff 1 * y) (Q t s x) := by
        simpa only [pow_one] using (hQ_int t s ht hts 1 (by omega) x).const_mul (p.coeff 1)
      have hi2 := (hQ_int t s ht hts 2 le_rfl x).const_mul (p.coeff 2)
      rw [integral_add (f := fun y ↦ p.coeff 0 + p.coeff 1 * y) (g := fun y ↦ p.coeff 2 * y ^ 2)
          ((integrable_const _).add hi1) hi2,
        integral_add (f := fun _ ↦ p.coeff 0) (g := fun y ↦ p.coeff 1 * y)
          (integrable_const _) hi1,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        hmom1 x, hmom2 x]
      simp; ring

end PolynomialMomentsAndLemTech


/-- Conditional expectation interchange with interval integration for polynomials whose
monomial conditional moments evolve via coefficients `b u l k`. -/
theorem condExp_intervalIntegral_poly {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {TF Θ : ℝ} (hΘ : 0 < Θ) (TFnn : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (M : ℕ)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ M) (b : ℝ → ℕ → ℕ → ℝ)
    (hb_cont : ∀ l k : ℕ, l ≤ k → k ≤ M → ContinuousOn (fun u ↦ b u l k) (Icc TF (TF + Θ)))
    (hX_sm : StronglyMeasurable[ℱ TFnn] (X TFnn))
    (hX_int : ∀ l ≤ M, Integrable (fun ω ↦ X TFnn ω ^ l) P)
    (hX_prod : ∀ k ≤ M, Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ k)
      ((volume.restrict (Ioc TF (TF + Θ))).prod P))
    (hce : ∀ u ∈ Ioc TF (TF + Θ), ∀ k ≤ M, P[fun ω ↦ X u.toNNReal ω ^ k | ℱ TFnn] =ᵐ[P]
      fun ω ↦ ∑ l ∈ Finset.range (k + 1), b u l k * X TFnn ω ^ l) :
    P[fun ω' ↦ ∫ u in TF..(TF + Θ), p.eval (X u.toNNReal ω') | ℱ TFnn] =ᵐ[P]
      fun ω ↦ ∑ l ∈ Finset.range (M + 1), (∑ k ∈ Finset.range (M + 1),
        if l ≤ k then (∫ u in TF..(TF + Θ), b u l k) * p.coeff k else 0) * X TFnn ω ^ l := by
  let μt : Measure ℝ := volume.restrict (Ioc TF (TF + Θ))
  have _ : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hle : TF ≤ TF + Θ := le_add_of_nonneg_right hΘ.le
  have hp_eval : ∀ x : ℝ, p.eval x = ∑ k ∈ Finset.range (M + 1), p.coeff k * x ^ k := fun x ↦
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) x
  have hF_int : Integrable (fun q : ℝ × Ω ↦ p.eval (X q.1.toNNReal q.2)) (μt.prod P) := by
    rw [show (fun q : ℝ × Ω ↦ p.eval (X q.1.toNNReal q.2)) =
      fun q ↦ ∑ k ∈ Finset.range (M + 1), p.coeff k * X q.1.toNNReal q.2 ^ k from
      funext fun _ ↦ hp_eval _]
    exact integrable_finsetSum _ fun k hk ↦
      (hX_prod k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _
  have hLHS_int : Integrable (fun ω' ↦ ∫ u in TF..(TF + Θ), p.eval (X u.toNNReal ω')) P := by
    simpa only [intervalIntegral.integral_of_le hle] using hF_int.integral_prod_right
  let c : ℕ → ℝ := fun l ↦
    ∑ k ∈ Finset.range (M + 1), if l ≤ k then (∫ u in TF..(TF + Θ), b u l k) * p.coeff k else 0
  let g : Ω → ℝ := fun ω ↦ ∑ l ∈ Finset.range (M + 1), c l * X TFnn ω ^ l
  have hg_sm : StronglyMeasurable[ℱ TFnn] g := by
    rw [show g = ∑ l ∈ Finset.range (M + 1), fun ω ↦ c l * X TFnn ω ^ l from
      funext fun _ ↦ by simp only [g, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun l _ ↦ (hX_sm.pow l).const_mul (c l)
  have hg_int : Integrable g P := integrable_finsetSum _ fun l hl ↦
    (hX_int l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).const_mul (c l)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le TFnn) hLHS_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  have hLHS : ∫ ω in A, (∫ u in TF..(TF + Θ), p.eval (X u.toNNReal ω)) ∂P =
      ∫ u in Ioc TF (TF + Θ), ∫ ω in A, p.eval (X u.toNNReal ω) ∂P := by
    simp_rw [intervalIntegral.integral_of_le hle]
    exact (MeasureTheory.integral_integral_swap (hF_int.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self))).symm
  have hslice : ∀ᵐ u ∂μt, ∫ ω in A, p.eval (X u.toNNReal ω) ∂P =
      ∑ k ∈ Finset.range (M + 1), p.coeff k *
        (∑ l ∈ Finset.range (k + 1), b u l k * ∫ ω in A, X TFnn ω ^ l ∂P) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_all_iff.mpr fun k : {k : ℕ // k ≤ M} ↦ (hX_prod k.1 k.2).prod_right_ae]
      with u hu hu_all
    have hu_int : ∀ k ∈ Finset.range (M + 1), Integrable (fun ω ↦ X u.toNNReal ω ^ k) P :=
      fun k hk ↦ hu_all ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
    rw [show (fun ω ↦ p.eval (X u.toNNReal ω)) =
        fun ω ↦ ∑ k ∈ Finset.range (M + 1), p.coeff k * X u.toNNReal ω ^ k from
        funext fun _ ↦ hp_eval _,
      integral_finsetSum _ fun k hk ↦ ((hu_int k hk).const_mul _).integrableOn]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [integral_const_mul, ← setIntegral_condExp (ℱ.le TFnn) (hu_int k hk) hA,
      setIntegral_congr_ae (ℱ.le TFnn _ hA) ((hce u hu k hkM).mono fun _ h _ ↦ h),
      integral_finsetSum _ fun l hl ↦
        ((hX_int l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hkM)).const_mul
          _).integrableOn]
    exact congrArg (p.coeff k * ·) (Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _)
  have hint_lk : ∀ l k : ℕ, l ≤ k → k ≤ M →
      IntegrableOn (fun u ↦ b u l k * ∫ ω in A, X TFnn ω ^ l ∂P) (Ioc TF (TF + Θ)) volume :=
    fun l k hlk hkM ↦ ((hb_cont l k hlk hkM).intervalIntegrable_of_Icc hle).mul_const _ |>.1
  have hRHS_eq : ∫ ω in A, (∫ u in TF..(TF + Θ), p.eval (X u.toNNReal ω)) ∂P =
      ∑ k ∈ Finset.range (M + 1), ∫ u in Ioc TF (TF + Θ),
        p.coeff k * ∑ l ∈ Finset.range (k + 1), b u l k * ∫ ω in A, X TFnn ω ^ l ∂P := by
    rw [hLHS, integral_congr_ae hslice]
    exact integral_finsetSum (Finset.range (M + 1)) fun k hk ↦
      (integrable_finsetSum _ fun l hl ↦ hint_lk l k
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _
  have hswap : ∑ k ∈ Finset.range (M + 1), ∫ u in Ioc TF (TF + Θ),
      p.coeff k * ∑ l ∈ Finset.range (k + 1), b u l k * ∫ ω in A, X TFnn ω ^ l ∂P =
      ∑ l ∈ Finset.range (M + 1), c l * ∫ ω in A, X TFnn ω ^ l ∂P := by
    have hterm : ∀ k ∈ Finset.range (M + 1),
        (∫ u in Ioc TF (TF + Θ),
          p.coeff k * ∑ l ∈ Finset.range (k + 1), b u l k * ∫ ω in A, X TFnn ω ^ l ∂P) =
        ∑ l ∈ Finset.range (M + 1), if l ≤ k then
          (∫ u in TF..(TF + Θ), b u l k) * p.coeff k * ∫ ω in A, X TFnn ω ^ l ∂P else 0 :=
      fun k hk ↦ by
        have hkM := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [integral_const_mul, integral_finsetSum _ fun l hl ↦
            hint_lk l k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hkM,
          Finset.mul_sum, ← Finset.sum_filter (p := fun l ↦ l ≤ k),
          show Finset.filter (fun l ↦ l ≤ k) (Finset.range (M + 1)) = Finset.range (k + 1) by
            ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_mul_const, intervalIntegral.integral_of_le hle]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hRHS_eq, hswap, show ∫ ω in A, g ω ∂P = ∑ l ∈ Finset.range (M + 1),
      ∫ ω in A, c l * X TFnn ω ^ l ∂P from integral_finsetSum _ fun l hl ↦
    ((hX_int l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).const_mul _).integrableOn]
  exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul (c l) _


end Papers.arxiv_2608_01479

end
