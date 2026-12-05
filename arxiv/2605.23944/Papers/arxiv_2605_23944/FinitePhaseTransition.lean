module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23944.Concentration
public import Papers.arxiv_2605_23944.Decomposition
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Finite-Dimensional Phase Transitions and Weighted Preferences Extension

This module formalizes attainment of the finite-dimensional optimal interaction policy,
Proposition 6 (`prop:finite_phase_transition`, Section 3.3.1), and Appendix C
(`sec:weighted_prefer`, weighted preferences across orthogonal feature groups) of Dong,
Jhunjhunwala, and Kanoria, *Right-Sizing Communication and Recommendation Set Size in
AI-Assisted Search* (`arXiv:2605.23944v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23944.optFinitePayoff`,
  `Papers.arxiv_2605_23944.IsOptimalFinitePolicy`,
  `Papers.arxiv_2605_23944.exists_isOptimalFinitePolicy`,
  `Papers.arxiv_2605_23944.optFinitePayoff_pureSearch`,
  `Papers.arxiv_2605_23944.optFinitePayoff_pureComm`: finite-dimensional optimum, attainment,
  and pure-policy benchmarks.
* `Papers.arxiv_2605_23944.finite_pure_comm_regime`,
  `Papers.arxiv_2605_23944.finite_pure_search_regime`,
  `Papers.arxiv_2605_23944.proposition_finite_phase_transition`: Proposition 6 finite-dimensional
  phase transitions to pure communication and pure search regimes.
* `Papers.arxiv_2605_23944.weightedCombine`,
  `Papers.arxiv_2605_23944.productUtility_weightedCombine`,
  `Papers.arxiv_2605_23944.weightedMenuMaxUtility`,
  `Papers.arxiv_2605_23944.weightedPayoff`,
  `Papers.arxiv_2605_23944.weightedPayoff_eq_decomp`: Appendix C weighted preferences extension.

## Source correspondence

Section 3.3 (`sec:results_finite_d`), Section 3.3.1 (`sec:finite_d_regimes`), Proposition 6
(`prop:finite_phase_transition`), and Appendix C (`sec:weighted_prefer`).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_23944

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Auxiliary measure, symmetry, and exponential-tilt lemmas -/

private abbrev zRatio' (d : ℕ) (κ : ℝ) : ℝ := vmfNormalizer d 0 / vmfNormalizer d κ

private lemma zRatio'_pos {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) : 0 < zRatio' d κ :=
  div_pos (vmfNormalizer_pos (by omega) 0) (vmfNormalizer_pos (by omega) κ)

private lemma integral_fidelityMeasure' {d : ℕ} {κ : ℝ} (g : ℝ → ℝ) :
    ∫ w, g w ∂fidelityMeasure d κ = ∫ w, g w * fidelityPDF d κ w := by
  rw [fidelityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_fidelityPDF d κ).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun w ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (fidelityPDF_nonneg d κ w), smul_eq_mul, mul_comm])

private lemma ae_mem_Ioo_fidelityMeasure' {d : ℕ} (κ : ℝ) :
    ∀ᵐ w ∂fidelityMeasure d κ, w ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff, fidelityMeasure_def, show {w : ℝ | w ∉ Ioo (-1 : ℝ) 1} = (Ioo (-1) 1)ᶜ from rfl,
    withDensity_apply _ measurableSet_Ioo.compl, setLIntegral_congr_fun measurableSet_Ioo.compl
      (fun w hw ↦ by rw [fidelityPDF_of_notMem_Ioo hw, ENNReal.ofReal_zero])]; simp

private lemma integrable_fidelity' {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable g (fidelityMeasure d κ) := by
  have := isProbabilityMeasure_fidelityMeasure hd hκ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Ioo_fidelityMeasure' κ] with w hw using hC w (Ioo_subset_Icc_self hw)

private lemma fidelityPDF_zero_neg {d : ℕ} (hd : 2 ≤ d) (w : ℝ) :
    fidelityPDF d 0 (-w) = fidelityPDF d 0 w := by
  by_cases hw : w ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨_, hm0⟩ := fidelityPDF_eq_normConst_mul hd (κ := 0) le_rfl
    rw [hm0 (-w) ⟨by linarith [hw.2], by linarith [hw.1]⟩, hm0 w hw]; ring_nf
  · rw [fidelityPDF_of_notMem_Ioo hw,
      fidelityPDF_of_notMem_Ioo (fun h ↦ hw ⟨by linarith [h.2], by linarith [h.1]⟩)]

private lemma measurePreserving_neg_fidelityMeasure_zero {d : ℕ} (hd : 2 ≤ d) :
    MeasurePreserving (fun w : ℝ ↦ -w) (fidelityMeasure d 0) (fidelityMeasure d 0) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, fidelityMeasure_def,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun w ↦ ENNReal.ofReal (fidelityPDF d 0 w)) s
  simpa only [Homeomorph.coe_neg, Function.comp_def, fidelityPDF_zero_neg hd] using h1

private lemma integral_neg_fidelityMeasure_zero {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ) :
    ∫ w, g (-w) ∂fidelityMeasure d 0 = ∫ w, g w ∂fidelityMeasure d 0 :=
  (measurePreserving_neg_fidelityMeasure_zero hd).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding g

private lemma integral_id_fidelityMeasure_zero {d : ℕ} (hd : 2 ≤ d) :
    ∫ w, w ∂fidelityMeasure d 0 = 0 := by
  have h := integral_neg_fidelityMeasure_zero hd (fun w ↦ w)
  rw [integral_neg] at h; linarith

private lemma fidelityPDF_eq_exp_div_mul_zero' {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) (w : ℝ) :
    fidelityPDF d κ w = exp (κ * w) / zRatio' d κ * fidelityPDF d 0 w := by
  by_cases hw : w ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨hC0, hm0⟩ := fidelityPDF_eq_normConst_mul hd (κ := 0) le_rfl
    obtain ⟨hCκ, hmκ⟩ := fidelityPDF_eq_normConst_mul hd hκ
    rw [zRatio', vmfNormalizer_zero_div_eq_fidelityNormConst_div hd κ, hmκ w hw, hm0 w hw]
    simp only [zero_mul, exp_zero, mul_one]; field_simp [hC0.ne', hCκ.ne']
  · simp [fidelityPDF_of_notMem_Ioo hw]

private lemma fidelityMeasure_eq_withDensity_zero {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    fidelityMeasure d κ = (fidelityMeasure d 0).withDensity
      (fun w ↦ ENNReal.ofReal (exp (κ * w) / zRatio' d κ)) := by
  rw [fidelityMeasure_def, fidelityMeasure_def,
    ← withDensity_mul _ (measurable_fidelityPDF d 0).ennreal_ofReal (by fun_prop)]
  congr 1; ext w
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (fidelityPDF_nonneg d 0 w),
    fidelityPDF_eq_exp_div_mul_zero' hd hκ w, mul_comm]

private lemma zRatio'_eq_integral_exp {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) :
    zRatio' d κ = ∫ w, exp (κ * w) ∂fidelityMeasure d 0 := by
  rw [zRatio', vmfNormalizer_zero_div_eq_integral_fidelityPDF_zero hd κ, integral_fidelityMeasure']

private lemma zRatio'_eq_integral_half_exp {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) :
    zRatio' d κ = ∫ w, (exp (κ * w) + exp (-(κ * w))) / 2 ∂fidelityMeasure d 0 := by
  have h1 := zRatio'_eq_integral_exp hd κ
  have h2 : zRatio' d κ = ∫ w, exp (-(κ * w)) ∂fidelityMeasure d 0 := by
    rw [h1, ← integral_neg_fidelityMeasure_zero hd (fun w ↦ exp (κ * w))]
    exact integral_congr_ae (.of_forall fun w ↦ by simp [mul_neg])
  have hi1 := integrable_fidelity' hd le_rfl (by fun_prop : Continuous fun w ↦ exp (κ * w))
  have hi2 := integrable_fidelity' hd le_rfl (by fun_prop : Continuous fun w ↦ exp (-(κ * w)))
  rw [integral_div, integral_add hi1 hi2, ← h1, ← h2]; ring

private lemma half_exp_add_neg_bounds {u M : ℝ} (hM : 0 ≤ M) (hu : |u| ≤ M) :
    1 ≤ (exp u + exp (-u)) / 2 ∧
      (exp u + exp (-u)) / 2 ≤ 1 + (exp (2 * M) / 2) * u ^ 2 := by
  refine ⟨by linarith [add_one_le_exp u, add_one_le_exp (-u)], ?_⟩
  have hid : (exp u + exp (-u)) / 2 - 1 = (1 / 2) * (exp (u / 2) - exp (-(u / 2))) ^ 2 := by
    have h1 : exp (u / 2) ^ 2 = exp u := by rw [sq, ← exp_add]; congr 1; ring
    have h2 : exp (-(u / 2)) ^ 2 = exp (-u) := by rw [sq, ← exp_add]; congr 1; ring
    have h3 : exp (u / 2) * exp (-(u / 2)) = 1 := by rw [← exp_add]; simp
    nlinarith
  set t : ℝ := |u| / 2
  have ht0 : 0 ≤ t := by positivity
  have htM : t ≤ M := by dsimp only [t]; linarith
  have hsq_eq : (exp (u / 2) - exp (-(u / 2))) ^ 2 = (exp t - exp (-t)) ^ 2 := by
    rcases le_total 0 u with hu0 | hu0
    · simp [t, abs_of_nonneg hu0]
    · simp only [t, abs_of_nonpos hu0, neg_div, neg_neg]; ring
  have hsub_le : 1 - exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
  have hexp_sub : exp t - 1 ≤ t * exp t := by
    have := mul_le_mul_of_nonneg_right hsub_le (exp_pos t).le
    have hid' : (1 - exp (-t)) * exp t = exp t - 1 := by rw [sub_mul, one_mul, ← exp_add]; simp
    linarith
  have hdiff_nn : 0 ≤ exp t - exp (-t) := sub_nonneg.mpr (exp_le_exp.mpr (by linarith))
  have hdiff_le : exp t - exp (-t) ≤ |u| * exp M := by
    have h2t : 2 * t = |u| := by dsimp only [t]; ring
    nlinarith [one_le_exp ht0, exp_le_exp.mpr htM]
  have hsq_le : (exp t - exp (-t)) ^ 2 ≤ exp (2 * M) * u ^ 2 :=
    (pow_le_pow_left₀ hdiff_nn hdiff_le 2).trans_eq (by
      rw [mul_pow, sq_abs, sq (exp M), ← exp_add, two_mul, mul_comm])
  linarith

private lemma one_le_zRatio' {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) : 1 ≤ zRatio' d κ := by
  have := isProbabilityMeasure_fidelityMeasure hd (κ := 0) le_rfl
  rw [zRatio'_eq_integral_half_exp hd κ]
  calc (1 : ℝ) = ∫ _w, (1 : ℝ) ∂fidelityMeasure d 0 := by simp
    _ ≤ ∫ w, (exp (κ * w) + exp (-(κ * w))) / 2 ∂fidelityMeasure d 0 :=
        integral_mono (integrable_const 1)
          (integrable_fidelity' hd le_rfl (by fun_prop)) fun w ↦ by
            linarith [add_one_le_exp (κ * w), add_one_le_exp (-(κ * w))]

private def tiltWeight (d n : ℕ) (κ : ℝ) (s : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  exp (κ * (s.1 + ∑ i : Fin n, s.2.1 i)) / zRatio' d κ ^ (n + 1)

private lemma tiltWeight_nonneg {d n : ℕ} (hd : 2 ≤ d) (κ : ℝ)
    (s : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) : 0 ≤ tiltWeight d n κ s :=
  div_nonneg (exp_pos _).le (pow_nonneg (zRatio'_pos hd κ).le _)

private lemma measurable_tiltWeight (d n : ℕ) (κ : ℝ) : Measurable (tiltWeight d n κ) := by
  unfold tiltWeight
  have hsum : Measurable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, s.2.1 i) :=
    Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  exact ((measurable_fst.add hsum).const_mul κ).exp.div_const _

private lemma scalarDecompMeasure_eq_withDensity_zero {d n : ℕ} (hd : 3 ≤ d) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    scalarDecompMeasure d κ n =
      (scalarDecompMeasure d 0 n).withDensity (fun s ↦ ENNReal.ofReal (tiltWeight d n κ s)) := by
  have hd2 : 2 ≤ d := by omega
  have := isProbabilityMeasure_fidelityMeasure hd2 (κ := 0) le_rfl
  have := isProbabilityMeasure_fidelityMeasure hd2 hκ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  set f : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (exp (κ * w) / zRatio' d κ)
  have hf : Measurable f := by fun_prop
  have hfid : fidelityMeasure d κ = (fidelityMeasure d 0).withDensity f :=
    fidelityMeasure_eq_withDensity_zero hd2 hκ
  have hpi : Measure.pi (fun _ : Fin n ↦ fidelityMeasure d κ) =
      (Measure.pi (fun _ : Fin n ↦ fidelityMeasure d 0)).withDensity
        (fun ws ↦ ∏ i : Fin n, f (ws i)) := by
    have : ∀ _ : Fin n, SigmaFinite ((fidelityMeasure d 0).withDensity f) := fun _ ↦ by
      rw [← hfid]; infer_instance
    simpa only [hfid] using TauCeti.pi_withDensity (fun _ : Fin n ↦ fidelityMeasure d 0)
      (f := fun _ ↦ f) (fun _ ↦ hf)
  have hmp : Measurable (fun ws : Fin n → ℝ ↦ ∏ i : Fin n, f (ws i)) :=
    Finset.measurable_prod _ fun i _ ↦ hf.comp (measurable_pi_apply i)
  have hmp1 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∏ i : Fin n, f (z.1 i)) :=
    hmp.comp measurable_fst
  rw [scalarDecompMeasure_def, scalarDecompMeasure_def, hpi, prod_withDensity_left hmp,
    hfid, prod_withDensity hf hmp1]
  congr 1; ext s
  have hZ : 0 < zRatio' d κ := zRatio'_pos hd2 κ
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ div_nonneg (exp_pos _).le hZ.le,
    ← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le hZ.le)]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← exp_sum, tiltWeight, div_mul_div_comm, ← exp_add, ← pow_succ', ← Finset.mul_sum, ← mul_add]

private lemma ae_coords_Ioo_scalarDecompMeasure {d n : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᵐ s ∂scalarDecompMeasure d κ n,
      s.1 ∈ Ioo (-1 : ℝ) 1 ∧ (∀ i, s.2.1 i ∈ Ioo (-1 : ℝ) 1) ∧
        (∀ i, s.2.2 i ∈ Ioo (-1 : ℝ) 1) := by
  have hd2 : 2 ≤ d := by omega
  have := isProbabilityMeasure_fidelityMeasure hd2 hκ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  rw [scalarDecompMeasure_def]
  have h1 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst
    (μ := fidelityMeasure d κ) (ν := (Measure.pi fun _ : Fin n ↦ fidelityMeasure d κ).prod
      (Measure.pi fun _ : Fin n ↦ fidelityMeasure (d - 1) 0))) (ae_mem_Ioo_fidelityMeasure' κ)
  have h2 : ∀ᵐ ws ∂Measure.pi (fun _ : Fin n ↦ fidelityMeasure d κ), ∀ i,
    ws i ∈ Ioo (-1 : ℝ) 1 := by
    rw [eventually_all]
    exact fun i ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ fidelityMeasure d κ)
      (i := i)).eventually (ae_mem_Ioo_fidelityMeasure' κ)
  have h3 : ∀ᵐ xs ∂Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0),
      ∀ i, xs i ∈ Ioo (-1 : ℝ) 1 := by
    rw [eventually_all]
    exact fun i ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)
      (i := i)).eventually (ae_mem_Ioo_fidelityMeasure' 0)
  have h23 := (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h2).and
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h3)
  exact h1.and (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h23)

private lemma expectedMenuUtility_eq_integral_tilt {d n : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    expectedMenuUtility d κ n =
      ∫ s, tiltWeight d n κ s * scalarMenuMaxUtility n s ∂scalarDecompMeasure d 0 n := by
  rw [expectedMenuUtility_eq_integral_scalarDecompMeasure hd hκ,
    scalarDecompMeasure_eq_withDensity_zero hd hκ,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_tiltWeight d n κ).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (tiltWeight_nonneg (by omega) κ s), smul_eq_mul]

private lemma continuousOn_Ici_of_Icc {f : ℝ → ℝ} (h : ∀ K : ℝ, 0 ≤ K → ContinuousOn f (Icc 0 K)) :
    ContinuousOn f (Ici 0) := by
  intro x hx
  have hsub : Ici (0 : ℝ) ∩ Iio (x + 1) ⊆ Icc 0 (x + 1) := fun y hy ↦ ⟨hy.1, hy.2.le⟩
  have hwc := ((h (x + 1) (by linarith [mem_Ici.mp hx])).continuousWithinAt
    ⟨hx, by linarith⟩).mono hsub
  exact (continuousWithinAt_inter (isOpen_Iio.mem_nhds (show x < x + 1 by linarith))).mp hwc

/-! ### Part 1: Finite-Dimensional Optimal Payoff, Continuity, and Attainment -/

/-- Optimal finite-dimensional payoff
$\sup_{\kappa \ge 0,\, n \ge 1} \mathcal{P}_d(\kappa, n)$. -/
def optFinitePayoff (d : ℕ) (lam_s lam_c : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ κ : ℝ, 0 ≤ κ ∧ ∃ n : ℕ, 1 ≤ n ∧ payoff d lam_s lam_c κ n = y}

theorem optFinitePayoff_def (d : ℕ) (lam_s lam_c : ℝ) :
    optFinitePayoff d lam_s lam_c =
      sSup {y : ℝ | ∃ κ : ℝ, 0 ≤ κ ∧ ∃ n : ℕ, 1 ≤ n ∧ payoff d lam_s lam_c κ n = y} := by rfl

/-- Predicate stating that $(\kappa, n)$ attains `optFinitePayoff d lam_s lam_c` among feasible
policies ($\kappa \ge 0$, $n \ge 1$). -/
def IsOptimalFinitePolicy (d : ℕ) (lam_s lam_c κ : ℝ) (n : ℕ) : Prop :=
  0 ≤ κ ∧ 1 ≤ n ∧ payoff d lam_s lam_c κ n = optFinitePayoff d lam_s lam_c

theorem IsOptimalFinitePolicy_def (d : ℕ) (lam_s lam_c κ : ℝ) (n : ℕ) :
    IsOptimalFinitePolicy d lam_s lam_c κ n ↔
      0 ≤ κ ∧ 1 ≤ n ∧ payoff d lam_s lam_c κ n = optFinitePayoff d lam_s lam_c := by rfl

/-- Optimal pure-search finite-dimensional payoff $\sup_{n \ge 1} \mathcal{P}_d(0, n)$. -/
def optFinitePayoff_pureSearch (d : ℕ) (lam_s : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ payoff d lam_s 0 0 n = y}

theorem optFinitePayoff_pureSearch_def (d : ℕ) (lam_s : ℝ) :
    optFinitePayoff_pureSearch d lam_s =
      sSup {y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ payoff d lam_s 0 0 n = y} := by rfl

/-- Optimal pure-communication finite-dimensional payoff
$\sup_{\kappa \ge 0} \mathcal{P}_d(\kappa, 1)$. -/
def optFinitePayoff_pureComm (d : ℕ) (lam_c : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ κ : ℝ, 0 ≤ κ ∧ payoff d 0 lam_c κ 1 = y}

theorem optFinitePayoff_pureComm_def (d : ℕ) (lam_c : ℝ) :
    optFinitePayoff_pureComm d lam_c =
      sSup {y : ℝ | ∃ κ : ℝ, 0 ≤ κ ∧ payoff d 0 lam_c κ 1 = y} := by rfl

/-- At `κ = 0`, the expected communication KL divergence vanishes. -/
@[simp]
theorem expectedCommKL_zero (d : ℕ) : expectedCommKL d 0 = 0 := by simp [expectedCommKL_def]

/-- For `2 ≤ d` and `0 ≤ κ`, the expected communication KL divergence is nonnegative. -/
theorem expectedCommKL_nonneg {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ expectedCommKL d κ := by
  simpa only [expectedCommKL_zero] using monotoneOn_expectedCommKL hd le_rfl hκ hκ

/-- At `κ = 0`, the payoff does not depend on the communication cost coefficient `lam_c`. -/
theorem payoff_zero_eq_pureSearch (d : ℕ) (lam_s lam_c : ℝ) (n : ℕ) :
    payoff d lam_s lam_c 0 n = payoff d lam_s 0 0 n := by simp [payoff_def]

/-- At `n = 1`, the payoff does not depend on the search cost coefficient `lam_s`. -/
theorem payoff_one_eq_pureComm (d : ℕ) (lam_s lam_c κ : ℝ) :
    payoff d lam_s lam_c κ 1 = payoff d 0 lam_c κ 1 := by simp [payoff_def]

/-- Expected menu utility lies in `[-1, 1]` for `1 ≤ d` and `0 ≤ κ`. -/
theorem abs_expectedMenuUtility_le_one {d n : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    |expectedMenuUtility d κ n| ≤ 1 := by
  have := isProbabilityMeasure_interactionMeasure hd hκ n
  rw [expectedMenuUtility_def]
  have hf_meas : Measurable (fun ω : FeatureSphere d × FeatureSphere d × (Fin n → FeatureSphere d) ↦
      menuMaxUtility ω.1 ω.2.2) :=
    measurable_menuMaxUtility_of_measurable measurable_fst (measurable_snd.comp measurable_snd)
  have hf_int : Integrable (fun ω : FeatureSphere d × FeatureSphere d × (Fin n → FeatureSphere d) ↦
      |menuMaxUtility ω.1 ω.2.2|) (interactionMeasure d κ n) :=
    Integrable.of_bound (continuous_abs.measurable.comp hf_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_menuMaxUtility_le_one ω.1 ω.2.2)
  exact abs_integral_le_integral_abs.trans
    ((integral_mono hf_int (integrable_const 1)
      fun ω ↦ abs_menuMaxUtility_le_one ω.1 ω.2.2).trans_eq (by simp))

/-- Expected menu utility is at most `1` for `1 ≤ d` and `0 ≤ κ`. -/
theorem expectedMenuUtility_le_one {d n : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    expectedMenuUtility d κ n ≤ 1 :=
  (le_abs_self _).trans (abs_expectedMenuUtility_le_one hd hκ)

/-- Upper bound on the finite-dimensional payoff in terms of search and communication costs. -/
theorem payoff_le_one_sub_costs {d n : ℕ} (hd : 3 ≤ d) (lam_s lam_c : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (_hn : 1 ≤ n) :
    payoff d lam_s lam_c κ n ≤ 1 - lam_s * Real.log (n : ℝ) - lam_c * expectedCommKL d κ := by
  rw [payoff_def]; linarith [expectedMenuUtility_le_one (d := d) (n := n) (by omega) hκ]

/-- For `n = 1` (`3 ≤ d`, `0 ≤ κ`), expected menu utility equals `(E[W])^2`. -/
theorem expectedMenuUtility_one_eq_sq_mean {d : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    expectedMenuUtility d κ 1 = (∫ w, w ∂fidelityMeasure d κ) ^ 2 := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 2 ≤ d - 1 := by omega
  have := isProbabilityMeasure_fidelityMeasure hd2 hκ
  have := isProbabilityMeasure_fidelityMeasure hd1 (κ := 0) le_rfl
  rw [expectedMenuUtility_eq_integral_scalarDecompMeasure hd hκ]
  set μW := fidelityMeasure d κ
  set μW₁ := Measure.pi (fun _ : Fin 1 ↦ μW)
  set μX₁ := Measure.pi (fun _ : Fin 1 ↦ fidelityMeasure (d - 1) 0)
  have hrew : (fun s : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ scalarMenuMaxUtility 1 s) =
      fun s ↦ s.1 * s.2.1 0 + Real.sqrt (1 - s.1 ^ 2) * Real.sqrt (1 - (s.2.1 0) ^ 2) * s.2.2 0 :=
    funext fun s ↦ by simp [scalarMenuMaxUtility_one, scalarItemUtility_apply]
  rw [hrew, scalarDecompMeasure_def]
  have hae := ae_coords_Ioo_scalarDecompMeasure (n := 1) hd hκ
  rw [scalarDecompMeasure_def] at hae
  have hmw : Measurable (fun s : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ s.2.1 0) :=
    (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
  have hmx : Measurable (fun s : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ s.2.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
  have hf1_int : Integrable (fun s : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ s.1 * s.2.1 0)
      (μW.prod (μW₁.prod μX₁)) := by
    refine Integrable.of_bound (measurable_fst.mul hmw).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg s.1, abs_nonneg (s.2.1 0), abs_lt.mpr hs.1, abs_lt.mpr (hs.2.1 0)]
  have hf2_int : Integrable (fun s : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      Real.sqrt (1 - s.1 ^ 2) * Real.sqrt (1 - (s.2.1 0) ^ 2) * s.2.2 0)
      (μW.prod (μW₁.prod μX₁)) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hae] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hq1 : Real.sqrt (1 - s.1 ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s.1])).trans_eq Real.sqrt_one
    have hq2 : Real.sqrt (1 - (s.2.1 0) ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s.2.1 0)])).trans_eq Real.sqrt_one
    have h12 : Real.sqrt (1 - s.1 ^ 2) * Real.sqrt (1 - (s.2.1 0) ^ 2) ≤ 1 := by
      nlinarith [Real.sqrt_nonneg (1 - s.1 ^ 2), Real.sqrt_nonneg (1 - (s.2.1 0) ^ 2)]
    have hx := le_of_lt (abs_lt.mpr (hs.2.2 0))
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - s.1 ^ 2))
      (Real.sqrt_nonneg (1 - (s.2.1 0) ^ 2)), abs_nonneg (s.2.2 0)]
  rw [integral_add hf1_int hf2_int, integral_prod _ hf1_int, integral_prod _ hf2_int]
  have hint1 (w : ℝ) : ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), w * p.1 0 ∂μW₁.prod μX₁ =
      w * ∫ u, u ∂μW := by
    rw [integral_const_mul]; congr 1
    have hfst : Integrable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) (μW₁.prod μX₁) := by
      have hae1 : ∀ᵐ p ∂μW₁.prod μX₁, p.1 0 ∈ Ioo (-1 : ℝ) 1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          ((Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 1 ↦ μW) (i := 0)).eventually
            (ae_mem_Ioo_fidelityMeasure' κ))
      refine Integrable.of_bound ((measurable_pi_apply 0).comp measurable_fst).aestronglyMeasurable
        1 (by filter_upwards [hae1] with p hp
              simpa [Real.norm_eq_abs] using le_of_lt (abs_lt.mpr hp))
    rw [integral_prod _ hfst]; simp only [integral_const, probReal_univ, one_smul]
    exact (measurePreserving_funUnique μW (Fin 1)).integral_comp' (fun u : ℝ ↦ u)
  have hint2 (w : ℝ) : ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      Real.sqrt (1 - w ^ 2) * Real.sqrt (1 - (p.1 0) ^ 2) * p.2 0 ∂μW₁.prod μX₁ = 0 := by
    have hm1 : Measurable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
      (measurable_pi_apply 0).comp measurable_fst
    have hm2 : Measurable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have hae2 : ∀ᵐ p ∂μW₁.prod μX₁, p.2 0 ∈ Ioo (-1 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        ((Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 1 ↦ fidelityMeasure (d - 1) 0)
          (i := 0)).eventually (ae_mem_Ioo_fidelityMeasure' 0))
    have hp_int : Integrable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        Real.sqrt (1 - w ^ 2) * Real.sqrt (1 - (p.1 0) ^ 2) * p.2 0) (μW₁.prod μX₁) := by
      refine Integrable.of_bound (by fun_prop) (Real.sqrt (1 - w ^ 2)) ?_
      filter_upwards [hae2] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      have hq2 : Real.sqrt (1 - (p.1 0) ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1 0)])).trans_eq Real.sqrt_one
      have h23 : Real.sqrt (1 - (p.1 0) ^ 2) * |p.2 0| ≤ 1 := by
        nlinarith [Real.sqrt_nonneg (1 - (p.1 0) ^ 2), abs_nonneg (p.2 0),
          le_of_lt (abs_lt.mpr hp)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h23
    rw [integral_prod _ hp_int]
    have hx0 (ws : Fin 1 → ℝ) : ∫ xs : Fin 1 → ℝ,
        Real.sqrt (1 - w ^ 2) * Real.sqrt (1 - (ws 0) ^ 2) * xs 0 ∂μX₁ = 0 := by
      rw [integral_const_mul]
      have h0 : ∫ a : Fin 1 → ℝ, a 0 ∂μX₁ = ∫ u, u ∂fidelityMeasure (d - 1) 0 :=
        (measurePreserving_funUnique (fidelityMeasure (d - 1) 0) (Fin 1)).integral_comp'
          (fun u : ℝ ↦ u)
      rw [h0, integral_id_fidelityMeasure_zero hd1, mul_zero]
    simp_rw [hx0, integral_zero]
  simp_rw [hint1, hint2, integral_mul_const, integral_zero, add_zero, sq]

/-- For `n = 1` (`3 ≤ d`, `0 ≤ κ`), the net payoff simplifies to `(E[W])^2 - λ_c D_KL(κ)`. -/
theorem payoff_one_eq_sq_mean_sub_kl {d : ℕ} (hd : 3 ≤ d) (lam_s lam_c : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    payoff d lam_s lam_c κ 1 =
      (∫ w, w ∂fidelityMeasure d κ) ^ 2 - lam_c * expectedCommKL d κ := by
  rw [payoff_def, expectedMenuUtility_one_eq_sq_mean hd hκ]; simp

private lemma continuousOn_zRatio' {d : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (zRatio' d) (Ici 0) := by
  have := isProbabilityMeasure_fidelityMeasure hd (κ := 0) le_rfl
  refine continuousOn_Ici_of_Icc fun K _ ↦ ?_
  rw [show zRatio' d = fun κ ↦ ∫ w, exp (κ * w) ∂fidelityMeasure d 0 from
    funext (zRatio'_eq_integral_exp hd)]
  refine continuousOn_of_dominated (bound := fun _ ↦ exp K)
    (fun κ _ ↦ (by fun_prop : Continuous fun w ↦ exp (κ * w)).aestronglyMeasurable)
    (fun κ hκ ↦ by
      filter_upwards [ae_mem_Ioo_fidelityMeasure' 0] with w hw
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.mpr (by nlinarith [hκ.1, hκ.2, hw.1, hw.2]))
    (integrable_const _)
    (.of_forall fun w ↦ (by fun_prop : Continuous fun κ ↦ exp (κ * w)).continuousOn)

/-- Continuity of `κ ↦ expectedCommKL d κ` on `[0, ∞)` for `2 ≤ d`. -/
theorem continuousOn_expectedCommKL {d : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (expectedCommKL d) (Ici 0) := by
  have := isProbabilityMeasure_fidelityMeasure hd (κ := 0) le_rfl
  have hnum : ContinuousOn (fun κ : ℝ ↦ ∫ w, w * exp (κ * w) ∂fidelityMeasure d 0) (Ici 0) :=
    continuousOn_Ici_of_Icc fun K _ ↦ continuousOn_of_dominated (bound := fun _ ↦ exp K)
      (fun κ _ ↦ (by fun_prop : Continuous fun w ↦ w * exp (κ * w)).aestronglyMeasurable)
      (fun κ hκ ↦ by
        filter_upwards [ae_mem_Ioo_fidelityMeasure' 0] with w hw
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact (mul_le_of_le_one_left (exp_pos _).le (le_of_lt (abs_lt.mpr hw))).trans
          (exp_le_exp.mpr (by nlinarith [hκ.1, hκ.2, hw.1, hw.2])))
      (integrable_const _)
      (.of_forall fun w ↦ (by fun_prop : Continuous fun κ ↦ w * exp (κ * w)).continuousOn)
  have hZ := continuousOn_zRatio' hd
  have hcont : ContinuousOn (fun κ : ℝ ↦
      κ * ((∫ w, w * exp (κ * w) ∂fidelityMeasure d 0) / zRatio' d κ) - Real.log (zRatio' d κ))
      (Ici 0) :=
    (continuousOn_id.mul (hnum.div hZ fun κ _ ↦ (zRatio'_pos hd κ).ne')).sub
      (hZ.log fun κ _ ↦ (zRatio'_pos hd κ).ne')
  refine hcont.congr fun κ hκ ↦ ?_
  rw [expectedCommKL_eq hd hκ, ← integral_fidelityMeasure' (fun w ↦ w),
    fidelityMeasure_eq_withDensity_zero hd hκ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmean : ∫ w, (ENNReal.ofReal (exp (κ * w) / zRatio' d κ)).toReal • w ∂fidelityMeasure d 0 =
      (∫ w, w * exp (κ * w) ∂fidelityMeasure d 0) / zRatio' d κ := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le (zRatio'_pos hd κ).le),
      smul_eq_mul]; ring
  rw [hmean]

/-- Continuity of `κ ↦ expectedMenuUtility d κ n` on `[0, ∞)` for `3 ≤ d`. -/
theorem continuousOn_expectedMenuUtility {d n : ℕ} (hd : 3 ≤ d) :
    ContinuousOn (fun κ ↦ expectedMenuUtility d κ n) (Ici 0) := by
  have hd2 : 2 ≤ d := by omega
  have := isProbabilityMeasure_scalarDecompMeasure hd (κ := 0) le_rfl n
  have hZ := continuousOn_zRatio' hd2
  refine continuousOn_Ici_of_Icc fun K _ ↦ ?_
  have hcont : ContinuousOn
      (fun κ ↦ ∫ s, tiltWeight d n κ s * scalarMenuMaxUtility n s ∂scalarDecompMeasure d 0 n)
      (Icc 0 K) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ exp (K * ((n : ℝ) + 1)))
      (fun κ _ ↦ ((measurable_tiltWeight d n κ).mul
        measurable_scalarMenuMaxUtility).aestronglyMeasurable)
      (fun κ hκ ↦ by
        filter_upwards [ae_coords_Ioo_scalarDecompMeasure (n := n) hd (κ := 0) le_rfl] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tiltWeight_nonneg hd2 κ s)]
        have hmu : |scalarMenuMaxUtility n s| ≤ 1 :=
          abs_scalarMenuMaxUtility_le_one (le_of_lt (abs_lt.mpr hs.1))
            (fun i ↦ le_of_lt (abs_lt.mpr (hs.2.1 i)))
            (fun i ↦ le_of_lt (abs_lt.mpr (hs.2.2 i)))
        have hsum_le : s.1 + ∑ i : Fin n, s.2.1 i ≤ (n : ℝ) + 1 := by
          have h1 : ∑ i : Fin n, s.2.1 i ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (hs.2.1 i).2.le
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one] at h1
          linarith [hs.1.2]
        have htw : tiltWeight d n κ s ≤ exp (K * ((n : ℝ) + 1)) := by
          unfold tiltWeight
          exact (div_le_self (exp_pos _).le (one_le_pow₀ (one_le_zRatio' hd2 κ))).trans
            (exp_le_exp.mpr (by nlinarith [hκ.1, hκ.2]))
        exact (mul_le_of_le_one_right (tiltWeight_nonneg hd2 κ s) hmu).trans htw)
      (integrable_const _) (.of_forall fun s ↦ by
        unfold tiltWeight
        have hZ' : ContinuousOn (zRatio' d) (Icc 0 K) := hZ.mono fun _ hx ↦ hx.1
        exact (((continuousOn_id.mul continuousOn_const).rexp.div (hZ'.pow (n + 1))
          fun κ _ ↦ pow_ne_zero _ (zRatio'_pos hd2 κ).ne').mul continuousOn_const))
  exact hcont.congr fun κ hκ ↦ expectedMenuUtility_eq_integral_tilt hd hκ.1

/-- Continuity of `κ ↦ payoff d lam_s lam_c κ n` on `[0, ∞)` for `3 ≤ d`. -/
theorem continuousOn_payoff {d n : ℕ} (hd : 3 ≤ d) (lam_s lam_c : ℝ) :
    ContinuousOn (fun κ ↦ payoff d lam_s lam_c κ n) (Ici 0) := by
  rw [show (fun κ ↦ payoff d lam_s lam_c κ n) =
      fun κ ↦ expectedMenuUtility d κ n - lam_s * Real.log (n : ℝ) -
        lam_c * expectedCommKL d κ from funext fun κ ↦ payoff_def d lam_s lam_c κ n]
  exact ((continuousOn_expectedMenuUtility hd).sub continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_expectedCommKL (by omega)))

private lemma bddAbove_payoff_set {d : ℕ} (hd : 3 ≤ d) {lam_s lam_c : ℝ}
    (hlam_s : 0 < lam_s) (hlam_c : 0 < lam_c) :
    BddAbove {y : ℝ | ∃ κ : ℝ, 0 ≤ κ ∧ ∃ n : ℕ, 1 ≤ n ∧ payoff d lam_s lam_c κ n = y} := by
  refine ⟨1, ?_⟩
  rintro y ⟨κ, hκ, n, hn, rfl⟩
  linarith [payoff_le_one_sub_costs hd lam_s lam_c hκ hn,
    mul_nonneg hlam_s.le (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)),
    mul_nonneg hlam_c.le (expectedCommKL_nonneg (d := d) (by omega) hκ)]

/-- Every feasible finite-dimensional policy `(κ, n)` has payoff at most `optFinitePayoff`. -/
theorem le_optFinitePayoff {d n : ℕ} (hd : 3 ≤ d) {lam_s lam_c κ : ℝ}
    (hlam_s : 0 < lam_s) (hlam_c : 0 < lam_c) (hκ : 0 ≤ κ) (hn : 1 ≤ n) :
    payoff d lam_s lam_c κ n ≤ optFinitePayoff d lam_s lam_c :=
  le_csSup (bddAbove_payoff_set hd hlam_s hlam_c) ⟨κ, hκ, n, hn, rfl⟩

/-- The optimal finite-dimensional payoff is nonnegative (attained at least by `(0, 1)`). -/
theorem optFinitePayoff_nonneg {d : ℕ} (hd : 3 ≤ d) {lam_s lam_c : ℝ}
    (hlam_s : 0 < lam_s) (hlam_c : 0 < lam_c) :
    0 ≤ optFinitePayoff d lam_s lam_c := by
  rw [← payoff_zero_one (by omega : 1 ≤ d) lam_s lam_c]
  exact le_optFinitePayoff hd hlam_s hlam_c le_rfl le_rfl

/-- Every feasible pure-search policy `(0, n)` achieves at most `optFinitePayoff_pureSearch`. -/
theorem le_optFinitePayoff_pureSearch {d n : ℕ} (hd : 3 ≤ d) {lam_s : ℝ} (hlam_s : 0 < lam_s)
    (hn : 1 ≤ n) :
    payoff d lam_s 0 0 n ≤ optFinitePayoff_pureSearch d lam_s := by
  refine le_csSup ⟨1, ?_⟩ ⟨n, hn, rfl⟩
  rintro y ⟨m, hm, rfl⟩
  linarith [payoff_le_one_sub_costs hd lam_s 0 le_rfl hm,
    mul_nonneg hlam_s.le (Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ m))]

/-- Every pure-communication policy `(κ, 1)` achieves at most `optFinitePayoff_pureComm`. -/
theorem le_optFinitePayoff_pureComm {d : ℕ} (hd : 3 ≤ d) {lam_c κ : ℝ} (hlam_c : 0 < lam_c)
    (hκ : 0 ≤ κ) :
    payoff d 0 lam_c κ 1 ≤ optFinitePayoff_pureComm d lam_c := by
  refine le_csSup ⟨1, ?_⟩ ⟨κ, hκ, rfl⟩
  rintro y ⟨t, ht, rfl⟩
  linarith [payoff_le_one_sub_costs hd 0 lam_c ht le_rfl,
    mul_nonneg hlam_c.le (expectedCommKL_nonneg (d := d) (by omega) ht)]

/-- Pure-search optimum is bounded above by the joint optimum. -/
theorem optFinitePayoff_pureSearch_le {d : ℕ} (hd : 3 ≤ d) {lam_s lam_c : ℝ}
    (hlam_s : 0 < lam_s) (hlam_c : 0 < lam_c) :
    optFinitePayoff_pureSearch d lam_s ≤ optFinitePayoff d lam_s lam_c := by
  refine csSup_le ⟨payoff d lam_s 0 0 1, 1, le_rfl, rfl⟩ ?_
  rintro y ⟨n, hn, rfl⟩
  rw [← payoff_zero_eq_pureSearch d lam_s lam_c n]
  exact le_optFinitePayoff hd hlam_s hlam_c le_rfl hn

/-- Pure-communication optimum is bounded above by the joint optimum. -/
theorem optFinitePayoff_pureComm_le {d : ℕ} (hd : 3 ≤ d) {lam_s lam_c : ℝ}
    (hlam_s : 0 < lam_s) (hlam_c : 0 < lam_c) :
    optFinitePayoff_pureComm d lam_c ≤ optFinitePayoff d lam_s lam_c := by
  refine csSup_le ⟨payoff d 0 lam_c 0 1, 0, le_rfl, rfl⟩ ?_
  rintro y ⟨κ, hκ, rfl⟩
  rw [← payoff_one_eq_pureComm d lam_s lam_c κ]
  exact le_optFinitePayoff hd hlam_s hlam_c hκ le_rfl

private lemma nat_le_floor_exp_of_payoff_nonneg {d n : ℕ} (hd : 3 ≤ d) {lam_s lam_c κ : ℝ}
    (hlam_s : 0 < lam_s) (hlam_c : 0 < lam_c) (hκ : 0 ≤ κ) (hn : 1 ≤ n)
    (hpay : 0 ≤ payoff d lam_s lam_c κ n) :
    n ≤ max 1 ⌊Real.exp (1 / lam_s)⌋₊ := by
  have h1 : lam_s * Real.log (n : ℝ) ≤ 1 := by
    linarith [payoff_le_one_sub_costs hd lam_s lam_c hκ hn,
      mul_nonneg hlam_c.le (expectedCommKL_nonneg (d := d) (by omega) hκ)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_real : (n : ℝ) ≤ Real.exp (1 / lam_s) := by
    rw [← Real.exp_log hn_pos]
    exact Real.exp_le_exp.mpr ((le_div_iff₀' hlam_s).mpr h1)
  exact (Nat.le_floor hn_real).trans (le_max_right _ _)

/-- Existence of a globally optimal finite-dimensional policy `(κ*, n*)` for `3 ≤ d`,
`0 < lam_s`, `0 < lam_c`. -/
theorem exists_isOptimalFinitePolicy {d : ℕ} (hd : 3 ≤ d) {lam_s lam_c : ℝ}
    (hlam_s : 0 < lam_s) (hlam_c : 0 < lam_c) :
    ∃ κ : ℝ, ∃ n : ℕ, IsOptimalFinitePolicy d lam_s lam_c κ n := by
  set N_max : ℕ := max 1 ⌊Real.exp (1 / lam_s)⌋₊
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_expectedCommKL_atTop (by omega : 2 ≤ d)).eventually_ge_atTop (1 / lam_c + 1))
  set K_max : ℝ := max 0 K₀
  have hK_nn : 0 ≤ K_max := le_max_left _ _
  have hmax_k : ∀ n : ℕ, ∃ κ ∈ Icc (0 : ℝ) K_max,
      IsMaxOn (fun t ↦ payoff d lam_s lam_c t n) (Icc 0 K_max) κ := fun n ↦
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hK_nn⟩
      ((continuousOn_payoff hd lam_s lam_c).mono fun _ hx ↦ hx.1)
  choose κ_opt hκ_mem hκ_max using hmax_k
  have hIcc_ne : (Finset.Icc 1 N_max).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨n_opt, hn_mem, hn_max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 N_max) (fun n ↦ payoff d lam_s lam_c (κ_opt n) n) hIcc_ne
  refine ⟨κ_opt n_opt, n_opt, (hκ_mem n_opt).1, (Finset.mem_Icc.mp hn_mem).1, ?_⟩
  have hopt_nn : 0 ≤ payoff d lam_s lam_c (κ_opt n_opt) n_opt := by
    have h1 := hn_max 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
    have h2 : payoff d lam_s lam_c 0 1 ≤ payoff d lam_s lam_c (κ_opt 1) 1 :=
      hκ_max 1 (left_mem_Icc.mpr hK_nn)
    linarith [payoff_zero_one (by omega : 1 ≤ d) lam_s lam_c]
  refine le_antisymm
    (le_optFinitePayoff hd hlam_s hlam_c (hκ_mem n_opt).1 (Finset.mem_Icc.mp hn_mem).1) ?_
  refine csSup_le ⟨payoff d lam_s lam_c 0 1, 0, le_rfl, 1, le_rfl, rfl⟩ ?_
  rintro y ⟨κ, hκ, n, hn, rfl⟩
  by_cases hpay : 0 ≤ payoff d lam_s lam_c κ n
  · have hn_le : n ∈ Finset.Icc 1 N_max :=
      Finset.mem_Icc.mpr ⟨hn, nat_le_floor_exp_of_payoff_nonneg hd hlam_s hlam_c hκ hn hpay⟩
    have hκ_le : κ ≤ K_max := by
      by_contra hgt; push Not at hgt
      have hkl := hK₀ κ ((le_max_right 0 K₀).trans hgt.le)
      have hmul := mul_le_mul_of_nonneg_left hkl hlam_c.le
      field_simp [hlam_c.ne'] at hmul
      linarith [payoff_le_one_sub_costs hd lam_s lam_c hκ hn,
        mul_nonneg hlam_s.le (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n))]
    exact (hκ_max n ⟨hκ, hκ_le⟩).trans (hn_max n hn_le)
  · linarith

/-! ### Part 2: Proposition 6 — Finite-Dimensional Phase Transitions -/

private def negWHomeo (n : ℕ) :
    (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ≃ₜ (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
  (Homeomorph.neg ℝ).prodCongr
    ((Homeomorph.piCongrRight fun _ : Fin n ↦ Homeomorph.neg ℝ).prodCongr (Homeomorph.refl _))

private lemma measurePreserving_negW_scalarDecompMeasure {d n : ℕ} (hd : 3 ≤ d) :
    MeasurePreserving (negWHomeo n) (scalarDecompMeasure d 0 n) (scalarDecompMeasure d 0 n) := by
  have hd2 : 2 ≤ d := by omega
  have := isProbabilityMeasure_fidelityMeasure hd2 (κ := 0) le_rfl
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  have h1 := measurePreserving_neg_fidelityMeasure_zero hd2
  have h2 : MeasurePreserving (Homeomorph.piCongrRight fun _ : Fin n ↦ Homeomorph.neg ℝ)
      (Measure.pi fun _ : Fin n ↦ fidelityMeasure d 0)
      (Measure.pi fun _ : Fin n ↦ fidelityMeasure d 0) := by
    refine ⟨(Homeomorph.piCongrRight fun _ : Fin n ↦ Homeomorph.neg ℝ).continuous.measurable, ?_⟩
    change (Measure.pi fun _ : Fin n ↦ fidelityMeasure d 0).map (fun ws i ↦ -ws i) = _
    rw [Measure.pi_map_pi (fun _ : Fin n ↦ measurable_neg.aemeasurable)]; simp_rw [h1.map_eq]
  rw [scalarDecompMeasure_def]
  exact h1.prod (h2.prod (MeasurePreserving.id _))

private lemma scalarMenuMaxUtility_negW {n : ℕ} (s : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :
    scalarMenuMaxUtility n (negWHomeo n s) = scalarMenuMaxUtility n s := by
  by_cases hn : 0 < n
  · rw [scalarMenuMaxUtility_of_pos hn, scalarMenuMaxUtility_of_pos hn]
    refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
    simp [negWHomeo, scalarItemUtility_apply]
  · cases Nat.eq_zero_of_not_pos hn; simp

/-- Quadratic upper bound on the utility gain
`expectedMenuUtility d κ n - expectedMenuUtility d 0 n` near `κ = 0` for `3 ≤ d`. -/
theorem expectedMenuUtility_sub_zero_le_sq {d n : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∀ κ ∈ Icc (0 : ℝ) 1,
      expectedMenuUtility d κ n - expectedMenuUtility d 0 n ≤ C * κ ^ 2 := by
  have hd2 : 2 ≤ d := by omega
  have := isProbabilityMeasure_fidelityMeasure hd2 (κ := 0) le_rfl
  have := isProbabilityMeasure_scalarDecompMeasure hd (κ := 0) le_rfl n
  set M : ℝ := (n : ℝ) + 1
  have hM_nn : 0 ≤ M := by positivity
  set C₁ : ℝ := exp (2 * M) * M ^ 2 / 2
  set C₂ : ℝ := M * exp (n : ℝ) * (exp 2 / 2)
  refine ⟨C₁ + C₂, by positivity, fun κ hκ ↦ ?_⟩
  let S : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun s ↦ s.1 + ∑ i : Fin n, s.2.1 i
  let g : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun s ↦ (exp (κ * S s) + exp (-(κ * S s))) / 2 / zRatio' d κ ^ (n + 1)
  have hZ_ge : 1 ≤ zRatio' d κ := one_le_zRatio' hd2 κ
  have hZ_le_exp : zRatio' d κ ≤ exp 1 := by
    rw [zRatio'_eq_integral_exp hd2 κ]
    calc ∫ w, exp (κ * w) ∂fidelityMeasure d 0
        ≤ ∫ _w, exp 1 ∂fidelityMeasure d 0 := integral_mono_ae
          (integrable_fidelity' hd2 le_rfl (by fun_prop)) (integrable_const _) (by
            filter_upwards [ae_mem_Ioo_fidelityMeasure' 0] with w hw
            exact exp_le_exp.mpr (by nlinarith [hκ.1, hκ.2, hw.1, hw.2]))
      _ = exp 1 := by simp
  have hZ_le_quad : zRatio' d κ ≤ 1 + (exp 2 / 2) * κ ^ 2 := by
    rw [zRatio'_eq_integral_half_exp hd2 κ]
    calc ∫ w, (exp (κ * w) + exp (-(κ * w))) / 2 ∂fidelityMeasure d 0
        ≤ ∫ _w, (1 + (exp 2 / 2) * κ ^ 2) ∂fidelityMeasure d 0 :=
          integral_mono_ae (integrable_fidelity' hd2 le_rfl (by fun_prop)) (integrable_const _) (by
            filter_upwards [ae_mem_Ioo_fidelityMeasure' 0] with w hw
            have hkw : |κ * w| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg hκ.1]
              nlinarith [hκ.1, hκ.2, abs_nonneg w, abs_lt.mpr hw]
            have hb := (half_exp_add_neg_bounds zero_le_one hkw).2
            have hsq : (κ * w) ^ 2 ≤ κ ^ 2 := by
              rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg κ) (by nlinarith [hw.1, hw.2])
            have : exp (2 * 1) / 2 * (κ * w) ^ 2 ≤ exp 2 / 2 * κ ^ 2 := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
            linarith)
      _ = 1 + (exp 2 / 2) * κ ^ 2 := by simp
  have hB_ge : 1 ≤ zRatio' d κ ^ (n + 1) := one_le_pow₀ hZ_ge
  have hB_le : zRatio' d κ ^ (n + 1) ≤ 1 + C₂ * κ ^ 2 := by
    have hgeom : zRatio' d κ ^ (n + 1) - 1 =
        (zRatio' d κ - 1) * ∑ k ∈ Finset.range (n + 1), zRatio' d κ ^ k := by
      linarith [geom_sum_mul (zRatio' d κ) (n + 1)]
    have hsum_le : ∑ k ∈ Finset.range (n + 1), zRatio' d κ ^ k ≤ M * exp (n : ℝ) := by
      calc ∑ k ∈ Finset.range (n + 1), zRatio' d κ ^ k
          ≤ ∑ _k ∈ Finset.range (n + 1), exp (n : ℝ) := Finset.sum_le_sum fun k hk ↦ by
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            calc zRatio' d κ ^ k ≤ (exp 1) ^ k := pow_le_pow_left₀ (by linarith) hZ_le_exp k
              _ = exp (k : ℝ) := by rw [← exp_nat_mul, mul_one]
              _ ≤ exp (n : ℝ) := exp_le_exp.mpr (by exact_mod_cast hk_le)
        _ = M * exp (n : ℝ) := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, M]
    have hmul := mul_le_mul (by linarith : zRatio' d κ - 1 ≤ (exp 2 / 2) * κ ^ 2) hsum_le
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _) (by positivity)
    dsimp only [C₂]; linarith
  have hS_bd : ∀ᵐ s ∂scalarDecompMeasure d 0 n, |S s| ≤ M ∧ |scalarMenuMaxUtility n s| ≤ 1 := by
    filter_upwards [ae_coords_Ioo_scalarDecompMeasure (n := n) hd (κ := 0) le_rfl] with s hs
    refine ⟨?_, abs_scalarMenuMaxUtility_le_one (le_of_lt (abs_lt.mpr hs.1))
      (fun i ↦ le_of_lt (abs_lt.mpr (hs.2.1 i))) (fun i ↦ le_of_lt (abs_lt.mpr (hs.2.2 i)))⟩
    have hsum : |∑ i : Fin n, s.2.1 i| ≤ (n : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ le_of_lt (abs_lt.mpr (hs.2.1 i))).trans_eq (by simp))
    exact (abs_add_le _ _).trans (by dsimp only [M]; linarith [abs_lt.mpr hs.1])
  have hu_int : Integrable (scalarMenuMaxUtility n) (scalarDecompMeasure d 0 n) :=
    Integrable.of_bound measurable_scalarMenuMaxUtility.aestronglyMeasurable 1 (by
      filter_upwards [hS_bd] with s hs; simpa [Real.norm_eq_abs] using hs.2)
  have h1 := expectedMenuUtility_eq_integral_tilt (n := n) hd hκ.1
  have h2 : expectedMenuUtility d κ n =
      ∫ s, (exp (-(κ * S s)) / zRatio' d κ ^ (n + 1)) * scalarMenuMaxUtility n s
        ∂scalarDecompMeasure d 0 n := by
    rw [h1, ← (measurePreserving_negW_scalarDecompMeasure (n := n) hd).integral_comp
      (negWHomeo n).measurableEmbedding (fun s ↦ tiltWeight d n κ s * scalarMenuMaxUtility n s)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only; rw [scalarMenuMaxUtility_negW]
    dsimp only [tiltWeight, S]
    have hs1 : (negWHomeo n s).1 = -s.1 := rfl
    have hs2 : ∀ i : Fin n, (negWHomeo n s).2.1 i = -s.2.1 i := fun _ ↦ rfl
    simp_rw [hs1, hs2, Finset.sum_neg_distrib]
    congr 3; ring
  have htw_int1 : Integrable (fun s ↦ tiltWeight d n κ s * scalarMenuMaxUtility n s)
      (scalarDecompMeasure d 0 n) :=
    Integrable.of_bound ((measurable_tiltWeight d n κ).mul
      measurable_scalarMenuMaxUtility).aestronglyMeasurable (exp M) (by
      filter_upwards [hS_bd] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tiltWeight_nonneg hd2 κ s)]
      refine (mul_le_of_le_one_right (tiltWeight_nonneg hd2 κ s) hs.2).trans ?_
      unfold tiltWeight
      exact (div_le_self (exp_pos _).le hB_ge).trans
        (exp_le_exp.mpr (by nlinarith [hκ.1, hκ.2, (abs_le.mp hs.1).2])))
  have htw_int2 : Integrable (fun s ↦
      (exp (-(κ * S s)) / zRatio' d κ ^ (n + 1)) * scalarMenuMaxUtility n s)
      (scalarDecompMeasure d 0 n) := by
    have hSm : Measurable S := measurable_fst.add (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    have hm2 : Measurable (fun s ↦
        (exp (-(κ * S s)) / zRatio' d κ ^ (n + 1)) * scalarMenuMaxUtility n s) :=
      (((hSm.const_mul κ).neg.exp.div_const _).mul measurable_scalarMenuMaxUtility)
    refine Integrable.of_bound hm2.aestronglyMeasurable (exp M) ?_
    filter_upwards [hS_bd] with s hs
    have hnn : 0 ≤ exp (-(κ * S s)) / zRatio' d κ ^ (n + 1) :=
      div_nonneg (exp_pos _).le (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact (mul_le_of_le_one_right hnn hs.2).trans
      ((div_le_self (exp_pos _).le hB_ge).trans
        (exp_le_exp.mpr (by nlinarith [hκ.1, hκ.2, (abs_le.mp hs.1).1])))
  have hg_eq : (fun s ↦ g s * scalarMenuMaxUtility n s) =
      fun s ↦ (tiltWeight d n κ s * scalarMenuMaxUtility n s +
        exp (-(κ * S s)) / zRatio' d κ ^ (n + 1) * scalarMenuMaxUtility n s) / 2 :=
    funext fun s ↦ by dsimp only [tiltWeight, g, S]; ring
  have hg_int : Integrable (fun s ↦ g s * scalarMenuMaxUtility n s) (scalarDecompMeasure d 0 n) :=
    hg_eq ▸ (htw_int1.add htw_int2).div_const 2
  have havg : expectedMenuUtility d κ n =
      ∫ s, g s * scalarMenuMaxUtility n s ∂scalarDecompMeasure d 0 n := by
    rw [hg_eq, integral_div, integral_add htw_int1 htw_int2, ← h1, ← h2]; ring
  rw [havg, expectedMenuUtility_eq_integral_scalarDecompMeasure hd le_rfl,
    ← integral_sub hg_int hu_int]
  calc ∫ s, (g s * scalarMenuMaxUtility n s - scalarMenuMaxUtility n s) ∂scalarDecompMeasure d 0 n
      ≤ ∫ _s, (C₁ + C₂) * κ ^ 2 ∂scalarDecompMeasure d 0 n := by
        refine integral_mono_ae (hg_int.sub hu_int) (integrable_const _) ?_
        filter_upwards [hS_bd] with s hs
        rw [show g s * scalarMenuMaxUtility n s - scalarMenuMaxUtility n s =
          (g s - 1) * scalarMenuMaxUtility n s by ring]
        have hA_bd := half_exp_add_neg_bounds (u := κ * S s) hM_nn (by
          rw [abs_mul, abs_of_nonneg hκ.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hκ.2).trans hs.1)
        have hSsq : (κ * S s) ^ 2 ≤ M ^ 2 * κ ^ 2 := by
          rw [mul_pow, ← sq_abs (S s), mul_comm (κ ^ 2)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs.1 2) (sq_nonneg _)
        have hA_hi : (exp (κ * S s) + exp (-(κ * S s))) / 2 ≤ 1 + C₁ * κ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hSsq (by positivity : 0 ≤ exp (2 * M) / 2)
          dsimp only [C₁]; linarith [hA_bd.2]
        have hg_sub : |g s - 1| ≤ (C₁ + C₂) * κ ^ 2 := by
          dsimp only [g]
          set A : ℝ := (exp (κ * S s) + exp (-(κ * S s))) / 2
          set B : ℝ := zRatio' d κ ^ (n + 1)
          have hBpos : 0 < B := by linarith
          rw [show A / B - 1 = (A - B) / B by field_simp [hBpos.ne'], abs_div, abs_of_pos hBpos]
          refine (div_le_self (abs_nonneg _) hB_ge).trans (abs_le.mpr ⟨?_, ?_⟩) <;>
            nlinarith [hA_bd.1, sq_nonneg κ]
        exact (le_abs_self _).trans (by
          rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans hg_sub)
    _ = (C₁ + C₂) * κ ^ 2 := by simp

/-- Proposition 6, Part 1 (Pure Communication regime): for fixed `3 ≤ d` and `0 < lam_s`,
sufficiently small communication cost `lam_c > 0` forces every optimal finite-dimensional policy
to use a single recommendation `n = 1`. -/
theorem finite_pure_comm_regime {d : ℕ} (hd : 3 ≤ d) {lam_s : ℝ} (hlam_s : 0 < lam_s) :
    ∃ lam_c_lo > 0, ∀ lam_c ∈ Set.Ioo (0 : ℝ) lam_c_lo,
      (∀ κ n, IsOptimalFinitePolicy d lam_s lam_c κ n → n = 1) ∧
      (∃ κ ≥ 0, IsOptimalFinitePolicy d lam_s lam_c κ 1) := by
  have hd2 : 2 ≤ d := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htend : Tendsto (fun κ ↦ (∫ w, w ∂fidelityMeasure d κ) ^ 2) atTop (nhds 1) := by
    simpa only [one_pow] using (tendsto_fidelity_mean_one hd2).pow 2
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (htend.eventually (Ioi_mem_nhds (by linarith [mul_pos hlam_s hlog2] :
      1 - (1 / 2 : ℝ) * lam_s * Real.log 2 < 1)))
  set κ₀ : ℝ := max 0 K
  have hκ₀_nn : 0 ≤ κ₀ := le_max_left _ _
  have hmean_gt := hK κ₀ (le_max_right _ _)
  have hkl0_nn : 0 ≤ expectedCommKL d κ₀ := expectedCommKL_nonneg hd2 hκ₀_nn
  set lam_c_lo : ℝ := ((1 / 2 : ℝ) * lam_s * Real.log 2) / (expectedCommKL d κ₀ + 1)
  refine ⟨lam_c_lo, div_pos (by positivity) (by linarith), fun lam_c hlam_c ↦ ?_⟩
  have huniq : ∀ κ n, IsOptimalFinitePolicy d lam_s lam_c κ n → n = 1 := by
    intro κ n hopt; by_contra hne1
    have hn2 : 2 ≤ n := by have := hopt.2.1; omega
    have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast hn2)
    have hupper : payoff d lam_s lam_c κ n ≤ 1 - lam_s * Real.log 2 := by
      nlinarith [payoff_le_one_sub_costs (n := n) hd lam_s lam_c hopt.1 hopt.2.1,
        mul_le_mul_of_nonneg_left hlog_le hlam_s.le,
        mul_nonneg hlam_c.1.le (expectedCommKL_nonneg hd2 hopt.1)]
    have hkl_lt : lam_c * expectedCommKL d κ₀ < (1 / 2 : ℝ) * lam_s * Real.log 2 := by
      have h2 : lam_c_lo * (expectedCommKL d κ₀ + 1) = (1 / 2 : ℝ) * lam_s * Real.log 2 := by
        dsimp only [lam_c_lo]; field_simp [(by linarith : expectedCommKL d κ₀ + 1 ≠ 0)]
      nlinarith [hlam_c.1, hlam_c.2, hkl0_nn]
    have hpay0 : 1 - lam_s * Real.log 2 < payoff d lam_s lam_c κ₀ 1 := by
      rw [payoff_one_eq_sq_mean_sub_kl hd lam_s lam_c hκ₀_nn]; linarith
    linarith [le_optFinitePayoff hd hlam_s hlam_c.1 hκ₀_nn le_rfl, hopt.2.2]
  refine ⟨huniq, ?_⟩
  obtain ⟨κ, n, hopt⟩ := exists_isOptimalFinitePolicy hd hlam_s hlam_c.1
  obtain rfl := huniq κ n hopt
  exact ⟨κ, hopt.1, hopt⟩

/-- Proposition 6, Part 2 (Pure Search regime): for fixed `3 ≤ d` and `0 < lam_s`,
sufficiently large communication cost `lam_c` forces every optimal finite-dimensional policy
to use zero communication precision `κ = 0`. -/
theorem finite_pure_search_regime {d : ℕ} (hd : 3 ≤ d) {lam_s : ℝ} (hlam_s : 0 < lam_s) :
    ∃ lam_c_hi > 0, ∀ lam_c > lam_c_hi,
      (∀ κ n, IsOptimalFinitePolicy d lam_s lam_c κ n → κ = 0) ∧
      (∃ n ≥ 1, IsOptimalFinitePolicy d lam_s lam_c 0 n) := by
  have hd2 : 2 ≤ d := by omega
  set N_max : ℕ := max 1 ⌊Real.exp (1 / lam_s)⌋₊
  choose C hC_pos hC_le using fun n : ℕ ↦ expectedMenuUtility_sub_zero_le_sq (n := n) hd
  have hIcc_ne : (Finset.Icc 1 N_max).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  set C_max : ℝ := (Finset.Icc 1 N_max).sup' hIcc_ne C
  have hCmax_pos : 0 < C_max :=
    (hC_pos 1).trans_le (Finset.le_sup' C (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩))
  obtain ⟨c, hc_pos, hc_quad, hc_ge⟩ := exists_expectedCommKL_lower_bound hd2
  set lam_c_hi : ℝ := max (C_max / c) (2 / c)
  have hhi_pos : 0 < lam_c_hi := (div_pos hCmax_pos hc_pos).trans_le (le_max_left _ _)
  refine ⟨lam_c_hi, hhi_pos, fun lam_c hlam_c ↦ ?_⟩
  have hlam_c_pos : 0 < lam_c := hhi_pos.trans hlam_c
  have hlc_C : C_max < lam_c * c := (div_lt_iff₀ hc_pos).mp ((le_max_left _ _).trans_lt hlam_c)
  have hlc_2 : 2 < lam_c * c := (div_lt_iff₀ hc_pos).mp ((le_max_right _ _).trans_lt hlam_c)
  have huniq : ∀ κ n, IsOptimalFinitePolicy d lam_s lam_c κ n → κ = 0 := by
    intro κ n hopt; by_contra hne0
    have hκ_pos : 0 < κ := lt_of_le_of_ne hopt.1 (Ne.symm hne0)
    have hpay_nn : 0 ≤ payoff d lam_s lam_c κ n :=
      hopt.2.2 ▸ optFinitePayoff_nonneg hd hlam_s hlam_c_pos
    have hn_mem : n ∈ Finset.Icc 1 N_max :=
      Finset.mem_Icc.mpr ⟨hopt.2.1,
        nat_le_floor_exp_of_payoff_nonneg hd hlam_s hlam_c_pos hopt.1 hopt.2.1 hpay_nn⟩
    have hdiff : payoff d lam_s lam_c κ n - payoff d lam_s lam_c 0 n =
        (expectedMenuUtility d κ n - expectedMenuUtility d 0 n) -
          lam_c * expectedCommKL d κ := by simp [payoff_def]; ring
    have hlt : payoff d lam_s lam_c κ n < payoff d lam_s lam_c 0 n := by
      rcases le_or_gt κ 1 with hκ1 | hκ1
      · have hdu : expectedMenuUtility d κ n - expectedMenuUtility d 0 n ≤ C_max * κ ^ 2 :=
          (hC_le n κ ⟨hopt.1, hκ1⟩).trans
            (mul_le_mul_of_nonneg_right (Finset.le_sup' C hn_mem) (sq_nonneg κ))
        have hkl_mul : (lam_c * c) * κ ^ 2 ≤ lam_c * expectedCommKL d κ := by
          nlinarith [mul_le_mul_of_nonneg_left (hc_quad κ ⟨hopt.1, hκ1⟩) hlam_c_pos.le]
        linarith [mul_lt_mul_of_pos_right hlc_C (sq_pos_of_pos hκ_pos)]
      · have h1 := (abs_le.mp (abs_expectedMenuUtility_le_one (d := d) (n := n)
          (by omega) hopt.1)).2
        have h0 := (abs_le.mp (abs_expectedMenuUtility_le_one (d := d) (n := n)
          (by omega) le_rfl)).1
        linarith [mul_le_mul_of_nonneg_left (hc_ge κ hκ1.le) hlam_c_pos.le]
    linarith [le_optFinitePayoff hd hlam_s hlam_c_pos le_rfl hopt.2.1, hopt.2.2]
  refine ⟨huniq, ?_⟩
  obtain ⟨κ, n, hopt⟩ := exists_isOptimalFinitePolicy hd hlam_s hlam_c_pos
  obtain rfl := huniq κ n hopt
  exact ⟨n, hopt.2.1, hopt⟩

/-- Proposition 6 (Phase Transitions in Finite Dimensions): for any fixed `3 ≤ d` and `0 < lam_s`,
there exist thresholds `lam_c_lo > 0` and `lam_c_hi > 0` yielding pure communication (`n* = 1`) for
`lam_c ∈ (0, lam_c_lo)` and pure search (`κ* = 0`) for `lam_c > lam_c_hi`. -/
theorem proposition_finite_phase_transition {d : ℕ} (hd : 3 ≤ d) {lam_s : ℝ}
    (hlam_s : 0 < lam_s) :
    (∃ lam_c_lo > 0, ∀ lam_c ∈ Set.Ioo (0 : ℝ) lam_c_lo,
      (∀ κ n, IsOptimalFinitePolicy d lam_s lam_c κ n → n = 1) ∧
      (∃ κ ≥ 0, IsOptimalFinitePolicy d lam_s lam_c κ 1)) ∧
    (∃ lam_c_hi > 0, ∀ lam_c > lam_c_hi,
      (∀ κ n, IsOptimalFinitePolicy d lam_s lam_c κ n → κ = 0) ∧
      (∃ n ≥ 1, IsOptimalFinitePolicy d lam_s lam_c 0 n)) :=
  ⟨finite_pure_comm_regime hd hlam_s, finite_pure_search_regime hd hlam_s⟩

/-! ### Part 3: Appendix C — Weighted Preferences Extension -/

/-- Orthogonal weighted combination $\mu \mathbf{x}_1 + \sqrt{1 - \mu^2}\, \mathbf{x}_2$ in
`FeatureSphere (d₁ + d₂)` embedding `x₁` into the first `d₁` coordinates and `x₂` into the last
`d₂` coordinates. -/
def weightedCombine {d₁ d₂ : ℕ} (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (x₁ : FeatureSphere d₁) (x₂ : FeatureSphere d₂) : FeatureSphere (d₁ + d₂) :=
  let v : FeatureSpace (d₁ + d₂) := WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℝ)
    (fun i : Fin d₁ ↦ μ * (x₁ : FeatureSpace d₁).ofLp i)
    (fun j : Fin d₂ ↦ Real.sqrt (1 - μ ^ 2) * (x₂ : FeatureSpace d₂).ofLp j))
  ⟨v, by
    rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _)]
    suffices hsq : ‖v‖ ^ 2 = 1 by rw [hsq, Real.sqrt_one]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    have h1 : ∑ i : Fin d₁, ‖v (Fin.castAdd d₂ i)‖ ^ 2 = μ ^ 2 := by
      have hterm : ∀ i : Fin d₁, ‖v (Fin.castAdd d₂ i)‖ ^ 2 =
          μ ^ 2 * ‖(x₁ : FeatureSpace d₁) i‖ ^ 2 := fun i ↦ by
        simp only [v, Fin.addCases_left, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere x₁,
        one_pow, mul_one]
    have h2 : ∑ j : Fin d₂, ‖v (Fin.natAdd d₁ j)‖ ^ 2 = 1 - μ ^ 2 := by
      have hterm : ∀ j : Fin d₂, ‖v (Fin.natAdd d₁ j)‖ ^ 2 =
          (1 - μ ^ 2) * ‖(x₂ : FeatureSpace d₂) j‖ ^ 2 := fun j ↦ by
        simp only [v, Fin.addCases_right, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by nlinarith [hμ.1, hμ.2] : 0 ≤ 1 - μ ^ 2)]
      simp_rw [hterm, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere x₂,
        one_pow, mul_one]
    rw [h1, h2]; ring⟩

/-- First-group coordinate projection of `weightedCombine`. -/
@[simp]
theorem weightedCombine_castAdd {d₁ d₂ : ℕ} (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (x₁ : FeatureSphere d₁) (x₂ : FeatureSphere d₂) (i : Fin d₁) :
    (weightedCombine μ hμ x₁ x₂ : FeatureSpace (d₁ + d₂)).ofLp (Fin.castAdd d₂ i) =
      μ * (x₁ : FeatureSpace d₁).ofLp i := by simp [weightedCombine]

/-- Second-group coordinate projection of `weightedCombine`. -/
@[simp]
theorem weightedCombine_natAdd {d₁ d₂ : ℕ} (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (x₁ : FeatureSphere d₁) (x₂ : FeatureSphere d₂) (j : Fin d₂) :
    (weightedCombine μ hμ x₁ x₂ : FeatureSpace (d₁ + d₂)).ofLp (Fin.natAdd d₁ j) =
      Real.sqrt (1 - μ ^ 2) * (x₂ : FeatureSpace d₂).ofLp j := by simp [weightedCombine]

/-- Product utility of orthogonally combined preference and item vectors splits into
$\mu^2 u(\mathbf{h}_1, \boldsymbol\theta_1) + (1 - \mu^2) u(\mathbf{h}_2, \boldsymbol\theta_2)$. -/
theorem productUtility_weightedCombine {d₁ d₂ : ℕ} (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ θ₁ : FeatureSphere d₁) (h₂ θ₂ : FeatureSphere d₂) :
    productUtility (weightedCombine μ hμ h₁ h₂) (weightedCombine μ hμ θ₁ θ₂) =
      μ ^ 2 * productUtility h₁ θ₁ + (1 - μ ^ 2) * productUtility h₂ θ₂ := by
  simp only [productUtility_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin d₁,
      (weightedCombine μ hμ θ₁ θ₂ : FeatureSpace (d₁ + d₂)).ofLp (Fin.castAdd d₂ i) *
        (weightedCombine μ hμ h₁ h₂ : FeatureSpace (d₁ + d₂)).ofLp (Fin.castAdd d₂ i) =
      μ ^ 2 * ∑ i : Fin d₁, (θ₁ : FeatureSpace d₁).ofLp i * (h₁ : FeatureSpace d₁).ofLp i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [weightedCombine_castAdd, weightedCombine_castAdd]; ring
  have h2 : ∑ j : Fin d₂,
      (weightedCombine μ hμ θ₁ θ₂ : FeatureSpace (d₁ + d₂)).ofLp (Fin.natAdd d₁ j) *
        (weightedCombine μ hμ h₁ h₂ : FeatureSpace (d₁ + d₂)).ofLp (Fin.natAdd d₁ j) =
      (1 - μ ^ 2) * ∑ j : Fin d₂,
        (θ₂ : FeatureSpace d₂).ofLp j * (h₂ : FeatureSpace d₂).ofLp j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weightedCombine_natAdd, weightedCombine_natAdd]
    calc Real.sqrt (1 - μ ^ 2) * (θ₂ : FeatureSpace d₂).ofLp j *
          (Real.sqrt (1 - μ ^ 2) * (h₂ : FeatureSpace d₂).ofLp j)
        = (Real.sqrt (1 - μ ^ 2) * Real.sqrt (1 - μ ^ 2)) *
            ((θ₂ : FeatureSpace d₂).ofLp j * (h₂ : FeatureSpace d₂).ofLp j) := by ring
      _ = (1 - μ ^ 2) * ((θ₂ : FeatureSpace d₂).ofLp j * (h₂ : FeatureSpace d₂).ofLp j) := by
          rw [Real.mul_self_sqrt (by nlinarith [hμ.1, hμ.2])]
  rw [h1, h2]

/-- Maximum product utility over the multiplicative recommendation menu
$\{\mu \boldsymbol\theta_{1,i} + \sqrt{1 - \mu^2}\, \boldsymbol\theta_{2,j}\}_{i,j}$ (and `0`
when either menu is empty). -/
def weightedMenuMaxUtility {d₁ d₂ n₁ n₂ : ℕ} (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : FeatureSphere d₁) (h₂ : FeatureSphere d₂)
    (θ₁ : Fin n₁ → FeatureSphere d₁) (θ₂ : Fin n₂ → FeatureSphere d₂) : ℝ :=
  if h : 0 < n₁ ∧ 0 < n₂ then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, h.1⟩, ⟨0, h.2⟩)⟩)
      (fun p : Fin n₁ × Fin n₂ ↦
        productUtility (weightedCombine μ hμ h₁ h₂) (weightedCombine μ hμ (θ₁ p.1) (θ₂ p.2)))
  else 0

theorem weightedMenuMaxUtility_of_pos {d₁ d₂ n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (h₁ : FeatureSphere d₁) (h₂ : FeatureSphere d₂)
    (θ₁ : Fin n₁ → FeatureSphere d₁) (θ₂ : Fin n₂ → FeatureSphere d₂) :
    weightedMenuMaxUtility μ hμ h₁ h₂ θ₁ θ₂ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩)⟩)
        (fun p : Fin n₁ × Fin n₂ ↦
          productUtility (weightedCombine μ hμ h₁ h₂) (weightedCombine μ hμ (θ₁ p.1) (θ₂ p.2)))
            := by
  simp [weightedMenuMaxUtility, hn₁, hn₂]

/-- The maximum utility over the multiplicative product menu decomposes additively into the two
feature-group menu maxima for `1 ≤ n₁`, `1 ≤ n₂`. -/
theorem weightedMenuMaxUtility_eq {d₁ d₂ n₁ n₂ : ℕ} (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : FeatureSphere d₁) (h₂ : FeatureSphere d₂)
    (θ₁ : Fin n₁ → FeatureSphere d₁) (θ₂ : Fin n₂ → FeatureSphere d₂)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    weightedMenuMaxUtility μ hμ h₁ h₂ θ₁ θ₂ =
      μ ^ 2 * menuMaxUtility h₁ θ₁ + (1 - μ ^ 2) * menuMaxUtility h₂ θ₂ := by
  have h1 : 0 < n₁ := by omega
  have h2 : 0 < n₂ := by omega
  have hμ1 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  rw [weightedMenuMaxUtility_of_pos h1 h2, menuMaxUtility_of_pos h1, menuMaxUtility_of_pos h2]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [productUtility_weightedCombine]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun i ↦ productUtility h₁ (θ₁ i)) (Finset.mem_univ p.1)) (sq_nonneg μ))
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j ↦ productUtility h₂ (θ₂ j)) (Finset.mem_univ p.2)) hμ1)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, h1⟩⟩) (fun i : Fin n₁ ↦ productUtility h₁ (θ₁ i))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, h2⟩⟩) (fun j : Fin n₂ ↦ productUtility h₂ (θ₂ j))
    rw [hi₀, hj₀, ← productUtility_weightedCombine μ hμ h₁ (θ₁ i₀) h₂ (θ₂ j₀)]
    exact Finset.le_sup'
      (fun p : Fin n₁ × Fin n₂ ↦
        productUtility (weightedCombine μ hμ h₁ h₂) (weightedCombine μ hμ (θ₁ p.1) (θ₂ p.2)))
      (Finset.mem_univ (i₀, j₀))

/-- Overall user net payoff $\mathcal{N}_{d_1, d_2}(\kappa_1, \kappa_2, n_1, n_2)$ under the
weighted two-group preference model with multiplicative menu size $n_1 \times n_2$ and
group-specific communication costs $\lambda_{1,c}, \lambda_{2,c}$. -/
def weightedPayoff (d₁ d₂ : ℕ) (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (lam_s lam_1c lam_2c κ₁ κ₂ : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (∫ ω, weightedMenuMaxUtility μ hμ ω.1.1 ω.2.1 ω.1.2.2 ω.2.2.2
      ∂((interactionMeasure d₁ κ₁ n₁).prod (interactionMeasure d₂ κ₂ n₂))) -
    lam_s * Real.log ((n₁ * n₂ : ℕ) : ℝ) -
    lam_1c * expectedCommKL d₁ κ₁ -
    lam_2c * expectedCommKL d₂ κ₂

theorem weightedPayoff_def (d₁ d₂ : ℕ) (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (lam_s lam_1c lam_2c κ₁ κ₂ : ℝ) (n₁ n₂ : ℕ) :
    weightedPayoff d₁ d₂ μ hμ lam_s lam_1c lam_2c κ₁ κ₂ n₁ n₂ =
      (∫ ω, weightedMenuMaxUtility μ hμ ω.1.1 ω.2.1 ω.1.2.2 ω.2.2.2
          ∂((interactionMeasure d₁ κ₁ n₁).prod (interactionMeasure d₂ κ₂ n₂))) -
        lam_s * Real.log ((n₁ * n₂ : ℕ) : ℝ) -
        lam_1c * expectedCommKL d₁ κ₁ -
        lam_2c * expectedCommKL d₂ κ₂ := by rfl

/-- Decomposition of the weighted two-group payoff into two independent baseline payoffs with
rescaled cost parameters $(\lambda_s / \mu^2, \lambda_{1,c} / \mu^2)$ and
$(\lambda_s / (1 - \mu^2), \lambda_{2,c} / (1 - \mu^2))$. -/
theorem weightedPayoff_eq_decomp {d₁ d₂ n₁ n₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (lam_s lam_1c lam_2c : ℝ)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    weightedPayoff d₁ d₂ μ (Set.Ioo_subset_Icc_self hμ) lam_s lam_1c lam_2c κ₁ κ₂ n₁ n₂ =
      μ ^ 2 * payoff d₁ (lam_s / μ ^ 2) (lam_1c / μ ^ 2) κ₁ n₁ +
        (1 - μ ^ 2) * payoff d₂ (lam_s / (1 - μ ^ 2)) (lam_2c / (1 - μ ^ 2)) κ₂ n₂ := by
  have := isProbabilityMeasure_interactionMeasure hd₁ hκ₁ n₁
  have := isProbabilityMeasure_interactionMeasure hd₂ hκ₂ n₂
  set ν₁ := interactionMeasure d₁ κ₁ n₁
  set ν₂ := interactionMeasure d₂ κ₂ n₂
  have hm₁ : Measurable (fun ω : (FeatureSphere d₁ × FeatureSphere d₁ ×
      (Fin n₁ → FeatureSphere d₁)) ×
      (FeatureSphere d₂ × FeatureSphere d₂ × (Fin n₂ → FeatureSphere d₂)) ↦
      menuMaxUtility ω.1.1 ω.1.2.2) :=
    measurable_menuMaxUtility_of_measurable (measurable_fst.comp measurable_fst)
      ((measurable_snd.comp measurable_snd).comp measurable_fst)
  have hm₂ : Measurable (fun ω : (FeatureSphere d₁ × FeatureSphere d₁ ×
      (Fin n₁ → FeatureSphere d₁)) ×
      (FeatureSphere d₂ × FeatureSphere d₂ × (Fin n₂ → FeatureSphere d₂)) ↦
      menuMaxUtility ω.2.1 ω.2.2.2) :=
    measurable_menuMaxUtility_of_measurable (measurable_fst.comp measurable_snd)
      ((measurable_snd.comp measurable_snd).comp measurable_snd)
  have hu₁ : Integrable (fun ω ↦ menuMaxUtility ω.1.1 ω.1.2.2) (ν₁.prod ν₂) :=
    Integrable.of_bound hm₁.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_menuMaxUtility_le_one ω.1.1 ω.1.2.2)
  have hu₂ : Integrable (fun ω ↦ menuMaxUtility ω.2.1 ω.2.2.2) (ν₁.prod ν₂) :=
    Integrable.of_bound hm₂.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_menuMaxUtility_le_one ω.2.1 ω.2.2.2)
  have hint_eq : (∫ ω, weightedMenuMaxUtility μ (Set.Ioo_subset_Icc_self hμ)
        ω.1.1 ω.2.1 ω.1.2.2 ω.2.2.2 ∂ν₁.prod ν₂) =
      μ ^ 2 * expectedMenuUtility d₁ κ₁ n₁ + (1 - μ ^ 2) * expectedMenuUtility d₂ κ₂ n₂ := by
    simp_rw [weightedMenuMaxUtility_eq _ _ _ _ _ _ hn₁ hn₂]
    rw [integral_add (hu₁.const_mul _) (hu₂.const_mul _), integral_const_mul, integral_const_mul,
      integral_prod _ hu₁, integral_prod _ hu₂]
    simp [expectedMenuUtility_def, ν₁, ν₂]
  have hlog : Real.log ((n₁ * n₂ : ℕ) : ℝ) = Real.log (n₁ : ℝ) + Real.log (n₂ : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : n₁ ≠ 0))
      (by exact_mod_cast (by omega : n₂ ≠ 0))]
  have hμ_ne : μ ≠ 0 := hμ.1.ne'
  have h1μ2_ne : 1 - μ ^ 2 ≠ 0 := by nlinarith [hμ.1, hμ.2]
  rw [weightedPayoff_def, hint_eq, hlog, payoff_def, payoff_def]
  field_simp [hμ_ne, h1μ2_ne]
  ring

end Papers.arxiv_2605_23944

end
end
