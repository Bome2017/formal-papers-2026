module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27718.FisherCosine
import PaperLib.Statistics.LinearModel.GaussianProjection
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Synthetic Gaussian Replicates and Cosine-Angle Pair Dependence

This module formalizes the `k`-replicate Gaussian randomization scheme, the Battey--Reid--Tong
exact model characterization `μ ∈ X_sub ↔ ...` via independent uniform spherical replicates, the
`k (k - 1) / 2` pairwise cosine angles, independence of disjoint cosine pairs, and
non-independence of overlapping 3-cycle cosine pairs from H. S. Battey and N. Reid, *Induced
replication and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».syntheticY`, `syntheticGaussian`, `syntheticQ`: explicit
  `k`-replicate randomization scheme and projected unit-sphere directions on `X_subᗮ`.
* `Papers.«arxiv-2603.27718».hasLaw_pi_syntheticGaussian`, `iIndepFun_syntheticGaussian`,
  `hasLaw_syntheticGaussian`: exact `Measure.pi`-product standard Gaussian law of the randomized
  noise vectors `V₁, …, Vₖ`.
* `Papers.«arxiv-2603.27718».mem_covSubspace_iff_iIndepFun_syntheticQ`: exact iff
  characterization `μ ∈ X_sub ↔ iIndepFun syntheticQ P ∧ ∀ j, HasLaw (syntheticQ j) ... P`.
* `Papers.«arxiv-2603.27718».card_orderedPairs`, `hasLaw_syntheticQ_cosine_pair`,
  `iIndepFun_disjointPairs_cosine`, `iIndepFun_disjointPairs_cosine_cdf`,
  `iIndepFun_disjointPairs_syntheticQ_cosine`: count `k (k - 1) / 2` of ordered pairs, marginal
  Fisher cosine and `Uniform(0, 1)` PIT laws, and mutual independence of disjoint pairs.
* `Papers.«arxiv-2603.27718».not_iIndepFun_triangle_cosines`,
  `not_iIndepFun_triangle_syntheticQ_cosines`: refutation of mutual independence for overlapping
  three-cycle cosine pairs `(Z₀₁, Z₀₂, Z₁₂)`.

## Source correspondence

* `inducedRepl20261115.tex` Section 7 (`secSynthetic`, `exampleBRT`, `eqFisher1915`,
  `eqFisherDist1915`), lines 661–677 (`eqFisher1915` at lines 666–668, `eqFisherDist1915` at
  lines 672–674; note line 664 prints `m = k(k - 2) / 2`, whereas Appendix G.3 line 1438 prints
  `m = k(k - 1) / 2`).

## Source discrepancy notes

See `Papers/arxiv-2603.27718/README.md` (`## Formalization Notes`, Item 6) and
`Papers.«arxiv-2603.27718».FisherCosine` for the `eqFisherDist1915` prefactor counterexample
(persisting in v3) and repaired CDF.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Explicit `k`-replicate Gaussian randomization and BRT characterization -/

/-- Randomized `k`-replicate observations `Ỹⱼ = Y + √k · σ (Wⱼ - W̄)` constructed from a single
observation `Y` and auxiliary noise `(W₁, …, Wₖ)`. -/
noncomputable def syntheticY {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (σ : ℝ) (Y : Ω → E) (W : Fin k → Ω → E) (j : Fin k) (ω : Ω) : E :=
  Y ω + (√(k : ℝ) * σ) • (W j ω - (k : ℝ)⁻¹ • ∑ r : Fin k, W r ω)

theorem syntheticY_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (σ : ℝ) (Y : Ω → E) (W : Fin k → Ω → E) :
    syntheticY k σ Y W = fun j ω ↦
      Y ω + (√(k : ℝ) * σ) • (W j ω - (k : ℝ)⁻¹ • ∑ r : Fin k, W r ω) := by rfl

@[simp]
theorem syntheticY_apply {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (σ : ℝ) (Y : Ω → E) (W : Fin k → Ω → E) (j : Fin k) (ω : Ω) :
    syntheticY k σ Y W j ω =
      Y ω + (√(k : ℝ) * σ) • (W j ω - (k : ℝ)⁻¹ • ∑ r : Fin k, W r ω) := by rfl

/-- Normalized randomized standard Gaussian perturbations
`Vⱼ = (√k)⁻¹ (U + √k (Wⱼ - W̄))`. -/
noncomputable def syntheticGaussian {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (U : Ω → E) (W : Fin k → Ω → E) (j : Fin k) (ω : Ω) : E :=
  (√(k : ℝ))⁻¹ • (U ω + √(k : ℝ) • (W j ω - (k : ℝ)⁻¹ • ∑ r : Fin k, W r ω))

theorem syntheticGaussian_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (U : Ω → E) (W : Fin k → Ω → E) :
    syntheticGaussian k U W = fun j ω ↦
      (√(k : ℝ))⁻¹ • (U ω + √(k : ℝ) • (W j ω - (k : ℝ)⁻¹ • ∑ r : Fin k, W r ω)) := by rfl

@[simp]
theorem syntheticGaussian_apply {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (U : Ω → E) (W : Fin k → Ω → E) (j : Fin k) (ω : Ω) :
    syntheticGaussian k U W j ω =
      (√(k : ℝ))⁻¹ • (U ω + √(k : ℝ) • (W j ω - (k : ℝ)⁻¹ • ∑ r : Fin k, W r ω)) := by rfl

/-- Synthetic unit-sphere residual directions `Q̃ⱼ = sphereDirection e (P_{X_subᗮ} Ỹⱼ)` on
`X_subᗮ`. -/
noncomputable def syntheticQ {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (σ : ℝ) (Y : Ω → E) (W : Fin k → Ω → E)
    {X_sub : Submodule ℝ E} (e : Metric.sphere (0 : X_subᗮ) 1) (j : Fin k) (ω : Ω) :
    Metric.sphere (0 : X_subᗮ) 1 :=
  TauCeti.sphereDirection e (X_subᗮ.orthogonalProjectionOnto (syntheticY k σ Y W j ω))

theorem syntheticQ_def {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (σ : ℝ) (Y : Ω → E) (W : Fin k → Ω → E)
    {X_sub : Submodule ℝ E} (e : Metric.sphere (0 : X_subᗮ) 1) :
    syntheticQ k σ Y W e = fun j ω ↦
      TauCeti.sphereDirection e (X_subᗮ.orthogonalProjectionOnto (syntheticY k σ Y W j ω)) := by
  rfl

@[simp]
theorem syntheticQ_apply {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (σ : ℝ) (Y : Ω → E) (W : Fin k → Ω → E)
    {X_sub : Submodule ℝ E} (e : Metric.sphere (0 : X_subᗮ) 1) (j : Fin k) (ω : Ω) :
    syntheticQ k σ Y W e j ω =
      TauCeti.sphereDirection e (X_subᗮ.orthogonalProjectionOnto (syntheticY k σ Y W j ω)) := by
  rfl

/-- Under `Y = μ + σ • U` and `1 ≤ k`, `syntheticY` admits the linear-model representation
`μ + (√k * σ) • syntheticGaussian k U W j ω`. -/
theorem syntheticY_linearModel_eq {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (μ : E) (σ : ℝ) (U : Ω → E) (W : Fin k → Ω → E) (j : Fin k) (ω : Ω) :
    syntheticY k σ (fun ω ↦ μ + σ • U ω) W j ω =
      μ + (√(k : ℝ) * σ) • syntheticGaussian k U W j ω := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  simp only [syntheticY_apply, syntheticGaussian_apply, smul_add, smul_smul]
  have h1 : (√(k : ℝ) * σ) * (√(k : ℝ))⁻¹ = σ := by field_simp [hsq_ne]
  have h2 : (√(k : ℝ))⁻¹ * √(k : ℝ) = 1 := inv_mul_cancel₀ hsq_ne
  rw [h1, h2, mul_one, add_assoc]

private lemma norm_sq_mean_add_sum_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 1 ≤ k) (t : Fin k → E) :
    ‖(√(k : ℝ))⁻¹ • ∑ j : Fin k, t j‖ ^ 2 +
        ∑ r : Fin k, ‖t r - (k : ℝ)⁻¹ • ∑ j : Fin k, t j‖ ^ 2 =
      ∑ r : Fin k, ‖t r‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  set S : E := ∑ j : Fin k, t j
  set m : E := (k : ℝ)⁻¹ • S
  have hfirst : ‖(√(k : ℝ))⁻¹ • S‖ ^ 2 = (k : ℝ)⁻¹ * ‖S‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk_pos.le]
  have hm_sum : ∑ _r : Fin k, ‖m‖ ^ 2 = (k : ℝ)⁻¹ * ‖S‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, m, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp [hk_ne]
  have hcross : ∑ r : Fin k, ⟪t r, m⟫ = (k : ℝ)⁻¹ * ‖S‖ ^ 2 := by
    rw [← sum_inner]
    change ⟪S, (k : ℝ)⁻¹ • S⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hterm : ∀ r : Fin k, ‖t r - m‖ ^ 2 = ‖t r‖ ^ 2 - 2 * ⟪t r, m⟫ + ‖m‖ ^ 2 := fun r ↦ by
    rw [norm_sub_sq_real]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
    hm_sum, hfirst]
  ring

private lemma aemeasurable_syntheticGaussian {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} (k : ℕ) {U : Ω → E} {W : Fin k → Ω → E}
    (hU : AEMeasurable U P) (hW : ∀ j, AEMeasurable (W j) P) (j : Fin k) :
    AEMeasurable (syntheticGaussian k U W j) P := by
  simp only [syntheticGaussian_def]
  have hsum : AEMeasurable (fun ω ↦ ∑ r : Fin k, W r ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun r _ ↦ hW r
  exact (hU.add (((hW j).sub (hsum.const_smul _)).const_smul _)).const_smul _

/-- Joint law of the randomized Gaussian tuple `(V₁, …, Vₖ)` is the product measure
`Measure.pi (fun _ : Fin k ↦ stdGaussian E)`. -/
theorem hasLaw_pi_syntheticGaussian {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {U : Ω → E} {W : Fin k → Ω → E}
    (hIndep : iIndepFun (Option.elim' U W) P) (hU : HasLaw U (stdGaussian E) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian E) P) :
    HasLaw (fun ω j ↦ syntheticGaussian k U W j ω)
      (Measure.pi fun _ : Fin k ↦ stdGaussian E) P := by
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hV_meas : ∀ j, AEMeasurable (syntheticGaussian k U W j) P :=
    aemeasurable_syntheticGaussian k hU.aemeasurable fun j ↦ (hW j).aemeasurable
  have hpi_meas : AEMeasurable (fun ω j ↦ syntheticGaussian k U W j ω) P :=
    AEMeasurable.of_eval hV_meas
  refine ⟨hpi_meas, ?_⟩
  have _ : IsFiniteMeasure (P.map (fun ω j ↦ syntheticGaussian k U W j ω)) :=
    Measure.isFiniteMeasure_map P _
  refine (MeasureTheory.charFun_eq_pi_iff (μ := fun _ : Fin k ↦ stdGaussian E)
    (ν := P.map (fun ω j ↦ syntheticGaussian k U W j ω))).mp fun t ↦ ?_
  rw [AEMeasurable.map_map_of_aemeasurable
    (WithLp.measurable_toLp 2 (Fin k → E)).aemeasurable hpi_meas]
  set s_t : E := (√(k : ℝ))⁻¹ • ∑ j : Fin k, t.ofLp j
  set m_t : E := (k : ℝ)⁻¹ • ∑ j : Fin k, t.ofLp j
  let Y_opt : Option (Fin k) → Ω → ℝ := fun o ω ↦
    Option.elim' (fun u ↦ ⟪u, s_t⟫) (fun j w ↦ ⟪w, t.ofLp j - m_t⟫) o (Option.elim' U W o ω)
  have hY_indep : iIndepFun Y_opt P := by
    refine hIndep.comp (fun o x ↦ Option.elim' (fun u ↦ ⟪u, s_t⟫)
      (fun j w ↦ ⟪w, t.ofLp j - m_t⟫) o x) fun o ↦ ?_
    cases o with
    | none => simp only [Option.elim'_none]; fun_prop
    | some j => simp only [Option.elim'_some]; fun_prop
  have hY_meas : ∀ o, AEMeasurable (Y_opt o) P := fun o ↦ by
    cases o with
    | none =>
      simp only [Y_opt, Option.elim'_none]
      exact (continuous_id.inner continuous_const).measurable.comp_aemeasurable hU.aemeasurable
    | some j =>
      simp only [Y_opt, Option.elim'_some]
      exact (continuous_id.inner continuous_const).measurable.comp_aemeasurable
        (hW j).aemeasurable
  have hinner_eq : ∀ ω, ⟪WithLp.toLp 2 (fun j ↦ syntheticGaussian k U W j ω), t⟫ =
      ∑ o : Option (Fin k), Y_opt o ω := fun ω ↦ by
    rw [PiLp.inner_apply, Fintype.sum_option]
    have hV_split : ∀ j : Fin k, syntheticGaussian k U W j ω =
        (√(k : ℝ))⁻¹ • U ω + (W j ω - (k : ℝ)⁻¹ • ∑ r : Fin k, W r ω) := fun j ↦ by
      simp only [syntheticGaussian_apply, smul_add, smul_smul, inv_mul_cancel₀ hsq_ne, one_smul]
    have h1 : ∀ j : Fin k, ⟪syntheticGaussian k U W j ω, t.ofLp j⟫ =
        ⟪(√(k : ℝ))⁻¹ • U ω, t.ofLp j⟫ + ⟪W j ω, t.ofLp j⟫ -
          ⟪(k : ℝ)⁻¹ • ∑ r : Fin k, W r ω, t.ofLp j⟫ := fun j ↦ by
      rw [hV_split j, inner_add_left, inner_sub_left, add_sub_assoc]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum1 : ∑ j : Fin k, ⟪(√(k : ℝ))⁻¹ • U ω, t.ofLp j⟫ = ⟪U ω, s_t⟫ := by
      simp_rw [real_inner_smul_left, ← Finset.mul_sum, ← inner_sum, s_t, real_inner_smul_right]
    have hsum2 : ∑ j : Fin k, ⟪(k : ℝ)⁻¹ • ∑ r : Fin k, W r ω, t.ofLp j⟫ =
        ∑ r : Fin k, ⟪W r ω, m_t⟫ := by
      simp_rw [real_inner_smul_left, sum_inner, ← Finset.mul_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [← inner_sum, m_t, real_inner_smul_right]
    rw [hsum1, hsum2, add_sub_assoc, ← Finset.sum_sub_distrib]
    simp_rw [← inner_sub_right]
    rfl
  have hchar_lhs :
      charFun (P.map (WithLp.toLp 2 ∘ fun ω j ↦ syntheticGaussian k U W j ω)) t =
        charFun (P.map (fun ω ↦ ∑ o : Option (Fin k), Y_opt o ω)) 1 := by
    rw [MeasureTheory.charFun_map_eq_charFun_map_inner_one
      ((WithLp.measurable_toLp 2 (Fin k → E)).comp_aemeasurable hpi_meas) t]
    congr 1; exact Measure.map_congr (Filter.Eventually.of_forall hinner_eq)
  rw [hchar_lhs, hY_indep.charFun_map_fun_sum_eq_prod hY_meas, Finset.prod_apply,
    Fintype.prod_option]
  have hnone : charFun (P.map (Y_opt none)) 1 = Complex.exp (-(‖s_t‖ ^ 2 : ℂ) / 2) := by
    have heq : Y_opt none = fun ω ↦ ⟪U ω, s_t⟫ := rfl
    rw [heq, ← MeasureTheory.charFun_map_eq_charFun_map_inner_one hU.aemeasurable s_t, hU.map_eq,
      charFun_stdGaussian]
  have hsome : ∀ j : Fin k,
      charFun (P.map (Y_opt (some j))) 1 = Complex.exp (-(‖t.ofLp j - m_t‖ ^ 2 : ℂ) / 2) :=
    fun j ↦ by
      have heq : Y_opt (some j) = fun ω ↦ ⟪W j ω, t.ofLp j - m_t⟫ := rfl
      rw [heq, ← MeasureTheory.charFun_map_eq_charFun_map_inner_one (hW j).aemeasurable
        (t.ofLp j - m_t), (hW j).map_eq, charFun_stdGaussian]
  rw [hnone]
  simp_rw [hsome, ← Complex.exp_sum, ← Complex.exp_add]
  have hnorm_id := norm_sq_mean_add_sum_norm_sq_sub hk t.ofLp
  have hrhs : ∏ i : Fin k, charFun (stdGaussian E) (t.ofLp i) =
      Complex.exp (-((∑ i : Fin k, ‖t.ofLp i‖ ^ 2 : ℝ) : ℂ) / 2) := by
    simp_rw [charFun_stdGaussian, ← Complex.exp_sum]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum]
  rw [hrhs]; congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← hnorm_id]
  push_cast; ring

/-- Mutual independence of the randomized Gaussian tuple `(V₁, …, Vₖ)`. -/
theorem iIndepFun_syntheticGaussian {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {U : Ω → E} {W : Fin k → Ω → E}
    (hIndep : iIndepFun (Option.elim' U W) P) (hU : HasLaw U (stdGaussian E) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian E) P) :
    iIndepFun (syntheticGaussian k U W) P := by
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hpi := hasLaw_pi_syntheticGaussian hk hIndep hU hW
  have hV_meas : ∀ j, AEMeasurable (syntheticGaussian k U W j) P :=
    aemeasurable_syntheticGaussian k hU.aemeasurable fun j ↦ (hW j).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hV_meas).mpr ?_
  rw [hpi.map_eq]
  congr 1; ext j
  have heval : syntheticGaussian k U W j = (fun f : Fin k → E ↦ f j) ∘
      (fun ω r ↦ syntheticGaussian k U W r ω) := rfl
  rw [heval, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable
    hpi.aemeasurable, hpi.map_eq, (measurePreserving_eval (fun _ : Fin k ↦ stdGaussian E) j).map_eq]

/-- Each randomized Gaussian coordinate `Vⱼ` has law `stdGaussian E`. -/
theorem hasLaw_syntheticGaussian {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {U : Ω → E} {W : Fin k → Ω → E}
    (hIndep : iIndepFun (Option.elim' U W) P) (hU : HasLaw U (stdGaussian E) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian E) P) (j : Fin k) :
    HasLaw (syntheticGaussian k U W j) (stdGaussian E) P := by
  have hpi := hasLaw_pi_syntheticGaussian hk hIndep hU hW
  have heval : syntheticGaussian k U W j = (fun f : Fin k → E ↦ f j) ∘
      (fun ω r ↦ syntheticGaussian k U W r ω) := rfl
  rw [heval]
  exact ((measurePreserving_eval (fun _ : Fin k ↦ stdGaussian E) j).hasLaw).comp hpi

private lemma map_inner_stdGaussian {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (u : F) :
    (stdGaussian F).map (fun x : F ↦ ⟪x, u⟫) = gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg ‖u‖⟩ := by
  let v : ℝ≥0 := ⟨‖u‖ ^ 2, sq_nonneg ‖u‖⟩
  change (stdGaussian F).map (fun x : F ↦ ⟪x, u⟫) = gaussianReal 0 v
  have _ : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
  apply Measure.ext_of_charFun
  ext s
  rw [MeasureTheory.charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have h2 : ∫ x : F, Complex.exp ((s : ℂ) * (⟪x, u⟫ : ℂ) * Complex.I) ∂(stdGaussian F) =
      charFun (stdGaussian F) (s • u) := by
    rw [MeasureTheory.charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [real_inner_smul_right]; push_cast; rfl
  rw [h2, charFun_stdGaussian, charFun_gaussianReal]
  congr 1
  have hv : (v : ℝ) = ‖u‖ ^ 2 := rfl
  rw [hv, norm_smul, Real.norm_eq_abs]
  push_cast
  rw [mul_pow, ← Complex.ofReal_pow, sq_abs]
  push_cast
  ring

private lemma one_half_lt_gaussianReal_Ioi_of_neg {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : a < 0) :
    1 / 2 < (gaussianReal 0 v).real (Ioi a) := by
  let ν := gaussianReal 0 v
  have _ : IsProbabilityMeasure ν := instIsProbabilityMeasureGaussianReal 0 v
  have _ : NullSingletonClass ν := nullSingletonClass_gaussianReal hv
  have hneg : ν.map (fun x : ℝ ↦ -x) = ν := by
    simpa [ν] using gaussianReal_map_neg (μ := 0) (v := v)
  have hsymm : ν.real (Ioi (0 : ℝ)) = ν.real (Iio (0 : ℝ)) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    calc ν.real (Ioi 0) = (ν.map (fun x : ℝ ↦ -x)).real (Ioi 0) := by rw [hneg]
      _ = ν.real (Iio 0) := by rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre]
  have htot : ν.real (Iio (0 : ℝ)) + ν.real (Ioi (0 : ℝ)) = 1 := by
    rw [← measureReal_union (Set.disjoint_left.mpr fun _ hx hy ↦ lt_asymm hx hy)
        measurableSet_Ioi, Set.Iio_union_Ioi, measureReal_compl (measurableSet_singleton (0 : ℝ)),
      probReal_univ]
    simp [measureReal_def]
  have hhalf : ν.real (Ioi (0 : ℝ)) = 1 / 2 := by linarith
  have hsplit : Ioi a = Ioc a 0 ∪ Ioi 0 := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt x 0).imp (fun hx ↦ ⟨h, hx⟩) id,
      fun h ↦ h.elim (fun hx ↦ hx.1) (lt_trans ha)⟩
  have hdisj : Disjoint (Ioc a 0) (Ioi (0 : ℝ)) := Set.Ioc_disjoint_Ioi le_rfl
  have hpos_int : 0 < ν.real (Ioc a 0) := by
    have hvol : volume (Ioo a 0) ≠ 0 := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ha)
    have hne : ν (Ioo a 0) ≠ 0 := fun h0 ↦ hvol (gaussianReal_absolutelyContinuous' 0 hv h0)
    have hpos : 0 < ν.real (Ioo a 0) :=
      ENNReal.toReal_pos hne (measure_ne_top ν _)
    exact lt_of_lt_of_le hpos (measureReal_mono Ioo_subset_Ioc_self)
  rw [hsplit, measureReal_union hdisj measurableSet_Ioi, hhalf]
  linarith

/-- **Battey--Reid--Tong exact characterization (`exampleBRT`, `inducedRepl20261115.tex:662`)**:
in the normal linear model `Y = μ + σ • U` (`0 < σ`), the `k` synthetic spherical residual
directions `Q̃₁, …, Q̃ₖ` are independent and uniformly distributed on the unit sphere of `X_subᗮ`
if and only if `μ ∈ X_sub`. -/
theorem mem_covSubspace_iff_iIndepFun_syntheticQ {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (X_sub : Submodule ℝ E) (e : Metric.sphere (0 : X_subᗮ) 1)
    {k : ℕ} (hk : 1 ≤ k) {U : Ω → E} {W : Fin k → Ω → E}
    (hIndep : iIndepFun (Option.elim' U W) P) (hU : HasLaw U (stdGaussian E) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian E) P) (μ : E) {σ : ℝ} (hσ : 0 < σ) :
    μ ∈ X_sub ↔
      iIndepFun (syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e) P ∧
        ∀ j, HasLaw (syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e j)
          (uniformSphereMeasure X_subᗮ) P := by
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have _ : Nontrivial X_subᗮ := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc_pos : 0 < √(k : ℝ) * σ := mul_pos (Real.sqrt_pos.mpr hk_pos) hσ
  have hV_indep := iIndepFun_syntheticGaussian hk hIndep hU hW
  have hV_law := hasLaw_syntheticGaussian hk hIndep hU hW
  constructor
  · intro hμ
    let φ : E → Metric.sphere (0 : X_subᗮ) 1 :=
      fun x ↦ TauCeti.sphereDirection e (X_subᗮ.orthogonalProjectionOnto (μ + (√(k : ℝ) * σ) • x))
    have hφ : Measurable φ :=
      (TauCeti.measurable_sphereDirection e).comp (Continuous.measurable (by fun_prop))
    have hQ_eq : syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e =
        fun j ↦ φ ∘ syntheticGaussian k U W j := by
      ext j ω
      simp only [syntheticQ_apply, syntheticY_linearModel_eq hk, Function.comp_apply, φ]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hQ_eq]; exact hV_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
    · have hQ_j : syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e j =
          fun ω ↦ TauCeti.sphereDirection e (X_subᗮ.orthogonalProjectionOnto
            (μ + (√(k : ℝ) * σ) • syntheticGaussian k U W j ω)) := by
        ext ω; simp only [syntheticQ_apply]; rw [syntheticY_linearModel_eq hk]
      rw [hQ_j]
      exact (hV_law j).sphereDirection_orthogonalProjectionOnto_linearModel X_sub e hμ hc_pos
  · intro ⟨_, hLawQ⟩
    by_contra hμ
    let j₀ : Fin k := ⟨0, hk⟩
    let u : X_subᗮ := X_subᗮ.orthogonalProjectionOnto μ
    have hu_ne : u ≠ 0 := by
      intro h0
      have hstar : X_subᗮ.starProjection μ = 0 := by
        rw [Submodule.starProjection_apply]; exact congrArg Subtype.val h0
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at hstar
      exact hμ hstar
    let A : Set (Metric.sphere (0 : X_subᗮ) 1) := {q | 0 < ⟪(q : X_subᗮ), u⟫}
    have hA_meas : MeasurableSet A :=
      (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
    have hsph_le : (uniformSphereMeasure X_subᗮ).real A ≤ 1 / 2 := by
      let negIso : X_subᗮ ≃ₗᵢ[ℝ] X_subᗮ := LinearIsometryEquiv.neg ℝ
      let g : Metric.sphere (0 : X_subᗮ) 1 → Metric.sphere (0 : X_subᗮ) 1 :=
        Subtype.map negIso fun x hx ↦ by simpa using hx
      have hg_meas : Measurable g := negIso.continuous.measurable.subtype_map _
      have hg_map : (uniformSphereMeasure X_subᗮ).map g = uniformSphereMeasure X_subᗮ :=
        negIso.map_uniformSphereMeasure
      have hpre : g ⁻¹' A = {q : Metric.sphere (0 : X_subᗮ) 1 | ⟪(q : X_subᗮ), u⟫ < 0} := by
        ext q
        simp only [mem_preimage, A, Set.mem_ofPred_eq, g, negIso, LinearIsometryEquiv.coe_neg]
        change 0 < ⟪-(q : X_subᗮ), u⟫ ↔ ⟪(q : X_subᗮ), u⟫ < 0
        rw [inner_neg_left, neg_pos]
      have hdisj : Disjoint A (g ⁻¹' A) := Set.disjoint_left.mpr fun q h1 h2 ↦ by
        simp only [A, Set.mem_ofPred_eq] at h1
        rw [hpre] at h2; simp only [Set.mem_ofPred_eq] at h2; linarith
      have heq_m : (uniformSphereMeasure X_subᗮ).real A =
          (uniformSphereMeasure X_subᗮ).real (g ⁻¹' A) := by
        rw [← map_measureReal_apply hg_meas hA_meas, hg_map]
      have hsum_le : (uniformSphereMeasure X_subᗮ).real A +
          (uniformSphereMeasure X_subᗮ).real (g ⁻¹' A) ≤ 1 := by
        rw [← measureReal_union hdisj (hg_meas hA_meas)]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      linarith
    have hP_le : P.real (syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e j₀ ⁻¹' A) ≤ 1 / 2 := by
      rw [measureReal_def,
        ← Measure.map_apply_of_aemeasurable (hLawQ j₀).aemeasurable hA_meas,
        (hLawQ j₀).map_eq, ← measureReal_def]
      exact hsph_le
    let G : Ω → ℝ := fun ω ↦ ⟪X_subᗮ.orthogonalProjectionOnto (syntheticGaussian k U W j₀ ω), u⟫
    have hG_law : HasLaw G (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg ‖u‖⟩) P :=
      (HasLaw.mk (by fun_prop) (map_inner_stdGaussian u)).fun_comp
        ((hV_law j₀).orthogonalProjectionOnto_stdGaussian X_subᗮ)
    let a : ℝ := -((√(k : ℝ) * σ)⁻¹ * ‖u‖ ^ 2)
    have ha_neg : a < 0 := by
      have : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      dsimp only [a]; exact neg_lt_zero.mpr (by positivity)
    have hv_ne : (⟨‖u‖ ^ 2, sq_nonneg ‖u‖⟩ : ℝ≥0) ≠ 0 := by
      intro h0
      have : ‖u‖ ^ 2 = 0 := congrArg NNReal.toReal h0
      exact hu_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
    have hP_gt : 1 / 2 < P.real (G ⁻¹' Ioi a) := by
      rw [measureReal_def,
        ← Measure.map_apply_of_aemeasurable hG_law.aemeasurable measurableSet_Ioi,
        hG_law.map_eq, ← measureReal_def]
      exact one_half_lt_gaussianReal_Ioi_of_neg hv_ne ha_neg
    have hsub : G ⁻¹' Ioi a ⊆ syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e j₀ ⁻¹' A := by
      intro ω hω
      simp only [mem_preimage, mem_Ioi, G, a] at hω
      have hpos_in : 0 < ⟪u + (√(k : ℝ) * σ) •
          X_subᗮ.orthogonalProjectionOnto (syntheticGaussian k U W j₀ ω), u⟫ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hmul := mul_lt_mul_of_pos_left hω hc_pos
        have hcancel : (√(k : ℝ) * σ) * -((√(k : ℝ) * σ)⁻¹ * ‖u‖ ^ 2) = -(‖u‖ ^ 2) := by
          field_simp [hc_pos.ne']
        linarith
      have hne0 : u + (√(k : ℝ) * σ) •
          X_subᗮ.orthogonalProjectionOnto (syntheticGaussian k U W j₀ ω) ≠ 0 := fun h0 ↦ by
        rw [h0, inner_zero_left] at hpos_in; exact lt_irrefl 0 hpos_in
      simp only [mem_preimage, A, Set.mem_ofPred_eq, syntheticQ_apply, syntheticY_linearModel_eq hk,
        map_add, map_smul]
      change 0 < ⟪(TauCeti.sphereDirection e (u + (√(k : ℝ) * σ) •
        X_subᗮ.orthogonalProjectionOnto (syntheticGaussian k U W j₀ ω)) : X_subᗮ), u⟫
      rw [TauCeti.coe_sphereDirection_of_ne_zero e hne0, NormedSpace.normalize,
        real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne0)) hpos_in
    have hP_ge : P.real (G ⁻¹' Ioi a) ≤
        P.real (syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e j₀ ⁻¹' A) := measureReal_mono hsub
    linarith

/-! ### Pairwise cosine angles, disjoint-pair independence, and overlapping non-independence -/

/-- Exact count `m = k * (k - 1) / 2` of ordered cosine pairs `i < j` among `k` replicates. -/
theorem card_orderedPairs (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k * (k - 1) / 2 := by
  let e : {p : Fin k × Fin k // p.1 < p.2} ≃ Σ j : Fin k, Fin j.1 :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩
      invFun := fun ⟨j, i⟩ ↦ ⟨(⟨i.1, lt_trans i.2 j.2⟩, j), i.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) k, Finset.sum_range_id]

/-- Under `μ ∈ X_sub` and `finrank ℝ X_sub + 2 ≤ n`, every ordered synthetic-replicate pair
`p : {p : Fin k × Fin k // p.1 < p.2}` has cosine angle `⟪Q̃_{p.1}, Q̃_{p.2}⟫` following
`fisherCosineMeasure (n - finrank ℝ X_sub)` and `uniformMeasure 0 1` PIT. -/
theorem hasLaw_syntheticQ_cosine_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (X_sub : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hd : Module.finrank ℝ X_sub + 2 ≤ n)
    (e : Metric.sphere (0 : X_subᗮ) 1) {k : ℕ} {U : Ω → EuclideanSpace ℝ (Fin n)}
    {W : Fin k → Ω → EuclideanSpace ℝ (Fin n)} (hIndep : iIndepFun (Option.elim' U W) P)
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ X_sub) {σ : ℝ} (hσ : 0 < σ)
    (p : {p : Fin k × Fin k // p.1 < p.2}) :
    let Qsyn := syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e
    let Z := fun ω ↦ ⟪(Qsyn p.1.1 ω : X_subᗮ), (Qsyn p.1.2 ω : X_subᗮ)⟫
    HasLaw Z (fisherCosineMeasure (n - Module.finrank ℝ X_sub)) P ∧
      HasLaw (fun ω ↦ cdf (P.map Z) (Z ω)) (uniformMeasure 0 1) P := by
  intro Qsyn Z
  have hk : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.2.2
  obtain ⟨hIndepQ, hLawQ⟩ := (mem_covSubspace_iff_iIndepFun_syntheticQ X_sub e hk hIndep hU hW μ
    hσ).mp hμ
  exact ⟨hasLaw_inner_orthogonal_uniformSphereMeasure X_sub hd (hIndepQ.indepFun p.2.ne)
      (hLawQ p.1.1) (hLawQ p.1.2),
    hasLaw_cdf_inner_orthogonal_uniformMeasure X_sub hd (hIndepQ.indepFun p.2.ne)
      (hLawQ p.1.1) (hLawQ p.1.2)⟩

/-- **Disjoint-pair independence**: cosine angles formed by pairwise vertex-disjoint pairs of
mutually independent unit-sphere vectors are mutually independent. -/
theorem iIndepFun_disjointPairs_cosine {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} {Q : Fin k → Ω → Metric.sphere (0 : E) 1}
    (hQ_indep : iIndepFun Q P) (hQ_meas : ∀ j, AEMeasurable (Q j) P)
    {ι : Type*} (pairs : ι → {p : Fin k × Fin k // p.1 < p.2})
    (hdisj : ∀ a b, a ≠ b →
      Disjoint ({(pairs a).1.1, (pairs a).1.2} : Set (Fin k))
        {(pairs b).1.1, (pairs b).1.2}) :
    iIndepFun (fun a ω ↦ ⟪(Q (pairs a).1.1 ω : E), (Q (pairs a).1.2 ω : E)⟫) P := by
  classical
  have _ : IsProbabilityMeasure P := hQ_indep.isProbabilityMeasure
  let Q' : Fin k → Ω → Metric.sphere (0 : E) 1 := fun j ↦ (hQ_meas j).mk (Q j)
  have hQ'_meas : ∀ j, Measurable (Q' j) := fun j ↦ (hQ_meas j).measurable_mk
  have hQ'_indep : iIndepFun Q' P := hQ_indep.congr fun j ↦ (hQ_meas j).ae_eq_mk
  let A : ι → Finset (Fin k) := fun a ↦ {(pairs a).1.1, (pairs a).1.2}
  have hA_disj : ∀ a b, a ≠ b → Disjoint (A a) (A b) := fun a b hab ↦
    Finset.disjoint_coe.mp (by
      simpa only [A, Finset.coe_insert, Finset.coe_singleton] using hdisj a b hab)
  let Z' : ι → Ω → ℝ := fun a ω ↦ ⟪(Q' (pairs a).1.1 ω : E), (Q' (pairs a).1.2 ω : E)⟫
  have hZ'_indep : iIndepFun Z' P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert ha,
        ← ih (fun q hq ↦ hsets q (Finset.mem_insert_of_mem hq))]
      let B : Finset (Fin k) := S.biUnion A
      have hAB : Disjoint (A a) B := Finset.disjoint_left.mpr fun v hva hvB ↦ by
        rcases Finset.mem_biUnion.mp hvB with ⟨q, hq, hvq⟩
        exact Finset.disjoint_left.mp (hA_disj a q (fun hqa ↦ ha (hqa ▸ hq))) hva hvq
      have htuple := hQ'_indep.indepFun_finset (A a) B hAB hQ'_meas
      let φ : (A a → Metric.sphere (0 : E) 1) → ℝ := fun x ↦
        ⟪(x ⟨(pairs a).1.1, Finset.mem_insert_self _ _⟩ : E),
          (x ⟨(pairs a).1.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ : E)⟫
      have hφ_meas : Measurable φ :=
        (continuous_subtype_val.comp (continuous_apply _)).inner
          (continuous_subtype_val.comp (continuous_apply _)) |>.measurable
      let ψ : ∀ q ∈ S, (B → Metric.sphere (0 : E) 1) → ℝ := fun q hq y ↦
        ⟪(y ⟨(pairs q).1.1, Finset.subset_biUnion_of_mem A hq (Finset.mem_insert_self _ _)⟩ : E),
          (y ⟨(pairs q).1.2, Finset.subset_biUnion_of_mem A hq
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩ : E)⟫
      have hψ_meas : ∀ q (hq : q ∈ S), Measurable (ψ q hq) := fun q hq ↦
        (continuous_subtype_val.comp (continuous_apply _)).inner
          (continuous_subtype_val.comp (continuous_apply _)) |>.measurable
      let C : Set (B → Metric.sphere (0 : E) 1) := ⋂ (q : S), ψ q.1 q.2 ⁻¹' sets q.1
      have hC_meas : MeasurableSet C := MeasurableSet.iInter fun q ↦
        (hψ_meas q.1 q.2) (hsets q.1 (Finset.mem_insert_of_mem q.2))
      have hleft_eq : Z' a ⁻¹' sets a =
          (fun ω (i : A a) ↦ Q' i.1 ω) ⁻¹' (φ ⁻¹' sets a) := rfl
      have hright_eq : (⋂ q ∈ S, Z' q ⁻¹' sets q) =
          (fun ω (j : B) ↦ Q' j.1 ω) ⁻¹' C := by
        ext ω; simp [C, Z', ψ]
      rw [hleft_eq, hright_eq]
      exact htuple.measure_inter_preimage_eq_mul _ _
        (hφ_meas (hsets a (Finset.mem_insert_self a S))) hC_meas
  refine hZ'_indep.congr fun a ↦ ?_
  filter_upwards [(hQ_meas (pairs a).1.1).ae_eq_mk,
    (hQ_meas (pairs a).1.2).ae_eq_mk] with ω h1 h2
  simp [Z', Q', h1, h2]

/-- Probability integral transforms of pairwise vertex-disjoint cosine angles are mutually
independent. -/
theorem iIndepFun_disjointPairs_cosine_cdf {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} {Q : Fin k → Ω → Metric.sphere (0 : E) 1}
    (hQ_indep : iIndepFun Q P) (hQ_meas : ∀ j, AEMeasurable (Q j) P)
    {ι : Type*} (pairs : ι → {p : Fin k × Fin k // p.1 < p.2})
    (hdisj : ∀ a b, a ≠ b →
      Disjoint ({(pairs a).1.1, (pairs a).1.2} : Set (Fin k))
        {(pairs b).1.1, (pairs b).1.2}) :
    let Z := fun a ω ↦ ⟪(Q (pairs a).1.1 ω : E), (Q (pairs a).1.2 ω : E)⟫
    iIndepFun (fun a ω ↦ cdf (P.map (Z a)) (Z a ω)) P := by
  intro Z
  exact (iIndepFun_disjointPairs_cosine hQ_indep hQ_meas pairs hdisj).comp
    (fun a z ↦ cdf (P.map (Z a)) z) (fun a ↦ (monotone_cdf _).measurable)

/-- Disjoint-pair independence for the synthetic spherical replicates `Q̃` under `μ ∈ X_sub`. -/
theorem iIndepFun_disjointPairs_syntheticQ_cosine {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (X_sub : Submodule ℝ E)
    (e : Metric.sphere (0 : X_subᗮ) 1) {k : ℕ} (hk : 1 ≤ k) {U : Ω → E} {W : Fin k → Ω → E}
    (hIndep : iIndepFun (Option.elim' U W) P) (hU : HasLaw U (stdGaussian E) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian E) P) {μ : E} (hμ : μ ∈ X_sub) {σ : ℝ} (hσ : 0 < σ)
    {ι : Type*} (pairs : ι → {p : Fin k × Fin k // p.1 < p.2})
    (hdisj : ∀ a b, a ≠ b →
      Disjoint ({(pairs a).1.1, (pairs a).1.2} : Set (Fin k))
        {(pairs b).1.1, (pairs b).1.2}) :
    let Qsyn := syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e
    let Z := fun a ω ↦ ⟪(Qsyn (pairs a).1.1 ω : X_subᗮ), (Qsyn (pairs a).1.2 ω : X_subᗮ)⟫
    iIndepFun Z P ∧ iIndepFun (fun a ω ↦ cdf (P.map (Z a)) (Z a ω)) P := by
  intro Qsyn Z
  obtain ⟨hIndepQ, hLawQ⟩ := (mem_covSubspace_iff_iIndepFun_syntheticQ X_sub e hk hIndep hU hW μ
    hσ).mp hμ
  exact ⟨iIndepFun_disjointPairs_cosine hIndepQ (fun j ↦ (hLawQ j).aemeasurable) pairs hdisj,
    iIndepFun_disjointPairs_cosine_cdf hIndepQ (fun j ↦ (hLawQ j).aemeasurable) pairs hdisj⟩

private lemma measurable_fisherCosinePDFReal (p : ℕ) : Measurable (fisherCosinePDFReal p) := by
  rw [fisherCosinePDFReal_def]
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

private lemma fisherCosinePDFReal_pos_of_mem {p : ℕ} (hp : 2 ≤ p) {z : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1) : 0 < fisherCosinePDFReal p z := by
  rw [fisherCosinePDFReal_of_mem p hz]
  have hp0 : (0 : ℝ) < (p : ℝ) / 2 := div_pos (by exact_mod_cast lt_of_lt_of_le zero_lt_two hp)
    two_pos
  have hp1 : (0 : ℝ) < ((p : ℝ) - 1) / 2 :=
    div_pos (sub_pos.mpr (by exact_mod_cast lt_of_lt_of_le one_lt_two hp)) two_pos
  have hz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  exact mul_pos (div_pos (Real.Gamma_pos_of_pos hp0)
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos hp1)))
    (Real.rpow_pos_of_pos hz2 _)

private lemma fisherCosineMeasure_Ioo_ne_zero {p : ℕ} (hp : 2 ≤ p) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : fisherCosineMeasure p (Ioo a b) ≠ 0 := by
  intro h0
  rw [fisherCosineMeasure_def, withDensity_apply _ measurableSet_Ioo,
    lintegral_eq_zero_iff (measurable_fisherCosinePDFReal p).ennreal_ofReal] at h0
  have hmem : ∀ᵐ z ∂(volume.restrict (Ioo a b)), z ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hzero : ∀ᵐ z ∂(volume.restrict (Ioo a b)), False := by
    filter_upwards [h0, hmem] with z hz hzm
    have hz1 : z ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_lt ha hzm.1, lt_of_lt_of_le hzm.2 hb⟩
    have hpos : 0 < ENNReal.ofReal (fisherCosinePDFReal p z) :=
      ENNReal.ofReal_pos.mpr (fisherCosinePDFReal_pos_of_mem hp hz1)
    exact hpos.ne' hz
  have hvol0 : volume (Ioo a b) = 0 := by
    rw [← Measure.restrict_apply_univ (Ioo a b)]
    simpa using ae_iff.mp hzero
  have hvol_pos : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  exact hvol_pos hvol0

private lemma inner_ge_one_half_of_seven_eighths {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : 7 / 8 ≤ ⟪u, v⟫) (huw : 7 / 8 ≤ ⟪u, w⟫) : 1 / 2 ≤ ⟪v, w⟫ := by
  have huv_sq : ‖u - v‖ ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [norm_sub_sq_real, hu, hv]; linarith
  have huw_sq : ‖u - w‖ ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [norm_sub_sq_real, hu, hw]; linarith
  have huv_norm : ‖u - v‖ ≤ 1 / 2 :=
    nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simpa [sq] using huv_sq)
  have huw_norm : ‖u - w‖ ≤ 1 / 2 :=
    nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simpa [sq] using huw_sq)
  have hvw_norm : ‖v - w‖ ≤ 1 := by
    calc ‖v - w‖ = ‖(v - u) + (u - w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v - u‖ + ‖u - w‖ := norm_add_le _ _
      _ = ‖u - v‖ + ‖u - w‖ := by rw [norm_sub_rev]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add huv_norm huw_norm
      _ = 1 := by norm_num
  have hvw_sq : ‖v - w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v - w)]
  rw [norm_sub_sq_real, hv, hw] at hvw_sq
  linarith

/-- **Overlapping-pair non-independence (`exampleBRT`, `inducedRepl20261115.tex:676`)**: for `k ≥ 3`
independent unit-sphere vectors in dimension `finrank ℝ E ≥ 2`, the three-cycle cosine angles
`(Z₀₁, Z₀₂, Z₁₂)` are not mutually independent
(`¬ iIndepFun ![⟪Q₀, Q₁⟫, ⟪Q₀, Q₂⟫, ⟪Q₁, Q₂⟫] P`). -/
theorem not_iIndepFun_triangle_cosines {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E) {k : ℕ} (hk : 3 ≤ k)
    {Q : Fin k → Ω → Metric.sphere (0 : E) 1} (hQ_indep : iIndepFun Q P)
    (hQ_law : ∀ j, HasLaw (Q j) (uniformSphereMeasure E) P) :
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    let i₂ : Fin k := ⟨2, by omega⟩
    ¬ iIndepFun ![fun ω ↦ ⟪(Q i₀ ω : E), (Q i₁ ω : E)⟫,
      fun ω ↦ ⟪(Q i₀ ω : E), (Q i₂ ω : E)⟫,
      fun ω ↦ ⟪(Q i₁ ω : E), (Q i₂ ω : E)⟫] P := by
  intro i₀ i₁ i₂ hInd
  let Z : Fin 3 → Ω → ℝ := ![fun ω ↦ ⟪(Q i₀ ω : E), (Q i₁ ω : E)⟫,
    fun ω ↦ ⟪(Q i₀ ω : E), (Q i₂ ω : E)⟫, fun ω ↦ ⟪(Q i₁ ω : E), (Q i₂ ω : E)⟫]
  let sets : Fin 3 → Set ℝ := ![Ici (7 / 8 : ℝ), Ici (7 / 8 : ℝ), Iio (1 / 2 : ℝ)]
  have hsets : ∀ a ∈ (Finset.univ : Finset (Fin 3)), MeasurableSet (sets a) := fun a _ ↦ by
    fin_cases a
    · exact measurableSet_Ici
    · exact measurableSet_Ici
    · exact measurableSet_Iio
  have hempty : (⋂ a ∈ (Finset.univ : Finset (Fin 3)), Z a ⁻¹' sets a) = ∅ := by
    ext ω; simp only [Finset.mem_univ, iInter_true, mem_iInter, mem_preimage, mem_empty_iff_false,
      iff_false]
    intro hω
    have h01 : 7 / 8 ≤ ⟪(Q i₀ ω : E), (Q i₁ ω : E)⟫ := by simpa [Z, sets] using hω 0
    have h02 : 7 / 8 ≤ ⟪(Q i₀ ω : E), (Q i₂ ω : E)⟫ := by simpa [Z, sets] using hω 1
    have h12 : ⟪(Q i₁ ω : E), (Q i₂ ω : E)⟫ < 1 / 2 := by simpa [Z, sets] using hω 2
    have hge := inner_ge_one_half_of_seven_eighths
      (mem_sphere_zero_iff_norm.mp (Q i₀ ω).2)
      (mem_sphere_zero_iff_norm.mp (Q i₁ ω).2)
      (mem_sphere_zero_iff_norm.mp (Q i₂ ω).2) h01 h02
    linarith
  have hmul : P (⋂ a ∈ (Finset.univ : Finset (Fin 3)), Z a ⁻¹' sets a) =
      ∏ a ∈ (Finset.univ : Finset (Fin 3)), P (Z a ⁻¹' sets a) :=
    hInd.measure_inter_preimage_eq_mul Finset.univ hsets
  rw [hempty, measure_empty] at hmul
  have h01_law : HasLaw (Z 0) (fisherCosineMeasure (Module.finrank ℝ E)) P :=
    hasLaw_inner_indep_uniformSphereMeasure hd
      (hQ_indep.indepFun (by simp [i₀, i₁])) (hQ_law i₀) (hQ_law i₁)
  have h02_law : HasLaw (Z 1) (fisherCosineMeasure (Module.finrank ℝ E)) P :=
    hasLaw_inner_indep_uniformSphereMeasure hd
      (hQ_indep.indepFun (by simp [i₀, i₂])) (hQ_law i₀) (hQ_law i₂)
  have h12_law : HasLaw (Z 2) (fisherCosineMeasure (Module.finrank ℝ E)) P :=
    hasLaw_inner_indep_uniformSphereMeasure hd
      (hQ_indep.indepFun (by simp [i₁, i₂])) (hQ_law i₁) (hQ_law i₂)
  have hpos0 : P (Z 0 ⁻¹' sets 0) ≠ 0 := by
    have hsub : Ioo (7 / 8 : ℝ) 1 ⊆ sets 0 := fun x hx ↦ hx.1.le
    have hm : fisherCosineMeasure (Module.finrank ℝ E) (Ioo (7 / 8 : ℝ) 1) ≤
        P (Z 0 ⁻¹' sets 0) := by
      rw [← Measure.map_apply_of_aemeasurable h01_law.aemeasurable
        (hsets 0 (Finset.mem_univ _)), h01_law.map_eq]
      exact measure_mono hsub
    intro h0; rw [h0, nonpos_iff_eq_zero] at hm
    exact fisherCosineMeasure_Ioo_ne_zero hd (by norm_num) (by norm_num) le_rfl hm
  have hpos1 : P (Z 1 ⁻¹' sets 1) ≠ 0 := by
    have hsub : Ioo (7 / 8 : ℝ) 1 ⊆ sets 1 := fun x hx ↦ hx.1.le
    have hm : fisherCosineMeasure (Module.finrank ℝ E) (Ioo (7 / 8 : ℝ) 1) ≤
        P (Z 1 ⁻¹' sets 1) := by
      rw [← Measure.map_apply_of_aemeasurable h02_law.aemeasurable
        (hsets 1 (Finset.mem_univ _)), h02_law.map_eq]
      exact measure_mono hsub
    intro h0; rw [h0, nonpos_iff_eq_zero] at hm
    exact fisherCosineMeasure_Ioo_ne_zero hd (by norm_num) (by norm_num) le_rfl hm
  have hpos2 : P (Z 2 ⁻¹' sets 2) ≠ 0 := by
    have hsub : Ioo (-1 : ℝ) (1 / 2 : ℝ) ⊆ sets 2 := fun x hx ↦ hx.2
    have hm : fisherCosineMeasure (Module.finrank ℝ E) (Ioo (-1 : ℝ) (1 / 2 : ℝ)) ≤
        P (Z 2 ⁻¹' sets 2) := by
      rw [← Measure.map_apply_of_aemeasurable h12_law.aemeasurable
        (hsets 2 (Finset.mem_univ _)), h12_law.map_eq]
      exact measure_mono hsub
    intro h0; rw [h0, nonpos_iff_eq_zero] at hm
    exact fisherCosineMeasure_Ioo_ne_zero hd le_rfl (by norm_num) (by norm_num) hm
  rw [Fin.prod_univ_three] at hmul
  rcases mul_eq_zero.mp hmul.symm with h0 | h12
  · rcases mul_eq_zero.mp h0 with h | h
    · exact hpos0 h
    · exact hpos1 h
  · exact hpos2 h12

/-- Non-independence of three-cycle cosine angles for `k ≥ 3` synthetic replicates `Q̃` when
`finrank ℝ X_sub + 2 ≤ n` and `μ ∈ X_sub`. -/
theorem not_iIndepFun_triangle_syntheticQ_cosines {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (X_sub : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hd : Module.finrank ℝ X_sub + 2 ≤ n)
    (e : Metric.sphere (0 : X_subᗮ) 1) {k : ℕ} (hk : 3 ≤ k)
    {U : Ω → EuclideanSpace ℝ (Fin n)} {W : Fin k → Ω → EuclideanSpace ℝ (Fin n)}
    (hIndep : iIndepFun (Option.elim' U W) P)
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ X_sub) {σ : ℝ} (hσ : 0 < σ) :
    let Qsyn := syntheticQ k σ (fun ω ↦ μ + σ • U ω) W e
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    let i₂ : Fin k := ⟨2, by omega⟩
    ¬ iIndepFun ![fun ω ↦ ⟪(Qsyn i₀ ω : X_subᗮ), (Qsyn i₁ ω : X_subᗮ)⟫,
      fun ω ↦ ⟪(Qsyn i₀ ω : X_subᗮ), (Qsyn i₂ ω : X_subᗮ)⟫,
      fun ω ↦ ⟪(Qsyn i₁ ω : X_subᗮ), (Qsyn i₂ ω : X_subᗮ)⟫] P := by
  intro Qsyn i₀ i₁ i₂
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hIndepQ, hLawQ⟩ := (mem_covSubspace_iff_iIndepFun_syntheticQ X_sub e hk1 hIndep hU hW μ
    hσ).mp hμ
  have hdim : 2 ≤ Module.finrank ℝ X_subᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal X_sub
    rw [finrank_euclideanSpace, Fintype.card_fin] at h; omega
  exact not_iIndepFun_triangle_cosines hdim hk hIndepQ hLawQ

end Papers.arxiv_2603_27718
