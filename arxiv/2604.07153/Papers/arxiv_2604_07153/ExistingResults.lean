module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07153.Spectral
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

/-!
# Existing Concentration and Operator Perturbation Results (Appendix E)

Formalizes under standard Lean axioms the canonical product-sample and two-sample probability
measures, Hoeffding's inequality and its self-normalized Rademacher and balanced-difference
symmetrization corollaries, McDiarmid's bounded-differences inequalities (both on product measures
and via independent random variables), Gretton's exponential concentration bound for the empirical
MMD under `H₀`, Zwald–Blanchard / Shawe-Taylor–Cristianini's concentration inequality for the
non-centered empirical covariance operator, and the infinite-dimensional Hilbert–Schmidt operator
perturbation bounds (Hoffman–Wielandt inequality, Zwald–Blanchard eigenvector-to-projector norm
bound, and the rank-one spectral projector perturbation theorem).

## Main declarations

* `Papers.arxiv_2604_07153.sampleMeasure`, `Papers.arxiv_2604_07153.twoSampleMeasure`,
  `Papers.arxiv_2604_07153.twoSampleMeasure_map_eq`
* `Papers.arxiv_2604_07153.mcdiarmid_twoSample_upper`,
  `Papers.arxiv_2604_07153.mcdiarmid_twoSample_lower`
* `Papers.arxiv_2604_07153.hoeffding_inequality`,
  `Papers.arxiv_2604_07153.rademacher_selfNormalized_tail`,
  `Papers.arxiv_2604_07153.balanced_selfNormalized_tail`,
  `Papers.arxiv_2604_07153.balanced_selfNormalized_abs_tail`
* `Papers.arxiv_2604_07153.mcdiarmid_upper_tail`,
  `Papers.arxiv_2604_07153.mcdiarmid_lower_tail`
* `Papers.arxiv_2604_07153.integral_norm_empiricalAvg_sub_sq_le`,
  `Papers.arxiv_2604_07153.gretton_mmd_concentration`,
  `Papers.arxiv_2604_07153.gretton_mmd_balanced_tail`
* `Papers.arxiv_2604_07153.zwald_blanchard_nonCentered_covOp_tail`
* `Papers.arxiv_2604_07153.hoffman_wielandt_hs`,
  `Papers.arxiv_2604_07153.eigenvector_norm_le_projector_hs_norm`,
  `Papers.arxiv_2604_07153.zwald_blanchard_projector_perturbation`

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Appendix E
  (lines 1313–1404): `\label{Hoeffding_inequality}`,
  `\label{Hoffmann_inequality}`.

## Formalization notes

* None.
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. Canonical Product-Sample Measures, Transport, and Two-Sample McDiarmid -/

section ProductSamples

/-- Canonical i.i.d. `n`-sample product measure `P^{⊗ n}` on `Fin n → Z`. -/
noncomputable def sampleMeasure {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (n : ℕ) :
    Measure (Fin n → Z) :=
  Measure.pi fun _ : Fin n ↦ P

/-- Definitional unfolding of `sampleMeasure`. -/
theorem sampleMeasure_def {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (n : ℕ) :
    sampleMeasure P n = Measure.pi fun _ : Fin n ↦ P := by rfl

/-- `sampleMeasure P n` is a probability measure whenever `P` is a probability measure. -/
instance isProbabilityMeasure_sampleMeasure {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] (n : ℕ) : IsProbabilityMeasure (sampleMeasure P n) := by
  rw [sampleMeasure_def]
  infer_instance

/-- Canonical independent two-sample product measure `P_X^{⊗ n_X} ⊗ P_Y^{⊗ n_Y}` on
`(Fin n_X → Z) × (Fin n_Y → Z)`. -/
noncomputable def twoSampleMeasure {Z : Type*} [MeasurableSpace Z] (P_X P_Y : Measure Z)
    (n_X n_Y : ℕ) : Measure ((Fin n_X → Z) × (Fin n_Y → Z)) :=
  (sampleMeasure P_X n_X).prod (sampleMeasure P_Y n_Y)

/-- Definitional unfolding of `twoSampleMeasure`. -/
theorem twoSampleMeasure_def {Z : Type*} [MeasurableSpace Z] (P_X P_Y : Measure Z)
    (n_X n_Y : ℕ) :
    twoSampleMeasure P_X P_Y n_X n_Y = (sampleMeasure P_X n_X).prod (sampleMeasure P_Y n_Y) := by
  rfl

/-- `twoSampleMeasure P_X P_Y n_X n_Y` is a probability measure whenever `P_X` and `P_Y` are. -/
instance isProbabilityMeasure_twoSampleMeasure {Z : Type*} [MeasurableSpace Z]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    (n_X n_Y : ℕ) : IsProbabilityMeasure (twoSampleMeasure P_X P_Y n_X n_Y) := by
  rw [twoSampleMeasure_def]
  infer_instance

/-- Law transport for two independent samples `(X, Y)` defined on an ambient probability space
`(Ω, μ)`: the pushforward law of `(X, Y)` equals `twoSampleMeasure P_X P_Y n_X n_Y`. -/
theorem twoSampleMeasure_map_eq {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P_X P_Y : Measure Z} {n_X n_Y : ℕ}
    {X : Fin n_X → Ω → Z} {Y : Fin n_Y → Ω → Z}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hPX : ∀ i, μ.map (X i) = P_X) (hPY : ∀ j, μ.map (Y j) = P_Y)
    (hindep : iIndepFun (Sum.elim X Y) μ) :
    μ.map (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) = twoSampleMeasure P_X P_Y n_X n_Y := by
  let e : (Fin n_X ⊕ Fin n_Y → Z) ≃ᵐ (Fin n_X → Z) × (Fin n_Y → Z) :=
    MeasurableEquiv.sumPiEquivProdPi fun _ ↦ Z
  let ν : Fin n_X ⊕ Fin n_Y → Measure Z := fun k ↦ μ.map (Sum.elim X Y k)
  have hmeas_sum : ∀ k : Fin n_X ⊕ Fin n_Y, Measurable (Sum.elim X Y k) := by
    rintro (i | j)
    · exact hX i
    · exact hY j
  have : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ inferInstance
  have hcomp : (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) =
      ⇑e ∘ (fun ω k ↦ Sum.elim X Y k ω) := by
    ext ω i <;> rfl
  rw [hcomp, ← Measure.map_map e.measurable (Measurable.of_eval hmeas_sum),
    hindep.map_fun_eq_pi_map fun k ↦ (hmeas_sum k).aemeasurable]
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin n_X ⊕ Fin n_Y ↦ Z) ν
  rw [hmp.map_eq, twoSampleMeasure_def, sampleMeasure_def, sampleMeasure_def]
  have h1 : (fun i : Fin n_X ↦ ν (.inl i)) = fun _ ↦ P_X := funext fun i ↦ hPX i
  have h2 : (fun j : Fin n_Y ↦ ν (.inr j)) = fun _ ↦ P_Y := funext fun j ↦ hPY j
  rw [h1, h2]

private lemma sumPi_hasBoundedDifferences {Z : Type*} {n_X n_Y : ℕ}
    {f : (Fin n_X → Z) × (Fin n_Y → Z) → ℝ} {c_X c_Y : ℝ}
    (hfX : ∀ (i : Fin n_X) (x x' : Fin n_X → Z) (y : Fin n_Y → Z),
      (∀ j, j ≠ i → x j = x' j) → |f (x, y) - f (x', y)| ≤ c_X)
    (hfY : ∀ (j : Fin n_Y) (x : Fin n_X → Z) (y y' : Fin n_Y → Z),
      (∀ l, l ≠ j → y l = y' l) → |f (x, y) - f (x, y')| ≤ c_Y) :
    HasBoundedDifferences
      (fun z : Fin n_X ⊕ Fin n_Y → Z ↦ f (fun i ↦ z (.inl i), fun j ↦ z (.inr j)))
      (Sum.elim (fun _ ↦ c_X) (fun _ ↦ c_Y)) := by
  rw [hasBoundedDifferences_iff]
  rintro (i | j) z z' hzz'
  · have hy : (fun l ↦ z (.inr l)) = (fun l ↦ z' (.inr l)) :=
      funext fun l ↦ hzz' (.inr l) (by simp)
    rw [Sum.elim_inl, hy]
    exact hfX i (fun a ↦ z (.inl a)) (fun a ↦ z' (.inl a)) (fun l ↦ z' (.inr l))
      fun a ha ↦ hzz' (.inl a) (by simpa using ha)
  · have hx : (fun a ↦ z (.inl a)) = (fun a ↦ z' (.inl a)) :=
      funext fun a ↦ hzz' (.inl a) (by simp)
    rw [Sum.elim_inr, hx]
    exact hfY j (fun a ↦ z' (.inl a)) (fun l ↦ z (.inr l)) (fun l ↦ z' (.inr l))
      fun l hl ↦ hzz' (.inr l) (by simpa using hl)

/-- One-sided upper McDiarmid concentration bound on `twoSampleMeasure P_X P_Y n_X n_Y`. -/
theorem mcdiarmid_twoSample_upper {Z : Type*} [MeasurableSpace Z] (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {n_X n_Y : ℕ}
    {f : (Fin n_X → Z) × (Fin n_Y → Z) → ℝ} (hf : Measurable f) {c_X c_Y : ℝ}
    (hfX : ∀ (i : Fin n_X) (x x' : Fin n_X → Z) (y : Fin n_Y → Z),
      (∀ j, j ≠ i → x j = x' j) → |f (x, y) - f (x', y)| ≤ c_X)
    (hfY : ∀ (j : Fin n_Y) (x : Fin n_X → Z) (y y' : Fin n_Y → Z),
      (∀ l, l ≠ j → y l = y' l) → |f (x, y) - f (x, y')| ≤ c_Y)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (twoSampleMeasure P_X P_Y n_X n_Y).real
        {p | ε ≤ f p - ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y} ≤
      Real.exp (-2 * ε ^ 2 / ((n_X : ℝ) * c_X ^ 2 + (n_Y : ℝ) * c_Y ^ 2)) := by
  let μsum : Fin n_X ⊕ Fin n_Y → Measure Z := Sum.elim (fun _ ↦ P_X) (fun _ ↦ P_Y)
  have : ∀ k, IsProbabilityMeasure (μsum k) := by
    rintro (i | j) <;> dsimp [μsum] <;> infer_instance
  let e : (Fin n_X ⊕ Fin n_Y → Z) ≃ᵐ (Fin n_X → Z) × (Fin n_Y → Z) :=
    MeasurableEquiv.sumPiEquivProdPi fun _ ↦ Z
  have hmp : MeasurePreserving e (Measure.pi μsum) (twoSampleMeasure P_X P_Y n_X n_Y) := by
    simpa [twoSampleMeasure_def, sampleMeasure_def, μsum] using
      measurePreserving_sumPiEquivProdPi (X := fun _ : Fin n_X ⊕ Fin n_Y ↦ Z) μsum
  have hg_meas : Measurable (fun z : Fin n_X ⊕ Fin n_Y → Z ↦ f (e z)) := hf.comp e.measurable
  have hbd := sumPi_hasBoundedDifferences hfX hfY
  have hint_eq : (∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y) =
      ∫ z, f (e z) ∂Measure.pi μsum := (hmp.integral_comp' f).symm
  have hset_meas : MeasurableSet
      {p | ε ≤ f p - ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y} :=
    measurableSet_le measurable_const (hf.sub measurable_const)
  have hmeas_eq : (twoSampleMeasure P_X P_Y n_X n_Y).real
        {p | ε ≤ f p - ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y} =
      (Measure.pi μsum).real {z | ε ≤ f (e z) - ∫ z', f (e z') ∂Measure.pi μsum} := by
    rw [← hint_eq, ← hmp.measureReal_preimage hset_meas.nullMeasurableSet]
    rfl
  rw [hmeas_eq]
  refine (hbd.measureReal_sub_integral_ge_le μsum hg_meas hε).trans_eq ?_
  have hsum : (∑ k : Fin n_X ⊕ Fin n_Y, (Sum.elim (fun _ ↦ c_X) (fun _ ↦ c_Y) k) ^ 2) =
      (n_X : ℝ) * c_X ^ 2 + (n_Y : ℝ) * c_Y ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum]

/-- Strict-inequality upper McDiarmid concentration bound on `twoSampleMeasure P_X P_Y n_X n_Y`. -/
theorem mcdiarmid_twoSample_upper_lt {Z : Type*} [MeasurableSpace Z] (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {n_X n_Y : ℕ}
    {f : (Fin n_X → Z) × (Fin n_Y → Z) → ℝ} (hf : Measurable f) {c_X c_Y : ℝ}
    (hfX : ∀ (i : Fin n_X) (x x' : Fin n_X → Z) (y : Fin n_Y → Z),
      (∀ j, j ≠ i → x j = x' j) → |f (x, y) - f (x', y)| ≤ c_X)
    (hfY : ∀ (j : Fin n_Y) (x : Fin n_X → Z) (y y' : Fin n_Y → Z),
      (∀ l, l ≠ j → y l = y' l) → |f (x, y) - f (x, y')| ≤ c_Y)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (twoSampleMeasure P_X P_Y n_X n_Y).real
        {p | ε < f p - ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y} ≤
      Real.exp (-2 * ε ^ 2 / ((n_X : ℝ) * c_X ^ 2 + (n_Y : ℝ) * c_Y ^ 2)) :=
  (measureReal_mono fun _ hp ↦ Set.mem_ofPred_eq.mpr
    (le_of_lt (Set.mem_ofPred_eq.mp hp))).trans (mcdiarmid_twoSample_upper P_X P_Y hf hfX hfY hε)

/-- One-sided lower McDiarmid concentration bound on `twoSampleMeasure P_X P_Y n_X n_Y`. -/
theorem mcdiarmid_twoSample_lower {Z : Type*} [MeasurableSpace Z] (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {n_X n_Y : ℕ}
    {f : (Fin n_X → Z) × (Fin n_Y → Z) → ℝ} (hf : Measurable f) {c_X c_Y : ℝ}
    (hfX : ∀ (i : Fin n_X) (x x' : Fin n_X → Z) (y : Fin n_Y → Z),
      (∀ j, j ≠ i → x j = x' j) → |f (x, y) - f (x', y)| ≤ c_X)
    (hfY : ∀ (j : Fin n_Y) (x : Fin n_X → Z) (y y' : Fin n_Y → Z),
      (∀ l, l ≠ j → y l = y' l) → |f (x, y) - f (x, y')| ≤ c_Y)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (twoSampleMeasure P_X P_Y n_X n_Y).real
        {p | f p - ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y ≤ -ε} ≤
      Real.exp (-2 * ε ^ 2 / ((n_X : ℝ) * c_X ^ 2 + (n_Y : ℝ) * c_Y ^ 2)) := by
  have hnegX : ∀ (i : Fin n_X) (x x' : Fin n_X → Z) (y : Fin n_Y → Z),
      (∀ j, j ≠ i → x j = x' j) → |-f (x, y) - -f (x', y)| ≤ c_X :=
    fun i x x' y hxx' ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hfX i x x' y hxx'
  have hnegY : ∀ (j : Fin n_Y) (x : Fin n_X → Z) (y y' : Fin n_Y → Z),
      (∀ l, l ≠ j → y l = y' l) → |-f (x, y) - -f (x, y')| ≤ c_Y :=
    fun j x y y' hyy' ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hfY j x y y' hyy'
  have hset : {p : (Fin n_X → Z) × (Fin n_Y → Z) |
        f p - ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y ≤ -ε} =
      {p | ε ≤ -f p - ∫ q, -f q ∂twoSampleMeasure P_X P_Y n_X n_Y} := by
    ext p
    simp only [Set.mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact mcdiarmid_twoSample_upper P_X P_Y hf.neg hnegX hnegY hε

/-- Strict-inequality lower McDiarmid concentration bound on `twoSampleMeasure P_X P_Y n_X n_Y`. -/
theorem mcdiarmid_twoSample_lower_lt {Z : Type*} [MeasurableSpace Z] (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {n_X n_Y : ℕ}
    {f : (Fin n_X → Z) × (Fin n_Y → Z) → ℝ} (hf : Measurable f) {c_X c_Y : ℝ}
    (hfX : ∀ (i : Fin n_X) (x x' : Fin n_X → Z) (y : Fin n_Y → Z),
      (∀ j, j ≠ i → x j = x' j) → |f (x, y) - f (x', y)| ≤ c_X)
    (hfY : ∀ (j : Fin n_Y) (x : Fin n_X → Z) (y y' : Fin n_Y → Z),
      (∀ l, l ≠ j → y l = y' l) → |f (x, y) - f (x, y')| ≤ c_Y)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (twoSampleMeasure P_X P_Y n_X n_Y).real
        {p | f p - ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y < -ε} ≤
      Real.exp (-2 * ε ^ 2 / ((n_X : ℝ) * c_X ^ 2 + (n_Y : ℝ) * c_Y ^ 2)) :=
  (measureReal_mono fun _ hp ↦ Set.mem_ofPred_eq.mpr
    (le_of_lt (Set.mem_ofPred_eq.mp hp))).trans (mcdiarmid_twoSample_lower P_X P_Y hf hfX hfY hε)

end ProductSamples

/-! ### 2. Hoeffding's Inequality, Self-Normalized Rademacher Tail, and Symmetrization -/

section HoeffdingAndSymmetrization

/-- **Hoeffding's inequality** (`\label{Hoeffding_inequality}`, line 1316) in non-strict tail
form. -/
theorem hoeffding_inequality_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hle : ∀ i, a i ≤ b i) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i, X i ω) - ∫ ω', (∑ i, X i ω') ∂μ} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  let c : Fin n → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (X i) μ := fun i _ ↦
    Integrable.of_mem_Icc (a i) (b i) (hmeas i) (hbd i)
  have hindepY : iIndepFun Y μ := by
    simpa [Y, Function.comp_def] using
      hindep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y i) (c i) μ :=
    fun i _ ↦ hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbd i)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY hsubG ht
  have hsum_eq : ∀ ω, (∑ i, X i ω) - ∫ ω', (∑ i, X i ω') ∂μ = ∑ i, Y i ω := fun ω ↦ by
    rw [integral_finsetSum _ hint, ← Finset.sum_sub_distrib]
  simp_rw [hsum_eq]
  refine htail.trans_eq ?_
  congr 1
  have hvar : 2 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ) = (1 / 2 : ℝ) * ∑ i : Fin n, (b i - a i) ^ 2 := by
    push_cast [c]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hle i))]
    ring
  rw [hvar]
  by_cases hs : (∑ i : Fin n, (b i - a i) ^ 2) = 0
  · simp [hs]
  · field_simp [hs]

/-- **Hoeffding's inequality** (`\label{Hoeffding_inequality}`, line 1316). -/
theorem hoeffding_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hle : ∀ i, a i ≤ b i) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < (∑ i, X i ω) - ∫ ω', (∑ i, X i ω') ∂μ} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) :=
  (measureReal_mono fun _ hω ↦ Set.mem_ofPred_eq.mpr
    (le_of_lt (Set.mem_ofPred_eq.mp hω))).trans (hoeffding_inequality_le hindep hmeas hbd hle ht)

/-- Self-normalized Hoeffding tail for i.i.d. Rademacher signs:
`ℙ_σ ( (n⁻¹ ∑ σ_i w_i) / √(n⁻¹ ∑ w_i^2) > a ) ≤ exp (-n a^2 / 2)`. -/
theorem rademacher_selfNormalized_tail {n : ℕ} (w : Fin n → ℝ) (hw : 0 < ∑ i, w i ^ 2)
    {a : ℝ} (ha : 0 ≤ a) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).real
        {σ | a < ((n : ℝ)⁻¹ * ∑ i, σ i * w i) / √((n : ℝ)⁻¹ * ∑ i, w i ^ 2)} ≤
      Real.exp (-(n : ℝ) * a ^ 2 / 2) := by
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    simp at hw
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS_pos : 0 < (n : ℝ)⁻¹ * ∑ i, w i ^ 2 := mul_pos (inv_pos.mpr hn_pos) hw
  let S : ℝ := √((n : ℝ)⁻¹ * ∑ i, w i ^ 2)
  have hS_sq : S ^ 2 = (n : ℝ)⁻¹ * ∑ i, w i ^ 2 := Real.sq_sqrt hS_pos.le
  let c : Fin n → ℝ := fun i ↦ ((n : ℝ)⁻¹ * w i) / S
  let μR : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i σ ↦ c i * σ i
  have hindep0 : iIndepFun (fun i (σ : Fin n → ℝ) ↦ σ i) μR :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hindepX : iIndepFun X μR := by
    simpa [X, Function.comp_def] using
      hindep0.comp (fun i x ↦ c i * x) fun _ ↦ measurable_const.mul measurable_id
  have hmeasX : ∀ i, AEMeasurable (X i) μR := fun i ↦
    ((measurable_const.mul measurable_id).comp (measurable_pi_apply i)).aemeasurable
  have hbdX : ∀ i, ∀ᵐ σ ∂μR, X i σ ∈ Set.Icc (-|c i|) |c i| := fun i ↦ by
    have hmap : μR.map (fun σ ↦ σ i) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    filter_upwards
      [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap]
      with σ hσ
    rw [Set.mem_Icc, ← abs_le]
    rcases hσ with h1 | hm1
    · simp [X, h1]
    · simp [X, hm1]
  have hleX : ∀ i, -|c i| ≤ |c i| := fun i ↦ neg_le_self (abs_nonneg (c i))
  have hint0 : ∫ σ', (∑ i, X i σ') ∂μR = 0 := by
    have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (X i) μR := fun i _ ↦
      Integrable.of_mem_Icc (-|c i|) |c i| (hmeasX i) (hbdX i)
    rw [integral_finsetSum _ hint_i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i
    have hid : (∫ σ', X i σ' ∂μR) = c i * ∫ σ', σ' i ∂μR := by
      dsimp only [X]
      exact integral_const_mul (c i) (fun σ' : Fin n → ℝ ↦ σ' i)
    have heval := integral_map_of_stronglyMeasurable (μ := μR) (measurable_pi_apply i)
      stronglyMeasurable_id
    rw [show μR.map (fun σ' : Fin n → ℝ ↦ σ' i) = TauCeti.Probability.rademacherMeasure from
      hmp.map_eq] at heval
    dsimp only [id_eq] at heval
    rw [hid, ← heval]
    simp [TauCeti.Probability.integral_id_rademacherMeasure]
  have hsumX : ∀ σ, (∑ i, X i σ) = ((n : ℝ)⁻¹ * ∑ i, σ i * w i) / S := fun σ ↦ by
    simp only [X, c]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have htail := hoeffding_inequality hindepX hmeasX hbdX hleX ha
  simp_rw [hint0, sub_zero, hsumX] at htail
  refine htail.trans_eq ?_
  congr 1
  have hden : (∑ i : Fin n, (|c i| - -|c i|) ^ 2) = 4 / (n : ℝ) := by
    have hterm : ∀ i : Fin n, (|c i| - -|c i|) ^ 2 = 4 * c i ^ 2 := fun i ↦ by
      have hsq : |c i| ^ 2 = c i ^ 2 := sq_abs (c i)
      nlinarith
    simp_rw [hterm, ← Finset.mul_sum]
    have hc_sum : (∑ i : Fin n, c i ^ 2) = (n : ℝ)⁻¹ := by
      have hsq : ∀ i : Fin n, c i ^ 2 = ((n : ℝ)⁻¹ ^ 2 / S ^ 2) * w i ^ 2 := fun i ↦ by
        simp only [c]
        ring
      simp_rw [hsq, ← Finset.mul_sum, hS_sq]
      field_simp [hn_pos.ne', hw.ne']
    rw [hc_sum]
    ring
  rw [hden]
  field_simp [hn_pos.ne']
  ring

private noncomputable def rademacherSwapMap {Z : Type*} {n : ℕ} (σ : Fin n → ℝ)
    (p : (Fin n → Z) × (Fin n → Z)) : (Fin n → Z) × (Fin n → Z) :=
  (fun i ↦ if σ i = 1 then p.1 i else p.2 i, fun i ↦ if σ i = 1 then p.2 i else p.1 i)

private lemma rademacherSwapMap_measurePreserving {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {n : ℕ} (σ : Fin n → ℝ) :
    MeasurePreserving (rademacherSwapMap σ) (twoSampleMeasure P P n n)
      (twoSampleMeasure P P n n) := by
  let e : (Fin n → Z × Z) ≃ᵐ (Fin n → Z) × (Fin n → Z) :=
    MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin n)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ P.prod P)
      (twoSampleMeasure P P n n) := by
    simpa [twoSampleMeasure_def, sampleMeasure_def] using
      measurePreserving_arrowProdEquivProdArrow Z Z (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  let swapCoord : (i : Fin n) → Z × Z → Z × Z :=
    fun i q ↦ if σ i = 1 then q else Prod.swap q
  have hcoord : ∀ i, MeasurePreserving (swapCoord i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : σ i = 1
    · have heq : swapCoord i = id := funext fun q ↦ by simp [swapCoord, h]
      rw [heq]
      exact MeasurePreserving.id (P.prod P)
    · have heq : swapCoord i = Prod.swap := funext fun q ↦ by simp [swapCoord, h]
      rw [heq]
      exact Measure.measurePreserving_swap (μ := P) (ν := P)
  have hpi : MeasurePreserving (fun f : Fin n → Z × Z ↦ fun i ↦ swapCoord i (f i))
      (Measure.pi fun _ : Fin n ↦ P.prod P) (Measure.pi fun _ : Fin n ↦ P.prod P) :=
    measurePreserving_pi _ _ hcoord
  have hcomp : rademacherSwapMap σ =
      ⇑e ∘ (fun f : Fin n → Z × Z ↦ fun i ↦ swapCoord i (f i)) ∘ ⇑e.symm := by
    have he_symm : ∀ x y, e.symm (x, y) = fun i ↦ (x i, y i) :=
      fun x y ↦ e.symm_apply_eq.mpr rfl
    have he_apply : ∀ f : Fin n → Z × Z, e f = (fun i ↦ (f i).1, fun i ↦ (f i).2) := fun _ ↦ rfl
    ext ⟨x, y⟩ i <;>
    · dsimp only [Function.comp_apply]
      rw [he_symm, he_apply]
      dsimp only [rademacherSwapMap, swapCoord, Prod.swap]
      split_ifs <;> rfl
  rw [hcomp]
  exact he.comp (hpi.comp he.symm)

private lemma rademacherSwapMap_diff {Z : Type*} {n : ℕ} {g : Z → ℝ} {σ : Fin n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : (Fin n → Z) × (Fin n → Z)) (i : Fin n) :
    g ((rademacherSwapMap σ p).1 i) - g ((rademacherSwapMap σ p).2 i) =
      σ i * (g (p.1 i) - g (p.2 i)) := by
  dsimp [rademacherSwapMap]
  split_ifs with h
  · rcases hσ i with h1 | hm1
    · simp [h1]
    · linarith
  · rcases hσ i with h1 | hm1
    · exact absurd h1 h
    · rw [hm1]
      ring

private lemma rademacherSwapMap_diff_sq {Z : Type*} {n : ℕ} {g : Z → ℝ} {σ : Fin n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : (Fin n → Z) × (Fin n → Z)) (i : Fin n) :
    (g ((rademacherSwapMap σ p).1 i) - g ((rademacherSwapMap σ p).2 i)) ^ 2 =
      (g (p.1 i) - g (p.2 i)) ^ 2 := by
  rw [rademacherSwapMap_diff hσ p i, mul_pow]
  rcases hσ i with h1 | hm1
  · simp [h1]
  · simp [hm1]

/-- Symmetrization inequality for balanced self-normalized sums:
`ℙ ((n⁻¹ ∑ (g(X_i) - g(Y_i))) / √(n⁻¹ ∑ (g(X_i) - g(Y_i))^2) > a) ≤ exp (-n a^2 / 2)`. -/
theorem balanced_selfNormalized_tail {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} {g : Z → ℝ} (hg : Measurable g)
    {a : ℝ} (ha : 0 ≤ a) :
    (twoSampleMeasure P P n n).real
        {p | 0 < ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2 ∧
          a < ((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i))) /
            √((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2)} ≤
      Real.exp (-(n : ℝ) * a ^ 2 / 2) := by
  let μ2 := twoSampleMeasure P P n n
  let μR : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let diff : (Fin n → Z) × (Fin n → Z) → Fin n → ℝ := fun p i ↦ g (p.1 i) - g (p.2 i)
  have hdiff_meas : ∀ i, Measurable (fun p ↦ diff p i) := fun i ↦
    (hg.comp ((measurable_pi_apply i).comp measurable_fst)).sub
      (hg.comp ((measurable_pi_apply i).comp measurable_snd))
  let E : Set ((Fin n → Z) × (Fin n → Z)) :=
    {p | 0 < ∑ i, diff p i ^ 2 ∧
      a < ((n : ℝ)⁻¹ * ∑ i, diff p i) / √((n : ℝ)⁻¹ * ∑ i, diff p i ^ 2)}
  have hE_meas : MeasurableSet E := by
    have h1 : Measurable (fun p ↦ ∑ i, diff p i ^ 2) :=
      Finset.measurable_sum _ fun i _ ↦ (hdiff_meas i).pow_const 2
    have h2 : Measurable (fun p ↦ ((n : ℝ)⁻¹ * ∑ i, diff p i) /
        √((n : ℝ)⁻¹ * ∑ i, diff p i ^ 2)) :=
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hdiff_meas i)).div
        (Real.continuous_sqrt.measurable.comp (measurable_const.mul h1))
    exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt measurable_const h2)
  let G : (Fin n → ℝ) × ((Fin n → Z) × (Fin n → Z)) → ℝ≥0∞ := fun q ↦
    if 0 < ∑ i, diff q.2 i ^ 2 ∧
        a < ((n : ℝ)⁻¹ * ∑ i, q.1 i * diff q.2 i) / √((n : ℝ)⁻¹ * ∑ i, diff q.2 i ^ 2)
      then 1 else 0
  have hG_meas : Measurable G := by
    have hq1 : ∀ i, Measurable (fun q : (Fin n → ℝ) × ((Fin n → Z) × (Fin n → Z)) ↦
        q.1 i * diff q.2 i) := fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).mul ((hdiff_meas i).comp measurable_snd)
    have hsq : Measurable (fun q : (Fin n → ℝ) × ((Fin n → Z) × (Fin n → Z)) ↦
        ∑ i, diff q.2 i ^ 2) :=
      Finset.measurable_sum _ fun i _ ↦ ((hdiff_meas i).comp measurable_snd).pow_const 2
    have hratio : Measurable (fun q : (Fin n → ℝ) × ((Fin n → Z) × (Fin n → Z)) ↦
        ((n : ℝ)⁻¹ * ∑ i, q.1 i * diff q.2 i) / √((n : ℝ)⁻¹ * ∑ i, diff q.2 i ^ 2)) :=
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hq1 i)).div
        (Real.continuous_sqrt.measurable.comp (measurable_const.mul hsq))
    have hcond : MeasurableSet {q : (Fin n → ℝ) × ((Fin n → Z) × (Fin n → Z)) |
        0 < ∑ i, diff q.2 i ^ 2 ∧
        a < ((n : ℝ)⁻¹ * ∑ i, q.1 i * diff q.2 i) / √((n : ℝ)⁻¹ * ∑ i, diff q.2 i ^ 2)} :=
      (measurableSet_lt measurable_const hsq).inter (measurableSet_lt measurable_const hratio)
    exact Measurable.ite hcond measurable_const measurable_const
  have hae_sign : ∀ᵐ σ ∂μR, ∀ i : Fin n, σ i = 1 ∨ σ i = -1 := by
    rw [ae_all_iff]
    intro i
    have hmap : μR.map (fun σ ↦ σ i) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap
  have hstep1 : μ2 E = ∫⁻ σ, ∫⁻ p, G (σ, p) ∂μ2 ∂μR := by
    have hconst : μ2 E = ∫⁻ _ : Fin n → ℝ, μ2 E ∂μR := by simp
    rw [hconst]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_sign] with σ hσ
    have hmp := rademacherSwapMap_measurePreserving P σ
    rw [← hmp.measure_preimage hE_meas.nullMeasurableSet,
      ← lintegral_indicator_one (hE_meas.preimage hmp.measurable)]
    refine lintegral_congr fun p ↦ ?_
    have heqv : rademacherSwapMap σ p ∈ E ↔
        0 < ∑ i, diff p i ^ 2 ∧
          a < ((n : ℝ)⁻¹ * ∑ i, σ i * diff p i) / √((n : ℝ)⁻¹ * ∑ i, diff p i ^ 2) := by
      dsimp only [E, Set.mem_ofPred_eq, diff]
      simp_rw [rademacherSwapMap_diff_sq hσ p, rademacherSwapMap_diff hσ p]
    by_cases hp : rademacherSwapMap σ p ∈ E
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hp)]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (heqv.mp hp) h).symm
    · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp hp)]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (heqv.mpr h) hp).symm
  have hswap : ∫⁻ σ, ∫⁻ p, G (σ, p) ∂μ2 ∂μR = ∫⁻ p, ∫⁻ σ, G (σ, p) ∂μR ∂μ2 :=
    lintegral_lintegral_swap hG_meas.aemeasurable
  have hinner : ∀ p, ∫⁻ σ, G (σ, p) ∂μR ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * a ^ 2 / 2)) := by
    intro p
    by_cases hw : 0 < ∑ i, diff p i ^ 2
    · have hmeas_s : MeasurableSet {σ : Fin n → ℝ |
          a < ((n : ℝ)⁻¹ * ∑ i, σ i * diff p i) / √((n : ℝ)⁻¹ * ∑ i, diff p i ^ 2)} := by
        refine measurableSet_lt measurable_const ?_
        refine (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)).div measurable_const
        exact (measurable_pi_apply i).mul measurable_const
      have hG_eq : (fun σ ↦ G (σ, p)) = Set.indicator {σ : Fin n → ℝ |
          a < ((n : ℝ)⁻¹ * ∑ i, σ i * diff p i) / √((n : ℝ)⁻¹ * ∑ i, diff p i ^ 2)} 1 := by
        ext σ
        dsimp only [G, Set.indicator, Pi.one_apply, Set.mem_ofPred_eq]
        by_cases hs : a < ((n : ℝ)⁻¹ * ∑ i, σ i * diff p i) /
            √((n : ℝ)⁻¹ * ∑ i, diff p i ^ 2)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw, hs⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs,
            ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      rw [hG_eq, lintegral_indicator_one hmeas_s, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (rademacher_selfNormalized_tail (diff p) hw ha)
    · have h0 : (fun σ ↦ G (σ, p)) = fun _ ↦ 0 := by
        ext σ
        simp [G, hw]
      rw [h0]
      simp
  have hbd_enn : μ2 E ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * a ^ 2 / 2)) := by
    calc
      μ2 E = ∫⁻ p, ∫⁻ σ, G (σ, p) ∂μR ∂μ2 := hstep1.trans hswap
      _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-(n : ℝ) * a ^ 2 / 2)) ∂μ2 :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * a ^ 2 / 2)) := by simp
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd_enn
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  exact hreal

/-- Two-sided absolute-value symmetrization inequality for balanced self-normalized sums:
`ℙ (|n⁻¹ ∑ (g(X_i) - g(Y_i))| / √(n⁻¹ ∑ (g(X_i) - g(Y_i))^2) > a) ≤ 2 exp (-n a^2 / 2)`. -/
theorem balanced_selfNormalized_abs_tail {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} {g : Z → ℝ} (hg : Measurable g)
    {a : ℝ} (ha : 0 ≤ a) :
    (twoSampleMeasure P P n n).real
        {p | 0 < ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2 ∧
          a < |((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i)))| /
            √((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2)} ≤
      2 * Real.exp (-(n : ℝ) * a ^ 2 / 2) := by
  let Spos : Set ((Fin n → Z) × (Fin n → Z)) :=
    {p | 0 < ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2 ∧
      a < ((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i))) /
        √((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2)}
  let Sneg : Set ((Fin n → Z) × (Fin n → Z)) :=
    {p | 0 < ∑ i, ((-g) (p.1 i) - (-g) (p.2 i)) ^ 2 ∧
      a < ((n : ℝ)⁻¹ * ∑ i, ((-g) (p.1 i) - (-g) (p.2 i))) /
        √((n : ℝ)⁻¹ * ∑ i, ((-g) (p.1 i) - (-g) (p.2 i)) ^ 2)}
  have hsub : {p : (Fin n → Z) × (Fin n → Z) | 0 < ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2 ∧
      a < |((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i)))| /
        √((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2)} ⊆ Spos ∪ Sneg := by
    intro p ⟨hpos, halt⟩
    have hsq_eq : ∑ i, ((-g) (p.1 i) - (-g) (p.2 i)) ^ 2 = ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.neg_apply]
      ring
    have hnum_eq : ∑ i, ((-g) (p.1 i) - (-g) (p.2 i)) = -(∑ i, (g (p.1 i) - g (p.2 i))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.neg_apply]
      ring
    rcases le_or_gt 0 ((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i))) with hnonneg | hneg
    · left
      refine ⟨hpos, ?_⟩
      rwa [abs_of_nonneg hnonneg] at halt
    · right
      refine ⟨hsq_eq ▸ hpos, ?_⟩
      rw [hsq_eq, hnum_eq, mul_neg]
      rwa [abs_of_neg hneg] at halt
  have h1 := balanced_selfNormalized_tail (n := n) P hg ha
  have h2 := balanced_selfNormalized_tail (n := n) P hg.neg ha
  calc
    (twoSampleMeasure P P n n).real
        {p | 0 < ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2 ∧
          a < |((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i)))| /
            √((n : ℝ)⁻¹ * ∑ i, (g (p.1 i) - g (p.2 i)) ^ 2)}
      ≤ (twoSampleMeasure P P n n).real (Spos ∪ Sneg) := measureReal_mono hsub
    _ ≤ (twoSampleMeasure P P n n).real Spos + (twoSampleMeasure P P n n).real Sneg :=
        measureReal_union_le Spos Sneg
    _ ≤ Real.exp (-(n : ℝ) * a ^ 2 / 2) + Real.exp (-(n : ℝ) * a ^ 2 / 2) := add_le_add h1 h2
    _ = 2 * Real.exp (-(n : ℝ) * a ^ 2 / 2) := by ring

end HoeffdingAndSymmetrization

/-! ### 3. McDiarmid's Concentration Inequalities -/

section McDiarmidInequalities

/-- **McDiarmid's upper-tail inequality** (`\label{McDiarmid's theo}`, line 1334) on a finite
product of probability spaces. -/
theorem mcdiarmid_upper_tail {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {q : (∀ i, α i) → ℝ} (hq : Measurable q) {c : ι → ℝ} (hbd : HasBoundedDifferences q c)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi μ).real {z | ε < q z - ∫ z', q z' ∂Measure.pi μ} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) :=
  (measureReal_mono fun _ hz ↦ Set.mem_ofPred_eq.mpr
    (le_of_lt (Set.mem_ofPred_eq.mp hz))).trans
    (hbd.measureReal_sub_integral_ge_le μ hq hε.le)

/-- **McDiarmid's lower-tail inequality** (`\label{McDiarmid's theo}`, line 1338) on a finite
product of probability spaces. -/
theorem mcdiarmid_lower_tail {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {q : (∀ i, α i) → ℝ} (hq : Measurable q) {c : ι → ℝ} (hbd : HasBoundedDifferences q c)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi μ).real {z | q z - ∫ z', q z' ∂Measure.pi μ < -ε} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) :=
  (measureReal_mono fun _ hz ↦ Set.mem_ofPred_eq.mpr
    (le_of_lt (Set.mem_ofPred_eq.mp hz))).trans
    (hbd.measureReal_sub_integral_le_neg_le μ hq hε.le)

/-- **McDiarmid's upper-tail inequality** for arbitrary independent random variables `Z` on a
probability space `(Ω, P)`. -/
theorem mcdiarmid_upper_tail_of_iIndepFun {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    {q : (∀ i, α i) → ℝ} (hq : Measurable q) {c : ι → ℝ} (hbd : HasBoundedDifferences q c)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < q (fun i ↦ Z i ω) - ∫ ω', q (fun i ↦ Z i ω') ∂P} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (Z i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ inferInstance
  have hZ_meas : Measurable (fun ω i ↦ Z i ω) := Measurable.of_eval hZ
  have hmap : P.map (fun ω i ↦ Z i ω) = Measure.pi μ :=
    hindep.map_fun_eq_pi_map fun i ↦ (hZ i).aemeasurable
  have hint_eq : (∫ ω', q (fun i ↦ Z i ω') ∂P) = ∫ z', q z' ∂Measure.pi μ := by
    rw [← hmap, integral_map_of_stronglyMeasurable hZ_meas hq.stronglyMeasurable]
  have hset_meas : MeasurableSet {z : ∀ i, α i | ε < q z - ∫ z', q z' ∂Measure.pi μ} :=
    measurableSet_lt measurable_const (hq.sub measurable_const)
  have hpre : {ω | ε < q (fun i ↦ Z i ω) - ∫ ω', q (fun i ↦ Z i ω') ∂P} =
      (fun ω i ↦ Z i ω) ⁻¹' {z | ε < q z - ∫ z', q z' ∂Measure.pi μ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hint_eq]
  rw [hpre, ← map_measureReal_apply hZ_meas hset_meas, hmap]
  exact mcdiarmid_upper_tail μ hq hbd hε

/-- **McDiarmid's lower-tail inequality** for arbitrary independent random variables `Z` on a
probability space `(Ω, P)`. -/
theorem mcdiarmid_lower_tail_of_iIndepFun {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    {q : (∀ i, α i) → ℝ} (hq : Measurable q) {c : ι → ℝ} (hbd : HasBoundedDifferences q c)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | q (fun i ↦ Z i ω) - ∫ ω', q (fun i ↦ Z i ω') ∂P < -ε} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  have hset : {ω | q (fun i ↦ Z i ω) - ∫ ω', q (fun i ↦ Z i ω') ∂P < -ε} =
      {ω | ε < (-q) (fun i ↦ Z i ω) - ∫ ω', (-q) (fun i ↦ Z i ω') ∂P} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact mcdiarmid_upper_tail_of_iIndepFun hZ hindep hq.neg hbd.neg hε

end McDiarmidInequalities

/-! ### 4. Hilbert-Space Empirical Average Variance, Gretton MMD, and Zwald–Blanchard -/

section ConcentrationInHilbertSpaces

private lemma stronglyMeasurable_empiricalAvg {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : Z → E} (hψ : StronglyMeasurable ψ) (n : ℕ) :
    StronglyMeasurable fun X : Fin n → Z ↦ (n : ℝ)⁻¹ • ∑ i, ψ (X i) :=
  (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    hψ.comp_measurable (measurable_pi_apply i)).fun_const_smul (n : ℝ)⁻¹

private lemma norm_empiricalAvg_le {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : Z → E} {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ z, ‖ψ z‖ ≤ B) {n : ℕ} (X : Fin n → Z) :
    ‖(n : ℝ)⁻¹ • ∑ i, ψ (X i)‖ ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hB]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc
      ‖(n : ℝ)⁻¹ • ∑ i, ψ (X i)‖
        = (n : ℝ)⁻¹ * ‖∑ i, ψ (X i)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ψ (X i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbd (X i))
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = B := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hn_ne]

private lemma stronglyMeasurable_empiricalMeanEmbedding {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (hφ : StronglyMeasurable (featureMap H)) (n : ℕ) :
    StronglyMeasurable (empiricalMeanEmbedding H (Z := Z) (n := n)) := by
  rw [show (empiricalMeanEmbedding H (Z := Z) (n := n)) =
      fun X ↦ (n : ℝ)⁻¹ • ∑ i, featureMap H (X i) from
    funext fun X ↦ empiricalMeanEmbedding_def H X]
  exact stronglyMeasurable_empiricalAvg hφ n

private lemma norm_empiricalMeanEmbedding_le {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) {n : ℕ} (X : Fin n → Z) :
    ‖empiricalMeanEmbedding H X‖ ≤ √Mk := by
  rw [empiricalMeanEmbedding_def]
  exact norm_empiricalAvg_le (Real.sqrt_nonneg Mk) (norm_featureMap_le_sqrt H hMk) X

private lemma stronglyMeasurable_empiricalNonCenteredCovOp {Z : Type*} (H : Type*)
    [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H Z ℝ] (hφ : StronglyMeasurable (featureMap H)) (n : ℕ) :
    StronglyMeasurable (empiricalNonCenteredCovOp H (Z := Z) (n := n)) := by
  rw [show (empiricalNonCenteredCovOp H (Z := Z) (n := n)) =
      fun X ↦ (n : ℝ)⁻¹ • ∑ i, outerSq (featureMap H (X i)) from
    funext fun X ↦ empiricalNonCenteredCovOp_def H X]
  exact stronglyMeasurable_empiricalAvg (continuous_outerSq.comp_stronglyMeasurable hφ) n

private lemma featureMap_eq_zero_of_isBoundedKernel_zero {Z : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (hMk : IsBoundedKernel H 0) (z : Z) : featureMap H z = 0 := by
  have hnorm := norm_featureMap_le_sqrt H hMk z
  rw [Real.sqrt_zero] at hnorm
  exact norm_le_zero_iff.mp hnorm

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let c : ℝ := ∫ ω, f ω ∂μ
  have h0 : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - (2 * c) * f ω) μ :=
    hf2.sub (hf.const_mul (2 * c))
  have hexpand : ∀ ω, (f ω - c) ^ 2 = (f ω ^ 2 - (2 * c) * f ω) + c ^ 2 := fun ω ↦ by ring
  rw [integral_congr_ae (Eventually.of_forall hexpand), integral_add h1 (integrable_const _),
    integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, one_mul] at h0
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 at h0
  linarith

/-- General Hilbert-space i.i.d. empirical average squared deviation bound:
for any Hilbert space `E` and bounded strongly measurable `ψ : Z → E` with `‖ψ z‖ ≤ B`,
`𝔼[‖n⁻¹ ∑ ψ(X_i) - 𝔼[ψ(Z)]‖^2] ≤ B^2 / n`. -/
theorem integral_norm_empiricalAvg_sub_sq_le {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : Measure Z) [IsProbabilityMeasure P] {ψ : Z → E} (hψ : StronglyMeasurable ψ)
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ z, ‖ψ z‖ ≤ B) {n : ℕ} (hn : 0 < n) :
    ∫ X, ‖(n : ℝ)⁻¹ • ∑ i, ψ (X i) - ∫ z, ψ z ∂P‖ ^ 2 ∂sampleMeasure P n ≤ B ^ 2 / (n : ℝ) := by
  let μψ : E := ∫ z, ψ z ∂P
  let ψ₀ : Z → E := fun z ↦ ψ z - μψ
  have hψ_int : Integrable ψ P :=
    Integrable.of_bound hψ.aestronglyMeasurable B (Eventually.of_forall hbd)
  have hμψ_bd : ‖μψ‖ ≤ B := by
    simpa [μψ] using norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall hbd)
  have hψ₀_meas : StronglyMeasurable ψ₀ := hψ.sub stronglyMeasurable_const
  have hψ₀_bd : ∀ z, ‖ψ₀ z‖ ≤ 2 * B := fun z ↦ by
    calc
      ‖ψ z - μψ‖ ≤ ‖ψ z‖ + ‖μψ‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hbd z) hμψ_bd
      _ = 2 * B := by ring
  have hψ₀_int : Integrable ψ₀ P :=
    Integrable.of_bound hψ₀_meas.aestronglyMeasurable (2 * B) (Eventually.of_forall hψ₀_bd)
  have hψ₀_mean : ∫ z, ψ₀ z ∂P = 0 := by
    rw [integral_sub hψ_int (integrable_const μψ), integral_const]
    simp [μψ]
  let π := sampleMeasure P n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsub_eq : ∀ X : Fin n → Z,
      (n : ℝ)⁻¹ • ∑ i, ψ (X i) - μψ = (n : ℝ)⁻¹ • ∑ i, ψ₀ (X i) := fun X ↦ by
    simp only [ψ₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ n μψ, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
  have hnorm_sq : ∀ X : Fin n → Z,
      ‖(n : ℝ)⁻¹ • ∑ i, ψ (X i) - μψ‖ ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ := fun X ↦ by
    rw [hsub_eq X, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hterm_meas : ∀ i j : Fin n, StronglyMeasurable (fun X : Fin n → Z ↦
      ⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ) := fun i j ↦
    continuous_inner.comp_stronglyMeasurable
      ((hψ₀_meas.comp_measurable (measurable_pi_apply i)).prodMk
        (hψ₀_meas.comp_measurable (measurable_pi_apply j)))
  have hterm_int : ∀ i j : Fin n, Integrable (fun X : Fin n → Z ↦
      ⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ) π := fun i j ↦ by
    refine Integrable.of_bound (hterm_meas i j).aestronglyMeasurable ((2 * B) ^ 2)
      (Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs]
    calc
      |⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ| ≤ ‖ψ₀ (X i)‖ * ‖ψ₀ (X j)‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * B) * (2 * B) := mul_le_mul (hψ₀_bd (X i)) (hψ₀_bd (X j)) (norm_nonneg _)
          (mul_nonneg zero_le_two hB)
      _ = (2 * B) ^ 2 := by ring
  have hsum_int : ∀ i : Fin n, Integrable (fun X : Fin n → Z ↦
      ∑ j : Fin n, ⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ) π := fun i ↦
    integrable_finsetSum _ fun j _ ↦ hterm_int i j
  rw [integral_congr_ae (Eventually.of_forall hnorm_sq), integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hsum_int i]
  have hdiag : ∀ i : Fin n, (∫ X, ⟪ψ₀ (X i), ψ₀ (X i)⟫_ℝ ∂π) ≤ B ^ 2 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
    have hs : StronglyMeasurable (fun z ↦ ⟪ψ₀ z, ψ₀ z⟫_ℝ) :=
      continuous_inner.comp_stronglyMeasurable (hψ₀_meas.prodMk hψ₀_meas)
    have heq : (∫ X, ⟪ψ₀ (X i), ψ₀ (X i)⟫_ℝ ∂π) = ∫ z, ⟪ψ₀ z, ψ₀ z⟫_ℝ ∂P := by
      have h1 := integral_map_of_stronglyMeasurable (μ := π) (measurable_pi_apply i) hs
      rw [show π.map (fun X : Fin n → Z ↦ X i) = P from hmp.map_eq] at h1
      exact h1.symm
    rw [heq]
    have hnorm_z : ∀ z, ⟪ψ₀ z, ψ₀ z⟫_ℝ = ‖ψ z‖ ^ 2 - 2 * ⟪μψ, ψ z⟫_ℝ + ‖μψ‖ ^ 2 := fun z ↦ by
      rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm _ μψ]
    have hψ_sq_int : Integrable (fun z ↦ ‖ψ z‖ ^ 2) P :=
      Integrable.of_bound (hψ.norm.pow 2).aestronglyMeasurable (B ^ 2)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd z) 2)
    have hinner_int : Integrable (fun z ↦ (2 : ℝ) * ⟪μψ, ψ z⟫_ℝ) P :=
      ((innerSL ℝ μψ).integrable_comp hψ_int).const_mul 2
    have hsub_int : Integrable (fun z ↦ ‖ψ z‖ ^ 2 - 2 * ⟪μψ, ψ z⟫_ℝ) P :=
      hψ_sq_int.sub hinner_int
    have hinner_exp : ∫ z, ⟪μψ, ψ z⟫_ℝ ∂P = ‖μψ‖ ^ 2 := by
      have hcomm := (innerSL ℝ μψ).integral_comp_comm hψ_int
      change ∫ z, (innerSL ℝ μψ) (ψ z) ∂P = ‖μψ‖ ^ 2
      rw [hcomm]
      change ⟪μψ, μψ⟫_ℝ = ‖μψ‖ ^ 2
      exact real_inner_self_eq_norm_sq μψ
    rw [integral_congr_ae (Eventually.of_forall hnorm_z),
      integral_add hsub_int (integrable_const _),
      integral_sub hψ_sq_int hinner_int, integral_const_mul, hinner_exp, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hle_B : ∫ z, ‖ψ z‖ ^ 2 ∂P ≤ B ^ 2 := by
      refine (integral_mono hψ_sq_int (integrable_const (B ^ 2)) fun z ↦
        pow_le_pow_left₀ (norm_nonneg _) (hbd z) 2).trans ?_
      simp
    linarith [sq_nonneg ‖μψ‖]
  have hoff : ∀ i j : Fin n, i ≠ j → (∫ X, ⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ ∂π) = 0 := by
    intro i j hij
    have hind : IndepFun (fun X : Fin n → Z ↦ X i) (fun X : Fin n → Z ↦ X j) π :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ P)
        fun _ ↦ measurable_id.aemeasurable).indepFun hij
    have hprod_law : π.map (fun X : Fin n → Z ↦ (X i, X j)) = P.prod P := by
      have h1 : π.map (fun X : Fin n → Z ↦ X i) = P :=
        (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
      have h2 : π.map (fun X : Fin n → Z ↦ X j) = P :=
        (measurePreserving_eval (fun _ : Fin n ↦ P) j).map_eq
      nth_rw 1 [← h1]
      rw [← h2]
      exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).mp hind
    have hpair_meas : StronglyMeasurable (fun q : Z × Z ↦ ⟪ψ₀ q.1, ψ₀ q.2⟫_ℝ) :=
      continuous_inner.comp_stronglyMeasurable
        ((hψ₀_meas.comp_measurable measurable_fst).prodMk
          (hψ₀_meas.comp_measurable measurable_snd))
    have hpair_int : Integrable (fun q : Z × Z ↦ ⟪ψ₀ q.1, ψ₀ q.2⟫_ℝ) (P.prod P) := by
      refine Integrable.of_bound hpair_meas.aestronglyMeasurable ((2 * B) ^ 2)
        (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      calc
        |⟪ψ₀ q.1, ψ₀ q.2⟫_ℝ| ≤ ‖ψ₀ q.1‖ * ‖ψ₀ q.2‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * B) * (2 * B) := mul_le_mul (hψ₀_bd q.1) (hψ₀_bd q.2) (norm_nonneg _)
            (mul_nonneg zero_le_two hB)
        _ = (2 * B) ^ 2 := by ring
    have hcomp_eq : (∫ X, ⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ ∂π) =
        ∫ q : Z × Z, ⟪ψ₀ q.1, ψ₀ q.2⟫_ℝ ∂(P.prod P) := by
      rw [← hprod_law, integral_map_of_stronglyMeasurable
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hpair_meas]
    rw [hcomp_eq, integral_prod _ hpair_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z₁ ↦ ?_)
    have hcomm := (innerSL ℝ (ψ₀ z₁)).integral_comp_comm hψ₀_int
    change ∫ z₂, (innerSL ℝ (ψ₀ z₁)) (ψ₀ z₂) ∂P = 0
    rw [hcomm, hψ₀_mean, map_zero]
  have hrow : ∀ i : Fin n, (∫ X, ∑ j : Fin n, ⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ ∂π) ≤ B ^ 2 := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hterm_int i j]
    have hsum_eq : (∑ j : Fin n, ∫ X, ⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ ∂π) =
        ∫ X, ⟪ψ₀ (X i), ψ₀ (X i)⟫_ℝ ∂π :=
      Finset.sum_eq_single i (fun j _ hji ↦ hoff i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [hsum_eq]
    exact hdiag i
  calc
    (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ X, ∑ j : Fin n, ⟪ψ₀ (X i), ψ₀ (X j)⟫_ℝ ∂π
      ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _ : Fin n, B ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) (sq_nonneg _)
    _ = B ^ 2 / (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]

/-- General Hilbert-space i.i.d. empirical average expected deviation bound:
`𝔼[‖n⁻¹ ∑ ψ(X_i) - 𝔼[ψ(Z)]‖] ≤ B / √n`. -/
theorem integral_norm_empiricalAvg_sub_le {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : Measure Z) [IsProbabilityMeasure P] {ψ : Z → E} (hψ : StronglyMeasurable ψ)
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ z, ‖ψ z‖ ≤ B) {n : ℕ} (hn : 0 < n) :
    ∫ X, ‖(n : ℝ)⁻¹ • ∑ i, ψ (X i) - ∫ z, ψ z ∂P‖ ∂sampleMeasure P n ≤ B / √(n : ℝ) := by
  let μψ : E := ∫ z, ψ z ∂P
  let g : (Fin n → Z) → ℝ := fun X ↦ ‖(n : ℝ)⁻¹ • ∑ i, ψ (X i) - μψ‖
  have hμψ_bd : ‖μψ‖ ≤ B := by
    simpa [μψ] using norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall hbd)
  have hg_meas : StronglyMeasurable g :=
    ((stronglyMeasurable_empiricalAvg hψ n).fun_sub stronglyMeasurable_const).norm
  have hg_bd : ∀ X, ‖g X‖ ≤ 2 * B := fun X ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [norm_empiricalAvg_le hB hbd X])
  have hg_int : Integrable g (sampleMeasure P n) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (2 * B) (Eventually.of_forall hg_bd)
  have hg2_int : Integrable (fun X ↦ g X ^ 2) (sampleMeasure P n) :=
    Integrable.of_bound (hg_meas.pow 2).aestronglyMeasurable ((2 * B) ^ 2)
      (Eventually.of_forall fun X ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hgx := hg_bd X
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hgx
        exact pow_le_pow_left₀ (norm_nonneg _) hgx 2)
  have hsq : (∫ X, g X ∂sampleMeasure P n) ^ 2 ≤ (B / √(n : ℝ)) ^ 2 := by
    refine (sq_integral_le_integral_sq hg_int hg2_int).trans ?_
    refine (integral_norm_empiricalAvg_sub_sq_le P hψ hB hbd hn).trans_eq ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hR_nonneg : 0 ≤ B / √(n : ℝ) := div_nonneg hB (Real.sqrt_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _), Real.sqrt_sq hR_nonneg] at hsqrt

/-- Expected squared error of the empirical kernel mean embedding:
`𝔼[‖μ̂_X - μ_P‖^2] ≤ M_k / n`. -/
theorem integral_norm_empiricalMeanEmbedding_sub_sq_le {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) :
    ∫ X, ‖empiricalMeanEmbedding H X - meanEmbedding H P‖ ^ 2 ∂sampleMeasure P n ≤
      Mk / (n : ℝ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  simpa [empiricalMeanEmbedding_def, meanEmbedding_def, Real.sq_sqrt hMk0] using
    integral_norm_empiricalAvg_sub_sq_le P hφ (Real.sqrt_nonneg Mk)
      (norm_featureMap_le_sqrt H hMk) hn

/-- Expected norm error of the empirical kernel mean embedding:
`𝔼[‖μ̂_X - μ_P‖] ≤ √(M_k / n)`. -/
theorem integral_norm_empiricalMeanEmbedding_sub_le {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) :
    ∫ X, ‖empiricalMeanEmbedding H X - meanEmbedding H P‖ ∂sampleMeasure P n ≤
      √(Mk / (n : ℝ)) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  simpa [empiricalMeanEmbedding_def, meanEmbedding_def, Real.sqrt_div hMk0] using
    integral_norm_empiricalAvg_sub_le P hφ (Real.sqrt_nonneg Mk)
      (norm_featureMap_le_sqrt H hMk) hn

/-- **Gretton's two-sample MMD concentration inequality** (Theorem 7 of Gretton et al. 2012,
line 1345) under `H₀` (`μ_X = μ_Y`). -/
theorem gretton_mmd_concentration {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hmean : meanEmbedding H P_X = meanEmbedding H P_Y)
    {n_X n_Y : ℕ} (hnX : 0 < n_X) (hnY : 0 < n_Y) {δ : ℝ} (hδ : 0 < δ) :
    (twoSampleMeasure P_X P_Y n_X n_Y).real
        {p | 2 * (√(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ)) +
            √(Mk * ((n_X : ℝ) + (n_Y : ℝ)) * δ / (2 * (n_X : ℝ) * (n_Y : ℝ)))) <
          ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖} ≤
      2 * Real.exp (-δ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  rcases eq_or_lt_of_le hMk0 with rfl | hMk_pos
  · have hzero := featureMap_eq_zero_of_isBoundedKernel_zero H hMk
    have hempty : {p : (Fin n_X → Z) × (Fin n_Y → Z) |
        2 * (√(0 / (n_X : ℝ)) + √(0 / (n_Y : ℝ)) +
          √(0 * ((n_X : ℝ) + (n_Y : ℝ)) * δ / (2 * (n_X : ℝ) * (n_Y : ℝ)))) <
        ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖} = ∅ := by
      ext p
      simp [empiricalMeanEmbedding_def, hzero]
    rw [hempty, measureReal_empty]
    positivity
  · let f : (Fin n_X → Z) × (Fin n_Y → Z) → ℝ :=
      fun p ↦ ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖
    have hf_smeas : StronglyMeasurable f :=
      (((stronglyMeasurable_empiricalMeanEmbedding H hφ n_X).comp_measurable
        measurable_fst).fun_sub
        ((stronglyMeasurable_empiricalMeanEmbedding H hφ n_Y).comp_measurable
          measurable_snd)).norm
    have hfX : ∀ (i : Fin n_X) (x x' : Fin n_X → Z) (y : Fin n_Y → Z),
        (∀ j, j ≠ i → x j = x' j) → |f (x, y) - f (x', y)| ≤ 2 * √Mk / (n_X : ℝ) := by
      intro i x x' y hxx'
      have hdiff : empiricalMeanEmbedding H x - empiricalMeanEmbedding H x' =
          (n_X : ℝ)⁻¹ • (featureMap H (x i) - featureMap H (x' i)) := by
        simp only [empiricalMeanEmbedding_def, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_eq_single i (fun j _ hji ↦ by rw [hxx' j hji, sub_self])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
      calc
        |f (x, y) - f (x', y)|
          ≤ ‖(empiricalMeanEmbedding H x - empiricalMeanEmbedding H y) -
              (empiricalMeanEmbedding H x' - empiricalMeanEmbedding H y)‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖empiricalMeanEmbedding H x - empiricalMeanEmbedding H x'‖ := by congr 1; abel
        _ = (n_X : ℝ)⁻¹ * ‖featureMap H (x i) - featureMap H (x' i)‖ := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n_X))]
        _ ≤ (n_X : ℝ)⁻¹ * (√Mk + √Mk) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
              (norm_featureMap_le_sqrt H hMk (x i)) (norm_featureMap_le_sqrt H hMk (x' i))))
              (inv_nonneg.mpr (Nat.cast_nonneg n_X))
        _ = 2 * √Mk / (n_X : ℝ) := by ring
    have hfY : ∀ (j : Fin n_Y) (x : Fin n_X → Z) (y y' : Fin n_Y → Z),
        (∀ l, l ≠ j → y l = y' l) → |f (x, y) - f (x, y')| ≤ 2 * √Mk / (n_Y : ℝ) := by
      intro j x y y' hyy'
      have hdiff : empiricalMeanEmbedding H y' - empiricalMeanEmbedding H y =
          (n_Y : ℝ)⁻¹ • (featureMap H (y' j) - featureMap H (y j)) := by
        simp only [empiricalMeanEmbedding_def, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_eq_single j (fun l _ hlj ↦ by rw [hyy' l hlj, sub_self])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)
      calc
        |f (x, y) - f (x, y')|
          ≤ ‖(empiricalMeanEmbedding H x - empiricalMeanEmbedding H y) -
              (empiricalMeanEmbedding H x - empiricalMeanEmbedding H y')‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖empiricalMeanEmbedding H y' - empiricalMeanEmbedding H y‖ := by congr 1; abel
        _ = (n_Y : ℝ)⁻¹ * ‖featureMap H (y' j) - featureMap H (y j)‖ := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n_Y))]
        _ ≤ (n_Y : ℝ)⁻¹ * (√Mk + √Mk) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
              (norm_featureMap_le_sqrt H hMk (y' j)) (norm_featureMap_le_sqrt H hMk (y j))))
              (inv_nonneg.mpr (Nat.cast_nonneg n_Y))
        _ = 2 * √Mk / (n_Y : ℝ) := by ring
    let μ := meanEmbedding H P_X
    let g1 : (Fin n_X → Z) → ℝ := fun x ↦ ‖empiricalMeanEmbedding H x - μ‖
    let g2 : (Fin n_Y → Z) → ℝ := fun y ↦ ‖empiricalMeanEmbedding H y - μ‖
    have hg1_meas : StronglyMeasurable g1 :=
      ((stronglyMeasurable_empiricalMeanEmbedding H hφ n_X).fun_sub
        stronglyMeasurable_const).norm
    have hg2_meas : StronglyMeasurable g2 :=
      ((stronglyMeasurable_empiricalMeanEmbedding H hφ n_Y).fun_sub
        stronglyMeasurable_const).norm
    have hg1_bd : ∀ x, g1 x ≤ 2 * √Mk := fun x ↦
      (norm_sub_le _ _).trans
        (add_le_add (norm_empiricalMeanEmbedding_le H hMk x) (norm_meanEmbedding_le_sqrt H P_X hMk)
          |>.trans_eq (by ring))
    have hg2_bd : ∀ y, g2 y ≤ 2 * √Mk := fun y ↦
      (norm_sub_le _ _).trans
        (add_le_add (norm_empiricalMeanEmbedding_le H hMk y) (norm_meanEmbedding_le_sqrt H P_X hMk)
          |>.trans_eq (by ring))
    have hg1_int : Integrable g1 (sampleMeasure P_X n_X) :=
      Integrable.of_bound hg1_meas.aestronglyMeasurable (2 * √Mk)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hg1_bd x)
    have hg2_int : Integrable g2 (sampleMeasure P_Y n_Y) :=
      Integrable.of_bound hg2_meas.aestronglyMeasurable (2 * √Mk)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hg2_bd y)
    have hpt : ∀ p : (Fin n_X → Z) × (Fin n_Y → Z), f p ≤ g1 p.1 + g2 p.2 := fun p ↦ by
      calc
        ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖
          = ‖(empiricalMeanEmbedding H p.1 - μ) - (empiricalMeanEmbedding H p.2 - μ)‖ := by
              congr 1; abel
        _ ≤ g1 p.1 + g2 p.2 := norm_sub_le _ _
    have hf_int : Integrable f (twoSampleMeasure P_X P_Y n_X n_Y) :=
      Integrable.of_bound hf_smeas.aestronglyMeasurable (4 * √Mk)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          linarith [hpt p, hg1_bd p.1, hg2_bd p.2])
    have hg1_prod_int : Integrable (fun p : (Fin n_X → Z) × (Fin n_Y → Z) ↦ g1 p.1)
        (twoSampleMeasure P_X P_Y n_X n_Y) := by
      rw [twoSampleMeasure_def]
      exact hg1_int.comp_fst (sampleMeasure P_Y n_Y)
    have hg2_prod_int : Integrable (fun p : (Fin n_X → Z) × (Fin n_Y → Z) ↦ g2 p.2)
        (twoSampleMeasure P_X P_Y n_X n_Y) := by
      rw [twoSampleMeasure_def]
      exact hg2_int.comp_snd (sampleMeasure P_X n_X)
    have hmean_f : ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y ≤
        √(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ)) := by
      have h1 : ∫ p, g1 p.1 ∂twoSampleMeasure P_X P_Y n_X n_Y ≤ √(Mk / (n_X : ℝ)) := by
        have hfst : ∫ p, g1 p.1 ∂twoSampleMeasure P_X P_Y n_X n_Y =
            ∫ x, g1 x ∂sampleMeasure P_X n_X := by
          rw [twoSampleMeasure_def, ← integral_map_of_stronglyMeasurable measurable_fst hg1_meas,
            (measurePreserving_fst (μ := sampleMeasure P_X n_X)
              (ν := sampleMeasure P_Y n_Y)).map_eq]
        rw [hfst]
        exact integral_norm_empiricalMeanEmbedding_sub_le H P_X hMk hφ hnX
      have h2 : ∫ p, g2 p.2 ∂twoSampleMeasure P_X P_Y n_X n_Y ≤ √(Mk / (n_Y : ℝ)) := by
        have hsnd : ∫ p, g2 p.2 ∂twoSampleMeasure P_X P_Y n_X n_Y =
            ∫ y, g2 y ∂sampleMeasure P_Y n_Y := by
          rw [twoSampleMeasure_def, ← integral_map_of_stronglyMeasurable measurable_snd hg2_meas,
            (measurePreserving_snd (μ := sampleMeasure P_X n_X)
              (ν := sampleMeasure P_Y n_Y)).map_eq]
        rw [hsnd]
        simpa [g2, μ, hmean] using
          integral_norm_empiricalMeanEmbedding_sub_le H P_Y hMk hφ hnY
      calc
        ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y
          ≤ ∫ p, g1 p.1 + g2 p.2 ∂twoSampleMeasure P_X P_Y n_X n_Y :=
            integral_mono hf_int (hg1_prod_int.add hg2_prod_int) hpt
        _ = (∫ p, g1 p.1 ∂twoSampleMeasure P_X P_Y n_X n_Y) +
              ∫ p, g2 p.2 ∂twoSampleMeasure P_X P_Y n_X n_Y :=
            integral_add hg1_prod_int hg2_prod_int
        _ ≤ √(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ)) := add_le_add h1 h2
    have hmean_double : ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y ≤
        2 * (√(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ))) := by
      have hnn : 0 ≤ √(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ)) := by positivity
      linarith
    let ε : ℝ := 2 * √(Mk * ((n_X : ℝ) + (n_Y : ℝ)) * δ / (2 * (n_X : ℝ) * (n_Y : ℝ)))
    have hε : 0 ≤ ε := by positivity
    have hsub : {p : (Fin n_X → Z) × (Fin n_Y → Z) |
        2 * (√(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ)) +
          √(Mk * ((n_X : ℝ) + (n_Y : ℝ)) * δ / (2 * (n_X : ℝ) * (n_Y : ℝ)))) < f p} ⊆
        {p | ε ≤ f p - ∫ q, f q ∂twoSampleMeasure P_X P_Y n_X n_Y} := fun p hp ↦ by
      dsimp only [Set.mem_ofPred_eq] at hp ⊢; linarith
    have htail := (measureReal_mono hsub).trans
      (mcdiarmid_twoSample_upper P_X P_Y hf_smeas.measurable hfX hfY hε)
    have hexp_eq : -2 * ε ^ 2 / ((n_X : ℝ) * (2 * √Mk / (n_X : ℝ)) ^ 2 +
        (n_Y : ℝ) * (2 * √Mk / (n_Y : ℝ)) ^ 2) = -δ := by
      have hnX_pos : (0 : ℝ) < (n_X : ℝ) := Nat.cast_pos.mpr hnX
      have hnY_pos : (0 : ℝ) < (n_Y : ℝ) := Nat.cast_pos.mpr hnY
      have hε_sq : ε ^ 2 =
          4 * (Mk * ((n_X : ℝ) + (n_Y : ℝ)) * δ / (2 * (n_X : ℝ) * (n_Y : ℝ))) := by
        dsimp [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hsum_c : (n_X : ℝ) * (2 * √Mk / (n_X : ℝ)) ^ 2 +
          (n_Y : ℝ) * (2 * √Mk / (n_Y : ℝ)) ^ 2 =
          4 * Mk * ((n_X : ℝ) + (n_Y : ℝ)) / ((n_X : ℝ) * (n_Y : ℝ)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hMk0, div_pow, mul_pow, Real.sq_sqrt hMk0]
        field_simp [hnX_pos.ne', hnY_pos.ne']; ring
      rw [hε_sq, hsum_c]
      have hsum_pos : (n_X : ℝ) + (n_Y : ℝ) ≠ 0 := by positivity
      field_simp [hMk_pos.ne', hnX_pos.ne', hnY_pos.ne', hsum_pos]
    rw [hexp_eq] at htail
    linarith [Real.exp_nonneg (-δ)]

/-- Complement (high-probability) form of Gretton's MMD concentration inequality. -/
theorem gretton_mmd_concentration_compl {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hmean : meanEmbedding H P_X = meanEmbedding H P_Y)
    {n_X n_Y : ℕ} (hnX : 0 < n_X) (hnY : 0 < n_Y) {δ : ℝ} (hδ : 0 < δ) :
    1 - 2 * Real.exp (-δ) ≤
      (twoSampleMeasure P_X P_Y n_X n_Y).real
        {p | ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖ ≤
          2 * (√(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ)) +
            √(Mk * ((n_X : ℝ) + (n_Y : ℝ)) * δ / (2 * (n_X : ℝ) * (n_Y : ℝ))))} := by
  have hf_meas : Measurable (fun p : (Fin n_X → Z) × (Fin n_Y → Z) ↦
      ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖) :=
    (((stronglyMeasurable_empiricalMeanEmbedding H hφ n_X).comp_measurable
      measurable_fst).fun_sub
      ((stronglyMeasurable_empiricalMeanEmbedding H hφ n_Y).comp_measurable
        measurable_snd)).norm.measurable
  have hs_meas : MeasurableSet {p : (Fin n_X → Z) × (Fin n_Y → Z) |
      2 * (√(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ)) +
        √(Mk * ((n_X : ℝ) + (n_Y : ℝ)) * δ / (2 * (n_X : ℝ) * (n_Y : ℝ)))) <
      ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖} :=
    measurableSet_lt measurable_const hf_meas
  have hcompl : {p : (Fin n_X → Z) × (Fin n_Y → Z) |
      ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖ ≤
        2 * (√(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ)) +
          √(Mk * ((n_X : ℝ) + (n_Y : ℝ)) * δ / (2 * (n_X : ℝ) * (n_Y : ℝ))))} =
      {p : (Fin n_X → Z) × (Fin n_Y → Z) |
        2 * (√(Mk / (n_X : ℝ)) + √(Mk / (n_Y : ℝ)) +
          √(Mk * ((n_X : ℝ) + (n_Y : ℝ)) * δ / (2 * (n_X : ℝ) * (n_Y : ℝ)))) <
        ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖}ᶜ := by
    ext p
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hs_meas]
  linarith [gretton_mmd_concentration H P_X P_Y hMk hφ hmean hnX hnY hδ]

/-- Balanced (`n_X = n_Y = n`, `P_X = P_Y = P`) specialization of Gretton's MMD concentration bound
for event `E_1` (line 719). -/
theorem gretton_mmd_balanced_tail {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (twoSampleMeasure P P n n).real
        {p | 2 * (2 * √(Mk / (n : ℝ)) + √(Mk * δ / (n : ℝ))) <
          ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖} ≤
      2 * Real.exp (-δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrew : √(Mk / (n : ℝ)) + √(Mk / (n : ℝ)) +
      √(Mk * ((n : ℝ) + (n : ℝ)) * δ / (2 * (n : ℝ) * (n : ℝ))) =
      2 * √(Mk / (n : ℝ)) + √(Mk * δ / (n : ℝ)) := by
    have hfrac : Mk * ((n : ℝ) + (n : ℝ)) * δ / (2 * (n : ℝ) * (n : ℝ)) = Mk * δ / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    rw [hfrac]
    ring
  simpa only [hrew] using gretton_mmd_concentration H P P hMk hφ rfl hn hn hδ

/-- **Zwald–Blanchard / Shawe-Taylor–Cristianini non-centered covariance concentration inequality**
(`\label{Blanchard_non_centered_C}`, line 1359). -/
theorem zwald_blanchard_nonCentered_covOp_tail {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (sampleMeasure P n).real
        {X | (2 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) <
          ‖empiricalNonCenteredCovOp H X - nonCenteredCovOp H P‖} ≤
      Real.exp (-δ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  rcases eq_or_lt_of_le hMk0 with rfl | hMk_pos
  · have hzero := featureMap_eq_zero_of_isBoundedKernel_zero H hMk
    have hempty : {X : Fin n → Z |
        (2 * 0 / √(n : ℝ)) * (1 + √(δ / 2)) <
          ‖empiricalNonCenteredCovOp H X - nonCenteredCovOp H P‖} = ∅ := by
      ext X
      simp [empiricalNonCenteredCovOp_def, nonCenteredCovOp_def, hzero]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · let ψ : Z → TauCeti.HilbertSchmidtOp ℝ H H := fun z ↦ outerSq (featureMap H z)
    have hψ_smeas : StronglyMeasurable ψ := continuous_outerSq.comp_stronglyMeasurable hφ
    have hψ_bd : ∀ z, ‖ψ z‖ ≤ Mk := fun z ↦ by
      rw [norm_outerSq, norm_featureMap_sq]
      exact ((isBoundedKernel_iff H).mp hMk).2 z
    let f : (Fin n → Z) → ℝ := fun X ↦ ‖empiricalNonCenteredCovOp H X - nonCenteredCovOp H P‖
    have hf_smeas : StronglyMeasurable f :=
      ((stronglyMeasurable_empiricalNonCenteredCovOp H hφ n).fun_sub
        stronglyMeasurable_const).norm
    have hbd : HasBoundedDifferences f (fun _ : Fin n ↦ 2 * Mk / (n : ℝ)) := by
      rw [hasBoundedDifferences_iff]
      intro i X X' hXX'
      have hdiff : empiricalNonCenteredCovOp H X - empiricalNonCenteredCovOp H X' =
          (n : ℝ)⁻¹ • (ψ (X i) - ψ (X' i)) := by
        simp only [empiricalNonCenteredCovOp_def, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_eq_single i (fun j _ hji ↦ by rw [hXX' j hji, sub_self])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
      calc
        |f X - f X'|
          ≤ ‖(empiricalNonCenteredCovOp H X - nonCenteredCovOp H P) -
              (empiricalNonCenteredCovOp H X' - nonCenteredCovOp H P)‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖empiricalNonCenteredCovOp H X - empiricalNonCenteredCovOp H X'‖ := by
            congr 1; abel
        _ = (n : ℝ)⁻¹ * ‖ψ (X i) - ψ (X' i)‖ := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        _ ≤ (n : ℝ)⁻¹ * (Mk + Mk) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
              (add_le_add (hψ_bd (X i)) (hψ_bd (X' i)))) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 2 * Mk / (n : ℝ) := by ring
    have hmean_f : ∫ X, f X ∂sampleMeasure P n ≤ 2 * Mk / √(n : ℝ) := by
      have h1 : ∫ X, f X ∂sampleMeasure P n ≤ Mk / √(n : ℝ) := by
        simpa [f, empiricalNonCenteredCovOp_def, nonCenteredCovOp_def, ψ] using
          integral_norm_empiricalAvg_sub_le P hψ_smeas hMk0 hψ_bd hn
      have hnonneg : 0 ≤ Mk / √(n : ℝ) := div_nonneg hMk0 (Real.sqrt_nonneg _)
      rw [mul_div_assoc]
      linarith
    let ε : ℝ := (2 * Mk / √(n : ℝ)) * √(δ / 2)
    have hε : 0 ≤ ε := by positivity
    have hsub : {X : Fin n → Z | (2 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) < f X} ⊆
        {X | ε ≤ f X - ∫ X', f X' ∂sampleMeasure P n} := fun X hX ↦ by
      dsimp only [Set.mem_ofPred_eq] at hX ⊢
      have hexp : (2 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) = 2 * Mk / √(n : ℝ) + ε := by
        dsimp [ε]; ring
      linarith
    have htail := (measureReal_mono hsub).trans
      (hbd.measureReal_sub_integral_ge_le (fun _ ↦ P) hf_smeas.measurable hε)
    have hexp_eq : -2 * ε ^ 2 / (∑ _ : Fin n, (2 * Mk / (n : ℝ)) ^ 2) = -δ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hε_sq : ε ^ 2 = (4 * Mk ^ 2 / (n : ℝ)) * (δ / 2) := by
        dsimp [ε]
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
          Real.sq_sqrt (by positivity)]
        ring
      have hsum_c : (∑ _ : Fin n, (2 * Mk / (n : ℝ)) ^ 2) = 4 * Mk ^ 2 / (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, mul_pow]
        field_simp [hn_pos.ne']
        ring
      rw [hε_sq, hsum_c]
      field_simp [hn_pos.ne', hMk_pos.ne']
    rw [← sampleMeasure_def] at htail
    rwa [hexp_eq] at htail

/-- Complement (high-probability) form of `zwald_blanchard_nonCentered_covOp_tail`. -/
theorem zwald_blanchard_nonCentered_covOp_tail_compl {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    1 - Real.exp (-δ) ≤
      (sampleMeasure P n).real
        {X | ‖empiricalNonCenteredCovOp H X - nonCenteredCovOp H P‖ ≤
          (2 * Mk / √(n : ℝ)) * (1 + √(δ / 2))} := by
  have hf_meas : Measurable (fun X : Fin n → Z ↦
      ‖empiricalNonCenteredCovOp H X - nonCenteredCovOp H P‖) :=
    ((stronglyMeasurable_empiricalNonCenteredCovOp H hφ n).fun_sub
      stronglyMeasurable_const).norm.measurable
  have hs_meas : MeasurableSet {X : Fin n → Z |
      (2 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) <
        ‖empiricalNonCenteredCovOp H X - nonCenteredCovOp H P‖} :=
    measurableSet_lt measurable_const hf_meas
  have hcompl : {X : Fin n → Z |
      ‖empiricalNonCenteredCovOp H X - nonCenteredCovOp H P‖ ≤
        (2 * Mk / √(n : ℝ)) * (1 + √(δ / 2))} =
      {X : Fin n → Z |
        (2 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) <
          ‖empiricalNonCenteredCovOp H X - nonCenteredCovOp H P‖}ᶜ := by
    ext X
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hs_meas]
  linarith [zwald_blanchard_nonCentered_covOp_tail H P hMk hφ hn hδ]

end ConcentrationInHilbertSpaces

/-! ### 5. Operator Perturbation Theory -/

section OperatorPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Infinite-dimensional Hoffman–Wielandt / Weyl eigenvalue stability inequality**
(`\label{Hoffmann_inequality}`, line 1394): `|λ_i(A) - λ_i(A + B)| ≤ ‖B‖_{HS}`. -/
theorem hoffman_wielandt_hs (A B : TauCeti.HilbertSchmidtOp ℝ H H) (i : ℕ) :
    |opEigenvalue A i - opEigenvalue (A + B) i| ≤ ‖B‖ := by
  rw [opEigenvalue_def, opEigenvalue_def]
  have h := ContinuousLinearMap.abs_singularValue_sub_singularValue_le
    A.toContinuousLinearMap (A + B).toContinuousLinearMap i
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, sub_add_cancel_left, norm_neg] at h
  exact h.trans (norm_toContinuousLinearMap_le B)

/-- Symmetric difference form of `hoffman_wielandt_hs`: `|λ_i(A) - λ_i(C)| ≤ ‖A - C‖_{HS}`. -/
theorem hoffman_wielandt_hs_sub (A C : TauCeti.HilbertSchmidtOp ℝ H H) (i : ℕ) :
    |opEigenvalue A i - opEigenvalue C i| ≤ ‖A - C‖ := by
  have h := hoffman_wielandt_hs A (C - A) i
  rw [add_sub_cancel, norm_sub_rev] at h
  exact h

/-- **Zwald–Blanchard eigenvector-to-projector norm bound** (`\label{Zwald_Blanchard_Prop}`,
line 1387): for aligned unit vectors `0 ≤ ⟪g, h⟫_ℝ`, `‖g - h‖ ≤ ‖g ⊗ g - h ⊗ h‖_{HS}`. -/
theorem eigenvector_norm_le_projector_hs_norm {g h : H} (hg : ‖g‖ = 1) (hh : ‖h‖ = 1)
    (hgh : 0 ≤ ⟪g, h⟫_ℝ) :
    ‖g - h‖ ≤ ‖outerSq g - outerSq h‖ := by
  have hcs : ⟪g, h⟫_ℝ ≤ 1 := by
    calc
      ⟪g, h⟫_ℝ ≤ ‖g‖ * ‖h‖ := real_inner_le_norm g h
      _ = 1 := by rw [hg, hh, mul_one]
  have hvec_sq : ‖g - h‖ ^ 2 = 2 - 2 * ⟪g, h⟫_ℝ := by
    rw [norm_sub_sq_real, hg, hh]
    ring
  have hop_sq : ‖outerSq g - outerSq h‖ ^ 2 = 2 - 2 * ⟪g, h⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, norm_outerSq, norm_outerSq, inner_outerSq, hg, hh]
    ring
  have hsq_le : ‖g - h‖ ^ 2 ≤ ‖outerSq g - outerSq h‖ ^ 2 := by
    rw [hvec_sq, hop_sq]
    nlinarith [mul_nonneg hgh (sub_nonneg.mpr hcs)]
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

@[simp]
theorem outerSq_unitSign_smul (c : ℝ) (u : H) : outerSq (unitSign c • u) = outerSq u := by
  rw [outerSq_smul, unitSign_sq, one_smul]

/-- Signed Zwald–Blanchard eigenvector-to-projector bound: aligning `g` with `h` via
`s = unitSign ⟪g, h⟫_ℝ` satisfies `‖s • g - h‖ ≤ ‖outerSq g - outerSq h‖`. -/
theorem eigenvector_signed_norm_le_projector_hs_norm {g h : H} (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) :
    ‖unitSign ⟪g, h⟫_ℝ • g - h‖ ≤ ‖outerSq g - outerSq h‖ := by
  have hnorm : ‖unitSign ⟪g, h⟫_ℝ • g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_unitSign, hg, mul_one]
  have hinner : 0 ≤ ⟪unitSign ⟪g, h⟫_ℝ • g, h⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real, unitSign_mul_self]
    exact abs_nonneg _
  have hbound := eigenvector_norm_le_projector_hs_norm hnorm hh hinner
  rwa [outerSq_unitSign_smul] at hbound

/-- **Zwald–Blanchard spectral projector perturbation theorem** (`\label{Zwald_Blanchard_Theo}`,
line 1378): if `A` and `A + B` are symmetric positive semidefinite Hilbert–Schmidt operators with
`0 < λ_r(A)`, `0 < λ_r(A + B)`, and `‖B‖_{HS} < Δ_r(A) / 2`, then
`‖f_r(A)^{⊗ 2} - f_r(A + B)^{⊗ 2}‖_{HS} ≤ 2 ‖B‖_{HS} / Δ_r(A)`. -/
theorem zwald_blanchard_projector_perturbation {A B : TauCeti.HilbertSchmidtOp ℝ H H}
    (hA : IsSymmNonnegHS A) (hAB : IsSymmNonnegHS (A + B)) {r : ℕ}
    (hrA : 0 < opEigenvalue A r) (hrAB : 0 < opEigenvalue (A + B) r)
    (hB : ‖B‖ < spectralHalfGap A r / 2) :
    ‖outerSq (opEigenvec A r) - outerSq (opEigenvec (A + B) r)‖ ≤
      2 * ‖B‖ / spectralHalfGap A r := by
  classical
  let Δ : ℝ := spectralHalfGap A r
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt (mul_nonneg zero_le_two (norm_nonneg B)) (by linarith)
  obtain ⟨s, b, ν, _, hAb, hex⟩ := exists_eigenbasis_of_isSymmNonnegHS hA
  obtain ⟨x, hbx, hνx, hgap⟩ := hex r hrA
  let h : H := opEigenvec (A + B) r
  let μ : ℝ := opEigenvalue (A + B) r
  obtain ⟨hh_norm, hABh⟩ := opEigenvec_spec hAB hrAB
  change (A + B).toContinuousLinearMap h = μ • h at hABh
  have hhoff : |opEigenvalue A r - μ| ≤ ‖B‖ := hoffman_wielandt_hs A B r
  have hcross : ∀ y : s, (μ - ν y) * ⟪b y, h⟫_ℝ = ⟪b y, B.toContinuousLinearMap h⟫_ℝ := by
    intro y
    have hsymm : ⟪b y, A.toContinuousLinearMap h⟫_ℝ = ⟪A.toContinuousLinearMap (b y), h⟫_ℝ :=
      ((isSymmNonnegHS_iff.mp hA).1 (b y) h).symm
    have hB_eq : B.toContinuousLinearMap h = (A + B).toContinuousLinearMap h -
        A.toContinuousLinearMap h := by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply, add_sub_cancel_left]
    rw [hB_eq, inner_sub_right, hABh, hsymm, hAb y, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real]
    ring
  have hgap_B : ∀ y : s, y ≠ x → Δ ≤ |μ - ν y| := fun y hyx ↦ by
    have h1 : 2 * Δ ≤ |ν y - opEigenvalue A r| := hgap y hyx
    have h2 : |ν y - opEigenvalue A r| ≤ |ν y - μ| + |μ - opEigenvalue A r| :=
      abs_sub_le _ _ _
    have h3 : |μ - opEigenvalue A r| = |opEigenvalue A r - μ| := abs_sub_comm _ _
    rw [abs_sub_comm]
    linarith
  have hparseval_h : HasSum (fun y : s ↦ ⟪b y, h⟫_ℝ ^ 2) 1 := by
    have h0 := b.hasSum_inner_mul_inner h h
    have h1 : (fun y : s ↦ ⟪h, b y⟫_ℝ * ⟪b y, h⟫_ℝ) = fun y : s ↦ ⟪b y, h⟫_ℝ ^ 2 :=
      funext fun y ↦ by rw [real_inner_comm h (b y), sq]
    rwa [h1, real_inner_self_eq_norm_sq, hh_norm, one_pow] at h0
  let diag : s → ℝ := fun y ↦ if y = x then ⟪b x, h⟫_ℝ ^ 2 else 0
  have hdiag_sum : HasSum diag (⟪b x, h⟫_ℝ ^ 2) := by
    have h0 : diag x = ⟪b x, h⟫_ℝ ^ 2 := ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
    rw [← h0]
    exact hasSum_single x fun y hy ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq hy
  have htail_sum : HasSum (fun y : s ↦ ⟪b y, h⟫_ℝ ^ 2 - diag y) (1 - ⟪b x, h⟫_ℝ ^ 2) :=
    hparseval_h.sub hdiag_sum
  have hparseval_Bh : HasSum (fun y : s ↦ ⟪b y, B.toContinuousLinearMap h⟫_ℝ ^ 2)
      (‖B.toContinuousLinearMap h‖ ^ 2) := by
    have h0 := b.hasSum_inner_mul_inner (B.toContinuousLinearMap h) (B.toContinuousLinearMap h)
    have h1 : (fun y : s ↦ ⟪B.toContinuousLinearMap h, b y⟫_ℝ *
        ⟪b y, B.toContinuousLinearMap h⟫_ℝ) = fun y : s ↦ ⟪b y, B.toContinuousLinearMap h⟫_ℝ ^ 2 :=
      funext fun y ↦ by rw [real_inner_comm _ (b y), sq]
    rwa [h1, real_inner_self_eq_norm_sq] at h0
  have hbound_sum : HasSum (fun y : s ↦ (Δ ^ 2)⁻¹ * ⟪b y, B.toContinuousLinearMap h⟫_ℝ ^ 2)
      ((Δ ^ 2)⁻¹ * ‖B.toContinuousLinearMap h‖ ^ 2) := HasSum.mul_left (Δ ^ 2)⁻¹ hparseval_Bh
  have hpt_le : ∀ y : s, ⟪b y, h⟫_ℝ ^ 2 - diag y ≤
      (Δ ^ 2)⁻¹ * ⟪b y, B.toContinuousLinearMap h⟫_ℝ ^ 2 := by
    intro y
    by_cases hy : y = x
    · subst hy
      dsimp only [diag]
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), sub_self]
      positivity
    · dsimp only [diag]
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hy), sub_zero]
      have hΔ2 : Δ ^ 2 ≤ (μ - ν y) ^ 2 := by
        rw [← sq_abs (μ - ν y)]
        exact pow_le_pow_left₀ hΔ_pos.le (hgap_B y hy) 2
      have hmul : Δ ^ 2 * ⟪b y, h⟫_ℝ ^ 2 ≤ ⟪b y, B.toContinuousLinearMap h⟫_ℝ ^ 2 := by
        calc
          Δ ^ 2 * ⟪b y, h⟫_ℝ ^ 2
            ≤ (μ - ν y) ^ 2 * ⟪b y, h⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right hΔ2 (sq_nonneg _)
          _ = ((μ - ν y) * ⟪b y, h⟫_ℝ) ^ 2 := by ring
          _ = ⟪b y, B.toContinuousLinearMap h⟫_ℝ ^ 2 := by rw [hcross y]
      exact (le_inv_mul_iff₀ (sq_pos_of_pos hΔ_pos)).mpr hmul
  have hle_Bh : 1 - ⟪b x, h⟫_ℝ ^ 2 ≤ (Δ ^ 2)⁻¹ * ‖B.toContinuousLinearMap h‖ ^ 2 :=
    hasSum_le hpt_le htail_sum hbound_sum
  have hle_B : 1 - ⟪b x, h⟫_ℝ ^ 2 ≤ ‖B‖ ^ 2 / Δ ^ 2 := by
    refine hle_Bh.trans ?_
    have hnorm_Bh : ‖B.toContinuousLinearMap h‖ ≤ ‖B‖ :=
      (norm_toContinuousLinearMap_apply_le B h).trans_eq (by rw [hh_norm, mul_one])
    calc
      (Δ ^ 2)⁻¹ * ‖B.toContinuousLinearMap h‖ ^ 2
        ≤ (Δ ^ 2)⁻¹ * ‖B‖ ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hnorm_Bh 2) (inv_nonneg.mpr (sq_nonneg Δ))
      _ = ‖B‖ ^ 2 / Δ ^ 2 := by ring
  have hop_sq : ‖outerSq (b x) - outerSq h‖ ^ 2 = 2 * (1 - ⟪b x, h⟫_ℝ ^ 2) := by
    rw [norm_sub_sq_real, norm_outerSq, norm_outerSq, inner_outerSq, b.orthonormal.1 x, hh_norm]
    ring
  have hfinal_sq : ‖outerSq (b x) - outerSq h‖ ^ 2 ≤ (2 * ‖B‖ / Δ) ^ 2 := by
    rw [hop_sq]
    have hnn : 0 ≤ ‖B‖ ^ 2 / Δ ^ 2 := by positivity
    calc
      2 * (1 - ⟪b x, h⟫_ℝ ^ 2) ≤ 2 * (‖B‖ ^ 2 / Δ ^ 2) := by linarith
      _ ≤ 4 * (‖B‖ ^ 2 / Δ ^ 2) := by linarith
      _ = (2 * ‖B‖ / Δ) ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hfinal_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  rw [← hbx]
  exact hsqrt

end OperatorPerturbation

end Papers.arxiv_2604_07153
