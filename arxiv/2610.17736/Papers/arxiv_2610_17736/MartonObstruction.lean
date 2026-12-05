module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "Distribution-Dependent Improvements of McDiarmid's
   Inequality via Rényi Divergence", arXiv:2610.17736 (v1), https://arxiv.org/abs/2610.17736.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2610_17736.Defs

import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Section 3 & Remark 2: Obstruction to Dimension-Free Rényi–Marton Inequalities

Formalization of Section 2.2 (lines 92–98), Section 3 (`thm:impossibility`), and Remark 2
(lines 508–510) of `arXiv:2610.17736v1`:

1. **Bounded-differences Marton transport** (`eq:bounded-differences`–`eq:marton-cost`,
   lines 74–98): `abs_integral_sub_le_sum_mul_coupling_disagree` and
   `abs_integral_sub_le_sqrt_sum_sq_mul_martonCostSq`.
2. **Section 3 counterexample & exact evaluations (`eq:counterexample`–`eq:counter-limit`)**:
   `fairCoinProd`, `counterexampleMeasure`, `map_eval_counterexampleMeasure`,
   `probTvDist_map_eval_counterexampleMeasure`, `martonCostSq_counterexampleMeasure`,
   `toReal_renyiDiv_counterexampleMeasure`, `tendsto_toReal_renyiDiv_counterexampleMeasure`,
   `toReal_klDiv_counterexampleMeasure`, and `abs_toReal_klDiv_counterexampleMeasure_sub_le`.
3. **Theorem 1 (`thm:impossibility`, `eq:false-marton`)**:
   `exists_nat_mul_renyiDiv_lt_martonCostSq_counterexample`, `impossibility_marton_renyi`, and
   `impossibility_marton_renyi_pi`.
4. **Remark 2 (lines 508–510)**:
   `allOnesCentered`, `tiltParamCounterexample`, `hasBoundedDifferences_allOnesCentered`,
   `tilted_fairCoinProd_allOnesCentered`, and `impossibility_marton_renyi_tilted`.

## Source correspondence

* `main.tex` (`arXiv:2610.17736v1`):
  - `eq:bounded-differences`–`eq:marton-cost` (Section 2.2, lines 74–98):
    `abs_integral_sub_le_sum_mul_coupling_disagree`,
    `abs_integral_sub_le_sqrt_sum_sq_mul_martonCostSq`.
  - `thm:impossibility`, `eq:false-marton`–`eq:counter-limit` (Section 3, lines 211–260):
    `fairCoinProd`, `counterexampleMeasure`, `martonCostSq_counterexampleMeasure`,
    `tendsto_toReal_renyiDiv_counterexampleMeasure`,
    `abs_toReal_klDiv_counterexampleMeasure_sub_le`,
    `impossibility_marton_renyi`, `impossibility_marton_renyi_pi`.
  - Remark 2 (lines 508–510): `allOnesCentered`, `tiltParamCounterexample`,
    `tilted_fairCoinProd_allOnesCentered`, `impossibility_marton_renyi_tilted`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_17736

/-! ### 1. Bounded-differences Cauchy–Schwarz transport via Marton's cost -/

section MartonTransport

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ ∧
      ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    obtain ⟨hint, heq⟩ := ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ s.cons a ha, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x :=
      funext fun _ ↦ Finset.sum_cons ha
    have ha_int := hg a (Finset.mem_cons_self a s)
    exact ⟨hfun ▸ ha_int.add hint, by rw [hfun, Finset.sum_cons, integral_add ha_int hint, heq]⟩

/-- Weighted Hamming bound (`eq:bounded-differences`): `|f x - f y| ≤ ∑ i, c i * 1_{x i ≠ y i}`. -/
theorem abs_sub_le_sum_mul_indicator_ne {ι : Type*} [Fintype ι] {X : ι → Type*}
    {f : (∀ i, X i) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c) (x y : ∀ i, X i) :
    |f x - f y| ≤
      ∑ i : ι, c i * Set.indicator {p : (∀ j, X j) × (∀ j, X j) | p.1 i ≠ p.2 i} 1 (x, y) := by
  classical
  let Γ : Finset ι := Finset.univ.filter fun i ↦ x i ≠ y i
  have hsp : spliceConfig Γ x y = x :=
    spliceConfig_eq_left_of_eq_outside fun i hi ↦ not_ne_iff.mp (by simpa [Γ] using hi)
  refine (hsp ▸ abs_spliceConfig_sub_le_sum_of_single_site
    (hasBoundedDifferences_iff.mp hbd) Γ x y).trans_eq ?_
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hne : x i ≠ y i <;> simp [Set.indicator, hne]

/-- Coupling expectation-difference bound (Section 2.2, line 95):
`|∫ f ∂ν - ∫ f ∂μ| ≤ ∑ i, c i * γ.real {p | p.1 i ≠ p.2 i}`. -/
theorem abs_integral_sub_le_sum_mul_coupling_disagree {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {ν μ : Measure (∀ i, X i)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure ((∀ i, X i) × (∀ i, X i))} (hγ : TauCeti.IsCoupling γ μ ν)
    {f : (∀ i, X i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    |∫ x, f x ∂ν - ∫ x, f x ∂μ| ≤ ∑ i : ι, c i * γ.real {p | p.1 i ≠ p.2 i} := by
  have _ : Nonempty (∀ i, X i) := nonempty_of_isProbabilityMeasure μ
  let x₀ : ∀ i, X i := Classical.arbitrary _
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let M : ℝ := (∑ i : ι, c i) + |f x₀|
  have hf_bdd (x : ∀ i, X i) : f x ∈ Set.Icc (-M) M := abs_le.mp (hbd.abs_le_sum_add_abs x₀ x)
  have hf_μ : Integrable f μ := integrable_of_mem_Icc hf hf_bdd
  have hf_ν : Integrable f ν := integrable_of_mem_Icc hf hf_bdd
  let D : ι → Set ((∀ i, X i) × (∀ i, X i)) := fun i ↦ toMeasurable γ {p | p.1 i ≠ p.2 i}
  have hp_le (p : (∀ i, X i) × (∀ i, X i)) :
      |f p.2 - f p.1| ≤ ∑ i : ι, c i * (D i).indicator 1 p := by
    rw [abs_sub_comm]
    refine (abs_sub_le_sum_mul_indicator_ne hbd p.1 p.2).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left
      (Set.indicator_le_indicator_of_subset (subset_toMeasurable γ _) (fun _ ↦ zero_le_one) p)
      (hbd.nonneg i)
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum Finset.univ
    (μ := γ) (g := fun i p ↦ c i * (D i).indicator 1 p) fun i _ ↦
      ((integrable_const (1 : ℝ)).indicator (measurableSet_toMeasurable γ _)).const_mul (c i)
  have hdiff_int : Integrable (fun p : (∀ j, X j) × (∀ j, X j) ↦ f p.2 - f p.1) γ :=
    (hγ.integrable_comp_snd hf_ν).sub (hγ.integrable_comp_fst hf_μ)
  have hrewrite : ∫ x, f x ∂ν - ∫ x, f x ∂μ = ∫ p, (f p.2 - f p.1) ∂γ := by
    rw [integral_sub (hγ.integrable_comp_snd hf_ν) (hγ.integrable_comp_fst hf_μ),
      hγ.integral_comp_snd hf.aestronglyMeasurable, hγ.integral_comp_fst hf.aestronglyMeasurable]
  refine (hrewrite ▸ abs_integral_le_integral_abs).trans
    ((integral_mono_ae hdiff_int.abs hsum_int (ae_of_all _ hp_le)).trans ?_)
  rw [hsum_eq]
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [integral_const_mul, integral_indicator_one (measurableSet_toMeasurable γ _),
    measureReal_def, measure_toMeasurable, ← measureReal_def]

/-- Squared expectation-difference transport bound via Marton's cost (Section 2.2, lines 94–97). -/
theorem sq_integral_sub_le_sum_sq_mul_martonCostSq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν μ : Measure (∀ i, X i))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : (∀ i, X i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    (∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2 ≤ (∑ i : ι, c i ^ 2) * martonCostSq ν μ := by
  set C : ℝ := ∑ i : ι, c i ^ 2
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hforall (γ : Measure ((∀ i, X i) × (∀ i, X i))) (hγ : TauCeti.IsCoupling γ μ ν) :
      (∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2 ≤ C * ∑ i : ι, (γ.real {p | p.1 i ≠ p.2 i}) ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      ((abs_integral_sub_le_sum_mul_coupling_disagree hγ hf hbd).trans
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ c fun i ↦ γ.real {p | p.1 i ≠ p.2 i})) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hC_nonneg,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  rcases hC_nonneg.eq_or_lt with hC0 | hC_pos
  · have hzero := hforall (μ.prod ν) (TauCeti.isCoupling_prod μ ν)
    rw [← hC0] at hzero ⊢
    simpa using hzero
  · have hdiv : (∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2 / C ≤ martonCostSq ν μ :=
      le_martonCostSq fun γ hγ ↦ (div_le_iff₀ hC_pos).mpr (by rw [mul_comm]; exact hforall γ hγ)
    exact ((div_le_iff₀ hC_pos).mp hdiv).trans_eq (mul_comm _ _)

/-- **Bounded-differences Cauchy–Schwarz transport inequality** (Section 2.2, lines 94–97):
`|∫ f ∂ν - ∫ f ∂μ| ≤ √((∑ i, c i ^ 2) * martonCostSq ν μ)`. -/
theorem abs_integral_sub_le_sqrt_sum_sq_mul_martonCostSq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν μ : Measure (∀ i, X i))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : (∀ i, X i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c) :
    |∫ x, f x ∂ν - ∫ x, f x ∂μ| ≤ √((∑ i : ι, c i ^ 2) * martonCostSq ν μ) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_integral_sub_le_sum_sq_mul_martonCostSq ν μ hf hbd)

end MartonTransport

/-! ### 2. Counterexample construction and exact evaluations (Section 3) -/

section Counterexample

/-- The all-ones configuration `1^n` in `Fin n → Bool` (`true` representing `1`). -/
def allOnes (n : ℕ) : Fin n → Bool := fun _ ↦ true
/-- Definitional unfolding of `allOnes`. -/
theorem allOnes_def (n : ℕ) : allOnes n = fun _ ↦ true := by rfl
/-- Coordinate evaluation of `allOnes`. -/
@[simp, grind =] theorem allOnes_apply (n : ℕ) (i : Fin n) : allOnes n i = true := by rfl

private lemma two_inv_pow_mul_two_pow (n : ℕ) : (2⁻¹ : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
  rw [← mul_pow]; norm_num

private lemma ofReal_half_eq_inv_two : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma toNNReal_unitInterval_coe {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (unitInterval.toNNReal ⟨r, hr⟩ : ℝ≥0∞) = ENNReal.ofReal r := by
  rw [ENNReal.coe_nnreal_eq]; rfl

private lemma toNNReal_symm_unitInterval_coe {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (unitInterval.toNNReal (unitInterval.symm ⟨r, hr⟩) : ℝ≥0∞) = ENNReal.ofReal (1 - r) := by
  rw [ENNReal.coe_nnreal_eq]; rfl

private lemma sum_fin_bool_split (n : ℕ) {M : Type*} [AddCommMonoid M]
    (f : (Fin n → Bool) → M) (v : M) (hv : ∀ x ≠ allOnes n, f x = v) :
    (∑ x : Fin n → Bool, f x) = f (allOnes n) + (2 ^ n - 1) • v := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (allOnes n)),
    Finset.sum_congr rfl fun x hx ↦ hv x (Finset.ne_of_mem_erase hx), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]

/-- The uniform product reference measure `μ = Ber(1/2)^{⊗ n}` (`eq:counterexample`). -/
noncomputable def fairCoinProd (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
/-- Definitional unfolding of `fairCoinProd`. -/
theorem fairCoinProd_def (n : ℕ) :
    fairCoinProd n =
      Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rfl
/-- `fairCoinProd n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureFairCoinProd (n : ℕ) : IsProbabilityMeasure (fairCoinProd n) := by
  rw [fairCoinProd_def]; infer_instance

private lemma bernoulliMeasure_half_singleton (b : Bool) :
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ ({b} : Set Bool) =
      (2 : ℝ≥0∞)⁻¹ := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) (by simp), toNNReal_symm_unitInterval_coe h12,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ofReal_half_eq_inv_two]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (by simp) (by simp), toNNReal_unitInterval_coe h12, ofReal_half_eq_inv_two]

/-- Every configuration `x : Fin n → Bool` has `fairCoinProd n`-mass `2^{-n}`. -/
@[simp, grind =] theorem fairCoinProd_singleton (n : ℕ) (x : Fin n → Bool) :
    fairCoinProd n {x} = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  rw [fairCoinProd_def, show ({x} : Set (Fin n → Bool)) = Set.univ.pi fun i ↦ {x i} by
    ext y; simp [funext_iff], Measure.pi_pi]
  simp_rw [bernoulliMeasure_half_singleton]; simp

private lemma fairCoinProd_singleton_ofReal (n : ℕ) (x : Fin n → Bool) :
    fairCoinProd n {x} = ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) := by
  rw [fairCoinProd_singleton, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- Real singleton mass `(fairCoinProd n).real {x} = (2⁻¹ : ℝ) ^ n`. -/
@[simp, grind =] theorem fairCoinProd_real_singleton (n : ℕ) (x : Fin n → Bool) :
    (fairCoinProd n).real {x} = (2⁻¹ : ℝ) ^ n := by
  rw [measureReal_def, fairCoinProd_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]

/-- Every single-coordinate marginal of `fairCoinProd n` is `Ber(1/2)`. -/
theorem map_eval_fairCoinProd (n : ℕ) (i : Fin n) :
    (fairCoinProd n).map (· i) =
      bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [fairCoinProd_def]
  exact (measurePreserving_eval
    (μ := fun _ : Fin n ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) i).map_eq

/-- The Section 3 mixture counterexample `ν = (1 - s) μ + s δ_{1^n}` (`eq:counterexample`). -/
noncomputable def counterexampleMeasure (n : ℕ) (s : ℝ) : Measure (Fin n → Bool) :=
  ENNReal.ofReal (1 - s) • fairCoinProd n + ENNReal.ofReal s • Measure.dirac (fun _ : Fin n ↦ true)
/-- Definitional unfolding of `counterexampleMeasure`. -/
theorem counterexampleMeasure_def (n : ℕ) (s : ℝ) :
    counterexampleMeasure n s = ENNReal.ofReal (1 - s) • fairCoinProd n +
      ENNReal.ofReal s • Measure.dirac (fun _ : Fin n ↦ true) := by rfl

/-- `counterexampleMeasure n s` is a probability measure whenever `s ∈ [0, 1]`. -/
theorem isProbabilityMeasure_counterexampleMeasure {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (counterexampleMeasure n s) := by
  refine ⟨?_⟩
  rw [counterexampleMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hs.2) hs.1, sub_add_cancel, ENNReal.ofReal_one]

/-- `counterexampleMeasure n s` is absolutely continuous with respect to `fairCoinProd n`. -/
theorem counterexampleMeasure_absolutelyContinuous (n : ℕ) (s : ℝ) :
    counterexampleMeasure n s ≪ fairCoinProd n := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  rw [counterexampleMeasure_def, add_apply, smul_apply, smul_apply, hμA, smul_zero, zero_add]
  by_cases hmem : (fun _ : Fin n ↦ true) ∈ A
  · exfalso
    have hpos : (0 : ℝ≥0∞) < fairCoinProd n {fun _ : Fin n ↦ true} := by
      rw [fairCoinProd_singleton]; exact ENNReal.pow_pos (by simp) n
    exact (hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hmem))).ne' hμA
  · simp [Measure.dirac_apply' _ hA, hmem]

/-- Singleton mass of `counterexampleMeasure n s` at `1^n` for `s ∈ [0, 1]`. -/
theorem counterexampleMeasure_singleton_allOnes {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    counterexampleMeasure n s {allOnes n} = ENNReal.ofReal ((1 - s) * (2⁻¹ : ℝ) ^ n + s) := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  rw [counterexampleMeasure_def, add_apply, smul_apply, smul_apply, fairCoinProd_singleton_ofReal,
    smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul h1s, allOnes_def,
    Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one,
    ← ENNReal.ofReal_add (mul_nonneg h1s (by positivity)) hs.1]

/-- Singleton mass of `counterexampleMeasure n s` away from `1^n` for `s ∈ [0, 1]`. -/
theorem counterexampleMeasure_singleton_of_ne {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin n → Bool} (hx : x ≠ allOnes n) :
    counterexampleMeasure n s {x} = ENNReal.ofReal ((1 - s) * (2⁻¹ : ℝ) ^ n) := by
  have hnot : (fun _ : Fin n ↦ true) ∉ ({x} : Set (Fin n → Bool)) := by
    rw [Set.mem_singleton_iff, ← allOnes_def]; exact hx.symm
  rw [counterexampleMeasure_def, add_apply, smul_apply, smul_apply, fairCoinProd_singleton_ofReal,
    smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (sub_nonneg.mpr hs.2),
    Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_notMem hnot,
    mul_zero, add_zero]

/-- Real singleton mass of `counterexampleMeasure n s` at `1^n` for `s ∈ [0, 1]`. -/
theorem counterexampleMeasure_real_singleton_allOnes {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (counterexampleMeasure n s).real {allOnes n} = (1 - s) * (2⁻¹ : ℝ) ^ n + s := by
  rw [measureReal_def, counterexampleMeasure_singleton_allOnes hs,
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (by positivity)) hs.1)]

/-- Real singleton mass of `counterexampleMeasure n s` away from `1^n` for `s ∈ [0, 1]`. -/
theorem counterexampleMeasure_real_singleton_of_ne {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin n → Bool} (hx : x ≠ allOnes n) :
    (counterexampleMeasure n s).real {x} = (1 - s) * (2⁻¹ : ℝ) ^ n := by
  rw [measureReal_def, counterexampleMeasure_singleton_of_ne hs hx,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hs.2) (by positivity))]

/-- Each coordinate marginal of `counterexampleMeasure n s` is `Ber((1 + s) / 2)` (line 229). -/
theorem map_eval_counterexampleMeasure {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    (counterexampleMeasure n s).map (· i) =
      bernoulliMeasure true false ⟨(1 + s) / 2, by linarith [hs.1], by linarith [hs.2]⟩ := by
  have heval : Measurable (fun x : Fin n → Bool ↦ x i) := measurable_pi_apply i
  have h1s : (1 + s) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [Measure.ext_iff_singleton]
  intro b
  rw [Measure.map_apply heval (measurableSet_singleton b), counterexampleMeasure_def, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← Measure.map_apply heval (measurableSet_singleton b), map_eval_fairCoinProd,
    bernoulliMeasure_half_singleton, ← ofReal_half_eq_inv_two]
  cases b
  · rw [Measure.dirac_apply' _ (heval (measurableSet_singleton false)),
      Set.indicator_of_notMem (by simp), mul_zero, add_zero,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) (by simp),
      toNNReal_symm_unitInterval_coe h1s, ← ENNReal.ofReal_mul (sub_nonneg.mpr hs.2)]
    ring_nf
  · rw [Measure.dirac_apply_of_mem (by simp), mul_one,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) (by simp) (by simp),
      toNNReal_unitInterval_coe h1s, ← ENNReal.ofReal_mul (sub_nonneg.mpr hs.2),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hs.2) (by norm_num)) hs.1]
    ring_nf

private lemma probTvDist_bernoulliMeasure_bool (p q : unitInterval) :
    probTvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) = |(p : ℝ) - q| := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine le_antisymm (ciSup_le fun B ↦ ?_) ?_
  · rw [ciSup_pos (MeasurableSet.of_discrete (s := B))]
    classical
    rw [bernoulliMeasure_real_apply p (MeasurableSet.of_discrete (s := B)),
      bernoulliMeasure_real_apply q (MeasurableSet.of_discrete (s := B))]
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B <;> simp [ht, hf, abs_sub_comm]
  · have hbdd : BddAbove (Set.range fun B : Set Bool ↦ ⨆ (_ : MeasurableSet B),
        |(bernoulliMeasure true false p).real B - (bernoulliMeasure true false q).real B|) := by
      refine ⟨1, ?_⟩; rintro _ ⟨B, rfl⟩; dsimp only
      rw [ciSup_pos (MeasurableSet.of_discrete (s := B))]
      exact (abs_measureReal_sub_le_probTvDist _ _ (MeasurableSet.of_discrete (s := B))).trans
        (probTvDist_le_one _ _)
    have htrue : |(p : ℝ) - q| = ⨆ (_ : MeasurableSet ({true} : Set Bool)),
        |(bernoulliMeasure true false p).real {true} -
          (bernoulliMeasure true false q).real {true}| := by
      rw [ciSup_pos (measurableSet_singleton true)]; simp
    exact htrue ▸ le_ciSup hbdd {true}

/-- Exact single-coordinate marginal TV distance `‖μ_i - ν_i‖_TV = s / 2` (`eq:marginal-lower`). -/
theorem probTvDist_map_eval_counterexampleMeasure {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    probTvDist ((fairCoinProd n).map (· i)) ((counterexampleMeasure n s).map (· i)) = s / 2 := by
  rw [map_eval_fairCoinProd, map_eval_counterexampleMeasure hs, probTvDist_bernoulliMeasure_bool]
  change |(1 / 2 : ℝ) - (1 + s) / 2| = s / 2
  rw [show (1 / 2 : ℝ) - (1 + s) / 2 = -(s / 2) by ring, abs_neg,
    abs_of_nonneg (div_nonneg hs.1 zero_le_two)]

/-- Marginal coupling lower bound `γ(X_i ≠ Y_i) ≥ s / 2` for every coupling (`eq:marginal-lower`).
-/
theorem coupling_disagree_counterexampleMeasure_ge {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {γ : Measure ((Fin n → Bool) × (Fin n → Bool))}
    (hγ : TauCeti.IsCoupling γ (fairCoinProd n) (counterexampleMeasure n s)) (i : Fin n) :
    s / 2 ≤ γ.real {p | p.1 i ≠ p.2 i} := by
  have _ : IsProbabilityMeasure (counterexampleMeasure n s) :=
    isProbabilityMeasure_counterexampleMeasure hs
  rw [← probTvDist_map_eval_counterexampleMeasure hs i]
  exact probTvDist_map_le_coupling_disagree hγ i

/-- Optimal coupling of `fairCoinProd n` and `counterexampleMeasure n s` (lines 238–244). -/
noncomputable def counterexampleCoupling (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Measure ((Fin n → Bool) × (Fin n → Bool)) :=
  ((fairCoinProd n).prod (bernoulliMeasure true false ⟨s, hs⟩)).map
    fun q ↦ (q.1, if q.2 then (fun _ : Fin n ↦ true) else q.1)
/-- Definitional unfolding of `counterexampleCoupling`. -/
theorem counterexampleCoupling_def (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    counterexampleCoupling n hs =
      ((fairCoinProd n).prod (bernoulliMeasure true false ⟨s, hs⟩)).map
        fun q ↦ (q.1, if q.2 then (fun _ : Fin n ↦ true) else q.1) := by rfl

/-- `counterexampleCoupling n hs` couples `fairCoinProd n` and `counterexampleMeasure n s`. -/
theorem isCoupling_counterexampleCoupling (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.IsCoupling (counterexampleCoupling n hs)
      (fairCoinProd n) (counterexampleMeasure n s) := by
  let g : (Fin n → Bool) × Bool → (Fin n → Bool) :=
    fun q ↦ if q.2 then (fun _ : Fin n ↦ true) else q.1
  have hg : Measurable g := Measurable.of_discrete
  refine TauCeti.isCoupling_map_prodMk_of_aemeasurable measurable_fst.aemeasurable
    hg.aemeasurable Measure.fst_prod ?_
  rw [Measure.ext_iff_singleton]
  intro x
  rw [Measure.map_apply hg (measurableSet_singleton x),
    Measure.prod_apply_symm (hg (measurableSet_singleton x)), lintegral_fintype, Fintype.sum_bool,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) (by simp) (by simp),
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) (by simp),
    toNNReal_unitInterval_coe hs, toNNReal_symm_unitInterval_coe hs]
  have hfalse : ((fun y : Fin n → Bool ↦ (y, false)) ⁻¹' (g ⁻¹' {x})) = {x} := by ext y; simp [g]
  have htrue : fairCoinProd n ((fun y : Fin n → Bool ↦ (y, true)) ⁻¹' (g ⁻¹' {x})) =
      Measure.dirac (fun _ : Fin n ↦ true) {x} := by
    by_cases hx : x = fun _ : Fin n ↦ true
    · subst hx
      rw [show ((fun y : Fin n → Bool ↦ (y, true)) ⁻¹' (g ⁻¹' {fun _ ↦ true})) = Set.univ by
          ext y; simp [g], measure_univ, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    · rw [show ((fun y : Fin n → Bool ↦ (y, true)) ⁻¹' (g ⁻¹' {x})) = ∅ by
          ext y; simp [g, Ne.symm hx], measure_empty,
        Measure.dirac_apply' _ (measurableSet_singleton x),
        Set.indicator_of_notMem (by simpa using Ne.symm hx)]
  rw [htrue, hfalse, counterexampleMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, add_comm, mul_comm (Measure.dirac _ {x}), mul_comm (fairCoinProd n {x})]

/-- Coordinate disagreement probability `γ(X_i ≠ Y_i) = s / 2` (Section 3, line 242). -/
theorem counterexampleCoupling_real_disagree {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    (counterexampleCoupling n hs).real {p | p.1 i ≠ p.2 i} = s / 2 := by
  let φ : (Fin n → Bool) × Bool → (Fin n → Bool) × (Fin n → Bool) :=
    fun q ↦ (q.1, if q.2 then (fun _ : Fin n ↦ true) else q.1)
  have hφ : Measurable φ := Measurable.of_discrete
  have hD : MeasurableSet {p : (Fin n → Bool) × (Fin n → Bool) | p.1 i ≠ p.2 i} :=
    MeasurableSet.of_discrete
  rw [measureReal_def, counterexampleCoupling_def, Measure.map_apply hφ hD,
    Measure.prod_apply_symm (hφ hD), lintegral_fintype, Fintype.sum_bool,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) (by simp) (by simp),
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) (by simp),
    toNNReal_unitInterval_coe hs]
  have hfalse : ((fun y : Fin n → Bool ↦ (y, false)) ⁻¹' (φ ⁻¹' {p | p.1 i ≠ p.2 i})) = ∅ := by
    ext y; simp [φ]
  have htrue : ((fun y : Fin n → Bool ↦ (y, true)) ⁻¹' (φ ⁻¹' {p | p.1 i ≠ p.2 i})) =
      (fun y : Fin n → Bool ↦ y i) ⁻¹' ({false} : Set Bool) := by
    ext y; cases hy : y i <;> simp [φ, hy]
  have hμ_false : fairCoinProd n ((fun y : Fin n → Bool ↦ y i) ⁻¹' ({false} : Set Bool)) =
      (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton false),
      map_eval_fairCoinProd, bernoulliMeasure_half_singleton]
  rw [hfalse, measure_empty, zero_mul, add_zero, htrue, hμ_false, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hs.1, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- **Exact Marton transportation cost (`eq:counter-cost`)**:
`martonCostSq (counterexampleMeasure n s) (fairCoinProd n) = n * s ^ 2 / 4` for `s ∈ [0, 1]`. -/
theorem martonCostSq_counterexampleMeasure {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    martonCostSq (counterexampleMeasure n s) (fairCoinProd n) = (n : ℝ) * s ^ 2 / 4 := by
  have _ : IsProbabilityMeasure (counterexampleMeasure n s) :=
    isProbabilityMeasure_counterexampleMeasure hs
  refine le_antisymm
    ((martonCostSq_le_of_isCoupling (isCoupling_counterexampleCoupling n hs)).trans_eq ?_)
    ((le_of_eq ?_).trans (sum_probTvDist_sq_le_martonCostSq _ _))
  · simp_rw [counterexampleCoupling_real_disagree hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  · simp_rw [probTvDist_map_eval_counterexampleMeasure hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact Hellinger integral of `(counterexampleMeasure n s, fairCoinProd n)` for `s ∈ (0, 1)`
and `α > 0`. -/
theorem hellingerIntegral_counterexampleMeasure {n : ℕ} {s α : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) :
    InformationTheory.hellingerIntegral α (counterexampleMeasure n s) (fairCoinProd n) =
      ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ n) * (1 - s) ^ α +
        (2⁻¹ : ℝ) ^ n * (1 - s + s * (2 : ℝ) ^ n) ^ α) := by
  classical
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hp_pos : 0 < (2⁻¹ : ℝ) ^ n := by positivity
  have hR_pos : 0 < 1 - s + s * (2 : ℝ) ^ n := add_pos h1s (mul_pos hs.1 (by positivity))
  have h2 := two_inv_pow_mul_two_pow n
  have hcancel (u : ℝ) : u ^ α * ((2⁻¹ : ℝ) ^ n) ^ α * ((2⁻¹ : ℝ) ^ n) ^ (1 - α) =
      (2⁻¹ : ℝ) ^ n * u ^ α := by
    rw [mul_assoc, ← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one, mul_comm]
  rw [InformationTheory.hellingerIntegral_fintype_of_ac hα
    (counterexampleMeasure_absolutelyContinuous n s),
    show Finset.univ.filter (fun x : Fin n → Bool ↦ 0 < fairCoinProd n {x}) = Finset.univ by
      ext x; simp [fairCoinProd_singleton, ENNReal.pow_pos],
    sum_fin_bool_split n _ (ENNReal.ofReal ((2⁻¹ : ℝ) ^ n * (1 - s) ^ α))]
  · have hmul : (1 - s) * (2⁻¹ : ℝ) ^ n + s = (1 - s + s * (2 : ℝ) ^ n) * (2⁻¹ : ℝ) ^ n := by
      linear_combination -s * h2
    have hhead : (counterexampleMeasure n s {allOnes n}) ^ α *
        (fairCoinProd n {allOnes n}) ^ (1 - α) =
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ n * (1 - s + s * (2 : ℝ) ^ n) ^ α) := by
      rw [counterexampleMeasure_singleton_allOnes hsIcc, fairCoinProd_singleton_ofReal, hmul,
        ENNReal.ofReal_rpow_of_pos (mul_pos hR_pos hp_pos), ENNReal.ofReal_rpow_of_pos hp_pos,
        ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hR_pos.le hp_pos.le, hcancel]
    have h1p : 0 ≤ 1 - (2⁻¹ : ℝ) ^ n := sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
    rw [hhead, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))),
      show ((2 : ℝ) ^ n - 1) * ((2⁻¹ : ℝ) ^ n * (1 - s) ^ α) =
        (1 - (2⁻¹ : ℝ) ^ n) * (1 - s) ^ α by linear_combination (1 - s) ^ α * h2,
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg h1p (by positivity)), add_comm]
  · intro x hx
    rw [counterexampleMeasure_singleton_of_ne hsIcc hx, fairCoinProd_singleton_ofReal,
      ENNReal.ofReal_rpow_of_pos (mul_pos h1s hp_pos), ENNReal.ofReal_rpow_of_pos hp_pos,
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow h1s.le hp_pos.le, hcancel]

/-- **Closed-form Rényi divergence** (lines 251–252) for `s ∈ (0, 1)` and `α ∈ (0, 1)`. -/
theorem toReal_renyiDiv_counterexampleMeasure {n : ℕ} {s α : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (InformationTheory.renyiDiv (ENNReal.ofReal α)
      (counterexampleMeasure n s) (fairCoinProd n)).toReal =
      (1 / (α - 1)) * Real.log ((1 - (2⁻¹ : ℝ) ^ n) * (1 - s) ^ α +
        (2⁻¹ : ℝ) ^ n * (1 - s + s * (2 : ℝ) ^ n) ^ α) := by
  have _ : IsProbabilityMeasure (counterexampleMeasure n s) :=
    isProbabilityMeasure_counterexampleMeasure ⟨hs.1.le, hs.2.le⟩
  set H : ℝ := (1 - (2⁻¹ : ℝ) ^ n) * (1 - s) ^ α +
    (2⁻¹ : ℝ) ^ n * (1 - s + s * (2 : ℝ) ^ n) ^ α
  have h1p : 0 ≤ 1 - (2⁻¹ : ℝ) ^ n := sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
  have hR : 0 < 1 - s + s * (2 : ℝ) ^ n := add_pos (sub_pos.mpr hs.2) (mul_pos hs.1 (by positivity))
  have hH_pos : 0 < H :=
    add_pos_of_nonneg_of_pos (mul_nonneg h1p (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) α).le)
      (mul_pos (by positivity) (Real.rpow_pos_of_pos hR α))
  have hhell := hellingerIntegral_counterexampleMeasure (n := n) hs hα.1
  have hH_le_one : H ≤ 1 := by
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top
      (hhell ▸ InformationTheory.hellingerIntegral_le_one hα.2.le)
    rwa [ENNReal.toReal_ofReal hH_pos.le, ENNReal.toReal_one] at htr
  have hval_nonneg : 0 ≤ (α - 1)⁻¹ * Real.log H :=
    mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (by linarith [hα.2]))
      (Real.log_nonpos hH_pos.le hH_le_one)
  rw [InformationTheory.renyiDiv_ofReal hα.1 hα.2.ne, hhell, ENNReal.log_ofReal_of_pos hH_pos,
    ← EReal.coe_mul, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hval_nonneg, one_div]

/-- Integer-exponent variant of `toReal_renyiDiv_counterexampleMeasure` matching `2^{-n}` in TeX. -/
theorem toReal_renyiDiv_counterexampleMeasure_zpow {n : ℕ} {s α : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (InformationTheory.renyiDiv (ENNReal.ofReal α)
      (counterexampleMeasure n s) (fairCoinProd n)).toReal =
      (1 / (α - 1)) * Real.log ((1 - (2 : ℝ) ^ (-(n : ℤ))) * (1 - s) ^ α +
        (2 : ℝ) ^ (-(n : ℤ)) * (1 - s + s * (2 : ℝ) ^ n) ^ α) := by
  rw [toReal_renyiDiv_counterexampleMeasure hs hα, zpow_neg, zpow_natCast, inv_pow]

/-- **Asymptotic Rényi divergence limit (`eq:counter-limit`)**: as `n → ∞`,
`D_α(counterexampleMeasure n s ‖ fairCoinProd n) → -(α / (1 - α)) * log (1 - s)`. -/
theorem tendsto_toReal_renyiDiv_counterexampleMeasure {s α : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (InformationTheory.renyiDiv (ENNReal.ofReal α)
        (counterexampleMeasure n s) (fairCoinProd n)).toReal)
      atTop (𝓝 (-(α / (1 - α)) * Real.log (1 - s))) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hpow_zero : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hdecay : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (α - 1)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hα.2]))
  have hinner : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * (1 - s) + s) atTop (𝓝 s) := by
    simpa using (hpow_zero.mul_const (1 - s)).add_const s
  have hsecond_eq (n : ℕ) : (2⁻¹ : ℝ) ^ n * (1 - s + s * (2 : ℝ) ^ n) ^ α =
      ((2 : ℝ) ^ (α - 1)) ^ n * ((2⁻¹ : ℝ) ^ n * (1 - s) + s) ^ α := by
    have hsplit : 1 - s + s * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ((2⁻¹ : ℝ) ^ n * (1 - s) + s) := by
      linear_combination -(1 - s) * two_inv_pow_mul_two_pow n
    have hpow_rpow : (2⁻¹ : ℝ) ^ n * ((2 : ℝ) ^ n) ^ α = ((2 : ℝ) ^ (α - 1)) ^ n := by
      rw [← Real.rpow_natCast (2⁻¹ : ℝ) n, show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by
          rw [Real.rpow_neg_one], ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (α - 1)) n, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rw [hsplit, Real.mul_rpow (by positivity)
      (add_nonneg (mul_nonneg (by positivity) h1s.le) hs.1.le), ← mul_assoc, hpow_rpow]
  have hsecond : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * (1 - s + s * (2 : ℝ) ^ n) ^ α)
      atTop (𝓝 0) := by
    simp_rw [hsecond_eq]; simpa using hdecay.mul (hinner.rpow_const (Or.inl hs.1.ne'))
  have hfirst : Tendsto (fun n : ℕ ↦ (1 - (2⁻¹ : ℝ) ^ n) * (1 - s) ^ α)
      atTop (𝓝 ((1 - s) ^ α)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_zero).mul_const ((1 - s) ^ α)
  have hsum : Tendsto (fun n : ℕ ↦ (1 - (2⁻¹ : ℝ) ^ n) * (1 - s) ^ α +
      (2⁻¹ : ℝ) ^ n * (1 - s + s * (2 : ℝ) ^ n) ^ α) atTop (𝓝 ((1 - s) ^ α)) := by
    simpa only [add_zero] using hfirst.add hsecond
  simp_rw [toReal_renyiDiv_counterexampleMeasure hs hα]
  rw [show -(α / (1 - α)) * Real.log (1 - s) = (1 / (α - 1)) * Real.log ((1 - s) ^ α) by
    rw [Real.log_rpow h1s]
    field_simp [show α - 1 ≠ 0 by linarith [hα.2], show 1 - α ≠ 0 by linarith [hα.2]]; ring]
  exact (hsum.log (Real.rpow_pos_of_pos h1s α).ne').const_mul (1 / (α - 1))

/-- Extended-nonnegative limit form of `eq:counter-limit`. -/
theorem tendsto_renyiDiv_counterexampleMeasure {s α : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ InformationTheory.renyiDiv (ENNReal.ofReal α)
        (counterexampleMeasure n s) (fairCoinProd n))
      atTop (𝓝 (ENNReal.ofReal (-(α / (1 - α)) * Real.log (1 - s)))) := by
  have heq : (fun n : ℕ ↦ InformationTheory.renyiDiv (ENNReal.ofReal α)
      (counterexampleMeasure n s) (fairCoinProd n)) = fun n : ℕ ↦
      ENNReal.ofReal ((InformationTheory.renyiDiv (ENNReal.ofReal α)
        (counterexampleMeasure n s) (fairCoinProd n)).toReal) := funext fun n ↦ by
    have _ : IsProbabilityMeasure (counterexampleMeasure n s) :=
      isProbabilityMeasure_counterexampleMeasure ⟨hs.1.le, hs.2.le⟩
    exact (ENNReal.ofReal_toReal (renyiDiv_ofReal_ne_top_of_ac
      (counterexampleMeasure_absolutelyContinuous n s) hα.2)).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_toReal_renyiDiv_counterexampleMeasure hs hα)

/-- Closed-form Kullback–Leibler divergence `D(counterexampleMeasure n s ‖ fairCoinProd n)`. -/
theorem toReal_klDiv_counterexampleMeasure {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (InformationTheory.klDiv (counterexampleMeasure n s) (fairCoinProd n)).toReal =
      (1 - (2⁻¹ : ℝ) ^ n) * (1 - s) * Real.log (1 - s) +
        ((1 - s) * (2⁻¹ : ℝ) ^ n + s) * Real.log (1 - s + s * (2 : ℝ) ^ n) := by
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have _ : IsProbabilityMeasure (counterexampleMeasure n s) :=
    isProbabilityMeasure_counterexampleMeasure hsIcc
  have hμ_ne (x : Fin n → Bool) : fairCoinProd n {x} ≠ 0 := by
    rw [fairCoinProd_singleton]; exact (ENNReal.pow_pos (by simp) n).ne'
  have h2 := two_inv_pow_mul_two_pow n
  rw [InformationTheory.toReal_klDiv_of_measure_eq
      (counterexampleMeasure_absolutelyContinuous n s) (by rw [measure_univ, measure_univ]),
    integral_fintype Integrable.of_finite,
    sum_fin_bool_split n _ (((1 - s) * (2⁻¹ : ℝ) ^ n) * Real.log (1 - s))]
  · have hnum_pos : 0 < (1 - s) * (2⁻¹ : ℝ) ^ n + s :=
      add_pos (mul_pos (sub_pos.mpr hs.2) (by positivity)) hs.1
    have hhead : (counterexampleMeasure n s).real {allOnes n} •
        llr (counterexampleMeasure n s) (fairCoinProd n) (allOnes n) =
        ((1 - s) * (2⁻¹ : ℝ) ^ n + s) * Real.log (1 - s + s * (2 : ℝ) ^ n) := by
      rw [smul_eq_mul, counterexampleMeasure_real_singleton_allOnes hsIcc, llr_def]; dsimp only
      rw [Measure.rnDeriv_eq_measure_singleton_div (hμ_ne _) (measure_ne_top _ _),
        counterexampleMeasure_singleton_allOnes hsIcc, fairCoinProd_singleton_ofReal,
        ← ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.toReal_ofReal (div_nonneg hnum_pos.le (by positivity))]
      congr 2; rw [div_eq_iff (by positivity)]; linear_combination -s * h2
    rw [hhead, nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    linear_combination (1 - s) * Real.log (1 - s) * h2
  · intro x hx
    have h1s_pos : 0 < (1 - s) * (2⁻¹ : ℝ) ^ n := mul_pos (sub_pos.mpr hs.2) (by positivity)
    rw [smul_eq_mul, counterexampleMeasure_real_singleton_of_ne hsIcc hx, llr_def]; dsimp only
    rw [Measure.rnDeriv_eq_measure_singleton_div (hμ_ne _) (measure_ne_top _ _),
      counterexampleMeasure_singleton_of_ne hsIcc hx, fairCoinProd_singleton_ofReal,
      ← ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.toReal_ofReal (div_nonneg h1s_pos.le (by positivity)),
      mul_div_cancel_right₀ _ (by positivity)]

private lemma mul_log_mem_Icc_of_mem_Ioc {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    u * Real.log u ∈ Set.Icc (-1 : ℝ) 0 := by
  refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hu.1.le (Real.log_nonpos hu.1.le hu.2)⟩
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hu.1)) hu.1.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hu.1.ne', mul_one, mul_neg] at hmul
  linarith [hu.1]

/-- **Linear KL growth `D(ν ‖ μ) = s n log 2 + O(1)`** (Section 3, line 259):
`|(klDiv (counterexampleMeasure n s) (fairCoinProd n)).toReal - s * n * log 2| ≤ 2`. -/
theorem abs_toReal_klDiv_counterexampleMeasure_sub_le (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    |(InformationTheory.klDiv (counterexampleMeasure n s) (fairCoinProd n)).toReal -
      s * (n : ℝ) * Real.log 2| ≤ 2 := by
  rw [toReal_klDiv_counterexampleMeasure hs]
  set p : ℝ := (2⁻¹ : ℝ) ^ n
  set u : ℝ := (1 - s) * p + s
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le_one : p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hu_pos : 0 < u := add_pos (mul_pos (sub_pos.mpr hs.2) hp_pos) hs.1
  have hu_le_one : u ≤ 1 := by dsimp [u]; nlinarith [hs.2, hp_le_one]
  have h2p : (2 : ℝ) ^ n * p = 1 := by rw [mul_comm]; exact two_inv_pow_mul_two_pow n
  have hlog_split : Real.log (1 - s + s * (2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 + Real.log u := by
    have hprod : 1 - s + s * (2 : ℝ) ^ n = (2 : ℝ) ^ n * u := by
      dsimp [u]; linear_combination -(1 - s) * h2p
    rw [hprod, Real.log_mul (by positivity) hu_pos.ne', Real.log_pow]
  rw [show (1 - p) * (1 - s) * Real.log (1 - s) + u * Real.log (1 - s + s * (2 : ℝ) ^ n) -
      s * (n : ℝ) * Real.log 2 = (1 - p) * ((1 - s) * Real.log (1 - s)) +
      (1 - s) * ((n : ℝ) * p) * Real.log 2 + u * Real.log u by rw [hlog_split]; dsimp [u]; ring]
  have h1 := mul_log_mem_Icc_of_mem_Ioc (u := 1 - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
  have h2 := mul_log_mem_Icc_of_mem_Ioc (u := u) ⟨hu_pos, hu_le_one⟩
  have hnp_le : (n : ℝ) * p ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      hp_pos.le).trans_eq h2p
  have hmid_nonneg : 0 ≤ (1 - s) * ((n : ℝ) * p) * Real.log 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) (by positivity))
      (Real.log_nonneg (by norm_num))
  have hmid_le : (1 - s) * ((n : ℝ) * p) * Real.log 2 ≤ 2 := by
    have hle1 : (1 - s) * ((n : ℝ) * p) ≤ 1 := by nlinarith [hs.1, hs.2, hnp_le, hp_pos]
    exact ((mul_le_mul_of_nonneg_right hle1 (Real.log_nonneg (by norm_num))).trans_eq
      (one_mul _)).trans ((Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num))
  refine abs_le.mpr ⟨by nlinarith [h1.1, h1.2, h2.1, hp_pos, hp_le_one], ?_⟩
  have h1_ub : (1 - p) * ((1 - s) * Real.log (1 - s)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp_le_one) h1.2
  linarith [h2.2]

end Counterexample

/-! ### 3. Theorem 1: Impossibility of a dimension-free Rényi–Marton inequality -/

section Impossibility

/-- Quantitative fixed-`s` divergence behind Theorem 1 (`eq:counter-cost` vs. `eq:counter-limit`):
for any `α, s ∈ (0, 1)` and `A : ℝ`, `A * D_α(ν ‖ μ) < martonCostSq ν μ` for all large `n`. -/
theorem exists_nat_mul_renyiDiv_lt_martonCostSq_counterexample {α s : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (A : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N,
      A * (InformationTheory.renyiDiv (ENNReal.ofReal α)
          (counterexampleMeasure n s) (fairCoinProd n)).toReal <
        martonCostSq (counterexampleMeasure n s) (fairCoinProd n) := by
  let L : ℝ := A * (-(α / (1 - α)) * Real.log (1 - s))
  have hev : ∀ᶠ n : ℕ in atTop, A * (InformationTheory.renyiDiv (ENNReal.ofReal α)
      (counterexampleMeasure n s) (fairCoinProd n)).toReal < L + 1 :=
    ((tendsto_toReal_renyiDiv_counterexampleMeasure hs hα).const_mul A).eventually
      (gt_mem_nhds (lt_add_one L))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  have hs_pos : 0 < s ^ 2 / 4 := div_pos (sq_pos_of_pos hs.1) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((L + 1) / (s ^ 2 / 4))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [martonCostSq_counterexampleMeasure ⟨hs.1.le, hs.2.le⟩]
  have hmul := (div_lt_iff₀ hs_pos).mp
    (hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)))
  exact (hN₁ n ((le_max_left N₁ N₂).trans hn)).trans (by linarith)

/-- **Theorem 1 (`thm:impossibility`, `eq:false-marton`) on Boolean product spaces**:
for every `α ∈ (0, 1)`, no dimension-free constant `A : ℝ` satisfies
`martonCostSq ν (Measure.pi μ) ≤ A * D_α(ν ‖ Measure.pi μ)` across `μ` and `ν ≪ Measure.pi μ`. -/
theorem impossibility_marton_renyi {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ A : ℝ, ∀ (n : ℕ) (μ : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
      (ν : Measure (Fin n → Bool)) [IsProbabilityMeasure ν],
      ν ≪ Measure.pi μ →
        martonCostSq ν (Measure.pi μ) ≤
          A * (InformationTheory.renyiDiv (ENNReal.ofReal α) ν (Measure.pi μ)).toReal := by
  rintro ⟨A, hA⟩
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨N, hN⟩ := exists_nat_mul_renyiDiv_lt_martonCostSq_counterexample hα hs A
  have _ : IsProbabilityMeasure (counterexampleMeasure N (1 / 2)) :=
    isProbabilityMeasure_counterexampleMeasure ⟨hs.1.le, hs.2.le⟩
  exact (hN N le_rfl).not_ge
    (hA N (fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      (counterexampleMeasure N (1 / 2)) (counterexampleMeasure_absolutelyContinuous N (1 / 2)))

/-- **Theorem 1 (`thm:impossibility`, `eq:false-marton`) over general finite product spaces**. -/
theorem impossibility_marton_renyi_pi {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ A : ℝ, ∀ (n : ℕ) (X : Fin n → Type) [∀ i, MeasurableSpace (X i)]
      (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
      (ν : Measure (∀ i, X i)) [IsProbabilityMeasure ν],
      ν ≪ Measure.pi μ →
        martonCostSq ν (Measure.pi μ) ≤
          A * (InformationTheory.renyiDiv (ENNReal.ofReal α) ν (Measure.pi μ)).toReal :=
  fun ⟨A, hA⟩ ↦ impossibility_marton_renyi hα ⟨A, fun n μ _ ν _ hνμ ↦ hA n (fun _ ↦ Bool) μ ν hνμ⟩

end Impossibility

/-! ### 4. Remark 2: Obstruction among exponential tilts of bounded-differences functions -/

section Remark2

/-- The centered indicator observable `g(x^n) = 1_{x^n = 1^n} - 2^{-n}` from Remark 2 (line 509). -/
noncomputable def allOnesCentered (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (if x = (fun _ : Fin n ↦ true) then 1 else 0) - (2⁻¹ : ℝ) ^ n
/-- Definitional unfolding of `allOnesCentered`. -/
theorem allOnesCentered_def (n : ℕ) (x : Fin n → Bool) :
    allOnesCentered n x = (if x = (fun _ : Fin n ↦ true) then 1 else 0) - (2⁻¹ : ℝ) ^ n := by rfl
/-- Measurability of `allOnesCentered n`. -/
theorem measurable_allOnesCentered (n : ℕ) : Measurable (allOnesCentered n) :=
  Measurable.of_discrete

/-- `allOnesCentered n` has expectation zero under `fairCoinProd n`. -/
theorem integral_allOnesCentered_fairCoinProd (n : ℕ) :
    ∫ x, allOnesCentered n x ∂fairCoinProd n = 0 := by
  rw [integral_fintype Integrable.of_finite,
    sum_fin_bool_split n _ (-((2⁻¹ : ℝ) ^ n * (2⁻¹ : ℝ) ^ n))]
  · rw [smul_eq_mul, fairCoinProd_real_singleton, allOnesCentered_def, allOnes_def,
      ite_eq_left rfl, nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    linear_combination -(2⁻¹ : ℝ) ^ n * two_inv_pow_mul_two_pow n
  · intro x hx
    have hne : x ≠ fun _ : Fin n ↦ true := by rwa [allOnes_def] at hx
    rw [smul_eq_mul, fairCoinProd_real_singleton, allOnesCentered_def, ite_eq_right hne]; ring

/-- `allOnesCentered n` satisfies `1`-bounded differences on every coordinate (Remark 2). -/
theorem hasBoundedDifferences_allOnesCentered (n : ℕ) :
    HasBoundedDifferences (allOnesCentered n) (fun _ : Fin n ↦ (1 : ℝ)) := by
  rw [hasBoundedDifferences_iff]
  intro _ x x' _
  rw [allOnesCentered_def, allOnesCentered_def, sub_sub_sub_cancel_right]
  split_ifs <;> norm_num

/-- Exponential-tilt parameter `λ = log ((1 - s + s 2^n) / (1 - s))` from Remark 2 (line 509). -/
noncomputable def tiltParamCounterexample (n : ℕ) (s : ℝ) : ℝ :=
  Real.log ((1 - s + s * (2 : ℝ) ^ n) / (1 - s))
/-- Definitional unfolding of `tiltParamCounterexample`. -/
theorem tiltParamCounterexample_def (n : ℕ) (s : ℝ) :
    tiltParamCounterexample n s = Real.log ((1 - s + s * (2 : ℝ) ^ n) / (1 - s)) := by rfl

/-- For `s ∈ (0, 1)`, `tiltParamCounterexample n s > 0`. -/
theorem tiltParamCounterexample_pos (n : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < tiltParamCounterexample n s := by
  rw [tiltParamCounterexample_def]
  refine Real.log_pos ((one_lt_div (sub_pos.mpr hs.2)).mpr ?_)
  linarith [mul_pos hs.1 (show 0 < (2 : ℝ) ^ n by positivity)]

/-- **Remark 2 exponential-tilt representation** (lines 508–510): tilting `fairCoinProd n` by
`tiltParamCounterexample n s • allOnesCentered n` recovers `counterexampleMeasure n s`. -/
theorem tilted_fairCoinProd_allOnesCentered {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (fairCoinProd n).tilted (fun x ↦ tiltParamCounterexample n s * allOnesCentered n x) =
      counterexampleMeasure n s := by
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  let R : ℝ := (1 - s + s * (2 : ℝ) ^ n) / (1 - s)
  have hR_pos : 0 < R := div_pos (add_pos h1s (mul_pos hs.1 (by positivity))) h1s
  let φ : (Fin n → Bool) → ℝ :=
    fun x ↦ tiltParamCounterexample n s * (if x = (fun _ : Fin n ↦ true) then 1 else 0)
  have hshift : (fairCoinProd n).tilted
      (fun x ↦ tiltParamCounterexample n s * allOnesCentered n x) = (fairCoinProd n).tilted φ := by
    let c : ℝ := -(tiltParamCounterexample n s * (2⁻¹ : ℝ) ^ n)
    have hfun : (fun x ↦ tiltParamCounterexample n s * allOnesCentered n x) =
        fun x ↦ φ x + c := funext fun x ↦ by dsimp [φ, c, allOnesCentered]; ring
    have hint : ∫ y, Real.exp (φ y + c) ∂fairCoinProd n =
        (∫ y, Real.exp (φ y) ∂fairCoinProd n) * Real.exp c := by
      simp_rw [Real.exp_add]; exact integral_mul_const (Real.exp c) _
    rw [hfun, Measure.tilted, Measure.tilted]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.exp_add, hint, mul_div_mul_right _ _ (Real.exp_pos c).ne']
  rw [hshift, Measure.ext_iff_singleton]
  have hexp_one : Real.exp (tiltParamCounterexample n s) = R := Real.exp_log hR_pos
  have h2' : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hZ : ∫ y, Real.exp (φ y) ∂fairCoinProd n = 1 / (1 - s) := by
    rw [integral_fintype Integrable.of_finite, sum_fin_bool_split n _ ((2⁻¹ : ℝ) ^ n)]
    · rw [smul_eq_mul, fairCoinProd_real_singleton, show Real.exp (φ (allOnes n)) = R by
          simp [φ, allOnes_def, hexp_one], nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      dsimp [R]; field_simp [h1s.ne']; linear_combination h2'
    · intro y hy
      have hne : y ≠ fun _ : Fin n ↦ true := by rwa [allOnes_def] at hy
      rw [smul_eq_mul, fairCoinProd_real_singleton]; simp [φ, hne]
  intro x
  rw [tilted_apply' _ _ (measurableSet_singleton x), lintegral_singleton,
    fairCoinProd_singleton_ofReal, hZ, ← ENNReal.ofReal_mul (by positivity)]
  by_cases hx : x = allOnes n
  · subst hx
    rw [counterexampleMeasure_singleton_allOnes hsIcc]; congr 1
    rw [show Real.exp (φ (allOnes n)) = R by simp [φ, allOnes_def, hexp_one]]
    dsimp [R]; field_simp [h1s.ne']; linear_combination s * h2'
  · rw [counterexampleMeasure_singleton_of_ne hsIcc hx]; congr 1
    have hne : x ≠ fun _ : Fin n ↦ true := by rwa [allOnes_def] at hx
    rw [show Real.exp (φ x) = 1 by simp [φ, hne], one_div_one_div]

/-- **Remark 2 obstruction among exponential tilts** (lines 508–510): for every `α ∈ (0, 1)`,
even when `ν` is restricted to positive exponential tilts `(Measure.pi μ).tilted (fun x ↦ l * g x)`
of measurable centered `1`-bounded-difference observables `g : (Fin n → Bool) → ℝ`, no
dimension-free `A : ℝ` satisfies `martonCostSq ν (Measure.pi μ) ≤ A * D_α(ν ‖ Measure.pi μ)`. -/
theorem impossibility_marton_renyi_tilted {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ A : ℝ, ∀ (n : ℕ) (μ : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
      (g : (Fin n → Bool) → ℝ),
      Measurable g → HasBoundedDifferences g (fun _ : Fin n ↦ (1 : ℝ)) →
      ∫ x, g x ∂Measure.pi μ = 0 →
      ∀ {l : ℝ}, 0 < l →
        martonCostSq ((Measure.pi μ).tilted (fun x ↦ l * g x)) (Measure.pi μ) ≤
          A * (InformationTheory.renyiDiv (ENNReal.ofReal α)
            ((Measure.pi μ).tilted (fun x ↦ l * g x)) (Measure.pi μ)).toReal := by
  rintro ⟨A, hA⟩
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨N, hN⟩ := exists_nat_mul_renyiDiv_lt_martonCostSq_counterexample hα hs A
  have hle := hA N (fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
    (allOnesCentered N) (measurable_allOnesCentered N) (hasBoundedDifferences_allOnesCentered N)
    (integral_allOnesCentered_fairCoinProd N) (tiltParamCounterexample_pos N hs)
  change martonCostSq
      ((fairCoinProd N).tilted (fun x ↦ tiltParamCounterexample N (1 / 2) * allOnesCentered N x))
      (fairCoinProd N) ≤
    A * (InformationTheory.renyiDiv (ENNReal.ofReal α)
      ((fairCoinProd N).tilted (fun x ↦ tiltParamCounterexample N (1 / 2) * allOnesCentered N x))
      (fairCoinProd N)).toReal at hle
  rw [tilted_fairCoinProd_allOnesCentered hs] at hle
  exact (hN N le_rfl).not_ge hle

end Remark2

end Papers.arxiv_2610_17736
