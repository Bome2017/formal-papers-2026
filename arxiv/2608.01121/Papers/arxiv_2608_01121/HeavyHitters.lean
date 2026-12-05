module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Kristel Michielsen,
   "Polynomial Time Quantum Approximation Schemes for Constrained Optimisation",
   arXiv:2608.01121 (v1), https://arxiv.org/abs/2608.01121v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01121.Defs
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# Classical and Quantum-Informed Heavy-Hitter Theory (`arXiv:2608.01121v1`)

This module formalizes the classical heavy-hitter theory and the
quantum-informed noisy heavy-hitter refinements from Onah and
Michielsen, *Polynomial Time Quantum Approximation Schemes for Constrained Optimization*
(`arXiv:2608.01121v1`), using standard Lean axioms.

## Main declarations

- `isProbDist_empiricalFreq`, `sum_empiricalFreq_le_one`, `card_heavyHitterSet_le`,
  `card_heavyHitterSet_le_floor`, `card_empiricalHeavyHitters_le`: deterministic `1 / τ`
  cardinality bounds for true and empirical heavy-hitter sets.
- `empiricalFreq_lt_half_prob_le`, `heavyHitterSet_subset_empirical_prob_ge`,
  `card_empiricalHeavyHitters_half_le`, `heavyHitter_retention_of_sample_budget`: multiplicative
  Chernoff retention bounds and sample-complexity corollary.
- `exact_heavyHitter_recovery_of_margin`, `exists_margin_free_exact_recovery_failure`:
  Hoeffding/McDiarmid exact-recovery guarantee under a threshold margin and a concrete `Fin 2`
  boundary counterexample at `τ = 1 / 2`.
- `classical_HH_runtime_bound`, `classical_HH_runtime_bound_poly`,
  `classical_HH_retention_runtime`: classical post-processing cost bounds.
- `heavyHitter_cardinality_sharp`: worst-case sharpness witness on `Fin ⌊1 / τ⌋₊`.
- `abs_sub_le_tvDistVec`, `quantum_informed_heavyHitter`,
  `quantum_informed_empirical_retention`: TV-stable quantum-informed threshold
  `τ_q = (c / 4) n^{-k}` and its empirical sample guarantee.

## Source correspondence

- `main.tex` (`arXiv:2608.01121v1`):
  - `\label{lem:HH-cardinality}`: `card_heavyHitterSet_le`, `card_heavyHitterSet_le_floor`,
    `card_empiricalHeavyHitters_le`.
  - `\label{lem:HH-retention}`: `empiricalFreq_lt_half_prob_le`,
    `heavyHitterSet_subset_empirical_prob_ge`, `card_empiricalHeavyHitters_half_le`,
    `heavyHitter_retention_of_sample_budget`.
  - `\label{rem:HH-margin}`: `exact_heavyHitter_recovery_of_margin`,
    `exists_margin_free_exact_recovery_failure`.
  - `\label{cor:HH-runtime}`: `classical_HH_runtime_bound`, `classical_HH_runtime_bound_poly`,
    `classical_HH_retention_runtime`.
  - `\label{prop:HH-sharp}`: `heavyHitter_cardinality_sharp`.
  - `\label{thm:quantum-informed-HH}`: `quantum_informed_heavyHitter`.
  - `\label{cor:quantum-informed-empirical}`: `quantum_informed_empirical_retention`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01121

open MeasureTheory ProbabilityTheory

/-! ### Classical Heavy-Hitter Cardinality -/

section Cardinality

private lemma card_heavyHitterSet_le_of_sum_le {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : Ω, p x ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ((heavyHitterSet p τ).card : ℝ) ≤ 1 / τ := by
  have hmul : ((heavyHitterSet p τ).card : ℝ) * τ ≤ 1 := by
    calc
      ((heavyHitterSet p τ).card : ℝ) * τ
        = ∑ _x ∈ heavyHitterSet p τ, τ := by simp
      _ ≤ ∑ x ∈ heavyHitterSet p τ, p x :=
          Finset.sum_le_sum fun x hx ↦ mem_heavyHitterSet.mp hx
      _ ≤ ∑ x : Ω, p x :=
          Finset.sum_le_univ_sum_of_nonneg hp_nn
      _ ≤ 1 := hp_sum
  exact (le_div_iff₀ hτ).mpr (by simpa [one_div] using hmul)

private lemma empiricalFreq_nonneg {Ω : Type*} [DecidableEq Ω] {S : ℕ}
    (samples : Fin S → Ω) (x : Ω) : 0 ≤ empiricalFreq samples x := by
  rw [empiricalFreq_apply]
  positivity

private lemma sum_empiricalFreq_eq_one_of_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {S : ℕ} (hS : 0 < S) (samples : Fin S → Ω) :
    ∑ x : Ω, empiricalFreq samples x = 1 := by
  simp_rw [empiricalFreq_apply, ← Finset.sum_div]
  have hcard :
      ∑ x : Ω, (Finset.univ.filter fun s : Fin S ↦ samples s = x).card = S := by
    have hmap : Set.MapsTo samples (Finset.univ : Finset (Fin S)) (Finset.univ : Finset Ω) :=
      fun _ _ ↦ Finset.mem_univ _
    simpa using (Finset.card_eq_sum_card_fiberwise hmap).symm
  have hcardR :
      (∑ x : Ω, ((Finset.univ.filter fun s : Fin S ↦ samples s = x).card : ℝ)) = (S : ℝ) := by
    exact_mod_cast hcard
  rw [hcardR, div_self (Nat.cast_ne_zero.mpr hS.ne')]

/-- For `0 < S`, the empirical frequency vector `empiricalFreq samples` is a finite probability
distribution on `Ω`. -/
lemma isProbDist_empiricalFreq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : ℕ}
    (hS : 0 < S) (samples : Fin S → Ω) : IsProbDist (empiricalFreq samples) :=
  isProbDist_iff.mpr ⟨empiricalFreq_nonneg samples, sum_empiricalFreq_eq_one_of_pos hS samples⟩

/-- For every sample size `S : ℕ` (including `S = 0`), the sum of empirical frequencies across
`Ω` is at most `1`. -/
lemma sum_empiricalFreq_le_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : ℕ}
    (samples : Fin S → Ω) : ∑ x : Ω, empiricalFreq samples x ≤ 1 := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp [empiricalFreq_apply]
  · exact (sum_empiricalFreq_eq_one_of_pos hS samples).le

/-- **Lemma:** for every probability distribution `p` and every
threshold `τ > 0`, `|H_τ(p)| ≤ 1 / τ`. -/
theorem card_heavyHitterSet_le {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {τ : ℝ} (hτ : 0 < τ) :
    ((heavyHitterSet p τ).card : ℝ) ≤ 1 / τ :=
  card_heavyHitterSet_le_of_sum_le hp.nonneg hp.sum_eq_one.le hτ

/-- Integer floor version of `\label{lem:HH-cardinality}`: `|H_τ(p)| ≤ ⌊1 / τ⌋₊`. -/
theorem card_heavyHitterSet_le_floor {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {τ : ℝ} (hτ : 0 < τ) :
    (heavyHitterSet p τ).card ≤ Nat.floor (1 / τ) :=
  Nat.le_floor (card_heavyHitterSet_le hp hτ)

/-- Deterministic cardinality bound for empirical heavy hitters: for any `S : ℕ` (including
`S = 0`) and `τ > 0`, `|Ĥ_τ| ≤ 1 / τ`. -/
theorem card_empiricalHeavyHitters_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : ℕ}
    (samples : Fin S → Ω) {τ : ℝ} (hτ : 0 < τ) :
    ((empiricalHeavyHitters samples τ).card : ℝ) ≤ 1 / τ := by
  have heq : empiricalHeavyHitters samples τ = heavyHitterSet (empiricalFreq samples) τ := by
    ext x
    simp only [mem_empiricalHeavyHitters, mem_heavyHitterSet]
  rw [heq]
  exact card_heavyHitterSet_le_of_sum_le
    (empiricalFreq_nonneg samples) (sum_empiricalFreq_le_one samples) hτ

end Cardinality

/-! ### Empirical Retention via Multiplicative Chernoff -/

section Retention

private lemma singleton_measureReal_toPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p : Ω → ℝ} (hp : IsProbDist p) (x : Ω) :
    hp.toPMF.toMeasure.real {x} = p x := by
  rw [MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    hp.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]

private lemma measurable_singleton_ind {Ω : Type*} [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (x : Ω) :
    Measurable (fun y : Ω ↦ if y = x then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_singleton x) measurable_const measurable_const

private lemma measurable_empiricalFreq {Ω : Type*} [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (S : ℕ) (x : Ω) :
    Measurable (fun ω : Fin S → Ω ↦ empiricalFreq ω x) := by
  have hfun : (fun ω : Fin S → Ω ↦ empiricalFreq ω x) =
      fun ω ↦ (∑ s : Fin S, if ω s = x then (1 : ℝ) else 0) / (S : ℝ) := by
    ext ω
    rw [empiricalFreq_apply, Finset.sum_boole]
  rw [hfun]
  exact (Finset.measurable_sum _ fun s _ ↦
    (measurable_singleton_ind x).comp (measurable_pi_apply s)).div_const (S : ℝ)

private lemma integral_singleton_ind_eval {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {S : ℕ} (s : Fin S) (x : Ω) :
    ∫ ω : Fin S → Ω, (if ω s = x then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure) = p x := by
  let μS := Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure
  let ind : Ω → ℝ := fun y ↦ if y = x then 1 else 0
  have hind_meas : Measurable ind := measurable_singleton_ind x
  have mp : MeasurePreserving (Function.eval s) μS hp.toPMF.toMeasure :=
    measurePreserving_eval (fun _ : Fin S ↦ hp.toPMF.toMeasure) s
  have hcomp : ∫ ω : Fin S → Ω, ind (Function.eval s ω) ∂μS =
      ∫ y : Ω, ind y ∂hp.toPMF.toMeasure := by
    rw [← mp.map_eq]
    exact (integral_map (measurable_pi_apply s).aemeasurable
      hind_meas.aestronglyMeasurable).symm
  change ∫ ω : Fin S → Ω, ind (Function.eval s ω) ∂μS = p x
  rw [hcomp]
  have hind : ind = ({x} : Set Ω).indicator 1 := by
    ext y
    by_cases hy : y = x <;> simp [ind, hy]
  rw [hind, integral_indicator_one (measurableSet_singleton x), singleton_measureReal_toPMF hp x]

/-- **Lemma (`\label{lem:HH-retention}`, part (i)):** for every `x ∈ H_τ(p)` and every sample
size `S : ℕ`, `Pr[p̂_S(x) < τ / 2] ≤ exp (-τ S / 8)`. -/
theorem empiricalFreq_lt_half_prob_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {τ : ℝ} {x : Ω}
    (hx : x ∈ heavyHitterSet p τ) (S : ℕ) :
    (Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure).real {ω | empiricalFreq ω x < τ / 2} ≤
      Real.exp (-(τ * (S : ℝ) / 8)) := by
  let μS := Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero]
    exact measureReal_le_one
  · let ind : Ω → ℝ := fun y ↦ if y = x then 1 else 0
    let Z : Fin S → (Fin S → Ω) → ℝ := fun s ω ↦ ind (ω s)
    have hind_meas : Measurable ind := measurable_singleton_ind x
    have h_indep : iIndepFun Z μS := iIndepFun_pi fun _ ↦ hind_meas.aemeasurable
    have hZ_meas : ∀ s ∈ (Finset.univ : Finset (Fin S)), AEMeasurable (Z s) μS := fun s _ ↦
      (hind_meas.comp (measurable_pi_apply s)).aemeasurable
    have hZ_01 : ∀ s ∈ (Finset.univ : Finset (Fin S)),
        ∀ᵐ ω ∂μS, Z s ω ∈ Set.Icc (0 : ℝ) 1 := fun s _ ↦
      ae_of_all μS fun ω ↦ by
        dsimp only [Z, ind]
        split_ifs <;> norm_num
    have h_exp_eq : ∀ s : Fin S, μS[Z s] = p x := fun s ↦
      integral_singleton_ind_eval hp s x
    have hsum_exp : (∑ s ∈ (Finset.univ : Finset (Fin S)), μS[Z s]) = (S : ℝ) * p x := by
      simp [h_exp_eq]
    have h_sub : {ω : Fin S → Ω | empiricalFreq ω x < τ / 2} ⊆
        {ω : Fin S → Ω | ∑ s ∈ (Finset.univ : Finset (Fin S)), Z s ω ≤
          (1 - 1 / 2 : ℝ) * ((S : ℝ) * p x)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcnt : (∑ s ∈ (Finset.univ : Finset (Fin S)), Z s ω) =
          ((Finset.univ.filter fun s ↦ ω s = x).card : ℝ) := by
        simp [Z, ind, Finset.sum_boole]
      rw [hcnt]
      rw [empiricalFreq_apply] at hω
      have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
      have hlt : ((Finset.univ.filter fun s ↦ ω s = x).card : ℝ) < (τ / 2) * (S : ℝ) :=
        (div_lt_iff₀ hS_pos).mp hω
      have hpx : τ ≤ p x := mem_heavyHitterSet.mp hx
      nlinarith
    have hchern := h_indep.measureReal_sum_le_one_sub_mul_le_exp
      (s := (Finset.univ : Finset (Fin S))) (δ := 1 / 2) hZ_meas hZ_01 (by norm_num)
    rw [hsum_exp] at hchern
    have hmono : μS.real {ω | empiricalFreq ω x < τ / 2} ≤
        Real.exp (-((S : ℝ) * p x) * (1 / 2 : ℝ) ^ 2 / 2) :=
      (measureReal_mono h_sub).trans hchern
    refine hmono.trans (Real.exp_le_exp.mpr ?_)
    have hpx : τ ≤ p x := mem_heavyHitterSet.mp hx
    have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    nlinarith

/-- **Lemma (`\label{lem:HH-retention}`, part (ii)):** by a union bound over `H_τ(p)`,
`Pr[H_τ(p) ⊆ Ĥ_{τ/2}] ≥ 1 - (1 / τ) exp (-τ S / 8)`. -/
theorem heavyHitterSet_subset_empirical_prob_ge {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {τ : ℝ} (hτ : 0 < τ) (S : ℕ) :
    1 - (1 / τ) * Real.exp (-(τ * (S : ℝ) / 8)) ≤
      (Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure).real
        {ω | heavyHitterSet p τ ⊆ empiricalHeavyHitters ω (τ / 2)} := by
  let μS := Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure
  let E : Set (Fin S → Ω) := {ω | heavyHitterSet p τ ⊆ empiricalHeavyHitters ω (τ / 2)}
  have hcompl_eq : Eᶜ = ⋃ x ∈ heavyHitterSet p τ, {ω | empiricalFreq ω x < τ / 2} := by
    ext ω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
      Finset.not_subset, mem_empiricalHeavyHitters, not_le]
  have hmeas_c : MeasurableSet Eᶜ := by
    rw [hcompl_eq]
    exact Finset.measurableSet_biUnion _ fun x _ ↦
      (measurable_empiricalFreq S x) measurableSet_Iio
  have hmeas_E : MeasurableSet E := MeasurableSet.of_compl hmeas_c
  have hcomp_prob : μS.real E = 1 - μS.real Eᶜ := by
    have h := probReal_compl_eq_one_sub (μ := μS) hmeas_E
    linarith
  have hunion : μS.real Eᶜ ≤ (1 / τ) * Real.exp (-(τ * (S : ℝ) / 8)) := by
    rw [hcompl_eq]
    calc
      μS.real (⋃ x ∈ heavyHitterSet p τ, {ω | empiricalFreq ω x < τ / 2})
        ≤ ∑ x ∈ heavyHitterSet p τ, μS.real {ω | empiricalFreq ω x < τ / 2} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ heavyHitterSet p τ, Real.exp (-(τ * (S : ℝ) / 8)) :=
          Finset.sum_le_sum fun x hx ↦ empiricalFreq_lt_half_prob_le hp hx S
      _ = ((heavyHitterSet p τ).card : ℝ) * Real.exp (-(τ * (S : ℝ) / 8)) := by simp
      _ ≤ (1 / τ) * Real.exp (-(τ * (S : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_right (card_heavyHitterSet_le hp hτ) (Real.exp_nonneg _)
  linarith

/-- **Lemma (`\label{lem:HH-retention}`, part (iii)):** in every realization,
`|Ĥ_{τ/2}| ≤ 2 / τ`. -/
theorem card_empiricalHeavyHitters_half_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : ℕ}
    (samples : Fin S → Ω) {τ : ℝ} (hτ : 0 < τ) :
    ((empiricalHeavyHitters samples (τ / 2)).card : ℝ) ≤ 2 / τ := by
  have hhalf : 0 < τ / 2 := by linarith
  have hle := card_empiricalHeavyHitters_le samples hhalf
  rwa [show (1 : ℝ) / (τ / 2) = 2 / τ by ring] at hle

/-- **Lemma (`\label{lem:HH-retention}`, sample-budget corollary):** if
`(8 / τ) log (1 / (τ δ)) ≤ S`, then with probability at least `1 - δ`, both
`H_τ(p) ⊆ Ĥ_{τ/2}` and `|Ĥ_{τ/2}| ≤ 2 / τ` hold. Handles `S = 0` and `τ > 1` seamlessly. -/
theorem heavyHitter_retention_of_sample_budget {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    {S : ℕ} (hS : (8 / τ) * Real.log (1 / (τ * δ)) ≤ (S : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure).real
        {ω | heavyHitterSet p τ ⊆ empiricalHeavyHitters ω (τ / 2) ∧
          ((empiricalHeavyHitters ω (τ / 2)).card : ℝ) ≤ 2 / τ} := by
  let μS := Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure
  have hset : {ω : Fin S → Ω | heavyHitterSet p τ ⊆ empiricalHeavyHitters ω (τ / 2) ∧
      ((empiricalHeavyHitters ω (τ / 2)).card : ℝ) ≤ 2 / τ} =
      {ω : Fin S → Ω | heavyHitterSet p τ ⊆ empiricalHeavyHitters ω (τ / 2)} := by
    ext ω
    simp [card_empiricalHeavyHitters_half_le ω hτ]
  rw [hset]
  have hlog : Real.log (1 / (τ * δ)) ≤ τ * (S : ℝ) / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ τ / 8)
    have h1 : (τ / 8) * ((8 / τ) * Real.log (1 / (τ * δ))) = Real.log (1 / (τ * δ)) := by
      field_simp [hτ.ne']
    have h2 : (τ / 8) * (S : ℝ) = τ * (S : ℝ) / 8 := by ring
    linarith
  have hexp_le : Real.exp (-(τ * (S : ℝ) / 8)) ≤ τ * δ := by
    have hneg : -(τ * (S : ℝ) / 8) ≤ Real.log (τ * δ) := by
      have hinv : Real.log (1 / (τ * δ)) = -Real.log (τ * δ) := by
        rw [one_div, Real.log_inv]
      linarith
    have hexp := Real.exp_le_exp.mpr hneg
    rwa [Real.exp_log (mul_pos hτ hδ)] at hexp
  have hdelta : (1 / τ) * Real.exp (-(τ * (S : ℝ) / 8)) ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 1 / τ)
    have h1 : (1 / τ) * (τ * δ) = δ := by field_simp [hτ.ne']
    linarith
  linarith [heavyHitterSet_subset_empirical_prob_ge hp hτ S]

end Retention

/-! ### Margin-Based Exact Recovery and Zero-Margin Failure -/

section Margin

private lemma hasBoundedDifferences_empiricalFreq {Ω : Type*} [DecidableEq Ω]
    (S : ℕ) (x : Ω) :
    HasBoundedDifferences (fun ω : Fin S → Ω ↦ empiricalFreq ω x)
      (fun _ ↦ (1 : ℝ) / (S : ℝ)) := by
  rw [hasBoundedDifferences_iff]
  intro s ω ω' hω
  have hdiff : empiricalFreq ω x - empiricalFreq ω' x =
      ((if ω s = x then (1 : ℝ) else 0) - (if ω' s = x then (1 : ℝ) else 0)) / (S : ℝ) := by
    rw [empiricalFreq_apply, empiricalFreq_apply, ← sub_div,
      ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_eq_single s (fun j _ hjs ↦ ?_) (fun hs ↦ absurd (Finset.mem_univ s) hs)
    rw [hω j hjs, sub_self]
  rw [hdiff, abs_div, Nat.abs_cast S]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg S)
  split_ifs <;> norm_num

private lemma integral_empiricalFreq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {S : ℕ} (hS : 0 < S) (x : Ω) :
    ∫ ω : Fin S → Ω, empiricalFreq ω x ∂(Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure) =
      p x := by
  let μS := Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure
  have hfun : (fun ω : Fin S → Ω ↦ empiricalFreq ω x) =
      fun ω ↦ (S : ℝ)⁻¹ * ∑ s : Fin S, (if ω s = x then (1 : ℝ) else 0) := by
    ext ω
    rw [empiricalFreq_apply, Finset.sum_boole, div_eq_inv_mul]
  have hint : ∀ s ∈ (Finset.univ : Finset (Fin S)),
      Integrable (fun ω : Fin S → Ω ↦ if ω s = x then (1 : ℝ) else 0) μS := fun s _ ↦
    (integrable_const (1 : ℝ)).mono'
      ((measurable_singleton_ind x).comp (measurable_pi_apply s)).aestronglyMeasurable
      (ae_of_all μS fun ω ↦ by
        rw [Real.norm_eq_abs]
        split_ifs <;> norm_num)
  rw [hfun, integral_const_mul, integral_finsetSum _ hint]
  have hcoord : ∀ s : Fin S, ∫ ω : Fin S → Ω, (if ω s = x then (1 : ℝ) else 0) ∂μS = p x :=
    fun s ↦ integral_singleton_ind_eval hp s x
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  field_simp [hS_ne]

/-- **Remark (`\label{rem:HH-margin}`, positive margin recovery):** under a threshold separation
`p(x) ≥ τ + η` on `H_τ(p)` and `p(x) ≤ τ - η` off `H_τ(p)` (`η > 0`), McDiarmid/Hoeffding
concentration and a union bound over `Ω` give exact recovery `Ĥ_τ = H_τ(p)` with probability at
least `1 - 2 |Ω| exp (-2 S η^2)`. -/
theorem exact_heavyHitter_recovery_of_margin {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {τ η : ℝ} (hη : 0 < η)
    (h_in : ∀ x ∈ heavyHitterSet p τ, τ + η ≤ p x)
    (h_out : ∀ x ∉ heavyHitterSet p τ, p x ≤ τ - η) (S : ℕ) :
    1 - 2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (S : ℝ) * η ^ 2) ≤
      (Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure).real
        {ω | empiricalHeavyHitters ω τ = heavyHitterSet p τ} := by
  let μS := Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · have hcard : 1 ≤ (Fintype.card Ω : ℝ) := by
      have := hp.nonempty
      exact_mod_cast Fintype.card_pos (α := Ω)
    have hnonneg : 0 ≤ μS.real {ω | empiricalHeavyHitters ω τ = heavyHitterSet p τ} :=
      measureReal_nonneg
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    linarith
  · let E : Set (Fin S → Ω) := {ω | empiricalHeavyHitters ω τ = heavyHitterSet p τ}
    have hE_eq : E = ⋂ x : Ω,
        if x ∈ heavyHitterSet p τ then {ω | τ ≤ empiricalFreq ω x}
        else {ω | empiricalFreq ω x < τ} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_empiricalHeavyHitters]
      refine forall_congr' fun x ↦ ?_
      split_ifs with hx
      · simp [hx]
      · simp [hx]
    have hmeas_E : MeasurableSet E := by
      rw [hE_eq]
      refine MeasurableSet.iInter fun x ↦ ?_
      split_ifs
      · exact (measurable_empiricalFreq S x) measurableSet_Ici
      · exact (measurable_empiricalFreq S x) measurableSet_Iio
    have hcomp_prob : μS.real E = 1 - μS.real Eᶜ := by
      have h := probReal_compl_eq_one_sub (μ := μS) hmeas_E
      linarith
    have h_sub : Eᶜ ⊆ ⋃ x ∈ (Finset.univ : Finset Ω), {ω | η ≤ |empiricalFreq ω x - p x|} := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.ext_iff, not_forall,
        mem_empiricalHeavyHitters] at hω
      rcases hω with ⟨x, hneq⟩
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
      refine ⟨x, ?_⟩
      by_cases hx : x ∈ heavyHitterSet p τ
      · have hnot : ¬ (τ ≤ empiricalFreq ω x) := by tauto
        have hlt : empiricalFreq ω x < τ := not_le.mp hnot
        have hpx := h_in x hx
        exact le_abs'.mpr (Or.inl (by linarith))
      · have hyes : τ ≤ empiricalFreq ω x := by tauto
        have hpx := h_out x hx
        exact le_abs'.mpr (Or.inr (by linarith))
    have hpt : ∀ x : Ω,
        μS.real {ω | η ≤ |empiricalFreq ω x - p x|} ≤ 2 * Real.exp (-2 * (S : ℝ) * η ^ 2) := by
      intro x
      have hbd := hasBoundedDifferences_empiricalFreq S x
      have htail := hbd.measureReal_abs_sub_integral_ge_le
        (fun _ : Fin S ↦ hp.toPMF.toMeasure) (measurable_empiricalFreq S x) hη.le
      rw [integral_empiricalFreq hp hS x] at htail
      have hsum_sq : (∑ _s : Fin S, ((1 : ℝ) / (S : ℝ)) ^ 2) = 1 / (S : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
        field_simp [hS_ne]
      rw [hsum_sq] at htail
      have hexp_eq : -2 * η ^ 2 / (1 / (S : ℝ)) = -2 * (S : ℝ) * η ^ 2 := by
        have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
        field_simp [hS_ne]
      rwa [hexp_eq] at htail
    have hunion :
        μS.real Eᶜ ≤ 2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (S : ℝ) * η ^ 2) := by
      calc
        μS.real Eᶜ
          ≤ μS.real (⋃ x ∈ (Finset.univ : Finset Ω), {ω | η ≤ |empiricalFreq ω x - p x|}) :=
            measureReal_mono h_sub (measure_ne_top μS _)
        _ ≤ ∑ x ∈ (Finset.univ : Finset Ω), μS.real {ω | η ≤ |empiricalFreq ω x - p x|} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _x : Ω, 2 * Real.exp (-2 * (S : ℝ) * η ^ 2) :=
            Finset.sum_le_sum fun x _ ↦ hpt x
        _ = 2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (S : ℝ) * η ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    linarith

/-- **Remark (`\label{rem:HH-margin}`, zero-margin failure witness):** on `Fin 2` with the uniform
distribution `p = (1 / 2, 1 / 2)` and threshold `τ = 1 / 2`, both `0` and `1` belong to
`H_{1/2}(p)`, yet for every sample size `S ≥ 1`, exact recovery fails with probability at least
`(1 / 2) ^ S > 0`. -/
theorem exists_margin_free_exact_recovery_failure :
    ∃ (p : Fin 2 → ℝ) (hp : IsProbDist p),
      (0 : Fin 2) ∈ heavyHitterSet p (1 / 2) ∧
      (1 : Fin 2) ∈ heavyHitterSet p (1 / 2) ∧
      ∀ S : ℕ, 1 ≤ S →
        (1 / 2 : ℝ) ^ S ≤
          (Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure).real
            {ω | empiricalHeavyHitters ω (1 / 2) ≠ heavyHitterSet p (1 / 2)} ∧
        0 < (Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure).real
          {ω | empiricalHeavyHitters ω (1 / 2) ≠ heavyHitterSet p (1 / 2)} := by
  let p : Fin 2 → ℝ := binaryPrior (1 / 2)
  have hp : IsProbDist p := isProbDist_binaryPrior (by norm_num) (by norm_num)
  refine ⟨p, hp, ?_, ?_, fun S _ ↦ ?_⟩
  · simp [p]
  · simp only [mem_heavyHitterSet, p, binaryPrior_one]
    norm_num
  · let μS := Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure
    let ω₀ : Fin S → Fin 2 := fun _ ↦ 1
    have hmem0 : (0 : Fin 2) ∈ heavyHitterSet p (1 / 2) := by simp [p]
    have hnot : (0 : Fin 2) ∉ empiricalHeavyHitters ω₀ (1 / 2) := by
      rw [mem_empiricalHeavyHitters, empiricalFreq_apply]
      have hempty : (Finset.univ.filter fun s : Fin S ↦ ω₀ s = 0) = ∅ := by
        ext s
        simp [ω₀]
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      norm_num
    have hfail : ω₀ ∈ {ω : Fin S → Fin 2 | empiricalHeavyHitters ω (1 / 2) ≠
        heavyHitterSet p (1 / 2)} := by
      intro heq
      exact hnot (heq ▸ hmem0)
    have hsub : Set.pi Set.univ (fun _ : Fin S ↦ ({(1 : Fin 2)} : Set (Fin 2))) ⊆
        {ω : Fin S → Fin 2 | empiricalHeavyHitters ω (1 / 2) ≠ heavyHitterSet p (1 / 2)} := by
      intro ω hω
      have hω_eq : ω = ω₀ := funext fun s ↦ hω s (Set.mem_univ s)
      rwa [hω_eq]
    have hpi : μS (Set.pi Set.univ (fun _ : Fin S ↦ ({(1 : Fin 2)} : Set (Fin 2)))) =
        (ENNReal.ofReal (1 / 2)) ^ S := by
      have h1 : hp.toPMF.toMeasure ({(1 : Fin 2)} : Set (Fin 2)) = ENNReal.ofReal (1 / 2) := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hp.toPMF_apply]
        dsimp only [p]
        rw [binaryPrior_one]
        norm_num
      rw [Measure.pi_pi]
      simp [h1]
    have hreal : μS.real (Set.pi Set.univ (fun _ : Fin S ↦ ({(1 : Fin 2)} : Set (Fin 2)))) =
        (1 / 2 : ℝ) ^ S := by
      rw [measureReal_def, hpi, ← ENNReal.ofReal_pow (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
    have hle : (1 / 2 : ℝ) ^ S ≤
        μS.real {ω | empiricalHeavyHitters ω (1 / 2) ≠ heavyHitterSet p (1 / 2)} :=
      hreal ▸ measureReal_mono hsub
    exact ⟨hle, lt_of_lt_of_le (pow_pos (by norm_num) S) hle⟩

end Margin

/-! ### Classical Heavy-Hitter Post-Processing Cost -/

section Runtime

/-- **Corollary (`\label{cor:HH-runtime}`, general `τ`):** if processing each candidate `x : Ω`
costs at most `c n^3` (`c ≥ 0`), then total post-processing cost on `Ĥ_{τ/2}` is at most
`(2 c) n^3 / τ`. -/
theorem classical_HH_runtime_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : ℕ}
    (samples : Fin S → Ω) {τ c : ℝ} (costPerCand : Ω → ℝ) {n : ℕ} (hτ : 0 < τ) (hc : 0 ≤ c)
    (hcost : ∀ x, costPerCand x ≤ c * (n : ℝ) ^ 3) :
    ∑ x ∈ empiricalHeavyHitters samples (τ / 2), costPerCand x ≤
      (2 * c) * (n : ℝ) ^ 3 / τ := by
  have hcard := card_empiricalHeavyHitters_half_le samples hτ
  calc
    ∑ x ∈ empiricalHeavyHitters samples (τ / 2), costPerCand x
      ≤ ∑ _x ∈ empiricalHeavyHitters samples (τ / 2), c * (n : ℝ) ^ 3 :=
        Finset.sum_le_sum fun x _ ↦ hcost x
    _ = ((empiricalHeavyHitters samples (τ / 2)).card : ℝ) * (c * (n : ℝ) ^ 3) := by simp
    _ ≤ (2 / τ) * (c * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * c) * (n : ℝ) ^ 3 / τ := by ring

/-- **Corollary (`\label{cor:HH-runtime}`, polynomial threshold `τ = n^{-(k+1)}`):** for `n ≥ 1`
and `k : ℕ`, `|Ĥ_{τ/2}| ≤ 2 n^{k+1}` and total post-processing cost is at most `(2 c) n^{k+4}`.
-/
theorem classical_HH_runtime_bound_poly {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : ℕ}
    (samples : Fin S → Ω) {c : ℝ} (costPerCand : Ω → ℝ) {n k : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c)
    (hcost : ∀ x, costPerCand x ≤ c * (n : ℝ) ^ 3) :
    let τ := ((n : ℝ) ^ (k + 1))⁻¹
    ((empiricalHeavyHitters samples (τ / 2)).card : ℝ) ≤ 2 * (n : ℝ) ^ (k + 1) ∧
    ∑ x ∈ empiricalHeavyHitters samples (τ / 2), costPerCand x ≤
      (2 * c) * (n : ℝ) ^ (k + 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hτ_pos : 0 < ((n : ℝ) ^ (k + 1))⁻¹ := by positivity
  have hcard := card_empiricalHeavyHitters_half_le samples hτ_pos
  have hrun := classical_HH_runtime_bound samples costPerCand hτ_pos hc hcost
  have h2div : 2 / ((n : ℝ) ^ (k + 1))⁻¹ = 2 * (n : ℝ) ^ (k + 1) := by
    rw [div_inv_eq_mul]
  have hrhs :
      (2 * c) * (n : ℝ) ^ 3 / ((n : ℝ) ^ (k + 1))⁻¹ = (2 * c) * (n : ℝ) ^ (k + 4) := by
    rw [div_inv_eq_mul, mul_assoc, ← pow_add]
    congr 2
    omega
  exact ⟨h2div ▸ hcard, hrhs ▸ hrun⟩

/-- Combined probabilistic retention and polynomial post-processing bound for
`\label{cor:HH-runtime}` at `τ = n^{-(k+1)}`: under sample budget `(8 / τ) log (1 / (τ δ)) ≤ S`,
with probability at least `1 - δ`, all `τ`-heavy strings are retained, at most `2 n^{k+1}`
candidates are processed, and the total post-processing cost is at most `(2 c) n^{k+4}`. -/
theorem classical_HH_retention_runtime {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {c δ : ℝ} (costPerCand : Ω → ℝ) {n k S : ℕ}
    (hn : 1 ≤ n) (hc : 0 ≤ c) (hcost : ∀ x, costPerCand x ≤ c * (n : ℝ) ^ 3) (hδ : 0 < δ)
    (hS : (8 / ((n : ℝ) ^ (k + 1))⁻¹) *
      Real.log (1 / (((n : ℝ) ^ (k + 1))⁻¹ * δ)) ≤ (S : ℝ)) :
    let τ := ((n : ℝ) ^ (k + 1))⁻¹
    1 - δ ≤
      (Measure.pi fun _ : Fin S ↦ hp.toPMF.toMeasure).real
        {ω | heavyHitterSet p τ ⊆ empiricalHeavyHitters ω (τ / 2) ∧
          ((empiricalHeavyHitters ω (τ / 2)).card : ℝ) ≤ 2 * (n : ℝ) ^ (k + 1) ∧
          ∑ x ∈ empiricalHeavyHitters ω (τ / 2), costPerCand x ≤
            (2 * c) * (n : ℝ) ^ (k + 4)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hτ_pos : 0 < ((n : ℝ) ^ (k + 1))⁻¹ := by positivity
  have hret := heavyHitter_retention_of_sample_budget hp hτ_pos hδ hS
  refine hret.trans (measureReal_mono fun ω hω ↦ ?_)
  have hpoly := classical_HH_runtime_bound_poly (k := k) ω costPerCand hn hc hcost
  exact ⟨hω.1, hpoly.1, hpoly.2⟩

end Runtime

/-! ### Worst-Case Sharpness -/

section Sharpness

/-- **Proposition:** for every `τ ∈ (0, 1]`, there exists a nonempty
finite probability distribution (`N = ⌊1 / τ⌋₊`, uniform on `Fin N`) attaining
`|H_τ(p)| = ⌊1 / τ⌋₊`. -/
theorem heavyHitter_cardinality_sharp {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ (N : ℕ) (_ : NeZero N) (p : Fin N → ℝ),
      IsProbDist p ∧ (heavyHitterSet p τ).card = Nat.floor (1 / τ) := by
  let N : ℕ := Nat.floor (1 / τ)
  have h1le : (1 : ℝ) ≤ 1 / τ := (one_le_div hτ0).mpr hτ1
  have hN_ge : 1 ≤ N := Nat.le_floor (by exact_mod_cast h1le)
  have hN_ne : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge
  let : NeZero N := ⟨hN_ne⟩
  let p : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  refine ⟨N, inferInstance, p, ?_, ?_⟩
  · rw [isProbDist_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [p, hN_pos.ne']
  · have hN_le : (N : ℝ) ≤ 1 / τ := Nat.floor_le (by positivity)
    have hτ_le : τ ≤ (N : ℝ)⁻¹ := by
      have hmul : τ * (N : ℝ) ≤ 1 := by
        calc
          τ * (N : ℝ) ≤ τ * (1 / τ) := mul_le_mul_of_nonneg_left hN_le hτ0.le
          _ = 1 := mul_one_div_cancel hτ0.ne'
      rw [← one_div, le_div_iff₀ hN_pos]
      exact hmul
    have huniv : heavyHitterSet p τ = Finset.univ := by
      ext x
      simp [p, hτ_le]
    rw [huniv, Finset.card_univ, Fintype.card_fin]

end Sharpness

/-! ### Quantum-Informed Heavy-Hitter Refinements -/

section QuantumInformed

/-- Singleton total-variation bound for finite probability distributions:
`|p(x) - q(x)| ≤ d_TV(p, q)`. -/
lemma abs_sub_le_tvDistVec {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (x : Ω) :
    |p x - q x| ≤ tvDistVec p q := by
  simpa using abs_sum_sub_le_tvDistVec (hp.sum_eq_one.trans hq.sum_eq_one.symm) {x}

/-- **Theorem:** if the ideal distribution `p₀` satisfies
`p₀(x*) ≥ c n^{-k}` (`c > 0`, `k ≥ 0`, `n > 0`) and `d_TV(p_ε, p₀) ≤ Δ ≤ (c / 4) n^{-k}`, then for
`τ_q := (c / 4) n^{-k}`: (i) `p_ε(x*) ≥ (3 c / 4) n^{-k} ≥ τ_q` (so `x* ∈ H_{τ_q}(p_ε)`), and
(ii) `|H_{τ_q}(p_ε)| ≤ 1 / τ_q = (4 / c) n^k` (and `τ_q ≤ c / 4`). -/
theorem quantum_informed_heavyHitter {Ω : Type*} [Fintype Ω]
    {p₀ p_eps : Ω → ℝ} (hp₀ : IsProbDist p₀) (hp_eps : IsProbDist p_eps)
    {xStar : Ω} {n : ℕ} {c k Δ : ℝ} (hn : 0 < n) (hc : 0 < c) (hk : 0 ≤ k)
    (hp₀_xStar : c * (n : ℝ) ^ (-k) ≤ p₀ xStar)
    (htv : tvDistVec p_eps p₀ ≤ Δ) (hΔ : Δ ≤ (c / 4) * (n : ℝ) ^ (-k)) :
    let τ_q := (c / 4) * (n : ℝ) ^ (-k)
    (3 * c / 4) * (n : ℝ) ^ (-k) ≤ p_eps xStar ∧
    xStar ∈ heavyHitterSet p_eps τ_q ∧
    ((heavyHitterSet p_eps τ_q).card : ℝ) ≤ 1 / τ_q ∧
    1 / τ_q = (4 / c) * (n : ℝ) ^ k ∧
    τ_q ≤ c / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < (n : ℝ) ^ (-k) := Real.rpow_pos_of_pos hn_pos (-k)
  have hτ_pos : 0 < (c / 4) * (n : ℝ) ^ (-k) := mul_pos (by linarith) hpow_pos
  have habs : |p_eps xStar - p₀ xStar| ≤ (c / 4) * (n : ℝ) ^ (-k) :=
    (abs_sub_le_tvDistVec hp_eps hp₀ xStar).trans (htv.trans hΔ)
  have h_lower : p₀ xStar - (c / 4) * (n : ℝ) ^ (-k) ≤ p_eps xStar := by
    linarith [(abs_sub_le_iff.mp habs).2]
  have h_three_quarters : (3 * c / 4) * (n : ℝ) ^ (-k) ≤ p_eps xStar := by
    have hsub : c * (n : ℝ) ^ (-k) - (c / 4) * (n : ℝ) ^ (-k) =
        (3 * c / 4) * (n : ℝ) ^ (-k) := by ring
    linarith
  have h_mem : xStar ∈ heavyHitterSet p_eps ((c / 4) * (n : ℝ) ^ (-k)) := by
    rw [mem_heavyHitterSet]
    have hq_le : (c / 4) * (n : ℝ) ^ (-k) ≤ (3 * c / 4) * (n : ℝ) ^ (-k) := by nlinarith
    exact hq_le.trans h_three_quarters
  have hcard : ((heavyHitterSet p_eps ((c / 4) * (n : ℝ) ^ (-k))).card : ℝ) ≤
      1 / ((c / 4) * (n : ℝ) ^ (-k)) :=
    card_heavyHitterSet_le hp_eps hτ_pos
  have h_inv : 1 / ((c / 4) * (n : ℝ) ^ (-k)) = (4 / c) * (n : ℝ) ^ k := by
    rw [Real.rpow_neg hn_pos.le k]
    have hpk_ne : (n : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos hn_pos k).ne'
    field_simp [hc.ne', hpk_ne]
  have h_le_quarter : (c / 4) * (n : ℝ) ^ (-k) ≤ c / 4 := by
    have hpow_le : (n : ℝ) ^ (-k) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le k]
      have h1le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1le hk)
    nlinarith
  exact ⟨h_three_quarters, h_mem, hcard, h_inv, h_le_quarter⟩

/-- **Corollary:** under the hypotheses of
`\label{thm:quantum-informed-HH}`, if `0 < δ < 1` and `(8 / τ_q) log (1 / (τ_q δ)) ≤ S`, then with
probability at least `1 - δ > 0` over `S` i.i.d. draws from `p_ε`, `x* ∈ Ĥ_{τ_q / 2}` and
`|Ĥ_{τ_q / 2}| ≤ 2 / τ_q = (8 / c) n^k`. -/
theorem quantum_informed_empirical_retention {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p₀ p_eps : Ω → ℝ} (hp₀ : IsProbDist p₀) (hp_eps : IsProbDist p_eps)
    {xStar : Ω} {n S : ℕ} {c k Δ δ : ℝ} (hn : 0 < n) (hc : 0 < c) (hk : 0 ≤ k)
    (hp₀_xStar : c * (n : ℝ) ^ (-k) ≤ p₀ xStar)
    (htv : tvDistVec p_eps p₀ ≤ Δ) (hΔ : Δ ≤ (c / 4) * (n : ℝ) ^ (-k))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : (8 / ((c / 4) * (n : ℝ) ^ (-k))) *
      Real.log (1 / (((c / 4) * (n : ℝ) ^ (-k)) * δ)) ≤ (S : ℝ)) :
    let τ_q := (c / 4) * (n : ℝ) ^ (-k)
    let μS := Measure.pi fun _ : Fin S ↦ hp_eps.toPMF.toMeasure
    1 - δ ≤
      μS.real {ω | xStar ∈ empiricalHeavyHitters ω (τ_q / 2) ∧
        ((empiricalHeavyHitters ω (τ_q / 2)).card : ℝ) ≤ 2 / τ_q ∧
        2 / τ_q = (8 / c) * (n : ℝ) ^ k} ∧
    0 < μS.real {ω | xStar ∈ empiricalHeavyHitters ω (τ_q / 2) ∧
      ((empiricalHeavyHitters ω (τ_q / 2)).card : ℝ) ≤ 2 / τ_q ∧
      2 / τ_q = (8 / c) * (n : ℝ) ^ k} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < (n : ℝ) ^ (-k) := Real.rpow_pos_of_pos hn_pos (-k)
  have hτ_pos : 0 < (c / 4) * (n : ℝ) ^ (-k) := mul_pos (by linarith) hpow_pos
  have hq := quantum_informed_heavyHitter hp₀ hp_eps hn hc hk hp₀_xStar htv hΔ
  have hmem : xStar ∈ heavyHitterSet p_eps ((c / 4) * (n : ℝ) ^ (-k)) := hq.2.1
  have h2div : 2 / ((c / 4) * (n : ℝ) ^ (-k)) = (8 / c) * (n : ℝ) ^ k := by
    calc
      2 / ((c / 4) * (n : ℝ) ^ (-k))
        = 2 * (1 / ((c / 4) * (n : ℝ) ^ (-k))) := by ring
      _ = 2 * ((4 / c) * (n : ℝ) ^ k) := by rw [hq.2.2.2.1]
      _ = (8 / c) * (n : ℝ) ^ k := by ring
  have hret := heavyHitter_retention_of_sample_budget hp_eps hτ_pos hδ0 hS
  have hprob : 1 - δ ≤
      (Measure.pi fun _ : Fin S ↦ hp_eps.toPMF.toMeasure).real
        {ω | xStar ∈ empiricalHeavyHitters ω ((c / 4) * (n : ℝ) ^ (-k) / 2) ∧
          ((empiricalHeavyHitters ω ((c / 4) * (n : ℝ) ^ (-k) / 2)).card : ℝ) ≤
            2 / ((c / 4) * (n : ℝ) ^ (-k)) ∧
          2 / ((c / 4) * (n : ℝ) ^ (-k)) = (8 / c) * (n : ℝ) ^ k} :=
    hret.trans (measureReal_mono fun ω hω ↦ ⟨hω.1 hmem, hω.2, h2div⟩)
  exact ⟨hprob, lt_of_lt_of_le (sub_pos.mpr hδ1) hprob⟩

end QuantumInformed

end Papers.arxiv_2608_01121
