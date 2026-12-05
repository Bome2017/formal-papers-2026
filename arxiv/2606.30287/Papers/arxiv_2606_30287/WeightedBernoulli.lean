module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksa Milojevic, Benny Sudakov, "On the
   Probability a Weighted Bernoulli Sum Exceeds Its Mean", arXiv:2606.30287,
   https://arxiv.org/abs/2606.30287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Weighted Bernoulli Sums, Monotone Coupling, and the Samuels Boundary

This module develops the probabilistic foundations for weighted sums of independent
`Ber((1 : ℝ), 0, p)` random variables in Aleksa Milojević and Benny Sudakov,
*On the Probability a Weighted Bernoulli Sum Exceeds Its Mean* (`arXiv:2606.30287v1`),
proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace ProbabilityTheory`:

* **Canonical product law and weighted Bernoulli sums**:
  - `bernoulliVecMeasure`, `bernoulliVecMeasure_def`,
    `instIsProbabilityMeasureBernoulliVecMeasure`, `bernoulliVecMeasure_pi`,
    `bernoulliVecMeasure_singleton`, `bernoulliVecMeasure_real_singleton`,
    `bernoulliVecMeasure_real_eq_sum_bool`: the product law on `Fin m → ℝ` of `m` i.i.d.
    `Ber((1 : ℝ), 0, p)` coordinates and its finite `{0, 1}^m` expansion.
  - `hasLaw_eval_bernoulliVecMeasure`, `iIndepFun_eval_bernoulliVecMeasure`,
    `hasLaw_pi_bernoulliVecMeasure`, `measureReal_weightedSum_ge_eq`: coordinate laws, mutual
    independence, joint-law characterization, and tail-probability invariance across probability
    spaces.
  - `pos_of_sum_eq_one`, `nonempty_fin_of_sum_eq_one`,
    `ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure`, `ae_weightedSum_mem_Icc`,
    `integral_weightedSum_eq`, `measureReal_weightedSum_ge_eq_of_fin_one`: nonemptiness,
    almost-sure `[0, 1]` range, expectation `p`, and tightness at `m = 1`.
* **Pointwise and global weighted Bernoulli mean bound conjecture**:
  - `WeightedBernoulliMeanBoundAt`, `weightedBernoulliMeanBoundAt_def`,
    `weightedBernoulliMeanBoundAt_iff`, `WeightedBernoulliMeanBoundAt.le_measureReal_of_hasLaw`,
    `WeightedBernoulliMeanBoundAt.le_measureReal_fintype_of_hasLaw`,
    `weightedBernoulliMeanBoundAt_iff_forall_hasLaw`,
    `weightedBernoulliMeanBoundAt_iff_forall_fintype_hasLaw`: pointwise formulation at `p` and
    equivalence with arbitrary probability spaces and finite index types.
  - `WeightedBernoulliMeanConjecture`, `weightedBernoulliMeanConjecture_def`,
    `weightedBernoulliMeanConjecture_iff`, `weightedBernoulliMeanConjecture_iff_real`,
    `WeightedBernoulliMeanConjecture.le_measureReal_of_hasLaw`: the conjecture on `[0, 1/3]`.
  - `weightedBernoulliMeanBoundAt_zero`, `weightedBernoulliMeanBoundAt_one`,
    `le_measureReal_weightedSum_of_le_weight`: unconditional boundary cases `p = 0`, `p = 1`,
    and single-coordinate domination `p ≤ w i`.
* **Monotone coordinatewise Bernoulli coupling and rational-limit reduction**:
  - `bernoulliCoupling`, `bernoulliCoupling_def`, `hasLaw_fst_bernoulliCoupling`,
    `hasLaw_snd_bernoulliCoupling`, `instIsProbabilityMeasureBernoulliCoupling`,
    `ae_fst_le_snd_bernoulliCoupling`: explicit 3-atom monotone coupling on `ℝ × ℝ` for `q ≤ p`.
  - `bernoulliVecCoupling`, `bernoulliVecCoupling_def`,
    `instIsProbabilityMeasureBernoulliVecCoupling`, `hasLaw_fst_bernoulliVecCoupling`,
    `hasLaw_snd_bernoulliVecCoupling`, `ae_fst_le_snd_bernoulliVecCoupling`: `m`-fold product
    monotone coupling on `Fin m → ℝ × ℝ`.
  - `measureReal_weightedSum_ge_mono`, `weightedBernoulliMeanBoundAt_of_forall_rat_lt`:
    stochastic monotonicity of weighted Bernoulli upper tails and left-continuity reduction from
    rationals in `(0, p)` to real `p`.
* **Samuels boundary reformulation**:
  - `samuelsCandidate`, `samuelsCandidate_def`, `samuelsCandidate_zero`,
    `samuelsCandidate_pos`, `samuelsCandidate_le_one`: Samuels' candidate product `Q_t` and its
    `(0, 1]` bounds when `∑ i, μ i < 1`.
  - `integral_div_mul_bernoulli_eq`, `sum_integral_div_mul_bernoulli_eq_one`,
    `weightedSum_ge_iff_rescaled_ge_one`, `rescaled_ge_one_iff_lt_one_le_one_sub`,
    `weightedSum_ge_iff_rescaled_lt_one_le_one_sub`: rescaling `Z_i = (w_i / p) v_i` to unit
    total mean at the boundary `∑ i, μ_i = 1` of Samuels' problem.

## Source correspondence

* `main.tex`:
  - Section 1, lines 126–130 (weighted Bernoulli sum `X = ⟨w, v⟩ ∈ [0, 1]`, `𝔼[X] = p`, and
    tightness at `m = 1`, `w_1 = 1`): `bernoulliVecMeasure`, `ae_weightedSum_mem_Icc`,
    `integral_weightedSum_eq`, `measureReal_weightedSum_ge_eq_of_fin_one`.
  - Conjecture  (Section 1, lines 131–134): `WeightedBernoulliMeanBoundAt`,
    `WeightedBernoulliMeanConjecture`, `weightedBernoulliMeanBoundAt_iff_forall_hasLaw`,
    `weightedBernoulliMeanConjecture_iff_real`.
  - Section 2, lines 205–207 (coordinatewise monotone Bernoulli coupling and rational
    approximation from below): `bernoulliCoupling`, `bernoulliVecCoupling`,
    `measureReal_weightedSum_ge_mono`, `weightedBernoulliMeanBoundAt_of_forall_rat_lt`.
  - Section 3, lines 225–241 (Samuels' candidate `Q_t` and boundary rescaling `a_i = w_i / p`):
    `samuelsCandidate`, `samuelsCandidate_zero`, `integral_div_mul_bernoulli_eq`,
    `sum_integral_div_mul_bernoulli_eq_one`, `weightedSum_ge_iff_rescaled_ge_one`,
    `rescaled_ge_one_iff_lt_one_le_one_sub`, `weightedSum_ge_iff_rescaled_lt_one_le_one_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### Canonical product law and weighted Bernoulli sums -/

/-- The canonical product law on `Fin m → ℝ` of `m` independent `Ber((1 : ℝ), 0, p)`
random variables. -/
def bernoulliVecMeasure (m : ℕ) (p : unitInterval) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m ↦ Ber((1 : ℝ), 0, p))

/-- Definitional unfolding of `bernoulliVecMeasure` as an `m`-fold product measure. -/
theorem bernoulliVecMeasure_def (m : ℕ) (p : unitInterval) :
    bernoulliVecMeasure m p = Measure.pi (fun _ : Fin m ↦ Ber((1 : ℝ), 0, p)) := by
  rfl

/-- The `m`-fold Bernoulli product law `bernoulliVecMeasure m p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliVecMeasure (m : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliVecMeasure m p) := by
  rw [bernoulliVecMeasure_def]
  infer_instance

@[simp, grind =]
theorem bernoulliVecMeasure_pi (m : ℕ) (p : unitInterval) (s : Fin m → Set ℝ) :
    bernoulliVecMeasure m p (Set.univ.pi s) = ∏ i, Ber((1 : ℝ), 0, p) (s i) := by
  exact Measure.pi_pi _ s

@[simp, grind =]
theorem bernoulliVecMeasure_singleton (m : ℕ) (p : unitInterval) (v : Fin m → ℝ) :
    bernoulliVecMeasure m p {v} = ∏ i, Ber((1 : ℝ), 0, p) {v i} := by
  exact Measure.pi_singleton _ v

@[simp, grind =]
theorem bernoulliVecMeasure_real_singleton (m : ℕ) (p : unitInterval) (v : Fin m → ℝ) :
    (bernoulliVecMeasure m p).real {v} = ∏ i, Ber((1 : ℝ), 0, p).real {v i} := by
  simp only [measureReal_def, bernoulliVecMeasure_singleton]
  exact ENNReal.toReal_prod _ _

/-- Finite `{0, 1}^m` expansion of `(bernoulliVecMeasure m p).real s` for any measurable set
`s ⊆ (Fin m → ℝ)`. -/
theorem bernoulliVecMeasure_real_eq_sum_bool (m : ℕ) (p : unitInterval)
    {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) :
    (bernoulliVecMeasure m p).real s =
      ∑ b : Fin m → Bool,
        s.indicator (fun _ ↦ ∏ i, (if b i then (p : ℝ) else 1 - (p : ℝ)))
          (fun i ↦ if b i then (1 : ℝ) else 0) := by
  classical
  let μB : Measure (Fin m → Bool) := Measure.pi (fun _ : Fin m ↦ Ber(true, false, p))
  let f : (Fin m → Bool) → (Fin m → ℝ) := fun b i ↦ if b i then (1 : ℝ) else 0
  have hf_meas : Measurable f := Measurable.of_discrete
  have hmap : μB.map f = bernoulliVecMeasure m p := by
    rw [bernoulliVecMeasure_def]
    have h1 : ∀ _ : Fin m, AEMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else 0)
        Ber(true, false, p) := fun _ ↦ Measurable.of_discrete.aemeasurable
    simpa [μB, f] using Measure.pi_map_pi h1
  rw [← hmap, map_measureReal_apply hf_meas hs]
  have hset : f ⁻¹' s = ↑(Finset.univ.filter (fun b : Fin m → Bool ↦ f b ∈ s)) := by
    ext b
    simp
  rw [hset, ← sum_measureReal_singleton, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : f b ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hb).elim, Set.indicator_of_mem hb]
    simp only [μB, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases b i <;> simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim, Set.indicator_of_notMem hb]

/-- Each coordinate projection under `bernoulliVecMeasure m p` has law `Ber((1 : ℝ), 0, p)`. -/
theorem hasLaw_eval_bernoulliVecMeasure (m : ℕ) (p : unitInterval) (i : Fin m) :
    HasLaw (fun v : Fin m → ℝ ↦ v i) Ber((1 : ℝ), 0, p) (bernoulliVecMeasure m p) := by
  exact (measurePreserving_eval (fun _ : Fin m ↦ Ber((1 : ℝ), 0, p)) i).hasLaw

/-- The coordinate projections under `bernoulliVecMeasure m p` are mutually independent. -/
theorem iIndepFun_eval_bernoulliVecMeasure (m : ℕ) (p : unitInterval) :
    iIndepFun (fun (i : Fin m) (v : Fin m → ℝ) ↦ v i) (bernoulliVecMeasure m p) := by
  exact iIndepFun_pi (μ := fun _ : Fin m ↦ Ber((1 : ℝ), 0, p)) (X := fun _ ↦ id)
    (fun _ ↦ aemeasurable_id)

/-- Any family of `m` mutually independent `Ber((1 : ℝ), 0, p)` random variables has joint law
`bernoulliVecMeasure m p`. -/
theorem hasLaw_pi_bernoulliVecMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {p : unitInterval} {v : Fin m → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    HasLaw (fun ω i ↦ v i ω) (bernoulliVecMeasure m p) P := by
  exact hv_indep.hasLaw_pi hv_law

/-- The upper-tail probability `ℙ[∑ i, w i * v i ≥ t]` of any i.i.d. `Ber((1 : ℝ), 0, p)` family
equals the corresponding probability under `bernoulliVecMeasure m p`. -/
theorem measureReal_weightedSum_ge_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {p : unitInterval} {v : Fin m → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) (w : Fin m → ℝ) (t : ℝ) :
    P.real {ω | t ≤ ∑ i, w i * v i ω} =
      (bernoulliVecMeasure m p).real {u | t ≤ ∑ i, w i * u i} := by
  have hmeas : MeasurableSet {u : Fin m → ℝ | t ≤ ∑ i, w i * u i} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  exact (hasLaw_pi_bernoulliVecMeasure hv_indep hv_law).measureReal_eq hmeas

/-- If `w : Fin m → ℝ` has coordinate sum `1`, then the dimension `m` is strictly positive. -/
theorem pos_of_sum_eq_one {m : ℕ} {w : Fin m → ℝ} (hw_sum : ∑ i, w i = 1) : 0 < m := by
  refine Nat.pos_of_ne_zero fun hm ↦ ?_
  subst hm
  simp at hw_sum

/-- If `w : Fin m → ℝ` has coordinate sum `1`, then `Fin m` is nonempty. -/
theorem nonempty_fin_of_sum_eq_one {m : ℕ} {w : Fin m → ℝ} (hw_sum : ∑ i, w i = 1) :
    Nonempty (Fin m) :=
  Fin.pos_iff_nonempty.mp (pos_of_sum_eq_one hw_sum)

/-- A random variable with law `Ber((1 : ℝ), 0, p)` almost surely takes values in `{0, 1}`. -/
theorem ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1 := by
  have hp : Measurable (fun x : ℝ ↦ x = 0 ∨ x = 1) :=
    measurableSet_setOfPred.mp ((measurableSet_singleton 0).union (measurableSet_singleton 1))
  rw [hX.ae_iff hp, eventually_iff, mem_ae_iff]
  have hs : MeasurableSet ({x : ℝ | x = 0 ∨ x = 1}ᶜ) :=
    ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl
  exact bernoulliMeasure_apply_of_notMem_of_notMem p hs (by simp) (by simp)

/-- For nonnegative weights `w : Fin m → ℝ` summing to `1` and `Ber((1 : ℝ), 0, p)` variables
`v i`, the weighted sum `∑ i, w i * v i ω` almost surely lies in `[0, 1]`. -/
theorem ae_weightedSum_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_pos : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    {p : unitInterval} {v : Fin m → Ω → ℝ}
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    ∀ᵐ ω ∂P, ∑ i, w i * v i ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin m, v i ω = 0 ∨ v i ω = 1 :=
    eventually_all.mpr fun i ↦ ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hv_law i)
  refine hall.mono fun ω hω ↦ ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i) ?_
    rcases hω i with h0 | h1 <;> linarith
  · calc
      ∑ i, w i * v i ω ≤ ∑ i, w i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_pos i)
        rcases hω i with h0 | h1 <;> linarith
      _ = ∑ i, w i := by simp
      _ = 1 := hw_sum

/-- For weights `w : Fin m → ℝ` summing to `1` and `Ber((1 : ℝ), 0, p)` random variables `v i`,
the expectation of the weighted sum `∑ i, w i * v i` equals `p`. -/
theorem integral_weightedSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_sum : ∑ i, w i = 1) {p : unitInterval}
    {v : Fin m → Ω → ℝ} (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    ∫ ω, (∑ i, w i * v i ω) ∂P = (p : ℝ) := by
  have hint : ∀ i : Fin m, Integrable (fun ω ↦ w i * v i ω) P := fun i ↦
    ((hv_law i).integrable (integrable_bernoulliMeasure 1 0 p id)).const_mul (w i)
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  have hterm : ∀ i : Fin m, ∫ ω, w i * v i ω ∂P = w i * (p : ℝ) := fun i ↦ by
    rw [integral_const_mul, TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hv_law i)]
  simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul]

/-- Tightness example in dimension `m = 1` with unit weight `w = 1`: for `0 < p`, a single
`Ber((1 : ℝ), 0, p)` variable satisfies `ℙ[∑ i : Fin 1, 1 * v i ≥ p] = p`. -/
theorem measureReal_weightedSum_ge_eq_of_fin_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} (hp : 0 < (p : ℝ)) {v : Fin 1 → Ω → ℝ}
    (hv : HasLaw (v 0) Ber((1 : ℝ), 0, p) P) :
    P.real {ω | (p : ℝ) ≤ ∑ i : Fin 1, (1 : ℝ) * v i ω} = (p : ℝ) := by
  have hset : {ω | (p : ℝ) ≤ ∑ i : Fin 1, (1 : ℝ) * v i ω} = {ω | (p : ℝ) ≤ v 0 ω} := by
    ext ω
    simp
  rw [hset, hv.measureReal_eq (p := fun x : ℝ ↦ (p : ℝ) ≤ x) measurableSet_Ici]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p measurableSet_Ici p.2.2 (not_le_of_gt hp)

/-! ### Pointwise and global weighted Bernoulli mean bound conjecture -/

/-- Pointwise predicate at parameter `p ∈ [0, 1]` asserting that for every positive weight vector
`w : Fin m → ℝ` summing to `1`, an i.i.d. `Ber((1 : ℝ), 0, p)` vector `v` satisfies
`ℙ[∑ i, w i * v i ≥ p] ≥ p`. -/
def WeightedBernoulliMeanBoundAt (p : unitInterval) : Prop :=
  ∀ ⦃m : ℕ⦄ (w : Fin m → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
    (p : ℝ) ≤ (bernoulliVecMeasure m p).real {v : Fin m → ℝ | (p : ℝ) ≤ ∑ i, w i * v i}

/-- Definitional unfolding of `WeightedBernoulliMeanBoundAt`. -/
theorem weightedBernoulliMeanBoundAt_def (p : unitInterval) :
    WeightedBernoulliMeanBoundAt p =
      ∀ ⦃m : ℕ⦄ (w : Fin m → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (p : ℝ) ≤ (bernoulliVecMeasure m p).real {v : Fin m → ℝ | (p : ℝ) ≤ ∑ i, w i * v i} := by
  rfl

@[simp, grind =]
theorem weightedBernoulliMeanBoundAt_iff {p : unitInterval} :
    WeightedBernoulliMeanBoundAt p ↔
      ∀ ⦃m : ℕ⦄ (w : Fin m → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (p : ℝ) ≤ (bernoulliVecMeasure m p).real {v : Fin m → ℝ | (p : ℝ) ≤ ∑ i, w i * v i} := by
  exact Iff.rfl

/-- Eliminator transferring `WeightedBernoulliMeanBoundAt p` to any family of `m` mutually
independent `Ber((1 : ℝ), 0, p)` random variables on an arbitrary measurable space. -/
theorem WeightedBernoulliMeanBoundAt.le_measureReal_of_hasLaw {p : unitInterval}
    (hp : WeightedBernoulliMeanBoundAt p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {v : Fin m → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} := by
  rw [measureReal_weightedSum_ge_eq hv_indep hv_law w (p : ℝ)]
  exact hp w hw_pos hw_sum

/-- Eliminator transferring `WeightedBernoulliMeanBoundAt p` to any `Fintype`-indexed family of
mutually independent `Ber((1 : ℝ), 0, p)` random variables on an arbitrary measurable space. -/
theorem WeightedBernoulliMeanBoundAt.le_measureReal_fintype_of_hasLaw {p : unitInterval}
    (hp : WeightedBernoulliMeanBoundAt p) {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {v : ι → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} := by
  let e := Fintype.equivFin ι
  have hw'_pos : ∀ j : Fin (Fintype.card ι), 0 < w (e.symm j) := fun j ↦ hw_pos (e.symm j)
  have hw'_sum : ∑ j : Fin (Fintype.card ι), w (e.symm j) = 1 := by
    rw [Equiv.sum_comp e.symm w, hw_sum]
  have hv'_indep : iIndepFun (fun j : Fin (Fintype.card ι) ↦ v (e.symm j)) P :=
    hv_indep.precomp e.symm.injective
  have hv'_law : ∀ j : Fin (Fintype.card ι), HasLaw (v (e.symm j)) Ber((1 : ℝ), 0, p) P :=
    fun j ↦ hv_law (e.symm j)
  have hset : {ω | (p : ℝ) ≤ ∑ i : ι, w i * v i ω} =
      {ω | (p : ℝ) ≤ ∑ j : Fin (Fintype.card ι), w (e.symm j) * v (e.symm j) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Equiv.sum_comp e.symm (fun i ↦ w i * v i ω)]
  rw [hset]
  exact hp.le_measureReal_of_hasLaw hw'_pos hw'_sum hv'_indep hv'_law

/-- Equivalence between `WeightedBernoulliMeanBoundAt p` on the canonical product space and the
corresponding lower bound across all probability spaces. -/
theorem weightedBernoulliMeanBoundAt_iff_forall_hasLaw (p : unitInterval) :
    WeightedBernoulliMeanBoundAt p ↔
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
        ∀ (v : Fin m → Ω → ℝ), iIndepFun v P →
          (∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) →
          (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} := by
  refine ⟨fun hp Ω _ P _ m w hw_pos hw_sum v hv_indep hv_law ↦
    hp.le_measureReal_of_hasLaw hw_pos hw_sum hv_indep hv_law, fun h m w hw_pos hw_sum ↦ ?_⟩
  exact h (Fin m → ℝ) (bernoulliVecMeasure m p) m w hw_pos hw_sum
    (fun i u ↦ u i) (iIndepFun_eval_bernoulliVecMeasure m p)
    (hasLaw_eval_bernoulliVecMeasure m p)

/-- Equivalence between `WeightedBernoulliMeanBoundAt p` and the lower bound across all probability
spaces and arbitrary finite index types. -/
theorem weightedBernoulliMeanBoundAt_iff_forall_fintype_hasLaw (p : unitInterval) :
    WeightedBernoulliMeanBoundAt p ↔
      ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
        (w : ι → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
        ∀ (v : ι → Ω → ℝ), iIndepFun v P →
          (∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) →
          (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} := by
  refine ⟨fun hp Ω ι _ _ P _ w hw_pos hw_sum v hv_indep hv_law ↦
    hp.le_measureReal_fintype_of_hasLaw hw_pos hw_sum hv_indep hv_law,
    fun h m w hw_pos hw_sum ↦ ?_⟩
  exact h (Fin m → ℝ) (Fin m) (bernoulliVecMeasure m p) w hw_pos hw_sum
    (fun i u ↦ u i) (iIndepFun_eval_bernoulliVecMeasure m p)
    (hasLaw_eval_bernoulliVecMeasure m p)

/-- The weighted Bernoulli mean bound conjecture of Milojević and Sudakov: for every
`p ∈ [0, 1/3]` and every positive weight vector `w : Fin m → ℝ` summing to `1`, an i.i.d.
`Ber((1 : ℝ), 0, p)` vector `v` satisfies `ℙ[∑ i, w i * v i ≥ p] ≥ p`. -/
def WeightedBernoulliMeanConjecture : Prop :=
  ∀ p : unitInterval, (p : ℝ) ≤ 1 / 3 → WeightedBernoulliMeanBoundAt p

/-- Definitional unfolding of `WeightedBernoulliMeanConjecture`. -/
theorem weightedBernoulliMeanConjecture_def :
    WeightedBernoulliMeanConjecture =
      ∀ p : unitInterval, (p : ℝ) ≤ 1 / 3 → WeightedBernoulliMeanBoundAt p := by
  rfl

@[simp, grind =]
theorem weightedBernoulliMeanConjecture_iff :
    WeightedBernoulliMeanConjecture ↔
      ∀ p : unitInterval, (p : ℝ) ≤ 1 / 3 → WeightedBernoulliMeanBoundAt p := by
  exact Iff.rfl

/-- Real-parameter reformulation of `WeightedBernoulliMeanConjecture` over `0 ≤ p ≤ 1 / 3`. -/
theorem weightedBernoulliMeanConjecture_iff_real :
    WeightedBernoulliMeanConjecture ↔
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp3 : p ≤ 1 / 3),
        WeightedBernoulliMeanBoundAt ⟨p, hp0, by linarith⟩ := by
  exact ⟨fun h p hp0 hp3 ↦ h ⟨p, hp0, by linarith⟩ hp3,
    fun h ⟨p, hp0, _⟩ hp3 ↦ h p hp0 hp3⟩

/-- Eliminator applying `WeightedBernoulliMeanConjecture` at `p ≤ 1 / 3` to an i.i.d.
`Ber((1 : ℝ), 0, p)` family on an arbitrary measurable space. -/
theorem WeightedBernoulliMeanConjecture.le_measureReal_of_hasLaw
    (hconj : WeightedBernoulliMeanConjecture) {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 3)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {w : Fin m → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) {v : Fin m → Ω → ℝ}
    (hv_indep : iIndepFun v P) (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} :=
  (hconj p hp).le_measureReal_of_hasLaw hw_pos hw_sum hv_indep hv_law

/-- Unconditional validity of `WeightedBernoulliMeanBoundAt` at `p = 0`. -/
theorem weightedBernoulliMeanBoundAt_zero : WeightedBernoulliMeanBoundAt 0 := by
  intro m w _ _
  exact measureReal_nonneg

/-- Unconditional validity of `WeightedBernoulliMeanBoundAt` at `p = 1`. -/
theorem weightedBernoulliMeanBoundAt_one : WeightedBernoulliMeanBoundAt 1 := by
  intro m w _ hw_sum
  have hall : ∀ᵐ v ∂bernoulliVecMeasure m 1, ∀ i : Fin m, v i = 1 := by
    refine eventually_all.mpr fun i ↦ ?_
    have hlaw := hasLaw_eval_bernoulliVecMeasure m 1 i
    rw [bernoulliMeasure_one] at hlaw
    exact hlaw.ae_eq_of_dirac
  have hae :
      ({v : Fin m → ℝ | (1 : ℝ) ≤ ∑ i, w i * v i} : Set (Fin m → ℝ)) =ᵐ[bernoulliVecMeasure m 1]
        Set.univ := by
    refine Filter.eventuallyEqSet_univ.mpr (hall.mono fun v hv ↦ ?_)
    simp_rw [hv, mul_one, hw_sum]
    exact le_rfl
  change (1 : ℝ) ≤ (bernoulliVecMeasure m 1).real {v | (1 : ℝ) ≤ ∑ i, w i * v i}
  rw [measureReal_congr hae, probReal_univ]

/-- If all weights are nonnegative and at least one weight satisfies `p ≤ w i`, then the weighted
sum of `Ber((1 : ℝ), 0, p)` variables exceeds `p` with probability at least `p` (without requiring
mutual independence). -/
theorem le_measureReal_weightedSum_of_le_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) {p : unitInterval}
    (hw_ge : ∃ i, (p : ℝ) ≤ w i) {v : Fin m → Ω → ℝ}
    (hv_law : ∀ j, HasLaw (v j) Ber((1 : ℝ), 0, p) P) :
    (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ j, w j * v j ω} := by
  rcases hw_ge with ⟨i, hi⟩
  have hprob : IsProbabilityMeasure P := (hv_law i).isProbabilityMeasure
  have hp_eq : P.real {ω | v i ω = 1} = (p : ℝ) := by
    rw [(hv_law i).measureReal_eq (p := fun x : ℝ ↦ x = 1) (measurableSet_singleton 1)]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl
      (by norm_num)
  have hnonneg_ae : ∀ᵐ ω ∂P, ∀ j : Fin m, 0 ≤ v j ω := by
    refine eventually_all.mpr fun j ↦ ?_
    refine (ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hv_law j)).mono fun ω hω ↦ ?_
    rcases hω with h0 | h1 <;> linarith
  have hle_ae : ({ω | v i ω = 1} : Set Ω) ≤ᵐ[P] {ω | (p : ℝ) ≤ ∑ j, w j * v j ω} := by
    refine hnonneg_ae.mono fun ω hω hvi ↦ ?_
    change (p : ℝ) ≤ ∑ j, w j * v j ω
    have hvi' : v i ω = 1 := hvi
    calc
      (p : ℝ) ≤ w i := hi
      _ = w i * v i ω := by rw [hvi', mul_one]
      _ ≤ ∑ j, w j * v j ω :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw_nonneg j) (hω j)) (Finset.mem_univ i)
  calc
    (p : ℝ) = P.real {ω | v i ω = 1} := hp_eq.symm
    _ ≤ P.real {ω | (p : ℝ) ≤ ∑ j, w j * v j ω} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hle_ae)

/-! ### Monotone coordinatewise Bernoulli coupling and rational-limit reduction -/

/-- The canonical 3-atom monotone coupling of `Ber((1 : ℝ), 0, q)` and `Ber((1 : ℝ), 0, p)` on
`ℝ × ℝ` for `q ≤ p`, assigning mass `q` to `(1, 1)`, mass `p - q` to `(0, 1)`, and mass `1 - p`
to `(0, 0)`. -/
def bernoulliCoupling {q p : unitInterval} (hqp : q ≤ p) : Measure (ℝ × ℝ) :=
  unitInterval.toNNReal q • Measure.dirac ((1 : ℝ), (1 : ℝ)) +
    unitInterval.toNNReal
      ⟨(p : ℝ) - (q : ℝ), sub_nonneg.mpr hqp, (sub_le_self (p : ℝ) q.2.1).trans p.2.2⟩ •
      Measure.dirac ((0 : ℝ), (1 : ℝ)) +
    unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac ((0 : ℝ), (0 : ℝ))

/-- Definitional unfolding of `bernoulliCoupling`. -/
theorem bernoulliCoupling_def {q p : unitInterval} (hqp : q ≤ p) :
    bernoulliCoupling hqp =
      unitInterval.toNNReal q • Measure.dirac ((1 : ℝ), (1 : ℝ)) +
        unitInterval.toNNReal
          ⟨(p : ℝ) - (q : ℝ), sub_nonneg.mpr hqp, (sub_le_self (p : ℝ) q.2.1).trans p.2.2⟩ •
          Measure.dirac ((0 : ℝ), (1 : ℝ)) +
        unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
  rfl

/-- The first marginal of `bernoulliCoupling hqp` is `Ber((1 : ℝ), 0, q)`. -/
theorem hasLaw_fst_bernoulliCoupling {q p : unitInterval} (hqp : q ≤ p) :
    HasLaw Prod.fst Ber((1 : ℝ), 0, q) (bernoulliCoupling hqp) := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  rw [bernoulliCoupling_def, bernoulliMeasure_def,
    Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst,
    Measure.map_dirac' measurable_fst, add_assoc, ← add_smul]
  congr 2
  ext
  simp only [NNReal.coe_add, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  ring

/-- The second marginal of `bernoulliCoupling hqp` is `Ber((1 : ℝ), 0, p)`. -/
theorem hasLaw_snd_bernoulliCoupling {q p : unitInterval} (hqp : q ≤ p) :
    HasLaw Prod.snd Ber((1 : ℝ), 0, p) (bernoulliCoupling hqp) := by
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  rw [bernoulliCoupling_def, bernoulliMeasure_def,
    Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd,
    Measure.map_dirac' measurable_snd, ← add_smul]
  congr 2
  ext
  simp only [NNReal.coe_add, unitInterval.coe_toNNReal]
  ring

/-- The 3-atom monotone coupling `bernoulliCoupling hqp` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliCoupling {q p : unitInterval} (hqp : q ≤ p) :
    IsProbabilityMeasure (bernoulliCoupling hqp) :=
  (hasLaw_fst_bernoulliCoupling hqp).isProbabilityMeasure

/-- Under `bernoulliCoupling hqp`, the first coordinate almost surely never exceeds the second. -/
theorem ae_fst_le_snd_bernoulliCoupling {q p : unitInterval} (hqp : q ≤ p) :
    ∀ᵐ z ∂bernoulliCoupling hqp, z.1 ≤ z.2 := by
  rw [eventually_iff, mem_ae_iff, bernoulliCoupling_def]
  have hs : MeasurableSet ({z : ℝ × ℝ | z.1 ≤ z.2}ᶜ) :=
    (measurableSet_le measurable_fst measurable_snd).compl
  simp [hs]

/-- The `m`-fold product coupling on `Fin m → ℝ × ℝ` of `bernoulliVecMeasure m q` and
`bernoulliVecMeasure m p` for `q ≤ p`. -/
def bernoulliVecCoupling (m : ℕ) {q p : unitInterval} (hqp : q ≤ p) :
    Measure (Fin m → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin m ↦ bernoulliCoupling hqp)

/-- Definitional unfolding of `bernoulliVecCoupling`. -/
theorem bernoulliVecCoupling_def (m : ℕ) {q p : unitInterval} (hqp : q ≤ p) :
    bernoulliVecCoupling m hqp = Measure.pi (fun _ : Fin m ↦ bernoulliCoupling hqp) := by
  rfl

/-- The `m`-fold monotone coupling `bernoulliVecCoupling m hqp` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliVecCoupling (m : ℕ) {q p : unitInterval}
    (hqp : q ≤ p) : IsProbabilityMeasure (bernoulliVecCoupling m hqp) := by
  rw [bernoulliVecCoupling_def]
  infer_instance

/-- Coordinatewise first projection under `bernoulliVecCoupling m hqp` has law
`bernoulliVecMeasure m q`. -/
theorem hasLaw_fst_bernoulliVecCoupling (m : ℕ) {q p : unitInterval} (hqp : q ≤ p) :
    HasLaw (fun z (i : Fin m) ↦ (z i).1) (bernoulliVecMeasure m q)
      (bernoulliVecCoupling m hqp) := by
  refine ⟨(Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).aemeasurable,
    ?_⟩
  rw [bernoulliVecCoupling_def, bernoulliVecMeasure_def]
  have hfst := (hasLaw_fst_bernoulliCoupling hqp).map_eq
  have h1 : ∀ _ : Fin m, SigmaFinite ((bernoulliCoupling hqp).map Prod.fst) := fun _ ↦ by
    rw [hfst]
    infer_instance
  rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
  simp_rw [hfst]

/-- Coordinatewise second projection under `bernoulliVecCoupling m hqp` has law
`bernoulliVecMeasure m p`. -/
theorem hasLaw_snd_bernoulliVecCoupling (m : ℕ) {q p : unitInterval} (hqp : q ≤ p) :
    HasLaw (fun z (i : Fin m) ↦ (z i).2) (bernoulliVecMeasure m p)
      (bernoulliVecCoupling m hqp) := by
  refine ⟨(Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)).aemeasurable,
    ?_⟩
  rw [bernoulliVecCoupling_def, bernoulliVecMeasure_def]
  have hsnd := (hasLaw_snd_bernoulliCoupling hqp).map_eq
  have h2 : ∀ _ : Fin m, SigmaFinite ((bernoulliCoupling hqp).map Prod.snd) := fun _ ↦ by
    rw [hsnd]
    infer_instance
  rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]
  simp_rw [hsnd]

/-- Under `bernoulliVecCoupling m hqp`, every coordinate of the first vector is almost surely at
most the corresponding coordinate of the second vector. -/
theorem ae_fst_le_snd_bernoulliVecCoupling (m : ℕ) {q p : unitInterval} (hqp : q ≤ p) :
    ∀ᵐ z ∂bernoulliVecCoupling m hqp, ∀ i : Fin m, (z i).1 ≤ (z i).2 := by
  rw [bernoulliVecCoupling_def]
  exact Measure.ae_le_pi (fun _ ↦ ae_fst_le_snd_bernoulliCoupling hqp)

/-- Stochastic monotonicity of nonnegative weighted Bernoulli sums: for nonnegative weights `w`,
`q ≤ p` in `[0, 1]`, and any real threshold `t`, the upper-tail probability under
`bernoulliVecMeasure m q` is at most that under `bernoulliVecMeasure m p`. -/
theorem measureReal_weightedSum_ge_mono {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {q p : unitInterval} (hqp : q ≤ p) (t : ℝ) :
    (bernoulliVecMeasure m q).real {u | t ≤ ∑ i, w i * u i} ≤
      (bernoulliVecMeasure m p).real {v | t ≤ ∑ i, w i * v i} := by
  have hmeas : MeasurableSet {u : Fin m → ℝ | t ≤ ∑ i, w i * u i} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  rw [← (hasLaw_fst_bernoulliVecCoupling m hqp).measureReal_eq hmeas,
    ← (hasLaw_snd_bernoulliVecCoupling m hqp).measureReal_eq hmeas]
  have hle_ae :
      ({z : Fin m → ℝ × ℝ | t ≤ ∑ i, w i * (z i).1} : Set (Fin m → ℝ × ℝ)) ≤ᵐ[
        bernoulliVecCoupling m hqp]
      {z : Fin m → ℝ × ℝ | t ≤ ∑ i, w i * (z i).2} := by
    refine (ae_fst_le_snd_bernoulliVecCoupling m hqp).mono fun z hz hsum ↦ ?_
    exact le_trans hsum (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz i) (hw i))
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_ae)

/-- Left-continuity reduction from rationals: if `WeightedBernoulliMeanBoundAt` holds at every
rational `q ∈ (0, p)`, then `WeightedBernoulliMeanBoundAt p` holds. -/
theorem weightedBernoulliMeanBoundAt_of_forall_rat_lt {p : unitInterval}
    (hrat : ∀ (q : ℚ) (hq0 : 0 < (q : ℝ)) (hqp : (q : ℝ) < (p : ℝ)),
      WeightedBernoulliMeanBoundAt ⟨(q : ℝ), hq0.le, hqp.le.trans p.2.2⟩) :
    WeightedBernoulliMeanBoundAt p := by
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp_pos
  · have hp_zero : p = 0 := Subtype.ext hp0.symm
    rw [hp_zero]
    exact weightedBernoulliMeanBoundAt_zero
  · intro m w hw_pos hw_sum
    have hlow_lt : ∀ k : ℕ, max ((p : ℝ) / 2) ((p : ℝ) - 1 / ((k : ℝ) + 1)) < (p : ℝ) := by
      intro k
      refine max_lt (by linarith) ?_
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    choose r hr_gt hr_lt using fun k : ℕ ↦ exists_rat_btwn (hlow_lt k)
    let q : ℕ → ℚ := fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one r
    have hq_pos : ∀ n : ℕ, 0 < (q n : ℝ) := by
      intro n
      have h0 : r 0 ≤ q n :=
        Finset.le_sup' r (Finset.mem_range.mpr (Nat.zero_lt_succ n))
      have hr0 : (0 : ℝ) < (r 0 : ℝ) :=
        lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (hr_gt 0).le)
      exact hr0.trans_le (Rat.cast_mono h0)
    have hq_lt : ∀ n : ℕ, (q n : ℝ) < (p : ℝ) := by
      intro n
      obtain ⟨k, _, hqk⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one r
      change q n = r k at hqk
      rw [hqk]
      exact hr_lt k
    have hq_mono : Monotone (fun n : ℕ ↦ (q n : ℝ)) := by
      intro a b hab
      exact Rat.cast_mono
        (Finset.sup'_mono r (Finset.range_mono (Nat.add_le_add_right hab 1))
          Finset.nonempty_range_add_one)
    have hq_tendsto : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 (p : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ (p : ℝ) - 1 / ((n : ℝ) + 1))
        (h := fun _ : ℕ ↦ (p : ℝ)) ?_ tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ (hq_lt n).le)
      · simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · have hrn : r n ≤ q n :=
          Finset.le_sup' r (Finset.mem_range.mpr (Nat.lt_succ_self n))
        exact ((le_max_right _ _).trans (hr_gt n).le).trans (Rat.cast_mono hrn)
    let E : ℕ → Set (Fin m → ℝ) := fun n ↦ {v | (q n : ℝ) ≤ ∑ i, w i * v i}
    have hE_meas : ∀ n : ℕ, NullMeasurableSet (E n) (bernoulliVecMeasure m p) := fun n ↦
      (measurableSet_le measurable_const
        (Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul (measurable_pi_apply i))).nullMeasurableSet
    have hE_anti : Antitone E := fun a b hab v hv ↦ le_trans (hq_mono hab) hv
    have hE_inter : (⋂ n : ℕ, E n) = {v : Fin m → ℝ | (p : ℝ) ≤ ∑ i, w i * v i} := by
      ext v
      simp only [Set.mem_iInter, E, Set.mem_ofPred_eq]
      refine ⟨fun hv ↦ le_of_tendsto hq_tendsto (Eventually.of_forall hv),
        fun hv n ↦ le_trans (hq_lt n).le hv⟩
    have hE_bound : ∀ n : ℕ, (q n : ℝ) ≤ (bernoulliVecMeasure m p).real (E n) := by
      intro n
      let qI : unitInterval := ⟨(q n : ℝ), (hq_pos n).le, (hq_lt n).le.trans p.2.2⟩
      have h1 : (q n : ℝ) ≤ (bernoulliVecMeasure m qI).real (E n) :=
        hrat (q n) (hq_pos n) (hq_lt n) w hw_pos hw_sum
      have h2 : (bernoulliVecMeasure m qI).real (E n) ≤ (bernoulliVecMeasure m p).real (E n) :=
        measureReal_weightedSum_ge_mono (fun i ↦ (hw_pos i).le) (hq_lt n).le (q n : ℝ)
      exact h1.trans h2
    have hμ_tendsto : Tendsto (fun n : ℕ ↦ (bernoulliVecMeasure m p).real (E n)) atTop
        (𝓝 ((bernoulliVecMeasure m p).real {v : Fin m → ℝ | (p : ℝ) ≤ ∑ i, w i * v i})) := by
      have hraw := tendsto_measure_iInter_atTop hE_meas hE_anti
        ⟨0, measure_ne_top (bernoulliVecMeasure m p) (E 0)⟩
      rw [hE_inter] at hraw
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hraw
    exact le_of_tendsto_of_tendsto hq_tendsto hμ_tendsto (Eventually.of_forall hE_bound)

/-! ### Samuels boundary reformulation -/

/-- Samuels' candidate product `Q_t(μ)` (`0`-indexed over `Fin ℓ`): for `t : Fin ℓ`,
`∏_{i ≥ t} (1 - μ_i / (1 - ∑_{j < t} μ_j))`. -/
def samuelsCandidate {ℓ : ℕ} (μ : Fin ℓ → ℝ) (t : Fin ℓ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i ↦ t ≤ i),
    (1 - μ i / (1 - ∑ j ∈ Finset.univ.filter (fun j ↦ j < t), μ j))

/-- Definitional unfolding of `samuelsCandidate`. -/
theorem samuelsCandidate_def {ℓ : ℕ} (μ : Fin ℓ → ℝ) (t : Fin ℓ) :
    samuelsCandidate μ t =
      ∏ i ∈ Finset.univ.filter (fun i ↦ t ≤ i),
        (1 - μ i / (1 - ∑ j ∈ Finset.univ.filter (fun j ↦ j < t), μ j)) := by
  rfl

@[simp]
theorem samuelsCandidate_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (μ : Fin ℓ → ℝ) :
    samuelsCandidate μ ⟨0, hℓ⟩ = ∏ i, (1 - μ i) := by
  rw [samuelsCandidate_def]
  have hlt : Finset.univ.filter (fun j : Fin ℓ ↦ j < ⟨0, hℓ⟩) = ∅ := by
    ext j
    simp [Fin.lt_def]
  have hle : Finset.univ.filter (fun i : Fin ℓ ↦ (⟨0, hℓ⟩ : Fin ℓ) ≤ i) = Finset.univ := by
    ext i
    simp [Fin.le_def]
  rw [hlt, hle, Finset.sum_empty, sub_zero]
  simp only [div_one]

private lemma samuelsCandidate_factor_mem_Ioc {ℓ : ℕ} {μ : Fin ℓ → ℝ}
    (hμ_nonneg : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i < 1) {t i : Fin ℓ} (hti : t ≤ i) :
    0 < 1 - μ i / (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j < t), μ j) ∧
      1 - μ i / (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j < t), μ j) ≤ 1 := by
  have hin : i ∉ Finset.univ.filter (fun j : Fin ℓ ↦ j < t) := by
    simp [not_lt_of_ge hti]
  have hpart : μ i + ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j < t), μ j ≤ ∑ j, μ j := by
    rw [← Finset.sum_insert hin]
    exact Finset.sum_le_univ_sum_of_nonneg hμ_nonneg
  have hsum_lt : μ i + ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j < t), μ j < 1 :=
    hpart.trans_lt hμ_sum
  have hdenom : 0 < 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j < t), μ j := by
    linarith [hμ_nonneg i]
  have hdiv_lt : μ i / (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j < t), μ j) < 1 :=
    (div_lt_one hdenom).mpr (by linarith)
  have hdiv_nonneg : 0 ≤ μ i / (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ j < t), μ j) :=
    div_nonneg (hμ_nonneg i) hdenom.le
  exact ⟨by linarith, by linarith⟩

/-- When `μ` has nonnegative entries summing to strictly less than `1`, every Samuels candidate
`samuelsCandidate μ t` is strictly positive. -/
theorem samuelsCandidate_pos {ℓ : ℕ} {μ : Fin ℓ → ℝ} (hμ_nonneg : ∀ i, 0 ≤ μ i)
    (hμ_sum : ∑ i, μ i < 1) (t : Fin ℓ) :
    0 < samuelsCandidate μ t := by
  rw [samuelsCandidate_def]
  exact Finset.prod_pos fun i hi ↦
    (samuelsCandidate_factor_mem_Ioc hμ_nonneg hμ_sum (Finset.mem_filter.mp hi).2).1

/-- When `μ` has nonnegative entries summing to strictly less than `1`, every Samuels candidate
`samuelsCandidate μ t` is at most `1`. -/
theorem samuelsCandidate_le_one {ℓ : ℕ} {μ : Fin ℓ → ℝ} (hμ_nonneg : ∀ i, 0 ≤ μ i)
    (hμ_sum : ∑ i, μ i < 1) (t : Fin ℓ) :
    samuelsCandidate μ t ≤ 1 := by
  rw [samuelsCandidate_def]
  exact Finset.prod_le_one₀
    (fun i hi ↦
      (samuelsCandidate_factor_mem_Ioc hμ_nonneg hμ_sum (Finset.mem_filter.mp hi).2).1.le)
    (fun i hi ↦
      (samuelsCandidate_factor_mem_Ioc hμ_nonneg hμ_sum (Finset.mem_filter.mp hi).2).2)

/-- Rescaling a `Ber((1 : ℝ), 0, p)` variable `v i` by `w i / p` (for `0 < p`) yields a random
variable of mean `w i`. -/
theorem integral_div_mul_bernoulli_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (w : Fin m → ℝ) {p : unitInterval} (hp : 0 < (p : ℝ))
    {v : Fin m → Ω → ℝ} {i : Fin m} (hv : HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    ∫ ω, ((w i / (p : ℝ)) * v i ω) ∂P = w i := by
  rw [integral_const_mul, TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hv,
    div_mul_cancel₀ _ hp.ne']

/-- For weights `w : Fin m → ℝ` summing to `1` and `0 < p`, the rescaled Bernoulli variables
`Z_i = (w i / p) * v i` have expectations summing to the Samuels boundary value `1`. -/
theorem sum_integral_div_mul_bernoulli_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_sum : ∑ i, w i = 1) {p : unitInterval} (hp : 0 < (p : ℝ))
    {v : Fin m → Ω → ℝ} (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    ∑ i, ∫ ω, ((w i / (p : ℝ)) * v i ω) ∂P = 1 := by
  simp_rw [integral_div_mul_bernoulli_eq w hp (hv_law _), hw_sum]

/-- For `0 < p`, the mean-exceedance bound `ℙ[∑ i, w i * v i ≥ p] ≥ p` is equivalent to the
unit-threshold bound `ℙ[∑ i, (w i / p) * v i ≥ 1] ≥ p`. -/
theorem weightedSum_ge_iff_rescaled_ge_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (w : Fin m → ℝ) {p : unitInterval} (hp : 0 < (p : ℝ)) (v : Fin m → Ω → ℝ) :
    (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} ↔
      (p : ℝ) ≤ P.real {ω | 1 ≤ ∑ i, (w i / (p : ℝ)) * v i ω} := by
  have hset : {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} =
      {ω | 1 ≤ ∑ i, (w i / (p : ℝ)) * v i ω} := by
    ext ω
    have hsum : ∑ i, (w i / (p : ℝ)) * v i ω = (∑ i, w i * v i ω) / (p : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [Set.mem_ofPred_eq, hsum, one_le_div hp]
  rw [hset]

/-- Complement reformulation of the rescaled lower bound: on a probability space,
`ℙ[∑ i, (w i / p) * v i ≥ 1] ≥ p` is equivalent to `ℙ[∑ i, (w i / p) * v i < 1] ≤ 1 - p`. -/
theorem rescaled_ge_one_iff_lt_one_le_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (w : Fin m → ℝ) {p : unitInterval}
    {v : Fin m → Ω → ℝ} (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    (p : ℝ) ≤ P.real {ω | 1 ≤ ∑ i, (w i / (p : ℝ)) * v i ω} ↔
      P.real {ω | ∑ i, (w i / (p : ℝ)) * v i ω < 1} ≤ 1 - (p : ℝ) := by
  have hmeas : NullMeasurableSet {ω | 1 ≤ ∑ i, (w i / (p : ℝ)) * v i ω} P := by
    have hae : AEMeasurable (fun ω ↦ ∑ i, (w i / (p : ℝ)) * v i ω) P :=
      Finset.univ.aemeasurable_fun_sum fun i _ ↦ (hv_law i).aemeasurable.const_mul _
    exact hae.nullMeasurable measurableSet_Ici
  have hcompl : ({ω | 1 ≤ ∑ i, (w i / (p : ℝ)) * v i ω} : Set Ω)ᶜ =
      {ω | ∑ i, (w i / (p : ℝ)) * v i ω < 1} := by
    ext ω
    simp [not_le]
  have hprob := probReal_compl_eq_one_sub₀ (μ := P) hmeas
  rw [hcompl] at hprob
  rw [hprob]
  constructor <;> intro h <;> linarith

/-- Direct Samuels-boundary equivalence for `0 < p`: `ℙ[∑ i, w i * v i ≥ p] ≥ p` is equivalent to
`ℙ[∑ i, (w i / p) * v i < 1] ≤ 1 - p`. -/
theorem weightedSum_ge_iff_rescaled_lt_one_le_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (w : Fin m → ℝ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {v : Fin m → Ω → ℝ}
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} ↔
      P.real {ω | ∑ i, (w i / (p : ℝ)) * v i ω < 1} ≤ 1 - (p : ℝ) :=
  (weightedSum_ge_iff_rescaled_ge_one P w hp v).trans
    (rescaled_ge_one_iff_lt_one_le_one_sub w hv_law)

end ProbabilityTheory

end
