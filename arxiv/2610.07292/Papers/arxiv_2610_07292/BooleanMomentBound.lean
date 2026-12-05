module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07292.BooleanFourier

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Boolean Hiding Witness, Biased Conditional Parseval, and Missingness Moment Bound

Biased Rademacher Fourier analysis, dual hiding function $J_{r, \lambda}$, conditional Parseval
formula for $\mathcal{W}_{2r+1, \lambda, q}$, and variational missingness moment bound
$\mathcal{W}_{2r+1, \lambda, q} \le \mathcal{B}_{2r+1, \lambda, q}$ (`arXiv:2610.07292v1`,
Section 4.2.1, Appendix B.4, and Appendix D.1):

- Biased Rademacher product law $\mathbb{P}_0$ (`biasedCubeMeasure`) and conditional expectation
  $J_S(T_S) = \mathbb{E}_0[J(T) \mid T_S]$ (`biasedCondExpect`) with exact tower projection
  (`integral_mul_biasedCondExpect_of_dependsOnlyOn`) and `boolSign`–`respSign` pushforward bridge
  (`map_cubeNeg_biasedCubeMeasure`).
- Boolean hiding witness $J_{r, \lambda}$ (`dualWitnessJ`) and **Lemma 10(a)**: oddness
  (`dualWitnessJ_neg`), unit expectation
  (`integral_dualWitnessJ_eq_one`), unit conditional expectation on sets of size $\le r$
  (`biasedCondExpect_dualWitnessJ_eq_one`), low-degree moment matching
  (`integral_mul_dualWitnessJ_of_dependsOnlyOn`), and uniform $L^\infty$ bound
  (`dualWitnessJ_sq_le`, `abs_dualWitnessJ_le`, `twoPointValidity_part_a`).
- Standardized biased orthonormal basis expansion, **Lemma 20** (,
  `missingMomentW_eq_sum_dualCoeffH`, `missingMomentW_eq_closed_form`), rate function $\beta(t)$
  (`betaRate`), upper bound $\mathcal{B}_{2r+1, \lambda, q}$ (`missingMomentBoundB`), and
  inequality  (`missingMomentW_le_missingMomentBoundB`).

## Main declarations

- `Papers.arxiv_2610_07292.biasedCubeMeasure`, `Papers.arxiv_2610_07292.biasedCondExpect`,
  `Papers.arxiv_2610_07292.integral_mul_biasedCondExpect_of_dependsOnlyOn`
- `Papers.arxiv_2610_07292.dualWitnessJ`, `Papers.arxiv_2610_07292.dualWitnessJ_neg`,
  `Papers.arxiv_2610_07292.integral_dualWitnessJ_eq_one`,
  `Papers.arxiv_2610_07292.biasedCondExpect_dualWitnessJ_eq_one`,
  `Papers.arxiv_2610_07292.dualWitnessJ_sq_le`, `Papers.arxiv_2610_07292.abs_dualWitnessJ_le`,
  `Papers.arxiv_2610_07292.twoPointValidity_part_a`
- `Papers.arxiv_2610_07292.biasedBasisPsi`,
  `Papers.arxiv_2610_07292.integral_biasedBasisPsi_mul`,
  `Papers.arxiv_2610_07292.dualWitnessJ_eq_sum_biasedBasisPsi`
- `Papers.arxiv_2610_07292.betaRate`, `Papers.arxiv_2610_07292.missingMomentW`,
  `Papers.arxiv_2610_07292.missingMomentBoundB`,
  `Papers.arxiv_2610_07292.missingMomentW_eq_sum_dualCoeffH`,
  `Papers.arxiv_2610_07292.missingMomentW_eq_closed_form`,
  `Papers.arxiv_2610_07292.missingMomentW_eq_closed_form_tanh`,
  `Papers.arxiv_2610_07292.missingMomentW_le_missingMomentBoundB`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`):
  - Section 4.2.1 (, , ,
    , (a)):
    `biasedCubeMeasure`, `biasedCondExpect`, `dualWitnessJ`, `dualWitnessJ_neg`,
    `integral_dualWitnessJ_eq_one`, `biasedCondExpect_dualWitnessJ_eq_one`,
    `dualWitnessJ_sq_le`, `abs_dualWitnessJ_le`, `twoPointValidity_part_a`.
  - Section 4.2.1 & Appendix B.4:
    `betaRate`, `missingMomentBoundB`, `missingMomentW`, `missingMomentW_le_missingMomentBoundB`.
  - Appendix D.1:
    `biasedBasisPsi`, `integral_biasedBasisPsi_mul`, `dualWitnessJ_eq_sum_biasedBasisPsi`,
    `integral_biasedCondExpect_dualWitnessJ_sub_one_sq`, `missingMomentW_eq_sum_dualCoeffH`,
    `missingMomentW_eq_closed_form`, `missingMomentW_eq_closed_form_tanh`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory Set
open BooleanFunction (walshChar fourierCoeff DependsOnlyOn)
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_sq)
open scoped BigOperators ENNReal NNReal

/-! ### Biased Rademacher law $\mathbb{P}_0$ and conditional expectation `biasedCondExpect` -/

/-- Product measure of $m$ independent biased Rademacher covariates on
`Fin m → Bool` under `boolSign` (`false ↦ +1`, `true ↦ -1`), assigning coordinate `j` sign
`s = boolSign (t j)` with probability $\frac{\exp(\lambda s)}{2 \cosh(\lambda)}$. -/
noncomputable def biasedCubeMeasure (m : ℕ) (lam : ℝ) : Measure (Fin m → Bool) :=
  Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false (unitInterval.sigmoid (-(2 * lam)))

lemma biasedCubeMeasure_def (m : ℕ) (lam : ℝ) :
    biasedCubeMeasure m lam =
      Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false (unitInterval.sigmoid (-(2 * lam))) :=
  rfl

instance instIsProbabilityMeasureBiasedCube (m : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (biasedCubeMeasure m lam) := by
  rw [biasedCubeMeasure_def]; infer_instance

private lemma sigmoid_eq_exp_div_two_mul_cosh (t : ℝ) :
    Real.sigmoid t = Real.exp (t / 2) / (2 * Real.cosh (t / 2)) := by
  rw [Real.sigmoid_def, one_div (1 + Real.exp (-t)) |>.symm, Real.cosh_eq]
  have hpos1 : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  have hpos2 : 0 < Real.exp (t / 2) + Real.exp (-(t / 2)) := by
    linarith [Real.exp_pos (t / 2), Real.exp_pos (-(t / 2))]
  have hmul : Real.exp (t / 2) * (1 + Real.exp (-t)) =
      Real.exp (t / 2) + Real.exp (-(t / 2)) := by
    rw [mul_add, mul_one, ← Real.exp_add, show t / 2 + -t = -(t / 2) by ring]
  rw [show 2 * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) =
      Real.exp (t / 2) + Real.exp (-(t / 2)) by ring]
  rw [div_eq_div_iff hpos1.ne' hpos2.ne', one_mul, hmul.symm, mul_comm]

private lemma biasedCoord_real_singleton (lam : ℝ) (b : Bool) :
    (bernoulliMeasure true false (unitInterval.sigmoid (-(2 * lam)))).real {b} =
      Real.exp (lam * boolSign b) / (2 * Real.cosh lam) := by
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]
    change 1 - Real.sigmoid (-(2 * lam)) = _
    rw [← Real.sigmoid_neg, neg_neg, boolSign_false, mul_one, sigmoid_eq_exp_div_two_mul_cosh]
    ring_nf
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp)]
    change Real.sigmoid (-(2 * lam)) = _
    rw [boolSign_true, mul_neg, mul_one, sigmoid_eq_exp_div_two_mul_cosh,
      show -(2 * lam) / 2 = -lam by ring, Real.cosh_neg]

/-- Exact singleton PMF of `biasedCubeMeasure`:
$\mathbb{P}_0(T = t) = \prod_{j=1}^m \frac{\exp(\lambda \sigma(t_j))}{2 \cosh(\lambda)}$. -/
lemma biasedCubeMeasure_real_singleton {m : ℕ} (lam : ℝ) (t : Fin m → Bool) :
    (biasedCubeMeasure m lam).real {t} =
      ∏ j : Fin m, Real.exp (lam * boolSign (t j)) / (2 * Real.cosh lam) := by
  rw [biasedCubeMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ biasedCoord_real_singleton lam (t j)

/-- Sum-of-signs PMF representation:
$\mathbb{P}_0(T = t) = \frac{\exp(\lambda \sum_j \sigma(t_j))}{(2 \cosh \lambda)^m}$. -/
lemma biasedCubeMeasure_real_singleton_eq_exp_sum {m : ℕ} (lam : ℝ) (t : Fin m → Bool) :
    (biasedCubeMeasure m lam).real {t} =
      Real.exp (lam * ∑ j : Fin m, boolSign (t j)) / (2 * Real.cosh lam) ^ m := by
  rw [biasedCubeMeasure_real_singleton, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.mul_sum]

/-- Polarity bridge between `boolSign` and `respSign`: pushing forward `biasedCubeMeasure m (-lam)`
(where `true` has probability $\frac{e^\lambda}{2 \cosh \lambda}$) along `cubeNeg` yields
`biasedCubeMeasure m lam`. -/
lemma map_cubeNeg_biasedCubeMeasure (m : ℕ) (lam : ℝ) :
    (biasedCubeMeasure m (-lam)).map cubeNeg = biasedCubeMeasure m lam := by
  refine Measure.ext_of_singleton fun t ↦ ?_
  have hmeas : Measurable (cubeNeg (m := m)) := Measurable.of_discrete
  rw [Measure.map_apply hmeas (measurableSet_singleton t)]
  have hpre : cubeNeg ⁻¹' ({t} : Set (Fin m → Bool)) = {cubeNeg t} := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, cubeNeg_cubeNeg], fun h ↦ by rw [h, cubeNeg_cubeNeg]⟩
  rw [hpre]
  have hreal : (biasedCubeMeasure m (-lam)).real {cubeNeg t} =
      (biasedCubeMeasure m lam).real {t} := by
    rw [biasedCubeMeasure_real_singleton, biasedCubeMeasure_real_singleton]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Real.cosh_neg]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

private lemma integral_pi_prod_bool {m : ℕ} (μ : Fin m → Measure Bool)
    [∀ j, IsProbabilityMeasure (μ j)] (g : Fin m → Bool → ℝ) :
    (∫ t, (∏ j : Fin m, g j (t j)) ∂(Measure.pi μ)) =
      ∏ j : Fin m, ((μ j).real {false} * g j false + (μ j).real {true} * g j true) := by
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ t : Fin m → Bool, (Measure.pi μ).real {t} = ∏ j : Fin m, (μ j).real {t j} := by
    intro t
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  simp_rw [smul_eq_mul, hsing, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b ↦ (μ j).real {b} * g j b)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

private lemma biasedCoord_expect_boolSign (lam : ℝ) :
    (bernoulliMeasure true false (unitInterval.sigmoid (-(2 * lam)))).real {false} *
        boolSign false +
      (bernoulliMeasure true false (unitInterval.sigmoid (-(2 * lam)))).real {true} *
        boolSign true = Real.tanh lam := by
  rw [biasedCoord_real_singleton, biasedCoord_real_singleton, boolSign_false, boolSign_true,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp lam + Real.exp (-lam) := by
    linarith [Real.exp_pos lam, Real.exp_pos (-lam)]
  field_simp [hpos.ne']
  ring

/-- Biased character expectation:
$\mathbb{E}_0[\chi_U(T)] = (\tanh \lambda)^{|U|}$. -/
theorem integral_walshChar_biasedCubeMeasure {m : ℕ} (lam : ℝ) (U : Finset (Fin m)) :
    (∫ t, walshChar U t ∂(biasedCubeMeasure m lam)) = (Real.tanh lam) ^ U.card := by
  let g : Fin m → Bool → ℝ := fun j b ↦ if j ∈ U then boolSign b else 1
  have hrew : ∀ t : Fin m → Bool, walshChar U t = ∏ j : Fin m, g j (t j) := by
    intro t
    rw [BooleanFunction.walshChar_def, ← Finset.univ_inter U,
      ← Finset.prod_ite_mem Finset.univ U (fun j ↦ boolSign (t j))]
  simp_rw [hrew, biasedCubeMeasure_def]
  rw [integral_pi_prod_bool _ g]
  have hcoord : ∀ j : Fin m,
      ((bernoulliMeasure true false (unitInterval.sigmoid (-(2 * lam)))).real {false} * g j false +
        (bernoulliMeasure true false (unitInterval.sigmoid (-(2 * lam)))).real {true} * g j true) =
        if j ∈ U then Real.tanh lam else 1 := by
    intro j
    dsimp only [g]
    by_cases hj : j ∈ U
    · simp only [hj, ↓reduceIte, biasedCoord_expect_boolSign]
    · simp only [hj, ↓reduceIte, mul_one]
      rw [biasedCoord_real_singleton, biasedCoord_real_singleton, boolSign_false, boolSign_true,
        Real.cosh_eq]
      have hpos : 0 < Real.exp lam + Real.exp (-lam) := by
        linarith [Real.exp_pos lam, Real.exp_pos (-lam)]
      field_simp [hpos.ne']
  simp_rw [hcoord]
  rw [Finset.prod_ite_mem Finset.univ U (fun _ ↦ Real.tanh lam), Finset.univ_inter,
    Finset.prod_const]

/-- Conditional expectation $\mathbb{E}_0[f(T) \mid T_S = t_S]$ under the biased Rademacher law
`biasedCubeMeasure m lam`. -/
noncomputable def biasedCondExpect {m : ℕ} (lam : ℝ) (S : Finset (Fin m))
    (f : (Fin m → Bool) → ℝ) (t : Fin m → Bool) : ℝ :=
  ∫ u, f (fun j ↦ if j ∈ S then t j else u j) ∂(biasedCubeMeasure m lam)

lemma biasedCondExpect_def {m : ℕ} (lam : ℝ) (S : Finset (Fin m))
    (f : (Fin m → Bool) → ℝ) (t : Fin m → Bool) :
    biasedCondExpect lam S f t =
      ∫ u, f (fun j ↦ if j ∈ S then t j else u j) ∂(biasedCubeMeasure m lam) := rfl

@[simp] lemma biasedCondExpect_empty {m : ℕ} (lam : ℝ) (f : (Fin m → Bool) → ℝ)
    (t : Fin m → Bool) :
    biasedCondExpect lam ∅ f t = ∫ u, f u ∂(biasedCubeMeasure m lam) := by
  simp [biasedCondExpect_def]

@[simp] lemma biasedCondExpect_univ {m : ℕ} (lam : ℝ) (f : (Fin m → Bool) → ℝ)
    (t : Fin m → Bool) :
    biasedCondExpect lam Finset.univ f t = f t := by
  simp [biasedCondExpect_def]

lemma biasedCondExpect_congr_on {m : ℕ} (lam : ℝ) (S : Finset (Fin m))
    (f : (Fin m → Bool) → ℝ) {t₁ t₂ : Fin m → Bool} (h : ∀ j ∈ S, t₁ j = t₂ j) :
    biasedCondExpect lam S f t₁ = biasedCondExpect lam S f t₂ := by
  rw [biasedCondExpect_def, biasedCondExpect_def]
  congr 1; ext u; congr 1; ext j
  by_cases hj : j ∈ S
  · simp [hj, h j hj]
  · simp [hj]

lemma dependsOnlyOn_biasedCondExpect {m : ℕ} (lam : ℝ) (S : Finset (Fin m))
    (f : (Fin m → Bool) → ℝ) :
    DependsOnlyOn S (biasedCondExpect lam S f) :=
  fun _ _ h ↦ biasedCondExpect_congr_on lam S f h

/-- Tower / orthogonal-projection property of `biasedCondExpect`: for any function `g` depending
only on `S`, $\mathbb{E}_0[g(T)\,\mathbb{E}_0[f(T) \mid T_S]] = \mathbb{E}_0[g(T)\,f(T)]$. -/
theorem integral_mul_biasedCondExpect_of_dependsOnlyOn {m : ℕ} (lam : ℝ) (S : Finset (Fin m))
    {g : (Fin m → Bool) → ℝ} (hg : DependsOnlyOn S g) (f : (Fin m → Bool) → ℝ) :
    (∫ t, g t * biasedCondExpect lam S f t ∂(biasedCubeMeasure m lam)) =
      ∫ t, g t * f t ∂(biasedCubeMeasure m lam) := by
  let μ := biasedCubeMeasure m lam
  simp_rw [biasedCondExpect_def, integral_fintype Integrable.of_finite, smul_eq_mul,
    Finset.mul_sum]
  let swapOutside : (Fin m → Bool) × (Fin m → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
    { toFun := fun p ↦ (fun j ↦ if j ∈ S then p.1 j else p.2 j,
        fun j ↦ if j ∈ S then p.2 j else p.1 j)
      invFun := fun p ↦ (fun j ↦ if j ∈ S then p.1 j else p.2 j,
        fun j ↦ if j ∈ S then p.2 j else p.1 j)
      left_inv := fun p ↦ by ext j <;> by_cases hj : j ∈ S <;> simp [hj]
      right_inv := fun p ↦ by ext j <;> by_cases hj : j ∈ S <;> simp [hj] }
  have hprod_sum :
      (∑ x : Fin m → Bool, ∑ i : Fin m → Bool,
        μ.real {x} * (g x * (μ.real {i} * f (fun j ↦ if j ∈ S then x j else i j)))) =
      ∑ p : (Fin m → Bool) × (Fin m → Bool),
        μ.real {p.1} * (g p.1 * (μ.real {p.2} * f (fun j ↦ if j ∈ S then p.1 j else p.2 j))) :=
    (Fintype.sum_prod_type (fun p : (Fin m → Bool) × (Fin m → Bool) ↦
      μ.real {p.1} * (g p.1 * (μ.real {p.2} * f (fun j ↦ if j ∈ S then p.1 j else p.2 j))))).symm
  rw [hprod_sum]
  refine (Equiv.sum_comp swapOutside (fun p : (Fin m → Bool) × (Fin m → Bool) ↦
    μ.real {p.1} *
      (g p.1 * (μ.real {p.2} * f (fun j ↦ if j ∈ S then p.1 j else p.2 j))))).symm.trans ?_
  have hterm : ∀ p : (Fin m → Bool) × (Fin m → Bool),
      μ.real {(swapOutside p).1} * (g (swapOutside p).1 *
        (μ.real {(swapOutside p).2} *
          f (fun j ↦ if j ∈ S then (swapOutside p).1 j else (swapOutside p).2 j))) =
      μ.real {p.2} * (μ.real {p.1} * (g p.1 * f p.1)) := by
    intro p
    have hg_eq : g (swapOutside p).1 = g p.1 := hg fun j hj ↦ by simp [swapOutside, hj]
    have hf_eq : (fun j ↦ if j ∈ S then (swapOutside p).1 j else (swapOutside p).2 j) = p.1 := by
      ext j; by_cases hj : j ∈ S <;> simp [swapOutside, hj]
    have hmu_eq : μ.real {(swapOutside p).1} * μ.real {(swapOutside p).2} =
        μ.real {p.1} * μ.real {p.2} := by
      simp only [μ, biasedCubeMeasure_real_singleton, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ S <;> simp [swapOutside, hj, mul_comm]
    rw [hg_eq, hf_eq]
    linear_combination g p.1 * f p.1 * hmu_eq
  simp_rw [hterm]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hprob : (∑ u : Fin m → Bool, μ.real {u}) = 1 := by
    have h1 : (∫ _ : Fin m → Bool, (1 : ℝ) ∂μ) = 1 := by simp [μ]
    rw [integral_fintype Integrable.of_finite] at h1
    simp only [smul_eq_mul, mul_one] at h1
    exact h1
  rw [hprob, one_mul]

private lemma walshChar_splice {m : ℕ} (U S : Finset (Fin m)) (t u : Fin m → Bool) :
    walshChar U (fun j ↦ if j ∈ S then t j else u j) =
      walshChar (U ∩ S) t * walshChar (U \ S) u := by
  rw [BooleanFunction.walshChar_def, BooleanFunction.walshChar_def, BooleanFunction.walshChar_def]
  have hpart : (U ∩ S) ∪ (U \ S) = U := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (U ∩ S) (U \ S) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
  conv_lhs => rw [← hpart]
  rw [Finset.prod_union hdisj]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_inter.mp hj).2]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]

/-- Biased conditional expectation of a Walsh–Fourier character:
$\mathbb{E}_0[\chi_U(T) \mid T_S = t_S] = \chi_{U \cap S}(t)\,(\tanh \lambda)^{|U \setminus S|}$. -/
lemma biasedCondExpect_walshChar {m : ℕ} (lam : ℝ) (S U : Finset (Fin m)) (t : Fin m → Bool) :
    biasedCondExpect lam S (walshChar U) t =
      walshChar (U ∩ S) t * (Real.tanh lam) ^ (U \ S).card := by
  rw [biasedCondExpect_def]
  simp_rw [walshChar_splice U S t]
  rw [integral_const_mul, integral_walshChar_biasedCubeMeasure]

/-! ### Boolean hiding witness `dualWitnessJ` -/

/-- Boolean hiding function $J_{r, \lambda}(t) := \sum_{U \subseteq [2r+1],\, |U|\text{ odd}}
g_U (\tanh \lambda)^{-|U|} \chi_U(t)$. -/
noncomputable def dualWitnessJ (r : ℕ) (lam : ℝ) (t : Fin (2 * r + 1) → Bool) : ℝ :=
  ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ Odd U.card),
    fourierCoeff (majorityCube r) U * (Real.tanh lam)⁻¹ ^ U.card * walshChar U t

lemma dualWitnessJ_def (r : ℕ) (lam : ℝ) (t : Fin (2 * r + 1) → Bool) :
    dualWitnessJ r lam t =
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ Odd U.card),
        fourierCoeff (majorityCube r) U * (Real.tanh lam)⁻¹ ^ U.card * walshChar U t := rfl

/-- Unfiltered Walsh–Fourier expansion of `dualWitnessJ` over all subsets $U \subseteq [2r+1]$. -/
lemma dualWitnessJ_eq_sum_univ (r : ℕ) (lam : ℝ) (t : Fin (2 * r + 1) → Bool) :
    dualWitnessJ r lam t =
      ∑ U : Finset (Fin (2 * r + 1)),
        fourierCoeff (majorityCube r) U * (Real.tanh lam)⁻¹ ^ U.card * walshChar U t := by
  rw [dualWitnessJ_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun U _ hnot ↦ ?_
  have heven : Even U.card := Nat.not_odd_iff_even.mp fun ho ↦
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ U, ho⟩)
  rw [fourierCoeff_majorityCube_of_even r heven, zero_mul, zero_mul]

/-- Uniform Walsh–Fourier coefficients of `dualWitnessJ`. -/
@[simp] lemma fourierCoeff_dualWitnessJ (r : ℕ) (lam : ℝ) (U : Finset (Fin (2 * r + 1))) :
    fourierCoeff (dualWitnessJ r lam) U =
      fourierCoeff (majorityCube r) U * (Real.tanh lam)⁻¹ ^ U.card := by
  rw [show dualWitnessJ r lam = fun t ↦ ∑ V : Finset (Fin (2 * r + 1)),
      (fourierCoeff (majorityCube r) V * (Real.tanh lam)⁻¹ ^ V.card) * walshChar V t
    from funext (dualWitnessJ_eq_sum_univ r lam), BooleanFunction.fourierCoeff_sum]
  simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
  rw [Finset.sum_eq_single U (fun V _ hVU ↦ by simp [hVU])
    (fun hnot ↦ absurd (Finset.mem_univ U) hnot)]
  simp

/-- Oddness of `dualWitnessJ` under bitwise negation: $J_{r, \lambda}(-t) = -J_{r, \lambda}(t)$. -/
@[simp] theorem dualWitnessJ_neg (r : ℕ) (lam : ℝ) (t : Fin (2 * r + 1) → Bool) :
    dualWitnessJ r lam (fun j ↦ !(t j)) = -dualWitnessJ r lam t := by
  rw [dualWitnessJ_def, dualWitnessJ_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [show (fun j ↦ !(t j)) = cubeNeg t from rfl, walshChar_cubeNeg,
    (Finset.mem_filter.mp hU).2.neg_one_pow]
  ring

@[simp] lemma dualWitnessJ_cubeNeg (r : ℕ) (lam : ℝ) (t : Fin (2 * r + 1) → Bool) :
    dualWitnessJ r lam (cubeNeg t) = -dualWitnessJ r lam t :=
  dualWitnessJ_neg r lam t

private lemma tanh_ne_zero_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) : Real.tanh lam ≠ 0 := by
  intro h0
  exact hlam (Real.tanh_injective (h0.trans Real.tanh_zero.symm))

private lemma sinh_ne_zero_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) : Real.sinh lam ≠ 0 := by
  intro h0
  rw [Real.sinh_eq] at h0
  have heq : Real.exp lam = Real.exp (-lam) := by linarith
  exact hlam (by linarith [Real.exp_injective heq])

/-- Low-degree conditional cancellation of `dualWitnessJ`: for every $S \subseteq [2r+1]$ with
$|S| \le r$, $\mathbb{E}_0[J_{r, \lambda}(T) \mid T_S = t_S] = 1$. -/
theorem biasedCondExpect_dualWitnessJ_eq_one (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    {S : Finset (Fin (2 * r + 1))} (hSr : S.card ≤ r) (t : Fin (2 * r + 1) → Bool) :
    biasedCondExpect lam S (dualWitnessJ r lam) t = 1 := by
  have hrho : Real.tanh lam ≠ 0 := tanh_ne_zero_of_ne_zero hlam
  rw [biasedCondExpect_def]
  simp_rw [dualWitnessJ_def]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ U ∈ Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ Odd U.card),
      (∫ u, fourierCoeff (majorityCube r) U * (Real.tanh lam)⁻¹ ^ U.card *
          walshChar U (fun j ↦ if j ∈ S then t j else u j)
        ∂(biasedCubeMeasure (2 * r + 1) lam)) =
      (Real.tanh lam)⁻¹ ^ (U ∩ S).card * walshChar (U ∩ S) t *
        fourierCoeff (majorityCube r) U := by
    intro U _
    rw [integral_const_mul, ← biasedCondExpect_def, biasedCondExpect_walshChar]
    have hcard : U.card = (U ∩ S).card + (U \ S).card :=
      (Finset.card_inter_add_card_sdiff U S).symm
    have hpow : (Real.tanh lam)⁻¹ ^ U.card * (Real.tanh lam) ^ (U \ S).card =
        (Real.tanh lam)⁻¹ ^ (U ∩ S).card := by
      rw [hcard, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hrho, one_pow, mul_one]
    linear_combination fourierCoeff (majorityCube r) U * walshChar (U ∩ S) t * hpow
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to
    (g := fun U : Finset (Fin (2 * r + 1)) ↦ U ∩ S)
    (fun U _ ↦ Finset.mem_powerset.mpr (Finset.inter_subset_right (s₁ := U) (s₂ := S)))]
  have hfib : ∀ C ∈ S.powerset,
      (∑ U ∈ (Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ Odd U.card)).filter
          (fun U ↦ U ∩ S = C),
        (Real.tanh lam)⁻¹ ^ (U ∩ S).card * walshChar (U ∩ S) t *
          fourierCoeff (majorityCube r) U) =
      if C = ∅ then 1 else 0 := by
    intro C hC
    have hfilt : (Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ Odd U.card)).filter
        (fun U ↦ U ∩ S = C) =
        Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ Odd U.card ∧ U ∩ S = C) := by
      ext U; simp
    rw [Finset.sum_congr hfilt fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2.2],
      ← Finset.mul_sum, sum_odd_fourierCoeff_majorityCube_inter_eq r hSr
        (Finset.mem_powerset.mp hC)]
    split_ifs with hCe
    · subst hCe; simp
    · simp
  rw [Finset.sum_congr rfl hfib, Finset.sum_ite_eq' S.powerset ∅ (fun _ ↦ (1 : ℝ))]
  simp

/-- Unit expectation of `dualWitnessJ` under the biased Rademacher law:
$\mathbb{E}_0[J_{r, \lambda}(T)] = 1$. -/
theorem integral_dualWitnessJ_eq_one (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    (∫ t, dualWitnessJ r lam t ∂(biasedCubeMeasure (2 * r + 1) lam)) = 1 := by
  simpa using biasedCondExpect_dualWitnessJ_eq_one r hlam (S := ∅) (by simp) (fun _ ↦ false)

/-- Low-degree moment-matching identity for `dualWitnessJ`: for any $S \subseteq [2r+1]$ with
$|S| \le r$ and any `g` depending only on `S`,
$\mathbb{E}_0[g(T)\,J_{r, \lambda}(T)] = \mathbb{E}_0[g(T)]$. -/
theorem integral_mul_dualWitnessJ_of_dependsOnlyOn (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    {S : Finset (Fin (2 * r + 1))} (hSr : S.card ≤ r)
    {g : (Fin (2 * r + 1) → Bool) → ℝ} (hg : DependsOnlyOn S g) :
    (∫ t, g t * dualWitnessJ r lam t ∂(biasedCubeMeasure (2 * r + 1) lam)) =
      ∫ t, g t ∂(biasedCubeMeasure (2 * r + 1) lam) := by
  rw [← integral_mul_biasedCondExpect_of_dependsOnlyOn lam S hg]
  simp_rw [biasedCondExpect_dualWitnessJ_eq_one r hlam hSr, mul_one]

private lemma one_add_inv_tanh_sq {lam : ℝ} (hlam : lam ≠ 0) :
    1 + (Real.tanh lam)⁻¹ ^ 2 = 2 + 1 / Real.sinh lam ^ 2 := by
  have hsinh : Real.sinh lam ≠ 0 := sinh_ne_zero_of_ne_zero hlam
  have hcosh : Real.cosh lam ≠ 0 := (Real.cosh_pos lam).ne'
  have hid := Real.cosh_sq_sub_sinh_sq lam
  rw [Real.tanh_eq_sinh_div_cosh, inv_div]
  field_simp [hsinh, hcosh]
  linarith

/-- Pointwise squared $L^\infty$ bound on `dualWitnessJ`:
$J_{r, \lambda}(t)^2 \le (2 + \sinh^{-2}(\lambda))^{2r+1}$. -/
theorem dualWitnessJ_sq_le (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (t : Fin (2 * r + 1) → Bool) :
    (dualWitnessJ r lam t) ^ 2 ≤ (2 + 1 / Real.sinh lam ^ 2) ^ (2 * r + 1) := by
  have habs_le : |dualWitnessJ r lam t| ≤
      ∑ U : Finset (Fin (2 * r + 1)),
        |fourierCoeff (majorityCube r) U| * |(Real.tanh lam)⁻¹| ^ U.card := by
    rw [dualWitnessJ_eq_sum_univ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun U _ ↦ ?_))
    rw [abs_mul, abs_mul, BooleanFunction.abs_walshChar, mul_one, abs_pow]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun U : Finset (Fin (2 * r + 1)) ↦ |fourierCoeff (majorityCube r) U|)
    (fun U : Finset (Fin (2 * r + 1)) ↦ |(Real.tanh lam)⁻¹| ^ U.card)
  simp only [sq_abs] at hcs
  have hpow_sq : ∀ U : Finset (Fin (2 * r + 1)),
      (|(Real.tanh lam)⁻¹| ^ U.card) ^ 2 = ((Real.tanh lam)⁻¹ ^ 2) ^ U.card := fun U ↦ by
    rw [← pow_mul, mul_comm, pow_mul, sq_abs]
  simp_rw [hpow_sq] at hcs
  have hsum_rho : (∑ U : Finset (Fin (2 * r + 1)), ((Real.tanh lam)⁻¹ ^ 2) ^ U.card) =
      (2 + 1 / Real.sinh lam ^ 2) ^ (2 * r + 1) := by
    have hprod : (∏ _ : Fin (2 * r + 1), (1 + (Real.tanh lam)⁻¹ ^ 2)) =
        ∑ U ∈ (Finset.univ : Finset (Fin (2 * r + 1))).powerset,
          ∏ _ ∈ U, (Real.tanh lam)⁻¹ ^ 2 := Finset.prod_one_add _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at hprod
    rw [← hprod, one_add_inv_tanh_sq hlam]
  rw [sum_fourierCoeff_majorityCube_sq, Real.sqrt_one, one_mul, hsum_rho] at hcs
  have hle := habs_le.trans hcs
  have hnn : 0 ≤ (2 + 1 / Real.sinh lam ^ 2) ^ (2 * r + 1) := by positivity
  calc (dualWitnessJ r lam t) ^ 2
      = |dualWitnessJ r lam t| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt ((2 + 1 / Real.sinh lam ^ 2) ^ (2 * r + 1))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = (2 + 1 / Real.sinh lam ^ 2) ^ (2 * r + 1) := Real.sq_sqrt hnn

/-- Uniform $L^\infty$ bound on `dualWitnessJ`:
$|J_{r, \lambda}(t)| \le (2 + \sinh^{-2}(\lambda))^{(2r+1)/2}$. -/
theorem abs_dualWitnessJ_le (r : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (t : Fin (2 * r + 1) → Bool) :
    |dualWitnessJ r lam t| ≤
      (2 + 1 / Real.sinh lam ^ 2) ^ (((2 * r + 1 : ℕ) : ℝ) / 2) := by
  have hbase : 0 ≤ 2 + 1 / Real.sinh lam ^ 2 := by positivity
  have hsq := dualWitnessJ_sq_le r hlam.ne' t
  have hsqrt : |dualWitnessJ r lam t| ≤
      Real.sqrt ((2 + 1 / Real.sinh lam ^ 2) ^ (2 * r + 1)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  refine hsqrt.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
  ring_nf

/-- Combined validity properties of the Boolean hiding function $J_{r, \lambda}$: oddness, unit
null expectation, low-degree conditional cancellation, and uniform $L^\infty$ control. -/
theorem twoPointValidity_part_a (r : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ t : Fin (2 * r + 1) → Bool,
      dualWitnessJ r lam (fun j ↦ !(t j)) = -dualWitnessJ r lam t) ∧
    (∫ t, dualWitnessJ r lam t ∂(biasedCubeMeasure (2 * r + 1) lam)) = 1 ∧
    (∀ S : Finset (Fin (2 * r + 1)), S.card ≤ r → ∀ t : Fin (2 * r + 1) → Bool,
      biasedCondExpect lam S (dualWitnessJ r lam) t = 1) ∧
    (∀ t : Fin (2 * r + 1) → Bool,
      |dualWitnessJ r lam t| ≤
        (2 + 1 / Real.sinh lam ^ 2) ^ (((2 * r + 1 : ℕ) : ℝ) / 2)) :=
  ⟨dualWitnessJ_neg r lam, integral_dualWitnessJ_eq_one r hlam.ne',
    fun _ hSr t ↦ biasedCondExpect_dualWitnessJ_eq_one r hlam.ne' hSr t,
    abs_dualWitnessJ_le r hlam⟩

/-! ### Conditional Parseval identity and missingness moment bound -/

/-- Standardized biased orthonormal basis function
$\psi_U(t) := \prod_{j \in U} \frac{\sigma(t_j) - \tanh \lambda}{\mathrm{sech} \lambda}
= \prod_{j \in U} (\sigma(t_j) - \tanh \lambda) \cosh \lambda$. -/
noncomputable def biasedBasisPsi {m : ℕ} (lam : ℝ) (U : Finset (Fin m))
    (t : Fin m → Bool) : ℝ :=
  ∏ j ∈ U, ((boolSign (t j) - Real.tanh lam) * Real.cosh lam)

private lemma biasedCoord_psi_moments (lam : ℝ) :
    let ν := bernoulliMeasure true false (unitInterval.sigmoid (-(2 * lam)))
    let β := fun b : Bool ↦ (boolSign b - Real.tanh lam) * Real.cosh lam
    ν.real {false} * β false + ν.real {true} * β true = 0 ∧
      ν.real {false} * (β false) ^ 2 + ν.real {true} * (β true) ^ 2 = 1 := by
  intro ν β
  have hprob : ν.real {false} + ν.real {true} = 1 := by
    have h1 : (∫ _ : Bool, (1 : ℝ) ∂ν) = 1 := by simp [ν]
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool] at h1
    simpa [add_comm] using h1
  have hmean : ν.real {false} * boolSign false + ν.real {true} * boolSign true = Real.tanh lam :=
    biasedCoord_expect_boolSign lam
  refine ⟨?_, ?_⟩
  · dsimp only [β]
    linear_combination Real.cosh lam * hmean - Real.tanh lam * Real.cosh lam * hprob
  · have hexp_sq : ∀ b : Bool, (β b) ^ 2 =
        (1 - 2 * Real.tanh lam * boolSign b + Real.tanh lam ^ 2) * Real.cosh lam ^ 2 := fun b ↦ by
      dsimp only [β]
      have hbs : boolSign b ^ 2 = 1 := boolSign_sq b
      linear_combination Real.cosh lam ^ 2 * hbs
    rw [hexp_sq false, hexp_sq true]
    have hcomb : ν.real {false} *
          ((1 - 2 * Real.tanh lam * boolSign false + Real.tanh lam ^ 2) * Real.cosh lam ^ 2) +
        ν.real {true} *
          ((1 - 2 * Real.tanh lam * boolSign true + Real.tanh lam ^ 2) * Real.cosh lam ^ 2) =
        (1 - Real.tanh lam ^ 2) * Real.cosh lam ^ 2 := by
      linear_combination (1 + Real.tanh lam ^ 2) * Real.cosh lam ^ 2 * hprob -
        2 * Real.tanh lam * Real.cosh lam ^ 2 * hmean
    rw [hcomb, Real.one_sub_tanh_sq lam, one_div_mul_cancel (pow_ne_zero 2 (Real.cosh_pos lam).ne')]

/-- Orthonormality of $\{\psi_U : U \subseteq [m]\}$ under `biasedCubeMeasure m lam`. -/
theorem integral_biasedBasisPsi_mul {m : ℕ} (lam : ℝ) (A B : Finset (Fin m)) :
    (∫ t, biasedBasisPsi lam A t * biasedBasisPsi lam B t ∂(biasedCubeMeasure m lam)) =
      if A = B then 1 else 0 := by
  let β := fun b : Bool ↦ (boolSign b - Real.tanh lam) * Real.cosh lam
  let g : Fin m → Bool → ℝ := fun j b ↦ (if j ∈ A then β b else 1) * (if j ∈ B then β b else 1)
  have hprod : ∀ t : Fin m → Bool,
      biasedBasisPsi lam A t * biasedBasisPsi lam B t = ∏ j : Fin m, g j (t j) := by
    intro t
    dsimp only [biasedBasisPsi, g, β]
    rw [← Finset.univ_inter A, ← Finset.prod_ite_mem Finset.univ A
        (fun j ↦ (boolSign (t j) - Real.tanh lam) * Real.cosh lam),
      ← Finset.univ_inter B, ← Finset.prod_ite_mem Finset.univ B
        (fun j ↦ (boolSign (t j) - Real.tanh lam) * Real.cosh lam),
      ← Finset.prod_mul_distrib]
    simp only [Finset.univ_inter]
  simp_rw [hprod, biasedCubeMeasure_def]
  rw [integral_pi_prod_bool _ g]
  dsimp only [g]
  obtain ⟨hm1, hm2⟩ := biasedCoord_psi_moments lam
  let ν := bernoulliMeasure true false (unitInterval.sigmoid (-(2 * lam)))
  have hprob : ν.real {false} + ν.real {true} = 1 := by
    have h1 : (∫ _ : Bool, (1 : ℝ) ∂ν) = 1 := by simp [ν]
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool] at h1
    simpa [add_comm] using h1
  split_ifs with hAB
  · subst hAB
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hj : j ∈ A
    · simpa only [hj, ↓reduceIte, ← sq] using hm2
    · simpa only [hj, ↓reduceIte, mul_one] using hprob
  · have hex : ∃ j : Fin m, (j ∈ A ∧ j ∉ B) ∨ (j ∉ A ∧ j ∈ B) := by
      by_contra hall
      refine hAB (Finset.ext fun j ↦ ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩)
      · by_contra hB; exact hall ⟨j, Or.inl ⟨hA, hB⟩⟩
      · by_contra hA; exact hall ⟨j, Or.inr ⟨hA, hB⟩⟩
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rcases hj₀ with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · simpa only [hA, hB, ↓reduceIte, mul_one] using hm1
    · simpa only [hA, hB, ↓reduceIte, one_mul] using hm1

private lemma biasedCondExpect_biasedBasisPsi {m : ℕ} (lam : ℝ) (S U : Finset (Fin m))
    (t : Fin m → Bool) :
    biasedCondExpect lam S (biasedBasisPsi lam U) t =
      if U ⊆ S then biasedBasisPsi lam U t else 0 := by
  have hsplice : ∀ u : Fin m → Bool,
      biasedBasisPsi lam U (fun j ↦ if j ∈ S then t j else u j) =
        biasedBasisPsi lam (U ∩ S) t * biasedBasisPsi lam (U \ S) u := by
    intro u
    simp only [biasedBasisPsi]
    have hpart : (U ∩ S) ∪ (U \ S) = U := by
      ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (U ∩ S) (U \ S) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
    conv_lhs => rw [← hpart]
    rw [Finset.prod_union hdisj]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_inter.mp hj).2]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
  rw [biasedCondExpect_def]
  simp_rw [hsplice]
  rw [integral_const_mul]
  have hint : (∫ u, biasedBasisPsi lam (U \ S) u ∂(biasedCubeMeasure m lam)) =
      if U \ S = ∅ then 1 else 0 := by
    simpa [biasedBasisPsi] using integral_biasedBasisPsi_mul lam (U \ S) ∅
  rw [hint]
  simp only [Finset.sdiff_eq_empty_iff_subset]
  split_ifs with hUS
  · rw [mul_one, Finset.inter_eq_left.mpr hUS]
  · rw [mul_zero]

/-- Expansion of $J_{r, \lambda}$ in the biased orthonormal basis $\psi_U$ with coefficients
$a_U = \sinh^{-|U|}(\lambda)\,h_U$. -/
theorem dualWitnessJ_eq_sum_biasedBasisPsi (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (t : Fin (2 * r + 1) → Bool) :
    dualWitnessJ r lam t =
      ∑ U : Finset (Fin (2 * r + 1)),
        (Real.sinh lam)⁻¹ ^ U.card * dualCoeffH r U * biasedBasisPsi lam U t := by
  have hsinh : Real.sinh lam ≠ 0 := sinh_ne_zero_of_ne_zero hlam
  have hcosh : Real.cosh lam ≠ 0 := (Real.cosh_pos lam).ne'
  have hcoord : ∀ j : Fin (2 * r + 1),
      (Real.tanh lam)⁻¹ * boolSign (t j) =
        1 + (Real.sinh lam)⁻¹ * ((boolSign (t j) - Real.tanh lam) * Real.cosh lam) := by
    intro j
    rw [Real.tanh_eq_sinh_div_cosh, inv_div]
    field_simp [hsinh, hcosh]
    ring
  have hchar : ∀ W : Finset (Fin (2 * r + 1)),
      (Real.tanh lam)⁻¹ ^ W.card * walshChar W t =
        ∑ U ∈ W.powerset, (Real.sinh lam)⁻¹ ^ U.card * biasedBasisPsi lam U t := by
    intro W
    rw [BooleanFunction.walshChar_def, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp_rw [hcoord]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← biasedBasisPsi]
  rw [dualWitnessJ_eq_sum_univ]
  simp_rw [mul_assoc, hchar, Finset.mul_sum]
  have hinner : ∀ W : Finset (Fin (2 * r + 1)),
      (∑ U ∈ W.powerset,
        fourierCoeff (majorityCube r) W * ((Real.sinh lam)⁻¹ ^ U.card * biasedBasisPsi lam U t)) =
      ∑ U : Finset (Fin (2 * r + 1)),
        if U ⊆ W then
          fourierCoeff (majorityCube r) W * ((Real.sinh lam)⁻¹ ^ U.card * biasedBasisPsi lam U t)
        else 0 := by
    intro W
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext U; simp [Finset.mem_powerset]) fun _ _ ↦ rfl
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul, ← dualCoeffH_def]
  ring

private lemma biasedCondExpect_dualWitnessJ_sub_one (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (S : Finset (Fin (2 * r + 1))) (t : Fin (2 * r + 1) → Bool) :
    biasedCondExpect lam S (dualWitnessJ r lam) t - 1 =
      ∑ U ∈ S.powerset.erase ∅,
        ((Real.sinh lam)⁻¹ ^ U.card * dualCoeffH r U) * biasedBasisPsi lam U t := by
  have hexp : biasedCondExpect lam S (dualWitnessJ r lam) t =
      ∑ U ∈ S.powerset,
        ((Real.sinh lam)⁻¹ ^ U.card * dualCoeffH r U) * biasedBasisPsi lam U t := by
    rw [biasedCondExpect_def]
    simp_rw [dualWitnessJ_eq_sum_biasedBasisPsi r hlam]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp_rw [integral_const_mul, ← biasedCondExpect_def, biasedCondExpect_biasedBasisPsi,
      mul_ite, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext U; simp [Finset.mem_powerset]) fun _ _ ↦ rfl
  rw [hexp, ← Finset.add_sum_erase S.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset S))]
  simp [biasedBasisPsi]

/-- Conditional Parseval identity for a deterministic observed subset $S \subseteq [2r+1]$:
$\mathbb{E}_0[\{J_S(T_S) - 1\}^2] = \sum_{\emptyset \neq U \subseteq S} \sinh^{-2|U|}(\lambda)\,
h_U^2$. -/
theorem integral_biasedCondExpect_dualWitnessJ_sub_one_sq (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (S : Finset (Fin (2 * r + 1))) :
    (∫ t, (biasedCondExpect lam S (dualWitnessJ r lam) t - 1) ^ 2
        ∂(biasedCubeMeasure (2 * r + 1) lam)) =
      ∑ U ∈ S.powerset.erase ∅, (1 / Real.sinh lam ^ 2) ^ U.card * (dualCoeffH r U) ^ 2 := by
  let c : Finset (Fin (2 * r + 1)) → ℝ := fun U ↦ (Real.sinh lam)⁻¹ ^ U.card * dualCoeffH r U
  have hsq : ∀ t : Fin (2 * r + 1) → Bool,
      (biasedCondExpect lam S (dualWitnessJ r lam) t - 1) ^ 2 =
        ∑ U ∈ S.powerset.erase ∅, ∑ V ∈ S.powerset.erase ∅,
          (c U * c V) * (biasedBasisPsi lam U t * biasedBasisPsi lam V t) := by
    intro t
    rw [biasedCondExpect_dualWitnessJ_sub_one r hlam S t, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ ↦ by dsimp [c]; ring
  simp_rw [hsq]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_const_mul, integral_biasedBasisPsi_mul]
  rw [Finset.sum_eq_single U (fun V _ hVU ↦ by simp [hVU.symm]) (fun hnot ↦ absurd hU hnot)]
  simp only [↓reduceIte, mul_one, c]
  calc ((Real.sinh lam)⁻¹ ^ U.card * dualCoeffH r U) *
        ((Real.sinh lam)⁻¹ ^ U.card * dualCoeffH r U)
      = ((Real.sinh lam)⁻¹ * (Real.sinh lam)⁻¹) ^ U.card * (dualCoeffH r U) ^ 2 := by
        rw [mul_pow]; ring
    _ = (1 / Real.sinh lam ^ 2) ^ U.card * (dualCoeffH r U) ^ 2 := by
        congr 2; ring

/-- Auxiliary rate function $\beta(t) := \frac{t + \sqrt{t^2 + 4t}}{2}$. -/
noncomputable def betaRate (t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 + 4 * t)) / 2

lemma betaRate_def (t : ℝ) : betaRate t = (t + Real.sqrt (t ^ 2 + 4 * t)) / 2 := rfl

@[simp, grind =] lemma betaRate_zero : betaRate 0 = 0 := by simp [betaRate_def]

lemma betaRate_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ betaRate t := by
  rw [betaRate_def]; positivity

lemma betaRate_pos {t : ℝ} (ht : 0 < t) : 0 < betaRate t := by
  rw [betaRate_def]; positivity

/-- Missingness moment bound $\mathcal{B}_{2r+1, \lambda, q} := \bigl[\beta\bigl(\frac{q}{\sinh^2
\lambda}\bigr)\bigr]^{2r+1}$. -/
noncomputable def missingMomentBoundB (r : ℕ) (lam q : ℝ) : ℝ :=
  (betaRate (q / Real.sinh lam ^ 2)) ^ (2 * r + 1)

lemma missingMomentBoundB_def (r : ℕ) (lam q : ℝ) :
    missingMomentBoundB r lam q = (betaRate (q / Real.sinh lam ^ 2)) ^ (2 * r + 1) := rfl

lemma missingMomentBoundB_pos (r : ℕ) {lam q : ℝ} (hlam : 0 < lam) (hq : 0 < q) :
    0 < missingMomentBoundB r lam q := by
  rw [missingMomentBoundB_def]
  have hsinh : 0 < Real.sinh lam := Real.sinh_pos_iff.mpr hlam
  exact pow_pos (betaRate_pos (by positivity)) _

/-- Expected squared conditional-expectation deviation $\mathcal{W}_{2r+1, \lambda, q} :=
\mathbb{E}_{M \sim \mathrm{Ber}(q)^{\otimes (2r+1)}}\bigl[\mathbb{E}_0[\{J_S(T_S) - 1\}^2]\bigr]$.
-/
noncomputable def missingMomentW (r : ℕ) (lam q : ℝ) : ℝ :=
  ∫ mask, (∫ t, (biasedCondExpect lam (Finset.univ.filter fun j ↦ mask j)
      (dualWitnessJ r lam) t - 1) ^ 2 ∂(biasedCubeMeasure (2 * r + 1) lam))
    ∂(mcarMaskMeasure (fun _ : Fin (2 * r + 1) ↦ q))

lemma missingMomentW_def (r : ℕ) (lam q : ℝ) :
    missingMomentW r lam q =
      ∫ mask, (∫ t, (biasedCondExpect lam (Finset.univ.filter fun j ↦ mask j)
          (dualWitnessJ r lam) t - 1) ^ 2 ∂(biasedCubeMeasure (2 * r + 1) lam))
        ∂(mcarMaskMeasure (fun _ : Fin (2 * r + 1) ↦ q)) := rfl

private lemma integral_subset_mcarMaskMeasure {m : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (U : Finset (Fin m)) :
    (∫ mask, (if U ⊆ Finset.univ.filter (fun j ↦ mask j) then (1 : ℝ) else 0)
        ∂(mcarMaskMeasure (fun _ : Fin m ↦ q))) = q ^ U.card := by
  let g : Fin m → Bool → ℝ := fun j b ↦ if j ∈ U then (if b then 1 else 0) else 1
  have hprod : ∀ mask : Fin m → Bool,
      (if U ⊆ Finset.univ.filter (fun j ↦ mask j) then (1 : ℝ) else 0) =
        ∏ j : Fin m, g j (mask j) := by
    intro mask
    dsimp only [g]
    split_ifs with hsub
    · refine (Finset.prod_eq_one fun j _ ↦ ?_).symm
      by_cases hj : j ∈ U
      · have hmj := (Finset.mem_filter.mp (hsub hj)).2
        simp [hj, hmj]
      · simp [hj]
    · obtain ⟨j₀, hj₀U, hj₀not⟩ := Finset.not_subset.mp hsub
      have hmj₀ : mask j₀ = false := by
        cases h : mask j₀
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h⟩) hj₀not
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀U, hmj₀])).symm
  simp_rw [hprod, mcarMaskMeasure_def]
  rw [integral_pi_prod_bool _ g]
  dsimp only [g]
  have hproj : (Set.projIcc 0 1 zero_le_one q : ℝ) = q := by
    rw [Set.coe_projIcc, min_eq_right hq.2, max_eq_right hq.1]
  have htrue : (bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)).real {true} = q := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp), hproj]
  have hfalse : (bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)).real {false} =
      1 - q := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl, hproj]
  have hcoord : ∀ j : Fin m,
      ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)).real {false} *
          (if j ∈ U then 0 else 1) +
        (bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)).real {true} *
          (if j ∈ U then 1 else 1)) =
        if j ∈ U then q else 1 := by
    intro j
    by_cases hj : j ∈ U <;> simp [hj, htrue, hfalse]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp_rw [hcoord]
  rw [Finset.prod_ite_mem Finset.univ U (fun _ ↦ q), Finset.univ_inter, Finset.prod_const]

/-- Subset-sum representation of $\mathcal{W}_{2r+1, \lambda, q}$:
$\mathcal{W}_{2r+1, \lambda, q} = \sum_{\emptyset \neq U \subseteq [2r+1]}
\bigl\{\frac{q(1 - \rho^2)}{\rho^2}\bigr\}^{|U|} h_U^2$ with $\rho = \tanh \lambda$. -/
theorem missingMomentW_eq_sum_dualCoeffH (r : ℕ) {lam q : ℝ} (hlam : lam ≠ 0)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    missingMomentW r lam q =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).erase ∅,
        (q * (1 - Real.tanh lam ^ 2) / Real.tanh lam ^ 2) ^ U.card * (dualCoeffH r U) ^ 2 := by
  rw [missingMomentW_def]
  simp_rw [integral_biasedCondExpect_dualWitnessJ_sub_one_sq r hlam]
  have hrew : ∀ mask : Fin (2 * r + 1) → Bool,
      (∑ U ∈ (Finset.univ.filter (fun j ↦ mask j)).powerset.erase ∅,
        (1 / Real.sinh lam ^ 2) ^ U.card * (dualCoeffH r U) ^ 2) =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).erase ∅,
        ((1 / Real.sinh lam ^ 2) ^ U.card * (dualCoeffH r U) ^ 2) *
          (if U ⊆ Finset.univ.filter (fun j ↦ mask j) then 1 else 0) := by
    intro mask
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext U
    simp [Finset.mem_erase, Finset.mem_powerset]
  simp_rw [hrew]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hratio : 1 - Real.tanh lam ^ 2 = Real.tanh lam ^ 2 / Real.sinh lam ^ 2 := by
    have hcosh : Real.cosh lam ≠ 0 := (Real.cosh_pos lam).ne'
    have hsinh : Real.sinh lam ≠ 0 := sinh_ne_zero_of_ne_zero hlam
    rw [Real.one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh, hsinh]
  have hrho : Real.tanh lam ≠ 0 := tanh_ne_zero_of_ne_zero hlam
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [integral_const_mul, integral_subset_mcarMaskMeasure hq U, hratio]
  have hbase : q * (Real.tanh lam ^ 2 / Real.sinh lam ^ 2) / Real.tanh lam ^ 2 =
      q * (1 / Real.sinh lam ^ 2) := by
    field_simp [hrho]
  rw [hbase, mul_pow]
  ring

/-- Closed-form binomial representation of $\mathcal{W}_{2r+1, \lambda, q}$:
$\mathcal{W}_{2r+1, \lambda, q} = 4 \sum_{k=r+1}^{2r+1} \binom{2r+1}{k} \binom{k-1}{r}^2
\bigl(\frac{q}{4 \sinh^2 \lambda}\bigr)^k$. -/
theorem missingMomentW_eq_closed_form (r : ℕ) {lam q : ℝ} (hlam : lam ≠ 0)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    missingMomentW r lam q =
      4 * ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
        (Nat.choose (2 * r + 1) k : ℝ) * (Nat.choose (k - 1) r : ℝ) ^ 2 *
          (q / (4 * Real.sinh lam ^ 2)) ^ k := by
  rw [missingMomentW_eq_sum_dualCoeffH r hlam hq]
  have hsinh : Real.sinh lam ≠ 0 := sinh_ne_zero_of_ne_zero hlam
  have hcosh : Real.cosh lam ≠ 0 := (Real.cosh_pos lam).ne'
  have hratio : q * (1 - Real.tanh lam ^ 2) / Real.tanh lam ^ 2 = q / Real.sinh lam ^ 2 := by
    rw [Real.one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh, hsinh]
  simp_rw [hratio]
  have hhigh : (∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).erase ∅,
      (q / Real.sinh lam ^ 2) ^ U.card * (dualCoeffH r U) ^ 2) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ r + 1 ≤ U.card),
        (q / Real.sinh lam ^ 2) ^ U.card * (dualCoeffH r U) ^ 2 := by
    symm
    refine Finset.sum_subset (fun U hU ↦ ?_) (fun U hU hnot ↦ ?_)
    · have hge := (Finset.mem_filter.mp hU).2
      exact Finset.mem_erase.mpr ⟨by intro h0; subst h0; simp at hge, Finset.mem_univ U⟩
    · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
      have hle : U.card ≤ r := by
        by_contra! hgt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hgt⟩)
      rw [dualCoeffH_eq_zero_of_card_le r hne hle]
      simp
  rw [hhigh, ← Finset.sum_fiberwise_of_maps_to (fun U hU ↦ Finset.mem_Icc.mpr
    ⟨(Finset.mem_filter.mp hU).2, by simpa [Fintype.card_fin] using U.card_le_univ⟩)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : r + 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpc : (Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ r + 1 ≤ U.card)).filter
      (fun U ↦ U.card = k) = (Finset.univ : Finset (Fin (2 * r + 1))).powersetCard k := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hkr, h⟩⟩
  have hterm : ∀ U ∈ (Finset.univ : Finset (Fin (2 * r + 1))).powersetCard k,
      (q / Real.sinh lam ^ 2) ^ U.card * (dualCoeffH r U) ^ 2 =
        4 * ((Nat.choose (k - 1) r : ℝ) ^ 2 * (q / (4 * Real.sinh lam ^ 2)) ^ k) := by
    intro U hU
    have hcard : U.card = k := (Finset.mem_powersetCard.mp hU).2
    rw [dualCoeffH_of_gt r (by omega : r < U.card), hcard]
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      have hneg1 : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; simp
      have hpow2 : ((2 : ℝ) ^ k') ^ 2 = (4 : ℝ) ^ k' := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hsq1 : ((-1 : ℝ) ^ r * (Nat.choose k' r : ℝ) / (2 : ℝ) ^ k') ^ 2 =
          (Nat.choose k' r : ℝ) ^ 2 / (4 : ℝ) ^ k' := by
        rw [div_pow, mul_pow, hneg1, one_mul, hpow2]
      have hpow4 : (q / (4 * Real.sinh lam ^ 2)) ^ (k' + 1) =
          (q / Real.sinh lam ^ 2) ^ (k' + 1) / ((4 : ℝ) * (4 : ℝ) ^ k') := by
        rw [show q / (4 * Real.sinh lam ^ 2) = (q / Real.sinh lam ^ 2) / 4 by ring,
          div_pow, pow_succ' (4 : ℝ) k']
      rw [hsq1, hpow4]
      field_simp
  rw [Finset.sum_congr hpc hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Closed-form binomial representation of $\mathcal{W}_{2r+1, \lambda, q}$ in terms of
$\rho = \tanh \lambda$:
$\mathcal{W}_{2r+1, \lambda, q} = 4 \sum_{k=r+1}^{2r+1} \binom{2r+1}{k} \binom{k-1}{r}^2
\bigl(\frac{q (1 - \rho^2)}{4 \rho^2}\bigr)^k$. -/
theorem missingMomentW_eq_closed_form_tanh (r : ℕ) {lam q : ℝ} (hlam : lam ≠ 0)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    missingMomentW r lam q =
      4 * ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
        (Nat.choose (2 * r + 1) k : ℝ) * (Nat.choose (k - 1) r : ℝ) ^ 2 *
          (q * (1 - Real.tanh lam ^ 2) / (4 * Real.tanh lam ^ 2)) ^ k := by
  rw [missingMomentW_eq_closed_form r hlam hq]
  have hsinh : Real.sinh lam ≠ 0 := sinh_ne_zero_of_ne_zero hlam
  have hcosh : Real.cosh lam ≠ 0 := (Real.cosh_pos lam).ne'
  have hratio : q / (4 * Real.sinh lam ^ 2) =
      q * (1 - Real.tanh lam ^ 2) / (4 * Real.tanh lam ^ 2) := by
    rw [Real.one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh, hsinh]
  simp_rw [hratio]

private lemma missingMomentW_le_missingMomentBoundB_of_mem_Icc (r : ℕ) {lam q : ℝ}
    (hlam : 0 < lam) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    missingMomentW r lam q ≤ missingMomentBoundB r lam q := by
  rw [missingMomentW_eq_closed_form r hlam.ne' hq, missingMomentBoundB_def]
  have hsinh_pos : 0 < Real.sinh lam := Real.sinh_pos_iff.mpr hlam
  let t := q / Real.sinh lam ^ 2
  change 4 * ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
      (Nat.choose (2 * r + 1) k : ℝ) * (Nat.choose (k - 1) r : ℝ) ^ 2 *
        (q / (4 * Real.sinh lam ^ 2)) ^ k ≤ (betaRate t) ^ (2 * r + 1)
  have ht_div : q / (4 * Real.sinh lam ^ 2) = t / 4 := by dsimp [t]; ring
  simp_rw [ht_div]
  rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
  · have ht0 : t = 0 := by simp [t]
    rw [ht0, betaRate_zero]
    simp only [zero_div]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [zero_pow hk_ne]]
    simp
  · have ht_pos : 0 < t := div_pos hq_pos (sq_pos_of_pos hsinh_pos)
    have hvar : ∀ s : ℝ, 0 < s →
        4 * ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
          (Nat.choose (2 * r + 1) k : ℝ) * (Nat.choose (k - 1) r : ℝ) ^ 2 * (t / 4) ^ k ≤
          ((1 + t * (1 + s) ^ 2 / 4) / s) ^ (2 * r + 1) := by
      intro s hs
      have hs1_pos : 0 < 1 + s := by linarith
      have hterm_le : ∀ k ∈ Finset.Icc (r + 1) (2 * r + 1),
          (Nat.choose (2 * r + 1) k : ℝ) * (Nat.choose (k - 1) r : ℝ) ^ 2 * (t / 4) ^ k ≤
            (1 / ((1 + s) ^ 2 * s ^ (2 * r))) *
              ((Nat.choose (2 * r + 1) k : ℝ) * (t * (1 + s) ^ 2 / 4) ^ k) := by
        intro k hk
        have hkr : r + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hchoose_le : (Nat.choose (k - 1) r : ℝ) * s ^ r ≤ (1 + s) ^ (k - 1) := by
          rw [add_comm 1 s, add_pow s 1 (k - 1)]
          simp only [one_pow, mul_one]
          have hmem : r ∈ Finset.range (k - 1 + 1) := Finset.mem_range.mpr (by omega)
          have hsingle := Finset.single_le_sum
            (f := fun j ↦ s ^ j * (Nat.choose (k - 1) j : ℝ))
            (fun j _ ↦ by positivity) hmem
          linarith
        have hchoose_sq : (Nat.choose (k - 1) r : ℝ) ^ 2 ≤
            (1 + s) ^ (2 * (k - 1)) / s ^ (2 * r) := by
          have hsq := pow_le_pow_left₀ (by positivity) hchoose_le 2
          have hpow_r : (s ^ r) ^ 2 = s ^ (2 * r) := by rw [← pow_mul, mul_comm]
          have hpow_k : ((1 + s) ^ (k - 1)) ^ 2 = (1 + s) ^ (2 * (k - 1)) := by
            rw [← pow_mul, mul_comm]
          rw [mul_pow, hpow_r, hpow_k] at hsq
          exact (le_div_iff₀ (by positivity)).mpr hsq
        have hnn : 0 ≤ (Nat.choose (2 * r + 1) k : ℝ) * (t / 4) ^ k := by positivity
        calc (Nat.choose (2 * r + 1) k : ℝ) * (Nat.choose (k - 1) r : ℝ) ^ 2 * (t / 4) ^ k
            = ((Nat.choose (2 * r + 1) k : ℝ) * (t / 4) ^ k) * (Nat.choose (k - 1) r : ℝ) ^ 2 :=
              by ring
          _ ≤ ((Nat.choose (2 * r + 1) k : ℝ) * (t / 4) ^ k) *
                ((1 + s) ^ (2 * (k - 1)) / s ^ (2 * r)) :=
              mul_le_mul_of_nonneg_left hchoose_sq hnn
          _ = (1 / ((1 + s) ^ 2 * s ^ (2 * r))) *
                ((Nat.choose (2 * r + 1) k : ℝ) * (t * (1 + s) ^ 2 / 4) ^ k) := by
              cases k with
              | zero => omega
              | succ k' =>
                simp only [Nat.add_sub_cancel]
                have hrhs : (t * (1 + s) ^ 2 / 4) ^ (k' + 1) =
                    (t / 4) ^ (k' + 1) * ((1 + s) ^ 2 * (1 + s) ^ (2 * k')) := by
                  rw [show t * (1 + s) ^ 2 / 4 = (t / 4) * (1 + s) ^ 2 by ring,
                    mul_pow, ← pow_mul, mul_add, mul_one, pow_add (1 + s)]
                  ring
                rw [hrhs]
                field_simp [hs.ne', hs1_pos.ne']
      calc 4 * ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
              (Nat.choose (2 * r + 1) k : ℝ) * (Nat.choose (k - 1) r : ℝ) ^ 2 * (t / 4) ^ k
          ≤ 4 * ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
              (1 / ((1 + s) ^ 2 * s ^ (2 * r))) *
                ((Nat.choose (2 * r + 1) k : ℝ) * (t * (1 + s) ^ 2 / 4) ^ k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
        _ = (4 / ((1 + s) ^ 2 * s ^ (2 * r))) *
              ∑ k ∈ Finset.Icc (r + 1) (2 * r + 1),
                (Nat.choose (2 * r + 1) k : ℝ) * (t * (1 + s) ^ 2 / 4) ^ k := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (4 / ((1 + s) ^ 2 * s ^ (2 * r))) *
              ∑ k ∈ Finset.range (2 * r + 1 + 1),
                (Nat.choose (2 * r + 1) k : ℝ) * (t * (1 + s) ^ 2 / 4) ^ k := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity))
              (by positivity)
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
        _ = (4 / ((1 + s) ^ 2 * s ^ (2 * r))) *
              (1 + t * (1 + s) ^ 2 / 4) ^ (2 * r + 1) := by
            congr 1
            have hbin := add_pow (t * (1 + s) ^ 2 / 4) 1 (2 * r + 1)
            rw [add_comm (t * (1 + s) ^ 2 / 4) 1] at hbin
            rw [hbin]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
        _ = (4 * s / (1 + s) ^ 2) *
              ((1 + t * (1 + s) ^ 2 / 4) / s) ^ (2 * r + 1) := by
            rw [div_pow, pow_succ s (2 * r)]
            field_simp [hs.ne', hs1_pos.ne']
        _ ≤ 1 * ((1 + t * (1 + s) ^ 2 / 4) / s) ^ (2 * r + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]
            nlinarith [sq_nonneg (s - 1)]
        _ = ((1 + t * (1 + s) ^ 2 / 4) / s) ^ (2 * r + 1) := one_mul _
    let u := Real.sqrt (t ^ 2 + 4 * t)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have hu_sq : u ^ 2 = t ^ 2 + 4 * t := Real.sq_sqrt (by positivity)
    have hs_pos : 0 < u / t := div_pos hu_pos ht_pos
    have hopt : (1 + t * (1 + u / t) ^ 2 / 4) / (u / t) = betaRate t := by
      rw [betaRate_def]
      change (1 + t * (1 + u / t) ^ 2 / 4) / (u / t) = (t + u) / 2
      field_simp [ht_pos.ne', hu_pos.ne']
      nlinarith [hu_sq]
    simpa only [hopt] using hvar (u / t) hs_pos

/-- Missingness moment bound: for $\lambda > 0$ and $q \in (0, 1]$,
$\mathcal{W}_{2r+1, \lambda, q} \le \mathcal{B}_{2r+1, \lambda, q}$. -/
theorem missingMomentW_le_missingMomentBoundB (r : ℕ) {lam q : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    missingMomentW r lam q ≤ missingMomentBoundB r lam q :=
  missingMomentW_le_missingMomentBoundB_of_mem_Icc r hlam ⟨hq.1.le, hq.2⟩

end Papers.arxiv_2610_07292
