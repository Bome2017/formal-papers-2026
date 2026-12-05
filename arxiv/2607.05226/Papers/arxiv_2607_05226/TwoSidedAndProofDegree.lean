module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin
   Gao, "The Exact Worst-Case Tail Probability under Bounded Kurtosis", arXiv:2607.05226,
   https://arxiv.org/abs/2607.05226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05226.MainMap

import Papers.arxiv_2607_05226.Attainment

/-!
# Two-Sided Worst-Case Tail Map, One- and Two-Sided Collapse, and Proof-Degree Transition

Formalization of the discrete four-point probability measure API, two-sided certificate builder,
the exact two-sided worst-case tail map `thm:twosided`, the one-sided / two-sided collapse
`cor:collapse`, and the proof-degree phase transition `thm:proofdegree` from *The Exact
Worst-Case Tail Probability under Bounded Kurtosis* (`arXiv:2607.05226`), inside
`Papers.arxiv_2607_05226`.

## Main declarations

- `Papers.arxiv_2607_05226.fourPointProb`, `Papers.arxiv_2607_05226.fourPointProb_def`,
  `Papers.arxiv_2607_05226.memLp_id_fourPointProb_four`,
  `Papers.arxiv_2607_05226.integral_fourPointProb`,
  `Papers.arxiv_2607_05226.fourPointProb_mem_boundedKurtosisEqClass`,
  `Papers.arxiv_2607_05226.fourPointProb_real_abs_ge`: explicit four-point Borel probability
  measures on `ℝ` with `L⁴` integrability, expectation, moment-class membership, and two-sided
  tail evaluation APIs.
- `Papers.arxiv_2607_05226.mkTwoSidedCert`: builder for `TwoSidedCert t κ` from multiplier
  coefficients and pointwise real nonnegativity on `ℝ`, `[t, ∞)`, and `(-∞, -t]`.
- `Papers.arxiv_2607_05226.tailSupTwo_eq_one_of_le_one`,
  `Papers.arxiv_2607_05226.chebyshevTwoSidedCert`,
  `Papers.arxiv_2607_05226.chebyshevTwoSidedWitness`,
  `Papers.arxiv_2607_05226.tailSupTwo_eq_chebyshev`,
  `Papers.arxiv_2607_05226.bindingTwoSidedCert`,
  `Papers.arxiv_2607_05226.bindingTwoSidedWitness`,
  `Papers.arxiv_2607_05226.tailSupTwo_eq_binding`,
  `Papers.arxiv_2607_05226.thm_twosided`: the exact two-sided tail map (`thm:twosided`).
- `Papers.arxiv_2607_05226.cor_collapse_iff`,
  `Papers.arxiv_2607_05226.cor_collapse_eq_regimeTwoValue`,
  `Papers.arxiv_2607_05226.tailSupOne_lt_tailSupTwo_of_lt_one`: the one-sided / two-sided
  collapse criterion (`cor:collapse`).
- `Papers.arxiv_2607_05226.not_hasExactCertOfDegree_two_of_lt_cantelliKurtosis`,
  `Papers.arxiv_2607_05226.proofDegree_eq_two_of_cantelliKurtosis_le`,
  `Papers.arxiv_2607_05226.proofDegree_eq_four_of_lt_cantelliKurtosis_of_exists_cert`,
  `Papers.arxiv_2607_05226.proofDegree_eq_four_of_regimeII`,
  `Papers.arxiv_2607_05226.proofDegree_eq_four_of_regimeIIIa`,
  `Papers.arxiv_2607_05226.proofDegree_eq_four_of_regimeIIIb`,
  `Papers.arxiv_2607_05226.thm_proofdegree`: the proof-degree phase transition
  (`thm:proofdegree`).

## Source correspondence

- `sections/3_results.tex`: `\label{thm:twosided}` (lines 133–146),
  `\label{cor:collapse}` (lines 148–156), `\label{thm:proofdegree}` (lines 167–184).
- `sections/9_appendix.tex`: proofs of `\label{thm:twosided}`
  (lines 249–275), `\label{cor:collapse}` (lines 277–294), and `\label{thm:proofdegree}`
  (lines 298–330).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_05226

/-! ### Discrete four-point probability measures -/

section FourPointMeasures

/-- The explicit four-point Borel probability measure
`w₀ • δ_{x₀} + w₁ • δ_{x₁} + w₂ • δ_{x₂} + w₃ • δ_{x₃}` on `ℝ`. -/
@[expose]
noncomputable def fourPointProb (w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₀ + w₁ + w₂ + w₃ = 1) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁ +
    ENNReal.ofReal w₂ • Measure.dirac x₂ + ENNReal.ofReal w₃ • Measure.dirac x₃, ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hw₀ hw₁, ← ENNReal.ofReal_add (by linarith) hw₂,
      ← ENNReal.ofReal_add (by linarith) hw₃, hsum, ENNReal.ofReal_one]⟩⟩

/-- Definitional unfolding of `fourPointProb`. -/
lemma fourPointProb_def (w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    (fourPointProb w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ hw₀ hw₁ hw₂ hw₃ hsum : Measure ℝ) =
      ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁ +
        ENNReal.ofReal w₂ • Measure.dirac x₂ + ENNReal.ofReal w₃ • Measure.dirac x₃ := rfl

/-- Underlying Borel measure of `fourPointProb`. -/
@[simp]
theorem toMeasure_fourPointProb (w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    (fourPointProb w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ hw₀ hw₁ hw₂ hw₃ hsum : Measure ℝ) =
      ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁ +
        ENNReal.ofReal w₂ • Measure.dirac x₂ + ENNReal.ofReal w₃ • Measure.dirac x₃ := rfl

/-- Measurable-set evaluation of `fourPointProb`. -/
theorem fourPointProb_real_apply (w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₀ + w₁ + w₂ + w₃ = 1) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (fourPointProb w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ hw₀ hw₁ hw₂ hw₃ hsum : Measure ℝ).real S =
      S.indicator (fun _ ↦ w₀) x₀ + S.indicator (fun _ ↦ w₁) x₁ +
        S.indicator (fun _ ↦ w₂) x₂ + S.indicator (fun _ ↦ w₃) x₃ := by
  rw [measureReal_def, toMeasure_fourPointProb]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  by_cases hx₀ : x₀ ∈ S <;> by_cases hx₁ : x₁ ∈ S <;>
    by_cases hx₂ : x₂ ∈ S <;> by_cases hx₃ : x₃ ∈ S <;>
    simp [hx₀, hx₁, hx₂, hx₃, ENNReal.toReal_add,
      ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁,
      ENNReal.toReal_ofReal hw₂, ENNReal.toReal_ofReal hw₃]

/-- The coordinate identity on `ℝ` belongs to `L⁴` under `fourPointProb`. -/
theorem memLp_id_fourPointProb_four (w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    MemLp (id : ℝ → ℝ) 4
      (fourPointProb w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ hw₀ hw₁ hw₂ hw₃ hsum : Measure ℝ) := by
  rw [toMeasure_fourPointProb]
  exact ((((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Expectation of any real-valued function under `fourPointProb`. -/
theorem integral_fourPointProb (w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₀ + w₁ + w₂ + w₃ = 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(fourPointProb w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ hw₀ hw₁ hw₂ hw₃ hsum : Measure ℝ) =
      w₀ * f x₀ + w₁ * f x₁ + w₂ * f x₂ + w₃ * f x₃ := by
  rw [toMeasure_fourPointProb]
  have hi₀ : Integrable f (ENNReal.ofReal w₀ • Measure.dirac x₀) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi₁ : Integrable f (ENNReal.ofReal w₁ • Measure.dirac x₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi₂ : Integrable f (ENNReal.ofReal w₂ • Measure.dirac x₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi₃ : Integrable f (ENNReal.ofReal w₃ • Measure.dirac x₃) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((hi₀.add_measure hi₁).add_measure hi₂) hi₃,
    integral_add_measure (hi₀.add_measure hi₁) hi₂, integral_add_measure hi₀ hi₁,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁,
    ENNReal.toReal_ofReal hw₂, ENNReal.toReal_ofReal hw₃,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Sufficient moment conditions for `fourPointProb` to belong to `boundedKurtosisEqClass κ`. -/
theorem fourPointProb_mem_boundedKurtosisEqClass {w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ κ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1)
    (h1 : w₀ * x₀ + w₁ * x₁ + w₂ * x₂ + w₃ * x₃ = 0)
    (h2 : w₀ * x₀ ^ 2 + w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2 + w₃ * x₃ ^ 2 = 1)
    (h4 : w₀ * x₀ ^ 4 + w₁ * x₁ ^ 4 + w₂ * x₂ ^ 4 + w₃ * x₃ ^ 4 = κ) :
    fourPointProb w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ hw₀ hw₁ hw₂ hw₃ hsum ∈ boundedKurtosisEqClass κ := by
  rw [mem_boundedKurtosisEqClass_iff]
  refine ⟨memLp_id_fourPointProb_four w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ hw₀ hw₁ hw₂ hw₃ hsum, ?_, ?_, ?_⟩
  · simpa only [integral_fourPointProb] using h1
  · simpa only [integral_fourPointProb] using h2
  · simpa only [integral_fourPointProb] using h4

/-- Two-sided tail probability `{x | t ≤ |x|}` under `fourPointProb`. -/
theorem fourPointProb_real_abs_ge (w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ t : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    (fourPointProb w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ hw₀ hw₁ hw₂ hw₃ hsum : Measure ℝ).real
        {x : ℝ | t ≤ |x|} =
      ({x : ℝ | t ≤ |x|}).indicator (fun _ ↦ w₀) x₀ +
        ({x : ℝ | t ≤ |x|}).indicator (fun _ ↦ w₁) x₁ +
        ({x : ℝ | t ≤ |x|}).indicator (fun _ ↦ w₂) x₂ +
        ({x : ℝ | t ≤ |x|}).indicator (fun _ ↦ w₃) x₃ :=
  fourPointProb_real_apply w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃ hw₀ hw₁ hw₂ hw₃ hsum
    (measurableSet_le measurable_const continuous_abs.measurable)

end FourPointMeasures

/-! ### Two-sided certificate builder -/

section TwoSidedCertBuilder

open Polynomial

/-- Constructs a `TwoSidedCert t κ` from multiplier coefficients `(lam0, lam1, lam2, lam4)` with
`0 ≤ lam4` and pointwise real inequalities `0 ≤ q(x)` on `ℝ`, `1 ≤ q(x)` on `[t, ∞)`, and
`1 ≤ q(-x)` on `[t, ∞)`. -/
@[expose]
noncomputable def mkTwoSidedCert (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (heventPos : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (heventNeg : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * (-x) + lam2 * (-x) ^ 2 + lam4 * (-x) ^ 4) :
    TwoSidedCert t κ :=
  let q : ℝ[X] := C lam0 + C lam1 * X + C lam2 * X ^ 2 + C lam4 * X ^ 4
  have hq_eval : ∀ x : ℝ, q.eval x = lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4 := fun x ↦ by
    simp [q]
  have hdeg0 : (C lam0 : ℝ[X]).natDegree ≤ 4 := (natDegree_C lam0).le.trans (Nat.zero_le 4)
  have hdeg1 : (C lam1 * X : ℝ[X]).natDegree ≤ 4 :=
    (natDegree_C_mul_le lam1 X).trans (by simp)
  have hdeg2 : (C lam2 * X ^ 2 : ℝ[X]).natDegree ≤ 4 :=
    (natDegree_C_mul_le lam2 (X ^ 2)).trans (by simp)
  have hdeg4 : (C lam4 * X ^ 4 : ℝ[X]).natDegree ≤ 4 :=
    (natDegree_C_mul_le lam4 (X ^ 4)).trans (by simp)
  have hq_deg : q.natDegree ≤ 4 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le hdeg0 hdeg1)) hdeg2)) hdeg4)
  have hqPos_deg : (q - 1).natDegree ≤ 4 := (natDegree_sub_le q 1).trans (by simpa using hq_deg)
  have hqNeg_comp_deg : (q.comp (-X)).natDegree ≤ 4 :=
    natDegree_comp_le.trans (by simpa using hq_deg)
  have hqNeg_deg : (q.comp (-X) - 1).natDegree ≤ 4 :=
    (natDegree_sub_le _ 1).trans (by simpa using hqNeg_comp_deg)
  have hglob_spec := exists_sq_add_sq_of_eval_nonneg (p := q) fun x ↦ by
    rw [hq_eval]; exact hglob x
  have hrayPos_spec := exists_raySOS_of_eval_nonneg_Ici_of_natDegree_le_four (a := t) hqPos_deg
    fun x hx ↦ by
      rw [eval_sub, eval_one, hq_eval]; linarith [heventPos x hx]
  have hrayNeg_spec := exists_raySOS_of_eval_nonneg_Ici_of_natDegree_le_four (a := t) hqNeg_deg
    fun x hx ↦ by
      rw [eval_sub, eval_one, eval_comp, eval_neg, eval_X, hq_eval]; linarith [heventNeg x hx]
  { lam0 := lam0
    lam1 := lam1
    lam2 := lam2
    lam4 := lam4
    lam4_nonneg := hlam4
    g1 := Classical.choose hglob_spec
    g2 := Classical.choose (Classical.choose_spec hglob_spec)
    hg1 := by
      have h1 := (Classical.choose_spec (Classical.choose_spec hglob_spec)).1
      omega
    hg2 := by
      have h2 := (Classical.choose_spec (Classical.choose_spec hglob_spec)).2.1
      omega
    poly_eq_sq_add_sq := (Classical.choose_spec (Classical.choose_spec hglob_spec)).2.2
    sigma0Pos := Classical.choose hrayPos_spec
    sigma1Pos := Classical.choose (Classical.choose_spec hrayPos_spec)
    hsigma0Pos := (Classical.choose_spec (Classical.choose_spec hrayPos_spec)).1
    hsigma1Pos := (Classical.choose_spec (Classical.choose_spec hrayPos_spec)).2.1
    rayPos_eq := (Classical.choose_spec (Classical.choose_spec hrayPos_spec)).2.2
    sigma0Neg := Classical.choose hrayNeg_spec
    sigma1Neg := Classical.choose (Classical.choose_spec hrayNeg_spec)
    hsigma0Neg := (Classical.choose_spec (Classical.choose_spec hrayNeg_spec)).1
    hsigma1Neg := (Classical.choose_spec (Classical.choose_spec hrayNeg_spec)).2.1
    rayNeg_eq := (Classical.choose_spec (Classical.choose_spec hrayNeg_spec)).2.2 }

/-- Definitional unfolding of `mkTwoSidedCert`. -/
lemma mkTwoSidedCert_def (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (heventPos : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (heventNeg : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * (-x) + lam2 * (-x) ^ 2 + lam4 * (-x) ^ 4) :
    (mkTwoSidedCert t κ lam0 lam1 lam2 lam4 hlam4 hglob heventPos heventNeg).bound =
      lam0 + lam2 + lam4 * κ := rfl

@[simp]
theorem mkTwoSidedCert_bound (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (heventPos : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (heventNeg : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * (-x) + lam2 * (-x) ^ 2 + lam4 * (-x) ^ 4) :
    (mkTwoSidedCert t κ lam0 lam1 lam2 lam4 hlam4 hglob heventPos heventNeg).bound =
      lam0 + lam2 + lam4 * κ := rfl

@[simp]
theorem mkTwoSidedCert_degree (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (heventPos : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (heventNeg : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * (-x) + lam2 * (-x) ^ 2 + lam4 * (-x) ^ 4) :
    (mkTwoSidedCert t κ lam0 lam1 lam2 lam4 hlam4 hglob heventPos heventNeg).degree =
      if lam4 = 0 then 2 else 4 := rfl

end TwoSidedCertBuilder

/-! ### Exact two-sided tail map (`thm:twosided`) -/

section TwoSidedMap

/-- Small thresholds (`0 < t ≤ 1`, `1 ≤ κ`): `tailSupTwo t κ = 1`, attained by
`symmRademacherProb`. -/
theorem tailSupTwo_eq_one_of_le_one {t κ : ℝ} (hκ : 1 ≤ κ) (_ht0 : 0 < t) (ht1 : t ≤ 1) :
    tailSupTwo t κ = 1 := by
  have hlb : 1 ≤ tailSupTwo t κ := by
    rw [← symmRademacherProb_real_abs_ge_of_le_one ht1]
    exact measureReal_abs_ge_le_tailSupTwo (symmRademacherProb_mem_boundedKurtosisClass hκ)
  exact le_antisymm (tailSupTwo_le_one t κ) hlb

/-- Chebyshev degree-`2` two-sided certificate `q(x) = x ^ 2 / t ^ 2` for `1 ≤ t`. -/
noncomputable def chebyshevTwoSidedCert (t κ : ℝ) (ht : 1 ≤ t) : TwoSidedCert t κ :=
  have ht2 : 0 < t ^ 2 := by positivity
  have hpoly : ∀ x : ℝ, 0 + 0 * x + (1 / t ^ 2) * x ^ 2 + 0 * x ^ 4 = x ^ 2 / t ^ 2 :=
    fun x ↦ by ring
  mkTwoSidedCert t κ 0 0 (1 / t ^ 2) 0 le_rfl
    (fun x ↦ by rw [hpoly]; positivity)
    (fun x hx ↦ by rw [hpoly, one_le_div ht2]; nlinarith)
    (fun x hx ↦ by rw [hpoly, neg_sq, one_le_div ht2]; nlinarith)

@[simp]
theorem chebyshevTwoSidedCert_bound (t κ : ℝ) (ht : 1 ≤ t) :
    (chebyshevTwoSidedCert t κ ht).bound = 1 / t ^ 2 := by
  rw [chebyshevTwoSidedCert, mkTwoSidedCert_bound]; ring

@[simp]
theorem chebyshevTwoSidedCert_degree (t κ : ℝ) (ht : 1 ≤ t) :
    (chebyshevTwoSidedCert t κ ht).degree = 2 := by
  rw [chebyshevTwoSidedCert, mkTwoSidedCert_degree]; simp

/-- Explicit three-point extremal law `(1 - 1 / t ^ 2) • δ_0 + (1 / (2 t ^ 2)) • (δ_t + δ_{-t})`
in the Chebyshev regime (`1 ≤ t`, `t ^ 2 ≤ κ`). -/
noncomputable def chebyshevTwoSidedWitness (t κ : ℝ) (ht : 1 ≤ t) (_hκ : t ^ 2 ≤ κ) :
    ProbabilityMeasure ℝ :=
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hw0 : 0 ≤ 1 - 1 / t ^ 2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht2)
  have hw1 : 0 ≤ 1 / (2 * t ^ 2) := by positivity
  threePointProb (1 - 1 / t ^ 2) (1 / (2 * t ^ 2)) (1 / (2 * t ^ 2)) 0 t (-t) hw0 hw1 hw1
    (by ring)

/-- `chebyshevTwoSidedWitness` lies in `boundedKurtosisClass κ` and has two-sided tail
`1 / t ^ 2`. -/
theorem chebyshevTwoSidedWitness_mem_and_tail {t κ : ℝ} (ht : 1 ≤ t) (hκ : t ^ 2 ≤ κ) :
    chebyshevTwoSidedWitness t κ ht hκ ∈ boundedKurtosisClass κ ∧
      (chebyshevTwoSidedWitness t κ ht hκ : Measure ℝ).real {x : ℝ | t ≤ |x|} = 1 / t ^ 2 := by
  have ht0 : t ≠ 0 := by linarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hw0 : 0 ≤ 1 - 1 / t ^ 2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht2)
  have hw1 : 0 ≤ 1 / (2 * t ^ 2) := by positivity
  have hmem_eq : chebyshevTwoSidedWitness t κ ht hκ ∈ boundedKurtosisEqClass (t ^ 2) := by
    refine threePointProb_mem_boundedKurtosisEqClass hw0 hw1 hw1 (by ring) (by ring) ?_ ?_
    · field_simp [ht0]; ring
    · field_simp [ht0]; ring
  refine ⟨boundedKurtosisClass_mono hκ (boundedKurtosisEqClass_subset _ hmem_eq), ?_⟩
  rw [chebyshevTwoSidedWitness, threePointProb_real_abs_ge]
  have h0_not : (0 : ℝ) ∉ {x : ℝ | t ≤ |x|} := by simp only [Set.mem_ofPred_eq, abs_zero]; linarith
  have ht_mem : t ∈ {x : ℝ | t ≤ |x|} := le_abs_self t
  have hnt_mem : -t ∈ {x : ℝ | t ≤ |x|} := by rw [Set.mem_ofPred_eq, abs_neg]; exact le_abs_self t
  rw [Set.indicator_of_notMem h0_not, Set.indicator_of_mem ht_mem, Set.indicator_of_mem hnt_mem]
  ring

/-- **Chebyshev regime of `thm:twosided`**: for `1 ≤ t` and `t ^ 2 ≤ κ`,
`tailSupTwo t κ = 1 / t ^ 2`. -/
theorem tailSupTwo_eq_chebyshev {t κ : ℝ} (ht : 1 ≤ t) (hκ : t ^ 2 ≤ κ) :
    tailSupTwo t κ = 1 / t ^ 2 := by
  have hκ1 : 1 ≤ κ := by nlinarith
  have hub : tailSupTwo t κ ≤ 1 / t ^ 2 :=
    (chebyshevTwoSidedCert_bound t κ ht) ▸ tailSupTwo_le_of_cert hκ1 (chebyshevTwoSidedCert t κ ht)
  rcases chebyshevTwoSidedWitness_mem_and_tail ht hκ with ⟨hμ, htail⟩
  have hlb : 1 / t ^ 2 ≤ tailSupTwo t κ := by
    rw [← htail]; exact measureReal_abs_ge_le_tailSupTwo hμ
  exact le_antisymm hub hlb

private lemma one_lt_of_bindingTwoSided {t κ : ℝ} (ht : 1 ≤ t) (hκ1 : 1 ≤ κ) (hκt : κ ≤ t ^ 2)
    (hne : ¬(t = 1 ∧ κ = 1)) : 1 < t := by
  refine lt_of_le_of_ne ht fun ht1 ↦ hne ⟨ht1.symm, ?_⟩
  rw [← ht1] at hκt
  nlinarith

private lemma bindingTwoSided_identities {t κ : ℝ} (ht : 1 ≤ t) (hκ1 : 1 ≤ κ) (hκt : κ ≤ t ^ 2)
    (hne : ¬(t = 1 ∧ κ = 1)) :
    let p := regimeTwoValue t κ
    let u := regimeTwoRoot t κ
    0 ≤ p ∧ p < 1 ∧ 0 < 1 - p ∧
      u = (t ^ 2 - κ) / (t ^ 2 - 1) ∧ 0 ≤ u ∧ u < t ^ 2 := by
  have ht1 : 1 < t := one_lt_of_bindingTwoSided ht hκ1 hκt hne
  have ht2m : (0 : ℝ) < t ^ 2 - 1 := by nlinarith
  have hD : (0 : ℝ) < (t ^ 2 - 1) ^ 2 + (κ - 1) := by positivity
  set p := regimeTwoValue t κ
  have hp_nn : 0 ≤ p := div_nonneg (by linarith) hD.le
  have h1mp : 1 - p = (t ^ 2 - 1) ^ 2 / ((t ^ 2 - 1) ^ 2 + (κ - 1)) := by
    dsimp only [p]; rw [regimeTwoValue_def]; field_simp [hD.ne']; ring
  have h1mp_pos : 0 < 1 - p := by rw [h1mp]; positivity
  have hu_eq : regimeTwoRoot t κ = (t ^ 2 - κ) / (t ^ 2 - 1) := by
    rw [regimeTwoRoot_def, h1mp, regimeTwoValue_def]
    field_simp [hD.ne', ht2m.ne']; ring
  have hu_nn : 0 ≤ regimeTwoRoot t κ := by rw [hu_eq]; exact div_nonneg (by linarith) ht2m.le
  have hu_lt : regimeTwoRoot t κ < t ^ 2 := by
    rw [hu_eq, div_lt_iff₀ ht2m]; nlinarith
  exact ⟨hp_nn, sub_pos.mp h1mp_pos, h1mp_pos, hu_eq, hu_nn, hu_lt⟩

/-- Binding-regime degree-`4` two-sided certificate `q(x) = (x ^ 2 - u_*) ^ 2 / (t ^ 2 - u_*) ^ 2`
for `1 ≤ t`, `1 ≤ κ ≤ t ^ 2`, `(t, κ) ≠ (1, 1)`. -/
noncomputable def bindingTwoSidedCert (t κ : ℝ) (ht : 1 ≤ t) (hκ1 : 1 ≤ κ) (hκt : κ ≤ t ^ 2)
    (hne : ¬(t = 1 ∧ κ = 1)) : TwoSidedCert t κ :=
  let u := regimeTwoRoot t κ
  let d := (t ^ 2 - u) ^ 2
  have hu_lt : u < t ^ 2 := (bindingTwoSided_identities ht hκ1 hκt hne).2.2.2.2.2
  have hd : 0 < d := sq_pos_of_pos (sub_pos.mpr hu_lt)
  have ht1 : 1 < t := one_lt_of_bindingTwoSided ht hκ1 hκt hne
  have hpoly : ∀ x : ℝ,
      (u ^ 2 / d) + 0 * x + (-2 * u / d) * x ^ 2 + (1 / d) * x ^ 4 =
        (x ^ 2 - u) ^ 2 / d := fun x ↦ by ring
  have hev : ∀ x : ℝ, t ≤ x → 1 ≤ (x ^ 2 - u) ^ 2 / d := fun x hx ↦ by
    rw [one_le_div hd]
    have hfac : (x ^ 2 - u) ^ 2 - (t ^ 2 - u) ^ 2 =
        (x ^ 2 - t ^ 2) * (x ^ 2 + t ^ 2 - 2 * u) := by ring
    have hx2 : 0 ≤ x ^ 2 - t ^ 2 := by nlinarith
    have hsum : 0 < x ^ 2 + t ^ 2 - 2 * u := by linarith
    have hprod : 0 ≤ (x ^ 2 - t ^ 2) * (x ^ 2 + t ^ 2 - 2 * u) := mul_nonneg hx2 hsum.le
    linarith
  mkTwoSidedCert t κ (u ^ 2 / d) 0 (-2 * u / d) (1 / d) (by positivity)
    (fun x ↦ by rw [hpoly]; positivity)
    (fun x hx ↦ by rw [hpoly]; exact hev x hx)
    (fun x hx ↦ by rw [hpoly, neg_sq]; exact hev x hx)

@[simp]
theorem bindingTwoSidedCert_bound (t κ : ℝ) (ht : 1 ≤ t) (hκ1 : 1 ≤ κ) (hκt : κ ≤ t ^ 2)
    (hne : ¬(t = 1 ∧ κ = 1)) :
    (bindingTwoSidedCert t κ ht hκ1 hκt hne).bound = regimeTwoValue t κ := by
  rw [bindingTwoSidedCert, mkTwoSidedCert_bound]
  have ht1 : 1 < t := one_lt_of_bindingTwoSided ht hκ1 hκt hne
  have ht2m : t ^ 2 - 1 ≠ 0 := by nlinarith
  have hD : (t ^ 2 - 1) ^ 2 + (κ - 1) ≠ 0 := by
    have : (0 : ℝ) < (t ^ 2 - 1) ^ 2 + (κ - 1) := by positivity
    exact this.ne'
  have hu := (bindingTwoSided_identities ht hκ1 hκt hne).2.2.2.1
  have htu : t ^ 2 - regimeTwoRoot t κ = ((t ^ 2 - 1) ^ 2 + (κ - 1)) / (t ^ 2 - 1) := by
    rw [hu]; field_simp [ht2m]; ring
  change (regimeTwoRoot t κ ^ 2 / (t ^ 2 - regimeTwoRoot t κ) ^ 2) +
    (-2 * regimeTwoRoot t κ / (t ^ 2 - regimeTwoRoot t κ) ^ 2) +
    (1 / (t ^ 2 - regimeTwoRoot t κ) ^ 2) * κ = regimeTwoValue t κ
  rw [htu, hu, regimeTwoValue_def]
  field_simp [ht2m, hD]; ring

@[simp]
theorem bindingTwoSidedCert_degree (t κ : ℝ) (ht : 1 ≤ t) (hκ1 : 1 ≤ κ) (hκt : κ ≤ t ^ 2)
    (hne : ¬(t = 1 ∧ κ = 1)) :
    (bindingTwoSidedCert t κ ht hκ1 hκt hne).degree = 4 := by
  rw [bindingTwoSidedCert, mkTwoSidedCert_degree]
  have hu_lt : regimeTwoRoot t κ < t ^ 2 := (bindingTwoSided_identities ht hκ1 hκt hne).2.2.2.2.2
  have hd : ((t ^ 2 - regimeTwoRoot t κ) ^ 2) ≠ 0 := (sq_pos_of_pos (sub_pos.mpr hu_lt)).ne'
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (one_div_ne_zero hd)

/-- Explicit symmetric four-point extremal law
`(p / 2) • (δ_t + δ_{-t}) + ((1 - p) / 2) • (δ_a + δ_{-a})` in the two-sided binding regime. -/
noncomputable def bindingTwoSidedWitness (t κ : ℝ) (ht : 1 ≤ t) (hκ1 : 1 ≤ κ) (hκt : κ ≤ t ^ 2)
    (hne : ¬(t = 1 ∧ κ = 1)) : ProbabilityMeasure ℝ :=
  let p := regimeTwoValue t κ
  let a := Real.sqrt (regimeTwoRoot t κ)
  have hid := bindingTwoSided_identities ht hκ1 hκt hne
  fourPointProb (p / 2) (p / 2) ((1 - p) / 2) ((1 - p) / 2) t (-t) a (-a)
    (div_nonneg hid.1 zero_le_two) (div_nonneg hid.1 zero_le_two)
    (div_nonneg hid.2.2.1.le zero_le_two) (div_nonneg hid.2.2.1.le zero_le_two) (by ring)

/-- `bindingTwoSidedWitness` lies in `boundedKurtosisEqClass κ` and has two-sided tail
`regimeTwoValue t κ`. -/
theorem bindingTwoSidedWitness_mem_and_tail {t κ : ℝ} (ht : 1 ≤ t) (hκ1 : 1 ≤ κ) (hκt : κ ≤ t ^ 2)
    (hne : ¬(t = 1 ∧ κ = 1)) :
    bindingTwoSidedWitness t κ ht hκ1 hκt hne ∈ boundedKurtosisEqClass κ ∧
      (bindingTwoSidedWitness t κ ht hκ1 hκt hne : Measure ℝ).real {x : ℝ | t ≤ |x|} =
        regimeTwoValue t κ := by
  rcases bindingTwoSided_identities ht hκ1 hκt hne with ⟨hp_nn, _, h1mp_pos, hu_eq, hu_nn, hu_lt⟩
  have ht1 : 1 < t := one_lt_of_bindingTwoSided ht hκ1 hκt hne
  have ht2m : t ^ 2 - 1 ≠ 0 := by nlinarith
  have hD : (t ^ 2 - 1) ^ 2 + (κ - 1) ≠ 0 := by
    have : (0 : ℝ) < (t ^ 2 - 1) ^ 2 + (κ - 1) := by positivity
    exact this.ne'
  set p := regimeTwoValue t κ
  set u := regimeTwoRoot t κ
  set a := Real.sqrt u
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg u
  have ha_sq : a ^ 2 = u := Real.sq_sqrt hu_nn
  have ha_lt : a < t := by nlinarith
  have h1mp : 1 - p = (t ^ 2 - 1) ^ 2 / ((t ^ 2 - 1) ^ 2 + (κ - 1)) := by
    dsimp only [p]; rw [regimeTwoValue_def]; field_simp [hD]; ring
  have hw0 : 0 ≤ p / 2 := div_nonneg hp_nn zero_le_two
  have hw2 : 0 ≤ (1 - p) / 2 := div_nonneg h1mp_pos.le zero_le_two
  refine ⟨fourPointProb_mem_boundedKurtosisEqClass hw0 hw0 hw2 hw2 (by ring) (by ring) ?_ ?_, ?_⟩
  · have hvar : (p / 2) * t ^ 2 + (p / 2) * (-t) ^ 2 +
        ((1 - p) / 2) * a ^ 2 + ((1 - p) / 2) * (-a) ^ 2 = p * t ^ 2 + (1 - p) * u := by
      rw [neg_sq, neg_sq, ha_sq]; ring
    rw [hvar]
    have h1mp_ne : 1 - regimeTwoValue t κ ≠ 0 := h1mp_pos.ne'
    change regimeTwoValue t κ * t ^ 2 + (1 - regimeTwoValue t κ) *
      ((1 - regimeTwoValue t κ * t ^ 2) / (1 - regimeTwoValue t κ)) = 1
    rw [mul_div_cancel₀ _ h1mp_ne]; ring
  · have ha4 : a ^ 4 = u ^ 2 := by calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ = u ^ 2 := by rw [ha_sq]
    have h4 : (p / 2) * t ^ 4 + (p / 2) * (-t) ^ 4 +
        ((1 - p) / 2) * a ^ 4 + ((1 - p) / 2) * (-a) ^ 4 = p * t ^ 4 + (1 - p) * u ^ 2 := by
      have hnt4 : (-t) ^ 4 = t ^ 4 := by ring
      have hna4 : (-a) ^ 4 = u ^ 2 := by rw [show (-a) ^ 4 = a ^ 4 by ring, ha4]
      rw [hnt4, ha4, hna4]; ring
    rw [h4, h1mp, hu_eq]; dsimp only [p]; rw [regimeTwoValue_def]
    field_simp [ht2m, hD]; ring
  · rw [bindingTwoSidedWitness, fourPointProb_real_abs_ge]
    have ht_mem : t ∈ {x : ℝ | t ≤ |x|} := le_abs_self t
    have hnt_mem : -t ∈ {x : ℝ | t ≤ |x|} := by rw [Set.mem_ofPred_eq, abs_neg]; exact le_abs_self t
    have ha_not : a ∉ {x : ℝ | t ≤ |x|} := by
      simp only [Set.mem_ofPred_eq, abs_of_nonneg ha_nn]; linarith
    have hna_not : -a ∉ {x : ℝ | t ≤ |x|} := by
      simp only [Set.mem_ofPred_eq, abs_neg, abs_of_nonneg ha_nn]; linarith
    rw [Set.indicator_of_mem ht_mem, Set.indicator_of_mem hnt_mem,
      Set.indicator_of_notMem ha_not, Set.indicator_of_notMem hna_not]
    ring

/-- **Binding regime of `thm:twosided`**: for `1 ≤ t`, `1 ≤ κ ≤ t ^ 2`, and `(t, κ) ≠ (1, 1)`,
`tailSupTwo t κ = regimeTwoValue t κ`. -/
theorem tailSupTwo_eq_binding {t κ : ℝ} (ht : 1 ≤ t) (hκ1 : 1 ≤ κ) (hκt : κ ≤ t ^ 2)
    (hne : ¬(t = 1 ∧ κ = 1)) :
    tailSupTwo t κ = regimeTwoValue t κ := by
  have hub : tailSupTwo t κ ≤ regimeTwoValue t κ :=
    (bindingTwoSidedCert_bound t κ ht hκ1 hκt hne) ▸
      tailSupTwo_le_of_cert hκ1 (bindingTwoSidedCert t κ ht hκ1 hκt hne)
  rcases bindingTwoSidedWitness_mem_and_tail ht hκ1 hκt hne with ⟨hμ_eq, hμ_tail⟩
  have hlb : regimeTwoValue t κ ≤ tailSupTwo t κ := by
    rw [← hμ_tail]; exact measureReal_abs_ge_le_tailSupTwo (boundedKurtosisEqClass_subset κ hμ_eq)
  exact le_antisymm hub hlb

/-- **Theorem (`thm:twosided`, exact two-sided tail map)**: for `1 ≤ κ` and `0 < t`,
`tailSupTwo t κ` equals `1` on `0 < t ≤ 1`, `1 / t ^ 2` on `1 ≤ t` with `t ^ 2 ≤ κ` (Chebyshev
regime), and `regimeTwoValue t κ` on `1 ≤ t` with `1 ≤ κ ≤ t ^ 2` and `(t, κ) ≠ (1, 1)` (binding
regime). -/
theorem thm_twosided {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t) :
    (t ≤ 1 → tailSupTwo t κ = 1) ∧
    (1 ≤ t ∧ t ^ 2 ≤ κ → tailSupTwo t κ = 1 / t ^ 2) ∧
    (1 ≤ t ∧ κ ≤ t ^ 2 ∧ ¬(t = 1 ∧ κ = 1) → tailSupTwo t κ = regimeTwoValue t κ) :=
  ⟨fun ht1 ↦ tailSupTwo_eq_one_of_le_one hκ ht ht1,
   fun ⟨ht1, hkt⟩ ↦ tailSupTwo_eq_chebyshev ht1 hkt,
   fun ⟨ht1, hkt, hne⟩ ↦ tailSupTwo_eq_binding ht1 hκ hkt hne⟩

end TwoSidedMap

/-! ### One-sided / two-sided collapse (`cor:collapse`) -/

section Collapse

private lemma tongueRight_one_eq_one : tongueRight 1 = 1 := by
  rw [tongueRight_def, show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma cantelliKurtosis_lt_of_in_interior_tongue {t κ : ℝ} (hκ : 1 < κ) (ht : 0 < t)
    (hbt : tongueLeft κ < t) (htc : t < tongueRight κ) :
    cantelliKurtosis t < κ := by
  set b := tongueLeft κ; set c := tongueRight κ
  have hpos : 0 < (t + b) * (t + c) :=
    mul_pos (by linarith [tongueLeft_pos hκ.le]) (by linarith [one_le_tongueRight hκ.le])
  have hfac : t ^ 4 - (κ + 1) * t ^ 2 + 1 = ((t - b) * (t - c)) * ((t + b) * (t + c)) := by
    have hbc := tongueLeft_mul_tongueRight hκ.le
    have hsum := tongueLeft_sq_add_tongueRight_sq hκ.le
    calc t ^ 4 - (κ + 1) * t ^ 2 + 1 = t ^ 4 - (b ^ 2 + c ^ 2) * t ^ 2 + (b * c) ^ 2 := by
          rw [hsum, hbc, one_pow]
      _ = ((t - b) * (t - c)) * ((t + b) * (t + c)) := by ring
  have hneg : t ^ 4 - (κ + 1) * t ^ 2 + 1 < 0 := by
    rw [hfac]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hpos
  rw [cantelliKurtosis_def]
  have hdiv : (t ^ 4 - (κ + 1) * t ^ 2 + 1) / t ^ 2 < 0 :=
    div_neg_of_neg_of_pos hneg (sq_pos_of_pos ht)
  have hid : (t ^ 4 - (κ + 1) * t ^ 2 + 1) / t ^ 2 = t ^ 2 - 1 + 1 / t ^ 2 - κ := by
    field_simp [ht.ne']; ring
  linarith

/-- **Corollary (`cor:collapse`, one-sided / two-sided collapse for `1 ≤ t`)**: for `1 ≤ κ` and
`1 ≤ t`, `tailSupOne t κ = tailSupTwo t κ` holds if and only if `tongueRight κ ≤ t` and
`(t, κ) ≠ (1, 1)`. -/
theorem cor_collapse_iff {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 1 ≤ t) :
    tailSupOne t κ = tailSupTwo t κ ↔ tongueRight κ ≤ t ∧ ¬(t = 1 ∧ κ = 1) := by
  have ht0 : 0 < t := by linarith
  constructor
  · intro heq
    by_contra hnot
    by_cases h11 : t = 1 ∧ κ = 1
    · rcases h11 with ⟨rfl, rfl⟩
      have h1 : tailSupOne 1 1 = 1 / 2 := by
        rw [tailSupOne_kappa_one zero_lt_one]; simp
      have h2 : tailSupTwo 1 1 = 1 := tailSupTwo_eq_one_of_le_one le_rfl zero_lt_one le_rfl
      linarith
    · have htc : t < tongueRight κ := by
        by_contra hge; exact hnot ⟨not_lt.mp hge, h11⟩
      have hκ1 : 1 < κ := by
        refine lt_of_le_of_ne hκ fun hk1 ↦ ?_
        rw [← hk1, tongueRight_one_eq_one] at htc
        linarith
      have hbt : tongueLeft κ < t := (tongueLeft_lt_one_of_one_lt hκ1).trans_le ht
      have hkc : cantelliKurtosis t < κ := cantelliKurtosis_lt_of_in_interior_tongue hκ1 ht0 hbt htc
      have hv1 : tailSupOne t κ = 1 / (1 + t ^ 2) :=
        tailSupOne_eq_of_regimeI hκ ht0 hbt.le htc.le
      by_cases hkt : t ^ 2 ≤ κ
      · have hv2 : tailSupTwo t κ = 1 / t ^ 2 := tailSupTwo_eq_chebyshev ht hkt
        have hlt : 1 / (1 + t ^ 2) < 1 / t ^ 2 :=
          one_div_lt_one_div_of_lt (sq_pos_of_pos ht0) (by linarith)
        linarith
      · push Not at hkt
        have hv2 : tailSupTwo t κ = regimeTwoValue t κ :=
          tailSupTwo_eq_binding ht hκ hkt.le h11
        have hD : (0 : ℝ) < (t ^ 2 - 1) ^ 2 + (κ - 1) := by positivity
        have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
        have hdiff : 1 / (1 + t ^ 2) - regimeTwoValue t κ =
            t ^ 2 * (cantelliKurtosis t - κ) / ((1 + t ^ 2) * ((t ^ 2 - 1) ^ 2 + (κ - 1))) := by
          rw [regimeTwoValue_def, cantelliKurtosis_def]
          field_simp [ht0.ne', h1t.ne', hD.ne']; ring
        have hneg : 1 / (1 + t ^ 2) - regimeTwoValue t κ < 0 := by
          rw [hdiff]
          exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos ht0) (by linarith))
            (mul_pos h1t hD)
        linarith
  · rintro ⟨htc, hne⟩
    have hv1 : tailSupOne t κ = regimeTwoValue t κ := tailSupOne_eq_of_regimeII hκ ht0 htc hne
    have hkt : κ ≤ t ^ 2 :=
      (tongueRight_sq_ge_kappa hκ).trans
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_tongueRight hκ)) htc 2)
    have hv2 : tailSupTwo t κ = regimeTwoValue t κ := tailSupTwo_eq_binding ht hκ hkt hne
    rw [hv1, hv2]

/-- In the collapse region (`1 ≤ κ`, `1 ≤ t`, `tongueRight κ ≤ t`, `(t, κ) ≠ (1, 1)`), both
`tailSupOne t κ` and `tailSupTwo t κ` equal `regimeTwoValue t κ`. -/
theorem cor_collapse_eq_regimeTwoValue {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 1 ≤ t)
    (htc : tongueRight κ ≤ t) (hne : ¬(t = 1 ∧ κ = 1)) :
    tailSupOne t κ = regimeTwoValue t κ ∧ tailSupTwo t κ = regimeTwoValue t κ := by
  have hv1 := tailSupOne_eq_of_regimeII hκ (by linarith) htc hne
  exact ⟨hv1, ((cor_collapse_iff hκ ht).mpr ⟨htc, hne⟩).symm.trans hv1⟩

/-- For `1 ≤ κ` and `0 < t < 1`, collapse strictly fails: `tailSupOne t κ < tailSupTwo t κ`. -/
theorem tailSupOne_lt_tailSupTwo_of_lt_one {t κ : ℝ} (hκ : 1 ≤ κ) (ht0 : 0 < t) (ht1 : t < 1) :
    tailSupOne t κ < tailSupTwo t κ := by
  have hr3 : 3 < 2 * Real.sqrt 3 := by
    have : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hend : endpointValue κ < 1 := by
    rw [endpointValue_def]
    linarith [div_pos (by linarith : 0 < 2 * Real.sqrt 3 - 3) (by linarith : 0 < κ)]
  have hv1 : tailSupOne t κ < 1 :=
    (tailSupOne_antitone_left ht0.le κ).trans_lt
      ((tailSupOne_zero_le_endpointValue hκ).trans_lt hend)
  rw [tailSupTwo_eq_one_of_le_one hκ ht0 ht1.le]
  exact hv1

end Collapse

/-! ### Proof-degree phase transition (`thm:proofdegree`) -/

section ProofDegree

private lemma one_div_one_add_sq_le_bound_of_degree_two {t κ : ℝ} (ht : 0 < t)
    (c : OneSidedCert t κ) (hdeg : c.degree = 2) : 1 / (1 + t ^ 2) ≤ c.bound := by
  have hlam4 : c.lam4 = 0 := by
    rw [OneSidedCert.degree_def] at hdeg
    split_ifs at hdeg with h0
    · exact h0
    · omega
  let c' : OneSidedCert t (cantelliKurtosis t) :=
    { lam0 := c.lam0, lam1 := c.lam1, lam2 := c.lam2, lam4 := c.lam4,
      lam4_nonneg := c.lam4_nonneg, g1 := c.g1, g2 := c.g2, hg1 := c.hg1, hg2 := c.hg2,
      poly_eq_sq_add_sq := c.poly_eq_sq_add_sq, sigma0 := c.sigma0, sigma1 := c.sigma1,
      hsigma0 := c.hsigma0, hsigma1 := c.hsigma1, ray_eq := c.ray_eq }
  have hbound_eq : c'.bound = c.bound := by
    simp only [OneSidedCert.bound_def, c', hlam4, zero_mul, add_zero]
  have hμC : (cantelliExtremalMeasure 1 t).toProbabilityMeasure ∈
      boundedKurtosisClass (cantelliKurtosis t) :=
    boundedKurtosisEqClass_subset _ (cantelliExtremalMeasure_mem_boundedKurtosisEqClass ht)
  have hwd := lem_weak_duality_oneSided c' hμC
  rw [Measure.coe_toProbabilityMeasure, hbound_eq] at hwd
  exact le_of_eq_of_le (cantelliExtremalMeasure_real_Ici zero_le_one ht).symm hwd

/-- Off the Cantelli tongue (`κ < cantelliKurtosis t`), `tailSupOne t κ < 1 / (1 + t ^ 2)`
strictly. -/
theorem tailSupOne_lt_one_div_one_add_sq_of_lt_cantelliKurtosis {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t)
    (hkc : κ < cantelliKurtosis t) : tailSupOne t κ < 1 / (1 + t ^ 2) := by
  have hle : tailSupOne t κ ≤ 1 / (1 + t ^ 2) :=
    (regimeICert_bound t κ ht) ▸ tailSupOne_le_of_cert hκ (regimeICert t κ ht)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨μ, hμ, htail⟩ := exists_mem_boundedKurtosisClass_tailSupOne_eq (t := t) hκ
  rw [heq] at htail
  rcases mem_boundedKurtosisClass_iff.mp hμ with ⟨hLp, h1, h2, h4_le⟩
  have h4_eq :=
    (eq_cantelliExtremalMeasure_and_fourthMoment_of_measureReal_Ici_eq ht hLp h1 h2 htail).2
  linarith

/-- Off the Cantelli tongue (`1 ≤ κ`, `0 < t`, `κ < cantelliKurtosis t`), no degree-`2` certificate
attains `tailSupOne t κ`. -/
theorem not_hasExactCertOfDegree_two_of_lt_cantelliKurtosis {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t)
    (hkc : κ < cantelliKurtosis t) : ¬ HasExactCertOfDegree t κ 2 := by
  rintro ⟨c, hbound, hdeg⟩
  have h1 := one_div_one_add_sq_le_bound_of_degree_two ht c hdeg
  have h2 := tailSupOne_lt_one_div_one_add_sq_of_lt_cantelliKurtosis hκ ht hkc
  linarith

/-- On the closed Cantelli tongue (`1 ≤ κ`, `0 < t`, `cantelliKurtosis t ≤ κ`),
`proofDegree t κ = 2`. -/
theorem proofDegree_eq_two_of_cantelliKurtosis_le {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t)
    (hkc : cantelliKurtosis t ≤ κ) : proofDegree t κ = 2 := by
  rw [proofDegree_eq_two_iff]
  rcases (tongue_equiv ht hκ).mp hkc with ⟨hbt, htc⟩
  refine ⟨regimeICert t κ ht, ?_, regimeICert_degree t κ ht⟩
  rw [regimeICert_bound, tailSupOne_eq_of_regimeI hκ ht hbt htc]

/-- Off the Cantelli tongue (`1 ≤ κ`, `0 < t`, `κ < cantelliKurtosis t`), any exact certificate
forces `proofDegree t κ = 4`. -/
theorem proofDegree_eq_four_of_lt_cantelliKurtosis_of_exists_cert {t κ : ℝ} (hκ : 1 ≤ κ)
    (ht : 0 < t) (hkc : κ < cantelliKurtosis t)
    (hex : ∃ c : OneSidedCert t κ, c.bound = tailSupOne t κ) : proofDegree t κ = 4 := by
  rw [proofDegree_eq_four_iff]
  have hnot2 := not_hasExactCertOfDegree_two_of_lt_cantelliKurtosis hκ ht hkc
  refine ⟨hnot2, ?_⟩
  rcases hex with ⟨c, hbound⟩
  rcases c.degree_eq_two_or_four with h2 | h4
  · exact False.elim (hnot2 ⟨c, hbound, h2⟩)
  · exact ⟨c, hbound, h4⟩

/-- In the off-tongue part of Regime II (`1 ≤ κ`, `0 < t`, `κ < cantelliKurtosis t`,
`tongueRight κ ≤ t`, `(t, κ) ≠ (1, 1)`), `proofDegree t κ = 4`. -/
theorem proofDegree_eq_four_of_regimeII {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t)
    (hkc : κ < cantelliKurtosis t) (htc : tongueRight κ ≤ t) (hne : ¬(t = 1 ∧ κ = 1)) :
    proofDegree t κ = 4 :=
  proofDegree_eq_four_of_lt_cantelliKurtosis_of_exists_cert hκ ht hkc
    ⟨regimeIICert t κ hκ htc hne,
      (regimeIICert_bound t κ hκ htc hne).trans (tailSupOne_eq_of_regimeII hκ ht htc hne).symm⟩

/-- In the off-tongue part of Regime IIIa (`1 < κ ≤ plateauKappaMax`, `0 < t`,
`κ < cantelliKurtosis t`, `max (plateauLeft κ) 0 ≤ t ≤ tongueLeft κ`), `proofDegree t κ = 4`. -/
theorem proofDegree_eq_four_of_regimeIIIa {t κ : ℝ} (hκ1 : 1 < κ) (hκ2 : κ ≤ plateauKappaMax)
    (ht0 : 0 < t) (hkc : κ < cantelliKurtosis t) (htl : max (plateauLeft κ) 0 ≤ t)
    (htu : t ≤ tongueLeft κ) : proofDegree t κ = 4 :=
  proofDegree_eq_four_of_lt_cantelliKurtosis_of_exists_cert hκ1.le ht0 hkc
    ⟨regimeIIIaCert t κ hκ1 htl,
      (regimeIIIaCert_bound t κ hκ1 htl).trans
        (tailSupOne_eq_of_regimeIIIa hκ1 hκ2 ht0 htl htu).symm⟩

/-- At any off-tongue Regime IIIb parameter point (`1 ≤ κ`, `0 < t`, `κ < cantelliKurtosis t`)
admitting a solution to System `(S)`, `proofDegree t κ = 4`. -/
theorem proofDegree_eq_four_of_regimeIIIb {t κ w₀ w₁ w₂ k₂ lam₄ b c : ℝ} (hκ : 1 ≤ κ)
    (ht : 0 < t) (hkc : κ < cantelliKurtosis t)
    (hS : SystemSSolution t κ w₀ w₁ w₂ k₂ lam₄ b c) : proofDegree t κ = 4 := by
  rcases prop_IIIb hκ hS with ⟨⟨cert, hcb, _⟩, _, hv1, hmatch⟩
  exact proofDegree_eq_four_of_lt_cantelliKurtosis_of_exists_cert hκ ht hkc
    ⟨cert, hcb.trans (hmatch.symm.trans hv1.symm)⟩

/-- **Theorem (`thm:proofdegree`, proof-degree phase transition)**: for `1 ≤ κ` and `0 < t`,
`proofDegree t κ = 2` on the closed Cantelli tongue `cantelliKurtosis t ≤ κ`, and off the
tongue (`κ < cantelliKurtosis t`), no degree-`2` certificate attains `tailSupOne t κ` and
`proofDegree t κ = 4` whenever an exact certificate exists. -/
theorem thm_proofdegree {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t) :
    (cantelliKurtosis t ≤ κ → proofDegree t κ = 2) ∧
    (κ < cantelliKurtosis t → ¬ HasExactCertOfDegree t κ 2) ∧
    (κ < cantelliKurtosis t →
      (∃ c : OneSidedCert t κ, c.bound = tailSupOne t κ) → proofDegree t κ = 4) :=
  ⟨fun hkc ↦ proofDegree_eq_two_of_cantelliKurtosis_le hκ ht hkc,
   fun hkc ↦ not_hasExactCertOfDegree_two_of_lt_cantelliKurtosis hκ ht hkc,
   fun hkc hex ↦ proofDegree_eq_four_of_lt_cantelliKurtosis_of_exists_cert hκ ht hkc hex⟩

end ProofDegree

end Papers.arxiv_2607_05226
