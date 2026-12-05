module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishikesh Dutta, Roberto Minerva, Reza
   Farahbakhsh, Noel Crespi, "Information Density as a Quantitative Measure for AI-enabled
   Virtual Sensing: Feasibility and Limits", arXiv:2605.08180 (v1),
   https://arxiv.org/abs/2605.08180, DOI: https://doi.org/10.1109/TSUSC.2026.3688833. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Statistics.Dependence.Correlation

/-!
# Mutual Information Measure of Information Density (`arXiv:2605.08180v1`, Section 4)

Formalization of the Shannon mutual-information measure of Information Density from Section 4
(, Equations (15)–(20), Theorem 2, Corollary 2, and Table I) of Dutta, Minerva,
Farahbakhsh, and Crespi, *Information Density as a Quantitative Measure for AI-enabled Virtual
Sensing: Feasibility and Limits* (`arXiv:2605.08180v1`):

- **Discrete joint mutual information**: `marginalFst`, `marginalSnd`, `IsJointPMF`,
  `discreteJointMI`, `jointPMF`, and the exact bridge `discreteJointMI_eq_toReal_mutualInfo` to
  `InformationTheory.mutualInfo` and `InformationTheory.shannonEntropyReal`.
- **Statistical dependence and independence equivalence**: `discreteJointMI_nonneg`,
  `discreteJointMI_eq_zero_iff`, `sensorMutualInfo`, `sensorMutualInfo_nonneg`,
  `sensorMutualInfo_comm`, and `sensorMutualInfo_eq_zero_iff_indepFun`.
- **Non-linear dependence separation witness**: `exists_nonlinear_dependence_zero_cov_pos_mi`,
  proving that a quadratic functional coupling $Y = X^2$ on a symmetric three-point distribution
  has zero covariance and zero Pearson linear correlation while retaining strictly positive mutual
  information.
- **Sensor-ensemble mutual-information matrix, top-$k$ selection, and direct proportionality**:
  `sensorMutualInfoMatrix`, `avgMutualInfo`, `IsMaxAvgMISet`, `exists_isMaxAvgMISet`,
  `exists_isMaxAvgMISet_of_variables`, `miInfoDensity`, `miInfoDensity_strictMono`,
  `miInfoDensity_nonneg`, and `miInfoDensity_eq_zero_iff`.
- **Compiled-source discrepancy witness**: `errata_eq17_tail_slice_card_ne`.

## Main declarations

- `Papers.arxiv_2605_08180.marginalFst`
- `Papers.arxiv_2605_08180.marginalSnd`
- `Papers.arxiv_2605_08180.IsJointPMF`
- `Papers.arxiv_2605_08180.discreteJointMI`
- `Papers.arxiv_2605_08180.discreteJointMI_eq_toReal_mutualInfo`
- `Papers.arxiv_2605_08180.discreteJointMI_nonneg`
- `Papers.arxiv_2605_08180.discreteJointMI_eq_zero_iff`
- `Papers.arxiv_2605_08180.sensorMutualInfo`
- `Papers.arxiv_2605_08180.sensorMutualInfoMatrix`
- `Papers.arxiv_2605_08180.sensorMutualInfo_eq_zero_iff_indepFun`
- `Papers.arxiv_2605_08180.exists_nonlinear_dependence_zero_cov_pos_mi`
- `Papers.arxiv_2605_08180.IsMaxAvgMISet`
- `Papers.arxiv_2605_08180.exists_isMaxAvgMISet_of_variables`
- `Papers.arxiv_2605_08180.miInfoDensity`
- `Papers.arxiv_2605_08180.errata_eq17_tail_slice_card_ne`

## Source correspondence

Source file: `main_final_submission.tex` (`arXiv:2605.08180v1`):

- Equation (15) (, lines 788–791): `marginalFst`, `marginalSnd`,
  `discreteJointMI`, `discreteJointMI_eq_toReal_mutualInfo`.
- Equation (16) (line 797): `sensorMutualInfo`, `sensorMutualInfo_comm`, `sensorMutualInfoMatrix`.
- Equation (17) (, lines 807–812): `avgMutualInfo`, `IsMaxAvgMISet`,
  `exists_isMaxAvgMISet`, `exists_isMaxAvgMISet_of_variables`, `errata_eq17_tail_slice_card_ne`.
- Theorem 2 and Equations (18)–(19) (lines 817–843): `discreteJointMI_nonneg`,
  `discreteJointMI_eq_zero_iff`, `sensorMutualInfo_nonneg`, `sensorMutualInfo_eq_zero_iff_indepFun`.
- Corollary 2 (Equation (20), lines 845–850): `miInfoDensity`, `miInfoDensity_strictMono`,
  `miInfoDensity_nonneg`, `miInfoDensity_eq_zero_iff`.
- Comparison of Information Density Measures and Table I (, lines 862–885):
  `exists_nonlinear_dependence_zero_cov_pos_mi`.

## Formalization notes

- Equation (17) (, line 808) writes `argsort(...)_{[k:]}` for the top $k$
  sensors with the highest average mutual information, which drops the first $k$ elements and
  retains $|\tilde{\mathcal{S}}| - k$ elements rather than $k$ elements (`[-k:]` in ascending
  order); `IsMaxAvgMISet` selects a $k$-element subset maximizing total average mutual
  information (witnessed by `errata_eq17_tail_slice_card_ne`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_08180

/-! ### Discrete Joint Probability Tables and Mutual Information (Equation (15)) -/

section DiscreteMutualInformation

variable {α β : Type*}

/-- First marginal mass $p_X(x) = \sum_{y \in \beta} p(x, y)$ of a real-valued table on `α × β`. -/
def marginalFst [Fintype β] (p : α × β → ℝ) (x : α) : ℝ :=
  ∑ y : β, p (x, y)

/-- Definitional unfolding of `marginalFst`. -/
theorem marginalFst_def [Fintype β] (p : α × β → ℝ) (x : α) :
    marginalFst p x = ∑ y : β, p (x, y) :=
  rfl

/-- Pointwise evaluation of `marginalFst`. -/
@[simp, grind =]
theorem marginalFst_apply [Fintype β] (p : α × β → ℝ) (x : α) :
    marginalFst p x = ∑ y : β, p (x, y) :=
  rfl

/-- Second marginal mass $p_Y(y) = \sum_{x \in \alpha} p(x, y)$ of a table on `α × β`. -/
def marginalSnd [Fintype α] (p : α × β → ℝ) (y : β) : ℝ :=
  ∑ x : α, p (x, y)

/-- Definitional unfolding of `marginalSnd`. -/
theorem marginalSnd_def [Fintype α] (p : α × β → ℝ) (y : β) :
    marginalSnd p y = ∑ x : α, p (x, y) :=
  rfl

/-- Pointwise evaluation of `marginalSnd`. -/
@[simp, grind =]
theorem marginalSnd_apply [Fintype α] (p : α × β → ℝ) (y : β) :
    marginalSnd p y = ∑ x : α, p (x, y) :=
  rfl

/-- Predicate asserting that `p : α × β → ℝ` is a finite joint probability mass function:
nonnegative entries summing to `1`. -/
def IsJointPMF [Fintype α] [Fintype β] (p : α × β → ℝ) : Prop :=
  (∀ z : α × β, 0 ≤ p z) ∧ ∑ z : α × β, p z = 1

/-- Definitional unfolding of `IsJointPMF`. -/
theorem isJointPMF_def [Fintype α] [Fintype β] (p : α × β → ℝ) :
    IsJointPMF p ↔ (∀ z : α × β, 0 ≤ p z) ∧ ∑ z : α × β, p z = 1 :=
  Iff.rfl

/-- Discrete Shannon mutual information
$I(X; Y) = \sum_{x, y} p(x, y) \log \left(\frac{p(x, y)}{p_X(x) p_Y(y)}\right)$,
using Lean's natural logarithm (`Real.log 0 = 0`, so zero-probability cells contribute `0`). -/
noncomputable def discreteJointMI [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  ∑ x : α, ∑ y : β, p (x, y) * Real.log (p (x, y) / (marginalFst p x * marginalSnd p y))

/-- Definitional unfolding of `discreteJointMI`. -/
theorem discreteJointMI_def [Fintype α] [Fintype β] (p : α × β → ℝ) :
    discreteJointMI p =
      ∑ x : α, ∑ y : β, p (x, y) * Real.log (p (x, y) / (marginalFst p x * marginalSnd p y)) :=
  rfl

/-- Nonnegativity of `marginalFst` for a joint PMF. -/
theorem marginalFst_nonneg [Fintype α] [Fintype β] {p : α × β → ℝ} (hp : IsJointPMF p) (x : α) :
    0 ≤ marginalFst p x :=
  Finset.sum_nonneg fun y _ ↦ hp.1 (x, y)

/-- Nonnegativity of `marginalSnd` for a joint PMF. -/
theorem marginalSnd_nonneg [Fintype α] [Fintype β] {p : α × β → ℝ} (hp : IsJointPMF p) (y : β) :
    0 ≤ marginalSnd p y :=
  Finset.sum_nonneg fun x _ ↦ hp.1 (x, y)

/-- Each joint entry is bounded above by its first marginal. -/
theorem le_marginalFst [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp : IsJointPMF p) (x : α) (y : β) :
    p (x, y) ≤ marginalFst p x :=
  Finset.single_le_sum (fun y' _ ↦ hp.1 (x, y')) (Finset.mem_univ y)

/-- Each joint entry is bounded above by its second marginal. -/
theorem le_marginalSnd [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp : IsJointPMF p) (x : α) (y : β) :
    p (x, y) ≤ marginalSnd p y :=
  Finset.single_le_sum (fun x' _ ↦ hp.1 (x', y)) (Finset.mem_univ x)

/-- Bundled `PMF (α × β)` associated with a real-valued `IsJointPMF p`. -/
noncomputable def jointPMF [Fintype α] [Fintype β] (p : α × β → ℝ) (hp : IsJointPMF p) :
    PMF (α × β) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (p z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hp.1 z), hp.2, ENNReal.ofReal_one])

/-- Definitional unfolding of `jointPMF`. -/
theorem jointPMF_def [Fintype α] [Fintype β] (p : α × β → ℝ) (hp : IsJointPMF p) :
    jointPMF p hp =
      PMF.ofFintype (fun z ↦ ENNReal.ofReal (p z)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hp.1 z), hp.2, ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise evaluation of `jointPMF`. -/
@[simp, grind =]
theorem jointPMF_apply [Fintype α] [Fintype β] (p : α × β → ℝ) (hp : IsJointPMF p) (z : α × β) :
    jointPMF p hp z = ENNReal.ofReal (p z) :=
  rfl

private lemma toMeasure_jointPMF_real_singleton [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : α × β → ℝ) (hp : IsJointPMF p) (z : α × β) :
    (jointPMF p hp).toMeasure.real {z} = p z := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    jointPMF_apply, ENNReal.toReal_ofReal (hp.1 z)]

private lemma toMeasure_jointPMF_fst_real [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : α × β → ℝ) (hp : IsJointPMF p) (x : α) :
    (jointPMF p hp).toMeasure.fst.real {x} = marginalFst p x := by
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton x),
    show Prod.fst ⁻¹' ({x} : Set α) =
      ((({x} : Finset α) ×ˢ Finset.univ : Finset (α × β)) : Set (α × β)) by
      ext ⟨a, b⟩; simp [eq_comm],
    ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    Finset.sum_product, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact toMeasure_jointPMF_real_singleton p hp (x, y)

private lemma toMeasure_jointPMF_snd_real [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : α × β → ℝ) (hp : IsJointPMF p) (y : β) :
    (jointPMF p hp).toMeasure.snd.real {y} = marginalSnd p y := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
    show Prod.snd ⁻¹' ({y} : Set β) =
      (((Finset.univ : Finset α) ×ˢ ({y} : Finset β) : Finset (α × β)) : Set (α × β)) by
      ext ⟨a, b⟩; simp [eq_comm],
    ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    Finset.sum_product_right, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact toMeasure_jointPMF_real_singleton p hp (x, y)

/-- KL-divergence / Shannon-entropy bridge: on finite measurable singleton spaces,
`discreteJointMI p` equals `(InformationTheory.mutualInfo (jointPMF p hp).toMeasure).toReal`
and $H(\rho_X) + H(\rho_Y) - H(\rho)$. -/
theorem discreteJointMI_eq_toReal_mutualInfo [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : α × β → ℝ) (hp : IsJointPMF p) :
    discreteJointMI p = (InformationTheory.mutualInfo (jointPMF p hp).toMeasure).toReal := by
  let ρ := (jointPMF p hp).toMeasure
  rw [InformationTheory.toReal_mutualInfo_eq ρ,
    InformationTheory.shannonEntropyReal_def,
    InformationTheory.shannonEntropyReal_def,
    InformationTheory.shannonEntropyReal_def,
    Fintype.sum_prod_type, discreteJointMI_def]
  have hfst_sum : ∑ x : α, Real.negMulLog (ρ.fst.real {x}) =
      ∑ x : α, ∑ y : β, p (x, y) * (-Real.log (marginalFst p x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [toMeasure_jointPMF_fst_real p hp x, Real.negMulLog, ← Finset.sum_mul, ← marginalFst_def]
    ring
  have hsnd_sum : ∑ y : β, Real.negMulLog (ρ.snd.real {y}) =
      ∑ x : α, ∑ y : β, p (x, y) * (-Real.log (marginalSnd p y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [toMeasure_jointPMF_snd_real p hp y, Real.negMulLog, ← Finset.sum_mul, ← marginalSnd_def]
    ring
  have hjoint_sum : ∑ x : α, ∑ y : β, Real.negMulLog (ρ.real {(x, y)}) =
      ∑ x : α, ∑ y : β, Real.negMulLog (p (x, y)) := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [toMeasure_jointPMF_real_singleton p hp (x, y)]
  rw [hfst_sum, hsnd_sum, hjoint_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : p (x, y) = 0
  · simp [hxy]
  · have hxy_pos : 0 < p (x, y) := lt_of_le_of_ne (hp.1 (x, y)) (Ne.symm hxy)
    have hfx_pos : 0 < marginalFst p x := lt_of_lt_of_le hxy_pos (le_marginalFst hp x y)
    have hfy_pos : 0 < marginalSnd p y := lt_of_lt_of_le hxy_pos (le_marginalSnd hp x y)
    rw [Real.log_div hxy (mul_pos hfx_pos hfy_pos).ne',
      Real.log_mul hfx_pos.ne' hfy_pos.ne', Real.negMulLog]
    ring

/-- Non-negativity of discrete mutual information: for any finite joint PMF `p`,
$I(X; Y) \ge 0$. -/
theorem discreteJointMI_nonneg [Fintype α] [Fintype β] {p : α × β → ℝ} (hp : IsJointPMF p) :
    0 ≤ discreteJointMI p := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [discreteJointMI_eq_toReal_mutualInfo p hp]
  exact ENNReal.toReal_nonneg

/-- Statistical independence equivalence for discrete PMFs: for any finite joint PMF `p`,
$I(X; Y) = 0$ if and only if $p(x, y) = p_X(x) p_Y(y)$ for all $(x, y)$. -/
theorem discreteJointMI_eq_zero_iff [Fintype α] [Fintype β] {p : α × β → ℝ} (hp : IsJointPMF p) :
    discreteJointMI p = 0 ↔ ∀ x : α, ∀ y : β, p (x, y) = marginalFst p x * marginalSnd p y := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let ρ := (jointPMF p hp).toMeasure
  have hfin : InformationTheory.mutualInfo ρ ≠ ∞ :=
    InformationTheory.mutualInfo_ne_top_of_fintype ρ
  rw [discreteJointMI_eq_toReal_mutualInfo p hp, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    InformationTheory.mutualInfo_eq_zero_iff]
  constructor
  · intro hprod x y
    have hsing := congrArg (fun μ : Measure (α × β) ↦ μ.real {(x, y)}) hprod
    rw [toMeasure_jointPMF_real_singleton p hp (x, y), Measure.real,
      ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real, ← Measure.real,
      toMeasure_jointPMF_fst_real p hp x, toMeasure_jointPMF_snd_real p hp y] at hsing
    exact hsing
  · intro hfac
    refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
    have hsing_eq : ρ.real {(x, y)} = (ρ.fst.prod ρ.snd).real {(x, y)} := by
      rw [toMeasure_jointPMF_real_singleton p hp (x, y), Measure.real,
        ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real, ← Measure.real,
        toMeasure_jointPMF_fst_real p hp x, toMeasure_jointPMF_snd_real p hp y, hfac x y]
    have hfin₁ : ρ {(x, y)} ≠ ⊤ := measure_ne_top _ _
    have hfin₂ : (ρ.fst.prod ρ.snd) {(x, y)} ≠ ⊤ := measure_ne_top _ _
    exact (ENNReal.toReal_eq_toReal_iff' hfin₁ hfin₂).mp hsing_eq

end DiscreteMutualInformation

/-! ### Random-Variable Mutual Information and Non-Linear Dependence Witness -/

section RandomVariableMutualInformation

/-- Real-valued mutual information $\gamma_{(m,n)} \equiv I_P(X_m; X_n)$ between two sensor
random variables $X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ under probability measure
$P$. -/
noncomputable def sensorMutualInfo {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  (InformationTheory.mutualInfoRV X Y P).toReal

/-- Definitional unfolding of `sensorMutualInfo`. -/
theorem sensorMutualInfo_def {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    sensorMutualInfo X Y P = (InformationTheory.mutualInfoRV X Y P).toReal :=
  rfl

/-- Nonnegativity of `sensorMutualInfo`. -/
theorem sensorMutualInfo_nonneg {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    0 ≤ sensorMutualInfo X Y P :=
  ENNReal.toReal_nonneg

/-- Symmetry $I_P(X; Y) = I_P(Y; X)$ for almost-everywhere measurable sensor observables. -/
theorem sensorMutualInfo_comm {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    sensorMutualInfo X Y P = sensorMutualInfo Y X P := by
  rw [sensorMutualInfo_def, sensorMutualInfo_def, InformationTheory.mutualInfoRV_comm hX hY]

/-- Random-variable independence equivalence: for discrete sensor observables
$X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ on finite singleton spaces,
$I_P(X; Y) = 0$ if and only if $X \perp_P Y$. -/
theorem sensorMutualInfo_eq_zero_iff_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    sensorMutualInfo X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  have hfin : InformationTheory.mutualInfoRV X Y P ≠ ∞ :=
    InformationTheory.mutualInfoRV_ne_top_of_fintype X Y P
  rw [sensorMutualInfo_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX hY]

/-- Non-linear statistical dependence witness: on a symmetric three-point sample space (`Fin 3`)
with uniform probability measure, $X \in \{-1, 0, 1\}$ and $Y = X^2$ have zero covariance and
zero Pearson linear correlation, yet are statistically dependent and have strictly positive
mutual information $I_P(X; Y) > 0$. -/
theorem exists_nonlinear_dependence_zero_cov_pos_mi :
    ∃ (P : Measure (Fin 3)) (X Y : Fin 3 → ℝ),
      IsProbabilityMeasure P ∧
      Measurable X ∧ Measurable Y ∧
      ProbabilityTheory.covariance X Y P = 0 ∧
      ProbabilityTheory.pearsonCorr X Y P = 0 ∧
      ¬ (X ⟂ᵢ[P] Y) ∧
      0 < sensorMutualInfo X Y P := by
  let P : Measure (Fin 3) := (PMF.uniformFintype (Fin 3)).toMeasure
  let X : Fin 3 → ℝ := fun ω ↦ (ω.1 : ℝ) - 1
  let Y : Fin 3 → ℝ := fun ω ↦ (X ω) ^ 2
  have hX : Measurable X := Measurable.of_discrete
  have hY : Measurable Y := Measurable.of_discrete
  have hP_sing : ∀ ω : Fin 3, P.real {ω} = (1 / 3 : ℝ) := fun ω ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  have hEX : ∫ ω : Fin 3, X ω ∂P = 0 := by
    rw [integral_fintype]
    · simp only [Fin.sum_univ_three, smul_eq_mul, hP_sing, X]
      norm_num
    · exact Integrable.of_finite
  have hcov : ProbabilityTheory.covariance X Y P = 0 := by
    rw [ProbabilityTheory.covariance, hEX, integral_fintype]
    · simp [sub_zero, Fin.sum_univ_three, smul_eq_mul, hP_sing, Y, X]
      ring
    · exact Integrable.of_finite
  have hcorr : ProbabilityTheory.pearsonCorr X Y P = 0 := by
    rw [ProbabilityTheory.pearsonCorr_def, hcov, zero_div]
  let Xd : Fin 3 → Fin 3 := id
  let Yd : Fin 3 → Fin 2 := fun ω ↦ if ω = 1 then 0 else 1
  have hXd : Measurable Xd := Measurable.of_discrete
  have hYd : Measurable Yd := Measurable.of_discrete
  have hnot_indep_disc : ¬ (Xd ⟂ᵢ[P] Yd) := by
    intro hindep
    have heq := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
      {1} {1} (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hinter : Xd ⁻¹' ({1} : Set (Fin 3)) ∩ Yd ⁻¹' ({1} : Set (Fin 2)) = ∅ := by
      ext ω
      simp [Xd, Yd]
    have hpreX : Xd ⁻¹' ({1} : Set (Fin 3)) = {1} := by ext ω; simp [Xd]
    have hsubY : ({0} : Set (Fin 3)) ⊆ Yd ⁻¹' ({1} : Set (Fin 2)) := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      subst hω
      simp [Yd]
    rw [hinter, measure_empty, hpreX] at heq
    have hpx : P {1} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1),
        PMF.uniformFintype_apply, Fintype.card_fin]
      simp
    have hpy : P (Yd ⁻¹' ({1} : Set (Fin 2))) ≠ 0 := by
      intro h0
      have h0' : P {0} = 0 := measure_mono_null hsubY h0
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
        PMF.uniformFintype_apply, Fintype.card_fin] at h0'
      simp at h0'
    exact mul_ne_zero hpx hpy heq.symm
  have hnot_indep_real : ¬ (X ⟂ᵢ[P] Y) := by
    intro hindep
    apply hnot_indep_disc
    let f : ℝ → Fin 3 := fun r ↦ if r = -1 then 0 else if r = 0 then 1 else 2
    let g : ℝ → Fin 2 := fun r ↦ if r = 0 then 0 else 1
    have hf : Measurable f :=
      Measurable.ite (measurableSet_singleton (-1)) measurable_const
        (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
    have hg : Measurable g :=
      Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
    have hcomp := hindep.comp hf hg
    have hfX : f ∘ X = Xd := by
      ext ω
      fin_cases ω <;> simp [f, X, Xd]; norm_num
    have hgY : g ∘ Y = Yd := by
      ext ω
      fin_cases ω <;> simp [g, Y, X, Yd]; norm_num
    rwa [hfX, hgY] at hcomp
  have hmi_pos : 0 < sensorMutualInfo X Y P := by
    refine lt_of_le_of_ne (sensorMutualInfo_nonneg X Y P) (Ne.symm fun h0 ↦ ?_)
    have hfin : InformationTheory.mutualInfoRV X Y P ≠ ∞ := by
      rw [InformationTheory.mutualInfoRV_def]
      have hle : InformationTheory.mutualInfo (P.map fun ω ↦ (X ω, Y ω)) ≤
          InformationTheory.mutualInfo (P.map fun ω ↦ (Xd ω, Yd ω)) := by
        let φ : Fin 3 × Fin 2 → ℝ × ℝ := fun z ↦ (X z.1, if z.2 = 0 then 0 else 1)
        have hmap : (P.map fun ω ↦ (X ω, Y ω)) =
            (P.map fun ω ↦ (Xd ω, Yd ω)).map φ := by
          rw [Measure.map_map (Measurable.of_discrete) (hXd.prodMk hYd)]
          refine Measure.map_congr (Filter.Eventually.of_forall fun ω ↦ ?_)
          fin_cases ω <;> simp [φ, X, Y, Xd, Yd]; norm_num
        rw [hmap]
        exact InformationTheory.mutualInfo_map_prodMap_le _
          (Measurable.of_discrete : Measurable fun a : Fin 3 ↦ X a)
          (Measurable.of_discrete : Measurable fun b : Fin 2 ↦ (if b = 0 then (0 : ℝ) else 1))
      have hfin_d : InformationTheory.mutualInfo (P.map fun ω ↦ (Xd ω, Yd ω)) ≠ ∞ := by
        simpa only [InformationTheory.mutualInfoRV_def] using
          InformationTheory.mutualInfoRV_ne_top_of_fintype Xd Yd P
      exact ne_top_of_le_ne_top hfin_d hle
    rw [sensorMutualInfo_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
      InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX.aemeasurable hY.aemeasurable] at h0
    exact hnot_indep_real h0
  exact ⟨P, X, Y, inferInstance, hX, hY, hcov, hcorr, hnot_indep_real, hmi_pos⟩

end RandomVariableMutualInformation

/-! ### Sensor-Ensemble Mutual-Information Matrix, Top-k Selection, and Proportionality -/

section MIRankingAndCorollary

/-- Pairwise mutual-information matrix $\Gamma_{m,n} = I_P(X_m; X_n)$ of an `N`-sensor family
of random variables `X : Fin N → Ω → α` under probability measure `P`. -/
noncomputable def sensorMutualInfoMatrix {N : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (X : Fin N → Ω → α) (P : Measure Ω) (m n : Fin N) : ℝ :=
  sensorMutualInfo (X m) (X n) P

/-- Definitional unfolding of `sensorMutualInfoMatrix`. -/
theorem sensorMutualInfoMatrix_def {N : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (X : Fin N → Ω → α) (P : Measure Ω) (m n : Fin N) :
    sensorMutualInfoMatrix X P m n = sensorMutualInfo (X m) (X n) P :=
  rfl

/-- Symmetry of `sensorMutualInfoMatrix` for almost-everywhere measurable sensor streams. -/
theorem sensorMutualInfoMatrix_comm {N : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : Fin N → Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ m : Fin N, AEMeasurable (X m) P) (m n : Fin N) :
    sensorMutualInfoMatrix X P m n = sensorMutualInfoMatrix X P n m :=
  sensorMutualInfo_comm (hX m) (hX n)

/-- Average pairwise mutual information $\bar{\gamma}_m = \frac{1}{N - 1} \sum_{n \neq m}
\gamma_{(m,n)}$ of sensor `m` across an `N`-sensor network. -/
noncomputable def avgMutualInfo {N : ℕ} (Γ : Fin N → Fin N → ℝ) (m : Fin N) : ℝ :=
  (∑ n ∈ Finset.univ.erase m, Γ m n) / (((N - 1 : ℕ) : ℝ))

/-- Definitional unfolding of `avgMutualInfo`. -/
theorem avgMutualInfo_def {N : ℕ} (Γ : Fin N → Fin N → ℝ) (m : Fin N) :
    avgMutualInfo Γ m = (∑ n ∈ Finset.univ.erase m, Γ m n) / (((N - 1 : ℕ) : ℝ)) :=
  rfl

/-- Optimal $k$-sensor subset $\mathcal{S}_{\text{opt}}^k$ under the Mutual Information criterion:
a subset of cardinality `k` maximizing the sum of average pairwise mutual information values. -/
def IsMaxAvgMISet {N : ℕ} (Γ : Fin N → Fin N → ℝ) (k : ℕ) (S : Finset (Fin N)) : Prop :=
  S.card = k ∧
    ∀ S' : Finset (Fin N), S'.card = k →
      ∑ m ∈ S', avgMutualInfo Γ m ≤ ∑ m ∈ S, avgMutualInfo Γ m

/-- Definitional unfolding of `IsMaxAvgMISet`. -/
theorem isMaxAvgMISet_def {N : ℕ} (Γ : Fin N → Fin N → ℝ) (k : ℕ) (S : Finset (Fin N)) :
    IsMaxAvgMISet Γ k S ↔
      S.card = k ∧
        ∀ S' : Finset (Fin N), S'.card = k →
          ∑ m ∈ S', avgMutualInfo Γ m ≤ ∑ m ∈ S, avgMutualInfo Γ m :=
  Iff.rfl

/-- For every `k ≤ N`, there exists an optimal `k`-sensor subset `S` maximizing total average
mutual information. -/
theorem exists_isMaxAvgMISet {N : ℕ} (Γ : Fin N → Fin N → ℝ) {k : ℕ} (hk : k ≤ N) :
    ∃ S : Finset (Fin N), IsMaxAvgMISet Γ k S := by
  let pset := Finset.powersetCard k (Finset.univ : Finset (Fin N))
  have hne : pset.Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨S, hmem, hmax⟩ :=
    Finset.exists_max_image pset (fun T ↦ ∑ m ∈ T, avgMutualInfo Γ m) hne
  refine ⟨S, (Finset.mem_powersetCard.mp hmem).2, fun S' hS' ↦ ?_⟩
  exact hmax S' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S', hS'⟩)

/-- For any `N`-sensor family of observables `X : Fin N → Ω → α` and `k ≤ N`, there exists an
optimal `k`-sensor subset `Sopt` maximizing total average pairwise mutual information under
`sensorMutualInfoMatrix X P`. -/
theorem exists_isMaxAvgMISet_of_variables {N : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (X : Fin N → Ω → α) (P : Measure Ω) {k : ℕ} (hk : k ≤ N) :
    ∃ Sopt : Finset (Fin N), IsMaxAvgMISet (sensorMutualInfoMatrix X P) k Sopt :=
  exists_isMaxAvgMISet (sensorMutualInfoMatrix X P) hk

/-- Mutual-information Information Density $ID_{\text{MI}} = c \cdot \bar{\gamma}$ directly
proportional to average mutual information. -/
def miInfoDensity (c γBar : ℝ) : ℝ :=
  c * γBar

/-- Definitional unfolding of `miInfoDensity`. -/
theorem miInfoDensity_def (c γBar : ℝ) :
    miInfoDensity c γBar = c * γBar :=
  rfl

/-- For any positive proportionality constant `c > 0`, `miInfoDensity c` is strictly monotone:
higher average mutual information yields strictly higher Information Density. -/
theorem miInfoDensity_strictMono {c : ℝ} (hc : 0 < c) :
    StrictMono (miInfoDensity c) :=
  fun _ _ hlt ↦ mul_lt_mul_of_pos_left hlt hc

/-- Nonnegativity of `miInfoDensity c γBar` when `0 ≤ c` and `0 ≤ γBar`. -/
theorem miInfoDensity_nonneg {c γBar : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γBar) :
    0 ≤ miInfoDensity c γBar :=
  mul_nonneg hc hγ

/-- For `c > 0`, `miInfoDensity c γBar = 0` if and only if `γBar = 0`. -/
theorem miInfoDensity_eq_zero_iff {c γBar : ℝ} (hc : 0 < c) :
    miInfoDensity c γBar = 0 ↔ γBar = 0 := by
  rw [miInfoDensity_def, mul_eq_zero, or_iff_right hc.ne']

/-- Discrepancy witness for the ascending-tail array slice in top-$k$ mutual-information ranking:
for $N = 3$ sensors with strictly ascending scores `score = ![10, 20, 30]` (whose ascending
`argsort` is `[0, 1, 2]`) and $k = 1$, the tail slice `{i : Fin 3 | 1 ≤ i.1}` (`argsort(score)[1:]`)
has cardinality $N - k = 2 \neq 1$, whereas `{2}` is the unique cardinality-`1` subset maximizing
average mutual information. -/
theorem errata_eq17_tail_slice_card_ne :
    let score : Fin 3 → ℝ := ![10, 20, 30]
    let tailSlice : Finset (Fin 3) := Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ i.1)
    StrictMono score ∧
      tailSlice.card = 2 ∧
      tailSlice.card ≠ 1 ∧
      ∀ S' : Finset (Fin 3), S'.card = 1 →
        ∑ m ∈ S', score m ≤ ∑ m ∈ ({2} : Finset (Fin 3)), score m := by
  dsimp only
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num,
    by decide, by decide, fun S' hS' ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hS'
  fin_cases m <;> norm_num

end MIRankingAndCorollary

end Papers.arxiv_2605_08180
