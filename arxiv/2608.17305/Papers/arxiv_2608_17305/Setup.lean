module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, and Bella Bose,
"Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis",
arXiv:2608.17305 (v1), https://arxiv.org/abs/2608.17305v1. Original paper copyright (c) 2026
Hassan Tavakoli, Thinh Nguyen, and Bella Bose, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import PaperLib.InformationTheory.ChannelCapacity.Converse
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.Probability.Concentration.EmpiricalPMF
public import TauCeti.Analysis.SpecialFunctions.Log.MulLog
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Chi-Squared Geometry for Discrete Memoryless Channels: Setup and Classical Identities

Formalization of Section II and Section II.A of
Tavakoli, Nguyen, and Bose, *"Chi-Squared Geometry for Robust Finite-Blocklength Information and
Dispersion Analysis"* (`arXiv:2608.17305v1`):

1. **Column statistics, centered relative deviations, moments, and chi-squared mutual information**:
   `colVar`, `colRelDev`, `colRelMoment`, `chiSqMutualInfo`, and their moment/double-sum
   identities.
2. **Pointwise concentration parameter**: `concParam` and centered-moment
   comparison bounds for $m_{2,y}$, $m_{3,y}$, and $m_{4,y}$.
3. **Information density, posterior statistics, nat mutual information, and channel dispersion**:
   `natInfoDensity`, `posteriorWeight`, `posteriorPMF`, `colMean`, `colInfoVar`, `natMutualInfo`,
   `channelDispersion`, `colJensenGap`, `colTV`, KL bridge `colMean_eq_toReal_klDiv`, and vanishing
   on fully noisy channels.
4. **Column-wise Jensen-gap decomposition and Pinsker lower bound**: Proposition 1 and
Proposition 2.

## Main declarations

- `Papers.arxiv_2608_17305.colVar`, `Papers.arxiv_2608_17305.colVar_eq_pmfVar`,
  `Papers.arxiv_2608_17305.colRelDev`, `Papers.arxiv_2608_17305.colRelMoment`,
  `Papers.arxiv_2608_17305.chiSqMutualInfo`, `Papers.arxiv_2608_17305.concParam`,
  `Papers.arxiv_2608_17305.concParam_eq_zero_iff`.
- `Papers.arxiv_2608_17305.natInfoDensity`, `Papers.arxiv_2608_17305.posteriorWeight`,
  `Papers.arxiv_2608_17305.posteriorPMF`, `Papers.arxiv_2608_17305.colMean`,
  `Papers.arxiv_2608_17305.colInfoVar`, `Papers.arxiv_2608_17305.natMutualInfo`,
  `Papers.arxiv_2608_17305.natMutualInfo_eq_pmfExpect_channelJointPMF`,
  `Papers.arxiv_2608_17305.channelDispersion`,
  `Papers.arxiv_2608_17305.channelDispersion_eq_pmfVar_channelJointPMF`,
  `Papers.arxiv_2608_17305.colJensenGap`, `Papers.arxiv_2608_17305.colTV`,
  `Papers.arxiv_2608_17305.colTV_eq_half_pmfL1Dist`.
- `Papers.arxiv_2608_17305.natMutualInfo_eq_sum_colJensenGap`,
  `Papers.arxiv_2608_17305.natMutualInfo_eq_sum_mul_colMean`,
  `Papers.arxiv_2608_17305.natMutualInfo_eq_sum_mul_toReal_klDiv`,
  `Papers.arxiv_2608_17305.two_mul_colTV_sq_le_colMean`,
  `Papers.arxiv_2608_17305.two_mul_sum_colTV_sq_le_natMutualInfo`.

## Source correspondence

In `CameraReadyJG.tex`:
- Section II:
  - `\label{def:col}`: `colVar`, `colVar_def`, `colVar_nonneg`, `colVar_eq_sum_sq_sub_sq`,
    `colVar_eq_pmfVar`.
  - `\label{def:centeredmoments}`: `colRelDev`, `colRelDev_def`, `colRelMoment`, `colRelMoment_def`,
    `colRelMoment_zero`, `colRelMoment_one`, `colRelMoment_two`, `colRelMoment_two_nonneg`,
    `chiSqMutualInfo_eq_sum_colRelMoment_two`.
  - `\label{def:eta}`: `concParam`, `concParam_def`, `concParam_nonneg`,
    `abs_colRelDev_le_concParam`, `concParam_le_iff`, `exists_abs_colRelDev_eq_concParam`,
    `colRelMoment_two_le_sq_of_abs_colRelDev_le`, `abs_colRelMoment_three_le_mul_colRelMoment_two`,
    `colRelMoment_four_le_sq_mul_colRelMoment_two`, `concParam_eq_zero_of_eq_channelOutputPMF`,
    `concParam_eq_zero_iff`, `natMutualInfo_eq_zero_of_eq_channelOutputPMF`,
    `channelDispersion_eq_zero_of_eq_channelOutputPMF`,
    `chiSqMutualInfo_eq_zero_of_eq_channelOutputPMF`.
  - `\label{def:density}`: `natInfoDensity`, `natInfoDensity_def`, `posteriorWeight`,
    `posteriorWeight_def`, `posteriorPMF`, `posteriorPMF_def`, `colMean`, `colMean_def`,
    `colInfoVar`, `colInfoVar_def`, `colInfoVar_nonneg`.
  - `\label{def:dispersion}`: `natMutualInfo`, `natMutualInfo_def`,
    `natMutualInfo_eq_pmfExpect_channelJointPMF`, `channelDispersion`, `channelDispersion_def`,
    `channelDispersion_nonneg`, `channelDispersion_eq_secondMoment_sub_sq`,
    `channelDispersion_eq_pmfVar_channelJointPMF`.
  - `\label{rem:kl}`: `colMean_eq_toReal_klDiv`, `colMean_nonneg`.
  - `\label{def:JG}`: `colJensenGap`, `colJensenGap_def`, `colJensenGap_nonneg`,
    `colJensenGap_eq_mul_colMean`, `colTV`, `colTV_def`, `colTV_nonneg`,
    `colTV_eq_half_pmfL1Dist`.
  - `\label{def:chi2}`, `\label{eq:chi2}`: `chiSqMutualInfo`, `chiSqMutualInfo_def`,
    `chiSqMutualInfo_nonneg`, `chiSqMutualInfo_eq_sum_sq_div_sub_one`.
- Section II.A:
  - `\label{thm:decomp}`, `\label{eq:decomp}`: `natMutualInfo_eq_sum_colJensenGap`,
    `natMutualInfo_eq_sum_mul_colMean`, `natMutualInfo_eq_sum_mul_toReal_klDiv`.
  - `\label{thm:lb}`: `two_mul_colTV_sq_le_colMean`, `two_mul_sum_colTV_sq_le_natMutualInfo`.

## Formalization Notes

- None in the scope of this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2608_17305

/-! ### 1. Column statistics, centered deviations, moments, and chi-squared mutual information -/

section ColumnStatistics

variable {X Y : Type*}

/-- Column variance $V_y = \sum_{x \in X} p(x)(W(y \mid x) - (p W)(y))^2$. -/
def colVar [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) : ℝ :=
  ∑ x : X, (p x).toReal * ((W x y).toReal - (channelOutputPMF p W y).toReal) ^ 2

lemma colVar_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colVar p W y =
      ∑ x : X, (p x).toReal * ((W x y).toReal - (channelOutputPMF p W y).toReal) ^ 2 := rfl

/-- Column variance `colVar p W y` is nonnegative. -/
theorem colVar_nonneg [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ colVar p W y :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Second-moment expansion $V_y = \sum_{x \in X} p(x) W(y \mid x)^2 - (p W)(y)^2$. -/
theorem colVar_eq_sum_sq_sub_sq [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colVar p W y =
      (∑ x : X, (p x).toReal * (W x y).toReal ^ 2) - (channelOutputPMF p W y).toReal ^ 2 := by
  have hexp : ∀ x : X,
      (p x).toReal * ((W x y).toReal - (channelOutputPMF p W y).toReal) ^ 2 =
        (p x).toReal * (W x y).toReal ^ 2 -
          2 * (channelOutputPMF p W y).toReal * ((p x).toReal * (W x y).toReal) +
          (p x).toReal * (channelOutputPMF p W y).toReal ^ 2 := fun x ↦ by ring
  rw [colVar_def]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← toReal_channelOutputPMF_apply, p.sum_toReal_eq_one]
  ring

/-- Column variance `colVar p W y` equals `ProbabilityTheory.pmfVar p (fun x ↦ (W x y).toReal)`. -/
theorem colVar_eq_pmfVar [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colVar p W y = pmfVar p (fun x ↦ (W x y).toReal) := by
  rw [colVar_def, pmfVar_apply, pmfExpect_apply, ← toReal_channelOutputPMF_apply]

/-- Centered relative deviation $\delta_{x,y} = (W(y \mid x) - (p W)(y)) / (p W)(y)$. -/
def colRelDev (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) : ℝ :=
  ((W x y).toReal - (channelOutputPMF p W y).toReal) / (channelOutputPMF p W y).toReal

lemma colRelDev_def (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) :
    colRelDev p W x y =
      ((W x y).toReal - (channelOutputPMF p W y).toReal) / (channelOutputPMF p W y).toReal := rfl

/-- When `channelOutputPMF p W y ≠ 0`,
`1 + colRelDev p W x y = (W x y).toReal / (channelOutputPMF p W y).toReal`. -/
theorem one_add_colRelDev (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    1 + colRelDev p W x y = (W x y).toReal / (channelOutputPMF p W y).toReal := by
  have hs : (channelOutputPMF p W y).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hy, (channelOutputPMF p W).apply_ne_top y⟩
  rw [colRelDev_def]
  field_simp [hs]
  ring

/-- Centered $k$-th relative moment $m_{k,y} = \sum_{x \in X} p(x) \delta_{x,y}^k$. -/
def colRelMoment [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (k : ℕ) (y : Y) : ℝ :=
  ∑ x : X, (p x).toReal * (colRelDev p W x y) ^ k

lemma colRelMoment_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (k : ℕ) (y : Y) :
    colRelMoment p W k y = ∑ x : X, (p x).toReal * (colRelDev p W x y) ^ k := rfl

@[simp, grind =]
theorem colRelMoment_zero [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colRelMoment p W 0 y = 1 := by
  simp [colRelMoment_def]

@[simp, grind =]
theorem colRelMoment_one [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colRelMoment p W 1 y = 0 := by
  rw [colRelMoment_def]
  have hterm : ∀ x : X, (p x).toReal * (colRelDev p W x y) ^ 1 =
      ((p x).toReal * (W x y).toReal - (p x).toReal * (channelOutputPMF p W y).toReal) /
        (channelOutputPMF p W y).toReal := fun x ↦ by
    rw [pow_one, colRelDev_def]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, ← toReal_channelOutputPMF_apply,
    sub_self, zero_div]

/-- Second centered relative moment $m_{2,y} = V_y / (p W)(y)^2$. -/
theorem colRelMoment_two [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colRelMoment p W 2 y = colVar p W y / (channelOutputPMF p W y).toReal ^ 2 := by
  rw [colRelMoment_def, colVar_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [colRelDev_def, div_pow, mul_div_assoc]

/-- Nonnegativity of `colRelMoment p W 2 y`. -/
theorem colRelMoment_two_nonneg [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ colRelMoment p W 2 y :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- If `|colRelDev p W x y| ≤ η` for all `x : X`, then `colRelMoment p W 2 y ≤ η ^ 2`. -/
theorem colRelMoment_two_le_sq_of_abs_colRelDev_le [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) {η : ℝ} (h : ∀ x : X, |colRelDev p W x y| ≤ η) :
    colRelMoment p W 2 y ≤ η ^ 2 := by
  rw [colRelMoment_def]
  calc ∑ x : X, (p x).toReal * (colRelDev p W x y) ^ 2
      ≤ ∑ x : X, (p x).toReal * η ^ 2 := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← sq_abs (colRelDev p W x y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    _ = η ^ 2 := by rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

/-- If `|colRelDev p W x y| ≤ η` for all `x : X`, then
`|colRelMoment p W 3 y| ≤ η * colRelMoment p W 2 y`. -/
theorem abs_colRelMoment_three_le_mul_colRelMoment_two [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) {η : ℝ} (h : ∀ x : X, |colRelDev p W x y| ≤ η) :
    |colRelMoment p W 3 y| ≤ η * colRelMoment p W 2 y := by
  rw [colRelMoment_def, colRelMoment_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_pow,
    show |colRelDev p W x y| ^ 3 = |colRelDev p W x y| * (colRelDev p W x y) ^ 2 by
      rw [pow_succ', sq_abs],
    ← mul_left_comm (p x).toReal η]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)) ENNReal.toReal_nonneg

/-- If `|colRelDev p W x y| ≤ η` for all `x : X`, then
`colRelMoment p W 4 y ≤ η ^ 2 * colRelMoment p W 2 y`. -/
theorem colRelMoment_four_le_sq_mul_colRelMoment_two [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) {η : ℝ} (h : ∀ x : X, |colRelDev p W x y| ≤ η) :
    colRelMoment p W 4 y ≤ η ^ 2 * colRelMoment p W 2 y := by
  rw [colRelMoment_def, colRelMoment_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_left_comm (p x).toReal (η ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hsq : (colRelDev p W x y) ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs (colRelDev p W x y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2
  calc (colRelDev p W x y) ^ 4
      = (colRelDev p W x y) ^ 2 * (colRelDev p W x y) ^ 2 := by ring
    _ ≤ η ^ 2 * (colRelDev p W x y) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Chi-squared mutual information $\chi^2(X; Y) = \sum_{y \in Y} V_y / (p W)(y)$. -/
def chiSqMutualInfo [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ y : Y, colVar p W y / (channelOutputPMF p W y).toReal

lemma chiSqMutualInfo_def [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    chiSqMutualInfo p W = ∑ y : Y, colVar p W y / (channelOutputPMF p W y).toReal := rfl

/-- Chi-squared mutual information is nonnegative. -/
theorem chiSqMutualInfo_nonneg [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ chiSqMutualInfo p W :=
  Finset.sum_nonneg fun y _ ↦ div_nonneg (colVar_nonneg p W y) ENNReal.toReal_nonneg

/-- Moment representation $\chi^2(X; Y) = \sum_{y \in Y} (p W)(y) m_{2,y}$. -/
theorem chiSqMutualInfo_eq_sum_colRelMoment_two [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    chiSqMutualInfo p W =
      ∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 2 y := by
  rw [chiSqMutualInfo_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [colRelMoment_two]
  by_cases hs : (channelOutputPMF p W y).toReal = 0
  · simp [hs]
  · field_simp [hs]

/-- Double-sum formula $\chi^2(X; Y) = \sum_{x,y} p(x) W(y \mid x)^2 / (p W)(y) - 1$ when
every output has positive marginal probability. -/
theorem chiSqMutualInfo_eq_sum_sq_div_sub_one [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (hy : ∀ y : Y, channelOutputPMF p W y ≠ 0) :
    chiSqMutualInfo p W =
      (∑ x : X, ∑ y : Y,
        (p x).toReal * (W x y).toReal ^ 2 / (channelOutputPMF p W y).toReal) - 1 := by
  rw [chiSqMutualInfo_def]
  have hcol : ∀ y : Y, colVar p W y / (channelOutputPMF p W y).toReal =
      (∑ x : X, (p x).toReal * (W x y).toReal ^ 2 / (channelOutputPMF p W y).toReal) -
        (channelOutputPMF p W y).toReal := fun y ↦ by
    have hs : (channelOutputPMF p W y).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hy y, (channelOutputPMF p W).apply_ne_top y⟩
    rw [colVar_eq_sum_sq_sub_sq, sub_div, Finset.sum_div, sq, mul_div_cancel_right₀ _ hs]
  simp_rw [hcol, Finset.sum_sub_distrib]
  rw [(channelOutputPMF p W).sum_toReal_eq_one, Finset.sum_comm]

end ColumnStatistics

/-! ### 2. Pointwise concentration parameter -/

section ConcentrationParameter

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Pointwise concentration parameter $\eta = \max_{x, y} |\delta_{x,y}|$. -/
def concParam (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ((Finset.univ : Finset (X × Y)).sup
    (fun z ↦ (⟨|colRelDev p W z.1 z.2|, abs_nonneg _⟩ : ℝ≥0)) : ℝ≥0)

lemma concParam_def (p : PMF X) (W : DiscreteChannel X Y) :
    concParam p W =
      ((Finset.univ : Finset (X × Y)).sup
        (fun z ↦ (⟨|colRelDev p W z.1 z.2|, abs_nonneg _⟩ : ℝ≥0)) : ℝ≥0) := rfl

/-- `concParam p W` is nonnegative. -/
theorem concParam_nonneg (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ concParam p W :=
  NNReal.coe_nonneg _

/-- Every relative deviation `|colRelDev p W x y|` is at most `concParam p W`. -/
theorem abs_colRelDev_le_concParam (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) :
    |colRelDev p W x y| ≤ concParam p W := by
  let f : X × Y → ℝ≥0 := fun z ↦ ⟨|colRelDev p W z.1 z.2|, abs_nonneg _⟩
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) (Finset.mem_univ (x, y)))

/-- Upper-bound characterization of `concParam p W` for `0 ≤ η`. -/
theorem concParam_le_iff (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη : 0 ≤ η) :
    concParam p W ≤ η ↔ ∀ x y, |colRelDev p W x y| ≤ η := by
  let f : X × Y → ℝ≥0 := fun z ↦ ⟨|colRelDev p W z.1 z.2|, abs_nonneg _⟩
  let η₀ : ℝ≥0 := ⟨η, hη⟩
  refine (NNReal.coe_le_coe (r₁ := Finset.univ.sup f) (r₂ := η₀)).trans
    (Finset.sup_le_iff.trans ?_)
  exact ⟨fun h x y ↦ NNReal.coe_le_coe.mpr (h (x, y) (Finset.mem_univ (x, y))),
    fun h z _ ↦ NNReal.coe_le_coe.mp (h z.1 z.2)⟩

/-- On nonempty finite alphabets, `concParam p W` is attained at some pair `(x, y)`. -/
theorem exists_abs_colRelDev_eq_concParam [Nonempty X] [Nonempty Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    ∃ x y, |colRelDev p W x y| = concParam p W := by
  let f : X × Y → ℝ≥0 := fun z ↦ ⟨|colRelDev p W z.1 z.2|, abs_nonneg _⟩
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (X × Y))
    Finset.univ_nonempty f
  refine ⟨z.1, z.2, ?_⟩
  change (f z : ℝ) = ((Finset.univ.sup f : ℝ≥0) : ℝ)
  rw [hz]

end ConcentrationParameter

/-! ### 3. Information density, posterior statistics, nat mutual information, and dispersion -/

section PosteriorAndInformationDensity

variable {X Y : Type*}

/-- Natural-log information density $\imath(x; y) = \ln(W(y \mid x) / (p W)(y))$. -/
def natInfoDensity (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) : ℝ :=
  Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal)

lemma natInfoDensity_def (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) :
    natInfoDensity p W x y =
      Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) := rfl

/-- `natInfoDensity p W x y = channelInfoDensity p W (x, y) * Real.log 2`. -/
theorem natInfoDensity_eq_channelInfoDensity_mul_log_two (p : PMF X) (W : DiscreteChannel X Y)
    (x : X) (y : Y) :
    natInfoDensity p W x y = channelInfoDensity p W (x, y) * Real.log 2 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [natInfoDensity_def, channelInfoDensity_def, Real.logb, div_mul_cancel₀ _ hlog2]

/-- When `channelOutputPMF p W y ≠ 0`, `natInfoDensity p W x y = Real.log (1 + colRelDev p W x y)`.
-/
theorem natInfoDensity_eq_log_one_add_colRelDev (p : PMF X) (W : DiscreteChannel X Y)
    (x : X) (y : Y) (hy : channelOutputPMF p W y ≠ 0) :
    natInfoDensity p W x y = Real.log (1 + colRelDev p W x y) := by
  rw [natInfoDensity_def, one_add_colRelDev p W x y hy]

/-- Posterior weight $r_{x,y} = p(x) W(y \mid x) / (p W)(y)$. -/
def posteriorWeight (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) : ℝ :=
  (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal

lemma posteriorWeight_def (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) :
    posteriorWeight p W x y =
      (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal := rfl

/-- Posterior weights are nonnegative. -/
theorem posteriorWeight_nonneg (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) :
    0 ≤ posteriorWeight p W x y :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- When `channelOutputPMF p W y ≠ 0`,
`posteriorWeight p W x y = (p x).toReal * (1 + colRelDev p W x y)`. -/
theorem posteriorWeight_eq_mul_one_add_colRelDev (p : PMF X) (W : DiscreteChannel X Y)
    (x : X) (y : Y) (hy : channelOutputPMF p W y ≠ 0) :
    posteriorWeight p W x y = (p x).toReal * (1 + colRelDev p W x y) := by
  rw [posteriorWeight_def, one_add_colRelDev p W x y hy, mul_div_assoc]

/-- When `channelOutputPMF p W y ≠ 0`, `∑ x : X, posteriorWeight p W x y = 1`. -/
theorem sum_posteriorWeight_eq_one [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    ∑ x : X, posteriorWeight p W x y = 1 := by
  have hs : (channelOutputPMF p W y).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hy, (channelOutputPMF p W).apply_ne_top y⟩
  simp_rw [posteriorWeight_def]
  rw [← Finset.sum_div, ← toReal_channelOutputPMF_apply, div_self hs]

/-- Posterior PMF $P_{X \mid Y = y}$ on `X`. -/
def posteriorPMF [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (posteriorWeight p W x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ posteriorWeight_nonneg p W x y,
      sum_posteriorWeight_eq_one p W y hy, ENNReal.ofReal_one])

lemma posteriorPMF_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    posteriorPMF p W y hy =
      PMF.ofFintype (fun x ↦ ENNReal.ofReal (posteriorWeight p W x y)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ posteriorWeight_nonneg p W x y,
          sum_posteriorWeight_eq_one p W y hy, ENNReal.ofReal_one]) := rfl

@[simp, grind =]
theorem posteriorPMF_apply [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) (x : X) :
    posteriorPMF p W y hy x = ENNReal.ofReal (posteriorWeight p W x y) := rfl

/-- Real-valued pointwise mass of `posteriorPMF p W y hy` at `x`. -/
theorem toReal_posteriorPMF_apply [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) (x : X) :
    (posteriorPMF p W y hy x).toReal = posteriorWeight p W x y :=
  ENNReal.toReal_ofReal (posteriorWeight_nonneg p W x y)

/-- Column mean $\mu_y = \sum_{x \in X} r_{x,y} \ln(W(y \mid x) / (p W)(y))$. -/
def colMean [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) : ℝ :=
  ∑ x : X, posteriorWeight p W x y * natInfoDensity p W x y

lemma colMean_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colMean p W y = ∑ x : X, posteriorWeight p W x y * natInfoDensity p W x y := rfl

/-- Column conditional information variance
$\sigma_y^2 = \sum_{x \in X} r_{x,y} (\imath(x; y) - \mu_y)^2$. -/
def colInfoVar [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) : ℝ :=
  ∑ x : X, posteriorWeight p W x y * (natInfoDensity p W x y - colMean p W y) ^ 2

lemma colInfoVar_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colInfoVar p W y =
      ∑ x : X, posteriorWeight p W x y * (natInfoDensity p W x y - colMean p W y) ^ 2 := rfl

/-- `colInfoVar p W y` is nonnegative. -/
theorem colInfoVar_nonneg [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ colInfoVar p W y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (posteriorWeight_nonneg p W x y) (sq_nonneg _)

/-- Mutual information $I(X; Y)$ in nats. -/
def natMutualInfo [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * natInfoDensity p W x y

lemma natMutualInfo_def [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    natMutualInfo p W =
      ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * natInfoDensity p W x y := rfl

/-- `natMutualInfo p W = channelMutualInfo p W * Real.log 2`. -/
theorem natMutualInfo_eq_channelMutualInfo_mul_log_two [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    natMutualInfo p W = channelMutualInfo p W * Real.log 2 := by
  rw [natMutualInfo_def, channelMutualInfo_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [natInfoDensity_eq_channelInfoDensity_mul_log_two, channelInfoDensity_def]
  ring

/-- Entropy difference formula for `natMutualInfo`. -/
theorem natMutualInfo_eq_sub_pmfShannonEntropyReal [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    natMutualInfo p W =
      pmfShannonEntropyReal (channelOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [natMutualInfo_eq_channelMutualInfo_mul_log_two, channelMutualInfo_def,
    div_mul_cancel₀ _ hlog2]

/-- `natMutualInfo p W` is nonnegative. -/
theorem natMutualInfo_nonneg [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ natMutualInfo p W := by
  rw [natMutualInfo_eq_channelMutualInfo_mul_log_two]
  exact mul_nonneg (channelMutualInfo_nonneg p W) (Real.log_pos (by norm_num)).le

/-- Mutual information `natMutualInfo p W` equals the joint expectation
`ProbabilityTheory.pmfExpect (channelJointPMF p W) (fun z ↦ natInfoDensity p W z.1 z.2)`. -/
theorem natMutualInfo_eq_pmfExpect_channelJointPMF [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    natMutualInfo p W =
      pmfExpect (channelJointPMF p W) (fun z ↦ natInfoDensity p W z.1 z.2) := by
  rw [natMutualInfo_def, pmfExpect_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]

/-- Channel dispersion $V(X; Y) = \mathrm{Var}(\imath(X; Y))$ in squared nats. -/
def channelDispersion [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ x : X, ∑ y : Y,
    (p x).toReal * (W x y).toReal * (natInfoDensity p W x y - natMutualInfo p W) ^ 2

lemma channelDispersion_def [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    channelDispersion p W =
      ∑ x : X, ∑ y : Y,
        (p x).toReal * (W x y).toReal * (natInfoDensity p W x y - natMutualInfo p W) ^ 2 := rfl

/-- `channelDispersion p W` is nonnegative. -/
theorem channelDispersion_nonneg [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ channelDispersion p W :=
  Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _)

/-- Second-moment formula $V(X; Y) = \mathbb{E}[\imath(X; Y)^2] - I(X; Y)^2$. -/
theorem channelDispersion_eq_secondMoment_sub_sq [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelDispersion p W =
      (∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * (natInfoDensity p W x y) ^ 2) -
        (natMutualInfo p W) ^ 2 := by
  have hterm : ∀ (x : X) (y : Y),
      (p x).toReal * (W x y).toReal * (natInfoDensity p W x y - natMutualInfo p W) ^ 2 =
        (p x).toReal * (W x y).toReal * (natInfoDensity p W x y) ^ 2 -
          2 * natMutualInfo p W * ((p x).toReal * (W x y).toReal * natInfoDensity p W x y) +
          (p x).toReal * (W x y).toReal * (natMutualInfo p W) ^ 2 := fun x y ↦ by ring
  have hmass : (∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal) = 1 := by
    have hrow : ∀ x : X, (∑ y : Y, (p x).toReal * (W x y).toReal) = (p x).toReal := fun x ↦ by
      rw [← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one]
    simp_rw [hrow, p.sum_toReal_eq_one]
  rw [channelDispersion_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← natMutualInfo_def, hmass]
  ring

/-- `channelDispersion p W = channelInfoVariance p W * (Real.log 2) ^ 2`. -/
theorem channelDispersion_eq_channelInfoVariance_mul_sq_log_two [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelDispersion p W = channelInfoVariance p W * (Real.log 2) ^ 2 := by
  rw [channelDispersion_def, channelInfoVariance_def, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul, natInfoDensity_eq_channelInfoDensity_mul_log_two,
    natMutualInfo_eq_channelMutualInfo_mul_log_two]
  ring

/-- Channel dispersion `channelDispersion p W` equals the joint variance
`ProbabilityTheory.pmfVar (channelJointPMF p W) (fun z ↦ natInfoDensity p W z.1 z.2)`. -/
theorem channelDispersion_eq_pmfVar_channelJointPMF [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelDispersion p W =
      pmfVar (channelJointPMF p W) (fun z ↦ natInfoDensity p W z.1 z.2) := by
  rw [channelDispersion_def, pmfVar_apply, ← natMutualInfo_eq_pmfExpect_channelJointPMF,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]

/-- Column Jensen gap $\mathrm{JG}_y = \mathbb{E}_p[\varphi(W(y \mid X))] - \varphi((p W)(y))$. -/
def colJensenGap [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) : ℝ :=
  (∑ x : X, (p x).toReal * Real.mulLog (W x y).toReal) -
    Real.mulLog (channelOutputPMF p W y).toReal

lemma colJensenGap_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colJensenGap p W y =
      (∑ x : X, (p x).toReal * Real.mulLog (W x y).toReal) -
        Real.mulLog (channelOutputPMF p W y).toReal := rfl

/-- Column Jensen gap equals output marginal times column mean:
$\mathrm{JG}_y = (p W)(y) \mu_y$. -/
theorem colJensenGap_eq_mul_colMean [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colJensenGap p W y = (channelOutputPMF p W y).toReal * colMean p W y := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W y)) with hs0 | hs_pos
  · have hsum0 : (∑ x : X, (p x).toReal * (W x y).toReal) = 0 := by
      rw [← toReal_channelOutputPMF_apply, ← hs0]
    have hterm0 : ∀ x ∈ (Finset.univ : Finset X), (p x).toReal * (W x y).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hsum0
    have hmlog0 : (∑ x : X, (p x).toReal * Real.mulLog (W x y).toReal) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rcases mul_eq_zero.mp (hterm0 x (Finset.mem_univ x)) with hp0 | hw0
      · simp [hp0]
      · simp [Real.mulLog_apply, hw0]
    rw [colJensenGap_def, hmlog0, ← hs0, Real.mulLog_apply, zero_mul, sub_zero, zero_mul]
  · rw [colMean_def, Finset.mul_sum]
    have hterm : ∀ x : X,
        (channelOutputPMF p W y).toReal * (posteriorWeight p W x y * natInfoDensity p W x y) =
          (p x).toReal * Real.mulLog (W x y).toReal -
            (p x).toReal * (W x y).toReal * Real.log (channelOutputPMF p W y).toReal := fun x ↦ by
      rw [posteriorWeight_def, natInfoDensity_def, ← mul_assoc,
        mul_div_cancel₀ _ hs_pos.ne']
      by_cases hw0 : (W x y).toReal = 0
      · simp [hw0, Real.mulLog_apply]
      · rw [Real.log_div hw0 hs_pos.ne', Real.mulLog_apply]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← toReal_channelOutputPMF_apply]
    rw [colJensenGap_def, Real.mulLog_apply]

/-- Nonnegativity of `colJensenGap p W y`. -/
theorem colJensenGap_nonneg [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ colJensenGap p W y := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W y)) with hs0 | hs_pos
  · rw [colJensenGap_eq_mul_colMean, ← hs0, zero_mul]
  · have hlin : (∑ x : X, (p x).toReal * (((W x y).toReal - (channelOutputPMF p W y).toReal) *
        (Real.log (channelOutputPMF p W y).toReal + 1))) = 0 := by
      have h1 : ∀ x : X, (p x).toReal * (((W x y).toReal - (channelOutputPMF p W y).toReal) *
          (Real.log (channelOutputPMF p W y).toReal + 1)) =
          ((p x).toReal * (W x y).toReal - (p x).toReal * (channelOutputPMF p W y).toReal) *
            (Real.log (channelOutputPMF p W y).toReal + 1) := fun x ↦ by ring
      simp_rw [h1, ← Finset.sum_mul, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, ← toReal_channelOutputPMF_apply,
        sub_self, zero_mul]
    have hgap : colJensenGap p W y =
        ∑ x : X, (p x).toReal * (Real.mulLog (W x y).toReal -
          Real.mulLog (channelOutputPMF p W y).toReal -
          ((W x y).toReal - (channelOutputPMF p W y).toReal) *
            (Real.log (channelOutputPMF p W y).toReal + 1)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hlin, sub_zero, ← Finset.sum_mul,
        p.sum_toReal_eq_one, one_mul, colJensenGap_def]
    rw [hgap]
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    rw [Real.mulLog_apply, Real.mulLog_apply, sub_nonneg]
    exact (Real.mul_log_sub_mul_log_ge hs_pos ENNReal.toReal_nonneg).le

/-- Nonnegativity of `colMean p W y`. -/
theorem colMean_nonneg [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ colMean p W y := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W y)) with hs0 | hs_pos
  · simp [colMean_def, posteriorWeight_def, ← hs0]
  · exact nonneg_of_mul_nonneg_right
      ((colJensenGap_nonneg p W y).trans_eq (colJensenGap_eq_mul_colMean p W y)) hs_pos

private lemma klDiv_posteriorPMF_toMeasure [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    klDiv (posteriorPMF p W y hy).toMeasure p.toMeasure = ENNReal.ofReal (colMean p W y) := by
  let μ := (posteriorPMF p W y hy).toMeasure
  let ν := p.toMeasure
  have hμ_apply : ∀ x : X, μ.real {x} = posteriorWeight p W x y := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      toReal_posteriorPMF_apply]
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hνx : ν {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
    have hpx : p x = 0 := by
      rwa [← PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), posteriorPMF_apply,
      posteriorWeight_def, hpx, ENNReal.toReal_zero, zero_mul, zero_div, ENNReal.ofReal_zero]
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  congr 1
  rw [colMean_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul, hμ_apply x]
  by_cases hpx : p x = 0
  · simp [posteriorWeight_def, hpx]
  · have hνx : ν {x} ≠ 0 := by
      rwa [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)]
    have hpx_r : (p x).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpx, p.apply_ne_top x⟩
    simp only [llr]
    rw [Measure.rnDeriv_eq_measure_singleton_div hνx (measure_ne_top ν _),
      ENNReal.toReal_div, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      toReal_posteriorPMF_apply, natInfoDensity_def]
    congr 2
    rw [posteriorWeight_def, div_right_comm, mul_div_cancel_left₀ _ hpx_r]

/-- **Remark 1**: when `channelOutputPMF p W y ≠ 0`, `colMean p W y` equals the
Kullback–Leibler divergence $\mathrm{D}_{\mathrm{KL}}(P_{X \mid Y = y} \Vert P_X)$. -/
theorem colMean_eq_toReal_klDiv [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (W : DiscreteChannel X Y) (y : Y) (hy : channelOutputPMF p W y ≠ 0) :
    colMean p W y = (klDiv (posteriorPMF p W y hy).toMeasure p.toMeasure).toReal := by
  rw [klDiv_posteriorPMF_toMeasure p W y hy, ENNReal.toReal_ofReal (colMean_nonneg p W y)]

/-- Column total variation distance $\mathrm{TV}_y = \frac{1}{2} \sum_{x \in X} |r_{x,y} -
p(x)|$. -/
def colTV [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : X, |posteriorWeight p W x y - (p x).toReal|

lemma colTV_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colTV p W y = (1 / 2 : ℝ) * ∑ x : X, |posteriorWeight p W x y - (p x).toReal| := rfl

/-- `colTV p W y` is nonnegative. -/
theorem colTV_nonneg [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ colTV p W y :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- When `channelOutputPMF p W y ≠ 0`, `colTV p W y` equals half the $\ell_1$ distance
`InformationTheory.pmfL1Dist (posteriorPMF p W y hy) p`. -/
theorem colTV_eq_half_pmfL1Dist [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    colTV p W y = (1 / 2 : ℝ) * pmfL1Dist (posteriorPMF p W y hy) p := by
  rw [colTV_def, pmfL1Dist_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toReal_posteriorPMF_apply]

/-- On a fully noisy channel, `concParam p W = 0`. -/
theorem concParam_eq_zero_of_eq_channelOutputPMF [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y)
    (h : ∀ x y, (W x y).toReal = (channelOutputPMF p W y).toReal) :
    concParam p W = 0 := by
  refine le_antisymm ?_ (concParam_nonneg p W)
  rw [concParam_le_iff p W le_rfl]
  intro x y
  simp [colRelDev_def, h x y]

/-- When every output has positive marginal probability, `concParam p W = 0` iff the channel
is fully noisy. -/
theorem concParam_eq_zero_iff [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    (hy : ∀ y : Y, channelOutputPMF p W y ≠ 0) :
    concParam p W = 0 ↔ ∀ x y, (W x y).toReal = (channelOutputPMF p W y).toReal := by
  constructor
  · intro h0 x y
    have habs : |colRelDev p W x y| ≤ 0 := h0 ▸ abs_colRelDev_le_concParam p W x y
    have hdev : colRelDev p W x y = 0 := abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    have hs : (channelOutputPMF p W y).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hy y, (channelOutputPMF p W).apply_ne_top y⟩
    rw [colRelDev_def, div_eq_zero_iff] at hdev
    exact sub_eq_zero.mp (hdev.resolve_right hs)
  · exact concParam_eq_zero_of_eq_channelOutputPMF p W

/-- On a fully noisy channel, `natMutualInfo p W = 0`. -/
theorem natMutualInfo_eq_zero_of_eq_channelOutputPMF [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y)
    (h : ∀ x y, (W x y).toReal = (channelOutputPMF p W y).toReal) :
    natMutualInfo p W = 0 := by
  have hlog0 : ∀ (x : X) (y : Y), natInfoDensity p W x y = 0 := fun x y ↦ by
    rw [natInfoDensity_def, h x y]
    by_cases hs : (channelOutputPMF p W y).toReal = 0 <;> simp [hs]
  simp [natMutualInfo_def, hlog0]

/-- On a fully noisy channel, `channelDispersion p W = 0`. -/
theorem channelDispersion_eq_zero_of_eq_channelOutputPMF [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y)
    (h : ∀ x y, (W x y).toReal = (channelOutputPMF p W y).toReal) :
    channelDispersion p W = 0 := by
  have hlog0 : ∀ (x : X) (y : Y), natInfoDensity p W x y = 0 := fun x y ↦ by
    rw [natInfoDensity_def, h x y]
    by_cases hs : (channelOutputPMF p W y).toReal = 0 <;> simp [hs]
  simp [channelDispersion_def, hlog0, natMutualInfo_eq_zero_of_eq_channelOutputPMF p W h]

/-- On a fully noisy channel, `chiSqMutualInfo p W = 0`. -/
theorem chiSqMutualInfo_eq_zero_of_eq_channelOutputPMF [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y)
    (h : ∀ x y, (W x y).toReal = (channelOutputPMF p W y).toReal) :
    chiSqMutualInfo p W = 0 := by
  simp [chiSqMutualInfo_def, colVar_def, h]

end PosteriorAndInformationDensity

/-! ### 4. Column-wise Jensen-gap decomposition and Pinsker lower bound -/

section JensenGapAndPinsker

variable {X Y : Type*}

/-- **Proposition 1**:
$I(X; Y) = \sum_{y \in Y} \mathrm{JG}_y$. -/
theorem natMutualInfo_eq_sum_colJensenGap [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    natMutualInfo p W = ∑ y : Y, colJensenGap p W y := by
  rw [natMutualInfo_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def]
  have hcond : (∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x)) =
      ∑ y : Y, ∑ x : X, (p x).toReal * Real.negMulLog (W x y).toReal := by
    simp_rw [pmfShannonEntropyReal_def, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hcond, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hrow : (∑ x : X, (p x).toReal * Real.negMulLog (W x y).toReal) =
      -∑ x : X, (p x).toReal * Real.mulLog (W x y).toReal := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.negMulLog_def, Real.mulLog_apply]
    ring
  rw [hrow, colJensenGap_def, Real.negMulLog_def, Real.mulLog_apply]
  ring

/-- **Proposition 1**:
$I(X; Y) = \sum_{y \in Y} (p W)(y) \mu_y$. -/
theorem natMutualInfo_eq_sum_mul_colMean [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    natMutualInfo p W = ∑ y : Y, (channelOutputPMF p W y).toReal * colMean p W y := by
  rw [natMutualInfo_eq_sum_colJensenGap]
  exact Finset.sum_congr rfl fun y _ ↦ colJensenGap_eq_mul_colMean p W y

/-- **Proposition 1**:
when every output has positive marginal probability,
$I(X; Y) = \sum_{y \in Y} (p W)(y)\,\mathrm{D}_{\mathrm{KL}}(P_{X \mid Y = y} \Vert P_X)$. -/
theorem natMutualInfo_eq_sum_mul_toReal_klDiv [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (W : DiscreteChannel X Y)
    (hy : ∀ y : Y, channelOutputPMF p W y ≠ 0) :
    natMutualInfo p W =
      ∑ y : Y,
        (channelOutputPMF p W y).toReal *
          (klDiv (posteriorPMF p W y (hy y)).toMeasure p.toMeasure).toReal := by
  rw [natMutualInfo_eq_sum_mul_colMean]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [colMean_eq_toReal_klDiv p W y (hy y)]

/-- Column-wise Pinsker inequality: when `channelOutputPMF p W y ≠ 0`,
$2\,\mathrm{TV}_y^2 \le \mu_y$. -/
theorem two_mul_colTV_sq_le_colMean [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    2 * (colTV p W y) ^ 2 ≤ colMean p W y := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let μ := (posteriorPMF p W y hy).toMeasure
  let ν := p.toMeasure
  let A : Finset X := Finset.univ.filter fun x : X ↦ (p x).toReal ≤ posteriorWeight p W x y
  have hμA : μ.real (A : Set X) = ∑ x ∈ A, posteriorWeight p W x y := by
    rw [Measure.real, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum fun x _ ↦ (posteriorPMF p W y hy).apply_ne_top x]
    exact Finset.sum_congr rfl fun x _ ↦ toReal_posteriorPMF_apply p W y hy x
  have hνA : ν.real (A : Set X) = ∑ x ∈ A, (p x).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x]
  have hTV_eq : colTV p W y = μ.real (A : Set X) - ν.real (A : Set X) := by
    rw [hμA, hνA, ← Finset.sum_sub_distrib, Finset.sum_filter]
    have hpt : ∀ x : X,
        2 * (if (p x).toReal ≤ posteriorWeight p W x y then
          posteriorWeight p W x y - (p x).toReal else 0) =
        |posteriorWeight p W x y - (p x).toReal| +
          (posteriorWeight p W x y - (p x).toReal) := fun x ↦ by
      split_ifs with hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), two_mul]
      · rw [abs_of_neg (sub_neg.mpr (not_le.mp hle))]
        ring
    have hsum := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_posteriorWeight_eq_one p W y hy, p.sum_toReal_eq_one, sub_self, add_zero] at hsum
    rw [colTV_def, ← hsum]
    ring
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν)
    (s := (A : Set X)) trivial
  rw [← hTV_eq, klDiv_posteriorPMF_toMeasure p W y hy] at hpinsker
  exact (ENNReal.ofReal_le_ofReal_iff (colMean_nonneg p W y)).mp hpinsker

/-- **Proposition 2**:
$2 \sum_{y \in Y} (p W)(y)\,\mathrm{TV}_y^2 \le I(X; Y)$. -/
theorem two_mul_sum_colTV_sq_le_natMutualInfo [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    2 * (∑ y : Y, (channelOutputPMF p W y).toReal * (colTV p W y) ^ 2) ≤ natMutualInfo p W := by
  rw [natMutualInfo_eq_sum_mul_colMean, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : channelOutputPMF p W y = 0
  · simp [hy]
  · rw [← mul_left_comm (channelOutputPMF p W y).toReal 2]
    exact mul_le_mul_of_nonneg_left (two_mul_colTV_sq_le_colMean p W y hy) ENNReal.toReal_nonneg

end JensenGapAndPinsker

end Papers.arxiv_2608_17305

end
