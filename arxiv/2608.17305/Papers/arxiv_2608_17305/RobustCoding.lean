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

public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.NormalApprox
public import Papers.arxiv_2608_17305.Dispersion
public import Papers.arxiv_2608_17305.RatioExpansion
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Chi-Squared Geometry for DMCs: Channel-Wise Robust Design Rate and Certified Intervals

Formalization of Section V of Tavakoli, Nguyen, and Bose, *"Chi-Squared
Geometry for Robust Finite-Blocklength Information and Dispersion Analysis"* (`arXiv:2608.17305v1`):

1. **Uncertainty class and certified arithmetic intervals** (`\label{ssec:certified}`,
   Proposition 5 `\label{prop:certified}`): `uncertaintyClass`,
   `certMILower`, `certMIUpper`, `certDispLower`, `certDispUpper`, the fourth-order positivity
   strengthening `certMILower_add_rem_le_natMutualInfo`, and Proposition 5 (`certified_intervals`).
2. **Certified design rate and conservative achievability** (`\label{ssec:robust_rate}`,
   Definition 8 `\label{def:rob_rate}`, Corollary 4
   `\label{cor:rob_achievable}`): `certDesignRate` and `normalApproxRate` built on canonical
   `InformationTheory.qInv` and `InformationTheory.normalApproxRate`, the bridge identity
   `normalApproxRate_eq_sub_thirdOrder`, second-order rate comparisons
   `certDesignRate_le_normalApproxRate` and `certDesignRate_le_twoTerm_normalApproxRate`, and
   finite-blocklength achievability `exists_blockCode_certDesignRate_maxBlockError_le`.
3. **Certification-gap decomposition and Table I benchmarks** (`\label{ssec:loss}`, Proposition 6
   `\label{prop:loss}`, Table I `\label{tab:bounds}`):
   `chiSqMutualInfo_le_sq_of_mem_uncertaintyClass`, `natMutualInfo_sub_certMILower_le`,
   `natMutualInfo_sub_certMILower_le_mul`, `natMutualInfo_sub_certMILower_le_pow_three`,
   `sqrt_certDispUpper_sub_sqrt_channelDispersion_le`,
   `sqrt_dispUpperConst_sub_sqrt_dispLowerConst_le`, `normalApproxRate_sub_certDesignRate_le`,
   `normalApproxRate_sub_certDesignRate_three_term_le`,
   `normalApproxRate_sub_certDesignRate_explicit_le`, and the $4 \times 3$ benchmark channel
   `exampleChannel4x3` with explicit intended-domain non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2608_17305.uncertaintyClass`,
  `Papers.arxiv_2608_17305.mem_uncertaintyClass_iff`,
  `Papers.arxiv_2608_17305.chiSqMutualInfo_le_sq_of_mem_uncertaintyClass`.
- `Papers.arxiv_2608_17305.certMILower`, `Papers.arxiv_2608_17305.certMIUpper`,
  `Papers.arxiv_2608_17305.certDispLower`, `Papers.arxiv_2608_17305.certDispUpper`.
- `Papers.arxiv_2608_17305.certMILower_add_rem_le_natMutualInfo`,
  `Papers.arxiv_2608_17305.certMILower_le_natMutualInfo`,
  `Papers.arxiv_2608_17305.certMILower_lt_natMutualInfo`,
  `Papers.arxiv_2608_17305.natMutualInfo_le_certMIUpper`,
  `Papers.arxiv_2608_17305.certDispLower_le_channelDispersion`,
  `Papers.arxiv_2608_17305.channelDispersion_le_certDispUpper`,
  `Papers.arxiv_2608_17305.certified_intervals`.
- `Papers.arxiv_2608_17305.certDesignRate`, `Papers.arxiv_2608_17305.normalApproxRate`,
  `Papers.arxiv_2608_17305.normalApproxRate_eq_sub_thirdOrder`,
  `Papers.arxiv_2608_17305.certDesignRate_le_normalApproxRate`,
  `Papers.arxiv_2608_17305.certDesignRate_le_twoTerm_normalApproxRate`,
  `Papers.arxiv_2608_17305.exists_blockCode_certDesignRate_maxBlockError_le`.
- `Papers.arxiv_2608_17305.natMutualInfo_sub_certMILower_le`,
  `Papers.arxiv_2608_17305.natMutualInfo_sub_certMILower_le_mul`,
  `Papers.arxiv_2608_17305.natMutualInfo_sub_certMILower_le_pow_three`,
  `Papers.arxiv_2608_17305.sqrt_certDispUpper_sub_sqrt_channelDispersion_le`,
  `Papers.arxiv_2608_17305.sqrt_dispUpperConst_sub_sqrt_dispLowerConst_le`,
  `Papers.arxiv_2608_17305.normalApproxRate_sub_certDesignRate_le`,
  `Papers.arxiv_2608_17305.normalApproxRate_sub_certDesignRate_three_term_le`,
  `Papers.arxiv_2608_17305.normalApproxRate_sub_certDesignRate_explicit_le`.
- `Papers.arxiv_2608_17305.exampleChannel4x3`,
  `Papers.arxiv_2608_17305.concParam_uniformFintype_exampleChannel4x3`,
  `Papers.arxiv_2608_17305.chiSqMutualInfo_uniformFintype_exampleChannel4x3`,
  `Papers.arxiv_2608_17305.exampleChannel4x3_mem_uncertaintyClass`,
  `Papers.arxiv_2608_17305.certified_intervals_exampleChannel4x3`,
  `Papers.arxiv_2608_17305.natMutualInfo_uniformFintype_exampleChannel4x3_pos`,
  `Papers.arxiv_2608_17305.channelDispersion_uniformFintype_exampleChannel4x3_pos`,
  `Papers.arxiv_2608_17305.exampleChannel4x3_joint_witness`,
  `Papers.arxiv_2608_17305.exists_blockCode_exampleChannel4x3_maxBlockError_le`.

## Source correspondence

In `CameraReadyJG.tex`:
- Section V.A:
  - `\label{prop:certified}`, `\label{eq:certified_intervals}`: `uncertaintyClass`,
    `uncertaintyClass_def`, `mem_uncertaintyClass_iff`,
    `chiSqMutualInfo_le_sq_of_mem_uncertaintyClass`, `certMILower`, `certMILower_def`,
    `certMIUpper`, `certMIUpper_def`, `certDispLower`, `certDispLower_def`, `certDispUpper`,
    `certDispUpper_def`, `certMILower_add_rem_le_natMutualInfo`, `certMILower_le_natMutualInfo`,
    `certMILower_lt_natMutualInfo`, `natMutualInfo_le_certMIUpper`,
    `certDispLower_le_channelDispersion`, `channelDispersion_le_certDispUpper`,
    `certified_intervals`.
- Section V.B:
  - `\label{def:rob_rate}`, `\label{eq:rob_rate}`: `certDesignRate`, `certDesignRate_def`,
    `normalApproxRate`, `normalApproxRate_def`, `normalApproxRate_eq_sub_thirdOrder`.
  - `\label{cor:rob_achievable}`: `certDesignRate_le_normalApproxRate`,
    `certDesignRate_le_twoTerm_normalApproxRate`, `certDesignRate_le_certMILower`,
    `exists_blockCode_certDesignRate_maxBlockError_le`.
- Section V.C:
  - `\label{prop:loss}`,
    `\label{eq:loss_rate}`: `natMutualInfo_sub_certMILower_le`,
    `natMutualInfo_sub_certMILower_le_mul`, `natMutualInfo_sub_certMILower_le_pow_three`,
    `sqrt_certDispUpper_sub_sqrt_channelDispersion_le`,
    `sqrt_dispUpperConst_sub_sqrt_dispLowerConst_le`, `normalApproxRate_sub_certDesignRate_le`,
    `normalApproxRate_sub_certDesignRate_three_term_le`,
    `normalApproxRate_sub_certDesignRate_explicit_le`.
  - `\label{tab:bounds}`: `exampleChannel4x3`, `exampleChannel4x3_def`, `exampleChannel4x3_apply`,
    `toReal_exampleChannel4x3_apply`, `toReal_channelOutputPMF_uniformFintype_exampleChannel4x3`,
    `concParam_uniformFintype_exampleChannel4x3`,
    `chiSqMutualInfo_uniformFintype_exampleChannel4x3`,
    `certMILower_uniformFintype_exampleChannel4x3`,
    `certMIUpper_uniformFintype_exampleChannel4x3`,
    `certDispLower_uniformFintype_exampleChannel4x3`,
    `certDispUpper_uniformFintype_exampleChannel4x3`, `exampleChannel4x3_mem_uncertaintyClass`,
    `certified_intervals_exampleChannel4x3`,
    `natMutualInfo_uniformFintype_exampleChannel4x3_pos`,
    `channelDispersion_uniformFintype_exampleChannel4x3_pos`,
    `exampleChannel4x3_joint_witness`,
    `exists_blockCode_exampleChannel4x3_maxBlockError_le`.

## Formalization Notes

- None in the scope of this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib
open _root_.InformationTheory
open PaperLib.InformationTheory hiding normalApproxRate normalApproxRate_def

namespace Papers.arxiv_2608_17305

/-! ### 1. Uncertainty class and certified arithmetic intervals -/

section CertifiedIntervals

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Uncertainty class $\mathcal{T}(\eta) = \{W : \max_{x,y} |\delta_{x,y}| \le \eta\}$ of discrete
memoryless channels whose pointwise relative deviation under input `p` is bounded by `η`. -/
def uncertaintyClass (p : PMF X) (η : ℝ) : Set (DiscreteChannel X Y) :=
  {W | concParam p W ≤ η}

lemma uncertaintyClass_def (p : PMF X) (η : ℝ) :
    uncertaintyClass (Y := Y) p η = {W | concParam p W ≤ η} := rfl

@[simp, grind =]
theorem mem_uncertaintyClass_iff {p : PMF X} {W : DiscreteChannel X Y} {η : ℝ} :
    W ∈ uncertaintyClass p η ↔ concParam p W ≤ η := Iff.rfl

/-- Certified arithmetic lower bound on mutual information (in nats):
$$I_L = \chi^2(X; Y)\left(\frac{1}{2} - \frac{\eta}{6} - \frac{\eta^2}{12(1 - \eta)^3}\right)$$. -/
def certMILower (p : PMF X) (W : DiscreteChannel X Y) (η : ℝ) : ℝ :=
  chiSqMutualInfo p W * (1 / 2 - η / 6 - η ^ 2 / (12 * (1 - η) ^ 3))

lemma certMILower_def (p : PMF X) (W : DiscreteChannel X Y) (η : ℝ) :
    certMILower p W η =
      chiSqMutualInfo p W * (1 / 2 - η / 6 - η ^ 2 / (12 * (1 - η) ^ 3)) := rfl

/-- Certified arithmetic upper bound on mutual information (in nats):
$I_U = \chi^2(X; Y)$. -/
def certMIUpper (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  chiSqMutualInfo p W

lemma certMIUpper_def (p : PMF X) (W : DiscreteChannel X Y) :
    certMIUpper p W = chiSqMutualInfo p W := rfl

/-- Certified arithmetic lower bound on channel dispersion (in squared nats):
$V_L = c_-(\eta)\,\chi^2(X; Y)$. -/
def certDispLower (p : PMF X) (W : DiscreteChannel X Y) (η : ℝ) : ℝ :=
  dispLowerConst η * chiSqMutualInfo p W

lemma certDispLower_def (p : PMF X) (W : DiscreteChannel X Y) (η : ℝ) :
    certDispLower p W η = dispLowerConst η * chiSqMutualInfo p W := rfl

/-- Certified arithmetic upper bound on channel dispersion (in squared nats):
$V_U = c_+(\eta)\,\chi^2(X; Y) + \eta^4 / 4$. -/
def certDispUpper (p : PMF X) (W : DiscreteChannel X Y) (η : ℝ) : ℝ :=
  dispUpperConst η * chiSqMutualInfo p W + η ^ 4 / 4

lemma certDispUpper_def (p : PMF X) (W : DiscreteChannel X Y) (η : ℝ) :
    certDispUpper p W η = dispUpperConst η * chiSqMutualInfo p W + η ^ 4 / 4 := rfl

/-- When `W ∈ uncertaintyClass p η`, the chi-squared mutual information is bounded by `η ^ 2`. -/
theorem chiSqMutualInfo_le_sq_of_mem_uncertaintyClass (p : PMF X) {W : DiscreteChannel X Y}
    {η : ℝ} (hW : W ∈ uncertaintyClass p η) :
    chiSqMutualInfo p W ≤ η ^ 2 := by
  have hdev : ∀ x y, |colRelDev p W x y| ≤ η := fun x y ↦
    (abs_colRelDev_le_concParam p W x y).trans hW
  rw [chiSqMutualInfo_eq_sum_colRelMoment_two]
  calc ∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 2 y
      ≤ ∑ y : Y, (channelOutputPMF p W y).toReal * η ^ 2 :=
        Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left
            (colRelMoment_two_le_sq_of_abs_colRelDev_le p W y (hdev · y))
            ENNReal.toReal_nonneg
    _ = η ^ 2 := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (channelOutputPMF p W), one_mul]

/-- When `W ∈ uncertaintyClass p η`, the weighted third relative moment satisfies
`∑ y, (p W)(y) m_{3,y} ≤ η * chiSqMutualInfo p W`. -/
theorem sum_mul_colRelMoment_three_le (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) :
    ∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 3 y ≤
      η * chiSqMutualInfo p W := by
  have hdev : ∀ x y, |colRelDev p W x y| ≤ η := fun x y ↦
    (abs_colRelDev_le_concParam p W x y).trans hW
  rw [chiSqMutualInfo_eq_sum_colRelMoment_two, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [← mul_left_comm (channelOutputPMF p W y).toReal η]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact (le_abs_self _).trans (abs_colRelMoment_three_le_mul_colRelMoment_two p W y (hdev · y))

/-- When `W ∈ uncertaintyClass p η`, the negated weighted third relative moment satisfies
`-(∑ y, (p W)(y) m_{3,y}) ≤ η * chiSqMutualInfo p W`. -/
theorem neg_sum_mul_colRelMoment_three_le (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) :
    -(∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 3 y) ≤
      η * chiSqMutualInfo p W := by
  have hdev : ∀ x y, |colRelDev p W x y| ≤ η := fun x y ↦
    (abs_colRelDev_le_concParam p W x y).trans hW
  rw [← Finset.sum_neg_distrib, chiSqMutualInfo_eq_sum_colRelMoment_two, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [← mul_neg, ← mul_left_comm (channelOutputPMF p W y).toReal η]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact (neg_le_abs _).trans (abs_colRelMoment_three_le_mul_colRelMoment_two p W y (hdev · y))

/-- **Fourth-order positivity strengthening of Proposition 5**:
because the fourth-order Taylor remainder of $(1 + u)\ln(1 + u)$ is everywhere nonnegative,
$I_L + \chi^2 \frac{\eta^2}{12(1 - \eta)^3} = \chi^2(\frac{1}{2} - \frac{\eta}{6}) \le I(X; Y)$
whenever `W ∈ uncertaintyClass p η` and `η < 1`. -/
theorem certMILower_add_rem_le_natMutualInfo (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη : η < 1) :
    certMILower p W η + chiSqMutualInfo p W * (η ^ 2 / (12 * (1 - η) ^ 3)) ≤
      natMutualInfo p W := by
  have h1 := natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_nonneg p W hW hη
  have h2 := sum_mul_colRelMoment_three_le p hW
  rw [certMILower_def]
  linarith

/-- **Proposition 5 (`\label{prop:certified}`, MI lower bound)**:
`certMILower p W η ≤ natMutualInfo p W` when `W ∈ uncertaintyClass p η` and `η < 1`. -/
theorem certMILower_le_natMutualInfo (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη : η < 1) :
    certMILower p W η ≤ natMutualInfo p W := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  have hrem_nonneg : 0 ≤ chiSqMutualInfo p W * (η ^ 2 / (12 * (1 - η) ^ 3)) :=
    mul_nonneg (chiSqMutualInfo_nonneg p W) (by positivity)
  linarith [certMILower_add_rem_le_natMutualInfo p hW hη]

/-- When `W ∈ uncertaintyClass p η`, `0 < η`, `η < 1`, and `0 < chiSqMutualInfo p W`, the certified
lower bound `certMILower p W η` is strictly less than `natMutualInfo p W`. -/
theorem certMILower_lt_natMutualInfo (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη0 : 0 < η) (hη1 : η < 1)
    (hchi : 0 < chiSqMutualInfo p W) :
    certMILower p W η < natMutualInfo p W := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hrem_pos : 0 < chiSqMutualInfo p W * (η ^ 2 / (12 * (1 - η) ^ 3)) :=
    mul_pos hchi (by positivity)
  linarith [certMILower_add_rem_le_natMutualInfo p hW hη1]

/-- **Proposition 5 (`\label{prop:certified}`, MI upper bound)**:
`natMutualInfo p W ≤ certMIUpper p W`. -/
theorem natMutualInfo_le_certMIUpper (p : PMF X) (W : DiscreteChannel X Y) :
    natMutualInfo p W ≤ certMIUpper p W :=
  natMutualInfo_le_chiSqMutualInfo p W

/-- **Proposition 5 (`\label{prop:certified}`, dispersion lower
bound)**: `certDispLower p W η ≤ channelDispersion p W` when `W ∈ uncertaintyClass p η` and
`η < 1`. -/
theorem certDispLower_le_channelDispersion (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη : η < 1) :
    certDispLower p W η ≤ channelDispersion p W :=
  dispLowerConst_mul_chiSqMutualInfo_le_channelDispersion p W hW hη

/-- **Proposition 5 (`\label{prop:certified}`, dispersion upper
bound)**: `channelDispersion p W ≤ certDispUpper p W η` when `W ∈ uncertaintyClass p η` and
`η < 1`. -/
theorem channelDispersion_le_certDispUpper (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη : η < 1) :
    channelDispersion p W ≤ certDispUpper p W η :=
  channelDispersion_le_dispUpperConst_mul_chiSqMutualInfo_add p W hW hη

/-- `certDispLower p W η` is nonnegative when `0 ≤ η` and `η < 1 / 2`. -/
theorem certDispLower_nonneg (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ}
    (hη0 : 0 ≤ η) (hη_half : η < 1 / 2) :
    0 ≤ certDispLower p W η :=
  mul_nonneg (dispLowerConst_pos hη0 hη_half).le (chiSqMutualInfo_nonneg p W)

/-- `certDispUpper p W η` is nonnegative when `0 ≤ η`. -/
theorem certDispUpper_nonneg (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη0 : 0 ≤ η) :
    0 ≤ certDispUpper p W η := by
  rw [certDispUpper_def, dispUpperConst_def]
  exact add_nonneg
    (mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (chiSqMutualInfo_nonneg p W))
    (by positivity)

/-- `certDispUpper p W η` is strictly positive when `0 < η`. -/
theorem certDispUpper_pos (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη0 : 0 < η) :
    0 < certDispUpper p W η := by
  rw [certDispUpper_def, dispUpperConst_def]
  have h1 : 0 ≤ (1 + η) / (1 - η) ^ 2 * chiSqMutualInfo p W :=
    mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (chiSqMutualInfo_nonneg p W)
  have h2 : 0 < η ^ 4 / 4 := by positivity
  linarith

/-- **Proposition 5**:
for every channel `W ∈ uncertaintyClass p η` with $\eta \in (0, 1 / 2)$, the exact mutual
information and channel dispersion lie in the certified log-free arithmetic intervals
$[I_L, I_U]$ and $[V_L, V_U]$. -/
theorem certified_intervals (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη : η ∈ Set.Ioo 0 (1 / 2)) :
    certMILower p W η ≤ natMutualInfo p W ∧
      natMutualInfo p W ≤ certMIUpper p W ∧
      certDispLower p W η ≤ channelDispersion p W ∧
      channelDispersion p W ≤ certDispUpper p W η := by
  have hη1 : η < 1 := by linarith [hη.2]
  exact ⟨certMILower_le_natMutualInfo p hW hη1,
    natMutualInfo_le_certMIUpper p W,
    certDispLower_le_channelDispersion p hW hη1,
    channelDispersion_le_certDispUpper p hW hη1⟩

end CertifiedIntervals

/-! ### 2. Certified design rate and conservative finite-blocklength achievability -/

section CertifiedDesignRate

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Definition 8**: certified design rate (in nats
per channel use)
$$R_{\mathrm{cert}}(n, \varepsilon) = I_L - \sqrt{\frac{V_U}{n}}\,Q^{-1}(\varepsilon) -
\frac{c \ln n}{n}.$$ -/
def certDesignRate (p : PMF X) (W : DiscreteChannel X Y) (η c : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  certMILower p W η - Real.sqrt (certDispUpper p W η / (n : ℝ)) * InformationTheory.qInv ε -
    c * Real.log (n : ℝ) / (n : ℝ)

lemma certDesignRate_def (p : PMF X) (W : DiscreteChannel X Y) (η c : ℝ) (n : ℕ) (ε : ℝ) :
    certDesignRate p W η c n ε =
      certMILower p W η - Real.sqrt (certDispUpper p W η / (n : ℝ)) * InformationTheory.qInv ε -
        c * Real.log (n : ℝ) / (n : ℝ) := rfl

/-- Normal-approximation rate (in nats per channel use) with third-order constant `c`:
$$R_{\mathrm{norm}}(n, \varepsilon) = I(X; Y) - \sqrt{\frac{V(X; Y)}{n}}\,Q^{-1}(\varepsilon) -
\frac{c \ln n}{n}$$. -/
def normalApproxRate (p : PMF X) (W : DiscreteChannel X Y) (c : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  natMutualInfo p W - Real.sqrt (channelDispersion p W / (n : ℝ)) * InformationTheory.qInv ε -
    c * Real.log (n : ℝ) / (n : ℝ)

lemma normalApproxRate_def (p : PMF X) (W : DiscreteChannel X Y) (c : ℝ) (n : ℕ) (ε : ℝ) :
    normalApproxRate p W c n ε =
      natMutualInfo p W - Real.sqrt (channelDispersion p W / (n : ℝ)) * InformationTheory.qInv ε -
        c * Real.log (n : ℝ) / (n : ℝ) := rfl

/-- Relation between the three-term PPV rate `normalApproxRate p W c n ε` and canonical
two-term `InformationTheory.normalApproxRate n (natMutualInfo p W) (channelDispersion p W) ε`. -/
theorem normalApproxRate_eq_sub_thirdOrder (p : PMF X) (W : DiscreteChannel X Y) (c : ℝ)
    (n : ℕ) (ε : ℝ) :
    normalApproxRate p W c n ε =
      InformationTheory.normalApproxRate n (natMutualInfo p W) (channelDispersion p W) ε -
        c * Real.log (n : ℝ) / (n : ℝ) := by
  rw [normalApproxRate_def, _root_.PaperLib.InformationTheory.normalApproxRate_def]

/-- **Corollary 4 (`\label{cor:rob_achievable}`, second-order rate comparison)**:
for every `W ∈ uncertaintyClass p η` with `η < 1` and $\varepsilon \in (0, 1 / 2)$,
`certDesignRate p W η c n ε ≤ normalApproxRate p W c n ε`. -/
theorem certDesignRate_le_normalApproxRate (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη : η < 1) (c : ℝ) (n : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    certDesignRate p W η c n ε ≤ normalApproxRate p W c n ε := by
  have hI := certMILower_le_natMutualInfo p hW hη
  have hV := channelDispersion_le_certDispUpper p hW hη
  have hV_div : channelDispersion p W / (n : ℝ) ≤ certDispUpper p W η / (n : ℝ) :=
    div_le_div_of_nonneg_right hV (Nat.cast_nonneg n)
  have hsqrt : Real.sqrt (channelDispersion p W / (n : ℝ)) ≤
      Real.sqrt (certDispUpper p W η / (n : ℝ)) :=
    Real.sqrt_le_sqrt hV_div
  have hmul : Real.sqrt (channelDispersion p W / (n : ℝ)) * InformationTheory.qInv ε ≤
      Real.sqrt (certDispUpper p W η / (n : ℝ)) * InformationTheory.qInv ε :=
    mul_le_mul_of_nonneg_right hsqrt (InformationTheory.qInv_pos_of_mem_Ioo hε).le
  rw [certDesignRate_def, normalApproxRate_def]
  linarith

/-- **Corollary 4 (`\label{cor:rob_achievable}`, Eq. (25))**: for $c \ge 0$ and $n \ge 1$,
`certDesignRate p W η c n ε` is bounded above by canonical two-term
`InformationTheory.normalApproxRate n (natMutualInfo p W) (channelDispersion p W) ε`. -/
theorem certDesignRate_le_twoTerm_normalApproxRate (p : PMF X) {W : DiscreteChannel X Y}
    {η c : ℝ} (hW : W ∈ uncertaintyClass p η) (hη : η < 1) (hc : 0 ≤ c) {n : ℕ}
    (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    certDesignRate p W η c n ε ≤
      InformationTheory.normalApproxRate n (natMutualInfo p W) (channelDispersion p W) ε := by
  have hle := certDesignRate_le_normalApproxRate p hW hη c n hε
  rw [normalApproxRate_eq_sub_thirdOrder] at hle
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hthird : 0 ≤ c * Real.log (n : ℝ) / (n : ℝ) :=
    div_nonneg (mul_nonneg hc (Real.log_nonneg hn1)) (Nat.cast_nonneg n)
  linarith

/-- For $\varepsilon \in (0, 1 / 2)$, $c \ge 0$, and $n \ge 1$, the second- and third-order backoff
terms in `certDesignRate` are nonnegative, so `certDesignRate p W η c n ε ≤ certMILower p W η`. -/
theorem certDesignRate_le_certMILower (p : PMF X) (W : DiscreteChannel X Y) (η : ℝ) {c : ℝ}
    (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    certDesignRate p W η c n ε ≤ certMILower p W η := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hterm2 : 0 ≤ Real.sqrt (certDispUpper p W η / (n : ℝ)) * InformationTheory.qInv ε :=
    mul_nonneg (Real.sqrt_nonneg _) (InformationTheory.qInv_pos_of_mem_Ioo hε).le
  have hterm3 : 0 ≤ c * Real.log (n : ℝ) / (n : ℝ) :=
    div_nonneg (mul_nonneg hc (Real.log_nonneg hn1)) (Nat.cast_nonneg n)
  rw [certDesignRate_def]
  linarith

/-- **Corollary 4 (`\label{cor:rob_achievable}`, conservative finite-blocklength achievability)**:
for every channel `W ∈ uncertaintyClass p η` with $\eta \in (0, 1 / 2)$, target error probability
$\varepsilon \in (0, 1 / 2)$, and third-order backoff constant $c \ge 0$, for all sufficiently large
blocklengths $n$ there exists a deterministic $(n, M)$ block code of rate at least
$R_{\mathrm{cert}}(n, \varepsilon)$ (in nats per channel use, i.e.,
`certDesignRate p W η c n ε ≤ Real.log M / n`) whose maximum block error is at most $\varepsilon$.
-/
theorem exists_blockCode_certDesignRate_maxBlockError_le [Nonempty X] (p : PMF X)
    {W : DiscreteChannel X Y} {η ε c : ℝ} (hW : W ∈ uncertaintyClass p η)
    (hη : η ∈ Set.Ioo 0 (1 / 2)) (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hc : 0 ≤ c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n ∧
      ∃ (M : ℕ) (C : ChannelBlockCode X Y n M),
        1 ≤ M ∧ certDesignRate p W η c n ε ≤ Real.log (M : ℝ) / (n : ℝ) ∧
          maxBlockError W C ≤ ε := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases le_or_gt (certMILower p W η) 0 with hL_nonpos | hL_pos
  · refine ⟨1, fun n hn ↦ ⟨hn, 1, { encoder := fun _ _ ↦ x₀, decoder := fun _ ↦ 0 },
      le_rfl, ?_, ?_⟩⟩
    · rw [Nat.cast_one, Real.log_one, zero_div]
      exact (certDesignRate_le_certMILower p W η hc hn hε).trans hL_nonpos
    · have herr0 : maxBlockError W
          ({ encoder := fun _ _ ↦ x₀, decoder := fun _ ↦ 0 } : ChannelBlockCode X Y n 1) = 0 :=
        le_antisymm
          ((maxBlockError_le_iff W _ Nat.one_pos).mpr fun m ↦ by
            rw [codeWordError_def, Finset.sum_eq_zero fun y _ ↦ by simp [Subsingleton.elim _ m]])
          (maxBlockError_nonneg W _ Nat.one_pos)
      rw [herr0]
      exact hε.1.le
  · have hη1 : η < 1 := by linarith [hη.2]
    have hchi_pos : 0 < chiSqMutualInfo p W := by
      rcases eq_or_lt_of_le (chiSqMutualInfo_nonneg p W) with hchi0 | hchi_pos
      · exfalso
        rw [certMILower_def, ← hchi0, zero_mul] at hL_pos
        exact lt_irrefl 0 hL_pos
      · exact hchi_pos
    have hL_lt : certMILower p W η < natMutualInfo p W :=
      certMILower_lt_natMutualInfo p hW hη.1 hη1 hchi_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set R : ℝ := certMILower p W η / Real.log 2
    have hR0 : 0 ≤ R := div_nonneg hL_pos.le hlog2.le
    have hRp : R < channelMutualInfo p W := by
      rw [← mul_lt_mul_iff_left₀ hlog2, ← natMutualInfo_eq_channelMutualInfo_mul_log_two]
      dsimp [R]
      rwa [div_mul_cancel₀ _ hlog2.ne']
    set δ : ℝ := (channelMutualInfo p W - R) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    set γ : ℝ := channelMutualInfo p W - δ
    have hγ_eq : γ = R + δ := by dsimp [γ, δ]; ring
    let M : ℕ → ℕ := fun n ↦ max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊
    have hM_ge1 : ∀ n, 1 ≤ M n := fun n ↦ le_max_left 1 _
    have hM_rate : ∀ n, 1 ≤ n → certMILower p W η ≤ Real.log (M n : ℝ) / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hpow_le : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
      have hR_log2 : R * Real.log 2 = certMILower p W η := div_mul_cancel₀ _ hlog2.ne'
      rw [le_div_iff₀ hn_pos]
      nlinarith
    have hM_upper : ∀ n, (2 * M n : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * R) := fun n ↦ by
      have hpow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR0)
      have hceil_lt : (⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hMn_le : (M n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
        dsimp [M]; rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
      linarith
    have hex_code : ∀ n : ℕ, 1 ≤ n → ∃ C' : ChannelBlockCode X Y n (M n),
        maxBlockError W C' ≤
          2 * (channelInfoVariance p W / ((n : ℝ) * δ ^ 2) + 4 * ((2 : ℝ) ^ (-δ)) ^ n) :=
      fun n hn1 ↦ by
        obtain ⟨C₀, hC₀⟩ :=
          exists_blockCode_avgBlockError_le_rate_threshold n
            (by linarith [hM_ge1 n] : 1 ≤ 2 * M n) p W γ
        obtain ⟨C', hC'⟩ := exists_expurgated_code_maxBlockError_le W n (hM_ge1 n) C₀
        refine ⟨C', ?_⟩
        have hcheb := channelThresholdSet_compl_prob_le_chebyshev hn1 p W hδ
        have hexp_term : ((2 * M n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤
            4 * ((2 : ℝ) ^ (-δ)) ^ n := by
          have h1 : ((2 * M n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤
              (4 * (2 : ℝ) ^ ((n : ℝ) * R)) * (2 : ℝ) ^ (-(n : ℝ) * γ) := by
            push_cast
            exact mul_le_mul_of_nonneg_right (hM_upper n)
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(n : ℝ) * γ))
          refine h1.trans_eq ?_
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hγ_eq,
            show (n : ℝ) * R + -(n : ℝ) * (R + δ) = (-δ) * (n : ℝ) by ring,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        dsimp [γ] at hC₀
        linarith
    have hpow_lt1 : (2 : ℝ) ^ (-δ) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hδ)
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ channelInfoVariance p W / ((n : ℝ) * δ ^ 2))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (channelInfoVariance p W / δ ^ 2) * (1 / (n : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa [one_div] using (tendsto_const_nhds (x := channelInfoVariance p W / δ ^ 2)).mul
          tendsto_one_div_atTop_nhds_zero_nat
      exact h0.congr fun n ↦ by rw [div_mul_div_comm, mul_one, mul_comm (δ ^ 2)]
    have ht2 : Filter.Tendsto (fun n : ℕ ↦ 4 * ((2 : ℝ) ^ (-δ)) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-δ)) hpow_lt1)
    have htend_rhs : Filter.Tendsto
        (fun n : ℕ ↦
          2 * (channelInfoVariance p W / ((n : ℝ) * δ ^ 2) + 4 * ((2 : ℝ) ^ (-δ)) ^ n))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (ht1.add ht2)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend_rhs.eventually (ge_mem_nhds hε.1))
    refine ⟨max 1 N₁, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 N₁).trans hn
    have hnN₁ : N₁ ≤ n := (le_max_right 1 N₁).trans hn
    obtain ⟨C', hC'⟩ := hex_code n hn1
    exact ⟨hn1, M n, C', hM_ge1 n,
      (certDesignRate_le_certMILower p W η hc hn1 hε).trans (hM_rate n hn1),
      hC'.trans (hN₁ n hnN₁)⟩

end CertifiedDesignRate

/-! ### 3. Certification-gap decomposition and Table I benchmarks -/

section CertificationGapAndBenchmarks

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  have hmul : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) :=
      le_add_of_nonneg_right hmul
    _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Proposition 6**:
for every `W ∈ uncertaintyClass p η` with `η < 1`, the mutual-information certification penalty
satisfies
$$I(X; Y) - I_L \le \chi^2(X; Y)\left(\frac{\eta}{3} + \frac{\eta^2}{6(1 - \eta)^3}\right).$$ -/
theorem natMutualInfo_sub_certMILower_le (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη : η < 1) :
    natMutualInfo p W - certMILower p W η ≤
      chiSqMutualInfo p W * (η / 3 + η ^ 2 / (6 * (1 - η) ^ 3)) := by
  have h1 := natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_le p W hW hη
  have h2 := neg_sum_mul_colRelMoment_three_le p hW
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  have hrem_nonneg : 0 ≤ chiSqMutualInfo p W * (η ^ 2 / (12 * (1 - η) ^ 3)) :=
    mul_nonneg (chiSqMutualInfo_nonneg p W) (by positivity)
  rw [certMILower_def]
  have hring :
      chiSqMutualInfo p W * (η / 3 + η ^ 2 / (6 * (1 - η) ^ 3)) =
        1 / 6 * (η * chiSqMutualInfo p W) +
          η ^ 2 / (12 * (1 - η) ^ 3) * chiSqMutualInfo p W +
          chiSqMutualInfo p W * (1 / 6 * η + η ^ 2 / (12 * (1 - η) ^ 3)) := by
    field_simp [h1η.ne']
    ring
  linarith

/-- **Proposition 6 (`\label{prop:loss}`, explicit $O(\eta)\chi^2$
bound)**: for every `W ∈ uncertaintyClass p η` with $\eta \in [0, 1 / 2)$, the mutual-information
certification penalty satisfies $I(X; Y) - I_L \le \eta\,\chi^2(X; Y)$. -/
theorem natMutualInfo_sub_certMILower_le_mul (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη0 : 0 ≤ η) (hη_half : η < 1 / 2) :
    natMutualInfo p W - certMILower p W η ≤ η * chiSqMutualInfo p W := by
  have h1η : 1 / 2 < 1 - η := by linarith
  have hcube : (1 / 8 : ℝ) < (1 - η) ^ 3 := by
    have : (1 / 2 : ℝ) ^ 3 < (1 - η) ^ 3 := pow_lt_pow_left₀ h1η (by norm_num) (by norm_num)
    linarith
  have hdiv : η ^ 2 / (6 * (1 - η) ^ 3) ≤ 2 * η / 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcoeff : η / 3 + η ^ 2 / (6 * (1 - η) ^ 3) ≤ η := by linarith
  calc natMutualInfo p W - certMILower p W η
      ≤ chiSqMutualInfo p W * (η / 3 + η ^ 2 / (6 * (1 - η) ^ 3)) :=
        natMutualInfo_sub_certMILower_le p hW (by linarith)
    _ ≤ chiSqMutualInfo p W * η := mul_le_mul_of_nonneg_left hcoeff (chiSqMutualInfo_nonneg p W)
    _ = η * chiSqMutualInfo p W := mul_comm _ _

/-- **Proposition 6 (`\label{prop:loss}`, $O(\eta^3)$ corollary)**:
for every `W ∈ uncertaintyClass p η` with $\eta \in [0, 1 / 2)$, $I(X; Y) - I_L \le \eta^3$. -/
theorem natMutualInfo_sub_certMILower_le_pow_three (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη0 : 0 ≤ η) (hη_half : η < 1 / 2) :
    natMutualInfo p W - certMILower p W η ≤ η ^ 3 := by
  calc natMutualInfo p W - certMILower p W η
      ≤ η * chiSqMutualInfo p W := natMutualInfo_sub_certMILower_le_mul p hW hη0 hη_half
    _ ≤ η * η ^ 2 := mul_le_mul_of_nonneg_left
        (chiSqMutualInfo_le_sq_of_mem_uncertaintyClass p hW) hη0
    _ = η ^ 3 := by ring

/-- **Proposition 6**:
for every `W ∈ uncertaintyClass p η` with `η < 1`, the dispersion standard-deviation certification
penalty satisfies
$$\sqrt{V_U} - \sqrt{V(X; Y)} \le
  \sqrt{c_+(\eta)\,\chi^2(X; Y)} - \sqrt{c_-(\eta)\,\chi^2(X; Y)} + \frac{\eta^2}{2}.$$ -/
theorem sqrt_certDispUpper_sub_sqrt_channelDispersion_le (p : PMF X) {W : DiscreteChannel X Y}
    {η : ℝ} (hW : W ∈ uncertaintyClass p η) (hη : η < 1) :
    Real.sqrt (certDispUpper p W η) - Real.sqrt (channelDispersion p W) ≤
      Real.sqrt (dispUpperConst η * chiSqMutualInfo p W) -
        Real.sqrt (dispLowerConst η * chiSqMutualInfo p W) + η ^ 2 / 2 := by
  have hη0 : 0 ≤ η := (concParam_nonneg p W).trans hW
  have hcplus_nonneg : 0 ≤ dispUpperConst η * chiSqMutualInfo p W := by
    rw [dispUpperConst_def]
    exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (chiSqMutualInfo_nonneg p W)
  have hsubadd :
      Real.sqrt (certDispUpper p W η) ≤
        Real.sqrt (dispUpperConst η * chiSqMutualInfo p W) + η ^ 2 / 2 := by
    rw [certDispUpper_def]
    refine (sqrt_add_le hcplus_nonneg (by positivity)).trans_eq ?_
    have hsq : η ^ 4 / 4 = (η ^ 2 / 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hlower :
      Real.sqrt (dispLowerConst η * chiSqMutualInfo p W) ≤ Real.sqrt (channelDispersion p W) := by
    rw [← certDispLower_def]
    exact Real.sqrt_le_sqrt (certDispLower_le_channelDispersion p hW hη)
  linarith

/-- **Proposition 6 (`\label{prop:loss}`, $O(\eta)\sqrt{\chi^2}$ rate bound)**: for
$\eta \in [0, 1 / 2)$, $\sqrt{c_+(\eta)\,\chi^2(X; Y)} - \sqrt{c_-(\eta)\,\chi^2(X; Y)} \le
42\,\eta\sqrt{\chi^2(X; Y)}$. -/
theorem sqrt_dispUpperConst_sub_sqrt_dispLowerConst_le (p : PMF X) (W : DiscreteChannel X Y)
    {η : ℝ} (hη0 : 0 ≤ η) (hη_half : η < 1 / 2) :
    Real.sqrt (dispUpperConst η * chiSqMutualInfo p W) -
        Real.sqrt (dispLowerConst η * chiSqMutualInfo p W) ≤
      42 * η * Real.sqrt (chiSqMutualInfo p W) := by
  have h1η : 0 < 1 - η := by linarith
  have h1η' : 0 < 1 + η := by linarith
  have hchi0 : 0 ≤ chiSqMutualInfo p W := chiSqMutualInfo_nonneg p W
  have hcm_pos : 0 < dispLowerConst η := dispLowerConst_pos hη0 hη_half
  have hcp_nonneg : 0 ≤ dispUpperConst η := by
    rw [dispUpperConst_def]; exact div_nonneg (by linarith) (sq_nonneg _)
  rw [Real.sqrt_mul hcp_nonneg, Real.sqrt_mul hcm_pos.le, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hsqrt_cm_pos : 0 < Real.sqrt (dispLowerConst η) := Real.sqrt_pos.mpr hcm_pos
  have hcm_le_cp : dispLowerConst η ≤ dispUpperConst η := by
    rw [dispLowerConst_def, dispUpperConst_def, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg η]
  have hsqrt_le : Real.sqrt (dispUpperConst η) - Real.sqrt (dispLowerConst η) ≤
      (dispUpperConst η - dispLowerConst η) / (2 * Real.sqrt (dispLowerConst η)) := by
    rw [le_div_iff₀ (by positivity)]
    have hdiff_sq : (Real.sqrt (dispUpperConst η) - Real.sqrt (dispLowerConst η)) *
        (Real.sqrt (dispUpperConst η) + Real.sqrt (dispLowerConst η)) =
        dispUpperConst η - dispLowerConst η := by
      have hsq1 : Real.sqrt (dispUpperConst η) ^ 2 = dispUpperConst η := Real.sq_sqrt hcp_nonneg
      have hsq2 : Real.sqrt (dispLowerConst η) ^ 2 = dispLowerConst η := Real.sq_sqrt hcm_pos.le
      nlinarith
    have hle_sum : 2 * Real.sqrt (dispLowerConst η) ≤
        Real.sqrt (dispUpperConst η) + Real.sqrt (dispLowerConst η) := by
      linarith [Real.sqrt_le_sqrt hcm_le_cp]
    nlinarith [sub_nonneg.mpr (Real.sqrt_le_sqrt hcm_le_cp)]
  have hcm_ge : 1 / 9 ≤ dispLowerConst η := by
    rw [dispLowerConst_def, le_div_iff₀ (by positivity)]
    nlinarith
  have hsqrt_cm_ge : 1 / 3 ≤ Real.sqrt (dispLowerConst η) := by
    have h9 : (1 / 3 : ℝ) = Real.sqrt (1 / 9) := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_le_sqrt hcm_ge
  have hden_ge : 1 / 4 ≤ (1 - η) ^ 2 * (1 + η) ^ 2 := by
    have h1 : 1 / 4 ≤ (1 - η) ^ 2 := by nlinarith
    have h2 : 1 ≤ (1 + η) ^ 2 := by nlinarith
    nlinarith
  have hdiff_le : dispUpperConst η - dispLowerConst η ≤ 28 * η := by
    rw [dispUpperConst_def, dispLowerConst_def, div_sub_div _ _ (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    have hnum : (1 + η) * (1 + η) ^ 2 - (1 - η) ^ 2 * (1 - η - η ^ 2) ≤ 7 * η := by
      have hid : (1 + η) * (1 + η) ^ 2 - (1 - η) ^ 2 * (1 - η - η ^ 2) =
          6 * η + η ^ 2 + η ^ 4 := by ring
      have hη4 : η ^ 4 ≤ η ^ 2 := by
        calc η ^ 4 = η ^ 2 * η ^ 2 := by ring
          _ ≤ 1 * η ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg η)
          _ = η ^ 2 := one_mul _
      nlinarith [sq_nonneg η]
    nlinarith
  refine hsqrt_le.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Proposition 6**:
for every `W ∈ uncertaintyClass p η` with `η < 1` and $\varepsilon \in (0, 1 / 2)$, the total
certification rate gap between `normalApproxRate` and `certDesignRate` satisfies
$$R_{\mathrm{norm}}(n, \varepsilon) - R_{\mathrm{cert}}(n, \varepsilon) \le
  \chi^2(X; Y)\left(\frac{\eta}{3} + \frac{\eta^2}{6(1 - \eta)^3}\right) +
  \frac{(\sqrt{c_+(\eta)\,\chi^2} - \sqrt{c_-(\eta)\,\chi^2} + \eta^2 / 2)\,Q^{-1}(\varepsilon)}
       {\sqrt{n}}.$$ -/
theorem normalApproxRate_sub_certDesignRate_le (p : PMF X) {W : DiscreteChannel X Y} {η : ℝ}
    (hW : W ∈ uncertaintyClass p η) (hη : η < 1) (c : ℝ) (n : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    normalApproxRate p W c n ε - certDesignRate p W η c n ε ≤
      chiSqMutualInfo p W * (η / 3 + η ^ 2 / (6 * (1 - η) ^ 3)) +
        (Real.sqrt (dispUpperConst η * chiSqMutualInfo p W) -
          Real.sqrt (dispLowerConst η * chiSqMutualInfo p W) + η ^ 2 / 2) *
          InformationTheory.qInv ε / Real.sqrt (n : ℝ) := by
  have hη0 : 0 ≤ η := (concParam_nonneg p W).trans hW
  have hMI := natMutualInfo_sub_certMILower_le p hW hη
  have hDisp := sqrt_certDispUpper_sub_sqrt_channelDispersion_le p hW hη
  have hQ_nonneg : 0 ≤ InformationTheory.qInv ε :=
    (InformationTheory.qInv_pos_of_mem_Ioo hε).le
  have hdiv_eq :
      Real.sqrt (certDispUpper p W η / (n : ℝ)) * InformationTheory.qInv ε -
        Real.sqrt (channelDispersion p W / (n : ℝ)) * InformationTheory.qInv ε =
      (Real.sqrt (certDispUpper p W η) - Real.sqrt (channelDispersion p W)) *
        InformationTheory.qInv ε / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div (certDispUpper_nonneg p W hη0),
      Real.sqrt_div (channelDispersion_nonneg p W)]
    ring
  have hDisp_scaled :
      (Real.sqrt (certDispUpper p W η) - Real.sqrt (channelDispersion p W)) *
          InformationTheory.qInv ε / Real.sqrt (n : ℝ) ≤
        (Real.sqrt (dispUpperConst η * chiSqMutualInfo p W) -
          Real.sqrt (dispLowerConst η * chiSqMutualInfo p W) + η ^ 2 / 2) *
          InformationTheory.qInv ε / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDisp hQ_nonneg) (Real.sqrt_nonneg _)
  rw [normalApproxRate_def, certDesignRate_def]
  linarith

/-- **Proposition 6 (`\label{prop:loss}`, three-term rate-loss bound)**:
for every `W ∈ uncertaintyClass p η` with $\eta \in [0, 1 / 2)$, blocklength $n \ge 1$, target
error $\varepsilon \in (0, 1 / 2)$, and third-order constants `c_ppv`, `c`,
$$R_{\mathrm{norm}}(n, \varepsilon) - R_{\mathrm{cert}}(n, \varepsilon) \le
  \eta\,\chi^2(X; Y) +
  \frac{(42\,\eta\sqrt{\chi^2(X; Y)} + \eta^2 / 2)\,Q^{-1}(\varepsilon)}{\sqrt{n}} +
  \frac{|c - c_{\mathrm{ppv}}|\ln n}{n}.$$ -/
theorem normalApproxRate_sub_certDesignRate_three_term_le (p : PMF X)
    {W : DiscreteChannel X Y} {η : ℝ} (hW : W ∈ uncertaintyClass p η)
    (hη0 : 0 ≤ η) (hη_half : η < 1 / 2) (c_ppv c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    normalApproxRate p W c_ppv n ε - certDesignRate p W η c n ε ≤
      η * chiSqMutualInfo p W +
        (42 * η * Real.sqrt (chiSqMutualInfo p W) + η ^ 2 / 2) *
          InformationTheory.qInv ε / Real.sqrt (n : ℝ) +
        |c - c_ppv| * Real.log (n : ℝ) / (n : ℝ) := by
  have hMI := natMutualInfo_sub_certMILower_le_mul p hW hη0 hη_half
  have hDisp1 := sqrt_certDispUpper_sub_sqrt_channelDispersion_le p hW (by linarith)
  have hDisp2 := sqrt_dispUpperConst_sub_sqrt_dispLowerConst_le p W hη0 hη_half
  have hDisp : Real.sqrt (certDispUpper p W η) - Real.sqrt (channelDispersion p W) ≤
      42 * η * Real.sqrt (chiSqMutualInfo p W) + η ^ 2 / 2 := by linarith
  have hQ_nonneg : 0 ≤ InformationTheory.qInv ε :=
    (InformationTheory.qInv_pos_of_mem_Ioo hε).le
  have hdiv_eq :
      Real.sqrt (certDispUpper p W η / (n : ℝ)) * InformationTheory.qInv ε -
        Real.sqrt (channelDispersion p W / (n : ℝ)) * InformationTheory.qInv ε =
      (Real.sqrt (certDispUpper p W η) - Real.sqrt (channelDispersion p W)) *
        InformationTheory.qInv ε / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div (certDispUpper_nonneg p W hη0),
      Real.sqrt_div (channelDispersion_nonneg p W)]
    ring
  have hDisp_scaled :
      (Real.sqrt (certDispUpper p W η) - Real.sqrt (channelDispersion p W)) *
          InformationTheory.qInv ε / Real.sqrt (n : ℝ) ≤
        (42 * η * Real.sqrt (chiSqMutualInfo p W) + η ^ 2 / 2) *
          InformationTheory.qInv ε / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDisp hQ_nonneg) (Real.sqrt_nonneg _)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hthird : (c - c_ppv) * Real.log (n : ℝ) / (n : ℝ) ≤
      |c - c_ppv| * Real.log (n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self (c - c_ppv)) (Real.log_nonneg hn1))
      (Nat.cast_nonneg n)
  have hthird_eq : c * Real.log (n : ℝ) / (n : ℝ) - c_ppv * Real.log (n : ℝ) / (n : ℝ) =
      (c - c_ppv) * Real.log (n : ℝ) / (n : ℝ) := by ring
  rw [normalApproxRate_def, certDesignRate_def]
  linarith

/-- **Proposition 6 (`\label{prop:loss}`, pure-$(\eta, n)$ scaling
bound)**: for every `W ∈ uncertaintyClass p η` with $\eta \in [0, 1 / 2)$, blocklength $n \ge 1$,
target error $\varepsilon \in (0, 1 / 2)$, and third-order constants `c_ppv`, `c`,
$$R_{\mathrm{norm}}(n, \varepsilon) - R_{\mathrm{cert}}(n, \varepsilon) \le
  \eta + \frac{42(\eta + \eta^2)\,Q^{-1}(\varepsilon)}{\sqrt{n}} +
  \frac{|c - c_{\mathrm{ppv}}|\ln n}{n}.$$ -/
theorem normalApproxRate_sub_certDesignRate_explicit_le (p : PMF X)
    {W : DiscreteChannel X Y} {η : ℝ} (hW : W ∈ uncertaintyClass p η)
    (hη0 : 0 ≤ η) (hη_half : η < 1 / 2) (c_ppv c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    normalApproxRate p W c_ppv n ε - certDesignRate p W η c n ε ≤
      η + 42 * (η + η ^ 2) * InformationTheory.qInv ε / Real.sqrt (n : ℝ) +
        |c - c_ppv| * Real.log (n : ℝ) / (n : ℝ) := by
  have hthree := normalApproxRate_sub_certDesignRate_three_term_le p hW hη0 hη_half c_ppv c hn hε
  have hchi : chiSqMutualInfo p W ≤ η ^ 2 := chiSqMutualInfo_le_sq_of_mem_uncertaintyClass p hW
  have hsqrt_chi : Real.sqrt (chiSqMutualInfo p W) ≤ η := by
    calc Real.sqrt (chiSqMutualInfo p W) ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hchi
      _ = η := Real.sqrt_sq hη0
  have hterm1 : η * chiSqMutualInfo p W ≤ η := by nlinarith
  have hterm2_coeff : 42 * η * Real.sqrt (chiSqMutualInfo p W) + η ^ 2 / 2 ≤ 42 * (η + η ^ 2) := by
    nlinarith
  have hQ_nonneg : 0 ≤ InformationTheory.qInv ε :=
    (InformationTheory.qInv_pos_of_mem_Ioo hε).le
  have hterm2 :
      (42 * η * Real.sqrt (chiSqMutualInfo p W) + η ^ 2 / 2) *
          InformationTheory.qInv ε / Real.sqrt (n : ℝ) ≤
        42 * (η + η ^ 2) * InformationTheory.qInv ε / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hterm2_coeff hQ_nonneg) (Real.sqrt_nonneg _)
  linarith

/-! ### 4. Table I $4 \times 3$ benchmark channel -/

/-- Transition probability matrix of the $4 \times 3$ benchmark channel from Section V.C
(`\label{tab:bounds}`, lines 979–986 of `CameraReadyJG.tex`):
$$T = \begin{bmatrix}
  0.15 & 0.25 & 0.60 \\
  0.25 & 0.30 & 0.45 \\
  0.25 & 0.30 & 0.45 \\
  0.15 & 0.45 & 0.40
\end{bmatrix}.$$ -/
def exampleMatrix4x3 (x : Fin 4) (y : Fin 3) : ℝ :=
  match x, y with
  | 0, 0 => 3 / 20
  | 0, 1 => 1 / 4
  | 0, 2 => 3 / 5
  | 1, 0 => 1 / 4
  | 1, 1 => 3 / 10
  | 1, 2 => 9 / 20
  | 2, 0 => 1 / 4
  | 2, 1 => 3 / 10
  | 2, 2 => 9 / 20
  | 3, 0 => 3 / 20
  | 3, 1 => 9 / 20
  | 3, 2 => 2 / 5

lemma exampleMatrix4x3_nonneg (x : Fin 4) (y : Fin 3) : 0 ≤ exampleMatrix4x3 x y := by
  fin_cases x <;> fin_cases y <;> norm_num [exampleMatrix4x3]

lemma sum_exampleMatrix4x3_eq_one (x : Fin 4) :
    ∑ y : Fin 3, exampleMatrix4x3 x y = 1 := by
  fin_cases x <;> simp [Fin.sum_univ_three, exampleMatrix4x3] <;> norm_num

/-- The $4 \times 3$ benchmark discrete memoryless channel `DiscreteChannel (Fin 4) (Fin 3)` from
Table I. -/
def exampleChannel4x3 : DiscreteChannel (Fin 4) (Fin 3) :=
  fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (exampleMatrix4x3 x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ exampleMatrix4x3_nonneg x y,
      sum_exampleMatrix4x3_eq_one x, ENNReal.ofReal_one])

lemma exampleChannel4x3_def :
    exampleChannel4x3 =
      fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (exampleMatrix4x3 x y)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ exampleMatrix4x3_nonneg x y,
          sum_exampleMatrix4x3_eq_one x, ENNReal.ofReal_one]) := rfl

@[simp, grind =]
theorem exampleChannel4x3_apply (x : Fin 4) (y : Fin 3) :
    exampleChannel4x3 x y = ENNReal.ofReal (exampleMatrix4x3 x y) := rfl

/-- Real-valued pointwise transition probability of `exampleChannel4x3`. -/
theorem toReal_exampleChannel4x3_apply (x : Fin 4) (y : Fin 3) :
    (exampleChannel4x3 x y).toReal = exampleMatrix4x3 x y :=
  ENNReal.toReal_ofReal (exampleMatrix4x3_nonneg x y)

/-- Under uniform input `PMF.uniformFintype (Fin 4)`, the output marginals of `exampleChannel4x3`
are $(s_0, s_1, s_2) = (1 / 5, 13 / 40, 19 / 40) = (0.20, 0.325, 0.475)$. -/
theorem toReal_channelOutputPMF_uniformFintype_exampleChannel4x3 (y : Fin 3) :
    (channelOutputPMF (PMF.uniformFintype (Fin 4)) exampleChannel4x3 y).toReal =
      match y with
      | 0 => 1 / 5
      | 1 => 13 / 40
      | 2 => 19 / 40 := by
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_exampleChannel4x3_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  fin_cases y <;> simp [Fin.sum_univ_four, exampleMatrix4x3] <;> norm_num

/-- **Table I**: for the $4 \times 3$ benchmark channel `exampleChannel4x3`
under uniform input `PMF.uniformFintype (Fin 4)`, the concentration parameter is
$\eta = 5 / 13 \approx 0.384615$. -/
theorem concParam_uniformFintype_exampleChannel4x3 :
    concParam (PMF.uniformFintype (Fin 4)) exampleChannel4x3 = 5 / 13 := by
  refine le_antisymm ?_ ?_
  · rw [concParam_le_iff _ _ (by norm_num)]
    intro x y
    rw [colRelDev_def, toReal_exampleChannel4x3_apply,
      toReal_channelOutputPMF_uniformFintype_exampleChannel4x3]
    fin_cases x <;> fin_cases y <;> norm_num [exampleMatrix4x3]
  · have h31 : |colRelDev (PMF.uniformFintype (Fin 4)) exampleChannel4x3 3 1| = 5 / 13 := by
      rw [colRelDev_def, toReal_exampleChannel4x3_apply,
        toReal_channelOutputPMF_uniformFintype_exampleChannel4x3]
      norm_num [exampleMatrix4x3]
    rw [← h31]
    exact abs_colRelDev_le_concParam _ _ 3 1

/-- **Table I**: for `exampleChannel4x3` under uniform input,
$\chi^2(X; Y) = 823 / 19760 \approx 0.04165$. -/
theorem chiSqMutualInfo_uniformFintype_exampleChannel4x3 :
    chiSqMutualInfo (PMF.uniformFintype (Fin 4)) exampleChannel4x3 = 823 / 19760 := by
  rw [chiSqMutualInfo_eq_sum_colRelMoment_two]
  simp_rw [colRelMoment_def, colRelDev_def, toReal_exampleChannel4x3_apply,
    toReal_channelOutputPMF_uniformFintype_exampleChannel4x3, PMF.uniformFintype_apply,
    Fintype.card_fin]
  simp [Fin.sum_univ_three, Fin.sum_univ_four, exampleMatrix4x3]
  norm_num

/-- **Table I**: for `exampleChannel4x3` under uniform input at
$\eta = 5 / 13$, the certified mutual-information lower bound is
$I_L = 8392131 / 526090240 \approx 0.01595 > 0$. -/
theorem certMILower_uniformFintype_exampleChannel4x3 :
    certMILower (PMF.uniformFintype (Fin 4)) exampleChannel4x3 (5 / 13) =
      8392131 / 526090240 := by
  rw [certMILower_def, chiSqMutualInfo_uniformFintype_exampleChannel4x3]
  norm_num

/-- **Table I**: for `exampleChannel4x3` under uniform input,
$I_U = \chi^2(X; Y) = 823 / 19760 \approx 0.04165$. -/
theorem certMIUpper_uniformFintype_exampleChannel4x3 :
    certMIUpper (PMF.uniformFintype (Fin 4)) exampleChannel4x3 = 823 / 19760 := by
  rw [certMIUpper_def, chiSqMutualInfo_uniformFintype_exampleChannel4x3]

/-- **Table I**: for `exampleChannel4x3` under uniform input at
$\eta = 5 / 13$, the certified dispersion lower bound is
$V_L = 65017 / 6402240 \approx 0.010155 > 0$. -/
theorem certDispLower_uniformFintype_exampleChannel4x3 :
    certDispLower (PMF.uniformFintype (Fin 4)) exampleChannel4x3 (5 / 13) =
      65017 / 6402240 := by
  rw [certDispLower_def, dispLowerConst_def, chiSqMutualInfo_uniformFintype_exampleChannel4x3]
  norm_num

/-- **Table I**: for `exampleChannel4x3` under uniform input at
$\eta = 5 / 13$, the certified dispersion upper bound is
$V_U = 219151327 / 1389207040 \approx 0.15775$. -/
theorem certDispUpper_uniformFintype_exampleChannel4x3 :
    certDispUpper (PMF.uniformFintype (Fin 4)) exampleChannel4x3 (5 / 13) =
      219151327 / 1389207040 := by
  rw [certDispUpper_def, dispUpperConst_def, chiSqMutualInfo_uniformFintype_exampleChannel4x3]
  norm_num

/-- `exampleChannel4x3` belongs to `uncertaintyClass (PMF.uniformFintype (Fin 4)) (5 / 13)` with
$\eta = 5 / 13 \in (0, 1 / 2)$. -/
theorem exampleChannel4x3_mem_uncertaintyClass :
    exampleChannel4x3 ∈ uncertaintyClass (PMF.uniformFintype (Fin 4)) (5 / 13) ∧
      (5 / 13 : ℝ) ∈ Set.Ioo 0 (1 / 2) := by
  rw [mem_uncertaintyClass_iff, concParam_uniformFintype_exampleChannel4x3]
  exact ⟨le_rfl, by norm_num, by norm_num⟩

/-- Concrete instantiation of Proposition 5 (`certified_intervals`) on the $4 \times 3$ benchmark
channel `exampleChannel4x3` under uniform input with $\eta = 5 / 13$. -/
theorem certified_intervals_exampleChannel4x3 :
    let u := PMF.uniformFintype (Fin 4)
    let W := exampleChannel4x3
    let η : ℝ := 5 / 13
    certMILower u W η ≤ natMutualInfo u W ∧
      natMutualInfo u W ≤ certMIUpper u W ∧
      certDispLower u W η ≤ channelDispersion u W ∧
      channelDispersion u W ≤ certDispUpper u W η :=
  certified_intervals (PMF.uniformFintype (Fin 4))
    exampleChannel4x3_mem_uncertaintyClass.1
    exampleChannel4x3_mem_uncertaintyClass.2

/-- Mutual information of `exampleChannel4x3` under uniform input is strictly positive. -/
theorem natMutualInfo_uniformFintype_exampleChannel4x3_pos :
    0 < natMutualInfo (PMF.uniformFintype (Fin 4)) exampleChannel4x3 := by
  have hL : certMILower (PMF.uniformFintype (Fin 4)) exampleChannel4x3 (5 / 13) ≤
      natMutualInfo (PMF.uniformFintype (Fin 4)) exampleChannel4x3 :=
    certified_intervals_exampleChannel4x3.1
  rw [certMILower_uniformFintype_exampleChannel4x3] at hL
  linarith

/-- Channel dispersion of `exampleChannel4x3` under uniform input is strictly positive. -/
theorem channelDispersion_uniformFintype_exampleChannel4x3_pos :
    0 < channelDispersion (PMF.uniformFintype (Fin 4)) exampleChannel4x3 := by
  have hL : certDispLower (PMF.uniformFintype (Fin 4)) exampleChannel4x3 (5 / 13) ≤
      channelDispersion (PMF.uniformFintype (Fin 4)) exampleChannel4x3 :=
    certified_intervals_exampleChannel4x3.2.2.1
  rw [certDispLower_uniformFintype_exampleChannel4x3] at hL
  linarith

/-- Joint intended-domain non-vacuity witness: under uniform input
`PMF.uniformFintype (Fin 4)` on `exampleChannel4x3`, the input and output marginals have full
support, $\eta = 5 / 13 \in (0, 1 / 2)$, $\chi^2(X; Y) > 0$, $I(X; Y) > 0$, and $V(X; Y) > 0$.
-/
theorem exampleChannel4x3_joint_witness :
    let u := PMF.uniformFintype (Fin 4)
    let W := exampleChannel4x3
    let η : ℝ := 5 / 13
    (∀ x : Fin 4, u x ≠ 0) ∧
      (∀ y : Fin 3, channelOutputPMF u W y ≠ 0) ∧
      W ∈ uncertaintyClass u η ∧
      η ∈ Set.Ioo 0 (1 / 2) ∧
      0 < chiSqMutualInfo u W ∧
      0 < natMutualInfo u W ∧
      0 < channelDispersion u W := by
  refine ⟨fun x ↦ by simp [PMF.uniformFintype_apply], fun y ↦ ?_,
    exampleChannel4x3_mem_uncertaintyClass.1, exampleChannel4x3_mem_uncertaintyClass.2, ?_,
    natMutualInfo_uniformFintype_exampleChannel4x3_pos,
    channelDispersion_uniformFintype_exampleChannel4x3_pos⟩
  · intro h0
    have htr := toReal_channelOutputPMF_uniformFintype_exampleChannel4x3 y
    rw [h0, ENNReal.toReal_zero] at htr
    fin_cases y <;> norm_num at htr
  · rw [chiSqMutualInfo_uniformFintype_exampleChannel4x3]
    norm_num

/-- Concrete instantiation of Corollary 4 (`exists_blockCode_certDesignRate_maxBlockError_le`) on
the $4 \times 3$ benchmark channel `exampleChannel4x3` under uniform input with $\eta = 5 / 13$. -/
theorem exists_blockCode_exampleChannel4x3_maxBlockError_le {ε c : ℝ}
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) (hc : 0 ≤ c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n ∧
      ∃ (M : ℕ) (C : ChannelBlockCode (Fin 4) (Fin 3) n M),
        1 ≤ M ∧
          certDesignRate (PMF.uniformFintype (Fin 4)) exampleChannel4x3 (5 / 13) c n ε ≤
            Real.log (M : ℝ) / (n : ℝ) ∧
          maxBlockError exampleChannel4x3 C ≤ ε :=
  exists_blockCode_certDesignRate_maxBlockError_le (PMF.uniformFintype (Fin 4))
    exampleChannel4x3_mem_uncertaintyClass.1 exampleChannel4x3_mem_uncertaintyClass.2
    ⟨hε0, hε_half⟩ hc

end CertificationGapAndBenchmarks

end Papers.arxiv_2608_17305

end
