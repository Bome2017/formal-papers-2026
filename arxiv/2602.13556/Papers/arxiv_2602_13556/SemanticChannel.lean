module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silvija Kokalj-Filipovic, Yagna Kaasaragadda,
"Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals",
arXiv:2602.13556 (v1), https://arxiv.org/abs/2602.13556.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Semantic Communication Channel Model, RF/Audio Signal Representations, and Model Configurations

This module formalizes Section II-E (Equation (1)), Table I (`\label{tab:configs}`), and
Section III-A (RF I/Q passband-baseband decomposition, `ComplexTo2D`, and AudioMNIST STFT
spectrogram representations) of Silvija Kokalj-Filipovic and Yagna Kaasaragadda,
*"Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals"*
(`arXiv:2602.13556v1`).

## Main declarations

- `Papers.arxiv_2602_13556.Discernment.IsConditionalKernel`: row-stochastic conditional
  probability kernels $k(y \mid x) \in [0, 1]$ with $\sum_y k(y \mid x) = 1$.
- `Papers.arxiv_2602_13556.Discernment.pmfKernel`: canonical real conditional kernel induced by a
  `PMF`-valued channel `X → PMF Y`.
- `Papers.arxiv_2602_13556.Discernment.semanticChannelProb`,
  `Papers.arxiv_2602_13556.Discernment.semanticChannelPMF`: the three-stage semantic channel
  transition law (Equation (1)):
  $$\Pr(\hat{w} \mid w) =
    \sum_{s, \hat{s}} p(s \mid w)\, c(\hat{s} \mid s)\, q(\hat{w} \mid \hat{s}).$$
- `Papers.arxiv_2602_13556.Discernment.sum_semanticChannelProb_eq_one`,
  `Papers.arxiv_2602_13556.Discernment.isConditionalKernel_semanticChannelProb`,
  `Papers.arxiv_2602_13556.Discernment.semanticChannelProb_eq_matrix_mul`,
  `Papers.arxiv_2602_13556.Discernment.semanticChannelProb_exact_of_noiseless`,
  `Papers.arxiv_2602_13556.Discernment.kernelTVDist_semanticChannelProb_le`: stochastic
  normalization, matrix product factorization, noiseless technical-channel exact meaning recovery,
  and total-variation data-processing contraction of the semantic channel.
- `Papers.arxiv_2602_13556.Discernment.passbandSignal`,
  `Papers.arxiv_2602_13556.Discernment.basebandSignal`,
  `Papers.arxiv_2602_13556.Discernment.passbandSignal_eq_re_baseband_mul_exp`,
  `Papers.arxiv_2602_13556.Discernment.abs_passbandSignal_le_norm_basebandSignal`: RF I/Q passband
  and complex baseband signal representations and envelope bounds (Section III-A.1).
- `Papers.arxiv_2602_13556.Discernment.ModulationClass`,
  `Papers.arxiv_2602_13556.Discernment.complexTo2D`,
  `Papers.arxiv_2602_13556.Discernment.complexTo2DLinearEquiv`,
  `Papers.arxiv_2602_13556.Discernment.sum_sq_complexTo2D`: the 6 TorchSig digital modulation
  classes and the real linear isometry `ComplexTo2D` (Section III-A.1).
- `Papers.arxiv_2602_13556.Discernment.spectrogramTo2D`,
  `Papers.arxiv_2602_13556.Discernment.spectrogramTo2DLinearEquiv`,
  `Papers.arxiv_2602_13556.Discernment.sum_sq_spectrogramTo2D`: AudioMNIST STFT 2-channel
  spectrogram representation and energy conservation (Section III-A.2).
- `Papers.arxiv_2602_13556.Discernment.ModelConfig`,
  `Papers.arxiv_2602_13556.Discernment.tableIConf1`–`tableIConf4`,
  `Papers.arxiv_2602_13556.Discernment.tableI_sedd_complexity_scaling`: Table I
  (`\label{tab:configs}`) configurations and parameter-complexity scaling comparisons.

## Source correspondence

- Section II-E, Equation (1) (`semanticConf.tex`, lines 109–113): `IsConditionalKernel`,
  `pmfKernel`, `semanticChannelProb`, `semanticChannelPMF`, `toReal_semanticChannelPMF_apply`,
  `sum_semanticChannelProb_eq_one`, `isConditionalKernel_semanticChannelProb`,
  `semanticChannelProb_eq_matrix_mul`, `idKernel`, `semanticChannelProb_idKernel`,
  `semanticChannelProb_exact_of_noiseless`, `kernelTVDist_semanticChannelProb_le`.
- Section II-D, Table I (`\label{tab:configs}`, `semanticConf.tex`, lines 92–107, 234):
  `ModelConfig`, `tableIConf1`, `tableIConf2`, `tableIConf3`, `tableIConf4`,
  `tableI_sedd_complexity_scaling`.
- Section III-A.1 (`semanticConf.tex`, lines 123–137): `passbandSignal`, `basebandSignal`,
  `passbandSignal_eq_re_baseband_mul_exp`, `normSq_basebandSignal`,
  `passbandSignal_sq_add_quadrature_sq`, `abs_passbandSignal_le_norm_basebandSignal`,
  `ModulationClass`, `card_modulationClass`, `torchsigWindowLen`, `complexTo2D`, `twoDToComplex`,
  `complexTo2DLinearEquiv`, `sum_sq_complexTo2D`.
- Section III-A.2 (`semanticConf.tex`, lines 138–146): `audioSampleRate`, `audioFreqBins`,
  `audioTimeFrames`, `audioNumClasses`, `spectrogramTo2D`, `twoDToSpectrogram`,
  `spectrogramTo2DLinearEquiv`, `sum_sq_spectrogramTo2D`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2602_13556.Discernment

/-! ### Section II-E: Semantic Communication Channel Model (Equation (1)) -/

section SemanticChannelModel

variable {W S : Type*}

/-- A real-valued conditional probability kernel `k : X → Y → ℝ` on a finite target alphabet `Y`,
requiring non-negativity `0 ≤ k x y` and unit row sum `∑ y : Y, k x y = 1` for every `x : X`.
This models the language interpretation mapping $q(w \mid s) \in [0, 1]$ with
$\sum_w q(w \mid s) = 1$, message encoding kernel $p(s \mid w)$, and technical channel
$c(\hat{s} \mid s)$ in Section II-E. -/
def IsConditionalKernel {X Y : Type*} [Fintype Y] (k : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ k x y) ∧ ∀ x, ∑ y : Y, k x y = 1

/-- Definitional unfolding of `IsConditionalKernel`. -/
lemma isConditionalKernel_def {X Y : Type*} [Fintype Y] (k : X → Y → ℝ) :
    IsConditionalKernel k = ((∀ x y, 0 ≤ k x y) ∧ ∀ x, ∑ y : Y, k x y = 1) := rfl

/-- Characterization of `IsConditionalKernel`. -/
@[simp, grind =]
lemma isConditionalKernel_iff {X Y : Type*} [Fintype Y] (k : X → Y → ℝ) :
    IsConditionalKernel k ↔ (∀ x y, 0 ≤ k x y) ∧ ∀ x, ∑ y : Y, k x y = 1 := Iff.rfl

/-- Entries of a conditional probability kernel are non-negative. -/
lemma IsConditionalKernel.nonneg {X Y : Type*} [Fintype Y] {k : X → Y → ℝ}
    (hk : IsConditionalKernel k) (x : X) (y : Y) : 0 ≤ k x y :=
  hk.1 x y

/-- Each row of a conditional probability kernel sums to `1`. -/
lemma IsConditionalKernel.sum_eq_one {X Y : Type*} [Fintype Y] {k : X → Y → ℝ}
    (hk : IsConditionalKernel k) (x : X) : ∑ y : Y, k x y = 1 :=
  hk.2 x

/-- Each entry of a conditional probability kernel lies in `[0, 1]`. -/
lemma IsConditionalKernel.le_one {X Y : Type*} [Fintype Y] {k : X → Y → ℝ}
    (hk : IsConditionalKernel k) (x : X) (y : Y) : k x y ≤ 1 := by
  rw [← hk.sum_eq_one x]
  exact Finset.single_le_sum (fun y' _ ↦ hk.nonneg x y') (Finset.mem_univ y)

/-- Real-valued conditional kernel `pmfKernel c x y = (c x y).toReal` induced by a `PMF`-valued
discrete channel `c : X → PMF Y`. -/
def pmfKernel {X Y : Type*} (c : X → PMF Y) (x : X) (y : Y) : ℝ :=
  (c x y).toReal

/-- Definitional unfolding of `pmfKernel`. -/
lemma pmfKernel_def {X Y : Type*} (c : X → PMF Y) (x : X) (y : Y) :
    pmfKernel c x y = (c x y).toReal := rfl

/-- Pointwise evaluation of `pmfKernel`. -/
@[simp, grind =]
lemma pmfKernel_apply {X Y : Type*} (c : X → PMF Y) (x : X) (y : Y) :
    pmfKernel c x y = (c x y).toReal := rfl

/-- Every `PMF`-valued discrete channel `c : X → PMF Y` into a finite alphabet `Y` defines a valid
conditional probability kernel. -/
theorem isConditionalKernel_pmfKernel {X Y : Type*} [Fintype Y] (c : X → PMF Y) :
    IsConditionalKernel (pmfKernel c) := by
  refine ⟨fun x y ↦ ENNReal.toReal_nonneg, fun x ↦ ?_⟩
  simp only [pmfKernel_apply]
  exact (c x).sum_toReal_eq_one

/-- **Equation (1)**: Semantic channel conditional probability
$$\Pr(\hat{w} \mid w) =
  \sum_{s, \hat{s}} p(s \mid w)\, c(\hat{s} \mid s)\, q(\hat{w} \mid \hat{s})$$
of receiving meaning $\hat{w} \in W$ given intended meaning $w \in W$, message generation kernel
$p(s \mid w)$, technical channel $c(\hat{s} \mid s)$, and semantic interpretation kernel
$q(\hat{w} \mid \hat{s})$ (`semanticConf.tex`, Section II-E, Equation (1)). -/
def semanticChannelProb [Fintype S] (p : W → S → ℝ) (c : S → S → ℝ) (q : S → W → ℝ)
    (w wHat : W) : ℝ :=
  ∑ s : S, ∑ sHat : S, p w s * c s sHat * q sHat wHat

/-- Definitional unfolding of `semanticChannelProb`. -/
lemma semanticChannelProb_def [Fintype S] (p : W → S → ℝ) (c : S → S → ℝ) (q : S → W → ℝ)
    (w wHat : W) :
    semanticChannelProb p c q w wHat =
      ∑ s : S, ∑ sHat : S, p w s * c s sHat * q sHat wHat := rfl

/-- Three-stage monadic `PMF` composition $(p(w) \gg\!= c) \gg\!= q$ representing the semantic
channel $W \xrightarrow{p} S \xrightarrow{c} S \xrightarrow{q} W$ on `PMF`s. -/
def semanticChannelPMF (p : W → PMF S) (c : S → PMF S) (q : S → PMF W) (w : W) : PMF W :=
  (p w).bind fun s ↦ (c s).bind q

/-- Definitional unfolding of `semanticChannelPMF`. -/
lemma semanticChannelPMF_def (p : W → PMF S) (c : S → PMF S) (q : S → PMF W) (w : W) :
    semanticChannelPMF p c q w = (p w).bind fun s ↦ (c s).bind q := rfl

/-- On a finite message alphabet `S`, the `PMF` semantic channel `semanticChannelPMF` agrees
pointwise with Equation (1) (`semanticChannelProb`). -/
theorem toReal_semanticChannelPMF_apply [Fintype S] (p : W → PMF S) (c : S → PMF S)
    (q : S → PMF W) (w wHat : W) :
    (semanticChannelPMF p c q w wHat).toReal =
      semanticChannelProb (pmfKernel p) (pmfKernel c) (pmfKernel q) w wHat := by
  rw [semanticChannelPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top ((p w).apply_ne_top s)
      (((c s).bind q).apply_ne_top wHat)),
    semanticChannelProb_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun sHat _ ↦ ENNReal.mul_ne_top ((c s).apply_ne_top sHat)
      ((q sHat).apply_ne_top wHat)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun sHat _ ↦ ?_
  rw [ENNReal.toReal_mul, pmfKernel_apply, pmfKernel_apply, pmfKernel_apply, mul_assoc]

/-- The semantic channel probability $\Pr(\hat{w} \mid w)$ in Equation (1) is non-negative whenever
$p$, $c$, and $q$ are pointwise non-negative. -/
theorem semanticChannelProb_nonneg [Fintype S] {p : W → S → ℝ} {c : S → S → ℝ} {q : S → W → ℝ}
    (hp : ∀ w s, 0 ≤ p w s) (hc : ∀ s sHat, 0 ≤ c s sHat) (hq : ∀ sHat wHat, 0 ≤ q sHat wHat)
    (w wHat : W) :
    0 ≤ semanticChannelProb p c q w wHat :=
  Finset.sum_nonneg fun s _ ↦
    Finset.sum_nonneg fun sHat _ ↦ mul_nonneg (mul_nonneg (hp w s) (hc s sHat)) (hq sHat wHat)

/-- **Conservation of total probability for Equation (1)**: for any conditional probability kernels
$p$, $c$, and $q$, $\sum_{\hat{w} \in W} \Pr(\hat{w} \mid w) = 1$. -/
theorem sum_semanticChannelProb_eq_one [Fintype W] [Fintype S] {p : W → S → ℝ} {c : S → S → ℝ}
    {q : S → W → ℝ} (hp : IsConditionalKernel p) (hc : IsConditionalKernel c)
    (hq : IsConditionalKernel q) (w : W) :
    ∑ wHat : W, semanticChannelProb p c q w wHat = 1 := by
  simp only [semanticChannelProb_def]
  rw [Finset.sum_comm]
  have h1 : ∀ s : S,
      (∑ x : W, ∑ sHat : S, p w s * c s sHat * q sHat x) =
        ∑ sHat : S, p w s * c s sHat * (∑ x : W, q sHat x) := fun s ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun sHat _ ↦ by rw [← Finset.mul_sum]
  simp_rw [h1, hq.sum_eq_one, mul_one, ← Finset.mul_sum, hc.sum_eq_one, mul_one]
  exact hp.sum_eq_one w

/-- The semantic channel $\Pr(\hat{w} \mid w)$ of Equation (1) is a valid conditional probability
kernel whenever $p$, $c$, and $q$ are conditional probability kernels. -/
theorem isConditionalKernel_semanticChannelProb [Fintype W] [Fintype S] {p : W → S → ℝ}
    {c : S → S → ℝ} {q : S → W → ℝ} (hp : IsConditionalKernel p) (hc : IsConditionalKernel c)
    (hq : IsConditionalKernel q) :
    IsConditionalKernel (semanticChannelProb p c q) :=
  ⟨fun w wHat ↦ semanticChannelProb_nonneg hp.nonneg hc.nonneg hq.nonneg w wHat,
    sum_semanticChannelProb_eq_one hp hc hq⟩

/-- Under conditional probability kernels $p$, $c$, and $q$, the semantic channel probability
satisfies $\Pr(\hat{w} \mid w) \le 1$. -/
theorem semanticChannelProb_le_one [Fintype W] [Fintype S] {p : W → S → ℝ} {c : S → S → ℝ}
    {q : S → W → ℝ} (hp : IsConditionalKernel p) (hc : IsConditionalKernel c)
    (hq : IsConditionalKernel q) (w wHat : W) :
    semanticChannelProb p c q w wHat ≤ 1 :=
  (isConditionalKernel_semanticChannelProb hp hc hq).le_one w wHat

/-- **Matrix product formulation of Equation (1)**: viewing $p$, $c$, and $q$ as stochastic
transition matrices, $\Pr(\hat{w} \mid w) = (P C Q)_{w, \hat{w}}$. -/
theorem semanticChannelProb_eq_matrix_mul [Fintype S] (p : W → S → ℝ) (c : S → S → ℝ)
    (q : S → W → ℝ) (w wHat : W) :
    semanticChannelProb p c q w wHat = (Matrix.of p * Matrix.of c * Matrix.of q) w wHat := by
  simp only [semanticChannelProb_def, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The noiseless identity technical channel $c_{\mathrm{id}}(\hat{s} \mid s) = \delta_{\hat{s}, s}$
under which every transmitted token sequence is received without erasures. -/
def idKernel (S : Type*) [DecidableEq S] (s sHat : S) : ℝ :=
  if sHat = s then 1 else 0

/-- Definitional unfolding of `idKernel`. -/
lemma idKernel_def (S : Type*) [DecidableEq S] (s sHat : S) :
    idKernel S s sHat = if sHat = s then 1 else 0 := rfl

/-- The noiseless identity channel `idKernel S` is a conditional probability kernel. -/
theorem isConditionalKernel_idKernel (S : Type*) [Fintype S] [DecidableEq S] :
    IsConditionalKernel (idKernel S) := by
  refine ⟨fun s sHat ↦ by rw [idKernel_def]; split_ifs <;> norm_num, fun s ↦ ?_⟩
  simp [idKernel_def]

/-- Over a noiseless technical channel `idKernel S`, Equation (1) collapses to the two-stage sum
$\Pr(\hat{w} \mid w) = \sum_{s \in S} p(s \mid w)\, q(\hat{w} \mid s)$. -/
@[simp]
theorem semanticChannelProb_idKernel [Fintype S] [DecidableEq S] (p : W → S → ℝ) (q : S → W → ℝ)
    (w wHat : W) :
    semanticChannelProb p (idKernel S) q w wHat = ∑ s : S, p w s * q s wHat := by
  simp [semanticChannelProb_def, idKernel_def]

/-- **Exact meaning recovery over a noiseless channel**: if every message $s$ in the support of
$p(\cdot \mid w)$ is interpreted as meaning $w$ with probability $q(w \mid s) = 1$, then
$\Pr(w \mid w) = 1$ and $\Pr(\hat{w} \mid w) = 0$ for all $\hat{w} \ne w$. -/
theorem semanticChannelProb_exact_of_noiseless [Fintype W] [Fintype S] [DecidableEq S]
    {p : W → S → ℝ} {q : S → W → ℝ} (hp : IsConditionalKernel p) (hq : IsConditionalKernel q)
    {w : W} (hdec : ∀ s : S, p w s ≠ 0 → q s w = 1) :
    semanticChannelProb p (idKernel S) q w w = 1 ∧
      ∀ wHat : W, wHat ≠ w → semanticChannelProb p (idKernel S) q w wHat = 0 := by
  have hdiag : semanticChannelProb p (idKernel S) q w w = 1 := by
    rw [semanticChannelProb_idKernel, ← hp.sum_eq_one w]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hps : p w s = 0
    · simp [hps]
    · rw [hdec s hps, mul_one]
  refine ⟨hdiag, fun wHat hwHat ↦ ?_⟩
  have htot := sum_semanticChannelProb_eq_one hp (isConditionalKernel_idKernel S) hq w
  have hnn : ∀ x : W, 0 ≤ semanticChannelProb p (idKernel S) q w x := fun x ↦
    semanticChannelProb_nonneg hp.nonneg (isConditionalKernel_idKernel S).nonneg hq.nonneg w x
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), hdiag] at htot
  have hsum_zero : ∑ x ∈ Finset.univ.erase w, semanticChannelProb p (idKernel S) q w x = 0 := by
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hnn x)).1 hsum_zero wHat
    (Finset.mem_erase.2 ⟨hwHat, Finset.mem_univ wHat⟩)

/-- Normalized $\ell_1$ total-variation distance
$\mathrm{TV}(u, v) = \frac{1}{2} \sum_{y \in Y} |u(y) - v(y)|$ between two real distributions on a
finite alphabet $Y$. -/
def kernelTVDist {Y : Type*} [Fintype Y] (u v : Y → ℝ) : ℝ :=
  (2⁻¹ : ℝ) * ∑ y : Y, |u y - v y|

/-- Definitional unfolding of `kernelTVDist`. -/
lemma kernelTVDist_def {Y : Type*} [Fintype Y] (u v : Y → ℝ) :
    kernelTVDist u v = (2⁻¹ : ℝ) * ∑ y : Y, |u y - v y| := rfl

/-- **Data-processing total-variation contraction for Equation (1)**: passing two encoded meaning
distributions $p(\cdot \mid w_1)$ and $p(\cdot \mid w_2)$ through the technical channel $c$ and
semantic interpreter $q$ contracts their total-variation distance:
$$\mathrm{TV}\bigl(\Pr(\cdot \mid w_1),\, \Pr(\cdot \mid w_2)\bigr)
  \le \mathrm{TV}\bigl(p(\cdot \mid w_1),\, p(\cdot \mid w_2)\bigr).$$ -/
theorem kernelTVDist_semanticChannelProb_le [Fintype W] [Fintype S] (p : W → S → ℝ)
    {c : S → S → ℝ} {q : S → W → ℝ} (hc : IsConditionalKernel c) (hq : IsConditionalKernel q)
    (w₁ w₂ : W) :
    kernelTVDist (semanticChannelProb p c q w₁) (semanticChannelProb p c q w₂) ≤
      kernelTVDist (p w₁) (p w₂) := by
  rw [kernelTVDist_def, kernelTVDist_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hdiff : ∀ wHat : W,
      |semanticChannelProb p c q w₁ wHat - semanticChannelProb p c q w₂ wHat| ≤
        ∑ s : S, ∑ sHat : S, |p w₁ s - p w₂ s| * (c s sHat * q sHat wHat) := fun wHat ↦ by
    rw [semanticChannelProb_def, semanticChannelProb_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun sHat _ ↦ ?_)
    have hsub : p w₁ s * c s sHat * q sHat wHat - p w₂ s * c s sHat * q sHat wHat =
        (p w₁ s - p w₂ s) * (c s sHat * q sHat wHat) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (mul_nonneg (hc.nonneg s sHat) (hq.nonneg sHat wHat))]
  refine (Finset.sum_le_sum fun wHat _ ↦ hdiff wHat).trans ?_
  rw [Finset.sum_comm]
  refine le_of_eq ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : (∑ sHat : S, ∑ wHat : W, |p w₁ s - p w₂ s| * (c s sHat * q sHat wHat)) =
      ∑ sHat : S, |p w₁ s - p w₂ s| * c s sHat * (∑ wHat : W, q sHat wHat) := by
    refine Finset.sum_congr rfl fun sHat _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
  rw [hinner]
  simp_rw [hq.sum_eq_one, mul_one, ← Finset.mul_sum, hc.sum_eq_one, mul_one]

end SemanticChannelModel

/-! ### Section III-A.1: RF Modulated Signals, Passband/Baseband I/Q, & `ComplexTo2D` -/

section RFSignals

/-- Passband radio-frequency waveform $s(t) = I(t)\cos(2\pi f t) - Q(t)\sin(2\pi f t)$ decomposed
into orthogonal in-phase $I(t)$ and quadrature $Q(t)$ components at carrier frequency $f$
(`semanticConf.tex`, Section III-A.1, line 125). -/
def passbandSignal (I Q : ℝ → ℝ) (f t : ℝ) : ℝ :=
  I t * Real.cos (2 * Real.pi * f * t) - Q t * Real.sin (2 * Real.pi * f * t)

/-- Definitional unfolding of `passbandSignal`. -/
lemma passbandSignal_def (I Q : ℝ → ℝ) (f t : ℝ) :
    passbandSignal I Q f t =
      I t * Real.cos (2 * Real.pi * f * t) - Q t * Real.sin (2 * Real.pi * f * t) := rfl

/-- Complex baseband I/Q signal $h(t) = I(t) + j Q(t) \in \mathbb{C}$ (`semanticConf.tex`,
Section III-A.1, line 130). -/
def basebandSignal (I Q : ℝ → ℝ) (t : ℝ) : ℂ :=
  ⟨I t, Q t⟩

/-- Definitional unfolding of `basebandSignal`. -/
lemma basebandSignal_def (I Q : ℝ → ℝ) (t : ℝ) :
    basebandSignal I Q t = ⟨I t, Q t⟩ := rfl

/-- Real (in-phase) part of `basebandSignal I Q t`. -/
@[simp, grind =]
lemma basebandSignal_re (I Q : ℝ → ℝ) (t : ℝ) : (basebandSignal I Q t).re = I t := rfl

/-- Imaginary (quadrature) part of `basebandSignal I Q t`. -/
@[simp, grind =]
lemma basebandSignal_im (I Q : ℝ → ℝ) (t : ℝ) : (basebandSignal I Q t).im = Q t := rfl

/-- **Passband-to-baseband complex carrier identity**:
$s(t) = \mathrm{Re}\bigl(h(t)\, e^{2\pi j f t}\bigr)$ (`semanticConf.tex`, Section III-A.1,
lines 125–130). -/
theorem passbandSignal_eq_re_baseband_mul_exp (I Q : ℝ → ℝ) (f t : ℝ) :
    passbandSignal I Q f t =
      (basebandSignal I Q t * Complex.exp (↑(2 * Real.pi * f * t) * Complex.I)).re := by
  rw [passbandSignal_def, Complex.mul_re, basebandSignal_re, basebandSignal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Squared modulus of the complex baseband signal: $|h(t)|^2 = I(t)^2 + Q(t)^2$. -/
@[simp, grind =]
theorem normSq_basebandSignal (I Q : ℝ → ℝ) (t : ℝ) :
    Complex.normSq (basebandSignal I Q t) = I t ^ 2 + Q t ^ 2 := by
  simp [Complex.normSq_apply, sq]

/-- Orthogonal quadrature decomposition of instantaneous power:
$s(t)^2 + \bigl(I(t)\sin(2\pi f t) + Q(t)\cos(2\pi f t)\bigr)^2 = |h(t)|^2$. -/
theorem passbandSignal_sq_add_quadrature_sq (I Q : ℝ → ℝ) (f t : ℝ) :
    passbandSignal I Q f t ^ 2 +
        (I t * Real.sin (2 * Real.pi * f * t) + Q t * Real.cos (2 * Real.pi * f * t)) ^ 2 =
      Complex.normSq (basebandSignal I Q t) := by
  rw [passbandSignal_def, normSq_basebandSignal]
  have htrig := Real.cos_sq_add_sin_sq (2 * Real.pi * f * t)
  calc
    (I t * Real.cos (2 * Real.pi * f * t) - Q t * Real.sin (2 * Real.pi * f * t)) ^ 2 +
        (I t * Real.sin (2 * Real.pi * f * t) + Q t * Real.cos (2 * Real.pi * f * t)) ^ 2
      = (I t ^ 2 + Q t ^ 2) *
          (Real.cos (2 * Real.pi * f * t) ^ 2 + Real.sin (2 * Real.pi * f * t) ^ 2) := by ring
    _ = I t ^ 2 + Q t ^ 2 := by rw [htrig, mul_one]

/-- Instantaneous amplitude bound: $|s(t)| \le \|h(t)\|$ for all $t \in \mathbb{R}$. -/
theorem abs_passbandSignal_le_norm_basebandSignal (I Q : ℝ → ℝ) (f t : ℝ) :
    |passbandSignal I Q f t| ≤ ‖basebandSignal I Q t‖ := by
  rw [passbandSignal_eq_re_baseband_mul_exp]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The six digital modulation classes in the TorchSig dataset
$\mathcal{A} = \{\text{4ASK}, \text{8PAM}, \text{16PSK}, \text{32QAM-X}, \text{2FSK},
\text{OFDM256}\}$ (`semanticConf.tex`, Section III-A.1, line 136). -/
inductive ModulationClass : Type
  | ask4
  | pam8
  | psk16
  | qam32x
  | fsk2
  | ofdm256
  deriving DecidableEq

/-- Explicit finite enumeration of `ModulationClass`. -/
instance : Fintype ModulationClass where
  elems := {.ask4, .pam8, .psk16, .qam32x, .fsk2, .ofdm256}
  complete x := by cases x <;> decide

/-- The modulation class set $\mathcal{A}$ consists of exactly 6 modulation classes. -/
@[simp]
theorem card_modulationClass : Fintype.card ModulationClass = 6 := rfl

instance : Nonempty ModulationClass := ⟨.ask4⟩

/-- Subsequence window length $p = 1024$ of TorchSig complex baseband RF datapoints
(`semanticConf.tex`, Section III-A.1, line 133). -/
def torchsigWindowLen : ℕ := 1024

/-- Definitional unfolding of `torchsigWindowLen`. -/
lemma torchsigWindowLen_def : torchsigWindowLen = 1024 := rfl

/-- The TorchSig `ComplexTo2D` transform mapping a complex vector $x \in \mathbb{C}^p$ into a
2-channel real datapoint $(I, Q) \in \mathbb{R}^{2 \times p}$ (`semanticConf.tex`, Section III-A.1,
line 137). -/
def complexTo2D {p : ℕ} (x : Fin p → ℂ) (c : Fin 2) (i : Fin p) : ℝ :=
  if c = 0 then (x i).re else (x i).im

/-- Definitional unfolding of `complexTo2D`. -/
lemma complexTo2D_def {p : ℕ} (x : Fin p → ℂ) (c : Fin 2) (i : Fin p) :
    complexTo2D x c i = if c = 0 then (x i).re else (x i).im := rfl

/-- Channel 0 (in-phase $I$) evaluation of `complexTo2D`. -/
@[simp, grind =]
lemma complexTo2D_zero {p : ℕ} (x : Fin p → ℂ) (i : Fin p) :
    complexTo2D x 0 i = (x i).re := rfl

/-- Channel 1 (quadrature $Q$) evaluation of `complexTo2D`. -/
@[simp, grind =]
lemma complexTo2D_one {p : ℕ} (x : Fin p → ℂ) (i : Fin p) :
    complexTo2D x 1 i = (x i).im := rfl

/-- Inverse transform reconstructing a complex vector $x \in \mathbb{C}^p$ from its 2-channel real
representation $(I, Q) \in \mathbb{R}^{2 \times p}$. -/
def twoDToComplex {p : ℕ} (y : Fin 2 → Fin p → ℝ) (i : Fin p) : ℂ :=
  ⟨y 0 i, y 1 i⟩

/-- Definitional unfolding of `twoDToComplex`. -/
lemma twoDToComplex_def {p : ℕ} (y : Fin 2 → Fin p → ℝ) (i : Fin p) :
    twoDToComplex y i = ⟨y 0 i, y 1 i⟩ := rfl

/-- Left-inverse identity `twoDToComplex (complexTo2D x) = x`. -/
@[simp, grind =]
theorem twoDToComplex_complexTo2D {p : ℕ} (x : Fin p → ℂ) :
    twoDToComplex (complexTo2D x) = x := by
  ext i
  rfl

/-- Right-inverse identity `complexTo2D (twoDToComplex y) = y`. -/
@[simp, grind =]
theorem complexTo2D_twoDToComplex {p : ℕ} (y : Fin 2 → Fin p → ℝ) :
    complexTo2D (twoDToComplex y) = y := by
  ext c i
  fin_cases c <;> rfl

/-- `ComplexTo2D` bundled as a real linear equivalence
$(\mathrm{Fin}\,p \to \mathbb{C}) \simeq_{\mathbb{R}}
(\mathrm{Fin}\,2 \to \mathrm{Fin}\,p \to \mathbb{R})$. -/
def complexTo2DLinearEquiv (p : ℕ) : (Fin p → ℂ) ≃ₗ[ℝ] (Fin 2 → Fin p → ℝ) where
  toFun := complexTo2D
  invFun := twoDToComplex
  map_add' x y := by
    ext c i
    fin_cases c <;> rfl
  map_smul' r x := by
    ext c i
    fin_cases c <;> simp [complexTo2D]
  left_inv := twoDToComplex_complexTo2D
  right_inv := complexTo2D_twoDToComplex

/-- Forward application of `complexTo2DLinearEquiv`. -/
@[simp]
lemma complexTo2DLinearEquiv_apply {p : ℕ} (x : Fin p → ℂ) :
    complexTo2DLinearEquiv p x = complexTo2D x := rfl

/-- Inverse application of `complexTo2DLinearEquiv`. -/
@[simp]
lemma complexTo2DLinearEquiv_symm_apply {p : ℕ} (y : Fin 2 → Fin p → ℝ) :
    (complexTo2DLinearEquiv p).symm y = twoDToComplex y := rfl

/-- **`ComplexTo2D` energy preservation**: the total squared Euclidean energy across the $I$ and $Q$
channels equals the sum of complex squared moduli $\sum_{i=0}^{p-1} |x_i|^2$. -/
theorem sum_sq_complexTo2D {p : ℕ} (x : Fin p → ℂ) :
    (∑ c : Fin 2, ∑ i : Fin p, complexTo2D x c i ^ 2) =
      ∑ i : Fin p, Complex.normSq (x i) := by
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.normSq_apply, sq]

end RFSignals

/-! ### Section III-A.2: AudioMNIST STFT Spectrogram Representation -/

section AudioSpectrograms

/-- AudioMNIST resampling rate $22{,}050\text{ Hz}$
(`semanticConf.tex`, Section III-A.2, line 145). -/
def audioSampleRate : ℕ := 22050

/-- Definitional unfolding of `audioSampleRate`. -/
lemma audioSampleRate_def : audioSampleRate = 22050 := rfl

/-- Number of STFT Fourier frequency coefficients per frame $F = 128$ (`semanticConf.tex`,
Section III-A.2, line 146). -/
def audioFreqBins : ℕ := 128

/-- Definitional unfolding of `audioFreqBins`. -/
lemma audioFreqBins_def : audioFreqBins = 128 := rfl

/-- Number of STFT temporal frames $\Tau = 44$ per 1-second AudioMNIST recording
(`semanticConf.tex`, Section III-A.2, line 146). -/
def audioTimeFrames : ℕ := 44

/-- Definitional unfolding of `audioTimeFrames`. -/
lemma audioTimeFrames_def : audioTimeFrames = 44 := rfl

/-- Number of spoken numeral classes (digits $0$–$9$) in AudioMNIST (`semanticConf.tex`,
Section III-A.2, line 141). -/
def audioNumClasses : ℕ := 10

/-- Definitional unfolding of `audioNumClasses`. -/
lemma audioNumClasses_def : audioNumClasses = 10 := rfl

/-- Complex-to-2-channel transform mapping a complex STFT spectrogram
$\mathbf{s} \in \mathbb{C}^{\Tau \times F}$ to a 2-channel real spectrogram
$X \in \mathbb{R}^{2 \times \Tau \times F}$ (`semanticConf.tex`, Section III-A.2, line 146;
Section III-B, line 148). -/
def spectrogramTo2D {T F : ℕ} (s : Fin T → Fin F → ℂ) (c : Fin 2) (τ : Fin T) (f : Fin F) : ℝ :=
  if c = 0 then (s τ f).re else (s τ f).im

/-- Definitional unfolding of `spectrogramTo2D`. -/
lemma spectrogramTo2D_def {T F : ℕ} (s : Fin T → Fin F → ℂ) (c : Fin 2) (τ : Fin T) (f : Fin F) :
    spectrogramTo2D s c τ f = if c = 0 then (s τ f).re else (s τ f).im := rfl

/-- Inverse transform recovering a complex STFT spectrogram from its 2-channel real spectrogram. -/
def twoDToSpectrogram {T F : ℕ} (X : Fin 2 → Fin T → Fin F → ℝ) (τ : Fin T) (f : Fin F) : ℂ :=
  ⟨X 0 τ f, X 1 τ f⟩

/-- Definitional unfolding of `twoDToSpectrogram`. -/
lemma twoDToSpectrogram_def {T F : ℕ} (X : Fin 2 → Fin T → Fin F → ℝ) (τ : Fin T) (f : Fin F) :
    twoDToSpectrogram X τ f = ⟨X 0 τ f, X 1 τ f⟩ := rfl

/-- Left-inverse identity `twoDToSpectrogram (spectrogramTo2D s) = s`. -/
@[simp, grind =]
theorem twoDToSpectrogram_spectrogramTo2D {T F : ℕ} (s : Fin T → Fin F → ℂ) :
    twoDToSpectrogram (spectrogramTo2D s) = s := by
  ext τ f
  rfl

/-- Right-inverse identity `spectrogramTo2D (twoDToSpectrogram X) = X`. -/
@[simp, grind =]
theorem spectrogramTo2D_twoDToSpectrogram {T F : ℕ} (X : Fin 2 → Fin T → Fin F → ℝ) :
    spectrogramTo2D (twoDToSpectrogram X) = X := by
  ext c τ f
  fin_cases c <;> rfl

/-- The complex-to-2-channel spectrogram transform bundled as a real linear equivalence
$(\mathrm{Fin}\,T \to \mathrm{Fin}\,F \to \mathbb{C}) \simeq_{\mathbb{R}}
(\mathrm{Fin}\,2 \to \mathrm{Fin}\,T \to \mathrm{Fin}\,F \to \mathbb{R})$. -/
def spectrogramTo2DLinearEquiv (T F : ℕ) :
    (Fin T → Fin F → ℂ) ≃ₗ[ℝ] (Fin 2 → Fin T → Fin F → ℝ) where
  toFun := spectrogramTo2D
  invFun := twoDToSpectrogram
  map_add' s₁ s₂ := by
    ext c τ f
    fin_cases c <;> rfl
  map_smul' r s := by
    ext c τ f
    fin_cases c <;> simp [spectrogramTo2D]
  left_inv := twoDToSpectrogram_spectrogramTo2D
  right_inv := spectrogramTo2D_twoDToSpectrogram

/-- Forward application of `spectrogramTo2DLinearEquiv`. -/
@[simp]
lemma spectrogramTo2DLinearEquiv_apply {T F : ℕ} (s : Fin T → Fin F → ℂ) :
    spectrogramTo2DLinearEquiv T F s = spectrogramTo2D s := rfl

/-- Inverse application of `spectrogramTo2DLinearEquiv`. -/
@[simp]
lemma spectrogramTo2DLinearEquiv_symm_apply {T F : ℕ} (X : Fin 2 → Fin T → Fin F → ℝ) :
    (spectrogramTo2DLinearEquiv T F).symm X = twoDToSpectrogram X := rfl

/-- **Spectrogram energy preservation**: the Frobenius norm squared of the 2-channel real
spectrogram equals the total spectral energy $\sum_{\tau, f} |\mathbf{s}(\tau, f)|^2$. -/
theorem sum_sq_spectrogramTo2D {T F : ℕ} (s : Fin T → Fin F → ℂ) :
    (∑ c : Fin 2, ∑ τ : Fin T, ∑ f : Fin F, spectrogramTo2D s c τ f ^ 2) =
      ∑ τ : Fin T, ∑ f : Fin F, Complex.normSq (s τ f) := by
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp [spectrogramTo2D_def, Complex.normSq_apply, sq]

end AudioSpectrograms

/-! ### Section II-D, Table I (`\label{tab:configs}`): Generative Model Configurations -/

section TableIConfigs

/-- Parameter-count record for a generative model configuration in Table I (`\label{tab:configs}`,
`semanticConf.tex`, lines 92–107). -/
@[ext]
structure ModelConfig where
  /-- Codebook size $N = |Q|$. -/
  codebookSize : ℕ
  /-- Number of VQVAE parameters. -/
  vqvaeParams : ℕ
  /-- Number of MONAI Decoder-only Transformer parameters. -/
  monaiParams : ℕ
  /-- Number of NanoGPT Decoder-only Transformer parameters. -/
  nanoGptParams : ℕ
  /-- Number of Score Entropy Discrete Diffusion (SEDD) parameters. -/
  seddParams : ℕ
  deriving DecidableEq

/-- Table I Configuration 1: $N = 128$, VQVAE $331\text{K}$, MONAI $1.30\text{M}$,
NanoGPT $1.28\text{M}$, SEDD $2.02\text{M}$ (`semanticConf.tex`, line 100). -/
def tableIConf1 : ModelConfig :=
  { codebookSize := 128
    vqvaeParams := 331000
    monaiParams := 1300000
    nanoGptParams := 1280000
    seddParams := 2020000 }

/-- Table I Configuration 2: $N = 256$, VQVAE $347\text{K}$, MONAI $5.06\text{M}$,
NanoGPT $5.00\text{M}$, SEDD $2.06\text{M}$ (`semanticConf.tex`, line 101). -/
def tableIConf2 : ModelConfig :=
  { codebookSize := 256
    vqvaeParams := 347000
    monaiParams := 5060000
    nanoGptParams := 5000000
    seddParams := 2060000 }

/-- Table I Configuration 3: $N = 512$, VQVAE $380\text{K}$, MONAI $19.97\text{M}$,
NanoGPT $19.70\text{M}$, SEDD $2.12\text{M}$ (`semanticConf.tex`, line 102). -/
def tableIConf3 : ModelConfig :=
  { codebookSize := 512
    vqvaeParams := 380000
    monaiParams := 19970000
    nanoGptParams := 19700000
    seddParams := 2120000 }

/-- Table I Configuration 4: $N = 1024$, VQVAE $446\text{K}$, MONAI $79.26\text{M}$,
NanoGPT $78.19\text{M}$, SEDD $2.25\text{M}$ (`semanticConf.tex`, line 103). -/
def tableIConf4 : ModelConfig :=
  { codebookSize := 1024
    vqvaeParams := 446000
    monaiParams := 79260000
    nanoGptParams := 78190000
    seddParams := 2250000 }

/-- **Table I parameter-complexity comparison (`\label{tab:configs}`, line 234)**: across
Configurations 1–4 ($N = 128, 256, 512, 1024$), each doubling of codebook size $N$ scales MONAI
and NanoGPT parameter counts by roughly $4\times$ (reaching $> 34\times$ SEDD at $N = 1024$),
whereas SEDD reduces parameter complexity by an order of magnitude at $N \ge 512$
($< \frac{1}{9}$ of MONAI/NanoGPT in Conf. 3 and $< \frac{1}{34}$ in Conf. 4). -/
theorem tableI_sedd_complexity_scaling :
    tableIConf2.codebookSize = 2 * tableIConf1.codebookSize ∧
      tableIConf3.codebookSize = 2 * tableIConf2.codebookSize ∧
      tableIConf4.codebookSize = 2 * tableIConf3.codebookSize ∧
      tableIConf3.seddParams * 9 < tableIConf3.monaiParams ∧
      tableIConf3.seddParams * 9 < tableIConf3.nanoGptParams ∧
      tableIConf4.seddParams * 35 < tableIConf4.monaiParams ∧
      tableIConf4.seddParams * 34 < tableIConf4.nanoGptParams := by
  decide

end TableIConfigs

end Papers.arxiv_2602_13556.Discernment

end
