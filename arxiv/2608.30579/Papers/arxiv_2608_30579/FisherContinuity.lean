module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Location
public import PaperLib.Statistics.Bayesian.SmoothedNegentropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2608_30579.TailSecondMoment

import PaperLib.InformationTheory.Entropy.Differential
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Continuity of Fisher Information under Gaussian Smoothing

This module formalizes Section 3.1 and Appendix A of Tong Ye, Liu-Quan Yao, Shuai Yuan, and
Guanghui Wang, *A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem*
(`arXiv:2608.30579v1`).

We define the centered tail second-moment functional $L_X(R)$, the quadratic-weighted integrable
space $L^1_{1+x^2} = L^1(\mathbb{R}, (1 + x^2)\,\mathrm{d}x)$ together with its contractive
embedding into $L^1(\mathbb{R}, \mathrm{d}x)$, the Gaussian-smoothed tail-controlled density class
$\mathcal{I}_{a,l}$ and its $L^1_{1+x^2}$-closure $\overline{\mathcal{I}_{a,l}}$, and the location
Fisher-information functional $J(p)$ on $L^1(\mathbb{R}, \mathrm{d}x)$. We prove compactness of
$\overline{\mathcal{I}_{a,l}}$ in $L^1_{1+x^2}$ and $L^1(\mathbb{R}, \mathrm{d}x)$, continuity and
uniform continuity of $p \mapsto J(p)$ on $\overline{\mathcal{I}_{a,l}}$ with respect to the $L^1$
norm, and the resulting Kullback–Leibler modulus of continuity via Pinsker's inequality.

## Main declarations

- `Papers.«arxiv-2608.30579».tailSecondMoment`, `Papers.«arxiv-2608.30579».rvTailSecondMoment`:
  centered tail second moment
  $L_X(R) = \mathbb{E}[(X - \mathbb{E}X)^2 \mathbf{1}_{\{|X - \mathbb{E}X| \ge R\}}]$
  on laws and random variables, with monotonicity, variance decomposition, tail decay, translation
  invariance, and Chebyshev un-smoothing
  (`Papers.«arxiv-2608.30579».tailSecondMoment_unconv_gaussianReal_le`).
- `Papers.«arxiv-2608.30579».weightedLebesgue`, `Papers.«arxiv-2608.30579».WeightedL1`,
  `Papers.«arxiv-2608.30579».weightedL1ToL1`, `Papers.«arxiv-2608.30579».smoothedPDFWeightedL1`,
  `Papers.«arxiv-2608.30579».gaussianPDFWeightedL1`: weighted Lebesgue measure
  $(1 + x^2)\,\mathrm{d}x$, weighted $L^1$ space $L^1_{1+x^2}$, continuous linear contraction into
  $L^1(\mathbb{R})$, and Gaussian-smoothed and Gaussian density representatives.
- `Papers.«arxiv-2608.30579».smoothedTailClass`,
  `Papers.«arxiv-2608.30579».closedSmoothedTailClass`,
  `Papers.«arxiv-2608.30579».gaussianReal_mem_smoothedTailClass`: the Gaussian-smoothed
  tail-controlled class $\mathcal{I}_{a,l}$, its $L^1_{1+x^2}$-closure
  $\overline{\mathcal{I}_{a,l}}$, and membership of centered Gaussian densities under
  fourth-moment Chebyshev control.
- `Papers.«arxiv-2608.30579».measureOfL1`, `Papers.«arxiv-2608.30579».l1FisherInfo`,
  `Papers.«arxiv-2608.30579».l1FisherInfoReal`,
  `Papers.«arxiv-2608.30579».measureOfL1_smoothedPDF`,
  `Papers.«arxiv-2608.30579».l1FisherInfoReal_eq_smoothedFisherInfo`,
  `Papers.«arxiv-2608.30579».gaussianSmoothedFisherInfo_le_inv`,
  `Papers.«arxiv-2608.30579».toReal_locationFisherInfo_conv_gaussianReal_le_inv`: measure
  realization, location Fisher information on $L^1(\mathbb{R})$, and the $a^{-1}$ convolution upper
  bound.
- `Papers.«arxiv-2608.30579».isCompact_smoothedTailClass`,
  `Papers.«arxiv-2608.30579».isClosed_smoothedTailClass`,
  `Papers.«arxiv-2608.30579».closedSmoothedTailClass_eq_smoothedTailClass`,
  `Papers.«arxiv-2608.30579».isCompact_closedSmoothedTailClass`,
  `Papers.«arxiv-2608.30579».isCompact_l1_closedSmoothedTailClass`,
  `Papers.«arxiv-2608.30579».continuousOn_l1FisherInfoReal_closedSmoothedTailClass`,
  `Papers.«arxiv-2608.30579».continuousOn_l1FisherInfo_closedSmoothedTailClass`,
  `Papers.«arxiv-2608.30579».tendsto_l1FisherInfoReal_of_tendsto_l1`,
  `Papers.«arxiv-2608.30579».tendsto_l1FisherInfo_of_tendsto_l1`,
  `Papers.«arxiv-2608.30579».uniformContinuousOn_l1FisherInfoReal_closedSmoothedTailClass`,
  `Papers.«arxiv-2608.30579».exists_klDiv_fisherInfo_modulus`,
  `Papers.«arxiv-2608.30579».tendsto_and_nonempty_closedSmoothedTailClass`: compactness of
  $\overline{\mathcal{I}_{a,l}}$, $L^1$-continuity of Fisher information, Kullback–Leibler modulus
  of continuity, and explicit intended-domain non-vacuity.

## Source correspondence

- Section 3.1 (Equations (3.1)–(3.4)): `weightedLebesgue`, `WeightedL1`, `weightedL1ToL1`,
  `tailSecondMoment`, `rvTailSecondMoment`, `smoothedTailClass`, `closedSmoothedTailClass`.
- `\label{thm:fisher-continuity}` and `\label{app:fisher-continuity}` (including `\label{A.7}` and
  `\label{5.11}`): `tailSecondMoment_unconv_gaussianReal_le`, `norm_weightedL1ToL1_le`,
  `isCompact_smoothedTailClass`, `isClosed_smoothedTailClass`,
  `closedSmoothedTailClass_eq_smoothedTailClass`, `isCompact_closedSmoothedTailClass`,
  `isCompact_l1_closedSmoothedTailClass`, `continuousOn_l1FisherInfo_closedSmoothedTailClass`,
  `continuousOn_l1FisherInfoReal_closedSmoothedTailClass`, `tendsto_l1FisherInfo_of_tendsto_l1`,
  `tendsto_l1FisherInfoReal_of_tendsto_l1`,
  `uniformContinuousOn_l1FisherInfoReal_closedSmoothedTailClass`.
- Section 3.2 (`\label{3.12}`): `gaussianReal_mem_smoothedTailClass`,
  `exists_klDiv_fisherInfo_modulus`.

See `README.md#formalization-notes` for notes on Appendix A Eq. (A.7) and
`Papers.«arxiv-2608.30579».tailSecondMoment_unconv_gaussianReal_le`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2608_30579

private lemma integrable_centered_sq {μ : Measure ℝ} [IsFiniteMeasure μ] (h2 : MemLp id 2 μ) :
    Integrable (fun x : ℝ ↦ (x - ∫ y, y ∂μ) ^ 2) μ :=
  (h2.sub (memLp_const (∫ y, y ∂μ))).integrable_sq

private lemma measurableSet_tail (m R : ℝ) : MeasurableSet {x : ℝ | R ≤ |x - m|} :=
  measurableSet_le measurable_const
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable

private lemma integral_id_conv_gaussianReal {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) (v : ℝ≥0) :
    ∫ y, y ∂(P₀ ∗ gaussianReal 0 v) = ∫ x, x ∂P₀ := by
  have hp_id : Integrable (fun x : ℝ ↦ x) P₀ := h2.integrable one_le_two
  have hg_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two
  have hm₁ : Integrable (fun p : ℝ × ℝ ↦ p.1) (P₀.prod (gaussianReal 0 v)) := by
    simpa [mul_one] using hp_id.mul_prod (integrable_const (1 : ℝ))
  have hm₂ : Integrable (fun p : ℝ × ℝ ↦ p.2) (P₀.prod (gaussianReal 0 v)) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod hg_id
  have hfst : ∫ p : ℝ × ℝ, p.1 ∂(P₀.prod (gaussianReal 0 v)) = ∫ x, x ∂P₀ := by
    have hmp : MeasurePreserving Prod.fst (P₀.prod (gaussianReal 0 v)) P₀ := measurePreserving_fst
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map measurable_fst.aemeasurable (f := fun x : ℝ ↦ x)
      aestronglyMeasurable_id).symm
  rw [Measure.conv, integral_map measurable_add.aemeasurable (f := fun y : ℝ ↦ y)
      aestronglyMeasurable_id, integral_add hm₁ hm₂, hfst,
    show ∫ p : ℝ × ℝ, p.2 ∂(P₀.prod (gaussianReal 0 v)) =
      ∫ p : ℝ × ℝ, (1 : ℝ) * p.2 ∂(P₀.prod (gaussianReal 0 v)) by simp,
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z : ℝ ↦ z), integral_id_gaussianReal]
  simp

/-! ### Weighted $L^1_{1+x^2}$ space and contractive embedding into $L^1(\mathbb{R})$ -/

section WeightedL1

/-- Quadratic-weighted Lebesgue measure $(1 + x^2)\,\mathrm{d}x$ on $\mathbb{R}$. -/
noncomputable def weightedLebesgue : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (1 + x ^ 2))

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».weightedLebesgue`. -/
lemma weightedLebesgue_def :
    weightedLebesgue = volume.withDensity (fun x ↦ ENNReal.ofReal (1 + x ^ 2)) := by rfl

/-- `weightedLebesgue` is $\sigma$-finite on $\mathbb{R}$. -/
instance instSigmaFiniteWeightedLebesgue : SigmaFinite weightedLebesgue := by
  rw [weightedLebesgue_def]; infer_instance

private lemma volume_le_weightedLebesgue : (volume : Measure ℝ) ≤ weightedLebesgue := by
  intro s
  let t := toMeasurable weightedLebesgue s
  calc volume s ≤ volume t := measure_mono (subset_toMeasurable _ _)
    _ = ∫⁻ _ in t, (1 : ℝ≥0∞) ∂volume := by simp
    _ ≤ ∫⁻ x in t, ENNReal.ofReal (1 + x ^ 2) ∂volume :=
        lintegral_mono fun x ↦ ENNReal.one_le_ofReal.mpr (by linarith [sq_nonneg x])
    _ = (volume.withDensity (fun x ↦ ENNReal.ofReal (1 + x ^ 2))) t :=
        (withDensity_apply _ (measurableSet_toMeasurable _ _)).symm
    _ = weightedLebesgue s := by rw [← weightedLebesgue_def, measure_toMeasurable]

/-- `weightedLebesgue` is absolutely continuous with respect to Lebesgue measure. -/
theorem weightedLebesgue_absolutelyContinuous_volume :
    weightedLebesgue ≪ (volume : Measure ℝ) := by
  rw [weightedLebesgue_def]; exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure is absolutely continuous with respect to `weightedLebesgue`. -/
theorem volume_absolutelyContinuous_weightedLebesgue :
    (volume : Measure ℝ) ≪ weightedLebesgue :=
  Measure.absolutelyContinuous_of_le volume_le_weightedLebesgue

/-- Almost-everywhere equivalence between `weightedLebesgue` and Lebesgue measure. -/
@[simp, grind =]
theorem ae_weightedLebesgue_iff {P : ℝ → Prop} :
    (∀ᵐ x ∂weightedLebesgue, P x) ↔ ∀ᵐ x ∂(volume : Measure ℝ), P x :=
  ⟨fun h ↦ volume_absolutelyContinuous_weightedLebesgue.ae_le h,
   fun h ↦ weightedLebesgue_absolutelyContinuous_volume.ae_le h⟩

/-- The weighted integrable Banach space $L^1_{1+x^2} = L^1(\mathbb{R}, (1 + x^2)\,\mathrm{d}x)$. -/
abbrev WeightedL1 : Type := Lp ℝ 1 weightedLebesgue

/-- Continuous linear contraction embedding $L^1_{1+x^2}$ into $L^1(\mathbb{R}, \mathrm{d}x)$. -/
noncomputable def weightedL1ToL1 : WeightedL1 →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using volume_le_weightedLebesgue)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».weightedL1ToL1`. -/
lemma weightedL1ToL1_def : weightedL1ToL1 =
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa using volume_le_weightedLebesgue) := by rfl

/-- `weightedL1ToL1 f` agrees almost everywhere with `f` under Lebesgue measure. -/
theorem coeFn_weightedL1ToL1 (f : WeightedL1) :
    (weightedL1ToL1 f : ℝ → ℝ) =ᵐ[volume] (f : ℝ → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa using volume_le_weightedLebesgue) f

/-- Contraction inequality $\|f\|_{L^1(\mathbb{R})} \le \|f\|_{L^1_{1+x^2}}$ for `f : WeightedL1`.
-/
theorem norm_weightedL1ToL1_le (f : WeightedL1) : ‖weightedL1ToL1 f‖ ≤ ‖f‖ := by
  have hop : ‖weightedL1ToL1‖ ≤ 1 := by
    simpa [weightedL1ToL1_def] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 1) (c := 1)
      ENNReal.one_ne_top (by simpa using volume_le_weightedLebesgue)
  exact (weightedL1ToL1.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) hop)

/-- The canonical embedding `weightedL1ToL1` is injective. -/
theorem weightedL1ToL1_injective : Function.Injective weightedL1ToL1 := fun f g hfg ↦
  Lp.ext_iff.mpr (ae_weightedLebesgue_iff.mpr ((coeFn_weightedL1ToL1 f).symm.trans
    ((Lp.ext_iff.mp hfg).trans (coeFn_weightedL1ToL1 g))))

private lemma memLp_of_integrable_one_add_sq {f : ℝ → ℝ}
    (hf_int : Integrable (fun y ↦ (1 + y ^ 2) * f y) volume) :
    MemLp f 1 weightedLebesgue := by
  rw [memLp_one_iff_integrable, weightedLebesgue_def, integrable_withDensity_iff_integrable_smul'
    (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hf_int.congr (ae_of_all _ fun y ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)])

/-- `gaussianSmoothedPDF P₀ a` belongs to $L^1_{1+x^2}$ under `MemLp id 2 P₀` and $a > 0$. -/
theorem memLp_gaussianSmoothedPDF_weightedLebesgue (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {a : ℝ} (ha : 0 < a) :
    MemLp (gaussianSmoothedPDF P₀ a) 1 weightedLebesgue :=
  memLp_of_integrable_one_add_sq (integrable_one_add_sq_mul_gaussianSmoothedPDF P₀ h2 ha)

/-- Element of `WeightedL1` representing `gaussianSmoothedPDF P₀ a` for $a > 0$. -/
noncomputable def smoothedPDFWeightedL1 (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {a : ℝ} (ha : 0 < a) : WeightedL1 :=
  (memLp_gaussianSmoothedPDF_weightedLebesgue P₀ h2 ha).toLp (gaussianSmoothedPDF P₀ a)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».smoothedPDFWeightedL1`. -/
lemma smoothedPDFWeightedL1_def (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {a : ℝ} (ha : 0 < a) : smoothedPDFWeightedL1 P₀ h2 ha =
      (memLp_gaussianSmoothedPDF_weightedLebesgue P₀ h2 ha).toLp (gaussianSmoothedPDF P₀ a) := by
  rfl

/-- `smoothedPDFWeightedL1 P₀ h2 ha` agrees a.e. with `gaussianSmoothedPDF P₀ a`. -/
theorem coeFn_smoothedPDFWeightedL1 (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {a : ℝ} (ha : 0 < a) :
    (smoothedPDFWeightedL1 P₀ h2 ha : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a :=
  ae_weightedLebesgue_iff.mp (memLp_gaussianSmoothedPDF_weightedLebesgue P₀ h2 ha).coeFn_toLp

/-- `gaussianPDFReal m v.toNNReal` belongs to $L^1_{1+x^2}$ for $v > 0$. -/
theorem memLp_gaussianPDFReal_weightedLebesgue (m : ℝ) {v : ℝ} (hv : 0 < v) :
    MemLp (gaussianPDFReal m v.toNNReal) 1 weightedLebesgue := by
  have hint_vol := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := m) (v := v.toNNReal) (Real.toNNReal_pos.mpr hv).ne').mp
    ((integrable_const (1 : ℝ)).add (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq)
  exact memLp_of_integrable_one_add_sq
    (hint_vol.congr (ae_of_all _ fun y ↦ by dsimp only [smul_eq_mul, Pi.add_apply, id_eq]; ring))

/-- Element of `WeightedL1` representing `gaussianPDFReal m v.toNNReal` for $v > 0$. -/
noncomputable def gaussianPDFWeightedL1 (m : ℝ) {v : ℝ} (hv : 0 < v) : WeightedL1 :=
  (memLp_gaussianPDFReal_weightedLebesgue m hv).toLp (gaussianPDFReal m v.toNNReal)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».gaussianPDFWeightedL1`. -/
lemma gaussianPDFWeightedL1_def (m : ℝ) {v : ℝ} (hv : 0 < v) : gaussianPDFWeightedL1 m hv =
      (memLp_gaussianPDFReal_weightedLebesgue m hv).toLp (gaussianPDFReal m v.toNNReal) := by rfl

/-- `gaussianPDFWeightedL1 m hv` agrees a.e. with `gaussianPDFReal m v.toNNReal`. -/
theorem coeFn_gaussianPDFWeightedL1 (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (gaussianPDFWeightedL1 m hv : ℝ → ℝ) =ᵐ[volume] gaussianPDFReal m v.toNNReal :=
  ae_weightedLebesgue_iff.mp (memLp_gaussianPDFReal_weightedLebesgue m hv).coeFn_toLp

end WeightedL1

/-! ### Gaussian-smoothed tail-controlled density class $\mathcal{I}_{a,l}$ -/

section SmoothedTailClass

/-- Gaussian-smoothed tail-controlled density class $\mathcal{I}_{a,l} \subseteq L^1_{1+x^2}$ at
smoothing variance $a$ and tail envelope $l$. -/
def smoothedTailClass (a : ℝ) (l : ℝ → ℝ) : Set WeightedL1 :=
  {p : WeightedL1 | ∃ P₀ : Measure ℝ, IsProbabilityMeasure P₀ ∧ MemLp id 2 P₀ ∧
    ∫ x, x ∂P₀ = 0 ∧
    (∀ R > 0, tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R ≤ l R) ∧
    (p : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a}

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».smoothedTailClass`. -/
lemma smoothedTailClass_def (a : ℝ) (l : ℝ → ℝ) :
    smoothedTailClass a l = {p : WeightedL1 | ∃ P₀ : Measure ℝ, IsProbabilityMeasure P₀ ∧
      MemLp id 2 P₀ ∧ ∫ x, x ∂P₀ = 0 ∧
      (∀ R > 0, tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R ≤ l R) ∧
      (p : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a} := by rfl

/-- Membership characterization for `Papers.«arxiv-2608.30579».smoothedTailClass`. -/
@[simp, grind =]
theorem mem_smoothedTailClass_iff {a : ℝ} {l : ℝ → ℝ} {p : WeightedL1} :
    p ∈ smoothedTailClass a l ↔ ∃ P₀ : Measure ℝ, IsProbabilityMeasure P₀ ∧ MemLp id 2 P₀ ∧
      ∫ x, x ∂P₀ = 0 ∧
      (∀ R > 0, tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R ≤ l R) ∧
      (p : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a := by rw [smoothedTailClass_def]; rfl

/-- Closure $\overline{\mathcal{I}_{a,l}} = \mathrm{cl}_{L^1_{1+x^2}}(\mathcal{I}_{a,l})$ of
`smoothedTailClass a l` in `WeightedL1`. -/
noncomputable def closedSmoothedTailClass (a : ℝ) (l : ℝ → ℝ) : Set WeightedL1 :=
  closure (smoothedTailClass a l)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».closedSmoothedTailClass`. -/
lemma closedSmoothedTailClass_def (a : ℝ) (l : ℝ → ℝ) :
    closedSmoothedTailClass a l = closure (smoothedTailClass a l) := by rfl

/-- `smoothedTailClass a l` is contained in `closedSmoothedTailClass a l`. -/
theorem subset_closedSmoothedTailClass (a : ℝ) (l : ℝ → ℝ) :
    smoothedTailClass a l ⊆ closedSmoothedTailClass a l := by
  rw [closedSmoothedTailClass_def]; exact subset_closure

/-- `smoothedPDFWeightedL1 P₀ h2 ha` belongs to `smoothedTailClass a l` whenever $P_0$ has mean
zero and $L_{P_0 * \mathcal{N}(0, a)}(R) \le l(R)$ for all $R > 0$. -/
theorem smoothedPDFWeightedL1_mem_smoothedTailClass (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) (hmean : ∫ x, x ∂P₀ = 0) {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (htail : ∀ R > 0, tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R ≤ l R) :
    smoothedPDFWeightedL1 P₀ h2 ha ∈ smoothedTailClass a l :=
  mem_smoothedTailClass_iff.mpr
    ⟨P₀, inferInstance, h2, hmean, htail, coeFn_smoothedPDFWeightedL1 P₀ h2 ha⟩

/-- Fourth-moment Chebyshev bound $L_{\mathcal{N}(m, v)}(R) \le 3 v^2 / R^2$ for $R > 0$. -/
theorem tailSecondMoment_gaussianReal_le (m : ℝ) (v : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    tailSecondMoment (gaussianReal m v) R ≤ 3 * (v : ℝ) ^ 2 / R ^ 2 := by
  set G := gaussianReal m v
  have hm : ∫ y, y ∂G = m := integral_id_gaussianReal
  have hm4 : Integrable (fun x : ℝ ↦ (x - m) ^ 4) G := by
    have h4 : Integrable (fun x : ℝ ↦ ‖x - m‖ ^ 4) G := by
      simpa using ((memLp_id_gaussianReal' (μ := m) (v := v) (4 : ℝ≥0∞) (by simp)).sub
        (memLp_const m)).integrable_norm_pow'
    exact h4.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
  rw [tailSecondMoment_def, hm]
  calc ∫ x in {x : ℝ | R ≤ |x - m|}, (x - m) ^ 2 ∂G
    _ ≤ ∫ x in {x : ℝ | R ≤ |x - m|}, (x - m) ^ 4 / R ^ 2 ∂G :=
        setIntegral_mono_on (integrable_centered_sq (memLp_id_gaussianReal 2) |>.congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [hm])).integrableOn
          (hm4.div_const (R ^ 2)).integrableOn (measurableSet_tail m R) fun x hx ↦ by
            have hR2 : R ^ 2 ≤ (x - m) ^ 2 := by
              rw [← sq_abs (x - m)]; exact pow_le_pow_left₀ hR.le hx 2
            rw [le_div_iff₀ (sq_pos_of_pos hR)]
            exact (mul_le_mul_of_nonneg_left hR2 (sq_nonneg _)).trans_eq (by ring)
    _ ≤ ∫ x, (x - m) ^ 4 / R ^ 2 ∂G := setIntegral_le_integral (hm4.div_const (R ^ 2))
        (ae_of_all _ fun _ ↦ div_nonneg (by positivity) (sq_nonneg R))
    _ = 3 * (v : ℝ) ^ 2 / R ^ 2 := by
        rw [integral_div, TauCeti.Probability.integral_sub_pow_four_gaussianReal]

private lemma gaussianSmoothedPDF_gaussianReal_ae_eq {a v : ℝ} (ha : 0 < a) (hav : a ≤ v) :
    gaussianSmoothedPDF (gaussianReal 0 (v - a).toNNReal) a =ᵐ[volume]
      gaussianPDFReal 0 v.toNNReal := by
  have hv : 0 < v := ha.trans_le hav
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hconv : gaussianReal 0 (v - a).toNNReal ∗ gaussianReal 0 a.toNNReal =
      gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_conv_gaussianReal, zero_add,
      ← Real.toNNReal_add (sub_nonneg.mpr hav) ha.le, sub_add_cancel]
  have hwd := (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF
    (P := gaussianReal 0 (v - a).toNNReal) ha).symm.trans
    (hconv.trans (gaussianReal_of_var_ne_zero 0 hv_ne))
  have hq_meas : Measurable (gaussianSmoothedPDF (gaussianReal 0 (v - a).toNNReal) a) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF _ ha y).continuousAt).measurable
  refine ((withDensity_eq_iff_of_sigmaFinite hq_meas.ennreal_ofReal.aemeasurable
    (measurable_gaussianPDF 0 v.toNNReal).aemeasurable).mp hwd).mono fun y hy ↦ ?_
  simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos _ ha y).le,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using congrArg ENNReal.toReal hy

/-- Any `q : WeightedL1` agreeing almost everywhere with `gaussianPDFReal 0 v.toNNReal`
($0 < a \le v \le M$) belongs to `smoothedTailClass a l` whenever $3 M^2 / R^2 \le l(R)$ for all
$R > 0$. -/
theorem mem_smoothedTailClass_of_ae_eq_gaussianPDFReal {a v M : ℝ} (ha : 0 < a) (hav : a ≤ v)
    (hvM : v ≤ M) {l : ℝ → ℝ} (hl : ∀ R > 0, 3 * M ^ 2 / R ^ 2 ≤ l R) {q : WeightedL1}
    (hq : (q : ℝ → ℝ) =ᵐ[volume] gaussianPDFReal 0 v.toNNReal) :
    q ∈ smoothedTailClass a l := by
  have hv : 0 < v := ha.trans_le hav
  refine mem_smoothedTailClass_iff.mpr ⟨gaussianReal 0 (v - a).toNNReal, inferInstance,
    memLp_id_gaussianReal 2, integral_id_gaussianReal, fun R hR ↦ ?_,
    hq.trans (gaussianSmoothedPDF_gaussianReal_ae_eq ha hav).symm⟩
  rw [gaussianReal_conv_gaussianReal, zero_add,
    ← Real.toNNReal_add (sub_nonneg.mpr hav) ha.le, sub_add_cancel]
  refine (tailSecondMoment_gaussianReal_le 0 v.toNNReal hR).trans ?_
  rw [Real.coe_toNNReal _ hv.le]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvM 2) (by positivity))
    (sq_nonneg R)).trans (hl R hR)

/-- For $0 < a \le v \le M$, the centered Gaussian density `gaussianPDFWeightedL1 0` of variance
$v$ belongs to `smoothedTailClass a l` whenever $3 M^2 / R^2 \le l(R)$ for all $R > 0$. -/
theorem gaussianReal_mem_smoothedTailClass {a v M : ℝ} (ha : 0 < a) (hav : a ≤ v) (hvM : v ≤ M)
    {l : ℝ → ℝ} (hl : ∀ R > 0, 3 * M ^ 2 / R ^ 2 ≤ l R) :
    gaussianPDFWeightedL1 0 (ha.trans_le hav) ∈ smoothedTailClass a l :=
  mem_smoothedTailClass_of_ae_eq_gaussianPDFReal ha hav hvM hl
    (coeFn_gaussianPDFWeightedL1 0 (ha.trans_le hav))

end SmoothedTailClass

/-! ### Fisher-information functional on $L^1(\mathbb{R})$ -/

section L1FisherInfo

/-- Borel measure `volume.withDensity (fun x ↦ ENNReal.ofReal (p x))` associated to
`p : Lp ℝ 1 (volume : Measure ℝ)`. -/
noncomputable def measureOfL1 (p : Lp ℝ 1 (volume : Measure ℝ)) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (p x))

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».measureOfL1`. -/
lemma measureOfL1_def (p : Lp ℝ 1 (volume : Measure ℝ)) :
    measureOfL1 p = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by rfl

/-- `measureOfL1` maps `0` to the zero measure. -/
@[simp, grind =]
theorem measureOfL1_zero : measureOfL1 0 = 0 := by
  rw [measureOfL1_def]
  have hz : (fun x ↦ ENNReal.ofReal ((0 : Lp ℝ 1 (volume : Measure ℝ)) x)) =ᵐ[volume] 0 :=
    (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).mono fun x hx ↦ by
      change ENNReal.ofReal ((0 : Lp ℝ 1 (volume : Measure ℝ)) x) = 0
      rw [hx]; simp
  rw [withDensity_congr_ae hz, withDensity_zero]

/-- Extended-real location Fisher information $J(p) \in [0, \infty]$ of
`p : Lp ℝ 1 (volume : Measure ℝ)`. -/
noncomputable def l1FisherInfo (p : Lp ℝ 1 (volume : Measure ℝ)) : ℝ≥0∞ :=
  locationFisherInfo (measureOfL1 p)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».l1FisherInfo`. -/
lemma l1FisherInfo_def (p : Lp ℝ 1 (volume : Measure ℝ)) :
    l1FisherInfo p = locationFisherInfo (measureOfL1 p) := by rfl

/-- Real-valued location Fisher information `(l1FisherInfo p).toReal` of
`p : Lp ℝ 1 (volume : Measure ℝ)`. -/
noncomputable def l1FisherInfoReal (p : Lp ℝ 1 (volume : Measure ℝ)) : ℝ :=
  (l1FisherInfo p).toReal

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».l1FisherInfoReal`. -/
lemma l1FisherInfoReal_def (p : Lp ℝ 1 (volume : Measure ℝ)) :
    l1FisherInfoReal p = (l1FisherInfo p).toReal := by rfl

private lemma measureOfL1_eq_withDensity_of_ae_eq {p : Lp ℝ 1 (volume : Measure ℝ)} {f : ℝ → ℝ}
    (hf : (p : ℝ → ℝ) =ᵐ[volume] f) :
    measureOfL1 p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  rw [measureOfL1_def]
  exact withDensity_congr_ae (hf.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)

/-- If `p : WeightedL1` agrees a.e. with `gaussianSmoothedPDF P₀ a` ($a > 0$), then
`measureOfL1 (weightedL1ToL1 p) = P₀ ∗ gaussianReal 0 a.toNNReal`. -/
theorem measureOfL1_smoothedPDF {P₀ : Measure ℝ} [IsProbabilityMeasure P₀] {p : WeightedL1}
    {a : ℝ} (hp : (p : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a) (ha : 0 < a) :
    measureOfL1 (weightedL1ToL1 p) = P₀ ∗ gaussianReal 0 a.toNNReal :=
  (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 p).trans hp)).trans
    (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm

/-- Extended-real Fisher information of a Gaussian-smoothed density in `WeightedL1` equals
`ENNReal.ofReal (gaussianSmoothedFisherInfo P₀ a)`. -/
theorem l1FisherInfo_eq_smoothedFisherInfo {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {p : WeightedL1} {a : ℝ} (hp : (p : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a)
    (ha : 0 < a) :
    l1FisherInfo (weightedL1ToL1 p) = ENNReal.ofReal (gaussianSmoothedFisherInfo P₀ a) := by
  rw [l1FisherInfo_def, measureOfL1_smoothedPDF hp ha,
    locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ha]

/-- Nonnegativity of `ProbabilityTheory.gaussianSmoothedFisherInfo` for $a > 0$. -/
theorem gaussianSmoothedFisherInfo_nonneg (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {a : ℝ}
    (ha : 0 < a) : 0 ≤ gaussianSmoothedFisherInfo P₀ a := by
  rw [gaussianSmoothedFisherInfo_def]
  exact integral_nonneg fun y ↦ div_nonneg (sq_nonneg _) (gaussianSmoothedPDF_pos P₀ ha y).le

/-- Real-valued Fisher information of a Gaussian-smoothed density in `WeightedL1` equals
`gaussianSmoothedFisherInfo P₀ a`. -/
theorem l1FisherInfoReal_eq_smoothedFisherInfo {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {p : WeightedL1} {a : ℝ} (hp : (p : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a)
    (ha : 0 < a) :
    l1FisherInfoReal (weightedL1ToL1 p) = gaussianSmoothedFisherInfo P₀ a := by
  rw [l1FisherInfoReal_def, l1FisherInfo_eq_smoothedFisherInfo hp ha,
    ENNReal.toReal_ofReal (gaussianSmoothedFisherInfo_nonneg P₀ ha)]

/-- `measureOfL1 (weightedL1ToL1 (gaussianPDFWeightedL1 m hv)) = gaussianReal m v.toNNReal`. -/
theorem measureOfL1_gaussianPDFWeightedL1 (m : ℝ) {v : ℝ} (hv : 0 < v) :
    measureOfL1 (weightedL1ToL1 (gaussianPDFWeightedL1 m hv)) = gaussianReal m v.toNNReal := by
  rw [measureOfL1_eq_withDensity_of_ae_eq
      ((coeFn_weightedL1ToL1 _).trans (coeFn_gaussianPDFWeightedL1 m hv)),
    gaussianReal_of_var_ne_zero m (Real.toNNReal_pos.mpr hv).ne']; rfl

/-- Extended-real Fisher information of `gaussianPDFWeightedL1 m hv` equals `(v.toNNReal)⁻¹`. -/
theorem l1FisherInfo_gaussianPDFWeightedL1 (m : ℝ) {v : ℝ} (hv : 0 < v) :
    l1FisherInfo (weightedL1ToL1 (gaussianPDFWeightedL1 m hv)) = (v.toNNReal : ℝ≥0∞)⁻¹ := by
  rw [l1FisherInfo_def, measureOfL1_gaussianPDFWeightedL1 m hv, locationFisherInfo_gaussianReal]

/-- Real-valued Fisher information of `gaussianPDFWeightedL1 m hv` equals $v^{-1}$. -/
theorem l1FisherInfoReal_gaussianPDFWeightedL1 (m : ℝ) {v : ℝ} (hv : 0 < v) :
    l1FisherInfoReal (weightedL1ToL1 (gaussianPDFWeightedL1 m hv)) = v⁻¹ := by
  rw [l1FisherInfoReal_def, l1FisherInfo_gaussianPDFWeightedL1 m hv, ENNReal.toReal_inv,
    ENNReal.coe_toReal, Real.coe_toNNReal _ hv.le]

/-- Convolution Fisher-information upper bound $J(P_0 * \mathcal{N}(0, a)) \le a^{-1}$ for every
Borel probability measure $P_0$ on $\mathbb{R}$ and $a > 0$. -/
theorem gaussianSmoothedFisherInfo_le_inv (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {a : ℝ}
    (ha : 0 < a) : gaussianSmoothedFisherInfo P₀ a ≤ a⁻¹ := by
  have ha_ne : a.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  let K : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) ^ 2 / a ^ 2 * gaussianPDFReal p.1 a.toNNReal p.2
  have hK_meas : Measurable K := by
    dsimp only [K]; simp_rw [gaussianPDFReal_toNNReal_of_pos ha]; fun_prop
  have hK_nn (p : ℝ × ℝ) : 0 ≤ K p :=
    mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg a)) (gaussianPDFReal_nonneg _ _ _)
  have hslice_int (x : ℝ) : Integrable (fun y ↦ K (x, y)) volume := by
    have hg : Integrable (fun y ↦ (y - x) ^ 2 / a ^ 2) (gaussianReal x a.toNNReal) :=
      ((integrable_centered_sq (memLp_id_gaussianReal 2)).congr
        (ae_of_all _ fun y ↦ by dsimp only; rw [integral_id_gaussianReal])).div_const (a ^ 2)
    exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := x) (v := a.toNNReal) ha_ne).mp hg).congr (ae_of_all _ fun y ↦ by
        dsimp only [K, smul_eq_mul]; ring)
  have hslice_eq (x : ℝ) : ∫ y, K (x, y) = a⁻¹ := by
    have hwd : ∫ y, (y - x) ^ 2 / a ^ 2 ∂gaussianReal x a.toNNReal = ∫ y, K (x, y) := by
      rw [gaussianReal_of_var_ne_zero x ha_ne,
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF x a.toNNReal)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only [K, gaussianPDF, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]; ring)
    rw [← hwd, integral_div, show ∫ y, (y - x) ^ 2 ∂gaussianReal x a.toNNReal =
        Var[id; gaussianReal x a.toNNReal] by
      rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]
      rw [integral_id_gaussianReal], variance_id_gaussianReal, Real.coe_toNNReal _ ha.le]
    field_simp [ha.ne']
  have hK_prod : Integrable K (P₀.prod volume) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hK_meas.eNorm.aemeasurable]
    have hinner (x : ℝ) : ∫⁻ y, ‖K (x, y)‖ₑ ∂volume = ENNReal.ofReal a⁻¹ := by
      rw [lintegral_congr fun y ↦ Real.eNorm_of_nonneg (hK_nn (x, y)),
        ← ofReal_integral_eq_lintegral_ofReal (hslice_int x) (ae_of_all _ fun y ↦ hK_nn (x, y)),
        hslice_eq x]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  rw [gaussianSmoothedFisherInfo_def]
  have hfub : ∫ y, ∫ x, K (x, y) ∂P₀ = a⁻¹ := by
    rw [← integral_prod_symm K hK_prod, integral_prod K hK_prod]
    simp_rw [hslice_eq]; rw [integral_const, probReal_univ, one_smul]
  exact (integral_mono (integrable_gaussianSmoothedFisherInfo P₀ ha) hK_prod.integral_prod_right
    (deriv_gaussianSmoothedPDF_sq_div_le P₀ ha)).trans_eq hfub

/-- Real-valued `locationFisherInfo` upper bound
`(locationFisherInfo (P₀ ∗ gaussianReal 0 a.toNNReal)).toReal ≤ a⁻¹` for $a > 0$. -/
theorem toReal_locationFisherInfo_conv_gaussianReal_le_inv (P₀ : Measure ℝ)
    [IsProbabilityMeasure P₀] {a : ℝ} (ha : 0 < a) :
    (locationFisherInfo (P₀ ∗ gaussianReal 0 a.toNNReal)).toReal ≤ a⁻¹ := by
  rw [locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ha,
    ENNReal.toReal_ofReal (gaussianSmoothedFisherInfo_nonneg P₀ ha)]
  exact gaussianSmoothedFisherInfo_le_inv P₀ ha

end L1FisherInfo

/-! ### Compactness of $\overline{\mathcal{I}_{a,l}}$ and $L^1$-continuity of Fisher information -/

section FisherContinuity

private lemma continuous_smoothedPDF (μ : Measure ℝ) [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : 0 < τ) : Continuous (gaussianSmoothedPDF μ τ) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_gaussianSmoothedPDF μ hτ y).continuousAt

private lemma tendsto_integral_of_weak_converge {Q : ℕ → ProbabilityMeasure ℝ}
    {Q₀ : ProbabilityMeasure ℝ} (hQ : Tendsto Q atTop (𝓝 Q₀)) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun k ↦ ∫ x, f x ∂(Q k : Measure ℝ)) atTop (𝓝 (∫ x, f x ∂(Q₀ : Measure ℝ))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ)
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)

private lemma tendsto_gaussianSmoothedPDF_of_weak_converge {Q : ℕ → ProbabilityMeasure ℝ}
    {Q₀ : ProbabilityMeasure ℝ} (hQ : Tendsto Q atTop (𝓝 Q₀)) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    Tendsto (fun k ↦ gaussianSmoothedPDF (Q k : Measure ℝ) τ y) atTop
      (𝓝 (gaussianSmoothedPDF (Q₀ : Measure ℝ) τ y)) := by
  have hcont : Continuous (fun x : ℝ ↦ gaussianPDFReal x τ.toNNReal y) := by
    simp_rw [gaussianPDFReal_toNNReal_of_pos hτ]; fun_prop
  have hbdd : ∀ x : ℝ, ‖gaussianPDFReal x τ.toNNReal y‖ ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ :=
    fun x ↦ by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_toNNReal_of_pos hτ]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  simpa [gaussianSmoothedPDF_def] using tendsto_integral_of_weak_converge hQ hcont hbdd

private lemma abs_mul_exp_neg_half_sq_le_one (u : ℝ) : |u| * Real.exp (-u ^ 2 / 2) ≤ 1 := by
  have h1 : |u| ≤ Real.exp (u ^ 2 / 2) :=
    (by nlinarith [sq_nonneg (|u| - 1), sq_abs u] : |u| ≤ u ^ 2 / 2 + 1).trans
      (Real.add_one_le_exp (u ^ 2 / 2))
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, show u ^ 2 / 2 + -u ^ 2 / 2 = 0 by ring, Real.exp_zero])

private lemma tendsto_deriv_gaussianSmoothedPDF_of_weak_converge {Q : ℕ → ProbabilityMeasure ℝ}
    {Q₀ : ProbabilityMeasure ℝ} (hQ : Tendsto Q atTop (𝓝 Q₀)) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Tendsto (fun k ↦ deriv (gaussianSmoothedPDF (Q k : Measure ℝ) a) y) atTop
      (𝓝 (deriv (gaussianSmoothedPDF (Q₀ : Measure ℝ) a) y)) := by
  have hcont : Continuous (fun x : ℝ ↦ (x - y) / a * gaussianPDFReal x a.toNNReal y) := by
    simp_rw [gaussianPDFReal_toNNReal_of_pos ha]; fun_prop
  have hbdd : ∀ x : ℝ, ‖(x - y) / a * gaussianPDFReal x a.toNNReal y‖ ≤
      (Real.sqrt a)⁻¹ * (Real.sqrt (2 * Real.pi * a))⁻¹ := fun x ↦ by
    set u := (x - y) / Real.sqrt a
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hu_sq : -(y - x) ^ 2 / (2 * a) = -u ^ 2 / 2 := by
      dsimp only [u]; rw [div_pow, Real.sq_sqrt ha.le]; ring
    have hu_div : |(x - y) / a| = (Real.sqrt a)⁻¹ * |u| := by
      dsimp only [u]
      rw [abs_div, abs_div, abs_of_pos ha, abs_of_pos hsa, div_eq_mul_inv, div_eq_mul_inv]
      calc |x - y| * a⁻¹ = |x - y| * (Real.sqrt a * Real.sqrt a)⁻¹ := by
            rw [Real.mul_self_sqrt ha.le]
        _ = (Real.sqrt a)⁻¹ * (|x - y| * (Real.sqrt a)⁻¹) := by rw [mul_inv]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal_toNNReal_of_pos ha, hu_div, hu_sq,
      show (Real.sqrt a)⁻¹ * |u| * ((Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (-u ^ 2 / 2)) =
        (Real.sqrt a)⁻¹ * (Real.sqrt (2 * Real.pi * a))⁻¹ * (|u| * Real.exp (-u ^ 2 / 2)) by ring]
    exact mul_le_of_le_one_right (by positivity) (abs_mul_exp_neg_half_sq_le_one u)
  simpa [deriv_gaussianSmoothedPDF _ ha y] using tendsto_integral_of_weak_converge hQ hcont hbdd

private lemma score_sq_div_le_const_mul_gaussianSmoothedPDF (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (deriv (gaussianSmoothedPDF μ a) y) ^ 2 / gaussianSmoothedPDF μ a y ≤
      (4 * Real.sqrt 2 / a) * gaussianSmoothedPDF μ (2 * a) y := by
  have h2a : 0 < 2 * a := by positivity
  have hkern : ∀ x : ℝ, (x - y) ^ 2 / a ^ 2 * gaussianPDFReal x a.toNNReal y ≤
      (4 * Real.sqrt 2 / a) * gaussianPDFReal x (2 * a).toNNReal y := fun x ↦ by
    set w := (y - x) ^ 2 / (4 * a)
    have hw_exp : w * Real.exp (-w) ≤ 1 :=
      (mul_le_mul_of_nonneg_right ((by linarith : w ≤ w + 1).trans (Real.add_one_le_exp w))
        (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    have hsqrt_id : (Real.sqrt (2 * Real.pi * a))⁻¹ =
        Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * a)))⁻¹ := by
      rw [show 2 * Real.pi * (2 * a) = 2 * (2 * Real.pi * a) by ring,
        Real.sqrt_mul zero_le_two, mul_inv]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr (by positivity)).ne']
    rw [gaussianPDFReal_toNNReal_of_pos ha, gaussianPDFReal_toNNReal_of_pos h2a, hsqrt_id,
      show -(y - x) ^ 2 / (2 * a) = -w + (-w) by dsimp only [w]; field_simp [ha.ne']; ring,
      show -(y - x) ^ 2 / (2 * (2 * a)) = -w by dsimp only [w]; ring, Real.exp_add,
      show (x - y) ^ 2 / a ^ 2 *
          (Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * a)))⁻¹ *
            (Real.exp (-w) * Real.exp (-w))) =
        (4 * Real.sqrt 2 / a) * ((Real.sqrt (2 * Real.pi * (2 * a)))⁻¹ * Real.exp (-w)) *
          (w * Real.exp (-w)) by dsimp only [w]; field_simp [ha.ne']; ring]
    exact mul_le_of_le_one_right (by positivity) hw_exp
  have hint : Integrable (fun x ↦ (x - y) ^ 2 / a ^ 2 * gaussianPDFReal x a.toNNReal y) μ :=
    ((integrable_gaussianPDFReal_left μ h2a y).const_mul (4 * Real.sqrt 2 / a)).mono'
      (by simp_rw [gaussianPDFReal_toNNReal_of_pos ha]; fun_prop)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))]
        exact hkern x)
  exact (deriv_gaussianSmoothedPDF_sq_div_le μ ha y).trans
    ((integral_mono hint ((integrable_gaussianPDFReal_left μ h2a y).const_mul _) hkern).trans_eq
      (by rw [integral_const_mul, gaussianSmoothedPDF_def]))

private lemma eventually_integral_gt_sub {h : ℕ → ℝ → ℝ} {h₀ : ℝ → ℝ}
    (hm : ∀ k, Measurable (h k)) (hi : ∀ k, Integrable (h k) volume)
    (hi₀ : Integrable h₀ volume) (hnn : ∀ k y, 0 ≤ h k y) (hnn₀ : ∀ y, 0 ≤ h₀ y)
    (hpt : ∀ y, Tendsto (fun k ↦ h k y) atTop (𝓝 (h₀ y))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (∫ y, h₀ y) - ε < ∫ y, h k y := by
  rcases lt_or_ge ((∫ y, h₀ y) - ε) 0 with hneg | hge
  · exact Eventually.of_forall fun k ↦ hneg.trans_le (integral_nonneg (hnn k))
  · have hlt : ENNReal.ofReal ((∫ y, h₀ y) - ε) < ENNReal.ofReal (∫ y, h₀ y) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hfatou : ENNReal.ofReal (∫ y, h₀ y) ≤
        liminf (fun k ↦ ENNReal.ofReal (∫ y, h k y)) atTop := by
      rw [ofReal_integral_eq_lintegral_ofReal hi₀ (ae_of_all _ hnn₀)]
      have hlim_eq : ∀ y, ENNReal.ofReal (h₀ y) =
          liminf (fun k ↦ ENNReal.ofReal (h k y)) atTop := fun y ↦
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpt y)).liminf_eq.symm
      simp_rw [hlim_eq]
      refine (lintegral_liminf_le fun k ↦ (hm k).ennreal_ofReal).trans_eq ?_
      congr 1; ext k
      exact (ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all _ (hnn k))).symm
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hfatou)] with k hk
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hge).mp hk

private lemma tendsto_gaussianSmoothedFisherInfo_of_weak_converge {Q : ℕ → ProbabilityMeasure ℝ}
    {Q₀ : ProbabilityMeasure ℝ} (hQ : Tendsto Q atTop (𝓝 Q₀)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k ↦ gaussianSmoothedFisherInfo (Q k : Measure ℝ) a) atTop
      (𝓝 (gaussianSmoothedFisherInfo (Q₀ : Measure ℝ) a)) := by
  have h2a : 0 < 2 * a := by positivity
  set C := 4 * Real.sqrt 2 / a
  let f : ℕ → ℝ → ℝ := fun k y ↦ (deriv (gaussianSmoothedPDF (Q k : Measure ℝ) a) y) ^ 2 /
    gaussianSmoothedPDF (Q k : Measure ℝ) a y
  let f₀ : ℝ → ℝ := fun y ↦ (deriv (gaussianSmoothedPDF (Q₀ : Measure ℝ) a) y) ^ 2 /
    gaussianSmoothedPDF (Q₀ : Measure ℝ) a y
  let G : ℕ → ℝ → ℝ := fun k y ↦ C * gaussianSmoothedPDF (Q k : Measure ℝ) (2 * a) y
  let G₀ : ℝ → ℝ := fun y ↦ C * gaussianSmoothedPDF (Q₀ : Measure ℝ) (2 * a) y
  have hf_meas (k : ℕ) : Measurable (f k) :=
    (((continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_gaussianSmoothedPDF _ ha y).continuousAt).pow 2).div
        (continuous_smoothedPDF _ ha) fun y ↦ (gaussianSmoothedPDF_pos _ ha y).ne').measurable
  have hG_meas (k : ℕ) : Measurable (G k) :=
    (continuous_const.mul (continuous_smoothedPDF _ h2a)).measurable
  have hf_int (k : ℕ) : Integrable (f k) volume := integrable_gaussianSmoothedFisherInfo _ ha
  have hf₀_int : Integrable f₀ volume := integrable_gaussianSmoothedFisherInfo _ ha
  have hG_int (k : ℕ) : Integrable (G k) volume :=
    (integrable_gaussianSmoothedPDF _ h2a).const_mul C
  have hG₀_int : Integrable G₀ volume := (integrable_gaussianSmoothedPDF _ h2a).const_mul C
  have hf_pt (y : ℝ) : Tendsto (fun k ↦ f k y) atTop (𝓝 (f₀ y)) :=
    ((tendsto_deriv_gaussianSmoothedPDF_of_weak_converge hQ ha y).pow 2).div
      (tendsto_gaussianSmoothedPDF_of_weak_converge hQ ha y)
      (gaussianSmoothedPDF_pos _ ha y).ne'
  have hG_pt (y : ℝ) : Tendsto (fun k ↦ G k y) atTop (𝓝 (G₀ y)) :=
    (tendsto_gaussianSmoothedPDF_of_weak_converge hQ h2a y).const_mul C
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlow := eventually_integral_gt_sub hf_meas hf_int hf₀_int
    (fun _ y ↦ div_nonneg (sq_nonneg _) (gaussianSmoothedPDF_pos _ ha y).le)
    (fun y ↦ div_nonneg (sq_nonneg _) (gaussianSmoothedPDF_pos _ ha y).le) hf_pt hε
  have hupp := eventually_integral_gt_sub
    (h := fun k y ↦ G k y - f k y) (h₀ := fun y ↦ G₀ y - f₀ y)
    (fun k ↦ (hG_meas k).sub (hf_meas k)) (fun k ↦ (hG_int k).sub (hf_int k))
    (hG₀_int.sub hf₀_int)
    (fun k y ↦ sub_nonneg.mpr (score_sq_div_le_const_mul_gaussianSmoothedPDF _ ha y))
    (fun y ↦ sub_nonneg.mpr (score_sq_div_le_const_mul_gaussianSmoothedPDF _ ha y))
    (fun y ↦ (hG_pt y).sub (hf_pt y)) hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlow.and hupp)
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN k hk
  have hint_G (k' : ℕ) : ∫ y, G k' y = C := by
    dsimp only [G]; rw [integral_const_mul, integral_gaussianSmoothedPDF_eq_one _ h2a, mul_one]
  have hint_G₀ : ∫ y, G₀ y = C := by
    dsimp only [G₀]; rw [integral_const_mul, integral_gaussianSmoothedPDF_eq_one _ h2a, mul_one]
  rw [integral_sub hG₀_int hf₀_int, integral_sub (hG_int k) (hf_int k), hint_G₀, hint_G k] at h2
  rw [Real.dist_eq, gaussianSmoothedFisherInfo_def, gaussianSmoothedFisherInfo_def]
  change |(∫ y, f k y) - ∫ y, f₀ y| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma abs_sub_clamp_le_sq_div {K : ℝ} (hK : 0 < K) (x : ℝ) :
    |x - max (-K) (min x K)| ≤ x ^ 2 / K := by
  rcases lt_trichotomy x (-K) with hlt | rfl | hgt
  · rw [min_eq_left (by linarith), max_eq_left hlt.le, sub_neg_eq_add,
      abs_of_neg (by linarith), le_div_iff₀ hK]
    nlinarith [sq_nonneg (x + K / 2)]
  · rw [min_eq_left (by linarith : -K ≤ K), max_self, sub_self, abs_zero]; positivity
  · rcases le_or_gt x K with hle | hgt'
    · rw [min_eq_left hle, max_eq_right hgt.le, sub_self, abs_zero]
      exact div_nonneg (sq_nonneg x) hK.le
    · rw [min_eq_right hgt'.le, max_eq_right (by linarith), abs_of_pos (by linarith),
        le_div_iff₀ hK]
      nlinarith [sq_nonneg (x - K / 2)]

private lemma abs_integral_sub_clamp_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {M₂ K : ℝ} (hK : 0 < K) (hsq : ∫ x, x ^ 2 ∂μ ≤ M₂) :
    |(∫ x, x ∂μ) - ∫ x, max (-K) (min x K) ∂μ| ≤ M₂ / K := by
  have hx_int : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  have hcl_int : Integrable (fun x : ℝ ↦ max (-K) (min x K)) μ :=
    (integrable_const K).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)
  rw [← integral_sub hx_int hcl_int]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hx_int.sub hcl_int).abs
    (h2.integrable_sq.div_const K) (abs_sub_clamp_le_sq_div hK)).trans ?_)
  rw [integral_div]; exact div_le_div_of_nonneg_right hsq hK.le

private lemma memLp_two_and_mean_zero_of_weak_converge {Q : ℕ → ProbabilityMeasure ℝ}
    {Q₀ : ProbabilityMeasure ℝ} (hQ : Tendsto Q atTop (𝓝 Q₀))
    (h2_k : ∀ k, MemLp id 2 (Q k : Measure ℝ)) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hsq_le : ∀ k, ∫ x, x ^ 2 ∂(Q k : Measure ℝ) ≤ M₂)
    (hmean_k : ∀ k, ∫ x, x ∂(Q k : Measure ℝ) = 0) :
    MemLp id 2 (Q₀ : Measure ℝ) ∧ ∫ x, x ∂(Q₀ : Measure ℝ) = 0 := by
  let P₀ : Measure ℝ := (Q₀ : Measure ℝ)
  have htrunc_le : ∀ m : ℕ, ∫ x, min (x ^ 2) (m : ℝ) ∂P₀ ≤ M₂ := fun m ↦ by
    have hcont : Continuous (fun x : ℝ ↦ min (x ^ 2) (m : ℝ)) := by fun_prop
    have hbdd : ∀ x : ℝ, ‖min (x ^ 2) (m : ℝ)‖ ≤ (m : ℝ) := fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (sq_nonneg x) (Nat.cast_nonneg m))]; exact min_le_right _ _
    exact le_of_tendsto (tendsto_integral_of_weak_converge hQ hcont hbdd)
      (Eventually.of_forall fun k ↦ (integral_mono ((integrable_const (m : ℝ)).mono'
        hcont.aestronglyMeasurable (ae_of_all _ hbdd)) (h2_k k).integrable_sq
        fun _ ↦ min_le_left _ _).trans (hsq_le k))
  have hl_le : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂P₀ ≤ ENNReal.ofReal M₂ := by
    have hsup : ∀ x : ℝ, ENNReal.ofReal (x ^ 2) =
        ⨆ m : ℕ, ENNReal.ofReal (min (x ^ 2) (m : ℝ)) := fun x ↦ by
      refine le_antisymm ?_ (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      calc ENNReal.ofReal (x ^ 2)
        _ = ENNReal.ofReal (min (x ^ 2) (Nat.ceil (x ^ 2) : ℝ)) := by
            rw [min_eq_left (Nat.le_ceil _)]
        _ ≤ ⨆ m : ℕ, ENNReal.ofReal (min (x ^ 2) (m : ℝ)) :=
            le_iSup (fun m : ℕ ↦ ENNReal.ofReal (min (x ^ 2) (m : ℝ))) (Nat.ceil (x ^ 2))
    simp_rw [hsup]
    rw [lintegral_iSup (fun m ↦ (by fun_prop : Continuous fun x : ℝ ↦
      min (x ^ 2) (m : ℝ)).measurable.ennreal_ofReal)
      (fun _ _ hm x ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hm)))]
    refine iSup_le fun m ↦ ?_
    have hm_int : Integrable (fun x : ℝ ↦ min (x ^ 2) (m : ℝ)) P₀ :=
      (integrable_const (m : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg x) (Nat.cast_nonneg m))]; exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hm_int
      (ae_of_all _ fun x ↦ le_min (sq_nonneg x) (Nat.cast_nonneg m))]
    exact ENNReal.ofReal_le_ofReal (htrunc_le m)
  have hsq₀_int : Integrable (fun x : ℝ ↦ x ^ 2) P₀ := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun x ↦ Real.eNorm_of_nonneg (sq_nonneg x)]
    exact hl_le.trans_lt ENNReal.ofReal_lt_top
  have h2₀ : MemLp id 2 P₀ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq₀_int
  have hsq₀_le : ∫ x, x ^ 2 ∂P₀ ≤ M₂ := by
    rwa [← ENNReal.ofReal_le_ofReal_iff hM₂,
      ofReal_integral_eq_lintegral_ofReal hsq₀_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine ⟨h2₀, abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)⟩
  rw [zero_add]
  let K : ℝ := M₂ / (ε / 3) + 1
  have hK : 0 < K := by positivity
  have hMK : M₂ / K < ε / 3 := by
    rw [div_lt_iff₀ hK]
    have h1 : (ε / 3) * K = M₂ + ε / 3 := by dsimp only [K]; field_simp [hε.ne']
    linarith
  have hcl_lim : |∫ x, max (-K) (min x K) ∂P₀| ≤ M₂ / K :=
    le_of_tendsto (tendsto_integral_of_weak_converge hQ (by fun_prop) fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩).abs
      (Eventually.of_forall fun k ↦ by
        have hk := abs_integral_sub_clamp_le (h2_k k) hK (hsq_le k)
        rwa [hmean_k k, zero_sub, abs_neg] at hk)
  have htri := (abs_add_le (∫ x, x ∂P₀ - ∫ x, max (-K) (min x K) ∂P₀)
    (∫ x, max (-K) (min x K) ∂P₀)).trans (add_le_add (abs_integral_sub_clamp_le h2₀ hK hsq₀_le)
      hcl_lim)
  rw [sub_add_cancel] at htri; linarith

private lemma tailSecondMoment_conv_eq_setIntegral_smoothedPDF {P₀ : Measure ℝ}
    [IsProbabilityMeasure P₀] (h2 : MemLp id 2 P₀) (hmean : ∫ x, x ∂P₀ = 0) {a : ℝ}
    (ha : 0 < a) (R : ℝ) :
    tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R =
      ∫ y in {y : ℝ | R ≤ |y|}, y ^ 2 * gaussianSmoothedPDF P₀ a y := by
  have hm : ∫ y, y ∂(P₀ ∗ gaussianReal 0 a.toNNReal) = 0 :=
    (integral_id_conv_gaussianReal h2 a.toNNReal).trans hmean
  have hS : MeasurableSet {y : ℝ | R ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hq_meas : Measurable (gaussianSmoothedPDF P₀ a) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF P₀ ha y).continuousAt).measurable
  rw [tailSecondMoment_def, hm]; simp only [sub_zero]
  rw [conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha, restrict_withDensity hS,
    integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos P₀ ha y).le,
      mul_comm])

private lemma norm_weightedL1_sub_eq_integral {f g : WeightedL1} {u v : ℝ → ℝ}
    (hu : (f : ℝ → ℝ) =ᵐ[volume] u) (hv : (g : ℝ → ℝ) =ᵐ[volume] v) :
    ‖f - g‖ = ∫ y, (1 + y ^ 2) * |u y - v y| := by
  rw [L1.norm_eq_integral_norm]
  have hae : (fun y ↦ ‖(f - g : WeightedL1) y‖) =ᵐ[weightedLebesgue] fun y ↦ |u y - v y| := by
    filter_upwards [Lp.coeFn_sub f g, ae_weightedLebesgue_iff.mpr hu,
      ae_weightedLebesgue_iff.mpr hv] with y hsub hyu hyv
    rw [hsub, Pi.sub_apply, hyu, hyv, Real.norm_eq_abs]
  rw [integral_congr_ae hae, weightedLebesgue_def,
    integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)])

private lemma extract_convergent_subseq_smoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {p_n : ℕ → WeightedL1}
    (hp_n : ∀ n, p_n n ∈ smoothedTailClass a l) :
    ∃ (p₀ : WeightedL1), p₀ ∈ smoothedTailClass a l ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ ‖p_n (φ k) - p₀‖) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ l1FisherInfoReal (weightedL1ToL1 (p_n (φ k)))) atTop
          (𝓝 (l1FisherInfoReal (weightedL1ToL1 p₀))) := by
  choose P hprob h2 hmean htail hae using fun n ↦ mem_smoothedTailClass_iff.mp (hp_n n)
  obtain ⟨R_hl, hR_hl⟩ := Metric.tendsto_atTop.mp hl (1 / 2) one_half_pos
  let R₀ : ℝ := max (Real.sqrt (2 * a)) (max R_hl 1)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hl_R₀ : l R₀ ≤ 1 / 2 := by
    have hd := hR_hl R₀ ((le_max_left _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans hd.le
  have ha_R₀ : 1 / 2 ≤ 1 - a / R₀ ^ 2 := by
    have hsq : 2 * a ≤ R₀ ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
    have hdiv : a / R₀ ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (sq_pos_of_pos hR₀_pos)]; linarith
    linarith
  let M₂ : ℝ := (2 * R₀) ^ 2 + 1
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hsq_le : ∀ n, ∫ x, x ^ 2 ∂(P n) ≤ M₂ := fun n ↦ by
    let _ := hprob n
    have h1 := (mul_le_mul_of_nonneg_left ha_R₀ (tailSecondMoment_nonneg (P n) (2 * R₀))).trans
      ((tailSecondMoment_unconv_gaussianReal_le (h2 n) (hmean n) ha hR₀_pos).trans
        ((htail n R₀ hR₀_pos).trans hl_R₀))
    have hvar_eq : Var[id; P n] = ∫ x, x ^ 2 ∂(P n) := by
      rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hmean n]; simp
    linarith [variance_le_sq_add_tailSecondMoment (h2 n) (2 * R₀)]
  let Q : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨P n, hprob n⟩
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ Set.range Q} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    let δ : ℝ := if ε = ∞ then 1 else ε.toReal
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with htop <;> [exact one_pos; exact ENNReal.toReal_pos hε.ne' htop]
    have hδ_le : ENNReal.ofReal δ ≤ ε := by
      dsimp only [δ]; split_ifs with htop
      · rw [htop]; exact le_top
      · exact (ENNReal.ofReal_toReal htop).le
    let K : ℝ := Real.sqrt (M₂ / δ) + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨Icc (-K) K, isCompact_Icc, ?_⟩
    rintro μ ⟨_, ⟨n, rfl⟩, rfl⟩
    let _ := hprob n
    change P n (Icc (-K) K)ᶜ ≤ ε
    have hsub_compl : (Icc (-K) K)ᶜ ⊆ {x : ℝ | K ≤ |x|} := fun x hx ↦ by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h1 | h2
      · exact (by linarith : K ≤ -x).trans (neg_le_abs x)
      · exact h2.le.trans (le_abs_self x)
    have hreal_le : (P n).real (Icc (-K) K)ᶜ ≤ δ := by
      calc (P n).real (Icc (-K) K)ᶜ
        _ ≤ (P n).real {x : ℝ | K ≤ |x|} :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_compl)
        _ = ∫ _ in {x : ℝ | K ≤ |x|}, (1 : ℝ) ∂(P n) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ x in {x : ℝ | K ≤ |x|}, x ^ 2 / K ^ 2 ∂(P n) :=
            setIntegral_mono_on (integrable_const 1).integrableOn
              ((h2 n).integrable_sq.div_const (K ^ 2)).integrableOn
              (measurableSet_le measurable_const continuous_abs.measurable) fun x hx ↦ by
                rw [one_le_div (sq_pos_of_pos hK_pos), ← sq_abs x]
                exact pow_le_pow_left₀ hK_pos.le hx 2
        _ ≤ ∫ x, x ^ 2 / K ^ 2 ∂(P n) :=
            setIntegral_le_integral ((h2 n).integrable_sq.div_const (K ^ 2))
              (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg K))
        _ = (∫ x, x ^ 2 ∂(P n)) / K ^ 2 := integral_div _ _
        _ ≤ M₂ / K ^ 2 := div_le_div_of_nonneg_right (hsq_le n) (sq_nonneg K)
        _ ≤ δ := by
            rw [div_le_iff₀ (sq_pos_of_pos hK_pos)]
            have hK2 : M₂ / δ ≤ K ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [K]; linarith) 2)
            have hmul := mul_le_mul_of_nonneg_left hK2 hδ_pos.le
            rwa [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P n) _)]
    exact (ENNReal.ofReal_le_ofReal hreal_le).trans hδ_le
  obtain ⟨Q₀, _, φ, hφ_mono, hQ_conv⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight).isSeqCompact fun n ↦ subset_closure ⟨n, rfl⟩
  let P₀ : Measure ℝ := (Q₀ : Measure ℝ)
  obtain ⟨h2₀, hmean₀⟩ := memLp_two_and_mean_zero_of_weak_converge hQ_conv
    (fun k ↦ h2 (φ k)) hM₂_nn (fun k ↦ hsq_le (φ k)) (fun k ↦ hmean (φ k))
  have htail₀ : ∀ R > 0, tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R ≤ l R := fun R hR ↦ by
    have hlR_nn : 0 ≤ l R := (tailSecondMoment_nonneg _ R).trans (htail 0 R hR)
    set S_R : Set ℝ := {y : ℝ | R ≤ |y|}
    let g_k : ℕ → ℝ → ℝ := fun k y ↦ y ^ 2 * gaussianSmoothedPDF (P (φ k)) a y
    let g₀ : ℝ → ℝ := fun y ↦ y ^ 2 * gaussianSmoothedPDF P₀ a y
    have hgk_int (k : ℕ) : IntegrableOn (g_k k) S_R volume := by
      let _ := hprob (φ k)
      exact (integrable_sq_mul_gaussianSmoothedPDF (P (φ k)) (h2 (φ k)) ha).integrableOn
    have hg₀_int : IntegrableOn g₀ S_R volume :=
      (integrable_sq_mul_gaussianSmoothedPDF P₀ h2₀ ha).integrableOn
    have hgk_meas (k : ℕ) : Measurable (g_k k) := by
      let _ := hprob (φ k)
      exact (continuous_id.pow 2).measurable.mul (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussianSmoothedPDF _ ha y).continuousAt).measurable
    have hlim_eq : ∀ y, ENNReal.ofReal (g₀ y) =
        liminf (fun k ↦ ENNReal.ofReal (g_k k y)) atTop := fun y ↦
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_gaussianSmoothedPDF_of_weak_converge hQ_conv ha y).const_mul
          (y ^ 2))).liminf_eq.symm
    have hfatou : ENNReal.ofReal (tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R) ≤
        ENNReal.ofReal (l R) := by
      rw [tailSecondMoment_conv_eq_setIntegral_smoothedPDF h2₀ hmean₀ ha R,
        ofReal_integral_eq_lintegral_ofReal hg₀_int
          (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg y) (gaussianSmoothedPDF_pos P₀ ha y).le)]
      simp_rw [hlim_eq]
      refine (lintegral_liminf_le fun k ↦ (hgk_meas k).ennreal_ofReal).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_))
      let _ := hprob (φ k)
      rw [← ofReal_integral_eq_lintegral_ofReal (hgk_int k)
          (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg y) (gaussianSmoothedPDF_pos _ ha y).le),
        ← tailSecondMoment_conv_eq_setIntegral_smoothedPDF (h2 (φ k)) (hmean (φ k)) ha R]
      exact ENNReal.ofReal_le_ofReal (htail (φ k) R hR)
    exact (ENNReal.ofReal_le_ofReal_iff hlR_nn).mp hfatou
  let p₀ : WeightedL1 := smoothedPDFWeightedL1 P₀ h2₀ ha
  refine ⟨p₀, smoothedPDFWeightedL1_mem_smoothedTailClass P₀ h2₀ hmean₀ ha htail₀, φ, hφ_mono,
    ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R_ε, hR_ε⟩ := Metric.tendsto_atTop.mp hl (ε / 12) (by positivity)
    let R : ℝ := max R_ε 1
    have hR_ge1 : 1 ≤ R := le_max_right _ _
    have hR_pos : 0 < R := one_pos.trans_le hR_ge1
    have hlR_lt : l R < ε / 12 := by
      have hd := hR_ε R (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
    set S_R : Set ℝ := {y : ℝ | R ≤ |y|}
    have hS_R : MeasurableSet S_R := measurableSet_le measurable_const continuous_abs.measurable
    have hcompl_eq : S_Rᶜ = Ioo (-R) R := by ext y; simp [S_R, not_le, abs_lt]
    let q_k : ℕ → ℝ → ℝ := fun k ↦ gaussianSmoothedPDF (P (φ k)) a
    let q₀ : ℝ → ℝ := gaussianSmoothedPDF P₀ a
    have hq_cont (k : ℕ) : Continuous (q_k k) := by
      let _ := hprob (φ k); exact continuous_smoothedPDF _ ha
    have hq₀_cont : Continuous q₀ := continuous_smoothedPDF P₀ ha
    have hinner_lim : Tendsto (fun k ↦ ∫ y in Ioo (-R) R, (1 + y ^ 2) * |q_k k y - q₀ y|)
        atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo (-R) R))
        (F := fun k y ↦ (1 + y ^ 2) * |q_k k y - q₀ y|)
        (bound := fun _ ↦ (1 + R ^ 2) * (2 * (Real.sqrt (2 * Real.pi * a))⁻¹))
        (fun k ↦ (by have _ := hq_cont k; fun_prop :
          Continuous fun y ↦ (1 + y ^ 2) * |q_k k y - q₀ y|).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (fun k ↦ (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
          let _ := hprob (φ k)
          rw [Real.norm_of_nonneg (by positivity)]
          have hy2 : 1 + y ^ 2 ≤ 1 + R ^ 2 := by
            have hsq : y ^ 2 ≤ R ^ 2 := by
              rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le 2
            linarith
          have habs_q : |q_k k y - q₀ y| ≤ 2 * (Real.sqrt (2 * Real.pi * a))⁻¹ := by
            have htri := abs_sub (q_k k y) (q₀ y)
            rw [abs_of_pos (gaussianSmoothedPDF_pos (P (φ k)) ha y),
              abs_of_pos (gaussianSmoothedPDF_pos P₀ ha y)] at htri
            linarith [gaussianSmoothedPDF_le (P (φ k)) ha y, gaussianSmoothedPDF_le P₀ ha y]
          exact mul_le_mul hy2 habs_q (abs_nonneg _) (by positivity))
        (ae_of_all _ fun y ↦ by
          have hpt := (((tendsto_gaussianSmoothedPDF_of_weak_converge hQ_conv ha y).sub_const
            (q₀ y)).abs.const_mul (1 + y ^ 2))
          rw [show (1 + y ^ 2) * |gaussianSmoothedPDF (Q₀ : Measure ℝ) a y - q₀ y| = (0 : ℝ) by
            dsimp only [q₀, P₀]; rw [sub_self, abs_zero, mul_zero]] at hpt
          exact hpt)
      simpa only [integral_zero] using hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinner_lim (ε / 3) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    let _ := hprob (φ k)
    have hdiff_int : Integrable (fun y ↦ (1 + y ^ 2) * |q_k k y - q₀ y|) volume :=
      ((integrable_one_add_sq_mul_gaussianSmoothedPDF (P (φ k)) (h2 (φ k)) ha).add
        (integrable_one_add_sq_mul_gaussianSmoothedPDF P₀ h2₀ ha)).mono'
        (by have _ := hq_cont k; fun_prop :
          Continuous fun y ↦ (1 + y ^ 2) * |q_k k y - q₀ y|).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
          have htri := abs_sub (q_k k y) (q₀ y)
          rw [abs_of_pos (gaussianSmoothedPDF_pos (P (φ k)) ha y),
            abs_of_pos (gaussianSmoothedPDF_pos P₀ ha y)] at htri
          nlinarith [sq_nonneg y])
    have houter : ∫ y in S_R, (1 + y ^ 2) * |q_k k y - q₀ y| ≤ 4 * l R := by
      have hi_k : IntegrableOn (fun y ↦ y ^ 2 * q_k k y) S_R volume :=
        (integrable_sq_mul_gaussianSmoothedPDF (P (φ k)) (h2 (φ k)) ha).integrableOn
      have hi_0 : IntegrableOn (fun y ↦ y ^ 2 * q₀ y) S_R volume :=
        (integrable_sq_mul_gaussianSmoothedPDF P₀ h2₀ ha).integrableOn
      calc ∫ y in S_R, (1 + y ^ 2) * |q_k k y - q₀ y|
        _ ≤ ∫ y in S_R, (2 * (y ^ 2 * q_k k y) + 2 * (y ^ 2 * q₀ y)) :=
            setIntegral_mono_on hdiff_int.integrableOn
              (((hi_k.const_mul 2).add (hi_0.const_mul 2)).congr (ae_of_all _ fun _ ↦ rfl)) hS_R
              fun y hy ↦ by
                have hy2 : 1 ≤ y ^ 2 := by
                  rw [← sq_abs y]; simpa using pow_le_pow_left₀ zero_le_one (hR_ge1.trans hy) 2
                have htri := abs_sub (q_k k y) (q₀ y)
                rw [abs_of_pos (gaussianSmoothedPDF_pos (P (φ k)) ha y),
                  abs_of_pos (gaussianSmoothedPDF_pos P₀ ha y)] at htri
                nlinarith [gaussianSmoothedPDF_pos (P (φ k)) ha y, gaussianSmoothedPDF_pos P₀ ha y]
        _ = 2 * tailSecondMoment (P (φ k) ∗ gaussianReal 0 a.toNNReal) R +
              2 * tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R := by
            rw [integral_add (hi_k.const_mul 2) (hi_0.const_mul 2), integral_const_mul,
              integral_const_mul,
              tailSecondMoment_conv_eq_setIntegral_smoothedPDF (h2 (φ k)) (hmean (φ k)) ha R,
              tailSecondMoment_conv_eq_setIntegral_smoothedPDF h2₀ hmean₀ ha R]
        _ ≤ 4 * l R := by linarith [htail (φ k) R hR_pos, htail₀ R hR_pos]
    have hinner := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at hinner
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
      norm_weightedL1_sub_eq_integral (hae (φ k)) (coeFn_smoothedPDFWeightedL1 P₀ h2₀ ha),
      ← integral_add_compl hS_R hdiff_int, hcompl_eq]
    linarith
  · rw [l1FisherInfoReal_eq_smoothedFisherInfo (coeFn_smoothedPDFWeightedL1 P₀ h2₀ ha) ha]
    refine (tendsto_gaussianSmoothedFisherInfo_of_weak_converge hQ_conv ha).congr fun k ↦ ?_
    let _ := hprob (φ k)
    exact (l1FisherInfoReal_eq_smoothedFisherInfo (hae (φ k)) ha).symm

/-- For every $a > 0$ and $l(R) \to 0$ as $R \to \infty$, `smoothedTailClass a l` is compact in
`WeightedL1`. -/
theorem isCompact_smoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) : IsCompact (smoothedTailClass a l) := by
  rw [isCompact_iff_isSeqCompact]
  intro p_n hp_n
  obtain ⟨p₀, hp₀, φ, hφ, hnorm, _⟩ := extract_convergent_subseq_smoothedTailClass ha hl hp_n
  exact ⟨p₀, hp₀, φ, hφ, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm⟩

/-- For every $a > 0$ and $l(R) \to 0$ as $R \to \infty$, `smoothedTailClass a l` is closed in
`WeightedL1`. -/
theorem isClosed_smoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) : IsClosed (smoothedTailClass a l) :=
  (isCompact_smoothedTailClass ha hl).isClosed

/-- Because `smoothedTailClass a l` is already compact in `WeightedL1`, its closure
`closedSmoothedTailClass a l` coincides with `smoothedTailClass a l`. -/
theorem closedSmoothedTailClass_eq_smoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) :
    closedSmoothedTailClass a l = smoothedTailClass a l := by
  rw [closedSmoothedTailClass_def, (isClosed_smoothedTailClass ha hl).closure_eq]

/-- For every $a > 0$ and $l(R) \to 0$ as $R \to \infty$, $\overline{\mathcal{I}_{a,l}}$ is
compact in $L^1_{1+x^2}$ (`WeightedL1`). -/
theorem isCompact_closedSmoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) : IsCompact (closedSmoothedTailClass a l) := by
  rw [closedSmoothedTailClass_eq_smoothedTailClass ha hl]
  exact isCompact_smoothedTailClass ha hl

/-- For every $a > 0$ and $l(R) \to 0$ as $R \to \infty$, the image of
$\overline{\mathcal{I}_{a,l}}$ in $L^1(\mathbb{R})$ is compact. -/
theorem isCompact_l1_closedSmoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) :
    IsCompact (weightedL1ToL1 '' closedSmoothedTailClass a l) :=
  (isCompact_closedSmoothedTailClass ha hl).image weightedL1ToL1.continuous

private lemma tendsto_of_strictMono_subseq {α : Type*} [TopologicalSpace α] {u : ℕ → α} {x : α}
    (h : ∀ ns : ℕ → ℕ, StrictMono ns →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ u (ns (φ j))) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) := by
  by_contra hnot
  rw [Filter.Tendsto, Filter.le_def] at hnot; push Not at hnot
  obtain ⟨s, hs, hns⟩ := hnot
  rw [Filter.mem_map, Filter.mem_atTop_sets] at hns; push Not at hns
  choose next hge hnot_mem using fun n ↦ hns n
  let ns : ℕ → ℕ := fun k ↦ Nat.rec (next 0) (fun _ prev ↦ next (prev + 1)) k
  have hsm : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hge (ns k + 1))
  obtain ⟨φ, _, hlim⟩ := h ns hsm
  obtain ⟨j, hj⟩ := (hlim.eventually hs).exists
  have hbad : ∀ k, u (ns k) ∉ s := fun k ↦ by
    cases k with
    | zero => exact hnot_mem 0
    | succ k => exact hnot_mem (ns k + 1)
  exact hbad (φ j) hj

private lemma l1FisherInfo_eq_ofReal_on_smoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    {q : WeightedL1} (hq : q ∈ smoothedTailClass a l) :
    l1FisherInfo (weightedL1ToL1 q) = ENNReal.ofReal (l1FisherInfoReal (weightedL1ToL1 q)) := by
  obtain ⟨P₀, hprob₀, _, _, _, hae₀⟩ := mem_smoothedTailClass_iff.mp hq
  let _ := hprob₀
  rw [l1FisherInfo_eq_smoothedFisherInfo hae₀ ha, l1FisherInfoReal_eq_smoothedFisherInfo hae₀ ha]

/-- Continuity of real-valued Fisher information `l1FisherInfoReal` on the $L^1(\mathbb{R})$ image
of $\overline{\mathcal{I}_{a,l}}$. -/
theorem continuousOn_l1FisherInfoReal_closedSmoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) :
    ContinuousOn l1FisherInfoReal (weightedL1ToL1 '' closedSmoothedTailClass a l) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u x hux
  choose q hq_mem hq_eq using fun n ↦ (u n).2
  have hq_sm (n : ℕ) : q n ∈ smoothedTailClass a l :=
    closedSmoothedTailClass_eq_smoothedTailClass ha hl ▸ hq_mem n
  have hl1_conv : Tendsto (fun n ↦ weightedL1ToL1 (q n)) atTop (𝓝 x.1) := by
    simpa [Function.comp_def, hq_eq] using (continuous_subtype_val.tendsto x).comp hux
  refine tendsto_of_strictMono_subseq fun ns hns ↦ ?_
  obtain ⟨p₀, _, φ, hφ, hnorm_w, hJ_lim⟩ :=
    extract_convergent_subseq_smoothedTailClass ha hl (fun k ↦ hq_sm (ns k))
  have hl1_sub₁ : Tendsto (fun j ↦ weightedL1ToL1 (q (ns (φ j)))) atTop (𝓝 (weightedL1ToL1 p₀)) :=
    (weightedL1ToL1.continuous.tendsto p₀).comp (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_w)
  have heq : weightedL1ToL1 p₀ = x.1 :=
    tendsto_nhds_unique hl1_sub₁ (hl1_conv.comp (hns.comp hφ).tendsto_atTop)
  refine ⟨φ, hφ, ?_⟩
  simpa [Function.comp_def, Set.domRestrict, hq_eq, heq] using hJ_lim

/-- Continuity of extended-real Fisher information `l1FisherInfo` on the $L^1(\mathbb{R})$ image
of $\overline{\mathcal{I}_{a,l}}$. -/
theorem continuousOn_l1FisherInfo_closedSmoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) :
    ContinuousOn l1FisherInfo (weightedL1ToL1 '' closedSmoothedTailClass a l) := by
  refine (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_l1FisherInfoReal_closedSmoothedTailClass ha hl)).congr ?_
  rintro _ ⟨q, hq, rfl⟩
  exact l1FisherInfo_eq_ofReal_on_smoothedTailClass ha
    (closedSmoothedTailClass_eq_smoothedTailClass ha hl ▸ hq)

/-- Sequential $L^1$-continuity of real-valued Fisher information on
$\overline{\mathcal{I}_{a,l}}$: if $p_n, p \in \overline{\mathcal{I}_{a,l}}$ and
$\|p_n - p\|_{L^1(\mathbb{R})} \to 0$, then $J(p_n) \to J(p)$ in $\mathbb{R}$. -/
theorem tendsto_l1FisherInfoReal_of_tendsto_l1 {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {p_n : ℕ → WeightedL1} {p : WeightedL1}
    (hp_n : ∀ n, p_n n ∈ closedSmoothedTailClass a l) (hp : p ∈ closedSmoothedTailClass a l)
    (hl1 : Tendsto (fun n ↦ ‖weightedL1ToL1 (p_n n) - weightedL1ToL1 p‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ l1FisherInfoReal (weightedL1ToL1 (p_n n))) atTop
      (𝓝 (l1FisherInfoReal (weightedL1ToL1 p))) :=
  ((continuousOn_l1FisherInfoReal_closedSmoothedTailClass ha hl).continuousWithinAt
    ⟨p, hp, rfl⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_iff_norm_sub_tendsto_zero.mpr hl1)
      (Eventually.of_forall fun n ↦ ⟨p_n n, hp_n n, rfl⟩))

/-- Sequential $L^1$-continuity of extended-real Fisher information on
$\overline{\mathcal{I}_{a,l}}$. -/
theorem tendsto_l1FisherInfo_of_tendsto_l1 {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {p_n : ℕ → WeightedL1} {p : WeightedL1}
    (hp_n : ∀ n, p_n n ∈ closedSmoothedTailClass a l) (hp : p ∈ closedSmoothedTailClass a l)
    (hl1 : Tendsto (fun n ↦ ‖weightedL1ToL1 (p_n n) - weightedL1ToL1 p‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ l1FisherInfo (weightedL1ToL1 (p_n n))) atTop
      (𝓝 (l1FisherInfo (weightedL1ToL1 p))) :=
  ((continuousOn_l1FisherInfo_closedSmoothedTailClass ha hl).continuousWithinAt
    ⟨p, hp, rfl⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_iff_norm_sub_tendsto_zero.mpr hl1)
      (Eventually.of_forall fun n ↦ ⟨p_n n, hp_n n, rfl⟩))

/-- Uniform continuity of real-valued Fisher information `l1FisherInfoReal` on the compact
$L^1(\mathbb{R})$ image of $\overline{\mathcal{I}_{a,l}}$. -/
theorem uniformContinuousOn_l1FisherInfoReal_closedSmoothedTailClass {a : ℝ} (ha : 0 < a)
    {l : ℝ → ℝ} (hl : Tendsto l atTop (𝓝 0)) :
    UniformContinuousOn l1FisherInfoReal (weightedL1ToL1 '' closedSmoothedTailClass a l) :=
  (isCompact_l1_closedSmoothedTailClass ha hl).uniformContinuousOn_of_continuous
    (continuousOn_l1FisherInfoReal_closedSmoothedTailClass ha hl)

private lemma half_sq_norm_l1_sub_le_klDiv {u v : Lp ℝ 1 (volume : Measure ℝ)} {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_mass : ∫ x, f x = 1) (hg_mass : ∫ x, g x = 1)
    (hu : (u : ℝ → ℝ) =ᵐ[volume] f) (hv : (v : ℝ → ℝ) =ᵐ[volume] g) :
    ENNReal.ofReal (2⁻¹ * ‖u - v‖ ^ 2) ≤ klDiv (measureOfL1 u) (measureOfL1 v) := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let ν := volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_mass,
      ENNReal.ofReal_one]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn), hg_mass,
      ENNReal.ofReal_one]⟩
  set s : Set ℝ := {x : ℝ | g x ≤ f x}
  have hs : MeasurableSet s := measurableSet_le hg_cont.measurable hf_cont.measurable
  have hreal_apply (w : ℝ → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume) :
      (volume.withDensity fun x ↦ ENNReal.ofReal (w x)).real s = ∫ x in s, w x := by
    rw [Measure.real, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal hw_int.integrableOn (ae_of_all _ hw_nn),
      ENNReal.toReal_ofReal (integral_nonneg hw_nn)]
  have hnorm_eq : ‖u - v‖ = 2 * (μ.real s - ν.real s) := by
    have hae_sub : (fun x ↦ ‖(u - v) x‖) =ᵐ[volume] fun x ↦ |f x - g x| := by
      filter_upwards [Lp.coeFn_sub u v, hu, hv] with x hsub hux hvx
      rw [hsub, Pi.sub_apply, hux, hvx, Real.norm_eq_abs]
    have habs_int : Integrable (fun x ↦ |f x - g x|) volume :=
      (hf_int.sub hg_int).abs.congr (ae_of_all _ fun _ ↦ rfl)
    rw [L1.norm_eq_integral_norm, integral_congr_ae hae_sub, ← integral_add_compl hs habs_int]
    have hs_eq : ∫ x in s, |f x - g x| = (∫ x in s, f x) - ∫ x in s, g x := by
      rw [← integral_sub hf_int.integrableOn hg_int.integrableOn]
      exact setIntegral_congr_fun hs fun _ hx ↦ abs_of_nonneg (sub_nonneg.mpr hx)
    have hsc_eq : ∫ x in sᶜ, |f x - g x| = (∫ x in sᶜ, g x) - ∫ x in sᶜ, f x := by
      rw [← integral_sub hg_int.integrableOn hf_int.integrableOn]
      exact setIntegral_congr_fun hs.compl fun _ hx ↦ by
        rw [abs_of_neg (sub_neg.mpr (not_le.mp hx))]; ring
    have hf_split := integral_add_compl hs hf_int
    have hg_split := integral_add_compl hs hg_int
    rw [hs_eq, hsc_eq, hreal_apply f hf_nn hf_int, hreal_apply g hg_nn hg_int]
    linarith
  rw [measureOfL1_eq_withDensity_of_ae_eq hu, measureOfL1_eq_withDensity_of_ae_eq hv, hnorm_eq,
    show 2⁻¹ * (2 * (μ.real s - ν.real s)) ^ 2 = 2 * (μ.real s - ν.real s) ^ 2 by ring]
  exact TauCeti.two_mul_sq_measureReal_sub_le_klDiv hs

/-- Kullback–Leibler modulus of continuity for location Fisher information on
$\overline{\mathcal{I}_{a,l}}$: for every $a > 0$, $l(R) \to 0$ as $R \to \infty$, and
$\varepsilon > 0$, there exists $\delta > 0$ such that for all
$p, q \in \overline{\mathcal{I}_{a,l}}$, $\mathrm{KL}(p \,\|\, q) \le \delta$ implies
$|J(p) - J(q)| \le \varepsilon$. -/
theorem exists_klDiv_fisherInfo_modulus {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ closedSmoothedTailClass a l, ∀ q ∈ closedSmoothedTailClass a l,
      klDiv (measureOfL1 (weightedL1ToL1 p)) (measureOfL1 (weightedL1ToL1 q)) ≤
        ENNReal.ofReal δ →
      |l1FisherInfoReal (weightedL1ToL1 p) - l1FisherInfoReal (weightedL1ToL1 q)| ≤ ε := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_l1FisherInfoReal_closedSmoothedTailClass ha hl) ε hε
  refine ⟨η ^ 2 / 4, by positivity, fun p hp q hq hkl ↦ ?_⟩
  obtain ⟨P₁, hprob₁, _, _, _, hae₁⟩ := mem_smoothedTailClass_iff.mp
    (closedSmoothedTailClass_eq_smoothedTailClass ha hl ▸ hp)
  obtain ⟨P₂, hprob₂, _, _, _, hae₂⟩ := mem_smoothedTailClass_iff.mp
    (closedSmoothedTailClass_eq_smoothedTailClass ha hl ▸ hq)
  let _ := hprob₁; let _ := hprob₂
  have hpinsker := half_sq_norm_l1_sub_le_klDiv (continuous_smoothedPDF P₁ ha)
    (continuous_smoothedPDF P₂ ha) (fun y ↦ (gaussianSmoothedPDF_pos P₁ ha y).le)
    (fun y ↦ (gaussianSmoothedPDF_pos P₂ ha y).le) (integrable_gaussianSmoothedPDF P₁ ha)
    (integrable_gaussianSmoothedPDF P₂ ha) (integral_gaussianSmoothedPDF_eq_one P₁ ha)
    (integral_gaussianSmoothedPDF_eq_one P₂ ha) ((coeFn_weightedL1ToL1 p).trans hae₁)
    ((coeFn_weightedL1ToL1 q).trans hae₂)
  have hsq_le : 2⁻¹ * ‖weightedL1ToL1 p - weightedL1ToL1 q‖ ^ 2 ≤ η ^ 2 / 4 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hpinsker.trans hkl)
  have hdist_lt : dist (weightedL1ToL1 p) (weightedL1ToL1 q) < η := by
    rw [dist_eq_norm]
    have hlt_sq : ‖weightedL1ToL1 p - weightedL1ToL1 q‖ ^ 2 < η ^ 2 := by nlinarith
    nlinarith [norm_nonneg (weightedL1ToL1 p - weightedL1ToL1 q)]
  have hmod := hη (weightedL1ToL1 p) ⟨p, hp, rfl⟩ (weightedL1ToL1 q) ⟨q, hq, rfl⟩ hdist_lt
  rw [Real.dist_eq] at hmod
  exact hmod.le

/-- Intended-domain non-vacuity witness: for every $a > 0$, the Chebyshev envelope
$l(R) = 3 a^2 / R^2$ tends to $0$ as $R \to \infty$ and `closedSmoothedTailClass a l` is nonempty.
-/
theorem tendsto_and_nonempty_closedSmoothedTailClass {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ 3 * a ^ 2 / R ^ 2) atTop (𝓝 0) ∧
      (closedSmoothedTailClass a (fun R : ℝ ↦ 3 * a ^ 2 / R ^ 2)).Nonempty := by
  refine ⟨?_, ⟨gaussianPDFWeightedL1 0 ha, subset_closedSmoothedTailClass _ _
    (gaussianReal_mem_smoothedTailClass ha le_rfl le_rfl fun _ _ ↦ le_rfl)⟩⟩
  have hinv2 : Tendsto (fun R : ℝ ↦ (R ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun R : ℝ ↦ R⁻¹ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    simpa [inv_pow] using h0
  have hmul := hinv2.const_mul (3 * a ^ 2)
  simpa [div_eq_mul_inv] using hmul
end FisherContinuity
end Papers.arxiv_2608_30579
