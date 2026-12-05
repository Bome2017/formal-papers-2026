module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Reiter Sørensen, Heidi Søgaard
   Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted, "Bounds on the Posterior-to-Prior
   Ratios for Inclusion Belief under Bounded Differential Privacy", arXiv:2608.30473,
   https://arxiv.org/abs/2608.30473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanismExt
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2608_30473.Defs
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Probabilistic Differential Privacy, Approximate Conversions, and Gaussian Bad-Region Geometry

Formalization of the classical Gaussian mechanism example (`notationAndPreliminaries.tex`,
`\label{eq:domainGaussianMechanism}`, `\label{eq:Hammeren}`, `\label{eq:ClassicalGaussian}`) and
Section 3 (`relationshipADPAndPDP.tex`, `\label{sec:relationship}`) of Sørensen, Christensen,
Jørgensen, and Bøgsted (`arXiv:2608.30473`) under standard Lean axioms:

- Classical Gaussian mechanism $(\varepsilon, \delta)$-approximate and probabilistic differential
  privacy on arbitrary data universes and on `FixedSizeDataset (EuclideanSpace ℝ (Fin 2)) m`
  equipped with `replaceOneGraph` (`\label{eq:ClassicalGaussian}`).
- Theorem 1 (`\label{thm:PDPtoADP}`): `IsProbDPMechanism.isApproxDPMechanism`.
- Lemma 1 (`\label{lem:existence}`, `\label{eq:smallestSx}`, `\label{eq:AxBx}`): explicit
  Radon–Nikodym violation sets `rnLowerViolationSet` ($A_{x, x'}$), `rnUpperViolationSet`
  ($B_{x, x'}$), `rnBadRegion` ($S_{x, x'}$), and `exists_minimal_badRegion_mechanism`.
- Theorem 2 (`\label{thm:ADPtoPDP}`, `\label{eq:deltaprime}`, `\label{eq:upperboundBx}`):
  `law_rnUpperViolationSet_le`, `law_rnLowerViolationSet_le`, and
  `IsApproxDPMechanism.isProbDPMechanism_of_lt`.
- Corollary 1 (`\label{cor:adptopdp}`): `IsApproxDPMechanism.isProbDPMechanism_of_delta_lt`.
- Geometry and exact size of Gaussian bad regions (`\label{eq:Sdeltaxxprime}`,
  `\label{eq:badRegionShape}`, `\label{eq:P_x_lambda}`, `\label{eq:exactBadSize}`): density
  integrals, log-likelihood half-space decomposition, standard normal law of the seed projection
  $N(u) = \langle \Phi^{-1}(u), \tilde{u}\rangle$, Lebesgue seed-space splitting, and closed-form
  normal CDF formula.
-/

public section

namespace Papers.arxiv_2608_30473

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ## 1. Classical Gaussian Mechanism Calibration (`\label{eq:ClassicalGaussian}`) -/

section ClassicalGaussianExample

/-- Output law of `gaussianMechanism f σ` at $x$ coincides with
`InformationTheory.isotropicGaussian (f x) σ`. -/
theorem law_gaussianMechanism_eq_isotropicGaussian {X : Type*} {q : ℕ}
    (f : X → EuclideanSpace ℝ (Fin q)) (σ : ℝ) (x : X) :
    (gaussianMechanism f σ).law x = InformationTheory.isotropicGaussian (f x) σ := by
  rw [law_gaussianMechanism, InformationTheory.isotropicGaussian_def]

private lemma log_one_point_two_five_div_eq (δ : ℝ) :
    (1.25 : ℝ) / δ = 5 / (4 * δ) := by
  ring

private lemma sigma_pos_of_dwork_roth_lt {X : Type*} {q : ℕ} (G : SimpleGraph X)
    (f : X → EuclideanSpace ℝ (Fin q)) {ε δ σ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ : l2Sensitivity G f * √(2 * Real.log (1.25 / δ)) / ε < σ) :
    0 < σ := by
  have hlog_gt : 1 < (1.25 : ℝ) / δ := by
    rw [one_lt_div hδ0]
    linarith
  have hlog_pos : 0 ≤ 2 * Real.log (1.25 / δ) := by
    linarith [Real.log_pos hlog_gt]
  have hnum_nonneg : 0 ≤ l2Sensitivity G f * √(2 * Real.log (1.25 / δ)) / ε :=
    div_nonneg (mul_nonneg (l2Sensitivity_nonneg G f) (Real.sqrt_nonneg _)) hε0.le
  exact lt_of_le_of_lt hnum_nonneg hσ

/-- Under bounded adjacent differences and the non-strict Dwork–Roth noise bound
$\sigma \ge \frac{\Delta_2 f \sqrt{2 \log(1.25 / \delta)}}{\varepsilon}$ with $\sigma > 0$ and
$\varepsilon, \delta \in (0, 1)$, `gaussianMechanism f σ` satisfies
$(\varepsilon, \delta)$-probabilistic differential privacy on `G`. -/
theorem isProbDPMechanism_gaussianMechanism_of_le {X : Type*} {q : ℕ} (G : SimpleGraph X)
    {f : X → EuclideanSpace ℝ (Fin q)}
    (hbdd : BddAbove {r : ℝ | ∃ x x' : X, G.Adj x x' ∧ r = ‖f x - f x'‖})
    {ε δ σ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ0 : 0 < σ)
    (hcal : l2Sensitivity G f * √(2 * Real.log (1.25 / δ)) / ε ≤ σ) :
    IsProbDPMechanism G (gaussianMechanism f σ) ε δ := by
  rw [isProbDPMechanism_iff_isProbIndistinguishable]
  refine ⟨hε0.le, hδ0.le, fun x x' hadj ↦ ?_⟩
  rw [law_gaussianMechanism_eq_isotropicGaussian, law_gaussianMechanism_eq_isotropicGaussian]
  have hcal' : l2Sensitivity G f * √(2 * Real.log (5 / (4 * δ))) / ε ≤ σ := by
    rwa [← log_one_point_two_five_div_eq]
  exact InformationTheory.isProbIndistinguishable_isotropicGaussian_of_dwork_roth
    hε0 hε1 hδ0 hδ1 hσ0 hcal' (norm_sub_le_l2Sensitivity hbdd hadj)

/-- Under bounded adjacent differences and the non-strict Dwork–Roth noise bound
$\sigma \ge \frac{\Delta_2 f \sqrt{2 \log(1.25 / \delta)}}{\varepsilon}$ with $\sigma > 0$ and
$\varepsilon, \delta \in (0, 1)$, `gaussianMechanism f σ` satisfies
$(\varepsilon, \delta)$-approximate differential privacy on `G`. -/
theorem isApproxDPMechanism_gaussianMechanism_of_le {X : Type*} {q : ℕ} (G : SimpleGraph X)
    {f : X → EuclideanSpace ℝ (Fin q)}
    (hbdd : BddAbove {r : ℝ | ∃ x x' : X, G.Adj x x' ∧ r = ‖f x - f x'‖})
    {ε δ σ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ0 : 0 < σ)
    (hcal : l2Sensitivity G f * √(2 * Real.log (1.25 / δ)) / ε ≤ σ) :
    IsApproxDPMechanism G (gaussianMechanism f σ) ε δ := by
  rw [isApproxDPMechanism_iff_isApproxIndistinguishable]
  refine ⟨hε0.le, hδ0.le, fun x x' hadj ↦ ?_⟩
  rw [law_gaussianMechanism_eq_isotropicGaussian, law_gaussianMechanism_eq_isotropicGaussian]
  have hcal' : l2Sensitivity G f * √(2 * Real.log (5 / (4 * δ))) / ε ≤ σ := by
    rwa [← log_one_point_two_five_div_eq]
  exact InformationTheory.isApproxIndistinguishable_isotropicGaussian_of_dwork_roth
    hε0 hε1 hδ0 hδ1 hσ0 hcal' (norm_sub_le_l2Sensitivity hbdd hadj)

/-- Classical Gaussian mechanism $(\varepsilon, \delta)$-probabilistic differential privacy for a
bounded-range query $f : X \to \mathbb{R}^q$ under
$\sigma > \frac{\Delta_2 f \sqrt{2 \log(1.25 / \delta)}}{\varepsilon}$
(`\label{eq:ClassicalGaussian}`). -/
theorem isProbDPMechanism_gaussianMechanism {X : Type*} {q : ℕ} (G : SimpleGraph X)
    {f : X → EuclideanSpace ℝ (Fin q)} (hf : Bornology.IsBounded (Set.range f))
    {ε δ σ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hσ : l2Sensitivity G f * √(2 * Real.log (1.25 / δ)) / ε < σ) :
    IsProbDPMechanism G (gaussianMechanism f σ) ε δ :=
  isProbDPMechanism_gaussianMechanism_of_le G (bddAbove_l2Sensitivity_of_isBounded G hf)
    hε.1 hε.2 hδ.1 hδ.2 (sigma_pos_of_dwork_roth_lt G f hε.1 hδ.1 hδ.2 hσ) hσ.le

/-- Classical Gaussian mechanism $(\varepsilon, \delta)$-approximate differential privacy for a
bounded-range query $f : X \to \mathbb{R}^q$ under
$\sigma > \frac{\Delta_2 f \sqrt{2 \log(1.25 / \delta)}}{\varepsilon}$
(`\label{eq:ClassicalGaussian}`). -/
theorem isApproxDPMechanism_gaussianMechanism {X : Type*} {q : ℕ} (G : SimpleGraph X)
    {f : X → EuclideanSpace ℝ (Fin q)} (hf : Bornology.IsBounded (Set.range f))
    {ε δ σ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hσ : l2Sensitivity G f * √(2 * Real.log (1.25 / δ)) / ε < σ) :
    IsApproxDPMechanism G (gaussianMechanism f σ) ε δ :=
  isApproxDPMechanism_gaussianMechanism_of_le G (bddAbove_l2Sensitivity_of_isBounded G hf)
    hε.1 hε.2 hδ.1 hδ.2 (sigma_pos_of_dwork_roth_lt G f hε.1 hδ.1 hδ.2 hσ) hσ.le

/-- Section 2 specialization (`\label{eq:domainGaussianMechanism}`, `\label{eq:Hammeren}`,
`\label{eq:ClassicalGaussian}`): on fixed-size bivariate datasets
$\mathcal{X} = 2^{\mathbb{R}^2}|_m$ with Hamming replace-one graph, a bounded-range query
privatized by `gaussianMechanism f σ` satisfies $(\varepsilon, \delta)$-approximate DP. -/
theorem isApproxDPMechanism_gaussianMechanism_replaceOneGraph_fin2 (m : ℕ)
    {f : FixedSizeDataset (EuclideanSpace ℝ (Fin 2)) m → EuclideanSpace ℝ (Fin 2)}
    (hf : Bornology.IsBounded (Set.range f))
    {ε δ σ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hσ : l2Sensitivity (replaceOneGraph (EuclideanSpace ℝ (Fin 2)) m) f *
      √(2 * Real.log (1.25 / δ)) / ε < σ) :
    IsApproxDPMechanism (replaceOneGraph (EuclideanSpace ℝ (Fin 2)) m)
      (gaussianMechanism f σ) ε δ :=
  isApproxDPMechanism_gaussianMechanism (replaceOneGraph (EuclideanSpace ℝ (Fin 2)) m) hf hε hδ hσ

/-- Section 2 specialization (`\label{eq:domainGaussianMechanism}`, `\label{eq:Hammeren}`,
`\label{eq:ClassicalGaussian}`) for $(\varepsilon, \delta)$-probabilistic differential privacy on
$\mathcal{X} = 2^{\mathbb{R}^2}|_m$. -/
theorem isProbDPMechanism_gaussianMechanism_replaceOneGraph_fin2 (m : ℕ)
    {f : FixedSizeDataset (EuclideanSpace ℝ (Fin 2)) m → EuclideanSpace ℝ (Fin 2)}
    (hf : Bornology.IsBounded (Set.range f))
    {ε δ σ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hσ : l2Sensitivity (replaceOneGraph (EuclideanSpace ℝ (Fin 2)) m) f *
      √(2 * Real.log (1.25 / δ)) / ε < σ) :
    IsProbDPMechanism (replaceOneGraph (EuclideanSpace ℝ (Fin 2)) m)
      (gaussianMechanism f σ) ε δ :=
  isProbDPMechanism_gaussianMechanism (replaceOneGraph (EuclideanSpace ℝ (Fin 2)) m) hf hε hδ hσ

end ClassicalGaussianExample

/-! ## 2. Theorem 1: Probabilistic DP Implies Approximate DP (`\label{thm:PDPtoADP}`) -/

section PDPToADP

/-- Theorem 1 (`\label{thm:PDPtoADP}`): any data-release mechanism satisfying
$(\varepsilon, \delta)$-probabilistic differential privacy also satisfies
$(\varepsilon, \delta)$-approximate differential privacy. -/
theorem IsProbDPMechanism.isApproxDPMechanism {X T : Type*} [MeasurableSpace T]
    {G : SimpleGraph X} {M : DataReleaseMechanism X T} {ε δ : ℝ}
    (h : IsProbDPMechanism G M ε δ) :
    IsApproxDPMechanism G M ε δ := by
  rw [isProbDPMechanism_iff_explicit] at h
  rcases h with ⟨hε, hδ, hpdp⟩
  rw [isApproxDPMechanism_iff]
  refine ⟨hε, hδ, fun x x' hd S hS ↦ ?_⟩
  rcases hpdp x x' hd with ⟨B, hBm, hPB, hB⟩
  have hsplit : (M.law x).real S = (M.law x).real (S \ B) + (M.law x).real (S ∩ B) :=
    (measureReal_sdiff_add_inter hBm (measure_ne_top (M.law x) S)).symm
  have h_upper : (M.law x).real (S \ B) ≤ Real.exp ε * (M.law x').real (S \ B) := (hB S hS).2
  have h_mono_x' : (M.law x').real (S \ B) ≤ (M.law x').real S :=
    measureReal_mono Set.sdiff_subset (measure_ne_top (M.law x') S)
  have h_mono_x : (M.law x).real (S ∩ B) ≤ (M.law x).real B :=
    measureReal_mono Set.inter_subset_right (measure_ne_top (M.law x) B)
  calc
    (M.law x).real S = (M.law x).real (S \ B) + (M.law x).real (S ∩ B) := hsplit
    _ ≤ Real.exp ε * (M.law x').real (S \ B) + (M.law x).real B := add_le_add h_upper h_mono_x
    _ ≤ Real.exp ε * (M.law x').real S + δ :=
      add_le_add (mul_le_mul_of_nonneg_left h_mono_x' (Real.exp_nonneg ε)) hPB

end PDPToADP

/-! ## 3. Lemma 1: Existence and Minimality of Radon–Nikodym Bad Regions
(`\label{lem:existence}`) -/

section MinimalBadRegions

variable {X T : Type*} [MeasurableSpace T]

/-- Lower Radon–Nikodym violation set
$A_{x, x'} = \{v \in \mathcal{T} \mid p(v) < e^{-\varepsilon} q(v)\}$ (`\label{eq:AxBx}`). -/
def rnLowerViolationSet (M : DataReleaseMechanism X T) (μ : Measure T) (ε : ℝ) (x x' : X) :
    Set T :=
  {v : T | mechDensity M μ x v < Real.exp (-ε) * mechDensity M μ x' v}

/-- Unfolding formula for `rnLowerViolationSet`. -/
theorem rnLowerViolationSet_def (M : DataReleaseMechanism X T) (μ : Measure T) (ε : ℝ)
    (x x' : X) :
    rnLowerViolationSet M μ ε x x' =
      {v : T | mechDensity M μ x v < Real.exp (-ε) * mechDensity M μ x' v} := by rfl

/-- Membership characterization for `rnLowerViolationSet`. -/
@[simp] theorem mem_rnLowerViolationSet_iff (M : DataReleaseMechanism X T) (μ : Measure T)
    (ε : ℝ) (x x' : X) (v : T) :
    v ∈ rnLowerViolationSet M μ ε x x' ↔
      mechDensity M μ x v < Real.exp (-ε) * mechDensity M μ x' v := by rfl

/-- Upper Radon–Nikodym violation set
$B_{x, x'} = \{v \in \mathcal{T} \mid e^\varepsilon q(v) < p(v)\}$ (`\label{eq:AxBx}`). -/
def rnUpperViolationSet (M : DataReleaseMechanism X T) (μ : Measure T) (ε : ℝ) (x x' : X) :
    Set T :=
  {v : T | Real.exp ε * mechDensity M μ x' v < mechDensity M μ x v}

/-- Unfolding formula for `rnUpperViolationSet`. -/
theorem rnUpperViolationSet_def (M : DataReleaseMechanism X T) (μ : Measure T) (ε : ℝ)
    (x x' : X) :
    rnUpperViolationSet M μ ε x x' =
      {v : T | Real.exp ε * mechDensity M μ x' v < mechDensity M μ x v} := by rfl

/-- Membership characterization for `rnUpperViolationSet`. -/
@[simp] theorem mem_rnUpperViolationSet_iff (M : DataReleaseMechanism X T) (μ : Measure T)
    (ε : ℝ) (x x' : X) (v : T) :
    v ∈ rnUpperViolationSet M μ ε x x' ↔
      Real.exp ε * mechDensity M μ x' v < mechDensity M μ x v := by rfl

/-- Radon–Nikodym minimal bad region $S_{x, x'} = A_{x, x'} \cup B_{x, x'}$
(`\label{eq:AxBx}`). -/
def rnBadRegion (M : DataReleaseMechanism X T) (μ : Measure T) (ε : ℝ) (x x' : X) : Set T :=
  rnLowerViolationSet M μ ε x x' ∪ rnUpperViolationSet M μ ε x x'

/-- Unfolding formula for `rnBadRegion`. -/
theorem rnBadRegion_def (M : DataReleaseMechanism X T) (μ : Measure T) (ε : ℝ) (x x' : X) :
    rnBadRegion M μ ε x x' =
      rnLowerViolationSet M μ ε x x' ∪ rnUpperViolationSet M μ ε x x' := by rfl

/-- Membership characterization for `rnBadRegion`. -/
@[simp] theorem mem_rnBadRegion_iff (M : DataReleaseMechanism X T) (μ : Measure T) (ε : ℝ)
    (x x' : X) (v : T) :
    v ∈ rnBadRegion M μ ε x x' ↔
      v ∈ rnLowerViolationSet M μ ε x x' ∨ v ∈ rnUpperViolationSet M μ ε x x' := by rfl

/-- Measurability of $A_{x, x'}$. -/
theorem measurableSet_rnLowerViolationSet (M : DataReleaseMechanism X T) (μ : Measure T)
    (ε : ℝ) (x x' : X) :
    MeasurableSet (rnLowerViolationSet M μ ε x x') :=
  measurableSet_lt (measurable_mechDensity M μ x)
    ((measurable_mechDensity M μ x').const_mul (Real.exp (-ε)))

/-- Measurability of $B_{x, x'}$. -/
theorem measurableSet_rnUpperViolationSet (M : DataReleaseMechanism X T) (μ : Measure T)
    (ε : ℝ) (x x' : X) :
    MeasurableSet (rnUpperViolationSet M μ ε x x') :=
  measurableSet_lt ((measurable_mechDensity M μ x').const_mul (Real.exp ε))
    (measurable_mechDensity M μ x)

/-- Measurability of $S_{x, x'} = A_{x, x'} \cup B_{x, x'}$. -/
theorem measurableSet_rnBadRegion (M : DataReleaseMechanism X T) (μ : Measure T)
    (ε : ℝ) (x x' : X) :
    MeasurableSet (rnBadRegion M μ ε x x') :=
  (measurableSet_rnLowerViolationSet M μ ε x x').union
    (measurableSet_rnUpperViolationSet M μ ε x x')

/-- For $\varepsilon \ge 0$, $A_{x, x'}$ and $B_{x, x'}$ are disjoint. -/
theorem disjoint_rnLowerViolationSet_rnUpperViolationSet (M : DataReleaseMechanism X T)
    (μ : Measure T) {ε : ℝ} (hε : 0 ≤ ε) (x x' : X) :
    Disjoint (rnLowerViolationSet M μ ε x x') (rnUpperViolationSet M μ ε x x') := by
  rw [Set.disjoint_left]
  intro v hvA hvB
  rw [mem_rnLowerViolationSet_iff] at hvA
  rw [mem_rnUpperViolationSet_iff] at hvB
  have hq : 0 ≤ mechDensity M μ x' v := mechDensity_nonneg M μ x' v
  have hexp : Real.exp (-ε) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right hexp hq]

/-- Swapping $x$ and $x'$ interchanges $A_{x, x'}$ and $B_{x', x}$: $A_{x, x'} = B_{x', x}$. -/
theorem rnLowerViolationSet_eq_rnUpperViolationSet_swap (M : DataReleaseMechanism X T)
    (μ : Measure T) (ε : ℝ) (x x' : X) :
    rnLowerViolationSet M μ ε x x' = rnUpperViolationSet M μ ε x' x := by
  ext v
  simp only [mem_rnLowerViolationSet_iff, mem_rnUpperViolationSet_iff]
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_left h (Real.exp_pos ε)
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  · have hmul := mul_lt_mul_of_pos_left h (Real.exp_pos (-ε))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul

/-- Swapping $x$ and $x'$ interchanges $B_{x, x'}$ and $A_{x', x}$: $B_{x, x'} = A_{x', x}$. -/
theorem rnUpperViolationSet_eq_rnLowerViolationSet_swap (M : DataReleaseMechanism X T)
    (μ : Measure T) (ε : ℝ) (x x' : X) :
    rnUpperViolationSet M μ ε x x' = rnLowerViolationSet M μ ε x' x :=
  (rnLowerViolationSet_eq_rnUpperViolationSet_swap M μ ε x' x).symm

private lemma integrableOn_mechDensity (M : DataReleaseMechanism X T) (μ : Measure T)
    (x : X) (E : Set T) : IntegrableOn (mechDensity M μ x) E μ := by
  rw [funext (mechDensity_def M μ x)]
  exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top (M.law x) E)

/-- For any $\sigma$-finite measure $\mu$ dominating $P_x$ and $P_{x'}$,
$S_{x, x'} = A_{x, x'} \cup B_{x, x'}$ satisfies `\eqref{eq:smallestSx}`
(`IsProbabilisticBadRegion`). -/
theorem isProbabilisticBadRegion_rnBadRegion (M : DataReleaseMechanism X T) (μ : Measure T)
    [SigmaFinite μ] (ε : ℝ) {x x' : X} (hx : M.law x ≪ μ) (hx' : M.law x' ≪ μ) :
    InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x')
      (rnBadRegion M μ ε x x') := by
  rw [InformationTheory.isProbabilisticBadRegion_iff]
  refine ⟨measurableSet_rnBadRegion M μ ε x x', fun S hS ↦ ?_⟩
  let E := S \ rnBadRegion M μ ε x x'
  have hEm : MeasurableSet E := hS.diff (measurableSet_rnBadRegion M μ ε x x')
  have hp_int : IntegrableOn (mechDensity M μ x) E μ := integrableOn_mechDensity M μ x E
  have hq_int : IntegrableOn (mechDensity M μ x') E μ := integrableOn_mechDensity M μ x' E
  have hbounds : ∀ v ∈ E,
      Real.exp (-ε) * mechDensity M μ x' v ≤ mechDensity M μ x v ∧
        mechDensity M μ x v ≤ Real.exp ε * mechDensity M μ x' v := by
    intro v hv
    have hvnot : v ∉ rnBadRegion M μ ε x x' := hv.2
    rw [mem_rnBadRegion_iff, not_or, mem_rnLowerViolationSet_iff,
      mem_rnUpperViolationSet_iff, not_lt, not_lt] at hvnot
    exact hvnot
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (-ε) * (M.law x').real E
          = ∫ v in E, Real.exp (-ε) * mechDensity M μ x' v ∂μ := by
            rw [← setIntegral_mechDensity M μ x' hx' E, ← integral_const_mul]
      _ ≤ ∫ v in E, mechDensity M μ x v ∂μ :=
          setIntegral_mono_on (hq_int.const_mul _) hp_int hEm fun v hv ↦ (hbounds v hv).1
      _ = (M.law x).real E := setIntegral_mechDensity M μ x hx E
  · calc
      (M.law x).real E = ∫ v in E, mechDensity M μ x v ∂μ :=
          (setIntegral_mechDensity M μ x hx E).symm
      _ ≤ ∫ v in E, Real.exp ε * mechDensity M μ x' v ∂μ :=
          setIntegral_mono_on hp_int (hq_int.const_mul _) hEm fun v hv ↦ (hbounds v hv).2
      _ = Real.exp ε * (M.law x').real E := by
          rw [integral_const_mul, setIntegral_mechDensity M μ x' hx' E]

private lemma measure_eq_zero_of_setIntegral_le_strict {μ : Measure T} {E : Set T}
    (hEm : MeasurableSet E) {f g : T → ℝ} (hf : IntegrableOn f E μ) (hg : IntegrableOn g E μ)
    (hlt : ∀ v ∈ E, f v < g v) (hle : ∫ v in E, g v ∂μ ≤ ∫ v in E, f v ∂μ) :
    μ E = 0 := by
  have hnonneg : ∀ᵐ v ∂(μ.restrict E), 0 ≤ g v - f v :=
    ae_restrict_of_forall_mem hEm fun v hv ↦ sub_nonneg.mpr (hlt v hv).le
  have hint_zero : ∫ v, (g v - f v) ∂(μ.restrict E) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnonneg)
    rw [integral_sub hg hf]
    exact sub_nonpos.mpr hle
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hg.sub hf)).mp hint_zero
  have hae_false : ∀ᵐ v ∂(μ.restrict E), False := by
    filter_upwards [ae_restrict_mem hEm, hae_zero] with v hv hzero
    exact (sub_pos.mpr (hlt v hv)).ne' hzero
  rw [ae_iff] at hae_false
  simpa [Measure.restrict_apply_univ] using hae_false

/-- For any $\varepsilon$-bad region $S'$, $A_{x, x'} \setminus S'$ is a $\mu$-null set
(`relationshipADPAndPDP.tex`, L61–66). -/
theorem measure_rnLowerViolationSet_sdiff_eq_zero (M : DataReleaseMechanism X T) (μ : Measure T)
    [SigmaFinite μ] {ε : ℝ} {x x' : X} (hx : M.law x ≪ μ) (hx' : M.law x' ≪ μ)
    {S' : Set T} (hS' : InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') S') :
    μ (rnLowerViolationSet M μ ε x x' \ S') = 0 := by
  let E := rnLowerViolationSet M μ ε x x' \ S'
  have hEm : MeasurableSet E :=
    (measurableSet_rnLowerViolationSet M μ ε x x').diff hS'.measurableSet
  have hE_sdiff : E \ S' = E := by ext v; simp only [E, Set.mem_sdiff]; tauto
  have hlow := hS'.exp_neg_mul_le hEm
  rw [hE_sdiff, ← setIntegral_mechDensity M μ x' hx' E, ← setIntegral_mechDensity M μ x hx E,
    ← integral_const_mul] at hlow
  exact measure_eq_zero_of_setIntegral_le_strict hEm
    (integrableOn_mechDensity M μ x E)
    ((integrableOn_mechDensity M μ x' E).const_mul (Real.exp (-ε)))
    (fun v hv ↦ (mem_rnLowerViolationSet_iff M μ ε x x' v).mp hv.1) hlow

/-- For any $\varepsilon$-bad region $S'$, $B_{x, x'} \setminus S'$ is a $\mu$-null set
(`relationshipADPAndPDP.tex`, L61–66). -/
theorem measure_rnUpperViolationSet_sdiff_eq_zero (M : DataReleaseMechanism X T) (μ : Measure T)
    [SigmaFinite μ] {ε : ℝ} {x x' : X} (hx : M.law x ≪ μ) (hx' : M.law x' ≪ μ)
    {S' : Set T} (hS' : InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') S') :
    μ (rnUpperViolationSet M μ ε x x' \ S') = 0 := by
  let F := rnUpperViolationSet M μ ε x x' \ S'
  have hFm : MeasurableSet F :=
    (measurableSet_rnUpperViolationSet M μ ε x x').diff hS'.measurableSet
  have hF_sdiff : F \ S' = F := by ext v; simp only [F, Set.mem_sdiff]; tauto
  have hhigh := hS'.le_exp_mul hFm
  rw [hF_sdiff, ← setIntegral_mechDensity M μ x hx F, ← setIntegral_mechDensity M μ x' hx' F,
    ← integral_const_mul] at hhigh
  exact measure_eq_zero_of_setIntegral_le_strict hFm
    ((integrableOn_mechDensity M μ x' F).const_mul (Real.exp ε))
    (integrableOn_mechDensity M μ x F)
    (fun v hv ↦ (mem_rnUpperViolationSet_iff M μ ε x x' v).mp hv.1) hhigh

/-- For any $\sigma$-finite $\mu$ dominating $P_x$ and $P_{x'}$,
$S_{x, x'} = A_{x, x'} \cup B_{x, x'}$ minimizes $P_x(\cdot)$ among all $\varepsilon$-bad regions
(`\label{lem:existence}`). -/
theorem law_rnBadRegion_le (M : DataReleaseMechanism X T) (μ : Measure T) [SigmaFinite μ]
    {ε : ℝ} {x x' : X} (hx : M.law x ≪ μ) (hx' : M.law x' ≪ μ)
    {S' : Set T} (hS' : InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') S') :
    (M.law x).real (rnBadRegion M μ ε x x') ≤ (M.law x).real S' := by
  let B := rnBadRegion M μ ε x x'
  have hD_eq : B \ S' =
      (rnLowerViolationSet M μ ε x x' \ S') ∪ (rnUpperViolationSet M μ ε x x' \ S') :=
    Set.union_sdiff_distrib
  have hμD : μ (B \ S') = 0 := by
    rw [hD_eq]
    exact measure_union_null (measure_rnLowerViolationSet_sdiff_eq_zero M μ hx hx' hS')
      (measure_rnUpperViolationSet_sdiff_eq_zero M μ hx hx' hS')
  have hPD : (M.law x).real (B \ S') = 0 := by
    simp [Measure.real, hx hμD]
  have hsplit := measureReal_sdiff_add_inter (μ := M.law x) (s := B) hS'.measurableSet
    (measure_ne_top (M.law x) B)
  have hinter_le : (M.law x).real (B ∩ S') ≤ (M.law x).real S' :=
    measureReal_mono Set.inter_subset_right (measure_ne_top (M.law x) S')
  linarith

/-- Lemma 1 (`\label{lem:existence}`, `\label{eq:smallestSx}`): for any mechanism $M$,
$\varepsilon \in \mathbb{R}$, and $x, x' \in \mathcal{X}$, there exists a measurable set
$S_{x, x'}$ satisfying `\eqref{eq:smallestSx}` that minimizes $P_x(\cdot)$ among all such
measurable sets. -/
theorem exists_minimal_badRegion_mechanism (M : DataReleaseMechanism X T) (ε : ℝ) (x x' : X) :
    ∃ S_bad : Set T, MeasurableSet S_bad ∧
      (∀ S : Set T, MeasurableSet S →
        Real.exp (-ε) * (M.law x').real (S \ S_bad) ≤ (M.law x).real (S \ S_bad) ∧
          (M.law x).real (S \ S_bad) ≤ Real.exp ε * (M.law x').real (S \ S_bad)) ∧
      ∀ S_bad' : Set T, MeasurableSet S_bad' →
        (∀ S : Set T, MeasurableSet S →
          Real.exp (-ε) * (M.law x').real (S \ S_bad') ≤ (M.law x).real (S \ S_bad') ∧
            (M.law x).real (S \ S_bad') ≤ Real.exp ε * (M.law x').real (S \ S_bad')) →
        (M.law x).real S_bad ≤ (M.law x).real S_bad' := by
  let μ : Measure T := M.law x + M.law x'
  have hx : M.law x ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right (M.law x')
  have hx' : M.law x' ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' (M.law x)
  have hBad := isProbabilisticBadRegion_rnBadRegion M μ ε hx hx'
  refine ⟨rnBadRegion M μ ε x x', hBad.measurableSet, fun S hS ↦ hBad.2 S hS,
    fun S_bad' hSm' hCond' ↦ law_rnBadRegion_le M μ hx hx' ⟨hSm', hCond'⟩⟩

end MinimalBadRegions

/-! ## 4. Theorem 2 & Corollary 1: Approximate DP Implies Probabilistic DP
(`\label{thm:ADPtoPDP}`, `\label{cor:adptopdp}`) -/

section ADPToPDP

variable {X T : Type*} [MeasurableSpace T]

/-- Equation `\eqref{eq:upperboundBx}` (`relationshipADPAndPDP.tex`, L93–102): under
$(\varepsilon, \delta)$-approximate DP, for adjacent $x, x'$ and $\varepsilon' > \varepsilon$,
$P_x(B_{x, x'}) \le \frac{\delta}{1 - e^{\varepsilon - \varepsilon'}}$. -/
theorem law_rnUpperViolationSet_le {G : SimpleGraph X} {M : DataReleaseMechanism X T}
    (μ : Measure T) [SigmaFinite μ] {ε δ ε' : ℝ}
    (hADP : IsApproxDPMechanism G M ε δ) (hε' : ε < ε')
    {x x' : X} (hd : dataUniverseDist G x x' = 1)
    (hx : M.law x ≪ μ) (hx' : M.law x' ≪ μ) :
    (M.law x).real (rnUpperViolationSet M μ ε' x x') ≤ δ / (1 - Real.exp (ε - ε')) := by
  let B := rnUpperViolationSet M μ ε' x x'
  have hBm : MeasurableSet B := measurableSet_rnUpperViolationSet M μ ε' x x'
  have hadp_B : (M.law x).real B ≤ Real.exp ε * (M.law x').real B + δ :=
    (isApproxDPMechanism_iff G M ε δ).mp hADP |>.2.2 x x' hd B hBm
  have hp_int : IntegrableOn (mechDensity M μ x) B μ := integrableOn_mechDensity M μ x B
  have hq_int : IntegrableOn (mechDensity M μ x') B μ := integrableOn_mechDensity M μ x' B
  have hB_int : Real.exp ε' * (M.law x').real B ≤ (M.law x).real B := by
    calc
      Real.exp ε' * (M.law x').real B
          = ∫ v in B, Real.exp ε' * mechDensity M μ x' v ∂μ := by
            rw [← setIntegral_mechDensity M μ x' hx' B, ← integral_const_mul]
      _ ≤ ∫ v in B, mechDensity M μ x v ∂μ :=
          setIntegral_mono_on (hq_int.const_mul _) hp_int hBm
            fun v hv ↦ ((mem_rnUpperViolationSet_iff M μ ε' x x' v).mp hv).le
      _ = (M.law x).real B := setIntegral_mechDensity M μ x hx B
  have hscale : Real.exp ε * (M.law x').real B ≤ Real.exp (ε - ε') * (M.law x).real B := by
    have hmul := mul_le_mul_of_nonneg_left hB_int (Real.exp_nonneg (ε - ε'))
    have hexp_eq : Real.exp (ε - ε') * Real.exp ε' = Real.exp ε := by
      rw [← Real.exp_add, sub_add_cancel]
    rwa [← mul_assoc, hexp_eq] at hmul
  have hden_pos : 0 < 1 - Real.exp (ε - ε') := by
    have hexp_lt : Real.exp (ε - ε') < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Lower violation bound (`relationshipADPAndPDP.tex`, L108–114): under
$(\varepsilon, \delta)$-ADP, for adjacent $x, x'$ and $\varepsilon' > \varepsilon$,
$P_x(A_{x, x'}) \le e^{-\varepsilon'} \frac{\delta}{1 - e^{\varepsilon - \varepsilon'}}$. -/
theorem law_rnLowerViolationSet_le {G : SimpleGraph X} {M : DataReleaseMechanism X T}
    (μ : Measure T) [SigmaFinite μ] {ε δ ε' : ℝ}
    (hADP : IsApproxDPMechanism G M ε δ) (hε' : ε < ε')
    {x x' : X} (hd : dataUniverseDist G x x' = 1)
    (hx : M.law x ≪ μ) (hx' : M.law x' ≪ μ) :
    (M.law x).real (rnLowerViolationSet M μ ε' x x') ≤
      Real.exp (-ε') * (δ / (1 - Real.exp (ε - ε'))) := by
  let A := rnLowerViolationSet M μ ε' x x'
  have hAm : MeasurableSet A := measurableSet_rnLowerViolationSet M μ ε' x x'
  have hp_int : IntegrableOn (mechDensity M μ x) A μ := integrableOn_mechDensity M μ x A
  have hq_int : IntegrableOn (mechDensity M μ x') A μ := integrableOn_mechDensity M μ x' A
  have hA_int : (M.law x).real A ≤ Real.exp (-ε') * (M.law x').real A := by
    calc
      (M.law x).real A = ∫ v in A, mechDensity M μ x v ∂μ :=
          (setIntegral_mechDensity M μ x hx A).symm
      _ ≤ ∫ v in A, Real.exp (-ε') * mechDensity M μ x' v ∂μ :=
          setIntegral_mono_on hp_int (hq_int.const_mul _) hAm
            fun v hv ↦ ((mem_rnLowerViolationSet_iff M μ ε' x x' v).mp hv).le
      _ = Real.exp (-ε') * (M.law x').real A := by
          rw [integral_const_mul, setIntegral_mechDensity M μ x' hx' A]
  have hd_swap : dataUniverseDist G x' x = 1 := by rwa [dataUniverseDist_comm]
  have hB_swap := law_rnUpperViolationSet_le μ hADP hε' hd_swap hx' hx
  have hA_eq_B : A = rnUpperViolationSet M μ ε' x' x :=
    rnLowerViolationSet_eq_rnUpperViolationSet_swap M μ ε' x x'
  exact hA_int.trans (mul_le_mul_of_nonneg_left (hA_eq_B ▸ hB_swap) (Real.exp_nonneg (-ε')))

/-- Equation `\eqref{eq:deltaprime}` (`relationshipADPAndPDP.tex`, L116–121): under
$(\varepsilon, \delta)$-ADP, for adjacent $x, x'$ and $\varepsilon' > \varepsilon$,
$P_x(S_{x, x'}) \le \frac{\delta(1 + e^{-\varepsilon'})}{1 - e^{\varepsilon - \varepsilon'}}$. -/
theorem law_rnBadRegion_le_adpToPdp {G : SimpleGraph X} {M : DataReleaseMechanism X T}
    (μ : Measure T) [SigmaFinite μ] {ε δ ε' : ℝ}
    (hADP : IsApproxDPMechanism G M ε δ) (hε' : ε < ε')
    {x x' : X} (hd : dataUniverseDist G x x' = 1)
    (hx : M.law x ≪ μ) (hx' : M.law x' ≪ μ) :
    (M.law x).real (rnBadRegion M μ ε' x x') ≤
      δ * (1 + Real.exp (-ε')) / (1 - Real.exp (ε - ε')) := by
  have hε0 : 0 ≤ ε := ((isApproxDPMechanism_iff G M ε δ).mp hADP).1
  have hε'0 : 0 ≤ ε' := hε0.trans hε'.le
  have hdisj := disjoint_rnLowerViolationSet_rnUpperViolationSet M μ hε'0 x x'
  have hunion : (M.law x).real (rnBadRegion M μ ε' x x') =
      (M.law x).real (rnLowerViolationSet M μ ε' x x') +
        (M.law x).real (rnUpperViolationSet M μ ε' x x') := by
    rw [rnBadRegion_def]
    exact measureReal_union hdisj (measurableSet_rnUpperViolationSet M μ ε' x x')
      (measure_ne_top (M.law x) _) (measure_ne_top (M.law x) _)
  have hA := law_rnLowerViolationSet_le μ hADP hε' hd hx hx'
  have hB := law_rnUpperViolationSet_le μ hADP hε' hd hx hx'
  calc
    (M.law x).real (rnBadRegion M μ ε' x x')
        ≤ Real.exp (-ε') * (δ / (1 - Real.exp (ε - ε'))) + δ / (1 - Real.exp (ε - ε')) := by
          rw [hunion]; exact add_le_add hA hB
    _ = δ * (1 + Real.exp (-ε')) / (1 - Real.exp (ε - ε')) := by ring

/-- Theorem 2 (`\label{thm:ADPtoPDP}`): if $M$ satisfies $(\varepsilon, \delta)$-approximate
differential privacy and $\varepsilon' > \varepsilon$, then $M$ satisfies
$(\varepsilon', \delta')$-probabilistic differential privacy for
$\delta' = \frac{\delta(1 + e^{-\varepsilon'})}{1 - e^{\varepsilon - \varepsilon'}}$. -/
theorem IsApproxDPMechanism.isProbDPMechanism_of_lt {G : SimpleGraph X}
    {M : DataReleaseMechanism X T} {ε δ ε' : ℝ}
    (hADP : IsApproxDPMechanism G M ε δ) (hε' : ε < ε') :
    IsProbDPMechanism G M ε' (δ * (1 + Real.exp (-ε')) / (1 - Real.exp (ε - ε'))) := by
  rcases (isApproxDPMechanism_iff G M ε δ).mp hADP with ⟨hε0, hδ0, _⟩
  have hε'0 : 0 ≤ ε' := hε0.trans hε'.le
  have hden_pos : 0 < 1 - Real.exp (ε - ε') := by
    have hexp_lt : Real.exp (ε - ε') < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hδ'0 : 0 ≤ δ * (1 + Real.exp (-ε')) / (1 - Real.exp (ε - ε')) :=
    div_nonneg (mul_nonneg hδ0 (by positivity)) hden_pos.le
  rw [isProbDPMechanism_iff]
  refine ⟨hε'0, hδ'0, fun x x' hd ↦ ?_⟩
  let μ : Measure T := M.law x + M.law x'
  have hx : M.law x ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right (M.law x')
  have hx' : M.law x' ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' (M.law x)
  exact ⟨rnBadRegion M μ ε' x x', isProbabilisticBadRegion_rnBadRegion M μ ε' hx hx',
    law_rnBadRegion_le_adpToPdp μ hADP hε' hd hx hx'⟩

/-- Corollary 1 (`\label{cor:adptopdp}`): if $M$ satisfies $(\varepsilon, \delta)$-approximate
differential privacy and $\delta' > \delta$, then $M$ satisfies $(\varepsilon', \delta')$
probabilistic differential privacy for
$\varepsilon' = \log\bigl(\frac{\delta' e^\varepsilon + \delta}{\delta' - \delta}\bigr)$. -/
theorem IsApproxDPMechanism.isProbDPMechanism_of_delta_lt {G : SimpleGraph X}
    {M : DataReleaseMechanism X T} {ε δ δ' : ℝ}
    (hADP : IsApproxDPMechanism G M ε δ) (hδ' : δ < δ') :
    IsProbDPMechanism G M (Real.log ((δ' * Real.exp ε + δ) / (δ' - δ))) δ' := by
  rcases (isApproxDPMechanism_iff G M ε δ).mp hADP with ⟨hε0, hδ0, _⟩
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · have hlog_eq : Real.log ((δ' * Real.exp ε + 0) / (δ' - 0)) = ε := by
      rw [add_zero, sub_zero, mul_comm, mul_div_assoc, div_self hδ'.ne', mul_one, Real.log_exp]
    rw [hlog_eq, isProbDPMechanism_iff]
    refine ⟨hε0, hδ'.le, fun x x' hd ↦ ⟨∅, ?_, by simp [hδ'.le]⟩⟩
    rw [InformationTheory.isProbabilisticBadRegion_iff]
    refine ⟨MeasurableSet.empty, fun S hS ↦ ?_⟩
    simp only [Set.sdiff_empty]
    exact ((isPureDPMechanism_iff G M ε).mpr hADP).exp_neg_mul_le_and_le_exp_mul hd hS
  · set ε' := Real.log ((δ' * Real.exp ε + δ) / (δ' - δ))
    have hδ'_pos : 0 < δ' := hδ_pos.trans hδ'
    have hsub_pos : 0 < δ' - δ := sub_pos.mpr hδ'
    have hX_pos : 0 < (δ' * Real.exp ε + δ) / (δ' - δ) :=
      div_pos (by positivity) hsub_pos
    have hexp_lt : Real.exp ε < (δ' * Real.exp ε + δ) / (δ' - δ) := by
      rw [lt_div_iff₀ hsub_pos]
      have : 0 < δ * (Real.exp ε + 1) := mul_pos hδ_pos (by positivity)
      linarith
    have hε_lt : ε < ε' := by
      rw [← Real.log_exp ε]
      exact Real.log_lt_log (Real.exp_pos ε) hexp_lt
    have hinv_eq : δ * (1 + Real.exp (-ε')) / (1 - Real.exp (ε - ε')) = δ' := by
      have hexp_ε' : Real.exp ε' = (δ' * Real.exp ε + δ) / (δ' - δ) := Real.exp_log hX_pos
      have hexp_neg : Real.exp (-ε') = (δ' - δ) / (δ' * Real.exp ε + δ) := by
        rw [Real.exp_neg, hexp_ε', inv_div]
      have hexp_sub : Real.exp (ε - ε') =
          Real.exp ε * ((δ' - δ) / (δ' * Real.exp ε + δ)) := by
        rw [sub_eq_add_neg, Real.exp_add, hexp_neg]
      have hnum_ne : δ' * Real.exp ε + δ ≠ 0 := by positivity
      have h1 : 1 + Real.exp (-ε') = (δ' * (Real.exp ε + 1)) / (δ' * Real.exp ε + δ) := by
        rw [hexp_neg]; field_simp [hnum_ne]; ring
      have h2 : 1 - Real.exp (ε - ε') = (δ * (Real.exp ε + 1)) / (δ' * Real.exp ε + δ) := by
        rw [hexp_sub]; field_simp [hnum_ne]; ring
      have h1p : Real.exp ε + 1 ≠ 0 := by positivity
      rw [h1, h2]
      field_simp [hδ_pos.ne', h1p, hnum_ne]
    simpa only [hinv_eq] using hADP.isProbDPMechanism_of_lt hε_lt

end ADPToPDP

/-! ## 5. Geometry and Exact Size of Gaussian Bad Regions
(`\label{eq:Sdeltaxxprime}`, `\label{eq:badRegionShape}`, `\label{eq:P_x_lambda}`,
`\label{eq:exactBadSize}`) -/

section GaussianBadRegionGeometry

variable {X : Type*} {q : ℕ}

/-- Rescaled standard normal density identity (`relationshipADPAndPDP.tex`, L160–162): for
$\sigma > 0$, $p_{\mu, \sigma}(v) = \frac{1}{\sigma^q} \phi\bigl(\frac{v - \mu}{\sigma}\bigr)$. -/
theorem isotropicGaussianPDFReal_eq_inv_pow_mul_std {σ : ℝ} (hσ : 0 < σ)
    (μ v : EuclideanSpace ℝ (Fin q)) :
    InformationTheory.isotropicGaussianPDFReal μ σ v =
      (1 / σ ^ q) * InformationTheory.isotropicGaussianPDFReal 0 1 (σ⁻¹ • (v - μ)) := by
  rw [InformationTheory.isotropicGaussianPDFReal_apply,
    InformationTheory.isotropicGaussianPDFReal_apply, Fintype.card_fin]
  have hnorm : ‖σ⁻¹ • (v - μ) - 0‖ ^ 2 = ‖v - μ‖ ^ 2 / σ ^ 2 := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ, mul_pow, inv_pow,
      div_eq_inv_mul]
  have hexp : (-‖σ⁻¹ • (v - μ) - 0‖ ^ 2 / (2 * 1 ^ 2)) = -‖v - μ‖ ^ 2 / (2 * σ ^ 2) := by
    rw [hnorm]; ring
  have hpow : (2 * Real.pi * σ ^ 2) ^ (-(q : ℝ) / 2) =
      (1 / σ ^ q) * (2 * Real.pi * 1 ^ 2) ^ (-(q : ℝ) / 2) := by
    have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
    have hσ2_nonneg : 0 ≤ σ ^ 2 := sq_nonneg σ
    rw [Real.mul_rpow h2pi_nonneg hσ2_nonneg, one_pow, mul_one, mul_comm (1 / σ ^ q)]
    congr 1
    have hσ_rpow : (σ ^ 2) ^ (-(q : ℝ) / 2) = σ ^ (-(q : ℝ)) := by
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
      congr 1; push_cast; ring
    rw [hσ_rpow, Real.rpow_neg hσ.le, Real.rpow_natCast, one_div]
  rw [hexp, hpow, mul_assoc]

/-- Integral representation of $P_x(S)$ against `isotropicGaussianPDFReal`
(`relationshipADPAndPDP.tex`, L154–158). -/
theorem law_gaussianMechanism_real_eq_setIntegral_isotropicGaussianPDFReal
    (f : X → EuclideanSpace ℝ (Fin q)) {σ : ℝ} (hσ : 0 < σ) (x : X)
    (S : Set (EuclideanSpace ℝ (Fin q))) :
    ((gaussianMechanism f σ).law x).real S =
      ∫ v in S, InformationTheory.isotropicGaussianPDFReal (f x) σ v ∂volume := by
  have habs : (gaussianMechanism f σ).law x ≪ volume := by
    rw [law_gaussianMechanism_eq_isotropicGaussian]
    exact InformationTheory.absolutelyContinuous_isotropicGaussian_volume hσ (f x)
  have hrn : ((gaussianMechanism f σ).law x).rnDeriv volume =ᵐ[volume]
      fun v ↦ ENNReal.ofReal (InformationTheory.isotropicGaussianPDFReal (f x) σ v) := by
    rw [law_gaussianMechanism_eq_isotropicGaussian,
      InformationTheory.isotropicGaussian_eq_withDensity hσ (f x)]
    exact Measure.rnDeriv_withDensity volume
      (InformationTheory.measurable_isotropicGaussianPDFReal (f x) σ).ennreal_ofReal
  rw [← Measure.setIntegral_toReal_rnDeriv habs S]
  refine integral_congr_ae (ae_restrict_of_ae (hrn.mono fun v hv ↦ ?_))
  dsimp only
  rw [hv, ENNReal.toReal_ofReal (InformationTheory.isotropicGaussianPDFReal_nonneg (f x) σ v)]

/-- Rescaled standard-normal integral representation
$P_x(S) = \frac{1}{\sigma^q} \int_S \phi((v - f(x)) / \sigma)\, dv$
(`relationshipADPAndPDP.tex`, L154–158). -/
theorem law_gaussianMechanism_real_eq_setIntegral_std_pdf
    (f : X → EuclideanSpace ℝ (Fin q)) {σ : ℝ} (hσ : 0 < σ) (x : X)
    (S : Set (EuclideanSpace ℝ (Fin q))) :
    ((gaussianMechanism f σ).law x).real S =
      (1 / σ ^ q) *
        ∫ v in S, InformationTheory.isotropicGaussianPDFReal 0 1 (σ⁻¹ • (v - f x)) ∂volume := by
  rw [law_gaussianMechanism_real_eq_setIntegral_isotropicGaussianPDFReal f hσ x S,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  exact isotropicGaussianPDFReal_eq_inv_pow_mul_std hσ (f x) v

/-- Equation `\eqref{eq:Sdeltaxxprime}` (`relationshipADPAndPDP.tex`, L164–169): characterization
of `gaussianBadRegion` via two-sided density violation and absolute log-likelihood ratio. -/
theorem gaussianBadRegion_eq_density_violation (f : X → EuclideanSpace ℝ (Fin q)) (ε : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (x x' : X) :
    InformationTheory.gaussianBadRegion ε (f x) (f x') σ =
      {v | InformationTheory.isotropicGaussianPDFReal (f x) σ v <
            Real.exp (-ε) * InformationTheory.isotropicGaussianPDFReal (f x') σ v ∨
          Real.exp ε * InformationTheory.isotropicGaussianPDFReal (f x') σ v <
            InformationTheory.isotropicGaussianPDFReal (f x) σ v} ∧
    InformationTheory.gaussianBadRegion ε (f x) (f x') σ =
      {v | ε < |Real.log (InformationTheory.isotropicGaussianPDFReal (f x) σ v /
        InformationTheory.isotropicGaussianPDFReal (f x') σ v)|} := by
  have hlog_set : InformationTheory.gaussianBadRegion ε (f x) (f x') σ =
      {v | ε < |Real.log (InformationTheory.isotropicGaussianPDFReal (f x) σ v /
        InformationTheory.isotropicGaussianPDFReal (f x') σ v)|} := by
    ext v
    rw [InformationTheory.mem_gaussianBadRegion_iff, Set.mem_ofPred_eq,
      InformationTheory.log_div_isotropicGaussianPDFReal_eq_inner hσ (f x) (f x') v,
      abs_div, abs_of_pos (sq_pos_of_pos hσ)]
  refine ⟨?_, hlog_set⟩
  rw [hlog_set]
  ext v
  simp only [Set.mem_ofPred_eq]
  have hp := InformationTheory.isotropicGaussianPDFReal_pos hσ (f x) v
  have hq := InformationTheory.isotropicGaussianPDFReal_pos hσ (f x') v
  have hdiv_pos : 0 < InformationTheory.isotropicGaussianPDFReal (f x) σ v /
      InformationTheory.isotropicGaussianPDFReal (f x') σ v := div_pos hp hq
  rw [lt_abs, or_comm]
  refine or_congr ?_ ?_
  · rw [lt_neg, ← Real.exp_lt_exp, Real.exp_log hdiv_pos, div_lt_iff₀ hq]
  · rw [← Real.exp_lt_exp, Real.exp_log hdiv_pos, lt_div_iff₀ hq]

/-- When $f(x) = f(x')$ and $\varepsilon \ge 0$, the Gaussian bad region is empty and the minimal
bad region has $P_x$-measure zero (`relationshipADPAndPDP.tex`, L175). -/
theorem gaussianBadRegion_of_apply_eq (f : X → EuclideanSpace ℝ (Fin q)) {ε σ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) {x x' : X} (hfx : f x = f x') :
    InformationTheory.gaussianBadRegion ε (f x) (f x') σ = ∅ ∧
      ((gaussianMechanism f σ).law x).real
        (InformationTheory.minimalBadRegion ε
          ((gaussianMechanism f σ).law x) ((gaussianMechanism f σ).law x')) = 0 := by
  have hempty : InformationTheory.gaussianBadRegion ε (f x) (f x') σ = ∅ := by
    rw [hfx]
    exact InformationTheory.gaussianBadRegion_self hε (f x') σ
  refine ⟨hempty, ?_⟩
  rw [law_gaussianMechanism_eq_isotropicGaussian, law_gaussianMechanism_eq_isotropicGaussian,
    InformationTheory.measureReal_minimalBadRegion_eq_gaussianBadRegion ε hσ (f x) (f x'),
    hempty, measureReal_empty]

/-- Equation `\eqref{eq:badRegionShape}` (`relationshipADPAndPDP.tex`, L186–189): when
$f(x) \ne f(x')$, `gaussianBadRegion` is given by
$|\langle v, \tilde{u}\rangle - \langle m, \tilde{u}\rangle| >
\frac{\varepsilon \sigma^2}{\Delta}$. -/
theorem gaussianBadRegion_gaussianMechanism_eq_abs_sub (f : X → EuclideanSpace ℝ (Fin q))
    (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) {x x' : X} (hfx : f x ≠ f x') :
    InformationTheory.gaussianBadRegion ε (f x) (f x') σ =
      {v | ε * σ ^ 2 / ‖f x - f x'‖ <
        |⟪v, ‖f x - f x'‖⁻¹ • (f x - f x')⟫ -
          ⟪(2⁻¹ : ℝ) • (f x + f x'), ‖f x - f x'‖⁻¹ • (f x - f x')⟫|} := by
  rw [InformationTheory.gaussianBadRegion_eq_unit_inner hfx hσ]
  ext v
  simp only [Set.mem_ofPred_eq, inner_sub_left]

/-- For any unit vector $\tilde{u} \in \mathbb{R}^q$ ($\|\tilde{u}\|_2 = 1$), the seed projection
$N(u) = \langle \Phi^{-1}(u), \tilde{u}\rangle$ has standard normal law $\mathcal{N}(0, 1)$ under
Lebesgue measure on `unitInterval` (`relationshipADPAndPDP.tex`, L205). -/
theorem hasLaw_inner_stdNormalSeed {u_tilde : EuclideanSpace ℝ (Fin q)} (hu : ‖u_tilde‖ = 1) :
    HasLaw (fun u : unitInterval ↦ ⟪stdNormalSeed q u, u_tilde⟫)
      (gaussianReal 0 1) (volume : Measure unitInterval) := by
  have hm_proj : Measurable (fun z : EuclideanSpace ℝ (Fin q) ↦ ⟪z, u_tilde⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hmap_std : (stdGaussian (EuclideanSpace ℝ (Fin q))).map (fun z ↦ ⟪z, u_tilde⟫) =
      gaussianReal 0 1 := by
    have hcomm : (fun z : EuclideanSpace ℝ (Fin q) ↦ ⟪z, u_tilde⟫) = fun z ↦ ⟪u_tilde, z⟫ := by
      ext z; exact real_inner_comm u_tilde z
    have hpsd : ((1 ^ 2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg 1)
    have hone : (1 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin u_tilde = u_tilde := by
      simp [Matrix.toEuclideanLin]
    rw [hcomm, ← InformationTheory.isotropicGaussian_zero_one,
      InformationTheory.isotropicGaussian_def,
      TauCeti.Probability.map_inner_multivariateGaussian 0 u_tilde hpsd]
    congr 2
    · exact inner_zero_right u_tilde
    · rw [map_smul, LinearMap.smul_apply, hone, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, Real.toNNReal_one]
  have hmp_proj : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin q) ↦ ⟪z, u_tilde⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin q))) (gaussianReal 0 1) := ⟨hm_proj, hmap_std⟩
  exact (hmp_proj.comp (measurePreserving_stdNormalSeed q)).hasLaw

/-- Projection decomposition (`relationshipADPAndPDP.tex`, L199–204): for $f(x) \ne f(x')$,
$\langle M(x, u), \tilde{u}\rangle = \langle m, \tilde{u}\rangle + \frac{\Delta}{2} +
\sigma \langle \Phi^{-1}(u), \tilde{u}\rangle$. -/
theorem inner_gaussianMechanism_unitDir (f : X → EuclideanSpace ℝ (Fin q)) (σ : ℝ)
    {x x' : X} (hfx : f x ≠ f x') (u : unitInterval) :
    ⟪gaussianMechanism f σ x u, ‖f x - f x'‖⁻¹ • (f x - f x')⟫ =
      ⟪(2⁻¹ : ℝ) • (f x + f x'), ‖f x - f x'‖⁻¹ • (f x - f x')⟫ +
        ‖f x - f x'‖ / 2 + σ * ⟪stdNormalSeed q u, ‖f x - f x'‖⁻¹ • (f x - f x')⟫ := by
  set d := f x - f x'
  set Δ := ‖d‖
  set u_tilde := Δ⁻¹ • d
  have hΔ_ne : Δ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hfx)
  have hfx_eq : f x = (2⁻¹ : ℝ) • (f x + f x') + (2⁻¹ : ℝ) • d := by
    ext i; simp [d]; ring
  have hinner_d : ⟪(2⁻¹ : ℝ) • d, u_tilde⟫ = Δ / 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change 2⁻¹ * (Δ⁻¹ * Δ ^ 2) = Δ / 2
    field_simp [hΔ_ne]
  calc
    ⟪gaussianMechanism f σ x u, u_tilde⟫
        = ⟪f x, u_tilde⟫ + σ * ⟪stdNormalSeed q u, u_tilde⟫ := by
          rw [gaussianMechanism_apply, inner_add_left, real_inner_smul_left]
    _ = ⟪(2⁻¹ : ℝ) • (f x + f x') + (2⁻¹ : ℝ) • d, u_tilde⟫ +
          σ * ⟪stdNormalSeed q u, u_tilde⟫ := by
          congr 2
    _ = ⟪(2⁻¹ : ℝ) • (f x + f x'), u_tilde⟫ + Δ / 2 + σ * ⟪stdNormalSeed q u, u_tilde⟫ := by
          rw [inner_add_left, hinner_d]

/-- Equation `\eqref{eq:P_x_lambda}` (`relationshipADPAndPDP.tex`, L191–196): seed-space Lebesgue
decomposition of $P_x(S^\delta_{x, x'})$ into upper and lower tail events on $[0, 1]$. -/
theorem law_gaussianBadRegion_eq_volume_add_volume (f : X → EuclideanSpace ℝ (Fin q))
    {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) {x x' : X} (hfx : f x ≠ f x') :
    ((gaussianMechanism f σ).law x).real
        (InformationTheory.gaussianBadRegion ε (f x) (f x') σ) =
      (volume : Measure unitInterval).real
        {u : unitInterval | ε * σ ^ 2 / ‖f x - f x'‖ <
          ⟪gaussianMechanism f σ x u, ‖f x - f x'‖⁻¹ • (f x - f x')⟫ -
            ⟪(2⁻¹ : ℝ) • (f x + f x'), ‖f x - f x'‖⁻¹ • (f x - f x')⟫} +
      (volume : Measure unitInterval).real
        {u : unitInterval |
          ⟪gaussianMechanism f σ x u, ‖f x - f x'‖⁻¹ • (f x - f x')⟫ -
            ⟪(2⁻¹ : ℝ) • (f x + f x'), ‖f x - f x'‖⁻¹ • (f x - f x')⟫ <
            -(ε * σ ^ 2 / ‖f x - f x'‖)} := by
  have hunion := InformationTheory.gaussianBadRegion_eq_union hfx hσ (ε := ε)
  have hdisj := InformationTheory.disjoint_gaussianUpperHalfSpace_gaussianLowerHalfSpace
    hε (f x) (f x') σ
  have hU_m := InformationTheory.measurableSet_gaussianUpperHalfSpace ε (f x) (f x') σ
  have hL_m := InformationTheory.measurableSet_gaussianLowerHalfSpace ε (f x) (f x') σ
  rw [hunion, measureReal_union hdisj hL_m (measure_ne_top _ _) (measure_ne_top _ _),
    DataReleaseMechanism.law_real_apply _ x hU_m,
    DataReleaseMechanism.law_real_apply _ x hL_m]
  congr 2 <;> ext u <;>
    simp [InformationTheory.mem_gaussianUpperHalfSpace_iff,
      InformationTheory.mem_gaussianLowerHalfSpace_iff, inner_sub_left]

/-- Equation `\eqref{eq:exactBadSize}` (`relationshipADPAndPDP.tex`, L206–211): closed-form
standard normal CDF formula for $P_x(S^\delta_{x, x'})$ when $f(x) \ne f(x')$. -/
theorem law_gaussianBadRegion_eq_cdf_add_cdf (f : X → EuclideanSpace ℝ (Fin q))
    {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) {x x' : X} (hfx : f x ≠ f x') :
    ((gaussianMechanism f σ).law x).real
        (InformationTheory.gaussianBadRegion ε (f x) (f x') σ) =
      cdf (gaussianReal 0 1) (-(ε * σ / ‖f x - f x'‖) + ‖f x - f x'‖ / (2 * σ)) +
        cdf (gaussianReal 0 1) (-(ε * σ / ‖f x - f x'‖) - ‖f x - f x'‖ / (2 * σ)) := by
  rw [law_gaussianMechanism_eq_isotropicGaussian,
    InformationTheory.measureReal_gaussianBadRegion hε hσ hfx,
    InformationTheory.gaussianBadRegionProb_apply]

/-- Equation `\eqref{eq:exactBadSize}` on the canonical `minimalBadRegion` of
`gaussianMechanism f σ` (`relationshipADPAndPDP.tex`, L164–211). -/
theorem law_minimalBadRegion_gaussianMechanism_eq_cdf_add_cdf (f : X → EuclideanSpace ℝ (Fin q))
    {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) {x x' : X} (hfx : f x ≠ f x') :
    ((gaussianMechanism f σ).law x).real
        (InformationTheory.minimalBadRegion ε
          ((gaussianMechanism f σ).law x) ((gaussianMechanism f σ).law x')) =
      cdf (gaussianReal 0 1) (-(ε * σ / ‖f x - f x'‖) + ‖f x - f x'‖ / (2 * σ)) +
        cdf (gaussianReal 0 1) (-(ε * σ / ‖f x - f x'‖) - ‖f x - f x'‖ / (2 * σ)) := by
  rw [law_gaussianMechanism_eq_isotropicGaussian, law_gaussianMechanism_eq_isotropicGaussian,
    InformationTheory.measureReal_minimalBadRegion_isotropicGaussian hε hσ hfx,
    InformationTheory.gaussianBadRegionProb_apply]

end GaussianBadRegionGeometry

end Papers.arxiv_2608_30473

end
