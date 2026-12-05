module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Yinghao Zheng, Marco
   Molinaro, Amitabh Basu, "Sample Complexity of Stochastic Optimization with Integer
   Variables", arXiv:2605.07239 (v1), https://arxiv.org/abs/2605.07239v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07239.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import PaperLib.Statistics.HighDimensional.SparsePacking
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Information-Theoretic Testing Inequalities and Sparse Lattice Packings

Hypothesis-testing lower bounds via Kullback–Leibler divergence, Pinsker bounded-observable
bounds, Bernoulli, product, and isotropic multivariate Gaussian KL divergences, and
Gilbert–Varshamov packings in sparse ternary hypercubes and integer balls $X_R^{(2)}$.

## Main declarations

- `fano_avg_error_ge_of_klDiv`, `klDiv_ge_of_event_separation`,
  `toReal_klDiv_ge_of_event_separation`, `ofReal_half_sq_integral_sub_le_klDiv`,
  `half_abs_integral_sub_le_sqrt_klDiv`: Fano's multi-way error bound, binary event-separation KL
  bound, and Pinsker bounded-observable inequalities.
- `klDiv_pi_eq_sum`, `klDiv_pi_const`, `klDiv_bernoulli_add_sub_le`, `boolSign`, `pmOneBernoulli`,
  `klDiv_pmOneBernoulli_le`, `klDiv_multivariateGaussian_smul_one_eq`,
  `klDiv_pi_multivariateGaussian_eq`, `klDiv_pi_multivariateGaussian_ne_top`,
  `toReal_klDiv_pi_multivariateGaussian_eq`: product KL additivity, Bernoulli KL quadratic bounds,
  and $m$-fold isotropic Gaussian location KL formulas.
- `exists_sparse_sign_packing`, `exists_l2_integer_packing`: sparse ternary sign packings in
  $\{-1, 0, 1\}^d$ and constant-norm packings in $X_R^{(2)}$ of log-size $\gtrsim H_2(d, R)$.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`), proved under
standard Lean axioms:
- Lemma B.1: `fano_avg_error_ge_of_klDiv`,
  `klDiv_ge_of_event_separation`, `toReal_klDiv_ge_of_event_separation`,
  `ofReal_half_sq_integral_sub_le_klDiv`, `half_abs_integral_sub_le_sqrt_klDiv`.
- Lemma B.2:
  `klDiv_bernoulli_add_sub_le`, `pmOneBernoulli`, `klDiv_pmOneBernoulli_le`, `klDiv_pi_eq_sum`,
  `klDiv_pi_const`, `klDiv_multivariateGaussian_smul_one_eq`, `klDiv_pi_multivariateGaussian_eq`,
  `klDiv_pi_multivariateGaussian_ne_top`, `toReal_klDiv_pi_multivariateGaussian_eq`.
- Lemma D.1: `exists_sparse_sign_packing`.
- Lemma D.2: `exists_l2_integer_packing`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_07239

/-! ### 1. Hypothesis-Testing Inequalities and Pinsker Observable Bounds -/

section TestingInequalities

/-- Multi-way Fano hypothesis-testing lower bound against a reference probability measure: for any
finite index set $V$ with $|V| \ge 2$, probability measures $(P_v)_{v \in V}$ with
$\mathrm{KL}(P_v \Vert Q) < \infty$, and decoder $\hat{v} : \Omega \to \alpha$ with measurable
decision regions $\{\omega : \hat{v}(\omega) = v\}$, the average error probability is at least
$1 - (|V|^{-1} \sum_{v \in V} \mathrm{KL}(P_v \Vert Q) + \log 2) / \log |V|$. -/
theorem fano_avg_error_ge_of_klDiv {α Ω : Type*} [MeasurableSpace Ω] {V : Finset α}
    (hV : 2 ≤ V.card) {P : α → Measure Ω} (hP : ∀ v ∈ V, IsProbabilityMeasure (P v))
    (Q : Measure Ω) [IsProbabilityMeasure Q] (hkl : ∀ v ∈ V, InformationTheory.klDiv (P v) Q ≠ ⊤)
    {vHat : Ω → α} (hmeas : ∀ v ∈ V, MeasurableSet {ω | vHat ω = v}) :
    1 - (((∑ v ∈ V, (InformationTheory.klDiv (P v) Q).toReal) / V.card + Real.log 2) /
        Real.log V.card) ≤ (∑ v ∈ V, (P v).real {ω | vHat ω ≠ v}) / V.card := by
  let A : α → Set Ω := fun v ↦ {ω | vHat ω = v}
  have hdisj : (V : Set α).PairwiseDisjoint A := fun _ _ _ _ huv ↦
    Set.disjoint_left.mpr fun _ hu hv ↦ huv (hu.symm.trans hv)
  refine (InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le hV hdisj hmeas hP Q
    hkl).trans_eq ?_
  have hcard_pos : (0 : ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have herr : ∀ v ∈ V, (P v).real {ω | vHat ω ≠ v} = 1 - (P v).real (A v) := fun v hv ↦ by
    have _ : IsProbabilityMeasure (P v) := hP v hv
    exact probReal_compl_eq_one_sub (hmeas v hv)
  rw [Finset.sum_congr rfl herr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    sub_div, div_self hcard_pos.ne']

private lemma binaryKL_ge_of_ge_one_sub_of_le {p q : unitInterval} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hp : 1 - δ ≤ (p : ℝ)) (hq : (q : ℝ) ≤ δ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / (2 * δ))) ≤ InformationTheory.binaryKL p q := by
  rw [InformationTheory.binaryKL_def]
  have h1d : 0 < 1 - δ := by linarith
  let L : ℝ := Real.log ((1 - δ) / δ)
  let g : Bool → ℝ := fun b ↦ if b then L else -L
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (ProbabilityTheory.integrable_bernoulliMeasure true false p g)
      (ProbabilityTheory.integrable_bernoulliMeasure true false q fun b ↦ Real.exp (g b)))
  rw [ProbabilityTheory.integral_bernoulliMeasure, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [g, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  have hexp1 : Real.exp L = (1 - δ) / δ := Real.exp_log (div_pos h1d hδ0)
  rw [hexp1, show Real.exp (-L) = δ / (1 - δ) by rw [Real.exp_neg, hexp1, inv_div]]
  have hmgf_pos : 0 < (q : ℝ) * ((1 - δ) / δ) + (1 - (q : ℝ)) * (δ / (1 - δ)) := by
    rcases eq_or_lt_of_le (unitInterval.nonneg q) with hq0 | hq_pos
    · rw [← hq0]; positivity
    · exact add_pos_of_pos_of_nonneg (mul_pos hq_pos (div_pos h1d hδ0))
        (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one q)) (div_nonneg hδ0.le h1d.le))
  have hmgf_le1 : (q : ℝ) * ((1 - δ) / δ) + (1 - (q : ℝ)) * (δ / (1 - δ)) ≤ 1 := by
    have hdiff : (q : ℝ) * ((1 - δ) / δ) + (1 - (q : ℝ)) * (δ / (1 - δ)) - 1 =
        ((q : ℝ) - δ) * (1 - 2 * δ) / (δ * (1 - δ)) := by field_simp [hδ0.ne', h1d.ne']; ring
    linarith [div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : (q : ℝ) - δ ≤ 0)
        (by linarith : 0 ≤ 1 - 2 * δ)) (by positivity : 0 ≤ δ * (1 - δ))]
  have hlog_mgf := Real.log_nonpos hmgf_pos.le hmgf_le1
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hlog_le : Real.log (1 / (2 * δ)) ≤ L :=
    Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ (by positivity) hδ0]; nlinarith)
  have hlog2_nn := Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith : 2 * δ ≤ 1))
  nlinarith

/-- Binary event-separation lower bound for Kullback–Leibler divergence: if $P(E) \ge 1 - \delta$
and $Q(E) \le \delta$ for measurable $E$ and $0 < \delta \le 1 / 4$, then
$\mathrm{KL}(P \Vert Q) \ge \frac{1}{2} \log \frac{1}{2\delta}$. -/
theorem klDiv_ge_of_event_separation {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set Ω} (hE : MeasurableSet E) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hPE : 1 - δ ≤ P.real E) (hQE : Q.real E ≤ δ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / (2 * δ))) ≤ InformationTheory.klDiv P Q :=
  (binaryKL_ge_of_ge_one_sub_of_le hδ0 hδ1 hPE hQE).trans
    (InformationTheory.binaryKL_measureReal_le_klDiv P Q hE)

/-- Real-valued form of `klDiv_ge_of_event_separation` when $\mathrm{KL}(P \Vert Q) < \infty$. -/
theorem toReal_klDiv_ge_of_event_separation {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) {E : Set Ω} (hE : MeasurableSet E)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hPE : 1 - δ ≤ P.real E) (hQE : Q.real E ≤ δ) :
    (1 / 2 : ℝ) * Real.log (1 / (2 * δ)) ≤ (InformationTheory.klDiv P Q).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (klDiv_ge_of_event_separation P Q hE hδ0 hδ1 hPE hQE)

/-- Variational Pinsker bound for bounded measurable observables $|Y| \le 1$:
$\frac{1}{2} (\mathbb{E}_P[Y] - \mathbb{E}_Q[Y])^2 \le \mathrm{KL}(P \Vert Q)$ in `ℝ≥0∞`. -/
theorem ofReal_half_sq_integral_sub_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : Ω → ℝ} (hY : Measurable Y) (hb : ∀ ω, |Y ω| ≤ 1) :
    ENNReal.ofReal ((∫ ω, Y ω ∂P - ∫ ω, Y ω ∂Q) ^ 2 / 2) ≤ InformationTheory.klDiv P Q := by
  have hYint (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable Y ρ :=
    Integrable.of_bound hY.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := Q) hY.aemeasurable
    (a := -1) (b := 1) (Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hb ω))
  let t : ℝ := ∫ ω, Y ω ∂P - ∫ ω, Y ω ∂Q
  have hcgf := hsg.cgf_le t
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := P) (ν := Q)
      (((hYint P).sub (integrable_const (∫ ω, Y ω ∂Q))).const_mul t) (hsg.integrable_exp_mul t))
  simp only [Pi.sub_apply]
  rw [integral_const_mul, integral_sub (hYint P) (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  rw [show ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) by ext; simp [Real.nnNorm_of_nonneg]]
    at hcgf
  simp only [ProbabilityTheory.cgf, ProbabilityTheory.mgf, NNReal.coe_one, one_mul] at hcgf
  dsimp [t] at *; linarith

/-- Pinsker expectation-difference inequality for bounded measurable observables $|Y| \le 1$:
$\frac{1}{2} |\mathbb{E}_P[Y] - \mathbb{E}_Q[Y]| \le \sqrt{\mathrm{KL}(P \Vert Q) / 2}$. -/
theorem half_abs_integral_sub_le_sqrt_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) {Y : Ω → ℝ} (hY : Measurable Y)
    (hb : ∀ ω, |Y ω| ≤ 1) :
    (1 / 2 : ℝ) * |∫ ω, Y ω ∂P - ∫ ω, Y ω ∂Q| ≤ √((InformationTheory.klDiv P Q).toReal / 2) := by
  have hsq := (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (ofReal_half_sq_integral_sub_le_klDiv P Q hY hb)
  exact Real.le_sqrt_of_sq_le (by rw [mul_pow, sq_abs]; linarith)

end TestingInequalities

/-! ### 2. Elementary KL Bounds for Bernoulli, Product, and Gaussian Measures -/

section ElementaryKLBounds

/-- Additivity of Kullback–Leibler divergence across finite product probability measures. -/
theorem klDiv_pi_eq_sum {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : Π i : ι, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    InformationTheory.klDiv (Measure.pi μ) (Measure.pi ν) =
      ∑ i : ι, InformationTheory.klDiv (μ i) (ν i) := by
  rw [InformationTheory.klDiv_pi_eq_multiInfo_add_sum (Measure.pi μ) ν,
    InformationTheory.multiInfo_pi, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(MeasureTheory.measurePreserving_eval μ i).map_eq]

/-- Additivity of Kullback–Leibler divergence for $m$-fold i.i.d. product probability measures. -/
theorem klDiv_pi_const {m : ℕ} {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.klDiv (Measure.pi fun _ : Fin m ↦ μ) (Measure.pi fun _ : Fin m ↦ ν) =
      m * InformationTheory.klDiv μ ν := by simp [klDiv_pi_eq_sum]

/-- Symmetric Bernoulli KL divergence quadratic bound: for $0 \le \alpha \le 1 / 4$,
$\mathrm{KL}(\mathrm{Bern}(1 / 2 + \alpha) \Vert \mathrm{Bern}(1 / 2 - \alpha)) \le 16 \alpha^2$. -/
theorem klDiv_bernoulli_add_sub_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) :
    InformationTheory.klDiv
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2 + α, ⟨by linarith, by linarith⟩⟩)
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2 - α, ⟨by linarith, by linarith⟩⟩) ≤
      ENNReal.ofReal (16 * α ^ 2) := by
  let p : unitInterval := ⟨1 / 2 + α, ⟨by linarith, by linarith⟩⟩
  let q : unitInterval := ⟨1 / 2 - α, ⟨by linarith, by linarith⟩⟩
  have hp0 : 0 < (p : ℝ) := by change 0 < 1 / 2 + α; linarith
  have hq0 : 0 < (q : ℝ) := by change 0 < 1 / 2 - α; linarith
  rw [← InformationTheory.binaryKL_def,
    InformationTheory.binaryKL_of_pos_of_lt_one p hq0 (by change 1 / 2 - α < 1; linarith)]
  apply ENNReal.ofReal_le_ofReal
  have h1p : 1 - (p : ℝ) = (q : ℝ) := by change 1 - (1 / 2 + α) = 1 / 2 - α; ring
  have h1q : 1 - (q : ℝ) = (p : ℝ) := by change 1 - (1 / 2 - α) = 1 / 2 + α; ring
  have hlog_inv : Real.log ((q : ℝ) / (p : ℝ)) = -Real.log ((p : ℝ) / (q : ℝ)) := by
    rw [Real.log_div hq0.ne' hp0.ne', Real.log_div hp0.ne' hq0.ne']; ring
  rw [h1p, h1q, hlog_inv, show (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
      (q : ℝ) * -Real.log ((p : ℝ) / (q : ℝ)) = 2 * α * Real.log ((1 / 2 + α) / (1 / 2 - α)) by
    change (1 / 2 + α) * _ + (1 / 2 - α) * _ = _; ring]
  have h1 : Real.log ((1 / 2 + α) / (1 / 2 - α)) ≤ 2 * α / (1 / 2 - α) :=
    (Real.log_le_sub_one_of_pos (div_pos hp0 hq0)).trans_eq
      (by rw [div_sub_one hq0.ne']; congr 1; ring)
  have h2 : 2 * α / (1 / 2 - α) ≤ 8 * α := (div_le_iff₀ hq0).mpr (by nlinarith)
  nlinarith

/-- Sign encoding $\mathrm{boolSign} : \mathrm{Bool} \to \mathbb{R}$ mapping `true` to $+1$ and
`false` to $-1$. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_def (b : Bool) : boolSign b = if b then 1 else -1 := by rfl
@[simp] lemma boolSign_true : boolSign true = 1 := by rfl
@[simp] lemma boolSign_false : boolSign false = -1 := by rfl
@[simp] lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> simp [boolSign_def]
@[simp] lemma sq_boolSign (b : Bool) : boolSign b ^ 2 = 1 := by cases b <;> simp [boolSign_def]
lemma measurable_boolSign : Measurable boolSign := measurable_of_countable _

/-- Biased Rademacher law on `Bool` representing $\{\pm 1\}$ via `boolSign`, assigning probability
$(1 + \rho) / 2$ to `true` ($+1$) and $(1 - \rho) / 2$ to `false` ($-1$) for $\rho \in [-1, 1]$. -/
noncomputable def pmOneBernoulli (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨(1 + ρ) / 2, ⟨by linarith, by linarith⟩⟩

lemma pmOneBernoulli_def (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    pmOneBernoulli ρ hρ0 hρ1 =
      ProbabilityTheory.bernoulliMeasure true false ⟨(1 + ρ) / 2, ⟨by linarith, by linarith⟩⟩ := by
  rfl

/-- `pmOneBernoulli ρ hρ0 hρ1` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasurePmOneBernoulli (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (pmOneBernoulli ρ hρ0 hρ1) := by rw [pmOneBernoulli_def]; infer_instance

lemma pmOneBernoulli_real_singleton (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (b : Bool) :
    (pmOneBernoulli ρ hρ0 hρ1).real {b} = (1 + ρ * boolSign b) / 2 := by
  rw [pmOneBernoulli_def]
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) (by simp)]; simp [boolSign_def]; ring
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (by simp) (by simp)]; simp [boolSign_def]

lemma integral_boolSign_pmOneBernoulli (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∫ b, boolSign b ∂pmOneBernoulli ρ hρ0 hρ1 = ρ := by
  rw [pmOneBernoulli_def, ProbabilityTheory.integral_bernoulliMeasure]; simp [boolSign_def]; ring

/-- Quadratic KL divergence upper bound for opposite-bias Rademacher laws: for $0 \le \rho \le
1 / 2$, $\mathrm{KL}(P_+ \Vert P_-) \le 4 \rho^2$ where $P_\pm(s) = (1 \pm \rho s) / 2$. -/
theorem klDiv_pmOneBernoulli_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) :
    InformationTheory.klDiv (pmOneBernoulli ρ (by linarith) (by linarith))
      (pmOneBernoulli (-ρ) (by linarith) (by linarith)) ≤ ENNReal.ofReal (4 * ρ ^ 2) := by
  rw [pmOneBernoulli_def, pmOneBernoulli_def]
  have hp_eq : (⟨(1 + ρ) / 2, ⟨by linarith, by linarith⟩⟩ : unitInterval) =
      ⟨1 / 2 + ρ / 2, ⟨by linarith, by linarith⟩⟩ := by ext; ring
  have hq_eq : (⟨(1 + -ρ) / 2, ⟨by linarith, by linarith⟩⟩ : unitInterval) =
      ⟨1 / 2 - ρ / 2, ⟨by linarith, by linarith⟩⟩ := by ext; ring
  rw [hp_eq, hq_eq]
  exact (klDiv_bernoulli_add_sub_le (α := ρ / 2) (by linarith) (by linarith)).trans_eq
    (by congr 1; ring)

/-- Single-sample Kullback–Leibler divergence between isotropic multivariate Gaussians
$\mathcal{N}(\theta, \sigma^2 I_k)$ and $\mathcal{N}(\theta', \sigma^2 I_k)$. -/
theorem klDiv_multivariateGaussian_smul_one_eq {k : ℕ}
    (θ θ' : EuclideanSpace ℝ (Fin k)) {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian θ ((σ ^ 2) • 1))
      (ProbabilityTheory.multivariateGaussian θ' ((σ ^ 2) • 1)) =
      ENNReal.ofReal (1 / (2 * σ ^ 2) * ‖θ - θ'‖ ^ 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [InformationTheory.klDiv_multivariateGaussian_same_cov θ θ' (Matrix.PosDef.one.smul hσ2)]
  congr 1
  have hinv : ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hσ2.ne', one_smul, mul_one])
  have hone : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin (θ' - θ) = θ' - θ := by
    ext i; have := congr_fun (Matrix.ofLp_toLpLin 2 2 (1 : Matrix (Fin k) (Fin k) ℝ) (θ' - θ)) i
    simp at this ⊢
  rw [hinv, map_smul, LinearMap.smul_apply, hone, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sub_rev]; field_simp [hσ.ne']

/-- Exact Kullback–Leibler divergence of $m$-fold product isotropic multivariate Gaussians:
$\mathrm{KL}(\mathcal{N}(\theta, \sigma^2 I_k)^{\otimes m} \Vert \mathcal{N}(\theta', \sigma^2
I_k)^{\otimes m}) = \frac{m}{2\sigma^2} \|\theta - \theta'\|_2^2$. -/
theorem klDiv_pi_multivariateGaussian_eq (k m : ℕ)
    (θ θ' : EuclideanSpace ℝ (Fin k)) {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.klDiv
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.multivariateGaussian θ ((σ ^ 2) • 1))
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.multivariateGaussian θ' ((σ ^ 2) • 1)) =
      ENNReal.ofReal ((m : ℝ) / (2 * σ ^ 2) * ‖θ - θ'‖ ^ 2) := by
  rw [klDiv_pi_const, klDiv_multivariateGaussian_smul_one_eq θ θ' hσ,
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]; congr 1; ring

/-- Finiteness of $m$-fold product isotropic Gaussian Kullback–Leibler divergence. -/
theorem klDiv_pi_multivariateGaussian_ne_top (k m : ℕ)
    (θ θ' : EuclideanSpace ℝ (Fin k)) {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.klDiv
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.multivariateGaussian θ ((σ ^ 2) • 1))
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.multivariateGaussian θ' ((σ ^ 2) • 1)) ≠ ⊤ := by
  rw [klDiv_pi_multivariateGaussian_eq k m θ θ' hσ]; exact ENNReal.ofReal_ne_top

/-- Real-valued form of `klDiv_pi_multivariateGaussian_eq`. -/
theorem toReal_klDiv_pi_multivariateGaussian_eq (k m : ℕ)
    (θ θ' : EuclideanSpace ℝ (Fin k)) {σ : ℝ} (hσ : 0 < σ) :
    (InformationTheory.klDiv
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.multivariateGaussian θ ((σ ^ 2) • 1))
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.multivariateGaussian θ' ((σ ^ 2) • 1))).toReal =
      (m : ℝ) / (2 * σ ^ 2) * ‖θ - θ'‖ ^ 2 := by
  rw [klDiv_pi_multivariateGaussian_eq k m θ θ' hσ, ENNReal.toReal_ofReal (by positivity)]

end ElementaryKLBounds

/-! ### 3. Sparse Ternary Sign Packings -/

section SparseSignPacking

private noncomputable def embedPrefixSign (d s : ℕ) (x : Fin s → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ if h : i.val < s then boolSign (x ⟨i.val, h⟩) else 0

private lemma embedPrefixSign_apply (d s : ℕ) (x : Fin s → Bool) (i : Fin d) :
    embedPrefixSign d s x i = if h : i.val < s then boolSign (x ⟨i.val, h⟩) else 0 := by rfl

private lemma embedPrefixSign_injective {d s : ℕ} (hs : s ≤ d) :
    Function.Injective (embedPrefixSign d s) := by
  intro x y hxy; ext ⟨j, hj⟩
  have hi := congr_fun (congrArg (WithLp.equiv 2 (Fin d → ℝ)) hxy) ⟨j, hj.trans_le hs⟩
  simp only [embedPrefixSign, Equiv.apply_symm_apply, hj, ↓reduceDIte] at hi
  cases hxj : x ⟨j, hj⟩ <;> cases hyj : y ⟨j, hj⟩ <;> simp_all [boolSign_def]
  all_goals norm_num at hi

private lemma norm_sq_embedPrefixSign {d s : ℕ} (hs : s ≤ d) (x : Fin s → Bool) :
    ‖embedPrefixSign d s x‖ ^ 2 = (s : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∀ i : Fin d, ‖embedPrefixSign d s x i‖ ^ 2 = if i.val < s then 1 else 0 := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs, embedPrefixSign_apply]; split_ifs <;> simp
  simp_rw [hsq, Finset.sum_boole]; congr 1
  have hcard : (Finset.univ.filter fun i : Fin d ↦ i.val < s) =
      (Finset.univ : Finset (Fin s)).map ⟨Fin.castLE hs, Fin.castLE_injective hs⟩ := by
    ext ⟨i, _⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun h ↦ ⟨⟨i, h⟩, rfl⟩, fun ⟨⟨_, hk⟩, heq⟩ ↦ by cases heq; exact hk⟩
  rw [hcard, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma inner_embedPrefixSign {d s : ℕ} (hs : s ≤ d) (x y : Fin s → Bool) :
    inner ℝ (embedPrefixSign d s x) (embedPrefixSign d s y) =
      (s : ℝ) - 2 * (hammingDist x y : ℝ) := by
  rw [PiLp.inner_apply]
  let emb : Fin s ↪ Fin d := ⟨Fin.castLE hs, Fin.castLE_injective hs⟩
  have hsum : ∑ i : Fin d, inner ℝ (embedPrefixSign d s x i) (embedPrefixSign d s y i) =
      ∑ j : Fin s, boolSign (x j) * boolSign (y j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [emb, embedPrefixSign_apply, mul_comm]
    · intro i _ hi
      have hnot : ¬ i.val < s := fun h ↦
        hi (Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, rfl⟩)
      simp [embedPrefixSign_apply, hnot]
  have hterm : ∀ j : Fin s, boolSign (x j) * boolSign (y j) =
      (1 : ℝ) - 2 * (if x j ≠ y j then 1 else 0) := fun j ↦ by
    cases x j <;> cases y j <;> norm_num [boolSign_def]
  rw [hsum]; simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]; rfl

private lemma card_bool_hammingBall_le (s r : ℕ) (x : Fin s → Bool) :
    (Finset.univ.filter fun y : Fin s → Bool ↦ hammingDist x y ≤ r).card ≤
      ∑ k ∈ Finset.range (r + 1), s.choose k := by
  let diffSet : (Fin s → Bool) → Finset (Fin s) := fun y ↦ Finset.univ.filter fun j ↦ x j ≠ y j
  let ball : Finset (Fin s → Bool) := Finset.univ.filter fun y ↦ hammingDist x y ≤ r
  have hinj : Set.InjOn diffSet ↑ball := fun y₁ _ y₂ _ hEq ↦ by
    ext j; have hj := Finset.ext_iff.mp hEq j
    simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases hx : x j <;> cases hy₁ : y₁ j <;> cases hy₂ : y₂ j <;> simp_all
  let target : Finset (Finset (Fin s)) :=
    (Finset.range (r + 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin s)).powersetCard k
  have hmaps : Set.MapsTo diffSet ↑ball ↑target := fun y hy ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hy; rw [Finset.mem_coe, Finset.mem_biUnion]
    have hcard : (diffSet y).card = hammingDist x y := rfl
    exact ⟨(diffSet y).card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  exact (Finset.card_le_card_of_injOn diffSet hmaps hinj).trans
    (Finset.card_biUnion_le.trans_eq (by simp [Finset.card_powersetCard, Fintype.card_fin]))

private lemma sum_choose_quarter_pow_four_le {s : ℕ} :
    (∑ k ∈ Finset.range (s / 4 + 1), s.choose k) ^ 4 * (2 ^ s) ^ 4 ≤ 81 ^ s * 2 ^ s := by
  set r : ℕ := s / 4; have hr : r ≤ s := Nat.div_le_self s 4
  have hsub : (∑ k ∈ Finset.range (r + 1), s.choose k) * 2 ^ (s - r) ≤ 3 ^ s := by
    calc (∑ k ∈ Finset.range (r + 1), s.choose k) * 2 ^ (s - r)
        = ∑ k ∈ Finset.range (r + 1), s.choose k * 2 ^ (s - r) := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.range (r + 1), s.choose k * 2 ^ (s - k) :=
          Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hk; omega))
      _ ≤ ∑ k ∈ Finset.range (s + 1), s.choose k * 2 ^ (s - k) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = 3 ^ s := by
          rw [show 3 = 1 + 2 by rfl, add_pow]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hmul : (∑ k ∈ Finset.range (r + 1), s.choose k) * 2 ^ s ≤ 3 ^ s * 2 ^ r := by
    rw [show 2 ^ s = 2 ^ (s - r) * 2 ^ r by rw [← pow_add, Nat.sub_add_cancel hr], ← mul_assoc]
    exact Nat.mul_le_mul_right _ hsub
  calc (∑ k ∈ Finset.range (r + 1), s.choose k) ^ 4 * (2 ^ s) ^ 4
      ≤ (3 ^ s * 2 ^ r) ^ 4 := by rw [← mul_pow]; exact Nat.pow_le_pow_left hmul 4
    _ = 81 ^ s * 2 ^ (4 * r) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s 4, pow_mul, mul_comm r 4]; norm_num
    _ ≤ 81 ^ s * 2 ^ s :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le s 4))

private lemma exists_dense_regime_packing {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hd12 : d ≤ 12 * s) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin d)), 2 ≤ U.card ∧
      (∀ u ∈ U, (∀ i : Fin d, u i = -1 ∨ u i = 0 ∨ u i = 1) ∧ ‖u‖ ^ 2 = s) ∧
      (∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → inner ℝ u u' ≤ (s : ℝ) / 2) ∧
      (Real.log (128 / 81) / 20) * (s : ℝ) * Real.log (Real.exp 1 * d / s) ≤
        Real.log U.card := by
  let B : ℕ := ∑ k ∈ Finset.range (s / 4 + 1), s.choose k
  obtain ⟨A, _, hA_sep, hA_card⟩ :=
    ProbabilityTheory.exists_maximal_separated_subset_card_ge
      (Finset.univ : Finset (Fin s → Bool)) hammingDist
      (fun _ _ ↦ hammingDist_self _) (fun u _ v _ ↦ hammingDist_comm u v) (s / 4) B
      (fun x _ ↦ card_bool_hammingBall_le s (s / 4) x)
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin] at hA_card
  have h128 : 128 ^ s ≤ A.card ^ 4 * 81 ^ s := by
    have h1 : (2 ^ s) ^ 4 ≤ A.card ^ 4 * B ^ 4 :=
      (Nat.pow_le_pow_left hA_card 4).trans_eq (mul_pow _ _ 4)
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ s)
    calc 128 ^ s * 2 ^ s = (2 ^ s) ^ 4 * (2 ^ s) ^ 4 := by
          rw [pow_right_comm 2 s 4, ← mul_pow, ← mul_pow]; norm_num
      _ ≤ (A.card ^ 4 * B ^ 4) * (2 ^ s) ^ 4 := Nat.mul_le_mul_right _ h1
      _ = A.card ^ 4 * (B ^ 4 * (2 ^ s) ^ 4) := by ring
      _ ≤ (A.card ^ 4 * 81 ^ s) * 2 ^ s := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ sum_choose_quarter_pow_four_le
  have hA_ge2 : 2 ≤ A.card := by
    by_contra! hlt
    have hle1 : A.card ^ 4 ≤ 1 := by interval_cases A.card <;> norm_num
    have hbad : 128 ^ s ≤ 81 ^ s := h128.trans ((Nat.mul_le_mul_right _ hle1).trans_eq (one_mul _))
    exact absurd hbad (not_le_of_gt (Nat.pow_lt_pow_left (by norm_num) (by omega)))
  classical
  let U : Finset (EuclideanSpace ℝ (Fin d)) := A.image (embedPrefixSign d s)
  have hU_card : U.card = A.card := Finset.card_image_of_injective _ (embedPrefixSign_injective hsd)
  refine ⟨U, hU_card ▸ hA_ge2, ?_, ?_, ?_⟩
  · intro u hu; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨fun i ↦ ?_, norm_sq_embedPrefixSign hsd x⟩
    rw [embedPrefixSign_apply]; split_ifs with h
    · cases x ⟨i.val, h⟩ <;> simp [boolSign_def]
    · exact Or.inr (Or.inl rfl)
  · intro u hu u' hu' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu'
    have hdist : s / 4 + 1 ≤ hammingDist x y := hA_sep x hx y hy fun h ↦ hne (congrArg _ h)
    have h4 : (s : ℝ) ≤ 4 * (hammingDist x y : ℝ) := by exact_mod_cast (by omega)
    rw [inner_embedPrefixSign hsd]; linarith
  · rw [hU_card]
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (hs1.trans hsd)
    have hreal : ((128 : ℝ) / 81) ^ s ≤ (A.card : ℝ) ^ (4 : ℕ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]; exact_mod_cast h128
    have hlogA : (Real.log (128 / 81) / 4) * (s : ℝ) ≤ Real.log (A.card : ℝ) := by
      have h := Real.log_le_log (by positivity) hreal
      rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h; linarith
    have hlog_le5 : Real.log (Real.exp 1 * d / s) ≤ 5 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h16 : (16 : ℝ) ≤ (Real.exp 1) ^ (4 : ℕ) :=
        (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) h2e 4)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h16
      have hd_div : (d : ℝ) / (s : ℝ) ≤ 12 := (div_le_iff₀ hs_pos).mpr (by exact_mod_cast hd12)
      have hdiv_le : Real.exp 1 * (d : ℝ) / (s : ℝ) ≤ Real.exp 5 := by
        rw [mul_div_assoc, show Real.exp 5 = Real.exp 1 * Real.exp 4 by
          rw [← Real.exp_add]; norm_num]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
      exact (Real.log_le_log (by positivity) hdiv_le).trans_eq (Real.log_exp 5)
    have hlog128_pos : 0 < Real.log (128 / 81) := Real.log_pos (by norm_num)
    calc (Real.log (128 / 81) / 20) * (s : ℝ) * Real.log (Real.exp 1 * d / s)
        ≤ (Real.log (128 / 81) / 20) * (s : ℝ) * 5 := by gcongr
      _ = (Real.log (128 / 81) / 4) * (s : ℝ) := by ring
      _ ≤ Real.log (A.card : ℝ) := hlogA

private lemma choose_sub_mul_pow_le :
    ∀ (r : ℕ) {d s : ℕ}, r ≤ s → s ≤ d → (d - r).choose (s - r) * d ^ r ≤ d.choose s * s ^ r
  | 0, _, _, _, _ => by simp
  | r + 1, d, s, hr, hsd => by
    have hrs : r ≤ s := by omega
    have ih := choose_sub_mul_pow_le r hrs hsd; set d' : ℕ := d - r; set s' : ℕ := s - r
    have hstep_id : d' * (d' - 1).choose (s' - 1) = d'.choose s' * s' := by
      have h := Nat.add_one_mul_choose_eq (d' - 1) (s' - 1)
      rw [show d' - 1 + 1 = d' by omega, show s' - 1 + 1 = s' by omega] at h; linarith
    have hsd_mul : s' * d ≤ s * d' := by
      have h1 : (s - r) * d + r * d = s * d := by rw [← Nat.add_mul, Nat.sub_add_cancel hrs]
      have h2 : s * (d - r) + s * r = s * d := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (hrs.trans hsd)]
      have h3 : s * r ≤ r * d := (mul_comm s r).trans_le (Nat.mul_le_mul_left r hsd)
      dsimp [d', s']; omega
    have hstep : (d - (r + 1)).choose (s - (r + 1)) * d ≤ (d - r).choose (s - r) * s := by
      rw [show d - (r + 1) = d' - 1 by omega, show s - (r + 1) = s' - 1 by omega]
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < d')
      calc d' * ((d' - 1).choose (s' - 1) * d)
          = d'.choose s' * (s' * d) := by rw [← mul_assoc, hstep_id, mul_assoc]
        _ ≤ d'.choose s' * (s * d') := Nat.mul_le_mul_left _ hsd_mul
        _ = d' * (d'.choose s' * s) := by ring
    calc (d - (r + 1)).choose (s - (r + 1)) * d ^ (r + 1)
        ≤ ((d - r).choose (s - r) * s) * d ^ r := by
          rw [pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ hstep
      _ = ((d - r).choose (s - r) * d ^ r) * s := by ring
      _ ≤ d.choose s * s ^ (r + 1) := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih

private noncomputable def indicatorVec {d : ℕ} (I : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ if i ∈ I then 1 else 0

private lemma indicatorVec_apply {d : ℕ} (I : Finset (Fin d)) (i : Fin d) :
    indicatorVec I i = if i ∈ I then 1 else 0 := by rfl

private lemma indicatorVec_injective (d : ℕ) : Function.Injective (@indicatorVec d) := by
  intro I J hIJ; ext i
  have hi := congr_fun (congrArg (WithLp.equiv 2 (Fin d → ℝ)) hIJ) i
  simp only [indicatorVec, Equiv.apply_symm_apply] at hi
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp_all

private lemma norm_sq_indicatorVec {d : ℕ} (I : Finset (Fin d)) :
    ‖indicatorVec I‖ ^ 2 = (I.card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∀ i : Fin d, ‖indicatorVec I i‖ ^ 2 = if i ∈ I then 1 else 0 := fun i ↦ by
    rw [indicatorVec_apply]; split_ifs <;> simp
  simp only [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma inner_indicatorVec {d : ℕ} (I J : Finset (Fin d)) :
    inner ℝ (indicatorVec I) (indicatorVec J) = ((I ∩ J).card : ℝ) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin d, inner ℝ (indicatorVec I i) (indicatorVec J i) =
      if i ∈ I ∩ J then (1 : ℝ) else 0 := fun i ↦ by
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp [indicatorVec_apply, hI, hJ]
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma card_overlapBall_le {d s r₀ : ℕ} (hr₀ : r₀ ≤ s)
    {I : Finset (Fin d)} (hI : I.card = s) :
    (((Finset.univ : Finset (Fin d)).powersetCard s).filter
        fun J ↦ s - (I ∩ J).card ≤ s - r₀).card ≤ s.choose r₀ * (d - r₀).choose (s - r₀) := by
  let cover : Finset (Finset (Fin d)) := (I.powersetCard r₀).biUnion fun K ↦
    ((Finset.univ \ K).powersetCard (s - r₀)).image fun M ↦ K ∪ M
  have hsub : (((Finset.univ : Finset (Fin d)).powersetCard s).filter
      fun J ↦ s - (I ∩ J).card ≤ s - r₀) ⊆ cover := fun J hJ ↦ by
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ; obtain ⟨⟨_, hJcard⟩, hdist⟩ := hJ
    have hinter_le : (I ∩ J).card ≤ s := (Finset.card_le_card Finset.inter_subset_left).trans_eq hI
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq (by omega : r₀ ≤ (I ∩ J).card)
    have hKJ : K ⊆ J := hKsub.trans Finset.inter_subset_right
    refine Finset.mem_biUnion.mpr ⟨K, Finset.mem_powersetCard.mpr
      ⟨hKsub.trans Finset.inter_subset_left, hKcard⟩, Finset.mem_image.mpr ⟨J \ K,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ J) Subset.rfl,
          by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKJ, hJcard, hKcard]⟩,
        Finset.union_sdiff_of_subset hKJ⟩⟩
  calc (((Finset.univ : Finset (Fin d)).powersetCard s).filter
          fun J ↦ s - (I ∩ J).card ≤ s - r₀).card
      ≤ ∑ K ∈ I.powersetCard r₀, ((Finset.univ \ K).powersetCard (s - r₀)).card :=
        (Finset.card_le_card hsub).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
    _ = ∑ K ∈ I.powersetCard r₀, (d - r₀).choose (s - r₀) :=
        Finset.sum_congr rfl fun K hK ↦ by
          rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin, (Finset.mem_powersetCard.mp hK).2]
    _ = s.choose r₀ * (d - r₀).choose (s - r₀) := by
        rw [Finset.sum_const, Finset.card_powersetCard, hI, smul_eq_mul]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
  calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
    _ ≤ 4 := by nlinarith [Real.exp_pos (1 / 2)]

private lemma exists_sparse_regime_packing {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hd12 : 12 * s < d) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin d)), 2 ≤ U.card ∧
      (∀ u ∈ U, (∀ i : Fin d, u i = -1 ∨ u i = 0 ∨ u i = 1) ∧ ‖u‖ ^ 2 = s) ∧
      (∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → inner ℝ u u' ≤ (s : ℝ) / 2) ∧
      (1 / 8 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * d / s) ≤ Real.log U.card := by
  let U₀ : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard s
  let r₀ : ℕ := s / 2 + 1; have hr₀_ne : r₀ ≠ 0 := Nat.succ_ne_zero _
  have hr₀_le : r₀ ≤ s := by omega
  let dist : Finset (Fin d) → Finset (Fin d) → ℕ := fun I J ↦ s - (I ∩ J).card
  let B : ℕ := s.choose r₀ * (d - r₀).choose (s - r₀)
  obtain ⟨A, hA_sub, hA_sep, hA_card⟩ :=
    ProbabilityTheory.exists_maximal_separated_subset_card_ge U₀ dist
      (fun I hI ↦ by simp [dist, (Finset.mem_powersetCard.mp hI).2])
      (fun I _ J _ ↦ by simp [dist, Finset.inter_comm]) (s - r₀) B
      (fun I hI ↦ card_overlapBall_le hr₀_le (Finset.mem_powersetCard.mp hI).2)
  rw [show U₀.card = d.choose s by simp [U₀, Finset.card_powersetCard, Fintype.card_fin]] at hA_card
  have hchoose_le : s.choose r₀ ≤ 4 ^ r₀ := by
    have h2 : s.choose r₀ ≤ 2 ^ s := by
      calc s.choose r₀ = ((Finset.univ : Finset (Fin s)).powersetCard r₀).card := by simp
        _ ≤ (Finset.univ : Finset (Fin s)).powerset.card :=
            Finset.card_le_card fun _ hT ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
        _ = 2 ^ s := by simp
    exact h2.trans ((Nat.pow_le_pow_right (by norm_num) (by omega : s ≤ 2 * r₀)).trans_eq
      (by rw [pow_mul]; norm_num))
  have hdr_pos : d ^ r₀ ≤ A.card * (4 * s) ^ r₀ := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hsd)
    calc d.choose s * d ^ r₀ ≤ (A.card * B) * d ^ r₀ := Nat.mul_le_mul_right _ hA_card
      _ = A.card * s.choose r₀ * ((d - r₀).choose (s - r₀) * d ^ r₀) := by dsimp [B]; ring
      _ ≤ A.card * s.choose r₀ * (d.choose s * s ^ r₀) :=
          Nat.mul_le_mul_left _ (choose_sub_mul_pow_le r₀ hr₀_le hsd)
      _ ≤ A.card * 4 ^ r₀ * (d.choose s * s ^ r₀) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hchoose_le)
      _ = d.choose s * (A.card * (4 * s) ^ r₀) := by rw [mul_pow]; ring
  have hA_ge2 : 2 ≤ A.card := by
    have hlt : (8 * s) ^ r₀ < d ^ r₀ := Nat.pow_lt_pow_left (by omega) hr₀_ne
    have h2pow : 2 * (4 * s) ^ r₀ ≤ (8 * s) ^ r₀ :=
      (Nat.mul_le_mul_right _ (Nat.le_self_pow hr₀_ne 2)).trans_eq (by rw [← mul_pow]; ring_nf)
    exact (Nat.lt_of_mul_lt_mul_right ((h2pow.trans_lt hlt).trans_le hdr_pos)).le
  classical
  let U : Finset (EuclideanSpace ℝ (Fin d)) := A.image indicatorVec
  have hU_card : U.card = A.card := Finset.card_image_of_injective _ (indicatorVec_injective d)
  refine ⟨U, hU_card ▸ hA_ge2, ?_, ?_, ?_⟩
  · intro u hu; obtain ⟨I, hIA, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨fun i ↦ ?_, by rw [norm_sq_indicatorVec, (Finset.mem_powersetCard.mp (hA_sub hIA)).2]⟩
    rw [indicatorVec_apply]; split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · intro u hu u' hu' hne
    obtain ⟨I, hIA, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨J, hJA, rfl⟩ := Finset.mem_image.mp hu'
    have hsep := hA_sep I hIA J hJA fun h ↦ hne (congrArg _ h)
    have hinter : 2 * (I ∩ J).card ≤ s := by dsimp [dist, r₀] at hsep; omega
    have hreal : 2 * ((I ∩ J).card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hinter
    rw [inner_indicatorVec]; linarith
  · rw [hU_card]
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hratio : ((d : ℝ) / (4 * s)) ^ r₀ ≤ (A.card : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]; exact_mod_cast hdr_pos
    have hratio_gt1 : 1 ≤ (d : ℝ) / (4 * s) :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : 4 * s ≤ d))
    have hpow4 : Real.exp 1 * (d : ℝ) / (s : ℝ) ≤ ((d : ℝ) / (4 * s)) ^ (4 : ℕ) := by
      have hd_div : (12 : ℝ) ≤ (d : ℝ) / (s : ℝ) :=
        (le_div_iff₀ hs_pos).mpr (by exact_mod_cast (by omega : 12 * s ≤ d))
      have hcube := pow_le_pow_left₀ (by norm_num) hd_div 3
      have hexp : Real.exp 1 ≤ 27 / 4 := exp_one_le_four.trans (by norm_num)
      calc Real.exp 1 * (d : ℝ) / (s : ℝ) = Real.exp 1 * ((d : ℝ) / (s : ℝ)) := mul_div_assoc _ _ _
        _ ≤ (27 / 4) * ((d : ℝ) / (s : ℝ)) := mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (((12 : ℝ) ^ (3 : ℕ)) / 256) * ((d : ℝ) / (s : ℝ)) := by norm_num
        _ ≤ ((((d : ℝ) / (s : ℝ)) ^ (3 : ℕ)) / 256) * ((d : ℝ) / (s : ℝ)) := by gcongr
        _ = ((d : ℝ) / (4 * s)) ^ (4 : ℕ) := by field_simp [hs_pos.ne']; ring
    have hlog4 : Real.log (Real.exp 1 * d / s) ≤ 4 * Real.log ((d : ℝ) / (4 * s)) := by
      have h := Real.log_le_log (by positivity) hpow4; rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hlogA : (r₀ : ℝ) * Real.log ((d : ℝ) / (4 * s)) ≤ Real.log (A.card : ℝ) := by
      have h := Real.log_le_log (by positivity) hratio; rwa [Real.log_pow] at h
    have hr₀_ge : (s : ℝ) / 2 ≤ (r₀ : ℝ) := by
      have h2r : (s : ℝ) ≤ 2 * (r₀ : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * r₀)
      linarith
    calc (1 / 8 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * d / s)
        ≤ (1 / 8 : ℝ) * (s : ℝ) * (4 * Real.log ((d : ℝ) / (4 * s))) := by gcongr
      _ = ((s : ℝ) / 2) * Real.log ((d : ℝ) / (4 * s)) := by ring
      _ ≤ (r₀ : ℝ) * Real.log ((d : ℝ) / (4 * s)) :=
          mul_le_mul_of_nonneg_right hr₀_ge (Real.log_nonneg hratio_gt1)
      _ ≤ Real.log (A.card : ℝ) := hlogA

/-- Sparse ternary sign packing in $\{-1, 0, 1\}^d$: there exists a universal constant $c > 0$ such
that for every $d \ge 1$ and $1 \le s \le d$, there is a finite subset $U \subseteq \{-1, 0, 1\}^d$
with $|U| \ge 2$, $\|\mathbf{u}\|_2^2 = s$ for all $\mathbf{u} \in U$, pairwise inner products
$\langle \mathbf{u}, \mathbf{u}' \rangle \le s / 2$ for $\mathbf{u} \ne \mathbf{u}'$, and
$\log |U| \ge c \, s \log(e d / s)$. -/
theorem exists_sparse_sign_packing :
    ∃ c : ℝ, 0 < c ∧ ∀ (d s : ℕ), 1 ≤ d → 1 ≤ s → s ≤ d →
      ∃ U : Finset (EuclideanSpace ℝ (Fin d)), 2 ≤ U.card ∧
        (∀ u ∈ U, (∀ i : Fin d, u i = -1 ∨ u i = 0 ∨ u i = 1) ∧ ‖u‖ ^ 2 = s) ∧
        (∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → inner ℝ u u' ≤ (s : ℝ) / 2) ∧
        c * (s : ℝ) * Real.log (Real.exp 1 * d / s) ≤ Real.log U.card := by
  let c : ℝ := min (Real.log (128 / 81) / 20) (1 / 8)
  have hc_pos : 0 < c := lt_min (div_pos (Real.log_pos (by norm_num)) (by norm_num)) (by norm_num)
  refine ⟨c, hc_pos, fun d s _ hs1 hsd ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * d / s) := by
    apply Real.log_nonneg; rw [one_le_div (by exact_mod_cast hs1)]
    have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hsd_r : (s : ℝ) ≤ d := by exact_mod_cast hsd
    nlinarith
  rcases le_or_gt d (12 * s) with hd12 | hd12
  · obtain ⟨U, hcard, hmem, hsep, hlog⟩ := exists_dense_regime_packing hs1 hsd hd12
    exact ⟨U, hcard, hmem, hsep, le_trans (by gcongr; exact min_le_left _ _) hlog⟩
  · obtain ⟨U, hcard, hmem, hsep, hlog⟩ := exists_sparse_regime_packing hs1 hsd hd12
    exact ⟨U, hcard, hmem, hsep, le_trans (by gcongr; exact min_le_right _ _) hlog⟩

end SparseSignPacking

/-! ### 4. Constant-Norm Packings in Euclidean Integer Balls -/

section L2IntegerPacking

/-- Constant-norm packing in the Euclidean integer ball $X_R^{(2)} = B_R^{(2)} \cap \mathbb{Z}^d$:
there exists an absolute constant $c > 0$ such that for all $d \ge 1$ and $R \ge 1$, one can find a
finite subset $W \subseteq X_R^{(2)}$ with $|W| \ge 2$ and a radius $r \in [R / 2, R]$ satisfying
$\|\mathbf{w}\|_2 = r$ for all $\mathbf{w} \in W$, $\langle \mathbf{w}, \mathbf{w}' \rangle \le
r^2 / 2$ and $\|\mathbf{w} - \mathbf{w}'\|_2^2 \ge r^2$ for distinct $\mathbf{w}, \mathbf{w}' \in
W$, and $\log |W| \ge c \, H_2(d, R)$. -/
theorem exists_l2_integer_packing :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (R : ℝ), 1 ≤ d → 1 ≤ R →
      ∃ (W : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ),
        (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ l2IntBall d R ∧ 2 ≤ W.card ∧
        R / 2 ≤ r ∧ r ≤ R ∧ (∀ w ∈ W, ‖w‖ = r) ∧
        (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → inner ℝ w w' ≤ r ^ 2 / 2) ∧
        (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → r ^ 2 ≤ ‖w - w'‖ ^ 2) ∧
        c * l2IntEntropy d R ≤ Real.log W.card := by
  obtain ⟨c, hc, hpack⟩ := exists_sparse_sign_packing
  refine ⟨c, hc, fun d R hd hR ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hfloor1 : 1 ≤ ⌊R ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  let s : ℕ := min d ⌊R ^ 2⌋₊
  obtain ⟨U, hU_card, hU_mem, hU_sep, hU_log⟩ :=
    hpack d s hd (le_min hd hfloor1) (Nat.min_le_left d ⌊R ^ 2⌋₊)
  let q : ℕ := if ⌊R ^ 2⌋₊ ≤ d then 1 else ⌊R / √(d : ℝ)⌋₊
  have hq1 : 1 ≤ q := by
    dsimp [q]; split_ifs with hle
    · exact le_rfl
    · push Not at hle
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have h2 : ((d + 1 : ℕ) : ℝ) ≤ R ^ 2 :=
        (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      have hsqrt_lt : √(d : ℝ) < R := by push_cast at h2; nlinarith [Real.sq_sqrt hd_pos.le]
      exact Nat.le_floor (by exact_mod_cast (one_le_div hsqrt_pos).mpr hsqrt_lt.le)
  let r : ℝ := (q : ℝ) * √(s : ℝ)
  have hr_bounds : R / 2 ≤ r ∧ r ≤ R := by
    dsimp [q, r]; split_ifs with hle
    · rw [show s = ⌊R ^ 2⌋₊ from Nat.min_eq_right hle, Nat.cast_one, one_mul]
      have hlt : R ^ 2 < (⌊R ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (R ^ 2)
      have hfl_ge1 : (1 : ℝ) ≤ (⌊R ^ 2⌋₊ : ℝ) := by exact_mod_cast hfloor1
      exact ⟨Real.le_sqrt_of_sq_le (by linarith),
        (Real.sqrt_le_sqrt (Nat.floor_le (by positivity))).trans_eq (Real.sqrt_sq hR0)⟩
    · push Not at hle; rw [show s = d from Nat.min_eq_left hle.le]
      have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
      have hq1_sub : 1 ≤ ⌊R / √(d : ℝ)⌋₊ := by simpa [q, not_le.mpr hle] using hq1
      have hlt : R / √(d : ℝ) < (⌊R / √(d : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (R / √(d : ℝ))
      have hfl_ge1 : (1 : ℝ) ≤ (⌊R / √(d : ℝ)⌋₊ : ℝ) := by exact_mod_cast hq1_sub
      refine ⟨?_, (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
        hsqrt_pos.le).trans_eq (div_mul_cancel₀ R hsqrt_pos.ne')⟩
      have h2 : R / √(d : ℝ) ≤ 2 * (⌊R / √(d : ℝ)⌋₊ : ℝ) := by linarith
      linarith [(div_le_iff₀ hsqrt_pos).mp h2]
  classical
  let scale : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ (q : ℝ) • u
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  let W : Finset (EuclideanSpace ℝ (Fin d)) := U.image scale
  have hW_card : W.card = U.card :=
    Finset.card_image_of_injective _ fun _ _ huv ↦ (smul_right_inj hq_pos.ne').mp huv
  have hW_norm : ∀ w ∈ W, ‖w‖ = r := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    rw [norm_smul, Real.norm_of_nonneg hq_pos.le, ← Real.sqrt_sq (norm_nonneg u), (hU_mem u hu).2]
  have hW_inner : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → inner ℝ w w' ≤ r ^ 2 / 2 :=
    fun w hw w' hw' hne ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hw'
      have hsep := hU_sep u hu u' hu' fun h ↦ hne (congrArg scale h)
      have hr2 : r ^ 2 = (q : ℝ) ^ 2 * (s : ℝ) := by
        dsimp [r]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hr2]; nlinarith
  refine ⟨W, r, ?_, hW_card ▸ hU_card, hr_bounds.1, hr_bounds.2, hW_norm, hW_inner, ?_, ?_⟩
  · intro w hw; have hwW : w ∈ W := Finset.mem_coe.mp hw
    refine mem_l2IntBall_iff.mpr ⟨(hW_norm w hwW).trans_le hr_bounds.2, fun i ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hwW
    rcases (hU_mem u hu).1 i with hi | hi | hi
    · exact ⟨-(q : ℤ), by simp [scale, hi]⟩
    · exact ⟨0, by simp [scale, hi]⟩
    · exact ⟨(q : ℤ), by simp [scale, hi]⟩
  · intro w hw w' hw' hne
    rw [norm_sub_sq_real, hW_norm w hw, hW_norm w' hw']; linarith [hW_inner w hw w' hw' hne]
  · rw [hW_card, l2IntEntropy_of_one_le hR]; simpa [s, mul_assoc] using hU_log

end L2IntegerPacking

end Papers.arxiv_2605_07239
